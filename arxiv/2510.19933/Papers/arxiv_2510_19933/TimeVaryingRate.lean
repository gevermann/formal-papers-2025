module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19933.PolynomialSchedule
public import Papers.arxiv_2510_19933.SpectralLMO

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convergence Rates for Polynomial Time-Varying Schedules and Stochastic Matrix Witness

Non-asymptotic and two-part asymptotic convergence rates for the stochastic inexact Linear
Minimization Oracle (LMO) algorithm with polynomial parameter schedules
$\gamma_k = \gamma / (k + 1)^{3/4}$ and $\alpha_k = \alpha / (k + 1)^{1/2}$, together with an
intended-domain stochastic matrix non-vacuity witness on $\mathbb{R}^{2 \times 2}$ under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».stochastic_time_varying_min_grad_norm_le`,
  `Papers.«arxiv-2510.19933».stochastic_time_varying_asymptotic_le`: non-asymptotic and two-part
  asymptotic $O(\log(K) / K^{1/4})$ convergence rates for polynomial schedules.
* `Papers.«arxiv-2510.19933».exists_stochastic_matrix_muon_witness`: joint intended-domain
  stochastic non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ` with spectral/nuclear duality,
  nonzero Bernoulli gradient noise, and nonzero LMO inexactness $\delta = 1/2$.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Theorem 4 (`\ref{thm:time_varying_rate_final}`, Section 3.2, line 293; Appendix B.4,
  lines 1077–1119): `stochastic_time_varying_min_grad_norm_le`,
  `stochastic_time_varying_asymptotic_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ### Main convergence rates for polynomial time-varying schedules -/

section TimeVaryingRates

/-- **Non-asymptotic convergence rate with polynomial time-varying parameters**: for all `1 ≤ K`,
`0 < γ`, `α ∈ (0, 1]`, and uniform inexactness `δSeq k ≤ δ` with `δ ∈ [0, 1)`, the minimum
expected dual gradient norm satisfies an explicit `O((log(K + 1) + 1 / α) / K ^ (1 / 4))` bound
with universal numerical constants. -/
theorem stochastic_time_varying_min_grad_norm_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ fStar γ α δ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hK : 1 ≤ K) (hγ : 0 < γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hm : ∀ k < K, ∀ ω, m (k + 1) ω =
      (1 - polyMomentumSchedule α k) • m k ω + polyMomentumSchedule α k • gStoch k ω)
    (hlmo : ∀ k < K, ∀ ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δSeq k))
    (hx : ∀ k < K, ∀ ω, x (k + 1) ω = x k ω + polyStepSchedule γ k • dHat k ω) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
        fun j ↦ ∫ ω, q (g (x (j + 1) ω)) ∂μ) ≤
      ((f x₀ - fStar) + (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 + 6 * L * γ ^ 2 * (1 + δ)) /
          ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ)) +
        (10 * ρ * σ / α +
          (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
            Real.log ((K : ℝ) + 1)) / ((1 - δ) * (K : ℝ) ^ (1 / 4 : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ.2
  have h1pδ : 0 ≤ 1 + δ := by linarith [hδ.1]
  have hK_q_pos : 0 < (K : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  have hgen := stochastic_general_convergence_bound hd hρ hcompat hf hg_cont horacle hx0 hfStar
    hm0 hdHat_sm
    (fun k _ ↦ by rw [polyStepSchedule_apply]; positivity)
    (fun k hk ↦ (hδSeq k hk).trans hδ.2.le)
    hm hlmo hx
  let xExt : ℕ → Ω → E := fun k ω ↦ if k ≤ K then x k ω else x K ω
  have hxExt_eq : ∀ k ≤ K, ∀ ω, xExt k ω = x k ω := fun k hk ω ↦ by simp [xExt, hk]
  have hx_adapt : StronglyAdapted ℱ xExt := by
    intro k
    induction k with
    | zero =>
      rw [show xExt 0 = fun _ ↦ x₀ by ext ω; simp [xExt, hx0 ω]]
      exact stronglyMeasurable_const
    | succ k ih =>
      by_cases hk : k + 1 ≤ K
      · have hkT : k < K := Nat.lt_of_succ_le hk
        have hstep : xExt (k + 1) = fun ω ↦ xExt k ω + polyStepSchedule γ k • dHat k ω := by
          ext ω
          rw [hxExt_eq (k + 1) hk ω, hxExt_eq k hkT.le ω, hx k hkT ω]
        rw [hstep]
        exact (ih.mono (ℱ.mono (Nat.le_succ k))).add ((hdHat_sm k).const_smul _)
      · have h_eq : xExt (k + 1) = xExt k := by
          ext ω
          simp only [xExt, hk, ↓reduceIte]
          split_ifs with hk'
          · rw [show k = K by omega]
          · rfl
        rw [h_eq]
        exact ih.mono (ℱ.mono (Nat.le_succ k))
  have horacle_ext : IsStochasticGradientOracle μ ℱ g xExt
      (fun k ω ↦ g (xExt k ω) + (gStoch k ω - g (x k ω))) σ := by
    rw [isStochasticGradientOracle_iff] at horacle ⊢
    simpa only [add_sub_cancel_left] using horacle
  have hmom := repaired_momentum_sum_poly_schedule_le hd hρ hcompat hf hg_cont hx_adapt
    horacle_ext hK hγ hα h1pδ hδSeq
    (by ext ω; simp [hm0, hxExt_eq 0 (Nat.zero_le K) ω])
    (fun k hk ω ↦ by
      have : g (xExt k ω) + (gStoch k ω - g (x k ω)) = gStoch k ω := by
        rw [hxExt_eq k hk.le ω]; abel
      rw [this, hm k hk ω])
    hlmo
    (fun k hk ω ↦ by rw [hxExt_eq (k + 1) hk ω, hxExt_eq k hk.le ω, hx k hk ω])
  have hmom' : ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
      5 * γ * ρ * σ / α +
        (3 * Real.sqrt 2 * ρ * σ * γ * Real.sqrt α +
          6 * L * (1 + δ) * (γ ^ 2 / α)) * Real.log ((K : ℝ) + 1) := by
    refine (Eq.le ?_).trans hmom
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hxExt_eq k (Finset.mem_range.1 hk).le ω]
  set mGrad : ℝ := (Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
    fun j ↦ ∫ ω, q (g (x (j + 1) ω)) ∂μ
  have hmGrad_nn : 0 ≤ mGrad := by
    refine Finset.le_inf' _ _ fun j _ ↦ integral_nonneg fun ω ↦ hd.nonneg_right _
  have hlhs_ge : mGrad * ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ)) ≤
      ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * (1 - δSeq k) * ∫ ω, q (g (x (k + 1) ω)) ∂μ := by
    have hsum_w : (1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ) ≤
        ∑ k ∈ Finset.range K, polyStepSchedule γ k * (1 - δSeq k) := by
      calc (1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ)
          ≤ (1 - δ) * γ * ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (rpow_quarter_le_sum_inv_rpow_three_quarters hK)
              (mul_nonneg h1mδ.le hγ.le)
        _ = ∑ k ∈ Finset.range K, polyStepSchedule γ k * (1 - δ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [polyStepSchedule_apply]; ring
        _ ≤ ∑ k ∈ Finset.range K, polyStepSchedule γ k * (1 - δSeq k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkK : k < K := Finset.mem_range.1 hk
            exact mul_le_mul_of_nonneg_left (by linarith [hδSeq k hkK])
              (by rw [polyStepSchedule_apply]; positivity)
    calc mGrad * ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ))
        ≤ mGrad * ∑ k ∈ Finset.range K, polyStepSchedule γ k * (1 - δSeq k) :=
          mul_le_mul_of_nonneg_left hsum_w hmGrad_nn
      _ = ∑ k ∈ Finset.range K, polyStepSchedule γ k * (1 - δSeq k) * mGrad := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ ∑ k ∈ Finset.range K,
            polyStepSchedule γ k * (1 - δSeq k) * ∫ ω, q (g (x (k + 1) ω)) ∂μ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK : k < K := Finset.mem_range.1 hk
          have hcoef_nn : 0 ≤ polyStepSchedule γ k * (1 - δSeq k) :=
            mul_nonneg (by rw [polyStepSchedule_apply]; positivity)
              (by linarith [hδSeq k hkK, hδ.2])
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) hcoef_nn
  have hsq_sum : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 ≤ 3 * γ ^ 2 := by
    have heq : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 =
        γ ^ 2 * ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hrpow : (((k : ℝ) + 1) ^ (3 / 4 : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hk1_pos.le]
        norm_num
      rw [polyStepSchedule_apply, div_pow, hrpow]
      ring
    rw [heq]
    have := mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le_three K) (sq_nonneg γ)
    linarith
  have hterm1 : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ^ 2 ≤
      3 * γ ^ 2 * (1 + δ) ^ 2 := by
    have hle : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ^ 2 ≤
        (∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2) * (1 + δ) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkK : k < K := Finset.mem_range.1 hk
      have hne : Nonempty Ω := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h1 := measure_univ (μ := μ)
        rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
        exact one_ne_zero h1.symm
      obtain ⟨ω₀⟩ := hne
      have h1δk_nn : 0 ≤ 1 + δSeq k := by linarith [(hlmo k hkK ω₀).nonneg]
      have hsq : (1 + δSeq k) ^ 2 ≤ (1 + δ) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith [hδSeq k hkK])
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_right hsq_sum (sq_nonneg _))
  have hterm2 : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ≤
      3 * γ ^ 2 * (1 + δ) := by
    have hle : ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ≤
        (∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2) * (1 + δ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (by linarith [hδSeq k (Finset.mem_range.1 hk)]) (sq_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_right hsq_sum h1pδ)
  have htot : mGrad * ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ)) ≤
      ((f x₀ - fStar) + (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 + 6 * L * γ ^ 2 * (1 + δ)) +
        γ * (10 * ρ * σ / α +
          (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
            Real.log ((K : ℝ) + 1)) := by
    have hL1 : (3 * L / 2) * ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ^ 2 ≤
        (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
      calc (3 * L / 2) * ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ^ 2
          ≤ (3 * L / 2) * (3 * γ ^ 2 * (1 + δ) ^ 2) :=
            mul_le_mul_of_nonneg_left hterm1 (by linarith [hf.nonneg])
        _ = (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 := by ring
    have hL2 : 2 * L * ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k) ≤
        6 * L * γ ^ 2 * (1 + δ) := by
      calc 2 * L * ∑ k ∈ Finset.range K, polyStepSchedule γ k ^ 2 * (1 + δSeq k)
          ≤ 2 * L * (3 * γ ^ 2 * (1 + δ)) :=
            mul_le_mul_of_nonneg_left hterm2 (by linarith [hf.nonneg])
        _ = 6 * L * γ ^ 2 * (1 + δ) := by ring
    have hmom2 : 2 * ∑ k ∈ Finset.range K,
          polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
        γ * (10 * ρ * σ / α +
          (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
            Real.log ((K : ℝ) + 1)) := by
      calc 2 * ∑ k ∈ Finset.range K,
              polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ
          ≤ 2 * (5 * γ * ρ * σ / α +
              (3 * Real.sqrt 2 * ρ * σ * γ * Real.sqrt α +
                6 * L * (1 + δ) * (γ ^ 2 / α)) * Real.log ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hmom' zero_le_two
        _ = γ * (10 * ρ * σ / α +
              (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
                Real.log ((K : ℝ) + 1)) := by ring
    linarith
  have hden_pos : 0 < (1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [← le_div_iff₀ hden_pos] at htot
  refine htot.trans_eq ?_
  rw [add_div]
  congr 1
  have hrew : (1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ) = γ * ((1 - δ) * (K : ℝ) ^ (1 / 4 : ℝ)) := by
    ring
  rw [hrew, mul_div_mul_left _ _ hγ.ne']

/-- **Two-part asymptotic convergence rate with polynomial time-varying parameters**: for all
`2 ≤ K` satisfying `α ^ (-(3 / 2 : ℝ)) ≤ Real.log (K : ℝ)` (so the initial-error decay term is
absorbed into the logarithmic noise term), the minimum expected dual gradient norm matches the
exact two-term `O(K ^ (-1/4)) + O((log K) / K ^ (1/4))` rate with explicit universal constants. -/
theorem stochastic_time_varying_asymptotic_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ fStar γ α δ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hK : 2 ≤ K) (hγ : 0 < γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hK_log : α ^ (-(3 / 2 : ℝ)) ≤ Real.log (K : ℝ))
    (hm : ∀ k < K, ∀ ω, m (k + 1) ω =
      (1 - polyMomentumSchedule α k) • m k ω + polyMomentumSchedule α k • gStoch k ω)
    (hlmo : ∀ k < K, ∀ ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δSeq k))
    (hx : ∀ k < K, ∀ ω, x (k + 1) ω = x k ω + polyStepSchedule γ k • dHat k ω) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
        fun j ↦ ∫ ω, q (g (x (j + 1) ω)) ∂μ) ≤
      6 * (((f x₀ - fStar) + L * γ ^ 2 * ((1 + δ) ^ 2 + (1 + δ))) /
            ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ))) +
        28 * ((ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) * Real.log (K : ℝ) /
            ((1 - δ) * (K : ℝ) ^ (1 / 4 : ℝ))) := by
  have hmain := stochastic_time_varying_min_grad_norm_le hd hρ hcompat hf hg_cont horacle hx0
    hfStar hm0 hdHat_sm (by omega : 1 ≤ K) hγ hα hδ hδSeq hm hlmo hx
  have hα0 : 0 < α := hα.1
  have hL0 : 0 ≤ L := hf.nonneg
  have hσ0 : 0 ≤ σ := horacle.nonneg
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ.2
  have h1pδ : 0 ≤ 1 + δ := by linarith [hδ.1]
  have hK_q_pos : 0 < (K : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hK_pos _
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hlog_ratio : Real.log ((K : ℝ) + 1) ≤ 2 * Real.log (K : ℝ) := by
    have hle : (K : ℝ) + 1 ≤ (K : ℝ) ^ 2 := by nlinarith
    calc Real.log ((K : ℝ) + 1)
        ≤ Real.log ((K : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (K : ℝ) := by rw [Real.log_pow]; norm_num
  have hinv_α : 1 / α ≤ Real.sqrt α * Real.log (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hK_log (Real.sqrt_nonneg α)
    have hsimp : Real.sqrt α * α ^ (-(3 / 2 : ℝ)) = 1 / α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα0]
      norm_num
      rw [Real.rpow_neg_one, inv_eq_one_div]
    linarith
  have hpart1 :
      ((f x₀ - fStar) + (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 + 6 * L * γ ^ 2 * (1 + δ)) /
          ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ)) ≤
        6 * (((f x₀ - fStar) + L * γ ^ 2 * ((1 + δ) ^ 2 + (1 + δ))) /
          ((1 - δ) * γ * (K : ℝ) ^ (1 / 4 : ℝ))) := by
    have hΔ_nn : 0 ≤ f x₀ - fStar := sub_nonneg.2 (hfStar x₀)
    have hnum : (f x₀ - fStar) + (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 + 6 * L * γ ^ 2 * (1 + δ) ≤
        6 * ((f x₀ - fStar) + L * γ ^ 2 * ((1 + δ) ^ 2 + (1 + δ))) := by
      have hdiff : 6 * ((f x₀ - fStar) + L * γ ^ 2 * ((1 + δ) ^ 2 + (1 + δ))) -
          ((f x₀ - fStar) + (9 * L / 2) * γ ^ 2 * (1 + δ) ^ 2 + 6 * L * γ ^ 2 * (1 + δ)) =
          5 * (f x₀ - fStar) + (3 / 2) * L * γ ^ 2 * (1 + δ) ^ 2 := by ring
      have hdiff_nn : 0 ≤ 5 * (f x₀ - fStar) + (3 / 2) * L * γ ^ 2 * (1 + δ) ^ 2 := by positivity
      linarith
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpart2 :
      (10 * ρ * σ / α +
          (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
            Real.log ((K : ℝ) + 1)) / ((1 - δ) * (K : ℝ) ^ (1 / 4 : ℝ)) ≤
        28 * ((ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) * Real.log (K : ℝ) /
          ((1 - δ) * (K : ℝ) ^ (1 / 4 : ℝ))) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : 10 * ρ * σ / α ≤ 10 * (ρ * σ * Real.sqrt α * Real.log (K : ℝ)) := by
      calc 10 * ρ * σ / α = (10 * ρ * σ) * (1 / α) := by ring
        _ ≤ (10 * ρ * σ) * (Real.sqrt α * Real.log (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_α (by positivity)
        _ = 10 * (ρ * σ * Real.sqrt α * Real.log (K : ℝ)) := by ring
    have hcoef_le : 6 * Real.sqrt 2 * ρ * σ * Real.sqrt α ≤ 9 * ρ * σ * Real.sqrt α := by
      calc 6 * Real.sqrt 2 * ρ * σ * Real.sqrt α
          = (6 * (ρ * σ * Real.sqrt α)) * Real.sqrt 2 := by ring
        _ ≤ (6 * (ρ * σ * Real.sqrt α)) * (3 / 2) :=
            mul_le_mul_of_nonneg_left hsqrt2_le (by positivity)
        _ = 9 * ρ * σ * Real.sqrt α := by ring
    have h2 : (6 * Real.sqrt 2 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) *
          Real.log ((K : ℝ) + 1) ≤
        (9 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) * (2 * Real.log (K : ℝ)) :=
      mul_le_mul (by linarith) hlog_ratio
        (Real.log_nonneg (by linarith)) (by positivity)
    have hrem : 28 * ((ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) * Real.log (K : ℝ)) -
        (10 * (ρ * σ * Real.sqrt α * Real.log (K : ℝ)) +
          (9 * ρ * σ * Real.sqrt α + 12 * L * γ * (1 + δ) / α) * (2 * Real.log (K : ℝ))) =
        4 * (L * γ * (1 + δ) / α * Real.log (K : ℝ)) := by ring
    have hrem_nn : 0 ≤ 4 * (L * γ * (1 + δ) / α * Real.log (K : ℝ)) := by positivity
    linarith
  linarith

end TimeVaryingRates

/-! ### Intended-domain stochastic matrix non-vacuity witness -/

section NonVacuity

private lemma stronglyMeasurable_bool_top {E : Type*} [TopologicalSpace E] (h : Bool → E) :
    StronglyMeasurable[⊤] h := by
  have heq : h = fun b : Bool ↦ if b = true then h true else h false := by
    ext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const

private lemma memLp_bool {E : Type*} [NormedAddCommGroup E] {μ : Measure Bool}
    [IsFiniteMeasure μ] (h : Bool → E) (p : ℝ≥0∞) : MemLp h p μ := by
  have hsm : StronglyMeasurable h := (stronglyMeasurable_bool_top h).mono le_top
  refine MemLp.of_bound hsm.aestronglyMeasurable (max ‖h true‖ ‖h false‖)
    (Filter.Eventually.of_forall fun b ↦ ?_)
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

private def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool → E) :
    ∫ b, h b ∂fairCoinMeasure = (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := by
  have hint_t : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    ((memLp_bool (μ := Measure.dirac true) h 1).integrable le_rfl).smul_measure (by simp)
  have hint_f : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    ((memLp_bool (μ := Measure.dirac false) h 1).integrable le_rfl).smul_measure (by simp)
  rw [fairCoinMeasure, integral_add_measure hint_t hint_f,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private def fairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private def matrixInexactDir (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 / 2 : ℝ) • (exists_isExactLMO_matrixOpNorm 2 G).choose

private lemma isInexactLMO_matrixInexactDir (G : Matrix (Fin 2) (Fin 2) ℝ) :
    IsInexactLMO matrixOpNorm G (matrixInexactDir G) (1 / 2) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := (exists_isExactLMO_matrixOpNorm 2 G).choose
  have hD : IsExactLMO matrixOpNorm G D := (exists_isExactLMO_matrixOpNorm 2 G).choose_spec
  rw [isInexactLMO_iff]
  refine ⟨by norm_num, D, hD, ?_⟩
  have hdiff : matrixInexactDir G - D = (1 / 2 : ℝ) • D := by
    dsimp only [matrixInexactDir, D]
    module
  rw [hdiff, matrixOpNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith [(isExactLMO_iff.1 hD).1]

private lemma hasFDerivAt_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (z : F) :
    HasFDerivAt (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ z) z := by
  refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w; simp [two_smul]; ring

private lemma frobenius_smul_eq (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)
      (@instHSMul ℝ (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c A = c • A :=
  ext_inner_right ℝ fun B ↦ by
    rw [real_inner_smul_left]
    simpa using (Matrix.frobenius_inner_smul_left c A B).symm

private lemma isStochasticGradientOracle_bernoulli {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (e : E) (he : ‖e‖ = 1)
    (x ξ : ℕ → Bool → E)
    (hξ0 : ∀ b, ξ 0 b = (if b then (1 : ℝ) else -1) • e)
    (hξ_succ : ∀ k b, ξ (k + 1) b = 0) :
    IsStochasticGradientOracle fairCoinMeasure fairCoinFiltration id x
      (fun k b ↦ x k b + ξ k b) 1 := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  rw [isStochasticGradientOracle_iff]
  have hnoise : ∀ k b, (x k b + ξ k b) - id (x k b) = ξ k b := fun k b ↦ by simp
  simp_rw [hnoise]
  refine ⟨zero_le_one,
    fun k ↦ stronglyMeasurable_bool_top (ξ k),
    fun k ↦ memLp_bool (ξ k) 2, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero =>
      change fairCoinMeasure[ξ 0 | ⊥] =ᵐ[fairCoinMeasure] 0
      rw [condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_fairCoinMeasure, hξ0 true, hξ0 false]
      simp only [↓reduceIte, Bool.false_eq_true, Pi.zero_apply]
      module
    | succ k =>
      rw [show ξ (k + 1) = 0 by ext b; exact hξ_succ k b, condExp_zero]
  · cases k with
    | zero =>
      change fairCoinMeasure[fun b ↦ ‖ξ 0 b‖ ^ 2 | ⊥] ≤ᵐ[fairCoinMeasure] fun _ ↦ (1 : ℝ) ^ 2
      rw [condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_fairCoinMeasure, hξ0 true, hξ0 false]
      simp [he]
      norm_num
    | succ k =>
      have hconst : (fun b ↦ ‖ξ (k + 1) b‖ ^ 2) = 0 := by
        ext b; simp [hξ_succ k b]
      rw [hconst, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- **Intended-domain stochastic matrix non-vacuity witness**: on `Matrix (Fin 2) (Fin 2) ℝ` with
Frobenius inner product, spectral/nuclear dual pair `(matrixOpNorm, Matrix.nuclearNorm)`,
compatibility constant `ρ = Real.sqrt 2`, quadratic objective `f X = (1 / 2) * ‖X‖ ^ 2`, fair-coin
probability space on `Bool`, nonzero Bernoulli gradient noise at `k = 0` (`σ = 1`), and nonzero
inexactness `δ = 1 / 2 ∈ (0, 1)`, all hypotheses of `IsGradientLipschitz`,
`IsStochasticGradientOracle`, `isDualNormPair_matrixOpNorm_nuclear`, and
`stochastic_time_varying_min_grad_norm_le` hold jointly. -/
theorem exists_stochastic_matrix_muon_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (x gStoch m dHat : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Matrix (Fin 2) (Fin 2) ℝ),
      TauCeti.IsDualNormPair (matrixOpNorm (m := Fin 2) (n := Fin 2)) Matrix.nuclearNorm ∧
      (∀ v : Matrix (Fin 2) (Fin 2) ℝ, Matrix.nuclearNorm v ≤ Real.sqrt 2 * ‖v‖) ∧
      IsGradientLipschitz matrixOpNorm Matrix.nuclearNorm 2 f g ∧
      IsStochasticGradientOracle μ ℱ g x gStoch 1 ∧
      gStoch 0 true ≠ gStoch 0 false ∧
      (∀ ω, x 0 ω = x₀) ∧ (∀ z, (0 : ℝ) ≤ f z) ∧ m 0 = gStoch 0 ∧
      (∀ k ω, m (k + 1) ω =
        (1 - polyMomentumSchedule (1 / 2) k) • m k ω +
          polyMomentumSchedule (1 / 2) k • gStoch k ω) ∧
      (∀ k ω, IsInexactLMO matrixOpNorm (m (k + 1) ω) (dHat k ω) (1 / 2)) ∧
      (∀ k ω, x (k + 1) ω = x k ω + polyStepSchedule (1 / 2) k • dHat k ω) ∧
      ((Finset.range 2).inf' (Finset.nonempty_range_iff.2 (by decide))
          fun j ↦ ∫ ω, Matrix.nuclearNorm (g (x (j + 1) ω)) ∂μ) ≤
        ((f x₀ - 0) + (9 * 2 / 2) * (1 / 2) ^ 2 * (1 + 1 / 2) ^ 2 +
            6 * 2 * (1 / 2) ^ 2 * (1 + 1 / 2)) /
          ((1 - 1 / 2) * (1 / 2) * ((2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) +
        (10 * Real.sqrt 2 * 1 / (1 / 2) +
          (6 * Real.sqrt 2 * Real.sqrt 2 * 1 * Real.sqrt (1 / 2) +
            12 * 2 * (1 / 2) * (1 + 1 / 2) / (1 / 2)) *
          Real.log (((2 : ℕ) : ℝ) + 1)) / ((1 - 1 / 2) * ((2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  let : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2
  let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
  let e00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have he00_norm : ‖e00‖ = 1 := by
    have hsq : ‖e00‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [e00, Fin.sum_univ_two, Matrix.single]
    nlinarith [norm_nonneg e00]
  let ξ : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦
    match k with | 0 => (if b then (1 : ℝ) else -1) • e00 | _ + 1 => 0
  let x₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let state : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦
    Nat.recOn k (x₀, x₀ + ξ 0 b) fun t cur ↦
      let gt := cur.1 + ξ t b
      let mt1 := (1 - polyMomentumSchedule (1 / 2) t) • cur.2 +
        polyMomentumSchedule (1 / 2) t • gt
      (cur.1 + polyStepSchedule (1 / 2) t • matrixInexactDir mt1, mt1)
  let x : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦ (state k b).1
  let m : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦ (state k b).2
  let gStoch : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦ x k b + ξ k b
  let dHat : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun k b ↦ matrixInexactDir (m (k + 1) b)
  have hcompat : ∀ v : Matrix (Fin 2) (Fin 2) ℝ, Matrix.nuclearNorm v ≤ Real.sqrt 2 * ‖v‖ := by
    intro v
    have h := matrixNuclearNorm_le_sqrt_min_mul_frobenius v
    simpa [Fintype.card_fin] using h
  have hf : IsGradientLipschitz matrixOpNorm Matrix.nuclearNorm 2 f g := by
    rw [isGradientLipschitz_iff]
    refine ⟨by norm_num, fun X ↦ hasFDerivAt_half_norm_sq X, fun X Y ↦ ?_⟩
    change Matrix.nuclearNorm (X - Y) ≤ 2 * matrixOpNorm (X - Y)
    have h1 : Matrix.nuclearNorm (X - Y) ≤ Real.sqrt 2 * ‖X - Y‖ := hcompat (X - Y)
    have h2 : ‖X - Y‖ ≤ Real.sqrt 2 * matrixOpNorm (X - Y) := by
      have htr : ‖X - Y‖ ^ 2 = ⟪X - Y, X - Y⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      have hcs := isDualNormPair_matrixOpNorm_nuclear.inner_le (X - Y) (X - Y)
      have hmul : ‖X - Y‖ ^ 2 ≤ Real.sqrt 2 * matrixOpNorm (X - Y) * ‖X - Y‖ := by
        calc ‖X - Y‖ ^ 2 = ⟪X - Y, X - Y⟫_ℝ := htr
          _ ≤ matrixOpNorm (X - Y) * Matrix.nuclearNorm (X - Y) := hcs
          _ ≤ matrixOpNorm (X - Y) * (Real.sqrt 2 * ‖X - Y‖) :=
              mul_le_mul_of_nonneg_left h1 (matrixOpNorm_nonneg _)
          _ = Real.sqrt 2 * matrixOpNorm (X - Y) * ‖X - Y‖ := by ring
      by_cases h0 : ‖X - Y‖ = 0
      · rw [h0]; have := matrixOpNorm_nonneg (X - Y); positivity
      · have hpos : 0 < ‖X - Y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    calc Matrix.nuclearNorm (X - Y)
        ≤ Real.sqrt 2 * ‖X - Y‖ := h1
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * matrixOpNorm (X - Y)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * Real.sqrt 2) * matrixOpNorm (X - Y) := by ring
      _ = 2 * matrixOpNorm (X - Y) := by rw [Real.mul_self_sqrt zero_le_two]
  have horacle : IsStochasticGradientOracle fairCoinMeasure fairCoinFiltration g x gStoch 1 :=
    isStochasticGradientOracle_bernoulli e00 he00_norm x ξ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have horacle_ips : @IsStochasticGradientOracle Bool (Matrix (Fin 2) (Fin 2) ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace
      fairCoinMeasure fairCoinFiltration g x gStoch 1 :=
    @isStochasticGradientOracle_bernoulli (Matrix (Fin 2) (Fin 2) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace _ e00 he00_norm x ξ
      (fun b ↦ (frobenius_smul_eq (if b then 1 else -1) e00).symm) (fun _ _ ↦ rfl)
  have hne : gStoch 0 true ≠ gStoch 0 false := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [gStoch, x, state, x₀, ξ, e00, Matrix.single] at h00
  have hdHat_sm : ∀ k, StronglyMeasurable[fairCoinFiltration (k + 1)] (dHat k) :=
    fun k ↦ stronglyMeasurable_bool_top (dHat k)
  have hrate := stochastic_time_varying_min_grad_norm_le (x := x) (gStoch := gStoch) (m := m)
    (dHat := dHat) (x₀ := x₀) (K := 2) (γ := 1 / 2) (α := 1 / 2)
    (δ := 1 / 2) (δSeq := fun _ ↦ 1 / 2) (fStar := 0) (L := 2) (ρ := Real.sqrt 2) (σ := 1)
    isDualNormPair_matrixOpNorm_nuclear (Real.sqrt_pos.2 zero_lt_two) hcompat hf continuous_id
    horacle_ips
    (fun _ ↦ rfl) (fun z ↦ by change (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2; positivity)
    rfl hdHat_sm (by decide) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ by rw [frobenius_smul_eq, frobenius_smul_eq])
    (fun _ _ _ ↦ isInexactLMO_matrixInexactDir _)
    (fun _ _ _ ↦ by rw [frobenius_smul_eq])
  exact ⟨fairCoinMeasure, isProbabilityMeasure_fairCoinMeasure, fairCoinFiltration,
    f, g, x, gStoch, m, dHat, x₀,
    isDualNormPair_matrixOpNorm_nuclear, hcompat, hf, horacle, hne,
    fun _ ↦ rfl, fun z ↦ by change (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2; positivity,
    rfl, fun _ _ ↦ rfl, fun _ _ ↦ isInexactLMO_matrixInexactDir _, fun _ _ ↦ rfl, hrate⟩

end NonVacuity

end Papers.arxiv_2510_19933
