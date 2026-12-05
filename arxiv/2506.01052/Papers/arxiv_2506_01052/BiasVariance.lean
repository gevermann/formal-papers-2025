module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.MarkovTrajectory
public import Papers.arxiv_2506_01052.TechnicalLemmas

/-!
# Variance and Squared-Norm Bounds for Projection-Free Linear TD(0)

Formalizes the variance and squared-norm bounds (`arxiv.tex`, App. F, Lemma F.2 /
`\label{lem:variance}`) and the mixing delay horizon $u_t$ (`arxiv.tex`, App. E, Lemma E.4 /
`\label{lem:large_T}`, App. F, Lemma F.1 / `\label{lem:bias}`) of Lee and Orabona
(`arXiv:2506.01052v3`), preparing the variance estimates used alongside `BiasBound.lean`
(App. F, Lemma F.1 / `\label{lem:bias}`):
* Mixing delay horizon $u_t = \lceil \max(0, \log(2\sqrt{t}) / \log(1/\alpha)) \rceil$, the
  geometric decay bounds $2 \alpha^{u_t} \le 1/\sqrt{t}$ and
  $\alpha^{u_t} \le 1/(2\sqrt{t})$, and the burn-in horizon bounds from App. E, Lemma E.4.
* Variance and squared-norm bounds (`arxiv.tex`, App. F, Lemma F.2 / `\label{lem:variance}`) for
  the martingale difference $\xi_k$, Markovian bias $b_k$, stationary semi-gradient
  $\bar{g}(\theta_k)$, and sample semi-gradient $g(\theta_k, Z_k)$.
* Iterate drift bound `norm_tdIterate_sub_le` summing step sizes times gradient norms.

## Main declarations

* `delayHorizon`, `mul_pow_delayHorizon_le`, `pow_delayHorizon_le`, `delayHorizon_bounds`:
  mixing delay index $u_t$ and horizon burn-in bounds (App. E, Lemma E.4 /
  `\label{lem:large_T}`, App. F, Lemma F.1 / `\label{lem:bias}`).
* `varianceBoundSeq`, `integral_martingaleDiff_sq_sum_le`, `integral_biasVec_sq_sum_le`,
  `integral_stationarySemiGrad_sq_sum_le`, `integral_tdSemiGrad_sq_sum_le`:
  variance and squared-norm bounds (App. F, Lemma F.2 / `\label{lem:variance}`).
* `norm_tdIterate_sub_le`: triangle-inequality iterate drift bound.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* App. E, Lemma E.4 and App. F, Lemma F.1:
  `delayHorizon`, `mul_pow_delayHorizon_le`, `pow_delayHorizon_le`, `delayHorizon_bounds`.
* App. F, Lemma F.2: `varianceBoundSeq`,
  `integral_martingaleDiff_sq_sum_le`, `integral_biasVec_sq_sum_le`,
  `integral_stationarySemiGrad_sq_sum_le`, `integral_tdSemiGrad_sq_sum_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Mixing Delay Horizon $u_t$ and Burn-In Inequalities -/

/-- Integer mixing delay $u_t = \lceil \max(0, \log(2\sqrt{t}) / \log(1/\alpha)) \rceil$
ensuring $2 \alpha^{u_t} \le 1/\sqrt{t}$ (`arxiv.tex`, App. E, Lemma E.4 / `\label{lem:large_T}`,
App. F, Lemma F.1 / `\label{lem:bias}`). -/
noncomputable def delayHorizon (α : ℝ) (t : ℕ) : ℕ :=
  Nat.ceil (max 0 (Real.log (2 * Real.sqrt (t : ℝ)) / Real.log (1 / α)))

/-- Unfolded formula for `delayHorizon`. -/
lemma delayHorizon_def (α : ℝ) (t : ℕ) :
    delayHorizon α t =
      Nat.ceil (max 0 (Real.log (2 * Real.sqrt (t : ℝ)) / Real.log (1 / α))) := by
  delta delayHorizon; rfl

/-- Geometric decay bound $2 \alpha^{u_t} \le 1/\sqrt{t}$ for the mixing delay horizon $u_t$
(`arxiv.tex`, App. F, Lemma F.1 / `\label{lem:bias}`). -/
lemma mul_pow_delayHorizon_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (ht : 1 ≤ t) :
    2 * α ^ delayHorizon α t ≤ 1 / Real.sqrt (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hlog_inv_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα0 hα1)
  have hceil : Real.log (2 * Real.sqrt (t : ℝ)) / Real.log (1 / α) ≤
      (delayHorizon α t : ℝ) := by
    rw [delayHorizon_def]
    exact (le_max_right _ _).trans (Nat.le_ceil _)
  have hmul : Real.log (2 * Real.sqrt (t : ℝ)) ≤
      (delayHorizon α t : ℝ) * Real.log (1 / α) :=
    (div_le_iff₀ hlog_inv_pos).mp hceil
  have hlog_inv_eq : Real.log (1 / α) = -Real.log α := by
    rw [one_div, Real.log_inv]
  have hlog_prod : Real.log (2 * Real.sqrt (t : ℝ) * α ^ delayHorizon α t) ≤ 0 := by
    rw [Real.log_mul (by positivity) (pow_pos hα0 _).ne', Real.log_pow]
    have hsub : (delayHorizon α t : ℝ) * Real.log α =
        -((delayHorizon α t : ℝ) * Real.log (1 / α)) := by
      rw [hlog_inv_eq]; ring
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_prod
  rw [Real.exp_log (mul_pos (by positivity) (pow_pos hα0 _)), Real.exp_zero] at hexp
  rw [le_div_iff₀ hsqrt_pos]
  calc 2 * α ^ delayHorizon α t * Real.sqrt (t : ℝ)
      = 2 * Real.sqrt (t : ℝ) * α ^ delayHorizon α t := by ring
    _ ≤ 1 := hexp

/-- Equivalent geometric decay bound $\alpha^{u_t} \le 1/(2\sqrt{t})$ for the mixing delay
horizon $u_t$ (`arxiv.tex`, App. F, Lemma F.1 / `\label{lem:bias}`). -/
lemma pow_delayHorizon_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ} (ht : 1 ≤ t) :
    α ^ delayHorizon α t ≤ 1 / (2 * Real.sqrt (t : ℝ)) := by
  have h := mul_pow_delayHorizon_le hα0 hα1 ht
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hsqrt_pos] at h
  linarith

/-- Burn-in horizon bounds on $u_t + 1$ (`arxiv.tex`, App. E, Lemma E.4 / `\label{lem:large_T}`,
App. F, Lemma F.1 / `\label{lem:bias}`, App. G, Theorem G.1 /
`\label{thm:bounded_iterates_formal}`). -/
lemma delayHorizon_bounds {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α < 1)
    {T t : ℕ} (hT : IsValidHorizon T α) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ((delayHorizon α t : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ Real.log (T : ℝ) ^ 2 ∧
    Real.sqrt ((delayHorizon α t : ℝ) + 1) ≤ Real.log (T : ℝ) ∧
    ((delayHorizon α t : ℝ) + 1) ≤ Real.log (T : ℝ) ^ 2 ∧
    ((delayHorizon α t : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ Real.log (T : ℝ) := by
  have h1 : ((delayHorizon α t : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ Real.log (T : ℝ) ^ 2 := by
    rw [delayHorizon_def]
    exact rpow_three_halves_delayHorizon_le_log_sq hα0 hα1 hT ht1 htT
  have hu_ge1 : (1 : ℝ) ≤ (delayHorizon α t : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (delayHorizon α t)]
  have hu_nn : (0 : ℝ) ≤ (delayHorizon α t : ℝ) + 1 := by linarith
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := by
    linarith [one_le_log_of_isValidHorizon hα0 hα1 hT]
  have h4 : ((delayHorizon α t : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ Real.log (T : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_nn _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hu_nn, ← Real.rpow_natCast, ← Real.rpow_mul hlogT_nn] at hpow
    norm_num at hpow
    exact hpow
  have h2 : Real.sqrt ((delayHorizon α t : ℝ) + 1) ≤ Real.log (T : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)).trans h4
  have h3 : ((delayHorizon α t : ℝ) + 1) ≤ Real.log (T : ℝ) ^ 2 := by
    calc (delayHorizon α t : ℝ) + 1
        = ((delayHorizon α t : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((delayHorizon α t : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
      _ ≤ Real.log (T : ℝ) ^ 2 := h1
  exact ⟨h1, h2, h3, h4⟩

/-! ### 2. Variance and Squared-Norm Bounds (App. F, Lemma F.2 / `lem:variance`) -/

section VarianceAndBias
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ}

/-- Variance envelope $B_{t-1}$ (`arxiv.tex`, App. F, Lemma F.2 / `\label{lem:variance}`):
$B_{t-1} = \frac{1}{(c \phi_\infty^2)^2 (\log T)^2} \sum_{k=0}^{t-1}
\frac{r_\infty^2 \phi_\infty^2 + 4 r_\infty \phi_\infty^3 \mathbb{E}[\|\theta_k\|] +
4 \phi_\infty^4 \mathbb{E}[\|\theta_k\|^2]}{(\log(k+3))^2 (k+1)}$. -/
noncomputable def varianceBoundSeq (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (rInf ϕInf c : ℝ) (T t : ℕ) : ℝ :=
  let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
  (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) *
    ∑ k ∈ range t,
      (rInf ^ 2 * ϕInf ^ 2 +
        4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ +
        4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀) /
      (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))

/-- Unfolded formula for `varianceBoundSeq`. -/
lemma varianceBoundSeq_def (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (rInf ϕInf c : ℝ) (T t : ℕ) :
    varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t =
      let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
      (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) *
        ∑ k ∈ range t,
          (rInf ^ 2 * ϕInf ^ 2 +
            4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ +
            4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀) /
          (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1)) := by
  delta varianceBoundSeq; rfl

private lemma tdIterate_norm_sq_integrable (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) :
    Integrable (fun ω ↦ ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2)
      (trajMeasure (inducedMatrix mdp μ) hP s₀) := by
  have heq : (fun ω ↦ ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2) =
      fun ω ↦ ‖tdIteratePrefix mdp μ ϕ c ϕInf T k (trajPrefix k ω)‖ ^ 2 := by
    ext ω; rw [tdIterate_eq_tdIteratePrefix]
  rw [heq]
  exact integrable_comp_trajPrefix _ hP s₀ k
    (fun w ↦ ‖tdIteratePrefix mdp μ ϕ c ϕInf T k w‖ ^ 2)

private lemma tdIterate_norm_integrable (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (c ϕInf : ℝ) (T k : ℕ) :
    Integrable (fun ω ↦ ‖tdIterate mdp μ ϕ c ϕInf T ω k‖)
      (trajMeasure (inducedMatrix mdp μ) hP s₀) := by
  have heq : (fun ω ↦ ‖tdIterate mdp μ ϕ c ϕInf T ω k‖) =
      fun ω ↦ ‖tdIteratePrefix mdp μ ϕ c ϕInf T k (trajPrefix k ω)‖ := by
    ext ω; rw [tdIterate_eq_tdIteratePrefix]
  rw [heq]
  exact integrable_comp_trajPrefix _ hP s₀ k
    (fun w ↦ ‖tdIteratePrefix mdp μ ϕ c ϕInf T k w‖)

private lemma tdStepsize_sq_mul_tdGradBoundSeq_sq_integral_eq
    {mdp : DiscountedMDP S A} {μ : StationaryPolicy S A}
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) {rInf ϕInf c : ℝ} (hc : c ≠ 0) (hϕ : ϕInf ≠ 0)
    {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 *
        ∫ ω, tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ =
    varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
  intro μ₀
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_ne : Real.log (T : ℝ) ≠ 0 :=
    (Real.log_pos (by linarith)).ne'
  have hδ_ne : c * ϕInf ^ 2 ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 hϕ)
  dsimp [varianceBoundSeq]
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogk_ne : Real.log ((k : ℝ) + 3) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
  have hsq_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hη_sq : tdStepsize c ϕInf T k ^ 2 =
      (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) *
        (1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) := by
    rw [tdStepsize_apply]
    have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by linarith)
    calc (1 / (c * ϕInf ^ 2 * Real.log (T : ℝ) * Real.log ((k : ℝ) + 3) *
            Real.sqrt ((k : ℝ) + 1))) ^ 2
        = 1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2 *
            (Real.log ((k : ℝ) + 3) ^ 2 * Real.sqrt ((k : ℝ) + 1) ^ 2)) := by ring
      _ = 1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2 *
            (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) := by rw [hsq]
      _ = (1 / ((c * ϕInf ^ 2) ^ 2 * Real.log (T : ℝ) ^ 2)) *
            (1 / (Real.log ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 1))) := by field_simp
  have hpoly : ∀ ω : ℕ → S,
      tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 =
        rInf ^ 2 * ϕInf ^ 2 +
          4 * rInf * ϕInf ^ 3 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ +
          4 * ϕInf ^ 4 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 := by
    intro ω; rw [tdGradBoundSeq_apply]; ring
  simp_rw [hpoly]
  have hint1 := tdIterate_norm_integrable mdp μ hP s₀ ϕ c ϕInf T k
  have hint2 := tdIterate_norm_sq_integrable mdp μ hP s₀ ϕ c ϕInf T k
  have hint_const : Integrable (fun _ : ℕ → S ↦ rInf ^ 2 * ϕInf ^ 2) μ₀ := integrable_const _
  have hint_lin :
      ∫ ω, (rInf ^ 2 * ϕInf ^ 2 +
        4 * rInf * ϕInf ^ 3 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ +
        4 * ϕInf ^ 4 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2) ∂μ₀ =
      rInf ^ 2 * ϕInf ^ 2 +
        4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ +
        4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ := by
    calc ∫ ω, (rInf ^ 2 * ϕInf ^ 2 +
          4 * rInf * ϕInf ^ 3 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ +
          4 * ϕInf ^ 4 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2) ∂μ₀
        = ∫ ω, (rInf ^ 2 * ϕInf ^ 2 +
            4 * rInf * ϕInf ^ 3 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖) ∂μ₀ +
          ∫ ω, 4 * ϕInf ^ 4 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ :=
          integral_add (hint_const.add (hint1.const_mul (4 * rInf * ϕInf ^ 3)))
            (hint2.const_mul (4 * ϕInf ^ 4))
      _ = (∫ ω, (rInf ^ 2 * ϕInf ^ 2 : ℝ) ∂μ₀ +
            ∫ ω, 4 * rInf * ϕInf ^ 3 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀) +
          ∫ ω, 4 * ϕInf ^ 4 * ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ := by
          rw [integral_add hint_const (hint1.const_mul (4 * rInf * ϕInf ^ 3))]
      _ = rInf ^ 2 * ϕInf ^ 2 +
            4 * rInf * ϕInf ^ 3 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ∂μ₀ +
            4 * ϕInf ^ 4 * ∫ ω, ‖tdIterate mdp μ ϕ c ϕInf T ω k‖ ^ 2 ∂μ₀ := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  rw [hint_lin, hη_sq]
  ring

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma norm_condSemiGrad_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {rInf ϕInf : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    ‖condSemiGrad mdp μ ϕ θ s‖ ≤ tdGradBoundSeq rInf ϕInf θ := by
  rw [condSemiGrad_apply]
  calc ‖∑ s' : S, inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖
      ≤ ∑ s' : S, ‖inducedMatrix mdp μ s s' • tdSemiGrad mdp μ ϕ θ (s, s')‖ := norm_sum_le _ _
    _ = ∑ s' : S, inducedMatrix mdp μ s s' * ‖tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
        refine sum_congr rfl fun s' _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.1 s s')]
    _ ≤ ∑ s' : S, inducedMatrix mdp μ s s' * tdGradBoundSeq rInf ϕInf θ :=
        sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (norm_tdSemiGrad_le hmdp hr hϕ_pos hϕ_bd θ (s, s')) (hP.1 s s')
    _ = tdGradBoundSeq rInf ϕInf θ := by rw [← sum_mul, hP.2 s, one_mul]

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma norm_stationarySemiGrad_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_prob : IsProbDist π) {rInf ϕInf : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖stationarySemiGrad mdp μ π ϕ θ‖ ≤ tdGradBoundSeq rInf ϕInf θ := by
  rw [stationarySemiGrad_apply]
  calc ‖∑ s : S, ∑ s' : S,
          (π s * inducedMatrix mdp μ s s') • tdSemiGrad mdp μ ϕ θ (s, s')‖
      ≤ ∑ s : S, ∑ s' : S,
          (π s * inducedMatrix mdp μ s s') * ‖tdSemiGrad mdp μ ϕ θ (s, s')‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun s _ ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun s' _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))]
    _ ≤ ∑ s : S, ∑ s' : S,
          (π s * inducedMatrix mdp μ s s') * tdGradBoundSeq rInf ϕInf θ :=
        sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (norm_tdSemiGrad_le hmdp hr hϕ_pos hϕ_bd θ (s, s'))
            (mul_nonneg (hπ_prob.nonneg s) (hP.1 s s'))
    _ = tdGradBoundSeq rInf ϕInf θ := by
        calc ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') * tdGradBoundSeq rInf ϕInf θ
            = ∑ s : S, π s * (∑ s' : S, inducedMatrix mdp μ s s') *
                tdGradBoundSeq rInf ϕInf θ := by
              refine sum_congr rfl fun s _ ↦ ?_; rw [← sum_mul, ← mul_sum]
          _ = (∑ s : S, π s) * tdGradBoundSeq rInf ϕInf θ := by
              rw [← sum_mul]; congr 1
              refine sum_congr rfl fun s _ ↦ by rw [hP.2 s, mul_one]
          _ = tdGradBoundSeq rInf ϕInf θ := by rw [hπ_prob.sum_eq_one, one_mul]

private lemma integrable_tdStepsize_sq_mul_tdGradBoundSeq_sq
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (s₀ : S)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (rInf ϕInf c : ℝ) (T k : ℕ) :
    Integrable (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
      tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2)
      (trajMeasure (inducedMatrix mdp μ) hP s₀) := by
  have heq : (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
      tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2) =
      fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        tdGradBoundSeq rInf ϕInf (tdIteratePrefix mdp μ ϕ c ϕInf T k (trajPrefix k ω)) ^ 2 := by
    ext ω; rw [tdIterate_eq_tdIteratePrefix]
  rw [heq]
  exact integrable_comp_trajPrefix _ hP s₀ k
    (fun w ↦ tdStepsize c ϕInf T k ^ 2 *
      tdGradBoundSeq rInf ϕInf (tdIteratePrefix mdp μ ϕ c ϕInf T k w) ^ 2)

/-- Martingale-difference squared-norm sum bound (`arxiv.tex`, App. F, Lemma F.2 /
`\label{lem:variance}`):
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k^2 \|\xi_k\|_2^2] \le 4 B_{t-1}$. -/
theorem integral_martingaleDiff_sq_sum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {rInf ϕInf c : ℝ} (hr : IsRewardBounded mdp μ rInf) (hc : c ≠ 0)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 * ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ ≤
    4 * varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
  intro μ₀
  have hpoint : ∀ (k : ℕ) (ω : ℕ → S),
      tdStepsize c ϕInf T k ^ 2 * ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2 ≤
        4 * (tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2) := by
    intro k ω
    rw [tdMartingaleDiff_apply]
    set θk := tdIterate mdp μ ϕ c ϕInf T ω k
    have hnorm : ‖tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)) - condSemiGrad mdp μ ϕ θk (ω k)‖ ≤
        2 * tdGradBoundSeq rInf ϕInf θk := by
      calc ‖tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)) - condSemiGrad mdp μ ϕ θk (ω k)‖
          ≤ ‖tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1))‖ + ‖condSemiGrad mdp μ ϕ θk (ω k)‖ :=
            norm_sub_le _ _
        _ ≤ tdGradBoundSeq rInf ϕInf θk + tdGradBoundSeq rInf ϕInf θk :=
            add_le_add (norm_tdSemiGrad_le hmdp hr hϕ_pos.le hϕ_bd θk _)
              (norm_condSemiGrad_le hmdp hP hr hϕ_pos.le hϕ_bd θk _)
        _ = 2 * tdGradBoundSeq rInf ϕInf θk := by ring
    have hsq : ‖tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)) - condSemiGrad mdp μ ϕ θk (ω k)‖ ^ 2 ≤
        4 * tdGradBoundSeq rInf ϕInf θk ^ 2 := by
      calc ‖_‖ ^ 2 ≤ (2 * tdGradBoundSeq rInf ϕInf θk) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)) -
              condSemiGrad mdp μ ϕ θk (ω k))]) hnorm
        _ = 4 * tdGradBoundSeq rInf ϕInf θk ^ 2 := by ring
    calc tdStepsize c ϕInf T k ^ 2 * ‖_‖ ^ 2
        ≤ tdStepsize c ϕInf T k ^ 2 * (4 * tdGradBoundSeq rInf ϕInf θk ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 4 * (tdStepsize c ϕInf T k ^ 2 * tdGradBoundSeq rInf ϕInf θk ^ 2) := by ring
  have hint_lhs : ∀ k ∈ range t,
      Integrable (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2) μ₀ := by
    intro k _
    let F : (Fin (k + 2) → S) → ℝ := fun w ↦
      let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
      tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1))) -
          condSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc)‖ ^ 2
    have heq : (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2) = fun ω ↦ F (trajPrefix (k + 1) ω) := by
      ext ω; dsimp [F]
      rw [tdMartingaleDiff_apply, tdIterate_eq_tdIteratePrefix]
      have hpref : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
        funext fun i ↦ by simp [trajPrefix_apply]
      have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
      have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
      rw [hpref, h0, h1]
    rw [heq]
    exact integrable_comp_trajPrefix _ hP s₀ (k + 1) F
  have hint_rhs := integrable_tdStepsize_sq_mul_tdGradBoundSeq_sq mdp μ hP s₀ ϕ rInf ϕInf c T
  calc ∫ ω, ∑ k ∈ range t,
          tdStepsize c ϕInf T k ^ 2 * ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀
      = ∑ k ∈ range t, ∫ ω,
          tdStepsize c ϕInf T k ^ 2 * ‖tdMartingaleDiff mdp μ ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ :=
        integral_finsetSum _ hint_lhs
    _ ≤ ∑ k ∈ range t, ∫ ω, 4 * (tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2) ∂μ₀ :=
        sum_le_sum fun k hk ↦ integral_mono (hint_lhs k hk) ((hint_rhs k).const_mul 4)
          (hpoint k)
    _ = 4 * ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ∫ ω, tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_const_mul]
    _ = 4 * varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
        rw [tdStepsize_sq_mul_tdGradBoundSeq_sq_integral_eq hP s₀ ϕ hc hϕ_pos.ne' hT t]

/-- Markovian bias squared-norm sum bound (`arxiv.tex`, App. F, Lemma F.2 /
`\label{lem:variance}`):
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k^2 \|b_k\|_2^2] \le 4 B_{t-1}$. -/
theorem integral_biasVec_sq_sum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf c : ℝ} (hr : IsRewardBounded mdp μ rInf) (hc : c ≠ 0)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 * ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ ≤
    4 * varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
  intro μ₀
  have hpoint : ∀ (k : ℕ) (ω : ℕ → S),
      tdStepsize c ϕInf T k ^ 2 * ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2 ≤
        4 * (tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2) := by
    intro k ω
    rw [tdBiasVec_apply]
    set θk := tdIterate mdp μ ϕ c ϕInf T ω k
    have hnorm : ‖condSemiGrad mdp μ ϕ θk (ω k) - stationarySemiGrad mdp μ π ϕ θk‖ ≤
        2 * tdGradBoundSeq rInf ϕInf θk := by
      calc ‖condSemiGrad mdp μ ϕ θk (ω k) - stationarySemiGrad mdp μ π ϕ θk‖
          ≤ ‖condSemiGrad mdp μ ϕ θk (ω k)‖ + ‖stationarySemiGrad mdp μ π ϕ θk‖ :=
            norm_sub_le _ _
        _ ≤ tdGradBoundSeq rInf ϕInf θk + tdGradBoundSeq rInf ϕInf θk :=
            add_le_add (norm_condSemiGrad_le hmdp hP hr hϕ_pos.le hϕ_bd θk _)
              (norm_stationarySemiGrad_le hmdp hP hπ_prob hr hϕ_pos.le hϕ_bd θk)
        _ = 2 * tdGradBoundSeq rInf ϕInf θk := by ring
    have hsq : ‖condSemiGrad mdp μ ϕ θk (ω k) - stationarySemiGrad mdp μ π ϕ θk‖ ^ 2 ≤
        4 * tdGradBoundSeq rInf ϕInf θk ^ 2 := by
      calc ‖_‖ ^ 2 ≤ (2 * tdGradBoundSeq rInf ϕInf θk) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (condSemiGrad mdp μ ϕ θk (ω k) -
              stationarySemiGrad mdp μ π ϕ θk)]) hnorm
        _ = 4 * tdGradBoundSeq rInf ϕInf θk ^ 2 := by ring
    calc tdStepsize c ϕInf T k ^ 2 * ‖_‖ ^ 2
        ≤ tdStepsize c ϕInf T k ^ 2 * (4 * tdGradBoundSeq rInf ϕInf θk ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 4 * (tdStepsize c ϕInf T k ^ 2 * tdGradBoundSeq rInf ϕInf θk ^ 2) := by ring
  have hint_lhs : ∀ k ∈ range t,
      Integrable (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2) μ₀ := by
    intro k _
    let F : (Fin (k + 1) → S) → ℝ := fun w ↦
      let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k w
      tdStepsize c ϕInf T k ^ 2 *
        ‖condSemiGrad mdp μ ϕ θk (w (Fin.last k)) - stationarySemiGrad mdp μ π ϕ θk‖ ^ 2
    have heq : (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2) = fun ω ↦ F (trajPrefix k ω) := by
      ext ω; dsimp [F]
      rw [tdBiasVec_apply, tdIterate_eq_tdIteratePrefix]
      have hlast : trajPrefix k ω (Fin.last k) = ω k := trajPrefix_apply _ _ _
      rw [hlast]
    rw [heq]
    exact integrable_comp_trajPrefix _ hP s₀ k F
  have hint_rhs := integrable_tdStepsize_sq_mul_tdGradBoundSeq_sq mdp μ hP s₀ ϕ rInf ϕInf c T
  calc ∫ ω, ∑ k ∈ range t,
          tdStepsize c ϕInf T k ^ 2 * ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀
      = ∑ k ∈ range t, ∫ ω,
          tdStepsize c ϕInf T k ^ 2 * ‖tdBiasVec mdp μ π ϕ c ϕInf T k ω‖ ^ 2 ∂μ₀ :=
        integral_finsetSum _ hint_lhs
    _ ≤ ∑ k ∈ range t, ∫ ω, 4 * (tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2) ∂μ₀ :=
        sum_le_sum fun k hk ↦ integral_mono (hint_lhs k hk) ((hint_rhs k).const_mul 4)
          (hpoint k)
    _ = 4 * ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ∫ ω, tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_const_mul]
    _ = 4 * varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
        rw [tdStepsize_sq_mul_tdGradBoundSeq_sq_integral_eq hP s₀ ϕ hc hϕ_pos.ne' hT t]

/-- Stationary semi-gradient squared-norm sum bound (`arxiv.tex`, App. F, Lemma F.2 /
`\label{lem:variance}`):
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k^2 \|\bar{g}(\theta_k)\|_2^2] \le B_{t-1}$. -/
theorem integral_stationarySemiGrad_sq_sum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {π : S → ℝ} (hπ_prob : IsProbDist π)
    {rInf ϕInf c : ℝ} (hr : IsRewardBounded mdp μ rInf) (hc : c ≠ 0)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 *
        ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2 ∂μ₀ ≤
    varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
  intro μ₀
  have hpoint : ∀ (k : ℕ) (ω : ℕ → S),
      tdStepsize c ϕInf T k ^ 2 *
        ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2 ≤
      tdStepsize c ϕInf T k ^ 2 *
        tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 := by
    intro k ω
    set θk := tdIterate mdp μ ϕ c ϕInf T ω k
    have hnorm := norm_stationarySemiGrad_le hmdp hP hπ_prob hr hϕ_pos.le hϕ_bd θk
    have hsq : ‖stationarySemiGrad mdp μ π ϕ θk‖ ^ 2 ≤ tdGradBoundSeq rInf ϕInf θk ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (stationarySemiGrad mdp μ π ϕ θk)]) hnorm
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hint_lhs : ∀ k ∈ range t,
      Integrable (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2) μ₀ := by
    intro k _
    have heq : (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2) =
        fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
          ‖stationarySemiGrad mdp μ π ϕ
            (tdIteratePrefix mdp μ ϕ c ϕInf T k (trajPrefix k ω))‖ ^ 2 := by
      ext ω; rw [tdIterate_eq_tdIteratePrefix]
    rw [heq]
    exact integrable_comp_trajPrefix _ hP s₀ k
      (fun w ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖stationarySemiGrad mdp μ π ϕ (tdIteratePrefix mdp μ ϕ c ϕInf T k w)‖ ^ 2)
  have hint_rhs := integrable_tdStepsize_sq_mul_tdGradBoundSeq_sq mdp μ hP s₀ ϕ rInf ϕInf c T
  calc ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2 ∂μ₀
      = ∑ k ∈ range t, ∫ ω, tdStepsize c ϕInf T k ^ 2 *
          ‖stationarySemiGrad mdp μ π ϕ (tdIterate mdp μ ϕ c ϕInf T ω k)‖ ^ 2 ∂μ₀ :=
        integral_finsetSum _ hint_lhs
    _ ≤ ∑ k ∈ range t, ∫ ω, tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ :=
        sum_le_sum fun k hk ↦ integral_mono (hint_lhs k hk) (hint_rhs k) (hpoint k)
    _ = ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ∫ ω, tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ :=
        sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t :=
        tdStepsize_sq_mul_tdGradBoundSeq_sq_integral_eq hP s₀ ϕ hc hϕ_pos.ne' hT t

/-- Sample semi-gradient squared-norm bound (`arxiv.tex`, App. F, Lemma F.2 /
`\label{lem:variance}`):
$\mathbb{E}[\sum_{k=0}^{t-1} \eta_k^2 \|g(\theta_k, Z_k)\|_2^2] \le B_{t-1}$. -/
theorem integral_tdSemiGrad_sq_sum_le
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    (s₀ : S) {rInf ϕInf c : ℝ} (hr : IsRewardBounded mdp μ rInf) (hc : c ≠ 0)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 < ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    {T : ℕ} (hT : 2 ≤ T) (t : ℕ) :
    let μ₀ := trajMeasure (inducedMatrix mdp μ) hP s₀
    ∫ ω, ∑ k ∈ range t,
      tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ ≤
    varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t := by
  intro μ₀
  have hpoint : ∀ (k : ℕ) (ω : ℕ → S),
      tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2 ≤
      tdStepsize c ϕInf T k ^ 2 *
        tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 := by
    intro k ω
    set θk := tdIterate mdp μ ϕ c ϕInf T ω k
    have hnorm := norm_tdSemiGrad_le hmdp hr hϕ_pos.le hϕ_bd θk (ω k, ω (k + 1))
    have hsq : ‖tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1))‖ ^ 2 ≤ tdGradBoundSeq rInf ϕInf θk ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (tdSemiGrad mdp μ ϕ θk (ω k, ω (k + 1)))]) hnorm
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hint_lhs : ∀ k ∈ range t,
      Integrable (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2) μ₀ := by
    intro k _
    let F : (Fin (k + 2) → S) → ℝ := fun w ↦
      let θk := tdIteratePrefix mdp μ ϕ c ϕInf T k (fun i ↦ w i.castSucc)
      tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ θk (w (Fin.last k).castSucc, w (Fin.last (k + 1)))‖ ^ 2
    have heq : (fun ω ↦ tdStepsize c ϕInf T k ^ 2 *
        ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2) =
        fun ω ↦ F (trajPrefix (k + 1) ω) := by
      ext ω; dsimp [F]
      rw [tdIterate_eq_tdIteratePrefix]
      have hpref : (fun i : Fin (k + 1) ↦ trajPrefix (k + 1) ω i.castSucc) = trajPrefix k ω :=
        funext fun i ↦ by simp [trajPrefix_apply]
      have h0 : trajPrefix (k + 1) ω (Fin.last k).castSucc = ω k := trajPrefix_apply _ _ _
      have h1 : trajPrefix (k + 1) ω (Fin.last (k + 1)) = ω (k + 1) := trajPrefix_apply _ _ _
      rw [hpref, h0, h1]
    rw [heq]
    exact integrable_comp_trajPrefix _ hP s₀ (k + 1) F
  have hint_rhs := integrable_tdStepsize_sq_mul_tdGradBoundSeq_sq mdp μ hP s₀ ϕ rInf ϕInf c T
  calc ∫ ω, ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀
      = ∑ k ∈ range t, ∫ ω, tdStepsize c ϕInf T k ^ 2 *
          ‖tdSemiGrad mdp μ ϕ (tdIterate mdp μ ϕ c ϕInf T ω k) (ω k, ω (k + 1))‖ ^ 2 ∂μ₀ :=
        integral_finsetSum _ hint_lhs
    _ ≤ ∑ k ∈ range t, ∫ ω, tdStepsize c ϕInf T k ^ 2 *
          tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ :=
        sum_le_sum fun k hk ↦ integral_mono (hint_lhs k hk) (hint_rhs k) (hpoint k)
    _ = ∑ k ∈ range t, tdStepsize c ϕInf T k ^ 2 *
          ∫ ω, tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω k) ^ 2 ∂μ₀ :=
        sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ = varianceBoundSeq mdp μ hP s₀ ϕ rInf ϕInf c T t :=
        tdStepsize_sq_mul_tdGradBoundSeq_sq_integral_eq hP s₀ ϕ hc hϕ_pos.ne' hT t

/-! ### 3. Iterate Drift Bound -/

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- Triangle-inequality iterate drift bound
$\|\theta_b - \theta_a\|_2 \le \sum_{i=a}^{b-1} \eta_i \ell_i$. -/
lemma norm_tdIterate_sub_le {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} {rInf ϕInf : ℝ} (hr : IsRewardBounded mdp μ rInf)
    {ϕ : S → EuclideanSpace ℝ (Fin d)} (hϕ_pos : 0 ≤ ϕInf) (hϕ_bd : ∀ s : S, ‖ϕ s‖ ≤ ϕInf)
    (c : ℝ) (hc : 0 ≤ c) (T : ℕ) (ω : ℕ → S) {a b : ℕ} (hab : a ≤ b) :
    ‖tdIterate mdp μ ϕ c ϕInf T ω b - tdIterate mdp μ ϕ c ϕInf T ω a‖ ≤
      ∑ i ∈ Ico a b, tdStepsize c ϕInf T i *
        tdGradBoundSeq rInf ϕInf (tdIterate mdp μ ϕ c ϕInf T ω i) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; simp
    · have hab_le : a ≤ b := by omega
      have hsplit : tdIterate mdp μ ϕ c ϕInf T ω (b + 1) - tdIterate mdp μ ϕ c ϕInf T ω a =
          (tdIterate mdp μ ϕ c ϕInf T ω (b + 1) - tdIterate mdp μ ϕ c ϕInf T ω b) +
            (tdIterate mdp μ ϕ c ϕInf T ω b - tdIterate mdp μ ϕ c ϕInf T ω a) := by abel
      rw [hsplit, sum_Ico_succ_top hab_le, add_comm]
      refine (norm_add_le _ _).trans (add_le_add (ih hab_le) ?_)
      rw [tdIterate_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hη_nn : 0 ≤ tdStepsize c ϕInf T b := by
        rw [tdStepsize_apply]
        exact one_div_nonneg.mpr
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (sq_nonneg ϕInf))
            (Real.log_natCast_nonneg T))
            (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])))
            (Real.sqrt_nonneg _))
      rw [abs_of_nonneg hη_nn]
      exact mul_le_mul_of_nonneg_left
        (norm_tdSemiGrad_le hmdp hr hϕ_pos hϕ_bd _ _) hη_nn

end VarianceAndBias

end Papers.arxiv_2506_01052
