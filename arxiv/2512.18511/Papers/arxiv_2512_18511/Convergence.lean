/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johanssson, "Preference-based optimization from noisy pairwise comparisons",
   arXiv:2512.18511, https://arxiv.org/abs/2512.18511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18511/README.md.
-/

public import Papers.arxiv_2512_18511.Descent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.Analysis.Calculus.Gradient

/-!
# Repaired Stationarity Convergence Rates and Non-Vacuity Witness (`arXiv:2512.18511`)

Formalizes the telescoping average-gradient-norm bound (`2_mainresults.tex:134-146`), the explicit
non-asymptotic constant-smoothing rate, the noiseless and noisy parameter-tuned convergence rates
recovering the intended `O(T^{-1/2})` and `O(T^{-1/2} + σ + √σ_f)` stationarity guarantees for
Theorem 1 (`2_mainresults.tex:42-47, 147-151`), and a concrete non-degenerate stochastic objective
on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all main-theorem assumptions:

1. **Exact telescoping bound
   (`Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound`)**: repairs the off-by-one upper
   endpoint `F(x_T)` in `2_mainresults.tex:138, 144` to `F(x_{T+1})`, proving
   `avgExpectedGradNorm ≤ δ (E[F(x_1)] - E[F(x_{T+1})]) / (κ_d η d T) +
   κ_d⁻¹ (L δ + σ + (4 σ_f + L η d / 2) / δ)` and the paper's relaxed `4 σ_f + L η d` numerator
   (`Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound_paper_form`).
2. **Bounded-below non-asymptotic stationarity bounds**:
   - `Papers.arxiv_2512_18511.comparisonSGD_bounded_below_rate`: general `(δ, η)` non-asymptotic
     bound under `∀ x, Fmin ≤ expectedObjective f D x`, bounding `E[F(x_1)] - E[F(x_{T+1})]`
     explicitly in terms of the initial suboptimality `F(x_0) - Fmin` and one-step displacement
     `η d / δ`.
   - `Papers.arxiv_2512_18511.comparisonSGD_const_delta_rate`: explicit
     `O(T^{-1/2} + L δ + σ + σ_f / δ)` bound under the paper's choice `η = (Real.sqrt T)⁻¹` and
     constant `δ > 0`.
   - `Papers.arxiv_2512_18511.comparisonSGD_noiseless_tuned_rate`: noiseless (`σ = σ_f = 0`)
     `O(T^{-1/2})` stationarity rate under `η = (T : ℝ)⁻¹` and `δ = (Real.sqrt T)⁻¹`
     (`2_mainresults.tex:151`).
   - `Papers.arxiv_2512_18511.comparisonSGD_noisy_tuned_rate`: noisy `O(T^{-1/2} + σ + √σ_f)`
     stationarity rate under `η = (T : ℝ)⁻¹` and `δ = Real.sqrt (σf + (T : ℝ)⁻¹)`.
3. **Intended-domain joint non-vacuity witness
   (`Papers.arxiv_2512_18511.exists_fin2_noisy_comparisonSGD_witness`)**: explicit
   `EuclideanSpace ℝ (Fin 2)` stochastic objective `f(x, b) = ‖x‖^2 / 2 ± (sin (x_0) + 1)` under
   uniform Bernoulli noise (`L = 2 > 0`, `σ = 1 > 0`, `σ_f = 2 > 0`, `F(x) = ‖x‖^2 / 2 ≥ 0`)
   realized on `Papers.arxiv_2512_18511.comparisonSGDCanonicalMeasure`.

## Main declarations

* `Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound`,
  `Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound_paper_form`.
* `Papers.arxiv_2512_18511.comparisonSGD_bounded_below_rate`,
  `Papers.arxiv_2512_18511.comparisonSGD_const_delta_rate`,
  `Papers.arxiv_2512_18511.comparisonSGD_noiseless_tuned_rate`,
  `Papers.arxiv_2512_18511.comparisonSGD_noisy_tuned_rate`.
* `Papers.arxiv_2512_18511.exists_fin2_noisy_comparisonSGD_witness`.

## Source correspondence

From `2_mainresults.tex` (compiled LaTeX strictly before
`\end{document}`):

* `2_mainresults.tex:134-146` (telescoping sum and division by `c_d η d T`):
  `Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound`,
  `Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound_paper_form`.
* `2_mainresults.tex:42-47, 147-150` (Theorem 1 convergence rate):
  `Papers.arxiv_2512_18511.comparisonSGD_bounded_below_rate`,
  `Papers.arxiv_2512_18511.comparisonSGD_const_delta_rate`,
  `Papers.arxiv_2512_18511.comparisonSGD_noisy_tuned_rate`,
  `Papers.arxiv_2512_18511.exists_fin2_noisy_comparisonSGD_witness`.
* `2_mainresults.tex:151` (deterministic / noiseless specialization `σ = σ_f = 0`):
  `Papers.arxiv_2512_18511.comparisonSGD_noiseless_tuned_rate`.

## Formalization notes

See `Papers/arxiv_2512_18511/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2512_18511/Errata.lean`:
1. `2_mainresults.tex:138, 144` telescopes `\sum_{t=1}^T (E[F(x_t)] - E[F(x_{t+1})])` to
   `E[F(x_1)] - E[F(x_T)]` instead of `E[F(x_1)] - E[F(x_{T+1})]`.
2. Theorem 1 (`2_mainresults.tex:42-47, 147-151`) omits a lower bound on `F` and selects constant
   `δ > 0` with `η = T^{-1/2}`, which leaves an irreducible `L δ / κ_d` smoothing floor even when
   `F ≥ 0`, `x_0 = 0`, and `σ = σ_f = 0`. `comparisonSGD_const_delta_rate` proves the exact
   constant-`δ` bound, while `comparisonSGD_noiseless_tuned_rate` and
   `comparisonSGD_noisy_tuned_rate` prove the repaired vanishing-stationarity rates under tuned
   `(δ, η)` and lower-bounded `F`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18511

open Filter InnerProductSpace MeasureTheory Metric Module PaperLib.Optimization
  ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Repaired telescoping inequality (`2_mainresults.tex:134-146`) -/

section TelescopingAndRates

variable {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]

private lemma sum_Icc_one_sub_succ (a : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 1 + k := Nat.le_add_right 1 k
    have hsplit : Finset.Icc 1 (1 + (k + 1)) =
        insert (1 + k + 1) (Finset.Icc 1 (1 + k)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : 1 + k + 1 ∉ Finset.Icc 1 (1 + k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih h1, show 1 + (k + 1) + 1 = 1 + k + 1 + 1 by omega]
    ring

private lemma inv_cast_le_inv_sqrt_of_one_le {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ ≤ (Real.sqrt (T : ℝ))⁻¹ ∧ (Real.sqrt (T : ℝ))⁻¹ ≤ 1 := by
  have hT_r : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT_r
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt (T : ℝ) := by simpa using Real.sqrt_le_sqrt hT_r
  have hsqT : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  exact ⟨inv_anti₀ hsqrt_pos (by nlinarith [hsqrt_ge_one, hsqT]),
    inv_le_one_of_one_le₀ hsqrt_ge_one⟩

/-- Telescoping bound on the average expected gradient norm: for `1 ≤ T`, `0 < δ`, and `0 < η`,
`avgExpectedGradNorm ≤ δ (E[F(x_1)] - E[F(x_{T+1})]) / (κ_d η d T) +
κ_d⁻¹ (L δ + σ + (4 σ_f + L η d / 2) / δ)`. -/
theorem comparisonSGD_telescoping_bound [Nontrivial E] {L σ σf δ η : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ : 0 < δ) (hη : 0 < η) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P (comparisonSGDIterate f δ η x₀ u ξ ζ) T ≤
      δ * ((∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P) -
            ∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω) ∂P) /
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ)) +
        (sphericalAbsMomentConst (finrank ℝ E))⁻¹ *
          (L * δ + σ + (4 * σf + L * η * (finrank ℝ E : ℝ) / 2) / δ) := by
  set x := comparisonSGDIterate f δ η x₀ u ξ ζ
  set F := expectedObjective f D
  set d := finrank ℝ E
  set κ := sphericalAbsMomentConst d
  have hd_pos : 0 < d := finrank_pos
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hκ_pos : 0 < κ := sphericalAbsMomentConst_pos hd_pos
  set α : ℝ := κ * η * (d : ℝ) / δ
  set err : ℝ := η * (d : ℝ) * L + η * (d : ℝ) * σ / δ + 4 * η * (d : ℝ) * σf / δ ^ 2 +
    L * η ^ 2 * (d : ℝ) ^ 2 / (2 * δ ^ 2)
  let a : ℕ → ℝ := fun t ↦ ∫ ω, F (x t ω) ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradient F (x t ω)‖ ∂P
  have hstep : ∀ t ∈ Finset.Icc 1 T, α * G t ≤ (a t - a (t + 1)) + err := fun t _ ↦ by
    have hle := comparisonSGD_expected_cost_step_le hδ hη.le hs hv hsamp x₀ t
    dsimp only [x, F, d, κ, α, err, a, G] at hle ⊢
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_Icc_one_sub_succ a T hT, Finset.sum_const,
    Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hαT_pos : 0 < α * (T : ℝ) := mul_pos (div_pos (mul_pos (mul_pos hκ_pos hη) hd_r) hδ) hT_r
  have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t ≤
      ((a 1 - a (T + 1)) + (T : ℝ) * err) / (α * (T : ℝ)) := by
    rw [le_div_iff₀ hαT_pos]
    have hlhs : ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t) * (α * (T : ℝ)) =
        α * ∑ t ∈ Finset.Icc 1 T, G t := by
      field_simp [hT_r.ne']
    rwa [hlhs]
  rw [avgExpectedGradNorm_def]
  refine hdiv.trans_eq ?_
  dsimp only [α, err, a]
  field_simp [hκ_pos.ne', hη.ne', hd_r.ne', hT_r.ne', hδ.ne']
  ring

/-- Relaxed form of `Papers.arxiv_2512_18511.comparisonSGD_telescoping_bound` with numerator
`4 * σf + L * η * d` (dropping the factor `1 / 2` on `L * η * d`). -/
theorem comparisonSGD_telescoping_bound_paper_form [Nontrivial E] {L σ σf δ η : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ : 0 < δ) (hη : 0 < η) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P (comparisonSGDIterate f δ η x₀ u ξ ζ) T ≤
      δ * ((∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P) -
            ∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω) ∂P) /
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ)) +
        (sphericalAbsMomentConst (finrank ℝ E))⁻¹ *
          (L * δ + σ + (4 * σf + L * η * (finrank ℝ E : ℝ)) / δ) := by
  have htight := comparisonSGD_telescoping_bound hT hδ hη hs hv hsamp x₀
  refine htight.trans ?_
  have hκ_nn : 0 ≤ (sphericalAbsMomentConst (finrank ℝ E))⁻¹ :=
    inv_nonneg.2 (sphericalAbsMomentConst_nonneg _)
  have hLηd : 0 ≤ L * η * (finrank ℝ E : ℝ) :=
    mul_nonneg (mul_nonneg hs.nonneg hη.le) (Nat.cast_nonneg _)
  have hnum : (4 * σf + L * η * (finrank ℝ E : ℝ) / 2) / δ ≤
      (4 * σf + L * η * (finrank ℝ E : ℝ)) / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hnum (L * δ + σ)) hκ_nn
  linarith

private lemma expectedObjective_step_one_le {L σ σf δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    ∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P ≤
      expectedObjective f D x₀ +
        ‖gradient (expectedObjective f D) x₀‖ * (η * (finrank ℝ E : ℝ) / δ) +
        L / 2 * (η * (finrank ℝ E : ℝ) / δ) ^ 2 := by
  set F := expectedObjective f D
  set d := finrank ℝ E
  let B : ℝ := F x₀ + ‖gradient F x₀‖ * (η * (d : ℝ) / δ) + L / 2 * (η * (d : ℝ) / δ) ^ 2
  have hsm := hs.hasLipschitzGrad_expectedObjective hv
  have hint1 : Integrable (fun ω ↦ F (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω)) P :=
    integrable_expectedObjective_comparisonSGDIterate hs hv hsamp δ η x₀ 1
  have hpt : ∀ ω : Ω, F (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ≤ B := fun ω ↦ by
    rw [comparisonSGDIterate_succ, comparisonSGDIterate_zero]
    set x1 := comparisonSGDStep f δ η x₀ (u 0 ω, ξ 0 ω, ζ 0 ω)
    have hquad := hsm.apply_le_add_inner_add_div_norm_sq x₀ x1
    have hnorm : ‖x1 - x₀‖ = η * (d : ℝ) / δ := by
      have hn := norm_comparisonSGDStep_sub f δ η x₀ (u 0 ω, ξ 0 ω, ζ 0 ω)
      rw [abs_of_pos hη, abs_of_pos hδ] at hn
      exact hn.trans (mul_div_assoc η (d : ℝ) δ).symm
    have hcs : ⟪gradient F x₀, x1 - x₀⟫ ≤ ‖gradient F x₀‖ * (η * (d : ℝ) / δ) := by
      calc ⟪gradient F x₀, x1 - x₀⟫ ≤ ‖gradient F x₀‖ * ‖x1 - x₀‖ := real_inner_le_norm _ _
        _ = ‖gradient F x₀‖ * (η * (d : ℝ) / δ) := by rw [hnorm]
    rw [hnorm] at hquad
    dsimp only [B]
    linarith
  calc ∫ ω, F (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P
      ≤ ∫ _ω, B ∂P := integral_mono hint1 (integrable_const B) hpt
    _ = B := by simp [B]

/-- **General non-asymptotic convergence bound under a lower-bounded objective:** if
`∀ x, Fmin ≤ expectedObjective f D x`, then for any `1 ≤ T`, `0 < δ`, and `0 < η`,
`avgExpectedGradNorm` is bounded explicitly in terms of `F x₀ - Fmin`, `‖∇F x₀‖`, `T`, `δ`, `η`,
`L`, `σ`, and `σf` without referencing random future iterates in the right-hand side. -/
theorem comparisonSGD_bounded_below_rate [Nontrivial E] {L σ σf Fmin δ η : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ : 0 < δ) (hη : 0 < η) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    (hlow : ∀ x : E, Fmin ≤ expectedObjective f D x)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P (comparisonSGDIterate f δ η x₀ u ξ ζ) T ≤
      δ * (expectedObjective f D x₀ - Fmin) /
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ)) +
        (‖gradient (expectedObjective f D) x₀‖ + L * η * (finrank ℝ E : ℝ) / (2 * δ)) /
          (sphericalAbsMomentConst (finrank ℝ E) * (T : ℝ)) +
        (sphericalAbsMomentConst (finrank ℝ E))⁻¹ *
          (L * δ + σ + (4 * σf + L * η * (finrank ℝ E : ℝ) / 2) / δ) := by
  have htel := comparisonSGD_telescoping_bound hT hδ hη hs hv hsamp x₀
  have hx1_le := expectedObjective_step_one_le hδ hη hs hv hsamp x₀
  have hd_r : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hκ_pos : 0 < sphericalAbsMomentConst (finrank ℝ E) := sphericalAbsMomentConst_pos finrank_pos
  have hint_end : Integrable
      (fun ω ↦ expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω)) P :=
    integrable_expectedObjective_comparisonSGDIterate hs hv hsamp δ η x₀ (T + 1)
  have hxT_ge : Fmin ≤ ∫ ω, expectedObjective f D
      (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω) ∂P := by
    calc Fmin = ∫ _ω : Ω, Fmin ∂P := by simp
      _ ≤ _ := integral_mono (integrable_const Fmin) hint_end
          fun ω ↦ hlow (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω)
  have hdiff_le :
      (∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P) -
        ∫ ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (T + 1) ω) ∂P ≤
      (expectedObjective f D x₀ - Fmin) +
        ‖gradient (expectedObjective f D) x₀‖ * (η * (finrank ℝ E : ℝ) / δ) +
        L / 2 * (η * (finrank ℝ E : ℝ) / δ) ^ 2 := by linarith
  have hden_pos : 0 < sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ) :=
    mul_pos (mul_pos (mul_pos hκ_pos hη) hd_r) hT_r
  have hquot := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiff_le hδ.le) hden_pos.le
  have hsplit :
      δ * ((expectedObjective f D x₀ - Fmin) +
            ‖gradient (expectedObjective f D) x₀‖ * (η * (finrank ℝ E : ℝ) / δ) +
            L / 2 * (η * (finrank ℝ E : ℝ) / δ) ^ 2) /
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ)) =
        δ * (expectedObjective f D x₀ - Fmin) /
            (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) * (T : ℝ)) +
          (‖gradient (expectedObjective f D) x₀‖ + L * η * (finrank ℝ E : ℝ) / (2 * δ)) /
            (sphericalAbsMomentConst (finrank ℝ E) * (T : ℝ)) := by
    field_simp [hκ_pos.ne', hη.ne', hd_r.ne', hT_r.ne', hδ.ne']
    ring
  linarith

private lemma init_grad_step_term_le {L δ η κ gNorm : ℝ} {T d : ℕ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hκ : 0 < κ) (hg0 : 0 ≤ gNorm) (hT : 1 ≤ T)
    (hratio : η / δ ≤ 1) :
    (gNorm + L * η * (d : ℝ) / (2 * δ)) / (κ * (T : ℝ)) ≤
      (gNorm / κ + L * (d : ℝ) / (2 * κ)) * (Real.sqrt (T : ℝ))⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hinv_T := (inv_cast_le_inv_sqrt_of_one_le hT).1
  have hsub : L * η * (d : ℝ) / (2 * δ) ≤ L * (d : ℝ) / 2 := by
    have heq : L * η * (d : ℝ) / (2 * δ) = (L * (d : ℝ) / 2) * (η / δ) := by
      field_simp [hδ.ne']
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) hratio
  have hprod : (gNorm + L * η * (d : ℝ) / (2 * δ)) * (T : ℝ)⁻¹ ≤
      (gNorm + L * (d : ℝ) / 2) * (Real.sqrt (T : ℝ))⁻¹ :=
    mul_le_mul (by linarith) hinv_T (inv_nonneg.2 hT_pos.le) (by positivity)
  have hdiv := mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hκ.le)
  have hl : κ⁻¹ * ((gNorm + L * η * (d : ℝ) / (2 * δ)) * (T : ℝ)⁻¹) =
      (gNorm + L * η * (d : ℝ) / (2 * δ)) / (κ * (T : ℝ)) := by
    field_simp [hκ.ne', hT_pos.ne']
  have hr : κ⁻¹ * ((gNorm + L * (d : ℝ) / 2) * (Real.sqrt (T : ℝ))⁻¹) =
      (gNorm / κ + L * (d : ℝ) / (2 * κ)) * (Real.sqrt (T : ℝ))⁻¹ := by
    field_simp [hκ.ne']
  rwa [hl, hr] at hdiv

/-- Constant-smoothing convergence bound (`η = (Real.sqrt T)⁻¹`, `0 < δ`): when `F` is bounded
below by `Fmin`, the average expected gradient norm satisfies
`avgExpectedGradNorm ≤ C / √T + κ_d⁻¹ (L δ + σ + 4 σ_f / δ)`. -/
theorem comparisonSGD_const_delta_rate [Nontrivial E] {L σ σf Fmin δ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hδ : 0 < δ) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    (hlow : ∀ x : E, Fmin ≤ expectedObjective f D x)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P (comparisonSGDIterate f δ (Real.sqrt (T : ℝ))⁻¹ x₀ u ξ ζ) T ≤
      (δ * (expectedObjective f D x₀ - Fmin) /
            (sphericalAbsMomentConst (finrank ℝ E) * (finrank ℝ E : ℝ)) +
          ‖gradient (expectedObjective f D) x₀‖ / sphericalAbsMomentConst (finrank ℝ E) +
          L * (finrank ℝ E : ℝ) / (sphericalAbsMomentConst (finrank ℝ E) * δ)) *
          (Real.sqrt (T : ℝ))⁻¹ +
        (sphericalAbsMomentConst (finrank ℝ E))⁻¹ * (L * δ + σ + 4 * σf / δ) := by
  set η : ℝ := (Real.sqrt (T : ℝ))⁻¹; set F := expectedObjective f D
  set d := finrank ℝ E; set κ := sphericalAbsMomentConst d
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hκ_pos : 0 < κ := sphericalAbsMomentConst_pos finrank_pos
  have hbase := comparisonSGD_bounded_below_rate hT hδ (inv_pos.2 hsqrt_pos) hs hv hlow hsamp x₀
  have hsqT : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have h1 : δ * (F x₀ - Fmin) / (κ * η * (d : ℝ) * (T : ℝ)) =
      (δ * (F x₀ - Fmin) / (κ * (d : ℝ))) * η := by
    dsimp only [η]
    field_simp [hκ_pos.ne', hd_r.ne', hsqrt_pos.ne', hT_pos.ne']
    rw [hsqT]
  have h2 : (‖gradient F x₀‖ + L * η * (d : ℝ) / (2 * δ)) / (κ * (T : ℝ)) ≤
      (‖gradient F x₀‖ / κ + L * (d : ℝ) / (2 * κ * δ)) * η := by
    have hinv := inv_cast_le_inv_sqrt_of_one_le hT
    have hinner : L * η * (d : ℝ) / (2 * δ) ≤ L * 1 * (d : ℝ) / (2 * δ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv.2 hs.nonneg) hd_r.le)
        (by positivity)
    have hprod : (‖gradient F x₀‖ + L * η * (d : ℝ) / (2 * δ)) * (T : ℝ)⁻¹ ≤
        (‖gradient F x₀‖ + L * 1 * (d : ℝ) / (2 * δ)) * η :=
      mul_le_mul (by linarith) hinv.1 (inv_nonneg.2 hT_pos.le)
        (by have := hs.nonneg; positivity)
    have hdiv_κ := mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hκ_pos.le)
    have hlhs : κ⁻¹ * ((‖gradient F x₀‖ + L * η * (d : ℝ) / (2 * δ)) * (T : ℝ)⁻¹) =
        (‖gradient F x₀‖ + L * η * (d : ℝ) / (2 * δ)) / (κ * (T : ℝ)) := by
      field_simp [hκ_pos.ne', hT_pos.ne']
    have hrhs : κ⁻¹ * ((‖gradient F x₀‖ + L * 1 * (d : ℝ) / (2 * δ)) * η) =
        (‖gradient F x₀‖ / κ + L * (d : ℝ) / (2 * κ * δ)) * η := by
      field_simp [hκ_pos.ne', hδ.ne']
    rwa [hlhs, hrhs] at hdiv_κ
  have h3 : κ⁻¹ * (L * δ + σ + (4 * σf + L * η * (d : ℝ) / 2) / δ) =
      κ⁻¹ * (L * δ + σ + 4 * σf / δ) + (L * (d : ℝ) / (2 * κ * δ)) * η := by
    field_simp [hκ_pos.ne', hδ.ne']
    ring
  have hcomb : (‖gradient F x₀‖ / κ + L * (d : ℝ) / (2 * κ * δ)) * η +
        (L * (d : ℝ) / (2 * κ * δ)) * η =
      (‖gradient F x₀‖ / κ + L * (d : ℝ) / (κ * δ)) * η := by
    field_simp [hκ_pos.ne', hδ.ne']
    ring
  linarith

/-- Noiseless `O(T^{-1/2})` stationarity rate: when `σ = 0`, `σf = 0`, and `F` is bounded below by
`Fmin`, selecting `η = (T : ℝ)⁻¹` and `δ = (Real.sqrt T)⁻¹` yields `avgExpectedGradNorm ≤ C / √T`
for all `T ≥ 1`. -/
theorem comparisonSGD_noiseless_tuned_rate [Nontrivial E] {L Fmin : ℝ} {T : ℕ} (hT : 1 ≤ T)
    {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance 0 0 f D)
    (hlow : ∀ x : E, Fmin ≤ expectedObjective f D x)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P
        (comparisonSGDIterate f (Real.sqrt (T : ℝ))⁻¹ (T : ℝ)⁻¹ x₀ u ξ ζ) T ≤
      ((expectedObjective f D x₀ - Fmin) /
            (sphericalAbsMomentConst (finrank ℝ E) * (finrank ℝ E : ℝ)) +
          ‖gradient (expectedObjective f D) x₀‖ / sphericalAbsMomentConst (finrank ℝ E) +
          L * (1 + (finrank ℝ E : ℝ)) / sphericalAbsMomentConst (finrank ℝ E)) *
        (Real.sqrt (T : ℝ))⁻¹ := by
  set δ : ℝ := (Real.sqrt (T : ℝ))⁻¹; set η : ℝ := (T : ℝ)⁻¹
  set F := expectedObjective f D; set d := finrank ℝ E; set κ := sphericalAbsMomentConst d
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hκ_pos : 0 < κ := sphericalAbsMomentConst_pos finrank_pos
  have hbase := comparisonSGD_bounded_below_rate hT (inv_pos.2 hsqrt_pos) (inv_pos.2 hT_pos)
    hs hv hlow hsamp x₀
  have hsqT : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have ht1 : δ * (F x₀ - Fmin) / (κ * η * (d : ℝ) * (T : ℝ)) =
      ((F x₀ - Fmin) / (κ * (d : ℝ))) * δ := by
    dsimp only [δ, η]
    field_simp [hκ_pos.ne', hd_r.ne', hT_pos.ne', hsqrt_pos.ne']
  have hratio : η / δ ≤ 1 := by
    have heq : η / δ = (Real.sqrt (T : ℝ))⁻¹ := by
      dsimp only [δ, η]
      field_simp [hT_pos.ne', hsqrt_pos.ne']
      rw [hsqT]
    rw [heq]
    exact (inv_cast_le_inv_sqrt_of_one_le hT).2
  have ht2 := init_grad_step_term_le (d := d) hs.nonneg (inv_pos.2 hsqrt_pos) hκ_pos
    (norm_nonneg (gradient F x₀)) hT hratio
  have ht3 : κ⁻¹ * (L * δ + 0 + (4 * 0 + L * η * (d : ℝ) / 2) / δ) =
      (L / κ + L * (d : ℝ) / (2 * κ)) * δ := by
    dsimp only [δ, η]
    field_simp [hκ_pos.ne', hT_pos.ne', hsqrt_pos.ne']
    rw [hsqT]
    ring
  have hsum : ((F x₀ - Fmin) / (κ * (d : ℝ))) * δ +
        (‖gradient F x₀‖ / κ + L * (d : ℝ) / (2 * κ)) * δ +
        (L / κ + L * (d : ℝ) / (2 * κ)) * δ =
      ((F x₀ - Fmin) / (κ * (d : ℝ)) + ‖gradient F x₀‖ / κ +
        L * (1 + (d : ℝ)) / κ) * δ := by
    field_simp [hκ_pos.ne', hd_r.ne']
    ring
  linarith

/-- Parameter-tuned noisy `O(T^{-1/2} + σ + √σ_f)` stationarity rate: under
`∀ x, Fmin ≤ expectedObjective f D x`, selecting `η = (T : ℝ)⁻¹` and
`δ = Real.sqrt (σf + (T : ℝ)⁻¹)` achieves `avgExpectedGradNorm = O(T^{-1/2} + σ + √σ_f)` uniformly
for all `T ≥ 1`. -/
theorem comparisonSGD_noisy_tuned_rate [Nontrivial E] {L σ σf Fmin : ℝ} {T : ℕ} (hT : 1 ≤ T)
    {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    (hlow : ∀ x : E, Fmin ≤ expectedObjective f D x)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) :
    avgExpectedGradNorm f D P
        (comparisonSGDIterate f (Real.sqrt (σf + (T : ℝ)⁻¹)) (T : ℝ)⁻¹ x₀ u ξ ζ) T ≤
      ((expectedObjective f D x₀ - Fmin) /
            (sphericalAbsMomentConst (finrank ℝ E) * (finrank ℝ E : ℝ)) +
          ‖gradient (expectedObjective f D) x₀‖ / sphericalAbsMomentConst (finrank ℝ E) +
          L * (1 + (finrank ℝ E : ℝ)) / sphericalAbsMomentConst (finrank ℝ E)) *
          (Real.sqrt (T : ℝ))⁻¹ +
        (sphericalAbsMomentConst (finrank ℝ E))⁻¹ * σ +
        ((expectedObjective f D x₀ - Fmin) /
            (sphericalAbsMomentConst (finrank ℝ E) * (finrank ℝ E : ℝ)) +
          (L + 4) / sphericalAbsMomentConst (finrank ℝ E)) * Real.sqrt σf := by
  set δ : ℝ := Real.sqrt (σf + (T : ℝ)⁻¹)
  set η : ℝ := (T : ℝ)⁻¹
  set F := expectedObjective f D
  set d := finrank ℝ E
  set κ := sphericalAbsMomentConst d
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hσf_nn : 0 ≤ σf := hv.sigmaF_nonneg
  have hrad_pos : 0 < σf + (T : ℝ)⁻¹ := add_pos_of_nonneg_of_pos hσf_nn (inv_pos.2 hT_pos)
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 hrad_pos
  have hκ_pos : 0 < κ := sphericalAbsMomentConst_pos finrank_pos
  have hbase := comparisonSGD_bounded_below_rate hT hδ_pos (inv_pos.2 hT_pos) hs hv hlow hsamp x₀
  have hgap_nn : 0 ≤ F x₀ - Fmin := sub_nonneg.2 (hlow x₀)
  have hsqT : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hsqrt_invT : Real.sqrt ((T : ℝ)⁻¹) = (Real.sqrt (T : ℝ))⁻¹ := Real.sqrt_inv (T : ℝ)
  have hδ_le_sum : δ ≤ Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹ := by
    have hsq_le : δ ^ 2 ≤ (Real.sqrt σf + Real.sqrt ((T : ℝ)⁻¹)) ^ 2 := by
      have hl : δ ^ 2 = σf + (T : ℝ)⁻¹ := Real.sq_sqrt hrad_pos.le
      have hr : (Real.sqrt σf + Real.sqrt ((T : ℝ)⁻¹)) ^ 2 =
          σf + (T : ℝ)⁻¹ + 2 * Real.sqrt σf * Real.sqrt ((T : ℝ)⁻¹) := by
        have h1 : (Real.sqrt σf) ^ 2 = σf := Real.sq_sqrt hσf_nn
        have h2 : (Real.sqrt ((T : ℝ)⁻¹)) ^ 2 = (T : ℝ)⁻¹ :=
          Real.sq_sqrt (inv_nonneg.2 hT_pos.le)
        nlinarith
      rw [hl, hr]
      nlinarith [Real.sqrt_nonneg σf, Real.sqrt_nonneg ((T : ℝ)⁻¹)]
    have hnn_r : 0 ≤ Real.sqrt σf + Real.sqrt ((T : ℝ)⁻¹) := by positivity
    have hle : δ ≤ Real.sqrt σf + Real.sqrt ((T : ℝ)⁻¹) := by nlinarith [hδ_pos.le]
    rwa [hsqrt_invT] at hle
  have hδ_ge_inv_sqrtT : (Real.sqrt (T : ℝ))⁻¹ ≤ δ := by
    rw [← hsqrt_invT]
    exact Real.sqrt_le_sqrt (by linarith)
  have hδ_ge_sqrt_σf : Real.sqrt σf ≤ δ :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (inv_nonneg.2 hT_pos.le))
  have hσf_div_δ : σf / δ ≤ Real.sqrt σf := by
    by_cases hσf0 : σf = 0
    · simp [hσf0]
    · rw [div_le_iff₀ hδ_pos]
      calc σf = Real.sqrt σf * Real.sqrt σf := (Real.mul_self_sqrt hσf_nn).symm
        _ ≤ Real.sqrt σf * δ := mul_le_mul_of_nonneg_left hδ_ge_sqrt_σf (Real.sqrt_nonneg _)
  have hη_div_δ : η / δ ≤ (Real.sqrt (T : ℝ))⁻¹ := by
    rw [div_le_iff₀ hδ_pos]
    have hprod : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = η := by
      dsimp only [η]
      field_simp [hsqrtT_pos.ne', hT_pos.ne']
      exact hsqT.symm
    calc η = (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ := hprod.symm
      _ ≤ (Real.sqrt (T : ℝ))⁻¹ * δ :=
          mul_le_mul_of_nonneg_left hδ_ge_inv_sqrtT (inv_nonneg.2 hsqrtT_pos.le)
  have hη_div_δ_le_one : η / δ ≤ 1 :=
    hη_div_δ.trans (inv_cast_le_inv_sqrt_of_one_le hT).2
  have ht1 : δ * (F x₀ - Fmin) / (κ * η * (d : ℝ) * (T : ℝ)) ≤
      ((F x₀ - Fmin) / (κ * (d : ℝ))) * (Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹) := by
    have heq : δ * (F x₀ - Fmin) / (κ * η * (d : ℝ) * (T : ℝ)) =
        ((F x₀ - Fmin) / (κ * (d : ℝ))) * δ := by
      dsimp only [η]
      field_simp [hκ_pos.ne', hd_r.ne', hT_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hδ_le_sum (div_nonneg hgap_nn (by positivity))
  have ht2 := init_grad_step_term_le (d := d) hs.nonneg hδ_pos hκ_pos
    (norm_nonneg (gradient F x₀)) hT hη_div_δ_le_one
  have ht3 : κ⁻¹ * (L * δ + σ + (4 * σf + L * η * (d : ℝ) / 2) / δ) ≤
      κ⁻¹ * (L * (Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹) + σ +
        4 * Real.sqrt σf + (L * (d : ℝ) / 2) * (Real.sqrt (T : ℝ))⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hκ_pos.le)
    have hsplit_div : (4 * σf + L * η * (d : ℝ) / 2) / δ =
        4 * (σf / δ) + (L * (d : ℝ) / 2) * (η / δ) := by
      field_simp [hδ_pos.ne']
    rw [hsplit_div]
    have hL : 0 ≤ L := hs.nonneg
    have hmL : L * δ ≤ L * (Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left hδ_le_sum hL
    have hm2 : (L * (d : ℝ) / 2) * (η / δ) ≤ (L * (d : ℝ) / 2) * (Real.sqrt (T : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hη_div_δ (by positivity)
    linarith
  have halg : ((F x₀ - Fmin) / (κ * (d : ℝ))) * (Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹) +
        (‖gradient F x₀‖ / κ + L * (d : ℝ) / (2 * κ)) * (Real.sqrt (T : ℝ))⁻¹ +
        κ⁻¹ * (L * (Real.sqrt σf + (Real.sqrt (T : ℝ))⁻¹) + σ +
          4 * Real.sqrt σf + (L * (d : ℝ) / 2) * (Real.sqrt (T : ℝ))⁻¹) =
      ((F x₀ - Fmin) / (κ * (d : ℝ)) + ‖gradient F x₀‖ / κ +
          L * (1 + (d : ℝ)) / κ) * (Real.sqrt (T : ℝ))⁻¹ +
        κ⁻¹ * σ +
        ((F x₀ - Fmin) / (κ * (d : ℝ)) + (L + 4) / κ) * Real.sqrt σf := by
    field_simp [hκ_pos.ne', hd_r.ne']
    ring
  linarith

end TelescopingAndRates

/-! ### 2. Concrete noisy non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

private def bernoulliBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_bernoulliBoolMeasure :
    IsProbabilityMeasure bernoulliBoolMeasure where
  measure_univ := by
    rw [bernoulliBoolMeasure, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.add_div,
      one_add_one_eq_two]
    exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top

private lemma integral_bernoulliBoolMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Bool → F) :
    ∫ b : Bool, g b ∂bernoulliBoolMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  dsimp only [bernoulliBoolMeasure]
  rw [integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

private def witnessNoiseSign (b : Bool) : ℝ := if b then 1 else -1

private def witnessStochasticObj (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  ‖x‖ ^ 2 / 2 + witnessNoiseSign b * (Real.sin (x 0) + 1)

private lemma coord_zero_eq_inner_single (x : EuclideanSpace ℝ (Fin 2)) :
    x 0 = ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫ := by
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma hasGradientAt_witnessStochasticObj (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ witnessStochasticObj y b)
      (x + (witnessNoiseSign b * Real.cos (x 0)) • EuclideanSpace.single 0 (1 : ℝ)) x := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hquad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) x x := by
    have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 1 0 x
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) =
        fun y ↦ ‖y‖ ^ 2 / 2 := by
      ext y; simp [div_eq_inv_mul, mul_comm]
    rwa [heq, one_smul] at hd
  have hcoord : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) e0 x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hinner : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = ⇑(innerSL ℝ e0) :=
      funext coord_zero_eq_inner_single
    have hdual : toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0 = innerSL ℝ e0 := by
      ext v; rfl
    rw [hinner, hdual]
    exact (innerSL ℝ e0).hasFDerivAt
  have hsin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
      (Real.cos (x 0) • e0) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (Real.hasDerivAt_sin (x 0)) hcoord
  have hsin1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0) + 1)
      (Real.cos (x 0) • e0) x := hsin.add_const (1 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt] at hquad hsin1 ⊢
  refine (hquad.add (hsin1.const_mul (witnessNoiseSign b))).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    inner_add_left, real_inner_smul_left]
  ring

/-- **Joint intended-domain non-vacuity witness (`EuclideanSpace ℝ (Fin 2)`):** constructs a
genuinely stochastic 2-dimensional objective `f(x, b) = ‖x‖^2 / 2 ± (sin (x_0) + 1)` under uniform
Bernoulli noise (`L = 2 > 0`, `σ = 1 > 0`, `σ_f = 2 > 0`, `F(x) = ‖x‖^2 / 2 ≥ 0`) together with
its canonical infinite-product sample space `comparisonSGDCanonicalMeasure`, verifying that all
hypotheses of `comparisonSGD_telescoping_bound`, `comparisonSGD_const_delta_rate`, and
`comparisonSGD_noisy_tuned_rate` are simultaneously satisfiable and yield explicit finite bounds. -/
theorem exists_fin2_noisy_comparisonSGD_witness :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (D : Measure Ξ) (_ : IsProbabilityMeasure D)
      (f : EuclideanSpace ℝ (Fin 2) → Ξ → ℝ),
      HasSmoothStochasticCost 2 f ∧
      HasBoundedCostVariance 1 2 f D ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), expectedObjective f D x = ‖x‖ ^ 2 / 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ expectedObjective f D x) ∧
      ∀ T : ℕ, 1 ≤ T →
        IsIIDComparisonSample D (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 2)) D)
            (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) ∧
        avgExpectedGradNorm f D (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 2)) D)
            (comparisonSGDIterate f (Real.sqrt (2 + (T : ℝ)⁻¹)) (T : ℝ)⁻¹ 0
              (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
          (6 / sphericalAbsMomentConst 2) * (Real.sqrt (T : ℝ))⁻¹ +
            (sphericalAbsMomentConst 2)⁻¹ +
            (6 / sphericalAbsMomentConst 2) * Real.sqrt 2 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hexp : ∀ x : E2,
      expectedObjective witnessStochasticObj bernoulliBoolMeasure x = ‖x‖ ^ 2 / 2 := by
    intro x
    rw [expectedObjective_def, integral_bernoulliBoolMeasure]
    change (1 / 2 : ℝ) * (‖x‖ ^ 2 / 2 + 1 * (Real.sin (x 0) + 1)) +
        (1 / 2 : ℝ) * (‖x‖ ^ 2 / 2 + (-1) * (Real.sin (x 0) + 1)) = ‖x‖ ^ 2 / 2
    ring
  have hhs : HasSmoothStochasticCost 2 witnessStochasticObj := by
    have hcoord_eq : (fun x : E2 ↦ x 0) = ⇑(innerSL ℝ e0) := funext coord_zero_eq_inner_single
    have hf_eq : ∀ b : Bool, (fun x : E2 ↦ witnessStochasticObj x b) =
        fun x : E2 ↦ ‖x‖ ^ 2 / 2 + witnessNoiseSign b * (Real.sin (innerSL ℝ e0 x) + 1) := by
      intro b; ext x; rw [← hcoord_eq]; rfl
    let idSL : E2 →L[ℝ] E2 →L[ℝ] ℝ := (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    let rank1 : E2 →L[ℝ] E2 →L[ℝ] ℝ := (innerSL ℝ e0).smulRight (innerSL ℝ e0)
    have hhess : ∀ (x : E2) (b : Bool),
        fderiv ℝ (fderiv ℝ (fun y : E2 ↦ witnessStochasticObj y b)) x =
          idSL + (-witnessNoiseSign b * Real.sin (x 0)) • rank1 := by
      intro x b
      have hfd1 : fderiv ℝ (fun y : E2 ↦ witnessStochasticObj y b) =
          fun y : E2 ↦ idSL y + (witnessNoiseSign b * Real.cos (y 0)) • innerSL ℝ e0 := by
        ext y v
        have hg := (hasGradientAt_witnessStochasticObj y b).hasFDerivAt
        rw [hg.fderiv]
        change ⟪y + (witnessNoiseSign b * Real.cos (y 0)) • e0, v⟫ =
          ⟪y, v⟫ + (witnessNoiseSign b * Real.cos (y 0)) * ⟪e0, v⟫
        rw [inner_add_left, real_inner_smul_left]
      rw [hfd1]
      have hd_id : HasFDerivAt (fun y : E2 ↦ idSL y) idSL x := idSL.hasFDerivAt
      have hd_cos : HasFDerivAt (fun y : E2 ↦ witnessNoiseSign b * Real.cos (y 0))
          ((-witnessNoiseSign b * Real.sin (x 0)) • innerSL ℝ e0) x := by
        have hc : HasFDerivAt (fun y : E2 ↦ y 0) (innerSL ℝ e0) x := by
          rw [hcoord_eq]; exact (innerSL ℝ e0).hasFDerivAt
        have hcomp := ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hc).const_mul
          (witnessNoiseSign b)
        refine hcomp.congr_fderiv ?_
        ext v
        simp only [_root_.smul_apply, smul_eq_mul]
        ring
      have hd_smul : HasFDerivAt
          (fun y : E2 ↦ (witnessNoiseSign b * Real.cos (y 0)) • innerSL ℝ e0)
          ((-witnessNoiseSign b * Real.sin (x 0)) • rank1) x := by
        refine (hd_cos.smul_const (innerSL ℝ e0)).congr_fderiv ?_
        ext v w
        simp only [rank1, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
        ring
      exact (hd_id.add hd_smul).fderiv
    refine ⟨by norm_num, fun b ↦ ?_, fun x b ↦ ?_, fun x ↦ measurable_of_finite _⟩
    · rw [hf_eq b]
      exact ((contDiff_norm_sq ℝ).div_const 2).add
        (contDiff_const.mul ((Real.contDiff_sin.comp (innerSL ℝ e0).contDiff).add contDiff_const))
    · rw [hhess x b]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [_root_.add_apply, _root_.smul_apply,
        show rank1 v = innerSL ℝ e0 v • innerSL ℝ e0 from rfl]
      have htri := norm_add_le (idSL v)
        ((-witnessNoiseSign b * Real.sin (x 0)) • (innerSL ℝ e0 v • innerSL ℝ e0))
      have hn1 : ‖idSL v‖ = ‖v‖ := innerSL_apply_norm ℝ v
      have he0_op : ‖innerSL ℝ e0‖ = 1 := by rw [innerSL_apply_norm, he0_norm]
      have hsign_abs : |-witnessNoiseSign b| = 1 := by
        cases b <;> simp [witnessNoiseSign]
      have hn2 : ‖(-witnessNoiseSign b * Real.sin (x 0)) • (innerSL ℝ e0 v • innerSL ℝ e0)‖ ≤
          ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hsign_abs,
          one_mul, he0_op, mul_one, innerSL_apply_apply]
        have hsin_le : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
        have hcs : |⟪e0, v⟫| ≤ ‖v‖ := by
          calc |⟪e0, v⟫| ≤ ‖e0‖ * ‖v‖ := abs_real_inner_le_norm e0 v
            _ = ‖v‖ := by rw [he0_norm, one_mul]
        nlinarith [abs_nonneg ⟪e0, v⟫]
      linarith
  have hhv : HasBoundedCostVariance 1 2 witnessStochasticObj bernoulliBoolMeasure := by
    have hgradF : ∀ x : E2,
        gradient (expectedObjective witnessStochasticObj bernoulliBoolMeasure) x = x := by
      intro x
      rw [show expectedObjective witnessStochasticObj bernoulliBoolMeasure =
        fun y : E2 ↦ ‖y‖ ^ 2 / 2 from funext hexp]
      have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := E2) 1 0 x
      have heq : (fun y : E2 ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = fun y ↦ ‖y‖ ^ 2 / 2 := by
        ext y; simp [div_eq_inv_mul, mul_comm]
      rw [heq, one_smul] at hd
      exact hd.gradient
    refine ⟨zero_le_one, by norm_num, fun x ↦ ⟨MemLp.of_discrete, MemLp.of_discrete, ?_, ?_⟩⟩
    · have hgrad_b : ∀ b : Bool,
          gradient (fun y : E2 ↦ witnessStochasticObj y b) x =
            x + (witnessNoiseSign b * Real.cos (x 0)) • e0 :=
        fun b ↦ (hasGradientAt_witnessStochasticObj x b).gradient
      rw [integral_bernoulliBoolMeasure, hgrad_b true, hgrad_b false, hgradF x]
      have hcos_sq : (Real.cos (x 0)) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 0)
      have ht : ‖(x + (witnessNoiseSign true * Real.cos (x 0)) • e0) - x‖ ^ 2 =
          (Real.cos (x 0)) ^ 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
        simp [witnessNoiseSign]
      have hf : ‖(x + (witnessNoiseSign false * Real.cos (x 0)) • e0) - x‖ ^ 2 =
          (Real.cos (x 0)) ^ 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, sq_abs]
        simp [witnessNoiseSign]
      rw [ht, hf]
      simp only [smul_eq_mul]
      linarith
    · rw [integral_bernoulliBoolMeasure, hexp x]
      have hval : ((1 / 2 : ℝ) • witnessStochasticObj x true ^ 2 +
            (1 / 2 : ℝ) • witnessStochasticObj x false ^ 2) - (‖x‖ ^ 2 / 2) ^ 2 =
          (Real.sin (x 0) + 1) ^ 2 := by
        change (1 / 2 : ℝ) * (‖x‖ ^ 2 / 2 + 1 * (Real.sin (x 0) + 1)) ^ 2 +
            (1 / 2 : ℝ) * (‖x‖ ^ 2 / 2 + (-1) * (Real.sin (x 0) + 1)) ^ 2 -
            (‖x‖ ^ 2 / 2) ^ 2 = (Real.sin (x 0) + 1) ^ 2
        ring
      rw [hval]
      have hbd := abs_le.1 (Real.abs_sin_le_one (x 0))
      nlinarith [hbd.1, hbd.2]
  have hlow : ∀ x : E2, 0 ≤ expectedObjective witnessStochasticObj bernoulliBoolMeasure x :=
    fun x ↦ by rw [hexp x]; positivity
  refine ⟨Bool, inferInstance, bernoulliBoolMeasure, inferInstance,
    witnessStochasticObj, hhs, hhv, hexp, hlow, fun T hT ↦ ?_⟩
  have hsamp := isIIDComparisonSample_canonical E2 bernoulliBoolMeasure
  refine ⟨hsamp, ?_⟩
  have hrate := comparisonSGD_noisy_tuned_rate (Fmin := 0) hT hhs hhv hlow hsamp (0 : E2)
  have hF0 : expectedObjective witnessStochasticObj bernoulliBoolMeasure 0 = 0 := by
    rw [hexp 0]; simp
  have hgF0 : gradient (expectedObjective witnessStochasticObj bernoulliBoolMeasure) 0 = 0 := by
    rw [show expectedObjective witnessStochasticObj bernoulliBoolMeasure =
      fun y : E2 ↦ ‖y‖ ^ 2 / 2 from funext hexp]
    have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := E2) 1 0 (0 : E2)
    have heq : (fun y : E2 ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = fun y ↦ ‖y‖ ^ 2 / 2 := by
      ext y; simp [div_eq_inv_mul, mul_comm]
    rw [heq, smul_zero] at hd
    exact hd.gradient
  have hfin : finrank ℝ E2 = 2 := by simp [E2]
  have hκ_pos : 0 < sphericalAbsMomentConst 2 := sphericalAbsMomentConst_pos (by decide)
  rw [hF0, hgF0, norm_zero, hfin] at hrate
  refine hrate.trans_eq ?_
  field_simp [hκ_pos.ne']
  ring

end NonVacuityWitness

end Papers.arxiv_2512_18511

end
