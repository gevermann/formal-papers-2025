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

public import Papers.arxiv_2511_02123.PosteriorConcentration

/-!
# Main Stepwise Posterior Inequality (Lemma B.2) and Unregularized Counterexample

Formalization of the repaired main stepwise posterior expectation bound (Appendix B, Lemma B.2,
proved in Appendix C.1 lines 708–715 from the unscaled concentration
inequality in `PosteriorConcentration` and Eq. (C.4) `\label{eq:use_subgaussian}` in
`SubgaussianMGF`) together with a genuine-carrier non-constant Rademacher noise counterexample to
the literal unregularized horizon-variance denominator $\Lambda$, from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `expected_posterior_step_le`: repaired Lemma B.2, bounding the scaled posterior expectation by
  $\frac{\bar\sigma_t^2}{c \sqrt{\Lambda_{t+1}}} Z_t$ with regularized horizon cumulative
  variance $\Lambda_T$.
* `Papers.arxiv_2511_02123.exists_counterexample_lemma_main_unregularized_lambda`: concrete
  contextual bandit instance on `Ω = Bool × Bool` with uniform probability measure and
  non-constant Rademacher noise in every round, refuting the literal unregularized $\Lambda$
  denominator in Lemma B.2 when $\sigma_t \ll \alpha$.

## Source correspondence

* `camera_ready.tex`:
  * Appendix B, Lemma B.2 (`\label{lemma:main}`, lines 622–627) and Appendix C.1 (lines 708–715):
    `expected_posterior_step_le`, `exists_counterexample_lemma_main_unregularized_lambda`.

## Formalization Notes

* In `arXiv:2511.02123v1`, Appendix B, Lemma B.2 (`\label{lemma:main}`, line 625) and lines 710
  and 714 of Appendix C.1 write the unregularized cumulative variance
  $\Lambda = \sum_{t=1}^T \sigma_t^2$ in the denominator $2 c \sqrt{\Lambda}$ on the left-hand
  side, justifying line 714 by $\Lambda_t \le \Lambda$. Because $\Lambda_t = \sum_{s=1}^t
  \max\{\sigma_s, \alpha\}^2$ includes the regularization floor $\alpha > 0$, $\Lambda < \Lambda_t$
  occurs whenever $\sigma_s \ll \alpha$, and the literal inequality with $\Lambda$ fails
  (`exists_counterexample_lemma_main_unregularized_lambda`). Both Section 6.2 (line 479) and the
  proof of Theorem B.1 (`\gamma = 1 / (2 c \sqrt{\Lambda_T})`, line 642) use the regularized
  horizon sum $\Lambda_T$ (`cumRegVar alpha sigma T`), which satisfies $\Lambda_t \le \Lambda_T$
  and is proved in `expected_posterior_step_le`.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Repaired Main Stepwise Posterior Inequality -/

section MainPosteriorInequality

variable {𝒳 𝒜 Ω : Type*}

/-- **Repaired Stepwise Posterior Inequality**:
for `0 < alpha`, `0 < c`, and `0 ≤ sigma s`, dividing
`expected_posterior_unscaled_le_logPartitionStep` by
`feelGoodCoeff c alpha sigma t`
(`= c * sqrt (cumRegVar alpha sigma (t + 1)) / regStd alpha sigma t ^ 2`)
and using monotonicity `cumRegVar alpha sigma (t + 1) ≤ cumRegVar alpha sigma T` yields
`P`-integrability and the bound
`E[E_{f ~ p_t}[(regStd^2 / (2 * c * sqrt Λ_T)) ∑_{s < t} η_s LS_s(f) - FG_t(f)]] ≤`
`(regStd^2 / (c * sqrt Λ_{t+1})) Z_t`. -/
theorem expected_posterior_step_le [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha c : ℝ} (halpha : 0 < alpha) (hc : 0 < c) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hr_prev_G : ∀ s₁ s₂ : Fin T, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁))
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hf_prod : ∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod : Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    Integrable (fun ω ↦ ∫ f : ℱ,
      (((regStd alpha sigma t.1) ^ 2 / (2 * c * Real.sqrt (cumRegVar alpha sigma T))) *
        (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
      ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) P ∧
    (∫ ω, (∫ f : ℱ,
      (((regStd alpha sigma t.1) ^ 2 / (2 * c * Real.sqrt (cumRegVar alpha sigma T))) *
        (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
      ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P ≤
      ((regStd alpha sigma t.1) ^ 2 / (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)))) *
        logPartitionStep P p₀ f_star alpha c sigma actSet x a r t) := by
  obtain ⟨hint_unsc, hle_unsc⟩ := expected_posterior_unscaled_le_logPartitionStep
    (P := P) (p₀ := p₀) hℱ f_star halpha c hsigma_nonneg actSet x a r eps hr G hG_le hG_mono
    hf_eval_G hr_prev_G hsub t hact_ne hf_prod hmax_prod
  set κ : ℝ := (regStd alpha sigma t.1) ^ 2 / (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)))
  set γ_T : ℝ := (regStd alpha sigma t.1) ^ 2 / (2 * c * Real.sqrt (cumRegVar alpha sigma T))
  have hreg_pos : 0 < regStd alpha sigma t.1 := regStd_pos halpha sigma t.1
  have hΛt_pos : 0 < cumRegVar alpha sigma (t.1 + 1) := cumRegVar_succ_pos halpha sigma t.1
  have hΛ_mono : cumRegVar alpha sigma (t.1 + 1) ≤ cumRegVar alpha sigma T :=
    cumRegVar_mono alpha sigma (Nat.succ_le_of_lt t.2)
  have hκ_pos : 0 < κ := by positivity
  have hγ_nonneg : 0 ≤ γ_T := by
    have hΛT_pos : 0 < cumRegVar alpha sigma T := lt_of_lt_of_le hΛt_pos hΛ_mono
    positivity
  have hκ_mul_fg : κ * feelGoodCoeff c alpha sigma t.1 = 1 := by
    have hfg_def : feelGoodCoeff c alpha sigma t.1 =
        c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) / (regStd alpha sigma t.1) ^ 2 := rfl
    rw [hfg_def]
    have hsqrt_ne : Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr hΛt_pos).ne'
    have hreg2_ne : (regStd alpha sigma t.1) ^ 2 ≠ 0 := pow_ne_zero 2 hreg_pos.ne'
    dsimp only [κ]
    field_simp [hc.ne', hsqrt_ne, hreg2_ne]
  have hγ_le_half_κ : γ_T ≤ κ / 2 := by
    dsimp only [γ_T, κ]
    rw [div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (mul_pos hc (Real.sqrt_pos.mpr hΛt_pos)) zero_lt_two) ?_
    have hsqrt_le : Real.sqrt (cumRegVar alpha sigma (t.1 + 1)) ≤
        Real.sqrt (cumRegVar alpha sigma T) := Real.sqrt_le_sqrt hΛ_mono
    nlinarith
  let Ψ : Ω → ℱ → ℝ := fun ω f ↦
    γ_T * (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
      leastSqErr f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
    feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)
  let B_Ψ : ℝ := γ_T * (∑ s : Fin t.1, |invVarWeight alpha sigma s.1|) + 1
  have hΨ_bd : ∀ ω f, |Ψ ω f| ≤ B_Ψ := fun ω f ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_
      (abs_feelGoodTerm_le_one (hact_ne ω) hℱ f.2 f_star.2 _))
    rw [abs_mul, abs_of_nonneg hγ_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hγ_nonneg
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (leastSqErr_nonneg _ _ _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (leastSqErr_le_one hℱ f.2 f_star.2 _ _)
  have hΨ_prod : Measurable (fun p : Ω × ℱ ↦ Ψ p.1 p.2) := by
    have hstar_mk : Measurable (fun p : Ω × ℱ ↦ (p.1, f_star)) :=
      measurable_fst.prodMk measurable_const
    have heq : (fun p : Ω × ℱ ↦ Ψ p.1 p.2) = fun p ↦
        γ_T * (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
          (p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1) -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) ^ 2) -
        (maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1) -
          maxActReward (actSet t (x t p.1)) f_star.1 (x t p.1)) := by
      ext p; simp only [Ψ, leastSqErr_def, feelGoodTerm_def]
    rw [heq]
    refine ((Finset.measurable_sum Finset.univ fun s _ ↦ ?_).const_mul _).sub
      (hmax_prod.sub (hmax_prod.comp hstar_mk))
    exact (((hf_prod s).sub ((hf_prod s).comp hstar_mk)).pow_const 2).const_mul _
  have hint_Ψ := integrable_fgtsVaPosterior_integral (P := P) (p₀ := p₀) hℱ f_star alpha c sigma
    actSet x a r eps hr G hsub t hact_ne hf_prod hmax_prod hΨ_prod hΨ_bd
  refine ⟨hint_Ψ, ?_⟩
  let Φ : Ω → ℱ → ℝ := fun ω f ↦
    (∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
      leastSqErr f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
    feelGoodCoeff c alpha sigma t.1 *
      feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)
  have hpoint_ω : ∀ ω : Ω,
      ∫ f : ℱ, Ψ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) ≤
        κ * ∫ f : ℱ, Φ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) := by
    intro ω
    set p_t := fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω
    have hU_ω : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀ :=
      (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
        hf_prod hmax_prod ω).aemeasurable
    have hprob : IsProbabilityMeasure p_t :=
      isProbabilityMeasure_fgtsVaPosterior hℱ f_star alpha c sigma actSet x a r t ω
        (hact_ne ω) hU_ω
    have hΨ_int_ω : Integrable (Ψ ω) p_t :=
      (integrable_const B_Ψ).mono'
        (hΨ_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all p_t fun f ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd ω f)
    let B_Φ : ℝ := (∑ s : Fin t.1, |invVarWeight alpha sigma s.1 / 2|) +
      |feelGoodCoeff c alpha sigma t.1|
    have hΦ_meas_ω : Measurable (Φ ω) := by
      have hmk : Measurable (fun f : ℱ ↦ (ω, f)) := measurable_const.prodMk measurable_id
      have heq : Φ ω = fun f ↦
          (∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
            (f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) -
              f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
                a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) -
          feelGoodCoeff c alpha sigma t.1 *
            (maxActReward (actSet t (x t ω)) f.1 (x t ω) -
              maxActReward (actSet t (x t ω)) f_star.1 (x t ω)) := by
        ext f; simp only [Φ, leastSqErr_def, feelGoodTerm_def]
      rw [heq]
      refine (Finset.measurable_sum Finset.univ fun s _ ↦ ?_).sub
        (((hmax_prod.comp hmk).sub measurable_const).const_mul _)
      exact ((((hf_prod s).comp hmk).sub measurable_const).pow_const 2).const_mul _
    have hΦ_int_ω : Integrable (Φ ω) p_t :=
      (integrable_const B_Φ).mono' hΦ_meas_ω.aestronglyMeasurable (ae_of_all p_t fun f ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (leastSqErr_nonneg _ _ _ _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (leastSqErr_le_one hℱ f.2 f_star.2 _ _)
        · rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_feelGoodTerm_le_one (hact_ne ω) hℱ f.2 f_star.2 _))
    rw [← integral_const_mul]
    refine integral_mono hΨ_int_ω (hΦ_int_ω.const_mul κ) fun f ↦ ?_
    dsimp only [Ψ, Φ]
    have hsum_nonneg : 0 ≤ ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        leastSqErr f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg
        (by change 0 ≤ ((regStd alpha sigma s.1) ^ 2)⁻¹; positivity)
        (leastSqErr_nonneg _ _ _ _)
    have hsum_eq : κ * ∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
        leastSqErr f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) =
        (κ / 2) * ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfg_cancel : κ * (feelGoodCoeff c alpha sigma t.1 *
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)) =
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω) := by
      rw [← mul_assoc, hκ_mul_fg, one_mul]
    rw [mul_sub, hsum_eq, hfg_cancel]
    linarith [mul_le_mul_of_nonneg_right hγ_le_half_κ hsum_nonneg]
  calc ∫ ω, (∫ f : ℱ, Ψ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P
      ≤ ∫ ω, κ * (∫ f : ℱ, Φ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P :=
        integral_mono hint_Ψ (hint_unsc.const_mul κ) hpoint_ω
    _ = κ * ∫ ω, (∫ f : ℱ, Φ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P :=
        integral_const_mul _ _
    _ ≤ κ * logPartitionStep P p₀ f_star alpha c sigma actSet x a r t :=
        mul_le_mul_of_nonneg_left hle_unsc hκ_pos.le

end MainPosteriorInequality

/-! ### Genuine-Carrier Counterexample to Unregularized $\Lambda$ -/

section Counterexample

variable {𝒳 𝒜 : Type*}

/-- **Counterexample to Unregularized Horizon Variance Denominator**:
on any nonempty context space `𝒳` and nonempty action space `𝒜`, there exist a finite uniform
probability space `(Ω, mΩ, P)` (`Ω = Bool × Bool`) with non-constant Rademacher noise in every
round, a non-degenerate two-function class `ℱ` (`|ℱ| = 2`, positive decoupling coefficient),
uniform prior `p₀`, horizon `T = 2`, regularization floor `alpha = 1`, strictly positive
noise scales `sigma = fun _ ↦ 1 / 100`, and exact exploration hyperparameter
`c = 2 * Real.sqrt (logPartitionMax ... / genDecouplingCoeff ℱ 1 (alpha ^ 2)⁻¹ T) > 0`,
satisfying every hypothesis of `expected_posterior_step_le` at `t = ⟨1, by decide⟩`, for which
replacing `cumRegVar alpha sigma T` on the left-hand side by the unregularized cumulative variance
`∑ s < T, (sigma s) ^ 2` makes the left-hand side strictly exceed the right-hand side. -/
theorem exists_counterexample_lemma_main_unregularized_lambda [Nonempty 𝒳] [Nonempty 𝒜] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Set (𝒳 × 𝒜 → ℝ)) (_ : MeasurableSpace ℱ) (p₀ : Measure ℱ)
      (_ : IsProbabilityMeasure p₀) (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) (T : ℕ)
      (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
      (r eps : Fin T → Ω → ℝ) (G : Fin T → MeasurableSpace Ω) (t : Fin T),
      (∃ f₁ f₂ : ℱ, f₁ ≠ f₂) ∧
      p₀ = ProbabilityTheory.uniformOn (.univ : Set ℱ) ∧
      0 < alpha ∧ 0 < c ∧
      0 < genDecouplingCoeff ℱ 1 (alpha ^ 2)⁻¹ T ∧
      c = 2 * Real.sqrt (logPartitionMax P p₀ f_star alpha c sigma actSet x a r /
        genDecouplingCoeff ℱ 1 (alpha ^ 2)⁻¹ T) ∧
      IsUnitIntervalBoundedClass ℱ ∧
      (∀ s : Fin T, 0 < sigma s.1) ∧
      0 < (∑ s ∈ Finset.range T, (sigma s) ^ 2) ∧
      (∀ s : Fin T, ∃ ω₁ ω₂ : Ω, eps s ω₁ ≠ eps s ω₂) ∧
      (∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω) ∧
      (∀ s : Fin T, G s ≤ mΩ) ∧
      (∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂) ∧
      (∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω))) ∧
      (∀ s₁ s₂ : Fin T, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁)) ∧
      (∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P) ∧
      (∀ ω, (actSet t (x t ω)).Nonempty) ∧
      (∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
        p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1))) ∧
      Measurable (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)) ∧
      Integrable (fun ω ↦ ∫ f : ℱ,
        (((regStd alpha sigma t.1) ^ 2 /
            (2 * c * Real.sqrt (∑ s ∈ Finset.range T, (sigma s) ^ 2))) *
          (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
            leastSqErr f.1 f_star.1
              (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
              (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
          feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
        ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) P ∧
      ((regStd alpha sigma t.1) ^ 2 / (c * Real.sqrt (cumRegVar alpha sigma (t.1 + 1)))) *
          logPartitionStep P p₀ f_star alpha c sigma actSet x a r t <
        ∫ ω, (∫ f : ℱ,
          (((regStd alpha sigma t.1) ^ 2 /
              (2 * c * Real.sqrt (∑ s ∈ Finset.range T, (sigma s) ^ 2))) *
            (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
              leastSqErr f.1 f_star.1
                (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
                (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
            feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
          ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P := by
  classical
  let Ω : Type := Bool × Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := ProbabilityTheory.uniformOn (.univ : Set Ω)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP_atom : ∀ ω : Ω, P.real {ω} = 1 / 4 := fun ω ↦ by
    rw [measureReal_def]
    dsimp only [P]
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
    have hcard_Ω : Fintype.card Ω = 4 := by decide
    rw [hcard_Ω]
    norm_num
  have hP_int : ∀ g : Ω → ℝ, ∫ ω : Ω, g ω ∂P =
      (1 / 4 : ℝ) *
        (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
    intro g
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, smul_eq_mul, hP_atom]
    ring
  let x₀ : 𝒳 := Classical.arbitrary 𝒳
  let a₀ : 𝒜 := Classical.arbitrary 𝒜
  let z₀ : 𝒳 × 𝒜 := (x₀, a₀)
  let f₀ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 0
  let f₁ : 𝒳 × 𝒜 → ℝ := fun _ ↦ 1
  let ℱ : Set (𝒳 × 𝒜 → ℝ) := {f₀, f₁}
  have hf₀_mem : f₀ ∈ ℱ := Set.mem_insert f₀ {f₁}
  have hf₁_mem : f₁ ∈ ℱ := Set.mem_insert_of_mem f₀ rfl
  let f_star : ℱ := ⟨f₀, hf₀_mem⟩
  let f_one : ℱ := ⟨f₁, hf₁_mem⟩
  have hf_ne : f_star ≠ f_one := by
    intro h
    have hz : f_star.1 z₀ = f_one.1 z₀ := congrArg (fun g : ℱ ↦ g.1 z₀) h
    norm_num [f_star, f_one, f₀, f₁] at hz
  have hℱ_unit : IsUnitIntervalBoundedClass ℱ := by
    intro f hf z
    rcases hf with rfl | rfl <;> norm_num [f₀, f₁]
  have hℱ_fin : ℱ.Finite := (Set.finite_singleton f₁).insert f₀
  let _instFin : Fintype ℱ := hℱ_fin.fintype
  have _instNonempty : Nonempty ℱ := ⟨f_star⟩
  have hsing_ℱ : MeasurableSingletonClass ℱ := ⟨fun g ↦ by
    have heval : Measurable (fun h : ℱ ↦ h.1 z₀) :=
      (measurable_pi_apply z₀).comp measurable_subtype_coe
    have hset : ({g} : Set ℱ) = (fun h : ℱ ↦ h.1 z₀) ⁻¹' {g.1 z₀} := by
      ext h
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun heq ↦ by rw [heq], fun heq ↦ Subtype.ext ?_⟩
      rcases h.2 with hh | hh <;> rcases g.2 with hg | hg
      · exact hh.trans hg.symm
      · exfalso; rw [hh, Set.mem_singleton_iff.mp hg] at heq; norm_num [f₀, f₁] at heq
      · exfalso; rw [Set.mem_singleton_iff.mp hh, hg] at heq; norm_num [f₀, f₁] at heq
      · exact (Set.mem_singleton_iff.mp hh).trans (Set.mem_singleton_iff.mp hg).symm
    rw [hset]
    exact heval (measurableSet_singleton _)⟩
  have hmeas_all_ℱ : ∀ g : ℱ → ℝ, Measurable g :=
    fun g s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
  have huniv_ℱ : (Finset.univ : Finset ℱ) = {f_star, f_one} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases g.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp h))
  have hcard_ℱ : Fintype.card ℱ = 2 := by
    rw [← Finset.card_univ, huniv_ℱ, Finset.card_pair hf_ne]
  let p₀ : Measure ℱ := ProbabilityTheory.uniformOn (.univ : Set ℱ)
  have hp₀_prob : IsProbabilityMeasure p₀ := inferInstance
  have hp₀_atom : ∀ g : ℱ, p₀.real {g} = 1 / 2 := fun g ↦ by
    rw [measureReal_def]
    dsimp only [p₀]
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, hcard_ℱ]
    norm_num
  have hp₀_int : ∀ g : ℱ → ℝ, ∫ f : ℱ, g f ∂p₀ = (1 / 2) * g f_star + (1 / 2) * g f_one := by
    intro g
    have hg_int : Integrable g p₀ :=
      (integrable_const (max |g f_star| |g f_one|)).mono' (hmeas_all_ℱ g).aestronglyMeasurable
        (ae_of_all p₀ fun f ↦ by
          rw [Real.norm_eq_abs]
          have hmem : f = f_star ∨ f = f_one := by
            simpa [huniv_ℱ] using Finset.mem_univ f
          rcases hmem with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _)
    rw [integral_fintype hg_int, huniv_ℱ, Finset.sum_pair hf_ne, hp₀_atom f_star, hp₀_atom f_one]
    simp
  -- Bounds 1 / 3 ≤ d ≤ 2 on genDecouplingCoeff ℱ 1 1 2.
  set d : ℝ := genDecouplingCoeff ℱ 1 ((1 : ℝ) ^ 2)⁻¹ 2
  have hd_eq : d = genDecouplingCoeff ℱ 1 1 2 := by
    dsimp only [d]; norm_num
  have hd_le_two : d ≤ 2 := by
    rw [hd_eq]
    exact (genDecouplingCoeff_le_card hℱ_unit zero_le_one zero_lt_one
      (Or.inl ⟨z₀⟩)).trans_eq (by norm_num)
  have hd_ge_third : 1 / 3 ≤ d := by
    rw [hd_eq]
    let Z_seq : Fin 2 → 𝒳 × 𝒜 := fun _ ↦ z₀
    let β_seq : Fin 2 → ℝ := fun _ ↦ 1
    have hseq_le := genDecouplingCoeffSeq_le_genDecouplingCoeff (T := 2) (eps := 1) hℱ_unit
      zero_le_one (Z := Z_seq) (β := β_seq) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
    have hbound := (isDecouplingBound_genDecouplingCoeffSeq hℱ_unit zero_le_one Z_seq
      (fun _ ↦ zero_lt_one)).2 f₀ hf₀_mem (fun _ ↦ f₁) (fun _ ↦ hf₁_mem) (1 / 2) (by norm_num)
    have hlhs : (∑ t : Fin 2, (f₁ (Z_seq t) - f₀ (Z_seq t))) = 2 := by
      simp [Z_seq, f₀, f₁]
    have hrhs1 : (∑ t : Fin 2, ((1 / 2 : ℝ) / β_seq t) *
        ∑ s : Fin t.1, β_seq ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          (f₁ (Z_seq ⟨s.1, Nat.lt_trans s.2 t.2⟩) -
            f₀ (Z_seq ⟨s.1, Nat.lt_trans s.2 t.2⟩)) ^ 2) = 1 / 2 := by
      rw [Fin.sum_univ_two]
      simp [Z_seq, β_seq, f₀, f₁]
    have hrhs2 : (1 / 2 : ℝ) * 1 * ∑ t : Fin 2, 1 / β_seq t = 1 := by
      rw [Fin.sum_univ_two]
      norm_num [β_seq]
    rw [hlhs, hrhs1, hrhs2] at hbound
    linarith
  have hd_pos : 0 < d := by linarith
  set c : ℝ := 2 * Real.sqrt (1 / d)
  have hc_ge_sqrt2 : Real.sqrt 2 ≤ c := by
    have h1 : (1 / 2 : ℝ) ≤ 1 / d := one_div_le_one_div_of_le hd_pos hd_le_two
    have h2 : (2 : ℝ) ≤ 4 * (1 / d) := by linarith
    have h3 : Real.sqrt 2 ≤ Real.sqrt (4 * (1 / d)) := Real.sqrt_le_sqrt h2
    have h4 : Real.sqrt (4 * (1 / d)) = 2 * Real.sqrt (1 / d) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hc_ge_sqrt2
  have hc_lt_four : c < 4 := by
    have h1 : 1 / d ≤ 3 := by
      rw [div_le_iff₀ hd_pos]
      linarith
    have h2 : 4 * (1 / d) < 4 ^ 2 := by nlinarith
    have h3 : c = Real.sqrt (4 * (1 / d)) := by
      dsimp only [c]
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3]
    exact (Real.sqrt_lt_sqrt (by positivity) h2).trans_eq (Real.sqrt_sq (by norm_num))
  let sigma : ℕ → ℝ := fun _ ↦ 1 / 100
  let actSet : Fin 2 → 𝒳 → Set 𝒜 := fun _ _ ↦ Set.univ
  let x : Fin 2 → Ω → 𝒳 := fun _ _ ↦ x₀
  let a : Fin 2 → Ω → 𝒜 := fun _ _ ↦ a₀
  let eps : Fin 2 → Ω → ℝ := fun s ω ↦
    if s.1 = 0 then (if ω.1 then (1 / 200 : ℝ) else -(1 / 200))
    else (if ω.2 then (1 / 200 : ℝ) else -(1 / 200))
  let r : Fin 2 → Ω → ℝ := eps
  let G : Fin 2 → MeasurableSpace Ω := fun s ↦
    if s.1 = 0 then ⊥ else MeasurableSpace.comap Prod.fst inferInstance
  let t₁ : Fin 2 := ⟨1, by decide⟩
  have hreg_eq : ∀ n, regStd 1 sigma n = 1 := fun n ↦ by
    change max (1 / 100 : ℝ) 1 = 1
    norm_num
  have hinv_eq : ∀ n, invVarWeight 1 sigma n = 1 := fun n ↦ by
    change ((regStd 1 sigma n) ^ 2)⁻¹ = 1
    rw [hreg_eq n]; norm_num
  have hcum1 : cumRegVar 1 sigma 1 = 1 := by
    rw [cumRegVar_succ, cumRegVar_zero, hreg_eq 0]; norm_num
  have hcum2 : cumRegVar 1 sigma 2 = 2 := by
    rw [cumRegVar_succ, hcum1, hreg_eq 1]; norm_num
  have hmax_f0 : maxActReward Set.univ f₀ x₀ = 0 :=
    maxActReward_eq_of_isMaxOn (act := a₀) (Set.mem_univ a₀) fun _ _ ↦ le_rfl
  have hmax_f1 : maxActReward Set.univ f₁ x₀ = 1 :=
    maxActReward_eq_of_isMaxOn (act := a₀) (Set.mem_univ a₀) fun _ _ ↦ le_rfl
  have hfg_one : feelGoodTerm Set.univ f₁ f₀ x₀ = 1 := by
    rw [feelGoodTerm_def, hmax_f1, hmax_f0]; norm_num
  -- Compute centered potentials at t = 0 and t = 1 and show Z_0 < 0, Z_1 < 0, hence Z = 1.
  have hZ0_neg : logPartitionStep P p₀ f_star 1 c sigma actSet x a r ⟨0, by decide⟩ < 0 := by
    have hfg0 : feelGoodCoeff c 1 sigma 0 = c := by
      change c * Real.sqrt (cumRegVar 1 sigma 1) / (regStd 1 sigma 0) ^ 2 = c
      rw [hcum1, hreg_eq 0]; simp
    have hU0_one : ∀ ω,
        fgtsVaCenteredPotential f_star 1 c sigma actSet x a r ⟨0, by decide⟩ ω f_one = -c := by
      intro ω
      rw [fgtsVaCenteredPotential_def, hfg0]
      simp [actSet, x, f_one, f_star, hfg_one]
    have hpart0 : ∀ ω, ∫ f : ℱ, Real.exp
        (-fgtsVaCenteredPotential f_star 1 c sigma actSet x a r ⟨0, by decide⟩ ω f) ∂p₀ =
        (1 / 2) + (1 / 2) * Real.exp c := by
      intro ω
      rw [hp₀_int, fgtsVaCenteredPotential_self, hU0_one ω]
      simp
    have hgt1 : 1 < (1 / 2 : ℝ) + (1 / 2) * Real.exp c := by
      linarith [Real.one_lt_exp_iff.mpr hc_pos]
    rw [logPartitionStep_def]
    simp_rw [hpart0]
    rw [integral_const, probReal_univ, one_smul, neg_lt_zero]
    exact Real.log_pos hgt1
  have hc_sqrt2 : 2 ≤ c * Real.sqrt 2 := by
    calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      _ ≤ c * Real.sqrt 2 := mul_le_mul_of_nonneg_right hc_ge_sqrt2 (Real.sqrt_nonneg 2)
  have heps0_bd : ∀ ω : Ω, -(1 / 200 : ℝ) ≤ eps 0 ω ∧ eps 0 ω ≤ 1 / 200 := fun ω ↦ by
    rcases ω with ⟨_ | _, _ | _⟩ <;> norm_num [eps]
  have hZ1_neg : logPartitionStep P p₀ f_star 1 c sigma actSet x a r t₁ < 0 := by
    have hfg1 : feelGoodCoeff c 1 sigma 1 = c * Real.sqrt 2 := by
      change c * Real.sqrt (cumRegVar 1 sigma 2) / (regStd 1 sigma 1) ^ 2 = c * Real.sqrt 2
      rw [hcum2, hreg_eq 1]; simp
    have hU1_one : ∀ ω,
        fgtsVaCenteredPotential f_star 1 c sigma actSet x a r t₁ ω f_one =
          (1 - 2 * eps 0 ω) - c * Real.sqrt 2 := by
      intro ω
      rw [fgtsVaCenteredPotential_def, Fin.sum_univ_one]
      have hinv0 : invVarWeight 1 sigma (0 : Fin 1).1 = 1 := hinv_eq 0
      rw [hinv0, hfg1, sqLossDiff_def, hfg_one]
      simp only [t₁, x, a, r, f_one, f_star, f₀, f₁]
      change 1 * ((eps 0 ω - 1) ^ 2 - (eps 0 ω - 0) ^ 2) - c * Real.sqrt 2 * 1 =
        (1 - 2 * eps 0 ω) - c * Real.sqrt 2
      ring
    have hpart1 : ∀ ω, ∫ f : ℱ, Real.exp
        (-fgtsVaCenteredPotential f_star 1 c sigma actSet x a r t₁ ω f) ∂p₀ =
        (1 / 2) + (1 / 2) * Real.exp (c * Real.sqrt 2 - (1 - 2 * eps 0 ω)) := by
      intro ω
      rw [hp₀_int, fgtsVaCenteredPotential_self, hU1_one ω]
      simp [neg_sub]
    have hlog_pos : ∀ ω : Ω, 0 < Real.log (∫ f : ℱ, Real.exp
        (-fgtsVaCenteredPotential f_star 1 c sigma actSet x a r t₁ ω f) ∂p₀) := by
      intro ω
      rw [hpart1 ω]
      have hneg_pos : 0 < c * Real.sqrt 2 - (1 - 2 * eps 0 ω) := by
        linarith [hc_sqrt2, (heps0_bd ω).1]
      have hexp : 1 < Real.exp (c * Real.sqrt 2 - (1 - 2 * eps 0 ω)) :=
        Real.one_lt_exp_iff.mpr hneg_pos
      exact Real.log_pos (by linarith)
    rw [logPartitionStep_def, neg_lt_zero, hP_int]
    exact mul_pos (by norm_num)
      (add_pos (add_pos (add_pos (hlog_pos _) (hlog_pos _)) (hlog_pos _)) (hlog_pos _))
  have hZ_eq_one : logPartitionMax P p₀ f_star 1 c sigma actSet x a r = 1 := by
    refine le_antisymm ?_ (one_le_logPartitionMax P p₀ f_star 1 c sigma actSet x a r)
    rw [logPartitionMax_le_iff]
    refine ⟨le_rfl, fun s ↦ ?_⟩
    fin_cases s
    · exact hZ0_neg.le.trans zero_le_one
    · exact hZ1_neg.le.trans zero_le_one
  -- Check filtration, product measurability, non-constant noise, and subgaussianity hypotheses.
  have hG_le_cex : ∀ s : Fin 2, G s ≤ mΩ := fun s ↦ by
    fin_cases s
    · exact bot_le
    · exact measurable_fst.comap_le
  have hG_mono_cex : ∀ s₁ s₂ : Fin 2, s₁ ≤ s₂ → G s₁ ≤ G s₂ := fun s₁ s₂ hs ↦ by
    fin_cases s₁ <;> fin_cases s₂
    · exact le_rfl
    · exact bot_le
    · exact absurd hs (by decide)
    · exact le_rfl
  have hr_prev_cex : ∀ s₁ s₂ : Fin 2, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁) := by
    intro s₁ s₂ hs
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd hs (by decide)
    · change StronglyMeasurable[G 1] (r 0)
      have hG1 : G 1 = MeasurableSpace.comap Prod.fst inferInstance := rfl
      have hr0_eq : r 0 = (fun b : Bool ↦ if b then (1 / 200 : ℝ) else -(1 / 200)) ∘ Prod.fst :=
        funext fun ω ↦ rfl
      rw [hG1, hr0_eq]
      exact (Measurable.of_discrete.comp (comap_measurable Prod.fst)).stronglyMeasurable
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
  have hf_prod_cex : ∀ s : Fin t₁.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ p.1)) :=
    fun _ ↦ (hmeas_all_ℱ fun f : ℱ ↦ f.1 z₀).comp measurable_snd
  have hmax_prod_cex :
      Measurable (fun p : Ω × ℱ ↦ maxActReward (actSet t₁ (x t₁ p.1)) p.2.1 (x t₁ p.1)) :=
    (hmeas_all_ℱ fun f : ℱ ↦ maxActReward Set.univ f.1 x₀).comp measurable_snd
  have heps_nonconst : ∀ s : Fin 2, ∃ ω₁ ω₂ : Ω, eps s ω₁ ≠ eps s ω₂ := fun s ↦ by
    fin_cases s
    · exact ⟨(true, true), (false, true), by norm_num [eps]⟩
    · exact ⟨(true, true), (true, false), by norm_num [eps]⟩
  have hsub_cex : ∀ s : Fin 2, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P := by
    intro s lam
    refine ⟨Integrable.of_finite, ?_⟩
    have heps_mem : ∀ᵐ ω ∂P, eps s ω ∈ Set.Icc (-(1 / 200 : ℝ)) (1 / 200) := by
      refine ae_of_all P fun ω ↦ ?_
      fin_cases s <;> rcases ω with ⟨_ | _, _ | _⟩ <;> norm_num [eps]
    have heps_int_zero : ∫ ω, eps s ω ∂P = 0 := by
      rw [hP_int]
      fin_cases s <;> norm_num [eps]
    have hmgf_bound : ∫ ω, Real.exp (lam * eps s ω) ∂P ≤
        Real.exp (sigma s.1 ^ 2 * lam ^ 2 / 8) := by
      have h := InformationTheory.integral_exp_mul_le_of_mem_Icc
        (Measurable.of_discrete.aemeasurable) heps_mem lam
      rw [heps_int_zero, mul_zero, zero_add] at h
      refine h.trans_eq ?_
      congr 1
      dsimp only [sigma]
      ring
    fin_cases s
    · have hG0 : G ⟨0, by decide⟩ = ⊥ := rfl
      rw [hG0, condExp_bot]
      exact ae_of_all P fun _ ↦ hmgf_bound
    · have hG1 : G ⟨1, by decide⟩ = MeasurableSpace.comap Prod.fst inferInstance := rfl
      rw [hG1]
      let C : ℝ :=
        (1 / 2 : ℝ) * Real.exp (lam * (1 / 200)) + (1 / 2 : ℝ) * Real.exp (lam * -(1 / 200))
      have hC_eq : C = ∫ ω, Real.exp (lam * eps ⟨1, by decide⟩ ω) ∂P := by
        rw [hP_int]
        simp [eps, C]
        ring
      have hcond_ae : (fun _ : Ω ↦ C) =ᵐ[P]
          P[fun ω' ↦ Real.exp (lam * eps ⟨1, by decide⟩ ω') |
            MeasurableSpace.comap Prod.fst inferInstance] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
          (fun _ _ _ ↦ integrableOn_const) ?_ stronglyMeasurable_const.aestronglyMeasurable
        intro E hE _
        obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
        have hEm : MeasurableSet (Prod.fst ⁻¹' S : Set Ω) :=
          measurable_fst (Set.toFinite S).measurableSet
        rw [← integral_indicator hEm, ← integral_indicator hEm, hP_int, hP_int]
        by_cases ht : true ∈ S <;> by_cases hf : false ∈ S <;>
          simp [ht, hf, eps, C] <;> ring
      filter_upwards [hcond_ae.symm] with ω hω
      rw [hω, hC_eq]
      exact hmgf_bound
  -- Evaluate the unregularized LHS and show it is strictly positive (> 0 > RHS).
  set Λ : ℝ := ∑ s ∈ Finset.range 2, (sigma s) ^ 2
  have hΛ_eq : Λ = 1 / 5000 := by
    dsimp only [Λ, sigma]
    norm_num [Finset.sum_range_succ]
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; norm_num
  have hsqrtΛ_lt : Real.sqrt Λ < 1 / 50 := by
    rw [hΛ_eq]
    have hlt : (1 / 5000 : ℝ) < (1 / 50 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt_sqrt (by norm_num) hlt).trans_eq (Real.sqrt_sq (by norm_num))
  set γ_unreg : ℝ := (regStd 1 sigma t₁.1) ^ 2 / (2 * c * Real.sqrt Λ)
  have hγ_unreg_gt_one : 1 < γ_unreg := by
    dsimp only [γ_unreg]
    rw [hreg_eq t₁.1, one_pow]
    have hsqrt_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
    have hden_pos : 0 < 2 * c * Real.sqrt Λ := mul_pos (mul_pos zero_lt_two hc_pos) hsqrt_pos
    have hden_lt_one : 2 * c * Real.sqrt Λ < 1 := by
      calc 2 * c * Real.sqrt Λ
          < 2 * 4 * (1 / 50) := by
            exact mul_lt_mul (mul_lt_mul_of_pos_left hc_lt_four zero_lt_two) hsqrtΛ_lt.le
              hsqrt_pos (by positivity)
        _ < 1 := by norm_num
    rwa [lt_div_iff₀ hden_pos, one_mul]
  let g_unreg : ℱ → ℝ := fun f ↦
    γ_unreg * (∑ s : Fin t₁.1, invVarWeight 1 sigma s.1 *
      leastSqErr f.1 f_star.1 x₀ a₀) - feelGoodTerm Set.univ f.1 f_star.1 x₀
  have hg_star : g_unreg f_star = 0 := by simp [g_unreg]
  have hg_one_pos : 0 < g_unreg f_one := by
    dsimp only [g_unreg]
    rw [Fin.sum_univ_one]
    have hinv0 : invVarWeight 1 sigma (0 : Fin 1).1 = 1 := hinv_eq 0
    have hls1 : leastSqErr f_one.1 f_star.1 x₀ a₀ = 1 := by
      rw [leastSqErr_def]; norm_num [f_one, f_star, f₀, f₁]
    rw [hinv0, hls1]
    change 0 < γ_unreg * (1 * 1) - feelGoodTerm Set.univ f₁ f₀ x₀
    rw [hfg_one]
    linarith
  let postInt : Ω → ℝ := fun ω ↦ ∫ f : ℱ,
    (((regStd 1 sigma t₁.1) ^ 2 / (2 * c * Real.sqrt Λ)) *
      (∑ s : Fin t₁.1, invVarWeight 1 sigma s.1 *
        leastSqErr f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ ω)
          (a ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ ω)) -
      feelGoodTerm (actSet t₁ (x t₁ ω)) f.1 f_star.1 (x t₁ ω))
    ∂(fgtsVaPosterior p₀ 1 c sigma actSet x a r t₁ ω)
  have hpost_pos : ∀ ω : Ω, 0 < postInt ω := by
    intro ω
    let U₁ : ℱ → ℝ := fgtsVaCenteredPotential f_star 1 c sigma actSet x a r t₁ ω
    have hmeas_U : AEMeasurable U₁ p₀ := (hmeas_all_ℱ _).aemeasurable
    have hpost_eq := fgtsVaPosterior_eq_centered hℱ_unit f_star 1 c sigma actSet x a r t₁ ω
      ⟨a₀, Set.mem_univ a₀⟩ hmeas_U
    set denom : ℝ := ∫ y : ℱ, Real.exp (-1 * U₁ y) ∂p₀
    have hdenom_eq : denom = (1 / 2) * Real.exp (-1 * U₁ f_star) +
        (1 / 2) * Real.exp (-1 * U₁ f_one) := hp₀_int _
    have hdenom_pos : 0 < denom := by rw [hdenom_eq]; positivity
    have hint_eq : (fun f : ℱ ↦
        (((regStd 1 sigma t₁.1) ^ 2 / (2 * c * Real.sqrt Λ)) *
          (∑ s : Fin t₁.1, invVarWeight 1 sigma s.1 *
            leastSqErr f.1 f_star.1
              (x ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ ω)
              (a ⟨s.1, Nat.lt_trans s.2 t₁.2⟩ ω)) -
          feelGoodTerm (actSet t₁ (x t₁ ω)) f.1 f_star.1 (x t₁ ω))) = g_unreg := rfl
    dsimp only [postInt]
    rw [hint_eq, hpost_eq, InformationTheory.integral_expWeightsUpdate, hp₀_int]
    simp only [smul_eq_mul]
    change 0 < (1 / 2 : ℝ) * ((Real.exp (-1 * U₁ f_star) / denom) * g_unreg f_star) +
        (1 / 2) * ((Real.exp (-1 * U₁ f_one) / denom) * g_unreg f_one)
    rw [hg_star, mul_zero, mul_zero, zero_add]
    exact mul_pos (by norm_num) (mul_pos (div_pos (Real.exp_pos _) hdenom_pos) hg_one_pos)
  have hlhs_pos : 0 < ∫ ω, postInt ω ∂P := by
    rw [hP_int]
    exact mul_pos (by norm_num)
      (add_pos (add_pos (add_pos (hpost_pos _) (hpost_pos _)) (hpost_pos _)) (hpost_pos _))
  refine ⟨Ω, mΩ, P, hP_prob, ℱ, inferInstance, p₀, hp₀_prob, f_star, 1, c, sigma, 2, actSet, x,
    a, r, eps, G, t₁, ⟨f_star, f_one, hf_ne⟩, rfl, zero_lt_one, hc_pos, hd_pos, ?_, hℱ_unit,
    fun _ ↦ by norm_num [sigma], hΛ_pos, heps_nonconst,
    fun s ω ↦ by simp [r, f_star, f₀], hG_le_cex, hG_mono_cex,
    fun _ _ ↦ by dsimp only [x, a]; exact stronglyMeasurable_const, hr_prev_cex, hsub_cex,
    fun _ ↦ ⟨a₀, Set.mem_univ a₀⟩, hf_prod_cex, hmax_prod_cex, Integrable.of_finite, ?_⟩
  · rw [hZ_eq_one]
  · have hrhs_neg : ((regStd 1 sigma t₁.1) ^ 2 / (c * Real.sqrt (cumRegVar 1 sigma (t₁.1 + 1)))) *
        logPartitionStep P p₀ f_star 1 c sigma actSet x a r t₁ < 0 := by
      have hpos_coeff : 0 < (regStd 1 sigma t₁.1) ^ 2 /
          (c * Real.sqrt (cumRegVar 1 sigma (t₁.1 + 1))) := by
        rw [hreg_eq t₁.1, show t₁.1 + 1 = 2 from rfl, hcum2]
        positivity
      exact mul_neg_of_pos_of_neg hpos_coeff hZ1_neg
    exact hrhs_neg.trans hlhs_pos

end Counterexample

end Papers.arxiv_2511_02123
