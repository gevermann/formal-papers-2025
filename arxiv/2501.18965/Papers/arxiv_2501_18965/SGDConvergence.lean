module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18965.BoundFunctionals
public import Papers.arxiv_2501_18965.StochasticSetup

/-!
# Last-Iterate and Best-Iterate Stochastic Subgradient Convergence Bounds

This module formalizes the general and schedule-factored last-iterate convergence bounds for
stochastic subgradient descent on convex objectives, the optimal base learning-rate corollary,
the anytime upper-bound curve $\Omega_t$, the constant-schedule baseline rate, the ablation
minimum-suboptimality bounds, and Remark E.3(ii) terminal-weight independence from Fabian Schaipp,
Alexander Hägele, Adrien Taylor, Umut Simsekli, and Francis Bach, *The Surprising Agreement Between
Convex Optimization Theory and Learning-Rate Scheduling for Large Model Training*
(`arXiv:2501.18965v2`), under standard Lean axioms.

## Main declarations

- **General last-iterate suboptimality bound, Remark E.3(ii), and strictness witness**:
  `Papers.arxiv_2501_18965.general_last_iterate_bound_terminal_indep`,
  `Papers.arxiv_2501_18965.general_last_iterate_bound`,
  `Papers.arxiv_2501_18965.anytime_general_last_iterate_bound`,
  `Papers.arxiv_2501_18965.general_last_iterate_eq_counterexample` (demonstrating that the upper
  bound `≤` in Theorem E.2, `appendix.tex:474`, is a strict inequality in general when $f \equiv 0$
  and $x_1 \ne x_\star$).
- **Schedule-factored last-iterate bound and optimal base learning-rate corollary**:
  `Papers.arxiv_2501_18965.convex_last_iterate_bound`,
  `Papers.arxiv_2501_18965.convex_lipschitz_bound`,
  `Papers.arxiv_2501_18965.convex_lipschitz_omegaBound`,
  `Papers.arxiv_2501_18965.convex_optimal_base_lr_bound_of_dist_le`,
  `Papers.arxiv_2501_18965.convex_optimal_base_lr_bound`,
  `Papers.arxiv_2501_18965.anytime_omegaBound`,
  `Papers.arxiv_2501_18965.anytime_omegaBound_of_dist_le`.
- **Constant-schedule suboptimality rate**:
  `Papers.arxiv_2501_18965.constSchedule_last_iterate_bound`,
  `Papers.arxiv_2501_18965.constSchedule_last_iterate_bound_self`,
  `Papers.arxiv_2501_18965.constSchedule_last_iterate_log_bound`.
- **Ablation minimum-suboptimality bounds**:
  `Papers.arxiv_2501_18965.standard_min_rate_bound`,
  `Papers.arxiv_2501_18965.standard_min_rate_ablationOmegaBound`,
  `Papers.arxiv_2501_18965.anytime_ablationOmegaBound`,
  `Papers.arxiv_2501_18965.standard_min_rate_optimal_bound`,
  `Papers.arxiv_2501_18965.standard_min_rate_optimal_bound_self`.
- **Intended-domain instantiations on $\ell_\infty$-norm regression**:
  `Papers.arxiv_2501_18965.exists_lInfRegression_last_iterate_bound_witness`,
  `Papers.arxiv_2501_18965.exists_lInfRegression_stochastic_last_iterate_bound_witness`.

## Source correspondence

- Section 3, Theorem 3.1 (`\label{thm:convex}`, `\eqref{eqn:bound-schedule-convex}`,
  `paper.tex:214-223`): `convex_last_iterate_bound`.
- Section 3, Corollary 3.3 (`\label{cor:optimal-base-lr}`, `\eqref{eqn:convex-lipschitz-bound}`,
  `\eqref{eqn:def-omega}`, `paper.tex:249-269`): `convex_lipschitz_bound`,
  `convex_lipschitz_omegaBound`, `convex_optimal_base_lr_bound_of_dist_le`,
  `convex_optimal_base_lr_bound`, `anytime_omegaBound`, `anytime_omegaBound_of_dist_le`.
- Section 3.2 constant-schedule rate (`paper.tex:316-325`): `constSchedule_last_iterate_bound`,
  `constSchedule_last_iterate_bound_self`, `constSchedule_last_iterate_log_bound`.
- Appendix A, Theorem A.1 (`\label{thm:standard-min-rate}`, `\eqref{eqn:min-bound}`,
  `appendix.tex:28-38`): `standard_min_rate_bound`, `standard_min_rate_ablationOmegaBound`,
  `anytime_ablationOmegaBound`, `standard_min_rate_optimal_bound`,
  `standard_min_rate_optimal_bound_self`.
- Appendix E, Theorem E.2 (`\label{thm:general}`, `appendix.tex:469-477`) and Remark E.3
  (`appendix.tex:479-484`): `general_last_iterate_bound_terminal_indep`,
  `general_last_iterate_bound`, `anytime_general_last_iterate_bound`,
  `general_last_iterate_eq_counterexample`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2501_18965

/-! ### 1. General Last-Iterate Suboptimality Bound, Remark E.3(ii), and Strictness Witness -/

section GeneralLastIterate

private lemma sum_Icc_pos_of_pos {w : ℕ → ℝ} {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) : 0 < ∑ t ∈ Finset.Icc k T, w t := by
  refine Finset.sum_pos (fun t ht ↦ hw t ?_) (Finset.nonempty_Icc.mpr hkT)
  simp only [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans hk ht.1, ht.2⟩

private lemma integral_sub_expectedObjective_eq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsFiniteMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k t : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc 1 T) :
    (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) -
        (∫ ω, (expectedObjective ν f (x k ω) - expectedObjective ν f xStar) ∂ℙ) =
      ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ := by
  have hint_t := htraj.integrable_expectedObjective_x ℙ ν ht
  have hint_k := htraj.integrable_expectedObjective_x ℙ ν hk
  have hint_star : Integrable (fun _ : Ω ↦ expectedObjective ν f xStar) ℙ :=
    htraj.integrable_expectedObjective_wrtIterate ℙ ν hk
      (htraj.isMeasurableWrtIterate_const hk xStar)
  have hsub :
      (∫ ω, ((expectedObjective ν f (x t ω) - expectedObjective ν f xStar) -
        (expectedObjective ν f (x k ω) - expectedObjective ν f xStar)) ∂ℙ) =
      (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) -
        (∫ ω, (expectedObjective ν f (x k ω) - expectedObjective ν f xStar) ∂ℙ) :=
    integral_sub (hint_t.sub hint_star) (hint_k.sub hint_star)
  rw [← hsub]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma first_term_weighted_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T : ℕ} {η η' : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hT : 1 ≤ T) (hη'_eq : ∀ t ∈ Finset.Icc 1 (T - 1), η' t = η t)
    (hη' : ∀ t ∈ Finset.Icc 1 T, 0 < η' t) :
    (1 / ∑ t ∈ Finset.Icc 1 T, η' t) *
        (∑ t ∈ Finset.Icc 1 T,
          η' t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ)) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t) +
        (∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ t ∈ Finset.Icc 1 T, η' t) := by
  have hk1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hS_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η' t := sum_Icc_pos_of_pos le_rfl hT hη'
  have hbasic := basic_ineq_modified_terminal ℙ ν hconv htraj hk1 hη'_eq
    (fun t ht ↦ le_of_lt (hη' t ht)) (htraj.isMeasurableWrtIterate_const hk1 xStar)
  rw [htraj.integral_norm_init_sub_sq ℙ ν xStar] at hbasic
  refine (mul_le_mul_of_nonneg_left hbasic (le_of_lt (one_div_pos.mpr hS_pos))).trans_eq ?_
  have hS_ne : (∑ t ∈ Finset.Icc 1 T, η' t) ≠ 0 := ne_of_gt hS_pos
  field_simp [hS_ne]

private lemma suffix_term_weighted_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η η' : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hk : k ∈ Finset.Icc 1 (T - 1)) (hη'_eq : ∀ t ∈ Finset.Icc 1 (T - 1), η' t = η t)
    (hη' : ∀ t ∈ Finset.Icc 1 T, 0 < η' t) :
    (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
        ((1 / ∑ t ∈ Finset.Icc k T, η' t) *
          ∑ t ∈ Finset.Icc k T,
            η' t * ((∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) -
              (∫ ω, (expectedObjective ν f (x k ω) - expectedObjective ν f xStar) ∂ℙ))) ≤
      (1 / 2 : ℝ) * ((η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
        ((1 / ∑ t ∈ Finset.Icc k T, η' t) *
          ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ))) := by
  obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk
  have hk_le_T : k ≤ T := by omega
  have hk1T : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hk_le_T⟩
  have h_sum_eq :
      (∑ t ∈ Finset.Icc k T,
        η' t * ((∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) -
          (∫ ω, (expectedObjective ν f (x k ω) - expectedObjective ν f xStar) ∂ℙ))) =
      ∑ t ∈ Finset.Icc k T,
        η' t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ) := by
    refine Finset.sum_congr rfl (fun t ht ↦ ?_)
    have ht1T : t ∈ Finset.Icc 1 T :=
      Finset.mem_Icc.mpr ⟨le_trans hk1 (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩
    rw [integral_sub_expectedObjective_eq ℙ ν xStar htraj hk1T ht1T]
  rw [h_sum_eq]
  have hbasic := basic_ineq_modified_terminal ℙ ν hconv htraj hk1T hη'_eq
    (fun t ht ↦ le_of_lt (hη' t (Finset.mem_Icc.mpr
      ⟨le_trans hk1 (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩)))
    (htraj.isMeasurableWrtIterate_self hk1T)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero, zero_add] at hbasic
  have hηk_pos : 0 < η' k := hη' k hk1T
  have hSk1_pos : 0 < ∑ t ∈ Finset.Icc (k + 1) T, η' t :=
    sum_Icc_pos_of_pos (by omega) (by omega) hη'
  have hSk_pos : 0 < ∑ t ∈ Finset.Icc k T, η' t := sum_Icc_pos_of_pos hk1 hk_le_T hη'
  have hcoeff_nonneg :
      0 ≤ (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) * (1 / ∑ t ∈ Finset.Icc k T, η' t) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hbasic hcoeff_nonneg]

/-- **Terminal-weight independence (Appendix E, Remark E.3(ii), `appendix.tex:479-484`)**:
because the terminal iterate $x_T$ does not depend on the final step size $\eta_T$, replacing
$\eta_T$ with any positive weight $\eta'_T > 0$ (keeping $\eta'_t = \eta_t$ for $1 \le t \le T - 1$)
yields the last-iterate bound of Theorem E.2 evaluated at $\eta'$. -/
theorem general_last_iterate_bound_terminal_indep {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η η' : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hT : 1 ≤ T) (hη'_eq : ∀ t ∈ Finset.Icc 1 (T - 1), η' t = η t)
    (hη' : ∀ t ∈ Finset.Icc 1 T, 0 < η' t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, η' t) +
        (∑ t ∈ Finset.Icc 1 T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ t ∈ Finset.Icc 1 T, η' t) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η' t) *
              ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) := by
  let q : ℕ → ℝ := fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ
  have hqt := qt_equality q η' hT hη'
  have h1 := first_term_weighted_bound ℙ ν hconv xStar htraj hT hη'_eq hη'
  have h2 :
      (∑ k ∈ Finset.Icc 1 (T - 1),
        (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η' t) * ∑ t ∈ Finset.Icc k T, η' t * (q t - q k))) ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η' k / ∑ t ∈ Finset.Icc (k + 1) T, η' t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η' t) *
            ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      suffix_term_weighted_bound ℙ ν hconv xStar htraj hk hη'_eq hη'
  change q T ≤ _; linarith [hqt, h1, h2]

/-- **General last-iterate suboptimality bound for stochastic subgradient descent**
(Appendix E, Theorem E.2, `appendix.tex:469-477`):
For any positive step-size sequence $\eta_1, \ldots, \eta_T > 0$, any reference point
$x_\star \in \mathbb{R}^d$, and any trajectory $x_{t+1} = x_t - \eta_t g_t$ with
$g_t \in \partial f(x_t, s_t)$ of a samplewise convex objective $f$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{\|x_1 - x_\star\|^2}{2 \sum_{t=1}^T \eta_t} +
  \frac{\sum_{t=1}^T \eta_t^2 \mathbb{E}\|g_t\|^2}{2 \sum_{t=1}^T \eta_t} +
  \frac12 \sum_{k=1}^{T-1} \frac{\eta_k}{\sum_{t=k+1}^T \eta_t}
    \left(\frac{1}{\sum_{t=k}^T \eta_t} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|^2\right).$$ -/
theorem general_last_iterate_bound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, η t) +
        (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ t ∈ Finset.Icc 1 T, η t) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η t) *
              ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) :=
  general_last_iterate_bound_terminal_indep ℙ ν xStar hconv htraj hT (fun _ _ ↦ rfl) hη

/-- Anytime version of `general_last_iterate_bound` (Appendix E, Remark E.3(i),
`appendix.tex:479-484`): for any prefix step $t \in \{1, \ldots, T\}$, the expected suboptimality
$\mathbb{E}[f(x_t) - f(x_\star)]$ is bounded by the last-iterate bound evaluated on
$\eta_1, \ldots, \eta_t$. -/
theorem anytime_general_last_iterate_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T t : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (ht : t ∈ Finset.Icc 1 T) (hη : ∀ j ∈ Finset.Icc 1 T, 0 < η j) :
    (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ j ∈ Finset.Icc 1 t, η j) +
        (∑ j ∈ Finset.Icc 1 t, (η j) ^ 2 * (∫ ω, ‖g j ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ j ∈ Finset.Icc 1 t, η j) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (t - 1),
          (η k / ∑ j ∈ Finset.Icc (k + 1) t, η j) *
            ((1 / ∑ j ∈ Finset.Icc k t, η j) *
              ∑ j ∈ Finset.Icc k t, (η j) ^ 2 * (∫ ω, ‖g j ω‖ ^ 2 ∂ℙ)) := by
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  exact general_last_iterate_bound ℙ ν xStar hconv (htraj.truncate htT) ht1
    (fun j hj ↦ hη j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans htT⟩))

/-- **Strict inequality witness for Appendix E, Theorem E.2 (`\label{thm:general}`,
`appendix.tex:469-477`)**:
In `arXiv:2501.18965v2`, Theorem E.2 (`appendix.tex:474`) states the upper bound $\le$; this
example shows that the upper bound is a strict inequality in general (equality does not hold).
On $d = 1$, $T = 1$, $\eta_1 = 1$, samplewise convex objective $f(x, s) = 0$, subgradients
$g_t = 0$, and $x_1 = e_0 \ne 0 = x_\star$ (so $\|x_1 - x_\star\| = 1 > 0$), all hypotheses of
Theorem E.2 hold, the left-hand side $\mathbb{E}[f(x_T) - f(x_\star)]$ equals $0$, and the
right-hand side equals $1 / 2 \ne 0$. -/
theorem general_last_iterate_eq_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    let f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ _ ↦ 0
    let η : ℕ → ℝ := constSchedule
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ x₁
    let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let s : ℕ → Unit → Unit := fun _ _ ↦ ()
    IsSampleConvex f ∧ IsUnitSGDTrajectory P ν f 1 η x₁ x g s ∧
    (∀ t ∈ Finset.Icc 1 1, 0 < η t) ∧ ‖x₁ - xStar‖ = 1 ∧
    (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f xStar) ∂P) = 0 ∧
    (‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
      (∑ t ∈ Finset.Icc 1 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P)) /
        (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (1 - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) 1, η t) *
          ((1 / ∑ t ∈ Finset.Icc k 1, η t) *
            ∑ t ∈ Finset.Icc k 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P))) = 1 / 2 ∧
    (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f xStar) ∂P) ≠
      (‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
        (∑ t ∈ Finset.Icc 1 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P)) /
          (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (1 - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) 1, η t) *
            ((1 / ∑ t ∈ Finset.Icc k 1, η t) *
              ∑ t ∈ Finset.Icc k 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P))) := by
  dsimp only
  set P : Measure Unit := Measure.dirac (); set ν : Measure Unit := Measure.dirac ()
  set f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ _ ↦ 0
  set η : ℕ → ℝ := constSchedule
  set x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  set xStar : EuclideanSpace ℝ (Fin 1) := 0
  set x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ x₁
  set g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  set s : ℕ → Unit → Unit := fun _ _ ↦ ()
  have hconv : IsSampleConvex f := by
    rw [isSampleConvex_iff]; intro _; exact convexOn_const 0 convex_univ
  have htraj : IsUnitSGDTrajectory P ν f 1 η x₁ x g s :=
    { init := fun _ ↦ rfl
      step := fun _ _ _ ↦ by dsimp [x, g]; rw [smul_zero, sub_zero]
      subgrad := fun _ _ _ ↦ by
        rw [mem_sampleSubdiff_iff]; intro ε hε
        exact Filter.Eventually.of_forall fun y ↦ by
          simp only [f, g, inner_zero_left, add_zero, sub_le_self_iff]
          exact mul_nonneg hε.le (norm_nonneg _)
      measurable_x := fun _ _ ↦ measurable_const
      measurable_s := fun _ _ ↦ measurable_const
      law_s := fun _ _ ↦ by dsimp [s, P, ν]; rw [Measure.map_const, measure_univ, one_smul]
      indep_x_s := fun _ _ _ _ ↦
        ProbabilityTheory.indepFun_const_right (X := fun _ : Unit ↦ x₁) ()
      integrable_norm_g_sq := fun _ _ ↦ by dsimp [g]; exact integrable_const _
      integrable_sample_x := fun _ _ ↦ integrable_zero _ _ _
      integrable_sample_const := fun _ ↦ integrable_zero _ _ _ }
  have hη : ∀ t ∈ Finset.Icc 1 1, 0 < η t := fun t _ ↦ constSchedule_pos t
  have hnorm : ‖x₁ - xStar‖ = 1 := by
    dsimp [x₁, xStar]; rw [sub_zero]; exact EuclideanSpace.orthonormal_single.1 0
  have hlhs : (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f xStar) ∂P) = 0 := by
    simp [f]
  have hrhs :
      (‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
        (∑ t ∈ Finset.Icc 1 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P)) /
          (2 * ∑ t ∈ Finset.Icc 1 1, η t) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (1 - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) 1, η t) *
            ((1 / ∑ t ∈ Finset.Icc k 1, η t) *
              ∑ t ∈ Finset.Icc k 1, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂P))) = 1 / 2 := by
    rw [hnorm]; simp [η, g]
  refine ⟨hconv, htraj, hη, hnorm, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end GeneralLastIterate

/-! ### 2. Schedule-Factored Last-Iterate Bound and Optimal Base Learning-Rate Corollary -/

section ScheduleFactoredAndOptimalLR

private lemma sum_Icc_mul_const_left (γ : ℝ) (η : ℕ → ℝ) (a b : ℕ) :
    (∑ t ∈ Finset.Icc a b, γ * η t) = γ * ∑ t ∈ Finset.Icc a b, η t := by
  rw [← Finset.mul_sum]

private lemma sum_Icc_sq_mul_const_left (γ : ℝ) (η E : ℕ → ℝ) (a b : ℕ) :
    (∑ t ∈ Finset.Icc a b, (γ * η t) ^ 2 * E t) =
      γ ^ 2 * ∑ t ∈ Finset.Icc a b, (η t) ^ 2 * E t := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- **Schedule-factored convex last-iterate suboptimality bound** (Section 3, Theorem 3.1,
`\eqref{eqn:bound-schedule-convex}`, `paper.tex:214-223`):
For iterates $x_{t+1} = x_t - \gamma \eta_t g_t$ with base learning-rate $\gamma > 0$, positive
schedule $\eta_1, \ldots, \eta_T > 0$, reference point $x_\star \in \mathbb{R}^d$, and samplewise
convex objective $f$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{1}{2 \gamma \sum_{t=1}^T \eta_t}
    \left(\|x_1 - x_\star\|^2 + \gamma^2 \sum_{t=1}^T \eta_t^2 \mathbb{E}\|g_t\|^2\right) +
  \frac{\gamma}{2} \sum_{k=1}^{T-1} \frac{\eta_k}{\sum_{t=k+1}^T \eta_t}
    \left(\frac{1}{\sum_{t=k}^T \eta_t} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|^2\right).$$ -/
theorem convex_last_iterate_bound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 +
          γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) +
      (γ / 2) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) *
            ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) := by
  have hunit := isSGDTrajectory_iff.mp htraj
  have hγη : ∀ t ∈ Finset.Icc 1 T, 0 < γ * η t := fun t ht ↦ mul_pos hγ (hη t ht)
  refine (general_last_iterate_bound ℙ ν xStar hconv hunit hT hγη).trans_eq ?_
  let E : ℕ → ℝ := fun t ↦ ∫ ω, ‖g t ω‖ ^ 2 ∂ℙ
  change ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, γ * η t) +
      (∑ t ∈ Finset.Icc 1 T, (γ * η t) ^ 2 * E t) / (2 * ∑ t ∈ Finset.Icc 1 T, γ * η t) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
        ((γ * η k) / ∑ t ∈ Finset.Icc (k + 1) T, γ * η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, γ * η t) *
            ∑ t ∈ Finset.Icc k T, (γ * η t) ^ 2 * E t) = _
  rw [sum_Icc_mul_const_left γ η 1 T, sum_Icc_sq_mul_const_left γ η E 1 T]
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hS_ne : (∑ t ∈ Finset.Icc 1 T, η t) ≠ 0 := ne_of_gt (sum_Icc_pos_of_pos le_rfl hT hη)
  have h_first :
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ * ∑ t ∈ Finset.Icc 1 T, η t)) +
        (γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * E t) /
          (2 * (γ * ∑ t ∈ Finset.Icc 1 T, η t)) =
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * E t) := by
    field_simp [hγ_ne, hS_ne]
  have h_second :
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
        ((γ * η k) / ∑ t ∈ Finset.Icc (k + 1) T, γ * η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, γ * η t) *
            ∑ t ∈ Finset.Icc k T, (γ * η t) ^ 2 * E t) =
      (γ / 2) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * E t) := by
    have hcongr : ∀ k ∈ Finset.Icc 1 (T - 1),
        ((γ * η k) / ∑ t ∈ Finset.Icc (k + 1) T, γ * η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, γ * η t) * ∑ t ∈ Finset.Icc k T, (γ * η t) ^ 2 * E t) =
        γ * ((η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * E t)) := by
      intro k hk
      obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk
      rw [sum_Icc_mul_const_left γ η (k + 1) T, sum_Icc_mul_const_left γ η k T,
        sum_Icc_sq_mul_const_left γ η E k T]
      have hSk1_ne : (∑ t ∈ Finset.Icc (k + 1) T, η t) ≠ 0 :=
        ne_of_gt (sum_Icc_pos_of_pos (by omega) (by omega) hη)
      have hSk_ne : (∑ t ∈ Finset.Icc k T, η t) ≠ 0 :=
        ne_of_gt (sum_Icc_pos_of_pos hk1 (by omega) hη)
      field_simp [hγ_ne, hSk1_ne, hSk_ne]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]; ring
  rw [h_first, h_second]

/-- **Last-iterate suboptimality bound in terms of $\mathcal{T}_1$ and $\mathcal{T}_2$**
(Section 3, Corollary 3.3, `\eqref{eqn:convex-lipschitz-bound}`,
`paper.tex:249-258`):
Under samplewise convexity `IsSampleConvex f`, trajectory `IsSGDTrajectory`, and second-moment
subgradient bound `HasGradNormSqBound ℙ T g G`,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{\mathcal{T}_1(\eta_{1:T}, \|x_1 - x_\star\|, T)}{\gamma} +
  \gamma \mathcal{T}_2(\eta_{1:T}, G_{1:T}, T).$$ -/
theorem convex_lipschitz_bound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      termT1 η ‖x₁ - xStar‖ T / γ + γ * termT2 η G T := by
  refine (convex_last_iterate_bound ℙ ν xStar hconv htraj hT hγ hη).trans ?_
  rw [termT1_def, termT2_def]
  have hsum1 :
      (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
        ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2 :=
    Finset.sum_le_sum (fun t ht ↦
      mul_le_mul_of_nonneg_left (hG.integral_le ht) (sq_nonneg (η t)))
  have hsum2 :
      (∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) *
            ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ))) ≤
      ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) := by
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk
    have hηk : 0 < η k := hη k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hSk1 : 0 < ∑ t ∈ Finset.Icc (k + 1) T, η t :=
      sum_Icc_pos_of_pos (by omega) (by omega) hη
    have hSk : 0 < ∑ t ∈ Finset.Icc k T, η t := sum_Icc_pos_of_pos hk1 (by omega) hη
    have hinner :
        (∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
          ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2 :=
      Finset.sum_le_sum (fun t ht ↦
        mul_le_mul_of_nonneg_left
          (hG.integral_le (Finset.mem_Icc.mpr
            ⟨le_trans hk1 (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩))
          (sq_nonneg (η t)))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity)
  have hS_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η t := sum_Icc_pos_of_pos le_rfl hT hη
  have hS_ne : (∑ t ∈ Finset.Icc 1 T, η t) ≠ 0 := ne_of_gt hS_pos
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have h_split :
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) +
      (γ / 2) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) =
      (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) * ‖x₁ - xStar‖ ^ 2 / γ +
      γ * ((1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2)) := by
    field_simp [hS_ne, hγ_ne]; ring
  rw [← h_split]
  have h1 :
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 +
          γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hsum1 (sq_nonneg γ)) _) (by positivity)
  have h2 :
      (γ / 2) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) *
            ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
      (γ / 2) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum2 (by positivity)
  linarith

/-- Equivalent formulation of `convex_lipschitz_bound` using `omegaBound`. -/
theorem convex_lipschitz_omegaBound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      omegaBound η G ‖x₁ - xStar‖ γ T := by
  rw [omegaBound_def]; exact convex_lipschitz_bound ℙ ν xStar hconv htraj hG hT hγ hη

/-- Last-iterate suboptimality bound in terms of $\mathcal{T}_1(\eta_{1:T}, D, T)$ and
$\mathcal{T}_2(\eta_{1:T}, G_{1:T}, T)$ for any upper bound $D \ge \|x_1 - x_\star\|$. -/
private lemma convex_lipschitz_bound_of_dist_le {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hD_le : ‖x₁ - xStar‖ ≤ D) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      termT1 η D T / γ + γ * termT2 η G T := by
  refine (convex_lipschitz_bound ℙ ν xStar hconv htraj hG hT hγ hη).trans ?_
  exact add_le_add_left
    (div_le_div_of_nonneg_right
      (termT1_mono_dist (fun t ht ↦ le_of_lt (hη t ht)) (norm_nonneg _) hD_le) (le_of_lt hγ)) _

/-- **Optimal base learning-rate suboptimality bound (with general distance bound
$D \ge \|x_1 - x_\star\|$, $D > 0$)** (Section 3, Corollary 3.3,
`paper.tex:249-258`):
Choosing $\gamma = \gamma^\star = \sqrt{\mathcal{T}_1(\eta_{1:T}, D, T) /
\mathcal{T}_2(\eta_{1:T}, G_{1:T}, T)}$ yields
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  2 \sqrt{\mathcal{T}_1(\eta_{1:T}, D, T)\, \mathcal{T}_2(\eta_{1:T}, G_{1:T}, T)}.$$ -/
theorem convex_optimal_base_lr_bound_of_dist_le {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hD_le : ‖x₁ - xStar‖ ≤ D) (hD_pos : 0 < D) (hγ_eq : γ = optimalBaseLR η G D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      2 * Real.sqrt (termT1 η D T * termT2 η G T) := by
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]; exact optimalBaseLR_pos hT (ne_of_gt hD_pos) hη (fun t ht ↦ hG.pos ht)
  refine (convex_lipschitz_bound_of_dist_le ℙ ν xStar hconv htraj hG hT hγ_pos hη hD_le).trans_eq ?_
  rw [← omegaBound_def, hγ_eq]
  exact omegaBound_at_optimalBaseLR D
    (termT1_nonneg D (fun t ht ↦ le_of_lt (hη t ht))) (termT2_pos hT hη (fun t ht ↦ hG.pos ht))

/-- **Optimal base learning-rate suboptimality bound (at $D = \|x_1 - x_\star\|$ with
$x_1 \ne x_\star$)**:
When $\gamma = \gamma^\star = \mathrm{optimalBaseLR}\ \eta\ G\ \|x_1 - x_\star\|\ T$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  2 \sqrt{\mathcal{T}_1(\eta_{1:T}, \|x_1 - x_\star\|, T)\,
    \mathcal{T}_2(\eta_{1:T}, G_{1:T}, T)}.$$ -/
theorem convex_optimal_base_lr_bound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hx : x₁ ≠ xStar) (hγ_eq : γ = optimalBaseLR η G ‖x₁ - xStar‖ T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      2 * Real.sqrt (termT1 η ‖x₁ - xStar‖ T * termT2 η G T) :=
  convex_optimal_base_lr_bound_of_dist_le ℙ ν xStar hconv htraj hG hT hη le_rfl
    (norm_sub_pos_iff.mpr hx) hγ_eq

/-- **Anytime suboptimality bound $\mathbb{E}[f(x_t) - f(x_\star)] \le \Omega_t$**
(Section 3, Corollary 3.3, `\eqref{eqn:def-omega}`, `paper.tex:261-269`):
For every intermediate step $t \in \{1, \ldots, T\}$, the expected suboptimality at iterate $x_t$
is bounded above by $\Omega_t = \mathcal{T}_1(\eta_{1:t}, \|x_1 - x_\star\|, t) / \gamma +
\gamma \mathcal{T}_2(\eta_{1:t}, G_{1:t}, t)$. -/
theorem anytime_omegaBound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T t : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hγ : 0 < γ) (hη : ∀ j ∈ Finset.Icc 1 T, 0 < η j) (ht : t ∈ Finset.Icc 1 T) :
    (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      omegaBound η G ‖x₁ - xStar‖ γ t := by
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  exact convex_lipschitz_omegaBound ℙ ν xStar hconv (htraj.truncate htT) (hG.truncate htT) ht1 hγ
    (fun j hj ↦ hη j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans htT⟩))

/-- Anytime suboptimality bound $\mathbb{E}[f(x_t) - f(x_\star)] \le \Omega_t(D)$ for any upper
bound $D \ge \|x_1 - x_\star\|$. -/
theorem anytime_omegaBound_of_dist_le {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T t : ℕ} {γ D : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hγ : 0 < γ) (hη : ∀ j ∈ Finset.Icc 1 T, 0 < η j)
    (hD_le : ‖x₁ - xStar‖ ≤ D) (ht : t ∈ Finset.Icc 1 T) :
    (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      omegaBound η G D γ t := by
  obtain ⟨_, htT⟩ := Finset.mem_Icc.mp ht
  refine (anytime_omegaBound ℙ ν xStar hconv htraj hG hγ hη ht).trans ?_
  exact omegaBound_mono_dist G
    (fun j hj ↦ le_of_lt (hη j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans htT⟩))) hγ (norm_nonneg _) hD_le

end ScheduleFactoredAndOptimalLR

/-! ### 3. Constant-Schedule Last-Iterate Suboptimality Rate -/

section ConstantScheduleRate

/-- **Constant-schedule last-iterate suboptimality bound** (Section 3.2, `paper.tex:316-325`):
For the constant schedule $\eta_t = 1$ (`constSchedule`), constant second-moment gradient bound
$G_t = G > 0$, distance bound $D \ge \|x_1 - x_\star\|$ with $D > 0$, and optimal base
learning-rate $\gamma = \gamma^\star$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{D G}{\sqrt{T}} \sqrt{1 + H_{T-1}}.$$ -/
theorem constSchedule_last_iterate_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D G : ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsSGDTrajectory ℙ ν f T γ constSchedule x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hT : 1 ≤ T) (hD_le : ‖x₁ - xStar‖ ≤ D) (hD_pos : 0 < D)
    (hγ_eq : γ = optimalBaseLR constSchedule (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (D * G / Real.sqrt (T : ℝ)) * Real.sqrt (1 + realHarmonic (T - 1)) := by
  have hG_pos : 0 < G := hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  refine (convex_optimal_base_lr_bound_of_dist_le ℙ ν xStar hconv htraj hG hT
    (fun t _ ↦ constSchedule_pos t) hD_le hD_pos hγ_eq).trans_eq ?_
  exact two_mul_sqrt_termT1_termT2_constSchedule hT (le_of_lt hD_pos) (le_of_lt hG_pos)

/-- Constant-schedule last-iterate bound at exact initial distance $D = \|x_1 - x_\star\|$ when
$x_1 \ne x_\star$. -/
theorem constSchedule_last_iterate_bound_self {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ G : ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsSGDTrajectory ℙ ν f T γ constSchedule x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G)) (hT : 1 ≤ T) (hx : x₁ ≠ xStar)
    (hγ_eq : γ = optimalBaseLR constSchedule (fun _ ↦ G) ‖x₁ - xStar‖ T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (‖x₁ - xStar‖ * G / Real.sqrt (T : ℝ)) * Real.sqrt (1 + realHarmonic (T - 1)) :=
  constSchedule_last_iterate_bound ℙ ν xStar hconv htraj hG hT le_rfl
    (norm_sub_pos_iff.mpr hx) hγ_eq

/-- Logarithmic upper bound for the constant schedule when $T \ge 2$: combining
`constSchedule_last_iterate_bound` with $H_{T-1} \le 1 + \ln(T - 1)$ gives
$$\mathbb{E}[f(x_T) - f(x_\star)] \le \frac{D G}{\sqrt{T}} \sqrt{2 + \ln(T - 1)}.$$ -/
theorem constSchedule_last_iterate_log_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D G : ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (hconv : IsSampleConvex f) (htraj : IsSGDTrajectory ℙ ν f T γ constSchedule x₁ x g s)
    (hG : HasGradNormSqBound ℙ T g (fun _ ↦ G))
    (hT : 2 ≤ T) (hD_le : ‖x₁ - xStar‖ ≤ D) (hD_pos : 0 < D)
    (hγ_eq : γ = optimalBaseLR constSchedule (fun _ ↦ G) D T) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (D * G / Real.sqrt (T : ℝ)) * Real.sqrt (2 + Real.log ((T - 1 : ℕ) : ℝ)) := by
  have hT1 : 1 ≤ T := by omega
  have hG_pos : 0 < G := hG.pos (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)
  refine (constSchedule_last_iterate_bound ℙ ν xStar hconv htraj hG hT1 hD_le hD_pos hγ_eq).trans ?_
  have hharm : realHarmonic (T - 1) ≤ 1 + Real.log ((T - 1 : ℕ) : ℝ) :=
    (bound_harmonic_number (by omega : 1 ≤ T - 1)).2.2.2.2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)

end ConstantScheduleRate

/-! ### 4. Ablation Min-Suboptimality Bounds -/

section AblationMinSuboptimality

/-- **Standard minimum-suboptimality bound for stochastic subgradient descent**
(Appendix A, Theorem A.1, `\eqref{eqn:min-bound}`,
`appendix.tex:28-38`):
Under samplewise convexity `IsSampleConvex f`, trajectory `IsSGDTrajectory`, and second-moment
subgradient bound `HasGradNormSqBound ℙ T g G`,
$$\min_{1 \le t \le T} \mathbb{E}[f(x_t) - f(x_\star)] \le
  \frac{1}{2 \gamma \sum_{t=1}^T \eta_t}
    \left(\|x_1 - x_\star\|^2 + \gamma^2 \sum_{t=1}^T \eta_t^2 G_t^2\right).$$ -/
theorem standard_min_rate_bound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (1 / (2 * γ * ∑ t ∈ Finset.Icc 1 T, η t)) *
        (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) := by
  have hunit := isSGDTrajectory_iff.mp htraj
  let q : ℕ → ℝ := fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ
  let m : ℝ := (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) q
  have hm_le : ∀ t ∈ Finset.Icc 1 T, m ≤ q t := fun t ht ↦ Finset.inf'_le q ht
  have hsum_m :
      (γ * ∑ t ∈ Finset.Icc 1 T, η t) * m ≤ ∑ t ∈ Finset.Icc 1 T, (γ * η t) * q t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun t ht ↦
      mul_le_mul_of_nonneg_left (hm_le t ht) (le_of_lt (mul_pos hγ (hη t ht))))
  have hbasic := basic_ineq_const ℙ ν hconv xStar hunit
    (fun t ht ↦ le_of_lt (mul_pos hγ (hη t ht)))
  have hG_sum :
      (∑ t ∈ Finset.Icc 1 T, (γ * η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) ≤
        γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2 := by
    rw [sum_Icc_sq_mul_const_left γ η (fun t ↦ ∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) 1 T]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg γ)
    exact Finset.sum_le_sum (fun t ht ↦
      mul_le_mul_of_nonneg_left (hG.integral_le ht) (sq_nonneg (η t)))
  have hcombined :
      (γ * ∑ t ∈ Finset.Icc 1 T, η t) * m ≤
        (1 / 2 : ℝ) *
          (‖x₁ - xStar‖ ^ 2 + γ ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) := by
    linarith [hsum_m, hbasic, hG_sum]
  have hS_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η t := sum_Icc_pos_of_pos le_rfl hT hη
  refine ((le_div_iff₀' (mul_pos hγ hS_pos)).mpr hcombined).trans_eq ?_
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hS_ne : (∑ t ∈ Finset.Icc 1 T, η t) ≠ 0 := ne_of_gt hS_pos
  field_simp [hγ_ne, hS_ne]

/-- Equivalent formulation of `standard_min_rate_bound` using `ablationOmegaBound`. -/
theorem standard_min_rate_ablationOmegaBound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ablationOmegaBound η G ‖x₁ - xStar‖ γ T := by
  rw [ablationOmegaBound_def]; exact standard_min_rate_bound ℙ ν xStar hconv htraj hG hT hγ hη

/-- Anytime ablation minimum-suboptimality bound: for every intermediate horizon
$t \in \{1, \ldots, T\}$,
$\min_{1 \le s \le t} \mathbb{E}[f(x_s) - f(x_\star)] \le \Omega_t^{\mathrm{ablation}}$. -/
theorem anytime_ablationOmegaBound {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T t : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hγ : 0 < γ) (hη : ∀ j ∈ Finset.Icc 1 T, 0 < η j) (ht : t ∈ Finset.Icc 1 T) :
    (Finset.Icc 1 t).inf' (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp ht).1)
        (fun j ↦ ∫ ω, (expectedObjective ν f (x j ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ablationOmegaBound η G ‖x₁ - xStar‖ γ t := by
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  exact standard_min_rate_ablationOmegaBound ℙ ν xStar hconv (htraj.truncate htT)
    (hG.truncate htT) ht1 hγ (fun j hj ↦ hη j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans htT⟩))

/-- **Optimal-$\gamma^\star$ minimum-suboptimality bound** (Appendix A, Theorem A.1,
`appendix.tex:28-38`):
For any distance upper bound $D \ge \|x_1 - x_\star\|$ with $D > 0$, choosing
$\gamma = \mathrm{ablationOptimalBaseLR}\ \eta\ G\ D\ T =
D / \sqrt{\sum_{t=1}^T G_t^2 \eta_t^2}$ gives
$$\min_{1 \le t \le T} \mathbb{E}[f(x_t) - f(x_\star)] \le
  \frac{D \sqrt{\sum_{t=1}^T G_t^2 \eta_t^2}}{\sum_{t=1}^T \eta_t}.$$ -/
theorem standard_min_rate_optimal_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ D : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hD_le : ‖x₁ - xStar‖ ≤ D) (hD_pos : 0 < D) (hγ_eq : γ = ablationOptimalBaseLR η G D T) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (D * Real.sqrt (∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2)) /
        (∑ t ∈ Finset.Icc 1 T, η t) := by
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]; exact ablationOptimalBaseLR_pos hT hD_pos hη (fun t ht ↦ hG.pos ht)
  have hmin := standard_min_rate_ablationOmegaBound ℙ ν xStar hconv htraj hG hT hγ_pos hη
  have hmono := ablationOmegaBound_mono_dist G (fun t ht ↦ le_of_lt (hη t ht)) hγ_pos
    (norm_nonneg _) hD_le
  refine (hmin.trans hmono).trans_eq ?_
  rw [hγ_eq]; exact ablationOmegaBound_at_ablationOptimalBaseLR hT hD_pos hη (fun t ht ↦ hG.pos ht)

/-- Specialization of `standard_min_rate_optimal_bound` to exact initial distance
$D = \|x_1 - x_\star\|$ when $x_1 \ne x_\star$. -/
theorem standard_min_rate_optimal_bound_self {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {γ : ℝ} {η G : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsSGDTrajectory ℙ ν f T γ η x₁ x g s) (hG : HasGradNormSqBound ℙ T g G)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hx : x₁ ≠ xStar) (hγ_eq : γ = ablationOptimalBaseLR η G ‖x₁ - xStar‖ T) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (‖x₁ - xStar‖ * Real.sqrt (∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2)) /
        (∑ t ∈ Finset.Icc 1 T, η t) :=
  standard_min_rate_optimal_bound ℙ ν xStar hconv htraj hG hT hη le_rfl
    (norm_sub_pos_iff.mpr hx) hγ_eq

end AblationMinSuboptimality

/-! ### 5. Intended-Domain Non-Vacuity on Non-Smooth Convex $\ell_\infty$-Norm Regression -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity witness for the last-iterate and minimum-suboptimality
convergence theorems on the non-smooth convex $\ell_\infty$-norm regression objective**:
In any dimension $d + 1 \ge 1$, for any number of rows $m + 1 \ge 1$, any horizon $T \ge 1$, and
any positive schedule $\eta_1, \ldots, \eta_T > 0$, choosing the optimal base learning-rate
$\gamma^\star = \mathrm{optimalBaseLR}\ \eta\ (\mathrm{fun}\ \_ \mapsto 1)\ 1\ T > 0$ on the
$\ell_\infty$-norm regression problem $f(x, s) = \|A x - b\|_\infty$ produces a non-degenerate
trajectory ($x_1 \ne x_\star$, $f(x_1) = 1 > 0 = f(x_\star)$, $\mathbb{E}\|g_t\|^2 = 1$)
simultaneously satisfying the last-iterate bound `convex_lipschitz_omegaBound`, the anytime bound
`anytime_omegaBound`, and the minimum-suboptimality bound
`standard_min_rate_ablationOmegaBound`. -/
theorem exists_lInfRegression_last_iterate_bound_witness
    (d m : ℕ) {T : ℕ} (hT : 1 ≤ T) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    let P : Measure Unit := Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    let γ : ℝ := optimalBaseLR η (fun _ ↦ 1) 1 T
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1))) (s : ℕ → Unit → Unit),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
      0 < γ ∧ x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧ IsSGDTrajectory P ν f T γ η x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 1) ∧
      (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂P) ≤
        omegaBound η (fun _ ↦ 1) ‖x₁ - xStar‖ γ T ∧
      (∀ t ∈ Finset.Icc 1 T,
        (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂P) ≤
          omegaBound η (fun _ ↦ 1) ‖x₁ - xStar‖ γ t) ∧
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂P) ≤
        ablationOmegaBound η (fun _ ↦ 1) ‖x₁ - xStar‖ γ T := by
  dsimp only
  set P : Measure Unit := Measure.dirac (); set ν : Measure Unit := Measure.dirac ()
  set γ : ℝ := optimalBaseLR η (fun _ ↦ 1) 1 T
  have hγ_pos : 0 < γ := optimalBaseLR_pos hT one_ne_zero hη (fun _ _ ↦ zero_lt_one)
  obtain ⟨A, b, x₁, xStar, x, g, s, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG, _⟩ :=
    exists_lInfRegression_sgdTrajectory_witness d m T γ η
  refine ⟨A, b, x₁, xStar, x, g, s, hγ_pos, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG,
    convex_lipschitz_omegaBound P ν xStar hconv htraj hG hT hγ_pos hη,
    fun t ht ↦ anytime_omegaBound P ν xStar hconv htraj hG hγ_pos hη ht,
    standard_min_rate_ablationOmegaBound P ν xStar hconv htraj hG hT hγ_pos hη⟩

/-- **Genuine stochastic `Measure.pi` intended-domain witness for the last-iterate and
minimum-suboptimality convergence theorems**:
Equipping `Ω = Fin T → Bool` with the uniform product probability measure `Measure.pi ν` and using
the non-smooth $\ell_\infty$-norm regression loss with symmetric linear tilt
`(if b₀ then 1/2 else -1/2) * ⟪A 0, z⟫_ℝ`, the trajectory evolves genuinely randomly when `T ≥ 2`
and simultaneously satisfies `convex_lipschitz_omegaBound`, `anytime_omegaBound`, and
`standard_min_rate_ablationOmegaBound`. -/
theorem exists_lInfRegression_stochastic_last_iterate_bound_witness
    (d m : ℕ) {T : ℕ} (hT : 1 ≤ T) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
    let γ : ℝ := optimalBaseLR η (fun _ ↦ 3 / 2) 1 T
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)))
      (s : ℕ → (Fin T → Bool) → Bool),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Bool → ℝ := fun z b₀ ↦
        lInfRegressionLoss A b z + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪A 0, z⟫_ℝ
      0 < γ ∧ x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧
      @IsSGDTrajectory (d + 1) (Fin T → Bool) Bool _ _ P ν f T γ η x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 3 / 2) ∧
      (∀ t ∈ Finset.Icc 1 T, P {ω | s t ω = true} = 1 / 2) ∧
      (2 ≤ T → ∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂) ∧
      (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂P) ≤
        omegaBound η (fun _ ↦ 3 / 2) ‖x₁ - xStar‖ γ T ∧
      (∀ t ∈ Finset.Icc 1 T,
        (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂P) ≤
          omegaBound η (fun _ ↦ 3 / 2) ‖x₁ - xStar‖ γ t) ∧
      (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
        (fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂P) ≤
        ablationOmegaBound η (fun _ ↦ 3 / 2) ‖x₁ - xStar‖ γ T := by
  dsimp only
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
  let γ : ℝ := optimalBaseLR η (fun _ ↦ 3 / 2) 1 T
  have hγ_pos : 0 < γ :=
    optimalBaseLR_pos hT one_ne_zero hη fun _ _ ↦ by norm_num
  have hstep1_ne : γ * η 1 ≠ 0 :=
    (mul_pos hγ_pos (hη 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).ne'
  obtain ⟨hP, hν, A, b, x₁, xStar, x, g, s,
      hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj, hG, hprob, hstoch⟩ :=
    exists_lInfRegression_stochastic_sgdTrajectory_witness d m hT γ η
  have : IsProbabilityMeasure P := hP
  have : IsProbabilityMeasure ν := hν
  refine ⟨hP, hν, A, b, x₁, xStar, x, g, s, hγ_pos, hx_ne, hnorm1, hstar0, hx1_1, hconv, htraj,
    hG, hprob, fun hT2 ↦ hstoch hT2 hstep1_ne,
    convex_lipschitz_omegaBound P ν xStar hconv htraj hG hT hγ_pos hη,
    fun t ht ↦ anytime_omegaBound P ν xStar hconv htraj hG hγ_pos hη ht,
    standard_min_rate_ablationOmegaBound P ν xStar hconv htraj hG hT hγ_pos hη⟩

end IntendedDomainWitness

end Papers.arxiv_2501_18965
