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

public import Papers.arxiv_2501_18965.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fubini Expectation Bridge, Basic Inequality, and Non-Smooth $\ell_\infty$ Regression Model

This module builds the Fubini independence expectation bridge, the fundamental telescoping
subgradient inequality (`basic_ineq*` and `basic_ineq_modified_terminal`) under samplewise
convexity `(A1)`, and the non-smooth convex $\ell_\infty$-norm regression objective with both
deterministic and genuine stochastic `Measure.pi` witnesses from Fabian Schaipp, Alexander Hägele,
Adrien Taylor, Umut Simsekli, and Francis Bach, *The Surprising Agreement Between Convex
Optimization Theory and Learning-Rate Scheduling for Large Model Training* (`arXiv:2501.18965v2`),
under standard Lean axioms.

## Main declarations

- **Fubini independence expectation bridge**:
  `Papers.arxiv_2501_18965.integrable_expectedObjective_of_prod`,
  `Papers.arxiv_2501_18965.integrable_sample_eval_of_indepFun`,
  `Papers.arxiv_2501_18965.indepFun_integral_expectedObjective`,
  `Papers.arxiv_2501_18965.IsUnitSGDTrajectory.integrable_expectedObjective_x`,
  `Papers.arxiv_2501_18965.IsUnitSGDTrajectory.integrable_expectedObjective_wrtIterate`.
- **Basic inequality for stochastic subgradient trajectories (Appendix E, Lemma E.1)**:
  `Papers.arxiv_2501_18965.basic_ineq_with_terminal`,
  `Papers.arxiv_2501_18965.basic_ineq`,
  `Papers.arxiv_2501_18965.basic_ineq_const`,
  `Papers.arxiv_2501_18965.basic_ineq_self`,
  `Papers.arxiv_2501_18965.basic_ineq_modified_terminal`.
- **Non-smooth convex $\ell_\infty$-norm regression model & intended-domain witnesses**:
  `Papers.arxiv_2501_18965.lInfRegressionLoss`,
  `Papers.arxiv_2501_18965.convexOn_lInfRegressionLoss`,
  `Papers.arxiv_2501_18965.lInfRegressionLoss_two_distinct_subgrads_at_zero`,
  `Papers.arxiv_2501_18965.exists_lInfRegression_sgdTrajectory_witness`,
  `Papers.arxiv_2501_18965.exists_lInfRegression_stochastic_sgdTrajectory_witness`.

## Source correspondence

- Basic inequality (Appendix E, Lemma E.1 & Remark E.3(ii)): `appendix.tex:439-467, 479-484`.
- Non-smooth convex $\ell_\infty$-norm regression problem (Appendix B.1): `paper.tex:449-453`;
  `appendix.tex:101-106`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2501_18965

/-! ### 1. Fubini Independence Expectation Bridge -/

section FubiniBridge

/-- If $(x, s) \mapsto f(x, s)$ is integrable under the product measure
$(\mathrm{Measure.map}\ X\ \mathbb{P}) \times \nu$, then $\omega \mapsto f(X(\omega))$ is
$\mathbb{P}$-integrable. -/
theorem integrable_expectedObjective_of_prod {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (hF : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      ((Measure.map X ℙ).prod ν)) :
    Integrable (fun ω ↦ expectedObjective ν f (X ω)) ℙ := by
  have hleft : Integrable (expectedObjective ν f) (Measure.map X ℙ) := by
    rw [show expectedObjective ν f = fun x ↦ ∫ s, f x s ∂ν from
      funext (expectedObjective_apply ν f)]
    exact hF.integral_prod_left
  exact (integrable_map_measure hleft.aestronglyMeasurable hX.aemeasurable).mp hleft

/-- If $X$ and $Y$ are independent under $\mathbb{P}$ with
$\mathrm{Measure.map}\ Y\ \mathbb{P} = \nu$ and $(x, s) \mapsto f(x, s)$ is integrable under
$(\mathrm{Measure.map}\ X\ \mathbb{P}) \times \nu$, then the sample evaluation
$\omega \mapsto f(X(\omega), Y(\omega))$ is $\mathbb{P}$-integrable. -/
theorem integrable_sample_eval_of_indepFun {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure ℙ]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y)
    (hind : ProbabilityTheory.IndepFun X Y ℙ) (hlaw : Measure.map Y ℙ = ν)
    (hF : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      ((Measure.map X ℙ).prod ν)) :
    Integrable (fun ω ↦ f (X ω) (Y ω)) ℙ := by
  have hmap : Measure.map (fun ω ↦ (X ω, Y ω)) ℙ = (Measure.map X ℙ).prod ν := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hX.aemeasurable hY.aemeasurable).mp hind, hlaw]
  have hF' : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      (Measure.map (fun ω ↦ (X ω, Y ω)) ℙ) := hmap.symm ▸ hF
  exact (integrable_map_measure hF'.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mp hF'

/-- **Fubini independence expectation bridge**: if $X : \Omega \to \mathbb{R}^d$ and
$Y : \Omega \to S$ are independent under $\mathbb{P}$ with
$\mathrm{Measure.map}\ Y\ \mathbb{P} = \nu$, then
$\mathbb{E}_{\omega}[f(X(\omega), Y(\omega))] = \mathbb{E}_{\omega}[f(X(\omega))]$. -/
theorem indepFun_integral_expectedObjective {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y)
    (hind : ProbabilityTheory.IndepFun X Y ℙ) (hlaw : Measure.map Y ℙ = ν)
    (hF : Integrable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      ((Measure.map X ℙ).prod ν)) :
    (∫ ω, f (X ω) (Y ω) ∂ℙ) = ∫ ω, expectedObjective ν f (X ω) ∂ℙ := by
  have hmap : Measure.map (fun ω ↦ (X ω, Y ω)) ℙ = (Measure.map X ℙ).prod ν := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hX.aemeasurable hY.aemeasurable).mp hind, hlaw]
  have hF_map : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2)
      (Measure.map (fun ω ↦ (X ω, Y ω)) ℙ) := by rw [hmap]; exact hF.aestronglyMeasurable
  have h1 : (∫ ω, f (X ω) (Y ω) ∂ℙ) = ∫ p, f p.1 p.2 ∂((Measure.map X ℙ).prod ν) := by
    rw [← hmap, integral_map (hX.prodMk hY).aemeasurable hF_map]
  have h2 : (∫ p, f p.1 p.2 ∂((Measure.map X ℙ).prod ν)) =
      ∫ x, expectedObjective ν f x ∂(Measure.map X ℙ) := by
    simpa only [expectedObjective_apply] using
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × S ↦ f p.1 p.2) hF
  have hleft : Integrable (expectedObjective ν f) (Measure.map X ℙ) := by
    rw [show expectedObjective ν f = fun x ↦ ∫ s, f x s ∂ν from
      funext (expectedObjective_apply ν f)]
    exact hF.integral_prod_left
  have h3 : (∫ x, expectedObjective ν f x ∂(Measure.map X ℙ)) =
      ∫ ω, expectedObjective ν f (X ω) ∂ℙ :=
    integral_map hX.aemeasurable hleft.aestronglyMeasurable
  exact (h1.trans h2).trans h3

/-- Along any `IsUnitSGDTrajectory`, `ω ↦ expectedObjective ν f (x k ω)` is `ℙ`-integrable for
`k ∈ Finset.Icc 1 T`. -/
theorem IsUnitSGDTrajectory.integrable_expectedObjective_x {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ expectedObjective ν f (x k ω)) ℙ :=
  integrable_expectedObjective_of_prod ℙ ν
    (htraj.measurable_x k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩)) (htraj.integrable_sample_x k hk)

/-- Along any `IsUnitSGDTrajectory` and `u` measurable with respect to `x k`,
`ω ↦ expectedObjective ν f (u ω)` is `ℙ`-integrable. -/
theorem IsUnitSGDTrajectory.integrable_expectedObjective_wrtIterate
    {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hk : k ∈ Finset.Icc 1 T)
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    Integrable (fun ω ↦ expectedObjective ν f (u ω)) ℙ := by
  obtain ⟨_, _, hu_prod⟩ := isMeasurableWrtIterate_iff.mp hu
  exact integrable_expectedObjective_of_prod ℙ ν
    (hu.measurable (htraj.measurable_x k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩))) hu_prod

end FubiniBridge

/-! ### 2. Basic Inequality for Stochastic Subgradient Trajectories (Lemma E.1) -/

section BasicInequality

private lemma finset_Icc_succ_right {k m : ℕ} (hkm : k ≤ m + 1) :
    Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_sub_telescope (a : ℕ → ℝ) {k T : ℕ} (hkT : k ≤ T) :
    ∑ t ∈ Finset.Icc k T, (a t - a (t + 1)) = a k - a (T + 1) := by
  induction T, hkT using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]
  | succ m _ ih => rw [finset_Icc_succ_right (by omega), Finset.sum_insert (by simp), ih]; ring

private lemma step_pointwise_ineq {d : ℕ} {S : Type*}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f) {η_t : ℝ} (hη : 0 ≤ η_t)
    {x_t x_next g_t u_ω : EuclideanSpace ℝ (Fin d)} {s_t : S}
    (hstep : x_next = x_t - η_t • g_t) (hsub : g_t ∈ sampleSubdiff f s_t x_t) :
    η_t * (f x_t s_t - f u_ω s_t) ≤
      (1 / 2 : ℝ) * ‖x_t - u_ω‖ ^ 2 - (1 / 2 : ℝ) * ‖x_next - u_ω‖ ^ 2 +
        (1 / 2 : ℝ) * (η_t ^ 2 * ‖g_t‖ ^ 2) := by
  have hdiff : x_next - u_ω = (x_t - u_ω) - η_t • g_t := by rw [hstep, sub_right_comm]
  have hnorm : ‖x_next - u_ω‖ ^ 2 =
      ‖x_t - u_ω‖ ^ 2 - 2 * η_t * ⟪g_t, x_t - u_ω⟫_ℝ + η_t ^ 2 * ‖g_t‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x_t - u_ω) g_t,
      norm_smul, Real.norm_of_nonneg hη, mul_pow]; ring
  have hmul := mul_le_mul_of_nonneg_left (sub_le_inner_of_mem_sampleSubdiff hconv hsub u_ω) hη
  linarith

private lemma step_expected_lhs_eq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k t : ℕ} {η : ℕ → ℝ}
    {x₁ : EuclideanSpace ℝ (Fin d)} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc k T)
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) (a : ℝ) :
    Integrable (fun ω ↦ a * (f (x t ω) (s t ω) - f (u ω) (s t ω))) ℙ ∧
    (∫ ω, a * (f (x t ω) (s t ω) - f (u ω) (s t ω)) ∂ℙ) =
      a * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) := by
  obtain ⟨_, _, hu_prod⟩ := isMeasurableWrtIterate_iff.mp hu
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk; obtain ⟨hkt, htT⟩ := Finset.mem_Icc.mp ht
  have ht1T : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1.trans hkt, htT⟩
  have hxt_meas : Measurable (x t) :=
    htraj.measurable_x t (Finset.mem_Icc.mpr ⟨hk1.trans hkt, by omega⟩)
  have hxk_meas : Measurable (x k) := htraj.measurable_x k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
  have hu_meas : Measurable u := hu.measurable hxk_meas
  have hst_meas : Measurable (s t) := htraj.measurable_s t ht1T
  have hind_xt : ProbabilityTheory.IndepFun (x t) (s t) ℙ :=
    htraj.indep_x_s t ht1T t (Finset.mem_Icc.mpr ⟨le_rfl, htT⟩)
  have hind_u : ProbabilityTheory.IndepFun u (s t) ℙ := hu.indepFun (htraj.indep_x_s k hk t ht)
  have hlaw : Measure.map (s t) ℙ = ν := htraj.law_s t ht1T
  have hint_sample_xt : Integrable (fun ω ↦ f (x t ω) (s t ω)) ℙ :=
    integrable_sample_eval_of_indepFun ℙ ν hxt_meas hst_meas hind_xt hlaw
      (htraj.integrable_sample_x t ht1T)
  have hint_sample_u : Integrable (fun ω ↦ f (u ω) (s t ω)) ℙ :=
    integrable_sample_eval_of_indepFun ℙ ν hu_meas hst_meas hind_u hlaw hu_prod
  have hint_exp_xt : Integrable (fun ω ↦ expectedObjective ν f (x t ω)) ℙ :=
    htraj.integrable_expectedObjective_x ℙ ν ht1T
  have hint_exp_u : Integrable (fun ω ↦ expectedObjective ν f (u ω)) ℙ :=
    htraj.integrable_expectedObjective_wrtIterate ℙ ν hk hu
  have hexp_xt : (∫ ω, f (x t ω) (s t ω) ∂ℙ) = ∫ ω, expectedObjective ν f (x t ω) ∂ℙ :=
    indepFun_integral_expectedObjective ℙ ν hxt_meas hst_meas hind_xt hlaw
      (htraj.integrable_sample_x t ht1T)
  have hexp_u : (∫ ω, f (u ω) (s t ω) ∂ℙ) = ∫ ω, expectedObjective ν f (u ω) ∂ℙ :=
    indepFun_integral_expectedObjective ℙ ν hu_meas hst_meas hind_u hlaw hu_prod
  refine ⟨(hint_sample_xt.sub hint_sample_u).const_mul a, ?_⟩
  rw [integral_const_mul, integral_sub hint_sample_xt hint_sample_u, hexp_xt, hexp_u,
    ← integral_sub hint_exp_xt hint_exp_u]

private lemma single_step_expected_ineq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k t : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc k T) (hη_t : 0 ≤ η t)
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * (∫ ω, ‖x t ω - u ω‖ ^ 2 ∂ℙ) -
        (1 / 2 : ℝ) * (∫ ω, ‖x (t + 1) ω - u ω‖ ^ 2 ∂ℙ) +
        (1 / 2 : ℝ) * ((η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) := by
  obtain ⟨_, hu_sq, _⟩ := isMeasurableWrtIterate_iff.mp hu
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk; obtain ⟨hkt, htT⟩ := Finset.mem_Icc.mp ht
  have ht1T : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1.trans hkt, htT⟩
  obtain ⟨hint_lhs, hlhs_eq⟩ := step_expected_lhs_eq ℙ ν htraj hk ht hu (η t)
  have hint_d1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖x t ω - u ω‖ ^ 2) ℙ :=
    (hu_sq t (Finset.mem_Icc.mpr ⟨hkt, by omega⟩)).const_mul (1 / 2 : ℝ)
  have hint_d2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖x (t + 1) ω - u ω‖ ^ 2) ℙ :=
    (hu_sq (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).const_mul (1 / 2 : ℝ)
  have hint_d12 : Integrable (fun ω ↦
      (1 / 2 : ℝ) * ‖x t ω - u ω‖ ^ 2 - (1 / 2 : ℝ) * ‖x (t + 1) ω - u ω‖ ^ 2) ℙ :=
    hint_d1.sub hint_d2
  have hint_g2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ((η t) ^ 2 * ‖g t ω‖ ^ 2)) ℙ :=
    ((htraj.integrable_norm_g_sq t ht1T).const_mul ((η t) ^ 2)).const_mul (1 / 2 : ℝ)
  have hmono : (∫ ω, η t * (f (x t ω) (s t ω) - f (u ω) (s t ω)) ∂ℙ) ≤
      ∫ ω, ((1 / 2 : ℝ) * ‖x t ω - u ω‖ ^ 2 - (1 / 2 : ℝ) * ‖x (t + 1) ω - u ω‖ ^ 2 +
        (1 / 2 : ℝ) * ((η t) ^ 2 * ‖g t ω‖ ^ 2)) ∂ℙ :=
    integral_mono hint_lhs (hint_d12.add hint_g2)
      fun ω ↦ step_pointwise_ineq hconv hη_t (htraj.step t ht1T ω) (htraj.subgrad t ht1T ω)
  rw [hlhs_eq] at hmono; refine hmono.trans_eq ?_
  rw [integral_add hint_d12 hint_g2, integral_sub hint_d1 hint_d2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Basic inequality for stochastic subgradient trajectories (with terminal distance term)**:
for any $1 \le k \le T$ and any reference vector $u$ measurable with respect to $x_k$,
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(u)] \le
  \frac12 \mathbb{E}\|x_k - u\|^2 - \frac12 \mathbb{E}\|x_{T+1} - u\|^2 +
  \frac12 \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|^2.$$ -/
theorem basic_ineq_with_terminal {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hk : k ∈ Finset.Icc 1 T)
    (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t) (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * (∫ ω, ‖x k ω - u ω‖ ^ 2 ∂ℙ) -
        (1 / 2 : ℝ) * (∫ ω, ‖x (T + 1) ω - u ω‖ ^ 2 ∂ℙ) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) := by
  have hsum := Finset.sum_le_sum fun t ht ↦
    single_step_expected_ineq ℙ ν hconv htraj hk ht (hη t ht) hu
  refine hsum.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Icc_sub_telescope (fun t ↦ (1 / 2 : ℝ) * ∫ ω, ‖x t ω - u ω‖ ^ 2 ∂ℙ)
      (Finset.mem_Icc.mp hk).2]

/-- **Basic inequality for stochastic subgradient trajectories** (Appendix E, Lemma E.1):
for any $1 \le k \le T$ and any reference vector $u$ measurable with respect to $x_k$,
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(u)] \le
  \frac12 \mathbb{E}\|x_k - u\|^2 + \frac12 \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|^2.$$ -/
theorem basic_ineq {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hk : k ∈ Finset.Icc 1 T)
    (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t) (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * (∫ ω, ‖x k ω - u ω‖ ^ 2 ∂ℙ) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) := by
  have hterm := basic_ineq_with_terminal ℙ ν hconv htraj hk hη hu
  have hnonneg : 0 ≤ ∫ ω, ‖x (T + 1) ω - u ω‖ ^ 2 ∂ℙ :=
    integral_nonneg fun ω ↦ sq_nonneg ‖x (T + 1) ω - u ω‖
  linarith

/-- Specialization of `basic_ineq` to $k = 1$ and deterministic reference point
$u(\omega) = x_\star$:
$$\sum_{t=1}^T \eta_t \mathbb{E}[f(x_t) - f(x_\star)] \le
  \frac12 \|x_1 - x_\star\|^2 + \frac12 \sum_{t=1}^T \eta_t^2 \mathbb{E}\|g_t\|^2.$$ -/
theorem basic_ineq_const {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} (xStar : EuclideanSpace ℝ (Fin d))
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) :
    ∑ t ∈ Finset.Icc 1 T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hk1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hT⟩
    have h := basic_ineq ℙ ν hconv htraj hk1 hη (htraj.isMeasurableWrtIterate_const hk1 xStar)
    simpa [htraj.integral_norm_init_sub_sq ℙ ν xStar] using h

/-- Specialization of `basic_ineq` to the self-reference iterate $u = x_k$ ($1 \le k \le T$),
where $\mathbb{E}\|x_k - x_k\|^2 = 0$:
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(x_k)] \le
  \frac12 \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|^2.$$ -/
theorem basic_ineq_self {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hk : k ∈ Finset.Icc 1 T)
    (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) := by
  simpa using basic_ineq ℙ ν hconv htraj hk hη (htraj.isMeasurableWrtIterate_self hk)

private lemma terminal_step_expected_ineq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hk : k ∈ Finset.Icc 1 T) {a : ℝ} (ha : 0 ≤ a)
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    a * (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * (∫ ω, ‖x T ω - u ω‖ ^ 2 ∂ℙ) +
        (1 / 2 : ℝ) * (a ^ 2 * (∫ ω, ‖g T ω‖ ^ 2 ∂ℙ)) := by
  obtain ⟨_, hu_sq, _⟩ := isMeasurableWrtIterate_iff.mp hu
  obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hk
  have hT1T : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1.trans hkT, le_rfl⟩
  obtain ⟨hint_lhs, hlhs_eq⟩ :=
    step_expected_lhs_eq ℙ ν htraj hk (Finset.mem_Icc.mpr ⟨hkT, le_rfl⟩) hu a
  have hint_d1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖x T ω - u ω‖ ^ 2) ℙ :=
    (hu_sq T (Finset.mem_Icc.mpr ⟨hkT, Nat.le_succ T⟩)).const_mul (1 / 2 : ℝ)
  have hint_g2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (a ^ 2 * ‖g T ω‖ ^ 2)) ℙ :=
    ((htraj.integrable_norm_g_sq T hT1T).const_mul (a ^ 2)).const_mul (1 / 2 : ℝ)
  have hpt : ∀ ω, a * (f (x T ω) (s T ω) - f (u ω) (s T ω)) ≤
      (1 / 2 : ℝ) * ‖x T ω - u ω‖ ^ 2 + (1 / 2 : ℝ) * (a ^ 2 * ‖g T ω‖ ^ 2) := fun ω ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_inner_of_mem_sampleSubdiff hconv (htraj.subgrad T hT1T ω) (u ω)) ha
    have hnorm : ‖(x T ω - u ω) - a • g T ω‖ ^ 2 =
        ‖x T ω - u ω‖ ^ 2 - 2 * a * ⟪g T ω, x T ω - u ω⟫_ℝ + a ^ 2 * ‖g T ω‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x T ω - u ω) (g T ω),
        norm_smul, Real.norm_of_nonneg ha, mul_pow]; ring
    linarith [sq_nonneg ‖(x T ω - u ω) - a • g T ω‖]
  have hmono : (∫ ω, a * (f (x T ω) (s T ω) - f (u ω) (s T ω)) ∂ℙ) ≤
      ∫ ω, ((1 / 2 : ℝ) * ‖x T ω - u ω‖ ^ 2 + (1 / 2 : ℝ) * (a ^ 2 * ‖g T ω‖ ^ 2)) ∂ℙ :=
    integral_mono hint_lhs (hint_d1.add hint_g2) hpt
  rw [hlhs_eq] at hmono; refine hmono.trans_eq ?_
  rw [integral_add hint_d1 hint_g2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Modified-terminal basic inequality (`appendix.tex:479-484`, Remark E.3(ii)):
because $x_T$ does not depend on the final step size $\eta_T$, replacing $\eta_T$ by any
nonnegative $\eta'_T$ while preserving $\eta'_t = \eta_t$ for $1 \le t \le T - 1$ yields the basic
inequality weighted by $\eta'$. -/
theorem basic_ineq_modified_terminal {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    {T k : ℕ} {η η' : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s) (hk : k ∈ Finset.Icc 1 T)
    (hη'_eq : ∀ t ∈ Finset.Icc 1 (T - 1), η' t = η t)
    (hη' : ∀ t ∈ Finset.Icc k T, 0 ≤ η' t)
    (hu : IsMeasurableWrtIterate ℙ ν f T x k u) :
    ∑ t ∈ Finset.Icc k T,
        η' t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (1 / 2 : ℝ) * (∫ ω, ‖x k ω - u ω‖ ^ 2 ∂ℙ) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc k T, (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) := by
  obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hk
  have hT_ineq := terminal_step_expected_ineq ℙ ν hconv htraj hk
    (hη' T (Finset.mem_Icc.mpr ⟨hkT, le_rfl⟩)) hu
  rcases eq_or_lt_of_le hkT with rfl | hk_lt
  · simp only [Finset.Icc_self, Finset.sum_singleton]; exact hT_ineq
  · have hk_sub : k ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
    have hη_sub : ∀ t ∈ Finset.Icc k (T - 1), 0 ≤ η t := fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht
      rw [← hη'_eq t (Finset.mem_Icc.mpr ⟨le_trans hk1 ht.1, ht.2⟩)]
      exact hη' t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩)
    have hpre := basic_ineq_with_terminal ℙ ν hconv (htraj.truncate (by omega : T - 1 ≤ T))
      hk_sub hη_sub (hu.truncate (by omega : T - 1 ≤ T))
    rw [show T - 1 + 1 = T by omega] at hpre
    have hsplit : Finset.Icc k T = insert T (Finset.Icc k (T - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcongr1 : (∑ t ∈ Finset.Icc k (T - 1),
        η' t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ)) =
        ∑ t ∈ Finset.Icc k (T - 1),
          η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht
        rw [hη'_eq t (Finset.mem_Icc.mpr ⟨le_trans hk1 ht.1, ht.2⟩)]
    have hcongr2 : (∑ t ∈ Finset.Icc k (T - 1), (η' t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) =
        ∑ t ∈ Finset.Icc k (T - 1), (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ) :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht
        rw [hη'_eq t (Finset.mem_Icc.mpr ⟨le_trans hk1 ht.1, ht.2⟩)]
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hcongr1, hcongr2, mul_add]
    linarith

end BasicInequality

/-! ### 3. Non-Smooth Convex $\ell_\infty$-Norm Regression Model & Intended-Domain Witnesses -/

section LInfRegressionAndWitnesses

/-- The non-smooth convex $\ell_\infty$-norm regression objective
$f(x) = \|A x - b\|_\infty = \max_{1 \le i \le m+1} |\langle A_i, x \rangle - b_i|$ on
$\mathbb{R}^d$. -/
noncomputable def lInfRegressionLoss {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |⟪A i, x⟫_ℝ - b i|)

/-- Definitional unfolding of `lInfRegressionLoss`. -/
theorem lInfRegressionLoss_def {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lInfRegressionLoss A b x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |⟪A i, x⟫_ℝ - b i|) := by rfl

/-- Each residual magnitude $|\langle A_i, x \rangle - b_i|$ is bounded above by
`lInfRegressionLoss A b x`. -/
theorem le_lInfRegressionLoss {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)) :
    |⟪A i, x⟫_ℝ - b i| ≤ lInfRegressionLoss A b x :=
  Finset.le_sup' (fun j ↦ |⟪A j, x⟫_ℝ - b j|) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `lInfRegressionLoss A b x ≤ c`. -/
@[simp, grind =] theorem lInfRegressionLoss_le_iff {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    lInfRegressionLoss A b x ≤ c ↔ ∀ i : Fin (m + 1), |⟪A i, x⟫_ℝ - b i| ≤ c := by
  rw [lInfRegressionLoss_def, Finset.sup'_le_iff]; simp

/-- The $\ell_\infty$-norm regression loss is everywhere nonnegative. -/
theorem lInfRegressionLoss_nonneg {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lInfRegressionLoss A b x :=
  (abs_nonneg _).trans (le_lInfRegressionLoss A b x 0)

/-- When $b_i = \langle A_i, x_\star \rangle$ for an oracle parameter $x_\star \in \mathbb{R}^d$,
the $\ell_\infty$-norm regression loss vanishes at $x_\star$. -/
theorem lInfRegressionLoss_eq_zero_of_oracle {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (horacle : ∀ i, b i = ⟪A i, xStar⟫_ℝ) :
    lInfRegressionLoss A b xStar = 0 := by
  refine le_antisymm ?_ (lInfRegressionLoss_nonneg A b xStar)
  rw [lInfRegressionLoss_le_iff]; intro i; simp [horacle i]

/-- `lInfRegressionLoss A b x = 0` if and only if $\langle A_i, x \rangle = b_i$ for all $i$. -/
theorem lInfRegressionLoss_eq_zero_iff {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lInfRegressionLoss A b x = 0 ↔ ∀ i, ⟪A i, x⟫_ℝ = b i := by
  refine ⟨fun h i ↦ ?_, fun h ↦ lInfRegressionLoss_eq_zero_of_oracle A b x (fun i ↦ (h i).symm)⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ le_lInfRegressionLoss A b x i))

/-- When all rows of $A$ equal $a$ and all entries of $b$ equal $b_0$,
`lInfRegressionLoss` reduces to $|\langle a, x \rangle - b_0|$. -/
theorem lInfRegressionLoss_const_row {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lInfRegressionLoss (fun _ : Fin (m + 1) ↦ a) (fun _ : Fin (m + 1) ↦ b₀) x =
      |⟪a, x⟫_ℝ - b₀| :=
  le_antisymm ((lInfRegressionLoss_le_iff _ _ _ _).mpr fun _ ↦ le_rfl)
    (le_lInfRegressionLoss (fun _ : Fin (m + 1) ↦ a) (fun _ : Fin (m + 1) ↦ b₀) x 0)

/-- The $\ell_\infty$-norm regression objective `lInfRegressionLoss A b` is convex on
$\mathbb{R}^d$. -/
theorem convexOn_lInfRegressionLoss {d m : ℕ}
    (A : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (b : Fin (m + 1) → ℝ) :
    ConvexOn ℝ Set.univ (lInfRegressionLoss A b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]; rw [lInfRegressionLoss_le_iff]; intro i
  have hlin : ⟪A i, u • x + v • y⟫_ℝ - b i =
      u * (⟪A i, x⟫_ℝ - b i) + v * (⟪A i, y⟫_ℝ - b i) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination b i * huv
  calc |⟪A i, u • x + v • y⟫_ℝ - b i|
      = |u * (⟪A i, x⟫_ℝ - b i) + v * (⟪A i, y⟫_ℝ - b i)| := by rw [hlin]
    _ ≤ |u * (⟪A i, x⟫_ℝ - b i)| + |v * (⟪A i, y⟫_ℝ - b i)| := abs_add_le _ _
    _ = u * |⟪A i, x⟫_ℝ - b i| + v * |⟪A i, y⟫_ℝ - b i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ u * lInfRegressionLoss A b x + v * lInfRegressionLoss A b y :=
        add_le_add (mul_le_mul_of_nonneg_left (le_lInfRegressionLoss A b x i) hu)
          (mul_le_mul_of_nonneg_left (le_lInfRegressionLoss A b y i) hv)

/-- Subgradient of the single-direction $\ell_\infty$ regression loss
$x \mapsto |\langle a, x \rangle - b_0|$:
$(\text{if } b_0 \le \langle a, x \rangle \text{ then } 1 \text{ else } -1) \cdot a$ belongs to
$\partial (|\langle a, \cdot \rangle - b_0|)(x)$. -/
theorem subgrad_mem_hilbertSubdiff_abs_inner_sub {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((if b₀ ≤ ⟪a, x⟫_ℝ then (1 : ℝ) else -1) • a) ∈
      Optimization.hilbertSubdiff (fun z ↦ |⟪a, z⟫_ℝ - b₀|) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro y
  rw [real_inner_smul_left, inner_sub_right]
  split_ifs with h
  · linarith [abs_of_nonneg (sub_nonneg.mpr h), le_abs_self (⟪a, y⟫_ℝ - b₀)]
  · push Not at h; linarith [abs_of_neg (sub_neg.mpr h), neg_le_abs (⟪a, y⟫_ℝ - b₀)]

/-- Explicit subgradient for a constant-row $\ell_\infty$-norm regression objective
`lInfRegressionLoss (fun _ ↦ a) (fun _ ↦ b₀)` at any `x ∈ ℝ^d`. -/
theorem subgrad_mem_hilbertSubdiff_lInfRegressionLoss_const_row {d m : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((if b₀ ≤ ⟪a, x⟫_ℝ then (1 : ℝ) else -1) • a) ∈
      Optimization.hilbertSubdiff
        (lInfRegressionLoss (fun _ : Fin (m + 1) ↦ a) (fun _ : Fin (m + 1) ↦ b₀)) x := by
  have hfun : lInfRegressionLoss (fun _ : Fin (m + 1) ↦ a) (fun _ : Fin (m + 1) ↦ b₀) =
      fun z ↦ |⟪a, z⟫_ℝ - b₀| := funext (lInfRegressionLoss_const_row a b₀)
  rw [hfun]; exact subgrad_mem_hilbertSubdiff_abs_inner_sub a b₀ x

/-- **Non-smoothness witness at the kink $x = 0$**: for $A_i = e_0$, $b_i = 0$, both $+e_0$ and
$-e_0$ belong to `sampleSubdiff (fun z _ ↦ lInfRegressionLoss A b z) () 0`, and $e_0 \ne -e_0$. -/
theorem lInfRegressionLoss_two_distinct_subgrads_at_zero (d m : ℕ) :
    let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ e₀
    let b : Fin (m + 1) → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
    e₀ ∈ sampleSubdiff f () 0 ∧ (-e₀) ∈ sampleSubdiff f () 0 ∧ e₀ ≠ -e₀ := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ e₀
  set b : Fin (m + 1) → ℝ := fun _ ↦ 0
  set f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have hmem_pos : e₀ ∈ Optimization.hilbertSubdiff (fun z ↦ f z ()) 0 := by
    have h := subgrad_mem_hilbertSubdiff_lInfRegressionLoss_const_row (m := m) e₀ 0 0
    simpa [A, b, f] using h
  have hmem_neg : -e₀ ∈ Optimization.hilbertSubdiff (fun z ↦ f z ()) 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    simp only [f, A, b, lInfRegressionLoss_const_row, inner_zero_right, sub_zero, abs_zero,
      zero_add, inner_neg_left]
    linarith [neg_le_abs ⟪e₀, y⟫_ℝ]
  refine ⟨hilbertSubdiff_subset_sampleSubdiff f () 0 hmem_pos,
    hilbertSubdiff_subset_sampleSubdiff f () 0 hmem_neg, fun h ↦ ?_⟩
  apply he₀_ne
  have h2 : (2 : ℝ) • e₀ = 0 := by
    rw [two_smul]; calc e₀ + e₀ = e₀ - (-e₀) := by abel
      _ = 0 := sub_eq_zero.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma norm_subgrad_abs_inner_sub {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(if b₀ ≤ ⟪a, x⟫_ℝ then (1 : ℝ) else -1) • a‖ = ‖a‖ := by
  rw [norm_smul]; split_ifs <;> simp

/-- **Intended-domain non-vacuity witness for sample convexity, SGD trajectories, and second-moment
subgradient bounds via non-smooth convex $\ell_\infty$-norm regression**. -/
theorem exists_lInfRegression_sgdTrajectory_witness (d m T : ℕ) (γ : ℝ) (η : ℕ → ℝ) :
    let P : Measure Unit := Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1))) (s : ℕ → Unit → Unit),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
      x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧ IsSGDTrajectory P ν f T γ η x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 1) ∧
      ∀ t ∈ Finset.Icc 1 T, (∫ ω, ‖g t ω‖ ^ 2 ∂P) = 1 := by
  dsimp only
  set P : Measure Unit := Measure.dirac (); set ν : Measure Unit := Measure.dirac ()
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  set A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ e₀
  set b : Fin (m + 1) → ℝ := fun _ ↦ 0
  set f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun z _ ↦ lInfRegressionLoss A b z
  let subg : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ (if (0 : ℝ) ≤ ⟪e₀, z⟫_ℝ then (1 : ℝ) else -1) • e₀
  let traj : ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun t ↦
    Nat.recOn t e₀ fun k xk ↦ if k = 0 then e₀ else xk - (γ * η k) • subg xk
  have htraj_step : ∀ t ≥ 1, traj (t + 1) = traj t - (γ * η t) • subg (traj t) := fun t ht ↦ by
    have ht0 : t ≠ 0 := by omega
    change (if t = 0 then e₀ else traj t - (γ * η t) • subg (traj t)) =
      traj t - (γ * η t) • subg (traj t)
    simp [ht0]
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun t _ ↦ traj t
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun t _ ↦ subg (traj t)
  let s : ℕ → Unit → Unit := fun _ _ ↦ ()
  have hsubg_mem : ∀ z, subg z ∈ sampleSubdiff f () z := fun z ↦
    hilbertSubdiff_subset_sampleSubdiff f () z
      (subgrad_mem_hilbertSubdiff_lInfRegressionLoss_const_row e₀ 0 z)
  have hsubg_norm : ∀ z, ‖subg z‖ = 1 := fun z ↦ by
    dsimp [subg]; rw [norm_subgrad_abs_inner_sub, he₀_norm]
  have hsgd : IsSGDTrajectory P ν f T γ η e₀ x g s :=
    isSGDTrajectory_iff.mpr
      { init := fun _ ↦ rfl
        step := fun t ht _ ↦ htraj_step t (Finset.mem_Icc.mp ht).1
        subgrad := fun t _ _ ↦ hsubg_mem (traj t)
        measurable_x := fun _ _ ↦ measurable_const
        measurable_s := fun _ _ ↦ measurable_const
        law_s := fun _ _ ↦ by dsimp [s, P, ν]; rw [Measure.map_const, measure_univ, one_smul]
        indep_x_s := fun _ _ _ _ ↦
          ProbabilityTheory.indepFun_const_right (X := fun _ : Unit ↦ traj _) ()
        integrable_norm_g_sq := fun _ _ ↦ by dsimp [g]; exact integrable_const _
        integrable_sample_x := fun k _ ↦ by
          have hmap : (Measure.map (x k) P).prod ν = Measure.dirac (traj k, ()) := by
            dsimp [x, P, ν]
            rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod_dirac]
          rw [hmap]; exact integrable_dirac (by simp)
        integrable_sample_const := fun z ↦ by
          have hmap : (Measure.map (fun _ : Unit ↦ z) P).prod ν = Measure.dirac (z, ()) := by
            dsimp [P, ν]; rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod_dirac]
          rw [hmap]; exact integrable_dirac (by simp) }
  have hg_int : ∀ t ∈ Finset.Icc 1 T, (∫ ω, ‖g t ω‖ ^ 2 ∂P) = 1 := fun t _ ↦ by
    simp [g, P, hsubg_norm (traj t)]
  have hG : HasGradNormSqBound P T g (fun _ ↦ 1) := hasGradNormSqBound_iff.mpr fun t ht ↦
    ⟨zero_lt_one, by rw [hg_int t ht, one_pow]⟩
  refine ⟨A, b, e₀, 0, x, g, s, he₀_ne, by simpa [sub_zero] using he₀_norm, ?_, ?_,
    isSampleConvex_iff.mpr fun _ ↦ convexOn_lInfRegressionLoss A b, hsgd, hG, hg_int⟩
  · rw [expectedObjective_const]; exact lInfRegressionLoss_eq_zero_of_oracle A b 0 (by simp [b])
  · rw [expectedObjective_const]; dsimp [A, b]
    rw [lInfRegressionLoss_const_row, sub_zero, he₀_inner, abs_one]

private noncomputable def lInfStochBasis (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def lInfStochLoss (d m : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (b₀ : Bool) : ℝ :=
  lInfRegressionLoss (fun _ : Fin (m + 1) ↦ lInfStochBasis d) (fun _ ↦ 0) z +
    (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪lInfStochBasis d, z⟫_ℝ

private noncomputable def lInfStochSubg (d : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) (b₀ : Bool) : EuclideanSpace ℝ (Fin (d + 1)) :=
  ((if (0 : ℝ) ≤ ⟪lInfStochBasis d, z⟫_ℝ then (1 : ℝ) else -1) +
    (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) • lInfStochBasis d

private def lInfStochSample (T t : ℕ) (ω : Fin T → Bool) : Bool :=
  if h : 1 ≤ t ∧ t ≤ T then ω ⟨t - 1, by omega⟩ else true

private noncomputable def lInfStochIter (d T : ℕ) (γ : ℝ) (η : ℕ → ℝ) :
    ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1))
  | 0, _ => lInfStochBasis d
  | k + 1, ω =>
      if k = 0 then lInfStochBasis d
      else lInfStochIter d T γ η k ω -
        (γ * η k) • lInfStochSubg d (lInfStochIter d T γ η k ω) (lInfStochSample T k ω)

private lemma lInfStochIter_depends_on_prefix (d T : ℕ) (γ : ℝ) (η : ℕ → ℝ) :
    ∀ k ω₁ ω₂, (∀ j : Fin T, j.1 + 1 < k → ω₁ j = ω₂ j) →
      lInfStochIter d T γ η k ω₁ = lInfStochIter d T γ η k ω₂
  | 0, _, _, _ => rfl
  | k + 1, ω₁, ω₂, hpref => by
      rcases eq_or_ne k 0 with rfl | hk0
      · rfl
      · have hxk := lInfStochIter_depends_on_prefix d T γ η k ω₁ ω₂ fun j hj ↦
          hpref j (by omega)
        simp only [lInfStochIter, hk0, ↓reduceIte, hxk]
        by_cases hkT : k ≤ T
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hs_eq : lInfStochSample T k ω₁ = lInfStochSample T k ω₂ := by
            simp only [lInfStochSample, hk1, hkT, and_self, ↓reduceDIte]
            exact hpref ⟨k - 1, by omega⟩ (by simp; omega)
          rw [hs_eq]
        · have hs1 : lInfStochSample T k ω₁ = true := by simp [lInfStochSample, hkT]
          have hs2 : lInfStochSample T k ω₂ = true := by simp [lInfStochSample, hkT]
          rw [hs1, hs2]

private lemma lInfStoch_indep_iter_sample (d T : ℕ) (γ : ℝ) (η : ℕ → ℝ) (ν : Measure Bool)
    [IsProbabilityMeasure ν] {k t : ℕ} (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc k T) :
    ProbabilityTheory.IndepFun (lInfStochIter d T γ η k) (lInfStochSample T t)
      (Measure.pi fun _ : Fin T ↦ ν) := by
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hkt, htT⟩ := Finset.mem_Icc.mp ht
  let Sk : Finset (Fin T) := Finset.univ.filter fun j : Fin T ↦ j.1 + 1 < k
  let it : Fin T := ⟨t - 1, by omega⟩
  let Tt : Finset (Fin T) := {it}
  have hdisj : Disjoint Sk Tt := by
    rw [Finset.disjoint_left]; intro j hj hjk
    have hj_eq : j = it := Finset.mem_singleton.mp hjk
    have hj_lt := (Finset.mem_filter.mp hj).2
    rw [hj_eq] at hj_lt; simp only [it] at hj_lt; omega
  have hi_indep :
      ProbabilityTheory.iIndepFun (fun (i : Fin T) (ω : Fin T → Bool) ↦ ω i)
        (Measure.pi fun _ : Fin T ↦ ν) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin T ↦ ν) fun _ ↦ measurable_id.aemeasurable
  have hind_sets := hi_indep.indepFun_finset Sk Tt hdisj fun _ ↦ measurable_pi_apply _
  let φx : (Sk → Bool) → EuclideanSpace ℝ (Fin (d + 1)) := fun p ↦
    lInfStochIter d T γ η k fun j ↦ if hj : j ∈ Sk then p ⟨j, hj⟩ else true
  let φs : (Tt → Bool) → Bool := fun q ↦ q ⟨it, Finset.mem_singleton_self it⟩
  have hx_comp : lInfStochIter d T γ η k = φx ∘ fun ω (j : Sk) ↦ ω j.1 := by
    funext ω
    change lInfStochIter d T γ η k ω =
      lInfStochIter d T γ η k (fun j ↦ if hj : j ∈ Sk then ω j else true)
    exact lInfStochIter_depends_on_prefix d T γ η k ω _ fun j hj ↦ by
      have hmem : j ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      simp only [hmem, ↓reduceDIte]
  have hs_comp : lInfStochSample T t = φs ∘ fun ω (j : Tt) ↦ ω j.1 := by
    funext ω
    change lInfStochSample T t ω = ω it
    have ht1 : 1 ≤ t := hk1.trans hkt
    simp [lInfStochSample, ht1, htT, it]
  rw [hx_comp, hs_comp]
  exact hind_sets.comp (measurable_of_finite _) (measurable_of_finite _)

/-- **Genuine non-deterministic stochastic i.i.d. witness on `Measure.pi` over `Fin T → Bool`**:
for any dimension `d + 1 ≥ 1`, rows `m + 1 ≥ 1`, horizon `T ≥ 1`, `γ > 0`, and positive schedule
`η`, equip `Ω = Fin T → Bool` with the uniform product probability measure `P = Measure.pi ν`,
where `ν` puts mass `1/2` on `true` and `false`. Using the stochastic non-smooth $\ell_\infty$
regression loss `f z b₀ = lInfRegressionLoss A b z + (if b₀ then 1/2 else -1/2) * ⟪e₀, z⟫_ℝ`,
the trajectories evolve genuinely randomly with `G = 3/2` whenever `T ≥ 2`. -/
theorem exists_lInfRegression_stochastic_sgdTrajectory_witness
    (d m : ℕ) {T : ℕ} (hT : 1 ≤ T) (γ : ℝ) (η : ℕ → ℝ) :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
    ∃ (A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1))) (b : Fin (m + 1) → ℝ)
      (x₁ xStar : EuclideanSpace ℝ (Fin (d + 1)))
      (x g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)))
      (s : ℕ → (Fin T → Bool) → Bool),
      let f : EuclideanSpace ℝ (Fin (d + 1)) → Bool → ℝ := fun z b₀ ↦
        lInfRegressionLoss A b z + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪A 0, z⟫_ℝ
      x₁ ≠ xStar ∧ ‖x₁ - xStar‖ = 1 ∧
      expectedObjective ν f xStar = 0 ∧ expectedObjective ν f x₁ = 1 ∧
      IsSampleConvex f ∧
      @IsSGDTrajectory (d + 1) (Fin T → Bool) Bool _ _ P ν f T γ η x₁ x g s ∧
      HasGradNormSqBound P T g (fun _ ↦ 3 / 2) ∧
      (∀ t ∈ Finset.Icc 1 T, P {ω | s t ω = true} = 1 / 2) ∧
      (2 ≤ T → γ * η 1 ≠ 0 → ∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂) := by
  dsimp only
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    change ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := lInfStochBasis d
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let A : Fin (m + 1) → EuclideanSpace ℝ (Fin (d + 1)) := fun _ ↦ e₀
  let b : Fin (m + 1) → ℝ := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin (d + 1)) → Bool → ℝ := lInfStochLoss d m
  let subg : EuclideanSpace ℝ (Fin (d + 1)) → Bool → EuclideanSpace ℝ (Fin (d + 1)) :=
    lInfStochSubg d
  let s : ℕ → (Fin T → Bool) → Bool := lInfStochSample T
  let x : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)) := lInfStochIter d T γ η
  let g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)) := fun t ω ↦ subg (x t ω) (s t ω)
  have hx_init : ∀ ω, x 1 ω = e₀ := fun _ ↦ rfl
  have hx_step : ∀ t ∈ Finset.Icc 1 T, ∀ ω, x (t + 1) ω = x t ω - (γ * η t) • g t ω := by
    intro t ht ω; have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
    simp only [x, lInfStochIter, ht0, ↓reduceIte, g, subg, s]
  have hconv : IsSampleConvex f := isSampleConvex_iff.mpr fun s₀ ↦ by
    have hc1 := convexOn_lInfRegressionLoss A b
    let c : ℝ := if s₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hc2 : ConvexOn ℝ Set.univ (fun z ↦ c * ⟪e₀, z⟫_ℝ) := by
      refine ⟨convex_univ, fun z _ w _ a b' _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]; ring_nf; rfl
    exact hc1.add hc2
  have hsubg_mem : ∀ z s₀, subg z s₀ ∈ sampleSubdiff f s₀ z := fun z s₀ ↦ by
    refine hilbertSubdiff_subset_sampleSubdiff f s₀ z ?_
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    have h1 := Optimization.mem_hilbertSubdiff_iff.mp
      (subgrad_mem_hilbertSubdiff_lInfRegressionLoss_const_row (m := m) e₀ 0 z) y
    dsimp [f, lInfStochLoss, A, b, subg, lInfStochSubg, e₀] at h1 ⊢
    rw [real_inner_smul_left, inner_sub_right] at h1
    rw [add_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right]
    linarith
  have hsubg_norm : ∀ z s₀, ‖subg z s₀‖ ≤ 3 / 2 := fun z s₀ ↦ by
    dsimp [subg, lInfStochSubg]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hs_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (s t) := fun t ht ↦ by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hfun : s t = Function.eval ⟨t - 1, by omega⟩ := by
      ext ω; simp [s, lInfStochSample, ht1, htT]
    rw [hfun]; exact measurable_pi_apply _
  have hx_meas : ∀ k, Measurable (x k) := fun k ↦ measurable_of_finite _
  have hs_law : ∀ t ∈ Finset.Icc 1 T, Measure.map (s t) P = ν := fun t ht ↦ by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hfun : s t = Function.eval ⟨t - 1, by omega⟩ := by
      ext ω; simp [s, lInfStochSample, ht1, htT]
    rw [hfun]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦ ν) ⟨t - 1, by omega⟩).map_eq
  have hint_prod : ∀ X : (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 1)), Measurable X →
      Integrable (fun p : EuclideanSpace ℝ (Fin (d + 1)) × Bool ↦ f p.1 p.2)
        ((Measure.map X P).prod ν) := fun X hX ↦ by
    have hmap : (Measure.map X P).prod ν = Measure.map (Prod.map X id) (P.prod ν) := by
      conv_lhs => rw [← Measure.map_id (μ := ν)]
      exact Measure.map_prod_map P ν hX measurable_id
    rw [hmap]
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) × Bool ↦ f p.1 p.2) := by
      dsimp [f, lInfStochLoss]
      refine Continuous.add ?_ (Continuous.mul ?_ (continuous_const.inner continuous_fst))
      · simp_rw [lInfRegressionLoss_const_row]
        exact ((continuous_const.inner continuous_fst).sub continuous_const).abs
      · exact Continuous.comp
          (continuous_of_discreteTopology (α := Bool)
            (f := fun b₀ : Bool ↦ if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)))
          continuous_snd
    rw [integrable_map_measure hcont.measurable.aestronglyMeasurable
      (hX.prodMap measurable_id).aemeasurable]
    exact Integrable.of_finite
  have hsgd : @IsSGDTrajectory (d + 1) (Fin T → Bool) Bool _ _ P ν f T γ η e₀ x g s :=
    isSGDTrajectory_iff.mpr
      { init := hx_init
        step := fun t ht ω ↦ by
          have h := hx_step t ht ω; simpa [mul_smul] using h
        subgrad := fun t _ ω ↦ hsubg_mem (x t ω) (s t ω)
        measurable_x := fun k _ ↦ hx_meas k
        measurable_s := hs_meas
        law_s := hs_law
        indep_x_s := fun k hk t ht ↦ lInfStoch_indep_iter_sample d T γ η ν hk ht
        integrable_norm_g_sq := fun _ _ ↦ Integrable.of_finite
        integrable_sample_x := fun k _ ↦ hint_prod (x k) (hx_meas k)
        integrable_sample_const := fun z ↦ hint_prod (fun _ ↦ z) measurable_const }
  have hG : HasGradNormSqBound P T g (fun _ ↦ 3 / 2) :=
    hasGradNormSqBound_of_pointwise P (fun _ _ ↦ Integrable.of_finite)
      (fun _ _ ↦ by norm_num) fun t _ ω ↦ hsubg_norm (x t ω) (s t ω)
  have hstar0 : expectedObjective ν f 0 = 0 := by
    simp only [expectedObjective_def, f, lInfStochLoss, lInfRegressionLoss_const_row,
      inner_zero_right, sub_zero, abs_zero, mul_zero, add_zero, integral_zero]
  have hx1_1 : expectedObjective ν f e₀ = 1 := by
    have hpt : ∀ b₀ : Bool, f e₀ b₀ = 1 + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
      intro b₀; dsimp [f, lInfStochLoss]
      rw [lInfRegressionLoss_const_row, sub_zero, he₀_inner, abs_one, mul_one]
    simp_rw [expectedObjective_def, hpt]
    rw [integral_add (integrable_const _) (Integrable.of_finite)]
    have hconst : (∫ _ : Bool, (1 : ℝ) ∂ν) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ]; simp
    have hzero : (∫ b₀ : Bool, (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∂ν) = 0 := by
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      dsimp [ν]
      rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp
    rw [hconst, hzero, add_zero]
  have hprob : ∀ t ∈ Finset.Icc 1 T, P {ω | s t ω = true} = 1 / 2 := fun t ht ↦ by
    have hs_pre : {ω : Fin T → Bool | s t ω = true} = s t ⁻¹' {true} := rfl
    rw [hs_pre, ← Measure.map_apply (hs_meas t ht) (measurableSet_singleton true), hs_law t ht]
    simp [ν]
  have hstoch : 2 ≤ T → γ * η 1 ≠ 0 → ∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂ := fun hT2 hstep1 ↦ by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun heq ↦ ?_⟩
    have ht1 : (1 : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 := hx_step 1 ht1 (fun _ ↦ true)
    have h2 := hx_step 1 ht1 (fun _ ↦ false)
    rw [hx_init] at h1 h2
    have hg1 : g 1 (fun _ ↦ true) = (3 / 2 : ℝ) • e₀ := by
      dsimp [g, subg, lInfStochSubg, s, lInfStochSample, e₀]; rw [hx_init, he₀_inner]
      simp [hT]; norm_num
    have hg2 : g 1 (fun _ ↦ false) = (1 / 2 : ℝ) • e₀ := by
      dsimp [g, subg, lInfStochSubg, s, lInfStochSample, e₀]; rw [hx_init, he₀_inner]
      simp [hT]; norm_num
    rw [hg1] at h1
    rw [hg2] at h2
    have hsub : e₀ - (γ * η 1) • ((3 / 2 : ℝ) • e₀) = e₀ - (γ * η 1) • ((1 / 2 : ℝ) • e₀) :=
      h1.symm.trans (heq.trans h2)
    have hsmul : (γ * η 1) • e₀ = 0 := by
      have hh : (γ * η 1) • ((3 / 2 : ℝ) • e₀) = (γ * η 1) • ((1 / 2 : ℝ) • e₀) :=
        sub_right_inj.mp hsub
      have hh2 : (γ * η 1) • ((3 / 2 : ℝ) • e₀) - (γ * η 1) • ((1 / 2 : ℝ) • e₀) = 0 :=
        sub_eq_zero.mpr hh
      have hvec : (γ * η 1) • ((3 / 2 : ℝ) • e₀) - (γ * η 1) • ((1 / 2 : ℝ) • e₀) =
          (γ * η 1) • e₀ := by
        rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring
      rwa [hvec] at hh2
    exact he₀_ne ((smul_eq_zero.mp hsmul).resolve_left hstep1)
  exact ⟨hP_prob, hν_prob, A, b, e₀, 0, x, g, s, he₀_ne,
    by simpa [sub_zero] using he₀_norm, hstar0, hx1_1, hconv, hsgd, hG, hprob, hstoch⟩

end LInfRegressionAndWitnesses

end Papers.arxiv_2501_18965
