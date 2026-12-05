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

public import Papers.arxiv_2501_18965.MirrorDefs
public import Papers.arxiv_2501_18965.Schedules
public import Papers.arxiv_2501_18965.StochasticSetup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stochastic Mirror Descent Basic Inequality, Last-Iterate Bound, and Non-Euclidean Witness

This module formalizes the stochastic mirror descent basic inequality (Appendix F, Lemma F.1), the
general last-iterate bound (Appendix F, Theorem F.2), its Euclidean specialization recovering the
standard $\ell_2$ analysis, a counterexample refuting the printed equality `=` in Theorem F.2, and
a genuine non-Euclidean anisotropic stochastic `Measure.pi` witness from Appendix F of Fabian
Schaipp, Alexander Hägele, Adrien Taylor, Umut Simsekli, and Francis Bach, *The Surprising Agreement
Between Convex Optimization Theory and Learning-Rate Scheduling for Large Model Training*
(`arXiv:2501.18965v2`), under standard Lean axioms.

## Main declarations

- **Integrability helpers along mirror trajectories**:
  `Papers.arxiv_2501_18965.IsMirrorDescentTrajectory.integrable_expectedObjective_x`,
  `IsMirrorDescentTrajectory.integrable_expectedObjective_of_isMeasurableWrtMirrorIterate`.
- **Mirror descent basic inequality (Appendix F, Lemma F.1)**:
  `Papers.arxiv_2501_18965.mirror_step_inner_decomposition`,
  `Papers.arxiv_2501_18965.mirror_basic_ineq_with_terminal`,
  `Papers.arxiv_2501_18965.mirror_basic_ineq`,
  `Papers.arxiv_2501_18965.mirror_basic_ineq_const`,
  `Papers.arxiv_2501_18965.mirror_basic_ineq_self`.
- **General last-iterate bound (Appendix F, Theorem F.2), Euclidean recovery, and counterexample**:
  `Papers.arxiv_2501_18965.mirror_general_last_iterate_bound`,
  `Papers.arxiv_2501_18965.mirror_general_last_iterate_bound_euclidean`,
  `Papers.arxiv_2501_18965.mirror_general_last_iterate_eq_counterexample`.
- **Genuine non-Euclidean anisotropic stochastic `Measure.pi` witness**:
  `Papers.arxiv_2501_18965.exists_anisotropic_stochastic_mirrorDescent_witness`.

## Source correspondence

- Basic inequality for stochastic mirror descent (Appendix F, Lemma F.1, `appendix.tex:544-550`,
  proof at `appendix.tex:552-578`):
  `mirror_step_inner_decomposition`, `mirror_basic_ineq_with_terminal`, `mirror_basic_ineq`,
  `mirror_basic_ineq_const`, `mirror_basic_ineq_self`.
- General last-iterate bound for stochastic mirror descent (Appendix F, Theorem F.2,
  `appendix.tex:542, 580-590`): `mirror_general_last_iterate_bound`,
  `mirror_general_last_iterate_bound_euclidean`, `mirror_general_last_iterate_eq_counterexample`.

## Formalization notes

- In `arXiv:2501.18965v2`, Appendix F, Theorem F.2 (`\label{thm:mirror-general}`,
  `appendix.tex:582-590`), line 587 prints an equality sign `=` rather than `\leq`, whereas the
  surrounding prose at `appendix.tex:542` ("prove a *last-iterate* bound") and `appendix.tex:580`
  ("we obtain the following bound") states that the relation is an upper bound proved via Lemma
  F.1. We prove the sharp upper bound `≤` in
  `mirror_general_last_iterate_bound` and refute literal equality in
  `mirror_general_last_iterate_eq_counterexample`; see `Papers/arxiv_2501_18965/README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set BigOperators PaperLib
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2501_18965

/-! ### 1. Basic Inequality for Stochastic Mirror Descent (Appendix F, Lemma F.1) -/

section MirrorBasicInequality

/-- Along any `IsMirrorDescentTrajectory`, $\omega \mapsto f(x_k(\omega))$ is
$\mathbb{P}$-integrable for $k \in \{1, \ldots, T\}$. -/
theorem IsMirrorDescentTrajectory.integrable_expectedObjective_x {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω) (ν : Measure S)
    [IsProbabilityMeasure ν] {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → S → ℝ}
    {T : ℕ} {η : ℕ → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s) {k : ℕ} (hk : k ∈ Finset.Icc 1 T) :
    Integrable (fun ω ↦ expectedObjective ν f (x k ω)) ℙ :=
  integrable_expectedObjective_of_prod ℙ ν
    (htraj.measurable_x k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩)) (htraj.integrable_sample_x k hk)

/-- Along any `IsMirrorDescentTrajectory` and `u` measurable with respect to `x k`,
$\omega \mapsto f(u(\omega))$ is $\mathbb{P}$-integrable. -/
theorem IsMirrorDescentTrajectory.integrable_expectedObjective_of_isMeasurableWrtMirrorIterate
    {d : ℕ} {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s) (hk : k ∈ Finset.Icc 1 T)
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u) :
    Integrable (fun ω ↦ expectedObjective ν f (u ω)) ℙ :=
  integrable_expectedObjective_of_prod ℙ ν
    (hu.measurable (htraj.measurable_x k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      by have := (Finset.mem_Icc.mp hk).2; omega⟩)))
    (isMeasurableWrtMirrorIterate_iff.mp hu).2.2

private lemma finset_Icc_succ_right {k m : ℕ} (hkm : k ≤ m + 1) :
    Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_sub_telescope (a : ℕ → ℝ) {k T : ℕ} (hkT : k ≤ T) :
    ∑ t ∈ Finset.Icc k T, (a t - a (t + 1)) = a k - a (T + 1) := by
  induction T, hkT using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.sum_singleton]
  | succ m _ ih => rw [finset_Icc_succ_right (by omega), Finset.sum_insert (by simp), ih]; ring

/-- Algebraic $s_1 + s_2 + s_3$ inner-product decomposition in the proof of Lemma F.1
(`appendix.tex:560-562`):
$$\eta_t \langle g_t, x_t - u \rangle =
  \langle u - x_{t+1}, \nabla \psi(x_t) - \nabla \psi(x_{t+1}) - \eta_t g_t \rangle +
  \langle u - x_{t+1}, \nabla \psi(x_{t+1}) - \nabla \psi(x_t) \rangle +
  \langle x_t - x_{t+1}, \eta_t g_t \rangle.$$ -/
theorem mirror_step_inner_decomposition {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (η_t : ℝ)
    (u x_t x_next g_t : EuclideanSpace ℝ (Fin d)) :
    η_t * ⟪g_t, x_t - u⟫_ℝ =
      ⟪u - x_next, gradient ψ x_t - gradient ψ x_next - η_t • g_t⟫_ℝ +
      ⟪u - x_next, gradient ψ x_next - gradient ψ x_t⟫_ℝ +
      ⟪x_t - x_next, η_t • g_t⟫_ℝ := by
  have h1 : ⟪u - x_next, gradient ψ x_t - gradient ψ x_next - η_t • g_t⟫_ℝ +
      ⟪u - x_next, gradient ψ x_next - gradient ψ x_t⟫_ℝ = ⟪u - x_next, -(η_t • g_t)⟫_ℝ := by
    rw [← inner_add_right]; congr 2; abel
  have hsub : x_next - u + (x_t - x_next) = x_t - u := by abel
  rw [h1, inner_neg_right, ← inner_neg_left, neg_sub, ← inner_add_left,
    hsub, real_inner_smul_right, real_inner_comm]

private lemma mirror_step_pointwise_ineq {d : ℕ} {S : Type*}
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} (hconv : IsSampleConvex f)
    (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ) {η_t : ℝ} (hη : 0 ≤ η_t)
    {x_t x_next g_t u_ω : EuclideanSpace ℝ (Fin d)} {s_t : S}
    (hmin : IsMinOn (mirrorStepObjective ψ η_t g_t x_t) Set.univ x_next)
    (hsub : g_t ∈ sampleSubdiff f s_t x_t) :
    η_t * (f x_t s_t - f u_ω s_t) ≤
      mirrorBregmanDiv ψ u_ω x_t - mirrorBregmanDiv ψ u_ω x_next +
        (η_t ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N g_t) ^ 2 := by
  have hopt := mirror_first_order_optimality hψ.differentiable hmin
  have hs1_vec : gradient ψ x_t - gradient ψ x_next - η_t • g_t = 0 := by
    calc gradient ψ x_t - gradient ψ x_next - η_t • g_t
        = -(η_t • g_t + gradient ψ x_next - gradient ψ x_t) := by abel
      _ = 0 := by rw [hopt, neg_zero]
  have hs1 : ⟪u_ω - x_next, gradient ψ x_t - gradient ψ x_next - η_t • g_t⟫_ℝ = 0 := by
    rw [hs1_vec, inner_zero_right]
  have hs2 := inner_sub_gradient_eq_mirrorBregmanDiv ψ u_ω x_next x_t
  have hs3 : ⟪x_t - x_next, η_t • g_t⟫_ℝ ≤
      (μ / 2) * (N (x_next - x_t)) ^ 2 +
        (η_t ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N g_t) ^ 2 := by
    have hy := inner_smul_le_strong_convex_young hN hμ x_t x_next g_t η_t
    rwa [map_sub_rev N x_t x_next] at hy
  have hstrong : (μ / 2) * (N (x_next - x_t)) ^ 2 ≤ mirrorBregmanDiv ψ x_next x_t :=
    hψ.lower_bound x_next x_t
  have hsubgrad := mul_le_mul_of_nonneg_left (sub_le_inner_of_mem_sampleSubdiff hconv hsub u_ω) hη
  have hdecomp := mirror_step_inner_decomposition ψ η_t u_ω x_t x_next g_t
  linarith

private lemma mirror_single_step_expected_ineq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k t : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hconv : IsSampleConvex f) (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc k T) (hη_t : 0 ≤ η t)
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u) :
    η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (∫ ω, mirrorBregmanDiv ψ (u ω) (x t ω) ∂ℙ) -
        (∫ ω, mirrorBregmanDiv ψ (u ω) (x (t + 1) ω) ∂ℙ) +
        (1 / (2 * μ)) * ((η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ)) := by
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
  obtain ⟨_, hu_breg, hu_int⟩ := isMeasurableWrtMirrorIterate_iff.mp hu
  have hlaw : Measure.map (s t) ℙ = ν := htraj.law_s t ht1T
  have hint_sample_xt : Integrable (fun ω ↦ f (x t ω) (s t ω)) ℙ :=
    integrable_sample_eval_of_indepFun ℙ ν hxt_meas hst_meas hind_xt hlaw
      (htraj.integrable_sample_x t ht1T)
  have hint_sample_u : Integrable (fun ω ↦ f (u ω) (s t ω)) ℙ :=
    integrable_sample_eval_of_indepFun ℙ ν hu_meas hst_meas hind_u hlaw hu_int
  have hint_exp_xt : Integrable (fun ω ↦ expectedObjective ν f (x t ω)) ℙ :=
    htraj.integrable_expectedObjective_x ℙ ν ht1T
  have hint_exp_u : Integrable (fun ω ↦ expectedObjective ν f (u ω)) ℙ :=
    htraj.integrable_expectedObjective_of_isMeasurableWrtMirrorIterate ℙ ν hk hu
  have hexp_xt : (∫ ω, f (x t ω) (s t ω) ∂ℙ) = ∫ ω, expectedObjective ν f (x t ω) ∂ℙ :=
    indepFun_integral_expectedObjective ℙ ν hxt_meas hst_meas hind_xt hlaw
      (htraj.integrable_sample_x t ht1T)
  have hexp_u : (∫ ω, f (u ω) (s t ω) ∂ℙ) = ∫ ω, expectedObjective ν f (u ω) ∂ℙ :=
    indepFun_integral_expectedObjective ℙ ν hu_meas hst_meas hind_u hlaw hu_int
  have hlhs_eq : (∫ ω, η t * (f (x t ω) (s t ω) - f (u ω) (s t ω)) ∂ℙ) =
      η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) := by
    rw [integral_const_mul, integral_sub hint_sample_xt hint_sample_u, hexp_xt, hexp_u,
      ← integral_sub hint_exp_xt hint_exp_u]
  have hint_b1 : Integrable (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x t ω)) ℙ :=
    hu_breg t (Finset.mem_Icc.mpr ⟨hkt, by omega⟩)
  have hint_b2 : Integrable (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x (t + 1) ω)) ℙ :=
    hu_breg (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hint_b12 : Integrable
      (fun ω ↦ mirrorBregmanDiv ψ (u ω) (x t ω) - mirrorBregmanDiv ψ (u ω) (x (t + 1) ω)) ℙ :=
    hint_b1.sub hint_b2
  have hint_g2 : Integrable
      (fun ω ↦ ((η t) ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N (g t ω)) ^ 2) ℙ :=
    (htraj.integrable_dualNorm_g_sq t ht1T).const_mul ((η t) ^ 2 / (2 * μ))
  have hmono : (∫ ω, η t * (f (x t ω) (s t ω) - f (u ω) (s t ω)) ∂ℙ) ≤
      ∫ ω, (mirrorBregmanDiv ψ (u ω) (x t ω) - mirrorBregmanDiv ψ (u ω) (x (t + 1) ω) +
        ((η t) ^ 2 / (2 * μ)) * (NormedSpace.dualSeminorm N (g t ω)) ^ 2) ∂ℙ :=
    integral_mono ((hint_sample_xt.sub hint_sample_u).const_mul (η t)) (hint_b12.add hint_g2)
      fun ω ↦ mirror_step_pointwise_ineq hconv hN hμ hψ hη_t
        (htraj.step_min t ht1T ω) (htraj.subgrad t ht1T ω)
  rw [hlhs_eq] at hmono; refine hmono.trans_eq ?_
  rw [integral_add hint_b12 hint_g2, integral_sub hint_b1 hint_b2, integral_const_mul]; ring

/-- **Basic inequality for stochastic mirror descent (with terminal Bregman divergence term)**:
for any $1 \le k \le T$ and any reference vector $u$ measurable with respect to $x_k$,
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(u)] \le
  \mathbb{E}[B_\psi(u, x_k)] - \mathbb{E}[B_\psi(u, x_{T+1})] +
  \frac{1}{2\mu} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2.$$ -/
theorem mirror_basic_ineq_with_terminal {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hconv : IsSampleConvex f) (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hk : k ∈ Finset.Icc 1 T) (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t)
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (∫ ω, mirrorBregmanDiv ψ (u ω) (x k ω) ∂ℙ) -
        (∫ ω, mirrorBregmanDiv ψ (u ω) (x (T + 1) ω) ∂ℙ) +
        (1 / (2 * μ)) * ∑ t ∈ Finset.Icc k T,
          (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ) := by
  have hsum := Finset.sum_le_sum fun t ht ↦
    mirror_single_step_expected_ineq ℙ ν hconv hN hμ hψ htraj hk ht (hη t ht) hu
  refine hsum.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Icc_sub_telescope (fun t ↦ ∫ ω, mirrorBregmanDiv ψ (u ω) (x t ω) ∂ℙ)
      (Finset.mem_Icc.mp hk).2]

/-- **Basic inequality for stochastic mirror descent** (Appendix F, Lemma F.1,
`appendix.tex:544-550`):
for any $1 \le k \le T$ and any reference vector $u$ measurable with respect to $x_k$,
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(u)] \le
  \mathbb{E}[B_\psi(u, x_k)] + \frac{1}{2\mu} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2.$$ -/
theorem mirror_basic_ineq {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S} {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hconv : IsSampleConvex f) (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hk : k ∈ Finset.Icc 1 T) (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t)
    (hu : IsMeasurableWrtMirrorIterate ℙ ν ψ f T x k u) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (u ω)) ∂ℙ) ≤
      (∫ ω, mirrorBregmanDiv ψ (u ω) (x k ω) ∂ℙ) +
        (1 / (2 * μ)) * ∑ t ∈ Finset.Icc k T,
          (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ) := by
  have hterm := mirror_basic_ineq_with_terminal ℙ ν hconv hN hμ hψ htraj hk hη hu
  have hnonneg : 0 ≤ ∫ ω, mirrorBregmanDiv ψ (u ω) (x (T + 1) ω) ∂ℙ :=
    integral_nonneg fun ω ↦
      mirrorBregmanDiv_nonneg_of_isStronglyConvexMirrorMap hμ.le hψ (u ω) (x (T + 1) ω)
  linarith

/-- Specialization of `mirror_basic_ineq` to $k = 1$ and deterministic reference point
$u(\omega) = x_\star$:
$$\sum_{t=1}^T \eta_t \mathbb{E}[f(x_t) - f(x_\star)] \le
  \mathbb{E}[B_\psi(x_\star, x_1)] +
  \frac{1}{2\mu} \sum_{t=1}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2.$$ -/
theorem mirror_basic_ineq_const {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) :
    ∑ t ∈ Finset.Icc 1 T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (∫ ω, mirrorBregmanDiv ψ xStar (x 1 ω) ∂ℙ) +
        (1 / (2 * μ)) * ∑ t ∈ Finset.Icc 1 T,
          (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ) := by
  have hk1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  exact mirror_basic_ineq ℙ ν hconv hN hμ hψ htraj hk1 hη
    (htraj.isMeasurableWrtMirrorIterate_const hk1 xStar)

/-- Specialization of `mirror_basic_ineq` to the self-reference iterate $u = x_k$ ($1 \le k \le T$),
where $B_\psi(x_k, x_k) = 0$:
$$\sum_{t=k}^T \eta_t \mathbb{E}[f(x_t) - f(x_k)] \le
  \frac{1}{2\mu} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2.$$ -/
theorem mirror_basic_ineq_self {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T k : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (hconv : IsSampleConvex f) (hN : NormedSpace.IsNorm N) (hμ : 0 < μ)
    (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hk : k ∈ Finset.Icc 1 T) (hη : ∀ t ∈ Finset.Icc k T, 0 ≤ η t) :
    ∑ t ∈ Finset.Icc k T,
        η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ) ≤
      (1 / (2 * μ)) * ∑ t ∈ Finset.Icc k T,
        (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ) := by
  simpa using mirror_basic_ineq ℙ ν hconv hN hμ hψ htraj hk hη
    (htraj.isMeasurableWrtMirrorIterate_self hk)

end MirrorBasicInequality

/-! ### 2. General Last-Iterate Bound (Theorem F.2), Euclidean Case, and Counterexample -/

section MirrorGeneralTheorem

private lemma sum_eta_pos {η : ℕ → ℝ} {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) : 0 < ∑ t ∈ Finset.Icc k T, η t := by
  refine Finset.sum_pos (fun t ht ↦ hη t ?_) (Finset.nonempty_Icc.mpr hkT)
  simp only [Finset.mem_Icc] at ht ⊢; exact ⟨hk.trans ht.1, ht.2⟩

/-- **General last-iterate suboptimality bound for stochastic mirror descent**
(Appendix F, Theorem F.2, `appendix.tex:582-590`):
for any stochastic mirror descent trajectory $(x_t)$ with $\eta_t > 0$ for $1 \le t \le T$ and any
reference point $x_\star \in \mathbb{R}^d$,
$$\mathbb{E}[f(x_T) - f(x_\star)] \le
  \frac{\mathbb{E}[B_\psi(x_\star, x_1)]}{\sum_{t=1}^T \eta_t} +
  \frac{\sum_{t=1}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2}{2\mu \sum_{t=1}^T \eta_t} +
  \frac{1}{2\mu} \sum_{k=1}^{T-1} \frac{\eta_k}{\sum_{t=k+1}^T \eta_t}
    \left(\frac{1}{\sum_{t=k}^T \eta_t} \sum_{t=k}^T \eta_t^2 \mathbb{E}\|g_t\|_*^2\right).$$ -/
theorem mirror_general_last_iterate_bound {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (hN : NormedSpace.IsNorm N) (hμ : 0 < μ) (hψ : IsStronglyConvexMirrorMap N μ ψ)
    (htraj : IsMirrorDescentTrajectory ℙ ν N ψ f T η x g s)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      (∫ ω, mirrorBregmanDiv ψ xStar (x 1 ω) ∂ℙ) / (∑ t ∈ Finset.Icc 1 T, η t) +
        (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ)) /
          (2 * μ * ∑ t ∈ Finset.Icc 1 T, η t) +
        (1 / (2 * μ)) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η t) *
              ∑ t ∈ Finset.Icc k T,
                (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ)) := by
  let q : ℕ → ℝ := fun t ↦ ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f xStar) ∂ℙ
  have hqt := qt_equality q η hT hη
  have hS1_pos : 0 < ∑ t ∈ Finset.Icc 1 T, η t := sum_eta_pos le_rfl hT hη
  have hη_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hconst := mirror_basic_ineq_const ℙ ν xStar hconv hN hμ hψ htraj hT hη_nonneg
  have hterm1 : (1 / ∑ t ∈ Finset.Icc 1 T, η t) * (∑ t ∈ Finset.Icc 1 T, η t * q t) ≤
      (∫ ω, mirrorBregmanDiv ψ xStar (x 1 ω) ∂ℙ) / (∑ t ∈ Finset.Icc 1 T, η t) +
        (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ)) /
          (2 * μ * ∑ t ∈ Finset.Icc 1 T, η t) := by
    have hmul := mul_le_mul_of_nonneg_left hconst
      (by positivity : 0 ≤ 1 / ∑ t ∈ Finset.Icc 1 T, η t)
    refine hmul.trans_eq ?_
    have hS1_ne : (∑ t ∈ Finset.Icc 1 T, η t) ≠ 0 := hS1_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp [hS1_ne, hμ_ne]
  have hk1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hint_star : Integrable (fun _ : Ω ↦ expectedObjective ν f xStar) ℙ :=
    htraj.integrable_expectedObjective_of_isMeasurableWrtMirrorIterate ℙ ν hk1_mem
      (htraj.isMeasurableWrtMirrorIterate_const hk1_mem xStar)
  have hq_diff : ∀ k ∈ Finset.Icc 1 T, ∀ t ∈ Finset.Icc k T,
      q t - q k = ∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ := by
    intro k hk t ht
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk; obtain ⟨hkt, htT⟩ := Finset.mem_Icc.mp ht
    have ht1T : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1.trans hkt, htT⟩
    have hint_t := htraj.integrable_expectedObjective_x ℙ ν ht1T
    have hint_k := htraj.integrable_expectedObjective_x ℙ ν hk
    dsimp only [q]
    refine (integral_sub (hint_t.sub hint_star) (hint_k.sub hint_star)).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hterm2 :
      ∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
        ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, η t * (q t - q k)) ≤
      (1 / (2 * μ)) * ∑ k ∈ Finset.Icc 1 (T - 1),
        (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) *
            ∑ t ∈ Finset.Icc k T,
              (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂ℙ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk
    have hkT : k ≤ T := by omega
    have hk1_le : k + 1 ≤ T := by omega
    have hk_mem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hkT⟩
    have hSk_pos : 0 < ∑ t ∈ Finset.Icc k T, η t := sum_eta_pos hk1 hkT hη
    have hSk1_pos : 0 < ∑ t ∈ Finset.Icc (k + 1) T, η t := sum_eta_pos (by omega) hk1_le hη
    have hηk_pos : 0 < η k := hη k hk_mem
    have hsum_eq : ∑ t ∈ Finset.Icc k T, η t * (q t - q k) =
        ∑ t ∈ Finset.Icc k T,
          η t * (∫ ω, (expectedObjective ν f (x t ω) - expectedObjective ν f (x k ω)) ∂ℙ) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hq_diff k hk_mem t ht]
    have hself := mirror_basic_ineq_self ℙ ν hconv hN hμ hψ htraj hk_mem fun t ht ↦
      hη_nonneg t (Finset.mem_Icc.mpr ⟨hk1.trans (Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2⟩)
    rw [← hsum_eq] at hself
    have hcoef_nonneg :
        0 ≤ (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) * (1 / ∑ t ∈ Finset.Icc k T, η t) :=
      by positivity
    have hmul := mul_le_mul_of_nonneg_left hself hcoef_nonneg
    linarith
  change q T ≤ _; linarith

/-- **Euclidean specialization of Theorem F.2** (`appendix.tex:542`): applying
`mirror_general_last_iterate_bound` to $N(z) = \|z\|_2$ and $\psi(z) = \frac{1}{2}\|z\|_2^2$
($\mu = 1$) along any `IsUnitSGDTrajectory` recovers the exact Euclidean last-iterate bound of
Theorem E.2. -/
theorem mirror_general_last_iterate_bound_euclidean {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    (ℙ : Measure Ω) (ν : Measure S) [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ν]
    {f : EuclideanSpace ℝ (Fin d) → S → ℝ} {T : ℕ} {η : ℕ → ℝ} {x₁ : EuclideanSpace ℝ (Fin d)}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → S}
    (xStar : EuclideanSpace ℝ (Fin d)) (hconv : IsSampleConvex f)
    (htraj : IsUnitSGDTrajectory ℙ ν f T η x₁ x g s)
    (hT : 1 ≤ T) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f xStar) ∂ℙ) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * ∑ t ∈ Finset.Icc 1 T, η t) +
        (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) /
          (2 * ∑ t ∈ Finset.Icc 1 T, η t) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
          (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
            ((1 / ∑ t ∈ Finset.Icc k T, η t) *
              ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (∫ ω, ‖g t ω‖ ^ 2 ∂ℙ)) := by
  have hm := mirror_general_last_iterate_bound ℙ ν xStar hconv NormedSpace.isNorm_normSeminorm
    zero_lt_one isStronglyConvexMirrorMap_half_norm_sq htraj.toIsMirrorDescentTrajectory hT hη
  refine hm.trans_eq ?_
  have hbreg_eq : (∫ ω, mirrorBregmanDiv (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        xStar (x 1 ω) ∂ℙ) = (1 / 2 : ℝ) * ‖x₁ - xStar‖ ^ 2 := by
    simp [htraj.init, norm_sub_rev]
  simp only [hbreg_eq, NormedSpace.dualSeminorm_normSeminorm, mul_one]
  ring

/-- **Counterexample to the literal equality `=` printed in Theorem F.2
(`\label{thm:mirror-general}`, `appendix.tex:582-590`, line 587 of `arXiv:2501.18965v2`)**:
Although `appendix.tex:542, 580` state that Theorem F.2 is an upper bound `≤`, the displayed
equation at `appendix.tex:587` prints `=`. On $\mathbb{R}^{d+1}$ with Euclidean norm
$N(z) = \|z\|_2$, strong convexity modulus $\mu = 1 > 0$, mirror potential
$\psi(z) = \frac{1}{2}\|z\|_2^2$, zero convex objective $f(z, s) = 0$, horizon $T = 1$, step size
$\eta_1 = 1 > 0$, initial iterate $x_1 = e_0 \ne 0$, and reference point $x_\star = 0$, all
standing and local hypotheses of Theorem F.2 hold, yet the left-hand side of `appendix.tex:587` is
$0$ while the right-hand side is $\frac{1}{2} > 0$. See `Papers/arxiv_2501_18965/README.md`
(`## Formalization Notes`). -/
theorem mirror_general_last_iterate_eq_counterexample (d : ℕ) :
    let P : Measure Unit := Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
      normSeminorm ℝ (EuclideanSpace ℝ (Fin (d + 1)))
    let ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun _ _ ↦ 0
    let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let x : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun _ _ ↦ e₀
    let g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun _ _ ↦ 0
    let s : ℕ → Unit → Unit := fun _ _ ↦ ()
    IsSampleConvex f ∧ NormedSpace.IsNorm N ∧ (0 : ℝ) < 1 ∧ IsStronglyConvexMirrorMap N 1 ψ ∧
    IsMirrorDescentTrajectory P ν N ψ f 1 constSchedule x g s ∧
    (∀ t ∈ Finset.Icc 1 1, 0 < constSchedule t) ∧
    (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f 0) ∂P) = 0 ∧
    (∫ ω, mirrorBregmanDiv ψ 0 (x 1 ω) ∂P) / (∑ t ∈ Finset.Icc 1 1, constSchedule t) +
      (∑ t ∈ Finset.Icc 1 1,
        (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) /
        (2 * 1 * ∑ t ∈ Finset.Icc 1 1, constSchedule t) +
      (1 / (2 * (1 : ℝ))) * ∑ k ∈ Finset.Icc 1 (1 - 1),
        (constSchedule k / ∑ t ∈ Finset.Icc (k + 1) 1, constSchedule t) *
          ((1 / ∑ t ∈ Finset.Icc k 1, constSchedule t) *
            ∑ t ∈ Finset.Icc k 1,
              (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) =
        1 / 2 ∧
    (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f 0) ∂P) ≠
      (∫ ω, mirrorBregmanDiv ψ 0 (x 1 ω) ∂P) / (∑ t ∈ Finset.Icc 1 1, constSchedule t) +
        (∑ t ∈ Finset.Icc 1 1,
          (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) /
          (2 * 1 * ∑ t ∈ Finset.Icc 1 1, constSchedule t) +
        (1 / (2 * (1 : ℝ))) * ∑ k ∈ Finset.Icc 1 (1 - 1),
          (constSchedule k / ∑ t ∈ Finset.Icc (k + 1) 1, constSchedule t) *
            ((1 / ∑ t ∈ Finset.Icc k 1, constSchedule t) *
              ∑ t ∈ Finset.Icc k 1,
                (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) := by
  dsimp only
  set P : Measure Unit := Measure.dirac (); set ν : Measure Unit := Measure.dirac ()
  set N : Seminorm ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    normSeminorm ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  set ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  set f : EuclideanSpace ℝ (Fin (d + 1)) → Unit → ℝ := fun _ _ ↦ 0
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  set x : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun _ _ ↦ e₀
  set g : ℕ → Unit → EuclideanSpace ℝ (Fin (d + 1)) := fun _ _ ↦ 0
  set s : ℕ → Unit → Unit := fun _ _ ↦ ()
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hconv : IsSampleConvex f := isSampleConvex_iff.mpr fun _ ↦ convexOn_const 0 convex_univ
  have hsgd : IsUnitSGDTrajectory P ν f 1 constSchedule e₀ x g s :=
    { init := fun _ ↦ rfl
      step := fun _ _ _ ↦ by simp [x, g]
      subgrad := fun t _ ω ↦ by
        rw [mem_sampleSubdiff_iff]; intro ε hε
        refine Filter.Eventually.of_forall fun y ↦ ?_
        dsimp only [f, g]
        simp only [inner_zero_left, add_zero, zero_sub]
        have hnonneg : 0 ≤ ε * ‖y - x t ω‖ := mul_nonneg hε.le (norm_nonneg _)
        linarith
      measurable_x := fun _ _ ↦ measurable_const
      measurable_s := fun _ _ ↦ measurable_const
      law_s := fun _ _ ↦ by dsimp [s, P, ν]; rw [Measure.map_const, measure_univ, one_smul]
      indep_x_s := fun _ _ _ _ ↦
        ProbabilityTheory.indepFun_const_right (X := fun _ : Unit ↦ e₀) ()
      integrable_norm_g_sq := fun _ _ ↦ by dsimp [g]; exact integrable_const _
      integrable_sample_x := fun _ _ ↦ by dsimp [f]; exact integrable_const _
      integrable_sample_const := fun _ ↦ by dsimp [f]; exact integrable_const _ }
  have htraj : IsMirrorDescentTrajectory P ν N ψ f 1 constSchedule x g s :=
    hsgd.toIsMirrorDescentTrajectory
  have hlhs : (∫ ω, (expectedObjective ν f (x 1 ω) - expectedObjective ν f 0) ∂P) = 0 := by
    simp [f]
  have hrhs :
      (∫ ω, mirrorBregmanDiv ψ 0 (x 1 ω) ∂P) / (∑ t ∈ Finset.Icc 1 1, constSchedule t) +
        (∑ t ∈ Finset.Icc 1 1,
          (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) /
          (2 * 1 * ∑ t ∈ Finset.Icc 1 1, constSchedule t) +
        (1 / (2 * (1 : ℝ))) * ∑ k ∈ Finset.Icc 1 (1 - 1),
          (constSchedule k / ∑ t ∈ Finset.Icc (k + 1) 1, constSchedule t) *
            ((1 / ∑ t ∈ Finset.Icc k 1, constSchedule t) *
              ∑ t ∈ Finset.Icc k 1,
                (constSchedule t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) =
        1 / 2 := by
    simp [P, N, ψ, x, g, he₀_norm, NormedSpace.dualSeminorm_zero, constSchedule_apply]
  refine ⟨hconv, NormedSpace.isNorm_normSeminorm, zero_lt_one,
    isStronglyConvexMirrorMap_half_norm_sq,
    htraj, fun t _ ↦ constSchedule_pos t, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end MirrorGeneralTheorem

/-! ### 3. Genuine Non-Euclidean Anisotropic Stochastic Mirror Descent Witness -/

section NonEuclideanWitness

private noncomputable def anisoE0 (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def anisoE1 (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  EuclideanSpace.single 1 (1 : ℝ)

private noncomputable def anisoT (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  ContinuousLinearMap.id ℝ _ + (innerSL ℝ (anisoE0 d)).smulRight (anisoE0 d)

private noncomputable def anisoTInv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  ContinuousLinearMap.id ℝ _ - ((1 / 2 : ℝ) • innerSL ℝ (anisoE0 d)).smulRight (anisoE0 d)

private lemma anisoE0_norm (d : ℕ) : ‖anisoE0 d‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 0

private lemma anisoE1_norm (d : ℕ) : ‖anisoE1 d‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 1

private lemma anisoE0_inner_self (d : ℕ) : ⟪anisoE0 d, anisoE0 d⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, anisoE0_norm, one_pow]

private lemma anisoE0_ne_anisoE1 (d : ℕ) : (0 : Fin (d + 2)) ≠ 1 :=
  Fin.ne_of_val_ne (by simp)

private lemma anisoE0_inner_e1 (d : ℕ) : ⟪anisoE0 d, anisoE1 d⟫_ℝ = 0 :=
  EuclideanSpace.orthonormal_single.2 (anisoE0_ne_anisoE1 d)

private lemma anisoT_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    anisoT d z = z + ⟪anisoE0 d, z⟫_ℝ • anisoE0 d := by
  simp [anisoT]

private lemma anisoTInv_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    anisoTInv d z = z - ((1 / 2 : ℝ) * ⟪anisoE0 d, z⟫_ℝ) • anisoE0 d := by
  simp [anisoTInv]

private lemma anisoT_anisoTInv (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    anisoT d (anisoTInv d z) = z := by
  rw [anisoT_apply, anisoTInv_apply, inner_sub_right, real_inner_smul_right,
    anisoE0_inner_self, mul_one]
  module

private lemma anisoTInv_anisoT (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    anisoTInv d (anisoT d z) = z := by
  rw [anisoTInv_apply, anisoT_apply, inner_add_right, real_inner_smul_right,
    anisoE0_inner_self, mul_one]
  module

private lemma anisoT_symm (d : ℕ) (u v : EuclideanSpace ℝ (Fin (d + 2))) :
    ⟪anisoT d u, v⟫_ℝ = ⟪u, anisoT d v⟫_ℝ := by
  rw [anisoT_apply, anisoT_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u (anisoE0 d)]
  ring

private lemma anisoT_injective (d : ℕ) : Function.Injective (anisoT d) := by
  intro x y hxy
  simpa [anisoTInv_anisoT] using congrArg (anisoTInv d) hxy

private lemma anisoT_e0 (d : ℕ) : anisoT d (anisoE0 d) = (2 : ℝ) • anisoE0 d := by
  rw [anisoT_apply, anisoE0_inner_self, one_smul]; module

private lemma anisoTInv_e0 (d : ℕ) : anisoTInv d (anisoE0 d) = (1 / 2 : ℝ) • anisoE0 d := by
  rw [anisoTInv_apply, anisoE0_inner_self, mul_one]; module

private lemma anisoT_e1 (d : ℕ) : anisoT d (anisoE1 d) = anisoE1 d := by
  rw [anisoT_apply, anisoE0_inner_e1, zero_smul, add_zero]

private noncomputable def anisoNorm (d : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin (d + 2)))).comp
    (anisoT d : EuclideanSpace ℝ (Fin (d + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)))

private lemma anisoNorm_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin (d + 2))) :
    anisoNorm d z = ‖anisoT d z‖ := by
  simp [anisoNorm]

private lemma anisoNorm_isNorm (d : ℕ) : NormedSpace.IsNorm (anisoNorm d) :=
  NormedSpace.isNorm_normSeminorm.comp_injective (anisoT_injective d)

private lemma dualSeminorm_aniso (d : ℕ) (v : EuclideanSpace ℝ (Fin (d + 2))) :
    NormedSpace.dualSeminorm (anisoNorm d) v = ‖anisoTInv d v‖ := by
  refine le_antisymm ?_ ?_
  · refine (NormedSpace.dualSeminorm_le_iff (anisoNorm_isNorm d)).mpr fun z hz ↦ ?_
    rw [anisoNorm_apply] at hz
    calc ⟪z, v⟫_ℝ = ⟪z, anisoT d (anisoTInv d v)⟫_ℝ := by rw [anisoT_anisoTInv]
      _ = ⟪anisoT d z, anisoTInv d v⟫_ℝ := (anisoT_symm d z (anisoTInv d v)).symm
      _ ≤ ‖anisoT d z‖ * ‖anisoTInv d v‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖anisoTInv d v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = ‖anisoTInv d v‖ := one_mul _
  · by_cases hw : anisoTInv d v = 0
    · rw [hw, norm_zero]
      exact NormedSpace.dualSeminorm_nonneg (anisoNorm_isNorm d) v
    · have hnw_pos : 0 < ‖anisoTInv d v‖ := norm_pos_iff.mpr hw
      let w : EuclideanSpace ℝ (Fin (d + 2)) :=
        anisoTInv d (‖anisoTInv d v‖⁻¹ • anisoTInv d v)
      have hTw : anisoT d w = ‖anisoTInv d v‖⁻¹ • anisoTInv d v := by
        dsimp [w]; rw [anisoT_anisoTInv]
      have hw_norm : anisoNorm d w ≤ 1 := by
        rw [anisoNorm_apply, hTw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le),
          inv_mul_cancel₀ hnw_pos.ne']
      have hle : ⟪w, v⟫_ℝ ≤ NormedSpace.dualSeminorm (anisoNorm d) v :=
        (NormedSpace.dualSeminorm_le_iff (anisoNorm_isNorm d)).mp le_rfl w hw_norm
      have hinner : ⟪w, v⟫_ℝ = ‖anisoTInv d v‖ := by
        calc ⟪w, v⟫_ℝ = ⟪w, anisoT d (anisoTInv d v)⟫_ℝ := by rw [anisoT_anisoTInv]
          _ = ⟪anisoT d w, anisoTInv d v⟫_ℝ := (anisoT_symm d w (anisoTInv d v)).symm
          _ = ⟪‖anisoTInv d v‖⁻¹ • anisoTInv d v, anisoTInv d v⟫_ℝ := by rw [hTw]
          _ = ‖anisoTInv d v‖⁻¹ * ‖anisoTInv d v‖ ^ 2 := by
              rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          _ = ‖anisoTInv d v‖ := by rw [sq, inv_mul_cancel_left₀ hnw_pos.ne']
      exact hinner ▸ hle

private lemma mirrorBregmanDiv_aniso (d : ℕ) (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    mirrorBregmanDiv (fun z ↦ (1 / 2 : ℝ) * ‖anisoT d z‖ ^ 2) x y =
      (1 / 2 : ℝ) * ‖anisoT d (x - y)‖ ^ 2 := by
  have hgrad_ψ : HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖anisoT d z‖ ^ 2)
      (anisoT d (anisoT d y)) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ (anisoT d y)) (anisoT d y) := by
      have h := (hasStrictFDerivAt_norm_sq (anisoT d y)).hasFDerivAt.const_mul (1 / 2 : ℝ)
      have hclm : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (anisoT d y)) = innerSL ℝ (anisoT d y) := by
        ext w; simp
      rwa [hclm] at h
    have hcomp : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ‖anisoT d z‖ ^ 2)
        ((innerSL ℝ (anisoT d y)).comp (anisoT d)) y :=
      hhalf.comp y (anisoT d).hasFDerivAt
    convert hcomp using 1
    ext w
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, anisoT_symm]
  rw [mirrorBregmanDiv_def, hgrad_ψ.gradient, real_inner_comm (anisoT d (anisoT d y)) (x - y),
    anisoT_symm, map_sub, norm_sub_sq_real, inner_sub_right,
    real_inner_comm (anisoT d y) (anisoT d x), real_inner_self_eq_norm_sq]
  ring

private lemma isMinOn_mirrorStep_aniso (d : ℕ) (η_t : ℝ)
    (g_t x_t : EuclideanSpace ℝ (Fin (d + 2))) :
    IsMinOn (mirrorStepObjective (fun z ↦ (1 / 2 : ℝ) * ‖anisoT d z‖ ^ 2) η_t g_t x_t)
      Set.univ (x_t - η_t • anisoTInv d (anisoTInv d g_t)) := by
  intro y _
  simp only [Set.mem_ofPred_eq, mirrorStepObjective_def, mirrorBregmanDiv_aniso]
  set u := anisoT d (y - x_t)
  set w := anisoTInv d g_t
  have hx_next : x_t - η_t • anisoTInv d w - x_t = -(η_t • anisoTInv d w) := by abel
  have hTx : anisoT d (-(η_t • anisoTInv d w)) = -(η_t • w) := by
    rw [map_neg, map_smul, anisoT_anisoTInv]
  have hgy : ⟪g_t, y - x_t⟫_ℝ = ⟪w, u⟫_ℝ := by
    calc ⟪g_t, y - x_t⟫_ℝ = ⟪anisoT d w, y - x_t⟫_ℝ := by rw [anisoT_anisoTInv]
      _ = ⟪w, u⟫_ℝ := anisoT_symm d w (y - x_t)
  have hgx : ⟪g_t, -(η_t • anisoTInv d w)⟫_ℝ = -(η_t * ‖w‖ ^ 2) := by
    calc ⟪g_t, -(η_t • anisoTInv d w)⟫_ℝ
        = ⟪anisoT d w, -(η_t • anisoTInv d w)⟫_ℝ := by rw [anisoT_anisoTInv]
      _ = ⟪w, -(η_t • w)⟫_ℝ := by rw [anisoT_symm, hTx]
      _ = -(η_t * ‖w‖ ^ 2) := by rw [inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u + η_t • w‖ ^ 2 := by positivity
  have hexp : (1 / 2 : ℝ) * ‖u + η_t • w‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + η_t * ⟪w, u⟫_ℝ + (1 / 2 : ℝ) * (η_t ^ 2 * ‖w‖ ^ 2) := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hx_next, hTx, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hgx, hgy]
  linarith

private noncomputable def anisoLoss (d : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 2))) (b₀ : Bool) : ℝ :=
  |⟪anisoE0 d + anisoE1 d, z⟫_ℝ| +
    (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪anisoE0 d, z⟫_ℝ

private noncomputable def anisoSubg (d : ℕ)
    (z : EuclideanSpace ℝ (Fin (d + 2))) (b₀ : Bool) : EuclideanSpace ℝ (Fin (d + 2)) :=
  (if (0 : ℝ) ≤ ⟪anisoE0 d + anisoE1 d, z⟫_ℝ then (1 : ℝ) else -1) •
      (anisoE0 d + anisoE1 d) +
    (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • anisoE0 d

private def anisoSample (T t : ℕ) (ω : Fin T → Bool) : Bool :=
  if h : 1 ≤ t ∧ t ≤ T then ω ⟨t - 1, by omega⟩ else true

private noncomputable def anisoIter (d T : ℕ) (η : ℕ → ℝ) :
    ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 2))
  | 0, _ => anisoE0 d
  | k + 1, ω =>
      if k = 0 then anisoE0 d
      else anisoIter d T η k ω -
        (η k) • anisoTInv d (anisoTInv d
          (anisoSubg d (anisoIter d T η k ω) (anisoSample T k ω)))

private lemma anisoIter_depends_on_prefix (d T : ℕ) (η : ℕ → ℝ) :
    ∀ k ω₁ ω₂, (∀ j : Fin T, j.1 + 1 < k → ω₁ j = ω₂ j) →
      anisoIter d T η k ω₁ = anisoIter d T η k ω₂
  | 0, _, _, _ => rfl
  | k + 1, ω₁, ω₂, hpref => by
      rcases eq_or_ne k 0 with rfl | hk0
      · rfl
      · have hxk := anisoIter_depends_on_prefix d T η k ω₁ ω₂ fun j hj ↦ hpref j (by omega)
        simp only [anisoIter, hk0, ↓reduceIte, hxk]
        by_cases hkT : k ≤ T
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hs_eq : anisoSample T k ω₁ = anisoSample T k ω₂ := by
            simp only [anisoSample, hk1, hkT, and_self, ↓reduceDIte]
            exact hpref ⟨k - 1, by omega⟩ (by simp; omega)
          rw [hs_eq]
        · have hs1 : anisoSample T k ω₁ = true := by simp [anisoSample, hkT]
          have hs2 : anisoSample T k ω₂ = true := by simp [anisoSample, hkT]
          rw [hs1, hs2]

private lemma aniso_indep_iter_sample (d T : ℕ) (η : ℕ → ℝ) (ν : Measure Bool)
    [IsProbabilityMeasure ν] {k t : ℕ} (hk : k ∈ Finset.Icc 1 T) (ht : t ∈ Finset.Icc k T) :
    ProbabilityTheory.IndepFun (anisoIter d T η k) (anisoSample T t)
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
  let φx : (Sk → Bool) → EuclideanSpace ℝ (Fin (d + 2)) := fun p ↦
    anisoIter d T η k fun j ↦ if hj : j ∈ Sk then p ⟨j, hj⟩ else true
  let φs : (Tt → Bool) → Bool := fun q ↦ q ⟨it, Finset.mem_singleton_self it⟩
  have hx_comp : anisoIter d T η k = φx ∘ fun ω (j : Sk) ↦ ω j.1 := by
    funext ω
    change anisoIter d T η k ω =
      anisoIter d T η k (fun j ↦ if hj : j ∈ Sk then ω j else true)
    exact anisoIter_depends_on_prefix d T η k ω _ fun j hj ↦ by
      have hmem : j ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      simp only [hmem, ↓reduceDIte]
  have hs_comp : anisoSample T t = φs ∘ fun ω (j : Tt) ↦ ω j.1 := by
    funext ω
    change anisoSample T t ω = ω it
    have ht1 : 1 ≤ t := hk1.trans hkt
    simp [anisoSample, ht1, htT, it]
  rw [hx_comp, hs_comp]
  exact hind_sets.comp (measurable_of_finite _) (measurable_of_finite _)

/-- **Genuine non-Euclidean anisotropic stochastic `Measure.pi` witness for mirror descent**:
In any dimension $d + 2 \ge 2$, equip $\mathbb{R}^{d+2}$ with the anisotropic norm
$N(z) = \|z + z_0 e_0\|_2$ (so $N(e_0) = 2 \ne 1 = N(e_1)$ and $\|e_0\|_* = 1/2 \ne 1 = \|e_1\|_*$),
mirror potential $\psi(z) = \frac{1}{2} N(z)^2$ ($1$-strongly convex w.r.t. $N$), and product
probability space `Measure.pi ν` on `Fin T → Bool` ($T \ge 1$). For any positive schedule $\eta$,
the resulting mirror descent trajectory on the tilted non-smooth convex objective $f$ exhibits
genuinely stochastic iterates (`x 2 ω₁ ≠ x 2 ω₂` when $T \ge 2$) and satisfies Theorem F.2
(`mirror_general_last_iterate_bound`). -/
theorem exists_anisotropic_stochastic_mirrorDescent_witness
    (d : ℕ) {T : ℕ} (hT : 1 ≤ T) {η : ℕ → ℝ} (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Fin T → Bool) := Measure.pi fun _ ↦ ν
    let e₀ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 1 (1 : ℝ)
    let N : Seminorm ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin (d + 2)))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) +
            (innerSL ℝ e₀).smulRight e₀ :
            EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2))) :
          EuclideanSpace ℝ (Fin (d + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 2)))
    let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ (1 / 2 : ℝ) * (N z) ^ 2
    let f : EuclideanSpace ℝ (Fin (d + 2)) → Bool → ℝ := fun z b₀ ↦
      |⟪e₀ + e₁, z⟫_ℝ| + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪e₀, z⟫_ℝ
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧
    NormedSpace.IsNorm N ∧ N e₀ = 2 ∧ N e₁ = 1 ∧ N e₀ ≠ N e₁ ∧
    NormedSpace.dualSeminorm N e₀ = 1 / 2 ∧ NormedSpace.dualSeminorm N e₁ = 1 ∧
    IsStronglyConvexMirrorMap N 1 ψ ∧ IsSampleConvex f ∧
    ∃ (x g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 2)))
      (s : ℕ → (Fin T → Bool) → Bool),
      (∀ ω, x 1 ω = e₀) ∧
      expectedObjective ν f 0 = 0 ∧ expectedObjective ν f e₀ = 1 ∧
      IsMirrorDescentTrajectory P ν N ψ f T η x g s ∧
      (2 ≤ T → ∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂) ∧
      (∫ ω, (expectedObjective ν f (x T ω) - expectedObjective ν f 0) ∂P) ≤
        (∫ ω, mirrorBregmanDiv ψ 0 (x 1 ω) ∂P) / (∑ t ∈ Finset.Icc 1 T, η t) +
          (∑ t ∈ Finset.Icc 1 T,
            (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) /
            (2 * 1 * ∑ t ∈ Finset.Icc 1 T, η t) +
          (1 / (2 * (1 : ℝ))) * ∑ k ∈ Finset.Icc 1 (T - 1),
            (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
              ((1 / ∑ t ∈ Finset.Icc k T, η t) *
                ∑ t ∈ Finset.Icc k T,
                  (η t) ^ 2 * (∫ ω, (NormedSpace.dualSeminorm N (g t ω)) ^ 2 ∂P)) := by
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
  let e₀ : EuclideanSpace ℝ (Fin (d + 2)) := anisoE0 d
  let e₁ : EuclideanSpace ℝ (Fin (d + 2)) := anisoE1 d
  let N : Seminorm ℝ (EuclideanSpace ℝ (Fin (d + 2))) := anisoNorm d
  let ψ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ := fun z ↦ (1 / 2 : ℝ) * (N z) ^ 2
  have hψ_eq : ψ = fun z ↦ (1 / 2 : ℝ) * ‖anisoT d z‖ ^ 2 := by
    ext z; dsimp [ψ, N]; rw [anisoNorm_apply]
  let f : EuclideanSpace ℝ (Fin (d + 2)) → Bool → ℝ := anisoLoss d
  have hN : NormedSpace.IsNorm N := anisoNorm_isNorm d
  have hNe0 : N e₀ = 2 := by
    dsimp [N, e₀]
    rw [anisoNorm_apply, anisoT_e0, norm_smul, anisoE0_norm,
      Real.norm_of_nonneg (by norm_num), mul_one]
  have hNe1 : N e₁ = 1 := by
    dsimp [N, e₁]; rw [anisoNorm_apply, anisoT_e1, anisoE1_norm]
  have hd0 : NormedSpace.dualSeminorm N e₀ = 1 / 2 := by
    dsimp [N, e₀]; rw [dualSeminorm_aniso, anisoTInv_apply, anisoE0_inner_self, mul_one]
    rw [show anisoE0 d - (1 / 2 : ℝ) • anisoE0 d = (1 / 2 : ℝ) • anisoE0 d by module,
      norm_smul, anisoE0_norm, Real.norm_of_nonneg (by norm_num), mul_one]
  have hd1 : NormedSpace.dualSeminorm N e₁ = 1 := by
    dsimp [N, e₁]; rw [dualSeminorm_aniso, anisoTInv_apply, anisoE0_inner_e1, mul_zero, zero_smul,
      sub_zero, anisoE1_norm]
  have hψ : IsStronglyConvexMirrorMap N 1 ψ := by
    rw [hψ_eq]
    exact isStronglyConvexMirrorMap_half_norm_sq.comp_linearMap (anisoT d)
  have hconv : IsSampleConvex f := isSampleConvex_iff.mpr fun b₀ ↦ by
    have hc1 : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦ |⟪e₀ + e₁, z⟫_ℝ|) := by
      refine ⟨convex_univ, fun z _ w _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
      calc |a * ⟪e₀ + e₁, z⟫_ℝ + b * ⟪e₀ + e₁, w⟫_ℝ|
          ≤ |a * ⟪e₀ + e₁, z⟫_ℝ| + |b * ⟪e₀ + e₁, w⟫_ℝ| := abs_add_le _ _
        _ = a * |⟪e₀ + e₁, z⟫_ℝ| + b * |⟪e₀ + e₁, w⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hc2 : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ (Fin (d + 2)) ↦
          (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * ⟪e₀, z⟫_ℝ) := by
      refine ⟨convex_univ, fun z _ w _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]; ring_nf; rfl
    exact hc1.add hc2
  let x : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 2)) := anisoIter d T η
  let s : ℕ → (Fin T → Bool) → Bool := anisoSample T
  let g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun t ω ↦ anisoSubg d (x t ω) (s t ω)
  have hsubg_mem : ∀ z b₀, anisoSubg d z b₀ ∈ sampleSubdiff f b₀ z := fun z b₀ ↦ by
    refine hilbertSubdiff_subset_sampleSubdiff f b₀ z ?_
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    dsimp [f, anisoLoss]
    have hinner : ⟪anisoSubg d z b₀, y - z⟫_ℝ =
        (if (0 : ℝ) ≤ ⟪anisoE0 d + anisoE1 d, z⟫_ℝ then (1 : ℝ) else -1) *
          (⟪anisoE0 d + anisoE1 d, y⟫_ℝ - ⟪anisoE0 d + anisoE1 d, z⟫_ℝ) +
        (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          (⟪anisoE0 d, y⟫_ℝ - ⟪anisoE0 d, z⟫_ℝ) := by
      dsimp [anisoSubg]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_sub_right, inner_sub_right]
    rw [hinner]
    by_cases hpos : (0 : ℝ) ≤ ⟪anisoE0 d + anisoE1 d, z⟫_ℝ
    · simp only [hpos, ↓reduceIte, one_mul, abs_of_nonneg hpos]
      linarith [le_abs_self ⟪anisoE0 d + anisoE1 d, y⟫_ℝ]
    · have hneg : ⟪anisoE0 d + anisoE1 d, z⟫_ℝ < 0 := lt_of_not_ge hpos
      simp only [hpos, ↓reduceIte, abs_of_neg hneg]
      linarith [neg_le_abs ⟪anisoE0 d + anisoE1 d, y⟫_ℝ]
  have hs_meas : ∀ t ∈ Finset.Icc 1 T, Measurable (s t) := fun t ht ↦ by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hfun : s t = Function.eval ⟨t - 1, by omega⟩ := by
      ext ω; simp [s, anisoSample, ht1, htT]
    rw [hfun]; exact measurable_pi_apply _
  have hx_meas : ∀ k, Measurable (x k) := fun _ ↦ measurable_of_finite _
  have hs_law : ∀ t ∈ Finset.Icc 1 T, Measure.map (s t) P = ν := fun t ht ↦ by
    obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
    have hfun : s t = Function.eval ⟨t - 1, by omega⟩ := by
      ext ω; simp [s, anisoSample, ht1, htT]
    rw [hfun]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦ ν) ⟨t - 1, by omega⟩).map_eq
  have hint_prod : ∀ X : (Fin T → Bool) → EuclideanSpace ℝ (Fin (d + 2)), Measurable X →
      Integrable (fun p : EuclideanSpace ℝ (Fin (d + 2)) × Bool ↦ f p.1 p.2)
        ((Measure.map X P).prod ν) := fun X hX ↦ by
    have hmap : (Measure.map X P).prod ν = Measure.map (Prod.map X id) (P.prod ν) := by
      conv_lhs => rw [← Measure.map_id (μ := ν)]
      exact Measure.map_prod_map P ν hX measurable_id
    rw [hmap]
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin (d + 2)) × Bool ↦ f p.1 p.2) := by
      dsimp [f, anisoLoss]
      refine Continuous.add ((continuous_const.inner continuous_fst).abs)
        (Continuous.mul ?_ (continuous_const.inner continuous_fst))
      exact Continuous.comp
        (continuous_of_discreteTopology (α := Bool)
          (f := fun b₀ : Bool ↦ if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)))
        continuous_snd
    rw [integrable_map_measure hcont.measurable.aestronglyMeasurable
      (hX.prodMap measurable_id).aemeasurable]
    exact Integrable.of_finite
  have htraj : IsMirrorDescentTrajectory P ν N ψ f T η x g s :=
    { step_min := fun t ht ω ↦ by
        have ht0 : t ≠ 0 := by have := (Finset.mem_Icc.mp ht).1; omega
        have hstep : x (t + 1) ω = x t ω - (η t) • anisoTInv d (anisoTInv d (g t ω)) := by
          simp [x, anisoIter, ht0, g, s]
        rw [hstep, hψ_eq]
        exact isMinOn_mirrorStep_aniso d (η t) (g t ω) (x t ω)
      subgrad := fun t _ ω ↦ hsubg_mem (x t ω) (s t ω)
      measurable_x := fun k _ ↦ hx_meas k
      measurable_s := hs_meas
      law_s := hs_law
      indep_x_s := fun k hk t ht ↦ aniso_indep_iter_sample d T η ν hk ht
      integrable_dualNorm_g_sq := fun _ _ ↦ Integrable.of_finite
      integrable_bregman_const := fun _ _ _ ↦ Integrable.of_finite
      integrable_bregman_x := fun _ _ _ _ ↦ Integrable.of_finite
      integrable_sample_x := fun k _ ↦ hint_prod (x k) (hx_meas k)
      integrable_sample_const := fun z ↦ hint_prod (fun _ ↦ z) measurable_const }
  have hstar0 : expectedObjective ν f 0 = 0 := by
    simp [f, anisoLoss]
  have hx1_1 : expectedObjective ν f e₀ = 1 := by
    have hpt : ∀ b₀ : Bool, f e₀ b₀ = 1 + (if b₀ then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := fun b₀ ↦ by
      dsimp [f, anisoLoss, e₀, e₁]
      rw [inner_add_left, anisoE0_inner_self, real_inner_comm (anisoE0 d) (anisoE1 d),
        anisoE0_inner_e1, add_zero, abs_one, mul_one]
    simp_rw [expectedObjective_def, hpt]
    rw [integral_add (integrable_const _) Integrable.of_finite]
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
  have hstoch : 2 ≤ T → ∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂ := fun hT2 ↦ by
    refine ⟨fun _ ↦ true, fun _ ↦ false, fun heq ↦ ?_⟩
    have ht1 : (1 : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    have hη1 : η 1 ≠ 0 := (hη 1 ht1).ne'
    have hstep1 : ∀ ω, x 2 ω = e₀ - (η 1) • anisoTInv d (anisoTInv d (anisoSubg d e₀ (s 1 ω))) :=
      fun ω ↦ by simp [x, anisoIter, e₀, s]
    have hs1 : s 1 (fun _ ↦ true) = true := by simp [s, anisoSample, hT]
    have hs2 : s 1 (fun _ ↦ false) = false := by simp [s, anisoSample, hT]
    have hsub_diff : anisoSubg d e₀ true - anisoSubg d e₀ false = anisoE0 d := by
      dsimp [anisoSubg, e₀, e₁]
      rw [inner_add_left, anisoE0_inner_self, real_inner_comm (anisoE0 d) (anisoE1 d),
        anisoE0_inner_e1, add_zero]
      simp only [zero_le_one, ↓reduceIte]; module
    have hdiff : x 2 (fun _ ↦ true) - x 2 (fun _ ↦ false) =
        -((η 1) • anisoTInv d (anisoTInv d (anisoE0 d))) := by
      rw [hstep1, hstep1, hs1, hs2]
      calc (e₀ - η 1 • anisoTInv d (anisoTInv d (anisoSubg d e₀ true))) -
            (e₀ - η 1 • anisoTInv d (anisoTInv d (anisoSubg d e₀ false)))
          = -(η 1 • anisoTInv d (anisoTInv d
              (anisoSubg d e₀ true - anisoSubg d e₀ false))) := by
              rw [map_sub, map_sub]; module
        _ = -(η 1 • anisoTInv d (anisoTInv d (anisoE0 d))) := by rw [hsub_diff]
    rw [heq, sub_self] at hdiff
    have hTinv2_e0 : anisoTInv d (anisoTInv d (anisoE0 d)) = (1 / 4 : ℝ) • anisoE0 d := by
      rw [anisoTInv_e0, map_smul, anisoTInv_e0, smul_smul]; norm_num
    rw [hTinv2_e0, smul_smul] at hdiff
    have hdiff0 : (η 1 * (1 / 4 : ℝ)) • anisoE0 d = 0 := neg_eq_zero.mp hdiff.symm
    rcases smul_eq_zero.mp hdiff0 with hc | he0
    · exact hη1 (by linarith)
    · have h1 := anisoE0_norm d; rw [he0, norm_zero] at h1; norm_num at h1
  have hbound := mirror_general_last_iterate_bound P ν 0 hconv hN zero_lt_one hψ htraj hT hη
  have hNe_ne : N e₀ ≠ N e₁ := by rw [hNe0, hNe1]; norm_num
  exact ⟨hP_prob, hν_prob, hN, hNe0, hNe1, hNe_ne, hd0, hd1, hψ, hconv,
    x, g, s, fun _ ↦ rfl, hstar0, hx1_1, htraj, hstoch, hbound⟩

end NonEuclideanWitness

end Papers.arxiv_2501_18965
