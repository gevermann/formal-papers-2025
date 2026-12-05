module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Chen, C. T. Kelley, Lei Wang, "A
   New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-H{\"o}lder
   Continuous Gradients", arXiv:2505.03506, https://arxiv.org/abs/2505.03506. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/


public import Papers.arxiv_2505_03506.Discretization

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Neighborhood Reaching Time and Basic Gradient Descent Complexity

Formalization of Section 4 (`\label{sec:complexity}`, `Complexity.tex`, lines 534–622) from
Chen–Kelley–Wang (`arXiv:2505.03506`) under standard Lean axioms:

1. **Definition 2 (`T^*(η)`, `ReachingTime`)**:
   First entry time `reachingTime` into the `η`-neighborhood of the unique minimizer `u*`,
   nonnegativity (`reachingTime_nonneg`), trajectory containment for `t ≥ T^*(η)`
   (`norm_sub_minimizer_le_of_ge_reachingTime`), minimality (`reachingTime_le_of_forall`), and
   the logarithmic upper bound `T^*(η) ≤ (1 / μ) * log (‖u₀ - u*‖ / η)`
   (`reachingTime_le_log_bound`).
2. **Theorem 2 (`\label{thm:complexity}`, `ReachingError`)**:
   Forward Euler discretization error bound at the reaching time `T^*(η)` when the step count
   satisfies `stepCountCondition` and the step budget threshold (`forwardEuler_reaching_error`).
3. **Corollary 1 (`\label{coro:complexity}`, `BasicComplexity`)**:
   Fixed-stepsize gradient descent iteration complexity `O(log(1 / ε) * ε ^ (-1 / α))` without
   requiring initialization near the minimizer (`gradientDescent_basic_complexity`).

## Main declarations

- `reachingTime`, `reachingTime_def`, `reachingTime_nonneg`,
  `norm_sub_minimizer_le_of_ge_reachingTime`, `reachingTime_le_of_forall`,
  `reachingTime_le_log_bound`.
- `forwardEuler_reaching_error`.
- `gradientDescent_basic_complexity`.

## Source correspondence

- `Complexity.tex`, Section 4 (`\label{sec:complexity}`,
  lines 534–622):
  - Definition 2 (lines 534–540): `reachingTime`, `reachingTime_nonneg`,
    `norm_sub_minimizer_le_of_ge_reachingTime`, `reachingTime_le_of_forall`.
  - Equation (12) (line 549): `reachingTime_le_log_bound`.
  - Theorem 2 (`\label{thm:complexity}`, lines 557–584): `forwardEuler_reaching_error`.
  - Corollary 1 (`\label{coro:complexity}`, lines 594–622): `gradientDescent_basic_complexity`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2505_03506

/-! ### 2. Reaching Time `T^*(η)` (Definition 2) -/

section ReachingTime

section BasicReachingTime

variable {H : Type*} [NormedAddCommGroup H]

/-- **Definition 2**: First time `T^*(η) ≥ 0` after which the gradient flow trajectory `u(t)`
remains within distance `η` of `u_star`. -/
@[expose] noncomputable def reachingTime (u : ℝ → H) (u_star : H) (η : ℝ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∀ t ≥ T, ‖u t - u_star‖ ≤ η}

theorem reachingTime_def (u : ℝ → H) (u_star : H) (η : ℝ) :
    reachingTime u u_star η = sInf {T : ℝ | 0 ≤ T ∧ ∀ t ≥ T, ‖u t - u_star‖ ≤ η} := rfl

theorem reachingTime_nonneg (u : ℝ → H) (u_star : H) (η : ℝ) :
    0 ≤ reachingTime u u_star η :=
  Real.sInf_nonneg fun _ hT ↦ hT.1

theorem reachingTime_le_of_forall {u : ℝ → H} {u_star : H} {η T : ℝ}
    (hT0 : 0 ≤ T) (hT : ∀ t ≥ T, ‖u t - u_star‖ ≤ η) :
    reachingTime u u_star η ≤ T :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨hT0, hT⟩

end BasicReachingTime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma reachingTime_set_nonempty {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    {u₀ : H} {u : ℝ → H} (hu : IsGradientFlowSolution f u₀ u) {η : ℝ} (hη : 0 < η) :
    {T : ℝ | 0 ≤ T ∧ ∀ t ≥ T, ‖u t - strongConvexMinimizer hμ hf‖ ≤ η}.Nonempty := by
  let u_star := strongConvexMinimizer hμ hf
  let R := ‖u₀ - u_star‖ + 1
  have hR : 0 < R := by positivity
  let T₀ := max 0 ((1 / μ) * Real.log (R / η))
  refine ⟨T₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht_log : (1 / μ) * Real.log (R / η) ≤ t := (le_max_right _ _).trans ht
  have hexp_le : Real.exp (-μ * t) ≤ η / R := by
    have h1 : Real.log (R / η) ≤ μ * t := by
      have hmul := mul_le_mul_of_nonneg_left ht_log hμ.le
      rw [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul] at hmul
      exact hmul
    have h2 : Real.exp (-μ * t) ≤ Real.exp (-Real.log (R / η)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos hR hη), inv_div] at h2
    exact h2
  calc ‖u t - u_star‖
      ≤ Real.exp (-μ * t) * ‖u₀ - u_star‖ :=
        (existsUnique_gradientFlowSolution hμ hf hf1 u₀).2.2.1 u hu t ht0
    _ ≤ (η / R) * R := by
        gcongr
        linarith
    _ = η := div_mul_cancel₀ η hR.ne'

private lemma isClosed_reachingTime_set {u₀ : H} {f : H → ℝ} {u : ℝ → H}
    (hu : IsGradientFlowSolution f u₀ u) (u_star : H) (η : ℝ) :
    IsClosed {T : ℝ | 0 ≤ T ∧ ∀ t ≥ T, ‖u t - u_star‖ ≤ η} := by
  have heq : {T : ℝ | 0 ≤ T ∧ ∀ t ≥ T, ‖u t - u_star‖ ≤ η} =
      ⋂ r : {r : ℝ // 0 ≤ r}, {T ∈ Set.Ici (0 : ℝ) | ‖u (T + r.1) - u_star‖ ≤ η} := by
    ext T
    simp only [mem_ofPred_eq, mem_iInter, mem_Ici, Subtype.forall]
    refine ⟨fun ⟨hT0, hT⟩ r hr ↦ ⟨hT0, hT (T + r) (by linarith)⟩, fun h ↦ ?_⟩
    refine ⟨(h 0 le_rfl).1, fun t ht ↦ ?_⟩
    have htr : T + (t - T) = t := add_sub_cancel T t
    simpa only [htr] using (h (t - T) (sub_nonneg.mpr ht)).2
  rw [heq]
  refine isClosed_iInter fun r ↦ ?_
  have hcont : ContinuousOn (fun T : ℝ ↦ ‖u (T + r.1) - u_star‖) (Set.Ici 0) :=
    ((hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      fun _ hT ↦ add_nonneg hT r.2).sub continuousOn_const).norm
  exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic

/-- For all `t ≥ T^*(η)`, the gradient flow trajectory satisfies `‖u t - u*‖ ≤ η`. -/
theorem norm_sub_minimizer_le_of_ge_reachingTime {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    {u₀ : H} {u : ℝ → H} (hu : IsGradientFlowSolution f u₀ u)
    {η : ℝ} (hη : 0 < η) {t : ℝ}
    (ht : reachingTime u (strongConvexMinimizer hμ hf) η ≤ t) :
    ‖u t - strongConvexMinimizer hμ hf‖ ≤ η := by
  have hmem := (isClosed_reachingTime_set hu (strongConvexMinimizer hμ hf) η).csInf_mem
    (reachingTime_set_nonempty hμ hf hf1 hu hη)
    ⟨0, fun _ hT ↦ hT.1⟩
  exact hmem.2 t ht

/-- **Equation (12)**: Logarithmic upper bound `T^*(η) ≤ (1 / μ) * log (‖u₀ - u*‖ / η)` for
`0 < η ≤ ‖u₀ - u*‖`. -/
theorem reachingTime_le_log_bound {f : H → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hf1 : ContDiff ℝ 1 f)
    {u₀ : H} {u : ℝ → H} (hu : IsGradientFlowSolution f u₀ u)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ ‖u₀ - strongConvexMinimizer hμ hf‖) :
    reachingTime u (strongConvexMinimizer hμ hf) η ≤
      (1 / μ) * Real.log (‖u₀ - strongConvexMinimizer hμ hf‖ / η) := by
  let u_star := strongConvexMinimizer hμ hf
  let T := (1 / μ) * Real.log (‖u₀ - u_star‖ / η)
  have hR_pos : 0 < ‖u₀ - u_star‖ := lt_of_lt_of_le hη hη_le
  have hlog_nonneg : 0 ≤ Real.log (‖u₀ - u_star‖ / η) :=
    Real.log_nonneg ((one_le_div hη).mpr hη_le)
  have hT0 : 0 ≤ T := mul_nonneg (one_div_nonneg.mpr hμ.le) hlog_nonneg
  refine reachingTime_le_of_forall hT0 fun t ht ↦ ?_
  have ht0 : 0 ≤ t := hT0.trans ht
  have hexp_le : Real.exp (-μ * t) ≤ η / ‖u₀ - u_star‖ := by
    have h1 : Real.log (‖u₀ - u_star‖ / η) ≤ μ * t := by
      have hmul := mul_le_mul_of_nonneg_left ht hμ.le
      rw [← mul_assoc, mul_one_div_cancel hμ.ne', one_mul] at hmul
      exact hmul
    have h2 : Real.exp (-μ * t) ≤ Real.exp (-Real.log (‖u₀ - u_star‖ / η)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos hR_pos hη), inv_div] at h2
    exact h2
  calc ‖u t - u_star‖
      ≤ Real.exp (-μ * t) * ‖u₀ - u_star‖ :=
        (existsUnique_gradientFlowSolution hμ hf hf1 u₀).2.2.1 u hu t ht0
    _ ≤ (η / ‖u₀ - u_star‖) * ‖u₀ - u_star‖ :=
        mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
    _ = η := div_mul_cancel₀ η hR_pos.ne'

end ReachingTime

/-! ### 3. Discretization Error at Reaching Time (Theorem 2) -/

section ReachingError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Theorem 2**: Forward Euler discretization error bound at the
reaching time `T^*(η)` when `η > 0` and `K` satisfies `stepCountCondition` and the step budget
threshold `eulerStepBudget`. -/
theorem forwardEuler_reaching_error {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ)
    {u₀ : H} {u : ℝ → H} (hu : IsGradientFlowSolution f u₀ u)
    {η : ℝ} (hη : 0 < η)
    {M : ℝ} (hM : 0 < M) (hgrad : ∀ t ≥ 0, ‖gradient f (u t)‖ ≤ M)
    {K : ℕ}
    (hK : stepCountCondition μ α β δ M
      (reachingTime u (strongConvexMinimizer h.mu_pos h.strongConvexOn) η) K)
    (hbudget : eulerStepBudget μ α β M
      (reachingTime u (strongConvexMinimizer h.mu_pos h.strongConvexOn) η) η ≤ (K : ℝ)) :
    ‖gradientDescentIterate f
        (reachingTime u (strongConvexMinimizer h.mu_pos h.strongConvexOn) η / K) u₀ K -
      u (reachingTime u (strongConvexMinimizer h.mu_pos h.strongConvexOn) η)‖ ≤ η := by
  let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
  let T_star := reachingTime u u_star η
  let cE := discretizationConst μ α β M
  have hcE : 0 < cE := discretizationConst_pos h.mu_pos h.beta_pos hM
  have hT0 : 0 ≤ T_star := reachingTime_nonneg u u_star η
  rcases hT0.eq_or_lt with hT_eq | hT_pos
  · have hT0' : T_star = 0 := hT_eq.symm
    change ‖gradientDescentIterate f (T_star / K) u₀ K - u T_star‖ ≤ η
    rw [hT0', zero_div, gradientDescentIterate_zero_step, hu.apply_zero, sub_self, norm_zero]
    exact hη.le
  · have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le hT_pos hK.1
    have hK_alpha_pos : 0 < (K : ℝ) ^ α := Real.rpow_pos_of_pos hK_pos α
    have hTK : (T_star / (K : ℝ)) * (K : ℝ) = T_star := div_mul_cancel₀ T_star hK_pos.ne'
    have hbudget' : cE ^ (1 / α) * T_star / η ^ (1 / α) ≤ (K : ℝ) := by
      have heq : cE ^ (1 / α) * T_star / η ^ (1 / α) =
          eulerStepBudget μ α β M T_star η := by
        dsimp [cE]
        rw [discretizationConst_def, eulerStepBudget_def,
          Real.div_rpow (mul_nonneg h.beta_pos.le (Real.rpow_nonneg hM.le α)) h.mu_pos.le,
          Real.mul_rpow h.beta_pos.le (Real.rpow_nonneg hM.le α),
          ← Real.rpow_mul hM.le, mul_one_div_cancel h.alpha_pos.ne', Real.rpow_one,
          Real.rpow_neg h.mu_pos.le, Real.rpow_neg hη.le]
        ring
      rwa [heq]
    have hnum_nonneg : 0 ≤ cE ^ (1 / α) * T_star :=
      mul_nonneg (Real.rpow_nonneg hcE.le _) hT0
    have hden_nonneg : 0 ≤ η ^ (1 / α) := Real.rpow_nonneg hη.le _
    have hpow := Real.rpow_le_rpow (div_nonneg hnum_nonneg hden_nonneg) hbudget' h.alpha_pos.le
    rw [Real.div_rpow hnum_nonneg hden_nonneg,
      Real.mul_rpow (Real.rpow_nonneg hcE.le _) hT0,
      ← Real.rpow_mul hcE.le, ← Real.rpow_mul hη.le,
      one_div_mul_cancel h.alpha_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    have hcE_le : cE * (T_star / (K : ℝ)) ^ α ≤ η := by
      have h1 : cE * T_star ^ α ≤ (K : ℝ) ^ α * η := (div_le_iff₀ hη).mp hpow
      rw [Real.div_rpow hT0 hK_pos.le α, ← mul_div_assoc, div_le_iff₀ hK_alpha_pos]
      linarith
    have hdisc := forwardEuler_discretization_error h hu hM hgrad hT0 hK le_rfl
    rw [hTK] at hdisc
    exact hdisc.trans hcE_le

end ReachingError

/-! ### 4. Basic Fixed-Stepsize Complexity (Corollary 1) -/

section BasicComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ x ^ p / p := by
  have h1 : Real.log (x ^ p) ≤ x ^ p - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h1
  have h2 : Real.log x * p ≤ x ^ p := by linarith
  exact (le_div_iff₀ hp).mpr h2

private lemma exists_small_eps_linear_bounds {Cτ μ M δ α : ℝ}
    (hCτ : 0 < Cτ) (hμ : 0 < μ) (hM : 0 < M) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Cτ * ε ^ (1 / α) ≤ 1 ∧
        4 * μ * (Cτ * ε ^ (1 / α)) ≤ 1 ∧
        M * (Cτ * ε ^ (1 / α)) ≤ δ := by
  have h1_pos : 0 < (1 / (Cτ + 1)) ^ α :=
    Real.rpow_pos_of_pos (div_pos zero_lt_one (by linarith)) α
  have h2_pos : 0 < (1 / (4 * μ * Cτ + 1)) ^ α :=
    Real.rpow_pos_of_pos (div_pos zero_lt_one (by nlinarith)) α
  have h3_pos : 0 < (δ / (M * Cτ + 1)) ^ α :=
    Real.rpow_pos_of_pos (div_pos hδ (by nlinarith)) α
  refine ⟨min ((1 / (Cτ + 1)) ^ α) (min ((1 / (4 * μ * Cτ + 1)) ^ α) ((δ / (M * Cτ + 1)) ^ α)),
    lt_min h1_pos (lt_min h2_pos h3_pos), fun ε hε ↦ ?_⟩
  have h1_lt : ε < (1 / (Cτ + 1)) ^ α := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h2_lt : ε < (1 / (4 * μ * Cτ + 1)) ^ α :=
    lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have h3_lt : ε < (δ / (M * Cτ + 1)) ^ α :=
    lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_⟩
  · have hpow := Real.rpow_le_rpow hε.1.le h1_lt.le (one_div_nonneg.mpr hα.le)
    rw [← Real.rpow_mul (div_nonneg zero_le_one (by linarith)), mul_one_div_cancel hα.ne',
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hCτ.le
    have hdiv : Cτ * (1 / (Cτ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    exact hmul.trans hdiv
  · have hpow := Real.rpow_le_rpow hε.1.le h2_lt.le (one_div_nonneg.mpr hα.le)
    rw [← Real.rpow_mul (div_nonneg zero_le_one (by nlinarith)), mul_one_div_cancel hα.ne',
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4 * μ * Cτ)
    have hdiv : (4 * μ * Cτ) * (1 / (4 * μ * Cτ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by nlinarith)]; linarith
    linarith
  · have hpow := Real.rpow_le_rpow hε.1.le h3_lt.le (one_div_nonneg.mpr hα.le)
    rw [← Real.rpow_mul (div_nonneg hδ.le (by nlinarith)), mul_one_div_cancel hα.ne',
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ M * Cτ)
    have hdiv : (M * Cτ) * (δ / (M * Cτ + 1)) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ (by nlinarith)]; nlinarith
    linarith

private lemma exists_small_eps_poly_bound {Cτ μ R B₀ d α : ℝ}
    (hCτ : 0 < Cτ) (hμ : 0 < μ) (hR : 0 < R) (hB₀ : 0 < B₀) (hd : 0 < d) (hα : 0 < α) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ((1 / μ) * Real.log (2 * R / ε) + Cτ * ε ^ (1 / α)) * (Cτ * ε ^ (1 / α)) ^ d ≤ B₀ := by
  let p := d / (2 * α)
  have hp : 0 < p := div_pos hd (mul_pos two_pos hα)
  let A₁ := (1 / μ) * ((2 * R) ^ p / p) * Cτ ^ d
  have hA₁ : 0 ≤ A₁ := mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.le)
    (div_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hR.le) _) hp.le))
    (Real.rpow_nonneg hCτ.le _)
  let A₂ := Cτ ^ (d + 1)
  have hA₂ : 0 ≤ A₂ := Real.rpow_nonneg hCτ.le _
  have h1_pos : 0 < (B₀ / (2 * (A₁ + 1))) ^ (1 / p) :=
    Real.rpow_pos_of_pos (div_pos hB₀ (by linarith)) _
  have h2_pos : 0 < (B₀ / (2 * (A₂ + 1))) ^ (α / (d + 1)) :=
    Real.rpow_pos_of_pos (div_pos hB₀ (by linarith)) _
  refine ⟨min ((B₀ / (2 * (A₁ + 1))) ^ (1 / p)) ((B₀ / (2 * (A₂ + 1))) ^ (α / (d + 1))),
    lt_min h1_pos h2_pos, fun ε hε ↦ ?_⟩
  have hε_pos := hε.1
  have h1_lt : ε < (B₀ / (2 * (A₁ + 1))) ^ (1 / p) := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h2_lt : ε < (B₀ / (2 * (A₂ + 1))) ^ (α / (d + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hterm1 : ((1 / μ) * Real.log (2 * R / ε)) * (Cτ * ε ^ (1 / α)) ^ d ≤ B₀ / 2 := by
    have hlog_bd := log_le_rpow_div (div_pos (mul_pos two_pos hR) hε_pos) hp
    have hdiv_rpow : (2 * R / ε) ^ p = (2 * R) ^ p / ε ^ p :=
      Real.div_rpow (mul_nonneg zero_le_two hR.le) hε_pos.le p
    have hτ_d : (Cτ * ε ^ (1 / α)) ^ d = Cτ ^ d * ε ^ (d / α) := by
      rw [Real.mul_rpow hCτ.le (Real.rpow_nonneg hε_pos.le _),
        ← Real.rpow_mul hε_pos.le, one_div_mul_eq_div]
    have hε_merge : ε ^ (d / α) / ε ^ p = ε ^ p := by
      rw [← Real.rpow_sub hε_pos]
      congr 1
      dsimp [p]
      ring
    have hT_ub : (1 / μ) * Real.log (2 * R / ε) ≤ (1 / μ) * ((2 * R) ^ p / ε ^ p / p) := by
      rw [← hdiv_rpow]
      exact mul_le_mul_of_nonneg_left hlog_bd (one_div_nonneg.mpr hμ.le)
    have hprod : ((1 / μ) * Real.log (2 * R / ε)) * (Cτ * ε ^ (1 / α)) ^ d ≤ A₁ * ε ^ p := by
      calc ((1 / μ) * Real.log (2 * R / ε)) * (Cτ * ε ^ (1 / α)) ^ d
          ≤ ((1 / μ) * ((2 * R) ^ p / ε ^ p / p)) * (Cτ ^ d * ε ^ (d / α)) :=
            mul_le_mul hT_ub hτ_d.le (Real.rpow_nonneg
              (mul_nonneg hCτ.le (Real.rpow_nonneg hε_pos.le _)) _)
              (mul_nonneg (one_div_nonneg.mpr hμ.le) (by positivity))
        _ = A₁ * (ε ^ (d / α) / ε ^ p) := by dsimp [A₁]; ring
        _ = A₁ * ε ^ p := by rw [hε_merge]
    have hpow := Real.rpow_le_rpow hε_pos.le h1_lt.le hp.le
    rw [← Real.rpow_mul (div_nonneg hB₀.le (by linarith)), one_div_mul_cancel hp.ne',
      Real.rpow_one] at hpow
    calc ((1 / μ) * Real.log (2 * R / ε)) * (Cτ * ε ^ (1 / α)) ^ d ≤ A₁ * ε ^ p := hprod
      _ ≤ (A₁ + 1) * (B₀ / (2 * (A₁ + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg hε_pos.le _) (by linarith)
      _ = B₀ / 2 := by field_simp
  have hterm2 : (Cτ * ε ^ (1 / α)) * (Cτ * ε ^ (1 / α)) ^ d ≤ B₀ / 2 := by
    have hτ_d1 : (Cτ * ε ^ (1 / α)) * (Cτ * ε ^ (1 / α)) ^ d = A₂ * ε ^ ((d + 1) / α) := by
      dsimp [A₂]
      have h1 : (Cτ * ε ^ (1 / α)) * (Cτ * ε ^ (1 / α)) ^ d =
          Cτ ^ (d + 1) * (ε ^ (1 / α)) ^ (d + 1) := by
        rw [Real.mul_rpow hCτ.le (Real.rpow_nonneg hε_pos.le _),
          Real.rpow_add hCτ d 1, Real.rpow_one,
          Real.rpow_add (Real.rpow_pos_of_pos hε_pos _) d 1, Real.rpow_one]
        ring
      rw [h1, ← Real.rpow_mul hε_pos.le, one_div_mul_eq_div]
    have hexp_pos : 0 < (d + 1) / α := div_pos (by linarith) hα
    have hpow := Real.rpow_le_rpow hε_pos.le h2_lt.le hexp_pos.le
    rw [← Real.rpow_mul (div_nonneg hB₀.le (by linarith)),
      div_mul_div_cancel₀ (by linarith : d + 1 ≠ 0),
      div_self hα.ne', Real.rpow_one] at hpow
    calc (Cτ * ε ^ (1 / α)) * (Cτ * ε ^ (1 / α)) ^ d = A₂ * ε ^ ((d + 1) / α) := hτ_d1
      _ ≤ (A₂ + 1) * (B₀ / (2 * (A₂ + 1))) :=
          mul_le_mul (by linarith) hpow (Real.rpow_nonneg hε_pos.le _) (by linarith)
      _ = B₀ / 2 := by field_simp
  rw [add_mul]
  linarith

private lemma exists_small_eps_basic_stepCond {μ α β δ M R m : ℝ}
    (hm : 1 ≤ m) (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hM : 0 < M) (hR : 0 < R) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let τ := m ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹ * ε ^ (1 / α)
      let T := (1 / μ) * Real.log (2 * R / ε)
      let N := ⌈T / τ⌉₊
      let T' := (N : ℝ) * τ
      discretizationConst μ α β M * τ ^ α = ε / m ∧
        0 < N ∧
        0 < T' ∧
        T ≤ T' ∧
        stepCountCondition μ α β δ M T' N := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let cE := discretizationConst μ α β M
  let d := holderExponentDenom α
  have hcE : 0 < cE := discretizationConst_pos hμ hβ hM
  have hd : 0 < d := holderExponentDenom_pos α
  let Cτ : ℝ := m ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹
  have hCτ : 0 < Cτ := mul_pos (mul_pos (mul_pos
    (Real.rpow_pos_of_pos hm_pos _) (Real.rpow_pos_of_pos hμ _))
    (Real.rpow_pos_of_pos hβ _)) (inv_pos.mpr hM)
  let B₀ : ℝ := cE ^ (2 * (1 - α)) / (2 * β ^ 2)
  have hB₀ : 0 < B₀ := div_pos (Real.rpow_pos_of_pos hcE _)
    (mul_pos two_pos (sq_pos_of_pos hβ))
  obtain ⟨ε_lin, hε_lin, hlin⟩ := exists_small_eps_linear_bounds hCτ hμ hM hδ hα
  obtain ⟨ε_poly, hε_poly, hpoly⟩ := exists_small_eps_poly_bound hCτ hμ hR hB₀ hd hα
  refine ⟨min R (min δ (min ε_lin ε_poly)),
    lt_min hR (lt_min hδ (lt_min hε_lin hε_poly)), fun ε hε ↦ ?_⟩
  dsimp only
  have hε_pos : 0 < ε := hε.1
  have hε_R : ε < R := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_δ : ε ≤ δ := (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε_in_lin : ε ∈ Set.Ioo (0 : ℝ) ε_lin := ⟨hε_pos, lt_of_lt_of_le hε.2
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hε_in_poly : ε ∈ Set.Ioo (0 : ℝ) ε_poly := ⟨hε_pos, lt_of_lt_of_le hε.2
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hτ_le_1, h4μτ, hMτ⟩ := hlin ε hε_in_lin
  have hT'_d : ((1 / μ) * Real.log (2 * R / ε) + Cτ * ε ^ (1 / α)) *
      (Cτ * ε ^ (1 / α)) ^ d ≤ B₀ := hpoly ε hε_in_poly
  let τ := Cτ * ε ^ (1 / α)
  have hτ_pos : 0 < τ := mul_pos hCτ (Real.rpow_pos_of_pos hε_pos _)
  have hcE_τ : cE * τ ^ α = ε / m := by
    have hm_inv_nonneg : 0 ≤ m ^ (-(1 / α)) := Real.rpow_nonneg hm_pos.le _
    have hμ_rpow_nonneg : 0 ≤ μ ^ (1 / α) := Real.rpow_nonneg hμ.le _
    have hβ_inv_nonneg : 0 ≤ β ^ (-(1 / α)) := Real.rpow_nonneg hβ.le _
    have hM_inv_nonneg : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
    dsimp [τ, Cτ, cE]
    rw [discretizationConst_def]
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg hm_inv_nonneg hμ_rpow_nonneg)
        hβ_inv_nonneg) hM_inv_nonneg) (Real.rpow_nonneg hε_pos.le _),
      Real.mul_rpow (mul_nonneg (mul_nonneg hm_inv_nonneg hμ_rpow_nonneg) hβ_inv_nonneg)
        hM_inv_nonneg,
      Real.mul_rpow (mul_nonneg hm_inv_nonneg hμ_rpow_nonneg) hβ_inv_nonneg,
      Real.mul_rpow hm_inv_nonneg hμ_rpow_nonneg,
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hμ.le,
      ← Real.rpow_mul hβ.le, ← Real.rpow_mul hε_pos.le,
      neg_mul, one_div_mul_cancel hα.ne',
      Real.rpow_neg hm_pos.le, Real.rpow_neg hβ.le, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      Real.rpow_one, Real.inv_rpow hM.le α]
    field_simp [hm_pos.ne', hμ.ne', hβ.ne', hM.ne']
  let T := (1 / μ) * Real.log (2 * R / ε)
  have h2R_div : 2 < 2 * R / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
  have hT_pos : 0 < T := mul_pos (one_div_pos.mpr hμ) (Real.log_pos (by linarith))
  let N := ⌈T / τ⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hT_pos hτ_pos)
  have hN_pos_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let T' := (N : ℝ) * τ
  have hT'_pos : 0 < T' := mul_pos hN_pos_real hτ_pos
  have hT'_div : T' / (N : ℝ) = τ := by
    dsimp [T']
    exact mul_div_cancel_left₀ τ hN_pos_real.ne'
  have hT_le_T' : T ≤ T' := (div_le_iff₀ hτ_pos).mp (Nat.le_ceil (T / τ))
  have hT'_le : T' ≤ T + τ := by
    have h1 : (N : ℝ) ≤ T / τ + 1 := (Nat.ceil_lt_add_one (div_pos hT_pos hτ_pos).le).le
    calc T' = (N : ℝ) * τ := rfl
      _ ≤ (T / τ + 1) * τ := mul_le_mul_of_nonneg_right h1 hτ_pos.le
      _ = T + τ := by rw [add_mul, div_mul_cancel₀ T hτ_pos.ne', one_mul]
  have hK5 : (2 * β ^ 2) ^ (1 / d) * T' ^ (1 + 1 / d) / cE ^ (2 * (1 - α) / d) ≤ (N : ℝ) := by
    have hcore : 2 * β ^ 2 * T' * τ ^ d ≤ cE ^ (2 * (1 - α)) := by
      have h1 : T' * τ ^ d ≤ B₀ :=
        (mul_le_mul_of_nonneg_right hT'_le (Real.rpow_nonneg hτ_pos.le _)).trans hT'_d
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β ^ 2)
      dsimp [B₀] at h2
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      linarith
    have hτ_pow : τ ^ d = T' ^ d / (N : ℝ) ^ d := by
      rw [← hT'_div, Real.div_rpow hT'_pos.le hN_pos_real.le d]
    have hT'_d1 : T' ^ (d + 1) = T' * T' ^ d := by
      rw [Real.rpow_add hT'_pos d 1, Real.rpow_one, mul_comm]
    have hmul_cE : 2 * β ^ 2 * T' ^ (d + 1) ≤ (N : ℝ) ^ d * cE ^ (2 * (1 - α)) := by
      rw [hτ_pow, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos_real d)] at hcore
      calc 2 * β ^ 2 * T' ^ (d + 1) = 2 * β ^ 2 * T' * T' ^ d := by rw [hT'_d1]; ring
        _ ≤ cE ^ (2 * (1 - α)) * (N : ℝ) ^ d := hcore
        _ = (N : ℝ) ^ d * cE ^ (2 * (1 - α)) := mul_comm _ _
    have hpow_d : (2 * β ^ 2) * T' ^ (d + 1) / cE ^ (2 * (1 - α)) ≤ (N : ℝ) ^ d :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hcE _)).mpr hmul_cE
    have h2β_nonneg : 0 ≤ 2 * β ^ 2 := by positivity
    have hpow_inv := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg h2β_nonneg (Real.rpow_nonneg hT'_pos.le _))
        (Real.rpow_nonneg hcE.le _)) hpow_d (one_div_nonneg.mpr hd.le)
    rw [Real.div_rpow (mul_nonneg h2β_nonneg (Real.rpow_nonneg hT'_pos.le _))
        (Real.rpow_nonneg hcE.le _),
      Real.mul_rpow h2β_nonneg (Real.rpow_nonneg hT'_pos.le _),
      ← Real.rpow_mul hT'_pos.le,
      ← Real.rpow_mul hcE.le, ← Real.rpow_mul hN_pos_real.le] at hpow_inv
    have hd1 : (d + 1) * (1 / d) = 1 + 1 / d := by
      calc (d + 1) * (1 / d) = d * (1 / d) + 1 * (1 / d) := add_mul d 1 (1 / d)
        _ = 1 + 1 / d := by rw [mul_one_div_cancel hd.ne', one_mul]
    have hd2 : (2 * (1 - α)) * (1 / d) = 2 * (1 - α) / d := mul_one_div _ d
    have hd3 : d * (1 / d) = 1 := mul_one_div_cancel hd.ne'
    rwa [hd1, hd2, hd3, Real.rpow_one] at hpow_inv
  refine ⟨hcE_τ, hN_pos, hT'_pos, hT_le_T', ?_, ?_, ?_, ?_, hK5⟩
  · calc T' = (N : ℝ) * τ := rfl
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hτ_le_1 hN_pos_real.le
      _ = (N : ℝ) := mul_one _
  · calc 4 * μ * T' = (N : ℝ) * (4 * μ * τ) := by dsimp [T']; ring
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h4μτ hN_pos_real.le
      _ = (N : ℝ) := mul_one _
  · calc M * T' / δ = (N : ℝ) * (M * τ / δ) := by dsimp [T']; ring
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hδ).mpr hMτ) hN_pos_real.le
      _ = (N : ℝ) := mul_one _
  · have h4 : cE ^ (1 / α) * T' / δ ^ (1 / α) =
        (N : ℝ) * ((cE * τ ^ α / δ) ^ (1 / α)) := by
      dsimp [T']
      rw [Real.div_rpow (mul_nonneg hcE.le (Real.rpow_nonneg hτ_pos.le α)) hδ.le,
        Real.mul_rpow hcE.le (Real.rpow_nonneg hτ_pos.le α),
        ← Real.rpow_mul hτ_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      ring
    have h4_le : (cE * τ ^ α / δ) ^ (1 / α) ≤ 1 := by
      refine Real.rpow_le_one (div_nonneg (mul_nonneg hcE.le (Real.rpow_nonneg hτ_pos.le α)) hδ.le)
        ?_ (one_div_nonneg.mpr hα.le)
      rw [hcE_τ, div_le_one hδ]
      have hdiv_m : ε / m ≤ ε := div_le_self hε_pos.le hm
      exact hdiv_m.trans hε_δ
    rw [h4]
    calc (N : ℝ) * ((cE * τ ^ α / δ) ^ (1 / α)) ≤ (N : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h4_le hN_pos_real.le
      _ = (N : ℝ) := mul_one _

private lemma gradientDescent_basic_complexity_aux {f : H → ℝ} {μ α β δ m : ℝ}
    (hm : 1 ≤ m) (h : StrongConvexGradientAssumptions f μ α β δ) (u₀ : H)
    {M : ℝ} (hM : 0 < M)
    (hgrad : ∀ t ≥ 0,
      ‖gradient f (gradientFlowTraj h.mu_pos h.strongConvexOn h.contDiff u₀ t)‖ ≤ M) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
      let τ := m ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹ * ε ^ (1 / α)
      let N := ⌈m ^ (1 / α) * μ ^ (-1 - 1 / α) * β ^ (1 / α) * M *
        Real.log (2 * ‖u₀ - u_star‖ / ε) * ε ^ (-(1 / α))⌉₊
      ∃ k ≤ N, ‖gradientDescentIterate f τ u₀ k - u_star‖ ≤ (1 / m + 1 / 2) * ε := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
  let u := gradientFlowTraj h.mu_pos h.strongConvexOn h.contDiff u₀
  have hu : IsGradientFlowSolution f u₀ u :=
    gradientFlowTraj_isSolution h.mu_pos h.strongConvexOn h.contDiff u₀
  rcases eq_or_ne u₀ u_star with rfl | hne
  · refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
    dsimp only
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [gradientDescentIterate_zero, sub_self, norm_zero]
    exact mul_nonneg (by positivity) hε.1.le
  · let R := ‖u₀ - u_star‖
    have hR : 0 < R := norm_sub_pos_iff.mpr hne
    obtain ⟨ε₀, hε₀, hsmall⟩ := exists_small_eps_basic_stepCond
      hm h.mu_pos h.alpha_pos h.beta_pos h.delta_pos hM hR
    refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    dsimp only
    obtain ⟨hcE_τ, hN_pos, hT'_pos, hT_le_T', hstepCond⟩ := hsmall ε hε
    let τ := m ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹ * ε ^ (1 / α)
    let T := (1 / μ) * Real.log (2 * R / ε)
    let N := ⌈m ^ (1 / α) * μ ^ (-1 - 1 / α) * β ^ (1 / α) * M *
      Real.log (2 * R / ε) * ε ^ (-(1 / α))⌉₊
    have hτ_pos : 0 < τ := mul_pos (mul_pos (mul_pos (mul_pos
      (Real.rpow_pos_of_pos hm_pos _) (Real.rpow_pos_of_pos h.mu_pos _))
      (Real.rpow_pos_of_pos h.beta_pos _)) (inv_pos.mpr hM)) (Real.rpow_pos_of_pos hε.1 _)
    have hT_div_τ : T / τ =
        m ^ (1 / α) * μ ^ (-1 - 1 / α) * β ^ (1 / α) * M *
          Real.log (2 * R / ε) * ε ^ (-(1 / α)) := by
      dsimp [T, τ]
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg h.beta_pos.le,
        Real.rpow_neg hε.1.le]
      have hμ_exp : μ ^ (-1 - 1 / α) = μ⁻¹ * (μ ^ (1 / α))⁻¹ := by
        have h1 : (-1 : ℝ) - 1 / α = (-1 : ℝ) + -(1 / α) := sub_eq_add_neg _ _
        rw [h1, Real.rpow_add h.mu_pos, Real.rpow_neg_one, Real.rpow_neg h.mu_pos.le]
      rw [hμ_exp]
      field_simp [hm_pos.ne', h.mu_pos.ne', h.beta_pos.ne', hM.ne']
    have hN_eq : N = ⌈T / τ⌉₊ := by
      dsimp [N]; rw [hT_div_τ]
    let T' := (N : ℝ) * τ
    have hN_pos' : 0 < (N : ℝ) := by
      rw [hN_eq]; exact Nat.cast_pos.mpr hN_pos
    have hT'_div : T' / (N : ℝ) = τ := by
      dsimp [T']; exact mul_div_cancel_left₀ τ hN_pos'.ne'
    have hstepCond' : stepCountCondition μ α β δ M T' N := by
      dsimp [T']
      rw [hN_eq]
      exact hstepCond
    have hT'_pos' : 0 < T' := by
      dsimp [T']
      rw [hN_eq]
      exact hT'_pos
    have hdisc := forwardEuler_discretization_error h hu hM hgrad hT'_pos'.le hstepCond' le_rfl
    have hNT : τ * (N : ℝ) = T' := by dsimp [T']; ring
    rw [hT'_div, hNT] at hdisc
    have hdisc' : ‖gradientDescentIterate f τ u₀ N - u T'‖ ≤ (1 / m) * ε := by
      have h1 : discretizationConst μ α β M * τ ^ α = (1 / m) * ε := by
        rw [hcE_τ]; ring
      exact hdisc.trans_eq h1
    have hflow : ‖u T' - u_star‖ ≤ ε / 2 := by
      have hexp_le : Real.exp (-μ * T') ≤ ε / (2 * R) := by
        have h1 : Real.log (2 * R / ε) ≤ μ * T' := by
          have hmul := mul_le_mul_of_nonneg_left hT_le_T' h.mu_pos.le
          rw [← mul_assoc, mul_one_div_cancel h.mu_pos.ne', one_mul] at hmul
          dsimp [T']
          rw [hN_eq]
          exact hmul
        have h2 : Real.exp (-μ * T') ≤ Real.exp (-Real.log (2 * R / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos two_pos hR) hε.1), inv_div] at h2
        exact h2
      calc ‖u T' - u_star‖
          ≤ Real.exp (-μ * T') * R :=
            norm_gradientFlowTraj_sub_minimizer_le h.mu_pos h.strongConvexOn h.contDiff u₀
              hT'_pos'.le
        _ ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right hexp_le hR.le
        _ = ε / 2 := by field_simp [hR.ne']
    refine ⟨N, le_rfl, ?_⟩
    calc ‖gradientDescentIterate f τ u₀ N - u_star‖
        ≤ ‖gradientDescentIterate f τ u₀ N - u T'‖ + ‖u T' - u_star‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 / m) * ε + ε / 2 := add_le_add hdisc' hflow
      _ = (1 / m + 1 / 2) * ε := by ring

/-- **Corollary 1**:
Fixed-stepsize gradient descent iteration complexity without requiring initialization close to
`u*`. With the paper's exact stepsize
`τ = 2 ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹ * ε ^ (1 / α)` and iteration budget
`N = ⌈2 ^ (1 / α) * μ ^ (-1 - 1 / α) * β ^ (1 / α) * M *`
`log (2 * ‖u₀ - u*‖ / ε) * ε ^ (-(1 / α))⌉₊`,
fixed-stepsize gradient descent reaches `‖u_k - u*‖ ≤ ε` (`O(log(ε⁻¹) ε⁻¹/α)`). -/
theorem gradientDescent_basic_complexity {f : H → ℝ} {μ α β δ : ℝ}
    (h : StrongConvexGradientAssumptions f μ α β δ) (u₀ : H)
    {M : ℝ} (hM : 0 < M)
    (hgrad : ∀ t ≥ 0,
      ‖gradient f (gradientFlowTraj h.mu_pos h.strongConvexOn h.contDiff u₀ t)‖ ≤ M) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      let u_star := strongConvexMinimizer h.mu_pos h.strongConvexOn
      let τ := 2 ^ (-(1 / α)) * μ ^ (1 / α) * β ^ (-(1 / α)) * M⁻¹ * ε ^ (1 / α)
      let N := ⌈2 ^ (1 / α) * μ ^ (-1 - 1 / α) * β ^ (1 / α) * M *
        Real.log (2 * ‖u₀ - u_star‖ / ε) * ε ^ (-(1 / α))⌉₊
      ∃ k ≤ N, ‖gradientDescentIterate f τ u₀ k - u_star‖ ≤ ε := by
  obtain ⟨ε₀, hε₀, haux⟩ :=
    gradientDescent_basic_complexity_aux (m := 2) (by norm_num) h u₀ hM hgrad
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk, hle⟩ := haux ε hε
  exact ⟨k, hk, hle.trans_eq (by ring)⟩

end BasicComplexity

end Papers.arxiv_2505_03506
