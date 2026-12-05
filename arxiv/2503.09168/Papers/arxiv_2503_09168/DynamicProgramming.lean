module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Concatenation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Dynamic Programming Principle for Multiagent Plans

This module formalizes Section 4.6 (value function $V_T(\tau, \mu)$ and Theorem 4.3
`\label{thm:dpp}`) of Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_09168.HasClosedSolutionGraphOnSubintervals`,
  `hasClosedSolutionGraphOnSubintervals_closedBall_of_continuous`,
  `hasClosedSolutionGraphOnSubintervals_linearGrowth_closedBall`,
  `hasClosedSolutionGraphOnSubintervals_cmr_closedBall`,
  `hasClosedSolutionGraphOnSubintervals_const_closedBall`: closedness of the trajectory solution
  graph for continuous curves
  $\boldsymbol{\theta} \in C^0([a', b']; \mathscr{P}_2(\mathbb{R}^d))$ across all compact
  subintervals $[a', b'] \subseteq [a, c]$, and specializations to continuous-radius,
  linear-growth, CMR, and constant closed-ball velocity bounds.
- `Papers.arxiv_2503_09168.HasFiniteMomentSolutionsOnSubintervals`,
  `hasFiniteMomentSolutionsOnSubintervals_const_closedBall`: the Definition 2.1 standing
  second-moment assumption
  $\boldsymbol{S}_{[a',b']}(\mu') \subseteq \mathscr{P}_2(\Gamma_{[a',b']})$ across compact
  subintervals $[a', b'] \subseteq [a, c]$, and its verification for constant closed-ball velocity
  bounds.
- `Papers.arxiv_2503_09168.valueFunction`: the multiagent value function $V_T(\tau, \mu)$.
- `Papers.arxiv_2503_09168.dppStepCost`: the Dynamic Programming step functional
  $\ell_{\boldsymbol{\eta}}(s)$.
- `Papers.arxiv_2503_09168.thm_dpp`: Theorem 4.3.
- `Papers.arxiv_2503_09168.dppStepCost_monotone`,
  `Papers.arxiv_2503_09168.dppStepCost_const_iff_eq_totalCost`: monotonicity and optimality
  constancy characterization of Theorem 4.3.
- `Papers.arxiv_2503_09168.thm_dpp_const_closedBall`,
  `Papers.arxiv_2503_09168.nonvacuous_thm_dpp`: constant closed-ball specialization and concrete
  joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Closed Trajectory Graphs on Subintervals -/

/-- Closedness of the trajectory solution graph $S^{\boldsymbol{\theta}}_{[a', b']}$ in
$\mathbb{R}^d \times \Gamma_{[a', b']}$ for every continuous curve
$\boldsymbol{\theta} \in C^0([a', b']; \mathscr{P}_2(\mathbb{R}^d))$ across all compact
subintervals $[a', b'] \subseteq [a, c]$. -/
def HasClosedSolutionGraphOnSubintervals (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c),
    HasClosedSolutionGraph a' b' hab' (restrictDynamics ha hb' F)

theorem hasClosedSolutionGraphOnSubintervals_def (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasClosedSolutionGraphOnSubintervals a c F ↔
      ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c),
        HasClosedSolutionGraph a' b' hab' (restrictDynamics ha hb' F) := by
  rfl

@[simp] theorem hasClosedSolutionGraphOnSubintervals_iff (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasClosedSolutionGraphOnSubintervals a c F ↔
      ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c),
        HasClosedSolutionGraph a' b' hab' (restrictDynamics ha hb' F) := by
  rfl

theorem HasClosedSolutionGraphOnSubintervals.hasClosedSolutionGraph {a c : ℝ} {d : ℕ}
    {F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hF : HasClosedSolutionGraphOnSubintervals a c F) (hac : a ≤ c) :
    HasClosedSolutionGraph a c hac F := by
  simpa [restrictDynamics_id] using hF (le_refl a) hac (le_refl c)

theorem hasClosedSolutionGraphOnSubintervals_mono {a c a' b' : ℝ} (ha : a ≤ a')
    (hb' : b' ≤ c) {d : ℕ}
    {F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hF : HasClosedSolutionGraphOnSubintervals a c F) :
    HasClosedSolutionGraphOnSubintervals a' b' (restrictDynamics ha hb' F) := by
  intro a'' b'' ha'' hab'' hb''
  rw [restrictDynamics_restrictDynamics]
  exact hF (ha.trans ha'') hab'' (hb''.trans hb')

/-- Any constant closed-ball velocity bound $F \equiv \overline{B(0, R)}$ ($R \ge 0$) satisfies
`HasClosedSolutionGraphOnSubintervals` on every compact interval $[a, c]$. -/
theorem hasClosedSolutionGraphOnSubintervals_const_closedBall (a c : ℝ) {d : ℕ}
    {R : ℝ} (hR : 0 ≤ R) :
    HasClosedSolutionGraphOnSubintervals a c
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (_ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  intro a' b' ha hab' hb'
  rw [show restrictDynamics ha hb'
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (_ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
      fun _ _ _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R from by
    ext t x μ; simp]
  exact hasClosedSolutionGraph_const_closedBall a' b' hab' hR

/-- Any continuous nonnegative radius
$r : [a, c] \times \mathbb{R}^d \times \mathscr{P}_2(\mathbb{R}^d) \to [0, \infty)$ satisfies
`HasClosedSolutionGraphOnSubintervals` for $F(t, x, \theta) = \overline{B(0, r(t, x, \theta))}$. -/
theorem hasClosedSolutionGraphOnSubintervals_closedBall_of_continuous (a c : ℝ) {d : ℕ}
    {r : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hr_cont : Continuous (fun p : Set.Icc a c × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ r p.1 p.2.1 p.2.2))
    (hr_nn : ∀ t x θ, 0 ≤ r t x θ) :
    HasClosedSolutionGraphOnSubintervals a c
      (fun t x θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t x θ)) := by
  intro a' b' ha hab' hb'
  rw [show restrictDynamics ha hb'
      (fun t x θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t x θ)) =
      fun t x θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (r (intervalInclusion ha hb' t) x θ) from
    funext fun t ↦ restrictDynamics_def ha hb' _ t]
  have hr'_cont : Continuous (fun p : Set.Icc a' b' × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
        r (intervalInclusion ha hb' p.1) p.2.1 p.2.2) :=
    hr_cont.comp (((intervalInclusion ha hb').continuous.comp continuous_fst).prodMk continuous_snd)
  exact hasClosedSolutionGraph_closedBall_of_continuous a' b' hab' hr'_cont
    fun t x θ ↦ hr_nn _ x θ

/-- Any linear-growth closed-ball velocity bound
$F(t, x, \theta) = \overline{B(0, C (1 + \|x\| + (\int \|y\|^2\,\mathrm{d}\theta(y))^{1/2}))}$
($C \ge 0$) satisfies `HasClosedSolutionGraphOnSubintervals` on every compact interval $[a, c]$. -/
theorem hasClosedSolutionGraphOnSubintervals_linearGrowth_closedBall (a c : ℝ) {d : ℕ}
    {C : ℝ} (hC : 0 ≤ C) :
    HasClosedSolutionGraphOnSubintervals a c
      (fun (_ : Set.Icc a c) (x : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (C * (1 + ‖x‖ +
              (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
                ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)))) := by
  intro a' b' ha hab' hb'
  rw [show restrictDynamics ha hb'
      (fun (_ : Set.Icc a c) (x : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (C * (1 + ‖x‖ +
              (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
                ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)))) =
      (fun (_ : Set.Icc a' b') (x : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (C * (1 + ‖x‖ +
              (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
                ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)))) from by
    ext t x θ; rw [restrictDynamics_apply]]
  exact hasClosedSolutionGraph_linearGrowth_closedBall a' b' hab' hC

/-- The CMR closed-ball velocity bound
$F(t, x, \theta) = \overline{B(0, 1 + (\int \|y\|^2\,\mathrm{d}\theta(y))^{1/2})}$ satisfies
`HasClosedSolutionGraphOnSubintervals` on every compact interval $[a, c]$. -/
theorem hasClosedSolutionGraphOnSubintervals_cmr_closedBall (a c : ℝ) {d : ℕ} :
    HasClosedSolutionGraphOnSubintervals a c
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (1 + (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
              ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ))) := by
  intro a' b' ha hab' hb'
  rw [show restrictDynamics ha hb'
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (1 + (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
              ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ))) =
      (fun (_ : Set.Icc a' b') (_ : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (1 + (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
              ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ))) from by
    ext t x θ; rw [restrictDynamics_apply]]
  exact hasClosedSolutionGraph_cmr_closedBall a' b' hab'

/-! ## Finite-Moment Solutions on Subintervals -/

/-- The standing assumption of Definition 2.1 that every lifted
multiagent solution has finite second moment, i.e.,
$\boldsymbol{S}_{[a', b']}(\mu') \subseteq \mathscr{P}_2(\Gamma_{[a', b']})$ for every compact
subinterval $[a', b'] \subseteq [a, c]$ and $\mu' \in \mathscr{P}_2(\mathbb{R}^d)$. -/
def HasFiniteMomentSolutionsOnSubintervals (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η' : ProbabilityMeasure (PathSpace a' b' d)),
    η' ∈ liftedSolutions a' b' hab' (restrictDynamics ha hb' F) μ' →
      TauCeti.HasFiniteMoment 2 (η' : Measure (PathSpace a' b' d))

theorem hasFiniteMomentSolutionsOnSubintervals_def (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentSolutionsOnSubintervals a c F ↔
      ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
        (μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
        (η' : ProbabilityMeasure (PathSpace a' b' d)),
        η' ∈ liftedSolutions a' b' hab' (restrictDynamics ha hb' F) μ' →
          TauCeti.HasFiniteMoment 2 (η' : Measure (PathSpace a' b' d)) := by
  rfl

theorem hasFiniteMomentSolutionsOnSubintervals_iff (a c : ℝ) {d : ℕ}
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentSolutionsOnSubintervals a c F ↔
      ∀ ⦃a' b' : ℝ⦄ (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
        (μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
        (η' : ProbabilityMeasure (PathSpace a' b' d)),
        η' ∈ liftedSolutions a' b' hab' (restrictDynamics ha hb' F) μ' →
          TauCeti.HasFiniteMoment 2 (η' : Measure (PathSpace a' b' d)) := by
  rfl

theorem hasFiniteMomentSolutionsOnSubintervals_mono {a c a' b' : ℝ} (ha : a ≤ a')
    (hb' : b' ≤ c) {d : ℕ}
    {F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hF : HasFiniteMomentSolutionsOnSubintervals a c F) :
    HasFiniteMomentSolutionsOnSubintervals a' b' (restrictDynamics ha hb' F) := by
  intro a'' b'' ha'' hab'' hb'' μ'' η'' hη''
  rw [restrictDynamics_restrictDynamics] at hη''
  exact hF (ha.trans ha'') hab'' (hb''.trans hb') μ'' η'' hη''

private theorem norm_le_norm_initial_add_of_mem_trajectorySolutions_const_closedBall
    {a b : ℝ} {hab : a ≤ b} {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {γ : PathSpace a b d}
    (hγ : γ ∈ trajectorySolutions a b hab
      (fun _ _ _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) θ x) :
    ‖γ‖ ≤ ‖γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖ + R * (b - a) := by
  rcases (mem_trajectorySolutions_iff a b hab _ θ x γ).mp hγ with ⟨hAC, _, hF⟩
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hsub : Set.uIcc a (t : ℝ) ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact Set.left_mem_Icc.mpr hab)
      (by rw [Set.uIcc_of_le hab]; exact t.2)
  have hFTC := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [extendCurve_of_mem a b hab γ (Set.left_mem_Icc.mpr hab), extendCurve_coe] at hFTC
  have hint : IntervalIntegrable (deriv (extendCurve a b hab γ)) volume a (t : ℝ) :=
    (hAC.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
  have hae_ab : ∀ᵐ s ∂volume.restrict (Set.Icc a b), s ∈ Set.Ioo a b := by
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with s hs hmem
    exact hs.mpr hmem
  have hsub_Icc : Set.Ioc a (t : ℝ) ⊆ Set.Icc a b := fun s hs ↦
    ⟨hs.1.le, hs.2.trans t.2.2⟩
  have hae_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc a (t : ℝ)),
      ‖deriv (extendCurve a b hab γ) s‖ ≤ R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hF,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hae_ab] with s hsF hsIoo
    have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hsIoo
    rw [← derivEval_eq_deriv_of_mem_Ioo hab γ hsIoo]
    have hmem := hsF hsIcc
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hdiff_le : ‖γ t - γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖ ≤ R * (b - a) := by
    calc
      ‖γ t - γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖
        = ‖∫ s in a..(t : ℝ), deriv (extendCurve a b hab γ) s‖ := by rw [hFTC]
      _ ≤ ∫ s in a..(t : ℝ), ‖deriv (extendCurve a b hab γ) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ = ∫ s in Set.Ioc a (t : ℝ), ‖deriv (extendCurve a b hab γ) s‖ :=
          intervalIntegral.integral_of_le t.2.1
      _ ≤ ∫ _s in Set.Ioc a (t : ℝ), R :=
          setIntegral_mono_ae_restrict hint.norm.1 (integrableOn_const (by simp)) hae_Ioc
      _ = R * ((t : ℝ) - a) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le t.2.1, smul_eq_mul, mul_comm]
      _ ≤ R * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hR
  calc
    ‖γ t‖ = ‖γ ⟨a, Set.left_mem_Icc.mpr hab⟩ + (γ t - γ ⟨a, Set.left_mem_Icc.mpr hab⟩)‖ := by
        abel_nf
    _ ≤ ‖γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖ + ‖γ t - γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖ :=
        norm_add_le _ _
    _ ≤ ‖γ ⟨a, Set.left_mem_Icc.mpr hab⟩‖ + R * (b - a) :=
        add_le_add le_rfl hdiff_le

/-- Any constant closed-ball velocity bound $F \equiv \overline{B(0, R)}$ ($R \ge 0$) satisfies
`HasFiniteMomentSolutionsOnSubintervals` on every compact interval $[a, c]$. -/
theorem hasFiniteMomentSolutionsOnSubintervals_const_closedBall (a c : ℝ) {d : ℕ}
    {R : ℝ} (hR : 0 ≤ R) :
    HasFiniteMomentSolutionsOnSubintervals a c
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (_ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  intro a' b' ha hab' hb' μ' η' hη'
  rw [show restrictDynamics ha hb'
      (fun (_ : Set.Icc a c) (_ : EuclideanSpace ℝ (Fin d))
        (_ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
      fun _ _ _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R from
    funext fun t ↦ restrictDynamics_def ha hb' _ t] at hη'
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : PathSpace a' b' d)]
  have hfin := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη'
  have htraj := liftedSolutions_subset_ae hη' hfin
  let ta : Set.Icc a' b' := ⟨a', Set.left_mem_Icc.mpr hab'⟩
  let C : ℝ := R * (b' - a')
  have hC : 0 ≤ C := mul_nonneg hR (sub_nonneg.mpr hab')
  have hae : ∀ᵐ γ ∂(η' : Measure (PathSpace a' b' d)),
      edist (0 : PathSpace a' b' d) γ ^ (2 : ℝ≥0∞).toReal ≤
        2 * edist (0 : Euc d) (evalMap a' b' d ta γ) ^ (2 : ℝ≥0∞).toReal +
          ENNReal.ofReal (2 * C ^ 2) := by
    refine htraj.mono fun γ hγ ↦ ?_
    have hnorm := norm_le_norm_initial_add_of_mem_trajectorySolutions_const_closedBall hR hγ
    have hsq : ‖γ‖ ^ 2 ≤ 2 * ‖evalMap a' b' d ta γ‖ ^ 2 + 2 * C ^ 2 := by
      have hsq₁ : ‖γ‖ ^ 2 ≤ (‖γ ta‖ + C) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [evalMap_apply]
      nlinarith [sq_nonneg (‖γ ta‖ - C)]
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two, edist_dist, dist_zero_left,
      edist_dist, dist_zero_left, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc
      ENNReal.ofReal (‖γ‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖evalMap a' b' d ta γ‖ ^ 2 + 2 * C ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = 2 * ENNReal.ofReal (‖evalMap a' b' d ta γ‖ ^ 2) + ENNReal.ofReal (2 * C ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hmeas_eval : Measurable (fun γ : PathSpace a' b' d ↦
      edist (0 : Euc d) (evalMap a' b' d ta γ) ^ (2 : ℝ≥0∞).toReal) :=
    (measurable_edist_right.pow_const _).comp (measurable_evalMap a' b' d ta)
  have h_eval_fin :
      ∫⁻ γ : PathSpace a' b' d, edist (0 : Euc d) (evalMap a' b' d ta γ) ^ (2 : ℝ≥0∞).toReal
        ∂(η' : Measure (PathSpace a' b' d)) ≠ ∞ := by
    rw [← lintegral_map (measurable_edist_right.pow_const _) (measurable_evalMap a' b' d ta),
      ← evalPushforward_toMeasure, evalPushforward_initial_of_mem_liftedSolutions hη']
    exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : Euc d) ((μ' : ProbabilityMeasure (Euc d)) : Measure (Euc d))).mp μ'.hasFiniteMoment
  have h_rhs_ne_top :
      2 * (∫⁻ γ : PathSpace a' b' d,
          edist (0 : Euc d) (evalMap a' b' d ta γ) ^ (2 : ℝ≥0∞).toReal
            ∂(η' : Measure (PathSpace a' b' d))) +
        ENNReal.ofReal (2 * C ^ 2) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) h_eval_fin, ENNReal.ofReal_ne_top⟩
  refine ne_top_of_le_ne_top h_rhs_ne_top ((lintegral_mono_ae hae).trans_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_eval, lintegral_const,
    measure_univ, mul_one]

/-! ## Section 4.6: Value Function and Dynamic Programming Principle (Theorem 4.3) -/

/-- The value function
$V_T(\tau, \mu) := \inf_{\boldsymbol{\eta} \in \boldsymbol{S}_{[\tau, T]}(\mu)}
\mathscr{E}_{\psi,\phi}(\boldsymbol{\eta})$ of Section 4 (line 323). -/
noncomputable def valueFunction (τ T : ℝ) (hτT : τ ≤ T) {d : ℕ}
    (F : Set.Icc τ T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ η ∈ liftedSolutions τ T hτT F μ, totalCost τ T hτT ψ phi L G η

theorem valueFunction_def (τ T : ℝ) (hτT : τ ≤ T) {d : ℕ}
    (F : Set.Icc τ T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    valueFunction τ T hτT F ψ phi L G μ =
      ⨅ η ∈ liftedSolutions τ T hτT F μ, totalCost τ T hτT ψ phi L G η := by rfl

section DPP

variable {τ s s₁ s₂ T : ℝ} {d : ℕ}
  {F : Set.Icc τ T → EuclideanSpace ℝ (Fin d) →
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
  {ψ phi : ℝ → ℝ≥0∞}
  {L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
  {G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
  {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
  {η : ProbabilityMeasure (PathSpace τ T d)}

theorem valueFunction_le_totalCost (hτT : τ ≤ T) (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hη : η ∈ liftedSolutions τ T hτT F μ) :
    valueFunction τ T hτT F ψ phi L G μ ≤ totalCost τ T hτT ψ phi L G η :=
  biInf_le _ hη

/-- The Dynamic Programming step functional $\ell_{\boldsymbol{\eta}}(s) :=
\mathscr{L}_\psi(\boldsymbol{\eta}|_{[\tau, s]}) + V_T(s, {\mathsf{e}_s}_\sharp \boldsymbol{\eta})$
of Theorem 4.3 (`\label{thm:dpp}`, line 358). -/
noncomputable def dppStepCost (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (s : ℝ) (hτs : τ ≤ s) (hsT : s ≤ T)
    (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ) : ℝ≥0∞ :=
  runningCost τ s hτs ψ (restrictRunningCost (le_refl τ) hsT L)
    (restrictMeasure (le_refl τ) hsT η) +
  valueFunction s T hsT (restrictDynamics hτs (le_refl T) F) ψ phi
    (restrictRunningCost hτs (le_refl T) L) G (evalWasserstein hη ⟨s, hτs, hsT⟩)

theorem dppStepCost_def (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (s : ℝ) (hτs : τ ≤ s) (hsT : s ≤ T)
    (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ) :
    dppStepCost ψ phi L G s hτs hsT hη =
      runningCost τ s hτs ψ (restrictRunningCost (le_refl τ) hsT L)
        (restrictMeasure (le_refl τ) hsT η) +
      valueFunction s T hsT (restrictDynamics hτs (le_refl T) F) ψ phi
        (restrictRunningCost hτs (le_refl T) L) G (evalWasserstein hη ⟨s, hτs, hsT⟩) := by rfl

theorem dppStepCost_le_totalCost (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (hF : HasClosedSolutionGraphOnSubintervals τ T F)
    (s : ℝ) (hτs : τ ≤ s) (hsT : s ≤ T)
    (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace τ T d))) :
    dppStepCost ψ phi L G s hτs hsT hη ≤ totalCost τ T (hτs.trans hsT) ψ phi L G η := by
  have h_right :=
    restrictMeasure_right_mem_liftedSolutions hτs hsT (hF hτs hsT (le_refl T)) hη hη_fin
  have hV := valueFunction_le_totalCost hsT ψ phi (restrictRunningCost hτs (le_refl T) L) G h_right
  rw [dppStepCost_def, totalCost_def, runningCost_eq_add_restrictMeasure hτs hsT hψ hL η,
    finalCost_restrictMeasure_right hτs hsT hϕ hG η, add_assoc, ← totalCost_def]
  exact add_le_add_right hV _

theorem valueFunction_le_dppStepCost (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (hF : HasClosedSolutionGraphOnSubintervals τ T F)
    (s : ℝ) (hτs : τ ≤ s) (hsT : s ≤ T)
    (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace τ T d)))
    (hS₂_fin : ∀ η₂ ∈ liftedSolutions s T hsT (restrictDynamics hτs (le_refl T) F)
        (evalWasserstein hη ⟨s, hτs, hsT⟩),
      TauCeti.HasFiniteMoment 2 (η₂ : Measure (PathSpace s T d))) :
    valueFunction τ T (hτs.trans hsT) F ψ phi L G μ ≤ dppStepCost ψ phi L G s hτs hsT hη := by
  let S₂ := liftedSolutions s T hsT (restrictDynamics hτs (le_refl T) F)
    (evalWasserstein hη ⟨s, hτs, hsT⟩)
  have hS₂_nonempty : Nonempty S₂ :=
    ⟨⟨restrictMeasure hτs (le_refl T) η,
      restrictMeasure_right_mem_liftedSolutions hτs hsT (hF hτs hsT (le_refl T)) hη hη_fin⟩⟩
  rw [dppStepCost_def, valueFunction_def s T hsT]
  change valueFunction τ T (hτs.trans hsT) F ψ phi L G μ ≤
    _ + ⨅ η₂ ∈ S₂, totalCost s T hsT ψ phi (restrictRunningCost hτs (le_refl T) L) G η₂
  rw [iInf_subtype', ENNReal.add_iInf]
  refine le_iInf fun ⟨η₂, hη₂⟩ ↦ ?_
  let η₁ := restrictMeasure (le_refl τ) hsT η
  have hη₁ : η₁ ∈ liftedSolutions τ s hτs (restrictDynamics (le_refl τ) hsT F) μ :=
    restrictMeasure_left_mem_liftedSolutions hτs hsT (hF (le_refl τ) hτs hsT) hη hη_fin
  have hμs : evalPushforward τ s ⟨s, Set.right_mem_Icc.mpr hτs⟩ η₁ =
      ((evalWasserstein hη ⟨s, hτs, hsT⟩ : TauCeti.WassersteinSpace 2 _) : ProbabilityMeasure _) :=
    by rw [evalPushforward_restrictMeasure, evalWasserstein_toProbabilityMeasure]
  have hμ : evalPushforward τ s ⟨s, Set.right_mem_Icc.mpr hτs⟩ η₁ =
      evalPushforward s T ⟨s, Set.left_mem_Icc.mpr hsT⟩ η₂ :=
    hμs.trans (evalPushforward_initial_of_mem_liftedSolutions hη₂).symm
  refine (valueFunction_le_totalCost (hτs.trans hsT) ψ phi L G
    (concatMeasure_mem_liftedSolutions hτs hsT
      (hF.hasClosedSolutionGraph (hτs.trans hsT)) hη₁ hη₂ hμs
      (hasFiniteMoment_restrictMeasure (le_refl τ) hsT hη_fin) (hS₂_fin η₂ hη₂))).trans ?_
  rw [totalCost_def, runningCost_eq_add_restrictMeasure hτs hsT hψ hL,
    restrictMeasure_concatMeasure_left hτs hsT η₁ η₂,
    restrictMeasure_concatMeasure_right hτs hsT η₁ η₂ hμ,
    finalCost_concatMeasure hτs hsT hϕ hG η₁ η₂ hμ, add_assoc, ← totalCost_def]

/-- Theorem 4.3 (`\label{thm:dpp}`, Dynamic Programming Principle):
For $\tau \le s \le T$ and $\mu \in \mathscr{P}_2(\mathbb{R}^d)$,
$V_T(\tau, \mu) = \inf_{\boldsymbol{\eta} \in \boldsymbol{S}_{[\tau, T]}(\mu)}
\ell_{\boldsymbol{\eta}}(s)$. -/
theorem thm_dpp (hτs : τ ≤ s) (hsT : s ≤ T)
    (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (hF : HasClosedSolutionGraphOnSubintervals τ T F)
    (hS_fin : HasFiniteMomentSolutionsOnSubintervals τ T F)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    valueFunction τ T (hτs.trans hsT) F ψ phi L G μ =
      ⨅ (η : ProbabilityMeasure (PathSpace τ T d))
        (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ),
        dppStepCost ψ phi L G s hτs hsT hη := by
  refine le_antisymm (le_iInf₂ fun η hη ↦ ?_) ?_
  · have hη_fin := hS_fin (le_refl τ) (hτs.trans hsT) (le_refl T) μ η
      (by rwa [restrictDynamics_id])
    exact valueFunction_le_dppStepCost hψ hϕ hL hG hF s hτs hsT hη hη_fin
      (fun η₂ hη₂ ↦ hS_fin hτs hsT (le_refl T) _ η₂ hη₂)
  · rw [valueFunction_def]
    refine iInf₂_mono fun η hη ↦ ?_
    have hη_fin := hS_fin (le_refl τ) (hτs.trans hsT) (le_refl T) μ η
      (by rwa [restrictDynamics_id])
    exact dppStepCost_le_totalCost hψ hϕ hL hG hF s hτs hsT hη hη_fin

/-- Theorem 4.3 (`\label{thm:dpp}`, monotonicity of the Dynamic Programming step cost):
For any $\boldsymbol{\eta} \in \boldsymbol{S}_{[\tau, T]}(\mu)$, the map
$s \mapsto \ell_{\boldsymbol{\eta}}(s)$ is nondecreasing on $[\tau, T]$. -/
theorem dppStepCost_monotone (hτs₁ : τ ≤ s₁) (hs₁s₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T)
    (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (hF : HasClosedSolutionGraphOnSubintervals τ T F)
    (hS_fin : HasFiniteMomentSolutionsOnSubintervals τ T F)
    (hη : η ∈ liftedSolutions τ T (hτs₁.trans (hs₁s₂.trans hs₂T)) F μ) :
    dppStepCost ψ phi L G s₁ hτs₁ (hs₁s₂.trans hs₂T) hη ≤
      dppStepCost ψ phi L G s₂ (hτs₁.trans hs₁s₂) hs₂T hη := by
  have hs₁T : s₁ ≤ T := hs₁s₂.trans hs₂T
  have hτs₂ : τ ≤ s₂ := hτs₁.trans hs₁s₂
  have hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace τ T d)) :=
    hS_fin (le_refl τ) (hτs₁.trans hs₁T) (le_refl T) μ η (by rwa [restrictDynamics_id])
  let η' := restrictMeasure hτs₁ (le_refl T) η
  have hη' : η' ∈ liftedSolutions s₁ T hs₁T (restrictDynamics hτs₁ (le_refl T) F)
      (evalWasserstein hη ⟨s₁, hτs₁, hs₁T⟩) :=
    restrictMeasure_right_mem_liftedSolutions hτs₁ hs₁T (hF hτs₁ hs₁T (le_refl T)) hη hη_fin
  have h_step := valueFunction_le_dppStepCost hψ hϕ (hL.restrict hτs₁ (le_refl T)) hG
    (hasClosedSolutionGraphOnSubintervals_mono hτs₁ (le_refl T) hF) s₂ hs₁s₂ hs₂T hη'
    (hasFiniteMoment_restrictMeasure hτs₁ (le_refl T) hη_fin)
    (fun η₂ hη₂ ↦ hasFiniteMomentSolutionsOnSubintervals_mono hτs₁ (le_refl T) hS_fin
      hs₁s₂ hs₂T (le_refl T) _ η₂ hη₂)
  rw [dppStepCost_def] at h_step
  have h_add :
      runningCost τ s₂ hτs₂ ψ (restrictRunningCost (le_refl τ) hs₂T L)
        (restrictMeasure (le_refl τ) hs₂T η) =
      runningCost τ s₁ hτs₁ ψ (restrictRunningCost (le_refl τ) hs₁T L)
        (restrictMeasure (le_refl τ) hs₁T η) +
      runningCost s₁ s₂ hs₁s₂ ψ
        (restrictRunningCost (le_refl s₁) hs₂T (restrictRunningCost hτs₁ (le_refl T) L))
        (restrictMeasure (le_refl s₁) hs₂T η') := by
    rw [runningCost_eq_add_restrictMeasure hτs₁ hs₁s₂ hψ (hL.restrict (le_refl τ) hs₂T)
      (restrictMeasure (le_refl τ) hs₂T η)]
    simp only [restrictRunningCost_restrictRunningCost, restrictMeasure_restrictMeasure, η']
  have h_val :
      valueFunction s₂ T hs₂T
        (restrictDynamics hs₁s₂ (le_refl T) (restrictDynamics hτs₁ (le_refl T) F)) ψ phi
        (restrictRunningCost hs₁s₂ (le_refl T) (restrictRunningCost hτs₁ (le_refl T) L)) G
        (evalWasserstein hη' ⟨s₂, hs₁s₂, hs₂T⟩) =
      valueFunction s₂ T hs₂T (restrictDynamics hτs₂ (le_refl T) F) ψ phi
        (restrictRunningCost hτs₂ (le_refl T) L) G (evalWasserstein hη ⟨s₂, hτs₂, hs₂T⟩) := by
    simp only [restrictDynamics_restrictDynamics, restrictRunningCost_restrictRunningCost]
    congr 1; apply TauCeti.WassersteinSpace.ext
    rw [evalWasserstein_toProbabilityMeasure, evalWasserstein_toProbabilityMeasure,
      evalPushforward_restrictMeasure]
  rw [dppStepCost_def, dppStepCost_def, h_add, add_assoc, ← h_val]
  exact add_le_add_right h_step _

private theorem runningCost_self (a : ℝ) (ψ : ℝ → ℝ≥0∞)
    (L : Set.Icc a a → Euc d → Euc d → ProbabilityMeasure (Euc d) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a a d)) :
    runningCost a a (le_refl a) ψ L η = 0 := by rw [runningCost_def]; simp

private theorem finalCost_eq_of_evalPushforward_eq {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hϕ : IsAdmissibleWeight phi)
    (hG : IsAdmissibleFinalCost d G)
    (η₁ : ProbabilityMeasure (PathSpace a₁ b₁ d)) (η₂ : ProbabilityMeasure (PathSpace a₂ b₂ d))
    (hμ : evalPushforward a₁ b₁ ⟨b₁, Set.right_mem_Icc.mpr hab₁⟩ η₁ =
      evalPushforward a₂ b₂ ⟨b₂, Set.right_mem_Icc.mpr hab₂⟩ η₂) :
    finalCost a₁ b₁ hab₁ phi G η₁ = finalCost a₂ b₂ hab₂ phi G η₂ := by
  let tb₁ : Set.Icc a₁ b₁ := ⟨b₁, Set.right_mem_Icc.mpr hab₁⟩
  let tb₂ : Set.Icc a₂ b₂ := ⟨b₂, Set.right_mem_Icc.mpr hab₂⟩
  let f : Euc d → ℝ≥0∞ := fun y ↦
    phi (multiplicity a₂ b₂ tb₂ y η₂) * G (y, evalPushforward a₂ b₂ tb₂ η₂)
  have hf : Measurable f :=
    ((measurable_weight_multiplicity a₂ b₂ hϕ η₂).comp
      (measurable_const.prodMk measurable_id)).mul
      (hG.measurable.comp (measurable_id.prodMk measurable_const))
  have h1 : finalCost a₁ b₁ hab₁ phi G η₁ =
      ∫⁻ y, f y ∂((evalPushforward a₁ b₁ tb₁ η₁ : ProbabilityMeasure _) : Measure _) := by
    rw [finalCost_def, evalPushforward_toMeasure,
      lintegral_map hf (measurable_evalMap a₁ b₁ d tb₁)]
    exact lintegral_congr fun _ ↦ by
      simp [f, multiplicity_def, multiplicityENNReal_def, hμ, tb₁, tb₂]
  have h2 : finalCost a₂ b₂ hab₂ phi G η₂ =
      ∫⁻ y, f y ∂((evalPushforward a₂ b₂ tb₂ η₂ : ProbabilityMeasure _) : Measure _) := by
    rw [finalCost_def, evalPushforward_toMeasure,
      lintegral_map hf (measurable_evalMap a₂ b₂ d tb₂)]
    exact lintegral_congr fun _ ↦ by simp [f, tb₂]
  rw [h1, h2, hμ]

@[simp]
theorem dppStepCost_initial (hτT : τ ≤ T) (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hη : η ∈ liftedSolutions τ T hτT F μ) :
    dppStepCost ψ phi L G τ (le_refl τ) hτT hη = valueFunction τ T hτT F ψ phi L G μ := by
  rw [dppStepCost_def, runningCost_self, zero_add, restrictDynamics_id,
    restrictRunningCost_id, evalWasserstein_initial hη]

@[simp]
theorem dppStepCost_terminal (hτT : τ ≤ T) (hϕ : IsAdmissibleWeight phi)
    (L : Set.Icc τ T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hG : IsAdmissibleFinalCost d G) (hη : η ∈ liftedSolutions τ T hτT F μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace τ T d))) :
    dppStepCost ψ phi L G T hτT (le_refl T) hη = totalCost τ T hτT ψ phi L G η := by
  rw [dppStepCost_def, restrictRunningCost_id, restrictMeasure_id, totalCost_def]
  congr 1; refine le_antisymm ?_ ?_
  · refine (valueFunction_le_totalCost (le_refl T) ψ phi _ G
      (restrictMeasure_right_mem_liftedSolutions_self hτT hη hη_fin)).trans ?_
    rw [totalCost_def, runningCost_self, zero_add,
      ← finalCost_restrictMeasure_right hτT (le_refl T) hϕ hG η]
  · rw [valueFunction_def]; refine le_iInf₂ fun η' hη' ↦ ?_
    rw [totalCost_def, runningCost_self, zero_add]
    have hμ : evalPushforward τ T ⟨T, Set.right_mem_Icc.mpr hτT⟩ η =
        evalPushforward T T ⟨T, Set.right_mem_Icc.mpr (le_refl T)⟩ η' := by
      have hinit := evalPushforward_initial_of_mem_liftedSolutions hη'
      rw [evalWasserstein_toProbabilityMeasure] at hinit; exact hinit.symm
    exact (finalCost_eq_of_evalPushforward_eq hτT (le_refl T) hϕ hG η η' hμ).le

/-- Theorem 4.3 (`\label{thm:dpp}`, optimality characterization via constancy of the Dynamic
Programming step cost): For any $\boldsymbol{\eta} \in \boldsymbol{S}_{[\tau, T]}(\mu)$, the map
$s \mapsto \ell_{\boldsymbol{\eta}}(s)$ is constant on $[\tau, T]$ if and only if
$V_T(\tau, \mu) = \mathscr{E}_{\psi,\phi}(\boldsymbol{\eta})$. -/
theorem dppStepCost_const_iff_eq_totalCost (hτT : τ ≤ T)
    (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (hF : HasClosedSolutionGraphOnSubintervals τ T F)
    (hS_fin : HasFiniteMomentSolutionsOnSubintervals τ T F)
    (hη : η ∈ liftedSolutions τ T hτT F μ) :
    (∀ (s₁ s₂ : ℝ) (hτs₁ : τ ≤ s₁) (hs₁T : s₁ ≤ T) (hτs₂ : τ ≤ s₂) (hs₂T : s₂ ≤ T),
      dppStepCost ψ phi L G s₁ hτs₁ hs₁T hη = dppStepCost ψ phi L G s₂ hτs₂ hs₂T hη) ↔
    valueFunction τ T hτT F ψ phi L G μ = totalCost τ T hτT ψ phi L G η := by
  have hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace τ T d)) :=
    hS_fin (le_refl τ) hτT (le_refl T) μ η (by rwa [restrictDynamics_id])
  refine ⟨fun hconst ↦ ?_, fun h_opt s₁ s₂ hτs₁ hs₁T hτs₂ hs₂T ↦ ?_⟩
  · have h := hconst τ T (le_refl τ) hτT hτT (le_refl T)
    rwa [dppStepCost_initial hτT ψ phi L G hη,
      dppStepCost_terminal hτT hϕ L hG hη hη_fin] at h
  · have h_eq : ∀ (s : ℝ) (hτs : τ ≤ s) (hsT : s ≤ T),
        dppStepCost ψ phi L G s hτs hsT hη = valueFunction τ T hτT F ψ phi L G μ := fun s hτs hsT ↦
      le_antisymm
        (h_opt.symm ▸ dppStepCost_le_totalCost hψ hϕ hL hG hF s hτs hsT hη hη_fin)
        (valueFunction_le_dppStepCost hψ hϕ hL hG hF s hτs hsT hη hη_fin
          (fun η₂ hη₂ ↦ hS_fin hτs hsT (le_refl T) _ η₂ hη₂))
    rw [h_eq s₁ hτs₁ hs₁T, h_eq s₂ hτs₂ hs₂T]

/-- Specialization of Theorem 4.3 to constant closed-ball velocity
constraints $F \equiv \overline{B(0, R)}$ ($R \ge 0$). -/
theorem thm_dpp_const_closedBall (hτs : τ ≤ s) (hsT : s ≤ T) {R : ℝ} (hR : 0 ≤ R)
    (hψ : IsAdmissibleWeight ψ) (hϕ : IsAdmissibleWeight phi)
    (hL : IsAdmissibleRunningCost τ T d L) (hG : IsAdmissibleFinalCost d G)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    let F : Set.Icc τ T → EuclideanSpace ℝ (Fin d) →
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) →
        Set (EuclideanSpace ℝ (Fin d)) :=
      fun _ _ _ ↦ Metric.closedBall 0 R
    valueFunction τ T (hτs.trans hsT) F ψ phi L G μ =
      ⨅ (η : ProbabilityMeasure (PathSpace τ T d))
        (hη : η ∈ liftedSolutions τ T (hτs.trans hsT) F μ),
        dppStepCost ψ phi L G s hτs hsT hη :=
  thm_dpp hτs hsT hψ hϕ hL hG (hasClosedSolutionGraphOnSubintervals_const_closedBall τ T hR)
    (hasFiniteMomentSolutionsOnSubintervals_const_closedBall τ T hR) μ

end DPP

/-- Concrete joint non-vacuity witness for Theorem 4.3 (`thm_dpp`, `thm_dpp_const_closedBall`,
and `dppStepCost_monotone`) on $[0, 2]$ with intermediate time $s = 1$, dimension $d = 1$,
constant closed-ball velocity constraint $F \equiv \overline{B(0, 1)}$, aggregation weights
$\psi(s) = \phi(s) = (2 - s)_+$, running cost $L(t, x, z, \nu) = \|z\|$, terminal cost
$G(x, \nu) = 1 + \|x\|$, and initial distribution
$\mu = \delta_0 \in \mathscr{P}_2(\mathbb{R}^1)$. -/
theorem nonvacuous_thm_dpp :
    ∃ (ψ phi : ℝ → ℝ≥0∞)
      (L : Set.Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞)
      (G : EuclideanSpace ℝ (Fin 1) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞)
      (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
      (η : ProbabilityMeasure (PathSpace 0 2 1)),
      let F : Set.Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 1) →
          TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) →
          Set (EuclideanSpace ℝ (Fin 1)) :=
        fun _ _ _ ↦ Metric.closedBall 0 1
      IsAdmissibleWeight ψ ∧ IsAdmissibleWeight phi ∧
      IsAdmissibleRunningCost 0 2 1 L ∧ IsAdmissibleFinalCost 1 G ∧
      HasClosedSolutionGraphOnSubintervals 0 2 F ∧
      HasFiniteMomentSolutionsOnSubintervals 0 2 F ∧
      η ∈ liftedSolutions 0 2 zero_le_two F μ ∧
      valueFunction 0 2 zero_le_two F ψ phi L G μ < ⊤ ∧
      valueFunction 0 2 zero_le_two F ψ phi L G μ =
        ⨅ (η' : ProbabilityMeasure (PathSpace 0 2 1))
          (hη' : η' ∈ liftedSolutions 0 2 zero_le_two F μ),
          dppStepCost ψ phi L G 1 zero_le_one one_le_two hη' ∧
      ∀ hη : η ∈ liftedSolutions 0 2 zero_le_two F μ,
        dppStepCost ψ phi L G 0 (le_refl 0) zero_le_two hη ≤
          dppStepCost ψ phi L G 1 zero_le_one one_le_two hη := by
  let F : Set.Icc (0 : ℝ) 2 → Euc 1 →
      TauCeti.WassersteinSpace 2 (Euc 1) → Set (Euc 1) :=
    fun _ _ _ ↦ Metric.closedBall 0 1
  let ψ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (2 - s)
  have hψ : IsAdmissibleWeight ψ :=
    ⟨((ENNReal.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).lowerSemicontinuous).lowerSemicontinuousOn _,
      fun _ _ _ _ hle ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left hle 2)⟩
  let L : Set.Icc (0 : ℝ) 2 → Euc 1 → Euc 1 → ProbabilityMeasure (Euc 1) → ℝ≥0∞ :=
    fun _ _ z _ ↦ ENNReal.ofReal ‖z‖
  have hL : IsAdmissibleRunningCost 0 2 1 L :=
    { measurable := ENNReal.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      ae_seq_lsc := Filter.Eventually.of_forall fun _ _ ↦
        LowerSemicontinuous.isSeqLowerSemicontinuous ((ENNReal.continuous_ofReal.comp
          (continuous_norm.comp (continuous_fst.comp continuous_snd))).lowerSemicontinuous)
      aemeasurable_time := fun _ _ _ ↦ measurable_const.aemeasurable
      convex_velocity := fun _ _ _ ↦ isConvexENNReal_iff.mpr fun z₁ z₂ a b ha hb _ ↦ by
        dsimp only [L]; rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (norm_nonneg z₁)) (mul_nonneg hb (norm_nonneg z₂))]
        exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans_eq
          (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) }
  let G : Euc 1 × ProbabilityMeasure (Euc 1) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 + ‖p.1‖)
  have hG : IsAdmissibleFinalCost 1 G :=
    ⟨ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.add (continuous_norm.measurable.comp measurable_fst)),
      LowerSemicontinuous.isSeqLowerSemicontinuous ((ENNReal.continuous_ofReal.comp
        (continuous_const.add (continuous_norm.comp continuous_fst))).lowerSemicontinuous)⟩
  let μ : TauCeti.WassersteinSpace 2 (Euc 1) :=
    TauCeti.WassersteinSpace.mk (diracProba 0) (TauCeti.hasFiniteMoment_dirac 2 0)
  let η : ProbabilityMeasure (PathSpace 0 2 1) := diracProba 0
  have hF : HasClosedSolutionGraphOnSubintervals 0 2 F :=
    hasClosedSolutionGraphOnSubintervals_const_closedBall 0 2 zero_le_one
  have hS_fin : HasFiniteMomentSolutionsOnSubintervals 0 2 F :=
    hasFiniteMomentSolutionsOnSubintervals_const_closedBall 0 2 zero_le_one
  have h_ext0 : extendCurve 0 2 zero_le_two (0 : PathSpace 0 2 1) = fun _ ↦ 0 := by
    funext t; exact extendCurve_def 0 2 zero_le_two 0 t
  have h_ac0 : AbsolutelyContinuousOnInterval
      (extendCurve 0 2 zero_le_two (0 : PathSpace 0 2 1)) 0 2 := by
    rw [absolutelyContinuousOnInterval_iff]; intro ε hε
    refine ⟨1, zero_lt_one, fun E _ _ ↦ ?_⟩; simpa [h_ext0] using hε
  have h_deriv0 : ∀ t : Set.Icc (0 : ℝ) 2,
      derivEval 0 2 zero_le_two t (0 : PathSpace 0 2 1) = 0 := fun t ↦
    derivEval_eq_of_hasDerivWithinAt zero_lt_two t 0
      (by rw [h_ext0]; exact hasDerivWithinAt_const _ _ _)
  have h_ep0 : ∀ t : Set.Icc (0 : ℝ) 2, evalPushforward 0 2 t η = diracProba 0 := fun t ↦ by
    apply ProbabilityMeasure.toMeasure_injective; rw [evalPushforward_toMeasure]
    exact (Measure.map_dirac (f := evalMap 0 2 1 t) (0 : PathSpace 0 2 1)).trans
      (by rw [evalMap_apply, ContinuousMap.zero_apply]; rfl)
  have h0_ae : ∀ᵐ γ ∂(η : Measure (PathSpace 0 2 1)), γ = (0 : PathSpace 0 2 1) := by
    rw [ae_iff]; change Measure.dirac (0 : PathSpace 0 2 1) {(0 : PathSpace 0 2 1)}ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  have hη : η ∈ liftedSolutions 0 2 zero_le_two F μ := by
    rw [mem_liftedSolutions_iff_ae_of_isClosed (hF.hasClosedSolutionGraph zero_le_two)
      μ η (TauCeti.hasFiniteMoment_dirac 2 0)]
    refine ⟨fun t ↦ by rw [h_ep0 t]; exact TauCeti.hasFiniteMoment_dirac 2 0,
      by rw [h_ep0]; exact (TauCeti.WassersteinSpace.coe_mk (diracProba 0) _).symm, ?_⟩
    refine h0_ae.mono fun γ hγ ↦ ?_; subst hγ; rw [mem_trajectorySolutions_iff]
    exact ⟨h_ac0, rfl, Filter.Eventually.of_forall fun t ht ↦ by
      rw [h_deriv0 ⟨t, ht⟩]; simp [F, Metric.mem_closedBall]⟩
  have h_run0 : runningCost 0 2 zero_le_two ψ L η = 0 := by
    rw [runningCost_def, lintegral_congr_ae (g := fun _ ↦ 0)
      (h0_ae.mono fun γ hγ ↦ by subst hγ; simp [h_deriv0, L]), lintegral_zero]
  have h_fin_lt : finalCost 0 2 zero_le_two ψ G η < ⊤ := by
    rw [finalCost_def]
    refine (lintegral_mono_ae (g := fun _ ↦ (2 : ℝ≥0∞))
      (h0_ae.mono fun γ hγ ↦ ?_)).trans_lt ?_
    · subst hγ
      calc ψ (multiplicity 0 2 ⟨2, Set.right_mem_Icc.mpr zero_le_two⟩ 0 η) *
            G (0, evalPushforward 0 2 ⟨2, Set.right_mem_Icc.mpr zero_le_two⟩ η)
          ≤ ENNReal.ofReal 2 * ENNReal.ofReal 1 := by
            refine mul_le_mul'
              (ENNReal.ofReal_le_ofReal (sub_le_self 2 (multiplicity_nonneg 0 2 _ _ η))) ?_
            simp [G]
        _ = 2 := by norm_num
    · simp
  refine ⟨ψ, ψ, L, G, μ, η, hψ, hψ, hL, hG, hF, hS_fin, hη, ?_,
    thm_dpp zero_le_one one_le_two hψ hψ hL hG hF hS_fin μ,
    fun hη' ↦ dppStepCost_monotone (le_refl 0) zero_le_one one_le_two hψ hψ hL hG hF hS_fin hη'⟩
  refine (valueFunction_le_totalCost zero_le_two ψ ψ L G hη).trans_lt ?_
  rw [totalCost_def, h_run0, zero_add]
  exact h_fin_lt

end Papers.arxiv_2503_09168

end
