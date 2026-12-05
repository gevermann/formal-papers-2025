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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Preliminaries, Multiagent Dynamics, Multiplicity, and Cost Functional

This module formalizes Section 2 ("Preliminaries and settings", Definitions 2.1–2.3) of Mauro
Bonafini, Giulia Cavagnari, and Antonio Marigonda, *"Optimal control for multiagent systems with
simultaneous aggregation"* (`arXiv:2503.09168v1`).

## Main declarations

- `Papers.arxiv_2503_09168.PathSpace`: the space $\Gamma_I = C^0(I; \mathbb{R}^d)$ of continuous
  curves on $I = [a, b]$ with the uniform norm.
- `Papers.arxiv_2503_09168.evalMap`: the evaluation map
  $\mathsf{e}_t : \Gamma_I \to \mathbb{R}^d$, $\gamma \mapsto \gamma(t)$.
- `Papers.arxiv_2503_09168.derivEval`, `measurable_derivEval`: the Borel measurable derivative
  evaluation map $\dot{\mathsf{e}}_t : \Gamma_I \to \mathbb{R}^d$, returning $\dot{\gamma}(t)$ when
  $\gamma$ is differentiable at $t$ within $I$ and $0$ otherwise.
- `Papers.arxiv_2503_09168.trajectorySolutions`: the set-valued map
  $S^{\boldsymbol{\theta}}_I(x)$ of Definition 2.1.
- `Papers.arxiv_2503_09168.liftedSolutions`, `liftedSolutions_subset_ae`,
  `HasClosedSolutionGraph`, `hasFiniteMoment_evalPushforward_of_hasFiniteMoment`,
  `continuous_evalPushforward_wasserstein_of_hasFiniteMoment`,
  `mem_liftedSolutions_iff_ae_of_isClosed`: the set-valued map
  $\boldsymbol{S}_I(\mu)$ of Definition 2.1 defined via measure support,
  the continuity of $t \mapsto {\mathsf{e}_t}_\sharp \boldsymbol{\eta}$ in
  $\mathscr{P}_2(\mathbb{R}^d)$ for $\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_I)$, and the
  a.e. characterization when the trajectory graph is closed on continuous curves.
- `Papers.arxiv_2503_09168.hasClosedSolutionGraph_closedBall_of_continuous`,
  `hasClosedSolutionGraph_linearGrowth_closedBall`, `hasClosedSolutionGraph_cmr_closedBall`,
  `hasClosedSolutionGraph_const_closedBall`: closed solution graph criteria for continuous-radius,
  linear-growth, CMR, and constant closed-ball velocity bounds.
- `Papers.arxiv_2503_09168.multiplicityENNReal`, `multiplicity`: the time-localized multiplicity
  $\mathrm{Mul}_{\boldsymbol{\eta}}(t, y) = \boldsymbol{\eta}(\mathsf{e}_t^{-1}(\{y\})) =
  ({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\})$ of Definition 2.2.
- `Papers.arxiv_2503_09168.IsSeqLowerSemicontinuous.lowerSemicontinuous`: topological lower
  semicontinuity from sequential lower semicontinuity on first-countable spaces.
- `Papers.arxiv_2503_09168.runningCost`, `finalCost`, `totalCost`: the cost functionals
  $\mathscr{L}_\psi(\boldsymbol{\eta})$, $\mathscr{G}_\phi(\boldsymbol{\eta})$, and
  $\mathscr{E}_{\psi,\phi}(\boldsymbol{\eta})$ of Definition 2.3.
- `Papers.arxiv_2503_09168.IsOptimalMultiagentPlan`: the variational problem (P).
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

/-! ## Section 2: Path Space and Evaluation Maps -/

/-- Euclidean state space $\mathbb{R}^d$ endowed with the Euclidean $L^2$ norm. -/
abbrev EuclideanState (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The compact time interval $I = [a, b] \subseteq \mathbb{R}$. -/
abbrev TimeInterval (a b : ℝ) : Type :=
  Set.Icc a b

/-- The space of continuous curves $\Gamma_I := C^0(I; \mathbb{R}^d)$ on $I = [a, b]$ endowed with
the uniform norm. -/
abbrev PathSpace (a b : ℝ) (d : ℕ) : Type :=
  C(Set.Icc a b, EuclideanSpace ℝ (Fin d))

/-- Canonical extension of a curve $\gamma \in \Gamma_{[a,b]}$ to $\mathbb{R}$ by clamping outside
$[a, b]$ via `Set.projIcc`. -/
noncomputable def extendCurve (a b : ℝ) (hab : a ≤ b) {d : ℕ} (γ : PathSpace a b d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  γ (Set.projIcc a b hab t)

theorem extendCurve_def (a b : ℝ) (hab : a ≤ b) {d : ℕ} (γ : PathSpace a b d) (t : ℝ) :
    extendCurve a b hab γ t = γ (Set.projIcc a b hab t) := by
  rfl

theorem extendCurve_coe (a b : ℝ) (hab : a ≤ b) {d : ℕ} (γ : PathSpace a b d)
    (t : Set.Icc a b) :
    extendCurve a b hab γ (t : ℝ) = γ t := by
  simp [extendCurve]

@[simp]
theorem extendCurve_of_mem (a b : ℝ) (hab : a ≤ b) {d : ℕ} (γ : PathSpace a b d)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    extendCurve a b hab γ t = γ ⟨t, ht⟩ := by
  simp [extendCurve, Set.projIcc_of_mem hab ht]

theorem continuous_extendCurve (a b : ℝ) (hab : a ≤ b) {d : ℕ} (γ : PathSpace a b d) :
    Continuous (extendCurve a b hab γ) :=
  γ.continuous.comp continuous_projIcc

/-- The evaluation map $\mathsf{e}_t : \Gamma_I \to \mathbb{R}^d$, $\gamma \mapsto \gamma(t)$
at time $t \in I = [a, b]$. -/
def evalMap (a b : ℝ) (d : ℕ) (t : Set.Icc a b) (γ : PathSpace a b d) :
    EuclideanSpace ℝ (Fin d) :=
  γ t

theorem evalMap_def (a b : ℝ) (d : ℕ) (t : Set.Icc a b) (γ : PathSpace a b d) :
    evalMap a b d t γ = γ t := by
  rfl

@[simp]
theorem evalMap_apply (a b : ℝ) (d : ℕ) (t : Set.Icc a b) (γ : PathSpace a b d) :
    evalMap a b d t γ = γ t := by
  rfl

/-- The evaluation map $\mathsf{e}_t : \Gamma_I \to \mathbb{R}^d$ as a continuous linear map. -/
noncomputable def evalCLM (a b : ℝ) (d : ℕ) (t : Set.Icc a b) :
    PathSpace a b d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousMap.evalCLM ℝ t

@[simp]
theorem evalCLM_apply (a b : ℝ) (d : ℕ) (t : Set.Icc a b) (γ : PathSpace a b d) :
    evalCLM a b d t γ = evalMap a b d t γ := by
  rfl

theorem continuous_evalMap (a b : ℝ) (d : ℕ) (t : Set.Icc a b) :
    Continuous (evalMap a b d t) :=
  (evalCLM a b d t).continuous

theorem measurable_evalMap (a b : ℝ) (d : ℕ) (t : Set.Icc a b) :
    Measurable (evalMap a b d t) :=
  (continuous_evalMap a b d t).measurable

/-- Push-forward ${\mathsf{e}_t}_\sharp \boldsymbol{\eta} \in \mathscr{P}(\mathbb{R}^d)$ of a
probability measure $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$ under the evaluation map
$\mathsf{e}_t$. -/
noncomputable def evalPushforward (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  η.map (evalMap a b d t)

theorem evalPushforward_def (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    evalPushforward a b t η = η.map (evalMap a b d t) := by
  rfl

@[simp]
theorem evalPushforward_toMeasure (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    ((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) =
    (η : Measure (PathSpace a b d)).map (evalMap a b d t) := by
  rw [evalPushforward_def, ProbabilityMeasure.toMeasure_map]

/-- The derivative evaluation map $\dot{\mathsf{e}}_t : \Gamma_I \to \mathbb{R}^d$ defined in
Section 2: equal to $\lim_{s \to t, s \in I} \frac{\gamma(s) - \gamma(t)}{s - t}$ if $\gamma$ is
differentiable at $t$ within $I = [a, b]$, and $0$ otherwise. -/
noncomputable def derivEval (a b : ℝ) (hab : a ≤ b) {d : ℕ} (t : Set.Icc a b)
    (γ : PathSpace a b d) : EuclideanSpace ℝ (Fin d) :=
  derivWithin (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)

theorem derivEval_def (a b : ℝ) (hab : a ≤ b) {d : ℕ} (t : Set.Icc a b)
    (γ : PathSpace a b d) :
    derivEval a b hab t γ = derivWithin (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) := by
  rfl

theorem derivEval_eq_derivWithin (a b : ℝ) (hab : a ≤ b) {d : ℕ} (t : Set.Icc a b)
    (γ : PathSpace a b d) :
    derivEval a b hab t γ = derivWithin (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) := by
  rfl

theorem derivEval_of_not_differentiableWithinAt (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (t : Set.Icc a b) (γ : PathSpace a b d)
    (h : ¬ DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)) :
    derivEval a b hab t γ = 0 := by
  rw [derivEval_def]
  exact derivWithin_zero_of_not_differentiableWithinAt h

theorem derivEval_eq_of_hasDerivWithinAt {a b : ℝ} (hab : a < b) {d : ℕ}
    (t : Set.Icc a b) (γ : PathSpace a b d) {v : EuclideanSpace ℝ (Fin d)}
    (h : HasDerivWithinAt (extendCurve a b hab.le γ) v (Set.Icc a b) (t : ℝ)) :
    derivEval a b hab.le t γ = v := by
  rw [derivEval_def]
  exact h.derivWithin (uniqueDiffOn_Icc hab (t : ℝ) t.2)

theorem derivEval_eq_zero_of_eq {a b : ℝ} (hab : a = b) {d : ℕ}
    (t : Set.Icc a b) (γ : PathSpace a b d) :
    derivEval a b hab.le t γ = 0 := by
  subst hab
  rw [derivEval_def]
  refine derivWithin_zero_of_not_accPt fun h ↦ ?_
  rw [accPt_iff_frequently] at h
  rcases h.exists with ⟨y, hne, hy1, hy2⟩
  exact hne (le_antisymm (hy2.trans t.2.1) (t.2.2.trans hy1))

private def derivApproxClosed (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (K : Set (EuclideanSpace ℝ (Fin d))) (r ε : ℝ) : Set (PathSpace a b d) :=
  {γ : PathSpace a b d | ∃ v ∈ K, ∀ s (hs : s ∈ Set.Icc a b), |s - (t : ℝ)| ≤ r →
    ‖γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v‖ ≤ ε * |s - (t : ℝ)|}

private theorem isClosed_derivApproxClosed (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (r ε : ℝ) :
    IsClosed (derivApproxClosed a b t K r ε) := by
  refine IsSeqClosed.isClosed fun γ_seq γ hmem hγ ↦ ?_
  have hex : ∀ n, ∃ v ∈ K, ∀ s (hs : s ∈ Set.Icc a b), |s - (t : ℝ)| ≤ r →
      ‖γ_seq n ⟨s, hs⟩ - γ_seq n t - (s - (t : ℝ)) • v‖ ≤ ε * |s - (t : ℝ)| := hmem
  choose v_seq hvK hv_bd using hex
  obtain ⟨v, hv_mem, φ, hφ_mono, hv_lim⟩ := hK.tendsto_subseq hvK
  refine ⟨v, hv_mem, fun s hs hst ↦ ?_⟩
  have hγs : Tendsto (fun j ↦ γ_seq (φ j) ⟨s, hs⟩) atTop (𝓝 (γ ⟨s, hs⟩)) :=
    ((continuous_evalMap a b d ⟨s, hs⟩).tendsto γ).comp (hγ.comp hφ_mono.tendsto_atTop)
  have hγt : Tendsto (fun j ↦ γ_seq (φ j) t) atTop (𝓝 (γ t)) :=
    ((continuous_evalMap a b d t).tendsto γ).comp (hγ.comp hφ_mono.tendsto_atTop)
  have hlhs : Tendsto (fun j ↦
      ‖γ_seq (φ j) ⟨s, hs⟩ - γ_seq (φ j) t - (s - (t : ℝ)) • v_seq (φ j)‖) atTop
      (𝓝 ‖γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v‖) :=
    ((hγs.sub hγt).sub (tendsto_const_nhds.smul hv_lim)).norm
  exact le_of_tendsto hlhs (Filter.Eventually.of_forall fun j ↦ hv_bd (φ j) s hs hst)

private theorem differentiableWithinAt_and_derivEval_mem_iff {a b : ℝ} (hab : a < b) {d : ℕ}
    (t : Set.Icc a b) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (γ : PathSpace a b d) :
    (DifferentiableWithinAt ℝ (extendCurve a b hab.le γ) (Set.Icc a b) (t : ℝ) ∧
        derivEval a b hab.le t γ ∈ K) ↔
      γ ∈ ⋂ k : ℕ, ⋃ m : ℕ,
        derivApproxClosed a b t K (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1)) := by
  constructor
  · rintro ⟨hdiff, hvK⟩
    rw [Set.mem_iInter]
    intro k
    let v := derivEval a b hab.le t γ
    have hhas : HasDerivWithinAt (extendCurve a b hab.le γ) v (Set.Icc a b) (t : ℝ) :=
      hdiff.hasDerivWithinAt
    have hbound := (hasDerivWithinAt_iff_isLittleO.mp hhas).bound
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbound
    obtain ⟨δ, hδ, hbound⟩ := hbound
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine Set.mem_iUnion.mpr ⟨m, v, hvK, fun s hs hst ↦ ?_⟩
    have hdist : dist s (t : ℝ) < δ := by rw [Real.dist_eq]; exact hst.trans_lt hm
    have hb := hbound hdist hs
    rwa [extendCurve_of_mem a b hab.le γ hs, extendCurve_coe, Real.norm_eq_abs] at hb
  · intro hγ
    rw [Set.mem_iInter] at hγ
    have hex : ∀ k : ℕ, ∃ m : ℕ, ∃ v ∈ K, ∀ s (hs : s ∈ Set.Icc a b),
        |s - (t : ℝ)| ≤ 1 / ((m : ℝ) + 1) →
          ‖γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v‖ ≤ (1 / ((k : ℝ) + 1)) * |s - (t : ℝ)| :=
      fun k ↦ Set.mem_iUnion.mp (hγ k)
    choose m_seq v_seq hvK hv_bd using hex
    obtain ⟨v, hv_mem, φ, hφ_mono, hv_lim⟩ := hK.tendsto_subseq hvK
    have hhas : HasDerivWithinAt (extendCurve a b hab.le γ) v (Set.Icc a b) (t : ℝ) := by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (half_pos hc)
      obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hv_lim (c / 2) (half_pos hc)
      let j : ℕ := max K₀ J₀
      have hφ_ge_K₀ : K₀ ≤ φ j := (le_max_left K₀ J₀).trans (hφ_mono.id_le j)
      have hc1 : 1 / ((φ j : ℝ) + 1) ≤ c / 2 := by
        have hle : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact hle.trans hK₀.le
      have hc2 : ‖v_seq (φ j) - v‖ ≤ c / 2 := by
        rw [← dist_eq_norm]
        exact (hJ₀ j (le_max_right K₀ J₀)).le
      let r : ℝ := 1 / ((m_seq (φ j) : ℝ) + 1)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨r, by positivity, fun {s} hdist hs ↦ ?_⟩
      rw [Real.dist_eq] at hdist
      have h1 := hv_bd (φ j) s hs hdist.le
      rw [extendCurve_of_mem a b hab.le γ hs, extendCurve_coe]
      calc
        ‖γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v‖
          = ‖(γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v_seq (φ j)) +
              (s - (t : ℝ)) • (v_seq (φ j) - v)‖ := by
            rw [smul_sub]
            abel_nf
        _ ≤ ‖γ ⟨s, hs⟩ - γ t - (s - (t : ℝ)) • v_seq (φ j)‖ +
              ‖(s - (t : ℝ)) • (v_seq (φ j) - v)‖ := norm_add_le _ _
        _ ≤ (1 / ((φ j : ℝ) + 1)) * |s - (t : ℝ)| + |s - (t : ℝ)| * ‖v_seq (φ j) - v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add h1 le_rfl
        _ ≤ (c / 2) * |s - (t : ℝ)| + |s - (t : ℝ)| * (c / 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hc1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _))
        _ = c * ‖s - (t : ℝ)‖ := by rw [Real.norm_eq_abs]; ring
    refine ⟨hhas.differentiableWithinAt, ?_⟩
    rwa [derivEval_eq_of_hasDerivWithinAt hab t γ hhas]

/-- Section 2 (line 103): for every $t \in I = [a, b]$, the derivative evaluation map
$\dot{\mathsf{e}}_t : \Gamma_I \to \mathbb{R}^d$ is Borel measurable. -/
theorem measurable_derivEval (a b : ℝ) (hab : a ≤ b) {d : ℕ} (t : Set.Icc a b) :
    Measurable (derivEval a b hab (d := d) t) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hzero : derivEval a a hab (d := d) t = fun _ ↦ 0 :=
      funext (derivEval_eq_zero_of_eq rfl t)
    rw [hzero]
    exact measurable_const
  · have h_compact_meas : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        MeasurableSet {γ : PathSpace a b d |
          DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) ∧
            derivEval a b hab t γ ∈ K} := fun K hK ↦ by
      have heq : {γ : PathSpace a b d |
          DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) ∧
            derivEval a b hab t γ ∈ K} =
          ⋂ k : ℕ, ⋃ m : ℕ, derivApproxClosed a b t K (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1)) := by
        ext γ
        exact differentiableWithinAt_and_derivEval_mem_iff hab_lt t hK γ
      rw [heq]
      exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
        (isClosed_derivApproxClosed a b t hK _ _).measurableSet
    have h_diff_meas : MeasurableSet {γ : PathSpace a b d |
        DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)} := by
      have heq : {γ : PathSpace a b d |
          DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)} =
          ⋃ N : ℕ, {γ : PathSpace a b d |
            DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) ∧
              derivEval a b hab t γ ∈ Metric.closedBall 0 (N : ℝ)} := by
        ext γ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun h ↦ let ⟨N, hN⟩ := exists_nat_ge ‖derivEval a b hab t γ‖; ⟨N, h, hN⟩,
          fun ⟨_, h, _⟩ ↦ h⟩
      rw [heq]
      exact MeasurableSet.iUnion fun N ↦ h_compact_meas _ (isCompact_closedBall 0 (N : ℝ))
    refine measurable_of_isClosed fun s hs ↦ ?_
    have hpre : derivEval a b hab t ⁻¹' s =
        ⋃ N : ℕ, derivEval a b hab t ⁻¹' (s ∩ Metric.closedBall 0 (N : ℝ)) := by
      ext γ
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right]
      exact ⟨fun h ↦ let ⟨N, hN⟩ := exists_nat_ge ‖derivEval a b hab t γ‖; ⟨N, h, hN⟩,
        fun ⟨_, h, _⟩ ↦ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun N ↦ ?_
    let K : Set (EuclideanSpace ℝ (Fin d)) := s ∩ Metric.closedBall 0 (N : ℝ)
    have hK : IsCompact K :=
      (isCompact_closedBall 0 (N : ℝ)).of_isClosed_subset (hs.inter Metric.isClosed_closedBall)
        Set.inter_subset_right
    have hpreK : derivEval a b hab t ⁻¹' K =
        {γ : PathSpace a b d |
          DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ) ∧
            derivEval a b hab t γ ∈ K} ∪
          ({γ : PathSpace a b d |
            ¬ DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)} ∩
            {γ : PathSpace a b d | (0 : EuclideanSpace ℝ (Fin d)) ∈ K}) := by
      ext γ
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hdiff : DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) (t : ℝ)
      · simp [hdiff]
      · simp [hdiff, derivEval_of_not_differentiableWithinAt a b hab t γ hdiff]
    rw [hpreK]
    exact (h_compact_meas K hK).union (h_diff_meas.compl.inter (MeasurableSet.const _))

/-! ## Definition 2.1: Multiagent Dynamics -/

/-- Definition 2.1 (`\label{def:dynamics}`, individual agent trajectory set
$S^{\boldsymbol{\theta}}_I(x)$):
Given $I = [a, b]$ with $a \le b$, a set-valued map
$F : I \times \mathbb{R}^d \times \mathscr{P}_2(\mathbb{R}^d) \rightrightarrows \mathbb{R}^d$, a
measure curve $\boldsymbol{\theta} : I \to \mathscr{P}_2(\mathbb{R}^d)$, and an initial position
$x \in \mathbb{R}^d$, $S^{\boldsymbol{\theta}}_I(x)$ is the set of absolutely continuous curves
$\gamma \in AC(I; \mathbb{R}^d)$ with $\gamma(a) = x$ and
$\dot{\gamma}(t) \in F(t, \gamma(t), \theta_t)$ for Lebesgue-a.e. $t \in I$. -/
def trajectorySolutions (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (PathSpace a b d) :=
  {γ : PathSpace a b d |
    AbsolutelyContinuousOnInterval (extendCurve a b hab γ) a b ∧
    γ ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ∀ ht : t ∈ Set.Icc a b,
        derivEval a b hab ⟨t, ht⟩ γ ∈ F ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩)}

theorem trajectorySolutions_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    trajectorySolutions a b hab F θ x =
      {γ : PathSpace a b d |
        AbsolutelyContinuousOnInterval (extendCurve a b hab γ) a b ∧
        γ ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b),
          ∀ ht : t ∈ Set.Icc a b,
            derivEval a b hab ⟨t, ht⟩ γ ∈ F ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩)} := by
  rfl

@[simp]
theorem mem_trajectorySolutions_iff (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (γ : PathSpace a b d) :
    γ ∈ trajectorySolutions a b hab F θ x ↔
      AbsolutelyContinuousOnInterval (extendCurve a b hab γ) a b ∧
      γ ⟨a, Set.left_mem_Icc.mpr hab⟩ = x ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b),
        ∀ ht : t ∈ Set.Icc a b,
          derivEval a b hab ⟨t, ht⟩ γ ∈ F ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩) :=
  Iff.rfl

/-- Definition 2.1 (`\label{def:dynamics}`, lifted multiagent solution set $\boldsymbol{S}_I(\mu)$):
For $\mu \in \mathscr{P}_2(\mathbb{R}^d)$, $\boldsymbol{S}_I(\mu)$ consists of the probability
measures $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$ such that
${\mathsf{e}_a}_\sharp \boldsymbol{\eta} = \mu$ and
$\mathrm{supp}\,((\mathsf{e}_a, \mathrm{Id})_\sharp \boldsymbol{\eta}) \subseteq
\mathrm{graph}(S^{\{{\mathsf{e}_t}_\sharp \boldsymbol{\eta}\}_{t \in I}}_I)$. -/
def liftedSolutions (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    Set (ProbabilityMeasure (PathSpace a b d)) :=
  {η : ProbabilityMeasure (PathSpace a b d) |
    ∃ hη : ∀ t : Set.Icc a b,
      TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))),
      evalPushforward a b ⟨a, Set.left_mem_Icc.mpr hab⟩ η =
        (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∧
      Measure.support ((η : Measure (PathSpace a b d)).map
          (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))) ⊆
        {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
          p.2 ∈ trajectorySolutions a b hab F
            (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η) (hη t)) p.1}}

theorem liftedSolutions_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    liftedSolutions a b hab F μ =
      {η : ProbabilityMeasure (PathSpace a b d) |
        ∃ hη : ∀ t : Set.Icc a b,
          TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))),
          evalPushforward a b ⟨a, Set.left_mem_Icc.mpr hab⟩ η =
            (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∧
          Measure.support ((η : Measure (PathSpace a b d)).map
              (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))) ⊆
            {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
              p.2 ∈ trajectorySolutions a b hab F
                (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η) (hη t)) p.1}} := by
  rfl

@[simp]
theorem mem_liftedSolutions_iff (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η : ProbabilityMeasure (PathSpace a b d)) :
    η ∈ liftedSolutions a b hab F μ ↔
      ∃ hη : ∀ t : Set.Icc a b,
        TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))),
        evalPushforward a b ⟨a, Set.left_mem_Icc.mpr hab⟩ η =
          (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∧
        Measure.support ((η : Measure (PathSpace a b d)).map
            (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))) ⊆
          {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
            p.2 ∈ trajectorySolutions a b hab F
              (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η) (hη t)) p.1} :=
  Iff.rfl

theorem evalPushforward_initial_of_mem_liftedSolutions {a b : ℝ} {hab : a ≤ b} {d : ℕ}
    {F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {η : ProbabilityMeasure (PathSpace a b d)}
    (hη : η ∈ liftedSolutions a b hab F μ) :
    evalPushforward a b ⟨a, Set.left_mem_Icc.mpr hab⟩ η =
      (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) := by
  rcases (mem_liftedSolutions_iff a b hab F μ η).mp hη with ⟨_, hinit, _⟩
  exact hinit

theorem hasFiniteMoment_evalPushforward_of_mem_liftedSolutions {a b : ℝ} {hab : a ≤ b} {d : ℕ}
    {F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {η : ProbabilityMeasure (PathSpace a b d)}
    (hη : η ∈ liftedSolutions a b hab F μ) (t : Set.Icc a b) :
    TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) := by
  rcases (mem_liftedSolutions_iff a b hab F μ η).mp hη with ⟨hfin, _⟩
  exact hfin t

/-- Any $\boldsymbol{\eta} \in \boldsymbol{S}_I(\mu)$ concentrates its measure on
$S^{\{{\mathsf{e}_t}_\sharp \boldsymbol{\eta}\}}_I(\gamma(a))$. -/
theorem liftedSolutions_subset_ae {a b : ℝ} {hab : a ≤ b} {d : ℕ}
    {F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {η : ProbabilityMeasure (PathSpace a b d)}
    (hη : η ∈ liftedSolutions a b hab F μ)
    (hfin : ∀ t : Set.Icc a b,
      TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ γ ∂(η : Measure (PathSpace a b d)),
      γ ∈ trajectorySolutions a b hab F
        (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η) (hfin t))
        (γ ⟨a, Set.left_mem_Icc.mpr hab⟩) := by
  rcases (mem_liftedSolutions_iff a b hab F μ η).mp hη with ⟨hfin₀, _, hsupp⟩
  have hfin_eq : hfin₀ = hfin := Subsingleton.elim _ _
  subst hfin_eq
  have hφ_cont : Continuous (fun γ : PathSpace a b d ↦
      (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ)) :=
    (continuous_evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩).prodMk continuous_id
  have hsupp_ae : ∀ᵐ p ∂((η : Measure (PathSpace a b d)).map
      (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))),
      p ∈ Measure.support ((η : Measure (PathSpace a b d)).map
        (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))) :=
    Measure.support_mem_ae
  have hae : ∀ᵐ γ ∂(η : Measure (PathSpace a b d)),
      (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ) ∈
        Measure.support ((η : Measure (PathSpace a b d)).map
          (fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ))) :=
    ae_of_ae_map hφ_cont.measurable.aemeasurable hsupp_ae
  refine hae.mono fun γ hγ ↦ ?_
  have hmem := hsupp hγ
  dsimp only [Set.mem_ofPred_eq, evalMap_apply] at hmem
  exact hmem

/-- Closedness of the trajectory graph $\mathrm{graph}(S^{\boldsymbol{\theta}}_I) \subseteq
\mathbb{R}^d \times \Gamma_I$ for every continuous curve
$\boldsymbol{\theta} \in C^0(I; \mathscr{P}_2(\mathbb{R}^d))$. -/
def HasClosedSolutionGraph (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  ∀ θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
    Continuous θ →
    IsClosed {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
      p.2 ∈ trajectorySolutions a b hab F θ p.1}

theorem hasClosedSolutionGraph_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasClosedSolutionGraph a b hab F ↔
      ∀ θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        Continuous θ →
        IsClosed {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
          p.2 ∈ trajectorySolutions a b hab F θ p.1} :=
  Iff.rfl

@[simp]
theorem hasClosedSolutionGraph_iff (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasClosedSolutionGraph a b hab F ↔
      ∀ θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        Continuous θ →
        IsClosed {p : EuclideanSpace ℝ (Fin d) × PathSpace a b d |
          p.2 ∈ trajectorySolutions a b hab F θ p.1} :=
  Iff.rfl

/-- Pushing forward a path measure $\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_I)$ under
$\mathsf{e}_t$ yields a probability measure $\mathsf{e}_{t\sharp}\boldsymbol{\eta} \in
\mathscr{P}_2(\mathbb{R}^d)$ with finite second moment for every $t \in I$. -/
theorem hasFiniteMoment_evalPushforward_of_hasFiniteMoment {a b : ℝ} {d : ℕ}
    {η : ProbabilityMeasure (PathSpace a b d)}
    (hη : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a b d))) (t : Set.Icc a b) :
    TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : EuclideanSpace ℝ (Fin d))]
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal) :=
    measurable_edist_right.pow_const _
  rw [evalPushforward_toMeasure, lintegral_map hmeas (measurable_evalMap a b d t)]
  have hfin :
      ∫⁻ γ : PathSpace a b d, edist (0 : PathSpace a b d) γ ^ (2 : ℝ≥0∞).toReal
        ∂(η : Measure (PathSpace a b d)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : PathSpace a b d) (η : Measure (PathSpace a b d))).mp hη
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun γ ↦ ?_)
  refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
  rw [edist_dist, edist_dist, dist_zero_left, dist_zero_left, evalMap_apply]
  exact ENNReal.ofReal_le_ofReal (ContinuousMap.norm_coe_le_norm γ t)

/-- For any path measure $\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_I)$ with finite second
moment, the curve $t \mapsto {\mathsf{e}_t}_\sharp \boldsymbol{\eta}$ belongs to
$C^0(I; \mathscr{P}_2(\mathbb{R}^d))$. -/
theorem continuous_evalPushforward_wasserstein_of_hasFiniteMoment {a b : ℝ} {d : ℕ}
    {η : ProbabilityMeasure (PathSpace a b d)}
    (hη : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a b d))) :
    Continuous (fun t : Set.Icc a b ↦
      TauCeti.WassersteinSpace.mk (evalPushforward a b t η)
        (hasFiniteMoment_evalPushforward_of_hasFiniteMoment hη t)) := by
  let θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η)
      (hasFiniteMoment_evalPushforward_of_hasFiniteMoment hη t)
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hsq_le : ∀ t : Set.Icc a b,
      dist (θ t) (θ t₀) ^ 2 ≤
        ∫ γ : PathSpace a b d, ‖γ t - γ t₀‖ ^ 2 ∂(η : Measure (PathSpace a b d)) := by
    intro t
    let π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      (η : Measure (PathSpace a b d)).map (fun γ ↦ (evalMap a b d t γ, evalMap a b d t₀ γ))
    have hπ : TauCeti.IsCoupling π
        ((θ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
        ((θ t₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
      have hcoup := TauCeti.isCoupling_map_prodMk_of_aemeasurable
        (γ := (η : Measure (PathSpace a b d)))
        (measurable_evalMap a b d t).aemeasurable
        (measurable_evalMap a b d t₀).aemeasurable rfl rfl
      simpa only [θ, TauCeti.WassersteinSpace.coe_mk, evalPushforward_toMeasure] using hcoup
    have hdist_le := TauCeti.WassersteinSpace.dist_sq_le_integral hπ
    have hpair_meas : Measurable
        (fun γ : PathSpace a b d ↦ (evalMap a b d t γ, evalMap a b d t₀ γ)) :=
      (measurable_evalMap a b d t).prodMk (measurable_evalMap a b d t₀)
    have hint_eq :
        ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖z.1 - z.2‖ ^ 2 ∂π =
          ∫ γ : PathSpace a b d, ‖γ t - γ t₀‖ ^ 2 ∂(η : Measure (PathSpace a b d)) := by
      refine integral_map hpair_meas.aemeasurable ?_
      exact (((continuous_fst.sub continuous_snd).norm).pow 2).aestronglyMeasurable
    simpa only [hint_eq] using hdist_le
  let η_w : TauCeti.WassersteinSpace 2 (PathSpace a b d) := TauCeti.WassersteinSpace.mk η hη
  have hint_norm_sq :
      Integrable (fun γ : PathSpace a b d ↦ ‖γ‖ ^ 2) (η : Measure (PathSpace a b d)) := by
    have h0 := TauCeti.WassersteinSpace.integrable_dist_rpow η_w (0 : PathSpace a b d)
    simpa only [η_w, TauCeti.WassersteinSpace.coe_mk, dist_zero_right, ENNReal.toReal_ofNat,
      Real.rpow_two] using h0
  have hbound_int :
      Integrable (fun γ : PathSpace a b d ↦ 4 * ‖γ‖ ^ 2) (η : Measure (PathSpace a b d)) :=
    hint_norm_sq.const_mul 4
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun γ : PathSpace a b d ↦ ‖γ t - γ t₀‖ ^ 2)
        (η : Measure (PathSpace a b d)) :=
    Filter.Eventually.of_forall fun t ↦
      (((continuous_evalMap a b d t).sub (continuous_evalMap a b d t₀)).norm.pow
        2).aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝 t₀, ∀ᵐ γ ∂(η : Measure (PathSpace a b d)),
      ‖‖γ t - γ t₀‖ ^ 2‖ ≤ 4 * ‖γ‖ ^ 2 := by
    refine Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun γ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm : ‖γ t - γ t₀‖ ≤ 2 * ‖γ‖ := by
      calc
        ‖γ t - γ t₀‖ ≤ ‖γ t‖ + ‖γ t₀‖ := norm_sub_le _ _
        _ ≤ ‖γ‖ + ‖γ‖ :=
            add_le_add (ContinuousMap.norm_coe_le_norm γ t)
              (ContinuousMap.norm_coe_le_norm γ t₀)
        _ = 2 * ‖γ‖ := by ring
    calc
      ‖γ t - γ t₀‖ ^ 2 ≤ (2 * ‖γ‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (γ t - γ t₀), norm_nonneg γ]) hnorm
      _ = 4 * ‖γ‖ ^ 2 := by ring
  have h_lim : ∀ᵐ γ ∂(η : Measure (PathSpace a b d)),
      Tendsto (fun t : Set.Icc a b ↦ ‖γ t - γ t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    refine Filter.Eventually.of_forall fun γ ↦ ?_
    have hcont : Tendsto (fun t : Set.Icc a b ↦ ‖γ t - γ t₀‖ ^ 2) (𝓝 t₀)
        (𝓝 (‖γ t₀ - γ t₀‖ ^ 2)) :=
      (((γ.continuous.tendsto t₀).sub tendsto_const_nhds).norm).pow 2
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using hcont
  have h_int_lim :
      Tendsto (fun t : Set.Icc a b ↦
          ∫ γ : PathSpace a b d, ‖γ t - γ t₀‖ ^ 2 ∂(η : Measure (PathSpace a b d)))
        (𝓝 t₀) (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun γ : PathSpace a b d ↦ 4 * ‖γ‖ ^ 2) hF_meas h_bound hbound_int h_lim
  have hsq_lim : Tendsto (fun t : Set.Icc a b ↦ dist (θ t) (θ t₀) ^ 2) (𝓝 t₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_int_lim
      (fun _ ↦ sq_nonneg _) hsq_le
  have hsqrt :
      Tendsto (fun t : Set.Icc a b ↦ Real.sqrt (dist (θ t) (θ t₀) ^ 2)) (𝓝 t₀)
        (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.tendsto 0 |>.comp hsq_lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsqrt

/-- When $S^{\boldsymbol{\theta}}_I$ has a closed graph in $\mathbb{R}^d \times \Gamma_I$ for
continuous $\boldsymbol{\theta}$, the support inclusion
$\mathrm{supp}\,((\mathsf{e}_a, \mathrm{Id})_\sharp \boldsymbol{\eta}) \subseteq
\mathrm{graph}(S^{\{{\mathsf{e}_t}_\sharp \boldsymbol{\eta}\}}_I)$ in Definition 2.1 for
$\boldsymbol{\eta} \in \mathscr{P}_2(\Gamma_I)$ is equivalent to $\boldsymbol{\eta}$-a.e.
membership in $S^{\{{\mathsf{e}_t}_\sharp \boldsymbol{\eta}\}}_I(\gamma(a))$. -/
theorem mem_liftedSolutions_iff_ae_of_isClosed {a b : ℝ} {hab : a ≤ b} {d : ℕ}
    {F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hF : HasClosedSolutionGraph a b hab F)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η : ProbabilityMeasure (PathSpace a b d))
    (hη_fin : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a b d))) :
    η ∈ liftedSolutions a b hab F μ ↔
      ∃ hη : ∀ t : Set.Icc a b,
        TauCeti.HasFiniteMoment 2 ((evalPushforward a b t η :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))),
        evalPushforward a b ⟨a, Set.left_mem_Icc.mpr hab⟩ η =
          (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) ∧
        ∀ᵐ γ ∂(η : Measure (PathSpace a b d)),
          γ ∈ trajectorySolutions a b hab F
            (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η) (hη t))
            (γ ⟨a, Set.left_mem_Icc.mpr hab⟩) := by
  constructor
  · intro hη
    exact ⟨hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη,
      evalPushforward_initial_of_mem_liftedSolutions hη,
      liftedSolutions_subset_ae hη (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)⟩
  · rintro ⟨hη, hinit, hae⟩
    have hη_eq : hη = fun t ↦ hasFiniteMoment_evalPushforward_of_hasFiniteMoment hη_fin t :=
      Subsingleton.elim _ _
    subst hη_eq
    refine ⟨hasFiniteMoment_evalPushforward_of_hasFiniteMoment hη_fin, hinit, ?_⟩
    let φ : PathSpace a b d → EuclideanSpace ℝ (Fin d) × PathSpace a b d :=
      fun γ ↦ (evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩ γ, γ)
    have hφ_cont : Continuous φ :=
      (continuous_evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩).prodMk continuous_id
    let θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
      fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η)
        (hasFiniteMoment_evalPushforward_of_hasFiniteMoment hη_fin t)
    have hθ_cont : Continuous θ :=
      continuous_evalPushforward_wasserstein_of_hasFiniteMoment hη_fin
    let G : Set (EuclideanSpace ℝ (Fin d) × PathSpace a b d) :=
      {p | p.2 ∈ trajectorySolutions a b hab F θ p.1}
    have hG_closed : IsClosed G := hF θ hθ_cont
    have hae_map : ∀ᵐ p ∂((η : Measure (PathSpace a b d)).map φ), p ∈ G :=
      (ae_map_iff hφ_cont.measurable.aemeasurable hG_closed.measurableSet).mpr hae
    exact Measure.support_subset_of_isClosed hG_closed hae_map

private theorem dist_le_mul_of_mem_trajectorySolutions_closedBall
    {a b : ℝ} {hab : a ≤ b} {d : ℕ}
    {r : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    {θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {γ : PathSpace a b d}
    (hγ : γ ∈ trajectorySolutions a b hab
      (fun t y θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t y θ)) θ x)
    {t₁ t₂ : Set.Icc a b} {M : ℝ}
    (hr_le : ∀ t : Set.Icc a b,
      (t : ℝ) ∈ Set.uIcc (t₁ : ℝ) (t₂ : ℝ) → r t (γ t) (θ t) ≤ M) :
    dist (γ t₁) (γ t₂) ≤ M * dist t₁ t₂ := by
  wlog hle : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]
    refine this (fun t ht ↦ hr_le t ?_) (le_of_not_ge hle)
    rwa [Set.uIcc_comm]
  let F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun t y θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t y θ)
  rcases (mem_trajectorySolutions_iff a b hab F θ x γ).mp hγ with ⟨hAC, _, hF⟩
  have hsub : Set.uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact t₁.2)
      (by rw [Set.uIcc_of_le hab]; exact t₂.2)
  have hFTC := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [extendCurve_coe, extendCurve_coe] at hFTC
  have hnorm_sub : ‖γ t₂ - γ t₁‖ =
      ‖∫ t in (t₁ : ℝ)..(t₂ : ℝ), deriv (extendCurve a b hab γ) t‖ := by
    rw [hFTC]
  have hae_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc (t₁ : ℝ) (t₂ : ℝ)),
      ‖deriv (extendCurve a b hab γ) t‖ ≤ M := by
    have hsub_Icc : Set.Ioc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.Icc a b := fun t ht ↦
      ⟨t₁.2.1.trans ht.1.le, ht.2.trans t₂.2.2⟩
    have hae_ab : ∀ᵐ t ∂volume.restrict (Set.Icc a b), t ∈ Set.Ioo a b := by
      filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
        self_mem_ae_restrict measurableSet_Icc] with t ht hmem
      exact ht.mpr hmem
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hF,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hae_ab,
      self_mem_ae_restrict measurableSet_Ioc] with t htF htIoo htIoc
    have htIcc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self htIoo
    have hderiv_eq : deriv (extendCurve a b hab γ) t = derivEval a b hab ⟨t, htIcc⟩ γ := by
      rw [derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)]
    rw [hderiv_eq]
    have hmem_ball := htF htIcc
    rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
    refine hmem_ball.trans (hr_le ⟨t, htIcc⟩ ?_)
    rw [Set.uIcc_of_le hle]
    exact ⟨htIoc.1.le, htIoc.2⟩
  have hint : IntervalIntegrable (deriv (extendCurve a b hab γ)) volume (t₁ : ℝ) (t₂ : ℝ) :=
    (hAC.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
  calc
    dist (γ t₁) (γ t₂)
      = ‖γ t₂ - γ t₁‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖∫ t in (t₁ : ℝ)..(t₂ : ℝ), deriv (extendCurve a b hab γ) t‖ := hnorm_sub
    _ ≤ ∫ t in (t₁ : ℝ)..(t₂ : ℝ), ‖deriv (extendCurve a b hab γ) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), ‖deriv (extendCurve a b hab γ) t‖ :=
        intervalIntegral.integral_of_le hle
    _ ≤ ∫ _t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), M := by
        refine setIntegral_mono_ae_restrict hint.norm.1
          (integrableOn_const (by simp)) hae_Ioc
    _ = M * ((t₂ : ℝ) - (t₁ : ℝ)) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_comm]
    _ = M * dist t₁ t₂ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

private theorem lipschitzWith_extendCurve_of_dist_le {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    {γ : PathSpace a b d} {R : ℝ} (hR : 0 ≤ R)
    (hLip : ∀ t₁ t₂ : Set.Icc a b, dist (γ t₁) (γ t₂) ≤ R * dist t₁ t₂) :
    LipschitzWith R.toNNReal (extendCurve a b hab γ) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [Real.coe_toNNReal R hR, extendCurve_def, extendCurve_def]
  refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hR)
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Set.coe_projIcc, Set.coe_projIcc,
    max_comm a (min b s₁), max_comm a (min b s₂)]
  refine (abs_max_sub_max_le_abs (min b s₁) (min b s₂) a).trans ?_
  cases le_total b s₁ <;> cases le_total b s₂ <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    cases le_total s₁ s₂ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;>
    try linarith
  all_goals (rw [abs_le]; constructor <;> linarith)

private theorem exists_max_on_Icc_closedBall_range {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    {r : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hr_cont : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ r p.1 p.2.1 p.2.2))
    {θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hθ : Continuous θ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R : ℝ, ∀ t : Set.Icc a b, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) B,
      r t y (θ t) ≤ R := by
  let S : Set (Set.Icc a b × (Fin d → ℝ)) :=
    (Set.univ : Set (Set.Icc a b)) ×ˢ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-B) B)
  have hS_compact : IsCompact S :=
    isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_ne : S.Nonempty :=
    ⟨(⟨a, Set.left_mem_Icc.mpr hab⟩, fun _ ↦ 0),
      ⟨Set.mem_univ _, fun _ _ ↦ ⟨neg_nonpos.mpr hB, hB⟩⟩⟩
  have hg_cont : Continuous (fun q : Set.Icc a b × (Fin d → ℝ) ↦
      r q.1 (WithLp.toLp 2 q.2) (θ q.1)) :=
    hr_cont.comp (continuous_fst.prodMk
      (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd).prodMk
        (hθ.comp continuous_fst)))
  obtain ⟨q₀, _, hq₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hg_cont.continuousOn
  refine ⟨r q₀.1 (WithLp.toLp 2 q₀.2) (θ q₀.1), fun t y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hy_mem : (t, WithLp.ofLp y) ∈ S := by
    refine ⟨Set.mem_univ _, fun i _ ↦ ?_⟩
    have h_abs : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact abs_le.mp (h_abs.trans hy)
  exact hq₀_max hy_mem

private theorem exists_radius_bound_of_tendsto {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    {r : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hr_cont : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ r p.1 p.2.1 p.2.2))
    (hr_nn : ∀ t x θ, 0 ≤ r t x θ)
    {θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hθ : Continuous θ)
    {γ_seq : ℕ → PathSpace a b d} {γ : PathSpace a b d}
    (hp_γ : Tendsto γ_seq atTop (𝓝 γ)) :
    ∃ N : ℕ, ∃ R : ℝ, 0 ≤ R ∧
      ∀ n ≥ N, ∀ t : Set.Icc a b, r t (γ_seq n t) (θ t) ≤ R := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_γ 1 zero_lt_one
  obtain ⟨R, hR_max⟩ := exists_max_on_Icc_closedBall_range hab hr_cont hθ
    (show (0 : ℝ) ≤ ‖γ‖ + 1 by positivity)
  have hR_nn : 0 ≤ R :=
    (hr_nn ⟨a, Set.left_mem_Icc.mpr hab⟩ 0 (θ ⟨a, Set.left_mem_Icc.mpr hab⟩)).trans
      (hR_max ⟨a, Set.left_mem_Icc.mpr hab⟩ 0 (Metric.mem_closedBall_self (by positivity)))
  refine ⟨N, R, hR_nn, fun n hn t ↦ hR_max t (γ_seq n t) ?_⟩
  rw [Metric.mem_closedBall]
  calc
    dist (γ_seq n t) 0 ≤ dist (γ_seq n t) (γ t) + dist (γ t) 0 := dist_triangle _ _ _
    _ ≤ dist (γ_seq n) γ + ‖γ t‖ := by
        rw [dist_zero_right]
        exact add_le_add (ContinuousMap.dist_apply_le_dist t) le_rfl
    _ ≤ 1 + ‖γ‖ := add_le_add (hN n hn).le (ContinuousMap.norm_coe_le_norm γ t)
    _ = ‖γ‖ + 1 := add_comm 1 ‖γ‖

private theorem nhdsWithin_Icc_sdiff_neBot {a b t : ℝ} (hab_lt : a < b) (ht : t ∈ Set.Icc a b) :
    (𝓝[Set.Icc a b \ {t}] t).NeBot := by
  have hseq_ne : ∀ k : ℕ, ∃ s ∈ Set.Icc a b \ {t}, |s - t| < 1 / ((k : ℝ) + 1) := by
    intro k
    by_cases htb : t < b
    · let δ : ℝ := min ((b - t) / 2) (1 / (2 * ((k : ℝ) + 1)))
      have hδ : 0 < δ := lt_min (by linarith) (by positivity)
      have hδ1 : δ ≤ (b - t) / 2 := min_le_left _ _
      have hδ2 : δ ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      refine ⟨t + δ, ⟨⟨by linarith [ht.1], by linarith⟩,
        fun h ↦ by have := Set.mem_singleton_iff.mp h; linarith⟩, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos hδ]
      exact hδ2.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    · have hta : a < t := lt_of_lt_of_le hab_lt (le_of_not_gt htb)
      let δ : ℝ := min ((t - a) / 2) (1 / (2 * ((k : ℝ) + 1)))
      have hδ : 0 < δ := lt_min (by linarith) (by positivity)
      have hδ1 : δ ≤ (t - a) / 2 := min_le_left _ _
      have hδ2 : δ ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      refine ⟨t - δ, ⟨⟨by linarith, by linarith [ht.2]⟩,
        fun h ↦ by have := Set.mem_singleton_iff.mp h; linarith⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδ2.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  rw [Filter.neBot_iff]
  intro hbot
  have h_ev : ∀ᶠ s in 𝓝[Set.Icc a b \ {t}] t, False := hbot ▸ trivial
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨ε, hε, h_ev⟩ := h_ev
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs_mem, hst⟩ := hseq_ne k
  exact h_ev (by rw [Real.dist_eq]; exact hst.trans hk) hs_mem

private theorem abs_sub_le_of_mem_uIcc {u t s : ℝ} (hu : u ∈ Set.uIcc t s) :
    |u - t| ≤ |s - t| := by
  rcases Set.mem_uIcc.mp hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    exact sub_le_sub_right h₂ t
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂)),
      neg_le_neg_iff]
    exact sub_le_sub_right h₁ t

private theorem derivEval_mem_closedBall_of_tendsto {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    {r : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hr_cont : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ r p.1 p.2.1 p.2.2))
    (hr_nn : ∀ t x θ, 0 ≤ r t x θ)
    {θ : Set.Icc a b → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hθ : Continuous θ)
    {p_seq : ℕ → EuclideanSpace ℝ (Fin d) × PathSpace a b d}
    {γ : PathSpace a b d}
    (hp_mem : ∀ n, (p_seq n).2 ∈ trajectorySolutions a b hab
      (fun t y θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t y θ)) θ (p_seq n).1)
    (hp_γ : Tendsto (fun n ↦ (p_seq n).2) atTop (𝓝 γ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    derivEval a b hab ⟨t, ht⟩ γ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [derivEval_eq_zero_of_eq rfl ⟨t, ht⟩ γ, norm_zero]
    exact hr_nn _ _ _
  · by_cases hdiff : DifferentiableWithinAt ℝ (extendCurve a b hab γ) (Set.Icc a b) t
    · have hhas : HasDerivWithinAt (extendCurve a b hab γ)
          (derivEval a b hab ⟨t, ht⟩ γ) (Set.Icc a b) t := by
        rw [derivEval_def]
        exact hdiff.hasDerivWithinAt
      have ht_lim : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ •
          (extendCurve a b hab γ s - extendCurve a b hab γ t))
          (𝓝[Set.Icc a b \ {t}] t) (𝓝 (derivEval a b hab ⟨t, ht⟩ γ)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hhas
      have : (𝓝[Set.Icc a b \ {t}] t).NeBot := nhdsWithin_Icc_sdiff_neBot hab_lt ht
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hg_cont : Continuous (fun q : Set.Icc a b × EuclideanSpace ℝ (Fin d) ↦
          r q.1 q.2 (θ q.1)) :=
        hr_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk (hθ.comp continuous_fst)))
      obtain ⟨η₀, hη₀, hη₀_bound⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := (⟨t, ht⟩, γ ⟨t, ht⟩))) ε hε
      obtain ⟨η₁, hη₁, hη₁_bound⟩ :=
        Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := ⟨t, ht⟩))
          (η₀ / 2) (half_pos hη₀)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hp_γ (η₀ / 2) (half_pos hη₀)
      have hδ : 0 < min η₀ η₁ := lt_min hη₀ hη₁
      have h_ev_le : ∀ᶠ s in 𝓝[Set.Icc a b \ {t}] t,
          ‖(s - t)⁻¹ • (extendCurve a b hab γ s - extendCurve a b hab γ t)‖ ≤
            r ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩) + ε := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨min η₀ η₁, hδ, fun {s} hs_dist hs_mem ↦ ?_⟩
        have hs : s ∈ Set.Icc a b := hs_mem.1
        have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_mem.2
        have hr_loc : ∀ n ≥ N₀, ∀ u : Set.Icc a b,
            (u : ℝ) ∈ Set.uIcc t s →
              r u ((p_seq n).2 u) (θ u) ≤ r ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩) + ε := by
          intro n hn u hu
          have hu_dist : dist u ⟨t, ht⟩ < min η₀ η₁ := by
            rw [Subtype.dist_eq, Real.dist_eq]
            exact (abs_sub_le_of_mem_uIcc hu).trans_lt (by simpa only [Real.dist_eq] using hs_dist)
          have hu_η₀ : dist u ⟨t, ht⟩ < η₀ := hu_dist.trans_le (min_le_left _ _)
          have hu_η₁ : dist u ⟨t, ht⟩ < η₁ := hu_dist.trans_le (min_le_right _ _)
          have hy_dist : dist ((p_seq n).2 u) (γ ⟨t, ht⟩) < η₀ := by
            calc
              dist ((p_seq n).2 u) (γ ⟨t, ht⟩)
                ≤ dist ((p_seq n).2 u) (γ u) + dist (γ u) (γ ⟨t, ht⟩) :=
                  dist_triangle _ _ _
              _ < η₀ / 2 + η₀ / 2 :=
                  add_lt_add ((ContinuousMap.dist_apply_le_dist u).trans_lt (hN₀ n hn))
                    (hη₁_bound hu_η₁)
              _ = η₀ := add_halves η₀
          have hq_dist : dist (u, (p_seq n).2 u) (⟨t, ht⟩, γ ⟨t, ht⟩) < η₀ :=
            max_lt_iff.mpr ⟨hu_η₀, hy_dist⟩
          have hg_lt : |r u ((p_seq n).2 u) (θ u) - r ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩)| < ε := by
            simpa only [Real.dist_eq] using hη₀_bound hq_dist
          exact (sub_lt_iff_lt_add'.mp (abs_lt.mp hg_lt).2).le
        have hs_lim : Tendsto (fun n ↦ (p_seq n).2 ⟨s, hs⟩) atTop (𝓝 (γ ⟨s, hs⟩)) :=
          ((continuous_evalMap a b d ⟨s, hs⟩).tendsto γ).comp hp_γ
        have ht_eval_lim : Tendsto (fun n ↦ (p_seq n).2 ⟨t, ht⟩) atTop (𝓝 (γ ⟨t, ht⟩)) :=
          ((continuous_evalMap a b d ⟨t, ht⟩).tendsto γ).comp hp_γ
        have hs_dist_lim :
            dist (γ ⟨s, hs⟩) (γ ⟨t, ht⟩) ≤
              (r ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩) + ε) *
                dist (⟨s, hs⟩ : Set.Icc a b) ⟨t, ht⟩ :=
          le_of_tendsto (hs_lim.dist ht_eval_lim)
            (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦
              dist_le_mul_of_mem_trajectorySolutions_closedBall (hp_mem n)
                fun u hu ↦ hr_loc n hn u (Set.uIcc_comm s t ▸ hu)⟩)
        rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm,
          inv_mul_le_iff₀ (abs_pos.mpr hne)]
        simpa only [extendCurve_of_mem a b hab γ hs, extendCurve_of_mem a b hab γ ht,
          Subtype.dist_eq, Real.dist_eq, mul_comm] using hs_dist_lim
      exact le_of_tendsto ht_lim.norm h_ev_le
    · rw [derivEval_of_not_differentiableWithinAt a b hab ⟨t, ht⟩ γ hdiff, norm_zero]
      exact hr_nn _ _ _

/-- Any continuous nonnegative radius $r : I \times \mathbb{R}^d \times \mathscr{P}_2(\mathbb{R}^d)
\to [0, \infty)$ induces a closed trajectory solution graph for
$F(t, x, \theta) = \overline{B(0, r(t, x, \theta))}$. -/
theorem hasClosedSolutionGraph_closedBall_of_continuous (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    {r : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hr_cont : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ r p.1 p.2.1 p.2.2))
    (hr_nn : ∀ t x θ, 0 ≤ r t x θ) :
    HasClosedSolutionGraph a b hab
      (fun t x θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t x θ)) := by
  intro θ hθ
  refine IsSeqClosed.isClosed fun p_seq p hp_mem hp_lim ↦ ?_
  have hp_x : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 p.1) :=
    continuous_fst.tendsto p |>.comp hp_lim
  have hp_γ : Tendsto (fun n ↦ (p_seq n).2) atTop (𝓝 p.2) :=
    continuous_snd.tendsto p |>.comp hp_lim
  obtain ⟨N, R, hR, hr_le_R⟩ :=
    exists_radius_bound_of_tendsto hab hr_cont hr_nn hθ hp_γ
  have hLip_seq : ∀ n ≥ N, ∀ (t₁ t₂ : Set.Icc a b),
      dist ((p_seq n).2 t₁) ((p_seq n).2 t₂) ≤ R * dist t₁ t₂ :=
    fun n hn _ _ ↦ dist_le_mul_of_mem_trajectorySolutions_closedBall (hp_mem n)
      fun t _ ↦ hr_le_R n hn t
  have hLip : ∀ t₁ t₂ : Set.Icc a b, dist (p.2 t₁) (p.2 t₂) ≤ R * dist t₁ t₂ := by
    intro t₁ t₂
    have ht₁ : Tendsto (fun n ↦ (p_seq n).2 t₁) atTop (𝓝 (p.2 t₁)) :=
      ((continuous_evalMap a b d t₁).tendsto p.2).comp hp_γ
    have ht₂ : Tendsto (fun n ↦ (p_seq n).2 t₂) atTop (𝓝 (p.2 t₂)) :=
      ((continuous_evalMap a b d t₂).tendsto p.2).comp hp_γ
    exact le_of_tendsto (ht₁.dist ht₂)
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hLip_seq n hn t₁ t₂⟩)
  have hLip_ext : LipschitzWith R.toNNReal (extendCurve a b hab p.2) :=
    lipschitzWith_extendCurve_of_dist_le hab hR hLip
  rw [Set.mem_ofPred_eq, mem_trajectorySolutions_iff]
  refine ⟨hLip_ext.lipschitzOnWith.absolutelyContinuousOnInterval, ?_, ?_⟩
  · have hinit_seq : Tendsto (fun n ↦ (p_seq n).2 ⟨a, Set.left_mem_Icc.mpr hab⟩) atTop
        (𝓝 (p.2 ⟨a, Set.left_mem_Icc.mpr hab⟩)) :=
      ((continuous_evalMap a b d ⟨a, Set.left_mem_Icc.mpr hab⟩).tendsto p.2).comp hp_γ
    have hinit_eq : (fun n ↦ (p_seq n).2 ⟨a, Set.left_mem_Icc.mpr hab⟩) = fun n ↦ (p_seq n).1 :=
      funext fun n ↦ ((mem_trajectorySolutions_iff a b hab
        (fun t x θ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r t x θ))
        θ (p_seq n).1 (p_seq n).2).mp (hp_mem n)).2.1
    rw [hinit_eq] at hinit_seq
    exact tendsto_nhds_unique hinit_seq hp_x
  · exact Filter.Eventually.of_forall fun t ht ↦
      derivEval_mem_closedBall_of_tendsto hab hr_cont hr_nn hθ hp_mem hp_γ ht

private theorem continuous_secondMomentRoot (d : ℕ) :
    Continuous (fun θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
      (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
        ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)) := by
  have hint :
      Continuous (fun θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
        ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
          ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) := by
    have h0 := TauCeti.WassersteinSpace.continuous_integral_dist_rpow (p := (2 : ℝ≥0∞))
      (0 : EuclideanSpace ℝ (Fin d))
    simpa only [dist_zero_right, ENNReal.toReal_ofNat, Real.rpow_two] using h0
  exact hint.rpow_const fun _ ↦ Or.inr (by norm_num)

/-- Any linear-growth closed-ball velocity bound
$F(t, x, \theta) = \overline{B(0, C (1 + \|x\| + (\int \|y\|^2\,\mathrm{d}\theta(y))^{1/2}))}$
($C \ge 0$) produces a closed trajectory solution graph in $\mathbb{R}^d \times \Gamma_{[a,b]}$. -/
theorem hasClosedSolutionGraph_linearGrowth_closedBall (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    {C : ℝ} (hC : 0 ≤ C) :
    HasClosedSolutionGraph a b hab
      (fun (_ : Set.Icc a b) (x : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (C * (1 + ‖x‖ +
              (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
                ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                  Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)))) := by
  refine hasClosedSolutionGraph_closedBall_of_continuous a b hab ?_ ?_
  · have hnorm : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.1‖) :=
      continuous_norm.comp (continuous_fst.comp continuous_snd)
    have hmom : Continuous (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) ↦
          (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
            ∂((p.2.2 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
              Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)) :=
      (continuous_secondMomentRoot d).comp (continuous_snd.comp continuous_snd)
    exact continuous_const.mul ((continuous_const.add hnorm).add hmom)
  · intro _ x θ
    have hint_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
        ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    positivity

/-- The CMR closed-ball velocity bound
$F(t, x, \theta) = \overline{B(0, 1 + (\int \|y\|^2\,\mathrm{d}\theta(y))^{1/2})}$ produces a
closed trajectory solution graph in $\mathbb{R}^d \times \Gamma_{[a,b]}$. -/
theorem hasClosedSolutionGraph_cmr_closedBall (a b : ℝ) (hab : a ≤ b) {d : ℕ} :
    HasClosedSolutionGraph a b hab
      (fun (_ : Set.Icc a b) (_ : EuclideanSpace ℝ (Fin d))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (1 + (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
              ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
                Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ))) := by
  refine hasClosedSolutionGraph_closedBall_of_continuous a b hab ?_ ?_
  · exact continuous_const.add
      ((continuous_secondMomentRoot d).comp (continuous_snd.comp continuous_snd))
  · intro _ _ θ
    have hint_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2
        ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    positivity

/-- Any constant closed-ball velocity bound $F \equiv \overline{B(0, R)}$ ($R \ge 0$) produces a
closed trajectory solution graph in $\mathbb{R}^d \times \Gamma_{[a,b]}$. -/
theorem hasClosedSolutionGraph_const_closedBall (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    {R : ℝ} (hR : 0 ≤ R) :
    HasClosedSolutionGraph a b hab
      (fun (_ : Set.Icc a b) (_ : EuclideanSpace ℝ (Fin d))
        (_ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) ↦
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
  hasClosedSolutionGraph_closedBall_of_continuous a b hab continuous_const (fun _ _ _ ↦ hR)

/-! ## Definition 2.2: Multiplicity -/

/-- Definition 2.2 (`\label{def:mult}`, extended-real valued multiplicity):
Given $t \in I = [a, b]$, $y \in \mathbb{R}^d$, and $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$,
the multiplicity $\mathrm{Mul}_{\boldsymbol{\eta}}(t, y) \in [0, 1]$ is the mass
$({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\}) = \boldsymbol{\eta}(\mathsf{e}_t^{-1}(\{y\}))$. -/
noncomputable def multiplicityENNReal (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) : ℝ≥0∞ :=
  ((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d))) {y}

theorem multiplicityENNReal_def (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicityENNReal a b t y η =
      ((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) {y} := by
  rfl

/-- Definition 2.2 (`\label{def:mult}`, real-valued multiplicity in $[0, 1]$):
$\mathrm{Mul}_{\boldsymbol{\eta}}(t, y) :=
({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\}) \in [0, 1]$. -/
noncomputable def multiplicity (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) : ℝ :=
  (multiplicityENNReal a b t y η).toReal

theorem multiplicity_def (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicity a b t y η = (multiplicityENNReal a b t y η).toReal := by
  rfl

/-- The three equivalent formulations of multiplicity in Definition 2.2:
$\boldsymbol{\eta}(\mathsf{e}_t^{-1}(\{y\})) =
\boldsymbol{\eta}(\{\gamma \in \Gamma_I : y = \gamma(t)\}) =
({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\})$. -/
theorem multiplicityENNReal_eq_preimage (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicityENNReal a b t y η =
      (η : Measure (PathSpace a b d)) (evalMap a b d t ⁻¹' {y}) := by
  rw [multiplicityENNReal_def, evalPushforward_toMeasure,
    Measure.map_apply (measurable_evalMap a b d t) (measurableSet_singleton y)]

theorem multiplicityENNReal_eq_setOf (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicityENNReal a b t y η =
      (η : Measure (PathSpace a b d)) {γ : PathSpace a b d | y = γ t} := by
  rw [multiplicityENNReal_eq_preimage]
  congr 1
  ext γ
  simp [evalMap, eq_comm]

theorem multiplicityENNReal_le_one (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicityENNReal a b t y η ≤ 1 := by
  rw [multiplicityENNReal_def]
  exact prob_le_one

theorem multiplicity_nonneg (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    0 ≤ multiplicity a b t y η :=
  ENNReal.toReal_nonneg

theorem multiplicity_le_one (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicity a b t y η ≤ 1 := by
  rw [multiplicity_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using multiplicityENNReal_le_one a b t y η)

theorem multiplicity_mem_Icc (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)) :
    multiplicity a b t y η ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨multiplicity_nonneg a b t y η, multiplicity_le_one a b t y η⟩

/-! ## Definition 2.3: Cost Functional and Variational Problem -/

/-- Sequential lower semicontinuity of a function $f : X \to [0, +\infty]$. -/
def IsSeqLowerSemicontinuous {X : Type*} [TopologicalSpace X] (f : X → ℝ≥0∞) : Prop :=
  ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun n ↦ f (u n)) atTop

theorem isSeqLowerSemicontinuous_def {X : Type*} [TopologicalSpace X] (f : X → ℝ≥0∞) :
    IsSeqLowerSemicontinuous f ↔
      ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun n ↦ f (u n)) atTop :=
  Iff.rfl

@[simp]
theorem isSeqLowerSemicontinuous_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞} :
    IsSeqLowerSemicontinuous f ↔
      ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) → f x ≤ liminf (fun n ↦ f (u n)) atTop :=
  Iff.rfl

theorem LowerSemicontinuous.isSeqLowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) : IsSeqLowerSemicontinuous f := by
  intro x u hu
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  exact le_liminf_of_le (by isBoundedDefault) ((hu.eventually (hf x y hy)).mono fun _ h ↦ h.le)

/-- On a first-countable (hence sequential) topological space, sequential lower semicontinuity of
$g : X \to [0, +\infty]$ implies topological lower semicontinuity. -/
theorem IsSeqLowerSemicontinuous.lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {g : X → ℝ≥0∞} (hg : IsSeqLowerSemicontinuous g) :
    LowerSemicontinuous g := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  refine IsSeqClosed.isClosed fun u x hu hux ↦ (isSeqLowerSemicontinuous_iff.mp hg hux).trans ?_
  refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
  rcases hb.exists with ⟨n, hn⟩
  exact hn.trans (hu n)

/-- Convexity of an extended-nonnegative-real function $g : E \to [0, +\infty]$ on
$\mathbb{R}^d$. -/
def IsConvexENNReal {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → ℝ≥0∞) : Prop :=
  ∀ (z₁ z₂ : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    g (a • z₁ + b • z₂) ≤ ENNReal.ofReal a * g z₁ + ENNReal.ofReal b * g z₂

theorem isConvexENNReal_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : E → ℝ≥0∞) :
    IsConvexENNReal g ↔
      ∀ (z₁ z₂ : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • z₁ + b • z₂) ≤ ENNReal.ofReal a * g z₁ + ENNReal.ofReal b * g z₂ :=
  Iff.rfl

@[simp]
theorem isConvexENNReal_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {g : E → ℝ≥0∞} :
    IsConvexENNReal g ↔
      ∀ (z₁ z₂ : E) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • z₁ + b • z₂) ≤ ENNReal.ofReal a * g z₁ + ENNReal.ofReal b * g z₂ :=
  Iff.rfl

/-- Standing hypotheses on the terminal cost $G : \mathbb{R}^d \times \mathscr{P}(\mathbb{R}^d) \to
[0, +\infty]$ in Definition 2.3: $G$ is a sequentially lower semicontinuous
Borel function. -/
structure IsAdmissibleFinalCost (d : ℕ)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    Prop where
  measurable : Measurable G
  seq_lsc : IsSeqLowerSemicontinuous G

/-- Standing hypotheses on the running Lagrangian
$L : I \times \mathbb{R}^d \times \mathbb{R}^d \times \mathscr{P}(\mathbb{R}^d) \to [0, +\infty]$
in Definition 2.3:
- $L$ is Borel measurable,
- $L(t, \cdot, \cdot, \cdot)$ is sequentially l.s.c. for a.e. $t \in I$,
- $L(\cdot, x, z, \mu)$ is Lebesgue measurable for all $(x, z, \mu)$,
- $L(t, x, \cdot, \mu)$ is convex for all $(t, x, \mu)$. -/
structure IsAdmissibleRunningCost (a b : ℝ) (d : ℕ)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) : Prop where
  measurable : Measurable (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
    L p.1 p.2.1 p.2.2.1 p.2.2.2)
  ae_seq_lsc : ∀ᵐ t ∂volume.restrict (Set.Icc a b),
    ∀ ht : t ∈ Set.Icc a b,
      IsSeqLowerSemicontinuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦ L ⟨t, ht⟩ p.1 p.2.1 p.2.2)
  aemeasurable_time : ∀ (x z : EuclideanSpace ℝ (Fin d))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
    AEMeasurable (fun t : Set.Icc a b ↦ L t x z μ)
      (Measure.comap Subtype.val (volume.restrict (Set.Icc a b)))
  convex_velocity : ∀ (t : Set.Icc a b) (x : EuclideanSpace ℝ (Fin d))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
    IsConvexENNReal (fun z ↦ L t x z μ)

/-- Standing hypotheses on the multiplicity weight functions $\psi, \phi : [0, 1] \to [0, +\infty]$
in Definition 2.3: lower semicontinuous and non-increasing on $[0, 1]$. -/
structure IsAdmissibleWeight (ψ : ℝ → ℝ≥0∞) : Prop where
  lsc_on : LowerSemicontinuousOn ψ (Set.Icc 0 1)
  antitone_on : AntitoneOn ψ (Set.Icc 0 1)

/-- Running cost functional $\mathscr{L}_\psi(\boldsymbol{\eta})$ of Definition 2.3:
$$\mathscr{L}_\psi(\boldsymbol{\eta}) :=
\int_{\Gamma_I} \int_I \psi(\mathrm{Mul}_{\boldsymbol{\eta}}(t, \gamma(t))) \cdot
L(t, \gamma(t), \dot{\gamma}(t), {\mathsf{e}_t}_\sharp \boldsymbol{\eta}) \, \mathrm{d}t \,
\mathrm{d}\boldsymbol{\eta}(\gamma).$$ -/
noncomputable def runningCost (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (ψ : ℝ → ℝ≥0∞)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) : ℝ≥0∞ :=
  ∫⁻ γ : PathSpace a b d,
    (∫⁻ t in Set.Icc a b,
      if ht : t ∈ Set.Icc a b then
        ψ (multiplicity a b ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
          L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ γ) (evalPushforward a b ⟨t, ht⟩ η)
      else 0)
    ∂(η : Measure (PathSpace a b d))

theorem runningCost_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (ψ : ℝ → ℝ≥0∞)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    runningCost a b hab ψ L η =
      ∫⁻ γ : PathSpace a b d,
        (∫⁻ t in Set.Icc a b,
          if ht : t ∈ Set.Icc a b then
            ψ (multiplicity a b ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
              L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ γ) (evalPushforward a b ⟨t, ht⟩ η)
          else 0)
        ∂(η : Measure (PathSpace a b d)) := by
  rfl

/-- Final cost functional $\mathscr{G}_\phi(\boldsymbol{\eta})$ of Definition 2.3:
$$\mathscr{G}_\phi(\boldsymbol{\eta}) :=
\int_{\Gamma_I} \phi(\mathrm{Mul}_{\boldsymbol{\eta}}(b, \gamma(b))) \cdot
G(\gamma(b), {\mathsf{e}_b}_\sharp \boldsymbol{\eta}) \, \mathrm{d}\boldsymbol{\eta}(\gamma).$$ -/
noncomputable def finalCost (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (phi : ℝ → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) : ℝ≥0∞ :=
  let tb : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  ∫⁻ γ : PathSpace a b d,
    phi (multiplicity a b tb (γ tb) η) * G (γ tb, evalPushforward a b tb η)
    ∂(η : Measure (PathSpace a b d))

theorem finalCost_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (phi : ℝ → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    finalCost a b hab phi G η =
      let tb : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
      ∫⁻ γ : PathSpace a b d,
        phi (multiplicity a b tb (γ tb) η) * G (γ tb, evalPushforward a b tb η)
        ∂(η : Measure (PathSpace a b d)) := by
  rfl

/-- Total cost functional $\mathscr{E}_{\psi,\phi}(\boldsymbol{\eta}) :=
\mathscr{L}_\psi(\boldsymbol{\eta}) + \mathscr{G}_\phi(\boldsymbol{\eta})$ of Definition 2.3. -/
noncomputable def totalCost (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) : ℝ≥0∞ :=
  runningCost a b hab ψ L η + finalCost a b hab phi G η

theorem totalCost_def (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    totalCost a b hab ψ phi L G η = runningCost a b hab ψ L η + finalCost a b hab phi G η := by
  rfl

/-- The variational problem (P) of Definition 2.3:
$\boldsymbol{\eta}^* \in \boldsymbol{S}_{[0,T]}(\mu)$ minimizes
$\mathscr{E}_{\psi,\phi}(\boldsymbol{\eta})$ over all $\boldsymbol{\eta} \in
\boldsymbol{S}_{[0,T]}(\mu)$. -/
def IsOptimalMultiagentPlan (T : ℝ) (hT : 0 ≤ T) {d : ℕ}
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η_opt : ProbabilityMeasure (PathSpace 0 T d)) : Prop :=
  η_opt ∈ liftedSolutions 0 T hT F μ ∧
    ∀ η ∈ liftedSolutions 0 T hT F μ,
      totalCost 0 T hT ψ phi L G η_opt ≤ totalCost 0 T hT ψ phi L G η

theorem isOptimalMultiagentPlan_def (T : ℝ) (hT : 0 ≤ T) {d : ℕ}
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η_opt : ProbabilityMeasure (PathSpace 0 T d)) :
    IsOptimalMultiagentPlan T hT F ψ phi L G μ η_opt ↔
      η_opt ∈ liftedSolutions 0 T hT F μ ∧
        ∀ η ∈ liftedSolutions 0 T hT F μ,
          totalCost 0 T hT ψ phi L G η_opt ≤ totalCost 0 T hT ψ phi L G η :=
  Iff.rfl

@[simp]
theorem isOptimalMultiagentPlan_iff (T : ℝ) (hT : 0 ≤ T) {d : ℕ}
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (η_opt : ProbabilityMeasure (PathSpace 0 T d)) :
    IsOptimalMultiagentPlan T hT F ψ phi L G μ η_opt ↔
      η_opt ∈ liftedSolutions 0 T hT F μ ∧
        ∀ η ∈ liftedSolutions 0 T hT F μ,
          totalCost 0 T hT ψ phi L G η_opt ≤ totalCost 0 T hT ψ phi L G η :=
  Iff.rfl

end Papers.arxiv_2503_09168

end
