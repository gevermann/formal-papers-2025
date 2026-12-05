module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.PushforwardLp
public import Papers.arxiv_2501_18026.WeakLimitsLp
public import Papers.arxiv_2501_18026.BochnerTV
public import PaperLib.MeasureTheory.Measure.FortetMourierSemigroup

import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Core Definitions for `arXiv:2501.18026v1`

Defines the flow Markov operators `flowMarkov` ($P^v_{s,t}$), weak forced-transport solutions
`IsWeakLinearTransportSolution` (Proposition 2.3), reaction assumptions `(A1)`–`(A3)` (both the
repaired locally uniform `SatisfiesA2` and the literal pointwise `SatisfiesA2Pointwise`),
`reactionTVBound` ($C^f_R$), `(A2')`–`(A3')`, `specificReaction`, mild solutions
(`IsMildSolutionOn`, `IsMildSolutionOnIco`), Picard ball and kernels (`picardBall`,
`picardKernel`, `dilatedPicardKernel`), positivity rate conditions, and the $L^p$ density norm
`measureLpENorm`, `(A4_p)` (`SatisfiesA4p`), and `flowDivLpFactor` ($D^{v,p}_{s,t}$), under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section FlowMarkov

/-- Flow Markov operator $P^v_{s,t} = (\Phi^v_{s,t})_\#$ on `FortetMourierMeasure`. -/
@[expose] def flowMarkov {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k) :=
  FortetMourierMeasure.mapCLM (lipschitzWith_velocityFlow_any hv s t)

theorem flowMarkov_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) :
    flowMarkov v hv s t = FortetMourierMeasure.mapCLM (lipschitzWith_velocityFlow_any hv s t) :=
  rfl

@[simp, grind =]
theorem flowMarkov_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (μ : FortetMourierMeasure (DomainType d k)) :
    flowMarkov v hv s t μ = μ.map (lipschitzWith_velocityFlow_any hv s t).continuous.measurable :=
  rfl

theorem integral_flowMarkov {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (μ : FortetMourierMeasure (DomainType d k)) {f : DomainType d k → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    (flowMarkov v hv s t μ).integral f = μ.integral (f ∘ velocityFlow v hv s t) :=
  FortetMourierMeasure.integral_map (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
    μ hf_meas hf_bdd

@[simp]
theorem flowMarkov_self {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v) (t : ℝ) :
    flowMarkov v hv t t = ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k)) := by
  ext1 μ
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  rw [ContinuousLinearMap.id_apply, flowMarkov_apply,
    FortetMourierMeasure.map_apply (lipschitzWith_velocityFlow_any hv t t).continuous.measurable
      μ hA]
  congr 1; ext x; simp [velocityFlow_self]

theorem flowMarkov_comp {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t u : ℝ) :
    (flowMarkov v hv t u).comp (flowMarkov v hv s t) = flowMarkov v hv s u := by
  ext1 μ
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  have hm_tu : Measurable (velocityFlow v hv t u) :=
    (lipschitzWith_velocityFlow_any hv t u).continuous.measurable
  rw [ContinuousLinearMap.comp_apply, flowMarkov_apply, flowMarkov_apply, flowMarkov_apply,
    FortetMourierMeasure.map_apply hm_tu _ hA,
    FortetMourierMeasure.map_apply (lipschitzWith_velocityFlow_any hv s t).continuous.measurable
      μ (hm_tu hA),
    FortetMourierMeasure.map_apply (lipschitzWith_velocityFlow_any hv s u).continuous.measurable
      μ hA]
  congr 1; ext x; simp [velocityFlow_trans]

theorem flowMarkov_comp_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t u : ℝ) (μ : FortetMourierMeasure (DomainType d k)) :
    flowMarkov v hv t u (flowMarkov v hv s t μ) = flowMarkov v hv s u μ :=
  congrArg (fun T ↦ T μ) (flowMarkov_comp v hv s t u)

theorem flowMarkov_nonneg {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) {μ : FortetMourierMeasure (DomainType d k)} (hμ : 0 ≤ μ) :
    0 ≤ flowMarkov v hv s t μ :=
  FortetMourierMeasure.map_nonneg
    (lipschitzWith_velocityFlow_any hv s t).continuous.measurable hμ

theorem tvNorm_flowMarkov_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (μ : FortetMourierMeasure (DomainType d k)) :
    (flowMarkov v hv s t μ).tvNorm ≤ μ.tvNorm :=
  FortetMourierMeasure.tvNorm_map_le
    (lipschitzWith_velocityFlow_any hv s t).continuous.measurable μ

theorem tvNorm_flowMarkov_eq {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) (μ : FortetMourierMeasure (DomainType d k)) :
    (flowMarkov v hv s t μ).tvNorm = μ.tvNorm := by
  refine le_antisymm (tvNorm_flowMarkov_le v hv s t μ) ?_
  calc μ.tvNorm = (flowMarkov v hv s s μ).tvNorm := by
        rw [flowMarkov_self, ContinuousLinearMap.id_apply]
    _ = (flowMarkov v hv t s (flowMarkov v hv s t μ)).tvNorm := by rw [flowMarkov_comp_apply]
    _ ≤ (flowMarkov v hv s t μ).tvNorm := tvNorm_flowMarkov_le v hv t s _

theorem one_le_velocityFlowLipBoundAny {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (s t : ℝ) : 1 ≤ velocityFlowLipBoundAny v s t := by
  rw [velocityFlowLipBoundAny_def, Real.one_le_exp_iff]
  exact intervalIntegral.integral_nonneg (min_le_max (a := s) (b := t))
    fun τ _ ↦ velocityLipConst_nonneg v hv τ.toNNReal

theorem one_le_velocityFlowLipBound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) : 1 ≤ velocityFlowLipBound v s t := by
  rw [← velocityFlowLipBoundAny_of_le v hst]
  exact one_le_velocityFlowLipBoundAny hv s t

theorem opNorm_flowMarkov_le_any {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (s t : ℝ) : ‖flowMarkov v hv s t‖ ≤ velocityFlowLipBoundAny v s t := by
  refine (FortetMourierMeasure.opNorm_mapCLM_le (lipschitzWith_velocityFlow_any hv s t)).trans_eq ?_
  change max 1 (velocityFlowLipBoundAny v s t) = velocityFlowLipBoundAny v s t
  exact max_eq_right (one_le_velocityFlowLipBoundAny hv s t)

theorem opNorm_flowMarkov_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) : ‖flowMarkov v hv s t‖ ≤ velocityFlowLipBound v s t := by
  rw [← velocityFlowLipBoundAny_of_le v hst]
  exact opNorm_flowMarkov_le_any v hv s t

theorem norm_flowMarkov_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    {s t : ℝ} (hst : s ≤ t) (μ : FortetMourierMeasure (DomainType d k)) :
    ‖flowMarkov v hv s t μ‖ ≤ velocityFlowLipBound v s t * ‖μ‖ :=
  ((flowMarkov v hv s t).le_opNorm μ).trans
    (mul_le_mul_of_nonneg_right (opNorm_flowMarkov_le v hv hst) (norm_nonneg μ))

end FlowMarkov

section WeakTransport

/-- Spatially compactly supported jointly $C^1$ test function on `[t₀, T] × Ω` for forced linear
transport equations. -/
@[expose] def IsWeakTransportTestFun {d : ℕ} (k : DomainKind) (t₀ T : ℝ)
    (φ : ℝ → DomainType d k → ℝ) : Prop :=
  ContDiff ℝ 1 (fun p : ℝ × EuclideanDomain d ↦ φ p.1 (domainMk d k p.2)) ∧
    ∃ K : Set (DomainType d k), IsCompact K ∧ ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, φ s x = 0

theorem isWeakTransportTestFun_iff {d : ℕ} (k : DomainKind) (t₀ T : ℝ)
    (φ : ℝ → DomainType d k → ℝ) :
    IsWeakTransportTestFun k t₀ T φ ↔
      ContDiff ℝ 1 (fun p : ℝ × EuclideanDomain d ↦ φ p.1 (domainMk d k p.2)) ∧
        ∃ K : Set (DomainType d k), IsCompact K ∧ ∀ s ∈ Set.Icc t₀ T, ∀ x ∉ K, φ s x = 0 :=
  Iff.rfl

/-- Weak solution to the forced linear continuity equation
$\partial_t \mu_t + \mathrm{div}_x(v_t \mu_t) = \sigma_t$, $\mu_{t_0} = \nu$ on `[t₀, T]`. -/
@[expose] def IsWeakLinearTransportSolution {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d)
    (σ μ : ℝ → FortetMourierMeasure (DomainType d k)) (t₀ T : ℝ)
    (ν : FortetMourierMeasure (DomainType d k)) : Prop :=
  ContinuousOn μ (Set.Icc t₀ T) ∧
    μ t₀ = ν ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R) ∧
    ∀ φ : ℝ → DomainType d k → ℝ, IsWeakTransportTestFun k t₀ T φ →
      ∀ t ∈ Set.Icc t₀ T,
        (μ t).integral (φ t) - ν.integral (φ t₀) =
          (∫ s in t₀..t, (μ s).integral (fun x ↦
            deriv (fun u ↦ φ u x) s +
              (fderiv ℝ (fun y ↦ φ s (domainMk d k y)) (domainLift d k x))
                (v s.toNNReal x))) +
            ∫ s in t₀..t, (σ s).integral (φ s)

theorem isWeakLinearTransportSolution_iff {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d)
    (σ μ : ℝ → FortetMourierMeasure (DomainType d k)) (t₀ T : ℝ)
    (ν : FortetMourierMeasure (DomainType d k)) :
    IsWeakLinearTransportSolution v σ μ t₀ T ν ↔
      ContinuousOn μ (Set.Icc t₀ T) ∧
        μ t₀ = ν ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R) ∧
        ∀ φ : ℝ → DomainType d k → ℝ, IsWeakTransportTestFun k t₀ T φ →
          ∀ t ∈ Set.Icc t₀ T,
            (μ t).integral (φ t) - ν.integral (φ t₀) =
              (∫ s in t₀..t, (μ s).integral (fun x ↦
                deriv (fun u ↦ φ u x) s +
                  (fderiv ℝ (fun y ↦ φ s (domainMk d k y)) (domainLift d k x))
                    (v s.toNNReal x))) +
                ∫ s in t₀..t, (σ s).integral (φ s) :=
  Iff.rfl

end WeakTransport

section ReactionAssumptions

/-- Assumption `(A1)`: $(t, \mu) \mapsto f_t(\mu)$ is jointly continuous into
`FortetMourierMeasure Ω`. -/
@[expose] def SatisfiesA1 {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  Continuous (Function.uncurry f)

theorem satisfiesA1_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    SatisfiesA1 f ↔ Continuous (Function.uncurry f) :=
  Iff.rfl

/-- Repaired Assumption `(A2)`: $f_t$ is Lipschitz in Fortet–Mourier norm on TV balls
$\CM_R(\Omega)$, locally uniformly on $t \in [0, T]$. -/
@[expose] def SatisfiesA2 {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  ∀ T : ℝ≥0, ∀ R : ℝ, 0 < R →
    ∃ L : ℝ, 0 < L ∧ ∀ t ≤ T, ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
      μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖f t μ₁ - f t μ₂‖ ≤ L * ‖μ₁ - μ₂‖

theorem satisfiesA2_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    SatisfiesA2 f ↔
      ∀ T : ℝ≥0, ∀ R : ℝ, 0 < R →
        ∃ L : ℝ, 0 < L ∧ ∀ t ≤ T, ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
          μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖f t μ₁ - f t μ₂‖ ≤ L * ‖μ₁ - μ₂‖ :=
  Iff.rfl

/-- Literal pointwise Assumption `(A2)` (`main.tex:300-303`) with $L_R^f$ depending on $t$; recorded
for explicit counterexample refutation in `Counterexamples.lean` and `README.md`. -/
@[expose] def SatisfiesA2Pointwise {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  ∀ t : ℝ≥0, ∀ R : ℝ, 0 < R →
    ∃ L : ℝ, 0 < L ∧ ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
      μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖f t μ₁ - f t μ₂‖ ≤ L * ‖μ₁ - μ₂‖

theorem satisfiesA2Pointwise_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    SatisfiesA2Pointwise f ↔
      ∀ t : ℝ≥0, ∀ R : ℝ, 0 < R →
        ∃ L : ℝ, 0 < L ∧ ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
          μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖f t μ₁ - f t μ₂‖ ≤ L * ‖μ₁ - μ₂‖ :=
  Iff.rfl

theorem satisfiesA2Pointwise_of_satisfiesA2 {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : SatisfiesA2 f) : SatisfiesA2Pointwise f := fun t R hR ↦
  let ⟨L, hL, h⟩ := hf t R hR
  ⟨L, hL, fun μ₁ μ₂ h1 h2 ↦ h t le_rfl μ₁ μ₂ h1 h2⟩

/-- Assumption `(A3)`: TV norm bound on $\CM_R(\Omega)$ uniform in $t \ge 0$. -/
@[expose] def SatisfiesA3 {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
      μ.tvNorm ≤ R → (f t μ).tvNorm ≤ C

theorem satisfiesA3_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    SatisfiesA3 f ↔
      ∀ R : ℝ, 0 < R →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
          μ.tvNorm ≤ R → (f t μ).tvNorm ≤ C :=
  Iff.rfl

/-- Canonical monotone strictly positive TV growth function $R \mapsto C^f_R$ associated to
`(A3)`. -/
def reactionTVBound {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (_hf3 : SatisfiesA3 f) (R : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
    μ.tvNorm ≤ max R 1 → (f t μ).tvNorm ≤ C} + 1

theorem reactionTVBound_def {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (hf3 : SatisfiesA3 f) (R : ℝ) :
    reactionTVBound f hf3 R =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
        μ.tvNorm ≤ max R 1 → (f t μ).tvNorm ≤ C} + 1 := by
  rw [reactionTVBound]

private theorem reactionTVBound_set_nonempty {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf3 : SatisfiesA3 f) (R : ℝ) :
    {C : ℝ | 0 ≤ C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
      μ.tvNorm ≤ max R 1 → (f t μ).tvNorm ≤ C}.Nonempty := by
  obtain ⟨C, hC0, hC⟩ := hf3 (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  exact ⟨C, hC0.le, hC⟩

theorem reactionTVBound_pos {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf3 : SatisfiesA3 f) (R : ℝ) : 0 < reactionTVBound f hf3 R := by
  have hs : 0 ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
      μ.tvNorm ≤ max R 1 → (f t μ).tvNorm ≤ C} :=
    le_csInf (reactionTVBound_set_nonempty hf3 R) fun _ h ↦ h.1
  rw [reactionTVBound_def]; linarith

theorem reactionTVBound_monotone {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf3 : SatisfiesA3 f) : Monotone (reactionTVBound f hf3) := by
  intro R₁ R₂ hR
  let S : ℝ → Set ℝ := fun R ↦ {C : ℝ | 0 ≤ C ∧
    ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k), μ.tvNorm ≤ max R 1 → (f t μ).tvNorm ≤ C}
  have hbdd : BddBelow (S R₁) := ⟨0, fun _ hC ↦ hC.1⟩
  have hle : sInf (S R₁) ≤ sInf (S R₂) :=
    csInf_le_csInf hbdd (reactionTVBound_set_nonempty hf3 R₂) fun C hC ↦
      ⟨hC.1, fun t μ hμ ↦ hC.2 t μ (hμ.trans (max_le_max hR le_rfl))⟩
  rw [reactionTVBound_def, reactionTVBound_def]; linarith

theorem tvNorm_le_reactionTVBound {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf3 : SatisfiesA3 f) {R : ℝ} {t : ℝ≥0} {μ : FortetMourierMeasure (DomainType d k)}
    (hμ : μ.tvNorm ≤ R) : (f t μ).tvNorm ≤ reactionTVBound f hf3 R := by
  have hs : (f t μ).tvNorm ≤ sInf {C : ℝ | 0 ≤ C ∧
      ∀ t' : ℝ≥0, ∀ ν : FortetMourierMeasure (DomainType d k),
        ν.tvNorm ≤ max R 1 → (f t' ν).tvNorm ≤ C} :=
    le_csInf (reactionTVBound_set_nonempty hf3 R) fun C hC ↦
      hC.2 t μ (hμ.trans (le_max_left R 1))
  rw [reactionTVBound_def]; linarith

/-- Combined admissibility `(A1)`–`(A3)` (with locally uniform `(A2)`). -/
@[expose] def IsAdmissibleReaction {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  SatisfiesA1 f ∧ SatisfiesA2 f ∧ SatisfiesA3 f

theorem isAdmissibleReaction_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    IsAdmissibleReaction f ↔ SatisfiesA1 f ∧ SatisfiesA2 f ∧ SatisfiesA3 f :=
  Iff.rfl

/-- Literal combined `(A1)`, pointwise `(A2)`, and `(A3)` from `main.tex:299-308`. -/
@[expose] def IsPointwiseAdmissibleReaction {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  SatisfiesA1 f ∧ SatisfiesA2Pointwise f ∧ SatisfiesA3 f

theorem isPointwiseAdmissibleReaction_iff {d : ℕ} {k : DomainKind}
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    IsPointwiseAdmissibleReaction f ↔ SatisfiesA1 f ∧ SatisfiesA2Pointwise f ∧ SatisfiesA3 f :=
  Iff.rfl

/-- Repaired Assumption `(A2')` for `F : ℝ≥0 → M(Ω)_FM → BL(Ω)`: local Lipschitz in FM norm on TV
balls, locally uniformly on $t \in [0, T]$. -/
@[expose] def SatisfiesA2Prime {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    Prop :=
  ∀ T : ℝ≥0, ∀ R : ℝ, 0 < R →
    ∃ L : ℝ, 0 < L ∧ ∀ t ≤ T, ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
      μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖F t μ₁ - F t μ₂‖ ≤ L * ‖μ₁ - μ₂‖

theorem satisfiesA2Prime_iff {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    SatisfiesA2Prime F ↔
      ∀ T : ℝ≥0, ∀ R : ℝ, 0 < R →
        ∃ L : ℝ, 0 < L ∧ ∀ t ≤ T, ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
          μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖F t μ₁ - F t μ₂‖ ≤ L * ‖μ₁ - μ₂‖ :=
  Iff.rfl

/-- Literal pointwise Assumption `(A2')` (`main.tex:317-320`). -/
@[expose] def SatisfiesA2PrimePointwise {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    Prop :=
  ∀ t : ℝ≥0, ∀ R : ℝ, 0 < R →
    ∃ L : ℝ, 0 < L ∧ ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
      μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖F t μ₁ - F t μ₂‖ ≤ L * ‖μ₁ - μ₂‖

theorem satisfiesA2PrimePointwise_iff {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    SatisfiesA2PrimePointwise F ↔
      ∀ t : ℝ≥0, ∀ R : ℝ, 0 < R →
        ∃ L : ℝ, 0 < L ∧ ∀ μ₁ μ₂ : FortetMourierMeasure (DomainType d k),
          μ₁.tvNorm ≤ R → μ₂.tvNorm ≤ R → ‖F t μ₁ - F t μ₂‖ ≤ L * ‖μ₁ - μ₂‖ :=
  Iff.rfl

/-- Assumption `(A3')`: uniform sup-norm bound on `F t μ` on TV balls $\CM_R(\Omega)$. -/
@[expose] def SatisfiesA3Prime {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
      μ.tvNorm ≤ R → ‖(F t μ).toBoundedContinuousFunction‖ ≤ C

theorem satisfiesA3Prime_iff {d : ℕ} {k : DomainKind}
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    SatisfiesA3Prime F ↔
      ∀ R : ℝ, 0 < R →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
          μ.tvNorm ≤ R → ‖(F t μ).toBoundedContinuousFunction‖ ≤ C :=
  Iff.rfl

/-- Specific reaction form (2.7) (`eq:specific admiss non-linearity`):
$f_t(\mu) = p_t(\mu) + F_t(\mu) \cdot \mu$. -/
@[expose] def specificReaction {d : ℕ} {k : DomainKind}
    (p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k) :=
  fun t μ ↦ p t μ + FortetMourierMeasure.withDensityBoundedCLM (F t μ) μ

@[simp, grind =]
theorem specificReaction_apply {d : ℕ} {k : DomainKind}
    (p : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ)
    (t : ℝ≥0) (μ : FortetMourierMeasure (DomainType d k)) :
    specificReaction p F t μ = p t μ + FortetMourierMeasure.withDensityBoundedCLM (F t μ) μ :=
  rfl

end ReactionAssumptions

section MildSolutionsAndPicard

/-- **Definition 2.1**: Mild solution to Problem (P) on `[t₀, T]` with initial condition `ν`
at `t₀`. -/
@[expose] def IsMildSolutionOn {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ T : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) : Prop :=
  ContinuousOn μ (Set.Icc t₀ T) ∧
    μ t₀ = ν ∧
    (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R) ∧
    ∀ t ∈ Set.Icc t₀ T,
      μ t = flowMarkov v hv t₀ t ν +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s)))

theorem isMildSolutionOn_iff {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ T : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) :
    IsMildSolutionOn v hv f t₀ T ν μ ↔
      ContinuousOn μ (Set.Icc t₀ T) ∧
        μ t₀ = ν ∧
        (∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R) ∧
        ∀ t ∈ Set.Icc t₀ T,
          μ t = flowMarkov v hv t₀ t ν +
            measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
              (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) :=
  Iff.rfl

/-- Mild solution to Problem (P) on the half-open interval `[t₀, T*)` (where `T* : ℝ≥0∞` may be
`⊤`), bounded in TV norm on every compact subinterval `[t₀, T]` with `t₀ < T < T*`. -/
@[expose] def IsMildSolutionOnIco {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (Tstar : ℝ≥0∞) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) : Prop :=
  ENNReal.ofReal t₀ < Tstar ∧
    ∀ T : ℝ, t₀ < T → ENNReal.ofReal T < Tstar → IsMildSolutionOn v hv f t₀ T ν μ

theorem isMildSolutionOnIco_iff {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (Tstar : ℝ≥0∞) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) :
    IsMildSolutionOnIco v hv f t₀ Tstar ν μ ↔
      ENNReal.ofReal t₀ < Tstar ∧
        ∀ T : ℝ, t₀ < T → ENNReal.ofReal T < Tstar → IsMildSolutionOn v hv f t₀ T ν μ :=
  Iff.rfl

/-- The Picard space $C_{\nu, \delta}(I_\tau, \CM(\Omega)_\FM)$ inside
`I_τ →ᵇ FortetMourierMeasure Ω`. -/
@[expose] def picardBall {d : ℕ} {k : DomainKind} (t₀ τ : ℝ) (htau : 0 ≤ τ)
    (ν : FortetMourierMeasure (DomainType d k)) (δ : ℝ) :
    Set (Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :=
  {μ | μ ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩ = ν ∧
    ∀ t : Set.Icc t₀ (t₀ + τ), (μ t).tvNorm ≤ ν.tvNorm + δ}

@[simp, grind =]
theorem mem_picardBall_iff {d : ℕ} {k : DomainKind} (t₀ τ : ℝ) (htau : 0 ≤ τ)
    (ν : FortetMourierMeasure (DomainType d k)) (δ : ℝ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    μ ∈ picardBall t₀ τ htau ν δ ↔
      μ ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩ = ν ∧
        ∀ t : Set.Icc t₀ (t₀ + τ), (μ t).tvNorm ≤ ν.tvNorm + δ :=
  Iff.rfl

/-- Pointwise evaluation kernel for the standard Picard operator $\Psi_{t_0,\tau}$. -/
@[expose] def picardKernel {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) (t : ℝ) :
    FortetMourierMeasure (DomainType d k) :=
  flowMarkov v hv t₀ t ν +
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s)))

theorem picardKernel_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) (t : ℝ) :
    picardKernel v hv f t₀ ν μ t =
      flowMarkov v hv t₀ t ν +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) :=
  rfl

/-- Pointwise evaluation kernel for the $B$-dilated Picard operator $\Psi^B_{t_0,\tau}$ (4.30). -/
@[expose] def dilatedPicardKernel {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) (t : ℝ) :
    FortetMourierMeasure (DomainType d k) :=
  FortetMourierMeasure.opExp (-B) (t - t₀) (flowMarkov v hv t₀ t ν) +
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
      (fun s ↦ FortetMourierMeasure.opExp (-B) (t - s)
        (flowMarkov v hv s t (f s.toNNReal (μ s) + B (μ s))))

theorem dilatedPicardKernel_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    (t₀ : ℝ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : ℝ → FortetMourierMeasure (DomainType d k)) (t : ℝ) :
    dilatedPicardKernel v hv f B t₀ ν μ t =
      FortetMourierMeasure.opExp (-B) (t - t₀) (flowMarkov v hv t₀ t ν) +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ FortetMourierMeasure.opExp (-B) (t - s)
            (flowMarkov v hv s t (f s.toNNReal (μ s) + B (μ s)))) :=
  rfl

end MildSolutionsAndPicard

section PositivityAndLp

/-- Shifted-positivity condition (4.32) of Proposition 4.3. -/
@[expose] def SatisfiesShiftedPositivity {d : ℕ} (k : DomainKind)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    Prop :=
  ∀ R T : ℝ, 0 < R → 0 < T →
    ∃ c : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      ∀ μ : FortetMourierMeasure (DomainType d k), μ.tvNorm ≤ R → 0 ≤ f t μ + c • μ

theorem satisfiesShiftedPositivity_iff {d : ℕ} (k : DomainKind)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)) :
    SatisfiesShiftedPositivity k f ↔
      ∀ R T : ℝ, 0 < R → 0 < T →
        ∃ c : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
          ∀ μ : FortetMourierMeasure (DomainType d k), μ.tvNorm ≤ R → 0 ≤ f t μ + c • μ :=
  Iff.rfl

/-- Uniform boundedness condition (4.33) of Proposition 4.4 on all measures in $\CM_R(\Omega)$. -/
@[expose] def SatisfiesBoundedRateAll {d : ℕ} (k : DomainKind)
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    Prop :=
  ∀ R T : ℝ, 0 < R → 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      ∀ μ : FortetMourierMeasure (DomainType d k), μ.tvNorm ≤ R →
        ‖(F t μ).toBoundedContinuousFunction‖ ≤ C

theorem satisfiesBoundedRateAll_iff {d : ℕ} (k : DomainKind)
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    SatisfiesBoundedRateAll k F ↔
      ∀ R T : ℝ, 0 < R → 0 < T →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T →
          ∀ μ : FortetMourierMeasure (DomainType d k), μ.tvNorm ≤ R →
            ‖(F t μ).toBoundedContinuousFunction‖ ≤ C :=
  Iff.rfl

/-- Positivity-cone boundedness condition (29) (`cond:positivity condition 2`) of Theorem 4.1 on
$\CM^+_R(\Omega)$. -/
@[expose] def SatisfiesBoundedRateNonneg {d : ℕ} (k : DomainKind)
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    Prop :=
  ∀ R T : ℝ, 0 < R → 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      ∀ μ : FortetMourierMeasure (DomainType d k), 0 ≤ μ → μ.tvNorm ≤ R →
        ‖(F t μ).toBoundedContinuousFunction‖ ≤ C

theorem satisfiesBoundedRateNonneg_iff {d : ℕ} (k : DomainKind)
    (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) → BoundedLipschitzMap (DomainType d k) ℝ) :
    SatisfiesBoundedRateNonneg k F ↔
      ∀ R T : ℝ, 0 < R → 0 < T →
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T →
          ∀ μ : FortetMourierMeasure (DomainType d k), 0 ≤ μ → μ.tvNorm ≤ R →
            ‖(F t μ).toBoundedContinuousFunction‖ ≤ C :=
  Iff.rfl

/-- Signed measure with density in $L^1(\Omega,\lambda) \cap L^p(\Omega,\lambda)$. -/
@[expose] def IsAcSignedLp (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) : Prop :=
  ∃ u : DomainType d k → ℝ,
    Integrable u (domainLebesgue d k) ∧
    MemLp u p (domainLebesgue d k) ∧
    μ = FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u)

theorem isAcSignedLp_iff (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) :
    IsAcSignedLp d k p μ ↔
      ∃ u : DomainType d k → ℝ,
        Integrable u (domainLebesgue d k) ∧
        MemLp u p (domainLebesgue d k) ∧
        μ = FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u) :=
  Iff.rfl

/-- Positive measure with density in $L^1_+(\Omega,\lambda) \cap L^p_+(\Omega,\lambda)$. -/
@[expose] def IsAcNonnegLp (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) : Prop :=
  ∃ u : DomainType d k → ℝ, ∃ hu : MemLpNonneg (domainLebesgue d k) p u,
    μ = FortetMourierMeasure.ofFiniteMeasure
      (densityFiniteMeasure (domainLebesgue d k) u hu.integrable hu.ae_nonneg)

theorem isAcNonnegLp_iff (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) :
    IsAcNonnegLp d k p μ ↔
      ∃ u : DomainType d k → ℝ, ∃ hu : MemLpNonneg (domainLebesgue d k) p u,
        μ = FortetMourierMeasure.ofFiniteMeasure
          (densityFiniteMeasure (domainLebesgue d k) u hu.integrable hu.ae_nonneg) :=
  Iff.rfl

theorem isAcSignedLp_of_isAcNonnegLp {d : ℕ} {k : DomainKind} {p : ℝ≥0∞}
    {μ : FortetMourierMeasure (DomainType d k)} (hμ : IsAcNonnegLp d k p μ) :
    IsAcSignedLp d k p μ := by
  rcases hμ with ⟨u, hu, rfl⟩
  refine ⟨u, hu.integrable, hu.memLp, ?_⟩
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  rw [FortetMourierMeasure.ofFiniteMeasure_apply _ hA, densityFiniteMeasure_toMeasure,
    FortetMourierMeasure.ofSignedMeasure_apply, withDensityᵥ_apply hu.integrable hA]
  have hf := isFiniteMeasure_withDensity_ofReal_of_integrable (domainLebesgue d k) hu.integrable
  have hl := ofReal_integral_eq_lintegral_ofReal (hu.integrable.integrableOn (s := A))
    (ae_restrict_of_ae (s := A) hu.ae_nonneg)
  rw [Measure.real, withDensity_apply' _ A]
  have hne : ∫⁻ x in A, ENNReal.ofReal (u x) ∂domainLebesgue d k ≠ ⊤ := by
    rw [← withDensity_apply' _ A]
    exact measure_ne_top _ A
  rw [← hl, ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hu.ae_nonneg))]

theorem isAcNonnegLp_iff_isAcSignedLp_and_nonneg {d : ℕ} {k : DomainKind} {p : ℝ≥0∞}
    {μ : FortetMourierMeasure (DomainType d k)} :
    IsAcNonnegLp d k p μ ↔ IsAcSignedLp d k p μ ∧ 0 ≤ μ := by
  refine ⟨fun h ↦ ⟨isAcSignedLp_of_isAcNonnegLp h, ?_⟩, fun ⟨⟨u, hu_int, hu_lp, hμ⟩, hnon⟩ ↦ ?_⟩
  · rcases h with ⟨_, _, rfl⟩
    exact FortetMourierMeasure.ofFiniteMeasure_nonneg _
  · have hu0 : 0 ≤ᵐ[domainLebesgue d k] u := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hu_int fun A hA _ ↦ ?_
      have hA0 := (FortetMourierMeasure.nonneg_iff.mp hnon) A hA
      rw [hμ, FortetMourierMeasure.ofSignedMeasure_apply, withDensityᵥ_apply hu_int hA] at hA0
      exact hA0
    refine ⟨u, ⟨hu_int, hu_lp, hu0⟩, ?_⟩
    rw [hμ]
    refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
    rw [FortetMourierMeasure.ofFiniteMeasure_apply _ hA, densityFiniteMeasure_toMeasure,
      FortetMourierMeasure.ofSignedMeasure_apply, withDensityᵥ_apply hu_int hA]
    have hl := ofReal_integral_eq_lintegral_ofReal (hu_int.integrableOn (s := A))
      (ae_restrict_of_ae (s := A) hu0)
    rw [Measure.real, withDensity_apply' _ A, ← hl,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hu0))]

/-- Convention $\|\mu\|_{L^p(\lambda)} \in [0, \infty]$: equal to `eLpNorm u p λ` when `μ = u dλ`
with $u \in L^1(\lambda)$, and $\infty$ otherwise (`main.tex:829`). -/
def measureLpENorm (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (∃ u : DomainType d k → ℝ, Integrable u (domainLebesgue d k) ∧
      μ = FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u))
    (Classical.propDecidable _)
    (fun h ↦ eLpNorm h.choose p (domainLebesgue d k))
    (fun _ ↦ ⊤)

theorem measureLpENorm_def (d : ℕ) (k : DomainKind) (p : ℝ≥0∞)
    (μ : FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p μ =
      @dite ℝ≥0∞ (∃ u : DomainType d k → ℝ, Integrable u (domainLebesgue d k) ∧
          μ = FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u))
        (Classical.propDecidable _)
        (fun h ↦ eLpNorm h.choose p (domainLebesgue d k))
        (fun _ ↦ ⊤) := by
  rw [measureLpENorm]

theorem measureLpENorm_ofSignedMeasure_withDensityᵥ {d : ℕ} {k : DomainKind} (p : ℝ≥0∞)
    {u : DomainType d k → ℝ} (hu : Integrable u (domainLebesgue d k)) :
    measureLpENorm d k p
        (FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u)) =
      eLpNorm u p (domainLebesgue d k) := by
  classical
  have hex : ∃ w : DomainType d k → ℝ, Integrable w (domainLebesgue d k) ∧
      FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u) =
        FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ w) :=
    ⟨u, hu, rfl⟩
  rw [measureLpENorm_def]; split_ifs
  have hw := hex.choose_spec
  have hvs : (domainLebesgue d k).withDensityᵥ u =
      (domainLebesgue d k).withDensityᵥ hex.choose := by
    have := congrArg FortetMourierMeasure.toSignedMeasure hw.2
    simpa only [FortetMourierMeasure.toSignedMeasure_ofSignedMeasure] using this
  exact eLpNorm_congr_ae ((hu.withDensityᵥ_eq_iff hw.1).mp hvs).symm

theorem measureLpENorm_ofFiniteMeasure_density {d : ℕ} {k : DomainKind} (p : ℝ≥0∞)
    {u : DomainType d k → ℝ} (hu : Integrable u (domainLebesgue d k))
    (hu0 : 0 ≤ᵐ[domainLebesgue d k] u) :
    measureLpENorm d k p (FortetMourierMeasure.ofFiniteMeasure
        (densityFiniteMeasure (domainLebesgue d k) u hu hu0)) =
      eLpNorm u p (domainLebesgue d k) := by
  have heq : FortetMourierMeasure.ofFiniteMeasure
      (densityFiniteMeasure (domainLebesgue d k) u hu hu0) =
        FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u) := by
    refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
    rw [FortetMourierMeasure.ofFiniteMeasure_apply _ hA, densityFiniteMeasure_toMeasure,
      FortetMourierMeasure.ofSignedMeasure_apply, withDensityᵥ_apply hu hA]
    have hl := ofReal_integral_eq_lintegral_ofReal (hu.integrableOn (s := A))
      (ae_restrict_of_ae (s := A) hu0)
    rw [Measure.real, withDensity_apply' _ A, ← hl,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hu0))]
  rw [heq, measureLpENorm_ofSignedMeasure_withDensityᵥ p hu]

theorem measureLpENorm_lt_top_iff {d : ℕ} {k : DomainKind} {p : ℝ≥0∞}
    {μ : FortetMourierMeasure (DomainType d k)} :
    measureLpENorm d k p μ < ⊤ ↔ IsAcSignedLp d k p μ := by
  classical
  rw [measureLpENorm_def]; split_ifs with hex
  · refine ⟨fun hlt ↦ ⟨hex.choose, hex.choose_spec.1, memLp_iff.mpr hlt, hex.choose_spec.2⟩,
      fun ⟨u, hu_int, hu_lp, hμ⟩ ↦ ?_⟩
    have hvs : (domainLebesgue d k).withDensityᵥ u =
        (domainLebesgue d k).withDensityᵥ hex.choose := by
      have := congrArg FortetMourierMeasure.toSignedMeasure (hμ.symm.trans hex.choose_spec.2)
      simpa only [FortetMourierMeasure.toSignedMeasure_ofSignedMeasure] using this
    rw [← eLpNorm_congr_ae ((hu_int.withDensityᵥ_eq_iff hex.choose_spec.1).mp hvs)]
    exact hu_lp.eLpNorm_lt_top
  · simp only [lt_self_iff_false, false_iff]
    rintro ⟨u, hu_int, _, hμ⟩
    exact hex ⟨u, hu_int, hμ⟩

theorem measureLpENorm_add_le {d : ℕ} {k : DomainKind} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν : FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p (μ + ν) ≤ measureLpENorm d k p μ + measureLpENorm d k p ν := by
  rcases eq_or_ne (measureLpENorm d k p μ) ⊤ with hμ | hμ
  · simp [hμ]
  rcases eq_or_ne (measureLpENorm d k p ν) ⊤ with hν | hν
  · simp [hν]
  obtain ⟨u, hu_int, _, rfl⟩ := measureLpENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hμ)
  obtain ⟨w, hw_int, _, rfl⟩ := measureLpENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hν)
  have hadd : FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u) +
      FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ w) =
        FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ (u + w)) := by
    apply FortetMourierMeasure.ext
    rw [FortetMourierMeasure.toSignedMeasure_add,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_add hu_int hw_int]
  rw [hadd, measureLpENorm_ofSignedMeasure_withDensityᵥ p (hu_int.add hw_int),
    measureLpENorm_ofSignedMeasure_withDensityᵥ p hu_int,
    measureLpENorm_ofSignedMeasure_withDensityᵥ p hw_int]
  exact eLpNorm_add_le hp

theorem measureLpENorm_smul_le {d : ℕ} {k : DomainKind} (p : ℝ≥0∞) (c : ℝ)
    (μ : FortetMourierMeasure (DomainType d k)) :
    measureLpENorm d k p (c • μ) ≤ ‖c‖ₑ * measureLpENorm d k p μ := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : FortetMourierMeasure (DomainType d k)) =
        FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ 0) := by
      apply FortetMourierMeasure.ext
      rw [FortetMourierMeasure.toSignedMeasure_zero,
        FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_zero]
    rw [zero_smul, eNorm_zero, zero_mul, h0,
      measureLpENorm_ofSignedMeasure_withDensityᵥ p (integrable_zero _ _ _)]
    simp
  rcases eq_or_ne (measureLpENorm d k p μ) ⊤ with hμ | hμ
  · rw [hμ, ENNReal.mul_top (by simp [hc])]
    exact le_top
  obtain ⟨u, hu_int, _, rfl⟩ := measureLpENorm_lt_top_iff.mp (lt_top_iff_ne_top.mpr hμ)
  have hsm : c • FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ u) =
      FortetMourierMeasure.ofSignedMeasure ((domainLebesgue d k).withDensityᵥ (c • u)) := by
    apply FortetMourierMeasure.ext
    rw [FortetMourierMeasure.toSignedMeasure_smul,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure,
      FortetMourierMeasure.toSignedMeasure_ofSignedMeasure, withDensityᵥ_smul]
  rw [hsm, measureLpENorm_ofSignedMeasure_withDensityᵥ p (hu_int.smul c),
    measureLpENorm_ofSignedMeasure_withDensityᵥ p hu_int, eLpNorm_const_smul]

/-- Assumption `(A4_p)`: $f_t$ maps $L^1(\lambda) \cap L^p(\lambda)$ into itself for all
$t \ge 0$ and is $L^p$-bounded, locally uniformly in time (`main.tex:832-840`). -/
@[expose] def SatisfiesA4p (d : ℕ) (k : DomainKind)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (p : ℝ≥0∞) : Prop :=
  (∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
    IsAcSignedLp d k p μ → IsAcSignedLp d k p (f t μ)) ∧
  ∀ t' t : ℝ≥0, ∀ r : ℝ, t' < t → 0 < r →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ≥0, t' ≤ s → s ≤ t →
      ∀ μ : FortetMourierMeasure (DomainType d k),
        IsAcSignedLp d k p μ → measureLpENorm d k p μ ≤ ENNReal.ofReal r →
          measureLpENorm d k p (f s μ) ≤ ENNReal.ofReal B

theorem satisfiesA4p_iff (d : ℕ) (k : DomainKind)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (p : ℝ≥0∞) :
    SatisfiesA4p d k f p ↔
      (∀ t : ℝ≥0, ∀ μ : FortetMourierMeasure (DomainType d k),
        IsAcSignedLp d k p μ → IsAcSignedLp d k p (f t μ)) ∧
      ∀ t' t : ℝ≥0, ∀ r : ℝ, t' < t → 0 < r →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ≥0, t' ≤ s → s ≤ t →
          ∀ μ : FortetMourierMeasure (DomainType d k),
            IsAcSignedLp d k p μ → measureLpENorm d k p μ ≤ ENNReal.ofReal r →
              measureLpENorm d k p (f s μ) ≤ ENNReal.ofReal B :=
  Iff.rfl

/-- The flow divergence $L^p$-growth factor $D^{v,p}_{s,t}$ (`main.tex:843`):
$D^{v,p}_{s,t} = \exp\bigl(\frac{1}{q}\int_s^t \|[\mathrm{div}_x v_\tau]^-\|_\infty\,d\tau\bigr)$
with $\frac{1}{p} + \frac{1}{q} = 1$. -/
@[expose] def flowDivLpFactor {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (p : ℝ≥0∞) (s t : ℝ) : ℝ :=
  Real.exp (((ENNReal.conjExponent p)⁻¹).toReal * ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal)

theorem flowDivLpFactor_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (p : ℝ≥0∞) (s t : ℝ) :
    flowDivLpFactor v p s t =
      Real.exp (((ENNReal.conjExponent p)⁻¹).toReal *
        ∫ τ in s..t, velocityDivNegNorm v τ.toNNReal) :=
  rfl

theorem one_le_flowDivLpFactor {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (p : ℝ≥0∞) {s t : ℝ} (hst : s ≤ t) :
    1 ≤ flowDivLpFactor v p s t := by
  rw [flowDivLpFactor_def, Real.one_le_exp_iff]
  refine mul_nonneg ENNReal.toReal_nonneg ?_
  exact intervalIntegral.integral_nonneg hst fun τ _ ↦ velocityDivNegNorm_nonneg v τ.toNNReal

theorem flowDivLpFactor_mono_left {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (p : ℝ≥0∞) {s₁ s₂ : ℝ} (t : ℝ) (hs : s₁ ≤ s₂) :
    flowDivLpFactor v p s₂ t ≤ flowDivLpFactor v p s₁ t := by
  rw [flowDivLpFactor_def, flowDivLpFactor_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hint1 : IntervalIntegrable (fun τ ↦ velocityDivNegNorm v τ.toNNReal) volume s₁ s₂ :=
    ((continuous_velocityDivNegNorm hv).comp continuous_real_toNNReal).intervalIntegrable s₁ s₂
  have hint2 : IntervalIntegrable (fun τ ↦ velocityDivNegNorm v τ.toNNReal) volume s₂ t :=
    ((continuous_velocityDivNegNorm hv).comp continuous_real_toNNReal).intervalIntegrable s₂ t
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnon : 0 ≤ ∫ τ in s₁..s₂, velocityDivNegNorm v τ.toNNReal :=
    intervalIntegral.integral_nonneg hs fun τ _ ↦ velocityDivNegNorm_nonneg v τ.toNNReal
  linarith

end PositivityAndLp

end Papers.arxiv_2501_18026

end
