module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Optimization.Minimax.ParametricEnvelope
public import Papers.arxiv_2511_01500.LagrangianVerification

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Dual Functional `W(λ)`, Differentiability `DW(λ)(μ)`, and Strong Duality

Formalization of the dual functional `W(λ)`, its strong concavity and unique maximizer `λ̄`, its
Fréchet and Gâteaux differentials `DW(λ)(μ)` ((12)), strong duality at `λ̄`, and a
concrete two-mode water-heater non-vacuity witness in Section III.D (lines
267–317) of `main.tex` (with standard Lean axioms):

1. **Dual functional `W(λ)` ((8)), strong concavity & unique maximizer `λ̄`**:
   `MeanFieldPDMP.dualFn`, `MeanFieldPDMP.abs_expectHJBInit_sub_le`,
   `MeanFieldPDMP.dualFn_le_meanFieldLagrangian`,
   `MeanFieldPDMP.meanFieldLagrangian_eq_dualFn_of_opt`, `MeanFieldPDMP.dualFn_eq_inf_lagrangian`,
   `MeanFieldPDMP.concaveOn_expectHJBInit`, `MeanFieldPDMP.strongConcaveOn_dualFn`,
   `MeanFieldPDMP.continuous_dualFn`, `MeanFieldPDMP.existsUnique_isMaxOn_dualFn`,
   `MeanFieldPDMP.dualMax`, `MeanFieldPDMP.isMaxOn_dualMax`,
   `MeanFieldPDMP.eq_dualMax_of_isMaxOn`, and `MeanFieldPDMP.quadratic_growth_dualFn_sub_dualMax`.
2. **Gâteaux & Fréchet differential `DW(λ)(μ)` ((12)) & strong duality**:
   `MeanFieldPDMP.dualGateauxDeriv`, `MeanFieldPDMP.dualGateauxDeriv_eq_integral`,
   `MeanFieldPDMP.hasFDerivAt_dualFn`, `MeanFieldPDMP.hasGateauxDeriv_dualFn`,
   `MeanFieldPDMP.strong_duality_and_feasibility_at_dualMax`,
   `MeanFieldPDMP.meanFieldCost_opt_le_of_dualMax`, and
   `MeanFieldPDMP.strong_duality_zero_jump_witness`.

## Source correspondence

- `main.tex`, Section III.D (lines 267–317):
  dual functional (8), dual optimizer characterization
  (9)–(11), and Gâteaux differential (12).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Dual Functional `W(λ)` (`\eqref{e:WL1L2}`), Strong Concavity, and Unique Maximizer -/

section DualFunctional

private lemma continuous_discrete_prod_dual {I : Type*} {F : DiscreteIdx I → ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, Continuous (F d)) :
    Continuous (fun x : DiscreteIdx I × ℝ ↦ F x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d, θ⟩
  have hnhds : ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (d, θ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hres : ContinuousOn (fun z : DiscreteIdx I × ℝ ↦ F z.1 z.2)
      ({d} ×ˢ (Set.univ : Set ℝ)) := by
    refine ((hF d).comp continuous_snd).continuousOn.congr fun z hz ↦ ?_
    have hd : z.1 = d := hz.1
    simp [hd]
  exact hres.continuousAt hnhds

/-- Dual functional `W(λ) = -F⋆(λ) + 𝔼_{m₀}[φ[λ](0, X₀)]` (`\eqref{e:WL1L2}`, lines 275–280). -/
def dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (f : ℝ → ℝ → ℝ) (m₀ : WassersteinState I) (lam : L2Interval T) : ℝ :=
  -aggCostConj T f lam + expectHJBInit h m₀ lam

/-- Defining formula for `dualFn`. -/
theorem dualFn_def {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (f : ℝ → ℝ → ℝ) (m₀ : WassersteinState I) (lam : L2Interval T) :
    dualFn h f m₀ lam = -aggCostConj T f lam + expectHJBInit h m₀ lam := by rfl

/-- Evaluation lemma for `dualFn`. -/
@[simp, grind =]
theorem dualFn_apply {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (f : ℝ → ℝ → ℝ) (m₀ : WassersteinState I) (lam : L2Interval T) :
    dualFn h f m₀ lam = -aggCostConj T f lam + expectHJBInit h m₀ lam := by rfl

/-- Pointwise stability of `expectHJBInit h m₀` with respect to
`‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖`. -/
theorem abs_expectHJBInit_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (m₀ : WassersteinState I) (lam₁ lam₂ : L2Interval T) :
    |expectHJBInit h m₀ lam₁ - expectHJBInit h m₀ lam₂| ≤
      ‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ := by
  let μ₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ) :=
    (m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ))
  have hint1 : Integrable (fun x : DiscreteIdx I × ℝ ↦
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₁) 0
        ((equivDiscreteIdx I).symm x.1) x.2) μ₀ :=
    Integrable.of_bound
      ((continuous_discrete_prod_dual
        (F := fun d θ ↦ extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₁) 0
          ((equivDiscreteIdx I).symm d) θ) fun d ↦
        (continuous_extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₁)
          ((equivDiscreteIdx I).symm d)).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ‖hjbValueFn h lam₁‖
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, extendHJBValue_def] using
          ContinuousMap.norm_coe_le_norm (hjbValueFn h lam₁) _)
  have hint2 : Integrable (fun x : DiscreteIdx I × ℝ ↦
      extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₂) 0
        ((equivDiscreteIdx I).symm x.1) x.2) μ₀ :=
    Integrable.of_bound
      ((continuous_discrete_prod_dual
        (F := fun d θ ↦ extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₂) 0
          ((equivDiscreteIdx I).symm d) θ) fun d ↦
        (continuous_extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₂)
          ((equivDiscreteIdx I).symm d)).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ‖hjbValueFn h lam₂‖
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, extendHJBValue_def] using
          ContinuousMap.norm_coe_le_norm (hjbValueFn h lam₂) _)
  rw [expectHJBInit_apply, expectHJBInit_apply, ← integral_sub hint1 hint2]
  calc |∫ x, (extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₁) 0
          ((equivDiscreteIdx I).symm x.1) x.2 -
        extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₂) 0
          ((equivDiscreteIdx I).symm x.1) x.2) ∂μ₀|
      ≤ ∫ x, |extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₁) 0
          ((equivDiscreteIdx I).symm x.1) x.2 -
        extendHJBValue h.nonneg_T h.theta_le (hjbValueFn h lam₂) 0
          ((equivDiscreteIdx I).symm x.1) x.2| ∂μ₀ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, ‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ ∂μ₀ := by
        refine integral_mono (hint1.sub hint2).norm (integrable_const _) fun x ↦ ?_
        simpa only [Real.norm_eq_abs, extendHJBValue_def, ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm (hjbValueFn h lam₁ - hjbValueFn h lam₂) _
    _ = ‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ := by simp [μ₀]

/-- Lower bound `dualFn h f m₀ lam ≤ meanFieldLagrangian T f p l c g α v m lam` for every
admissible control `α`, controlled PDMP law `m`, and `v ∈ L²([0, T])`. -/
theorem dualFn_le_meanFieldLagrangian {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m₀ : WassersteinState I} {m : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m)
    (v : L2Interval T) :
    dualFn h f m₀ lam ≤ meanFieldLagrangian T f p l c g α v m lam := by
  have h1 := trajDualCost_ge_expectHJBInit h lam hp_cont hp_bdd hver hα hm
  have h2 : aggCost T f (dualOptConsumption T f lam) - inner ℝ (dualOptConsumption T f lam) lam ≤
      aggCost T f v - inner ℝ v lam :=
    isMinOn_aggCost_sub_inner_dualOptConsumption hf lam (Set.mem_univ v)
  rw [dualFn_apply, aggCostConj_eq hf lam, meanFieldLagrangian_apply]
  linarith

/-- Attainment of `dualFn` by `meanFieldLagrangian` at `(dualOptControl h lam, mStar,
dualOptConsumption T f lam)`. -/
theorem meanFieldLagrangian_eq_dualFn_of_opt {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {m₀ : WassersteinState I} {mStar : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    meanFieldLagrangian T f p l c g (dualOptControl h lam)
        (dualOptConsumption T f lam) mStar lam =
      dualFn h f m₀ lam := by
  rw [meanFieldLagrangian_apply,
    trajDualCost_eq_expectHJBInit_of_dualOptControl h lam hp_cont hp_bdd hver hm,
    dualFn_apply, aggCostConj_eq hf lam]
  ring

/-- Dual functional characterization (`\eqref{e:WL1L2}`): `dualFn h f m₀ lam` equals the infimum
of `meanFieldLagrangian` over admissible `(α, m)` and `v ∈ L²([0, T])`. -/
theorem dualFn_eq_inf_lagrangian {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (lam : L2Interval T)
    {ψ : ℝ → I → ℝ → ℝ} (hver : IsSmoothHJBVerifier h lam ψ)
    {m₀ : WassersteinState I} {mStar : FlowLawPath I T}
    (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    dualFn h f m₀ lam =
      sInf {r : ℝ | ∃ (α : ControlMap I T) (m : FlowLawPath I T) (v : L2Interval T),
        α ∈ admissibleControlSet I T ∧ IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m ∧
        r = meanFieldLagrangian T f p l c g α v m lam} := by
  let S : Set ℝ := {r : ℝ | ∃ (α : ControlMap I T) (m : FlowLawPath I T) (v : L2Interval T),
    α ∈ admissibleControlSet I T ∧ IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m ∧
    r = meanFieldLagrangian T f p l c g α v m lam}
  have hmem : dualFn h f m₀ lam ∈ S :=
    ⟨dualOptControl h lam, mStar, dualOptConsumption T f lam,
      dualOptControl_mem_admissibleControlSet h lam, hm,
      (meanFieldLagrangian_eq_dualFn_of_opt h hf hp_cont hp_bdd lam hver hm).symm⟩
  have hlb : ∀ r ∈ S, dualFn h f m₀ lam ≤ r := by
    rintro r ⟨α, m, v, hα, hm', rfl⟩
    exact dualFn_le_meanFieldLagrangian h hf hp_cont hp_bdd lam hver hα hm' v
  exact le_antisymm (le_csInf ⟨dualFn h f m₀ lam, hmem⟩ hlb)
    (csInf_le ⟨dualFn h f m₀ lam, hlb⟩ hmem)

/-- Concavity of `lam ↦ expectHJBInit h m₀ lam` on `L²([0, T])` as the pointwise infimum of
affine trajectory dual costs `lam ↦ trajDualCost T p l c g α m lam`. -/
theorem concaveOn_expectHJBInit {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    ConcaveOn ℝ Set.univ (expectHJBInit h m₀) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b' ha hb hab ↦ ?_⟩
  set lam := a • lam₁ + b' • lam₂
  obtain ⟨ψ, mStar, hver_lam, hmStar⟩ := hver lam
  have hα := dualOptControl_mem_admissibleControlSet h lam
  have hle1 : expectHJBInit h m₀ lam₁ ≤
      trajDualCost T p l c g (dualOptControl h lam) mStar lam₁ := by
    obtain ⟨ψ₁, _, hver₁, _⟩ := hver lam₁
    exact trajDualCost_ge_expectHJBInit h lam₁ hp_cont hp_bdd hver₁ hα hmStar
  have hle2 : expectHJBInit h m₀ lam₂ ≤
      trajDualCost T p l c g (dualOptControl h lam) mStar lam₂ := by
    obtain ⟨ψ₂, _, hver₂, _⟩ := hver lam₂
    exact trajDualCost_ge_expectHJBInit h lam₂ hp_cont hp_bdd hver₂ hα hmStar
  have heq_opt := trajDualCost_eq_expectHJBInit_of_dualOptControl h lam hp_cont hp_bdd
    hver_lam hmStar
  have haff : a * trajDualCost T p l c g (dualOptControl h lam) mStar lam₁ +
      b' * trajDualCost T p l c g (dualOptControl h lam) mStar lam₂ =
      trajDualCost T p l c g (dualOptControl h lam) mStar lam := by
    simp only [trajDualCost_apply, lam, inner_add_right, real_inner_smul_right]
    calc a * (indivLawCost T l c g (dualOptControl h lam) mStar +
            inner ℝ (aggConsumptionProfile T p mStar) lam₁) +
          b' * (indivLawCost T l c g (dualOptControl h lam) mStar +
            inner ℝ (aggConsumptionProfile T p mStar) lam₂)
        = (a + b') * indivLawCost T l c g (dualOptControl h lam) mStar +
            (a * inner ℝ (aggConsumptionProfile T p mStar) lam₁ +
              b' * inner ℝ (aggConsumptionProfile T p mStar) lam₂) := by ring
      _ = indivLawCost T l c g (dualOptControl h lam) mStar +
            (a * inner ℝ (aggConsumptionProfile T p mStar) lam₁ +
              b' * inner ℝ (aggConsumptionProfile T p mStar) lam₂) := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith

/-- `(1 / L_f)`-strong concavity of the dual functional `W(λ)` on `L²([0, T])`. -/
theorem strongConcaveOn_dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    StrongConcaveOn Set.univ (1 / L_f) (dualFn h f m₀) := by
  have hsc := strongConcaveOn_neg_aggCostConj hf
  have hconc := concaveOn_expectHJBInit h hp_cont hp_bdd m₀ hver
  refine ⟨convex_univ, fun lam₁ hx lam₂ hy a b' ha hb hab ↦ ?_⟩
  have h1 := hsc.2 hx hy ha hb hab
  have h2 := hconc.2 hx hy ha hb hab
  simp only [dualFn_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Continuity of `dualFn h f m₀` on `L²([0, T])`. -/
theorem continuous_dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (m₀ : WassersteinState I) :
    Continuous (dualFn h f m₀) := by
  have hcont_conj : Continuous (fun lam : L2Interval T ↦ -aggCostConj T f lam) :=
    (hasLipschitzGrad_aggCostConj hf).continuous.neg
  have hcont_init : Continuous (expectHJBInit h m₀) := by
    rw [continuous_iff_continuousAt]
    intro lam₀
    obtain ⟨C_lip, hC_nn, hlip⟩ :=
      exists_lipschitz_hjbValueFn h (by positivity : 0 ≤ ‖lam₀‖ + 1)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (C_lip + 1)), lt_min zero_lt_one (by positivity), fun {lam} hdist ↦ ?_⟩
    have hlam₀_le : ‖lam₀‖ ≤ ‖lam₀‖ + 1 := by linarith
    have hlam_le : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      have htri : ‖lam‖ ≤ ‖lam₀‖ + ‖lam - lam₀‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (lam - lam₀) lam₀ |>.trans_eq (add_comm _ _)
      have hd1 : ‖lam - lam₀‖ < 1 := by
        simpa only [dist_eq_norm] using hdist.trans_le (min_le_left _ _)
      linarith
    rw [Real.dist_eq]
    calc |expectHJBInit h m₀ lam - expectHJBInit h m₀ lam₀|
        ≤ ‖hjbValueFn h lam - hjbValueFn h lam₀‖ := abs_expectHJBInit_sub_le h m₀ lam lam₀
      _ ≤ C_lip * ‖lam - lam₀‖ := hlip hlam_le hlam₀_le
      _ ≤ (C_lip + 1) * ‖lam - lam₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_lip + 1) * (ε / (C_lip + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          simpa only [dist_eq_norm] using hdist.trans_le (min_le_right _ _)
      _ = ε := by field_simp [(by positivity : C_lip + 1 ≠ 0)]
  exact hcont_conj.add hcont_init

/-- Existence and uniqueness of the global dual maximizer `λ̄ ∈ L²([0, T])` (`Section III.D`,
lines 282–285). -/
theorem existsUnique_isMaxOn_dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    ∃! lamStar : L2Interval T, IsMaxOn (dualFn h f m₀) Set.univ lamStar := by
  have hsc_neg : StrongConvexOn Set.univ (1 / L_f) (fun lam ↦ -dualFn h f m₀ lam) :=
    (strongConcaveOn_dualFn h hf hp_cont hp_bdd m₀ hver).neg
  have hlsc : LowerSemicontinuousOn (fun lam ↦ -dualFn h f m₀ lam) Set.univ :=
    (continuous_dualFn h hf m₀).neg.continuousOn.lowerSemicontinuousOn
  obtain ⟨lamStar, ⟨_, hmin⟩, huniq⟩ :=
    PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed isClosed_univ
      Set.univ_nonempty (one_div_pos.2 hf.pos_L) hsc_neg hlsc
  refine ⟨lamStar, fun lam _ ↦ neg_le_neg_iff.1 (hmin (Set.mem_univ lam)), fun lam hmax ↦ ?_⟩
  exact huniq lam ⟨Set.mem_univ lam, fun y _ ↦ neg_le_neg_iff.2 (hmax (Set.mem_univ y))⟩

/-- Canonical global dual maximizer `λ̄ = argmax_{λ ∈ L²([0, T])} W(λ)`. -/
def dualMax {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (f : ℝ → ℝ → ℝ) (m₀ : WassersteinState I) : L2Interval T := by
  classical
  exact dite (∃ lamStar : L2Interval T, IsMaxOn (dualFn h f m₀) Set.univ lamStar)
    (fun hex ↦ Classical.choose hex)
    (fun _ ↦ 0)

/-- Defining formula for `dualMax`. -/
theorem dualMax_def {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (f : ℝ → ℝ → ℝ) (m₀ : WassersteinState I) :
    dualMax h f m₀ = by
      classical
      exact dite (∃ lamStar : L2Interval T, IsMaxOn (dualFn h f m₀) Set.univ lamStar)
        (fun hex ↦ Classical.choose hex)
        (fun _ ↦ 0) := by rfl

/-- `dualMax h f m₀` globally maximizes `dualFn h f m₀` on `L²([0, T])`. -/
theorem isMaxOn_dualMax {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar) :
    IsMaxOn (dualFn h f m₀) Set.univ (dualMax h f m₀) := by
  classical
  obtain ⟨lamStar, hmax, _⟩ := existsUnique_isMaxOn_dualFn h hf hp_cont hp_bdd m₀ hver
  have hex : ∃ lam : L2Interval T, IsMaxOn (dualFn h f m₀) Set.univ lam := ⟨lamStar, hmax⟩
  rw [dualMax_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Uniqueness of the global dual maximizer: any `lamStar` maximizing `dualFn h f m₀` equals
`dualMax h f m₀`. -/
theorem eq_dualMax_of_isMaxOn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar)
    {lamStar : L2Interval T} (hmax : IsMaxOn (dualFn h f m₀) Set.univ lamStar) :
    lamStar = dualMax h f m₀ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMaxOn_dualFn h hf hp_cont hp_bdd m₀ hver
  exact (huniq lamStar hmax).trans (huniq (dualMax h f m₀)
    (isMaxOn_dualMax h hf hp_cont hp_bdd m₀ hver)).symm

/-- Quadratic optimality bound around `dualMax h f m₀`:
`(1 / (2 * L_f)) * ‖λ - λ̄‖² ≤ W(λ̄) - W(λ)`. -/
theorem quadratic_growth_dualFn_sub_dualMax {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (hver : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar)
    (lam : L2Interval T) :
    (1 / (2 * L_f)) * ‖lam - dualMax h f m₀‖ ^ 2 ≤
      dualFn h f m₀ (dualMax h f m₀) - dualFn h f m₀ lam := by
  have hsc_neg : StrongConvexOn Set.univ (1 / L_f) (fun y ↦ -dualFn h f m₀ y) :=
    (strongConcaveOn_dualFn h hf hp_cont hp_bdd m₀ hver).neg
  have hmax := isMaxOn_dualMax h hf hp_cont hp_bdd m₀ hver
  have hmin : IsMinOn (fun y ↦ -dualFn h f m₀ y) Set.univ (dualMax h f m₀) :=
    fun y _ ↦ neg_le_neg_iff.2 (hmax (Set.mem_univ y))
  have hg := PaperLib.Optimization.half_mul_norm_sub_sq_le_of_isMinOn hsc_neg
    (Set.mem_univ (dualMax h f m₀)) hmin (Set.mem_univ lam)
  calc (1 / (2 * L_f)) * ‖lam - dualMax h f m₀‖ ^ 2
      = (1 / L_f) / 2 * ‖lam - dualMax h f m₀‖ ^ 2 := by ring
    _ ≤ -dualFn h f m₀ lam - -dualFn h f m₀ (dualMax h f m₀) := hg
    _ = dualFn h f m₀ (dualMax h f m₀) - dualFn h f m₀ lam := by ring

end DualFunctional

/-! ### 2. Gâteaux & Fréchet Differential `DW(λ)(μ)` (`\eqref{def_DW}`) and Strong Duality -/

section DualDifferentiabilityAndStrongDuality

/-- Gâteaux differential `DW(λ)(μ) = ⟪𝔼[p(·, X^{α[λ]+α̂}_·)] - v[λ], μ⟫_{L²([0, T])}`
(`\eqref{def_DW}`, lines 314–316). -/
def dualGateauxDeriv {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (mStar : FlowLawPath I T) (lam mu : L2Interval T) : ℝ :=
  inner ℝ (aggConsumptionProfile T p mStar - dualOptConsumption T f lam) mu

/-- Defining formula for `dualGateauxDeriv`. -/
theorem dualGateauxDeriv_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (mStar : FlowLawPath I T) (lam mu : L2Interval T) :
    dualGateauxDeriv T p f mStar lam mu =
      inner ℝ (aggConsumptionProfile T p mStar - dualOptConsumption T f lam) mu := by rfl

/-- Evaluation lemma for `dualGateauxDeriv`. -/
@[simp, grind =]
theorem dualGateauxDeriv_apply {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (mStar : FlowLawPath I T) (lam mu : L2Interval T) :
    dualGateauxDeriv T p f mStar lam mu =
      inner ℝ (aggConsumptionProfile T p mStar - dualOptConsumption T f lam) mu := by rfl

/-- Integral representation of `DW(λ)(μ)` matching `\eqref{def_DW}` (line 315):
`DW(λ)(μ) = ∫₀ᵀ (𝔼[p(τ, X^{α[λ]+α̂}_τ)] - v[λ](τ)) μ(τ) dτ`. -/
theorem dualGateauxDeriv_eq_integral {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (f : ℝ → ℝ → ℝ) (mStar : FlowLawPath I T) (lam mu : L2Interval T) :
    dualGateauxDeriv T p f mStar lam mu =
      ∫ τ in Set.Icc (0 : ℝ) T,
        (aggConsumptionRaw T p mStar τ - dualOptConsumption T f lam τ) * mu τ := by
  rw [dualGateauxDeriv_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (aggConsumptionProfile T p mStar) (dualOptConsumption T f lam),
    aggConsumptionProfile_ae_eq hT hp_cont hp_bdd mStar] with τ hsub hp
  rw [hsub, Pi.sub_apply, hp, aggConsumptionRaw_def, dite_eq_left hT, Real.inner_apply, mul_comm]

/-- Fréchet differentiability of the dual functional `W` at `lam₀` (`\eqref{def_DW}`, lines
313–316): when `m_lam` realizes the smooth-verified optimal trajectory for `dualOptControl h lam`
in a neighborhood of `lam₀` and `lam ↦ aggConsumptionProfile T p (m_lam lam)` is continuous at
`lam₀`, `W` is Fréchet differentiable at `lam₀` with gradient
`aggConsumptionProfile T p (m_lam lam₀) - dualOptConsumption T f lam₀`. -/
theorem hasFDerivAt_dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (m_lam : L2Interval T → FlowLawPath I T)
    {lam₀ : L2Interval T} {r : ℝ} (hr : 0 < r)
    (hver_ball : ∀ lam ∈ Metric.ball lam₀ r,
      ∃ ψ : ℝ → I → ℝ → ℝ, IsSmoothHJBVerifier h lam ψ ∧
        IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) (m_lam lam))
    (hP_cont : ContinuousAt (fun lam ↦ aggConsumptionProfile T p (m_lam lam)) lam₀) :
    HasFDerivAt (dualFn h f m₀)
      (innerSL ℝ (aggConsumptionProfile T p (m_lam lam₀) - dualOptConsumption T f lam₀))
      lam₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set P₀ := aggConsumptionProfile T p (m_lam lam₀)
  set v₀ := dualOptConsumption T f lam₀
  set α₀ := dualOptControl h lam₀
  obtain ⟨ψ₀, hver₀, hm₀_star⟩ := hver_ball lam₀ (Metric.mem_ball_self hr)
  have hW₀ : dualFn h f m₀ lam₀ =
      indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ lam₀ +
        (aggCost T f v₀ - inner ℝ v₀ lam₀) := by
    rw [dualFn_apply, aggCostConj_eq hf lam₀,
      ← trajDualCost_eq_expectHJBInit_of_dualOptControl h lam₀ hp_cont hp_bdd hver₀ hm₀_star,
      trajDualCost_apply]
    ring
  have hbound : ∀ δ : L2Interval T, ‖δ‖ < r →
      ‖dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ - innerSL ℝ (P₀ - v₀) δ‖ ≤
        (‖aggConsumptionProfile T p (m_lam (lam₀ + δ)) - P₀‖ +
          ‖dualOptConsumption T f (lam₀ + δ) - v₀‖) * ‖δ‖ := by
    intro δ hδ
    have hmem_ball : lam₀ + δ ∈ Metric.ball lam₀ r := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hδ
    obtain ⟨ψ₁, hver₁, hm₁_star⟩ := hver_ball (lam₀ + δ) hmem_ball
    set P₁ := aggConsumptionProfile T p (m_lam (lam₀ + δ))
    set v₁ := dualOptConsumption T f (lam₀ + δ)
    set α₁ := dualOptControl h (lam₀ + δ)
    have hW₁ : dualFn h f m₀ (lam₀ + δ) =
        indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ (lam₀ + δ) +
          (aggCost T f v₁ - inner ℝ v₁ (lam₀ + δ)) := by
      rw [dualFn_apply, aggCostConj_eq hf (lam₀ + δ),
        ← trajDualCost_eq_expectHJBInit_of_dualOptControl h (lam₀ + δ) hp_cont hp_bdd
          hver₁ hm₁_star,
        trajDualCost_apply]
      ring
    have hupper_traj := trajDualCost_ge_expectHJBInit h (lam₀ + δ) hp_cont hp_bdd hver₁
      (dualOptControl_mem_admissibleControlSet h lam₀) hm₀_star
    have hupper_v : aggCost T f v₁ - inner ℝ v₁ (lam₀ + δ) ≤
        aggCost T f v₀ - inner ℝ v₀ (lam₀ + δ) :=
      isMinOn_aggCost_sub_inner_dualOptConsumption hf (lam₀ + δ) (Set.mem_univ v₀)
    have hupper : dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ ≤ inner ℝ (P₀ - v₀) δ := by
      have heq₁ : expectHJBInit h m₀ (lam₀ + δ) =
          indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ (lam₀ + δ) := by
        rw [← trajDualCost_eq_expectHJBInit_of_dualOptControl h (lam₀ + δ) hp_cont hp_bdd
          hver₁ hm₁_star, trajDualCost_apply]
      have h1 : indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ (lam₀ + δ) ≤
          indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ (lam₀ + δ) := by
        simpa only [heq₁, trajDualCost_apply] using hupper_traj
      have hsum := add_le_add h1 hupper_v
      have hdiff : dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ =
          ((indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ (lam₀ + δ) +
            (aggCost T f v₁ - inner ℝ v₁ (lam₀ + δ))) -
          (indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ (lam₀ + δ) +
            (aggCost T f v₀ - inner ℝ v₀ (lam₀ + δ)))) +
          inner ℝ (P₀ - v₀) δ := by
        rw [hW₁, hW₀, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
          inner_sub_left]
        ring
      linarith [hsum, hdiff]
    have hlower_traj := trajDualCost_ge_expectHJBInit h lam₀ hp_cont hp_bdd hver₀
      (dualOptControl_mem_admissibleControlSet h (lam₀ + δ)) hm₁_star
    have hlower_v : aggCost T f v₀ - inner ℝ v₀ lam₀ ≤ aggCost T f v₁ - inner ℝ v₁ lam₀ :=
      isMinOn_aggCost_sub_inner_dualOptConsumption hf lam₀ (Set.mem_univ v₁)
    have hlower : inner ℝ (P₁ - v₁) δ ≤ dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ := by
      have heq₀ : expectHJBInit h m₀ lam₀ =
          indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ lam₀ := by
        rw [← trajDualCost_eq_expectHJBInit_of_dualOptControl h lam₀ hp_cont hp_bdd
          hver₀ hm₀_star, trajDualCost_apply]
      have h1 : indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ lam₀ ≤
          indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ lam₀ := by
        simpa only [heq₀, trajDualCost_apply] using hlower_traj
      have hsum := add_le_add h1 hlower_v
      have hdiff : dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ =
          ((indivLawCost T l c g α₁ (m_lam (lam₀ + δ)) + inner ℝ P₁ lam₀ +
            (aggCost T f v₁ - inner ℝ v₁ lam₀)) -
          (indivLawCost T l c g α₀ (m_lam lam₀) + inner ℝ P₀ lam₀ +
            (aggCost T f v₀ - inner ℝ v₀ lam₀))) +
          inner ℝ (P₁ - v₁) δ := by
        rw [hW₁, hW₀, inner_add_right, inner_add_right, inner_sub_left]
        ring
      linarith [hsum, hdiff]
    have habs : |dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ - innerSL ℝ (P₀ - v₀) δ| ≤
        |inner ℝ ((P₁ - P₀) - (v₁ - v₀)) δ| := by
      rw [innerSL_apply_apply]
      have hrew : inner ℝ ((P₁ - P₀) - (v₁ - v₀)) δ =
          -(inner ℝ (P₀ - v₀) δ - inner ℝ (P₁ - v₁) δ) := by
        have hvec : (P₁ - P₀) - (v₁ - v₀) = -((P₀ - v₀) - (P₁ - v₁)) := by abel
        rw [hvec, inner_neg_left, inner_sub_left]
      rw [hrew, abs_neg, abs_of_nonpos (sub_nonpos.2 hupper)]
      linarith [hlower, le_abs_self (inner ℝ (P₀ - v₀) δ - inner ℝ (P₁ - v₁) δ)]
    calc ‖dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ - innerSL ℝ (P₀ - v₀) δ‖
        = |dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ - innerSL ℝ (P₀ - v₀) δ| :=
          Real.norm_eq_abs _
      _ ≤ |inner ℝ ((P₁ - P₀) - (v₁ - v₀)) δ| := habs
      _ ≤ ‖(P₁ - P₀) - (v₁ - v₀)‖ * ‖δ‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖P₁ - P₀‖ + ‖v₁ - v₀‖) * ‖δ‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg δ)
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
  have hμ := hf.pos_mu
  have hδ_pos : 0 < min r ((c / 2) * μ_f) := lt_min hr (mul_pos (half_pos hc) hμ)
  obtain ⟨δ₁, hδ₁, hP_ball⟩ := Metric.tendsto_nhds_nhds.1 hP_cont (c / 2) (half_pos hc)
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ (min r ((c / 2) * μ_f)),
    lt_min hδ₁ hδ_pos, fun δ hδ ↦ ?_⟩
  rw [dist_zero_right] at hδ
  have hδ_r : ‖δ‖ < r := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_P : dist (lam₀ + δ) lam₀ < δ₁ := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hδ.trans_le (min_le_left _ _)
  have hP_le : ‖aggConsumptionProfile T p (m_lam (lam₀ + δ)) - P₀‖ ≤ c / 2 := by
    simpa only [dist_eq_norm, P₀] using (hP_ball hδ_P).le
  have hv_le : ‖dualOptConsumption T f (lam₀ + δ) - v₀‖ ≤ c / 2 := by
    have hlip := lipschitz_dualOptConsumption hf (lam₀ + δ) lam₀
    rw [add_sub_cancel_left] at hlip
    have h1 : (1 / μ_f) * ‖δ‖ ≤ c / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hμ]
      exact (hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    exact hlip.trans h1
  calc ‖dualFn h f m₀ (lam₀ + δ) - dualFn h f m₀ lam₀ - innerSL ℝ (P₀ - v₀) δ‖
      ≤ (‖aggConsumptionProfile T p (m_lam (lam₀ + δ)) - P₀‖ +
          ‖dualOptConsumption T f (lam₀ + δ) - v₀‖) * ‖δ‖ := hbound δ hδ_r
    _ ≤ (c / 2 + c / 2) * ‖δ‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hP_le hv_le) (norm_nonneg δ)
    _ = c * ‖δ‖ := by ring

/-- Gâteaux directional derivative of `W` at `lam₀` in direction `mu` (`\eqref{def_DW}`):
`d/dt|_{t=0} W(lam₀ + t • mu) = DW(lam₀)(mu)`. -/
theorem hasGateauxDeriv_dualFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (m_lam : L2Interval T → FlowLawPath I T)
    {lam₀ : L2Interval T} {r : ℝ} (hr : 0 < r)
    (hver_ball : ∀ lam ∈ Metric.ball lam₀ r,
      ∃ ψ : ℝ → I → ℝ → ℝ, IsSmoothHJBVerifier h lam ψ ∧
        IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) (m_lam lam))
    (hP_cont : ContinuousAt (fun lam ↦ aggConsumptionProfile T p (m_lam lam)) lam₀)
    (mu : L2Interval T) :
    HasDerivAt (fun t : ℝ ↦ dualFn h f m₀ (lam₀ + t • mu))
      (dualGateauxDeriv T p f (m_lam lam₀) lam₀ mu) 0 := by
  have hf_d : HasFDerivAt (dualFn h f m₀)
      (innerSL ℝ (aggConsumptionProfile T p (m_lam lam₀) - dualOptConsumption T f lam₀))
      (lam₀ + (0 : ℝ) • mu) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_dualFn h hf hp_cont hp_bdd m₀ m_lam hr hver_ball hP_cont
  have hline : HasDerivAt (fun t : ℝ ↦ lam₀ + t • mu) mu 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const mu).const_add lam₀
  have hcomp := hf_d.comp_hasDerivAt (0 : ℝ) hline
  simpa only [zero_smul, add_zero, Function.comp_def, innerSL_apply_apply,
    dualGateauxDeriv_apply] using hcomp

/-- **Strong duality and primal feasibility at the dual maximizer `λ̄ = dualMax h f m₀`**:
at `λ̄`,
1. the optimal trajectory aggregate consumption equals `v[λ̄]` in `L²([0, T])`,
2. `𝔼[p(t, X^{α[λ̄]+α̂}_t)] = v[λ̄](t)` a.e. on `[0, T]` (constraint `\eqref{e:minJv}`),
3. `W(λ̄) = J(α[λ̄])` (zero duality gap with `\eqref{e:J}`), and
4. `W(λ̄) = \bar{J}(α[λ̄], v[λ̄])` (zero duality gap with `\eqref{e:minJv}`). -/
theorem strong_duality_and_feasibility_at_dualMax {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (m_lam : L2Interval T → FlowLawPath I T)
    (hver : ∀ lam : L2Interval T,
      ∃ ψ : ℝ → I → ℝ → ℝ, IsSmoothHJBVerifier h lam ψ ∧
        IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) (m_lam lam))
    (hP_cont : ContinuousAt (fun lam ↦ aggConsumptionProfile T p (m_lam lam)) (dualMax h f m₀)) :
    let lamStar := dualMax h f m₀
    aggConsumptionProfile T p (m_lam lamStar) = dualOptConsumption T f lamStar ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      aggConsumptionRaw T p (m_lam lamStar) t = dualOptConsumption T f lamStar t) ∧
    dualFn h f m₀ lamStar =
      meanFieldCost T f p l c g (dualOptControl h lamStar) (m_lam lamStar) ∧
    dualFn h f m₀ lamStar =
      constrainedMeanFieldCost T f l c g (dualOptControl h lamStar)
        (dualOptConsumption T f lamStar) (m_lam lamStar) := by
  intro lamStar
  have hver' : ∀ lam : L2Interval T, ∃ (ψ : ℝ → I → ℝ → ℝ) (mStar : FlowLawPath I T),
      IsSmoothHJBVerifier h lam ψ ∧
      IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) mStar := fun lam ↦ by
    obtain ⟨ψ, h1, h2⟩ := hver lam
    exact ⟨ψ, m_lam lam, h1, h2⟩
  have hmax : IsMaxOn (dualFn h f m₀) Set.univ lamStar :=
    isMaxOn_dualMax h hf hp_cont hp_bdd m₀ hver'
  have hloc : IsLocalMax (dualFn h f m₀) lamStar :=
    hmax.isLocalMax Filter.univ_mem
  have hfderiv := hasFDerivAt_dualFn h hf hp_cont hp_bdd m₀ m_lam zero_lt_one
    (fun lam _ ↦ hver lam) hP_cont
  have hgrad_zero :
      innerSL ℝ (aggConsumptionProfile T p (m_lam lamStar) - dualOptConsumption T f lamStar) = 0 :=
    hloc.hasFDerivAt_eq_zero hfderiv
  have hfeas : aggConsumptionProfile T p (m_lam lamStar) = dualOptConsumption T f lamStar := by
    set d := aggConsumptionProfile T p (m_lam lamStar) - dualOptConsumption T f lamStar
    have hinner0 : inner ℝ d d = 0 := by
      have h0 := congrArg (fun L : L2Interval T →L[ℝ] ℝ ↦ L d) hgrad_zero
      simpa only [innerSL_apply_apply, zero_apply] using h0
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hinner0)
  have hae_feas : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      aggConsumptionRaw T p (m_lam lamStar) t = dualOptConsumption T f lamStar t := by
    filter_upwards [aggConsumptionProfile_ae_eq h.nonneg_T hp_cont hp_bdd (m_lam lamStar),
      Lp.ext_iff.1 hfeas] with t ht1 ht2
    rw [aggConsumptionRaw_def, dite_eq_left h.nonneg_T, ← ht1, ht2]
  obtain ⟨ψStar, hverStar, hmStar⟩ := hver lamStar
  have hlag := meanFieldLagrangian_eq_dualFn_of_opt h hf hp_cont hp_bdd lamStar hverStar hmStar
  have hconstr := meanFieldLagrangian_eq_constrainedMeanFieldCost_of_eq T f p l c g
    (dualOptControl h lamStar) hfeas.symm lamStar
  have hprimal := constrainedMeanFieldCost_eq_meanFieldCost T f p l c g
    (dualOptControl h lamStar) hfeas.symm
  refine ⟨hfeas, hae_feas, ?_, ?_⟩
  · rw [← hlag, hconstr, hprimal]
  · rw [← hlag, hconstr]

/-- Global primal optimality corollary at `(dualOptControl h (dualMax h f m₀),
m_lam (dualMax h f m₀))`: no admissible control-law pair `(α, m)` achieves a strictly lower
mean-field cost `J(α, m)`. -/
theorem meanFieldCost_opt_le_of_dualMax {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l μ_f L_f C_p : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m₀ : WassersteinState I)
    (m_lam : L2Interval T → FlowLawPath I T)
    (hver : ∀ lam : L2Interval T,
      ∃ ψ : ℝ → I → ℝ → ℝ, IsSmoothHJBVerifier h lam ψ ∧
        IsControlledPDMPLaw b T θ₀ θ₁ m₀ (dualOptControl h lam + αHat) (m_lam lam))
    (hP_cont : ContinuousAt (fun lam ↦ aggConsumptionProfile T p (m_lam lam)) (dualMax h f m₀))
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {m : FlowLawPath I T} (hm : IsControlledPDMPLaw b T θ₀ θ₁ m₀ (α + αHat) m) :
    meanFieldCost T f p l c g (dualOptControl h (dualMax h f m₀)) (m_lam (dualMax h f m₀)) ≤
      meanFieldCost T f p l c g α m := by
  set lamStar := dualMax h f m₀
  have hsd := strong_duality_and_feasibility_at_dualMax h hf hp_cont hp_bdd m₀ m_lam hver hP_cont
  dsimp only at hsd
  obtain ⟨ψStar, hverStar, _⟩ := hver lamStar
  have hdual_le := dualFn_le_meanFieldLagrangian h hf hp_cont hp_bdd lamStar
    hverStar hα hm (aggConsumptionProfile T p m)
  rw [meanFieldLagrangian_eq_meanFieldCost_of_eq T f p l c g α rfl lamStar] at hdual_le
  linarith [hsd.2.2.1]

end DualDifferentiabilityAndStrongDuality

/-! ### 3. Non-Vacuity Witness (Two-Mode ON/OFF Water Heater) -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for `existsUnique_isMaxOn_dualFn` and
`strong_duality_and_feasibility_at_dualMax`: on the two-mode (`Bool`) ON/OFF water-heater
dynamics `b t i θ = cond i 15 0 - (1 / 2) * (θ - 20)` on `[20, 65]` over `[0, 24]`, with
strictly positive running cost `c t i θ = 2 * (24 - t)`, quadratic jump cost `l y = y ^ 2 / 2`,
quadratic tracking cost `f t e = (e - (t + 1)) ^ 2`, and initial Dirac state at `(true, 25)`, all
hypotheses of `strong_duality_and_feasibility_at_dualMax` hold jointly and yield a unique global
dual maximizer `λ̄` with zero duality gap and exact primal-dual feasibility. -/
theorem strong_duality_zero_jump_witness :
    let b : ℝ → Bool → ℝ → ℝ :=
      fun _ i θ ↦ cond i (15 : ℝ) 0 - (1 / 2 : ℝ) * (θ - 20)
    let c : ℝ → Bool → ℝ → ℝ := fun t _ _ ↦ 2 * (24 - t)
    let p : ℝ → Bool → ℝ → ℝ := fun _ _ _ ↦ 0
    let g : Bool → ℝ → ℝ := fun _ _ ↦ 0
    let l : ℝ → ℝ := fun y ↦ y ^ 2 / 2
    let αHat : ControlMap Bool 24 := 0
    let f : ℝ → ℝ → ℝ := fun t e ↦ (e - (t + 1)) ^ 2
    ∃ (h : IsHJBData 24 20 65 (1 / 2) 1 (1 / 2) b c p g l αHat)
      (m₀ : WassersteinState Bool),
      (∀ lam : L2Interval 24, hjbValueFn h lam (hjbStatePt
        (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 24)) true
        (by norm_num : (25 : ℝ) ∈ Set.Icc 20 65)) = 576) ∧
      (∃! lamStar : L2Interval 24, IsMaxOn (dualFn h f m₀) Set.univ lamStar) ∧
      dualFn h f m₀ (dualMax h f m₀) =
        meanFieldCost 24 f p l c g (dualOptControl h (dualMax h f m₀))
          (deterministicFlowLawPath b 24 20 65 m₀) := by
  intro b c p g l αHat f
  let μ₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx Bool × ℝ) :=
    ⟨MeasureTheory.Measure.dirac (equivDiscreteIdx Bool true, (25 : ℝ)),
      MeasureTheory.Measure.dirac.isProbabilityMeasure⟩
  have hT : (0 : ℝ) < 24 := by norm_num
  have hθ : (20 : ℝ) ≤ 65 := by norm_num
  have hb : IsDriftField b 24 (1 / 2) := isDriftField_affine_witness
  have hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 24, ∀ i : Bool, 0 ≤ b t i 20 ∧ b t i 65 ≤ 0 := by
    intro t _ i
    cases i <;> dsimp only [b, cond] <;> constructor <;> norm_num
  have hl : IsJumpCost 1 (1 / 2) l := isJumpCost_half_sq.1
  have h : IsHJBData 24 20 65 (1 / 2) 1 (1 / 2) b c p g l αHat := by
    refine ⟨hT.le, hθ, hb, hbdry, hl, fun _ ↦ ?_, fun _ ↦ continuousOn_const,
      fun _ ↦ continuousOn_const, zero_mem_admissibleControlSet⟩
    exact (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
  have hf : IsCouplingCost 24 2 2 f := by
    simpa [f] using isCouplingCost_quad_tracking (κ := 1) hT (by norm_num)
      ((continuous_id.add continuous_const).continuousOn)
  have hm₀_supp : ∀ᵐ x ∂(μ₀ : MeasureTheory.Measure (DiscreteIdx Bool × ℝ)),
      x.2 ∈ Set.Icc (20 : ℝ) 65 := by
    change ∀ᵐ x ∂(MeasureTheory.Measure.dirac (equivDiscreteIdx Bool true, (25 : ℝ))),
      x.2 ∈ Set.Icc (20 : ℝ) 65
    rw [MeasureTheory.ae_dirac_iff (measurable_snd measurableSet_Icc)]
    norm_num
  let m₀ : WassersteinState Bool := wassersteinStateOfAeMemIcc μ₀ hm₀_supp
  let φ₀ : C(HJBStateDomain Bool 24 20 65, ℝ) :=
    ⟨fun q ↦ (24 - (q.1 : ℝ)) ^ 2,
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).pow 2⟩
  have hH0 : jumpHamiltonian l 0 = 0 := by
    simpa [l] using isJumpCost_half_sq.2.1 0
  have hrate0 : jumpOptRate l 0 = 0 := by
    simpa [l] using isJumpCost_half_sq.2.2 0
  have hfp : ∀ lam : L2Interval 24, hjbIntegralOp h lam φ₀ = φ₀ := by
    intro lam
    ext q
    rcases q with ⟨t, d, θ⟩
    have hq_eq : (⟨t, d, θ⟩ : HJBStateDomain Bool 24 20 65) =
        hjbStatePt t.2 ((equivDiscreteIdx Bool).symm d) θ.2 := rfl
    rw [hq_eq, hjbIntegralOp_apply]
    have hint_eq : (∫ τ in (t : ℝ)..24,
        (c τ ((equivDiscreteIdx Bool).symm d)
            (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ) +
          p τ ((equivDiscreteIdx Bool).symm d)
              (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ) * lam τ +
          ∑ j ∈ Finset.univ.erase ((equivDiscreteIdx Bool).symm d),
            (-jumpHamiltonian l
                (extendHJBValue hT.le hθ φ₀ τ ((equivDiscreteIdx Bool).symm d)
                    (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ) -
                  extendHJBValue hT.le hθ φ₀ τ j
                    (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ)) -
              αHat (Set.projIcc 0 24 hT.le τ,
                  charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ)
                ((equivDiscreteIdx Bool).symm d) j *
                (extendHJBValue hT.le hθ φ₀ τ ((equivDiscreteIdx Bool).symm d)
                    (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ) -
                  extendHJBValue hT.le hθ φ₀ τ j
                    (charFlow b 24 ((equivDiscreteIdx Bool).symm d) t θ τ))))) =
        ∫ τ in (t : ℝ)..24, 2 * (24 - τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [c, p, extendHJBValue_def, φ₀, hH0, αHat]
    have hftc : (∫ τ in (t : ℝ)..24, 2 * (24 - τ)) = (24 - (t : ℝ)) ^ 2 := by
      have hderiv : ∀ τ ∈ Set.uIcc (t : ℝ) 24,
          HasDerivAt (fun r : ℝ ↦ -(24 - r) ^ 2) (2 * (24 - τ)) τ := fun τ _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ 24 - r) (-1) τ := by
          simpa using (hasDerivAt_id τ).const_sub (24 : ℝ)
        have h2 : HasDerivAt (fun r : ℝ ↦ (24 - r) ^ 2) (-2 * (24 - τ)) τ := by
          convert h1.mul h1 using 1
          · ext r; dsimp only [Pi.mul_apply]; ring
          · ring
        convert h2.neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
      ring
    simp only [g, add_zero, ContinuousMap.coe_mk, φ₀, hjbStatePt_def]
    rw [hint_eq, hftc]
  have hval_eq : ∀ lam : L2Interval 24, hjbValueFn h lam = φ₀ := fun lam ↦
    (eq_hjbValueFn_of_fixedPoint h lam (hfp lam)).symm
  let ψ₀ : ℝ → Bool → ℝ → ℝ := fun t _ _ ↦ (24 - t) ^ 2
  have hψ_smooth : IsSmoothSpaceTimeTest 24 ψ₀ :=
    ⟨hT.le, fun _ ↦ (contDiff_const.sub contDiff_fst).pow 2⟩
  have hver_all : ∀ lam : L2Interval 24, IsSmoothHJBVerifier h lam ψ₀ := by
    intro lam
    rw [isSmoothHJBVerifier_iff]
    refine ⟨hψ_smooth, fun t ht k θ hθ' ↦ ?_, Eventually.of_forall fun t i θ _ ↦ ?_⟩
    · rw [hval_eq lam]
      rfl
    · have hdt : deriv (fun r : ℝ ↦ (24 - r) ^ 2) t = -2 * (24 - t) := by
        have h1 : HasDerivAt (fun r : ℝ ↦ 24 - r) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (24 : ℝ)
        have hd : HasDerivAt (fun r : ℝ ↦ (24 - r) ^ 2) (-2 * (24 - t)) t := by
          convert h1.mul h1 using 1
          · ext r; dsimp only [Pi.mul_apply]; ring
          · ring
        exact hd.deriv
      have hdx : deriv (fun _ : ℝ ↦ (24 - t) ^ 2) θ = 0 := deriv_const θ _
      simp [ψ₀, c, p, αHat, hdt, hdx, hH0]
  have hopt_ctrl : ∀ lam : L2Interval 24, dualOptControl h lam = 0 := by
    intro lam
    ext q i j
    rw [dualOptControl_apply]
    split_ifs with hji
    · rfl
    · simp only [extendHJBValue_def, hval_eq lam, φ₀, ContinuousMap.coe_mk, sub_self, hrate0]
      rfl
  have hm₀_m : ∀ᵐ x ∂((m₀ : MeasureTheory.ProbabilityMeasure (DiscreteIdx Bool × ℝ)) :
      MeasureTheory.Measure (DiscreteIdx Bool × ℝ)), x.2 ∈ Set.Icc (20 : ℝ) 65 := by
    simpa only [m₀, coe_wassersteinStateOfAeMemIcc] using hm₀_supp
  let mStar : FlowLawPath Bool 24 := deterministicFlowLawPath b 24 20 65 m₀
  have hmStar_zero : IsControlledPDMPLaw b 24 20 65 m₀ (0 : ControlMap Bool 24) mStar :=
    isControlledPDMPLaw_zero_deterministicFlowLawPath hb hT (fun i t ht ↦ hbdry t ht i) m₀ hm₀_m
  have hmStar_all : ∀ lam : L2Interval 24,
      IsControlledPDMPLaw b 24 20 65 m₀ (dualOptControl h lam + αHat) mStar := by
    intro lam
    have hctrl : dualOptControl h lam + αHat = (0 : ControlMap Bool 24) := by
      rw [hopt_ctrl lam]
      simp [αHat]
    rwa [hctrl]
  let m_lam : L2Interval 24 → FlowLawPath Bool 24 := fun _ ↦ mStar
  have hsd := strong_duality_and_feasibility_at_dualMax (C_p := 0) h hf
    (fun _ ↦ continuous_const) (fun _ _ _ _ ↦ by simp [p]) m₀ m_lam
    (fun lam ↦ ⟨ψ₀, hver_all lam, hmStar_all lam⟩) continuousAt_const
  dsimp only [m_lam, mStar] at hsd
  refine ⟨h, m₀, fun lam ↦ ?_,
    existsUnique_isMaxOn_dualFn (C_p := 0) h hf (fun _ ↦ continuous_const)
      (fun _ _ _ _ ↦ by simp [p]) m₀
      (fun lam ↦ ⟨ψ₀, mStar, hver_all lam, hmStar_all lam⟩),
    hsd.2.2.1⟩
  rw [hval_eq lam, hjbStatePt_def]
  dsimp only [φ₀, ContinuousMap.coe_mk]
  norm_num

end NonVacuityWitness

end Papers.arxiv_2511_01500.MeanFieldPDMP
