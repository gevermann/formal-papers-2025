module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Martingale.OptionalStopping
import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime

/-!
# Exponential MVT and Discrete 1-or-2-Step Stopped Survival Inequality

This module formalizes the quadratic-remainder exponential bound and the discrete 1-or-2-step
exponential supermartingale optional-stopping survival bound on the original filtration `ℱ`,
replacing the unproved drift-to-escape reduction in `Ergodicity.tex:338-346` of
Casse–Marcovici–Poutrel (*Ergodicity of the hard-core PCA with a random walk method*,
`arXiv:2506.18632v1`). Standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2506_18632.exp_neg_mul_le`: quadratic-remainder upper bound on `exp (-λ u)`
  from the mean value theorem.
* `Papers.arxiv_2506_18632.twoStepWaiting`, `twoStepWaiting_zero`, `twoStepWaiting_succ`:
  adapted waiting-state indicator `w_t ∈ Bool` on the original filtration `ℱ`.
* `Papers.arxiv_2506_18632.twoStepExpProcess`, `twoStepExpProcess_def`, `twoStepStopTime`,
  `twoStepStopTime_def`, `ville_optional_twoStep_survival`: discrete 1-or-2-step exponential
  supermartingale optional-stopping lower bound on survival `P(∀ t, 1 ≤ Z t)` on `ℱ`.
-/

public section

namespace Papers.arxiv_2506_18632

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section TwoStepVilleSurvival

variable {Ω : Type*}

/-- Quadratic-remainder exponential bound from the mean value theorem: for `0 ≤ B`, `0 ≤ lam`, and
`-B ≤ u`, `exp (-lam * u) ≤ 1 - lam * u + (lam ^ 2 / 2) * exp (lam * B) * u ^ 2`. -/
theorem exp_neg_mul_le {B lam u : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hu : -B ≤ u) :
    Real.exp (-lam * u) ≤ 1 - lam * u + (lam ^ 2 / 2) * Real.exp (lam * B) * u ^ 2 := by
  let C : ℝ := (lam ^ 2 / 2) * Real.exp (lam * B)
  by_cases hu0 : 0 ≤ u
  · let g : ℝ → ℝ := fun x ↦ (lam ^ 2 / 2) * x ^ 2 - (Real.exp (-lam * x) - 1 + lam * x)
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
        fun x hx ↦ ?_
      have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
      have hd : deriv g x = lam * (Real.exp (-lam * x) - 1 + lam * x) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (lam ^ 2 / 2) * t ^ 2)
            ((lam ^ 2 / 2) * (1 * x + x * 1)) x := by
          have hsq : HasDerivAt (fun t : ℝ ↦ (lam ^ 2 / 2) * (t * t))
              ((lam ^ 2 / 2) * (1 * x + x * 1)) x :=
            ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (lam ^ 2 / 2)
          exact hsq.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun t ↦ by ring))
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) - 1 + lam * t)
            (Real.exp (-lam * x) * (-lam) + lam) x := by
          have ha : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
            simpa using (hasDerivAt_id x).const_mul (-lam)
          have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) - 1)
              (Real.exp (-lam * x) * (-lam)) x := ha.exp.sub_const 1
          have hc : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
            simpa using (hasDerivAt_id x).const_mul lam
          exact hb.add hc
        have h12 : HasDerivAt g
            ((lam ^ 2 / 2) * (1 * x + x * 1) - (Real.exp (-lam * x) * (-lam) + lam)) x :=
          h1.sub h2
        rw [h12.deriv]; ring
      rw [hd]
      exact mul_nonneg hlam (by linarith [Real.add_one_le_exp (-lam * x)])
    have h0 : g 0 ≤ g u := hg_mono (by simp) hu0 hu0
    have hC_ge : lam ^ 2 / 2 ≤ C := by
      dsimp only [C]; nlinarith [sq_nonneg lam, Real.one_le_exp (mul_nonneg hlam hB)]
    have hu2 : (lam ^ 2 / 2) * u ^ 2 ≤ C * u ^ 2 :=
      mul_le_mul_of_nonneg_right hC_ge (sq_nonneg u)
    dsimp only [g, C] at h0 hu2
    have hzero : (lam ^ 2 / 2) * (0 : ℝ) ^ 2 - (Real.exp (-lam * 0) - 1 + lam * 0) = 0 := by simp
    rw [hzero] at h0
    linarith
  · push Not at hu0
    let g : ℝ → ℝ := fun x ↦ (Real.exp (-lam * x) - 1 + lam * x) - C * x ^ 2
    have hg_mono : MonotoneOn g (Set.Icc (-B) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-B) 0) (by fun_prop) (by fun_prop)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hd : deriv g x = lam * (1 - Real.exp (-lam * x)) - 2 * C * x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) - 1 + lam * t)
            (Real.exp (-lam * x) * (-lam) + lam) x := by
          have ha : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
            simpa using (hasDerivAt_id x).const_mul (-lam)
          have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) - 1)
              (Real.exp (-lam * x) * (-lam)) x := ha.exp.sub_const 1
          have hc : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
            simpa using (hasDerivAt_id x).const_mul lam
          exact hb.add hc
        have h2 : HasDerivAt (fun t : ℝ ↦ C * t ^ 2) (C * (1 * x + x * 1)) x := by
          have hsq : HasDerivAt (fun t : ℝ ↦ C * (t * t)) (C * (1 * x + x * 1)) x :=
            ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul C
          exact hsq.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun t ↦ by ring))
        have h12 : HasDerivAt g ((Real.exp (-lam * x) * (-lam) + lam) - C * (1 * x + x * 1)) x :=
          h1.sub h2
        rw [h12.deriv]; ring
      rw [hd]
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (lam * x))
        (Real.exp_pos (-lam * x)).le
      have hprod : Real.exp (-lam * x) * Real.exp (lam * x) = 1 := by rw [← Real.exp_add]; simp
      rw [hprod] at hmul
      have hsub : Real.exp (-lam * x) - 1 ≤ (-lam * x) * Real.exp (-lam * x) := by linarith
      have hexpB : Real.exp (-lam * x) ≤ Real.exp (lam * B) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1])
      have hsubB : Real.exp (-lam * x) - 1 ≤ (-lam * x) * Real.exp (lam * B) :=
        hsub.trans (mul_le_mul_of_nonneg_left hexpB
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam) hx.2.le))
      have hlam_sub :
          lam * (Real.exp (-lam * x) - 1) ≤ lam * ((-lam * x) * Real.exp (lam * B)) :=
        mul_le_mul_of_nonneg_left hsubB hlam
      dsimp only [C]; linarith
    have h0 : g u ≤ g 0 := hg_mono ⟨hu, hu0.le⟩ ⟨neg_nonpos.mpr hB, le_rfl⟩ hu0.le
    dsimp only [g, C] at h0
    have hzero : (Real.exp (-lam * 0) - 1 + lam * 0) - C * (0 : ℝ) ^ 2 = 0 := by simp
    dsimp only [C] at hzero
    rw [hzero] at h0
    linarith

/-- Waiting-state indicator `w_t ∈ Bool` on the original filtration `ℱ`: `w_0 = false`, and
`w_{t+1} = !w_t && !(isOneStep t)`. -/
noncomputable def twoStepWaiting (isOneStep : ℕ → Ω → Prop) : ℕ → Ω → Bool
  | 0, _ => false
  | t + 1, ω => !(twoStepWaiting isOneStep t ω) &&
      !(@decide (isOneStep t ω) (Classical.propDecidable _))

/-- Definitional unfolding of `twoStepWaiting` at `0`. -/
@[simp]
theorem twoStepWaiting_zero (isOneStep : ℕ → Ω → Prop) (ω : Ω) :
    twoStepWaiting isOneStep 0 ω = false := by
  exact rfl

/-- Definitional unfolding of `twoStepWaiting` at `t + 1`. -/
theorem twoStepWaiting_succ (isOneStep : ℕ → Ω → Prop) (t : ℕ) (ω : Ω) :
    twoStepWaiting isOneStep (t + 1) ω =
      (!(twoStepWaiting isOneStep t ω) &&
        !(@decide (isOneStep t ω) (Classical.propDecidable _))) := by
  exact rfl

/-- Exponential supermartingale process `M_t`: equals `exp (-λ Z_t)` when `w_t = false`, and
`E[exp (-λ Z_{t+1}) | ℱ_t]` when `w_t = true`. -/
noncomputable def twoStepExpProcess {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (isOneStep : ℕ → Ω → Prop) (lam : ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  if twoStepWaiting isOneStep t ω then
    P[fun ω' ↦ Real.exp (-lam * Z (t + 1) ω') | ℱ t] ω
  else
    Real.exp (-lam * Z t ω)

/-- Definitional unfolding of `twoStepExpProcess`. -/
theorem twoStepExpProcess_def {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (isOneStep : ℕ → Ω → Prop) (lam : ℝ)
    (t : ℕ) (ω : Ω) :
    twoStepExpProcess P ℱ Z isOneStep lam t ω =
      if twoStepWaiting isOneStep t ω then
        P[fun ω' ↦ Real.exp (-lam * Z (t + 1) ω') | ℱ t] ω
      else
        Real.exp (-lam * Z t ω) := by
  exact rfl

/-- First non-waiting time at which `Z` enters `(-∞, B + 1]`. -/
noncomputable def twoStepStopTime (Z : ℕ → Ω → ℝ) (isOneStep : ℕ → Ω → Prop) (B : ℝ)
    (ω : Ω) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ twoStepWaiting isOneStep n ω = false ∧ Z n ω ≤ B + 1}

/-- Definitional unfolding of `twoStepStopTime`. -/
theorem twoStepStopTime_def (Z : ℕ → Ω → ℝ) (isOneStep : ℕ → Ω → Prop) (B : ℝ) (ω : Ω) :
    twoStepStopTime Z isOneStep B ω =
      sInf {t : ℕ∞ |
        ∃ n : ℕ, (n : ℕ∞) = t ∧ twoStepWaiting isOneStep n ω = false ∧ Z n ω ≤ B + 1} := by
  exact rfl

private lemma measurableSet_twoStepWaiting {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {isOneStep : ℕ → Ω → Prop}
    (hisOneStep : ∀ t, MeasurableSet[ℱ t] {ω | isOneStep t ω}) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | twoStepWaiting isOneStep t ω = true} := by
  induction t with
  | zero => simp [twoStepWaiting_zero]
  | succ k ih =>
    have heq : {ω | twoStepWaiting isOneStep (k + 1) ω = true} =
        {ω | twoStepWaiting isOneStep k ω = true}ᶜ ∩ {ω | isOneStep k ω}ᶜ := by
      ext ω
      simp only [twoStepWaiting_succ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      cases twoStepWaiting isOneStep k ω <;> by_cases h : isOneStep k ω <;> simp [h]
    rw [heq]
    exact ℱ.mono (Nat.le_succ k) _ (ih.compl.inter (hisOneStep k).compl)

private lemma exp_Z_bound_of_step_lb {Z : ℕ → Ω → ℝ} {B z₀ lam : ℝ}
    (_hB : 0 ≤ B) (hlam : 0 ≤ lam)
    (hstep_lb : ∀ t ω, -B ≤ Z (t + 1) ω - Z t ω)
    (hz₀ : ∀ ω, z₀ ≤ Z 0 ω) (t : ℕ) (ω : Ω) :
    0 ≤ Real.exp (-lam * Z t ω) ∧
      Real.exp (-lam * Z t ω) ≤ Real.exp (-lam * (z₀ - (t : ℝ) * B)) := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
  have hZ : z₀ - (t : ℝ) * B ≤ Z t ω := by
    induction t with
    | zero => simpa using hz₀ ω
    | succ k ih => have hk := hstep_lb k ω; push_cast; linarith
  nlinarith

private lemma integrable_exp_Z {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z) {B z₀ lam : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam)
    (hstep_lb : ∀ t ω, -B ≤ Z (t + 1) ω - Z t ω) (hz₀ : ∀ ω, z₀ ≤ Z 0 ω) (t : ℕ) :
    Integrable (fun ω ↦ Real.exp (-lam * Z t ω)) P := by
  have hmeas : Measurable (fun ω ↦ Real.exp (-lam * Z t ω)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hZ t).measurable.mono (ℱ.le t) le_rfl))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (-lam * (z₀ - (t : ℝ) * B)))
    (Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨h0, h1⟩ := exp_Z_bound_of_step_lb hB hlam hstep_lb hz₀ t ω
  rwa [Real.norm_of_nonneg h0]

private lemma integrable_inc_of_sq {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P)
    (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P) :
    Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas (Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω), abs_nonneg (f ω)]

/-- **Discrete 1-or-2-step exponential supermartingale survival bound** (replacing the unproved
drift-to-escape reduction in `Ergodicity.tex:338-346`):
Under uniform lower step bound `-B`, uniform conditional drift `≥ δ` on `isOneStep` and `≥ 2δ` on
2-step `¬ isOneStep`, uniform conditional second moment `≤ M₂`, and
`(λ² / 2) exp(2 λ B) (4 M₂) ≤ λ δ`, the process `twoStepExpProcess` is a supermartingale on the
original filtration `ℱ`, and optional stopping at `twoStepStopTime` yields
`1 - exp (-λ (z₀ - (B + 1))) ≤ P.real {ω | ∀ t, 1 ≤ Z t ω}`. -/
theorem ville_optional_twoStep_survival {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (Z : ℕ → Ω → ℝ) (hZ : StronglyAdapted ℱ Z)
    {B δ M₂ z₀ lam : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hstep_lb : ∀ t ω, -B ≤ Z (t + 1) ω - Z t ω)
    (hz₀ : ∀ ω, z₀ ≤ Z 0 ω)
    (isOneStep : ℕ → Ω → Prop)
    (hisOneStep : ∀ t, MeasurableSet[ℱ t] {ω | isOneStep t ω})
    (hM₂_bound : ∀ t, Integrable (fun ω ↦ (Z (t + 1) ω - Z t ω) ^ 2) P ∧
      P[(fun ω ↦ (Z (t + 1) ω - Z t ω) ^ 2) | ℱ t] ≤ᵐ[P] fun _ ↦ M₂)
    (hdrift₁ : ∀ t, ∀ᵐ ω ∂P, isOneStep t ω →
      δ ≤ P[(fun ω' ↦ Z (t + 1) ω' - Z t ω') | ℱ t] ω)
    (hdrift₂ : ∀ t, ∀ᵐ ω ∂P, ¬ isOneStep t ω →
      2 * δ ≤ P[(fun ω' ↦ Z (t + 2) ω' - Z t ω') | ℱ t] ω)
    (hlam_drift : (lam ^ 2 / 2) * Real.exp (lam * (2 * B)) * (4 * M₂) ≤ lam * δ) :
    1 - Real.exp (-lam * (z₀ - (B + 1))) ≤ P.real {ω | ∀ t : ℕ, 1 ≤ Z t ω} := by
  let W := twoStepWaiting isOneStep
  let M := twoStepExpProcess P ℱ Z isOneStep lam
  let τ := twoStepStopTime Z isOneStep B
  have hW_meas : ∀ t, MeasurableSet[ℱ t] {ω | W t ω = true} :=
    measurableSet_twoStepWaiting hisOneStep
  have hexp_int : ∀ t, Integrable (fun ω ↦ Real.exp (-lam * Z t ω)) P :=
    integrable_exp_Z hZ hB.le hlam.le hstep_lb hz₀
  have hM_adapt : StronglyAdapted ℱ M := fun t ↦
    StronglyMeasurable.ite (hW_meas t) stronglyMeasurable_condExp
      (Real.continuous_exp.comp_stronglyMeasurable ((hZ t).const_mul (-lam)))
  have hM_int : ∀ t, Integrable (M t) P := fun t ↦ by
    refine ((integrable_condExp (μ := P) (m := ℱ t)
      (f := fun ω' ↦ Real.exp (-lam * Z (t + 1) ω'))).norm.add (hexp_int t).norm).mono'
      ((hM_adapt t).aestronglyMeasurable.mono (ℱ.le t)) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [M]; rw [twoStepExpProcess_def]; split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hM_nonneg : ∀ t, 0 ≤ᵐ[P] M t := fun t ↦ by
    have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ Real.exp (-lam * Z (t + 1) ω') | ℱ t] :=
      condExp_nonneg (Eventually.of_forall fun ω' ↦ (Real.exp_pos _).le)
    filter_upwards [hce_nn] with ω hω
    dsimp only [M]; rw [twoStepExpProcess_def]; split_ifs
    · exact hω
    · exact (Real.exp_pos _).le
  have hstep_sm : ∀ t, P[M (t + 1) | ℱ t] ≤ᵐ[P] M t := by
    intro t
    let S₁ : Set Ω := {ω | W t ω = true}
    let S₂ : Set Ω := {ω | W t ω = false ∧ isOneStep t ω}
    let S₃ : Set Ω := {ω | W t ω = false ∧ ¬ isOneStep t ω}
    have hS₁ : MeasurableSet[ℱ t] S₁ := hW_meas t
    have hS₂ : MeasurableSet[ℱ t] S₂ := by
      have : S₂ = {ω | W t ω = true}ᶜ ∩ {ω | isOneStep t ω} := by ext ω; simp [S₂]
      rw [this]; exact (hW_meas t).compl.inter (hisOneStep t)
    have hS₃ : MeasurableSet[ℱ t] S₃ := by
      have : S₃ = {ω | W t ω = true}ᶜ ∩ {ω | isOneStep t ω}ᶜ := by ext ω; simp [S₃]
      rw [this]; exact (hW_meas t).compl.inter (hisOneStep t).compl
    let f₁ : Ω → ℝ := fun ω ↦ Real.exp (-lam * Z (t + 1) ω)
    let f₂ : Ω → ℝ := P[fun ω' ↦ Real.exp (-lam * Z (t + 2) ω') | ℱ (t + 1)]
    have hM_succ_eq : M (t + 1) = S₁.indicator f₁ + (S₂.indicator f₁ + S₃.indicator f₂) := by
      ext ω
      dsimp only [M, f₁, f₂]; rw [twoStepExpProcess_def]
      have hW1 : twoStepWaiting isOneStep (t + 1) ω =
          (!(twoStepWaiting isOneStep t ω) &&
            !(@decide (isOneStep t ω) (Classical.propDecidable _))) :=
        twoStepWaiting_succ isOneStep t ω
      by_cases hw : W t ω = true
      · have h1 : ω ∈ S₁ := hw
        have h2 : ω ∉ S₂ := by simp [S₂, hw]
        have h3 : ω ∉ S₃ := by simp [S₃, hw]
        have hwf : twoStepWaiting isOneStep (t + 1) ω = false := by
          rw [hW1]; change (!W t ω && _) = false; rw [hw]; simp
        rw [hwf]; simp [h1, h2, h3]
      · have hwf : W t ω = false := Bool.eq_false_iff.mpr hw
        by_cases ho : isOneStep t ω
        · have h1 : ω ∉ S₁ := hw
          have h2 : ω ∈ S₂ := ⟨hwf, ho⟩
          have h3 : ω ∉ S₃ := by simp [S₃, ho]
          have hW_f : twoStepWaiting isOneStep (t + 1) ω = false := by
            rw [hW1]; change (!W t ω && _) = false; rw [hwf]; simp [ho]
          rw [hW_f]; simp [h1, h2, h3]
        · have h1 : ω ∉ S₁ := hw
          have h2 : ω ∉ S₂ := by simp [S₂, ho]
          have h3 : ω ∈ S₃ := ⟨hwf, ho⟩
          have hW_t : twoStepWaiting isOneStep (t + 1) ω = true := by
            rw [hW1]; change (!W t ω && _) = true; rw [hwf]; simp [ho]
          rw [hW_t]; simp [h1, h2, h3]
    have hce_decomp : P[M (t + 1) | ℱ t] =ᵐ[P]
        S₁.indicator (P[f₁ | ℱ t]) +
          (S₂.indicator (P[f₁ | ℱ t]) + S₃.indicator (P[f₂ | ℱ t])) := by
      rw [hM_succ_eq]
      have hc1 := condExp_add ((hexp_int (t + 1)).indicator (ℱ.le t _ hS₁))
        (((hexp_int (t + 1)).indicator (ℱ.le t _ hS₂)).add
          ((integrable_condExp (μ := P) (m := ℱ (t + 1))
            (f := fun ω' ↦ Real.exp (-lam * Z (t + 2) ω'))).indicator (ℱ.le t _ hS₃))) (ℱ t)
      have hc2 := condExp_add ((hexp_int (t + 1)).indicator (ℱ.le t _ hS₂))
        ((integrable_condExp (μ := P) (m := ℱ (t + 1))
          (f := fun ω' ↦ Real.exp (-lam * Z (t + 2) ω'))).indicator (ℱ.le t _ hS₃)) (ℱ t)
      filter_upwards [hc1, hc2, condExp_indicator (hexp_int (t + 1)) hS₁,
        condExp_indicator (hexp_int (t + 1)) hS₂,
        condExp_indicator (integrable_condExp (μ := P) (m := ℱ (t + 1))
          (f := fun ω' ↦ Real.exp (-lam * Z (t + 2) ω'))) hS₃]
        with ω h1 h2 hi1 hi2 hi3
      simp only [Pi.add_apply] at h1 h2 ⊢; rw [h1, h2, hi1, hi2, hi3]
    let C := (lam ^ 2 / 2) * Real.exp (lam * (2 * B))
    let E₀ : Ω → ℝ := fun ω ↦ Real.exp (-lam * Z t ω)
    have hE₀_sm : StronglyMeasurable[ℱ t] E₀ :=
      Real.continuous_exp.comp_stronglyMeasurable ((hZ t).const_mul (-lam))
    have hE₀_bdd : ∀ ω, ‖E₀ ω‖ ≤ Real.exp (-lam * (z₀ - (t : ℝ) * B)) := fun ω ↦ by
      obtain ⟨h0, h1⟩ := exp_Z_bound_of_step_lb hB.le hlam.le hstep_lb hz₀ t ω
      rwa [Real.norm_of_nonneg h0]
    have hce_lin : ∀ {U Usq : Ω → ℝ}, Integrable U P → Integrable Usq P →
        P[fun ω ↦ 1 - lam * U ω + C * Usq ω | ℱ t] =ᵐ[P]
          fun ω ↦ 1 - lam * P[U | ℱ t] ω + C * P[Usq | ℱ t] ω := by
      intro U Usq hU hUsq
      let g₁ : Ω → ℝ := fun _ ↦ (1 : ℝ)
      let g₂ : Ω → ℝ := fun ω ↦ lam * U ω
      let g₃ : Ω → ℝ := fun ω ↦ C * Usq ω
      have hfn : (fun ω ↦ 1 - lam * U ω + C * Usq ω) = (g₁ - g₂) + g₃ := rfl
      have h1 := condExp_add ((integrable_const (1 : ℝ)).sub (hU.const_mul lam))
        (hUsq.const_mul C) (ℱ t)
      have h2 := condExp_sub (integrable_const (1 : ℝ)) (hU.const_mul lam) (ℱ t)
      have hc := condExp_const (ℱ.le t) (1 : ℝ) (μ := P)
      filter_upwards [h1, h2, condExp_smul lam U (ℱ t) (μ := P),
        condExp_smul C Usq (ℱ t) (μ := P)] with ω ha hb hsm1 hsm2
      have ha' : P[(g₁ - g₂) + g₃ | ℱ t] ω = P[g₁ - g₂ | ℱ t] ω + P[g₃ | ℱ t] ω := ha
      have hb' : P[g₁ - g₂ | ℱ t] ω = P[g₁ | ℱ t] ω - P[g₂ | ℱ t] ω := hb
      have hc' : P[g₁ | ℱ t] ω = 1 := congrFun hc ω
      have hsm1' : P[g₂ | ℱ t] ω = lam * P[U | ℱ t] ω := hsm1
      have hsm2' : P[g₃ | ℱ t] ω = C * P[Usq | ℱ t] ω := hsm2
      rw [hfn, ha', hb', hc', hsm1', hsm2']
    let U₁ : Ω → ℝ := fun ω ↦ Z (t + 1) ω - Z t ω
    let U₁sq : Ω → ℝ := fun ω ↦ (Z (t + 1) ω - Z t ω) ^ 2
    have hU₁_sm : StronglyMeasurable[ℱ (t + 1)] U₁ :=
      (hZ (t + 1)).sub ((hZ t).mono (ℱ.mono (Nat.le_succ t)))
    have hU₁_int : Integrable U₁ P :=
      integrable_inc_of_sq (hU₁_sm.aestronglyMeasurable.mono (ℱ.le (t + 1))) (hM₂_bound t).1
    let R₁ : Ω → ℝ := fun ω ↦ 1 - lam * U₁ ω + C * U₁sq ω
    have hR₁_int : Integrable R₁ P :=
      ((integrable_const (1 : ℝ)).sub (hU₁_int.const_mul lam)).add ((hM₂_bound t).1.const_mul C)
    have hER₁_int : Integrable (E₀ * R₁) P :=
      hR₁_int.bdd_mul (hE₀_sm.aestronglyMeasurable.mono (ℱ.le t)) (Eventually.of_forall hE₀_bdd)
    have hdrift_bound1 : P[f₁ | ℱ t] ≤ᵐ[P]
        fun ω ↦ E₀ ω * (1 - lam * P[U₁ | ℱ t] ω + C * P[U₁sq | ℱ t] ω) := by
      have hpt : f₁ ≤ E₀ * R₁ := fun ω ↦ by
        dsimp only [f₁, E₀, R₁, U₁, U₁sq, C]
        have hdecomp : -lam * Z (t + 1) ω =
            -lam * Z t ω + -lam * (Z (t + 1) ω - Z t ω) := by ring
        rw [hdecomp, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (exp_neg_mul_le (by linarith) hlam.le (by linarith [hstep_lb t ω])) (Real.exp_pos _).le
      filter_upwards [condExp_mono (hexp_int (t + 1)) hER₁_int (Eventually.of_forall hpt),
        condExp_mul_of_stronglyMeasurable_left hE₀_sm hER₁_int hR₁_int,
        hce_lin hU₁_int (hM₂_bound t).1] with ω hm hp hr
      have hp' : P[E₀ * R₁ | ℱ t] ω = E₀ ω * P[R₁ | ℱ t] ω := hp
      rw [hp', hr] at hm; exact hm
    let U₂ : Ω → ℝ := fun ω ↦ Z (t + 2) ω - Z t ω
    let U₂sq : Ω → ℝ := fun ω ↦ (Z (t + 2) ω - Z t ω) ^ 2
    have hU₂_sm : StronglyMeasurable[ℱ (t + 2)] U₂ :=
      (hZ (t + 2)).sub ((hZ t).mono (ℱ.mono (by omega)))
    have hU₂sq_int : Integrable U₂sq P := by
      refine (((hM₂_bound (t + 1)).1.const_mul 2).add ((hM₂_bound t).1.const_mul 2)).mono'
        ((hU₂_sm.pow 2).aestronglyMeasurable.mono (ℱ.le (t + 2)))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      change (Z (t + 2) ω - Z t ω) ^ 2 ≤
        2 * (Z (t + 2) ω - Z (t + 1) ω) ^ 2 + 2 * (Z (t + 1) ω - Z t ω) ^ 2
      nlinarith [sq_nonneg ((Z (t + 2) ω - Z (t + 1) ω) - (Z (t + 1) ω - Z t ω))]
    have hU₂_int : Integrable U₂ P :=
      integrable_inc_of_sq (hU₂_sm.aestronglyMeasurable.mono (ℱ.le (t + 2))) hU₂sq_int
    let R₂ : Ω → ℝ := fun ω ↦ 1 - lam * U₂ ω + C * U₂sq ω
    have hR₂_int : Integrable R₂ P :=
      ((integrable_const (1 : ℝ)).sub (hU₂_int.const_mul lam)).add (hU₂sq_int.const_mul C)
    have hER₂_int : Integrable (E₀ * R₂) P :=
      hR₂_int.bdd_mul (hE₀_sm.aestronglyMeasurable.mono (ℱ.le t)) (Eventually.of_forall hE₀_bdd)
    have hU₂sq_ce : P[U₂sq | ℱ t] ≤ᵐ[P] fun _ ↦ 4 * M₂ := by
      let A := fun ω ↦ (Z (t + 2) ω - Z (t + 1) ω) ^ 2
      let B₁ := fun ω ↦ (Z (t + 1) ω - Z t ω) ^ 2
      let A2 : Ω → ℝ := fun ω ↦ (2 : ℝ) * A ω
      let B2 : Ω → ℝ := fun ω ↦ (2 : ℝ) * B₁ ω
      have hle_pt : U₂sq ≤ A2 + B2 := fun ω ↦ by
        dsimp only [U₂sq, A2, B2, A, B₁]; rw [Pi.add_apply]
        nlinarith [sq_nonneg ((Z (t + 2) ω - Z (t + 1) ω) - (Z (t + 1) ω - Z t ω))]
      filter_upwards [condExp_mono hU₂sq_int
          (((hM₂_bound (t + 1)).1.const_mul 2).add ((hM₂_bound t).1.const_mul 2))
          (Eventually.of_forall hle_pt),
        condExp_add ((hM₂_bound (t + 1)).1.const_mul 2) ((hM₂_bound t).1.const_mul 2) (ℱ t),
        condExp_smul (2 : ℝ) A (ℱ t) (μ := P), condExp_smul (2 : ℝ) B₁ (ℱ t) (μ := P),
        condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1)) (μ := P) (f := A),
        condExp_mono (integrable_condExp (μ := P) (m := ℱ (t + 1)) (f := A))
          (integrable_const M₂) (hM₂_bound (t + 1)).2 (m := ℱ t),
        (hM₂_bound t).2] with ω hm2 ha2 hsa hsb hta hma hmb
      have hm2' : P[U₂sq | ℱ t] ω ≤ P[A2 + B2 | ℱ t] ω := hm2
      have ha2' : P[A2 + B2 | ℱ t] ω = P[A2 | ℱ t] ω + P[B2 | ℱ t] ω := ha2
      have hsa' : P[A2 | ℱ t] ω = 2 * P[A | ℱ t] ω := hsa
      have hsb' : P[B2 | ℱ t] ω = 2 * P[B₁ | ℱ t] ω := hsb
      have hta' : P[P[A | ℱ (t + 1)] | ℱ t] ω = P[A | ℱ t] ω := hta
      have hma' : P[A | ℱ t] ω ≤ M₂ := by
        rw [← hta']; exact hma.trans_eq (by rw [condExp_const (ℱ.le t) M₂ (μ := P)])
      have hmb' : P[B₁ | ℱ t] ω ≤ M₂ := hmb
      linarith
    have hdrift_bound2 : P[f₂ | ℱ t] ≤ᵐ[P]
        fun ω ↦ E₀ ω * (1 - lam * P[U₂ | ℱ t] ω + C * (4 * M₂)) := by
      have hpt : (fun ω ↦ Real.exp (-lam * Z (t + 2) ω)) ≤ E₀ * R₂ := fun ω ↦ by
        dsimp only [E₀, R₂, U₂, U₂sq, C]
        have hdecomp : -lam * Z (t + 2) ω =
            -lam * Z t ω + -lam * (Z (t + 2) ω - Z t ω) := by ring
        rw [hdecomp, Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (exp_neg_mul_le (by linarith) hlam.le (by linarith [hstep_lb (t + 1) ω, hstep_lb t ω]))
          (Real.exp_pos _).le
      filter_upwards [condExp_condExp_of_le (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1))
          (μ := P) (f := fun ω' ↦ Real.exp (-lam * Z (t + 2) ω')),
        condExp_mono (hexp_int (t + 2)) hER₂_int (Eventually.of_forall hpt),
        condExp_mul_of_stronglyMeasurable_left hE₀_sm hER₂_int hR₂_int,
        hce_lin hU₂_int hU₂sq_int, hU₂sq_ce] with ω htw hm hp hr hu2
      have htw' : P[f₂ | ℱ t] ω = P[fun ω' ↦ Real.exp (-lam * Z (t + 2) ω') | ℱ t] ω := htw
      have hp' : P[E₀ * R₂ | ℱ t] ω = E₀ ω * P[R₂ | ℱ t] ω := hp
      rw [htw']; rw [hp', hr] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left
        (by nlinarith [show 0 ≤ C by dsimp only [C]; positivity]) (Real.exp_pos _).le)
    let hce_sq_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[U₁sq | ℱ t] :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    filter_upwards [hce_decomp, hdrift_bound1, hdrift_bound2, (hM₂_bound t).2,
      hce_sq_nn, hdrift₁ t, hdrift₂ t] with ω hdec hb1 hb2 hm2 hsq_nn hd1 hd2
    have hsq_nn' : 0 ≤ P[U₁sq | ℱ t] ω := hsq_nn
    have hm2' : P[U₁sq | ℱ t] ω ≤ M₂ := hm2
    have hM₂_nn : 0 ≤ M₂ := le_trans hsq_nn' hm2'
    rw [hdec]; simp only [Pi.add_apply]
    by_cases hw : W t ω = true
    · have h1 : ω ∈ S₁ := hw
      have h2 : ω ∉ S₂ := by simp [S₂, hw]
      have h3 : ω ∉ S₃ := by simp [S₃, hw]
      dsimp only [M]; rw [twoStepExpProcess_def]
      have hw' : twoStepWaiting isOneStep t ω = true := hw
      rw [hw']
      simp [f₁, h1, h2, h3]
    · have hwf : W t ω = false := Bool.eq_false_iff.mpr hw
      have hE_nn : 0 ≤ E₀ ω := (Real.exp_pos _).le
      by_cases ho : isOneStep t ω
      · have h1 : ω ∉ S₁ := hw
        have h2 : ω ∈ S₂ := ⟨hwf, ho⟩
        have h3 : ω ∉ S₃ := by simp [S₃, ho]
        dsimp only [M]; rw [twoStepExpProcess_def]
        have hw' : twoStepWaiting isOneStep t ω = false := hwf
        rw [hw']
        simp only [h1, h2, h3, Set.indicator_of_notMem, Set.indicator_of_mem,
          not_false_eq_true, zero_add, add_zero, Bool.false_eq_true, ↓reduceIte]
        have hd : δ ≤ P[U₁ | ℱ t] ω := hd1 ho
        have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
        have hlam_dr : C * (4 * M₂) ≤ lam * δ := hlam_drift
        have hbr : 1 - lam * P[U₁ | ℱ t] ω + C * P[U₁sq | ℱ t] ω ≤ 1 := by
          have h1' : lam * δ ≤ lam * P[U₁ | ℱ t] ω := mul_le_mul_of_nonneg_left hd hlam.le
          have h2' : C * P[U₁sq | ℱ t] ω ≤ C * M₂ := mul_le_mul_of_nonneg_left hm2' hC_nn
          have h3' : C * M₂ ≤ C * (4 * M₂) := mul_le_mul_of_nonneg_left (by linarith) hC_nn
          linarith
        exact (hb1.trans (mul_le_mul_of_nonneg_left hbr hE_nn)).trans_eq (mul_one _)
      · have h1 : ω ∉ S₁ := hw
        have h2 : ω ∉ S₂ := by simp [S₂, ho]
        have h3 : ω ∈ S₃ := ⟨hwf, ho⟩
        dsimp only [M]; rw [twoStepExpProcess_def]
        have hw' : twoStepWaiting isOneStep t ω = false := hwf
        rw [hw']
        simp only [h1, h2, h3, Set.indicator_of_notMem, Set.indicator_of_mem,
          not_false_eq_true, zero_add, Bool.false_eq_true, ↓reduceIte]
        have hd : 2 * δ ≤ P[U₂ | ℱ t] ω := hd2 ho
        have hlam_dr : C * (4 * M₂) ≤ lam * δ := hlam_drift
        have hbr : 1 - lam * P[U₂ | ℱ t] ω + C * (4 * M₂) ≤ 1 := by
          have h1' : lam * (2 * δ) ≤ lam * P[U₂ | ℱ t] ω := mul_le_mul_of_nonneg_left hd hlam.le
          have h2' : lam * δ ≤ 2 * (lam * δ) := by
            have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
            have : 0 ≤ C * (4 * M₂) := by nlinarith
            linarith
          linarith
        exact (hb2.trans (mul_le_mul_of_nonneg_left hbr hE_nn)).trans_eq (mul_one _)
  have hsuper : Supermartingale M ℱ P := supermartingale_nat hM_adapt hM_int hstep_sm
  have hτ_stop : IsStoppingTime ℱ τ := by
    intro n
    have heq : {ω | τ ω ≤ (n : ℕ∞)} =
        ⋃ k ∈ Finset.range (n + 1), ({ω | W k ω = true}ᶜ ∩ {ω | Z k ω ≤ B + 1}) := by
      ext ω
      change twoStepStopTime Z isOneStep B ω ≤ (n : ℕ∞) ↔ _
      rw [twoStepStopTime_def]
      simp only [Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
      refine ⟨fun hle ↦ ?_, fun ⟨k, hk, hw, hz⟩ ↦ ?_⟩
      · have hne :
            {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧ W m ω = false ∧ Z m ω ≤ B + 1}.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hle
          exact not_le.mpr (ENat.natCast_lt_top n) hle
        have hmem : sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ W n ω = false ∧ Z n ω ≤ B + 1} ∈
            {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ W n ω = false ∧ Z n ω ≤ B + 1} := csInf_mem hne
        change ∃ k : ℕ, (k : ℕ∞) =
          sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ W n ω = false ∧ Z n ω ≤ B + 1} ∧
            W k ω = false ∧ Z k ω ≤ B + 1 at hmem
        rcases hmem with ⟨k, hk_eq, hw, hz⟩
        rw [← hk_eq, ENat.natCast_le_natCast] at hle
        exact ⟨k, Nat.lt_succ_of_le hle, hw, hz⟩
      · exact (sInf_le (show (k : ℕ∞) ∈
            {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ W n ω = false ∧ Z n ω ≤ B + 1} from
            ⟨k, rfl, hw, hz⟩)).trans (ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hk))
    change MeasurableSet[ℱ n] {ω | τ ω ≤ (n : ℕ∞)}
    rw [heq]
    refine MeasurableSet.biUnion (Finset.range (n + 1)).countable_toSet fun k hk ↦
      ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _
        ((hW_meas k).compl.inter ((hZ k).measurable measurableSet_Iic))
  have hM0_le : ∫ ω, M 0 ω ∂P ≤ Real.exp (-lam * z₀) := by
    have h0_eq : M 0 = fun ω ↦ Real.exp (-lam * Z 0 ω) := by
      ext ω; dsimp only [M]; rw [twoStepExpProcess_def]; simp [twoStepWaiting_zero]
    rw [h0_eq]
    have hconst_int : ∫ _ω : Ω, Real.exp (-lam * z₀) ∂P = Real.exp (-lam * z₀) := by simp
    have hle_pt : ∀ ω, Real.exp (-lam * Z 0 ω) ≤ Real.exp (-lam * z₀) := fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hz₀ ω) (neg_nonpos.mpr hlam.le))
    exact (integral_mono (hexp_int 0) (integrable_const (Real.exp (-lam * z₀))) hle_pt).trans_eq
      hconst_int
  have hN_bound : ∀ N : ℕ,
      Real.exp (-lam * (B + 1)) * P.real {ω | τ ω ≤ (N : ℕ∞)} ≤ Real.exp (-lam * z₀) := by
    intro N
    let σ := fun ω ↦ minStoppingTime τ N ω
    have hset : MeasurableSet {ω | τ ω ≤ (N : ℕ∞)} := ℱ.le N _ (hτ_stop N)
    have hpt_lb :
        {ω | τ ω ≤ (N : ℕ∞)}.indicator (fun _ ↦ Real.exp (-lam * (B + 1))) ≤ᵐ[P]
          stoppedValue M fun ω ↦ (σ ω : ℕ∞) := by
      filter_upwards [ae_all_iff.mpr hM_nonneg] with ω hnn
      by_cases hle : τ ω ≤ (N : ℕ∞)
      · rw [Set.indicator_of_mem hle, stoppedValue_minStoppingTime]
        have hne :
            {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧ W m ω = false ∧ Z m ω ≤ B + 1}.Nonempty := by
          by_contra hemp
          have htop : τ ω = ⊤ := by
            dsimp only [τ]; rw [twoStepStopTime_def, Set.not_nonempty_iff_eq_empty.mp hemp,
              sInf_empty]
          rw [htop] at hle; exact not_le.mpr (ENat.natCast_lt_top N) hle
        have hmem := csInf_mem hne
        change ∃ k : ℕ, (k : ℕ∞) =
          sInf {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧ W m ω = false ∧ Z m ω ≤ B + 1} ∧
            W k ω = false ∧ Z k ω ≤ B + 1 at hmem
        rcases hmem with ⟨k, hk_eq, hw, hz⟩
        have hτk : τ ω = (k : ℕ∞) := hk_eq.symm
        have hσk : σ ω = k := by
          dsimp only [σ]; rw [minStoppingTime_of_le hle, hτk, ENat.toNat_natCast]
        change Real.exp (-lam * (B + 1)) ≤ M (σ ω) ω
        rw [hσk]; change Real.exp (-lam * (B + 1)) ≤ twoStepExpProcess P ℱ Z isOneStep lam k ω
        rw [twoStepExpProcess_def]
        have hw' : twoStepWaiting isOneStep k ω = false := hw
        rw [hw']
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [Set.indicator_of_notMem hle]; exact hnn (σ ω)
    calc Real.exp (-lam * (B + 1)) * P.real {ω | τ ω ≤ (N : ℕ∞)}
        = ∫ ω, {ω' | τ ω' ≤ (N : ℕ∞)}.indicator (fun _ ↦ Real.exp (-lam * (B + 1))) ω ∂P := by
          rw [integral_indicator_const _ hset, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, stoppedValue M (fun ω' ↦ (σ ω' : ℕ∞)) ω ∂P :=
          integral_mono_ae ((integrable_const _).indicator hset)
            (hsuper.integrable_stoppedValue_minStoppingTime hτ_stop N) hpt_lb
      _ ≤ ∫ ω, M 0 ω ∂P := hsuper.integral_stoppedValue_min_le hτ_stop N
      _ ≤ Real.exp (-lam * z₀) := hM0_le
  have hunion : {ω | τ ω < ⊤} = ⋃ N : ℕ, {ω | τ ω ≤ (N : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ by lift τ ω to ℕ using h.ne with n; exact ⟨n, le_rfl⟩,
      fun ⟨N, hN⟩ ↦ lt_of_le_of_lt hN (ENat.natCast_lt_top N)⟩
  have hmono_set : Monotone (fun N : ℕ ↦ {ω | τ ω ≤ (N : ℕ∞)}) :=
    fun _ _ hmn _ hω ↦ hω.trans (ENat.natCast_le_natCast.mpr hmn)
  have hlim_bound :
      Real.exp (-lam * (B + 1)) * P.real {ω | τ ω < ⊤} ≤ Real.exp (-lam * z₀) := by
    have htend_m : Tendsto (fun N : ℕ ↦ P {ω | τ ω ≤ (N : ℕ∞)}) atTop
        (𝓝 (P (⋃ N : ℕ, {ω | τ ω ≤ (N : ℕ∞)}))) :=
      tendsto_measure_iUnion_atTop hmono_set
    have htend_r : Tendsto (fun N : ℕ ↦ P.real {ω | τ ω ≤ (N : ℕ∞)}) atTop
        (𝓝 (P.real (⋃ N : ℕ, {ω | τ ω ≤ (N : ℕ∞)}))) :=
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend_m
    have htend := htend_r.const_mul (Real.exp (-lam * (B + 1)))
    rw [← hunion] at htend
    exact le_of_tendsto htend (Eventually.of_forall hN_bound)
  have hsub_surv : {ω | τ ω = ⊤} ⊆ {ω | ∀ t : ℕ, 1 ≤ Z t ω} := by
    intro ω htop t
    have hnot_stop : ∀ k : ℕ, W k ω = false → B + 1 < Z k ω := fun k hw ↦ by
      by_contra hle; push Not at hle
      have hle_top : τ ω ≤ (k : ℕ∞) := by
        dsimp only [τ]; rw [twoStepStopTime_def]; exact sInf_le ⟨k, rfl, hw, hle⟩
      rw [htop] at hle_top; exact not_le.mpr (ENat.natCast_lt_top k) hle_top
    by_cases hw : W t ω = false
    · linarith [hnot_stop t hw]
    · have hwt : W t ω = true := Bool.eq_true_of_not_eq_false hw
      have ht_pos : 0 < t := by
        cases t with | zero => simp [W, twoStepWaiting_zero] at hwt | succ k => exact Nat.succ_pos k
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht_pos
      have ht_eq : t = k + 1 := by omega
      have hwk : W k ω = false := by
        by_contra hkf
        have hwk1 : twoStepWaiting isOneStep (k + 1) ω = false := by
          have hs := twoStepWaiting_succ isOneStep k ω
          have hk_true : twoStepWaiting isOneStep k ω = true := Bool.eq_true_of_not_eq_false hkf
          rw [hs, hk_true]; simp
        have hwk1' : W (k + 1) ω = false := hwk1
        have hwt' : W (k + 1) ω = true := by rw [← ht_eq]; exact hwt
        rw [hwk1'] at hwt'
        exact Bool.false_ne_true hwt'
      have h1 := hnot_stop k hwk
      have h2 := hstep_lb k ω
      rw [ht_eq]; linarith
  have hcompl : P.real {ω | τ ω = ⊤} = 1 - P.real {ω | τ ω < ⊤} := by
    have hset_eq : {ω | τ ω = ⊤} = {ω | τ ω < ⊤}ᶜ := by ext ω; simp [lt_top_iff_ne_top]
    have hmeas_lt : MeasurableSet {ω | τ ω < ⊤} := by
      rw [hunion]; exact MeasurableSet.iUnion fun N ↦ ℱ.le N _ (hτ_stop N)
    rw [hset_eq, probReal_compl_eq_one_sub hmeas_lt]
  have hprob_top_le : P.real {ω | τ ω = ⊤} ≤ P.real {ω | ∀ t : ℕ, 1 ≤ Z t ω} :=
    measureReal_mono hsub_surv (measure_ne_top P _)
  have hdiv : P.real {ω | τ ω < ⊤} ≤ Real.exp (-lam * (z₀ - (B + 1))) := by
    have hmul : Real.exp (-lam * (B + 1)) * P.real {ω | τ ω < ⊤} ≤
        Real.exp (-lam * (B + 1)) * Real.exp (-lam * (z₀ - (B + 1))) :=
      hlim_bound.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hmul
  linarith

end TwoStepVilleSurvival

end Papers.arxiv_2506_18632
