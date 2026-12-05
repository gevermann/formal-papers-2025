module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.ValueFunction
public import Papers.arxiv_2512_15296.StoppedIdentity

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Process.StochasticInterval

/-!
# Hamilton–Jacobi–Bellman Verification Theorem (Theorem 3.1)

This module formalizes Theorem 3.1 (`\label{VT}`, lines 509–527) of Claudia Ceci and Luca Semerari,
*"Explicit Solution to a government debt reduction problem: a stochastic control approach"*
(`arXiv:2512.15296v1`, CC BY 4.0):

1. **Finite-horizon verification inequality (`verification_horizon_bound`)** and **transversality
   / cost-truncation limits (`verification_transversality_tendsto`,
   `verification_cost_truncation_tendsto`)**, passing `τ_n → ∞` and `T → ∞` via dominated
   convergence.
2. **Verification theorem (`verification_le_costFunctional_of_single`,
   `verification_lower_bound_of_admissible`, `verification_le_valueFunction`,
   `verification_eq_costFunctional_of_admissible`, `verification_eq_valueFunction_of_feedback`)**:
   if `w ∈ C^2((0, ∞))` has polynomial growth `|w(x)| ≤ C₁ (1 + x^m)` and satisfies
   `inf_{u ∈ [-U₁, U₂]} {ℒ^u w(x) + f(x, u) - λ w(x)} ≥ 0` on `(0, ∞)`, then `w(x) ≤ v(x)`; if a
   feedback rule `u^*` attaining the infimum `0` yields an admissible feedback process `u_opt`,
   then `w(x) = v(x) = J(x, u_opt)`.

## Main declarations

* `Papers.arxiv_2512_15296.verification_le_costFunctional_of_single`
* `Papers.arxiv_2512_15296.verification_lower_bound_of_admissible`
* `Papers.arxiv_2512_15296.verification_le_valueFunction`
* `Papers.arxiv_2512_15296.verification_eq_costFunctional_of_admissible`
* `Papers.arxiv_2512_15296.verification_eq_valueFunction_of_feedback`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Theorem 3.1 (`\label{VT}`, lines 509–527).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Finite-horizon lower bound and horizon asymptotics -/

private def verificationRunningBound {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (r σ U₁ gBar₁ x m : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  1 + x ^ m * Real.exp (max (growthRateUpperBound r σ U₁ gBar₁ m) 0 * (T : ℝ)) *
    (⨆ (s : ℝ≥0) (_ : s ≤ T), ENNReal.ofReal (exponentialMartingale (m * σ) W s ω)).toReal

private lemma integrable_verificationRunningBound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (r σ U₁ gBar₁ x m : ℝ) (T : ℝ≥0) :
    Integrable (verificationRunningBound W r σ U₁ gBar₁ x m T) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (integrable_const (1 : ℝ)).add
    ((integrable_iSup_exponentialMartingale hW hcW (m * σ) T).const_mul _)

private lemma verificationRunningBound_nonneg {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (r σ U₁ gBar₁ : ℝ) {x m : ℝ} (hx : 0 < x) (T : ℝ≥0) (ω : Ω) :
    0 ≤ verificationRunningBound W r σ U₁ gBar₁ x m T ω := by
  dsimp [verificationRunningBound]
  have h1 : 0 ≤ (⨆ (s : ℝ≥0) (_ : s ≤ T),
      ENNReal.ofReal (exponentialMartingale (m * σ) W s ω)).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ x ^ m := Real.rpow_nonneg hx.le m
  positivity

private lemma stopped_abs_w_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) {U₁ U₂ : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) {w : ℝ → ℝ}
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (τ : Ω → WithTop ℝ≥0) {s T : ℝ≥0} (hsT : s ≤ T) {ω : Ω}
    (hcWω : Continuous (fun t ↦ W t ω)) :
    |stoppedProcess (fun t ω' ↦ w (debtRatio W r σ g x u t ω')) τ s ω| ≤
      C₁ * verificationRunningBound W r σ U₁ gBar₁ x m T ω := by
  by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact abs_w_debtRatio_le_runningMax W r σ hr hg hx hu hm hC₁ hw_bound hsT hcWω
  · have hlt := lt_of_not_ge hle
    cases hτw : τ ω with
    | top => exact absurd (hτw ▸ le_top) hle
    | coe u₀ =>
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u₀ by rw [hτw]; rfl]
      exact abs_w_debtRatio_le_runningMax W r σ hr hg hx hu hm hC₁ hw_bound
        ((WithTop.coe_le_coe.mp (hτw ▸ hlt.le)).trans hsT) hcWω

private def verificationHorizonLower {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (x : ℝ) (u : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ) (lam : ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ) (ω : Ω) : ℝ :=
  if (t.toNNReal : WithTop ℝ≥0) ≤ τ ω then
    -f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)
  else -lam * stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω

private lemma measurable_stoppedProcess_of_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {X a b : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X a b)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun p : ℝ × Ω ↦ stoppedProcess X τ p.1.toNNReal p.2) := by
  have hs : IsStronglyPredictable ℱ (stoppedProcess X τ) :=
    (hX.stoppedProcess hτ).isStronglyPredictable_X
  exact (hs.mono ℱ.predictable_le_prod).measurable.comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_verificationHorizonLower {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hWp : IsStronglyPredictable ℱ W)
    {r σ : ℝ} {g : ℝ → ℝ} (hg : Measurable g) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {x : ℝ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable ℱ u)
    {w : ℝ → ℝ} (lam : ℝ)
    (hW_ito : IsItoProcess ℱ W P (fun t ω ↦ w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun p : ℝ × Ω ↦ verificationHorizonLower W r σ g f x u w lam τ p.1 p.2) := by
  have hX_meas : Measurable (fun p : ℝ × Ω ↦ debtRatio W r σ g x u p.1.toNNReal p.2) :=
    measurable_debtRatio_prod hWp r σ hg x hu
  have hu_meas : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) :=
    (hu.mono ℱ.predictable_le_prod).measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hf_meas : Measurable (fun p : ℝ × Ω ↦
      f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2)) :=
    hf.comp (hX_meas.prodMk hu_meas)
  have hstop_meas : Measurable (fun p : ℝ × Ω ↦
      stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ p.1.toNNReal p.2) :=
    measurable_stoppedProcess_of_isItoProcess hW_ito hτ
  have hite_pred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) ω ↦
      if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) :=
    IsStronglyPredictable.ite_le
      (stronglyMeasurable_const :
        IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ))) hτ
  have hite_meas : Measurable (fun p : ℝ × Ω ↦
      if (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ) else 0) :=
    (hite_pred.mono ℱ.predictable_le_prod).measurable.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hset_meas : MeasurableSet {p : ℝ × Ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2} := by
    have hpre : {p : ℝ × Ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2} =
        (fun p : ℝ × Ω ↦ if (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2 then (1 : ℝ) else 0) ⁻¹' {1} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      split_ifs with h
      · exact iff_of_true h rfl
      · exact iff_of_false h zero_ne_one
    rw [hpre]
    exact hite_meas (measurableSet_singleton 1)
  unfold verificationHorizonLower
  exact Measurable.ite hset_meas hf_meas.neg (measurable_const.mul hstop_meas)

private lemma verificationHorizonLower_dom {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 0 < m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (lam : ℝ) (τ : Ω → WithTop ℝ≥0) {T : ℝ≥0} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
    ∀ᵐ ω ∂P, |verificationHorizonLower W r σ g f x u w lam τ t ω| ≤
      C * verificationRunningBound W r σ U₁ gBar₁ x m T ω +
        |lam| * (C₁ * verificationRunningBound W r σ U₁ gBar₁ x m T ω) := by
  have htT : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  filter_upwards [hcW] with ω hcWω
  have hM_nn : 0 ≤ verificationRunningBound W r σ U₁ gBar₁ x m T ω :=
    verificationRunningBound_nonneg W r σ U₁ gBar₁ hx T ω
  have hG_nn : 0 ≤ C₁ * verificationRunningBound W r σ U₁ gBar₁ x m T ω :=
    mul_nonneg hC₁.le hM_nn
  by_cases hle : (t.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · simp only [verificationHorizonLower, hle, ↓reduceIte, abs_neg]
    have hf_b := hf.2 _ (debtRatio_pos W r σ g hx u t.toNNReal ω) _ (hu.2 t.toNNReal ω)
    have hX_b := debtRatio_rpow_le_runningMax W r σ hr hg hx hu hm htT hcWω
    have hM_le : 1 + (debtRatio W r σ g x u t.toNNReal ω) ^ m ≤
        verificationRunningBound W r σ U₁ gBar₁ x m T ω := by
      rw [verificationRunningBound]
      exact add_le_add le_rfl hX_b
    have h1 : |f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)| ≤
        C * verificationRunningBound W r σ U₁ gBar₁ x m T ω :=
      hf_b.trans (mul_le_mul_of_nonneg_left hM_le hC.le)
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg lam) hG_nn))
  · simp only [verificationHorizonLower, hle, ↓reduceIte, abs_mul, abs_neg]
    have hstop_b := stopped_abs_w_le W r σ hr hg hx hu hm hC₁ hw_bound τ htT hcWω
    exact (mul_le_mul_of_nonneg_left hstop_b (abs_nonneg lam)).trans
      (le_add_of_nonneg_left (mul_nonneg hC.le hM_nn))

private lemma verification_horizon_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 0 < m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m)) (lam : ℝ)
    (h_ineq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      0 ≤ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) +
        f (debtRatio W r σ g x u t ω) (u t ω) - lam * w (debtRatio W r σ g x u t ω))
    (hW_ito : IsItoProcess ℱ W P (fun t ω ↦ w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hHτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ) else 0))
    (haτ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
      markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) else 0))
    (T : ℝ≥0) :
    ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, verificationHorizonLower W r σ g f x u w lam τ t ω ∂P ≤
      Real.exp (-lam * (T : ℝ)) *
          (∫ ω, stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ T ω ∂P) -
        w x := by
  let M_T := verificationRunningBound W r σ U₁ gBar₁ x m T
  let G_T : Ω → ℝ := fun ω ↦ C₁ * M_T ω
  let K_dom : Ω → ℝ := fun ω ↦ C * M_T ω + |lam| * G_T ω
  have hMT_int : Integrable M_T P := integrable_verificationRunningBound hW hcW r σ U₁ gBar₁ x m T
  have hGT_int : Integrable G_T P := hMT_int.const_mul C₁
  have hKT_int : Integrable K_dom P := (hMT_int.const_mul C).add (hGT_int.const_mul |lam|)
  have hlb_meas : Measurable (fun p : ℝ × Ω ↦
      verificationHorizonLower W r σ g f x u w lam τ p.1 p.2) :=
    measurable_verificationHorizonLower hWp hg.1 hf.1 hu.1 lam hW_ito hτ
  have hlb_dom (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
      ∀ᵐ ω ∂P, |verificationHorizonLower W r σ g f x u w lam τ t ω| ≤ K_dom ω :=
    verificationHorizonLower_dom hcW hr hg hC hm hf hx hu hC₁ hw_bound lam τ ht
  have hlb_int_slice (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
      Integrable (fun ω ↦ verificationHorizonLower W r σ g f x u w lam τ t ω) P :=
    hKT_int.mono' (hlb_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((hlb_dom t ht).mono fun ω hω ↦ (Real.norm_eq_abs _).trans_le hω)
  have hid := finite_horizon_stopped_identity hW hcW hWp hr hg hm hC₁ hx hu hw_c2 hw_meas
    hw_bound hτ hHτ haτ lam T
  rw [hid]
  let νT : Measure ℝ≥0 := (volume.restrict (Ioc (0 : ℝ) (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hνT_eq : νT = nnvolume.restrict (Ioc (0 : ℝ≥0) T) := by
    dsimp [νT]; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure νT :=
    ⟨by dsimp [νT]; rw [NNReal.comap_volume_restrict_Ioc_univ]; exact ENNReal.coe_lt_top⟩
  let a_full : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
    markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) else 0
  have ha_prod : Integrable (Function.uncurry a_full) (νT.prod P) :=
    (haτ.memLp T).integrable one_le_two
  have ha_slice_real : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) (T : ℝ))),
      Integrable (fun ω ↦ a_full t.toNNReal ω) P := by
    rw [← map_coe_nnvolume_Ioc_zero,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.ae_map_iff]
    have ha_slice_nn := (integrable_prod_iff ha_prod.aestronglyMeasurable).mp ha_prod |>.1
    have h1 : ∀ᵐ s ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) T)), Integrable (fun ω ↦ a_full s ω) P :=
      hνT_eq ▸ ha_slice_nn
    filter_upwards [h1] with s hs
    simpa [Real.toNNReal_coe] using hs
  have hstop_meas : Measurable (fun p : ℝ × Ω ↦
      stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ p.1.toNNReal p.2) :=
    measurable_stoppedProcess_of_isItoProcess hW_ito hτ
  have hstop_int_t (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) :
      Integrable (stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal) P := by
    refine hGT_int.mono'
      (hstop_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hcW] with ω hcWω
    exact (Real.norm_eq_abs _).trans_le
      (stopped_abs_w_le W r σ hr hg hx hu hm hC₁ hw_bound τ
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) hcWω)
  have h_lhs_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) *
      ∫ ω, verificationHorizonLower W r σ g f x u w lam τ t ω ∂P)
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    have h_aesm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-lam * t) *
        ∫ ω, verificationHorizonLower W r σ g f x u w lam τ t ω ∂P)
        (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hlb_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    let C_dom : ℝ := Real.exp (|lam| * (T : ℝ)) * ∫ ω, K_dom ω ∂P
    refine (integrableOn_const (C := C_dom) (by simp)).mono' h_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-lam * t) ≤ Real.exp (|lam| * (T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
        _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
    have hint_le :
        |∫ ω, verificationHorizonLower W r σ g f x u w lam τ t ω ∂P| ≤ ∫ ω, K_dom ω ∂P :=
      (abs_integral_le_integral_abs).trans
        (integral_mono_ae (hlb_int_slice t ht).abs hKT_int (hlb_dom t ht))
    exact mul_le_mul hexp_le hint_le (abs_nonneg _) (Real.exp_nonneg _)
  have h_rhs_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) *
      ∫ ω, (a_full t.toNNReal ω -
        lam * stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω) ∂P)
      (Ioc (0 : ℝ) (T : ℝ)) volume := by
    have ha_meas_full : Measurable (fun p : ℝ × Ω ↦ a_full p.1.toNNReal p.2) :=
      ((haτ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
    have h_aesm_rhs : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-lam * t) *
        ∫ ω, (a_full t.toNNReal ω -
          lam * stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω) ∂P)
        (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        (ha_meas_full.sub (measurable_const.mul
          hstop_meas)).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    have ha_bar_int : IntegrableOn (fun t ↦ ∫ ω, a_full t.toNNReal ω ∂P)
        (Ioc (0 : ℝ) (T : ℝ)) volume := by
      rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero, ← hνT_eq,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
      exact (ha_prod.integral_prod_left).congr (.of_forall fun s ↦ by simp [Real.toNNReal_coe])
    have ha_dom : IntegrableOn (fun t ↦ Real.exp (-lam * t) *
        |∫ ω, a_full t.toNNReal ω ∂P|) (Ioc (0 : ℝ) (T : ℝ)) volume := by
      refine (ha_bar_int.norm.const_mul (Real.exp (|lam| * (T : ℝ)))).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          ha_bar_int.aestronglyMeasurable.norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
        _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
    let C_stop : ℝ := Real.exp (|lam| * (T : ℝ)) * (|lam| * ∫ ω, G_T ω ∂P)
    refine (ha_dom.add (integrableOn_const (C := C_stop) (by simp))).mono' h_aesm_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ha_slice_real] with t ht ha_t
    have hexp_le : Real.exp (-lam * t) ≤ Real.exp (|lam| * (T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
        _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
    have hsub_eq : (∫ ω, (a_full t.toNNReal ω -
          lam * stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω) ∂P) =
        (∫ ω, a_full t.toNNReal ω ∂P) - lam *
          ∫ ω, stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω ∂P := by
      rw [integral_sub ha_t ((hstop_int_t t ht).const_mul lam), integral_const_mul]
    have hstop_le : |lam * ∫ ω,
        stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω ∂P| ≤
        |lam| * ∫ ω, G_T ω ∂P := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
      refine (abs_integral_le_integral_abs).trans
        (integral_mono_ae (hstop_int_t t ht).abs hGT_int ?_)
      filter_upwards [hcW] with ω hcWω
      exact stopped_abs_w_le W r σ hr hg hx hu hm hC₁ hw_bound τ
        (Real.toNNReal_le_iff_le_coe.mpr ht.2) hcWω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hsub_eq]
    have h1 : Real.exp (-lam * t) *
        |lam * ∫ ω, stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω ∂P| ≤
        C_stop :=
      mul_le_mul hexp_le hstop_le (abs_nonneg _) (Real.exp_nonneg _)
    calc Real.exp (-lam * t) *
          |(∫ ω, a_full t.toNNReal ω ∂P) -
            lam * ∫ ω,
              stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω ∂P|
        ≤ Real.exp (-lam * t) *
            (|∫ ω, a_full t.toNNReal ω ∂P| +
              |lam * ∫ ω,
                stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) τ t.toNNReal ω ∂P|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-lam * t) * |∫ ω, a_full t.toNNReal ω ∂P| + C_stop := by linarith
  refine setIntegral_mono_ae_restrict h_lhs_int h_rhs_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ha_slice_real] with t ht ha_t
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  refine integral_mono_ae (hlb_int_slice t ht) (ha_t.sub ((hstop_int_t t ht).const_mul lam)) ?_
  filter_upwards [h_ineq] with ω hω
  by_cases hle : (t.toNNReal : WithTop ℝ≥0) ≤ τ ω
  · simp only [verificationHorizonLower, hle, ↓reduceIte]
    rw [stoppedProcess_eq_of_le hle]
    have h1 := hω t.toNNReal
    linarith
  · simp only [verificationHorizonLower, hle, ↓reduceIte, zero_sub, neg_mul, le_rfl]

private lemma verification_horizon_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 0 < m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m)) (lam : ℝ)
    (h_ineq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      0 ≤ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) +
        f (debtRatio W r σ g x u t ω) (u t ω) - lam * w (debtRatio W r σ g x u t ω))
    (hW_ito : IsItoProcess ℱ W P (fun t ω ↦ w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ)))
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ_loc : IsLocalizingSequence ℱ τ P)
    (hHτ : ∀ n, BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then
      deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ) else 0))
    (haτ : ∀ n, BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then
      markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) else 0))
    (T : ℝ≥0) :
    w x ≤ Real.exp (-lam * (T : ℝ)) * (∫ ω, w (debtRatio W r σ g x u T ω) ∂P) +
      ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        (∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P) := by
  let M_T := verificationRunningBound W r σ U₁ gBar₁ x m T
  let G_T : Ω → ℝ := fun ω ↦ C₁ * M_T ω
  let K_dom : Ω → ℝ := fun ω ↦ C * M_T ω + |lam| * G_T ω
  have hMT_int : Integrable M_T P := integrable_verificationRunningBound hW hcW r σ U₁ gBar₁ x m T
  have hGT_int : Integrable G_T P := hMT_int.const_mul C₁
  have hKT_int : Integrable K_dom P := (hMT_int.const_mul C).add (hGT_int.const_mul |lam|)
  have h_step (n : ℕ) := verification_horizon_step hW hcW hWp hr hg hC hm hf hx hu hC₁ hw_c2
    hw_meas hw_bound lam h_ineq hW_ito (hτ_loc.isStoppingTime n) (hHτ n) (haτ n) T
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, verificationHorizonLower W r σ g f x u w lam (τ n) t ω ∂P)
      atTop (𝓝 (∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, (-f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ Real.exp (|lam| * (T : ℝ)) * ∫ ω, K_dom ω ∂P) ?_
      (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hlb_meas := measurable_verificationHorizonLower hWp hg.1 hf.1 hu.1 lam hW_ito
        (hτ_loc.isStoppingTime n)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hlb_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · intro n
      have hlb_meas := measurable_verificationHorizonLower hWp hg.1 hf.1 hu.1 lam hW_ito
        (hτ_loc.isStoppingTime n)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hlb_dom := verificationHorizonLower_dom (σ := σ) hcW hr hg hC hm hf hx hu hC₁
        hw_bound lam (τ n) ht
      have hlb_slice :
          Integrable (fun ω ↦ verificationHorizonLower W r σ g f x u w lam (τ n) t ω) P :=
        hKT_int.mono' (hlb_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (hlb_dom.mono fun ω hω ↦ (Real.norm_eq_abs _).trans_le hω)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-lam * t) ≤ Real.exp (|lam| * (T : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        calc -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1.le
          _ ≤ |lam| * (T : ℝ) := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
      have hint_le :
          |∫ ω, verificationHorizonLower W r σ g f x u w lam (τ n) t ω ∂P| ≤ ∫ ω, K_dom ω ∂P :=
        (abs_integral_le_integral_abs).trans
          (integral_mono_ae hlb_slice.abs hKT_int hlb_dom)
      exact mul_le_mul hexp_le hint_le (abs_nonneg _) (Real.exp_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h_inner : Tendsto (fun n : ℕ ↦
          ∫ ω, verificationHorizonLower W r σ g f x u w lam (τ n) t ω ∂P) atTop
          (𝓝 (∫ ω, (-f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence K_dom (fun n ↦ ?_) hKT_int (fun n ↦ ?_) ?_
        · have hlb_meas := measurable_verificationHorizonLower hWp hg.1 hf.1 hu.1 lam hW_ito
            (hτ_loc.isStoppingTime n)
          exact (hlb_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · exact (verificationHorizonLower_dom hcW hr hg hC hm hf hx hu hC₁ hw_bound lam
            (τ n) ht).mono fun ω hω ↦ (Real.norm_eq_abs _).trans_le hω
        · filter_upwards [hτ_loc.tendsto_top] with ω hτ_top
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually (Ioi_mem_nhds
            (WithTop.coe_lt_top t.toNNReal)))
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
          have hle : (t.toNNReal : WithTop ℝ≥0) ≤ τ n ω := (hN n hn).le
          simp only [verificationHorizonLower, hle, ↓reduceIte]
      exact tendsto_const_nhds.mul h_inner
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      Real.exp (-lam * (T : ℝ)) *
        (∫ ω, stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) (τ n) T ω ∂P) - w x)
      atTop (𝓝 (Real.exp (-lam * (T : ℝ)) * (∫ ω, w (debtRatio W r σ g x u T ω) ∂P) - w x)) := by
    have h_inner : Tendsto (fun n : ℕ ↦
        ∫ ω, stoppedProcess (fun s ω' ↦ w (debtRatio W r σ g x u s ω')) (τ n) T ω ∂P)
        atTop (𝓝 (∫ ω, w (debtRatio W r σ g x u T ω) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence G_T ?_ hGT_int ?_ ?_
      · intro n
        exact ((hW_ito.stoppedProcess (hτ_loc.isStoppingTime n)).isStronglyPredictable_X.mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable
      · intro n
        filter_upwards [hcW] with ω hcWω
        exact (Real.norm_eq_abs _).trans_le
          (stopped_abs_w_le W r σ hr hg hx hu hm hC₁ hw_bound (τ n) le_rfl hcWω)
      · filter_upwards [hτ_loc.tendsto_top] with ω hτ_top
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually (Ioi_mem_nhds
          (WithTop.coe_lt_top T)))
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        dsimp only
        rw [stoppedProcess_eq_of_le (hN n hn).le]
    exact (tendsto_const_nhds.mul h_inner).sub_const (w x)
  have hlim_le : ∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, (-f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P ≤
      Real.exp (-lam * (T : ℝ)) * (∫ ω, w (debtRatio W r σ g x u T ω) ∂P) - w x :=
    le_of_tendsto_of_tendsto hlim_rhs hlim_lhs (.of_forall h_step)
  have hneg_eq : (∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, (-f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P) =
      -(∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
        ∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P) := by
    calc (∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
            ∫ ω, (-f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P)
        = ∫ t in Ioc (0 : ℝ) (T : ℝ),
            -(Real.exp (-lam * t) *
              ∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
          rw [integral_neg, mul_neg]
      _ = -(∫ t in Ioc (0 : ℝ) (T : ℝ), Real.exp (-lam * t) *
            ∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P) := integral_neg _
  rw [hneg_eq] at hlim_le
  linarith

private lemma verification_transversality_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m)) :
    Tendsto (fun N : ℕ ↦
      Real.exp (-lam * (N : ℝ)) * (∫ ω, w (debtRatio W r σ g x u (N : ℝ≥0) ω) ∂P))
      atTop (𝓝 0) := by
  let X := debtRatio W r σ g x u
  have hbound (N : ℕ) :
      ‖Real.exp (-lam * (N : ℝ)) * (∫ ω, w (X (N : ℝ≥0) ω) ∂P)‖ ≤
        C₁ * Real.exp (-lam * (N : ℝ)) +
          C₁ * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * (N : ℝ)) := by
    have hX_sm : StronglyMeasurable (fun ω ↦ X (N : ℝ≥0) ω) :=
      stronglyMeasurable_debtRatio hW r σ hg.1 x hu.1 (N : ℝ≥0)
    have hX_int : Integrable (fun ω ↦ (X (N : ℝ≥0) ω) ^ m) P :=
      integrable_debtRatio_rpow hW hr hg hx hu hm (N : ℝ≥0)
    have hdom_w : Integrable (fun ω ↦ C₁ * (1 + (X (N : ℝ≥0) ω) ^ m)) P :=
      ((integrable_const (1 : ℝ)).add hX_int).const_mul C₁
    have hw_int : Integrable (fun ω ↦ w (X (N : ℝ≥0) ω)) P :=
      hdom_w.mono' (hw_meas.comp hX_sm.measurable).aestronglyMeasurable
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
          (hw_bound _ (debtRatio_pos W r σ g hx u (N : ℝ≥0) ω)))
    have hint_w : |∫ ω, w (X (N : ℝ≥0) ω) ∂P| ≤
        C₁ * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (N : ℝ))) := by
      calc |∫ ω, w (X (N : ℝ≥0) ω) ∂P|
          ≤ ∫ ω, |w (X (N : ℝ≥0) ω)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, C₁ * (1 + (X (N : ℝ≥0) ω) ^ m) ∂P :=
            integral_mono hw_int.abs hdom_w
              fun ω ↦ hw_bound _ (debtRatio_pos W r σ g hx u (N : ℝ≥0) ω)
        _ = C₁ * (1 + ∫ ω, (X (N : ℝ≥0) ω) ^ m ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const 1) hX_int,
              integral_const, probReal_univ, one_smul]
        _ ≤ C₁ * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (integral_debtRatio_rpow_le hW hr hg hx hu hm (N : ℝ≥0))) hC₁.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul : Real.exp (-lam * (N : ℝ)) * |∫ ω, w (X (N : ℝ≥0) ω) ∂P| ≤
        Real.exp (-lam * (N : ℝ)) *
          (C₁ * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left hint_w (Real.exp_nonneg _)
    have hexp_eq : Real.exp (-lam * (N : ℝ)) *
        Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (N : ℝ)) =
        Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * (N : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-lam * (N : ℝ)) * |∫ ω, w (X (N : ℝ≥0) ω) ∂P|
        ≤ C₁ * Real.exp (-lam * (N : ℝ)) +
            C₁ * x ^ m * (Real.exp (-lam * (N : ℝ)) *
              Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (N : ℝ))) := by linarith
      _ = C₁ * Real.exp (-lam * (N : ℝ)) +
            C₁ * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * (N : ℝ)) := by
          rw [hexp_eq]
  have ht1 : Tendsto (fun N : ℕ ↦ C₁ * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) := by
    have h_lin : Tendsto (fun N : ℕ ↦ -lam * (N : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hlam0 tendsto_natCast_atTop_atTop)).congr
        fun N ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h_lin).const_mul C₁
  have ht2 : Tendsto (fun N : ℕ ↦
      C₁ * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * (N : ℝ)))
      atTop (𝓝 0) := by
    have h_lin : Tendsto (fun N : ℕ ↦
        -(lam - growthRateUpperBound r σ U₁ gBar₁ m) * (N : ℝ)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (sub_pos.mpr hlam) tendsto_natCast_atTop_atTop)).congr
        fun N ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h_lin).const_mul (C₁ * x ^ m)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using ht1.add ht2) (fun _ ↦ norm_nonneg _) hbound)

private lemma verification_cost_truncation_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ioc (0 : ℝ) (N : ℝ), Real.exp (-lam * t) *
        ∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P)
      atTop (𝓝 (costFunctional W P r σ g f lam x u)) := by
  let X := debtRatio W r σ g x u
  have hint_joint := integrable_discounted_cost hW hWp hr hg hC hm hf hlam0 hlam hx hu
  have hint_outer : IntegrableOn (fun t : ℝ ↦
      Real.exp (-lam * t) * ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P) (Ioi (0 : ℝ)) := by
    have h_eq : (fun t : ℝ ↦ Real.exp (-lam * t) * ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P) =
        fun t : ℝ ↦ ∫ ω, Real.exp (-lam * t) * f (X t.toNNReal ω) (u t.toNNReal ω) ∂P := by
      ext t
      exact (integral_const_mul _ _).symm
    rw [h_eq]
    exact hint_joint.integral_prod_left
  have hcost_eq : costFunctional W P r σ g f lam x u =
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) *
        ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P := by
    rw [costFunctional_def, ← integral_prod_symm (fun p : ℝ × Ω ↦
        Real.exp (-lam * p.1) * f (X p.1.toNNReal p.2) (u p.1.toNNReal p.2)) hint_joint,
      integral_prod _ hint_joint]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      integral_const_mul (Real.exp (-lam * t)) (fun ω ↦ f (X t.toNNReal ω) (u t.toNNReal ω))
  rw [hcost_eq]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P
  have hind_eq (N : ℕ) :
      (∫ t in Ioc (0 : ℝ) (N : ℝ),
        Real.exp (-lam * t) * ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P) =
        ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (N : ℝ)).indicator φ t := by
    change (∫ t in Ioc (0 : ℝ) (N : ℝ), φ t) =
      ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (N : ℝ)).indicator φ t
    rw [← integral_indicator measurableSet_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [indicator_apply_eq_zero]
    intro hmem
    exact absurd hmem.1 ht
  have h_rew :
      (fun N : ℕ ↦ ∫ t in Ioc (0 : ℝ) (N : ℝ),
        Real.exp (-lam * t) * ∫ ω, f (X t.toNNReal ω) (u t.toNNReal ω) ∂P) =
      fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (N : ℝ)).indicator φ t :=
    funext hind_eq
  rw [h_rew]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖φ t‖)
    (fun N ↦ hint_outer.aestronglyMeasurable.indicator measurableSet_Ioc) hint_outer.norm
    (fun N ↦ .of_forall fun t ↦ by by_cases ht : t ∈ Ioc (0 : ℝ) (N : ℝ) <;> simp [ht]) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨N, hN⟩ := exists_nat_ge t
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  dsimp only
  have hmem : t ∈ Ioc (0 : ℝ) (k : ℝ) := ⟨ht, hN.trans (Nat.cast_le.mpr hk)⟩
  exact (indicator_of_mem hmem φ).symm

/-! ### 2. Main Verification Theorems (Theorem 3.1) -/

/-- Single-policy verification inequality: if `w ∈ C^2((0, ∞))` satisfies the growth bound
`|w(y)| ≤ C₁ (1 + y^m)` and `0 ≤ ℒ^{u_t} w(X_t) + f(X_t, u_t) - λ w(X_t)` a.s. along an
admissible control `u`, then `w(x) ≤ J(x, u)`. -/
theorem verification_le_costFunctional_of_single {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (h_ineq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      0 ≤ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) +
        f (debtRatio W r σ g x u t ω) (u t ω) - lam * w (debtRatio W r σ g x u t ω)) :
    w x ≤ costFunctional W P r σ g f lam x u := by
  have hm_pos : 0 < m := by linarith
  have hW_ito := isItoProcess_comp_debtRatio hW hcW hWp r σ hg hx hu hw_c2 hw_meas
  have hdrift_loc := locallyBrownianIntegrable_markovGenerator hW hcW hWp r σ hg hx hu
    hw_c2 hw_meas
  obtain ⟨τ, hτ_loc, _, _, hHτ, haτ⟩ :=
    exists_simultaneous_localization hW_ito.locallyBrownianIntegrable_diff hdrift_loc
  have hterm_tendsto := verification_transversality_tendsto hW hr hg hm_pos hC₁ hlam0 hlam
    hx hu hw_meas hw_bound
  have hint_tendsto := verification_cost_truncation_tendsto hW hWp hr hg hC hm hf hlam0 hlam hx hu
  have h_all : Tendsto (fun N : ℕ ↦
      Real.exp (-lam * (N : ℝ)) * (∫ ω, w (debtRatio W r σ g x u (N : ℝ≥0) ω) ∂P) +
        ∫ t in Ioc (0 : ℝ) (N : ℝ), Real.exp (-lam * t) *
          ∫ ω, f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω) ∂P)
      atTop (𝓝 (0 + costFunctional W P r σ g f lam x u)) :=
    hterm_tendsto.add hint_tendsto
  rw [zero_add] at h_all
  exact ge_of_tendsto h_all (.of_forall fun N ↦
    verification_horizon_bound hW hcW hWp hr hg hC hm_pos hf hx hu hC₁ hw_c2 hw_meas hw_bound
      lam h_ineq hW_ito hτ_loc hHτ haτ (N : ℝ≥0))

/-- Lower-bound verification over any admissible control `u ∈ 𝒰` under the pointwise HJB
inequality `ℒ^v w(y) + f(y, v) - λ w(y) ≥ 0`. -/
theorem verification_lower_bound_of_admissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (h_hjb : ∀ y : ℝ, 0 < y → ∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ g v w y + f y v - lam * w y) :
    w x ≤ costFunctional W P r σ g f lam x u :=
  verification_le_costFunctional_of_single hW hcW hWp hr hg hC hm hf hlam0 hlam hx hu hC₁
    hw_c2 hw_meas hw_bound
    (.of_forall fun ω t ↦ h_hjb _ (debtRatio_pos W r σ g hx u t ω) _ (hu.2 t ω))

/-- **Theorem 3.1 (Part 1)**: If `w ∈ C^2((0, ∞))` has polynomial growth
`|w(y)| ≤ C₁ (1 + y^m)` and satisfies
`inf_{v ∈ [-U₁, U₂]} {ℒ^v w(y) + f(y, v) - λ w(y)} ≥ 0` on `(0, ∞)`, then `w(x) ≤ v(x)` for
all `x > 0`. -/
theorem verification_le_valueFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU : -U₁ ≤ U₂) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (h_hjb : ∀ y : ℝ, 0 < y →
      0 ≤ sInf ((fun v ↦ markovGenerator r σ g v w y + f y v - lam * w y) '' Icc (-U₁) U₂))
    {x : ℝ} (hx : 0 < x) :
    w x ≤ valueFunction ℱ W P r σ U₁ U₂ g f lam x := by
  have h_pt (y : ℝ) (hy : 0 < y) (v : ℝ) (hv : v ∈ Icc (-U₁) U₂) :
      0 ≤ markovGenerator r σ g v w y + f y v - lam * w y := by
    have hbdd : BddBelow
        ((fun u ↦ markovGenerator r σ g u w y + f y u - lam * w y) '' Icc (-U₁) U₂) := by
      let B_u : ℝ := |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂|
      let L : ℝ := -(|y * deriv w y| * B_u) + (1 / 2) * σ ^ 2 * y ^ 2 * deriv (deriv w) y -
        C * (1 + y ^ m) - lam * w y
      refine ⟨L, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hgu := hg.2.2.2 u hu
      have habs_g : |g u| ≤ max |gBar₁| |gBar₂| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le gBar₁, hgu.1, le_max_left |gBar₁| |gBar₂|],
          hgu.2.trans ((le_abs_self gBar₂).trans (le_max_right _ _))⟩
      have habs_u : |u| ≤ max |(-U₁)| |U₂| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (-U₁), hu.1, le_max_left |(-U₁)| |U₂|],
          hu.2.trans ((le_abs_self U₂).trans (le_max_right _ _))⟩
      have hdr_le : |r - g u - u| ≤ B_u := by
        calc |r - g u - u| ≤ |r - g u| + |u| := abs_sub _ _
          _ ≤ |r| + |g u| + |u| := by linarith [abs_sub r (g u)]
          _ ≤ B_u := by dsimp [B_u]; linarith
      have hprod : -(|y * deriv w y| * B_u) ≤ y * (r - g u - u) * deriv w y := by
        have habs : |y * (r - g u - u) * deriv w y| ≤ |y * deriv w y| * B_u := by
          calc |y * (r - g u - u) * deriv w y|
              = |y * deriv w y| * |r - g u - u| := by rw [← abs_mul]; ring_nf
            _ ≤ |y * deriv w y| * B_u := mul_le_mul_of_nonneg_left hdr_le (abs_nonneg _)
        linarith [(abs_le.mp habs).1]
      have hf_low : -(C * (1 + y ^ m)) ≤ f y u := (abs_le.mp (hf.2 y hy u hu)).1
      dsimp only
      rw [markovGenerator_def]
      dsimp [L]
      linarith
    exact (h_hjb y hy).trans (csInf_le hbdd ⟨v, hv, rfl⟩)
  rw [valueFunction_def]
  refine le_csInf ⟨costFunctional W P r σ g f lam x (fun _ _ ↦ -U₁),
    ⟨fun _ _ ↦ -U₁, isAdmissiblePolicy_const ℱ ⟨le_rfl, hU⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact verification_lower_bound_of_admissible hW hcW hWp hr hg hC hm hf hlam0 hlam hx hu
    hC₁ hw_c2 hw_meas hw_bound h_pt

/-- Equality verification along a single admissible control attaining `ℒ^{u_t} w + f - λ w = 0`. -/
theorem verification_eq_costFunctional_of_admissible {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (h_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) +
        f (debtRatio W r σ g x u t ω) (u t ω) - lam * w (debtRatio W r σ g x u t ω) = 0) :
    w x = costFunctional W P r σ g f lam x u := by
  have hle := verification_le_costFunctional_of_single hW hcW hWp hr hg hC hm hf hlam0 hlam hx hu
    hC₁ hw_c2 hw_meas hw_bound (h_eq.mono fun ω hω t ↦ (hω t).ge)
  have hf_neg : HasPolynomialCostBound U₁ U₂ C m (-f) :=
    ⟨hf.1.neg, fun y hy v hv ↦ by simpa [Pi.neg_apply, abs_neg] using hf.2 y hy v hv⟩
  have hderiv_neg : deriv (fun y ↦ -w y) = fun y ↦ -deriv w y := by
    ext y
    exact deriv.neg
  have hderiv2_neg : deriv (deriv (fun y ↦ -w y)) = fun y ↦ -deriv (deriv w) y := by
    rw [hderiv_neg]
    ext y
    exact deriv.neg
  have hge_neg := verification_le_costFunctional_of_single hW hcW hWp hr hg hC hm hf_neg hlam0
    hlam hx hu hC₁ hw_c2.neg hw_meas.neg (fun y hy ↦ by simpa [abs_neg] using hw_bound y hy)
    (h_eq.mono fun ω hω t ↦ by
      have ht := hω t
      have hgen : markovGenerator r σ g (u t ω) (fun y ↦ -w y) (debtRatio W r σ g x u t ω) =
          -markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) := by
        rw [markovGenerator_def, markovGenerator_def, hderiv2_neg, hderiv_neg]
        ring
      change 0 ≤ markovGenerator r σ g (u t ω) (fun y ↦ -w y) (debtRatio W r σ g x u t ω) +
        (-f (debtRatio W r σ g x u t ω) (u t ω)) - lam * (-w (debtRatio W r σ g x u t ω))
      rw [hgen]
      linarith)
  have hcost_neg : costFunctional W P r σ g (-f) lam x u =
      -costFunctional W P r σ g f lam x u := by
    simp_rw [costFunctional_def, Pi.neg_apply, mul_neg, integral_neg]
  change (-w) x ≤ costFunctional W P r σ g (-f) lam x u at hge_neg
  rw [Pi.neg_apply, hcost_neg] at hge_neg
  linarith

/-- **Theorem 3.1 (Part 2)**: Under the hypotheses of Part 1, if a feedback rule
`uStar : ℝ → ℝ` takes values in `[-U₁, U₂]`, attains
`ℒ^{u^*(y)} w(y) + f(y, u^*(y)) - λ w(y) = 0` for all `y > 0`, and induces an admissible
feedback control `u_opt_t = u^*(X_t^{u_opt, x})`, then `w(x) = v(x) = J(x, u_opt)` so `u_opt` is
optimal. -/
theorem verification_eq_valueFunction_of_feedback {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU : -U₁ ≤ U₂) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {w : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w)
    (hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m))
    (h_hjb : ∀ y : ℝ, 0 < y →
      0 ≤ sInf ((fun v ↦ markovGenerator r σ g v w y + f y v - lam * w y) '' Icc (-U₁) U₂))
    {uStar : ℝ → ℝ} (huStar_attains : ∀ y : ℝ, 0 < y →
      markovGenerator r σ g (uStar y) w y + f y (uStar y) - lam * w y = 0)
    {x : ℝ} (hx : 0 < x) {u_opt : ℝ≥0 → Ω → ℝ} (hu_opt_adm : IsAdmissiblePolicy ℱ U₁ U₂ u_opt)
    (hu_opt_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u_opt t ω = uStar (debtRatio W r σ g x u_opt t ω)) :
    w x = valueFunction ℱ W P r σ U₁ U₂ g f lam x ∧
      costFunctional W P r σ g f lam x u_opt = valueFunction ℱ W P r σ U₁ U₂ g f lam x := by
  have hw_le : w x ≤ valueFunction ℱ W P r σ U₁ U₂ g f lam x :=
    verification_le_valueFunction hW hcW hWp hr hU hg hC hm hf hlam0 hlam hC₁ hw_c2 hw_meas
      hw_bound h_hjb hx
  have hv_le : valueFunction ℱ W P r σ U₁ U₂ g f lam x ≤
      costFunctional W P r σ g f lam x u_opt := by
    rw [valueFunction_def]
    exact csInf_le (bddBelow_costFunctional_image hW hWp hr hg hC hm hf hlam0 hlam hx)
      ⟨u_opt, hu_opt_adm, rfl⟩
  have hw_eq : w x = costFunctional W P r σ g f lam x u_opt :=
    verification_eq_costFunctional_of_admissible hW hcW hWp hr hg hC hm hf hlam0 hlam hx
      hu_opt_adm hC₁ hw_c2 hw_meas hw_bound (hu_opt_eq.mono fun ω hω t ↦ by
        rw [hω t]
        exact huStar_attains _ (debtRatio_pos W r σ g hx u_opt t ω))
  exact ⟨le_antisymm hw_le (hv_le.trans_eq hw_eq.symm),
    le_antisymm (hw_eq ▸ hw_le) hv_le⟩

end Papers.arxiv_2512_15296
