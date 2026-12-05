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

public import Papers.arxiv_2512_15296.Model
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.MeasureTheory.Measure.NNReal
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Markov Generator and Itô Representation of Controlled Debt-to-GDP Dynamics

This module formalizes the infinitesimal Markov generator `\mathcal{L}^u` (`\eqref{hjb2}`) of
Section 3 of Ceci and Semerari (`arXiv:2512.15296v1`, CC BY 4.0) and establishes the continuous
Brownian Itô-process representations of `log(X_t^{u, x})`, `X_t^{u, x}`, and `w(X_t^{u, x})`
for `C^2((0, ∞))` test functions `w`:

1. **Markov generator (`markovGenerator`)**:
   `ℒ^u φ(x) = x (r - g(u) - u) φ'(x) + ½ σ² x² φ''(x)`.
2. **`nnvolume` / Lebesgue integral translation (`map_coe_nnvolume_Ioc_zero`,
   `integral_Ioc_nnvolume_eq_real`, `integrableOn_Ioc_nnvolume_of_real`)**: bridge lemmas between
   `nnvolume` on `Ioc (0 : ℝ≥0) t` and Lebesgue `volume` on `Ioc (0 : ℝ) (t : ℝ)`.
3. **Itô representation (`isItoProcess_log_debtRatio`, `isItoProcess_debtRatio`,
   `isItoProcess_comp_debtRatio`)**: applying `ProbabilityTheory.IsItoProcess.comp_contDiff` and
   `ProbabilityTheory.IsItoProcess.comp_contDiffOn` to `Y_t = log(X_t^{u, x})` and `X_t^{u, x}`.

## Main declarations

* `Papers.arxiv_2512_15296.markovGenerator`, `Papers.arxiv_2512_15296.markovGenerator_def`
* `Papers.arxiv_2512_15296.map_coe_nnvolume_Ioc_zero`,
  `Papers.arxiv_2512_15296.integral_Ioc_nnvolume_eq_real`,
  `Papers.arxiv_2512_15296.integrableOn_Ioc_nnvolume_of_real`
* `Papers.arxiv_2512_15296.isItoProcess_log_debtRatio`,
  `Papers.arxiv_2512_15296.isItoProcess_debtRatio`,
  `Papers.arxiv_2512_15296.isItoProcess_comp_debtRatio`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eq. `\eqref{hjb2}` (lines 496–504): `markovGenerator`.
  * Theorem 3.1 (`\label{VT}`, lines 509–527) preliminaries: `isItoProcess_debtRatio`,
    `isItoProcess_comp_debtRatio`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Markov generator `\mathcal{L}^u` -/

/-- Infinitesimal Markov generator `\mathcal{L}^u \phi(x)` of the controlled debt-to-GDP
diffusion (`\eqref{hjb2}`, lines 500–503):
`\mathcal{L}^u \phi(x) = x (r - g(u) - u) \phi'(x) + \frac{1}{2} \sigma^2 x^2 \phi''(x)`. -/
@[expose] def markovGenerator (r σ : ℝ) (g : ℝ → ℝ) (u : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (r - g u - u) * deriv φ x + (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv φ) x

/-- Definitional unfolding lemma for `markovGenerator`. -/
theorem markovGenerator_def (r σ : ℝ) (g : ℝ → ℝ) (u : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    markovGenerator r σ g u φ x =
      x * (r - g u - u) * deriv φ x + (1 / 2) * σ ^ 2 * x ^ 2 * deriv (deriv φ) x :=
  rfl

/-! ### 2. `nnvolume` / Lebesgue integral translation -/

/-- Pushing forward `nnvolume.restrict (Ioc 0 t)` along `(↑) : ℝ≥0 → ℝ` yields
`volume.restrict (Ioc 0 (t : ℝ))`. -/
theorem map_coe_nnvolume_Ioc_zero (t : ℝ≥0) :
    (nnvolume.restrict (Ioc (0 : ℝ≥0) t)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Ioc (0 : ℝ) (t : ℝ)) = Ioc (0 : ℝ≥0) t := by
    ext s
    simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have hinter : Ioc (0 : ℝ) (t : ℝ) ∩ Ici (0 : ℝ) = Ioc (0 : ℝ) (t : ℝ) :=
    inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter]

/-- Equivalence between `nnvolume`-integrals over `Ioc (0 : ℝ≥0) t` and Lebesgue integrals over
`Ioc (0 : ℝ) (t : ℝ)`. -/
theorem integral_Ioc_nnvolume_eq_real (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ≥0) t, f s ∂nnvolume) = ∫ r in Ioc (0 : ℝ) (t : ℝ), f r.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc (0 : ℝ≥0) t)) (g := fun r : ℝ ↦ f r.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero] at hmap
  rw [hmap]
  exact integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

/-- Equivalence for `IntegrableOn` on `Ioc (0 : ℝ≥0) t` relative to `nnvolume`. -/
theorem integrableOn_Ioc_nnvolume_of_real {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn (fun r : ℝ ↦ f r.toNNReal) (Ioc (0 : ℝ) (t : ℝ)) volume) :
    IntegrableOn f (Ioc (0 : ℝ≥0) t) nnvolume := by
  rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at hf
  exact hf.congr (Filter.Eventually.of_forall fun s ↦ by simp [Function.comp_apply,
    Real.toNNReal_coe])

/-! ### 3. Itô representations of `log(X_t)`, `X_t`, and `w(X_t)` -/

/-- The log debt-to-GDP process `Y_t = log(X_t^{u, x})` is a continuous Brownian Itô process
with drift `r - g(u_t) - u_t - ½ σ²` and constant diffusion `σ`. -/
theorem isItoProcess_log_debtRatio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    IsItoProcess ℱ W P
      (fun t ω ↦ Real.log (debtRatio W r σ g x u t ω))
      (fun t ω ↦ r - g (u t ω) - u t ω - (1 / 2) * σ ^ 2)
      (fun _ _ ↦ σ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ≥0 → Ω → ℝ := fun t ω ↦ r - g (u t ω) - u t ω - (1 / 2) * σ ^ 2
  have ha_pred : IsStronglyPredictable ℱ a :=
    ((stronglyMeasurable_const.sub (hg.1.stronglyMeasurable.comp_measurable hu.1.measurable)).sub
      hu.1).sub stronglyMeasurable_const
  let B : ℝ := |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂| + |(1 / 2) * σ ^ 2|
  have ha_bdd : ∀ t ω, |a t ω| ≤ B := by
    intro t ω
    have hut := hu.2 t ω
    have hgt := hg.2.2.2 _ hut
    have habs_g : |g (u t ω)| ≤ max |gBar₁| |gBar₂| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le gBar₁, hgt.1, le_max_left |gBar₁| |gBar₂|],
        hgt.2.trans ((le_abs_self gBar₂).trans (le_max_right _ _))⟩
    have habs_u : |u t ω| ≤ max |(-U₁)| |U₂| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (-U₁), hut.1, le_max_left |(-U₁)| |U₂|],
        hut.2.trans ((le_abs_self U₂).trans (le_max_right _ _))⟩
    calc |r - g (u t ω) - u t ω - (1 / 2) * σ ^ 2|
        ≤ |r - g (u t ω) - u t ω| + |(1 / 2) * σ ^ 2| := abs_sub _ _
      _ ≤ |r - g (u t ω)| + |u t ω| + |(1 / 2) * σ ^ 2| := by
          linarith [abs_sub (r - g (u t ω)) (u t ω)]
      _ ≤ |r| + |g (u t ω)| + |u t ω| + |(1 / 2) * σ ^ 2| := by
          linarith [abs_sub r (g (u t ω))]
      _ ≤ B := by dsimp [B]; linarith
  have ha_int_real (T : ℝ≥0) (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ a s.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) volume := by
    have hmeas : Measurable (fun s : ℝ ↦ a s.toNNReal ω) :=
      (ha_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_real_toNNReal.prodMk measurable_const)
    refine Integrable.mono' (integrableOn_const (C := B) (by simp)) hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (ha_bdd s.toNNReal ω)
  have ha_int_nn (ω : Ω) (T : ℝ≥0) : IntegrableOn (fun s ↦ a s ω) (Ioc 0 T) nnvolume :=
    integrableOn_Ioc_nnvolume_of_real (ha_int_real T ω)
  have hlog_eq (t : ℝ≥0) (ω : Ω) :
      Real.log (debtRatio W r σ g x u t ω) =
        Real.log x + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + σ * W t ω := by
    rw [debtRatio_def, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp,
      integral_Ioc_nnvolume_eq_real]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2) * σ ^ 2) (Ioc (0 : ℝ) (t : ℝ)) volume :=
      integrableOn_const (by simp)
    have hsub_int : IntegrableOn (fun s : ℝ ↦ r - g (u s.toNNReal ω) - u s.toNNReal ω)
        (Ioc (0 : ℝ) (t : ℝ)) volume := by
      refine ((ha_int_real t ω).add hconst_int).congr (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp [a, Pi.add_apply]
      ring
    have hvol : volume.real (Ioc (0 : ℝ) (t : ℝ)) = (t : ℝ) := by
      rw [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
    have hint_sub : (∫ s in Ioc (0 : ℝ) (t : ℝ), a s.toNNReal ω) =
        (∫ s in Ioc (0 : ℝ) (t : ℝ), (r - g (u s.toNNReal ω) - u s.toNNReal ω)) -
          (1 / 2) * σ ^ 2 * (t : ℝ) := by
      dsimp [a]
      rw [integral_sub hsub_int hconst_int, setIntegral_const, smul_eq_mul, hvol, mul_comm]
    rw [hint_sub]
    ring
  have hlog_pred :
      IsStronglyPredictable ℱ (fun t ω ↦ Real.log (debtRatio W r σ g x u t ω)) := by
    have heq : (fun t ω ↦ Real.log (debtRatio W r σ g x u t ω)) =
        fun t ω ↦ Real.log x + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + σ * W t ω := by
      ext t ω
      exact hlog_eq t ω
    rw [heq]
    exact (stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc ha_pred)).add
      (stronglyMeasurable_const.mul hWp)
  have hlog_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Real.log (debtRatio W r σ g x u t ω)) := by
    filter_upwards [hcW] with ω hcWω
    have heq : (fun t ↦ Real.log (debtRatio W r σ g x u t ω)) =
        fun t ↦ Real.log x + (∫ s in Ioc 0 t, a s ω ∂nnvolume) + σ * W t ω := by
      ext t
      exact hlog_eq t ω
    rw [heq]
    exact (continuous_const.add
      (continuous_integral_Ioc_of_forall_integrable (ha_int_nn ω))).add
      (continuous_const.mul hcWω)
  refine ⟨hW, hcW, hlog_pred, hlog_cont, ha_pred, .of_forall ha_int_nn,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.eval_zero_ae_eq_zero,
    hW.localItoIntegral_const_indist hcW (ξ := fun _ ↦ σ) stronglyMeasurable_const] with ω hW0
    hIσ t
  rw [hlog_eq t ω, hIσ t]
  simp [a, hW0]

/-- By Itô's formula applied to `exp(Y_t)`, the controlled debt-to-GDP process `X_t^{u, x}` is a
continuous Brownian Itô process with drift `X_t^{u, x} (r - g(u_t) - u_t)` and diffusion
`X_t^{u, x} σ`. -/
theorem isItoProcess_debtRatio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    IsItoProcess ℱ W P
      (debtRatio W r σ g x u)
      (fun t ω ↦ debtRatio W r σ g x u t ω * (r - g (u t ω) - u t ω))
      (fun t ω ↦ debtRatio W r σ g x u t ω * σ) := by
  have hY := isItoProcess_log_debtRatio hW hcW hWp r σ hg hx hu
  have hcomp := hY.comp_contDiff (Real.contDiff_exp (n := 2))
  have hexp_eq : (fun t ω ↦ Real.exp (Real.log (debtRatio W r σ g x u t ω))) =
      debtRatio W r σ g x u := by
    ext t ω
    exact Real.exp_log (debtRatio_pos W r σ g hx u t ω)
  have hμ_eq : (fun t ω ↦
      deriv Real.exp (Real.log (debtRatio W r σ g x u t ω)) *
        (r - g (u t ω) - u t ω - (1 / 2) * σ ^ 2) +
      (1 / 2) * deriv (deriv Real.exp) (Real.log (debtRatio W r σ g x u t ω)) *
        ((fun (_ : ℝ≥0) (_ : Ω) ↦ σ) t ω) ^ 2) =
      fun t ω ↦ debtRatio W r σ g x u t ω * (r - g (u t ω) - u t ω) := by
    ext t ω
    rw [Real.deriv_exp, Real.deriv_exp, Real.exp_log (debtRatio_pos W r σ g hx u t ω)]
    ring
  have hσ_eq : (fun t ω ↦
      deriv Real.exp (Real.log (debtRatio W r σ g x u t ω)) *
        ((fun (_ : ℝ≥0) (_ : Ω) ↦ σ) t ω)) =
      fun t ω ↦ debtRatio W r σ g x u t ω * σ := by
    ext t ω
    rw [Real.deriv_exp, Real.exp_log (debtRatio_pos W r σ g hx u t ω)]
  rwa [hexp_eq, hμ_eq, hσ_eq] at hcomp

/-- Applying Itô's formula on `(0, ∞)` to `w(X_t^{u, x})` for any measurable `w : ℝ → ℝ` with
`ContDiffOn ℝ 2 w (Ioi 0)` yields a continuous Brownian Itô process with drift
`\mathcal{L}^{u_t} w(X_t^{u, x})` and diffusion `w'(X_t^{u, x}) X_t^{u, x} σ`. -/
theorem isItoProcess_comp_debtRatio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {w : ℝ → ℝ} (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0)) (hw_meas : Measurable w) :
    IsItoProcess ℱ W P
      (fun t ω ↦ w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω))
      (fun t ω ↦ deriv w (debtRatio W r σ g x u t ω) * (debtRatio W r σ g x u t ω * σ)) := by
  have hX := isItoProcess_debtRatio hW hcW hWp r σ hg hx hu
  have hcomp := hX.comp_contDiffOn isOpen_Ioi hw_c2 hw_meas
    (.of_forall fun ω t ↦ debtRatio_pos W r σ g hx u t ω)
  have hμ_eq : (fun t ω ↦
      deriv w (debtRatio W r σ g x u t ω) *
        (debtRatio W r σ g x u t ω * (r - g (u t ω) - u t ω)) +
      (1 / 2) * deriv (deriv w) (debtRatio W r σ g x u t ω) *
        (debtRatio W r σ g x u t ω * σ) ^ 2) =
      fun t ω ↦ markovGenerator r σ g (u t ω) w (debtRatio W r σ g x u t ω) := by
    ext t ω
    rw [markovGenerator_def]
    ring
  rwa [hμ_eq] at hcomp

end Papers.arxiv_2512_15296
