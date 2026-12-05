module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.MarkovReflection
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Parameter Splitting Mechanism, Engineered Models, and Non-Analyticity

Formalization of Section 3.2 of Christian Ferko and James Halverson,
*"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Parameter Splitting Mechanism (eqs. 3.5–3.9)**: `ParameterSplitNN` (factorized parameter
  density $P(\theta_0, \theta_+, \theta_-) = p_0(\theta_0) p_+(\theta_0, \theta_+)
  p_-(\theta_0, \theta_-)$, decoupling at positive/negative times, and parameter absorption via a
  measure-preserving involution $\tau$), `ParameterSplitNN.toNeuralNetwork`, time-reflection
  symmetry `ParameterSplitNN.isTimeSymmetric` (eq. 3.5), and reflection positivity
  `ParameterSplitNN.isReflectionPositive` (eq. 3.9).
- **Engineered Parameter Splitting about $t = 0$ (eqs. 3.11–3.17)**: `promotedArch` and
  `promotedParameterSplitNN` / `promotedNN` promoting any seed neural network to a reflection-
  positive, time-symmetric model (`promotedNN_isReflectionPositive`, `promotedNN_isTimeSymmetric`,
  `promotedNN_isNNQM`), together with an explicit proof that `promotedCosNN` breaks stationarity
  `IsStationary` (`schwinger_two_promotedCosNN_neg_one_one`,
  `schwinger_two_promotedCosNN_one_three`, `not_isStationary_promotedCosNN`).
- **Analyticity vs. Parameter Splitting at All Times (lines 659–691)**: `HasParameterSplittingAt`,
  time-indexed splitting `HasParameterSplittingAtAllTimes`, local parameter-independence, local
  evenness, and vanishing first derivative at any analyticity point
  (`hasParameterSplittingAt_eventuallyEq_of_analyticAt`,
  `hasParameterSplittingAt_eventually_even_of_analyticAt`,
  `hasParameterSplittingAt_deriv_eq_zero_of_analyticAt`), global constancy and non-analyticity on
  any open neighborhood `(a₀ - R, a₀ + R)` (`R > 0`) under time-indexed parameter splitting
  (`hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo`,
  `not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes`), a constant-architecture
  counterexample (`constGaussianNN`, `hasParameterSplittingAtAllTimes_constGaussianNN`) showing
  non-constancy is necessary, and a non-constant Rademacher consistency witness (`rademacherNN`,
  `rademacherSplitEquiv`, `hasParameterSplittingAtAllTimes_rademacherNN`,
  `rademacherNN_nonconstant_and_not_analyticOnNhd_Ioo`).
- **Differentiable-Path Discrete Commutator Vanishing (line 695 & Appendix A)**:
  `discreteCommutator`, `tendsto_discreteCommutator_zero`, and
  `tendsto_integral_discreteCommutator_zero`.

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 3.2:
    - Eqs. (3.4)–(3.9) `\label{nn_rp_condition}`,
      `\label{param_splitting_final}` (`ParameterSplitNN`, `ParameterSplitNN.isTimeSymmetric`,
      `ParameterSplitNN.isReflectionPositive`).
    - Eqs. (3.11)–(3.17) `\label{promote_phis}`,
      `\label{explicit_absorption}` (`promotedArch`, `promotedParameterSplitNN`, `promotedNN`,
      `promotedNN_isReflectionPositive`, `promotedNN_isTimeSymmetric`, `promotedNN_isNNQM`).
    - Line 649 (`promotedCosNN`, `schwinger_two_promotedCosNN_neg_one_one`,
      `schwinger_two_promotedCosNN_one_three`, `not_isStationary_promotedCosNN`).
    - Lines 654–691 `\label{prop_nonan}` (`HasParameterSplittingAt`,
      `HasParameterSplittingAtAllTimes`, `hasParameterSplittingAt_eventually_even_of_analyticAt`,
      `hasParameterSplittingAt_deriv_eq_zero_of_analyticAt`,
      `hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo`,
      `not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes`, `constGaussianNN`,
      `rademacherNN`, `rademacherSplitEquiv`, `hasParameterSplittingAtAllTimes_rademacherNN`).
    - Line 695 & Appendix A `\label{app:commutators}` eq. (A.12) (`discreteCommutator`,
      `tendsto_discreteCommutator_zero`, `tendsto_integral_discreteCommutator_zero`).

## Formalization Notes

- `main.tex` (`arXiv:2504.05462v1`), Section 3.2, Proposition at
  lines 659–661: the informal statement omits the hypothesis that
  $\phi_\theta(t)$ is non-constant in $t$, and step (a) at line 678 asserts that parameter
  absorption cannot hold when $\phi_\theta$ is independent of $\bar{\theta}$ on both sides of
  $t = a$. In fact, a constant architecture $\phi_\theta(t) \equiv 1$ (e.g. `constGaussianNN`
  with standard Gaussian parameter law) satisfies `IsNNQM`, reflection positivity about every
  time $a \in \mathbb{R}$, time-indexed parameter splitting `HasParameterSplittingAtAllTimes`,
  and analyticity everywhere (`isNNQM_constGaussianNN`,
  `isReflectionPositive_constGaussianNN_shift`, `hasParameterSplittingAtAllTimes_constGaussianNN`,
  `analyticAt_constGaussianNN`). Adding time-dependence (non-constancy in $t$) restores single-point
  non-analyticity on every open neighborhood $(a_0 - R, a_0 + R)$ ($R > 0$), as proved in
  `hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo` and
  `not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes`, with non-constant consistency
  witnessed by `rademacherNN` (`rademacherNN_nonconstant_and_not_analyticOnNhd_Ioo`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### Private measure-theoretic and analytic helpers -/

section Helpers

private lemma lintegral_ofReal_eq_one_of_integral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : ∫ x, f x ∂μ = 1) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = 1 := by
  have hint : Integrable f μ := by
    by_contra hnot
    rw [integral_undef hnot] at hf_int
    exact zero_ne_one hf_int
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nonneg),
    hf_int, ENNReal.ofReal_one]

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_lt : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) : Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hcongr : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
    ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]
  simpa only [HasFiniteIntegral, hcongr] using hf_lt

private lemma measurePreserving_withDensity_of_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) {w : α → ℝ≥0∞}
    (hw_eq : ∀ x, w (e x) = w x) :
    MeasurePreserving e (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  have hind : (fun x ↦ (e ⁻¹' s).indicator w x) = fun x ↦ s.indicator w (e x) := by
    ext x; by_cases hx : e x ∈ s <;> simp [hx, hw_eq x]
  rw [hind]
  exact he.lintegral_comp_emb e.measurableEmbedding (s.indicator w)

private lemma integral_cos_cos_paramMeasure (u v : ℝ) :
    (∫ θ, Real.cos (u + θ) * Real.cos (v + θ) ∂cosNeuralNetwork.paramMeasure) =
      (1 / 2) * Real.cos (u - v) := by
  have h := schwinger_two_cosNeuralNetwork u v
  rw [schwinger_two_eq] at h
  simpa only [NeuralNetwork.process_apply, cosNeuralNetwork_arch] using h

private lemma integral_indicator_Icc_zero_one (g : ℝ → ℝ) :
    (∫ x, (Set.Icc (0 : ℝ) 1).indicator 1 x * g x ∂volume) = ∫ x in (0 : ℝ)..1, g x := by
  have hpt : (fun x ↦ (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x * g x) =
      (Set.Icc (0 : ℝ) 1).indicator g := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hpt, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrable_indicator_Icc_zero_one :
    Integrable ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) volume := by
  refine integrable_of_lintegral_ofReal_lt_top (measurable_const.indicator measurableSet_Icc)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one)) ?_
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hpt, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
  norm_num

private lemma integrable_prod_indicator_cos (h : ℝ → ℝ → ℝ)
    (hh_meas : Measurable (fun uv : ℝ × ℝ ↦ h uv.1 uv.2))
    (hh_bdd : ∀ u v, |h u v| ≤ 1 / 2) :
    Integrable (fun uv : ℝ × ℝ ↦
      (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) uv.1 *
        ((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (-uv.2) * h uv.1 uv.2))
      (volume.prod volume) := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hf_neg_int : Integrable (fun y : ℝ ↦ f (-y)) volume :=
    ((Measure.measurePreserving_neg volume).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr integrable_indicator_Icc_zero_one
  refine Integrable.mono' (integrable_indicator_Icc_zero_one.mul_prod hf_neg_int)
    (((hf_meas.comp measurable_fst).mul ((hf_meas.comp measurable_snd.neg).mul
      hh_meas))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  dsimp only
  have hf1 : 0 ≤ f u := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u
  have hf2 : 0 ≤ f (-v) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (-v)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hf1, abs_of_nonneg hf2]
  have hb := hh_bdd u v
  have h1 : f u * (f (-v) * |h u v|) ≤ f u * (f (-v) * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hf2) hf1
  have h2 : 0 ≤ f u * f (-v) := mul_nonneg hf1 hf2
  linarith

end Helpers

/-! ### 1. Parameter Splitting Architecture and Factorized Density (eqs. 3.5–3.9) -/

section ParameterSplit

/-- A parameter-splitting neural network architecture on $\Theta_0 \times \Theta_1 \times \Theta_1$
(Section 3.2, eqs. 3.6–3.8):
- $\phi_{(\theta_0, \theta_+, \theta_-)}(t)$ is independent of $\theta_-$ for $t > 0$, independent
  of $\theta_+$ for $t < 0$, and determined by $\theta_0$ at $t = 0$ (`\label{decouple}`, line 572);
- time-reversal $t \mapsto -t$ ($t > 0$) is absorbed by a measure-preserving involution $\tau$ on
  $\Theta_1$ via $\phi_{(\theta_0, \theta_+, \theta_-)}(-t) = \phi_{(\theta_0, \tau \theta_-,
  \theta_+)}(t)$ (eq. 3.7 `\label{param_absorb_one}`);
- the joint parameter density factorizes as $P(\theta_0, \theta_+, \theta_-) = p_0(\theta_0)
  p_+(\theta_0, \theta_+) p_-(\theta_0, \theta_-)$ with $p_-(\theta_0, \theta_1) =
  p_+(\theta_0, \tau \theta_1)$ (eqs. 3.6, 3.8 `\label{factorized_density}`). -/
@[ext]
structure ParameterSplitNN (Θ₀ Θ₁ : Type*) [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] where
  /-- Base measure on shared parameters $\Theta_0$. -/
  μ₀ : Measure Θ₀
  /-- Base measure on split parameters $\Theta_1$. -/
  μ₁ : Measure Θ₁
  /-- $\sigma$-finiteness of `μ₀`. -/
  sigmaFinite₀ : SigmaFinite μ₀
  /-- $\sigma$-finiteness of `μ₁`. -/
  sigmaFinite₁ : SigmaFinite μ₁
  /-- Density factor $p_0(\theta_0)$ on $\Theta_0$. -/
  p₀ : Θ₀ → ℝ
  /-- Density factor $p_+(\theta_0, \theta_+)$ for positive-time parameters. -/
  pPos : Θ₀ → Θ₁ → ℝ
  /-- Density factor $p_-(\theta_0, \theta_-)$ for negative-time parameters. -/
  pNeg : Θ₀ → Θ₁ → ℝ
  /-- Measurability of $p_0$. -/
  measurable_p₀ : Measurable p₀
  /-- Joint measurability of $p_+$. -/
  measurable_pPos : Measurable (fun p : Θ₀ × Θ₁ ↦ pPos p.1 p.2)
  /-- Joint measurability of $p_-$. -/
  measurable_pNeg : Measurable (fun p : Θ₀ × Θ₁ ↦ pNeg p.1 p.2)
  /-- Nonnegativity of $p_0$. -/
  nonneg_p₀ : ∀ θ₀, 0 ≤ p₀ θ₀
  /-- Nonnegativity of $p_+$. -/
  nonneg_pPos : ∀ θ₀ θ₁, 0 ≤ pPos θ₀ θ₁
  /-- Nonnegativity of $p_-$. -/
  nonneg_pNeg : ∀ θ₀ θ₁, 0 ≤ pNeg θ₀ θ₁
  /-- $\mathbb{Z}_2$ parameter-absorption involution $\tau : \Theta_1 \to \Theta_1$. -/
  τ : Θ₁ → Θ₁
  /-- Measure preservation of $\tau$ with respect to `μ₁`. -/
  measurePreserving_τ : MeasurePreserving τ μ₁ μ₁
  /-- Involution property $\tau(\tau(\theta_1)) = \theta_1$. -/
  involution_τ : ∀ θ₁, τ (τ θ₁) = θ₁
  /-- Neural network architecture $\phi_{(\theta_0, \theta_+, \theta_-)}(t)$. -/
  arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ
  /-- Measurability of each time-slice $\theta \mapsto \phi_\theta(t)$. -/
  measurable_arch : ∀ t : ℝ, Measurable (fun θ ↦ arch θ t)
  /-- Positive-time decoupling: independence of $\theta_-$ for $t > 0$. -/
  decouple_pos : ∀ t > 0, ∀ θ₀ θPos θNeg θNeg', arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t
  /-- Negative-time decoupling: independence of $\theta_+$ for $t < 0$. -/
  decouple_neg : ∀ t < 0, ∀ θ₀ θPos θPos' θNeg, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg) t
  /-- Zero-time decoupling (line 572): $\phi_\theta(0)$ depends only on $\theta_0$. -/
  decouple_zero : ∀ θ₀ θPos θNeg θPos' θNeg', arch (θ₀, θPos, θNeg) 0 = arch (θ₀, θPos', θNeg') 0
  /-- Architecture parameter absorption under $t \mapsto -t$ for $t > 0$ (eq. 3.7). -/
  param_absorb_arch :
    ∀ t > 0, ∀ θ₀ θPos θNeg, arch (θ₀, θPos, θNeg) (-t) = arch (θ₀, τ θNeg, θPos) t
  /-- Density parameter absorption $p_-(\theta_0, \theta_1) = p_+(\theta_0, \tau \theta_1)$
  (eq. 3.8). -/
  param_absorb_density : ∀ θ₀ θ₁, pNeg θ₀ θ₁ = pPos θ₀ (τ θ₁)
  /-- Probability normalization of the factorized density with respect to
  $\mu_0 \otimes (\mu_1 \otimes \mu_1)$. -/
  integral_density_eq_one :
    (∫⁻ θ : Θ₀ × Θ₁ × Θ₁, ENNReal.ofReal (p₀ θ.1 * pPos θ.1 θ.2.1 * pNeg θ.1 θ.2.2)
      ∂(μ₀.prod (μ₁.prod μ₁))) = 1

namespace ParameterSplitNN

variable {Θ₀ Θ₁ : Type*} [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]

instance (ps : ParameterSplitNN Θ₀ Θ₁) : SigmaFinite ps.μ₀ := ps.sigmaFinite₀
instance (ps : ParameterSplitNN Θ₀ Θ₁) : SigmaFinite ps.μ₁ := ps.sigmaFinite₁

/-- Product base measure $\mu_0 \otimes (\mu_1 \otimes \mu_1)$ on
$\Theta_0 \times \Theta_1 \times \Theta_1$. -/
noncomputable def baseMeasure (ps : ParameterSplitNN Θ₀ Θ₁) : Measure (Θ₀ × Θ₁ × Θ₁) :=
  ps.μ₀.prod (ps.μ₁.prod ps.μ₁)

/-- Definitional unfolding of `ParameterSplitNN.baseMeasure`. -/
theorem baseMeasure_def (ps : ParameterSplitNN Θ₀ Θ₁) :
    ps.baseMeasure = ps.μ₀.prod (ps.μ₁.prod ps.μ₁) := rfl

instance (ps : ParameterSplitNN Θ₀ Θ₁) : SigmaFinite ps.baseMeasure := by
  rw [baseMeasure_def]; infer_instance

/-- Factorized parameter density $P(\theta_0, \theta_+, \theta_-) =
p_0(\theta_0) p_+(\theta_0, \theta_+) p_-(\theta_0, \theta_-)$ (eq. 3.6). -/
def density (ps : ParameterSplitNN Θ₀ Θ₁) (θ : Θ₀ × Θ₁ × Θ₁) : ℝ :=
  ps.p₀ θ.1 * ps.pPos θ.1 θ.2.1 * ps.pNeg θ.1 θ.2.2

/-- Definitional unfolding of `ParameterSplitNN.density`. -/
theorem density_def (ps : ParameterSplitNN Θ₀ Θ₁) (θ : Θ₀ × Θ₁ × Θ₁) :
    ps.density θ = ps.p₀ θ.1 * ps.pPos θ.1 θ.2.1 * ps.pNeg θ.1 θ.2.2 := rfl

/-- Pointwise evaluation of `ParameterSplitNN.density`. -/
@[simp, grind =] theorem density_apply (ps : ParameterSplitNN Θ₀ Θ₁) (θ₀ : Θ₀)
    (θPos θNeg : Θ₁) :
    ps.density (θ₀, θPos, θNeg) = ps.p₀ θ₀ * ps.pPos θ₀ θPos * ps.pNeg θ₀ θNeg := rfl

/-- Measurability of `ParameterSplitNN.density`. -/
theorem measurable_density (ps : ParameterSplitNN Θ₀ Θ₁) : Measurable ps.density :=
  ((ps.measurable_p₀.comp measurable_fst).mul
    (ps.measurable_pPos.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
    (ps.measurable_pNeg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Nonnegativity of `ParameterSplitNN.density`. -/
theorem nonneg_density (ps : ParameterSplitNN Θ₀ Θ₁) (θ : Θ₀ × Θ₁ × Θ₁) :
    0 ≤ ps.density θ :=
  mul_nonneg (mul_nonneg (ps.nonneg_p₀ θ.1) (ps.nonneg_pPos θ.1 θ.2.1))
    (ps.nonneg_pNeg θ.1 θ.2.2)

/-- Bochner integrability of `ParameterSplitNN.density` with respect to `ps.baseMeasure`. -/
theorem integrable_density (ps : ParameterSplitNN Θ₀ Θ₁) :
    Integrable ps.density ps.baseMeasure := by
  refine integrable_of_lintegral_ofReal_lt_top ps.measurable_density ps.nonneg_density ?_
  have h1 : (∫⁻ θ, ENNReal.ofReal (ps.density θ) ∂ps.baseMeasure) = 1 :=
    ps.integral_density_eq_one
  rw [h1]
  exact ENNReal.one_lt_top

/-- The `NeuralNetwork` induced by a `ParameterSplitNN` via `Measure.withDensity`. -/
noncomputable def toNeuralNetwork (ps : ParameterSplitNN Θ₀ Θ₁) :
    NeuralNetwork (Θ₀ × Θ₁ × Θ₁) where
  paramMeasure := ps.baseMeasure.withDensity (fun θ ↦ ENNReal.ofReal (ps.density θ))
  isProbabilityMeasure := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact ps.integral_density_eq_one
  arch := ps.arch
  measurable_arch := ps.measurable_arch

/-- Architecture unfolding for `ParameterSplitNN.toNeuralNetwork`. -/
@[simp, grind =] theorem toNeuralNetwork_arch (ps : ParameterSplitNN Θ₀ Θ₁)
    (θ : Θ₀ × Θ₁ × Θ₁) (t : ℝ) : ps.toNeuralNetwork.arch θ t = ps.arch θ t := rfl

/-- Parameter measure unfolding for `ParameterSplitNN.toNeuralNetwork`. -/
theorem toNeuralNetwork_paramMeasure (ps : ParameterSplitNN Θ₀ Θ₁) :
    ps.toNeuralNetwork.paramMeasure =
      ps.baseMeasure.withDensity (fun θ ↦ ENNReal.ofReal (ps.density θ)) := rfl

omit [MeasurableSpace Θ₀] [MeasurableSpace Θ₁] in
/-- Zero-time decoupling follows automatically from positive/negative decoupling whenever the
architecture is continuous at $t = 0$. -/
theorem decouple_zero_of_continuousAt {arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ}
    (hpos : ∀ t > 0, ∀ θ₀ θPos θNeg θNeg', arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t)
    (hneg : ∀ t < 0, ∀ θ₀ θPos θPos' θNeg, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg) t)
    (hcont : ∀ θ, ContinuousAt (arch θ) 0) (θ₀ : Θ₀) (θPos θNeg θPos' θNeg' : Θ₁) :
    arch (θ₀, θPos, θNeg) 0 = arch (θ₀, θPos', θNeg') 0 := by
  have h1 : arch (θ₀, θPos, θNeg) 0 = arch (θ₀, θPos, θNeg') 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hcont (θ₀, θPos, θNeg)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      ((hcont (θ₀, θPos, θNeg')).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun t ht ↦ hpos t ht θ₀ θPos θNeg θNeg')
  have h2 : arch (θ₀, θPos, θNeg') 0 = arch (θ₀, θPos', θNeg') 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hcont (θ₀, θPos, θNeg')).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      ((hcont (θ₀, θPos', θNeg')).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (eventually_nhdsWithin_of_forall fun t ht ↦ hneg t ht θ₀ θPos θPos' θNeg')
  exact h1.trans h2

/-- Time-reflection symmetry of a parameter-splitting neural network (eq. 3.5
`\label{rp_joint_pdf_one}`): $X_t = \phi_\theta(t)$ and $X_{-t} = \phi_\theta(-t)$ have
identical finite-dimensional distributions. -/
theorem isTimeSymmetric (ps : ParameterSplitNN Θ₀ Θ₁) :
    IsTimeSymmetric ps.toNeuralNetwork.process ps.toNeuralNetwork.paramMeasure := by
  let swapτ : Θ₁ × Θ₁ → Θ₁ × Θ₁ := fun p ↦ (ps.τ p.2, ps.τ p.1)
  have hswapτ_mp : MeasurePreserving swapτ (ps.μ₁.prod ps.μ₁) (ps.μ₁.prod ps.μ₁) := by
    have hcomp : swapτ = Prod.map ps.τ ps.τ ∘ Prod.swap := rfl
    rw [hcomp]
    exact (ps.measurePreserving_τ.prod ps.measurePreserving_τ).comp Measure.measurePreserving_swap
  let Φ : Θ₀ × Θ₁ × Θ₁ → Θ₀ × Θ₁ × Θ₁ := fun θ ↦ (θ.1, ps.τ θ.2.2, ps.τ θ.2.1)
  have hΦ_eq : Φ = Prod.map id swapτ := rfl
  have hΦ_mp_base : MeasurePreserving Φ ps.baseMeasure ps.baseMeasure := by
    rw [hΦ_eq, ps.baseMeasure_def]
    exact (MeasurePreserving.id ps.μ₀).prod hswapτ_mp
  have hΦ_inv : ∀ θ, Φ (Φ θ) = θ := fun θ ↦
    Prod.ext rfl (Prod.ext (ps.involution_τ θ.2.1) (ps.involution_τ θ.2.2))
  let ΦEquiv : (Θ₀ × Θ₁ × Θ₁) ≃ᵐ (Θ₀ × Θ₁ × Θ₁) :=
    { toFun := Φ, invFun := Φ, left_inv := hΦ_inv, right_inv := hΦ_inv,
      measurable_toFun := hΦ_mp_base.measurable, measurable_invFun := hΦ_mp_base.measurable }
  have hw_eq : ∀ θ, ENNReal.ofReal (ps.density (ΦEquiv θ)) = ENNReal.ofReal (ps.density θ) := by
    intro ⟨θ₀, θPos, θNeg⟩
    congr 1
    change ps.density (θ₀, ps.τ θNeg, ps.τ θPos) = ps.density (θ₀, θPos, θNeg)
    simp only [density_apply, ps.param_absorb_density, ps.involution_τ]
    ring
  have hΦ_mp : MeasurePreserving Φ ps.toNeuralNetwork.paramMeasure
      ps.toNeuralNetwork.paramMeasure := by
    rw [ps.toNeuralNetwork_paramMeasure]
    exact measurePreserving_withDensity_of_eq ΦEquiv hΦ_mp_base hw_eq
  have harch_flip : ∀ θ t, ps.arch (Φ θ) t = ps.arch θ (-t) := by
    intro ⟨θ₀, θPos, θNeg⟩ t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hs : 0 < -t := neg_pos.mpr ht
      have h1 := ps.param_absorb_arch (-t) hs θ₀ (ps.τ θNeg) (ps.τ θPos)
      rw [neg_neg, ps.involution_τ] at h1
      exact h1.trans (ps.decouple_pos (-t) hs θ₀ θPos (ps.τ θNeg) θNeg)
    · simp only [neg_zero]
      exact ps.decouple_zero θ₀ (ps.τ θNeg) (ps.τ θPos) θPos θNeg
    · exact (ps.decouple_pos t ht θ₀ (ps.τ θNeg) (ps.τ θPos) θPos).trans
        (ps.param_absorb_arch t ht θ₀ θPos θNeg).symm
  rw [isTimeSymmetric_iff, hasSameFiniteDimLaws_iff]
  intro n t
  simp only [NeuralNetwork.process_apply, toNeuralNetwork_arch]
  have hfun : (fun θ (i : Fin n) ↦ ps.arch θ (-t i)) =
      (fun θ (i : Fin n) ↦ ps.arch θ (t i)) ∘ Φ := by
    ext θ i; exact (harch_flip θ (t i)).symm
  rw [hfun, ← Measure.map_map (Measurable.of_eval fun i ↦ ps.measurable_arch (t i))
    hΦ_mp.measurable, hΦ_mp.map_eq]

/-- Reflection positivity of a parameter-splitting neural network (eq. 3.9
`\label{param_splitting_final}`): for all $t_1, \ldots, t_n > 0$ and bounded measurable
$F : \mathbb{R}^n \to \mathbb{C}$,
$\langle F(\phi_\theta(t)) F(\phi_\theta(-t))^* \rangle =
\int d\theta_0\, p_0(\theta_0) \left| \int d\theta_+\, p_+(\theta_0, \theta_+)
F(\phi_{(\theta_0, \theta_+, \theta_+)}(t)) \right|^2 \ge 0$. -/
theorem isReflectionPositive (ps : ParameterSplitNN Θ₀ Θ₁) :
    IsReflectionPositive ps.toNeuralNetwork.process ps.toNeuralNetwork.paramMeasure := by
  rw [ps.toNeuralNetwork.isReflectionPositive_iff]
  intro n t ht F hF ⟨C, hFb⟩
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hFb₀ : ∀ x, ‖F x‖ ≤ C₀ := fun x ↦ (hFb x).trans (le_max_left C 0)
  let fPos : Θ₀ → Θ₁ → ℂ := fun θ₀ u ↦ F (fun i ↦ ps.arch (θ₀, u, u) (t i))
  have hfPos_meas : Measurable (fun q : Θ₀ × Θ₁ ↦ fPos q.1 q.2) := by
    refine hF.comp (Measurable.of_eval fun i ↦ ?_)
    exact (ps.measurable_arch (t i)).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  let h : Θ₀ → Θ₁ → ℂ := fun θ₀ u ↦ (ps.pPos θ₀ u : ℂ) * fPos θ₀ u
  have hh_meas : Measurable (fun q : Θ₀ × Θ₁ ↦ h q.1 q.2) :=
    (Complex.measurable_ofReal.comp ps.measurable_pPos).mul hfPos_meas
  let τEquiv : Θ₁ ≃ᵐ Θ₁ :=
    { toFun := ps.τ, invFun := ps.τ, left_inv := ps.involution_τ, right_inv := ps.involution_τ,
      measurable_toFun := ps.measurePreserving_τ.measurable,
      measurable_invFun := ps.measurePreserving_τ.measurable }
  let H : Θ₀ × Θ₁ × Θ₁ → ℂ :=
    fun θ ↦ (ps.p₀ θ.1 : ℂ) * (h θ.1 θ.2.1 * starRingEnd ℂ (h θ.1 (ps.τ θ.2.2)))
  have hH_meas : Measurable H := by
    have hm1 : Measurable (fun θ : Θ₀ × Θ₁ × Θ₁ ↦ (ps.p₀ θ.1 : ℂ)) :=
      Complex.measurable_ofReal.comp (ps.measurable_p₀.comp measurable_fst)
    have hm2 : Measurable (fun θ : Θ₀ × Θ₁ × Θ₁ ↦ h θ.1 θ.2.1) :=
      hh_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hm3 : Measurable (fun θ : Θ₀ × Θ₁ × Θ₁ ↦ starRingEnd ℂ (h θ.1 (ps.τ θ.2.2))) :=
      continuous_star.measurable.comp (hh_meas.comp (measurable_fst.prodMk
        (ps.measurePreserving_τ.measurable.comp (measurable_snd.comp measurable_snd))))
    exact hm1.mul (hm2.mul hm3)
  have hH_int : Integrable H ps.baseMeasure := by
    refine Integrable.mono' (ps.integrable_density.const_mul (C₀ ^ 2)) hH_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨θ₀, θPos, θNeg⟩ ↦ ?_)
    have h1 : ‖fPos θ₀ θPos‖ ≤ C₀ := hFb₀ _
    have h2 : ‖fPos θ₀ (ps.τ θNeg)‖ ≤ C₀ := hFb₀ _
    have hp₀_abs : |ps.p₀ θ₀| = ps.p₀ θ₀ := abs_of_nonneg (ps.nonneg_p₀ θ₀)
    have hpPos_abs : |ps.pPos θ₀ θPos| = ps.pPos θ₀ θPos := abs_of_nonneg (ps.nonneg_pPos θ₀ θPos)
    have hpτ_abs : |ps.pPos θ₀ (ps.τ θNeg)| = ps.pPos θ₀ (ps.τ θNeg) :=
      abs_of_nonneg (ps.nonneg_pPos θ₀ (ps.τ θNeg))
    simp only [H, h, norm_mul, Complex.norm_real, Real.norm_eq_abs, hp₀_abs, hpPos_abs,
      starRingEnd_apply, norm_star, hpτ_abs, density_apply, ps.param_absorb_density θ₀ θNeg]
    have hmul : ‖fPos θ₀ θPos‖ * ‖fPos θ₀ (ps.τ θNeg)‖ ≤ C₀ ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 (norm_nonneg _) hC₀
    calc ps.p₀ θ₀ *
          (ps.pPos θ₀ θPos * ‖fPos θ₀ θPos‖ * (ps.pPos θ₀ (ps.τ θNeg) * ‖fPos θ₀ (ps.τ θNeg)‖))
        = (ps.p₀ θ₀ * ps.pPos θ₀ θPos * ps.pPos θ₀ (ps.τ θNeg)) *
            (‖fPos θ₀ θPos‖ * ‖fPos θ₀ (ps.τ θNeg)‖) := by ring
      _ ≤ (ps.p₀ θ₀ * ps.pPos θ₀ θPos * ps.pPos θ₀ (ps.τ θNeg)) * C₀ ^ 2 := by
          gcongr
          exact mul_nonneg (mul_nonneg (ps.nonneg_p₀ θ₀) (ps.nonneg_pPos θ₀ θPos))
            (ps.nonneg_pPos θ₀ (ps.τ θNeg))
      _ = C₀ ^ 2 * (ps.p₀ θ₀ * ps.pPos θ₀ θPos * ps.pPos θ₀ (ps.τ θNeg)) := by ring
  have hmeas_dens : Measurable (fun θ : Θ₀ × Θ₁ × Θ₁ ↦ ENNReal.ofReal (ps.density θ)) :=
    ENNReal.measurable_ofReal.comp ps.measurable_density
  have hwd : (∫ θ, F (fun i ↦ ps.toNeuralNetwork.arch θ (t i)) *
      starRingEnd ℂ (F (fun i ↦ ps.toNeuralNetwork.arch θ (-t i)))
      ∂ps.toNeuralNetwork.paramMeasure) = ∫ θ, H θ ∂ps.baseMeasure := by
    rw [ps.toNeuralNetwork_paramMeasure, integral_withDensity_eq_integral_toReal_smul
      hmeas_dens (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with ⟨θ₀, θPos, θNeg⟩
    have hpos_eq : (fun i ↦ ps.arch (θ₀, θPos, θNeg) (t i)) =
        fun i ↦ ps.arch (θ₀, θPos, θPos) (t i) :=
      funext fun i ↦ ps.decouple_pos (t i) (ht i) θ₀ θPos θNeg θPos
    have hneg_eq : (fun i ↦ ps.arch (θ₀, θPos, θNeg) (-t i)) =
        fun i ↦ ps.arch (θ₀, ps.τ θNeg, ps.τ θNeg) (t i) := by
      ext i
      exact (ps.param_absorb_arch (t i) (ht i) θ₀ θPos θNeg).trans
        (ps.decouple_pos (t i) (ht i) θ₀ (ps.τ θNeg) θPos (ps.τ θNeg))
    rw [ENNReal.toReal_ofReal (ps.nonneg_density (θ₀, θPos, θNeg)), Complex.real_smul]
    simp only [toNeuralNetwork_arch, hpos_eq, hneg_eq, H, h, fPos, density_apply,
      ps.param_absorb_density θ₀ θNeg, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hinner (θ₀ : Θ₀) :
      (∫ p : Θ₁ × Θ₁, H (θ₀, p) ∂(ps.μ₁.prod ps.μ₁)) =
        ((ps.p₀ θ₀ * ‖∫ u, h θ₀ u ∂ps.μ₁‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (fun p : Θ₁ × Θ₁ ↦ H (θ₀, p)) =
        fun p : Θ₁ × Θ₁ ↦ (ps.p₀ θ₀ : ℂ) * (h θ₀ p.1 * starRingEnd ℂ (h θ₀ (ps.τ p.2))) := rfl
    rw [h1, integral_const_mul,
      integral_prod_mul (f := h θ₀) (g := fun v ↦ starRingEnd ℂ (h θ₀ (ps.τ v)))]
    have hτ : (∫ v, starRingEnd ℂ (h θ₀ (ps.τ v)) ∂ps.μ₁) =
        starRingEnd ℂ (∫ u, h θ₀ u ∂ps.μ₁) := by
      have hc := ps.measurePreserving_τ.integral_comp' (f := τEquiv)
        (fun u ↦ starRingEnd ℂ (h θ₀ u))
      simpa only [τEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, integral_conj] using hc
    rw [hτ, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  let φ : Θ₀ → ℝ := fun θ₀ ↦ ps.p₀ θ₀ * ‖∫ u, h θ₀ u ∂ps.μ₁‖ ^ 2
  have hφ_int : Integrable φ ps.μ₀ := by
    have hint_c : Integrable (fun θ₀ ↦ (φ θ₀ : ℂ)) ps.μ₀ := by
      have hprod := hH_int.integral_prod_left
      simpa only [hinner] using hprod
    exact hint_c.re.congr (Filter.Eventually.of_forall fun θ₀ ↦ by simp)
  refine ⟨∫ θ₀, φ θ₀ ∂ps.μ₀, integral_nonneg fun θ₀ ↦ mul_nonneg (ps.nonneg_p₀ θ₀) (sq_nonneg _),
    ?_⟩
  rw [hwd, ps.baseMeasure_def, integral_prod H hH_int]
  simp_rw [hinner]
  exact integral_complex_ofReal

end ParameterSplitNN

end ParameterSplit

/-! ### 2. Engineered Parameter Splitting about $t = 0$ (eqs. 3.11–3.17) -/

section EngineeredSplitting

/-- Engineered parameter-splitting architecture about $t = 0$ (eq. 3.11 `\label{promote_phis}`):
given a seed architecture $\phi_\theta(t)$, define
$\widetilde{\phi}_{(\theta, \theta_+, \theta_-)}(t) = \phi_\theta(\theta_+ t)$ for $t \ge 0$ and
$\phi_\theta(\theta_- t)$ for $t < 0$. -/
noncomputable def promotedArch {Θ : Type*} (arch : Θ → ℝ → ℝ) (θ : Θ × ℝ × ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then arch θ.1 (θ.2.1 * t) else arch θ.1 (θ.2.2 * t)

/-- Definitional unfolding of `promotedArch`. -/
theorem promotedArch_def {Θ : Type*} (arch : Θ → ℝ → ℝ) (θ : Θ × ℝ × ℝ) (t : ℝ) :
    promotedArch arch θ t = if 0 ≤ t then arch θ.1 (θ.2.1 * t) else arch θ.1 (θ.2.2 * t) := rfl

/-- Evaluation of `promotedArch` for $t \ge 0$. -/
@[simp, grind =] theorem promotedArch_of_nonneg {Θ : Type*} (arch : Θ → ℝ → ℝ)
    (θ₀ : Θ) (θPos θNeg t : ℝ) (ht : 0 ≤ t) :
    promotedArch arch (θ₀, θPos, θNeg) t = arch θ₀ (θPos * t) := by
  dsimp [promotedArch]; split_ifs; rfl

/-- Evaluation of `promotedArch` for $t < 0$. -/
@[simp, grind =] theorem promotedArch_of_neg {Θ : Type*} (arch : Θ → ℝ → ℝ)
    (θ₀ : Θ) (θPos θNeg t : ℝ) (ht : t < 0) :
    promotedArch arch (θ₀, θPos, θNeg) t = arch θ₀ (θNeg * t) := by
  dsimp [promotedArch]
  split_ifs with h
  · exact absurd ht (not_lt.mpr h)
  · rfl

/-- Evaluation of `promotedArch` at $t = 0$. -/
@[grind =] theorem promotedArch_zero {Θ : Type*} (arch : Θ → ℝ → ℝ)
    (θ₀ : Θ) (θPos θNeg : ℝ) :
    promotedArch arch (θ₀, θPos, θNeg) 0 = arch θ₀ 0 := by
  simp [promotedArch]

/-- Any neural network with continuous sample paths has a jointly measurable architecture
`(θ, t) ↦ nn.arch θ t`. -/
theorem measurable_uncurry_arch_of_continuous {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (hcont : ∀ θ, Continuous (nn.arch θ)) :
    Measurable (Function.uncurry nn.arch) := by
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun t θ ↦ nn.arch θ t) hcont nn.measurable_arch
  exact hm.comp measurable_swap

/-- Promotion of any seed neural network `nn` (with jointly measurable architecture) and any
conditional density $p(\theta, u)$ ($\int p(\theta, u)\,du = 1$) to a `ParameterSplitNN Θ ℝ`
(eqs. 3.11–3.16). -/
noncomputable def promotedParameterSplitNN {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    ParameterSplitNN Θ ℝ where
  μ₀ := nn.paramMeasure
  μ₁ := volume
  sigmaFinite₀ := inferInstance
  sigmaFinite₁ := inferInstance
  p₀ := fun _ ↦ 1
  pPos := p
  pNeg := fun θ u ↦ p θ (-u)
  measurable_p₀ := measurable_const
  measurable_pPos := hp_meas
  measurable_pNeg := hp_meas.comp (measurable_fst.prodMk measurable_snd.neg)
  nonneg_p₀ := fun _ ↦ zero_le_one
  nonneg_pPos := hp_nonneg
  nonneg_pNeg := fun θ u ↦ hp_nonneg θ (-u)
  τ := Neg.neg
  measurePreserving_τ := Measure.measurePreserving_neg volume
  involution_τ := neg_neg
  arch := promotedArch nn.arch
  measurable_arch := fun t ↦ by
    dsimp only [promotedArch]
    split_ifs
    · exact harch.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).mul_const t))
    · exact harch.comp (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).mul_const t))
  decouple_pos := fun t ht θ₀ θPos θNeg θNeg' ↦ by simp [promotedArch, ht.le]
  decouple_neg := fun t ht θ₀ θPos θPos' θNeg ↦ by simp [promotedArch, not_le.mpr ht]
  decouple_zero := fun θ₀ θPos θNeg θPos' θNeg' ↦ by simp [promotedArch]
  param_absorb_arch := fun t ht θ₀ θPos θNeg ↦ by
    rw [promotedArch_of_neg _ _ _ _ _ (neg_lt_zero.mpr ht),
      promotedArch_of_nonneg _ _ _ _ _ ht.le]
    congr 1; ring
  param_absorb_density := fun _ _ ↦ rfl
  integral_density_eq_one := by
    have hp_lint (θ : Θ) : (∫⁻ u, ENNReal.ofReal (p θ u) ∂volume) = 1 :=
      lintegral_ofReal_eq_one_of_integral_eq_one (hp_nonneg θ) (hp_int θ)
    have hp_neg_lint (θ : Θ) : (∫⁻ v, ENNReal.ofReal (p θ (-v)) ∂volume) = 1 := by
      have hc := (Measure.measurePreserving_neg volume).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u ↦ ENNReal.ofReal (p θ u))
      simpa only [MeasurableEquiv.neg_apply, hp_lint θ] using hc
    have hmeas_w : Measurable (fun q : Θ × ℝ × ℝ ↦
        ENNReal.ofReal (1 * p q.1 q.2.1 * p q.1 (-q.2.2))) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.mul
        (hp_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
        (hp_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd).neg)))
    rw [lintegral_prod _ hmeas_w.aemeasurable]
    have hinner (θ : Θ) : (∫⁻ uv : ℝ × ℝ,
        ENNReal.ofReal (1 * p θ uv.1 * p θ (-uv.2)) ∂(volume.prod volume)) = 1 := by
      have hm_uv : Measurable (fun uv : ℝ × ℝ ↦ ENNReal.ofReal (p θ uv.1) *
          ENNReal.ofReal (p θ (-uv.2))) :=
        (ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_const.prodMk measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp (hp_meas.comp
            (measurable_const.prodMk measurable_snd.neg)))
      have hpt : (fun uv : ℝ × ℝ ↦ ENNReal.ofReal (1 * p θ uv.1 * p θ (-uv.2))) =
          fun uv : ℝ × ℝ ↦ ENNReal.ofReal (p θ uv.1) * ENNReal.ofReal (p θ (-uv.2)) := by
        ext ⟨u, v⟩
        rw [one_mul, ENNReal.ofReal_mul (hp_nonneg θ u)]
      have hm_neg : Measurable (fun v : ℝ ↦ ENNReal.ofReal (p θ (-v))) :=
        ENNReal.measurable_ofReal.comp (hp_meas.comp (measurable_const.prodMk measurable_neg))
      rw [hpt, lintegral_prod _ hm_uv.aemeasurable]
      simp_rw [lintegral_const_mul _ hm_neg, hp_neg_lint θ, mul_one, hp_lint θ]
    simp_rw [hinner]
    simp only [lintegral_const, measure_univ, one_mul]

/-- Convenience specialization of `promotedParameterSplitNN` for any seed neural network with
continuous sample paths. -/
noncomputable def promotedParameterSplitNN_of_continuous {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (hcont : ∀ θ, Continuous (nn.arch θ))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    ParameterSplitNN Θ ℝ :=
  promotedParameterSplitNN nn (measurable_uncurry_arch_of_continuous nn hcont)
    p hp_meas hp_nonneg hp_int

/-- The promoted `NeuralNetwork` associated with `promotedParameterSplitNN`. -/
noncomputable def promotedNN {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    NeuralNetwork (Θ × ℝ × ℝ) :=
  (promotedParameterSplitNN nn harch p hp_meas hp_nonneg hp_int).toNeuralNetwork

/-- Definitional unfolding of `promotedNN`. -/
theorem promotedNN_def {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    promotedNN nn harch p hp_meas hp_nonneg hp_int =
      (promotedParameterSplitNN nn harch p hp_meas hp_nonneg hp_int).toNeuralNetwork := rfl

/-- Architecture unfolding for `promotedNN`. -/
@[simp, grind =] theorem promotedNN_arch {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1)
    (θ : Θ × ℝ × ℝ) (t : ℝ) :
    (promotedNN nn harch p hp_meas hp_nonneg hp_int).arch θ t = promotedArch nn.arch θ t := by
  rw [promotedNN_def]; rfl

/-- Any promoted neural network is reflection positive (eq. 3.17). -/
theorem promotedNN_isReflectionPositive {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    IsReflectionPositive (promotedNN nn harch p hp_meas hp_nonneg hp_int).process
      (promotedNN nn harch p hp_meas hp_nonneg hp_int).paramMeasure :=
  (promotedParameterSplitNN nn harch p hp_meas hp_nonneg hp_int).isReflectionPositive

/-- Any promoted neural network is time-reflection symmetric. -/
theorem promotedNN_isTimeSymmetric {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (harch : Measurable (Function.uncurry nn.arch))
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    IsTimeSymmetric (promotedNN nn harch p hp_meas hp_nonneg hp_int).process
      (promotedNN nn harch p hp_meas hp_nonneg hp_int).paramMeasure :=
  (promotedParameterSplitNN nn harch p hp_meas hp_nonneg hp_int).isTimeSymmetric

/-- If the seed neural network `nn` has bounded continuous sample paths, then `promotedNN`
is a minimal quantum mechanical model (`IsNNQM`). -/
theorem promotedNN_isNNQM {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (hcont : ∀ θ, Continuous (nn.arch θ))
    {M : ℝ} (hbdd : ∀ θ t, |nn.arch θ t| ≤ M)
    (p : Θ → ℝ → ℝ) (hp_meas : Measurable (Function.uncurry p))
    (hp_nonneg : ∀ θ u, 0 ≤ p θ u) (hp_int : ∀ θ, ∫ u, p θ u ∂volume = 1) :
    IsNNQM (promotedNN nn (measurable_uncurry_arch_of_continuous nn hcont)
      p hp_meas hp_nonneg hp_int) := by
  let nn' := promotedNN nn (measurable_uncurry_arch_of_continuous nn hcont)
    p hp_meas hp_nonneg hp_int
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hbdd' : ∀ q : Θ × ℝ × ℝ, ∀ t : ℝ, |nn'.arch q t| ≤ M₀ := by
    intro ⟨θ, θPos, θNeg⟩ t
    simp only [nn', promotedNN_arch, promotedArch_def]
    split_ifs
    · exact (hbdd θ (θPos * t)).trans (le_max_left M 0)
    · exact (hbdd θ (θNeg * t)).trans (le_max_left M 0)
  have hcont' : ∀ q : Θ × ℝ × ℝ, Continuous (nn'.arch q) := by
    intro ⟨θ, θPos, θNeg⟩
    have h1 : Continuous (fun t : ℝ ↦ nn.arch θ (θPos * t)) :=
      (hcont θ).comp (continuous_const.mul continuous_id)
    have h2 : Continuous (fun t : ℝ ↦ nn.arch θ (θNeg * t)) :=
      (hcont θ).comp (continuous_const.mul continuous_id)
    exact Continuous.if_le h1 h2 continuous_const continuous_id (fun t ht ↦ by simp [← ht])
  rw [isNNQM_iff, isMQM_iff]
  refine ⟨nn'.isProbabilityMeasure, nn'.measurable_process, fun t ↦ ?_, fun s ↦ ?_⟩
  · exact MemLp.of_bound (nn'.measurable_process t).aestronglyMeasurable M₀
      (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hbdd' q t)
  · have hlim : Tendsto
        (fun t : ℝ ↦ ∫ q, (nn'.process t q - nn'.process s q) ^ 2 ∂nn'.paramMeasure)
        (𝓝 s) (𝓝 (∫ _q, (0 : ℝ) ∂nn'.paramMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 * M₀) ^ 2)
        (Filter.Eventually.of_forall fun t ↦ (((nn'.measurable_process t).sub
          (nn'.measurable_process s)).pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall fun q ↦ ?_)
        (integrable_const ((2 * M₀) ^ 2))
        (Filter.Eventually.of_forall fun q ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [NeuralNetwork.process_apply, NeuralNetwork.process_apply]
        have hsub : |nn'.arch q t - nn'.arch q s| ≤ |nn'.arch q t| + |nn'.arch q s| :=
          abs_sub _ _
        linarith [hbdd' q t, hbdd' q s]
      · have h0 : (nn'.process s q - nn'.process s q) ^ 2 = 0 := by simp
        rw [← h0]
        exact (((hcont' q).sub continuous_const).pow 2).tendsto s
    simpa only [integral_zero] using hlim

/-- Uniform indicator density $f(u) = \mathbf{1}_{[0, 1]}(u)$ on $\mathbb{R}$ for promoting
`cosNeuralNetwork` (eq. 3.14 & line 649). -/
noncomputable def promotedCosDensity (_θ u : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator 1 u

/-- Definitional unfolding of `promotedCosDensity`. -/
theorem promotedCosDensity_def (θ u : ℝ) :
    promotedCosDensity θ u = (Set.Icc (0 : ℝ) 1).indicator 1 u := rfl

/-- Pointwise evaluation of `promotedCosDensity`. -/
@[simp, grind =] theorem promotedCosDensity_apply (θ u : ℝ) :
    promotedCosDensity θ u = (Set.Icc (0 : ℝ) 1).indicator 1 u := rfl

/-- Measurability of `Function.uncurry promotedCosDensity`. -/
theorem measurable_uncurry_promotedCosDensity :
    Measurable (Function.uncurry promotedCosDensity) :=
  ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)

/-- Nonnegativity of `promotedCosDensity`. -/
theorem nonneg_promotedCosDensity (θ u : ℝ) : 0 ≤ promotedCosDensity θ u :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u

/-- Unit normalization of `promotedCosDensity`. -/
theorem integral_promotedCosDensity (θ : ℝ) :
    (∫ u, promotedCosDensity θ u ∂volume) = 1 := by
  simp_rw [promotedCosDensity_apply]
  rw [integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc]
  simp

/-- Sample paths of `cosNeuralNetwork` are continuous. -/
theorem continuous_cosNeuralNetwork_arch (θ : ℝ) : Continuous (cosNeuralNetwork.arch θ) := by
  rw [show cosNeuralNetwork.arch θ = fun t ↦ Real.cos (t + θ) from
    funext fun t ↦ cosNeuralNetwork_arch θ t]; fun_prop

/-- Promoted cosine neural network `promotedCosNN` obtained by applying parameter splitting about
$t = 0$ to `cosNeuralNetwork` with $f = \mathbf{1}_{[0, 1]}$ (line 649). -/
noncomputable def promotedCosNN : NeuralNetwork (ℝ × ℝ × ℝ) :=
  promotedNN cosNeuralNetwork
    (measurable_uncurry_arch_of_continuous cosNeuralNetwork continuous_cosNeuralNetwork_arch)
    promotedCosDensity measurable_uncurry_promotedCosDensity
    nonneg_promotedCosDensity integral_promotedCosDensity

/-- Definitional unfolding of `promotedCosNN`. -/
theorem promotedCosNN_def :
    promotedCosNN = promotedNN cosNeuralNetwork
      (measurable_uncurry_arch_of_continuous cosNeuralNetwork continuous_cosNeuralNetwork_arch)
      promotedCosDensity measurable_uncurry_promotedCosDensity
      nonneg_promotedCosDensity integral_promotedCosDensity := rfl

/-- `promotedCosNN` is an `NN-QM`. -/
theorem isNNQM_promotedCosNN : IsNNQM promotedCosNN :=
  promotedNN_isNNQM cosNeuralNetwork continuous_cosNeuralNetwork_arch
    (fun θ t ↦ by rw [cosNeuralNetwork_arch]; exact Real.abs_cos_le_one _)
    promotedCosDensity measurable_uncurry_promotedCosDensity
    nonneg_promotedCosDensity integral_promotedCosDensity

/-- `promotedCosNN` is reflection positive (`(E4)`), in contrast to `cosNeuralNetwork` itself. -/
theorem isReflectionPositive_promotedCosNN :
    IsReflectionPositive promotedCosNN.process promotedCosNN.paramMeasure :=
  promotedNN_isReflectionPositive _ _ _ _ _ _

/-- `promotedCosNN` is time-reflection symmetric. -/
theorem isTimeSymmetric_promotedCosNN :
    IsTimeSymmetric promotedCosNN.process promotedCosNN.paramMeasure :=
  promotedNN_isTimeSymmetric _ _ _ _ _ _

private lemma schwinger_two_promotedCosNN_eq_integral (t₁ t₂ : ℝ) :
    schwinger promotedCosNN.process promotedCosNN.paramMeasure ![t₁, t₂] =
      ∫ uv : ℝ × ℝ,
        (Set.Icc (0 : ℝ) 1).indicator 1 uv.1 * ((Set.Icc (0 : ℝ) 1).indicator 1 (-uv.2) *
          (∫ θ, cosNeuralNetwork.arch θ ((if 0 ≤ t₁ then uv.1 * t₁ else uv.2 * t₁)) *
            cosNeuralNetwork.arch θ ((if 0 ≤ t₂ then uv.1 * t₂ else uv.2 * t₂))
            ∂cosNeuralNetwork.paramMeasure))
        ∂(volume.prod volume) := by
  let ps := promotedParameterSplitNN cosNeuralNetwork
    (measurable_uncurry_arch_of_continuous cosNeuralNetwork continuous_cosNeuralNetwork_arch)
    promotedCosDensity measurable_uncurry_promotedCosDensity
    nonneg_promotedCosDensity integral_promotedCosDensity
  have hnn : promotedCosNN = ps.toNeuralNetwork := rfl
  let g : ℝ × ℝ × ℝ → ℝ := fun q ↦
    promotedArch cosNeuralNetwork.arch q t₁ * promotedArch cosNeuralNetwork.arch q t₂
  have hg_meas : Measurable g :=
    (ps.measurable_arch t₁).mul (ps.measurable_arch t₂)
  have hg_bdd : ∀ q, |g q| ≤ 1 := by
    intro ⟨θ, θPos, θNeg⟩
    have hb (t : ℝ) : |promotedArch cosNeuralNetwork.arch (θ, θPos, θNeg) t| ≤ 1 := by
      dsimp only [promotedArch]; split_ifs <;>
        exact by rw [cosNeuralNetwork_arch]; exact Real.abs_cos_le_one _
    rw [abs_mul]
    calc |promotedArch cosNeuralNetwork.arch (θ, θPos, θNeg) t₁| *
            |promotedArch cosNeuralNetwork.arch (θ, θPos, θNeg) t₂|
        ≤ 1 * 1 := mul_le_mul (hb t₁) (hb t₂) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hint_prod : Integrable (fun q : ℝ × ℝ × ℝ ↦ ps.density q * g q) ps.baseMeasure := by
    refine Integrable.mono' ps.integrable_density
      (ps.measurable_density.mul hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ps.nonneg_density q)]
    exact mul_le_of_le_one_right (ps.nonneg_density q) (hg_bdd q)
  have hmeas_dens : Measurable (fun θ : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (ps.density θ)) :=
    ENNReal.measurable_ofReal.comp ps.measurable_density
  rw [hnn, NeuralNetwork.schwinger_eq]
  simp_rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ps.toNeuralNetwork_arch]
  change (∫ q, g q ∂ps.toNeuralNetwork.paramMeasure) = _
  rw [ps.toNeuralNetwork_paramMeasure, integral_withDensity_eq_integral_toReal_smul
    hmeas_dens (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun q : ℝ × ℝ × ℝ ↦
      (ENNReal.ofReal (ps.density q)).toReal • g q) = fun q ↦ ps.density q * g q := by
    ext q; rw [ENNReal.toReal_ofReal (ps.nonneg_density q), smul_eq_mul]
  have hint_swap : Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦ ps.density (p.2, p.1) * g (p.2, p.1))
      ((ps.μ₁.prod ps.μ₁).prod ps.μ₀) := by
    have hcomp : (fun p : (ℝ × ℝ) × ℝ ↦ ps.density (p.2, p.1) * g (p.2, p.1)) =
        (fun q : ℝ × ℝ × ℝ ↦ ps.density q * g q) ∘ Prod.swap := rfl
    rw [hcomp]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_prod
  rw [hsmul, ps.baseMeasure_def,
    ← integral_prod_swap (fun q : ℝ × ℝ × ℝ ↦ ps.density q * g q)
      (μ := ps.μ₀) (ν := ps.μ₁.prod ps.μ₁),
    integral_prod (fun z : (ℝ × ℝ) × ℝ ↦ ps.density z.swap * g z.swap) hint_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨θPos, θNeg⟩ ↦ ?_)
  dsimp only [Prod.swap]
  have hinner : (fun θ : ℝ ↦ ps.density (θ, θPos, θNeg) * g (θ, θPos, θNeg)) =
      fun θ : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator 1 θPos *
        ((Set.Icc (0 : ℝ) 1).indicator 1 (-θNeg) *
          (cosNeuralNetwork.arch θ (if 0 ≤ t₁ then θPos * t₁ else θNeg * t₁) *
            cosNeuralNetwork.arch θ (if 0 ≤ t₂ then θPos * t₂ else θNeg * t₂))) := by
    ext θ
    simp only [ps, promotedParameterSplitNN, ParameterSplitNN.density_apply,
      promotedCosDensity_apply, g, promotedArch_def, apply_ite (cosNeuralNetwork.arch θ)]
    ring
  rw [hinner, integral_const_mul, integral_const_mul]
  rfl

/-- Exact two-point Schwinger function of `promotedCosNN` at $(-1, 1)$ (line 649):
$G^{(2)}(-1, 1) = 1 - \cos 1$. -/
theorem schwinger_two_promotedCosNN_neg_one_one :
    schwinger promotedCosNN.process promotedCosNN.paramMeasure ![-1, 1] = 1 - Real.cos 1 := by
  rw [schwinger_two_promotedCosNN_eq_integral]
  have hite1 (u v : ℝ) : (if (0 : ℝ) ≤ -1 then u * (-1) else v * (-1)) = -v := by norm_num
  have hite2 (u v : ℝ) : (if (0 : ℝ) ≤ 1 then u * 1 else v * 1) = u := by norm_num
  simp_rw [hite1, hite2, cosNeuralNetwork_arch, integral_cos_cos_paramMeasure]
  have hcos_eq (u v : ℝ) : Real.cos (-v - u) = Real.cos (u + v) := by
    rw [show -v - u = -(u + v) by ring, Real.cos_neg]
  simp_rw [hcos_eq]
  have hint_prod := integrable_prod_indicator_cos
    (fun u v ↦ (1 / 2) * Real.cos (u + v))
    (measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_fst.add measurable_snd)))
    (fun u v ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith [Real.abs_cos_le_one (u + v)])
  rw [integral_prod _ hint_prod]
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
  have hinner (u : ℝ) : (∫ v : ℝ, f u * (f (-v) * ((1 / 2) * Real.cos (u + v))) ∂volume) =
      f u * ((1 / 2) * (Real.sin u - Real.sin (u - 1))) := by
    rw [integral_const_mul]
    congr 1
    have hneg := (Measure.measurePreserving_neg volume).integral_comp'
      (f := MeasurableEquiv.neg ℝ) (fun w : ℝ ↦ f w * ((1 / 2) * Real.cos (u - w)))
    have hneg' : (∫ v : ℝ, f (-v) * ((1 / 2) * Real.cos (u + v)) ∂volume) =
        ∫ w : ℝ, f w * ((1 / 2) * Real.cos (u - w)) ∂volume := by
      simpa only [MeasurableEquiv.neg_apply, sub_neg_eq_add] using hneg
    rw [hneg', integral_indicator_Icc_zero_one]
    have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -(1 / 2) * Real.sin (u - x)) ((1 / 2) * Real.cos (u - w)) w := by
      intro w _
      have hlin : HasDerivAt (fun x : ℝ ↦ u - x) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub u
      exact (hlin.sin.const_mul (-(1 / 2))).congr_deriv (by ring)
    have hint_iv : IntervalIntegrable (fun w : ℝ ↦ (1 / 2) * Real.cos (u - w)) volume 0 1 :=
      (by fun_prop : Continuous fun w : ℝ ↦ (1 / 2) * Real.cos (u - w)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv, sub_zero]
    ring
  change (∫ u : ℝ, ∫ v : ℝ, f u * (f (-v) * ((1 / 2) * Real.cos (u + v))) ∂volume ∂volume) =
    1 - Real.cos 1
  simp_rw [hinner]
  rw [integral_indicator_Icc_zero_one]
  have hderiv2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 / 2) * (-Real.cos x + Real.cos (x - 1)))
        ((1 / 2) * (Real.sin u - Real.sin (u - 1))) u := by
    intro u _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -Real.cos x) (Real.sin u) u :=
      (Real.hasDerivAt_cos u).neg.congr_deriv (neg_neg _)
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.cos (x - 1)) (-Real.sin (u - 1)) u :=
      hlin.cos.congr_deriv (by ring)
    exact ((hd1.add hd2).const_mul (1 / 2)).congr_deriv (by ring)
  have hint_iv2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 / 2) * (Real.sin u - Real.sin (u - 1))) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (1 / 2) * (Real.sin u - Real.sin (u - 1))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint_iv2, sub_self, zero_sub,
    Real.cos_neg, Real.cos_zero]
  ring

/-- Exact two-point Schwinger function of `promotedCosNN` at $(1, 3)$ (line 649):
$G^{(2)}(1, 3) = \frac{\sin 2}{4}$. -/
theorem schwinger_two_promotedCosNN_one_three :
    schwinger promotedCosNN.process promotedCosNN.paramMeasure ![1, 3] = Real.sin 2 / 4 := by
  rw [schwinger_two_promotedCosNN_eq_integral]
  have hite1 (u v : ℝ) : (if (0 : ℝ) ≤ 1 then u * 1 else v * 1) = u := by norm_num
  have hite2 (u v : ℝ) : (if (0 : ℝ) ≤ 3 then u * 3 else v * 3) = 3 * u := by norm_num; ring
  simp_rw [hite1, hite2, cosNeuralNetwork_arch, integral_cos_cos_paramMeasure]
  have hcos_eq (u : ℝ) : Real.cos (u - 3 * u) = Real.cos (2 * u) := by
    rw [show u - 3 * u = -(2 * u) by ring, Real.cos_neg]
  simp_rw [hcos_eq]
  have hint_prod := integrable_prod_indicator_cos
    (fun u _ ↦ (1 / 2) * Real.cos (2 * u))
    (measurable_const.mul (Real.continuous_cos.measurable.comp
      (measurable_const.mul measurable_fst)))
    (fun u _ ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith [Real.abs_cos_le_one (2 * u)])
  rw [integral_prod _ hint_prod]
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1
  have hint_fneg : (∫ v : ℝ, f (-v) ∂volume) = 1 := by
    have hc := (Measure.measurePreserving_neg volume).integral_comp'
      (f := MeasurableEquiv.neg ℝ) f
    have h1f : (∫ w : ℝ, f w ∂volume) = 1 := by
      simp only [f, integral_indicator_one measurableSet_Icc, Measure.real_def, Real.volume_Icc]
      norm_num
    simpa only [MeasurableEquiv.neg_apply, h1f] using hc
  have hinner (u : ℝ) : (∫ v : ℝ, f u * (f (-v) * ((1 / 2) * Real.cos (2 * u))) ∂volume) =
      f u * ((1 / 2) * Real.cos (2 * u)) := by
    rw [integral_const_mul, integral_mul_const, hint_fneg, one_mul]
  change (∫ u : ℝ, ∫ v : ℝ, f u * (f (-v) * ((1 / 2) * Real.cos (2 * u))) ∂volume ∂volume) =
    Real.sin 2 / 4
  simp_rw [hinner]
  rw [integral_indicator_Icc_zero_one]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) ((1 / 2) * Real.cos (2 * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    exact (hlin.sin.div_const 4).congr_deriv (by ring)
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ (1 / 2) * Real.cos (2 * u)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2) * Real.cos (2 * u)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  simp

/-- Engineered parameter splitting about $t = 0$ breaks time-translation invariance
`IsStationary` in general (line 649): `promotedCosNN` is not stationary because
$G^{(2)}(-1, 1) = 1 - \cos 1 \neq \frac{\sin 2}{4} = G^{(2)}(1, 3)$. -/
theorem not_isStationary_promotedCosNN :
    ¬ IsStationary promotedCosNN.process promotedCosNN.paramMeasure := by
  intro hstat
  have heq := (hstat 2).schwinger_eq promotedCosNN.measurable_process
    (fun t ↦ promotedCosNN.measurable_process (t + 2)) ![-1, 1]
  have hshift : schwinger (fun t θ ↦ promotedCosNN.process (t + 2) θ)
      promotedCosNN.paramMeasure ![-1, 1] =
      schwinger promotedCosNN.process promotedCosNN.paramMeasure ![1, 3] := by
    simp only [schwinger_two_eq]
    norm_num
  rw [hshift, schwinger_two_promotedCosNN_neg_one_one, schwinger_two_promotedCosNN_one_three]
    at heq
  have hcos_lt : Real.cos 1 < 1 / Real.sqrt (1 ^ 2 + 1) :=
    Real.cos_lt_one_div_sqrt_sq_add_one (by linarith [Real.pi_pos])
      (by linarith [Real.two_le_pi]) one_ne_zero
  have hsqrt : (1 : ℝ) / Real.sqrt (1 ^ 2 + 1) < 3 / 4 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num), one_mul]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt (1 ^ 2 + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 ^ 2 + 1)]
  have hsin : Real.sin 2 / 4 ≤ 1 / 4 := by
    linarith [Real.sin_le_one 2]
  linarith

end EngineeredSplitting

/-! ### 3. Analyticity vs. Parameter Splitting at All Times (lines 659–691) -/

section AnalyticityObstruction

universe u

/-- Parameter splitting of an architecture $\phi_{(\theta_0, \theta_+, \theta_-)}(t)$ about an
arbitrary reference time $a \in \mathbb{R}$ (lines 651, 673):
- for $t > a$, $\phi$ is independent of $\theta_-$;
- for $t < a$, $\phi$ is independent of $\theta_+$;
- for $s > 0$, $\phi_{(\theta_0, \theta_+, \theta_-)}(a - s) =
  \phi_{(\theta_0, \tau \theta_-, \theta_+)}(a + s)$. -/
def HasParameterSplittingAt {Θ₀ Θ₁ : Type*} (arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ)
    (τ : Θ₁ → Θ₁) (a : ℝ) : Prop :=
  (∀ t > a, ∀ θ₀ θPos θNeg θNeg', arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t) ∧
  (∀ t < a, ∀ θ₀ θPos θPos' θNeg, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg) t) ∧
  (∀ s > 0, ∀ θ₀ θPos θNeg, arch (θ₀, θPos, θNeg) (a - s) = arch (θ₀, τ θNeg, θPos) (a + s))

/-- Definitional unfolding of `HasParameterSplittingAt`. -/
theorem hasParameterSplittingAt_def {Θ₀ Θ₁ : Type*} (arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ)
    (τ : Θ₁ → Θ₁) (a : ℝ) :
    HasParameterSplittingAt arch τ a =
      ((∀ t > a, ∀ θ₀ θPos θNeg θNeg', arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t) ∧
      (∀ t < a, ∀ θ₀ θPos θPos' θNeg, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg) t) ∧
      (∀ s > 0, ∀ θ₀ θPos θNeg,
        arch (θ₀, θPos, θNeg) (a - s) = arch (θ₀, τ θNeg, θPos) (a + s))) := rfl

/-- Characterization of `HasParameterSplittingAt`. -/
@[simp, grind =] theorem hasParameterSplittingAt_iff {Θ₀ Θ₁ : Type*}
    {arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ} {τ : Θ₁ → Θ₁} {a : ℝ} :
    HasParameterSplittingAt arch τ a ↔
      (∀ t > a, ∀ θ₀ θPos θNeg θNeg', arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t) ∧
      (∀ t < a, ∀ θ₀ θPos θPos' θNeg, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg) t) ∧
      (∀ s > 0, ∀ θ₀ θPos θNeg, arch (θ₀, θPos, θNeg) (a - s) = arch (θ₀, τ θNeg, θPos) (a + s)) :=
  Iff.rfl

/-- Every `ParameterSplitNN` satisfies `HasParameterSplittingAt` at $a = 0$. -/
theorem ParameterSplitNN.hasParameterSplittingAt_zero {Θ₀ Θ₁ : Type*} [MeasurableSpace Θ₀]
    [MeasurableSpace Θ₁] (ps : ParameterSplitNN Θ₀ Θ₁) :
    HasParameterSplittingAt ps.arch ps.τ 0 :=
  ⟨ps.decouple_pos, ps.decouple_neg, fun s hs θ₀ θPos θNeg ↦ by
    simpa only [zero_sub, zero_add] using ps.param_absorb_arch s hs θ₀ θPos θNeg⟩

/-- If an architecture is real-analytic at $a$ and admits parameter splitting about $a$, then in a
neighborhood of $a$ it is independent of $(\theta_+, \theta_-)$. -/
theorem hasParameterSplittingAt_eventuallyEq_of_analyticAt {Θ₀ Θ₁ : Type*}
    {arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ} {τ : Θ₁ → Θ₁} {a : ℝ}
    (hsplit : HasParameterSplittingAt arch τ a)
    (han : ∀ θ, AnalyticAt ℝ (fun t ↦ arch θ t) a)
    (θ₀ : Θ₀) (θPos θNeg θPos' θNeg' : Θ₁) :
    ∀ᶠ t in 𝓝 a, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos', θNeg') t := by
  have h1 : ∀ᶠ t in 𝓝 a, arch (θ₀, θPos, θNeg) t = arch (θ₀, θPos, θNeg') t := by
    rw [← (han (θ₀, θPos, θNeg)).frequently_eq_iff_eventually_eq (han (θ₀, θPos, θNeg'))]
    exact (eventually_nhdsWithin_of_forall fun t ht ↦
      hsplit.1 t ht θ₀ θPos θNeg θNeg').frequently.filter_mono (nhdsGT_le_nhdsNE a)
  have h2 : ∀ᶠ t in 𝓝 a, arch (θ₀, θPos, θNeg') t = arch (θ₀, θPos', θNeg') t := by
    rw [← (han (θ₀, θPos, θNeg')).frequently_eq_iff_eventually_eq (han (θ₀, θPos', θNeg'))]
    exact (eventually_nhdsWithin_of_forall fun t ht ↦
      hsplit.2.1 t ht θ₀ θPos θPos' θNeg').frequently.filter_mono (nhdsLT_le_nhdsNE a)
  filter_upwards [h1, h2] with t ht1 ht2
  exact ht1.trans ht2

/-- Local evenness around an analyticity point $a$ under parameter splitting: for small $s$,
$\phi_\theta(a + s) = \phi_\theta(a - s)$. -/
theorem hasParameterSplittingAt_eventually_even_of_analyticAt {Θ₀ Θ₁ : Type*}
    {arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ} {τ : Θ₁ → Θ₁} {a : ℝ}
    (hsplit : HasParameterSplittingAt arch τ a)
    (han : ∀ θ, AnalyticAt ℝ (fun t ↦ arch θ t) a)
    (θ : Θ₀ × Θ₁ × Θ₁) :
    ∀ᶠ s in 𝓝 (0 : ℝ), arch θ (a + s) = arch θ (a - s) := by
  rcases θ with ⟨θ₀, θPos, θNeg⟩
  have heq := hasParameterSplittingAt_eventuallyEq_of_analyticAt hsplit han
    θ₀ (τ θNeg) θPos θPos θNeg
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp heq
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) fun s hs ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hmem : a + (-s) ∈ Metric.ball a δ := by
      rwa [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_neg]
    have h1 := hsplit.2.2 (-s) (neg_pos.mpr hs_neg) θ₀ θPos θNeg
    rw [show a - (-s) = a + s by ring] at h1
    rw [← show a + (-s) = a - s by ring]
    exact h1.trans (hball hmem)
  · simp
  · have hmem : a + s ∈ Metric.ball a δ := by
      rwa [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs]
    exact ((hsplit.2.2 s hs_pos θ₀ θPos θNeg).trans (hball hmem)).symm

/-- Vanishing of the first time-derivative at any analyticity point $a$ under parameter
splitting: $\frac{d}{dt}\phi_\theta(t)\big|_{t = a} = 0$. -/
theorem hasParameterSplittingAt_deriv_eq_zero_of_analyticAt {Θ₀ Θ₁ : Type*}
    {arch : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ} {τ : Θ₁ → Θ₁} {a : ℝ}
    (hsplit : HasParameterSplittingAt arch τ a)
    (han : ∀ θ, AnalyticAt ℝ (fun t ↦ arch θ t) a) (θ : Θ₀ × Θ₁ × Θ₁) :
    deriv (fun t ↦ arch θ t) a = 0 := by
  have hdiff : HasDerivAt (fun t ↦ arch θ t) (deriv (fun t ↦ arch θ t) a) a :=
    (han θ).differentiableAt.hasDerivAt
  have hd_pos : HasDerivAt (fun s : ℝ ↦ arch θ (a + s)) (deriv (fun t ↦ arch θ t) a) 0 :=
    ((by simpa only [add_zero] using hdiff : HasDerivAt _ _ (a + 0)).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add a)).congr_deriv (by ring)
  have hd_neg : HasDerivAt (fun s : ℝ ↦ arch θ (a - s)) (-deriv (fun t ↦ arch θ t) a) 0 :=
    ((by simpa only [sub_zero] using hdiff : HasDerivAt _ _ (a - 0)).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub a)).congr_deriv (by ring)
  have hderiv_eq := Filter.EventuallyEq.deriv_eq
    (hasParameterSplittingAt_eventually_even_of_analyticAt hsplit han θ)
  rw [hd_pos.deriv, hd_neg.deriv] at hderiv_eq; linarith

/-- Time-indexed parameter splitting of an architecture $\phi_\theta(t)$ about every reference
time $a \in \mathbb{R}$ (lines 654, 673): at each $a \in \mathbb{R}$, $\Theta$ decomposes via a
bijection $e : \Theta \simeq \Theta_0 \times \Theta_1 \times \Theta_1$ and an involution
$\tau : \Theta_1 \to \Theta_1$ with `HasParameterSplittingAt` for $\phi \circ e^{-1}$ about $a$. -/
def HasParameterSplittingAtAllTimes {Θ : Type u} (arch : Θ → ℝ → ℝ) : Prop :=
  ∀ a : ℝ, ∃ (Θ₀ Θ₁ : Type u) (e : Θ ≃ Θ₀ × Θ₁ × Θ₁) (τ : Θ₁ → Θ₁),
    Function.Involutive τ ∧ HasParameterSplittingAt (arch ∘ e.symm) τ a

@[simp, grind =] theorem hasParameterSplittingAtAllTimes_iff {Θ : Type u} {arch : Θ → ℝ → ℝ} :
    HasParameterSplittingAtAllTimes arch ↔
      ∀ a : ℝ, ∃ (Θ₀ Θ₁ : Type u) (e : Θ ≃ Θ₀ × Θ₁ × Θ₁) (τ : Θ₁ → Θ₁),
        Function.Involutive τ ∧ HasParameterSplittingAt (arch ∘ e.symm) τ a := Iff.rfl

private lemma indep_at_of_const_Ioo {Θ₀ Θ₁ : Type u} {φ : (Θ₀ × Θ₁ × Θ₁) → ℝ → ℝ} {τ : Θ₁ → Θ₁}
    {a₀ L b : ℝ} (hb_mem : b ∈ Set.Ioo (a₀ - L) (a₀ + L)) (hb : HasParameterSplittingAt φ τ b)
    (hconst : ∀ q, ∀ t ∈ Set.Ioo (a₀ - L) (a₀ + L), φ q t = φ q a₀)
    (θ₀ : Θ₀) (u₁ v₁ u₂ v₂ : Θ₁) : φ (θ₀, u₁, v₁) a₀ = φ (θ₀, u₂, v₂) a₀ := by
  let tL := (a₀ - L + b) / 2
  let tR := (b + a₀ + L) / 2
  have htL : tL ∈ Set.Ioo (a₀ - L) (a₀ + L) :=
    ⟨by dsimp [tL]; linarith [hb_mem.1, hb_mem.2], by dsimp [tL]; linarith [hb_mem.1, hb_mem.2]⟩
  have htR : tR ∈ Set.Ioo (a₀ - L) (a₀ + L) :=
    ⟨by dsimp [tR]; linarith [hb_mem.1, hb_mem.2], by dsimp [tR]; linarith [hb_mem.1, hb_mem.2]⟩
  calc φ (θ₀, u₁, v₁) a₀ = φ (θ₀, u₁, v₁) tL := (hconst _ tL htL).symm
    _ = φ (θ₀, u₂, v₁) tL := hb.2.1 tL (by dsimp [tL]; linarith [hb_mem.1]) θ₀ u₁ u₂ v₁
    _ = φ (θ₀, u₂, v₁) tR := (hconst _ tL htL).trans (hconst _ tR htR).symm
    _ = φ (θ₀, u₂, v₂) tR := hb.1 tR (by dsimp [tR]; linarith [hb_mem.2]) θ₀ u₂ v₁ v₂
    _ = φ (θ₀, u₂, v₂) a₀ := hconst _ tR htR

private lemma hasParameterSplittingAtAllTimes_const_Ioo_double {Θ : Type u}
    {arch : Θ → ℝ → ℝ} (hall : HasParameterSplittingAtAllTimes arch) {a₀ L : ℝ} (hL : 0 < L)
    (hconst : ∀ θ : Θ, ∀ t ∈ Set.Ioo (a₀ - L) (a₀ + L), arch θ t = arch θ a₀)
    (θ : Θ) {t : ℝ} (ht : t ∈ Set.Ioo (a₀ - 2 * L) (a₀ + 2 * L)) :
    arch θ t = arch θ a₀ := by
  rcases lt_or_ge (a₀ + L / 2) t with hright | hnot_right
  · obtain ⟨Θ₀, Θ₁, e, τ, hτ, hb⟩ := hall (a₀ + L / 2)
    rcases hp : e θ with ⟨θ₀, θPos, θNeg⟩
    have hθ : e.symm (θ₀, θPos, θNeg) = θ := by rw [← hp, e.symm_apply_apply]
    have habs := hb.2.2 (t - (a₀ + L / 2)) (sub_pos.mpr hright) θ₀ θNeg (τ θPos)
    dsimp only [Function.comp_apply] at habs
    rw [hτ θPos, show (a₀ + L / 2) + (t - (a₀ + L / 2)) = t by ring] at habs
    rw [← hθ, ← habs, hconst _ _ ⟨by linarith [ht.2], by linarith⟩]
    exact indep_at_of_const_Ioo (φ := arch ∘ e.symm) ⟨by linarith, by linarith⟩ hb
      (fun q s hs ↦ hconst (e.symm q) s hs) θ₀ θNeg (τ θPos) θPos θNeg
  · rcases lt_or_ge t (a₀ - L / 2) with hleft | hmid
    · obtain ⟨Θ₀, Θ₁, e, τ, _, hb⟩ := hall (a₀ - L / 2)
      rcases hp : e θ with ⟨θ₀, θPos, θNeg⟩
      have hθ : e.symm (θ₀, θPos, θNeg) = θ := by rw [← hp, e.symm_apply_apply]
      have habs := hb.2.2 ((a₀ - L / 2) - t) (sub_pos.mpr hleft) θ₀ θPos θNeg
      dsimp only [Function.comp_apply] at habs
      rw [show (a₀ - L / 2) - ((a₀ - L / 2) - t) = t by ring] at habs
      rw [← hθ, habs, hconst _ _ ⟨by linarith, by linarith [ht.1]⟩]
      exact indep_at_of_const_Ioo (φ := arch ∘ e.symm) ⟨by linarith, by linarith⟩ hb
        (fun q s hs ↦ hconst (e.symm q) s hs) θ₀ (τ θNeg) θPos θPos θNeg
    · exact hconst θ t ⟨by linarith, by linarith⟩

/-- Global constancy from real-analyticity on a single open neighborhood under time-indexed
parameter splitting (Proposition `\label{prop_nonan}`, lines 659–691): if $\phi_\theta$ admits
parameter splitting about every $a \in \mathbb{R}$ and every sample path $t \mapsto \phi_\theta(t)$
is real-analytic on $(a_0 - R, a_0 + R)$ for some $a_0 \in \mathbb{R}$ and $R > 0$, then
$\phi_\theta(t_1) = \phi_\theta(t_2)$ for all $\theta \in \Theta$ and $t_1, t_2 \in \mathbb{R}$. -/
theorem hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo {Θ : Type u}
    {arch : Θ → ℝ → ℝ} (hall : HasParameterSplittingAtAllTimes arch) {a₀ R : ℝ} (hR : 0 < R)
    (han : ∀ θ : Θ, AnalyticOnNhd ℝ (arch θ) (Set.Ioo (a₀ - R) (a₀ + R)))
    (θ : Θ) (t₁ t₂ : ℝ) : arch θ t₁ = arch θ t₂ := by
  have hbase (θ' : Θ) {t : ℝ} (ht : t ∈ Set.Ioo (a₀ - R) (a₀ + R)) : arch θ' t = arch θ' a₀ := by
    have hderiv0 (b : ℝ) (hb_mem : b ∈ Set.Ioo (a₀ - R) (a₀ + R)) : deriv (arch θ') b = 0 := by
      obtain ⟨Θ₀, Θ₁, e, τ, _, hb⟩ := hall b
      have hd := hasParameterSplittingAt_deriv_eq_zero_of_analyticAt hb
        (fun q ↦ han (e.symm q) b hb_mem) (e θ')
      dsimp only [Function.comp_apply] at hd
      rwa [e.symm_apply_apply] at hd
    have hnorm : ‖arch θ' t - arch θ' a₀‖ ≤ 0 * ‖t - a₀‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun b hb ↦ (han θ' b hb).differentiableAt)
        (fun b hb ↦ by rw [hderiv0 b hb, norm_zero])
        (convex_Ioo (a₀ - R) (a₀ + R)) ⟨by linarith, by linarith⟩ ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hind : ∀ n : ℕ, ∀ θ' : Θ,
      ∀ t ∈ Set.Ioo (a₀ - ((n + 1 : ℕ) : ℝ) * R) (a₀ + ((n + 1 : ℕ) : ℝ) * R),
        arch θ' t = arch θ' a₀ := by
    intro n
    induction n with
    | zero =>
      exact fun θ' t ht ↦ hbase θ' (by simpa only [Nat.zero_add, Nat.cast_one, one_mul] using ht)
    | succ n ih =>
      intro θ' t ht
      have hle : ((n + 1 + 1 : ℕ) : ℝ) * R ≤ 2 * (((n + 1 : ℕ) : ℝ) * R) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact hasParameterSplittingAtAllTimes_const_Ioo_double hall (by positivity) ih θ'
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpt (t : ℝ) : arch θ t = arch θ a₀ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t - a₀| / R)
    have habs : |t - a₀| < ((n + 1 : ℕ) : ℝ) * R := by
      have hlt := (div_lt_iff₀ hR).mp hn; push_cast; linarith
    rw [abs_sub_lt_iff] at habs
    exact hind n θ t ⟨by linarith [habs.2], by linarith [habs.1]⟩
  exact (hpt t₁).trans (hpt t₂).symm

/-- Non-analyticity at every point for non-constant architectures with parameter splitting at all
times (Proposition `\label{prop_nonan}`, lines 659–691, eq. 3.18): if $\phi_\theta$ admits
parameter splitting about every time $a \in \mathbb{R}$ and is not constant in $t$, then there is
no $a_0 \in \mathbb{R}$ and $R > 0$ on which all sample paths $t \mapsto \phi_\theta(t)$ are
real-analytic on $(a_0 - R, a_0 + R)$. -/
theorem not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes {Θ : Type u}
    {arch : Θ → ℝ → ℝ} (hall : HasParameterSplittingAtAllTimes arch)
    (hnonconst : ∃ θ t₁ t₂, arch θ t₁ ≠ arch θ t₂) :
    ¬ ∃ (a₀ R : ℝ), 0 < R ∧
      ∀ θ : Θ, AnalyticOnNhd ℝ (arch θ) (Set.Ioo (a₀ - R) (a₀ + R)) := by
  rintro ⟨a₀, R, hR, han⟩
  rcases hnonconst with ⟨θ, t₁, t₂, hne⟩
  exact hne (hasParameterSplittingAtAllTimes_const_of_analyticOnNhd_Ioo hall hR han θ t₁ t₂)

/-- Constant Gaussian neural network $\phi_{(\theta_0, \theta_+, \theta_-)}(t) \equiv 1$ with
i.i.d. standard Gaussian parameter law $\mathcal{N}(0, 1)^{\otimes 3}$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$: counterexample showing that non-constancy in $t$
is required in the unguarded statement of Proposition `\label{prop_nonan}`. -/
noncomputable def constGaussianNN : NeuralNetwork (ℝ × ℝ × ℝ) where
  paramMeasure :=
    (ProbabilityTheory.gaussianReal 0 1).prod
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
  isProbabilityMeasure := inferInstance
  arch := fun _ _ ↦ 1
  measurable_arch := fun _ ↦ measurable_const

/-- Definitional unfolding of `constGaussianNN`. -/
theorem constGaussianNN_def :
    constGaussianNN =
      { paramMeasure := (ProbabilityTheory.gaussianReal 0 1).prod
          ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)),
        isProbabilityMeasure := inferInstance, arch := fun _ _ ↦ 1,
        measurable_arch := fun _ ↦ measurable_const } := rfl

@[simp, grind =] theorem constGaussianNN_arch (θ : ℝ × ℝ × ℝ) (t : ℝ) :
    constGaussianNN.arch θ t = 1 := rfl

/-- `constGaussianNN` is an `NN-QM`. -/
theorem isNNQM_constGaussianNN : IsNNQM constGaussianNN := by
  rw [isNNQM_iff, isMQM_iff]
  refine ⟨constGaussianNN.isProbabilityMeasure, constGaussianNN.measurable_process,
    fun _ ↦ memLp_const 1, fun _ ↦ ?_⟩
  simp

/-- `constGaussianNN` is reflection positive at $t = 0$. -/
theorem isReflectionPositive_constGaussianNN :
    IsReflectionPositive constGaussianNN.process constGaussianNN.paramMeasure := by
  rw [constGaussianNN.isReflectionPositive_iff]
  intro n t _ F _ _
  refine ⟨‖F (fun _ ↦ 1)‖ ^ 2, sq_nonneg _, ?_⟩
  simp only [constGaussianNN_arch, integral_const, probReal_univ, one_smul]
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- `constGaussianNN` is reflection positive about every reference time $a \in \mathbb{R}$. -/
theorem isReflectionPositive_constGaussianNN_shift (a : ℝ) :
    IsReflectionPositive (fun t θ ↦ constGaussianNN.arch θ (a + t))
      constGaussianNN.paramMeasure := by
  intro n t _ F _ _
  refine ⟨‖F (fun _ ↦ 1)‖ ^ 2, sq_nonneg _, ?_⟩
  simp only [constGaussianNN_arch, integral_const, probReal_univ, one_smul]
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- `constGaussianNN` satisfies `HasParameterSplittingAt` with $\tau = \mathrm{neg}$ at every
time $a \in \mathbb{R}$. -/
theorem hasParameterSplittingAt_constGaussianNN (a : ℝ) :
    HasParameterSplittingAt constGaussianNN.arch Neg.neg a :=
  ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- `constGaussianNN` satisfies `HasParameterSplittingAtAllTimes`. -/
theorem hasParameterSplittingAtAllTimes_constGaussianNN :
    HasParameterSplittingAtAllTimes constGaussianNN.arch :=
  fun a ↦ ⟨ℝ, ℝ, Equiv.refl _, Neg.neg, neg_involutive, hasParameterSplittingAt_constGaussianNN a⟩

/-- `constGaussianNN` has real-analytic sample paths $t \mapsto \phi_\theta(t)$ at every
$a \in \mathbb{R}$. -/
theorem analyticAt_constGaussianNN (θ : ℝ × ℝ × ℝ) (a : ℝ) :
    AnalyticAt ℝ (fun t ↦ constGaussianNN.arch θ t) a := by
  simp only [constGaussianNN_arch]; exact analyticAt_const

/-- Path-space neural network realization of `rademacherProcess` on
$(\mathbb{R} \to \mathrm{Bool}, \mathrm{rademacherPathMeasure})$, with nowhere-differentiable
sample paths $\phi_\omega(t) = \mathrm{rademacherProcess}\, t\, \omega \in \{+1, -1\}$. -/
noncomputable def rademacherNN : NeuralNetwork (ℝ → Bool) where
  paramMeasure := rademacherPathMeasure
  isProbabilityMeasure := inferInstance
  arch := fun ω t ↦ rademacherProcess t ω
  measurable_arch := measurable_rademacherProcess

@[simp, grind =] theorem rademacherNN_arch (ω : ℝ → Bool) (t : ℝ) :
    rademacherNN.arch ω t = rademacherProcess t ω := rfl

/-- `rademacherNN` is reflection positive about every reference time $a \in \mathbb{R}$. -/
theorem isReflectionPositive_rademacherNN_shift (a : ℝ) :
    IsReflectionPositive (fun t ω ↦ rademacherNN.arch ω (a + t)) rademacherNN.paramMeasure := by
  dsimp only [rademacherNN]
  simpa only [add_comm a] using
    isMarkovProcess_rademacherProcess.isReflectionPositive_shifted measurable_rademacherProcess
      isStationary_rademacherProcess isTimeSymmetric_rademacherProcess a

/-- Coordinate splitting bijection at reference time $a \in \mathbb{R}$ for Boolean sample paths
$\omega : \mathbb{R} \to \mathrm{Bool}$ into $(\omega(a), s \mapsto \omega(a + s),
s \mapsto \omega(a - s))$ for $s > 0$. -/
noncomputable def rademacherSplitEquiv (a : ℝ) :
    (ℝ → Bool) ≃ Bool × ({s : ℝ // 0 < s} → Bool) × ({s : ℝ // 0 < s} → Bool) where
  toFun ω := (ω a, fun s ↦ ω (a + s.1), fun s ↦ ω (a - s.1))
  invFun p t :=
    if hpos : a < t then p.2.1 ⟨t - a, sub_pos.mpr hpos⟩
    else if hneg : t < a then p.2.2 ⟨a - t, sub_pos.mpr hneg⟩
    else p.1
  left_inv ω := by
    ext t; dsimp only; split_ifs with hpos hneg
    · exact congrArg ω (add_sub_cancel a t)
    · exact congrArg ω (sub_sub_cancel a t)
    · exact congrArg ω (le_antisymm (not_lt.mp hneg) (not_lt.mp hpos))
  right_inv := fun ⟨θ₀, θPos, θNeg⟩ ↦ by
    refine Prod.ext (by simp) (Prod.ext (funext fun ⟨s, hs⟩ ↦ ?_) (funext fun ⟨s, hs⟩ ↦ ?_))
    · simp only [lt_add_of_pos_right a hs, ↓reduceDIte]
      exact congrArg θPos (Subtype.ext (add_sub_cancel_left a s))
    · simp only [not_lt.mpr (sub_le_self a hs.le), sub_lt_self a hs, ↓reduceDIte]
      exact congrArg θNeg (Subtype.ext (sub_sub_cancel a s))

/-- At every reference time $a \in \mathbb{R}$, `rademacherNN.arch` reindexed by
`rademacherSplitEquiv a` satisfies `HasParameterSplittingAt` with $\tau = \mathrm{id}$. -/
theorem hasParameterSplittingAt_rademacherNN (a : ℝ) :
    HasParameterSplittingAt (rademacherNN.arch ∘ (rademacherSplitEquiv a).symm) id a := by
  refine ⟨fun t ht _ _ _ _ ↦ ?_, fun t ht _ _ _ _ ↦ ?_, fun s hs _ _ _ ↦ ?_⟩
  · dsimp only [Function.comp_apply, rademacherNN_arch, rademacherSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [rademacherProcess_apply, ht, ↓reduceDIte]
  · dsimp only [Function.comp_apply, rademacherNN_arch, rademacherSplitEquiv, Equiv.coe_fn_symm_mk]
    simp only [rademacherProcess_apply, not_lt.mpr ht.le, ht, ↓reduceDIte]
  · dsimp only [Function.comp_apply, rademacherNN_arch, rademacherSplitEquiv, Equiv.coe_fn_symm_mk,
      id_eq]
    simp only [rademacherProcess_apply, not_lt.mpr (sub_le_self a hs.le), sub_lt_self a hs,
      lt_add_of_pos_right a hs, ↓reduceDIte]
    rw [show (⟨a - (a - s), sub_pos.mpr (sub_lt_self a hs)⟩ : {u : ℝ // 0 < u}) = ⟨s, hs⟩ from
      Subtype.ext (sub_sub_cancel a s),
      show (⟨a + s - a, sub_pos.mpr (lt_add_of_pos_right a hs)⟩ : {u : ℝ // 0 < u}) = ⟨s, hs⟩ from
      Subtype.ext (add_sub_cancel_left a s)]

/-- `rademacherNN` satisfies `HasParameterSplittingAtAllTimes` via `rademacherSplitEquiv a` and
$\tau = \mathrm{id}$ at every reference time $a \in \mathbb{R}$. -/
theorem hasParameterSplittingAtAllTimes_rademacherNN :
    HasParameterSplittingAtAllTimes rademacherNN.arch :=
  fun a ↦ ⟨Bool, {s : ℝ // 0 < s} → Bool, rademacherSplitEquiv a, id, fun _ ↦ rfl,
    hasParameterSplittingAt_rademacherNN a⟩

/-- Non-constancy consistency witness for `HasParameterSplittingAtAllTimes`: `rademacherProcess`
satisfies time-indexed parameter splitting at every $a \in \mathbb{R}$ while being non-constant in
$t$ (both pathwise and at the level of two-point Schwinger functions), hence cannot be
real-analytic on any open interval $(a_0 - R, a_0 + R)$ with $R > 0$. -/
theorem rademacherNN_nonconstant_and_not_analyticOnNhd_Ioo :
    HasParameterSplittingAtAllTimes (fun ω t ↦ rademacherProcess t ω) ∧
      (∃ ω t₁ t₂, rademacherNN.arch ω t₁ ≠ rademacherNN.arch ω t₂) ∧
      schwinger rademacherNN.process rademacherNN.paramMeasure ![0, 0] ≠
        schwinger rademacherNN.process rademacherNN.paramMeasure ![0, 1] ∧
      ¬ ∃ (a₀ R : ℝ), 0 < R ∧
        ∀ ω, AnalyticOnNhd ℝ (rademacherNN.arch ω) (Set.Ioo (a₀ - R) (a₀ + R)) := by
  have hnonconst : ∃ ω t₁ t₂, rademacherNN.arch ω t₁ ≠ rademacherNN.arch ω t₂ := by
    refine ⟨fun t ↦ decide (0 ≤ t), -1, 1, ?_⟩
    simp only [rademacherNN_arch, rademacherProcess_apply]; norm_num
  refine ⟨hasParameterSplittingAtAllTimes_rademacherNN, hnonconst, ?_,
    not_analyticOnNhd_Ioo_of_hasParameterSplittingAtAllTimes
      hasParameterSplittingAtAllTimes_rademacherNN hnonconst⟩
  change schwinger rademacherProcess rademacherPathMeasure ![0, 0] ≠
    schwinger rademacherProcess rademacherPathMeasure ![0, 1]
  rw [schwinger_two_rademacherProcess_diag_and_offDiag.1,
    schwinger_two_rademacherProcess_diag_and_offDiag.2]
  exact one_ne_zero

end AnalyticityObstruction

/-! ### 4. Differentiable-Path Discrete Commutator Vanishing (line 695 & Appendix A) -/

section DiscreteCommutator

/-- Discretized path-integral commutator $[x(t), \dot{x}(t)]_{\Delta t} =
x(t) \frac{x(t) - x(t - \Delta t)}{\Delta t} - x(t) \frac{x(t + \Delta t) - x(t)}{\Delta t}$
(line 695 & Appendix A, eq. A.12). -/
noncomputable def discreteCommutator (x : ℝ → ℝ) (t Δt : ℝ) : ℝ :=
  x t * ((x t - x (t - Δt)) / Δt) - x t * ((x (t + Δt) - x t) / Δt)

/-- Definitional unfolding of `discreteCommutator`. -/
theorem discreteCommutator_def (x : ℝ → ℝ) (t Δt : ℝ) :
    discreteCommutator x t Δt =
      x t * ((x t - x (t - Δt)) / Δt) - x t * ((x (t + Δt) - x t) / Δt) := rfl

/-- Pointwise evaluation of `discreteCommutator`. -/
@[simp, grind =] theorem discreteCommutator_apply (x : ℝ → ℝ) (t Δt : ℝ) :
    discreteCommutator x t Δt =
      x t * ((x t - x (t - Δt)) / Δt) - x t * ((x (t + Δt) - x t) / Δt) := rfl

/-- Vanishing of the discretized commutator as $\Delta t \to 0$ ($\Delta t \neq 0$) along any
path $x$ differentiable at $t$ (line 695 & Appendix A, eq. A.12). -/
theorem tendsto_discreteCommutator_zero {x : ℝ → ℝ} {v t : ℝ} (hx : HasDerivAt x v t) :
    Tendsto (fun Δt ↦ discreteCommutator x t Δt) (𝓝[≠] 0) (𝓝 0) := by
  have hfwd : Tendsto (fun Δt : ℝ ↦ (x (t + Δt) - x t) / Δt) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hx.tendsto_slope_zero
  have hneg_tendsto : Tendsto (fun Δt : ℝ ↦ -Δt) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun Δt hΔ ↦ neg_ne_zero.mpr hΔ⟩
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hbwd_raw := hfwd.comp hneg_tendsto
  have hbwd : Tendsto (fun Δt : ℝ ↦ (x t - x (t - Δt)) / Δt) (𝓝[≠] 0) (𝓝 v) := by
    refine hbwd_raw.congr fun Δt ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← sub_eq_add_neg, div_neg, ← neg_div, neg_sub]
  have hlim := (hbwd.const_mul (x t)).sub (hfwd.const_mul (x t))
  simpa only [discreteCommutator_apply, sub_self] using hlim

/-- Expectation-level vanishing of the discretized commutator for any neural network whose
sample paths have uniformly bounded values at $t$ and uniformly bounded derivatives on $\mathbb{R}$
(line 695: $\langle [\hat{x}(t), \hat{\dot{x}}(t)] \rangle = 0$ for smooth architectures). -/
theorem tendsto_integral_discreteCommutator_zero {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) (t : ℝ) {B M : ℝ} (hB : ∀ θ, |nn.arch θ t| ≤ B)
    (v : Θ → ℝ → ℝ) (hderiv : ∀ θ s, HasDerivAt (nn.arch θ) (v θ s) s)
    (hM : ∀ θ s, |v θ s| ≤ M) :
    Tendsto (fun Δt ↦ ∫ θ, discreteCommutator (nn.arch θ) t Δt ∂nn.paramMeasure)
      (𝓝[≠] 0) (𝓝 0) := by
  let B₀ : ℝ := max B 0
  let M₀ : ℝ := max M 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hlim : Tendsto
      (fun Δt ↦ ∫ θ, discreteCommutator (nn.arch θ) t Δt ∂nn.paramMeasure)
      (𝓝[≠] 0) (𝓝 (∫ _θ, (0 : ℝ) ∂nn.paramMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B₀ * M₀)
      (Filter.Eventually.of_forall fun Δt ↦ ?_) ?_ (integrable_const (2 * B₀ * M₀))
      (Filter.Eventually.of_forall fun θ ↦ tendsto_discreteCommutator_zero (hderiv θ t))
    · have hm : Measurable (fun θ ↦ discreteCommutator (nn.arch θ) t Δt) :=
        ((nn.measurable_arch t).mul
          (((nn.measurable_arch t).sub (nn.measurable_arch (t - Δt))).div_const Δt)).sub
          ((nn.measurable_arch t).mul
            (((nn.measurable_arch (t + Δt)).sub (nn.measurable_arch t)).div_const Δt))
      exact hm.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun Δt hΔ ↦ Filter.Eventually.of_forall fun θ ↦ ?_
      have hlip (a b : ℝ) : |nn.arch θ b - nn.arch θ a| ≤ M₀ * |b - a| := by
        simpa only [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s _ ↦ (hderiv θ s).differentiableAt)
            (fun s _ ↦ by
              rw [Real.norm_eq_abs, (hderiv θ s).deriv]
              exact (hM θ s).trans (le_max_left M 0))
            convex_univ (Set.mem_univ a) (Set.mem_univ b)
      have h1 : |(nn.arch θ t - nn.arch θ (t - Δt)) / Δt| ≤ M₀ := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hΔ)]
        simpa only [sub_sub_cancel] using hlip (t - Δt) t
      have h2 : |(nn.arch θ (t + Δt) - nn.arch θ t) / Δt| ≤ M₀ := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hΔ)]
        simpa only [add_sub_cancel_left] using hlip t (t + Δt)
      rw [Real.norm_eq_abs, discreteCommutator_apply]
      calc |nn.arch θ t * ((nn.arch θ t - nn.arch θ (t - Δt)) / Δt) -
              nn.arch θ t * ((nn.arch θ (t + Δt) - nn.arch θ t) / Δt)|
          ≤ |nn.arch θ t * ((nn.arch θ t - nn.arch θ (t - Δt)) / Δt)| +
              |nn.arch θ t * ((nn.arch θ (t + Δt) - nn.arch θ t) / Δt)| := abs_sub _ _
        _ = |nn.arch θ t| * |(nn.arch θ t - nn.arch θ (t - Δt)) / Δt| +
              |nn.arch θ t| * |(nn.arch θ (t + Δt) - nn.arch θ t) / Δt| := by
            rw [abs_mul, abs_mul]
        _ ≤ B₀ * M₀ + B₀ * M₀ := add_le_add
            (mul_le_mul ((hB θ).trans (le_max_left B 0)) h1 (abs_nonneg _) hB₀)
            (mul_le_mul ((hB θ).trans (le_max_left B 0)) h2 (abs_nonneg _) hB₀)
        _ = 2 * B₀ * M₀ := by ring
  simpa only [integral_zero] using hlim

end DiscreteCommutator

end Papers.arxiv_2504_05462
