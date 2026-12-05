module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2506_11214.Defs
public import Papers.arxiv_2506_11214.MultiExtrapolatedMomentum
public import Papers.arxiv_2506_11214.PolyakMomentum
public import Papers.arxiv_2506_11214.RecursiveMomentum

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Heavy-Tailed Noise Distributions, Smoothness Strictness Witnesses, and Instantiations

Heavy-tailed probability distributions, additive and multiplicative infinite-variance stochastic
gradient oracles, Remark 1 central-moment exponent monotonicity, Remark 4(i) strictness witnesses,
smooth heavy-tailed Theorem 4 base-sign witnesses, and canonical joint probability-space
instantiations of Theorems 1–6 for `arXiv:2506.11214v2` (`arXiv:2506.11214`, DOI
`10.1287/moor.2025.1081`), proved under standard Lean axioms.

## Main declarations

- **Section 4.1**: `heavyTailedDensity`, `heavyTailedMeasure`,
  `integral_heavyTailedDensity`, `isProbabilityMeasure_heavyTailedMeasure`,
  `integral_id_heavyTailedMeasure`, `integrable_abs_rpow_heavyTailedMeasure`,
  `integral_abs_rpow_heavyTailedMeasure_le`, `not_integrable_abs_rpow_heavyTailedMeasure`,
  `not_integrable_sq_heavyTailedMeasure`, `allOnesVec`, `additiveHeavyTailedOracle`,
  `basicAssumption_additiveHeavyTailedOracle`,
  `not_integrable_central_moment_additiveHeavyTailedOracle`.
- **Remark 1, Remark 4(i), Theorem 4 witness & Theorems 1–6 instantiations**: `cosineObj`,
  `highOrderSmoothAssumption_cosineObj`, `multHeavyTailedOracle`,
  `basicAssumption_multHeavyTailedOracle`, `weaklyAverageSmoothAssumption_multHeavyTailedOracle`,
  `not_weaklyAverageSmoothAssumption_multHeavyTailedOracle`,
  `not_ae_lipschitz_multHeavyTailedOracle`, `basicAssumption_of_le_exponent`,
  `basicAssumption_of_bounded_variance`, `exists_smooth_heavyTailed_neg_unknownMemBase`,
  `exists_iidSample_and_uniformOutputIndex`, `exists_heavyTailed_polyak_stationary_point`,
  `exists_heavyTailed_multiExtrap_stationary_point`,
  `exists_heavyTailed_recursive_stationary_point`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`): Section 1
(`\label{as-Lip}`, lines 122–124); Section 2, Remark 1 (lines 227–233); Section 3.1,
Theorems 1–2 (lines 281–313); Section 3.2, Theorems 3–4 (lines 372–417); Section 3.3, Remark 4(i)
(lines 489–493) & Theorems 5–6 (lines 498–531); Section 4.1 (`\label{subsec:df}`, lines 545–555).

## Formalization notes

`exists_smooth_heavyTailed_neg_unknownMemBase` constructs a smooth nonconvex objective and
infinite-variance heavy-tailed oracle satisfying `BasicAssumption`, `HighOrderSmoothAssumption`
(`p = 2`), and `WeaklyAverageSmoothAssumption` (`α = 5 / 4`) on `ℝ¹` for which the unclamped base
`(4 (3 p + 1) M̃_{p,α} / (p ε)) ln (4 (3 p + 1) M̃_{p,α} / (p ε))` in Theorem 4 is strictly
negative at `x₀ = 0`, `ε = 1 / 2`; see
`Papers/arxiv_2506_11214/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_11214

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Section 4.1: Heavy-Tailed Infinite-Variance Density -/

/-- Symmetric heavy-tailed probability density `p(t) = 3 / (4 (1 + |t|)^{5/2})` on `ℝ`. -/
def heavyTailedDensity (t : ℝ) : ℝ := 3 / (4 * (1 + |t|) ^ ((5 : ℝ) / 2))

/-- Definitional unfolding of `heavyTailedDensity`. -/
theorem heavyTailedDensity_def :
    heavyTailedDensity = fun t : ℝ ↦ 3 / (4 * (1 + |t|) ^ ((5 : ℝ) / 2)) := by rfl

@[simp, grind =] theorem heavyTailedDensity_apply (t : ℝ) :
    heavyTailedDensity t = 3 / (4 * (1 + |t|) ^ ((5 : ℝ) / 2)) := by rfl

/-- Probability measure on `ℝ` with Lebesgue density `heavyTailedDensity`. -/
def heavyTailedMeasure : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (heavyTailedDensity t))

/-- Definitional unfolding of `heavyTailedMeasure`. -/
theorem heavyTailedMeasure_def :
    heavyTailedMeasure = volume.withDensity (fun t ↦ ENNReal.ofReal (heavyTailedDensity t)) := by
  rfl

/-- Strict positivity of `heavyTailedDensity` everywhere on `ℝ`. -/
theorem heavyTailedDensity_pos (t : ℝ) : 0 < heavyTailedDensity t := by
  rw [heavyTailedDensity_apply]; have : 0 < 1 + |t| := by linarith [abs_nonneg t]
  positivity

/-- Evenness `heavyTailedDensity (-t) = heavyTailedDensity t` on `ℝ`. -/
theorem heavyTailedDensity_even (t : ℝ) : heavyTailedDensity (-t) = heavyTailedDensity t := by
  simp [abs_neg]

private lemma measurable_ennreal_heavyTailedDensity :
    Measurable fun t : ℝ ↦ ENNReal.ofReal (heavyTailedDensity t) := by
  have hrpow : Continuous fun t : ℝ ↦ (1 + |t|) ^ ((5 : ℝ) / 2) :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl fun h0 ↦ by rw [Pi.add_apply] at h0; linarith [abs_nonneg t]
  exact (continuous_const.div (continuous_const.mul hrpow) fun t ↦
    (mul_pos four_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg t]) _)).ne')
      |>.measurable.ennreal_ofReal

private lemma integrable_and_integral_one_add_abs_rpow_sub {α : ℝ} (hα : α < 3 / 2) :
    Integrable (fun t : ℝ ↦ (3 / 4 : ℝ) * (1 + |t|) ^ (α - 5 / 2)) volume ∧
      (∫ t : ℝ, (3 / 4 : ℝ) * (1 + |t|) ^ (α - 5 / 2)) = 3 / (3 - 2 * α) := by
  set β : ℝ := α - 5 / 2
  have hβ1 : β + 1 < 0 := by dsimp only [β]; linarith
  let F : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * ((1 + t) ^ (β + 1) / (β + 1))
  let q : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * (1 + t) ^ β
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
    ((continuousAt_const.mul (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num))).div_const _))).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (q t) t := fun t (ht : 0 < t) ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (β + 1) / (β + 1)) ((1 + t) ^ β) t := by
      convert (((by simpa using (hasDerivAt_id t).const_add 1 :
        HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t).rpow_const (Or.inl (by linarith)))).div_const
        (β + 1) using 1
      rw [show β + 1 - 1 = β by ring]; field_simp [hβ1.ne]
    exact hd.const_mul (3 / 4 : ℝ)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (neg_pos.mpr hβ1); simp only [neg_neg] at hr
    simpa using (((hr.comp (tendsto_const_nhds.add_atTop tendsto_id)).div_const
      (β + 1)).const_mul (3 / 4 : ℝ))
  have hIoi := integrableOn_Ioi_deriv_of_nonneg hF_cont hderiv
    (fun t (ht : 0 < t) ↦ by dsimp only [q]; positivity) htend
  refine ⟨TauCeti.MeasureTheory.integrable_comp_abs (f := q) hIoi, ?_⟩
  rw [integral_comp_abs (f := q), integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hderiv hIoi htend]
  dsimp only [F, β]; rw [add_zero, Real.one_rpow, show α - 5 / 2 + 1 = -(3 - 2 * α) / 2 by ring]
  field_simp [show 3 - 2 * α ≠ 0 by linarith]; ring

private lemma heavyTailedDensity_eq_rpow :
    heavyTailedDensity = fun t : ℝ ↦ (3 / 4 : ℝ) * (1 + |t|) ^ ((0 : ℝ) - 5 / 2) := by
  ext t; rw [heavyTailedDensity_apply, zero_sub,
    Real.rpow_neg (by linarith [abs_nonneg t] : 0 ≤ 1 + |t|)]; ring

/-- The density `heavyTailedDensity` integrates to `1` over `ℝ`. -/
theorem integral_heavyTailedDensity : ∫ t : ℝ, heavyTailedDensity t = 1 := by
  rw [heavyTailedDensity_eq_rpow,
    (integrable_and_integral_one_add_abs_rpow_sub (α := 0) (by norm_num)).2]; norm_num

/-- `heavyTailedMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heavyTailedMeasure : IsProbabilityMeasure heavyTailedMeasure := ⟨by
  rw [heavyTailedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (heavyTailedDensity_eq_rpow ▸
      (integrable_and_integral_one_add_abs_rpow_sub (α := 0) (by norm_num)).1)
      (Eventually.of_forall fun t ↦ (heavyTailedDensity_pos t).le),
    integral_heavyTailedDensity, ENNReal.ofReal_one]⟩

local instance instIsProbabilityMeasureHeavyTailedMeasure :
    IsProbabilityMeasure heavyTailedMeasure := isProbabilityMeasure_heavyTailedMeasure

private lemma integrable_heavyTailedMeasure_iff {g : ℝ → ℝ} :
    Integrable g heavyTailedMeasure ↔ Integrable (fun t ↦ g t * heavyTailedDensity t) volume := by
  rw [heavyTailedMeasure_def, integrable_withDensity_iff measurable_ennreal_heavyTailedDensity
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun t ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (heavyTailedDensity_pos t).le])

private lemma integral_heavyTailedMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ t, g t ∂heavyTailedMeasure = ∫ t, heavyTailedDensity t • g t := by
  rw [heavyTailedMeasure_def, integral_withDensity_eq_integral_toReal_smul
    measurable_ennreal_heavyTailedDensity (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (heavyTailedDensity_pos t).le])

private lemma integrable_and_integral_one_add_abs_rpow_heavyTailedMeasure {α : ℝ}
    (hα : α < 3 / 2) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ α) heavyTailedMeasure ∧
      (∫ t : ℝ, (1 + |t|) ^ α ∂heavyTailedMeasure) = 3 / (3 - 2 * α) := by
  have hbase := integrable_and_integral_one_add_abs_rpow_sub hα
  have hprod : ∀ t : ℝ,
      (1 + |t|) ^ α * heavyTailedDensity t = (3 / 4 : ℝ) * (1 + |t|) ^ (α - 5 / 2) := fun t ↦ by
    rw [heavyTailedDensity_apply, show (1 + |t|) ^ α * (3 / (4 * (1 + |t|) ^ ((5 : ℝ) / 2))) =
      (3 / 4 : ℝ) * ((1 + |t|) ^ α / (1 + |t|) ^ ((5 : ℝ) / 2)) by ring,
      ← Real.rpow_sub (by linarith [abs_nonneg t] : 0 < 1 + |t|)]
  refine ⟨integrable_heavyTailedMeasure_iff.mpr
    (hbase.1.congr (Eventually.of_forall fun t ↦ (hprod t).symm)), ?_⟩
  rw [integral_heavyTailedMeasure_eq, show (fun t : ℝ ↦ heavyTailedDensity t • (1 + |t|) ^ α) = _
    from funext fun t ↦ by rw [smul_eq_mul, mul_comm, hprod t], hbase.2]

/-- For every `α ∈ [0, 3 / 2)`, `t ↦ |t| ^ α` is integrable under `heavyTailedMeasure`. -/
theorem integrable_abs_rpow_heavyTailedMeasure {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 3 / 2) :
    Integrable (fun t : ℝ ↦ |t| ^ α) heavyTailedMeasure :=
  (integrable_and_integral_one_add_abs_rpow_heavyTailedMeasure hα₁).1.mono'
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hα₀).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)]
      exact Real.rpow_le_rpow (abs_nonneg t) (by linarith) hα₀)

/-- Moment upper bound `∫ |t|^α ∂heavyTailedMeasure ≤ 3 / (3 - 2α)` for `α ∈ [0, 3 / 2)`. -/
theorem integral_abs_rpow_heavyTailedMeasure_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 3 / 2) :
    (∫ t : ℝ, |t| ^ α ∂heavyTailedMeasure) ≤ 3 / (3 - 2 * α) := by
  have hdom := integrable_and_integral_one_add_abs_rpow_heavyTailedMeasure hα₁
  exact (integral_mono (integrable_abs_rpow_heavyTailedMeasure hα₀ hα₁) hdom.1 fun t ↦
    Real.rpow_le_rpow (abs_nonneg t) (by linarith) hα₀).trans_eq hdom.2

/-- Mean-zero property `∫ t ∂heavyTailedMeasure = 0`. -/
theorem integral_id_heavyTailedMeasure : (∫ t : ℝ, t ∂heavyTailedMeasure) = 0 := by
  rw [integral_heavyTailedMeasure_eq]
  have hneg := integral_neg_eq_self (fun t : ℝ ↦ heavyTailedDensity t * t) volume
  simp_rw [heavyTailedDensity_even, mul_neg] at hneg
  rw [integral_neg] at hneg; simp_rw [smul_eq_mul]; linarith

private lemma not_integrable_heavyTailedMeasure_of_rpow_lower {g : ℝ → ℝ} {a b : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hg : ∀ t : ℝ, a < t → b * t ^ ((3 : ℝ) / 2) ≤ g t) :
    ¬ Integrable g heavyTailedMeasure := fun hInt ↦ by
  set κ : ℝ := b * (3 / (4 * (2 : ℝ) ^ ((5 : ℝ) / 2)))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hbd : ∀ᵐ t ∂volume.restrict (Ioi a), ‖κ * t ^ (-1 : ℝ)‖ ≤ g t * heavyTailedDensity t := by
    rw [ae_restrict_iff' measurableSet_Ioi]; refine Eventually.of_forall fun t (ht : a < t) ↦ ?_
    have ht_pos : 0 < t := by linarith
    have hden : (1 + t) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * t ^ ((5 : ℝ) / 2) :=
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq
        (Real.mul_rpow (by norm_num) ht_pos.le)
    rw [Real.norm_of_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg ht_pos.le _)),
      heavyTailedDensity_apply, abs_of_pos ht_pos,
      show κ * t ^ (-1 : ℝ) = (b * t ^ ((3 : ℝ) / 2)) *
        (3 / (4 * ((2 : ℝ) ^ ((5 : ℝ) / 2) * t ^ ((5 : ℝ) / 2)))) by
        dsimp only [κ]
        rw [show (-1 : ℝ) = 3 / 2 - 5 / 2 by norm_num, Real.rpow_sub ht_pos]; ring]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith)) (by positivity)).trans (mul_le_mul_of_nonneg_right (hg t ht) (by positivity))
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := a) le_rfl
    ((((integrable_heavyTailedMeasure_iff.mp hInt).integrableOn.mono'
      (((measurable_id'.pow_const (-1 : ℝ)).const_mul κ).aestronglyMeasurable) hbd).const_mul
      κ⁻¹).congr (Eventually.of_forall fun t ↦ by dsimp only; rw [inv_mul_cancel_left₀ hκ.ne']))

/-- Sharp tail divergence: for `α ≥ 3 / 2`, `|t| ^ α` is not `heavyTailedMeasure`-integrable. -/
theorem not_integrable_abs_rpow_heavyTailedMeasure {α : ℝ} (hα : 3 / 2 ≤ α) :
    ¬ Integrable (fun t : ℝ ↦ |t| ^ α) heavyTailedMeasure :=
  not_integrable_heavyTailedMeasure_of_rpow_lower le_rfl zero_lt_one fun t ht ↦ by
    rw [one_mul, abs_of_pos (by linarith : 0 < t)]
    exact Real.rpow_le_rpow_of_exponent_le ht.le hα

/-- Infinite second moment (infinite variance) of `heavyTailedMeasure`. -/
theorem not_integrable_sq_heavyTailedMeasure :
    ¬ Integrable (fun t : ℝ ↦ t ^ 2) heavyTailedMeasure := fun hInt ↦
  not_integrable_abs_rpow_heavyTailedMeasure (α := 2) (by norm_num)
    (hInt.congr (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_two, sq_abs]))

/-! ### Section 4.1: Additive Heavy-Tailed Stochastic Gradient Oracle -/

private lemma basicAssumption_rankOne_heavyTailedMeasure {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {s : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n)} {fLow L₁ B α : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_low : ∀ x, fLow ≤ f x) (hL₁_pos : 0 < L₁)
    (hf_lip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L₁ * ‖x - y‖) (hs_cont : Continuous s)
    (hB_pos : 0 < B) (hs_le : ∀ x, |s x| * ‖v‖ ≤ B)
    (hG : ∀ x z, G x z = ∇ f x + (z * s x) • v) (hα : α ∈ Ioo (1 : ℝ) (3 / 2)) :
    BasicAssumption f G heavyTailedMeasure fLow L₁ (B * (3 / (3 - 2 * α)) ^ (1 / α)) α := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hmom_pos : 0 < 3 / (3 - 2 * α) := div_pos (by norm_num) (by linarith [hα.2])
  have hgrad_cont : Continuous (∇ f) :=
    (TauCeti.hasLipschitzGrad_iff.mpr
      ⟨hL₁_pos.le, fun x ↦ (hf_diff x).hasGradientAt.hasFDerivAt, hf_lip⟩).continuous_grad
  have hpt : ∀ x z, ‖G x z - ∇ f x‖ ^ α ≤ B ^ α * |z| ^ α := fun x z ↦ by
    rw [hG x z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc,
      ← Real.mul_rpow hB_pos.le (abs_nonneg z)]
    exact Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_left (hs_le x) (abs_nonneg z)).trans_eq (mul_comm _ B)) hα_pos.le
  have hInt : ∀ x, Integrable (fun z ↦ ‖G x z - ∇ f x‖ ^ α) heavyTailedMeasure := fun x ↦ by
    have hc_z : Continuous fun z : ℝ ↦ G x z - ∇ f x := by
      simp_rw [hG x, add_sub_cancel_left]; exact (continuous_id.mul continuous_const).smul
        continuous_const
    exact ((integrable_abs_rpow_heavyTailedMeasure hα_pos.le hα.2).const_mul (B ^ α)).mono'
      (hc_z.norm.rpow_const fun _ ↦ Or.inr hα_pos.le).measurable.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]; exact hpt x z)
  have hInt_id : Integrable (fun t : ℝ ↦ t) heavyTailedMeasure := by
    have h1 := integrable_abs_rpow_heavyTailedMeasure (α := 1) zero_le_one (by norm_num)
    simp only [Real.rpow_one] at h1
    exact (integrable_norm_iff measurable_id.aestronglyMeasurable).mp h1
  refine { differentiable_f := hf_diff, lower_bound := hf_low, L₁_pos := hL₁_pos
           grad_lipschitz := hf_lip, σ_pos := mul_pos hB_pos (Real.rpow_pos_of_pos hmom_pos _)
           one_lt_α := hα.1, α_le_two := by linarith [hα.2]
           isProbabilityMeasure_μ := isProbabilityMeasure_heavyTailedMeasure
           measurable_G := ?_, unbiased := fun x ↦ ?_, integrable_central_moment := hInt
           central_moment_le := fun x ↦ ?_ }
  · rw [show Function.uncurry G = fun p ↦ ∇ f p.1 + (p.2 * s p.1) • v from
      funext fun ⟨x, z⟩ ↦ hG x z]
    exact ((hgrad_cont.comp continuous_fst).add
      ((continuous_snd.mul (hs_cont.comp continuous_fst)).smul continuous_const)).measurable
  · simp_rw [hG x, mul_smul]
    rw [integral_add (integrable_const _) (hInt_id.smul_const _), integral_const, probReal_univ,
      one_smul, integral_smul_const, integral_id_heavyTailedMeasure, zero_smul, add_zero]
  · refine (integral_mono (hInt x)
      ((integrable_abs_rpow_heavyTailedMeasure hα_pos.le hα.2).const_mul _) (hpt x)).trans ?_
    rw [integral_const_mul, Real.mul_rpow hB_pos.le (Real.rpow_nonneg hmom_pos.le _),
      ← Real.rpow_mul hmom_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (integral_abs_rpow_heavyTailedMeasure_le hα_pos.le hα.2)
      (by positivity)

/-- The all-ones vector `e = (1, …, 1) ∈ ℝⁿ`. -/
def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Definitional unfolding of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) : allOnesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl

@[simp, grind =] theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := by rfl

/-- Euclidean norm `‖e‖ = √n` of `allOnesVec n`. -/
theorem norm_allOnesVec (n : ℕ) : ‖allOnesVec n‖ = Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]; simp

/-- Additive heavy-tailed stochastic gradient oracle `G(x; ξ) = ∇ f(x) + ξ e` on `ℝⁿ`. -/
def additiveHeavyTailedOracle {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : EuclideanSpace ℝ (Fin n) := ∇ f x + ξ • allOnesVec n

/-- Definitional unfolding of `additiveHeavyTailedOracle`. -/
theorem additiveHeavyTailedOracle_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    additiveHeavyTailedOracle f = fun x ξ ↦ ∇ f x + ξ • allOnesVec n := by rfl

@[simp, grind =]
theorem additiveHeavyTailedOracle_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    additiveHeavyTailedOracle f x ξ = ∇ f x + ξ • allOnesVec n := by rfl

/-- For `1 ≤ n`, any differentiable `L₁`-smooth lower-bounded objective `f` paired with
`additiveHeavyTailedOracle f` satisfies `BasicAssumption` under `heavyTailedMeasure` for every
`α ∈ (1, 3 / 2)` with `σ = √n * (3 / (3 - 2α))^{1/α}`. -/
theorem basicAssumption_additiveHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow L₁ α : ℝ} (hf_diff : Differentiable ℝ f)
    (hf_low : ∀ x, fLow ≤ f x) (hL₁_pos : 0 < L₁)
    (hf_lip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L₁ * ‖x - y‖) (hα : α ∈ Ioo (1 : ℝ) (3 / 2)) :
    BasicAssumption f (additiveHeavyTailedOracle f) heavyTailedMeasure fLow L₁
      (Real.sqrt (n : ℝ) * (3 / (3 - 2 * α)) ^ (1 / α)) α :=
  basicAssumption_rankOne_heavyTailedMeasure (s := fun _ ↦ 1) (v := allOnesVec n)
    hf_diff hf_low hL₁_pos hf_lip continuous_const (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    (fun _ ↦ by rw [abs_one, one_mul, norm_allOnesVec]) (fun _ _ ↦ by simp) hα

/-- For `1 ≤ n` and `α ≥ 3 / 2`, the `α`-th central moment of `additiveHeavyTailedOracle f` under
`heavyTailedMeasure` is infinite at every `x ∈ ℝⁿ`. -/
theorem not_integrable_central_moment_additiveHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {α : ℝ} (hα : 3 / 2 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    ¬ Integrable (fun z ↦ ‖additiveHeavyTailedOracle f x z - ∇ f x‖ ^ α) heavyTailedMeasure :=
  fun hInt ↦ by
    have hc : 0 < (Real.sqrt (n : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) α
    refine not_integrable_abs_rpow_heavyTailedMeasure hα ((hInt.const_mul
      ((Real.sqrt (n : ℝ)) ^ α)⁻¹).congr (Eventually.of_forall fun z ↦ ?_))
    dsimp only; rw [additiveHeavyTailedOracle_apply, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, norm_allOnesVec, mul_comm |z|,
      Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg z), inv_mul_cancel_left₀ hc.ne']

/-! ### Remark 4(i): Smooth Bounded-Gradient Objective & Multiplicative Heavy-Tailed Oracle -/

/-- Smooth bounded-gradient nonconvex test objective `f(x) = c cos(x₀)` on `ℝⁿ` (`1 ≤ n`). -/
def cosineObj {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * Real.cos (x ⟨0, by omega⟩)

/-- Definitional unfolding of `cosineObj`. -/
theorem cosineObj_def {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    cosineObj hn c = fun x ↦ c * Real.cos (x ⟨0, by omega⟩) := by rfl

@[simp, grind =] theorem cosineObj_apply {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : cosineObj hn c x = c * Real.cos (x ⟨0, by omega⟩) := by rfl

/-- Explicit Riesz gradient `∇ (cosineObj hn c)(x) = (-c sin(x₀)) e₀`. -/
theorem grad_cosineObj {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (cosineObj hn c) x =
      (-c * Real.sin (x ⟨0, by omega⟩)) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have hf_coord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₀) (innerSL ℝ e₀) x :=
    ((EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
      (x := x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp only [innerSL_apply_apply, e₀, EuclideanSpace.inner_single_left,
          RCLike.conj_to_real, one_mul]; rfl)
  have hd_cos : HasDerivAt (fun t : ℝ ↦ c * Real.cos t) (-c * Real.sin (x i₀)) (x i₀) := by
    convert (Real.hasDerivAt_cos (x i₀)).const_mul c using 1; ring
  have hf : HasFDerivAt (cosineObj hn c) (innerSL ℝ ((-c * Real.sin (x i₀)) • e₀)) x := by
    change HasFDerivAt ((fun t : ℝ ↦ c * Real.cos t) ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ y i₀)
      _ x
    exact (hd_cos.comp_hasFDerivAt x hf_coord).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul])
  exact ext_inner_right ℝ fun v ↦ by
    rw [hf.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Whenever `c ≠ 0`, `cosineObj hn c` has non-identically-zero gradient. -/
theorem grad_cosineObj_ne_zero {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ∇ (cosineObj hn c) ≠ 0 := fun hzero ↦ by
  let i₀ : Fin n := ⟨0, by omega⟩
  let x : EuclideanSpace ℝ (Fin n) := (Real.pi / 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) (congr_fun hzero x)
  rw [grad_cosineObj, show (⟨0, by omega⟩ : Fin n) = i₀ from rfl,
    show x i₀ = Real.pi / 2 by simp [x], Real.sin_pi_div_two, mul_one] at hcoord
  simp [hc] at hcoord

private lemma contDiff_and_lip_iteratedDeriv_cos (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k Real.cos) ∧
      ∀ u v : ℝ, |iteratedDeriv k Real.cos u - iteratedDeriv k Real.cos v| ≤ |u - v| := by
  have hcyc : ∀ m : ℕ,
      iteratedDeriv m Real.cos = Real.cos ∨ iteratedDeriv m Real.cos = -Real.sin ∨
        iteratedDeriv m Real.cos = -Real.cos ∨ iteratedDeriv m Real.cos = Real.sin := fun m ↦ by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [iteratedDeriv_succ]; rcases ih with h | h | h | h
      · exact Or.inr (Or.inl (by rw [h]; ext; simp [Real.deriv_cos]))
      · exact Or.inr (Or.inr (Or.inl (by rw [h]; ext; simp)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h]; ext; simp [Real.deriv_cos])))
      · exact Or.inl (by rw [h]; ext; simp)
  rcases hcyc k with h | h | h | h <;> rw [h]
  · exact ⟨Real.contDiff_cos, Real.abs_cos_sub_cos_le⟩
  · exact ⟨Real.contDiff_sin.neg, fun u v ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using Real.abs_sin_sub_sin_le u v⟩
  · exact ⟨Real.contDiff_cos.neg, fun u v ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using Real.abs_cos_sub_cos_le u v⟩
  · exact ⟨Real.contDiff_sin, Real.abs_sin_sub_sin_le⟩

/-- For every `p ≥ 2` and `c > 0`, `HighOrderSmoothAssumption (cosineObj hn c) p c` holds. -/
theorem highOrderSmoothAssumption_cosineObj {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : 2 ≤ p)
    {c : ℝ} (hc : 0 < c) : HighOrderSmoothAssumption (cosineObj hn c) p c := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let g : ℝ → ℝ := fun t ↦ c * Real.cos t
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.mul Real.contDiff_cos
  have hfeq : cosineObj hn c = g ∘ L := funext fun _ ↦ cosineObj_apply _ _ _
  have hL_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [L, one_mul] using PiLp.norm_apply_le x i₀
  refine { two_le_p := hp, Lₚ_pos := hc
           contDiff_f := by rw [hfeq]; exact (hg_smooth.comp L.contDiff).of_le (by simp)
           iteratedFDeriv_lipschitz := fun x y ↦ ?_ }
  rw [hfeq, L.iteratedFDeriv_comp_right hg_smooth x (by simp),
    L.iteratedFDeriv_comp_right hg_smooth y (by simp),
    show (iteratedFDeriv ℝ p g (L x)).compContinuousLinearMap (fun _ ↦ L) -
      (iteratedFDeriv ℝ p g (L y)).compContinuousLinearMap (fun _ ↦ L) =
      (iteratedFDeriv ℝ p g (L x) - iteratedFDeriv ℝ p g (L y)).compContinuousLinearMap
        (fun _ ↦ L) by ext m; simp]
  have hprod_le : (∏ _ : Fin p, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL_le
  have hderiv_g : ∀ k : ℕ, iteratedDeriv k g = fun t ↦ c * iteratedDeriv k Real.cos t :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        ext t; rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
        exact deriv_const_mul c
          ((contDiff_and_lip_iteratedDeriv_cos k).1.differentiable (by simp) t)
  refine (((iteratedFDeriv ℝ p g (L x) -
    iteratedFDeriv ℝ p g (L y)).norm_compContinuousLinearMap_le _).trans
      (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))).trans ?_
  rw [mul_one, iteratedFDeriv_eq_equiv_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    hderiv_g p, ← mul_sub, abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left ((contDiff_and_lip_iteratedDeriv_cos p).2 _ _) hc.le).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) i₀) hc.le)

/-- Multiplicative heavy-tailed oracle `G(x; ξ) = ∇(c cos(x₀)) + (c ξ (1 + sin(x₀))) e₀`. -/
def multHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∇ (cosineObj hn c) x +
    (c * ξ * (1 + Real.sin (x ⟨0, by omega⟩))) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

/-- Definitional unfolding of `multHeavyTailedOracle`. -/
theorem multHeavyTailedOracle_def {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    multHeavyTailedOracle hn c = fun x ξ ↦
      ∇ (cosineObj hn c) x + (c * ξ * (1 + Real.sin (x ⟨0, by omega⟩))) •
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by rfl

@[simp, grind =] theorem multHeavyTailedOracle_apply {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : ℝ) :
    multHeavyTailedOracle hn c x ξ =
      ∇ (cosineObj hn c) x + (c * ξ * (1 + Real.sin (x ⟨0, by omega⟩))) •
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by rfl

private lemma multHeavyTailedOracle_sub_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z =
      (c * (z - 1) * (Real.sin (x ⟨0, by omega⟩) - Real.sin (y ⟨0, by omega⟩))) •
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  rw [multHeavyTailedOracle_apply, multHeavyTailedOracle_apply, grad_cosineObj, grad_cosineObj,
    ← add_smul, ← add_smul, ← sub_smul]; congr 1; ring

private lemma norm_multHeavyTailedOracle_pi_div_two_sub_zero {n : ℕ} (hn : 1 ≤ n) {c z : ℝ}
    (hc : 0 < c) (hz : 1 < z) :
    ‖multHeavyTailedOracle hn c
        ((Real.pi / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) z -
      multHeavyTailedOracle hn c 0 z‖ = c * (z - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  rw [multHeavyTailedOracle_sub_eq, norm_smul,
    PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ) i₀ (1 : ℝ), norm_one, mul_one,
    show ((Real.pi / 2) • EuclideanSpace.single i₀ (1 : ℝ)) i₀ = Real.pi / 2 by simp [i₀],
    PiLp.zero_apply, Real.sin_pi_div_two, Real.sin_zero, sub_zero, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos hc, abs_of_pos (by linarith : 0 < z - 1)]

/-- Infinite variance of `multHeavyTailedOracle hn c` at `x = 0` under `heavyTailedMeasure`. -/
theorem not_integrable_sq_multHeavyTailedOracle_zero {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ¬ Integrable (fun z ↦ ‖multHeavyTailedOracle hn c 0 z - ∇ (cosineObj hn c) 0‖ ^ (2 : ℝ))
        heavyTailedMeasure := fun hInt ↦
  not_integrable_sq_heavyTailedMeasure ((hInt.const_mul (c ^ 2)⁻¹).congr
    (Eventually.of_forall fun z ↦ by
      dsimp only; rw [multHeavyTailedOracle_apply, add_sub_cancel_left, norm_smul,
        PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩ (1 : ℝ), Real.rpow_two]
      simp [mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]))

/-- For `1 ≤ n`, `c > 0`, and `α ∈ (1, 3 / 2)`, `cosineObj hn c` and `multHeavyTailedOracle hn c`
satisfy `BasicAssumption` under `heavyTailedMeasure` with `fLow = -c`, `L₁ = c`, and
`σ = 2 c (3 / (3 - 2α))^{1/α}`. -/
theorem basicAssumption_multHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n) {c α : ℝ} (hc : 0 < c)
    (hα : α ∈ Ioo (1 : ℝ) (3 / 2)) :
    BasicAssumption (cosineObj hn c) (multHeavyTailedOracle hn c) heavyTailedMeasure
      (-c) c (2 * c * (3 / (3 - 2 * α)) ^ (1 / α)) α := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hf_lip : ∀ x y, ‖∇ (cosineObj hn c) x - ∇ (cosineObj hn c) y‖ ≤ c * ‖x - y‖ := fun x y ↦ by
    rw [grad_cosineObj, grad_cosineObj, ← sub_smul, norm_smul, he₀, mul_one,
      show -c * Real.sin (x i₀) - -c * Real.sin (y i₀) =
        -(c * (Real.sin (x i₀) - Real.sin (y i₀))) by ring,
      Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hc.le).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) i₀) hc.le)
  exact basicAssumption_rankOne_heavyTailedMeasure
    (s := fun x ↦ c * (1 + Real.sin (x i₀))) (v := e₀)
    ((highOrderSmoothAssumption_cosineObj hn le_rfl hc).contDiff_f.differentiable (by simp))
    (fun x ↦ by rw [cosineObj_apply]; nlinarith [Real.neg_one_le_cos (x i₀)]) hc hf_lip
    (continuous_const.mul (continuous_const.add
      (Real.continuous_sin.comp (EuclideanSpace.proj i₀ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous))) (by positivity)
    (fun x ↦ by
      rw [he₀, mul_one, abs_mul, abs_of_pos hc]
      linarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.neg_one_le_sin (x i₀)],
        by linarith [Real.sin_le_one (x i₀)]⟩ : |1 + Real.sin (x i₀)| ≤ 2) hc.le])
    (fun x z ↦ by rw [multHeavyTailedOracle_apply]; congr 1; dsimp only [e₀, i₀]; congr 1; ring)
    hα

/-- For `1 ≤ n`, `c > 0`, and `α ∈ (1, 3 / 2)`, `multHeavyTailedOracle hn c` satisfies
`WeaklyAverageSmoothAssumption` under `heavyTailedMeasure` with `L = c (3 / (3 - 2α))^{1/α}`. -/
theorem weaklyAverageSmoothAssumption_multHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n)
    {c α : ℝ} (hc : 0 < c) (hα : α ∈ Ioo (1 : ℝ) (3 / 2)) :
    WeaklyAverageSmoothAssumption (multHeavyTailedOracle hn c) heavyTailedMeasure α
      (c * (3 / (3 - 2 * α)) ^ (1 / α)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hα_pos : 0 < α := by linarith [hα.1]
  have hmom_pos : 0 < 3 / (3 - 2 * α) := div_pos (by norm_num) (by linarith [hα.2])
  have h1z := integrable_and_integral_one_add_abs_rpow_heavyTailedMeasure hα.2
  have hpt : ∀ x y z, ‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z‖ ^ α ≤
      (c ^ α * ‖x - y‖ ^ α) * (1 + |z|) ^ α := fun x y z ↦ by
    have hz : |z - 1| ≤ 1 + |z| := by linarith [abs_sub z 1, show |(1 : ℝ)| = 1 by norm_num]
    have hxy := (Real.abs_sin_sub_sin_le (x i₀) (y i₀)).trans (PiLp.norm_apply_le (x - y) i₀)
    have hnorm : ‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z‖ ≤
        (c * ‖x - y‖) * (1 + |z|) := by
      rw [multHeavyTailedOracle_sub_eq, norm_smul,
        PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ) i₀ (1 : ℝ), norm_one, mul_one,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hz hc.le) hxy (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm hα_pos.le).trans_eq
      (by rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (norm_nonneg _)])
  have hInt : ∀ x y, Integrable
      (fun z ↦ ‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z‖ ^ α)
      heavyTailedMeasure := fun x y ↦ by
    have hc_s : Continuous fun z ↦
        multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z := by
      simp_rw [multHeavyTailedOracle_sub_eq]
      exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        continuous_const).smul continuous_const
    exact (h1z.1.const_mul (c ^ α * ‖x - y‖ ^ α)).mono'
      (hc_s.norm.rpow_const fun _ ↦ Or.inr hα_pos.le).measurable.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]; exact hpt x y z)
  refine { L_pos := mul_pos hc (Real.rpow_pos_of_pos hmom_pos _), integrable_diff_moment := hInt
           diff_moment_le := fun x y ↦ (integral_mono (hInt x y) (h1z.1.const_mul _)
             (hpt x y)).trans_eq ?_ }
  rw [integral_const_mul, h1z.2, Real.mul_rpow hc.le (Real.rpow_nonneg hmom_pos.le _),
    ← Real.rpow_mul hmom_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]; ring

/-- Strictness against higher-exponent / mean-squared smoothness (`α ≥ 3 / 2`, incl. `α = 2`). -/
theorem not_weaklyAverageSmoothAssumption_multHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n)
    {c α : ℝ} (hc : 0 < c) (hα : 3 / 2 ≤ α) (L : ℝ) :
    ¬ WeaklyAverageSmoothAssumption (multHeavyTailedOracle hn c) heavyTailedMeasure α L :=
  fun hW ↦ not_integrable_heavyTailedMeasure_of_rpow_lower (a := 2) (b := (c / 2) ^ α)
    (by norm_num) (by positivity) (fun z hz ↦ by
      have hz_nn : 0 ≤ z := by linarith
      rw [norm_multHeavyTailedOracle_pi_div_two_sub_zero hn hc (by linarith)]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ z) hα)
        (by positivity)).trans ((Real.mul_rpow (by positivity) hz_nn).symm.trans_le
          (Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith))))
    (hW.integrable_diff_moment
      ((Real.pi / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) 0)

/-- Strictness against uniform almost-sure Lipschitz continuity for `multHeavyTailedOracle`. -/
theorem not_ae_lipschitz_multHeavyTailedOracle {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (L : ℝ) :
    ¬ (∀ x y : EuclideanSpace ℝ (Fin n), ∀ᵐ z ∂heavyTailedMeasure,
        ‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c y z‖ ≤ L * ‖x - y‖) :=
  fun hae ↦ by
    let x : EuclideanSpace ℝ (Fin n) :=
      (Real.pi / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have hx_norm : ‖x - 0‖ = Real.pi / 2 := by
      rw [sub_zero, norm_smul, PiLp.norm_single 2 (fun _ : Fin n ↦ ℝ) ⟨0, by omega⟩ (1 : ℝ),
        norm_one, mul_one, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    set B : ℝ := max 1 (1 + |L| * (Real.pi / 2) / c)
    have hsub : Ioi B ⊆
        {z | ¬ (‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c 0 z‖ ≤
          L * ‖x - 0‖)} := fun z (hz : B < z) ↦ by
      change ¬ (‖multHeavyTailedOracle hn c x z - multHeavyTailedOracle hn c 0 z‖ ≤ L * ‖x - 0‖)
      push Not
      rw [hx_norm, norm_multHeavyTailedOracle_pi_div_two_sub_zero hn hc
        (lt_of_le_of_lt (le_max_left _ _) hz)]
      have hL_le := mul_le_mul_of_nonneg_right (le_abs_self L)
        (by positivity [Real.pi_pos] : 0 ≤ Real.pi / 2)
      have hzB : 1 + |L| * (Real.pi / 2) / c < z := lt_of_le_of_lt (le_max_right _ _) hz
      linarith [(div_lt_iff₀ hc).mp (by linarith : |L| * (Real.pi / 2) / c < z - 1)]
    have hzero : heavyTailedMeasure (Ioi B) = 0 := measure_mono_null hsub (ae_iff.mp (hae x 0))
    rw [heavyTailedMeasure_def, withDensity_apply_eq_zero measurable_ennreal_heavyTailedDensity,
      show ({z : ℝ | ENNReal.ofReal (heavyTailedDensity z) ≠ 0} ∩ Ioi B) = Ioi B by
        ext z; simp only [mem_inter_iff, mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le,
          heavyTailedDensity_pos z, true_and], Real.volume_Ioi] at hzero
    exact ENNReal.top_ne_zero hzero

/-! ### Smooth Heavy-Tailed Base-Sign Witness -/

/-- Smooth nonconvex heavy-tailed problem instance on `ℝ¹` satisfying `BasicAssumption`,
`HighOrderSmoothAssumption` (`p = 2`), and `WeaklyAverageSmoothAssumption` (`α = 5 / 4`) with
infinite variance at `x₀ = 0`, for which the unclamped unknown-exponent multi-extrapolated
complexity base `(4 (3 p + 1) M̃_{p,α} / (p ε)) ln (4 (3 p + 1) M̃_{p,α} / (p ε))` is strictly
negative at `ε = 1 / 2`. -/
theorem exists_smooth_heavyTailed_neg_unknownMemBase :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (G : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)) (fLow L₁ L₂ σ L : ℝ),
      BasicAssumption f G heavyTailedMeasure fLow L₁ σ (5 / 4) ∧
      HighOrderSmoothAssumption f 2 L₂ ∧ ∇ f ≠ 0 ∧
      WeaklyAverageSmoothAssumption G heavyTailedMeasure (5 / 4) L ∧
      ¬ Integrable (fun z ↦ ‖G 0 z - ∇ f 0‖ ^ (2 : ℝ)) heavyTailedMeasure ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      (4 * (3 * (2 : ℝ) + 1) * MpAlphaTilde f 0 2 fLow L₁ L₂ σ (5 / 4) / ((2 : ℝ) * (1 / 2))) *
        Real.log (4 * (3 * (2 : ℝ) + 1) * MpAlphaTilde f 0 2 fLow L₁ L₂ σ (5 / 4) /
          ((2 : ℝ) * (1 / 2))) < 0 := by
  set c : ℝ := 1 / 2000000
  have hc_pos : 0 < c := by dsimp only [c]; norm_num
  have hα : (5 / 4 : ℝ) ∈ Ioo (1 : ℝ) (3 / 2) := by constructor <;> norm_num
  set f := cosineObj (n := 1) le_rfl c; set G := multHeavyTailedOracle (n := 1) le_rfl c
  set σ : ℝ := 2 * c * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  set L : ℝ := c * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  refine ⟨f, G, -c, c, c, σ, L, basicAssumption_multHeavyTailedOracle le_rfl hc_pos hα,
    highOrderSmoothAssumption_cosineObj le_rfl le_rfl hc_pos,
    grad_cosineObj_ne_zero le_rfl hc_pos.ne',
    weaklyAverageSmoothAssumption_multHeavyTailedOracle le_rfl hc_pos hα,
    not_integrable_sq_multHeavyTailedOracle_zero le_rfl hc_pos, by constructor <;> norm_num, ?_⟩
  set R : ℝ := 4 * (3 * (2 : ℝ) + 1) * MpAlphaTilde f 0 2 (-c) c c σ (5 / 4) / ((2 : ℝ) * (1 / 2))
  have hf0 : f 0 = c := by simp [f]
  have hσ_pos : 0 < σ := mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
  have hc_le : c ^ ((5 : ℝ) / 4) ≤ c := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc_pos
      (by dsimp only [c]; norm_num) (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have h2c_le : (2 * c) ^ ((5 : ℝ) / 4) ≤ 2 * c := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (by dsimp only [c]; norm_num) (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 4)
  have hσ_rpow : σ ^ ((5 : ℝ) / 4) = (2 * c) ^ ((5 : ℝ) / 4) * 6 := by
    dsimp only [σ]; rw [show (3 : ℝ) / (3 - 2 * (5 / 4 : ℝ)) = 6 by norm_num,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), show (1 / (5 / 4 : ℝ)) * (5 / 4) = 1 by norm_num,
      Real.rpow_one]
  have hM_pos : 0 < MpAlphaTilde f 0 2 (-c) c c σ (5 / 4) := by
    rw [MpAlphaTilde_def, hf0]; positivity [hc_pos, hσ_pos]
  have hM_le : MpAlphaTilde f 0 2 (-c) c c σ (5 / 4) ≤ 40000 * c := by
    rw [MpAlphaTilde_def, hf0, hσ_rpow, Nat.cast_ofNat,
      show (2 : ℝ) * 2 * (5 / 4) = (5 : ℕ) by norm_num, Real.rpow_natCast]
    have hdiv := div_le_self (by positivity : 0 ≤ 306 * (2 : ℝ) ^ 5 * c ^ ((5 : ℝ) / 4))
      (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ Nat.factorial 2) (by norm_num : (0 : ℝ) ≤ 5 / 4))
    nlinarith [mul_le_mul h4_le (show (2 * c) ^ ((5 : ℝ) / 4) * 6 ≤ 12 * c by linarith)
      (by positivity) (by norm_num), hc_le]
  have hR_pos : 0 < R := by dsimp only [R]; positivity [hM_pos]
  have hR_lt : R < 1 := by
    rw [show R = 28 * MpAlphaTilde f 0 2 (-c) c c σ (5 / 4) by dsimp only [R]; ring]
    exact (mul_le_mul_of_nonneg_left hM_le (by norm_num)).trans_lt (by dsimp only [c]; norm_num)
  exact mul_neg_of_pos_of_neg hR_pos (Real.log_neg hR_pos hR_lt)

/-! ### Canonical Joint `IsIIDSample` + `IsUniformOutputIndex` Realization & Instantiation -/

/-- For every probability space `(Ξ, μ)` and horizon `K ≥ 1`, `Fin K × (ℕ → Ξ)` admits a
probability measure `P`, an i.i.d. sample stream `ξ` with marginal `μ`, and an independent uniform
output index `ι_K` on `{0, …, K - 1}`. -/
theorem exists_iidSample_and_uniformOutputIndex {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {K : ℕ} (hK : 1 ≤ K) :
    ∃ (P : Measure (Fin K × (ℕ → Ξ))) (ξ : ℕ → Fin K × (ℕ → Ξ) → Ξ)
      (ι_K : Fin K × (ℕ → Ξ) → ℕ),
      IsProbabilityMeasure P ∧ IsIIDSample ξ μ P ∧ IsUniformOutputIndex P ξ K ι_K := by
  set μK : Measure (Fin K) := (K : ℝ≥0∞)⁻¹ • Measure.count
  have hμK_prob : IsProbabilityMeasure μK := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ]; simp [ENat.card_eq_coe_fintype_card,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top K)]⟩
  set Q : Measure (ℕ → Ξ) := Measure.infinitePi (Function.const ℕ μ)
  have hQ_iid := ProbabilityTheory.isIIDSample_eval_infinitePi (ι := ℕ) μ
  have hQ_prob : IsProbabilityMeasure Q := hQ_iid.isProbabilityMeasure_left
  let ξ : ℕ → Fin K × (ℕ → Ξ) → Ξ := fun k p ↦ p.2 k
  let ι_K : Fin K × (ℕ → Ξ) → ℕ := fun p ↦ p.1.1
  have hsnd : MeasurePreserving Prod.snd (μK.prod Q) Q := measurePreserving_snd
  have hξ_iid : IsIIDSample ξ μ (μK.prod Q) := by
    rw [isIIDSample_iff]
    refine ⟨iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ ?_,
      fun k ↦ (measurable_pi_apply k).comp measurable_snd, fun k ↦ ?_⟩
    · have hm : MeasurableSet (⋂ i ∈ S, (fun s : ℕ → Ξ ↦ s i) ⁻¹' sets i) :=
        MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
      rw [show (⋂ i ∈ S, ξ i ⁻¹' sets i) =
          Prod.snd ⁻¹' (⋂ i ∈ S, (fun s : ℕ → Ξ ↦ s i) ⁻¹' sets i) by ext p; simp [ξ],
        hsnd.measure_preimage hm.nullMeasurableSet,
        hQ_iid.measure_biInter_preimage_eq_prod S hsets]
      exact Finset.prod_congr rfl fun i hi ↦ by
        change μ (sets i) = (μK.prod Q) (Prod.snd ⁻¹' ((fun s : ℕ → Ξ ↦ s i) ⁻¹' sets i))
        rw [hsnd.measure_preimage ((measurable_pi_apply i (hsets i hi)).nullMeasurableSet),
          ← Measure.map_apply (measurable_pi_apply i) (hsets i hi), hQ_iid.map_eq i]
    · change Measure.map ((fun s : ℕ → Ξ ↦ s k) ∘ Prod.snd) (μK.prod Q) = μ
      rw [← Measure.map_map (measurable_pi_apply k) measurable_snd, hsnd.map_eq, hQ_iid.map_eq k]
  refine ⟨μK.prod Q, ξ, ι_K, inferInstance, hξ_iid,
    { measurable_index := (measurable_from_top : Measurable fun j : Fin K ↦ (j : ℕ)).comp
        measurable_fst
      lt_horizon := fun p ↦ p.1.2
      indep_samples := indepFun_prod (measurable_from_top : Measurable fun j : Fin K ↦ (j : ℕ))
        measurable_id
      prob_eq := fun k hk ↦ by
        rw [show ι_K ⁻¹' {k} = ({⟨k, hk⟩} : Set (Fin K)) ×ˢ (univ : Set (ℕ → Ξ)) by
          ext ⟨j, s⟩; simp [ι_K, Fin.ext_iff], Measure.prod_prod, measure_univ, mul_one]
        dsimp only [μK]; rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one] }⟩

/-- End-to-end heavy-tailed nonconvex instantiation on `ℝ²`: for every accuracy `ε ∈ (0, 1)`,
`cosineObj (n := 2) _ 1` and `multHeavyTailedOracle (n := 2) _ 1` admit a concrete finite-horizon
sample space `Fin K × (ℕ → ℝ)` on which both the known-`α` and unknown-`α` Polyak-momentum
schedules achieve `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem exists_heavyTailed_polyak_stationary_point {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (fLow L₁ σ : ℝ) (K : ℕ) (P : Measure (Fin K × (ℕ → ℝ)))
      (ξ : ℕ → Fin K × (ℕ → ℝ) → ℝ) (ι_K : Fin K × (ℕ → ℝ) → ℕ),
      BasicAssumption f G heavyTailedMeasure fLow L₁ σ (5 / 4) ∧
      HighOrderSmoothAssumption f 2 L₁ ∧ ∇ f ≠ 0 ∧
      ¬ Integrable (fun z ↦ ‖G 0 z - ∇ f 0‖ ^ (2 : ℝ)) heavyTailedMeasure ∧
      IsProbabilityMeasure P ∧ IsIIDSample ξ heavyTailedMeasure P ∧
      IsUniformOutputIndex P ξ K ι_K ∧
      (∫ ω, ‖∇ f (polyakIter G 0 (pmKnownEta (5 / 4)) (pmKnownTheta (5 / 4)) ξ (ι_K ω) ω)‖
          ∂P) ≤ ε ∧
      (∫ ω, ‖∇ f (polyakIter G 0 pmUnknownEta pmUnknownTheta ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hn : 1 ≤ 2 := by omega
  have hα : (5 / 4 : ℝ) ∈ Ioo (1 : ℝ) (3 / 2) := by constructor <;> norm_num
  let f := cosineObj hn 1; let G := multHeavyTailedOracle hn 1
  let σ : ℝ := 2 * 1 * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  have hB := basicAssumption_multHeavyTailedOracle hn zero_lt_one hα
  let r₁ := 2 * (3 * (5 / 4 : ℝ) - 2) * M1Alpha f 0 (-1) 1 σ (5 / 4) / (((5 / 4 : ℝ) - 1) * ε)
  let r₂ := 16 * M1AlphaTilde f 0 (-1) 1 σ (5 / 4) / ε
  let r₃ := 8 * (5 / 4 : ℝ) * M1AlphaHat σ (5 / 4) / (((5 / 4 : ℝ) - 1) * ε)
  let B₁ : ℝ := max ((r₁ * Real.log r₁) ^ ((3 * (5 / 4 : ℝ) - 2) / ((5 / 4 : ℝ) - 1))) 3
  let B₂ : ℝ := max (max ((r₂ * Real.log r₂) ^ 4)
    ((r₃ * Real.log r₃) ^ (2 * (5 / 4 : ℝ) / ((5 / 4 : ℝ) - 1)))) 3
  let K : ℕ := max 3 (Nat.ceil (max B₁ B₂))
  have hB₁_le : B₁ ≤ (K : ℝ) :=
    (le_max_left B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  have hB₂_le : B₂ ≤ (K : ℝ) :=
    (le_max_right B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  obtain ⟨P, ξ, ι_K, hP, hξ, hι⟩ := exists_iidSample_and_uniformOutputIndex heavyTailedMeasure
    (le_trans (by omega : 1 ≤ 3) (le_max_left 3 (Nat.ceil (max B₁ B₂))))
  exact ⟨f, G, -1, 1, σ, K, P, ξ, ι_K, hB,
    highOrderSmoothAssumption_cosineObj hn le_rfl zero_lt_one,
    grad_cosineObj_ne_zero hn one_ne_zero,
    not_integrable_sq_multHeavyTailedOracle_zero hn zero_lt_one, hP, hξ, hι,
    polyak_known_complexity hB hξ 0 hε₀ hε₁ hι hB₁_le,
    polyak_unknown_complexity hB hξ 0 hε₀ hε₁ hι hB₂_le⟩

/-! ### Remark 1: Central-moment exponent monotonicity -/

/-- Monotonicity of `BasicAssumption` in the noise moment exponent (Remark 1): if `BasicAssumption`
holds with exponent `α₂` and `1 < α₁ ≤ α₂`, then `BasicAssumption` also holds at exponent `α₁` with
the same `(fLow, L₁, σ)`. -/
theorem basicAssumption_of_le_exponent {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {μ : Measure Ξ}
    {fLow L₁ σ α₁ α₂ : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α₂)
    (hα₁ : 1 < α₁) (hα₁₂ : α₁ ≤ α₂) :
    BasicAssumption f G μ fLow L₁ σ α₁ := by
  rcases hα₁₂.eq_or_lt with rfl | hlt
  · exact hB
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁
  have hα₂_pos : 0 < α₂ := hα₁_pos.trans hlt
  set w : ℝ := α₁ / α₂
  have hw₀ : 0 ≤ w := (div_pos hα₁_pos hα₂_pos).le
  have hw₁ : 0 ≤ 1 - w := sub_nonneg.mpr ((div_lt_one hα₂_pos).mpr hlt).le
  have hσα₁ := Real.rpow_pos_of_pos hB.σ_pos α₁
  have hσα₂ := Real.rpow_pos_of_pos hB.σ_pos α₂
  have hint_and_bd : ∀ x, Integrable (fun z ↦ ‖G x z - ∇ f x‖ ^ α₁) μ ∧
      (∫ z, ‖G x z - ∇ f x‖ ^ α₁ ∂μ) ≤ σ ^ α₁ := fun x ↦ by
    have hpt : ∀ z, ‖G x z - ∇ f x‖ ^ α₁ ≤
        (w * σ ^ α₁ / σ ^ α₂) * ‖G x z - ∇ f x‖ ^ α₂ + (1 - w) * σ ^ α₁ := fun z ↦ by
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₀ hw₁
        (Real.rpow_nonneg (div_nonneg (norm_nonneg (G x z - ∇ f x)) hB.σ_pos.le) α₂)
        zero_le_one (add_sub_cancel w 1)
      rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hB.σ_pos.le),
        show α₂ * w = α₁ from mul_div_cancel₀ α₁ hα₂_pos.ne',
        Real.div_rpow (norm_nonneg _) hB.σ_pos.le,
        Real.div_rpow (norm_nonneg _) hB.σ_pos.le] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm hσα₁.le
      have hdiv_c := mul_div_cancel₀ (‖G x z - ∇ f x‖ ^ α₁) hσα₁.ne'
      linarith [show σ ^ α₁ * (w * (‖G x z - ∇ f x‖ ^ α₂ / σ ^ α₂) + (1 - w)) =
        (w * σ ^ α₁ / σ ^ α₂) * ‖G x z - ∇ f x‖ ^ α₂ + (1 - w) * σ ^ α₁ by ring]
    have hdom : Integrable (fun z ↦
        (w * σ ^ α₁ / σ ^ α₂) * ‖G x z - ∇ f x‖ ^ α₂ + (1 - w) * σ ^ α₁) μ :=
      ((hB.integrable_central_moment x).const_mul _).add (integrable_const _)
    have hint : Integrable (fun z ↦ ‖G x z - ∇ f x‖ ^ α₁) μ :=
      hdom.mono' (((hB.measurable_G_right x).sub measurable_const).norm.pow_const
        α₁).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α₁)]; exact hpt z)
    have hmono := integral_mono hint hdom hpt
    rw [integral_add ((hB.integrable_central_moment x).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    have hstep := mul_le_mul_of_nonneg_left (hB.central_moment_le x)
      (div_nonneg (mul_nonneg hw₀ hσα₁.le) hσα₂.le)
    have hcancel : (w * σ ^ α₁ / σ ^ α₂) * σ ^ α₂ + (1 - w) * σ ^ α₁ = σ ^ α₁ := by
      field_simp [hσα₂.ne']; ring
    exact ⟨hint, by linarith⟩
  exact ⟨hB.differentiable_f, hB.lower_bound, hB.L₁_pos, hB.grad_lipschitz, hB.σ_pos, hα₁,
    hα₁₂.trans hB.α_le_two, hB.isProbabilityMeasure_μ, hB.measurable_G, hB.unbiased,
    fun x ↦ (hint_and_bd x).1, fun x ↦ (hint_and_bd x).2⟩

/-- Bounded variance (`BasicAssumption ... 2`) implies `BasicAssumption` for every `α ∈ (1, 2]`
with the same `(fLow, L₁, σ)`. -/
theorem basicAssumption_of_bounded_variance {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {μ : Measure Ξ}
    {fLow L₁ σ α : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ 2) (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    BasicAssumption f G μ fLow L₁ σ α :=
  basicAssumption_of_le_exponent hB hα₁ hα₂

/-! ### Joint Heavy-Tailed Instantiations for Theorems 3–6 -/

/-- End-to-end heavy-tailed nonconvex instantiation on `ℝ²` for multi-extrapolated momentum: for
every smoothness order `p ≥ 2` and accuracy `ε ∈ (0, 1)`, `cosineObj (n := 2) _ 1` and
`multHeavyTailedOracle (n := 2) _ 1` admit a concrete finite-horizon sample space `Fin K × (ℕ → ℝ)`
satisfying the small-`ε` regime `1 ≤ 4(3p + 1) M̃_{p,α} / (p ε)` on which both the known-`α` and
unknown-`α` multi-extrapolated momentum schedules (`multiExtrap_known_complexity`,
`multiExtrap_unknown_complexity`, and `multiExtrap_unknown_complexity_of_one_le_ratio`) achieve
`𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem exists_heavyTailed_multiExtrap_stationary_point {p : ℕ} (hp : 2 ≤ p)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (fLow L₁ Lₚ σ : ℝ) (K : ℕ) (P : Measure (Fin K × (ℕ → ℝ)))
      (ξ : ℕ → Fin K × (ℕ → ℝ) → ℝ) (ι_K : Fin K × (ℕ → ℝ) → ℕ),
      BasicAssumption f G heavyTailedMeasure fLow L₁ σ (5 / 4) ∧
      HighOrderSmoothAssumption f p Lₚ ∧ ∇ f ≠ 0 ∧
      ¬ Integrable (fun z ↦ ‖G 0 z - ∇ f 0‖ ^ (2 : ℝ)) heavyTailedMeasure ∧
      IsProbabilityMeasure P ∧ IsIIDSample ξ heavyTailedMeasure P ∧
      IsUniformOutputIndex P ξ K ι_K ∧
      1 ≤ 4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f 0 p fLow L₁ Lₚ σ (5 / 4) / ((p : ℝ) * ε) ∧
      (∫ ω, ‖∇ f (multiExtrapIter G 0 (p - 1) (memKnownEta p (5 / 4))
          (memExtrapGamma (memKnownGammaBase p (5 / 4)))
          (memExtrapTheta (p - 1) (memKnownGammaBase p (5 / 4))) ξ (ι_K ω) ω)‖ ∂P) ≤ ε ∧
      (∫ ω, ‖∇ f (multiExtrapIter G 0 (p - 1) (memUnknownEta p)
          (memExtrapGamma (memUnknownGammaBase p))
          (memExtrapTheta (p - 1) (memUnknownGammaBase p)) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hn : 1 ≤ 2 := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hα : (5 / 4 : ℝ) ∈ Ioo (1 : ℝ) (3 / 2) := by constructor <;> norm_num
  let f := cosineObj hn 1; let G := multHeavyTailedOracle hn 1
  let σ : ℝ := 2 * 1 * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  have hB := basicAssumption_multHeavyTailedOracle hn zero_lt_one hα
  have hH := highOrderSmoothAssumption_cosineObj hn hp zero_lt_one
  let r₁ : ℝ := 2 * ((p : ℝ) * (2 * (5 / 4 : ℝ) - 1) + (5 / 4 : ℝ) - 1) *
    MpAlpha f 0 p (-1) 1 1 σ (5 / 4) / ((p : ℝ) * ((5 / 4 : ℝ) - 1) * ε)
  let r₂ : ℝ := 4 * (3 * (p : ℝ) + 1) * MpAlphaTilde f 0 p (-1) 1 1 σ (5 / 4) / ((p : ℝ) * ε)
  let r₃ : ℝ := 2 * (3 * (p : ℝ) * (5 / 4 : ℝ) + (5 / 4 : ℝ)) *
    MpAlphaHat p σ (5 / 4) / ((p : ℝ) * ((5 / 4 : ℝ) - 1) * ε)
  let B₁ : ℝ := max ((r₁ * Real.log r₁) ^
    (((p : ℝ) * (2 * (5 / 4 : ℝ) - 1) + (5 / 4 : ℝ) - 1) / ((p : ℝ) * ((5 / 4 : ℝ) - 1)))) 5
  let B₂ : ℝ := max (max ((r₂ * Real.log r₂) ^ ((3 * (p : ℝ) + 1) / (p : ℝ)))
    ((r₃ * Real.log r₃) ^ ((3 * (p : ℝ) * (5 / 4 : ℝ) + (5 / 4 : ℝ)) /
      (2 * (p : ℝ) * ((5 / 4 : ℝ) - 1))))) 5
  let K : ℕ := max 5 (Nat.ceil (max B₁ B₂))
  have hB₁_le : B₁ ≤ (K : ℝ) :=
    (le_max_left B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 5 _))
  have hB₂_le : B₂ ≤ (K : ℝ) :=
    (le_max_right B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 5 _))
  have hM_ge : (10 : ℝ) ≤ MpAlphaTilde f 0 p (-1) 1 1 σ (5 / 4) := by
    rw [MpAlphaTilde_def, show f 0 = 1 by simp [f]]
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    have hfac_pos : 0 < (Nat.factorial p : ℝ) := Nat.cast_pos.mpr p.factorial_pos
    have ht1 : 0 ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ (5 / 4 : ℝ) := by positivity
    have ht2 : 0 ≤ 306 * (p : ℝ) ^ (2 * (p : ℝ) * (5 / 4 : ℝ)) * (1 : ℝ) ^ (5 / 4 : ℝ) /
        (Nat.factorial p : ℝ) ^ (5 / 4 : ℝ) := by positivity
    linarith
  have hratio : 1 ≤ r₂ := by
    dsimp only [r₂]; rw [one_le_div (mul_pos hp_pos hε₀)]
    nlinarith [show (1 : ℝ) ≤ 4 * (3 * (p : ℝ) + 1) by linarith]
  obtain ⟨P, ξ, ι_K, hP, hξ, hι⟩ := exists_iidSample_and_uniformOutputIndex heavyTailedMeasure
    (le_trans (by omega : 1 ≤ 5) (le_max_left 5 (Nat.ceil (max B₁ B₂))))
  exact ⟨f, G, -1, 1, 1, σ, K, P, ξ, ι_K, hB, hH, grad_cosineObj_ne_zero hn one_ne_zero,
    not_integrable_sq_multHeavyTailedOracle_zero hn zero_lt_one, hP, hξ, hι, hratio,
    multiExtrap_known_complexity hB hH hξ 0 hε₀ hε₁ hι hB₁_le,
    multiExtrap_unknown_complexity_of_one_le_ratio hB hH hξ 0 hε₀ hε₁ hratio hι hB₂_le⟩

/-- End-to-end heavy-tailed nonconvex instantiation on `ℝ²` for recursive momentum: for every
accuracy `ε ∈ (0, 1)`, `cosineObj (n := 2) _ 1` and `multHeavyTailedOracle (n := 2) _ 1` satisfy
`BasicAssumption` and `WeaklyAverageSmoothAssumption` at `α = 5 / 4` (while strictly failing
mean-squared smoothness `α = 2` and uniform almost-sure Lipschitz continuity) and admit a concrete
finite-horizon sample space `Fin K × (ℕ → ℝ)` on which both the known-`α` and unknown-`α`
recursive-momentum schedules achieve `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem exists_heavyTailed_recursive_stationary_point {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (fLow L₁ L σ : ℝ) (K : ℕ) (P : Measure (Fin K × (ℕ → ℝ)))
      (ξ : ℕ → Fin K × (ℕ → ℝ) → ℝ) (ι_K : Fin K × (ℕ → ℝ) → ℕ),
      BasicAssumption f G heavyTailedMeasure fLow L₁ σ (5 / 4) ∧
      WeaklyAverageSmoothAssumption G heavyTailedMeasure (5 / 4) L ∧
      (∀ L', ¬ WeaklyAverageSmoothAssumption G heavyTailedMeasure 2 L') ∧
      (∀ L', ¬ (∀ x y, ∀ᵐ z ∂heavyTailedMeasure, ‖G x z - G y z‖ ≤ L' * ‖x - y‖)) ∧
      ∇ f ≠ 0 ∧
      ¬ Integrable (fun z ↦ ‖G 0 z - ∇ f 0‖ ^ (2 : ℝ)) heavyTailedMeasure ∧
      IsProbabilityMeasure P ∧ IsIIDSample ξ heavyTailedMeasure P ∧
      IsUniformOutputIndex P ξ K ι_K ∧
      (∫ ω, ‖∇ f (recursiveIter G 0 (rmKnownStep (5 / 4)) (rmKnownStep (5 / 4))
          ξ (ι_K ω) ω)‖ ∂P) ≤ ε ∧
      (∫ ω, ‖∇ f (recursiveIter G 0 rmUnknownStep rmUnknownStep ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hn : 1 ≤ 2 := by omega
  have hα : (5 / 4 : ℝ) ∈ Ioo (1 : ℝ) (3 / 2) := by constructor <;> norm_num
  let f := cosineObj hn 1; let G := multHeavyTailedOracle hn 1
  let L : ℝ := 1 * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  let σ : ℝ := 2 * 1 * (3 / (3 - 2 * (5 / 4 : ℝ))) ^ (1 / (5 / 4 : ℝ))
  have hB := basicAssumption_multHeavyTailedOracle hn zero_lt_one hα
  have hW := weaklyAverageSmoothAssumption_multHeavyTailedOracle hn zero_lt_one hα
  let r₁ : ℝ := 2 * (2 * (5 / 4 : ℝ) - 1) * MAlphaRm f 0 (-1) 1 L σ (5 / 4) /
    (((5 / 4 : ℝ) - 1) * ε)
  let r₂ : ℝ := 12 * MAlphaRmTilde f 0 (-1) 1 σ (5 / 4) / ε
  let r₃ : ℝ := 6 * (5 / 4 : ℝ) * MAlphaRmHat 1 L σ (5 / 4) / (((5 / 4 : ℝ) - 1) * ε)
  let B₁ : ℝ := max ((r₁ * Real.log r₁) ^ ((2 * (5 / 4 : ℝ) - 1) / ((5 / 4 : ℝ) - 1))) 3
  let B₂ : ℝ := max (max ((r₂ * Real.log r₂) ^ 3)
    ((r₃ * Real.log r₃) ^ (3 * (5 / 4 : ℝ) / (2 * ((5 / 4 : ℝ) - 1))))) 3
  let K : ℕ := max 3 (Nat.ceil (max B₁ B₂))
  have hB₁_le : B₁ ≤ (K : ℝ) :=
    (le_max_left B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  have hB₂_le : B₂ ≤ (K : ℝ) :=
    (le_max_right B₁ B₂).trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _))
  obtain ⟨P, ξ, ι_K, hP, hξ, hι⟩ := exists_iidSample_and_uniformOutputIndex heavyTailedMeasure
    (le_trans (by omega : 1 ≤ 3) (le_max_left 3 (Nat.ceil (max B₁ B₂))))
  exact ⟨f, G, -1, 1, L, σ, K, P, ξ, ι_K, hB, hW,
    fun L' ↦ not_weaklyAverageSmoothAssumption_multHeavyTailedOracle hn zero_lt_one
      (by norm_num : (3 : ℝ) / 2 ≤ 2) L',
    fun L' ↦ not_ae_lipschitz_multHeavyTailedOracle hn zero_lt_one L',
    grad_cosineObj_ne_zero hn one_ne_zero,
    not_integrable_sq_multHeavyTailedOracle_zero hn zero_lt_one, hP, hξ, hι,
    recursive_known_complexity hB hW hξ 0 hε₀ hε₁ hι hB₁_le,
    recursive_unknown_complexity hB hW hξ 0 hε₀ hε₁ hι hB₂_le⟩

end Papers.arxiv_2506_11214
