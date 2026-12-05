module

/- Source paper attribution (adapted work):
   Adapted from: Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   "Genuine and spurious bistability in a simple epidemic model with waning immunity",
   arXiv:2511.09196 (v1), https://arxiv.org/abs/2511.09196.
   Copyright (c) 2025 Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2511_09196.Hypoexponential
public import Papers.arxiv_2511_09196.StructuredModel

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pseudospectral Collocation Approximation and Bifurcation Parameter Benchmarks

This module formalizes Section 3.3 and the Section 4 numerical bifurcation parameter benchmarks
of Francesca Scarabel, Harry Coldwell, and Tyler Cassidy, *Genuine and spurious bistability in a
simple epidemic model with waning immunity* (`arXiv:2511.09196v1`):

1. **Exponentially weighted history space and integrated state**: Exponential weight
   `expWeight ρ θ = exp (ρ * θ)`, membership predicate `HasExpWeightedL1` and norm
   `expWeightedL1Norm` for `L¹_ρ((-∞, 0], ℝ)`, and the integrated state transform
   `integratedState ρ u θ = expWeight ρ θ * ∫ s in 0..θ, u s`, including vanishing at `θ = 0`,
   the weighted tail integral bound for `0 < ρ` and `θ ≤ 0`, and asymptotic decay as `θ → -∞`
   (`tendsto_integratedState_atBot`).
2. **Semilinear abstract differential equation equivalence**: Linear differentiation operator
   `abstractGenOp` and nonlinear renewal feedback operator `abstractNonlinOp` on
   `AC((-∞, 0], ℝ)`, equivalence between the generational renewal equation
   (`IsRenewalSolution β K b`) and the abstract differential equation along integrated histories
   `integratedHistory b t` (`hasDerivAt_integratedState_iff_isRenewalSolution`), and exact
   equilibrium correspondence on linear histories `linearHistory xStar`
   (`abstractODE_linearHistory_eq_zero_iff`).
3. **Weighted Lagrange collocation and exact equilibrium preservation**: Augmented collocation
   nodes `collocationNodeExt θ` (`θ_d < ⋯ < θ₁ < θ₀ = 0`), weighted Lagrange interpolant
   `weightedInterpPoly θ ρ V` vanishing at `0` and interpolating `V_m` at `θ_m`, weighted
   differentiation matrix `collocationDiffMatrix θ ρ`, quadrature-discretized nonlinear operator
   `collocationNonlinOp`, and exact preservation of renewal equilibria on the discrete system
   (`collocation_equilibrium_iff`).
4. **Section 4 parameter and rounding threshold identities**: Collocation scaling rate
   `pseudospectralScale j τ = 2 * j / τ` and the Section 4.3 rounding contrast at `j = 8.32`
   across the Hopf threshold `j* = 8.31`, where half-up Erlang rounding yields `[8.32] = 8 < 8.31`
   while the two-rate hypoexponential approximation uses `twoRateCount 8.32 = 9 > 8.31` and
   preserves the first two moments of the underlying gamma distribution.

## Main declarations

* `Papers.arxiv_2511_09196.expWeight`, `Papers.arxiv_2511_09196.HasExpWeightedL1`,
  `Papers.arxiv_2511_09196.expWeightedL1Norm`, `Papers.arxiv_2511_09196.integratedState`,
  `Papers.arxiv_2511_09196.abs_integratedState_le`,
  `Papers.arxiv_2511_09196.tendsto_integratedState_atBot`
* `Papers.arxiv_2511_09196.abstractGenOp`, `Papers.arxiv_2511_09196.abstractNonlinOp`,
  `Papers.arxiv_2511_09196.integratedHistory`,
  `Papers.arxiv_2511_09196.hasDerivAt_integratedState_of_isRenewalSolution`,
  `Papers.arxiv_2511_09196.hasDerivAt_integratedState_iff_isRenewalSolution`,
  `Papers.arxiv_2511_09196.linearHistory`,
  `Papers.arxiv_2511_09196.abstractODE_linearHistory_eq_zero_iff`
* `Papers.arxiv_2511_09196.collocationNodeExt`, `Papers.arxiv_2511_09196.weightedInterpPoly`,
  `Papers.arxiv_2511_09196.eval_weightedInterpPoly_zero`,
  `Papers.arxiv_2511_09196.expWeight_mul_eval_weightedInterpPoly`,
  `Papers.arxiv_2511_09196.collocationDiffMatrix`,
  `Papers.arxiv_2511_09196.collocationDiffMatrix_mulVec`,
  `Papers.arxiv_2511_09196.collocationNonlinOp`,
  `Papers.arxiv_2511_09196.collocationEquilibriumVec`,
  `Papers.arxiv_2511_09196.weightedInterpPoly_collocationEquilibriumVec`,
  `Papers.arxiv_2511_09196.collocation_equilibrium_iff`
* `Papers.arxiv_2511_09196.pseudospectralScale`,
  `Papers.arxiv_2511_09196.roundHalfUp_eight_point_three_two_lt_hopf`,
  `Papers.arxiv_2511_09196.twoRateCount_eight_point_three_two`,
  `Papers.arxiv_2511_09196.twoRate_eight_point_three_two_moments`

## Source correspondence

* `main.tex`, Section 3.3 (lines 437–455): `expWeight`,
  `HasExpWeightedL1`, `expWeightedL1Norm`, `integratedState`, `integratedState_zero`,
  `abs_integratedState_le`, `tendsto_integratedState_atBot`.
* `main.tex`, Section 3.3, `\label{Eq:ADE}` and `\label{F}`
  (lines 456–468): `abstractGenOp`, `abstractNonlinOp`, `integratedHistory`,
  `hasDerivAt_integratedState_of_isRenewalSolution`,
  `hasDerivAt_integratedState_iff_isRenewalSolution`, `linearHistory`,
  `abstractODE_linearHistory_eq_zero_iff`.
* `main.tex`, Section 3.3 (lines 470–492): `collocationNodeExt`,
  `weightedInterpPoly`, `eval_weightedInterpPoly_zero`,
  `expWeight_mul_eval_weightedInterpPoly`, `collocationDiffMatrix`, `collocationDiffMatrix_mulVec`,
  `collocationNonlinOp`, `collocationEquilibriumVec`,
  `weightedInterpPoly_collocationEquilibriumVec`, `collocation_equilibrium_iff`.
* `main.tex`, Section 4 and Sections 4.1–4.3 (lines 497–561):
  `pseudospectralScale`, `pseudospectralScale_pos`, `roundHalfUp_eight_point_three_two`,
  `roundHalfUp_eight_point_three_two_lt_hopf`, `twoRateCount_eight_point_three_two`,
  `twoRate_eight_point_three_two_moments`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2511_09196

/-! ### 1. Exponentially weighted space `L¹_ρ((-∞, 0], ℝ)` and integrated state -/

/-- Exponential weight function `w(θ) = exp (ρ * θ)` on `(-∞, 0]`. -/
def expWeight (ρ θ : ℝ) : ℝ :=
  Real.exp (ρ * θ)

/-- Unfolding identity for `expWeight`. -/
theorem expWeight_def (ρ θ : ℝ) : expWeight ρ θ = Real.exp (ρ * θ) :=
  (rfl)

@[simp, grind =]
theorem expWeight_zero_right (ρ : ℝ) : expWeight ρ 0 = 1 := by
  simp [expWeight]

@[simp, grind =]
theorem expWeight_zero_left (θ : ℝ) : expWeight 0 θ = 1 := by
  simp [expWeight]

/-- Positivity of the exponential weight `expWeight ρ θ`. -/
theorem expWeight_pos (ρ θ : ℝ) : 0 < expWeight ρ θ :=
  Real.exp_pos (ρ * θ)

/-- Nonvanishing of the exponential weight `expWeight ρ θ`. -/
theorem expWeight_ne_zero (ρ θ : ℝ) : expWeight ρ θ ≠ 0 :=
  (expWeight_pos ρ θ).ne'

/-- Multiplicative addition identity for `expWeight`. -/
theorem expWeight_add (ρ θ₁ θ₂ : ℝ) :
    expWeight ρ (θ₁ + θ₂) = expWeight ρ θ₁ * expWeight ρ θ₂ := by
  rw [expWeight_def, expWeight_def, expWeight_def, mul_add, Real.exp_add]

/-- Multiplicative subtraction identity for `expWeight`. -/
theorem expWeight_sub (ρ θ₁ θ₂ : ℝ) :
    expWeight ρ (θ₁ - θ₂) = expWeight ρ θ₁ / expWeight ρ θ₂ := by
  rw [expWeight_def, expWeight_def, expWeight_def, mul_sub, Real.exp_sub]

/-- Monotonicity of `expWeight ρ` for nonnegative weight rate `ρ`. -/
theorem expWeight_le_expWeight_of_le {ρ θ₁ θ₂ : ℝ} (hρ : 0 ≤ ρ) (hθ : θ₁ ≤ θ₂) :
    expWeight ρ θ₁ ≤ expWeight ρ θ₂ :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ hρ)

/-- Membership predicate `f ∈ L¹_ρ((-∞, 0], ℝ)` asserting integrability of `s ↦ f s * exp (ρ s)`
on `(-∞, 0]`. -/
def HasExpWeightedL1 (ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun s ↦ f s * expWeight ρ s) (Iic 0)

/-- Unfolding identity for `HasExpWeightedL1`. -/
theorem hasExpWeightedL1_def (ρ : ℝ) (f : ℝ → ℝ) :
    HasExpWeightedL1 ρ f = IntegrableOn (fun s ↦ f s * expWeight ρ s) (Iic 0) :=
  (rfl)

@[simp, grind =]
theorem hasExpWeightedL1_iff {ρ : ℝ} {f : ℝ → ℝ} :
    HasExpWeightedL1 ρ f ↔ IntegrableOn (fun s ↦ f s * expWeight ρ s) (Iic 0) :=
  Iff.rfl

private lemma HasExpWeightedL1.integrableOn_abs_mul {ρ : ℝ} {f : ℝ → ℝ}
    (hf : HasExpWeightedL1 ρ f) :
    IntegrableOn (fun s ↦ |f s| * expWeight ρ s) (Iic 0) := by
  have hnorm : IntegrableOn (fun s ↦ ‖f s * expWeight ρ s‖) (Iic 0) := hf.norm
  have heq : (fun s ↦ ‖f s * expWeight ρ s‖) = fun s ↦ |f s| * expWeight ρ s := by
    ext s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expWeight_pos ρ s)]
  rwa [heq] at hnorm

/-- Exponentially weighted `L¹_ρ` seminorm `∫ s in (-∞, 0], |f(s)| exp(ρ s) ds`. -/
def expWeightedL1Norm (ρ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in Iic 0, |f s| * expWeight ρ s

/-- Unfolding identity for `expWeightedL1Norm`. -/
theorem expWeightedL1Norm_def (ρ : ℝ) (f : ℝ → ℝ) :
    expWeightedL1Norm ρ f = ∫ s in Iic 0, |f s| * expWeight ρ s :=
  (rfl)

/-- Nonnegativity of `expWeightedL1Norm ρ f`. -/
theorem expWeightedL1Norm_nonneg (ρ : ℝ) (f : ℝ → ℝ) : 0 ≤ expWeightedL1Norm ρ f :=
  setIntegral_nonneg measurableSet_Iic fun s _ ↦
    mul_nonneg (abs_nonneg (f s)) (expWeight_pos ρ s).le

/-- Integrated history state `v(θ) = exp (ρ * θ) * ∫₀^θ u(s) ds` mapping `L¹_ρ((-∞, 0], ℝ)` into
absolutely continuous functions on `(-∞, 0]`. -/
def integratedState (ρ : ℝ) (u : ℝ → ℝ) (θ : ℝ) : ℝ :=
  expWeight ρ θ * ∫ s in (0 : ℝ)..θ, u s

/-- Unfolding identity for `integratedState`. -/
theorem integratedState_def (ρ : ℝ) (u : ℝ → ℝ) (θ : ℝ) :
    integratedState ρ u θ = expWeight ρ θ * ∫ s in (0 : ℝ)..θ, u s :=
  (rfl)

@[simp, grind =]
theorem integratedState_zero (ρ : ℝ) (u : ℝ → ℝ) : integratedState ρ u 0 = 0 := by
  simp [integratedState]

private lemma integrableOn_abs_Ioc_of_hasExpWeightedL1 {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : HasExpWeightedL1 ρ u) {a b : ℝ} (hb : b ≤ 0) :
    IntegrableOn (fun s ↦ |u s|) (Ioc a b) := by
  have hint_weighted : IntegrableOn (fun s ↦ |u s| * expWeight ρ s) (Ioc a b) :=
    hu.integrableOn_abs_mul.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb))
  have hmeas_abs : AEStronglyMeasurable (fun s ↦ |u s|) (volume.restrict (Ioc a b)) := by
    have heq : (fun s ↦ (|u s| * expWeight ρ s) * (expWeight ρ s)⁻¹) = fun s ↦ |u s| := by
      ext s; exact mul_inv_cancel_right₀ (expWeight_ne_zero ρ s) (|u s|)
    rw [← heq]
    exact hint_weighted.aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).inv₀
        (fun s ↦ expWeight_ne_zero ρ s)).aestronglyMeasurable
  refine (hint_weighted.mul_const (expWeight ρ (-a))).mono' hmeas_abs ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hw_le : expWeight ρ a ≤ expWeight ρ s := expWeight_le_expWeight_of_le hρ.le hs.1.le
  have hinv : expWeight ρ (-a) = (expWeight ρ a)⁻¹ := by
    rw [expWeight_def, expWeight_def, mul_neg, Real.exp_neg]
  rw [Real.norm_of_nonneg (abs_nonneg (u s)), hinv]
  conv_lhs => rw [← mul_inv_cancel_right₀ (expWeight_ne_zero ρ a) (|u s|)]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw_le (inv_nonneg.mpr (expWeight_pos ρ a).le)) (abs_nonneg (u s))

private lemma expWeight_mul_setIntegral_abs_le {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : HasExpWeightedL1 ρ u) {a b : ℝ} (hb : b ≤ 0) :
    expWeight ρ a * ∫ s in Ioc a b, |u s| ≤ ∫ s in Ioc a b, |u s| * expWeight ρ s := by
  have hint_weighted : IntegrableOn (fun s ↦ |u s| * expWeight ρ s) (Ioc a b) :=
    hu.integrableOn_abs_mul.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hb))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_abs_Ioc_of_hasExpWeightedL1 hρ hu hb).const_mul _)
    hint_weighted measurableSet_Ioc fun s hs ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (expWeight_le_expWeight_of_le hρ.le hs.1.le) (abs_nonneg (u s))

private lemma expWeight_mul_setIntegral_abs_le_Iic {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : HasExpWeightedL1 ρ u) {a b : ℝ} (hb : b ≤ 0) :
    expWeight ρ a * ∫ s in Ioc a b, |u s| ≤ ∫ s in Iic b, |u s| * expWeight ρ s :=
  (expWeight_mul_setIntegral_abs_le hρ hu hb).trans <|
    setIntegral_mono_set (hu.integrableOn_abs_mul.mono_set (Iic_subset_Iic.mpr hb))
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (abs_nonneg (u s)) (expWeight_pos ρ s).le)
      (Filter.Eventually.of_forall Ioc_subset_Iic_self)

private lemma abs_integratedState_le_expWeight_mul_setIntegral_abs (ρ : ℝ) (u : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ≤ 0) :
    |integratedState ρ u θ| ≤ expWeight ρ θ * ∫ s in Ioc θ 0, |u s| := by
  calc |integratedState ρ u θ|
      = expWeight ρ θ * |∫ s in (0 : ℝ)..θ, u s| := by
        rw [integratedState_def, abs_mul, abs_of_pos (expWeight_pos ρ θ)]
    _ = expWeight ρ θ * |∫ s in θ..(0 : ℝ), u s| := by
        rw [intervalIntegral.integral_symm 0 θ, abs_neg]
    _ ≤ expWeight ρ θ * ∫ s in θ..(0 : ℝ), |u s| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hθ)
          (expWeight_pos ρ θ).le
    _ = expWeight ρ θ * ∫ s in Ioc θ 0, |u s| := by
        rw [intervalIntegral.integral_of_le hθ]

/-- Pointwise bound `|integratedState ρ u θ| ≤ ∫ s in (θ, 0], |u(s)| exp(ρ s) ds` for `0 < ρ`,
`u ∈ L¹_ρ((-∞, 0], ℝ)`, and `θ ≤ 0`. -/
theorem abs_integratedState_le {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ} (hu : HasExpWeightedL1 ρ u)
    {θ : ℝ} (hθ : θ ≤ 0) :
    |integratedState ρ u θ| ≤ ∫ s in Ioc θ 0, |u s| * expWeight ρ s :=
  (abs_integratedState_le_expWeight_mul_setIntegral_abs ρ u hθ).trans
    (expWeight_mul_setIntegral_abs_le hρ hu le_rfl)

/-- Asymptotic decay `integratedState ρ u θ → 0` as `θ → -∞` whenever `0 < ρ` and
`u ∈ L¹_ρ((-∞, 0], ℝ)`. -/
theorem tendsto_integratedState_atBot {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : HasExpWeightedL1 ρ u) :
    Filter.Tendsto (integratedState ρ u) Filter.atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ |u s| * expWeight ρ s
  let F : ℝ → ℝ → ℝ := fun θ s ↦ (Iic (θ / 2)).indicator g s
  have hg_int : Integrable g (volume.restrict (Iic 0)) := hu.integrableOn_abs_mul
  have hF_meas : ∀ θ : ℝ, AEStronglyMeasurable (F θ) (volume.restrict (Iic 0)) := fun θ ↦
    hg_int.aestronglyMeasurable.indicator measurableSet_Iic
  have hF_bound : ∀ θ : ℝ, ∀ᵐ s ∂volume.restrict (Iic 0), ‖F θ s‖ ≤ g s := fun θ ↦
    Filter.Eventually.of_forall fun s ↦ by
      have hg0 : 0 ≤ g s := mul_nonneg (abs_nonneg (u s)) (expWeight_pos ρ s).le
      by_cases hs : s ∈ Iic (θ / 2)
      · simp [F, hs, Real.norm_of_nonneg hg0]
      · simp [F, hs, hg0]
  have hF_lim : ∀ᵐ s ∂volume.restrict (Iic 0),
      Filter.Tendsto (fun θ ↦ F θ s) Filter.atBot (𝓝 0) :=
    Filter.Eventually.of_forall fun s ↦ tendsto_nhds_of_eventually_eq <| by
      filter_upwards [Iio_mem_atBot (2 * s)] with θ hθ
      have hθlt : θ < 2 * s := hθ
      have hnot : s ∉ Iic (θ / 2) := fun hs ↦ by
        have hle : s ≤ θ / 2 := hs
        linarith
      simp [F, hnot]
  have hdom : Filter.Tendsto (fun θ ↦ ∫ s in Iic (0 : ℝ), F θ s) Filter.atBot
      (𝓝 (∫ _ in Iic (0 : ℝ), (0 : ℝ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      g (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_bound) hg_int hF_lim
  rw [integral_zero] at hdom
  have htail2 : Filter.Tendsto (fun θ ↦ expWeight ρ (θ / 2) * expWeightedL1Norm ρ u)
      Filter.atBot (𝓝 0) := by
    have hhalf : Filter.Tendsto (fun θ : ℝ ↦ θ / 2) Filter.atBot Filter.atBot := by
      simpa only [div_eq_mul_inv, id_eq] using
        Filter.Tendsto.atBot_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun θ ↦ expWeight ρ (θ / 2)) Filter.atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hhalf.const_mul_atBot hρ)
    simpa only [zero_mul] using hexp.mul_const (expWeightedL1Norm ρ u)
  have hsum_lim : Filter.Tendsto
      (fun θ ↦ (∫ s in Iic (0 : ℝ), F θ s) + expWeight ρ (θ / 2) * expWeightedL1Norm ρ u)
      Filter.atBot (𝓝 0) := by
    simpa only [add_zero] using hdom.add htail2
  have hnorm : Filter.Tendsto (fun θ ↦ |integratedState ρ u θ|) Filter.atBot (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun θ ↦ abs_nonneg _) ?_ hsum_lim
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with θ hθ
    have hθ0 : θ ≤ 0 := hθ
    have hθ_half1 : θ ≤ θ / 2 := by linarith
    have hθ_half2 : θ / 2 ≤ 0 := by linarith
    have hint_abs := integrableOn_abs_Ioc_of_hasExpWeightedL1 hρ hu (a := θ) (le_refl (0 : ℝ))
    have hdisj : Disjoint (Ioc θ (θ / 2)) (Ioc (θ / 2) 0) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
    have hsplit : ∫ s in Ioc θ 0, |u s| =
        (∫ s in Ioc θ (θ / 2), |u s|) + ∫ s in Ioc (θ / 2) 0, |u s| := by
      rw [← Ioc_union_Ioc_eq_Ioc hθ_half1 hθ_half2,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_abs.mono_set (Ioc_subset_Ioc_right hθ_half2))
          (hint_abs.mono_set (Ioc_subset_Ioc_left hθ_half1))]
    have hpart1 : expWeight ρ θ * ∫ s in Ioc θ (θ / 2), |u s| ≤ ∫ s in Iic (0 : ℝ), F θ s := by
      dsimp only [F]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Iic, min_eq_left hθ_half2]
      exact expWeight_mul_setIntegral_abs_le_Iic hρ hu hθ_half2
    have hpart2 : expWeight ρ θ * ∫ s in Ioc (θ / 2) 0, |u s| ≤
        expWeight ρ (θ / 2) * expWeightedL1Norm ρ u := by
      have hw_split : expWeight ρ θ = expWeight ρ (θ / 2) * expWeight ρ (θ / 2) := by
        rw [← expWeight_add, add_halves]
      rw [hw_split, mul_assoc, expWeightedL1Norm_def]
      exact mul_le_mul_of_nonneg_left (expWeight_mul_setIntegral_abs_le_Iic hρ hu le_rfl)
        (expWeight_pos ρ (θ / 2)).le
    calc |integratedState ρ u θ|
        ≤ expWeight ρ θ * ∫ s in Ioc θ 0, |u s| :=
          abs_integratedState_le_expWeight_mul_setIntegral_abs ρ u hθ0
      _ = (expWeight ρ θ * ∫ s in Ioc θ (θ / 2), |u s|) +
            expWeight ρ θ * ∫ s in Ioc (θ / 2) 0, |u s| := by rw [hsplit, mul_add]
      _ ≤ (∫ s in Iic (0 : ℝ), F θ s) + expWeight ρ (θ / 2) * expWeightedL1Norm ρ u :=
          add_le_add hpart1 hpart2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hnorm

/-! ### 2. Semilinear abstract differential equation and renewal equivalence -/

/-- Linear operator `(A(wϕ))(θ) = exp(ρ θ) ϕ'(θ)` of the abstract differential equation
`\label{Eq:ADE}`. -/
def abstractGenOp (ρ : ℝ) (ϕ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  expWeight ρ θ * deriv ϕ θ

/-- Unfolding identity for `abstractGenOp`. -/
theorem abstractGenOp_def (ρ : ℝ) (ϕ : ℝ → ℝ) (θ : ℝ) :
    abstractGenOp ρ ϕ θ = expWeight ρ θ * deriv ϕ θ :=
  (rfl)

/-- Nonlinear operator `F(wϕ)(θ) = -exp(ρ θ) (1 - ∫₀^∞ ϕ'(-a) ℱ(a) da) ∫₀^∞ β(a) ℱ(a) ϕ'(-a) da`
capturing the generational renewal feedback `\label{F}`. -/
def abstractNonlinOp (β K : ℝ → ℝ) (ρ : ℝ) (ϕ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -expWeight ρ θ *
    ((1 - ∫ a in Ioi 0, deriv ϕ (-a) * survivalProb K a) *
      ∫ a in Ioi 0, effectiveKernel β K a * deriv ϕ (-a))

/-- Unfolding identity for `abstractNonlinOp`. -/
theorem abstractNonlinOp_def (β K : ℝ → ℝ) (ρ : ℝ) (ϕ : ℝ → ℝ) (θ : ℝ) :
    abstractNonlinOp β K ρ ϕ θ =
      -expWeight ρ θ *
        ((1 - ∫ a in Ioi 0, deriv ϕ (-a) * survivalProb K a) *
          ∫ a in Ioi 0, effectiveKernel β K a * deriv ϕ (-a)) :=
  (rfl)

private lemma abstractNonlinOp_eq_neg_expWeight_mul_renewalRHS
    (β K : ℝ → ℝ) (ρ : ℝ) (ϕ : ℝ → ℝ) (θ : ℝ) :
    abstractNonlinOp β K ρ ϕ θ = -expWeight ρ θ * renewalRHS β K (deriv ϕ) 0 := by
  rw [abstractNonlinOp_def, renewalRHS_def]
  simp only [zero_sub]

/-- Integrated history primitive `ϕ_t(θ) = ∫₀^θ b(t + s) ds` vanishing at `θ = 0`. -/
def integratedHistory (b : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..θ, b (t + s)

/-- Unfolding identity for `integratedHistory`. -/
theorem integratedHistory_def (b : ℝ → ℝ) (t θ : ℝ) :
    integratedHistory b t θ = ∫ s in (0 : ℝ)..θ, b (t + s) :=
  (rfl)

@[simp, grind =]
theorem integratedHistory_zero (b : ℝ → ℝ) (t : ℝ) : integratedHistory b t 0 = 0 := by
  simp [integratedHistory]

/-- Spatial derivative `∂_θ ϕ_t(θ) = b(t + θ)` of the integrated history primitive. -/
theorem hasDerivAt_integratedHistory {b : ℝ → ℝ} (hb : Continuous b) (t θ : ℝ) :
    HasDerivAt (integratedHistory b t) (b (t + θ)) θ := by
  have hc : Continuous (fun s ↦ b (t + s)) := hb.comp (continuous_const.add continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (nhds θ)) hc.continuousAt

/-- Pointwise derivative `deriv (integratedHistory b t) θ = b(t + θ)` for continuous `b`. -/
theorem deriv_integratedHistory {b : ℝ → ℝ} (hb : Continuous b) (t θ : ℝ) :
    deriv (integratedHistory b t) θ = b (t + θ) :=
  (hasDerivAt_integratedHistory hb t θ).deriv

private lemma hasDerivAt_integratedState_aux {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (ρ t θ : ℝ) :
    HasDerivAt (fun τ ↦ integratedState ρ (fun s ↦ b (τ + s)) θ)
      (expWeight ρ θ * (b (t + θ) - b t)) t := by
  have hb_add : ∀ c s : ℝ, HasDerivAt (fun u ↦ b (c + u)) (deriv b (c + s)) s := fun c s ↦ by
    simpa only [Function.comp_def, mul_one] using
      ((hb.differentiable one_ne_zero (c + s)).hasDerivAt).comp s ((hasDerivAt_id s).const_add c)
  have hcont : ContDiff ℝ 1 (Function.uncurry fun τ s : ℝ ↦ b (τ + s)) :=
    hb.comp (contDiff_fst.add contDiff_snd)
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun τ s ↦ b (τ + s)) (x₀ := t) (a := (0 : ℝ)) (b := θ) Filter.univ_mem
    hcont.contDiffOn
  have hpt : ∀ s : ℝ, fderiv ℝ (fun x ↦ b (x + s)) t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv b (t + s)) := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ b (x + s)) (deriv b (t + s)) t := by
      simpa only [add_comm] using hb_add s t
    exact hd.hasFDerivAt.fderiv
  have hc_deriv : Continuous (fun s ↦ deriv b (t + s)) :=
    (hb.continuous_deriv le_rfl).comp (continuous_const.add continuous_id)
  have hint_fderiv : IntervalIntegrable (fun s ↦ fderiv ℝ (fun x ↦ b (x + s)) t) volume 0 θ := by
    simp_rw [hpt]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      hc_deriv).intervalIntegrable 0 θ
  have hderiv : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..θ, b (τ + s))
      (∫ s in (0 : ℝ)..θ, deriv b (t + s)) t := by
    have hcomm :=
      ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.apply ℝ ℝ 1) hint_fderiv
    have hval : ∀ s : ℝ,
        (ContinuousLinearMap.apply ℝ ℝ 1) (fderiv ℝ (fun x ↦ b (x + s)) t) = deriv b (t + s) :=
      fun s ↦ by
        rw [hpt s]
        simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, one_smul]
    simp_rw [hval] at hcomm
    exact hfderiv.hasDerivAt.congr_deriv hcomm.symm
  have hftc : ∫ s in (0 : ℝ)..θ, deriv b (t + s) = b (t + θ) - b t := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hb_add t s)
      (hc_deriv.intervalIntegrable 0 θ)
    simpa only [add_zero] using hsub
  rw [hftc] at hderiv
  exact hderiv.const_mul (expWeight ρ θ)

private lemma abstractODE_rhs_integratedHistory (β K : ℝ → ℝ) {b : ℝ → ℝ} (hb : Continuous b)
    (ρ t θ : ℝ) :
    abstractGenOp ρ (integratedHistory b t) θ + abstractNonlinOp β K ρ (integratedHistory b t) θ =
      expWeight ρ θ * (b (t + θ) - renewalRHS β K b t) := by
  have hderiv_fn : deriv (integratedHistory b t) = fun s ↦ b (t + s) :=
    funext (deriv_integratedHistory hb t)
  rw [abstractGenOp_def, abstractNonlinOp_eq_neg_expWeight_mul_renewalRHS, hderiv_fn]
  have hrhs : renewalRHS β K (fun s ↦ b (t + s)) 0 = renewalRHS β K b t := by
    rw [renewalRHS_def, renewalRHS_def]
    simp only [zero_sub, ← sub_eq_add_neg]
  rw [hrhs]
  ring

/-- Any `C¹` solution `b` of the generational renewal equation `\label{Eq:InfectedRenewalEquation}`
satisfies the semilinear abstract differential equation `\label{Eq:ADE}` along its integrated
history `v(t)(θ) = exp(ρ θ) ∫₀^θ b(t + s) ds`. -/
theorem hasDerivAt_integratedState_of_isRenewalSolution {β K b : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (hsol : IsRenewalSolution β K b) (ρ t θ : ℝ) :
    HasDerivAt (fun τ ↦ integratedState ρ (fun s ↦ b (τ + s)) θ)
      (abstractGenOp ρ (integratedHistory b t) θ +
        abstractNonlinOp β K ρ (integratedHistory b t) θ) t := by
  have hd := hasDerivAt_integratedState_aux hb ρ t θ
  have hrhs := abstractODE_rhs_integratedHistory β K hb.continuous ρ t θ
  rw [← isRenewalSolution_iff.mp hsol t] at hrhs
  rwa [← hrhs] at hd

/-- Bidirectional equivalence between the generational renewal equation and the semilinear
abstract differential equation `\label{Eq:ADE}` for `C¹` incidence histories `b`. -/
theorem hasDerivAt_integratedState_iff_isRenewalSolution {β K b : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) (ρ : ℝ) :
    (∀ t θ, HasDerivAt (fun τ ↦ integratedState ρ (fun s ↦ b (τ + s)) θ)
      (abstractGenOp ρ (integratedHistory b t) θ +
        abstractNonlinOp β K ρ (integratedHistory b t) θ) t) ↔
      IsRenewalSolution β K b := by
  refine ⟨fun h ↦ isRenewalSolution_iff.mpr fun t ↦ ?_,
    fun hsol t θ ↦ hasDerivAt_integratedState_of_isRenewalSolution hb hsol ρ t θ⟩
  have heq := (hasDerivAt_integratedState_aux hb ρ t 0).unique (h t 0)
  rw [abstractODE_rhs_integratedHistory β K hb.continuous ρ t 0] at heq
  have hcancel := mul_left_cancel₀ (expWeight_ne_zero ρ 0) heq
  linarith

/-- Linear integrated history `ϕ*(θ) = x* · θ` corresponding to a constant equilibrium incidence
`b(t) ≡ x*`. -/
def linearHistory (xStar θ : ℝ) : ℝ :=
  xStar * θ

/-- Unfolding identity for `linearHistory`. -/
theorem linearHistory_def (xStar θ : ℝ) : linearHistory xStar θ = xStar * θ :=
  (rfl)

@[simp, grind =]
theorem linearHistory_zero (xStar : ℝ) : linearHistory xStar 0 = 0 := by
  simp [linearHistory]

private lemma deriv_linearHistory (xStar : ℝ) : deriv (linearHistory xStar) = fun _ ↦ xStar := by
  ext θ
  have hd : HasDerivAt (linearHistory xStar) xStar θ := by
    change HasDerivAt (fun s ↦ xStar * s) xStar θ
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul xStar
  exact hd.deriv

/-- Exact equilibrium correspondence: `ϕ*(θ) = x* · θ` is a stationary point of the abstract
semilinear differential equation `\label{Eq:ADE}` if and only if `x*` is a constant equilibrium of
the generational renewal equation `\label{Eq:InfectedRenewalEquation}`. -/
theorem abstractODE_linearHistory_eq_zero_iff (β K : ℝ → ℝ) (ρ xStar θ : ℝ) :
    abstractGenOp ρ (linearHistory xStar) θ + abstractNonlinOp β K ρ (linearHistory xStar) θ = 0 ↔
      IsRenewalSolution β K (fun _ ↦ xStar) := by
  rw [abstractGenOp_def, abstractNonlinOp_eq_neg_expWeight_mul_renewalRHS, deriv_linearHistory,
    isRenewalSolution_iff]
  have hconst : ∀ t, renewalRHS β K (fun _ ↦ xStar) t = renewalRHS β K (fun _ ↦ xStar) 0 := by
    intro t
    rw [renewalRHS_def, renewalRHS_def]
  have hfac : expWeight ρ θ * xStar + -expWeight ρ θ * renewalRHS β K (fun _ ↦ xStar) 0 =
      expWeight ρ θ * (xStar - renewalRHS β K (fun _ ↦ xStar) 0) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (expWeight_ne_zero ρ θ)]
  exact ⟨fun h t ↦ (sub_eq_zero.mp h).trans (hconst t).symm, fun h ↦ sub_eq_zero.mpr (h 0)⟩

/-! ### 3. Weighted Lagrange collocation and exact equilibrium preservation -/

/-- Augmented collocation node map extending `θ : Fin d → ℝ` by `θ_0 = 0` at `none`. -/
def collocationNodeExt {d : ℕ} (θ : Fin d → ℝ) : Option (Fin d) → ℝ
  | none => 0
  | some i => θ i

@[simp, grind =]
theorem collocationNodeExt_none {d : ℕ} (θ : Fin d → ℝ) : collocationNodeExt θ none = 0 :=
  (rfl)

@[simp, grind =]
theorem collocationNodeExt_some {d : ℕ} (θ : Fin d → ℝ) (i : Fin d) :
    collocationNodeExt θ (some i) = θ i :=
  (rfl)

/-- Injectivity of `collocationNodeExt θ` when all nodes `θ i` are strictly negative and
distinct. -/
theorem injective_collocationNodeExt {d : ℕ} {θ : Fin d → ℝ}
    (hneg : ∀ i, θ i < 0) (hinj : Function.Injective θ) :
    Function.Injective (collocationNodeExt θ) := by
  rintro (_ | i) (_ | j) hab
  · rfl
  · exact absurd hab.symm (hneg j).ne
  · exact absurd hab (hneg i).ne
  · exact congrArg some (hinj hab)

/-- Lagrange polynomial of degree at most `d` vanishing at `θ_0 = 0` and taking values
`V_n / exp(ρ θ_n)` at the collocation nodes `θ_n` (`n = 1, …, d`). -/
def weightedInterpPoly {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) (V : Fin d → ℝ) : Polynomial ℝ :=
  ∑ n : Fin d,
    Polynomial.C (V n / expWeight ρ (θ n)) *
      Lagrange.basis Finset.univ (collocationNodeExt θ) (some n)

/-- Unfolding identity for `weightedInterpPoly`. -/
theorem weightedInterpPoly_def {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) (V : Fin d → ℝ) :
    weightedInterpPoly θ ρ V =
      ∑ n : Fin d,
        Polynomial.C (V n / expWeight ρ (θ n)) *
          Lagrange.basis Finset.univ (collocationNodeExt θ) (some n) :=
  (rfl)

/-- Exact boundary condition `(weightedInterpPoly θ ρ V).eval 0 = 0` at `θ_0 = 0`. -/
@[simp, grind =]
theorem eval_weightedInterpPoly_zero {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) (V : Fin d → ℝ) :
    (weightedInterpPoly θ ρ V).eval 0 = 0 := by
  have hzero : (0 : ℝ) = collocationNodeExt θ none := rfl
  rw [weightedInterpPoly_def, eval_finsetSum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [eval_mul, eval_C]
  conv_lhs => rw [hzero]
  rw [Lagrange.eval_basis_of_ne (Option.some_ne_none n) (Finset.mem_univ none), mul_zero]

/-- Exact weighted interpolation identity `exp(ρ θ_m) P(θ_m) = V_m` at every collocation node
`θ_m`. -/
theorem expWeight_mul_eval_weightedInterpPoly {d : ℕ} {θ : Fin d → ℝ}
    (hneg : ∀ i, θ i < 0) (hinj : Function.Injective θ) (ρ : ℝ) (V : Fin d → ℝ) (m : Fin d) :
    expWeight ρ (θ m) * (weightedInterpPoly θ ρ V).eval (θ m) = V m := by
  have hsome : θ m = collocationNodeExt θ (some m) := rfl
  have heval : (weightedInterpPoly θ ρ V).eval (θ m) = V m / expWeight ρ (θ m) := by
    rw [weightedInterpPoly_def, eval_finsetSum, Finset.sum_eq_single m]
    · rw [eval_mul, eval_C, hsome,
        Lagrange.eval_basis_self (injective_collocationNodeExt hneg hinj).injOn
          (Finset.mem_univ (some m)), mul_one]
    · intro n _ hnm
      rw [eval_mul, eval_C, hsome,
        Lagrange.eval_basis_of_ne ((Option.some_injective _).ne hnm)
          (Finset.mem_univ (some m)), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [heval, mul_div_cancel₀ (V m) (expWeight_ne_zero ρ (θ m))]

/-- Weighted pseudospectral differentiation matrix `A_d ∈ ℝ^{d × d}` with `(m, n)` entry
`exp(ρ (θ_m - θ_n)) ℓ'_n(θ_m)`. -/
def collocationDiffMatrix {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun m n ↦
    expWeight ρ (θ m - θ n) *
      (Polynomial.derivative (Lagrange.basis Finset.univ (collocationNodeExt θ) (some n))).eval
        (θ m)

/-- Unfolding identity for `collocationDiffMatrix`. -/
theorem collocationDiffMatrix_def {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) :
    collocationDiffMatrix θ ρ =
      Matrix.of fun m n ↦
        expWeight ρ (θ m - θ n) *
          (Polynomial.derivative
            (Lagrange.basis Finset.univ (collocationNodeExt θ) (some n))).eval (θ m) :=
  (rfl)

@[simp, grind =]
theorem collocationDiffMatrix_apply {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) (m n : Fin d) :
    collocationDiffMatrix θ ρ m n =
      expWeight ρ (θ m - θ n) *
        (Polynomial.derivative (Lagrange.basis Finset.univ (collocationNodeExt θ) (some n))).eval
          (θ m) :=
  (rfl)

/-- Action of the weighted differentiation matrix `A_d` on `V ∈ ℝ^d` equals `exp(ρ θ_m) P'(θ_m)`
at every collocation node `θ_m`. -/
theorem collocationDiffMatrix_mulVec {d : ℕ} (θ : Fin d → ℝ) (ρ : ℝ) (V : Fin d → ℝ) (m : Fin d) :
    (collocationDiffMatrix θ ρ).mulVec V m =
      expWeight ρ (θ m) * (Polynomial.derivative (weightedInterpPoly θ ρ V)).eval (θ m) := by
  have hderiv : Polynomial.derivative (weightedInterpPoly θ ρ V) =
      ∑ n : Fin d,
        Polynomial.C (V n / expWeight ρ (θ n)) *
          Polynomial.derivative (Lagrange.basis Finset.univ (collocationNodeExt θ) (some n)) := by
    rw [weightedInterpPoly_def, derivative_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [derivative_C_mul]
  rw [Matrix.mulVec, dotProduct, hderiv, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [collocationDiffMatrix_apply, eval_mul, eval_C, expWeight_sub]
  ring

/-- Quadrature-discretized nonlinear collocation operator `F_d(V)_m` approximating `F(wP)(θ_m)`
using nodes `a_q` and weights `w_q` on `(0, ∞)`. -/
def collocationNonlinOp {d Q : ℕ} (β K : ℝ → ℝ) (θ : Fin d → ℝ) (ρ : ℝ)
    (a_q w_q : Fin Q → ℝ) (V : Fin d → ℝ) (m : Fin d) : ℝ :=
  -expWeight ρ (θ m) *
    ((1 - ∑ q : Fin Q,
        w_q q * (Polynomial.derivative (weightedInterpPoly θ ρ V)).eval (-a_q q) *
          survivalProb K (a_q q)) *
      ∑ q : Fin Q,
        w_q q * effectiveKernel β K (a_q q) *
          (Polynomial.derivative (weightedInterpPoly θ ρ V)).eval (-a_q q))

/-- Unfolding identity for `collocationNonlinOp`. -/
theorem collocationNonlinOp_def {d Q : ℕ} (β K : ℝ → ℝ) (θ : Fin d → ℝ) (ρ : ℝ)
    (a_q w_q : Fin Q → ℝ) (V : Fin d → ℝ) (m : Fin d) :
    collocationNonlinOp β K θ ρ a_q w_q V m =
      -expWeight ρ (θ m) *
        ((1 - ∑ q : Fin Q,
            w_q q * (Polynomial.derivative (weightedInterpPoly θ ρ V)).eval (-a_q q) *
              survivalProb K (a_q q)) *
          ∑ q : Fin Q,
            w_q q * effectiveKernel β K (a_q q) *
              (Polynomial.derivative (weightedInterpPoly θ ρ V)).eval (-a_q q)) :=
  (rfl)

/-- Collocation state vector `V*_m = x* · θ_m · exp(ρ θ_m)` corresponding to a constant equilibrium
incidence `x*`. -/
def collocationEquilibriumVec {d : ℕ} (θ : Fin d → ℝ) (ρ xStar : ℝ) : Fin d → ℝ :=
  fun m ↦ xStar * θ m * expWeight ρ (θ m)

/-- Unfolding identity for `collocationEquilibriumVec`. -/
theorem collocationEquilibriumVec_def {d : ℕ} (θ : Fin d → ℝ) (ρ xStar : ℝ) :
    collocationEquilibriumVec θ ρ xStar = fun m ↦ xStar * θ m * expWeight ρ (θ m) :=
  (rfl)

@[simp, grind =]
theorem collocationEquilibriumVec_apply {d : ℕ} (θ : Fin d → ℝ) (ρ xStar : ℝ) (m : Fin d) :
    collocationEquilibriumVec θ ρ xStar m = xStar * θ m * expWeight ρ (θ m) :=
  (rfl)

/-- The weighted Lagrange interpolant of `collocationEquilibriumVec θ ρ xStar` reproduces the
exact linear polynomial `x* · X` whenever `0 < d` and the collocation nodes are negative and
distinct. -/
theorem weightedInterpPoly_collocationEquilibriumVec {d : ℕ} (hd : 0 < d) {θ : Fin d → ℝ}
    (hneg : ∀ i, θ i < 0) (hinj : Function.Injective θ) (ρ xStar : ℝ) :
    weightedInterpPoly θ ρ (collocationEquilibriumVec θ ρ xStar) =
      Polynomial.C xStar * Polynomial.X := by
  let p : Polynomial ℝ := Polynomial.C xStar * Polynomial.X
  let r : Option (Fin d) → ℝ := fun u ↦ p.eval (collocationNodeExt θ u)
  have hdeg_le : p.degree ≤ (1 : ℕ) :=
    (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
  have hcard : (1 : ℕ) < (Finset.univ : Finset (Option (Fin d))).card := by
    simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
  have hinterp : p = Lagrange.interpolate Finset.univ (collocationNodeExt θ) r :=
    Lagrange.eq_interpolate_of_eval_eq r (injective_collocationNodeExt hneg hinj).injOn
      (lt_of_le_of_lt hdeg_le (WithBot.coe_lt_coe.mpr hcard)) fun _ _ ↦ rfl
  change weightedInterpPoly θ ρ (collocationEquilibriumVec θ ρ xStar) = p
  rw [hinterp, Lagrange.interpolate_apply, Fintype.sum_option]
  have hr0 : r none = 0 := by simp [r, p]
  rw [hr0, map_zero, zero_mul, zero_add, weightedInterpPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [r, p, eval_mul, eval_C, eval_X, collocationNodeExt_some,
    collocationEquilibriumVec_apply,
    mul_div_cancel_right₀ (xStar * θ n) (expWeight_ne_zero ρ (θ n))]

/-- Exact equilibrium preservation of the pseudospectral collocation discretization: when the
quadrature rule integrates `survivalProb K` and `effectiveKernel β K` on `(0, ∞)`,
`collocationEquilibriumVec θ ρ xStar` is an equilibrium of `V' = A_d V + F_d(V)` if and only if
`x*` is a constant equilibrium of the renewal equation. -/
theorem collocation_equilibrium_iff {d Q : ℕ} (hd : 0 < d) (β K : ℝ → ℝ) {θ : Fin d → ℝ}
    (hneg : ∀ i, θ i < 0) (hinj : Function.Injective θ) (ρ : ℝ)
    {a_q w_q : Fin Q → ℝ}
    (hquadS : ∑ q : Fin Q, w_q q * survivalProb K (a_q q) = ∫ a in Ioi 0, survivalProb K a)
    (hquadA : ∑ q : Fin Q, w_q q * effectiveKernel β K (a_q q) =
      ∫ a in Ioi 0, effectiveKernel β K a)
    (xStar : ℝ) :
    (collocationDiffMatrix θ ρ).mulVec (collocationEquilibriumVec θ ρ xStar) +
        collocationNonlinOp β K θ ρ a_q w_q (collocationEquilibriumVec θ ρ xStar) = 0 ↔
      IsRenewalSolution β K (fun _ ↦ xStar) := by
  set VStar : Fin d → ℝ := collocationEquilibriumVec θ ρ xStar
  have hderiv : Polynomial.derivative (weightedInterpPoly θ ρ VStar) = Polynomial.C xStar := by
    rw [weightedInterpPoly_collocationEquilibriumVec hd hneg hinj ρ xStar, derivative_C_mul_X]
  have hq1 : ∑ q : Fin Q,
      w_q q * (Polynomial.derivative (weightedInterpPoly θ ρ VStar)).eval (-a_q q) *
        survivalProb K (a_q q) = ∫ a in Ioi 0, xStar * survivalProb K a := by
    simp_rw [hderiv, eval_C]
    have hsum : ∑ q : Fin Q, w_q q * xStar * survivalProb K (a_q q) =
        xStar * ∑ q : Fin Q, w_q q * survivalProb K (a_q q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum, hquadS, ← integral_const_mul]
  have hq2 : ∑ q : Fin Q,
      w_q q * effectiveKernel β K (a_q q) *
        (Polynomial.derivative (weightedInterpPoly θ ρ VStar)).eval (-a_q q) =
      ∫ a in Ioi 0, effectiveKernel β K a * xStar := by
    simp_rw [hderiv, eval_C, ← Finset.sum_mul, hquadA, ← integral_mul_const]
  have hcomp : ∀ m : Fin d,
      ((collocationDiffMatrix θ ρ).mulVec VStar + collocationNonlinOp β K θ ρ a_q w_q VStar) m =
        expWeight ρ (θ m) * (xStar - renewalRHS β K (fun _ ↦ xStar) 0) := by
    intro m
    rw [Pi.add_apply, collocationDiffMatrix_mulVec, hderiv, eval_C, collocationNonlinOp_def,
      hq1, hq2, ← renewalRHS_def β K (fun _ ↦ xStar) 0]
    ring
  rw [funext_iff, isRenewalSolution_iff]
  have hconst : ∀ t, renewalRHS β K (fun _ ↦ xStar) t = renewalRHS β K (fun _ ↦ xStar) 0 :=
    fun t ↦ by rw [renewalRHS_def, renewalRHS_def]
  refine ⟨fun h t ↦ ?_, fun h m ↦ by rw [hcomp m, ← h 0, sub_self, mul_zero, Pi.zero_apply]⟩
  have hm0 := hcomp ⟨0, hd⟩
  rw [h ⟨0, hd⟩, Pi.zero_apply] at hm0
  have hsub := mul_left_cancel₀ (expWeight_ne_zero ρ (θ ⟨0, hd⟩)) (hm0.symm.trans (mul_zero _).symm)
  exact (sub_eq_zero.mp hsub).trans (hconst t).symm

/-! ### 4. Section 4 parameter scaling and rounding bifurcation contrast -/

/-- Exponential collocation weight parameter `ρ = 2 * j / τ` used in Section 4 for gamma
duration distributions with shape `j` and mean `τ`. -/
def pseudospectralScale (j τ : ℝ) : ℝ :=
  2 * j / τ

/-- Unfolding identity for `pseudospectralScale`. -/
theorem pseudospectralScale_def (j τ : ℝ) : pseudospectralScale j τ = 2 * j / τ :=
  (rfl)

/-- Positivity of `pseudospectralScale j τ` for positive shape `j` and mean `τ`. -/
theorem pseudospectralScale_pos {j τ : ℝ} (hj : 0 < j) (hτ : 0 < τ) :
    0 < pseudospectralScale j τ :=
  div_pos (mul_pos zero_lt_two hj) hτ

/-- Half-up Erlang rounding of `j = 8.32` yields `roundHalfUp 8.32 = 8`. -/
@[simp, grind =]
theorem roundHalfUp_eight_point_three_two : roundHalfUp (8.32 : ℝ) = 8 := by
  rw [roundHalfUp_def, Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- At `j = 8.32` above the supercritical Hopf bifurcation threshold `j* = 8.31`, half-up Erlang
rounding drops the effective shape parameter strictly below `8.31`. -/
theorem roundHalfUp_eight_point_three_two_lt_hopf :
    (roundHalfUp (8.32 : ℝ) : ℝ) < 8.31 := by
  rw [roundHalfUp_eight_point_three_two]; norm_num

/-- Two-rate hypoexponential stage count at `j = 8.32` equals `twoRateCount 8.32 = 9`. -/
@[simp, grind =]
theorem twoRateCount_eight_point_three_two : twoRateCount (8.32 : ℝ) = 9 := by
  have hceil : ⌈(8.32 : ℝ)⌉₊ = 9 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [twoRateCount_def, hceil]; norm_num

/-- At the Section 4.3 spurious-bistability benchmark `j = 8.32 > j* = 8.31` and `τ = 5`, the
two-rate hypoexponential approximation uses `9 > 8.31` stages and matches both the mean `5` and
variance `5 ^ 2 / 8.32` of the underlying gamma distribution. -/
theorem twoRate_eight_point_three_two_moments :
    8.31 < (twoRateCount (8.32 : ℝ) : ℝ) ∧
      ∫ x, x ∂twoRateHypoMeasure (8.32 : ℝ) 5 = 5 ∧
      ProbabilityTheory.variance id (twoRateHypoMeasure (8.32 : ℝ) 5) = 5 ^ 2 / 8.32 :=
  ⟨by rw [twoRateCount_eight_point_three_two]; norm_num,
    integral_id_twoRateHypoMeasure (by norm_num) (by norm_num),
    variance_id_twoRateHypoMeasure (by norm_num) (by norm_num)⟩

end Papers.arxiv_2511_09196
