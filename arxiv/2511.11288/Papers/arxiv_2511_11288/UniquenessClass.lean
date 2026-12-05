module

/-
Source paper attribution (adapted work):
Ruslan R. Boyko, "On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context
of Option Pricing in the Heston Model", arXiv:2511.11288 (v1), https://arxiv.org/abs/2511.11288.
Copyright (c) 2025 Ruslan R. Boyko, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see Section 5
of CC BY 4.0 for the disclaimer of warranties). This Lean 4 file is an AI-generated formalization
adapted from the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2511_11288.LogSpotReduction
public import Papers.arxiv_2511_11288.PowerDegenerateRegimes
public import PaperLib.Analysis.PDE.DegenerateParabolic.TacklindUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Near-Zero Volatility Uniqueness Classes, Main Heston Theorem, and Sharpness

This module formalizes Subsection 3.4 (the Main Theorem) and Conclusion item 1 of
Ruslan R. Boyko, *On Non-Uniqueness of Solutions to Degenerate Parabolic Equations in the Context
of Option Pricing in the Heston Model* (`arXiv:2511.11288v1`):

* **Near-zero volatility growth classes**:
  `HasSubVolRpowGrowthOn V T γ` (`o(v^{-γ})` as `v → 0⁺`) and
  `HasSubReciprocalVolGrowthOn V T` (`o(1 / v)` as `v → 0⁺`).
* **Main Theorem (`\label{S3}`, lines 299–301, and Conclusion item 1, line 308)**:
  * `hlw_option_price_uniqueness`: classical solutions to the HLW pricing problem `\eqref{eq:H1}`,
    `\eqref{eq:Heston_fund_cond}` (`σ ≠ 0`, `0 ≤ r`) are unique in the intersection of
    `HasHestonTacklindGrowthOn · T h` and `HasSubReciprocalVolGrowthOn · T` (`o(1 / v)` as
    `v → 0⁺`).
  * `heston_feller_subreciprocal_counterexample`: refutes the paper's claim that `o(1 / v)`
    suffices for general Heston `\eqref{eq:Heston_fund}` under the Feller condition
    `\eqref{Feller}` (`σ² / 2 ≤ κ θ`, lines 125–127) via the explicit non-zero bubble
    `fellerThreeQuarterBubble` at `(r, q, κ, θ, σ, ρ, lam, T) = (0, 0, 1, 3/4, 1, 0, 0, 1)`.
  * `heston_option_price_uniqueness_of_sq_le` and
    `heston_feller_option_price_uniqueness_of_rpow`: sharp repairs for general Heston under
    `σ² ≤ κ θ` with `o(1 / v)` (`γ = 1`), and under strict Feller `σ² / 2 < κ θ` with
    `HasSubVolRpowGrowthOn · T γ` (`o(v^{-γ})`) for `0 < γ ≤ 2 κ θ / σ² - 1`.
  * `heston_main_theorem_nonvacuity`: joint inhabitation of all hypotheses on a non-degenerate
    Heston tuple using `V₁(S, v, t) = exp(-r (T - t))`, contrasted with `V₁ + hlwThreeDimBubble`.

## Main declarations

* `Papers.arxiv_2511_11288.HasSubVolRpowGrowthOn`,
  `Papers.arxiv_2511_11288.HasSubReciprocalVolGrowthOn`: near-zero volatility growth classes
  `o(v^{-γ})` and `o(1 / v)`.
* `Papers.arxiv_2511_11288.hlw_option_price_uniqueness`: Main Theorem for HLW.
* `Papers.arxiv_2511_11288.heston_option_price_uniqueness_of_sq_le`,
  `Papers.arxiv_2511_11288.heston_feller_option_price_uniqueness_of_rpow`: sharp general-Heston
  repairs.
* `Papers.arxiv_2511_11288.fellerThreeQuarterBubble`,
  `Papers.arxiv_2511_11288.heston_feller_subreciprocal_counterexample`: explicit
  counterexample and refutation of `o(1 / v)` uniqueness under Feller `σ² / 2 ≤ κ θ < σ²`.
* `Papers.arxiv_2511_11288.heston_main_theorem_nonvacuity`: joint non-vacuity and sharpness
  witness.

## Source correspondence

* Subsection 3.4, Main Theorem `\label{S3}` & Conclusion item 1 (lines 294–302, 308) —
  `HasSubVolRpowGrowthOn`, `HasSubReciprocalVolGrowthOn`, `hlw_option_price_uniqueness`,
  `heston_feller_subreciprocal_counterexample`, `heston_option_price_uniqueness_of_sq_le`,
  `heston_feller_option_price_uniqueness_of_rpow`, `heston_main_theorem_nonvacuity`.

## Formalization Notes

* Subsection 3.4, Theorem `\label{S3}` (lines 299–301) and Conclusion item 1 (line 308): the
  stated `o(1 / v)` uniqueness theorem holds verbatim for the HLW equation `\eqref{eq:H1}`
  (`hlw_option_price_uniqueness`, where `κ θ = σ² > σ² / 2`), whereas extending `o(1 / v)`
  to general Heston `\eqref{eq:Heston_fund}` under the Feller condition `\eqref{Feller}`
  (`σ² / 2 ≤ κ θ`, lines 125–127) fails when `σ² / 2 ≤ κ θ < σ²`
  (`heston_feller_subreciprocal_counterexample`); sharp sufficient conditions are `σ² ≤ κ θ` for
  `o(1 / v)` (`heston_option_price_uniqueness_of_sq_le`) or `o(v^{-γ})` with
  `0 < γ ≤ 2 κ θ / σ² - 1` under strict Feller (`heston_feller_option_price_uniqueness_of_rpow`).
-/

public section

noncomputable section

open Filter Set Real Matrix PaperLib.DegenerateParabolic
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2511_11288

/-! ### Near-Zero Volatility Class `o(v^{-γ})`, Uniqueness, and Counterexample -/

section MainUniquenessTheorem

/-- Uniform near-zero volatility growth class `o(v^{-γ})` as `v → 0⁺`: for every `η > 0`, there
exists `δ > 0` such that `v ^ γ * |V(S, v, t)| ≤ η` for all `t ∈ [0, T]`, `S > 0`, and
`0 < v < δ`. -/
def HasSubVolRpowGrowthOn (V : ℝ → ℝ → ℝ → ℝ) (T γ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃S⦄, 0 < S →
    ∀ ⦃v⦄, 0 < v → v < δ → v ^ γ * |V S v t| ≤ η

/-- Near-zero volatility growth class `o(1 / v)` as `v → 0⁺`: `HasSubVolRpowGrowthOn V T 1`. -/
def HasSubReciprocalVolGrowthOn (V : ℝ → ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  HasSubVolRpowGrowthOn V T 1

/-- Normal supersolution `Φ(v) = v ^ (-γ)` satisfies `0 ≤ parabolicOp` for the exponentially
time-rescaled Heston log-spot PDE `(r + μ, q + μ, κ, θ, σ, ρ, lam, r + μ)` whenever `0 < γ`,
`(γ + 1) * σ ^ 2 / 2 ≤ κ * θ`, and `γ * max (κ + lam) 0 ≤ r + μ`. -/
private lemma parabolicOp_hestonRescaled_rpow_nonneg
    {r q κ θ σ ρ lam μ γ : ℝ}
    (hγ_pos : 0 < γ)
    (hfeller_γ : (γ + 1) * σ ^ 2 / 2 ≤ κ * θ)
    (hμ_ge : γ * max (κ + lam) 0 ≤ r + μ)
    {τ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hv : 0 < p 1) :
    0 ≤ parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
      (fun _ ↦ hestonLogSpotDrift (r + μ) (q + μ) κ θ lam)
      (fun _ ↦ hestonLogSpotReaction (r + μ))
      (fun _ q' ↦ (q' 1) ^ (-γ)) τ p := by
  let Φ : ℝ → ℝ := fun v ↦ v ^ (-γ)
  have h1_ev : deriv Φ =ᶠ[𝓝 (p 1)] fun v ↦ (-γ) * v ^ (-γ - 1) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    exact (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hw.ne')).deriv
  have hd1 : deriv Φ (p 1) = (-γ) * (p 1) ^ (-γ - 1) :=
    (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hv.ne')).deriv
  have hd2 : deriv (deriv Φ) (p 1) = (-γ) * (-γ - 1) * (p 1) ^ (-γ - 2) := by
    rw [h1_ev.deriv_eq]
    have hpow := (Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl hv.ne')).const_mul (-γ)
    rw [hpow.deriv, show (-γ - 1 - 1 : ℝ) = -γ - 2 by ring]
    ring
  have hΦ_c2 : ContDiffAt ℝ 2 Φ (p 1) :=
    Real.contDiffAt_rpow_const_of_ne (p := -γ) hv.ne'
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun q' ↦ Φ (q' 1)
  have hproj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hU_fderiv_ev : fderiv ℝ U =ᶠ[𝓝 p]
      fun q' ↦ deriv Φ (q' 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    have hopen : {q' : EuclideanSpace ℝ (Fin 2) | 0 < q' 1} ∈ 𝓝 p :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds hv
    filter_upwards [hopen] with q' hq'
    have hd_q' : HasDerivAt Φ (deriv Φ (q' 1)) (q' 1) :=
      (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hq'.ne')).differentiableAt.hasDerivAt
    exact (hd_q'.comp_hasFDerivAt q'
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).fderiv
  have hd_single0 : fderiv ℝ U p (EuclideanSpace.single 0 1) = 0 := by
    rw [hU_fderiv_ev.eq_of_nhds, smul_apply, smul_eq_mul]
    simp
  have hd_single1 : fderiv ℝ U p (EuclideanSpace.single 1 1) = deriv Φ (p 1) := by
    rw [hU_fderiv_ev.eq_of_nhds, smul_apply, smul_eq_mul]
    simp
  have hd2_Φ : HasDerivAt (deriv Φ) (deriv (deriv Φ) (p 1)) (p 1) :=
    ((hΦ_c2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hU_hess : fderiv ℝ (fderiv ℝ U) p =
      (deriv (deriv Φ) (p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    have hclm :=
      (hd2_Φ.comp_hasFDerivAt p hproj).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    exact hU_fderiv_ev.fderiv_eq.trans hclm.fderiv
  have hd00 : fderiv ℝ (fderiv ℝ U) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := by rw [hU_hess]; simp
  have hd01 : fderiv ℝ (fderiv ℝ U) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 0 := by rw [hU_hess]; simp
  have hd10 : fderiv ℝ (fderiv ℝ U) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) = 0 := by rw [hU_hess]; simp
  have hd11 : fderiv ℝ (fderiv ℝ U) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      deriv (deriv Φ) (p 1) := by rw [hU_hess]; simp
  have hb_exp : hestonLogSpotDrift (r + μ) (q + μ) κ θ lam p =
      ((r + μ) - (q + μ) - p 1 / 2) • EuclideanSpace.single 0 1 +
        (κ * (θ - p 1) - lam * p 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hb_eval : fderiv ℝ U p (hestonLogSpotDrift (r + μ) (q + μ) κ θ lam p) =
      (κ * (θ - p 1) - lam * p 1) * deriv Φ (p 1) := by
    rw [hb_exp, map_add, map_smul, map_smul, hd_single0, hd_single1, smul_eq_mul, smul_eq_mul]
    ring
  have hpow_m1 : p 1 * (p 1) ^ (-γ - 2) = (p 1) ^ (-γ - 1) := by
    rw [← Real.rpow_one_add' hv.le (by linarith : (1 : ℝ) + (-γ - 2) ≠ 0)]
    ring_nf
  have hpow_0 : p 1 * (p 1) ^ (-γ - 1) = (p 1) ^ (-γ) := by
    rw [← Real.rpow_one_add' hv.le (by linarith : (1 : ℝ) + (-γ - 1) ≠ 0)]
    ring_nf
  rw [parabolicOp_def, deriv_const, zero_sub, ellipticParabolicOp_def, Fin.sum_univ_two]
  change -(∑ x : Fin 2, hestonLogSpotMatrix σ ρ p 0 x *
        fderiv ℝ (fderiv ℝ U) p (EuclideanSpace.single 0 1) (EuclideanSpace.single x 1) +
      ∑ x : Fin 2, hestonLogSpotMatrix σ ρ p 1 x *
        fderiv ℝ (fderiv ℝ U) p (EuclideanSpace.single 1 1) (EuclideanSpace.single x 1) +
      fderiv ℝ U p (hestonLogSpotDrift (r + μ) (q + μ) κ θ lam p) +
      hestonLogSpotReaction (r + μ) p * U p) ≥ 0
  simp only [Fin.sum_univ_two, hestonLogSpotMatrix_one_one, hestonLogSpotReaction_apply,
    hd00, hd01, hd10, hd11, hb_eval, mul_zero, add_zero, zero_add]
  dsimp only [U, Φ]
  rw [hd1, hd2]
  have hrhs : -(p 1 * σ ^ 2 / 2 * (-γ * (-γ - 1) * p 1 ^ (-γ - 2)) +
        (κ * (θ - p 1) - lam * p 1) * (-γ * p 1 ^ (-γ - 1)) + -(r + μ) * p 1 ^ (-γ)) =
      γ * (κ * θ - (γ + 1) * σ ^ 2 / 2) * p 1 ^ (-γ - 1) +
        (r + μ - γ * (κ + lam)) * p 1 ^ (-γ) := by
    calc -(p 1 * σ ^ 2 / 2 * (-γ * (-γ - 1) * p 1 ^ (-γ - 2)) +
          (κ * (θ - p 1) - lam * p 1) * (-γ * p 1 ^ (-γ - 1)) + -(r + μ) * p 1 ^ (-γ))
        = -((σ ^ 2 / 2 * (-γ * (-γ - 1))) * (p 1 * p 1 ^ (-γ - 2)) +
            κ * θ * (-γ * p 1 ^ (-γ - 1)) + γ * (κ + lam) * (p 1 * p 1 ^ (-γ - 1)) -
            (r + μ) * p 1 ^ (-γ)) := by ring
      _ = γ * (κ * θ - (γ + 1) * σ ^ 2 / 2) * p 1 ^ (-γ - 1) +
            (r + μ - γ * (κ + lam)) * p 1 ^ (-γ) := by
          rw [hpow_m1, hpow_0]
          ring
  rw [ge_iff_le, hrhs]
  have hterm1 : 0 ≤ γ * (κ * θ - (γ + 1) * σ ^ 2 / 2) * p 1 ^ (-γ - 1) :=
    mul_nonneg (mul_nonneg hγ_pos.le (sub_nonneg.mpr hfeller_γ)) (Real.rpow_nonneg hv.le _)
  have hterm2 : 0 ≤ r + μ - γ * (κ + lam) := by
    have hmax : κ + lam ≤ max (κ + lam) 0 := le_max_left _ _
    nlinarith
  have hterm2' : 0 ≤ (r + μ - γ * (κ + lam)) * p 1 ^ (-γ) :=
    mul_nonneg hterm2 (Real.rpow_nonneg hv.le _)
  linarith

/-- Auxiliary fixed-`μ` uniqueness for rescaled Heston PDEs with `Φ(v) = v ^ (-γ)`. -/
private theorem eq_of_hestonPricingOp_eq_of_rpow_aux
    {r q κ θ σ ρ lam μ γ T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hrμ : 0 ≤ r + μ) (hρ : |ρ| ≤ 1) (hγ_pos : 0 < γ)
    (hfeller_γ : (γ + 1) * σ ^ 2 / 2 ≤ κ * θ)
    (hμ_ge : γ * max (κ + lam) 0 ≤ r + μ)
    (hh : IsTacklindFunction h)
    (hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₁_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t)
    (hV₁_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp (r + μ) (q + μ) κ θ σ ρ lam V₁ S v t = 0)
    (hV₂_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp (r + μ) (q + μ) κ θ σ ρ lam V₂ S v t = 0)
    (hinit : ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T)
    (hV₁_gr : HasHestonTacklindGrowthOn V₁ T h)
    (hV₂_gr : HasHestonTacklindGrowthOn V₂ T h)
    (hV₁_orig : HasSubVolRpowGrowthOn V₁ T γ)
    (hV₂_orig : HasSubVolRpowGrowthOn V₂ T γ) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t := by
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ p ↦ if 0 < p 1 then V₁ (Real.exp (p 0)) (p 1) (T - τ) else 0
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun τ p ↦ if 0 < p 1 then V₂ (Real.exp (p 0)) (p 1) (T - τ) else 0
  let Ca : ℝ := (1 + |σ|) ^ 2 / 2
  let Cb : ℝ := |(r + μ) - (q + μ)| + |κ * θ| + |κ + lam| + 1
  let Φ : ℝ → ℝ := fun v ↦ v ^ (-γ)
  have hu_cont_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) →
      ContinuousOn (Function.uncurry
        (fun τ (p : EuclideanSpace ℝ (Fin 2)) ↦
          if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0))
        (Icc 0 T ×ˢ {p | 0 < p 1}) := by
    intro V hVc
    let emb : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ :=
      fun q' ↦ (Real.exp (q'.2 0), (q'.2 1, T - q'.1))
    have hemb_cont : Continuous emb :=
      (Real.continuous_exp.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd)).prodMk
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd).prodMk
          (continuous_const.sub continuous_fst))
    have hmaps : MapsTo emb (Icc 0 T ×ˢ {p | 0 < p 1}) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) :=
      fun q' hq' ↦ ⟨Real.exp_pos _, hq'.2, ⟨by linarith [hq'.1.2], by linarith [hq'.1.1]⟩⟩
    exact (hVc.comp hemb_cont.continuousOn hmaps).congr fun _ hq' ↦
      ite_eq_left_of_eq_true _ _ (eq_true hq'.2)
  have hu_c2_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ),
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 t) (S, v)) →
      ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄, 0 < p 1 →
        ContDiffAt ℝ 2
          (fun q' ↦ if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - τ) else 0) p := by
    intro V hV_sv τ hτ p hp
    have hτT : T - τ ∈ Ico 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hbase := (hV_sv hτT (Real.exp_pos (p 0)) hp).comp p
      ((Real.contDiff_exp.contDiffAt.comp p
        (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.contDiffAt).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.contDiffAt)
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds hp]
      with q' hq'
    exact ite_eq_left_of_eq_true _ _ (eq_true hq')
  have hu_diff_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ),
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V S v τ) t) →
      ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄, 0 < p 1 →
        DifferentiableAt ℝ
          (fun s ↦ if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - s) else 0) τ := by
    intro V hV_t τ hτ p hp
    have hτT : T - τ ∈ Ico 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hd : DifferentiableAt ℝ (fun s ↦ V (Real.exp (p 0)) (p 1) (T - s)) τ :=
      (hV_t hτT (Real.exp_pos (p 0)) hp).comp τ ((differentiableAt_const T).sub differentiableAt_id)
    simpa [hp] using hd
  have hu_pde_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ),
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 t) (S, v)) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V S v τ) t) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        hestonPricingOp (r + μ) (q + μ) κ θ σ ρ lam V S v t = 0) →
      ∀ ⦃τ⦄, τ ∈ Ioc 0 T → ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄, 0 < p 1 →
        parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
          (fun _ ↦ hestonLogSpotDrift (r + μ) (q + μ) κ θ lam)
          (fun _ ↦ hestonLogSpotReaction (r + μ))
          (fun s q' ↦ if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - s) else 0) τ p = 0 := by
    intro V hV_sv hV_t hV_pde τ hτ p hp
    have hτT : T - τ ∈ Ico 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hbridge := parabolicOp_hestonLogSpot_eq (r + μ) (q + μ) κ θ σ ρ lam T
      (hV_sv hτT (Real.exp_pos (p 0)) hp) (hV_t hτT (Real.exp_pos (p 0)) hp)
    have hV_ev : (fun q' : EuclideanSpace ℝ (Fin 2) ↦
        if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - τ) else 0) =ᶠ[𝓝 p]
        fun q' ↦ V (Real.exp (q' 0)) (q' 1) (T - τ) := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds hp]
        with q' hq'
      exact ite_eq_left_of_eq_true _ _ (eq_true hq')
    have ht_eq : (fun s ↦ if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - s) else 0) =
        fun s ↦ V (Real.exp (p 0)) (p 1) (T - s) :=
      funext fun _ ↦ ite_eq_left_of_eq_true _ _ (eq_true hp)
    have hd1 : fderiv ℝ (fun q' : EuclideanSpace ℝ (Fin 2) ↦
        if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - τ) else 0) p =
        fderiv ℝ (fun q' ↦ V (Real.exp (q' 0)) (q' 1) (T - τ)) p := hV_ev.fderiv_eq
    have hd2 : fderiv ℝ (fderiv ℝ (fun q' : EuclideanSpace ℝ (Fin 2) ↦
        if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - τ) else 0)) p =
        fderiv ℝ (fderiv ℝ (fun q' ↦ V (Real.exp (q' 0)) (q' 1) (T - τ))) p := by
      have hfd_ev : fderiv ℝ (fun q' : EuclideanSpace ℝ (Fin 2) ↦
          if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - τ) else 0) =ᶠ[𝓝 p]
          fderiv ℝ (fun q' ↦ V (Real.exp (q' 0)) (q' 1) (T - τ)) := by
        have hopen : {q' : EuclideanSpace ℝ (Fin 2) | 0 < q' 1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds hp
        filter_upwards [hopen] with q' hq'
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards
          [(isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).mem_nhds hq']
          with z hz
        exact ite_eq_left_of_eq_true _ _ (eq_true hz)
      exact hfd_ev.fderiv_eq
    have hsame : parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
        (fun _ ↦ hestonLogSpotDrift (r + μ) (q + μ) κ θ lam)
        (fun _ ↦ hestonLogSpotReaction (r + μ))
        (fun s q' ↦ if 0 < q' 1 then V (Real.exp (q' 0)) (q' 1) (T - s) else 0) τ p =
        parabolicOp (fun _ ↦ hestonLogSpotMatrix σ ρ)
          (fun _ ↦ hestonLogSpotDrift (r + μ) (q + μ) κ θ lam)
          (fun _ ↦ hestonLogSpotReaction (r + μ))
          (fun s q' ↦ V (Real.exp (q' 0)) (q' 1) (T - s)) τ p := by
      rw [parabolicOp_def, parabolicOp_def, ht_eq, ellipticParabolicOp_def,
        ellipticParabolicOp_def, hd1, hd2, ite_eq_left_of_eq_true _ _ (eq_true hp)]
    rw [hsame, hbridge, hV_pde hτT (Real.exp_pos (p 0)) hp, neg_zero]
  have hu_growth_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ), HasHestonTacklindGrowthOn V T h →
      ∀ ⦃v₀ : ℝ⦄, 0 < v₀ →
        HasLogRadialTacklindGrowth (fun τ (p : EuclideanSpace ℝ (Fin 2)) ↦
          if v₀ ≤ p 1 then (if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0) else 0)
          T h := by
    intro V hV v₀ hv₀
    have heq : (fun τ (p : EuclideanSpace ℝ (Fin 2)) ↦
        if v₀ ≤ p 1 then (if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0) else 0) =
        fun τ p ↦ if v₀ ≤ p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0 := by
      ext τ p; split_ifs with h1 h2
      · rfl
      · exact (h2 (hv₀.trans_le h1)).elim
      · rfl
    rw [heq]
    exact hV.to_hasLogRadialTacklindGrowth_away hh hv₀
  have hu_orig_helper : ∀ (V : ℝ → ℝ → ℝ → ℝ), HasSubVolRpowGrowthOn V T γ →
      ∀ η > 0, ∃ δ > 0, ∀ ⦃τ⦄, τ ∈ Icc 0 T → ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
        0 < p 1 → p 1 < δ →
          |(if 0 < p 1 then V (Real.exp (p 0)) (p 1) (T - τ) else 0)| ≤ η * Φ (p 1) := by
    intro V hV η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := hV η hη
    refine ⟨δ, hδ_pos, fun τ hτ p hp hpδ ↦ ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    have hτT : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hmul := hδ hτT (Real.exp_pos (p 0)) hp hpδ
    have hrpow_pos : 0 < (p 1) ^ γ := Real.rpow_pos_of_pos hp γ
    calc |V (Real.exp (p 0)) (p 1) (T - τ)|
        ≤ η / (p 1) ^ γ := by rw [le_div_iff₀ hrpow_pos, mul_comm]; exact hmul
      _ = η * ((p 1) ^ γ)⁻¹ := div_eq_mul_inv _ _
      _ = η * Φ (p 1) := by dsimp only [Φ]; rw [Real.rpow_neg hp.le]
  have hmain := eq_of_parabolicOp_eq_of_linear_growth_halfspace_away (1 : Fin 2)
    (T := T) (Ca := Ca) (Cb := Cb)
    (a := fun _ ↦ hestonLogSpotMatrix σ ρ)
    (b := fun _ ↦ hestonLogSpotDrift (r + μ) (q + μ) κ θ lam)
    (c := fun _ ↦ hestonLogSpotReaction (r + μ))
    (u₁ := u₁) (u₂ := u₂) (Φ := Φ) (h := h)
    (by positivity) (by positivity) hh
    (fun _ _ p hp ξ ↦ hestonLogSpotMatrix_posSemidef hp.le hρ ξ)
    (fun _ _ p hp i j ↦ hestonLogSpotMatrix_entry_le hp.le hρ i j)
    (fun _ _ p _ i ↦ hestonLogSpotDrift_entry_le (r + μ) (q + μ) κ θ lam p i)
    (fun _ _ p _ ↦ by simp only [hestonLogSpotReaction_apply]; linarith)
    (fun y hy ↦ Real.rpow_pos_of_pos hy _)
    (fun y hy ↦ Real.contDiffAt_rpow_const_of_ne (p := -γ) hy.ne')
    (fun τ _ p hp ↦ parabolicOp_hestonRescaled_rpow_nonneg hγ_pos hfeller_γ hμ_ge hp)
    (hu_cont_helper V₁ hV₁_cont)
    (hu_cont_helper V₂ hV₂_cont)
    (hu_c2_helper V₁ hV₁_sv)
    (hu_c2_helper V₂ hV₂_sv)
    (hu_diff_helper V₁ hV₁_t)
    (hu_diff_helper V₂ hV₂_t)
    (fun τ hτ p hp ↦ by
      rw [hu_pde_helper V₁ hV₁_sv hV₁_t hV₁_pde hτ hp,
        hu_pde_helper V₂ hV₂_sv hV₂_t hV₂_pde hτ hp])
    (fun p hp ↦ by simp [u₁, u₂, hp, hinit (Real.exp_pos (p 0)) hp])
    (hu_growth_helper V₁ hV₁_gr)
    (hu_growth_helper V₂ hV₂_gr)
    (hu_orig_helper V₁ hV₁_orig)
    (hu_orig_helper V₂ hV₂_orig)
  intro S hS v hv t ht
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log S, v]
  have hp1 : 0 < p 1 := hv
  have hτT : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have heq := hmain hτT hp1
  simp only [u₁, u₂, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.exp_log hS, sub_sub_cancel] at heq
  simp only [hv, ↓reduceIte] at heq
  exact heq

/-- General exponent-`γ` Heston uniqueness helper via exponential time rescaling. -/
private theorem eq_of_hestonPricingOp_eq_of_rpow
    {r q κ θ σ ρ lam γ T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hr : 0 ≤ r) (hρ : |ρ| ≤ 1) (hγ_pos : 0 < γ)
    (hfeller_γ : (γ + 1) * σ ^ 2 / 2 ≤ κ * θ)
    (hh : IsTacklindFunction h)
    (hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₁_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t)
    (hV₁_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0)
    (hV₂_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₂ S v t = 0)
    (hinit : ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T)
    (hV₁_gr : HasHestonTacklindGrowthOn V₁ T h)
    (hV₂_gr : HasHestonTacklindGrowthOn V₂ T h)
    (hV₁_orig : HasSubVolRpowGrowthOn V₁ T γ)
    (hV₂_orig : HasSubVolRpowGrowthOn V₂ T γ) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t := by
  let μ : ℝ := γ * max (κ + lam) 0
  have hμ_nn : 0 ≤ μ := mul_nonneg hγ_pos.le (le_max_right _ _)
  let W₁ : ℝ → ℝ → ℝ → ℝ := fun S v t ↦ Real.exp (-μ * (T - t)) * V₁ S v t
  let W₂ : ℝ → ℝ → ℝ → ℝ := fun S v t ↦ Real.exp (-μ * (T - t)) * V₂ S v t
  have hW_cont : ∀ {V : ℝ → ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) →
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-μ * (T - p.2.2)) * V p.1 p.2.1 p.2.2)
        (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) := fun hVc ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_snd.comp continuous_snd)))).continuousOn.mul hVc
  have hW_sv : ∀ {V : ℝ → ℝ → ℝ → ℝ},
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V p.1 p.2 t) (S, v)) →
      ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (-μ * (T - t)) * V p.1 p.2 t) (S, v) :=
    fun hV t ht S hS v hv ↦ contDiffAt_const.mul (hV ht hS hv)
  have hW_t : ∀ {V : ℝ → ℝ → ℝ → ℝ},
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V S v τ) t) →
      ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ Real.exp (-μ * (T - τ)) * V S v τ) t := fun hVt t ht S hS v hv ↦
    ((((differentiableAt_const T).sub differentiableAt_id).const_mul (-μ)).exp).mul
      (hVt ht hS hv)
  have hW_pde : ∀ {V : ℝ → ℝ → ℝ → ℝ},
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V S v τ) t) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        hestonPricingOp r q κ θ σ ρ lam V S v t = 0) →
      ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        hestonPricingOp (r + μ) (q + μ) κ θ σ ρ lam
          (fun s w τ ↦ Real.exp (-μ * (T - τ)) * V s w τ) S v t = 0 := by
    intro V hV_t hV_pde t ht S hS v hv
    let c : ℝ := Real.exp (-μ * (T - t))
    have hc_deriv : HasDerivAt (fun τ ↦ Real.exp (-μ * (T - τ))) (μ * c) t := by
      have hd : HasDerivAt (fun τ ↦ -μ * (T - τ)) (-μ * (0 - 1)) t :=
        ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-μ)
      simpa [c, mul_comm] using hd.exp
    have hd_prod : deriv (fun τ ↦ Real.exp (-μ * (T - τ)) * V S v τ) t =
        (μ * c) * V S v t + c * deriv (fun τ ↦ V S v τ) t :=
      (hc_deriv.mul (hV_t ht hS hv).hasDerivAt).deriv
    have hS1 : deriv (fun s ↦ c * V s v t) S = c * deriv (fun s ↦ V s v t) S :=
      deriv_const_mul_field c
    have hS2 : deriv (deriv (fun s ↦ c * V s v t)) S = c * deriv (deriv (fun s ↦ V s v t)) S := by
      have hd_fn : deriv (fun s ↦ c * V s v t) = fun s ↦ c * deriv (fun s' ↦ V s' v t) s :=
        funext fun _ ↦ deriv_const_mul_field c
      rw [hd_fn, deriv_const_mul_field]
    have hv1 : deriv (fun w ↦ c * V S w t) v = c * deriv (fun w ↦ V S w t) v :=
      deriv_const_mul_field c
    have hv2 : deriv (deriv (fun w ↦ c * V S w t)) v = c * deriv (deriv (fun w ↦ V S w t)) v := by
      have hd_fn : deriv (fun w ↦ c * V S w t) = fun w ↦ c * deriv (fun w' ↦ V S w' t) w :=
        funext fun _ ↦ deriv_const_mul_field c
      rw [hd_fn, deriv_const_mul_field]
    have hSv : deriv (fun s ↦ deriv (fun w ↦ c * V s w t) v) S =
        c * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S := by
      have hd_fn : (fun s ↦ deriv (fun w ↦ c * V s w t) v) =
          fun s ↦ c * deriv (fun w ↦ V s w t) v := funext fun _ ↦ deriv_const_mul_field c
      rw [hd_fn, deriv_const_mul_field]
    rw [hestonPricingOp_def, hd_prod]
    change v * S ^ 2 / 2 * deriv (deriv (fun s ↦ c * V s v t)) S +
        ρ * σ * v * S * deriv (fun s ↦ deriv (fun w ↦ c * V s w t) v) S +
        v * σ ^ 2 / 2 * deriv (deriv (fun w ↦ c * V S w t)) v +
        ((r + μ) - (q + μ)) * S * deriv (fun s ↦ c * V s v t) S +
        (κ * (θ - v) - lam * v) * deriv (fun w ↦ c * V S w t) v -
        (r + μ) * (c * V S v t) +
        (μ * c * V S v t + c * deriv (fun τ ↦ V S v τ) t) = 0
    rw [hS2, hSv, hv2, hS1, hv1]
    have hid : v * S ^ 2 / 2 * (c * deriv (deriv (fun s ↦ V s v t)) S) +
          ρ * σ * v * S * (c * deriv (fun s ↦ deriv (fun w ↦ V s w t) v) S) +
          v * σ ^ 2 / 2 * (c * deriv (deriv (fun w ↦ V S w t)) v) +
          ((r + μ) - (q + μ)) * S * (c * deriv (fun s ↦ V s v t) S) +
          (κ * (θ - v) - lam * v) * (c * deriv (fun w ↦ V S w t) v) -
          (r + μ) * (c * V S v t) +
          (μ * c * V S v t + c * deriv (fun τ ↦ V S v τ) t) =
        c * hestonPricingOp r q κ θ σ ρ lam V S v t := by
      rw [hestonPricingOp_def]; ring
    rw [hid, hV_pde ht hS hv, mul_zero]
  have hW_gr : ∀ {V : ℝ → ℝ → ℝ → ℝ}, HasHestonTacklindGrowthOn V T h →
      HasHestonTacklindGrowthOn (fun S v t ↦ Real.exp (-μ * (T - t)) * V S v t) T h := by
    intro V hV
    rw [hasHestonTacklindGrowthOn_iff] at hV ⊢
    intro v₀ hv₀
    obtain ⟨C, hC, R₀, hR₀, M, hM, hVin, hVout⟩ := hV hv₀
    refine ⟨C, hC, R₀, hR₀, M, hM, fun t ht S hS v hv hrad ↦ ?_, fun t ht S hS v hv hrad ↦ ?_⟩
    · have hexp_le : Real.exp (-μ * (T - t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.2 ht.2]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le (hVin ht hS hv hrad)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    · have hexp_le : Real.exp (-μ * (T - t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.2 ht.2]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)).trans
        ((one_mul |V S v t|).symm ▸ hVout ht hS hv hrad)
  have hW_orig : ∀ {V : ℝ → ℝ → ℝ → ℝ}, HasSubVolRpowGrowthOn V T γ →
      HasSubVolRpowGrowthOn (fun S v t ↦ Real.exp (-μ * (T - t)) * V S v t) T γ := by
    intro V hVo η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := hVo η hη
    refine ⟨δ, hδ_pos, fun t ht S hS v hv hvδ ↦ ?_⟩
    have hexp_le : Real.exp (-μ * (T - t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.2 ht.2]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hδ ht hS hv hvδ) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right hexp_le hη.le).trans_eq (one_mul η))
  have hWeq := eq_of_hestonPricingOp_eq_of_rpow_aux (r := r) (q := q) (κ := κ) (θ := θ)
    (σ := σ) (ρ := ρ) (lam := lam) (μ := μ) (γ := γ) (T := T) (V₁ := W₁) (V₂ := W₂)
    (by linarith) hρ hγ_pos hfeller_γ (by dsimp [μ]; linarith) hh
    (hW_cont hV₁_cont) (hW_cont hV₂_cont) (hW_sv hV₁_sv) (hW_sv hV₂_sv)
    (hW_t hV₁_t) (hW_t hV₂_t) (hW_pde hV₁_t hV₁_pde) (hW_pde hV₂_t hV₂_pde)
    (fun S hS v hv ↦ by simp [W₁, W₂, hinit hS hv])
    (hW_gr hV₁_gr) (hW_gr hV₂_gr) (hW_orig hV₁_orig) (hW_orig hV₂_orig)
  intro S hS v hv t ht
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (hWeq hS hv ht)

/-- **Main Theorem (`\label{S3}`, Subsection 3.4) — HLW Pricing Problem `\eqref{eq:H1}`,
`\eqref{eq:Heston_fund_cond}`**:
for any `0 ≤ r` and Täcklind weight `h`, two classical solutions `V₁, V₂` of
`hlwPricingOp σ r V = 0` on `(0, ∞) × (0, ∞) × [0, T)` that are jointly continuous on
`(0, ∞) × (0, ∞) × [0, T]`, agree at maturity `t = T`, belong to `HasHestonTacklindGrowthOn · T h`,
and satisfy `HasSubReciprocalVolGrowthOn · T` (`o(1 / v)` as `v → 0⁺`) coincide on
`(0, ∞) × (0, ∞) × [0, T]`. -/
theorem hlw_option_price_uniqueness
    {σ r T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hr : 0 ≤ r) (hh : IsTacklindFunction h)
    (hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₁_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t)
    (hV₁_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hlwPricingOp σ r V₁ S v t = 0)
    (hV₂_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hlwPricingOp σ r V₂ S v t = 0)
    (hinit : ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T)
    (hV₁_gr : HasHestonTacklindGrowthOn V₁ T h)
    (hV₂_gr : HasHestonTacklindGrowthOn V₂ T h)
    (hV₁_orig : HasSubReciprocalVolGrowthOn V₁ T)
    (hV₂_orig : HasSubReciprocalVolGrowthOn V₂ T) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t :=
  eq_of_hestonPricingOp_eq_of_rpow (r := r) (q := 0) (κ := 1) (θ := σ ^ 2)
    (σ := σ) (ρ := 1) (lam := -1) (γ := 1) (T := T)
    hr (by simp) zero_lt_one (by norm_num) hh
    hV₁_cont hV₂_cont hV₁_sv hV₂_sv hV₁_t hV₂_t
    (fun t ht S hS v hv ↦ by simpa only [← hlwPricingOp_eq_hestonPricingOp] using hV₁_pde ht hS hv)
    (fun t ht S hS v hv ↦ by simpa only [← hlwPricingOp_eq_hestonPricingOp] using hV₂_pde ht hS hv)
    hinit hV₁_gr hV₂_gr hV₁_orig hV₂_orig

/-- **Sharp General-Heston Repair (`o(1 / v)`)**: when `0 ≤ r`, `|ρ| ≤ 1`, and `σ² ≤ κ θ`
(stronger than Feller `σ² / 2 ≤ κ θ`, which is insufficient for `o(1 / v)`), two classical
solutions of `hestonPricingOp r q κ θ σ ρ lam V = 0` agreeing at `t = T` in
`HasHestonTacklindGrowthOn · T h` and `HasSubReciprocalVolGrowthOn · T` (`o(1 / v)`) coincide. -/
theorem heston_option_price_uniqueness_of_sq_le
    {r q κ θ σ ρ lam T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hr : 0 ≤ r) (hρ : |ρ| ≤ 1) (hsq : σ ^ 2 ≤ κ * θ)
    (hh : IsTacklindFunction h)
    (hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₁_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t)
    (hV₁_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0)
    (hV₂_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₂ S v t = 0)
    (hinit : ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T)
    (hV₁_gr : HasHestonTacklindGrowthOn V₁ T h)
    (hV₂_gr : HasHestonTacklindGrowthOn V₂ T h)
    (hV₁_orig : HasSubReciprocalVolGrowthOn V₁ T)
    (hV₂_orig : HasSubReciprocalVolGrowthOn V₂ T) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t :=
  eq_of_hestonPricingOp_eq_of_rpow hr hρ zero_lt_one (by linarith) hh
    hV₁_cont hV₂_cont hV₁_sv hV₂_sv hV₁_t hV₂_t hV₁_pde hV₂_pde hinit
    hV₁_gr hV₂_gr hV₁_orig hV₂_orig

/-- **Sharp General-Heston Repair under Strict Feller (`o(v^{-γ})`)**: when `0 ≤ r`, `|ρ| ≤ 1`,
`σ ≠ 0`, and `0 < γ ≤ 2 κ θ / σ² - 1` (hence strict Feller `σ² / 2 < κ θ`), two classical
solutions of `hestonPricingOp r q κ θ σ ρ lam V = 0` agreeing at `t = T` in
`HasHestonTacklindGrowthOn · T h` and `HasSubVolRpowGrowthOn · T γ` (`o(v^{-γ})` as `v → 0⁺`)
coincide. -/
theorem heston_feller_option_price_uniqueness_of_rpow
    {r q κ θ σ ρ lam γ T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hr : 0 ≤ r) (hρ : |ρ| ≤ 1) (hσ : σ ≠ 0)
    (hγ₀ : 0 < γ) (hγ_le : γ ≤ 2 * κ * θ / σ ^ 2 - 1)
    (hh : IsTacklindFunction h)
    (hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)))
    (hV₁_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v))
    (hV₂_sv : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v))
    (hV₁_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t)
    (hV₂_t : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t)
    (hV₁_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0)
    (hV₂_pde : ∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
      hestonPricingOp r q κ θ σ ρ lam V₂ S v t = 0)
    (hinit : ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T)
    (hV₁_gr : HasHestonTacklindGrowthOn V₁ T h)
    (hV₂_gr : HasHestonTacklindGrowthOn V₂ T h)
    (hV₁_orig : HasSubVolRpowGrowthOn V₁ T γ)
    (hV₂_orig : HasSubVolRpowGrowthOn V₂ T γ) :
    ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hfeller_γ : (γ + 1) * σ ^ 2 / 2 ≤ κ * θ := by
    have hmul : (γ + 1) * σ ^ 2 ≤ (2 * κ * θ / σ ^ 2) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hσ2.le
    rw [div_mul_cancel₀ _ hσ2.ne'] at hmul
    linarith
  exact eq_of_hestonPricingOp_eq_of_rpow hr hρ hγ₀ hfeller_γ hh
    hV₁_cont hV₂_cont hV₁_sv hV₂_sv hV₁_t hV₂_t hV₁_pde hV₂_pde hinit
    hV₁_gr hV₂_gr hV₁_orig hV₂_orig

/-- Explicit non-zero `o(1 / v)` bubble solution for the general Heston PDE at
`(r, q, κ, θ, σ, ρ, lam, T) = (0, 0, 1, 3/4, 1, 0, 0, 1)` (where `σ² / 2 = 1/2 < 3/4 = κ θ`
satisfies strict Feller, yet `κ θ < σ²`), refuting the extension of `o(1 / v)` uniqueness from
HLW `\eqref{eq:H1}` to general Heston `\eqref{eq:Heston_fund}` under `\eqref{Feller}`. -/
def fellerThreeQuarterBubble (_S v t : ℝ) : ℝ :=
  coxHobsonBubble (1 / 2) (1 - Real.exp (-(1 - t))) ((v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)))

theorem fellerThreeQuarterBubble_terminal (S v : ℝ) :
    fellerThreeQuarterBubble S v 1 = 0 := by
  simp [fellerThreeQuarterBubble]

theorem fellerThreeQuarterBubble_pos {S v t : ℝ} (hv : 0 < v) (ht : t < 1) :
    0 < fellerThreeQuarterBubble S v t := by
  have hs : 0 < 1 - Real.exp (-(1 - t)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hz : 0 < (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (mul_pos hv (Real.exp_pos _)) _
  exact coxHobsonBubble_pos (1 / 2) hs hz

theorem continuousOn_fellerThreeQuarterBubble :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fellerThreeQuarterBubble p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 1)) := by
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
    (1 - Real.exp (-(1 - p.2.2)), (p.2.1 * Real.exp (-(1 - p.2.2))) ^ (-(1 / 2 : ℝ)))
  have hφ_cont : ContinuousOn φ (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 1)) := by
    intro p hp
    have hbase : 0 < p.2.1 * Real.exp (-(1 - p.2.2)) := mul_pos hp.2.1 (Real.exp_pos _)
    have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 1 - Real.exp (-(1 - q.2.2))) p :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_const.sub
        (continuous_snd.comp continuous_snd)).neg)).continuousAt
    have h2 : ContinuousAt
        (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 * Real.exp (-(1 - q.2.2))) ^ (-(1 / 2 : ℝ))) p :=
      (((continuous_fst.comp continuous_snd).mul (Real.continuous_exp.comp
        (continuous_const.sub (continuous_snd.comp continuous_snd)).neg)).continuousAt.rpow_const
        (Or.inl hbase.ne'))
    exact (h1.prodMk h2).continuousWithinAt
  have hφ_maps : MapsTo φ (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 1)) (Ici 0 ×ˢ Ioi 0) := by
    intro p hp
    refine ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [hp.2.2.2])),
      Real.rpow_pos_of_pos (mul_pos hp.2.1 (Real.exp_pos _)) _⟩
  exact (continuousOn_coxHobsonBubble (by norm_num : (0 : ℝ) < 1 / 2)).comp hφ_cont hφ_maps

theorem contDiffAt_fellerThreeQuarterBubble_sv {S v t : ℝ} (hv : 0 < v) (ht : t < 1) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fellerThreeQuarterBubble p.1 p.2 t) (S, v) := by
  have hs : 0 < 1 - Real.exp (-(1 - t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hz : 0 < (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (mul_pos hv (Real.exp_pos _)) _
  have hz_cd : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ (p.2 * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ))) (S, v) :=
    (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2)) (mul_pos hv (Real.exp_pos _)).ne').comp
      (S, v) (contDiffAt_snd.mul contDiffAt_const)
  exact (contDiffAt_coxHobsonBubble (by norm_num : (0 : ℝ) < 1 / 2) hs hz).comp (S, v) hz_cd

private lemma differentiableAt_and_hestonPricingOp_fellerThreeQuarterBubble
    {S v t : ℝ} (hv : 0 < v) (ht : t < 1) :
    DifferentiableAt ℝ (fun τ ↦ fellerThreeQuarterBubble S v τ) t ∧
      hestonPricingOp 0 0 1 (3 / 4) 1 0 0 fellerThreeQuarterBubble S v t = 0 := by
  let e : ℝ → ℝ := fun τ ↦ Real.exp (-(1 - τ))
  let s : ℝ → ℝ := fun τ ↦ 1 - e τ
  let z_fn : ℝ → ℝ → ℝ := fun w τ ↦ (w * e τ) ^ (-(1 / 2 : ℝ))
  have he_pos : 0 < e t := Real.exp_pos _
  have hs_pos : 0 < s t := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hz_pos : 0 < z_fn v t := Real.rpow_pos_of_pos (mul_pos hv he_pos) _
  have he_deriv : HasDerivAt e (e t) t := by
    have hd : HasDerivAt (fun τ ↦ -(1 - τ)) 1 t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).neg).congr_deriv (by ring)
    simpa [e] using hd.exp
  have hs_deriv : HasDerivAt s (-e t) t := by
    simpa [s] using (hasDerivAt_const t (1 : ℝ)).fun_sub he_deriv
  have hz_t_deriv : HasDerivAt (z_fn v) (-(1 / 2) * z_fn v t) t := by
    have hmul : HasDerivAt (fun τ ↦ v * e τ) (v * e t) t := he_deriv.const_mul v
    have hrp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (mul_pos hv he_pos).ne')).comp t hmul
    have hpow : (v * e t) ^ (-(1 / 2 : ℝ) - 1) * (v * e t) = z_fn v t := by
      calc (v * e t) ^ (-(1 / 2 : ℝ) - 1) * (v * e t)
          = (v * e t) ^ (-(1 / 2 : ℝ) - 1) * (v * e t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = z_fn v t := by
            dsimp only [z_fn]; rw [← Real.rpow_add (mul_pos hv he_pos)]; ring_nf
    refine hrp.congr_deriv ?_
    rw [mul_assoc, hpow]
  let G : ℝ × ℝ → ℝ := fun q ↦
    2 * q.2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (-(1 / ((1 / 2 : ℝ) * q.2 * Real.sqrt q.1)))
  have hG_fderiv : ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt G L (s t, z_fn v t) := by
    have hq1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (s t, z_fn v t) :=
      hasFDerivAt_fst
    have hq2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (s t, z_fn v t) :=
      hasFDerivAt_snd
    have hsqrt : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt q.1) _ (s t, z_fn v t) :=
      (Real.hasDerivAt_sqrt hs_pos.ne').comp_hasFDerivAt (s t, z_fn v t) hq1
    have hden : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.2 * Real.sqrt q.1) _ (s t, z_fn v t) :=
      (hq2.const_mul (1 / 2 : ℝ)).mul hsqrt
    have hden_ne : (1 / 2 : ℝ) * z_fn v t * Real.sqrt (s t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hz_pos.ne') (Real.sqrt_pos.2 hs_pos).ne'
    have harg : HasFDerivAt
        (fun q : ℝ × ℝ ↦ -(1 / ((1 / 2 : ℝ) * q.2 * Real.sqrt q.1))) _ (s t, z_fn v t) :=
      (((hasDerivAt_inv hden_ne).comp_hasFDerivAt
        (s t, z_fn v t) hden).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ congrArg Neg.neg (one_div _))
    have hcdf : HasFDerivAt (fun q : ℝ × ℝ ↦
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(1 / ((1 / 2 : ℝ) * q.2 * Real.sqrt q.1)))) _ (s t, z_fn v t) :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp_hasFDerivAt
        (s t, z_fn v t) harg
    exact ⟨_, (hq2.const_mul 2).mul hcdf⟩
  obtain ⟨L, hLG⟩ := hG_fderiv
  have hcox_eq : (fun q : ℝ × ℝ ↦ coxHobsonBubble (1 / 2) q.1 q.2) =ᶠ[𝓝 (s t, z_fn v t)] G := by
    have hopen : {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} ∈ 𝓝 (s t, z_fn v t) :=
      ((isOpen_lt continuous_const continuous_fst).and
        (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hs_pos, hz_pos⟩
    filter_upwards [hopen] with q hq
    exact coxHobsonBubble_of_pos (1 / 2) q.2 hq.1
  have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ coxHobsonBubble (1 / 2) q.1 q.2) L (s t, z_fn v t) :=
    hLG.congr_of_eventuallyEq hcox_eq
  have hV_t_deriv : HasDerivAt (fun τ ↦ fellerThreeQuarterBubble S v τ)
      (L (-e t, -(1 / 2) * z_fn v t)) t := by
    change HasDerivAt (fun τ ↦ coxHobsonBubble (1 / 2) (s τ) (z_fn v τ)) _ t
    exact hL.comp_hasDerivAt t (HasDerivAt.prodMk hs_deriv hz_t_deriv)
  have hL_s : L (1, 0) = deriv (fun s' ↦ coxHobsonBubble (1 / 2) s' (z_fn v t)) (s t) := by
    have hemb : HasDerivAt (fun s' : ℝ ↦ (s', z_fn v t)) (1, 0) (s t) :=
      HasDerivAt.prodMk (hasDerivAt_id (s t)) (hasDerivAt_const (s t) (z_fn v t))
    exact (hL.comp_hasDerivAt (s t) hemb).deriv.symm
  have hL_z : L (0, 1) = deriv (coxHobsonBubble (1 / 2) (s t)) (z_fn v t) := by
    have hemb : HasDerivAt (fun z' : ℝ ↦ (s t, z')) (0, 1) (z_fn v t) :=
      HasDerivAt.prodMk (hasDerivAt_const (z_fn v t) (s t)) (hasDerivAt_id (z_fn v t))
    exact (hL.comp_hasDerivAt (z_fn v t) hemb).deriv.symm
  have hL_lin : L (-e t, -(1 / 2) * z_fn v t) =
      (-e t) * deriv (fun s' ↦ coxHobsonBubble (1 / 2) s' (z_fn v t)) (s t) +
        (-(1 / 2) * z_fn v t) * deriv (coxHobsonBubble (1 / 2) (s t)) (z_fn v t) := by
    have hsplit : (-e t, -(1 / 2) * z_fn v t) =
        (-e t) • (1, 0) + (-(1 / 2) * z_fn v t) • (0, 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL_s, hL_z]
  let g : ℝ → ℝ := coxHobsonBubble (1 / 2) (s t)
  have hg_c2 : ContDiffAt ℝ 2 g (z_fn v t) :=
    contDiffAt_coxHobsonBubble (by norm_num : (0 : ℝ) < 1 / 2) hs_pos hz_pos
  have hpde_g : deriv (fun s' ↦ coxHobsonBubble (1 / 2) s' (z_fn v t)) (s t) =
      (1 / 8) * (z_fn v t) ^ 4 * deriv (deriv g) (z_fn v t) := by
    have hp := powerDegenerateOp_coxHobsonBubble (by norm_num : (0 : ℝ) < 1 / 2) hs_pos hz_pos
    rw [powerDegenerateOp_def] at hp
    have hc : ((1 / 2 : ℝ) ^ 2 / 2) * (z_fn v t) ^ (2 * (2 : ℝ)) =
        (1 / 8) * (z_fn v t) ^ 4 := by
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hc] at hp
    linarith
  have hz_v_deriv : ∀ {w : ℝ}, 0 < w →
      HasDerivAt (fun u ↦ z_fn u t) (-(1 / 2) * z_fn w t * w⁻¹) w := fun {w} hw ↦ by
    have hmul : HasDerivAt (fun u ↦ u * e t) (1 * e t) w := (hasDerivAt_id w).mul_const (e t)
    have hrp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (mul_pos hw he_pos).ne')).comp w hmul
    refine hrp.congr_deriv ?_
    have hpow : (w * e t) ^ (-(1 / 2 : ℝ) - 1) * (w * e t) = z_fn w t := by
      calc (w * e t) ^ (-(1 / 2 : ℝ) - 1) * (w * e t)
          = (w * e t) ^ (-(1 / 2 : ℝ) - 1) * (w * e t) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = z_fn w t := by
            dsimp only [z_fn]; rw [← Real.rpow_add (mul_pos hw he_pos)]; ring_nf
    have hwe : w * e t ≠ 0 := (mul_pos hw he_pos).ne'
    have hw_ne : w ≠ 0 := hw.ne'
    calc (-(1 / 2 : ℝ)) * (w * e t) ^ (-(1 / 2 : ℝ) - 1) * (1 * e t)
        = -(1 / 2 : ℝ) * ((w * e t) ^ (-(1 / 2 : ℝ) - 1) * (w * e t)) * w⁻¹ := by field_simp
      _ = -(1 / 2 : ℝ) * z_fn w t * w⁻¹ := by rw [hpow]
  have hV_v1 : deriv (fun w ↦ fellerThreeQuarterBubble S w t) v =
      deriv g (z_fn v t) * (-(1 / 2) * z_fn v t * v⁻¹) := by
    have hg_diff : DifferentiableAt ℝ g (z_fn v t) := hg_c2.differentiableAt (by simp)
    exact (hg_diff.hasDerivAt.comp v (hz_v_deriv hv)).deriv
  have hV_v2 : deriv (deriv (fun w ↦ fellerThreeQuarterBubble S w t)) v =
      deriv (deriv g) (z_fn v t) * (-(1 / 2) * z_fn v t * v⁻¹) ^ 2 +
        deriv g (z_fn v t) * ((3 / 4) * z_fn v t * (v ^ 2)⁻¹) := by
    have hzw_cont : ContinuousAt (fun w ↦ z_fn w t) v := (hz_v_deriv hv).continuousAt
    have hg_ev : ∀ᶠ z' in 𝓝 (z_fn v t), DifferentiableAt ℝ g z' :=
      (hg_c2.eventually (by simp)).mono fun _ hz' ↦ hz'.differentiableAt (by simp)
    have hd1_ev : deriv (fun w ↦ fellerThreeQuarterBubble S w t) =ᶠ[𝓝 v]
        fun w ↦ deriv g (z_fn w t) * (-(1 / 2) * z_fn w t * w⁻¹) := by
      filter_upwards [Ioi_mem_nhds hv, hzw_cont.eventually hg_ev] with w hw hgw
      exact (hgw.hasDerivAt.comp w (hz_v_deriv hw)).deriv
    have hdg_diff : DifferentiableAt ℝ (deriv g) (z_fn v t) :=
      (hg_c2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdg_comp : HasDerivAt (fun w ↦ deriv g (z_fn w t))
        (deriv (deriv g) (z_fn v t) * (-(1 / 2) * z_fn v t * v⁻¹)) v := by
      simpa only [Function.comp_def] using hdg_diff.hasDerivAt.comp v (hz_v_deriv hv)
    have hfactor : HasDerivAt (fun w ↦ -(1 / 2) * z_fn w t * w⁻¹)
        ((3 / 4) * z_fn v t * (v ^ 2)⁻¹) v := by
      have hp := ((hz_v_deriv hv).const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_inv hv.ne')
      refine hp.congr_deriv ?_
      have hv_ne : v ≠ 0 := hv.ne'
      field_simp; ring
    rw [hd1_ev.deriv_eq, (hdg_comp.fun_mul hfactor).deriv]
    ring
  have hS1 : deriv (fun s' ↦ fellerThreeQuarterBubble s' v t) S = 0 := deriv_const _ _
  have hS2 : deriv (deriv (fun s' ↦ fellerThreeQuarterBubble s' v t)) S = 0 := by
    have hd : deriv (fun s' ↦ fellerThreeQuarterBubble s' v t) = fun _ ↦ 0 :=
      funext fun _ ↦ deriv_const _ _
    rw [hd, deriv_const]
  have hSv : deriv (fun s' ↦ deriv (fun w ↦ fellerThreeQuarterBubble s' w t) v) S = 0 := by
    dsimp [fellerThreeQuarterBubble]
    exact deriv_const _ _
  have hz_sq : (z_fn v t) ^ 2 = (v * e t)⁻¹ := by
    dsimp only [z_fn]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hv he_pos).le]
    norm_num [Real.rpow_neg_one]
  refine ⟨hV_t_deriv.differentiableAt, ?_⟩
  rw [hestonPricingOp_def, hS1, hS2, hSv, hV_v1, hV_v2, hV_t_deriv.deriv, hL_lin, hpde_g]
  dsimp only [g]
  have hz4 : (z_fn v t) ^ 4 = ((z_fn v t) ^ 2) * ((z_fn v t) ^ 2) := by ring
  rw [mul_pow, mul_pow, hz4, hz_sq]
  have hv_ne : v ≠ 0 := hv.ne'
  have he_ne : e t ≠ 0 := he_pos.ne'
  field_simp
  ring

theorem hasHestonTacklindGrowthOn_fellerThreeQuarterBubble :
    HasHestonTacklindGrowthOn fellerThreeQuarterBubble 1 (fun _ ↦ 1) := by
  rw [hasHestonTacklindGrowthOn_iff]
  intro v₀ hv₀
  let M : ℝ := v₀ ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 2)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hv₀.le _) (Real.exp_pos _).le
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), Real.exp 1, le_rfl, M, hM_nn,
    ?_, ?_⟩
  · intro t ht S _ v hv _
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [fellerThreeQuarterBubble_terminal, hM_nn]
    · have hv_pos : 0 < v := hv₀.trans_le hv
      have hs : 0 < 1 - Real.exp (-(1 - t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hz : 0 < (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (mul_pos hv_pos (Real.exp_pos _)) _
      have hbd := (coxHobsonBubble_lt_self (by norm_num : (0 : ℝ) < 1 / 2) hs hz).le
      have hpos := (fellerThreeQuarterBubble_pos (S := S) hv_pos ht_lt).le
      rw [abs_of_nonneg hpos]
      refine hbd.trans ?_
      rw [Real.mul_rpow hv_pos.le (Real.exp_pos _).le]
      have hv_pow : v ^ (-(1 / 2 : ℝ)) ≤ v₀ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hv₀ hv (by norm_num)
      have hexp_pow : (Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_mul]
        exact Real.exp_le_exp.2 (by linarith [ht.1])
      exact mul_le_mul hv_pow hexp_pow (Real.rpow_nonneg (Real.exp_pos _).le _)
        (Real.rpow_nonneg hv₀.le _)
  · intro t ht S _ v hv hrad
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp only [fellerThreeQuarterBubble_terminal, abs_zero]
      positivity
    · have hv_pos : 0 < v := hv₀.trans_le hv
      have hs : 0 < 1 - Real.exp (-(1 - t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hz : 0 < (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (mul_pos hv_pos (Real.exp_pos _)) _
      have hbd := (coxHobsonBubble_lt_self (by norm_num : (0 : ℝ) < 1 / 2) hs hz).le
      have hpos := (fellerThreeQuarterBubble_pos (S := S) hv_pos ht_lt).le
      rw [abs_of_nonneg hpos]
      have hle_M : (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) ≤ M := by
        rw [Real.mul_rpow hv_pos.le (Real.exp_pos _).le]
        have hv_pow : v ^ (-(1 / 2 : ℝ)) ≤ v₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hv₀ hv (by norm_num)
        have hexp_pow : (Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (1 / 2) := by
          rw [← Real.exp_mul]
          exact Real.exp_le_exp.2 (by linarith [ht.1])
        exact mul_le_mul hv_pow hexp_pow (Real.rpow_nonneg (Real.exp_pos _).le _)
          (Real.rpow_nonneg hv₀.le _)
      have hlog_ge : 1 ≤ Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) := by
        have hsq_pos : 0 < Real.sqrt ((Real.log S) ^ 2 + v ^ 2) :=
          Real.sqrt_pos.2 (by positivity)
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hrad
      have hexp_ge : 1 ≤ Real.exp (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) * 1) :=
        Real.one_le_exp (by linarith)
      calc fellerThreeQuarterBubble S v t
          ≤ M := hbd.trans hle_M
        _ ≤ max 1 M * 1 := by simp
        _ ≤ max 1 M * Real.exp (Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) * 1) :=
            mul_le_mul_of_nonneg_left hexp_ge (le_trans zero_le_one (le_max_left _ _))

theorem hasSubReciprocalVolGrowthOn_fellerThreeQuarterBubble :
    HasSubReciprocalVolGrowthOn fellerThreeQuarterBubble 1 := by
  intro η hη
  let δ : ℝ := (η / Real.exp (1 / 2)) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hη (Real.exp_pos _))
  refine ⟨δ, hδ_pos, fun t ht S _ v hv hvδ ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp [fellerThreeQuarterBubble_terminal, hη.le]
  · have hs : 0 < 1 - Real.exp (-(1 - t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    have hz : 0 < (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (mul_pos hv (Real.exp_pos _)) _
    have hbd := (coxHobsonBubble_lt_self (by norm_num : (0 : ℝ) < 1 / 2) hs hz).le
    rw [Real.rpow_one, abs_of_nonneg (fellerThreeQuarterBubble_pos (S := S) hv ht_lt).le]
    have hmul_pow : v * (v * Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) ≤
        Real.sqrt v * Real.exp (1 / 2) := by
      rw [Real.mul_rpow hv.le (Real.exp_pos _).le, ← mul_assoc]
      have hvv : v * v ^ (-(1 / 2 : ℝ)) = Real.sqrt v := by
        calc v * v ^ (-(1 / 2 : ℝ)) = v ^ (1 : ℝ) * v ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = Real.sqrt v := by rw [← Real.rpow_add hv, Real.sqrt_eq_rpow]; norm_num
      have hexp_pow : (Real.exp (-(1 - t))) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_mul]
        exact Real.exp_le_exp.2 (by linarith [ht.1])
      rw [hvv]
      exact mul_le_mul_of_nonneg_left hexp_pow (Real.sqrt_nonneg _)
    have hsqrt_le : Real.sqrt v ≤ η / Real.exp (1 / 2) := by
      calc Real.sqrt v ≤ Real.sqrt δ := Real.sqrt_le_sqrt hvδ.le
        _ = η / Real.exp (1 / 2) :=
            Real.sqrt_sq (div_pos hη (Real.exp_pos _)).le
    have hfin : Real.sqrt v * Real.exp (1 / 2) ≤ η :=
      (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le).trans_eq
        (div_mul_cancel₀ η (Real.exp_pos _).ne')
    exact (mul_le_mul_of_nonneg_left hbd hv.le).trans (hmul_pow.trans hfin)

/-- **Case-2 Refutation of Boyko's Over-Broad `o(1 / v)` General-Heston Claim**:
under ALL standing and local hypotheses of Theorem `\label{S3}` (`0 ≤ r`, `0 ≤ q`, `|ρ| ≤ 1`,
`0 < σ`, `0 < κ`, `0 < θ`, `0 < T`) together with the Feller condition `\eqref{Feller}`
(`σ² / 2 ≤ κ θ`, in fact strict `σ² / 2 < κ θ`), uniqueness in `HasHestonTacklindGrowthOn · T h`
and `HasSubReciprocalVolGrowthOn · T` (`o(1 / v)`) is **false** for general Heston
`\eqref{eq:Heston_fund}`, as witnessed by `0` vs. `fellerThreeQuarterBubble` at
`(r, q, κ, θ, σ, ρ, lam, T) = (0, 0, 1, 3/4, 1, 0, 0, 1)`. -/
theorem heston_feller_subreciprocal_counterexample :
    ¬ (∀ {r q κ θ σ ρ lam T : ℝ} {V₁ V₂ : ℝ → ℝ → ℝ → ℝ} {h : ℝ → ℝ},
      0 ≤ r → 0 ≤ q → |ρ| ≤ 1 → 0 < σ → 0 < κ → 0 < θ → 0 < T → σ ^ 2 / 2 < κ * θ →
      IsTacklindFunction h →
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) →
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₂ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v)) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₂ p.1 p.2 t) (S, v)) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        DifferentiableAt ℝ (fun τ ↦ V₂ S v τ) t) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0) →
      (∀ ⦃t⦄, t ∈ Ico 0 T → ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v →
        hestonPricingOp r q κ θ σ ρ lam V₂ S v t = 0) →
      (∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → V₁ S v T = V₂ S v T) →
      HasHestonTacklindGrowthOn V₁ T h →
      HasHestonTacklindGrowthOn V₂ T h →
      HasSubReciprocalVolGrowthOn V₁ T →
      HasSubReciprocalVolGrowthOn V₂ T →
      ∀ ⦃S⦄, 0 < S → ∀ ⦃v⦄, 0 < v → ∀ ⦃t⦄, t ∈ Icc 0 T → V₁ S v t = V₂ S v t) := by
  intro hall
  have hh : IsTacklindFunction (fun _ ↦ (1 : ℝ)) := IsTacklindFunction.of_const one_pos
  have hzero_gr : HasHestonTacklindGrowthOn (0 : ℝ → ℝ → ℝ → ℝ) 1 (fun _ ↦ 1) := by
    refine HasHestonTacklindGrowthOn.of_global
      ⟨1, zero_lt_one, Real.exp 1, le_rfl, 0, le_rfl, ?_, ?_⟩
    · intro t _ S _ v _ _; simp
    · intro t _ S _ v _ _; simp only [Pi.zero_apply, abs_zero]; positivity
  have hzero_orig : HasSubReciprocalVolGrowthOn (0 : ℝ → ℝ → ℝ → ℝ) 1 := fun η hη ↦
    ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ ↦ by simp [hη.le]⟩
  have heq := @hall 0 0 1 (3 / 4) 1 0 0 1 (0 : ℝ → ℝ → ℝ → ℝ) fellerThreeQuarterBubble
    (fun _ ↦ 1) le_rfl le_rfl (by norm_num) zero_lt_one zero_lt_one (by norm_num) zero_lt_one
    (by norm_num) hh continuousOn_const continuousOn_fellerThreeQuarterBubble
    (fun _ _ _ _ _ _ ↦ contDiffAt_const)
    (fun _ ht _ _ _ hv ↦ contDiffAt_fellerThreeQuarterBubble_sv hv ht.2)
    (fun _ _ _ _ _ _ ↦ differentiableAt_const _)
    (fun _ ht _ _ _ hv ↦ (differentiableAt_and_hestonPricingOp_fellerThreeQuarterBubble hv
      ht.2).1)
    (fun _ _ _ _ _ _ ↦ hestonPricingOp_zero 0 0 1 (3 / 4) 1 0 0 _ _ _)
    (fun _ ht _ _ _ hv ↦ (differentiableAt_and_hestonPricingOp_fellerThreeQuarterBubble hv
      ht.2).2)
    (fun S _ v _ ↦ by simp [fellerThreeQuarterBubble_terminal])
    hzero_gr hasHestonTacklindGrowthOn_fellerThreeQuarterBubble
    hzero_orig hasSubReciprocalVolGrowthOn_fellerThreeQuarterBubble
    1 zero_lt_one 1 zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  have hpos := fellerThreeQuarterBubble_pos (S := 1) zero_lt_one zero_lt_one
  simp only [Pi.zero_apply] at heq
  linarith

/-- **Non-Vacuity & Sharpness Witness for the Main Theorem**:
for the non-degenerate parameter tuple `(r, q, κ, θ, σ, ρ, lam, T) = (1/20, 1/20, 2, 1/10,
3/10, -1/2, 0, 1)`, all standing hypotheses of `hlw_option_price_uniqueness`,
`heston_option_price_uniqueness_of_sq_le` (`σ² ≤ κ θ`), and
`heston_feller_option_price_uniqueness_of_rpow` (`σ² / 2 < κ θ`) hold simultaneously; the
discounted unit solution `V₁(S, v, t) = exp(-r (T - t))` solves both the general Heston PDE and
the HLW PDE classically in `HasHestonTacklindGrowthOn V₁ 1 (fun _ ↦ 1)` and
`HasSubReciprocalVolGrowthOn V₁ 1`, whereas `V₂ = V₁ + hlwThreeDimBubble σ r T` solves the HLW PDE
with the same terminal value and all large-argument growth bounds yet violates `o(1 / v)`. -/
theorem heston_main_theorem_nonvacuity :
    let r : ℝ := 1 / 20
    let q : ℝ := 1 / 20
    let κ : ℝ := 2
    let θ : ℝ := 1 / 10
    let σ : ℝ := 3 / 10
    let ρ : ℝ := -(1 / 2)
    let lam : ℝ := 0
    let T : ℝ := 1
    let V₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ Real.exp (-r * (T - t))
    let V₂ : ℝ → ℝ → ℝ → ℝ := V₁ + hlwThreeDimBubble σ r T
    (0 ≤ r ∧ 0 ≤ q ∧ |ρ| ≤ 1 ∧ 0 < σ ∧ 0 < κ ∧ 0 < θ ∧ 0 < T ∧
        σ ^ 2 ≤ κ * θ ∧ σ ^ 2 / 2 < κ * θ) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) ∧
      (∀ t ∈ Ico 0 T, ∀ S > 0, ∀ v > 0,
        ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v) ∧
        DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t ∧
        hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0) ∧
      HasHestonTacklindGrowthOn V₁ T (fun _ ↦ 1) ∧
      HasSubReciprocalVolGrowthOn V₁ T ∧
      (∀ t ∈ Ico 0 T, ∀ S > 0, ∀ v > 0, hlwPricingOp σ r V₂ S v t = 0) ∧
      (∀ S > 0, ∀ v > 0, V₂ S v T = V₁ S v T) ∧
      V₂ ≠ V₁ ∧
      ¬ HasSubReciprocalVolGrowthOn (hlwThreeDimBubble σ r T) T := by
  dsimp only
  let r : ℝ := 1 / 20
  let q : ℝ := 1 / 20
  let κ : ℝ := 2
  let θ : ℝ := 1 / 10
  let σ : ℝ := 3 / 10
  let ρ : ℝ := -(1 / 2)
  let lam : ℝ := 0
  let T : ℝ := 1
  let V₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ Real.exp (-r * (T - t))
  let V₂ : ℝ → ℝ → ℝ → ℝ := V₁ + hlwThreeDimBubble σ r T
  have hparams : 0 ≤ r ∧ 0 ≤ q ∧ |ρ| ≤ 1 ∧ 0 < σ ∧ 0 < κ ∧ 0 < θ ∧ 0 < T ∧
      σ ^ 2 ≤ κ * θ ∧ σ ^ 2 / 2 < κ * θ := by
    norm_num [r, q, ρ, σ, κ, θ, T]
  have hσ_ne : σ ≠ 0 := hparams.2.2.2.1.ne'
  have hV₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ V₁ p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Icc 0 T)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_snd.comp continuous_snd)))).continuousOn
  have hV₁_pde_all : ∀ t ∈ Ico 0 T, ∀ S > 0, ∀ v > 0,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ V₁ p.1 p.2 t) (S, v) ∧
      DifferentiableAt ℝ (fun τ ↦ V₁ S v τ) t ∧
      hestonPricingOp r q κ θ σ ρ lam V₁ S v t = 0 := by
    intro t _ S _ v _
    refine ⟨contDiffAt_const,
      (((differentiableAt_const T).sub differentiableAt_id).const_mul (-r)).exp, ?_⟩
    let c : ℝ := Real.exp (-r * (T - t))
    have ht_deriv : deriv (fun τ ↦ Real.exp (-r * (T - τ))) t = r * c := by
      have hd : HasDerivAt (fun τ ↦ -r * (T - τ)) (-r * (0 - 1)) t :=
        ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-r)
      simpa [c, mul_comm] using hd.exp.deriv
    have hS1 : deriv (fun _ : ℝ ↦ c) S = 0 := deriv_const _ _
    have hS2 : deriv (deriv (fun _ : ℝ ↦ c)) S = 0 := by
      have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd, deriv_const]
    have hv1 : deriv (fun _ : ℝ ↦ c) v = 0 := deriv_const _ _
    have hv2 : deriv (deriv (fun _ : ℝ ↦ c)) v = 0 := by
      have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd, deriv_const]
    have hSv : deriv (fun _ ↦ deriv (fun _ : ℝ ↦ c) v) S = 0 := deriv_const _ _
    rw [hestonPricingOp_def, ht_deriv]
    change v * S ^ 2 / 2 * deriv (deriv (fun _ ↦ c)) S +
        ρ * σ * v * S * deriv (fun _ ↦ deriv (fun _ : ℝ ↦ c) v) S +
        v * σ ^ 2 / 2 * deriv (deriv (fun _ : ℝ ↦ c)) v +
        (r - q) * S * deriv (fun _ ↦ c) S +
        (κ * (θ - v) - lam * v) * deriv (fun _ ↦ c) v - r * c + r * c = 0
    rw [hS2, hSv, hv2, hS1, hv1]
    ring
  have hexp_le_one : ∀ ⦃t⦄, t ∈ Icc 0 T → Real.exp (-r * (T - t)) ≤ 1 := fun t ht ↦ by
    rw [Real.exp_le_one_iff]
    have hr_nn : 0 ≤ r := by norm_num [r]
    nlinarith [sub_nonneg.2 ht.2]
  have hV₁_gr : HasHestonTacklindGrowthOn V₁ T (fun _ ↦ 1) := by
    refine HasHestonTacklindGrowthOn.of_global
      ⟨1, zero_lt_one, Real.exp 1, le_rfl, 1, zero_le_one, ?_, ?_⟩
    · intro t ht _ _ _ _ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact hexp_le_one ht
    · intro t ht S _ v _ hrad
      rw [abs_of_pos (Real.exp_pos _), one_mul]
      have hlog_ge : 1 ≤ Real.log (Real.sqrt ((Real.log S) ^ 2 + v ^ 2)) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hrad
      exact (hexp_le_one ht).trans (Real.one_le_exp (by linarith))
  have hV₁_orig : HasSubReciprocalVolGrowthOn V₁ T := by
    intro η hη
    refine ⟨η, hη, fun t ht S _ v hv hvη ↦ ?_⟩
    rw [Real.rpow_one, abs_of_pos (Real.exp_pos _)]
    calc v * Real.exp (-r * (T - t)) ≤ v * 1 := mul_le_mul_of_nonneg_left (hexp_le_one ht) hv.le
      _ = v := mul_one v
      _ ≤ η := hvη.le
  have hV₁_hlw_pde : ∀ t ∈ Ico 0 T, ∀ S > 0, ∀ v > 0, hlwPricingOp σ r V₁ S v t = 0 := by
    intro t _ S _ v _
    let c : ℝ := Real.exp (-r * (T - t))
    have ht_deriv : deriv (fun τ ↦ Real.exp (-r * (T - τ))) t = r * c := by
      have hd : HasDerivAt (fun τ ↦ -r * (T - τ)) (-r * (0 - 1)) t :=
        ((hasDerivAt_const t T).sub (hasDerivAt_id' t)).const_mul (-r)
      simpa [c, mul_comm] using hd.exp.deriv
    have hS1 : deriv (fun _ : ℝ ↦ c) S = 0 := deriv_const _ _
    have hS2 : deriv (deriv (fun _ : ℝ ↦ c)) S = 0 := by
      have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd, deriv_const]
    have hv1 : deriv (fun _ : ℝ ↦ c) v = 0 := deriv_const _ _
    have hv2 : deriv (deriv (fun _ : ℝ ↦ c)) v = 0 := by
      have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      rw [hd, deriv_const]
    have hSv : deriv (fun _ ↦ deriv (fun _ : ℝ ↦ c) v) S = 0 := deriv_const _ _
    rw [hlwPricingOp_def, ht_deriv]
    change v * S ^ 2 / 2 * deriv (deriv (fun _ ↦ c)) S +
        σ * v * S * deriv (fun _ ↦ deriv (fun _ : ℝ ↦ c) v) S +
        v * σ ^ 2 / 2 * deriv (deriv (fun _ ↦ c)) v +
        r * S * deriv (fun _ ↦ c) S + σ ^ 2 * deriv (fun _ ↦ c) v - r * c + r * c = 0
    rw [hS2, hSv, hv2, hS1, hv1]
    ring
  have hV₂_pde : ∀ t ∈ Ico 0 T, ∀ S > 0, ∀ v > 0, hlwPricingOp σ r V₂ S v t = 0 := by
    intro t ht S hS v hv
    obtain ⟨hsv, hdt, _⟩ := hV₁_pde_all t ht S hS v hv
    rw [hlwPricingOp_add_hlwThreeDimBubble hσ_ne hv ht.2 hsv hdt,
      hV₁_hlw_pde t ht S hS v hv]
  have hV₂_term : ∀ S > 0, ∀ v > 0, V₂ S v T = V₁ S v T := fun S _ v _ ↦ by
    simp [V₂, hlwThreeDimBubble_terminal]
  have hV₂_ne : V₂ ≠ V₁ := by
    intro heq
    have hpt := congrFun (congrFun (congrFun heq 1) 1) 0
    have hpos : 0 < hlwThreeDimBubble σ r T 1 1 0 :=
      hlwThreeDimBubble_pos σ r T 1 zero_lt_one (by norm_num [T])
    simp only [V₂, Pi.add_apply, add_eq_left] at hpt
    linarith
  have hB_not_orig : ¬ HasSubReciprocalVolGrowthOn (hlwThreeDimBubble σ r T) T := by
    intro hB
    let η : ℝ := Real.exp (-r * T) / 2
    have hη : 0 < η := div_pos (Real.exp_pos _) two_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := hB η hη
    have hlim := tendsto_mul_hlwThreeDimBubble_nhdsGT_zero (σ := σ) r T 1 hσ_ne
      (by norm_num [T] : (0 : ℝ) < T)
    rw [sub_zero] at hlim
    have hev : ∀ᶠ v in 𝓝[>] 0,
        Real.exp (-r * T) * (3 / 4) < v * hlwThreeDimBubble σ r T 1 v 0 :=
      hlim.eventually (Ioi_mem_nhds (mul_lt_of_lt_one_right (Real.exp_pos _) (by norm_num)))
    have hlt_min : ∀ᶠ v in 𝓝[>] 0, v < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)
    obtain ⟨v, hv_pos, hv_lt, hv_lim⟩ := (eventually_mem_nhdsWithin.and (hlt_min.and hev)).exists
    have hbd := hδ ⟨le_rfl, by norm_num [T]⟩ zero_lt_one hv_pos hv_lt
    rw [Real.rpow_one, abs_of_nonneg (hlwThreeDimBubble_nonneg σ r T 1 v 0)] at hbd
    dsimp [η] at hbd
    exact absurd
      (lt_of_mul_lt_mul_left (hv_lim.trans_le (hbd.trans_eq (mul_one_div _ _).symm))
        (Real.exp_pos _).le)
      (by norm_num)
  exact ⟨hparams, hV₁_cont, hV₁_pde_all, hV₁_gr, hV₁_orig, hV₂_pde, hV₂_term, hV₂_ne, hB_not_orig⟩

end MainUniquenessTheorem

end Papers.arxiv_2511_11288
