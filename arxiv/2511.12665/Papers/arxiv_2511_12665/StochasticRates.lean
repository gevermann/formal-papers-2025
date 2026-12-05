/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.ParametersAndPrep
public import Papers.arxiv_2511_12665.StochasticDefs
public import Papers.arxiv_2511_12665.StochasticFISTA
public import Papers.arxiv_2511_12665.StochasticOracle

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Interpolation Regime and Uniformly Bounded Variance (Remark 3.14 & Corollary 3.15)

This module formalizes Remark 3.14 and Corollary 3.15 from
Section 3.3 (lines 1618–1699) of `arXiv:2511.12665v4`:

* `stochFISTA_interpolation_rate`, `stochFISTA_interpolation_converge`, and
  `stochFISTA_interpolation_exact_prox` (Remark 3.14): specialization of Theorem 3.13 to the
  interpolation setting `σ = 0` with constant stepsize `γ_k ≡ 1 / (ρ L)`, establishing the
  `O(t_{k-1}^{-2})` rate, almost-sure weak convergence under `∑ t_k δ_k < ∞` (when `χ = 0`) or
  `∑ t_k^2 δ_k < ∞` (when `χ > 0`), and the `2 ρ^2 L ‖x_0 - x_*‖^2 / (k + 1)^2` bound when
  `δ_k = 0` for `t_k = (k + 2) / 2` or the classical Nesterov sequence.
* `isStochOracleAssump_of_uniform_variance` and `stochFISTA_bounded_variance` (Corollary 3.15):
  reduction of the uniformly bounded variance model
  `E[‖û(y, ζ) - ∇f(y)‖^2] ≤ σ^2` to Theorem 3.13 with `ρ = 1`, `τ = 0`, and `χ = σ`.

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Remark 3.14 (lines 1618–1660): `stochFISTA_interpolation_rate`,
  `stochFISTA_interpolation_converge`, `stochFISTA_interpolation_exact_prox`.
* Corollary 3.15 (`\label{cor:bounded_variance}`, lines 1662–1699):
  `isStochOracleAssump_of_uniform_variance`, `stochFISTA_bounded_variance`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Remark 3.14: Interpolation regime (`σ = 0`, `γ_k ≡ 1 / (ρ L)`) -/

section Remark314

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Nonasymptotic expectation rate in the interpolation regime `σ = 0`: when `σ = 0` and
`γ_k ≡ 1 / (ρ L)`, for every `xStar ∈ optSet f g` and `k ≥ 1`,
`E[F(x_k) - F_*] ≤ (ρ^2 L / (2 t_{k-1}^2)) [‖x_0 - x_*‖ + C_{ρ,τ} ∑ t_i δ_i +`
`√((1/ρ) ∑ (D_{ρ,τ} t_i^2 δ_i^2 + 2 γ t_i^2 δ_i χ))]^2`. -/
theorem stochFISTA_interpolation_rate {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ 0 τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_const : ∀ k, γ k = 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P) :
    let C : ℝ := 2 * (6 - 5 / ρ + 2 * τ)
    let D : ℝ := 3 - 2 / ρ + 2 * τ
    let γ₀ : ℝ := 1 / (ρ * L)
    ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ TauCeti.compositeObj f g (x k ω) - optVal f g) P ∧
      ∀ ω₀ : Ω, ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P ≤
        (ρ ^ 2 * L / (2 * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + C * ∑ i ∈ range k, t i * δ i +
            Real.sqrt ((1 / ρ) * ∑ i ∈ range k,
              (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ))) ^ 2 := by
  intro C D γ₀ xStar hxStar k hk
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  obtain ⟨hint, hrate⟩ := stochFISTA_rate hF hass halg
    (fun n ↦ (hγ_const n).le) hζ hind hident xStar hxStar k hk
  refine ⟨hint, fun ω₀ ↦ ?_⟩
  have hbase := hrate ω₀
  have hpref : ρ / (2 * γ (k - 1) * t (k - 1) ^ 2) = ρ ^ 2 * L / (2 * t (k - 1) ^ 2) := by
    rw [hγ_const (k - 1)]
    field_simp [hρ_pos.ne', hF.pos_L.ne', halg.weights.ne_zero (k - 1)]
  have hsum1 : ∑ i ∈ range k, 2 * (6 - 5 / ρ + 2 * τ) * t i * δ i =
      C * ∑ i ∈ range k, t i * δ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [C]; ring
  have hsum2 : ∑ i ∈ range k, (1 / ρ) * (t i ^ 2 * δ i ^ 2 * (3 - 2 / ρ + 2 * τ) +
      2 * γ i ^ 2 * t i ^ 2 * (0 : ℝ) ^ 2 + 2 * γ i * t i ^ 2 * δ i * χ) =
      (1 / ρ) * ∑ i ∈ range k, (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hγ_const i]
    dsimp [D, γ₀]; ring
  rw [hpref, hsum1, hsum2] at hbase
  exact hbase

/-- Almost-sure weak iterate convergence and `O(t_{k-1}^{-2})` rate in the interpolation regime:
under `σ = 0`, `γ_k ≡ 1 / (ρ L)`, and `t_k → +∞`, if either `χ = 0` and `∑ t_k δ_k < +∞`, or
`0 < χ` and `∑ t_k^2 δ_k < +∞`, then `(x_k)` and `(y_k)` converge almost surely weakly to a common
`optSet f g`-valued random vector `xBar`, and `E[F(x_k) - F_*] = O(t_{k-1}^{-2})`. -/
theorem stochFISTA_interpolation_converge {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ 0 τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_const : ∀ k, γ k = 1 / (ρ * L))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P)
    (ht_top : Tendsto t atTop atTop)
    (hδ_cond : (χ = 0 ∧ Summable (fun k ↦ t k * δ k)) ∨
      (0 < χ ∧ Summable (fun k ↦ t k ^ 2 * δ k))) :
    (∃ xBar : Ω → H, Measurable xBar ∧ (∀ ω, xBar ω ∈ optSet f g) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xBar ω)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (y k ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xBar ω))))) ∧
    (fun k ↦ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P) =O[atTop]
      (fun k ↦ (t (k - 1) ^ 2)⁻¹) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  have hγ_pos : 0 < 1 / (ρ * L) := by have := hF.pos_L; positivity
  have htδ_sum : Summable (fun k ↦ t k * δ k) := by
    rcases hδ_cond with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact h1
    · refine Summable.of_nonneg_of_le (fun k ↦ by
        have := halg.weights.nonneg k
        have := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
        positivity) (fun k ↦ ?_) h2
      have ht1 : 1 ≤ t k := halg.weights.one_le k
      have hδ0 : 0 ≤ δ k := hass.base.nonneg_of_mem_delta (halg.delta_mem k)
      have htk_le : t k ≤ t k ^ 2 := by
        calc t k = t k * 1 := (mul_one _).symm
          _ ≤ t k * t k := mul_le_mul_of_nonneg_left ht1 (zero_le_one.trans ht1)
          _ = t k ^ 2 := (sq _).symm
      exact mul_le_mul_of_nonneg_right htk_le hδ0
  have hχtδ_sum : Summable (fun k ↦ χ * t k ^ 2 * δ k) := by
    rcases hδ_cond with ⟨hχ0, _⟩ | ⟨_, h2⟩
    · simp [hχ0, summable_zero]
    · have heq : (fun k ↦ χ * t k ^ 2 * δ k) = fun k ↦ χ * (t k ^ 2 * δ k) := by ext k; ring
      rw [heq]; exact h2.mul_left χ
  have hgt_top : Tendsto (fun k ↦ γ k * t k ^ 2) atTop atTop := by
    have heq : (fun k ↦ γ k * t k ^ 2) = fun k ↦ (1 / (ρ * L)) * t k ^ 2 := by
      ext k; rw [hγ_const k]
    rw [heq]
    refine Tendsto.const_mul_atTop hγ_pos ?_
    refine tendsto_atTop.mpr fun B ↦ ?_
    refine (tendsto_atTop.mp ht_top (max B 1)).mono fun k hk ↦ ?_
    have h1 : 1 ≤ t k := (le_max_right B 1).trans hk
    have hB : B ≤ t k := (le_max_left B 1).trans hk
    nlinarith
  have hnoise_sum : if (0 : ℝ) < 0 then Summable (fun k ↦ γ k ^ 2 * t k ^ 2)
      else Summable (fun k ↦ χ * t k ^ 2 * δ k) := by
    simp only [lt_irrefl, ↓reduceIte]
    exact hχtδ_sum
  refine ⟨stochFISTA_converge hF hass halg (fun n ↦ (hγ_const n).le) hζ hind hident
    hgt_top htδ_sum hnoise_sum, ?_⟩
  -- Big-O rate bound E[F(x_k) - F_*] = O(t_{k-1}^{-2})
  obtain ⟨xStar, hxStar⟩ := hF.nonempty_optSet
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let C : ℝ := 2 * (6 - 5 / ρ + 2 * τ)
  let D : ℝ := 3 - 2 / ρ + 2 * τ
  let γ₀ : ℝ := 1 / (ρ * L)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
    linarith [hass.nonneg_tau]
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
    linarith [hass.nonneg_tau]
  have htδ_sq_sum : Summable (fun k ↦ t k ^ 2 * δ k ^ 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htδ_sum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1)))
    have hsq : Summable (fun k ↦ (t k * δ k) ^ 2) := by
      refine (summable_nat_add_iff N).mp ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr htδ_sum)
      have h0 : 0 ≤ t (k + N) * δ (k + N) :=
        mul_nonneg (halg.weights.nonneg _) (hass.base.nonneg_of_mem_delta (halg.delta_mem _))
      have h1 : t (k + N) * δ (k + N) ≤ 1 := hN (k + N) (Nat.le_add_left _ _)
      nlinarith
    exact hsq.congr fun k ↦ by ring
  have hsum2_all : Summable (fun i ↦ D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ) := by
    have ha : Summable (fun i ↦ D * t i ^ 2 * δ i ^ 2) := by
      have heq : (fun i ↦ D * t i ^ 2 * δ i ^ 2) = fun i ↦ D * (t i ^ 2 * δ i ^ 2) := by
        ext i; ring
      rw [heq]; exact htδ_sq_sum.mul_left D
    have hb : Summable (fun i ↦ 2 * γ₀ * t i ^ 2 * δ i * χ) := by
      have heq : (fun i ↦ 2 * γ₀ * t i ^ 2 * δ i * χ) =
          fun i ↦ (2 * γ₀) * (χ * t i ^ 2 * δ i) := by ext i; ring
      rw [heq]; exact hχtδ_sum.mul_left _
    exact ha.add hb
  let Btot : ℝ := ‖x 0 ω₀ - xStar‖ + C * (∑' i, t i * δ i) +
    Real.sqrt ((1 / ρ) * ∑' i, (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ))
  refine isBigO_iff.mpr ⟨(ρ ^ 2 * L / 2) * Btot ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨hint, hrate⟩ := stochFISTA_interpolation_rate hF hass halg hγ_const hζ hind hident
    xStar hxStar k hk
  have hval_nonneg : 0 ≤ ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P := by
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      exact integral_nonneg fun ω ↦
        sub_nonneg.mpr (hF.optVal_le_compositeObj (halg.g_x_succ_ne_top hF.proper_g m ω))
  have hsum1_le : ∑ i ∈ range k, t i * δ i ≤ ∑' i, t i * δ i :=
    htδ_sum.sum_le_tsum (range k) fun i _ ↦
      mul_nonneg (halg.weights.nonneg i) (hass.base.nonneg_of_mem_delta (halg.delta_mem i))
  have hsum2_le : ∑ i ∈ range k, (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ) ≤
      ∑' i, (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ) :=
    hsum2_all.sum_le_tsum (range k) fun i _ ↦ by
      have := halg.weights.nonneg i
      have := hass.base.nonneg_of_mem_delta (halg.delta_mem i)
      have := hass.nonneg_chi
      positivity
  have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
  have hinner_le : ‖x 0 ω₀ - xStar‖ + C * ∑ i ∈ range k, t i * δ i +
      Real.sqrt ((1 / ρ) * ∑ i ∈ range k,
        (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ)) ≤ Btot := by
    dsimp [Btot]
    gcongr
  have hinner_nonneg : 0 ≤ ‖x 0 ω₀ - xStar‖ + C * ∑ i ∈ range k, t i * δ i +
      Real.sqrt ((1 / ρ) * ∑ i ∈ range k,
        (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ)) := by
    have : 0 ≤ ∑ i ∈ range k, t i * δ i := sum_nonneg fun i _ ↦
      mul_nonneg (halg.weights.nonneg i) (hass.base.nonneg_of_mem_delta (halg.delta_mem i))
    positivity
  rw [Real.norm_of_nonneg hval_nonneg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P
      ≤ (ρ ^ 2 * L / (2 * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + C * ∑ i ∈ range k, t i * δ i +
            Real.sqrt ((1 / ρ) * ∑ i ∈ range k,
              (D * t i ^ 2 * δ i ^ 2 + 2 * γ₀ * t i ^ 2 * δ i * χ))) ^ 2 := hrate ω₀
    _ ≤ (ρ ^ 2 * L / (2 * t (k - 1) ^ 2)) * Btot ^ 2 := by
        have hpos_pre : 0 ≤ ρ ^ 2 * L / (2 * t (k - 1) ^ 2) := by
          have := hF.pos_L; positivity
        gcongr
    _ = ((ρ ^ 2 * L / 2) * Btot ^ 2) * (t (k - 1) ^ 2)⁻¹ := by ring

/-- Exact proximal operator specialization in the interpolation regime: when `σ = 0`,
`γ_k ≡ 1 / (ρ L)`, and `δ_k = 0` for all `k ∈ ℕ`, if `t_k = (k + 2) / 2` or
`t_k = TauCeti.nesterovWeight k`, then for every `xStar ∈ optSet f g` and `k ≥ 1`,
`E[F(x_k) - F_*] ≤ (2 ρ^2 L / (k + 1)^2) ‖x_0 - x_*‖^2`. -/
theorem stochFISTA_interpolation_exact_prox {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ 0 τ χ)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (hγ_const : ∀ k, γ k = 1 / (ρ * L))
    (hδ_zero : ∀ k, δ k = 0)
    (ht_choice : (∀ k, t k = ((k : ℝ) + 2) / 2) ∨ (∀ k, t k = TauCeti.nesterovWeight k))
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P) :
    ∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      ∀ ω₀ : Ω, ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P ≤
        (2 * ρ ^ 2 * L / ((k : ℝ) + 1) ^ 2) * ‖x 0 ω₀ - xStar‖ ^ 2 := by
  intro xStar hxStar k hk ω₀
  have hrate := (stochFISTA_interpolation_rate hF hass halg hγ_const hζ hind hident
    xStar hxStar k hk).2 ω₀
  simp only [hδ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sum_const_zero, zero_mul, add_zero, Real.sqrt_zero] at hrate
  have ht_lb : ((k : ℝ) + 1) / 2 ≤ t (k - 1) := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
      cases k with
      | zero => exact absurd hk (by decide)
      | succ m => push_cast; ring
    rcases ht_choice with ht1 | ht2
    · rw [ht1 (k - 1), hk_cast]
    · rw [ht2 (k - 1), ← hk_cast]
      exact TauCeti.half_add_two_le_nesterovWeight (k - 1)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ht_sq_lb : ((k : ℝ) + 1) ^ 2 / 4 ≤ t (k - 1) ^ 2 := by nlinarith
  have hden1_pos : 0 < 2 * t (k - 1) ^ 2 := by nlinarith
  have hden2_pos : 0 < ((k : ℝ) + 1) ^ 2 := sq_pos_of_pos hk1_pos
  have hpref_le : ρ ^ 2 * L / (2 * t (k - 1) ^ 2) ≤ 2 * ρ ^ 2 * L / ((k : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    have hnum_nonneg : 0 ≤ ρ ^ 2 * L := by have := hF.pos_L; positivity
    nlinarith
  exact hrate.trans (mul_le_mul_of_nonneg_right hpref_le (sq_nonneg _))

end Remark314

/-! ### Corollary 3.15: Uniformly bounded variance -/

section Corollary315

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under `IsCompositeAssump L f g`, `IsStochOracleBase`, and uniformly bounded variance
`E[‖û(y, ζ) - ∇f(y)‖^2] ≤ σ^2` (`0 ≤ σ`), the full stochastic oracle assumption
`IsStochOracleAssump` holds with `ρ = 1`, `τ = 0`, and `χ = σ`. -/
theorem isStochOracleAssump_of_uniform_variance {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {Δ Γ : Set ℝ} (hbase : IsStochOracleBase P f g ζ uHat Δ Γ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ y : H, ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤ σ ^ 2) :
    IsStochOracleAssump P f g ζ uHat Δ Γ 1 σ 0 σ := by
  refine isStochOracleAssump_iff.mpr ⟨hbase, le_rfl, hσ, le_rfl, hσ, ?_, ?_⟩
  · intro γ hγ y
    have h1 := (stochGradMap_inner_err_sandwich hbase hF.proper_g hF.convex_g hF.lsc_g hγ y).2
    have h2 := hvar y
    simp only [inv_one, sub_self, zero_mul, zero_add]
    linarith
  · intro γ _ δ hδ y
    obtain ⟨hb2, _, _, _⟩ := hbase.integrable_sq_sub_grad y
    obtain ⟨_, hjensen⟩ := integral_sqrt_le_sqrt_integral (fun _ ↦ sq_nonneg _) hb2
    have h1 : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
        Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hjensen
    have h2 : Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) ≤ σ := by
      calc Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P)
          ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt (hvar y)
        _ = σ := Real.sqrt_sq hσ
    simp only [zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (hbase.nonneg_of_mem_delta hδ)

/-- Under `IsCompositeAssump`, `IsStochOracleBase`, and uniformly bounded variance
`E[‖û(y, ζ) - ∇f(y)‖^2] ≤ σ^2` (`σ ≥ 0`), stochastic inexact FISTA (`IsInexactStochFISTA`) with
`ρ = 1` and `γ_k ≤ 1 / L` satisfies, for every `xStar ∈ optSet f g` and `k ≥ 1`,
`E[F(x_k) - F_*] ≤ (1 / (2 γ_{k-1} t_{k-1}^2)) [‖x_0 - x_*‖ + 2 ∑_{i=0}^{k-1} t_i δ_i +`
`√(∑_{i=0}^{k-1} c_i)]^2`, where `c_k = t_k^2 δ_k^2 + 2 γ_k^2 t_k^2 σ^2 + 2 γ_k t_k^2 δ_k σ`.
Moreover, if `γ_k t_k^2 → +∞`, `∑ (γ_k t_k)^2 < +∞`, and `∑ δ_k t_k < +∞`, then `x_k ⇀ xBar` and
`y_k ⇀ xBar` almost surely for a measurable `optSet f g`-valued random vector `xBar`. -/
theorem stochFISTA_bounded_variance {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} (hbase : IsStochOracleBase P f g ζ uHat Δ Γ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ y : H, ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤ σ ^ 2)
    {γ t δ : ℕ → ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ 1 ζSeq x y)
    (hγ_ub : ∀ k, γ k ≤ 1 / L)
    (hζ : ∀ k, Measurable (ζSeq k)) (hind : iIndepFun ζSeq P)
    (hident : ∀ k, IdentDistrib (ζSeq k) ζ P P) :
    let c : ℕ → ℝ := fun k ↦ t k ^ 2 * δ k ^ 2 +
      2 * γ k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γ k * t k ^ 2 * δ k * σ
    (∀ xStar ∈ optSet f g, ∀ k : ℕ, 1 ≤ k →
      Integrable (fun ω ↦ TauCeti.compositeObj f g (x k ω) - optVal f g) P ∧
      ∀ ω₀ : Ω, ∫ ω, (TauCeti.compositeObj f g (x k ω) - optVal f g) ∂P ≤
        (1 / (2 * γ (k - 1) * t (k - 1) ^ 2)) *
          (‖x 0 ω₀ - xStar‖ + 2 * ∑ i ∈ range k, t i * δ i +
            Real.sqrt (∑ i ∈ range k, c i)) ^ 2) ∧
    (Tendsto (fun k ↦ γ k * t k ^ 2) atTop atTop →
      Summable (fun k ↦ (γ k * t k) ^ 2) →
      Summable (fun k ↦ δ k * t k) →
      ∃ xBar : Ω → H, Measurable xBar ∧ (∀ ω, xBar ω ∈ optSet f g) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (x k ω)) atTop
          (𝓝 (toWeakSpace ℝ H (xBar ω)))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H (y k ω)) atTop
          (𝓝 (toWeakSpace ℝ H (xBar ω))))) := by
  intro c
  have hass := isStochOracleAssump_of_uniform_variance hF hbase hσ hvar
  have hγ_ub' : ∀ k, γ k ≤ 1 / ((1 : ℝ) * L) := fun k ↦ by simpa using hγ_ub k
  refine ⟨fun xStar hxStar k hk ↦ ?_, fun hgt_top hγt_sq hδt ↦ ?_⟩
  · obtain ⟨hint, hrate⟩ := stochFISTA_rate hF hass halg hγ_ub' hζ hind hident xStar hxStar k hk
    refine ⟨hint, fun ω₀ ↦ ?_⟩
    have hbase' := hrate ω₀
    have hsum1 : ∑ i ∈ range k, 2 * (6 - 5 / (1 : ℝ) + 2 * (0 : ℝ)) * t i * δ i =
        2 * ∑ i ∈ range k, t i * δ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ i ∈ range k, (1 / (1 : ℝ)) * (t i ^ 2 * δ i ^ 2 * (3 - 2 / (1 : ℝ) + 2 * 0) +
        2 * γ i ^ 2 * t i ^ 2 * σ ^ 2 + 2 * γ i * t i ^ 2 * δ i * σ) =
        ∑ i ∈ range k, c i := by
      refine sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    rw [hsum1, hsum2] at hbase'
    exact hbase'
  · have htδ_sum : Summable (fun k ↦ t k * δ k) := hδt.congr fun k ↦ by ring
    have hnoise_sum : if 0 < σ then Summable (fun k ↦ γ k ^ 2 * t k ^ 2)
        else Summable (fun k ↦ σ * t k ^ 2 * δ k) := by
      split_ifs with hσ_pos
      · exact hγt_sq.congr fun k ↦ by ring
      · have hσ0 : σ = 0 := le_antisymm (le_of_not_gt hσ_pos) hσ
        simp [hσ0, summable_zero]
    exact stochFISTA_converge hF hass halg hγ_ub' hζ hind hident hgt_top htδ_sum hnoise_sum

end Corollary315

end Papers.arxiv_2511_12665

end
