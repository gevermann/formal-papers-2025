module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.Applications
public import Papers.arxiv_2510_22349.DelayedCharacteristic
public import Papers.arxiv_2510_22349.Errata.GreenCounterexample
public import Papers.arxiv_2510_22349.Errata.PiecewiseJump
public import Papers.arxiv_2510_22349.UpperLowerSolutions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancies and Sharp Counterexamples

This module formalizes concrete mathematical counterexamples for each discrepancy in Barker,
Dong, Luong, and Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`),
using the genuine spaces and operators from Sections 2–4:

1. **Quasi-monotonicity order in `(C2)` and `(C1)` in Lemma 3.1** (lines 593–600, 620–624):
   `CondC2CompiledOrder` captures the printed order `0 ≤ φ(s) ≤ ψ(s) ≤ K` in `\eqref{5.4}` and
   is shown incompatible with `(C1)` when `β > 0`
   (`erratum_condC2_compiled_order_contradicts_condC1`), while omitting `(C1)` violates the
   upper bound `H(ϕ) ≤ β K` of Lemma 3.1(i) (`erratum_lemma_3_1_without_condC1`).
2. **Sign of `-G` and differential-inequality converse in Lemma `\label{lem:upper-lower-simple}`**
   (lines 768–793): for `(c, D, β) = (2, 1, 6)` (whose characteristic polynomial has real root
   `3 / 2` and complex conjugate roots `-1 ± I`), the Green kernel changes sign and an upper
   solution `ϕ ∈ BC^3(ℝ, [0, 1])` can satisfy `ϕ 0 < F(ϕ)(0)`
   (`erratum_upperSolution_without_green_sign`, in `Errata.GreenCounterexample`), while even when
   `-G > 0` the differential inequality converse fails (`erratum_upperSolution_converse_fails`,
   `erratum_lowerSolution_converse_fails`).
3. **Non-closedness of `Γ` in `B_μ(ℝ, ℝ)` for `μ > 0`** (Lemma `\label{Banach}`(2), lines 993–1001):
   translated ramps `ϕ_n(ξ) = max 0 (min K (K (ξ - n)))` belong to `Γ` and converge to `0` in
   `B_μ(ℝ, ℝ)`, whereas `0 ∉ Γ` (`erratum_gamma_not_closed_in_weighted_space`).
4. **Piecewise integration-by-parts jump sign and cornered supersolutions**
   (Lemma `\label{lemma:third_order_cphi3}`, lines 1444–1546, and lines 1550–1707):
   the boundary jump at a corner `t₁ = 0` carries `+D G(t - t₁)` rather than `-D G(t - t₁)` (and
   the integral equals `+ϕ(t)` plus the jump term rather than `-ϕ(t)` plus the jump term,
   `erratum_piecewise_jump_sign` in `Errata.PiecewiseJump`), allowing a cornered supersolution
   `overline_ϕ` with `overline_ϕ'(0^+) < overline_ϕ'(0^-)` to satisfy
   `overline_ϕ(7 / 2) < F(overline_ϕ)(7 / 2)` (`erratum_cornered_supersolution_exceeds_F`
   in `Errata.PiecewiseJump`).
5. **Non-delayed characteristic roots** (Lemma `\label{nondelay root}`, lines 1782–1791):
   for `(c, D) = (1, 1)`, `Δ₀(λ) ≥ 22 / 27` for all `λ ≥ 0`, so no positive real root exists
   (`erratum_nondelay_root_counterexample`).
6. **Multiple negative roots for positive delay** (Lemma `\label{root1}`, lines 1810–1813):
   for `(c, D, r) = (4, 1, 1 / 100)`, `Δ_r` has at least two distinct negative real roots
   (`erratum_delay_multiple_negative_roots`).
7. **Global Lipschitz failure in `(C2)` for the delayed logistic reaction** (lines 1828–1839):
   `delayedLogisticReaction` is Lipschitz only on `[0, 1]`-valued histories and fails global
   Lipschitzness on `HistorySpace τ = C([-τ, 0], ℝ)`
   (`erratum_delayedLogistic_not_globally_lipschitz`), repaired by `[0, 1]`-clamping
   (`delayedLogisticReactionClamped` in `Applications`).

## Main declarations

* `Papers.«arxiv-2510.22349».CondC2CompiledOrder`,
  `Papers.«arxiv-2510.22349».erratum_condC2_compiled_order_contradicts_condC1`,
  `Papers.«arxiv-2510.22349».erratum_lemma_3_1_without_condC1`.
* `Papers.«arxiv-2510.22349».erratum_upperSolution_without_green_sign`,
  `Papers.«arxiv-2510.22349».erratum_upperSolution_converse_fails`,
  `Papers.«arxiv-2510.22349».erratum_lowerSolution_converse_fails`.
* `Papers.«arxiv-2510.22349».erratum_gamma_not_closed_in_weighted_space`.
* `Papers.«arxiv-2510.22349».erratum_piecewise_jump_sign`,
  `Papers.«arxiv-2510.22349».erratum_cornered_supersolution_exceeds_F`.
* `Papers.«arxiv-2510.22349».erratum_nondelay_root_counterexample`,
  `Papers.«arxiv-2510.22349».erratum_delay_multiple_negative_roots`.
* `Papers.«arxiv-2510.22349».erratum_delayedLogistic_not_globally_lipschitz`.

## Source correspondence

* Section 3 (*Main Results*, lines 593–624, 768–793, 993–1001, 1444–1707) and Section 4
  (*Applications*, lines 1782–1839) of `Traveling_waves_in_nonclassical_diffusion_equations.tex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### Erratum 1: Order Reversal in `(C2)` and `(C1)` Hypothesis in Lemma 3.1 -/

section Erratum1

/-- Literal printed inequality from `\eqref{5.4}` (lines 620–624), ordering `0 ≤ φ s ≤ ψ s ≤ K`. -/
def CondC2CompiledOrder (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) : Prop :=
  ∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
    0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
      β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
        ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩)

/-- Definitional expansion of `CondC2CompiledOrder`. -/
theorem condC2CompiledOrder_def (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) :
    CondC2CompiledOrder c hc hτ K β f =
      (∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
        0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
          β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
            ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩)) :=
  rfl

/-- Characterization of `CondC2CompiledOrder`. -/
@[simp, grind =]
theorem condC2CompiledOrder_iff (c : ℝ) (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ)
    (K β : ℝ) (f : HistorySpace τ → ℝ) :
    CondC2CompiledOrder c hc hτ K β f ↔
      ∀ φ ψ : HistorySpace (c * τ), (∀ s, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K) →
        0 ≤ scaledReaction c hc hτ f φ - scaledReaction c hc hτ f ψ +
          β * (φ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩ -
            ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩) :=
  Iff.rfl

/-- The literal order `0 ≤ φ s ≤ ψ s ≤ K` in `\eqref{5.4}` contradicts `(C1)` for any `β > 0`. -/
theorem erratum_condC2_compiled_order_contradicts_condC1
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {τ : ℝ} (hτ : 0 ≤ τ)
    {K : ℝ} {f : HistorySpace τ → ℝ}
    (hC1 : CondC1 hτ K f) (hC2 : CondC2CompiledOrder c hc hτ K β f) : False := by
  let z₀ : Set.Icc (-(c * τ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩
  let φ : HistorySpace (c * τ) := ContinuousMap.const _ 0
  let ψ : HistorySpace (c * τ) := ContinuousMap.const _ (K / 2)
  have hK : 0 < K := hC1.1
  have hord : ∀ s : Set.Icc (-(c * τ)) 0, 0 ≤ φ s ∧ φ s ≤ ψ s ∧ ψ s ≤ K := fun _ ↦
    ⟨le_rfl, (half_pos hK).le, (half_lt_self hK).le⟩
  have hineq := hC2 φ ψ hord
  rw [scaledReaction_const, scaledReaction_const, hC1.2.1] at hineq
  have hfpos : 0 < f (ContinuousMap.const _ (K / 2)) :=
    hC1.2.2.2 (K / 2) (half_pos hK) (half_lt_self hK)
  have hval : φ z₀ - ψ z₀ = -(K / 2) := by simp [φ, ψ]
  rw [hval] at hineq
  have hneg : β * -(K / 2) < 0 := mul_neg_of_pos_of_neg hβ (neg_neg_of_pos (half_pos hK))
  linarith

private noncomputable def stdLogisticProfile (ξ : ℝ) : ℝ :=
  (1 + Real.exp (-ξ))⁻¹

private lemma stdLogisticProfile_mem_gamma : stdLogisticProfile ∈ Gamma 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro ξ
    positivity
  · intro x y hxy
    have hpos : 0 < 1 + Real.exp (-y) := by positivity
    have hle : 1 + Real.exp (-y) ≤ 1 + Real.exp (-x) :=
      add_le_add_right (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
    exact inv_anti₀ hpos hle
  · have h1 : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atBot Filter.atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
    exact tendsto_inv_atTop_zero.comp h1
  · have h1 : Filter.Tendsto (fun ξ : ℝ ↦ 1 + Real.exp (-ξ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hinv := h1.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [add_zero, inv_one] at hinv
    exact hinv

/-- Without `(C1)`, `(C2)` alone does not imply `H(ϕ)(ξ) ≤ β K` for `ϕ ∈ Γ`: for `f ≡ 1` and
`K = β = 1`, `(C2)` holds while `H(ϕ)(ξ) = ϕ(ξ) + 1 > 1` whenever `ϕ(ξ) > 0`. -/
theorem erratum_lemma_3_1_without_condC1_at
    {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 ≤ τ) :
    CondC2 c hc hτ 1 1 (fun _ ↦ (1 : ℝ)) ∧
    ∀ (ϕ : ℝ → ℝ) (hϕ : ϕ ∈ Gamma 1) (ξ : ℝ),
      0 < ϕ ξ → 1 * 1 < H_op c 1 hc hτ (fun _ ↦ (1 : ℝ)) ϕ hϕ.1 ξ := by
  refine ⟨⟨⟨1, one_pos, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩, one_pos, ?_⟩, ?_⟩
  · intro φ ψ hord
    let z₀ : Set.Icc (-(c * τ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg hc.le hτ))⟩
    have hle : ψ z₀ ≤ φ z₀ := (hord z₀).2.1
    simp only [scaledReaction_apply, sub_self, zero_add, one_mul]
    linarith
  · intro ϕ hϕ ξ hpos
    rw [H_op_apply, scaledReaction_apply]
    linarith

/-- Existential witness showing Lemma 3.1(i) fails without `(C1)`. -/
theorem erratum_lemma_3_1_without_condC1 :
    ∃ (c : ℝ) (hc : 0 < c) (τ : ℝ) (hτ : 0 ≤ τ) (K β : ℝ)
      (f : HistorySpace τ → ℝ),
      0 < K ∧ CondC2 c hc hτ K β f ∧
      ∃ (ϕ : ℝ → ℝ) (hϕ : ϕ ∈ Gamma K) (ξ : ℝ),
        β * K < H_op c β hc hτ f ϕ hϕ.1 ξ := by
  obtain ⟨hC2, hgt⟩ := erratum_lemma_3_1_without_condC1_at zero_lt_one le_rfl
  refine ⟨1, zero_lt_one, 0, le_rfl, 1, 1, fun _ ↦ 1, one_pos, hC2,
    stdLogisticProfile, stdLogisticProfile_mem_gamma, 0, hgt _ stdLogisticProfile_mem_gamma 0 ?_⟩
  norm_num [stdLogisticProfile]

end Erratum1

/-! ### Erratum 2b: Converse Failure in Lemma `\label{lem:upper-lower-simple}` -/

section Erratum2

/-- Converse failure for upper solutions in Lemma `\label{lem:upper-lower-simple}` even when
`charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃` (so `-G > 0`). -/
theorem erratum_upperSolution_converse_fails :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t ≤ ϕ t) ∧
        ¬ IsUpperSolution c D hc hτ f ϕ :=
  not_upperSolution_of_F_le_counterexample

/-- Converse failure for lower solutions in Lemma `\label{lem:upper-lower-simple}` even when
`charPoly c D β` has three distinct real roots `λ₁ < λ₂ < 0 < λ₃` (so `-G > 0`). -/
theorem erratum_lowerSolution_converse_fails :
    ∃ (c D β τ K : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β) (hτ : 0 ≤ τ)
      (f : HistorySpace τ → ℝ) (_hC1 : CondC1 hτ K f) (_hC2 : CondC2 c hc hτ K β f)
      (hC3 : CondC3 c hc hτ K β f) (lam₁ lam₂ lam₃ : ℝ),
      lam₁ < lam₂ ∧ lam₂ < 0 ∧ 0 < lam₃ ∧
      charPoly c D β (lam₁ : ℂ) = 0 ∧
      charPoly c D β (lam₂ : ℂ) = 0 ∧
      charPoly c D β (lam₃ : ℂ) = 0 ∧
      ∃ (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
        (∀ t : ℝ, ϕ t ≤ F_op c D β hc hD hβ hτ K f hC3 ϕ hmem.1.continuous hbound t) ∧
        ¬ IsLowerSolution c D hc hτ f ϕ :=
  not_lowerSolution_of_le_F_counterexample

end Erratum2

/-! ### Erratum 3: Non-Closedness of `Γ` in `B_μ(ℝ, ℝ)` for `μ > 0` -/

section Erratum3

/-- Lemma `\label{Banach}`(2) fails in `B_μ(ℝ, ℝ)` for every `μ > 0` and `K > 0`:
the shifted ramp sequence `ϕ_n(ξ) = max 0 (min K (K (ξ - n)))` lies in `Γ` for every `n`,
converges to `0` in `B_μ(ℝ, ℝ)`, while `0 ∉ Γ`. -/
theorem erratum_gamma_not_closed_in_weighted_space {μ K : ℝ} (hμ : 0 < μ) (hK : 0 < K) :
    ∃ ϕ : ℕ → B_mu μ,
      (∀ n : ℕ, (ϕ n : ℝ → ℝ) = fun ξ ↦ max 0 (min K (K * (ξ - (n : ℝ))))) ∧
      (∀ n : ℕ, (ϕ n : ℝ → ℝ) ∈ Gamma K) ∧
      Filter.Tendsto ϕ Filter.atTop (nhds (0 : B_mu μ)) ∧
      ((0 : B_mu μ) : ℝ → ℝ) ∉ Gamma K ∧
      ¬ IsClosed {u : B_mu μ | (u : ℝ → ℝ) ∈ Gamma K} := by
  let fn : ℕ → ℝ → ℝ := fun n ξ ↦ max 0 (min K (K * (ξ - (n : ℝ))))
  have hcont : ∀ n : ℕ, Continuous (fn n) := fun n ↦
    continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hbounds : ∀ (n : ℕ) (ξ : ℝ), 0 ≤ fn n ξ ∧ fn n ξ ≤ K := fun n ξ ↦
    ⟨le_max_left 0 _, max_le hK.le (min_le_left K _)⟩
  let ϕ : ℕ → B_mu μ := fun n ↦
    Dynamics.ExpWeightedMap.mkOfBound (fn n) (hcont n) K fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbounds n ξ).1]
      have hexp : Real.exp (-μ * |ξ|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg ξ])
      exact (mul_le_mul_of_nonneg_left (hbounds n ξ).2 (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left hK.le hexp)
  have hmem : ∀ n : ℕ, (ϕ n : ℝ → ℝ) ∈ Gamma K := by
    intro n
    rw [mem_gamma_iff]
    refine ⟨hcont n, ?_, ?_, ?_⟩
    · intro x y hxy
      exact max_le_max_left 0 (min_le_min_left K (mul_le_mul_of_nonneg_left (by linarith) hK.le))
    · have hev : fn n =ᶠ[Filter.atBot] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_le_atBot (n : ℝ)] with ξ hξ
        have hmul : K * (ξ - (n : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith)
        dsimp [fn]
        rw [min_eq_right (hmul.trans hK.le), max_eq_left hmul]
      exact tendsto_const_nhds.congr' hev.symm
    · have hev : fn n =ᶠ[Filter.atTop] fun _ ↦ K := by
        filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with ξ hξ
        have hmul : K ≤ K * (ξ - (n : ℝ)) := by nlinarith
        dsimp [fn]
        rw [min_eq_left hmul, max_eq_right hK.le]
      exact tendsto_const_nhds.congr' hev.symm
  have htend : Filter.Tendsto ϕ Filter.atTop (nhds (0 : B_mu μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖ϕ n - 0‖ ≤ K * Real.exp (-μ * (n : ℝ)) := by
      intro n
      rw [sub_zero, Dynamics.ExpWeightedMap.norm_le]
      intro ξ
      change Real.exp (-μ * |ξ|) * |fn n ξ| ≤ K * Real.exp (-μ * (n : ℝ))
      rcases le_total ξ (n : ℝ) with hξ | hξ
      · have hmul : K * (ξ - (n : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith)
        have hfn0 : fn n ξ = 0 := by
          dsimp [fn]
          rw [min_eq_right (hmul.trans hK.le), max_eq_left hmul]
        rw [hfn0, abs_zero, mul_zero]
        positivity
      · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have habs : |ξ| = ξ := abs_of_nonneg (hn0.trans hξ)
        have hexp : Real.exp (-μ * |ξ|) ≤ Real.exp (-μ * (n : ℝ)) := by
          rw [habs]
          exact Real.exp_le_exp.2 (by nlinarith)
        have hfn_abs : |fn n ξ| ≤ K := by
          rw [abs_of_nonneg (hbounds n ξ).1]
          exact (hbounds n ξ).2
        rw [mul_comm K]
        exact mul_le_mul hexp hfn_abs (abs_nonneg _) (Real.exp_pos _).le
    have hlim : Filter.Tendsto (fun n : ℕ ↦ K * Real.exp (-μ * (n : ℝ))) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-μ * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hμ))
      simpa using hexp.const_mul K
    exact squeeze_zero (fun n ↦ norm_nonneg _) hnorm_le hlim
  have hnotmem : ((0 : B_mu μ) : ℝ → ℝ) ∉ Gamma K := by
    intro h0
    rw [mem_gamma_iff] at h0
    have h0_coe : ((0 : B_mu μ) : ℝ → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0_coe] at h0
    have hK0 : (0 : ℝ) = K := tendsto_nhds_unique tendsto_const_nhds h0.2.2.2
    linarith
  refine ⟨ϕ, fun _ ↦ rfl, hmem, htend, hnotmem, fun hclosed ↦ ?_⟩
  exact hnotmem (hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem))

end Erratum3

/-! ### Erratum 5: Non-Delayed Characteristic Roots in Lemma `\label{nondelay root}` -/

section Erratum5

/-- Lemma `\label{nondelay root}` (lines 1782–1791) asserts that `Δ₀(λ) = cλ³ + Dλ² - cλ + 1`
always possesses two positive real roots for `c, D > 0` without a negative-minimum condition.
For `(c, D) = (1, 1)`, `Δ₀(λ) ≥ 22 / 27 > 0` for all `λ ≥ 0`, so no positive root exists. -/
theorem erratum_nondelay_root_counterexample :
    (∀ lam : ℝ, 0 ≤ lam → 22 / 27 ≤ charPolyZeroReal 1 1 lam) ∧
    ¬ ∃ lam : ℝ, 0 ≤ lam ∧ charPolyZeroReal 1 1 lam = 0 := by
  refine ⟨fun _ hlam ↦ charPolyZero_c1_D1_pos_on_nonneg hlam, ?_⟩
  rintro ⟨lam, hlam, hroot⟩
  have hpos := charPolyZero_c1_D1_pos_on_nonneg hlam
  linarith

end Erratum5

/-! ### Erratum 6: Multiple Negative Real Roots for Positive Delay in Lemma `\label{root1}` -/

section Erratum6

/-- Lemma `\label{root1}` (lines 1810–1813) claims that for small `r > 0`, `Δ_r(λ)` has a
unique negative real root. For `(c, D, r) = (4, 1, 1 / 100)`, the exponential term `e^{-λ / 100}`
overtakes `4λ³` as `λ → -∞`, yielding at least two distinct negative real roots
`lam₁ < lam₂ < 0`. -/
theorem erratum_delay_multiple_negative_roots :
    ∃ lam₁ lam₂ : ℝ, lam₁ < lam₂ ∧ lam₂ < 0 ∧
      charDelayReal 4 1 (1 / 100) lam₁ = 0 ∧
      charDelayReal 4 1 (1 / 100) lam₂ = 0 := by
  have hcont : Continuous (charDelayReal 4 1 (1 / 100)) := continuous_charDelayReal 4 1 (1 / 100)
  have hneg1 : 0 < charDelayReal 4 1 (1 / 100) (-1) := by
    simp only [charDelayReal_apply]
    have hexp : 0 < Real.exp (-(-1 : ℝ) * (1 / 100)) := Real.exp_pos _
    linarith
  have hneg32 : charDelayReal 4 1 (1 / 100) (-(3 / 2)) < 0 := by
    simp only [charDelayReal_apply]
    have hexp : Real.exp (-(-(3 / 2 : ℝ)) * (1 / 100)) < 3 := by
      have hle : -(-(3 / 2 : ℝ)) * (1 / 100) ≤ 1 := by norm_num
      exact (Real.exp_le_exp.2 hle).trans_lt Real.exp_one_lt_three
    linarith
  have hneg4000 : 0 < charDelayReal 4 1 (1 / 100) (-4000) := by
    simp only [charDelayReal_apply]
    have hexp : (256000000000 : ℝ) < Real.exp (-(-4000 : ℝ) * (1 / 100)) := by
      rw [show -(-4000 : ℝ) * (1 / 100) = (40 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h1 : (256000000000 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      have h2 : (2 : ℝ) ^ 40 < Real.exp 1 ^ 40 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by positivity) (by decide)
      linarith
    linarith
  have hzero2 : (0 : ℝ) ∈ Set.Icc (charDelayReal 4 1 (1 / 100) (-(3 / 2)))
      (charDelayReal 4 1 (1 / 100) (-1)) :=
    ⟨hneg32.le, hneg1.le⟩
  obtain ⟨lam₂, hlam₂_mem, hlam₂_root⟩ :=
    intermediate_value_Icc (by norm_num : (-(3 / 2 : ℝ)) ≤ -1) hcont.continuousOn hzero2
  have hzero1 : (0 : ℝ) ∈ Set.Icc (charDelayReal 4 1 (1 / 100) (-(3 / 2)))
      (charDelayReal 4 1 (1 / 100) (-4000)) :=
    ⟨hneg32.le, hneg4000.le⟩
  obtain ⟨lam₁, hlam₁_mem, hlam₁_root⟩ :=
    intermediate_value_Icc' (by norm_num : (-4000 : ℝ) ≤ -(3 / 2)) hcont.continuousOn hzero1
  have hlam₁_lt : lam₁ < -(3 / 2) := by
    rcases lt_or_eq_of_le hlam₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hlam₂_gt : -(3 / 2) < lam₂ := by
    rcases lt_or_eq_of_le hlam₂_mem.1 with hlt | hEq
    · exact hlt
    · rw [← hEq] at hlam₂_root
      linarith
  exact ⟨lam₁, lam₂, hlam₁_lt.trans hlam₂_gt, lt_of_le_of_lt hlam₂_mem.2 (by norm_num),
    hlam₁_root, hlam₂_root⟩

end Erratum6

/-! ### Erratum 7: Global Lipschitz Failure in `(C2)` for Delayed Logistic Reaction -/

section Erratum7

/-- For any `τ ≥ 0`, `delayedLogisticReaction τ hτ` fails to be globally Lipschitz on
`HistorySpace τ = C([-τ, 0], ℝ)`: evaluating on constant histories `n` and `n + 1` gives
`dist = 1` while `|f(n + 1) - f(n)| = 2 * n`. Consequently `(C2)` fails on all of `C([-τ, 0], ℝ)`,
whereas the `[0, 1]`-clamped functional `delayedLogisticReactionClamped τ hτ` satisfies
`(C1)`–`(C3)`. -/
theorem erratum_delayedLogistic_not_globally_lipschitz {τ : ℝ} (hτ : 0 ≤ τ) :
    (¬ ∃ L : NNReal, LipschitzWith L (delayedLogisticReaction τ hτ)) ∧
    (∀ (c : ℝ) (hc : 0 < c) (β : ℝ),
      ¬ CondC2 c hc hτ 1 β (delayedLogisticReaction τ hτ)) := by
  have hnot_lip : ¬ ∃ L : NNReal, LipschitzWith L (delayedLogisticReaction τ hτ) := by
    rintro ⟨L, hL⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((L : ℝ) / 2)
    let φ : HistorySpace τ := ContinuousMap.const _ ((n : ℝ) + 1)
    let ψ : HistorySpace τ := ContinuousMap.const _ (n : ℝ)
    have hdist : dist φ ψ ≤ 1 := by
      rw [ContinuousMap.dist_le zero_le_one]
      intro s
      simp only [φ, ψ, ContinuousMap.const_apply, Real.dist_eq]
      norm_num
    have hlip := hL.dist_le_mul φ ψ
    have hdiff : dist (delayedLogisticReaction τ hτ φ) (delayedLogisticReaction τ hτ ψ) =
        2 * (n : ℝ) := by
      simp only [delayedLogisticReaction_apply, φ, ψ, ContinuousMap.const_apply, Real.dist_eq]
      have hid : ((n : ℝ) + 1) * (1 - ((n : ℝ) + 1)) - (n : ℝ) * (1 - (n : ℝ)) =
          -(2 * (n : ℝ)) := by ring
      rw [hid, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdiff] at hlip
    have hbound : 2 * (n : ℝ) ≤ (L : ℝ) := hlip.trans (mul_le_of_le_one_right L.coe_nonneg hdist)
    linarith
  exact ⟨hnot_lip, fun c hc β hC2 ↦ let ⟨L, _, hL⟩ := hC2.1; hnot_lip ⟨L, hL⟩⟩

end Erratum7

end Papers.arxiv_2510_22349

end
