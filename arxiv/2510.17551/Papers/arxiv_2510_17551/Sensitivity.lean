module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.BangBangAndGrid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sensitivity Analysis and Envelope Formula

Section 9 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `scalarOptVal`, `scalarOptVal_eq_relaxed`: scalarized optimal value function
  `J_λ^⋆ = inf_π (T(π) + λ R(π))` and zero relaxation gap.
* `concaveOn_scalarOptVal`, `monotoneOn_scalarOptVal`, `lipschitzOnWith_scalarOptVal_Ici`,
  `lipschitzOnWith_scalarOptVal`, `absolutelyContinuousOnInterval_scalarOptVal`: concavity,
  monotonicity, global and bounded-interval Lipschitz regularity, and local absolute continuity
  of `J_λ^⋆` on `[0, ∞)`.
* `scalarOptVal_superdiff_bounds`, `hasDerivAt_scalarOptVal_of_differentiableAt`,
  `ae_hasDerivAt_scalarOptVal`: superdifferential envelope bounds, Danskin derivative identity at
  differentiability points, and almost-everywhere envelope formula `dJ_λ^⋆ / dλ = R_λ`
  (`prop:envelope`).
* `optimal_horizon_mono_totalRisk_anti`, `frontier_slope_identity`, `frontier_slope_chain_rule`:
  monotonicity of optimal `(T_λ, R_λ)` in `λ` and efficient-frontier slope identity
  `dT_λ / dR_λ = -λ` (`prop:envelope`).

## Source correspondence

* `main.tex`: Section 9 (`sec:sensitivity`, `prop:envelope`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

private lemma isScalarOptimal_iff {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam : ℝ} {p : PureProfile m} :
    IsScalarOptimal lam p ↔ ∀ q : PureProfile m, p.scalarCost lam ≤ q.scalarCost lam :=
  Iff.rfl

/-! ## Scalarized Optimal Value Function and Zero Relaxation Gap -/

/-- Scalarized optimal value `J_λ^⋆ = inf_π (T(π) + λ R(π))` over admissible pure profiles
(`sec:sensitivity`, `prop:envelope`). -/
noncomputable def scalarOptVal {G : Type*} (m : DecompressionModel G)
    [MeasurableSpace G] (lam : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v}

/-- Defining equality for `scalarOptVal`. -/
theorem scalarOptVal_def {G : Type*} (m : DecompressionModel G)
    [MeasurableSpace G] (lam : ℝ) :
    scalarOptVal m lam = sInf {v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v} := by
  unfold scalarOptVal; rfl

/-- For `0 ≤ λ`, the scalarized cost set is bounded below by `noStopTransitHorizon m`
(and hence by `0`). -/
theorem scalarOptVal_bddBelow {G : Type*} [MeasurableSpace G]
    (m : DecompressionModel G) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow {v : ℝ | ∃ p : PureProfile m, p.scalarCost lam = v} :=
  ⟨noStopTransitHorizon m, fun _ ⟨p, hp⟩ => hp ▸ by
    rw [noStopTransitHorizon_def]
    exact p.horizon_ge_transit.trans (p.horizon_le_scalarCost hlam)⟩

/-- Upper bound `J_λ^⋆ ≤ J_λ(p)` for any admissible pure profile `p` (`0 ≤ λ`). -/
theorem scalarOptVal_le_pure {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam : ℝ} (hlam : 0 ≤ lam) (p : PureProfile m) :
    scalarOptVal m lam ≤ p.scalarCost lam := by
  rw [scalarOptVal_def]
  exact csInf_le (scalarOptVal_bddBelow m hlam) ⟨p, rfl⟩

/-- Lower bound `noStopTransitHorizon m ≤ J_λ^⋆` for `0 ≤ λ`. -/
theorem noStopTransitHorizon_le_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) {lam : ℝ} (hlam : 0 ≤ lam) :
    noStopTransitHorizon m ≤ scalarOptVal m lam := by
  rw [scalarOptVal_def]
  refine le_csInf ⟨(noHoldProfile m).scalarCost lam, noHoldProfile m, rfl⟩ ?_
  intro _ ⟨p, hp⟩
  rw [← hp, noStopTransitHorizon_def]
  exact p.horizon_ge_transit.trans (p.horizon_le_scalarCost hlam)

/-- Attainment equality `J_λ^⋆ = J_λ(p)` whenever `p` is scalar optimal (`0 ≤ λ`). -/
theorem scalarOptVal_eq_of_isScalarOptimal {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam : ℝ} (hlam : 0 ≤ lam) {p : PureProfile m}
    (hp : IsScalarOptimal lam p) :
    scalarOptVal m lam = p.scalarCost lam := by
  refine le_antisymm (scalarOptVal_le_pure hlam p) ?_
  rw [scalarOptVal_def]
  exact le_csInf ⟨p.scalarCost lam, p, rfl⟩ fun _ ⟨q, hq⟩ =>
    hq ▸ isScalarOptimal_iff.mp hp q

/-- `scalarOptVal` coincides with the infimum over relaxed decompression profiles for `0 ≤ λ`
(`lem:existence`, `thm:gas-envelope`). -/
theorem scalarOptVal_eq_relaxed {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) {lam : ℝ} (hlam : 0 ≤ lam) :
    scalarOptVal m lam = sInf {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v} := by
  classical
  have hbdd_rel : BddBelow {v : ℝ | ∃ p : RelaxedProfile m, p.scalarCost lam = v} :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨(noHoldEnvelopeProfile m).toRelaxed.scalarCost lam,
      (noHoldEnvelopeProfile m).toRelaxed, rfl⟩ fun _ ⟨p, hp⟩ => ?_
    obtain ⟨pPure, _, _, _, _, hcost, _⟩ := toEnvelope_of_relaxed p
    exact (scalarOptVal_le_pure hlam pPure).trans (hp ▸ hcost hlam)
  · rw [scalarOptVal_def]
    refine le_csInf ⟨(noHoldEnvelopeProfile m).scalarCost lam,
      noHoldEnvelopeProfile m, rfl⟩ fun _ ⟨p, hp⟩ => ?_
    exact hp ▸ p.toRelaxed_scalarCost lam ▸ csInf_le hbdd_rel ⟨p.toRelaxed, rfl⟩

/-! ## Concavity, Monotonicity, and Lipschitz Regularity -/

/-- `J_λ^⋆` is concave on `[0, ∞)` as the pointwise infimum of affine functions (`prop:envelope`).
-/
theorem concaveOn_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    ConcaveOn ℝ (Set.Ici 0) (scalarOptVal m) := by
  refine ⟨convex_Ici 0, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab => ?_⟩
  have hlam : 0 ≤ a * lam₁ + b * lam₂ :=
    add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)
  rw [scalarOptVal_def]
  refine le_csInf ⟨(noHoldProfile m).scalarCost (a * lam₁ + b * lam₂),
    noHoldProfile m, rfl⟩ fun _ ⟨p, hp⟩ => ?_
  have h1 := scalarOptVal_le_pure hlam₁ p
  have h2 := scalarOptVal_le_pure hlam₂ p
  rw [← hp, pure_scalarCost_eq]
  rw [pure_scalarCost_eq] at h1 h2
  simp only [smul_eq_mul]
  calc
    a * scalarOptVal m lam₁ + b * scalarOptVal m lam₂
        ≤ a * (p.horizon + lam₁ * p.totalRisk) + b * (p.horizon + lam₂ * p.totalRisk) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * p.horizon + (a * lam₁ + b * lam₂) * p.totalRisk := by ring
    _ = p.horizon + (a * lam₁ + b * lam₂) * p.totalRisk := by rw [hab, one_mul]

/-- `J_λ^⋆` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    MonotoneOn (scalarOptVal m) (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ h12
  rw [scalarOptVal_def]
  refine le_csInf ⟨(noHoldProfile m).scalarCost lam₂, noHoldProfile m, rfl⟩ fun _ ⟨p, hp⟩ => ?_
  have h1 := scalarOptVal_le_pure hlam₁ p
  rw [pure_scalarCost_eq] at h1
  rw [← hp, pure_scalarCost_eq]
  exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right h12 p.totalRisk_nonneg) _)

/-- The no-hold baseline profile `noHoldProfile m` is scalar optimal at `λ = 0`. -/
theorem noHoldProfile_isScalarOptimal_zero {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    IsScalarOptimal 0 (noHoldProfile m) := by
  rw [isScalarOptimal_iff]
  intro q
  rw [pure_scalarCost_eq, pure_scalarCost_eq, zero_mul, zero_mul, add_zero, add_zero,
    noHoldProfile_horizon]
  exact q.horizon_ge_transit

/-- The no-hold minimum-inert envelope profile `noHoldEnvelopeProfile m` is scalar optimal at
`λ = 0`. -/
theorem noHoldEnvelopeProfile_isScalarOptimal_zero {G : Type*} [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (m : DecompressionModel G) :
    IsScalarOptimal 0 (noHoldEnvelopeProfile m) := by
  rw [isScalarOptimal_iff]
  intro q
  rw [pure_scalarCost_eq, pure_scalarCost_eq, zero_mul, zero_mul, add_zero, add_zero,
    noHoldEnvelopeProfile_horizon, noStopTransitHorizon_def]
  exact q.horizon_ge_transit

/-- Exact value of `scalarOptVal` at `λ = 0`. -/
@[simp]
theorem scalarOptVal_zero {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    scalarOptVal m 0 = noStopTransitHorizon m := by
  rw [scalarOptVal_eq_of_isScalarOptimal le_rfl (noHoldProfile_isScalarOptimal_zero m),
    pure_scalarCost_eq, zero_mul, add_zero, noHoldProfile_horizon, noStopTransitHorizon_def]

/-- For every `λ > 0`, every scalar-optimal profile has total risk bounded by
`(noHoldEnvelopeProfile m).totalRisk`. -/
theorem totalRisk_le_noHoldEnvelope_of_isScalarOptimal {G : Type*} [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {m : DecompressionModel G}
    {lam : ℝ} (hlam : 0 < lam) {p : PureProfile m} (hp : IsScalarOptimal lam p) :
    p.totalRisk ≤ (noHoldEnvelopeProfile m).totalRisk := by
  have hcost := isScalarOptimal_iff.mp hp (noHoldEnvelopeProfile m)
  rw [pure_scalarCost_eq, pure_scalarCost_eq, noHoldEnvelopeProfile_horizon,
    noStopTransitHorizon_def] at hcost
  have hmul : lam * p.totalRisk ≤ lam * (noHoldEnvelopeProfile m).totalRisk := by
    linarith [p.horizon_ge_transit]
  exact le_of_mul_le_mul_left hmul hlam

private lemma scalarOptVal_sub_le_of_horizon_eq {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) (p₀ : PureProfile m) (hp₀ : p₀.horizon = noStopTransitHorizon m)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) :
    scalarOptVal m lam₂ - scalarOptVal m lam₁ ≤ p₀.totalRisk * (lam₂ - lam₁) := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  have hlam₂ : 0 < lam₂ := hlam₁.trans_lt hlt
  have hconc := (concaveOn_scalarOptVal m).2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hlam₂.le
    (div_nonneg (sub_nonneg.mpr h12) hlam₂.le) (div_nonneg hlam₁ hlam₂.le)
    (by field_simp; ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hconc
  rw [div_mul_cancel₀ _ hlam₂.ne'] at hconc
  have hJ2 : scalarOptVal m lam₂ ≤ scalarOptVal m 0 + lam₂ * p₀.totalRisk := by
    have hle := scalarOptVal_le_pure hlam₂.le p₀
    rwa [pure_scalarCost_eq, hp₀, ← scalarOptVal_zero m] at hle
  have heq : (lam₂ - lam₁) / lam₂ * scalarOptVal m 0 + lam₁ / lam₂ * scalarOptVal m lam₂ =
      scalarOptVal m lam₂ - (lam₂ - lam₁) / lam₂ * (scalarOptVal m lam₂ - scalarOptVal m 0) := by
    field_simp; ring
  calc
    scalarOptVal m lam₂ - scalarOptVal m lam₁
        ≤ (lam₂ - lam₁) / lam₂ * (scalarOptVal m lam₂ - scalarOptVal m 0) := by linarith
    _ ≤ (lam₂ - lam₁) / lam₂ * (lam₂ * p₀.totalRisk) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hJ2)
        (div_nonneg (sub_nonneg.mpr h12) hlam₂.le)
    _ = p₀.totalRisk * (lam₂ - lam₁) := by field_simp

private lemma lipschitzOnWith_scalarOptVal_Ici_of_horizon_eq {G : Type*} [Finite G]
    [MeasurableSpace G] (m : DecompressionModel G) (p₀ : PureProfile m)
    (hp₀ : p₀.horizon = noStopTransitHorizon m) :
    LipschitzOnWith p₀.totalRisk.toNNReal (scalarOptVal m) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro lam₁ hlam₁ lam₂ hlam₂
  wlog h12 : lam₁ ≤ lam₂ generalizing lam₁ lam₂
  · rw [dist_comm, dist_comm lam₁ lam₂]
    exact this lam₂ hlam₂ lam₁ hlam₁ (le_of_not_ge h12)
  have hmono := monotoneOn_scalarOptVal m hlam₁ hlam₂ h12
  have hsub := scalarOptVal_sub_le_of_horizon_eq m p₀ hp₀ hlam₁ h12
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm lam₁ lam₂,
    abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr h12),
    Real.coe_toNNReal _ p₀.totalRisk_nonneg]
  exact hsub

/-- Increment bound `J_{λ₂}^⋆ - J_{λ₁}^⋆ ≤ R(π₀) * (λ₂ - λ₁)` for `0 ≤ λ₁ ≤ λ₂`. -/
theorem scalarOptVal_sub_le {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) :
    scalarOptVal m lam₂ - scalarOptVal m lam₁ ≤
      (noHoldEnvelopeProfile m).totalRisk * (lam₂ - lam₁) :=
  scalarOptVal_sub_le_of_horizon_eq m (noHoldEnvelopeProfile m)
    (noHoldEnvelopeProfile_horizon m) hlam₁ h12

/-- `J_λ^⋆` is globally `(noHoldEnvelopeProfile m).totalRisk`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_scalarOptVal_Ici {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) :
    LipschitzOnWith (noHoldEnvelopeProfile m).totalRisk.toNNReal (scalarOptVal m) (Set.Ici 0) :=
  lipschitzOnWith_scalarOptVal_Ici_of_horizon_eq m (noHoldEnvelopeProfile m)
    (noHoldEnvelopeProfile_horizon m)

/-- `J_λ^⋆` is `(noHoldEnvelopeProfile m).totalRisk`-Lipschitz on every bounded interval
`[0, L_bar]` (`prop:envelope`). -/
theorem lipschitzOnWith_scalarOptVal {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : DecompressionModel G) (L_bar : ℝ) :
    LipschitzOnWith (noHoldEnvelopeProfile m).totalRisk.toNNReal (scalarOptVal m)
      (Set.Icc 0 L_bar) :=
  (lipschitzOnWith_scalarOptVal_Ici m).mono fun _ hx => hx.1

/-- `J_λ^⋆` is continuous on `[0, ∞)`. -/
theorem continuousOn_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    ContinuousOn (scalarOptVal m) (Set.Ici 0) :=
  (lipschitzOnWith_scalarOptVal_Ici_of_horizon_eq m (noHoldProfile m)
    (by rw [noHoldProfile_horizon, noStopTransitHorizon_def])).continuousOn

/-- `J_λ^⋆` is locally absolutely continuous on `[0, ∞)`, i.e., absolutely continuous on every
compact subinterval `[a, b] ⊆ [0, ∞)` (`prop:envelope`). -/
theorem absolutelyContinuousOnInterval_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (scalarOptVal m) a b :=
  ((lipschitzOnWith_scalarOptVal_Ici_of_horizon_eq m (noHoldProfile m)
      (by rw [noHoldProfile_horizon, noStopTransitHorizon_def])).mono fun _ hx =>
    (le_min ha hb).trans (Set.mem_uIcc.mp hx |> fun h =>
      h.elim (fun hm => min_le_of_left_le hm.1) fun hm => min_le_of_right_le hm.1)
    ).absolutelyContinuousOnInterval

/-! ## Envelope Identity, Monotonicity, and Frontier Slope (`prop:envelope`) -/

/-- Superdifferential upper bound `J_{λ'}^⋆ ≤ J_λ^⋆ + (λ' - λ) R(p)` for any optimal profile `p`
at `λ` (`0 ≤ λ, λ'`). -/
theorem scalarOptVal_superdiff_bounds {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    {p : PureProfile m} (hp : IsScalarOptimal lam p) :
    scalarOptVal m lam' ≤ scalarOptVal m lam + (lam' - lam) * p.totalRisk := by
  have h1 := scalarOptVal_le_pure hlam' p
  have h2 := scalarOptVal_eq_of_isScalarOptimal hlam hp
  rw [pure_scalarCost_eq] at h1 h2
  linarith

/-- Two-sided superdifferential bounds between optimal profiles `p` at `λ` and `p'` at `λ'`. -/
theorem scalarOptVal_sub_bounds {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    {p p' : PureProfile m} (hp : IsScalarOptimal lam p) (hp' : IsScalarOptimal lam' p') :
    (lam' - lam) * p'.totalRisk ≤ scalarOptVal m lam' - scalarOptVal m lam ∧
      scalarOptVal m lam' - scalarOptVal m lam ≤ (lam' - lam) * p.totalRisk := by
  have h_hi := scalarOptVal_superdiff_bounds hlam hlam' hp
  have h_lo := scalarOptVal_superdiff_bounds hlam' hlam hp'
  exact ⟨by linarith, by linarith⟩

/-- Danskin's envelope formula: at every `λ > 0` where `J_λ^⋆` is differentiable, every
scalar-optimal profile `p` at `λ` satisfies `HasDerivAt (scalarOptVal m) p.totalRisk λ`
(`prop:envelope`). -/
theorem hasDerivAt_scalarOptVal_of_differentiableAt {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam : ℝ} (hlam : 0 < lam)
    (hd : DifferentiableAt ℝ (scalarOptVal m) lam) {p : PureProfile m}
    (hp : IsScalarOptimal lam p) :
    HasDerivAt (scalarOptVal m) p.totalRisk lam := by
  have hR := hd.hasDerivAt.tendsto_slope_zero_right
  have hL := hd.hasDerivAt.tendsto_slope_zero_left
  have h_le : deriv (scalarOptVal m) lam ≤ p.totalRisk := by
    refine le_of_tendsto hR ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsup := scalarOptVal_superdiff_bounds hlam.le (add_pos hlam ht).le hp
    have hmul : t⁻¹ * (scalarOptVal m (lam + t) - scalarOptVal m lam) ≤
        t⁻¹ * (t * p.totalRisk) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr ht).le
    simpa only [smul_eq_mul, inv_mul_cancel_left₀ ht.ne'] using hmul
  have h_ge : p.totalRisk ≤ deriv (scalarOptVal m) lam := by
    refine ge_of_tendsto hL ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hlam)] with t ht
    have hpos : 0 < lam + t := by linarith [ht.1]
    have hsup := scalarOptVal_superdiff_bounds hlam.le hpos.le hp
    have hinv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht.2
    have hmul : t⁻¹ * (t * p.totalRisk) ≤
        t⁻¹ * (scalarOptVal m (lam + t) - scalarOptVal m lam) :=
      mul_le_mul_of_nonpos_left (by linarith) hinv_neg.le
    simpa only [smul_eq_mul, inv_mul_cancel_left₀ ht.2.ne] using hmul
  have heq : deriv (scalarOptVal m) lam = p.totalRisk := le_antisymm h_le h_ge
  exact heq ▸ hd.hasDerivAt

/-- At any differentiability point `λ > 0`, all scalar-optimal profiles share the exact same
horizon and total risk (`prop:envelope`). -/
theorem outcome_eq_of_differentiableAt {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam : ℝ} (hlam : 0 < lam)
    (hd : DifferentiableAt ℝ (scalarOptVal m) lam) {p₁ p₂ : PureProfile m}
    (hp₁ : IsScalarOptimal lam p₁) (hp₂ : IsScalarOptimal lam p₂) :
    p₁.totalRisk = p₂.totalRisk ∧ p₁.horizon = p₂.horizon := by
  have hR : p₁.totalRisk = p₂.totalRisk :=
    (hasDerivAt_scalarOptVal_of_differentiableAt hlam hd hp₁).unique
      (hasDerivAt_scalarOptVal_of_differentiableAt hlam hd hp₂)
  have hJ1 := scalarOptVal_eq_of_isScalarOptimal hlam.le hp₁
  have hJ2 := scalarOptVal_eq_of_isScalarOptimal hlam.le hp₂
  rw [pure_scalarCost_eq] at hJ1 hJ2
  rw [hR] at hJ1
  exact ⟨hR, by linarith⟩

/-- `J_λ^⋆` is differentiable almost everywhere on `(0, ∞)`. -/
theorem ae_differentiableAt_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) :
    ∀ᵐ lam ∂volume.restrict (Set.Ioi 0), DifferentiableAt ℝ (scalarOptVal m) lam := by
  have hmono : MonotoneOn (scalarOptVal m) (Set.Ioi 0) :=
    (monotoneOn_scalarOptVal m).mono Set.Ioi_subset_Ici_self
  have hdw := hmono.ae_differentiableWithinAt measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hdw] with lam hlam hd
  exact hd.differentiableAt (isOpen_Ioi.mem_nhds hlam)

/-- Almost-everywhere envelope identity `d/dλ J_λ^⋆ = R(p_λ)` on `(0, ∞)` for any optimal
profile selection `λ ↦ p λ` (`prop:envelope`). -/
theorem ae_hasDerivAt_scalarOptVal {G : Type*} [Finite G] [MeasurableSpace G]
    {m : DecompressionModel G} (p : ℝ → PureProfile m)
    (hp : ∀ lam ∈ Set.Ioi 0, IsScalarOptimal lam (p lam)) :
    ∀ᵐ lam ∂volume.restrict (Set.Ioi 0),
      HasDerivAt (scalarOptVal m) (p lam).totalRisk lam := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_differentiableAt_scalarOptVal m] with lam hlam hd
  exact hasDerivAt_scalarOptVal_of_differentiableAt hlam hd (hp lam hlam)

/-- Integral recovery of `J_λ^⋆` from the risk selection `(p λ).totalRisk` on `[a, b] ⊆ [0, ∞)`
(`prop:envelope`). -/
theorem scalarOptVal_sub_eq_integral {G : Type*} [Finite G] [MeasurableSpace G]
    {m : DecompressionModel G} (p : ℝ → PureProfile m)
    (hp : ∀ lam ∈ Set.Ioi 0, IsScalarOptimal lam (p lam)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    scalarOptVal m b - scalarOptVal m a = ∫ lam in a..b, (p lam).totalRisk := by
  have hae : ∀ᵐ lam, lam ∈ Set.uIoc a b →
      HasDerivAt (scalarOptVal m) (p lam).totalRisk lam := by
    have h1 := (ae_restrict_iff' measurableSet_Ioi).mp (ae_hasDerivAt_scalarOptVal p hp)
    filter_upwards [h1] with lam hlam hm
    have hIoc : lam ∈ Set.Ioc a b := Set.uIoc_of_le hab ▸ hm
    exact hlam (lt_of_le_of_lt ha hIoc.1)
  have hac := absolutelyContinuousOnInterval_scalarOptVal m ha (ha.trans hab)
  exact (hac.integral_eq_sub_of_ae_hasDerivAt hae).symm

/-- Derivative `deriv (scalarOptVal m)` is antitone on differentiability points in `(0, ∞)`. -/
theorem deriv_scalarOptVal_anti {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (h12 : lam₁ ≤ lam₂)
    (hd₁ : DifferentiableAt ℝ (scalarOptVal m) lam₁)
    (hd₂ : DifferentiableAt ℝ (scalarOptVal m) lam₂) :
    deriv (scalarOptVal m) lam₂ ≤ deriv (scalarOptVal m) lam₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · rfl
  have hconc := concaveOn_scalarOptVal m
  exact (hconc.le_slope_of_hasDerivAt hlam₁.le (hlam₁.le.trans h12) hlt hd₂.hasDerivAt).trans
    (hconc.slope_le_of_hasDerivAt hlam₁.le (hlam₁.le.trans h12) hlt hd₁.hasDerivAt)

/-- Optimal horizon is nondecreasing and optimal total risk is nonincreasing in `λ`
(`prop:envelope`). -/
theorem optimal_horizon_mono_totalRisk_anti {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (h12 : lam₁ < lam₂)
    {p₁ p₂ : PureProfile m} (hp₁ : IsScalarOptimal lam₁ p₁)
    (hp₂ : IsScalarOptimal lam₂ p₂) :
    p₂.totalRisk ≤ p₁.totalRisk ∧ p₁.horizon ≤ p₂.horizon := by
  have hopt₁ := isScalarOptimal_iff.mp hp₁ p₂
  have hopt₂ := isScalarOptimal_iff.mp hp₂ p₁
  rw [pure_scalarCost_eq, pure_scalarCost_eq] at hopt₁ hopt₂
  have hsum : (lam₂ - lam₁) * p₂.totalRisk ≤ (lam₂ - lam₁) * p₁.totalRisk := by linarith
  have hrisk : p₂.totalRisk ≤ p₁.totalRisk :=
    le_of_mul_le_mul_left hsum (sub_pos.mpr h12)
  have hmul : lam₁ * p₂.totalRisk ≤ lam₁ * p₁.totalRisk :=
    mul_le_mul_of_nonneg_left hrisk hlam₁
  exact ⟨hrisk, by linarith⟩

/-- Any scalar-optimal profile selection `λ ↦ p λ` on `[0, ∞)` has nondecreasing horizon and
nonincreasing risk (`prop:envelope`). -/
theorem optimalSelection_mono_anti {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} (p : ℝ → PureProfile m)
    (hp : ∀ lam ∈ Set.Ici 0, IsScalarOptimal lam (p lam)) :
    MonotoneOn (fun lam => (p lam).horizon) (Set.Ici 0) ∧
      AntitoneOn (fun lam => (p lam).totalRisk) (Set.Ici 0) := by
  refine ⟨fun lam₁ hlam₁ lam₂ hlam₂ h12 => ?_, fun lam₁ hlam₁ lam₂ hlam₂ h12 => ?_⟩
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    exact (optimal_horizon_mono_totalRisk_anti hlam₁ hlt (hp lam₁ hlam₁) (hp lam₂ hlam₂)).2
  · rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    exact (optimal_horizon_mono_totalRisk_anti hlam₁ hlt (hp lam₁ hlam₁) (hp lam₂ hlam₂)).1

/-- Frontier slope identity: for any optimal outcome selection `(T_opt, R_opt)` on `(0, ∞)` that
is differentiable at `λ > 0`, `T_opt' λ = -λ * R_opt' λ` and `T_opt' λ / R_opt' λ = -λ` when
`R_opt' λ ≠ 0` (`prop:envelope`). -/
theorem frontier_slope_identity {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {T_opt R_opt : ℝ → ℝ}
    (hsel : ∀ μ ∈ Set.Ioi 0, ∃ p : PureProfile m,
      IsScalarOptimal μ p ∧ T_opt μ = p.horizon ∧ R_opt μ = p.totalRisk)
    {lam t' r' : ℝ} (hlam : 0 < lam)
    (hT : HasDerivAt T_opt t' lam) (hR : HasDerivAt R_opt r' lam) :
    t' = -lam * r' ∧ (r' ≠ 0 → t' / r' = -lam) := by
  have hev : (fun μ => T_opt μ + μ * R_opt μ) =ᶠ[𝓝 lam] scalarOptVal m := by
    filter_upwards [Ioi_mem_nhds hlam] with μ hμ
    obtain ⟨p, hp, hTp, hRp⟩ := hsel μ hμ
    rw [hTp, hRp, ← pure_scalarCost_eq, scalarOptVal_eq_of_isScalarOptimal hμ.le hp]
  have hsum : HasDerivAt (scalarOptVal m) (t' + (1 * R_opt lam + lam * r')) lam :=
    (hT.add ((hasDerivAt_id' lam).mul hR)).congr_of_eventuallyEq hev.symm
  obtain ⟨p, hp, _, hRp⟩ := hsel lam hlam
  have h_env := hasDerivAt_scalarOptVal_of_differentiableAt hlam hsum.differentiableAt hp
  have huniq : t' + (1 * R_opt lam + lam * r') = p.totalRisk := hsum.unique h_env
  have ht' : t' = -lam * r' := by linarith
  exact ⟨ht', fun hr' => by rw [ht', mul_div_cancel_right₀ _ hr']⟩

/-- Frontier slope identity specialized directly to a profile selection `λ ↦ p λ` (`prop:envelope`).
-/
theorem frontier_slope_identity_of_selection {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} (p : ℝ → PureProfile m)
    (hp : ∀ μ ∈ Set.Ioi 0, IsScalarOptimal μ (p μ))
    {lam t' r' : ℝ} (hlam : 0 < lam)
    (hT : HasDerivAt (fun μ => (p μ).horizon) t' lam)
    (hR : HasDerivAt (fun μ => (p μ).totalRisk) r' lam) :
    t' = -lam * r' ∧ (r' ≠ 0 → t' / r' = -lam) :=
  frontier_slope_identity (fun μ hμ => ⟨p μ, hp μ hμ, rfl, rfl⟩) hlam hT hR

/-- Chain-rule form of the frontier slope `dT / dR = -λ` along differentiable portions of a
supported efficient frontier `T = T_of_R ∘ R_opt` (`prop:envelope`). -/
theorem frontier_slope_chain_rule {G : Type*} [MeasurableSpace G]
    {m : DecompressionModel G} {T_opt R_opt T_of_R : ℝ → ℝ}
    (hsel : ∀ μ ∈ Set.Ioi 0, ∃ p : PureProfile m,
      IsScalarOptimal μ p ∧ T_opt μ = p.horizon ∧ R_opt μ = p.totalRisk)
    (hparam : ∀ μ ∈ Set.Ioi 0, T_opt μ = T_of_R (R_opt μ))
    {lam s r' : ℝ} (hlam : 0 < lam)
    (hTR : HasDerivAt T_of_R s (R_opt lam)) (hR : HasDerivAt R_opt r' lam) (hr' : r' ≠ 0) :
    s = -lam := by
  have hev : (fun μ => T_of_R (R_opt μ)) =ᶠ[𝓝 lam] T_opt := by
    filter_upwards [Ioi_mem_nhds hlam] with μ hμ
    exact (hparam μ hμ).symm
  have hT : HasDerivAt T_opt (s * r') lam :=
    (HasDerivAt.comp lam hTR hR).congr_of_eventuallyEq hev.symm
  have hslope := (frontier_slope_identity hsel hlam hT hR).2 hr'
  simpa only [mul_div_cancel_right₀ _ hr'] using hslope

end Papers.arxiv_2510_17551
