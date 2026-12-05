module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.Predictable.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.EssSup

/-!
# Core Definitions for Jump-Signal Investment Games

Shared mathematical types, CRRA relative-performance utility, Meyer `σ`-fields, canonical signal
kernel disintegration, admissible position intervals, wealth processes, and Nash/mean-field game
definitions for arXiv:2503.16039 (Bank & Sedrakjan).

## Main declarations

* `relUtility`, `relUtilityReal`: CRRA relative-performance utility (`\eqref{eq:utility_function}`
  and `\eqref{eq:utility_function_limits}`).
* `InvestorType`: individual investor type vector `(x₀, r, κ, σ, σ₀, η, ζ, α, θ)`.
* `meyerSigmaField`: Meyer `σ`-field `Λ = ℱ.predictable ⊔ σ(Z)`.
* `paramSignalKernel`, `signalKernel`: canonical Markov disintegration kernels for jump signals.
* `jumpEssInf`, `jumpEssSup`, `etaUnder`, `etaOver`, `admissiblePosRange`,
  `IsAdmissiblePosIntervals`: jump return bounds and admissible portfolio intervals `Φ(z)`, `Φ̄(z)`.
* `HasMultiAgentDrivers`, `HasMeanFieldDrivers`: filtered Brownian and Poisson noise drivers.
* `IsAdmissibleTypeTuple`, `IsAdmissibleMultiStrategy`, `IsSignalDrivenMultiStrategy`,
  `multiAgentWealth`, `peerGeometricMeanWealth`, `multiAgentObjective`,
  `IsNashEquilibrium`, `IsSignalDrivenNashEquilibrium`.

## Source correspondence

* Section 2.1: `meyerSigmaField`, `paramSignalKernel`,
  `signalKernel`, `etaUnder`, `etaOver`, `admissiblePosRange`, `IsAdmissiblePosIntervals`,
  `IsAdmissibleMultiStrategy`, `multiAgentWealth`.
* Section 2.2:
  `relUtility`, `relUtilityReal`, `InvestorType`, `IsAdmissibleTypeTuple`,
  `peerGeometricMeanWealth`, `multiAgentObjective`, `IsNashEquilibrium`,
  `IsSignalDrivenMultiStrategy`, `IsSignalDrivenNashEquilibrium`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. CRRA Relative-Performance Utility -/

/-- Extended real CRRA relative-performance utility `u_{α,θ}(x, x̄)` matching
`\eqref{eq:utility_function}` and `\eqref{eq:utility_function_limits}`. For `x, x̄ > 0`, it equals
`(x * x̄ ^ (-θ)) ^ (1 - α) / (1 - α)`; boundary values at `0` follow the convention for
`α ∈ (0, 1)` vs `α > 1`. -/
def relUtility (α θ x xbar : ℝ) : EReal :=
  if 0 < x ∧ 0 < xbar then
    (((x * xbar ^ (-θ)) ^ (1 - α) / (1 - α) : ℝ) : EReal)
  else if x = 0 ∧ xbar = 0 then
    (0 : EReal)
  else if 0 < x ∧ xbar = 0 then
    if α < 1 then ⊤ else (0 : EReal)
  else if x = 0 ∧ 0 < xbar then
    if α < 1 then (0 : EReal) else ⊥
  else
    (0 : EReal)

/-- Real-valued CRRA relative-performance utility `(x * x̄ ^ (-θ)) ^ (1 - α) / (1 - α)` used
when both wealth arguments are strictly positive. -/
def relUtilityReal (α θ x xbar : ℝ) : ℝ :=
  (x * xbar ^ (-θ)) ^ (1 - α) / (1 - α)

theorem relUtility_def (α θ x xbar : ℝ) :
    relUtility α θ x xbar =
      if 0 < x ∧ 0 < xbar then
        (((x * xbar ^ (-θ)) ^ (1 - α) / (1 - α) : ℝ) : EReal)
      else if x = 0 ∧ xbar = 0 then
        (0 : EReal)
      else if 0 < x ∧ xbar = 0 then
        if α < 1 then ⊤ else (0 : EReal)
      else if x = 0 ∧ 0 < xbar then
        if α < 1 then (0 : EReal) else ⊥
      else
        (0 : EReal) := by
  rfl

theorem relUtilityReal_def (α θ x xbar : ℝ) :
    relUtilityReal α θ x xbar = (x * xbar ^ (-θ)) ^ (1 - α) / (1 - α) := by
  rfl

@[simp]
theorem relUtilityReal_apply (α θ x xbar : ℝ) :
    relUtilityReal α θ x xbar = (x * xbar ^ (-θ)) ^ (1 - α) / (1 - α) := by
  rfl

@[simp]
theorem relUtility_of_pos {α θ x xbar : ℝ} (hx : 0 < x) (hxbar : 0 < xbar) :
    relUtility α θ x xbar = (relUtilityReal α θ x xbar : EReal) := by
  simp [relUtility_def, hx, hxbar, relUtilityReal_apply]

@[simp]
theorem relUtility_zero_zero (α θ : ℝ) : relUtility α θ 0 0 = 0 := by
  simp [relUtility_def]

theorem relUtility_pos_zero_of_lt_one {α θ x : ℝ} (hx : 0 < x) (hα : α < 1) :
    relUtility α θ x 0 = ⊤ := by
  simp [relUtility_def, hx, hx.ne', hα]

theorem relUtility_pos_zero_of_one_lt {α θ x : ℝ} (hx : 0 < x) (hα : 1 < α) :
    relUtility α θ x 0 = 0 := by
  simp [relUtility_def, hx, hx.ne', hα.not_gt]

theorem relUtility_zero_pos_of_lt_one {α θ xbar : ℝ} (hxbar : 0 < xbar) (hα : α < 1) :
    relUtility α θ 0 xbar = 0 := by
  simp [relUtility_def, hxbar, hxbar.ne', hα]

theorem relUtility_zero_pos_of_one_lt {α θ xbar : ℝ} (hxbar : 0 < xbar) (hα : 1 < α) :
    relUtility α θ 0 xbar = ⊥ := by
  simp [relUtility_def, hxbar, hxbar.ne', hα.not_gt]

theorem relUtilityReal_one_one (α θ : ℝ) :
    relUtilityReal α θ 1 1 = (1 - α)⁻¹ := by
  simp [relUtilityReal_apply, div_eq_mul_inv]

theorem one_sub_mul_relUtilityReal (α θ x xbar : ℝ) (hα : α ≠ 1) :
    (1 - α) * relUtilityReal α θ x xbar = (x * xbar ^ (-θ)) ^ (1 - α) := by
  rw [relUtilityReal_apply]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hα.symm)

theorem relUtilityReal_mul_of_pos {α θ a b x xbar : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxbar : 0 < xbar) :
    relUtilityReal α θ (a * x) (b * xbar) =
      (a * b ^ (-θ)) ^ (1 - α) * relUtilityReal α θ x xbar := by
  simp only [relUtilityReal_apply]
  have h1 : (a * x) * (b * xbar) ^ (-θ) = (a * b ^ (-θ)) * (x * xbar ^ (-θ)) := by
    rw [Real.mul_rpow hb.le hxbar.le]
    ring
  rw [h1, Real.mul_rpow (mul_pos ha (Real.rpow_pos_of_pos hb (-θ))).le
    (mul_pos hx (Real.rpow_pos_of_pos hxbar (-θ))).le, mul_div_assoc']

theorem relUtilityReal_eq_rpow_mul_one_sub (α θ x xbar : ℝ) :
    relUtilityReal α θ x xbar - relUtilityReal α θ 1 1 =
      ((x * xbar ^ (-θ)) ^ (1 - α) - 1) / (1 - α) := by
  simp only [relUtilityReal_apply, Real.one_rpow, mul_one]
  ring

/-- Concavity of `x ↦ (x * b ^ (-θ)) ^ (1 - α) / (1 - α)` on `(0, ∞)` when `0 < α`, `α ≠ 1`,
`0 < b`. -/
theorem concaveOn_relUtilityReal {α θ b : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hb : 0 < b) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ relUtilityReal α θ x b) := by
  have hbpow : 0 < (b ^ (-θ)) ^ (1 - α) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb (-θ)) (1 - α)
  have heqOn : Set.EqOn (fun x ↦ ((b ^ (-θ)) ^ (1 - α) / (1 - α)) * x ^ (1 - α))
      (fun x ↦ relUtilityReal α θ x b) (Set.Ioi 0) := by
    intro x hx
    simp only [relUtilityReal_apply]
    rw [Real.mul_rpow (le_of_lt hx) (Real.rpow_pos_of_pos hb (-θ)).le]
    ring
  by_cases hαlt : α < 1
  · have hp0 : 0 < 1 - α := sub_pos.mpr hαlt
    have hp1 : 1 - α < 1 := sub_lt_self 1 hα0
    have hpow : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (1 - α)) :=
      (Real.strictConcaveOn_rpow hp0 hp1).concaveOn
    have hc : 0 ≤ (b ^ (-θ)) ^ (1 - α) / (1 - α) := (div_pos hbpow hp0).le
    exact ((hpow.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).smul hc).congr heqOn
  · have hαgt : 1 < α := lt_of_le_of_ne (not_lt.mp hαlt) hα1.symm
    have h1α : 1 - α < 0 := sub_neg.mpr hαgt
    have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 - α)) := by
      refine convexOn_of_deriv2_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_ ?_
      · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)
      · exact fun x hx ↦ (differentiableAt_id.rpow_const
          (Or.inl (ne_of_gt (interior_subset hx)))).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hd : deriv (fun y : ℝ ↦ y ^ (1 - α)) =ᶠ[𝓝 x]
            fun y : ℝ ↦ (1 - α) * y ^ (1 - α - 1) := by
          filter_upwards [eventually_ne_nhds (ne_of_gt hx)] with y _
          exact Real.deriv_rpow_const y (1 - α)
        exact (hd.differentiableAt_iff.mpr ((differentiableAt_id.rpow_const
          (Or.inl (ne_of_gt hx))).const_mul (1 - α))).differentiableWithinAt
      · rw [interior_Ioi]
        intro x hx
        have hd : deriv (fun y : ℝ ↦ y ^ (1 - α)) =ᶠ[𝓝 x]
            fun y : ℝ ↦ (1 - α) * y ^ (1 - α - 1) := by
          filter_upwards [eventually_ne_nhds (ne_of_gt hx)] with y _
          exact Real.deriv_rpow_const y (1 - α)
        have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (1 - α - 1)) x :=
          differentiableAt_id.rpow_const (Or.inl (ne_of_gt hx))
        have hd_rpow : deriv (fun y : ℝ ↦ y ^ (1 - α - 1)) x =
            (1 - α - 1) * x ^ (1 - α - 1 - 1) :=
          Real.deriv_rpow_const x (1 - α - 1)
        have hd2 : deriv (deriv (fun y : ℝ ↦ y ^ (1 - α))) x =
            (1 - α) * (1 - α - 1) * x ^ (1 - α - 1 - 1) := by
          rw [hd.deriv_eq, deriv_const_mul (1 - α) hdiff, hd_rpow]
          ring
        change 0 ≤ deriv (deriv (fun y : ℝ ↦ y ^ (1 - α))) x
        rw [hd2]
        have h1α1 : (1 - α - 1 : ℝ) < 0 := by linarith
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1α.le h1α1.le)
          (Real.rpow_pos_of_pos hx _).le
    have hneg : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -(x ^ (1 - α))) := hconv.neg
    have hpos_coeff : 0 ≤ (b ^ (-θ)) ^ (1 - α) / (α - 1) :=
      (div_pos hbpow (sub_pos.mpr hαgt)).le
    have heqOn' : Set.EqOn (fun x ↦ ((b ^ (-θ)) ^ (1 - α) / (α - 1)) * -(x ^ (1 - α)))
        (fun x ↦ relUtilityReal α θ x b) (Set.Ioi 0) := by
      intro x hx
      rw [← heqOn hx]
      have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
      field_simp [hne]
      ring
    exact (hneg.smul hpos_coeff).congr heqOn'

/-- Strict concavity of `x ↦ relUtilityReal α θ x b` on `(0, ∞)` when `0 < α`, `α ≠ 1`, `0 < b`. -/
theorem strictConcaveOn_relUtilityReal {α θ b : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hb : 0 < b) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun x ↦ relUtilityReal α θ x b) := by
  have hbpow : 0 < (b ^ (-θ)) ^ (1 - α) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb (-θ)) (1 - α)
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · refine ContinuousOn.div_const ?_ _
    exact ((continuousOn_id.mul continuousOn_const).rpow_const fun x hx ↦
      Or.inl (mul_pos hx (Real.rpow_pos_of_pos hb (-θ))).ne')
  · rw [interior_Ioi]
    intro x hx
    have hd1 : deriv (fun y : ℝ ↦ relUtilityReal α θ y b) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (b ^ (-θ)) ^ (1 - α) * y ^ (-α) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      have hloc : (fun z : ℝ ↦ relUtilityReal α θ z b) =ᶠ[𝓝 y]
          fun z : ℝ ↦ ((b ^ (-θ)) ^ (1 - α) / (1 - α)) * z ^ (1 - α) := by
        filter_upwards [eventually_gt_nhds hy] with z hz
        simp only [relUtilityReal_apply]
        rw [Real.mul_rpow hz.le (Real.rpow_pos_of_pos hb (-θ)).le]
        ring
      have hdiff1 : DifferentiableAt ℝ (fun z : ℝ ↦ z ^ (1 - α)) y :=
        differentiableAt_id.rpow_const (Or.inl hy.ne')
      have hd_rpow : deriv (fun z : ℝ ↦ z ^ (1 - α)) y = (1 - α) * y ^ (1 - α - 1) :=
        Real.deriv_rpow_const y (1 - α)
      rw [hloc.deriv_eq, deriv_const_mul ((b ^ (-θ)) ^ (1 - α) / (1 - α)) hdiff1, hd_rpow]
      have hne : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
      rw [show (1 - α - 1 : ℝ) = -α by ring]
      field_simp [hne]
    have hdiff2 : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (-α)) x :=
      differentiableAt_id.rpow_const (Or.inl hx.ne')
    have hd_rpow2 : deriv (fun y : ℝ ↦ y ^ (-α)) x = (-α) * x ^ (-α - 1) :=
      Real.deriv_rpow_const x (-α)
    change deriv (deriv (fun y : ℝ ↦ relUtilityReal α θ y b)) x < 0
    rw [hd1.deriv_eq, deriv_const_mul ((b ^ (-θ)) ^ (1 - α)) hdiff2, hd_rpow2]
    have hneg : (-α : ℝ) < 0 := neg_lt_zero.mpr hα0
    exact mul_neg_of_pos_of_neg hbpow (mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hx _))

/-- On a convex set `S`, a strictly concave function has at most one maximizer. -/
theorem StrictConcaveOn.subsingleton_isMaxOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : StrictConcaveOn ℝ S f) :
    Set.Subsingleton {x ∈ S | IsMaxOn f S x} := by
  rintro x ⟨hxS, hx⟩ y ⟨hyS, hy⟩
  by_contra hxy
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hf.1 hxS hyS (by positivity) (by positivity) (by norm_num)
  have hstrict := hf.2 hxS hyS hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmax_x : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ f x := hx hmid
  have hxy_eq : f y ≤ f x := hx hyS
  have hyx_eq : f x ≤ f y := hy hxS
  have hfx_eq : f y = f x := le_antisymm hxy_eq hyx_eq
  simp only [smul_eq_mul] at hmax_x
  simp only [smul_eq_mul, hfx_eq] at hstrict
  linarith

/-! ### 2. Investor Types, Meyer `σ`-Fields, and Canonical Signal Disintegration -/

/-- Individual investor type vector `t = (x₀, r, κ, σ, σ₀, η, ζ, α, θ)` (`\mathtt{T}` in
Section 2.2), with measurability of jump and signal maps `η, ζ : E → ℝ` and standing positivity
and parameter bounds. Note `σ + σ₀ > 0` is placed in `IsAdmissibleTypeTuple` (`Section 2`) rather
than here so Section 3 mean-field types with `[0, ∞) × [0, ∞)` fit cleanly. -/
@[ext]
structure InvestorType (E : Type*) [MeasurableSpace E] where
  /-- Initial wealth `x₀ > 0`. -/
  x₀ : ℝ
  /-- Risk-free interest rate `r ∈ ℝ`. -/
  r : ℝ
  /-- Risky asset drift parameter `κ ∈ ℝ`. -/
  κ : ℝ
  /-- Idiosyncratic Brownian volatility `σ ≥ 0`. -/
  σ : ℝ
  /-- Common Brownian volatility `σ₀ ≥ 0`. -/
  σ₀ : ℝ
  /-- Jump size function `η : E → ℝ`. -/
  η : E → ℝ
  /-- Signal function `ζ : E → ℝ`. -/
  ζ : E → ℝ
  /-- CRRA relative risk aversion `α ∈ (0, 1) ∪ (1, ∞)`. -/
  α : ℝ
  /-- Relative performance concern parameter `θ ∈ [0, 1]`. -/
  θ : ℝ
  η_meas : Measurable η
  ζ_meas : Measurable ζ
  x₀_pos : 0 < x₀
  σ_nonneg : 0 ≤ σ
  σ₀_nonneg : 0 ≤ σ₀
  α_pos : 0 < α
  α_ne_one : α ≠ 1
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1

/-- The Meyer `σ`-field `Λ = 𝒫(ℱ) ⊔ σ(Z)` on `ℝ≥0 × Ω` generated by the predictable `σ`-field
`ℱ.predictable` and the instantaneous signal `(t, ω) ↦ Z t ω`. -/
@[instance_reducible] def meyerSigmaField {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ) : MeasurableSpace (ℝ≥0 × Ω) :=
  ℱ.predictable ⊔ (inferInstance : MeasurableSpace ℝ).comap (Function.uncurry Z)

theorem meyerSigmaField_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ) :
    meyerSigmaField ℱ Z =
      ℱ.predictable ⊔ (inferInstance : MeasurableSpace ℝ).comap (Function.uncurry Z) := by
  rfl

/-- Signal-observation process `Z_t(ω) = ∫_{{t} × E} ζ(e) N(ω)(ds, de)` of
`\eqref{eq:signal}`. -/
def signalProcess {Ω E : Type*} [MeasurableSpace E] (N : Ω → Measure (ℝ≥0 × E))
    (ζ : E → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ p in ({t} ×ˢ Set.univ : Set (ℝ≥0 × E)), ζ p.2 ∂(N ω)

theorem signalProcess_def {Ω E : Type*} [MeasurableSpace E] (N : Ω → Measure (ℝ≥0 × E))
    (ζ : E → ℝ) :
    signalProcess N ζ = fun t ω ↦ ∫ p in ({t} ×ˢ Set.univ : Set (ℝ≥0 × E)), ζ p.2 ∂(N ω) := by
  rfl

@[simp]
theorem signalProcess_apply {Ω E : Type*} [MeasurableSpace E] (N : Ω → Measure (ℝ≥0 × E))
    (ζ : E → ℝ) (t : ℝ≥0) (ω : Ω) :
    signalProcess N ζ t ω = ∫ p in ({t} ×ˢ Set.univ : Set (ℝ≥0 × E)), ζ p.2 ∂(N ω) := by
  rfl

/-- Pushforward signal intensity measure `μ = ν.map ζ` on `ℝ`. -/
def signalMeasure {E : Type*} [MeasurableSpace E] (ν : Measure E) (ζ : E → ℝ) : Measure ℝ :=
  ν.map ζ

theorem signalMeasure_def {E : Type*} [MeasurableSpace E] (ν : Measure E) (ζ : E → ℝ) :
    signalMeasure ν ζ = ν.map ζ := by
  rfl

@[simp]
theorem signalMeasure_apply {E : Type*} [MeasurableSpace E] (ν : Measure E) {ζ : E → ℝ}
    (hζ : AEMeasurable ζ ν) {s : Set ℝ} (hs : MeasurableSet s) :
    signalMeasure ν ζ s = ν (ζ ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable hζ hs

section DisintegrationKernel

/-- Measurable kernel `t ↦ (ν|_{ζ_t ≠ 0}).map (fun e ↦ (ζ_t e, e))` from parameter space `T` to
`ℝ × E`, used to extract conditional mark distributions given nonzero signals. -/
noncomputable def paramSignalJointKernel {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (ζ : T → E → ℝ)
    (hζ : Measurable (Function.uncurry ζ)) : Kernel T (ℝ × E) where
  toFun t := (ν.restrict {e | ζ t e ≠ 0}).map (fun e ↦ (ζ t e, e))
  measurable' := by
    rw [Measure.measurable_measure]
    intro A hA
    have hmap (t : T) :
        ((ν.restrict {e | ζ t e ≠ 0}).map (fun e ↦ (ζ t e, e))) A =
          ∫⁻ e : E,
            ({p : T × E | ζ p.1 p.2 ≠ 0 ∧ (ζ p.1 p.2, p.2) ∈ A}.indicator (fun _ ↦ 1)) (t, e)
            ∂ν := by
      have hm_e : Measurable (fun e ↦ (ζ t e, e)) :=
        (hζ.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
      have hs_e : MeasurableSet {e : E | ζ t e ≠ 0} :=
        (hζ.comp (measurable_const.prodMk measurable_id)) (measurableSet_singleton 0).compl
      rw [Measure.map_apply hm_e hA, Measure.restrict_apply (hm_e hA),
        ← lintegral_indicator_one (hm_e hA |>.inter hs_e)]
      congr 1
      ext e
      by_cases h1 : ζ t e ≠ 0 <;> by_cases h2 : (ζ t e, e) ∈ A <;> simp [h1, h2]
    simp_rw [hmap]
    have hset : MeasurableSet {p : T × E | ζ p.1 p.2 ≠ 0 ∧ (ζ p.1 p.2, p.2) ∈ A} :=
      (hζ (measurableSet_singleton 0).compl).inter (hA.preimage (hζ.prodMk measurable_snd))
    exact (measurable_const.indicator hset).lintegral_prod_right'

theorem isFiniteKernel_paramSignalJointKernel {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] (ζ : T → E → ℝ)
    (hζ : Measurable (Function.uncurry ζ)) :
    IsFiniteKernel (paramSignalJointKernel ν ζ hζ) := by
  refine ⟨⟨ν univ, measure_lt_top ν _, fun t ↦ ?_⟩⟩
  change ((ν.restrict {e | ζ t e ≠ 0}).map (fun e ↦ (ζ t e, e))) univ ≤ ν univ
  have hm_e : Measurable (fun e ↦ (ζ t e, e)) :=
    (hζ.comp (measurable_const.prodMk measurable_id)).prodMk measurable_id
  rw [Measure.map_apply hm_e MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact measure_mono (Set.subset_univ _)

private lemma measurable_nu_fiber {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] (ζ : T → E → ℝ) (hζ : Measurable (Function.uncurry ζ)) :
    Measurable (fun p : T × ℝ ↦ ν {e : E | ζ p.1 e = p.2}) := by
  have heq : (fun p : T × ℝ ↦ ν {e : E | ζ p.1 e = p.2}) =
      fun p : T × ℝ ↦
        ∫⁻ e : E, ({q : (T × ℝ) × E | ζ q.1.1 q.2 = q.1.2}.indicator (fun _ ↦ 1)) (p, e) ∂ν := by
    ext p
    have hm : MeasurableSet {e : E | ζ p.1 e = p.2} :=
      measurableSet_eq_fun (hζ.comp (measurable_const.prodMk measurable_id)) measurable_const
    rw [← lintegral_indicator_one hm]
    rfl
  rw [heq]
  have hset : MeasurableSet {q : (T × ℝ) × E | ζ q.1.1 q.2 = q.1.2} :=
    measurableSet_eq_fun (hζ.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  exact (measurable_const.indicator hset).lintegral_prod_right'

private lemma measurable_nu_zero_nonzero {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] (η ζ : T → E → ℝ)
    (hη : Measurable (Function.uncurry η)) (hζ : Measurable (Function.uncurry ζ)) :
    Measurable (fun t : T ↦ ν {e : E | ζ t e = 0 ∧ η t e ≠ 0}) := by
  have heq : (fun t : T ↦ ν {e : E | ζ t e = 0 ∧ η t e ≠ 0}) =
      fun t : T ↦ ∫⁻ e : E,
        ({p : T × E | ζ p.1 p.2 = 0 ∧ η p.1 p.2 ≠ 0}.indicator (fun _ ↦ 1)) (t, e) ∂ν := by
    ext t
    have hm : MeasurableSet {e : E | ζ t e = 0 ∧ η t e ≠ 0} :=
      (hζ.comp (measurable_const.prodMk measurable_id) (measurableSet_singleton 0)).inter
        (hη.comp (measurable_const.prodMk measurable_id) (measurableSet_singleton 0).compl)
    rw [← lintegral_indicator_one hm]
    rfl
  rw [heq]
  have hset : MeasurableSet {p : T × E | ζ p.1 p.2 = 0 ∧ η p.1 p.2 ≠ 0} :=
    (hζ (measurableSet_singleton 0)).inter (hη (measurableSet_singleton 0).compl)
  exact (measurable_const.indicator hset).lintegral_prod_right'

private lemma measurable_nu_non_atomic {T E : Type*} [MeasurableSpace T] [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (ζ : T → E → ℝ)
    (hζ : Measurable (Function.uncurry ζ)) :
    Measurable (fun t : T ↦ ν {e : E | ζ t e ≠ 0 ∧ ν {e' : E | ζ t e' = ζ t e} = 0}) := by
  have hpair : Measurable (fun p : T × E ↦ ν {e' : E | ζ p.1 e' = ζ p.1 p.2}) :=
    (measurable_nu_fiber ν ζ hζ).comp (measurable_fst.prodMk hζ)
  have hset : MeasurableSet {p : T × E | ζ p.1 p.2 ≠ 0 ∧ ν {e' : E | ζ p.1 e' = ζ p.1 p.2} = 0} :=
    (hζ (measurableSet_singleton 0).compl).inter (hpair (measurableSet_singleton 0))
  have heq : (fun t : T ↦ ν {e : E | ζ t e ≠ 0 ∧ ν {e' : E | ζ t e' = ζ t e} = 0}) =
      fun t : T ↦ ∫⁻ e : E,
        ({p : T × E | ζ p.1 p.2 ≠ 0 ∧ ν {e' : E | ζ p.1 e' = ζ p.1 p.2} = 0}.indicator
          (fun _ ↦ 1)) (t, e) ∂ν := by
    ext t
    have hte : MeasurableSet {e : E | ζ t e ≠ 0 ∧ ν {e' : E | ζ t e' = ζ t e} = 0} :=
      hset.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator_one hte]
    rfl
  rw [heq]
  exact (measurable_const.indicator hset).lintegral_prod_right'

/-- Canonical Markov kernel `K^t(z, ·)` disintegrating `(ν|_{ζ^t ≠ 0}).map (ζ^t, id)` jointly
measurably in `(t, z) : T × ℝ`. On active signal atoms `z ≠ 0` with `0 < ν {ζ^t = z}`, it equals
the exact normalized restriction `(ν {ζ^t = z})⁻¹ • ν|_{ζ^t = z}`; for purely atomic signal laws
at `μ^t`-null points `z`, when unsignaled jumps exist, it uses the normalized unsignaled-jump
distribution so uniform jump bounds extend smoothly across `ℝ`. -/
noncomputable def paramSignalKernel {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (η ζ : T → E → ℝ)
    (hη : Measurable (Function.uncurry η)) (hζ : Measurable (Function.uncurry ζ)) :
    Kernel (T × ℝ) E :=
  let κ := paramSignalJointKernel ν ζ hζ
  have : IsFiniteKernel κ := isFiniteKernel_paramSignalJointKernel ν ζ hζ
  let condK : Kernel (T × ℝ) E := Kernel.condKernel κ
  let atomK : Kernel (T × ℝ) E :=
    Kernel.piecewise
      (s := {p : T × ℝ | p.2 ≠ 0 ∧ 0 < ν {e | ζ p.1 e = p.2}})
      ((measurable_snd (measurableSet_singleton 0).compl).inter
        (measurableSet_lt measurable_const (measurable_nu_fiber ν ζ hζ)))
      { toFun := fun p ↦ (ν {e | ζ p.1 e = p.2})⁻¹ • ν.restrict {e | ζ p.1 e = p.2}
        measurable' := by
          rw [Measure.measurable_measure]
          intro A hA
          have hset : MeasurableSet {q : (T × ℝ) × E | ζ q.1.1 q.2 = q.1.2 ∧ q.2 ∈ A} :=
            (measurableSet_eq_fun
              (hζ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
              (measurable_snd.comp measurable_fst)).inter (hA.preimage measurable_snd)
          have hnum : Measurable (fun p : T × ℝ ↦ (ν.restrict {e | ζ p.1 e = p.2}) A) := by
            have heq : (fun p : T × ℝ ↦ (ν.restrict {e | ζ p.1 e = p.2}) A) =
                fun p : T × ℝ ↦ ∫⁻ e : E,
                  ({q : (T × ℝ) × E | ζ q.1.1 q.2 = q.1.2 ∧ q.2 ∈ A}.indicator
                    (fun _ ↦ 1)) (p, e) ∂ν := by
              ext p
              have hm_p : MeasurableSet {e : E | ζ p.1 e = p.2} :=
                measurableSet_eq_fun (hζ.comp (measurable_const.prodMk measurable_id))
                  measurable_const
              rw [Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter hm_p)]
              congr 1
              ext e
              by_cases h1 : ζ p.1 e = p.2 <;> by_cases h2 : e ∈ A <;> simp [h1, h2]
            rw [heq]
            exact (measurable_const.indicator hset).lintegral_prod_right'
          exact ((measurable_nu_fiber ν ζ hζ).inv).mul hnum }
      condK
  let zeroFallbackK : Kernel (T × ℝ) E :=
    Kernel.piecewise
      (s := {p : T × ℝ |
        ν {e | ζ p.1 e ≠ 0 ∧ ν {e' | ζ p.1 e' = ζ p.1 e} = 0} = 0 ∧
        0 < ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}})
      ((((measurable_nu_non_atomic ν ζ hζ).comp measurable_fst) (measurableSet_singleton 0)).inter
        (measurableSet_lt measurable_const
          ((measurable_nu_zero_nonzero ν η ζ hη hζ).comp measurable_fst)))
      { toFun := fun p ↦
          (ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0})⁻¹ • ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}
        measurable' := by
          rw [Measure.measurable_measure]
          intro A hA
          have hset : MeasurableSet {q : (T × ℝ) × E |
              ζ q.1.1 q.2 = 0 ∧ η q.1.1 q.2 ≠ 0 ∧ q.2 ∈ A} :=
            ((hζ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
              (measurableSet_singleton 0)).inter
              (((hη.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
                (measurableSet_singleton 0).compl).inter (hA.preimage measurable_snd))
          have hnum : Measurable (fun p : T × ℝ ↦
              (ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}) A) := by
            have heq : (fun p : T × ℝ ↦ (ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}) A) =
                fun p : T × ℝ ↦ ∫⁻ e : E,
                  ({q : (T × ℝ) × E | ζ q.1.1 q.2 = 0 ∧ η q.1.1 q.2 ≠ 0 ∧ q.2 ∈ A}.indicator
                    (fun _ ↦ 1)) (p, e) ∂ν := by
              ext p
              have hm_p : MeasurableSet {e : E | ζ p.1 e = 0 ∧ η p.1 e ≠ 0} :=
                (hζ.comp (measurable_const.prodMk measurable_id) (measurableSet_singleton 0)).inter
                  (hη.comp (measurable_const.prodMk measurable_id)
                    (measurableSet_singleton 0).compl)
              rw [Measure.restrict_apply hA, ← lintegral_indicator_one (hA.inter hm_p)]
              congr 1
              ext e
              by_cases h1 : ζ p.1 e = 0 <;> by_cases h2 : η p.1 e ≠ 0 <;> by_cases h3 : e ∈ A <;>
                simp [h1, h2, h3]
            rw [heq]
            exact (measurable_const.indicator hset).lintegral_prod_right'
          exact (((measurable_nu_zero_nonzero ν η ζ hη hζ).comp measurable_fst).inv).mul hnum }
      condK
  Kernel.piecewise
    (s := {p : T × ℝ | p.2 ≠ 0 ∧ 0 < ν {e | ζ p.1 e = p.2}})
    ((measurable_snd (measurableSet_singleton 0).compl).inter
      (measurableSet_lt measurable_const (measurable_nu_fiber ν ζ hζ)))
    atomK zeroFallbackK

/-- Single-type canonical signal conditional kernel `K(z, ·)` obtained by specializing
`paramSignalKernel` to `T = Unit`. -/
noncomputable def signalKernel {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (η ζ : E → ℝ)
    (hη : Measurable η) (hζ : Measurable ζ) (z : ℝ) : Measure E :=
  paramSignalKernel (T := Unit) ν (fun _ ↦ η) (fun _ ↦ ζ)
    (hη.comp measurable_snd) (hζ.comp measurable_snd) ((), z)

theorem signalKernel_def {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (η ζ : E → ℝ)
    (hη : Measurable η) (hζ : Measurable ζ) :
    signalKernel ν η ζ hη hζ =
      fun z ↦ paramSignalKernel (T := Unit) ν (fun _ ↦ η) (fun _ ↦ ζ)
        (hη.comp measurable_snd) (hζ.comp measurable_snd) ((), z) := by
  rfl

end DisintegrationKernel

/-! ### 3. Essential Jump Bounds and Admissible Portfolio Intervals -/

/-- Extended-real essential infimum of a real-valued measurable function `f` under `μ`. -/
def jumpEssInf {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) : EReal :=
  essInf (fun e ↦ (f e : EReal)) μ

/-- Extended-real essential supremum of a real-valued measurable function `f` under `μ`. -/
def jumpEssSup {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) : EReal :=
  essSup (fun e ↦ (f e : EReal)) μ

theorem jumpEssInf_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) :
    jumpEssInf μ f = essInf (fun e ↦ (f e : EReal)) μ := by
  rfl

theorem jumpEssSup_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) :
    jumpEssSup μ f = essSup (fun e ↦ (f e : EReal)) μ := by
  rfl

/-- Real reciprocal of an extended real number, mapping `±∞` and `0` to `0` (`1 / (±∞) = 0`). -/
def erealInvReal (x : EReal) : ℝ :=
  if x = ⊤ ∨ x = ⊥ then 0 else x.toReal⁻¹

theorem erealInvReal_def (x : EReal) :
    erealInvReal x = if x = ⊤ ∨ x = ⊥ then 0 else x.toReal⁻¹ := by
  rfl

@[simp]
theorem erealInvReal_top : erealInvReal ⊤ = 0 := by
  simp [erealInvReal_def]

@[simp]
theorem erealInvReal_bot : erealInvReal ⊥ = 0 := by
  simp [erealInvReal_def]

@[simp]
theorem erealInvReal_coe (r : ℝ) : erealInvReal (r : EReal) = r⁻¹ := by
  simp [erealInvReal_def]

/-- Lower essential jump bound `\underline{η}(z)` for signal `z` (`z = 0` uses the unsignaled
jump restriction `ν|_{ζ = 0, η ≠ 0}`; `z ≠ 0` uses the conditional kernel `K(z, ·)`). -/
def etaUnder {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) : EReal :=
  if z = 0 then jumpEssInf (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η
  else jumpEssInf (K z) η

/-- Upper essential jump bound `\overline{η}(z)` for signal `z`. -/
def etaOver {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) : EReal :=
  if z = 0 then jumpEssSup (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η
  else jumpEssSup (K z) η

theorem etaUnder_def {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) :
    etaUnder ν η ζ K z =
      if z = 0 then jumpEssInf (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η
      else jumpEssInf (K z) η := by
  rfl

theorem etaOver_def {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) :
    etaOver ν η ζ K z =
      if z = 0 then jumpEssSup (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η
      else jumpEssSup (K z) η := by
  rfl

@[simp]
theorem etaUnder_zero {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) :
    etaUnder ν η ζ K 0 = jumpEssInf (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η := by
  simp [etaUnder_def]

@[simp]
theorem etaOver_zero {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) :
    etaOver ν η ζ K 0 = jumpEssSup (ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}) η := by
  simp [etaOver_def]

@[simp]
theorem etaUnder_of_ne_zero {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) {z : ℝ} (hz : z ≠ 0) :
    etaUnder ν η ζ K z = jumpEssInf (K z) η := by
  simp [etaUnder_def, hz]

@[simp]
theorem etaOver_of_ne_zero {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) {z : ℝ} (hz : z ≠ 0) :
    etaOver ν η ζ K z = jumpEssSup (K z) η := by
  simp [etaOver_def, hz]

/-- The wealth-nonnegativity portfolio interval `Φ(z) ⊆ ℝ` (`Section 2.1`). -/
def admissiblePosRange {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) : Set ℝ :=
  let a := etaUnder ν η ζ K z
  let b := etaOver ν η ζ K z
  if z = 0 then
    if ν {e | ζ e = 0 ∧ η e ≠ 0} = 0 then Set.univ
    else if a < 0 ∧ 0 < b then Set.Icc (-(erealInvReal b)) (-(erealInvReal a))
    else if 0 ≤ a then Set.Ici (-(erealInvReal b))
    else Set.Iic (-(erealInvReal a))
  else
    Set.Icc (-(erealInvReal b)) (-(erealInvReal a))

theorem admissiblePosRange_def {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (z : ℝ) :
    admissiblePosRange ν η ζ K z =
      let a := etaUnder ν η ζ K z
      let b := etaOver ν η ζ K z
      if z = 0 then
        if ν {e | ζ e = 0 ∧ η e ≠ 0} = 0 then Set.univ
        else if a < 0 ∧ 0 < b then Set.Icc (-(erealInvReal b)) (-(erealInvReal a))
        else if 0 ≤ a then Set.Ici (-(erealInvReal b))
        else Set.Iic (-(erealInvReal a))
      else
        Set.Icc (-(erealInvReal b)) (-(erealInvReal a)) := by
  rfl

/-- Compact admissible strategy intervals `Φ̄(z) ⊆ {0} ∪ interior (Φ(z))` for all
`z ∈ ζ(E) ∪ {0}` (`Proposition prop:admissible_strategy`). -/
def IsAdmissiblePosIntervals {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) (barPhi : ℝ → Set ℝ) : Prop :=
  ∀ z ∈ insert 0 (Set.range ζ),
    ∃ l u : ℝ, l ≤ u ∧ barPhi z = Set.Icc l u ∧
      Set.Icc l u ⊆ insert 0 (interior (admissiblePosRange ν η ζ K z))

theorem isAdmissiblePosIntervals_iff {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (η ζ : E → ℝ) (K : ℝ → Measure E) (barPhi : ℝ → Set ℝ) :
    IsAdmissiblePosIntervals ν η ζ K barPhi ↔
      ∀ z ∈ insert 0 (Set.range ζ),
        ∃ l u : ℝ, l ≤ u ∧ barPhi z = Set.Icc l u ∧
          Set.Icc l u ⊆ insert 0 (interior (admissiblePosRange ν η ζ K z)) :=
  Iff.rfl

/-- Nonnegativity condition `\eqref{eq:nonnegative}`: `ν({η < -1}) = 0`. -/
def NonnegJumpCond {E : Type*} [MeasurableSpace E] (ν : Measure E) (η : E → ℝ) : Prop :=
  ν {e | η e < -1} = 0

@[simp]
theorem nonnegJumpCond_iff {E : Type*} [MeasurableSpace E] (ν : Measure E) (η : E → ℝ) :
    NonnegJumpCond ν η ↔ ν {e | η e < -1} = 0 :=
  Iff.rfl

/-- No-arbitrage condition `\eqref{eq:noarbitrage}`: `\underline{η}(z) < 0 < \overline{η}(z)`
for `μ`-almost every nonzero signal `z ∈ ζ(E) \ {0}`. -/
def NoArbitrageJumpCond {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) : Prop :=
  ∀ᵐ z ∂(signalMeasure ν ζ).restrict {0}ᶜ,
    etaUnder ν η ζ K z < 0 ∧ 0 < etaOver ν η ζ K z

@[simp]
theorem noArbitrageJumpCond_iff {E : Type*} [MeasurableSpace E] (ν : Measure E) (η ζ : E → ℝ)
    (K : ℝ → Measure E) :
    NoArbitrageJumpCond ν η ζ K ↔
      ∀ᵐ z ∂(signalMeasure ν ζ).restrict {0}ᶜ,
        etaUnder ν η ζ K z < 0 ∧ 0 < etaOver ν η ζ K z :=
  Iff.rfl

/-- Standing type assumption `Assumption assumption:admissible_type` (`(t₁)`–`(t₄)`) for the
`(n + 1)`-investor game, together with `σ + σ₀ > 0` from Section 2.1
(`\eqref{eq:S_N_investors}`). -/
def IsAdmissibleTypeTuple {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (t : Fin (n + 1) → InvestorType E) : Prop :=
  (∀ i, 0 < (t i).σ + (t i).σ₀) ∧
  (∀ i, NonnegJumpCond ν (t i).η) ∧
  (∀ i, NoArbitrageJumpCond ν (t i).η (t i).ζ
    (signalKernel ν (t i).η (t i).ζ (t i).η_meas (t i).ζ_meas)) ∧
  (∀ i, (Set.range (t i).ζ).Finite) ∧
  (∀ i, ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (t i).η e) ^ p) ν)

theorem isAdmissibleTypeTuple_iff {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (t : Fin (n + 1) → InvestorType E) :
    IsAdmissibleTypeTuple ν t ↔
      (∀ i, 0 < (t i).σ + (t i).σ₀) ∧
      (∀ i, NonnegJumpCond ν (t i).η) ∧
      (∀ i, NoArbitrageJumpCond ν (t i).η (t i).ζ
        (signalKernel ν (t i).η (t i).ζ (t i).η_meas (t i).ζ_meas)) ∧
      (∀ i, (Set.range (t i).ζ).Finite) ∧
      (∀ i, ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + (t i).η e) ^ p) ν) :=
  Iff.rfl

/-! ### 4. Filtered Brownian and Poisson Drivers -/

/-- Probabilistic driver assumptions for the multi-agent game (`Section 2.1`): `P` is a probability
measure, `ℱ` is a right-continuous ambient-complete filtration, `B none = W⁰` and `B (some i) = W^i`
form an independent filtered pre-Brownian family with a.s. continuous paths, `N` is a Poisson
random measure with intensity `nnvolume ⊗ ν` adapted to `ℱ` with independent future increments,
and `(B, N)` are mutually independent. -/
def HasMultiAgentDrivers {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × E))
    (ν : Measure E) : Prop :=
  IsProbabilityMeasure P ∧
  ℱ.SatisfiesStandardHypotheses P ∧
  IsFilteredIndepPreBrownian ℱ B P ∧
  (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
  IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
  (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
    Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
      inferInstance) (ℱ s) P) ∧
  IndepFun (fun ω k t ↦ B k t ω) N P ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
      (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance))
      (ℱ s) P)

theorem hasMultiAgentDrivers_iff {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × E))
    (ν : Measure E) :
    HasMultiAgentDrivers P ℱ B N ν ↔
      IsProbabilityMeasure P ∧
      ℱ.SatisfiesStandardHypotheses P ∧
      IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
      (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
        Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance) (ℱ s) P) ∧
      IndepFun (fun ω k t ↦ B k t ω) N P ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
          (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
            inferInstance)) (ℱ s) P) :=
  Iff.rfl

/-- Probabilistic driver assumptions for a single/representative investor in the mean-field game
(`Section 3.1`): two independent filtered Brownian motions `B false = W` (idiosyncratic) and
`B true = W⁰` (common), plus an independent Poisson random measure `N` on `ℝ≥0 × (Ec × Ei)` with
intensity `nnvolume ⊗ ν`. -/
def HasMeanFieldDrivers {Ω Ec Ei : Type*} [MeasurableSpace Ω] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Bool → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei)))
    (ν : Measure (Ec × Ei)) : Prop :=
  IsProbabilityMeasure P ∧
  ℱ.SatisfiesStandardHypotheses P ∧
  IsFilteredIndepPreBrownian ℱ B P ∧
  (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
  IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
  (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × Ei)), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
    Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
      inferInstance) (ℱ s) P) ∧
  IndepFun (fun ω k t ↦ B k t ω) N P ∧
  (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
      (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance))
      (ℱ s) P)

theorem hasMeanFieldDrivers_iff {Ω Ec Ei : Type*} [MeasurableSpace Ω] [MeasurableSpace Ec]
    [MeasurableSpace Ei] (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Bool → ℝ≥0 → Ω → ℝ) (N : Ω → Measure (ℝ≥0 × (Ec × Ei)))
    (ν : Measure (Ec × Ei)) :
    HasMeanFieldDrivers P ℱ B N ν ↔
      IsProbabilityMeasure P ∧
      ℱ.SatisfiesStandardHypotheses P ∧
      IsFilteredIndepPreBrownian ℱ B P ∧
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
      IsPoissonRandomMeasure P N (nnvolume.prod ν) ∧
      (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × (Ec × Ei)), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
        Measurable[ℱ s] (fun ω ↦ N ω A)) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance) (ℱ s) P) ∧
      IndepFun (fun ω k t ↦ B k t ω) N P ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
        Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
          (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
            inferInstance)) (ℱ s) P) :=
  Iff.rfl

/-! ### 5. Multi-Agent Strategies, Wealth Processes, and Nash Equilibrium -/

/-- Admissible strategy set `𝒜^i` (`Proposition prop:admissible_strategy`): a field
`φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ` that is `ℱ.predictable ⊗ ℬ(ℝ)`-measurable, lies in `barPhi z`
for all `t ≤ T`, `ω : Ω`, and `z`, and keeps its default stock weight `φ_hat ((t, ω), 0)` in
`barPhi 0` for all `t : ℝ≥0` (extending `[0, T]` strategies trivially to `[0, ∞)` so
`localItoIntegral` is well-defined without altering wealth on `[0, T]`). -/
def IsAdmissibleTypeStrategy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (barPhi : ℝ → Set ℝ)
    (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) : Prop :=
  Measurable[ℱ.predictable.prod inferInstance] φ_hat ∧
    (∀ t ≤ T, ∀ ω, ∀ z, φ_hat ((t, ω), z) ∈ barPhi z) ∧
    (∀ t ω, φ_hat ((t, ω), 0) ∈ barPhi 0)

@[simp]
theorem isAdmissibleTypeStrategy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (barPhi : ℝ → Set ℝ)
    (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) :
    IsAdmissibleTypeStrategy ℱ T barPhi φ_hat ↔
      Measurable[ℱ.predictable.prod inferInstance] φ_hat ∧
        (∀ t ≤ T, ∀ ω, ∀ z, φ_hat ((t, ω), z) ∈ barPhi z) ∧
        (∀ t ω, φ_hat ((t, ω), 0) ∈ barPhi 0) :=
  Iff.rfl

/-- Signal-driven strategy form (`Definition defn:signal-driven_strategy`): time- and
`ω`-independent strategy `φ_hat ((t, ω), z) = π z` for a Borel-measurable `π : ℝ → ℝ`. -/
def IsSignalDrivenField {Ω : Type*} (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) (π : ℝ → ℝ) : Prop :=
  Measurable π ∧ ∀ t ω z, φ_hat ((t, ω), z) = π z

@[simp]
theorem isSignalDrivenField_iff {Ω : Type*} (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) (π : ℝ → ℝ) :
    IsSignalDrivenField φ_hat π ↔ Measurable π ∧ ∀ t ω z, φ_hat ((t, ω), z) = π z :=
  Iff.rfl

/-- Canonical `ℱ.predictable ⊗ ℬ(ℝ)`-measurable lift `(p, z) ↦ π z` of a deterministic
signal-driven rule `π : ℝ → ℝ`. -/
def signalDrivenLift (Ω : Type*) (π : ℝ → ℝ) : (ℝ≥0 × Ω) × ℝ → ℝ :=
  fun p ↦ π p.2

@[simp]
theorem signalDrivenLift_apply (Ω : Type*) (π : ℝ → ℝ) (p : (ℝ≥0 × Ω) × ℝ) :
    signalDrivenLift Ω π p = π p.2 := by
  rfl

theorem measurable_signalDrivenLift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {π : ℝ → ℝ} (hπ : Measurable π) :
    Measurable[ℱ.predictable.prod inferInstance] (signalDrivenLift Ω π) :=
  hπ.comp measurable_snd

/-- Investor wealth process `X^φ` (`\eqref{eq:wealth}`, `\eqref{eq:wealth_dynamics}`) under
strategy field `φ_hat`, driven by idiosyncratic Brownian motion `W`, common Brownian motion `W⁰`,
and Poisson random measure `N`. -/
def multiAgentWealth {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (ty : InvestorType E)
    (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ty.x₀ *
    Real.exp (∫ s in Set.Ioc 0 t, (ty.r + φ_hat ((s, ω), 0) * (ty.κ - ty.r)) ∂nnvolume) *
    hW.stochasticExp (fun s ω' ↦ ty.σ * φ_hat ((s, ω'), 0)) t ω *
    hW0.stochasticExp (fun s ω' ↦ ty.σ₀ * φ_hat ((s, ω'), 0)) t ω *
    Real.exp (∫ p in Set.Ioc 0 t ×ˢ Set.univ,
      Real.log (1 + φ_hat ((p.1, ω), ty.ζ p.2) * ty.η p.2) ∂(N ω))

theorem multiAgentWealth_def {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (ty : InvestorType E)
    (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    multiAgentWealth hW hW0 N ty φ_hat t ω =
      ty.x₀ *
        Real.exp (∫ s in Set.Ioc 0 t, (ty.r + φ_hat ((s, ω), 0) * (ty.κ - ty.r)) ∂nnvolume) *
        hW.stochasticExp (fun s ω' ↦ ty.σ * φ_hat ((s, ω'), 0)) t ω *
        hW0.stochasticExp (fun s ω' ↦ ty.σ₀ * φ_hat ((s, ω'), 0)) t ω *
        Real.exp (∫ p in Set.Ioc 0 t ×ˢ Set.univ,
          Real.log (1 + φ_hat ((p.1, ω), ty.ζ p.2) * ty.η p.2) ∂(N ω)) := by
  rfl

theorem multiAgentWealth_pos_of_pos_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW0 : IsFilteredPreBrownianReal ℱ W0 P)
    (N : Ω → Measure (ℝ≥0 × E)) (ty : InvestorType E)
    (φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < multiAgentWealth hW hW0 N ty φ_hat t ω := by
  rw [multiAgentWealth_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos ty.x₀_pos (Real.exp_pos _))
    (hW.stochasticExp_pos _ t ω)) (hW0.stochasticExp_pos _ t ω)) (Real.exp_pos _)

/-- Geometric mean wealth of investor `i`'s peers `X̄^{-i}_t = (∏_{j ≠ i} X^j_t)^{1/n}`
(`\eqref{eq:geometric_mean}`, with the `X^j_t` typo in `main.tex:228` corrected). -/
def peerGeometricMeanWealth {n : ℕ} {Ω : Type*} (i : Fin (n + 1))
    (X : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, X j t ω) ^ ((n : ℝ)⁻¹)

theorem peerGeometricMeanWealth_def {n : ℕ} {Ω : Type*} (i : Fin (n + 1))
    (X : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    peerGeometricMeanWealth i X t ω =
      (∏ j ∈ Finset.univ.erase i, X j t ω) ^ ((n : ℝ)⁻¹) := by
  rfl

theorem peerGeometricMeanWealth_pos {n : ℕ} {Ω : Type*} (i : Fin (n + 1))
    (X : Fin (n + 1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hpos : ∀ j ≠ i, 0 < X j t ω) :
    0 < peerGeometricMeanWealth i X t ω := by
  rw [peerGeometricMeanWealth_def]
  exact Real.rpow_pos_of_pos
    (Finset.prod_pos fun j hj ↦ hpos j (Finset.ne_of_mem_erase hj)) _

/-- Investor `i`'s objective functional `J^i(φ^i; φ^{-i}) = E[u_i(X^i_T, X̄^{-i}_T)]`
(`\eqref{eq:investor_optimization_problem}`). -/
def multiAgentObjective {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (i : Fin (n + 1)) (φ : Fin (n + 1) → (ℝ≥0 × Ω) × ℝ → ℝ) : ℝ :=
  ∫ ω, relUtilityReal (ty i).α (ty i).θ
    (multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some i))
      (hB.coord_isFilteredPreBrownianReal none) N (ty i) (φ i) T ω)
    (peerGeometricMeanWealth i
      (fun j ↦ multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some j))
        (hB.coord_isFilteredPreBrownianReal none) N (ty j) (φ j)) T ω) ∂P

theorem multiAgentObjective_def {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (i : Fin (n + 1)) (φ : Fin (n + 1) → (ℝ≥0 × Ω) × ℝ → ℝ) :
    multiAgentObjective hB N ty T i φ =
      ∫ ω, relUtilityReal (ty i).α (ty i).θ
        (multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some i))
          (hB.coord_isFilteredPreBrownianReal none) N (ty i) (φ i) T ω)
        (peerGeometricMeanWealth i
          (fun j ↦ multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some j))
            (hB.coord_isFilteredPreBrownianReal none) N (ty j) (φ j)) T ω) ∂P := by
  rfl

/-- Nash equilibrium in admissible strategies (`Definition defn:nashequilibrium`): each investor
`i` maximizes `J^i(·; π^{-i})` over all admissible `φ^i ∈ 𝒜^i`. -/
def IsNashEquilibrium {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π_star : Fin (n + 1) → (ℝ≥0 × Ω) × ℝ → ℝ) : Prop :=
  (∀ i, IsAdmissibleTypeStrategy ℱ T (barPhi i) (π_star i)) ∧
  ∀ i (φ_i : (ℝ≥0 × Ω) × ℝ → ℝ),
    IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_i →
      multiAgentObjective hB N ty T i (Function.update π_star i φ_i) ≤
        multiAgentObjective hB N ty T i π_star

theorem isNashEquilibrium_iff {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π_star : Fin (n + 1) → (ℝ≥0 × Ω) × ℝ → ℝ) :
    IsNashEquilibrium hB N ty T barPhi π_star ↔
      (∀ i, IsAdmissibleTypeStrategy ℱ T (barPhi i) (π_star i)) ∧
      ∀ i (φ_i : (ℝ≥0 × Ω) × ℝ → ℝ),
        IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_i →
          multiAgentObjective hB N ty T i (Function.update π_star i φ_i) ≤
            multiAgentObjective hB N ty T i π_star :=
  Iff.rfl

/-- Signal-driven Nash equilibrium (`Definition defn:signaldrivennashequilibrium`): a deterministic
Borel strategy vector `(π^1, ..., π^{n+1})` whose lifted strategies form a Nash equilibrium over
all admissible strategies `𝒜^1 × ... × 𝒜^{n+1}`. -/
def IsSignalDrivenNashEquilibrium {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π_star : Fin (n + 1) → ℝ → ℝ) : Prop :=
  (∀ i, Measurable (π_star i)) ∧
    IsNashEquilibrium hB N ty T barPhi (fun i ↦ signalDrivenLift Ω (π_star i))

theorem isSignalDrivenNashEquilibrium_iff {n : ℕ} {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (N : Ω → Measure (ℝ≥0 × E))
    (ty : Fin (n + 1) → InvestorType E) (T : ℝ≥0)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π_star : Fin (n + 1) → ℝ → ℝ) :
    IsSignalDrivenNashEquilibrium hB N ty T barPhi π_star ↔
      (∀ i, Measurable (π_star i)) ∧
        IsNashEquilibrium hB N ty T barPhi (fun i ↦ signalDrivenLift Ω (π_star i)) :=
  Iff.rfl

end Papers.arxiv_2503_16039

end
