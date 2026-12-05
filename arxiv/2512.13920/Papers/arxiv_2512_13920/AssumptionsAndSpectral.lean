module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.PLEnvelope
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2512_13920.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczGrowth

/-!
# Problem Assumptions 1–3 and PL Maximum-Envelope Smoothness

Formalization of Assumptions 1–3 of `arXiv:2512.13920v1`, the expectation-to-deterministic
smoothness bridge, Danskin-type maximum-envelope differentiability and smoothness (including a
counterexample showing the sharpness of `L_f + κ L_f` over `L_f + κ L_f / 2`), and conditional
gradient noise moment bounds.

## Main declarations

* `maxEnvelope`, `optEnvelopeVal`, `conditionNumber`, `CostFunctionAssumption`,
  `ExpectedSmoothnessAssumption`: Assumption 1 (one-sided `ν`-PL minimax objective) and
  Assumption 2 (expected `L_f`-smoothness of local stochastic gradients).
* `norm_localGrad_sub_sq_le_of_expectedSmoothness`, `norm_avg_sub_sq_le`,
  `exists_maxEnvelope_maximizer`, `hasGradientAt_maxEnvelope`, `hasLipschitzGrad_maxEnvelope`,
  `norm_grad_maxEnvelope_sub_sq_le`, `danskin_half_kappa_counterexample`: deterministic smoothness
  bridge via Jensen's inequality, Danskin-type PL envelope attainment and
  `(L_f + κ L_f)`-smoothness, and the `K = d₁ = d₂ = 1` quadratic counterexample refuting
  `L_f + κ L_f / 2`.
* `GradientNoiseAssumption`, `integral_gradNoise_unbiased_and_var_le`: Assumption 3 (conditionally
  unbiased bounded-variance gradient noise) and tower-property moment consequences.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.1, lines 1085–1141):
  `\label{main:assumption:costfunction}`,
  Danskin-type envelope claim (lines 1127–1128), and `\label{main:assumptions:gradientnoise}`.

## Formalization Notes

* Section 3.1, lines 1127–1128 (`arXiv:2512.13920v1`): under Assumptions 1 and 2, the maximum
  envelope `P(x) = max_y J(x, y)` is stated to be `(L_f + κ L_f / 2)`-smooth (`κ = L_f / ν`).
  Theorem `danskin_half_kappa_counterexample` exhibits `K = 1, d₁ = 1, d₂ = 1` with
  `J(x, y) = 10 x y - y² / 2` (`ν = 1, L_f = √101`) satisfying Assumptions 1 and 2 whose envelope
  `P(x) = 50 x²` has gradient Lipschitz constant `100 > √101 + 101 / 2`. Theorem
  `hasLipschitzGrad_maxEnvelope` proves the sharp modulus `L_f + κ L_f` (and
  `L_f * √(1 + κ²)`).
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Assumptions 1–2, PL Envelope Smoothness, and Discrepancy 1 Counterexample -/

/-- Pointwise maximum envelope `P(x) = sup_y J(x, y)`. -/
abbrev maxEnvelope {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) : LocalVec d₁ → ℝ :=
  Optimization.plMaxEnvelope J

theorem maxEnvelope_def {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) (x : LocalVec d₁) :
    maxEnvelope J x = Optimization.plMaxEnvelope J x := by rfl

/-- Optimal primal envelope value `P^\star = inf_x P(x)`. -/
def optEnvelopeVal {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) : ℝ :=
  sInf (Set.range (Optimization.plMaxEnvelope J))

theorem optEnvelopeVal_def {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ) :
    optEnvelopeVal J = sInf (Set.range (Optimization.plMaxEnvelope J)) := by rfl

/-- Lower bound `P^\star ≤ P(x)` when `P` is bounded below. -/
theorem optEnvelopeVal_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    (hbdd : BddBelow (Set.range (Optimization.plMaxEnvelope J))) (x : LocalVec d₁) :
    optEnvelopeVal J ≤ Optimization.plMaxEnvelope J x :=
  csInf_le hbdd (Set.mem_range_self x)

/-- Minimax condition number `κ = L_f / ν`. -/
def conditionNumber (L_f ν : ℝ) : ℝ := L_f / ν

theorem conditionNumber_def (L_f ν : ℝ) : conditionNumber L_f ν = L_f / ν := by rfl

theorem conditionNumber_pos {L_f ν : ℝ} (hLf : 0 < L_f) (hν : 0 < ν) :
    0 < conditionNumber L_f ν := div_pos hLf hν

theorem conditionNumber_nonneg {L_f ν : ℝ} (hLf : 0 ≤ L_f) (hν : 0 ≤ ν) :
    0 ≤ conditionNumber L_f ν := div_nonneg hLf hν

/-- **Assumption 1 (Cost function)**: `J` has partial
Fréchet gradients `gx` and `gy`, is bounded above in `y` for every `x`, satisfies the one-sided
`ν`-Polyak–Łojasiewicz inequality (`ν > 0`) in `y`, and its maximum envelope `P(x)` is bounded
below (`P^\star > -∞`). -/
def CostFunctionAssumption {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ)
    (gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (ν : ℝ) : Prop :=
  0 < ν ∧
    (∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x) ∧
    (∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y) ∧
    (∀ x, BddAbove (Set.range (J x))) ∧
    (∀ x y, 2 * ν * (Optimization.plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2) ∧
    BddBelow (Set.range (Optimization.plMaxEnvelope J))

theorem costFunctionAssumption_iff {d₁ d₂ : ℕ} (J : LocalVec d₁ → LocalVec d₂ → ℝ)
    (gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂) (ν : ℝ) :
    CostFunctionAssumption J gx gy ν ↔
      0 < ν ∧
        (∀ x y, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x) ∧
        (∀ x y, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y) ∧
        (∀ x, BddAbove (Set.range (J x))) ∧
        (∀ x y, 2 * ν * (Optimization.plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2) ∧
        BddBelow (Set.range (Optimization.plMaxEnvelope J)) := by rfl

/-- **Assumption 2 (Expected smoothness)**: the local
stochastic loss gradients `gradXQ k` and `gradYQ k` are square-integrable and `L_f`-Lipschitz in
mean square (`L_f > 0`) under the reference sample laws `ξRef k`. -/
def ExpectedSmoothnessAssumption {K d₁ d₂ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (ξRef : Fin K → Ω → Ξ) (L_f : ℝ) : Prop :=
  0 < L_f ∧
    (∀ k x y, MemLp (fun ω ↦ gradXQ k x y (ξRef k ω)) 2 μ) ∧
    (∀ k x y, MemLp (fun ω ↦ gradYQ k x y (ξRef k ω)) 2 μ) ∧
    (∀ k x₁ x₂ y₁ y₂,
      ∫ ω, ‖gradXQ k x₁ y₁ (ξRef k ω) - gradXQ k x₂ y₂ (ξRef k ω)‖ ^ 2 ∂μ ≤
        L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
    (∀ k x₁ x₂ y₁ y₂,
      ∫ ω, ‖gradYQ k x₁ y₁ (ξRef k ω) - gradYQ k x₂ y₂ (ξRef k ω)‖ ^ 2 ∂μ ≤
        L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))

theorem expectedSmoothnessAssumption_iff {K d₁ d₂ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (ξRef : Fin K → Ω → Ξ) (L_f : ℝ) :
    ExpectedSmoothnessAssumption μ gradXQ gradYQ ξRef L_f ↔
      0 < L_f ∧
        (∀ k x y, MemLp (fun ω ↦ gradXQ k x y (ξRef k ω)) 2 μ) ∧
        (∀ k x y, MemLp (fun ω ↦ gradYQ k x y (ξRef k ω)) 2 μ) ∧
        (∀ k x₁ x₂ y₁ y₂,
          ∫ ω, ‖gradXQ k x₁ y₁ (ξRef k ω) - gradXQ k x₂ y₂ (ξRef k ω)‖ ^ 2 ∂μ ≤
            L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
        (∀ k x₁ x₂ y₁ y₂,
          ∫ ω, ‖gradYQ k x₁ y₁ (ξRef k ω) - gradYQ k x₂ y₂ (ξRef k ω)‖ ^ 2 ∂μ ≤
            L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by rfl

private lemma norm_integral_sq_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Ω → E} (hZ : MemLp Z 2 μ) :
    ‖∫ ω, Z ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, ‖Z ω‖ ∂μ
  have hc_ge : ‖∫ ω, Z ω ∂μ‖ ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm Z) 2
  have hint1 : Integrable (fun ω ↦ ‖Z ω‖) μ := (hZ.integrable one_le_two).norm
  have hint2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ.integrable_norm_pow two_ne_zero
  have hpt : ∀ ω, 2 * c * ‖Z ω‖ - c ^ 2 ≤ ‖Z ω‖ ^ 2 := fun ω ↦ by
    linarith [sq_nonneg (‖Z ω‖ - c)]
  have hint_lhs : Integrable (fun ω ↦ 2 * c * ‖Z ω‖ - c ^ 2) μ :=
    (hint1.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have hle := integral_mono hint_lhs hint2 hpt
  rw [integral_sub (hint1.const_mul (2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  change 2 * c * c - c ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ at hle
  linarith

/-- Under Assumption 2, each local expected gradient `gradXJ k` and `gradYJ k` is deterministically
`L_f`-Lipschitz in squared Euclidean norm. -/
theorem norm_localGrad_sub_sq_le_of_expectedSmoothness {K d₁ d₂ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {ξRef : Fin K → Ω → Ξ} {L_f : ℝ}
    (hES : ExpectedSmoothnessAssumption μ gradXQ gradYQ ξRef L_f)
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    (hXJ : ∀ k x y, gradXJ k x y = ∫ ω, gradXQ k x y (ξRef k ω) ∂μ)
    (hYJ : ∀ k x y, gradYJ k x y = ∫ ω, gradYQ k x y (ξRef k ω) ∂μ) (k : Fin K)
    (x₁ x₂ : LocalVec d₁) (y₁ y₂ : LocalVec d₂) :
    ‖gradXJ k x₁ y₁ - gradXJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ∧
      ‖gradYJ k x₁ y₁ - gradYJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  rcases hES with ⟨_, hmx, hmy, hlx, hly⟩
  constructor
  · rw [hXJ k x₁ y₁, hXJ k x₂ y₂,
      ← integral_sub ((hmx k x₁ y₁).integrable one_le_two) ((hmx k x₂ y₂).integrable one_le_two)]
    exact (norm_integral_sq_le_integral_norm_sq ((hmx k x₁ y₁).sub (hmx k x₂ y₂))).trans
      (hlx k x₁ x₂ y₁ y₂)
  · rw [hYJ k x₁ y₁, hYJ k x₂ y₂,
      ← integral_sub ((hmy k x₁ y₁).integrable one_le_two) ((hmy k x₂ y₂).integrable one_le_two)]
    exact (norm_integral_sq_le_integral_norm_sq ((hmy k x₁ y₁).sub (hmy k x₂ y₂))).trans
      (hly k x₁ x₂ y₁ y₂)

/-- Averaging `K` local `L_f`-Lipschitz vector maps preserves the `L_f`-Lipschitz bound. -/
theorem norm_avg_sub_sq_le {K d₁ d₂ d : ℕ} [NeZero K] {L_f : ℝ}
    {gLoc : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    {gAvg : LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hgAvg : ∀ x y, gAvg x y = (K : ℝ)⁻¹ • ∑ k : Fin K, gLoc k x y)
    (hLoc : ∀ k x₁ x₂ y₁ y₂,
      ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : LocalVec d₁) (y₁ y₂ : LocalVec d₂) :
    ‖gAvg x₁ y₁ - gAvg x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hsub : gAvg x₁ y₁ - gAvg x₂ y₂ =
      (K : ℝ)⁻¹ • ∑ k : Fin K, (gLoc k x₁ y₁ - gLoc k x₂ y₂) := by
    rw [hgAvg x₁ y₁, hgAvg x₂ y₂, ← smul_sub, Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKpos.le), mul_pow]
  have htri : ‖∑ k : Fin K, (gLoc k x₁ y₁ - gLoc k x₂ y₂)‖ ≤
      ∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ := norm_sum_le _ _
  have hcs : (∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖) ^ 2 ≤
      (K : ℝ) * ∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin K ↦ (1 : ℝ)) (fun k : Fin K ↦ ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖)
  calc ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K, (gLoc k x₁ y₁ - gLoc k x₂ y₂)‖ ^ 2
      ≤ ((K : ℝ)⁻¹) ^ 2 * (∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
    _ ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gLoc k x₁ y₁ - gLoc k x₂ y₂‖ ^ 2 := by
        field_simp [hKpos.ne']
    _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hLoc k x₁ x₂ y₁ y₂) (by positivity)
    _ = L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
        simp [Finset.sum_const, hKpos.ne']

/-- **PL maximum-envelope attainment**: under Assumption 1 and deterministic `L_f`-Lipschitzness of
`gy`, there exists `yOpt : LocalVec d₁ → LocalVec d₂` attaining `maxEnvelope J x` with
`gy x (yOpt x) = 0` for every `x`. -/
theorem exists_maxEnvelope_maximizer {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f ν : ℝ}
    (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    ∃ yOpt : LocalVec d₁ → LocalVec d₂,
      (∀ x, J x (yOpt x) = Optimization.plMaxEnvelope J x) ∧ (∀ x, gy x (yOpt x) = 0) := by
  rcases hCost with ⟨hν, _, hdy, hbdd, hpl, _⟩
  choose yOpt hyEq hgy0 using fun x : LocalVec d₁ ↦
    Optimization.exists_eq_plMaxEnvelope hLf hν hdy hlip_y hbdd hpl x
  exact ⟨yOpt, hyEq, hgy0⟩

/-- **Danskin-type gradient identity** (Section 3.1, line 1128): under Assumption 1 and
deterministic `L_f`-Lipschitzness of `gx, gy`, `∇ P(x) = ∇_x J(x, y^o(x))` at any maximizer
`J x yStar = P(x)`. -/
theorem hasGradientAt_maxEnvelope {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f ν : ℝ}
    (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : LocalVec d₁} {yStar : LocalVec d₂} (hyStar : J x yStar = Optimization.plMaxEnvelope J x) :
    HasGradientAt (Optimization.plMaxEnvelope J) (gx x yStar) x := by
  rcases hCost with ⟨hν, hdx, hdy, hbdd, hpl, _⟩
  exact Optimization.hasGradientAt_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyStar

/-- **Repaired Danskin-type envelope smoothness** (Section 3.1, lines 1127–1128): under
Assumption 1 and deterministic `L_f`-Lipschitzness of `gx, gy`, the maximum envelope `P(x)` has
`(L_f + κ L_f)`-Lipschitz gradient `x ↦ gx x (yOpt x)` (where `κ = L_f / ν`). -/
theorem hasLipschitzGrad_maxEnvelope {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f ν : ℝ}
    (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {yOpt : LocalVec d₁ → LocalVec d₂}
    (hyOpt : ∀ x, J x (yOpt x) = Optimization.plMaxEnvelope J x) :
    TauCeti.HasLipschitzGrad (L_f + conditionNumber L_f ν * L_f)
      (Optimization.plMaxEnvelope J) (fun x ↦ gx x (yOpt x)) := by
  rcases hCost with ⟨hν, hdx, hdy, hbdd, hpl, _⟩
  rw [conditionNumber_def]
  exact Optimization.hasLipschitzGrad_plMaxEnvelope hLf hν hdx hdy hlip_x hlip_y hbdd hpl hyOpt

/-- **Envelope gradient approximation error via dual suboptimality**: whenever
`J x yStar = P(x)`, `‖gx x yStar - gx x y‖² ≤ 2 κ L_f (P(x) - J(x, y))`. -/
theorem norm_grad_maxEnvelope_sub_sq_le {d₁ d₂ : ℕ} {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f ν : ℝ}
    (hCost : CostFunctionAssumption J gx gy ν) (hLf : 0 ≤ L_f)
    (hlip_x : ∀ x₁ x₂ y₁ y₂,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hlip_y : ∀ x₁ x₂ y₁ y₂,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : LocalVec d₁} {yStar : LocalVec d₂} (hyStar : J x yStar = Optimization.plMaxEnvelope J x)
    (y : LocalVec d₂) :
    ‖gx x yStar - gx x y‖ ^ 2 ≤
      2 * conditionNumber L_f ν * L_f * (Optimization.plMaxEnvelope J x - J x y) := by
  rcases hCost with ⟨hν, hdx, hdy, hbdd, hpl, _⟩
  have h := Optimization.norm_grad_plMaxEnvelope_sub_sq_le hLf hν hdx hdy hlip_x hlip_y hbdd hpl
    hyStar y
  rwa [conditionNumber_def, show 2 * (L_f / ν) * L_f = 2 * L_f ^ 2 / ν by ring]

/-- **Counterexample to the halved smoothness modulus `L_f + κ L_f / 2`** (Section 3.1, lines
1127–1128, `arXiv:2512.13920v1`): on `K = 1, d₁ = 1, d₂ = 1` (`LocalVec 1`) with
`J(x, y) = 10 x₀ y₀ - y₀² / 2`, `ν = 1`, and `L_f = √101` on `Measure.dirac ()`, both
`CostFunctionAssumption` and `ExpectedSmoothnessAssumption` hold, `yOpt x = 10 • x` uniquely
attains `P(x) = 50 x₀²`, yet `P` fails `HasLipschitzGrad (L_f + κ L_f / 2)`. -/
theorem danskin_half_kappa_counterexample :
    let J : LocalVec 1 → LocalVec 1 → ℝ := fun x y ↦ 10 * x 0 * y 0 - (1 / 2) * (y 0) ^ 2
    let gx : LocalVec 1 → LocalVec 1 → LocalVec 1 :=
      fun _ y ↦ WithLp.toLp 2 (fun _ ↦ 10 * y 0)
    let gy : LocalVec 1 → LocalVec 1 → LocalVec 1 :=
      fun x y ↦ WithLp.toLp 2 (fun _ ↦ 10 * x 0 - y 0)
    let yOpt : LocalVec 1 → LocalVec 1 := fun x ↦ (10 : ℝ) • x
    let L_f : ℝ := Real.sqrt 101
    CostFunctionAssumption J gx gy 1 ∧
      ExpectedSmoothnessAssumption (K := 1) (Measure.dirac ())
        (fun _ x y (_ : Unit) ↦ gx x y) (fun _ x y (_ : Unit) ↦ gy x y)
        (fun _ _ ↦ ()) L_f ∧
      (∀ x, J x (yOpt x) = Optimization.plMaxEnvelope J x ∧ gy x (yOpt x) = 0) ∧
      ¬ TauCeti.HasLipschitzGrad (L_f + conditionNumber L_f 1 * L_f / 2)
          (Optimization.plMaxEnvelope J) (fun x ↦ gx x (yOpt x)) := by
  dsimp only
  let J : LocalVec 1 → LocalVec 1 → ℝ := fun x y ↦ 10 * x 0 * y 0 - (1 / 2) * (y 0) ^ 2
  let gx : LocalVec 1 → LocalVec 1 → LocalVec 1 :=
    fun _ y ↦ WithLp.toLp 2 (fun _ ↦ 10 * y 0)
  let gy : LocalVec 1 → LocalVec 1 → LocalVec 1 :=
    fun x y ↦ WithLp.toLp 2 (fun _ ↦ 10 * x 0 - y 0)
  let yOpt : LocalVec 1 → LocalVec 1 := fun x ↦ (10 : ℝ) • x
  let ev0 : LocalVec 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hnorm_sq : ∀ u : LocalVec 1, ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hinner : ∀ u v : LocalVec 1, ⟪u, v⟫ = u 0 * v 0 := fun u v ↦ by
    simp [PiLp.inner_apply, mul_comm]
  have hdx : ∀ x y : LocalVec 1, HasFDerivAt (fun x' ↦ J x' y) (innerSL ℝ (gx x y)) x :=
    fun x y ↦ by
      have h1 := ((ev0.hasFDerivAt (x := x)).const_mul (10 * y 0)).sub_const ((1 / 2) * (y 0) ^ 2)
      have hfun : (fun x' : LocalVec 1 ↦ 10 * y 0 * ev0 x' - (1 / 2) * (y 0) ^ 2) =
          (fun x' ↦ J x' y) := by ext x'; dsimp [J, ev0]; ring
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext v; simp [innerSL_apply_apply, hinner, gx, ev0]
  have hdy : ∀ x y : LocalVec 1, HasFDerivAt (fun y' ↦ J x y') (innerSL ℝ (gy x y)) y :=
    fun x y ↦ by
      have hlin := (ev0.hasFDerivAt (x := y)).const_mul (10 * x 0)
      have hquad := ((ev0.hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ)
      have h1 := hlin.sub hquad
      have hfun : ((fun y' : LocalVec 1 ↦ 10 * x 0 * ev0 y') -
          fun y' : LocalVec 1 ↦ (1 / 2 : ℝ) * ev0 y' ^ 2) =
          (fun y' ↦ J x y') := by ext y'; rfl
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        innerSL_apply_apply, hinner, gy, ev0, EuclideanSpace.proj]
      dsimp
      ring
  have hmax : ∀ x : LocalVec 1, IsMaxOn (J x) Set.univ (yOpt x) := fun x y _ ↦ by
    change J x y ≤ J x (yOpt x)
    dsimp [J, yOpt]; nlinarith [sq_nonneg (y 0 - 10 * x 0)]
  have hbdd : ∀ x : LocalVec 1, BddAbove (Set.range (J x)) := fun x ↦
    ⟨50 * (x 0) ^ 2, by rintro _ ⟨y, rfl⟩; dsimp [J]; nlinarith [sq_nonneg (y 0 - 10 * x 0)]⟩
  have henv : ∀ x : LocalVec 1, Optimization.plMaxEnvelope J x = 50 * (x 0) ^ 2 := fun x ↦ by
    rw [Optimization.plMaxEnvelope_eq_of_isMaxOn (hmax x)]; dsimp [J, yOpt]; ring
  have hpl : ∀ x y : LocalVec 1,
      2 * 1 * (Optimization.plMaxEnvelope J x - J x y) ≤ ‖gy x y‖ ^ 2 := fun x y ↦ by
    rw [henv x, hnorm_sq]; dsimp [J, gy]; linarith [sq_nonneg (10 * x 0 - y 0)]
  have hbddBelow : BddBelow (Set.range (Optimization.plMaxEnvelope J)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; rw [henv x]; positivity⟩
  have hlx : ∀ x₁ x₂ y₁ y₂ : LocalVec 1,
      ‖gx x₁ y₁ - gx x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ x₂ y₁ y₂ ↦ by
      rw [hnorm_sq, hnorm_sq, hnorm_sq, Real.sq_sqrt (by norm_num)]
      simp only [PiLp.sub_apply, gx]
      nlinarith [sq_nonneg (x₁ 0 - x₂ 0), sq_nonneg (y₁ 0 - y₂ 0)]
  have hly : ∀ x₁ x₂ y₁ y₂ : LocalVec 1,
      ‖gy x₁ y₁ - gy x₂ y₂‖ ^ 2 ≤ Real.sqrt 101 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ x₂ y₁ y₂ ↦ by
      rw [hnorm_sq, hnorm_sq, hnorm_sq, Real.sq_sqrt (by norm_num)]
      simp only [PiLp.sub_apply, gy]
      nlinarith [sq_nonneg ((x₁ 0 - x₂ 0) + 10 * (y₁ 0 - y₂ 0))]
  refine ⟨⟨zero_lt_one, hdx, hdy, hbdd, hpl, hbddBelow⟩, ?_, ?_, ?_⟩
  · refine ⟨by positivity,
      fun _ x y ↦ MemLp.of_bound (aestronglyMeasurable_const) ‖gx x y‖ (.of_forall fun _ ↦ le_rfl),
      fun _ x y ↦ MemLp.of_bound (aestronglyMeasurable_const) ‖gy x y‖ (.of_forall fun _ ↦ le_rfl),
      fun _ x₁ x₂ y₁ y₂ ↦ by simpa using hlx x₁ x₂ y₁ y₂,
      fun _ x₁ x₂ y₁ y₂ ↦ by simpa using hly x₁ x₂ y₁ y₂⟩
  · intro x
    refine ⟨by rw [henv x]; dsimp [J, yOpt]; ring, ?_⟩
    ext i; fin_cases i; dsimp [gy, yOpt]; ring
  · intro h
    let e₁ : LocalVec 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hlip := h.lipschitz e₁ 0
    have he₁ : ‖e₁ - 0‖ = 1 := by
      rw [sub_zero, ← Real.sqrt_sq (norm_nonneg e₁), hnorm_sq]
      norm_num [e₁]
    have hge₁ : ‖gx e₁ (yOpt e₁) - gx 0 (yOpt 0)‖ = 100 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      simp only [PiLp.sub_apply, gx, yOpt, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, e₁]
      rw [show (10 * (10 * (1 : ℝ)) - 10 * (10 * 0)) ^ 2 = (100 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [he₁, hge₁, mul_one, conditionNumber_def, div_one, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)] at hlip
    have hsqrt_le : Real.sqrt 101 ≤ 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

/-! ### 2. Assumption 3: Conditionally Unbiased Bounded-Variance Gradient Noise -/

/-- **Assumption 3 (Gradient noise process)**: for an
`ℱ`-adapted sequence of local iterates `(xIter, yIter)` and stochastic sample process `ξ`, the
local stochastic gradients are square-integrable, conditionally unbiased given `ℱ i`, and have
conditional mean-square error at most `σ²` (`σ ≥ 0`). -/
def GradientNoiseAssumption {K d₁ d₂ : ℕ} {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (xIter : Fin K → ℕ → Ω → LocalVec d₁) (yIter : Fin K → ℕ → Ω → LocalVec d₂)
    (ξ : Fin K → ℕ → Ω → Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ k i, StronglyMeasurable[ℱ i] (xIter k i)) ∧
    (∀ k i, StronglyMeasurable[ℱ i] (yIter k i)) ∧
    (∀ k i, MemLp (fun ω ↦ gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω)) 2 μ) ∧
    (∀ k i, MemLp (fun ω ↦ gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω)) 2 μ) ∧
    (∀ k i, MemLp (fun ω ↦ gradXJ k (xIter k i ω) (yIter k i ω)) 2 μ) ∧
    (∀ k i, MemLp (fun ω ↦ gradYJ k (xIter k i ω) (yIter k i ω)) 2 μ) ∧
    (∀ k i, μ[fun ω ↦ gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) | ℱ i] =ᵐ[μ]
      fun ω ↦ gradXJ k (xIter k i ω) (yIter k i ω)) ∧
    (∀ k i, μ[fun ω ↦ gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) | ℱ i] =ᵐ[μ]
      fun ω ↦ gradYJ k (xIter k i ω) (yIter k i ω)) ∧
    (∀ k i,
      μ[fun ω ↦ ‖gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradXJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 | ℱ i] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
    (∀ k i,
      μ[fun ω ↦ ‖gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradYJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 | ℱ i] ≤ᵐ[μ] fun _ ↦ σ ^ 2)

theorem gradientNoiseAssumption_iff {K d₁ d₂ : ℕ} {Ω Ξ : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁)
    (gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (xIter : Fin K → ℕ → Ω → LocalVec d₁) (yIter : Fin K → ℕ → Ω → LocalVec d₂)
    (ξ : Fin K → ℕ → Ω → Ξ) (σ : ℝ) :
    GradientNoiseAssumption μ ℱ gradXQ gradYQ gradXJ gradYJ xIter yIter ξ σ ↔
      0 ≤ σ ∧
        (∀ k i, StronglyMeasurable[ℱ i] (xIter k i)) ∧
        (∀ k i, StronglyMeasurable[ℱ i] (yIter k i)) ∧
        (∀ k i, MemLp (fun ω ↦ gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω)) 2 μ) ∧
        (∀ k i, MemLp (fun ω ↦ gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω)) 2 μ) ∧
        (∀ k i, MemLp (fun ω ↦ gradXJ k (xIter k i ω) (yIter k i ω)) 2 μ) ∧
        (∀ k i, MemLp (fun ω ↦ gradYJ k (xIter k i ω) (yIter k i ω)) 2 μ) ∧
        (∀ k i, μ[fun ω ↦ gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) | ℱ i] =ᵐ[μ]
          fun ω ↦ gradXJ k (xIter k i ω) (yIter k i ω)) ∧
        (∀ k i, μ[fun ω ↦ gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) | ℱ i] =ᵐ[μ]
          fun ω ↦ gradYJ k (xIter k i ω) (yIter k i ω)) ∧
        (∀ k i,
          μ[fun ω ↦ ‖gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
            gradXJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 | ℱ i] ≤ᵐ[μ] fun _ ↦ σ ^ 2) ∧
        (∀ k i,
          μ[fun ω ↦ ‖gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
            gradYJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 | ℱ i] ≤ᵐ[μ] fun _ ↦ σ ^ 2) := by rfl

/-- Tower-property unconditional unbiasedness and variance bounds `𝔼‖∇Q - ∇J‖² ≤ σ²` under
`GradientNoiseAssumption`. -/
theorem integral_gradNoise_unbiased_and_var_le {K d₁ d₂ : ℕ} {Ω Ξ : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {xIter : Fin K → ℕ → Ω → LocalVec d₁} {yIter : Fin K → ℕ → Ω → LocalVec d₂}
    {ξ : Fin K → ℕ → Ω → Ξ} {σ : ℝ}
    (hGN : GradientNoiseAssumption μ ℱ gradXQ gradYQ gradXJ gradYJ xIter yIter ξ σ)
    (k : Fin K) (i : ℕ) :
    (∫ ω, (gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradXJ k (xIter k i ω) (yIter k i ω)) ∂μ = 0) ∧
      (∫ ω, (gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradYJ k (xIter k i ω) (yIter k i ω)) ∂μ = 0) ∧
      (∫ ω, ‖gradXQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradXJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
      (∫ ω, ‖gradYQ k (xIter k i ω) (yIter k i ω) (ξ k i ω) -
        gradYJ k (xIter k i ω) (yIter k i ω)‖ ^ 2 ∂μ ≤ σ ^ 2) := by
  rcases hGN with ⟨_, _, _, hmxQ, hmyQ, hmxJ, hmyJ, hubx, huby, hvx, hvy⟩
  have : SigmaFinite (μ.trim (ℱ.le i)) := (isFiniteMeasure_trim (ℱ.le i)).toSigmaFinite
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_sub ((hmxQ k i).integrable one_le_two) ((hmxJ k i).integrable one_le_two),
      ← integral_condExp (ℱ.le i), integral_congr_ae (hubx k i), sub_self]
  · rw [integral_sub ((hmyQ k i).integrable one_le_two) ((hmyJ k i).integrable one_le_two),
      ← integral_condExp (ℱ.le i), integral_congr_ae (huby k i), sub_self]
  · rw [← integral_condExp (ℱ.le i)]
    have hle := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hvx k i)
    simpa [integral_const, probReal_univ] using hle
  · rw [← integral_condExp (ℱ.le i)]
    have hle := integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) (hvy k i)
    simpa [integral_const, probReal_univ] using hle

end

end Papers.arxiv_2512_13920
