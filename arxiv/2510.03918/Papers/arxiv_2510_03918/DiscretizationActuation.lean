module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. Taylor, "Convex Pollution Control
   of Wastewater Treatment Systems", arXiv:2510.03918, https://arxiv.org/abs/2510.03918.
   Original paper copyright (c) 2025 Joshua A. Taylor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2510_03918.SewerNetwork
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist

/-!
# Time Discretization, Pipe Delays, Actuation Constraints, and Polyhedrality

This module formalizes discrete-time sewer-network dynamics, pipe transit delays, the actuation
feasible set `\Omega`, diversion-gate flow conservation, and finite-horizon polyhedrality:

1. **Adams–Moulton linear multistep schemes**: `Papers.arxiv_2510_03918.adamsMoulton1`
   (1-step order-2 trapezoidal rule) and `Papers.arxiv_2510_03918.adamsMoulton2` (2-step order-3
   Adams–Moulton), proving normalization, implicitness, consistency orders, leading error
   constants, zero-stability, `$A$`-stability of `adamsMoulton1`, non-`$A$`-stability of
   `adamsMoulton2`, and backward-indexed weight correspondence via
   `Papers.arxiv_2510_03918.amWeights1` and `Papers.arxiv_2510_03918.amWeights2`.
2. **Delayed discrete dynamics**: integer windows `TimeWindow`, `windowHorizon`, `windowIC`,
   `extendWindow`, delayed inflow `delayedTotalInflow`, delayed plant inlet concentration
   `delayedPlantInletConc`, discrete RHS operators `discVolumeRHS`, `discPlantConcRHS`,
   `discNonPlantMassRHS`, dynamics predicates `HasDiscVolumeDynamics`,
   `HasDiscPlantConcDynamics`, `HasDiscNonPlantMassDynamics`, volume telescoping conservation,
   lookback sufficiency (`K + dMax ≤ τIC`), and counterexample `paperLookback_insufficient`.
3. **Actuation feasible set `\Omega` and polyhedrality**: `ActuationConfig`, `IsInOmegaOn`,
   `HasPlantCSOEpigraphOn`, `section4_hold_overflow`, continuous- and discrete-time diversion-gate
   flow conservation, `TauCeti.IsConvexPolyhedron` / `IsClosed` / `Convex ℝ` for `omegaWindowSet`
   and `feasibleFlowWindowSet`, and a non-vacuity witness on `sampleThreeTankNetwork`.

## Main declarations

* **Adams–Moulton methods**: `Papers.arxiv_2510_03918.adamsMoulton1`,
  `Papers.arxiv_2510_03918.adamsMoulton2`,
  `Papers.arxiv_2510_03918.isNormalized_adamsMoulton1`,
  `Papers.arxiv_2510_03918.not_isExplicit_adamsMoulton1`,
  `Papers.arxiv_2510_03918.isConsistentOfOrder_adamsMoulton1`,
  `Papers.arxiv_2510_03918.errorConstant_three_adamsMoulton1`,
  `Papers.arxiv_2510_03918.isZeroStable_adamsMoulton1`,
  `Papers.arxiv_2510_03918.isMultistepAStable_adamsMoulton1`,
  `Papers.arxiv_2510_03918.isNormalized_adamsMoulton2`,
  `Papers.arxiv_2510_03918.not_isExplicit_adamsMoulton2`,
  `Papers.arxiv_2510_03918.isConsistentOfOrder_adamsMoulton2`,
  `Papers.arxiv_2510_03918.errorConstant_four_adamsMoulton2`,
  `Papers.arxiv_2510_03918.isZeroStable_adamsMoulton2`,
  `Papers.arxiv_2510_03918.not_isMultistepAStable_adamsMoulton2`,
  `Papers.arxiv_2510_03918.amWeights1`, `Papers.arxiv_2510_03918.amWeights2`,
  `Papers.arxiv_2510_03918.sum_amWeights1`, `Papers.arxiv_2510_03918.sum_amWeights2`,
  `Papers.arxiv_2510_03918.adamsMoulton1_step_iff`,
  `Papers.arxiv_2510_03918.adamsMoulton2_step_iff`.
* **Delayed discrete dynamics**: `Papers.arxiv_2510_03918.TimeWindow`,
  `Papers.arxiv_2510_03918.windowHorizon`, `Papers.arxiv_2510_03918.windowIC`,
  `Papers.arxiv_2510_03918.extendWindow`, `Papers.arxiv_2510_03918.delayedTotalInflow`,
  `Papers.arxiv_2510_03918.delayedPlantInletConc`,
  `Papers.arxiv_2510_03918.discVolumeRHS`, `Papers.arxiv_2510_03918.discPlantConcRHS`,
  `Papers.arxiv_2510_03918.discNonPlantMassRHS`,
  `Papers.arxiv_2510_03918.HasDiscVolumeDynamics`,
  `Papers.arxiv_2510_03918.HasDiscPlantConcDynamics`,
  `Papers.arxiv_2510_03918.HasDiscNonPlantMassDynamics`,
  `Papers.arxiv_2510_03918.sum_Icc_sub_pred`,
  `Papers.arxiv_2510_03918.sum_discVolumeRHS_zero_delay`,
  `Papers.arxiv_2510_03918.nonPlant_volume_telescope`,
  `Papers.arxiv_2510_03918.sub_sub_pipeDelay_mem_timeWindow`,
  `Papers.arxiv_2510_03918.paperLookback`, `Papers.arxiv_2510_03918.paperLookback_insufficient`.
* **Actuation, conservation, polyhedrality & witness**:
  `Papers.arxiv_2510_03918.ActuationConfig`, `Papers.arxiv_2510_03918.IsInOmegaOn`,
  `Papers.arxiv_2510_03918.HasPlantCSOEpigraphOn`,
  `Papers.arxiv_2510_03918.mem_csoEpigraph_of_isInOmegaOn`,
  `Papers.arxiv_2510_03918.section4_hold_overflow`,
  `Papers.arxiv_2510_03918.diversionGate_flow_conservation_cont`,
  `Papers.arxiv_2510_03918.diversionGate_disc_sum_eq_zero`,
  `Papers.arxiv_2510_03918.diversionGate_flow_conservation_disc`,
  `Papers.arxiv_2510_03918.FlowTrajPoint`, `Papers.arxiv_2510_03918.omegaWindowSet`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_omegaWindow`,
  `Papers.arxiv_2510_03918.isClosed_omegaWindow`, `Papers.arxiv_2510_03918.convex_omegaWindow`,
  `Papers.arxiv_2510_03918.feasibleFlowWindowSet`,
  `Papers.arxiv_2510_03918.isConvexPolyhedron_feasibleFlowWindow`,
  `Papers.arxiv_2510_03918.isClosed_feasibleFlowWindow`,
  `Papers.arxiv_2510_03918.convex_feasibleFlowWindow`,
  `Papers.arxiv_2510_03918.sampleActuationConfig`, `Papers.arxiv_2510_03918.sampleInflow`,
  `Papers.arxiv_2510_03918.exists_nontrivial_feasible_traj_sampleThreeTankNetwork`,
  `Papers.arxiv_2510_03918.exists_mem_feasibleFlowWindowSet_sampleThreeTankNetwork`.

## Source correspondence

* `\label{sec:disc}`, `\label{discdynM}`: `adamsMoulton1`, `adamsMoulton2`, `amWeights1`,
  `amWeights2`, `TimeWindow`, `windowHorizon`, `windowIC`, `extendWindow`, `delayedTotalInflow`,
  `delayedPlantInletConc`, `discVolumeRHS`, `discPlantConcRHS`, `discNonPlantMassRHS`,
  `HasDiscVolumeDynamics`, `HasDiscPlantConcDynamics`, `HasDiscNonPlantMassDynamics`,
  `sub_sub_pipeDelay_mem_timeWindow`, `paperLookback`, `paperLookback_insufficient`.
* `\label{sec:act}`: `ActuationConfig`, `IsInOmegaOn`, `HasPlantCSOEpigraphOn`,
  `section4_hold_overflow`, `diversionGate_flow_conservation_cont`,
  `diversionGate_disc_sum_eq_zero`, `diversionGate_flow_conservation_disc`, `omegaWindowSet`,
  `isConvexPolyhedron_omegaWindow`, `feasibleFlowWindowSet`,
  `isConvexPolyhedron_feasibleFlowWindow`.

## Formalization Notes

* In `\label{sec:disc}`, the paper calls the trapezoidal rule the "first-order Adams-Moulton
  scheme" (confusing step count `k = 1` with order `2`, whereas `adamsMoulton1` has
  `IsConsistentOfOrder 2`), and writes "The `K^{th}` order discretization" for the `(K + 1)`-point
  sum `\delta \sum_{k=0}^K \alpha_k D(n - k)` (2-step Adams–Moulton `K = 2` has order `3`).
* In `\label{sec:disc}`, `\tau^{IC} = \max(\max_e d_e, K, 3)` is insufficient when multistep
  lookback `k = K` and pipe delay `d_e` combine at `n = 0` (`paperLookback_insufficient` at
  `K = 2, dMax = 2`); `K + dMax ≤ τIC` is sufficient (`sub_sub_pipeDelay_mem_timeWindow`).
* In `\label{sec:act}`, non-plant volumes are printed as `i \in \mathcal{S} \setminus \mathcal{P}`
  instead of `\mathcal{S} \setminus \mathcal{T}` (`IsInOmegaOn` uses `IsVolumeBounded net (V n)`),
  `\mathcal{U} \in \mathcal{P}` means `\mathcal{U} \subseteq \mathcal{P}`, plant outflow bounds
  omit `(n)`, and setpoint hold `Q_{ij}(n) = Q_{ij}(n + m)` overflows `\mathcal{N}_T = \{0..H\}`
  near `H` (`section4_hold_overflow`; guarded by `n + (m : ℤ) ∈ N` in `IsInOmegaOn`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03918

open LinearMultistep Polynomial
open scoped Matrix

/-! ### 1. Adams–Moulton Linear Multistep Methods -/

/-- The 1-step (order-2, trapezoidal) Adams–Moulton method `\alpha = (-1, 1)`, `\beta = (1/2,
1/2)`. -/
noncomputable def adamsMoulton1 : LinearMultistep 1 := ⟨![-1, 1], ![1 / 2, 1 / 2]⟩

/-- Definitional unfolding of `adamsMoulton1`. -/
theorem adamsMoulton1_def :
    adamsMoulton1 = (⟨![-1, 1], ![1 / 2, 1 / 2]⟩ : LinearMultistep 1) := rfl

@[simp, grind =] theorem adamsMoulton1_alpha : adamsMoulton1.alpha = ![-1, 1] := rfl
@[simp, grind =] theorem adamsMoulton1_beta : adamsMoulton1.beta = ![1 / 2, 1 / 2] := rfl

/-- The 2-step (order-3) Adams–Moulton method `\alpha = (0, -1, 1)`,
`\beta = (-1/12, 8/12, 5/12)`. -/
noncomputable def adamsMoulton2 : LinearMultistep 2 := ⟨![0, -1, 1], ![-1 / 12, 8 / 12, 5 / 12]⟩

/-- Definitional unfolding of `adamsMoulton2`. -/
theorem adamsMoulton2_def :
    adamsMoulton2 = (⟨![0, -1, 1], ![-1 / 12, 8 / 12, 5 / 12]⟩ : LinearMultistep 2) := rfl

@[simp, grind =] theorem adamsMoulton2_alpha : adamsMoulton2.alpha = ![0, -1, 1] := rfl
@[simp, grind =]
theorem adamsMoulton2_beta : adamsMoulton2.beta = ![-1 / 12, 8 / 12, 5 / 12] := rfl

/-- `adamsMoulton1` is normalized (`\alpha_1 = 1`). -/
theorem isNormalized_adamsMoulton1 : adamsMoulton1.IsNormalized := by rw [isNormalized_iff]; rfl

/-- `adamsMoulton1` is implicit (`\beta_1 = 1/2 \ne 0`). -/
theorem not_isExplicit_adamsMoulton1 : ¬ adamsMoulton1.IsExplicit := by
  rw [isExplicit_iff]; simp [Fin.last]

/-- `adamsMoulton2` is normalized (`\alpha_2 = 1`). -/
theorem isNormalized_adamsMoulton2 : adamsMoulton2.IsNormalized := by rw [isNormalized_iff]; rfl

/-- `adamsMoulton2` is implicit (`\beta_2 = 5/12 \ne 0`). -/
theorem not_isExplicit_adamsMoulton2 : ¬ adamsMoulton2.IsExplicit := by
  rw [isExplicit_iff]; simp [Fin.last]

/-- `adamsMoulton1` (trapezoidal method) is consistent of order 2. -/
theorem isConsistentOfOrder_adamsMoulton1 : adamsMoulton1.IsConsistentOfOrder 2 := by
  rw [isConsistentOfOrder_iff]; intro q hq; interval_cases q
  · rw [errorConstant_zero]; simp [Fin.sum_univ_two]
  · rw [errorConstant_succ]; simp [Fin.sum_univ_two, Nat.factorial]; norm_num
  · rw [errorConstant_succ]; simp [Fin.sum_univ_two, Nat.factorial]

/-- The third error constant of `adamsMoulton1` is `-1/12`. -/
theorem errorConstant_three_adamsMoulton1 : adamsMoulton1.errorConstant 3 = -1 / 12 := by
  rw [errorConstant_succ]; simp [Fin.sum_univ_two, Nat.factorial]; norm_num

/-- `adamsMoulton2` is consistent of order 3. -/
theorem isConsistentOfOrder_adamsMoulton2 : adamsMoulton2.IsConsistentOfOrder 3 := by
  rw [isConsistentOfOrder_iff]; intro q hq; interval_cases q
  · rw [errorConstant_zero]; simp [Fin.sum_univ_three]
  · rw [errorConstant_succ]; simp [Fin.sum_univ_three, Nat.factorial]; norm_num
  · rw [errorConstant_succ]; simp [Fin.sum_univ_three, Nat.factorial]; norm_num
  · rw [errorConstant_succ]; simp [Fin.sum_univ_three, Nat.factorial]; norm_num

/-- The fourth error constant of `adamsMoulton2` is `-1/24`. -/
theorem errorConstant_four_adamsMoulton2 : adamsMoulton2.errorConstant 4 = -1 / 24 := by
  rw [errorConstant_succ]; simp [Fin.sum_univ_three, Nat.factorial]; norm_num

private lemma aeval_rhoPoly_adamsMoulton1 (ζ : ℂ) : aeval ζ adamsMoulton1.rhoPoly = ζ - 1 := by
  rw [rhoPoly_def]; simp [Fin.sum_univ_two]; ring

private lemma aeval_sigmaPoly_adamsMoulton1 (ζ : ℂ) :
    aeval ζ adamsMoulton1.sigmaPoly = (1 / 2 : ℂ) * (ζ + 1) := by
  rw [sigmaPoly_def]; simp [Fin.sum_univ_two, Complex.real_smul, Algebra.algebraMap_eq_smul_one]
  ring

private lemma aeval_rhoPoly_adamsMoulton2 (ζ : ℂ) :
    aeval ζ adamsMoulton2.rhoPoly = ζ * (ζ - 1) := by
  rw [rhoPoly_def]; simp [Fin.sum_univ_three]; ring

private lemma aeval_sigmaPoly_adamsMoulton2 (ζ : ℂ) :
    aeval ζ adamsMoulton2.sigmaPoly =
      (5 / 12 : ℂ) * ζ ^ 2 + (8 / 12 : ℂ) * ζ - (1 / 12 : ℂ) := by
  rw [sigmaPoly_def]; simp [Fin.sum_univ_three, Complex.real_smul, Algebra.algebraMap_eq_smul_one]
  ring

/-- `adamsMoulton1` is zero-stable. -/
theorem isZeroStable_adamsMoulton1 : adamsMoulton1.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_adamsMoulton1]
  intro ζ hζ; rw [aeval_rhoPoly_adamsMoulton1] at hζ; rcases sub_eq_zero.mp hζ with rfl
  refine ⟨by simp, fun _ ↦ ?_⟩; rw [rhoPoly_def]; simp [Fin.sum_univ_two, derivative_add]

/-- `adamsMoulton1` (the trapezoidal method) is multistep `$A$`-stable on `\{\mathrm{Re}\,q < 0\}`.
-/
theorem isMultistepAStable_adamsMoulton1 : adamsMoulton1.IsMultistepAStable := by
  rw [isMultistepAStable_iff]; intro q hq; refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hre := congr_arg Complex.re h0; simp [Fin.last] at hre; linarith
  · rw [eval_stabilityPoly, aeval_rhoPoly_adamsMoulton1, aeval_sigmaPoly_adamsMoulton1] at hζ
    have h2mq_ne : (2 : ℂ) - q ≠ 0 := fun h0 ↦ by
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at hre; linarith
    have hζ_eq : ζ = (2 + q) / (2 - q) := eq_div_of_mul_eq h2mq_ne (by linear_combination 2 * hζ)
    rw [hζ_eq, norm_div]; refine (div_lt_one (norm_pos_iff.mpr h2mq_ne)).mpr ?_
    have hsq : ‖2 + q‖ ^ 2 < ‖2 - q‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    nlinarith [norm_nonneg (2 + q), norm_nonneg (2 - q)]

/-- `adamsMoulton2` is zero-stable. -/
theorem isZeroStable_adamsMoulton2 : adamsMoulton2.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_adamsMoulton2]
  intro ζ hζ; rw [aeval_rhoPoly_adamsMoulton2] at hζ; rcases mul_eq_zero.mp hζ with rfl | h1
  · exact ⟨by simp, fun h0 ↦ by simp at h0⟩
  · rcases sub_eq_zero.mp h1 with rfl
    refine ⟨by simp, fun _ h0 ↦ ?_⟩
    rw [rhoPoly_def] at h0; simp [Fin.sum_univ_three, derivative_add] at h0

/-- `adamsMoulton2` fails multistep `$A$`-stability (witnessed at `q = -180/7`, `\zeta = -3/2`). -/
theorem not_isMultistepAStable_adamsMoulton2 : ¬ adamsMoulton2.IsMultistepAStable := by
  rw [isMultistepAStable_iff]; intro hast
  have hpi0 : (adamsMoulton2.stabilityPoly (-180 / 7)).eval (-3 / 2) = 0 := by
    rw [eval_stabilityPoly, aeval_rhoPoly_adamsMoulton2, aeval_sigmaPoly_adamsMoulton2]; norm_num
  have hnorm : ‖(-3 / 2 : ℂ)‖ < 1 := (hast (-180 / 7) (by norm_num)).2 (-3 / 2) hpi0
  have hval : ‖(-3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (-3 / 2 : ℂ) = (((-3 / 2 : ℝ) : ℂ)) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num
  linarith

/-! ### 2. Delayed Discrete Dynamics and Conservation -/

section AdamsMoultonWeights

/-- Backward-indexed weights `(1/2, 1/2)` for the 1-step Adams–Moulton (trapezoidal) scheme. -/
noncomputable def amWeights1 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional unfolding of `amWeights1`. -/
theorem amWeights1_def : amWeights1 = (![1 / 2, 1 / 2] : Fin 2 → ℝ) := rfl

@[simp, grind =] theorem amWeights1_apply (k : Fin 2) :
    amWeights1 k = (![1 / 2, 1 / 2] : Fin 2 → ℝ) k := rfl

/-- Backward-indexed weights `(5/12, 8/12, -1/12)` for the 2-step order-3 Adams–Moulton scheme. -/
noncomputable def amWeights2 : Fin 3 → ℝ := ![5 / 12, 8 / 12, -1 / 12]

/-- Definitional unfolding of `amWeights2`. -/
theorem amWeights2_def : amWeights2 = (![5 / 12, 8 / 12, -1 / 12] : Fin 3 → ℝ) := rfl

@[simp, grind =] theorem amWeights2_apply (k : Fin 3) :
    amWeights2 k = (![5 / 12, 8 / 12, -1 / 12] : Fin 3 → ℝ) k := rfl

/-- The 1-step Adams–Moulton weights sum to `1`. -/
theorem sum_amWeights1 : ∑ k : Fin 2, amWeights1 k = 1 := by simp [Fin.sum_univ_two]; norm_num

/-- The 2-step Adams–Moulton weights sum to `1`. -/
theorem sum_amWeights2 : ∑ k : Fin 3, amWeights2 k = 1 := by simp [Fin.sum_univ_three]; norm_num

/-- Backward-indexed `amWeights1` equals `adamsMoulton1.beta` in reverse order. -/
theorem amWeights1_eq_beta_rev (k : Fin 2) : amWeights1 k = adamsMoulton1.beta (Fin.rev k) := by
  fin_cases k <;> simp

/-- Backward-indexed `amWeights2` equals `adamsMoulton2.beta` in reverse order. -/
theorem amWeights2_eq_beta_rev (k : Fin 3) : amWeights2 k = adamsMoulton2.beta (Fin.rev k) := by
  fin_cases k <;> simp

/-- Exact equivalence between backward-indexed 1-step Adams–Moulton and `adamsMoulton1`. -/
theorem adamsMoulton1_step_iff (y d : ℤ → ℝ) (δ : ℝ) (n : ℤ) :
    y n - y (n - 1) = δ * ∑ k : Fin 2, amWeights1 k * d (n - (k : ℤ)) ↔
      ∑ j : Fin 2, adamsMoulton1.alpha j * y (n - 1 + (j : ℤ)) =
        δ * ∑ j : Fin 2, adamsMoulton1.beta j * d (n - 1 + (j : ℤ)) := by
  simp only [Fin.sum_univ_two, amWeights1_apply, adamsMoulton1_alpha, adamsMoulton1_beta]
  norm_num; constructor <;> intro h <;> linarith

/-- Exact equivalence between backward-indexed 2-step Adams–Moulton and `adamsMoulton2`. -/
theorem adamsMoulton2_step_iff (y d : ℤ → ℝ) (δ : ℝ) (n : ℤ) :
    y n - y (n - 1) = δ * ∑ k : Fin 3, amWeights2 k * d (n - (k : ℤ)) ↔
      ∑ j : Fin 3, adamsMoulton2.alpha j * y (n - 2 + (j : ℤ)) =
        δ * ∑ j : Fin 3, adamsMoulton2.beta j * d (n - 2 + (j : ℤ)) := by
  simp only [Fin.sum_univ_three, amWeights2_apply, adamsMoulton2_alpha, adamsMoulton2_beta]
  norm_num; rw [show n - 2 + 1 = n - 1 by ring]; constructor <;> intro h <;> linarith

end AdamsMoultonWeights

section TimeWindows

/-- Finite integer time window `\{-\tau^{\mathrm{IC}}, \dots, H\}`. -/
abbrev TimeWindow (τIC H : ℕ) := ↥(Finset.Icc (-(τIC : ℤ)) (H : ℤ))

/-- Finite integer optimization horizon `\mathcal{N}_T = \{0, \dots, H\}`. -/
def windowHorizon (H : ℕ) : Finset ℤ := Finset.Icc 0 (H : ℤ)

/-- Definitional unfolding of `windowHorizon`. -/
theorem windowHorizon_def (H : ℕ) : windowHorizon H = Finset.Icc 0 (H : ℤ) := rfl

@[simp, grind =] theorem mem_windowHorizon_iff {H : ℕ} {n : ℤ} :
    n ∈ windowHorizon H ↔ 0 ≤ n ∧ n ≤ (H : ℤ) := by simp [windowHorizon]

/-- Finite integer initial-condition lookback window `\{-\tau^{\mathrm{IC}}, \dots, -1\}`. -/
def windowIC (τIC : ℕ) : Finset ℤ := Finset.Icc (-(τIC : ℤ)) (-1)

/-- Definitional unfolding of `windowIC`. -/
theorem windowIC_def (τIC : ℕ) : windowIC τIC = Finset.Icc (-(τIC : ℤ)) (-1) := rfl

@[simp, grind =] theorem mem_windowIC_iff {τIC : ℕ} {l : ℤ} :
    l ∈ windowIC τIC ↔ -(τIC : ℤ) ≤ l ∧ l ≤ -1 := by simp [windowIC]

/-- `windowIC τIC` and `windowHorizon H` are disjoint. -/
theorem disjoint_windowIC_windowHorizon (τIC H : ℕ) :
    Disjoint (windowIC τIC) (windowHorizon H) := by
  rw [Finset.disjoint_left]; intro t htIC htH
  rw [mem_windowIC_iff] at htIC; rw [mem_windowHorizon_iff] at htH; omega

/-- The union of `windowIC τIC` and `windowHorizon H` is `Finset.Icc (-(τIC : ℤ)) (H : ℤ)`. -/
theorem windowIC_union_windowHorizon (τIC H : ℕ) :
    windowIC τIC ∪ windowHorizon H = Finset.Icc (-(τIC : ℤ)) (H : ℤ) := by
  ext t; simp only [Finset.mem_union, mem_windowIC_iff, mem_windowHorizon_iff, Finset.mem_Icc]
  omega

/-- Zero-extension of a function on `TimeWindow τIC H` to all integers `ℤ`. -/
def extendWindow {α : Type*} [Zero α] {τIC H : ℕ} (f : TimeWindow τIC H → α) (t : ℤ) : α :=
  if ht : t ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ) then f ⟨t, ht⟩ else 0

/-- Definitional unfolding of `extendWindow`. -/
theorem extendWindow_def {α : Type*} [Zero α] {τIC H : ℕ} (f : TimeWindow τIC H → α) (t : ℤ) :
    extendWindow f t =
      if ht : t ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ) then f ⟨t, ht⟩ else 0 := rfl

@[simp, grind =] theorem extendWindow_of_mem {α : Type*} [Zero α] {τIC H : ℕ}
    (f : TimeWindow τIC H → α) {t : ℤ} (ht : t ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ)) :
    extendWindow f t = f ⟨t, ht⟩ := by simp [extendWindow, ht]

@[simp, grind =] theorem extendWindow_of_not_mem {α : Type*} [Zero α] {τIC H : ℕ}
    (f : TimeWindow τIC H → α) {t : ℤ} (ht : t ∉ Finset.Icc (-(τIC : ℤ)) (H : ℤ)) :
    extendWindow f t = 0 := by simp [extendWindow, ht]

end TimeWindows

section DelayedRHS

variable {S : Type*} [Fintype S]

/-- Delayed total inflow `Q_i^{\mathrm{in}}(t) + \sum_k Q_{ki}(t - d_{ki})` into tank `i`. -/
def delayedTotalInflow (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) (t : ℤ) (i : S) : ℝ :=
  qIn t i + ∑ k, qPipe (t - (pipeDelay (k, i) : ℤ)) (k, i)

/-- Definitional unfolding of `delayedTotalInflow`. -/
theorem delayedTotalInflow_def (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) (t : ℤ) (i : S) :
    delayedTotalInflow pipeDelay qIn qPipe t i =
      qIn t i + ∑ k, qPipe (t - (pipeDelay (k, i) : ℤ)) (k, i) := rfl

@[simp, grind =] theorem delayedTotalInflow_zero_delay (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (t : ℤ) (i : S) :
    delayedTotalInflow 0 qIn qPipe t i = totalInflow (qIn t) (qPipe t) i := by
  simp [delayedTotalInflow, totalInflow_def]

/-- Delayed flow-weighted plant inlet concentration
`(\sum_j Q_{ji}(n - d_{ji}) \xi_j(n - d_{ji}, c)) / \tilde{Q}_i^{\mathrm{in}}(n)`. -/
noncomputable def delayedPlantInletConc {m : ℕ} (pipeDelay : S × S → ℕ)
    (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) : ℝ :=
  (∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) *
      ξ (n - (pipeDelay (j, i) : ℤ)) j c) /
    delayedTotalInflow pipeDelay qIn qPipe n i

/-- Definitional unfolding of `delayedPlantInletConc`. -/
theorem delayedPlantInletConc_def {m : ℕ} (pipeDelay : S × S → ℕ)
    (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    delayedPlantInletConc pipeDelay qIn qPipe ξ n i c =
      (∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) *
          ξ (n - (pipeDelay (j, i) : ℤ)) j c) /
        delayedTotalInflow pipeDelay qIn qPipe n i := rfl

@[simp, grind =] theorem delayedPlantInletConc_zero_delay {m : ℕ}
    (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    delayedPlantInletConc 0 qIn qPipe ξ n i c =
      plantInletConc (totalInflow (qIn n) (qPipe n) i) (qPipe n) (ξ n) i c := by
  simp [delayedPlantInletConc, plantInletConc_def]

/-- Under positive delayed total inflow and nonnegative incoming pipe flows and concentrations,
`delayedPlantInletConc` is nonnegative. -/
theorem delayedPlantInletConc_nonneg {m : ℕ} {pipeDelay : S × S → ℕ}
    {qIn : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ} {ξ : ℤ → S → Fin m → ℝ}
    {n : ℤ} {i : S} {c : Fin m} (hIn : 0 < delayedTotalInflow pipeDelay qIn qPipe n i)
    (hqPipe : ∀ j, 0 ≤ qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i))
    (hξ : ∀ j, 0 ≤ ξ (n - (pipeDelay (j, i) : ℤ)) j c) :
    0 ≤ delayedPlantInletConc pipeDelay qIn qPipe ξ n i c := by
  rw [delayedPlantInletConc_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hqPipe j) (hξ j)) hIn.le

/-- When `qIn n i = 0`, delayed total inflow is positive, incoming delayed flows are nonnegative,
and upstream delayed concentrations are bounded by `B`, `delayedPlantInletConc` is bounded by `B`.
-/
theorem delayedPlantInletConc_le_bound {m : ℕ} {pipeDelay : S × S → ℕ}
    {qIn : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ} {ξ : ℤ → S → Fin m → ℝ}
    {n : ℤ} {i : S} {c : Fin m} {B : ℝ}
    (hqInZero : qIn n i = 0) (hPos : 0 < delayedTotalInflow pipeDelay qIn qPipe n i)
    (hqPipe : ∀ j, 0 ≤ qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i))
    (hBound : ∀ j, ξ (n - (pipeDelay (j, i) : ℤ)) j c ≤ B) :
    delayedPlantInletConc pipeDelay qIn qPipe ξ n i c ≤ B := by
  rw [delayedPlantInletConc_def, div_le_iff₀ hPos]
  calc ∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) * ξ (n - (pipeDelay (j, i) : ℤ)) j c
      ≤ ∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBound j) (hqPipe j)
    _ = (∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i)) * B := (Finset.sum_mul _ _ B).symm
    _ = B * delayedTotalInflow pipeDelay qIn qPipe n i := by
        rw [delayedTotalInflow_def, hqInZero, zero_add, mul_comm]

/-- Delayed discrete-time tank volume RHS `\mathcal{D}_{V_i}(n)`. -/
def discVolumeRHS (pipeDelay : S × S → ℕ) (qIn qF qOut : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) (n : ℤ) (i : S) : ℝ :=
  delayedTotalInflow pipeDelay qIn qPipe n i - totalOutflow (qF n) (qOut n) (qPipe n) i

/-- Definitional unfolding of `discVolumeRHS`. -/
theorem discVolumeRHS_def (pipeDelay : S × S → ℕ) (qIn qF qOut : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) (n : ℤ) (i : S) :
    discVolumeRHS pipeDelay qIn qF qOut qPipe n i =
      delayedTotalInflow pipeDelay qIn qPipe n i - totalOutflow (qF n) (qOut n) (qPipe n) i := rfl

@[simp, grind =] theorem discVolumeRHS_zero_delay (qIn qF qOut : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) (n : ℤ) (i : S) :
    discVolumeRHS 0 qIn qF qOut qPipe n i =
      totalInflow (qIn n) (qPipe n) i - totalOutflow (qF n) (qOut n) (qPipe n) i := by
  simp [discVolumeRHS]

/-- Delayed discrete-time treatment-plant concentration RHS `\mathcal{D}_{\xi_i}(n)`. -/
noncomputable def discPlantConcRHS {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    [DecidableEq S] (net : SewerNetwork S) (pipeDelay : S × S → ℕ)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ) (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) : ℝ :=
  (κ i *ᵥ φ i (ξ n i)) c +
    (qOut n i / net.plantVol i) * (delayedPlantInletConc pipeDelay qIn qPipe ξ n i c - ξ n i c)

/-- Definitional unfolding of `discPlantConcRHS`. -/
theorem discPlantConcRHS_def {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    [DecidableEq S] (net : SewerNetwork S) (pipeDelay : S × S → ℕ)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ) (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    discPlantConcRHS net pipeDelay κ φ qIn qOut qPipe ξ n i c =
      (κ i *ᵥ φ i (ξ n i)) c +
        (qOut n i / net.plantVol i) *
          ((∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) *
              ξ (n - (pipeDelay (j, i) : ℤ)) j c) /
            delayedTotalInflow pipeDelay qIn qPipe n i - ξ n i c) := rfl

@[simp, grind =] theorem discPlantConcRHS_zero_delay {m : ℕ} {R : S → Type*}
    [∀ i, Fintype (R i)] [DecidableEq S] (net : SewerNetwork S)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ) (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    discPlantConcRHS net 0 κ φ qIn qOut qPipe ξ n i c =
      (κ i *ᵥ φ i (ξ n i)) c +
        (qOut n i / net.plantVol i) *
          (plantInletConc (totalInflow (qIn n) (qPipe n) i) (qPipe n) (ξ n) i c -
            ξ n i c) := by simp [discPlantConcRHS]

/-- Delayed discrete-time non-plant mass-balance RHS `\mathcal{D}_{M_i}(n)`.
-/
def discNonPlantMassRHS {m : ℕ} (pipeDelay : S × S → ℕ)
    (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ ξIn : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) : ℝ :=
  qIn n i * ξIn n i c - totalOutflow (qF n) (qOut n) (qPipe n) i * ξ n i c +
    ∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) * ξ (n - (pipeDelay (j, i) : ℤ)) j c

/-- Definitional unfolding of `discNonPlantMassRHS`. -/
theorem discNonPlantMassRHS_def {m : ℕ} (pipeDelay : S × S → ℕ)
    (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ ξIn : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    discNonPlantMassRHS pipeDelay qIn qF qOut qPipe ξ ξIn n i c =
      qIn n i * ξIn n i c - totalOutflow (qF n) (qOut n) (qPipe n) i * ξ n i c +
        ∑ j, qPipe (n - (pipeDelay (j, i) : ℤ)) (j, i) *
          ξ (n - (pipeDelay (j, i) : ℤ)) j c := rfl

@[simp, grind =] theorem discNonPlantMassRHS_zero_delay {m : ℕ}
    (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (ξ ξIn : ℤ → S → Fin m → ℝ) (n : ℤ) (i : S) (c : Fin m) :
    discNonPlantMassRHS 0 qIn qF qOut qPipe ξ ξIn n i c =
      qIn n i * ξIn n i c - totalOutflow (qF n) (qOut n) (qPipe n) i * ξ n i c +
        ∑ j, qPipe n (j, i) * ξ n j c := by simp [discNonPlantMassRHS]

end DelayedRHS

section DiscreteDynamics

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Discretized non-plant volume conservation over `N`. -/
def HasDiscVolumeDynamics (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (pipeDelay : S × S → ℕ) (V qIn qF qOut : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) : Prop :=
  ∀ i ∉ net.plants, ∀ n ∈ N, V n i - V (n - 1) i =
    δ * ∑ k : Fin (K + 1), α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i

/-- Definitional unfolding of `HasDiscVolumeDynamics`. -/
theorem hasDiscVolumeDynamics_def (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (pipeDelay : S × S → ℕ) (V qIn qF qOut : ℤ → S → ℝ)
    (qPipe : ℤ → S × S → ℝ) :
    HasDiscVolumeDynamics net N δ K α pipeDelay V qIn qF qOut qPipe ↔
      ∀ i ∉ net.plants, ∀ n ∈ N, V n i - V (n - 1) i = δ * ∑ k : Fin (K + 1),
        α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i := Iff.rfl

@[simp, grind =] theorem hasDiscVolumeDynamics_iff {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ}
    {K : ℕ} {α : Fin (K + 1) → ℝ} {pipeDelay : S × S → ℕ} {V qIn qF qOut : ℤ → S → ℝ}
    {qPipe : ℤ → S × S → ℝ} :
    HasDiscVolumeDynamics net N δ K α pipeDelay V qIn qF qOut qPipe ↔
      ∀ i ∉ net.plants, ∀ n ∈ N, V n i - V (n - 1) i = δ * ∑ k : Fin (K + 1),
        α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i := Iff.rfl

/-- Discretized treatment-plant concentration dynamics over `N`. -/
def HasDiscPlantConcDynamics {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (pipeDelay : S × S → ℕ) (ξ : ℤ → S → Fin m → ℝ)
    (κ : (i : S) → Matrix (Fin m) (R i) ℝ) (φ : (i : S) → (Fin m → ℝ) → R i → ℝ)
    (qIn qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) : Prop :=
  ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N, ξ n i c - ξ (n - 1) i c =
    δ * ∑ k : Fin (K + 1), α k * discPlantConcRHS net pipeDelay κ φ qIn qOut qPipe ξ (n - k) i c

/-- Definitional unfolding of `HasDiscPlantConcDynamics`. -/
theorem hasDiscPlantConcDynamics_def {m : ℕ} {R : S → Type*} [∀ i, Fintype (R i)]
    (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (pipeDelay : S × S → ℕ) (ξ : ℤ → S → Fin m → ℝ) (κ : (i : S) → Matrix (Fin m) (R i) ℝ)
    (φ : (i : S) → (Fin m → ℝ) → R i → ℝ) (qIn qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) :
    HasDiscPlantConcDynamics net N δ K α pipeDelay ξ κ φ qIn qOut qPipe ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N, ξ n i c - ξ (n - 1) i c = δ * ∑ k : Fin (K + 1),
        α k * discPlantConcRHS net pipeDelay κ φ qIn qOut qPipe ξ (n - k) i c := Iff.rfl

@[simp, grind =] theorem hasDiscPlantConcDynamics_iff {m : ℕ} {R : S → Type*}
    [∀ i, Fintype (R i)] {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ} {K : ℕ}
    {α : Fin (K + 1) → ℝ} {pipeDelay : S × S → ℕ} {ξ : ℤ → S → Fin m → ℝ}
    {κ : (i : S) → Matrix (Fin m) (R i) ℝ} {φ : (i : S) → (Fin m → ℝ) → R i → ℝ}
    {qIn qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ} :
    HasDiscPlantConcDynamics net N δ K α pipeDelay ξ κ φ qIn qOut qPipe ↔
      ∀ i ∈ net.plants, ∀ c : Fin m, ∀ n ∈ N, ξ n i c - ξ (n - 1) i c = δ * ∑ k : Fin (K + 1),
        α k * discPlantConcRHS net pipeDelay κ φ qIn qOut qPipe ξ (n - k) i c := Iff.rfl

/-- Discretized non-plant tank biochemical mass balance over `N`. -/
def HasDiscNonPlantMassDynamics {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (K : ℕ) (α : Fin (K + 1) → ℝ) (pipeDelay : S × S → ℕ) (V : ℤ → S → ℝ)
    (ξ ξIn : ℤ → S → Fin m → ℝ) (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) : Prop :=
  ∀ i ∉ net.plants, ∀ c : Fin m, ∀ n ∈ N, V n i * ξ n i c - V (n - 1) i * ξ (n - 1) i c =
    δ * ∑ k : Fin (K + 1), α k * discNonPlantMassRHS pipeDelay qIn qF qOut qPipe ξ ξIn (n - k) i c

/-- Definitional unfolding of `HasDiscNonPlantMassDynamics`. -/
theorem hasDiscNonPlantMassDynamics_def {m : ℕ} (net : SewerNetwork S) (N : Finset ℤ) (δ : ℝ)
    (K : ℕ) (α : Fin (K + 1) → ℝ) (pipeDelay : S × S → ℕ) (V : ℤ → S → ℝ)
    (ξ ξIn : ℤ → S → Fin m → ℝ) (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) :
    HasDiscNonPlantMassDynamics net N δ K α pipeDelay V ξ ξIn qIn qF qOut qPipe ↔
      ∀ i ∉ net.plants, ∀ c : Fin m, ∀ n ∈ N,
        V n i * ξ n i c - V (n - 1) i * ξ (n - 1) i c = δ * ∑ k : Fin (K + 1),
          α k * discNonPlantMassRHS pipeDelay qIn qF qOut qPipe ξ ξIn (n - k) i c := Iff.rfl

@[simp, grind =] theorem hasDiscNonPlantMassDynamics_iff {m : ℕ} {net : SewerNetwork S}
    {N : Finset ℤ} {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ} {pipeDelay : S × S → ℕ}
    {V : ℤ → S → ℝ} {ξ ξIn : ℤ → S → Fin m → ℝ} {qIn qF qOut : ℤ → S → ℝ}
    {qPipe : ℤ → S × S → ℝ} :
    HasDiscNonPlantMassDynamics net N δ K α pipeDelay V ξ ξIn qIn qF qOut qPipe ↔
      ∀ i ∉ net.plants, ∀ c : Fin m, ∀ n ∈ N,
        V n i * ξ n i c - V (n - 1) i * ξ (n - 1) i c = δ * ∑ k : Fin (K + 1),
          α k * discNonPlantMassRHS pipeDelay qIn qF qOut qPipe ξ ξIn (n - k) i c := Iff.rfl

end DiscreteDynamics

section ConservationAndLookback

private lemma sum_Icc_nat_sub_pred (a : ℤ) (m : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc a (a + (m : ℤ)), (f n - f (n - 1)) = f (a + (m : ℤ)) - f (a - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (k : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (k : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, ih]
    rw [show a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) by push_cast; ring]; ring

/-- Telescoping sum of backward differences `f n - f (n - 1)` over `Finset.Icc a b` (`a ≤ b`). -/
theorem sum_Icc_sub_pred {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc a b, (f n - f (n - 1)) = f b - f (a - 1) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (m : ℤ) := by linarith
  subst hb; exact sum_Icc_nat_sub_pred a m f

/-- At zero pipe delay, summing `discVolumeRHS` over all tanks cancels internal pipe flows. -/
theorem sum_discVolumeRHS_zero_delay {S : Type*} [Fintype S]
    (qIn qF qOut : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ) (n : ℤ) :
    ∑ i, discVolumeRHS 0 qIn qF qOut qPipe n i = ∑ i, (qIn n i - qF n i - qOut n i) := by
  simp_rw [discVolumeRHS_zero_delay]
  exact sum_totalInflow_sub_totalOutflow (qIn n) (qF n) (qOut n) (qPipe n)

/-- Discrete volume telescoping over `Finset.Icc a b` (`a ≤ b`) for `i ∉ net.plants`. -/
theorem nonPlant_volume_telescope {S : Type*} [Fintype S] [DecidableEq S]
    {net : SewerNetwork S} {a b : ℤ} (hab : a ≤ b) {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {pipeDelay : S × S → ℕ} {V qIn qF qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    (hDyn : HasDiscVolumeDynamics net (Finset.Icc a b) δ K α pipeDelay V qIn qF qOut qPipe)
    {i : S} (hi : i ∉ net.plants) :
    V b i - V (a - 1) i = δ * ∑ n ∈ Finset.Icc a b, ∑ k : Fin (K + 1),
        α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i := by
  rw [← sum_Icc_sub_pred hab (fun n ↦ V n i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ hDyn i hi n hn

/-- Global zero-delay non-plant volume conservation over `Finset.Icc a b` (`a ≤ b`), cancelling
internal pipe flows via `sum_totalInflow_sub_totalOutflow`. -/
theorem sum_nonPlantTanks_volume_telescope_zero_delay {S : Type*} [Fintype S] [DecidableEq S]
    {net : SewerNetwork S} {a b : ℤ} (hab : a ≤ b) {δ : ℝ} {K : ℕ} {α : Fin (K + 1) → ℝ}
    {V qIn qF qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    (hDyn : HasDiscVolumeDynamics net (Finset.Icc a b) δ K α 0 V qIn qF qOut qPipe) :
    ∑ i ∈ net.nonPlantTanks, (V b i - V (a - 1) i) =
      δ * ∑ n ∈ Finset.Icc a b, ∑ k : Fin (K + 1), α k *
        ((∑ i, (qIn (n - (k : ℤ)) i - qF (n - (k : ℤ)) i - qOut (n - (k : ℤ)) i)) -
          ∑ i ∈ net.plants, discVolumeRHS 0 qIn qF qOut qPipe (n - (k : ℤ)) i) := by
  have hsum : ∑ i ∈ net.nonPlantTanks, (V b i - V (a - 1) i) =
      δ * ∑ n ∈ Finset.Icc a b, ∑ k : Fin (K + 1), α k *
        ∑ i ∈ net.nonPlantTanks, discVolumeRHS 0 qIn qF qOut qPipe (n - (k : ℤ)) i := by
    calc ∑ i ∈ net.nonPlantTanks, (V b i - V (a - 1) i)
        = ∑ i ∈ net.nonPlantTanks, δ * ∑ n ∈ Finset.Icc a b, ∑ k : Fin (K + 1),
            α k * discVolumeRHS 0 qIn qF qOut qPipe (n - (k : ℤ)) i :=
          Finset.sum_congr rfl fun i hi ↦
            nonPlant_volume_telescope hab hDyn (mem_nonPlantTanks.mp hi)
      _ = δ * ∑ i ∈ net.nonPlantTanks, ∑ n ∈ Finset.Icc a b, ∑ k : Fin (K + 1),
            α k * discVolumeRHS 0 qIn qF qOut qPipe (n - (k : ℤ)) i := by rw [Finset.mul_sum]
      _ = _ := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  rw [hsum]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have hpart := net.sum_univ_eq_sum_nonPlantTanks_add_sum_plants
    (fun i ↦ discVolumeRHS 0 qIn qF qOut qPipe (n - (k : ℤ)) i)
  rw [sum_discVolumeRHS_zero_delay] at hpart; linarith

/-- Lookback-window sufficiency: if `K + dMax ≤ τIC` and `∀ e, pipeDelay e ≤ dMax`, every
delayed index `n - k - pipeDelay e` from `n ∈ windowHorizon H` lies in `TimeWindow τIC H`. -/
theorem sub_sub_pipeDelay_mem_timeWindow {S : Type*}
    {K dMax τIC H : ℕ} (hIC : K + dMax ≤ τIC)
    {pipeDelay : S × S → ℕ} (hDelay : ∀ e, pipeDelay e ≤ dMax)
    {n : ℤ} (hn : n ∈ windowHorizon H) (k : Fin (K + 1)) (e : S × S) :
    n - (k : ℤ) - (pipeDelay e : ℤ) ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ) := by
  rw [mem_windowHorizon_iff] at hn; rw [Finset.mem_Icc]
  have hk : (k : ℕ) ≤ K := Nat.lt_succ_iff.mp k.isLt
  have hd : pipeDelay e ≤ dMax := hDelay e; omega

/-- The paper's stated initial-condition lookback length `\max(\max(d_{\max}, K), 3)`. -/
def paperLookback (dMax K : ℕ) : ℕ := max (max dMax K) 3

/-- Definitional unfolding of `paperLookback`. -/
theorem paperLookback_def (dMax K : ℕ) : paperLookback dMax K = max (max dMax K) 3 := rfl

/-- Counterexample showing `paperLookback 2 2 = 3` is insufficient when `K = 2` and
`dMax = 2` combine at `n = 0`: `0 - 2 - 2 = -4 < -3`. -/
theorem paperLookback_insufficient (H : ℕ) :
    (0 : ℤ) - (2 : ℤ) - (2 : ℤ) < -(paperLookback 2 2 : ℤ) ∧
      (0 : ℤ) - (2 : ℤ) - (2 : ℤ) ∉ Finset.Icc (-(paperLookback 2 2 : ℤ)) (H : ℤ) := by
  have hval : paperLookback 2 2 = 3 := by decide
  rw [hval]; simp only [Finset.mem_Icc]; omega

end ConservationAndLookback

/-! ### 3. Pipes, Actuators, Feasible Set `\Omega`, and Polyhedrality -/

section ActuationAndOmega

/-- Actuation and transit-delay configuration for a sewer network on `S`. -/
@[ext]
structure ActuationConfig (S : Type*) where
  /-- Whether actuator `(i, j) ∈ \mathcal{A}` is storage-bounded (`≤ \beta_i V_i`) rather than
  range-bounded (`[Q_{ij}^{\min}, Q_{ij}^{\max}]`). -/
  isVolumeBounded : S × S → Bool
  /-- Setpoint-hold ratio `\Delta / \delta` (discrete steps per control period). -/
  holdRatio : ℕ
  /-- Positivity of the setpoint-hold ratio `\Delta / \delta`. -/
  holdRatio_pos : 0 < holdRatio
  /-- Discrete integer transit delay (in steps of `\delta`) along directed pipe `e`. -/
  pipeDelay : S × S → ℕ

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Pipe, actuation, diversion-gate, volume, flood, and plant CSO-nonnegativity constraint set
`\Omega` on `N`, formalizing Section 2.4. -/
def IsInOmegaOn (net : SewerNetwork S) (cfg : ActuationConfig S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (qOut qF qCSO V : ℤ → S → ℝ) : Prop :=
  (∀ n ∈ N, ∀ i ∈ net.plants, net.plantFlowMin i ≤ qOut n i ∧ qOut n i ≤ net.plantFlowMax i) ∧
  (∀ n ∈ N, (∀ e ∈ net.pipes, 0 ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
    IsPipeSupported net (qPipe n)) ∧
  (∀ n ∈ N, IsVolumeBounded net (V n)) ∧
  (∀ n ∈ N, (∀ i, 0 ≤ qF n i) ∧ IsFloodSupported net (qF n)) ∧
  (∀ n ∈ N, ∀ e ∈ net.uncontrolled, qPipe n e = net.betaCoeff e.1 * V n e.1) ∧
  (∀ n ∈ N, ∀ e ∈ net.actuators,
    if cfg.isVolumeBounded e then qPipe n e ≤ net.betaCoeff e.1 * V n e.1
    else net.pipeFlowMin e ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
  (∀ n ∈ N, ∀ i ∈ net.diversionGates, V n i = 0) ∧
  (∀ e ∈ net.actuators, ∀ n ∈ N, n % (cfg.holdRatio : ℤ) = 0 →
    ∀ m : ℕ, 1 ≤ m → m < cfg.holdRatio → n + (m : ℤ) ∈ N → qPipe n e = qPipe (n + (m : ℤ)) e) ∧
  (∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qCSO n i)

/-- Definitional unfolding of `IsInOmegaOn`. -/
theorem isInOmegaOn_def (net : SewerNetwork S) (cfg : ActuationConfig S) (N : Finset ℤ)
    (qPipe : ℤ → S × S → ℝ) (qOut qF qCSO V : ℤ → S → ℝ) :
    IsInOmegaOn net cfg N qPipe qOut qF qCSO V ↔
      (∀ n ∈ N, ∀ i ∈ net.plants,
        net.plantFlowMin i ≤ qOut n i ∧ qOut n i ≤ net.plantFlowMax i) ∧
      (∀ n ∈ N, (∀ e ∈ net.pipes, 0 ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
        IsPipeSupported net (qPipe n)) ∧ (∀ n ∈ N, IsVolumeBounded net (V n)) ∧
      (∀ n ∈ N, (∀ i, 0 ≤ qF n i) ∧ IsFloodSupported net (qF n)) ∧
      (∀ n ∈ N, ∀ e ∈ net.uncontrolled, qPipe n e = net.betaCoeff e.1 * V n e.1) ∧
      (∀ n ∈ N, ∀ e ∈ net.actuators, if cfg.isVolumeBounded e then
        qPipe n e ≤ net.betaCoeff e.1 * V n e.1 else
        net.pipeFlowMin e ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
      (∀ n ∈ N, ∀ i ∈ net.diversionGates, V n i = 0) ∧
      (∀ e ∈ net.actuators, ∀ n ∈ N, n % (cfg.holdRatio : ℤ) = 0 → ∀ m : ℕ, 1 ≤ m →
        m < cfg.holdRatio → n + (m : ℤ) ∈ N → qPipe n e = qPipe (n + (m : ℤ)) e) ∧
      (∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qCSO n i) := Iff.rfl

@[simp, grind =] theorem isInOmegaOn_iff {net : SewerNetwork S} {cfg : ActuationConfig S}
    {N : Finset ℤ} {qPipe : ℤ → S × S → ℝ} {qOut qF qCSO V : ℤ → S → ℝ} :
    IsInOmegaOn net cfg N qPipe qOut qF qCSO V ↔
      (∀ n ∈ N, ∀ i ∈ net.plants,
        net.plantFlowMin i ≤ qOut n i ∧ qOut n i ≤ net.plantFlowMax i) ∧
      (∀ n ∈ N, (∀ e ∈ net.pipes, 0 ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
        IsPipeSupported net (qPipe n)) ∧ (∀ n ∈ N, IsVolumeBounded net (V n)) ∧
      (∀ n ∈ N, (∀ i, 0 ≤ qF n i) ∧ IsFloodSupported net (qF n)) ∧
      (∀ n ∈ N, ∀ e ∈ net.uncontrolled, qPipe n e = net.betaCoeff e.1 * V n e.1) ∧
      (∀ n ∈ N, ∀ e ∈ net.actuators, if cfg.isVolumeBounded e then
        qPipe n e ≤ net.betaCoeff e.1 * V n e.1 else
        net.pipeFlowMin e ≤ qPipe n e ∧ qPipe n e ≤ net.pipeFlowMax e) ∧
      (∀ n ∈ N, ∀ i ∈ net.diversionGates, V n i = 0) ∧
      (∀ e ∈ net.actuators, ∀ n ∈ N, n % (cfg.holdRatio : ℤ) = 0 → ∀ m : ℕ, 1 ≤ m →
        m < cfg.holdRatio → n + (m : ℤ) ∈ N → qPipe n e = qPipe (n + (m : ℤ)) e) ∧
      (∀ n ∈ N, ∀ i ∈ net.plants, 0 ≤ qCSO n i) := Iff.rfl

/-- Linear CSO epigraph balance on `N`: `0 ≤ qCSO n i` and `delayedTotalInflow - qCSO = qOut`
for every treatment plant `i ∈ \mathcal{T}` and `n ∈ N`. -/
def HasPlantCSOEpigraphOn (net : SewerNetwork S) (N : Finset ℤ)
    (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (qOut qCSO : ℤ → S → ℝ) : Prop :=
  ∀ n ∈ N, ∀ i ∈ net.plants,
    0 ≤ qCSO n i ∧ delayedTotalInflow pipeDelay qIn qPipe n i - qCSO n i = qOut n i

/-- Definitional unfolding of `HasPlantCSOEpigraphOn`. -/
theorem hasPlantCSOEpigraphOn_def (net : SewerNetwork S) (N : Finset ℤ)
    (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ) (qPipe : ℤ → S × S → ℝ)
    (qOut qCSO : ℤ → S → ℝ) :
    HasPlantCSOEpigraphOn net N pipeDelay qIn qPipe qOut qCSO ↔
      ∀ n ∈ N, ∀ i ∈ net.plants,
        0 ≤ qCSO n i ∧ delayedTotalInflow pipeDelay qIn qPipe n i - qCSO n i = qOut n i := Iff.rfl

@[simp, grind =] theorem hasPlantCSOEpigraphOn_iff {net : SewerNetwork S} {N : Finset ℤ}
    {pipeDelay : S × S → ℕ} {qIn : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    {qOut qCSO : ℤ → S → ℝ} :
    HasPlantCSOEpigraphOn net N pipeDelay qIn qPipe qOut qCSO ↔
      ∀ n ∈ N, ∀ i ∈ net.plants,
        0 ≤ qCSO n i ∧ delayedTotalInflow pipeDelay qIn qPipe n i - qCSO n i = qOut n i := Iff.rfl

/-- Combining `IsInOmegaOn` and `HasPlantCSOEpigraphOn` recovers the CSO epigraph inequality
`csoRate \tilde{Q}_i^{\mathrm{in}}(n) Q_i^{\max} ≤ Q_i^{\mathrm{CSO}}(n)`. -/
theorem mem_csoEpigraph_of_isInOmegaOn {net : SewerNetwork S} {cfg : ActuationConfig S}
    {N : Finset ℤ} {qIn : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    {qOut qF qCSO V : ℤ → S → ℝ} (hOm : IsInOmegaOn net cfg N qPipe qOut qF qCSO V)
    (hEpi : HasPlantCSOEpigraphOn net N cfg.pipeDelay qIn qPipe qOut qCSO)
    {n : ℤ} (hn : n ∈ N) {i : S} (hi : i ∈ net.plants) :
    delayedTotalInflow cfg.pipeDelay qIn qPipe n i - qCSO n i = qOut n i ∧
      csoRate (delayedTotalInflow cfg.pipeDelay qIn qPipe n i) (net.plantFlowMax i) ≤ qCSO n i := by
  have hMax : qOut n i ≤ net.plantFlowMax i := (hOm.1 n hn i hi).2
  obtain ⟨h0, hEq⟩ := hEpi n hn i hi
  exact (mem_csoEpigraph_iff (p := (delayedTotalInflow cfg.pipeDelay qIn qPipe n i,
    qOut n i, qCSO n i))).mp ⟨h0, hEq, hMax⟩

/-- Boundary overflow of the unguarded setpoint-hold index range in Section 4 (`H = 160`,
`holdRatio = 5`). -/
theorem section4_hold_overflow :
    (160 : ℤ) ∈ windowHorizon 160 ∧ (160 : ℤ) % (5 : ℕ) = 0 ∧
      (160 : ℤ) + 1 ∉ windowHorizon 160 := by simp [mem_windowHorizon_iff]

end ActuationAndOmega

section DiversionGates

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time diversion-gate flow conservation at interior times `t ∈ interior s`. -/
theorem diversionGate_flow_conservation_cont {net : SewerNetwork S}
    {V qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {s : Set ℝ}
    (hDyn : HasVolumeDynamicsOn net V qIn qF qOut qPipe s)
    {i : S} (hi : i ∈ net.diversionGates) (hZero : ∀ τ ∈ s, V τ i = 0)
    {t : ℝ} (ht : t ∈ interior s) :
    totalInflow (qIn t) (qPipe t) i = totalOutflow (qF t) (qOut t) (qPipe t) i := by
  have hiNP : i ∉ net.plants := mem_nonPlantTanks.mp (net.diversionGates_subset_nonPlantTanks hi)
  have hDer := (hasVolumeDynamicsOn_iff.mp hDyn) i hiNP t (interior_subset ht)
  have hEv : (fun τ ↦ V τ i) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with τ hτ; exact hZero τ hτ
  exact sub_eq_zero.mp (hDer.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEv))

/-- Open-interval specialization of `diversionGate_flow_conservation_cont` on `Set.Ioo a b`. -/
theorem diversionGate_flow_conservation_cont_Ioo {net : SewerNetwork S}
    {V qIn qF qOut : ℝ → S → ℝ} {qPipe : ℝ → S × S → ℝ} {a b : ℝ}
    (hDyn : HasVolumeDynamicsOn net V qIn qF qOut qPipe (Set.Ioo a b))
    {i : S} (hi : i ∈ net.diversionGates) (hZero : ∀ τ ∈ Set.Ioo a b, V τ i = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    totalInflow (qIn t) (qPipe t) i = totalOutflow (qF t) (qOut t) (qPipe t) i :=
  diversionGate_flow_conservation_cont hDyn hi hZero (by simpa [isOpen_Ioo.interior_eq] using ht)

/-- Discrete-time diversion-gate weighted-sum vanishing when `V n i = 0` and `V (n - 1) i = 0`. -/
theorem diversionGate_disc_sum_eq_zero {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ}
    {K : ℕ} {α : Fin (K + 1) → ℝ} {pipeDelay : S × S → ℕ}
    {V qIn qF qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    (hDyn : HasDiscVolumeDynamics net N δ K α pipeDelay V qIn qF qOut qPipe)
    {i : S} (hi : i ∈ net.diversionGates) {n : ℤ} (hn : n ∈ N)
    (hVn : V n i = 0) (hVprev : V (n - 1) i = 0) :
    δ * ∑ k : Fin (K + 1), α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i = 0 := by
  have hiNP : i ∉ net.plants := mem_nonPlantTanks.mp (net.diversionGates_subset_nonPlantTanks hi)
  have hStep := (hasDiscVolumeDynamics_iff.mp hDyn) i hiNP n hn
  rw [hVn, hVprev, sub_self] at hStep; exact hStep.symm

/-- Discrete-time diversion-gate flow conservation when `δ ≠ 0`, `α 0 ≠ 0`, `V n i = 0`,
`V (n - 1) i = 0`, and strictly earlier RHS terms `k ≠ 0` vanish. -/
theorem diversionGate_flow_conservation_disc {net : SewerNetwork S} {N : Finset ℤ} {δ : ℝ}
    {K : ℕ} {α : Fin (K + 1) → ℝ} {pipeDelay : S × S → ℕ}
    {V qIn qF qOut : ℤ → S → ℝ} {qPipe : ℤ → S × S → ℝ}
    (hDyn : HasDiscVolumeDynamics net N δ K α pipeDelay V qIn qF qOut qPipe)
    (hδ : δ ≠ 0) (hα0 : α 0 ≠ 0)
    {i : S} (hi : i ∈ net.diversionGates) {n : ℤ} (hn : n ∈ N)
    (hVn : V n i = 0) (hVprev : V (n - 1) i = 0)
    (hPrev : ∀ k : Fin (K + 1), k ≠ 0 →
      discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i = 0) :
    delayedTotalInflow pipeDelay qIn qPipe n i = totalOutflow (qF n) (qOut n) (qPipe n) i := by
  have hSumRHS :
      ∑ k : Fin (K + 1), α k * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k : ℤ)) i = 0 :=
    (mul_eq_zero.mp (diversionGate_disc_sum_eq_zero hDyn hi hn hVn hVprev)).resolve_left hδ
  rw [Fin.sum_univ_succ] at hSumRHS
  have hTail :
      ∑ k : Fin K, α k.succ * discVolumeRHS pipeDelay qIn qF qOut qPipe (n - (k.succ : ℤ)) i = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hPrev k.succ (Fin.succ_ne_zero k), mul_zero]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, hTail, add_zero] at hSumRHS
  exact sub_eq_zero.mp ((mul_eq_zero.mp hSumRHS).resolve_left hα0)

end DiversionGates

section Polyhedrality

/-- Finite-dimensional real product space of trajectory variables `(qPipe, qOut, qF, qCSO, V)`
indexed by `TimeWindow τIC H`. -/
abbrev FlowTrajPoint (S : Type*) (τIC H : ℕ) :=
  (TimeWindow τIC H → S × S → ℝ) × (TimeWindow τIC H → S → ℝ) ×
  (TimeWindow τIC H → S → ℝ) × (TimeWindow τIC H → S → ℝ) × (TimeWindow τIC H → S → ℝ)

private lemma isConvexPolyhedron_iInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] (f : ι → Set E)
    (hf : ∀ i, TauCeti.IsConvexPolyhedron (f i)) :
    TauCeti.IsConvexPolyhedron (⋂ i, f i) := by
  classical
  have hf' : ∀ i, ∃ (n : ℕ) (g : Fin n → (E →ᴬ[ℝ] ℝ)), f i = {x | ∀ j, g j x ≤ 0} :=
    fun i ↦ TauCeti.isConvexPolyhedron_iff.mp (hf i)
  choose n g hg using hf'
  have heq : (⋂ i, f i) = {x : E | ∀ p : Σ i, Fin (n i), g p.1 p.2 x ≤ 0} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Sigma.forall]
    exact forall_congr' fun i ↦ by rw [hg i]; rfl
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall (fun p : Σ i, Fin (n i) ↦ g p.1 p.2)

private lemma isConvexPolyhedron_setOf_ball {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} (s : Finset ι) (P : ι → E → Prop)
    (hP : ∀ i ∈ s, TauCeti.IsConvexPolyhedron {x | P i x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ s, P i x} := by
  have heq : {x : E | ∀ i ∈ s, P i x} = ⋂ i : ↥s, {x | P i.1 x} := by ext x; simp
  rw [heq]; exact isConvexPolyhedron_iInter (fun i : ↥s ↦ {x | P i.1 x}) fun i ↦ hP i.1 i.2

private lemma isConvexPolyhedron_setOf_ball₂ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι κ : Type*} (s : Finset ι) (t : Finset κ) (P : ι → κ → E → Prop)
    (hP : ∀ i ∈ s, ∀ j ∈ t, TauCeti.IsConvexPolyhedron {x | P i j x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i ∈ s, ∀ j ∈ t, P i j x} :=
  isConvexPolyhedron_setOf_ball s _ fun i hi ↦
    isConvexPolyhedron_setOf_ball t _ fun j hj ↦ hP i hi j hj

private lemma isConvexPolyhedron_ball_not_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] (s : Finset ι) (P : ι → E → Prop)
    (hP : ∀ i ∉ s, TauCeti.IsConvexPolyhedron {x | P i x}) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i, i ∉ s → P i x} := by
  classical
  have heq : {x : E | ∀ i, i ∉ s → P i x} =
      ⋂ i, if i ∈ s then Set.univ else {x | P i x} := by
    ext x; simp [Set.mem_iInter]
  rw [heq]; refine isConvexPolyhedron_iInter _ fun i ↦ ?_
  split_ifs with hi
  · exact TauCeti.isConvexPolyhedron_univ
  · exact hP i hi

private lemma isConvexPolyhedron_linear_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | L x ≤ c} := by
  have heq : {x : E | L x ≤ c} =
      {x : E | (L.toContinuousAffineMap - ContinuousAffineMap.const ℝ E c) x ≤ 0} := by
    ext x; simp
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le _

private lemma isConvexPolyhedron_le_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (c : ℝ) (L : E →L[ℝ] ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | c ≤ L x} := by
  have heq : {x : E | c ≤ L x} =
      {x : E | (ContinuousAffineMap.const ℝ E c - L.toContinuousAffineMap) x ≤ 0} := by
    ext x; simp
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_le _

private lemma isConvexPolyhedron_linear_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : E →L[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | L x = c} := by
  have heq : {x : E | L x = c} = {x : E | L x ≤ c} ∩ {x : E | c ≤ L x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [heq]; exact (isConvexPolyhedron_linear_le L c).inter (isConvexPolyhedron_le_linear c L)

private noncomputable def evalExtCLM {α : Type*} [AddCommGroup α] [Module ℝ α]
    [TopologicalSpace α] (τIC H : ℕ) (t : ℤ) : (TimeWindow τIC H → α) →L[ℝ] α :=
  if ht : t ∈ Finset.Icc (-(τIC : ℤ)) (H : ℤ) then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TimeWindow τIC H ↦ α) ⟨t, ht⟩
  else 0

private lemma evalExtCLM_apply {α : Type*} [AddCommGroup α] [Module ℝ α]
    [TopologicalSpace α] (τIC H : ℕ) (t : ℤ) (f : TimeWindow τIC H → α) :
    evalExtCLM τIC H t f = extendWindow f t := by
  dsimp [evalExtCLM]; split_ifs with ht
  · simp [extendWindow_of_mem f ht]
  · simp [extendWindow_of_not_mem f ht]

private noncomputable def tankCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S)
    (proj : FlowTrajPoint S τIC H →L[ℝ] (TimeWindow τIC H → S → ℝ)) :
    FlowTrajPoint S τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) i).comp
    ((evalExtCLM τIC H t).comp proj)

private noncomputable def pipeCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (e : S × S) :
    FlowTrajPoint S τIC H →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S × S ↦ ℝ) e).comp
    ((evalExtCLM τIC H t).comp (ContinuousLinearMap.fst ℝ _ _))

private noncomputable def qOutCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S) :=
  tankCoordCLM τIC H t i ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def qFCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S) :=
  tankCoordCLM τIC H t i ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

private noncomputable def qCSOCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S) :=
  tankCoordCLM τIC H t i ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private noncomputable def vCoordCLM {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S) :=
  tankCoordCLM τIC H t i ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

private lemma pipeCoordCLM_apply {S : Type*} (τIC H : ℕ) (t : ℤ) (e : S × S)
    (p : FlowTrajPoint S τIC H) : pipeCoordCLM τIC H t e p = extendWindow p.1 t e := by
  simp [pipeCoordCLM, evalExtCLM_apply]

private lemma qOutCoordCLM_apply {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S)
    (p : FlowTrajPoint S τIC H) : qOutCoordCLM τIC H t i p = extendWindow p.2.1 t i := by
  simp [qOutCoordCLM, tankCoordCLM, evalExtCLM_apply]

private lemma qFCoordCLM_apply {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S)
    (p : FlowTrajPoint S τIC H) : qFCoordCLM τIC H t i p = extendWindow p.2.2.1 t i := by
  simp [qFCoordCLM, tankCoordCLM, evalExtCLM_apply]

private lemma qCSOCoordCLM_apply {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S)
    (p : FlowTrajPoint S τIC H) : qCSOCoordCLM τIC H t i p = extendWindow p.2.2.2.1 t i := by
  simp [qCSOCoordCLM, tankCoordCLM, evalExtCLM_apply]

private lemma vCoordCLM_apply {S : Type*} (τIC H : ℕ) (t : ℤ) (i : S)
    (p : FlowTrajPoint S τIC H) : vCoordCLM τIC H t i p = extendWindow p.2.2.2.2 t i := by
  simp [vCoordCLM, tankCoordCLM, evalExtCLM_apply]

/-- Set of finite-horizon trajectory points `FlowTrajPoint S τIC H` satisfying `IsInOmegaOn`
over `windowHorizon H`. -/
def omegaWindowSet {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) :
    Set (FlowTrajPoint S τIC H) :=
  {p | IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
    (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2)}

/-- Definitional unfolding of `omegaWindowSet`. -/
theorem omegaWindowSet_def {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) :
    omegaWindowSet net cfg τIC H =
      {p | IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
        (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2)} := rfl

@[simp, grind =] theorem mem_omegaWindowSet_iff {S : Type*} [Fintype S] [DecidableEq S]
    {net : SewerNetwork S} {cfg : ActuationConfig S} {τIC H : ℕ}
    {p : FlowTrajPoint S τIC H} :
    p ∈ omegaWindowSet net cfg τIC H ↔
      IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
        (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2) := Iff.rfl

/-- `omegaWindowSet net cfg τIC H` is a convex polyhedron in `FlowTrajPoint S τIC H`. -/
theorem isConvexPolyhedron_omegaWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) :
    TauCeti.IsConvexPolyhedron (omegaWindowSet net cfg τIC H) := by
  let S1 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i ∈ net.plants,
    net.plantFlowMin i ≤ qOutCoordCLM τIC H n i p ∧ qOutCoordCLM τIC H n i p ≤ net.plantFlowMax i}
  let S2 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ e ∈ net.pipes,
    0 ≤ pipeCoordCLM τIC H n e p ∧ pipeCoordCLM τIC H n e p ≤ net.pipeFlowMax e}
  let S3 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ e : S × S,
    e ∉ net.pipes → pipeCoordCLM τIC H n e p = 0}
  let S4 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i : S,
    i ∉ net.plants → 0 ≤ vCoordCLM τIC H n i p ∧ vCoordCLM τIC H n i p ≤ net.volMax i}
  let S5 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i : S,
    0 ≤ qFCoordCLM τIC H n i p}
  let S6 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i : S,
    i ∉ net.virtualTanks → qFCoordCLM τIC H n i p = 0}
  let S7 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ e ∈ net.uncontrolled,
    (pipeCoordCLM τIC H n e - net.betaCoeff e.1 • vCoordCLM τIC H n e.1) p = 0}
  let S8 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ e ∈ net.actuators,
    if cfg.isVolumeBounded e then
      (pipeCoordCLM τIC H n e - net.betaCoeff e.1 • vCoordCLM τIC H n e.1) p ≤ 0
    else net.pipeFlowMin e ≤ pipeCoordCLM τIC H n e p ∧
      pipeCoordCLM τIC H n e p ≤ net.pipeFlowMax e}
  let S9 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i ∈ net.diversionGates,
    vCoordCLM τIC H n i p = 0}
  let S10 := {p : FlowTrajPoint S τIC H | ∀ e ∈ net.actuators, ∀ n ∈ windowHorizon H,
    n % (cfg.holdRatio : ℤ) = 0 → ∀ m : ℕ, 1 ≤ m → m < cfg.holdRatio →
      n + (m : ℤ) ∈ windowHorizon H →
        (pipeCoordCLM τIC H n e - pipeCoordCLM τIC H (n + (m : ℤ)) e) p = 0}
  let S11 := {p : FlowTrajPoint S τIC H | ∀ n ∈ windowHorizon H, ∀ i ∈ net.plants,
    0 ≤ qCSOCoordCLM τIC H n i p}
  have heq : omegaWindowSet net cfg τIC H =
      S1 ∩ S2 ∩ S3 ∩ S4 ∩ S5 ∩ S6 ∩ S7 ∩ S8 ∩ S9 ∩ S10 ∩ S11 := by
    ext p
    simp only [S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, mem_omegaWindowSet_iff,
      isInOmegaOn_iff, isPipeSupported_iff, isVolumeBounded_iff, isFloodSupported_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq, pipeCoordCLM_apply, qOutCoordCLM_apply,
      qFCoordCLM_apply, qCSOCoordCLM_apply, vCoordCLM_apply, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, sub_nonpos, forall_and]
    tauto
  rw [heq]
  have h1 : TauCeti.IsConvexPolyhedron S1 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    (isConvexPolyhedron_le_linear _ _).inter (isConvexPolyhedron_linear_le _ _)
  have h2 : TauCeti.IsConvexPolyhedron S2 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    (isConvexPolyhedron_le_linear 0 _).inter (isConvexPolyhedron_linear_le _ _)
  have h3 : TauCeti.IsConvexPolyhedron S3 := isConvexPolyhedron_setOf_ball _ _ fun _ _ ↦
    isConvexPolyhedron_ball_not_mem _ _ fun _ _ ↦ isConvexPolyhedron_linear_eq _ 0
  have h4 : TauCeti.IsConvexPolyhedron S4 := isConvexPolyhedron_setOf_ball _ _ fun n _ ↦
    isConvexPolyhedron_ball_not_mem _ _ fun i _ ↦
      (isConvexPolyhedron_le_linear 0 _).inter (isConvexPolyhedron_linear_le _ _)
  have h5 : TauCeti.IsConvexPolyhedron S5 := isConvexPolyhedron_setOf_ball _ _ fun n _ ↦ by
    rw [show {x | ∀ i, 0 ≤ qFCoordCLM τIC H n i x} = ⋂ i, {x | 0 ≤ qFCoordCLM τIC H n i x} by
      ext x; simp]
    exact isConvexPolyhedron_iInter _ fun i ↦ isConvexPolyhedron_le_linear 0 _
  have h6 : TauCeti.IsConvexPolyhedron S6 := isConvexPolyhedron_setOf_ball _ _ fun _ _ ↦
    isConvexPolyhedron_ball_not_mem _ _ fun _ _ ↦ isConvexPolyhedron_linear_eq _ 0
  have h7 : TauCeti.IsConvexPolyhedron S7 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    isConvexPolyhedron_linear_eq _ 0
  have h8 : TauCeti.IsConvexPolyhedron S8 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun n _ e _ ↦ by
    by_cases hvb : cfg.isVolumeBounded e
    · simp only [hvb, ↓reduceIte]; exact isConvexPolyhedron_linear_le _ 0
    · simp only [Bool.not_eq_true] at hvb
      simp only [hvb, Bool.false_eq_true, ↓reduceIte]
      exact (isConvexPolyhedron_le_linear _ _).inter (isConvexPolyhedron_linear_le _ _)
  have h9 : TauCeti.IsConvexPolyhedron S9 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    isConvexPolyhedron_linear_eq _ 0
  have h10 : TauCeti.IsConvexPolyhedron S10 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun e _ n _ ↦ by
    by_cases hmod : n % (cfg.holdRatio : ℤ) = 0
    · simp only [hmod, true_imp_iff]
      rw [show {p | ∀ m : ℕ, 1 ≤ m → m < cfg.holdRatio → n + (m : ℤ) ∈ windowHorizon H →
            (pipeCoordCLM τIC H n e - pipeCoordCLM τIC H (n + (m : ℤ)) e) p = 0} =
          ⋂ m : Fin cfg.holdRatio,
            if 1 ≤ (m : ℕ) ∧ n + (m : ℤ) ∈ windowHorizon H then
              {p | (pipeCoordCLM τIC H n e - pipeCoordCLM τIC H (n + (m : ℤ)) e) p = 0}
            else Set.univ by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        refine ⟨fun h m ↦ by split_ifs with hm; exacts [h m.1 hm.1 m.isLt hm.2, trivial],
          fun h m hm1 hmLt hmW ↦ ?_⟩
        simpa [hm1, hmW] using h ⟨m, hmLt⟩]
      refine isConvexPolyhedron_iInter _ fun m ↦ ?_
      split_ifs; exacts [isConvexPolyhedron_linear_eq _ 0, TauCeti.isConvexPolyhedron_univ]
    · convert TauCeti.isConvexPolyhedron_univ using 1; ext p; simp [hmod]
  have h11 : TauCeti.IsConvexPolyhedron S11 := isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    isConvexPolyhedron_le_linear 0 _
  exact (((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter
    h9).inter h10).inter h11

/-- `omegaWindowSet net cfg τIC H` is closed in `FlowTrajPoint S τIC H`. -/
theorem isClosed_omegaWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) :
    IsClosed (omegaWindowSet net cfg τIC H) :=
  (isConvexPolyhedron_omegaWindow net cfg τIC H).isClosed

/-- `omegaWindowSet net cfg τIC H` is convex in `FlowTrajPoint S τIC H`. -/
theorem convex_omegaWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) :
    Convex ℝ (omegaWindowSet net cfg τIC H) :=
  (isConvexPolyhedron_omegaWindow net cfg τIC H).convex

private lemma isConvexPolyhedron_discVolumeDynamics {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (τIC H : ℕ) (δ : ℝ) (K : ℕ) (α : Fin (K + 1) → ℝ)
    (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ) :
    TauCeti.IsConvexPolyhedron {p : FlowTrajPoint S τIC H |
      HasDiscVolumeDynamics net (windowHorizon H) δ K α pipeDelay
        (extendWindow p.2.2.2.2) qIn (extendWindow p.2.2.1)
        (extendWindow p.2.1) (extendWindow p.1)} := by
  let L (i : S) (n : ℤ) : FlowTrajPoint S τIC H →L[ℝ] ℝ :=
    vCoordCLM τIC H n i - vCoordCLM τIC H (n - 1) i -
      δ • ∑ k : Fin (K + 1), α k •
        ((∑ j : S, pipeCoordCLM τIC H (n - (k : ℤ) - (pipeDelay (j, i) : ℤ)) (j, i)) -
          (qFCoordCLM τIC H (n - (k : ℤ)) i + qOutCoordCLM τIC H (n - (k : ℤ)) i +
            ∑ j : S, pipeCoordCLM τIC H (n - (k : ℤ)) (i, j)))
  let rhsC (i : S) (n : ℤ) : ℝ := δ * ∑ k : Fin (K + 1), α k * qIn (n - (k : ℤ)) i
  have heq : {p : FlowTrajPoint S τIC H | HasDiscVolumeDynamics net (windowHorizon H) δ K α
        pipeDelay (extendWindow p.2.2.2.2) qIn (extendWindow p.2.2.1)
        (extendWindow p.2.1) (extendWindow p.1)} =
      {p | ∀ i ∈ net.nonPlantTanks, ∀ n ∈ windowHorizon H, L i n p = rhsC i n} := by
    ext p
    simp only [Set.mem_ofPred_eq, hasDiscVolumeDynamics_iff, mem_nonPlantTanks]
    refine forall₂_congr fun i _ ↦ forall₂_congr fun n _ ↦ ?_
    have hL : L i n p = extendWindow p.2.2.2.2 n i - extendWindow p.2.2.2.2 (n - 1) i -
        (δ * ∑ k : Fin (K + 1), α k * (discVolumeRHS pipeDelay qIn (extendWindow p.2.2.1)
          (extendWindow p.2.1) (extendWindow p.1) (n - (k : ℤ)) i - qIn (n - (k : ℤ)) i)) := by
      simp only [L, discVolumeRHS_def, delayedTotalInflow_def, totalOutflow_def, FunLike.coe_sub,
        FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, vCoordCLM_apply, pipeCoordCLM_apply, qFCoordCLM_apply,
        qOutCoordCLM_apply, smul_eq_mul]
      congr 1; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
    have hsplit : δ * ∑ k : Fin (K + 1), α k * (discVolumeRHS pipeDelay qIn (extendWindow p.2.2.1)
          (extendWindow p.2.1) (extendWindow p.1) (n - (k : ℤ)) i - qIn (n - (k : ℤ)) i) =
        (δ * ∑ k : Fin (K + 1), α k * discVolumeRHS pipeDelay qIn (extendWindow p.2.2.1)
          (extendWindow p.2.1) (extendWindow p.1) (n - (k : ℤ)) i) - rhsC i n := by
      simp only [rhsC, mul_sub, Finset.sum_sub_distrib]
    rw [hL, hsplit]; constructor <;> intro h <;> linarith
  rw [heq]
  exact isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦ isConvexPolyhedron_linear_eq _ _

private lemma isConvexPolyhedron_plantCSOEpigraph {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (τIC H : ℕ) (pipeDelay : S × S → ℕ) (qIn : ℤ → S → ℝ) :
    TauCeti.IsConvexPolyhedron {p : FlowTrajPoint S τIC H |
      HasPlantCSOEpigraphOn net (windowHorizon H) pipeDelay qIn
        (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1)} := by
  let L (n : ℤ) (i : S) : FlowTrajPoint S τIC H →L[ℝ] ℝ :=
    (∑ j : S, pipeCoordCLM τIC H (n - (pipeDelay (j, i) : ℤ)) (j, i)) -
      qCSOCoordCLM τIC H n i - qOutCoordCLM τIC H n i
  have heq : {p : FlowTrajPoint S τIC H | HasPlantCSOEpigraphOn net (windowHorizon H) pipeDelay qIn
        (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1)} =
      {p | ∀ n ∈ windowHorizon H, ∀ i ∈ net.plants,
        0 ≤ qCSOCoordCLM τIC H n i p ∧ L n i p = -(qIn n i)} := by
    ext p; simp only [Set.mem_ofPred_eq, hasPlantCSOEpigraphOn_iff]
    refine forall₂_congr fun n _ ↦ forall₂_congr fun i _ ↦ ?_
    simp only [L, delayedTotalInflow_def, FunLike.coe_sub, FunLike.coe_sum, Pi.sub_apply,
      Finset.sum_apply, pipeCoordCLM_apply, qCSOCoordCLM_apply, qOutCoordCLM_apply]
    constructor <;> rintro ⟨h0, hEq⟩ <;> exact ⟨h0, by linarith⟩
  rw [heq]; exact isConvexPolyhedron_setOf_ball₂ _ _ _ fun _ _ _ _ ↦
    (isConvexPolyhedron_le_linear 0 _).inter (isConvexPolyhedron_linear_eq _ _)

/-- Combined finite-horizon flow feasible set in `FlowTrajPoint S τIC H`, intersecting
`omegaWindowSet` with `HasDiscVolumeDynamics` and `HasPlantCSOEpigraphOn` on `windowHorizon H`. -/
def feasibleFlowWindowSet {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (qIn : ℤ → S → ℝ) : Set (FlowTrajPoint S τIC H) :=
  {p | IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
        (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2) ∧
      HasDiscVolumeDynamics net (windowHorizon H) δ K α cfg.pipeDelay (extendWindow p.2.2.2.2)
        qIn (extendWindow p.2.2.1) (extendWindow p.2.1) (extendWindow p.1) ∧
      HasPlantCSOEpigraphOn net (windowHorizon H) cfg.pipeDelay qIn
        (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1)}

/-- Definitional unfolding of `feasibleFlowWindowSet`. -/
theorem feasibleFlowWindowSet_def {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (qIn : ℤ → S → ℝ) :
    feasibleFlowWindowSet net cfg τIC H δ K α qIn =
      {p | IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
            (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2) ∧
          HasDiscVolumeDynamics net (windowHorizon H) δ K α cfg.pipeDelay (extendWindow p.2.2.2.2)
            qIn (extendWindow p.2.2.1) (extendWindow p.2.1) (extendWindow p.1) ∧
          HasPlantCSOEpigraphOn net (windowHorizon H) cfg.pipeDelay qIn
            (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1)} := rfl

@[simp, grind =] theorem mem_feasibleFlowWindowSet_iff {S : Type*} [Fintype S] [DecidableEq S]
    {net : SewerNetwork S} {cfg : ActuationConfig S} {τIC H : ℕ} {δ : ℝ} {K : ℕ}
    {α : Fin (K + 1) → ℝ} {qIn : ℤ → S → ℝ} {p : FlowTrajPoint S τIC H} :
    p ∈ feasibleFlowWindowSet net cfg τIC H δ K α qIn ↔
      IsInOmegaOn net cfg (windowHorizon H) (extendWindow p.1) (extendWindow p.2.1)
        (extendWindow p.2.2.1) (extendWindow p.2.2.2.1) (extendWindow p.2.2.2.2) ∧
      HasDiscVolumeDynamics net (windowHorizon H) δ K α cfg.pipeDelay (extendWindow p.2.2.2.2)
        qIn (extendWindow p.2.2.1) (extendWindow p.2.1) (extendWindow p.1) ∧
      HasPlantCSOEpigraphOn net (windowHorizon H) cfg.pipeDelay qIn
        (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1) := Iff.rfl

/-- `feasibleFlowWindowSet` is a convex polyhedron in `FlowTrajPoint S τIC H`. -/
theorem isConvexPolyhedron_feasibleFlowWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (qIn : ℤ → S → ℝ) :
    TauCeti.IsConvexPolyhedron (feasibleFlowWindowSet net cfg τIC H δ K α qIn) := by
  have heq : feasibleFlowWindowSet net cfg τIC H δ K α qIn =
      omegaWindowSet net cfg τIC H ∩
        {p | HasDiscVolumeDynamics net (windowHorizon H) δ K α cfg.pipeDelay
          (extendWindow p.2.2.2.2) qIn (extendWindow p.2.2.1)
          (extendWindow p.2.1) (extendWindow p.1)} ∩
        {p | HasPlantCSOEpigraphOn net (windowHorizon H) cfg.pipeDelay qIn
          (extendWindow p.1) (extendWindow p.2.1) (extendWindow p.2.2.2.1)} := by
    ext p; simp only [mem_feasibleFlowWindowSet_iff, Set.mem_inter_iff, mem_omegaWindowSet_iff,
      Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((isConvexPolyhedron_omegaWindow net cfg τIC H).inter
    (isConvexPolyhedron_discVolumeDynamics net τIC H δ K α cfg.pipeDelay qIn)).inter
    (isConvexPolyhedron_plantCSOEpigraph net τIC H cfg.pipeDelay qIn)

/-- `feasibleFlowWindowSet` is closed in `FlowTrajPoint S τIC H`. -/
theorem isClosed_feasibleFlowWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (qIn : ℤ → S → ℝ) :
    IsClosed (feasibleFlowWindowSet net cfg τIC H δ K α qIn) :=
  (isConvexPolyhedron_feasibleFlowWindow net cfg τIC H δ K α qIn).isClosed

/-- `feasibleFlowWindowSet` is convex in `FlowTrajPoint S τIC H`. -/
theorem convex_feasibleFlowWindow {S : Type*} [Fintype S] [DecidableEq S]
    (net : SewerNetwork S) (cfg : ActuationConfig S) (τIC H : ℕ) (δ : ℝ) (K : ℕ)
    (α : Fin (K + 1) → ℝ) (qIn : ℤ → S → ℝ) :
    Convex ℝ (feasibleFlowWindowSet net cfg τIC H δ K α qIn) :=
  (isConvexPolyhedron_feasibleFlowWindow net cfg τIC H δ K α qIn).convex

end Polyhedrality

/-! ### 4. Non-Vacuity Witness on `sampleThreeTankNetwork` -/

section NonVacuityWitness

/-- Concrete actuation configuration for `sampleThreeTankNetwork`: range-bounded actuator `(1, 2)`,
setpoint-hold ratio `5`, and unit transit delay `1` on uncontrolled pipe `(0, 1)`. -/
def sampleActuationConfig : ActuationConfig (Fin 3) where
  isVolumeBounded := fun _ ↦ false
  holdRatio := 5
  holdRatio_pos := by omega
  pipeDelay := fun e ↦ if e = (0, 1) then 1 else 0

/-- Definitional unfolding of `sampleActuationConfig`. -/
theorem sampleActuationConfig_def :
    sampleActuationConfig =
      ⟨fun _ ↦ false, 5, by omega, fun e ↦ if e = (0, 1) then 1 else 0⟩ := rfl

@[simp, grind =] theorem sampleActuationConfig_holdRatio :
    sampleActuationConfig.holdRatio = 5 := rfl

@[simp, grind =] theorem sampleActuationConfig_isVolumeBounded (e : Fin 3 × Fin 3) :
    sampleActuationConfig.isVolumeBounded e = false := rfl

@[simp, grind =] theorem sampleActuationConfig_pipeDelay (e : Fin 3 × Fin 3) :
    sampleActuationConfig.pipeDelay e = if e = (0, 1) then 1 else 0 := rfl

/-- External influent forecast for the `sampleThreeTankNetwork` non-vacuity witness: tank `0`
receives `20` for `t ≠ 5` and `32` at `t = 5`. -/
def sampleInflow (t : ℤ) (i : Fin 3) : ℝ :=
  if i = 0 then (if t = 5 then 32 else 20) else 0

/-- Definitional unfolding of `sampleInflow`. -/
theorem sampleInflow_def (t : ℤ) (i : Fin 3) :
    sampleInflow t i = if i = 0 then (if t = 5 then 32 else 20) else 0 := rfl

@[simp, grind =] theorem sampleInflow_apply (t : ℤ) (i : Fin 3) :
    sampleInflow t i = if i = 0 then (if t = 5 then 32 else 20) else 0 := rfl

private noncomputable def witnessV (t : ℤ) (i : Fin 3) : ℝ :=
  if i = 0 then (if t = 5 then 224 / 5 else 40) else 0

private noncomputable def witnessQPipe (t : ℤ) (e : Fin 3 × Fin 3) : ℝ :=
  if e = (0, 1) then (if t = 5 then 112 / 5 else 20) else if e = (1, 2) then 20 else 0

private def witnessQOut (_ : ℤ) (i : Fin 3) : ℝ := if i = 2 then 20 else 0

private noncomputable def sampleTrajPoint : FlowTrajPoint (Fin 3) 2 5 :=
  (fun t e ↦ witnessQPipe t.1 e, fun t i ↦ witnessQOut t.1 i, 0, 0, fun t i ↦ witnessV t.1 i)

private lemma sampleTrajPoint_pipe {t : ℤ} (h1 : -2 ≤ t) (h2 : t ≤ 5) :
    extendWindow sampleTrajPoint.1 t = witnessQPipe t :=
  extendWindow_of_mem sampleTrajPoint.1 (Finset.mem_Icc.mpr ⟨h1, h2⟩)

private lemma sampleTrajPoint_qOut {t : ℤ} (h1 : -2 ≤ t) (h2 : t ≤ 5) :
    extendWindow sampleTrajPoint.2.1 t = witnessQOut t :=
  extendWindow_of_mem sampleTrajPoint.2.1 (Finset.mem_Icc.mpr ⟨h1, h2⟩)

private lemma sampleTrajPoint_V {t : ℤ} (h1 : -2 ≤ t) (h2 : t ≤ 5) :
    extendWindow sampleTrajPoint.2.2.2.2 t = witnessV t :=
  extendWindow_of_mem sampleTrajPoint.2.2.2.2 (Finset.mem_Icc.mpr ⟨h1, h2⟩)

private lemma sampleTrajPoint_qF : extendWindow sampleTrajPoint.2.2.1 = 0 := by
  ext t i; change extendWindow (0 : TimeWindow 2 5 → Fin 3 → ℝ) t i = 0
  rw [extendWindow_def]; split_ifs <;> rfl

private lemma sampleTrajPoint_qCSO : extendWindow sampleTrajPoint.2.2.2.1 = 0 := by
  ext t i; change extendWindow (0 : TimeWindow 2 5 → Fin 3 → ℝ) t i = 0
  rw [extendWindow_def]; split_ifs <;> rfl

private lemma sampleTrajPoint_mem_feasible :
    sampleTrajPoint ∈ feasibleFlowWindowSet sampleThreeTankNetwork sampleActuationConfig 2 5
      1 1 amWeights1 sampleInflow := by
  rw [mem_feasibleFlowWindowSet_iff, sampleTrajPoint_qF, sampleTrajPoint_qCSO]
  refine ⟨?_, ?_, ?_⟩
  · rw [isInOmegaOn_iff]
    refine ⟨fun n hn i hi ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n _ ↦ ?_,
      fun n hn e he ↦ ?_, fun n hn e he ↦ ?_, fun n hn i hi ↦ ?_,
      fun e he n hn _ m _ _ hmW ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩
    all_goals try (have hn' := mem_windowHorizon_iff.mp hn)
    · rw [sampleTrajPoint_qOut (by omega) hn'.2]
      rw [sampleThreeTankNetwork_plants, Finset.mem_singleton] at hi; subst hi
      change (10 : ℝ) ≤ witnessQOut n 2 ∧ witnessQOut n 2 ≤ 50; simp [witnessQOut]; norm_num
    · rw [sampleTrajPoint_pipe (by omega) hn'.2]
      refine ⟨fun e he ↦ ?_, ?_⟩
      · have hp : sampleThreeTankNetwork.pipes = {(0, 1), (1, 2)} := rfl
        rw [hp, Finset.mem_insert, Finset.mem_singleton] at he
        change 0 ≤ witnessQPipe n e ∧ witnessQPipe n e ≤ 40
        rcases he with rfl | rfl
        · simp only [witnessQPipe, ↓reduceIte]; split_ifs <;> norm_num
        · simp [witnessQPipe, show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]; norm_num
      · rw [isPipeSupported_iff]; intro e he
        have hp : sampleThreeTankNetwork.pipes = {(0, 1), (1, 2)} := rfl
        have h01 : e ≠ (0, 1) := fun h ↦ he (by rw [hp, h]; decide)
        have h12 : e ≠ (1, 2) := fun h ↦ he (by rw [hp, h]; decide)
        simp [witnessQPipe, h01, h12]
    · rw [sampleTrajPoint_V (by omega) hn'.2, isVolumeBounded_iff]
      intro i hi; fin_cases i
      · change 0 ≤ witnessV n 0 ∧ witnessV n 0 ≤ 100
        simp only [witnessV, ↓reduceIte]; split_ifs <;> norm_num
      · change 0 ≤ witnessV n 1 ∧ witnessV n 1 ≤ 200
        simp [witnessV, show (1 : Fin 3) ≠ 0 by decide]
      · exact False.elim (hi (by rw [sampleThreeTankNetwork_plants]; decide))
    · refine ⟨fun _ ↦ le_rfl, ?_⟩; rw [isFloodSupported_iff]; intro _ _; rfl
    · rw [sampleTrajPoint_pipe (by omega) hn'.2, sampleTrajPoint_V (by omega) hn'.2]
      have hu : sampleThreeTankNetwork.uncontrolled = {(0, 1)} := rfl
      rw [hu, Finset.mem_singleton] at he; subst he
      change witnessQPipe n (0, 1) = (1 / 2 : ℝ) * witnessV n 0
      simp only [witnessQPipe, witnessV, ↓reduceIte]; split_ifs <;> norm_num
    · rw [sampleTrajPoint_pipe (by omega) hn'.2]
      have ha : sampleThreeTankNetwork.actuators = {(1, 2)} := rfl
      rw [ha, Finset.mem_singleton] at he; subst he
      simp only [sampleActuationConfig_isVolumeBounded, Bool.false_eq_true, ↓reduceIte]
      change (0 : ℝ) ≤ witnessQPipe n (1, 2) ∧ witnessQPipe n (1, 2) ≤ 40
      simp [witnessQPipe, show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]; norm_num
    · rw [sampleTrajPoint_V (by omega) hn'.2]
      have hd : sampleThreeTankNetwork.diversionGates = {1} := rfl
      rw [hd, Finset.mem_singleton] at hi; subst hi; simp [witnessV]
    · have hmW' := mem_windowHorizon_iff.mp hmW
      rw [sampleTrajPoint_pipe (by omega) hn'.2, sampleTrajPoint_pipe (by omega) hmW'.2]
      have ha : sampleThreeTankNetwork.actuators = {(1, 2)} := rfl
      rw [ha, Finset.mem_singleton] at he; subst he
      simp [witnessQPipe, show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]
  · rw [hasDiscVolumeDynamics_iff]
    intro i hi n hn; have hn' := mem_windowHorizon_iff.mp hn
    rw [sampleTrajPoint_V (by omega) hn'.2, sampleTrajPoint_V (by omega) (by omega)]
    have hRHS_eq : ∀ k : Fin 2,
        discVolumeRHS sampleActuationConfig.pipeDelay sampleInflow 0
          (extendWindow sampleTrajPoint.2.1) (extendWindow sampleTrajPoint.1) (n - (k : ℤ)) i =
        discVolumeRHS sampleActuationConfig.pipeDelay sampleInflow 0
          witnessQOut witnessQPipe (n - (k : ℤ)) i := fun k ↦ by
      have hk : (k : ℕ) ≤ 1 := Nat.lt_succ_iff.mp k.isLt
      rw [discVolumeRHS_def, discVolumeRHS_def, delayedTotalInflow_def, delayedTotalInflow_def,
        totalOutflow_def, totalOutflow_def,
        sampleTrajPoint_qOut (by omega) (by omega), sampleTrajPoint_pipe (by omega) (by omega)]
      congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : sampleActuationConfig.pipeDelay (j, i) ≤ 1 := by
        simp only [sampleActuationConfig_pipeDelay]; split_ifs <;> omega
      rw [sampleTrajPoint_pipe (by omega) (by omega)]
    simp_rw [hRHS_eq]
    have hi01 : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hi (by rw [sampleThreeTankNetwork_plants]; decide))
    have hRHS_val : ∀ t : ℤ,
        (discVolumeRHS sampleActuationConfig.pipeDelay sampleInflow 0
          witnessQOut witnessQPipe t 0 = if t = 5 then 48 / 5 else 0) ∧
        (t ≤ 5 → discVolumeRHS sampleActuationConfig.pipeDelay sampleInflow 0
          witnessQOut witnessQPipe t 1 = 0) := fun t ↦ by
      refine ⟨?_, fun _ ↦ ?_⟩ <;>
        · rw [discVolumeRHS_def, delayedTotalInflow_def, totalOutflow_def]
          simp only [Fin.sum_univ_three, Pi.zero_apply, zero_add, sampleActuationConfig_pipeDelay,
            sampleInflow_apply, witnessQOut, witnessQPipe]
          norm_num [show ((1 : Fin 3), (0 : Fin 3)) ≠ (0, 1) by decide,
            show ((1 : Fin 3), (0 : Fin 3)) ≠ (1, 2) by decide,
            show ((2 : Fin 3), (0 : Fin 3)) ≠ (0, 1) by decide,
            show ((2 : Fin 3), (0 : Fin 3)) ≠ (1, 2) by decide,
            show ((0 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide,
            show ((0 : Fin 3), (2 : Fin 3)) ≠ (1, 2) by decide,
            show ((1 : Fin 3), (1 : Fin 3)) ≠ (0, 1) by decide,
            show ((1 : Fin 3), (1 : Fin 3)) ≠ (1, 2) by decide,
            show ((2 : Fin 3), (1 : Fin 3)) ≠ (0, 1) by decide,
            show ((2 : Fin 3), (1 : Fin 3)) ≠ (1, 2) by decide,
            show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]
          first | (rw [ite_eq_right (by omega : t - 1 ≠ 5)]; norm_num) | (split_ifs <;> norm_num)
    rcases hi01 with rfl | rfl
    · rw [Fin.sum_univ_two]; simp only [amWeights1_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
        one_mul, (hRHS_val n).1, (hRHS_val (n - 1)).1, witnessV, ↓reduceIte,
        ite_eq_right (by omega : n - 1 ≠ 5)]
      split_ifs <;> norm_num
    · rw [Fin.sum_univ_two]; simp only [amWeights1_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
        one_mul, (hRHS_val n).2 hn'.2, (hRHS_val (n - 1)).2 (by omega), witnessV]
      norm_num
  · rw [hasPlantCSOEpigraphOn_iff]
    intro n hn i hi; have hn' := mem_windowHorizon_iff.mp hn
    rw [sampleThreeTankNetwork_plants, Finset.mem_singleton] at hi; subst hi
    refine ⟨le_rfl, ?_⟩
    rw [sampleTrajPoint_qOut (by omega) hn'.2, delayedTotalInflow_def]
    have hIn : ∑ k : Fin 3, extendWindow sampleTrajPoint.1
        (n - (sampleActuationConfig.pipeDelay (k, 2) : ℤ)) (k, 2) =
        ∑ k : Fin 3, witnessQPipe (n - (sampleActuationConfig.pipeDelay (k, 2) : ℤ)) (k, 2) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hd : sampleActuationConfig.pipeDelay (k, 2) ≤ 1 := by
          simp only [sampleActuationConfig_pipeDelay]; split_ifs <;> omega
        rw [sampleTrajPoint_pipe (by omega) (by omega)]
    rw [hIn]
    simp only [Fin.sum_univ_three, sampleActuationConfig_pipeDelay, Pi.zero_apply, sub_zero,
      sampleInflow_apply, witnessQPipe, witnessQOut]
    norm_num [show ((0 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide,
      show ((0 : Fin 3), (2 : Fin 3)) ≠ (1, 2) by decide,
      show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide,
      show ((2 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide,
      show ((2 : Fin 3), (2 : Fin 3)) ≠ (1, 2) by decide]
/-- Nontrivial non-vacuity witness on `sampleThreeTankNetwork` with `sampleActuationConfig`:
strictly positive flows and non-constant positive storage volumes satisfying `IsInOmegaOn`,
`HasDiscVolumeDynamics` (`amWeights1`), and `HasPlantCSOEpigraphOn` on `windowHorizon 5`. -/
theorem exists_nontrivial_feasible_traj_sampleThreeTankNetwork :
    ∃ (qPipe : ℤ → Fin 3 × Fin 3 → ℝ) (qOut qF qCSO V : ℤ → Fin 3 → ℝ),
      (∀ n ∈ windowHorizon 5,
        0 < qPipe n (0, 1) ∧ 0 < qPipe n (1, 2) ∧ 0 < qOut n 2 ∧ 0 < V n 0) ∧
      V 4 0 < V 5 0 ∧
      IsInOmegaOn sampleThreeTankNetwork sampleActuationConfig (windowHorizon 5)
        qPipe qOut qF qCSO V ∧
      HasDiscVolumeDynamics sampleThreeTankNetwork (windowHorizon 5) 1 1 amWeights1
        sampleActuationConfig.pipeDelay V sampleInflow qF qOut qPipe ∧
      HasPlantCSOEpigraphOn sampleThreeTankNetwork (windowHorizon 5)
        sampleActuationConfig.pipeDelay sampleInflow qPipe qOut qCSO := by
  have hMem := mem_feasibleFlowWindowSet_iff.mp sampleTrajPoint_mem_feasible
  refine ⟨extendWindow sampleTrajPoint.1, extendWindow sampleTrajPoint.2.1,
    extendWindow sampleTrajPoint.2.2.1, extendWindow sampleTrajPoint.2.2.2.1,
    extendWindow sampleTrajPoint.2.2.2.2, fun n hn ↦ ?_, ?_, hMem.1, hMem.2.1, hMem.2.2⟩
  · have hn' := mem_windowHorizon_iff.mp hn
    rw [sampleTrajPoint_pipe (by omega) hn'.2, sampleTrajPoint_qOut (by omega) hn'.2,
      sampleTrajPoint_V (by omega) hn'.2]
    simp only [witnessQPipe, witnessQOut, witnessV, ↓reduceIte,
      show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]
    exact ⟨by split_ifs <;> norm_num, by norm_num, by norm_num, by split_ifs <;> norm_num⟩
  · rw [sampleTrajPoint_V (by omega) (by omega), sampleTrajPoint_V (by omega) (by omega)]
    simp only [witnessV, ↓reduceIte, ite_eq_right (by omega : (4 : ℤ) ≠ 5)]; norm_num
/-- Non-emptiness witness for the convex polyhedron `feasibleFlowWindowSet` on
`sampleThreeTankNetwork` over `TimeWindow 2 5` (`K = 1, dMax = 1, τIC = 2, H = 5`). -/
theorem exists_mem_feasibleFlowWindowSet_sampleThreeTankNetwork :
    ∃ p : FlowTrajPoint (Fin 3) 2 5,
      p ∈ feasibleFlowWindowSet sampleThreeTankNetwork sampleActuationConfig 2 5
        1 1 amWeights1 sampleInflow ∧
      0 < extendWindow p.1 0 (0, 1) ∧ 0 < extendWindow p.1 0 (1, 2) ∧
      0 < extendWindow p.2.1 0 2 ∧ 0 < extendWindow p.2.2.2.2 5 0 := by
  refine ⟨sampleTrajPoint, sampleTrajPoint_mem_feasible, ?_, ?_, ?_, ?_⟩
  · rw [sampleTrajPoint_pipe (by omega) (by omega)]; simp [witnessQPipe]
  · rw [sampleTrajPoint_pipe (by omega) (by omega)]
    simp [witnessQPipe, show ((1 : Fin 3), (2 : Fin 3)) ≠ (0, 1) by decide]
  · rw [sampleTrajPoint_qOut (by omega) (by omega)]; simp [witnessQOut]
  · rw [sampleTrajPoint_V (by omega) (by omega)]; simp [witnessV]
end NonVacuityWitness
end Papers.arxiv_2510_03918
