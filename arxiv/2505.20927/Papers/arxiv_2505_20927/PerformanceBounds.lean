module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2505_20927.PartitionFeasibility

import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Uniform Cost Concentration and Probabilistic Performance Bounds

Formalization of the bi-Lipschitz cost structure, volumetric covering-number uniform McDiarmid
concentration for the empirical expected cost, partition discretization error, and high-probability
two-sided optimal-value performance intervals for chance-constrained optimization, under standard
Lean axioms.

## Main declarations

- `IsCostBiLipschitz`, `isCostBiLipschitz_iff`, `piLp_dist_eq_norm`, `isCostBiLipschitz_piLp_iff`,
  `IsCostBiLipschitz.integrable`, `IsCostBiLipschitz.abs_chanceExpectedCost_sub_le`,
  `IsCostBiLipschitz.lipschitzOnWith_chanceExpectedCost`,
  `IsCostBiLipschitz.abs_partitionObj_sub_le`,
  `IsCostBiLipschitz.lipschitzOnWith_partitionObj`: bi-Lipschitz cost structure, integrability,
  and uniform Lipschitz regularity of expected and discrete objectives.
- `samplingErrorBound`, `discretizationErrorBound`, `partitionErrorBound`,
  `totalPerformanceError`: explicit error terms `c₁`, `c₂`, `c₃`, and `c = c₁ + c₂ + c₃`.
- `exists_euclidean_cover_card_le`, `single_point_empirical_cost_concentration`,
  `uniform_empirical_cost_concentration`, `uniform_empirical_cost_concentration_sSup`: Euclidean
  covering-number bound, single-point McDiarmid tail, and uniform empirical cost concentration.
- `abs_empiricalMean_sub_partitionObj_le`, `ae_empiricalMean_sub_partitionObj_le`,
  `uniform_partitionObj_cost_concentration`, `uniform_partitionObj_and_inclusion`,
  `uniform_partitionObj_and_multiInclusion`, `sInf_sub_le_sInf_of_subset`,
  `sInf_le_sInf_add_of_subset`, `probabilistic_optimal_value_bounds`,
  `probabilistic_optimal_value_bounds_of_robust_feasible`,
  `probabilistic_multiOptimal_value_bounds`,
  `probabilistic_multiOptimal_value_bounds_of_robust_feasible`,
  `exists_euclidean_performance_bounds_witness`: partition objective approximation, deterministic
  and probabilistic two-sided performance bounds, and 2D Euclidean non-vacuity witness.

## Source correspondence

- `root.tex`:
  - Section IV.B, Assumption 4: `IsCostBiLipschitz`,
    `isCostBiLipschitz_piLp_iff`, `IsCostBiLipschitz.integrable`,
    `IsCostBiLipschitz.abs_partitionObj_sub_le`.
  - Section IV.B & Appendix C, Lemma 3 (`\label{lemma:uniform_concentration}`, `\eqref{eq:c1,c2}`):
    `samplingErrorBound`, `discretizationErrorBound`, `exists_euclidean_cover_card_le`,
    `single_point_empirical_cost_concentration`, `uniform_empirical_cost_concentration`.
  - Section IV.B, Theorem 2 (`\label{th:optimal_values}`, `\eqref{proof:optimal_values:bound}`,
    `\eqref{proof:optimal_values:inclusion}`): `partitionErrorBound`, `totalPerformanceError`,
    `abs_empiricalMean_sub_partitionObj_le`, `uniform_partitionObj_cost_concentration`,
    `uniform_partitionObj_and_inclusion`, `probabilistic_optimal_value_bounds`,
    `probabilistic_optimal_value_bounds_of_robust_feasible`,
    `probabilistic_multiOptimal_value_bounds`,
    `probabilistic_multiOptimal_value_bounds_of_robust_feasible`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_20927

/-! ### 1. Bi-Lipschitz cost structure, integrability, and Lipschitz propagation -/

section CostBiLipschitz

/-- Bi-Lipschitz continuity of `J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ` on `𝒳 × D`:
for fixed `x ∈ 𝒳`, `θ ↦ J x θ` is `L_θ`-Lipschitz on `D` with respect to `dist`, and for fixed
`θ ∈ D`, `x ↦ J x θ` is `L_x`-Lipschitz on `𝒳` with respect to the Euclidean `2`-norm, with
strictly positive constants `L_x, L_θ > 0`. -/
structure IsCostBiLipschitz {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (D : Set Y)
    (J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ) (L_x L_θ : ℝ) : Prop where
  pos_Lx : 0 < L_x
  pos_Ltheta : 0 < L_θ
  lip_theta : ∀ x ∈ 𝒳, ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, |J x θ₁ - J x θ₂| ≤ L_θ * dist θ₁ θ₂
  lip_x : ∀ θ ∈ D, ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, |J x₁ θ - J x₂ θ| ≤ L_x * ‖x₁ - x₂‖

/-- Unfolding equivalence for `IsCostBiLipschitz`. -/
@[simp, grind =]
theorem isCostBiLipschitz_iff {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (D : Set Y)
    (J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ) (L_x L_θ : ℝ) :
    IsCostBiLipschitz 𝒳 D J L_x L_θ ↔
      0 < L_x ∧ 0 < L_θ ∧
        (∀ x ∈ 𝒳, ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, |J x θ₁ - J x θ₂| ≤ L_θ * dist θ₁ θ₂) ∧
        (∀ θ ∈ D, ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, |J x₁ θ - J x₂ θ| ≤ L_x * ‖x₁ - x₂‖) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- On `PiLp q (fun _ : Fin n_θ ↦ ℝ)` (`1 ≤ q ≤ ∞`), `dist` equals the `L^q`-norm difference. -/
theorem piLp_dist_eq_norm {n_θ : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (θ₁ θ₂ : PiLp q (fun _ : Fin n_θ ↦ ℝ)) : dist θ₁ θ₂ = ‖θ₁ - θ₂‖ :=
  dist_eq_norm θ₁ θ₂

/-- Specialization of `IsCostBiLipschitz` to `PiLp q (fun _ : Fin n_θ ↦ ℝ)` for `q ∈ [1, ∞]`. -/
theorem isCostBiLipschitz_piLp_iff {n_x n_θ : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ)))
    (J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ) (L_x L_θ : ℝ) :
    IsCostBiLipschitz 𝒳 D J L_x L_θ ↔
      0 < L_x ∧ 0 < L_θ ∧
        (∀ x ∈ 𝒳, ∀ θ₁ ∈ D, ∀ θ₂ ∈ D, |J x θ₁ - J x θ₂| ≤ L_θ * ‖θ₁ - θ₂‖) ∧
        (∀ θ ∈ D, ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, |J x₁ θ - J x₂ θ| ≤ L_x * ‖x₁ - x₂‖) := by
  simp only [isCostBiLipschitz_iff, dist_eq_norm]

namespace IsCostBiLipschitz

/-- A set `D` with `P Dᶜ = 0` under a probability measure `P` is nonempty. -/
theorem nonempty_domain_of_measure_compl_zero {Y : Type*} [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {D : Set Y} (hPD : P Dᶜ = 0) : D.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Set.compl_empty, measure_univ] at hPD
  exact one_ne_zero hPD

private lemma ae_mem_of_compl_zero {Y : Type*} [MeasurableSpace Y] {P : Measure Y} {D : Set Y}
    (hPD : P Dᶜ = 0) : ∀ᵐ θ ∂P, θ ∈ D :=
  ae_iff.mpr (by change P Dᶜ = 0; exact hPD)

/-- Pointwise bound `|J x θ| ≤ |J x θ₀| + L_θ * diam D` on a bounded domain `D`. -/
theorem abs_le_of_mem {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y} {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ}
    {L_x L_θ : ℝ} (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hD_bdd : Bornology.IsBounded D)
    {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳) {θ₀ θ : Y} (hθ₀ : θ₀ ∈ D) (hθ : θ ∈ D) :
    |J x θ| ≤ |J x θ₀| + L_θ * Metric.diam D := by
  have h1 : |J x θ - J x θ₀| ≤ L_θ * Metric.diam D :=
    (hJlip.lip_theta x hx θ hθ θ₀ hθ₀).trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD_bdd hθ hθ₀) hJlip.pos_Ltheta.le)
  have htri : |J x θ| ≤ |J x θ - J x θ₀| + |J x θ₀| := by
    simpa [sub_add_cancel] using abs_add_le (J x θ - J x θ₀) (J x θ₀)
  linarith

/-- Joint magnitude bound on `𝒳 × D` when both `𝒳` and `D` are bounded. -/
theorem abs_le_diam {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y} {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ}
    {L_x L_θ : ℝ} (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ)
    (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {x₀ x : EuclideanSpace ℝ (Fin n_x)} (hx₀ : x₀ ∈ 𝒳) (hx : x ∈ 𝒳)
    {θ₀ θ : Y} (hθ₀ : θ₀ ∈ D) (hθ : θ ∈ D) :
    |J x θ| ≤ |J x₀ θ₀| + L_x * Metric.diam 𝒳 + L_θ * Metric.diam D := by
  have hx_bd : |J x θ - J x₀ θ| ≤ L_x * Metric.diam 𝒳 := by
    refine (hJlip.lip_x θ hθ x hx x₀ hx₀).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem h𝒳_bdd hx hx₀) hJlip.pos_Lx.le
  have hθ_bd : |J x₀ θ - J x₀ θ₀| ≤ L_θ * Metric.diam D :=
    (hJlip.lip_theta x₀ hx₀ θ hθ θ₀ hθ₀).trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD_bdd hθ hθ₀) hJlip.pos_Ltheta.le)
  have h1 : |J x θ| ≤ |J x θ - J x₀ θ| + |J x₀ θ| := by
    simpa [sub_add_cancel] using abs_add_le (J x θ - J x₀ θ) (J x₀ θ)
  have h2 : |J x₀ θ| ≤ |J x₀ θ - J x₀ θ₀| + |J x₀ θ₀| := by
    simpa [sub_add_cancel] using abs_add_le (J x₀ θ - J x₀ θ₀) (J x₀ θ₀)
  linarith

/-- Under a bi-Lipschitz cost on a bounded full-measure domain `D`, `J x` is `P`-integrable for
every `x ∈ 𝒳` satisfying `AEStronglyMeasurable (J x) P`. -/
theorem integrable {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hD_bdd : Bornology.IsBounded D)
    (hPD : P Dᶜ = 0) {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳)
    (hJmeas : AEStronglyMeasurable (J x) P) : Integrable (J x) P := by
  obtain ⟨θ₀, hθ₀⟩ := nonempty_domain_of_measure_compl_zero hPD
  refine (integrable_const (|J x θ₀| + L_θ * Metric.diam D)).mono' hJmeas ?_
  refine (ae_mem_of_compl_zero hPD).mono fun θ hθ ↦ ?_
  simpa only [Real.norm_eq_abs] using hJlip.abs_le_of_mem hD_bdd hx hθ₀ hθ

/-- Variant of `IsCostBiLipschitz.integrable` taking `Measurable (J x)`. -/
theorem integrable_of_measurable {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    {P : Measure Y} [IsProbabilityMeasure P] {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hD_bdd : Bornology.IsBounded D)
    (hPD : P Dᶜ = 0) {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳) (hJmeas : Measurable (J x)) :
    Integrable (J x) P :=
  hJlip.integrable hD_bdd hPD hx hJmeas.aestronglyMeasurable

/-- The expected cost `x ↦ chanceExpectedCost P J x` is `L_x`-Lipschitz on `𝒳`. -/
theorem abs_chanceExpectedCost_sub_le {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hD_bdd : Bornology.IsBounded D)
    (hPD : P Dᶜ = 0) (hJmeas : ∀ x ∈ 𝒳, AEStronglyMeasurable (J x) P)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n_x)} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳) :
    |chanceExpectedCost P J x₁ - chanceExpectedCost P J x₂| ≤ L_x * ‖x₁ - x₂‖ := by
  have hint₁ := hJlip.integrable hD_bdd hPD hx₁ (hJmeas x₁ hx₁)
  have hint₂ := hJlip.integrable hD_bdd hPD hx₂ (hJmeas x₂ hx₂)
  rw [chanceExpectedCost_def, chanceExpectedCost_def, ← integral_sub hint₁ hint₂]
  have hle : ∀ᵐ θ ∂P, ‖J x₁ θ - J x₂ θ‖ ≤ L_x * ‖x₁ - x₂‖ :=
    (ae_mem_of_compl_zero hPD).mono fun θ hθ ↦ by
      simpa only [Real.norm_eq_abs] using hJlip.lip_x θ hθ x₁ hx₁ x₂ hx₂
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hle

/-- `chanceExpectedCost P J` is `L_x.toNNReal`-Lipschitz on `𝒳`. -/
theorem lipschitzOnWith_chanceExpectedCost {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hD_bdd : Bornology.IsBounded D)
    (hPD : P Dᶜ = 0) (hJmeas : ∀ x ∈ 𝒳, AEStronglyMeasurable (J x) P) :
    LipschitzOnWith L_x.toNNReal (chanceExpectedCost P J) 𝒳 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x₁ hx₁ x₂ hx₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_x hJlip.pos_Lx.le]
  exact hJlip.abs_chanceExpectedCost_sub_le P hD_bdd hPD hJmeas hx₁ hx₂

/-- The empirical average cost `x ↦ (N : ℝ)⁻¹ * ∑ i, J x (θs i)` is `L_x`-Lipschitz on `𝒳`
whenever `∀ i, θs i ∈ D`. -/
theorem abs_empiricalMean_sub_le {N n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) {θs : Fin N → Y} (hθs : ∀ i : Fin N, θs i ∈ D)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n_x)} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, J x₁ (θs i) - (N : ℝ)⁻¹ * ∑ i : Fin N, J x₂ (θs i)| ≤
      L_x * ‖x₁ - x₂‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      sub_self, abs_zero]
    exact mul_nonneg hJlip.pos_Lx.le (norm_nonneg _)
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, (J x₁ (θs i) - J x₂ (θs i))|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |J x₁ (θs i) - J x₂ (θs i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (L_x * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            hJlip.lip_x (θs i) (hθs i) x₁ hx₁ x₂ hx₂) (by positivity)
      _ = L_x * ‖x₁ - x₂‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- The discrete partition objective `partitionObj hp htheta J` is `L_x`-Lipschitz on `𝒳` for any
nonnegative weights `hp` summing to `1` and any representatives `htheta j ∈ D`. -/
theorem abs_partitionObj_sub_le {K n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) {hp : Fin K → ℝ} (hhp_nonneg : ∀ j, 0 ≤ hp j)
    (hhp_sum : ∑ j : Fin K, hp j = 1) {htheta : Fin K → Y} (hhtheta : ∀ j : Fin K, htheta j ∈ D)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n_x)} (hx₁ : x₁ ∈ 𝒳) (hx₂ : x₂ ∈ 𝒳) :
    |partitionObj hp htheta J x₁ - partitionObj hp htheta J x₂| ≤ L_x * ‖x₁ - x₂‖ := by
  simp only [partitionObj_def, ← Finset.sum_sub_distrib]
  have hrewrite :
      (∑ j : Fin K, (hp j * J x₁ (htheta j) - hp j * J x₂ (htheta j))) =
        ∑ j : Fin K, hp j * (J x₁ (htheta j) - J x₂ (htheta j)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrewrite]
  calc |∑ j : Fin K, hp j * (J x₁ (htheta j) - J x₂ (htheta j))|
      ≤ ∑ j : Fin K, |hp j * (J x₁ (htheta j) - J x₂ (htheta j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, hp j * |J x₁ (htheta j) - J x₂ (htheta j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hhp_nonneg j)]
    _ ≤ ∑ j : Fin K, hp j * (L_x * ‖x₁ - x₂‖) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hJlip.lip_x (htheta j) (hhtheta j) x₁ hx₁ x₂ hx₂)
            (hhp_nonneg j)
    _ = L_x * ‖x₁ - x₂‖ := by rw [← Finset.sum_mul, hhp_sum, one_mul]

/-- `partitionObj hp htheta J` is `L_x.toNNReal`-Lipschitz on `𝒳`. -/
theorem lipschitzOnWith_partitionObj {K n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) {hp : Fin K → ℝ} (hhp_nonneg : ∀ j, 0 ≤ hp j)
    (hhp_sum : ∑ j : Fin K, hp j = 1) {htheta : Fin K → Y} (hhtheta : ∀ j : Fin K, htheta j ∈ D) :
    LipschitzOnWith L_x.toNNReal (partitionObj hp htheta J) 𝒳 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x₁ hx₁ x₂ hx₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_x hJlip.pos_Lx.le]
  exact hJlip.abs_partitionObj_sub_le hhp_nonneg hhp_sum hhtheta hx₁ hx₂

/-- The image `chanceExpectedCost P J '' F` is bounded below whenever `F ⊆ 𝒳` and `𝒳, D` are
bounded. -/
theorem bddBelow_chanceExpectedCost {n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 F : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0) (hF_sub : F ⊆ 𝒳) :
    BddBelow (chanceExpectedCost P J '' F) := by
  by_cases h𝒳_ne : 𝒳.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝒳_ne
    obtain ⟨θ₀, hθ₀⟩ := nonempty_domain_of_measure_compl_zero hPD
    let M : ℝ := |J x₀ θ₀| + L_x * Metric.diam 𝒳 + L_θ * Metric.diam D
    have hM0 : 0 ≤ M := by
      have : 0 ≤ Metric.diam 𝒳 := Metric.diam_nonneg
      have : 0 ≤ Metric.diam D := Metric.diam_nonneg
      have : 0 ≤ L_x := hJlip.pos_Lx.le
      have : 0 ≤ L_θ := hJlip.pos_Ltheta.le
      positivity
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hxF, rfl⟩
    by_cases hint : Integrable (J x) P
    · have hlow : ∀ᵐ θ ∂P, -M ≤ J x θ := (ae_mem_of_compl_zero hPD).mono fun θ hθ ↦
        neg_le_of_abs_le (hJlip.abs_le_diam h𝒳_bdd hD_bdd hx₀ (hF_sub hxF) hθ₀ hθ)
      calc -M = ∫ _ : Y, -M ∂P := by simp [probReal_univ]
        _ ≤ ∫ θ, J x θ ∂P := integral_mono_ae (integrable_const _) hint hlow
        _ = chanceExpectedCost P J x := rfl
    · simp only [chanceExpectedCost_def, integral_undef hint]; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at h𝒳_ne
    rw [h𝒳_ne, Set.subset_empty_iff] at hF_sub
    simp [hF_sub]

/-- The image `partitionObj (empiricalCellProb Dcell θs) htheta J '' F` is bounded below whenever
`F ⊆ 𝒳`, `𝒳, D` are bounded, and `∀ j, htheta j ∈ D`. -/
theorem bddBelow_partitionObj {N K n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 F : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y} {Dcell : Fin K → Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hD_bdd : Bornology.IsBounded D) {htheta : Fin K → Y} (hhtheta : ∀ j : Fin K, htheta j ∈ D)
    (θs : Fin N → Y) (hF_sub : F ⊆ 𝒳) :
    BddBelow (partitionObj (empiricalCellProb Dcell θs) htheta J '' F) := by
  by_cases h𝒳_ne : 𝒳.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝒳_ne
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [partitionObj_def]⟩
    · let j₀ : Fin K := ⟨0, hK⟩
      let M : ℝ := |J x₀ (htheta j₀)| + L_x * Metric.diam 𝒳 + L_θ * Metric.diam D
      have hM0 : 0 ≤ M := by
        have : 0 ≤ Metric.diam 𝒳 := Metric.diam_nonneg
        have : 0 ≤ Metric.diam D := Metric.diam_nonneg
        have : 0 ≤ L_x := hJlip.pos_Lx.le
        have : 0 ≤ L_θ := hJlip.pos_Ltheta.le
        positivity
      refine ⟨-(K : ℝ) * M, ?_⟩
      rintro _ ⟨x, hxF, rfl⟩
      rw [partitionObj_def]
      calc -(K : ℝ) * M = ∑ _j : Fin K, (-M) := by simp [Finset.sum_const]
        _ ≤ ∑ j : Fin K, empiricalCellProb Dcell θs j * (-M) := Finset.sum_le_sum fun j _ ↦ by
            have := empiricalCellProb_le_one Dcell θs j; nlinarith
        _ ≤ ∑ j : Fin K, empiricalCellProb Dcell θs j * J x (htheta j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((abs_le.mp (hJlip.abs_le_diam h𝒳_bdd hD_bdd hx₀ (hF_sub hxF)
                (hhtheta j₀) (hhtheta j))).1) (empiricalCellProb_nonneg Dcell θs j)
  · rw [Set.not_nonempty_iff_eq_empty] at h𝒳_ne
    rw [h𝒳_ne, Set.subset_empty_iff] at hF_sub
    simp [hF_sub]

end IsCostBiLipschitz

end CostBiLipschitz

/-! ### 2. Performance error constants `c₁`, `c₂`, `c₃`, and `c` -/

section ErrorBounds

/-- Uniform sampling error term
`c₁ = sqrt ((L_θ² * D_diam² / (2 N)) * (log (1 / β) + n_x * log (3 R / r)))`. -/
def samplingErrorBound (L_θ D_diam : ℝ) (N n_x : ℕ) (β R r : ℝ) : ℝ :=
  Real.sqrt ((L_θ ^ 2 * D_diam ^ 2 / (2 * (N : ℝ))) *
    (Real.log (1 / β) + (n_x : ℝ) * Real.log (3 * R / r)))

/-- Definitional equation for `samplingErrorBound`. -/
theorem samplingErrorBound_def (L_θ D_diam : ℝ) (N n_x : ℕ) (β R r : ℝ) :
    samplingErrorBound L_θ D_diam N n_x β R r =
      Real.sqrt ((L_θ ^ 2 * D_diam ^ 2 / (2 * (N : ℝ))) *
        (Real.log (1 / β) + (n_x : ℝ) * Real.log (3 * R / r))) := rfl

/-- Nonnegativity of `samplingErrorBound`. -/
theorem samplingErrorBound_nonneg (L_θ D_diam : ℝ) (N n_x : ℕ) (β R r : ℝ) :
    0 ≤ samplingErrorBound L_θ D_diam N n_x β R r := Real.sqrt_nonneg _

/-- Squared formula for `samplingErrorBound` under `0 < N`, `0 < β ≤ 1`, and `0 < r ≤ R`. -/
theorem samplingErrorBound_sq {L_θ D_diam : ℝ} {N n_x : ℕ} (hN : 0 < N) {β R r : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr0 : 0 < r) (hrR : r ≤ R) :
    samplingErrorBound L_θ D_diam N n_x β R r ^ 2 =
      (L_θ ^ 2 * D_diam ^ 2 / (2 * (N : ℝ))) *
        (Real.log (1 / β) + (n_x : ℝ) * Real.log (3 * R / r)) := by
  rw [samplingErrorBound_def]
  refine Real.sq_sqrt (mul_nonneg (div_nonneg (by positivity) (by positivity)) ?_)
  have hlogβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg (one_le_one_div hβ0 hβ1)
  have h3Rr : (1 : ℝ) ≤ 3 * R / r := by
    have : 1 ≤ R / r := (one_le_div hr0).mpr hrR
    linarith [show 3 * R / r = 3 * (R / r) by ring]
  have hlogR : 0 ≤ Real.log (3 * R / r) := Real.log_nonneg h3Rr
  positivity

/-- Covering-net discretization error term `c₂ = 2 * L_x * r`. -/
def discretizationErrorBound (L_x r : ℝ) : ℝ := 2 * L_x * r

/-- Definitional equation for `discretizationErrorBound`. -/
theorem discretizationErrorBound_def (L_x r : ℝ) :
    discretizationErrorBound L_x r = 2 * L_x * r := rfl

/-- Nonnegativity of `discretizationErrorBound` for `0 ≤ L_x` and `0 ≤ r`. -/
theorem discretizationErrorBound_nonneg {L_x r : ℝ} (hLx : 0 ≤ L_x) (hr : 0 ≤ r) :
    0 ≤ discretizationErrorBound L_x r := by rw [discretizationErrorBound_def]; positivity

/-- Sample-dependent partition representation error term
`c₃ = N⁻¹ * ∑ j, ∑ i ∈ sampleCellIndices Dcell θs j, L_θ * dist (htheta j) (θs i)`. -/
def partitionErrorBound {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) (L_θ : ℝ) (htheta : Fin K → Y) (θs : Fin N → Y) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j, L_θ * dist (htheta j) (θs i)

/-- Definitional equation for `partitionErrorBound`. -/
theorem partitionErrorBound_def {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) (L_θ : ℝ) (htheta : Fin K → Y) (θs : Fin N → Y) :
    partitionErrorBound Dcell L_θ htheta θs =
      (N : ℝ)⁻¹ * ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j,
        L_θ * dist (htheta j) (θs i) := rfl

/-- Nonnegativity of `partitionErrorBound` for `0 ≤ L_θ`. -/
theorem partitionErrorBound_nonneg {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) {L_θ : ℝ} (hLθ : 0 ≤ L_θ) (htheta : Fin K → Y) (θs : Fin N → Y) :
    0 ≤ partitionErrorBound Dcell L_θ htheta θs :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg hLθ dist_nonneg)

/-- Norm expression for `partitionErrorBound` on `PiLp q (fun _ : Fin n_θ ↦ ℝ)` (`1 ≤ q ≤ ∞`). -/
theorem partitionErrorBound_piLp_eq {N K n_θ : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))) (L_θ : ℝ)
    (htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ)) (θs : Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) :
    partitionErrorBound Dcell L_θ htheta θs =
      (N : ℝ)⁻¹ * ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j,
        L_θ * ‖htheta j - θs i‖ := by
  simp only [partitionErrorBound_def, dist_eq_norm]

/-- Total performance error `c = c₁ + c₂ + c₃`. -/
def totalPerformanceError {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) (L_x L_θ D_diam : ℝ) (n_x : ℕ) (β R r : ℝ)
    (htheta : Fin K → Y) (θs : Fin N → Y) : ℝ :=
  samplingErrorBound L_θ D_diam N n_x β R r + discretizationErrorBound L_x r +
    partitionErrorBound Dcell L_θ htheta θs

/-- Definitional equation for `totalPerformanceError`. -/
theorem totalPerformanceError_def {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) (L_x L_θ D_diam : ℝ) (n_x : ℕ) (β R r : ℝ)
    (htheta : Fin K → Y) (θs : Fin N → Y) :
    totalPerformanceError Dcell L_x L_θ D_diam n_x β R r htheta θs =
      samplingErrorBound L_θ D_diam N n_x β R r + discretizationErrorBound L_x r +
        partitionErrorBound Dcell L_θ htheta θs := rfl

/-- Nonnegativity of `totalPerformanceError` for `0 ≤ L_x`, `0 ≤ L_θ`, and `0 ≤ r`. -/
theorem totalPerformanceError_nonneg {N K : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    (Dcell : Fin K → Set Y) {L_x L_θ : ℝ} (hLx : 0 ≤ L_x) (hLθ : 0 ≤ L_θ) (D_diam : ℝ)
    (n_x : ℕ) (β R : ℝ) {r : ℝ} (hr : 0 ≤ r) (htheta : Fin K → Y) (θs : Fin N → Y) :
    0 ≤ totalPerformanceError Dcell L_x L_θ D_diam n_x β R r htheta θs :=
  add_nonneg (add_nonneg (samplingErrorBound_nonneg _ _ _ _ _ _ _)
    (discretizationErrorBound_nonneg hLx hr)) (partitionErrorBound_nonneg Dcell hLθ htheta θs)

end ErrorBounds

/-! ### 3. Covering-number bound, single-point McDiarmid tail, and uniform cost concentration -/

section UniformConcentration

/-- **Volumetric Euclidean covering bound**: any nonempty bounded subset
`𝒳 ⊆ EuclideanSpace ℝ (Fin n_x)` with diameter `R = Metric.diam 𝒳` and scale `0 < r ≤ R` admits
an internal `r`-net `S ⊆ 𝒳` of cardinality at most `(3 * R / r) ^ n_x`. -/
theorem exists_euclidean_cover_card_le {n_x : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) {r : ℝ} (hr0 : 0 < r)
    (hrR : r ≤ Metric.diam 𝒳) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n_x)),
      (S : Set (EuclideanSpace ℝ (Fin n_x))) ⊆ 𝒳 ∧
      (∀ x ∈ 𝒳, ∃ tx ∈ S, ‖x - tx‖ ≤ r) ∧
      (S.card : ℝ) ≤ (3 * Metric.diam 𝒳 / r) ^ n_x := by
  obtain ⟨x₀, hx₀⟩ := h𝒳_ne
  set R : ℝ := Metric.diam 𝒳
  have hR0 : 0 ≤ R := Metric.diam_nonneg
  have hsub : 𝒳 ⊆ Metric.closedBall x₀ (R.toNNReal : ℝ) := fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.coe_toNNReal R hR0]
    exact Metric.dist_le_diam_of_mem h𝒳_bdd hx hx₀
  have hε_ne : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr0).ne'
  obtain ⟨S, hSX, hcover, hcard⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hε_ne hsub
  refine ⟨S, hSX, ?_, ?_⟩
  · intro x hx
    obtain ⟨tx, htxS, hdist⟩ :=
      Set.mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp hcover) hx)
    refine ⟨tx, htxS, ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal r hr0.le, dist_eq_norm] at hdist
    exact hdist
  · rw [finrank_euclideanSpace_fin, Real.coe_toNNReal R hR0, Real.coe_toNNReal r hr0.le] at hcard
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ n_x)
    have h1Rr : 1 ≤ R / r := (one_le_div hr0).mpr hrR
    linarith [show 2 * R / r = 2 * (R / r) by ring, show 3 * R / r = 3 * (R / r) by ring]

private lemma ae_all_mem_domain_pi {N : ℕ} {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] {D : Set Y} (hD_meas : MeasurableSet D) (hPD : P Dᶜ = 0) :
    Measure.pi (fun _ : Fin N ↦ P) {θs : Fin N → Y | ∀ i : Fin N, θs i ∈ D}ᶜ = 0 := by
  have hbad : Measure.pi (fun _ : Fin N ↦ P) (⋃ i : Fin N, Function.eval i ⁻¹' Dᶜ) = 0 :=
    measure_iUnion_null fun i ↦ by
      rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i).measure_preimage
        hD_meas.compl.nullMeasurableSet]
      exact hPD
  refine measure_mono_null (fun θs hθs ↦ ?_) hbad
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hθs
  obtain ⟨i, hi⟩ := hθs
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- **Single-point McDiarmid deviation bound (non-strict tail)**: for `x ∈ 𝒳` and `ε₁ ≥ 0`, the
`P^N`-probability that `|chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i, J x (θs i)| ≥ ε₁` is at most
`2 * exp (-2 * N * ε₁² / (L_θ² * (diam D)²))`. -/
theorem single_point_empirical_cost_concentration_le {N n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (hN : 0 < N) {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs | ε₁ ≤ |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε₁ ^ 2 / (L_θ ^ 2 * Metric.diam D ^ 2)) := by
  classical
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  obtain ⟨θ₀, hθ₀⟩ := IsCostBiLipschitz.nonempty_domain_of_measure_compl_zero hPD
  let Jc : Y → ℝ := fun θ ↦ if θ ∈ D then J x θ else J x θ₀
  have hJc_meas : Measurable Jc := Measurable.ite hD_meas (hJmeas x hx) measurable_const
  have hJc_bd : ∀ θ : Y, |Jc θ| ≤ |J x θ₀| + L_θ * Metric.diam D := fun θ ↦ by
    by_cases hθ : θ ∈ D
    · simp only [Jc, ite_eq_left hθ]
      exact hJlip.abs_le_of_mem hD_bdd hx hθ₀ hθ
    · simp only [Jc, ite_eq_right hθ]
      have : 0 ≤ L_θ * Metric.diam D := mul_nonneg hJlip.pos_Ltheta.le Metric.diam_nonneg
      linarith
  have hae_J : ∀ᵐ θ ∂P, Jc θ = J x θ :=
    (IsCostBiLipschitz.ae_mem_of_compl_zero hPD).mono fun θ hθ ↦ ite_eq_left hθ
  have hE_eq : chanceExpectedCost P J x = ∫ θ, Jc θ ∂P := (integral_congr_ae hae_J).symm
  let F : (Fin N → Y) → ℝ := fun θs ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Jc (θs i)
  have hF_meas : Measurable F :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hJc_meas.comp (measurable_pi_apply i))
  have hF_bd : ProbabilityTheory.HasBoundedDifferences F
      (fun _ : Fin N ↦ L_θ * Metric.diam D / (N : ℝ)) := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro i θs θs' hother
    have hsub : F θs - F θs' = (N : ℝ)⁻¹ * (Jc (θs i) - Jc (θs' i)) := by
      simp only [F, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_eq_single i (fun j _ hji ↦ by rw [hother j hji, sub_self])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    let u₁ : Y := if θs i ∈ D then θs i else θ₀
    let u₂ : Y := if θs' i ∈ D then θs' i else θ₀
    have hu₁ : u₁ ∈ D := by by_cases h : θs i ∈ D <;> simp [u₁, h, hθ₀]
    have hu₂ : u₂ ∈ D := by by_cases h : θs' i ∈ D <;> simp [u₂, h, hθ₀]
    have hJc₁ : Jc (θs i) = J x u₁ := by by_cases h : θs i ∈ D <;> simp [Jc, u₁, h]
    have hJc₂ : Jc (θs' i) = J x u₂ := by by_cases h : θs' i ∈ D <;> simp [Jc, u₂, h]
    have hosc : |Jc (θs i) - Jc (θs' i)| ≤ L_θ * Metric.diam D := by
      rw [hJc₁, hJc₂]
      exact (hJlip.lip_theta x hx u₁ hu₁ u₂ hu₂).trans
        (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD_bdd hu₁ hu₂)
          hJlip.pos_Ltheta.le)
    calc (N : ℝ)⁻¹ * |Jc (θs i) - Jc (θs' i)|
        ≤ (N : ℝ)⁻¹ * (L_θ * Metric.diam D) := mul_le_mul_of_nonneg_left hosc (by positivity)
      _ = L_θ * Metric.diam D / (N : ℝ) := by ring
  have hF_int_eq : ∫ θs, F θs ∂μN = chanceExpectedCost P J x := by
    have hcoord_int : ∀ i : Fin N, Integrable (fun θs : Fin N → Y ↦ Jc (θs i)) μN := fun i ↦
      (integrable_const _).mono' (hJc_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (ae_of_all μN fun θs ↦ by simpa only [Real.norm_eq_abs] using hJc_bd (θs i))
    have hcoord_eq : ∀ i : Fin N, ∫ θs, Jc (θs i) ∂μN = ∫ θ, Jc θ ∂P := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i
      exact (hmp.map_eq ▸ integral_map (measurable_pi_apply i).aemeasurable
        hJc_meas.aestronglyMeasurable).symm
    change ∫ θs, (N : ℝ)⁻¹ * ∑ i : Fin N, Jc (θs i) ∂μN = chanceExpectedCost P J x
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hcoord_int i]
    simp_rw [hcoord_eq]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul, hE_eq]
  let UD : Set (Fin N → Y) := {θs | ∀ i : Fin N, θs i ∈ D}
  have hUD_null : μN UDᶜ = 0 := ae_all_mem_domain_pi P hD_meas hPD
  have hsub_ev :
      {θs : Fin N → Y | ε₁ ≤ |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|} ⊆
        {θs : Fin N → Y | ε₁ ≤ |F θs - ∫ y, F y ∂μN|} ∪ UDᶜ := by
    intro θs hθs
    by_cases hD : θs ∈ UD
    · left
      have hF_eq : F θs = (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) := by
        simp only [F]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left (hD i)
      simpa only [Set.mem_ofPred_eq, hF_eq, hF_int_eq, abs_sub_comm] using hθs
    · exact Or.inr hD
  have htail := hF_bd.measureReal_abs_sub_integral_ge_le (fun _ : Fin N ↦ P) hF_meas hε₁
  have hsum_sq : (∑ _i : Fin N, (L_θ * Metric.diam D / (N : ℝ)) ^ 2) =
      L_θ ^ 2 * Metric.diam D ^ 2 / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN.ne']
  have hexp_eq :
      -2 * ε₁ ^ 2 / ∑ _i : Fin N, (L_θ * Metric.diam D / (N : ℝ)) ^ 2 =
        -2 * (N : ℝ) * ε₁ ^ 2 / (L_θ ^ 2 * Metric.diam D ^ 2) := by
    rw [hsum_sq]
    by_cases hD0 : Metric.diam D = 0
    · simp [hD0]
    · field_simp [hN.ne', hD0, hJlip.pos_Ltheta.ne']
  calc μN.real {θs | ε₁ ≤ |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|}
      ≤ μN.real ({θs | ε₁ ≤ |F θs - ∫ y, F y ∂μN|} ∪ UDᶜ) := measureReal_mono hsub_ev
    _ ≤ μN.real {θs | ε₁ ≤ |F θs - ∫ y, F y ∂μN|} + μN.real UDᶜ := measureReal_union_le _ _
    _ = μN.real {θs | ε₁ ≤ |F θs - ∫ y, F y ∂μN|} := by simp [Measure.real, hUD_null]
    _ ≤ 2 * Real.exp (-2 * (N : ℝ) * ε₁ ^ 2 / (L_θ ^ 2 * Metric.diam D ^ 2)) := by
        rwa [hexp_eq] at htail

/-- **Single-point McDiarmid deviation bound (strict tail)**: for `x ∈ 𝒳` and `ε₁ ≥ 0`, the
`P^N`-probability that `|chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i, J x (θs i)| > ε₁` is at most
`2 * exp (-2 * N * ε₁² / (L_θ² * (diam D)²))`. -/
theorem single_point_empirical_cost_concentration {N n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (hN : 0 < N) {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs | ε₁ < |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|} ≤
      2 * Real.exp (-2 * (N : ℝ) * ε₁ ^ 2 / (L_θ ^ 2 * Metric.diam D ^ 2)) := by
  have hsub :
      {θs : Fin N → Y | ε₁ < |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|} ⊆
        {θs : Fin N → Y | ε₁ ≤ |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|} :=
    fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
  exact (measureReal_mono hsub).trans
    (single_point_empirical_cost_concentration_le P hD_meas hD_bdd hPD hJlip hJmeas hN hx hε₁)

private lemma exists_measurable_good_uniform_cost_event {N n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (hN : 0 < N) {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    ∃ G : Set (Fin N → Y), MeasurableSet G ∧
      (Measure.pi (fun _ : Fin N ↦ P)).real Gᶜ ≤ 2 * β ∧
      ∀ θs ∈ G, (∀ i : Fin N, θs i ∈ D) ∧
        ∀ x ∈ 𝒳, |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)| ≤
          samplingErrorBound L_θ (Metric.diam D) N n_x β (Metric.diam 𝒳) r +
            discretizationErrorBound L_x r := by
  classical
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  let UD : Set (Fin N → Y) := {θs | ∀ i : Fin N, θs i ∈ D}
  have hUD_eq : UD = ⋂ i : Fin N, Function.eval i ⁻¹' D := by ext θs; simp [UD]
  have hUD_meas : MeasurableSet UD :=
    hUD_eq ▸ MeasurableSet.iInter fun i ↦ hD_meas.preimage (measurable_pi_apply i)
  have hUD_null : μN UDᶜ = 0 := ae_all_mem_domain_pi P hD_meas hPD
  let c₁ : ℝ := samplingErrorBound L_θ (Metric.diam D) N n_x β (Metric.diam 𝒳) r
  let c₂ : ℝ := discretizationErrorBound L_x r
  have hc₁_nonneg : 0 ≤ c₁ := samplingErrorBound_nonneg _ _ _ _ _ _ _
  have hc₂_nonneg : 0 ≤ c₂ := discretizationErrorBound_nonneg hJlip.pos_Lx.le hr0.le
  by_cases hD0 : Metric.diam D = 0
  · refine ⟨UD, hUD_meas, ?_, fun θs hθs ↦ ⟨hθs, fun x hx ↦ ?_⟩⟩
    · change (μN UDᶜ).toReal ≤ 2 * β; rw [hUD_null]; simp; linarith
    · obtain ⟨θ₀, hθ₀⟩ := IsCostBiLipschitz.nonempty_domain_of_measure_compl_zero hPD
      have hconst : ∀ θ ∈ D, J x θ = J x θ₀ := fun θ hθ ↦ by
        have hdiff := (hJlip.lip_theta x hx θ hθ θ₀ hθ₀).trans
          (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD_bdd hθ hθ₀)
            hJlip.pos_Ltheta.le)
        rw [hD0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hdiff
        exact hdiff
      have hae_const : ∀ᵐ θ ∂P, J x θ = J x θ₀ :=
        (IsCostBiLipschitz.ae_mem_of_compl_zero hPD).mono hconst
      have hE_eq : chanceExpectedCost P J x = J x θ₀ := by
        rw [chanceExpectedCost_def, integral_congr_ae hae_const]; simp [probReal_univ]
      have hemp_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) = J x θ₀ := by
        have hsum : ∑ i : Fin N, J x (θs i) = ∑ _i : Fin N, J x θ₀ :=
          Finset.sum_congr rfl fun i _ ↦ hconst (θs i) (hθs i)
        rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
      rw [hE_eq, hemp_eq, sub_self, abs_zero]
      exact add_nonneg hc₁_nonneg hc₂_nonneg
  · obtain ⟨S, hSX, hcover, hScard⟩ :=
      exists_euclidean_cover_card_le h𝒳_ne h𝒳_bdd hr0 hrR
    let Et : EuclideanSpace ℝ (Fin n_x) → Set (Fin N → Y) := fun tx ↦
      {θs | |chanceExpectedCost P J tx - (N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i)| ≤ c₁}
    have hEt_meas : ∀ tx ∈ S, MeasurableSet (Et tx) := fun tx htx ↦ by
      have hJtx : Measurable (J tx) := hJmeas tx (hSX htx)
      have hinner : Measurable (fun θs : Fin N → Y ↦
          chanceExpectedCost P J tx - (N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i)) :=
        measurable_const.sub (measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ hJtx.comp (measurable_pi_apply i)))
      exact (continuous_abs.measurable.comp hinner) measurableSet_Iic
    let G : Set (Fin N → Y) := UD ∩ ⋂ tx ∈ S, Et tx
    have hG_meas : MeasurableSet G :=
      hUD_meas.inter (Finset.measurableSet_biInter S hEt_meas)
    have hG_compl : Gᶜ = UDᶜ ∪ ⋃ tx ∈ S, (Et tx)ᶜ := by ext θs; simp [G]
    have hR_pos : 0 < Metric.diam 𝒳 := lt_of_lt_of_le hr0 hrR
    let B : ℝ := (3 * Metric.diam 𝒳 / r) ^ n_x
    have h3Rr_pos : 0 < 3 * Metric.diam 𝒳 / r := by positivity
    have hB_pos : 0 < B := pow_pos h3Rr_pos n_x
    have htail_pt : ∀ tx ∈ S, μN.real (Et tx)ᶜ ≤ 2 * (β / B) := fun tx htx ↦ by
      have hset : (Et tx)ᶜ =
          {θs | c₁ < |chanceExpectedCost P J tx - (N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i)|} := by
        ext θs; simp [Et]
      rw [hset]
      refine (single_point_empirical_cost_concentration P hD_meas hD_bdd hPD hJlip hJmeas
        hN (hSX htx) hc₁_nonneg).trans_eq ?_
      have hc₁_sq : c₁ ^ 2 = (L_θ ^ 2 * Metric.diam D ^ 2 / (2 * (N : ℝ))) *
          (Real.log (1 / β) + (n_x : ℝ) * Real.log (3 * Metric.diam 𝒳 / r)) :=
        samplingErrorBound_sq hN hβ0 hβ1 hr0 hrR
      have hexp_arg : -2 * (N : ℝ) * c₁ ^ 2 / (L_θ ^ 2 * Metric.diam D ^ 2) =
          -(Real.log (1 / β) + (n_x : ℝ) * Real.log (3 * Metric.diam 𝒳 / r)) := by
        rw [hc₁_sq]; field_simp [hN.ne', hJlip.pos_Ltheta.ne', hD0]
      rw [hexp_arg, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log h3Rr_pos]
      change 2 * ((1 / β)⁻¹ * B⁻¹) = 2 * (β / B)
      rw [one_div, inv_inv, div_eq_mul_inv]
    have hGc_le : μN.real Gᶜ ≤ 2 * β := calc
      μN.real Gᶜ = μN.real (UDᶜ ∪ ⋃ tx ∈ S, (Et tx)ᶜ) := by rw [hG_compl]
        _ ≤ μN.real UDᶜ + μN.real (⋃ tx ∈ S, (Et tx)ᶜ) := measureReal_union_le _ _
        _ = μN.real (⋃ tx ∈ S, (Et tx)ᶜ) := by change (μN UDᶜ).toReal + _ = _; rw [hUD_null]; simp
        _ ≤ ∑ tx ∈ S, μN.real (Et tx)ᶜ := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _tx ∈ S, 2 * (β / B) := Finset.sum_le_sum htail_pt
        _ = (S.card : ℝ) * (2 * (β / B)) := by simp [Finset.sum_const]
        _ ≤ B * (2 * (β / B)) := mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = 2 * β := by field_simp [hB_pos.ne']
    refine ⟨G, hG_meas, hGc_le, fun θs hθs ↦ ⟨hθs.1, fun x hx ↦ ?_⟩⟩
    obtain ⟨tx, htxS, hdist⟩ := hcover x hx
    have htx_in : tx ∈ 𝒳 := hSX htxS
    have h1 := (hJlip.abs_chanceExpectedCost_sub_le P hD_bdd hPD
      (fun y hy ↦ (hJmeas y hy).aestronglyMeasurable) hx htx_in).trans
      (mul_le_mul_of_nonneg_left hdist hJlip.pos_Lx.le)
    have h2 : |chanceExpectedCost P J tx - (N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i)| ≤ c₁ := by
      simpa only [Et, Set.mem_ofPred_eq] using Set.mem_iInter₂.mp hθs.2 tx htxS
    have h3 := (hJlip.abs_empiricalMean_sub_le hθs.1 htx_in hx).trans
      (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hdist) hJlip.pos_Lx.le)
    have htri₁ := abs_sub_le (chanceExpectedCost P J x) (chanceExpectedCost P J tx)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i))
    have htri₂ := abs_sub_le (chanceExpectedCost P J x) ((N : ℝ)⁻¹ * ∑ i : Fin N, J tx (θs i))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i))
    have hsum_c : L_x * r + c₁ + L_x * r = c₁ + c₂ := by
      simp only [c₂, discretizationErrorBound]; ring
    linarith

/-- **Uniform empirical cost concentration**: under bi-Lipschitz cost on bounded `𝒳, D` with
`P Dᶜ = 0` and `0 < r ≤ Metric.diam 𝒳`, the uniform empirical deviation over all `x ∈ 𝒳` is at
most `samplingErrorBound + discretizationErrorBound` with `P^N`-probability at least `1 - 2 * β`. -/
theorem uniform_empirical_cost_concentration {N n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (hN : 0 < N) {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 2 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | ∀ x ∈ 𝒳, |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)| ≤
        samplingErrorBound L_θ (Metric.diam D) N n_x β (Metric.diam 𝒳) r +
          discretizationErrorBound L_x r} := by
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  obtain ⟨G, _, hGc_le, hG_good⟩ :=
    exists_measurable_good_uniform_cost_event P h𝒳_ne h𝒳_bdd hD_meas hD_bdd hPD hJlip hJmeas
      hN hβ0 hβ1 hr0 hrR
  have huniv : (1 : ℝ) ≤ μN.real G + μN.real Gᶜ := by
    rw [← probReal_univ (μ := μN), ← Set.union_compl_self G]
    exact measureReal_union_le G Gᶜ
  exact (by linarith : 1 - 2 * β ≤ μN.real G).trans
    (measureReal_mono fun θs hθs ↦ (hG_good θs hθs).2)

/-- Supremum (`sSup`) formulation of `uniform_empirical_cost_concentration`. -/
theorem uniform_empirical_cost_concentration_sSup {N n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    (hD_meas : MeasurableSet D) (hD_bdd : Bornology.IsBounded D) (hPD : P Dᶜ = 0)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (hN : 0 < N) {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 2 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | sSup ((fun x ↦
          |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)|) '' 𝒳) ≤
        samplingErrorBound L_θ (Metric.diam D) N n_x β (Metric.diam 𝒳) r +
          discretizationErrorBound L_x r} :=
  (uniform_empirical_cost_concentration P h𝒳_ne h𝒳_bdd hD_meas hD_bdd hPD hJlip hJmeas
    hN hβ0 hβ1 hr0 hrR).trans <| measureReal_mono fun _ hθs ↦
      csSup_le (h𝒳_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hθs x hx)

end UniformConcentration

/-! ### 4. Partition objective approximation and optimal-value performance bounds -/

section OptimalValueBounds

/-- Deterministic partition discretization bound: whenever `∑ i, J x (θs i)` decomposes over
`sampleCellIndices Dcell θs j`, `∀ j, Dcell j ⊆ D`, and `∀ j, htheta j ∈ D`, replacing samples by
cell representatives shifts the empirical cost by at most `partitionErrorBound`. -/
theorem abs_empiricalMean_sub_partitionObj_le {N K n_x : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {D : Set Y} {Dcell : Fin K → Set Y}
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hcell_sub : ∀ j : Fin K, Dcell j ⊆ D)
    {htheta : Fin K → Y} (hhtheta : ∀ j : Fin K, htheta j ∈ D) {θs : Fin N → Y}
    {x : EuclideanSpace ℝ (Fin n_x)} (hx : x ∈ 𝒳)
    (hsum : ∑ i : Fin N, J x (θs i) =
      ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j, J x (θs i)) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) -
        partitionObj (empiricalCellProb Dcell θs) htheta J x| ≤
      partitionErrorBound Dcell L_θ htheta θs := by
  have hpart_eq : partitionObj (empiricalCellProb Dcell θs) htheta J x =
      (N : ℝ)⁻¹ * ∑ j : Fin K, ∑ _i ∈ sampleCellIndices Dcell θs j, J x (htheta j) := by
    simp only [partitionObj_def, empiricalCellProb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum, hpart_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    ← Finset.sum_sub_distrib, partitionErrorBound_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∑ j : Fin K,
          (∑ i ∈ sampleCellIndices Dcell θs j, J x (θs i) -
            ∑ _i ∈ sampleCellIndices Dcell θs j, J x (htheta j))|
      ≤ ∑ j : Fin K,
          |∑ i ∈ sampleCellIndices Dcell θs j, J x (θs i) -
            ∑ _i ∈ sampleCellIndices Dcell θs j, J x (htheta j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, |∑ i ∈ sampleCellIndices Dcell θs j, (J x (θs i) - J x (htheta j))| :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j, |J x (θs i) - J x (htheta j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, ∑ i ∈ sampleCellIndices Dcell θs j, L_θ * dist (htheta j) (θs i) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i hi ↦ by
          have hθi : θs i ∈ D := hcell_sub j ((mem_sampleCellIndices_iff Dcell θs j i).mp hi)
          rw [dist_comm]
          exact hJlip.lip_theta x hx (θs i) hθi (htheta j) (hhtheta j)

/-- Almost surely under `Measure.pi (fun _ : Fin N ↦ P)`, the uniform partition discretization
error across `𝒳` is bounded by `partitionErrorBound`. -/
theorem ae_empiricalMean_sub_partitionObj_le {N K n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D) :
    ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P), ∀ x ∈ 𝒳,
      |(N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) -
          partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
        partitionErrorBound Dcell L_θ (htheta θs) θs := by
  filter_upwards [hpart.ae_sum_sampleCellIndices (N := N)] with θs hsum x hx
  exact abs_empiricalMean_sub_partitionObj_le hJlip hpart.cell_subset (hhtheta θs) hx
    (hsum (fun i ↦ J x (θs i)))

/-- **Uniform expected-to-partition cost concentration**: with probability at least `1 - 2 * β`,
`partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x` approximates `chanceExpectedCost P J x`
uniformly on `𝒳` within `totalPerformanceError`. -/
theorem uniform_partitionObj_cost_concentration {N K n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (hN : 0 < N) {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 2 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs | ∀ x ∈ 𝒳,
        |chanceExpectedCost P J x -
            partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs} := by
  classical
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  let E₁ : Set (Fin N → Y) := {θs | ∀ x ∈ 𝒳,
    |chanceExpectedCost P J x - (N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i)| ≤
      samplingErrorBound L_θ (Metric.diam D) N n_x β (Metric.diam 𝒳) r +
        discretizationErrorBound L_x r}
  let E_ae : Set (Fin N → Y) := {θs | ∀ x ∈ 𝒳,
    |(N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) -
        partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
      partitionErrorBound Dcell L_θ (htheta θs) θs}
  have hE₁ := uniform_empirical_cost_concentration P h𝒳_ne h𝒳_bdd hpart.measurableSet_overapprox
    hD_bdd hpart.measure_compl_overapprox hJlip hJmeas hN hβ0 hβ1 hr0 hrR
  have hE_ae_null : μN E_aeᶜ = 0 :=
    ae_iff.mp (ae_empiricalMean_sub_partitionObj_le P hpart hJlip htheta hhtheta)
  have hE₁_sub : E₁ ⊆ (E₁ ∩ E_ae) ∪ E_aeᶜ := fun θs hθs ↦
    if h : θs ∈ E_ae then Or.inl ⟨hθs, h⟩ else Or.inr h
  have hgood_sub : E₁ ∩ E_ae ⊆ {θs | ∀ x ∈ 𝒳,
      |chanceExpectedCost P J x -
          partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
        totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs} := fun θs ⟨h₁, h₂⟩ x hx ↦ by
    rw [totalPerformanceError_def]
    linarith [h₁ x hx, h₂ x hx, abs_sub_le (chanceExpectedCost P J x)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i))
      (partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x)]
  calc 1 - 2 * β ≤ μN.real E₁ := hE₁
    _ ≤ μN.real ((E₁ ∩ E_ae) ∪ E_aeᶜ) := measureReal_mono hE₁_sub
    _ ≤ μN.real (E₁ ∩ E_ae) + μN.real E_aeᶜ := measureReal_union_le _ _
    _ = μN.real (E₁ ∩ E_ae) := by simp [Measure.real, hE_ae_null]
    _ ≤ μN.real _ := measureReal_mono hgood_sub

private lemma exists_good_cost_prob_and_sum_event {N K n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    ∃ Good : Set (Fin N → Y),
      1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real Good ∧
      ∀ θs ∈ Good,
        (∀ x ∈ 𝒳, |chanceExpectedCost P J x -
            partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs) ∧
        maxSubsetProbError P Dcell θs ≤ δ ∧
        ∑ j : Fin K, empiricalCellProb Dcell θs j = 1 := by
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  have hN : 0 < N := hsample.pos_samples hpart.pos_cells hδ0 hβ0 hβ1
  obtain ⟨Gc, _, hGc_compl, hGc_good⟩ :=
    exists_measurable_good_uniform_cost_event P h𝒳_ne h𝒳_bdd hpart.measurableSet_overapprox hD_bdd
      hpart.measure_compl_overapprox hJlip hJmeas hN hβ0 hβ1 hr0 hrR
  let Gp : Set (Fin N → Y) := {θs | maxSubsetProbError P Dcell θs ≤ δ}
  have hGp_eq : Gp = ⋂ J : Finset (Fin K), {θs : Fin N → Y |
      |∑ j ∈ J, (P.real (Dcell j) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Dcell j).indicator (1 : Y → ℝ) (θs i))| ≤ δ} := by
    ext θs
    simp only [Gp, Set.mem_ofPred_eq, maxSubsetProbError_le_iff, Set.mem_iInter,
      empiricalCellProb_eq_sum_indicator]
  have hGp_meas : MeasurableSet Gp := hGp_eq ▸ MeasurableSet.iInter fun J ↦ by
    have hfn : Measurable (fun θs : Fin N → Y ↦ ∑ j ∈ J, (P.real (Dcell j) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Dcell j).indicator (1 : Y → ℝ) (θs i))) :=
      Finset.measurable_sum J fun j _ ↦ measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator (hpart.cell_measurable j)).comp (measurable_pi_apply i)))
    exact (continuous_abs.measurable.comp hfn) measurableSet_Iic
  have hGp_compl : μN.real Gpᶜ ≤ β := by
    have hprob := uniform_subset_prob_concentration P hpart hδ0 hβ0 hβ1 hsample
    have hcompl : μN.real Gp + μN.real Gpᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hGp_meas, probReal_univ]
    linarith
  let E_ae : Set (Fin N → Y) := {θs | ∀ x ∈ 𝒳,
    |(N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i) -
        partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
      partitionErrorBound Dcell L_θ (htheta θs) θs}
  have hE_ae_null : μN E_aeᶜ = 0 :=
    ae_iff.mp (ae_empiricalMean_sub_partitionObj_le P hpart hJlip htheta hhtheta)
  let E_sum : Set (Fin N → Y) := {θs | ∑ j : Fin K, empiricalCellProb Dcell θs j = 1}
  have hE_sum_null : μN E_sumᶜ = 0 := ae_iff.mp (hpart.ae_sum_empiricalCellProb hN)
  let Good : Set (Fin N → Y) := Gc ∩ Gp ∩ E_ae ∩ E_sum
  have hGood_compl : μN.real Goodᶜ ≤ 3 * β := by
    have hceq : Goodᶜ = Gcᶜ ∪ Gpᶜ ∪ E_aeᶜ ∪ E_sumᶜ := by
      ext θs; simp only [Good, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
    calc μN.real Goodᶜ
        = μN.real (Gcᶜ ∪ Gpᶜ ∪ E_aeᶜ ∪ E_sumᶜ) := by rw [hceq]
      _ ≤ μN.real (Gcᶜ ∪ Gpᶜ ∪ E_aeᶜ) + μN.real E_sumᶜ := measureReal_union_le _ _
      _ ≤ (μN.real (Gcᶜ ∪ Gpᶜ) + μN.real E_aeᶜ) + μN.real E_sumᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ ((μN.real Gcᶜ + μN.real Gpᶜ) + μN.real E_aeᶜ) + μN.real E_sumᶜ :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ = μN.real Gcᶜ + μN.real Gpᶜ := by simp [Measure.real, hE_ae_null, hE_sum_null]
      _ ≤ 2 * β + β := add_le_add hGc_compl hGp_compl
      _ = 3 * β := by ring
  have huniv : (1 : ℝ) ≤ μN.real Good + μN.real Goodᶜ := by
    rw [← probReal_univ (μ := μN), ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  refine ⟨Good, by linarith, fun θs ⟨⟨⟨hgc, hgp⟩, hae⟩, hsum⟩ ↦ ⟨fun x hx ↦ ?_, hgp, hsum⟩⟩
  rw [totalPerformanceError_def]
  linarith [(hGc_good θs hgc).2 x hx, hae x hx, abs_sub_le (chanceExpectedCost P J x)
    ((N : ℝ)⁻¹ * ∑ i : Fin N, J x (θs i))
    (partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x)]

/-- **Joint uniform objective approximation and feasible-set sandwich inclusion** (scalar-branch
form) with probability at least `1 - 3 * β`. -/
theorem uniform_partitionObj_and_inclusion {N K Z n_x : ℕ} [NeZero Z] {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γ : (Fin N → Y) → Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        (∀ x ∈ 𝒳, |chanceExpectedCost P J x -
            partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs) ∧
        partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) ⊆
          chanceFeasibleSet P 𝒳 (minConstraint g) ε ∧
        chanceFeasibleSet P 𝒳 (minConstraint g) ε ⊆
          relaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) g (γ θs) (ε + δ)} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_cost_prob_and_sum_event P 𝒳 hpart h𝒳_ne
    h𝒳_bdd hD_bdd hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  refine hGood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  obtain ⟨hbound, herr, _⟩ := hGood θs hθs
  exact ⟨hbound,
    partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
      P 𝒳 hpart g ε δ herr,
    chanceFeasibleSet_subset_relaxedFeasibleSet_of_maxSubsetProbError_le
      P 𝒳 hpart g (hγ θs) ε δ herr⟩

/-- **Joint uniform objective approximation and feasible-set sandwich inclusion** (multidimensional
constraint form) with probability at least `1 - 3 * β`. -/
theorem uniform_partitionObj_and_multiInclusion {N K Z n_x : ℕ} [NeZero Z] {L : Fin Z → ℕ}
    [∀ h, NeZero (L h)] {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (gm : ∀ h : Fin Z, Fin (L h) → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γm : (Fin N → Y) → ∀ (_ : Fin K) (h : Fin Z), Fin (L h) →
      EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsMultiRelaxationBound 𝒳 Dcell gm (htheta θs) (γm θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        (∀ x ∈ 𝒳, |chanceExpectedCost P J x -
            partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs) ∧
        partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
            (fun h ↦ maxConstraint (gm h)) (ε - δ) ⊆
          chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε ∧
        chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε ⊆
          multiRelaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) gm (γm θs)
            (ε + δ)} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_cost_prob_and_sum_event P 𝒳 hpart h𝒳_ne
    h𝒳_bdd hD_bdd hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  refine hGood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  obtain ⟨hbound, herr, _⟩ := hGood θs hθs
  exact ⟨hbound,
    partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
      P 𝒳 hpart (fun h ↦ maxConstraint (gm h)) ε δ herr,
    chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
      P 𝒳 hpart gm (hγ θs) ε δ herr⟩

/-- Deterministic lower bound on infima under feasible-set inclusion and uniform objective
proximity. -/
theorem sInf_sub_le_sInf_of_subset {X : Type*} {𝒳 F_CP F_RP : Set X} {f_CP f_PP : X → ℝ} {c : ℝ}
    (hsub : F_CP ⊆ F_RP) (hRP_sub : F_RP ⊆ 𝒳)
    (hCP_ne : F_CP.Nonempty) (hbdd_RP : BddBelow (f_PP '' F_RP))
    (hbound : ∀ x ∈ 𝒳, |f_CP x - f_PP x| ≤ c) :
    sInf (f_PP '' F_RP) - c ≤ sInf (f_CP '' F_CP) := by
  refine le_csInf (hCP_ne.image _) ?_
  rintro _ ⟨x, hxCP, rfl⟩
  have hxRP : x ∈ F_RP := hsub hxCP
  have hle_inf : sInf (f_PP '' F_RP) ≤ f_PP x := csInf_le hbdd_RP ⟨x, hxRP, rfl⟩
  have hdiff := (abs_le.mp (hbound x (hRP_sub hxRP))).1
  linarith

/-- Deterministic upper bound on infima under feasible-set inclusion and uniform objective
proximity. -/
theorem sInf_le_sInf_add_of_subset {X : Type*} {𝒳 F_PP F_CP : Set X} {f_CP f_PP : X → ℝ} {c : ℝ}
    (hsub : F_PP ⊆ F_CP) (hCP_sub : F_CP ⊆ 𝒳)
    (hPP_ne : F_PP.Nonempty) (hbdd_CP : BddBelow (f_CP '' F_CP))
    (hbound : ∀ x ∈ 𝒳, |f_CP x - f_PP x| ≤ c) :
    sInf (f_CP '' F_CP) ≤ sInf (f_PP '' F_PP) + c := by
  have hle : sInf (f_CP '' F_CP) - c ≤ sInf (f_PP '' F_PP) := by
    refine le_csInf (hPP_ne.image _) ?_
    rintro _ ⟨x, hxPP, rfl⟩
    have hxCP : x ∈ F_CP := hsub hxPP
    have hle_inf : sInf (f_CP '' F_CP) ≤ f_CP x := csInf_le hbdd_CP ⟨x, hxCP, rfl⟩
    have hdiff := (abs_le.mp (hbound x (hCP_sub hxCP))).2
    linarith
  linarith

/-- Combined deterministic sandwich inequality for optimal values under `F_PP ⊆ F_CP ⊆ F_RP ⊆ 𝒳`
and uniform objective closeness `∀ x ∈ 𝒳, |f_CP x - f_PP x| ≤ c`. -/
theorem optVal_sandwich_of_subset {X : Type*} {𝒳 F_PP F_CP F_RP : Set X} {f_CP f_PP : X → ℝ}
    {c : ℝ} (hPP_CP : F_PP ⊆ F_CP) (hCP_RP : F_CP ⊆ F_RP) (hRP_sub : F_RP ⊆ 𝒳)
    (hbdd_CP : BddBelow (f_CP '' F_CP)) (hbdd_RP : BddBelow (f_PP '' F_RP))
    (hbound : ∀ x ∈ 𝒳, |f_CP x - f_PP x| ≤ c) :
    (F_CP.Nonempty → sInf (f_PP '' F_RP) - c ≤ sInf (f_CP '' F_CP)) ∧
      (F_PP.Nonempty → sInf (f_CP '' F_CP) ≤ sInf (f_PP '' F_PP) + c) :=
  ⟨fun hne ↦ sInf_sub_le_sInf_of_subset hCP_RP hRP_sub hne hbdd_RP hbound,
   fun hne ↦ sInf_le_sInf_add_of_subset hPP_CP (hCP_RP.trans hRP_sub) hne hbdd_CP hbound⟩

/-- **Probabilistic two-sided optimal-value performance bounds**: with probability at least
`1 - 3 * β`, `chanceOptVal` is bracketed by `relaxedOptVal - c` (when `chanceFeasibleSet` is
nonempty) and `partitionOptVal + c` (when `partitionFeasibleSet` is nonempty). -/
theorem probabilistic_optimal_value_bounds {N K Z n_x : ℕ} [NeZero Z] {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γ : (Fin N → Y) → Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        ((chanceFeasibleSet P 𝒳 (minConstraint g) ε).Nonempty →
          relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (htheta θs) J g (γ θs) (ε + δ) -
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs ≤
            chanceOptVal P 𝒳 J (minConstraint g) ε) ∧
        ((partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ)).Nonempty →
          chanceOptVal P 𝒳 J (minConstraint g) ε ≤
            partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J g (ε - δ) +
              totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
                (htheta θs) θs)} := by
  refine (uniform_partitionObj_and_inclusion P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd hJlip hJmeas g htheta
    hhtheta γ hγ ε hδ0 hβ0 hβ1 hsample hr0 hrR).trans (measureReal_mono ?_)
  rintro θs ⟨hbound, hPP_CP, hCP_RP⟩
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint g) ε)
  have hbdd_RP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    (relaxedFeasibleSet_subset 𝒳 (htheta θs) (empiricalCellProb Dcell θs) g (γ θs) (ε + δ))
  simpa only [Set.mem_ofPred_eq, chanceOptVal_def, relaxedOptVal_def, partitionOptVal_def] using
    optVal_sandwich_of_subset hPP_CP hCP_RP (relaxedFeasibleSet_subset 𝒳 _ _ _ _ _)
      hbdd_CP hbdd_RP hbound

private lemma mem_partitionFeasibleSet_of_robust {N K Z : ℕ} {X Y : Type*}
    {𝒳 : Set X} {Dcell : Fin K → Set Y} {g : Fin Z → X → Y → ℝ}
    {θs : Fin N → Y} (hsum : ∑ j : Fin K, empiricalCellProb Dcell θs j = 1)
    {ε δ : ℝ} (hδε : δ ≤ ε) {x₀ : X} (hx₀ : x₀ ∈ 𝒳)
    (hrob : ∀ j : Fin K, IsCellRobustSatisfied Dcell g x₀ j) :
    x₀ ∈ partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ) := by
  classical
  rw [mem_partitionFeasibleSet_iff]
  refine ⟨hx₀, ?_⟩
  have heq : (∑ j : Fin K, if IsCellRobustSatisfied Dcell g x₀ j
        then empiricalCellProb Dcell θs j else 0) =
      ∑ j : Fin K, empiricalCellProb Dcell θs j :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left (hrob j)
  rw [heq, hsum]; linarith

private lemma multiRelaxedOptVal_eq {K Z : ℕ} {L : Fin Z → ℕ} {X Y : Type*}
    (𝒳 : Set X) (hp : Fin K → ℝ) (htheta : Fin K → Y) (J : X → Y → ℝ)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ) (ε : ℝ) :
    multiRelaxedOptVal 𝒳 hp htheta J gm γm ε =
      sInf (partitionObj hp htheta J '' multiRelaxedFeasibleSet 𝒳 htheta hp gm γm ε) := rfl

/-- **Unconditional two-sided performance bounds under robust cell feasibility**: when `δ ≤ ε` and
some `x₀ ∈ 𝒳` robustly satisfies at least one constraint branch on every partition cell,
`relaxedOptVal - c ≤ chanceOptVal ≤ partitionOptVal + c` holds with probability at least
`1 - 3 * β`. -/
theorem probabilistic_optimal_value_bounds_of_robust_feasible {N K Z n_x : ℕ} [NeZero Z]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γ : (Fin N → Y) → Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (hrob : ∃ x₀ ∈ 𝒳, ∀ j : Fin K, IsCellRobustSatisfied Dcell g x₀ j)
    {ε δ β r : ℝ} (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (htheta θs) J g (γ θs) (ε + δ) -
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs ≤
          chanceOptVal P 𝒳 J (minConstraint g) ε ∧
        chanceOptVal P 𝒳 J (minConstraint g) ε ≤
          partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J g (ε - δ) +
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_cost_prob_and_sum_event P 𝒳 hpart h𝒳_ne
    h𝒳_bdd hD_bdd hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  obtain ⟨x₀, hx₀, hx₀_rob⟩ := hrob
  refine hGood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  obtain ⟨hbound, herr, hsum⟩ := hGood θs hθs
  have hPP_CP := partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart g ε δ herr
  have hCP_RP := chanceFeasibleSet_subset_relaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart g (hγ θs) ε δ herr
  have hx₀_PP := mem_partitionFeasibleSet_of_robust hsum hδε hx₀ hx₀_rob
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint g) ε)
  have hbdd_RP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    (relaxedFeasibleSet_subset 𝒳 (htheta θs) (empiricalCellProb Dcell θs) g (γ θs) (ε + δ))
  have hsand := optVal_sandwich_of_subset hPP_CP hCP_RP (relaxedFeasibleSet_subset 𝒳 _ _ _ _ _)
    hbdd_CP hbdd_RP hbound
  simpa only [Set.mem_ofPred_eq, chanceOptVal_def, relaxedOptVal_def, partitionOptVal_def] using
    ⟨hsand.1 ⟨x₀, hPP_CP hx₀_PP⟩, hsand.2 ⟨x₀, hx₀_PP⟩⟩

/-- Corollary of `probabilistic_optimal_value_bounds_of_robust_feasible` when a single branch `h`
holds uniformly across `D`. -/
theorem probabilistic_optimal_value_bounds_of_uniform_branch {N K Z n_x : ℕ} [NeZero Z]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γ : (Fin N → Y) → Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (hrob : ∃ x₀ ∈ 𝒳, ∃ h : Fin Z, ∀ θ ∈ D, g h x₀ θ ≤ 0)
    {ε δ β r : ℝ} (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (htheta θs) J g (γ θs) (ε + δ) -
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs ≤
          chanceOptVal P 𝒳 J (minConstraint g) ε ∧
        chanceOptVal P 𝒳 J (minConstraint g) ε ≤
          partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J g (ε - δ) +
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs} :=
  let ⟨x₀, hx₀, h, hh⟩ := hrob
  probabilistic_optimal_value_bounds_of_robust_feasible P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd hJlip hJmeas
    g htheta hhtheta γ hγ ⟨x₀, hx₀, fun j ↦ ⟨h, fun θ hθ ↦ hh θ (hpart.cell_subset j hθ)⟩⟩
    hδ0 hδε hβ0 hβ1 hsample hr0 hrR

/-- **Probabilistic two-sided optimal-value performance bounds (multidimensional constraints)**. -/
theorem probabilistic_multiOptimal_value_bounds {N K Z n_x : ℕ} [NeZero Z] {L : Fin Z → ℕ}
    [∀ h, NeZero (L h)] {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (gm : ∀ h : Fin Z, Fin (L h) → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γm : (Fin N → Y) → ∀ (_ : Fin K) (h : Fin Z), Fin (L h) →
      EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsMultiRelaxationBound 𝒳 Dcell gm (htheta θs) (γm θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        ((chanceFeasibleSet P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε).Nonempty →
          multiRelaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (htheta θs) J gm (γm θs) (ε + δ) -
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs ≤
            chanceOptVal P 𝒳 J (minConstraint (fun h ↦ maxConstraint (gm h))) ε) ∧
        ((partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
            (fun h ↦ maxConstraint (gm h)) (ε - δ)).Nonempty →
          chanceOptVal P 𝒳 J (minConstraint (fun h ↦ maxConstraint (gm h))) ε ≤
            partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J
              (fun h ↦ maxConstraint (gm h)) (ε - δ) +
              totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
                (htheta θs) θs)} := by
  refine (uniform_partitionObj_and_multiInclusion P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd hJlip hJmeas gm
    htheta hhtheta γm hγ ε hδ0 hβ0 hβ1 hsample hr0 hrR).trans (measureReal_mono ?_)
  rintro θs ⟨hbound, hPP_CP, hCP_RP⟩
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε)
  have hRP_sub : multiRelaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) gm (γm θs)
      (ε + δ) ⊆ 𝒳 := fun _ hx ↦ hx.1
  have hbdd_RP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    hRP_sub
  simpa only [Set.mem_ofPred_eq, chanceOptVal_def, multiRelaxedOptVal_eq, partitionOptVal_def]
    using optVal_sandwich_of_subset hPP_CP hCP_RP hRP_sub hbdd_CP hbdd_RP hbound

/-- **Unconditional two-sided performance bounds (multidimensional constraints)** under `δ ≤ ε`
and robust cell feasibility at some `x₀ ∈ 𝒳`. -/
theorem probabilistic_multiOptimal_value_bounds_of_robust_feasible {N K Z n_x : ℕ} [NeZero Z]
    {L : Fin Z → ℕ} [∀ h, NeZero (L h)] {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳) (hD_bdd : Bornology.IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (gm : ∀ h : Fin Z, Fin (L h) → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γm : (Fin N → Y) → ∀ (_ : Fin K) (h : Fin Z), Fin (L h) →
      EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsMultiRelaxationBound 𝒳 Dcell gm (htheta θs) (γm θs))
    (hrob : ∃ x₀ ∈ 𝒳, ∀ j : Fin K,
      IsCellRobustSatisfied Dcell (fun h ↦ maxConstraint (gm h)) x₀ j)
    {ε δ β r : ℝ} (hδ0 : 0 < δ) (hδε : δ ≤ ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        multiRelaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (htheta θs) J gm (γm θs) (ε + δ) -
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs ≤
          chanceOptVal P 𝒳 J (minConstraint (fun h ↦ maxConstraint (gm h))) ε ∧
        chanceOptVal P 𝒳 J (minConstraint (fun h ↦ maxConstraint (gm h))) ε ≤
          partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J
            (fun h ↦ maxConstraint (gm h)) (ε - δ) +
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_cost_prob_and_sum_event P 𝒳 hpart h𝒳_ne
    h𝒳_bdd hD_bdd hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  obtain ⟨x₀, hx₀, hx₀_rob⟩ := hrob
  refine hGood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  obtain ⟨hbound, herr, hsum⟩ := hGood θs hθs
  have hPP_CP := partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart (fun h ↦ maxConstraint (gm h)) ε δ herr
  have hCP_RP := chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart gm (hγ θs) ε δ herr
  have hx₀_PP := mem_partitionFeasibleSet_of_robust hsum hδε hx₀ hx₀_rob
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε)
  have hRP_sub : multiRelaxedFeasibleSet 𝒳 (htheta θs) (empiricalCellProb Dcell θs) gm (γm θs)
      (ε + δ) ⊆ 𝒳 := fun _ hx ↦ hx.1
  have hbdd_RP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    hRP_sub
  have hsand := optVal_sandwich_of_subset hPP_CP hCP_RP hRP_sub hbdd_CP hbdd_RP hbound
  simpa only [Set.mem_ofPred_eq, chanceOptVal_def, multiRelaxedOptVal_eq, partitionOptVal_def]
    using ⟨hsand.1 ⟨x₀, hPP_CP hx₀_PP⟩, hsand.2 ⟨x₀, hx₀_PP⟩⟩

end OptimalValueBounds

/-! ### 5. Non-degenerate two-dimensional Euclidean benchmark witness -/

section EuclideanWitness

private lemma measureReal_le_of_subset_union_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A B N : Set α} (hN : μ N = 0) (hsub : A ⊆ B ∪ N) :
    μ.real A ≤ μ.real B := (measureReal_mono hsub).trans <|
  (measureReal_union_le B N).trans_eq <| by simp [Measure.real, hN]

/-- Non-degenerate 2D Euclidean witness (`n_x = n_θ = K = Z = 2`) for
`probabilistic_optimal_value_bounds_of_robust_feasible`: `P` on `Θ ⊊ D = closedBall 0 1`, convex
`Dcell`, `sampleCellMean`, `J x θ = ‖x - θ‖`, robust `g`, nonempty `chanceFeasibleSet`,
and `P^N`-prob `≥ 7 / 10` that `partitionFeasibleSet` and `relaxedFeasibleSet` are nonempty
and bracket `chanceOptVal`. -/
theorem exists_euclidean_performance_bounds_witness :
    ∃ (N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) (Θ D : Set (EuclideanSpace ℝ (Fin 2)))
      (Dcell : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (r : ℝ),
      IsUncertaintyPartition P Θ D Dcell ∧
      𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧ Bornology.IsBounded D ∧
      IsCostBiLipschitz 𝒳 D J 1 1 ∧ (∀ x ∈ 𝒳, Measurable (J x)) ∧
      HasSampleComplexity N 2 (1 / 4) (1 / 10) ∧ 0 < r ∧ r ≤ Metric.diam 𝒳 ∧
      (∀ θs : Fin N → EuclideanSpace ℝ (Fin 2),
        (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ D) ∧
        IsRelaxationBound 𝒳 Dcell g (sampleCellMean Dcell θs defaultRep)
          (lipschitzRelaxationBound Dcell L)) ∧
      (∃ x₀ ∈ 𝒳, ∀ j : Fin 2, IsCellRobustSatisfied Dcell g x₀ j) ∧
      (chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2)).Nonempty ∧
      (7 / 10 : ℝ) ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs |
          (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (1 / 2 - 1 / 4)).Nonempty ∧
          (relaxedFeasibleSet 𝒳 (sampleCellMean Dcell θs defaultRep) (empiricalCellProb Dcell θs)
            g (lipschitzRelaxationBound Dcell L) (1 / 2 + 1 / 4)).Nonempty ∧
          relaxedOptVal 𝒳 (empiricalCellProb Dcell θs) (sampleCellMean Dcell θs defaultRep) J g
              (lipschitzRelaxationBound Dcell L) (1 / 2 + 1 / 4) -
            totalPerformanceError Dcell 1 1 (Metric.diam D) 2 (1 / 10) (Metric.diam 𝒳) r
              (sampleCellMean Dcell θs defaultRep) θs ≤
            chanceOptVal P 𝒳 J (minConstraint g) (1 / 2) ∧
          chanceOptVal P 𝒳 J (minConstraint g) (1 / 2) ≤
            partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs)
                (sampleCellMean Dcell θs defaultRep) J g (1 / 2 - 1 / 4) +
              totalPerformanceError Dcell 1 1 (Metric.diam D) 2 (1 / 10) (Metric.diam 𝒳) r
                (sampleCellMean Dcell θs defaultRep) θs} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 / 2 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₀ + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Dcell : Fin 2 → Set _ := ![D ∩ {θ | θ 0 ≤ 0}, D ∩ {θ | 0 ≤ θ 0}]
  let defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁]
  have hp_mem : ∀ {a : ℝ}, a ^ 2 ≤ 1 → (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) ∈ D := fun ha ↦ by
    simpa [D, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two] using
      Real.sqrt_le_one.mpr ha
  have hp₀_cell : p₀ ∈ Dcell 0 := ⟨hp_mem (by norm_num), by simp [p₀]; norm_num⟩
  have hp₁_cell : p₁ ∈ Dcell 1 := ⟨hp_mem (by norm_num), by simp [p₁]⟩
  have hpart : IsUncertaintyPartition P Θ D Dcell := ⟨
    by rintro θ (rfl | rfl) <;> exact hp_mem (by norm_num),
    by simp [P, Θ],
    fun j ↦ by fin_cases j <;> [exact ⟨p₀, hp₀_cell⟩; exact ⟨p₁, hp₁_cell⟩],
    fun j ↦ by
      fin_cases j
      · exact Metric.isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Iic)
      · exact Metric.isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ici),
    fun i j hij ↦ by
      have hov : p₀ ∉ Dcell 0 ∩ Dcell 1 ∧ p₁ ∉ Dcell 0 ∩ Dcell 1 :=
        ⟨by simp [Dcell, p₀]; norm_num, by simp [Dcell, p₁]⟩
      fin_cases i <;> fin_cases j <;> simp_all [P, Set.inter_comm],
    by ext θ; simp only [Set.mem_iUnion, Fin.exists_fin_two, Dcell, Matrix.cons_val_zero,
         Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_ofPred_eq]
       exact ⟨fun h ↦ h.elim And.left And.left,
         fun hD ↦ (le_total (θ 0) 0).imp (fun h0 ↦ ⟨hD, h0⟩) (fun h0 ↦ ⟨hD, h0⟩)⟩⟩
  have hcell_geom : ∀ j : Fin 2,
      Convex ℝ (Dcell j) ∧ Bornology.IsBounded (Dcell j) ∧ defaultRep j ∈ Dcell j := fun j ↦ by
    have hb := Metric.isBounded_closedBall.subset
      (by fin_cases j <;> exact Set.inter_subset_left : Dcell j ⊆ D)
    fin_cases j
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Iic (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap), hb, hp₀_cell⟩
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap), hb, hp₁_cell⟩
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := D
  have h𝒳_ne : 𝒳.Nonempty := ⟨0, by simp [𝒳, D]⟩
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_closedBall
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x θ ↦ ‖x - θ‖
  have hJlip : IsCostBiLipschitz 𝒳 D J 1 1 := ⟨one_pos, one_pos,
    fun x _ θ₁ _ θ₂ _ ↦ by
      simpa only [J, one_mul, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using
        abs_norm_sub_norm_le (x - θ₁) (x - θ₂),
    fun θ _ x₁ _ x₂ _ ↦ by
      simpa only [J, one_mul, sub_sub_sub_cancel_right] using
        abs_norm_sub_norm_le (x₁ - θ) (x₂ - θ)⟩
  have hJmeas : ∀ x ∈ 𝒳, Measurable (J x) := fun x _ ↦
    (continuous_const.sub continuous_id).norm.measurable
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun x θ ↦ x 0 + θ 0 - 1, fun x θ ↦ x 1 - θ 0 - 1]
  let L : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  let N : ℕ := Nat.ceil (((2 : ℝ) * Real.log 2 + Real.log (1 / (1 / 10 : ℝ))) /
    (2 * (1 / 4 : ℝ) ^ 2)) + 1
  have hsample : HasSampleComplexity N 2 (1 / 4) (1 / 10) :=
    HasSampleComplexity.of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hrR : (1 / 2 : ℝ) ≤ Metric.diam 𝒳 := by
    have h1 : dist (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      simp only [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    linarith [h1 ▸ Metric.dist_le_diam_of_mem hD_bdd (hp_mem (by norm_num)) (by simp [D])]
  have hcoord0_le_dist : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ dist u v := fun u v ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, le_add_iff_nonneg_right]
    positivity
  have hrep_and_rel : ∀ θs : Fin N → EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ D) ∧
      IsRelaxationBound 𝒳 Dcell g (sampleCellMean Dcell θs defaultRep)
        (lipschitzRelaxationBound Dcell L) := fun θs ↦ by
    refine ⟨fun j ↦ hpart.cell_subset j
        (sampleCellMean_mem θs (hcell_geom j).1 (hcell_geom j).2.2),
      isRelaxationBound_lipschitzRelaxationBound hpart.cell_nonempty (fun j ↦ (hcell_geom j).2.1)
        (fun _ _ _ ↦ zero_le_one) fun j h x _ θ _ ↦ ?_⟩
    let m := sampleCellMean Dcell θs defaultRep j
    rw [one_mul]; fin_cases h
    · exact (show g 0 x m - g 0 x θ = m 0 - θ 0 by simp [g]) ▸
        (le_abs_self _).trans (hcoord0_le_dist _ _)
    · exact (show g 1 x m - g 1 x θ = -(m 0 - θ 0) by simp [g]) ▸
        (neg_le_abs _).trans (hcoord0_le_dist _ _)
  have hrob : ∃ x₀ ∈ 𝒳, ∀ j : Fin 2, IsCellRobustSatisfied Dcell g x₀ j :=
    ⟨0, by simp [𝒳, D], fun j ↦ ⟨0, fun θ hθ ↦ by
      have hb : ‖θ‖ ≤ 1 := by simpa [D, Metric.mem_closedBall] using hpart.cell_subset j hθ
      have h0 := (hcoord0_le_dist θ 0).trans (by simpa [dist_zero_right] using hb)
      simp only [g, Matrix.cons_val_zero, PiLp.zero_apply, zero_add]
      linarith [(abs_le.mp (by simpa using h0)).2]⟩⟩
  have hbounds := probabilistic_optimal_value_bounds_of_robust_feasible P 𝒳 hpart h𝒳_ne hD_bdd
    hD_bdd hJlip hJmeas g (fun θs ↦ sampleCellMean Dcell θs defaultRep)
    (fun θs ↦ (hrep_and_rel θs).1) (fun _ ↦ lipschitzRelaxationBound Dcell L)
    (fun θs ↦ (hrep_and_rel θs).2) hrob (ε := 1 / 2) (δ := 1 / 4) (β := 1 / 10) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsample (by norm_num) hrR
  obtain ⟨x₀, hx₀, hx₀_rob⟩ := hrob
  have hchance_ne : (chanceFeasibleSet P 𝒳 (minConstraint g) (1 / 2)).Nonempty := ⟨x₀, hx₀, by
    have hD_sub : D ⊆ {θ | minConstraint g x₀ θ ≤ 0} := fun θ hθ ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hpart.iUnion_cells.symm ▸ hθ)
      obtain ⟨h, hh⟩ := hx₀_rob j; exact (minConstraint_le g h x₀ θ).trans (hh θ hj)
    linarith [hpart.measureReal_overapprox, measureReal_mono (μ := P) hD_sub]⟩
  let E_sum : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    {θs | ∑ j : Fin 2, empiricalCellProb Dcell θs j = 1}
  have hE_null : (Measure.pi (fun _ : Fin N ↦ P)) E_sumᶜ = 0 :=
    ae_iff.mp (hpart.ae_sum_empiricalCellProb (Nat.succ_pos _))
  refine ⟨N, P, hP_prob, 𝒳, Θ, D, Dcell, defaultRep, J, g, L, 1 / 2, hpart, h𝒳_ne, hD_bdd,
    hD_bdd, hJlip, hJmeas, hsample, by norm_num, hrR, hrep_and_rel, ⟨x₀, hx₀, hx₀_rob⟩,
    hchance_ne, (le_trans (by norm_num) hbounds).trans <| measureReal_le_of_subset_union_null
      _ hE_null fun θs hθs ↦ (em (θs ∈ E_sum)).imp (fun hsum ↦ ?_) id⟩
  have hx₀_PP := mem_partitionFeasibleSet_of_robust hsum (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hx₀ hx₀_rob
  exact ⟨⟨x₀, hx₀_PP⟩, ⟨x₀, relaxedFeasibleSet_mono 𝒳 _ _ g _ (by norm_num)
    (partitionFeasibleSet_subset_relaxedFeasibleSet 𝒳 hpart.cell_nonempty
      (empiricalCellProb_nonneg Dcell θs) _ g _ (hrep_and_rel θs).2 (1 / 2 - 1 / 4) hx₀_PP)⟩,
    hθs.1, hθs.2⟩

end EuclideanWitness

end Papers.arxiv_2505_20927
