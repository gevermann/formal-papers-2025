module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.ExamplesCircle

/-!
# Measure-Theoretic Unit-Circle Case Study: Example 2 (Asymmetric Transfer)

This module formalizes Example 2 from Section 3.4 (`sec/4exp.tex`, lines 69–117) and Appendix F
(`sec/Apdx.tex`, lines 244–274, Table 2) of Dong, Liu, and Mao (`arXiv:2507.06552v1`) directly on
genuine probability measures on `EuclideanSpace ℝ (Fin 2)` and binary labels `Fin 2` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_06552.ex2CrossMeas`, `Papers.arxiv_2507_06552.ex2PureMeas`,
  `Papers.arxiv_2507_06552.ex2PostUniform`, `Papers.arxiv_2507_06552.ex2HypClass`:
  crossing and pure quadrant-arc mixtures, uniform posterior, and hypothesis class.
- `ex2_source_risk_le_half_and_unique_zero`, `ex2_optimalSampleWiseRisk_pi1`,
  `ex2_optimalSampleWiseRisk_pi2`, `ex2_ptlu_pi1`, `ex2_ptlu_pi2_bits`, `ex2_ptlu_pi2_nats`,
  `ex2_optimalOverallRisk_pi1`, `ex2_optimalOverallRisk_pi2`: risks, PTLU, and posterior
  uniqueness.
- `ex2_fDiv_cross_pure_eq_top`, `ex2_fDiv_pure_cross_eq_top`, `ex2_wasserstein_comm`,
  `ex2_hDeltaHDiv_symm`, `ex2_yDiscrepancy_symm`, `ex2_hasMarginalTransferExponent_pi1`,
  `ex2_not_hasMarginalTransferExponent_pi2`: comparison divergences and transfer exponent
  asymmetry.

## Formalization Notes

- In Example 2 (`sec/4exp.tex:71`), the arc descriptions for $p$ and $q$ are swapped relative to
  `Fig:eg3`, `sec/4exp.tex:115-117`, and `sec/Apdx.tex:244-274`. Following the figure and
  risk calculations, `ex2CrossMeas` is uniform on $[45, 135] \cup [225, 315]$ and `ex2PureMeas`
  is uniform on $[-45, 45] \cup [135, 225]$.
- `sec/4exp.tex:117` prints both $d_{\mathcal{H}\Delta\mathcal{H}}$ and $d_{\mathcal{Y}}$ as `1/2`,
  whereas Table 2 (`sec/Apdx.tex:351`) and `ex2_hDeltaHDiv_symm` give
  $d_{\mathcal{H}\Delta\mathcal{H}} = 1$.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### Section 3: Example 2 — Asymmetric Transfer Between Symmetric Quadrant Arcs -/

/-- Uniform distribution on the crossing quadrant arcs $[45, 135] \cup [225, 315]$ in Example 2
(orange $p$ in `Fig:eg3`, where $f^c$ splits each arc). -/
def ex2CrossMeas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 45 135).map unitCircleDegEuc) +
    (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 225 315).map unitCircleDegEuc)
/-- Definitional unfolding of `ex2CrossMeas`. -/
theorem ex2CrossMeas_def :
    ex2CrossMeas =
      (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 45 135).map unitCircleDegEuc) +
        (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 225 315).map unitCircleDegEuc) := by rfl

/-- Uniform distribution on the pure quadrant arcs $[-45, 45] \cup [135, 225]$ in Example 2
(blue $q$ in `Fig:eg3`, where every $f^c$ with $c \in [-45, 45]$ is constant on each arc). -/
def ex2PureMeas : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure (-45) 45).map unitCircleDegEuc) +
    (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 135 225).map unitCircleDegEuc)
/-- Definitional unfolding of `ex2PureMeas`. -/
theorem ex2PureMeas_def :
    ex2PureMeas =
      (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure (-45) 45).map unitCircleDegEuc) +
        (1 / 2 : ℝ≥0∞) • ((uniformCircleIntervalMeasure 135 225).map unitCircleDegEuc) := by rfl

/-- Uniform posterior $\rho^2(\cdot \mid q, p, f^c_q) = \mathrm{Unif}([-45, 45])$ in Example 2. -/
def ex2PostUniform : Measure ℝ := uniformCircleIntervalMeasure (-45) 45
/-- Definitional unfolding of `ex2PostUniform`. -/
theorem ex2PostUniform_def : ex2PostUniform = uniformCircleIntervalMeasure (-45) 45 := by rfl

/-- Hypothesis class $\mathcal{H} = \{f^c : c \in [-45, 45]\}$ in Example 2. -/
def ex2HypClass : Set (EuclideanSpace ℝ (Fin 2) → Fin 2) :=
  {h : EuclideanSpace ℝ (Fin 2) → Fin 2 | ∃ c ∈ Set.Icc (-45 : ℝ) 45, h = planarRotatedSepEuc c}
/-- Definitional unfolding of `ex2HypClass`. -/
theorem ex2HypClass_def :
    ex2HypClass =
      {h : EuclideanSpace ℝ (Fin 2) → Fin 2 |
        ∃ c ∈ Set.Icc (-45 : ℝ) 45, h = planarRotatedSepEuc c} := by rfl
private theorem isProbabilityMeasure_half_add_half {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))}
    (h1 : IsProbabilityMeasure μ₁) (h2 : IsProbabilityMeasure μ₂) :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) :=
  ⟨by rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    h1.measure_univ, h2.measure_univ, mul_one, ENNReal.add_halves]⟩
/-- `ex2CrossMeas` is a probability measure. -/
theorem isProbabilityMeasure_ex2CrossMeas : IsProbabilityMeasure ex2CrossMeas := by
  rw [ex2CrossMeas_def]; exact isProbabilityMeasure_half_add_half
    (isProbabilityMeasure_map_unitCircle (by norm_num : (45 : ℝ) < 135))
    (isProbabilityMeasure_map_unitCircle (by norm_num : (225 : ℝ) < 315))
instance instIsProbabilityMeasureEx2CrossMeas : IsProbabilityMeasure ex2CrossMeas :=
  isProbabilityMeasure_ex2CrossMeas
/-- `ex2PureMeas` is a probability measure. -/
theorem isProbabilityMeasure_ex2PureMeas : IsProbabilityMeasure ex2PureMeas := by
  rw [ex2PureMeas_def]; exact isProbabilityMeasure_half_add_half
    (isProbabilityMeasure_map_unitCircle (by norm_num : (-45 : ℝ) < 45))
    (isProbabilityMeasure_map_unitCircle (by norm_num : (135 : ℝ) < 225))
instance instIsProbabilityMeasureEx2PureMeas : IsProbabilityMeasure ex2PureMeas :=
  isProbabilityMeasure_ex2PureMeas
/-- `ex2PostUniform` is a probability measure. -/
theorem isProbabilityMeasure_ex2PostUniform : IsProbabilityMeasure ex2PostUniform :=
  isProbabilityMeasure_uniformCircleIntervalMeasure (by norm_num : (-45 : ℝ) < 45)
instance instIsProbabilityMeasureEx2PostUniform : IsProbabilityMeasure ex2PostUniform :=
  isProbabilityMeasure_ex2PostUniform

/-- Under `ex2PureMeas`, every pair of classifiers in `ex2HypClass` has zero disagreement risk. -/
theorem ex2_pure_targetRisk_eq_zero {c c' : ℝ}
    (hc : c ∈ Set.Icc (-45 : ℝ) 45) (hc' : c' ∈ Set.Icc (-45 : ℝ) 45) :
    measureTargetRisk ex2PureMeas (planarRotatedSepEuc c) (planarRotatedSepEuc c') = 0 := by
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (-45 : ℝ) < 45)
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (135 : ℝ) < 225)
  have h1 := circle_arc_targetRisk_eq_zero_of_le (a := -45) (b := 45) (by norm_num)
    (by linarith [hc.1]) (by linarith [hc'.1]) (by linarith [hc.2]) (by linarith [hc'.2])
  have h2 : measureTargetRisk ((uniformCircleIntervalMeasure 135 225).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') = 0 := by
    rw [measureTargetRisk_map_circle (by norm_num : (135 : ℝ) < 225),
      integral_eq_zero_of_Ioo (by norm_num), mul_zero]
    intro θ hθ
    rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite (c := c') (by linarith [hθ.1, hc'.1])
        (by linarith [hθ.2, hc'.2]),
      planarRotatedSepEuc_unitCircleDegEuc_eq_ite (c := c) (by linarith [hθ.1, hc.1])
        (by linarith [hθ.2, hc.2])]
    simp [show ¬ θ + c' ≤ 90 by linarith [hθ.1, hc'.1],
      show ¬ θ + c ≤ 90 by linarith [hθ.1, hc.1]]
  rw [ex2PureMeas_def, measureTargetRisk_half_add_half, h1, h2]; ring

/-- Under `ex2CrossMeas`, disagreement risk between $f^c$ and $f^{c'}$ for $c, c' \in [-45, 45]$
equals $|c - c'| / 90$. -/
theorem ex2_cross_targetRisk_eq {c c' : ℝ}
    (hc : c ∈ Set.Icc (-45 : ℝ) 45) (hc' : c' ∈ Set.Icc (-45 : ℝ) 45) :
    measureTargetRisk ex2CrossMeas (planarRotatedSepEuc c) (planarRotatedSepEuc c') =
      |c - c'| / 90 := by
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (45 : ℝ) < 135)
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (225 : ℝ) < 315)
  have h2 : measureTargetRisk ((uniformCircleIntervalMeasure 225 315).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') = |c - c'| / 90 := by
    wlog hle : c ≤ c' generalizing c c'
    · push Not at hle; rw [measureTargetRisk_comm, this hc' hc hle.le, abs_sub_comm]
    rw [measureTargetRisk_map_circle (by norm_num : (225 : ℝ) < 315)]
    have hite : ∀ θ ∈ Set.Ioo (225 : ℝ) 315,
        (if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
            planarRotatedSepEuc c (unitCircleDegEuc θ) then (1 : ℝ) else 0) =
          if (if 270 ≤ θ + c' then (1 : Fin 2) else 0) ≠ (if 270 ≤ θ + c then 1 else 0)
          then 1 else 0 := fun θ hθ ↦ by
      rw [planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge (c := c') (by linarith [hθ.1, hc'.1])
          (by linarith [hθ.2, hc'.2]),
        planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge (c := c) (by linarith [hθ.1, hc.1])
          (by linarith [hθ.2, hc.2])]
    have hint : (∫ θ in (225 : ℝ)..315,
        if planarRotatedSepEuc c' (unitCircleDegEuc θ) ≠
            planarRotatedSepEuc c (unitCircleDegEuc θ) then (1 : ℝ) else 0) =
        (270 - c) - (270 - c') := by
      apply integral_indicator_mid_of_Ioo (by linarith [hc'.2]) (by linarith) (by linarith [hc.1])
      · intro θ hθ; rw [hite θ ⟨hθ.1, by linarith [hθ.2, hc'.1]⟩]
        simp [show ¬ 270 ≤ θ + c' by linarith [hθ.2], show ¬ 270 ≤ θ + c by linarith [hθ.2, hle]]
      · intro θ hθ; rw [hite θ ⟨by linarith [hθ.1, hc'.2], by linarith [hθ.2, hc.1]⟩]
        simp [show 270 ≤ θ + c' by linarith [hθ.1], show ¬ 270 ≤ θ + c by linarith [hθ.2]]
      · intro θ hθ; rw [hite θ ⟨by linarith [hθ.1, hc.2], hθ.2⟩]
        simp [show 270 ≤ θ + c' by linarith [hθ.1, hle], show 270 ≤ θ + c by linarith [hθ.1]]
    rw [hint, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  have h1 : measureTargetRisk ((uniformCircleIntervalMeasure 45 135).map unitCircleDegEuc)
      (planarRotatedSepEuc c) (planarRotatedSepEuc c') = |c - c'| / 90 := by
    have h := circle_arc_targetRisk_eq_of_split (a := 45) (b := 135) (c := c) (c' := c')
      (by norm_num) ⟨by linarith [hc.2], by linarith [hc.1], by linarith [hc.1],
        by linarith [hc.2]⟩
      ⟨by linarith [hc'.2], by linarith [hc'.1], by linarith [hc'.1], by linarith [hc'.2]⟩
    simpa [show (135 : ℝ) - 45 = 90 by norm_num] using h
  rw [ex2CrossMeas_def, measureTargetRisk_half_add_half, h1, h2]; ring

/-- In Example 2 ($\pi^1$: `ex2CrossMeas` $\to$ `ex2PureMeas`), every $f^c$ with $c \in [-45, 45]$
has source risk $|c|/90 \le 1/2$, zero target risk, and zero source risk iff $c = 0$. -/
theorem ex2_source_risk_le_half_and_unique_zero {c : ℝ} (hc : c ∈ Set.Icc (-45 : ℝ) 45) :
    measureTargetRisk ex2CrossMeas (planarRotatedSepEuc 0) (planarRotatedSepEuc c) = |c| / 90 ∧
      measureTargetRisk ex2CrossMeas (planarRotatedSepEuc 0) (planarRotatedSepEuc c) ≤ 1 / 2 ∧
      measureTargetRisk ex2PureMeas (planarRotatedSepEuc 0) (planarRotatedSepEuc c) = 0 ∧
      (measureTargetRisk ex2CrossMeas (planarRotatedSepEuc 0) (planarRotatedSepEuc c) = 0 ↔
        c = 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, by norm_num⟩
  have hcr := ex2_cross_targetRisk_eq h0 hc; rw [zero_sub, abs_neg] at hcr
  refine ⟨hcr, ?_, ex2_pure_targetRisk_eq_zero h0 hc, ?_⟩
  · rw [hcr]; have habs : |c| ≤ 45 := abs_le.mpr hc; linarith
  · rw [hcr, div_eq_zero_iff, abs_eq_zero]; norm_num
/-- Optimal sample-wise risk $e^{1*}(p, q, f^c_p) = 0$ for $\pi^1$ in Example 2. -/
theorem ex2_optimalSampleWiseRisk_pi1 (c : ℝ) :
    measureOptimalSampleWiseRisk (Measure.dirac c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2PureMeas = 0 :=
  dirac_optimalSampleWiseRisk_eq_zero c ex2PureMeas

/-- PTLU $U^1(p, q, f^c_p) = 0$ for $\pi^1$ in Example 2. -/
theorem ex2_ptlu_pi1 (c : ℝ) :
    ptluMeas (Measure.dirac c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2PureMeas = 0 :=
  dirac_ptluMeas_eq_zero c ex2PureMeas

/-- Optimal overall target domain risk $R^{1*}_\infty = 0$ for $\pi^1$ in Example 2. -/
theorem ex2_optimalOverallRisk_pi1 :
    (∫ c, measureOptimalSampleWiseRisk (Measure.dirac c) planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2PureMeas ∂ex2PostUniform) = 0 := by
  simp_rw [ex2_optimalSampleWiseRisk_pi1]; exact MeasureTheory.integral_zero _ _

/-- Aggregated posterior $(\rho^2)^{\mathrm{A}}(\cdot \mid x^\theta)$ on the upper crossing arc
$\theta \in (45, 135)$ in Example 2. -/
theorem ex2_aggregate_pi2_upper {θ : ℝ} (hθ : θ ∈ Set.Ioo (45 : ℝ) 135) :
    (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal = (135 - θ) / 90 ∧
      (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal =
        (θ - 45) / 90 := by
  have h1 : (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal =
      (135 - θ) / 90 := by
    rw [aggregateClassifierMeas_toReal, ex2PostUniform_def,
      show (135 - θ) / 90 = ((90 - θ) - (-45)) / (45 - (-45)) by ring]
    refine uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc
      (by norm_num) (by linarith [hθ.2]) ?_ ?_
    · intro c ⟨hc1, hc2⟩; refine ⟨?_, hc1.le, by linarith [hθ.1]⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite
        (by linarith [hθ.1, hc1]) (by linarith [hθ.2, hc2])]
      simp [show θ + c ≤ 90 by linarith]
    · rintro c ⟨hc, hlo, hhi⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite
        (by linarith [hθ.1, hlo]) (by linarith [hθ.2, hhi])] at hc
      by_cases hle : θ + c ≤ 90
      · exact ⟨hlo, by linarith⟩
      · simp [hle] at hc
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
    measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ))
  rw [Fin.sum_univ_two, h1] at hsum; exact ⟨h1, by linarith⟩

/-- Aggregated posterior $(\rho^2)^{\mathrm{A}}(\cdot \mid x^\theta)$ on the lower crossing arc
$\theta \in (225, 315)$ in Example 2. -/
theorem ex2_aggregate_pi2_lower {θ : ℝ} (hθ : θ ∈ Set.Ioo (225 : ℝ) 315) :
    (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal = (θ - 225) / 90 ∧
      (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
        measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 0).toReal =
        (315 - θ) / 90 := by
  have h1 : (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ) 1).toReal =
      (θ - 225) / 90 := by
    rw [aggregateClassifierMeas_toReal, ex2PostUniform_def,
      show (θ - 225) / 90 = (45 - (270 - θ)) / (45 - (-45)) by ring]
    refine uniformCircleIntervalMeasure_real_eq_of_Ioo_subset_Icc
      (by norm_num) (by linarith [hθ.1]) ?_ ?_
    · intro c ⟨hc1, hc2⟩; refine ⟨?_, by linarith [hθ.2], hc2.le⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge
        (by linarith [hθ.1, hc1]) (by linarith [hθ.2, hc2])]
      simp [show 270 ≤ θ + c by linarith]
    · rintro c ⟨hc, hlo, hhi⟩
      rw [Set.mem_ofPred_eq, planarRotatedSepEuc_unitCircleDegEuc_eq_ite_ge
        (by linarith [hθ.1, hlo]) (by linarith [hθ.2, hhi])] at hc
      by_cases hle : 270 ≤ θ + c
      · exact ⟨by linarith, hhi⟩
      · simp [hle] at hc
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex2PostUniform planarRotatedSepEuc
    measurableSet_planarRotatedSepEuc_fiber (unitCircleDegEuc θ))
  rw [Fin.sum_univ_two, h1] at hsum; exact ⟨h1, by linarith⟩
private theorem integral_ex2CrossMeas {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∫ x, f x ∂ex2CrossMeas =
      (1 / 2 : ℝ) * (∫ x, f x ∂((uniformCircleIntervalMeasure 45 135).map unitCircleDegEuc)) +
        (1 / 2 : ℝ) *
          (∫ x, f x ∂((uniformCircleIntervalMeasure 225 315).map unitCircleDegEuc)) := by
  rw [ex2CrossMeas_def]; exact integral_half_add_half
    (uniformCircleIntervalMeasure_map_circle_integrable (by norm_num) _ hf hb)
    (uniformCircleIntervalMeasure_map_circle_integrable (by norm_num) _ hf hb)
private theorem integral_ex2_arcs_unit (g : ℝ → ℝ) :
    (1 / 2 : ℝ) * (((135 : ℝ) - 45)⁻¹ * ∫ θ in (45 : ℝ)..135, g (θ / 90 - 1 / 2)) +
      (1 / 2 : ℝ) * (((315 : ℝ) - 225)⁻¹ * ∫ θ in (225 : ℝ)..315, g (7 / 2 - θ / 90)) =
      ∫ u in (0 : ℝ)..1, g u := by
  rw [show (135 : ℝ) - 45 = 90 by norm_num, show (315 : ℝ) - 225 = 90 by norm_num,
    intervalIntegral.inv_mul_integral_comp_div_sub,
    intervalIntegral.inv_mul_integral_comp_sub_div,
    show (45 : ℝ) / 90 - 1 / 2 = 0 by norm_num, show (135 : ℝ) / 90 - 1 / 2 = 1 by norm_num,
    show (7 : ℝ) / 2 - 315 / 90 = 0 by norm_num, show (7 : ℝ) / 2 - 225 / 90 = 1 by norm_num]
  ring
/-- Optimal sample-wise risk $e^{2*}(q, p, f^c_q) = 1/4$ (`0.25`) for $\pi^2$ in Example 2. -/
theorem ex2_optimalSampleWiseRisk_pi2 :
    measureOptimalSampleWiseRisk ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2CrossMeas = 1 / 4 := by
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (45 : ℝ) < 135)
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (225 : ℝ) < 315)
  rw [measureOptimalSampleWiseRisk_def,
    integral_ex2CrossMeas (measurable_optimal_sup ex2PostUniform)
      (norm_optimal_sup_le_one ex2PostUniform),
    circle_arc_optimal_sup_eq (by norm_num) ex2PostUniform (fun θ ↦ θ / 90 - 1 / 2)
      (fun θ hθ ↦ by rw [(ex2_aggregate_pi2_upper hθ).2]; ring),
    circle_arc_optimal_sup_eq (by norm_num) ex2PostUniform (fun θ ↦ 7 / 2 - θ / 90)
      (fun θ hθ ↦ by rw [(ex2_aggregate_pi2_lower hθ).2]; ring),
    integral_ex2_arcs_unit, integral_maxBinaryProb_unit]; norm_num

/-- PTLU $U^2(q, p, f^c_q) = \frac{1}{2 \ln 2}$ (in bits) for $\pi^2$ in Example 2. -/
theorem ex2_ptlu_pi2_bits :
    ptluMeas ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2CrossMeas = 1 / (2 * Real.log 2) := by
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (45 : ℝ) < 135)
  let _ := isProbabilityMeasure_map_unitCircle (by norm_num : (225 : ℝ) < 315)
  rw [ptluMeas_def,
    integral_ex2CrossMeas (measurable_ptlu_integrand ex2PostUniform)
      (norm_shannonEntropyBits_le_one ex2PostUniform)]
  simp_rw [← ptluMeas_def]
  rw [circle_arc_ptlu_eq (by norm_num) ex2PostUniform (fun θ ↦ θ / 90 - 1 / 2)
      (fun θ hθ ↦ by rw [(ex2_aggregate_pi2_upper hθ).2]; ring),
    circle_arc_ptlu_eq (by norm_num) ex2PostUniform (fun θ ↦ 7 / 2 - θ / 90)
      (fun θ hθ ↦ by rw [(ex2_aggregate_pi2_lower hθ).2]; ring),
    integral_ex2_arcs_unit, integral_binEntropyBits_unit]

/-- PTLU $U^2(q, p, f^c_q) = 1/2$ (`0.5`, in nats) for $\pi^2$ in Example 2. -/
theorem ex2_ptlu_pi2_nats :
    Real.log 2 * ptluMeas ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2CrossMeas = 1 / 2 := by
  rw [ex2_ptlu_pi2_bits]; have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp

/-- Optimal overall target domain risk $R^{2*}_\infty = 1/4$ (`0.25`) for $\pi^2$ in Example 2. -/
theorem ex2_optimalOverallRisk_pi2 :
    (∫ _c, measureOptimalSampleWiseRisk ex2PostUniform planarRotatedSepEuc
      measurableSet_planarRotatedSepEuc_fiber ex2CrossMeas ∂ex2PostUniform) = 1 / 4 := by
  rw [ex2_optimalSampleWiseRisk_pi2, MeasureTheory.integral_const, smul_eq_mul, probReal_univ,
    one_mul]
private theorem half_add_half_ne_zero_of_real_eq_one
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (h1 : μ₁.real s = 1) : ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) s ≠ 0 := by
  intro hz
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_eq_zero, mul_eq_zero,
    mul_eq_zero] at hz
  rcases hz.1 with hhalf | hμ1
  · norm_num at hhalf
  · rw [Measure.real, hμ1, ENNReal.toReal_zero] at h1; norm_num at h1
private theorem half_add_half_eq_zero
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (h1 : μ₁ s = 0) (h2 : μ₂ s = 0) :
    ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) s = 0 := by
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, mul_zero, add_zero]
/-- In Example 2, `InformationTheory.fDiv φ ex2CrossMeas ex2PureMeas = ⊤` for any `φ`. -/
theorem ex2_fDiv_cross_pure_eq_top (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex2CrossMeas ex2PureMeas = ⊤ := by
  have hpi := Real.pi_pos
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | Real.sqrt 2 / 2 < x 1}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_coord 1)
  have hpos : ex2CrossMeas s ≠ 0 := by
    rw [ex2CrossMeas_def]; apply half_add_half_ne_zero_of_real_eq_one
    refine unitCircle_map_Ioo_real_eq_one (by norm_num : (45 : ℝ) < 135) hs fun θ hθ ↦ ?_
    dsimp [s]; rw [unitCircleDegEuc_apply_one, ← Real.sin_pi_div_four]
    rcases le_or_gt θ 90 with hle | hgt
    · exact Real.strictMonoOn_sin ⟨by nlinarith [hpi], by nlinarith [hpi]⟩
        ⟨by nlinarith [hpi, hθ.1], by nlinarith [hpi, hle]⟩ (by nlinarith [hpi, hθ.1])
    · rw [show θ * Real.pi / 180 = Real.pi - (180 - θ) * Real.pi / 180 by ring, Real.sin_pi_sub]
      exact Real.strictMonoOn_sin ⟨by nlinarith [hpi], by nlinarith [hpi]⟩
        ⟨by nlinarith [hpi, hθ.2], by nlinarith [hpi, hgt]⟩ (by nlinarith [hpi, hθ.2])
  have hzero : ex2PureMeas s = 0 := by
    rw [ex2PureMeas_def]; apply half_add_half_eq_zero
    · refine unitCircle_map_mem_eq_zero hs fun θ hθ hmem ↦ ?_
      dsimp [s] at hmem; rw [unitCircleDegEuc_apply_one] at hmem
      have hle : Real.sin (θ * Real.pi / 180) ≤ Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith [hpi, hθ.1], by nlinarith [hpi, hθ.2]⟩
          ⟨by nlinarith [hpi], by nlinarith [hpi]⟩ (by nlinarith [hpi, hθ.2])
      rw [Real.sin_pi_div_four] at hle; linarith
    · refine unitCircle_map_mem_eq_zero hs fun θ hθ hmem ↦ ?_
      dsimp [s] at hmem; rw [unitCircleDegEuc_apply_one] at hmem
      rcases le_or_gt θ 180 with hle | hgt
      · have hle' : Real.sin ((180 - θ) * Real.pi / 180) ≤ Real.sin (Real.pi / 4) :=
          Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith [hpi, hle], by nlinarith [hpi, hθ.1]⟩
            ⟨by nlinarith [hpi], by nlinarith [hpi]⟩ (by nlinarith [hpi, hθ.1])
        rw [show (180 - θ) * Real.pi / 180 = Real.pi - θ * Real.pi / 180 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_four] at hle'; linarith
      · have hle0 : Real.sin (θ * Real.pi / 180) ≤ 0 := by
          rw [show θ * Real.pi / 180 = ((θ - 180) * Real.pi / 180) + Real.pi by ring,
            Real.sin_add_pi, neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [hpi, hgt]) (by nlinarith [hpi, hθ.2])
        have hsq : 0 ≤ Real.sqrt 2 / 2 := by positivity
        linarith
  exact fDiv_eq_top_of_pos_measure_zero φ hpos hzero

/-- In Example 2, `InformationTheory.fDiv φ ex2PureMeas ex2CrossMeas = ⊤` for any `φ`. -/
theorem ex2_fDiv_pure_cross_eq_top (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex2PureMeas ex2CrossMeas = ⊤ := by
  have hpi := Real.pi_pos
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | Real.sqrt 2 / 2 < x 0}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_coord 0)
  have hpos : ex2PureMeas s ≠ 0 := by
    rw [ex2PureMeas_def]; apply half_add_half_ne_zero_of_real_eq_one
    refine unitCircle_map_Ioo_real_eq_one (by norm_num : (-45 : ℝ) < 45) hs fun θ hθ ↦ ?_
    dsimp [s]; rw [unitCircleDegEuc_apply_zero, ← Real.cos_pi_div_four]
    rcases le_or_gt 0 θ with hnn | hneg
    · exact Real.strictAntiOn_cos ⟨by nlinarith [hpi, hnn], by nlinarith [hpi, hθ.2]⟩
        ⟨by nlinarith [hpi], by nlinarith [hpi]⟩ (by nlinarith [hpi, hθ.2])
    · rw [← Real.cos_neg (θ * Real.pi / 180),
        show -(θ * Real.pi / 180) = (-θ) * Real.pi / 180 by ring]
      exact Real.strictAntiOn_cos ⟨by nlinarith [hpi, hneg], by nlinarith [hpi, hθ.1]⟩
        ⟨by nlinarith [hpi], by nlinarith [hpi]⟩ (by nlinarith [hpi, hθ.1])
  have hzero : ex2CrossMeas s = 0 := by
    rw [ex2CrossMeas_def]; apply half_add_half_eq_zero
    · refine unitCircle_map_mem_eq_zero hs fun θ hθ hmem ↦ ?_
      dsimp [s] at hmem; rw [unitCircleDegEuc_apply_zero] at hmem
      have hle : Real.cos (θ * Real.pi / 180) ≤ Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith [hpi], by nlinarith [hpi]⟩
          ⟨by nlinarith [hpi, hθ.1], by nlinarith [hpi, hθ.2]⟩ (by nlinarith [hpi, hθ.1])
      rw [Real.cos_pi_div_four] at hle; linarith
    · refine unitCircle_map_mem_eq_zero hs fun θ hθ hmem ↦ ?_
      dsimp [s] at hmem; rw [unitCircleDegEuc_apply_zero] at hmem
      have hle : Real.cos ((360 - θ) * Real.pi / 180) ≤ Real.cos (Real.pi / 4) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith [hpi], by nlinarith [hpi]⟩
          ⟨by nlinarith [hpi, hθ.2], by nlinarith [hpi, hθ.1]⟩ (by nlinarith [hpi, hθ.2])
      rw [show (360 - θ) * Real.pi / 180 = 2 * Real.pi - θ * Real.pi / 180 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_four] at hle; linarith
  exact fDiv_eq_top_of_pos_measure_zero φ hpos hzero
/-- In Example 2, Euclidean $1$-Wasserstein distance is symmetric: $W_1(p, q) = W_1(q, p)$. -/
theorem ex2_wasserstein_comm :
    TauCeti.wassersteinEDist 1 ex2CrossMeas ex2PureMeas =
      TauCeti.wassersteinEDist 1 ex2PureMeas ex2CrossMeas :=
  TauCeti.wassersteinEDist_comm measurable_edist 1 ex2CrossMeas ex2PureMeas

/-- In Example 2, $d_{\mathcal{H}\Delta\mathcal{H}}(p \Vert q) =
d_{\mathcal{H}\Delta\mathcal{H}}(q \Vert p) = 1$. -/
theorem ex2_hDeltaHDiv_symm :
    measureHDeltaHDiv ex2CrossMeas ex2PureMeas ex2HypClass = 1 ∧
      measureHDeltaHDiv ex2PureMeas ex2CrossMeas ex2HypClass = 1 := by
  have hm45 : (-45 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨le_rfl, by norm_num⟩
  have hp45 : (45 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, le_rfl⟩
  have hmain : measureHDeltaHDiv ex2CrossMeas ex2PureMeas ex2HypClass = 1 := by
    rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
    refine sSup_eq_of_mem_of_le ⟨planarRotatedSepEuc (-45), ⟨-45, hm45, rfl⟩,
        planarRotatedSepEuc 45, ⟨45, hp45, rfl⟩, ?_⟩ ?_
    · rw [ex2_cross_targetRisk_eq hm45 hp45, ex2_pure_targetRisk_eq_zero hm45 hp45]; norm_num
    · rintro v ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, rfl⟩
      rw [ex2_cross_targetRisk_eq hc hc', ex2_pure_targetRisk_eq_zero hc hc', sub_zero, abs_div,
        abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 90), div_le_one (by norm_num)]
      exact abs_sub_le_iff.mpr ⟨by linarith [hc.1, hc.2, hc'.1, hc'.2],
        by linarith [hc.1, hc.2, hc'.1, hc'.2]⟩
  exact ⟨hmain, (measureHDeltaHDiv_comm ex2CrossMeas ex2PureMeas ex2HypClass).symm.trans hmain⟩

/-- In Example 2, $d_{\mathcal{Y}}(p \Vert q) = d_{\mathcal{Y}}(q \Vert p) = 1/2$ for ground
truth $f^0$. -/
theorem ex2_yDiscrepancy_symm :
    measureYDiscrepancy ex2CrossMeas ex2PureMeas ex2HypClass (planarRotatedSepEuc 0) = 1 / 2 ∧
      measureYDiscrepancy ex2PureMeas ex2CrossMeas
        ex2HypClass (planarRotatedSepEuc 0) = 1 / 2 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, by norm_num⟩
  have hp45 : (45 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, le_rfl⟩
  have hmain : measureYDiscrepancy ex2CrossMeas ex2PureMeas
      ex2HypClass (planarRotatedSepEuc 0) = 1 / 2 := by
    rw [measureYDiscrepancy_def, yDiscrepancy_def]
    refine sSup_eq_of_mem_of_le ⟨planarRotatedSepEuc 45, ⟨45, hp45, rfl⟩,
        by rw [ex2_cross_targetRisk_eq hp45 h0, ex2_pure_targetRisk_eq_zero hp45 h0]; norm_num⟩ ?_
    rintro v ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [ex2_cross_targetRisk_eq hc h0, ex2_pure_targetRisk_eq_zero hc h0, sub_zero, sub_zero,
      abs_div, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 90)]
    have habs : |c| ≤ 45 := abs_le.mpr hc; linarith
  exact ⟨hmain,
    (measureYDiscrepancy_comm ex2CrossMeas ex2PureMeas ex2HypClass _).symm.trans hmain⟩

/-- In Example 2, $\pi^1$ (`ex2CrossMeas` $\to$ `ex2PureMeas`) admits marginal transfer exponent
$\gamma = 1$. -/
theorem ex2_hasMarginalTransferExponent_pi1 :
    MeasureHasMarginalTransferExponent ex2CrossMeas ex2PureMeas
      ex2HypClass (planarRotatedSepEuc 0) 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, by norm_num⟩
  rw [measureHasMarginalTransferExponent_iff, ← hasMarginalTransferExponent_iff]
  refine hasMarginalTransferExponent_one_of_target_zero
    (measureTargetRisk ex2CrossMeas) (measureTargetRisk ex2PureMeas)
    ex2HypClass (planarRotatedSepEuc 0) (fun _ hmem ↦ ?_) (fun _ _ ↦ ?_)
  · rcases hmem with ⟨c, hc, h⟩; subst h; exact ex2_pure_targetRisk_eq_zero hc h0
  · exact measureTargetRisk_nonneg _ _ _

/-- In Example 2, $\pi^2$ (`ex2PureMeas` $\to$ `ex2CrossMeas`) admits no finite marginal transfer
exponent $\gamma$. -/
theorem ex2_not_hasMarginalTransferExponent_pi2 (γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex2PureMeas ex2CrossMeas
      ex2HypClass (planarRotatedSepEuc 0) γ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, by norm_num⟩
  have hp45 : (45 : ℝ) ∈ Set.Icc (-45 : ℝ) 45 := ⟨by norm_num, le_rfl⟩
  have hpos : 0 < measureTargetRisk ex2CrossMeas (planarRotatedSepEuc 45)
      (planarRotatedSepEuc 0) := by rw [ex2_cross_targetRisk_eq hp45 h0]; norm_num
  have hn := not_hasMarginalTransferExponent_of_zero_source_pos_target
    (measureTargetRisk ex2PureMeas) (measureTargetRisk ex2CrossMeas)
    ex2HypClass (planarRotatedSepEuc 0) (planarRotatedSepEuc 45) ⟨45, hp45, rfl⟩
    (ex2_pure_targetRisk_eq_zero hp45 h0) hpos γ
  rwa [hasMarginalTransferExponent_iff, ← measureHasMarginalTransferExponent_iff] at hn

end Papers.arxiv_2507_06552

end
