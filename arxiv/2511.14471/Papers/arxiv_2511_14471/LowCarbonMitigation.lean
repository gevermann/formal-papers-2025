module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14471.CiiParadox

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Carbon Technology Mitigation and CII Standard Sensitivity (`arxiv-2511.14471`)

Formalization under standard Lean axioms of the low-carbon technology emission scaling, CII
standard tightening sensitivity analysis, and single-ship ballast-substitution cost and profit
sensitivity results (Appendix B.2, Figure 12) from Hanyu Cheng, Liangqi Cheng, and Xiwen Bai,
*Dynamic Carbon Intensity
Indicator (CII) Management in Stochastic Tramp Shipping Market* (`arXiv:2511.14471v1`,
`Arxiv_Draft.tex`).

## Main declarations

- **Emission-intensity scaling**: `Papers.arxiv_2511_14471.VesselEmissionSpec.scaleEmissions`,
  `Papers.arxiv_2511_14471.AnnualShipBaseline.scaleLadenEmission`,
  `Papers.arxiv_2511_14471.baselineEmission_scaleEmissions`,
  `Papers.arxiv_2511_14471.baselineDist_scaleLadenEmission`,
  `Papers.arxiv_2511_14471.baselineSupplyCii_scaleEmissions`,
  `Papers.arxiv_2511_14471.VesselEmissionSpec.HasOrderedRates.scaleEmissions`,
  `Papers.arxiv_2511_14471.VesselEmissionSpec.HasBallastAbovePortIntensity.scaleEmissions`.
- **Standard-tightening monotonicity**:
  `Papers.arxiv_2511_14471.complianceBallastDelta_lt_of_targetCii_lt`,
  `Papers.arxiv_2511_14471.substitutedEmission_complianceBallastDelta_lt_of_targetCii_lt`.
- **Low-carbon technology mitigation monotonicity**:
  `Papers.arxiv_2511_14471.complianceBallastDelta_scaleEmissions_strictMono`,
  `Papers.arxiv_2511_14471.emissionIncrease_scaleEmissions_strictMono`,
  `Papers.arxiv_2511_14471.substitutedEmission_scaleEmissions_strictMono`.
- **Ballast-substitution cost and profit sensitivity**:
  `Papers.arxiv_2511_14471.substitutionCost`,
  `Papers.arxiv_2511_14471.substitutionCost_lt_of_targetCii_lt`,
  `Papers.arxiv_2511_14471.substitutionCost_scaleEmissions_strictMono`.
- **Concrete bulk-carrier witnesses (Table 7)**:
  `Papers.arxiv_2511_14471.table6BulkCarrier_standard_tightening_witness`,
  `Papers.arxiv_2511_14471.table6BulkCarrier_lowCarbon_mitigation_witness`,
  `Papers.arxiv_2511_14471.table6BulkCarrier_scaleEmissions_joint_witness`,
  `Papers.arxiv_2511_14471.table6BulkCarrier_profit_sensitivity_witness`.

## Source correspondence

Anchored to `Arxiv_Draft.tex` (`arXiv:2511.14471v1`):

- `\label{appendix:supply_cii_exp}` (Appendix B.2), Figure 12 (`\label{fig:CII_robust}`,
  `Figure/CII_robust_profit_plot.png`, `Figure/CII_robust_carbon_plot.png`), and Table 7:
  `VesselEmissionSpec.scaleEmissions`,
  `AnnualShipBaseline.scaleLadenEmission`, `baselineEmission_scaleEmissions`,
  `baselineDist_scaleLadenEmission`, `baselineSupplyCii_scaleEmissions`,
  `VesselEmissionSpec.HasOrderedRates.scaleEmissions`,
  `VesselEmissionSpec.HasBallastAbovePortIntensity.scaleEmissions`,
  `complianceBallastDelta_lt_of_targetCii_lt`,
  `substitutedEmission_complianceBallastDelta_lt_of_targetCii_lt`,
  `complianceBallastDelta_scaleEmissions_strictMono`,
  `emissionIncrease_scaleEmissions_strictMono`,
  `substitutedEmission_scaleEmissions_strictMono`, `substitutionCost`, `substitutionCost_def`,
  `substitutionCost_apply`, `substitutionCost_lt_of_targetCii_lt`,
  `substitutionCost_scaleEmissions_strictMono`,
  `table6BulkCarrier_standard_tightening_witness`,
  `table6BulkCarrier_lowCarbon_mitigation_witness`,
  `table6BulkCarrier_scaleEmissions_joint_witness`,
  `table6BulkCarrier_profit_sensitivity_witness`.

## Formalization notes

In `Arxiv_Draft.tex` (`\label{sec:instance}`, line 602, and Table 7,
line 677), the lenient Rate D Supply-based CII benchmark is `11.8` g/(t$\cdot$nmile) and the
stricter Rate A benchmark is `8.6` g/(t$\cdot$nmile). In Appendix B.2
(`\label{appendix:supply_cii_exp}`, line 1090), the prose parenthetically swaps the two numbers
when writing "from Rate D (8.6 g/(ton$\cdot$nmile)) to Rate A (11.8 g/(ton$\cdot$nmile))".
`table6BulkCarrier_standard_tightening_witness` formalizes the tightening from lenient Rate D
(`118 / 10`) to strict Rate A (`86 / 10`) via `complianceBallastDelta_lt_of_targetCii_lt` and
`substitutedEmission_complianceBallastDelta_lt_of_targetCii_lt`.
-/

public section

namespace Papers.arxiv_2511_14471

section LowCarbonMitigation

/-- Scales laden, ballast, and port carbon emission rates of `spec` by a low-carbon technology
factor $\mu$ while keeping deadweight capacity and sailing speed fixed. -/
def VesselEmissionSpec.scaleEmissions (spec : VesselEmissionSpec) (μ : ℝ) :
    VesselEmissionSpec where
  capacity := spec.capacity
  speed := spec.speed
  ladenRate := μ * spec.ladenRate
  ballastRate := μ * spec.ballastRate
  portRate := μ * spec.portRate

theorem VesselEmissionSpec.scaleEmissions_def (spec : VesselEmissionSpec) (μ : ℝ) :
    spec.scaleEmissions μ =
      { capacity := spec.capacity
        speed := spec.speed
        ladenRate := μ * spec.ladenRate
        ballastRate := μ * spec.ballastRate
        portRate := μ * spec.portRate } := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.scaleEmissions_capacity (spec : VesselEmissionSpec) (μ : ℝ) :
    (spec.scaleEmissions μ).capacity = spec.capacity := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.scaleEmissions_speed (spec : VesselEmissionSpec) (μ : ℝ) :
    (spec.scaleEmissions μ).speed = spec.speed := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.scaleEmissions_ladenRate (spec : VesselEmissionSpec) (μ : ℝ) :
    (spec.scaleEmissions μ).ladenRate = μ * spec.ladenRate := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.scaleEmissions_ballastRate (spec : VesselEmissionSpec) (μ : ℝ) :
    (spec.scaleEmissions μ).ballastRate = μ * spec.ballastRate := by rfl

@[simp, grind =]
theorem VesselEmissionSpec.scaleEmissions_portRate (spec : VesselEmissionSpec) (μ : ℝ) :
    (spec.scaleEmissions μ).portRate = μ * spec.portRate := by rfl

/-- Scales baseline annual laden carbon emissions by technology factor $\mu$ while preserving laden
distance, baseline ballast distance, and baseline port stay. -/
def AnnualShipBaseline.scaleLadenEmission (base : AnnualShipBaseline) (μ : ℝ) :
    AnnualShipBaseline where
  ladenDist := base.ladenDist
  ladenEmission := μ * base.ladenEmission
  ballastDist0 := base.ballastDist0
  portTime0 := base.portTime0

theorem AnnualShipBaseline.scaleLadenEmission_def (base : AnnualShipBaseline) (μ : ℝ) :
    base.scaleLadenEmission μ =
      { ladenDist := base.ladenDist
        ladenEmission := μ * base.ladenEmission
        ballastDist0 := base.ballastDist0
        portTime0 := base.portTime0 } := by rfl

@[simp, grind =]
theorem AnnualShipBaseline.scaleLadenEmission_ladenDist (base : AnnualShipBaseline) (μ : ℝ) :
    (base.scaleLadenEmission μ).ladenDist = base.ladenDist := by rfl

@[simp, grind =]
theorem AnnualShipBaseline.scaleLadenEmission_ladenEmission (base : AnnualShipBaseline) (μ : ℝ) :
    (base.scaleLadenEmission μ).ladenEmission = μ * base.ladenEmission := by rfl

@[simp, grind =]
theorem AnnualShipBaseline.scaleLadenEmission_ballastDist0 (base : AnnualShipBaseline) (μ : ℝ) :
    (base.scaleLadenEmission μ).ballastDist0 = base.ballastDist0 := by rfl

@[simp, grind =]
theorem AnnualShipBaseline.scaleLadenEmission_portTime0 (base : AnnualShipBaseline) (μ : ℝ) :
    (base.scaleLadenEmission μ).portTime0 = base.portTime0 := by rfl

/-- Scaling vessel emission rates and laden emissions by $\mu$ scales baseline annual emissions
linearly by $\mu$. -/
theorem baselineEmission_scaleEmissions (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (μ : ℝ) :
    baselineEmission (spec.scaleEmissions μ) (base.scaleLadenEmission μ) =
      μ * baselineEmission spec base := by
  simp only [baselineEmission_apply, VesselEmissionSpec.scaleEmissions_ballastRate,
    VesselEmissionSpec.scaleEmissions_portRate, AnnualShipBaseline.scaleLadenEmission_ladenEmission,
    AnnualShipBaseline.scaleLadenEmission_ballastDist0,
    AnnualShipBaseline.scaleLadenEmission_portTime0]
  ring

/-- Scaling laden emissions leaves baseline annual sailing distance unchanged. -/
theorem baselineDist_scaleLadenEmission (base : AnnualShipBaseline) (μ : ℝ) :
    baselineDist (base.scaleLadenEmission μ) = baselineDist base := by
  simp only [baselineDist_apply, AnnualShipBaseline.scaleLadenEmission_ladenDist,
    AnnualShipBaseline.scaleLadenEmission_ballastDist0]

/-- Scaling vessel emission rates and laden emissions by $\mu$ scales the baseline Supply-based CII
linearly by $\mu$. -/
theorem baselineSupplyCii_scaleEmissions (spec : VesselEmissionSpec) (base : AnnualShipBaseline)
    (μ : ℝ) :
    baselineSupplyCii (spec.scaleEmissions μ) (base.scaleLadenEmission μ) =
      μ * baselineSupplyCii spec base := by
  rw [baselineSupplyCii_def, baselineSupplyCii_def, baselineEmission_scaleEmissions,
    baselineDist_scaleLadenEmission, VesselEmissionSpec.scaleEmissions_capacity, supplyCii_def,
    supplyCii_def, mul_div_assoc]

/-- Positive emission scaling $\mu > 0$ preserves `VesselEmissionSpec.HasOrderedRates`. -/
theorem VesselEmissionSpec.HasOrderedRates.scaleEmissions {spec : VesselEmissionSpec}
    (h : spec.HasOrderedRates) {μ : ℝ} (hμ : 0 < μ) :
    (spec.scaleEmissions μ).HasOrderedRates := by
  rw [VesselEmissionSpec.hasOrderedRates_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨mul_pos hμ h1, mul_lt_mul_of_pos_left h2 hμ, mul_nonneg hμ.le h3⟩

/-- Positive emission scaling $\mu > 0$ preserves `VesselEmissionSpec.HasBallastAbovePortIntensity`.
-/
theorem VesselEmissionSpec.HasBallastAbovePortIntensity.scaleEmissions {spec : VesselEmissionSpec}
    (h : spec.HasBallastAbovePortIntensity) {μ : ℝ} (hμ : 0 < μ) :
    (spec.scaleEmissions μ).HasBallastAbovePortIntensity := by
  rw [VesselEmissionSpec.hasBallastAbovePortIntensity_iff] at h ⊢
  rw [VesselEmissionSpec.scaleEmissions_portRate, VesselEmissionSpec.scaleEmissions_speed,
    VesselEmissionSpec.scaleEmissions_ballastRate, mul_div_assoc]
  exact mul_lt_mul_of_pos_left h hμ

/-- Tightening a feasible Supply-based CII standard from $\tau_2$ to $\tau_1 < \tau_2$ (with
$\tau_2 \le \mathrm{baselineSupplyCii}$) strictly increases the required compliance ballast
distance. -/
theorem complianceBallastDelta_lt_of_targetCii_lt {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {τ₁ τ₂ : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed)
    (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate) (hFeas₁ : spec.IsFeasibleTarget τ₁)
    (hStrict₁ : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * τ₁) (hτ : τ₁ < τ₂)
    (hActive₂ : τ₂ ≤ baselineSupplyCii spec base) :
    complianceBallastDelta spec base τ₂ < complianceBallastDelta spec base τ₁ := by
  have hDen₁ : 0 < spec.capacity * τ₁ - (spec.ballastRate - spec.portRate / spec.speed) :=
    sub_pos.mpr ((strict_denom_of_feasibleTarget hSpeed hPort hFeas₁).2 hStrict₁)
  have hCτ : spec.capacity * τ₁ < spec.capacity * τ₂ := mul_lt_mul_of_pos_left hτ hC
  have hDen₂ : 0 < spec.capacity * τ₂ - (spec.ballastRate - spec.portRate / spec.speed) := by
    linarith
  have hCD : 0 < spec.capacity * baselineDist base := mul_pos hC hD0
  rw [baselineSupplyCii_def, supplyCii_def, le_div_iff₀ hCD] at hActive₂
  have hNum₂_nonneg : 0 ≤ baselineEmission spec base - spec.capacity * baselineDist base * τ₂ := by
    linarith
  have hNumLt :
      baselineEmission spec base - spec.capacity * baselineDist base * τ₂ <
        baselineEmission spec base - spec.capacity * baselineDist base * τ₁ := by
    nlinarith [mul_lt_mul_of_pos_left hτ hCD]
  rw [complianceBallastDelta_def, complianceBallastDelta_def, div_lt_div_iff₀ hDen₂ hDen₁]
  nlinarith

/-- Tightening a feasible Supply-based CII standard from $\tau_2$ to $\tau_1 < \tau_2$ strictly
increases the resulting compliant annual carbon emissions whenever ballast emission intensity
exceeds port emission intensity. -/
theorem substitutedEmission_complianceBallastDelta_lt_of_targetCii_lt {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {τ₁ τ₂ : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed)
    (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate)
    (hA2 : spec.HasBallastAbovePortIntensity) (hFeas₁ : spec.IsFeasibleTarget τ₁)
    (hStrict₁ : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * τ₁) (hτ : τ₁ < τ₂)
    (hActive₂ : τ₂ ≤ baselineSupplyCii spec base) :
    substitutedEmission spec base (complianceBallastDelta spec base τ₂) <
      substitutedEmission spec base (complianceBallastDelta spec base τ₁) := by
  have hΔLt :=
    complianceBallastDelta_lt_of_targetCii_lt hC hSpeed hD0 hPort hFeas₁ hStrict₁ hτ hActive₂
  have hDiff₁ :=
    substitutedEmission_sub_baselineEmission spec base (complianceBallastDelta spec base τ₁)
  have hDiff₂ :=
    substitutedEmission_sub_baselineEmission spec base (complianceBallastDelta spec base τ₂)
  rw [VesselEmissionSpec.hasBallastAbovePortIntensity_iff] at hA2
  have hRatePos : 0 < spec.ballastRate - spec.portRate / spec.speed := sub_pos.mpr hA2
  nlinarith

private lemma scaleEmissions_denom_and_gap {spec : VesselEmissionSpec} {base : AnnualShipBaseline}
    {targetCii μ₁ μ₂ : ℝ} (hC : 0 < spec.capacity) (hSpeed : 0 < spec.speed)
    (hD0 : 0 < baselineDist base) (hA1 : spec.HasOrderedRates) {hμ₁ : 0 < μ₁} (hμ : μ₁ < μ₂)
    (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hActive₂ :
      targetCii < baselineSupplyCii (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂)) :
    0 < targetCii ∧
      (spec.scaleEmissions μ₁).IsFeasibleTarget targetCii ∧
      (0 < (spec.scaleEmissions μ₁).portRate ∨
        (spec.scaleEmissions μ₁).ballastRate < (spec.scaleEmissions μ₁).capacity * targetCii) ∧
      0 < baselineEmission spec base -
        baselineDist base * (spec.ballastRate - spec.portRate / spec.speed) := by
  rw [VesselEmissionSpec.hasOrderedRates_iff] at hA1
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  rw [VesselEmissionSpec.isFeasibleTarget_iff, VesselEmissionSpec.scaleEmissions_ballastRate,
    VesselEmissionSpec.scaleEmissions_capacity] at hFeas₂
  have hCτPos : 0 < spec.capacity * targetCii := (mul_pos hμ₂ hA1.1).trans_le hFeas₂
  have hτPos : 0 < targetCii := (mul_pos_iff_of_pos_left hC).mp hCτPos
  have hStrict₁_right :
      (spec.scaleEmissions μ₁).ballastRate < (spec.scaleEmissions μ₁).capacity * targetCii := by
    rw [VesselEmissionSpec.scaleEmissions_ballastRate, VesselEmissionSpec.scaleEmissions_capacity]
    exact (mul_lt_mul_of_pos_right hμ hA1.1).trans_le hFeas₂
  have hFeas₁ : (spec.scaleEmissions μ₁).IsFeasibleTarget targetCii :=
    (VesselEmissionSpec.isFeasibleTarget_iff _ _).mpr hStrict₁_right.le
  have hCD : 0 < spec.capacity * baselineDist base := mul_pos hC hD0
  rw [baselineSupplyCii_scaleEmissions, baselineSupplyCii_def, supplyCii_def, ← mul_div_assoc,
    lt_div_iff₀ hCD] at hActive₂
  have hPortDivNonneg : 0 ≤ spec.portRate / spec.speed := div_nonneg hA1.2.2 hSpeed.le
  have hGapPos :
      0 < baselineEmission spec base -
        baselineDist base * (spec.ballastRate - spec.portRate / spec.speed) := by
    have h1 : μ₂ * (baselineDist base * spec.ballastRate) ≤
        targetCii * (spec.capacity * baselineDist base) := by
      nlinarith
    have h2 : μ₂ * (baselineDist base * (spec.ballastRate - spec.portRate / spec.speed)) ≤
        μ₂ * (baselineDist base * spec.ballastRate) := by
      nlinarith [mul_nonneg hD0.le hPortDivNonneg]
    have h3 : μ₂ * (baselineDist base * (spec.ballastRate - spec.portRate / spec.speed)) <
        μ₂ * baselineEmission spec base := (h2.trans h1).trans_lt hActive₂
    nlinarith
  exact ⟨hτPos, hFeas₁, Or.inr hStrict₁_right, hGapPos⟩

/-- Low-carbon technology mitigation of compliance ballast distance: for a fixed target standard
`targetCii` that remains active at technology factor $\mu_2$ (for example whenever active at
$\mu_1$), lowering ship emissions from $\mu_2$ to $\mu_1$ ($0 < \mu_1 < \mu_2$) strictly decreases
`complianceBallastDelta`. -/
theorem complianceBallastDelta_scaleEmissions_strictMono {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii μ₁ μ₂ : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hA1 : spec.HasOrderedRates)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hStrict₂ :
      0 < (spec.scaleEmissions μ₂).portRate ∨
        (spec.scaleEmissions μ₂).ballastRate < (spec.scaleEmissions μ₂).capacity * targetCii)
    (hActive₂ :
      targetCii < baselineSupplyCii (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂)) :
    complianceBallastDelta (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁) targetCii <
      complianceBallastDelta (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂) targetCii := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  obtain ⟨hτPos, hFeas₁, hStrict₁, hGapPos⟩ :=
    scaleEmissions_denom_and_gap hC hSpeed hD0 hA1 (hμ₁ := hμ₁) hμ hFeas₂ hActive₂
  have hPort₁ : 0 ≤ (spec.scaleEmissions μ₁).portRate :=
    ((VesselEmissionSpec.hasOrderedRates_iff _).mp (hA1.scaleEmissions hμ₁)).2.2
  have hPort₂ : 0 ≤ (spec.scaleEmissions μ₂).portRate :=
    ((VesselEmissionSpec.hasOrderedRates_iff _).mp (hA1.scaleEmissions hμ₂)).2.2
  have hDen₁ :
      0 < (spec.scaleEmissions μ₁).capacity * targetCii -
        ((spec.scaleEmissions μ₁).ballastRate -
          (spec.scaleEmissions μ₁).portRate / (spec.scaleEmissions μ₁).speed) :=
    sub_pos.mpr
      ((strict_denom_of_feasibleTarget (spec := spec.scaleEmissions μ₁) hSpeed
        hPort₁ hFeas₁).2 hStrict₁)
  have hDen₂ :
      0 < (spec.scaleEmissions μ₂).capacity * targetCii -
        ((spec.scaleEmissions μ₂).ballastRate -
          (spec.scaleEmissions μ₂).portRate / (spec.scaleEmissions μ₂).speed) :=
    sub_pos.mpr
      ((strict_denom_of_feasibleTarget (spec := spec.scaleEmissions μ₂) hSpeed
        hPort₂ hFeas₂).2 hStrict₂)
  rw [complianceBallastDelta_def, complianceBallastDelta_def, div_lt_div_iff₀ hDen₁ hDen₂]
  simp only [baselineEmission_scaleEmissions, baselineDist_scaleLadenEmission,
    VesselEmissionSpec.scaleEmissions_capacity, VesselEmissionSpec.scaleEmissions_ballastRate,
    VesselEmissionSpec.scaleEmissions_portRate,
    VesselEmissionSpec.scaleEmissions_speed] at hDen₁ hDen₂ ⊢
  have hDiffAlg :
      (μ₂ * baselineEmission spec base - spec.capacity * baselineDist base * targetCii) *
          (spec.capacity * targetCii -
            (μ₁ * spec.ballastRate - μ₁ * spec.portRate / spec.speed)) -
        (μ₁ * baselineEmission spec base - spec.capacity * baselineDist base * targetCii) *
          (spec.capacity * targetCii -
            (μ₂ * spec.ballastRate - μ₂ * spec.portRate / spec.speed)) =
      (μ₂ - μ₁) * (spec.capacity * targetCii) *
        (baselineEmission spec base -
          baselineDist base * (spec.ballastRate - spec.portRate / spec.speed)) := by
    ring
  have hPosProd :
      0 < (μ₂ - μ₁) * (spec.capacity * targetCii) *
        (baselineEmission spec base -
          baselineDist base * (spec.ballastRate - spec.portRate / spec.speed)) :=
    mul_pos (mul_pos (sub_pos.mpr hμ) (mul_pos hC hτPos)) hGapPos
  linarith

private lemma scaleEmissions_active_and_nonneg {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii μ₁ μ₂ : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hM0 : 0 < baselineEmission spec base)
    (hA1 : spec.HasOrderedRates) (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hStrict₂ :
      0 < (spec.scaleEmissions μ₂).portRate ∨
        (spec.scaleEmissions μ₂).ballastRate < (spec.scaleEmissions μ₂).capacity * targetCii)
    (hActive₁ :
      targetCii ≤ baselineSupplyCii (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁)) :
    let spec₁ := spec.scaleEmissions μ₁
    let base₁ := base.scaleLadenEmission μ₁
    let spec₂ := spec.scaleEmissions μ₂
    let base₂ := base.scaleLadenEmission μ₂
    0 < targetCii ∧
      spec₁.IsFeasibleTarget targetCii ∧
      (0 < spec₁.portRate ∨ spec₁.ballastRate < spec₁.capacity * targetCii) ∧
      targetCii < baselineSupplyCii spec₂ base₂ ∧
      0 ≤ complianceBallastDelta spec₁ base₁ targetCii ∧
      complianceBallastDelta spec₁ base₁ targetCii <
        complianceBallastDelta spec₂ base₂ targetCii := by
  intro spec₁ base₁ spec₂ base₂
  have hBasePos : 0 < baselineSupplyCii spec base := by
    rw [baselineSupplyCii_def, supplyCii_def]
    exact div_pos hM0 (mul_pos hC hD0)
  have hActive₂ : targetCii < baselineSupplyCii spec₂ base₂ := by
    refine hActive₁.trans_lt ?_
    rw [baselineSupplyCii_scaleEmissions, baselineSupplyCii_scaleEmissions]
    exact mul_lt_mul_of_pos_right hμ hBasePos
  obtain ⟨hτPos, hFeas₁, hStrict₁, _⟩ :=
    scaleEmissions_denom_and_gap hC hSpeed hD0 hA1 (hμ₁ := hμ₁) hμ hFeas₂ hActive₂
  have hΔLt :=
    complianceBallastDelta_scaleEmissions_strictMono hC hSpeed hD0 hA1 hμ₁ hμ hFeas₂ hStrict₂
      hActive₂
  have hPort₁ : 0 ≤ spec₁.portRate :=
    ((VesselEmissionSpec.hasOrderedRates_iff _).mp (hA1.scaleEmissions hμ₁)).2.2
  have hDen₁ :
      0 < spec₁.capacity * targetCii - (spec₁.ballastRate - spec₁.portRate / spec₁.speed) :=
    sub_pos.mpr
      ((strict_denom_of_feasibleTarget (spec := spec₁) hSpeed hPort₁ hFeas₁).2 hStrict₁)
  have hD0₁ : 0 < baselineDist base₁ := by
    rw [baselineDist_scaleLadenEmission]
    exact hD0
  have hCD₁ : 0 < spec₁.capacity * baselineDist base₁ := mul_pos hC hD0₁
  have hΔ₁Nonneg : 0 ≤ complianceBallastDelta spec₁ base₁ targetCii := by
    have hLe := hActive₁
    rw [baselineSupplyCii_def, supplyCii_def, le_div_iff₀ hCD₁] at hLe
    rw [complianceBallastDelta_def]
    exact div_nonneg (by linarith) hDen₁.le
  exact ⟨hτPos, hFeas₁, hStrict₁, hActive₂, hΔ₁Nonneg, hΔLt⟩

/-- Low-carbon technology mitigation of paradoxical emission increase: when `targetCii` is at most
the baseline CII at $\mu_1$ and $0 < \mu_1 < \mu_2$, the emission increase
$M_{\mathrm{new}}(\Delta^*) - M_0$ induced by ballast compliance is strictly smaller at $\mu_1$
than at $\mu_2$. -/
theorem emissionIncrease_scaleEmissions_strictMono {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii μ₁ μ₂ : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hM0 : 0 < baselineEmission spec base)
    (hA1 : spec.HasOrderedRates) (hA2 : spec.HasBallastAbovePortIntensity) (hμ₁ : 0 < μ₁)
    (hμ : μ₁ < μ₂) (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hStrict₂ :
      0 < (spec.scaleEmissions μ₂).portRate ∨
        (spec.scaleEmissions μ₂).ballastRate < (spec.scaleEmissions μ₂).capacity * targetCii)
    (hActive₁ :
      targetCii ≤ baselineSupplyCii (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁)) :
    let spec₁ := spec.scaleEmissions μ₁
    let base₁ := base.scaleLadenEmission μ₁
    let spec₂ := spec.scaleEmissions μ₂
    let base₂ := base.scaleLadenEmission μ₂
    substitutedEmission spec₁ base₁ (complianceBallastDelta spec₁ base₁ targetCii) -
        baselineEmission spec₁ base₁ <
      substitutedEmission spec₂ base₂ (complianceBallastDelta spec₂ base₂ targetCii) -
        baselineEmission spec₂ base₂ := by
  intro spec₁ base₁ spec₂ base₂
  obtain ⟨_, _, _, _, hΔ₁Nonneg, hΔLt⟩ :=
    scaleEmissions_active_and_nonneg hC hSpeed hD0 hM0 hA1 hμ₁ hμ hFeas₂ hStrict₂ hActive₁
  rw [substitutedEmission_sub_baselineEmission, substitutedEmission_sub_baselineEmission]
  rw [VesselEmissionSpec.hasBallastAbovePortIntensity_iff] at hA2
  have hδPos : 0 < spec.ballastRate - spec.portRate / spec.speed := sub_pos.mpr hA2
  have hRate₁ :
      spec₁.ballastRate - spec₁.portRate / spec₁.speed =
        μ₁ * (spec.ballastRate - spec.portRate / spec.speed) := by
    simp only [spec₁, VesselEmissionSpec.scaleEmissions_ballastRate,
      VesselEmissionSpec.scaleEmissions_portRate, VesselEmissionSpec.scaleEmissions_speed]
    ring
  have hRate₂ :
      spec₂.ballastRate - spec₂.portRate / spec₂.speed =
        μ₂ * (spec.ballastRate - spec.portRate / spec.speed) := by
    simp only [spec₂, VesselEmissionSpec.scaleEmissions_ballastRate,
      VesselEmissionSpec.scaleEmissions_portRate, VesselEmissionSpec.scaleEmissions_speed]
    ring
  rw [hRate₁, hRate₂]
  have hStep1 :
      μ₁ * (spec.ballastRate - spec.portRate / spec.speed) *
          complianceBallastDelta spec₁ base₁ targetCii ≤
        μ₂ * (spec.ballastRate - spec.portRate / spec.speed) *
          complianceBallastDelta spec₁ base₁ targetCii :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ.le hδPos.le) hΔ₁Nonneg
  have hStep2 :
      μ₂ * (spec.ballastRate - spec.portRate / spec.speed) *
          complianceBallastDelta spec₁ base₁ targetCii <
        μ₂ * (spec.ballastRate - spec.portRate / spec.speed) *
          complianceBallastDelta spec₂ base₂ targetCii :=
    mul_lt_mul_of_pos_left hΔLt (mul_pos (hμ₁.trans hμ) hδPos)
  exact hStep1.trans_lt hStep2

/-- Low-carbon technology mitigation of total annual emissions: for a fixed target standard
`targetCii` at most the baseline CII at $\mu_1$ and $0 < \mu_1 < \mu_2$, achieving exact compliance
at $\mu_1$ yields strictly lower total annual carbon emissions than at $\mu_2$. -/
theorem substitutedEmission_scaleEmissions_strictMono {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii μ₁ μ₂ : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hM0 : 0 < baselineEmission spec base)
    (hA1 : spec.HasOrderedRates) (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hStrict₂ :
      0 < (spec.scaleEmissions μ₂).portRate ∨
        (spec.scaleEmissions μ₂).ballastRate < (spec.scaleEmissions μ₂).capacity * targetCii)
    (hActive₁ :
      targetCii ≤ baselineSupplyCii (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁)) :
    let spec₁ := spec.scaleEmissions μ₁
    let base₁ := base.scaleLadenEmission μ₁
    let spec₂ := spec.scaleEmissions μ₂
    let base₂ := base.scaleLadenEmission μ₂
    substitutedEmission spec₁ base₁ (complianceBallastDelta spec₁ base₁ targetCii) <
      substitutedEmission spec₂ base₂ (complianceBallastDelta spec₂ base₂ targetCii) := by
  intro spec₁ base₁ spec₂ base₂
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  obtain ⟨hτPos, hFeas₁, hStrict₁, hActive₂, hΔ₁Nonneg, hΔLt⟩ :=
    scaleEmissions_active_and_nonneg hC hSpeed hD0 hM0 hA1 hμ₁ hμ hFeas₂ hStrict₂ hActive₁
  have hPort₁ : 0 ≤ spec₁.portRate :=
    ((VesselEmissionSpec.hasOrderedRates_iff _).mp (hA1.scaleEmissions hμ₁)).2.2
  have hPort₂ : 0 ≤ spec₂.portRate :=
    ((VesselEmissionSpec.hasOrderedRates_iff _).mp (hA1.scaleEmissions hμ₂)).2.2
  have hD0₁ : 0 < baselineDist base₁ := by
    rw [baselineDist_scaleLadenEmission]
    exact hD0
  have hD0₂ : 0 < baselineDist base₂ := by
    rw [baselineDist_scaleLadenEmission]
    exact hD0
  have hEq₁ :=
    substitutedSupplyCii_complianceBallastDelta (spec := spec₁) (base := base₁) hC hSpeed hD0₁
      hPort₁ hFeas₁ hStrict₁ hActive₁
  have hEq₂ :=
    substitutedSupplyCii_complianceBallastDelta (spec := spec₂) (base := base₂) hC hSpeed hD0₂
      hPort₂ hFeas₂ hStrict₂ hActive₂.le
  have hDist₁Pos :
      0 < spec.capacity * (baselineDist base + complianceBallastDelta spec₁ base₁ targetCii) :=
    mul_pos hC (by linarith)
  have hDist₂Pos :
      0 < spec.capacity * (baselineDist base + complianceBallastDelta spec₂ base₂ targetCii) :=
    mul_pos hC (by linarith)
  rw [substitutedSupplyCii_def, supplyCii_def, substitutedDist_def,
    baselineDist_scaleLadenEmission, VesselEmissionSpec.scaleEmissions_capacity,
    div_eq_iff hDist₁Pos.ne'] at hEq₁
  rw [substitutedSupplyCii_def, supplyCii_def, substitutedDist_def,
    baselineDist_scaleLadenEmission, VesselEmissionSpec.scaleEmissions_capacity,
    div_eq_iff hDist₂Pos.ne'] at hEq₂
  rw [hEq₁, hEq₂]
  nlinarith [mul_pos hC hτPos]

/-- Concrete standard-tightening witness on `table6BulkCarrierSpec` and
`table6BulkCarrierBaseline` (calibrated to Table 7): tightening the
Supply-based CII benchmark from lenient Rate D (`118 / 10` g/(t$\cdot$nmile)) to strict Rate A
(`86 / 10` g/(t$\cdot$nmile)) strictly increases both the required compliance ballast distance and
total annual carbon emissions (note that `Arxiv_Draft.tex:1090` in Appendix B.2, parenthetically
swaps `8.6` and `11.8` relative to lines 602 and
677). -/
theorem table6BulkCarrier_standard_tightening_witness :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let τLenient : ℝ := 118 / 10
    let τStrict : ℝ := 86 / 10
    complianceBallastDelta spec base τLenient < complianceBallastDelta spec base τStrict ∧
      substitutedEmission spec base (complianceBallastDelta spec base τLenient) <
        substitutedEmission spec base (complianceBallastDelta spec base τStrict) := by
  have hSpec := table6BulkCarrierSpec_pos_and_assumptions
  have hBase := table6BulkCarrierBaseline_pos_and_cii
  have hOrd := (VesselEmissionSpec.hasOrderedRates_iff table6BulkCarrierSpec).mp hSpec.2.2.1
  have hStrictPort :
      0 < table6BulkCarrierSpec.portRate ∨
        table6BulkCarrierSpec.ballastRate < table6BulkCarrierSpec.capacity * (86 / 10) := by
    left
    simp only [table6BulkCarrierSpec_portRate]
    norm_num
  have hTauLt : (86 / 10 : ℝ) < 118 / 10 := by norm_num
  have hActiveLenient :
      (118 / 10 : ℝ) ≤ baselineSupplyCii table6BulkCarrierSpec table6BulkCarrierBaseline := by
    rw [hBase.2.2.2.2.2]
    norm_num
  refine ⟨?_, ?_⟩
  · exact complianceBallastDelta_lt_of_targetCii_lt hSpec.1 hSpec.2.1 hBase.2.2.2.1 hOrd.2.2
      hSpec.2.2.2.2.1 hStrictPort hTauLt hActiveLenient
  · exact substitutedEmission_complianceBallastDelta_lt_of_targetCii_lt hSpec.1 hSpec.2.1
      hBase.2.2.2.1 hOrd.2.2 hSpec.2.2.2.1 hSpec.2.2.2.2.1 hStrictPort hTauLt hActiveLenient

/-- Concrete instantiation of low-carbon mitigation (Appendix B.2, `Arxiv_Draft.tex:1090`) on
`table6BulkCarrierSpec` and
`table6BulkCarrierBaseline` (Table 7) at the strict benchmark `8.6`
across the 70%, 80%, 90%, and 100% emission levels. -/
theorem table6BulkCarrier_lowCarbon_mitigation_witness :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let τ : ℝ := 86 / 10
    complianceBallastDelta (spec.scaleEmissions (7 / 10)) (base.scaleLadenEmission (7 / 10)) τ <
        complianceBallastDelta (spec.scaleEmissions (8 / 10))
          (base.scaleLadenEmission (8 / 10)) τ ∧
      complianceBallastDelta (spec.scaleEmissions (8 / 10)) (base.scaleLadenEmission (8 / 10)) τ <
        complianceBallastDelta (spec.scaleEmissions (9 / 10))
          (base.scaleLadenEmission (9 / 10)) τ ∧
      complianceBallastDelta (spec.scaleEmissions (9 / 10)) (base.scaleLadenEmission (9 / 10)) τ <
        complianceBallastDelta (spec.scaleEmissions 1) (base.scaleLadenEmission 1) τ ∧
      substitutedEmission (spec.scaleEmissions (7 / 10)) (base.scaleLadenEmission (7 / 10))
          (complianceBallastDelta (spec.scaleEmissions (7 / 10))
            (base.scaleLadenEmission (7 / 10)) τ) <
        substitutedEmission (spec.scaleEmissions 1) (base.scaleLadenEmission 1)
          (complianceBallastDelta (spec.scaleEmissions 1) (base.scaleLadenEmission 1) τ) := by
  simp only [complianceBallastDelta_apply, substitutedEmission_apply, baselineEmission_apply,
    baselineDist_apply, VesselEmissionSpec.scaleEmissions_def,
    AnnualShipBaseline.scaleLadenEmission_def, table6BulkCarrierSpec_def,
    table6BulkCarrierBaseline_def]
  norm_num

/-- Concrete joint-hypothesis witness instantiating
`complianceBallastDelta_scaleEmissions_strictMono`, `emissionIncrease_scaleEmissions_strictMono`,
and `substitutedEmission_scaleEmissions_strictMono` on `table6BulkCarrierSpec` and
`table6BulkCarrierBaseline` comparing `70%` and `100%` emission levels at the strict `8.6` CII
benchmark. -/
theorem table6BulkCarrier_scaleEmissions_joint_witness :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let τ : ℝ := 86 / 10
    let spec₁ := spec.scaleEmissions (7 / 10)
    let base₁ := base.scaleLadenEmission (7 / 10)
    let spec₂ := spec.scaleEmissions 1
    let base₂ := base.scaleLadenEmission 1
    complianceBallastDelta spec₁ base₁ τ < complianceBallastDelta spec₂ base₂ τ ∧
      (substitutedEmission spec₁ base₁ (complianceBallastDelta spec₁ base₁ τ) -
          baselineEmission spec₁ base₁ <
        substitutedEmission spec₂ base₂ (complianceBallastDelta spec₂ base₂ τ) -
          baselineEmission spec₂ base₂) ∧
      substitutedEmission spec₁ base₁ (complianceBallastDelta spec₁ base₁ τ) <
        substitutedEmission spec₂ base₂ (complianceBallastDelta spec₂ base₂ τ) := by
  have hSpec := table6BulkCarrierSpec_pos_and_assumptions
  have hBase := table6BulkCarrierBaseline_pos_and_cii
  have hμ₁ : (0 : ℝ) < 7 / 10 := by norm_num
  have hμ : (7 / 10 : ℝ) < 1 := by norm_num
  have hFeas₂ : (table6BulkCarrierSpec.scaleEmissions 1).IsFeasibleTarget (86 / 10) := by
    rw [VesselEmissionSpec.isFeasibleTarget_iff, VesselEmissionSpec.scaleEmissions_ballastRate,
      VesselEmissionSpec.scaleEmissions_capacity, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_capacity]
    norm_num
  have hStrict₂ :
      0 < (table6BulkCarrierSpec.scaleEmissions 1).portRate ∨
        (table6BulkCarrierSpec.scaleEmissions 1).ballastRate <
          (table6BulkCarrierSpec.scaleEmissions 1).capacity * (86 / 10) := by
    left
    rw [VesselEmissionSpec.scaleEmissions_portRate, table6BulkCarrierSpec_portRate]
    norm_num
  have hActive₁ :
      (86 / 10 : ℝ) ≤
        baselineSupplyCii (table6BulkCarrierSpec.scaleEmissions (7 / 10))
          (table6BulkCarrierBaseline.scaleLadenEmission (7 / 10)) := by
    rw [baselineSupplyCii_scaleEmissions, hBase.2.2.2.2.2]
    norm_num
  have hActive₂ :
      (86 / 10 : ℝ) <
        baselineSupplyCii (table6BulkCarrierSpec.scaleEmissions 1)
          (table6BulkCarrierBaseline.scaleLadenEmission 1) := by
    rw [baselineSupplyCii_scaleEmissions, hBase.2.2.2.2.2]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact complianceBallastDelta_scaleEmissions_strictMono
      (spec := table6BulkCarrierSpec) (base := table6BulkCarrierBaseline)
      (targetCii := (86 / 10 : ℝ)) (μ₁ := (7 / 10 : ℝ)) (μ₂ := (1 : ℝ))
      hSpec.1 hSpec.2.1 hBase.2.2.2.1 hSpec.2.2.1 hμ₁ hμ hFeas₂ hStrict₂ hActive₂
  · exact emissionIncrease_scaleEmissions_strictMono
      (spec := table6BulkCarrierSpec) (base := table6BulkCarrierBaseline)
      (targetCii := (86 / 10 : ℝ)) (μ₁ := (7 / 10 : ℝ)) (μ₂ := (1 : ℝ))
      hSpec.1 hSpec.2.1 hBase.2.2.2.1 hBase.2.2.2.2.1 hSpec.2.2.1 hSpec.2.2.2.1
      hμ₁ hμ hFeas₂ hStrict₂ hActive₁
  · exact substitutedEmission_scaleEmissions_strictMono
      (spec := table6BulkCarrierSpec) (base := table6BulkCarrierBaseline)
      (targetCii := (86 / 10 : ℝ)) (μ₁ := (7 / 10 : ℝ)) (μ₂ := (1 : ℝ))
      hSpec.1 hSpec.2.1 hBase.2.2.2.1 hBase.2.2.2.2.1 hSpec.2.2.1
      hμ₁ hμ hFeas₂ hStrict₂ hActive₁

/-- Incremental operational cost $(c_{\mathrm{ballast}} - c_{\mathrm{port}}) \cdot (\Delta / e)$
(and negated net-profit impact) of substituting $\Delta / e$ time units of port stay for
$\Delta$ nautical miles of ballast sailing at speed $e$ and daily/hourly cost rates
$c_{\mathrm{ballast}}$ and $c_{\mathrm{port}}$. -/
noncomputable def substitutionCost (cBallast cPort speed Δ : ℝ) : ℝ :=
  (cBallast - cPort) * (Δ / speed)

theorem substitutionCost_def (cBallast cPort speed Δ : ℝ) :
    substitutionCost cBallast cPort speed Δ = (cBallast - cPort) * (Δ / speed) := by rfl

@[simp, grind =]
theorem substitutionCost_apply (cBallast cPort speed Δ : ℝ) :
    substitutionCost cBallast cPort speed Δ = (cBallast - cPort) * (Δ / speed) := by rfl

private lemma substitutionCost_lt_of_delta_lt {cBallast cPort speed Δ₁ Δ₂ : ℝ}
    (hcCost : cPort < cBallast) (hSpeed : 0 < speed) (hΔ : Δ₁ < Δ₂) :
    substitutionCost cBallast cPort speed Δ₁ < substitutionCost cBallast cPort speed Δ₂ ∧
      ∀ baseProfit : ℝ,
        baseProfit - substitutionCost cBallast cPort speed Δ₂ <
          baseProfit - substitutionCost cBallast cPort speed Δ₁ := by
  have hCostLt :
      substitutionCost cBallast cPort speed Δ₁ < substitutionCost cBallast cPort speed Δ₂ := by
    rw [substitutionCost_def, substitutionCost_def]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hΔ hSpeed) (sub_pos.mpr hcCost)
  exact ⟨hCostLt, fun baseProfit ↦ sub_lt_sub_left hCostLt baseProfit⟩

/-- Tightening a feasible Supply-based CII standard from $\tau_2$ to $\tau_1 < \tau_2$ (with
$\tau_2 \le \mathrm{baselineSupplyCii}$) strictly increases the ballast-substitution operational
cost and strictly reduces net profit whenever ballast sailing is costlier per unit time than
staying at port ($c_{\mathrm{port}} < c_{\mathrm{ballast}}$). -/
theorem substitutionCost_lt_of_targetCii_lt {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {τ₁ τ₂ cBallast cPort : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hPort : 0 ≤ spec.portRate)
    (hFeas₁ : spec.IsFeasibleTarget τ₁)
    (hStrict₁ : 0 < spec.portRate ∨ spec.ballastRate < spec.capacity * τ₁) (hτ : τ₁ < τ₂)
    (hActive₂ : τ₂ ≤ baselineSupplyCii spec base) (hcCost : cPort < cBallast) :
    substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τ₂) <
        substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τ₁) ∧
      ∀ baseProfit : ℝ,
        baseProfit -
            substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τ₁) <
          baseProfit -
            substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τ₂) :=
  substitutionCost_lt_of_delta_lt hcCost hSpeed
    (complianceBallastDelta_lt_of_targetCii_lt hC hSpeed hD0 hPort hFeas₁ hStrict₁ hτ hActive₂)

/-- Low-carbon technology mitigation of ballast-substitution cost and net profit: for a fixed
target standard `targetCii` remaining active at technology factor $\mu_2$, lowering ship emissions
from $\mu_2$ to $\mu_1$ ($0 < \mu_1 < \mu_2$) strictly lowers ballast-substitution operational
cost and strictly improves net profit whenever $c_{\mathrm{port}} < c_{\mathrm{ballast}}$. -/
theorem substitutionCost_scaleEmissions_strictMono {spec : VesselEmissionSpec}
    {base : AnnualShipBaseline} {targetCii μ₁ μ₂ cBallast cPort : ℝ} (hC : 0 < spec.capacity)
    (hSpeed : 0 < spec.speed) (hD0 : 0 < baselineDist base) (hA1 : spec.HasOrderedRates)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hFeas₂ : (spec.scaleEmissions μ₂).IsFeasibleTarget targetCii)
    (hStrict₂ :
      0 < (spec.scaleEmissions μ₂).portRate ∨
        (spec.scaleEmissions μ₂).ballastRate < (spec.scaleEmissions μ₂).capacity * targetCii)
    (hActive₂ :
      targetCii < baselineSupplyCii (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂))
    (hcCost : cPort < cBallast) :
    substitutionCost cBallast cPort spec.speed
        (complianceBallastDelta (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁) targetCii) <
      substitutionCost cBallast cPort spec.speed
        (complianceBallastDelta (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂) targetCii) ∧
      ∀ baseProfit : ℝ,
        baseProfit -
            substitutionCost cBallast cPort spec.speed
              (complianceBallastDelta (spec.scaleEmissions μ₂) (base.scaleLadenEmission μ₂)
                targetCii) <
          baseProfit -
            substitutionCost cBallast cPort spec.speed
              (complianceBallastDelta (spec.scaleEmissions μ₁) (base.scaleLadenEmission μ₁)
                targetCii) :=
  substitutionCost_lt_of_delta_lt hcCost hSpeed
    (complianceBallastDelta_scaleEmissions_strictMono hC hSpeed hD0 hA1 hμ₁ hμ hFeas₂ hStrict₂
      hActive₂)

/-- Concrete joint-hypothesis non-vacuity witness instantiating
`substitutionCost_lt_of_targetCii_lt` (tightening from Rate D `118 / 10` to Rate A `86 / 10`) and
`substitutionCost_scaleEmissions_strictMono` (low-carbon scaling `7 / 10 < 1` at `86 / 10`) on
`table6BulkCarrierSpec` and `table6BulkCarrierBaseline` with Table 7 (`\label{table:parameters_1}`,
Figure 12(a) `Figure/CII_robust_profit_plot.png`) cost rates (`cBallast = 15000 / 24`,
`cPort = 2000 / 24` USD/hour). -/
theorem table6BulkCarrier_profit_sensitivity_witness :
    let spec := table6BulkCarrierSpec
    let base := table6BulkCarrierBaseline
    let τLenient : ℝ := 118 / 10
    let τStrict : ℝ := 86 / 10
    let cBallast : ℝ := 15000 / 24
    let cPort : ℝ := 2000 / 24
    let spec₁ := spec.scaleEmissions (7 / 10)
    let base₁ := base.scaleLadenEmission (7 / 10)
    let spec₂ := spec.scaleEmissions 1
    let base₂ := base.scaleLadenEmission 1
    (substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τLenient) <
        substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τStrict) ∧
      ∀ baseProfit : ℝ,
        baseProfit -
            substitutionCost cBallast cPort spec.speed (complianceBallastDelta spec base τStrict) <
          baseProfit -
            substitutionCost cBallast cPort spec.speed
              (complianceBallastDelta spec base τLenient)) ∧
      (substitutionCost cBallast cPort spec.speed
          (complianceBallastDelta spec₁ base₁ τStrict) <
        substitutionCost cBallast cPort spec.speed
          (complianceBallastDelta spec₂ base₂ τStrict) ∧
      ∀ baseProfit : ℝ,
        baseProfit -
            substitutionCost cBallast cPort spec.speed
              (complianceBallastDelta spec₂ base₂ τStrict) <
          baseProfit -
            substitutionCost cBallast cPort spec.speed
              (complianceBallastDelta spec₁ base₁ τStrict)) := by
  have hSpec := table6BulkCarrierSpec_pos_and_assumptions
  have hBase := table6BulkCarrierBaseline_pos_and_cii
  have hOrd := (VesselEmissionSpec.hasOrderedRates_iff table6BulkCarrierSpec).mp hSpec.2.2.1
  have hcCost : (2000 / 24 : ℝ) < 15000 / 24 := by norm_num
  have hStrictPort :
      0 < table6BulkCarrierSpec.portRate ∨
        table6BulkCarrierSpec.ballastRate < table6BulkCarrierSpec.capacity * (86 / 10) := by
    left
    simp only [table6BulkCarrierSpec_portRate]
    norm_num
  have hTauLt : (86 / 10 : ℝ) < 118 / 10 := by norm_num
  have hActiveLenient :
      (118 / 10 : ℝ) ≤ baselineSupplyCii table6BulkCarrierSpec table6BulkCarrierBaseline := by
    rw [hBase.2.2.2.2.2]
    norm_num
  have hμ₁ : (0 : ℝ) < 7 / 10 := by norm_num
  have hμ : (7 / 10 : ℝ) < 1 := by norm_num
  have hFeas₂ : (table6BulkCarrierSpec.scaleEmissions 1).IsFeasibleTarget (86 / 10) := by
    rw [VesselEmissionSpec.isFeasibleTarget_iff, VesselEmissionSpec.scaleEmissions_ballastRate,
      VesselEmissionSpec.scaleEmissions_capacity, table6BulkCarrierSpec_ballastRate,
      table6BulkCarrierSpec_capacity]
    norm_num
  have hStrict₂ :
      0 < (table6BulkCarrierSpec.scaleEmissions 1).portRate ∨
        (table6BulkCarrierSpec.scaleEmissions 1).ballastRate <
          (table6BulkCarrierSpec.scaleEmissions 1).capacity * (86 / 10) := by
    left
    rw [VesselEmissionSpec.scaleEmissions_portRate, table6BulkCarrierSpec_portRate]
    norm_num
  have hActive₂ :
      (86 / 10 : ℝ) <
        baselineSupplyCii (table6BulkCarrierSpec.scaleEmissions 1)
          (table6BulkCarrierBaseline.scaleLadenEmission 1) := by
    rw [baselineSupplyCii_scaleEmissions, hBase.2.2.2.2.2]
    norm_num
  refine ⟨?_, ?_⟩
  · exact substitutionCost_lt_of_targetCii_lt hSpec.1 hSpec.2.1 hBase.2.2.2.1 hOrd.2.2
      hSpec.2.2.2.2.1 hStrictPort hTauLt hActiveLenient hcCost
  · exact substitutionCost_scaleEmissions_strictMono
      (spec := table6BulkCarrierSpec) (base := table6BulkCarrierBaseline)
      (targetCii := (86 / 10 : ℝ)) (μ₁ := (7 / 10 : ℝ)) (μ₂ := (1 : ℝ))
      hSpec.1 hSpec.2.1 hBase.2.2.2.1 hSpec.2.2.1 hμ₁ hμ hFeas₂ hStrict₂ hActive₂ hcCost

end LowCarbonMitigation

end Papers.arxiv_2511_14471
