module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Daiana Tobares, Margarita Miguelina
   Mieras, Fabricio Orlando Sanchez Varretti, José Luis Iguain, Antonio José Ramirez-Pastor, "A
   physical model approach to order lot sizing", arXiv:2502.06856 (v1),
   https://arxiv.org/abs/2502.06856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06856.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-World Case Study, EOQ Comparison, and Accumulated Cost

Formalization of Section 3.2 (`\label{realcase}`, `template.tex:337-408`) of
`arXiv:2502.06856v1`:

## Main declarations

- **EOQ bridge (`\label{EOQ}`)**: `eoqQuantity_div_demand_eq_sqrt_costRatio`, proving `EOQ / α = √γ`
  for `γ = 2 C_O / (α c_h)`.
- **Accumulated daily cost (`\label{fig7}`)**: `accumulatedCost_zero`, `accumulatedCost_mono`,
  `accumulatedCost_horizon`.
- **Concentrated pulp processing plant case study (`\label{tabla_1}`)**: `pulpCo`, `pulpCh`,
  `pulpUnitCh`, `pulpAlpha`, `pulpCh_eq_alpha_mul_unitCh`, `pulp_costRatio_eq`,
  `pulp_costRatio_bounds`, `pulp_optOrderCount_bounds`, `pulp_optTotalCost_bounds`,
  `pulpModelComp`, `pulpModelComp_blocks`, `totalCost_pulpModelComp`, `pulp_eoqQuantity_bounds`,
  `pulp_eoqQuantity_div_alpha_bounds`, `pulpEoqComp`, `totalCost_pulpEoqComp`,
  `pulp_model_beats_eoq`.
- **Compiled statement discrepancy witnesses**: `errata_company_schedule_sum_mismatch`,
  `pulpCompanyComp12`, `totalCost_pulpCompanyComp12`,
  `errata_pulp_three_orders_beats_two_orders`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_06856

/-! ### EOQ-to-`\gamma` identity -/

/-- Exact identity relating the classical Economic Order Quantity `EOQ = √(2 α C_O / c_h)` divided
by the per-period demand `α` to the square root of the dimensionless control parameter
`γ = 2 C_O / (α c_h)` (`template.tex:366-373`, Eq. `EOQ`). -/
theorem eoqQuantity_div_demand_eq_sqrt_costRatio {α co unitCh : ℝ} (hα : 0 < α)
    (hunit : 0 < unitCh) (hco : 0 ≤ co) :
    eoqQuantity α co unitCh / α = Real.sqrt (costRatio co (α * unitCh)) := by
  have hnonneg : 0 ≤ 2 * α * co / unitCh := by positivity
  have hdiv : (2 * α * co / unitCh) / α ^ 2 = costRatio co (α * unitCh) := by
    rw [costRatio_def]
    field_simp
  rw [eoqQuantity_def, ← hdiv, Real.sqrt_div hnonneg (α ^ 2), Real.sqrt_sq hα.le]

/-! ### Properties of accumulated daily cost -/

/-- At day `d = 0`, no orders or holding periods have occurred, so `accumulatedCost` vanishes
(`template.tex:400-405`, Fig. `fig7`). -/
@[simp]
theorem accumulatedCost_zero {R : Type*} [CommRing R] {M : ℕ} (co ch : R) (c : Composition M) :
    accumulatedCost co ch c 0 = 0 := by
  rw [accumulatedCost_def]
  simp

/-- Under nonnegative ordering and holding costs, `accumulatedCost` is monotonically nondecreasing
in the day cutoff `d` (`template.tex:400-405`, Fig. `fig7`). -/
theorem accumulatedCost_mono {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : ℕ} {co ch : R} (hco : 0 ≤ co) (hch : 0 ≤ ch) (c : Composition M) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) :
    accumulatedCost co ch c d₁ ≤ accumulatedCost co ch c d₂ := by
  rw [accumulatedCost_def, accumulatedCost_def]
  dsimp only
  set f := runScheduleOfComp c
  have hcard :
      ((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d₁)).card ≤
        ((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d₂)).card := by
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hd⟩
  have hsetup :
      (((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d₁)).card : R) * co ≤
        (((orderPeriodFinset f).filter (fun i : Fin M ↦ i.1 < d₂)).card : R) * co :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hco
  have hhold_sum :
      (∑ i : Fin M, ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d₁),
        ((l.1 - i.1 : ℕ) : R)) ≤
        ∑ i : Fin M, ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d₂),
          ((l.1 - i.1 : ℕ) : R) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, lt_of_lt_of_le hl.2 hd⟩
  have hhold :
      ch * (∑ i : Fin M,
        ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d₁),
          ((l.1 - i.1 : ℕ) : R)) ≤
        ch * ∑ i : Fin M,
          ∑ l ∈ (blockFinset M i.1 (i.1 + f i)).filter (fun l : Fin M ↦ l.1 < d₂),
            ((l.1 - i.1 : ℕ) : R) :=
    mul_le_mul_of_nonneg_left hhold_sum hch
  exact add_le_add hsetup hhold

/-- At the planning horizon `d = M`, `accumulatedCost` equals `totalCost`
(`template.tex:405`, Fig. `fig7`). -/
theorem accumulatedCost_horizon {R : Type*} [CommRing R] {M : ℕ} (co ch : R) (c : Composition M) :
    accumulatedCost co ch c M = totalCost co ch c := by
  rw [accumulatedCost_def, totalCost_eq_lotSizingCost, setupCostRun_def, holdingCostRun_def]
  dsimp only
  have hfilt₁ :
      (orderPeriodFinset (runScheduleOfComp c)).filter (fun i : Fin M ↦ i.1 < M) =
        orderPeriodFinset (runScheduleOfComp c) := by
    ext i
    simp
  have hfilt₂ (i : Fin M) :
      (blockFinset M i.1 (i.1 + runScheduleOfComp c i)).filter (fun l : Fin M ↦ l.1 < M) =
        blockFinset M i.1 (i.1 + runScheduleOfComp c i) := by
    ext l
    simp
  simp_rw [hfilt₁, hfilt₂, one_mul]

/-! ### Concentrated pulp processing plant case study (`M = 25`) -/

/-- Fixed ordering cost `C_O = 477.22` (`23861 / 50`) in the pulp plant case study
(`template.tex:341`). -/
@[expose] def pulpCo : ℚ := 23861 / 50

theorem pulpCo_def : pulpCo = 23861 / 50 := rfl

/-- Per-period holding cost `C_H = 9.48648` (`118581 / 12500`) for one day's demand in the pulp
plant case study (`template.tex:341`). -/
@[expose] def pulpCh : ℚ := 118581 / 12500

theorem pulpCh_def : pulpCh = 118581 / 12500 := rfl

/-- Per-unit per-period holding cost `c_h = 0.05452` (`1363 / 25000`) in the pulp plant case study
(`template.tex:366`). -/
@[expose] def pulpUnitCh : ℚ := 1363 / 25000

theorem pulpUnitCh_def : pulpUnitCh = 1363 / 25000 := rfl

/-- Per-period bag requirement `α = 174` in the pulp plant case study (`template.tex:366`). -/
@[expose] def pulpAlpha : ℚ := 174

theorem pulpAlpha_def : pulpAlpha = 174 := rfl

/-- Exact consistency relation `C_H = α * c_h` (`9.48648 = 174 * 0.05452`)
(`template.tex:366`). -/
theorem pulpCh_eq_alpha_mul_unitCh : (pulpAlpha : ℝ) * (pulpUnitCh : ℝ) = (pulpCh : ℝ) := by
  norm_num [pulpAlpha_def, pulpUnitCh_def, pulpCh_def]

/-- Exact rational value of the control parameter `γ = 2 C_O / C_H = 11930500 / 118581`
(`template.tex:345`). -/
theorem pulp_costRatio_eq : costRatio (pulpCo : ℝ) (pulpCh : ℝ) = 11930500 / 118581 := by
  rw [costRatio_def, pulpCo_def, pulpCh_def]
  norm_num

/-- Sharp decimal bounds `100.6105 < γ < 100.6106` matching the paper's `γ ≈ 100.6106`
(`template.tex:345`). -/
theorem pulp_costRatio_bounds :
    1006105 / 10000 < costRatio (pulpCo : ℝ) (pulpCh : ℝ) ∧
      costRatio (pulpCo : ℝ) (pulpCh : ℝ) < 1006106 / 10000 := by
  rw [pulp_costRatio_eq]
  constructor <;> norm_num

private lemma pulp_sqrt_gamma_bounds :
    (1003048 / 100000 : ℝ) < Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) ∧
      Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) < (100305 / 10000 : ℝ) := by
  rw [pulp_costRatio_eq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Bounds `2 < N_op < 2.5` on the continuous optimal order count (`≈ 2.492`) for the pulp plant
data, placing its nearest integer at `N = 2` (`template.tex:348-350`). -/
theorem pulp_optOrderCount_bounds :
    2 < optOrderCount (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) 25 ∧
      optOrderCount (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) 25 < 5 / 2 := by
  have hgt : 1 < costRatio (pulpCo : ℝ) (pulpCh : ℝ) := by
    linarith [pulp_costRatio_bounds.1]
  rw [optOrderCount_of_gt_one hgt]
  have hsqrt : (10 : ℝ) < Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) ∧
      Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) < (25 / 2 : ℝ) := by
    have hs := pulp_sqrt_gamma_bounds
    constructor <;> linarith
  have hspos : 0 < Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ)) := by linarith
  constructor
  · rw [lt_div_iff₀ hspos]
    linarith
  · rw [div_lt_iff₀ hspos]
    linarith

/-- Bounds `2260.26 < C_T^op < 2260.28` on the continuous optimal total cost (`≈ 2260.27`) for
the pulp plant data (`template.tex:353`). -/
theorem pulp_optTotalCost_bounds :
    226026 / 100 < optTotalCost (pulpCo : ℝ) (pulpCh : ℝ) 25 ∧
      optTotalCost (pulpCo : ℝ) (pulpCh : ℝ) 25 < 226028 / 100 := by
  have hgt : 1 < costRatio (pulpCo : ℝ) (pulpCh : ℝ) := by
    linarith [pulp_costRatio_bounds.1]
  rw [optTotalCost_def, optCostFactor_of_gt_one hgt]
  have hgamma : costRatio (pulpCo : ℝ) (pulpCh : ℝ) =
      2 * (pulpCo : ℝ) / (pulpCh : ℝ) := costRatio_def _ _
  have hch : (pulpCh : ℝ) = 118581 / 12500 := by norm_num [pulpCh_def]
  have hco : (pulpCo : ℝ) = 23861 / 50 := by norm_num [pulpCo_def]
  have hs := pulp_sqrt_gamma_bounds
  set s := Real.sqrt (costRatio (pulpCo : ℝ) (pulpCh : ℝ))
  have hid :
      25 * (pulpCo : ℝ) * ((2 * s - 1) / costRatio (pulpCo : ℝ) (pulpCh : ℝ)) =
        25 * (pulpCh : ℝ) * s - 25 * (pulpCh : ℝ) / 2 := by
    rw [hgamma, hch, hco]
    ring
  rw [hid, hch]
  constructor <;> linarith

/-- Balanced two-order integer composition for `M = 25, N = 2` proposed by the model
(`template.tex:356-361`, Table `tabla_1`). -/
@[expose] def pulpModelComp : Composition 25 :=
  balancedComp 25 2 (by decide) (by decide)

/-- The model's two-order composition has blocks `[12, 13]` (`template.tex:361`). -/
@[simp]
theorem pulpModelComp_blocks : pulpModelComp.blocks = [12, 13] := by
  decide

private lemma two_mul_totalCost_eq_blocks {M : ℕ} (co ch : ℚ) (c : Composition M) :
    2 * totalCost co ch c =
      2 * ((c.blocks.length : ℚ) * co) +
        ch * (c.blocks.map fun n : ℕ ↦ (n : ℚ) * ((n : ℚ) - 1)).sum := by
  rw [two_mul_totalCost_eq]
  have hsum :
      (∑ r : Fin c.length, (c.blocksFun r : ℚ) * ((c.blocksFun r : ℚ) - 1)) =
        (c.blocks.map fun n : ℕ ↦ (n : ℚ) * ((n : ℚ) - 1)).sum := by
    have hlist :
        List.ofFn (fun r : Fin c.length ↦ (c.blocksFun r : ℚ) * ((c.blocksFun r : ℚ) - 1)) =
          c.blocks.map fun n : ℕ ↦ (n : ℚ) * ((n : ℚ) - 1) := by
      refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
      · simp [Composition.length]
      · simp [Composition.blocksFun]
    rw [← List.sum_ofFn, hlist]
  rw [hsum, Composition.length]

/-- Exact total cost `7251541 / 3125 = 2320.49312` of the model strategy `[12, 13]`
(`template.tex:361`, Table `tabla_1`). -/
theorem totalCost_pulpModelComp :
    totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpModelComp = 7251541 / 3125 := by
  have h := two_mul_totalCost_eq_blocks pulpCo pulpCh pulpModelComp
  rw [pulpModelComp_blocks, pulpCo_def, pulpCh_def] at h
  norm_num at h
  rw [pulpCo_def, pulpCh_def]
  linarith

/-- Bounds `1745 < EOQ < 1746` on the classical EOQ quantity (`≈ 1745.3` units) for the pulp plant
data (`template.tex:378`). -/
theorem pulp_eoqQuantity_bounds :
    1745 < eoqQuantity (pulpAlpha : ℝ) (pulpCo : ℝ) (pulpUnitCh : ℝ) ∧
      eoqQuantity (pulpAlpha : ℝ) (pulpCo : ℝ) (pulpUnitCh : ℝ) < 1746 := by
  have heq : 2 * (pulpAlpha : ℝ) * (pulpCo : ℝ) / (pulpUnitCh : ℝ) = 143166000 / 47 := by
    rw [pulpAlpha_def, pulpCo_def, pulpUnitCh_def]
    norm_num
  rw [eoqQuantity_def, heq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Bounds `10 < EOQ / α < 10.04` on the EOQ lot duration in days (`≈ 10.03`)
(`template.tex:378`). -/
theorem pulp_eoqQuantity_div_alpha_bounds :
    10 < eoqQuantity (pulpAlpha : ℝ) (pulpCo : ℝ) (pulpUnitCh : ℝ) / (pulpAlpha : ℝ) ∧
      eoqQuantity (pulpAlpha : ℝ) (pulpCo : ℝ) (pulpUnitCh : ℝ) / (pulpAlpha : ℝ) < 1004 / 100 := by
  have hα : (0 : ℝ) < pulpAlpha := by norm_num [pulpAlpha_def]
  have hunit : (0 : ℝ) < pulpUnitCh := by norm_num [pulpUnitCh_def]
  have hco : (0 : ℝ) ≤ pulpCo := by norm_num [pulpCo_def]
  rw [eoqQuantity_div_demand_eq_sqrt_costRatio hα hunit hco, pulpCh_eq_alpha_mul_unitCh]
  have hs := pulp_sqrt_gamma_bounds
  constructor <;> linarith

/-- Three-order EOQ-derived composition `[10, 10, 5]` for horizon `M = 25`
(`template.tex:378`, Table `tabla_1`). -/
@[expose] def pulpEoqComp : Composition 25 :=
  ⟨[10, 10, 5], by decide, by decide⟩

@[simp]
theorem pulpEoqComp_blocks : pulpEoqComp.blocks = [10, 10, 5] := rfl

/-- Exact total cost `2975385 / 1250 = 2380.308` of the EOQ strategy `[10, 10, 5]`
(`template.tex:378`, Table `tabla_1`). -/
theorem totalCost_pulpEoqComp :
    totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpEoqComp = 2975385 / 1250 := by
  have h := two_mul_totalCost_eq_blocks pulpCo pulpCh pulpEoqComp
  rw [pulpEoqComp_blocks, pulpCo_def, pulpCh_def] at h
  norm_num at h
  rw [pulpCo_def, pulpCh_def]
  linarith

/-- The proposed balanced two-order strategy `[12, 13]` achieves strictly lower total cost than the
EOQ strategy `[10, 10, 5]` (`2320.49312 < 2380.308`) (`template.tex:378`, Table `tabla_1`). -/
theorem pulp_model_beats_eoq :
    totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpModelComp <
      totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpEoqComp := by
  rw [totalCost_pulpModelComp, totalCost_pulpEoqComp]
  norm_num

/-! ### Section 3.2 compiled statement discrepancy witnesses -/

/-- The 13-order list `[2, 3] ++ replicate 11 2` literally written in `template.tex:341, 385`
(`N = 13`, `n_1 = 2`, `n_2 = 3`, `n_3 = ... = n_13 = 2`) has length `13` and sum `27 ≠ 25 = M`. -/
theorem errata_company_schedule_sum_mismatch :
    ([2, 3] ++ List.replicate 11 2).length = 13 ∧ ([2, 3] ++ List.replicate 11 2).sum = 27 := by
  decide

/-- The 12-order composition `[2, 3] ++ replicate 10 2` over `M = 25` days (`12` orders summing to
`25`) matching the company's reported total cost up to rounding (`5859.45072` vs. `5859.49`). -/
@[expose] def pulpCompanyComp12 : Composition 25 :=
  ⟨[2, 3] ++ List.replicate 10 2, by decide, by decide⟩

@[simp]
theorem pulpCompanyComp12_blocks : pulpCompanyComp12.blocks = [2, 3] ++ List.replicate 10 2 := rfl

/-- Exact total cost `183107835 / 31250 = 5859.45072` of the 12-order company composition
`[2, 3] ++ replicate 10 2`. -/
theorem totalCost_pulpCompanyComp12 :
    totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpCompanyComp12 = 183107835 / 31250 := by
  have h := two_mul_totalCost_eq_blocks pulpCo pulpCh pulpCompanyComp12
  rw [pulpCompanyComp12_blocks, pulpCo_def, pulpCh_def] at h
  norm_num at h
  rw [pulpCo_def, pulpCh_def]
  linarith

/-- Although `N = 2` is the nearest integer to `N_op ≈ 2.492` (`template.tex:350`), on the discrete
horizon `M = 25` the 3-order balanced schedule `[8, 8, 9]` achieves strictly lower total cost
(`2304.41616`) than the `N = 2` schedule `[12, 13]` (`2320.49312`). -/
theorem errata_pulp_three_orders_beats_two_orders :
    totalCost (pulpCo : ℚ) (pulpCh : ℚ) (balancedComp 25 3 (by decide) (by decide)) <
      totalCost (pulpCo : ℚ) (pulpCh : ℚ) pulpModelComp := by
  have h := two_mul_totalCost_eq_blocks pulpCo pulpCh (balancedComp 25 3 (by decide) (by decide))
  have hblocks : (balancedComp 25 3 (by decide) (by decide)).blocks = [8, 8, 9] := by decide
  rw [hblocks, pulpCo_def, pulpCh_def] at h
  norm_num at h
  rw [totalCost_pulpModelComp, pulpCo_def, pulpCh_def]
  linarith

end Papers.arxiv_2502_06856
