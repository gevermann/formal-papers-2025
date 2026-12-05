module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Sensitivity
public import Papers.arxiv_2509_19639.ParetoExistence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost and Feasible-Region Discrepancy Counterexamples (`arXiv:2509.19639v2`)

Formal Lean 4 counterexamples on genuine `InventoryRates` configurations satisfying all standing
assumptions of Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse
Logistics* (`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`), corresponding
to the Section 3 and Section 4.2 entries in `README.md#formalization-notes`:

1. **Section 3 (line 245)**: The literal prose inequalities `D_p ≥ n Q_p` and `D_r ≥ m Q_r` fail
   for every vector `x ∈ example1Rates.feasibleSet` (and at `example1OptVec`), as well as on the
   remanufacturing side at `example2OptVec`.
2. **Section 4.2, Theorem 4.1 (, lines 349–388)**:
   - `par.feasibleSet` itself is unbounded for every `par` satisfying `PosAssumptions`
     (`InventoryRates.not_isBounded_feasibleSet`).
   - At `r = 1` (permitted by `0 < p, q, r ≤ 1`),
     `example1R1Rates := { example1Rates with r := 1 }` has unbounded `inventoryCost` sublevel sets
     for every `M > 0` (`example1R1_sublevel_unbounded`) and admits no global minimizer on
     `feasibleSet` (`example1R1_no_isMinOn_inventoryCost`).
   - Asymptotic growth along `Q_p → ∞` is bounded linearly rather than growing as `Θ(Q_p^2)`
     (`example1_inventoryCost_linear_upper_bound`).

## Main declarations

- `Papers.arxiv_2509_19639.decisionVec_mem_feasibleSet_r1`,
  `Papers.arxiv_2509_19639.inventoryCost_decisionVec_m_one_n_one_s_one_r_one`.
- `Papers.arxiv_2509_19639.example1_feasibleSet_violates_demand_ge_batch`,
  `Papers.arxiv_2509_19639.example1OptVec_violates_demand_ge_batch`,
  `Papers.arxiv_2509_19639.example2OptVec_violates_remanDemand_ge_batch`.
- `Papers.arxiv_2509_19639.InventoryRates.not_isBounded_feasibleSet`,
  `Papers.arxiv_2509_19639.example1R1Rates`,
  `Papers.arxiv_2509_19639.example1R1Rates_posAssumptions`,
  `Papers.arxiv_2509_19639.example1R1_vec_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.example1R1_inventoryCost_le`,
  `Papers.arxiv_2509_19639.example1R1_sublevel_unbounded`,
  `Papers.arxiv_2509_19639.example1R1_no_isMinOn_inventoryCost`,
  `Papers.arxiv_2509_19639.example1_inventoryCost_linear_upper_bound`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 3 (line 245): `example1_feasibleSet_violates_demand_ge_batch`,
    `example1OptVec_violates_demand_ge_batch`, `example2OptVec_violates_remanDemand_ge_batch`.
  - Section 4.2, Theorem 4.1 (, lines 349–388):
    `InventoryRates.not_isBounded_feasibleSet`, `example1R1_sublevel_unbounded`,
    `example1R1_no_isMinOn_inventoryCost`, `example1_inventoryCost_linear_upper_bound`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–2).
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Reusable `m = n = s = 1` Feasibility and `r = 1` Cost Upper-Bound Helpers -/

/-- Sufficient bounds for `decisionVec Qp Qr 1 1 1` to belong to `par.feasibleSet`. -/
theorem decisionVec_mem_feasibleSet_r1 (par : InventoryRates)
    (hpar : par.PosAssumptions) {Qp Qr : ℕ} (hQp : 1 ≤ Qp) (hQr : 1 ≤ Qr)
    (hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * ((Qp : ℝ)) ^ 2))
    (hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * ((Qr : ℝ)) ^ 2))
    (hcon : (Qr : ℝ) * (1 - 1 * par.r) +
        2 * 1 * par.r * par.Sr * par.Dr / (par.hr * (1 ^ 2 * (Qr : ℝ))) ≤
      (1 : ℝ) * par.p * par.q * (Qp : ℝ)) :
    decisionVec Qp Qr 1 1 1 ∈ par.feasibleSet := by
  rw [InventoryRates.mem_feasibleSet_iff]
  refine ⟨isIntegralDecision_decisionVec_iff.mpr ⟨hQp, hQr, le_rfl, le_rfl, zero_le_one, le_rfl⟩,
    ?_, ?_⟩
  · rw [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
      InventoryRates.remanRateDenom_apply, decisionVec_zero, decisionVec_one, decisionVec_two,
      decisionVec_three, Nat.cast_one, one_mul, one_mul]
    exact ⟨hpden, hrden⟩
  · have hQrPos : (0 : ℝ) < Qr := by exact_mod_cast hQr
    have hrden' : 0 < par.remanRateDenom (decisionVec Qp Qr 1 1 1) := by
      simpa only [InventoryRates.remanRateDenom_apply, decisionVec_two, decisionVec_one,
        Nat.cast_one, one_mul] using hrden
    rw [par.remanStockLHS_eq hpar (by simpa only [decisionVec_one] using hQrPos)
      (by simp only [decisionVec_two, Nat.cast_one, zero_lt_one]) hrden']
    simpa only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four, Nat.cast_one, one_mul] using hcon

/-- Explicit `O(1 / Q_r)` upper bound on `par.inventoryCost (decisionVec Qp Qr 1 1 1)` for fixed
`Q_p` when `par.r = 1`. -/
theorem inventoryCost_decisionVec_m_one_n_one_s_one_r_one (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r = 1) {Qp Qr : ℕ} (hQp : 1 ≤ Qp) (hQr : 1 ≤ Qr)
    (hden : par.PosRateDenoms (decisionVec Qp Qr 1 1 1)) :
    par.inventoryCost (decisionVec Qp Qr 1 1 1) ≤
      (par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
        (par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 + par.Sr / par.hr +
          2 * par.Sr ^ 2 * par.Dr / par.hr ^ 2) * par.hr) /
        ((Qr : ℝ) / par.Dr) := by
  have hQpPos : (0 : ℝ) < Qp := by exact_mod_cast hQp
  have hQrPos : (0 : ℝ) < Qr := by exact_mod_cast hQr
  have hQpPos' : (0 : ℝ) < decisionVec Qp Qr 1 1 1 0 := by
    simpa only [decisionVec_zero] using hQpPos
  have hQrPos' : (0 : ℝ) < decisionVec Qp Qr 1 1 1 1 := by
    simpa only [decisionVec_one] using hQrPos
  have hmPos' : (0 : ℝ) < decisionVec Qp Qr 1 1 1 2 := by
    simp only [decisionVec_two, Nat.cast_one, zero_lt_one]
  have hnPos' : (0 : ℝ) < decisionVec Qp Qr 1 1 1 3 := by
    simp only [decisionVec_three, Nat.cast_one, zero_lt_one]
  have hDp := hpar.Dp_pos
  have hDr := hpar.Dr_pos
  have hSp := hpar.Sp_pos
  have hSr := hpar.Sr_pos
  have hhp := hpar.hp_pos
  have hhr := hpar.hr_pos
  have hp := hpar.p_pos
  have hq := hpar.q_pos
  have hQr_ge1 : (1 : ℝ) ≤ Qr := by exact_mod_cast hQr
  set d : ℝ := 1 - 2 * par.Sr * par.Dr / (par.hr * (Qr : ℝ) ^ 2)
  have hd_pos : 0 < d := by
    have hd' := hden.remanRateDenom_pos
    rw [InventoryRates.remanRateDenom_apply, decisionVec_two, decisionVec_one, Nat.cast_one,
      one_mul] at hd'
    exact hd'
  have hd_lt_one : d < 1 := by
    have ht : 0 < 2 * par.Sr * par.Dr / (par.hr * (Qr : ℝ) ^ 2) := by positivity
    dsimp [d]
    linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hT_pos : 0 < (Qr : ℝ) / par.Dr := by positivity
  have hT_le : (Qr : ℝ) / par.Dr ≤ (Qp : ℝ) / par.Dp + (Qr : ℝ) / par.Dr := by
    have ht : 0 < (Qp : ℝ) / par.Dp := by positivity
    linarith
  have hid_num :
      par.repairDepotArea (decisionVec Qp Qr 1 1 1) =
        par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 +
          d * (par.Sr / par.hr) +
          2 * par.Sr ^ 2 * par.Dr / (par.hr ^ 2 * (Qr : ℝ) ^ 2) := by
    rw [par.repairDepotArea_m_one (by simp only [decisionVec_two, Nat.cast_one]),
      InventoryRates.repairableNewRate_eq, InventoryRates.repairableRepRate_apply,
      InventoryRates.tp_apply, InventoryRates.tr_apply, InventoryRates.remanRate_apply,
      InventoryRates.remanRateDenom_apply]
    simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four, Nat.cast_one, one_mul, hr]
    change par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 +
        (Qr : ℝ) ^ 2 * (par.Dr / d - par.Dr) / (2 * (par.Dr / d) ^ 2) +
        (Qr : ℝ) * ((Qr : ℝ) / par.Dr) * (1 - par.Dr / (par.Dr / d)) ^ 2 / 2 =
      par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 + d * (par.Sr / par.hr) +
        2 * par.Sr ^ 2 * par.Dr / (par.hr ^ 2 * (Qr : ℝ) ^ 2)
    have h1d : 1 - d = 2 * par.Sr * par.Dr / (par.hr * (Qr : ℝ) ^ 2) := by dsimp [d]; ring
    have hDr_ne := hDr.ne'
    have hhr_ne := hhr.ne'
    have hQr_ne := hQrPos.ne'
    have hterm2 :
        (Qr : ℝ) ^ 2 * (par.Dr / d - par.Dr) / (2 * (par.Dr / d) ^ 2) =
          d * (par.Sr / par.hr) := by
      have h1 : (Qr : ℝ) ^ 2 * (par.Dr / d - par.Dr) / (2 * (par.Dr / d) ^ 2) =
          (Qr : ℝ) ^ 2 * d * (1 - d) / (2 * par.Dr) := by field_simp
      rw [h1, h1d]; field_simp
    have hterm3 :
        (Qr : ℝ) * ((Qr : ℝ) / par.Dr) * (1 - par.Dr / (par.Dr / d)) ^ 2 / 2 =
          2 * par.Sr ^ 2 * par.Dr / (par.hr ^ 2 * (Qr : ℝ) ^ 2) := by
      have h1 : (Qr : ℝ) * ((Qr : ℝ) / par.Dr) * (1 - par.Dr / (par.Dr / d)) ^ 2 / 2 =
          (Qr : ℝ) ^ 2 * (1 - d) ^ 2 / (2 * par.Dr) := by field_simp
      rw [h1, h1d]; field_simp
    rw [hterm2, hterm3]
  have hrep_le :
      par.repairDepotArea (decisionVec Qp Qr 1 1 1) ≤
        par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 + par.Sr / par.hr +
          2 * par.Sr ^ 2 * par.Dr / par.hr ^ 2 := by
    rw [hid_num]
    have ht2 : d * (par.Sr / par.hr) ≤ par.Sr / par.hr := by
      have hsr : 0 ≤ par.Sr / par.hr := by positivity
      nlinarith
    have ht3 : 2 * par.Sr ^ 2 * par.Dr / (par.hr ^ 2 * (Qr : ℝ) ^ 2) ≤
        2 * par.Sr ^ 2 * par.Dr / par.hr ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Qr : ℝ) ^ 2 := by nlinarith
      have hsq : par.hr ^ 2 ≤ par.hr ^ 2 * (Qr : ℝ) ^ 2 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (sq_nonneg par.hr)
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hhr) hsq
    linarith
  have hcost_eq :
      par.inventoryCost (decisionVec Qp Qr 1 1 1) =
        (par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
            par.repairDepotArea (decisionVec Qp Qr 1 1 1) * par.hr) /
          ((Qp : ℝ) / par.Dp + (Qr : ℝ) / par.Dr) := by
    rw [InventoryRates.inventoryCost_apply,
      par.supplyDepotArea_mul_hp_eq hpar hQpPos' hQrPos' hmPos' hnPos' hden,
      InventoryRates.cycleLength_apply, InventoryRates.tp_apply, InventoryRates.tr_apply]
    simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      Nat.cast_one, one_mul, div_one]
  rw [hcost_eq]
  have hnum_le :
      par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
          par.repairDepotArea (decisionVec Qp Qr 1 1 1) * par.hr ≤
        par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
          (par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 + par.Sr / par.hr +
            2 * par.Sr ^ 2 * par.Dr / par.hr ^ 2) * par.hr := by
    have hmul := mul_le_mul_of_nonneg_right hrep_le hhr.le
    linarith
  have hdiv1 :
      (par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
            par.repairDepotArea (decisionVec Qp Qr 1 1 1) * par.hr) /
          ((Qp : ℝ) / par.Dp + (Qr : ℝ) / par.Dr) ≤
        (par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
            par.repairDepotArea (decisionVec Qp Qr 1 1 1) * par.hr) /
          ((Qr : ℝ) / par.Dr) := by
    have hrep_nonneg : 0 ≤ par.repairDepotArea (decisionVec Qp Qr 1 1 1) := by
      rw [hid_num]
      positivity
    have hnum_nonneg :
        0 ≤ par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
          par.repairDepotArea (decisionVec Qp Qr 1 1 1) * par.hr := by positivity
    exact div_le_div_of_nonneg_left hnum_nonneg hT_pos hT_le
  exact hdiv1.trans (div_le_div_of_nonneg_right hnum_le hT_pos.le)

/-! ### Section 3 (line 245): Batch-Size vs Demand Inequalities (`D_p ≥ n Q_p`, `D_r ≥ m Q_r`) -/

/-- Every feasible vector `x ∈ example1Rates.feasibleSet` strictly violates both `D_p ≥ n Q_p` and
`D_r ≥ m Q_r`, because positivity of the rate denominators requires `(n Q_p)^2 > 240,000 > 250^2`
and `(m Q_r)^2 > 350,000 > 250^2`. -/
theorem example1_feasibleSet_violates_demand_ge_batch :
    ∀ x ∈ example1Rates.feasibleSet,
      example1Rates.Dp < x 3 * x 0 ∧ example1Rates.Dr < x 2 * x 1 := by
  intro x hx
  have hxc := example1Rates.feasibleSet_subset_continuousFeasibleSet hx
  rw [InventoryRates.mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, hDen, _⟩
  have hpden := hDen.prodRateDenom_pos
  have hrden := hDen.remanRateDenom_pos
  rw [InventoryRates.prodRateDenom_apply, example1Rates_Sp, example1Rates_Dp,
    example1Rates_hp] at hpden
  rw [InventoryRates.remanRateDenom_apply, example1Rates_Sr, example1Rates_Dr,
    example1Rates_hr] at hrden
  have hnx : 0 < x 3 * x 0 := mul_pos hCont.n_pos hCont.qp_pos
  have hmx : 0 < x 2 * x 1 := mul_pos hCont.m_pos hCont.qr_pos
  have hp_sq : (240000 : ℝ) < (x 3 * x 0) ^ 2 := by
    have hdiv : 2 * 2400 * 250 / (5 * (x 3 * x 0) ^ 2) < 1 := by linarith
    have hpos : 0 < 5 * (x 3 * x 0) ^ 2 := by positivity
    have hlt := (div_lt_one hpos).mp hdiv
    linarith
  have hr_sq : (350000 : ℝ) < (x 2 * x 1) ^ 2 := by
    have hdiv : 2 * 1400 * 250 / (2 * (x 2 * x 1) ^ 2) < 1 := by linarith
    have hpos : 0 < 2 * (x 2 * x 1) ^ 2 := by positivity
    have hlt := (div_lt_one hpos).mp hdiv
    linarith
  have hp_lt : (250 : ℝ) < x 3 * x 0 := by nlinarith
  have hr_lt : (250 : ℝ) < x 2 * x 1 := by nlinarith
  rw [example1Rates_Dp, example1Rates_Dr]
  exact ⟨hp_lt, hr_lt⟩

/-- At `example1OptVec`, `example1Rates` satisfies `D_p < n Q_p` (`250 < 911`) and `D_r < m Q_r`
(`250 < 3050`). -/
theorem example1OptVec_violates_demand_ge_batch :
    example1Rates.Dp < example1OptVec 3 * example1OptVec 0 ∧
      example1Rates.Dr < example1OptVec 2 * example1OptVec 1 := by
  simpa only [example1OptVec_def] using
    example1_feasibleSet_violates_demand_ge_batch example1OptVec
      (by simpa only [example1OptVec_def] using example1_decisionVec_mem_feasibleSet)

/-- At `example2OptVec`, `example2Rates` satisfies `D_r < m Q_r` (`422 < 566`). -/
theorem example2OptVec_violates_remanDemand_ge_batch :
    example2Rates.Dr < example2OptVec 2 * example2OptVec 1 := by
  rw [example2OptVec_def, decisionVec_two, decisionVec_one, example2Rates_Dr]
  norm_num

/-! ### Section 4.2, Theorem 4.1: Feasible-Set Unboundedness and Boundary `r = 1` Failure -/

namespace InventoryRates

/-- For every `par : InventoryRates` satisfying `PosAssumptions`, the feasible set
`par.feasibleSet` itself is unbounded in `Fin 5 → ℝ`. -/
theorem not_isBounded_feasibleSet (par : InventoryRates) (hpar : par.PosAssumptions) :
    ¬ Bornology.IsBounded par.feasibleSet := by
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 5 → ℝ)] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * par.Sr * par.Dr / par.hr))
  have hQr1 : 1 ≤ Qr := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr :=
    lt_of_le_of_lt (le_max_right _ _) hQr_gt
  have hhr := hpar.hr_pos
  have hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * ((1 : ℝ) * Qr) ^ 2) := by
    have hQr_sq : (Qr : ℝ) ≤ (1 * (Qr : ℝ)) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ Qr by exact_mod_cast hQr1]
    have h1 : 2 * par.Sr * par.Dr < par.hr * (1 * (Qr : ℝ)) ^ 2 := by
      have h' : 2 * par.Sr * par.Dr / par.hr < (1 * (Qr : ℝ)) ^ 2 := lt_of_lt_of_le hQr_rate hQr_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhr).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hr * (1 * (Qr : ℝ)) ^ 2)).mpr h1]
  have hpq : 0 < par.p * par.q := mul_pos hpar.p_pos hpar.q_pos
  obtain ⟨Qp, hQp_gt⟩ := exists_nat_gt
    (max (1 : ℝ) (max R (max (2 * par.Sp * par.Dp / par.hp) ((Qr : ℝ) / (par.p * par.q)))))
  have hQp1 : 1 ≤ Qp := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQp_gt).le
  have hQp_R : R < Qp :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQp_gt
  have hQp_rate : 2 * par.Sp * par.Dp / par.hp < Qp :=
    lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hQp_gt
  have hQp_con : (Qr : ℝ) / (par.p * par.q) < Qp :=
    lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hQp_gt
  have hhp := hpar.hp_pos
  have hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * ((1 : ℝ) * Qp) ^ 2) := by
    have hQp_sq : (Qp : ℝ) ≤ (1 * (Qp : ℝ)) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ Qp by exact_mod_cast hQp1]
    have h1 : 2 * par.Sp * par.Dp < par.hp * (1 * (Qp : ℝ)) ^ 2 := by
      have h' : 2 * par.Sp * par.Dp / par.hp < (1 * (Qp : ℝ)) ^ 2 := lt_of_lt_of_le hQp_rate hQp_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhp).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hp * (1 * (Qp : ℝ)) ^ 2)).mpr h1]
  let x := decisionVec Qp Qr 1 1 0
  have hx : x ∈ par.feasibleSet := by
    rw [mem_feasibleSet_iff]
    refine ⟨isIntegralDecision_decisionVec_iff.mpr
      ⟨hQp1, hQr1, le_rfl, le_rfl, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · dsimp only [x]
      rw [posRateDenoms_iff, prodRateDenom_apply, remanRateDenom_apply, decisionVec_zero,
        decisionVec_one, decisionVec_two, decisionVec_three, Nat.cast_one]
      exact ⟨hpden, hrden⟩
    · have hQrPos : (0 : ℝ) < Qr := by exact_mod_cast hQr1
      have hrden' : 0 < par.remanRateDenom x := by
        simpa only [x, remanRateDenom_apply, decisionVec_two, decisionVec_one, Nat.cast_one]
          using hrden
      rw [par.remanStockLHS_eq hpar (by simpa only [x, decisionVec_one] using hQrPos)
        (by simp only [x, decisionVec_two, Nat.cast_one, zero_lt_one]) hrden']
      have hlt : (Qr : ℝ) < par.p * par.q * Qp := (div_lt_iff₀' hpq).mp hQp_con
      simpa only [x, decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
        decisionVec_four, Nat.cast_one, one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div,
        add_zero] using hlt.le
  have h0_le : dist (x 0) ((0 : Fin 5 → ℝ) 0) ≤ R := by
    have hmem' := Metric.mem_closedBall.mp (hR hx)
    exact (dist_le_pi_dist x 0 0).trans hmem'
  have h0_nonneg : 0 ≤ x 0 := by simp only [x, decisionVec_zero]; positivity
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg h0_nonneg] at h0_le
  simp only [x, decisionVec_zero] at h0_le
  linarith

end InventoryRates

/-- Boundary `r = 1` modification of `example1Rates` (`{ example1Rates with r := 1 }`), satisfying
all standing positivity assumptions `0 < p, q, r ≤ 1`. -/
noncomputable def example1R1Rates : InventoryRates where
  Dp := example1Rates.Dp
  Dr := example1Rates.Dr
  p := example1Rates.p
  q := example1Rates.q
  r := 1
  Sp := example1Rates.Sp
  Sr := example1Rates.Sr
  hp := example1Rates.hp
  hr := example1Rates.hr

/-- Definitional equality for `example1R1Rates`. -/
theorem example1R1Rates_def :
    example1R1Rates = { example1Rates with r := 1 } := by rfl

@[simp] theorem example1R1Rates_Dp : example1R1Rates.Dp = 250 := example1Rates_Dp
@[simp] theorem example1R1Rates_Dr : example1R1Rates.Dr = 250 := example1Rates_Dr
@[simp] theorem example1R1Rates_p : example1R1Rates.p = 4 / 5 := example1Rates_p
@[simp] theorem example1R1Rates_q : example1R1Rates.q = 9 / 10 := example1Rates_q
@[simp] theorem example1R1Rates_r : example1R1Rates.r = 1 := by rfl
@[simp] theorem example1R1Rates_Sp : example1R1Rates.Sp = 2400 := example1Rates_Sp
@[simp] theorem example1R1Rates_Sr : example1R1Rates.Sr = 1400 := example1Rates_Sr
@[simp] theorem example1R1Rates_hp : example1R1Rates.hp = 5 := example1Rates_hp
@[simp] theorem example1R1Rates_hr : example1R1Rates.hr = 2 := example1Rates_hr

/-- `example1R1Rates` satisfies all standing positivity assumptions. -/
theorem example1R1Rates_posAssumptions : example1R1Rates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, example1R1Rates_Dp, example1R1Rates_Dr,
    example1R1Rates_Sp, example1R1Rates_Sr, example1R1Rates_hp, example1R1Rates_hr,
    example1R1Rates_p, example1R1Rates_q, example1R1Rates_r]
  norm_num

/-- `example1R1Rates.r = 1`. -/
theorem example1R1Rates_r_eq_one : example1R1Rates.r = 1 := by rfl

/-- For every `Qr ≥ 600`, `decisionVec 1000 Qr 1 1 1` is feasible in
`example1R1Rates.feasibleSet`. -/
theorem example1R1_vec_mem_feasibleSet {Qr : ℕ} (hQr : 600 ≤ Qr) :
    decisionVec 1000 Qr 1 1 1 ∈ example1R1Rates.feasibleSet := by
  have hQrR : (600 : ℝ) ≤ Qr := by exact_mod_cast hQr
  refine decisionVec_mem_feasibleSet_r1 example1R1Rates example1R1Rates_posAssumptions
    (by norm_num) (by omega) ?_ ?_ ?_
  · simp only [example1R1Rates_Sp, example1R1Rates_Dp, example1R1Rates_hp]
    norm_num
  · simp only [example1R1Rates_Sr, example1R1Rates_Dr, example1R1Rates_hr]
    have hsq : (360000 : ℝ) ≤ (1 * (Qr : ℝ)) ^ 2 := by nlinarith
    have hfrac : 2 * 1400 * 250 / (2 * (1 * (Qr : ℝ)) ^ 2) ≤ 350000 / 360000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    norm_num at hfrac ⊢
    linarith
  · simp only [example1R1Rates_r, example1R1Rates_Sr, example1R1Rates_Dr, example1R1Rates_hr,
      example1R1Rates_p, example1R1Rates_q]
    have htail : 2 * 1 * 1 * 1400 * 250 / (2 * (1 ^ 2 * (Qr : ℝ))) ≤ 350000 / 600 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    norm_num at htail ⊢
    linarith

/-- Explicit `O(1 / Q_r)` decay upper bound for `example1R1Rates.inventoryCost` along the feasible
sequence `decisionVec 1000 Qr 1 1 1` (`Qr ≥ 600`). -/
theorem example1R1_inventoryCost_le {Qr : ℕ} (hQr : 600 ≤ Qr) :
    example1R1Rates.inventoryCost (decisionVec 1000 Qr 1 1 1) ≤ 123000000000 / (Qr : ℝ) := by
  have hmem := example1R1_vec_mem_feasibleSet hQr
  have hDen := (InventoryRates.mem_feasibleSet_iff _).mp hmem |>.2.1
  refine (inventoryCost_decisionVec_m_one_n_one_s_one_r_one example1R1Rates
    example1R1Rates_posAssumptions example1R1Rates_r_eq_one (by norm_num) (by omega) hDen).trans ?_
  simp only [example1R1Rates_Sr, example1R1Rates_Sp, example1R1Rates_hp, example1R1Rates_hr,
    example1R1Rates_q, example1R1Rates_p, example1R1Rates_Dp, example1R1Rates_Dr]
  have hQr_pos : (0 : ℝ) < Qr := by exact_mod_cast (by omega : 0 < Qr)
  rw [div_le_div_iff₀ (by positivity) hQr_pos]
  linarith

/-- For every `M > 0`, the sublevel set
`{x ∈ example1R1Rates.feasibleSet | example1R1Rates.inventoryCost x ≤ M}` is unbounded. -/
theorem example1R1_sublevel_unbounded {M : ℝ} (hM : 0 < M) :
    ¬ Bornology.IsBounded
      {x ∈ example1R1Rates.feasibleSet | example1R1Rates.inventoryCost x ≤ M} := by
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 5 → ℝ)] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (600 : ℝ) (max R (123000000000 / M)))
  have hQr600 : 600 ≤ Qr := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQrR : R < Qr :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQr_gt
  have hQrM : 123000000000 / M < Qr :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQr_gt
  have hQr_pos : (0 : ℝ) < Qr := by exact_mod_cast (by omega : 0 < Qr)
  have hcost : example1R1Rates.inventoryCost (decisionVec 1000 Qr 1 1 1) ≤ M := by
    refine (example1R1_inventoryCost_le hQr600).trans ?_
    exact (div_le_iff₀ hQr_pos).mpr (by linarith [(div_lt_iff₀ hM).mp hQrM])
  have hmem := Metric.mem_closedBall.mp (hR ⟨example1R1_vec_mem_feasibleSet hQr600, hcost⟩)
  have h1 : dist (decisionVec 1000 Qr 1 1 1 1) ((0 : Fin 5 → ℝ) 1) ≤ R :=
    (dist_le_pi_dist _ 0 1).trans hmem
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, decisionVec_one, abs_of_nonneg hQr_pos.le] at h1
  linarith

/-- `example1R1Rates.inventoryCost` attains no global minimum on `example1R1Rates.feasibleSet`
(its infimum is `0`, while every feasible point has strictly positive cost). -/
theorem example1R1_no_isMinOn_inventoryCost :
    ¬ ∃ xStar ∈ example1R1Rates.feasibleSet,
      IsMinOn example1R1Rates.inventoryCost example1R1Rates.feasibleSet xStar := by
  rintro ⟨xStar, hxStar, hmin⟩
  have hpos : 0 < example1R1Rates.inventoryCost xStar :=
    example1R1Rates.inventoryCost_pos example1R1Rates_posAssumptions
      (example1R1Rates.feasibleSet_subset_continuousFeasibleSet hxStar)
  obtain ⟨Qr, hQr_gt⟩ :=
    exists_nat_gt (max (600 : ℝ) (123000000000 / example1R1Rates.inventoryCost xStar))
  have hQr600 : 600 ≤ Qr := by
    exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hQr_gt).le
  have hQrC : 123000000000 / example1R1Rates.inventoryCost xStar < Qr :=
    lt_of_le_of_lt (le_max_right _ _) hQr_gt
  have hQr_pos : (0 : ℝ) < Qr := by exact_mod_cast (by omega : 0 < Qr)
  have hcost_lt :
      example1R1Rates.inventoryCost (decisionVec 1000 Qr 1 1 1) <
        example1R1Rates.inventoryCost xStar := by
    refine lt_of_le_of_lt (example1R1_inventoryCost_le hQr600) ?_
    rw [div_lt_iff₀ hQr_pos]
    have hmul := (div_lt_iff₀ hpos).mp hQrC
    linarith
  have hle : example1R1Rates.inventoryCost xStar ≤
      example1R1Rates.inventoryCost (decisionVec 1000 Qr 1 1 1) :=
    hmin (example1R1_vec_mem_feasibleSet hQr600)
  linarith

/-- Along `decisionVec Qp 1000 1 1 0` (`Qp ≥ 1400`) in `example1Rates`, `inventoryCost` admits an
affine-linear upper bound `C₁ * Qp + C₀` rather than quadratic growth `Θ(Qp^2)`. -/
theorem example1_inventoryCost_linear_upper_bound :
    ∃ C₁ C₀ : ℝ, 0 < C₁ ∧ ∀ Qp : ℕ, 1400 ≤ Qp →
      decisionVec Qp 1000 1 1 0 ∈ example1Rates.feasibleSet ∧
        example1Rates.inventoryCost (decisionVec Qp 1000 1 1 0) ≤ C₁ * (Qp : ℝ) + C₀ := by
  refine ⟨1, 20000, one_pos, fun Qp hQp ↦ ?_⟩
  have hQpR : (1400 : ℝ) ≤ Qp := by exact_mod_cast hQp
  have hpden : 0 < 1 - 2 * example1Rates.Sp * example1Rates.Dp /
      (example1Rates.hp * ((1 : ℝ) * Qp) ^ 2) := by
    simp only [example1Rates_Sp, example1Rates_Dp, example1Rates_hp]
    have hsq : (1000000 : ℝ) ≤ (1 * (Qp : ℝ)) ^ 2 := by nlinarith
    have hfrac : 2 * 2400 * 250 / (5 * (1 * (Qp : ℝ)) ^ 2) ≤ 1200000 / 5000000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    norm_num at hfrac ⊢
    linarith
  have hrden : 0 < 1 - 2 * example1Rates.Sr * example1Rates.Dr /
      (example1Rates.hr * ((1 : ℝ) * 1000) ^ 2) := by
    simp only [example1Rates_Sr, example1Rates_Dr, example1Rates_hr]
    norm_num
  have hcon : (1 : ℝ) * 1000 * (1 - 0 * example1Rates.r) +
      2 * 0 * example1Rates.r * example1Rates.Sr * example1Rates.Dr /
        (example1Rates.hr * (1 ^ 2 * 1000)) ≤
      (1 : ℝ) * example1Rates.p * example1Rates.q * Qp := by
    simp only [example1Rates_p, example1Rates_q]
    norm_num
    linarith
  have hfeas : decisionVec Qp 1000 1 1 0 ∈ example1Rates.feasibleSet := by
    rw [InventoryRates.mem_feasibleSet_iff]
    refine ⟨isIntegralDecision_decisionVec_iff.mpr
      ⟨by omega, by norm_num, le_rfl, le_rfl, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · rw [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
        InventoryRates.remanRateDenom_apply, decisionVec_zero, decisionVec_one, decisionVec_two,
        decisionVec_three, Nat.cast_one, Nat.cast_ofNat]
      exact ⟨hpden, hrden⟩
    · have hrden' : 0 < example1Rates.remanRateDenom (decisionVec Qp 1000 1 1 0) := by
        simpa only [InventoryRates.remanRateDenom_apply, decisionVec_two, decisionVec_one,
          Nat.cast_one, Nat.cast_ofNat] using hrden
      rw [example1Rates.remanStockLHS_eq example1Rates_posAssumptions
        (by simp only [decisionVec_one]; norm_num)
        (by simp only [decisionVec_two, Nat.cast_one, zero_lt_one]) hrden']
      simpa only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
        decisionVec_four, Nat.cast_one, Nat.cast_ofNat] using hcon
  refine ⟨hfeas, ?_⟩
  have hDen := (InventoryRates.mem_feasibleSet_iff _).mp hfeas |>.2.1
  have hQpPos : (0 : ℝ) < Qp := by linarith
  have hcost : example1Rates.inventoryCost (decisionVec Qp 1000 1 1 0) =
      (1 * example1Rates.Sr + 1 * example1Rates.Sp +
        (example1Rates.Sp / 1 + example1Rates.Sr * example1Rates.hp / (1 * example1Rates.hr)) +
        (example1Rates.q * example1Rates.p * example1Rates.Dp *
            ((Qp : ℝ) / example1Rates.Dp) ^ 2 / 2 +
          (1000 : ℝ) ^ 2 * (example1Rates.Dr /
              (1 - 2 * example1Rates.Sr * example1Rates.Dr /
                (example1Rates.hr * ((1 : ℝ) * 1000) ^ 2)) -
              0 * example1Rates.r * example1Rates.Dr) /
            (2 * (example1Rates.Dr /
              (1 - 2 * example1Rates.Sr * example1Rates.Dr /
                (example1Rates.hr * ((1 : ℝ) * 1000) ^ 2))) ^ 2) +
          0 * example1Rates.r * 1000 * ((1000 : ℝ) / example1Rates.Dr) *
            (1 - example1Rates.Dr / (example1Rates.Dr /
              (1 - 2 * example1Rates.Sr * example1Rates.Dr /
                (example1Rates.hr * ((1 : ℝ) * 1000) ^ 2)))) ^ 2 / 2) * example1Rates.hr) /
        ((Qp : ℝ) / example1Rates.Dp + (1000 : ℝ) / example1Rates.Dr) := by
    rw [InventoryRates.inventoryCost_apply,
      example1Rates.supplyDepotArea_mul_hp_eq example1Rates_posAssumptions
        (by simpa only [decisionVec_zero] using hQpPos)
        (by simp only [decisionVec_one]; norm_num)
        (by simp only [decisionVec_two, Nat.cast_one, zero_lt_one])
        (by simp only [decisionVec_three, Nat.cast_one, zero_lt_one]) hDen,
      example1Rates.repairDepotArea_m_one (by simp only [decisionVec_two, Nat.cast_one]),
      InventoryRates.cycleLength_apply, InventoryRates.tp_apply, InventoryRates.tr_apply,
      InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply,
      InventoryRates.repairableNewRate_eq, InventoryRates.repairableRepRate_apply]
    simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four, Nat.cast_one, Nat.cast_ofNat, one_mul]
  rw [hcost]
  simp only [example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
    example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp, example1Rates_hr]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Papers.arxiv_2509_19639
