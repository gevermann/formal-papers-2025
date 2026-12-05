module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.DepotArea

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasibility, Linear Coercivity, Compactness, and Optimum Attainment (`arXiv:2509.19639v2`)

Formalization of Section 4.2, Theorem 4.1 of Wadhawan and Rizvi,
*Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`, lines 334–388):
- Non-emptiness of `feasibleSet` and `continuousFeasibleSet` for all `0 < r ≤ 1`.
- Explicit positive coercivity coefficient `costCoercivityCoeff` certifying
  `costCoercivityCoeff * (n Q_p + m Q_r) ≤ inventoryCost x` on `continuousFeasibleSet` when `r < 1`.
- Boundedness of cost sublevel sets on `continuousFeasibleSet` and `feasibleSet`, finiteness of
  feasible integer tuples `(Q_p, Q_r, m, n)` below any cost bound, compactness of mixed-integer
  cost sublevel sets, and attainment of a global minimizer of `inventoryCost` on `feasibleSet`
  when `r < 1`.

## Main declarations

- `Papers.arxiv_2509_19639.decisionVec_mem_feasibleSet_of_bounds`,
  `Papers.arxiv_2509_19639.inventoryCost_eq_of_mem`.
- `Papers.arxiv_2509_19639.InventoryRates.feasibleSet_nonempty`,
  `Papers.arxiv_2509_19639.InventoryRates.continuousFeasibleSet_nonempty`.
- `Papers.arxiv_2509_19639.InventoryRates.costCoercivityCoeff`,
  `Papers.arxiv_2509_19639.InventoryRates.costCoercivityCoeff_pos`,
  `Papers.arxiv_2509_19639.InventoryRates.costCoercivityCoeff_mul_le_inventoryCost`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_pos_inventoryCost_linear_lower_bound`.
- `Papers.arxiv_2509_19639.InventoryRates.isBounded_sublevel_continuousFeasibleSet`,
  `Papers.arxiv_2509_19639.InventoryRates.isBounded_sublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.InventoryRates.finite_intTuples_sublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.InventoryRates.isCompact_sublevel_feasibleSet`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_isMinOn_inventoryCost`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 4.2, Theorem 4.1 (, lines 334–388): `feasibleSet_nonempty`,
    `costCoercivityCoeff_mul_le_inventoryCost`, `isBounded_sublevel_feasibleSet`,
    `finite_intTuples_sublevel_feasibleSet`, `isCompact_sublevel_feasibleSet`,
    `exists_isMinOn_inventoryCost`.

## Formalization Notes

See `README.md#formalization-notes` and `CostCounterexamples.lean`: `feasibleSet` itself is
unbounded for all positive rates, and boundedness of cost sublevel sets (as well as attainment of a
global minimizer) requires `r < 1` rather than `0 < r ≤ 1`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Feasibility Membership and Cost Evaluation Criteria -/

/-- Sufficient criterion for `decisionVec Qp Qr m n s ∈ par.feasibleSet` in terms of positivity of
both endogenous rate denominators and the simplified rational stock inequality. -/
theorem decisionVec_mem_feasibleSet_of_bounds (par : InventoryRates)
    (hpar : par.PosAssumptions) {Qp Qr m n : ℕ} {s : ℝ}
    (hQp : 1 ≤ Qp) (hQr : 1 ≤ Qr) (hm : 1 ≤ m) (hn : 1 ≤ n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * ((n : ℝ) * Qp) ^ 2))
    (hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * ((m : ℝ) * Qr) ^ 2))
    (hcon : (m : ℝ) * Qr * (1 - s * par.r) +
        (2 * s * par.r * par.Sr * par.Dr) / (par.hr * ((m : ℝ) ^ 2 * Qr)) ≤
      (n : ℝ) * par.p * par.q * Qp) :
    decisionVec Qp Qr m n s ∈ par.feasibleSet := by
  rw [InventoryRates.mem_feasibleSet_iff]
  refine ⟨isIntegralDecision_decisionVec_iff.mpr ⟨hQp, hQr, hm, hn, hs0, hs1⟩, ?_, ?_⟩
  · rw [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
      InventoryRates.remanRateDenom_apply, decisionVec_zero, decisionVec_one, decisionVec_two,
      decisionVec_three]
    exact ⟨hpden, hrden⟩
  · have hQrPos : (0 : ℝ) < Qr := by exact_mod_cast hQr
    have hmPos : (0 : ℝ) < m := by exact_mod_cast hm
    have hrden' : 0 < par.remanRateDenom (decisionVec Qp Qr m n s) := by
      simpa only [InventoryRates.remanRateDenom_apply, decisionVec_two, decisionVec_one] using hrden
    rw [par.remanStockLHS_eq hpar (by simpa only [decisionVec_one] using hQrPos)
      (by simpa only [decisionVec_two] using hmPos) hrden']
    simpa only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four] using hcon

/-- Closed-form rational formula for `par.inventoryCost x` on `par.feasibleSet` after applying
supply-depot cancellation `supplyDepotArea_mul_hp_eq`. -/
theorem inventoryCost_eq_of_mem (par : InventoryRates) (hpar : par.PosAssumptions)
    {x : Fin 5 → ℝ} (hx : x ∈ par.feasibleSet) :
    par.inventoryCost x =
      (x 2 * par.Sr + x 3 * par.Sp + (par.Sp / x 3 + par.Sr * par.hp / (x 2 * par.hr)) +
        (par.q * par.p * par.Dp * (x 3 * x 0 / par.Dp) ^ 2 / 2 +
          x 2 * (x 1) ^ 2 *
              (par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2)) -
                x 4 * par.r * par.Dr) /
            (2 * (par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2))) ^ 2) +
          x 4 * par.r * x 1 * (x 2 * x 1 / par.Dr) *
              (1 - par.Dr / (par.Dr / (1 - 2 * par.Sr * par.Dr /
                (par.hr * (x 2 * x 1) ^ 2)))) ^ 2 / 2 +
          (1 - 1 / x 2) * (x 2 * x 1 / par.Dr) *
            (x 3 * x 0 / par.Dp * (par.q * par.p * par.Dp) -
              (x 1 / (par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2)))) *
                (par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2)) -
                  x 4 * par.r * par.Dr) -
              (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2)) * par.hr) /
        (x 3 * x 0 / par.Dp + x 2 * x 1 / par.Dr) := by
  have hxc : x ∈ par.continuousFeasibleSet := par.feasibleSet_subset_continuousFeasibleSet hx
  rw [InventoryRates.mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, hDen, _⟩
  rw [InventoryRates.inventoryCost_apply,
    par.supplyDepotArea_mul_hp_eq hpar hCont.qp_pos hCont.qr_pos hCont.m_pos hCont.n_pos hDen,
    InventoryRates.repairDepotArea_apply, InventoryRates.cycleLength_apply,
    InventoryRates.tp_apply, InventoryRates.tr_apply, InventoryRates.remanRate_apply,
    InventoryRates.remanRateDenom_apply, InventoryRates.repairableNewRate_eq,
    InventoryRates.repairableRepRate_apply]

private lemma continuousDecision_coords_le_of_sum_le {x : Fin 5 → ℝ}
    (hCont : IsContinuousDecision x) {B : ℝ} (hsum : x 3 * x 0 + x 2 * x 1 ≤ B) :
    x 0 ≤ B ∧ x 1 ≤ B ∧ x 2 ≤ B ∧ x 3 ≤ B := by
  have hA_nonneg : 0 ≤ x 3 * x 0 := (mul_pos hCont.n_pos hCont.qp_pos).le
  have hB_nonneg : 0 ≤ x 2 * x 1 := (mul_pos hCont.m_pos hCont.qr_pos).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : x 0 ≤ x 3 * x 0 := le_mul_of_one_le_left hCont.qp_pos.le hCont.one_le_n
    linarith
  · have h1 : x 1 ≤ x 2 * x 1 := le_mul_of_one_le_left hCont.qr_pos.le hCont.one_le_m
    linarith
  · have h1 : x 2 ≤ x 2 * x 1 := le_mul_of_one_le_right hCont.m_pos.le hCont.one_le_qr
    linarith
  · have h1 : x 3 ≤ x 3 * x 0 := le_mul_of_one_le_right hCont.n_pos.le hCont.one_le_qp
    linarith

namespace InventoryRates

/-! ### Theorem 4.1: Feasibility, Coercivity, Compactness, and Optimum -/

/-- Under standing positivity assumptions, the mixed-integer feasible set `par.feasibleSet` is
nonempty. -/
theorem feasibleSet_nonempty (par : InventoryRates) (hpar : par.PosAssumptions) :
    par.feasibleSet.Nonempty := by
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * par.Sr * par.Dr / par.hr))
  have hQr1_real : (1 : ℝ) < Qr := lt_of_le_of_lt (le_max_left _ _) hQr_gt
  have hQr : 1 ≤ Qr := by exact_mod_cast hQr1_real.le
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr :=
    lt_of_le_of_lt (le_max_right _ _) hQr_gt
  obtain ⟨Qp, hQp_gt⟩ :=
    exists_nat_gt (max (1 : ℝ) (max (2 * par.Sp * par.Dp / par.hp) ((Qr : ℝ) / (par.p * par.q))))
  have hQp1_real : (1 : ℝ) < Qp := lt_of_le_of_lt (le_max_left _ _) hQp_gt
  have hQp : 1 ≤ Qp := by exact_mod_cast hQp1_real.le
  have hQp_rate : 2 * par.Sp * par.Dp / par.hp < Qp :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQp_gt
  have hQp_con : (Qr : ℝ) / (par.p * par.q) < Qp :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQp_gt
  have hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (((1 : ℕ) : ℝ) * Qp) ^ 2) := by
    have hQp_sq : (Qp : ℝ) ≤ ((1 : ℝ) * Qp) ^ 2 := by nlinarith
    have hlt : 2 * par.Sp * par.Dp / par.hp < ((1 : ℝ) * Qp) ^ 2 := lt_of_lt_of_le hQp_rate hQp_sq
    have hdiv : 2 * par.Sp * par.Dp < par.hp * (((1 : ℕ) : ℝ) * Qp) ^ 2 := by
      have hhp := hpar.hp_pos
      have h' : 2 * par.Sp * par.Dp < ((1 : ℝ) * Qp) ^ 2 * par.hp := (div_lt_iff₀ hhp).mp hlt
      simpa only [Nat.cast_one] using mul_comm par.hp (((1 : ℝ) * Qp) ^ 2) ▸ h'
    have hpos : 0 < par.hp * (((1 : ℕ) : ℝ) * Qp) ^ 2 := by
      have hhp := hpar.hp_pos
      positivity
    linarith [(div_lt_one hpos).mpr hdiv]
  have hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (((1 : ℕ) : ℝ) * Qr) ^ 2) := by
    have hQr_sq : (Qr : ℝ) ≤ ((1 : ℝ) * Qr) ^ 2 := by nlinarith
    have hlt : 2 * par.Sr * par.Dr / par.hr < ((1 : ℝ) * Qr) ^ 2 := lt_of_lt_of_le hQr_rate hQr_sq
    have hdiv : 2 * par.Sr * par.Dr < par.hr * (((1 : ℕ) : ℝ) * Qr) ^ 2 := by
      have hhr := hpar.hr_pos
      have h' : 2 * par.Sr * par.Dr < ((1 : ℝ) * Qr) ^ 2 * par.hr := (div_lt_iff₀ hhr).mp hlt
      simpa only [Nat.cast_one] using mul_comm par.hr (((1 : ℝ) * Qr) ^ 2) ▸ h'
    have hpos : 0 < par.hr * (((1 : ℕ) : ℝ) * Qr) ^ 2 := by
      have hhr := hpar.hr_pos
      positivity
    linarith [(div_lt_one hpos).mpr hdiv]
  have hcon : ((1 : ℕ) : ℝ) * Qr * (1 - 0 * par.r) +
      (2 * 0 * par.r * par.Sr * par.Dr) / (par.hr * (((1 : ℕ) : ℝ) ^ 2 * Qr)) ≤
      ((1 : ℕ) : ℝ) * par.p * par.q * Qp := by
    have hpq : 0 < par.p * par.q := mul_pos hpar.p_pos hpar.q_pos
    have hlt : (Qr : ℝ) < par.p * par.q * Qp := (div_lt_iff₀' hpq).mp hQp_con
    simpa only [Nat.cast_one, one_mul, mul_one, zero_mul, sub_zero, mul_zero, zero_div,
      add_zero] using hlt.le
  exact ⟨decisionVec Qp Qr 1 1 0,
    decisionVec_mem_feasibleSet_of_bounds par hpar hQp hQr le_rfl le_rfl le_rfl zero_le_one
      hpden hrden hcon⟩

/-- Under standing positivity assumptions, the continuous relaxation `par.continuousFeasibleSet` is
nonempty. -/
theorem continuousFeasibleSet_nonempty (par : InventoryRates) (hpar : par.PosAssumptions) :
    par.continuousFeasibleSet.Nonempty :=
  (par.feasibleSet_nonempty hpar).mono par.feasibleSet_subset_continuousFeasibleSet

/-- Explicit coercivity constant `c > 0` (when `r < 1`) certifying the linear lower bound
`c * (x 3 * x 0 + x 2 * x 1) ≤ par.inventoryCost x` on `par.continuousFeasibleSet`. -/
noncomputable def costCoercivityCoeff (par : InventoryRates) : ℝ :=
  par.hr * par.p * par.q * par.Dr * (1 - par.r) ^ 2 /
    (2 * (2 - par.r) * ((1 - par.r) * par.Dr + par.Dp))

/-- Definitional equality for `InventoryRates.costCoercivityCoeff`. -/
theorem costCoercivityCoeff_def (par : InventoryRates) :
    par.costCoercivityCoeff =
      par.hr * par.p * par.q * par.Dr * (1 - par.r) ^ 2 /
        (2 * (2 - par.r) * ((1 - par.r) * par.Dr + par.Dp)) := by rfl

/-- Positivity of `costCoercivityCoeff` under `PosAssumptions` and `r < 1`. -/
theorem costCoercivityCoeff_pos (par : InventoryRates) (hpar : par.PosAssumptions)
    (hr : par.r < 1) : 0 < par.costCoercivityCoeff := by
  rw [costCoercivityCoeff_def]
  have hhr := hpar.hr_pos
  have hp := hpar.p_pos
  have hq := hpar.q_pos
  have hDr := hpar.Dr_pos
  have hDp := hpar.Dp_pos
  have h1r : 0 < 1 - par.r := sub_pos.mpr hr
  have h2r : 0 < 2 - par.r := by linarith
  positivity

private lemma repairableNewRate_tp_sq_le_repairDepotArea (par : InventoryRates)
    {x : Fin 5 → ℝ} (hpar : par.PosAssumptions) (hx : x ∈ par.continuousFeasibleSet) :
    par.repairableNewRate * (par.tp x) ^ 2 / 2 ≤ par.repairDepotArea x := by
  have hnet := par.netRepairInventory_ge hpar hx
  rw [mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, _⟩
  have htr : 0 ≤ par.tr x := (par.tr_pos hpar hCont.qr_pos hCont.m_pos).le
  have hlamDiff : 0 ≤ par.remanRate x - par.repairableRepRate x :=
    sub_nonneg.mpr
      (par.repairableRepRate_lt_remanRate hpar hCont.qr_pos hCont.m_pos hCont.s_nonneg
        hCont.s_le_one hDen.remanRateDenom_pos).le
  have hm_coeff : 0 ≤ 1 - 1 / x 2 := by
    have hle : 1 / x 2 ≤ 1 := div_le_one_of_le₀ hCont.one_le_m (by linarith [hCont.m_pos])
    linarith
  have h1sr : 0 ≤ 1 - x 4 * par.r := by
    nlinarith [hCont.s_nonneg, hCont.s_le_one, hpar.r_pos, hpar.r_le_one]
  have hnet_nonneg : 0 ≤ x 2 / 2 * x 1 * (1 - x 4 * par.r) := by
    have hmpos := hCont.m_pos
    have hqr := hCont.qr_pos.le
    positivity
  have hrect_nonneg :
      0 ≤ (1 - 1 / x 2) * par.tr x *
        (par.tp x * par.repairableNewRate -
          (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
          (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2) :=
    mul_nonneg (mul_nonneg hm_coeff htr) (le_trans hnet_nonneg hnet)
  have ht2 :
      0 ≤ x 2 * (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) /
        (2 * (par.remanRate x) ^ 2) := by
    have hmpos := hCont.m_pos
    positivity
  have ht3 : 0 ≤ x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 := by
    have hs0 := hCont.s_nonneg
    have hrr := hpar.r_pos
    have hqr := hCont.qr_pos
    positivity
  rw [repairDepotArea_apply]
  linarith

/-- Explicit linear coercivity bound on `inventoryCost` over `continuousFeasibleSet` when
`r < 1`. -/
theorem costCoercivityCoeff_mul_le_inventoryCost (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) {x : Fin 5 → ℝ}
    (hx : x ∈ par.continuousFeasibleSet) :
    par.costCoercivityCoeff * (x 3 * x 0 + x 2 * x 1) ≤ par.inventoryCost x := by
  have hrep := repairableNewRate_tp_sq_le_repairDepotArea par hpar hx
  have hxc := hx
  rw [mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, hDen, hCon⟩
  have hA : 0 < x 3 * x 0 := mul_pos hCont.n_pos hCont.qp_pos
  have hB : 0 < x 2 * x 1 := mul_pos hCont.m_pos hCont.qr_pos
  have h1r : 0 < 1 - par.r := sub_pos.mpr hr
  have h2r : 0 < 2 - par.r := by linarith
  have hDp := hpar.Dp_pos
  have hDr := hpar.Dr_pos
  have hhr := hpar.hr_pos
  have hT : 0 < par.cycleLength x :=
    par.cycleLength_pos hpar hCont.qp_pos hCont.qr_pos hCont.m_pos hCont.n_pos
  have hsup :=
    par.supplyDepotArea_pos hpar hCont.qp_pos hCont.qr_pos hCont.m_pos hCont.n_pos hDen
  have hB_le : (1 - par.r) * (x 2 * x 1) ≤ x 3 * x 0 := by
    have hrem : x 2 * x 1 * (1 - x 4 * par.r) ≤ par.remanStockLHS x := by
      rw [par.remanStockLHS_eq hpar hCont.qr_pos hCont.m_pos hDen.remanRateDenom_pos]
      have hs0 := hCont.s_nonneg
      have hrr := hpar.r_pos
      have hSr := hpar.Sr_pos
      have hmpos := hCont.m_pos
      have hqrpos := hCont.qr_pos
      have htail :
          0 ≤ 2 * x 4 * par.r * par.Sr * par.Dr / (par.hr * (x 2 ^ 2 * x 1)) := by positivity
      linarith
    have h1sr_ge : 1 - par.r ≤ 1 - x 4 * par.r := by nlinarith [hCont.s_le_one, hpar.r_pos]
    have hmul_le : (1 - par.r) * (x 2 * x 1) ≤ x 2 * x 1 * (1 - x 4 * par.r) := by nlinarith [hB]
    have hpq_le : par.p * par.q ≤ 1 := by
      nlinarith [hpar.p_pos, hpar.p_le_one, hpar.q_pos, hpar.q_le_one]
    have hrhs_le : x 3 * par.p * par.q * x 0 ≤ x 3 * x 0 := by nlinarith [hA]
    exact hmul_le.trans (hrem.trans (hCon.trans hrhs_le))
  have hsum_le : x 3 * x 0 + x 2 * x 1 ≤ (2 - par.r) * (x 3 * x 0) / (1 - par.r) := by
    rw [le_div_iff₀ h1r]; nlinarith
  have hT_le :
      par.cycleLength x ≤
        ((1 - par.r) * par.Dr + par.Dp) * (x 3 * x 0) / (par.Dp * par.Dr * (1 - par.r)) := by
    rw [cycleLength_apply, tp_apply, tr_apply]
    have hdenT : 0 < par.Dp * par.Dr * (1 - par.r) := by positivity
    rw [div_add_div _ _ hDp.ne' hDr.ne', div_le_div_iff₀ (mul_pos hDp hDr) hdenT]
    have hmul : par.Dp ^ 2 * par.Dr * ((1 - par.r) * (x 2 * x 1)) ≤
        par.Dp ^ 2 * par.Dr * (x 3 * x 0) :=
      mul_le_mul_of_nonneg_left hB_le (by positivity)
    linarith
  have hprod_le :
      (x 3 * x 0 + x 2 * x 1) * par.cycleLength x ≤
        ((2 - par.r) * ((1 - par.r) * par.Dr + par.Dp)) * (x 3 * x 0) ^ 2 /
          (par.Dp * par.Dr * (1 - par.r) ^ 2) := by
    have hmul := mul_le_mul hsum_le hT_le hT.le (by positivity)
    have h_eq :
        (2 - par.r) * (x 3 * x 0) / (1 - par.r) *
            (((1 - par.r) * par.Dr + par.Dp) * (x 3 * x 0) / (par.Dp * par.Dr * (1 - par.r))) =
          ((2 - par.r) * ((1 - par.r) * par.Dr + par.Dp)) * (x 3 * x 0) ^ 2 /
            (par.Dp * par.Dr * (1 - par.r) ^ 2) := by
      field_simp
    rwa [h_eq] at hmul
  have hcoeff_nonneg : 0 ≤ par.costCoercivityCoeff := (par.costCoercivityCoeff_pos hpar hr).le
  have hLHS_le :
      par.costCoercivityCoeff * (x 3 * x 0 + x 2 * x 1) * par.cycleLength x ≤
        par.hr * par.p * par.q / (2 * par.Dp) * (x 3 * x 0) ^ 2 := by
    calc
      par.costCoercivityCoeff * (x 3 * x 0 + x 2 * x 1) * par.cycleLength x =
          par.costCoercivityCoeff * ((x 3 * x 0 + x 2 * x 1) * par.cycleLength x) := by ring
      _ ≤ par.costCoercivityCoeff *
            (((2 - par.r) * ((1 - par.r) * par.Dr + par.Dp)) * (x 3 * x 0) ^ 2 /
              (par.Dp * par.Dr * (1 - par.r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod_le hcoeff_nonneg
      _ = par.hr * par.p * par.q / (2 * par.Dp) * (x 3 * x 0) ^ 2 := by
          rw [costCoercivityCoeff_def]
          have hden1 : (1 - par.r) ≠ 0 := h1r.ne'
          have hden2 : (2 - par.r) ≠ 0 := h2r.ne'
          have hden3 : (1 - par.r) * par.Dr + par.Dp ≠ 0 := by positivity
          field_simp
  have hRHS_le :
      par.hr * par.p * par.q / (2 * par.Dp) * (x 3 * x 0) ^ 2 ≤
        par.inventoryCost x * par.cycleLength x := by
    have hterm_eq :
        par.hr * par.p * par.q / (2 * par.Dp) * (x 3 * x 0) ^ 2 =
          par.repairableNewRate * (par.tp x) ^ 2 / 2 * par.hr := by
      rw [repairableNewRate_eq, tp_apply]
      field_simp
    have hnum_le : par.repairDepotArea x * par.hr ≤ par.inventoryCost x * par.cycleLength x := by
      rw [inventoryCost_apply, div_mul_cancel₀ _ hT.ne']
      have hmpos := hCont.m_pos
      have hnpos := hCont.n_pos
      have hSr := hpar.Sr_pos
      have hSp := hpar.Sp_pos
      have hhp := hpar.hp_pos
      have hother : 0 ≤ x 2 * par.Sr + x 3 * par.Sp + par.supplyDepotArea x * par.hp := by
        positivity
      linarith
    exact hterm_eq.symm ▸ (mul_le_mul_of_nonneg_right hrep hhr.le).trans hnum_le
  exact le_of_mul_le_mul_right (hLHS_le.trans hRHS_le) hT

/-- Coercivity of `inventoryCost` on `continuousFeasibleSet` under `r < 1`: there exists `c > 0`
such that `c * (x 3 * x 0 + x 2 * x 1) ≤ par.inventoryCost x` for all
`x ∈ par.continuousFeasibleSet`. -/
theorem exists_pos_inventoryCost_linear_lower_bound (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) :
    ∃ c > 0, ∀ x ∈ par.continuousFeasibleSet, c * (x 3 * x 0 + x 2 * x 1) ≤ par.inventoryCost x :=
  ⟨par.costCoercivityCoeff, par.costCoercivityCoeff_pos hpar hr,
    fun _ hx ↦ par.costCoercivityCoeff_mul_le_inventoryCost hpar hr hx⟩

/-- Every cost sublevel set `{x ∈ par.continuousFeasibleSet | par.inventoryCost x ≤ M}` is bounded
in `Fin 5 → ℝ` when `r < 1`. -/
theorem isBounded_sublevel_continuousFeasibleSet (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) (M : ℝ) :
    Bornology.IsBounded {x ∈ par.continuousFeasibleSet | par.inventoryCost x ≤ M} := by
  have hc := par.costCoercivityCoeff_pos hpar hr
  let B : ℝ := max 1 (M / par.costCoercivityCoeff)
  have hbox_compact : IsCompact {x : Fin 5 → ℝ | ∀ i : Fin 5, x i ∈ Set.Icc (0 : ℝ) B} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine hbox_compact.isBounded.subset ?_
  intro x ⟨hx, hcost⟩ i
  have hlin : par.costCoercivityCoeff * (x 3 * x 0 + x 2 * x 1) ≤ M :=
    (par.costCoercivityCoeff_mul_le_inventoryCost hpar hr hx).trans hcost
  have hsum : x 3 * x 0 + x 2 * x 1 ≤ B :=
    ((le_div_iff₀' hc).mpr hlin).trans (le_max_right _ _)
  rw [mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, _, _⟩
  rcases continuousDecision_coords_le_of_sum_le hCont hsum with ⟨hx0_le, hx1_le, hx2_le, hx3_le⟩
  have hx4_le : x 4 ≤ B := hCont.s_le_one.trans (le_max_left _ _)
  fin_cases i
  · exact ⟨hCont.qp_pos.le, hx0_le⟩
  · exact ⟨hCont.qr_pos.le, hx1_le⟩
  · exact ⟨hCont.m_pos.le, hx2_le⟩
  · exact ⟨hCont.n_pos.le, hx3_le⟩
  · exact ⟨hCont.s_nonneg, hx4_le⟩

/-- Every cost sublevel set `{x ∈ par.feasibleSet | par.inventoryCost x ≤ M}` is bounded in
`Fin 5 → ℝ` when `r < 1`. -/
theorem isBounded_sublevel_feasibleSet (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) (M : ℝ) :
    Bornology.IsBounded {x ∈ par.feasibleSet | par.inventoryCost x ≤ M} :=
  (par.isBounded_sublevel_continuousFeasibleSet hpar hr M).subset fun _ ⟨hx, hcost⟩ ↦
    ⟨par.feasibleSet_subset_continuousFeasibleSet hx, hcost⟩

/-- Only finitely many integer tuples `(Q_p, Q_r, m, n)` appear in any cost sublevel set of
`par.feasibleSet` when `r < 1`. -/
theorem finite_intTuples_sublevel_feasibleSet (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) (M : ℝ) :
    ∃ S : Finset (ℕ × ℕ × ℕ × ℕ),
      ∀ x ∈ par.feasibleSet, par.inventoryCost x ≤ M →
        ∃ Qp Qr m n, (Qp, Qr, m, n) ∈ S ∧ x = decisionVec Qp Qr m n (x 4) := by
  have hc := par.costCoercivityCoeff_pos hpar hr
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 (M / par.costCoercivityCoeff))
  let I := Finset.Icc 1 N
  refine ⟨I ×ˢ (I ×ˢ (I ×ˢ I)), fun x hx hcost ↦ ?_⟩
  have hxc := par.feasibleSet_subset_continuousFeasibleSet hx
  have hlin : par.costCoercivityCoeff * (x 3 * x 0 + x 2 * x 1) ≤ M :=
    (par.costCoercivityCoeff_mul_le_inventoryCost hpar hr hxc).trans hcost
  have hsum : x 3 * x 0 + x 2 * x 1 ≤ N :=
    ((le_div_iff₀' hc).mpr hlin).trans ((le_max_right _ _).trans hN)
  rw [mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, _, _⟩
  rcases continuousDecision_coords_le_of_sum_le hCont hsum with ⟨hx0_le, hx1_le, hx2_le, hx3_le⟩
  rw [mem_feasibleSet_iff] at hx
  rcases hx with ⟨hInt, _, _⟩
  rw [isIntegralDecision_iff] at hInt
  rcases hInt with ⟨⟨Qp, hQp, h0⟩, ⟨Qr, hQr, h1⟩, ⟨m, hm, h2⟩, ⟨n, hn, h3⟩, _, _⟩
  have hQp_le : Qp ≤ N := by exact_mod_cast h0 ▸ hx0_le
  have hQr_le : Qr ≤ N := by exact_mod_cast h1 ▸ hx1_le
  have hm_le : m ≤ N := by exact_mod_cast h2 ▸ hx2_le
  have hn_le : n ≤ N := by exact_mod_cast h3 ▸ hx3_le
  refine ⟨Qp, Qr, m, n, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hQp, hQp_le⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hQr, hQr_le⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm_le⟩,
    Finset.mem_Icc.mpr ⟨hn, hn_le⟩⟩⟩⟩, ?_⟩
  ext i
  fin_cases i
  · exact h0.trans (decisionVec_zero Qp Qr m n (x 4)).symm
  · exact h1.trans (decisionVec_one Qp Qr m n (x 4)).symm
  · exact h2.trans (decisionVec_two Qp Qr m n (x 4)).symm
  · exact h3.trans (decisionVec_three Qp Qr m n (x 4)).symm
  · exact (decisionVec_four Qp Qr m n (x 4)).symm

private lemma isCompact_qualitySlice (par : InventoryRates) (x : Fin 5 → ℝ) (M : ℝ) :
    IsCompact {s ∈ Set.Icc (0 : ℝ) 1 |
      setQuality x s ∈ par.feasibleSet ∧ par.inventoryCost (setQuality x s) ≤ M} := by
  by_cases hbase :
      (∃ Qp : ℕ, 1 ≤ Qp ∧ x 0 = Qp) ∧ (∃ Qr : ℕ, 1 ≤ Qr ∧ x 1 = Qr) ∧
        (∃ m : ℕ, 1 ≤ m ∧ x 2 = m) ∧ (∃ n : ℕ, 1 ≤ n ∧ x 3 = n) ∧ par.PosRateDenoms x
  · have heq :
        {s ∈ Set.Icc (0 : ℝ) 1 |
            setQuality x s ∈ par.feasibleSet ∧ par.inventoryCost (setQuality x s) ≤ M} =
          Set.Icc (0 : ℝ) 1 ∩
            ({s | par.remanStockLHS (setQuality x s) ≤ x 3 * par.p * par.q * x 0} ∩
              {s | par.inventoryCost (setQuality x s) ≤ M}) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, mem_feasibleSet_iff,
        isIntegralDecision_setQuality_iff, par.posRateDenoms_setQuality_iff,
        setQuality_three, setQuality_zero]
      constructor
      · rintro ⟨hs, ⟨_, _, hcon⟩, hcost⟩
        exact ⟨hs, hcon, hcost⟩
      · rintro ⟨hs, hcon, hcost⟩
        rcases hbase with ⟨h0, h1, h2, h3, hden⟩
        exact ⟨hs, ⟨⟨h0, h1, h2, h3, hs⟩, hden, hcon⟩, hcost⟩
    rw [heq]
    have hc1 : IsClosed {s | par.remanStockLHS (setQuality x s) ≤ x 3 * par.p * par.q * x 0} :=
      isClosed_le (par.continuous_remanStockLHS_setQuality x) continuous_const
    have hc2 : IsClosed {s | par.inventoryCost (setQuality x s) ≤ M} :=
      isClosed_le (par.continuous_inventoryCost_setQuality x) continuous_const
    exact isCompact_Icc.inter_right (hc1.inter hc2)
  · have hempty :
        {s ∈ Set.Icc (0 : ℝ) 1 |
            setQuality x s ∈ par.feasibleSet ∧ par.inventoryCost (setQuality x s) ≤ M} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hmem _
      rw [mem_feasibleSet_iff, isIntegralDecision_setQuality_iff,
        par.posRateDenoms_setQuality_iff] at hmem
      rcases hmem with ⟨⟨h0, h1, h2, h3, _⟩, hden, _⟩
      exact hbase ⟨h0, h1, h2, h3, hden⟩
    rw [hempty]
    exact isCompact_empty

/-- Every cost sublevel set `{x ∈ par.feasibleSet | par.inventoryCost x ≤ M}` is compact in
`Fin 5 → ℝ` when `r < 1`. -/
theorem isCompact_sublevel_feasibleSet (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) (M : ℝ) :
    IsCompact {x ∈ par.feasibleSet | par.inventoryCost x ≤ M} := by
  obtain ⟨S, hS⟩ := par.finite_intTuples_sublevel_feasibleSet hpar hr M
  let base : ℕ × ℕ × ℕ × ℕ → Fin 5 → ℝ := fun t ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0
  let slice : ℕ × ℕ × ℕ × ℕ → Set ℝ := fun t ↦
    {s ∈ Set.Icc (0 : ℝ) 1 |
      setQuality (base t) s ∈ par.feasibleSet ∧ par.inventoryCost (setQuality (base t) s) ≤ M}
  have hunion :
      {x ∈ par.feasibleSet | par.inventoryCost x ≤ M} =
        ⋃ t ∈ S, (setQuality (base t)) '' slice t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨hx, hcost⟩
      obtain ⟨Qp, Qr, m, n, htS, hxeq⟩ := hS x hx hcost
      have hxc := par.feasibleSet_subset_continuousFeasibleSet hx
      rw [mem_continuousFeasibleSet_iff] at hxc
      have hsIcc : x 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨hxc.1.s_nonneg, hxc.1.s_le_one⟩
      have hqual : setQuality (base (Qp, Qr, m, n)) (x 4) = x := by
        simpa only [base, setQuality_decisionVec] using hxeq.symm
      refine ⟨(Qp, Qr, m, n), htS, x 4, ⟨hsIcc, ?_⟩, hqual⟩
      simpa only [hqual] using And.intro hx hcost
    · rintro ⟨t, _, s, ⟨_, hmem, hcost⟩, rfl⟩
      exact ⟨hmem, hcost⟩
  rw [hunion]
  refine S.isCompact_biUnion fun t _ ↦ ?_
  exact (isCompact_qualitySlice par (base t) M).image (continuous_setQuality (base t))

/-- Attainment of the global minimum of `par.inventoryCost` over `par.feasibleSet` under
`PosAssumptions` and `r < 1`. -/
theorem exists_isMinOn_inventoryCost (par : InventoryRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) :
    ∃ xStar ∈ par.feasibleSet, IsMinOn par.inventoryCost par.feasibleSet xStar := by
  classical
  obtain ⟨x₀, hx₀⟩ := par.feasibleSet_nonempty hpar
  let M : ℝ := par.inventoryCost x₀
  obtain ⟨S, hS⟩ := par.finite_intTuples_sublevel_feasibleSet hpar hr M
  let base : ℕ × ℕ × ℕ × ℕ → Fin 5 → ℝ := fun t ↦ decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 0
  let slice : ℕ × ℕ × ℕ × ℕ → Set ℝ := fun t ↦
    {s ∈ Set.Icc (0 : ℝ) 1 |
      setQuality (base t) s ∈ par.feasibleSet ∧ par.inventoryCost (setQuality (base t) s) ≤ M}
  have hmin : ∀ t, (slice t).Nonempty →
      ∃ s ∈ slice t, IsMinOn (fun s ↦ par.inventoryCost (setQuality (base t) s)) (slice t) s :=
    fun t hne ↦ (isCompact_qualitySlice par (base t) M).exists_isMinOn hne
      (par.continuous_inventoryCost_setQuality (base t)).continuousOn
  let pickS : ℕ × ℕ × ℕ × ℕ → ℝ := fun t ↦
    if hne : (slice t).Nonempty then (hmin t hne).choose else 0
  let active : Finset (ℕ × ℕ × ℕ × ℕ) := S.filter fun t ↦ (slice t).Nonempty
  have hactive : active.Nonempty := by
    obtain ⟨Qp, Qr, m, n, htS, hxeq⟩ := hS x₀ hx₀ le_rfl
    have hx₀c := par.feasibleSet_subset_continuousFeasibleSet hx₀
    rw [mem_continuousFeasibleSet_iff] at hx₀c
    have hqual : setQuality (base (Qp, Qr, m, n)) (x₀ 4) = x₀ := by
      simpa only [base, setQuality_decisionVec] using hxeq.symm
    have hs : x₀ 4 ∈ slice (Qp, Qr, m, n) := by
      refine ⟨⟨hx₀c.1.s_nonneg, hx₀c.1.s_le_one⟩, ?_⟩
      simpa only [hqual] using And.intro hx₀ le_rfl
    exact ⟨(Qp, Qr, m, n), Finset.mem_filter.mpr ⟨htS, ⟨x₀ 4, hs⟩⟩⟩
  obtain ⟨tStar, htStar, htStarMin⟩ :=
    active.exists_min_image (fun t ↦ par.inventoryCost (setQuality (base t) (pickS t))) hactive
  have hneStar : (slice tStar).Nonempty := (Finset.mem_filter.mp htStar).2
  have hsStarMem : pickS tStar ∈ slice tStar := by
    simpa only [pickS, dite_eq_left hneStar] using (hmin tStar hneStar).choose_spec.1
  let xStar : Fin 5 → ℝ := setQuality (base tStar) (pickS tStar)
  refine ⟨xStar, hsStarMem.2.1, fun y hy ↦ ?_⟩
  by_cases hM : par.inventoryCost y ≤ M
  · obtain ⟨Qp, Qr, m, n, htS, hyeq⟩ := hS y hy hM
    have hyc := par.feasibleSet_subset_continuousFeasibleSet hy
    rw [mem_continuousFeasibleSet_iff] at hyc
    have hqual : setQuality (base (Qp, Qr, m, n)) (y 4) = y := by
      simpa only [base, setQuality_decisionVec] using hyeq.symm
    have hys : y 4 ∈ slice (Qp, Qr, m, n) := by
      refine ⟨⟨hyc.1.s_nonneg, hyc.1.s_le_one⟩, ?_⟩
      simpa only [hqual] using And.intro hy hM
    have hneT : (slice (Qp, Qr, m, n)).Nonempty := ⟨y 4, hys⟩
    have htAct : (Qp, Qr, m, n) ∈ active := Finset.mem_filter.mpr ⟨htS, hneT⟩
    have hstep1 :
        par.inventoryCost xStar ≤
          par.inventoryCost (setQuality (base (Qp, Qr, m, n)) (pickS (Qp, Qr, m, n))) :=
      htStarMin (Qp, Qr, m, n) htAct
    have hstep2 :
        par.inventoryCost (setQuality (base (Qp, Qr, m, n)) (pickS (Qp, Qr, m, n))) ≤
          par.inventoryCost (setQuality (base (Qp, Qr, m, n)) (y 4)) := by
      have hmin_y :
          par.inventoryCost
              (setQuality (base (Qp, Qr, m, n)) (hmin (Qp, Qr, m, n) hneT).choose) ≤
            par.inventoryCost (setQuality (base (Qp, Qr, m, n)) (y 4)) :=
        (hmin (Qp, Qr, m, n) hneT).choose_spec.2 hys
      simpa only [pickS, dite_eq_left hneT] using hmin_y
    exact hqual ▸ (hstep1.trans hstep2)
  · have hlt : M < par.inventoryCost y := lt_of_not_ge hM
    exact hsStarMem.2.2.trans hlt.le

end InventoryRates

end Papers.arxiv_2509_19639
