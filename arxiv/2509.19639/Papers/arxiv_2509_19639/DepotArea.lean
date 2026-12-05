module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depot Areas, Rate Bounds, and Appendix Decompositions (`arXiv:2509.19639v2`)

Algebraic and geometric properties of endogenous rates, supply-depot and repair-depot holding
areas, Appendix triangle/rectangle decompositions, cost positivity, continuity in secondary
quality `s`, and the Example 4.1 benchmark parameter configuration from
Wadhawan and Rizvi (`arXiv:2509.19639v2`, Sections 3, 4.1, 4.3, and 7).

## Main declarations

- `Papers.arxiv_2509_19639.InventoryRates.prodRate_gt_Dp`,
  `Papers.arxiv_2509_19639.InventoryRates.remanRate_gt_Dr`,
  `Papers.arxiv_2509_19639.InventoryRates.remanStockLHS_eq`,
  `Papers.arxiv_2509_19639.InventoryRates.supplyDepotArea_mul_hp_eq`.
- `Papers.arxiv_2509_19639.InventoryRates.supplyDepotArea_eq_triangles`,
  `Papers.arxiv_2509_19639.InventoryRates.repairDepotArea_eq_appendix`,
  `Papers.arxiv_2509_19639.InventoryRates.repairDepotArea_m_one`,
  `Papers.arxiv_2509_19639.InventoryRates.netRepairInventory_ge`,
  `Papers.arxiv_2509_19639.InventoryRates.repairDepotArea_nonneg`,
  `Papers.arxiv_2509_19639.InventoryRates.inventoryCost_pos`.
- `Papers.arxiv_2509_19639.InventoryRates.continuous_remanStockLHS_setQuality`,
  `Papers.arxiv_2509_19639.InventoryRates.continuous_repairDepotArea_setQuality`,
  `Papers.arxiv_2509_19639.InventoryRates.continuous_inventoryCost_setQuality`.
- `Papers.arxiv_2509_19639.example1Rates`,
  `Papers.arxiv_2509_19639.example1Rates_posAssumptions`,
  `Papers.arxiv_2509_19639.example1Rates_r_lt_one`,
  `Papers.arxiv_2509_19639.example1_decisionVec_mem_feasibleSet`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 3 (, lines 217–246) & Section 4.1 (, `\eqref{con1}`,
    `\eqref{eqcost1a}`, lines 247–333): `prodRate_gt_Dp`, `remanRate_gt_Dr`, `remanStockLHS_eq`,
    `supplyDepotArea_mul_hp_eq`, `netRepairInventory_ge`, `repairDepotArea_nonneg`,
    `inventoryCost_pos`.
  - Section 4.3, Example 4.1 (, lines 436–443): `example1Rates`,
    `example1Rates_posAssumptions`, `example1Rates_r_lt_one`,
    `example1_decisionVec_mem_feasibleSet`.
  - Section 7, Appendix (, lines 995–1029): `supplyDepotArea_eq_triangles`,
    `repairDepotArea_eq_appendix`, `repairDepotArea_m_one`.
-/

public section

namespace Papers.arxiv_2509_19639

namespace InventoryRates

/-! ### Invariance Under `setQuality` -/

/-- Invariance of `tp` under changing coordinate `4` via `setQuality`. -/
theorem tp_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.tp (setQuality x s) = par.tp x := by
  simp only [tp_apply, setQuality_three, setQuality_zero]

/-- Invariance of `tr` under changing coordinate `4` via `setQuality`. -/
theorem tr_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.tr (setQuality x s) = par.tr x := by
  simp only [tr_apply, setQuality_two, setQuality_one]

/-- Invariance of `cycleLength` under changing coordinate `4` via `setQuality`. -/
theorem cycleLength_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.cycleLength (setQuality x s) = par.cycleLength x := by
  simp only [cycleLength_apply, tp_setQuality, tr_setQuality]

/-- Invariance of `prodRateDenom` under changing coordinate `4` via `setQuality`. -/
theorem prodRateDenom_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.prodRateDenom (setQuality x s) = par.prodRateDenom x := by
  simp only [prodRateDenom_apply, setQuality_three, setQuality_zero]

/-- Invariance of `remanRateDenom` under changing coordinate `4` via `setQuality`. -/
theorem remanRateDenom_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.remanRateDenom (setQuality x s) = par.remanRateDenom x := by
  simp only [remanRateDenom_apply, setQuality_two, setQuality_one]

/-- Invariance of `prodRate` under changing coordinate `4` via `setQuality`. -/
theorem prodRate_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.prodRate (setQuality x s) = par.prodRate x := by
  simp only [prodRate_apply, prodRateDenom_setQuality]

/-- Invariance of `remanRate` under changing coordinate `4` via `setQuality`. -/
theorem remanRate_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.remanRate (setQuality x s) = par.remanRate x := by
  simp only [remanRate_apply, remanRateDenom_setQuality]

/-- Invariance of `PosRateDenoms` under changing coordinate `4` via `setQuality`. -/
theorem posRateDenoms_setQuality_iff (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.PosRateDenoms (setQuality x s) ↔ par.PosRateDenoms x := by
  simp only [posRateDenoms_iff, prodRateDenom_setQuality, remanRateDenom_setQuality]

/-- Invariance of `supplyDepotArea` under changing coordinate `4` via `setQuality`. -/
theorem supplyDepotArea_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) (s : ℝ) :
    par.supplyDepotArea (setQuality x s) = par.supplyDepotArea x := by
  simp only [supplyDepotArea_apply, tp_setQuality, tr_setQuality, prodRate_setQuality,
    remanRate_setQuality, setQuality_zero, setQuality_one]

/-! ### Positivity, Algebraic Identities, and Appendix Decompositions -/

/-- Positivity of the manufacturing cycle length `T_p`. -/
theorem tp_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx0 : 0 < x 0) (hx3 : 0 < x 3) : 0 < par.tp x := by
  rw [tp_apply]
  have hDp := hpar.Dp_pos
  positivity

/-- Positivity of the remanufacturing cycle length `T_r`. -/
theorem tr_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) : 0 < par.tr x := by
  rw [tr_apply]
  have hDr := hpar.Dr_pos
  positivity

/-- Positivity of the total cycle length `T = T_p + T_r`. -/
theorem cycleLength_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hx3 : 0 < x 3) :
    0 < par.cycleLength x := by
  rw [cycleLength_apply]
  exact add_pos (par.tp_pos hpar hx0 hx3) (par.tr_pos hpar hx1 hx2)

/-- Under positive parameters and positive `(Q_p, n)`, the production rate denominator is strictly
less than `1`. -/
theorem prodRateDenom_lt_one (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx0 : 0 < x 0) (hx3 : 0 < x 3) : par.prodRateDenom x < 1 := by
  rw [prodRateDenom_apply]
  have hDp := hpar.Dp_pos
  have hSp := hpar.Sp_pos
  have hhp := hpar.hp_pos
  have hterm : 0 < 2 * par.Sp * par.Dp / (par.hp * (x 3 * x 0) ^ 2) := by positivity
  linarith

/-- Under positive parameters and positive `(Q_r, m)`, the remanufacturing rate denominator is
strictly less than `1`. -/
theorem remanRateDenom_lt_one (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) : par.remanRateDenom x < 1 := by
  rw [remanRateDenom_apply]
  have hDr := hpar.Dr_pos
  have hSr := hpar.Sr_pos
  have hhr := hpar.hr_pos
  have hterm : 0 < 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2) := by positivity
  linarith

/-- Under positive parameters, positive `(Q_p, n)`, and positive `prodRateDenom x`, the endogenous
production rate strictly exceeds the new-item demand rate (`P > D_p`). -/
theorem prodRate_gt_Dp (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx0 : 0 < x 0) (hx3 : 0 < x 3) (hden : 0 < par.prodRateDenom x) :
    par.Dp < par.prodRate x := by
  rw [prodRate_apply, lt_div_iff₀ hden]
  have hlt := par.prodRateDenom_lt_one hpar hx0 hx3
  nlinarith [hpar.Dp_pos]

/-- Under positive parameters, positive `(Q_r, m)`, and positive `remanRateDenom x`, the endogenous
remanufacturing rate strictly exceeds the repaired-item demand rate (`λ > D_r`). -/
theorem remanRate_gt_Dr (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hden : 0 < par.remanRateDenom x) :
    par.Dr < par.remanRate x := by
  rw [remanRate_apply, lt_div_iff₀ hden]
  have hlt := par.remanRateDenom_lt_one hpar hx1 hx2
  nlinarith [hpar.Dr_pos]

/-- Positivity of the endogenous production rate `P`. -/
theorem prodRate_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hden : 0 < par.prodRateDenom x) : 0 < par.prodRate x := by
  rw [prodRate_apply]
  exact div_pos hpar.Dp_pos hden

/-- Positivity of the endogenous remanufacturing rate `λ`. -/
theorem remanRate_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hden : 0 < par.remanRateDenom x) : 0 < par.remanRate x := by
  rw [remanRate_apply]
  exact div_pos hpar.Dr_pos hden

/-- Positivity of the primary-market repairable return rate `R_1 = q p D_p`. -/
theorem repairableNewRate_pos (par : InventoryRates) (hpar : par.PosAssumptions) :
    0 < par.repairableNewRate := by
  rw [repairableNewRate_eq]
  exact mul_pos (mul_pos hpar.q_pos hpar.p_pos) hpar.Dp_pos

/-- Under `0 ≤ x 4 ≤ 1` and `PosAssumptions`, `R_2 = s r D_r ≤ D_r`. -/
theorem repairableRepRate_le_Dr (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hs0 : 0 ≤ x 4) (hs1 : x 4 ≤ 1) : par.repairableRepRate x ≤ par.Dr := by
  rw [repairableRepRate_apply]
  have hsr : x 4 * par.r ≤ 1 := by nlinarith [hpar.r_pos, hpar.r_le_one]
  nlinarith [hpar.Dr_pos]

/-- Under `PosAssumptions`, `0 < x 1`, `0 < x 2`, `0 ≤ x 4 ≤ 1`, and `0 < remanRateDenom x`, the
remanufacturing rate strictly exceeds the secondary return inflow rate (`R_2 < λ`). -/
theorem repairableRepRate_lt_remanRate (par : InventoryRates) {x : Fin 5 → ℝ}
    (hpar : par.PosAssumptions) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hs0 : 0 ≤ x 4) (hs1 : x 4 ≤ 1)
    (hden : 0 < par.remanRateDenom x) : par.repairableRepRate x < par.remanRate x :=
  lt_of_le_of_lt (par.repairableRepRate_le_Dr hpar hs0 hs1) (par.remanRate_gt_Dr hpar hx1 hx2 hden)

/-- Simplified rational form of `remanStockLHS x`, eliminating the nested `remanRate x`
denominator and displaying affine linearity in `x 4`. -/
theorem remanStockLHS_eq (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hden : 0 < par.remanRateDenom x) :
    par.remanStockLHS x =
      x 2 * x 1 * (1 - x 4 * par.r) +
        (2 * x 4 * par.r * par.Sr * par.Dr) / (par.hr * (x 2 ^ 2 * x 1)) := by
  have hDr : par.Dr ≠ 0 := hpar.Dr_pos.ne'
  have hhr : par.hr ≠ 0 := hpar.hr_pos.ne'
  have hdenNe : par.remanRateDenom x ≠ 0 := hden.ne'
  have hx1Ne : x 1 ≠ 0 := hx1.ne'
  have hx2Ne : x 2 ≠ 0 := hx2.ne'
  rw [remanStockLHS_apply, remanRate_apply]
  have h1 :
      (x 1 / (par.Dr / par.remanRateDenom x)) * (par.Dr / par.remanRateDenom x - par.Dr) *
          x 4 * par.r =
        x 1 * (1 - par.remanRateDenom x) * x 4 * par.r := by
    field_simp
  rw [h1, remanRateDenom_apply]
  field_simp
  ring

/-- Nonnegativity of `remanStockLHS x` for feasible decision parameters. -/
theorem remanStockLHS_nonneg (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hs0 : 0 ≤ x 4) (hs1 : x 4 ≤ 1)
    (hden : 0 < par.remanRateDenom x) : 0 ≤ par.remanStockLHS x := by
  rw [par.remanStockLHS_eq hpar hx1 hx2 hden]
  have hrpos := hpar.r_pos
  have hrle := hpar.r_le_one
  have hSr := hpar.Sr_pos
  have hDr := hpar.Dr_pos
  have hhr := hpar.hr_pos
  have h1sr : 0 ≤ 1 - x 4 * par.r := by nlinarith
  positivity

/-- Exact cancellation of the supply-depot holding cost `supplyDepotArea x * par.hp`: all lot-size
dependence cancels, leaving `S_p / n + S_r h_p / (m h_r)`. -/
theorem supplyDepotArea_mul_hp_eq (par : InventoryRates) {x : Fin 5 → ℝ}
    (hpar : par.PosAssumptions) (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hx3 : 0 < x 3)
    (hden : par.PosRateDenoms x) :
    par.supplyDepotArea x * par.hp = par.Sp / x 3 + par.Sr * par.hp / (x 2 * par.hr) := by
  have hDp : par.Dp ≠ 0 := hpar.Dp_pos.ne'
  have hDr : par.Dr ≠ 0 := hpar.Dr_pos.ne'
  have hhp : par.hp ≠ 0 := hpar.hp_pos.ne'
  have hhr : par.hr ≠ 0 := hpar.hr_pos.ne'
  have hx0Ne : x 0 ≠ 0 := hx0.ne'
  have hx1Ne : x 1 ≠ 0 := hx1.ne'
  have hx2Ne : x 2 ≠ 0 := hx2.ne'
  have hx3Ne : x 3 ≠ 0 := hx3.ne'
  have hpdenNe : par.prodRateDenom x ≠ 0 := hden.prodRateDenom_pos.ne'
  have hrdenNe : par.remanRateDenom x ≠ 0 := hden.remanRateDenom_pos.ne'
  rw [supplyDepotArea_apply, tp_apply, tr_apply, prodRate_apply, remanRate_apply]
  have h1 :
      (x 3 * x 0 / par.Dp * x 0 * (par.Dp / par.prodRateDenom x - par.Dp) /
            (2 * (par.Dp / par.prodRateDenom x)) +
          x 2 * x 1 / par.Dr * x 1 * (par.Dr / par.remanRateDenom x - par.Dr) /
            (2 * (par.Dr / par.remanRateDenom x))) * par.hp =
        (x 3 * x 0 ^ 2 * (1 - par.prodRateDenom x) / (2 * par.Dp) +
          x 2 * x 1 ^ 2 * (1 - par.remanRateDenom x) / (2 * par.Dr)) * par.hp := by
    field_simp
  rw [h1, prodRateDenom_apply, remanRateDenom_apply]
  field_simp
  ring

/-- Strict positivity of the supply-depot inventory area. -/
theorem supplyDepotArea_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (hx3 : 0 < x 3)
    (hden : par.PosRateDenoms x) : 0 < par.supplyDepotArea x := by
  have hmul : 0 < par.supplyDepotArea x * par.hp := by
    rw [par.supplyDepotArea_mul_hp_eq hpar hx0 hx1 hx2 hx3 hden]
    have hSp := hpar.Sp_pos
    have hSr := hpar.Sr_pos
    have hhp := hpar.hp_pos
    have hhr := hpar.hr_pos
    positivity
  exact pos_of_mul_pos_left hmul hpar.hp_pos.le

/-- Appendix geometric decomposition of the supply-depot area into `n` new-item triangles of base
`Q_p / D_p` and height `Q_p (P - D_p) / P` plus `m` repair-item triangles of base `Q_r / D_r` and
height `Q_r (λ - D_r) / λ`. -/
theorem supplyDepotArea_eq_triangles (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.supplyDepotArea x =
      x 3 * ((x 0 / par.Dp) * (x 0 * (par.prodRate x - par.Dp) / par.prodRate x) / 2) +
        x 2 * ((x 1 / par.Dr) * (x 1 * (par.remanRate x - par.Dr) / par.remanRate x) / 2) := by
  rw [supplyDepotArea_apply, tp_apply, tr_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Appendix expanded expression for the repair-depot area, decomposing it into the collection
triangle `Δ XYI`, `m` repair-depletion triangles `Δ YAB`, `m` post-repair accumulation triangles
`Δ BDC`, and `(m - 1)` residual-stock rectangles. -/
theorem repairDepotArea_eq_appendix (par : InventoryRates) (x : Fin 5 → ℝ) :
    par.repairDepotArea x =
      (1 / 2) * par.p * par.q * par.Dp * (par.tp x) ^ 2 +
        (x 2 / 2) * (x 1 / par.remanRate x) ^ 2 * (par.remanRate x - x 4 * par.r * par.Dr) +
        (1 / 2) * x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 +
        (1 - 1 / x 2) * par.tr x *
          (par.p * par.q * par.Dp * par.tp x -
            (x 1 / par.remanRate x) * (par.remanRate x - x 4 * par.r * par.Dr) -
            (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2) := by
  rw [repairDepotArea_apply, repairableNewRate_eq, repairableRepRate_apply]
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- When `m = 1` (`x 2 = 1`), the `(1 - 1 / x 2)` rectangle term in `repairDepotArea` vanishes. -/
theorem repairDepotArea_m_one (par : InventoryRates) {x : Fin 5 → ℝ} (hx2 : x 2 = 1) :
    par.repairDepotArea x =
      par.repairableNewRate * (par.tp x) ^ 2 / 2 +
        (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) / (2 * (par.remanRate x) ^ 2) +
        x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 := by
  rw [repairDepotArea_apply, hx2]
  norm_num

/-- Net-inventory lower bound at the start of the final remanufacturing cycle under continuous
feasibility: the residual repairable inventory height appearing in the `(1 - 1 / m)` term of
`repairDepotArea` is bounded below by `(m / 2) Q_r (1 - s r) ≥ 0`. -/
theorem netRepairInventory_ge (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx : x ∈ par.continuousFeasibleSet) :
    x 2 / 2 * x 1 * (1 - x 4 * par.r) ≤
      par.tp x * par.repairableNewRate -
        (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
        (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2 := by
  rw [mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, hCon⟩
  have hDp : par.Dp ≠ 0 := hpar.Dp_pos.ne'
  have hlam : par.remanRate x ≠ 0 := (par.remanRate_pos hpar hDen.remanRateDenom_pos).ne'
  have htpR1 : par.tp x * par.repairableNewRate = x 3 * par.p * par.q * x 0 := by
    rw [tp_apply, repairableNewRate_eq]
    field_simp
  have hR2id :
      (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) =
        x 1 * (1 - x 4 * par.r) +
          (x 1 / par.remanRate x) * (par.remanRate x - par.Dr) * x 4 * par.r := by
    rw [repairableRepRate_apply]
    field_simp
    ring
  rw [remanStockLHS_apply] at hCon
  rw [htpR1, hR2id]
  linarith

/-- Nonnegativity of the repair-depot inventory area on `continuousFeasibleSet`. -/
theorem repairDepotArea_nonneg (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx : x ∈ par.continuousFeasibleSet) : 0 ≤ par.repairDepotArea x := by
  have hnet := par.netRepairInventory_ge hpar hx
  rw [mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, _⟩
  have hR1 : 0 ≤ par.repairableNewRate := (par.repairableNewRate_pos hpar).le
  have htr : 0 ≤ par.tr x := (par.tr_pos hpar hCont.qr_pos hCont.m_pos).le
  have hlamDiff : 0 ≤ par.remanRate x - par.repairableRepRate x :=
    sub_nonneg.mpr
      (par.repairableRepRate_lt_remanRate hpar hCont.qr_pos hCont.m_pos hCont.s_nonneg
        hCont.s_le_one hDen.remanRateDenom_pos).le
  have hm : 1 ≤ x 2 := hCont.one_le_m
  have hm_coeff : 0 ≤ 1 - 1 / x 2 := by
    have : 1 / x 2 ≤ 1 := div_le_one_of_le₀ hm (by linarith)
    linarith
  have h1sr : 0 ≤ 1 - x 4 * par.r := by
    nlinarith [hCont.s_nonneg, hCont.s_le_one, hpar.r_pos, hpar.r_le_one]
  have hnet_nonneg : 0 ≤ x 2 / 2 * x 1 * (1 - x 4 * par.r) := by
    have hqr := hCont.qr_pos.le
    positivity
  have hrect_nonneg :
      0 ≤ (1 - 1 / x 2) * par.tr x *
        (par.tp x * par.repairableNewRate -
          (x 1 / par.remanRate x) * (par.remanRate x - par.repairableRepRate x) -
          (x 2 - 2) * x 1 * (1 - x 4 * par.r) / 2) :=
    mul_nonneg (mul_nonneg hm_coeff htr) (le_trans hnet_nonneg hnet)
  have ht1 : 0 ≤ par.repairableNewRate * (par.tp x) ^ 2 / 2 := by positivity
  have ht2 :
      0 ≤ x 2 * (x 1) ^ 2 * (par.remanRate x - par.repairableRepRate x) /
        (2 * (par.remanRate x) ^ 2) := by
    have hmpos := hCont.m_pos
    positivity
  have ht3 : 0 ≤ x 4 * par.r * x 1 * par.tr x * (1 - par.Dr / par.remanRate x) ^ 2 / 2 := by
    have hs0 := hCont.s_nonneg
    have hr := hpar.r_pos
    have hqr := hCont.qr_pos
    positivity
  rw [repairDepotArea_apply]
  linarith

/-- Strict positivity of the average total inventory cost `inventoryCost x` on
`continuousFeasibleSet`. -/
theorem inventoryCost_pos (par : InventoryRates) {x : Fin 5 → ℝ} (hpar : par.PosAssumptions)
    (hx : x ∈ par.continuousFeasibleSet) : 0 < par.inventoryCost x := by
  have hrep := par.repairDepotArea_nonneg hpar hx
  rw [mem_continuousFeasibleSet_iff] at hx
  rcases hx with ⟨hCont, hDen, _⟩
  have hsup :=
    par.supplyDepotArea_pos hpar hCont.qp_pos hCont.qr_pos hCont.m_pos hCont.n_pos hDen
  have hT := par.cycleLength_pos hpar hCont.qp_pos hCont.qr_pos hCont.m_pos hCont.n_pos
  have hnum :
      0 < x 2 * par.Sr + x 3 * par.Sp + par.supplyDepotArea x * par.hp +
        par.repairDepotArea x * par.hr := by
    have hm := hCont.m_pos
    have hn := hCont.n_pos
    have hSr := hpar.Sr_pos
    have hSp := hpar.Sp_pos
    have hhp := hpar.hp_pos
    have hhr := hpar.hr_pos
    positivity
  rw [inventoryCost_apply]
  exact div_pos hnum hT

/-! ### Continuity in Secondary Return Quality `s` -/

/-- Continuity of `s ↦ par.remanStockLHS (setQuality x s)` for any fixed `x`. -/
theorem continuous_remanStockLHS_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) :
    Continuous fun s ↦ par.remanStockLHS (setQuality x s) := by
  simp only [remanStockLHS_apply, remanRate_setQuality, setQuality_two, setQuality_one,
    setQuality_four]
  refine Continuous.add ?_ ?_
  · exact continuous_const.mul (continuous_const.sub (continuous_id.mul continuous_const))
  · exact (continuous_const.mul continuous_id).mul continuous_const

/-- Continuity of `s ↦ par.repairDepotArea (setQuality x s)` for any fixed `x`. -/
theorem continuous_repairDepotArea_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) :
    Continuous fun s ↦ par.repairDepotArea (setQuality x s) := by
  simp only [repairDepotArea_apply, tp_setQuality, tr_setQuality, remanRate_setQuality,
    repairableRepRate_apply, setQuality_one, setQuality_two, setQuality_four]
  refine Continuous.add (Continuous.add (Continuous.add continuous_const ?_) ?_) ?_
  · exact (continuous_const.mul
      (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const))).div_const
      _
  · exact (((continuous_id.mul continuous_const).mul continuous_const).mul
      continuous_const).mul continuous_const |>.div_const _
  · refine continuous_const.mul (Continuous.sub (Continuous.sub continuous_const ?_) ?_)
    · exact continuous_const.mul
        (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const))
    · exact (continuous_const.mul
        (continuous_const.sub (continuous_id.mul continuous_const))).div_const _

/-- Continuity of `s ↦ par.inventoryCost (setQuality x s)` for any fixed `x`. -/
theorem continuous_inventoryCost_setQuality (par : InventoryRates) (x : Fin 5 → ℝ) :
    Continuous fun s ↦ par.inventoryCost (setQuality x s) := by
  simp only [inventoryCost_apply, cycleLength_setQuality, supplyDepotArea_setQuality,
    setQuality_two, setQuality_three]
  exact (continuous_const.add
    ((par.continuous_repairDepotArea_setQuality x).mul continuous_const)).div_const _

end InventoryRates

/-! ### Example 4.1 Benchmark Configuration -/

/-- Benchmark single-objective inventory rate configuration from Example 4.1:
`D_p = 250`, `D_r = 250`, `p = 0.8`, `q = 0.9`, `r = 0.8`, `S_p = 2400`, `S_r = 1400`,
`h_p = 5`, `h_r = 2`. -/
noncomputable def example1Rates : InventoryRates where
  Dp := 250
  Dr := 250
  p := 4 / 5
  q := 9 / 10
  r := 4 / 5
  Sp := 2400
  Sr := 1400
  hp := 5
  hr := 2

/-- Definitional equality for `example1Rates`. -/
theorem example1Rates_def :
    example1Rates = ⟨250, 250, 4 / 5, 9 / 10, 4 / 5, 2400, 1400, 5, 2⟩ := by rfl

@[simp] theorem example1Rates_Dp : example1Rates.Dp = 250 := by rfl
@[simp] theorem example1Rates_Dr : example1Rates.Dr = 250 := by rfl
@[simp] theorem example1Rates_p : example1Rates.p = 4 / 5 := by rfl
@[simp] theorem example1Rates_q : example1Rates.q = 9 / 10 := by rfl
@[simp] theorem example1Rates_r : example1Rates.r = 4 / 5 := by rfl
@[simp] theorem example1Rates_Sp : example1Rates.Sp = 2400 := by rfl
@[simp] theorem example1Rates_Sr : example1Rates.Sr = 1400 := by rfl
@[simp] theorem example1Rates_hp : example1Rates.hp = 5 := by rfl
@[simp] theorem example1Rates_hr : example1Rates.hr = 2 := by rfl

/-- `example1Rates` satisfies all standing positivity assumptions. -/
theorem example1Rates_posAssumptions : example1Rates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, example1Rates_Dp, example1Rates_Dr,
    example1Rates_Sp, example1Rates_Sr, example1Rates_hp, example1Rates_hr,
    example1Rates_p, example1Rates_q, example1Rates_r]
  norm_num

/-- For `example1Rates`, the repaired-item return collection proportion satisfies `r < 1`. -/
theorem example1Rates_r_lt_one : example1Rates.r < 1 := by
  rw [example1Rates_r]
  norm_num

/-- Feasibility of `(Q_p, Q_r, m, n, s) = (911, 1525, 2, 1, 1)` in `example1Rates.feasibleSet`. -/
theorem example1_decisionVec_mem_feasibleSet :
    decisionVec 911 1525 2 1 1 ∈ example1Rates.feasibleSet := by
  rw [InventoryRates.mem_feasibleSet_iff]
  have hInt : IsIntegralDecision (decisionVec 911 1525 2 1 1) :=
    isIntegralDecision_decisionVec_iff.mpr (by norm_num)
  have hDen : example1Rates.PosRateDenoms (decisionVec 911 1525 2 1 1) := by
    simp only [InventoryRates.posRateDenoms_iff, InventoryRates.prodRateDenom_apply,
      InventoryRates.remanRateDenom_apply, decisionVec_zero, decisionVec_one, decisionVec_two,
      decisionVec_three, example1Rates_Sp, example1Rates_Dp, example1Rates_hp,
      example1Rates_Sr, example1Rates_Dr, example1Rates_hr]
    norm_num
  have hCon :
      example1Rates.remanStockLHS (decisionVec 911 1525 2 1 1) ≤
        decisionVec 911 1525 2 1 1 3 * example1Rates.p * example1Rates.q *
          decisionVec 911 1525 2 1 1 0 := by
    rw [example1Rates.remanStockLHS_eq example1Rates_posAssumptions
      (by simp only [decisionVec_one]; norm_num) (by simp only [decisionVec_two]; norm_num)
      hDen.remanRateDenom_pos]
    simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four, example1Rates_r, example1Rates_Sr, example1Rates_Dr,
      example1Rates_hr, example1Rates_p, example1Rates_q]
    norm_num
  exact ⟨hInt, hDen, hCon⟩

end Papers.arxiv_2509_19639
