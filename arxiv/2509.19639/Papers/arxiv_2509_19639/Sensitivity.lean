module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Feasibility

import Mathlib.Tactic.Linarith

/-!
# Single-Objective Numerical Evaluation and Sensitivity Analysis (`arXiv:2509.19639v2`)

Formalization of Section 4.3, Example 4.1 and Section 4.4
of Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`, lines 436–480):
- Numerical rate and cost bounds at `example1OptVec = (911, 1525, 2, 1, 1)` (`C ≈ 1237.2126`,
  matching the reported `1237.2`) and existence of a global minimizer on
  `example1Rates.feasibleSet`.
- Setup and holding cost sensitivity configurations `sensLowRates` (`S_p = 2000, h_p = 3`,
  `C ≈ 1138.64`), `sensHighRates` (`S_p = 2800, h_p = 3`, `C ≈ 1243.52`), and `sensRemanLowRates`
  (`S_r = 1000, h_r = 1`, `C ≈ 871.51`), together with strict cost ordering comparisons.

## Main declarations

- `Papers.arxiv_2509_19639.example1OptVec`,
  `Papers.arxiv_2509_19639.example1_prodRate_bounds`,
  `Papers.arxiv_2509_19639.example1_remanRate_bounds`,
  `Papers.arxiv_2509_19639.example1_inventoryCost_bounds`,
  `Papers.arxiv_2509_19639.example1_exists_isMinOn_inventoryCost`.
- `Papers.arxiv_2509_19639.sensLowRates`,
  `Papers.arxiv_2509_19639.sensLowVec`,
  `Papers.arxiv_2509_19639.sensLowVec_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.sensLow_inventoryCost_bounds`.
- `Papers.arxiv_2509_19639.sensHighRates`,
  `Papers.arxiv_2509_19639.sensHighVec`,
  `Papers.arxiv_2509_19639.sensHighVec_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.sensHigh_inventoryCost_bounds`,
  `Papers.arxiv_2509_19639.sensLow_inventoryCost_lt_sensHigh`.
- `Papers.arxiv_2509_19639.sensRemanLowRates`,
  `Papers.arxiv_2509_19639.sensRemanLowVec`,
  `Papers.arxiv_2509_19639.sensRemanLowVec_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.sensRemanLow_inventoryCost_bounds`,
  `Papers.arxiv_2509_19639.sensRemanLow_inventoryCost_lt_example1`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 4.3, Example 4.1 (, lines 436–443): `example1OptVec`,
    `example1_prodRate_bounds`, `example1_remanRate_bounds`, `example1_inventoryCost_bounds`,
    `example1_exists_isMinOn_inventoryCost`.
  - Section 4.4, Sensitivity Analysis (, lines 468–480): `sensLowRates`,
    `sensLow_inventoryCost_bounds`, `sensHighRates`, `sensHigh_inventoryCost_bounds`,
    `sensLow_inventoryCost_lt_sensHigh`, `sensRemanLowRates`, `sensRemanLow_inventoryCost_bounds`,
    `sensRemanLow_inventoryCost_lt_example1`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Section 4.3: Example 4.1 Numerical Evaluation -/

/-- Benchmark optimal decision vector `(Q_p, Q_r, m, n, s) = (911, 1525, 2, 1, 1)` for
`example1Rates`. -/
def example1OptVec : Fin 5 → ℝ :=
  decisionVec 911 1525 2 1 1

/-- Definitional equality for `example1OptVec`. -/
theorem example1OptVec_def : example1OptVec = decisionVec 911 1525 2 1 1 := by rfl

/-- At `example1OptVec`, `example1Rates.prodRate` (`≈ 351.7085`) lies in `(351.7, 351.8)`. -/
theorem example1_prodRate_bounds :
    351.7 < example1Rates.prodRate example1OptVec ∧
      example1Rates.prodRate example1OptVec < 351.8 := by
  rw [example1OptVec_def, InventoryRates.prodRate_apply, InventoryRates.prodRateDenom_apply]
  simp only [decisionVec_zero, decisionVec_three, example1Rates_Dp, example1Rates_Sp,
    example1Rates_hp]
  norm_num

/-- At `example1OptVec`, `example1Rates.remanRate` (`≈ 259.7738`) lies in `(259.7, 259.8)`. -/
theorem example1_remanRate_bounds :
    259.7 < example1Rates.remanRate example1OptVec ∧
      example1Rates.remanRate example1OptVec < 259.8 := by
  rw [example1OptVec_def, InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply]
  simp only [decisionVec_one, decisionVec_two, example1Rates_Dr, example1Rates_Sr,
    example1Rates_hr]
  norm_num

/-- At `example1OptVec`, `example1Rates.inventoryCost` (`≈ 1237.2126`) lies in
`(1237.21, 1237.22)`. -/
theorem example1_inventoryCost_bounds :
    1237.21 < example1Rates.inventoryCost example1OptVec ∧
      example1Rates.inventoryCost example1OptVec < 1237.22 := by
  rw [example1OptVec_def, inventoryCost_eq_of_mem example1Rates example1Rates_posAssumptions
    example1_decisionVec_mem_feasibleSet]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, example1Rates_Dp, example1Rates_Dr, example1Rates_p, example1Rates_q,
    example1Rates_r, example1Rates_Sp, example1Rates_Sr, example1Rates_hp, example1Rates_hr]
  norm_num

/-- Attainment of a global minimizer of `inventoryCost` on `example1Rates.feasibleSet`. -/
theorem example1_exists_isMinOn_inventoryCost :
    ∃ xStar ∈ example1Rates.feasibleSet,
      IsMinOn example1Rates.inventoryCost example1Rates.feasibleSet xStar :=
  example1Rates.exists_isMinOn_inventoryCost example1Rates_posAssumptions example1Rates_r_lt_one

/-! ### Section 4.4: Setup and Holding Cost Sensitivity -/

/-- Low-setup sensitivity configuration (`S_p = 2000`, `h_p = 3`, otherwise `example1Rates`). -/
noncomputable def sensLowRates : InventoryRates where
  Dp := example1Rates.Dp
  Dr := example1Rates.Dr
  p := example1Rates.p
  q := example1Rates.q
  r := example1Rates.r
  Sp := 2000
  Sr := example1Rates.Sr
  hp := 3
  hr := example1Rates.hr

/-- Definitional equality for `sensLowRates`. -/
theorem sensLowRates_def :
    sensLowRates = { example1Rates with Sp := 2000, hp := 3 } := by rfl

@[simp] theorem sensLowRates_Dp : sensLowRates.Dp = 250 := example1Rates_Dp
@[simp] theorem sensLowRates_Dr : sensLowRates.Dr = 250 := example1Rates_Dr
@[simp] theorem sensLowRates_p : sensLowRates.p = 4 / 5 := example1Rates_p
@[simp] theorem sensLowRates_q : sensLowRates.q = 9 / 10 := example1Rates_q
@[simp] theorem sensLowRates_r : sensLowRates.r = 4 / 5 := example1Rates_r
@[simp] theorem sensLowRates_Sp : sensLowRates.Sp = 2000 := by rfl
@[simp] theorem sensLowRates_Sr : sensLowRates.Sr = 1400 := example1Rates_Sr
@[simp] theorem sensLowRates_hp : sensLowRates.hp = 3 := by rfl
@[simp] theorem sensLowRates_hr : sensLowRates.hr = 2 := example1Rates_hr

/-- `sensLowRates` satisfies all standing positivity assumptions. -/
theorem sensLowRates_posAssumptions : sensLowRates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, sensLowRates_Dp, sensLowRates_Dr,
    sensLowRates_Sp, sensLowRates_Sr, sensLowRates_hp, sensLowRates_hr, sensLowRates_p,
    sensLowRates_q, sensLowRates_r]
  norm_num

/-- In `sensLowRates`, the repaired-item return collection proportion satisfies `r < 1`. -/
theorem sensLowRates_r_lt_one : sensLowRates.r < 1 := by
  rw [sensLowRates_r]; norm_num

/-- Sensitivity decision vector `(Q_p, Q_r, m, n, s) = (850, 1405, 2, 1, 1)` for `sensLowRates`. -/
def sensLowVec : Fin 5 → ℝ :=
  decisionVec 850 1405 2 1 1

/-- Definitional equality for `sensLowVec`. -/
theorem sensLowVec_def : sensLowVec = decisionVec 850 1405 2 1 1 := by rfl

/-- Feasibility of `sensLowVec` in `sensLowRates.feasibleSet`. -/
theorem sensLowVec_mem_feasibleSet : sensLowVec ∈ sensLowRates.feasibleSet := by
  rw [sensLowVec_def]
  refine decisionVec_mem_feasibleSet_of_bounds sensLowRates sensLowRates_posAssumptions
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ <;>
    simp only [sensLowRates_Dp, sensLowRates_Dr, sensLowRates_p, sensLowRates_q,
      sensLowRates_r, sensLowRates_Sp, sensLowRates_Sr, sensLowRates_hp, sensLowRates_hr] <;>
    norm_num

/-- Low-setup sensitivity inventory cost `C ≈ 1138.6393` lies in `(1138.6, 1138.7)`. -/
theorem sensLow_inventoryCost_bounds :
    1138.6 < sensLowRates.inventoryCost sensLowVec ∧
      sensLowRates.inventoryCost sensLowVec < 1138.7 := by
  rw [sensLowVec_def, inventoryCost_eq_of_mem sensLowRates sensLowRates_posAssumptions
    (sensLowVec_def ▸ sensLowVec_mem_feasibleSet)]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, sensLowRates_Dp, sensLowRates_Dr, sensLowRates_p, sensLowRates_q,
    sensLowRates_r, sensLowRates_Sp, sensLowRates_Sr, sensLowRates_hp, sensLowRates_hr]
  norm_num

/-- High-setup sensitivity configuration (`S_p = 2800`, `h_p = 3`, otherwise `example1Rates`). -/
noncomputable def sensHighRates : InventoryRates where
  Dp := example1Rates.Dp
  Dr := example1Rates.Dr
  p := example1Rates.p
  q := example1Rates.q
  r := example1Rates.r
  Sp := 2800
  Sr := example1Rates.Sr
  hp := 3
  hr := example1Rates.hr

/-- Definitional equality for `sensHighRates`. -/
theorem sensHighRates_def :
    sensHighRates = { example1Rates with Sp := 2800, hp := 3 } := by rfl

@[simp] theorem sensHighRates_Dp : sensHighRates.Dp = 250 := example1Rates_Dp
@[simp] theorem sensHighRates_Dr : sensHighRates.Dr = 250 := example1Rates_Dr
@[simp] theorem sensHighRates_p : sensHighRates.p = 4 / 5 := example1Rates_p
@[simp] theorem sensHighRates_q : sensHighRates.q = 9 / 10 := example1Rates_q
@[simp] theorem sensHighRates_r : sensHighRates.r = 4 / 5 := example1Rates_r
@[simp] theorem sensHighRates_Sp : sensHighRates.Sp = 2800 := by rfl
@[simp] theorem sensHighRates_Sr : sensHighRates.Sr = 1400 := example1Rates_Sr
@[simp] theorem sensHighRates_hp : sensHighRates.hp = 3 := by rfl
@[simp] theorem sensHighRates_hr : sensHighRates.hr = 2 := example1Rates_hr

/-- `sensHighRates` satisfies all standing positivity assumptions. -/
theorem sensHighRates_posAssumptions : sensHighRates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, sensHighRates_Dp, sensHighRates_Dr,
    sensHighRates_Sp, sensHighRates_Sr, sensHighRates_hp, sensHighRates_hr, sensHighRates_p,
    sensHighRates_q, sensHighRates_r]
  norm_num

/-- In `sensHighRates`, the repaired-item return collection proportion satisfies `r < 1`. -/
theorem sensHighRates_r_lt_one : sensHighRates.r < 1 := by
  rw [sensHighRates_r]; norm_num

/-- Sensitivity decision vector `(Q_p, Q_r, m, n, s) = (911, 1525, 2, 1, 1)` for
`sensHighRates`. -/
def sensHighVec : Fin 5 → ℝ :=
  decisionVec 911 1525 2 1 1

/-- Definitional equality for `sensHighVec`. -/
theorem sensHighVec_def : sensHighVec = decisionVec 911 1525 2 1 1 := by rfl

/-- Feasibility of `sensHighVec` in `sensHighRates.feasibleSet`. -/
theorem sensHighVec_mem_feasibleSet : sensHighVec ∈ sensHighRates.feasibleSet := by
  rw [sensHighVec_def]
  refine decisionVec_mem_feasibleSet_of_bounds sensHighRates sensHighRates_posAssumptions
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ <;>
    simp only [sensHighRates_Dp, sensHighRates_Dr, sensHighRates_p, sensHighRates_q,
      sensHighRates_r, sensHighRates_Sp, sensHighRates_Sr, sensHighRates_hp,
      sensHighRates_hr] <;>
    norm_num

/-- High-setup sensitivity inventory cost `C ≈ 1243.5241` lies in `(1243.5, 1243.6)`. -/
theorem sensHigh_inventoryCost_bounds :
    1243.5 < sensHighRates.inventoryCost sensHighVec ∧
      sensHighRates.inventoryCost sensHighVec < 1243.6 := by
  rw [sensHighVec_def, inventoryCost_eq_of_mem sensHighRates sensHighRates_posAssumptions
    (sensHighVec_def ▸ sensHighVec_mem_feasibleSet)]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, sensHighRates_Dp, sensHighRates_Dr, sensHighRates_p, sensHighRates_q,
    sensHighRates_r, sensHighRates_Sp, sensHighRates_Sr, sensHighRates_hp, sensHighRates_hr]
  norm_num

/-- Increasing manufacturing setup cost `S_p` from `2000` (`sensLowRates`) to `2800`
(`sensHighRates`) at `h_p = 3` increases the benchmark inventory cost (`1138.64 < 1243.52`). -/
theorem sensLow_inventoryCost_lt_sensHigh :
    sensLowRates.inventoryCost sensLowVec < sensHighRates.inventoryCost sensHighVec := by
  linarith [sensLow_inventoryCost_bounds.2, sensHigh_inventoryCost_bounds.1]

/-- Low repair-depot setup and holding sensitivity configuration (`S_r = 1000`, `h_r = 1`,
otherwise `example1Rates`). -/
noncomputable def sensRemanLowRates : InventoryRates where
  Dp := example1Rates.Dp
  Dr := example1Rates.Dr
  p := example1Rates.p
  q := example1Rates.q
  r := example1Rates.r
  Sp := example1Rates.Sp
  Sr := 1000
  hp := example1Rates.hp
  hr := 1

/-- Definitional equality for `sensRemanLowRates`. -/
theorem sensRemanLowRates_def :
    sensRemanLowRates = { example1Rates with Sr := 1000, hr := 1 } := by rfl

@[simp] theorem sensRemanLowRates_Dp : sensRemanLowRates.Dp = 250 := example1Rates_Dp
@[simp] theorem sensRemanLowRates_Dr : sensRemanLowRates.Dr = 250 := example1Rates_Dr
@[simp] theorem sensRemanLowRates_p : sensRemanLowRates.p = 4 / 5 := example1Rates_p
@[simp] theorem sensRemanLowRates_q : sensRemanLowRates.q = 9 / 10 := example1Rates_q
@[simp] theorem sensRemanLowRates_r : sensRemanLowRates.r = 4 / 5 := example1Rates_r
@[simp] theorem sensRemanLowRates_Sp : sensRemanLowRates.Sp = 2400 := example1Rates_Sp
@[simp] theorem sensRemanLowRates_Sr : sensRemanLowRates.Sr = 1000 := by rfl
@[simp] theorem sensRemanLowRates_hp : sensRemanLowRates.hp = 5 := example1Rates_hp
@[simp] theorem sensRemanLowRates_hr : sensRemanLowRates.hr = 1 := by rfl

/-- `sensRemanLowRates` satisfies all standing positivity assumptions. -/
theorem sensRemanLowRates_posAssumptions : sensRemanLowRates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, sensRemanLowRates_Dp, sensRemanLowRates_Dr,
    sensRemanLowRates_Sp, sensRemanLowRates_Sr, sensRemanLowRates_hp, sensRemanLowRates_hr,
    sensRemanLowRates_p, sensRemanLowRates_q, sensRemanLowRates_r]
  norm_num

/-- In `sensRemanLowRates`, the repaired-item return collection proportion satisfies `r < 1`. -/
theorem sensRemanLowRates_r_lt_one : sensRemanLowRates.r < 1 := by
  rw [sensRemanLowRates_r]; norm_num

/-- Feasible low-remanufacturing-cost decision vector `(Q_p, Q_r, m, n, s) = (1300, 2200, 2, 1, 1)`
for `sensRemanLowRates`. -/
def sensRemanLowVec : Fin 5 → ℝ :=
  decisionVec 1300 2200 2 1 1

/-- Definitional equality for `sensRemanLowVec`. -/
theorem sensRemanLowVec_def : sensRemanLowVec = decisionVec 1300 2200 2 1 1 := by rfl

/-- Feasibility of `sensRemanLowVec` in `sensRemanLowRates.feasibleSet`. -/
theorem sensRemanLowVec_mem_feasibleSet : sensRemanLowVec ∈ sensRemanLowRates.feasibleSet := by
  rw [sensRemanLowVec_def]
  refine decisionVec_mem_feasibleSet_of_bounds sensRemanLowRates sensRemanLowRates_posAssumptions
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ <;>
    simp only [sensRemanLowRates_Dp, sensRemanLowRates_Dr, sensRemanLowRates_p,
      sensRemanLowRates_q, sensRemanLowRates_r, sensRemanLowRates_Sp, sensRemanLowRates_Sr,
      sensRemanLowRates_hp, sensRemanLowRates_hr] <;>
    norm_num

/-- Inventory cost `C ≈ 871.5088` at `sensRemanLowVec` lies in `(871.5, 871.6)`. -/
theorem sensRemanLow_inventoryCost_bounds :
    871.5 < sensRemanLowRates.inventoryCost sensRemanLowVec ∧
      sensRemanLowRates.inventoryCost sensRemanLowVec < 871.6 := by
  rw [sensRemanLowVec_def, inventoryCost_eq_of_mem sensRemanLowRates
    sensRemanLowRates_posAssumptions (sensRemanLowVec_def ▸ sensRemanLowVec_mem_feasibleSet)]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, sensRemanLowRates_Dp, sensRemanLowRates_Dr, sensRemanLowRates_p,
    sensRemanLowRates_q, sensRemanLowRates_r, sensRemanLowRates_Sp, sensRemanLowRates_Sr,
    sensRemanLowRates_hp, sensRemanLowRates_hr]
  norm_num

/-- Reducing `(S_r, h_r)` from `(1400, 2)` to `(1000, 1)` strictly lowers the achievable inventory
cost below `example1Rates.inventoryCost example1OptVec`. -/
theorem sensRemanLow_inventoryCost_lt_example1 :
    sensRemanLowRates.inventoryCost sensRemanLowVec <
      example1Rates.inventoryCost example1OptVec := by
  linarith [sensRemanLow_inventoryCost_bounds.2, example1_inventoryCost_bounds.1]

end Papers.arxiv_2509_19639
