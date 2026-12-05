module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.Scalarization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of Pareto-Optimal Solutions and Multiobjective Trade-Offs (`arXiv:2509.19639v2`)

Formalization of Theorem 6.1 (*Existence of Pareto Solutions*, lines 874–888) and the Section 6.1 /
Section 6.2 multiobjective benchmark analyses (, lines 736–788 and 826–871) of
Wadhawan and Rizvi, *Green Inventory Management: Leveraging Multiobjective Reverse Logistics*
(`arXiv:2509.19639v2`, `EPQ_V2_ArXiV.tex`):
- Attainment of Pareto-efficient solutions and nonemptiness of the Pareto front for the
  inventory-GHG bi-objective problem `\eqref{modelmop1}` under `InventoryRates.PosAssumptions` and
  `r < 1` (`InventoryRates.exists_isEfficient_ghgBiObj`,
  `InventoryRates.paretoFront_ghgBiObj_nonempty`).
- Attainment of Pareto-efficient solutions and nonemptiness of the Pareto front for the
  inventory-energy bi-objective problem `\eqref{modelmop2}` under `InventoryRates.PosAssumptions`
  and `EnvironmentalRates.PosEnergy` across the full range `0 < r ≤ 1`
  (`InventoryRates.exists_isEfficient_energyBiObj`,
  `InventoryRates.paretoFront_energyBiObj_nonempty`).
- Exact numerical bounds for Example 6.1 (`example2OptVec`), full feasibility of both the
  `[1000, 1500] × [500, 1000]` inventory-GHG grid and the `[1000, 1200] × [400, 700]`
  inventory-energy grid, optimality of `example2EnergyMinVec = (1000, 400, 1, 1, 1)` (`C ≈ 2617.78`,
  rounding to `$2,618`) for `energyCost` over the energy grid, strict bi-objective trade-offs for
  both `(C, G)` and `(C, E)`, and concrete Pareto-existence and `(-1000, -1000)` utopia-shifted
  scalarization witnesses.

## Main declarations

- `Papers.arxiv_2509_19639.InventoryRates.exists_isEfficient_ghgBiObj`,
  `Papers.arxiv_2509_19639.InventoryRates.paretoFront_ghgBiObj_nonempty`,
  `Papers.arxiv_2509_19639.InventoryRates.exists_isEfficient_energyBiObj`,
  `Papers.arxiv_2509_19639.InventoryRates.paretoFront_energyBiObj_nonempty`.
- `Papers.arxiv_2509_19639.example2OptVec`,
  `Papers.arxiv_2509_19639.example2_prodRate_bounds`,
  `Papers.arxiv_2509_19639.example2_remanRate_bounds`,
  `Papers.arxiv_2509_19639.example2_inventoryCost_bounds`,
  `Papers.arxiv_2509_19639.example2_ghgCost_bounds`,
  `Papers.arxiv_2509_19639.example2_ghgGrid_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.example2_ghg_tradeoff`.
- `Papers.arxiv_2509_19639.example2_energyGrid_mem_feasibleSet`,
  `Papers.arxiv_2509_19639.example2EnergyMinVec`,
  `Papers.arxiv_2509_19639.example2EnergyMinVec_inventoryCost_bounds`,
  `Papers.arxiv_2509_19639.example2EnergyMinVec_le_energyCost_on_grid`,
  `Papers.arxiv_2509_19639.example2_energy_tradeoff`,
  `Papers.arxiv_2509_19639.example2_exists_efficient_ghg`,
  `Papers.arxiv_2509_19639.example2_exists_efficient_energy`,
  `Papers.arxiv_2509_19639.example2_exists_fvcWeight_utopia_energy`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 6.1, Example 6.1 (, lines 736–788): `example2OptVec`,
    `example2_prodRate_bounds`, `example2_remanRate_bounds`, `example2_inventoryCost_bounds`,
    `example2_ghgCost_bounds`, `example2_ghgGrid_mem_feasibleSet`, `example2_ghg_tradeoff`.
  - Section 6.2 (lines 826–871): `example2_energyGrid_mem_feasibleSet`, `example2EnergyMinVec`,
    `example2EnergyMinVec_inventoryCost_bounds`, `example2EnergyMinVec_le_energyCost_on_grid`,
    `example2_energy_tradeoff`, `example2_exists_fvcWeight_utopia_energy`.
  - Section 6, Theorem 6.1 (*Existence of Pareto Solutions*, lines 874–888):
    `InventoryRates.exists_isEfficient_ghgBiObj`, `InventoryRates.paretoFront_ghgBiObj_nonempty`,
    `InventoryRates.exists_isEfficient_energyBiObj`,
    `InventoryRates.paretoFront_energyBiObj_nonempty`.

## Formalization Notes

- Theorem 6.1 (lines 874–888) requires `r < 1` for the inventory-GHG problem `\eqref{modelmop1}`
  (`InventoryRates.exists_isEfficient_ghgBiObj`), whereas `\eqref{modelmop2}` admits a
  Pareto-efficient solution across `0 < r ≤ 1` (`InventoryRates.exists_isEfficient_energyBiObj`);
  see `README.md#formalization-notes` and `ParetoCounterexamples.lean` for the `r = 1`
  empty-Pareto-set counterexample to `\eqref{modelmop1}`.
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Theorem 6.1: Existence of Pareto-Optimal Solutions -/

namespace InventoryRates

/-- Under `PosAssumptions` and `r < 1`, the bi-objective inventory-GHG problem `ghgBiObj par env`
on `par.feasibleSet` admits at least one Pareto-efficient solution. -/
theorem exists_isEfficient_ghgBiObj (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) :
    ∃ xStar ∈ par.feasibleSet,
      Multiobjective.IsEfficient par.feasibleSet (ghgBiObj par env) xStar := by
  obtain ⟨x₀, hx₀, hx₀Min⟩ := par.exists_isMinOn_inventoryCost hpar hr
  let Cmin : ℝ := par.inventoryCost x₀
  let S : Set (Fin 5 → ℝ) := {x ∈ par.feasibleSet | par.inventoryCost x ≤ Cmin}
  have hS_sub : S ⊆ par.feasibleSet := fun _ hx ↦ hx.1
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}.Finite := by
    refine (finite_intTuples_inventorySublevel par hpar hr Cmin).subset ?_
    rintro t ⟨s, hs⟩
    exact ⟨s, hs.1, hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S} := fun t ↦
    isClosed_feasibleSlice_le par t par.inventoryCost par.continuous_inventoryCost_setQuality Cmin
  obtain ⟨xStar, hxStar, hxStarMin⟩ := exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hS_ne hS_fin hS_closed (ghgCost par env) (continuous_ghgCost_setQuality par env)
  refine ⟨xStar, hxStar.1,
    Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxStar.1, fun y hy hle ↦ ?_⟩⟩
  have hyC : par.inventoryCost y ≤ par.inventoryCost xStar := by
    simpa only [ghgBiObj_zero] using hle 0
  have hyG : ghgCost par env y ≤ ghgCost par env xStar := by
    simpa only [ghgBiObj_one] using hle 1
  have hyS : y ∈ S := ⟨hy, hyC.trans hxStar.2⟩
  have hxStarC_le : Cmin ≤ par.inventoryCost y := hx₀Min hy
  have heqC : par.inventoryCost y = par.inventoryCost xStar :=
    le_antisymm hyC (hxStar.2.trans hxStarC_le)
  have heqG : ghgCost par env y = ghgCost par env xStar :=
    le_antisymm hyG (hxStarMin hyS)
  refine funext (Fin.forall_fin_two.mpr ?_)
  rw [ghgBiObj_zero, ghgBiObj_zero, ghgBiObj_one, ghgBiObj_one]
  exact ⟨heqC, heqG⟩

/-- Nonemptiness of the Pareto front for `ghgBiObj par env` on `par.feasibleSet` under
`PosAssumptions` and `r < 1`. -/
theorem paretoFront_ghgBiObj_nonempty (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hr : par.r < 1) :
    (Multiobjective.paretoFront par.feasibleSet (ghgBiObj par env)).Nonempty := by
  obtain ⟨xStar, _, hEff⟩ := par.exists_isEfficient_ghgBiObj env hpar hr
  exact ⟨ghgBiObj par env xStar, Multiobjective.mem_paretoFront_iff.mpr ⟨xStar, hEff, rfl⟩⟩

/-- Under `PosAssumptions` and `env.PosEnergy` (across the full range `0 < r ≤ 1`), the bi-objective
inventory-energy problem `energyBiObj par env` on `par.feasibleSet` admits at least one
Pareto-efficient solution. -/
theorem exists_isEfficient_energyBiObj (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) :
    ∃ xStar ∈ par.feasibleSet,
      Multiobjective.IsEfficient par.feasibleSet (energyBiObj par env) xStar := by
  obtain ⟨x₀, hx₀, hx₀Min⟩ := exists_isMinOn_energyCost par env hpar henv
  let Emin : ℝ := energyCost par env x₀
  let S : Set (Fin 5 → ℝ) := {x ∈ par.feasibleSet | energyCost par env x ≤ Emin}
  have hS_sub : S ⊆ par.feasibleSet := fun _ hx ↦ hx.1
  have hS_ne : S.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hS_fin :
      {t : ℕ × ℕ × ℕ × ℕ | ∃ s : ℝ, decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S}.Finite := by
    refine (finite_intTuples_energySublevel_feasibleSet par env hpar henv Emin).subset ?_
    rintro t ⟨s, hs⟩
    exact ⟨s, hs.1, hs.2⟩
  have hS_closed : ∀ t : ℕ × ℕ × ℕ × ℕ,
      IsClosed {s ∈ Set.Icc (0 : ℝ) 1 | decisionVec t.1 t.2.1 t.2.2.1 t.2.2.2 s ∈ S} := fun t ↦
    isClosed_feasibleSlice_le par t (energyCost par env) (continuous_energyCost_setQuality par env)
      Emin
  obtain ⟨xStar, hxStar, hxStarMin⟩ := exists_isMinOn_of_finite_intTuples_closed_slices par
    hS_sub hS_ne hS_fin hS_closed par.inventoryCost par.continuous_inventoryCost_setQuality
  refine ⟨xStar, hxStar.1,
    Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hxStar.1, fun y hy hle ↦ ?_⟩⟩
  have hyC : par.inventoryCost y ≤ par.inventoryCost xStar := by
    simpa only [energyBiObj_zero] using hle 0
  have hyE : energyCost par env y ≤ energyCost par env xStar := by
    simpa only [energyBiObj_one] using hle 1
  have hyS : y ∈ S := ⟨hy, hyE.trans hxStar.2⟩
  have hxStarE_le : Emin ≤ energyCost par env y := hx₀Min hy
  have heqE : energyCost par env y = energyCost par env xStar :=
    le_antisymm hyE (hxStar.2.trans hxStarE_le)
  have heqC : par.inventoryCost y = par.inventoryCost xStar :=
    le_antisymm hyC (hxStarMin hyS)
  refine funext (Fin.forall_fin_two.mpr ?_)
  rw [energyBiObj_zero, energyBiObj_zero, energyBiObj_one, energyBiObj_one]
  exact ⟨heqC, heqE⟩

/-- Nonemptiness of the Pareto front for `energyBiObj par env` on `par.feasibleSet` under
`PosAssumptions` and `env.PosEnergy` across the full range `0 < r ≤ 1`. -/
theorem paretoFront_energyBiObj_nonempty (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (henv : env.PosEnergy) :
    (Multiobjective.paretoFront par.feasibleSet (energyBiObj par env)).Nonempty := by
  obtain ⟨xStar, _, hEff⟩ := par.exists_isEfficient_energyBiObj env hpar henv
  exact ⟨energyBiObj par env xStar, Multiobjective.mem_paretoFront_iff.mpr ⟨xStar, hEff, rfl⟩⟩

end InventoryRates

/-! ### Example 6.1: GHG Grid, Energy Grid, and Bi-Objective Trade-Offs -/

/-- Extreme-inventory-cost benchmark decision vector `(Q_p, Q_r, m, n, s) = (1000, 566, 1, 1, 1)`
for `example2Rates` (lines 764 and 826 of `EPQ_V2_ArXiV.tex`). -/
def example2OptVec : Fin 5 → ℝ :=
  decisionVec 1000 566 1 1 1

/-- Definitional equality for `example2OptVec`. -/
theorem example2OptVec_def : example2OptVec = decisionVec 1000 566 1 1 1 := by rfl

private lemma example2_eval_inventoryCost {Qp Qr : ℕ}
    (hx : decisionVec Qp Qr 1 1 1 ∈ example2Rates.feasibleSet) :
    example2Rates.inventoryCost (decisionVec Qp Qr 1 1 1) =
      (1 * example2Rates.Sr + 1 * example2Rates.Sp +
        (example2Rates.Sp / 1 + example2Rates.Sr * example2Rates.hp / (1 * example2Rates.hr)) +
        (example2Rates.q * example2Rates.p * example2Rates.Dp *
            ((1 : ℝ) * Qp / example2Rates.Dp) ^ 2 / 2 +
          (Qr : ℝ) ^ 2 *
              (example2Rates.Dr /
                  (1 - 2 * example2Rates.Sr * example2Rates.Dr /
                    (example2Rates.hr * ((1 : ℝ) * Qr) ^ 2)) -
                1 * example2Rates.r * example2Rates.Dr) /
            (2 * (example2Rates.Dr /
                (1 - 2 * example2Rates.Sr * example2Rates.Dr /
                  (example2Rates.hr * ((1 : ℝ) * Qr) ^ 2))) ^ 2) +
          1 * example2Rates.r * Qr * ((1 : ℝ) * Qr / example2Rates.Dr) *
              (1 - example2Rates.Dr / (example2Rates.Dr /
                (1 - 2 * example2Rates.Sr * example2Rates.Dr /
                  (example2Rates.hr * ((1 : ℝ) * Qr) ^ 2)))) ^ 2 / 2) *
          example2Rates.hr) /
        ((1 : ℝ) * Qp / example2Rates.Dp + (1 : ℝ) * Qr / example2Rates.Dr) := by
  have hxc := example2Rates.feasibleSet_subset_continuousFeasibleSet hx
  rw [InventoryRates.mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, hDen, _⟩
  have hQpPos : (0 : ℝ) < Qp := by simpa only [decisionVec_zero] using hCont.qp_pos
  have hQrPos : (0 : ℝ) < Qr := by simpa only [decisionVec_one] using hCont.qr_pos
  rw [InventoryRates.inventoryCost_apply,
    example2Rates.supplyDepotArea_mul_hp_eq example2Rates_posAssumptions
      (by simpa only [decisionVec_zero] using hQpPos)
      (by simpa only [decisionVec_one] using hQrPos)
      (by norm_num : (0 : ℝ) < decisionVec Qp Qr 1 1 1 2)
      (by norm_num : (0 : ℝ) < decisionVec Qp Qr 1 1 1 3) hDen,
    example2Rates.repairDepotArea_m_one (by norm_num : decisionVec Qp Qr 1 1 1 2 = 1),
    InventoryRates.cycleLength_apply, InventoryRates.tp_apply, InventoryRates.tr_apply,
    InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply,
    InventoryRates.repairableNewRate_eq, InventoryRates.repairableRepRate_apply]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    decisionVec_four, Nat.cast_one]

/-- At `example2OptVec`, `example2Rates.prodRate` (`≈ 1006.71`) lies in `(1006, 1007)`. -/
theorem example2_prodRate_bounds :
    1006 < example2Rates.prodRate example2OptVec ∧
      example2Rates.prodRate example2OptVec < 1007 := by
  rw [example2OptVec_def, InventoryRates.prodRate_apply, InventoryRates.prodRateDenom_apply]
  simp only [decisionVec_zero, decisionVec_three, example2Rates_Dp, example2Rates_Sp,
    example2Rates_hp]
  norm_num

/-- At `example2OptVec`, `example2Rates.remanRate` (`≈ 424.9857`) lies in `(424, 425)`. -/
theorem example2_remanRate_bounds :
    424 < example2Rates.remanRate example2OptVec ∧
      example2Rates.remanRate example2OptVec < 425 := by
  rw [example2OptVec_def, InventoryRates.remanRate_apply, InventoryRates.remanRateDenom_apply]
  simp only [decisionVec_one, decisionVec_two, example2Rates_Dr, example2Rates_Sr,
    example2Rates_hr]
  norm_num

/-- At `example2OptVec`, `example2Rates.inventoryCost` (`≈ 2543.1306`) lies in `(2543.13, 2543.14)`,
matching `$2,543.13` (line 764) and `2,543` (line 826). -/
theorem example2_inventoryCost_bounds :
    2543.13 < example2Rates.inventoryCost example2OptVec ∧
      example2Rates.inventoryCost example2OptVec < 2543.14 := by
  rw [example2OptVec_def, example2_eval_inventoryCost example2_decisionVec_mem_feasibleSet]
  simp only [example2Rates_Dp, example2Rates_Dr, example2Rates_p, example2Rates_q,
    example2Rates_r, example2Rates_Sp, example2Rates_Sr, example2Rates_hp, example2Rates_hr]
  norm_num

/-- Production and remanufacturing GHG cost `(G_p + G_r) * C_{GHG} ≈ 6826.477` at
`example2OptVec` lies in `(6826.47, 6826.48)` under `example2EnvRates`. -/
theorem example2_ghgCost_bounds :
    6826.47 < ghgCost example2Rates example2EnvRates example2OptVec ∧
      ghgCost example2Rates example2EnvRates example2OptVec < 6826.48 := by
  rw [example2OptVec_def, ghgCost_apply, prodGHG_apply, remanGHG_apply, transportGHG_eq,
    InventoryRates.prodRate_apply, InventoryRates.remanRate_apply,
    InventoryRates.prodRateDenom_apply, InventoryRates.remanRateDenom_apply]
  simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
    example2Rates_Dp, example2Rates_Dr, example2Rates_Sp, example2Rates_Sr,
    example2Rates_hp, example2Rates_hr, example2EnvRates_ap, example2EnvRates_ar,
    example2EnvRates_bp, example2EnvRates_br, example2EnvRates_cp, example2EnvRates_cr,
    example2EnvRates_tc, example2EnvRates_gt, example2EnvRates_et, example2EnvRates_cGHG]
  norm_num

private lemma example2_box_mem_feasibleSet {Qp Qr : ℕ} (hQp : 1000 ≤ Qp)
    (hQr_lo : 400 ≤ Qr) (hQr_hi : Qr ≤ 1000) :
    decisionVec Qp Qr 1 1 1 ∈ example2Rates.feasibleSet := by
  rw [InventoryRates.mem_feasibleSet_iff]
  have hQpPos : 1 ≤ Qp := by omega
  have hQrPos : 1 ≤ Qr := by omega
  have hInt : IsIntegralDecision (decisionVec Qp Qr 1 1 1) :=
    isIntegralDecision_decisionVec_iff.mpr ⟨hQpPos, hQrPos, le_rfl, le_rfl, zero_le_one, le_rfl⟩
  have hQpR : (1000 : ℝ) ≤ Qp := by exact_mod_cast hQp
  have hQrR_lo : (400 : ℝ) ≤ Qr := by exact_mod_cast hQr_lo
  have hQrR_hi : (Qr : ℝ) ≤ 1000 := by exact_mod_cast hQr_hi
  have hpden : 0 < example2Rates.prodRateDenom (decisionVec Qp Qr 1 1 1) := by
    rw [InventoryRates.prodRateDenom_apply, decisionVec_three, decisionVec_zero,
      example2Rates_Sp, example2Rates_Dp, example2Rates_hp]
    have hsq : (15000000 : ℝ) ≤ 15 * ((1 : ℝ) * Qp) ^ 2 := by nlinarith
    have hfrac : 2 * 50 * 1000 / (15 * ((1 : ℝ) * Qp) ^ 2) ≤ 1 / 150 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    norm_num at hfrac ⊢
    linarith
  have hrden : 0 < example2Rates.remanRateDenom (decisionVec Qp Qr 1 1 1) := by
    rw [InventoryRates.remanRateDenom_apply, decisionVec_two, decisionVec_one,
      example2Rates_Sr, example2Rates_Dr, example2Rates_hr]
    have hsq : (2400000 : ℝ) ≤ 15 * ((1 : ℝ) * Qr) ^ 2 := by nlinarith
    have hfrac : 2 * 40 * 422 / (15 * ((1 : ℝ) * Qr) ^ 2) ≤ 33760 / 2400000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    norm_num at hfrac ⊢
    linarith
  have hCon :
      example2Rates.remanStockLHS (decisionVec Qp Qr 1 1 1) ≤
        decisionVec Qp Qr 1 1 1 3 * example2Rates.p * example2Rates.q *
          decisionVec Qp Qr 1 1 1 0 := by
    rw [example2Rates.remanStockLHS_eq example2Rates_posAssumptions
      (by simpa only [decisionVec_one] using (by positivity : (0 : ℝ) < Qr))
      (by norm_num : (0 : ℝ) < decisionVec Qp Qr 1 1 1 2) hrden]
    simp only [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three,
      decisionVec_four, Nat.cast_one, one_mul, mul_one, one_pow, example2Rates_r,
      example2Rates_Sr, example2Rates_Dr, example2Rates_hr, example2Rates_p, example2Rates_q]
    have htail : 2 * 1 * (7 / 10 : ℝ) * 40 * 422 / (15 * (Qr : ℝ)) ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hrhs : (540 : ℝ) ≤ 3 / 5 * (9 / 10) * (Qp : ℝ) := by linarith
    linarith
  exact ⟨hInt, (example2Rates.posRateDenoms_iff _).mpr ⟨hpden, hrden⟩, hCon⟩

/-- Every integer grid point `(Q_p, Q_r, 1, 1, 1)` in the Section 6.1 brute-force range
`1000 ≤ Q_p ≤ 1500` and `500 ≤ Q_r ≤ 1000` (`251,001` points, line 785) belongs to
`example2Rates.feasibleSet`. -/
theorem example2_ghgGrid_mem_feasibleSet {Qp Qr : ℕ} (hQp1 : 1000 ≤ Qp) (_hQp2 : Qp ≤ 1500)
    (hQr1 : 500 ≤ Qr) (hQr2 : Qr ≤ 1000) :
    decisionVec Qp Qr 1 1 1 ∈ example2Rates.feasibleSet :=
  example2_box_mem_feasibleSet hQp1 (by omega) hQr2

/-- Explicit inventory-vs-GHG trade-off on `example2Rates`: increasing `Q_p` from `1000` to `1001`
at `(Q_r, m, n, s) = (566, 1, 1, 1)` strictly increases `inventoryCost` while strictly reducing
`ghgCost`. -/
theorem example2_ghg_tradeoff :
    decisionVec 1001 566 1 1 1 ∈ example2Rates.feasibleSet ∧
      example2Rates.inventoryCost example2OptVec <
        example2Rates.inventoryCost (decisionVec 1001 566 1 1 1) ∧
      ghgCost example2Rates example2EnvRates (decisionVec 1001 566 1 1 1) <
        ghgCost example2Rates example2EnvRates example2OptVec := by
  have hfeas : decisionVec 1001 566 1 1 1 ∈ example2Rates.feasibleSet :=
    example2_ghgGrid_mem_feasibleSet (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc_lt :
      example2Rates.inventoryCost example2OptVec <
        example2Rates.inventoryCost (decisionVec 1001 566 1 1 1) := by
    have h1 := example2_inventoryCost_bounds.2
    have h2 : 2545 < example2Rates.inventoryCost (decisionVec 1001 566 1 1 1) := by
      rw [example2_eval_inventoryCost hfeas]
      simp only [example2Rates_Dp, example2Rates_Dr, example2Rates_p, example2Rates_q,
        example2Rates_r, example2Rates_Sp, example2Rates_Sr, example2Rates_hp,
        example2Rates_hr]
      norm_num
    linarith
  have hg_lt :
      ghgCost example2Rates example2EnvRates (decisionVec 1001 566 1 1 1) <
        ghgCost example2Rates example2EnvRates example2OptVec := by
    have hanti := strictAntiOn_prodGHG_qp example2Rates example2EnvRates
      example2Rates_posAssumptions.Dp_pos example2Rates_posAssumptions.Sp_pos
      example2Rates_posAssumptions.hp_pos example2EnvRates_posGHG.ap_pos
      example2EnvRates_bp_le (Qr := 566) (m := 1) (n := 1) (s := 1) one_pos
    have hD1000 : (1000 : ℝ) ∈
        {Qp : ℝ | 0 < Qp ∧ 0 < 1 - 2 * example2Rates.Sp * example2Rates.Dp /
          (example2Rates.hp * (1 * Qp) ^ 2)} := by
      simp only [Set.mem_ofPred_eq, example2Rates_Sp, example2Rates_Dp, example2Rates_hp]
      norm_num
    have hD1001 : (1001 : ℝ) ∈
        {Qp : ℝ | 0 < Qp ∧ 0 < 1 - 2 * example2Rates.Sp * example2Rates.Dp /
          (example2Rates.hp * (1 * Qp) ^ 2)} := by
      simp only [Set.mem_ofPred_eq, example2Rates_Sp, example2Rates_Dp, example2Rates_hp]
      norm_num
    have hgp : prodGHG example2Rates example2EnvRates ![1001, 566, 1, 1, 1] <
        prodGHG example2Rates example2EnvRates ![1000, 566, 1, 1, 1] :=
      hanti hD1000 hD1001 (by norm_num)
    have hvec1000 : (![(1000 : ℝ), 566, 1, 1, 1] : Fin 5 → ℝ) = example2OptVec := by
      ext i
      fin_cases i <;> simp [example2OptVec_def]
    have hvec1001 : (![(1001 : ℝ), 566, 1, 1, 1] : Fin 5 → ℝ) = decisionVec 1001 566 1 1 1 := by
      ext i
      fin_cases i <;> simp
    rw [hvec1000, hvec1001] at hgp
    have hrem : remanGHG example2Rates example2EnvRates (decisionVec 1001 566 1 1 1) =
        remanGHG example2Rates example2EnvRates example2OptVec := by
      simp only [remanGHG_apply, InventoryRates.remanRate_apply,
        InventoryRates.remanRateDenom_apply, example2OptVec_def, decisionVec_one, decisionVec_two]
    rw [ghgCost_apply, ghgCost_apply, hrem]
    exact mul_lt_mul_of_pos_right (by linarith) example2EnvRates_posGHG.cGHG_pos
  exact ⟨hfeas, hc_lt, hg_lt⟩

/-- Every integer grid point `(Q_p, Q_r, 1, 1, 1)` in the Section 6.2 brute-force range
`1000 ≤ Q_p ≤ 1200` and `400 ≤ Q_r ≤ 700` (line 870 of `EPQ_V2_ArXiV.tex`) belongs to
`example2Rates.feasibleSet`. -/
theorem example2_energyGrid_mem_feasibleSet {Qp Qr : ℕ} (hQp1 : 1000 ≤ Qp) (_hQp2 : Qp ≤ 1200)
    (hQr1 : 400 ≤ Qr) (hQr2 : Qr ≤ 700) :
    decisionVec Qp Qr 1 1 1 ∈ example2Rates.feasibleSet :=
  example2_box_mem_feasibleSet hQp1 hQr1 (by omega)

/-- Minimum-energy grid corner `(Q_p, Q_r, m, n, s) = (1000, 400, 1, 1, 1)` for Section 6.2
(lines 826 and 870 of `EPQ_V2_ArXiV.tex`). -/
def example2EnergyMinVec : Fin 5 → ℝ :=
  decisionVec 1000 400 1 1 1

/-- Definitional equality for `example2EnergyMinVec`. -/
theorem example2EnergyMinVec_def : example2EnergyMinVec = decisionVec 1000 400 1 1 1 := by rfl

/-- Feasibility of `example2EnergyMinVec` in `example2Rates.feasibleSet`. -/
theorem example2EnergyMinVec_mem_feasibleSet :
    example2EnergyMinVec ∈ example2Rates.feasibleSet :=
  example2_energyGrid_mem_feasibleSet le_rfl (by norm_num) le_rfl (by norm_num)

/-- At `example2EnergyMinVec`, `example2Rates.inventoryCost` (`≈ 2617.776`) lies in
`(2617.77, 2617.78)`, matching the rounded inventory cost `2,618` reported on line 826 of
`EPQ_V2_ArXiV.tex` at the energy-minimizing solution. -/
theorem example2EnergyMinVec_inventoryCost_bounds :
    2617.77 < example2Rates.inventoryCost example2EnergyMinVec ∧
      example2Rates.inventoryCost example2EnergyMinVec < 2617.78 := by
  rw [example2EnergyMinVec_def,
    example2_eval_inventoryCost example2EnergyMinVec_mem_feasibleSet]
  simp only [example2Rates_Dp, example2Rates_Dr, example2Rates_p, example2Rates_q,
    example2Rates_r, example2Rates_Sp, example2Rates_Sr, example2Rates_hp, example2Rates_hr]
  norm_num

/-- For every `env : EnvironmentalRates` satisfying `env.PosEnergy`, `example2EnergyMinVec`
minimizes `energyCost example2Rates env` over all `(Q_p, Q_r, 1, 1, 1)` with `1000 ≤ Q_p` and
`400 ≤ Q_r` (and in particular over the entire `[1000, 1200] × [400, 700]` energy grid). -/
theorem example2EnergyMinVec_le_energyCost_on_grid (env : EnvironmentalRates)
    (henv : env.PosEnergy) {Qp Qr : ℕ} (hQp : 1000 ≤ Qp) (hQr : 400 ≤ Qr) :
    energyCost example2Rates env example2EnergyMinVec ≤
      energyCost example2Rates env (decisionVec Qp Qr 1 1 1) := by
  have hQp_mono := (strictMonoOn_prodEnergy_qp example2Rates env
    example2Rates_posAssumptions.Dp_pos example2Rates_posAssumptions.Sp_pos.le
    example2Rates_posAssumptions.hp_pos henv.Kp_nonneg henv.Wp_nonneg henv.Kp_add_Wp_pos
    (Qr := 400) (m := 1) (n := 1) (s := 1) one_pos).monotoneOn
  have hQr_mono := (strictMonoOn_remanEnergy_qr example2Rates env
    example2Rates_posAssumptions.Dr_pos example2Rates_posAssumptions.Sr_pos.le
    example2Rates_posAssumptions.hr_pos henv.Kr_nonneg henv.Wr_nonneg henv.Kr_add_Wr_pos
    (Qp := Qp) (m := 1) (n := 1) (s := 1) one_pos).monotoneOn
  have hQpR : (1000 : ℝ) ≤ Qp := by exact_mod_cast hQp
  have hQrR : (400 : ℝ) ≤ Qr := by exact_mod_cast hQr
  have hep : prodEnergy example2Rates env ![1000, 400, 1, 1, 1] ≤
      prodEnergy example2Rates env ![(Qp : ℝ), 400, 1, 1, 1] :=
    hQp_mono (by norm_num : (0 : ℝ) < 1000) (by linarith : (0 : ℝ) < Qp) hQpR
  have her : remanEnergy example2Rates env ![(Qp : ℝ), 400, 1, 1, 1] ≤
      remanEnergy example2Rates env ![(Qp : ℝ), (Qr : ℝ), 1, 1, 1] :=
    hQr_mono (by norm_num : (0 : ℝ) < 400) (by linarith : (0 : ℝ) < Qr) hQrR
  have hv_min : (![(1000 : ℝ), 400, 1, 1, 1] : Fin 5 → ℝ) = example2EnergyMinVec := by
    ext i; fin_cases i <;> simp [example2EnergyMinVec_def]
  have hv_gen : (![(Qp : ℝ), (Qr : ℝ), 1, 1, 1] : Fin 5 → ℝ) = decisionVec Qp Qr 1 1 1 := by
    ext i; fin_cases i <;> simp
  have hep_eq : prodEnergy example2Rates env ![(Qp : ℝ), 400, 1, 1, 1] =
      prodEnergy example2Rates env (decisionVec Qp Qr 1 1 1) := by
    simp only [prodEnergy_apply, InventoryRates.prodRateDenom_apply, decisionVec_zero,
      decisionVec_three, Nat.cast_one]
    rfl
  have her_eq : remanEnergy example2Rates env example2EnergyMinVec =
      remanEnergy example2Rates env ![(Qp : ℝ), 400, 1, 1, 1] := by
    simp only [example2EnergyMinVec_def, remanEnergy_apply, InventoryRates.remanRateDenom_apply,
      decisionVec_one, decisionVec_two, Nat.cast_one, Nat.cast_ofNat]
    rfl
  rw [hv_min] at hep
  rw [hv_gen] at her
  rw [energyCost_apply, energyCost_apply]
  exact mul_le_mul_of_nonneg_right (by linarith [hep, her, hep_eq, her_eq]) henv.cENG_pos.le

/-- Strict bi-objective inventory-vs-energy trade-off on `example2Rates` (Section 6.2, line 826):
for every `env : EnvironmentalRates` satisfying `env.PosEnergy`, `example2OptVec` achieves strictly
lower `inventoryCost` than `example2EnergyMinVec` (`2543.13 < 2617.78`), while
`example2EnergyMinVec` achieves strictly lower `energyCost` than `example2OptVec`. -/
theorem example2_energy_tradeoff (env : EnvironmentalRates) (henv : env.PosEnergy) :
    example2Rates.inventoryCost example2OptVec <
        example2Rates.inventoryCost example2EnergyMinVec ∧
      energyCost example2Rates env example2EnergyMinVec <
        energyCost example2Rates env example2OptVec := by
  have hc_lt :
      example2Rates.inventoryCost example2OptVec <
        example2Rates.inventoryCost example2EnergyMinVec := by
    linarith [example2_inventoryCost_bounds.2, example2EnergyMinVec_inventoryCost_bounds.1]
  have he_lt :
      energyCost example2Rates env example2EnergyMinVec <
        energyCost example2Rates env example2OptVec := by
    have hmono := strictMonoOn_remanEnergy_qr example2Rates env
      example2Rates_posAssumptions.Dr_pos example2Rates_posAssumptions.Sr_pos.le
      example2Rates_posAssumptions.hr_pos henv.Kr_nonneg henv.Wr_nonneg henv.Kr_add_Wr_pos
      (Qp := 1000) (m := 1) (n := 1) (s := 1) one_pos
    have her : remanEnergy example2Rates env ![1000, 400, 1, 1, 1] <
        remanEnergy example2Rates env ![1000, 566, 1, 1, 1] :=
      hmono (by norm_num : (0 : ℝ) < 400) (by norm_num : (0 : ℝ) < 566) (by norm_num)
    have hv400 : (![(1000 : ℝ), 400, 1, 1, 1] : Fin 5 → ℝ) = example2EnergyMinVec := by
      ext i; fin_cases i <;> simp [example2EnergyMinVec_def]
    have hv566 : (![(1000 : ℝ), 566, 1, 1, 1] : Fin 5 → ℝ) = example2OptVec := by
      ext i; fin_cases i <;> simp [example2OptVec_def]
    rw [hv400, hv566] at her
    have hep : prodEnergy example2Rates env example2EnergyMinVec =
        prodEnergy example2Rates env example2OptVec := by
      simp only [example2EnergyMinVec_def, example2OptVec_def, prodEnergy_apply,
        InventoryRates.prodRateDenom_apply, decisionVec_zero, decisionVec_three]
    rw [energyCost_apply, energyCost_apply, hep]
    exact mul_lt_mul_of_pos_right (by linarith) henv.cENG_pos
  exact ⟨hc_lt, he_lt⟩

/-- Concrete non-vacuous Pareto-existence instantiation for `ghgBiObj` on `example2Rates` and
`example2EnvRates`. -/
theorem example2_exists_efficient_ghg :
    ∃ xStar ∈ example2Rates.feasibleSet,
      Multiobjective.IsEfficient example2Rates.feasibleSet
        (ghgBiObj example2Rates example2EnvRates) xStar :=
  example2Rates.exists_isEfficient_ghgBiObj example2EnvRates
    example2Rates_posAssumptions example2Rates_r_lt_one

/-- Concrete non-vacuous Pareto-existence instantiation for `energyBiObj` on `example2Rates` and
`example2EnvRates`. -/
theorem example2_exists_efficient_energy :
    ∃ xStar ∈ example2Rates.feasibleSet,
      Multiobjective.IsEfficient example2Rates.feasibleSet
        (energyBiObj example2Rates example2EnvRates) xStar :=
  example2Rates.exists_isEfficient_energyBiObj example2EnvRates
    example2Rates_posAssumptions example2EnvRates_posEnergy

/-- Concrete instantiation of utopia-shifted feasible-value-constraint scalarization on
`example2Rates` and `example2EnvRates` with the utopia vector `z = (-1000, -1000)` specified on
line 826 of `EPQ_V2_ArXiV.tex`. -/
theorem example2_exists_fvcWeight_utopia_energy :
    ∃ xStar ∈ example2Rates.feasibleSet,
      Multiobjective.IsEfficient example2Rates.feasibleSet
        (energyBiObj example2Rates example2EnvRates) xStar ∧
      let J' : (Fin 5 → ℝ) → Fin 2 → ℝ :=
        fun x i ↦ energyBiObj example2Rates example2EnvRates x i - (![(-1000 : ℝ), -1000] i)
      ∃ w ∈ fvcWeightSet, w 0 * J' xStar 0 = w 1 * J' xStar 1 ∧
        xStar ∈ fvcConstraintSet1 example2Rates.feasibleSet J' w xStar ∧
        IsMinOn (fun x ↦ w 0 * J' x 0)
          (fvcConstraintSet1 example2Rates.feasibleSet J' w xStar) xStar ∧
        xStar ∈ fvcConstraintSet2 example2Rates.feasibleSet J' w xStar ∧
        IsMinOn (fun x ↦ w 1 * J' x 1)
          (fvcConstraintSet2 example2Rates.feasibleSet J' w xStar) xStar := by
  obtain ⟨xStar, hxStar, hEff⟩ := example2_exists_efficient_energy
  have hxc := example2Rates.feasibleSet_subset_continuousFeasibleSet hxStar
  have hC : 0 < example2Rates.inventoryCost xStar :=
    example2Rates.inventoryCost_pos example2Rates_posAssumptions hxc
  have hE : 0 < energyCost example2Rates example2EnvRates xStar :=
    energyCost_pos example2Rates example2EnvRates example2Rates_posAssumptions
      example2EnvRates_posEnergy hxc
  refine ⟨xStar, hxStar, hEff, exists_fvcWeight_shifted_of_isEfficient hEff ?_ ?_⟩
  · simp only [Matrix.cons_val_zero, energyBiObj_zero]; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, energyBiObj_one]; linarith

end Papers.arxiv_2509_19639
