module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Green
   Inventory Management: Leveraging Multiobjective Reverse Logistics", arXiv:2509.19639v2,
   https://arxiv.org/abs/2509.19639v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2509_19639.CostCounterexamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Emission Monotonicity and Boundary `r = 1` Pareto Counterexamples (`arXiv:2509.19639v2`)

Formal Lean 4 counterexamples on genuine `InventoryRates` and `EnvironmentalRates` configurations
satisfying all standing assumptions of Wadhawan and Rizvi, *Green Inventory Management: Leveraging
Multiobjective Reverse Logistics* (`arXiv:2509.19639v2`,
`EPQ_V2_ArXiV.tex`), corresponding to the Section 5.1 and Section 6
entries in `README.md#formalization-notes`:

1. **Section 5.1, Proposition 5.1 (lines 606–642)**: Without `b_p ≤ 2 a_p D_p`, convexity `a_p > 0`
   does not make `G_p(Q_p, n)` eventually decreasing in `Q_p`: on `prop2CounterRates :=
   { example2Rates with Dp := 10 }` and `example2EnvRates`, both `prodGHG` and total `ghgCost` are
   strictly increasing for all `Q_p ≥ 12` (and across feasible integer vectors for arbitrarily large
   `Q_p`).
2. **Section 6, Theorem 6.1 (lines 874–888)**: At `r = 1`, the bi-objective inventory-GHG problem
   `\eqref{modelmop1}` has an empty weak Pareto set and empty Pareto set whenever
   `b_p ≤ 2 a_p D_p` and `b_r ≤ 2 a_r D_r`
   (`InventoryRates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one`,
   `InventoryRates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one`), instantiated on
   `example2R1Rates := { example2Rates with r := 1 }` and `example2EnvRates`.

## Main declarations

- `Papers.arxiv_2509_19639.prop2CounterRates`,
  `Papers.arxiv_2509_19639.prop2CounterRates_posAssumptions`,
  `Papers.arxiv_2509_19639.prop2Counter_bp_gt`,
  `Papers.arxiv_2509_19639.prop2Counter_strictMonoOn_prodGHG`,
  `Papers.arxiv_2509_19639.prop2Counter_strictMonoOn_ghgCost`,
  `Papers.arxiv_2509_19639.prop2Counter_disproves_proposition2`.
- `Papers.arxiv_2509_19639.InventoryRates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one`,
  `Papers.arxiv_2509_19639.InventoryRates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one`,
  `Papers.arxiv_2509_19639.example2R1Rates`,
  `Papers.arxiv_2509_19639.example2R1Rates_posAssumptions`,
  `Papers.arxiv_2509_19639.example2R1Rates_feasibleSet_nonempty`,
  `Papers.arxiv_2509_19639.example2R1Rates_weakParetoSet_empty`,
  `Papers.arxiv_2509_19639.example2R1Rates_paretoSet_empty`.

## Source correspondence

- `EPQ_V2_ArXiV.tex` (`arXiv:2509.19639v2`):
  - Section 5.1, Proposition 5.1 (lines 606–642):
    `prop2Counter_strictMonoOn_prodGHG`, `prop2Counter_strictMonoOn_ghgCost`,
    `prop2Counter_disproves_proposition2`.
  - Section 6, Theorem 6.1 (lines 874–888):
    `InventoryRates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one`,
    `InventoryRates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one`,
    `example2R1Rates_weakParetoSet_empty`, `example2R1Rates_paretoSet_empty`.

## Formalization Notes

See `README.md#formalization-notes` (Items 3–4).
-/

public section

namespace Papers.arxiv_2509_19639

/-! ### Section 5.1: Emission Monotonicity Counterexample Without `b_p ≤ 2 a_p D_p` -/

/-- Inventory rate configuration `{ example2Rates with Dp := 10 }`, for which
`2 a_p D_p = 0.06 < 0.12 = b_p` under `example2EnvRates`. -/
noncomputable def prop2CounterRates : InventoryRates where
  Dp := 10
  Dr := example2Rates.Dr
  p := example2Rates.p
  q := example2Rates.q
  r := example2Rates.r
  Sp := example2Rates.Sp
  Sr := example2Rates.Sr
  hp := example2Rates.hp
  hr := example2Rates.hr

/-- Definitional equality for `prop2CounterRates`. -/
theorem prop2CounterRates_def :
    prop2CounterRates = { example2Rates with Dp := 10 } := by rfl

@[simp] theorem prop2CounterRates_Dp : prop2CounterRates.Dp = 10 := by rfl
@[simp] theorem prop2CounterRates_Dr : prop2CounterRates.Dr = 422 := example2Rates_Dr
@[simp] theorem prop2CounterRates_p : prop2CounterRates.p = 3 / 5 := example2Rates_p
@[simp] theorem prop2CounterRates_q : prop2CounterRates.q = 9 / 10 := example2Rates_q
@[simp] theorem prop2CounterRates_r : prop2CounterRates.r = 7 / 10 := example2Rates_r
@[simp] theorem prop2CounterRates_Sp : prop2CounterRates.Sp = 50 := example2Rates_Sp
@[simp] theorem prop2CounterRates_Sr : prop2CounterRates.Sr = 40 := example2Rates_Sr
@[simp] theorem prop2CounterRates_hp : prop2CounterRates.hp = 15 := example2Rates_hp
@[simp] theorem prop2CounterRates_hr : prop2CounterRates.hr = 15 := example2Rates_hr

/-- `prop2CounterRates` satisfies all standing positivity assumptions. -/
theorem prop2CounterRates_posAssumptions : prop2CounterRates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, prop2CounterRates_Dp, prop2CounterRates_Dr,
    prop2CounterRates_Sp, prop2CounterRates_Sr, prop2CounterRates_hp, prop2CounterRates_hr,
    prop2CounterRates_p, prop2CounterRates_q, prop2CounterRates_r]
  norm_num

/-- `prop2CounterRates` and `example2EnvRates` satisfy `2 a_p D_p < b_p` (`0.06 < 0.12`). -/
theorem prop2Counter_bp_gt :
    2 * example2EnvRates.ap * prop2CounterRates.Dp < example2EnvRates.bp := by
  simp only [example2EnvRates_ap, prop2CounterRates_Dp, example2EnvRates_bp]
  norm_num

private lemma prop2Counter_prodRateFun_lt_twenty {Qp : ℝ} (hQp : 12 ≤ Qp) :
    0 < 1 - 2 * prop2CounterRates.Sp * prop2CounterRates.Dp /
        (prop2CounterRates.hp * (1 * Qp) ^ 2) ∧
      prodRateFun prop2CounterRates.Dp prop2CounterRates.Sp prop2CounterRates.hp 1 Qp < 20 := by
  simp only [prop2CounterRates_Dp, prop2CounterRates_Sp, prop2CounterRates_hp, prodRateFun_apply]
  have hsq : (144 : ℝ) ≤ (1 * Qp) ^ 2 := by nlinarith
  have hfrac : 2 * 50 * 10 / (15 * (1 * Qp) ^ 2) ≤ 1000 / 2160 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hden : 29 / 54 ≤ 1 - 2 * 50 * 10 / (15 * (1 * Qp) ^ 2) := by norm_num at hfrac ⊢; linarith
  have hden_pos : 0 < 1 - 2 * 50 * 10 / (15 * (1 * Qp) ^ 2) := by linarith
  refine ⟨hden_pos, ?_⟩
  rw [div_lt_iff₀ hden_pos]
  linarith

/-- Under `prop2CounterRates` and `example2EnvRates`, `Qp ↦ prodGHG` is strictly increasing on
`{Qp : ℝ | 12 ≤ Qp}`. -/
theorem prop2Counter_strictMonoOn_prodGHG :
    StrictMonoOn (fun Qp ↦ prodGHG prop2CounterRates example2EnvRates ![Qp, 566, 1, 1, 1])
      {Qp : ℝ | 12 ≤ Qp} := by
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  change 12 ≤ Q₁ at hQ₁
  change 12 ≤ Q₂ at hQ₂
  obtain ⟨hden₁, hP₁_lt⟩ := prop2Counter_prodRateFun_lt_twenty hQ₁
  obtain ⟨hden₂, hP₂_lt⟩ := prop2Counter_prodRateFun_lt_twenty hQ₂
  have hanti := strictAntiOn_prodRateFun prop2CounterRates_posAssumptions.Dp_pos
    prop2CounterRates_posAssumptions.Sp_pos prop2CounterRates_posAssumptions.hp_pos one_pos
  have hP_anti :
      prodRateFun prop2CounterRates.Dp prop2CounterRates.Sp prop2CounterRates.hp 1 Q₂ <
        prodRateFun prop2CounterRates.Dp prop2CounterRates.Sp prop2CounterRates.hp 1 Q₁ :=
    hanti ⟨by linarith, hden₁⟩ ⟨by linarith, hden₂⟩ hlt
  dsimp only
  rw [prodGHG_apply, prodGHG_apply, prodRate_update_zero, prodRate_update_zero]
  set P₁ := prodRateFun prop2CounterRates.Dp prop2CounterRates.Sp prop2CounterRates.hp 1 Q₁
  set P₂ := prodRateFun prop2CounterRates.Dp prop2CounterRates.Sp prop2CounterRates.hp 1 Q₂
  have hdiff :
      (example2EnvRates.ap * P₂ ^ 2 - example2EnvRates.bp * P₂ + example2EnvRates.cp) -
        (example2EnvRates.ap * P₁ ^ 2 - example2EnvRates.bp * P₁ + example2EnvRates.cp) =
      (P₁ - P₂) * (example2EnvRates.bp - example2EnvRates.ap * (P₁ + P₂)) := by
    ring
  have hpos1 : 0 < P₁ - P₂ := sub_pos.mpr hP_anti
  have hpos2 : 0 < example2EnvRates.bp - example2EnvRates.ap * (P₁ + P₂) := by
    rw [example2EnvRates_bp, example2EnvRates_ap]
    nlinarith
  linarith [mul_pos hpos1 hpos2]

/-- Total `ghgCost` is also strictly increasing on `{Qp : ℝ | 12 ≤ Qp}` under `prop2CounterRates`
and `example2EnvRates`. -/
theorem prop2Counter_strictMonoOn_ghgCost :
    StrictMonoOn (fun Qp ↦ ghgCost prop2CounterRates example2EnvRates ![Qp, 566, 1, 1, 1])
      {Qp : ℝ | 12 ≤ Qp} := by
  intro Q₁ hQ₁ Q₂ hQ₂ hlt
  have hgp := prop2Counter_strictMonoOn_prodGHG hQ₁ hQ₂ hlt
  dsimp only at hgp ⊢
  have hrem :
      remanGHG prop2CounterRates example2EnvRates ![Q₁, 566, 1, 1, 1] =
        remanGHG prop2CounterRates example2EnvRates ![Q₂, 566, 1, 1, 1] := by
    simp only [remanGHG_apply, InventoryRates.remanRate_apply,
      InventoryRates.remanRateDenom_apply]
    rfl
  rw [ghgCost_apply, ghgCost_apply, hrem]
  exact mul_lt_mul_of_pos_right (by linarith) example2EnvRates_posGHG.cGHG_pos

/-- Although `prop2CounterRates` and `example2EnvRates` satisfy `a_p > 0` (`PosGHG`) and
`PosAssumptions`, for every threshold `Q₀` there exist feasible integer decision vectors
`decisionVec Q₁ 566 1 1 1` and `decisionVec Q₂ 566 1 1 1` with `Q₀ ≤ Q₁ < Q₂` along which
`prodGHG` strictly increases. -/
theorem prop2Counter_disproves_proposition2 (Q₀ : ℝ) :
    ∃ Q₁ Q₂ : ℕ, Q₀ ≤ Q₁ ∧ Q₁ < Q₂ ∧
      decisionVec Q₁ 566 1 1 1 ∈ prop2CounterRates.feasibleSet ∧
      decisionVec Q₂ 566 1 1 1 ∈ prop2CounterRates.feasibleSet ∧
      prodGHG prop2CounterRates example2EnvRates (decisionVec Q₁ 566 1 1 1) <
        prodGHG prop2CounterRates example2EnvRates (decisionVec Q₂ 566 1 1 1) := by
  obtain ⟨Q₁, hQ₁_gt⟩ := exists_nat_gt (max (360 : ℝ) Q₀)
  let Q₂ : ℕ := Q₁ + 1
  have hQ₁_360 : (360 : ℝ) ≤ Q₁ := le_trans (le_max_left _ _) hQ₁_gt.le
  have hQ₁_Q₀ : Q₀ ≤ Q₁ := le_trans (le_max_right _ _) hQ₁_gt.le
  have hfeas : ∀ Q : ℕ, (360 : ℝ) ≤ Q →
      decisionVec Q 566 1 1 1 ∈ prop2CounterRates.feasibleSet := by
    intro Q hQR
    have hQ12 : (12 : ℝ) ≤ Q := by linarith
    have hpden := (prop2Counter_prodRateFun_lt_twenty hQ12).1
    refine decisionVec_mem_feasibleSet_r1 prop2CounterRates prop2CounterRates_posAssumptions
      (by exact_mod_cast (by linarith : (1 : ℝ) ≤ Q)) (by norm_num) ?_ ?_ ?_
    · simpa only [one_mul] using hpden
    · simp only [prop2CounterRates_Sr, prop2CounterRates_Dr, prop2CounterRates_hr]
      norm_num
    · simp only [prop2CounterRates_r, prop2CounterRates_Sr, prop2CounterRates_Dr,
        prop2CounterRates_hr, prop2CounterRates_p, prop2CounterRates_q]
      norm_num
      linarith
  have hf1 := hfeas Q₁ hQ₁_360
  have hf2 := hfeas Q₂ (by push_cast [Q₂]; linarith)
  have hmono := prop2Counter_strictMonoOn_prodGHG
    (by change (12 : ℝ) ≤ Q₁; linarith) (by change (12 : ℝ) ≤ Q₂; push_cast [Q₂]; linarith)
    (by push_cast [Q₂]; linarith : (Q₁ : ℝ) < Q₂)
  dsimp only at hmono
  have hv : ∀ Q : ℕ, (![(Q : ℝ), 566, 1, 1, 1] : Fin 5 → ℝ) = decisionVec Q 566 1 1 1 := by
    intro Q; ext i; fin_cases i <;>
      simp [decisionVec_zero, decisionVec_one, decisionVec_two, decisionVec_three, decisionVec_four]
  rw [hv Q₁, hv Q₂] at hmono
  exact ⟨Q₁, Q₂, hQ₁_Q₀, Nat.lt_succ_self Q₁, hf1, hf2, hmono⟩

/-! ### Section 6, Theorem 6.1: Empty Pareto Set at `r = 1` for the Inventory-GHG Model -/

namespace InventoryRates

/-- Whenever `par.PosAssumptions`, `par.r = 1`, `env.PosGHG`, `b_p ≤ 2 a_p D_p`, and
`b_r ≤ 2 a_r D_r`, every feasible point `x ∈ par.feasibleSet` is strongly dominated in `(C, G)` by
a feasible point `decisionVec Qp Qr 1 1 1`, so `weakParetoSet par.feasibleSet (ghgBiObj par env)`
is empty. -/
theorem weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one (par : InventoryRates)
    (env : EnvironmentalRates) (hpar : par.PosAssumptions) (hr : par.r = 1) (henv : env.PosGHG)
    (hbp : env.bp ≤ 2 * env.ap * par.Dp) (hbr : env.br ≤ 2 * env.ar * par.Dr) :
    Multiobjective.weakParetoSet par.feasibleSet (ghgBiObj par env) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hxW
  have hx : x ∈ par.feasibleSet := hxW.mem
  have hxc := par.feasibleSet_subset_continuousFeasibleSet hx
  have hCx_pos : 0 < par.inventoryCost x := par.inventoryCost_pos hpar hxc
  rw [mem_continuousFeasibleSet_iff] at hxc
  rcases hxc with ⟨hCont, hDen, _⟩
  have hDp := hpar.Dp_pos
  have hDr := hpar.Dr_pos
  have hSp := hpar.Sp_pos
  have hSr := hpar.Sr_pos
  have hhp := hpar.hp_pos
  have hhr := hpar.hr_pos
  have hpq : 0 < par.p * par.q := mul_pos hpar.p_pos hpar.q_pos
  obtain ⟨Qp, hQp_gt⟩ := exists_nat_gt
    (max (max (1 : ℝ) (x 3 * x 0))
      (max (2 * par.Sp * par.Dp / par.hp) (2 * par.Sr * par.Dr / (par.hr * par.p * par.q))))
  have hQp1 : 1 ≤ Qp := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hQp_gt).le
  have hQp_nx : x 3 * x 0 < Qp :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hQp_gt
  have hQp_rate : 2 * par.Sp * par.Dp / par.hp < Qp :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQp_gt
  have hQp_con : 2 * par.Sr * par.Dr / (par.hr * par.p * par.q) < Qp :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQp_gt
  let numUpper : ℝ :=
    par.Sr + par.Sp + (par.Sp + par.Sr * par.hp / par.hr) +
      (par.q * par.p * par.Dp * ((Qp : ℝ) / par.Dp) ^ 2 / 2 + par.Sr / par.hr +
        2 * par.Sr ^ 2 * par.Dr / par.hr ^ 2) * par.hr
  obtain ⟨Qr, hQr_gt⟩ := exists_nat_gt
    (max (max (1 : ℝ) (x 2 * x 1))
      (max (2 * par.Sr * par.Dr / par.hr) (numUpper * par.Dr / par.inventoryCost x)))
  have hQr1 : 1 ≤ Qr := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hQr_gt).le
  have hQr_mx : x 2 * x 1 < Qr :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hQr_gt
  have hQr_rate : 2 * par.Sr * par.Dr / par.hr < Qr :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQr_gt
  have hQr_cost : numUpper * par.Dr / par.inventoryCost x < Qr :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQr_gt
  have hpden : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * ((Qp : ℝ)) ^ 2) := by
    have hQp_sq : (Qp : ℝ) ≤ (Qp : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ Qp by exact_mod_cast hQp1]
    have h1 : 2 * par.Sp * par.Dp < par.hp * (Qp : ℝ) ^ 2 := by
      have h' : 2 * par.Sp * par.Dp / par.hp < (Qp : ℝ) ^ 2 := lt_of_lt_of_le hQp_rate hQp_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhp).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hp * (Qp : ℝ) ^ 2)).mpr h1]
  have hrden : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * ((Qr : ℝ)) ^ 2) := by
    have hQr_sq : (Qr : ℝ) ≤ (Qr : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ Qr by exact_mod_cast hQr1]
    have h1 : 2 * par.Sr * par.Dr < par.hr * (Qr : ℝ) ^ 2 := by
      have h' : 2 * par.Sr * par.Dr / par.hr < (Qr : ℝ) ^ 2 := lt_of_lt_of_le hQr_rate hQr_sq
      simpa only [mul_comm] using (div_lt_iff₀ hhr).mp h'
    linarith [(div_lt_one (by positivity : 0 < par.hr * (Qr : ℝ) ^ 2)).mpr h1]
  have hcon : (Qr : ℝ) * (1 - 1 * par.r) +
      2 * 1 * par.r * par.Sr * par.Dr / (par.hr * (1 ^ 2 * (Qr : ℝ))) ≤
      (1 : ℝ) * par.p * par.q * (Qp : ℝ) := by
    rw [hr]
    have hQr_ge1 : (1 : ℝ) ≤ Qr := by exact_mod_cast hQr1
    have h1 : 2 * par.Sr * par.Dr / (par.hr * (Qr : ℝ)) ≤ 2 * par.Sr * par.Dr / par.hr := by
      have hden_le : par.hr ≤ par.hr * (Qr : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hhr hden_le
    have h2 : 2 * par.Sr * par.Dr / par.hr < par.p * par.q * (Qp : ℝ) := by
      have hpq_hr : 0 < par.hr * par.p * par.q := by
        simpa only [mul_assoc] using mul_pos hhr hpq
      have hmul := (div_lt_iff₀ hpq_hr).mp hQp_con
      rw [div_lt_iff₀ hhr]
      linarith
    simp only [mul_one, one_mul, one_pow, sub_self, mul_zero, zero_add]
    exact h1.trans h2.le
  let y := decisionVec Qp Qr 1 1 1
  have hy : y ∈ par.feasibleSet :=
    decisionVec_mem_feasibleSet_r1 par hpar hQp1 hQr1 hpden hrden hcon
  have hyDen := (mem_feasibleSet_iff _).mp hy |>.2.1
  have hCy_lt : par.inventoryCost y < par.inventoryCost x := by
    have hle := inventoryCost_decisionVec_m_one_n_one_s_one_r_one par hpar hr hQp1 hQr1 hyDen
    have hQr_pos : (0 : ℝ) < Qr := by exact_mod_cast hQr1
    have hlt_num : numUpper / ((Qr : ℝ) / par.Dr) < par.inventoryCost x := by
      have hmul : numUpper * par.Dr < (Qr : ℝ) * par.inventoryCost x :=
        (div_lt_iff₀ hCx_pos).mp hQr_cost
      rw [div_lt_iff₀ (by positivity : 0 < (Qr : ℝ) / par.Dr)]
      have heq : par.inventoryCost x * ((Qr : ℝ) / par.Dr) =
          ((Qr : ℝ) * par.inventoryCost x) / par.Dr := by ring
      rw [heq, lt_div_iff₀ hDr]
      exact hmul
    exact lt_of_le_of_lt hle hlt_num
  have hGp_lt : prodGHG par env y < prodGHG par env x := by
    have hanti := strictAntiOn_prodGHG_qp par env hDp hSp hhp henv.ap_pos hbp
      (Qr := 1) (m := 1) (n := 1) (s := 0) one_pos
    have hnx_pos : 0 < x 3 * x 0 := mul_pos hCont.n_pos hCont.qp_pos
    have hpden_x : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (1 * (x 3 * x 0)) ^ 2) := by
      simpa only [prodRateDenom_apply, one_mul] using hDen.prodRateDenom_pos
    have hQp_pos : (0 : ℝ) < Qp := by exact_mod_cast hQp1
    have hpden_y : 0 < 1 - 2 * par.Sp * par.Dp / (par.hp * (1 * (Qp : ℝ)) ^ 2) := by
      simpa only [one_mul] using hpden
    have hcmp := hanti ⟨hnx_pos, hpden_x⟩ ⟨hQp_pos, hpden_y⟩ hQp_nx
    dsimp only at hcmp
    have hPx : par.prodRate x = par.prodRate ![x 3 * x 0, 1, 1, 1, 0] := by
      simp only [prodRate_apply, prodRateDenom_apply]
      change par.Dp / (1 - 2 * par.Sp * par.Dp / (par.hp * (x 3 * x 0) ^ 2)) =
        par.Dp / (1 - 2 * par.Sp * par.Dp / (par.hp * (1 * (x 3 * x 0)) ^ 2))
      rw [one_mul]
    have hPy : par.prodRate y = par.prodRate ![(Qp : ℝ), 1, 1, 1, 0] := by
      simp only [y, prodRate_apply, prodRateDenom_apply, decisionVec_zero, decisionVec_three,
        Nat.cast_one]
      rfl
    rw [prodGHG_apply, prodGHG_apply, hPx, hPy]
    simpa only [prodGHG_apply] using hcmp
  have hGr_lt : remanGHG par env y < remanGHG par env x := by
    have hanti := strictAntiOn_remanGHG_qr par env hDr hSr hhr henv.ar_pos hbr
      (Qp := 1) (m := 1) (n := 1) (s := 0) one_pos
    have hmx_pos : 0 < x 2 * x 1 := mul_pos hCont.m_pos hCont.qr_pos
    have hrden_x : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * (x 2 * x 1)) ^ 2) := by
      simpa only [remanRateDenom_apply, one_mul] using hDen.remanRateDenom_pos
    have hQr_pos : (0 : ℝ) < Qr := by exact_mod_cast hQr1
    have hrden_y : 0 < 1 - 2 * par.Sr * par.Dr / (par.hr * (1 * (Qr : ℝ)) ^ 2) := by
      simpa only [one_mul] using hrden
    have hcmp := hanti ⟨hmx_pos, hrden_x⟩ ⟨hQr_pos, hrden_y⟩ hQr_mx
    dsimp only at hcmp
    have hRx : par.remanRate x = par.remanRate ![1, x 2 * x 1, 1, 1, 0] := by
      simp only [remanRate_apply, remanRateDenom_apply]
      change par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (x 2 * x 1) ^ 2)) =
        par.Dr / (1 - 2 * par.Sr * par.Dr / (par.hr * (1 * (x 2 * x 1)) ^ 2))
      rw [one_mul]
    have hRy : par.remanRate y = par.remanRate ![1, (Qr : ℝ), 1, 1, 0] := by
      simp only [y, remanRate_apply, remanRateDenom_apply, decisionVec_one, decisionVec_two,
        Nat.cast_one]
      rfl
    rw [remanGHG_apply, remanGHG_apply, hRx, hRy]
    simpa only [remanGHG_apply] using hcmp
  have hGy_lt : ghgCost par env y < ghgCost par env x := by
    rw [ghgCost_apply, ghgCost_apply]
    exact mul_lt_mul_of_pos_right (by linarith) henv.cGHG_pos
  have hdom : Multiobjective.StronglyDominates (ghgBiObj par env y) (ghgBiObj par env x) := by
    rw [Multiobjective.stronglyDominates_fin_two, ghgBiObj_zero, ghgBiObj_zero, ghgBiObj_one,
      ghgBiObj_one]
    exact ⟨hCy_lt, hGy_lt⟩
  exact hxW.not_stronglyDominates hy hdom

/-- Whenever `par.PosAssumptions`, `par.r = 1`, `env.PosGHG`, `b_p ≤ 2 a_p D_p`, and
`b_r ≤ 2 a_r D_r`, `paretoSet par.feasibleSet (ghgBiObj par env) = ∅`. -/
theorem paretoSet_ghgBiObj_eq_empty_of_r_eq_one (par : InventoryRates) (env : EnvironmentalRates)
    (hpar : par.PosAssumptions) (hr : par.r = 1) (henv : env.PosGHG)
    (hbp : env.bp ≤ 2 * env.ap * par.Dp) (hbr : env.br ≤ 2 * env.ar * par.Dr) :
    Multiobjective.paretoSet par.feasibleSet (ghgBiObj par env) = ∅ :=
  Set.eq_empty_of_subset (Multiobjective.paretoSet_subset_weakParetoSet _ _)
    (par.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one env hpar hr henv hbp hbr)

end InventoryRates

/-- Boundary `r = 1` modification of `example2Rates` (`{ example2Rates with r := 1 }`), satisfying
all standing positivity assumptions and `b_p ≤ 2 a_p D_p`, `b_r ≤ 2 a_r D_r` under
`example2EnvRates`. -/
noncomputable def example2R1Rates : InventoryRates where
  Dp := example2Rates.Dp
  Dr := example2Rates.Dr
  p := example2Rates.p
  q := example2Rates.q
  r := 1
  Sp := example2Rates.Sp
  Sr := example2Rates.Sr
  hp := example2Rates.hp
  hr := example2Rates.hr

/-- Definitional equality for `example2R1Rates`. -/
theorem example2R1Rates_def :
    example2R1Rates = { example2Rates with r := 1 } := by rfl

@[simp] theorem example2R1Rates_Dp : example2R1Rates.Dp = 1000 := example2Rates_Dp
@[simp] theorem example2R1Rates_Dr : example2R1Rates.Dr = 422 := example2Rates_Dr
@[simp] theorem example2R1Rates_p : example2R1Rates.p = 3 / 5 := example2Rates_p
@[simp] theorem example2R1Rates_q : example2R1Rates.q = 9 / 10 := example2Rates_q
@[simp] theorem example2R1Rates_r : example2R1Rates.r = 1 := by rfl
@[simp] theorem example2R1Rates_Sp : example2R1Rates.Sp = 50 := example2Rates_Sp
@[simp] theorem example2R1Rates_Sr : example2R1Rates.Sr = 40 := example2Rates_Sr
@[simp] theorem example2R1Rates_hp : example2R1Rates.hp = 15 := example2Rates_hp
@[simp] theorem example2R1Rates_hr : example2R1Rates.hr = 15 := example2Rates_hr

/-- `example2R1Rates` satisfies all standing positivity assumptions. -/
theorem example2R1Rates_posAssumptions : example2R1Rates.PosAssumptions := by
  simp only [InventoryRates.posAssumptions_iff, example2R1Rates_Dp, example2R1Rates_Dr,
    example2R1Rates_Sp, example2R1Rates_Sr, example2R1Rates_hp, example2R1Rates_hr,
    example2R1Rates_p, example2R1Rates_q, example2R1Rates_r]
  norm_num

/-- `example2R1Rates.r = 1`. -/
theorem example2R1Rates_r_eq_one : example2R1Rates.r = 1 := by rfl

/-- Nonemptiness of `example2R1Rates.feasibleSet`. -/
theorem example2R1Rates_feasibleSet_nonempty : example2R1Rates.feasibleSet.Nonempty :=
  example2R1Rates.feasibleSet_nonempty example2R1Rates_posAssumptions

/-- On `example2R1Rates` and `example2EnvRates`, the weak Pareto set of `ghgBiObj` over
`example2R1Rates.feasibleSet` is empty. -/
theorem example2R1Rates_weakParetoSet_empty :
    Multiobjective.weakParetoSet example2R1Rates.feasibleSet
      (ghgBiObj example2R1Rates example2EnvRates) = ∅ :=
  example2R1Rates.weakParetoSet_ghgBiObj_eq_empty_of_r_eq_one example2EnvRates
    example2R1Rates_posAssumptions example2R1Rates_r_eq_one example2EnvRates_posGHG
    example2EnvRates_bp_le example2EnvRates_br_le

/-- On `example2R1Rates` and `example2EnvRates`, the Pareto set of `ghgBiObj` over
`example2R1Rates.feasibleSet` is empty. -/
theorem example2R1Rates_paretoSet_empty :
    Multiobjective.paretoSet example2R1Rates.feasibleSet
      (ghgBiObj example2R1Rates example2EnvRates) = ∅ :=
  example2R1Rates.paretoSet_ghgBiObj_eq_empty_of_r_eq_one example2EnvRates
    example2R1Rates_posAssumptions example2R1Rates_r_eq_one example2EnvRates_posGHG
    example2EnvRates_bp_le example2EnvRates_br_le

end Papers.arxiv_2509_19639
