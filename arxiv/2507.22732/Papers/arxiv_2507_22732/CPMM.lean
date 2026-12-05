module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wittawat Kositwattanarerk, "Dynamic
   Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All",
   arXiv:2507.22732 (v1), https://arxiv.org/abs/2507.22732, DOI:
   https://doi.org/10.1016/j.bcra.2025.100274. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22732.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Constant Product Market Maker Properties (`arXiv:2507.22732v1`)

This module formalizes constant-product market maker properties, equilibrium characterizations,
variational optimality, and the two-token pool verification from Wittawat Kositwattanarerk,
*"Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All"*
(`arXiv:2507.22732v1`).

## Main declarations

- Boundary and non-vacuity checks: `hasTokenWeight_non_vacuous_example`,
  `not_hasTokenWeight_zero_weight`, `not_hasTokenWeight_neg_weight`,
  `not_isNoArbitrage_zero_price`.
- Constant-product trade invariant preservation: `cpmmTrade_two_token_factor`,
  `invariantFun_cpmmTradeReserves`, `cpmmTradeReserves_fin_two_ones_mul`.
- Liquidity provision and withdrawal invariances: `spotPrice_cpmmProvideReserves`,
  `spotPrice_cpmmWithdrawReserves`, `cpmmProvide_isExponentBalanced`, `cpmmProvide_isNoArbitrage`,
  `cpmmWithdraw_isExponentBalanced`, `cpmmWithdraw_isNoArbitrage`,
  `cpmmWithdraw_cpmmProvide_cancel`.
- Equilibrium equivalence and variational AM-GM no-arbitrage optimality:
  `cpmm_isExponentBalanced_of_isNoArbitrage`, `isExponentBalanced_iff_isNoArbitrage`,
  `cpmm_poolMarketValue_le_of_invariantFun_eq`,
  `cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne`,
  `isExponentBalanced_iff_forall_invariantFun_eq_marketValue_le`.
- Two-token equal-weight pool numerical verification: `example2_7_verification`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Section 1 Terminology & Notation (`L62-65`): `hasTokenWeight_non_vacuous_example`,
  `not_hasTokenWeight_zero_weight`, `not_hasTokenWeight_neg_weight`.
- Section 2 Operation 2.2 (`\label{o:trade1}`, `L94-107`):
  `cpmmTrade_two_token_factor`, `invariantFun_cpmmTradeReserves`,
  `cpmmTradeReserves_fin_two_ones_mul`.
- Section 2 Operations 2.3–2.4 & Equation (2) (`\label{e:price}`, `L110-124`):
  `spotPrice_cpmmProvideReserves`, `spotPrice_cpmmWithdrawReserves`,
  `cpmmProvide_isExponentBalanced`, `cpmmProvide_isNoArbitrage`,
  `cpmmWithdraw_isExponentBalanced`, `cpmmWithdraw_isNoArbitrage`,
  `cpmmWithdraw_cpmmProvide_cancel`.
- Section 2 Definition 2.5 & Proposition 2.6 (`\label{p:eb1}`, `L126-132`):
  `cpmm_isExponentBalanced_of_isNoArbitrage`, `isExponentBalanced_iff_isNoArbitrage`,
  `cpmm_poolMarketValue_le_of_invariantFun_eq`,
  `cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne`,
  `isExponentBalanced_iff_forall_invariantFun_eq_marketValue_le`, `not_isNoArbitrage_zero_price`.
- Section 2 Example 2.7 (`\label{ex:cpmm}`, `L136-144`): `example2_7_verification`.
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### Non-Vacuity and Negative Boundary Checks -/

/-- Intended-domain inhabitation check: reserves `(20, 4)` at prices `($2, $10)` have weight
`(1, 1)`. -/
theorem hasTokenWeight_non_vacuous_example :
    HasTokenWeight (![20, 4] : Fin 2 → ℝ) ![2, 10] ![1, 1] := by
  rw [hasTokenWeight_def]
  refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num, 40, by norm_num, fun t => ?_⟩
  fin_cases t <;> norm_num

/-- Negative boundary check: a zero weight or zero market value violates `HasTokenWeight`. -/
theorem not_hasTokenWeight_zero_weight :
    ¬ HasTokenWeight (![1, 0] : Fin 2 → ℝ) ![1, 1] ![1, 0] := by
  intro h
  have hw1 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 1 := h.pos_weights.pos 1
  norm_num at hw1

/-- Negative boundary check: negative weights violate `HasTokenWeight`. -/
theorem not_hasTokenWeight_neg_weight :
    ¬ HasTokenWeight (![1, 1] : Fin 2 → ℝ) ![1, 1] ![-1, -1] := by
  intro h
  have hw0 : (0 : ℝ) < (![-1, -1] : Fin 2 → ℝ) 0 := h.pos_weights.pos 0
  norm_num at hw0

/-- Negative boundary check: zero price or reserve cannot satisfy `IsNoArbitrage`. -/
theorem not_isNoArbitrage_zero_price :
    ¬ IsNoArbitrage (![1, 0] : Fin 2 → ℝ) ![1, 1] ![0, 1] := by
  intro h
  have hr1 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 1 := h.pos_reserves.pos 1
  norm_num at hr1

/-! ### Constant-Product Swap Invariance -/

/-- Rearranged two-token constant-product swap identity:
`(r_i + ∂r_i)^{w_i} (r_o - ∂r_o)^{w_o} = r_i^{w_i} r_o^{w_o}`. -/
theorem cpmmTrade_two_token_factor {ι : Type*} {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (i o : ι)
    {dr_i : ℝ} (hdr : 0 < r i + dr_i) :
    (r i + dr_i) ^ w i * (r o - cpmmTradeOut r w i o dr_i) ^ w o =
      r i ^ w i * r o ^ w o := by
  have hri : 0 < r i := hr.pos i
  have hro : 0 < r o := hr.pos o
  have hwo : w o ≠ 0 := hw.ne_zero o
  have hdiv_pos : 0 < r i / (r i + dr_i) := div_pos hri hdr
  have hrpow_pos : 0 ≤ (r i / (r i + dr_i)) ^ (w i / w o) :=
    (Real.rpow_pos_of_pos hdiv_pos _).le
  rw [cpmmTradeOut_sub_from_reserve]
  rw [Real.mul_rpow hro.le hrpow_pos]
  rw [← Real.rpow_mul hdiv_pos.le, div_mul_cancel₀ _ hwo]
  rw [Real.div_rpow hri.le hdr.le]
  have h_denom : (r i + dr_i) ^ w i ≠ 0 := (Real.rpow_pos_of_pos hdr (w i)).ne'
  calc
    (r i + dr_i) ^ w i * (r o ^ w o * (r i ^ w i / (r i + dr_i) ^ w i))
        = ((r i + dr_i) ^ w i * (r i ^ w i / (r i + dr_i) ^ w i)) * r o ^ w o := by ring
    _ = r i ^ w i * r o ^ w o := by rw [mul_div_cancel₀ _ h_denom]

/-- Constant-product trading preserves the weighted invariant function `invariantFun w r`. -/
theorem invariantFun_cpmmTradeReserves {ι : Type*} [Fintype ι] [DecidableEq ι] {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (i o : ι)
    {dr_i : ℝ} (hdr : 0 < r i + dr_i) :
    invariantFun w (cpmmTradeReserves r w i o dr_i) = invariantFun w r := by
  by_cases hio : i = o
  · rw [hio, cpmmTradeReserves_self]
  · let r' := cpmmTradeReserves r w i o dr_i
    rw [invariantFun_def, invariantFun_def]
    have hi_mem : i ∈ (univ : Finset ι) := mem_univ i
    have ho_mem : o ∈ (univ.erase i : Finset ι) := mem_erase.mpr ⟨Ne.symm hio, mem_univ o⟩
    rw [← mul_prod_erase univ (fun t => r' t ^ w t) hi_mem]
    rw [← mul_prod_erase (univ.erase i) (fun t => r' t ^ w t) ho_mem]
    rw [← mul_prod_erase univ (fun t => r t ^ w t) hi_mem]
    rw [← mul_prod_erase (univ.erase i) (fun t => r t ^ w t) ho_mem]
    have hrest :
        ∏ t ∈ (univ.erase i).erase o, r' t ^ w t =
          ∏ t ∈ (univ.erase i).erase o, r t ^ w t := by
      refine prod_congr rfl fun t ht => ?_
      have hto : t ≠ o := (mem_erase.mp ht).1
      have hti : t ≠ i := (mem_erase.mp (mem_erase.mp ht).2).1
      dsimp only [r']
      rw [cpmmTradeReserves_other r w hti hto dr_i]
    rw [hrest, ← mul_assoc, ← mul_assoc]
    congr 1
    simpa [r', cpmmTradeReserves_in r w hio dr_i, cpmmTradeReserves_out r w hio dr_i] using
      cpmmTrade_two_token_factor hr hw i o hdr

/-- For two tokens with equal weights `w = (1, 1)`, constant-product trading preserves the
classical constant product `r_0' r_1' = r_0 r_1`. -/
theorem cpmmTradeReserves_fin_two_ones_mul {r : Fin 2 → ℝ} (hr : IsPositiveVec r)
    (i o : Fin 2) {dr_i : ℝ} (hdr : 0 < r i + dr_i) :
    let w : Fin 2 → ℝ := fun _ => 1
    let r' := cpmmTradeReserves r w i o dr_i
    r' 0 * r' 1 = r 0 * r 1 := by
  intro w r'
  have hw : IsPositiveVec w := isPositiveVec_iff.mpr fun _ => zero_lt_one
  have hinv := invariantFun_cpmmTradeReserves hr hw i o hdr
  simpa [r', w, invariantFun_fin_two] using hinv

/-! ### Proportional Liquidity Operations and Spot-Price Invariance -/

/-- Relative spot price `P_{o/i}` is unaffected by proportional CPMM liquidity provision whenever
`1 + α ≠ 0`. -/
theorem spotPrice_cpmmProvideReserves {ι : Type*} (r w : ι → ℝ) {α : ℝ} (hα : 1 + α ≠ 0)
    (o i : ι) :
    spotPrice (cpmmProvideReserves r α) w o i = spotPrice r w o i := by
  simp only [spotPrice_def, cpmmProvideReserves_apply]
  rw [mul_div_assoc (1 + α) (r i) (w i), mul_div_assoc (1 + α) (r o) (w o),
    mul_div_mul_left _ _ hα]

/-- Relative spot price `P_{o/i}` is unaffected by proportional CPMM liquidity withdrawal whenever
`1 - α ≠ 0`. -/
theorem spotPrice_cpmmWithdrawReserves {ι : Type*} (r w : ι → ℝ) {α : ℝ} (hα : 1 - α ≠ 0)
    (o i : ι) :
    spotPrice (cpmmWithdrawReserves r α) w o i = spotPrice r w o i := by
  simp only [spotPrice_def, cpmmWithdrawReserves_apply]
  rw [mul_div_assoc (1 - α) (r i) (w i), mul_div_assoc (1 - α) (r o) (w o),
    mul_div_mul_left _ _ hα]

/-- Proportional liquidity provision preserves `IsExponentBalanced` whenever `1 + α > 0`. -/
theorem cpmmProvide_isExponentBalanced {ι : Type*} {r w p : ι → ℝ} {α : ℝ}
    (hα : 0 < 1 + α) (heb : IsExponentBalanced r w p) :
    IsExponentBalanced (cpmmProvideReserves r α) w p := by
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb ⊢
  rcases heb with ⟨hw, c, hc, hval⟩
  refine ⟨hw, (1 + α) * c, mul_pos hα hc, fun t => ?_⟩
  rw [cpmmProvideReserves_apply]
  calc
    (1 + α) * r t * p t = (1 + α) * (r t * p t) := by ring
    _ = (1 + α) * (c * w t) := by rw [hval t]
    _ = (1 + α) * c * w t := by ring

/-- Proportional liquidity provision preserves `IsNoArbitrage` whenever `1 + α > 0`. -/
theorem cpmmProvide_isNoArbitrage {ι : Type*} {r w p : ι → ℝ} {α : ℝ}
    (hα : 0 < 1 + α) (harb : IsNoArbitrage r w p) :
    IsNoArbitrage (cpmmProvideReserves r α) w p := by
  rw [isNoArbitrage_iff]
  refine ⟨isPositiveVec_iff.mpr fun t => by
    rw [cpmmProvideReserves_apply]
    exact mul_pos hα (harb.pos_reserves.pos t),
    harb.pos_weights, harb.pos_prices, fun o i => ?_⟩
  rw [spotPrice_cpmmProvideReserves r w hα.ne' o i, harb.spotPrice_eq o i]

/-- Proportional liquidity withdrawal preserves `IsExponentBalanced` whenever `1 - α > 0`. -/
theorem cpmmWithdraw_isExponentBalanced {ι : Type*} {r w p : ι → ℝ} {α : ℝ}
    (hα : 0 < 1 - α) (heb : IsExponentBalanced r w p) :
    IsExponentBalanced (cpmmWithdrawReserves r α) w p := by
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb ⊢
  rcases heb with ⟨hw, c, hc, hval⟩
  refine ⟨hw, (1 - α) * c, mul_pos hα hc, fun t => ?_⟩
  rw [cpmmWithdrawReserves_apply]
  calc
    (1 - α) * r t * p t = (1 - α) * (r t * p t) := by ring
    _ = (1 - α) * (c * w t) := by rw [hval t]
    _ = (1 - α) * c * w t := by ring

/-- Proportional liquidity withdrawal preserves `IsNoArbitrage` whenever `1 - α > 0`. -/
theorem cpmmWithdraw_isNoArbitrage {ι : Type*} {r w p : ι → ℝ} {α : ℝ}
    (hα : 0 < 1 - α) (harb : IsNoArbitrage r w p) :
    IsNoArbitrage (cpmmWithdrawReserves r α) w p := by
  rw [isNoArbitrage_iff]
  refine ⟨isPositiveVec_iff.mpr fun t => by
    rw [cpmmWithdrawReserves_apply]
    exact mul_pos hα (harb.pos_reserves.pos t),
    harb.pos_weights, harb.pos_prices, fun o i => ?_⟩
  rw [spotPrice_cpmmWithdrawReserves r w hα.ne' o i, harb.spotPrice_eq o i]

/-- Redeeming the `α L` LP tokens minted by `cpmmProvide χ α` (fraction `α / (1 + α)` of
`(1 + α) L`) restores `χ` and returns `α r` tokens whenever `1 + α ≠ 0`. -/
theorem cpmmWithdraw_cpmmProvide_cancel {ι : Type*} (χ : (ι → ℝ) × ℝ) {α : ℝ}
    (hα : 1 + α ≠ 0) :
    let β : ℝ := α / (1 + α)
    cpmmWithdraw (cpmmProvide χ α) β = χ ∧
    cpmmWithdrawnTokens (cpmmProvide χ α).1 β = fun t => α * χ.1 t := by
  intro β
  have h1sub : 1 - β = 1 / (1 + α) := by
    dsimp only [β]
    field_simp [hα]
    ring
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · ext t
    simp only [cpmmWithdraw_fst, cpmmProvide_fst, cpmmWithdrawReserves_apply,
      cpmmProvideReserves_apply, h1sub]
    field_simp [hα]
  · simp only [cpmmWithdraw_snd, cpmmProvide_snd, h1sub]
    field_simp [hα]
  · ext t
    simp only [cpmmProvide_fst, cpmmWithdrawnTokens_apply, cpmmProvideReserves_apply, β]
    field_simp [hα]

/-! ### Equilibrium Characterization and Variational AM-GM Optimality -/

/-- Any constant product market maker in no-arbitrage equilibrium at external market prices `p`
is exponent-balanced. -/
theorem cpmm_isExponentBalanced_of_isNoArbitrage {ι : Type*} {r w p : ι → ℝ}
    (harb : IsNoArbitrage r w p) :
    IsExponentBalanced r w p := by
  have hr := harb.pos_reserves
  have hw := harb.pos_weights
  have hp := harb.pos_prices
  rw [isExponentBalanced_iff_div_eq]
  refine ⟨hw, fun t => mul_pos (hr.pos t) (hp.pos t), fun s t => ?_⟩
  have hst := harb.spotPrice_eq t s
  rw [spotPrice_def] at hst
  have hrs : r s ≠ 0 := hr.ne_zero s
  have hrt : r t ≠ 0 := hr.ne_zero t
  have hws : w s ≠ 0 := hw.ne_zero s
  have hwt : w t ≠ 0 := hw.ne_zero t
  have hps : p s ≠ 0 := hp.ne_zero s
  have hpt : p t ≠ 0 := hp.ne_zero t
  have hro_div : r t / w t ≠ 0 := div_ne_zero hrt hwt
  have hmul : (r s / w s) * p s = p t * (r t / w t) :=
    (div_eq_div_iff hro_div hps).mp hst
  rw [div_eq_div_iff (mul_ne_zero hrt hpt) hwt]
  calc
    (r s * p s) * w t = ((r s / w s) * p s) * w s * w t := by field_simp [hws]
    _ = (p t * (r t / w t)) * w s * w t := by rw [hmul]
    _ = w s * (r t * p t) := by field_simp [hwt]

/-- Under positive reserves and unit prices, `IsExponentBalanced` is equivalent to `IsNoArbitrage`.
-/
theorem isExponentBalanced_iff_isNoArbitrage {ι : Type*} {r w p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) :
    IsExponentBalanced r w p ↔ IsNoArbitrage r w p := by
  constructor
  · intro heb
    have hw := heb.pos_weights
    rw [isNoArbitrage_iff]
    refine ⟨hr, hw, hp, fun o i => ?_⟩
    have hio := heb.ratio_eq i o
    have hri : r i ≠ 0 := hr.ne_zero i
    have hro : r o ≠ 0 := hr.ne_zero o
    have hwi : w i ≠ 0 := hw.ne_zero i
    have hwo : w o ≠ 0 := hw.ne_zero o
    have hpi : p i ≠ 0 := hp.ne_zero i
    have hpo : p o ≠ 0 := hp.ne_zero o
    have hmul : (r i * p i) * w o = w i * (r o * p o) :=
      (div_eq_div_iff (mul_ne_zero hro hpo) hwo).mp hio
    rw [spotPrice_def, div_eq_div_iff (div_ne_zero hro hwo) hpi]
    calc
      (r i / w i) * p i = ((r i * p i) * w o) / (w i * w o) := by field_simp [hwi, hwo]
      _ = (w i * (r o * p o)) / (w i * w o) := by rw [hmul]
      _ = p o * (r o / w o) := by field_simp [hwi, hwo]
  · exact cpmm_isExponentBalanced_of_isNoArbitrage

/-- Variational AM-GM core identity and inequality for any exponent-balanced reserve vector `r`
and competing positive reserve vector `r'` on the same invariant surface `f(r') = f(r)`. -/
private theorem cpmm_amgm_setup {ι : Type*} [Fintype ι] [Nonempty ι] {r r' w p : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w) (hp : IsPositiveVec p)
    (heb : IsExponentBalanced r w p) (hinv : invariantFun w r' = invariantFun w r) :
    let W : ℝ := ∑ t : ι, w t
    let ω : ι → ℝ := fun t => w t / W
    let z : ι → ℝ := fun t => r' t / r t
    let t₀ : ι := Classical.arbitrary ι
    let c : ℝ := (r t₀ * p t₀) / w t₀
    0 < W ∧ 0 < c ∧
      (∀ t : ι, 0 < ω t) ∧ ∑ t : ι, ω t = 1 ∧ (∀ t : ι, 0 ≤ z t) ∧
      ∏ t : ι, z t ^ ω t = 1 ∧
      poolMarketValue r p = c * W ∧
      poolMarketValue r' p = (c * W) * ∑ t : ι, ω t * z t := by
  intro W ω z t₀ c
  have hW_pos : 0 < W := sum_pos (fun t _ => hw.pos t) univ_nonempty
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hω_pos : ∀ t : ι, 0 < ω t := fun t => div_pos (hw.pos t) hW_pos
  have hω_sum : ∑ t : ι, ω t = 1 := by
    simp only [ω, ← sum_div]
    exact div_self hW_ne
  have hz_nonneg : ∀ t : ι, 0 ≤ z t :=
    fun t => div_nonneg (hr'.nonneg t) (hr.nonneg t)
  have hprod_one : ∏ t : ι, z t ^ ω t = 1 := by
    have hpow : (∏ t : ι, z t ^ w t) = 1 := by
      have hdiv : (∏ t : ι, r' t ^ w t) / (∏ t : ι, r t ^ w t) = 1 := by
        rw [← invariantFun_def, ← invariantFun_def, hinv,
          div_self (invariantFun_ne_zero w hr)]
      rw [← prod_div_distrib] at hdiv
      rw [← hdiv]
      refine prod_congr rfl fun t _ => ?_
      exact Real.div_rpow (hr'.nonneg t) (hr.nonneg t) (w t)
    calc
      ∏ t : ι, z t ^ ω t
          = ∏ t : ι, (z t ^ w t) ^ (1 / W) := by
            refine prod_congr rfl fun t _ => ?_
            have hdiv_eq : ω t = w t * (1 / W) := div_eq_mul_one_div (w t) W
            rw [hdiv_eq, Real.rpow_mul (hz_nonneg t)]
      _ = (∏ t : ι, z t ^ w t) ^ (1 / W) :=
            Real.finsetProd_rpow univ (fun t => z t ^ w t)
              (fun t _ => Real.rpow_nonneg (hz_nonneg t) _) (1 / W)
      _ = 1 := by rw [hpow, Real.one_rpow]
  have hratio := (isExponentBalanced_iff_div_weight_eq hr hp hw).mp heb
  have hc_pos : 0 < c := div_pos (mul_pos (hr.pos t₀) (hp.pos t₀)) (hw.pos t₀)
  have hval_eq : ∀ t : ι, r t * p t = c * w t := fun t => by
    have ht := hratio t t₀
    exact (div_eq_iff (hw.ne_zero t)).mp ht
  have hpool_r : poolMarketValue r p = c * W := by
    simp only [poolMarketValue_def, hval_eq, ← mul_sum, W]
  have hpool_r' : poolMarketValue r' p = (c * W) * ∑ t : ι, ω t * z t := by
    rw [poolMarketValue_def, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have hrt : r t ≠ 0 := hr.ne_zero t
    have hvt : r t * p t = c * w t := hval_eq t
    have hpt : p t = c * w t / r t := by
      rw [← hvt, mul_div_cancel_left₀ _ hrt]
    simp only [ω, z, hpt]
    field_simp [hW_ne, hrt]
  exact ⟨hW_pos, hc_pos, hω_pos, hω_sum, hz_nonneg, hprod_one, hpool_r, hpool_r'⟩

/-- Variational no-arbitrage optimality on the constant-product hypersurface: if `(r, w)` is
exponent-balanced at market prices `p`, then any positive reserve state `r'` with
`invariantFun w r' = invariantFun w r` has `poolMarketValue r p ≤ poolMarketValue r' p`. -/
theorem cpmm_poolMarketValue_le_of_invariantFun_eq {ι : Type*} [Fintype ι]
    {r r' w p : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w) (hp : IsPositiveVec p)
    (heb : IsExponentBalanced r w p) (hinv : invariantFun w r' = invariantFun w r) :
    poolMarketValue r p ≤ poolMarketValue r' p := by
  by_cases hne : Nonempty ι
  · obtain ⟨hW_pos, hc_pos, hω_pos, hω_sum, hz_nonneg, hprod_one, hpool_r, hpool_r'⟩ :=
      cpmm_amgm_setup hr hr' hw hp heb hinv
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ
      (fun t => w t / ∑ s : ι, w s) (fun t => r' t / r t)
      (fun t _ => (hω_pos t).le) hω_sum (fun t _ => hz_nonneg t)
    rw [hprod_one] at hamgm
    rw [hpool_r, hpool_r']
    exact le_mul_of_one_le_right (mul_pos hc_pos hW_pos).le hamgm
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [poolMarketValue_def]

/-- Strict variational no-arbitrage optimality: if `(r, w)` is exponent-balanced at `p` and
`r' ≠ r` is another positive reserve vector on the same invariant surface `f(r') = f(r)`, then
`poolMarketValue r p < poolMarketValue r' p`. -/
theorem cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne {ι : Type*} [Fintype ι]
    {r r' w p : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w) (hp : IsPositiveVec p)
    (heb : IsExponentBalanced r w p) (hinv : invariantFun w r' = invariantFun w r)
    (hne : r' ≠ r) :
    poolMarketValue r p < poolMarketValue r' p := by
  have hnonempty : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    exact hne (funext fun t => False.elim (IsEmpty.false t))
  obtain ⟨hW_pos, hc_pos, hω_pos, hω_sum, hz_nonneg, hprod_one, hpool_r, hpool_r'⟩ :=
    cpmm_amgm_setup hr hr' hw hp heb hinv
  have hle := cpmm_poolMarketValue_le_of_invariantFun_eq hr hr' hw hp heb hinv
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hcW_ne : ((r (Classical.arbitrary ι) * p (Classical.arbitrary ι)) /
      w (Classical.arbitrary ι)) * (∑ t : ι, w t) ≠ 0 :=
    (mul_pos hc_pos hW_pos).ne'
  rw [hpool_r, hpool_r'] at heq
  have hsum_one : ∑ t : ι, (w t / ∑ s : ι, w s) * (r' t / r t) = 1 := by
    have hmul :
        ((r (Classical.arbitrary ι) * p (Classical.arbitrary ι)) /
            w (Classical.arbitrary ι) * ∑ t : ι, w t) *
          (∑ t : ι, (w t / ∑ s : ι, w s) * (r' t / r t)) =
        ((r (Classical.arbitrary ι) * p (Classical.arbitrary ι)) /
            w (Classical.arbitrary ι) * ∑ t : ι, w t) * 1 := by
      simpa [mul_one] using heq.symm
    exact mul_left_cancel₀ hcW_ne hmul
  have heq_amgm :
      ∏ t : ι, (r' t / r t) ^ (w t / ∑ s : ι, w s) =
        ∑ t : ι, (w t / ∑ s : ι, w s) * (r' t / r t) := by
    rw [hprod_one, hsum_one]
  have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ
    (fun t => w t / ∑ s : ι, w s) (fun t => r' t / r t)
    (fun t _ => hω_pos t) hω_sum (fun t _ => hz_nonneg t)).mp heq_amgm
  apply hne
  ext t
  have hzt := hconst t (mem_univ t)
  rw [hsum_one] at hzt
  exact (div_eq_one_iff_eq (hr.ne_zero t)).mp hzt

/-- Bidirectional equivalence between exponent-balance and global variational no-arbitrage
optimality over the constant-product hypersurface `f(r') = f(r)`. -/
theorem isExponentBalanced_iff_forall_invariantFun_eq_marketValue_le
    {ι : Type*} [Fintype ι] {r w p : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (hp : IsPositiveVec p) :
    IsExponentBalanced r w p ↔
      ∀ r' : ι → ℝ, IsPositiveVec r' → invariantFun w r' = invariantFun w r →
        poolMarketValue r p ≤ poolMarketValue r' p := by
  constructor
  · intro heb r' hr' hinv
    exact cpmm_poolMarketValue_le_of_invariantFun_eq hr hr' hw hp heb hinv
  · intro hmin
    by_cases hne : Nonempty ι
    · let y : ι → ℝ := fun t => w t / p t
      have hy : IsPositiveVec y := isPositiveVec_iff.mpr fun t => div_pos (hw.pos t) (hp.pos t)
      let W : ℝ := ∑ t : ι, w t
      have hW_pos : 0 < W := sum_pos (fun t _ => hw.pos t) univ_nonempty
      have hW_ne : W ≠ 0 := hW_pos.ne'
      let α : ℝ := (invariantFun w r / invariantFun w y) ^ (1 / W)
      have hfy_pos : 0 < invariantFun w y := invariantFun_pos w hy
      have hfr_pos : 0 < invariantFun w r := invariantFun_pos w hr
      have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hfr_pos hfy_pos) _
      let r' : ι → ℝ := fun t => α * y t
      have hr' : IsPositiveVec r' := isPositiveVec_iff.mpr fun t => mul_pos hα_pos (hy.pos t)
      have hinv : invariantFun w r' = invariantFun w r := by
        rw [invariantFun_def]
        calc
          ∏ t : ι, (α * y t) ^ w t
              = ∏ t : ι, (α ^ w t * y t ^ w t) :=
                prod_congr rfl fun t _ => Real.mul_rpow hα_pos.le (hy.nonneg t)
          _ = (∏ t : ι, α ^ w t) * (∏ t : ι, y t ^ w t) := prod_mul_distrib
          _ = α ^ W * invariantFun w y := by
                rw [← Real.rpow_sum_of_pos hα_pos w univ, invariantFun_def]
          _ = (invariantFun w r / invariantFun w y) * invariantFun w y := by
                dsimp only [α]
                rw [← Real.rpow_mul (div_pos hfr_pos hfy_pos).le, one_div_mul_cancel hW_ne,
                  Real.rpow_one]
          _ = invariantFun w r := div_mul_cancel₀ _ hfy_pos.ne'
      have heb' : IsExponentBalanced r' w p := by
        rw [isExponentBalanced_def, hasTokenWeight_def]
        refine ⟨hw, α, hα_pos, fun t => ?_⟩
        dsimp only [r', y]
        field_simp [hp.ne_zero t]
      have hle1 : poolMarketValue r p ≤ poolMarketValue r' p := hmin r' hr' hinv
      have hle2 : poolMarketValue r' p ≤ poolMarketValue r p :=
        cpmm_poolMarketValue_le_of_invariantFun_eq hr' hr hw hp heb' hinv.symm
      have heq_val : poolMarketValue r' p = poolMarketValue r p := le_antisymm hle2 hle1
      have hrr' : r = r' := by
        by_contra hne_rr'
        have hlt := cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne hr' hr hw hp heb' hinv.symm
          hne_rr'
        linarith
      rwa [hrr']
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      rw [isExponentBalanced_def, hasTokenWeight_def]
      exact ⟨hw, 1, zero_lt_one, fun t => False.elim (IsEmpty.false t)⟩

/-! ### Two-Token Constant-Product Pool Numerical Verification -/

/-- Numerical verification of a two-token equal-weight constant-product pool: initial and
post-arbitrage exponent balance, a 300% deposit `(60, 12)`, deeper-pool trade improvement
(`4/21 ≈ 0.1905 < 16/81 ≈ 0.1975`), constant-product invariance (`80 = 21 * (4 - 4/21)` and
`1280 = 81 * (16 - 16/81)`), and fractional shares `(2.5, 32)` and `(7.5, 96)`. -/
theorem example2_7_verification :
    let initReserves : Fin 2 → ℝ := ![20, 4]
    let weights : Fin 2 → ℝ := ![1, 1]
    let initPrices : Fin 2 → ℝ := ![2, 10]
    let newPrices : Fin 2 → ℝ := ![64, 5]
    let newEquilibriumReserves : Fin 2 → ℝ := ![10, 128]
    let χ := cpmmInitialize initReserves 1
    let χ' := cpmmProvide χ 3
    IsExponentBalanced χ.1 weights initPrices ∧
    IsNoArbitrage χ.1 weights initPrices ∧
    3 * χ.1 0 = 60 ∧ 3 * χ.1 1 = 12 ∧
    χ'.1 0 = 80 ∧ χ'.1 1 = 16 ∧ χ'.2 = 4 ∧
    cpmmTradeOut χ.1 weights 0 1 1 = 4 / 21 ∧
    (0.1904 : ℝ) < cpmmTradeOut χ.1 weights 0 1 1 ∧
    cpmmTradeOut χ.1 weights 0 1 1 < 0.1906 ∧
    (20 + 1) * (4 - cpmmTradeOut χ.1 weights 0 1 1) = 80 ∧
    cpmmTradeOut χ'.1 weights 0 1 1 = 16 / 81 ∧
    (0.1974 : ℝ) < cpmmTradeOut χ'.1 weights 0 1 1 ∧
    cpmmTradeOut χ'.1 weights 0 1 1 < 0.1976 ∧
    (80 + 1) * (16 - cpmmTradeOut χ'.1 weights 0 1 1) = 1280 ∧
    cpmmTradeOut χ.1 weights 0 1 1 < cpmmTradeOut χ'.1 weights 0 1 1 ∧
    invariantFun weights newEquilibriumReserves = invariantFun weights χ'.1 ∧
    IsExponentBalanced newEquilibriumReserves weights newPrices ∧
    (1 / 4 : ℝ) * newEquilibriumReserves 0 = 2.5 ∧
    (1 / 4 : ℝ) * newEquilibriumReserves 1 = 32 ∧
    (3 / 4 : ℝ) * newEquilibriumReserves 0 = 7.5 ∧
    (3 / 4 : ℝ) * newEquilibriumReserves 1 = 96 := by
  intro initReserves weights initPrices newPrices newEquilibriumReserves χ χ'
  have heb0 : IsExponentBalanced χ.1 weights initPrices := by
    rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [weights],
      40, by norm_num, fun t => ?_⟩
    fin_cases t <;> norm_num [χ, cpmmInitialize_fst, initReserves, initPrices, weights]
  have harb0 : IsNoArbitrage χ.1 weights initPrices := by
    refine (isExponentBalanced_iff_isNoArbitrage ?_ ?_).mp heb0
    · rw [isPositiveVec_iff]; intro t
      fin_cases t <;> norm_num [χ, cpmmInitialize_fst, initReserves]
    · rw [isPositiveVec_iff]; intro t
      fin_cases t <;> norm_num [initPrices]
  refine ⟨heb0, harb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · norm_num [χ, cpmmInitialize_fst, initReserves]
  · norm_num [χ, cpmmInitialize_fst, initReserves]
  · norm_num [χ', χ, cpmmProvide_fst, cpmmProvideReserves_apply, cpmmInitialize_fst, initReserves]
  · norm_num [χ', χ, cpmmProvide_fst, cpmmProvideReserves_apply, cpmmInitialize_fst, initReserves]
  · norm_num [χ', χ, cpmmProvide_snd, cpmmInitialize_snd]
  · norm_num [χ, cpmmTradeOut_def, cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ, cpmmTradeOut_def, cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ, cpmmTradeOut_def, cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ, cpmmTradeOut_def, cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ', χ, cpmmTradeOut_def, cpmmProvide_fst, cpmmProvideReserves_apply,
      cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ', χ, cpmmTradeOut_def, cpmmProvide_fst, cpmmProvideReserves_apply,
      cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ', χ, cpmmTradeOut_def, cpmmProvide_fst, cpmmProvideReserves_apply,
      cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ', χ, cpmmTradeOut_def, cpmmProvide_fst, cpmmProvideReserves_apply,
      cpmmInitialize_fst, initReserves, weights]
  · norm_num [χ', χ, cpmmTradeOut_def, cpmmProvide_fst, cpmmProvideReserves_apply,
      cpmmInitialize_fst, initReserves, weights]
  · norm_num [invariantFun_fin_two, newEquilibriumReserves, weights, χ', χ, cpmmProvide_fst,
      cpmmProvideReserves_apply, cpmmInitialize_fst, initReserves]
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [weights],
      640, by norm_num, fun t => ?_⟩
    fin_cases t <;> norm_num [newEquilibriumReserves, weights, newPrices]
  · norm_num [newEquilibriumReserves]
  · norm_num [newEquilibriumReserves]
  · norm_num [newEquilibriumReserves]
  · norm_num [newEquilibriumReserves]

end

end Papers.arxiv_2507_22732
