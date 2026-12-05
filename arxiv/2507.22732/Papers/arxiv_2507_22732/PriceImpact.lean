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

public import Papers.arxiv_2507_22732.DEMM

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
# Price Impact from Liquidity Provision and Transaction Fees (`arXiv:2507.22732v1`)

This module formalizes spot-price invariance, price-impact improvements under liquidity provision,
liquidity-withdrawal converses, and transaction fees from Wittawat Kositwattanarerk, *"Dynamic
Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All"*
(`arXiv:2507.22732v1`).

## Main declarations

- Spot-price invariance under liquidity operations: `demmProvide_div_weight_eq`,
  `spotPrice_demmProvide`, `demmWithdraw_div_weight_eq`, `spotPrice_demmWithdraw`.
- Bernoulli inequalities and selling-direction price impact: `one_add_lt_one_add_div_rpow`,
  `one_add_le_one_add_div_rpow`, `one_sub_lt_one_sub_div_rpow`, `one_sub_le_one_sub_div_rpow`,
  `demm_singleProvide_sell_invariant_lt`, `demm_singleProvide_buy_invariant_lt`,
  `demmTradeOut_le_demmProvide`, `demmTradeOut_lt_demmProvide_of_pos_in`,
  `demmTradeOut_lt_demmProvide_of_pos_out`.
- Buying-direction price impact: `demmTradeIn_zero`, `demmTradeIn_nonneg`, `demmTradeIn_pos`,
  `demmTradeOut_demmTradeIn`, `demmTradeIn_demmTradeOut`, `demmTradeOut_strictMono`,
  `demmTradeOut_mono`, `demmTradeIn_demmProvide_le`, `demmTradeIn_demmProvide_lt_of_pos_in`,
  `demmTradeIn_demmProvide_lt_of_pos_out`.
- Withdrawal converses: `demmProvide_demmWithdraw_cancel`, `demmTradeOut_demmWithdraw_le`,
  `demmTradeOut_demmWithdraw_lt_of_pos_in`, `demmTradeOut_demmWithdraw_lt_of_pos_out`,
  `demmTradeIn_le_demmWithdraw`, `demmTradeIn_lt_demmWithdraw_of_pos_in`,
  `demmTradeIn_lt_demmWithdraw_of_pos_out`.
- One-sided liquidity swap dominance verification: `example4_3_verification`.
- Transaction fees and invariant growth: `demmFeeTradeOut_eq_cpmmTradeOut_mul`,
  `demmFeeTradeOut_eq_sub_withheldOutputFee`, `demmWithheldOutputFee_pos`,
  `demmFeeTradeOut_lt_cpmmTradeOut`, `demmFeeTrade_two_token_factor`, `demmFeeTrade_invariant_lt`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Subsection 4.1 Proposition 4.1 (`L305-315`): `demmProvide_div_weight_eq`,
  `spotPrice_demmProvide`, `demmWithdraw_div_weight_eq`, `spotPrice_demmWithdraw`.
- Subsection 4.1 Claim & Theorem 4.2 (`\label{t:rate}`, `L319-364`):
  `one_add_lt_one_add_div_rpow`..`one_sub_le_one_sub_div_rpow`,
  `demm_singleProvide_sell_invariant_lt`, `demm_singleProvide_buy_invariant_lt`,
  `demmTradeOut_le_demmProvide`, `demmTradeOut_lt_demmProvide_of_pos_*`,
  `demmTradeIn_demmProvide_le`, `demmTradeIn_demmProvide_lt_of_pos_*`.
- Subsection 4.1 withdrawal converse remark (`L368`): `demmProvide_demmWithdraw_cancel`,
  `demmTradeOut_demmWithdraw_*`, `demmTradeIn_*_demmWithdraw_*`.
- Subsection 4.1 Example 4.3 (`\label{ex:rate}`, `L370-380`) & Figure 2 (`\label{f:rate}`,
  `Graph1.pdf`, `Graph2.pdf`, `L373-378`): `example4_3_verification`.
- Subsection 4.2 Transaction Fee (`L382-393`): `demmFeeTradeOut_eq_cpmmTradeOut_mul`,
  `demmFeeTradeOut_eq_sub_withheldOutputFee`, `demmWithheldOutputFee_pos`,
  `demmFeeTradeOut_lt_cpmmTradeOut`, `demmFeeTrade_two_token_factor`, `demmFeeTrade_invariant_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### Invariance of Relative Spot Price Under Liquidity Operations -/

/-- DEMM liquidity provision preserves the reserve-to-weight quotient `r_t' / w_t' = r_t / w_t`
at any token `t` with `r t ≠ 0`, `r t + dr t ≠ 0`, and `w t ≠ 0`. -/
theorem demmProvide_div_weight_eq {ι : Type*} {r w dr : ι → ℝ} {t : ι}
    (hrt : r t ≠ 0) (hrt' : r t + dr t ≠ 0) (hwt : w t ≠ 0) :
    demmProvideReserves r dr t / demmProvideWeights r w dr t = r t / w t := by
  simp only [demmProvideReserves_apply, demmProvideWeights_apply]
  field_simp [hrt, hrt', hwt]

/-- Relative spot price `spotPrice r w o i` between any two tokens is unchanged after DEMM
liquidity provision whenever pre-deposit reserves, pre-deposit weights, and post-deposit reserves
are strictly positive. -/
theorem spotPrice_demmProvide {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)} {dr : ι → ℝ}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hr' : IsPositiveVec (demmProvideReserves χ.1 dr)) (o i : ι) :
    spotPrice (demmProvide χ dr).1 (demmProvide χ dr).2 o i =
      spotPrice χ.1 χ.2 o i := by
  simp only [spotPrice_def, demmProvide_fst, demmProvide_snd]
  have hi : χ.1 i + dr i ≠ 0 := by simpa only [demmProvideReserves_apply] using hr'.ne_zero i
  have ho : χ.1 o + dr o ≠ 0 := by simpa only [demmProvideReserves_apply] using hr'.ne_zero o
  rw [demmProvide_div_weight_eq (hr.ne_zero i) hi (hw.ne_zero i),
    demmProvide_div_weight_eq (hr.ne_zero o) ho (hw.ne_zero o)]

/-- DEMM liquidity withdrawal preserves the reserve-to-weight quotient `r_t' / w_t' = r_t / w_t`
at any token `t` with `w t ≠ 0` and `w t - dw t ≠ 0`. -/
theorem demmWithdraw_div_weight_eq {ι : Type*} {r w dw : ι → ℝ} {t : ι}
    (hwt : w t ≠ 0) (hwt' : w t - dw t ≠ 0) :
    demmWithdrawReserves r w dw t / demmWithdrawWeights w dw t = r t / w t := by
  simp only [demmWithdrawReserves_apply, demmWithdrawWeights_apply]
  field_simp [hwt, hwt']

/-- Relative spot price `spotPrice r w o i` between any two tokens is unchanged after DEMM
liquidity withdrawal whenever pre-withdrawal weights and post-withdrawal weights are strictly
positive. -/
theorem spotPrice_demmWithdraw {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)} {dw : ι → ℝ}
    (hw : IsPositiveVec χ.2) (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw)) (o i : ι) :
    spotPrice (demmWithdraw χ dw).1 (demmWithdraw χ dw).2 o i =
      spotPrice χ.1 χ.2 o i := by
  simp only [spotPrice_def, demmWithdraw_fst, demmWithdraw_snd]
  have hi : χ.2 i - dw i ≠ 0 := by simpa only [demmWithdrawWeights_apply] using hw'.ne_zero i
  have ho : χ.2 o - dw o ≠ 0 := by simpa only [demmWithdrawWeights_apply] using hw'.ne_zero o
  rw [demmWithdraw_div_weight_eq (hw.ne_zero i) hi,
    demmWithdraw_div_weight_eq (hw.ne_zero o) ho]

/-! ### Bernoulli Inequalities and Selling-Direction Price Impact -/

/-- Strict Bernoulli power inequality: for `0 < A` and `1 < x`, `1 + A < (1 + A / x)^x`. -/
theorem one_add_lt_one_add_div_rpow {A x : ℝ} (hA : 0 < A) (hx : 1 < x) :
    1 + A < (1 + A / x) ^ x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hs_ge : -1 ≤ A / x := by linarith [div_pos hA hx_pos]
  have hs_ne : A / x ≠ 0 := (div_pos hA hx_pos).ne'
  have hbern := one_add_mul_self_lt_rpow_one_add hs_ge hs_ne hx
  rwa [mul_div_cancel₀ A hx_pos.ne'] at hbern

/-- Non-strict Bernoulli power inequality: for `0 ≤ A` and `1 ≤ x`, `1 + A ≤ (1 + A / x)^x`. -/
theorem one_add_le_one_add_div_rpow {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) :
    1 + A ≤ (1 + A / x) ^ x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hs_ge : -1 ≤ A / x := by linarith [div_nonneg hA hx_pos.le]
  have hbern := one_add_mul_self_le_rpow_one_add hs_ge hx
  rwa [mul_div_cancel₀ A hx_pos.ne'] at hbern

/-- Strict Bernoulli subtraction inequality: for `0 < A < 1` and `1 < x`,
`1 - A < (1 - A / x)^x`. -/
theorem one_sub_lt_one_sub_div_rpow {A x : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hx : 1 < x) :
    1 - A < (1 - A / x) ^ x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hdiv_pos : 0 < A / x := div_pos hA0 hx_pos
  have hdiv_lt_one : A / x < 1 := (div_lt_one hx_pos).mpr (hA1.trans hx)
  have hs_ge : -1 ≤ -(A / x) := by linarith
  have hs_ne : -(A / x) ≠ 0 := neg_ne_zero.mpr hdiv_pos.ne'
  have hbern := one_add_mul_self_lt_rpow_one_add hs_ge hs_ne hx
  have hmul : 1 + x * -(A / x) = 1 - A := by
    rw [mul_neg, mul_div_cancel₀ A hx_pos.ne', ← sub_eq_add_neg]
  have hsub : 1 + -(A / x) = 1 - A / x := (sub_eq_add_neg 1 (A / x)).symm
  rwa [hmul, hsub] at hbern

/-- Non-strict Bernoulli subtraction inequality: for `0 ≤ A ≤ 1` and `1 ≤ x`,
`1 - A ≤ (1 - A / x)^x`. -/
theorem one_sub_le_one_sub_div_rpow {A x : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hx : 1 ≤ x) :
    1 - A ≤ (1 - A / x) ^ x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hdiv_nonneg : 0 ≤ A / x := div_nonneg hA0 hx_pos.le
  have hdiv_le_one : A / x ≤ 1 := (div_le_one hx_pos).mpr (hA1.trans hx)
  have hs_ge : -1 ≤ -(A / x) := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs_ge hx
  have hmul : 1 + x * -(A / x) = 1 - A := by
    rw [mul_neg, mul_div_cancel₀ A hx_pos.ne', ← sub_eq_add_neg]
  have hsub : 1 + -(A / x) = 1 - A / x := (sub_eq_add_neg 1 (A / x)).symm
  rwa [hmul, hsub] at hbern

/-- Single-asset selling invariant strict growth under scaling: if `drs > 0` of token `s` trades
for `drt < rt` of token `t` at `(rs, rt)` with weights `(ws, wt)`, and token `s` is scaled by
`α > 1` (`rs' = α * rs`, `ws' = α * ws`), then `(rs' + drs)^ws' * (rt - drt)^wt > rs'^ws' * rt^wt`.
-/
theorem demm_singleProvide_sell_invariant_lt {rs rt ws wt drs drt α : ℝ}
    (hrs : 0 < rs) (hws : 0 < ws) (hdrs : 0 < drs) (hdrt : drt < rt)
    (hα : 1 < α)
    (htrade : (rs + drs) ^ ws * (rt - drt) ^ wt = rs ^ ws * rt ^ wt) :
    let rs' := α * rs
    let ws' := α * ws
    rs' ^ ws' * rt ^ wt < (rs' + drs) ^ ws' * (rt - drt) ^ wt := by
  intro rs' ws'
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hrs'_pos : 0 < rs' := mul_pos hα_pos hrs
  have hrt_sub_pos : 0 < rt - drt := sub_pos.mpr hdrt
  have hA_pos : 0 < drs / rs := div_pos hdrs hrs
  have hclaim := one_add_lt_one_add_div_rpow hA_pos hα
  have hbase_lhs : 1 + drs / rs = (rs + drs) / rs := by
    field_simp [hrs.ne']
  have hbase_rhs : 1 + (drs / rs) / α = (rs' + drs) / rs' := by
    dsimp only [rs']
    field_simp [hrs.ne', hα_pos.ne']
  rw [hbase_lhs, hbase_rhs] at hclaim
  have hdiv_pos : 0 < (rs + drs) / rs := div_pos (by linarith) hrs
  have hdiv'_pos : 0 < (rs' + drs) / rs' := div_pos (by linarith) hrs'_pos
  have hpow_ws := Real.rpow_lt_rpow hdiv_pos.le hclaim hws
  rw [← Real.rpow_mul hdiv'_pos.le] at hpow_ws
  change ((rs + drs) / rs) ^ ws < ((rs' + drs) / rs') ^ ws' at hpow_ws
  rw [Real.div_rpow (by linarith) hrs.le, Real.div_rpow (by linarith) hrs'_pos.le] at hpow_ws
  have hrs_w_pos : 0 < rs ^ ws := Real.rpow_pos_of_pos hrs ws
  have hrs'_w_pos : 0 < rs' ^ ws' := Real.rpow_pos_of_pos hrs'_pos ws'
  have hrt_sub_w_pos : 0 < (rt - drt) ^ wt := Real.rpow_pos_of_pos hrt_sub_pos wt
  have hratio_eq : (rs + drs) ^ ws / rs ^ ws = rt ^ wt / (rt - drt) ^ wt := by
    rw [div_eq_div_iff hrs_w_pos.ne' hrt_sub_w_pos.ne']
    linarith [htrade]
  rw [hratio_eq] at hpow_ws
  have hcross := (div_lt_div_iff₀ hrt_sub_w_pos hrs'_w_pos).mp hpow_ws
  linarith

/-- Single-asset buying invariant strict growth under scaling: if `drt > 0` of token `t` buys
`0 < drs < rs` of token `s`, and token `s` is scaled by `α > 1` (`rs' = α * rs`, `ws' = α * ws`),
then `(rs' - drs)^ws' * (rt + drt)^wt > rs'^ws' * rt^wt`. -/
theorem demm_singleProvide_buy_invariant_lt {rs rt ws wt drs drt α : ℝ}
    (hrs : 0 < rs) (hrt : 0 < rt) (hws : 0 < ws)
    (hdrs0 : 0 < drs) (hdrs1 : drs < rs) (hdrt : 0 < drt) (hα : 1 < α)
    (htrade : (rs - drs) ^ ws * (rt + drt) ^ wt = rs ^ ws * rt ^ wt) :
    let rs' := α * rs
    let ws' := α * ws
    rs' ^ ws' * rt ^ wt < (rs' - drs) ^ ws' * (rt + drt) ^ wt := by
  intro rs' ws'
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hrs'_pos : 0 < rs' := mul_pos hα_pos hrs
  have hrs_sub_pos : 0 < rs - drs := sub_pos.mpr hdrs1
  have hrs'_sub_pos : 0 < rs' - drs := by
    have : rs < rs' := lt_mul_of_one_lt_left hrs hα
    linarith
  have hA0 : 0 < drs / rs := div_pos hdrs0 hrs
  have hA1 : drs / rs < 1 := (div_lt_one hrs).mpr hdrs1
  have hclaim := one_sub_lt_one_sub_div_rpow hA0 hA1 hα
  have hbase_lhs : 1 - drs / rs = (rs - drs) / rs := by
    field_simp [hrs.ne']
  have hbase_rhs : 1 - (drs / rs) / α = (rs' - drs) / rs' := by
    dsimp only [rs']
    field_simp [hrs.ne', hα_pos.ne']
  rw [hbase_lhs, hbase_rhs] at hclaim
  have hdiv_pos : 0 < (rs - drs) / rs := div_pos hrs_sub_pos hrs
  have hdiv'_pos : 0 < (rs' - drs) / rs' := div_pos hrs'_sub_pos hrs'_pos
  have hpow_ws := Real.rpow_lt_rpow hdiv_pos.le hclaim hws
  rw [← Real.rpow_mul hdiv'_pos.le] at hpow_ws
  change ((rs - drs) / rs) ^ ws < ((rs' - drs) / rs') ^ ws' at hpow_ws
  rw [Real.div_rpow hrs_sub_pos.le hrs.le, Real.div_rpow hrs'_sub_pos.le hrs'_pos.le] at hpow_ws
  have hrs_w_pos : 0 < rs ^ ws := Real.rpow_pos_of_pos hrs ws
  have hrs'_w_pos : 0 < rs' ^ ws' := Real.rpow_pos_of_pos hrs'_pos ws'
  have hrt_add_w_pos : 0 < (rt + drt) ^ wt := Real.rpow_pos_of_pos (by linarith) wt
  have hratio_eq : (rs - drs) ^ ws / rs ^ ws = rt ^ wt / (rt + drt) ^ wt := by
    rw [div_eq_div_iff hrs_w_pos.ne' hrt_add_w_pos.ne']
    linarith [htrade]
  rw [hratio_eq] at hpow_ws
  have hcross := (div_lt_div_iff₀ hrt_add_w_pos hrs'_w_pos).mp hpow_ws
  linarith

/-- Helper inequality for output-side liquidity growth `α ≥ 1` on `q ∈ [0, 1]`:
`1 - q ≤ α * (1 - q ^ (1 / α))`. -/
private theorem one_sub_le_mul_one_sub_rpow_inv {q α : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα : 1 ≤ α) :
    1 - q ≤ α * (1 - q ^ (1 / α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  let u : ℝ := 1 - q ^ (1 / α)
  have hq_rpow_nonneg : 0 ≤ q ^ (1 / α) := Real.rpow_nonneg hq0 _
  have hq_rpow_le : q ^ (1 / α) ≤ 1 := Real.rpow_le_one hq0 hq1 (by positivity)
  have hs_ge : -1 ≤ -u := by
    dsimp only [u]
    linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs_ge hα
  have hrhs : (1 + -u) ^ α = q := by
    have h1 : 1 + -u = q ^ (1 / α) := by
      dsimp only [u]
      ring
    rw [h1, ← Real.rpow_mul hq0, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  rw [hrhs] at hbern
  dsimp only [u] at hbern ⊢
  linarith

/-- Strict helper inequality for output-side liquidity growth `α > 1` on `q ∈ (0, 1)`:
`1 - q < α * (1 - q ^ (1 / α))`. -/
private theorem one_sub_lt_mul_one_sub_rpow_inv {q α : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hα : 1 < α) :
    1 - q < α * (1 - q ^ (1 / α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let u : ℝ := 1 - q ^ (1 / α)
  have hq_rpow_pos : 0 < q ^ (1 / α) := Real.rpow_pos_of_pos hq0 _
  have hq_rpow_lt : q ^ (1 / α) < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hs_ge : -1 ≤ -u := by
    dsimp only [u]
    linarith
  have hs_ne : -u ≠ 0 := by
    dsimp only [u]
    linarith
  have hbern := one_add_mul_self_lt_rpow_one_add hs_ge hs_ne hα
  have hrhs : (1 + -u) ^ α = q := by
    have h1 : 1 + -u = q ^ (1 / α) := by
      dsimp only [u]
      ring
    rw [h1, ← Real.rpow_mul hq0.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  rw [hrhs] at hbern
  dsimp only [u] at hbern ⊢
  linarith

/-- Input-side ratio decay under liquidity provision `Δr_i ≥ 0`:
for `α_i = (r_i + Δr_i) / r_i ≥ 1` and `∂r_i ≥ 0`,
`((α_i r_i) / (α_i r_i + ∂r_i)) ^ α_i ≤ r_i / (r_i + ∂r_i)`. -/
private theorem input_ratio_rpow_le {ri dri αi : ℝ}
    (hri : 0 < ri) (hdri : 0 ≤ dri) (hαi : 1 ≤ αi) :
    ((αi * ri) / (αi * ri + dri)) ^ αi ≤ ri / (ri + dri) := by
  have hαi_pos : 0 < αi := zero_lt_one.trans_le hαi
  have hA_nonneg : 0 ≤ dri / ri := div_nonneg hdri hri.le
  have hclaim := one_add_le_one_add_div_rpow hA_nonneg hαi
  have hlhs : 1 + dri / ri = (ri + dri) / ri := by
    field_simp [hri.ne']
  have hrhs : 1 + (dri / ri) / αi = (αi * ri + dri) / (αi * ri) := by
    field_simp [hri.ne', hαi_pos.ne']
  rw [hlhs, hrhs] at hclaim
  have hpos1 : 0 < (ri + dri) / ri := div_pos (by linarith) hri
  have hpos2 : 0 < (αi * ri + dri) / (αi * ri) :=
    div_pos (by nlinarith) (mul_pos hαi_pos hri)
  have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 αi) hpos1).mpr hclaim
  rw [← Real.inv_rpow hpos2.le, inv_div, inv_div] at hinv
  exact hinv

/-- Strict input-side ratio decay when `∂r_i > 0` and `α_i > 1`:
`((α_i r_i) / (α_i r_i + ∂r_i)) ^ α_i < r_i / (r_i + ∂r_i)`. -/
private theorem input_ratio_rpow_lt {ri dri αi : ℝ}
    (hri : 0 < ri) (hdri : 0 < dri) (hαi : 1 < αi) :
    ((αi * ri) / (αi * ri + dri)) ^ αi < ri / (ri + dri) := by
  have hαi_pos : 0 < αi := zero_lt_one.trans hαi
  have hA_pos : 0 < dri / ri := div_pos hdri hri
  have hclaim := one_add_lt_one_add_div_rpow hA_pos hαi
  have hlhs : 1 + dri / ri = (ri + dri) / ri := by
    field_simp [hri.ne']
  have hrhs : 1 + (dri / ri) / αi = (αi * ri + dri) / (αi * ri) := by
    field_simp [hri.ne', hαi_pos.ne']
  rw [hlhs, hrhs] at hclaim
  have hpos1 : 0 < (ri + dri) / ri := div_pos (by linarith) hri
  have hpos2 : 0 < (αi * ri + dri) / (αi * ri) :=
    div_pos (by nlinarith) (mul_pos hαi_pos hri)
  have hinv := (inv_lt_inv₀ (Real.rpow_pos_of_pos hpos2 αi) hpos1).mpr hclaim
  rw [← Real.inv_rpow hpos2.le, inv_div, inv_div] at hinv
  exact hinv

/-- Algebraic factorization of `demmTradeOut χ i o ∂r_i`. -/
private theorem demmTradeOut_eq_mul_one_sub {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ))
    (i o : ι) (dr_i : ℝ) :
    demmTradeOut χ i o dr_i =
      χ.1 o * (1 - (χ.1 i / (χ.1 i + dr_i)) ^ (χ.2 i / χ.2 o)) := by
  simp only [demmTradeOut_def, cpmmTradeOut_def]
  ring

/-- Algebraic factorization of `demmTradeOut (demmProvide χ Δr) i o ∂r_i` in terms of the
liquidity growth factors `α_i = (r_i + Δr_i) / r_i` and `α_o = (r_o + Δr_o) / r_o`. -/
private theorem demmTradeOut_demmProvide_eq {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 ≤ dr i) (hdro_dep : 0 ≤ dr o)
    {dr_i : ℝ} (hdri : 0 ≤ dr_i) :
    let αi : ℝ := (χ.1 i + dr i) / χ.1 i
    let αo : ℝ := (χ.1 o + dr o) / χ.1 o
    demmTradeOut (demmProvide χ dr) i o dr_i =
      χ.1 o * (αo * (1 -
        ((((αi * χ.1 i) / (αi * χ.1 i + dr_i)) ^ αi) ^ (χ.2 i / χ.2 o)) ^ (1 / αo))) := by
  intro αi αo
  simp only [demmTradeOut_def, cpmmTradeOut_def, demmProvide_fst, demmProvide_snd,
    demmProvideReserves_apply, demmProvideWeights_apply]
  have hri : 0 < χ.1 i := hr.pos i
  have hro : 0 < χ.1 o := hr.pos o
  have hwo : 0 < χ.2 o := hw.pos o
  have hαi_pos : 0 < αi := div_pos (by linarith) hri
  have hαo_pos : 0 < αo := div_pos (by linarith) hro
  have hri' : χ.1 i + dr i = αi * χ.1 i := (div_mul_cancel₀ _ hri.ne').symm
  have hro' : χ.1 o + dr o = αo * χ.1 o := (div_mul_cancel₀ _ hro.ne').symm
  have hbase'_pos : 0 < (αi * χ.1 i) / (αi * χ.1 i + dr_i) :=
    div_pos (mul_pos hαi_pos hri) (by nlinarith)
  have hexp_eq :
      αi * (χ.2 i / χ.2 o) * (1 / αo) = (αi * χ.2 i) / (αo * χ.2 o) := by
    field_simp [hwo.ne', hαo_pos.ne']
  change (χ.1 o + dr o) - (χ.1 o + dr o) *
      (((χ.1 i + dr i) / (χ.1 i + dr i + dr_i)) ^ ((αi * χ.2 i) / (αo * χ.2 o))) =
    χ.1 o * (αo * (1 -
      ((((αi * χ.1 i) / (αi * χ.1 i + dr_i)) ^ αi) ^ (χ.2 i / χ.2 o)) ^ (1 / αo)))
  rw [hri', hro', ← Real.rpow_mul hbase'_pos.le, ← Real.rpow_mul hbase'_pos.le, hexp_eq]
  ring

/-- Local coordinate version of `demmTradeOut` inequality on `(i, o)` requiring non-negativity
only on `dr i` and `dr o`. -/
private theorem demmTradeOut_le_demmProvide_pair {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 ≤ dr i) (hdro_dep : 0 ≤ dr o) {dr_i : ℝ} (hdri : 0 ≤ dr_i) :
    demmTradeOut χ i o dr_i ≤ demmTradeOut (demmProvide χ dr) i o dr_i := by
  rw [demmTradeOut_eq_mul_one_sub,
    demmTradeOut_demmProvide_eq hr hw i o hdri_dep hdro_dep hdri]
  let αi : ℝ := (χ.1 i + dr i) / χ.1 i
  let αo : ℝ := (χ.1 o + dr o) / χ.1 o
  have hαi_ge : 1 ≤ αi := (le_div_iff₀ (hr.pos i)).mpr (by linarith)
  have hαo_ge : 1 ≤ αo := (le_div_iff₀ (hr.pos o)).mpr (by linarith)
  have hbase'_pos : 0 < (αi * χ.1 i) / (αi * χ.1 i + dr_i) :=
    div_pos (mul_pos (zero_lt_one.trans_le hαi_ge) (hr.pos i))
      (by nlinarith [hr.pos i, zero_lt_one.trans_le hαi_ge])
  have hbase_pos : 0 < χ.1 i / (χ.1 i + dr_i) := div_pos (hr.pos i) (by linarith [hr.pos i])
  have hbase_le_one : χ.1 i / (χ.1 i + dr_i) ≤ 1 :=
    (div_le_one (by linarith [hr.pos i])).mpr (by linarith)
  have hexp_pos : 0 < χ.2 i / χ.2 o := div_pos (hw.pos i) (hw.pos o)
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hbase'_pos.le αi)
    (input_ratio_rpow_le (hr.pos i) hdri hαi_ge) hexp_pos.le
  have hq0_le_one : (χ.1 i / (χ.1 i + dr_i)) ^ (χ.2 i / χ.2 o) ≤ 1 :=
    Real.rpow_le_one hbase_pos.le hbase_le_one hexp_pos.le
  have hout := one_sub_le_mul_one_sub_rpow_inv
    (Real.rpow_nonneg (Real.rpow_nonneg hbase'_pos.le αi) _)
    (hpow_le.trans hq0_le_one) hαo_ge
  dsimp only [αi, αo] at hpow_le hout
  exact mul_le_mul_of_nonneg_left (by linarith) (hr.pos o).le

/-- Selling-direction liquidity depth monotonicity: under DEMM, liquidity provision never decreases
swap output. For any pool state `χ = (r, w)` with positive reserves and weights, any non-negative
liquidity deposit `Δr ≥ 0`, any trading pair `(i, o)`, and any trade input `∂r_i ≥ 0`, the swap
output after liquidity provision is at least the swap output before liquidity provision. -/
theorem demmTradeOut_le_demmProvide {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hdr : ∀ t : ι, 0 ≤ dr t) (i o : ι) {dr_i : ℝ} (hdri : 0 ≤ dr_i) :
    demmTradeOut χ i o dr_i ≤ demmTradeOut (demmProvide χ dr) i o dr_i :=
  demmTradeOut_le_demmProvide_pair hr hw i o (hdr i) (hdr o) hdri

/-- Strict selling-direction price-impact improvement when the input token `i` receives positive
additional liquidity `Δr_i > 0` (`Δr_o ≥ 0`, `∂r_i > 0`). -/
theorem demmTradeOut_lt_demmProvide_of_pos_in {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 < dr i) (hdro_dep : 0 ≤ dr o) {dr_i : ℝ} (hdri : 0 < dr_i) :
    demmTradeOut χ i o dr_i < demmTradeOut (demmProvide χ dr) i o dr_i := by
  rw [demmTradeOut_eq_mul_one_sub,
    demmTradeOut_demmProvide_eq hr hw i o hdri_dep.le hdro_dep hdri.le]
  let αi : ℝ := (χ.1 i + dr i) / χ.1 i
  let αo : ℝ := (χ.1 o + dr o) / χ.1 o
  have hαi_gt : 1 < αi := (one_lt_div (hr.pos i)).mpr (by linarith)
  have hαo_ge : 1 ≤ αo := (le_div_iff₀ (hr.pos o)).mpr (by linarith)
  have hbase'_pos : 0 < (αi * χ.1 i) / (αi * χ.1 i + dr_i) :=
    div_pos (mul_pos (zero_lt_one.trans hαi_gt) (hr.pos i))
      (by nlinarith [hr.pos i, zero_lt_one.trans hαi_gt])
  have hbase_pos : 0 < χ.1 i / (χ.1 i + dr_i) := div_pos (hr.pos i) (by linarith [hr.pos i])
  have hbase_le_one : χ.1 i / (χ.1 i + dr_i) ≤ 1 :=
    (div_le_one (by linarith [hr.pos i])).mpr (by linarith)
  have hexp_pos : 0 < χ.2 i / χ.2 o := div_pos (hw.pos i) (hw.pos o)
  have hpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase'_pos.le αi)
    (input_ratio_rpow_lt (hr.pos i) hdri hαi_gt) hexp_pos
  have hq0_le_one : (χ.1 i / (χ.1 i + dr_i)) ^ (χ.2 i / χ.2 o) ≤ 1 :=
    Real.rpow_le_one hbase_pos.le hbase_le_one hexp_pos.le
  have hout := one_sub_le_mul_one_sub_rpow_inv
    (Real.rpow_nonneg (Real.rpow_nonneg hbase'_pos.le αi) _)
    (hpow_lt.le.trans hq0_le_one) hαo_ge
  dsimp only [αi, αo] at hpow_lt hout
  exact mul_lt_mul_of_pos_left (by linarith) (hr.pos o)

/-- Strict selling-direction price-impact improvement when the output token `o` receives positive
additional liquidity `Δr_o > 0` (`Δr_i ≥ 0`, `∂r_i > 0`). -/
theorem demmTradeOut_lt_demmProvide_of_pos_out {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 ≤ dr i) (hdro_dep : 0 < dr o) {dr_i : ℝ} (hdri : 0 < dr_i) :
    demmTradeOut χ i o dr_i < demmTradeOut (demmProvide χ dr) i o dr_i := by
  rw [demmTradeOut_eq_mul_one_sub,
    demmTradeOut_demmProvide_eq hr hw i o hdri_dep hdro_dep.le hdri.le]
  let αi : ℝ := (χ.1 i + dr i) / χ.1 i
  let αo : ℝ := (χ.1 o + dr o) / χ.1 o
  have hαi_ge : 1 ≤ αi := (le_div_iff₀ (hr.pos i)).mpr (by linarith)
  have hαo_gt : 1 < αo := (one_lt_div (hr.pos o)).mpr (by linarith)
  have hbase'_pos : 0 < (αi * χ.1 i) / (αi * χ.1 i + dr_i) :=
    div_pos (mul_pos (zero_lt_one.trans_le hαi_ge) (hr.pos i))
      (by nlinarith [hr.pos i, zero_lt_one.trans_le hαi_ge])
  have hbase_pos : 0 < χ.1 i / (χ.1 i + dr_i) := div_pos (hr.pos i) (by linarith [hr.pos i])
  have hbase_lt_one : χ.1 i / (χ.1 i + dr_i) < 1 :=
    (div_lt_one (by linarith [hr.pos i])).mpr (by linarith)
  have hexp_pos : 0 < χ.2 i / χ.2 o := div_pos (hw.pos i) (hw.pos o)
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hbase'_pos.le αi)
    (input_ratio_rpow_le (hr.pos i) hdri.le hαi_ge) hexp_pos.le
  have hq0_lt_one : (χ.1 i / (χ.1 i + dr_i)) ^ (χ.2 i / χ.2 o) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt_one hexp_pos
  have hout := one_sub_lt_mul_one_sub_rpow_inv
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hbase'_pos αi) _)
    (hpow_le.trans_lt hq0_lt_one) hαo_gt
  dsimp only [αi, αo] at hpow_le hout
  exact mul_lt_mul_of_pos_left (by linarith) (hr.pos o)

/-! ### Dual Buying-Direction Price Impact (`demmTradeIn`) -/

private theorem demmTradeIn_nonneg_at {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {i o : ι} (hri : 0 < χ.1 i) (hwi : 0 < χ.2 i) (hwo : 0 < χ.2 o)
    {dr_o : ℝ} (h1 : dr_o < χ.1 o) (h0 : 0 ≤ dr_o) :
    0 ≤ demmTradeIn χ i o dr_o := by
  rw [demmTradeIn_def]
  have hsub : 0 < χ.1 o - dr_o := sub_pos.mpr h1
  have hratio : 1 ≤ χ.1 o / (χ.1 o - dr_o) := (one_le_div hsub).mpr (by linarith)
  have hexp : 0 ≤ χ.2 o / χ.2 i := div_nonneg hwo.le hwi.le
  exact mul_nonneg hri.le (sub_nonneg.mpr (Real.one_le_rpow hratio hexp))

private theorem demmTradeIn_pos_at {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {i o : ι} (hri : 0 < χ.1 i) (hwi : 0 < χ.2 i) (hwo : 0 < χ.2 o)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < χ.1 o) :
    0 < demmTradeIn χ i o dr_o := by
  rw [demmTradeIn_def]
  have hsub : 0 < χ.1 o - dr_o := sub_pos.mpr h1
  have hratio : 1 < χ.1 o / (χ.1 o - dr_o) := (one_lt_div hsub).mpr (by linarith)
  have hexp : 0 < χ.2 o / χ.2 i := div_pos hwo hwi
  exact mul_pos hri (sub_pos.mpr (Real.one_lt_rpow hratio hexp))

private theorem demmTradeOut_demmTradeIn_at {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {i o : ι} (hri : 0 < χ.1 i) (hro : 0 < χ.1 o) (hwi : 0 < χ.2 i) (hwo : 0 < χ.2 o)
    {dr_o : ℝ} (h1 : dr_o < χ.1 o) :
    demmTradeOut χ i o (demmTradeIn χ i o dr_o) = dr_o := by
  rw [demmTradeOut_def, cpmmTradeOut_def, demmTradeIn_def]
  have hsub : 0 < χ.1 o - dr_o := sub_pos.mpr h1
  have hB : 0 < χ.1 o / (χ.1 o - dr_o) := div_pos hro hsub
  set B : ℝ := χ.1 o / (χ.1 o - dr_o)
  set A : ℝ := B ^ (χ.2 o / χ.2 i)
  have hA : 0 < A := Real.rpow_pos_of_pos hB _
  have hadd : χ.1 i + χ.1 i * (A - 1) = χ.1 i * A := by ring
  have hdiv : χ.1 i / (χ.1 i * A) = A⁻¹ := by
    field_simp [hri.ne', hA.ne']
  have hrpow_inv : (A⁻¹) ^ (χ.2 i / χ.2 o) = B⁻¹ := by
    rw [Real.inv_rpow hA.le]
    dsimp only [A]
    rw [← Real.rpow_mul hB.le]
    have hexp : (χ.2 o / χ.2 i) * (χ.2 i / χ.2 o) = 1 := by
      field_simp [hwi.ne', hwo.ne']
    rw [hexp, Real.rpow_one]
  rw [hadd, hdiv, hrpow_inv]
  dsimp only [B]
  rw [inv_div]
  field_simp [hro.ne']
  ring

private theorem demmTradeOut_strictMono_at {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {i o : ι} (hri : 0 < χ.1 i) (hro : 0 < χ.1 o) (hwi : 0 < χ.2 i) (hwo : 0 < χ.2 o)
    {x y : ℝ} (hx : 0 < χ.1 i + x) (hxy : x < y) :
    demmTradeOut χ i o x < demmTradeOut χ i o y := by
  rw [demmTradeOut_eq_mul_one_sub, demmTradeOut_eq_mul_one_sub]
  have hy : 0 < χ.1 i + y := by linarith
  have hdiv_lt : χ.1 i / (χ.1 i + y) < χ.1 i / (χ.1 i + x) :=
    div_lt_div_of_pos_left hri hx (by linarith)
  have hexp : 0 < χ.2 i / χ.2 o := div_pos hwi hwo
  have hrpow_lt := Real.rpow_lt_rpow (div_pos hri hy).le hdiv_lt hexp
  exact mul_lt_mul_of_pos_left (by linarith) hro

/-- Buying zero output requires zero input. -/
theorem demmTradeIn_zero {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (hro : 0 < χ.1 o) :
    demmTradeIn χ i o 0 = 0 := by
  rw [demmTradeIn_def, sub_zero, div_self hro.ne', Real.one_rpow, sub_self, mul_zero]

/-- Buying `0 ≤ ∂r_o < r_o` of token `o` requires non-negative input `demmTradeIn ≥ 0`. -/
theorem demmTradeIn_nonneg {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {dr_o : ℝ} (h0 : 0 ≤ dr_o) (h1 : dr_o < χ.1 o) :
    0 ≤ demmTradeIn χ i o dr_o :=
  demmTradeIn_nonneg_at (hr.pos i) (hw.pos i) (hw.pos o) h1 h0

/-- Buying `0 < ∂r_o < r_o` of token `o` requires strictly positive input `demmTradeIn > 0`. -/
theorem demmTradeIn_pos {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < χ.1 o) :
    0 < demmTradeIn χ i o dr_o :=
  demmTradeIn_pos_at (hr.pos i) (hw.pos i) (hw.pos o) h0 h1

/-- Right-inverse property: supplying `demmTradeIn χ i o dr_o` of token `i` yields `dr_o` of
token `o`. -/
theorem demmTradeOut_demmTradeIn {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {dr_o : ℝ} (h1 : dr_o < χ.1 o) :
    demmTradeOut χ i o (demmTradeIn χ i o dr_o) = dr_o :=
  demmTradeOut_demmTradeIn_at (hr.pos i) (hr.pos o) (hw.pos i) (hw.pos o) h1

/-- Left-inverse property: buying `demmTradeOut χ i o dr_i` of token `o` requires `dr_i` of
token `i`. -/
theorem demmTradeIn_demmTradeOut {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {dr_i : ℝ} (hdr : 0 < χ.1 i + dr_i) :
    demmTradeIn χ i o (demmTradeOut χ i o dr_i) = dr_i := by
  rw [demmTradeIn_def, demmTradeOut_def, cpmmTradeOut_sub_from_reserve]
  have hri : 0 < χ.1 i := hr.pos i
  have hro : 0 < χ.1 o := hr.pos o
  have hdiv_pos : 0 < χ.1 i / (χ.1 i + dr_i) := div_pos hri hdr
  set B : ℝ := χ.1 i / (χ.1 i + dr_i)
  set A : ℝ := B ^ (χ.2 i / χ.2 o)
  have hA : 0 < A := Real.rpow_pos_of_pos hdiv_pos _
  have hdiv : χ.1 o / (χ.1 o * A) = A⁻¹ := by
    field_simp [hro.ne', hA.ne']
  have hrpow_inv : (A⁻¹) ^ (χ.2 o / χ.2 i) = B⁻¹ := by
    rw [Real.inv_rpow hA.le]
    dsimp only [A]
    rw [← Real.rpow_mul hdiv_pos.le]
    have hexp : (χ.2 i / χ.2 o) * (χ.2 o / χ.2 i) = 1 := by
      field_simp [hw.ne_zero i, hw.ne_zero o]
    rw [hexp, Real.rpow_one]
  rw [hdiv, hrpow_inv]
  dsimp only [B]
  rw [inv_div]
  field_simp [hri.ne']
  ring

/-- `demmTradeOut χ i o` is strictly increasing in the input amount `x` for `χ.1 i + x > 0`. -/
theorem demmTradeOut_strictMono {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {x y : ℝ} (hx : 0 < χ.1 i + x) (hxy : x < y) :
    demmTradeOut χ i o x < demmTradeOut χ i o y :=
  demmTradeOut_strictMono_at (hr.pos i) (hr.pos o) (hw.pos i) (hw.pos o) hx hxy

/-- Monotonicity of `demmTradeOut χ i o` for `x ≤ y` when `0 < χ.1 i + x`. -/
theorem demmTradeOut_mono {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {x y : ℝ} (hx : 0 < χ.1 i + x) (hxy : x ≤ y) :
    demmTradeOut χ i o x ≤ demmTradeOut χ i o y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (demmTradeOut_strictMono hr hw i o hx hlt).le

private theorem demmProvide_coord_pos {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)} {dr : ι → ℝ}
    (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) {t : ι} (hdr : 0 ≤ dr t) :
    0 < (demmProvide χ dr).1 t ∧ 0 < (demmProvide χ dr).2 t := by
  have hrt' : 0 < (demmProvide χ dr).1 t := by
    rw [demmProvide_fst, demmProvideReserves_apply]
    linarith [hr.pos t]
  have hwt' : 0 < (demmProvide χ dr).2 t := by
    rw [demmProvide_snd, demmProvideWeights_apply]
    exact mul_pos (div_pos (by simpa using hrt') (hr.pos t)) (hw.pos t)
  exact ⟨hrt', hwt'⟩

/-- Buying-direction liquidity depth monotonicity: liquidity provision (`Δr ≥ 0`) never increases
the input `demmTradeIn` required to buy a fixed quantity `0 ≤ ∂r_o < r_o` of token `o`. -/
theorem demmTradeIn_demmProvide_le {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hdr : ∀ t : ι, 0 ≤ dr t) (i o : ι) {dr_o : ℝ} (h0 : 0 ≤ dr_o) (h1 : dr_o < χ.1 o) :
    demmTradeIn (demmProvide χ dr) i o dr_o ≤ demmTradeIn χ i o dr_o := by
  obtain ⟨hri', hwi'⟩ := demmProvide_coord_pos hr hw (hdr i)
  obtain ⟨hro', hwo'⟩ := demmProvide_coord_pos hr hw (hdr o)
  have h1' : dr_o < (demmProvide χ dr).1 o := by
    rw [demmProvide_fst, demmProvideReserves_apply]
    linarith [hdr o]
  have hx0 : 0 ≤ demmTradeIn χ i o dr_o := demmTradeIn_nonneg hr hw i o h0 h1
  have hle_out := demmTradeOut_le_demmProvide hr hw hdr i o hx0
  have heq : demmTradeOut χ i o (demmTradeIn χ i o dr_o) = dr_o :=
    demmTradeOut_demmTradeIn hr hw i o h1
  have heq' : demmTradeOut (demmProvide χ dr) i o (demmTradeIn (demmProvide χ dr) i o dr_o) =
      dr_o :=
    demmTradeOut_demmTradeIn_at hri' hro' hwi' hwo' h1'
  by_contra hlt
  push Not at hlt
  have hstrict := demmTradeOut_strictMono_at hri' hro' hwi' hwo'
    (by linarith) hlt
  linarith

/-- Strict buying-direction price-impact improvement when `0 < ∂r_o < r_o` and input token `i`
receives positive additional liquidity `Δr_i > 0` (`Δr_o ≥ 0`). -/
theorem demmTradeIn_demmProvide_lt_of_pos_in {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 < dr i) (hdro_dep : 0 ≤ dr o)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < χ.1 o) :
    demmTradeIn (demmProvide χ dr) i o dr_o < demmTradeIn χ i o dr_o := by
  obtain ⟨hri', hwi'⟩ := demmProvide_coord_pos hr hw hdri_dep.le
  obtain ⟨hro', hwo'⟩ := demmProvide_coord_pos hr hw hdro_dep
  have h1' : dr_o < (demmProvide χ dr).1 o := by
    rw [demmProvide_fst, demmProvideReserves_apply]
    linarith
  have hx_pos : 0 < demmTradeIn χ i o dr_o := demmTradeIn_pos hr hw i o h0 h1
  have hlt_out := demmTradeOut_lt_demmProvide_of_pos_in hr hw i o hdri_dep hdro_dep hx_pos
  have heq : demmTradeOut χ i o (demmTradeIn χ i o dr_o) = dr_o :=
    demmTradeOut_demmTradeIn hr hw i o h1
  have heq' : demmTradeOut (demmProvide χ dr) i o (demmTradeIn (demmProvide χ dr) i o dr_o) =
      dr_o :=
    demmTradeOut_demmTradeIn_at hri' hro' hwi' hwo' h1'
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hlt
  · rw [← hEq] at heq'
    linarith
  · have hstrict := demmTradeOut_strictMono_at hri' hro' hwi' hwo'
      (by linarith) hlt
    linarith

/-- Strict buying-direction price-impact improvement when `0 < ∂r_o < r_o` and output token `o`
receives positive additional liquidity `Δr_o > 0` (`Δr_i ≥ 0`). -/
theorem demmTradeIn_demmProvide_lt_of_pos_out {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (i o : ι) (hdri_dep : 0 ≤ dr i) (hdro_dep : 0 < dr o)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < χ.1 o) :
    demmTradeIn (demmProvide χ dr) i o dr_o < demmTradeIn χ i o dr_o := by
  obtain ⟨hri', hwi'⟩ := demmProvide_coord_pos hr hw hdri_dep
  obtain ⟨hro', hwo'⟩ := demmProvide_coord_pos hr hw hdro_dep.le
  have h1' : dr_o < (demmProvide χ dr).1 o := by
    rw [demmProvide_fst, demmProvideReserves_apply]
    linarith
  have hx_pos : 0 < demmTradeIn χ i o dr_o := demmTradeIn_pos hr hw i o h0 h1
  have hlt_out := demmTradeOut_lt_demmProvide_of_pos_out hr hw i o hdri_dep hdro_dep hx_pos
  have heq : demmTradeOut χ i o (demmTradeIn χ i o dr_o) = dr_o :=
    demmTradeOut_demmTradeIn hr hw i o h1
  have heq' : demmTradeOut (demmProvide χ dr) i o (demmTradeIn (demmProvide χ dr) i o dr_o) =
      dr_o :=
    demmTradeOut_demmTradeIn_at hri' hro' hwi' hwo' h1'
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hlt
  · rw [← hEq] at heq'
    linarith
  · have hstrict := demmTradeOut_strictMono_at hri' hro' hwi' hwo'
      (by linarith) hlt
    linarith

/-! ### Converse on Liquidity Withdrawal -/

/-- Re-depositing the tokens withdrawn by `demmWithdraw χ dw` via `demmProvide` restores the
original DEMM pool state `χ`. -/
theorem demmProvide_demmWithdraw_cancel {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw)) :
    let dr := demmWithdrawnTokens χ.1 χ.2 dw
    demmProvide (demmWithdraw χ dw) dr = χ := by
  intro dr
  refine Prod.ext ?_ ?_
  · ext t
    simp only [demmProvide_fst, demmWithdraw_fst, demmProvideReserves_apply]
    exact demmWithdrawReserves_add_withdrawnTokens χ.1 χ.2 dw (hw.ne_zero t)
  · ext t
    simp only [demmProvide_snd, demmWithdraw_fst, demmWithdraw_snd, demmProvideWeights_apply,
      demmWithdrawReserves_apply, demmWithdrawWeights_apply, dr, demmWithdrawnTokens_apply]
    have hrt : χ.1 t ≠ 0 := hr.ne_zero t
    have hwt : χ.2 t ≠ 0 := hw.ne_zero t
    have hwt' : χ.2 t - dw t ≠ 0 := by simpa only [demmWithdrawWeights_apply] using hw'.ne_zero t
    field_simp [hrt, hwt, hwt']
    ring

private theorem demmWithdrawnTokens_nonneg {ι : Type*} {r w dw : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) {t : ι} (hdw : 0 ≤ dw t) :
    0 ≤ demmWithdrawnTokens r w dw t := by
  rw [demmWithdrawnTokens_apply]
  exact mul_nonneg (hr.pos t).le (div_nonneg hdw (hw.pos t).le)

private theorem demmWithdrawnTokens_pos {ι : Type*} {r w dw : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) {t : ι} (hdw : 0 < dw t) :
    0 < demmWithdrawnTokens r w dw t := by
  rw [demmWithdrawnTokens_apply]
  exact mul_pos (hr.pos t) (div_pos hdw (hw.pos t))

/-- Selling-direction withdrawal converse: for any non-negative LP redemption `0 ≤ Δw_t < w_t` and
input `∂r_i ≥ 0`, the swap output after liquidity withdrawal is at most the swap output before
withdrawal. -/
theorem demmTradeOut_demmWithdraw_le {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hdw : ∀ t : ι, 0 ≤ dw t) (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) {dr_i : ℝ} (hdri : 0 ≤ dr_i) :
    demmTradeOut (demmWithdraw χ dw) i o dr_i ≤ demmTradeOut χ i o dr_i := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hle := demmTradeOut_le_demmProvide hr' hw''
    (fun t => demmWithdrawnTokens_nonneg hr hw (hdw t)) i o hdri
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hle

/-- Strict withdrawal converse (selling direction) when input token `i` has `Δw_i > 0`
(`Δw_o ≥ 0`, `∂r_i > 0`). -/
theorem demmTradeOut_demmWithdraw_lt_of_pos_in {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) (hdwi : 0 < dw i) (hdwo : 0 ≤ dw o) {dr_i : ℝ} (hdri : 0 < dr_i) :
    demmTradeOut (demmWithdraw χ dw) i o dr_i < demmTradeOut χ i o dr_i := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hlt := demmTradeOut_lt_demmProvide_of_pos_in hr' hw'' i o
    (demmWithdrawnTokens_pos hr hw hdwi)
    (demmWithdrawnTokens_nonneg hr hw hdwo) hdri
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hlt

/-- Strict withdrawal converse (selling direction) when output token `o` has `Δw_o > 0`
(`Δw_i ≥ 0`, `∂r_i > 0`). -/
theorem demmTradeOut_demmWithdraw_lt_of_pos_out {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) (hdwi : 0 ≤ dw i) (hdwo : 0 < dw o) {dr_i : ℝ} (hdri : 0 < dr_i) :
    demmTradeOut (demmWithdraw χ dw) i o dr_i < demmTradeOut χ i o dr_i := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hlt := demmTradeOut_lt_demmProvide_of_pos_out hr' hw'' i o
    (demmWithdrawnTokens_nonneg hr hw hdwi)
    (demmWithdrawnTokens_pos hr hw hdwo) hdri
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hlt

/-- Buying-direction withdrawal converse: withdrawing liquidity (`0 ≤ Δw_t < w_t`) never decreases
the input `demmTradeIn` required to buy `0 ≤ ∂r_o < r'_o` of token `o`. -/
theorem demmTradeIn_le_demmWithdraw {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hdw : ∀ t : ι, 0 ≤ dw t) (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) {dr_o : ℝ} (h0 : 0 ≤ dr_o) (h1 : dr_o < (demmWithdraw χ dw).1 o) :
    demmTradeIn χ i o dr_o ≤ demmTradeIn (demmWithdraw χ dw) i o dr_o := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hle := demmTradeIn_demmProvide_le hr' hw''
    (fun t => demmWithdrawnTokens_nonneg hr hw (hdw t)) i o h0 h1
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hle

/-- Strict withdrawal converse (buying direction) when `0 < ∂r_o < r'_o` and input token `i` has
`Δw_i > 0` (`Δw_o ≥ 0`). -/
theorem demmTradeIn_lt_demmWithdraw_of_pos_in {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) (hdwi : 0 < dw i) (hdwo : 0 ≤ dw o)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < (demmWithdraw χ dw).1 o) :
    demmTradeIn χ i o dr_o < demmTradeIn (demmWithdraw χ dw) i o dr_o := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hlt := demmTradeIn_demmProvide_lt_of_pos_in hr' hw'' i o
    (demmWithdrawnTokens_pos hr hw hdwi)
    (demmWithdrawnTokens_nonneg hr hw hdwo) h0 h1
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hlt

/-- Strict withdrawal converse (buying direction) when `0 < ∂r_o < r'_o` and output token `o` has
`Δw_o > 0` (`Δw_i ≥ 0`). -/
theorem demmTradeIn_lt_demmWithdraw_of_pos_out {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dw : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw))
    (i o : ι) (hdwi : 0 ≤ dw i) (hdwo : 0 < dw o)
    {dr_o : ℝ} (h0 : 0 < dr_o) (h1 : dr_o < (demmWithdraw χ dw).1 o) :
    demmTradeIn χ i o dr_o < demmTradeIn (demmWithdraw χ dw) i o dr_o := by
  have hr' : IsPositiveVec (demmWithdraw χ dw).1 := by
    simpa only [demmWithdraw_fst] using demmWithdrawReserves_isPositiveVec hr hw hw'
  have hw'' : IsPositiveVec (demmWithdraw χ dw).2 := by
    simpa only [demmWithdraw_snd] using hw'
  have hlt := demmTradeIn_demmProvide_lt_of_pos_out hr' hw'' i o
    (demmWithdrawnTokens_nonneg hr hw hdwi)
    (demmWithdrawnTokens_pos hr hw hdwo) h0 h1
  simpa only [demmProvide_demmWithdraw_cancel hr hw hw'] using hlt

/-! ### One-Sided Liquidity Provision and Exchange Rate Verification -/

/-- Verification of one-sided liquidity provision and strict exchange-rate bounds:
1. Carol initializes `χ = ((40, 8), (1, 1))`, which is exponent-balanced at `($2, $10)`.
2. Dave one-sidedly provides `8` token `t` (`Δr = (0, 8)`), shifting the pool to
   `χ' = ((40, 16), (1, 2))`, which remains exponent-balanced at `($2, $10)`.
3. For every positive trade volume `v > 0`, both trading directions (`s → t` and `t → s`)
   satisfy the strict ordering `demmTradeOut χ < demmTradeOut χ' < market_price_output`. -/
theorem example4_3_verification :
    let carolDeposit : Fin 2 → ℝ := ![40, 8]
    let daveDeposit : Fin 2 → ℝ := ![0, 8]
    let χ := demmInitialize carolDeposit
    let χ' := demmProvide χ daveDeposit
    let p : Fin 2 → ℝ := ![2, 10]
    IsExponentBalanced χ.1 χ.2 p ∧
    χ'.1 0 = 40 ∧ χ'.1 1 = 16 ∧ χ'.2 0 = 1 ∧ χ'.2 1 = 2 ∧
    IsExponentBalanced χ'.1 χ'.2 p ∧
    (∀ v : ℝ, 0 < v →
      demmTradeOut χ 0 1 v < demmTradeOut χ' 0 1 v ∧
      demmTradeOut χ' 0 1 v < v * (p 0 / p 1)) ∧
    (∀ v : ℝ, 0 < v →
      demmTradeOut χ 1 0 v < demmTradeOut χ' 1 0 v ∧
      demmTradeOut χ' 1 0 v < v * (p 1 / p 0)) := by
  intro carolDeposit daveDeposit χ χ' p
  have hr : IsPositiveVec χ.1 := isPositiveVec_iff.mpr fun t => by
    fin_cases t <;> norm_num [χ, demmInitialize_fst, carolDeposit]
  have hw : IsPositiveVec χ.2 := by
    rw [show χ.2 = demmInitialLP (Fin 2) by simp [χ, demmInitialize_snd, demmInitialLP_def]]
    exact demmInitialLP_isPositiveVec (Fin 2)
  have hr' : IsPositiveVec (demmProvideReserves χ.1 daveDeposit) :=
    isPositiveVec_iff.mpr fun t => by
      fin_cases t <;>
        norm_num [χ, demmProvideReserves_apply, demmInitialize_fst, carolDeposit, daveDeposit]
  have heb0 : IsExponentBalanced χ.1 χ.2 p := by
    rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨hw, 80, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ, p, demmInitialize_fst, demmInitialize_snd, carolDeposit]
  have heb' : IsExponentBalanced χ'.1 χ'.2 p := by
    simpa only [← demmProvide_fst, ← demmProvide_snd] using
      demmProvide_isExponentBalanced hr hr' heb0
  have hχ'0 : χ'.1 0 = 40 := by
    norm_num [χ', χ, demmProvide_fst, demmProvideReserves_apply, demmInitialize_fst,
      carolDeposit, daveDeposit]
  have hχ'1 : χ'.1 1 = 16 := by
    norm_num [χ', χ, demmProvide_fst, demmProvideReserves_apply, demmInitialize_fst,
      carolDeposit, daveDeposit]
  have hχ'w0 : χ'.2 0 = 1 := by
    norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, carolDeposit, daveDeposit]
  have hχ'w1 : χ'.2 1 = 2 := by
    norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, carolDeposit, daveDeposit]
  refine ⟨heb0, hχ'0, hχ'1, hχ'w0, hχ'w1, heb', ?_, ?_⟩
  · intro v hv
    refine ⟨demmTradeOut_lt_demmProvide_of_pos_out hr hw 0 1
      (by norm_num [daveDeposit])
      (by norm_num [daveDeposit]) hv, ?_⟩
    rw [demmTradeOut_def, cpmmTradeOut_def, hχ'0, hχ'1, hχ'w0, hχ'w1]
    have hp_ratio : p 0 / p 1 = 1 / 5 := by
      norm_num [p]
    rw [hp_ratio]
    by_cases hv80 : 80 ≤ v
    · have hlt16 : 16 - 16 * (40 / (40 + v)) ^ ((1 : ℝ) / 2) < 16 := by
        have hpos : 0 < 16 * (40 / (40 + v)) ^ ((1 : ℝ) / 2) :=
          mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos (by norm_num) (by linarith)) _)
        linarith
      linarith
    · push Not at hv80
      have h1v_pos : 0 < 1 - v / 80 := by linarith
      have hsq_lt : (1 - v / 80) ^ (2 : ℝ) < 40 / (40 + v) := by
        rw [Real.rpow_two, lt_div_iff₀ (by linarith)]
        have hpoly : (1 - v / 80) ^ 2 * (40 + v) =
            40 - 3 / 160 * v ^ 2 + 1 / 6400 * v ^ 3 := by ring
        nlinarith [sq_nonneg v]
      have hrpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg h1v_pos.le 2)
        hsq_lt (by norm_num : (0 : ℝ) < 1 / 2)
      have hback : ((1 - v / 80) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 - v / 80 := by
        rw [← Real.rpow_mul h1v_pos.le]
        norm_num
      rw [hback] at hrpow_lt
      linarith
  · intro v hv
    refine ⟨demmTradeOut_lt_demmProvide_of_pos_in hr hw 1 0
      (by norm_num [daveDeposit])
      (by norm_num [daveDeposit]) hv, ?_⟩
    rw [demmTradeOut_def, cpmmTradeOut_def, hχ'0, hχ'1, hχ'w0, hχ'w1]
    have hp_ratio : p 1 / p 0 = 5 := by
      norm_num [p]
    rw [hp_ratio, show (2 : ℝ) / 1 = (2 : ℝ) by norm_num, Real.rpow_two]
    have hden : (16 + v) ^ 2 > 0 := sq_pos_of_pos (by linarith)
    rw [show 40 - 40 * (16 / (16 + v)) ^ 2 = (1280 * v + 40 * v ^ 2) / (16 + v) ^ 2 by
      field_simp [ (by linarith : 16 + v ≠ 0) ]; ring]
    rw [div_lt_iff₀ hden]
    nlinarith [sq_nonneg v]

/-! ### Transaction Fees -/

/-- The fee-adjusted exchange is executed as if the trader only puts in `ρ ∂r_i` of token `i`. -/
theorem demmFeeTradeOut_eq_cpmmTradeOut_mul {ι : Type*} (r w : ι → ℝ) (i o : ι)
    (ρ dr_i : ℝ) :
    demmFeeTradeOut r w i o ρ dr_i = cpmmTradeOut r w i o (ρ * dr_i) := by
  rw [demmFeeTradeOut_def, cpmmTradeOut_def]

/-- Equivalence between taxing the incoming token by `(1 - ρ) ∂r_i` and accepting the full `∂r_i`
while withholding `demmWithheldOutputFee` of outgoing token `o`. -/
theorem demmFeeTradeOut_eq_sub_withheldOutputFee {ι : Type*} (r w : ι → ℝ) (i o : ι)
    (ρ dr_i : ℝ) :
    demmFeeTradeOut r w i o ρ dr_i =
      cpmmTradeOut r w i o dr_i - demmWithheldOutputFee r w i o ρ dr_i := by
  rw [demmFeeTradeOut_def, cpmmTradeOut_def, demmWithheldOutputFee_def]
  ring

/-- For `0 ≤ ρ < 1` and `∂r_i > 0`, the withheld outgoing token fee is strictly positive. -/
theorem demmWithheldOutputFee_pos {ι : Type*} {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (i o : ι)
    {ρ dr_i : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hdri : 0 < dr_i) :
    0 < demmWithheldOutputFee r w i o ρ dr_i := by
  rw [demmWithheldOutputFee_def]
  have hri : 0 < r i := hr.pos i
  have hro : 0 < r o := hr.pos o
  have hexp : 0 < w i / w o := div_pos (hw.pos i) (hw.pos o)
  have hden_ρ : 0 < r i + ρ * dr_i := by nlinarith
  have hden_1 : 0 < r i + dr_i := by linarith
  have hlt_den : r i + ρ * dr_i < r i + dr_i := by nlinarith
  have hdiv_lt : r i / (r i + dr_i) < r i / (r i + ρ * dr_i) :=
    div_lt_div_of_pos_left hri hden_ρ hlt_den
  have hrpow_lt :
      (r i / (r i + dr_i)) ^ (w i / w o) < (r i / (r i + ρ * dr_i)) ^ (w i / w o) :=
    Real.rpow_lt_rpow (div_pos hri hden_1).le hdiv_lt hexp
  nlinarith

/-- For `0 ≤ ρ < 1` and `∂r_i > 0`, the fee-adjusted output `demmFeeTradeOut` is strictly less
than the zero-fee swap output `cpmmTradeOut`. -/
theorem demmFeeTradeOut_lt_cpmmTradeOut {ι : Type*} {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (i o : ι)
    {ρ dr_i : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hdri : 0 < dr_i) :
    demmFeeTradeOut r w i o ρ dr_i < cpmmTradeOut r w i o dr_i := by
  rw [demmFeeTradeOut_eq_sub_withheldOutputFee]
  linarith [demmWithheldOutputFee_pos hr hw i o hρ0 hρ1 hdri]

/-- Two-token invariant scaling under a fee-adjusted swap where the full `∂r_i` enters token `i`
and only `demmFeeTradeOut r w i o ρ ∂r_i` leaves token `o`:
`(r_i + ∂r_i)^{w_i} (r_o - ∂r_o)^{w_o} =
  ((r_i + ∂r_i) / (r_i + ρ ∂r_i))^{w_i} (r_i^{w_i} r_o^{w_o})`. -/
theorem demmFeeTrade_two_token_factor {ι : Type*} {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (i o : ι)
    {ρ dr_i : ℝ} (hρ_den : 0 < r i + ρ * dr_i) (hdr : 0 < r i + dr_i) :
    (r i + dr_i) ^ w i * (r o - demmFeeTradeOut r w i o ρ dr_i) ^ w o =
      ((r i + dr_i) / (r i + ρ * dr_i)) ^ w i * (r i ^ w i * r o ^ w o) := by
  have hri : 0 < r i := hr.pos i
  have hro : 0 < r o := hr.pos o
  have hwo : w o ≠ 0 := hw.ne_zero o
  have hsub : r o - demmFeeTradeOut r w i o ρ dr_i =
      r o * (r i / (r i + ρ * dr_i)) ^ (w i / w o) := by
    rw [demmFeeTradeOut_def]
    ring
  have hdiv_pos : 0 < r i / (r i + ρ * dr_i) := div_pos hri hρ_den
  have hrpow_nonneg : 0 ≤ (r i / (r i + ρ * dr_i)) ^ (w i / w o) :=
    (Real.rpow_pos_of_pos hdiv_pos _).le
  rw [hsub, Real.mul_rpow hro.le hrpow_nonneg, ← Real.rpow_mul hdiv_pos.le,
    div_mul_cancel₀ _ hwo, Real.div_rpow hri.le hρ_den.le, Real.div_rpow hdr.le hρ_den.le]
  have hdenom : (r i + ρ * dr_i) ^ w i ≠ 0 := (Real.rpow_pos_of_pos hρ_den (w i)).ne'
  field_simp [hdenom]

/-- Executing a fee-charged swap (`0 ≤ ρ < 1`, `∂r_i > 0`, `i ≠ o`) with full incoming deposit
`r'_i = r_i + ∂r_i` and fee-adjusted withdrawal `r'_o = r_o - demmFeeTradeOut r w i o ρ ∂r_i`
strictly increases the invariant function `invariantFun w r < invariantFun w r'`. -/
theorem demmFeeTrade_invariant_lt {ι : Type*} [Fintype ι] [DecidableEq ι] {r w : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) {i o : ι} (hio : i ≠ o)
    {ρ dr_i : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hdri : 0 < dr_i) :
    let r' := Function.update (Function.update r i (r i + dr_i)) o
      (r o - demmFeeTradeOut r w i o ρ dr_i)
    invariantFun w r < invariantFun w r' := by
  intro r'
  have hri : 0 < r i := hr.pos i
  have hρ_den : 0 < r i + ρ * dr_i := by nlinarith
  have hdr : 0 < r i + dr_i := by linarith
  have hratio_gt : 1 < (r i + dr_i) / (r i + ρ * dr_i) :=
    (one_lt_div hρ_den).mpr (by nlinarith)
  have hpow_gt : 1 < ((r i + dr_i) / (r i + ρ * dr_i)) ^ w i :=
    Real.one_lt_rpow hratio_gt (hw.pos i)
  have hfactor_gt : r i ^ w i * r o ^ w o <
      (r i + dr_i) ^ w i * (r o - demmFeeTradeOut r w i o ρ dr_i) ^ w o := by
    rw [demmFeeTrade_two_token_factor hr hw i o hρ_den hdr]
    have hbase : 0 < r i ^ w i * r o ^ w o :=
      mul_pos (Real.rpow_pos_of_pos hri _) (Real.rpow_pos_of_pos (hr.pos o) _)
    exact lt_mul_of_one_lt_left hbase hpow_gt
  rw [invariantFun_def, invariantFun_def]
  have hi_mem : i ∈ (univ : Finset ι) := mem_univ i
  have ho_mem : o ∈ (univ.erase i : Finset ι) := mem_erase.mpr ⟨Ne.symm hio, mem_univ o⟩
  rw [← mul_prod_erase univ (fun t => r t ^ w t) hi_mem]
  rw [← mul_prod_erase (univ.erase i) (fun t => r t ^ w t) ho_mem]
  rw [← mul_prod_erase univ (fun t => r' t ^ w t) hi_mem]
  rw [← mul_prod_erase (univ.erase i) (fun t => r' t ^ w t) ho_mem]
  have hr'i : r' i = r i + dr_i := by simp [r', hio]
  have hr'o : r' o = r o - demmFeeTradeOut r w i o ρ dr_i := by simp [r']
  have hrest :
      ∏ t ∈ (univ.erase i).erase o, r' t ^ w t =
        ∏ t ∈ (univ.erase i).erase o, r t ^ w t := by
    refine prod_congr rfl fun t ht => ?_
    have hto : t ≠ o := (mem_erase.mp ht).1
    have hti : t ≠ i := (mem_erase.mp (mem_erase.mp ht).2).1
    simp [r', hti, hto]
  have hrest_pos : 0 < ∏ t ∈ (univ.erase i).erase o, r t ^ w t :=
    prod_pos fun t _ => Real.rpow_pos_of_pos (hr.pos t) _
  rw [hrest, ← mul_assoc, ← mul_assoc, hr'i, hr'o]
  exact mul_lt_mul_of_pos_right hfactor_gt hrest_pos

end

end Papers.arxiv_2507_22732
