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

public import Papers.arxiv_2507_22732.CPMM

import Mathlib.Tactic

/-!
# Dynamic Exponent Market Maker Core Results (`arXiv:2507.22732v1`)

This module formalizes the core properties of the Dynamic Exponent Market Maker (DEMM) from
Wittawat Kositwattanarerk, *"Dynamic Exponent Market Maker: Personalized Portfolio Manager and One
Pool to Trade Them All"* (`arXiv:2507.22732v1`).

## Main declarations

- Invariants and cancellation identities: `demmInvariant_demmInitialize`, `demmInvariant_demmTrade`,
  `demmProvide_coord_of_eq_zero`, `demmWithdrawReserves_add_withdrawnTokens`,
  `demmWithdraw_coord_of_eq_zero`, `demmWithdraw_demmProvide_cancel`.
- Reachable-state LP circulation identity: `demmProvide_lp_circulation_eq`,
  `demmWithdraw_lp_circulation_eq`, `DEMMValidState.pos_reserves_and_weights`,
  `DEMMValidState.pos_reserves`, `DEMMValidState.pos_weights`,
  `demm_weights_eq_lp_in_circulation`, `demmValidState_non_vacuous_witness`.
- Exponent-balance and no-arbitrage preservation: `demmInitialize_isExponentBalanced`,
  `demm_isExponentBalanced_of_isNoArbitrage`, `demmProvide_isExponentBalanced`,
  `demmProvide_isExponentBalanced_of_nonneg`, `demmProvide_isNoArbitrage`,
  `demmWithdraw_isExponentBalanced`, `demmWithdraw_isNoArbitrage`.
- Preservation of deposit total-value ratios: `demm_deposit_value_ratio`,
  `demm_withdrawn_weight_normalized_eq`, `demm_preserves_deposit_value_ratio`,
  `demm_preserves_deposit_value_ratio_mul`, `demm_deposit_hasTokenWeight`,
  `demm_preserves_deposit_hasTokenWeight`, `demm_preserves_partial_deposit_hasTokenWeight`.
- Two-LP pool verification: `example3_8_verification`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Section 3 Operations 3.1–3.4 (`\label{o:initialize2}`,
  `L162-197`): `demmInvariant_demmInitialize`, `demmInvariant_demmTrade`,
  `demmProvide_coord_of_eq_zero`, `demmWithdrawReserves_add_withdrawnTokens`,
  `demmWithdraw_coord_of_eq_zero`, `demmWithdraw_demmProvide_cancel`.
- Section 3 Proposition 3.5 (`L198-212`): `demmProvide_lp_circulation_eq`,
  `demmWithdraw_lp_circulation_eq`, `DEMMValidState.pos_reserves_and_weights`,
  `DEMMValidState.pos_reserves`, `DEMMValidState.pos_weights`,
  `demm_weights_eq_lp_in_circulation`, `demmValidState_non_vacuous_witness`.
- Section 3 Proposition 3.6 (`\label{p:balance}`, `L228-244`):
  `demmInitialize_isExponentBalanced`, `demm_isExponentBalanced_of_isNoArbitrage`,
  `demmProvide_isExponentBalanced`, `demmProvide_isExponentBalanced_of_nonneg`,
  `demmProvide_isNoArbitrage`, `demmWithdraw_isExponentBalanced`, `demmWithdraw_isNoArbitrage`.
- Section 3 Theorem 3.7 (`L254-270`): `demm_deposit_value_ratio`,
  `demm_withdrawn_weight_normalized_eq`, `demm_preserves_deposit_value_ratio`,
  `demm_preserves_deposit_value_ratio_mul`, `demm_deposit_hasTokenWeight`,
  `demm_preserves_deposit_hasTokenWeight`, `demm_preserves_partial_deposit_hasTokenWeight`.
- Section 3 Example 3.8 (`\label{ex:pool}`, `L281-289`) & Figure 1 (`\label{f:chart}`,
  `Example.pdf`, `L274-279`): `example3_8_verification`.
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### Dynamic-Exponent Invariants and Cancellation Identities -/

/-- Under all-ones initial weights `demmInitialize r`, the invariant function simplifies to the
product `∏ t, x t`. -/
theorem demmInvariant_demmInitialize {ι : Type*} [Fintype ι] (r x : ι → ℝ) :
    demmInvariant (demmInitialize r) x = ∏ t : ι, x t := by
  rw [demmInvariant_def, demmInitialize_snd, invariantFun_ones]

/-- Trading under DEMM preserves the invariant function value on the pool reserves whenever
`χ.1` and `χ.2` are strictly positive and `0 < χ.1 i + dr_i`. -/
theorem demmInvariant_demmTrade {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2) (i o : ι)
    {dr_i : ℝ} (hdr : 0 < χ.1 i + dr_i) :
    let χ' := demmTrade χ i o dr_i
    demmInvariant χ' χ'.1 = demmInvariant χ χ.1 := by
  intro χ'
  dsimp only [χ']
  rw [demmInvariant_def, demmInvariant_def, demmTrade_fst, demmTrade_snd]
  exact invariantFun_cpmmTradeReserves hr hw i o hdr

/-- For any token `t` with `r t ≠ 0`, a zero coordinate deposit `dr t = 0` leaves `r t` and `w t`
unchanged and mints zero LP token `t`. -/
theorem demmProvide_coord_of_eq_zero {ι : Type*} (r w dr : ι → ℝ) {t : ι}
    (hrt : r t ≠ 0) (hdr : dr t = 0) :
    demmProvideReserves r dr t = r t ∧
    demmProvideWeights r w dr t = w t ∧
    demmMintedLP r w dr t = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hdr]
  · simp [hdr, div_self hrt]
  · simp [hdr]

/-- Conservation of reserve plus withdrawn tokens at coordinate `t` whenever `w t ≠ 0`:
`r'_t + r_t (dw_t / w_t) = r_t`. -/
theorem demmWithdrawReserves_add_withdrawnTokens {ι : Type*} (r w dw : ι → ℝ) {t : ι}
    (hwt : w t ≠ 0) :
    demmWithdrawReserves r w dw t + demmWithdrawnTokens r w dw t = r t := by
  simp only [demmWithdrawReserves_apply, demmWithdrawnTokens_apply]
  field_simp [hwt]
  ring

/-- For any token `t` with `w t ≠ 0`, a zero LP redemption `dw t = 0` leaves `r t` and `w t`
unaffected and withdraws zero of token `t`. -/
theorem demmWithdraw_coord_of_eq_zero {ι : Type*} (r w dw : ι → ℝ) {t : ι}
    (hwt : w t ≠ 0) (hdw : dw t = 0) :
    demmWithdrawReserves r w dw t = r t ∧
    demmWithdrawWeights w dw t = w t ∧
    demmWithdrawnTokens r w dw t = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hdw, div_self hwt]
  · simp [hdw]
  · simp [hdw]

/-- Redeeming the LP tokens minted by a deposit immediately restores the original pool state
`χ = (r, w)` and returns the exact deposited token vector `dr` whenever reserves and weights remain
strictly positive. -/
theorem demmWithdraw_demmProvide_cancel {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {dr : ι → ℝ} (hr : IsPositiveVec χ.1) (hw : IsPositiveVec χ.2)
    (hr' : IsPositiveVec (demmProvideReserves χ.1 dr)) :
    let dw := demmMintedLP χ.1 χ.2 dr
    demmWithdraw (demmProvide χ dr) dw = χ ∧
    demmWithdrawnTokens (demmProvide χ dr).1 (demmProvide χ dr).2 dw = dr := by
  intro dw
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · ext t
    simp only [demmWithdraw_fst, demmProvide_fst, demmProvide_snd,
      demmWithdrawReserves_apply, demmProvideReserves_apply, demmProvideWeights_apply,
      dw, demmMintedLP_apply]
    have hrt : χ.1 t ≠ 0 := hr.ne_zero t
    have hwt : χ.2 t ≠ 0 := hw.ne_zero t
    have hrt' : χ.1 t + dr t ≠ 0 := by simpa using hr'.ne_zero t
    field_simp [hrt, hwt, hrt']
    ring
  · ext t
    simp only [demmWithdraw_snd, demmProvide_snd, demmWithdrawWeights_apply,
      demmProvideWeights_apply, dw, demmMintedLP_apply]
    have hrt : χ.1 t ≠ 0 := hr.ne_zero t
    field_simp [hrt]
    ring
  · ext t
    simp only [demmProvide_fst, demmProvide_snd, demmWithdrawnTokens_apply,
      demmProvideReserves_apply, demmProvideWeights_apply, dw, demmMintedLP_apply]
    have hrt : χ.1 t ≠ 0 := hr.ne_zero t
    have hwt : χ.2 t ≠ 0 := hw.ne_zero t
    have hrt' : χ.1 t + dr t ≠ 0 := by simpa using hr'.ne_zero t
    field_simp [hrt, hwt, hrt']

/-! ### Reachable States and LP Token Circulation -/

/-- Minting `demmMintedLP r w dr t` LP token `t` updates the LP circulation from `w t` to
`w t + (dr t / r t) * w t = ((r t + dr t) / r t) * w t = demmProvideWeights r w dr t` whenever
`r t ≠ 0`. -/
theorem demmProvide_lp_circulation_eq {ι : Type*} (r w dr : ι → ℝ) {t : ι} (hrt : r t ≠ 0) :
    w t + demmMintedLP r w dr t = demmProvideWeights r w dr t := by
  simp only [demmMintedLP_apply, demmProvideWeights_apply]
  field_simp [hrt]

/-- Burning `dw t` LP token `t` during withdrawal updates the LP circulation from `w t` to
`w t - dw t = demmWithdrawWeights w dw t`. -/
theorem demmWithdraw_lp_circulation_eq {ι : Type*} (w dw : ι → ℝ) (t : ι) :
    w t - dw t = demmWithdrawWeights w dw t := by
  rw [demmWithdrawWeights_apply]

/-- Every reachable DEMM state has strictly positive reserves and strictly positive weights. -/
theorem DEMMValidState.pos_reserves_and_weights {ι : Type*} [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ} (h : DEMMValidState χ L) :
    IsPositiveVec χ.1 ∧ IsPositiveVec χ.2 := by
  induction h with
  | init r hr =>
    rw [demmInitialize_fst, demmInitialize_snd, ← demmInitialLP_def]
    exact ⟨hr, demmInitialLP_isPositiveVec ι⟩
  | trade _ i o dr_i hdr ih =>
    rw [demmTrade_fst, demmTrade_snd]
    exact ⟨cpmmTradeReserves_isPositiveVec ih.1 i o hdr, ih.2⟩
  | @provide χ0 _ _ dr hdr ih =>
    have hr' : IsPositiveVec (demmProvideReserves χ0.1 dr) := by
      rw [isPositiveVec_iff]
      intro t
      rw [demmProvideReserves_apply]
      linarith [ih.1.pos t, hdr t]
    rw [demmProvide_fst, demmProvide_snd]
    exact ⟨hr', demmProvideWeights_isPositiveVec ih.1 ih.2 hr'⟩
  | withdraw _ dw _ hw' ih =>
    rw [demmWithdraw_fst, demmWithdraw_snd]
    exact ⟨demmWithdrawReserves_isPositiveVec ih.1 ih.2 hw', hw'⟩

/-- Every reachable DEMM state has strictly positive pool reserves. -/
theorem DEMMValidState.pos_reserves {ι : Type*} [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ} (h : DEMMValidState χ L) :
    IsPositiveVec χ.1 :=
  h.pos_reserves_and_weights.1

/-- Every reachable DEMM state has strictly positive pool weights. -/
theorem DEMMValidState.pos_weights {ι : Type*} [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ} (h : DEMMValidState χ L) :
    IsPositiveVec χ.2 :=
  h.pos_reserves_and_weights.2

/-- For every reachable DEMM state `χ = (r, w)` with LP supply `L`, the exponent vector `w` equals
the vector `L` of LP tokens in circulation. -/
theorem demm_weights_eq_lp_in_circulation {ι : Type*} [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ} (h : DEMMValidState χ L) :
    χ.2 = L := by
  induction h with
  | init r _ =>
    rw [demmInitialize_snd, demmInitialLP_def]
  | trade _ i o dr_i _ ih =>
    simpa using ih
  | provide h' dr _ ih =>
    ext t
    rw [demmProvide_snd, ← ih]
    exact (demmProvide_lp_circulation_eq _ _ dr (h'.pos_reserves.ne_zero t)).symm
  | withdraw _ dw _ _ ih =>
    ext t
    rw [demmWithdraw_snd, demmWithdrawWeights_apply, ih]

/-- Non-vacuity witness for `DEMMValidState`: initializing with `(20, 4)` and providing `(20, 12)`
reaches `((40, 16), (2, 4))` with LP circulation `![2, 4]`. -/
theorem demmValidState_non_vacuous_witness :
    DEMMValidState (demmProvide (demmInitialize (![20, 4] : Fin 2 → ℝ)) ![20, 12]) ![2, 4] := by
  have hr : IsPositiveVec (![20, 4] : Fin 2 → ℝ) :=
    isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num
  have hinit := DEMMValidState.init (![20, 4] : Fin 2 → ℝ) hr
  have hdr : ∀ t : Fin 2, 0 ≤ (![20, 12] : Fin 2 → ℝ) t := fun t => by fin_cases t <;> norm_num
  have hprov := DEMMValidState.provide hinit (![20, 12] : Fin 2 → ℝ) hdr
  have hL :
      (fun t : Fin 2 => demmInitialLP (Fin 2) t +
        demmMintedLP (demmInitialize (![20, 4] : Fin 2 → ℝ)).1
          (demmInitialize (![20, 4] : Fin 2 → ℝ)).2 ![20, 12] t) = ![2, 4] := by
    ext t
    fin_cases t <;>
      norm_num [demmInitialLP_apply, demmMintedLP_apply, demmInitialize_fst, demmInitialize_snd]
  rwa [hL] at hprov

/-! ### Exponent-Balance and No-Arbitrage Preservation -/

/-- When a DEMM pool is initialized via `demmInitialize r` with positive reserves `r` of equal
market value (`r_s p_s = r_t p_t`) at positive market prices `p`, the initial state `χ = (r, 1)` is
exponent-balanced. -/
theorem demmInitialize_isExponentBalanced {ι : Type*} {r p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p)
    (heq : ∀ s t : ι, r s * p s = r t * p t) :
    IsExponentBalanced (demmInitialize r).1 (demmInitialize r).2 p := by
  rw [isExponentBalanced_def, hasTokenWeight_def]
  refine ⟨by rw [demmInitialize_snd, ← demmInitialLP_def]; exact demmInitialLP_isPositiveVec ι, ?_⟩
  by_cases hne : Nonempty ι
  · obtain ⟨t₀⟩ := hne
    refine ⟨r t₀ * p t₀, mul_pos (hr.pos t₀) (hp.pos t₀), fun t => ?_⟩
    simp only [demmInitialize_fst, demmInitialize_snd, mul_one]
    exact heq t t₀
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    exact ⟨1, zero_lt_one, fun t => False.elim (IsEmpty.false t)⟩

/-- Any DEMM pool state in no-arbitrage equilibrium at external market prices `p` is
exponent-balanced. -/
theorem demm_isExponentBalanced_of_isNoArbitrage {ι : Type*}
    {χ : (ι → ℝ) × (ι → ℝ)} {p : ι → ℝ} (harb : IsNoArbitrage χ.1 χ.2 p) :
    IsExponentBalanced χ.1 χ.2 p :=
  cpmm_isExponentBalanced_of_isNoArbitrage harb

/-- DEMM liquidity provision via `demmProvide` preserves the exponent-balanced property for any
deposit vector `Δr` leaving reserves strictly positive. -/
theorem demmProvide_isExponentBalanced {ι : Type*} {r w dr p : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec (demmProvideReserves r dr))
    (heb : IsExponentBalanced r w p) :
    IsExponentBalanced (demmProvideReserves r dr) (demmProvideWeights r w dr) p := by
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb ⊢
  rcases heb with ⟨hw, c, hc, hval⟩
  refine ⟨demmProvideWeights_isPositiveVec hr hw hr', c, hc, fun t => ?_⟩
  simp only [demmProvideReserves_apply, demmProvideWeights_apply]
  have hrt : r t ≠ 0 := hr.ne_zero t
  calc
    (r t + dr t) * p t = ((r t + dr t) / r t) * (r t * p t) := by field_simp [hrt]
    _ = ((r t + dr t) / r t) * (c * w t) := by rw [hval t]
    _ = c * (((r t + dr t) / r t) * w t) := by ring

/-- Non-negative deposit specialization of `demmProvide_isExponentBalanced`. -/
theorem demmProvide_isExponentBalanced_of_nonneg {ι : Type*} {r w dr p : ι → ℝ}
    (hr : IsPositiveVec r) (hdr : ∀ t : ι, 0 ≤ dr t) (heb : IsExponentBalanced r w p) :
    IsExponentBalanced (demmProvideReserves r dr) (demmProvideWeights r w dr) p :=
  demmProvide_isExponentBalanced hr
    (isPositiveVec_iff.mpr fun t => by rw [demmProvideReserves_apply]; linarith [hr.pos t, hdr t])
    heb

/-- DEMM liquidity provision preserves no-arbitrage equilibrium at fixed market prices `p` whenever
post-deposit reserves remain positive. -/
theorem demmProvide_isNoArbitrage {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)} {dr p : ι → ℝ}
    (hr' : IsPositiveVec (demmProvideReserves χ.1 dr)) (harb : IsNoArbitrage χ.1 χ.2 p) :
    IsNoArbitrage (demmProvide χ dr).1 (demmProvide χ dr).2 p := by
  have heb := cpmm_isExponentBalanced_of_isNoArbitrage harb
  have heb' := demmProvide_isExponentBalanced harb.pos_reserves hr' heb
  simpa only [demmProvide_fst, demmProvide_snd] using
    (isExponentBalanced_iff_isNoArbitrage hr' harb.pos_prices).mp heb'

/-- DEMM liquidity withdrawal via `demmWithdraw` preserves the exponent-balanced property for any
LP redemption vector `Δw` leaving remaining weights strictly positive (`Δw_t < w_t`). -/
theorem demmWithdraw_isExponentBalanced {ι : Type*} {r w dw p : ι → ℝ}
    (hw' : IsPositiveVec (demmWithdrawWeights w dw))
    (heb : IsExponentBalanced r w p) :
    IsExponentBalanced (demmWithdrawReserves r w dw) (demmWithdrawWeights w dw) p := by
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb ⊢
  rcases heb with ⟨hw, c, hc, hval⟩
  refine ⟨hw', c, hc, fun t => ?_⟩
  simp only [demmWithdrawReserves_apply, demmWithdrawWeights_apply]
  have hwt : w t ≠ 0 := hw.ne_zero t
  calc
    r t * ((w t - dw t) / w t) * p t
        = ((w t - dw t) / w t) * (r t * p t) := by ring
    _ = ((w t - dw t) / w t) * (c * w t) := by rw [hval t]
    _ = c * (w t - dw t) := by field_simp [hwt]

/-- DEMM liquidity withdrawal preserves no-arbitrage equilibrium at fixed market prices `p` whenever
remaining LP weights stay positive (`Δw_t < w_t`). -/
theorem demmWithdraw_isNoArbitrage {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)} {dw p : ι → ℝ}
    (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw)) (harb : IsNoArbitrage χ.1 χ.2 p) :
    IsNoArbitrage (demmWithdraw χ dw).1 (demmWithdraw χ dw).2 p := by
  have heb := cpmm_isExponentBalanced_of_isNoArbitrage harb
  have heb' := demmWithdraw_isExponentBalanced hw' heb
  have hr' := demmWithdrawReserves_isPositiveVec harb.pos_reserves harb.pos_weights hw'
  simpa only [demmWithdraw_fst, demmWithdraw_snd] using
    (isExponentBalanced_iff_isNoArbitrage hr' harb.pos_prices).mp heb'

/-! ### Preservation of Total Value Ratio Between Deposit and Withdrawal -/

/-- Value proportionality lemma at deposit: at any no-arbitrage state `χ = (r, w)` with market
prices `p`, there exists `c > 0` such that `Δr_u p_u = c * demmMintedLP r w Δr u` for every `u`. -/
private theorem demm_deposit_value_eq_mul_mintedLP {ι : Type*} {r w dr p : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (harb : IsNoArbitrage r w p) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ι, dr u * p u = c * demmMintedLP r w dr u := by
  have heb := cpmm_isExponentBalanced_of_isNoArbitrage harb
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb
  rcases heb with ⟨_, c, hc, hval⟩
  refine ⟨c, hc, fun u => ?_⟩
  have hru : r u ≠ 0 := hr.ne_zero u
  have hwu : w u ≠ 0 := hw.ne_zero u
  simp only [demmMintedLP_apply]
  calc
    dr u * p u = (dr u / r u) * (r u * p u) := by field_simp [hru]
    _ = (dr u / r u) * (c * w u) := by rw [hval u]
    _ = c * ((dr u / r u) * w u) := by ring

/-- When a liquidity provider supplies `Δr` tokens into a pool at no-arbitrage state `χ = (r, w)`
with market prices `p`, for any token pair `s, t` with `Δr_t ≠ 0`, the ratio of the total market
value of deposited tokens `s` and `t` equals the ratio of minted LP tokens. -/
theorem demm_deposit_value_ratio {ι : Type*} {r w dr p : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (harb : IsNoArbitrage r w p) {s t : ι} (hdrt : dr t ≠ 0) :
    (dr s * p s) / (dr t * p t) =
      demmMintedLP r w dr s / demmMintedLP r w dr t := by
  obtain ⟨c, hc, hval⟩ := demm_deposit_value_eq_mul_mintedLP hr hw harb
  have hdw_ne : demmMintedLP r w dr t ≠ 0 := by
    simp only [demmMintedLP_apply]
    exact mul_ne_zero (div_ne_zero hdrt (hr.ne_zero t)) (hw.ne_zero t)
  rw [hval s, hval t, mul_div_mul_left _ _ hc.ne']

/-- Weight-normalized cancellation upon withdrawal: redeeming `Δw_s = (Δr_s / r_s) w_s` LP token `s`
at any later positive pool state `χ' = (r', w')` yields `r_s' (Δw_s / w_s')` units of token `s`,
whose weight-normalized value `(r_s' (Δw_s / w_s')) * (w_s' / r_s')` simplifies identically to
`(w_s / r_s) Δr_s = Δw_s`. -/
theorem demm_withdrawn_weight_normalized_eq {ι : Type*} {r w dr r' w' : ι → ℝ}
    (hr' : IsPositiveVec r') (hw' : IsPositiveVec w') (s : ι) :
    let dw := demmMintedLP r w dr
    demmWithdrawnTokens r' w' dw s * (w' s / r' s) = (w s / r s) * dr s := by
  intro dw
  simp only [demmWithdrawnTokens_apply, dw, demmMintedLP_apply]
  have hrs' : r' s ≠ 0 := hr'.ne_zero s
  have hws' : w' s ≠ 0 := hw'.ne_zero s
  field_simp [hrs', hws']

/-- Value proportionality lemma at withdrawal: redeeming `dw` at any no-arbitrage state `(r', w')`
with market prices `p'` satisfies `dr'_u p'_u = c' * dw_u` for a shared constant `c' > 0`. -/
private theorem demm_withdrawn_value_eq_mul_lp {ι : Type*} {r' w' dw p' : ι → ℝ}
    (hw' : IsPositiveVec w') (harb' : IsNoArbitrage r' w' p') :
    ∃ c' : ℝ, 0 < c' ∧ ∀ u : ι, demmWithdrawnTokens r' w' dw u * p' u = c' * dw u := by
  have heb' := cpmm_isExponentBalanced_of_isNoArbitrage harb'
  rw [isExponentBalanced_def, hasTokenWeight_def] at heb'
  rcases heb' with ⟨_, c', hc', hval'⟩
  refine ⟨c', hc', fun u => ?_⟩
  have hwu' : w' u ≠ 0 := hw'.ne_zero u
  simp only [demmWithdrawnTokens_apply]
  calc
    r' u * (dw u / w' u) * p' u = (dw u / w' u) * (r' u * p' u) := by ring
    _ = (dw u / w' u) * (c' * w' u) := by rw [hval' u]
    _ = c' * dw u := by field_simp [hwu']

/-- The dynamic exponent market maker preserves the ratio of the total value of tokens at the time
of deposit across arbitrary price movements under no arbitrage: for any pair `(s, t)` with nonzero
deposit `Δr_t ≠ 0`, redeeming the minted LP tokens `dw` at any later no-arbitrage state
`(r', w', p')` returns tokens `dr'` satisfying
`(dr'_s p'_s) / (dr'_t p'_t) = (Δr_s p_s) / (Δr_t p_t)`. -/
theorem demm_preserves_deposit_value_ratio {ι : Type*}
    {r w dr p r' w' p' : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (harb : IsNoArbitrage r w p)
    (hw' : IsPositiveVec w')
    (harb' : IsNoArbitrage r' w' p') {s t : ι} (hdrt : dr t ≠ 0) :
    let dw := demmMintedLP r w dr
    let dr' := demmWithdrawnTokens r' w' dw
    (dr' s * p' s) / (dr' t * p' t) = (dr s * p s) / (dr t * p t) := by
  intro dw dr'
  obtain ⟨c', hc', hval'⟩ := demm_withdrawn_value_eq_mul_lp (dw := dw) hw' harb'
  have hdw_eq := demm_deposit_value_ratio hr hw harb hdrt (s := s)
  rw [hdw_eq]
  simp only [dr']
  rw [hval' s, hval' t, mul_div_mul_left _ _ hc'.ne']

/-- Cross-multiplied total-value-ratio preservation holding unconditionally even when `Δr_t = 0`:
`(Δr_s' p_s') (Δr_t p_t) = (Δr_t' p_t') (Δr_s p_s)`. -/
theorem demm_preserves_deposit_value_ratio_mul {ι : Type*}
    {r w dr p r' w' p' : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (harb : IsNoArbitrage r w p)
    (hw' : IsPositiveVec w')
    (harb' : IsNoArbitrage r' w' p') (s t : ι) :
    let dw := demmMintedLP r w dr
    let dr' := demmWithdrawnTokens r' w' dw
    (dr' s * p' s) * (dr t * p t) = (dr' t * p' t) * (dr s * p s) := by
  intro dw dr'
  obtain ⟨c, _, hval⟩ := demm_deposit_value_eq_mul_mintedLP hr hw harb
  obtain ⟨c', _, hval'⟩ := demm_withdrawn_value_eq_mul_lp (dw := dw) hw' harb'
  simp only [dr']
  rw [hval' s, hval' t, hval s, hval t]
  ring

/-- Every positive liquidity deposit `Δr` at a no-arbitrage state `(r, w, p)` has personal token
weight vector equal to its minted LP token vector `dw = demmMintedLP r w Δr`. -/
theorem demm_deposit_hasTokenWeight {ι : Type*} {r w dr p : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (harb : IsNoArbitrage r w p)
    (hdr : IsPositiveVec dr) :
    HasTokenWeight dr p (demmMintedLP r w dr) := by
  obtain ⟨c, hc, hval⟩ := demm_deposit_value_eq_mul_mintedLP hr hw harb
  rw [hasTokenWeight_def]
  refine ⟨isPositiveVec_iff.mpr fun t => ?_, c, hc, hval⟩
  rw [demmMintedLP_apply]
  exact mul_pos (div_pos (hdr.pos t) (hr.pos t)) (hw.pos t)

/-- Personal portfolio preservation: for any strictly positive deposit `Δr`, both the initial
deposit `Δr` at `(r, w, p)` and the redeemed tokens `Δr'` at any later no-arbitrage state
`(r', w', p')` have the exact same token weight vector `dw = demmMintedLP r w Δr`. -/
theorem demm_preserves_deposit_hasTokenWeight {ι : Type*} {r w dr p r' w' p' : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (harb : IsNoArbitrage r w p)
    (hw' : IsPositiveVec w') (harb' : IsNoArbitrage r' w' p')
    (hdr : IsPositiveVec dr) :
    let dw := demmMintedLP r w dr
    let dr' := demmWithdrawnTokens r' w' dw
    HasTokenWeight dr p dw ∧ HasTokenWeight dr' p' dw := by
  intro dw dr'
  have hdep := demm_deposit_hasTokenWeight hr hw harb hdr
  obtain ⟨c', hc', hval'⟩ := demm_withdrawn_value_eq_mul_lp (dw := dw) hw' harb'
  refine ⟨hdep, ?_⟩
  rw [hasTokenWeight_def]
  exact ⟨hdep.pos_weights, c', hc', hval'⟩

/-- Partial-deposit portfolio preservation: restricting to the positive support
`{t : ι // 0 < Δr t}`, both the deposited tokens and the withdrawn tokens preserve the personal
token weight `dw` across arbitrary market price movements. -/
theorem demm_preserves_partial_deposit_hasTokenWeight {ι : Type*} {r w dr p r' w' p' : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (harb : IsNoArbitrage r w p)
    (hw' : IsPositiveVec w') (harb' : IsNoArbitrage r' w' p') :
    let dw := demmMintedLP r w dr
    let dr' := demmWithdrawnTokens r' w' dw
    let e : {t : ι // 0 < dr t} → ι := Subtype.val
    HasTokenWeight (dr ∘ e) (p ∘ e) (dw ∘ e) ∧
      HasTokenWeight (dr' ∘ e) (p' ∘ e) (dw ∘ e) := by
  intro dw dr' e
  have hdw_pos : IsPositiveVec (dw ∘ e) := isPositiveVec_iff.mpr fun s => by
    change 0 < demmMintedLP r w dr s.1
    rw [demmMintedLP_apply]
    exact mul_pos (div_pos s.2 (hr.pos s.1)) (hw.pos s.1)
  obtain ⟨c, hc, hval⟩ := demm_deposit_value_eq_mul_mintedLP hr hw harb
  obtain ⟨c', hc', hval'⟩ := demm_withdrawn_value_eq_mul_lp (dw := dw) hw' harb'
  refine ⟨?_, ?_⟩
  · rw [hasTokenWeight_def]
    exact ⟨hdw_pos, c, hc, fun s => hval s.1⟩
  · rw [hasTokenWeight_def]
    exact ⟨hdw_pos, c', hc', fun s => hval' s.1⟩

/-! ### Two-Token Liquidity Provision and Arbitrage Verification -/

/-- Numerical verification of pool initialization, second deposit, and post-arbitrage withdrawal:
1. Alice initializes `χ = ((20, 4), (1, 1))` with LP tokens `(1, 1)` at prices `($2, $10)`,
   which is exponent-balanced.
2. Bob deposits `(20, 12)` (`$40` of token `s`, `$120` of token `t`), receiving `(1, 3)` LP tokens
   and updating the pool state to the valid reachable state `χ' = ((40, 16), (2, 4))`, which
   remains exponent-balanced at `($2, $10)`.
3. In `χ'`, Alice is entitled to `(20, 4)` (`1/2` of token `s`, `1/4` of token `t`, personal weight
   `1 : 1`), and Bob is entitled to `(20, 12)` (`1/2` of token `s`, `3/4` of token `t`, personal
   weight `1 : 3`).
4. At new prices `($64, $5)`, the post-arbitrage state `((2.5, 64), (2, 4))` preserves the
   invariant `40^2 * 16^4 = (2.5)^2 * 64^4 = 104857600`, is exponent-balanced (`160 : 320 = 2 : 4`)
   and arbitrage-free, and redeems Alice's `(1, 1)` LP tokens for `(1.25, 16)` worth `($80, $80)`
   and Bob's `(1, 3)` LP tokens for `(1.25, 48)` worth `($80, $240)`. -/
theorem example3_8_verification :
    let aliceDeposit : Fin 2 → ℝ := ![20, 4]
    let bobDeposit : Fin 2 → ℝ := ![20, 12]
    let initPrices : Fin 2 → ℝ := ![2, 10]
    let newPrices : Fin 2 → ℝ := ![64, 5]
    let postArbReserves : Fin 2 → ℝ := ![2.5, 64]
    let χ := demmInitialize aliceDeposit
    let bobLP := demmMintedLP χ.1 χ.2 bobDeposit
    let χ' := demmProvide χ bobDeposit
    let aliceMid := demmWithdrawnTokens χ'.1 χ'.2 (demmInitialLP (Fin 2))
    let bobMid := demmWithdrawnTokens χ'.1 χ'.2 bobLP
    let aliceOut := demmWithdrawnTokens postArbReserves χ'.2 (demmInitialLP (Fin 2))
    let bobOut := demmWithdrawnTokens postArbReserves χ'.2 bobLP
    IsExponentBalanced χ.1 χ.2 initPrices ∧
    bobLP 0 = 1 ∧ bobLP 1 = 3 ∧
    χ'.1 0 = 40 ∧ χ'.1 1 = 16 ∧ χ'.2 0 = 2 ∧ χ'.2 1 = 4 ∧
    DEMMValidState χ' ![2, 4] ∧
    IsExponentBalanced χ'.1 χ'.2 initPrices ∧
    HasTokenWeight aliceMid initPrices ![1, 1] ∧
    HasTokenWeight bobMid initPrices ![1, 3] ∧
    invariantFun χ'.2 postArbReserves = invariantFun χ'.2 χ'.1 ∧
    IsExponentBalanced postArbReserves χ'.2 newPrices ∧
    IsNoArbitrage postArbReserves χ'.2 newPrices ∧
    aliceOut 0 = 1.25 ∧ aliceOut 1 = 16 ∧
    aliceOut 0 * newPrices 0 = 80 ∧
    aliceOut 1 * newPrices 1 = 80 ∧
    bobOut 0 = 1.25 ∧ bobOut 1 = 48 ∧
    bobOut 0 * newPrices 0 = 80 ∧
    bobOut 1 * newPrices 1 = 240 := by
  intro aliceDeposit bobDeposit initPrices newPrices postArbReserves
    χ bobLP χ' aliceMid bobMid aliceOut bobOut
  have heb0 : IsExponentBalanced χ.1 χ.2 initPrices := by
    rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨by dsimp only [χ]; rw [demmInitialize_snd, ← demmInitialLP_def]
               exact demmInitialLP_isPositiveVec (Fin 2),
      40, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ, demmInitialize_fst, demmInitialize_snd, aliceDeposit, initPrices]
  have hr0 : IsPositiveVec χ.1 := isPositiveVec_iff.mpr fun t => by
    fin_cases t <;> norm_num [χ, demmInitialize_fst, aliceDeposit]
  have hr' : IsPositiveVec (demmProvideReserves χ.1 bobDeposit) :=
    isPositiveVec_iff.mpr fun t => by
      fin_cases t <;>
        norm_num [χ, demmProvideReserves_apply, demmInitialize_fst, aliceDeposit, bobDeposit]
  have heb_post : IsExponentBalanced postArbReserves χ'.2 newPrices := by
    rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by
      fin_cases t <;>
        norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
          demmInitialize_snd, aliceDeposit, bobDeposit],
      80, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
        demmInitialize_snd, aliceDeposit, bobDeposit, postArbReserves, newPrices]
  have harb_post : IsNoArbitrage postArbReserves χ'.2 newPrices := by
    refine (isExponentBalanced_iff_isNoArbitrage ?_ ?_).mp heb_post
    · rw [isPositiveVec_iff]; intro t
      fin_cases t <;> norm_num [postArbReserves]
    · rw [isPositiveVec_iff]; intro t
      fin_cases t <;> norm_num [newPrices]
  refine ⟨heb0, ?_, ?_, ?_, ?_, ?_, ?_, demmValidState_non_vacuous_witness,
    by simpa only [← demmProvide_fst, ← demmProvide_snd] using
      demmProvide_isExponentBalanced hr0 hr' heb0,
    ?_, ?_, ?_, heb_post, harb_post, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bobLP, demmMintedLP_apply, χ, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit]
  · norm_num [bobLP, demmMintedLP_apply, χ, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit]
  · norm_num [χ', χ, demmProvide_fst, demmProvideReserves_apply, demmInitialize_fst,
      aliceDeposit, bobDeposit]
  · norm_num [χ', χ, demmProvide_fst, demmProvideReserves_apply, demmInitialize_fst,
      aliceDeposit, bobDeposit]
  · norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, aliceDeposit, bobDeposit]
  · norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, aliceDeposit, bobDeposit]
  · rw [hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num,
      40, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [aliceMid, demmWithdrawnTokens_apply, χ', χ, demmProvide_fst, demmProvide_snd,
        demmProvideReserves_apply, demmProvideWeights_apply, demmInitialize_fst,
        demmInitialize_snd, demmInitialLP_apply, aliceDeposit, bobDeposit, initPrices]
  · rw [hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num,
      40, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [bobMid, bobLP, demmWithdrawnTokens_apply, demmMintedLP_apply, χ', χ,
        demmProvide_fst, demmProvide_snd, demmProvideReserves_apply, demmProvideWeights_apply,
        demmInitialize_fst, demmInitialize_snd, aliceDeposit, bobDeposit, initPrices]
  · norm_num [invariantFun_fin_two, χ', χ, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit, postArbReserves]
  · norm_num [aliceOut, demmWithdrawnTokens_apply, χ', χ, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, postArbReserves]
  · norm_num [aliceOut, demmWithdrawnTokens_apply, χ', χ, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, postArbReserves]
  · norm_num [aliceOut, demmWithdrawnTokens_apply, χ', χ, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, postArbReserves, newPrices]
  · norm_num [aliceOut, demmWithdrawnTokens_apply, χ', χ, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, postArbReserves, newPrices]
  · norm_num [bobOut, bobLP, demmWithdrawnTokens_apply, demmMintedLP_apply, χ', χ,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit, postArbReserves]
  · norm_num [bobOut, bobLP, demmWithdrawnTokens_apply, demmMintedLP_apply, χ', χ,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit, postArbReserves]
  · norm_num [bobOut, bobLP, demmWithdrawnTokens_apply, demmMintedLP_apply, χ', χ,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit, postArbReserves, newPrices]
  · norm_num [bobOut, bobLP, demmWithdrawnTokens_apply, demmMintedLP_apply, χ', χ,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      aliceDeposit, bobDeposit, postArbReserves, newPrices]

end

end Papers.arxiv_2507_22732
