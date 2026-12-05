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

public import Papers.arxiv_2507_22732.ImpermanentLoss

import Mathlib.Tactic

/-!
# Token Addition, Pool Split, and Flash Loan Countermeasures (`arXiv:2507.22732v1`)

This module formalizes dynamic token addition, pool splitting, full-withdrawal domain departure,
flash-loan attack accounting, and the geometric TWAP countermeasure from Wittawat Kositwattanarerk,
*"Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to Trade Them All"*
(`arXiv:2507.22732v1`).

## Main declarations

- Dynamic token addition: `demmAddToken_lp_minted_eq`, `demmAddToken_isExponentBalanced`,
  `demmAddToken_isNoArbitrage`.
- Pool splitting over `Finset` partitions and full-withdrawal domain departure:
  `demmSplitSubpool_isExponentBalanced`, `demmSplitSubpool_isNoArbitrage`,
  `demmSplitSubpool_withdrawnTokens`, `demmSplitSubpool_demmWithdraw`,
  `demmSplitPool_invariantFun_mul`, `demmSplitPool_poolMarketValue_add`,
  `demmWithdraw_full_coord_zero`, `demmWithdraw_full_coord_not_isPositiveVec`,
  `demmWithdraw_full_coord_not_isPositiveVec_reserves`, `demmWithdraw_full_coord_not_validState`.
- Flash-loan attack verification: `example4_10_verification`.
- Geometric TWAP countermeasure and erratum witness: `demmGeometricTWAP_pos`,
  `demmTWAPProvideWeights_pos`, `demmTWAPProvideWeights_const`,
  `demmGeometricTWAP_lt_of_le_of_lt`, `demmTWAPProvideWeights_sub_eq`,
  `demmTWAPProvideWeights_lt_current_weight_example`, `twap_negative_index_erratum_witness`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Subsection 4.5 Operation 4.8 (`\label{o:add}`, `L604-610`): `demmAddToken_lp_minted_eq`,
  `demmAddToken_isExponentBalanced`, `demmAddToken_isNoArbitrage`.
- Subsection 4.5 Operation 4.9 (`L612-616`) & full-withdrawal remark (`L616-617`):
  `demmSplitSubpool_isExponentBalanced`, `demmSplitSubpool_isNoArbitrage`,
  `demmSplitSubpool_withdrawnTokens`, `demmSplitSubpool_demmWithdraw`,
  `demmSplitPool_invariantFun_mul`, `demmSplitPool_poolMarketValue_add`,
  `demmWithdraw_full_coord_zero`, `demmWithdraw_full_coord_not_isPositiveVec`,
  `demmWithdraw_full_coord_not_isPositiveVec_reserves`, `demmWithdraw_full_coord_not_validState`.
- Subsection 4.6 Example 4.10 (`\label{ex:attack}`, `L629-643`): `example4_10_verification`.
- Subsection 4.6 Geometric TWAP (`L655-659`): `demmGeometricTWAP_pos`,
  `demmTWAPProvideWeights_pos`, `demmTWAPProvideWeights_const`,
  `demmGeometricTWAP_lt_of_le_of_lt`, `demmTWAPProvideWeights_sub_eq`,
  `demmTWAPProvideWeights_lt_current_weight_example`, `twap_negative_index_erratum_witness`.

## Formalization Notes

One Case-1 typographical discrepancy in `PortfolioArXiV.tex` (`arXiv:2507.22732v1`, Subsection 4.6,
`L656`) is witnessed under standard Lean axioms and repaired (logged in
`README.md#formalization-notes`): the product over `j = -k, …, 0` displays exponent `-j`
(`w_t^{(-j)} / r_t^{(-j)}`), which evaluates to positive superscripts `{0, …, k}` for any `k > 0`
(`twap_negative_index_erratum_witness`); `demmGeometricTWAP` and
`demmGeometricTWAP_lt_of_le_of_lt` formalize the intended historical window via `Fin (k + 1)`.
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### Dynamic Token Addition -/

/-- When adding token `n + 1` via `demmAddToken`, both the increase `w' t.castSucc - w t` in
LP token `t` circulation and the newly created circulation `w' (Fin.last n)` equal
`demmAddTokenMintedLP r w t dr_t` whenever `r t ≠ 0`. -/
theorem demmAddToken_lp_minted_eq {n : ℕ} (r w : Fin n → ℝ) {t : Fin n} (hrt : r t ≠ 0)
    (dr_t : ℝ) :
    demmAddTokenWeights r w t dr_t t.castSucc - w t = demmAddTokenMintedLP r w t dr_t ∧
    demmAddTokenWeights r w t dr_t (Fin.last n) = demmAddTokenMintedLP r w t dr_t := by
  refine ⟨?_, ?_⟩
  · rw [demmAddTokenWeights_castSucc_self, demmAddTokenMintedLP_def]
    field_simp [hrt]
    ring
  · rw [demmAddTokenWeights_last, demmAddTokenMintedLP_def]

/-- Helper lemma: the market-value-to-weight ratio `(r'_i p_i) / w'_i` of every token
`i : Fin (n + 1)` after adding token `n + 1` equals `(r_t p_t) / w_t` when `(r, w)` is
exponent-balanced and the deposited tokens `dr_t` and `r_new` have equal market value. -/
private theorem demmAddToken_value_div_weight_eq {n : ℕ} {r w : Fin n → ℝ}
    {p : Fin (n + 1) → ℝ} (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (hp : IsPositiveVec p)
    (heb : IsExponentBalanced r w (fun s => p s.castSucc))
    (t : Fin n) {dr_t r_new : ℝ} (hdr : 0 < dr_t)
    (hval : dr_t * p t.castSucc = r_new * p (Fin.last n)) (i : Fin (n + 1)) :
    let r' := demmAddTokenReserves r t dr_t r_new
    let w' := demmAddTokenWeights r w t dr_t
    (r' i * p i) / w' i = (r t * p t.castSucc) / w t := by
  intro r' w'
  have hp_old : IsPositiveVec (fun s : Fin n => p s.castSucc) := by
    rw [isPositiveVec_iff]
    intro s
    exact hp.pos s.castSucc
  have hratio := (isExponentBalanced_iff_div_weight_eq hr hp_old hw).mp heb
  have hrt : r t ≠ 0 := hr.ne_zero t
  have hwt : w t ≠ 0 := hw.ne_zero t
  have hrt_add : r t + dr_t ≠ 0 := (add_pos (hr.pos t) hdr).ne'
  have hdr_ne : dr_t ≠ 0 := hdr.ne'
  refine Fin.lastCases ?_ (fun s => ?_) i
  · simp only [r', w', demmAddTokenReserves_last, demmAddTokenWeights_last, ← hval]
    field_simp [hrt, hwt, hdr_ne]
  · by_cases hst : s = t
    · subst hst
      simp only [r', w', demmAddTokenReserves_castSucc_self, demmAddTokenWeights_castSucc_self]
      field_simp [hrt, hwt, hrt_add]
    · simp only [r', w', demmAddTokenReserves_castSucc_ne _ hst,
        demmAddTokenWeights_castSucc_ne _ _ hst]
      exact hratio s t

private theorem demmAddToken_reserves_pos {n : ℕ} {r : Fin n → ℝ} (hr : IsPositiveVec r)
    (t : Fin n) {dr_t r_new : ℝ} (hdr : 0 < dr_t) (hr_new : 0 < r_new) :
    IsPositiveVec (demmAddTokenReserves r t dr_t r_new) := by
  rw [isPositiveVec_iff]
  intro i
  refine Fin.lastCases ?_ (fun s => ?_) i
  · simpa using hr_new
  · by_cases hst : s = t
    · subst hst
      simpa using add_pos (hr.pos s) hdr
    · simpa [hst] using hr.pos s

private theorem demmAddToken_weights_pos {n : ℕ} {r w : Fin n → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (t : Fin n) {dr_t : ℝ} (hdr : 0 < dr_t) :
    IsPositiveVec (demmAddTokenWeights r w t dr_t) := by
  rw [isPositiveVec_iff]
  intro i
  refine Fin.lastCases ?_ (fun s => ?_) i
  · simpa using mul_pos (div_pos hdr (hr.pos t)) (hw.pos t)
  · by_cases hst : s = t
    · subst hst
      simpa using mul_pos (div_pos (add_pos (hr.pos s) hdr) (hr.pos s)) (hw.pos s)
    · simpa [hst] using hw.pos s

/-- Adding token `n + 1` via `demmAddToken` preserves the exponent-balanced property when the
deposited amounts `dr_t` of token `t` and `r_new` of token `n + 1` are strictly positive and have
equal market value `dr_t * p t.castSucc = r_new * p (Fin.last n)`. -/
theorem demmAddToken_isExponentBalanced {n : ℕ} {r w : Fin n → ℝ}
    {p : Fin (n + 1) → ℝ} (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (hp : IsPositiveVec p)
    (heb : IsExponentBalanced r w (fun s => p s.castSucc))
    (t : Fin n) {dr_t r_new : ℝ} (hdr : 0 < dr_t) (hr_new : 0 < r_new)
    (hval : dr_t * p t.castSucc = r_new * p (Fin.last n)) :
    let χ' := demmAddToken (r, w) t dr_t r_new
    IsExponentBalanced χ'.1 χ'.2 p := by
  intro χ'
  have hr' : IsPositiveVec (demmAddTokenReserves r t dr_t r_new) :=
    demmAddToken_reserves_pos hr t hdr hr_new
  have hw' : IsPositiveVec (demmAddTokenWeights r w t dr_t) :=
    demmAddToken_weights_pos hr hw t hdr
  simp only [χ', demmAddToken_def]
  rw [isExponentBalanced_def, hasTokenWeight_iff_div_weight_eq hr' hp hw']
  intro i j
  have hi := demmAddToken_value_div_weight_eq hr hw hp heb t hdr hval i
  have hj := demmAddToken_value_div_weight_eq hr hw hp heb t hdr hval j
  exact hi.trans hj.symm

/-- Adding token `n + 1` via `demmAddToken` preserves no-arbitrage equilibrium when the deposited
amounts `dr_t` and `r_new` are strictly positive and have equal market value. -/
theorem demmAddToken_isNoArbitrage {n : ℕ} {r w : Fin n → ℝ}
    {p : Fin (n + 1) → ℝ} (hp : IsPositiveVec p)
    (harb : IsNoArbitrage r w (fun s => p s.castSucc))
    (t : Fin n) {dr_t r_new : ℝ} (hdr : 0 < dr_t) (hr_new : 0 < r_new)
    (hval : dr_t * p t.castSucc = r_new * p (Fin.last n)) :
    let χ' := demmAddToken (r, w) t dr_t r_new
    IsNoArbitrage χ'.1 χ'.2 p := by
  intro χ'
  have heb := cpmm_isExponentBalanced_of_isNoArbitrage harb
  have heb' := demmAddToken_isExponentBalanced harb.pos_reserves harb.pos_weights hp heb
    t hdr hr_new hval
  have hr' : IsPositiveVec (demmAddTokenReserves r t dr_t r_new) :=
    demmAddToken_reserves_pos harb.pos_reserves t hdr hr_new
  simp only [χ', demmAddToken_def] at heb' ⊢
  exact (isExponentBalanced_iff_isNoArbitrage hr' hp).mp heb'

/-! ### Pool Splitting and Full Coordinate Withdrawal Domain Departure -/

/-- Pool splitting preserves the exponent-balanced property on each restricted sub-pool
`demmSplitSubpool χ A`. -/
theorem demmSplitSubpool_isExponentBalanced {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {p : ι → ℝ} (heb : IsExponentBalanced χ.1 χ.2 p) (A : Finset ι) :
    IsExponentBalanced (demmSplitSubpool χ A).1 (demmSplitSubpool χ A).2
      (fun t : ↥A => p t.1) := by
  rw [demmSplitSubpool_fst, demmSplitSubpool_snd]
  exact heb.comp (Subtype.val : ↥A → ι)

/-- Pool splitting preserves no-arbitrage equilibrium on each restricted sub-pool
`demmSplitSubpool χ A`. -/
theorem demmSplitSubpool_isNoArbitrage {ι : Type*} {χ : (ι → ℝ) × (ι → ℝ)}
    {p : ι → ℝ} (harb : IsNoArbitrage χ.1 χ.2 p) (A : Finset ι) :
    IsNoArbitrage (demmSplitSubpool χ A).1 (demmSplitSubpool χ A).2 (fun t : ↥A => p t.1) := by
  rw [demmSplitSubpool_fst, demmSplitSubpool_snd]
  exact harb.comp (Subtype.val : ↥A → ι)

/-- Redeeming restricted LP tokens `fun t : ↥A ↦ dw t.1` from the split sub-pool
`demmSplitSubpool χ A` returns the exact same token amounts as redeeming `dw` from the original
pool `χ`. -/
theorem demmSplitSubpool_withdrawnTokens {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ))
    (dw : ι → ℝ) (A : Finset ι) (a : ↥A) :
    demmWithdrawnTokens (demmSplitSubpool χ A).1 (demmSplitSubpool χ A).2
      (fun t : ↥A => dw t.1) a = demmWithdrawnTokens χ.1 χ.2 dw a.1 := by
  simp [demmSplitSubpool_def]

/-- Pool splitting commutes with liquidity withdrawal on each sub-pool: withdrawing
`fun t : ↥A ↦ dw t.1` from `demmSplitSubpool χ A` equals the restriction of `demmWithdraw χ dw`
to `A`. -/
theorem demmSplitSubpool_demmWithdraw {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ))
    (dw : ι → ℝ) (A : Finset ι) :
    demmWithdraw (demmSplitSubpool χ A) (fun t : ↥A => dw t.1) =
      demmSplitSubpool (demmWithdraw χ dw) A := by
  refine Prod.ext ?_ ?_ <;> ext a <;>
    simp [demmWithdraw_fst, demmWithdraw_snd, demmSplitSubpool_def,
      demmWithdrawReserves_apply, demmWithdrawWeights_apply]

/-- Under a genuine `Finset` partition `Disjoint A B` and `A ∪ B = univ`, the invariant function
factors as the product of the two split sub-pool invariant functions. -/
theorem demmSplitPool_invariantFun_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : (ι → ℝ) × (ι → ℝ)) {A B : Finset ι} (hdisj : Disjoint A B) (huniv : A ∪ B = univ) :
    invariantFun (demmSplitPool χ A B).1.2 (demmSplitPool χ A B).1.1 *
      invariantFun (demmSplitPool χ A B).2.2 (demmSplitPool χ A B).2.1 =
      invariantFun χ.2 χ.1 := by
  simp only [demmSplitPool_fst, demmSplitPool_snd, demmSplitSubpool_fst, demmSplitSubpool_snd,
    invariantFun_def]
  rw [prod_coe_sort A (fun t => χ.1 t ^ χ.2 t), prod_coe_sort B (fun t => χ.1 t ^ χ.2 t),
    ← prod_union hdisj, huniv]

/-- Under a genuine `Finset` partition `Disjoint A B` and `A ∪ B = univ`, total pool market value
splits additively across `demmSplitPool χ A B`. -/
theorem demmSplitPool_poolMarketValue_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : (ι → ℝ) × (ι → ℝ)) (p : ι → ℝ) {A B : Finset ι} (hdisj : Disjoint A B)
    (huniv : A ∪ B = univ) :
    poolMarketValue (demmSplitPool χ A B).1.1 (fun a : ↥A => p a.1) +
      poolMarketValue (demmSplitPool χ A B).2.1 (fun b : ↥B => p b.1) =
      poolMarketValue χ.1 p := by
  simp only [demmSplitPool_fst, demmSplitPool_snd, demmSplitSubpool_fst, poolMarketValue_def]
  rw [sum_coe_sort A (fun t => χ.1 t * p t), sum_coe_sort B (fun t => χ.1 t * p t),
    ← sum_union hdisj, huniv]

/-- If a token `t` with nonzero weight `w t ≠ 0` is completely withdrawn (`dw t = w t`), both its
remaining reserve `r'_t` and its remaining weight `w'_t` become zero, and the withdrawer receives
the entire reserve `r t`. -/
theorem demmWithdraw_full_coord_zero {ι : Type*} (r w dw : ι → ℝ) {t : ι}
    (hwt : w t ≠ 0) (hfull : dw t = w t) :
    demmWithdrawReserves r w dw t = 0 ∧
    demmWithdrawWeights w dw t = 0 ∧
    demmWithdrawnTokens r w dw t = r t := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hfull]
  · simp [hfull]
  · simp [hfull, div_self hwt]

/-- Full withdrawal of any token `t` (`dw t = w t`) violates positive remaining LP weights. -/
theorem demmWithdraw_full_coord_not_isPositiveVec {ι : Type*} (w dw : ι → ℝ) {t : ι}
    (hfull : dw t = w t) :
    ¬ IsPositiveVec (demmWithdrawWeights w dw) := by
  intro hw'
  have hpos := hw'.pos t
  rw [demmWithdrawWeights_apply, hfull, sub_self] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- Full withdrawal of any token `t` (`dw t = w t` with `w t ≠ 0`) zeroes its reserve coordinate
and therefore violates positive remaining pool reserves. -/
theorem demmWithdraw_full_coord_not_isPositiveVec_reserves {ι : Type*} (r w dw : ι → ℝ) {t : ι}
    (hwt : w t ≠ 0) (hfull : dw t = w t) :
    ¬ IsPositiveVec (demmWithdrawReserves r w dw) := by
  intro hr'
  have hpos := hr'.pos t
  have hzero : demmWithdrawReserves r w dw t = 0 :=
    (demmWithdraw_full_coord_zero r w dw hwt hfull).1
  rw [hzero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- Full withdrawal of any token `t` (`dw t = χ.2 t`) from a reachable DEMM state
`DEMMValidState χ L` exits the positive reachable-state domain: no LP supply vector `L'` makes
`demmWithdraw χ dw` a reachable state. -/
theorem demmWithdraw_full_coord_not_validState {ι : Type*} [DecidableEq ι]
    {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ} (h : DEMMValidState χ L)
    (dw : ι → ℝ) {t : ι} (hfull : dw t = χ.2 t) :
    ¬ ∃ L' : ι → ℝ, DEMMValidState (demmWithdraw χ dw) L' := by
  rintro ⟨L', h'⟩
  exact demmWithdraw_full_coord_not_isPositiveVec_reserves χ.1 χ.2 dw
    (h.pos_weights.ne_zero t) hfull
    (by simpa only [demmWithdraw_fst] using h'.pos_reserves)

/-! ### Flash Loan Attack Example and Geometric TWAP Countermeasure -/

/-- Verification of two-step flash-loan attack accounting against instantaneous DEMM exponent
updates: starting from the exponent-balanced pool `χ₀ = ((4, 10), (1, 1))` at prices `($5, $2)`
with `36` units of token `s` (worth `$180`):
1. Step 1: swapping `36` token `s` yields `9` token `t`, leaving `χ₁ = ((40, 1), (1, 1))`.
2. Step 2: depositing `(0, 1)` (1 token `t`) mints `(0, 1)` LP tokens and updates the pool to
   `χ₂ = ((40, 2), (1, 2))`.
3. Step 3: swapping the remaining `8` token `t` yields `38.4` (`192 / 5`) token `s`, leaving
   `χ₃ = ((1.6, 10), (1, 2))`.
4. Step 4: redeeming `(0, 1)` LP tokens returns `5` token `t`, leaving `χ₄ = ((1.6, 5), (1, 1))`,
   for `(38.4, 5)` worth `$202` (`+$22` net profit).
5. With fixed exponent `w = (1, 1)` in Step 3, swapping `8` token `t` returns only `32` token `s`
   (ending with `(32, 5)` worth `$170`, losing `4` token `s` against `5` token `t`). -/
theorem example4_10_verification :
    let initReserves : Fin 2 → ℝ := ![4, 10]
    let prices : Fin 2 → ℝ := ![5, 2]
    let step2Deposit : Fin 2 → ℝ := ![0, 1]
    let step4Redeem : Fin 2 → ℝ := ![0, 1]
    let χ0 := demmInitialize initReserves
    let out1 := demmTradeOut χ0 0 1 36
    let χ1 := demmTrade χ0 0 1 36
    let lp2 := demmMintedLP χ1.1 χ1.2 step2Deposit
    let χ2 := demmProvide χ1 step2Deposit
    let out3 := demmTradeOut χ2 1 0 8
    let χ3 := demmTrade χ2 1 0 8
    let out4 := demmWithdrawnTokens χ3.1 χ3.2 step4Redeem
    let χ4 := demmWithdraw χ3 step4Redeem
    let fixedOut3 := cpmmTradeOut χ2.1 χ0.2 1 0 8
    IsExponentBalanced χ0.1 χ0.2 prices ∧
    out1 = 9 ∧
    χ1.1 0 = 40 ∧ χ1.1 1 = 1 ∧ χ1.2 0 = 1 ∧ χ1.2 1 = 1 ∧
    lp2 0 = 0 ∧ lp2 1 = 1 ∧
    χ2.1 0 = 40 ∧ χ2.1 1 = 2 ∧ χ2.2 0 = 1 ∧ χ2.2 1 = 2 ∧
    out3 = 38.4 ∧
    χ3.1 0 = 1.6 ∧ χ3.1 1 = 10 ∧ χ3.2 0 = 1 ∧ χ3.2 1 = 2 ∧
    out4 0 = 0 ∧ out4 1 = 5 ∧
    χ4.1 0 = 1.6 ∧ χ4.1 1 = 5 ∧ χ4.2 0 = 1 ∧ χ4.2 1 = 1 ∧
    out3 - 36 = 2.4 ∧
    poolMarketValue ![36, 0] prices = 180 ∧
    poolMarketValue ![out3, out4 1] prices = 202 ∧
    poolMarketValue ![out3, out4 1] prices -
      poolMarketValue ![36, 0] prices = 22 ∧
    fixedOut3 = 32 ∧
    36 - fixedOut3 = 4 ∧
    poolMarketValue ![fixedOut3, out4 1] prices = 170 := by
  intro initReserves prices step2Deposit step4Redeem χ0 out1 χ1 lp2 χ2 out3 χ3 out4 χ4 fixedOut3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨by rw [show χ0.2 = (demmInitialize initReserves).2 by rfl, demmInitialize_snd,
                  ← demmInitialLP_def]
               exact demmInitialLP_isPositiveVec (Fin 2),
      20, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ0, demmInitialize_fst, demmInitialize_snd, initReserves, prices]
  · norm_num [out1, demmTradeOut_apply, cpmmTradeOut_def, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves]
  · norm_num [χ1, demmTrade_fst, cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves]
  · norm_num [χ1, demmTrade_fst, cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves]
  · norm_num [χ1, demmTrade_snd, χ0, demmInitialize_snd]
  · norm_num [χ1, demmTrade_snd, χ0, demmInitialize_snd]
  · norm_num [lp2, demmMintedLP_apply, χ1, demmTrade_fst, demmTrade_snd, cpmmTradeReserves_def,
      cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [lp2, demmMintedLP_apply, χ1, demmTrade_fst, demmTrade_snd, cpmmTradeReserves_def,
      cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [χ2, demmProvide_fst, demmProvideReserves_apply, χ1, demmTrade_fst,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [χ2, demmProvide_fst, demmProvideReserves_apply, χ1, demmTrade_fst,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [χ2, demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [χ2, demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [out3, demmTradeOut_apply, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [χ3, demmTrade_fst, cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst,
      demmProvide_snd, demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_snd,
      χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [χ3, demmTrade_fst, cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst,
      demmProvide_snd, demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_snd,
      χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [χ3, demmTrade_snd, χ2, demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [χ3, demmTrade_snd, χ2, demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [out4, demmWithdrawnTokens_apply, χ3, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves, step2Deposit, step4Redeem]
  · norm_num [out4, demmWithdrawnTokens_apply, χ3, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves, step2Deposit, step4Redeem]
  · norm_num [χ4, demmWithdraw_fst, demmWithdrawReserves_apply, χ3, χ1, demmTrade_fst,
      demmTrade_snd, cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves, step2Deposit, step4Redeem]
  · norm_num [χ4, demmWithdraw_fst, demmWithdrawReserves_apply, χ3, χ1, demmTrade_fst,
      demmTrade_snd, cpmmTradeReserves_def, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ0, demmInitialize_fst,
      demmInitialize_snd, initReserves, step2Deposit, step4Redeem]
  · norm_num [χ4, demmWithdraw_snd, demmWithdrawWeights_apply, χ3, demmTrade_snd, χ2,
      demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst, cpmmTradeReserves_def,
      cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit,
      step4Redeem]
  · norm_num [χ4, demmWithdraw_snd, demmWithdrawWeights_apply, χ3, demmTrade_snd, χ2,
      demmProvide_snd, demmProvideWeights_apply, χ1, demmTrade_fst, cpmmTradeReserves_def,
      cpmmTradeOut_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit,
      step4Redeem]
  · norm_num [out3, demmTradeOut_apply, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, prices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, out3, out4, demmTradeOut_apply,
      cpmmTradeOut_def, demmWithdrawnTokens_apply, χ3, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit,
      step4Redeem, prices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, out3, out4, demmTradeOut_apply,
      cpmmTradeOut_def, demmWithdrawnTokens_apply, χ3, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit,
      step4Redeem, prices]
  · norm_num [fixedOut3, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvideReserves_apply, χ1,
      demmTrade_fst, cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [fixedOut3, cpmmTradeOut_def, χ2, demmProvide_fst, demmProvideReserves_apply, χ1,
      demmTrade_fst, cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd,
      initReserves, step2Deposit]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, fixedOut3, out4, cpmmTradeOut_def,
      demmWithdrawnTokens_apply, χ3, χ2, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, χ1, demmTrade_fst, demmTrade_snd,
      cpmmTradeReserves_def, χ0, demmInitialize_fst, demmInitialize_snd, initReserves, step2Deposit,
      step4Redeem, prices]

/-- Positivity of `demmGeometricTWAP history t` whenever every historical block has strictly
positive reserves and weights at token `t`. -/
theorem demmGeometricTWAP_pos {ι : Type*} {k : ℕ}
    {history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)} {t : ι}
    (hr : ∀ j : Fin (k + 1), 0 < (history j).1 t)
    (hw : ∀ j : Fin (k + 1), 0 < (history j).2 t) :
    0 < demmGeometricTWAP history t := by
  rw [demmGeometricTWAP_def]
  exact Real.rpow_pos_of_pos (prod_pos fun j _ => div_pos (hw j) (hr j)) _

/-- Positivity of `demmTWAPProvideWeights r dr history t` when `0 < r t + dr t` and every
historical block has positive reserves and weights at `t`. -/
theorem demmTWAPProvideWeights_pos {ι : Type*} {k : ℕ} {r dr : ι → ℝ}
    {history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)} {t : ι}
    (hr_new : 0 < r t + dr t)
    (hr : ∀ j : Fin (k + 1), 0 < (history j).1 t)
    (hw : ∀ j : Fin (k + 1), 0 < (history j).2 t) :
    0 < demmTWAPProvideWeights r dr history t := by
  rw [demmTWAPProvideWeights_apply]
  exact mul_pos hr_new (demmGeometricTWAP_pos hr hw)

/-- When the historical pool states have a constant LP-to-reserve ratio
`w^{(j)}_t / r^{(j)}_t = w_t / r_t` across the window, `demmGeometricTWAP` equals `w_t / r_t` and
`demmTWAPProvideWeights` reduces identically to `demmProvideWeights`. -/
theorem demmTWAPProvideWeights_const {ι : Type*} {k : ℕ} {r w dr : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) :
    demmTWAPProvideWeights r dr (fun _ : Fin (k + 1) => (r, w)) =
      demmProvideWeights r w dr := by
  ext t
  simp only [demmTWAPProvideWeights_apply, demmGeometricTWAP_def, demmProvideWeights_apply]
  have hratio_pos : 0 < w t / r t := div_pos (hw.pos t) (hr.pos t)
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hratio_pos.le, Nat.cast_add, Nat.cast_one,
    mul_one_div_cancel hk_ne, Real.rpow_one]
  ring

/-- Flash-loan skew dampening under Geometric TWAP: if every block in the window has LP-to-reserve
ratio at most `M` and at least one historical block `j₀` has strictly smaller ratio `< M`, then
`demmGeometricTWAP history t < M`. -/
theorem demmGeometricTWAP_lt_of_le_of_lt {ι : Type*} {k : ℕ}
    {history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)} {t : ι} {M : ℝ}
    (hr : ∀ j : Fin (k + 1), 0 < (history j).1 t)
    (hw : ∀ j : Fin (k + 1), 0 < (history j).2 t)
    (hle : ∀ j : Fin (k + 1), (history j).2 t / (history j).1 t ≤ M)
    (hlt : ∃ j₀ : Fin (k + 1), (history j₀).2 t / (history j₀).1 t < M) :
    demmGeometricTWAP history t < M := by
  obtain ⟨j₀, hj₀⟩ := hlt
  have hr_pos : ∀ j : Fin (k + 1), 0 < (history j).2 t / (history j).1 t :=
    fun j => div_pos (hw j) (hr j)
  have hM_pos : 0 < M := (hr_pos j₀).trans hj₀
  have hprod_pos : 0 < ∏ j : Fin (k + 1), ((history j).2 t / (history j).1 t) :=
    prod_pos fun j _ => hr_pos j
  have hrest_pos : 0 < ∏ j ∈ univ.erase j₀, ((history j).2 t / (history j).1 t) :=
    prod_pos fun j _ => hr_pos j
  have hrest_le : ∏ j ∈ univ.erase j₀, ((history j).2 t / (history j).1 t) ≤ M ^ k := by
    calc
      ∏ j ∈ univ.erase j₀, ((history j).2 t / (history j).1 t)
          ≤ ∏ _j ∈ univ.erase j₀, M := prod_le_prod₀ (fun j _ => (hr_pos j).le) fun j _ => hle j
      _ = M ^ k := by
        rw [prod_const, card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
  have hprod_lt :
      ∏ j : Fin (k + 1), ((history j).2 t / (history j).1 t) < M ^ (k + 1) := by
    rw [← mul_prod_erase univ (fun j => (history j).2 t / (history j).1 t) (mem_univ j₀),
      pow_succ']
    calc
      ((history j₀).2 t / (history j₀).1 t) *
          ∏ j ∈ univ.erase j₀, ((history j).2 t / (history j).1 t)
          < M * ∏ j ∈ univ.erase j₀, ((history j).2 t / (history j).1 t) :=
            mul_lt_mul_of_pos_right hj₀ hrest_pos
      _ ≤ M * M ^ k := mul_le_mul_of_nonneg_left hrest_le hM_pos.le
  rw [demmGeometricTWAP_def]
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hrpow := Real.rpow_lt_rpow hprod_pos.le hprod_lt hk_pos
  have hrhs : ((M ^ (k + 1) : ℝ) ^ (1 / ((k : ℝ) + 1))) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hk_ne, Real.rpow_one]
  rwa [hrhs] at hrpow

/-- Algebraic difference between the TWAP-updated weight `w'_t = (r_t + Δr_t) G_t` and a current
weight `w_cur t`. -/
theorem demmTWAPProvideWeights_sub_eq {ι : Type*} {k : ℕ} (r dr w_cur : ι → ℝ)
    (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)) (t : ι) :
    demmTWAPProvideWeights r dr history t - w_cur t =
      (r t + dr t) * demmGeometricTWAP history t - w_cur t := by
  rw [demmTWAPProvideWeights_apply]

/-- Flash-loan skew dampening example for `k = 1` with prior block `χ₀ = ((4, 10), (1, 1))`,
skewed current block `χ₁ = ((40, 1), (1, 1))`, and deposit `Δr = (0, 1)`:
1. `demmGeometricTWAP history 1 = 1 / √10 < 1 = χ₁.2 1 / χ₁.1 1`, so `demmTWAPProvideWeights`
   strictly dampens `demmProvideWeights` (`< 2`).
2. Furthermore, `(1 + 1) * (1 / √10) < 1 = χ₁.2 1`, illustrating that literally replacing
   the exponent update by `(r_t + Δr_t) G_t` can reduce `w'_t` below the existing LP supply `w_t`
   when `r_t G_t < w_t` and `Δr_t` is small. -/
theorem demmTWAPProvideWeights_lt_current_weight_example :
    let χ0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := ((![4, 10] : Fin 2 → ℝ), ![1, 1])
    let χ1 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := ((![40, 1] : Fin 2 → ℝ), ![1, 1])
    let history : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) := ![χ0, χ1]
    demmGeometricTWAP history 1 < χ1.2 1 / χ1.1 1 ∧
    demmTWAPProvideWeights χ1.1 ![0, 1] history 1 <
      demmProvideWeights χ1.1 χ1.2 ![0, 1] 1 ∧
    demmTWAPProvideWeights χ1.1 ![0, 1] history 1 < χ1.2 1 := by
  intro χ0 χ1 history
  have htwap : demmGeometricTWAP history 1 = ((1 : ℝ) / 10) ^ ((1 : ℝ) / 2) := by
    rw [demmGeometricTWAP_def, Fin.prod_univ_two]
    norm_num [history, χ0, χ1]
  have hgt_pos : 0 < ((1 : ℝ) / 10) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have htwap_lt_half : demmGeometricTWAP history 1 < 1 / 2 := by
    rw [htwap]
    by_contra hle
    push Not at hle
    have hsq : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (((1 : ℝ) / 10) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hle (by norm_num)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hsq
    norm_num at hsq
  refine ⟨?_, ?_, ?_⟩
  · have hcur : χ1.2 1 / χ1.1 1 = 1 := by norm_num [χ1]
    linarith
  · rw [demmTWAPProvideWeights_apply, demmProvideWeights_apply]
    have hcur_w : χ1.1 1 = 1 ∧ χ1.2 1 = 1 := by norm_num [χ1]
    rw [hcur_w.1, hcur_w.2]
    norm_num
    linarith
  · rw [demmTWAPProvideWeights_apply]
    have hcur_w : χ1.1 1 = 1 ∧ χ1.2 1 = 1 := by norm_num [χ1]
    rw [hcur_w.1, hcur_w.2]
    norm_num
    linarith

/-- Witness for the TWAP window index sign inversion: when historical blocks are indexed
`-k, …, -1, 0` (`k > 0`), negating `j = -k` gives `k ∉ Set.Icc (-k) 0`, mapping negative
history offsets onto positive superscripts `{0, 1, …, k}`. -/
theorem twap_negative_index_erratum_witness {k : ℕ} (hk : 0 < k) :
    -( -(k : ℤ) ) = (k : ℤ) ∧ (k : ℤ) ∉ Set.Icc (-(k : ℤ)) 0 := by
  refine ⟨neg_neg (k : ℤ), ?_⟩
  simp only [Set.mem_Icc, not_and, not_le]
  intro _
  exact Int.natCast_pos.mpr hk

end

end Papers.arxiv_2507_22732
