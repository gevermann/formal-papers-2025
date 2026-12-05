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

public import Papers.arxiv_2507_22732.PriceImpact

import Mathlib.Tactic

/-!
# Impermanent Loss and Impermanent Gain (`arXiv:2507.22732v1`)

This module formalizes universal impermanent loss inequalities, multi-LP divergence conservation,
zero-sum impermanent gain transfer, and numerical loss/gain verifications from Wittawat
Kositwattanarerk, *"Dynamic Exponent Market Maker: Personalized Portfolio Manager and One Pool to
Trade Them All"* (`arXiv:2507.22732v1`).

## Main declarations

- Pool-level impermanent loss: `pool_netValueDivergence_nonpos`,
  `pool_netValueDivergence_neg_of_ne`, `pool_netValueDivergence_eq_zero_iff`,
  `pool_netValueDivergence_neg_of_not_isExponentBalanced`,
  `pool_netValueDivergence_neg_of_relPrice_ne`, `pool_relativeValueRatio_le_one`,
  `pool_relativeValueRatio_lt_one_of_ne`.
- CPMM LP share impermanent loss: `cpmm_share_relativeValueRatio_eq`,
  `cpmm_share_netValueDivergence_nonpos`, `cpmm_share_netValueDivergence_neg_of_ne`.
- Multi-LP divergence conservation and two-LP transfer: `demm_multi_lp_divergence_sum`,
  `demm_two_lp_impermanent_gain_implies_worse_loss`.
- Concrete impermanent loss and gain verifications and errata disproofs:
  `example4_4_verification`, `example4_5_verification`, `example4_5_figure4_ordering`,
  `example4_6_literal_text_disproof`, `example4_6_verification`,
  `example4_7_literal_ref_disproof`, `example4_7_verification`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Subsections 4.3–4.4 general discussion (`L394-396,483-487,569-572`):
  `pool_netValueDivergence_*`, `pool_relativeValueRatio_*`, `cpmm_share_*`,
  `demm_multi_lp_divergence_sum`, `demm_two_lp_impermanent_gain_implies_worse_loss`.
- Subsection 4.3 Example 4.4 (`\label{ex:loss}`, `L474-478`) & Figure 2 (`\label{f:loss}`,
  `L398-472`): `example4_4_verification`.
- Subsection 4.4 Example 4.5 (`\label{ex:one-sided1}`, `L568-572`), Figure 3 (`\label{f:one-sided}`,
  `L489-566`), & Figure 4 (`\label{f:graph}`, `Graph3.pdf`, `L574-579`): `example4_5_verification`,
  `example4_5_figure4_ordering`.
- Subsection 4.4 Example 4.6 (`\label{ex:one-sided2}`, `L583-587`):
  `example4_6_literal_text_disproof`, `example4_6_verification`.
- Subsection 4.4 Example 4.7 (`\label{ex:one-sided3}`, `L591-593`):
  `example4_7_literal_ref_disproof`, `example4_7_verification`.

## Formalization Notes

Two Case-1 typographical discrepancies in `PortfolioArXiV.tex` (`arXiv:2507.22732v1`) are proved
under standard Lean axioms and repaired here (logged in `README.md#formalization-notes`):
1. Example 4.6 (`\label{ex:one-sided2}`, `L584`): literal text writes `"8 token s"` and
   `"1 LP token s"` while referring to Dave's one-sided token-`t` deposit from Example 4.3;
   refuted in `example4_6_literal_text_disproof` and repaired in
   `example4_6_verification`.
2. Example 4.7 (`\label{ex:one-sided3}`, `L592`): literal text writes `"\ref{ex:one-sided1}"`
   instead of `"\ref{ex:one-sided2}"`; refuted in `example4_7_literal_ref_disproof` and repaired in
   `example4_7_verification`.
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### General Impermanent Loss and Divergence Conservation Theorems -/

/-- If a pool with positive reserves `r` and weights `w` moves along the constant-product
invariant hypersurface `invariantFun w r' = invariantFun w r` to a positive reserve vector `r'`
that is exponent-balanced at prices `p'`, then `netValueDivergence r r' p' ≤ 0`. -/
theorem pool_netValueDivergence_nonpos {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) :
    netValueDivergence r r' p' ≤ 0 := by
  rw [netValueDivergence_def, sub_nonpos]
  exact cpmm_poolMarketValue_le_of_invariantFun_eq hr' hr hw hp' heb' hinv.symm

/-- Strict impermanent loss for the pool whenever `r' ≠ r` along `invariantFun w r' = invariantFun
w r`. -/
theorem pool_netValueDivergence_neg_of_ne {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) (hne : r' ≠ r) :
    netValueDivergence r r' p' < 0 := by
  rw [netValueDivergence_def, sub_neg]
  exact cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne hr' hr hw hp' heb' hinv.symm hne.symm

/-- Along `invariantFun w r' = invariantFun w r` with `r'` exponent-balanced at `p'`, the pool's
net value divergence vanishes if and only if reserves did not change (`r' = r`). -/
theorem pool_netValueDivergence_eq_zero_iff {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) :
    netValueDivergence r r' p' = 0 ↔ r' = r := by
  constructor
  · intro hzero
    by_contra hne
    have hlt := pool_netValueDivergence_neg_of_ne hr hr' hw hp' heb' hinv hne
    linarith
  · intro heq
    subst heq
    rw [netValueDivergence_def, sub_self]

/-- Strict impermanent loss whenever the initial reserves `r` are no longer exponent-balanced at the
new market prices `p'`. -/
theorem pool_netValueDivergence_neg_of_not_isExponentBalanced {ι : Type*} [Fintype ι]
    {r r' w p' : ι → ℝ} (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) (hnot : ¬ IsExponentBalanced r w p') :
    netValueDivergence r r' p' < 0 := by
  refine pool_netValueDivergence_neg_of_ne hr hr' hw hp' heb' hinv ?_
  intro heq
  apply hnot
  rwa [← heq]

/-- Unless all relative market prices remain unchanged, an exponent-balanced pool incurs strictly
negative net value divergence: if `r` is exponent-balanced at `p`, `r'` is exponent-balanced at `p'`
with the same invariant value, and `p' s / p' t ≠ p s / p t` for some `s, t`, then
`netValueDivergence r r' p' < 0`. -/
theorem pool_netValueDivergence_neg_of_relPrice_ne {ι : Type*} [Fintype ι]
    {r r' w p p' : ι → ℝ} (hr : IsPositiveVec r) (hr' : IsPositiveVec r')
    (hw : IsPositiveVec w) (hp : IsPositiveVec p) (hp' : IsPositiveVec p')
    (heb : IsExponentBalanced r w p) (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r)
    {s t : ι} (hrel : p' s / p' t ≠ p s / p t) :
    netValueDivergence r r' p' < 0 := by
  refine pool_netValueDivergence_neg_of_not_isExponentBalanced hr hr' hw hp' heb' hinv ?_
  intro heb_new
  have h1 : (r s * p s) / (r t * p t) = w s / w t := heb.ratio_eq s t
  have h2 : (r s * p' s) / (r t * p' t) = w s / w t := heb_new.ratio_eq s t
  have hrs : r s ≠ 0 := hr.ne_zero s
  have hrt : r t ≠ 0 := hr.ne_zero t
  have hps : p s ≠ 0 := hp.ne_zero s
  have hpt : p t ≠ 0 := hp.ne_zero t
  have hps' : p' s ≠ 0 := hp'.ne_zero s
  have hpt' : p' t ≠ 0 := hp'.ne_zero t
  apply hrel
  have heq : (r s * p' s) / (r t * p' t) = (r s * p s) / (r t * p t) := h2.trans h1.symm
  have hmul : (r s / r t) * (p' s / p' t) = (r s / r t) * (p s / p t) := by
    calc
      (r s / r t) * (p' s / p' t) = (r s * p' s) / (r t * p' t) := by ring
      _ = (r s * p s) / (r t * p t) := heq
      _ = (r s / r t) * (p s / p t) := by ring
  exact mul_left_cancel₀ (div_ne_zero hrs hrt) hmul

/-- On any nonempty token set `ι`, under positive reserves, weights, and prices, an
exponent-balanced move along the invariant surface satisfies `relativeValueRatio r r' p' ≤ 1`. -/
theorem pool_relativeValueRatio_le_one {ι : Type*} [Fintype ι] [Nonempty ι] {r r' w p' : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) :
    relativeValueRatio r r' p' ≤ 1 := by
  have hhold_pos : 0 < poolMarketValue r p' := poolMarketValue_pos hr hp'
  rw [relativeValueRatio_def, div_le_one hhold_pos]
  exact cpmm_poolMarketValue_le_of_invariantFun_eq hr' hr hw hp' heb' hinv.symm

/-- Strict relative impermanent loss (`relativeValueRatio r r' p' < 1`) when `r' ≠ r` along the
same invariant level set. -/
theorem pool_relativeValueRatio_lt_one_of_ne {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ}
    (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) (hne : r' ≠ r) :
    relativeValueRatio r r' p' < 1 := by
  have hnonempty : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    exact hne (funext fun t => False.elim (IsEmpty.false t))
  have hhold_pos : 0 < poolMarketValue r p' := poolMarketValue_pos hr hp'
  rw [relativeValueRatio_def, div_lt_one hhold_pos]
  exact cpmm_poolMarketValue_lt_of_invariantFun_eq_of_ne hr' hr hw hp' heb' hinv.symm hne.symm

/-- Scaling invariance of `relativeValueRatio` for any nonzero fractional share `θ ≠ 0` under
constant-product proportionality. -/
theorem cpmm_share_relativeValueRatio_eq {ι : Type*} [Fintype ι] {r r' p' : ι → ℝ} {θ : ℝ}
    (hθ : θ ≠ 0) :
    relativeValueRatio (fun t => θ * r t) (fun t => θ * r' t) p' = relativeValueRatio r r' p' := by
  simp only [relativeValueRatio_def, poolMarketValue_def, mul_assoc, ← mul_sum]
  exact mul_div_mul_left _ _ hθ

/-- Any non-negative fractional share `θ ≥ 0` of an exponent-balanced CPMM move along the
invariant surface satisfies `netValueDivergence (fun t ↦ θ * r t) (fun t ↦ θ * r' t) p' ≤ 0`. -/
theorem cpmm_share_netValueDivergence_nonpos {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) :
    netValueDivergence (fun t => θ * r t) (fun t => θ * r' t) p' ≤ 0 := by
  have hscale :
      netValueDivergence (fun t => θ * r t) (fun t => θ * r' t) p' =
        θ * netValueDivergence r r' p' := by
    simp only [netValueDivergence_def, poolMarketValue_def, mul_assoc, ← mul_sum, ← mul_sub]
  rw [hscale]
  exact mul_nonpos_of_nonneg_of_nonpos hθ
    (pool_netValueDivergence_nonpos hr hr' hw hp' heb' hinv)

/-- Strict CPMM share impermanent loss when `θ > 0` and `r' ≠ r`. -/
theorem cpmm_share_netValueDivergence_neg_of_ne {ι : Type*} [Fintype ι] {r r' w p' : ι → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hr : IsPositiveVec r) (hr' : IsPositiveVec r') (hw : IsPositiveVec w)
    (hp' : IsPositiveVec p') (heb' : IsExponentBalanced r' w p')
    (hinv : invariantFun w r' = invariantFun w r) (hne : r' ≠ r) :
    netValueDivergence (fun t => θ * r t) (fun t => θ * r' t) p' < 0 := by
  have hscale :
      netValueDivergence (fun t => θ * r t) (fun t => θ * r' t) p' =
        θ * netValueDivergence r r' p' := by
    simp only [netValueDivergence_def, poolMarketValue_def, mul_assoc, ← mul_sum, ← mul_sub]
  rw [hscale]
  exact mul_neg_of_pos_of_neg hθ
    (pool_netValueDivergence_neg_of_ne hr hr' hw hp' heb' hinv hne)

/-- Multi-LP zero-sum divergence conservation over an arbitrary finite index set `S : Finset κ` of
liquidity providers: if individual deposits `rLP k` sum to `r` and LP holdings `wLP k` sum to `w`,
their individual net value divergences sum identically to `netValueDivergence r r' p'`. -/
theorem demm_multi_lp_divergence_sum {ι κ : Type*} [Fintype ι] (S : Finset κ)
    {rLP : κ → ι → ℝ} {wLP : κ → ι → ℝ} {r r' w p' : ι → ℝ}
    (hr_sum : ∀ t : ι, ∑ k ∈ S, rLP k t = r t)
    (hw_sum : ∀ t : ι, ∑ k ∈ S, wLP k t = w t)
    (hw : IsPositiveVec w) :
    ∑ k ∈ S, netValueDivergence (rLP k) (demmWithdrawnTokens r' w (wLP k)) p' =
      netValueDivergence r r' p' := by
  simp only [netValueDivergence_def, poolMarketValue_def]
  rw [sum_sub_distrib, sum_comm, sum_comm (s := S) (t := univ)]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    simp only [demmWithdrawnTokens_apply, mul_assoc]
    have hwt : w t ≠ 0 := hw.ne_zero t
    calc
      ∑ k ∈ S, r' t * (wLP k t / w t * p' t)
          = r' t * ((∑ k ∈ S, wLP k t) / w t * p' t) := by
            rw [← mul_sum, ← sum_mul, ← sum_div]
      _ = r' t * (w t / w t * p' t) := by rw [hw_sum t]
      _ = r' t * p' t := by rw [div_self hwt, one_mul]
  · refine sum_congr rfl fun t _ => ?_
    rw [← sum_mul, hr_sum t]

/-- Zero-sum divergence transfer for two DEMM liquidity providers: if `rA + rB = r` and
`wA + wB = w` with `w` strictly positive, their individual net value divergences sum to the pool's
net value divergence; hence a strict gain for the first provider forces a strictly worse loss on
the second than on the pool as a whole. -/
theorem demm_two_lp_impermanent_gain_implies_worse_loss {ι : Type*} [Fintype ι]
    {rA rB r r' wA wB w p' : ι → ℝ}
    (hr_sum : ∀ t, rA t + rB t = r t)
    (hw_sum : ∀ t, wA t + wB t = w t)
    (hw : IsPositiveVec w) :
    let outA := demmWithdrawnTokens r' w wA
    let outB := demmWithdrawnTokens r' w wB
    netValueDivergence rA outA p' + netValueDivergence rB outB p' =
      netValueDivergence r r' p' ∧
    (0 < netValueDivergence rA outA p' →
      netValueDivergence rB outB p' < netValueDivergence r r' p') := by
  intro outA outB
  have hsum := demm_multi_lp_divergence_sum (S := (univ : Finset (Fin 2)))
    (rLP := ![rA, rB]) (wLP := ![wA, wB]) (r := r) (r' := r') (w := w) (p' := p')
    (fun t => by simpa [Fin.sum_univ_two] using hr_sum t)
    (fun t => by simpa [Fin.sum_univ_two] using hw_sum t) hw
  have hsum2 : netValueDivergence rA outA p' + netValueDivergence rB outB p' =
      netValueDivergence r r' p' := by
    simpa [Fin.sum_univ_two, outA, outB] using hsum
  exact ⟨hsum2, fun hgain => by linarith⟩

/-! ### Multi-LP Impermanent Loss Numerical Verification -/

/-- Numerical verification of two-LP impermanent loss comparing Hold, solo CPMM (`1 : 1` and
`1 : 3`), and shared DEMM allocations at prices `($64, $5)` from initial prices `($2, $10)`:
1. For the first LP (`(20, 4)`, initially `($40, $40)` = `$80`), at `($64, $5)`:
   - Holding: `(20, 4)` worth `($1280, $20)` = `$1300`.
   - Solo `1 : 1` CPMM: `(2.5, 32)` worth `($160, $160)` = `$320`, preserving invariant and balance.
   - Shared DEMM: `(1.25, 16)` worth `($80, $80)` = `$160`.
2. For the second LP (`(20, 12)`, initially `($40, $120)` = `$160`), at `($64, $5)`:
   - Holding: `(20, 12)` worth `($1280, $60)` = `$1340`.
   - Solo `1 : 3` CPMM: `(5 / (4 √2), 24 √2)` worth `(40 √2, 120 √2)` (`≈ ($56.57, $169.71)`),
     preserving `1:3` invariant and exponent balance.
   - Shared DEMM: `(1.25, 48)` worth `($80, $240)` = `$320`, with `160 √2 < 320 < 1340`. -/
theorem example4_4_verification :
    let initPrices : Fin 2 → ℝ := ![2, 10]
    let newPrices : Fin 2 → ℝ := ![64, 5]
    let aliceDeposit : Fin 2 → ℝ := ![20, 4]
    let bobDeposit : Fin 2 → ℝ := ![20, 12]
    let demmPostArbReserves : Fin 2 → ℝ := ![2.5, 64]
    let aliceCPMMWeights : Fin 2 → ℝ := ![1, 1]
    let aliceCPMMReserves : Fin 2 → ℝ := ![2.5, 32]
    let bobCPMMWeights : Fin 2 → ℝ := ![1, 3]
    let bobCPMMReserves : Fin 2 → ℝ := ![5 / (4 * Real.sqrt 2), 24 * Real.sqrt 2]
    let χ_demm := demmProvide (demmInitialize aliceDeposit) bobDeposit
    let aliceDEMM := demmWithdrawnTokens demmPostArbReserves χ_demm.2
      (demmInitialLP (Fin 2))
    let bobDEMM := demmWithdrawnTokens demmPostArbReserves χ_demm.2
      (demmMintedLP aliceDeposit (demmInitialLP (Fin 2)) bobDeposit)
    poolMarketValue aliceDeposit initPrices = 80 ∧
    poolMarketValue aliceDeposit newPrices = 1300 ∧
    poolMarketValue aliceCPMMReserves newPrices = 320 ∧
    poolMarketValue aliceDEMM newPrices = 160 ∧
    tokenMarketValue aliceDEMM newPrices 0 = 80 ∧
    tokenMarketValue aliceDEMM newPrices 1 = 80 ∧
    invariantFun aliceCPMMWeights aliceCPMMReserves =
      invariantFun aliceCPMMWeights aliceDeposit ∧
    IsExponentBalanced aliceCPMMReserves aliceCPMMWeights newPrices ∧
    poolMarketValue bobDeposit initPrices = 160 ∧
    poolMarketValue bobDeposit newPrices = 1340 ∧
    poolMarketValue bobDEMM newPrices = 320 ∧
    tokenMarketValue bobDEMM newPrices 0 = 80 ∧ tokenMarketValue bobDEMM newPrices 1 = 240 ∧
    invariantFun bobCPMMWeights bobCPMMReserves =
      invariantFun bobCPMMWeights bobDeposit ∧
    IsExponentBalanced bobCPMMReserves bobCPMMWeights newPrices ∧
    tokenMarketValue bobCPMMReserves newPrices 0 = 40 * Real.sqrt 2 ∧
    tokenMarketValue bobCPMMReserves newPrices 1 = 120 * Real.sqrt 2 ∧
    (56.565 : ℝ) < 40 * Real.sqrt 2 ∧ 40 * Real.sqrt 2 < 56.575 ∧
    (169.70 : ℝ) < 120 * Real.sqrt 2 ∧ 120 * Real.sqrt 2 < 169.715 ∧
    poolMarketValue bobCPMMReserves newPrices < poolMarketValue bobDEMM newPrices := by
  intro initPrices newPrices aliceDeposit bobDeposit demmPostArbReserves
    aliceCPMMWeights aliceCPMMReserves bobCPMMWeights bobCPMMReserves
    χ_demm aliceDEMM bobDEMM
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h40_tight_lt : (56.568 : ℝ) < 40 * Real.sqrt 2 := by
    have hsq : (56.568 : ℝ) ^ 2 < (40 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, hsqrt2_sq]
      norm_num
    nlinarith [hsqrt2_pos]
  have h40_tight_gt : 40 * Real.sqrt 2 < 56.569 := by
    have hsq : (40 * Real.sqrt 2) ^ 2 < (56.569 : ℝ) ^ 2 := by
      rw [mul_pow, hsqrt2_sq]
      norm_num
    nlinarith [hsqrt2_pos]
  have h40_lt : (56.565 : ℝ) < 40 * Real.sqrt 2 := by linarith
  have h40_gt : 40 * Real.sqrt 2 < 56.575 := by linarith
  have h120_lt : (169.70 : ℝ) < 120 * Real.sqrt 2 := by linarith
  have h120_gt : 120 * Real.sqrt 2 < 169.715 := by linarith
  have hbob_cpmm_0 : tokenMarketValue bobCPMMReserves newPrices 0 = 40 * Real.sqrt 2 := by
    norm_num [tokenMarketValue_apply, bobCPMMReserves, newPrices]
    field_simp [hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  have hbob_cpmm_1 : tokenMarketValue bobCPMMReserves newPrices 1 = 120 * Real.sqrt 2 := by
    norm_num [tokenMarketValue_apply, bobCPMMReserves, newPrices]
    ring
  have hbob_demm_val : poolMarketValue bobDEMM newPrices = 320 := by
    norm_num [poolMarketValue_def, Fin.sum_univ_two, bobDEMM, χ_demm, demmWithdrawnTokens_apply,
      demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, demmInitialLP_apply, aliceDeposit, bobDeposit, demmPostArbReserves,
      newPrices]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbob_demm_val, ?_, ?_, ?_, ?_,
    hbob_cpmm_0, hbob_cpmm_1, h40_lt, h40_gt, h120_lt, h120_gt, ?_⟩
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, aliceDeposit, initPrices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, aliceDeposit, newPrices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, aliceCPMMReserves, newPrices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, aliceDEMM, χ_demm, demmWithdrawnTokens_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      demmInitialLP_apply, aliceDeposit, bobDeposit, demmPostArbReserves, newPrices]
  · norm_num [tokenMarketValue_apply, aliceDEMM, χ_demm, demmWithdrawnTokens_apply, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, demmPostArbReserves, newPrices]
  · norm_num [tokenMarketValue_apply, aliceDEMM, χ_demm, demmWithdrawnTokens_apply, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply,
      aliceDeposit, bobDeposit, demmPostArbReserves, newPrices]
  · norm_num [invariantFun_fin_two, aliceCPMMReserves, aliceCPMMWeights, aliceDeposit]
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [aliceCPMMWeights],
      160, by norm_num, fun t => ?_⟩
    fin_cases t <;> norm_num [aliceCPMMReserves, aliceCPMMWeights, newPrices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, bobDeposit, initPrices]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, bobDeposit, newPrices]
  · norm_num [tokenMarketValue_apply, bobDEMM, χ_demm, demmWithdrawnTokens_apply,
      demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, aliceDeposit, bobDeposit, demmPostArbReserves, newPrices]
  · norm_num [tokenMarketValue_apply, bobDEMM, χ_demm, demmWithdrawnTokens_apply,
      demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, aliceDeposit, bobDeposit, demmPostArbReserves, newPrices]
  · simp only [invariantFun_fin_two, bobCPMMWeights, bobCPMMReserves, bobDeposit,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow1 : (5 / (4 * Real.sqrt 2) : ℝ) ^ (1 : ℝ) = 5 / (4 * Real.sqrt 2) :=
      Real.rpow_one _
    have hpow3 : (24 * Real.sqrt 2 : ℝ) ^ (3 : ℝ) = (24 * Real.sqrt 2) ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    rw [hpow1, hpow3]
    calc
      5 / (4 * Real.sqrt 2) * (24 * Real.sqrt 2) ^ (3 : ℕ)
          = 17280 * (Real.sqrt 2 ^ 2) * (Real.sqrt 2 / Real.sqrt 2) := by ring
      _ = 17280 * 2 * 1 := by rw [hsqrt2_sq, div_self hsqrt2_ne]
      _ = (20 : ℝ) ^ (1 : ℝ) * (12 : ℝ) ^ (3 : ℝ) := by norm_num
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [bobCPMMWeights],
      40 * Real.sqrt 2, by positivity, fun t => ?_⟩
    fin_cases t <;> norm_num [bobCPMMReserves, bobCPMMWeights, newPrices]
    · field_simp [hsqrt2_ne]
      nlinarith [hsqrt2_sq]
    · ring
  · rw [poolMarketValue_def, Fin.sum_univ_two]
    simp only [← tokenMarketValue_apply, hbob_cpmm_0, hbob_cpmm_1, hbob_demm_val]
    linarith

/-! ### Two-LP Impermanent Gain Verification -/

private theorem two_rpow_two_thirds_bounds :
    (1.5874 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) ∧ (2 : ℝ) ^ ((2 : ℝ) / 3) < 1.5875 := by
  have hcbrt_pos : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow3 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) = 4 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · by_contra hle
    push Not at hle
    have h1 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) ≤ (1.5874 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow hcbrt_pos.le hle (by norm_num)
    rw [hpow3] at h1
    norm_num at h1
  · by_contra hge
    push Not at hge
    have h1 : (1.5875 : ℝ) ^ (3 : ℝ) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hge (by norm_num)
    rw [hpow3] at h1
    norm_num at h1

/-- Numerical verification of two-LP one-sided impermanent gain at updated prices `($1, $10)`:
1. Hold values at `($1, $10)`: `$200` (pool `(40, 16)`), `$60` (first LP `(20, 4)`), `$140`
   (second LP `(20, 12)`).
2. Post-arbitrage state `r' = (40 * 2^(2/3), 8 * 2^(2/3))` preserves the invariant and is
   exponent-balanced at `($1, $10)`.
3. Decimal approximations (`63.50`, `12.70`, `31.75`, `3.17`, `9.52`, pool divergence `≈ -$9.5`,
   first LP gain `≈ +$3.5`, second LP loss `≈ -$13.01`) hold strictly, and the first LP achieves a
   strict impermanent gain while the second LP suffers worse loss than the pool. -/
theorem example4_5_verification :
    let p1 : Fin 2 → ℝ := ![1, 10]
    let rA : Fin 2 → ℝ := ![20, 4]
    let rB : Fin 2 → ℝ := ![20, 12]
    let χ' := demmProvide (demmInitialize rA) rB
    let r' : Fin 2 → ℝ := ![40 * (2 : ℝ) ^ ((2 : ℝ) / 3), 8 * (2 : ℝ) ^ ((2 : ℝ) / 3)]
    let aliceOut := demmWithdrawnTokens r' χ'.2 (demmInitialLP (Fin 2))
    let bobOut := demmWithdrawnTokens r' χ'.2 (demmMintedLP rA (demmInitialLP (Fin 2)) rB)
    poolMarketValue χ'.1 p1 = 200 ∧
    poolMarketValue rA p1 = 60 ∧
    poolMarketValue rB p1 = 140 ∧
    invariantFun χ'.2 r' = invariantFun χ'.2 χ'.1 ∧
    IsExponentBalanced r' χ'.2 p1 ∧
    poolMarketValue aliceOut p1 = 40 * (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    poolMarketValue bobOut p1 = 80 * (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    poolMarketValue r' p1 = 120 * (2 : ℝ) ^ ((2 : ℝ) / 3) ∧
    0 < netValueDivergence rA aliceOut p1 ∧
    1 < relativeValueRatio rA aliceOut p1 ∧
    netValueDivergence χ'.1 r' p1 < 0 ∧
    netValueDivergence rB bobOut p1 < netValueDivergence χ'.1 r' p1 ∧
    netValueDivergence rA aliceOut p1 + netValueDivergence rB bobOut p1 =
      netValueDivergence χ'.1 r' p1 ∧
    |r' 0 - 63.50| < 0.01 ∧ |r' 1 - 12.70| < 0.01 ∧
    |aliceOut 0 - 31.75| < 0.01 ∧ |aliceOut 1 - 3.17| < 0.01 ∧
    |bobOut 0 - 31.75| < 0.01 ∧ |bobOut 1 - 9.52| < 0.01 ∧
    |netValueDivergence χ'.1 r' p1 - (-9.5)| < 0.02 ∧
    |netValueDivergence rA aliceOut p1 - 3.5| < 0.01 ∧
    |netValueDivergence rB bobOut p1 - (-13.01)| < 0.01 := by
  intro p1 rA rB χ' r' aliceOut bobOut
  obtain ⟨hlow, hhigh⟩ := two_rpow_two_thirds_bounds
  have hcbrt_pos : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  have hhold_pool : poolMarketValue χ'.1 p1 = 200 := by
    norm_num [χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two, demmProvide_fst,
      demmProvideReserves_apply, demmInitialize_fst]
  have hhold_A : poolMarketValue rA p1 = 60 := by
    norm_num [rA, p1, poolMarketValue_def, Fin.sum_univ_two]
  have hhold_B : poolMarketValue rB p1 = 140 := by
    norm_num [rB, p1, poolMarketValue_def, Fin.sum_univ_two]
  have hval_A : poolMarketValue aliceOut p1 = 40 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [aliceOut, r', χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two,
      demmWithdrawnTokens_apply, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, demmInitialLP_apply]
    ring
  have hval_B : poolMarketValue bobOut p1 = 80 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [bobOut, r', χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two,
      demmWithdrawnTokens_apply, demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply,
      demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply]
    ring
  have hval_pool : poolMarketValue r' p1 = 120 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [r', p1, poolMarketValue_def, Fin.sum_univ_two]
    ring
  have ha0 : aliceOut 0 = 20 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [aliceOut, r', χ', rA, rB, demmWithdrawnTokens_apply, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply]
    ring
  have ha1 : aliceOut 1 = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [aliceOut, r', χ', rA, rB, demmWithdrawnTokens_apply, demmProvide_snd,
      demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply]
    ring
  have hb0 : bobOut 0 = 20 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [bobOut, r', χ', rA, rB, demmWithdrawnTokens_apply, demmMintedLP_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd]
    ring
  have hb1 : bobOut 1 = 6 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [bobOut, r', χ', rA, rB, demmWithdrawnTokens_apply, demmMintedLP_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd]
    ring
  refine ⟨hhold_pool, hhold_A, hhold_B, ?_, ?_, hval_A, hval_B, hval_pool, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [invariantFun_fin_two, r', χ', rA, rB, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hw0 : ((20 + 20) / 20 * 1 : ℝ) = 2 := by norm_num
    have hw1 : ((4 + 12) / 4 * 1 : ℝ) = 4 := by norm_num
    rw [hw0, hw1, Real.mul_rpow (by norm_num) hcbrt_pos.le,
      Real.mul_rpow (by norm_num) hcbrt_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (40 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3 * 2) *
          ((8 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3 * 4))
          = (40 : ℝ) ^ (2 : ℝ) * (8 : ℝ) ^ (4 : ℝ) *
              ((2 : ℝ) ^ ((2 : ℝ) / 3 * 2) * (2 : ℝ) ^ ((2 : ℝ) / 3 * 4)) := by ring
      _ = (40 : ℝ) ^ (2 : ℝ) * (8 : ℝ) ^ (4 : ℝ) *
              (2 : ℝ) ^ ((2 : ℝ) / 3 * 2 + (2 : ℝ) / 3 * 4) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (20 + 20 : ℝ) ^ (2 : ℝ) * (4 + 12 : ℝ) ^ (4 : ℝ) := by norm_num
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by
      fin_cases t <;> norm_num [χ', rA, rB, demmProvide_snd, demmProvideWeights_apply,
        demmInitialize_fst, demmInitialize_snd],
      20 * (2 : ℝ) ^ ((2 : ℝ) / 3), by positivity, fun t => ?_⟩
    fin_cases t <;>
      norm_num [r', χ', rA, rB, p1, demmProvide_snd, demmProvideWeights_apply,
        demmInitialize_fst, demmInitialize_snd] <;> ring
  · rw [netValueDivergence_def, hval_A, hhold_A]
    linarith
  · rw [relativeValueRatio_def, hval_A, hhold_A, one_lt_div (by norm_num)]
    linarith
  · rw [netValueDivergence_def, hval_pool, hhold_pool]
    linarith
  · rw [netValueDivergence_def, netValueDivergence_def, hval_B, hhold_B, hval_pool, hhold_pool]
    linarith
  · rw [netValueDivergence_def, netValueDivergence_def, netValueDivergence_def,
      hval_A, hhold_A, hval_B, hhold_B, hval_pool, hhold_pool]
    ring
  · rw [abs_lt]; simp only [r']; norm_num; constructor <;> linarith
  · rw [abs_lt]; simp only [r']; norm_num; constructor <;> linarith
  · rw [abs_lt, ha0]; constructor <;> linarith
  · rw [abs_lt, ha1]; constructor <;> linarith
  · rw [abs_lt, hb0]; constructor <;> linarith
  · rw [abs_lt, hb1]; constructor <;> linarith
  · rw [abs_lt, netValueDivergence_def, hval_pool, hhold_pool]; constructor <;> linarith
  · rw [abs_lt, netValueDivergence_def, hval_A, hhold_A]; constructor <;> linarith
  · rw [abs_lt, netValueDivergence_def, hval_B, hhold_B]; constructor <;> linarith

/-- Relative value ratio ordering at `($1, $10)` comparing the shared DEMM participants, solo
`1 : 1` and `1 : 3` CPMM positions, the whole DEMM pool, and holding (`= 1`):
`LP2(DEMM) < LP1(CPMM 1:1) < DEMM pool < LP2(CPMM 1:3) < 1 < LP1(DEMM)`. -/
theorem example4_5_figure4_ordering :
    let p1 : Fin 2 → ℝ := ![1, 10]
    let rA : Fin 2 → ℝ := ![20, 4]
    let rB : Fin 2 → ℝ := ![20, 12]
    let wAlice : Fin 2 → ℝ := ![1, 1]
    let wBob : Fin 2 → ℝ := ![1, 3]
    let χ' := demmProvide (demmInitialize rA) rB
    let r' : Fin 2 → ℝ := ![40 * (2 : ℝ) ^ ((2 : ℝ) / 3), 8 * (2 : ℝ) ^ ((2 : ℝ) / 3)]
    let aliceOut := demmWithdrawnTokens r' χ'.2 (demmInitialLP (Fin 2))
    let bobOut := demmWithdrawnTokens r' χ'.2 (demmMintedLP rA (demmInitialLP (Fin 2)) rB)
    let aliceCPMM : Fin 2 → ℝ := ![20 * Real.sqrt 2, 2 * Real.sqrt 2]
    let bobCPMM : Fin 2 → ℝ :=
      ![20 * (2 : ℝ) ^ ((3 : ℝ) / 4), 6 * (2 : ℝ) ^ ((3 : ℝ) / 4)]
    invariantFun wAlice aliceCPMM = invariantFun wAlice rA ∧
    IsExponentBalanced aliceCPMM wAlice p1 ∧
    invariantFun wBob bobCPMM = invariantFun wBob rB ∧
    IsExponentBalanced bobCPMM wBob p1 ∧
    relativeValueRatio rB bobOut p1 < relativeValueRatio rA aliceCPMM p1 ∧
    relativeValueRatio rA aliceCPMM p1 < relativeValueRatio χ'.1 r' p1 ∧
    relativeValueRatio χ'.1 r' p1 < relativeValueRatio rB bobCPMM p1 ∧
    relativeValueRatio rB bobCPMM p1 < 1 ∧
    1 < relativeValueRatio rA aliceOut p1 := by
  intro p1 rA rB wAlice wBob χ' r' aliceOut bobOut aliceCPMM bobCPMM
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp34_pos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨hc23_low, hc23_high⟩ := two_rpow_two_thirds_bounds
  have hpow34_4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) = 8 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hp34_gt : (1.6817 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) := by
    by_contra hle
    push Not at hle
    have h1 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) ≤ (1.6817 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow hp34_pos.le hle (by norm_num)
    rw [hpow34_4] at h1
    norm_num at h1
  have hp34_lt : (2 : ℝ) ^ ((3 : ℝ) / 4) < 1.6818 := by
    by_contra hge
    push Not at hge
    have h1 : (1.6818 : ℝ) ^ (4 : ℝ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hge (by norm_num)
    rw [hpow34_4] at h1
    norm_num at h1
  have hsqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    nlinarith [hsqrt2_pos, hsqrt2_sq]
  have hsqrt2_lt : Real.sqrt 2 < 1.4143 := by
    nlinarith [hsqrt2_pos, hsqrt2_sq]
  have hrA_val : poolMarketValue rA p1 = 60 := by
    norm_num [rA, p1, poolMarketValue_def, Fin.sum_univ_two]
  have hrB_val : poolMarketValue rB p1 = 140 := by
    norm_num [rB, p1, poolMarketValue_def, Fin.sum_univ_two]
  have hpool_val : poolMarketValue χ'.1 p1 = 200 := by
    norm_num [χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two, demmProvide_fst,
      demmProvideReserves_apply, demmInitialize_fst]
  have ha_demm_val : poolMarketValue aliceOut p1 = 40 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [aliceOut, r', χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two,
      demmWithdrawnTokens_apply, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
      demmInitialize_snd, demmInitialLP_apply]
    ring
  have hb_demm_val : poolMarketValue bobOut p1 = 80 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [bobOut, r', χ', rA, rB, p1, poolMarketValue_def, Fin.sum_univ_two,
      demmWithdrawnTokens_apply, demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply,
      demmInitialize_fst, demmInitialize_snd, demmInitialLP_apply]
    ring
  have hr'_val : poolMarketValue r' p1 = 120 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [r', p1, poolMarketValue_def, Fin.sum_univ_two]
    ring
  have ha_cpmm_val : poolMarketValue aliceCPMM p1 = 40 * Real.sqrt 2 := by
    norm_num [aliceCPMM, p1, poolMarketValue_def, Fin.sum_univ_two]
    ring
  have hb_cpmm_val : poolMarketValue bobCPMM p1 = 80 * (2 : ℝ) ^ ((3 : ℝ) / 4) := by
    norm_num [bobCPMM, p1, poolMarketValue_def, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [invariantFun_fin_two, aliceCPMM, wAlice]
    norm_num [rA]
    calc
      20 * Real.sqrt 2 * (2 * Real.sqrt 2) = 40 * Real.sqrt 2 ^ 2 := by ring
      _ = 40 * 2 := by rw [hsqrt2_sq]
      _ = 80 := by norm_num
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [wAlice],
      20 * Real.sqrt 2, by positivity, fun t => ?_⟩
    fin_cases t <;> norm_num [aliceCPMM, wAlice, p1]; ring
  · simp only [invariantFun_fin_two, bobCPMM, wBob]
    norm_num [rB]
    have h4 : ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) = (2 : ℝ) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_pow, h4]
    calc
      20 * (2 : ℝ) ^ ((3 : ℝ) / 4) * (6 ^ 3 * (2 : ℝ) ^ ((9 : ℝ) / 4))
          = 4320 * ((2 : ℝ) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ ((9 : ℝ) / 4)) := by ring
      _ = 4320 * (2 : ℝ) ^ ((3 : ℝ) / 4 + (9 : ℝ) / 4) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = 34560 := by norm_num
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by fin_cases t <;> norm_num [wBob],
      20 * (2 : ℝ) ^ ((3 : ℝ) / 4), by positivity, fun t => ?_⟩
    fin_cases t <;> norm_num [bobCPMM, wBob, p1]; ring
  · rw [relativeValueRatio_def, relativeValueRatio_def, hb_demm_val, hrB_val, ha_cpmm_val, hrA_val]
    linarith
  · rw [relativeValueRatio_def, relativeValueRatio_def, ha_cpmm_val, hrA_val, hr'_val, hpool_val]
    linarith
  · rw [relativeValueRatio_def, relativeValueRatio_def, hr'_val, hpool_val, hb_cpmm_val, hrB_val]
    linarith
  · rw [relativeValueRatio_def, hb_cpmm_val, hrB_val]
    linarith
  · rw [relativeValueRatio_def, ha_demm_val, hrA_val]
    linarith

/-! ### One-Sided LP Outcomes Under Price Shifts: Literal Errata & Repairs -/

/-- Literal-text disproof for the second one-sided LP outcome under prices `($2, $10) → ($64, $5)`:
a literal reading with initial investment `8 token s` (`![8, 0]`) worth `$80` and `1 LP token s`
(`![1, 0]`) yielding `32 token t` (`![0, 32]`) in `((2.5, 64), (1, 2))` fails because at
`initPrices = ![2, 10]`, `8 token s` is worth `$16 ≠ $80`, and redeeming `1 LP token s` yields
`(2.5, 0) ≠ (0, 32)` (`0 ≠ 32` of token `t`). -/
theorem example4_6_literal_text_disproof :
    let initPrices : Fin 2 → ℝ := ![2, 10]
    let postArbReserves : Fin 2 → ℝ := ![2.5, 64]
    poolMarketValue (![8, 0] : Fin 2 → ℝ) initPrices = 16 ∧
    poolMarketValue (![8, 0] : Fin 2 → ℝ) initPrices ≠ 80 ∧
    demmWithdrawnTokens postArbReserves (![1, 2] : Fin 2 → ℝ) ![1, 0] ≠ ![0, 32] := by
  intro initPrices postArbReserves
  have hval : poolMarketValue (![8, 0] : Fin 2 → ℝ) initPrices = 16 := by
    norm_num [poolMarketValue_def, Fin.sum_univ_two, initPrices]
  refine ⟨hval, by linarith, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  norm_num [demmWithdrawnTokens_apply, postArbReserves] at h1

/-- Repaired verification for the second one-sided LP outcome:
starting from `χ' = ((40, 16), (1, 2))` (where Dave one-sidedly deposited `8` units of token `t`
worth `$80` and holds `1` LP token `t`), when prices move from `($2, $10)` to `($64, $5)`, the new
arbitrage equilibrium state is `((2.5, 64), (1, 2))`. Redeeming Dave's `(0, 1)` LP tokens yields
`32` units of token `t` worth `$160`, which strictly exceeds his initial `8` units of token `t` both
in token amount (`8 < 32`) and in dollar net worth (`80 < 160`). -/
theorem example4_6_verification :
    let carolDeposit : Fin 2 → ℝ := ![40, 8]
    let daveDeposit : Fin 2 → ℝ := ![0, 8]
    let initPrices : Fin 2 → ℝ := ![2, 10]
    let newPrices : Fin 2 → ℝ := ![64, 5]
    let postArbReserves : Fin 2 → ℝ := ![2.5, 64]
    let χ := demmInitialize carolDeposit
    let daveLP := demmMintedLP χ.1 χ.2 daveDeposit
    let χ' := demmProvide χ daveDeposit
    let daveOut := demmWithdrawnTokens postArbReserves χ'.2 daveLP
    daveLP 0 = 0 ∧ daveLP 1 = 1 ∧
    poolMarketValue daveDeposit initPrices = 80 ∧
    invariantFun χ'.2 postArbReserves = invariantFun χ'.2 χ'.1 ∧
    IsExponentBalanced postArbReserves χ'.2 newPrices ∧
    daveOut 0 = 0 ∧ daveOut 1 = 32 ∧
    daveDeposit 1 < daveOut 1 ∧
    poolMarketValue daveDeposit initPrices <
      poolMarketValue daveOut newPrices := by
  intro carolDeposit daveDeposit initPrices newPrices postArbReserves χ daveLP χ' daveOut
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [daveLP, χ, demmMintedLP_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit]
  · norm_num [daveLP, χ, demmMintedLP_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit]
  · norm_num [poolMarketValue_def, Fin.sum_univ_two, daveDeposit, initPrices]
  · norm_num [χ', χ, invariantFun_fin_two, demmProvide_fst, demmProvide_snd,
      demmProvideReserves_apply, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit, postArbReserves]
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by
      fin_cases t <;> norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply,
        demmInitialize_fst, demmInitialize_snd, carolDeposit, daveDeposit],
      160, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ', χ, demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst,
        demmInitialize_snd, carolDeposit, daveDeposit, postArbReserves, newPrices]
  · norm_num [daveOut, daveLP, χ', χ, demmWithdrawnTokens_apply, demmMintedLP_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit, postArbReserves]
  · norm_num [daveOut, daveLP, χ', χ, demmWithdrawnTokens_apply, demmMintedLP_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit, postArbReserves]
  · norm_num [daveOut, daveLP, χ', χ, demmWithdrawnTokens_apply, demmMintedLP_apply,
      demmProvide_snd, demmProvideWeights_apply, demmInitialize_fst, demmInitialize_snd,
      carolDeposit, daveDeposit, postArbReserves]
  · norm_num [daveOut, daveLP, χ', χ, poolMarketValue_def, Fin.sum_univ_two,
      demmWithdrawnTokens_apply, demmMintedLP_apply, demmProvide_snd, demmProvideWeights_apply,
      demmInitialize_fst, demmInitialize_snd, carolDeposit, daveDeposit, postArbReserves,
      initPrices, newPrices]

/-- Literal cross-reference disproof for the third one-sided LP outcome:
neither `((40, 16), (2, 4))` nor `((40 * 2^(2/3), 8 * 2^(2/3)), (2, 4))` yields weight `(0.8, 1)`
upon withdrawing `(0.2, 1)` LP tokens; both yield weight `(1.8, 3) ≠ (0.8, 1)` (the
continuation actually starts from `((2.5, 64), (1, 2))`). -/
theorem example4_7_literal_ref_disproof :
    let carolRedeem : Fin 2 → ℝ := ![0.2, 1]
    let postArbReserves4_5 : Fin 2 → ℝ :=
      ![40 * (2 : ℝ) ^ ((2 : ℝ) / 3), 8 * (2 : ℝ) ^ ((2 : ℝ) / 3)]
    demmWithdraw ((![40, 16] : Fin 2 → ℝ), ![2, 4]) carolRedeem ≠
      ((![2, 32] : Fin 2 → ℝ), ![0.8, 1]) ∧
    demmWithdraw (postArbReserves4_5, ![2, 4]) carolRedeem ≠
      ((![2, 32] : Fin 2 → ℝ), ![0.8, 1]) := by
  intro carolRedeem postArbReserves4_5
  constructor <;>
  · intro heq
    have hw0 := congrFun (congrArg Prod.snd heq) 0
    norm_num [demmWithdraw_snd, demmWithdrawWeights_apply, carolRedeem] at hw0

/-- Repaired verification for the third one-sided LP outcome:
1. Continuing from `((2.5, 64), (1, 2))`, Carol redeems `(0.2, 1)` LP tokens, updating the pool
   state to `χ = ((2, 32), (0.8, 1))`, where Carol owns all `0.8` LP token `s` and Dave owns all
   `1` LP token `t`.
2. When token `t`'s price drops to `$5 / 512` while token `s` stays at `$64`, the new arbitrage
   equilibrium state `((1 / 16, 512), (0.8, 1))` preserves `f(x_s, x_t) = x_s^{0.8} x_t` and is
   exponent-balanced at `($64, $5 / 512)`, depleting Carol's token `s` holding to `1 / 16`. -/
theorem example4_7_verification :
    let postArbReserves : Fin 2 → ℝ := ![2.5, 64]
    let carolRedeem : Fin 2 → ℝ := ![0.2, 1]
    let crashedPrices : Fin 2 → ℝ := ![64, 5 / 512]
    let depletedReserves : Fin 2 → ℝ := ![1 / 16, 512]
    let χ0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (postArbReserves, ![1, 2])
    let χ := demmWithdraw χ0 carolRedeem
    let carolRemainingLP : Fin 2 → ℝ := ![0.8, 0]
    let carolOut := demmWithdrawnTokens depletedReserves χ.2 carolRemainingLP
    χ.1 0 = 2 ∧ χ.1 1 = 32 ∧ χ.2 0 = 0.8 ∧ χ.2 1 = 1 ∧
    invariantFun χ.2 depletedReserves = invariantFun χ.2 χ.1 ∧
    IsExponentBalanced depletedReserves χ.2 crashedPrices ∧
    carolOut 0 = 1 / 16 ∧ carolOut 1 = 0 := by
  intro postArbReserves carolRedeem crashedPrices depletedReserves χ0 χ carolRemainingLP carolOut
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [χ, χ0, demmWithdraw_fst, demmWithdrawReserves_apply, postArbReserves, carolRedeem]
  · norm_num [χ, χ0, demmWithdraw_fst, demmWithdrawReserves_apply, postArbReserves, carolRedeem]
  · norm_num [χ, χ0, demmWithdraw_snd, demmWithdrawWeights_apply, carolRedeem]
  · norm_num [χ, χ0, demmWithdraw_snd, demmWithdrawWeights_apply, carolRedeem]
  · simp only [invariantFun_fin_two, χ, χ0, demmWithdraw_fst, demmWithdraw_snd,
      demmWithdrawReserves_apply, demmWithdrawWeights_apply, postArbReserves, carolRedeem,
      depletedReserves, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by norm_num
    have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
    have h2 : (2.5 * ((1 - 0.2) / 1) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
    have h32 : (64 * ((2 - 1) / 2) : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
    rw [h16, h512, h2, h32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [isExponentBalanced_def, hasTokenWeight_def]
    refine ⟨isPositiveVec_iff.mpr fun t => by
      fin_cases t <;>
        norm_num [χ, χ0, demmWithdraw_snd, demmWithdrawWeights_apply, carolRedeem],
      5, by norm_num, fun t => ?_⟩
    fin_cases t <;>
      norm_num [χ, χ0, demmWithdraw_snd, demmWithdrawWeights_apply, carolRedeem,
        depletedReserves, crashedPrices]
  · norm_num [carolOut, carolRemainingLP, χ, χ0, demmWithdrawnTokens_apply, demmWithdraw_snd,
      demmWithdrawWeights_apply, carolRedeem, depletedReserves]
  · norm_num [carolOut, carolRemainingLP, χ, χ0, demmWithdrawnTokens_apply, demmWithdraw_snd,
      demmWithdrawWeights_apply, carolRedeem, depletedReserves]

end

end Papers.arxiv_2507_22732
