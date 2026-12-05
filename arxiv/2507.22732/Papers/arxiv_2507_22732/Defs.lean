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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Definitions for CPMM and DEMM (`arXiv:2507.22732v1`)

This module defines the pool states, operations, invariants, spot prices, balance and no-arbitrage
predicates, fee formulas, divergence measures, pool modification operations, and geometric TWAP
countermeasure from Wittawat Kositwattanarerk, *"Dynamic Exponent Market Maker: Personalized
Portfolio Manager and One Pool to Trade Them All"* (`arXiv:2507.22732v1`).

## Main declarations

- Terminology and weights: `IsPositiveVec`, `tokenMarketValue`, `poolMarketValue`,
  `HasTokenWeight`, `invariantFun`.
- CPMM operations and equilibrium predicates: `cpmmInitialize`, `cpmmTradeOut`,
  `cpmmTradeReserves`, `cpmmTrade`, `cpmmProvideReserves`, `cpmmProvide`, `cpmmWithdrawReserves`,
  `cpmmWithdrawnTokens`, `cpmmWithdraw`, `spotPrice`, `IsExponentBalanced`, `IsNoArbitrage`.
- DEMM operations and reachable-state relation: `demmInvariant`, `demmInitialize`,
  `demmInitialLP`, `demmTradeOut`, `demmTrade`, `demmProvideReserves`, `demmProvideWeights`,
  `demmMintedLP`, `demmProvide`, `demmWithdrawReserves`, `demmWithdrawWeights`,
  `demmWithdrawnTokens`, `demmWithdraw`, `DEMMValidState`.
- Extensions (inverse swaps, fees, divergence, pool modification, TWAP): `demmTradeIn`,
  `demmFeeTradeOut`, `demmInputFee`, `demmWithheldOutputFee`, `netValueDivergence`,
  `relativeValueRatio`, `demmAddTokenReserves`, `demmAddTokenWeights`, `demmAddTokenMintedLP`,
  `demmAddToken`, `demmSplitSubpool`, `demmSplitPool`, `demmGeometricTWAP`,
  `demmTWAPProvideWeights`.

## Source correspondence

Compiled source `PortfolioArXiV.tex` (`arXiv:2507.22732v1`):
- Section 1 Terminology & Notation (`L62-65`): `IsPositiveVec`, `tokenMarketValue`,
  `poolMarketValue`, `HasTokenWeight`, `invariantFun`.
- Section 2 CPMM (`L78-132`; Op. 2.1 `L88-90`, Op. 2.2 `\label{o:trade1}`/`\label{e:trade1}`
  `L94-102`, Op. 2.3–2.4 `L110-118`, Eq. (2) `\label{e:price}` `L120-123`, Def. 2.5 `L126-128`,
  Prop. 2.6 `\label{p:eb1}` `L130-132`): `cpmmInitialize`..`cpmmWithdraw`, `spotPrice`,
  `IsExponentBalanced`, `IsNoArbitrage`.
- Section 3 DEMM (`L154-212`; Op. 3.1 `\label{o:initialize2}` `L162-166`, Op. 3.2
  `\label{o:trade2}`/`\label{e:trade2}` `L168-174`, Op. 3.3
  `\label{o:provide2}`/`\label{e:provide2}` `L176-184`, Op. 3.4
  `\label{o:withdraw2}`/`\label{e:withdraw2}` `L186-194`, Prop. 3.5 `L198-212`):
  `demmInvariant`..`demmWithdraw`, `DEMMValidState`.
- Section 4.1 buying-side swap (`L350-364`): `demmTradeIn`.
- Section 4.2 Transaction Fee (`L388-392`): `demmFeeTradeOut`, `demmInputFee`,
  `demmWithheldOutputFee`.
- Sections 4.3–4.4 Impermanent Loss & Gain (`L483-572`): `netValueDivergence`,
  `relativeValueRatio`.
- Section 4.5 Op. 4.8 (`\label{o:add}`, `L604-610`) & Op. 4.9 (`L612-614`):
  `demmAddToken*`, `demmSplitSubpool`, `demmSplitPool`.
- Section 4.6 Geometric TWAP (`L655-658`): `demmGeometricTWAP`, `demmTWAPProvideWeights`.

## Formalization Notes

None for Sections 1–4.5 definitions. In Section 4.6 (`L656`), `demmGeometricTWAP` adopts the
repaired history indexing `w_t^{(j)} / r_t^{(j)}` (`j = -k, …, 0`, encoded on `Fin (k + 1)`)
rather than literal `w_t^{(-j)} / r_t^{(-j)}` (witnessed in `RisksAndExtensions.lean` and
logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2507_22732

open Finset
open scoped BigOperators

noncomputable section

/-! ### Token Reserves, Weights, and Invariant Functions -/

/-- A vector `v : ι → ℝ` is strictly positive if `0 < v t` for every token index `t : ι`. -/
def IsPositiveVec {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ t : ι, 0 < v t

theorem isPositiveVec_def {ι : Type*} (v : ι → ℝ) :
    IsPositiveVec v = ∀ t : ι, 0 < v t := by rfl

@[simp]
theorem isPositiveVec_iff {ι : Type*} {v : ι → ℝ} :
    IsPositiveVec v ↔ ∀ t : ι, 0 < v t := by rfl

theorem IsPositiveVec.pos {ι : Type*} {v : ι → ℝ} (hv : IsPositiveVec v) (t : ι) :
    0 < v t := hv t

theorem IsPositiveVec.nonneg {ι : Type*} {v : ι → ℝ} (hv : IsPositiveVec v) (t : ι) :
    0 ≤ v t := (hv t).le

theorem IsPositiveVec.ne_zero {ι : Type*} {v : ι → ℝ} (hv : IsPositiveVec v) (t : ι) :
    v t ≠ 0 := (hv t).ne'

theorem IsPositiveVec.comp {ι κ : Type*} {v : ι → ℝ} (hv : IsPositiveVec v) (e : κ → ι) :
    IsPositiveVec (v ∘ e) :=
  fun t => hv (e t)

/-- The total market value `r_t p_t` of token `t` in a reserve vector `r : ι → ℝ` at unit market
prices `p : ι → ℝ`. -/
def tokenMarketValue {ι : Type*} (r p : ι → ℝ) (t : ι) : ℝ :=
  r t * p t

theorem tokenMarketValue_def {ι : Type*} (r p : ι → ℝ) (t : ι) :
    tokenMarketValue r p t = r t * p t := by rfl

@[simp]
theorem tokenMarketValue_apply {ι : Type*} (r p : ι → ℝ) (t : ι) :
    tokenMarketValue r p t = r t * p t := by rfl

theorem tokenMarketValue_pos {ι : Type*} {r p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) (t : ι) :
    0 < tokenMarketValue r p t :=
  mul_pos (hr t) (hp t)

/-- The total market value `∑ t, r_t p_t` of all tokens in a reserve vector `r : ι → ℝ` at unit
market prices `p : ι → ℝ`. -/
def poolMarketValue {ι : Type*} [Fintype ι] (r p : ι → ℝ) : ℝ :=
  ∑ t : ι, r t * p t

theorem poolMarketValue_def {ι : Type*} [Fintype ι] (r p : ι → ℝ) :
    poolMarketValue r p = ∑ t : ι, r t * p t := by rfl

theorem poolMarketValue_pos {ι : Type*} [Fintype ι] [Nonempty ι] {r p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) :
    0 < poolMarketValue r p := by
  rw [poolMarketValue_def]
  exact sum_pos (fun t _ => mul_pos (hr t) (hp t)) univ_nonempty

/-- Tokens with reserves `r : ι → ℝ` at unit market prices `p : ι → ℝ` have weight `w : ι → ℝ`
if `w t > 0` for all `t` and their market values `r t * p t` stand in the positive proportional
ratio `w_1 : ⋯ : w_n` (there exists `c > 0` such that `r t * p t = c * w t` for all `t`). -/
def HasTokenWeight {ι : Type*} (r p w : ι → ℝ) : Prop :=
  IsPositiveVec w ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ι, r t * p t = c * w t

theorem hasTokenWeight_def {ι : Type*} (r p w : ι → ℝ) :
    HasTokenWeight r p w =
      (IsPositiveVec w ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ι, r t * p t = c * w t) := by rfl

theorem HasTokenWeight.pos_weights {ι : Type*} {r p w : ι → ℝ}
    (h : HasTokenWeight r p w) : IsPositiveVec w :=
  h.1

theorem HasTokenWeight.pos_marketValue {ι : Type*} {r p w : ι → ℝ}
    (h : HasTokenWeight r p w) (t : ι) : 0 < r t * p t := by
  rcases h with ⟨hw, c, hc, hval⟩
  rw [hval t]
  exact mul_pos hc (hw t)

theorem HasTokenWeight.ratio_eq {ι : Type*} {r p w : ι → ℝ}
    (h : HasTokenWeight r p w) (s t : ι) :
    (r s * p s) / (r t * p t) = w s / w t := by
  rcases h with ⟨hw, c, hc, hval⟩
  rw [hval s, hval t, mul_div_mul_left _ _ hc.ne']

theorem hasTokenWeight_iff_div_eq {ι : Type*} {r p w : ι → ℝ} :
    HasTokenWeight r p w ↔
      IsPositiveVec w ∧ (∀ t : ι, 0 < r t * p t) ∧
        ∀ s t : ι, (r s * p s) / (r t * p t) = w s / w t := by
  constructor
  · intro h
    exact ⟨h.pos_weights, h.pos_marketValue, h.ratio_eq⟩
  · rintro ⟨hw, hval_pos, hratio⟩
    refine ⟨hw, ?_⟩
    by_cases hne : Nonempty ι
    · obtain ⟨t₀⟩ := hne
      refine ⟨(r t₀ * p t₀) / w t₀, div_pos (hval_pos t₀) (hw t₀), fun t => ?_⟩
      have hdiv := hratio t t₀
      have hvt₀ : r t₀ * p t₀ ≠ 0 := (hval_pos t₀).ne'
      have hwt₀ : w t₀ ≠ 0 := hw.ne_zero t₀
      have hwt : w t ≠ 0 := hw.ne_zero t
      have hmul := (div_eq_div_iff hvt₀ hwt₀).mp hdiv
      rw [div_mul_eq_mul_div, eq_div_iff hwt₀]
      linarith
    · refine ⟨1, zero_lt_one, fun t => False.elim (hne ⟨t⟩)⟩

theorem hasTokenWeight_iff_mul_eq {ι : Type*} {r p w : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) (hw : IsPositiveVec w) :
    HasTokenWeight r p w ↔ ∀ s t : ι, (r s * p s) * w t = (r t * p t) * w s := by
  rw [hasTokenWeight_iff_div_eq]
  constructor
  · rintro ⟨_, _, h⟩ s t
    have hrt : r t * p t ≠ 0 := mul_ne_zero (hr.ne_zero t) (hp.ne_zero t)
    have hwt : w t ≠ 0 := hw.ne_zero t
    have hmul := (div_eq_div_iff hrt hwt).mp (h s t)
    linarith
  · intro h
    refine ⟨hw, fun t => mul_pos (hr t) (hp t), fun s t => ?_⟩
    have hrt : r t * p t ≠ 0 := mul_ne_zero (hr.ne_zero t) (hp.ne_zero t)
    have hwt : w t ≠ 0 := hw.ne_zero t
    rw [div_eq_div_iff hrt hwt]
    linarith [h s t]

theorem hasTokenWeight_iff_div_weight_eq {ι : Type*} {r p w : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) (hw : IsPositiveVec w) :
    HasTokenWeight r p w ↔ ∀ s t : ι, (r s * p s) / w s = (r t * p t) / w t := by
  rw [hasTokenWeight_iff_mul_eq hr hp hw]
  constructor
  · intro h s t
    rw [div_eq_div_iff (hw.ne_zero s) (hw.ne_zero t)]
    exact h s t
  · intro h s t
    exact (div_eq_div_iff (hw.ne_zero s) (hw.ne_zero t)).mp (h s t)

theorem HasTokenWeight.comp {ι κ : Type*} {r p w : ι → ℝ}
    (h : HasTokenWeight r p w) (e : κ → ι) :
    HasTokenWeight (r ∘ e) (p ∘ e) (w ∘ e) := by
  rcases h with ⟨hw, c, hc, hval⟩
  exact ⟨hw.comp e, c, hc, fun t => hval (e t)⟩

/-- Multi-index weighted constant-product invariant function `f(x) = x^w = ∏ t, x_t^{w_t}`. -/
def invariantFun {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ :=
  ∏ t : ι, x t ^ w t

theorem invariantFun_def {ι : Type*} [Fintype ι] (w x : ι → ℝ) :
    invariantFun w x = ∏ t : ι, x t ^ w t := by rfl

@[simp]
theorem invariantFun_apply {ι : Type*} [Fintype ι] (w x : ι → ℝ) :
    invariantFun w x = ∏ t : ι, x t ^ w t := by rfl

theorem invariantFun_pos {ι : Type*} [Fintype ι] (w : ι → ℝ) {x : ι → ℝ} (hx : IsPositiveVec x) :
    0 < invariantFun w x := by
  rw [invariantFun_def]
  exact prod_pos fun t _ => Real.rpow_pos_of_pos (hx t) (w t)

theorem invariantFun_ne_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) {x : ι → ℝ}
    (hx : IsPositiveVec x) :
    invariantFun w x ≠ 0 :=
  (invariantFun_pos w hx).ne'

theorem invariantFun_ones {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    invariantFun (fun _ : ι => (1 : ℝ)) x = ∏ t : ι, x t := by
  simp

theorem invariantFun_fin_two (w x : Fin 2 → ℝ) :
    invariantFun w x = x 0 ^ w 0 * x 1 ^ w 1 := by
  simp [Fin.prod_univ_two]

/-! ### Constant-Product Market Maker Operations and Equilibrium Predicates -/

/-- Constant-product pool initialization: pairs initial reserves `r` with initial LP token supply
`L`, producing the state `χ = (r, L)`. -/
def cpmmInitialize {ι : Type*} (r : ι → ℝ) (L : ℝ) : (ι → ℝ) × ℝ :=
  (r, L)

theorem cpmmInitialize_def {ι : Type*} (r : ι → ℝ) (L : ℝ) :
    cpmmInitialize r L = (r, L) := by rfl

@[simp]
theorem cpmmInitialize_fst {ι : Type*} (r : ι → ℝ) (L : ℝ) :
    (cpmmInitialize r L).1 = r := by rfl

@[simp]
theorem cpmmInitialize_snd {ι : Type*} (r : ι → ℝ) (L : ℝ) :
    (cpmmInitialize r L).2 = L := by rfl

/-- Constant-product swap output: exchanging `dr_i = ∂r_i` of token `i` for token `o` yields
`∂r_o = r_o - r_o (r_i / (r_i + ∂r_i))^(w_i / w_o)` of token `o`. -/
def cpmmTradeOut {ι : Type*} (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) : ℝ :=
  r o - r o * (r i / (r i + dr_i)) ^ (w i / w o)

theorem cpmmTradeOut_def {ι : Type*} (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) :
    cpmmTradeOut r w i o dr_i = r o - r o * (r i / (r i + dr_i)) ^ (w i / w o) := by rfl

@[simp]
theorem cpmmTradeOut_zero {ι : Type*} (r w : ι → ℝ) (i o : ι) (hri : 0 < r i) :
    cpmmTradeOut r w i o 0 = 0 := by
  rw [cpmmTradeOut_def, add_zero, div_self hri.ne', Real.one_rpow, mul_one, sub_self]

theorem cpmmTradeOut_sub_from_reserve {ι : Type*} (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) :
    r o - cpmmTradeOut r w i o dr_i = r o * (r i / (r i + dr_i)) ^ (w i / w o) := by
  rw [cpmmTradeOut_def]
  ring

theorem cpmmTradeOut_pos {ι : Type*} {r w : ι → ℝ} (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (i o : ι) {dr_i : ℝ} (hdr : 0 < dr_i) :
    0 < cpmmTradeOut r w i o dr_i := by
  rw [cpmmTradeOut_def]
  have hri : 0 < r i := hr i
  have hro : 0 < r o := hr o
  have hdiv_pos : 0 < r i / (r i + dr_i) := div_pos hri (by linarith)
  have hdiv_lt : r i / (r i + dr_i) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hexp_pos : 0 < w i / w o := div_pos (hw i) (hw o)
  have hrpow_lt : (r i / (r i + dr_i)) ^ (w i / w o) < 1 :=
    Real.rpow_lt_one hdiv_pos.le hdiv_lt hexp_pos
  nlinarith

theorem cpmmTradeOut_lt_reserve {ι : Type*} {r w : ι → ℝ} (hr : IsPositiveVec r)
    (i o : ι) {dr_i : ℝ} (hdr : 0 < r i + dr_i) :
    cpmmTradeOut r w i o dr_i < r o := by
  rw [cpmmTradeOut_def]
  have hdiv_pos : 0 < r i / (r i + dr_i) := div_pos (hr i) hdr
  have hrpow_pos : 0 < (r i / (r i + dr_i)) ^ (w i / w o) :=
    Real.rpow_pos_of_pos hdiv_pos _
  have hmul_pos : 0 < r o * (r i / (r i + dr_i)) ^ (w i / w o) := mul_pos (hr o) hrpow_pos
  linarith

/-- Reserve update for a constant-product trade: for `i ≠ o`, `r_i' = r_i + ∂r_i`,
`r_o' = r_o - ∂r_o`, and `r_t' = r_t` for `t ∉ {i, o}` (and unchanged if `i = o`). -/
def cpmmTradeReserves {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) :
    ι → ℝ :=
  if i = o then r
  else Function.update (Function.update r i (r i + dr_i)) o (r o - cpmmTradeOut r w i o dr_i)

theorem cpmmTradeReserves_def {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) :
    cpmmTradeReserves r w i o dr_i =
      if i = o then r
      else Function.update (Function.update r i (r i + dr_i)) o
        (r o - cpmmTradeOut r w i o dr_i) := by rfl

@[simp]
theorem cpmmTradeReserves_self {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) (i : ι) (dr_i : ℝ) :
    cpmmTradeReserves r w i i dr_i = r := by
  simp [cpmmTradeReserves_def]

@[simp]
theorem cpmmTradeReserves_in {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) {i o : ι} (hio : i ≠ o)
    (dr_i : ℝ) :
    cpmmTradeReserves r w i o dr_i i = r i + dr_i := by
  simp [cpmmTradeReserves_def, hio]

@[simp]
theorem cpmmTradeReserves_out {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) {i o : ι} (hio : i ≠ o)
    (dr_i : ℝ) :
    cpmmTradeReserves r w i o dr_i o = r o - cpmmTradeOut r w i o dr_i := by
  simp [cpmmTradeReserves_def, hio]

@[simp]
theorem cpmmTradeReserves_other {ι : Type*} [DecidableEq ι] (r w : ι → ℝ) {i o t : ι}
    (hti : t ≠ i) (hto : t ≠ o) (dr_i : ℝ) :
    cpmmTradeReserves r w i o dr_i t = r t := by
  by_cases hio : i = o
  · subst hio
    simp
  · simp [cpmmTradeReserves_def, hio, hti, hto]

/-- Constant-product trade: swapping `∂r_i` of token `i` for token `o` updates the pool state
from `χ = (r, L)` to `χ' = (r', L)`. -/
def cpmmTrade {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (χ : (ι → ℝ) × ℝ) (i o : ι) (dr_i : ℝ) :
    (ι → ℝ) × ℝ :=
  (cpmmTradeReserves χ.1 w i o dr_i, χ.2)

theorem cpmmTrade_def {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (χ : (ι → ℝ) × ℝ) (i o : ι)
    (dr_i : ℝ) :
    cpmmTrade w χ i o dr_i = (cpmmTradeReserves χ.1 w i o dr_i, χ.2) := by rfl

@[simp]
theorem cpmmTrade_fst {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (χ : (ι → ℝ) × ℝ) (i o : ι)
    (dr_i : ℝ) :
    (cpmmTrade w χ i o dr_i).1 = cpmmTradeReserves χ.1 w i o dr_i := by rfl

@[simp]
theorem cpmmTrade_snd {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (χ : (ι → ℝ) × ℝ) (i o : ι)
    (dr_i : ℝ) :
    (cpmmTrade w χ i o dr_i).2 = χ.2 := by rfl

theorem cpmmTradeReserves_isPositiveVec {ι : Type*} [DecidableEq ι] {r w : ι → ℝ}
    (hr : IsPositiveVec r) (i o : ι) {dr_i : ℝ} (hdr : 0 < r i + dr_i) :
    IsPositiveVec (cpmmTradeReserves r w i o dr_i) := by
  intro t
  by_cases hio : i = o
  · rw [hio, cpmmTradeReserves_self]
    exact hr t
  · by_cases hto : t = o
    · subst hto
      rw [cpmmTradeReserves_out r w hio dr_i]
      linarith [cpmmTradeOut_lt_reserve hr (w := w) i t hdr]
    · by_cases hti : t = i
      · subst hti
        rw [cpmmTradeReserves_in r w hio dr_i]
        exact hdr
      · rw [cpmmTradeReserves_other r w hti hto dr_i]
        exact hr t

/-- Reserve update for proportional constant-product liquidity provision: depositing `α r` scales
reserves to `(1 + α) r`. -/
def cpmmProvideReserves {ι : Type*} (r : ι → ℝ) (α : ℝ) : ι → ℝ :=
  fun t => (1 + α) * r t

theorem cpmmProvideReserves_def {ι : Type*} (r : ι → ℝ) (α : ℝ) :
    cpmmProvideReserves r α = fun t => (1 + α) * r t := by rfl

@[simp]
theorem cpmmProvideReserves_apply {ι : Type*} (r : ι → ℝ) (α : ℝ) (t : ι) :
    cpmmProvideReserves r α t = (1 + α) * r t := by rfl

/-- Proportional constant-product liquidity provision: depositing `α r` mints `α L` LP tokens and
updates the state from `χ = (r, L)` to `χ' = ((1 + α) r, (1 + α) L)`. -/
def cpmmProvide {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) : (ι → ℝ) × ℝ :=
  (cpmmProvideReserves χ.1 α, (1 + α) * χ.2)

theorem cpmmProvide_def {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    cpmmProvide χ α = (cpmmProvideReserves χ.1 α, (1 + α) * χ.2) := by rfl

@[simp]
theorem cpmmProvide_fst {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    (cpmmProvide χ α).1 = cpmmProvideReserves χ.1 α := by rfl

@[simp]
theorem cpmmProvide_snd {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    (cpmmProvide χ α).2 = (1 + α) * χ.2 := by rfl

/-- Reserve update for proportional constant-product liquidity withdrawal: redeeming `α L` LP
tokens scales reserves to `(1 - α) r`. -/
def cpmmWithdrawReserves {ι : Type*} (r : ι → ℝ) (α : ℝ) : ι → ℝ :=
  fun t => (1 - α) * r t

theorem cpmmWithdrawReserves_def {ι : Type*} (r : ι → ℝ) (α : ℝ) :
    cpmmWithdrawReserves r α = fun t => (1 - α) * r t := by rfl

@[simp]
theorem cpmmWithdrawReserves_apply {ι : Type*} (r : ι → ℝ) (α : ℝ) (t : ι) :
    cpmmWithdrawReserves r α t = (1 - α) * r t := by rfl

/-- Tokens received upon redeeming a fraction `α` (`α L` LP tokens) via proportional
constant-product withdrawal: `α r`. -/
def cpmmWithdrawnTokens {ι : Type*} (r : ι → ℝ) (α : ℝ) : ι → ℝ :=
  fun t => α * r t

theorem cpmmWithdrawnTokens_def {ι : Type*} (r : ι → ℝ) (α : ℝ) :
    cpmmWithdrawnTokens r α = fun t => α * r t := by rfl

@[simp]
theorem cpmmWithdrawnTokens_apply {ι : Type*} (r : ι → ℝ) (α : ℝ) (t : ι) :
    cpmmWithdrawnTokens r α t = α * r t := by rfl

/-- Proportional constant-product liquidity withdrawal: redeeming a fraction `α` (`α L` LP tokens)
updates the state from `χ = (r, L)` to `χ' = ((1 - α) r, (1 - α) L)`. -/
def cpmmWithdraw {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) : (ι → ℝ) × ℝ :=
  (cpmmWithdrawReserves χ.1 α, (1 - α) * χ.2)

theorem cpmmWithdraw_def {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    cpmmWithdraw χ α = (cpmmWithdrawReserves χ.1 α, (1 - α) * χ.2) := by rfl

@[simp]
theorem cpmmWithdraw_fst {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    (cpmmWithdraw χ α).1 = cpmmWithdrawReserves χ.1 α := by rfl

@[simp]
theorem cpmmWithdraw_snd {ι : Type*} (χ : (ι → ℝ) × ℝ) (α : ℝ) :
    (cpmmWithdraw χ α).2 = (1 - α) * χ.2 := by rfl

/-- Relative spot price `P_{o/i} = (r_i / w_i) / (r_o / w_o)` between token `o` and token `i`. -/
def spotPrice {ι : Type*} (r w : ι → ℝ) (o i : ι) : ℝ :=
  (r i / w i) / (r o / w o)

theorem spotPrice_def {ι : Type*} (r w : ι → ℝ) (o i : ι) :
    spotPrice r w o i = (r i / w i) / (r o / w o) := by rfl

@[simp]
theorem spotPrice_apply {ι : Type*} (r w : ι → ℝ) (o i : ι) :
    spotPrice r w o i = (r i / w i) / (r o / w o) := by rfl

theorem spotPrice_pos {ι : Type*} {r w : ι → ℝ} (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (o i : ι) : 0 < spotPrice r w o i :=
  div_pos (div_pos (hr i) (hw i)) (div_pos (hr o) (hw o))

/-- Exponent-balance predicate: an automated market maker with invariant `f(x) = x^w` is
*exponent-balanced* if `w` is the weight of tokens in the pool at market prices `p`. -/
def IsExponentBalanced {ι : Type*} (r w p : ι → ℝ) : Prop :=
  HasTokenWeight r p w

theorem isExponentBalanced_def {ι : Type*} (r w p : ι → ℝ) :
    IsExponentBalanced r w p = HasTokenWeight r p w := by rfl

theorem isExponentBalanced_iff {ι : Type*} {r w p : ι → ℝ} :
    IsExponentBalanced r w p ↔ HasTokenWeight r p w := by rfl

theorem IsExponentBalanced.pos_weights {ι : Type*} {r w p : ι → ℝ}
    (h : IsExponentBalanced r w p) : IsPositiveVec w :=
  HasTokenWeight.pos_weights h

theorem IsExponentBalanced.pos_marketValue {ι : Type*} {r w p : ι → ℝ}
    (h : IsExponentBalanced r w p) (t : ι) : 0 < r t * p t :=
  HasTokenWeight.pos_marketValue h t

theorem IsExponentBalanced.ratio_eq {ι : Type*} {r w p : ι → ℝ}
    (h : IsExponentBalanced r w p) (s t : ι) :
    (r s * p s) / (r t * p t) = w s / w t :=
  HasTokenWeight.ratio_eq h s t

theorem IsExponentBalanced.comp {ι κ : Type*} {r w p : ι → ℝ}
    (h : IsExponentBalanced r w p) (e : κ → ι) :
    IsExponentBalanced (r ∘ e) (w ∘ e) (p ∘ e) :=
  HasTokenWeight.comp h e

theorem isExponentBalanced_iff_div_eq {ι : Type*} {r w p : ι → ℝ} :
    IsExponentBalanced r w p ↔
      IsPositiveVec w ∧ (∀ t : ι, 0 < r t * p t) ∧
        ∀ s t : ι, (r s * p s) / (r t * p t) = w s / w t :=
  hasTokenWeight_iff_div_eq

theorem isExponentBalanced_iff_mul_eq {ι : Type*} {r w p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) (hw : IsPositiveVec w) :
    IsExponentBalanced r w p ↔ ∀ s t : ι, (r s * p s) * w t = (r t * p t) * w s :=
  hasTokenWeight_iff_mul_eq hr hp hw

theorem isExponentBalanced_iff_div_weight_eq {ι : Type*} {r w p : ι → ℝ}
    (hr : IsPositiveVec r) (hp : IsPositiveVec p) (hw : IsPositiveVec w) :
    IsExponentBalanced r w p ↔ ∀ s t : ι, (r s * p s) / w s = (r t * p t) / w t :=
  hasTokenWeight_iff_div_weight_eq hr hp hw

/-- No-arbitrage equilibrium condition between a pool `(r, w)` and an external market with unit
prices `p`: reserves, weights, and prices are strictly positive and `P_{o/i} = p_o / p_i` for all
token pairs `o, i`. -/
def IsNoArbitrage {ι : Type*} (r w p : ι → ℝ) : Prop :=
  IsPositiveVec r ∧ IsPositiveVec w ∧ IsPositiveVec p ∧
    ∀ o i : ι, spotPrice r w o i = p o / p i

theorem isNoArbitrage_def {ι : Type*} (r w p : ι → ℝ) :
    IsNoArbitrage r w p =
      (IsPositiveVec r ∧ IsPositiveVec w ∧ IsPositiveVec p ∧
        ∀ o i : ι, spotPrice r w o i = p o / p i) := by rfl

@[simp]
theorem isNoArbitrage_iff {ι : Type*} {r w p : ι → ℝ} :
    IsNoArbitrage r w p ↔
      IsPositiveVec r ∧ IsPositiveVec w ∧ IsPositiveVec p ∧
        ∀ o i : ι, spotPrice r w o i = p o / p i := by rfl

theorem IsNoArbitrage.pos_reserves {ι : Type*} {r w p : ι → ℝ} (h : IsNoArbitrage r w p) :
    IsPositiveVec r := h.1

theorem IsNoArbitrage.pos_weights {ι : Type*} {r w p : ι → ℝ} (h : IsNoArbitrage r w p) :
    IsPositiveVec w := h.2.1

theorem IsNoArbitrage.pos_prices {ι : Type*} {r w p : ι → ℝ} (h : IsNoArbitrage r w p) :
    IsPositiveVec p := h.2.2.1

theorem IsNoArbitrage.spotPrice_eq {ι : Type*} {r w p : ι → ℝ} (h : IsNoArbitrage r w p)
    (o i : ι) : spotPrice r w o i = p o / p i := h.2.2.2 o i

theorem IsNoArbitrage.comp {ι κ : Type*} {r w p : ι → ℝ} (h : IsNoArbitrage r w p)
    (e : κ → ι) : IsNoArbitrage (r ∘ e) (w ∘ e) (p ∘ e) :=
  ⟨h.pos_reserves.comp e, h.pos_weights.comp e, h.pos_prices.comp e,
    fun o i => h.spotPrice_eq (e o) (e i)⟩

/-! ### Dynamic Exponent Market Maker Operations and Reachable States -/

/-- State-dependent invariant function `f(x) = x^w` at a DEMM pool state `χ = (r, w)`. -/
def demmInvariant {ι : Type*} [Fintype ι] (χ : (ι → ℝ) × (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  invariantFun χ.2 x

theorem demmInvariant_def {ι : Type*} [Fintype ι] (χ : (ι → ℝ) × (ι → ℝ)) (x : ι → ℝ) :
    demmInvariant χ x = invariantFun χ.2 x := by rfl

@[simp]
theorem demmInvariant_apply {ι : Type*} [Fintype ι] (χ : (ι → ℝ) × (ι → ℝ)) (x : ι → ℝ) :
    demmInvariant χ x = invariantFun χ.2 x := by rfl

/-- DEMM pool initialization: initializes the DEMM pool state to `χ = (r, 1)`. -/
def demmInitialize {ι : Type*} (r : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (r, fun _ => 1)

theorem demmInitialize_def {ι : Type*} (r : ι → ℝ) :
    demmInitialize r = (r, fun _ => 1) := by rfl

@[simp]
theorem demmInitialize_fst {ι : Type*} (r : ι → ℝ) :
    (demmInitialize r).1 = r := by rfl

@[simp]
theorem demmInitialize_snd {ι : Type*} (r : ι → ℝ) :
    (demmInitialize r).2 = fun _ => 1 := by rfl

/-- Initial LP token vector `1 = (1, …, 1)` minted when initializing a DEMM pool. -/
def demmInitialLP (ι : Type*) : ι → ℝ :=
  fun _ => 1

theorem demmInitialLP_def (ι : Type*) :
    demmInitialLP ι = fun _ => 1 := by rfl

@[simp]
theorem demmInitialLP_apply (ι : Type*) (t : ι) :
    demmInitialLP ι t = 1 := by rfl

theorem demmInitialLP_isPositiveVec (ι : Type*) :
    IsPositiveVec (demmInitialLP ι) := by
  rw [isPositiveVec_iff]
  intro t
  simp

/-- DEMM swap output: swapping `∂r_i` of token `i` at DEMM state `χ = (r, w)` yields
`∂r_o = r_o - r_o (r_i / (r_i + ∂r_i))^(w_i / w_o)` of token `o`. -/
def demmTradeOut {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) : ℝ :=
  cpmmTradeOut χ.1 χ.2 i o dr_i

theorem demmTradeOut_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    demmTradeOut χ i o dr_i = cpmmTradeOut χ.1 χ.2 i o dr_i := by rfl

@[simp]
theorem demmTradeOut_apply {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    demmTradeOut χ i o dr_i = cpmmTradeOut χ.1 χ.2 i o dr_i := by rfl

/-- DEMM trade operation: swapping `∂r_i` of token `i` for token `o` updates the DEMM state from
`χ = (r, w)` to `χ' = (r', w)`. -/
def demmTrade {ι : Type*} [DecidableEq ι] (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (cpmmTradeReserves χ.1 χ.2 i o dr_i, χ.2)

theorem demmTrade_def {ι : Type*} [DecidableEq ι] (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    demmTrade χ i o dr_i = (cpmmTradeReserves χ.1 χ.2 i o dr_i, χ.2) := by rfl

@[simp]
theorem demmTrade_fst {ι : Type*} [DecidableEq ι] (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    (demmTrade χ i o dr_i).1 = cpmmTradeReserves χ.1 χ.2 i o dr_i := by rfl

@[simp]
theorem demmTrade_snd {ι : Type*} [DecidableEq ι] (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_i : ℝ) :
    (demmTrade χ i o dr_i).2 = χ.2 := by rfl

/-- Reserve update for DEMM liquidity provision: `r' = r + Δr`. -/
def demmProvideReserves {ι : Type*} (r dr : ι → ℝ) : ι → ℝ :=
  fun t => r t + dr t

theorem demmProvideReserves_def {ι : Type*} (r dr : ι → ℝ) :
    demmProvideReserves r dr = fun t => r t + dr t := by rfl

@[simp]
theorem demmProvideReserves_apply {ι : Type*} (r dr : ι → ℝ) (t : ι) :
    demmProvideReserves r dr t = r t + dr t := by rfl

/-- Weight update for DEMM liquidity provision: `w_t' = ((r_t + Δr_t) / r_t) w_t`. -/
def demmProvideWeights {ι : Type*} (r w dr : ι → ℝ) : ι → ℝ :=
  fun t => ((r t + dr t) / r t) * w t

theorem demmProvideWeights_def {ι : Type*} (r w dr : ι → ℝ) :
    demmProvideWeights r w dr = fun t => ((r t + dr t) / r t) * w t := by rfl

@[simp]
theorem demmProvideWeights_apply {ι : Type*} (r w dr : ι → ℝ) (t : ι) :
    demmProvideWeights r w dr t = ((r t + dr t) / r t) * w t := by rfl

/-- Token-specific LP tokens minted by DEMM liquidity provision: for each `t`, the liquidity
provider receives `(Δr_t / r_t) w_t` of LP token `t`. -/
def demmMintedLP {ι : Type*} (r w dr : ι → ℝ) : ι → ℝ :=
  fun t => (dr t / r t) * w t

theorem demmMintedLP_def {ι : Type*} (r w dr : ι → ℝ) :
    demmMintedLP r w dr = fun t => (dr t / r t) * w t := by rfl

@[simp]
theorem demmMintedLP_apply {ι : Type*} (r w dr : ι → ℝ) (t : ι) :
    demmMintedLP r w dr t = (dr t / r t) * w t := by rfl

/-- DEMM liquidity provision: depositing `Δr` tokens updates the DEMM state from `χ = (r, w)` to
`χ' = (r + Δr, w')`. -/
def demmProvide {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dr : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (demmProvideReserves χ.1 dr, demmProvideWeights χ.1 χ.2 dr)

theorem demmProvide_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dr : ι → ℝ) :
    demmProvide χ dr = (demmProvideReserves χ.1 dr, demmProvideWeights χ.1 χ.2 dr) := by rfl

@[simp]
theorem demmProvide_fst {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dr : ι → ℝ) :
    (demmProvide χ dr).1 = demmProvideReserves χ.1 dr := by rfl

@[simp]
theorem demmProvide_snd {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dr : ι → ℝ) :
    (demmProvide χ dr).2 = demmProvideWeights χ.1 χ.2 dr := by rfl

theorem demmProvideWeights_isPositiveVec {ι : Type*} {r w dr : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w) (hr' : IsPositiveVec (demmProvideReserves r dr)) :
    IsPositiveVec (demmProvideWeights r w dr) := by
  rw [isPositiveVec_iff]
  intro t
  rw [demmProvideWeights_apply]
  have hrt' : 0 < r t + dr t := by simpa using hr'.pos t
  exact mul_pos (div_pos hrt' (hr.pos t)) (hw.pos t)

/-- Reserve update for DEMM liquidity withdrawal: `r_t' = r_t ((w_t - Δw_t) / w_t)`. -/
def demmWithdrawReserves {ι : Type*} (r w dw : ι → ℝ) : ι → ℝ :=
  fun t => r t * ((w t - dw t) / w t)

theorem demmWithdrawReserves_def {ι : Type*} (r w dw : ι → ℝ) :
    demmWithdrawReserves r w dw = fun t => r t * ((w t - dw t) / w t) := by rfl

@[simp]
theorem demmWithdrawReserves_apply {ι : Type*} (r w dw : ι → ℝ) (t : ι) :
    demmWithdrawReserves r w dw t = r t * ((w t - dw t) / w t) := by rfl

/-- Weight update for DEMM liquidity withdrawal: `w' = w - Δw`. -/
def demmWithdrawWeights {ι : Type*} (w dw : ι → ℝ) : ι → ℝ :=
  fun t => w t - dw t

theorem demmWithdrawWeights_def {ι : Type*} (w dw : ι → ℝ) :
    demmWithdrawWeights w dw = fun t => w t - dw t := by rfl

@[simp]
theorem demmWithdrawWeights_apply {ι : Type*} (w dw : ι → ℝ) (t : ι) :
    demmWithdrawWeights w dw t = w t - dw t := by rfl

/-- Tokens received by the withdrawer under DEMM liquidity withdrawal: `r_t (Δw_t / w_t)` of
token `t`. -/
def demmWithdrawnTokens {ι : Type*} (r w dw : ι → ℝ) : ι → ℝ :=
  fun t => r t * (dw t / w t)

theorem demmWithdrawnTokens_def {ι : Type*} (r w dw : ι → ℝ) :
    demmWithdrawnTokens r w dw = fun t => r t * (dw t / w t) := by rfl

@[simp]
theorem demmWithdrawnTokens_apply {ι : Type*} (r w dw : ι → ℝ) (t : ι) :
    demmWithdrawnTokens r w dw t = r t * (dw t / w t) := by rfl

/-- DEMM liquidity withdrawal: redeeming `Δw` LP tokens updates the DEMM state from `χ = (r, w)`
to `χ' = (r', w - Δw)`. -/
def demmWithdraw {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dw : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (demmWithdrawReserves χ.1 χ.2 dw, demmWithdrawWeights χ.2 dw)

theorem demmWithdraw_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dw : ι → ℝ) :
    demmWithdraw χ dw = (demmWithdrawReserves χ.1 χ.2 dw, demmWithdrawWeights χ.2 dw) := by rfl

@[simp]
theorem demmWithdraw_fst {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dw : ι → ℝ) :
    (demmWithdraw χ dw).1 = demmWithdrawReserves χ.1 χ.2 dw := by rfl

@[simp]
theorem demmWithdraw_snd {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (dw : ι → ℝ) :
    (demmWithdraw χ dw).2 = demmWithdrawWeights χ.2 dw := by rfl

theorem demmWithdrawReserves_isPositiveVec {ι : Type*} {r w dw : ι → ℝ}
    (hr : IsPositiveVec r) (hw : IsPositiveVec w)
    (hw' : IsPositiveVec (demmWithdrawWeights w dw)) :
    IsPositiveVec (demmWithdrawReserves r w dw) := by
  rw [isPositiveVec_iff]
  intro t
  rw [demmWithdrawReserves_apply]
  have hwt' : 0 < w t - dw t := by simpa using hw'.pos t
  exact mul_pos (hr.pos t) (div_pos hwt' (hw.pos t))

/-- Inductive reachability relation for a DEMM pool state `χ = (r, w)` together with the vector
`L : ι → ℝ` of LP tokens in circulation, generated by `demmInitialize` (with positive reserves)
and closed under `demmTrade` (with `0 < χ.1 i + dr_i`), `demmProvide` (with `Δr ≥ 0`), and
`demmWithdraw` (with `Δw ≥ 0` and positive remaining weights `demmWithdrawWeights χ.2 Δw`). -/
inductive DEMMValidState {ι : Type*} [DecidableEq ι] :
    ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) → Prop
  | init (r : ι → ℝ) (hr : IsPositiveVec r) :
      DEMMValidState (demmInitialize r) (demmInitialLP ι)
  | trade {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ}
      (h : DEMMValidState χ L) (i o : ι) (dr_i : ℝ) (hdr : 0 < χ.1 i + dr_i) :
      DEMMValidState (demmTrade χ i o dr_i) L
  | provide {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ}
      (h : DEMMValidState χ L) (dr : ι → ℝ) (hdr : ∀ t : ι, 0 ≤ dr t) :
      DEMMValidState (demmProvide χ dr) (fun t => L t + demmMintedLP χ.1 χ.2 dr t)
  | withdraw {χ : (ι → ℝ) × (ι → ℝ)} {L : ι → ℝ}
      (h : DEMMValidState χ L) (dw : ι → ℝ) (hdw : ∀ t : ι, 0 ≤ dw t)
      (hw' : IsPositiveVec (demmWithdrawWeights χ.2 dw)) :
      DEMMValidState (demmWithdraw χ dw) (fun t => L t - dw t)

/-! ### Inverse Swaps, Fees, Divergence, Pool Modification, and TWAP -/

/-- Exact input `∂r_i` of token `i` needed to obtain `dr_o = ∂r_o` of token `o` at DEMM state
`χ = (r, w)` (buying-direction counterpart to `demmTradeOut`, intended for `0 ≤ ∂r_o < r_o`). -/
def demmTradeIn {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_o : ℝ) : ℝ :=
  χ.1 i * ((χ.1 o / (χ.1 o - dr_o)) ^ (χ.2 o / χ.2 i) - 1)

theorem demmTradeIn_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (i o : ι) (dr_o : ℝ) :
    demmTradeIn χ i o dr_o =
      χ.1 i * ((χ.1 o / (χ.1 o - dr_o)) ^ (χ.2 o / χ.2 i) - 1) := by rfl

/-- Fee-adjusted trade output formula: when the protocol charges a `(1 - ρ) * 100%` transaction fee,
swapping `dr_i = ∂r_i` of token `i` returns `∂r_o = r_o - r_o (r_i / (r_i + ρ ∂r_i))^(w_i / w_o)`
of token `o`. -/
def demmFeeTradeOut {ι : Type*} (r w : ι → ℝ) (i o : ι) (ρ dr_i : ℝ) : ℝ :=
  r o - r o * (r i / (r i + ρ * dr_i)) ^ (w i / w o)

theorem demmFeeTradeOut_def {ι : Type*} (r w : ι → ℝ) (i o : ι) (ρ dr_i : ℝ) :
    demmFeeTradeOut r w i o ρ dr_i =
      r o - r o * (r i / (r i + ρ * dr_i)) ^ (w i / w o) := by rfl

@[simp]
theorem demmFeeTradeOut_one {ι : Type*} (r w : ι → ℝ) (i o : ι) (dr_i : ℝ) :
    demmFeeTradeOut r w i o 1 dr_i = cpmmTradeOut r w i o dr_i := by
  simp [demmFeeTradeOut_def, cpmmTradeOut_def]

/-- Incoming token transaction fee `(1 - ρ) ∂r_i`. -/
def demmInputFee (ρ dr_i : ℝ) : ℝ :=
  (1 - ρ) * dr_i

theorem demmInputFee_def (ρ dr_i : ℝ) :
    demmInputFee ρ dr_i = (1 - ρ) * dr_i := by rfl

@[simp]
theorem demmInputFee_add_effective (ρ dr_i : ℝ) :
    ρ * dr_i + demmInputFee ρ dr_i = dr_i := by
  rw [demmInputFee_def]
  ring

/-- Outgoing token withheld transaction fee:
`r_o (r_i / (r_i + ρ ∂r_i))^(w_i / w_o) - r_o (r_i / (r_i + ∂r_i))^(w_i / w_o)`. -/
def demmWithheldOutputFee {ι : Type*} (r w : ι → ℝ) (i o : ι) (ρ dr_i : ℝ) : ℝ :=
  r o * (r i / (r i + ρ * dr_i)) ^ (w i / w o) -
    r o * (r i / (r i + dr_i)) ^ (w i / w o)

theorem demmWithheldOutputFee_def {ι : Type*} (r w : ι → ℝ) (i o : ι) (ρ dr_i : ℝ) :
    demmWithheldOutputFee r w i o ρ dr_i =
      r o * (r i / (r i + ρ * dr_i)) ^ (w i / w o) -
        r o * (r i / (r i + dr_i)) ^ (w i / w o) := by rfl

/-- Net market value divergence `poolMarketValue r_pool p' - poolMarketValue r_hold p'` between
a post-arbitrage allocation `r_pool` and an initial held allocation `r_hold` at prices `p'`. -/
def netValueDivergence {ι : Type*} [Fintype ι] (r_hold r_pool p' : ι → ℝ) : ℝ :=
  poolMarketValue r_pool p' - poolMarketValue r_hold p'

theorem netValueDivergence_def {ι : Type*} [Fintype ι] (r_hold r_pool p' : ι → ℝ) :
    netValueDivergence r_hold r_pool p' =
      poolMarketValue r_pool p' - poolMarketValue r_hold p' := by rfl

/-- Relative impermanent loss/gain ratio `poolMarketValue r_pool p' / poolMarketValue r_hold p'`. -/
def relativeValueRatio {ι : Type*} [Fintype ι] (r_hold r_pool p' : ι → ℝ) : ℝ :=
  poolMarketValue r_pool p' / poolMarketValue r_hold p'

theorem relativeValueRatio_def {ι : Type*} [Fintype ι] (r_hold r_pool p' : ι → ℝ) :
    relativeValueRatio r_hold r_pool p' =
      poolMarketValue r_pool p' / poolMarketValue r_hold p' := by rfl

/-- Reserve vector update when adding a new token with deposit `dr_t` into token `t` and initial
reserve `r_new`. -/
def demmAddTokenReserves {n : ℕ} (r : Fin n → ℝ) (t : Fin n) (dr_t r_new : ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (Function.update r t (r t + dr_t)) r_new

theorem demmAddTokenReserves_def {n : ℕ} (r : Fin n → ℝ) (t : Fin n) (dr_t r_new : ℝ) :
    demmAddTokenReserves r t dr_t r_new =
      Fin.snoc (Function.update r t (r t + dr_t)) r_new := by rfl

@[simp]
theorem demmAddTokenReserves_castSucc_self {n : ℕ} (r : Fin n → ℝ) (t : Fin n) (dr_t r_new : ℝ) :
    demmAddTokenReserves r t dr_t r_new t.castSucc = r t + dr_t := by
  simp [demmAddTokenReserves_def]

@[simp]
theorem demmAddTokenReserves_castSucc_ne {n : ℕ} (r : Fin n → ℝ) {t s : Fin n} (hst : s ≠ t)
    (dr_t r_new : ℝ) :
    demmAddTokenReserves r t dr_t r_new s.castSucc = r s := by
  simp [demmAddTokenReserves_def, hst]

@[simp]
theorem demmAddTokenReserves_last {n : ℕ} (r : Fin n → ℝ) (t : Fin n) (dr_t r_new : ℝ) :
    demmAddTokenReserves r t dr_t r_new (Fin.last n) = r_new := by
  simp [demmAddTokenReserves_def]

/-- Weight vector update when adding a new token with deposit `dr_t` into token `t`. -/
def demmAddTokenWeights {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.snoc (Function.update w t (((r t + dr_t) / r t) * w t)) ((dr_t / r t) * w t)

theorem demmAddTokenWeights_def {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) :
    demmAddTokenWeights r w t dr_t =
      Fin.snoc (Function.update w t (((r t + dr_t) / r t) * w t)) ((dr_t / r t) * w t) := by rfl

@[simp]
theorem demmAddTokenWeights_castSucc_self {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) :
    demmAddTokenWeights r w t dr_t t.castSucc = ((r t + dr_t) / r t) * w t := by
  simp [demmAddTokenWeights_def]

@[simp]
theorem demmAddTokenWeights_castSucc_ne {n : ℕ} (r w : Fin n → ℝ) {t s : Fin n} (hst : s ≠ t)
    (dr_t : ℝ) :
    demmAddTokenWeights r w t dr_t s.castSucc = w s := by
  simp [demmAddTokenWeights_def, hst]

@[simp]
theorem demmAddTokenWeights_last {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) :
    demmAddTokenWeights r w t dr_t (Fin.last n) = (dr_t / r t) * w t := by
  simp [demmAddTokenWeights_def]

/-- Common number `(Δr_t / r_t) w_t` of LP tokens minted for existing token `t` and the newly
added token when adding a token. -/
def demmAddTokenMintedLP {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) : ℝ :=
  (dr_t / r t) * w t

theorem demmAddTokenMintedLP_def {n : ℕ} (r w : Fin n → ℝ) (t : Fin n) (dr_t : ℝ) :
    demmAddTokenMintedLP r w t dr_t = (dr_t / r t) * w t := by rfl

/-- Add-token operation: returns the updated `(n + 1)`-token DEMM pool state `χ' = (r', w')`. -/
def demmAddToken {n : ℕ} (χ : (Fin n → ℝ) × (Fin n → ℝ)) (t : Fin n) (dr_t r_new : ℝ) :
    (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (demmAddTokenReserves χ.1 t dr_t r_new, demmAddTokenWeights χ.1 χ.2 t dr_t)

theorem demmAddToken_def {n : ℕ} (χ : (Fin n → ℝ) × (Fin n → ℝ)) (t : Fin n) (dr_t r_new : ℝ) :
    demmAddToken χ t dr_t r_new =
      (demmAddTokenReserves χ.1 t dr_t r_new, demmAddTokenWeights χ.1 χ.2 t dr_t) := by rfl

/-- Sub-pool restriction along a subset `A : Finset ι` of tokens:
`χ_A = ((r_t)_{t ∈ A}, (w_t)_{t ∈ A})`. -/
def demmSplitSubpool {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A : Finset ι) :
    (↥A → ℝ) × (↥A → ℝ) :=
  (fun t => χ.1 t.1, fun t => χ.2 t.1)

theorem demmSplitSubpool_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A : Finset ι) :
    demmSplitSubpool χ A = (fun t => χ.1 t.1, fun t => χ.2 t.1) := by rfl

@[simp]
theorem demmSplitSubpool_fst {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A : Finset ι) :
    (demmSplitSubpool χ A).1 = fun t => χ.1 t.1 := by rfl

@[simp]
theorem demmSplitSubpool_snd {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A : Finset ι) :
    (demmSplitSubpool χ A).2 = fun t => χ.2 t.1 := by rfl

/-- Split-pool operation: given arbitrary subsets `A, B : Finset ι`, splitting `χ = (r, w)` yields
the pair of sub-pool states `(χ_A, χ_B)`. -/
def demmSplitPool {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A B : Finset ι) :
    ((↥A → ℝ) × (↥A → ℝ)) × ((↥B → ℝ) × (↥B → ℝ)) :=
  (demmSplitSubpool χ A, demmSplitSubpool χ B)

theorem demmSplitPool_def {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A B : Finset ι) :
    demmSplitPool χ A B = (demmSplitSubpool χ A, demmSplitSubpool χ B) := by rfl

@[simp]
theorem demmSplitPool_fst {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A B : Finset ι) :
    (demmSplitPool χ A B).1 = demmSplitSubpool χ A := by rfl

@[simp]
theorem demmSplitPool_snd {ι : Type*} (χ : (ι → ℝ) × (ι → ℝ)) (A B : Finset ι) :
    (demmSplitPool χ A B).2 = demmSplitSubpool χ B := by rfl

/-- Geometric time-weighted average (TWAP) of the LP-to-reserve ratio over a window of
`k + 1` blocks: `G_t = (∏ j : Fin (k + 1), (w^{(j)}_t / r^{(j)}_t)) ^ (1 / (k + 1))`. -/
def demmGeometricTWAP {ι : Type*} {k : ℕ} (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ))
    (t : ι) : ℝ :=
  (∏ j : Fin (k + 1), ((history j).2 t / (history j).1 t)) ^ (1 / ((k : ℝ) + 1))

theorem demmGeometricTWAP_def {ι : Type*} {k : ℕ}
    (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)) (t : ι) :
    demmGeometricTWAP history t =
      (∏ j : Fin (k + 1), ((history j).2 t / (history j).1 t)) ^ (1 / ((k : ℝ) + 1)) := by rfl

/-- TWAP-modified exponent update during liquidity provision: `w'_t = (r_t + Δr_t) G_t`. -/
def demmTWAPProvideWeights {ι : Type*} {k : ℕ} (r dr : ι → ℝ)
    (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)) : ι → ℝ :=
  fun t => (r t + dr t) * demmGeometricTWAP history t

theorem demmTWAPProvideWeights_def {ι : Type*} {k : ℕ} (r dr : ι → ℝ)
    (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)) :
    demmTWAPProvideWeights r dr history =
      fun t => (r t + dr t) * demmGeometricTWAP history t := by rfl

@[simp]
theorem demmTWAPProvideWeights_apply {ι : Type*} {k : ℕ} (r dr : ι → ℝ)
    (history : Fin (k + 1) → (ι → ℝ) × (ι → ℝ)) (t : ι) :
    demmTWAPProvideWeights r dr history t = (r t + dr t) * demmGeometricTWAP history t := by rfl

end

end Papers.arxiv_2507_22732
