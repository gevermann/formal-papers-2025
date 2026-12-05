module

/- Source paper attribution (adapted work):
   Adapted from: A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev,
   "Bounds for the Success Probability in the Odds Theorem",
   arXiv:2511.21370 (2025-11-26, stat1_v4.tex), https://arxiv.org/abs/2511.21370.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.OptimalStopping.OddsTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lower Bounds on the Success Probability in Bruss's Odds Theorem (Cases 1 and 2)

This module formalizes the AM-GM core inequalities together with Cases 1 and 2 of the lower
bounds and sharpness realizations for the optimal success probability in Bruss's odds theorem
from Kabaeva, Logachov, and Yambartsev (`stat1_v4.tex`).
Case 3 (`s < n`, `1 + 1 / (n - s) < R_s`) and the threshold-only Corollary live in
`Papers.arxiv_2511_21370.LowerBoundsCase3`.

Given independent `{0, 1}`-valued indicators with success probabilities `p j ∈ [0, 1)`, odds
`r := brussOdds p`, optimal threshold `s := brussThreshold r`, and tail odds sum
`R_s := oddsTailSum r s`, the optimal success probability `V_n = brussValue p s` satisfies sharp
casewise lower bounds according to whether `R_s < 1`, `1 ≤ R_s ≤ 1 + 1 / (n - s)`, or
`s < n` and `1 + 1 / (n - s) < R_s`.

## Main declarations

* `Papers.arxiv_2511_21370.prod_one_add_le_pow_mean`,
  `Papers.arxiv_2511_21370.brussValue_ge_tail_mean_bound`: AM-GM upper bound on `∏ (1 + r j)`
  and the resulting general lower bound on `brussValue p l`.
* `Papers.arxiv_2511_21370.brussThreshold_eq_one_of_oddsTailSum_lt_one`,
  `Papers.arxiv_2511_21370.brussValue_ge_case1`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_case1`,
  `Papers.arxiv_2511_21370.brussValue_eq_case1_of_const`,
  `Papers.arxiv_2511_21370.exists_bruss_case1_equality_realization`: case `R_s < 1` (`s = 1`),
  probability-space consequence, and equal-odds sharpness realization on `Fin n → Bool`.
* `Papers.arxiv_2511_21370.rpow_neg_succ_le_mul_rpow_neg_succ`,
  `Papers.arxiv_2511_21370.brussValue_ge_case2`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_case2`,
  `Papers.arxiv_2511_21370.brussValue_eq_case2_of_tail_eq`,
  `Papers.arxiv_2511_21370.exists_bruss_case2_equality_realization`: monotonicity core, case
  `1 ≤ R_s ≤ 1 + 1 / (n - s)` (extended to `s = n`), probability-space consequence, and sharpness
  realization on `Fin n → Bool`.

## Source correspondence

All references below are to `stat1_v4.tex` (Case 3 and the
Corollary are formalized in `LowerBoundsCase3`):

* Section 1, Theorem 4, Item 1 (lines 344–351) & Section 2.2 (lines 500–510):
  `Papers.arxiv_2511_21370.brussThreshold_eq_one_of_oddsTailSum_lt_one`,
  `Papers.arxiv_2511_21370.brussValue_ge_case1`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_case1`,
  `Papers.arxiv_2511_21370.brussValue_eq_case1_of_const` (`\eqref{11.07.2}`),
  `Papers.arxiv_2511_21370.exists_bruss_case1_equality_realization`.
* Section 1, Theorem 4, Item 2 (lines 353–360) & Section 2.2 (lines 514–548):
  `Papers.arxiv_2511_21370.rpow_neg_succ_le_mul_rpow_neg_succ`,
  `Papers.arxiv_2511_21370.brussValue_ge_case2`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_case2`,
  `Papers.arxiv_2511_21370.brussValue_eq_case2_of_tail_eq` (`\eqref{11.07.3}`),
  `Papers.arxiv_2511_21370.exists_bruss_case2_equality_realization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21370

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

/-! ### Private tail-filter and Bernoulli-realization helpers -/

private lemma tailFilter_eq_image {n l : ℕ} (hl1 : 1 ≤ l) :
    Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1) =
      Finset.image (fun k : Fin (n - (l - 1)) ↦ ⟨l - 1 + k.1, by omega⟩) Finset.univ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨⟨j.1 - (l - 1), by omega⟩, Fin.ext ?_⟩
    dsimp
    omega
  · rintro ⟨k, rfl⟩
    dsimp
    omega

private lemma card_tailFilter {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)).card = n - l + 1 := by
  rw [tailFilter_eq_image hl1, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro a b hab
    ext
    simp only [Fin.mk.injEq] at hab
    omega

private lemma nonempty_tailFilter {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)).Nonempty :=
  ⟨⟨l - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩

private lemma oddsTailSum_eq_sum_filter {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    oddsTailSum r l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1), r j := by
  rw [oddsTailSum_def, ← Finset.sum_filter (p := fun j : Fin n ↦ l ≤ j.1 + 1)]

private lemma prod_one_add_tail_eq_prod_filter {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    (∏ j : Fin n, if l ≤ j.1 + 1 then 1 + r j else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1), (1 + r j) := by
  rw [← Finset.prod_filter (p := fun j : Fin n ↦ l ≤ j.1 + 1)]

private lemma integral_brussIndicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_ind : IsBrussIndicator I) (j : Fin n) :
    0 ≤ ∫ ω, I j ω ∂P := by
  rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
  exact measureReal_nonneg

private lemma brussBernoulli_win_eq_value {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hp_lt : ∀ j, p j < 1) {l : ℕ} (hl : l ≤ n) :
    (brussBernoulliMeasure p hp).real
        (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd l)) =
      brussValue p l := by
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
    isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt hl]
  congr 1
  funext j
  exact integral_brussBernoulliInd_eq p hp j

/-! ### AM-GM helpers -/

section AmGmHelpers

/-- By AM-GM on a nonempty finite index set `S`, the product `∏ j ∈ S, (1 + r j)` for
nonnegative `r` is bounded above by `(1 + (∑ j ∈ S, r j) / S.card) ^ S.card`. -/
theorem prod_one_add_le_pow_mean {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (r : ι → ℝ) (hr : ∀ j ∈ S, 0 ≤ r j) :
    ∏ j ∈ S, (1 + r j) ≤ (1 + (∑ j ∈ S, r j) / (S.card : ℝ)) ^ S.card := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hnonneg : ∀ j ∈ S, 0 ≤ 1 + r j := fun j hj ↦ by linarith [hr j hj]
  have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ ↦ (S.card : ℝ)⁻¹)
    (fun j ↦ 1 + r j) (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [hcard_ne]) hnonneg
  have hrhs : ∑ j ∈ S, (S.card : ℝ)⁻¹ * (1 + r j) =
      1 + (∑ j ∈ S, r j) / (S.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_add, inv_mul_cancel₀ hcard_ne, div_eq_inv_mul]
  have hlhs : (∏ j ∈ S, (1 + r j)) ^ (S.card : ℝ)⁻¹ =
      ∏ j ∈ S, (1 + r j) ^ (S.card : ℝ)⁻¹ :=
    (Real.finsetProd_rpow S (fun j ↦ 1 + r j) hnonneg (S.card : ℝ)⁻¹).symm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg hnonneg) _)
    (hlhs.symm ▸ hamgm.trans_eq hrhs) S.card
  rwa [← Real.rpow_natCast ((∏ j ∈ S, (1 + r j)) ^ (S.card : ℝ)⁻¹) S.card,
    ← Real.rpow_mul (Finset.prod_nonneg hnonneg), inv_mul_cancel₀ hcard_ne, Real.rpow_one] at hpow

/-- AM-GM lower bound on `brussValue p l` for any starting index `1 ≤ l ≤ n` and success
probabilities `p : Fin n → ℝ` in `[0, 1)`. -/
theorem brussValue_ge_tail_mean_bound {n : ℕ} {p : Fin n → ℝ} {l : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) :
    oddsTailSum (brussOdds p) l *
        (1 + oddsTailSum (brussOdds p) l / ((n - l + 1 : ℕ) : ℝ)) ^
          (-((n - l + 1 : ℕ) : ℝ)) ≤
      brussValue p l := by
  let r := brussOdds p
  let Rl := oddsTailSum r l
  let S := Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)
  have hr : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hS_ne : S.Nonempty := nonempty_tailFilter hl1 hln
  have hS_card : S.card = n - l + 1 := card_tailFilter hl1 hln
  have hRl_nonneg : 0 ≤ Rl := oddsTailSum_nonneg hr l
  have hprod_pos : 0 < ∏ j ∈ S, (1 + r j) :=
    Finset.prod_pos fun j _ ↦ by linarith [hr j]
  have hprod_le : ∏ j ∈ S, (1 + r j) ≤ (1 + Rl / ((n - l + 1 : ℕ) : ℝ)) ^ (n - l + 1) := by
    have ham := prod_one_add_le_pow_mean S hS_ne r (fun j _ ↦ hr j)
    rwa [hS_card, ← oddsTailSum_eq_sum_filter] at ham
  have hm_pos : (0 : ℝ) < ((n - l + 1 : ℕ) : ℝ) := by positivity
  have hbase_pos : 0 < 1 + Rl / ((n - l + 1 : ℕ) : ℝ) := by positivity
  have hval : brussValue p l = Rl / ∏ j ∈ S, (1 + r j) := by
    rw [brussValue_eq_div_prod_one_add (fun j ↦ (hp1 j).ne) l, prod_one_add_tail_eq_prod_filter]
  have hdiv : Rl / (1 + Rl / ((n - l + 1 : ℕ) : ℝ)) ^ (n - l + 1) ≤
      Rl / ∏ j ∈ S, (1 + r j) :=
    div_le_div_of_nonneg_left hRl_nonneg hprod_pos hprod_le
  rw [← hval] at hdiv
  rwa [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, ← div_eq_mul_inv]

end AmGmHelpers

/-! ### Case 1: `R_s < 1` (`s = 1`) -/

section Case1

/-- If the optimal threshold tail odds sum satisfies `oddsTailSum r (brussThreshold r) < 1`, then
the optimal threshold is `brussThreshold r = 1`. -/
theorem brussThreshold_eq_one_of_oddsTailSum_lt_one {n : ℕ} {r : Fin n → ℝ}
    (hlt : oddsTailSum r (brussThreshold r) < 1) : brussThreshold r = 1 := by
  have h1 : 1 ≤ brussThreshold r := one_le_brussThreshold r
  by_contra hne
  exact absurd (one_le_oddsTailSum_of_two_le_brussThreshold (by omega)) (not_le_of_gt hlt)

/-- Lower bound for `brussValue` when `oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) < 1`
(in which case `brussThreshold (brussOdds p) = 1`). -/
theorem brussValue_ge_case1 {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hRs : oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) < 1) :
    oddsTailSum (brussOdds p) 1 *
        (1 + oddsTailSum (brussOdds p) 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
      brussValue p (brussThreshold (brussOdds p)) := by
  rw [brussThreshold_eq_one_of_oddsTailSum_lt_one hRs]
  have h1 := brussValue_ge_tail_mean_bound (p := p) (l := 1) le_rfl hn hp0 hp1
  rwa [Nat.sub_add_cancel hn] at h1

/-- Probability-space lower bound on the optimal winning probability when the threshold tail odds
sum is strictly less than `1`. -/
theorem measureReal_brussWinEvent_ge_case1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hRs : oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
      (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) < 1) :
    oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) 1 *
        (1 + oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_ge_case1 hn (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hRs

/-- Equal-probability sharpness formula for `R_1 = a ∈ [0, 1)`: setting `p j = a / (n + a)` for
all `j` yields threshold `1`, total odds `a`, and exact value `a * (1 + a / n) ^ (-n)`. -/
theorem brussValue_eq_case1_of_const {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hp : ∀ j : Fin n, p j = a / ((n : ℝ) + a)) :
    brussThreshold (brussOdds p) = 1 ∧
      oddsTailSum (brussOdds p) 1 = a ∧
      brussValue p 1 = a * (1 + a / (n : ℝ)) ^ (-(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + a := by linarith
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_lt : ∀ j, p j < 1 := fun j ↦ by
    rw [hp j, div_lt_one hden_pos]
    linarith
  have hodds : ∀ j, brussOdds p j = a / (n : ℝ) := fun j ↦ by
    rw [brussOdds_apply, hp j]
    have hsub : 1 - a / ((n : ℝ) + a) = (n : ℝ) / ((n : ℝ) + a) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsub, div_div_div_cancel_right₀ hden_pos.ne']
  have hR1 : oddsTailSum (brussOdds p) 1 = a := by
    rw [oddsTailSum_one]
    calc
      ∑ j : Fin n, brussOdds p j = ∑ _j : Fin n, (a / (n : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ hodds j
      _ = (n : ℝ) * (a / (n : ℝ)) := by simp
      _ = a := mul_div_cancel₀ a hn_pos.ne'
  have hthr : brussThreshold (brussOdds p) = 1 :=
    brussThreshold_eq_one_of_lt
      (fun j ↦ by rw [hodds j]; exact div_nonneg ha0 hn_pos.le)
      (hR1 ▸ ha1)
  have hval : brussValue p 1 = a * (1 + a / (n : ℝ)) ^ (-(n : ℝ)) := by
    rw [brussValue_eq_div_prod_one_add (fun j ↦ (hp_lt j).ne) 1]
    have hprod : (∏ j : Fin n, if 1 ≤ j.1 + 1 then 1 + brussOdds p j else 1) =
        (1 + a / (n : ℝ)) ^ n := by
      calc
        (∏ j : Fin n, if 1 ≤ j.1 + 1 then 1 + brussOdds p j else 1)
          = ∏ _j : Fin n, (1 + a / (n : ℝ)) :=
              Finset.prod_congr rfl fun j _ ↦ by
                simp only [show 1 ≤ j.1 + 1 from Nat.succ_pos j.1, ↓reduceIte, hodds j]
        _ = (1 + a / (n : ℝ)) ^ n := by simp
    have hbase : 0 ≤ 1 + a / (n : ℝ) := by positivity
    rw [hR1, hprod, Real.rpow_neg hbase, Real.rpow_natCast, div_eq_mul_inv]
  exact ⟨hthr, hR1, hval⟩

/-- Explicit realization of equality on `brussBernoulliMeasure` (`Fin n → Bool`) for any `n ≥ 1`
and `a ∈ Set.Ico 0 1` in the `R_1 < 1` regime. -/
theorem exists_bruss_case1_equality_realization {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ico 0 1) :
    let p : Fin n → ℝ := fun _ ↦ a / ((n : ℝ) + a)
    ∃ hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1,
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp = p j) ∧
      brussThreshold (brussOdds p) = 1 ∧
      oddsTailSum (brussOdds p) 1 = a ∧
      (brussBernoulliMeasure p hp).real
          (brussWinEvent brussBernoulliInd
            (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) =
        a * (1 + a / (n : ℝ)) ^ (-(n : ℝ)) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) + a := by linarith [ha.1]
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_lt : ∀ j, p j < 1 := fun _ ↦ by
    dsimp [p]
    rw [div_lt_one hden_pos]
    linarith [ha.2]
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦
    ⟨div_nonneg ha.1 hden_pos.le, (hp_lt j).le⟩
  obtain ⟨hthr, hR1, hval⟩ := brussValue_eq_case1_of_const hn ha.1 ha.2 (fun _ ↦ rfl)
  refine ⟨hp, integral_brussBernoulliInd_eq p hp, hthr, hR1, ?_⟩
  rw [hthr, brussBernoulli_win_eq_value p hp hp_lt hn, hval]

end Case1

/-! ### Case 2: `1 ≤ R_s ≤ 1 + 1 / (n - s)` -/

section Case2

/-- One-variable monotonicity inequality underlying the `1 ≤ R_s ≤ 1 + 1 / (n - s)` lower bound:
for `m : ℕ` and `x ≥ 1` satisfying `0 < m → x ≤ 1 + 1 / m`, the map
`t ↦ t * (1 + t / (m + 1)) ^ (-(m + 1))` takes at `x` a value at least its value at `1`. -/
theorem rpow_neg_succ_le_mul_rpow_neg_succ {m : ℕ} {x : ℝ} (hx1 : 1 ≤ x)
    (hxm : 0 < m → x ≤ 1 + 1 / (m : ℝ)) :
    (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (-((m + 1 : ℕ) : ℝ)) ≤
      x * (1 + x / ((m + 1 : ℕ) : ℝ)) ^ (-((m + 1 : ℕ) : ℝ)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt
  · simp
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := by positivity
  let g : ℝ → ℝ := fun t ↦ Real.log t - M * Real.log (1 + t / M)
  have hg_cont : ContinuousOn g (Set.Icc 1 x) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have harg_pos : 0 < 1 + t / M := by positivity
    exact (Real.continuousAt_log ht_pos.ne').continuousWithinAt.sub
      (continuousWithinAt_const.mul
        ((Real.continuousAt_log harg_pos.ne').comp_continuousWithinAt
          (f := fun u : ℝ ↦ 1 + u / M)
          (continuousWithinAt_const.add (continuousWithinAt_id.div_const M))))
  have hg_deriv : ∀ t ∈ interior (Set.Icc 1 x),
      HasDerivWithinAt g ((M - (m : ℝ) * t) / (t * (M + t))) (interior (Set.Icc 1 x)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have harg_pos : 0 < 1 + t / M := by positivity
    have hMt_pos : 0 < M + t := by positivity
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u / M) (0 + 1 / M) t :=
      (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const M)
    have hlog2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / M)) (1 / (M + t)) t := by
      refine ((Real.hasDerivAt_log harg_pos.ne').comp t hlin).congr_deriv ?_
      field_simp [hM_pos.ne', hMt_pos.ne']
      ring
    have hder : HasDerivAt g ((M - (m : ℝ) * t) / (t * (M + t))) t := by
      refine ((Real.hasDerivAt_log ht_pos.ne').sub (hlog2.const_mul M)).congr_deriv ?_
      have hM_cast : M = (m : ℝ) + 1 := by simp [M]
      field_simp [ht_pos.ne', hMt_pos.ne']
      rw [hM_cast]
      ring
    exact hder.hasDerivWithinAt
  have hg_nonneg : ∀ t ∈ interior (Set.Icc 1 x), 0 ≤ (M - (m : ℝ) * t) / (t * (M + t)) := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hMt_pos : 0 < M + t := by positivity
    refine div_nonneg ?_ (mul_pos ht_pos hMt_pos).le
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [M]
    · have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hle : (m : ℝ) * t ≤ (m : ℝ) * (1 + 1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (ht.2.le.trans (hxm hm_pos)) hm_real.le
      have hmul : (m : ℝ) * (1 + 1 / (m : ℝ)) = M := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        field_simp [hm_real.ne']
      linarith
  have hmono : MonotoneOn g (Set.Icc 1 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x) hg_cont hg_deriv hg_nonneg
  have hg_le : g 1 ≤ g x := hmono (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1) hx1
  have hexp_eq : ∀ t : ℝ, 0 < t → Real.exp (g t) = t * (1 + t / M) ^ (-M) := fun t ht ↦ by
    have harg_pos : 0 < 1 + t / M := by positivity
    rw [show g t = Real.log t + (-M) * Real.log (1 + t / M) by dsimp [g]; ring,
      Real.exp_add, Real.exp_log ht, mul_comm (-M), Real.rpow_def_of_pos harg_pos]
  calc
    (1 + 1 / M) ^ (-M) = 1 * (1 + 1 / M) ^ (-M) := (one_mul _).symm
    _ = Real.exp (g 1) := (hexp_eq 1 zero_lt_one).symm
    _ ≤ Real.exp (g x) := Real.exp_le_exp.mpr hg_le
    _ = x * (1 + x / M) ^ (-M) := hexp_eq x (zero_lt_one.trans hx_gt)

/-- Lower bound for `brussValue` in the intermediate regime `1 ≤ R_s ≤ 1 + 1 / (n - s)` (with
the upper condition guarded by `s < n` so `s = n` is covered uniformly). -/
theorem brussValue_ge_case2 {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)))
    (hRu : brussThreshold (brussOdds p) < n →
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) ≤
        1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) :
    (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ≤
      brussValue p (brussThreshold (brussOdds p)) := by
  let s := brussThreshold (brussOdds p)
  have hs1 : 1 ≤ s := one_le_brussThreshold _
  have hsn : s ≤ n := brussThreshold_le _ hn
  have hxm : 0 < n - s → oddsTailSum (brussOdds p) s ≤ 1 + 1 / ((n - s : ℕ) : ℝ) :=
    fun hm ↦ hRu (by omega)
  have hcore := rpow_neg_succ_le_mul_rpow_neg_succ hR1 hxm
  have htail := brussValue_ge_tail_mean_bound hs1 hsn hp0 hp1
  exact hcore.trans htail

/-- Probability-space lower bound on the optimal winning probability in the regime
`1 ≤ R_s ≤ 1 + 1 / (n - s)` (and `s = n`). -/
theorem measureReal_brussWinEvent_ge_case2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
      (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))
    (hRu : brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) < n →
      oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) ≤
        1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) : ℕ) : ℝ)) :
    (1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ≤
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_ge_case2 hn (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hR1 hRu

/-- Equality characterization in the `1 ≤ R_s ≤ 1 + 1 / (n - s)` regime: if `1 ≤ s ≤ n` and
`p j = 1 / (n - s + 2)` for every `j` with `s ≤ j.1 + 1`, then `brussThreshold (brussOdds p) = s`,
`oddsTailSum (brussOdds p) s = 1`, and `brussValue p s = (1 + 1 / (n - s + 1)) ^ (-(n - s + 1))`. -/
theorem brussValue_eq_case2_of_tail_eq {n s : ℕ} {p : Fin n → ℝ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) (hp : ∀ j, 0 ≤ p j ∧ p j < 1)
    (htail : ∀ j : Fin n, s ≤ j.1 + 1 → p j = 1 / ((n - s + 2 : ℕ) : ℝ)) :
    brussThreshold (brussOdds p) = s ∧
      oddsTailSum (brussOdds p) s = 1 ∧
      brussValue p s =
        (1 + 1 / ((n - s + 1 : ℕ) : ℝ)) ^ (-((n - s + 1 : ℕ) : ℝ)) := by
  let m : ℕ := n - s + 1
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm1_real : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2 : n - s + 2 = m + 1 := by omega
  have hodds : ∀ j : Fin n, s ≤ j.1 + 1 → brussOdds p j = 1 / (m : ℝ) := fun j hj ↦ by
    rw [brussOdds_apply, htail j hj, hm2]
    have hsub : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hm1_real.ne']
      ring
    rw [hsub, div_div_div_cancel_right₀ hm1_real.ne']
  let S := Finset.univ.filter (fun j : Fin n ↦ s ≤ j.1 + 1)
  have hS_card : S.card = m := card_tailFilter hs1 hsn
  have hRs : oddsTailSum (brussOdds p) s = 1 := by
    rw [oddsTailSum_eq_sum_filter]
    calc
      ∑ j ∈ S, brussOdds p j = ∑ _j ∈ S, (1 / (m : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ hodds j (Finset.mem_filter.mp hj).2
      _ = (S.card : ℝ) * (1 / (m : ℝ)) := by simp
      _ = 1 := by rw [hS_card]; exact mul_one_div_cancel hm_real.ne'
  have hRs_succ : oddsTailSum (brussOdds p) (s + 1) < 1 := by
    have hsplit := oddsTailSum_eq_add_succ (brussOdds p) hs1 hsn
    have hfirst : brussOdds p ⟨s - 1, by omega⟩ = 1 / (m : ℝ) :=
      hodds ⟨s - 1, by omega⟩ (by dsimp; omega)
    have hfirst_pos : 0 < brussOdds p ⟨s - 1, by omega⟩ := by
      rw [hfirst]; positivity
    linarith
  have hr_nonneg : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp j).1 (hp j).2.le
  have hthr : brussThreshold (brussOdds p) = s :=
    (brussThreshold_eq_iff hr_nonneg hs1 hsn).mpr (Or.inr ⟨hRs.ge, hRs_succ⟩)
  have hval : brussValue p s = (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) := by
    rw [brussValue_eq_div_prod_one_add (fun j ↦ (hp j).2.ne) s, prod_one_add_tail_eq_prod_filter]
    have hprod : (∏ j ∈ S, (1 + brussOdds p j)) = (1 + 1 / (m : ℝ)) ^ m := by
      calc
        ∏ j ∈ S, (1 + brussOdds p j) = ∏ _j ∈ S, (1 + 1 / (m : ℝ)) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hodds j (Finset.mem_filter.mp hj).2]
        _ = (1 + 1 / (m : ℝ)) ^ S.card := Finset.prod_const _
        _ = (1 + 1 / (m : ℝ)) ^ m := by rw [hS_card]
    have hbase : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
    rw [hRs, hprod, Real.rpow_neg hbase, Real.rpow_natCast, one_div]
  exact ⟨hthr, hRs, hval⟩

/-- Explicit realization of equality on `brussBernoulliMeasure` (`Fin n → Bool`) for any
`1 ≤ s ≤ n` in the `1 ≤ R_s ≤ 1 + 1 / (n - s)` regime. -/
theorem exists_bruss_case2_equality_realization {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    let p : Fin n → ℝ := fun _ ↦ 1 / ((n - s + 2 : ℕ) : ℝ)
    ∃ hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1,
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp = p j) ∧
      brussThreshold (brussOdds p) = s ∧
      oddsTailSum (brussOdds p) s = 1 ∧
      (brussBernoulliMeasure p hp).real
          (brussWinEvent brussBernoulliInd
            (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) =
        (1 + 1 / ((n - s + 1 : ℕ) : ℝ)) ^ (-((n - s + 1 : ℕ) : ℝ)) := by
  intro p
  have h2_le : (2 : ℝ) ≤ ((n - s + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ n - s + 2)
  have hp_lt : ∀ j, p j < 1 := fun _ ↦ by
    dsimp [p]
    rw [div_lt_one (by linarith)]
    linarith
  have hp01 : ∀ j, 0 ≤ p j ∧ p j < 1 := fun j ↦ ⟨by dsimp [p]; positivity, hp_lt j⟩
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨(hp01 j).1, (hp01 j).2.le⟩
  obtain ⟨hthr, hRs, hval⟩ := brussValue_eq_case2_of_tail_eq hs1 hsn hp01 (fun _ _ ↦ rfl)
  refine ⟨hp, integral_brussBernoulliInd_eq p hp, hthr, hRs, ?_⟩
  rw [hthr, brussBernoulli_win_eq_value p hp hp_lt hsn, hval]

end Case2

end Papers.arxiv_2511_21370
