module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad Benomar, Vianney Perchet, "On
   Tradeoffs in Learning-Augmented Algorithms", arXiv:2501.12770,
   https://arxiv.org/abs/2501.12770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2501_12770.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Algorithm for One-Max Search

Formalization of Section 3 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770`, `main.tex:353-736`).

## Main definitions

* `Papers.arxiv_2501_12770.listMax`: maximum price `p* = max_{i ∈ [n]} p_i` of a price sequence.
* `Papers.arxiv_2501_12770.selectFirstGe`: threshold policy selecting the first price at least
  `τ`, or the last price if all prices lie strictly below `τ`.
* `Papers.arxiv_2501_12770.omRob`, `Papers.arxiv_2501_12770.omCon`: unique positive solution
  `(c(λ), r(λ))` of `1 / c = θ * r` and `1 / c = λ / r + (1 - λ)` (`\eqref{eq:con-rob-relation-OM}`,
  `main.tex:378-380`).
* `Papers.arxiv_2501_12770.omThreshold`, `Papers.arxiv_2501_12770.omAlg`: Pareto-optimal
  deterministic algorithm `A^{OM}_λ` (`main.tex:382-392`).
* `Papers.arxiv_2501_12770.omRandThreshold`, `Papers.arxiv_2501_12770.omRandAlg`: randomized
  threshold algorithm `A^{OM}_{λ, ρ}` (`main.tex:554-563`).

## Main results

* `Papers.arxiv_2501_12770.omCon_omRob_unique`: uniqueness of `(c(λ), r(λ))`.
* `Papers.arxiv_2501_12770.omAlg_smooth_case1`: Lemma 3.1.
* `Papers.arxiv_2501_12770.omAlg_smooth_case2`: Lemma 3.2.
* `Papers.arxiv_2501_12770.omAlg_brittle`: Proposition 3.3.
* `Papers.arxiv_2501_12770.omRandAlg_consistency_smoothness`: Lemma 3.5.
* `Papers.arxiv_2501_12770.omRandAlg_robustness`: Lemma 3.6.
* `Papers.arxiv_2501_12770.smoothOneMaxSearch_theorem`: Theorem 3.4.
* `Papers.arxiv_2501_12770.smoothOneMaxSearch_nonvacuous`: non-degenerate joint-hypothesis
  witness.
-/

public section

namespace Papers.arxiv_2501_12770

open MeasureTheory

/-- Maximum price `p* = max_{i ∈ [n]} p_i` of a list of prices (returns `0` on the empty list). -/
noncomputable def listMax : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: bs => max a (listMax (b :: bs))

/-- Operational threshold policy for One-Max Search (`main.tex:382-392`): selects the first price
`≥ τ` in the sequence, or the final price `p_n` if every price is `< τ`. -/
noncomputable def selectFirstGe (τ : ℝ) : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: bs => if τ ≤ a then a else selectFirstGe τ (b :: bs)

/-- Admissible One-Max Search price sequence in `[1, θ]`: nonempty list with every entry in
`[1, θ]` (`main.tex:368-369`). -/
def IsValidPriceSeq (θ : ℝ) (p : List ℝ) : Prop :=
  p ≠ [] ∧ ∀ a ∈ p, a ∈ Set.Icc (1 : ℝ) θ

/-- Robustness `r(λ)` of the Pareto-optimal One-Max Search algorithm
(`\eqref{eq:con-rob-relation-OM}`, `main.tex:378-380`), given explicitly as the unique positive
root of `θ r^2 - (1 - λ) r - λ = 0`. -/
noncomputable def omRob (θ lmb : ℝ) : ℝ :=
  ((1 - lmb) + Real.sqrt ((1 - lmb) ^ 2 + 4 * θ * lmb)) / (2 * θ)

/-- Consistency `c(λ)` of the Pareto-optimal One-Max Search algorithm
(`\eqref{eq:con-rob-relation-OM}`, `main.tex:378-380`), satisfying `1 / c(λ) = θ * r(λ)`. -/
noncomputable def omCon (θ lmb : ℝ) : ℝ :=
  1 / (θ * omRob θ lmb)

/-- Acceptance threshold `Φ(λ, y)` of the Pareto-optimal One-Max Search algorithm `A^{OM}_λ`
(`main.tex:384-390`). -/
noncomputable def omThreshold (θ lmb y : ℝ) : ℝ :=
  if y < 1 / omCon θ lmb then
    1 / omCon θ lmb
  else if y < 1 / omRob θ lmb then
    lmb / omRob θ lmb + (1 - lmb) * omCon θ lmb * y
  else
    1 / omRob θ lmb

/-- Payoff of the Pareto-optimal deterministic One-Max Search algorithm `A^{OM}_λ(p, y)`
(`main.tex:382-392`). -/
noncomputable def omAlg (θ lmb : ℝ) (p : List ℝ) (y : ℝ) : ℝ :=
  selectFirstGe (omThreshold θ lmb y) p

/-- Randomized acceptance threshold `Φ̃(λ, ρ, y)` evaluated at realization `u` of `U ~ U[0, 1]`
(`main.tex:556-562`). -/
noncomputable def omRandThreshold (θ lmb rho y u : ℝ) : ℝ :=
  if y < 1 / omRob θ lmb then
    omThreshold θ lmb y
  else
    Real.exp (-rho * u) / omRob θ lmb

/-- Payoff of the randomized One-Max Search algorithm `A^{OM}_{λ, ρ}(p, y)` at realization `u`
of `U ~ U[0, 1]` (`main.tex:554-563`). -/
noncomputable def omRandAlg (θ lmb rho : ℝ) (p : List ℝ) (y u : ℝ) : ℝ :=
  selectFirstGe (omRandThreshold θ lmb rho y u) p

private lemma listMax_mem {p : List ℝ} (hp : p ≠ []) : listMax p ∈ p := by
  match p with
  | [] => exact (hp rfl).elim
  | [a] => simp [listMax]
  | a :: b :: bs =>
    simp only [listMax]
    rcases le_total a (listMax (b :: bs)) with h | h
    · rw [max_eq_right h]
      exact List.mem_cons_of_mem a (listMax_mem (List.cons_ne_nil b bs))
    · rw [max_eq_left h]
      exact List.mem_cons_self

private lemma le_listMax {p : List ℝ} {a : ℝ} (ha : a ∈ p) : a ≤ listMax p := by
  match p with
  | [] => cases ha
  | [x] =>
    simp only [List.mem_singleton] at ha
    subst ha
    simp [listMax]
  | x :: y :: ys =>
    simp only [listMax]
    rcases List.mem_cons.1 ha with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (le_listMax hrest) (le_max_right _ _)

private lemma selectFirstGe_mem (τ : ℝ) {p : List ℝ} (hp : p ≠ []) :
    selectFirstGe τ p ∈ p := by
  match p with
  | [] => exact (hp rfl).elim
  | [a] => simp [selectFirstGe]
  | a :: b :: bs =>
    simp only [selectFirstGe]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (selectFirstGe_mem τ (List.cons_ne_nil b bs))

private lemma le_selectFirstGe_of_le_listMax {τ : ℝ} {p : List ℝ} (hp : p ≠ [])
    (hτ : τ ≤ listMax p) : τ ≤ selectFirstGe τ p := by
  match p with
  | [] => exact (hp rfl).elim
  | [a] =>
    simpa [selectFirstGe, listMax] using hτ
  | a :: b :: bs =>
    simp only [selectFirstGe]
    split_ifs with h
    · exact h
    · push Not at h
      simp only [listMax] at hτ
      have hrest : τ ≤ listMax (b :: bs) := by
        rcases le_max_iff.1 hτ with ha | hb
        · exact (not_lt.2 ha h).elim
        · exact hb
      exact le_selectFirstGe_of_le_listMax (List.cons_ne_nil b bs) hrest

private lemma measurable_selectFirstGe (p : List ℝ) :
    Measurable (fun τ : ℝ ↦ selectFirstGe τ p) := by
  match p with
  | [] => exact measurable_const
  | [a] => exact measurable_const
  | a :: b :: bs =>
    have hrest := measurable_selectFirstGe (b :: bs)
    change Measurable (fun τ : ℝ ↦ if τ ≤ a then a else selectFirstGe τ (b :: bs))
    exact Measurable.ite (measurableSet_Iic (a := a)) measurable_const hrest

private lemma listMax_mem_Icc {θ : ℝ} {p : List ℝ} (hp : IsValidPriceSeq θ p) :
    listMax p ∈ Set.Icc (1 : ℝ) θ :=
  hp.2 _ (listMax_mem hp.1)

private lemma selectFirstGe_mem_Icc (τ : ℝ) {θ : ℝ} {p : List ℝ} (hp : IsValidPriceSeq θ p) :
    selectFirstGe τ p ∈ Set.Icc (1 : ℝ) θ :=
  hp.2 _ (selectFirstGe_mem τ hp.1)

/-- Positivity of `r(λ)` for `θ > 1` and `λ ∈ [0, 1]`. -/
theorem omRob_pos {θ lmb : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    0 < omRob θ lmb := by
  unfold omRob
  have hdisc : 0 < (1 - lmb) ^ 2 + 4 * θ * lmb := by
    rcases hlmb0.eq_or_lt with rfl | hpos
    · norm_num
    · nlinarith [sq_nonneg (1 - lmb)]
  have hsqrt : 0 < Real.sqrt ((1 - lmb) ^ 2 + 4 * θ * lmb) := Real.sqrt_pos.2 hdisc
  have hnum : 0 < (1 - lmb) + Real.sqrt ((1 - lmb) ^ 2 + 4 * θ * lmb) := by linarith
  exact div_pos hnum (by linarith)

/-- `r(λ)` satisfies the quadratic equation `θ r^2 - (1 - λ) r - λ = 0`. -/
theorem omRob_quad {θ lmb : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) :
    θ * omRob θ lmb ^ 2 - (1 - lmb) * omRob θ lmb - lmb = 0 := by
  unfold omRob
  set D : ℝ := (1 - lmb) ^ 2 + 4 * θ * lmb
  have hdisc : 0 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg (1 - lmb)]
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  have hθne : θ ≠ 0 := by linarith
  have hD : D = (1 - lmb) ^ 2 + 4 * θ * lmb := rfl
  field_simp [hθne]
  nlinarith

/-- `(c(λ), r(λ))` satisfies the defining system `\eqref{eq:con-rob-relation-OM}`
(`main.tex:378-380`): `1 / c(λ) = θ * r(λ)` and `1 / c(λ) = λ / r(λ) + (1 - λ)`. -/
theorem omCon_omRob_eq {θ lmb : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    1 / omCon θ lmb = θ * omRob θ lmb ∧
    1 / omCon θ lmb = lmb / omRob θ lmb + (1 - lmb) := by
  have hr : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hθ0 : 0 < θ := by linarith
  have h1 : 1 / omCon θ lmb = θ * omRob θ lmb := by
    unfold omCon
    rw [one_div_one_div]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hq := omRob_quad hθ hlmb0
  field_simp [hr.ne']
  linarith

/-- Uniqueness of the positive solution `(c(λ), r(λ))` to `\eqref{eq:con-rob-relation-OM}`
(`main.tex:376-381`). -/
theorem omCon_omRob_unique {θ lmb c r : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1)
    (hr : 0 < r) (h1 : 1 / c = θ * r) (h2 : 1 / c = lmb / r + (1 - lmb)) :
    c = omCon θ lmb ∧ r = omRob θ lmb := by
  have hquad : θ * r ^ 2 - (1 - lmb) * r - lmb = 0 := by
    have heq : θ * r = lmb / r + (1 - lmb) := h1.symm.trans h2
    have hmul := congrArg (· * r) heq
    field_simp [hr.ne'] at hmul
    linarith
  set D : ℝ := (1 - lmb) ^ 2 + 4 * θ * lmb
  have hdisc : 0 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg (1 - lmb)]
  have hsq : (2 * θ * r - (1 - lmb)) ^ 2 = Real.sqrt D ^ 2 := by
    rw [Real.sq_sqrt hdisc]
    dsimp only [D]
    nlinarith
  have hpm : 2 * θ * r - (1 - lmb) = Real.sqrt D ∨ 2 * θ * r - (1 - lmb) = -Real.sqrt D :=
    sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  have hr_eq : r = omRob θ lmb := by
    rcases hpm with hpos | hneg
    · unfold omRob
      change r = ((1 - lmb) + Real.sqrt D) / (2 * θ)
      have hθne : θ ≠ 0 := by linarith
      field_simp [hθne]
      linarith
    · exfalso
      have hge : 1 - lmb ≤ Real.sqrt D := by
        calc 1 - lmb = Real.sqrt ((1 - lmb) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt (by dsimp only [D]; nlinarith)
      nlinarith
  refine ⟨?_, hr_eq⟩
  unfold omCon
  rw [← hr_eq, ← h1, one_div_one_div]

/-- Ordering bounds for `r(λ)` and `c(λ)`: `1 / θ ≤ r(λ) ≤ 1 / √θ ≤ c(λ) ≤ 1`, and
`1 ≤ 1 / c(λ) ≤ 1 / r(λ) ≤ θ`. -/
theorem omRob_omCon_bounds {θ lmb : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    1 / θ ≤ omRob θ lmb ∧ omRob θ lmb ≤ 1 / Real.sqrt θ ∧
    omRob θ lmb ≤ omCon θ lmb ∧ omCon θ lmb ≤ 1 ∧
    0 < omCon θ lmb ∧
    1 ≤ 1 / omCon θ lmb ∧ 1 / omCon θ lmb ≤ 1 / omRob θ lmb ∧ 1 / omRob θ lmb ≤ θ := by
  have hθ0 : 0 < θ := by linarith
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hq := omRob_quad hθ hlmb0
  have h1_θ : 1 / θ ≤ omRob θ lmb := by
    by_contra hlt
    push Not at hlt
    have hθr : θ * omRob θ lmb < 1 := by rwa [lt_div_iff₀ hθ0, mul_comm] at hlt
    have : θ * omRob θ lmb ^ 2 - (1 - lmb) * omRob θ lmb - lmb < 0 := by
      have h1 : θ * omRob θ lmb ^ 2 < omRob θ lmb := by nlinarith
      have h2 : lmb * omRob θ lmb ≤ lmb := by nlinarith [show omRob θ lmb < 1 by nlinarith]
      nlinarith
    linarith
  have hr_le_inv_sqrt : omRob θ lmb ≤ 1 / Real.sqrt θ := by
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
    have hsqrt_gt1 : 1 < Real.sqrt θ := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt θ := Real.sqrt_lt_sqrt zero_le_one hθ
    rw [le_div_iff₀ hsqrt_pos]
    by_contra hgt
    push Not at hgt
    have hsq : 1 < θ * omRob θ lmb ^ 2 := by
      have : 1 < (omRob θ lmb * Real.sqrt θ) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hθ0.le] at this
      linarith
    have hpos_quad : 0 < θ * omRob θ lmb ^ 2 - (1 - lmb) * omRob θ lmb - lmb := by
      rcases le_or_gt (omRob θ lmb) 1 with hle1 | hgt1
      · have : θ * omRob θ lmb ^ 2 - (1 - lmb) * omRob θ lmb - lmb =
            (θ * omRob θ lmb ^ 2 - 1) + (1 - lmb) * (1 - omRob θ lmb) := by ring
        nlinarith
      · have : θ * omRob θ lmb ^ 2 - (1 - lmb) * omRob θ lmb - lmb =
            (θ * omRob θ lmb - 1) * omRob θ lmb + lmb * (omRob θ lmb - 1) := by ring
        nlinarith
    linarith
  have hθr_ge1 : 1 ≤ θ * omRob θ lmb := by
    have := (div_le_iff₀ hθ0).1 h1_θ
    linarith
  have hc_pos : 0 < omCon θ lmb := by
    unfold omCon
    exact div_pos one_pos (mul_pos hθ0 hr_pos)
  have hc_le1 : omCon θ lmb ≤ 1 := by
    unfold omCon
    exact (div_le_one (mul_pos hθ0 hr_pos)).2 hθr_ge1
  have hr_le_c : omRob θ lmb ≤ omCon θ lmb := by
    unfold omCon
    rw [le_div_iff₀ (mul_pos hθ0 hr_pos)]
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
    have h := (le_div_iff₀ hsqrt_pos).1 hr_le_inv_sqrt
    have hnn : 0 ≤ omRob θ lmb * Real.sqrt θ := mul_nonneg hr_pos.le hsqrt_pos.le
    have hsq : (omRob θ lmb * Real.sqrt θ) ^ 2 ≤ 1 := by nlinarith
    rw [mul_pow, Real.sq_sqrt hθ0.le] at hsq
    linarith
  have hinv_c_ge1 : 1 ≤ 1 / omCon θ lmb := (one_le_div hc_pos).2 hc_le1
  have hinv_c_le_r : 1 / omCon θ lmb ≤ 1 / omRob θ lmb :=
    one_div_le_one_div_of_le hr_pos hr_le_c
  have hinv_r_le_θ : 1 / omRob θ lmb ≤ θ := by
    rw [div_le_iff₀ hr_pos]
    linarith
  exact ⟨h1_θ, hr_le_inv_sqrt, hr_le_c, hc_le1, hc_pos, hinv_c_ge1, hinv_c_le_r, hinv_r_le_θ⟩

private lemma omThreshold_mem_Icc {θ lmb y : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    omThreshold θ lmb y ∈ Set.Icc (1 / omCon θ lmb) (1 / omRob θ lmb) := by
  obtain ⟨_, _, hr_le_c, hc_le1, hc_pos, hinv_c_ge1, hinv_c_le_r, _⟩ :=
    omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hsys := (omCon_omRob_eq hθ hlmb0 hlmb1).2
  unfold omThreshold
  split_ifs with h1 h2
  · exact ⟨le_rfl, hinv_c_le_r⟩
  · push Not at h1
    constructor
    · have heq : lmb / omRob θ lmb + (1 - lmb) * omCon θ lmb * y =
          1 / omCon θ lmb + (1 - lmb) * omCon θ lmb * (y - 1 / omCon θ lmb) := by
        have hcne : omCon θ lmb ≠ 0 := hc_pos.ne'
        have hmul : (1 - lmb) * omCon θ lmb * (1 / omCon θ lmb) = 1 - lmb := by
          field_simp [hcne]
        linarith
      rw [heq]
      have : 0 ≤ (1 - lmb) * omCon θ lmb * (y - 1 / omCon θ lmb) :=
        mul_nonneg (mul_nonneg (by linarith) hc_pos.le) (by linarith)
      linarith
    · have hmul : (1 - lmb) * omCon θ lmb * y ≤ (1 - lmb) * omCon θ lmb * (1 / omRob θ lmb) :=
        mul_le_mul_of_nonneg_left h2.le (mul_nonneg (by linarith) hc_pos.le)
      have hle : lmb / omRob θ lmb + (1 - lmb) * omCon θ lmb * (1 / omRob θ lmb) ≤
          1 / omRob θ lmb := by
        have : lmb / omRob θ lmb + (1 - lmb) * omCon θ lmb * (1 / omRob θ lmb) =
            (lmb + (1 - lmb) * omCon θ lmb) / omRob θ lmb := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
      linarith
  · exact ⟨hinv_c_le_r, le_rfl⟩

/-- Robustness of `A^{OM}_λ` (`main.tex:376`, Sun et al. 2021): for every valid price sequence
`p` in `[1, θ]` and any prediction `y : ℝ`, `A^{OM}_λ(p, y) / p* ≥ r(λ)`. -/
theorem omAlg_robustness {θ lmb y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1)
    (hp : IsValidPriceSeq θ p) :
    omRob θ lmb ≤ omAlg θ lmb p y / listMax p := by
  obtain ⟨_, _, _, _, hc_pos, _, _, _⟩ := omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hθr : 1 / omCon θ lmb = θ * omRob θ lmb := (omCon_omRob_eq hθ hlmb0 hlmb1).1
  obtain ⟨hτ_lo, hτ_hi⟩ := omThreshold_mem_Icc (y := y) hθ hlmb0 hlmb1
  rw [le_div_iff₀ hpmax_pos]
  by_cases hcmp : omThreshold θ lmb y ≤ listMax p
  · have hsel : omThreshold θ lmb y ≤ omAlg θ lmb p y :=
      le_selectFirstGe_of_le_listMax hp.1 hcmp
    have h1 : omRob θ lmb * listMax p ≤ 1 / omCon θ lmb := by
      rw [hθr]; nlinarith [hpmax.2]
    linarith
  · push Not at hcmp
    have hsel1 : 1 ≤ omAlg θ lmb p y := (selectFirstGe_mem_Icc _ hp).1
    have hlt : listMax p ≤ 1 / omRob θ lmb := le_trans hcmp.le hτ_hi
    have h1 : omRob θ lmb * listMax p ≤ 1 := by
      have := (le_div_iff₀ hr_pos).1 hlt
      linarith
    linarith

/-- Consistency of `A^{OM}_λ` (`main.tex:376`, Sun et al. 2021): when the prediction is exact
(`y = p*`), `A^{OM}_λ(p, p*) / p* ≥ c(λ)`. -/
theorem omAlg_consistency {θ lmb : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1)
    (hp : IsValidPriceSeq θ p) :
    omCon θ lmb ≤ omAlg θ lmb p (listMax p) / listMax p := by
  obtain ⟨_, _, hr_le_c, hc_le1, hc_pos, _, _, _⟩ := omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hsys := omCon_omRob_eq hθ hlmb0 hlmb1
  rw [le_div_iff₀ hpmax_pos]
  unfold omAlg omThreshold
  split_ifs with h1 h2
  · have hsel1 : 1 ≤ selectFirstGe (1 / omCon θ lmb) p := (selectFirstGe_mem_Icc _ hp).1
    have : omCon θ lmb * listMax p ≤ 1 := by
      have := (lt_div_iff₀ hc_pos).1 h1
      linarith
    linarith
  · push Not at h1
    set τ := lmb / omRob θ lmb + (1 - lmb) * omCon θ lmb * listMax p
    have hτ_le : τ ≤ listMax p := by
      have hτ_eq : τ = 1 / omCon θ lmb +
          (1 - lmb) * omCon θ lmb * (listMax p - 1 / omCon θ lmb) := by
        dsimp only [τ]
        have hcne : omCon θ lmb ≠ 0 := hc_pos.ne'
        have hmul : (1 - lmb) * omCon θ lmb * (1 / omCon θ lmb) = 1 - lmb := by
          field_simp [hcne]
        linarith [hsys.2]
      rw [hτ_eq]
      have : (1 - lmb) * omCon θ lmb ≤ 1 := by nlinarith
      nlinarith
    have hsel : τ ≤ selectFirstGe τ p := le_selectFirstGe_of_le_listMax hp.1 hτ_le
    have hbound : omCon θ lmb * listMax p ≤ τ := by
      dsimp only [τ]
      have h1' : omCon θ lmb * listMax p ≤ 1 / omRob θ lmb := by
        have hmul : omCon θ lmb * θ = 1 / omRob θ lmb := by
          have := hsys.1
          field_simp [hc_pos.ne', hr_pos.ne'] at this ⊢
          linarith
        nlinarith [hpmax.2]
      have h2' : lmb * (omCon θ lmb * listMax p) ≤ lmb / omRob θ lmb := by
        have := mul_le_mul_of_nonneg_left h1' hlmb0
        rwa [mul_one_div] at this
      nlinarith
    linarith
  · push Not at h2
    have hsel : 1 / omRob θ lmb ≤ selectFirstGe (1 / omRob θ lmb) p :=
      le_selectFirstGe_of_le_listMax hp.1 h2
    have hmul : omCon θ lmb * θ = 1 / omRob θ lmb := by
      have := hsys.1
      field_simp [hc_pos.ne', hr_pos.ne'] at this ⊢
      linarith
    nlinarith [hpmax.2]

/-- Lemma 3.1 (`\label{lem:OM-case1-smooth}`, `main.tex:401-407`): if `y ∈ [1, 1 / c(λ))`, then
`A^{OM}_λ(p, y) / p* ≥ c(λ) - c(λ) * |p* - y| / p*`. -/
theorem omAlg_smooth_case1 {θ lmb y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1)
    (hp : IsValidPriceSeq θ p) (hy1 : 1 ≤ y) (hy2 : y < 1 / omCon θ lmb) :
    omCon θ lmb - omCon θ lmb * |listMax p - y| / listMax p ≤
      omAlg θ lmb p y / listMax p := by
  obtain ⟨_, _, _, hc_le1, hc_pos, _, _, _⟩ := omRob_omCon_bounds hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hthresh : omThreshold θ lmb y = 1 / omCon θ lmb := by
    unfold omThreshold
    exact ite_eq_left hy2
  unfold omAlg
  rw [hthresh]
  by_cases hcmp : listMax p < 1 / omCon θ lmb
  · have hsel1 : 1 ≤ selectFirstGe (1 / omCon θ lmb) p := (selectFirstGe_mem_Icc _ hp).1
    have h1 : omCon θ lmb ≤ 1 / listMax p := by
      rw [le_div_iff₀ hpmax_pos]
      have := (lt_div_iff₀ hc_pos).1 hcmp
      linarith
    have h2 : 1 / listMax p ≤ selectFirstGe (1 / omCon θ lmb) p / listMax p :=
      div_le_div_of_nonneg_right hsel1 hpmax_pos.le
    have h3 : 0 ≤ omCon θ lmb * |listMax p - y| / listMax p := by positivity
    linarith
  · push Not at hcmp
    have hsel : 1 / omCon θ lmb ≤ selectFirstGe (1 / omCon θ lmb) p :=
      le_selectFirstGe_of_le_listMax hp.1 hcmp
    have h1 : y / listMax p ≤ selectFirstGe (1 / omCon θ lmb) p / listMax p :=
      div_le_div_of_nonneg_right (le_trans hy2.le hsel) hpmax_pos.le
    have hη : |listMax p - y| = listMax p - y := abs_of_nonneg (by linarith)
    have h2 : omCon θ lmb - omCon θ lmb * |listMax p - y| / listMax p =
        omCon θ lmb * (y / listMax p) := by
      rw [hη]
      field_simp [hpmax_pos.ne']
      ring
    rw [h2]
    have hy_div_nn : 0 ≤ y / listMax p := by positivity
    nlinarith

/-- Lemma 3.2 (`\label{lem:OM-case2-smooth}`, `main.tex:432-438`): for `λ ∈ (0, 1]` and
`y ∈ [1 / c(λ), 1 / r(λ))`,
`A^{OM}_λ(p, y) / p* ≥ c(λ) - (1 - λ) * max(1, c(λ) / λ) * (c(λ) * |p* - y| / p*)`. -/
theorem omAlg_smooth_case2 {θ lmb y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1)
    (hp : IsValidPriceSeq θ p) (hy1 : 1 / omCon θ lmb ≤ y) (hy2 : y < 1 / omRob θ lmb) :
    omCon θ lmb -
        (1 - lmb) * max 1 (omCon θ lmb / lmb) * (omCon θ lmb * |listMax p - y| / listMax p) ≤
      omAlg θ lmb p y / listMax p := by
  obtain ⟨_, _, hr_le_c, hc_le1, hc_pos, hinv_c_ge1, _, _⟩ :=
    omRob_omCon_bounds hθ hlmb0.le hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0.le hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hsys := omCon_omRob_eq hθ hlmb0.le hlmb1
  set c := omCon θ lmb
  set r := omRob θ lmb
  set τ := lmb / r + (1 - lmb) * c * y
  have hthresh : omThreshold θ lmb y = τ := by
    unfold omThreshold
    rw [ite_eq_right (not_lt.2 hy1), ite_eq_left hy2]
  unfold omAlg
  rw [hthresh]
  have hη_nn : 0 ≤ c * |listMax p - y| / listMax p := by positivity
  by_cases hcmp : τ ≤ listMax p
  · -- Case `p* ≥ τ` (`main.tex:441-452`)
    have hsel : τ ≤ selectFirstGe τ p := le_selectFirstGe_of_le_listMax hp.1 hcmp
    have h1 : lmb * c ≤ lmb / (r * listMax p) := by
      have hθ_eq : θ = 1 / (c * r) := by
        have := hsys.1
        field_simp [hc_pos.ne', hr_pos.ne'] at this ⊢
        linarith
      have hcrp : r * listMax p ≤ 1 / c := by
        have : r * listMax p ≤ r * θ := mul_le_mul_of_nonneg_left hpmax.2 hr_pos.le
        rw [hθ_eq] at this
        have hmul : r * (1 / (c * r)) = 1 / c := by field_simp [hc_pos.ne', hr_pos.ne']
        linarith
      have hinv : c ≤ 1 / (r * listMax p) := by
        rw [le_div_iff₀ (mul_pos hr_pos hpmax_pos)]
        have := (le_div_iff₀ hc_pos).1 hcrp
        linarith
      have := mul_le_mul_of_nonneg_left hinv hlmb0.le
      rwa [mul_one_div] at this
    have h2 : 1 - |listMax p - y| / listMax p ≤ y / listMax p := by
      have hpy : listMax p - y ≤ |listMax p - y| := le_abs_self _
      have := div_le_div_of_nonneg_right hpy hpmax_pos.le
      rw [sub_div, div_self hpmax_pos.ne'] at this
      linarith
    have hlb1 : c - (1 - lmb) * (c * |listMax p - y| / listMax p) ≤
        selectFirstGe τ p / listMax p := by
      have hdiv : τ / listMax p ≤ selectFirstGe τ p / listMax p :=
        div_le_div_of_nonneg_right hsel hpmax_pos.le
      have hτ_div : τ / listMax p = lmb / (r * listMax p) + (1 - lmb) * c * (y / listMax p) := by
        dsimp only [τ]; field_simp [hr_pos.ne', hpmax_pos.ne']
      have h3 : (1 - lmb) * c * (1 - |listMax p - y| / listMax p) ≤
          (1 - lmb) * c * (y / listMax p) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hc_pos.le)
      have h4 : lmb * c + (1 - lmb) * c * (1 - |listMax p - y| / listMax p) =
          c - (1 - lmb) * (c * |listMax p - y| / listMax p) := by ring
      linarith
    have hmax : (1 - lmb) * (c * |listMax p - y| / listMax p) ≤
        (1 - lmb) * max 1 (c / lmb) * (c * |listMax p - y| / listMax p) := by
      have : (1 - lmb) * 1 ≤ (1 - lmb) * max 1 (c / lmb) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      nlinarith
    linarith
  · -- Case `p* < τ` (`main.tex:453-504`)
    push Not at hcmp
    have hsel1 : 1 ≤ selectFirstGe τ p := (selectFirstGe_mem_Icc _ hp).1
    have hτ_pos : 0 < τ := lt_trans hpmax_pos hcmp
    have hτ_expr : τ = 1 / c + (1 - lmb) * c * (y - 1 / c) := by
      dsimp only [τ]
      have hmul : (1 - lmb) * c * (1 / c) = 1 - lmb := by field_simp [hc_pos.ne']
      linarith [hsys.2]
    have hy_sub_τ : y - τ = (1 - (1 - lmb) * c) * (y - 1 / c) := by
      rw [hτ_expr]; ring
    have hcoeff_eq : 1 - (1 - lmb) * c = lmb * c / r := by
      have := hsys.2
      field_simp [hc_pos.ne', hr_pos.ne'] at this ⊢
      linarith
    have hcoeff_pos : 0 < 1 - (1 - lmb) * c := by
      rw [hcoeff_eq]; positivity
    have hτ_le_y : τ ≤ y := by
      have : 0 ≤ y - τ := by
        rw [hy_sub_τ]
        exact mul_nonneg hcoeff_pos.le (by linarith)
      linarith
    have hη_eq : |listMax p - y| = y - listMax p := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hy_sub_invc : y - 1 / c ≤ |listMax p - y| / (1 - (1 - lmb) * c) := by
      rw [le_div_iff₀ hcoeff_pos, mul_comm, ← hy_sub_τ, hη_eq]
      linarith
    have hτ_ub : τ ≤ 1 / c + (1 / lmb - 1) * r * |listMax p - y| := by
      rw [hτ_expr]
      have h1 : (1 - lmb) * c * (y - 1 / c) ≤
          (1 - lmb) * c * (|listMax p - y| / (1 - (1 - lmb) * c)) :=
        mul_le_mul_of_nonneg_left hy_sub_invc (mul_nonneg (by linarith) hc_pos.le)
      have h2 : (1 - lmb) * c * (|listMax p - y| / (1 - (1 - lmb) * c)) =
          (1 / lmb - 1) * r * |listMax p - y| := by
        rw [hcoeff_eq]
        field_simp [hc_pos.ne', hr_pos.ne', hlmb0.ne']
      linarith
    set u : ℝ := (1 / lmb - 1) * r * c * |listMax p - y|
    have hu_nn : 0 ≤ u := by
      dsimp only [u]
      have h1l : 0 ≤ 1 / lmb - 1 := sub_nonneg.2 ((one_le_div hlmb0).2 hlmb1)
      exact mul_nonneg (mul_nonneg (mul_nonneg h1l hr_pos.le) hc_pos.le) (abs_nonneg _)
    have hτ_ub' : τ ≤ (1 + u) / c := by
      have : (1 + u) / c = 1 / c + (1 / lmb - 1) * r * |listMax p - y| := by
        dsimp only [u]; field_simp [hc_pos.ne']
      linarith
    have hinv_τ : c * (1 - u) ≤ 1 / τ := by
      have h1 : c / (1 + u) ≤ 1 / τ := by
        rw [div_le_div_iff₀ (by linarith) hτ_pos]
        have := (le_div_iff₀ hc_pos).1 hτ_ub'
        linarith
      have h2 : c * (1 - u) ≤ c / (1 + u) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg u]
      linarith
    have hτ_le_invr : τ ≤ 1 / r := by
      have hmem := omThreshold_mem_Icc (y := y) hθ hlmb0.le hlmb1
      rw [hthresh] at hmem
      exact hmem.2
    have hτr_le1 : τ * r ≤ 1 := (le_div_iff₀ hr_pos).1 hτ_le_invr
    have hlb2 : c - (1 - lmb) * (c / lmb) * (c * |listMax p - y| / listMax p) ≤
        selectFirstGe τ p / listMax p := by
      have hstep1 : 1 / listMax p ≤ selectFirstGe τ p / listMax p :=
        div_le_div_of_nonneg_right hsel1 hpmax_pos.le
      have hstep2 : c * (1 - u) * (τ / listMax p) ≤ 1 / listMax p := by
        have hmul := mul_le_mul_of_nonneg_right hinv_τ (div_nonneg hτ_pos.le hpmax_pos.le)
        have hcancel : (1 / τ) * (τ / listMax p) = 1 / listMax p := by
          rw [← mul_div_assoc, one_div_mul_cancel hτ_pos.ne']
        linarith
      have hτp_ge1 : 1 ≤ τ / listMax p := (one_le_div hpmax_pos).2 hcmp.le
      set q : ℝ := |listMax p - y| / listMax p
      have hq_nn : 0 ≤ q := div_nonneg (abs_nonneg _) hpmax_pos.le
      have hcu_mul : c * (1 - u) * (τ / listMax p) =
          c * (τ / listMax p) - τ * ((1 / lmb - 1) * r * c ^ 2 * q) := by
        have hu_eq : u * (τ / listMax p) = τ * ((1 / lmb - 1) * r * c * q) := by
          dsimp only [u, q]; ring
        calc c * (1 - u) * (τ / listMax p)
            = c * (τ / listMax p) - c * (u * (τ / listMax p)) := by ring
          _ = c * (τ / listMax p) - c * (τ * ((1 / lmb - 1) * r * c * q)) := by rw [hu_eq]
          _ = c * (τ / listMax p) - τ * ((1 / lmb - 1) * r * c ^ 2 * q) := by ring
      have hc_mul : c ≤ c * (τ / listMax p) := by
        calc c = c * 1 := (mul_one c).symm
          _ ≤ c * (τ / listMax p) := mul_le_mul_of_nonneg_left hτp_ge1 hc_pos.le
      have h1l : 0 ≤ 1 / lmb - 1 := sub_nonneg.2 ((one_le_div hlmb0).2 hlmb1)
      have hnn : 0 ≤ (1 / lmb - 1) * c ^ 2 * q :=
        mul_nonneg (mul_nonneg h1l (sq_nonneg c)) hq_nn
      have hstep4 : τ * ((1 / lmb - 1) * r * c ^ 2 * q) ≤
          (1 - lmb) * (c / lmb) * (c * q) := by
        have hmul := mul_le_mul_of_nonneg_right hτr_le1 hnn
        have h1l_eq : 1 / lmb - 1 = (1 - lmb) / lmb := by
          rw [sub_div, div_self hlmb0.ne']
        calc τ * ((1 / lmb - 1) * r * c ^ 2 * q)
            = (τ * r) * ((1 / lmb - 1) * c ^ 2 * q) := by ring
          _ ≤ 1 * ((1 / lmb - 1) * c ^ 2 * q) := hmul
          _ = ((1 - lmb) / lmb) * c ^ 2 * q := by rw [one_mul, h1l_eq]
          _ = (1 - lmb) * (c / lmb) * (c * q) := by ring
      have hq_eq : c * |listMax p - y| / listMax p = c * q := by
        dsimp only [q]; rw [mul_div_assoc]
      rw [hq_eq]
      linarith
    have hmax : (1 - lmb) * (c / lmb) * (c * |listMax p - y| / listMax p) ≤
        (1 - lmb) * max 1 (c / lmb) * (c * |listMax p - y| / listMax p) := by
      have : (1 - lmb) * (c / lmb) ≤ (1 - lmb) * max 1 (c / lmb) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      nlinarith
    linarith

/-- Proposition 3.3 (`\label{prop:OM-brittle}`, `main.tex:524-530`): the Pareto-optimal
algorithm `A^{OM}_λ` is brittle: for every `ε > 0`,
`inf_{p, y : |p* - y| / p* ≤ ε} A^{OM}_λ(p, y) / p* = r(λ)`. -/
theorem omAlg_brittle {θ lmb ε : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1)
    (hε : 0 < ε) :
    sInf {v : ℝ | ∃ p y, IsValidPriceSeq θ p ∧ y ∈ Set.Icc (1 : ℝ) θ ∧
        |listMax p - y| / listMax p ≤ ε ∧ v = omAlg θ lmb p y / listMax p} =
      omRob θ lmb := by
  obtain ⟨_, hr_le_inv_sqrt, _, _, _, hinv_c_ge1, hinv_c_le_r, hinv_r_le_θ⟩ :=
    omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hθ0 : 0 < θ := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt θ := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt θ := Real.sqrt_lt_sqrt zero_le_one hθ
  have hr_lt1 : omRob θ lmb < 1 :=
    lt_of_le_of_lt hr_le_inv_sqrt ((div_lt_one (Real.sqrt_pos.2 hθ0)).2 hsqrt_gt1)
  have hinv_r_gt1 : 1 < 1 / omRob θ lmb := (one_lt_div hr_pos).2 hr_lt1
  set S : Set ℝ := {v : ℝ | ∃ p y, IsValidPriceSeq θ p ∧ y ∈ Set.Icc (1 : ℝ) θ ∧
      |listMax p - y| / listMax p ≤ ε ∧ v = omAlg θ lmb p y / listMax p}
  have hne : S.Nonempty := by
    refine ⟨omAlg θ lmb [1] 1 / listMax [1], [1], 1, ?_, ⟨le_rfl, hθ.le⟩, ?_, rfl⟩
    · refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨le_rfl, hθ.le⟩
    · simp [listMax, hε.le]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne
  · rintro v ⟨p, y, hp, _, _, rfl⟩
    exact omAlg_robustness hθ hlmb0 hlmb1 hp
  · intro w hw
    -- Choose `δ > 0` small enough so `p = [1 / r - δ, 1]`, `y = 1 / r` achieves ratio `< w`.
    set d₁ : ℝ := 1 / omRob θ lmb - 1
    set d₂ : ℝ := ε / ((1 + ε) * omRob θ lmb)
    set d₃ : ℝ := (w - omRob θ lmb) / (w * omRob θ lmb)
    have hd₁ : 0 < d₁ := by dsimp only [d₁]; linarith
    have hd₂ : 0 < d₂ := by dsimp only [d₂]; positivity
    have hw_pos : 0 < w := lt_trans hr_pos hw
    have hd₃ : 0 < d₃ := by dsimp only [d₃]; exact div_pos (by linarith) (mul_pos hw_pos hr_pos)
    set δ : ℝ := min (min d₁ d₂) (d₃ / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hd₁ hd₂) (half_pos hd₃)
    have hδ_le1 : δ ≤ d₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ d₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_lt3 : δ < d₃ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd₃)
    set p : List ℝ := [1 / omRob θ lmb - δ, 1]
    set y : ℝ := 1 / omRob θ lmb
    have hp1_ge1 : 1 ≤ 1 / omRob θ lmb - δ := by dsimp only [d₁] at hδ_le1; linarith
    have hp1_leθ : 1 / omRob θ lmb - δ ≤ θ := by linarith
    have hp_valid : IsValidPriceSeq θ p := by
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro a ha
      simp only [p, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨hp1_ge1, hp1_leθ⟩
      · exact ⟨le_rfl, hθ.le⟩
    have hy_valid : y ∈ Set.Icc (1 : ℝ) θ := ⟨hinv_r_gt1.le, hinv_r_le_θ⟩
    have hpmax_eq : listMax p = 1 / omRob θ lmb - δ := by
      simp only [p, listMax]
      exact max_eq_left hp1_ge1
    have herr : |listMax p - y| / listMax p ≤ ε := by
      rw [hpmax_eq]
      have hpos : 0 < 1 / omRob θ lmb - δ := by linarith
      rw [div_le_iff₀ hpos]
      have habs : |1 / omRob θ lmb - δ - y| = δ := by
        dsimp only [y]
        rw [show 1 / omRob θ lmb - δ - 1 / omRob θ lmb = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      rw [habs]
      have hmul := (le_div_iff₀ (mul_pos (by linarith : 0 < 1 + ε) hr_pos)).1 hδ_le2
      have hmul' : (1 + ε) * δ ≤ ε / omRob θ lmb := by
        rw [le_div_iff₀ hr_pos]; linarith
      rw [mul_sub, mul_one_div]
      linarith
    have hthresh : omThreshold θ lmb y = 1 / omRob θ lmb := by
      unfold omThreshold
      rw [ite_eq_right (not_lt.2 hinv_c_le_r), ite_eq_right (lt_irrefl _)]
    have halg_eq : omAlg θ lmb p y = 1 := by
      unfold omAlg
      rw [hthresh]
      simp only [p, selectFirstGe]
      exact ite_eq_right (by linarith)
    refine ⟨omAlg θ lmb p y / listMax p, ⟨p, y, hp_valid, hy_valid, herr, rfl⟩, ?_⟩
    rw [halg_eq, hpmax_eq]
    have hpos : 0 < 1 / omRob θ lmb - δ := by linarith
    rw [div_lt_iff₀ hpos]
    have h3 : δ * (w * omRob θ lmb) < w - omRob θ lmb :=
      (lt_div_iff₀ (mul_pos hw_pos hr_pos)).1 hδ_lt3
    have hw_div : w * (1 / omRob θ lmb - δ) = (w - δ * (w * omRob θ lmb)) / omRob θ lmb := by
      field_simp [hr_pos.ne']
    rw [hw_div, one_lt_div hr_pos]
    linarith

/-- Proposition 3.3 phrased directly via `IsBrittleMax`. -/
theorem omAlg_isBrittleMax {θ lmb : ℝ} (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) :
    IsBrittleMax (IsValidPriceSeq θ) (fun y ↦ y ∈ Set.Icc (1 : ℝ) θ)
      (omAlg θ lmb) listMax (omRob θ lmb) :=
  isBrittleMax_iff.2 fun _ hε ↦ omAlg_brittle hθ hlmb0 hlmb1 hε

private lemma map_eq_restrict_Icc_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume) :
    μ.map U = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [hU.map_eq, ProbabilityTheory.cond]
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  simp [hvol]

private lemma integral_comp_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (U ω) ∂μ = ∫ u in (0 : ℝ)..1, f u := by
  have hmap := map_eq_restrict_Icc_of_isUniform hU
  have h1 : ∫ ω, f (U ω) ∂μ = ∫ u, f u ∂(μ.map U) :=
    (integral_map hU.aemeasurable hf.aestronglyMeasurable).symm
  rw [h1, hmap, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integrable_comp_isUniform_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ u, ‖f u‖ ≤ C) :
    Integrable (fun ω ↦ f (U ω)) μ := by
  have : IsProbabilityMeasure μ := hU.isProbabilityMeasure
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact Integrable.of_bound (hf.comp_aemeasurable hU.aemeasurable).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ hbdd (U ω))

private lemma integral_exp_neg_mul (rho a b : ℝ) (hrho : 0 < rho) :
    ∫ u in a..b, Real.exp (-rho * u) = (Real.exp (-rho * a) - Real.exp (-rho * b)) / rho := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ -Real.exp (-rho * t) / rho) (Real.exp (-rho * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ -rho * t) (-rho) x := by
      simpa using (hasDerivAt_id x).const_mul (-rho)
    have h2 : HasDerivAt (fun t ↦ Real.exp (-rho * t)) (Real.exp (-rho * x) * (-rho)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t ↦ -Real.exp (-rho * t) / rho)
        (-(Real.exp (-rho * x) * (-rho)) / rho) x := (h2.neg).div_const rho
    convert h3 using 1
    field_simp [hrho.ne']
  have hint : IntervalIntegrable (fun u ↦ Real.exp (-rho * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_exp_pos_mul (rho a b : ℝ) (hrho : 0 < rho) :
    ∫ u in a..b, Real.exp (rho * u) = (Real.exp (rho * b) - Real.exp (rho * a)) / rho := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.exp (rho * t) / rho) (Real.exp (rho * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ rho * t) rho x := by
      simpa using (hasDerivAt_id x).const_mul rho
    have h2 : HasDerivAt (fun t ↦ Real.exp (rho * t)) (Real.exp (rho * x) * rho) x := h1.exp
    have h3 : HasDerivAt (fun t ↦ Real.exp (rho * t) / rho)
        ((Real.exp (rho * x) * rho) / rho) x := h2.div_const rho
    convert h3 using 1
    field_simp [hrho.ne']
  have hint : IntervalIntegrable (fun u ↦ Real.exp (rho * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_Icc_indicator_Ici_exp {rho t : ℝ} (hrho : 0 < rho)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..1, (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u =
      (Real.exp (-rho * t) - Real.exp (-rho)) / rho := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc t 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, le_trans ht0 hx1, hx2⟩
  rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1,
    integral_exp_neg_mul rho t 1 hrho, mul_one]

private lemma integral_Icc_indicator_Iio_exp {rho t : ℝ} (hrho : 0 < rho)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in (0 : ℝ)..1, (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u =
      (Real.exp (rho * t) - 1) / rho := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hx1, hx0, _⟩; exact ⟨hx0, hx1⟩
    · rintro ⟨hx0, hx1⟩; exact ⟨hx1, hx0, le_trans hx1.le ht1⟩
  rw [hinter, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0,
    integral_exp_pos_mul rho 0 t hrho, mul_zero, Real.exp_zero]

private lemma omRandAlg_generic_lb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {θ lmb rho y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) (hrho : 0 < rho)
    (hp : IsValidPriceSeq θ p) (hy : 1 / omRob θ lmb ≤ y) :
    omCon θ lmb *
        (∫ u in (0 : ℝ)..1,
          (Set.Ici (-Real.log (omRob θ lmb * listMax p) / rho)).indicator
            (fun x ↦ Real.exp (-rho * x)) u) +
      omRob θ lmb *
        (∫ u in (0 : ℝ)..1,
          (Set.Iio (-Real.log (omRob θ lmb * listMax p) / rho)).indicator
            (fun x ↦ Real.exp (rho * x)) u) ≤
      (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p := by
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hθr : 1 / omCon θ lmb = θ * omRob θ lmb := (omCon_omRob_eq hθ hlmb0 hlmb1).1
  set c := omCon θ lmb
  set r := omRob θ lmb
  set s := -Real.log (r * listMax p)
  set t := s / rho
  have hthresh : ∀ u, omRandThreshold θ lmb rho y u = Real.exp (-rho * u) / r := by
    intro u
    unfold omRandThreshold
    exact ite_eq_right (not_lt.2 hy)
  have hmeas_alg : Measurable (fun u ↦ omRandAlg θ lmb rho p y u / listMax p) := by
    have hmeas_t : Measurable (fun u ↦ Real.exp (-rho * u) / r) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div_const r
    have heq : (fun u ↦ omRandAlg θ lmb rho p y u / listMax p) =
        fun u ↦ selectFirstGe (Real.exp (-rho * u) / r) p / listMax p := by
      ext u; simp [omRandAlg, hthresh]
    rw [heq]
    exact ((measurable_selectFirstGe p).comp hmeas_t).div_const _
  have hmeas_f1 : Measurable (Set.Ici t |>.indicator fun x ↦ Real.exp (-rho * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.indicator
      measurableSet_Ici
  have hmeas_f2 : Measurable (Set.Iio t |>.indicator fun x ↦ Real.exp (rho * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.indicator
      measurableSet_Iio
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      c * (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u +
        r * (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u ≤
        omRandAlg θ lmb rho p y u / listMax p := by
    intro u _
    have hiff : Real.exp (-rho * u) / r ≤ listMax p ↔ t ≤ u := by
      rw [div_le_iff₀ hr_pos, mul_comm (listMax p) r]
      have hpos_rp : 0 < r * listMax p := mul_pos hr_pos hpmax_pos
      rw [← Real.exp_log hpos_rp, Real.exp_le_exp]
      dsimp only [t, s]
      rw [div_le_iff₀ hrho]
      constructor <;> intro h <;> linarith
    by_cases htu : t ≤ u
    · have hle : Real.exp (-rho * u) / r ≤ listMax p := hiff.2 htu
      have hnotlt : ¬ u < t := not_lt.2 htu
      rw [Set.indicator_of_mem htu, Set.indicator_of_notMem hnotlt, mul_zero, add_zero]
      unfold omRandAlg
      rw [hthresh]
      have hsel : Real.exp (-rho * u) / r ≤ selectFirstGe (Real.exp (-rho * u) / r) p :=
        le_selectFirstGe_of_le_listMax hp.1 hle
      have h1 : Real.exp (-rho * u) / (r * listMax p) ≤
          selectFirstGe (Real.exp (-rho * u) / r) p / listMax p := by
        have := div_le_div_of_nonneg_right hsel hpmax_pos.le
        simpa [div_div] using this
      have h2 : c * Real.exp (-rho * u) ≤ Real.exp (-rho * u) / (r * listMax p) := by
        have hc_eq : c = 1 / (θ * r) := rfl
        rw [hc_eq, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le
          (mul_pos hr_pos hpmax_pos) (by nlinarith [hpmax.2])
      linarith
    · push Not at htu
      have hlt : listMax p < Real.exp (-rho * u) / r := by
        by_contra hle; push Not at hle; exact not_le.2 htu (hiff.1 hle)
      rw [Set.indicator_of_notMem (not_le.2 htu), Set.indicator_of_mem htu, mul_zero, zero_add]
      unfold omRandAlg
      rw [hthresh]
      have hsel1 : 1 ≤ selectFirstGe (Real.exp (-rho * u) / r) p :=
        (selectFirstGe_mem_Icc _ hp).1
      have h1 : 1 / listMax p ≤ selectFirstGe (Real.exp (-rho * u) / r) p / listMax p :=
        div_le_div_of_nonneg_right hsel1 hpmax_pos.le
      have h2 : r * Real.exp (rho * u) ≤ 1 / listMax p := by
        rw [le_div_iff₀ hpmax_pos]
        have hlt' : r * listMax p < Real.exp (-rho * u) := by
          have := (lt_div_iff₀ hr_pos).1 hlt; linarith
        have := mul_lt_mul_of_pos_right hlt' (Real.exp_pos (rho * u))
        rw [← Real.exp_add, show -rho * u + rho * u = 0 by ring, Real.exp_zero] at this
        linarith
      linarith
  have : IsProbabilityMeasure μ := hU.isProbabilityMeasure
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_alg : Integrable (fun ω ↦ omRandAlg θ lmb rho p y (U ω) / listMax p) μ := by
    refine integrable_comp_isUniform_of_bounded hU hmeas_alg (C := θ) (fun u ↦ ?_)
    have hmem := selectFirstGe_mem_Icc (omRandThreshold θ lmb rho y u) hp
    unfold omRandAlg
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hmem.1]) hpmax_pos.le)]
    exact div_le_self (by linarith [hmem.1]) hpmax.1 |>.trans hmem.2
  have hmeas_lhs : Measurable (fun u ↦
      c * (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u +
      r * (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u) :=
    (hmeas_f1.const_mul c).add (hmeas_f2.const_mul r)
  have hint_f1 : IntegrableOn (Set.Ici t |>.indicator fun x ↦ Real.exp (-rho * x))
      (Set.Icc (0 : ℝ) 1) volume :=
    ((Continuous.continuousOn (f := fun x : ℝ ↦ Real.exp (-rho * x))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Icc).indicator
      measurableSet_Ici
  have hint_f2 : IntegrableOn (Set.Iio t |>.indicator fun x ↦ Real.exp (rho * x))
      (Set.Icc (0 : ℝ) 1) volume :=
    ((Continuous.continuousOn (f := fun x : ℝ ↦ Real.exp (rho * x))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Icc).indicator
      measurableSet_Iio
  have hint_alg_Icc : IntegrableOn (fun u ↦ omRandAlg θ lmb rho p y u / listMax p)
      (Set.Icc (0 : ℝ) 1) volume := by
    have hmap := map_eq_restrict_Icc_of_isUniform hU
    rw [IntegrableOn, ← hmap]
    exact (integrable_map_measure hmeas_alg.aestronglyMeasurable hU.aemeasurable).2 hint_alg
  have hdiv_eq : (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p =
      ∫ u in Set.Icc (0 : ℝ) 1, omRandAlg θ lmb rho p y u / listMax p := by
    rw [← integral_div, integral_comp_isUniform hU hmeas_alg,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [hdiv_eq]
  have hmono : ∫ u in Set.Icc (0 : ℝ) 1,
        (c * (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u +
         r * (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u) ≤
      ∫ u in Set.Icc (0 : ℝ) 1, omRandAlg θ lmb rho p y u / listMax p :=
    setIntegral_mono_on ((hint_f1.const_mul c).add (hint_f2.const_mul r)) hint_alg_Icc
      measurableSet_Icc hpt
  rw [integral_add (hint_f1.const_mul c) (hint_f2.const_mul r),
    integral_const_mul, integral_const_mul,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hmono
  exact hmono

private lemma exp_sub_one_ge_one_sub_exp_neg (rho : ℝ) :
    1 - Real.exp (-rho) ≤ Real.exp rho - 1 := by
  have hsq : 0 ≤ (Real.exp rho - 1) ^ 2 := sq_nonneg _
  have hmul : (Real.exp rho - 1) - (1 - Real.exp (-rho)) =
      (Real.exp rho - 1) ^ 2 * Real.exp (-rho) := by
    have h1 : Real.exp rho * Real.exp (-rho) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp rho ^ 2 * Real.exp (-rho) = Real.exp rho := by
      calc Real.exp rho ^ 2 * Real.exp (-rho)
          = Real.exp rho * (Real.exp rho * Real.exp (-rho)) := by ring
        _ = Real.exp rho := by rw [h1, mul_one]
    calc (Real.exp rho - 1) - (1 - Real.exp (-rho))
        = Real.exp rho - 2 + Real.exp (-rho) := by ring
      _ = Real.exp rho ^ 2 * Real.exp (-rho) - 2 * (Real.exp rho * Real.exp (-rho)) +
          Real.exp (-rho) := by rw [h1, h2]; ring
      _ = (Real.exp rho - 1) ^ 2 * Real.exp (-rho) := by ring
  have hnn : 0 ≤ (Real.exp rho - 1) ^ 2 * Real.exp (-rho) :=
    mul_nonneg hsq (Real.exp_pos _).le
  linarith

/-- Lemma 3.5 (`\label{lem:RAOM-con}`, `main.tex:595-601`): if `y ≥ 1 / r(λ)` and `U ~ U[0, 1]`,
then for `ρ > 0`, `E_U[A^{OM}_{λ, ρ}(p, y)] / p*` is at least
`((1 - exp (-ρ)) / ρ) * c(λ) - ((c(λ) - r(λ)) / ρ) * (|p* - y| / p*)`. -/
theorem omRandAlg_consistency_smoothness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {θ lmb rho y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) (hrho : 0 < rho)
    (hp : IsValidPriceSeq θ p) (hy : 1 / omRob θ lmb ≤ y) :
    ((1 - Real.exp (-rho)) / rho) * omCon θ lmb -
        ((omCon θ lmb - omRob θ lmb) / rho) * (|listMax p - y| / listMax p) ≤
      (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p := by
  obtain ⟨_, _, hr_le_c, _, hc_pos, _, _, _⟩ := omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hgen := omRandAlg_generic_lb hU hθ hlmb0 hlmb1 hrho hp hy
  set c := omCon θ lmb
  set r := omRob θ lmb
  set s := -Real.log (r * listMax p)
  set t := s / rho
  have hcr : 0 ≤ c - r := sub_nonneg.2 hr_le_c
  have hrp_pos : 0 < r * listMax p := mul_pos hr_pos hpmax_pos
  have hexp_s : Real.exp s = 1 / (r * listMax p) := by
    dsimp only [s]
    rw [Real.exp_neg, Real.exp_log hrp_pos, one_div]
  have hexp_neg_s : Real.exp (-s) = r * listMax p := by
    dsimp only [s]
    rw [neg_neg, Real.exp_log hrp_pos]
  by_cases hs0 : s ≤ 0
  · -- Case `p* ≥ 1 / r`, i.e., `s ≤ 0` (`main.tex:659-665`)
    have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 hrho.le
    have hI1 : ∫ u in (0 : ℝ)..1, (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u =
        (1 - Real.exp (-rho)) / rho := by
      have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u = Real.exp (-rho * u) := by
        intro u hu; exact Set.indicator_of_mem (le_trans ht0 hu.1.le) _
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_mul rho 0 1 hrho,
        mul_zero, mul_one, Real.exp_zero]
    have hI2 : 0 ≤ ∫ u in (0 : ℝ)..1, (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
    rw [hI1] at hgen
    have hsub_nn : 0 ≤ ((c - r) / rho) * (|listMax p - y| / listMax p) := by positivity
    nlinarith
  · push Not at hs0
    by_cases hs_rho : s ≤ rho
    · -- Main case `s ∈ (0, ρ]`, i.e., `p* ∈ [e^{-ρ}/r, 1/r)` (`main.tex:627-657`)
      have ht0 : 0 ≤ t := div_nonneg hs0.le hrho.le
      have ht1 : t ≤ 1 := (div_le_one hrho).2 hs_rho
      have hI1 := integral_Icc_indicator_Ici_exp hrho ht0 ht1
      have hI2 := integral_Icc_indicator_Iio_exp hrho ht0 ht1
      have hrt : rho * t = s := mul_div_cancel₀ s hrho.ne'
      have hneg_rt : -rho * t = -s := by rw [neg_mul, hrt]
      rw [hI1, hI2, hneg_rt, hrt] at hgen
      have halg : c * ((Real.exp (-s) - Real.exp (-rho)) / rho) +
            r * ((Real.exp s - 1) / rho) =
          ((1 - Real.exp (-rho)) / rho) * c -
            ((c * Real.exp (-s) - r) / rho) * (Real.exp s - 1) := by
        have h1 : Real.exp (-s) * Real.exp s = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hnum : c * (Real.exp (-s) - Real.exp (-rho)) + r * (Real.exp s - 1) =
            (1 - Real.exp (-rho)) * c - (c * Real.exp (-s) - r) * (Real.exp s - 1) := by
          linear_combination c * h1
        calc c * ((Real.exp (-s) - Real.exp (-rho)) / rho) + r * ((Real.exp s - 1) / rho)
            = (c * (Real.exp (-s) - Real.exp (-rho)) + r * (Real.exp s - 1)) / rho := by ring
          _ = ((1 - Real.exp (-rho)) * c - (c * Real.exp (-s) - r) * (Real.exp s - 1)) / rho := by
              rw [hnum]
          _ = ((1 - Real.exp (-rho)) / rho) * c -
              ((c * Real.exp (-s) - r) / rho) * (Real.exp s - 1) := by ring
      rw [halg] at hgen
      have hexp_s_ge1 : 1 ≤ Real.exp s := Real.one_le_exp hs0.le
      have hexp_neg_s_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hstep1 : ((c * Real.exp (-s) - r) / rho) * (Real.exp s - 1) ≤
          ((c - r) / rho) * (Real.exp s - 1) := by
        have h1 : (c * Real.exp (-s) - r) / rho ≤ (c - r) / rho :=
          div_le_div_of_nonneg_right (by nlinarith) hrho.le
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
      have hstep2 : Real.exp s - 1 ≤ |listMax p - y| / listMax p := by
        rw [hexp_s]
        have hp_le_invr : listMax p ≤ 1 / r := by
          rw [le_div_iff₀ hr_pos]
          have : r * listMax p ≤ 1 := by
            rw [← hexp_neg_s]; exact hexp_neg_s_le1
          linarith
        have hdiff : 1 / (r * listMax p) - 1 = (1 / r - listMax p) / listMax p := by
          field_simp [hr_pos.ne', hpmax_pos.ne']
        rw [hdiff]
        have habs : 1 / r - listMax p ≤ |listMax p - y| := by
          have : y - listMax p ≤ |listMax p - y| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        exact div_le_div_of_nonneg_right habs hpmax_pos.le
      have hstep3 : ((c - r) / rho) * (Real.exp s - 1) ≤
          ((c - r) / rho) * (|listMax p - y| / listMax p) :=
        mul_le_mul_of_nonneg_left hstep2 (div_nonneg hcr hrho.le)
      linarith
    · -- Case `s > ρ`, i.e., `p* < e^{-ρ} / r` (`main.tex:666-685`)
      push Not at hs_rho
      have ht1 : 1 < t := (one_lt_div hrho).2 hs_rho
      have hI1 : 0 ≤ ∫ u in (0 : ℝ)..1, (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
      have hI2 : ∫ u in (0 : ℝ)..1, (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u =
          (Real.exp rho - 1) / rho := by
        have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
            (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u = Real.exp (rho * u) := by
          intro u hu; exact Set.indicator_of_mem (lt_of_le_of_lt hu.2 ht1) _
        rw [intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le zero_le_one, integral_exp_pos_mul rho 0 1 hrho,
          mul_zero, mul_one, Real.exp_zero]
      rw [hI2] at hgen
      have h1 : ((1 - Real.exp (-rho)) / rho) * r ≤ r * ((Real.exp rho - 1) / rho) := by
        have := div_le_div_of_nonneg_right (exp_sub_one_ge_one_sub_exp_neg rho) hrho.le
        nlinarith
      have h2 : 1 - Real.exp (-rho) ≤ |listMax p - y| / listMax p := by
        have hexp_le : Real.exp rho ≤ 1 / (r * listMax p) := by
          rw [← hexp_s]; exact Real.exp_le_exp.2 hs_rho.le
        have h3 : Real.exp rho - 1 ≤ |listMax p - y| / listMax p := by
          have hdiff : 1 / (r * listMax p) - 1 = (1 / r - listMax p) / listMax p := by
            field_simp [hr_pos.ne', hpmax_pos.ne']
          have h4 : Real.exp rho - 1 ≤ (1 / r - listMax p) / listMax p := by linarith
          have habs : 1 / r - listMax p ≤ |listMax p - y| := by
            have : y - listMax p ≤ |listMax p - y| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith
          exact le_trans h4 (div_le_div_of_nonneg_right habs hpmax_pos.le)
        exact le_trans (exp_sub_one_ge_one_sub_exp_neg rho) h3
      have h3 : ((1 - Real.exp (-rho)) / rho) * c - ((c - r) / rho) * (1 - Real.exp (-rho)) =
          ((1 - Real.exp (-rho)) / rho) * r := by ring
      have h4 : ((c - r) / rho) * (1 - Real.exp (-rho)) ≤
          ((c - r) / rho) * (|listMax p - y| / listMax p) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hcr hrho.le)
      nlinarith

/-- Lemma 3.6 (`\label{lem:RAOM-rob}`, `main.tex:690-695`): if `y ≥ 1 / r(λ)` and `U ~ U[0, 1]`,
then for `ρ > 0`, `E_U[A^{OM}_{λ, ρ}(p, y)] / p* ≥ ((1 - exp (-ρ)) / ρ) * r(λ)`. -/
theorem omRandAlg_robustness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {θ lmb rho y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 ≤ lmb) (hlmb1 : lmb ≤ 1) (hrho : 0 < rho)
    (hp : IsValidPriceSeq θ p) (hy : 1 / omRob θ lmb ≤ y) :
    ((1 - Real.exp (-rho)) / rho) * omRob θ lmb ≤
      (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p := by
  obtain ⟨_, _, hr_le_c, _, hc_pos, _, _, _⟩ := omRob_omCon_bounds hθ hlmb0 hlmb1
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0 hlmb1
  have hpmax : listMax p ∈ Set.Icc (1 : ℝ) θ := listMax_mem_Icc hp
  have hpmax_pos : 0 < listMax p := by linarith [hpmax.1]
  have hgen := omRandAlg_generic_lb hU hθ hlmb0 hlmb1 hrho hp hy
  set c := omCon θ lmb
  set r := omRob θ lmb
  set s := -Real.log (r * listMax p)
  set t := s / rho
  by_cases hs0 : s ≤ 0
  · have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 hrho.le
    have hI1 : ∫ u in (0 : ℝ)..1, (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u =
        (1 - Real.exp (-rho)) / rho := by
      have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u = Real.exp (-rho * u) := by
        intro u hu; exact Set.indicator_of_mem (le_trans ht0 hu.1.le) _
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le zero_le_one, integral_exp_neg_mul rho 0 1 hrho,
        mul_zero, mul_one, Real.exp_zero]
    have hI2 : 0 ≤ ∫ u in (0 : ℝ)..1, (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
    rw [hI1] at hgen
    have h1 : 0 ≤ (1 - Real.exp (-rho)) / rho :=
      div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) hrho.le
    nlinarith
  · push Not at hs0
    by_cases hs_rho : s ≤ rho
    · -- Main case `s ∈ (0, ρ]` (`main.tex:710-734`)
      have ht0 : 0 ≤ t := div_nonneg hs0.le hrho.le
      have ht1 : t ≤ 1 := (div_le_one hrho).2 hs_rho
      have hI1 := integral_Icc_indicator_Ici_exp hrho ht0 ht1
      have hI2 := integral_Icc_indicator_Iio_exp hrho ht0 ht1
      have hrt : rho * t = s := mul_div_cancel₀ s hrho.ne'
      have hneg_rt : -rho * t = -s := by rw [neg_mul, hrt]
      rw [hI1, hI2, hneg_rt, hrt] at hgen
      set a : ℝ := c / r
      have ha_ge1 : 1 ≤ a := (one_le_div hr_pos).2 hr_le_c
      have hrewrite : c * ((Real.exp (-s) - Real.exp (-rho)) / rho) +
            r * ((Real.exp s - 1) / rho) =
          (r / rho) * (a * Real.exp (-s) + Real.exp s - a * Real.exp (-rho) - 1) := by
        dsimp only [a]
        field_simp [hr_pos.ne', hrho.ne']
        ring
      rw [hrewrite] at hgen
      -- Prove `1 - exp (-rho) ≤ a * exp (-s) + exp s - a * exp (-rho) - 1`.
      set u : ℝ := Real.sqrt a
      have hu_ge1 : 1 ≤ u := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha_ge1
      have hu_sq : u ^ 2 = a := Real.sq_sqrt (by linarith)
      have hinner : 1 - Real.exp (-rho) ≤
          a * Real.exp (-s) + Real.exp s - a * Real.exp (-rho) - 1 := by
        by_cases hcmp : Real.exp rho ≤ u
        · -- Subcase `√(c/r) ≥ e^ρ` (`main.tex:716-722`)
          have ha_ge : Real.exp (2 * rho) ≤ a := by
            rw [← hu_sq, show (2 : ℝ) * rho = rho + rho by ring, Real.exp_add, ← sq]
            exact sq_le_sq' (by linarith [(Real.exp_pos rho).le]) hcmp
          have h1 : Real.exp (-s) * Real.exp (-rho) = Real.exp (-(s + rho)) := by
            rw [← Real.exp_add]; ring_nf
          have hdiff : (a * Real.exp (-s) + Real.exp s) -
              (a * Real.exp (-rho) + Real.exp rho) =
              (Real.exp rho - Real.exp s) * (a * Real.exp (-(s + rho)) - 1) := by
            have e1 : Real.exp rho * Real.exp (-(s + rho)) = Real.exp (-s) := by
              rw [← Real.exp_add]; ring_nf
            have e2 : Real.exp s * Real.exp (-(s + rho)) = Real.exp (-rho) := by
              rw [← Real.exp_add]; ring_nf
            calc (a * Real.exp (-s) + Real.exp s) - (a * Real.exp (-rho) + Real.exp rho)
                = a * (Real.exp rho * Real.exp (-(s + rho))) -
                  a * (Real.exp s * Real.exp (-(s + rho))) -
                  (Real.exp rho - Real.exp s) := by rw [e1, e2]; ring
              _ = (Real.exp rho - Real.exp s) * (a * Real.exp (-(s + rho)) - 1) := by ring
          have hf1 : 0 ≤ Real.exp rho - Real.exp s :=
            sub_nonneg.2 (Real.exp_le_exp.2 hs_rho)
          have hf2 : 0 ≤ a * Real.exp (-(s + rho)) - 1 := by
            have hle : Real.exp (s + rho) ≤ a :=
              le_trans (Real.exp_le_exp.2 (by linarith)) ha_ge
            have hinv : Real.exp (s + rho) * Real.exp (-(s + rho)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(s + rho))).le
            linarith
          have hge_exp : Real.exp rho - 1 ≤
              a * Real.exp (-s) + Real.exp s - a * Real.exp (-rho) - 1 := by
            have := mul_nonneg hf1 hf2
            linarith
          exact le_trans (exp_sub_one_ge_one_sub_exp_neg rho) hge_exp
        · -- Subcase `1 ≤ √(c/r) < e^ρ` (`main.tex:723-734`)
          push Not at hcmp
          have hamgm : 2 * u ≤ a * Real.exp (-s) + Real.exp s := by
            have hsq : 0 ≤ (u - Real.exp s) ^ 2 * Real.exp (-s) :=
              mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            have h1 : Real.exp s * Real.exp (-s) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have h2 : Real.exp s ^ 2 * Real.exp (-s) = Real.exp s := by
              calc Real.exp s ^ 2 * Real.exp (-s)
                  = Real.exp s * (Real.exp s * Real.exp (-s)) := by ring
                _ = Real.exp s := by rw [h1, mul_one]
            have hexp : (u - Real.exp s) ^ 2 * Real.exp (-s) =
                a * Real.exp (-s) + Real.exp s - 2 * u := by
              calc (u - Real.exp s) ^ 2 * Real.exp (-s)
                  = u ^ 2 * Real.exp (-s) - 2 * u * (Real.exp s * Real.exp (-s)) +
                    Real.exp s ^ 2 * Real.exp (-s) := by ring
                _ = a * Real.exp (-s) + Real.exp s - 2 * u := by rw [hu_sq, h1, h2]; ring
            linarith
          have hquad_fac : (2 * u - a * Real.exp (-rho) - 1) - (1 - Real.exp (-rho)) =
              (u - 1) * (2 - Real.exp (-rho) * (u + 1)) := by
            rw [← hu_sq]; ring
          have hf1 : 0 ≤ u - 1 := by linarith
          have hf2 : 0 ≤ 2 - Real.exp (-rho) * (u + 1) := by
            have h1 : u + 1 ≤ 2 * Real.exp rho := by
              have : 1 ≤ Real.exp rho := Real.one_le_exp hrho.le
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-rho)).le
            have h3 : Real.exp (-rho) * (2 * Real.exp rho) = 2 := by
              have : Real.exp (-rho) * Real.exp rho = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              linarith
            linarith
          have := mul_nonneg hf1 hf2
          linarith
      have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg hr_pos.le hrho.le)
      have hlhs : (r / rho) * (1 - Real.exp (-rho)) = ((1 - Real.exp (-rho)) / rho) * r := by ring
      linarith
    · push Not at hs_rho
      have ht1 : 1 < t := (one_lt_div hrho).2 hs_rho
      have hI1 : 0 ≤ ∫ u in (0 : ℝ)..1, (Set.Ici t).indicator (fun x ↦ Real.exp (-rho * x)) u := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
      have hI2 : ∫ u in (0 : ℝ)..1, (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u =
          (Real.exp rho - 1) / rho := by
        have hcongr : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
            (Set.Iio t).indicator (fun x ↦ Real.exp (rho * x)) u = Real.exp (rho * u) := by
          intro u hu; exact Set.indicator_of_mem (lt_of_le_of_lt hu.2 ht1) _
        rw [intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le zero_le_one, integral_exp_pos_mul rho 0 1 hrho,
          mul_zero, mul_one, Real.exp_zero]
      rw [hI2] at hgen
      have h1 : ((1 - Real.exp (-rho)) / rho) * r ≤ r * ((Real.exp rho - 1) / rho) := by
        have := div_le_div_of_nonneg_right (exp_sub_one_ge_one_sub_exp_neg rho) hrho.le
        nlinarith
      nlinarith

private lemma integral_omRandAlg_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {θ lmb rho y : ℝ} {p : List ℝ} (hy : y < 1 / omRob θ lmb) :
    ∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ = omAlg θ lmb p y := by
  have : IsProbabilityMeasure μ := hU.isProbabilityMeasure
    (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hconst : (fun ω ↦ omRandAlg θ lmb rho p y (U ω)) = fun _ ↦ omAlg θ lmb p y := by
    ext ω
    unfold omRandAlg omRandThreshold omAlg
    rw [ite_eq_left hy]
  rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Theorem 3.4 (`\label{thm:smooth-OM}`, `main.tex:568-584`): for `θ > 1`, `λ ∈ (0, 1]`, `ρ > 0`,
any valid price sequence `p` in `[1, θ]`, any prediction `y ∈ [1, θ]`, and `U ~ U[0, 1]`,
`A^{OM}_{λ, ρ}` achieves expected robustness `((1 - exp (-ρ)) / ρ) * r(λ)` and the piecewise
consistency/smoothness lower bound on `[1, 1 / c(λ))`, `[1 / c(λ), 1 / r(λ))`, and
`[1 / r(λ), θ]`. -/
theorem smoothOneMaxSearch_theorem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume)
    {θ lmb rho y : ℝ} {p : List ℝ}
    (hθ : 1 < θ) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1) (hrho : 0 < rho)
    (hp : IsValidPriceSeq θ p) (hy1 : 1 ≤ y) :
    ((1 - Real.exp (-rho)) / rho) * omRob θ lmb ≤
      (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p ∧
    (if y < 1 / omCon θ lmb then
        omCon θ lmb - omCon θ lmb * |listMax p - y| / listMax p
      else if y < 1 / omRob θ lmb then
        omCon θ lmb -
          (1 - lmb) * max 1 (omCon θ lmb / lmb) * (omCon θ lmb * |listMax p - y| / listMax p)
      else
        ((1 - Real.exp (-rho)) / rho) * omCon θ lmb -
          ((omCon θ lmb - omRob θ lmb) / rho) * (|listMax p - y| / listMax p)) ≤
      (∫ ω, omRandAlg θ lmb rho p y (U ω) ∂μ) / listMax p := by
  have hr_pos : 0 < omRob θ lmb := omRob_pos hθ hlmb0.le hlmb1
  have hfac_le1 : (1 - Real.exp (-rho)) / rho ≤ 1 := by
    rw [div_le_one hrho]
    have := Real.add_one_le_exp (-rho)
    linarith
  constructor
  · by_cases hy : y < 1 / omRob θ lmb
    · rw [integral_omRandAlg_of_lt hU hy]
      have hrob := omAlg_robustness (y := y) hθ hlmb0.le hlmb1 hp
      nlinarith
    · push Not at hy
      exact omRandAlg_robustness hU hθ hlmb0.le hlmb1 hrho hp hy
  · split_ifs with h1 h2
    · have hlt : y < 1 / omRob θ lmb :=
        lt_of_lt_of_le h1 (omRob_omCon_bounds hθ hlmb0.le hlmb1).2.2.2.2.2.2.1
      rw [integral_omRandAlg_of_lt hU hlt]
      exact omAlg_smooth_case1 hθ hlmb0.le hlmb1 hp hy1 h1
    · push Not at h1
      rw [integral_omRandAlg_of_lt hU h2]
      exact omAlg_smooth_case2 hθ hlmb0 hlmb1 hp h1 h2
    · push Not at h2
      exact omRandAlg_consistency_smoothness hU hθ hlmb0.le hlmb1 hrho hp h2

/-- Non-degenerate joint-hypothesis witness for Theorem 3.4, Lemma 3.5, and Lemma 3.6
using the canonical uniform distribution `U ~ U[0, 1]` on `ℝ` (`θ = 4`, `λ = 1 / 2`, `ρ = 1`,
`p = [2, 3, 1]`, `y = 3`). -/
theorem smoothOneMaxSearch_nonvacuous :
    ∃ (μ : Measure ℝ) (U : ℝ → ℝ),
      pdf.IsUniform U (Set.Icc (0 : ℝ) 1) μ volume ∧
      IsValidPriceSeq 4 [2, 3, 1] ∧
      (1 : ℝ) ≤ 3 ∧
      ((1 - Real.exp (-1)) / 1) * omRob 4 (1 / 2) ≤
        (∫ ω, omRandAlg 4 (1 / 2) 1 [2, 3, 1] 3 (U ω) ∂μ) / listMax [2, 3, 1] := by
  refine ⟨ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1), id, pdf.IsUniform.cond, ?_,
    by norm_num, ?_⟩
  · refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num
  · exact (smoothOneMaxSearch_theorem pdf.IsUniform.cond (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      ⟨List.cons_ne_nil _ _, fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> norm_num⟩
      (by norm_num)).1

end Papers.arxiv_2501_12770
