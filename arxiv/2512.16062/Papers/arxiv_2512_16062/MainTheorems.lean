module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Rafael Filipe, Rafael
   Miyazaki, "A note on the maximum ratio between chromatic number and clique number",
   arXiv:2512.16062, https://arxiv.org/abs/2512.16062. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16062.LowerAndLimit
public import Papers.arxiv_2512_16062.EntropyBounds
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Numerical Upper Bounds and Unconditional Erdős Sandwich for `arXiv:2512.16062`

This module combines the Ramsey-to-ratio asymptotic bounds (`RatioBounds`, `LowerAndLimit`) with
the binary-entropy optimization and numerical estimates (`EntropyBounds`) to establish the headline
asymptotic bounds on `maxChiOmegaRatio` ($f(n)$) and `normalizedMaxRatio` ($g(n)$) in Igor Araujo,
Rafael Filipe, and Rafael Miyazaki, *On the maximum ratio between chromatic number and clique
number* (`arXiv:2512.16062`), under standard Lean axioms:

1. **Unconditional Erdős (1967) asymptotic bounds**:
   `one_fourth_le_liminf_normalizedMaxRatio`, `limsup_normalizedMaxRatio_le_four`,
   `unconditional_ramsey_ratio_chain`, and `exists_isLittleO_erdos_bounds_maxChiOmegaRatio`,
   proving $(1 / 4 + o(1)) n / (\log_2 n)^2 \le f(n) \le (4 + o(1)) n / (\log_2 n)^2$ with no
   external hypotheses.
2. **Improved numerical upper bounds under `SimpleGraph.GnnwOffDiagonalBoundHypothesis`**:
   - Without assuming `SimpleGraph.WeakMultRamseyDiagonalConjecture`:
     `limsup_normalizedMaxRatio_lt_of_gnnw`, `eventually_maxChiOmegaRatio_lt_of_gnnw`, and
     `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw`, proving
     $f(n) \le (3.71943 + o(1)) n / (\log_2 n)^2$.
   - Assuming in addition `SimpleGraph.WeakMultRamseyDiagonalConjecture`:
     `limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC`,
     `limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC`,
     `eventually_maxChiOmegaRatio_lt_of_gnnw_of_weakMultRDC`, and
     `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC`, proving
     $f(n) \le (3.70831 + o(1)) n / (\log_2 n)^2$.
   - Combined two-part theorem `maxChiOmegaRatio_upper_bounds_of_gnnw`.
3. **Intended-domain non-vacuity and boundary sharpness**:
   `exists_nonbipartite_greedy_coloring_witness` (verifying Erdős's greedy coloring hypotheses on
   the 5-cycle $C_5$) and `not_maxChiOmegaRatio_one_le_mul_div_logb_sq` (verifying necessity of
   `2 ≤ n` in `(C + err n) * (n / (log₂ n)^2)` due to `log₂ 1 = 0`).

## Main declarations

- `one_fourth_le_liminf_normalizedMaxRatio`, `limsup_normalizedMaxRatio_le_four`,
  `unconditional_ramsey_ratio_chain`, `exists_isLittleO_erdos_bounds_maxChiOmegaRatio`.
- `limsup_normalizedMaxRatio_lt_of_gnnw`, `eventually_maxChiOmegaRatio_lt_of_gnnw`,
  `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw`,
  `exists_lt_three_point_seven_two_isLittleO_maxChiOmegaRatio_le_of_gnnw`.
- `limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC`,
  `limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC`,
  `eventually_maxChiOmegaRatio_lt_of_gnnw_of_weakMultRDC`,
  `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC`,
  `maxChiOmegaRatio_upper_bounds_of_gnnw`.
- `exists_nonbipartite_greedy_coloring_witness`, `not_maxChiOmegaRatio_one_le_mul_div_logb_sq`.

## Source correspondence

Corresponds to `maxratio.tex`:
- Abstract and Section 1 (`\label{sec:intro}`, lines 108–113, 157–162): unconditional Erdős bounds
  `one_fourth_le_liminf_normalizedMaxRatio`, `limsup_normalizedMaxRatio_le_four`,
  `exists_isLittleO_erdos_bounds_maxChiOmegaRatio`.
- Section 1 (`\label{thm:g_upper}`, lines
  164–173) and Section 3 (`\label{subsec:numerics}`, lines 319–349):
  `limsup_normalizedMaxRatio_lt_of_gnnw`, `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw`,
  `limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC`,
  `limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC`,
  `exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC`,
  `maxChiOmegaRatio_upper_bounds_of_gnnw`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A, line 379).
-/

public section

open Filter SimpleGraph Asymptotics

namespace Papers.arxiv_2512_16062

/-! ### 1. General Bridges from `liminf` / `limsup` of `g(n)` to `o(1)` Bounds on `f(n)` -/

section AsymptoticBridges

private lemma logb_two_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.logb 2 (n : ℝ) := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact Real.logb_pos (by norm_num) hn_gt

private lemma maxChiOmegaRatio_eq_normalizedMaxRatio_mul {n : ℕ} (hn : 2 ≤ n) :
    maxChiOmegaRatio n = normalizedMaxRatio n * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 := (logb_two_nat_pos hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [normalizedMaxRatio_def]
  field_simp [hlog_ne, hn_ne]

private lemma exists_isLittleO_maxChiOmegaRatio_le_of_limsup_le {C : ℝ}
    (hC : Filter.limsup normalizedMaxRatio atTop ≤ C) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        maxChiOmegaRatio n ≤ (C + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  let err : ℕ → ℝ := fun n ↦ max 0 (normalizedMaxRatio n - C)
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt : Filter.limsup normalizedMaxRatio atTop < C + ε := by linarith
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt isBoundedUnder_le_normalizedMaxRatio]
      with n hn
    have hnonneg : 0 ≤ err n := le_max_left 0 _
    have hub : err n < ε := max_lt hε (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hub
  have herr_o : err =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact herr_tendsto
  refine ⟨err, herr_o, fun {n} hn ↦ ?_⟩
  have hscale_pos : 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_pos (logb_two_nat_pos hn))
  have hle : normalizedMaxRatio n ≤ C + err n := by
    have : normalizedMaxRatio n - C ≤ err n := le_max_right 0 _
    linarith
  rw [maxChiOmegaRatio_eq_normalizedMaxRatio_mul hn]
  exact mul_le_mul_of_nonneg_right hle hscale_pos.le

private lemma exists_isLittleO_le_maxChiOmegaRatio_of_le_liminf {c : ℝ}
    (hc : c ≤ Filter.liminf normalizedMaxRatio atTop) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        (c + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤ maxChiOmegaRatio n := by
  let err : ℕ → ℝ := fun n ↦ -max 0 (c - normalizedMaxRatio n)
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgt : c - ε < Filter.liminf normalizedMaxRatio atTop := by linarith
    filter_upwards [Filter.eventually_lt_of_lt_liminf hgt isBoundedUnder_ge_normalizedMaxRatio]
      with n hn
    have hpos : 0 ≤ max 0 (c - normalizedMaxRatio n) := le_max_left 0 _
    have hub : max 0 (c - normalizedMaxRatio n) < ε := max_lt hε (by linarith)
    rw [Real.dist_eq, sub_zero]
    simp only [err, abs_neg, abs_of_nonneg hpos]
    exact hub
  have herr_o : err =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact herr_tendsto
  refine ⟨err, herr_o, fun {n} hn ↦ ?_⟩
  have hscale_pos : 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_pos (logb_two_nat_pos hn))
  have hle : c + err n ≤ normalizedMaxRatio n := by
    have : c - normalizedMaxRatio n ≤ max 0 (c - normalizedMaxRatio n) := le_max_right 0 _
    dsimp only [err]
    linarith
  rw [maxChiOmegaRatio_eq_normalizedMaxRatio_mul hn]
  exact mul_le_mul_of_nonneg_right hle hscale_pos.le

end AsymptoticBridges

/-! ### 2. Unconditional Erdős (1967) Asymptotic Sandwich -/

section UnconditionalErdosBounds

/-- Unconditional Erdős lower bound `1 / 4 ≤ liminf_{n → ∞} g(n)`. -/
theorem one_fourth_le_liminf_normalizedMaxRatio :
    (1 : ℝ) / 4 ≤ Filter.liminf normalizedMaxRatio atTop := by
  have hL : (1 : ℝ) / 2 ≤ diagRamseyLimInf := half_le_diagRamseyLimInf
  have hsq : (1 : ℝ) / 4 ≤ diagRamseyLimInf ^ 2 := by nlinarith
  exact hsq.trans diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio

/-- Unconditional Erdős upper bound `limsup_{n → ∞} g(n) ≤ 4`. -/
theorem limsup_normalizedMaxRatio_le_four :
    Filter.limsup normalizedMaxRatio atTop ≤ 4 := by
  have hM0 : 0 ≤ offDiagRamseyLimSup := by linarith [half_le_offDiagRamseyLimSup]
  have hM2 : offDiagRamseyLimSup ≤ 2 := offDiagRamseyLimSup_le_two
  have hsq : offDiagRamseyLimSup ^ 2 ≤ 4 := by nlinarith
  exact limsup_normalizedMaxRatio_le.trans hsq

/-- Complete unconditional ordering of the Ramsey-to-ratio asymptotic invariants:
`1 / 4 ≤ L^2 ≤ liminf g(n) ≤ limsup g(n) = M^2 ≤ 4`. -/
theorem unconditional_ramsey_ratio_chain :
    (1 : ℝ) / 4 ≤ diagRamseyLimInf ^ 2 ∧
      diagRamseyLimInf ^ 2 ≤ Filter.liminf normalizedMaxRatio atTop ∧
      Filter.liminf normalizedMaxRatio atTop ≤ Filter.limsup normalizedMaxRatio atTop ∧
      Filter.limsup normalizedMaxRatio atTop = offDiagRamseyLimSup ^ 2 ∧
      offDiagRamseyLimSup ^ 2 ≤ 4 := by
  have hL : (1 : ℝ) / 2 ≤ diagRamseyLimInf := half_le_diagRamseyLimInf
  have hM0 : 0 ≤ offDiagRamseyLimSup := by linarith [half_le_offDiagRamseyLimSup]
  have hM2 : offDiagRamseyLimSup ≤ 2 := offDiagRamseyLimSup_le_two
  refine ⟨by nlinarith, diagRamseyLimInf_sq_le_liminf_normalizedMaxRatio,
    Filter.liminf_le_limsup isBoundedUnder_le_normalizedMaxRatio
      isBoundedUnder_ge_normalizedMaxRatio,
    limsup_normalizedMaxRatio_eq, by nlinarith⟩

/-- **Erdős's unconditional 1967 asymptotic bounds on `f(n)`**: there exist `err₁, err₂ = o(1)`
such that for every `n ≥ 2`,
`(1 / 4 + err₁ n) * (n / (log₂ n)^2) ≤ f(n) ≤ (4 + err₂ n) * (n / (log₂ n)^2)`. -/
theorem exists_isLittleO_erdos_bounds_maxChiOmegaRatio :
    ∃ err₁ err₂ : ℕ → ℝ,
      (err₁ =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      (err₂ =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        ((1 : ℝ) / 4 + err₁ n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤ maxChiOmegaRatio n ∧
          maxChiOmegaRatio n ≤ (4 + err₂ n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  obtain ⟨err₁, herr₁, hlb⟩ :=
    exists_isLittleO_le_maxChiOmegaRatio_of_le_liminf one_fourth_le_liminf_normalizedMaxRatio
  obtain ⟨err₂, herr₂, hub⟩ :=
    exists_isLittleO_maxChiOmegaRatio_le_of_limsup_le limsup_normalizedMaxRatio_le_four
  exact ⟨err₁, err₂, herr₁, herr₂, fun {n} hn ↦ ⟨hlb hn, hub hn⟩⟩

end UnconditionalErdosBounds

/-! ### 3. Improved Asymptotic Upper Bounds Under the GNNW Off-Diagonal Hypothesis -/

section ImprovedUpperBounds

/-- Under `SimpleGraph.GnnwOffDiagonalBoundHypothesis`, `limsup_{n → ∞} g(n) < 3.71943`. -/
theorem limsup_normalizedMaxRatio_lt_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    Filter.limsup normalizedMaxRatio atTop < 3.71943 :=
  limsup_normalizedMaxRatio_le.trans_lt (offDiagRamseyLimSup_sq_lt_of_gnnw hgnnw)

/-- Eventual strict inequality `f(n) < 3.71943 * (n / (log₂ n)^2)` under
`SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
theorem eventually_maxChiOmegaRatio_lt_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    ∀ᶠ n : ℕ in atTop,
      maxChiOmegaRatio n < 3.71943 * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hlt := limsup_normalizedMaxRatio_lt_of_gnnw hgnnw
  filter_upwards [eventually_ge_atTop 2,
    Filter.eventually_lt_of_limsup_lt hlt isBoundedUnder_le_normalizedMaxRatio] with n hn2 hn
  have hscale_pos : 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_pos (logb_two_nat_pos hn2))
  rw [maxChiOmegaRatio_eq_normalizedMaxRatio_mul hn2]
  exact mul_lt_mul_of_pos_right hn hscale_pos

/-- Explicit `o(1)` form of the improved upper bound `f(n) ≤ (3.71943 + o(1)) * (n / (log₂ n)^2)`
under `SimpleGraph.GnnwOffDiagonalBoundHypothesis`. -/
theorem exists_isLittleO_maxChiOmegaRatio_le_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        maxChiOmegaRatio n ≤ (3.71943 + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) :=
  exists_isLittleO_maxChiOmegaRatio_le_of_limsup_le (limsup_normalizedMaxRatio_lt_of_gnnw hgnnw).le

/-- Abstract headline statement (`maxratio.tex`, lines 110–112): under
`SimpleGraph.GnnwOffDiagonalBoundHypothesis`, there exists `c < 3.72` such that
`f(n) ≤ (c + o(1)) * (n / (log₂ n)^2)`. -/
theorem exists_lt_three_point_seven_two_isLittleO_maxChiOmegaRatio_le_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    ∃ c : ℝ, c < 3.72 ∧ ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        maxChiOmegaRatio n ≤ (c + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) :=
  ⟨3.71943, by norm_num, exists_isLittleO_maxChiOmegaRatio_le_of_gnnw hgnnw⟩

/-- Under `SimpleGraph.GnnwOffDiagonalBoundHypothesis` and
`SimpleGraph.WeakMultRamseyDiagonalConjecture`,
`limsup_{n → ∞} g(n) ≤ (log₂ (4 * exp (-0.14 / e)))^2`. -/
theorem limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis)
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) :
    Filter.limsup normalizedMaxRatio atTop ≤
      (Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1)))) ^ 2 := by
  have hDM : diagRamseyLimSup = offDiagRamseyLimSup :=
    diagRamseyLimSup_eq_offDiagRamseyLimSup hconj
  have hD0 : 0 ≤ diagRamseyLimSup :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      (half_le_diagRamseyLimInf.trans diagRamseyLimInf_le_diagRamseyLimSup)
  have hD_le : diagRamseyLimSup ≤ Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1))) := by
    rw [diagRamseyLimSup_def]
    exact hgnnw.limsup_logb_cliqueRamsey_diag_le
  have hsq : offDiagRamseyLimSup ^ 2 ≤
      (Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1)))) ^ 2 := by
    rw [← hDM]
    exact sq_le_sq' (by linarith) hD_le
  exact limsup_normalizedMaxRatio_le.trans hsq

/-- Under `SimpleGraph.GnnwOffDiagonalBoundHypothesis` and
`SimpleGraph.WeakMultRamseyDiagonalConjecture`, `limsup_{n → ∞} g(n) < 3.70831`. -/
theorem limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis)
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) :
    Filter.limsup normalizedMaxRatio atTop < 3.70831 :=
  (limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC hgnnw hconj).trans_lt
    logb_two_four_mul_exp_neg_gnnw_sq_lt

/-- Eventual strict inequality `f(n) < 3.70831 * (n / (log₂ n)^2)` under
`SimpleGraph.GnnwOffDiagonalBoundHypothesis` and
`SimpleGraph.WeakMultRamseyDiagonalConjecture`. -/
theorem eventually_maxChiOmegaRatio_lt_of_gnnw_of_weakMultRDC
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis)
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) :
    ∀ᶠ n : ℕ in atTop,
      maxChiOmegaRatio n < 3.70831 * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
  have hlt := limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC hgnnw hconj
  filter_upwards [eventually_ge_atTop 2,
    Filter.eventually_lt_of_limsup_lt hlt isBoundedUnder_le_normalizedMaxRatio] with n hn2 hn
  have hscale_pos : 0 < (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_pos (logb_two_nat_pos hn2))
  rw [maxChiOmegaRatio_eq_normalizedMaxRatio_mul hn2]
  exact mul_lt_mul_of_pos_right hn hscale_pos

/-- Explicit `o(1)` form of the conditional upper bound
`f(n) ≤ (3.70831 + o(1)) * (n / (log₂ n)^2)` under `SimpleGraph.GnnwOffDiagonalBoundHypothesis` and
`SimpleGraph.WeakMultRamseyDiagonalConjecture`. -/
theorem exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis)
    (hconj : SimpleGraph.WeakMultRamseyDiagonalConjecture) :
    ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        maxChiOmegaRatio n ≤ (3.70831 + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) :=
  exists_isLittleO_maxChiOmegaRatio_le_of_limsup_le
    (limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC hgnnw hconj).le

/-- Combined headline numerical upper bounds on `f(n)` under
`SimpleGraph.GnnwOffDiagonalBoundHypothesis`:
1. `f(n) ≤ (3.71943 + o(1)) * (n / (log₂ n)^2)` unconditionally with respect to Ramsey diagonal
   conjectures; and
2. `f(n) ≤ (3.70831 + o(1)) * (n / (log₂ n)^2)` if `SimpleGraph.WeakMultRamseyDiagonalConjecture`
   holds. -/
theorem maxChiOmegaRatio_upper_bounds_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    (∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        maxChiOmegaRatio n ≤ (3.71943 + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)) ∧
    (SimpleGraph.WeakMultRamseyDiagonalConjecture →
      ∃ err : ℕ → ℝ, (err =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ ⦃n : ℕ⦄, 2 ≤ n →
          maxChiOmegaRatio n ≤ (3.70831 + err n) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)) :=
  ⟨exists_isLittleO_maxChiOmegaRatio_le_of_gnnw hgnnw,
    exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC hgnnw⟩

end ImprovedUpperBounds

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- Intended-domain non-vacuity check for Erdős's greedy coloring bound
(`chromaticNumber_le_div_add_of_forall_induce_indepNum`): on the non-bipartite 5-cycle
`G : SimpleGraph (Fin 5)`, every induced subgraph on `≥ 3` vertices has independence number `≥ 2`,
`G` has chromatic number `3` and clique number `2`, and the greedy bound `3 ≤ 5 / 2 + 3` holds. -/
theorem exists_nonbipartite_greedy_coloring_witness :
    ∃ G : SimpleGraph (Fin 5),
      G.chromaticNumber.toNat = 3 ∧
      G.cliqueNum = 2 ∧
      (∀ S : Set (Fin 5), 3 ≤ S.ncard → (2 : ℝ) ≤ ((G.induce S).indepNum : ℝ)) ∧
      (G.chromaticNumber.toNat : ℝ) ≤ (Nat.card (Fin 5) : ℝ) / 2 + 3 := by
  classical
  let C5 : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  have hc2 : ¬ C5.Colorable 2 := by
    rintro ⟨c⟩
    have h01 : (c 0).1 ≠ (c 1).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h12 : (c 1).1 ≠ (c 2).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h23 : (c 2).1 ≠ (c 3).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h34 : (c 3).1 ≠ (c 4).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    have h40 : (c 4).1 ≠ (c 0).1 := Fin.val_ne_of_ne (c.valid (Or.inl (by decide)))
    omega
  have hc3 : C5.Colorable 3 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin 5 ↦
        if i.1 = 4 then (2 : Fin 3)
        else ⟨i.1 % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩) ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [C5] at hij ⊢
  have hchi : C5.chromaticNumber.toNat = 3 := by
    apply le_antisymm
    · have hle : C5.chromaticNumber ≤ ((3 : ℕ) : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc3
      rw [← chromaticNumber_toNat_eq C5] at hle
      exact Nat.cast_le.mp hle
    · have hlt : ¬ C5.chromaticNumber ≤ ((2 : ℕ) : ℕ∞) := by
        rwa [SimpleGraph.chromaticNumber_le_iff_colorable]
      have h3le : (3 : ℕ∞) ≤ C5.chromaticNumber := by
        rcases lt_or_ge (2 : ℕ∞) C5.chromaticNumber with h | h
        · exact Order.succ_le_of_lt h
        · exact (hlt h).elim
      rw [← chromaticNumber_toNat_eq C5] at h3le
      exact Nat.cast_le.mp h3le
  have hclq : C5.cliqueNum = 2 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := C5.exists_isNClique_cliqueNum
      by_contra! hgt
      have h3s : 3 ≤ s.card := by rw [hs.card_eq]; omega
      obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq h3s
      have ht : C5.IsClique (t : Set (Fin 5)) := hs.isClique.subset (by exact_mod_cast hts)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
      have h1 : C5.Adj a b := ht (by simp) (by simp) hab
      have h2 : C5.Adj a c := ht (by simp) (by simp) hac
      have h3 : C5.Adj b c := ht (by simp) (by simp) hbc
      simp only [C5] at h1 h2 h3
      omega
    · have h2 : C5.IsNClique 2 ({0, 1} : Finset (Fin 5)) := by
        rw [SimpleGraph.isNClique_iff]
        refine ⟨?_, by decide⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
        · exact (hxy rfl).elim
      simpa [h2.card_eq] using h2.isClique.card_le_cliqueNum
  have hind : ∀ S : Set (Fin 5), 3 ≤ S.ncard → (2 : ℝ) ≤ ((C5.induce S).indepNum : ℝ) := by
    intro S hS
    have hcard : 3 ≤ S.toFinset.card := by
      rwa [← Set.ncard_eq_toFinset_card']
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have haS : a ∈ S := Set.mem_toFinset.mp (hts (by simp))
    have hbS : b ∈ S := Set.mem_toFinset.mp (hts (by simp))
    have hcS : c ∈ S := Set.mem_toFinset.mp (hts (by simp))
    have hnot_all : ¬ C5.Adj a b ∨ ¬ C5.Adj a c ∨ ¬ C5.Adj b c := by
      by_contra! hall
      obtain ⟨h1, h2, h3⟩ := hall
      simp only [C5] at h1 h2 h3
      omega
    have hex : ∃ u v : S, u ≠ v ∧ ¬ (C5.induce S).Adj u v := by
      rcases hnot_all with hn1 | hn2 | hn3
      · exact ⟨⟨a, haS⟩, ⟨b, hbS⟩, fun h ↦ hab (congrArg Subtype.val h), hn1⟩
      · exact ⟨⟨a, haS⟩, ⟨c, hcS⟩, fun h ↦ hac (congrArg Subtype.val h), hn2⟩
      · exact ⟨⟨b, hbS⟩, ⟨c, hcS⟩, fun h ↦ hbc (congrArg Subtype.val h), hn3⟩
    obtain ⟨u, v, huv, hnadj⟩ := hex
    have hind2 : (C5.induce S).IsNIndepSet 2 ({u, v} : Finset S) := by
      rw [SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
      · exact (hxy rfl).elim
    have h2le : 2 ≤ (C5.induce S).indepNum := by
      simpa [hind2.card_eq] using hind2.isIndepSet.card_le_indepNum
    exact_mod_cast h2le
  exact ⟨C5, hchi, hclq, hind,
    chromaticNumber_le_div_add_of_forall_induce_indepNum C5 3 (by norm_num) hind⟩

/-- Sharpness of the hypothesis `2 ≤ n` in the unnormalized `f(n) ≤ (C + err n) * (n / (log₂ n)^2)`
inequality: at `n = 1`, `log₂ 1 = 0` causes `(1 : ℝ) / (Real.logb 2 1)^2 = 0` while `f(1) = 1`. -/
theorem not_maxChiOmegaRatio_one_le_mul_div_logb_sq (x : ℝ) :
    ¬ maxChiOmegaRatio 1 ≤ x * (((1 : ℕ) : ℝ) / (Real.logb 2 ((1 : ℕ) : ℝ)) ^ 2) := by
  simp

end NonVacuityAndSharpness

end Papers.arxiv_2512_16062
