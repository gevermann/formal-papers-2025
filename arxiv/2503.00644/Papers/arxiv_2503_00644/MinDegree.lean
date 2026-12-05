module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, "On the Ramsey–Turán Problem
   for 4-Cliques", arXiv:2503.00644, https://arxiv.org/abs/2503.00644, DOI:
   https://doi.org/10.1137/23m1619794. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Threshold Constants, Minimum-Degree Reduction, and Degree-Sum Bounds

This module formalizes the threshold constants, numerical inequalities, neighborhood degree-sum
observation, and minimal dense induced subgraph reduction for Csaba's quantitative
Regularity-lemma-free proof of the `K₄` Ramsey–Turán theorem (`arXiv:2503.00644`):

1. **Threshold constants**: `csabaNu`, `csabaGamma`, and `csabaN`, together with positivity,
   reciprocal identities, and square-root bridge inequalities (`ten_thousand_lt_sqrt_csabaN`,
   `csabaGamma_le_sqrt_two_mul_csabaGamma`).
2. **Numerical threshold bounds**: exponential-polynomial bounds comparing `csabaGamma` and
   `Real.sqrt (2 * csabaGamma)` against the quasi-randomness iteration factors in the proof
   (`alpha_lt_exp_mul_sq_and_lt_cube_of_le_csabaGamma`, `indepRatio_lt_exp_mul_sq_and_lt_cube`,
   `sqrt_two_mul_csabaGamma_lt_step1`, `sqrt_two_mul_csabaGamma_lt_step3`).
3. **`K₄`-free degree-sum bound and induced independence**: `indepNum_induce_le`,
   `exists_adj_in_finset_of_indepNum_lt_card`, and `degreeIn_add_degreeIn_le_card_add_indepNum`.
4. **Minimal dense subgraph and minimum-degree reduction**: `csabaEdgeThreshold`,
   `IsCsabaDenseSubset`, `minDenseSubset`, and `minDenseSubgraph`, proving vertex-count lower
   bounds, minimum degree at least `n₁ / 4`, preservation of the edge-threshold inequality, and
   the reduced independence-ratio bound `≤ Real.sqrt (2 * csabaGamma)`.

## Main declarations

- `Papers.arxiv_2503_00644.csabaNu`, `Papers.arxiv_2503_00644.csabaGamma`,
  `Papers.arxiv_2503_00644.csabaN`, `Papers.arxiv_2503_00644.csabaGamma_mul_csabaN`,
  `Papers.arxiv_2503_00644.ten_thousand_lt_sqrt_csabaN`.
- `Papers.arxiv_2503_00644.alpha_lt_exp_mul_sq_and_lt_cube_of_le_csabaGamma`,
  `Papers.arxiv_2503_00644.indepRatio_lt_exp_mul_sq_and_lt_cube`,
  `Papers.arxiv_2503_00644.alpha_lt_exp_mul_sq_of_le_sqrt_two_mul_csabaGamma`,
  `Papers.arxiv_2503_00644.alpha_lt_csabaNu_cube_of_le_sqrt_two_mul_csabaGamma`,
  `Papers.arxiv_2503_00644.sqrt_two_mul_csabaGamma_lt_step1`,
  `Papers.arxiv_2503_00644.sqrt_two_mul_csabaGamma_lt_step3`.
- `Papers.arxiv_2503_00644.indepNum_induce_le`,
  `Papers.arxiv_2503_00644.exists_adj_in_finset_of_indepNum_lt_card`,
  `Papers.arxiv_2503_00644.degreeIn_add_degreeIn_le_card_add_indepNum`,
  `Papers.arxiv_2503_00644.not_cliqueFree_four_of_indepNum_lt_two`.
- `Papers.arxiv_2503_00644.csabaEdgeThreshold`, `Papers.arxiv_2503_00644.IsCsabaDenseSubset`,
  `Papers.arxiv_2503_00644.minDenseSubset`, `Papers.arxiv_2503_00644.minDenseSubset_spec`,
  `Papers.arxiv_2503_00644.minDenseSubgraph`.
- `Papers.arxiv_2503_00644.IsCsabaDenseSubset.sqrt_indepNum_mul_card_div_two_lt_card`,
  `Papers.arxiv_2503_00644.sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card_minDenseSubset`,
  `Papers.arxiv_2503_00644.minDegree_and_edgeFinset_minDenseSubgraph`,
  `Papers.arxiv_2503_00644.indepRatio_minDenseSubgraph_le_sqrt_two_mul_csabaGamma`,
  `Papers.arxiv_2503_00644.sqrt_csabaN_lt_card_minDenseSubset`,
  `Papers.arxiv_2503_00644.cliqueFree_minDenseSubgraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.00644`):
- `\label{fottetel}` (parameter definitions): `csabaNu`, `csabaGamma`, `csabaN`.
- `\label{minifok}`, `\label{meret}` (Section 2.1):
  `IsCsabaDenseSubset.sqrt_indepNum_mul_card_div_two_lt_card`,
  `sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card_minDenseSubset`.
- `\label{minfok}` (Section 2.1): `minDenseSubset_spec`,
  `card_minDenseSubset_div_four_le_minDegree_minDenseSubgraph`,
  `csabaEdgeThreshold_lt_card_edgeFinset_minDenseSubgraph`,
  `minDegree_and_edgeFinset_minDenseSubgraph`,
  `indepRatio_minDenseSubgraph_le_sqrt_two_mul_csabaGamma`,
  `sqrt_csabaN_lt_card_minDenseSubset`.
- `\label{fokos}`: `degreeIn_add_degreeIn_le_card_add_indepNum`.
- `\label{kisalfa}`: `alpha_lt_exp_mul_sq_and_lt_cube_of_le_csabaGamma`,
  `indepRatio_lt_exp_mul_sq_and_lt_cube`,
  `alpha_lt_exp_mul_sq_of_le_sqrt_two_mul_csabaGamma`,
  `alpha_lt_csabaNu_cube_of_le_sqrt_two_mul_csabaGamma`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_00644

open Finset SimpleGraph

/-! ### 1. Quantitative Ramsey–Turán Threshold Constants -/

/-- The constant `ν = 1 / 500` in Csaba's quantitative `K₄` Ramsey–Turán theorem. -/
noncomputable def csabaNu : ℝ := 1 / 500

theorem csabaNu_def : csabaNu = 1 / 500 := rfl

/-- `csabaNu` is strictly positive. -/
theorem csabaNu_pos : 0 < csabaNu := by
  rw [csabaNu_def]
  norm_num

/-- The independence-ratio threshold `γ = exp(-10 log(1 / ν) / ν)` in Csaba's quantitative `K₄`
Ramsey–Turán theorem. -/
noncomputable def csabaGamma : ℝ :=
  Real.exp (-10 * Real.log (1 / csabaNu) / csabaNu)

theorem csabaGamma_def :
    csabaGamma = Real.exp (-10 * Real.log (1 / csabaNu) / csabaNu) := rfl

/-- `csabaGamma` is strictly positive. -/
theorem csabaGamma_pos : 0 < csabaGamma := by
  rw [csabaGamma_def]
  exact Real.exp_pos _

/-- The vertex-count threshold `N = exp(10 log(1 / ν) / ν)` in Csaba's quantitative `K₄`
Ramsey–Turán theorem. -/
noncomputable def csabaN : ℝ :=
  Real.exp (10 * Real.log (1 / csabaNu) / csabaNu)

theorem csabaN_def :
    csabaN = Real.exp (10 * Real.log (1 / csabaNu) / csabaNu) := rfl

/-- `csabaN` is strictly positive. -/
theorem csabaN_pos : 0 < csabaN := by
  rw [csabaN_def]
  exact Real.exp_pos _

private lemma one_div_csabaNu : 1 / csabaNu = 500 := by
  rw [csabaNu_def]
  norm_num

private lemma two_div_csabaNu : 2 / csabaNu = 1000 := by
  rw [csabaNu_def]
  norm_num

private lemma div_csabaNu_eq_mul (x : ℝ) : x / csabaNu = 500 * x := by
  rw [csabaNu_def]
  ring

private lemma six_lt_log_one_div_csabaNu : 6 < Real.log (1 / csabaNu) := by
  rw [one_div_csabaNu, ← Real.log_exp 6]
  refine Real.log_lt_log (Real.exp_pos 6) ?_
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    simpa using Real.exp_nat_mul 1 6
  have hlt : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : Real.exp 1 ^ 6 < (2.7183 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hlt (Real.exp_pos 1).le (by decide)
  rw [hexp6]
  exact hpow.trans (by norm_num)

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 :=
  Real.log_two_lt_d9.trans (by norm_num)

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_step_ratio_lt : Real.log (2 / (1 / 4 - csabaNu)) < 11 / 5 := by
  have hrat : 2 / (1 / 4 - csabaNu) = 250 / 31 := by
    rw [csabaNu_def]
    norm_num
  rw [hrat]
  have hgt : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (250 / 31 : ℝ) ^ 5 < Real.exp 11 := by
    have hexp11 : Real.exp 11 = Real.exp 1 ^ 11 := by
      simpa using Real.exp_nat_mul 1 11
    have h1 : (2.7182 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    rw [hexp11]
    exact lt_trans (by norm_num) h1
  have hlog : 5 * Real.log (250 / 31) < 11 := by
    have hlp : Real.log ((250 / 31 : ℝ) ^ 5) < Real.log (Real.exp 11) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlp
    exact_mod_cast hlp
  linarith

private lemma thirty_thousand_lt_csaba_exponent :
    30000 < 10 * Real.log (1 / csabaNu) / csabaNu := by
  rw [div_csabaNu_eq_mul]
  linarith [six_lt_log_one_div_csabaNu]

/-- The vertex-count threshold `csabaN` is strictly greater than `1`. -/
theorem one_lt_csabaN : 1 < csabaN := by
  rw [csabaN_def, Real.one_lt_exp_iff]
  linarith [thirty_thousand_lt_csaba_exponent]

/-- `csabaGamma` and `csabaN` are multiplicative inverses. -/
theorem csabaGamma_mul_csabaN : csabaGamma * csabaN = 1 := by
  rw [csabaGamma_def, csabaN_def, ← Real.exp_add]
  have hsum : -10 * Real.log (1 / csabaNu) / csabaNu +
      10 * Real.log (1 / csabaNu) / csabaNu = 0 := by ring
  rw [hsum, Real.exp_zero]

/-- `csabaGamma` equals `csabaN⁻¹`. -/
theorem csabaGamma_eq_inv_csabaN : csabaGamma = csabaN⁻¹ :=
  eq_inv_of_mul_eq_one_left csabaGamma_mul_csabaN

/-- `csabaGamma` is strictly less than `1 / 3`. -/
theorem csabaGamma_lt_one_third : csabaGamma < 1 / 3 := by
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have hexp : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul 1 2
    have hgt : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    rw [hexp]
    nlinarith
  have hlt : csabaGamma < Real.exp (-2) := by
    rw [csabaGamma_def]
    refine Real.exp_lt_exp.mpr ?_
    have hneg : -10 * Real.log (1 / csabaNu) / csabaNu =
        -(10 * Real.log (1 / csabaNu) / csabaNu) := by ring
    linarith [thirty_thousand_lt_csaba_exponent, hneg]
  rw [Real.exp_neg] at hlt
  have hinv : (Real.exp 2)⁻¹ < 1 / 3 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hexp2
  exact hlt.trans hinv

/-- `csabaGamma` is strictly less than `1 / 2`. -/
theorem csabaGamma_lt_one_half : csabaGamma < 1 / 2 :=
  csabaGamma_lt_one_third.trans (by norm_num)

/-- `csabaGamma` is at most `Real.sqrt (2 * csabaGamma)`. -/
theorem csabaGamma_le_sqrt_two_mul_csabaGamma :
    csabaGamma ≤ Real.sqrt (2 * csabaGamma) :=
  Real.le_sqrt_of_sq_le (by nlinarith [csabaGamma_pos, csabaGamma_lt_one_half])

/-- `Real.sqrt csabaN` is at most `csabaN`. -/
theorem sqrt_csabaN_le_csabaN : Real.sqrt csabaN ≤ csabaN :=
  Real.sqrt_le_iff.mpr ⟨csabaN_pos.le, by nlinarith [one_lt_csabaN]⟩

/-- `Real.sqrt csabaN` exceeds `10000`. -/
theorem ten_thousand_lt_sqrt_csabaN : (10000 : ℝ) < Real.sqrt csabaN := by
  rw [Real.lt_sqrt (by norm_num)]
  have hpow : (10000 : ℝ) ^ 2 < Real.exp 27 := by
    have hexp27 : Real.exp 27 = Real.exp 1 ^ 27 := by simpa using Real.exp_nat_mul 1 27
    have h2 : (2 : ℝ) ^ 27 < Real.exp 1 ^ 27 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
    rw [hexp27]
    exact lt_trans (by norm_num) h2
  have hexp : Real.exp 27 < csabaN := by
    rw [csabaN_def]
    exact Real.exp_lt_exp.mpr (by linarith [thirty_thousand_lt_csaba_exponent])
  exact hpow.trans hexp

/-! ### 2. Numerical Threshold Inequalities -/

private lemma sqrt_two_mul_csabaGamma_eq_exp :
    Real.sqrt (2 * csabaGamma) =
      Real.exp (Real.log 2 / 2 - 5 * Real.log (1 / csabaNu) / csabaNu) := by
  have h2 : 2 * csabaGamma =
      Real.exp (Real.log 2 - 10 * Real.log (1 / csabaNu) / csabaNu) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), csabaGamma_def]
    ring_nf
  rw [h2]
  have hsq : Real.exp (Real.log 2 / 2 - 5 * Real.log (1 / csabaNu) / csabaNu) ^ 2 =
      Real.exp (Real.log 2 - 10 * Real.log (1 / csabaNu) / csabaNu) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

private lemma log_two_div_csabaNu_eq :
    Real.log (2 / csabaNu) = Real.log 2 + Real.log (1 / csabaNu) := by
  rw [two_div_csabaNu, one_div_csabaNu, show (1000 : ℝ) = 2 * 500 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]

private lemma exp_neg_log_two_div_csabaNu_mul_sq_lt_cube :
    Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 < csabaNu ^ 3 := by
  have hnu_pos := csabaNu_pos
  have hexp_lt : Real.exp (-Real.log (2 / csabaNu) / csabaNu) < csabaNu := by
    have hnu_exp : csabaNu = Real.exp (-Real.log (1 / csabaNu)) := by
      rw [Real.exp_neg, Real.exp_log (by rw [one_div_csabaNu]; norm_num), one_div, inv_inv]
    conv_rhs => rw [hnu_exp]
    rw [Real.exp_lt_exp, log_two_div_csabaNu_eq]
    have hL := six_lt_log_one_div_csabaNu
    have hlog2 := log_two_pos
    generalize Real.log (1 / csabaNu) = L at hL ⊢
    rw [csabaNu_def]
    linarith
  have hsq_pos : 0 < csabaNu ^ 2 := sq_pos_of_pos hnu_pos
  nlinarith

private lemma sqrt_two_mul_csabaGamma_lt_exp_mul_sq :
    Real.sqrt (2 * csabaGamma) <
      Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 := by
  have hsq_exp : csabaNu ^ 2 = Real.exp (-2 * Real.log (1 / csabaNu)) := by
    have hinv : csabaNu ^ 2 = ((1 / csabaNu) ^ 2)⁻¹ := by
      rw [one_div, inv_pow, inv_inv]
    rw [hinv, ← Real.exp_log (show 0 < (1 / csabaNu) ^ 2 by rw [one_div_csabaNu]; norm_num),
      ← Real.exp_neg, Real.log_pow]
    congr 1
    ring
  rw [sqrt_two_mul_csabaGamma_eq_exp, hsq_exp, ← Real.exp_add, Real.exp_lt_exp,
    log_two_div_csabaNu_eq]
  have hL := six_lt_log_one_div_csabaNu
  have hlog2 := log_two_lt_three_fourths
  have hlog2_pos := log_two_pos
  generalize Real.log (1 / csabaNu) = L at hL ⊢
  rw [csabaNu_def]
  linarith

/-- Any real `α ≤ Real.sqrt (2 * csabaGamma)` is strictly less than
`exp(-log(2 / ν) / ν) * ν²`. -/
theorem alpha_lt_exp_mul_sq_of_le_sqrt_two_mul_csabaGamma {α : ℝ}
    (hα : α ≤ Real.sqrt (2 * csabaGamma)) :
    α < Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 :=
  hα.trans_lt sqrt_two_mul_csabaGamma_lt_exp_mul_sq

/-- Any real `α ≤ Real.sqrt (2 * csabaGamma)` is strictly less than `ν³`. -/
theorem alpha_lt_csabaNu_cube_of_le_sqrt_two_mul_csabaGamma {α : ℝ}
    (hα : α ≤ Real.sqrt (2 * csabaGamma)) :
    α < csabaNu ^ 3 :=
  (alpha_lt_exp_mul_sq_of_le_sqrt_two_mul_csabaGamma hα).trans
    exp_neg_log_two_div_csabaNu_mul_sq_lt_cube

/-- Any real `α ≤ csabaGamma` satisfies `α < exp(-log(2 / ν) / ν) * ν² < ν³`. -/
theorem alpha_lt_exp_mul_sq_and_lt_cube_of_le_csabaGamma {α : ℝ} (hα : α ≤ csabaGamma) :
    α < Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 ∧
      Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 < csabaNu ^ 3 :=
  ⟨alpha_lt_exp_mul_sq_of_le_sqrt_two_mul_csabaGamma
      (hα.trans csabaGamma_le_sqrt_two_mul_csabaGamma),
    exp_neg_log_two_div_csabaNu_mul_sq_lt_cube⟩

/-- For any finite graph `G` with independence ratio `(G.indepNum : ℝ) / Fintype.card V ≤ γ`,
the independence ratio satisfies `(G.indepNum : ℝ) / Fintype.card V < exp(-log(2/ν)/ν) ν² < ν³`. -/
theorem indepRatio_lt_exp_mul_sq_and_lt_cube {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ csabaGamma) :
    (G.indepNum : ℝ) / Fintype.card V <
        Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 ∧
      Real.exp (-Real.log (2 / csabaNu) / csabaNu) * csabaNu ^ 2 < csabaNu ^ 3 :=
  alpha_lt_exp_mul_sq_and_lt_cube_of_le_csabaGamma hα

/-- Upper bound on `Real.sqrt (2 * csabaGamma)` against the quasi-randomness shrinkage factor
with multiplier `ν / 2`. -/
theorem sqrt_two_mul_csabaGamma_lt_step1 :
    Real.sqrt (2 * csabaGamma) <
      Real.exp (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) *
        (csabaNu / 2) := by
  have hhalf_exp : csabaNu / 2 = Real.exp (-Real.log (2 / csabaNu)) := by
    rw [Real.exp_neg, Real.exp_log (by rw [two_div_csabaNu]; norm_num), csabaNu_def]
    norm_num
  rw [sqrt_two_mul_csabaGamma_eq_exp, hhalf_exp, ← Real.exp_add, Real.exp_lt_exp]
  have hL := six_lt_log_one_div_csabaNu
  have hlog2 := log_two_lt_three_fourths
  have hlog2_pos := log_two_pos
  have hstep := log_step_ratio_lt
  have h2nu_lt : Real.log (2 / csabaNu) < 9 / 8 * Real.log (1 / csabaNu) := by
    rw [log_two_div_csabaNu_eq]
    linarith
  have h2nu_pos : 0 < Real.log (2 / csabaNu) := by
    rw [log_two_div_csabaNu_eq]
    linarith
  have hprod : Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) <
      99 / 40 * Real.log (1 / csabaNu) := by
    have h1 : Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) <
        Real.log (2 / csabaNu) * (11 / 5) :=
      mul_lt_mul_of_pos_left hstep h2nu_pos
    linarith
  have hassoc :
      -2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) =
        -2 * (Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu))) := by ring
  rw [hassoc]
  generalize Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) = P at hprod ⊢
  generalize Real.log (2 / csabaNu) = M at h2nu_lt h2nu_pos ⊢
  generalize Real.log (1 / csabaNu) = L at hL h2nu_lt hprod ⊢
  rw [csabaNu_def]
  linarith

/-- Upper bound on `Real.sqrt (2 * csabaGamma)` against the quasi-randomness shrinkage factor
with multiplier `1 / 3`. -/
theorem sqrt_two_mul_csabaGamma_lt_step3 :
    Real.sqrt (2 * csabaGamma) <
      Real.exp (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) *
        (1 / 3) := by
  refine sqrt_two_mul_csabaGamma_lt_step1.trans ?_
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [csabaNu_def]
  norm_num

/-! ### 3. Induced Independence and `K₄`-Free Degree-Sum Bound -/

/-- Passing to an induced subgraph does not increase the independence number. -/
theorem indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).indepNum ≤ G.indepNum := by
  obtain ⟨t, ht⟩ := (G.induce s).exists_isNIndepSet_indepNum
  have hmap : G.IsIndepSet (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ht.isIndepSet hx' hy' (Subtype.coe_ne_coe.mp hne) hadj
  simpa [ht.card_eq] using hmap.card_le_indepNum

/-- Every finite vertex subset with cardinality strictly exceeding `G.indepNum` contains at least
one pair of adjacent vertices. -/
theorem exists_adj_in_finset_of_indepNum_lt_card {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (h : G.indepNum < #S) : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  by_contra! hadj
  have hind : G.IsIndepSet (S : Set V) := fun u hu v hv _ ↦ hadj u hu v hv
  exact h.not_ge hind.card_le_indepNum

/-- In a `K₄`-free finite graph `F`, the inner degrees of any two adjacent vertices `u` and `v`
into any vertex subset `S` sum to at most `#S + F.indepNum`. -/
theorem degreeIn_add_degreeIn_le_card_add_indepNum {V : Type*} [Finite V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.CliqueFree 4) (S : Finset V)
    {u v : V} (huv : F.Adj u v) :
    F.degreeIn S u + F.degreeIn S v ≤ #S + F.indepNum := by
  classical
  let U : Finset V := F.neighborFinsetIn S u
  let W : Finset V := F.neighborFinsetIn S v
  let T : Finset V := U ∩ W
  have hcard_union : #(U ∪ W) ≤ #S :=
    Finset.card_le_card (Finset.union_subset (F.neighborFinsetIn_subset S u)
      (F.neighborFinsetIn_subset S v))
  have hsum : #(U ∪ W) + #T = F.degreeIn S u + F.degreeIn S v := by
    rw [F.degreeIn_def S u, F.degreeIn_def S v]
    exact Finset.card_union_add_card_inter U W
  have hind : F.IsIndepSet (T : Set V) := by
    intro w₁ hw₁ w₂ hw₂ hw₁₂ hadj
    rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinsetIn, mem_neighborFinsetIn] at hw₁ hw₂
    have huw₁ : F.Adj u w₁ := hw₁.1.2
    have hvw₁ : F.Adj v w₁ := hw₁.2.2
    have huw₂ : F.Adj u w₂ := hw₂.1.2
    have hvw₂ : F.Adj v w₂ := hw₂.2.2
    let K : Finset V := {u, v, w₁, w₂}
    have huv_ne : u ≠ v := huv.ne
    have huw₁_ne : u ≠ w₁ := huw₁.ne
    have huw₂_ne : u ≠ w₂ := huw₂.ne
    have hvw₁_ne : v ≠ w₁ := hvw₁.ne
    have hvw₂_ne : v ≠ w₂ := hvw₂.ne
    have hKcard : #K = 4 := by
      simp [K, huv_ne, huw₁_ne, huw₂_ne, hvw₁_ne, hvw₂_ne, hw₁₂]
    have hKclique : F.IsClique (K : Set V) := by
      intro x hx y hy hxy
      simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huw₁
      · exact huw₂
      · exact huv.symm
      · exact (hxy rfl).elim
      · exact hvw₁
      · exact hvw₂
      · exact huw₁.symm
      · exact hvw₁.symm
      · exact (hxy rfl).elim
      · exact hadj
      · exact huw₂.symm
      · exact hvw₂.symm
      · exact hadj.symm
      · exact (hxy rfl).elim
    exact hF K ⟨hKclique, hKcard⟩
  have hT : #T ≤ F.indepNum := hind.card_le_indepNum
  omega

/-- Every finite graph on at least `4` vertices with independence number strictly less than `2`
contains a `4`-clique. -/
theorem not_cliqueFree_four_of_indepNum_lt_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 4 ≤ Fintype.card V) (hind : G.indepNum < 2) : ¬G.CliqueFree 4 := by
  classical
  have hadj_all : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    by_contra hnot
    let T : Finset V := {u, v}
    have hTind : G.IsIndepSet (T : Set V) := by
      intro x hx y hy hxy
      simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnot
      · exact fun h ↦ hnot h.symm
      · exact (hxy rfl).elim
    have hcard : #T = 2 := Finset.card_pair huv
    have hle : 2 ≤ G.indepNum := hcard ▸ hTind.card_le_indepNum
    omega
  obtain ⟨K, -, hKcard⟩ := Finset.exists_subset_card_eq hn
  intro hcf
  exact hcf K ⟨fun x _ y _ hxy ↦ hadj_all x y hxy, hKcard⟩

/-! ### 4. Minimal Dense Subgraph and Minimum-Degree Reduction -/

/-- The Ramsey–Turán edge threshold `((k² + k) / 8) + ((α - α²) n² / 2)` for a `k`-vertex induced
subgraph inside an `n`-vertex host graph with independence ratio `α`. -/
noncomputable def csabaEdgeThreshold (n : ℕ) (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2 + k) / 8 + (α - α ^ 2) * (n : ℝ) ^ 2 / 2

theorem csabaEdgeThreshold_def (n : ℕ) (α : ℝ) (k : ℕ) :
    csabaEdgeThreshold n α k = ((k : ℝ) ^ 2 + k) / 8 + (α - α ^ 2) * (n : ℝ) ^ 2 / 2 := rfl

@[simp, grind =]
theorem csabaEdgeThreshold_zero_right (n : ℕ) (α : ℝ) :
    csabaEdgeThreshold n α 0 = (α - α ^ 2) * (n : ℝ) ^ 2 / 2 := by
  rw [csabaEdgeThreshold_def]
  norm_num

/-- A vertex subset `S` of a finite graph `G` is dense relative to Csaba's edge threshold if
`G.induce S` has strictly more than `csabaEdgeThreshold (Fintype.card V) (α(G) / n) #S` edges. -/
def IsCsabaDenseSubset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V) #S <
    (#(G.induce (S : Set V)).edgeFinset : ℝ)

theorem isCsabaDenseSubset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    IsCsabaDenseSubset G S ↔
      csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V) #S <
        (#(G.induce (S : Set V)).edgeFinset : ℝ) := Iff.rfl

@[simp, grind =]
theorem isCsabaDenseSubset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} :
    IsCsabaDenseSubset G S ↔
      csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V) #S <
        (#(G.induce (S : Set V)).edgeFinset : ℝ) := Iff.rfl

private lemma card_edgeFinset_congr {W : Type*} (H : SimpleGraph W)
    (h₁ h₂ : Fintype H.edgeSet) :
    (@edgeFinset W H h₁).card = (@edgeFinset W H h₂).card := by
  rw [Subsingleton.elim h₁ h₂]

private lemma isCsabaDenseSubset_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) (S : Finset V) :
    @IsCsabaDenseSubset V _ G d₁ S ↔ @IsCsabaDenseSubset V _ G d₂ S := by
  simp only [isCsabaDenseSubset_iff]
  rw [card_edgeFinset_congr (G.induce (S : Set V))]

private lemma card_edgeFinset_induce_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset = #G.edgeFinset := by
  have h1 := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce Finset.univ
  simp only [degreeIn_univ] at h1
  have h2 := G.sum_degrees_eq_twice_card_edges
  omega

/-- `Finset.univ` is dense in `G` if and only if `#G.edgeFinset` exceeds Csaba's edge threshold
at `k = Fintype.card V`. -/
theorem isCsabaDenseSubset_univ_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsCsabaDenseSubset G Finset.univ ↔
      csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
        (Fintype.card V) < #G.edgeFinset := by
  rw [isCsabaDenseSubset_iff, Finset.card_univ, card_edgeFinset_induce_univ]

private lemma indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  rw [← G.cliqueNum_compl, ← Nat.card_eq_fintype_card]
  exact Gᶜ.cliqueNum_le_natCard

private lemma indepRatio_nonneg_and_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ (G.indepNum : ℝ) / Fintype.card V ∧ (G.indepNum : ℝ) / Fintype.card V ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast indepNum_le_card G

private lemma csabaEdgeThreshold_indepRatio_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    0 ≤ csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V) k := by
  obtain ⟨h0, h1⟩ := indepRatio_nonneg_and_le_one G
  rw [csabaEdgeThreshold_def]
  have hterm1 : 0 ≤ ((k : ℝ) ^ 2 + k) / 8 := by positivity
  have hsub : 0 ≤ (G.indepNum : ℝ) / Fintype.card V -
      ((G.indepNum : ℝ) / Fintype.card V) ^ 2 := by nlinarith
  have hterm2 : 0 ≤ ((G.indepNum : ℝ) / Fintype.card V -
      ((G.indepNum : ℝ) / Fintype.card V) ^ 2) * (Fintype.card V : ℝ) ^ 2 / 2 := by
    positivity
  linarith

private lemma two_mul_card_edgeFinset_le_card_mul_pred {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * #H.edgeFinset ≤ Fintype.card W * (Fintype.card W - 1) := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  rcases isEmpty_or_nonempty W with hE | hNE
  · simp
  · calc
      ∑ v : W, H.degree v ≤ ∑ _v : W, (Fintype.card W - 1) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hlt : H.degree v < Fintype.card W := H.degree_lt_card_verts v
        omega
      _ = Fintype.card W * (Fintype.card W - 1) := by simp

/-- Every subset satisfying `IsCsabaDenseSubset` has at least `2` vertices. -/
theorem IsCsabaDenseSubset.two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : IsCsabaDenseSubset G S) : 2 ≤ #S := by
  by_contra hlt
  have hcard_coe : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hedge0 : #(G.induce (S : Set V)).edgeFinset = 0 := by
    have h2 := two_mul_card_edgeFinset_le_card_mul_pred (G.induce (S : Set V))
    rw [hcard_coe] at h2
    have h01 : #S = 0 ∨ #S = 1 := by omega
    have hmul0 : #S * (#S - 1) = 0 := by
      rcases h01 with h | h <;> simp [h]
    omega
  have hnonneg := csabaEdgeThreshold_indepRatio_nonneg G #S
  rw [isCsabaDenseSubset_iff, hedge0, Nat.cast_zero] at hS
  linarith

/-- Every subset satisfying `IsCsabaDenseSubset` is nonempty. -/
theorem IsCsabaDenseSubset.nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : IsCsabaDenseSubset G S) : S.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hS.two_le_card)

/-- For every finite graph `G`, there exists a vertex subset `V₁` that is a minimum-cardinality
subset satisfying `IsCsabaDenseSubset G` whenever `G` exceeds Csaba's edge threshold. -/
theorem exists_minDenseSubset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ V₁ : Finset V, ∀ [DecidableRel G.Adj],
      csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
        (Fintype.card V) < #G.edgeFinset →
      IsCsabaDenseSubset G V₁ ∧ ∀ S : Finset V, IsCsabaDenseSubset G S → #V₁ ≤ #S := by
  classical
  let d₀ : DecidableRel G.Adj := Classical.decRel G.Adj
  let denseSets : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ @IsCsabaDenseSubset V _ G d₀ S
  by_cases hne : denseSets.Nonempty
  · obtain ⟨V₁, hV₁_mem, hV₁_min⟩ := Finset.exists_min_image denseSets Finset.card hne
    have hV₁_d₀ : @IsCsabaDenseSubset V _ G d₀ V₁ := (Finset.mem_filter.mp hV₁_mem).2
    refine ⟨V₁, ?_⟩
    intro inst _
    refine ⟨(isCsabaDenseSubset_congr G d₀ inst V₁).mp hV₁_d₀, fun S hS ↦ hV₁_min S ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (isCsabaDenseSubset_congr G inst d₀ S).mp hS⟩
  · refine ⟨Finset.univ, ?_⟩
    intro inst he
    have huniv_inst : @IsCsabaDenseSubset V _ G inst Finset.univ :=
      (@isCsabaDenseSubset_univ_iff V _ G inst).mpr he
    have huniv : @IsCsabaDenseSubset V _ G d₀ Finset.univ :=
      (isCsabaDenseSubset_congr G inst d₀ Finset.univ).mp huniv_inst
    exact (hne ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩).elim

/-- A minimum-cardinality vertex subset `V₁ ⊆ V` satisfying `IsCsabaDenseSubset G V₁` when
`Finset.univ` is dense. -/
noncomputable def minDenseSubset {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  (exists_minDenseSubset G).choose

/-- The subgraph `G₁ = G[V₁]` induced on `minDenseSubset G`. -/
noncomputable abbrev minDenseSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SimpleGraph (minDenseSubset G : Set V) :=
  G.induce (minDenseSubset G : Set V)

/-- Whenever `G` exceeds Csaba's edge threshold, `minDenseSubset G` is a minimum-cardinality
subset satisfying `IsCsabaDenseSubset G`. -/
theorem minDenseSubset_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset) :
    IsCsabaDenseSubset G (minDenseSubset G) ∧
      ∀ S : Finset V, IsCsabaDenseSubset G S → #(minDenseSubset G) ≤ #S :=
  (exists_minDenseSubset G).choose_spec he

/-- Whenever `G` exceeds Csaba's edge threshold, `minDenseSubset G` is nonempty. -/
theorem nonempty_minDenseSubset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset) :
    (minDenseSubset G).Nonempty :=
  (minDenseSubset_spec G he).1.nonempty

/-- Whenever `G` exceeds Csaba's edge threshold, the vertex type `(minDenseSubset G : Set V)` of
`minDenseSubgraph G` is nonempty. -/
theorem nonempty_coe_minDenseSubset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset) :
    Nonempty (minDenseSubset G : Set V) :=
  (nonempty_minDenseSubset he).coe_sort

/-- If `G` is `k`-clique-free, then `minDenseSubgraph G` is `k`-clique-free. -/
theorem cliqueFree_minDenseSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree k) : (minDenseSubgraph G).CliqueFree k := by
  intro t ht
  refine h (t.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simp [ht.card_eq]⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact ht.isClique hx' hy' (Subtype.coe_ne_coe.mp hxy)

/-- Any subset `V₁` satisfying `IsCsabaDenseSubset G V₁` in a graph with independence ratio
`0 < α < 1 / 2` has strictly more than `Real.sqrt (G.indepNum * Fintype.card V / 2)` vertices. -/
theorem IsCsabaDenseSubset.sqrt_indepNum_mul_card_div_two_lt_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ : Finset V} (hV₁ : IsCsabaDenseSubset G V₁)
    (hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V)
    (hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2) :
    Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) < #V₁ := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    by_contra! hle
    have h0 : (Fintype.card V : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, div_zero] at hα_pos
    exact lt_irrefl 0 hα_pos
  set n : ℝ := (Fintype.card V : ℝ)
  set α : ℝ := (G.indepNum : ℝ) / n
  have hαn : α * n = G.indepNum := div_mul_cancel₀ _ hn_pos.ne'
  have hquad : (G.indepNum : ℝ) * n / 4 < (α - α ^ 2) * n ^ 2 / 2 := by
    have h1 : α / 2 < α - α ^ 2 := by nlinarith
    have h2 : α / 2 * (n ^ 2 / 2) < (α - α ^ 2) * (n ^ 2 / 2) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : α / 2 * (n ^ 2 / 2) = α * n * n / 4 := by ring
    rw [hαn] at h3
    linarith
  have hk_nonneg : (0 : ℝ) ≤ ((#V₁ : ℝ) ^ 2 + #V₁) / 8 := by positivity
  have hedge_gt : (G.indepNum : ℝ) * n / 4 < (#(G.induce (V₁ : Set V)).edgeFinset : ℝ) := by
    have hd := isCsabaDenseSubset_iff.mp hV₁
    rw [csabaEdgeThreshold_def] at hd
    linarith
  have hedge_le : (#(G.induce (V₁ : Set V)).edgeFinset : ℝ) ≤ (#V₁ : ℝ) ^ 2 / 2 := by
    have h2 := two_mul_card_edgeFinset_le_card_mul_pred (G.induce (V₁ : Set V))
    have hcard_V1 : Fintype.card (V₁ : Set V) = #V₁ := Fintype.card_coe V₁
    rw [hcard_V1] at h2
    have hprod : #V₁ * (#V₁ - 1) ≤ #V₁ ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left #V₁ (Nat.sub_le #V₁ 1)
    have hnat : 2 * #(G.induce (V₁ : Set V)).edgeFinset ≤ #V₁ ^ 2 := h2.trans hprod
    have hreal : (2 : ℝ) * (#(G.induce (V₁ : Set V)).edgeFinset : ℝ) ≤ (#V₁ : ℝ) ^ 2 := by
      exact_mod_cast hnat
    linarith
  have hsq : (G.indepNum : ℝ) * n / 2 < (#V₁ : ℝ) ^ 2 := by linarith
  have hV1_pos : (0 : ℝ) < #V₁ := by exact_mod_cast Finset.card_pos.mpr hV₁.nonempty
  exact Real.sqrt_lt' hV1_pos |>.mpr hsq

/-- For any subset `V₁` satisfying `IsCsabaDenseSubset G V₁` in a graph on `n ≥ csabaN` vertices
with `0 < α < 1 / 2`, `#V₁` strictly exceeds `Real.sqrt (G.indepNum * Fintype.card V / 2)`, which
in turn is at least `Real.sqrt (G.indepNum * csabaN / 2)`. -/
theorem IsCsabaDenseSubset.sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ : Finset V}
    (hV₁ : IsCsabaDenseSubset G V₁) (hN : csabaN ≤ Fintype.card V)
    (hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V)
    (hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2) :
    Real.sqrt ((G.indepNum : ℝ) * csabaN / 2) ≤
        Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) ∧
      Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) < #V₁ := by
  refine ⟨Real.sqrt_le_sqrt ?_, hV₁.sqrt_indepNum_mul_card_div_two_lt_card hα_pos hα_lt⟩
  have hind_nonneg : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  nlinarith

/-- Whenever `G` exceeds Csaba's edge threshold and satisfies `0 < α < 1 / 2`, the minimal dense
subset `minDenseSubset G` has strictly more than `Real.sqrt (G.indepNum * Fintype.card V / 2)`
vertices. -/
theorem sqrt_indepNum_mul_card_div_two_lt_card_minDenseSubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V)
    (hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2) :
    Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) < #(minDenseSubset G) :=
  (minDenseSubset_spec G he).1.sqrt_indepNum_mul_card_div_two_lt_card hα_pos hα_lt

/-- Whenever `G` has `n ≥ csabaN` vertices, `0 < α < 1 / 2`, and exceeds Csaba's edge threshold,
`#(minDenseSubset G)` strictly exceeds `Real.sqrt (G.indepNum * Fintype.card V / 2)`, which is at
least `Real.sqrt (G.indepNum * csabaN / 2)`. -/
theorem sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card_minDenseSubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hN : csabaN ≤ Fintype.card V)
    (hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V)
    (hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2) :
    Real.sqrt ((G.indepNum : ℝ) * csabaN / 2) ≤
        Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) ∧
      Real.sqrt ((G.indepNum : ℝ) * Fintype.card V / 2) < #(minDenseSubset G) :=
  (minDenseSubset_spec G he).1.sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card hN hα_pos hα_lt

private lemma card_edgeFinset_induce_eq_erase_add_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} (v : (X : Set V)) :
    #(G.induce (X : Set V)).edgeFinset =
      #(G.induce ((X.erase v.1 : Finset V) : Set V)).edgeFinset +
        (G.induce (X : Set V)).degree v := by
  have hsumX := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X
  have hsumEr := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce (X.erase v.1)
  have hdegv : G.degreeIn X v.1 = (G.induce (X : Set V)).degree v :=
    G.degreeIn_eq_degree_induce v.2
  have hsplit_sum : ∑ u ∈ X, G.degreeIn X u =
      G.degreeIn X v.1 + ∑ u ∈ X.erase v.1, G.degreeIn X u :=
    (Finset.add_sum_erase X (G.degreeIn X) v.2).symm
  have hdisj : Disjoint (X.erase v.1) {v.1} :=
    Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v.1 X)
  have hunion : X.erase v.1 ∪ {v.1} = X := by
    ext w
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    by_cases hw : w = v.1
    · subst hw
      exact ⟨fun _ ↦ v.2, fun _ ↦ Or.inr rfl⟩
    · simp [hw]
  have hinner : ∑ u ∈ X.erase v.1, G.degreeIn X u =
      (∑ u ∈ X.erase v.1, G.degreeIn (X.erase v.1) u) + G.degreeIn X v.1 := by
    have hpt : ∀ u ∈ X.erase v.1,
        G.degreeIn X u = G.degreeIn (X.erase v.1) u + G.degreeIn {v.1} u := by
      intro u _
      conv_lhs => rw [← hunion]
      exact G.degreeIn_union hdisj u
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← G.cutEdgeCount_eq_sum_degreeIn_left (X.erase v.1) {v.1},
      G.cutEdgeCount_eq_sum_degreeIn_right (X.erase v.1) {v.1},
      Finset.sum_singleton, G.degreeIn_erase_self X v.1]
  omega

/-- Whenever `G` exceeds Csaba's edge threshold, every vertex of `minDenseSubgraph G` has degree
strictly greater than `#(minDenseSubset G) / 4`, so the minimum degree of `minDenseSubgraph G` is
strictly greater than `#(minDenseSubset G) / 4`. -/
theorem card_minDenseSubset_div_four_lt_minDegree_minDenseSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset) :
    (#(minDenseSubset G) : ℝ) / 4 < ((minDenseSubgraph G).minDegree : ℝ) := by
  classical
  obtain ⟨hdense, hmin⟩ := minDenseSubset_spec G he
  have hne : Nonempty (minDenseSubset G : Set V) := nonempty_coe_minDenseSubset he
  obtain ⟨v, hv⟩ := (minDenseSubgraph G).exists_minimal_degree_vertex
  rw [hv]
  let S : Finset V := (minDenseSubset G).erase v.1
  have hScard : #S = #(minDenseSubset G) - 1 := Finset.card_erase_of_mem v.2
  have h1le : 1 ≤ #(minDenseSubset G) := Finset.one_le_card.mpr hdense.nonempty
  have hnot : ¬IsCsabaDenseSubset G S := fun hS ↦ by
    have hle := hmin S hS
    omega
  rw [isCsabaDenseSubset_iff, not_lt] at hnot
  rw [isCsabaDenseSubset_iff] at hdense
  have hedge := card_edgeFinset_induce_eq_erase_add_degree G v
  have hedge_real :
      (#(minDenseSubgraph G).edgeFinset : ℝ) =
        (#(G.induce (S : Set V)).edgeFinset : ℝ) + ((minDenseSubgraph G).degree v : ℝ) := by
    exact_mod_cast hedge
  have hScard_real : (#S : ℝ) = (#(minDenseSubset G) : ℝ) - 1 := by
    rw [hScard, Nat.cast_sub h1le, Nat.cast_one]
  rw [csabaEdgeThreshold_def] at hdense hnot
  rw [hScard_real] at hnot
  linarith

/-- Whenever `G` exceeds Csaba's edge threshold, the minimum degree of `minDenseSubgraph G` is at
least `#(minDenseSubset G) / 4`. -/
theorem card_minDenseSubset_div_four_le_minDegree_minDenseSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset) :
    (#(minDenseSubset G) : ℝ) / 4 ≤ ((minDenseSubgraph G).minDegree : ℝ) :=
  (card_minDenseSubset_div_four_lt_minDegree_minDenseSubgraph he).le

/-- Whenever `G` exceeds Csaba's edge threshold and has independence ratio at most `1 / 2`, the
induced subgraph `minDenseSubgraph G` satisfies the corresponding edge-threshold inequality with
its own vertex count `#(minDenseSubset G)` and independence ratio. -/
theorem csabaEdgeThreshold_lt_card_edgeFinset_minDenseSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ 1 / 2) :
    csabaEdgeThreshold #(minDenseSubset G)
      (((minDenseSubgraph G).indepNum : ℝ) / #(minDenseSubset G)) #(minDenseSubset G) <
        #(minDenseSubgraph G).edgeFinset := by
  have hdense := (minDenseSubset_spec G he).1
  have hn1_pos : (0 : ℝ) < #(minDenseSubset G) := by
    exact_mod_cast (Finset.card_pos.mpr hdense.nonempty)
  have hn1_le_n : (#(minDenseSubset G) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ (minDenseSubset G)
  have hn_pos : (0 : ℝ) < Fintype.card V := hn1_pos.trans_le hn1_le_n
  have hind_le : ((minDenseSubgraph G).indepNum : ℝ) ≤ G.indepNum := by
    exact_mod_cast indepNum_induce_le G (minDenseSubset G : Set V)
  have hind_nonneg : (0 : ℝ) ≤ (minDenseSubgraph G).indepNum := Nat.cast_nonneg _
  set n : ℝ := (Fintype.card V : ℝ)
  set n₁ : ℝ := (#(minDenseSubset G) : ℝ)
  set a : ℝ := (G.indepNum : ℝ)
  set a₁ : ℝ := ((minDenseSubgraph G).indepNum : ℝ)
  have h2a : 2 * a ≤ n := by
    have hmul := mul_le_mul_of_nonneg_right hα hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hrew_n : (a / n - (a / n) ^ 2) * n ^ 2 = a * n - a ^ 2 := by
    field_simp
  have hrew_n1 : (a₁ / n₁ - (a₁ / n₁) ^ 2) * n₁ ^ 2 = a₁ * n₁ - a₁ ^ 2 := by
    field_simp
  have hquad_le : a₁ * n₁ - a₁ ^ 2 ≤ a * n - a ^ 2 := by
    have hstep1 : a₁ * n₁ ≤ a₁ * n := mul_le_mul_of_nonneg_left hn1_le_n hind_nonneg
    have hstep2 : 0 ≤ (a - a₁) * (n - (a + a₁)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [isCsabaDenseSubset_iff, csabaEdgeThreshold_def] at hdense
  rw [csabaEdgeThreshold_def]
  linarith [hrew_n, hrew_n1, hquad_le]

/-- Whenever `G` exceeds Csaba's edge threshold and has independence ratio at most `1 / 2`,
`minDenseSubgraph G` has minimum degree at least `#(minDenseSubset G) / 4` and preserves Csaba's
edge-threshold inequality on `#(minDenseSubset G)` vertices. -/
theorem minDegree_and_edgeFinset_minDenseSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ 1 / 2) :
    (#(minDenseSubset G) : ℝ) / 4 ≤ ((minDenseSubgraph G).minDegree : ℝ) ∧
      csabaEdgeThreshold #(minDenseSubset G)
        (((minDenseSubgraph G).indepNum : ℝ) / #(minDenseSubset G)) #(minDenseSubset G) <
          #(minDenseSubgraph G).edgeFinset :=
  ⟨card_minDenseSubset_div_four_le_minDegree_minDenseSubgraph he,
    csabaEdgeThreshold_lt_card_edgeFinset_minDenseSubgraph he hα⟩

/-- Whenever `G` exceeds Csaba's edge threshold and has independence ratio at most `csabaGamma`,
the reduced independence ratio of `minDenseSubgraph G` is at most `Real.sqrt (2 * csabaGamma)`. -/
theorem indepRatio_minDenseSubgraph_le_sqrt_two_mul_csabaGamma {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ csabaGamma) :
    ((minDenseSubgraph G).indepNum : ℝ) / #(minDenseSubset G) ≤ Real.sqrt (2 * csabaGamma) := by
  have hdense := (minDenseSubset_spec G he).1
  have hn1_pos : (0 : ℝ) < #(minDenseSubset G) := by
    exact_mod_cast (Finset.card_pos.mpr hdense.nonempty)
  have hn1_le_n : (#(minDenseSubset G) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ (minDenseSubset G)
  have hn_pos : (0 : ℝ) < Fintype.card V := hn1_pos.trans_le hn1_le_n
  have hind_le : ((minDenseSubgraph G).indepNum : ℝ) ≤ G.indepNum := by
    exact_mod_cast indepNum_induce_le G (minDenseSubset G : Set V)
  rcases Nat.eq_zero_or_pos G.indepNum with h0 | ha_pos_nat
  · have ha1_zero : (minDenseSubgraph G).indepNum = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ indepNum_induce_le G (minDenseSubset G : Set V))
    rw [ha1_zero, Nat.cast_zero, zero_div]
    exact Real.sqrt_nonneg _
  · have ha_pos : (0 : ℝ) < G.indepNum := by exact_mod_cast ha_pos_nat
    have hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V := div_pos ha_pos hn_pos
    have hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2 :=
      hα.trans_lt csabaGamma_lt_one_half
    have hcard_gt := hdense.sqrt_indepNum_mul_card_div_two_lt_card hα_pos hα_lt
    have hn1_sq : (G.indepNum : ℝ) * Fintype.card V / 2 < (#(minDenseSubset G) : ℝ) ^ 2 :=
      (Real.sqrt_lt' hn1_pos).mp hcard_gt
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn1_pos)]
    have ha1_sq : ((minDenseSubgraph G).indepNum : ℝ) ^ 2 ≤ (G.indepNum : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hind_le 2
    have ha_le : (G.indepNum : ℝ) ≤ csabaGamma * Fintype.card V :=
      (div_le_iff₀ hn_pos).mp hα
    have hprod_le : (G.indepNum : ℝ) ^ 2 ≤
        2 * csabaGamma * ((G.indepNum : ℝ) * Fintype.card V / 2) := by
      have hmul := mul_le_mul_of_nonneg_left ha_le ha_pos.le
      linarith
    have hlt_gamma :
        2 * csabaGamma * ((G.indepNum : ℝ) * Fintype.card V / 2) <
          2 * csabaGamma * (#(minDenseSubset G) : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_left hn1_sq (by linarith [csabaGamma_pos])
    linarith

/-- Whenever `G` has `n ≥ csabaN` vertices, independence number `G.indepNum ≥ 2`, independence
ratio at most `csabaGamma`, and exceeds Csaba's edge threshold, `#(minDenseSubset G)` strictly
exceeds `Real.sqrt csabaN`. -/
theorem sqrt_csabaN_lt_card_minDenseSubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : csabaEdgeThreshold (Fintype.card V) ((G.indepNum : ℝ) / Fintype.card V)
      (Fintype.card V) < #G.edgeFinset)
    (hN : csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ csabaGamma)
    (hind : 2 ≤ G.indepNum) :
    Real.sqrt csabaN < #(minDenseSubset G) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := csabaN_pos.trans_le hN
  have ha_ge : (2 : ℝ) ≤ G.indepNum := by exact_mod_cast hind
  have hα_pos : 0 < (G.indepNum : ℝ) / Fintype.card V := div_pos (by linarith) hn_pos
  have hα_lt : (G.indepNum : ℝ) / Fintype.card V < 1 / 2 :=
    hα.trans_lt csabaGamma_lt_one_half
  obtain ⟨hle, hlt⟩ :=
    sqrt_indepNum_mul_csabaN_div_two_le_and_lt_card_minDenseSubset he hN hα_pos hα_lt
  have hbase : Real.sqrt csabaN ≤ Real.sqrt ((G.indepNum : ℝ) * csabaN / 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hN_pos := csabaN_pos
    nlinarith
  exact (hbase.trans hle).trans_lt hlt

end Papers.arxiv_2503_00644
