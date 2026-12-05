module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panayotis P. Papavassilopoulos, Grani A.
   Hanasusanto, Yijie Wang, "A Distributionally Robust Optimization Approach to Quick Response
   Models under Demand Uncertainty", arXiv:2508.00541, https://arxiv.org/abs/2508.00541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2508_00541.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Piecewise-Affine Concavity of Profit and Uniform-Demand Expectation

This module establishes the three-branch piecewise-affine decomposition, pointwise minimum
representation, joint and univariate concavity, and demand-interval clamping dominance of the
two-stage quick-response profit function, together with the closed-form expected profit under the
continuous uniform distribution on `[0, 1]` for `arXiv:2508.00541`.

All declarations live in `namespace Papers.arxiv_2508_00541` under standard Lean axioms.

## Main declarations

- **Stage-2 quick-response and fulfilled-demand branches**: `quickResponseQty_of_le`,
  `quickResponseQty_of_lt`, `quickResponseQty_of_mem_Icc`, `quickResponseQty_of_ge`,
  `quickResponseQty_of_gt`, `quickResponseQty_eq_ite`, `fulfilledDemand_eq_min`,
  `fulfilledDemand_of_le`, `fulfilledDemand_of_ge`, `fulfilledDemand_of_gt`.
- **Piecewise-affine profit representation and concavity**: `profitFun_of_le`, `profitFun_of_lt`,
  `profitFun_of_mem_Icc`, `profitFun_of_ge`, `profitFun_of_gt`, `profitFun_eq_ite`,
  `profitFun_eq_profitMin3`, `concaveOn_profitMin3_univ`, `concaveOn_profitFun_feasible`,
  `concaveOn_profitFun_Icc`, `profitFun_le_clamp_demand`,
  `exists_not_profitFun_eq_profitMin3_of_lt`.
- **Expected profit under `Uniform[0, 1]`**: `uniformUnitProfitClosedForm`,
  `integral_fulfilledDemand_uniformMeasure_zero_one`,
  `integral_quickResponseQty_uniformMeasure_zero_one`,
  `expectedProfit_uniformMeasure_zero_one`,
  `expectedProfit_cond_volume_Icc_zero_one`,
  `expectedProfit_uniformMeasure_zero_one_counterexample`,
  `expectedProfit_uniformMeasure_zero_one_literal_sign_counterexample`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541`):
- `\label{prop:piecewise_affine}`, `\eqref{eq:piecewise_affine}`: `quickResponseQty_eq_ite`,
  `fulfilledDemand_eq_min`, `profitFun_eq_ite`, `profitFun_eq_profitMin3`,
  `concaveOn_profitMin3_univ`, `concaveOn_profitFun_feasible`, `concaveOn_profitFun_Icc`.
- `\label{prop:exp_prof_uni}`: `uniformUnitProfitClosedForm`,
  `integral_fulfilledDemand_uniformMeasure_zero_one`,
  `integral_quickResponseQty_uniformMeasure_zero_one`,
  `expectedProfit_uniformMeasure_zero_one`, `expectedProfit_cond_volume_Icc_zero_one`.

## Formalization Notes

In `\label{prop:exp_prof_uni}`, two statement refinements are needed relative to the literal
display equation:
1. Splitting the integral over `[0, 1]` at the breakpoints `q / (1 - p_f)` and `x / (1 - p_f)`
   requires `p_f < 1` and `0 ≤ q ≤ x ≤ 1 - p_f`; when `x > 1 - p_f`, realized demand on `[0, 1]`
   never reaches `x` (witnessed by `expectedProfit_uniformMeasure_zero_one_counterexample`).
2. In the proof of `\label{prop:exp_prof_uni}`, the quick-response expectation is derived as
   `t_2 = (x - q)(-x - q + 2 - 2p_f) / (2(1 - p_f))`, whereas the display formula transcribes
   `-q` as `+q` (`2 - 2p_f + q - x` in place of `2 - 2p_f - q - x`); `uniformUnitProfitClosedForm`
   uses the exact `2 - 2 * p_f - q - x` numerator, and
   `expectedProfit_uniformMeasure_zero_one_literal_sign_counterexample` witnesses their
   discrepancy when `0 < q < x ≤ 1 - p_f`.
See `README.md#formalization-notes` for full details.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Piecewise-Affine Structure, Concavity, and Demand-Clamping Dominance -/

/-- When `q ≤ x` and `realizedDemand p y ≤ q`, stage-2 quick-response output is zero. -/
theorem quickResponseQty_of_le {p x q y : ℝ} (hqx : q ≤ x) (hd : realizedDemand p y ≤ q) :
    quickResponseQty p x q y = 0 := by
  rw [quickResponseQty_apply, max_eq_right (by linarith), min_eq_left (by linarith)]

/-- When `q ≤ x` and `realizedDemand p y < q`, stage-2 quick-response output is zero. -/
theorem quickResponseQty_of_lt {p x q y : ℝ} (hqx : q ≤ x) (hd : realizedDemand p y < q) :
    quickResponseQty p x q y = 0 :=
  quickResponseQty_of_le hqx hd.le

/-- When `q ≤ realizedDemand p y ≤ x`, stage-2 quick-response output meets the residual demand
`realizedDemand p y - q`. -/
theorem quickResponseQty_of_mem_Icc {p x q y : ℝ}
    (hdq : q ≤ realizedDemand p y) (hdx : realizedDemand p y ≤ x) :
    quickResponseQty p x q y = realizedDemand p y - q := by
  rw [quickResponseQty_apply, max_eq_left (by linarith), min_eq_left (by linarith)]

/-- When `q ≤ x ≤ realizedDemand p y`, stage-2 quick-response output exhausts remaining fabric
`x - q`. -/
theorem quickResponseQty_of_ge {p x q y : ℝ} (hqx : q ≤ x) (hdx : x ≤ realizedDemand p y) :
    quickResponseQty p x q y = x - q := by
  rw [quickResponseQty_apply, max_eq_left (by linarith), min_eq_right (by linarith)]

/-- When `q ≤ x` and `x < realizedDemand p y`, stage-2 quick-response output exhausts remaining
fabric `x - q`. -/
theorem quickResponseQty_of_gt {p x q y : ℝ} (hqx : q ≤ x) (hdx : x < realizedDemand p y) :
    quickResponseQty p x q y = x - q :=
  quickResponseQty_of_ge hqx hdx.le

/-- Three-branch conditional formula for `quickResponseQty` when `q ≤ x`. -/
theorem quickResponseQty_eq_ite {p x q y : ℝ} (hqx : q ≤ x) :
    quickResponseQty p x q y =
      if realizedDemand p y < q then 0
      else if realizedDemand p y ≤ x then realizedDemand p y - q
      else x - q := by
  split_ifs with h₁ h₂
  · exact quickResponseQty_of_lt hqx h₁
  · exact quickResponseQty_of_mem_Icc (not_lt.mp h₁) h₂
  · exact quickResponseQty_of_gt hqx (not_le.mp h₂)

/-- For feasible policies `q ≤ x`, fulfilled consumer demand simplifies to
`min (realizedDemand p y) x`. -/
theorem fulfilledDemand_eq_min {p x q y : ℝ} (hqx : q ≤ x) :
    fulfilledDemand p x q y = min (realizedDemand p y) x := by
  rw [fulfilledDemand_apply, quickResponseQty_eq_ite hqx]
  split_ifs with h₁ h₂
  · rw [add_zero, min_eq_left h₁.le, min_eq_left (h₁.le.trans hqx)]
  · rw [add_sub_cancel, min_self, min_eq_left h₂]
  · rw [add_sub_cancel]

/-- When `q ≤ x` and `realizedDemand p y ≤ x`, fulfilled demand equals `realizedDemand p y`. -/
theorem fulfilledDemand_of_le {p x q y : ℝ} (hqx : q ≤ x) (hdx : realizedDemand p y ≤ x) :
    fulfilledDemand p x q y = realizedDemand p y := by
  rw [fulfilledDemand_eq_min hqx, min_eq_left hdx]

/-- When `q ≤ x ≤ realizedDemand p y`, fulfilled demand is capped at available fabric `x`. -/
theorem fulfilledDemand_of_ge {p x q y : ℝ} (hqx : q ≤ x) (hdx : x ≤ realizedDemand p y) :
    fulfilledDemand p x q y = x := by
  rw [fulfilledDemand_eq_min hqx, min_eq_right hdx]

/-- When `q ≤ x` and `x < realizedDemand p y`, fulfilled demand is capped at available fabric
`x`. -/
theorem fulfilledDemand_of_gt {p x q y : ℝ} (hqx : q ≤ x) (hdx : x < realizedDemand p y) :
    fulfilledDemand p x q y = x :=
  fulfilledDemand_of_ge hqx hdx.le

/-- Low-demand profit branch (endpoint-inclusive): when `q ≤ x` and `realizedDemand p y ≤ q`,
`profitFun` equals `profitPiece1`. -/
theorem profitFun_of_le {p c_m c δ x q y : ℝ} (hqx : q ≤ x) (hd : realizedDemand p y ≤ q) :
    profitFun p c_m c δ x q y = profitPiece1 p c_m c x q y := by
  rw [profitFun_apply, profitPiece1_apply, fulfilledDemand_of_le hqx (hd.trans hqx),
    quickResponseQty_of_le hqx hd]
  ring

/-- Strict low-demand profit branch: when `q ≤ x` and `realizedDemand p y < q`, `profitFun`
equals `profitPiece1`. -/
theorem profitFun_of_lt {p c_m c δ x q y : ℝ} (hqx : q ≤ x) (hd : realizedDemand p y < q) :
    profitFun p c_m c δ x q y = profitPiece1 p c_m c x q y :=
  profitFun_of_le hqx hd.le

/-- Intermediate-demand profit branch: when `q ≤ realizedDemand p y ≤ x`, `profitFun` equals
`profitPiece2`. -/
theorem profitFun_of_mem_Icc {p c_m c δ x q y : ℝ}
    (hdq : q ≤ realizedDemand p y) (hdx : realizedDemand p y ≤ x) :
    profitFun p c_m c δ x q y = profitPiece2 p c_m c δ x q y := by
  rw [profitFun_apply, profitPiece2_apply, fulfilledDemand_of_le (hdq.trans hdx) hdx,
    quickResponseQty_of_mem_Icc hdq hdx]
  ring

/-- High-demand profit branch (endpoint-inclusive): when `q ≤ x ≤ realizedDemand p y`, `profitFun`
equals `profitPiece3`. -/
theorem profitFun_of_ge {p c_m c δ x q y : ℝ} (hqx : q ≤ x) (hdx : x ≤ realizedDemand p y) :
    profitFun p c_m c δ x q y = profitPiece3 p c_m c δ x q := by
  rw [profitFun_apply, profitPiece3_apply, fulfilledDemand_of_ge hqx hdx,
    quickResponseQty_of_ge hqx hdx]
  ring

/-- Strict high-demand profit branch: when `q ≤ x` and `x < realizedDemand p y`, `profitFun`
equals `profitPiece3`. -/
theorem profitFun_of_gt {p c_m c δ x q y : ℝ} (hqx : q ≤ x) (hdx : x < realizedDemand p y) :
    profitFun p c_m c δ x q y = profitPiece3 p c_m c δ x q :=
  profitFun_of_ge hqx hdx.le

/-- Three-branch piecewise-affine conditional formula for `profitFun` when `q ≤ x`. -/
theorem profitFun_eq_ite {p c_m c δ x q y : ℝ} (hqx : q ≤ x) :
    profitFun p c_m c δ x q y =
      if realizedDemand p y < q then profitPiece1 p c_m c x q y
      else if realizedDemand p y ≤ x then profitPiece2 p c_m c δ x q y
      else profitPiece3 p c_m c δ x q := by
  split_ifs with h₁ h₂
  · exact profitFun_of_lt hqx h₁
  · exact profitFun_of_mem_Icc (not_lt.mp h₁) h₂
  · exact profitFun_of_gt hqx (not_le.mp h₂)

/-- Pointwise minimum representation of `profitFun` as the minimum of its three affine branches
when `q ≤ x`, `0 ≤ c + δ`, and `c + δ ≤ p`. -/
theorem profitFun_eq_profitMin3 {p c_m c δ x q y : ℝ}
    (hqx : q ≤ x) (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) :
    profitFun p c_m c δ x q y = profitMin3 p c_m c δ x q y := by
  have hdiff₁₂ : profitPiece1 p c_m c x q y - profitPiece2 p c_m c δ x q y =
      (c + δ) * (realizedDemand p y - q) := by
    rw [profitPiece1_apply, profitPiece2_apply]; ring
  have hdiff₂₃ : profitPiece2 p c_m c δ x q y - profitPiece3 p c_m c δ x q =
      (p - (c + δ)) * (realizedDemand p y - x) := by
    rw [profitPiece2_apply, profitPiece3_apply]; ring
  rw [profitFun_eq_ite hqx, profitMin3_apply]
  split_ifs with h₁ h₂
  · have h₁₂ : profitPiece1 p c_m c x q y ≤ profitPiece2 p c_m c δ x q y := by
      have : (c + δ) * (realizedDemand p y - q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcδ (by linarith)
      linarith
    have h₂₃ : profitPiece2 p c_m c δ x q y ≤ profitPiece3 p c_m c δ x q := by
      have : (p - (c + δ)) * (realizedDemand p y - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    rw [min_eq_left h₂₃, min_eq_left h₁₂]
  · have h₂₁ : profitPiece2 p c_m c δ x q y ≤ profitPiece1 p c_m c x q y := by
      have : 0 ≤ (c + δ) * (realizedDemand p y - q) :=
        mul_nonneg hcδ (by linarith [not_lt.mp h₁])
      linarith
    have h₂₃ : profitPiece2 p c_m c δ x q y ≤ profitPiece3 p c_m c δ x q := by
      have : (p - (c + δ)) * (realizedDemand p y - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    rw [min_eq_left h₂₃, min_eq_right h₂₁]
  · have h₂₁ : profitPiece2 p c_m c δ x q y ≤ profitPiece1 p c_m c x q y := by
      have : 0 ≤ (c + δ) * (realizedDemand p y - q) :=
        mul_nonneg hcδ (by linarith [not_lt.mp h₁])
      linarith
    have h₃₂ : profitPiece3 p c_m c δ x q ≤ profitPiece2 p c_m c δ x q y := by
      have : 0 ≤ (p - (c + δ)) * (realizedDemand p y - x) :=
        mul_nonneg (by linarith) (by linarith [not_le.mp h₂])
      linarith
    rw [min_eq_right h₃₂, min_eq_right (h₃₂.trans h₂₁)]

private lemma concaveOn_profitPiece1_univ (p c_m c : ℝ) :
    ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ × ℝ ↦ profitPiece1 p c_m c v.1 v.2.1 v.2.2) := by
  refine ⟨convex_univ, fun u _ w _ a b _ _ _ ↦ ?_⟩
  simp only [profitPiece1_apply, realizedDemand_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact le_of_eq (by ring)

private lemma concaveOn_profitPiece2_univ (p c_m c δ : ℝ) :
    ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ × ℝ ↦ profitPiece2 p c_m c δ v.1 v.2.1 v.2.2) := by
  refine ⟨convex_univ, fun u _ w _ a b _ _ _ ↦ ?_⟩
  simp only [profitPiece2_apply, realizedDemand_apply, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  exact le_of_eq (by ring)

private lemma concaveOn_profitPiece3_univ (p c_m c δ : ℝ) :
    ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ × ℝ ↦ profitPiece3 p c_m c δ v.1 v.2.1) := by
  refine ⟨convex_univ, fun u _ w _ a b _ _ _ ↦ ?_⟩
  simp only [profitPiece3_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  exact le_of_eq (by ring)

/-- Joint concavity of `profitMin3` in `(x, q, y)` on all of `ℝ × ℝ × ℝ`. -/
theorem concaveOn_profitMin3_univ (p c_m c δ : ℝ) :
    ConcaveOn ℝ Set.univ (fun v : ℝ × ℝ × ℝ ↦ profitMin3 p c_m c δ v.1 v.2.1 v.2.2) := by
  have h := (concaveOn_profitPiece1_univ p c_m c).inf
    ((concaveOn_profitPiece2_univ p c_m c δ).inf (concaveOn_profitPiece3_univ p c_m c δ))
  exact h.congr fun v _ ↦ (profitMin3_apply p c_m c δ v.1 v.2.1 v.2.2).symm

/-- Joint concavity of `profitFun` in `(x, q, y)` on the feasible half-space `{v | q ≤ x}` when
`0 ≤ c + δ` and `c + δ ≤ p`. -/
theorem concaveOn_profitFun_feasible {p c_m c δ : ℝ} (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) :
    ConcaveOn ℝ {v : ℝ × ℝ × ℝ | v.2.1 ≤ v.1}
      (fun v ↦ profitFun p c_m c δ v.1 v.2.1 v.2.2) := by
  have hconv : Convex ℝ {v : ℝ × ℝ × ℝ | v.2.1 ≤ v.1} := by
    intro u hu w hw a b ha hb _
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hu hw ⊢
    nlinarith
  exact ((concaveOn_profitMin3_univ p c_m c δ).subset (Set.subset_univ _) hconv).congr
    fun v hv ↦ (profitFun_eq_profitMin3 hv hcδ hp).symm

/-- Univariate concavity of `profitFun p c_m c δ x q` in market size `y` on any interval
`Set.Icc yl yu` when `q ≤ x`, `0 ≤ c + δ`, and `c + δ ≤ p`. -/
theorem concaveOn_profitFun_Icc {p c_m c δ x q : ℝ}
    (hqx : q ≤ x) (hcδ : 0 ≤ c + δ) (hp : c + δ ≤ p) (yl yu : ℝ) :
    ConcaveOn ℝ (Set.Icc yl yu) (profitFun p c_m c δ x q) := by
  have hf : ConcaveOn ℝ (Set.Icc yl yu) (profitMin3 p c_m c δ x q) := by
    refine ⟨convex_Icc yl yu, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have hjoint := (concaveOn_profitMin3_univ p c_m c δ).2
      (Set.mem_univ (x, q, y₁)) (Set.mem_univ (x, q, y₂)) ha hb hab
    have hx_eq : a * x + b * x = x := by linear_combination x * hab
    have hq_eq : a * q + b * q = q := by linear_combination q * hab
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      hx_eq, hq_eq] using hjoint
  exact hf.congr fun y _ ↦ (profitFun_eq_profitMin3 hqx hcδ hp).symm

private lemma profitFun_le_max_lower {p c_m c δ L x q y : ℝ}
    (hδ : 0 ≤ δ) (hprof : c + δ + c_m ≤ p) (hqx : q ≤ x) (hLd : L ≤ realizedDemand p y) :
    profitFun p c_m c δ x q y ≤ profitFun p c_m c δ (max x L) (max q L) y := by
  by_cases hLq : L ≤ q
  · rw [max_eq_left hLq, max_eq_left (hLq.trans hqx)]
  · push Not at hLq
    rw [max_eq_right hLq.le]
    by_cases hLx : L ≤ x
    · rw [max_eq_left hLx]
      by_cases hdx : realizedDemand p y ≤ x
      · rw [profitFun_of_mem_Icc (hLq.le.trans hLd) hdx, profitFun_of_mem_Icc hLd hdx,
          profitPiece2_apply, profitPiece2_apply]
        nlinarith
      · push Not at hdx
        rw [profitFun_of_gt hqx hdx, profitFun_of_gt hLx hdx, profitPiece3_apply,
          profitPiece3_apply]
        nlinarith
    · push Not at hLx
      rw [max_eq_right hLx.le, profitFun_of_ge hqx (hLx.le.trans hLd),
        profitFun_of_ge le_rfl hLd, profitPiece3_apply, profitPiece3_apply]
      have : 0 ≤ (p - (c + δ) - c_m) * (L - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith

private lemma profitFun_le_min_upper {p c_m c δ U x q y : ℝ}
    (hc_m : 0 ≤ c_m) (hc : 0 ≤ c) (hqx : q ≤ x) (hdU : realizedDemand p y ≤ U) :
    profitFun p c_m c δ x q y ≤ profitFun p c_m c δ (min x U) (min q U) y := by
  by_cases hxU : x ≤ U
  · rw [min_eq_left hxU, min_eq_left (hqx.trans hxU)]
  · push Not at hxU
    rw [min_eq_right hxU.le]
    by_cases hqU : q ≤ U
    · rw [min_eq_left hqU]
      have hfd₁ : fulfilledDemand p x q y = realizedDemand p y :=
        fulfilledDemand_of_le hqx (hdU.trans hxU.le)
      have hfd₂ : fulfilledDemand p U q y = realizedDemand p y :=
        fulfilledDemand_of_le hqU hdU
      have hqr₁ : quickResponseQty p x q y = max (realizedDemand p y - q) 0 := by
        rw [quickResponseQty_apply, min_eq_left (max_le (by linarith) (by linarith))]
      have hqr₂ : quickResponseQty p U q y = max (realizedDemand p y - q) 0 := by
        rw [quickResponseQty_apply, min_eq_left (max_le (by linarith) (by linarith))]
      rw [profitFun_apply, profitFun_apply, hfd₁, hfd₂, hqr₁, hqr₂]
      nlinarith
    · push Not at hqU
      rw [min_eq_right hqU.le, profitFun_of_le hqx (hdU.trans hqU.le),
        profitFun_of_le le_rfl hdU, profitPiece1_apply, profitPiece1_apply]
      nlinarith

/-- Clamping any feasible policy `(x, q)` with `q ≤ x` onto `[d_yl, d_yu]` yields a policy in
`demandPolicySet p yl yu` that pointwise dominates `(x, q)` on `y ∈ Set.Icc yl yu` under the
standing cost inequalities. -/
theorem profitFun_le_clamp_demand {p c_m c δ yl yu x q y : ℝ}
    (hp1 : p ≤ 1) (hy_lu : yl ≤ yu) (hc_m : 0 ≤ c_m) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hprof : c + δ + c_m ≤ p) (hqx : q ≤ x) (hy : y ∈ Set.Icc yl yu) :
    let x' := min (max x (realizedDemand p yl)) (realizedDemand p yu)
    let q' := min (max q (realizedDemand p yl)) (realizedDemand p yu)
    (x', q') ∈ demandPolicySet p yl yu ∧
      profitFun p c_m c δ x q y ≤ profitFun p c_m c δ x' q' y := by
  dsimp only
  have hLU : realizedDemand p yl ≤ realizedDemand p yu := realizedDemand_mono hp1 hy_lu
  have hLd : realizedDemand p yl ≤ realizedDemand p y := realizedDemand_mono hp1 hy.1
  have hdU : realizedDemand p y ≤ realizedDemand p yu := realizedDemand_mono hp1 hy.2
  have hqx₁ : max q (realizedDemand p yl) ≤ max x (realizedDemand p yl) :=
    max_le_max_right _ hqx
  have hqx₂ : min (max q (realizedDemand p yl)) (realizedDemand p yu) ≤
      min (max x (realizedDemand p yl)) (realizedDemand p yu) :=
    min_le_min_right _ hqx₁
  refine ⟨?_, ?_⟩
  · rw [mem_demandPolicySet_iff]
    exact ⟨⟨le_min (le_max_right _ _) hLU, min_le_right _ _⟩,
      ⟨le_min (le_max_right _ _) hLU, min_le_right _ _⟩, hqx₂⟩
  · exact (profitFun_le_max_lower hδ hprof hqx hLd).trans
      (profitFun_le_min_upper hc_m hc hqx₁ hdU)

/-- Sharpness of `q ≤ x` in `profitFun_eq_profitMin3`: when `x < q`, `profitFun` need not agree
with `profitMin3` even when all standing price and cost parameters are strictly valid. -/
theorem exists_not_profitFun_eq_profitMin3_of_lt :
    ∃ p c_m c δ x q y : ℝ,
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p ∧ x < q ∧
        profitFun p c_m c δ x q y ≠ profitMin3 p c_m c δ x q y := by
  refine ⟨1 / 2, 1 / 10, 1 / 10, 1 / 10, 0, 2, 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  rw [profitFun_apply, fulfilledDemand_apply, quickResponseQty_apply, profitMin3_apply,
    profitPiece1_apply, profitPiece2_apply, profitPiece3_apply, realizedDemand_zero]
  norm_num

/-! ### 2. Closed-Form Expected Profit Under `Uniform[0, 1]` and Boundary Counterexamples -/

/-- Closed-form expected profit under `Uniform[0, 1]` market size for `p_f < 1` and
`0 ≤ q ≤ x ≤ 1 - p_f`. -/
noncomputable def uniformUnitProfitClosedForm (p_f c_m c δ x q : ℝ) : ℝ :=
  p_f * (x * (2 - 2 * p_f - x) / (2 * (1 - p_f))) - c_m * x - c * q -
    (c + δ) * ((x - q) * (2 - 2 * p_f - q - x) / (2 * (1 - p_f)))

/-- Unapplied definitional equation for `uniformUnitProfitClosedForm`. -/
theorem uniformUnitProfitClosedForm_def (p_f c_m c δ x : ℝ) :
    uniformUnitProfitClosedForm p_f c_m c δ x =
      fun q ↦ p_f * (x * (2 - 2 * p_f - x) / (2 * (1 - p_f))) - c_m * x - c * q -
        (c + δ) * ((x - q) * (2 - 2 * p_f - q - x) / (2 * (1 - p_f))) := by
  rfl

/-- Evaluation formula for `uniformUnitProfitClosedForm`. -/
@[simp, grind =]
theorem uniformUnitProfitClosedForm_apply (p_f c_m c δ x q : ℝ) :
    uniformUnitProfitClosedForm p_f c_m c δ x q =
      p_f * (x * (2 - 2 * p_f - x) / (2 * (1 - p_f))) - c_m * x - c * q -
        (c + δ) * ((x - q) * (2 - 2 * p_f - q - x) / (2 * (1 - p_f))) := by
  rfl

/-- Expected fulfilled consumer demand under `TauCeti.Probability.uniformMeasure 0 1` when
`p_f < 1`, `0 ≤ x`, `q ≤ x`, and `x ≤ 1 - p_f`. -/
theorem integral_fulfilledDemand_uniformMeasure_zero_one {p_f x q : ℝ}
    (hp : p_f < 1) (hx0 : 0 ≤ x) (hqx : q ≤ x) (hx1 : x ≤ 1 - p_f) :
    ∫ y, fulfilledDemand p_f x q y ∂TauCeti.Probability.uniformMeasure 0 1 =
      x * (2 - 2 * p_f - x) / (2 * (1 - p_f)) := by
  have hs_pos : 0 < 1 - p_f := sub_pos.mpr hp
  have hs_ne : 1 - p_f ≠ 0 := hs_pos.ne'
  let a : ℝ := x / (1 - p_f)
  have ha0 : 0 ≤ a := div_nonneg hx0 hs_pos.le
  have ha1 : a ≤ 1 := (div_le_one hs_pos).mpr hx1
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_fulfilledDemand p_f x q).intervalIntegrable 0 a)
    ((continuous_fulfilledDemand p_f x q).intervalIntegrable a 1)]
  have hint₁ : ∫ y in (0 : ℝ)..a, fulfilledDemand p_f x q y =
      (1 - p_f) * ((a ^ 2 - 0 ^ 2) / 2) := by
    have hcongr : ∫ y in (0 : ℝ)..a, fulfilledDemand p_f x q y =
        ∫ y in (0 : ℝ)..a, (1 - p_f) * y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le ha0] at hy
      have hdy : realizedDemand p_f y ≤ x := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.2 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      rw [fulfilledDemand_of_le hqx hdy, realizedDemand_apply]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
  have hint₂ : ∫ y in a..1, fulfilledDemand p_f x q y = (1 - a) * x := by
    have hcongr : ∫ y in a..1, fulfilledDemand p_f x q y = ∫ _ in a..1, x := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le ha1] at hy
      have hdy : x ≤ realizedDemand p_f y := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.1 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      exact fulfilledDemand_of_ge hqx hdy
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [hint₁, hint₂]
  dsimp only [a]
  field_simp [hs_ne]
  ring

/-- Expected stage-2 quick-response production under `TauCeti.Probability.uniformMeasure 0 1` when
`p_f < 1`, `0 ≤ q`, `q ≤ x`, and `x ≤ 1 - p_f`. -/
theorem integral_quickResponseQty_uniformMeasure_zero_one {p_f x q : ℝ}
    (hp : p_f < 1) (hq0 : 0 ≤ q) (hqx : q ≤ x) (hx1 : x ≤ 1 - p_f) :
    ∫ y, quickResponseQty p_f x q y ∂TauCeti.Probability.uniformMeasure 0 1 =
      (x - q) * (2 - 2 * p_f - q - x) / (2 * (1 - p_f)) := by
  have hs_pos : 0 < 1 - p_f := sub_pos.mpr hp
  have hs_ne : 1 - p_f ≠ 0 := hs_pos.ne'
  let b : ℝ := q / (1 - p_f)
  let a : ℝ := x / (1 - p_f)
  have hb0 : 0 ≤ b := div_nonneg hq0 hs_pos.le
  have hba : b ≤ a := div_le_div_of_nonneg_right hqx hs_pos.le
  have ha1 : a ≤ 1 := (div_le_one hs_pos).mpr hx1
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_quickResponseQty p_f x q).intervalIntegrable 0 a)
    ((continuous_quickResponseQty p_f x q).intervalIntegrable a 1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_quickResponseQty p_f x q).intervalIntegrable 0 b)
    ((continuous_quickResponseQty p_f x q).intervalIntegrable b a)]
  have hint₁ : ∫ y in (0 : ℝ)..b, quickResponseQty p_f x q y = 0 := by
    have hcongr : ∫ y in (0 : ℝ)..b, quickResponseQty p_f x q y = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hb0] at hy
      have hdy : realizedDemand p_f y ≤ q := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.2 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      exact quickResponseQty_of_le hqx hdy
    rw [hcongr, intervalIntegral.integral_zero]
  have hint₂ : ∫ y in b..a, quickResponseQty p_f x q y =
      (1 - p_f) * ((a ^ 2 - b ^ 2) / 2) - (a - b) * q := by
    have hcongr : ∫ y in b..a, quickResponseQty p_f x q y =
        ∫ y in b..a, ((1 - p_f) * y - q) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hba] at hy
      have hdq : q ≤ realizedDemand p_f y := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.1 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      have hdx : realizedDemand p_f y ≤ x := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.2 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      rw [quickResponseQty_of_mem_Icc hdq hdx, realizedDemand_apply]
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ ↦ (1 - p_f) * y).intervalIntegrable b a)
      (continuous_const.intervalIntegrable b a),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
  have hint₃ : ∫ y in a..1, quickResponseQty p_f x q y = (1 - a) * (x - q) := by
    have hcongr : ∫ y in a..1, quickResponseQty p_f x q y = ∫ _ in a..1, (x - q) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le ha1] at hy
      have hdx : x ≤ realizedDemand p_f y := by
        rw [realizedDemand_apply]
        have := mul_le_mul_of_nonneg_left hy.1 hs_pos.le
        rwa [mul_div_cancel₀ _ hs_ne] at this
      exact quickResponseQty_of_ge hqx hdx
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [hint₁, zero_add, hint₂, hint₃]
  dsimp only [a, b]
  field_simp [hs_ne]
  ring

/-- Closed-form expected profit under `TauCeti.Probability.uniformMeasure 0 1` when `p_f < 1`,
`0 ≤ q`, `q ≤ x`, and `x ≤ 1 - p_f`. -/
theorem expectedProfit_uniformMeasure_zero_one {p_f c_m c δ x q : ℝ}
    (hp : p_f < 1) (hq0 : 0 ≤ q) (hqx : q ≤ x) (hx1 : x ≤ 1 - p_f) :
    expectedProfit p_f c_m c δ x q (TauCeti.Probability.uniformMeasure 0 1) =
      uniformUnitProfitClosedForm p_f c_m c δ x q := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have hfd_int : MeasureTheory.Integrable (fulfilledDemand p_f x q) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((continuous_fulfilledDemand p_f x q).integrableOn_Ioc)
  have hqr_int : MeasureTheory.Integrable (quickResponseQty p_f x q) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      ((continuous_quickResponseQty p_f x q).integrableOn_Ioc)
  have hconst_int : MeasureTheory.Integrable (fun _ : ℝ ↦ c_m * x + c * q) μ :=
    MeasureTheory.integrable_const _
  have hsub_int : MeasureTheory.Integrable
      (fun y ↦ p_f * fulfilledDemand p_f x q y - (c_m * x + c * q)) μ :=
    (hfd_int.const_mul p_f).sub hconst_int
  rw [expectedProfit_apply, uniformUnitProfitClosedForm_apply]
  have heq : (fun y ↦ profitFun p_f c_m c δ x q y) =
      fun y ↦ (p_f * fulfilledDemand p_f x q y - (c_m * x + c * q)) -
        (c + δ) * quickResponseQty p_f x q y := by
    ext y; rw [profitFun_apply]; ring
  rw [heq, MeasureTheory.integral_sub hsub_int (hqr_int.const_mul (c + δ)),
    MeasureTheory.integral_sub (hfd_int.const_mul p_f) hconst_int,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  have hprob : μ.real Set.univ = 1 := by simp [μ]
  rw [hprob, one_smul, integral_fulfilledDemand_uniformMeasure_zero_one hp (hq0.trans hqx) hqx hx1,
    integral_quickResponseQty_uniformMeasure_zero_one hp hq0 hqx hx1]
  ring

private lemma uniformMeasure_zero_one_eq_cond_volume_Icc :
    TauCeti.Probability.uniformMeasure 0 1 =
      ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Icc,
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]

/-- Closed-form expected profit under Lebesgue measure conditioned on `Set.Icc (0 : ℝ) 1` when
`p_f < 1`, `0 ≤ q`, `q ≤ x`, and `x ≤ 1 - p_f`. -/
theorem expectedProfit_cond_volume_Icc_zero_one {p_f c_m c δ x q : ℝ}
    (hp : p_f < 1) (hq0 : 0 ≤ q) (hqx : q ≤ x) (hx1 : x ≤ 1 - p_f) :
    expectedProfit p_f c_m c δ x q
        (ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) =
      uniformUnitProfitClosedForm p_f c_m c δ x q := by
  rw [← uniformMeasure_zero_one_eq_cond_volume_Icc]
  exact expectedProfit_uniformMeasure_zero_one hp hq0 hqx hx1

/-- Counterexample showing the necessity of `x ≤ 1 - p_f` in
`expectedProfit_uniformMeasure_zero_one`: at `p_f = 1 / 2`, `c_m = 1 / 10`, `c = 1 / 10`,
`δ = 1 / 10`, `x = 1`, and `q = 0`, all standing economic parameters and `(x, q) ∈
intervalPolicySet 0 1` hold, while the true uniform expected profit is `-1 / 40` and the
closed-form expression evaluates to `-1 / 10`. -/
theorem expectedProfit_uniformMeasure_zero_one_counterexample :
    let p_f : ℝ := 1 / 2
    let c_m : ℝ := 1 / 10
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let x : ℝ := 1
    let q : ℝ := 0
    p_f ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p_f ∧
      (x, q) ∈ intervalPolicySet 0 1 ∧
      expectedProfit p_f c_m c δ x q (TauCeti.Probability.uniformMeasure 0 1) = -1 / 40 ∧
      uniformUnitProfitClosedForm p_f c_m c δ x q = -1 / 10 ∧
      expectedProfit p_f c_m c δ x q (TauCeti.Probability.uniformMeasure 0 1) ≠
        uniformUnitProfitClosedForm p_f c_m c δ x q := by
  dsimp only
  have hexp : expectedProfit (1 / 2) (1 / 10) (1 / 10) (1 / 10) 1 0
      (TauCeti.Probability.uniformMeasure 0 1) = -1 / 40 := by
    rw [expectedProfit_apply, TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    have hcongr : ∫ y in (0 : ℝ)..1, profitFun (1 / 2) (1 / 10) (1 / 10) (1 / 10) 1 0 y =
        ∫ y in (0 : ℝ)..1, ((3 / 20 : ℝ) * y - 1 / 10) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hy
      have hdq : 0 ≤ realizedDemand (1 / 2) y := by
        rw [realizedDemand_apply]; linarith [hy.1]
      have hdx : realizedDemand (1 / 2) y ≤ 1 := by
        rw [realizedDemand_apply]; linarith [hy.2]
      rw [profitFun_of_mem_Icc hdq hdx, profitPiece2_apply, realizedDemand_apply]
      ring
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ ↦ (3 / 20 : ℝ) * y).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hcf : uniformUnitProfitClosedForm (1 / 2) (1 / 10) (1 / 10) (1 / 10) 1 0 = -1 / 10 := by
    rw [uniformUnitProfitClosedForm_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, hexp, hcf, ?_⟩
  · rw [mem_intervalPolicySet_iff]; norm_num
  · rw [hexp, hcf]; norm_num

/-- Counterexample showing that at `p_f = 1 / 2`, `c_m = 1 / 10`, `c = 1 / 10`, `δ = 1 / 10`,
`x = 1 / 2`, and `q = 1 / 4` (satisfying `0 < q < x ≤ 1 - p_f` and all standing cost assumptions),
the true uniform expected profit is `3 / 80` whereas the literal display formula with
`2 - 2 * p_f + q - x` in the quick-response numerator evaluates to `1 / 80`. -/
theorem expectedProfit_uniformMeasure_zero_one_literal_sign_counterexample :
    let p_f : ℝ := 1 / 2
    let c_m : ℝ := 1 / 10
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let x : ℝ := 1 / 2
    let q : ℝ := 1 / 4
    p_f ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p_f ∧
      (x, q) ∈ demandPolicySet p_f 0 1 ∧ x ≤ 1 - p_f ∧
      expectedProfit p_f c_m c δ x q (TauCeti.Probability.uniformMeasure 0 1) = 3 / 80 ∧
      expectedProfit p_f c_m c δ x q (TauCeti.Probability.uniformMeasure 0 1) ≠
        p_f * (x * (2 - 2 * p_f - x) / (2 * (1 - p_f))) - c_m * x - c * q -
          (c + δ) * ((x - q) * (2 - 2 * p_f + q - x) / (2 * (1 - p_f))) := by
  dsimp only
  have hexp : expectedProfit (1 / 2) (1 / 10) (1 / 10) (1 / 10) (1 / 2) (1 / 4)
      (TauCeti.Probability.uniformMeasure 0 1) = 3 / 80 := by
    rw [expectedProfit_uniformMeasure_zero_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), uniformUnitProfitClosedForm_apply]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    hexp, ?_⟩
  · rw [mem_demandPolicySet_iff, realizedDemand_zero, realizedDemand_apply]; norm_num
  · rw [hexp]; norm_num

end Papers.arxiv_2508_00541
