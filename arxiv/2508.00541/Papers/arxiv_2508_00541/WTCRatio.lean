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

public import PaperLib.Optimization.WassersteinDRO.TransportDuality
public import Papers.arxiv_2508_00541.Model

import Mathlib.Basic.Real.Basic

/-!
# Waste-to-Consumption Ratio Reformulations and Conic Duality

This module formalizes the distributionally robust quick-response production planning models under
an explicit waste-to-consumption (WTC) ratio constraint for `arXiv:2508.00541`:

1. Exact reformulation of the fractional WTC ratio constraint across an ambiguity set of
   probability measures on `[yl, yu]` (`0 < yl`) as a single worst-case expectation constraint of
   the convex piecewise-affine surrogate loss `wtcLoss`.
2. Tractable linear-program reformulation under the Ben–Tal–Hochman mean–MAD ambiguity set
   `Optimization.meanMADAmbiguity yl yu μ σ` over the demand-scaled policy domain
   `demandPolicySet p yl yu`, together with a concrete counterexample on the unscaled market-size
   domain `intervalPolicySet yl yu`.
3. Tractable second-order cone program (SOCP) reformulation under the empirical type-2 Wasserstein
   ambiguity ball `wassersteinBall2 yl yu yHat ε` via strong transport duality and one-dimensional
   quadratic-interval conic duality.
4. A concrete non-degenerate intended-domain sanity witness simultaneously inhabiting both
   ambiguity sets (each with at least two distinct distributions) and exhibiting a strict
   quick-response policy (`q < x`) that satisfies the robust WTC constraint and achieves strictly
   positive worst-case profit under both ambiguity sets.

All declarations live in `namespace Papers.arxiv_2508_00541` under standard Lean axioms.

## Main declarations

- **Fractional WTC ratio linearization and convex surrogate equivalence**:
  `unsoldGoods_add_unusedFabric`, `totalWaste_sub_tau_fulfilledDemand`,
  `integrable_unsoldGoods_of_compl_Icc_eq_zero`, `integrable_unusedFabric_of_compl_Icc_eq_zero`,
  `integrable_fulfilledDemand_of_compl_Icc_eq_zero`, `integrable_wtcLoss_of_compl_Icc_eq_zero`,
  `min_realizedDemand_le_integral_fulfilledDemand`, `integral_fulfilledDemand_pos`,
  `wtcRatio_le_iff_integral_wtcLoss_nonpos`, `bddAbove_integral_wtcLoss_image`,
  `wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos`, `wtcRatio_demand_lower_eq_zero`,
  `demand_lower_wtc_feasible`.
- **Mean–MAD WTC linear reformulation and domain counterexample**:
  `convexOn_wtcLoss_Icc`, `sSup_wtcLoss_meanMADAmbiguity_eq`, `meanMAD_wtc_constraint_iff`,
  `meanMAD_wtc_dro_equiv_lp`, `meanMAD_wtc_intervalPolicySet_counterexample`.
- **Type-2 Wasserstein WTC second-order conic reformulation**:
  `wasserstein_wtc_constraint_iff_socp`, `wasserstein_wtc_dro_equiv_socp`,
  `yl_mem_wtc_feasible_intervalPolicySet`.
- **Joint intended-domain non-vacuity witness**: `exists_intended_domain_joint_witness`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541`):
- `\label{sec:WTC-constr_theory}`, `\eqref{eq:DRO_WTC_constraint}`,
  `\eqref{eq:wce_ratio}`, `\eqref{eq:wce_constraint}`: `unsoldGoods_add_unusedFabric`,
  `totalWaste_sub_tau_fulfilledDemand`, `integral_fulfilledDemand_pos`,
  `wtcRatio_le_iff_integral_wtcLoss_nonpos`, `wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos`.
- `\label{prop:mean-MAD_WTC}`, `\eqref{eq:mean-MAD_WTC}`: `convexOn_wtcLoss_Icc`,
  `sSup_wtcLoss_meanMADAmbiguity_eq`, `meanMAD_wtc_constraint_iff`, `meanMAD_wtc_dro_equiv_lp`.
- `\label{prop:Wass_WTC}`: `wasserstein_wtc_constraint_iff_socp`, `wasserstein_wtc_dro_equiv_socp`.

## Formalization Notes

In `\label{prop:mean-MAD_WTC}` (`\eqref{eq:mean-MAD_WTC}`), the display program writes the stage-1
box constraint as `x, q ∈ [yl, yu]` (`intervalPolicySet yl yu`), whereas the proof (and the cited
three-point objective reduction from `\label{prop:DRO_mean_MAD_equiv}`) evaluates the endpoint
branches using `d_yl ≤ q ≤ x ≤ d_yu` (`demandPolicySet p yl yu`), namely
`max (x - (1 + τ) * d_yl) (-τ * x) = x - (1 + τ) * d_yl`,
`max (x - (1 + τ) * d_yu) (-τ * x) = -τ * x`, `Π(x, q, yl) = profitPiece1`, and
`Π(x, q, yu) = profitPiece3`. Accordingly, `meanMAD_wtc_dro_equiv_lp` states the exact equivalence
on `demandPolicySet p yl yu`, while `meanMAD_wtc_intervalPolicySet_counterexample` exhibits valid
model parameters under which the optimal values on `intervalPolicySet yl yu` differ (`11 / 50` vs.
`49 / 50`). See `README.md#formalization-notes` for full details.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Convex Surrogate Reformulation of the Fractional WTC Ratio Constraint -/

/-- For any feasible policy `q ≤ x`, the sum of unsold finished goods and unused stage-1 fabric
simplifies to total deadstock `max (x - realizedDemand p y) 0`. -/
theorem unsoldGoods_add_unusedFabric {p x q y : ℝ} (hqx : q ≤ x) :
    unsoldGoods p q y + unusedFabric p x q y = max (x - realizedDemand p y) 0 := by
  rw [unsoldGoods_apply, unusedFabric_apply, quickResponseQty_eq_ite hqx]
  split_ifs with h₁ h₂
  · rw [sub_zero, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith [not_lt.mp h₁]), zero_add,
      show x - q - (realizedDemand p y - q) = x - realizedDemand p y by ring]
  · rw [max_eq_right (by linarith [not_le.mp h₂]), show x - q - (x - q) = 0 by ring,
      max_self, add_zero, max_eq_right (by linarith [not_le.mp h₂])]

/-- Pointwise linearization of the fractional WTC numerator minus `τ` times fulfilled demand:
when `q ≤ x` and `-1 ≤ τ`, total waste minus `τ * fulfilledDemand p x q y` equals the convex
piecewise-affine surrogate `wtcLoss p τ x y`. -/
theorem totalWaste_sub_tau_fulfilledDemand {p τ x q y : ℝ} (hqx : q ≤ x) (hτ : -1 ≤ τ) :
    unsoldGoods p q y + unusedFabric p x q y - τ * fulfilledDemand p x q y =
      wtcLoss p τ x y := by
  rw [unsoldGoods_add_unusedFabric hqx, fulfilledDemand_eq_min hqx, wtcLoss_apply]
  by_cases hdx : realizedDemand p y ≤ x
  · have hmax : -τ * x ≤ x - (1 + τ) * realizedDemand p y := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + τ) (sub_nonneg.mpr hdx)]
    rw [max_eq_left (sub_nonneg.mpr hdx), min_eq_left hdx, max_eq_left hmax]; ring
  · push Not at hdx
    have hmax : x - (1 + τ) * realizedDemand p y ≤ -τ * x := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + τ) (sub_nonpos.mpr hdx.le)]
    rw [max_eq_right (sub_nonpos.mpr hdx.le), min_eq_right hdx.le, max_eq_right hmax]; ring

private lemma ae_mem_Icc_of_compl_eq_zero {yl yu : ℝ} {Q : MeasureTheory.Measure ℝ}
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) : ∀ᵐ y ∂Q, y ∈ Set.Icc yl yu := by
  rwa [MeasureTheory.ae_iff]

private lemma integrable_of_continuous_of_compl_Icc_eq_zero {yl yu : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) : MeasureTheory.Integrable f Q := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) hf.continuousOn
  refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy using hC y hy

/-- Integrability of `unsoldGoods p q` under any finite measure supported on `Set.Icc yl yu`. -/
theorem integrable_unsoldGoods_of_compl_Icc_eq_zero (p q : ℝ) {yl yu : ℝ}
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    MeasureTheory.Integrable (unsoldGoods p q) Q :=
  integrable_of_continuous_of_compl_Icc_eq_zero (continuous_unsoldGoods p q) hsupp

/-- Integrability of `unusedFabric p x q` under any finite measure supported on `Set.Icc yl yu`. -/
theorem integrable_unusedFabric_of_compl_Icc_eq_zero (p x q : ℝ) {yl yu : ℝ}
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    MeasureTheory.Integrable (unusedFabric p x q) Q :=
  integrable_of_continuous_of_compl_Icc_eq_zero (continuous_unusedFabric p x q) hsupp

/-- Integrability of `fulfilledDemand p x q` under any finite measure supported on
`Set.Icc yl yu`. -/
theorem integrable_fulfilledDemand_of_compl_Icc_eq_zero (p x q : ℝ) {yl yu : ℝ}
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    MeasureTheory.Integrable (fulfilledDemand p x q) Q :=
  integrable_of_continuous_of_compl_Icc_eq_zero (continuous_fulfilledDemand p x q) hsupp

/-- Integrability of `wtcLoss p τ x` under any finite measure supported on `Set.Icc yl yu`. -/
theorem integrable_wtcLoss_of_compl_Icc_eq_zero (p τ x : ℝ) {yl yu : ℝ}
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    MeasureTheory.Integrable (wtcLoss p τ x) Q :=
  integrable_of_continuous_of_compl_Icc_eq_zero (continuous_wtcLoss p τ x) hsupp

/-- Expected fulfilled demand under any probability measure `Q` supported on `Set.Icc yl yu` is
bounded below by `min (realizedDemand p yl) x` whenever `p ≤ 1` and `q ≤ x`. -/
theorem min_realizedDemand_le_integral_fulfilledDemand {yl yu p x q : ℝ}
    (hp : p ≤ 1) (hqx : q ≤ x) {Q : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure Q] (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    min (realizedDemand p yl) x ≤ ∫ y, fulfilledDemand p x q y ∂Q := by
  have hconst : ∫ _ : ℝ, min (realizedDemand p yl) x ∂Q = min (realizedDemand p yl) x := by simp
  rw [← hconst]
  refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
    (integrable_fulfilledDemand_of_compl_Icc_eq_zero p x q hsupp) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
  rw [fulfilledDemand_eq_min hqx]
  exact min_le_min_right x (realizedDemand_mono hp hy.1)

/-- Strict positivity of expected fulfilled demand under any probability measure `Q` supported on
`Set.Icc yl yu` when `0 < yl`, `p < 1`, `0 < x`, and `q ≤ x`. -/
theorem integral_fulfilledDemand_pos {yl yu p x q : ℝ}
    (hyl : 0 < yl) (hp : p < 1) (hx : 0 < x) (hqx : q ≤ x)
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    0 < ∫ y, fulfilledDemand p x q y ∂Q :=
  (lt_min (realizedDemand_pos hp hyl) hx).trans_le
    (min_realizedDemand_le_integral_fulfilledDemand hp.le hqx hsupp)

/-- Per-distribution equivalence between the fractional WTC ratio bound `wtcRatio p x q Q ≤ τ` and
the linear expectation inequality `∫ y, wtcLoss p τ x y ∂Q ≤ 0`. -/
theorem wtcRatio_le_iff_integral_wtcLoss_nonpos {yl yu p τ x q : ℝ}
    (hyl : 0 < yl) (hp : p < 1) (hτ : -1 ≤ τ) (hx : 0 < x) (hqx : q ≤ x)
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    wtcRatio p x q Q ≤ τ ↔ ∫ y, wtcLoss p τ x y ∂Q ≤ 0 := by
  have hden := integral_fulfilledDemand_pos hyl hp hx hqx hsupp
  have hug := integrable_unsoldGoods_of_compl_Icc_eq_zero p q hsupp
  have huf := integrable_unusedFabric_of_compl_Icc_eq_zero p x q hsupp
  have hfd := integrable_fulfilledDemand_of_compl_Icc_eq_zero p x q hsupp
  have hsum : MeasureTheory.Integrable (fun y ↦ unsoldGoods p q y + unusedFabric p x q y) Q :=
    hug.add huf
  rw [wtcRatio_apply, div_le_iff₀ hden]
  have hlin : ∫ y, wtcLoss p τ x y ∂Q =
      ((∫ y, unsoldGoods p q y ∂Q) + ∫ y, unusedFabric p x q y ∂Q) -
        τ * ∫ y, fulfilledDemand p x q y ∂Q := by
    simp_rw [← totalWaste_sub_tau_fulfilledDemand hqx hτ]
    rw [MeasureTheory.integral_sub hsum (hfd.const_mul τ),
      MeasureTheory.integral_add hug huf, MeasureTheory.integral_const_mul]
  rw [hlin]
  exact ⟨sub_nonpos.mpr, sub_nonpos.mp⟩

/-- Uniform upper boundedness of `{∫ y, wtcLoss p τ x y ∂Q | Q ∈ P}` for any family `P` of
probability measures supported on the compact interval `Set.Icc yl yu`. -/
theorem bddAbove_integral_wtcLoss_image (p τ x : ℝ) {yl yu : ℝ}
    {P : Set (MeasureTheory.Measure ℝ)}
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    BddAbove ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ y, wtcLoss p τ x y ∂Q) '' P) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) (continuous_wtcLoss p τ x).continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hprob, hsupp⟩ := hP Q hQ
  have hconst : ∫ _ : ℝ, M ∂Q = M := by simp
  rw [← hconst]
  refine MeasureTheory.integral_mono_ae
    (integrable_wtcLoss_of_compl_Icc_eq_zero p τ x hsupp) (MeasureTheory.integrable_const M) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy)

/-- Exact equivalence of the distributionally robust fractional WTC ratio constraint across a
nonempty ambiguity set `P` of probability measures supported on `Set.Icc yl yu` (`0 < yl`) and the
worst-case expectation constraint `sSup ((fun Q ↦ ∫ y, wtcLoss p τ x y ∂Q) '' P) ≤ 0`. -/
theorem wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos {yl yu p τ x q : ℝ}
    (hyl : 0 < yl) (hp : p < 1) (hτ : 0 ≤ τ) (hx : 0 < x) (hqx : q ≤ x)
    {P : Set (MeasureTheory.Measure ℝ)} (hPne : P.Nonempty)
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    (∀ Q ∈ P, wtcRatio p x q Q ≤ τ) ↔
      sSup ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ y, wtcLoss p τ x y ∂Q) '' P) ≤ 0 := by
  rw [csSup_le_iff (bddAbove_integral_wtcLoss_image p τ x hP) (hPne.image _)]
  constructor
  · rintro hforall _ ⟨Q, hQ, rfl⟩
    obtain ⟨hprob, hsupp⟩ := hP Q hQ
    exact (wtcRatio_le_iff_integral_wtcLoss_nonpos hyl hp (by linarith) hx hqx hsupp).mp
      (hforall Q hQ)
  · intro hforall Q hQ
    obtain ⟨hprob, hsupp⟩ := hP Q hQ
    exact (wtcRatio_le_iff_integral_wtcLoss_nonpos hyl hp (by linarith) hx hqx hsupp).mpr
      (hforall _ ⟨Q, hQ, rfl⟩)

/-- At the conservative baseline policy `(d_yl, d_yl)` (`0 < yl`, `p < 1`), expected fulfilled
demand is strictly positive while both unsold goods and unused fabric vanish almost everywhere on
`Set.Icc yl yu`, yielding zero expected WTC ratio. -/
theorem wtcRatio_demand_lower_eq_zero {yl yu p : ℝ} (hyl : 0 < yl) (hp : p < 1)
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    0 < ∫ y, fulfilledDemand p (realizedDemand p yl) (realizedDemand p yl) y ∂Q ∧
      wtcRatio p (realizedDemand p yl) (realizedDemand p yl) Q = 0 := by
  have hden := integral_fulfilledDemand_pos hyl hp (realizedDemand_pos hp hyl) le_rfl hsupp
  have hug0 : ∫ y, unsoldGoods p (realizedDemand p yl) y ∂Q = 0 := by
    have hae : unsoldGoods p (realizedDemand p yl) =ᵐ[Q] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
      rw [unsoldGoods_apply, max_eq_right (by linarith [realizedDemand_mono hp.le hy.1])]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, smul_zero]
  have huf0 : ∫ y, unusedFabric p (realizedDemand p yl) (realizedDemand p yl) y ∂Q = 0 := by
    have hae : unusedFabric p (realizedDemand p yl) (realizedDemand p yl) =ᵐ[Q]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
      rw [unusedFabric_apply, sub_self, zero_sub,
        max_eq_right (neg_nonpos.mpr (by rw [quickResponseQty_of_ge le_rfl
          (realizedDemand_mono hp.le hy.1), sub_self]))]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const, smul_zero]
  exact ⟨hden, by rw [wtcRatio_apply, hug0, huf0, add_zero, zero_div]⟩

/-- For `0 < yl`, `yl ≤ yu`, `p < 1`, and any nonnegative threshold `0 ≤ τ`, the conservative
demand-scaled policy `(realizedDemand p yl, realizedDemand p yl)` belongs to
`demandPolicySet p yl yu` and satisfies `wtcRatio ≤ τ` (with strictly positive fulfilled-demand
denominator) across every probability measure supported on `Set.Icc yl yu`. -/
theorem demand_lower_wtc_feasible {yl yu p τ : ℝ}
    (hyl : 0 < yl) (hy : yl ≤ yu) (hp : p < 1) (hτ : 0 ≤ τ)
    {P : Set (MeasureTheory.Measure ℝ)}
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    (realizedDemand p yl, realizedDemand p yl) ∈ demandPolicySet p yl yu ∧
      ∀ Q ∈ P, wtcRatio p (realizedDemand p yl) (realizedDemand p yl) Q ≤ τ := by
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rw [mem_demandPolicySet_iff]
    have hd := realizedDemand_mono hp.le hy
    exact ⟨⟨le_rfl, hd⟩, ⟨le_rfl, hd⟩, le_rfl⟩
  · obtain ⟨hprob, hsupp⟩ := hP Q hQ
    rw [(wtcRatio_demand_lower_eq_zero hyl hp hsupp).2]
    exact hτ

/-! ### 2. Mean–MAD WTC Linear Reformulation and Interval-Domain Counterexample -/

/-- Convexity of the surrogate loss `wtcLoss p τ x` in market size `y` on `Set.Icc yl yu`. -/
theorem convexOn_wtcLoss_Icc (p τ x yl yu : ℝ) :
    ConvexOn ℝ (Set.Icc yl yu) (wtcLoss p τ x) := by
  have h₁ : ConvexOn ℝ (Set.Icc yl yu) (fun y : ℝ ↦ x - (1 + τ) * realizedDemand p y) := by
    refine ⟨convex_Icc yl yu, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
    simp only [realizedDemand_apply, smul_eq_mul]
    exact le_of_eq (by linear_combination -x * hab)
  exact (h₁.sup (convexOn_const (-τ * x) (convex_Icc yl yu))).congr
    fun y _ ↦ (wtcLoss_apply p τ x y).symm

/-- Under the mean–MAD ambiguity set `Optimization.meanMADAmbiguity yl yu μ σ`, the worst-case
expectation of `wtcLoss p τ x` equals the three-point linear-max expression `meanMADWTCLhs`
whenever `0 ≤ τ` and `x ∈ Set.Icc (realizedDemand p yl) (realizedDemand p yu)`. -/
theorem sSup_wtcLoss_meanMADAmbiguity_eq {yl μ yu σ p τ x : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1) (hτ : 0 ≤ τ)
    (hx : x ∈ Set.Icc (realizedDemand p yl) (realizedDemand p yu)) :
    sSup ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ y, wtcLoss p τ x y ∂Q) ''
        Optimization.meanMADAmbiguity yl yu μ σ) =
      meanMADWTCLhs p τ yl μ yu σ x := by
  rw [Optimization.sSup_integral_meanMADAmbiguity_eq_of_convexOn hylμ hμyu hσ0 hσub
    (convexOn_wtcLoss_Icc p τ x yl yu), meanMADWTCLhs_apply,
    Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
    Optimization.meanMADWeights_two]
  have hlo : wtcLoss p τ x yl = x - (1 + τ) * realizedDemand p yl := by
    rw [wtcLoss_apply, max_eq_left]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + τ) (sub_nonneg.mpr hx.1)]
  have hhi : wtcLoss p τ x yu = -τ * x := by
    rw [wtcLoss_apply, max_eq_right]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + τ) (sub_nonpos.mpr hx.2)]
  rw [hlo, hhi, wtcLoss_apply]
  ring

/-- For `(x, q) ∈ demandPolicySet p yl yu`, the robust WTC ratio constraint across
`Optimization.meanMADAmbiguity yl yu μ σ` is equivalent to `meanMADWTCLhs p τ yl μ yu σ x ≤ 0`. -/
theorem meanMAD_wtc_constraint_iff {yl μ yu σ p τ x q : ℝ}
    (hyl : 0 < yl) (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1) (hp : p < 1) (hτ : 0 ≤ τ)
    (hxq : (x, q) ∈ demandPolicySet p yl yu) :
    (∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ, wtcRatio p x q Q ≤ τ) ↔
      meanMADWTCLhs p τ yl μ yu σ x ≤ 0 := by
  rw [mem_demandPolicySet_iff] at hxq
  obtain ⟨hx_mem, _, hqx⟩ := hxq
  have hx_pos : 0 < x := (realizedDemand_pos hp hyl).trans_le hx_mem.1
  have hne : (Optimization.meanMADAmbiguity yl yu μ σ).Nonempty :=
    ⟨_, Optimization.meanMADThreePointMeasure_mem_meanMADAmbiguity hylμ hμyu hσ0 hσub⟩
  have hsupp : ∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ,
      MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 :=
    fun _ hQ ↦ ⟨Optimization.isProbabilityMeasure_of_mem_meanMADAmbiguity hQ,
      Optimization.compl_Icc_eq_zero_of_mem_meanMADAmbiguity hQ⟩
  rw [wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos hyl hp hτ hx_pos hqx hne hsupp,
    sSup_wtcLoss_meanMADAmbiguity_eq hylμ hμyu hσ0 hσub hτ hx_mem]

private lemma worstCaseProfit_meanMAD_eq_meanMADObj {yl μ yu σ p c_m c δ x q : ℝ}
    (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hxq : (x, q) ∈ demandPolicySet p yl yu) :
    worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) x q =
      meanMADObj p c_m c δ yl μ yu σ x q := by
  rw [mem_demandPolicySet_iff] at hxq
  obtain ⟨hx_mem, hq_mem, hqx⟩ := hxq
  rw [worstCaseProfit_apply, expectedProfit_def,
    Optimization.sInf_integral_meanMADAmbiguity_eq_of_concaveOn hylμ hμyu hσ0 hσub
      (concaveOn_profitFun_Icc hqx hcδ hp_c yl yu),
    profitFun_of_le hqx hq_mem.1, profitFun_of_ge hqx hx_mem.2,
    meanMADObj_apply, Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
    Optimization.meanMADWeights_two]

private lemma isCompact_intervalPolicySet (a b : ℝ) : IsCompact (intervalPolicySet a b) := by
  have heq : intervalPolicySet a b =
      (Set.Icc a b ×ˢ Set.Icc a b) ∩ {xq : ℝ × ℝ | xq.2 ≤ xq.1} := by
    ext ⟨x, q⟩
    simp only [mem_intervalPolicySet_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd continuous_fst)

/-- Equivalence of the WTC-constrained mean–MAD distributionally robust quick-response problem over
`demandPolicySet p yl yu` and the reduced three-point linear program:
(1) the feasible policy sets coincide;
(2) `worstCaseProfit` coincides with `meanMADObj` throughout `demandPolicySet p yl yu`;
(3) the optimal values (`sSup`) coincide;
(4) the optimal solutions (`IsGreatest`) coincide and an optimal policy exists. -/
theorem meanMAD_wtc_dro_equiv_lp {yl μ yu σ p c_m c δ τ : ℝ}
    (hyl : 0 < yl) (hylμ : yl < μ) (hμyu : μ < yu) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1)
    (hp : p < 1) (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hτ : 0 ≤ τ) :
    let feasDRO := {xq ∈ demandPolicySet p yl yu |
      ∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ, wtcRatio p xq.1 xq.2 Q ≤ τ}
    let feasLP := {xq ∈ demandPolicySet p yl yu | meanMADWTCLhs p τ yl μ yu σ xq.1 ≤ 0}
    let objDRO := fun xq : ℝ × ℝ ↦
      worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) xq.1 xq.2
    let objLP := fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2
    feasDRO = feasLP ∧
      (∀ xq ∈ demandPolicySet p yl yu, objDRO xq = objLP xq) ∧
      sSup (objDRO '' feasDRO) = sSup (objLP '' feasLP) ∧
      (∀ xq : ℝ × ℝ, (xq ∈ feasDRO ∧ IsGreatest (objDRO '' feasDRO) (objDRO xq)) ↔
        (xq ∈ feasLP ∧ IsGreatest (objLP '' feasLP) (objLP xq))) ∧
      ∃ xq ∈ feasLP, IsGreatest (objLP '' feasLP) (objLP xq) := by
  intro feasDRO feasLP objDRO objLP
  have hfeas : feasDRO = feasLP := by
    ext ⟨x, q⟩
    simp only [feasDRO, feasLP, Set.mem_sep_iff]
    exact and_congr_right fun hxq ↦
      meanMAD_wtc_constraint_iff hyl hylμ hμyu hσ0 hσub hp hτ hxq
  have hobj : ∀ xq ∈ demandPolicySet p yl yu, objDRO xq = objLP xq := fun ⟨x, q⟩ hxq ↦
    worstCaseProfit_meanMAD_eq_meanMADObj hylμ hμyu hσ0 hσub hcδ hp_c hxq
  have himg : objDRO '' feasDRO = objLP '' feasLP := by
    rw [hfeas]; exact Set.image_congr fun xq hxq ↦ hobj xq hxq.1
  have hsupp : ∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ,
      MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 :=
    fun _ hQ ↦ ⟨Optimization.isProbabilityMeasure_of_mem_meanMADAmbiguity hQ,
      Optimization.compl_Icc_eq_zero_of_mem_meanMADAmbiguity hQ⟩
  have hd_feas : (realizedDemand p yl, realizedDemand p yl) ∈ feasLP := by
    rw [← hfeas]
    exact demand_lower_wtc_feasible hyl (hylμ.le.trans hμyu.le) hp hτ hsupp
  have hcomp : IsCompact feasLP := by
    have hcont_lhs : Continuous (fun xq : ℝ × ℝ ↦ meanMADWTCLhs p τ yl μ yu σ xq.1) := by
      simp only [meanMADWTCLhs_apply]; fun_prop
    dsimp only [feasLP]; rw [demandPolicySet_def]
    exact (isCompact_intervalPolicySet _ _).inter_right (isClosed_le hcont_lhs continuous_const)
  have hcont_obj : Continuous objLP := by
    dsimp only [objLP]
    simp only [meanMADObj_apply, profitPiece1_apply, profitFun_apply, fulfilledDemand_apply,
      quickResponseQty_apply, profitPiece3_apply]
    fun_prop
  obtain ⟨xq₀, hxq₀_mem, hxq₀_max⟩ := hcomp.exists_isMaxOn ⟨_, hd_feas⟩ hcont_obj.continuousOn
  refine ⟨hfeas, hobj, by rw [himg], fun xq ↦ ?_, xq₀, hxq₀_mem,
    ⟨⟨xq₀, hxq₀_mem, rfl⟩, by rintro _ ⟨xq, hxq, rfl⟩; exact hxq₀_max hxq⟩⟩
  constructor
  · rintro ⟨hxq, hmax⟩
    exact ⟨hfeas ▸ hxq, by rwa [← himg, ← hobj xq hxq.1]⟩
  · rintro ⟨hxq, hmax⟩
    exact ⟨hfeas.symm ▸ hxq, by rwa [himg, hobj xq hxq.1]⟩

/-- Counterexample showing that over the unscaled market-size domain `intervalPolicySet yl yu`,
the WTC-constrained mean–MAD DRO problem and the display linear program need not agree: at
`yl = 1`, `μ = 2`, `yu = 3`, `σ = 1`, `p = 4 / 5`, `c_m = 1 / 20`, `c = 1 / 20`, `δ = 1 / 20`,
and `τ = 10`, all standing assumptions hold and both feasible sets equal `intervalPolicySet 1 3`
(nonempty), while the true DRO optimal value is `11 / 50` and the display LP optimal value is
`49 / 50`. -/
theorem meanMAD_wtc_intervalPolicySet_counterexample :
    let yl : ℝ := 1
    let μ : ℝ := 2
    let yu : ℝ := 3
    let σ : ℝ := 1
    let p : ℝ := 4 / 5
    let c_m : ℝ := 1 / 20
    let c : ℝ := 1 / 20
    let δ : ℝ := 1 / 20
    let τ : ℝ := 10
    let P := Optimization.meanMADAmbiguity yl yu μ σ
    let feasDRO := {xq ∈ intervalPolicySet yl yu | ∀ Q ∈ P, wtcRatio p xq.1 xq.2 Q ≤ τ}
    let feasLP := {xq ∈ intervalPolicySet yl yu | meanMADWTCLhs p τ yl μ yu σ xq.1 ≤ 0}
    0 < yl ∧ yl < μ ∧ μ < yu ∧ 0 ≤ σ ∧
      σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1 ∧
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ c_m ∧ 0 ≤ c ∧ 0 ≤ δ ∧ c + δ + c_m < p ∧ 0 ≤ τ ∧
      feasDRO.Nonempty ∧ feasLP.Nonempty ∧
      sSup ((fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2) '' feasDRO) = 11 / 50 ∧
      sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) '' feasLP) = 49 / 50 ∧
      sSup ((fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2) '' feasDRO) ≠
        sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) '' feasLP) := by
  intro yl μ yu σ p c_m c δ τ P feasDRO feasLP
  have hylμ : yl < μ := by norm_num [yl, μ]
  have hμyu : μ < yu := by norm_num [μ, yu]
  have hσ0 : 0 ≤ σ := by norm_num [σ]
  have hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1 := by norm_num [yl, μ, yu, σ]
  have hPne : P.Nonempty :=
    ⟨_, Optimization.meanMADThreePointMeasure_mem_meanMADAmbiguity hylμ hμyu hσ0 hσub⟩
  have hPsupp : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 :=
    fun _ hQ ↦ ⟨Optimization.isProbabilityMeasure_of_mem_meanMADAmbiguity hQ,
      Optimization.compl_Icc_eq_zero_of_mem_meanMADAmbiguity hQ⟩
  have hfeasDRO_eq : feasDRO = intervalPolicySet yl yu := by
    ext ⟨x, q⟩
    simp only [feasDRO, Set.mem_sep_iff, and_iff_left_iff_imp]
    intro hxq
    rw [mem_intervalPolicySet_iff] at hxq
    obtain ⟨⟨hx1, hx3⟩, _, hqx⟩ := hxq
    have hx_pos : 0 < x := by linarith [show (0 : ℝ) < yl by norm_num [yl]]
    rw [wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos (by norm_num [yl])
      (by norm_num [p]) (by norm_num [τ]) hx_pos hqx hPne hPsupp,
      Optimization.sSup_integral_meanMADAmbiguity_eq_of_convexOn hylμ hμyu hσ0 hσub
        (convexOn_wtcLoss_Icc p τ x yl yu)]
    have hw1 : wtcLoss p τ x yl = x - 11 / 5 := by
      rw [wtcLoss_apply, realizedDemand_apply, max_eq_left]
      · norm_num [p, τ, yl]
      · norm_num [p, τ, yl] at hx1 ⊢; linarith
    have hw3 : wtcLoss p τ x yu = x - 33 / 5 := by
      rw [wtcLoss_apply, realizedDemand_apply, max_eq_left]
      · norm_num [p, τ, yu]
      · norm_num [p, τ, yu, yl] at hx1 ⊢; linarith
    rw [hw1, hw3]; norm_num [yl, μ, yu, σ] at hx3 ⊢; linarith
  have hfeasLP_eq : feasLP = intervalPolicySet yl yu := by
    ext ⟨x, q⟩
    simp only [feasLP, Set.mem_sep_iff, and_iff_left_iff_imp]
    intro hxq
    rw [mem_intervalPolicySet_iff] at hxq
    obtain ⟨⟨hx1, _⟩, _, _⟩ := hxq
    rw [meanMADWTCLhs_apply, Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
      Optimization.meanMADWeights_two, realizedDemand_apply]
    norm_num [yl, μ, yu, σ, p, τ] at hx1 ⊢; linarith
  have hdro_val : ∀ xq ∈ intervalPolicySet yl yu,
      worstCaseProfit p c_m c δ P xq.1 xq.2 = 8 / 25 - xq.1 / 20 - xq.2 / 20 := by
    rintro ⟨x, q⟩ hxq
    rw [mem_intervalPolicySet_iff] at hxq
    obtain ⟨_, ⟨hq1, _⟩, hqx⟩ := hxq
    rw [worstCaseProfit_apply, expectedProfit_def,
      Optimization.sInf_integral_meanMADAmbiguity_eq_of_concaveOn hylμ hμyu hσ0 hσub
        (concaveOn_profitFun_Icc hqx (by norm_num [c, δ]) (by norm_num [c, δ, p]) yl yu)]
    have hd1 : realizedDemand p yl ≤ q := by
      rw [realizedDemand_apply]; norm_num [p, yl] at hq1 ⊢; linarith
    have hd3 : realizedDemand p yu ≤ q := by
      rw [realizedDemand_apply]; norm_num [p, yu, yl] at hq1 ⊢; linarith
    rw [profitFun_of_le hqx hd1, profitFun_of_le hqx hd3, profitPiece1_apply, profitPiece1_apply,
      realizedDemand_apply, realizedDemand_apply]
    norm_num [yl, μ, yu, σ, p, c_m, c]; ring
  have hlp_val : ∀ xq ∈ intervalPolicySet yl yu,
      meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2 = 2 / 25 + 3 / 10 * xq.1 := by
    rintro ⟨x, q⟩ _
    rw [meanMADObj_apply, Optimization.meanMADWeights_zero, Optimization.meanMADWeights_one,
      Optimization.meanMADWeights_two, profitPiece1_apply, profitPiece3_apply,
      realizedDemand_apply]
    norm_num [yl, μ, yu, σ, p, c_m, c, δ]; ring
  have h11_mem : ((1 : ℝ), (1 : ℝ)) ∈ intervalPolicySet yl yu := by
    rw [mem_intervalPolicySet_iff]; norm_num [yl, yu]
  have h31_mem : ((3 : ℝ), (1 : ℝ)) ∈ intervalPolicySet yl yu := by
    rw [mem_intervalPolicySet_iff]; norm_num [yl, yu]
  have hsup_dro : sSup ((fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2) '' feasDRO) =
      11 / 50 := by
    rw [hfeasDRO_eq]
    refine IsGreatest.csSup_eq
      ⟨⟨(1, 1), h11_mem, by dsimp only; rw [hdro_val (1, 1) h11_mem]; norm_num⟩, ?_⟩
    rintro _ ⟨xq, hxq, rfl⟩
    dsimp only; rw [hdro_val xq hxq]
    rw [mem_intervalPolicySet_iff] at hxq; norm_num [yl, yu] at hxq; linarith
  have hsup_lp : sSup ((fun xq : ℝ × ℝ ↦ meanMADObj p c_m c δ yl μ yu σ xq.1 xq.2) '' feasLP) =
      49 / 50 := by
    rw [hfeasLP_eq]
    refine IsGreatest.csSup_eq
      ⟨⟨(3, 1), h31_mem, by dsimp only; rw [hlp_val (3, 1) h31_mem]; norm_num⟩, ?_⟩
    rintro _ ⟨xq, hxq, rfl⟩
    dsimp only; rw [hlp_val xq hxq]
    rw [mem_intervalPolicySet_iff] at hxq; norm_num [yl, yu] at hxq; linarith
  refine ⟨by norm_num [yl], hylμ, hμyu, hσ0, hσub, by norm_num [p], by norm_num [c_m],
    by norm_num [c], by norm_num [δ], by norm_num [c, δ, c_m, p], by norm_num [τ],
    hfeasDRO_eq ▸ ⟨(1, 1), h11_mem⟩, hfeasLP_eq ▸ ⟨(1, 1), h11_mem⟩, hsup_dro, hsup_lp, ?_⟩
  rw [hsup_dro, hsup_lp]; norm_num

/-! ### 3. Type-2 Wasserstein WTC Second-Order Conic Reformulation -/

private lemma uniformProbMeasure_compl_Icc_eq_zero {N : ℕ} {yl yu : ℝ} {yHat : Fin N → ℝ}
    (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu) :
    MeasureTheory.uniformProbMeasure yHat (Set.Icc yl yu)ᶜ = 0 := by
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : yHat i ∉ (Set.Icc yl yu)ᶜ := fun h ↦ h (hyHat i)
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma uniformProbMeasure_mem_wassersteinBall2 {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu) (ε : ℝ) :
    MeasureTheory.uniformProbMeasure yHat ∈ wassersteinBall2 yl yu yHat ε := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have _ : MeasureTheory.IsProbabilityMeasure (MeasureTheory.uniformProbMeasure yHat) :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure yHat
  rw [wassersteinBall2_def]
  exact ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 (Set.Icc yl yu)
    (MeasureTheory.uniformProbMeasure yHat) ε (uniformProbMeasure_compl_Icc_eq_zero hyHat)

private lemma dist_rpow_two_eq_sub_sq (a z : ℝ) :
    dist a z ^ (2 : ℝ≥0∞).toReal = (z - a) ^ 2 := by
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.dist_eq, sq_abs]; ring

private lemma bddAbove_sub_dist_sq_Icc {f : ℝ → ℝ} (hf : Continuous f) (yl yu yi lam : ℝ) :
    BddAbove ((fun z : ℝ ↦ f z - lam * dist yi z ^ (2 : ℝ≥0∞).toReal) '' Set.Icc yl yu) :=
  (isCompact_Icc.image ((by fun_prop : Continuous (fun z : ℝ ↦ f z - lam * (z - yi) ^ 2)).congr
    fun z ↦ by rw [dist_rpow_two_eq_sub_sq])).bddAbove

private lemma wassersteinPowerDualObj_two_eq {N : ℕ} (yl yu : ℝ) (yHat : Fin N → ℝ)
    (ε : ℝ) (f : ℝ → ℝ) (α : ℝ) :
    Optimization.wassersteinPowerDualObj 2 (Set.Icc yl yu) yHat
        (fun _ : Fin N ↦ (Fintype.card (Fin N) : ℝ)⁻¹) ε f α =
      ε ^ 2 * α + (N : ℝ)⁻¹ *
        ∑ i : Fin N, sSup ((fun z : ℝ ↦ f z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu) := by
  rw [Optimization.wassersteinPowerDualObj_apply, ENNReal.toReal_ofNat, Real.rpow_two,
    Fintype.card_fin, ← Finset.mul_sum]
  have hsum : (∑ i : Fin N,
      sSup ((fun z : ℝ ↦ f z - α * dist (yHat i) z ^ (2 : ℝ)) '' Set.Icc yl yu)) =
      ∑ i : Fin N, sSup ((fun z : ℝ ↦ f z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext v; refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    dsimp only; rw [Real.rpow_two, Real.dist_eq, sq_abs]; ring_nf
  rw [hsum]; ring

/-- Second-order conic reformulation of the robust WTC ratio constraint over the empirical type-2
Wasserstein ambiguity ball `wassersteinBall2 yl yu yHat ε` when `0 < N`, `0 < yl ≤ yu`,
`yHat i ∈ [yl, yu]`, `p < 1`, `0 ≤ τ`, `0 < ε`, and `0 < x` with `q ≤ x`. -/
theorem wasserstein_wtc_constraint_iff_socp {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hyl : 0 < yl) (hy : yl ≤ yu)
    {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p τ ε x q : ℝ} (hp : p < 1) (hτ : 0 ≤ τ) (hε : 0 < ε) (hx : 0 < x) (hqx : q ≤ x) :
    (∀ Q ∈ wassersteinBall2 yl yu yHat ε, wtcRatio p x q Q ≤ τ) ↔
      ∃ (α : ℝ) (κ β ζ : Fin N → ℝ),
        wassersteinWTCSOCPConstraints p τ yl yu ε yHat x α κ β ζ := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  have hPne : (wassersteinBall2 yl yu yHat ε).Nonempty :=
    ⟨_, uniformProbMeasure_mem_wassersteinBall2 hN hyHat ε⟩
  have hPsupp : ∀ Q ∈ wassersteinBall2 yl yu yHat ε,
      MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 := fun Q hQ ↦ by
    rw [mem_wassersteinBall2_iff] at hQ; exact ⟨hQ.1, hQ.2.1⟩
  rw [wtcRatio_forall_le_iff_sSup_wtcLoss_nonpos hyl hp hτ hx hqx hPne hPsupp]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) (continuous_wtcLoss p τ x).continuousOn
  obtain ⟨α₀, hα₀, _, hleast, hdual_eq⟩ :=
    Optimization.exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top hyHat hw hε
      (continuous_wtcLoss p τ x).measurable
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM z hz)
  rw [← MeasureTheory.uniformProbMeasure_def, ← wassersteinBall2_def] at hdual_eq
  have hdual_iff :
      sSup ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ y, wtcLoss p τ x y ∂Q) ''
          wassersteinBall2 yl yu yHat ε) ≤ 0 ↔
        ∃ α ≥ 0, ε ^ 2 * α + (N : ℝ)⁻¹ * ∑ i : Fin N,
          sSup ((fun z : ℝ ↦ wtcLoss p τ x z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu) ≤ 0 := by
    refine ⟨fun hsup ↦ ⟨α₀, hα₀, by rw [← wassersteinPowerDualObj_two_eq, hdual_eq]; exact hsup⟩,
      ?_⟩
    rintro ⟨α, hα, hle⟩
    have hα₀_le := hleast.2 ⟨α, ⟨hα, fun i _ ↦
      bddAbove_sub_dist_sq_Icc (continuous_wtcLoss p τ x) yl yu (yHat i) α⟩, rfl⟩
    rw [hdual_eq, wassersteinPowerDualObj_two_eq] at hα₀_le
    exact hα₀_le.trans hle
  rw [hdual_iff]
  have hpoint : ∀ (α : ℝ) (_ : 0 ≤ α) (i : Fin N) (κi : ℝ),
      sSup ((fun z : ℝ ↦ wtcLoss p τ x z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu) ≤ κi ↔
        -τ * x ≤ κi ∧
        ∃ βi ≥ 0, ∃ ζi ≥ 0,
          socPoint2 (α * yHat i ^ 2 - x + βi * yl - ζi * yu + κi + α)
            ((1 + τ) * (1 - p) - βi + ζi - 2 * α * yHat i)
            (α * yHat i ^ 2 - x + βi * yl - ζi * yu + κi - α) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
          0 ≤ α * yHat i ^ 2 - x + βi * yl - ζi * yu + κi := by
    intro α hα i κi
    let g : ℝ → ℝ := fun z ↦ wtcLoss p τ x z - α * (z - yHat i) ^ 2
    let g₁ : ℝ → ℝ := fun z ↦ x - (1 + τ) * (1 - p) * z - α * (z - yHat i) ^ 2
    rw [← csSup_affine_sub_quad_Icc_le_iff_soc hy hα,
      csSup_le_iff (isCompact_Icc.image (by fun_prop : Continuous g)).bddAbove
        ((Set.nonempty_Icc.mpr hy).image g),
      csSup_le_iff (isCompact_Icc.image (by fun_prop : Continuous g₁)).bddAbove
        ((Set.nonempty_Icc.mpr hy).image g₁)]
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · have h_at := hall _ ⟨yHat i, hyHat i, rfl⟩
        dsimp only [g] at h_at; rw [wtcLoss_apply] at h_at
        linarith [le_max_right (x - (1 + τ) * realizedDemand p (yHat i)) (-τ * x)]
      · rintro _ ⟨z, hz, rfl⟩
        have h_at := hall _ ⟨z, hz, rfl⟩
        dsimp only [g, g₁] at h_at ⊢; rw [wtcLoss_apply, realizedDemand_apply] at h_at
        linarith [le_max_left (x - (1 + τ) * ((1 - p) * z)) (-τ * x),
          show x - (1 + τ) * (1 - p) * z = x - (1 + τ) * ((1 - p) * z) by ring]
    · rintro ⟨hκ, hall₁⟩ _ ⟨z, hz, rfl⟩
      have h₁ := hall₁ _ ⟨z, hz, rfl⟩
      dsimp only [g, g₁] at h₁ ⊢; rw [wtcLoss_apply, realizedDemand_apply]
      have hquad_nn : 0 ≤ α * (z - yHat i) ^ 2 := mul_nonneg hα (sq_nonneg _)
      exact sub_le_iff_le_add.mpr (max_le
        (by linarith [show x - (1 + τ) * ((1 - p) * z) = x - (1 + τ) * (1 - p) * z by ring])
        (by linarith))
  constructor
  · rintro ⟨α, hα, hsum_le⟩
    let κ : Fin N → ℝ := fun i ↦
      sSup ((fun z : ℝ ↦ wtcLoss p τ x z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu)
    have hall := fun i ↦ (hpoint α hα i (κ i)).mp le_rfl
    choose β hβ_ex using fun i ↦ (hall i).2
    choose ζ hζ_spec using fun i ↦ (hβ_ex i).2
    refine ⟨α, κ, β, ζ, ?_⟩
    rw [wassersteinWTCSOCPConstraints_iff]
    exact ⟨hα, fun i ↦ (hβ_ex i).1, fun i ↦ (hζ_spec i).1, hsum_le,
      fun i ↦ (hζ_spec i).2.1, fun i ↦ (hζ_spec i).2.2, fun i ↦ (hall i).1⟩
  · rintro ⟨α, κ, β, ζ, hcons⟩
    rw [wassersteinWTCSOCPConstraints_iff] at hcons
    obtain ⟨hα, hβ, hζ, hsum_le, hsoc, hnn, hκ⟩ := hcons
    refine ⟨α, hα, ?_⟩
    have hsum_mono : ∑ i : Fin N,
        sSup ((fun z : ℝ ↦ wtcLoss p τ x z - α * (z - yHat i) ^ 2) '' Set.Icc yl yu) ≤
          ∑ i : Fin N, κ i := Finset.sum_le_sum fun i _ ↦
      (hpoint α hα i (κ i)).mpr ⟨hκ i, β i, hβ i, ζ i, hζ i, hsoc i, hnn i⟩
    linarith [mul_le_mul_of_nonneg_left hsum_mono (inv_nonneg.mpr (Nat.cast_nonneg N))]

private lemma isGreatest_wassersteinSOCPObj_fixed_policy {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε x q : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε) (hqx : q ≤ x) :
    IsGreatest {v : ℝ | ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
      (worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q) := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
  let fneg : ℝ → ℝ := fun z ↦ -profitFun p c_m c δ x q z
  have hfneg_cont : Continuous fneg := (continuous_profitFun p c_m c δ x q).neg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) hfneg_cont.continuousOn
  obtain ⟨lam₀, hlam₀, _, hleast, hdual_eq⟩ :=
    Optimization.exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top hyHat
      (MeasureTheory.isWeightVec_uniform (ι := Fin N)) hε hfneg_cont.measurable
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM z hz)
  rw [← MeasureTheory.uniformProbMeasure_def, ← wassersteinBall2_def] at hdual_eq
  have hsup_neg : sSup ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, fneg z ∂Q) ''
        wassersteinBall2 yl yu yHat ε) =
      -worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q := by
    rw [worstCaseProfit_apply, expectedProfit_def]
    have himg : (fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, fneg z ∂Q) ''
          wassersteinBall2 yl yu yHat ε =
        Neg.neg '' ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, profitFun p c_m c δ x q z ∂Q) ''
          wassersteinBall2 yl yu yHat ε) := by
      ext v; simp [fneg, MeasureTheory.integral_neg, neg_eq_iff_eq_neg]
    rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]
  have hinner_neg : ∀ (lam : ℝ) (i : Fin N),
      sSup ((fun z : ℝ ↦ fneg z - lam * (z - yHat i) ^ 2) '' Set.Icc yl yu) =
        -sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
          Set.Icc yl yu) := by
    intro lam i
    have himg : (fun z : ℝ ↦ fneg z - lam * (z - yHat i) ^ 2) '' Set.Icc yl yu =
        Neg.neg '' ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
          Set.Icc yl yu) := by
      ext v; simp only [Set.mem_image, fneg]
      exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, by linarith⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hv⟩ ↦ ⟨z, hz, by linarith⟩⟩
    rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]
  have hpoint : ∀ (lam : ℝ) (_ : 0 ≤ lam) (i : Fin N) (γi : ℝ),
      γi ≤ sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
          Set.Icc yl yu) ↔
        γi ≤ profitPiece3 p c_m c δ x q ∧
        (∃ θi ≥ 0, ∃ ηi ≥ 0,
          socPoint2 (lam * yHat i ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi + lam)
            (p * (1 - p) - θi + ηi - 2 * lam * yHat i)
            (lam * yHat i ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi - lam) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
          0 ≤ lam * yHat i ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi) ∧
        (∃ φi ≥ 0, ∃ ψi ≥ 0,
          socPoint2 (lam * yHat i ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi + lam)
            ((p - (c + δ)) * (1 - p) - φi + ψi - 2 * lam * yHat i)
            (lam * yHat i ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi - lam) ∈
              ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
          0 ≤ lam * yHat i ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi) := by
    intro lam hlam i γi
    let h₀ : ℝ → ℝ := fun z ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2
    let h₁ : ℝ → ℝ := fun z ↦ (p * (1 - p)) * z + (-c_m * x - c * q) + lam * (z - yHat i) ^ 2
    let h₂ : ℝ → ℝ := fun z ↦
      ((p - (c + δ)) * (1 - p)) * z + (-c_m * x + δ * q) + lam * (z - yHat i) ^ 2
    have hsoc₁ := le_csInf_quad_Icc_iff_soc (yl := yl) (yu := yu) (slope := p * (1 - p))
      (constPart := -c_m * x - c * q) (yi := yHat i) (γi := γi) (lam := lam) hy hlam
    have hsoc₂ := le_csInf_quad_Icc_iff_soc (yl := yl) (yu := yu)
      (slope := (p - (c + δ)) * (1 - p)) (constPart := -c_m * x + δ * q)
      (yi := yHat i) (γi := γi) (lam := lam) hy hlam
    simp only [show ∀ θi ηi : ℝ, lam * yHat i ^ 2 + (-c_m * x - c * q) + θi * yl - ηi * yu - γi =
      lam * yHat i ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi from fun _ _ ↦ by ring] at hsoc₁
    simp only [show ∀ φi ψi : ℝ, lam * yHat i ^ 2 + (-c_m * x + δ * q) + φi * yl - ψi * yu - γi =
      lam * yHat i ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi from fun _ _ ↦ by ring] at hsoc₂
    rw [← hsoc₁, ← hsoc₂,
      le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₀)).bddBelow
        ((Set.nonempty_Icc.mpr hy).image h₀),
      le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₁)).bddBelow
        ((Set.nonempty_Icc.mpr hy).image h₁),
      le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₂)).bddBelow
        ((Set.nonempty_Icc.mpr hy).image h₂)]
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have h_at := hall _ ⟨yHat i, hyHat i, rfl⟩
        dsimp only [h₀] at h_at
        rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
        have hle := (min_le_right (profitPiece1 p c_m c x q (yHat i))
          (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q))).trans
          (min_le_right _ _)
        linarith
      · rintro _ ⟨z, hz, rfl⟩
        have h_at := hall _ ⟨z, hz, rfl⟩
        dsimp only [h₀, h₁] at h_at ⊢
        rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
        have hle : γi ≤ profitPiece1 p c_m c x q z + lam * (z - yHat i) ^ 2 := by
          linarith [min_le_left (profitPiece1 p c_m c x q z)
            (min (profitPiece2 p c_m c δ x q z) (profitPiece3 p c_m c δ x q))]
        rw [profitPiece1_apply, realizedDemand_apply] at hle
        linarith [show p * ((1 - p) * z) = p * (1 - p) * z by ring]
      · rintro _ ⟨z, hz, rfl⟩
        have h_at := hall _ ⟨z, hz, rfl⟩
        dsimp only [h₀, h₂] at h_at ⊢
        rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
        have hle : γi ≤ profitPiece2 p c_m c δ x q z + lam * (z - yHat i) ^ 2 := by
          linarith [(min_le_right (profitPiece1 p c_m c x q z)
            (min (profitPiece2 p c_m c δ x q z) (profitPiece3 p c_m c δ x q))).trans
            (min_le_left _ _)]
        rw [profitPiece2_apply, realizedDemand_apply] at hle
        linarith [show (p - (c + δ)) * ((1 - p) * z) = (p - (c + δ)) * (1 - p) * z by ring]
    · rintro ⟨h₃, hall₁, hall₂⟩ _ ⟨z, hz, rfl⟩
      have h₁_at := hall₁ _ ⟨z, hz, rfl⟩
      have h₂_at := hall₂ _ ⟨z, hz, rfl⟩
      dsimp only [h₀, h₁, h₂] at h₁_at h₂_at ⊢
      rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply]
      have hquad_nn : 0 ≤ lam * (z - yHat i) ^ 2 := mul_nonneg hlam (sq_nonneg _)
      have hp₁ : γi - lam * (z - yHat i) ^ 2 ≤ profitPiece1 p c_m c x q z := by
        rw [profitPiece1_apply, realizedDemand_apply]
        linarith [show p * ((1 - p) * z) = p * (1 - p) * z by ring]
      have hp₂ : γi - lam * (z - yHat i) ^ 2 ≤ profitPiece2 p c_m c δ x q z := by
        rw [profitPiece2_apply, realizedDemand_apply]
        linarith [show (p - (c + δ)) * ((1 - p) * z) = (p - (c + δ)) * (1 - p) * z by ring]
      linarith [le_min hp₁ (le_min hp₂ (by linarith : γi - lam * (z - yHat i) ^ 2 ≤
        profitPiece3 p c_m c δ x q))]
  refine ⟨?_, ?_⟩
  · let γ₀ : Fin N → ℝ := fun i ↦
      sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam₀ * (z - yHat i) ^ 2) '' Set.Icc yl yu)
    have hall₀ := fun i ↦ (hpoint lam₀ hlam₀ i (γ₀ i)).mp le_rfl
    choose θ₀ hθ₀_ex using fun i ↦ (hall₀ i).2.1
    choose η₀ hη₀_spec using fun i ↦ (hθ₀_ex i).2
    choose φ₀ hφ₀_ex using fun i ↦ (hall₀ i).2.2
    choose ψ₀ hψ₀_spec using fun i ↦ (hφ₀_ex i).2
    refine ⟨lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, ?_, ?_⟩
    · rw [wassersteinSOCPConstraints_iff]
      exact ⟨hlam₀, fun i ↦ (hθ₀_ex i).1, fun i ↦ (hη₀_spec i).1, fun i ↦ (hφ₀_ex i).1,
        fun i ↦ (hψ₀_spec i).1, fun i ↦ (hη₀_spec i).2.1, fun i ↦ (hη₀_spec i).2.2,
        fun i ↦ (hψ₀_spec i).2.1, fun i ↦ (hψ₀_spec i).2.2, fun i ↦ (hall₀ i).1⟩
    · have hval := hdual_eq
      rw [hsup_neg, wassersteinPowerDualObj_two_eq] at hval
      have hsum : (∑ i : Fin N,
          sSup ((fun z : ℝ ↦ fneg z - lam₀ * (z - yHat i) ^ 2) '' Set.Icc yl yu)) =
          -∑ i : Fin N, γ₀ i := by simp only [hinner_neg, γ₀, Finset.sum_neg_distrib]
      rw [hsum] at hval; rw [wassersteinSOCPObj_apply]; linarith
  · rintro _ ⟨lam, γ, θ, η, φ, ψ, hcons, rfl⟩
    rw [wassersteinSOCPConstraints_iff] at hcons
    obtain ⟨hlam, hθ, hη, hφ, hψ, hsoc₁, hnn₁, hsoc₂, hnn₂, hγ₃⟩ := hcons
    have hlam₀_le := hleast.2 ⟨lam, ⟨hlam, fun i _ ↦
      bddAbove_sub_dist_sq_Icc hfneg_cont yl yu (yHat i) lam⟩, rfl⟩
    rw [hdual_eq, hsup_neg, wassersteinPowerDualObj_two_eq] at hlam₀_le
    simp only [hinner_neg, Finset.sum_neg_distrib] at hlam₀_le
    have hsum_le : ∑ i : Fin N, γ i ≤ ∑ i : Fin N,
        sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
          Set.Icc yl yu) := Finset.sum_le_sum fun i _ ↦
      (hpoint lam hlam i (γ i)).mpr ⟨hγ₃ i, ⟨θ i, hθ i, η i, hη i, hsoc₁ i, hnn₁ i⟩,
        ⟨φ i, hφ i, ψ i, hψ i, hsoc₂ i, hnn₂ i⟩⟩
    rw [wassersteinSOCPObj_apply]
    linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))]

private lemma profitMin3_le_add (p c_m c δ x₁ q₁ x₂ q₂ y : ℝ) :
    profitMin3 p c_m c δ x₁ q₁ y ≤ profitMin3 p c_m c δ x₂ q₂ y +
      ((|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|) := by
  let B : ℝ := (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|
  have hm₁ := min_le_left (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))
  have hm₂ := (min_le_right (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))).trans (min_le_left _ _)
  have hm₃ := (min_le_right (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))).trans (min_le_right _ _)
  have hd₁ : profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y ≤ B := by
    have heq : profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y =
        -c_m * (x₁ - x₂) + -(c * (q₁ - q₂)) := by
      rw [profitPiece1_apply, profitPiece1_apply]; ring
    calc profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y
        ≤ |-c_m * (x₁ - x₂) + -(c * (q₁ - q₂))| := heq ▸ le_abs_self _
      _ ≤ |-c_m * (x₁ - x₂)| + |-(c * (q₁ - q₂))| := abs_add_le _ _
      _ = |c_m| * |x₁ - x₂| + |c| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg (p - (c + δ) - c_m),
          abs_nonneg (x₁ - x₂), abs_nonneg δ, abs_nonneg (q₁ - q₂)]
  have hd₂ : profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y ≤ B := by
    have heq : profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y =
        -c_m * (x₁ - x₂) + δ * (q₁ - q₂) := by
      rw [profitPiece2_apply, profitPiece2_apply]; ring
    calc profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y
        ≤ |-c_m * (x₁ - x₂) + δ * (q₁ - q₂)| := heq ▸ le_abs_self _
      _ ≤ |-c_m * (x₁ - x₂)| + |δ * (q₁ - q₂)| := abs_add_le _ _
      _ = |c_m| * |x₁ - x₂| + |δ| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg (p - (c + δ) - c_m),
          abs_nonneg (x₁ - x₂), abs_nonneg c, abs_nonneg (q₁ - q₂)]
  have hd₃ : profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂ ≤ B := by
    have heq : profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂ =
        (p - (c + δ) - c_m) * (x₁ - x₂) + δ * (q₁ - q₂) := by
      rw [profitPiece3_apply, profitPiece3_apply]; ring
    calc profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂
        ≤ |(p - (c + δ) - c_m) * (x₁ - x₂) + δ * (q₁ - q₂)| := heq ▸ le_abs_self _
      _ ≤ |(p - (c + δ) - c_m) * (x₁ - x₂)| + |δ * (q₁ - q₂)| := abs_add_le _ _
      _ = |p - (c + δ) - c_m| * |x₁ - x₂| + |δ| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg c_m,
          abs_nonneg (x₁ - x₂), abs_nonneg c, abs_nonneg (q₁ - q₂)]
  rw [profitMin3_apply, profitMin3_apply]
  have hb₁ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece1 p c_m c x₂ q₂ y := by linarith
  have hb₂ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece2 p c_m c δ x₂ q₂ y := by linarith
  have hb₃ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece3 p c_m c δ x₂ q₂ := by linarith
  dsimp only [B] at hb₁ hb₂ hb₃
  linarith [le_min hb₁ (le_min hb₂ hb₃)]

private lemma worstCaseProfit_sub_le {yl yu p c_m c δ x₁ q₁ x₂ q₂ : ℝ}
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (h₁ : q₁ ≤ x₁) (h₂ : q₂ ≤ x₂)
    {P : Set (MeasureTheory.Measure ℝ)} (hPne : P.Nonempty)
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    worstCaseProfit p c_m c δ P x₁ q₁ - worstCaseProfit p c_m c δ P x₂ q₂ ≤
      (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂| := by
  let B : ℝ := (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|
  suffices h : worstCaseProfit p c_m c δ P x₁ q₁ - B ≤ worstCaseProfit p c_m c δ P x₂ q₂ by
    dsimp only [B] at h; linarith
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) (continuous_profitFun p c_m c δ x₁ q₁).continuousOn
  have hbdd₁ : BddBelow ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x₁ q₁ Q) ''
      P) := by
    refine ⟨-M₁, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨hprob, hsupp⟩ := hP Q hQ
    dsimp only; rw [expectedProfit_apply, ← show ∫ _ : ℝ, (-M₁) ∂Q = -M₁ by simp]
    refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
      (integrable_of_continuous_of_compl_Icc_eq_zero
        (continuous_profitFun p c_m c δ x₁ q₁) hsupp) ?_
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
    exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hM₁ y hy)).1
  rw [worstCaseProfit_apply p c_m c δ P x₂ q₂]
  refine le_csInf (hPne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hprob, hsupp⟩ := hP Q hQ
  dsimp only
  have hQ₁ : worstCaseProfit p c_m c δ P x₁ q₁ ≤ expectedProfit p c_m c δ x₁ q₁ Q := by
    rw [worstCaseProfit_apply]; exact csInf_le hbdd₁ ⟨Q, hQ, rfl⟩
  have hint₁ := integrable_of_continuous_of_compl_Icc_eq_zero
    (continuous_profitFun p c_m c δ x₁ q₁) hsupp
  have hint₂ := integrable_of_continuous_of_compl_Icc_eq_zero
    (continuous_profitFun p c_m c δ x₂ q₂) hsupp
  have hdiff : expectedProfit p c_m c δ x₁ q₁ Q - B ≤ expectedProfit p c_m c δ x₂ q₂ Q := by
    rw [expectedProfit_apply, expectedProfit_apply, ← show ∫ _ : ℝ, B ∂Q = B by simp,
      ← MeasureTheory.integral_sub hint₁ (MeasureTheory.integrable_const B)]
    refine MeasureTheory.integral_mono_ae (hint₁.sub (MeasureTheory.integrable_const B)) hint₂ ?_
    filter_upwards with y
    rw [profitFun_eq_profitMin3 h₁ hcδ hp_c, profitFun_eq_profitMin3 h₂ hcδ hp_c]
    have hpt := profitMin3_le_add p c_m c δ x₁ q₁ x₂ q₂ y
    dsimp only [B]; linarith
  linarith

private lemma continuousOn_worstCaseProfit_feasible {yl yu p c_m c δ : ℝ}
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p)
    {P : Set (MeasureTheory.Measure ℝ)} (hPne : P.Nonempty)
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    ContinuousOn (fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2)
      {xq : ℝ × ℝ | xq.2 ≤ xq.1} := by
  let L : ℝ := (|c_m| + |p - (c + δ) - c_m|) + (|c| + |δ|) + 1
  have hL : 0 < L := by positivity
  rw [Metric.continuousOn_iff]
  intro ⟨x₀, q₀⟩ h₀ ε₀ hε₀
  refine ⟨ε₀ / L, div_pos hε₀ hL, fun ⟨x₁, q₁⟩ h₁ hdist ↦ ?_⟩
  dsimp only at h₀ h₁ ⊢
  rw [Real.dist_eq, abs_lt]
  rw [Prod.dist_eq] at hdist
  have hdx : |x₁ - x₀| ≤ max (dist x₁ x₀) (dist q₁ q₀) := by
    simpa only [Real.dist_eq] using le_max_left (dist x₁ x₀) (dist q₁ q₀)
  have hdq : |q₁ - q₀| ≤ max (dist x₁ x₀) (dist q₁ q₀) := by
    simpa only [Real.dist_eq] using le_max_right (dist x₁ x₀) (dist q₁ q₀)
  have hub := worstCaseProfit_sub_le (c_m := c_m) hcδ hp_c h₁ h₀ hPne hP
  have hlb := worstCaseProfit_sub_le (c_m := c_m) hcδ hp_c h₀ h₁ hPne hP
  rw [abs_sub_comm x₀ x₁, abs_sub_comm q₀ q₁] at hlb
  have hmul : max (dist x₁ x₀) (dist q₁ q₀) * L < ε₀ := (lt_div_iff₀ hL).mp hdist
  have hbound : (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₀| + (|c| + |δ|) * |q₁ - q₀| ≤
      max (dist x₁ x₀) (dist q₁ q₀) * L := by
    dsimp only [L]
    nlinarith [abs_nonneg c_m, abs_nonneg (p - (c + δ) - c_m), abs_nonneg c, abs_nonneg δ,
      abs_nonneg (x₁ - x₀)]
  exact ⟨by linarith, by linarith⟩

private lemma wtcLoss_le_add (p τ x₁ x₂ y : ℝ) :
    wtcLoss p τ x₁ y ≤ wtcLoss p τ x₂ y + (1 + |τ|) * |x₁ - x₂| := by
  rw [wtcLoss_apply, wtcLoss_apply]
  have hx := le_abs_self (x₁ - x₂)
  have hτx : (-τ * x₁) - (-τ * x₂) ≤ |τ| * |x₁ - x₂| := by
    have heq : (-τ * x₁) - (-τ * x₂) = -τ * (x₁ - x₂) := by ring
    calc (-τ * x₁) - (-τ * x₂) ≤ |-τ * (x₁ - x₂)| := heq ▸ le_abs_self _
      _ = |τ| * |x₁ - x₂| := by rw [abs_mul, abs_neg]
  exact max_le
    (by nlinarith [le_max_left (x₂ - (1 + τ) * realizedDemand p y) (-τ * x₂),
      abs_nonneg τ, abs_nonneg (x₁ - x₂)])
    (by nlinarith [le_max_right (x₂ - (1 + τ) * realizedDemand p y) (-τ * x₂),
      abs_nonneg (x₁ - x₂)])

private lemma continuous_integral_wtcLoss {yl yu : ℝ} (p τ : ℝ)
    {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) :
    Continuous (fun x : ℝ ↦ ∫ y, wtcLoss p τ x y ∂Q) := by
  let L : ℝ := 1 + |τ|
  have hL : 0 < L := by positivity
  rw [Metric.continuous_iff]
  intro x₀ ε₀ hε₀
  refine ⟨ε₀ / L, div_pos hε₀ hL, fun x₁ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hint₁ := integrable_wtcLoss_of_compl_Icc_eq_zero p τ x₁ hsupp
  have hint₀ := integrable_wtcLoss_of_compl_Icc_eq_zero p τ x₀ hsupp
  rw [← MeasureTheory.integral_sub hint₁ hint₀]
  have hpt : ∀ y : ℝ, |wtcLoss p τ x₁ y - wtcLoss p τ x₀ y| ≤ L * |x₁ - x₀| := fun y ↦ by
    have h₁ := wtcLoss_le_add p τ x₁ x₀ y
    have h₂ := wtcLoss_le_add p τ x₀ x₁ y
    rw [abs_sub_comm x₀ x₁] at h₂
    exact abs_le.mpr ⟨by dsimp only [L]; linarith, by dsimp only [L]; linarith⟩
  have habs_le : |∫ y, (wtcLoss p τ x₁ y - wtcLoss p τ x₀ y) ∂Q| ≤ L * |x₁ - x₀| :=
    (MeasureTheory.abs_integral_le_integral_abs.trans
      (MeasureTheory.integral_mono (hint₁.sub hint₀).abs (MeasureTheory.integrable_const _)
        hpt)).trans_eq (by simp)
  exact habs_le.trans_lt (by linarith [(lt_div_iff₀ hL).mp hdist])

/-- Equivalence of the WTC-constrained empirical type-2 Wasserstein DRO problem over
`intervalPolicySet yl yu` and the joint second-order cone program:
(1) policy WTC feasibility in `intervalPolicySet yl yu` is characterized by
    `wassersteinWTCSOCPConstraints`;
(2) the optimal values (`sSup`) of both problems coincide;
(3) optimal-value attainment (`IsGreatest`) and optimal policies `xq ∈ intervalPolicySet yl yu`
    correspond between both problems, and whenever the WTC-feasible policy set is nonempty, joint
    primal-dual optimal solutions exist. -/
theorem wasserstein_wtc_dro_equiv_socp {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hyl : 0 < yl) (hy : yl ≤ yu)
    {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ τ ε : ℝ} (hp : p < 1) (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p)
    (hτ : 0 ≤ τ) (hε : 0 < ε) :
    let P := wassersteinBall2 yl yu yHat ε
    let feasDRO := {xq ∈ intervalPolicySet yl yu | ∀ Q ∈ P, wtcRatio p xq.1 xq.2 Q ≤ τ}
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
      ∃ (lam α : ℝ) (γ κ θ η φ ψ β ζ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ ∧
        v = wassersteinSOCPObj ε lam γ}
    (∀ xq ∈ intervalPolicySet yl yu, (xq ∈ feasDRO ↔
      ∃ (α : ℝ) (κ β ζ : Fin N → ℝ),
        wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ)) ∧
    sSup (objDRO '' feasDRO) = sSup valsSOCP ∧
    (∀ v : ℝ, IsGreatest (objDRO '' feasDRO) v ↔ IsGreatest valsSOCP v) ∧
    (∀ xq ∈ intervalPolicySet yl yu,
      (xq ∈ feasDRO ∧ IsGreatest (objDRO '' feasDRO) (objDRO xq)) ↔
        ∃ (lam α : ℝ) (γ κ θ η φ ψ β ζ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) ∧
    (feasDRO.Nonempty →
      ∃ xq ∈ feasDRO, ∃ (lam α : ℝ) (γ κ θ η φ ψ β ζ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ ∧
        objDRO xq = wassersteinSOCPObj ε lam γ ∧
        IsGreatest (objDRO '' feasDRO) (objDRO xq) ∧
        IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) := by
  intro P feasDRO objDRO valsSOCP
  have hfeas_iff : ∀ xq ∈ intervalPolicySet yl yu, (xq ∈ feasDRO ↔
      ∃ (α : ℝ) (κ β ζ : Fin N → ℝ),
        wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ) := by
    rintro ⟨x, q⟩ hxq
    obtain ⟨⟨hx_yl, _⟩, _, hqx⟩ := mem_intervalPolicySet_iff.mp hxq
    simp only [feasDRO, Set.mem_sep_iff, hxq, true_and]
    exact wasserstein_wtc_constraint_iff_socp hN hyl hy hyHat hp hτ hε (hyl.trans_le hx_yl) hqx
  have hAB : objDRO '' feasDRO ⊆ valsSOCP := by
    rintro _ ⟨xq, hxq, rfl⟩
    have hqx : xq.2 ≤ xq.1 := (mem_intervalPolicySet_iff.mp hxq.1).2.2
    obtain ⟨α, κ, β, ζ, hwtc⟩ := (hfeas_iff xq hxq.1).mp hxq
    obtain ⟨lam, γ, θ, η, φ, ψ, hsocp, hval⟩ :=
      (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε hqx).1
    exact ⟨xq, hxq.1, lam, α, γ, κ, θ, η, φ, ψ, β, ζ, hsocp, hwtc, hval⟩
  have hBA : ∀ v ∈ valsSOCP, ∃ u ∈ objDRO '' feasDRO, v ≤ u := by
    rintro _ ⟨xq, hxq_pol, lam, α, γ, κ, θ, η, φ, ψ, β, ζ, hsocp, hwtc, rfl⟩
    have hqx : xq.2 ≤ xq.1 := (mem_intervalPolicySet_iff.mp hxq_pol).2.2
    exact ⟨objDRO xq, ⟨xq, (hfeas_iff xq hxq_pol).mpr ⟨α, κ, β, ζ, hwtc⟩, rfl⟩,
      (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε hqx).2
        ⟨lam, γ, θ, η, φ, ψ, hsocp, rfl⟩⟩
  have hB_bdd : BddAbove valsSOCP := by
    have hcont₃ : Continuous (fun xq : ℝ × ℝ ↦ profitPiece3 p c_m c δ xq.1 xq.2) := by
      simp only [profitPiece3_apply]; fun_prop
    obtain ⟨M₃, hM₃⟩ := (isCompact_intervalPolicySet yl yu).exists_bound_of_continuousOn
      hcont₃.continuousOn
    refine ⟨M₃, ?_⟩
    rintro _ ⟨xq, hxq_pol, lam, _, γ, _, θ, η, φ, ψ, _, _, hsocp, _, rfl⟩
    rw [wassersteinSOCPConstraints_iff] at hsocp
    obtain ⟨hlam, _, _, _, _, _, _, _, _, hγ₃⟩ := hsocp
    have hp₃_le : profitPiece3 p c_m c δ xq.1 xq.2 ≤ M₃ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₃ xq hxq_pol)
    have hsum_le : ∑ i : Fin N, γ i ≤ N * M₃ :=
      (Finset.sum_le_sum fun i _ ↦ (hγ₃ i).trans hp₃_le).trans_eq (by simp)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, γ i ≤ M₃ :=
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hN_pos.ne' M₃)
    rw [wassersteinSOCPObj_apply]; nlinarith [sq_nonneg ε]
  have hsup_eq : sSup (objDRO '' feasDRO) = sSup valsSOCP := by
    by_cases hAne : (objDRO '' feasDRO).Nonempty
    · refine le_antisymm (csSup_le_csSup hB_bdd hAne hAB) (csSup_le (hAne.mono hAB) fun v hv ↦ ?_)
      obtain ⟨u, hu, hvu⟩ := hBA v hv
      exact hvu.trans (le_csSup (hB_bdd.mono hAB) hu)
    · have hA_emp : objDRO '' feasDRO = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      have hB_emp : valsSOCP = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        let ⟨u, hu, _⟩ := hBA v hv; hAne ⟨u, hu⟩
      rw [hA_emp, hB_emp]
  have hgreat_iff : ∀ v : ℝ, IsGreatest (objDRO '' feasDRO) v ↔ IsGreatest valsSOCP v :=
    fun v ↦ ⟨fun ⟨hv, hmax⟩ ↦
      ⟨hAB hv, fun w hw ↦ let ⟨u, hu, hwu⟩ := hBA w hw; hwu.trans (hmax hu)⟩,
      fun ⟨hv, hmax⟩ ↦ let ⟨u, hu, hvu⟩ := hBA v hv
        ⟨le_antisymm (hmax (hAB hu)) hvu ▸ hu, fun w hw ↦ hmax (hAB hw)⟩⟩
  have hopt_iff : ∀ xq ∈ intervalPolicySet yl yu,
      (xq ∈ feasDRO ∧ IsGreatest (objDRO '' feasDRO) (objDRO xq)) ↔
        ∃ (lam α : ℝ) (γ κ θ η φ ψ β ζ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          wassersteinWTCSOCPConstraints p τ yl yu ε yHat xq.1 α κ β ζ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ) := by
    intro xq hxq_pol
    have hqx : xq.2 ≤ xq.1 := (mem_intervalPolicySet_iff.mp hxq_pol).2.2
    constructor
    · rintro ⟨hxq_feas, hgreat⟩
      obtain ⟨α, κ, β, ζ, hwtc⟩ := (hfeas_iff xq hxq_pol).mp hxq_feas
      obtain ⟨lam, γ, θ, η, φ, ψ, hsocp, hval⟩ :=
        (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε hqx).1
      exact ⟨lam, α, γ, κ, θ, η, φ, ψ, β, ζ, hsocp, hwtc,
        hval ▸ (hgreat_iff (objDRO xq)).mp hgreat⟩
    · rintro ⟨lam, α, γ, κ, θ, η, φ, ψ, β, ζ, hsocp, hwtc, hgreat⟩
      have hxq_feas : xq ∈ feasDRO := (hfeas_iff xq hxq_pol).mpr ⟨α, κ, β, ζ, hwtc⟩
      have hle₁ := (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε hqx).2
        ⟨lam, γ, θ, η, φ, ψ, hsocp, rfl⟩
      have hle₂ : objDRO xq ≤ wassersteinSOCPObj ε lam γ :=
        hgreat.2 (hAB ⟨xq, hxq_feas, rfl⟩)
      have heq_val : objDRO xq = wassersteinSOCPObj ε lam γ := le_antisymm hle₂ hle₁
      exact ⟨hxq_feas, (hgreat_iff (objDRO xq)).mpr (heq_val ▸ hgreat)⟩
  refine ⟨hfeas_iff, hsup_eq, hgreat_iff, hopt_iff, fun hfeas_ne ↦ ?_⟩
  have hPne : P.Nonempty := ⟨_, uniformProbMeasure_mem_wassersteinBall2 hN hyHat ε⟩
  have hPsupp : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 :=
    fun Q hQ ↦ by rw [mem_wassersteinBall2_iff] at hQ; exact ⟨hQ.1, hQ.2.1⟩
  have hcomp_feas : IsCompact feasDRO := by
    have heq : feasDRO = intervalPolicySet yl yu ∩
        ⋂ Q ∈ P, {xq : ℝ × ℝ | ∫ y, wtcLoss p τ xq.1 y ∂Q ≤ 0} := by
      ext ⟨x, q⟩
      simp only [feasDRO, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine and_congr_right fun hxq ↦ forall₂_congr fun Q hQ ↦ ?_
      obtain ⟨hprob, hsupp⟩ := hPsupp Q hQ
      rw [mem_intervalPolicySet_iff] at hxq
      exact wtcRatio_le_iff_integral_wtcLoss_nonpos hyl hp (by linarith)
        (hyl.trans_le hxq.1.1) hxq.2.2 hsupp
    rw [heq]
    refine (isCompact_intervalPolicySet yl yu).inter_right (isClosed_biInter fun Q hQ ↦ ?_)
    obtain ⟨hprob, hsupp⟩ := hPsupp Q hQ
    exact isClosed_le ((continuous_integral_wtcLoss p τ hsupp).comp continuous_fst)
      continuous_const
  obtain ⟨xq₀, hxq₀_mem, hxq₀_max⟩ := hcomp_feas.exists_isMaxOn hfeas_ne
    ((continuousOn_worstCaseProfit_feasible hcδ hp_c hPne hPsupp).mono fun xq hxq ↦
      (mem_intervalPolicySet_iff.mp hxq.1).2.2)
  have hgreat_dro : IsGreatest (objDRO '' feasDRO) (objDRO xq₀) :=
    ⟨⟨xq₀, hxq₀_mem, rfl⟩, by rintro _ ⟨xq, hxq, rfl⟩; exact hxq₀_max hxq⟩
  have hqx₀ : xq₀.2 ≤ xq₀.1 := (mem_intervalPolicySet_iff.mp hxq₀_mem.1).2.2
  obtain ⟨α₀, κ₀, β₀, ζ₀, hwtc₀⟩ := (hfeas_iff xq₀ hxq₀_mem.1).mp hxq₀_mem
  obtain ⟨lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hsocp₀, hval₀⟩ :=
    (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε hqx₀).1
  exact ⟨xq₀, hxq₀_mem, lam₀, α₀, γ₀, κ₀, θ₀, η₀, φ₀, ψ₀, β₀, ζ₀,
    hsocp₀, hwtc₀, hval₀, hgreat_dro, hval₀ ▸ (hgreat_iff (objDRO xq₀)).mp hgreat_dro⟩

/-- Sufficient condition for WTC feasibility of `(yl, yl)` in `intervalPolicySet yl yu`: whenever
`yl ≤ (1 + τ) * realizedDemand p yl`, `(yl, yl)` satisfies `wtcRatio p yl yl Q ≤ τ` across every
probability measure supported on `Set.Icc yl yu`. -/
theorem yl_mem_wtc_feasible_intervalPolicySet {yl yu p τ : ℝ}
    (hyl : 0 < yl) (hy : yl ≤ yu) (hp : p < 1) (hτ : 0 ≤ τ)
    (hfeas : yl ≤ (1 + τ) * realizedDemand p yl)
    {P : Set (MeasureTheory.Measure ℝ)}
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    (yl, yl) ∈ intervalPolicySet yl yu ∧ ∀ Q ∈ P, wtcRatio p yl yl Q ≤ τ := by
  refine ⟨by rw [mem_intervalPolicySet_iff]; exact ⟨⟨le_rfl, hy⟩, ⟨le_rfl, hy⟩, le_rfl⟩,
    fun Q hQ ↦ ?_⟩
  obtain ⟨hprob, hsupp⟩ := hP Q hQ
  rw [wtcRatio_le_iff_integral_wtcLoss_nonpos hyl hp (by linarith) hyl le_rfl hsupp,
    ← show ∫ _ : ℝ, (0 : ℝ) ∂Q = 0 by simp]
  refine MeasureTheory.integral_mono_ae (integrable_wtcLoss_of_compl_Icc_eq_zero p τ yl hsupp)
    (MeasureTheory.integrable_const 0) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy_mem
  rw [wtcLoss_apply]
  have h1 := mul_le_mul_of_nonneg_left (realizedDemand_mono hp.le hy_mem.1)
    (by linarith : 0 ≤ 1 + τ)
  exact max_le (by linarith) (by nlinarith)

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate intended-domain sanity witness simultaneously inhabiting both the mean–MAD
ambiguity set and the empirical type-2 Wasserstein ambiguity ball (each with at least two distinct
probability distributions) and exhibiting a strict quick-response policy `q < x` in
`demandPolicySet p yl yu` that satisfies the robust WTC ratio constraint and achieves strictly
positive worst-case expected profit under both ambiguity sets. -/
theorem exists_intended_domain_joint_witness :
    let p : ℝ := 3 / 5
    let c : ℝ := 1 / 10
    let c_m : ℝ := 3 / 20
    let δ : ℝ := 1 / 20
    let τ : ℝ := 1 / 2
    let yl : ℝ := 1
    let μ : ℝ := 2
    let yu : ℝ := 3
    let σ : ℝ := 1 / 2
    let yHat : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let ε : ℝ := 1 / 4
    let x : ℝ := realizedDemand p μ
    let q : ℝ := realizedDemand p yl
    p ∈ Set.Ioo 0 1 ∧ 0 < c_m ∧ 0 < c ∧ 0 < δ ∧ c + δ + c_m < p ∧ 0 < τ ∧
      0 < yl ∧ yl < μ ∧ μ < yu ∧ 0 < σ ∧
      σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) < 1 ∧ 0 < ε ∧
      (∃ Q₁ ∈ Optimization.meanMADAmbiguity yl yu μ σ,
        ∃ Q₂ ∈ Optimization.meanMADAmbiguity yl yu μ σ, Q₁ ≠ Q₂) ∧
      (∃ P₁ ∈ wassersteinBall2 yl yu yHat ε,
        ∃ P₂ ∈ wassersteinBall2 yl yu yHat ε, P₁ ≠ P₂) ∧
      q < x ∧ (x, q) ∈ demandPolicySet p yl yu ∧
      (∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ, wtcRatio p x q Q ≤ τ) ∧
      (∀ Q ∈ wassersteinBall2 yl yu yHat ε, wtcRatio p x q Q ≤ τ) ∧
      0 < worstCaseProfit p c_m c δ (Optimization.meanMADAmbiguity yl yu μ σ) x q ∧
      0 < worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q := by
  intro p c c_m δ τ yl μ yu σ yHat ε x q
  have hylμ : yl < μ := by norm_num [yl, μ]
  have hμyu : μ < yu := by norm_num [μ, yu]
  have hσ0 : 0 ≤ σ := by norm_num [σ]
  have hσub : σ / (2 * (μ - yl)) + σ / (2 * (yu - μ)) ≤ 1 := by norm_num [yl, μ, yu, σ]
  have hyHat_mem : ∀ i : Fin 2, yHat i ∈ Set.Icc yl yu := by
    rw [Fin.forall_fin_two]; norm_num [yHat, yl, yu]
  have hqx_lt : q < x := by
    dsimp only [q, x]; rw [realizedDemand_apply, realizedDemand_apply]; norm_num [p, yl, μ]
  have hxq_pol : (x, q) ∈ demandPolicySet p yl yu := by
    rw [mem_demandPolicySet_iff]; dsimp only [x, q]; simp only [realizedDemand_apply]
    norm_num [p, yl, μ, yu]
  have hmad_two : ∃ Q₁ ∈ Optimization.meanMADAmbiguity yl yu μ σ,
      ∃ Q₂ ∈ Optimization.meanMADAmbiguity yl yu μ σ, Q₁ ≠ Q₂ := by
    let Q₁ := Optimization.meanMADThreePointMeasure yl yu μ σ
    let Q₂ := MeasureTheory.uniformProbMeasure yHat
    have hQ₁ := Optimization.meanMADThreePointMeasure_mem_meanMADAmbiguity hylμ hμyu hσ0 hσub
    have hQ₂ : Q₂ ∈ Optimization.meanMADAmbiguity yl yu μ σ := by
      rw [Optimization.mem_meanMADAmbiguity_iff]
      refine ⟨MeasureTheory.isProbabilityMeasure_uniformProbMeasure yHat,
        uniformProbMeasure_compl_Icc_eq_zero hyHat_mem, ?_, ?_⟩
      · rw [MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_two]
        norm_num [yHat, μ]
      · rw [MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_two]
        norm_num [yHat, μ, σ]
    have hne : Q₁ ≠ Q₂ := by
      intro heq
      have hval := congr_arg (fun M : MeasureTheory.Measure ℝ ↦ M ({2} : Set ℝ)) heq
      dsimp only [Q₁, Q₂] at hval
      rw [Optimization.meanMADThreePointMeasure_apply, MeasureTheory.uniformProbMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
        Fin.sum_univ_three, Fin.sum_univ_two, Optimization.meanMADWeights_zero,
        Optimization.meanMADWeights_one, Optimization.meanMADWeights_two] at hval
      have hpt0 : (![yl, μ, yu] : Fin 3 → ℝ) 0 = yl := rfl
      have hpt1 : (![yl, μ, yu] : Fin 3 → ℝ) 1 = μ := rfl
      have hpt2 : (![yl, μ, yu] : Fin 3 → ℝ) 2 = 3 := rfl
      rw [hpt0, hpt1, hpt2] at hval
      have h12 : yl ∉ ({2} : Set ℝ) := by norm_num [yl]
      have h22 : μ ∈ ({2} : Set ℝ) := Set.mem_singleton 2
      have h32 : (3 : ℝ) ∉ ({2} : Set ℝ) := by norm_num
      have hy0 : yHat 0 ∉ ({2} : Set ℝ) := by norm_num [yHat]
      have hy1 : yHat 1 ∉ ({2} : Set ℝ) := by norm_num [yHat]
      rw [Set.indicator_of_notMem h12, Set.indicator_of_mem h22, Set.indicator_of_notMem h32,
        Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy1] at hval
      simp only [Pi.one_apply, mul_zero, mul_one, zero_add, add_zero] at hval
      have hpos : ENNReal.ofReal (1 - σ / (2 * (μ - yl)) - σ / (2 * (yu - μ))) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num [yl, μ, yu, σ]
      exact hpos hval
    exact ⟨Q₁, hQ₁, Q₂, hQ₂, hne⟩
  have hwass_two : ∃ P₁ ∈ wassersteinBall2 yl yu yHat ε,
      ∃ P₂ ∈ wassersteinBall2 yl yu yHat ε, P₁ ≠ P₂ := by
    let yHat' : Fin 2 → ℝ := ![7 / 4, 9 / 4]
    have hyHat'_mem : ∀ i : Fin 2, yHat' i ∈ Set.Icc yl yu := by
      rw [Fin.forall_fin_two]; norm_num [yHat', yl, yu]
    let P₁ := MeasureTheory.uniformProbMeasure yHat
    let P₂ := MeasureTheory.uniformProbMeasure yHat'
    have hP₁ := uniformProbMeasure_mem_wassersteinBall2 (by decide) hyHat_mem ε
    have hP₂ : P₂ ∈ wassersteinBall2 yl yu yHat ε := by
      rw [mem_wassersteinBall2_iff]
      refine ⟨MeasureTheory.isProbabilityMeasure_uniformProbMeasure yHat',
        uniformProbMeasure_compl_Icc_eq_zero hyHat'_mem, ?_⟩
      rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]
      dsimp only [P₁, P₂]
      rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.uniformProbMeasure_def]
      let w₂ : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
      have hbd := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
        (p := 2) two_ne_zero ENNReal.ofNat_ne_top yHat' yHat
        (MeasureTheory.isDiscreteCoupling_diag (w := w₂) fun _ ↦ by dsimp only [w₂]; norm_num)
      rw [ENNReal.toReal_ofNat] at hbd
      refine hbd.trans ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [w₂, Fintype.card_fin, yHat, yHat', Matrix.cons_val_zero, Matrix.cons_val_one,
        edist_dist, Real.dist_eq, ENNReal.rpow_two, ε]
      norm_num [← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    have hne : P₁ ≠ P₂ := by
      intro heq
      have hval := congr_arg (fun M : MeasureTheory.Measure ℝ ↦ M ({3 / 2} : Set ℝ)) heq
      dsimp only [P₁, P₂] at hval
      rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.uniformProbMeasure_def,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
        Fin.sum_univ_two, Fin.sum_univ_two, Fintype.card_fin] at hval
      have ha0 : yHat 0 ∈ ({3 / 2} : Set ℝ) := by norm_num [yHat]
      have ha1 : yHat 1 ∉ ({3 / 2} : Set ℝ) := by norm_num [yHat]
      have hb0 : yHat' 0 ∉ ({3 / 2} : Set ℝ) := by norm_num [yHat']
      have hb1 : yHat' 1 ∉ ({3 / 2} : Set ℝ) := by norm_num [yHat']
      rw [Set.indicator_of_mem ha0, Set.indicator_of_notMem ha1,
        Set.indicator_of_notMem hb0, Set.indicator_of_notMem hb1] at hval
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at hval
      have hpos : ENNReal.ofReal ((2 : ℝ)⁻¹) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
      exact hpos hval
    exact ⟨P₁, hP₁, P₂, hP₂, hne⟩
  have hwtc_mad : ∀ Q ∈ Optimization.meanMADAmbiguity yl yu μ σ, wtcRatio p x q Q ≤ τ := by
    rw [meanMAD_wtc_constraint_iff (by norm_num [yl]) hylμ hμyu hσ0 hσub (by norm_num [p])
      (by norm_num [τ]) hxq_pol, meanMADWTCLhs_apply, Optimization.meanMADWeights_zero,
      Optimization.meanMADWeights_one, Optimization.meanMADWeights_two]
    dsimp only [x]; simp only [realizedDemand_apply]; norm_num [p, τ, yl, μ, yu, σ]
  have hwtc_wass : ∀ Q ∈ wassersteinBall2 yl yu yHat ε, wtcRatio p x q Q ≤ τ := by
    have hx_pos : 0 < x := by dsimp only [x]; rw [realizedDemand_apply]; norm_num [p, μ]
    rw [wasserstein_wtc_constraint_iff_socp (by decide) (by norm_num [yl]) (by norm_num [yl, yu])
      hyHat_mem (by norm_num [p]) (by norm_num [τ]) (by norm_num [ε]) hx_pos hqx_lt.le]
    refine ⟨1, ![-1 / 100, -2 / 5], ![0, 0], ![0, 0], ?_⟩
    rw [wassersteinWTCSOCPConstraints_iff]
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      yHat, yl, yu, ε, p, τ, x, realizedDemand_apply]
    have hsoc0 := (mem_secondOrderCone_socPoint2_iff_sq
      (a := (1 + 1 / 2) * (1 - 3 / 5) - 0 + 0 - 2 * 1 * (3 / 2))
      (c := 1 * (3 / 2) ^ 2 - (1 - 3 / 5) * 2 + 0 * 1 - 0 * 3 + (-1 / 100))
      (lam := 1) (by norm_num) (by norm_num)).mpr (by norm_num)
    have hsoc1 := (mem_secondOrderCone_socPoint2_iff_sq
      (a := (1 + 1 / 2) * (1 - 3 / 5) - 0 + 0 - 2 * 1 * (5 / 2))
      (c := 1 * (5 / 2) ^ 2 - (1 - 3 / 5) * 2 + 0 * 1 - 0 * 3 + (-2 / 5))
      (lam := 1) (by norm_num) (by norm_num)).mpr (by norm_num)
    exact ⟨by norm_num, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, by norm_num,
      ⟨hsoc0, hsoc1⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hprof_pos : ∀ P : Set (MeasureTheory.Measure ℝ), P.Nonempty →
      (∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) →
      0 < worstCaseProfit p c_m c δ P x q := by
    intro P hPne hPsupp
    have hge : (2 / 25 : ℝ) ≤ worstCaseProfit p c_m c δ P x q := by
      rw [worstCaseProfit_apply]
      refine le_csInf (hPne.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      obtain ⟨hprob, hsupp⟩ := hPsupp Q hQ
      dsimp only; rw [expectedProfit_apply, ← show ∫ _ : ℝ, (2 / 25 : ℝ) ∂Q = 2 / 25 by simp]
      refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
        (integrable_of_continuous_of_compl_Icc_eq_zero
          (continuous_profitFun p c_m c δ x q) hsupp) ?_
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
      rw [profitFun_eq_profitMin3 hqx_lt.le (by norm_num [c, δ]) (by norm_num [c, δ, p]),
        profitMin3_apply, profitPiece1_apply, profitPiece2_apply, profitPiece3_apply]
      dsimp only [x, q]; simp only [realizedDemand_apply]
      have hy1 : 1 ≤ y := hy.1
      refine le_min ?_ (le_min ?_ ?_)
      · norm_num [p, c_m, c, yl, μ]; linarith
      · norm_num [p, c_m, c, δ, yl, μ]; linarith
      · norm_num [p, c_m, c, δ, yl, μ]
    linarith
  have hmad_pos := hprof_pos _ ⟨_, Optimization.meanMADThreePointMeasure_mem_meanMADAmbiguity
    hylμ hμyu hσ0 hσub⟩ fun _ hQ ↦
      ⟨Optimization.isProbabilityMeasure_of_mem_meanMADAmbiguity hQ,
        Optimization.compl_Icc_eq_zero_of_mem_meanMADAmbiguity hQ⟩
  have hwass_pos := hprof_pos _ ⟨_, uniformProbMeasure_mem_wassersteinBall2 (by decide)
    hyHat_mem ε⟩ fun _ hQ ↦ by rw [mem_wassersteinBall2_iff] at hQ; exact ⟨hQ.1, hQ.2.1⟩
  exact ⟨by norm_num [p], by norm_num [c_m], by norm_num [c], by norm_num [δ],
    by norm_num [c, δ, c_m, p], by norm_num [τ], by norm_num [yl], hylμ, hμyu,
    by norm_num [σ], by norm_num [yl, μ, yu, σ], by norm_num [ε],
    hmad_two, hwass_two, hqx_lt, hxq_pol, hwtc_mad, hwtc_wass, hmad_pos, hwass_pos⟩

end Papers.arxiv_2508_00541
