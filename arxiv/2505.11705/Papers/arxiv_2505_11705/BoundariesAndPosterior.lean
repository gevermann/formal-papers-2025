module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Posterior Model Probabilities, Inconsistency Regions, and Threshold Analysis

Formalization of Sections 5 (`\label{pprob}`) and 6 (`\label{conc}`) of `arXiv:2505.11705v1`:

- **Section 5**: Positivity, unit-interval bounds, strict antitonicity, and convergence-in-measure
  transfers for the null posterior probability `posteriorProbNull bf = (1 + bf)⁻¹`.
- **Section 6**: Positivity and exact characterization of the inconsistency boundaries
  (`boundaryIP`, `boundaryIPH`, `paperBoundaryZS`, `trueBoundaryBayarri`, `trueBoundaryZS`),
  variational properties of `laplaceExpZS` and `trueBoundaryZS`, strict ordering across boundaries
  and strict inclusions of inconsistency sets, strict antitonicity of the consistent-regime
  boundaries alongside non-monotonicity of `trueBoundaryBayarri`, asymptotic limits at `1⁺` and
  `+∞` (including refuting the claimed `∞` limit for Bayarri's $g$-prior), and explicit separation
  witnesses between literal source sets and exact inconsistency regions for `ZS` and `Bayarri`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2505_11705

/-! ### Section 5: Posterior Model Probability `posteriorProbNull` -/

section PosteriorProbability

/-- Equal-prior posterior probability of $M_0$ is strictly positive when `0 < bf`. -/
theorem posteriorProbNull_pos {bf : ℝ} (hbf : 0 < bf) : 0 < posteriorProbNull bf := by
  rw [posteriorProbNull_def]; positivity

/-- Equal-prior posterior probability of $M_0$ is strictly less than `1` when `0 < bf`. -/
theorem posteriorProbNull_lt_one {bf : ℝ} (hbf : 0 < bf) : posteriorProbNull bf < 1 := by
  rw [posteriorProbNull_def]; exact inv_lt_one_of_one_lt₀ (by linarith)

/-- `posteriorProbNull` is strictly antitone on `(0, ∞)`. -/
theorem strictAntiOn_posteriorProbNull : StrictAntiOn posteriorProbNull (Ioi (0 : ℝ)) := by
  intro a ha b hb hab; rw [posteriorProbNull_def, posteriorProbNull_def]
  exact (inv_lt_inv₀ (by linarith [mem_Ioi.mp hb])
    (by linarith [mem_Ioi.mp ha])).mpr (by linarith)

/-- `posteriorProbNull` is antitone on `[0, ∞)`. -/
theorem antitoneOn_posteriorProbNull : AntitoneOn posteriorProbNull (Ici (0 : ℝ)) := by
  intro a ha b hb hab; rw [posteriorProbNull_def, posteriorProbNull_def]
  exact (inv_le_inv₀ (by linarith [mem_Ici.mp hb])
    (by linarith [mem_Ici.mp ha])).mpr (by linarith)

/-- Pointwise antitonicity of `posteriorProbNull` on `[0, ∞)`. -/
theorem posteriorProbNull_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    posteriorProbNull b ≤ posteriorProbNull a :=
  antitoneOn_posteriorProbNull ha (ha.trans hab) hab

/-- If `BF` is consistent under the null (`BF → 0` in measure), then `posteriorProbNull ∘ BF → 1`
in measure. -/
theorem tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {BF : ℕ → Ω → ℝ}
    (hBF : IsConsistentUnderNull P BF) :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (BF k ω)) atTop (fun _ ↦ 1) := by
  rw [isConsistentUnderNull_iff, tendstoInMeasure_iff_norm] at hBF
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hBF (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num)))
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
  refine measure_mono fun ω hω ↦ ?_; rw [mem_ofPred_eq] at hω ⊢; by_contra! hlt
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hlt
  have hpos : 1 / 2 < 1 + BF k ω := by linarith [abs_lt.mp (hlt.trans_le (min_le_right _ _))]
  refine not_le_of_gt ?_ hω
  rw [Real.norm_eq_abs, posteriorProbNull_def,
    show (1 + BF k ω)⁻¹ - 1 = -BF k ω / (1 + BF k ω) by field_simp [hpos.ne']; ring,
    abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + BF k ω), div_lt_iff₀ (by linarith)]
  nlinarith [hlt.trans_le (min_le_left _ _)]

/-- If `BF` is consistent under the alternative (`BF → +∞` in probability), then
`posteriorProbNull ∘ BF → 0` in measure. -/
theorem tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {BF : ℕ → Ω → ℝ}
    (hBF : IsConsistentUnderAlt P BF) :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (BF k ω)) atTop 0 := by
  rw [isConsistentUnderAlt_iff, tendstoInProbToInfty_iff] at hBF
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hBF (max 0 (1 / ε)))
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
  refine measure_mono fun ω hω ↦ ?_; rw [mem_ofPred_eq] at hω ⊢; by_contra! hM
  have h1 : ε⁻¹ < BF k ω := by simpa [one_div] using (le_max_right 0 (1 / ε)).trans_lt hM
  have hpos : 0 < 1 + BF k ω := by linarith [(le_max_left 0 (1 / ε)).trans_lt hM]
  refine not_le_of_gt ?_ hω
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, posteriorProbNull_def,
    abs_of_pos (inv_pos.mpr hpos)]
  rw [inv_lt_comm₀ hpos hε]; linarith

end PosteriorProbability

/-! ### Section 6: Elementary Analytic Helpers -/

section AnalyticHelpers

private lemma lt_rpow_of_pow_lt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 < y)
    (h : a ^ y < b ^ (x * y)) : a < b ^ x := by
  rw [← Real.rpow_lt_rpow_iff ha (by positivity) hy, ← Real.rpow_mul hb]; exact h

private lemma rpow_lt_of_lt_pow {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 < y)
    (h : a ^ (x * y) < b ^ y) : a ^ x < b := by
  rw [← Real.rpow_lt_rpow_iff (by positivity) hb hy, ← Real.rpow_mul ha]; exact h

private lemma lt_rpow_inv_of_pow_lt {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (h : a ^ d < b) : a < b ^ (1 / d) := by
  rw [← Real.rpow_lt_rpow_iff ha (by positivity) hd, ← Real.rpow_mul hb,
    one_div_mul_cancel hd.ne', Real.rpow_one]; exact h

private lemma rpow_inv_lt_of_lt_pow {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (h : a < b ^ d) : a ^ (1 / d) < b := by
  rw [← Real.rpow_lt_rpow_iff (by positivity) hb hd, ← Real.rpow_mul ha,
    one_div_mul_cancel hd.ne', Real.rpow_one]; exact h

private lemma rpow_lt_weighted_mean {a θ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : a ^ θ < θ * a + (1 - θ) := by
  let m : ℝ := θ * a + (1 - θ)
  have hm : 0 < m := by nlinarith
  have hm_ne : a / m ≠ 1 := fun h ↦ ha1 <| by
    have := (div_eq_one_iff_eq hm.ne').mp h; dsimp [m] at this; nlinarith
  have hinv_ne : 1 / m ≠ 1 := fun h ↦ ha1 <| by
    have := (div_eq_one_iff_eq hm.ne').mp h; dsimp [m] at this; nlinarith
  have h1 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos ha hm) hm_ne) hθ0
  have h2 := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (one_div_pos.mpr hm) hinv_ne) (by linarith : 0 < 1 - θ)
  have hsum : θ * (a / m - 1) + (1 - θ) * (1 / m - 1) = 0 := by
    dsimp [m]; field_simp [hm.ne']; ring
  rw [Real.log_div ha.ne' hm.ne'] at h1
  rw [Real.log_div one_ne_zero hm.ne', Real.log_one] at h2
  rw [Real.rpow_def_of_pos ha, mul_comm]
  exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hm)

private lemma log_three_gt : (10000 / 9103 : ℝ) < Real.log 3 := by
  have hexp := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 4054 / 10000) (by norm_num) (n := 5)
    (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, (4054 / 10000 : ℝ) ^ m / m.factorial) +
      (4054 / 10000 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) < 3 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hlog32 : (4054 / 10000 : ℝ) < Real.log (3 / 2) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hexp hsum)
  rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]

private lemma log_three_halves_lt : Real.log (3 / 2) < (4055 / 10000 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (4055 / 10000 : ℝ)) (by norm_num) 6
  have hnum : (3 / 2 : ℝ) < ∑ m ∈ Finset.range 6, (4055 / 10000 : ℝ) ^ m / m.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le hnum hsum)

private lemma log_three_lt : Real.log 3 < (5000 / 4551 : ℝ) := by
  rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, log_three_halves_lt]

private lemma sub_one_div_lt_log {t : ℝ} (ht : 1 < t) : (t - 1) / t < Real.log t := by
  have ht0 : 0 < t := by linarith
  have hinv := Real.log_lt_sub_one_of_pos (one_div_pos.mpr ht0)
    fun h ↦ by linarith [(div_eq_one_iff_eq ht0.ne').mp h]
  rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub,
    show 1 / t - 1 = -((t - 1) / t) by field_simp [ht0.ne']; ring] at hinv
  linarith

private lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have hsq : Real.sqrt (1 + x) ≤ Real.sqrt x + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.mul_self_sqrt hx, Real.sqrt_nonneg x]⟩
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + x))
  rw [show 1 + x = Real.sqrt (1 + x) ^ (2 : ℕ) from (Real.sq_sqrt (by linarith)).symm,
    Real.log_pow]
  norm_num; linarith

private lemma strictAntiOn_laplaceB {r α c : ℝ} (hα : 0 < α) (hc0 : 0 ≤ c)
    (hcrit : r - 1 - r * α ≤ α * c) :
    StrictAntiOn (fun x ↦ (r - 1) * Real.log (1 + x) - r * Real.log (1 + α * x)) (Ici c) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici c) ?_ fun x hx ↦ ?_
  · exact (continuousOn_const.mul (ContinuousOn.log (by fun_prop)
      fun x hx ↦ ne_of_gt (by linarith [mem_Ici.mp hx]))).sub
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop)
        fun x hx ↦ ne_of_gt (by nlinarith [mem_Ici.mp hx])))
  · have hxc : c < x := by simpa [interior_Ici] using hx
    have ⟨h1x, h1ax⟩ : 0 < 1 + x ∧ 0 < 1 + α * x := ⟨by linarith, by nlinarith⟩
    have hd : HasDerivAt (fun z ↦ (r - 1) * Real.log (1 + z) - r * Real.log (1 + α * z))
        ((r - 1) / (1 + x) - r * α / (1 + α * x)) x := by
      convert ((hasDerivAt_const x (r - 1)).fun_mul (((hasDerivAt_const x (1 : ℝ)).fun_add
        (hasDerivAt_id' x)).log h1x.ne')).fun_sub ((hasDerivAt_const x r).fun_mul
        (((hasDerivAt_const x (1 : ℝ)).fun_add
          ((hasDerivAt_const x α).fun_mul (hasDerivAt_id' x))).log h1ax.ne')) using 1; ring
    rw [hd.deriv, div_sub_div _ _ h1x.ne' h1ax.ne',
      show (r - 1) * (1 + α * x) - (1 + x) * (r * α) = r - 1 - r * α - α * x by ring]
    exact div_neg_of_neg_of_pos (by nlinarith [mul_lt_mul_of_pos_left hxc hα]) (mul_pos h1x h1ax)

end AnalyticHelpers

/-! ### Section 6: Positivity, Exact Region Equivalence, and Variational Bounds -/

section PositivityAndCharacterizations

/-- `0 < trueBoundaryBayarri r` for all `1 < r`. -/
theorem trueBoundaryBayarri_pos {r : ℝ} (hr : 1 < r) : 0 < trueBoundaryBayarri r := by
  have hrpos : 0 < r := by linarith
  have hexp0 : 0 < (r - 1) / r := div_pos (by linarith) hrpos
  have hpow1 : 1 < r ^ ((r - 1) / r) := Real.one_lt_rpow hr hexp0
  have hwm := rpow_lt_weighted_mean hrpos hr.ne' hexp0 ((div_lt_one hrpos).mpr (by linarith))
  have hmul : r * (r ^ ((r - 1) / r) - 1) < (r - 1) ^ 2 := by
    have := mul_lt_mul_of_pos_left hwm hrpos
    rw [show r * ((r - 1) / r * r + (1 - (r - 1) / r)) = r ^ 2 - r + 1 by
      field_simp [hrpos.ne']; ring] at this; linarith
  rw [trueBoundaryBayarri_def, sub_pos, lt_div_iff₀ (mul_pos hrpos (by linarith))]; linarith

/-- `trueBoundaryBayarri r < boundaryIP r` for all `1 < r`. -/
theorem trueBoundaryBayarri_lt_boundaryIP {r : ℝ} (hr : 1 < r) :
    trueBoundaryBayarri r < boundaryIP r := by
  have hrpos : 0 < r := by linarith
  let x : ℝ := (r - 1) / r
  have ⟨hx0, hx1⟩ : 0 < x ∧ x < 1 :=
    ⟨div_pos (by linarith) hrpos, (div_lt_one hrpos).mpr (by linarith)⟩
  have hden1 : 0 < r ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow hr hx0)
  have hden2 : 0 < (1 + r) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by linarith) hx0)
  have hbern : (1 + 1 / r) ^ x < 1 + (r - 1) / r ^ 2 := by
    have hwm := rpow_lt_weighted_mean (a := 1 + 1 / r) (by positivity)
      (by linarith [one_div_pos.mpr hrpos]) hx0 hx1
    rwa [show x * (1 + 1 / r) + (1 - x) = 1 + (r - 1) / r ^ 2 by
      dsimp [x]; field_simp [hrpos.ne']; ring] at hwm
  have hstep1 : (1 + r) ^ x < r ^ x * (1 + (r - 1) / r ^ 2) := by
    rw [show 1 + r = r * (1 + 1 / r) by field_simp [hrpos.ne']; ring,
      Real.mul_rpow hrpos.le (by positivity)]
    exact mul_lt_mul_of_pos_left hbern (Real.rpow_pos_of_pos hrpos x)
  have hstep2 : r ^ 2 / (2 * r - 1) < r ^ x := by
    have hwm := rpow_lt_weighted_mean hrpos hr.ne' (one_div_pos.mpr hrpos)
      ((div_lt_one hrpos).mpr hr)
    have h1r : r * r ^ (1 / r) < 2 * r - 1 := by
      have hid : r * ((1 / r) * r + (1 - 1 / r)) = 2 * r - 1 := by
        field_simp [hrpos.ne']; ring
      linarith [mul_lt_mul_of_pos_left hwm hrpos]
    have hprod : r ^ x * r ^ (1 / r) = r := by
      rw [← Real.rpow_add hrpos, show x + 1 / r = 1 by
        dsimp [x]; field_simp [hrpos.ne']; ring, Real.rpow_one]
    rw [div_lt_iff₀ (by linarith : 0 < 2 * r - 1)]
    have hmul := mul_lt_mul_of_pos_left h1r (Real.rpow_pos_of_pos hrpos x)
    calc r ^ 2 = r * r := sq r
      _ = r * (r ^ x * r ^ (1 / r)) := by rw [hprod]
      _ = r ^ x * (r * r ^ (1 / r)) := by ring
      _ < r ^ x * (2 * r - 1) := hmul
  have hcomb : (r - 1) * (1 + r) ^ x + 1 < r * r ^ x := by
    have hprod : 1 < r ^ x * ((2 * r - 1) / r ^ 2) := by
      rw [← div_lt_iff₀ (div_pos (by linarith : 0 < 2 * r - 1) (sq_pos_of_pos hrpos))]
      simpa [one_div_div] using hstep2
    have hmul := mul_lt_mul_of_pos_left hstep1 (by linarith : 0 < r - 1)
    have hid : (r - 1) * (r ^ x * (1 + (r - 1) / r ^ 2)) =
        r * r ^ x - r ^ x * ((2 * r - 1) / r ^ 2) := by field_simp [hrpos.ne']; ring
    linarith
  rw [trueBoundaryBayarri_def, boundaryIP_def, sub_lt_sub_iff_right,
    div_lt_div_iff₀ (mul_pos hrpos hden1) hden2]
  nlinarith

/-- `0 < boundaryIP r` for all `1 < r`. -/
theorem boundaryIP_pos {r : ℝ} (hr : 1 < r) : 0 < boundaryIP r :=
  (trueBoundaryBayarri_pos hr).trans (trueBoundaryBayarri_lt_boundaryIP hr)

/-- `boundaryIP r < boundaryIPH r` for all `1 < r`. -/
theorem boundaryIP_lt_boundaryIPH {r : ℝ} (hr : 1 < r) : boundaryIP r < boundaryIPH r := by
  have ⟨hrpos, h1r, h2r⟩ : 0 < r ∧ 0 < 1 + r ∧ 0 < 1 + 2 * r :=
    ⟨by linarith, by linarith, by linarith⟩
  let x : ℝ := (r - 1) / r
  have ⟨hx0, hx1⟩ : 0 < x ∧ x < 1 :=
    ⟨div_pos (by linarith) hrpos, (div_lt_one hrpos).mpr (by linarith)⟩
  have hden1 : 0 < (1 + r) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by linarith) hx0)
  have hden2 : 0 < (1 + 2 * r) ^ x - 1 := sub_pos.mpr (Real.one_lt_rpow (by linarith) hx0)
  let a : ℝ := (1 + 2 * r) / (1 + r)
  let b : ℝ := 1 / (1 + r)
  have ha_wm := rpow_lt_weighted_mean (div_pos h2r h1r)
    (fun h ↦ by linarith [(div_eq_one_iff_eq h1r.ne').mp h]) hx0 hx1
  have hb_wm := rpow_lt_weighted_mean (one_div_pos.mpr h1r)
    (fun h ↦ by linarith [(div_eq_one_iff_eq h1r.ne').mp h]) hx0 hx1
  have hab_sum : a ^ x + b ^ x < 2 := by
    have : x * a + (1 - x) + (x * b + (1 - x)) = 2 := by dsimp [a, b]; field_simp [h1r.ne']; ring
    linarith
  have hpow : (1 + 2 * r) ^ x + 1 < 2 * (1 + r) ^ x := by
    have hrpow := mul_lt_mul_of_pos_right hab_sum (Real.rpow_pos_of_pos h1r x)
    have hid1 : a ^ x * (1 + r) ^ x = (1 + 2 * r) ^ x := by
      dsimp [a]
      rw [Real.div_rpow h2r.le h1r.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos h1r x).ne']
    have hid2 : b ^ x * (1 + r) ^ x = 1 := by
      dsimp [b]
      rw [one_div, Real.inv_rpow h1r.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos h1r x).ne']
    linarith
  rw [boundaryIP_def, boundaryIPH_def, sub_lt_sub_iff_right, div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- `0 < boundaryIPH r` for all `1 < r`. -/
theorem boundaryIPH_pos {r : ℝ} (hr : 1 < r) : 0 < boundaryIPH r :=
  (boundaryIP_pos hr).trans (boundaryIP_lt_boundaryIPH hr)

/-- `0 < paperBoundaryZS r` for all `1 < r`. -/
theorem paperBoundaryZS_pos {r : ℝ} (hr : 1 < r) : 0 < paperBoundaryZS r := by
  have ⟨hrpos, hr1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
  have h1 : Real.log (r / (r - 1)) < 1 / (r - 1) := by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hrpos hr1)
      fun h ↦ by linarith [(div_eq_one_iff_eq hr1.ne').mp h]
    have : r / (r - 1) - 1 = 1 / (r - 1) := by field_simp [hr1.ne']; ring
    linarith
  have hlog : (r - 1) * Real.log (r / (r - 1)) < Real.log r + 1 := by
    have hmul := mul_lt_mul_of_pos_left h1 hr1
    rw [mul_one_div, div_self hr1.ne'] at hmul; linarith [Real.log_pos hr]
  have hrpow : r / (r - 1) < (r * Real.exp 1) ^ (1 / (r - 1)) := by
    refine lt_rpow_inv_of_pow_lt (div_pos hrpos hr1).le (by positivity) hr1 ?_
    rw [Real.rpow_def_of_pos (div_pos hrpos hr1), mul_comm,
      ← Real.exp_log (mul_pos hrpos (Real.exp_pos 1)),
      Real.log_mul hrpos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    exact Real.exp_lt_exp.mpr hlog
  rw [paperBoundaryZS_def, sub_pos, show 1 - 1 / r = (r - 1) / r by field_simp [hrpos.ne']]
  calc (1 : ℝ) = (r / (r - 1)) * ((r - 1) / r) := by field_simp [hrpos.ne', hr1.ne']
    _ < (r * Real.exp 1) ^ (1 / (r - 1)) * ((r - 1) / r) :=
      mul_lt_mul_of_pos_right hrpow (div_pos hr1 hrpos)

private lemma mem_family_le_iff {c r δ : ℝ} (hc : 0 < c) (hr : 1 < r) (hδ : 0 ≤ δ) :
    (1 + c * r) ^ (r - 1) * (1 + c * (r - 1) / (1 + δ)) ^ (-r) ≤ 1 ↔
      δ ≤ c * (r - 1) / ((1 + c * r) ^ ((r - 1) / r) - 1) - 1 := by
  have ⟨hrpos, h1cr, h1δ⟩ : 0 < r ∧ 0 < 1 + c * r ∧ 0 < 1 + δ :=
    ⟨by linarith, by positivity, by linarith⟩
  have hbase : 0 < 1 + c * (r - 1) / (1 + δ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hc.le (sub_pos.mpr hr).le) h1δ.le)
  have hpow_den : 0 < (1 + c * r) ^ ((r - 1) / r) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by nlinarith) (div_pos (by linarith) hrpos))
  rw [Real.rpow_neg hbase.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hbase _), one_mul,
    ← Real.rpow_le_rpow_iff (Real.rpow_pos_of_pos h1cr _).le
      (Real.rpow_pos_of_pos hbase _).le (one_div_pos.mpr hrpos),
    ← Real.rpow_mul h1cr.le, ← Real.rpow_mul hbase.le, mul_one_div_cancel hrpos.ne',
    Real.rpow_one, ← sub_le_sub_iff_right (1 : ℝ), add_sub_cancel_left, mul_one_div,
    le_div_iff₀ h1δ, ← le_div_iff₀' hpow_den]
  constructor <;> intro h <;> linarith

/-- Exact boundary characterization of `paperInconsistencySetIP`. -/
theorem mem_paperInconsistencySetIP_iff_le_boundaryIP (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetIP ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ boundaryIP q.1 := by
  rw [mem_paperInconsistencySetIP_iff]
  exact and_congr_right fun hr ↦ and_congr_right fun hδ ↦ by
    simpa [boundaryIP_def] using mem_family_le_iff one_pos hr hδ

/-- Exact boundary characterization of `paperInconsistencySetIPH`. -/
theorem mem_paperInconsistencySetIPH_iff_le_boundaryIPH (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetIPH ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ boundaryIPH q.1 := by
  rw [mem_paperInconsistencySetIPH_iff]
  exact and_congr_right fun hr ↦ and_congr_right fun hδ ↦ by
    simpa [boundaryIPH_def] using mem_family_le_iff (by norm_num : (0 : ℝ) < 2) hr hδ

/-- Exact boundary characterization of `paperInconsistencySetZS`. -/
theorem mem_paperInconsistencySetZS_iff_le_paperBoundaryZS (q : ℝ × ℝ) :
    q ∈ paperInconsistencySetZS ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ paperBoundaryZS q.1 := by
  rw [mem_paperInconsistencySetZS_iff]
  refine and_congr_right fun hr ↦ and_congr_right fun hδ ↦ ?_
  have ⟨hrpos, hr1⟩ : 0 < q.1 ∧ 0 < q.1 - 1 := ⟨by linarith, by linarith⟩
  have hre : 0 < q.1 * Real.exp 1 := mul_pos hrpos (Real.exp_pos 1)
  have h1r : 0 < 1 - 1 / q.1 := sub_pos.mpr ((div_lt_one hrpos).mpr hr)
  have hq : 0 < (1 + q.2) / (1 - 1 / q.1) := div_pos (by linarith) h1r
  rw [one_div, inv_mul_le_iff₀ hre, mul_one,
    ← Real.rpow_le_rpow_iff (Real.rpow_pos_of_pos hq _).le hre.le (one_div_pos.mpr hr1),
    ← Real.rpow_mul hq.le, mul_one_div_cancel hr1.ne', Real.rpow_one,
    div_le_iff₀ h1r, paperBoundaryZS_def]
  constructor <;> intro h <;> linarith

end PositivityAndCharacterizations

section VariationalZS

private lemma alphaZS_pos (r δ : ℝ) (hr : 1 < r) (hδ : -1 < δ) :
    0 < (r - 1) / (r * (1 + δ)) :=
  div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- For fixed `r > 1` and `g > 0`, `δ ↦ laplaceExpZS r δ g` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_laplaceExpZS {r g : ℝ} (hr : 1 < r) (hg : 0 < g) :
    StrictMonoOn (fun δ ↦ laplaceExpZS r δ g) (Ici (0 : ℝ)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have ⟨hr0, h1δ₁, h1δ₂⟩ : 0 < r ∧ 0 < 1 + δ₁ ∧ 0 < 1 + δ₂ :=
    ⟨by linarith, by linarith [mem_Ici.mp hδ₁], by linarith [mem_Ici.mp hδ₂]⟩
  have hα : (r - 1) / (r * (1 + δ₂)) < (r - 1) / (r * (1 + δ₁)) :=
    div_lt_div_of_pos_left (by linarith) (mul_pos hr0 h1δ₁) (by nlinarith)
  have hα₂ := alphaZS_pos r δ₂ hr (by linarith [mem_Ici.mp hδ₂])
  have hlog : Real.log (1 + g * ((r - 1) / (r * (1 + δ₂)))) <
      Real.log (1 + g * ((r - 1) / (r * (1 + δ₁)))) :=
    Real.log_lt_log (by positivity) (by nlinarith)
  dsimp only; rw [laplaceExpZS_def, laplaceExpZS_def]; nlinarith

private lemma laplaceExpZS_continuousOn {r δ : ℝ} (hr : 1 < r) (hδ : 0 ≤ δ) :
    ContinuousOn (laplaceExpZS r δ) (Ioi (0 : ℝ)) := by
  rw [show laplaceExpZS r δ = fun x ↦ (r - 1) * Real.log (1 + x) -
      r * Real.log (1 + x * ((r - 1) / (r * (1 + δ)))) - r / x from funext (laplaceExpZS_def r δ)]
  have hα := alphaZS_pos r δ hr (by linarith)
  exact ((continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx ↦ ne_of_gt
    (by linarith [mem_Ioi.mp hx]))).sub (continuousOn_const.mul (ContinuousOn.log (by fun_prop)
    fun x hx ↦ ne_of_gt (by have := mem_Ioi.mp hx; positivity)))).sub
    (continuousOn_const.div continuousOn_id fun x hx ↦ ne_of_gt (mem_Ioi.mp hx))

private lemma laplaceExpZS_compact_window {r δ : ℝ} (hr : 1 < r) (hδ : 0 ≤ δ) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ g > 0, g ∉ Icc a b → laplaceExpZS r δ g ≤ -1 := by
  have hr0 : 0 < r := by linarith
  have hα := alphaZS_pos r δ hr (by linarith)
  let a : ℝ := min (1 / (2 * (r - 1))) (r / 2)
  let b : ℝ := max (max 1 a)
    (Real.exp ((r - 1) * Real.log 2 - r * Real.log ((r - 1) / (r * (1 + δ))) + 1))
  refine ⟨a, b, lt_min (one_div_pos.mpr (by linarith)) (by linarith),
    (le_max_right 1 a).trans (le_max_left _ _), fun g hgpos hgnot ↦ ?_⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at hgnot
  rcases hgnot with hlt | hgt
  · have hlog1 : Real.log (1 + g) ≤ g := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + g)]
    have hlog2 : 0 ≤ Real.log (1 + g * ((r - 1) / (r * (1 + δ)))) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hrg1 : (r - 1) * g < 1 / 2 := by
      have : g * (2 * (r - 1)) < 1 :=
        (lt_div_iff₀ (by linarith : 0 < 2 * (r - 1))).mp (hlt.trans_le (min_le_left _ _))
      linarith
    have hrg2 : 2 < r / g :=
      (lt_div_iff₀ hgpos).mpr (by linarith [hlt.trans_le (min_le_right _ _)])
    rw [laplaceExpZS_def]; nlinarith
  · have hb2 := le_trans (le_max_right _ _) hgt.le
    have hb1 : 1 ≤ g := le_trans ((le_max_left 1 a).trans (le_max_left _ _)) hgt.le
    have hlog1 : Real.log (1 + g) ≤ Real.log 2 + Real.log g := by
      rw [← Real.log_mul (by norm_num) hgpos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have hlog2 : Real.log g + Real.log ((r - 1) / (r * (1 + δ))) ≤
        Real.log (1 + g * ((r - 1) / (r * (1 + δ)))) := by
      rw [← Real.log_mul hgpos.ne' hα.ne']; exact Real.log_le_log (mul_pos hgpos hα) (by linarith)
    have hlogg := (Real.le_log_iff_exp_le hgpos).mpr hb2
    rw [laplaceExpZS_def]; nlinarith [div_nonneg hr0.le hgpos.le]

private lemma laplaceExpZS_sub_le {r δ₁ δ₂ g : ℝ} (hr : 1 < r) (hδ₁ : 0 ≤ δ₁)
    (hδ : δ₁ ≤ δ₂) (hg : 0 < g) :
    laplaceExpZS r δ₂ g - laplaceExpZS r δ₁ g ≤ r * (δ₂ - δ₁) := by
  have ⟨hr0, h1δ₁, h1δ₂⟩ : 0 < r ∧ 0 < 1 + δ₁ ∧ 0 < 1 + δ₂ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hα₁ := alphaZS_pos r δ₁ hr (by linarith)
  have hα₂ := alphaZS_pos r δ₂ hr (by linarith)
  have hA : 0 < 1 + g * ((r - 1) / (r * (1 + δ₁))) := by positivity
  have hB : 0 < 1 + g * ((r - 1) / (r * (1 + δ₂))) := by positivity
  have hrat : (1 + g * ((r - 1) / (r * (1 + δ₁)))) / (1 + g * ((r - 1) / (r * (1 + δ₂)))) ≤
      (1 + δ₂) / (1 + δ₁) := by
    rw [div_le_div_iff₀ hB h1δ₁]
    linarith [show (1 + δ₂) * (1 + g * ((r - 1) / (r * (1 + δ₂)))) -
      (1 + g * ((r - 1) / (r * (1 + δ₁)))) * (1 + δ₁) = δ₂ - δ₁ by
      field_simp [hr0.ne', h1δ₁.ne', h1δ₂.ne']; ring]
  have hlog : Real.log ((1 + g * ((r - 1) / (r * (1 + δ₁)))) /
      (1 + g * ((r - 1) / (r * (1 + δ₂))))) ≤ δ₂ - δ₁ :=
    calc Real.log ((1 + g * ((r - 1) / (r * (1 + δ₁)))) /
            (1 + g * ((r - 1) / (r * (1 + δ₂))))) ≤ Real.log ((1 + δ₂) / (1 + δ₁)) :=
          Real.log_le_log (div_pos hA hB) hrat
      _ ≤ (1 + δ₂) / (1 + δ₁) - 1 := Real.log_le_sub_one_of_pos (div_pos h1δ₂ h1δ₁)
      _ = (δ₂ - δ₁) / (1 + δ₁) := by field_simp [h1δ₁.ne']; ring
      _ ≤ δ₂ - δ₁ := div_le_self (by linarith) (by linarith)
  rw [laplaceExpZS_def, laplaceExpZS_def, show (r - 1) * Real.log (1 + g) -
      r * Real.log (1 + g * ((r - 1) / (r * (1 + δ₂)))) - r / g -
      ((r - 1) * Real.log (1 + g) - r * Real.log (1 + g * ((r - 1) / (r * (1 + δ₁)))) - r / g) =
      r * Real.log ((1 + g * ((r - 1) / (r * (1 + δ₁)))) /
        (1 + g * ((r - 1) / (r * (1 + δ₂))))) by rw [Real.log_div hA.ne' hB.ne']; ring]
  exact mul_le_mul_of_nonneg_left hlog hr0.le

private lemma exists_witness_laplaceExpZS_pos {r : ℝ} (hr : 1 < r) :
    ∃ δ ≥ 0, ∃ g > 0, 0 ≤ laplaceExpZS r δ g := by
  let g : ℝ := max 1 (Real.exp (3 * r / (r - 1)))
  have ⟨hg1, hg0, hr0⟩ : 1 ≤ g ∧ 0 < g ∧ 0 < r :=
    ⟨le_max_left _ _, lt_of_lt_of_le one_pos (le_max_left _ _), by linarith⟩
  have hlogg : 3 * r ≤ (r - 1) * Real.log g :=
    (div_le_iff₀' (by linarith : 0 < r - 1)).mp
      ((Real.le_log_iff_exp_le hg0).mpr (le_max_right _ _))
  have hlogle : Real.log g ≤ Real.log (1 + g) := Real.log_le_log hg0 (by linarith)
  have harg : 1 + g * ((r - 1) / (r * (1 + g))) ≤ 2 := by
    have : g * ((r - 1) / (r * (1 + g))) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (mul_pos hr0 (by linarith))]; nlinarith
    linarith
  have hlog2 : Real.log (1 + g * ((r - 1) / (r * (1 + g)))) ≤ 1 := by
    have := Real.log_le_log (by positivity : 0 < 1 + g * ((r - 1) / (r * (1 + g)))) harg
    linarith [Real.log_two_lt_d9]
  have hdiv : r / g ≤ r := div_le_self hr0.le hg1
  refine ⟨g, hg0.le, g, hg0, ?_⟩; rw [laplaceExpZS_def]; nlinarith

private lemma exists_neg_bound_of_forall_laplaceExpZS_neg {r δ : ℝ} (hr : 1 < r) (hδ : 0 ≤ δ)
    (hneg : ∀ g > 0, laplaceExpZS r δ g < 0) :
    ∃ c < 0, ∀ g > 0, laplaceExpZS r δ g ≤ c := by
  obtain ⟨a, b, ha, hab, hout⟩ := laplaceExpZS_compact_window hr hδ
  obtain ⟨gm, hgm_mem, hgm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    ((laplaceExpZS_continuousOn hr hδ).mono fun g hg ↦ mem_Ioi.mpr (lt_of_lt_of_le ha hg.1))
  refine ⟨max (laplaceExpZS r δ gm) (-1),
    max_lt (hneg gm (lt_of_lt_of_le ha hgm_mem.1)) (by norm_num), fun g hg ↦ ?_⟩
  by_cases hmem : g ∈ Icc a b
  · exact (hgm_max hmem).trans (le_max_left _ _)
  · exact (hout g hg hmem).trans (le_max_right _ _)

private lemma lt_trueBoundaryZS_of_forall_laplaceExpZS_neg {r δ : ℝ} (hr : 1 < r) (hδ : 0 ≤ δ)
    (hneg : ∀ g > 0, laplaceExpZS r δ g < 0) : δ < trueBoundaryZS r := by
  obtain ⟨c, hc0, hc⟩ := exists_neg_bound_of_forall_laplaceExpZS_neg hr hδ hneg
  have hr0 : 0 < r := by linarith
  let δ₂ : ℝ := δ + (-c) / (2 * r)
  have hδ₂_gt : δ < δ₂ := by
    dsimp [δ₂]; linarith [div_pos (neg_pos.mpr hc0) (by linarith : 0 < 2 * r)]
  have hδ₂_neg : ∀ d, 0 ≤ d → d ≤ δ₂ → ∀ g > 0, laplaceExpZS r d g < 0 := fun d hd0 hd g hg ↦ by
    have hdiff := laplaceExpZS_sub_le hr hδ hδ₂_gt.le hg
    have hmono := (strictMonoOn_laplaceExpZS hr hg).monotoneOn hd0 (hδ.trans hδ₂_gt.le) hd
    have hbd : r * (δ₂ - δ) = (-c) / 2 := by dsimp [δ₂]; field_simp [hr0.ne']; ring
    linarith [hc g hg]
  have hle : δ₂ ≤ trueBoundaryZS r := by
    rw [trueBoundaryZS_def]
    refine le_csInf (exists_witness_laplaceExpZS_pos hr) fun d ⟨hd0, g, hg, hlap⟩ ↦ ?_
    by_contra! hlt; exact absurd hlap (not_le_of_gt (hδ₂_neg d hd0 hlt.le g hg))
  exact lt_of_lt_of_le hδ₂_gt hle

/-- If `1 < r` and `0 ≤ δ < trueBoundaryZS r`, then `laplaceExpZS r δ` is uniformly bounded above
by a strictly negative constant for all `g > 0`. -/
theorem exists_neg_bound_laplaceExpZS_of_lt_trueBoundaryZS {r δ : ℝ} (hr : 1 < r) (hδ : 0 ≤ δ)
    (hlt : δ < trueBoundaryZS r) : ∃ c < 0, ∀ g > 0, laplaceExpZS r δ g ≤ c := by
  refine exists_neg_bound_of_forall_laplaceExpZS_neg hr hδ fun g hg ↦ ?_
  by_contra! hge
  have hle : trueBoundaryZS r ≤ δ := by
    rw [trueBoundaryZS_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hδ, g, hg, hge⟩
  linarith

/-- If `1 < r` and `trueBoundaryZS r < δ`, then `laplaceExpZS r δ g > 0` for some `g > 0`. -/
theorem exists_pos_laplaceExpZS_of_trueBoundaryZS_lt {r δ : ℝ} (hr : 1 < r)
    (hlt : trueBoundaryZS r < δ) : ∃ g > 0, 0 < laplaceExpZS r δ g := by
  have hne : {d : ℝ | 0 ≤ d ∧ ∃ g > 0, 0 ≤ laplaceExpZS r d g}.Nonempty :=
    exists_witness_laplaceExpZS_pos hr
  have hbdd : BddBelow {d : ℝ | 0 ≤ d ∧ ∃ g > 0, 0 ≤ laplaceExpZS r d g} := ⟨0, fun _ hx ↦ hx.1⟩
  rw [trueBoundaryZS_def] at hlt
  obtain ⟨d, ⟨hd0, g, hg, hlap⟩, hdlt⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ⟨g, hg,
    lt_of_le_of_lt hlap (strictMonoOn_laplaceExpZS hr hg hd0 (hd0.trans hdlt.le) hdlt)⟩

private lemma exists_zero_laplaceExpZS_at_trueBoundaryZS {r : ℝ} (hr : 1 < r) :
    ∃ g > 0, 0 ≤ laplaceExpZS r (trueBoundaryZS r) g := by
  have hne : {d : ℝ | 0 ≤ d ∧ ∃ g > 0, 0 ≤ laplaceExpZS r d g}.Nonempty :=
    exists_witness_laplaceExpZS_pos hr
  have hbdd : BddBelow {d : ℝ | 0 ≤ d ∧ ∃ g > 0, 0 ≤ laplaceExpZS r d g} := ⟨0, fun _ hx ↦ hx.1⟩
  have ht0 : 0 ≤ trueBoundaryZS r := by
    rw [trueBoundaryZS_def]; exact Real.sInf_nonneg fun _ hx ↦ hx.1
  obtain ⟨a, b, ha, _, hout⟩ :=
    laplaceExpZS_compact_window hr (by linarith : 0 ≤ trueBoundaryZS r + 1)
  have hex : ∀ n : ℕ, ∃ d ∈ {d : ℝ | 0 ≤ d ∧ ∃ g > 0, 0 ≤ laplaceExpZS r d g},
      d < trueBoundaryZS r + 1 / ((n : ℝ) + 1) := fun n ↦
    (csInf_lt_iff hbdd hne).mp (by
      rw [← trueBoundaryZS_def]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)])
  choose dn hdn_mem hdn_lt using hex
  have hg_seq : ∀ n : ℕ, ∃ g ∈ Icc a b, 0 ≤ laplaceExpZS r (dn n) g := fun n ↦ by
    obtain ⟨hdn0, g, hg, hlap⟩ := hdn_mem n
    refine ⟨g, ?_, hlap⟩; by_contra hnot
    have hdn1 : dn n ≤ trueBoundaryZS r + 1 :=
      (hdn_lt n).le.trans (add_le_add_right
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        (trueBoundaryZS r))
    have := (strictMonoOn_laplaceExpZS hr hg).monotoneOn
      (mem_Ici.mpr hdn0) (mem_Ici.mpr (by linarith [ht0])) hdn1
    linarith [hout g hg hnot]
  choose gn hgn_mem hgn_lap using hg_seq
  obtain ⟨g0, hg0_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hgn_mem
  have hg0_pos : 0 < g0 := lt_of_lt_of_le ha hg0_mem.1
  have hdn_lim : Tendsto (fun k ↦ dn (φ k)) atTop (𝓝 (trueBoundaryZS r)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun k ↦ by
        rw [trueBoundaryZS_def]; exact csInf_le hbdd (hdn_mem (φ k)))
      (Eventually.of_forall fun k ↦ (hdn_lt (φ k)).le)
    have hden : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hden)
  have hcomp : Tendsto (fun k ↦ laplaceExpZS r (dn (φ k)) (gn (φ k))) atTop
      (𝓝 (laplaceExpZS r (trueBoundaryZS r) g0)) := by
    have hα0 := alphaZS_pos r (trueBoundaryZS r) hr (by linarith)
    simp_rw [laplaceExpZS_def]
    have hα_lim := (tendsto_const_nhds (x := r - 1)).div
      ((tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hdn_lim))
      (by positivity)
    exact (((tendsto_const_nhds (x := r - 1)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hφ_lim).log (by linarith))).sub
      ((tendsto_const_nhds (x := r)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add (hφ_lim.mul hα_lim)).log
          (by positivity)))).sub ((tendsto_const_nhds (x := r)).div hφ_lim hg0_pos.ne')
  exact ⟨g0, hg0_pos, ge_of_tendsto hcomp (Eventually.of_forall fun k ↦ hgn_lap (φ k))⟩

end VariationalZS

section MonotonicityAndNonMonotonicity

/-- `paperBoundaryZS` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_paperBoundaryZS : StrictAntiOn paperBoundaryZS (Ioi (1 : ℝ)) := by
  let g : ℝ → ℝ := fun r ↦ (Real.log r + 1) / (r - 1) + Real.log (r - 1) - Real.log r
  have hg_anti : StrictAntiOn g (Ioi (1 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 1) ?_ fun r hr ↦ ?_
    · exact (((Real.continuousOn_log.mono fun r hr ↦ ne_of_gt (by linarith [mem_Ioi.mp hr])).add
        continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        fun r hr ↦ ne_of_gt (by dsimp; linarith [mem_Ioi.mp hr])).add
        (ContinuousOn.log (by fun_prop) fun r hr ↦ ne_of_gt (by linarith [mem_Ioi.mp hr]))
        |>.sub (Real.continuousOn_log.mono fun r hr ↦ ne_of_gt (by linarith [mem_Ioi.mp hr]))
    · have hr1 : 1 < r := by simpa [interior_Ioi] using hr
      have ⟨hr0, hrm1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
      have hd : HasDerivAt g ((r - 2 - r * Real.log r) / (r * (r - 1) ^ 2)) r := by
        convert (((Real.hasDerivAt_log hr0.ne').fun_add (hasDerivAt_const r (1 : ℝ))).fun_div
          ((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))) hrm1.ne').fun_add
          (((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))).log hrm1.ne') |>.fun_sub
          (Real.hasDerivAt_log hr0.ne') using 1
        field_simp [hr0.ne', hrm1.ne']; ring
      rw [hd.deriv]
      have hlog_lb : r - 1 < r * Real.log r := (div_lt_iff₀' hr0).mp (sub_one_div_lt_log hr1)
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hr0 (sq_pos_of_pos hrm1))
  have hpaper : ∀ r, 1 < r → paperBoundaryZS r = Real.exp (g r) - 1 := fun r hr ↦ by
    have ⟨hr0, hrm1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
    rw [paperBoundaryZS_def, Real.rpow_def_of_pos (mul_pos hr0 (Real.exp_pos 1)),
      Real.log_mul hr0.ne' (Real.exp_pos 1).ne', Real.log_exp,
      show 1 - 1 / r = (r - 1) / r by field_simp [hr0.ne'],
      show (r - 1) / r = Real.exp (Real.log (r - 1) - Real.log r) by
        rw [Real.exp_sub, Real.exp_log hrm1, Real.exp_log hr0], ← Real.exp_add]
    congr 2; dsimp [g]; ring
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [hpaper r₁ (mem_Ioi.mp hr₁), hpaper r₂ (mem_Ioi.mp hr₂)]
  linarith [Real.exp_lt_exp.mpr (hg_anti hr₁ hr₂ hlt)]

private lemma strictAntiOn_boundary_family {c : ℝ} (hc : 1 ≤ c) :
    StrictAntiOn (fun r : ℝ ↦ c * (r - 1) / ((1 + c * r) ^ ((r - 1) / r) - 1) - 1)
      (Ioi (1 : ℝ)) := by
  let u : ℝ → ℝ := fun r ↦ ((r - 1) / r) * Real.log (1 + c * r)
  let up : ℝ → ℝ := fun r ↦ Real.log (1 + c * r) / r ^ 2 + c * (r - 1) / (r * (1 + c * r))
  let y : ℝ → ℝ := fun r ↦ Real.exp (u r)
  have hlin : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ 1 + c * s) c r := fun r ↦ by
    convert (hasDerivAt_const r (1 : ℝ)).fun_add
      ((hasDerivAt_const r c).fun_mul (hasDerivAt_id' r)) using 1; ring
  have hu_deriv : ∀ r > 1, HasDerivAt u (up r) r := fun r hr ↦ by
    have ⟨hr0, hcr⟩ : 0 < r ∧ 0 < 1 + c * r := ⟨by linarith, by nlinarith⟩
    convert (((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))).fun_div
      (hasDerivAt_id' r) hr0.ne').fun_mul ((hlin r).log hcr.ne') using 1
    dsimp [up]; field_simp [hr0.ne', hcr.ne']; ring
  have hy_deriv : ∀ r > 1, HasDerivAt y (y r * up r) r := fun r hr ↦ (hu_deriv r hr).exp
  let g : ℝ → ℝ := fun r ↦ (r - 1) * (y r * up r) - (y r - 1)
  have hu_cont : ContinuousOn u (Ici (1 : ℝ)) :=
    ((continuousOn_id.sub continuousOn_const).div continuousOn_id
      fun r hr ↦ ne_of_gt (by simp only [id_eq]; linarith [mem_Ici.mp hr])).mul
      (ContinuousOn.log (by fun_prop) fun r hr ↦ ne_of_gt (by nlinarith [mem_Ici.mp hr]))
  have hup_cont : ContinuousOn up (Ici (1 : ℝ)) :=
    ((ContinuousOn.log (by fun_prop) fun r hr ↦ ne_of_gt (by nlinarith [mem_Ici.mp hr])).div
      (continuousOn_pow 2)
      fun r hr ↦ ne_of_gt (sq_pos_of_pos (by linarith [mem_Ici.mp hr]))).add
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div (by fun_prop)
        fun r hr ↦ ne_of_gt (mul_pos (by linarith [mem_Ici.mp hr])
          (by nlinarith [mem_Ici.mp hr])))
  have hy_cont : ContinuousOn y (Ici (1 : ℝ)) := Real.continuous_exp.comp_continuousOn hu_cont
  have hg_mono : StrictMonoOn g (Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (((continuousOn_id.sub continuousOn_const).mul (hy_cont.mul hup_cont)).sub
        (hy_cont.sub continuousOn_const)) fun r hr ↦ ?_
    have hr1 : 1 < r := by simpa [interior_Ici] using hr
    have ⟨hr0, hcr⟩ : 0 < r ∧ 0 < 1 + c * r := ⟨by linarith, by nlinarith⟩
    have hup_deriv : HasDerivAt up
        (-2 * Real.log (1 + c * r) / r ^ 3 + c / (r ^ 2 * (1 + c * r)) +
          c * (-c * r ^ 2 + 2 * c * r + 1) / (r * (1 + c * r)) ^ 2) r := by
      convert (((hlin r).log hcr.ne').fun_div (hasDerivAt_pow 2 r)
        (sq_pos_of_pos hr0).ne').fun_add (((hasDerivAt_const r c).fun_mul
          ((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ)))).fun_div
          ((hasDerivAt_id' r).fun_mul (hlin r)) (mul_pos hr0 hcr).ne') using 1
      field_simp [hr0.ne', hcr.ne']; ring
    have hdg : HasDerivAt g ((r - 1) * y r * (((Real.log (1 + c * r) -
        r * (1 + c) / (1 + c * r)) ^ 2 + r ^ 2 * (c ^ 2 * r - 1) / (1 + c * r) ^ 2) / r ^ 4))
        r := by
      convert (((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))).fun_mul
        ((hy_deriv r hr1).fun_mul hup_deriv)).fun_sub
        ((hy_deriv r hr1).fun_sub (hasDerivAt_const r (1 : ℝ))) using 1
      dsimp [up]; field_simp [hr0.ne', hcr.ne']; ring
    rw [hdg.deriv]
    have hc2 : 0 < c ^ 2 * r - 1 := sub_pos.mpr (one_lt_mul_of_le_of_lt (one_le_pow₀ hc) hr1)
    exact mul_pos (mul_pos (by linarith) (Real.exp_pos (u r)))
      (div_pos (by positivity) (pow_pos hr0 4))
  have hg1 : g 1 = 0 := by dsimp [g, y, u]; simp
  let h : ℝ → ℝ := fun r ↦ (y r - 1) / (r - 1)
  have hh_mono : StrictMonoOn h (Ioi (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1) (((hy_cont.mono Ioi_subset_Ici_self).sub
      continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun r hr ↦ ne_of_gt (by linarith [mem_Ioi.mp hr])) fun r hr ↦ ?_
    have hr1 : 1 < r := by simpa [interior_Ici] using hr
    have hdh : HasDerivAt h (g r / (r - 1) ^ 2) r := by
      convert ((hy_deriv r hr1).fun_sub (hasDerivAt_const r (1 : ℝ))).fun_div
        ((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))) (by linarith : r - 1 ≠ 0)
        using 1
      dsimp [g]; ring
    rw [hdh.deriv]
    exact div_pos (by rw [← hg1]; exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr1.le) hr1)
      (sq_pos_of_pos (by linarith))
  have hh_pos : ∀ r > 1, 0 < h r := fun r hr ↦ div_pos (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos (div_pos (by linarith) (by linarith))
      (Real.log_pos (by nlinarith))))) (by linarith)
  have hrew : ∀ r > 1, c * (r - 1) / ((1 + c * r) ^ ((r - 1) / r) - 1) - 1 = c / h r - 1 :=
    fun r hr ↦ by
      rw [show (1 + c * r) ^ ((r - 1) / r) = y r by
        dsimp [y, u]; rw [Real.rpow_def_of_pos (by nlinarith), mul_comm]]
      dsimp [h]; field_simp [(by linarith : r - 1 ≠ 0)]
  intro r₁ hr₁ r₂ hr₂ hlt; have h1 : 1 < r₁ := mem_Ioi.mp hr₁
  dsimp only; rw [hrew r₁ h1, hrew r₂ (mem_Ioi.mp hr₂), sub_lt_sub_iff_right]
  exact div_lt_div_of_pos_left (by linarith) (hh_pos r₁ h1) (hh_mono hr₁ hr₂ hlt)

/-- `boundaryIP` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_boundaryIP : StrictAntiOn boundaryIP (Ioi (1 : ℝ)) :=
  fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [boundaryIP_def, boundaryIP_def]
    simpa using strictAntiOn_boundary_family le_rfl hr₁ hr₂ hlt

/-- `boundaryIPH` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_boundaryIPH : StrictAntiOn boundaryIPH (Ioi (1 : ℝ)) :=
  fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [boundaryIPH_def, boundaryIPH_def]
    simpa using strictAntiOn_boundary_family (c := 2) (by norm_num) hr₁ hr₂ hlt

/-- `trueBoundaryZS` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_trueBoundaryZS : StrictAntiOn trueBoundaryZS (Ioi (1 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have ⟨h1, h2⟩ : 1 < r₁ ∧ 1 < r₂ := ⟨mem_Ioi.mp hr₁, mem_Ioi.mp hr₂⟩
  let δ₁ : ℝ := trueBoundaryZS r₁
  have hδ₁0 : 0 ≤ δ₁ := by
    dsimp [δ₁]; rw [trueBoundaryZS_def]; exact Real.sInf_nonneg fun _ hx ↦ hx.1
  obtain ⟨g₁, hg₁, hlap₁⟩ := exists_zero_laplaceExpZS_at_trueBoundaryZS h1
  let θ₁ : ℝ := (r₁ - 1) / r₁
  let θ₂ : ℝ := (r₂ - 1) / r₂
  have ⟨hθ₁0, hθ₂0⟩ : 0 < θ₁ ∧ 0 < θ₂ :=
    ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
  have hθ₁₂ : θ₁ < θ₂ := by
    dsimp [θ₁, θ₂]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  let t : ℝ := θ₁ / θ₂
  let c : ℝ := g₁ / (1 + δ₁)
  have ⟨ht0, ht1, hc0⟩ : 0 < t ∧ t < 1 ∧ 0 < c :=
    ⟨div_pos hθ₁0 hθ₂0, (div_lt_one hθ₂0).mpr hθ₁₂, div_pos hg₁ (by linarith)⟩
  have hwm := rpow_lt_weighted_mean (a := 1 + c * θ₂) (by positivity)
    (by linarith [mul_pos hc0 hθ₂0]) ht0 ht1
  rw [show t * (1 + c * θ₂) + (1 - t) = 1 + c * θ₁ by
    dsimp [t]; field_simp [hθ₂0.ne']; ring] at hwm
  have hlog_conc : t * Real.log (1 + c * θ₂) < Real.log (1 + c * θ₁) := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos (by positivity) t) hwm
    rwa [Real.log_rpow (by positivity)] at this
  have hrew : ∀ s, 1 < s → laplaceExpZS s δ₁ g₁ =
      s * ((s - 1) / s * Real.log (1 + g₁) - Real.log (1 + c * ((s - 1) / s)) - 1 / g₁) :=
    fun s hs ↦ by
      rw [laplaceExpZS_def]; dsimp [c]
      field_simp [(by linarith : s ≠ 0), (by linarith : 1 + δ₁ ≠ 0)]
  have hF₁ : 1 / g₁ ≤ θ₁ * Real.log (1 + g₁) - Real.log (1 + c * θ₁) := by
    dsimp [θ₁]; rw [hrew r₁ h1] at hlap₁; nlinarith
  have hF_pos : 1 / g₁ < θ₂ * Real.log (1 + g₁) - Real.log (1 + c * θ₂) := by
    have hid : t * θ₂ = θ₁ := div_mul_cancel₀ θ₁ hθ₂0.ne'
    have hF₂ : θ₁ * Real.log (1 + g₁) - Real.log (1 + c * θ₁) <
        t * (θ₂ * Real.log (1 + g₁) - Real.log (1 + c * θ₂)) := by
      have : t * (θ₂ * Real.log (1 + g₁) - Real.log (1 + c * θ₂)) =
          θ₁ * Real.log (1 + g₁) - t * Real.log (1 + c * θ₂) := by rw [← hid]; ring
      linarith
    have : 0 < θ₂ * Real.log (1 + g₁) - Real.log (1 + c * θ₂) := by
      nlinarith [one_div_pos.mpr hg₁]
    nlinarith
  have hlap₂ : 0 < laplaceExpZS r₂ δ₁ g₁ := by
    rw [hrew r₂ h2]; dsimp [θ₂] at hF_pos; exact mul_pos (by linarith) (by linarith)
  have hδ₁_pos : 0 < δ₁ := by
    by_contra hle; have h0 : δ₁ = 0 := le_antisymm (not_lt.mp hle) hδ₁0
    have hwm0 := rpow_lt_weighted_mean (a := 1 + g₁) (by linarith) (by linarith) hθ₁0
      ((div_lt_one (by linarith)).mpr (by linarith))
    rw [show θ₁ * (1 + g₁) + (1 - θ₁) = 1 + g₁ * θ₁ by ring] at hwm0
    have hlog0 : θ₁ * Real.log (1 + g₁) < Real.log (1 + g₁ * θ₁) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) θ₁) hwm0
      rwa [Real.log_rpow (by linarith)] at h
    rw [hrew r₁ h1] at hlap₁; dsimp [c] at hlap₁; rw [h0, add_zero, div_one] at hlap₁
    dsimp [θ₁] at hlog0; nlinarith [div_pos one_pos hg₁]
  let δ₂ : ℝ := max (δ₁ / 2) (δ₁ - laplaceExpZS r₂ δ₁ g₁ / (2 * r₂))
  have hδ₂_nonneg : 0 ≤ δ₂ := le_trans (by linarith) (le_max_left _ _)
  have hδ₂_lt : δ₂ < δ₁ :=
    max_lt (by linarith) (by linarith [div_pos hlap₂ (by linarith : 0 < 2 * r₂)])
  have hlap₂_sub := laplaceExpZS_sub_le h2 hδ₂_nonneg hδ₂_lt.le hg₁
  have hlap₂_ge : 0 ≤ laplaceExpZS r₂ δ₂ g₁ := by
    have hr2 : (0 : ℝ) < r₂ := by linarith
    have hmax := le_max_right (δ₁ / 2) (δ₁ - laplaceExpZS r₂ δ₁ g₁ / (2 * r₂))
    have : r₂ * (δ₁ - δ₂) ≤ laplaceExpZS r₂ δ₁ g₁ / 2 :=
      calc r₂ * (δ₁ - δ₂) ≤ r₂ * (laplaceExpZS r₂ δ₁ g₁ / (2 * r₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) hr2.le
        _ = laplaceExpZS r₂ δ₁ g₁ / 2 := by field_simp [hr2.ne']
    linarith
  have hle : trueBoundaryZS r₂ ≤ δ₂ := by
    rw [trueBoundaryZS_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hδ₂_nonneg, g₁, hg₁, hlap₂_ge⟩
  exact lt_of_le_of_lt hle hδ₂_lt

/-- `trueBoundaryBayarri` is not antitone on `(1, ∞)`. -/
theorem trueBoundaryBayarri_not_antitone :
    trueBoundaryBayarri (11 / 10) < trueBoundaryBayarri 3 ∧
      trueBoundaryBayarri 5 < trueBoundaryBayarri 3 := by
  have h3_ub : (3 : ℝ) ^ ((2 : ℝ) / 3) < 209 / 100 :=
    rpow_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have h3_lb : (73 / 327 : ℝ) < trueBoundaryBayarri 3 := by
    have h1 : 1 < (3 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [trueBoundaryBayarri_def, show ((3 : ℝ) - 1) / 3 = 2 / 3 by norm_num, lt_sub_iff_add_lt,
      lt_div_iff₀ (by linarith)]; linarith
  have h5_lb : (181 / 50 : ℝ) < (5 : ℝ) ^ ((4 : ℝ) / 5) :=
    lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 5) (by norm_num)
  have h5_ub : trueBoundaryBayarri 5 < 29 / 131 := by
    have h1 : 1 < (5 : ℝ) ^ ((4 : ℝ) / 5) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [trueBoundaryBayarri_def, show ((5 : ℝ) - 1) / 5 = 4 / 5 by norm_num, sub_lt_iff_lt_add,
      div_lt_iff₀ (by linarith)]; linarith
  have h11_lb : (126 / 125 : ℝ) < (11 / 10 : ℝ) ^ ((1 : ℝ) / 11) :=
    lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 11) (by norm_num)
  have h11_ub : trueBoundaryBayarri (11 / 10) < 3 / 22 := by
    have h1 : 1 < (11 / 10 : ℝ) ^ ((1 : ℝ) / 11) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [trueBoundaryBayarri_def, show ((11 / 10 : ℝ) - 1) / (11 / 10) = 1 / 11 by norm_num,
      sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
  constructor <;> linarith

end MonotonicityAndNonMonotonicity

section LimitsAtOne

private lemma tendsto_exp_sub_one_div_one {f : ℝ → ℝ} {l : Filter ℝ}
    (hf_pos : ∀ᶠ x in l, 0 < f x) (hf_lim : Tendsto f l (𝓝 0)) :
    Tendsto (fun x ↦ (Real.exp (f x) - 1) / f x) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hf_lim)
    (hf_pos.mono fun x hx ↦ (one_le_div hx).mpr (by linarith [Real.add_one_le_exp (f x)])) ?_
  filter_upwards [hf_pos, hf_lim (Iio_mem_nhds one_pos)] with x hx hlt
  have hexp := Real.exp_bound' hx.le hlt.le (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hexp
  have hnum : Real.exp (f x) - 1 ≤ f x + f x ^ 2 := by nlinarith [sq_nonneg (f x)]
  calc (Real.exp (f x) - 1) / f x ≤ (f x + f x ^ 2) / f x := div_le_div_of_nonneg_right hnum hx.le
    _ = 1 + f x := by field_simp [hx.ne']

private lemma tendsto_boundary_family_nhdsGT_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ c * (r - 1) / ((1 + c * r) ^ ((r - 1) / r) - 1) - 1)
      (𝓝[>] 1) (𝓝 (c / Real.log (1 + c) - 1)) := by
  let u : ℝ → ℝ := fun r ↦ ((r - 1) / r) * Real.log (1 + c * r)
  have hu_pos : ∀ᶠ r in 𝓝[>] (1 : ℝ), 0 < u r := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have h1 : (1 : ℝ) < r := mem_Ioi.mp hr
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.log_pos (by nlinarith))
  have hu_lim : Tendsto u (𝓝[>] 1) (𝓝 0) := by
    simpa [u] using (((tendsto_id.sub tendsto_const_nhds).div tendsto_id one_ne_zero).mul
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id))).log
        (by linarith)) : Tendsto (fun r : ℝ ↦ ((r - 1) / r) * Real.log (1 + c * r))
      (𝓝 1) (𝓝 (((1 - 1) / 1) * Real.log (1 + c * 1)))).mono_left nhdsWithin_le_nhds
  have hlog_lim : Tendsto (fun r : ℝ ↦ Real.log (1 + c * r) / r)
      (𝓝[>] 1) (𝓝 (Real.log (1 + c))) := by
    simpa [div_eq_mul_inv] using ((((tendsto_const_nhds.add
      (tendsto_const_nhds.mul tendsto_id))).log (by linarith)).mul
        ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).inv₀ one_ne_zero) :
      Tendsto (fun r : ℝ ↦ Real.log (1 + c * r) * r⁻¹)
        (𝓝 1) (𝓝 (Real.log (1 + c * 1) * 1⁻¹))).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ ↦
      c / (((Real.exp (u r) - 1) / u r) * (Real.log (1 + c * r) / r)) - 1)
      (𝓝[>] 1) (𝓝 (c / (1 * Real.log (1 + c)) - 1)) :=
    (tendsto_const_nhds.div ((tendsto_exp_sub_one_div_one hu_pos hu_lim).mul hlog_lim)
      (mul_ne_zero one_ne_zero (Real.log_pos (by linarith)).ne')).sub tendsto_const_nhds
  rw [one_mul] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hu_pos] with r hr hur
  have h1 : (1 : ℝ) < r := mem_Ioi.mp hr
  have hexp1 : Real.exp (u r) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hur).ne'
  rw [show (1 + c * r) ^ ((r - 1) / r) = Real.exp (u r) by
    dsimp [u]; rw [Real.rpow_def_of_pos (by nlinarith), mul_comm]]
  dsimp only [u] at hur ⊢
  field_simp [hur.ne', hexp1, (Real.log_pos (by nlinarith : 1 < 1 + c * r)).ne',
    (by linarith : r ≠ 0)]

/-- $\lim_{r \to 1^+} \delta^{\mathrm{IP}}(r) = 1 / \log 2 - 1$. -/
theorem tendsto_boundaryIP_nhdsGT_one :
    Tendsto boundaryIP (𝓝[>] 1) (𝓝 (1 / Real.log 2 - 1)) := by
  have heq : boundaryIP = fun r ↦ 1 * (r - 1) / ((1 + 1 * r) ^ ((r - 1) / r) - 1) - 1 := by
    ext r; rw [boundaryIP_def, one_mul, one_mul]
  simpa [heq, show (1 : ℝ) + 1 = 2 by norm_num] using
    tendsto_boundary_family_nhdsGT_one (c := 1) one_pos

/-- Numerical enclosure $1 / \log 2 - 1 \in (0.4426, 0.4428)$. -/
theorem one_div_log_two_sub_one_mem_Ioo :
    1 / Real.log 2 - 1 ∈ Ioo (4426 / 10000 : ℝ) (4428 / 10000) := by
  have hlog0 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog0]; linarith [Real.log_two_lt_d9],
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog0]; linarith [Real.log_two_gt_d9]⟩

/-- $\lim_{r \to 1^+} \delta^{\mathrm{IPH}}(r) = 2 / \log 3 - 1$. -/
theorem tendsto_boundaryIPH_nhdsGT_one :
    Tendsto boundaryIPH (𝓝[>] 1) (𝓝 (2 / Real.log 3 - 1)) := by
  have heq : boundaryIPH = fun r ↦ 2 * (r - 1) / ((1 + 2 * r) ^ ((r - 1) / r) - 1) - 1 :=
    funext boundaryIPH_def
  simpa [heq, show (1 : ℝ) + 2 = 3 by norm_num] using
    tendsto_boundary_family_nhdsGT_one (c := 2) (by norm_num)

/-- Numerical enclosure $2 / \log 3 - 1 \in (0.8204, 0.8206)$. -/
theorem two_div_log_three_sub_one_mem_Ioo :
    2 / Real.log 3 - 1 ∈ Ioo (8204 / 10000 : ℝ) (8206 / 10000) := by
  have hlog0 : 0 < Real.log 3 := by linarith [log_three_gt]
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog0]; linarith [log_three_lt],
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog0]; linarith [log_three_gt]⟩

/-- $\lim_{r \to 1^+} \delta^{\mathrm{ZS}}_{\mathrm{paper}}(r) = +\infty$. -/
theorem tendsto_paperBoundaryZS_nhdsGT_one_atTop :
    Tendsto paperBoundaryZS (𝓝[>] 1) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (1 : ℝ)
    (by positivity : 0 < 1 / (4 * (M' + 2))))] with r hr
  have hr1 : 1 < r := hr.1
  have hr2 : r < 2 := by
    have : 1 / (4 * (M' + 2)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hr.2]
  have ⟨hr0, hrm1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
  have hexp : 1 / (2 * (r - 1) ^ 2) ≤ (r * Real.exp 1) ^ (1 / (r - 1)) := by
    let x : ℝ := (Real.log r + 1) / (r - 1)
    have hx : 1 / (r - 1) ≤ x :=
      div_le_div_of_nonneg_right (by linarith [Real.log_pos hr1]) hrm1.le
    have hsum := Real.sum_le_exp_of_nonneg (le_trans (one_div_pos.mpr hrm1).le hx) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hsum
    have hsq : 1 / (2 * (r - 1) ^ 2) ≤ x ^ 2 / 2 :=
      calc 1 / (2 * (r - 1) ^ 2) = (1 / (r - 1)) ^ 2 / 2 := by
            rw [div_pow, one_pow, div_div, mul_comm 2]
        _ ≤ x ^ 2 / 2 := div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [(one_div_pos.mpr hrm1).le]) hx) (by norm_num)
    rw [show (r * Real.exp 1) ^ (1 / (r - 1)) = Real.exp x by
      rw [Real.rpow_def_of_pos (mul_pos hr0 (Real.exp_pos 1)),
        Real.log_mul hr0.ne' (Real.exp_pos 1).ne', Real.log_exp]; dsimp [x]; congr 1; ring]
    norm_num at hsum; linarith [(one_div_pos.mpr hrm1).le]
  have hlb : 1 / (2 * r * (r - 1)) - 1 ≤ paperBoundaryZS r := by
    rw [paperBoundaryZS_def, show 1 - 1 / r = (r - 1) / r by field_simp [hr0.ne']]
    have := mul_le_mul_of_nonneg_right hexp (div_pos hrm1 hr0).le
    rw [show 1 / (2 * (r - 1) ^ 2) * ((r - 1) / r) = 1 / (2 * r * (r - 1)) by
      field_simp [hr0.ne', hrm1.ne']] at this
    linarith
  have hinv : M' + 2 < 1 / (2 * r * (r - 1)) := by
    rw [lt_div_iff₀ (mul_pos (by positivity) hrm1)]
    have h4 : (r - 1) * (4 * (M' + 2)) < 1 :=
      (lt_div_iff₀ (by positivity : 0 < 4 * (M' + 2))).mp (by linarith [hr.2])
    nlinarith
  linarith [le_max_left M 0]

/-- $\lim_{r \to 1^+} \delta^{\mathrm{ZS}}_{\mathrm{true}}(r) = +\infty$. -/
theorem tendsto_trueBoundaryZS_nhdsGT_one_atTop :
    Tendsto trueBoundaryZS (𝓝[>] 1) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  let ε : ℝ := min (1 / 2) (1 / (4 * (1 + M') ^ 2) ^ 4)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (1 : ℝ) (by positivity : 0 < ε))]
    with r hr
  have hr1 : 1 < r := hr.1
  have hr2 : r < 2 := by have := min_le_left (1 / 2) (1 / (4 * (1 + M') ^ 2) ^ 4); linarith [hr.2]
  have ⟨hrm1, h1M⟩ : 0 < r - 1 ∧ 0 < 1 + M' := ⟨by linarith, by linarith⟩
  let s : ℝ := Real.sqrt (r - 1)
  let t : ℝ := Real.sqrt s
  have ⟨hs0, ht0⟩ : 0 < s ∧ 0 < t :=
    ⟨Real.sqrt_pos.mpr hrm1, Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hrm1)⟩
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs0.le
  have ht4 : t ^ 4 = r - 1 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt hrm1.le]
  have ht_ub : t < 1 / (4 * (1 + M') ^ 2) := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [ht4, div_pow, one_pow]; exact lt_of_lt_of_le (by linarith [hr.2]) (min_le_right _ _)
  have hsq1M : Real.sqrt (1 + M') ≤ 1 + M' := Real.sqrt_le_iff.mpr ⟨h1M.le, by nlinarith⟩
  have hcoef : 2 * Real.sqrt (1 + M') * t < 1 / (2 * (1 + M')) :=
    calc 2 * Real.sqrt (1 + M') * t ≤ 2 * (1 + M') * t := by nlinarith
      _ < 2 * (1 + M') * (1 / (4 * (1 + M') ^ 2)) := by nlinarith
      _ = 1 / (2 * (1 + M')) := by field_simp [h1M.ne']; ring
  let G : ℝ := (1 + M') / s
  have hG0 : 0 < G := div_pos h1M hs0
  have hbd : ∀ x ∈ Icc 0 G, (r - 1) * Real.log (1 + x) ≤ 2 * Real.sqrt (1 + M') * t ^ 3 :=
    fun x hx ↦ by
      have hlog1 : Real.log (1 + x) ≤ 2 * Real.sqrt G := (log_one_add_le_two_sqrt hx.1).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) (by norm_num))
      calc (r - 1) * Real.log (1 + x) ≤ t ^ 4 * (2 * Real.sqrt G) := by
            rw [← ht4]; exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
        _ = 2 * Real.sqrt (1 + M') * t ^ 3 := by
          rw [show Real.sqrt G = Real.sqrt (1 + M') / t by dsimp [G]; rw [Real.sqrt_div h1M.le]]
          field_simp [ht0.ne']
  have hlt : M' < trueBoundaryZS r := by
    refine lt_trueBoundaryZS_of_forall_laplaceExpZS_neg hr1 hM' fun g hg ↦ ?_
    by_cases hgG : g ≤ G
    · have hrlog : 0 ≤ r * Real.log (1 + g * ((r - 1) / (r * (1 + M')))) :=
        mul_nonneg (by linarith) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      have hrg : 1 / G ≤ r / g :=
        (div_le_div_of_nonneg_left zero_le_one hg hgG).trans
          (div_le_div_of_nonneg_right hr1.le hg.le)
      have hneg : 2 * Real.sqrt (1 + M') * t ^ 3 - 1 / G < 0 := by
        have hhalf : 1 / (2 * (1 + M')) < 1 / (1 + M') := by
          rw [div_lt_div_iff₀ (by positivity) h1M]; linarith
        have : 2 * Real.sqrt (1 + M') * t ^ 3 < t ^ 2 / (1 + M') := by
          rw [show t ^ 2 / (1 + M') = t ^ 2 * (1 / (1 + M')) by ring]
          nlinarith [sq_pos_of_pos ht0]
        rw [show (1 / G : ℝ) = t ^ 2 / (1 + M') by
          dsimp [G]; rw [← ht2]; field_simp [h1M.ne', ht0.ne']]
        linarith
      have := hbd g ⟨hg.le, hgG⟩; rw [laplaceExpZS_def]; linarith
    · push Not at hgG
      let α : ℝ := (r - 1) / (r * (1 + M'))
      have hα0 : 0 < α := div_pos hrm1 (mul_pos (by linarith) h1M)
      have ht14 : t < 1 / 4 := lt_of_lt_of_le ht_ub
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith))
      have hs16 : s < 1 / 16 := by rw [← ht2]; nlinarith
      have hGrM : r * M' < G := by
        have : 16 * (1 + M') < G := by dsimp [G]; rw [lt_div_iff₀ hs0]; nlinarith
        nlinarith
      have hcrit : r - 1 - r * α ≤ α * G := by
        rw [show r - 1 - r * α = α * (r * M') by
          dsimp [α]; field_simp [(by linarith : r ≠ 0), h1M.ne']; ring]
        exact mul_le_mul_of_nonneg_left hGrM.le hα0.le
      have hBg := (strictAntiOn_laplaceB hα0 hG0.le hcrit).antitoneOn
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgG.le) hgG.le
      have hBG1 := hbd G ⟨hG0.le, le_rfl⟩
      have hBG2 : s / 2 ≤ r * Real.log (1 + α * G) := by
        rw [show α * G = s / r by
          dsimp [α, G]; rw [← ht4, ← ht2]; field_simp [(by linarith : r ≠ 0), h1M.ne']]
        have h1 : (s / r) / (1 + s / r) < Real.log (1 + s / r) := by
          simpa [add_sub_cancel_left] using
            sub_one_div_lt_log (lt_add_of_pos_right (1 : ℝ) (div_pos hs0 (by linarith)))
        have h2 : (s / r) / 2 ≤ (s / r) / (1 + s / r) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by have : s / r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith)
        calc s / 2 = r * ((s / r) / 2) := by field_simp [(by linarith : r ≠ 0)]
          _ ≤ r * Real.log (1 + s / r) := mul_le_mul_of_nonneg_left (h2.trans h1.le) (by linarith)
      have h12 : 1 / (2 * (1 + M')) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hdiff : 2 * Real.sqrt (1 + M') * t ^ 3 - s / 2 < 0 := by
        rw [← ht2]; nlinarith [sq_pos_of_pos ht0]
      have hrg0 : 0 < r / g := div_pos (by linarith) hg
      rw [laplaceExpZS_def, show g * α = α * g by ring]; linarith
  linarith [le_max_left M 0]

/-- $\lim_{r \to 1^+} \delta^{\mathrm{B}}_{\mathrm{true}}(r) = 0$. -/
theorem tendsto_trueBoundaryBayarri_nhdsGT_one :
    Tendsto trueBoundaryBayarri (𝓝[>] 1) (𝓝 0) := by
  let u : ℝ → ℝ := fun r ↦ ((r - 1) / r) * Real.log r
  have hu_pos : ∀ᶠ r in 𝓝[>] (1 : ℝ), 0 < u r := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have h1 : (1 : ℝ) < r := mem_Ioi.mp hr
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.log_pos h1)
  have hu_lim : Tendsto u (𝓝[>] 1) (𝓝 0) := by
    simpa [u] using (((tendsto_id.sub tendsto_const_nhds).div tendsto_id one_ne_zero).mul
      (Real.continuousAt_log one_ne_zero).tendsto :
      Tendsto (fun r : ℝ ↦ ((r - 1) / r) * Real.log r)
        (𝓝 1) (𝓝 (((1 - 1) / 1) * Real.log 1))).mono_left nhdsWithin_le_nhds
  have h1 := (tendsto_exp_sub_one_div_one hu_pos hu_lim).inv₀ one_ne_zero
  have h2 : Tendsto (fun r : ℝ ↦ (r - 1) / Real.log r) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact (one_le_div (Real.log_pos (mem_Ioi.mp hr))).mpr
        (Real.log_le_sub_one_of_pos (by linarith [mem_Ioi.mp hr]))
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      have ⟨h1r, hr0⟩ : 1 < r ∧ 0 < r := ⟨mem_Ioi.mp hr, by linarith [mem_Ioi.mp hr]⟩
      dsimp only [id_eq]
      exact (div_le_iff₀ (Real.log_pos h1r)).mpr
        (by calc r - 1 = r * ((r - 1) / r) := by field_simp [hr0.ne']
              _ ≤ r * Real.log r := mul_le_mul_of_nonneg_left (sub_one_div_lt_log h1r).le hr0.le)
  have hprod := (h1.mul h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [inv_one, one_mul, sub_self] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hu_pos] with r hr hur
  have h1r : (1 : ℝ) < r := mem_Ioi.mp hr
  have hexp1 : Real.exp (u r) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hur).ne'
  rw [trueBoundaryBayarri_def, show r ^ ((r - 1) / r) = Real.exp (u r) by
    dsimp [u]; rw [Real.rpow_def_of_pos (by linarith), mul_comm]]
  dsimp only [u] at hur ⊢
  field_simp [hur.ne', hexp1, (Real.log_pos h1r).ne', (by linarith : r ≠ 0)]

end LimitsAtOne
section OrderingsAndInclusions

/-- $\delta^{\mathrm{IPH}}(r) < \delta^{\mathrm{ZS}}_{\mathrm{paper}}(r)$ for all `1 < r`. -/
theorem boundaryIPH_lt_paperBoundaryZS {r : ℝ} (hr : 1 < r) :
    boundaryIPH r < paperBoundaryZS r := by
  by_cases hr3 : r ≤ 3
  · let m : ℝ := (1 + r) / 2
    have hm1 : 1 < m := by dsimp [m]; linarith
    have hlt_m := strictAntiOn_boundaryIPH hm1 hr (by dsimp [m]; linarith)
    have hle_lim : boundaryIPH m ≤ 2 / Real.log 3 - 1 :=
      ge_of_tendsto tendsto_boundaryIPH_nhdsGT_one (Filter.eventually_of_mem (Ioo_mem_nhdsGT hm1)
        fun s hs ↦ (strictAntiOn_boundaryIPH hs.1 hm1 hs.2).le)
    have h3_lt : (8206 / 10000 : ℝ) < paperBoundaryZS 3 := by
      have hrpow : (27309 / 10000 : ℝ) < (3 * Real.exp 1) ^ (1 / (3 - 1 : ℝ)) :=
        lt_rpow_inv_of_pow_lt (by norm_num) (by positivity) (by norm_num)
          (by norm_num; linarith [Real.exp_one_gt_d9])
      rw [paperBoundaryZS_def]; nlinarith
    have h3_le := strictAntiOn_paperBoundaryZS.antitoneOn hr (by norm_num : (1 : ℝ) < 3) hr3
    linarith [two_div_log_three_sub_one_mem_Ioo.2]
  · push Not at hr3
    by_cases hr4 : r ≤ 4
    · have h3_le := strictAntiOn_boundaryIPH.antitoneOn (by norm_num : (1 : ℝ) < 3) hr hr3.le
      have h3_ub : boundaryIPH 3 < 51 / 100 := by
        have h7 : (365 / 100 : ℝ) < (7 : ℝ) ^ ((2 : ℝ) / 3) :=
          lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 3) (by norm_num)
        rw [boundaryIPH_def, show (1 + 2 * (3 : ℝ)) = 7 by norm_num,
          show ((3 : ℝ) - 1) / 3 = 2 / 3 by norm_num, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
        linarith
      have h4_lb : (65 / 100 : ℝ) < paperBoundaryZS 4 := by
        have h4e : (22 / 10 : ℝ) < (4 * Real.exp 1) ^ (1 / (4 - 1 : ℝ)) :=
          lt_rpow_inv_of_pow_lt (by norm_num) (by positivity) (by norm_num)
            (by norm_num; linarith [Real.exp_one_gt_d9])
        rw [paperBoundaryZS_def]; nlinarith
      have h4_le := strictAntiOn_paperBoundaryZS.antitoneOn hr (by norm_num : (1 : ℝ) < 4) hr4
      linarith
    · push Not at hr4
      have ⟨hr0, hrm1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
      let t : ℝ := Real.sqrt r
      let u : ℝ := t - 2
      have ht2 : t ^ 2 = r := Real.sq_sqrt hr0.le
      have hu0 : 0 ≤ u := by linarith [Real.le_sqrt_of_sq_le (by linarith : (2 : ℝ) ^ 2 ≤ r)]
      have hv_ub : (Real.log r + 1) / (r - 1) ≤ (t + 39 / 100) / (r - 1) := by
        refine div_le_div_of_nonneg_right ?_ hrm1.le
        have ht0 : 0 < t := Real.sqrt_pos.mpr hr0
        have h1 := Real.log_le_sub_one_of_pos (show 0 < t / 2 by positivity)
        rw [show r = (2 : ℝ) ^ 2 * (t / 2) ^ 2 by rw [div_pow, ht2]; ring,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      let v : ℝ := (Real.log r + 1) / (r - 1)
      let w : ℝ := Real.log (1 + 2 * r) / r
      have hv0 : 0 ≤ v := div_nonneg (by linarith [Real.log_pos hr]) hrm1.le
      have hv1 : v ≤ 1 := hv_ub.trans ((div_le_one hrm1).mpr
        (by rw [← ht2, show t = u + 2 by dsimp [u]; ring]; nlinarith [sq_nonneg u]))
      have hexp_v : Real.exp v - 1 ≤ (t + 39 / 100) / (r - 1) +
          ((t + 39 / 100) / (r - 1)) ^ 2 := by
        have hbd := Real.exp_bound' hv0 hv1 (n := 3) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hbd
        have : v ^ 3 ≤ v ^ 2 := by nlinarith
        have h1 : Real.exp v - 1 ≤ v + v ^ 2 := by norm_num at hbd; nlinarith
        have hnonneg : 0 ≤ (t + 39 / 100) / (r - 1) := div_nonneg (by positivity) hrm1.le
        nlinarith [sq_le_sq' (by linarith : -((t + 39 / 100) / (r - 1)) ≤ v) hv_ub]
      have hvw : ((189 / 1000) * r + 2191 / 1000) / (r * (r - 1)) < v - w := by
        have hlog4 : 138 / 100 < Real.log r := by
          have : Real.log (2 ^ 2) ≤ Real.log r := Real.log_le_log (by norm_num) (by linarith)
          rw [Real.log_pow] at this; norm_num at this; linarith [Real.log_two_gt_d9]
        have hlog2r : Real.log (2 + 1 / r) < 811 / 1000 := by
          have h1 : Real.log (2 + 1 / r) ≤ Real.log ((3 / 2) ^ 2) :=
            Real.log_le_log (by positivity)
              (by linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4) hr4])
          rw [Real.log_pow, one_div] at h1; norm_num at h1
          rw [one_div]; linarith [log_three_halves_lt]
        have hsplit : Real.log (1 + 2 * r) = Real.log r + Real.log (2 + 1 / r) := by
          rw [← Real.log_mul hr0.ne' (by positivity),
            show r * (2 + 1 / r) = 1 + 2 * r by field_simp [hr0.ne']; ring]
        rw [show v - w = (Real.log r + r - (r - 1) * Real.log (2 + 1 / r)) / (r * (r - 1)) by
          dsimp [v, w]; rw [hsplit]; field_simp [hr0.ne', hrm1.ne']; ring]
        exact div_lt_div_of_pos_right (by nlinarith) (mul_pos hr0 hrm1)
      have hpoly : 0 < (1 + 2 * r) * (((189 / 1000) * r + 2191 / 1000) / (r * (r - 1))) -
          ((t + 39 / 100) / (r - 1) + ((t + 39 / 100) / (r - 1)) ^ 2) := by
        rw [← ht2, show (1 + 2 * t ^ 2) * (((189 / 1000) * t ^ 2 + 2191 / 1000) /
            (t ^ 2 * (t ^ 2 - 1))) - ((t + 39 / 100) / (t ^ 2 - 1) +
            ((t + 39 / 100) / (t ^ 2 - 1)) ^ 2) =
            (140203 / 5000 + 190859 / 2500 * u + 771699 / 10000 * u ^ 2 + 10781 / 250 * u ^ 3 +
              15483 / 1000 * u ^ 4 + 442 / 125 * u ^ 5 + 189 / 500 * u ^ 6) /
              (t ^ 2 * (t ^ 2 - 1) ^ 2) by
          rw [show t = u + 2 by dsimp [u]; ring]
          field_simp [(by nlinarith : (u + 2) ^ 2 ≠ 0),
            (by nlinarith : (u + 2) ^ 2 - 1 ≠ 0)]; ring]
        exact div_pos (by positivity) (mul_pos (by nlinarith) (by nlinarith))
      have hmain : 2 * r / Real.exp v < (1 + 2 * r) * Real.exp (-w) - 1 := by
        have hcmp : Real.exp v - 1 < (1 + 2 * r) * (Real.exp (v - w) - 1) := by
          have := Real.add_one_le_exp (v - w); nlinarith
        rw [show Real.exp (v - w) = Real.exp v * Real.exp (-w) by
          rw [← Real.exp_add, sub_eq_add_neg]] at hcmp
        rw [div_lt_iff₀ (Real.exp_pos v)]
        linarith
      rw [show Real.exp v = (r * Real.exp 1) ^ (1 / (r - 1)) by
          rw [Real.rpow_def_of_pos (mul_pos hr0 (Real.exp_pos 1)),
            Real.log_mul hr0.ne' (Real.exp_pos 1).ne', Real.log_exp]; dsimp [v]; congr 1; ring,
        show (1 + 2 * r) * Real.exp (-w) = (1 + 2 * r) ^ ((r - 1) / r) by
          rw [Real.rpow_def_of_pos (by linarith), show Real.log (1 + 2 * r) * ((r - 1) / r) =
            Real.log (1 + 2 * r) + (-w) by dsimp [w]; field_simp [hr0.ne']; ring,
            Real.exp_add, Real.exp_log (by linarith)]] at hmain
      have h2r : 2 * r < ((1 + 2 * r) ^ ((r - 1) / r) - 1) * (r * Real.exp 1) ^ (1 / (r - 1)) :=
        (div_lt_iff₀ (by positivity)).mp hmain
      rw [boundaryIPH_def, paperBoundaryZS_def, sub_lt_sub_iff_right,
        show 1 - 1 / r = (r - 1) / r by field_simp [hr0.ne'],
        div_lt_iff₀ (sub_pos.mpr (Real.one_lt_rpow (by linarith) (div_pos hrm1 hr0)))]
      nlinarith [mul_lt_mul_of_pos_left h2r (div_pos hrm1 hr0),
        show (r - 1) / r * (2 * r) = 2 * (r - 1) by field_simp [hr0.ne']]

/-- $\delta^{\mathrm{IPH}}(r) < \delta^{\mathrm{ZS}}_{\mathrm{true}}(r)$ for all `1 < r`. -/
theorem boundaryIPH_lt_trueBoundaryZS {r : ℝ} (hr : 1 < r) :
    boundaryIPH r < trueBoundaryZS r := by
  refine lt_trueBoundaryZS_of_forall_laplaceExpZS_neg hr (boundaryIPH_pos hr).le fun g hg ↦ ?_
  have ⟨hr0, hrm1⟩ : 0 < r ∧ 0 < r - 1 := ⟨by linarith, by linarith⟩
  let D : ℝ := (1 + 2 * r) ^ ((r - 1) / r)
  have hD1 : 1 < D := Real.one_lt_rpow (by linarith) (div_pos hrm1 hr0)
  have hD_lt : D < 1 + 2 * r :=
    Real.rpow_lt_self_of_one_lt (by linarith) ((div_lt_one hr0).mpr (by linarith))
  let α : ℝ := (D - 1) / (2 * r)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα_eq : (r - 1) / (r * (1 + boundaryIPH r)) = α := by
    rw [boundaryIPH_def, add_sub_cancel]; change (r - 1) / (r * (2 * (r - 1) / (D - 1))) = α
    dsimp [α]; field_simp [hr0.ne', hrm1.ne', (by linarith : D - 1 ≠ 0)]
  have h2ra : 1 + 2 * r * α = D := by dsimp [α]; field_simp [hr0.ne']; ring
  have hlogD : Real.log D = ((r - 1) / r) * Real.log (1 + 2 * r) := by
    dsimp [D]; rw [Real.rpow_def_of_pos (by linarith), Real.log_exp, mul_comm]
  by_cases hgr : g < 2 * r
  · have hlog1 : (r - 1) * Real.log ((1 + g) / (1 + α * g)) < Real.log D := by
      have h1 : Real.log ((1 + g) / (1 + α * g)) < Real.log (1 + 2 * r) / r :=
        calc Real.log ((1 + g) / (1 + α * g)) < Real.log ((1 + 2 * r) / D) :=
              Real.log_lt_log (by positivity)
                (by rw [← h2ra, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
          _ = Real.log (1 + 2 * r) - Real.log D := Real.log_div (by positivity) (by positivity)
          _ = Real.log (1 + 2 * r) / r := by rw [hlogD]; field_simp [hr0.ne']; ring
      calc (r - 1) * Real.log ((1 + g) / (1 + α * g)) < (r - 1) * (Real.log (1 + 2 * r) / r) :=
            mul_lt_mul_of_pos_left h1 hrm1
        _ = Real.log D := by rw [hlogD]; field_simp [hr0.ne']
    have hBg : (r - 1) * Real.log (1 + g) - r * Real.log (1 + α * g) <
        Real.log (D / (1 + α * g)) := by
      rw [Real.log_div (by positivity : D ≠ 0) (by positivity), show (r - 1) * Real.log (1 + g) -
          r * Real.log (1 + α * g) = (r - 1) * Real.log ((1 + g) / (1 + α * g)) -
          Real.log (1 + α * g) by rw [Real.log_div (by positivity) (by positivity)]; ring]
      linarith
    have hlog2 : Real.log (D / (1 + α * g)) < Real.log 2 + Real.log (r / g) := by
      rw [← Real.log_mul (by norm_num) (div_pos hr0 hg).ne', ← mul_div_assoc]
      refine Real.log_lt_log (by positivity) ?_
      rw [← h2ra, div_lt_div_iff₀ (by positivity) hg]; nlinarith
    have hlogrg := Real.log_le_sub_one_of_pos (div_pos hr0 hg)
    rw [laplaceExpZS_def, hα_eq, show g * α = α * g by ring]; linarith [Real.log_two_lt_d9]
  · push Not at hgr
    have h3D : 1 + 2 * r < 3 * D := by
      have hwm := rpow_lt_weighted_mean (by linarith : (0 : ℝ) < 1 + 2 * r) (by linarith)
        (one_div_pos.mpr hr0) ((div_lt_one hr0).mpr hr)
      have hid : (1 / r) * (1 + 2 * r) + (1 - 1 / r) = 3 := by field_simp [hr0.ne']; ring
      have hprod : D * (1 + 2 * r) ^ (1 / r) = 1 + 2 * r := by
        dsimp [D]; rw [← Real.rpow_add (by linarith : 0 < 1 + 2 * r),
          show (r - 1) / r + 1 / r = 1 by field_simp [hr0.ne']; ring, Real.rpow_one]
      linarith [mul_lt_mul_of_pos_left (by linarith : (1 + 2 * r) ^ (1 / r) < 3)
        (by linarith : 0 < D)]
    have hB2r : (r - 1) * Real.log (1 + 2 * r) - r * Real.log (1 + α * (2 * r)) = 0 := by
      rw [show α * (2 * r) = 2 * r * α by ring, h2ra, hlogD]; field_simp [hr0.ne']; ring
    have hBg := (strictAntiOn_laplaceB hα0 (by positivity : (0 : ℝ) ≤ 2 * r)
      (by linarith : r - 1 - r * α ≤ α * (2 * r))).antitoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgr) hgr
    rw [laplaceExpZS_def, hα_eq, show g * α = α * g by ring]; linarith [div_pos hr0 hg]

/-- `0 < trueBoundaryZS r` for all `1 < r`. -/
theorem trueBoundaryZS_pos {r : ℝ} (hr : 1 < r) : 0 < trueBoundaryZS r :=
  (boundaryIPH_pos hr).trans (boundaryIPH_lt_trueBoundaryZS hr)

private lemma ssubset_of_lt_on_Ioi {f g : ℝ → ℝ} {A B : Set (ℝ × ℝ)}
    (hA : ∀ q, q ∈ A ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < f q.1)
    (hB : ∀ q, q ∈ B ↔ 1 < q.1 ∧ 0 ≤ q.2 ∧ q.2 < g q.1)
    (hf2 : 0 ≤ f 2) (hfg : ∀ r, 1 < r → f r < g r) : A ⊂ B := by
  refine ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
  · rw [hA] at hq; rw [hB]; exact ⟨hq.1, hq.2.1, hq.2.2.trans (hfg q.1 hq.1)⟩
  · have hmem : (2, f 2) ∈ B := (hB _).mpr ⟨by norm_num, hf2, hfg 2 (by norm_num)⟩
    rw [← heq, hA] at hmem; exact lt_irrefl _ hmem.2.2

/-- Strict inclusion `trueInconsistencySetBayarri ⊂ inconsistencySetIP`. -/
theorem trueInconsistencySetBayarri_ssubset_inconsistencySetIP :
    trueInconsistencySetBayarri ⊂ inconsistencySetIP :=
  ssubset_of_lt_on_Ioi mem_trueInconsistencySetBayarri_iff mem_inconsistencySetIP_iff
    (trueBoundaryBayarri_pos (by norm_num)).le (fun _ ↦ trueBoundaryBayarri_lt_boundaryIP)

/-- Strict inclusion `inconsistencySetIP ⊂ inconsistencySetIPH`. -/
theorem inconsistencySetIP_ssubset_inconsistencySetIPH :
    inconsistencySetIP ⊂ inconsistencySetIPH :=
  ssubset_of_lt_on_Ioi mem_inconsistencySetIP_iff mem_inconsistencySetIPH_iff
    (boundaryIP_pos (by norm_num)).le (fun _ ↦ boundaryIP_lt_boundaryIPH)

/-- Strict inclusion `inconsistencySetIPH ⊂ trueInconsistencySetZS`. -/
theorem inconsistencySetIPH_ssubset_trueInconsistencySetZS :
    inconsistencySetIPH ⊂ trueInconsistencySetZS :=
  ssubset_of_lt_on_Ioi mem_inconsistencySetIPH_iff mem_trueInconsistencySetZS_iff
    (boundaryIPH_pos (by norm_num)).le (fun _ ↦ boundaryIPH_lt_trueBoundaryZS)

/-- Strict inclusion `inconsistencySetIPH ⊂ paperInconsistencySetZS`. -/
theorem inconsistencySetIPH_ssubset_paperInconsistencySetZS :
    inconsistencySetIPH ⊂ paperInconsistencySetZS := by
  refine ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_inconsistencySetIPH_iff] at hq
    rw [mem_paperInconsistencySetZS_iff_le_paperBoundaryZS]
    exact ⟨hq.1, hq.2.1, (hq.2.2.trans (boundaryIPH_lt_paperBoundaryZS hq.1)).le⟩
  · have hmem : (2, boundaryIPH 2) ∈ paperInconsistencySetZS :=
      (mem_paperInconsistencySetZS_iff_le_paperBoundaryZS _).mpr
        ⟨by norm_num, (boundaryIPH_pos (by norm_num)).le,
          (boundaryIPH_lt_paperBoundaryZS (by norm_num)).le⟩
    rw [← heq, mem_inconsistencySetIPH_iff] at hmem; exact lt_irrefl _ hmem.2.2

end OrderingsAndInclusions

section LimitsAtTop

private lemma tendsto_log_one_add_div_atTop :
    Tendsto (fun r : ℝ ↦ (Real.log (1 + r) + 1) / r) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ 2 / Real.sqrt r + 1 / r) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ div_nonneg
      (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + r)]) (by linarith))
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ by
      have hr0 : 0 < r := by linarith
      calc (Real.log (1 + r) + 1) / r ≤ (2 * Real.sqrt r + 1) / r :=
            div_le_div_of_nonneg_right (by linarith [log_one_add_le_two_sqrt hr0.le]) hr0.le
        _ = 2 / Real.sqrt r + 1 / r := by
          field_simp [hr0.ne', (Real.sqrt_pos.mpr hr0).ne']; nlinarith [Real.sq_sqrt hr0.le])

/-- $\lim_{r \to \infty} \delta^{\mathrm{ZS}}_{\mathrm{paper}}(r) = 0$. -/
theorem tendsto_paperBoundaryZS_atTop :
    Tendsto paperBoundaryZS atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun r : ℝ ↦ (Real.log r + 1) / (r - 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_one_add_div_atTop)
      (eventually_gt_atTop (1 : ℝ) |>.mono fun r hr ↦
        div_nonneg (by linarith [Real.log_pos hr]) (by linarith))
      (eventually_ge_atTop (2 : ℝ) |>.mono fun r hr ↦
        calc (Real.log r + 1) / (r - 1) ≤ (Real.log (1 + r) + 1) / (r / 2) :=
              div_le_div₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + r)])
                (by linarith [Real.log_le_log (by linarith) (by linarith : r ≤ 1 + r)])
                (by linarith) (by linarith)
          _ = 2 * ((Real.log (1 + r) + 1) / r) := by ring)
  have h1r : Tendsto (fun r : ℝ ↦ 1 - 1 / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hpow : Tendsto (fun r : ℝ ↦ (r * Real.exp 1) ^ (1 / (r - 1))) atTop (𝓝 1) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hexp_lim).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦ by
        have hr0 : 0 < r := by linarith
        dsimp only [Function.comp_apply]
        rw [Real.rpow_def_of_pos (mul_pos hr0 (Real.exp_pos 1)),
          Real.log_mul hr0.ne' (Real.exp_pos 1).ne', Real.log_exp]; congr 1)
  have hfin := (hpow.mul h1r).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [mul_one, sub_self] at hfin; exact hfin.congr (fun r ↦ (paperBoundaryZS_def r).symm)

/-- $\lim_{r \to \infty} \delta^{\mathrm{ZS}}_{\mathrm{true}}(r) = 0$. -/
theorem tendsto_trueBoundaryZS_atTop :
    Tendsto trueBoundaryZS atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr; exact ha.trans (trueBoundaryZS_pos hr)
  · let δ : ℝ := min (ε / 2) 1
    have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_one_add_div_atTop (Iic_mem_nhds (Real.log_pos (by linarith : 1 < 1 + δ)))]
      with r hr hbd
    have hlap : 0 ≤ laplaceExpZS r δ r := by
      have harg : 1 + r * ((r - 1) / (r * (1 + δ))) ≤ (1 + r) / (1 + δ) := by
        rw [show r * ((r - 1) / (r * (1 + δ))) = (r - 1) / (1 + δ) by
          field_simp [(by linarith : r ≠ 0), (by linarith : 1 + δ ≠ 0)],
          one_add_div (by linarith : 1 + δ ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith [min_le_right (ε / 2) 1]) (by linarith)
      have hlog := Real.log_le_log (by positivity : 0 < 1 + r * ((r - 1) / (r * (1 + δ)))) harg
      rw [Real.log_div (by linarith) (by linarith)] at hlog
      have hrate := (div_le_iff₀ (by linarith : 0 < r)).mp hbd
      rw [laplaceExpZS_def, div_self (by linarith : r ≠ 0)]; nlinarith
    have hle : trueBoundaryZS r ≤ δ := by
      rw [trueBoundaryZS_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hδ0.le, r, by linarith, hlap⟩
    exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- $\lim_{r \to \infty} \delta^{\mathrm{IPH}}(r) = 0$. -/
theorem tendsto_boundaryIPH_atTop : Tendsto boundaryIPH atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_trueBoundaryZS_atTop
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (boundaryIPH_pos hr).le)
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (boundaryIPH_lt_trueBoundaryZS hr).le)

/-- $\lim_{r \to \infty} \delta^{\mathrm{IP}}(r) = 0$. -/
theorem tendsto_boundaryIP_atTop : Tendsto boundaryIP atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_boundaryIPH_atTop
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (boundaryIP_pos hr).le)
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (boundaryIP_lt_boundaryIPH hr).le)

/-- $\lim_{r \to \infty} \delta^{\mathrm{B}}_{\mathrm{true}}(r) = 0$. -/
theorem tendsto_trueBoundaryBayarri_atTop : Tendsto trueBoundaryBayarri atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_boundaryIP_atTop
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (trueBoundaryBayarri_pos hr).le)
    (eventually_gt_atTop (1 : ℝ) |>.mono fun _ hr ↦ (trueBoundaryBayarri_lt_boundaryIP hr).le)

end LimitsAtTop

section SeparationWitnesses

/-- At `r = 2`, $\delta^{\mathrm{ZS}}_{\mathrm{true}}(2) < 3 / 2$. -/
theorem trueBoundaryZS_two_lt_three_halves : trueBoundaryZS 2 < 3 / 2 := by
  have hlog17 : Real.log (17 / 7) < 89 / 100 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (89 / 100 : ℝ)) (by norm_num) 6
    have hnum : (17 / 7 : ℝ) < ∑ m ∈ Finset.range 6, (89 / 100 : ℝ) ^ m / m.factorial := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [Nat.factorial]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le hnum hsum)
  have hlap : 0 ≤ laplaceExpZS 2 (145 / 100) 7 := by
    rw [laplaceExpZS_def, show (1 + (7 : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow,
      show 1 + 7 * ((2 - 1) / (2 * (1 + (145 / 100 : ℝ)))) = 17 / 7 by norm_num]
    norm_num; linarith [Real.log_two_gt_d9]
  have hle : trueBoundaryZS 2 ≤ 145 / 100 := by
    rw [trueBoundaryZS_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨by norm_num, 7, by norm_num, hlap⟩
  linarith

/-- Separation at `(2, 3/2)` between `paperInconsistencySetZS` and `trueInconsistencySetZS`. -/
theorem paperInconsistencySetZS_sep_two :
    (2, 3 / 2) ∈ paperInconsistencySetZS ∧ (2, 3 / 2) ∉ trueInconsistencySetZS := by
  refine ⟨?_, fun h ↦ by simp only [mem_trueInconsistencySetZS_iff] at h
                         linarith [trueBoundaryZS_two_lt_three_halves]⟩
  rw [mem_paperInconsistencySetZS_iff_le_paperBoundaryZS, paperBoundaryZS_def]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (1 / ((2 : ℝ) - 1)) = 1 by norm_num, Real.rpow_one]; linarith [Real.exp_one_gt_d9]

/-- At `r = 5`, $54 / 100 < \delta^{\mathrm{ZS}}_{\mathrm{true}}(5)$. -/
theorem fifty_four_div_hundred_lt_trueBoundaryZS_five : (54 / 100 : ℝ) < trueBoundaryZS 5 := by
  refine lt_trueBoundaryZS_of_forall_laplaceExpZS_neg (by norm_num) (by norm_num) fun g hg ↦ ?_
  have hexp := Real.sum_le_exp_of_nonneg (div_nonneg (by norm_num) hg.le : 0 ≤ 5 / g) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hexp
  have hpoly : 0 < (1 + 40 / 77 * g) ^ 5 * (g ^ 3 + 5 * g ^ 2 + 25 / 2 * g + 125 / 6) -
      g ^ 3 * (1 + g) ^ 4 := by
    rw [show (1 + 40 / 77 * g) ^ 5 * (g ^ 3 + 5 * g ^ 2 + 25 / 2 * g + 125 / 6) -
        g ^ 3 * (1 + g) ^ 4 =
        (378 / 10000) * g ^ 4 * (g ^ 2 - 6 * g - 25) ^ 2 + (1 / 5) * g ^ 4 * (g - 6) ^ 2 +
          (125 / 6 + 30775 / 462 * g + 1666435 / 17787 * g ^ 2 +
            103987000 / 1369599 * g ^ 3 + 26890633661 / 4218364920 * g ^ 4 +
            43695904163 / 406017623550 * g ^ 5 + 166241791211 / 6766960392500 * g ^ 6 +
            23266420769 / 3383480196250 * g ^ 7 + 417794327 / 13533920785000 * g ^ 8) by ring]
    positivity
  have hmul : (1 + g) ^ 4 < (1 + 40 / 77 * g) ^ 5 * Real.exp (5 / g) := by
    have h1 : g ^ 3 + 5 * g ^ 2 + 25 / 2 * g + 125 / 6 ≤ g ^ 3 * Real.exp (5 / g) := by
      refine (div_le_iff₀' (pow_pos hg 3)).mp ?_
      rw [show (g ^ 3 + 5 * g ^ 2 + 25 / 2 * g + 125 / 6) / g ^ 3 =
        1 + 5 / g + (5 / g) ^ 2 / 2 + (5 / g) ^ 3 / 6 by field_simp [hg.ne']; ring]
      norm_num at hexp; exact hexp
    exact lt_of_mul_lt_mul_left (by nlinarith [pow_pos (by positivity : 0 < 1 + 40 / 77 * g) 5] :
      g ^ 3 * (1 + g) ^ 4 < g ^ 3 * ((1 + 40 / 77 * g) ^ 5 * Real.exp (5 / g))) (pow_pos hg 3).le
  have hlog := Real.log_lt_log (pow_pos (by linarith) 4) hmul
  rw [Real.log_pow, Real.log_mul (pow_pos (by positivity) 5).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp] at hlog
  rw [laplaceExpZS_def, show (5 - 1 : ℝ) / (5 * (1 + 54 / 100)) = 40 / 77 by norm_num,
    show g * (40 / 77) = 40 / 77 * g by ring]; norm_num at hlog ⊢; linarith

/-- Separation at `(5, 54/100)` between `paperInconsistencySetZS` and `trueInconsistencySetZS`. -/
theorem paperInconsistencySetZS_sep_five :
    (5, 54 / 100) ∉ paperInconsistencySetZS ∧ (5, 54 / 100) ∈ trueInconsistencySetZS := by
  refine ⟨fun h ↦ ?_, (mem_trueInconsistencySetZS_iff _).mpr
    ⟨by norm_num, by norm_num, fifty_four_div_hundred_lt_trueBoundaryZS_five⟩⟩
  rw [mem_paperInconsistencySetZS_iff_le_paperBoundaryZS, paperBoundaryZS_def] at h
  have h4 : (5 * Real.exp 1) ^ (1 / (5 - 1 : ℝ)) < 77 / 40 :=
    rpow_inv_lt_of_lt_pow (by positivity) (by norm_num) (by norm_num)
      (by norm_num; linarith [Real.exp_one_lt_d9])
  norm_num at h h4; linarith

/-- At `r = 2`, $\delta^{\mathrm{B}}_{\mathrm{true}}(2) < 1$. -/
theorem trueBoundaryBayarri_two_lt_one : trueBoundaryBayarri 2 < 1 := by
  have h2 : (5 / 4 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) :=
    lt_rpow_of_pow_lt (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2) (by norm_num)
  rw [trueBoundaryBayarri_def, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith

/-- Separation at `(2, 1)` between `paperInconsistencySetBayarri` and
`trueInconsistencySetBayarri`. -/
theorem paperInconsistencySetBayarri_sep_two :
    (2, 1) ∈ paperInconsistencySetBayarri ∧ (2, 1) ∉ trueInconsistencySetBayarri := by
  refine ⟨?_, fun h ↦ by simp only [mem_trueInconsistencySetBayarri_iff] at h
                         linarith [trueBoundaryBayarri_two_lt_one]⟩
  rw [mem_paperInconsistencySetBayarri_iff]
  have h1 : ((2 : ℝ) / (2 - 1)) ^ ((2 : ℝ) - 1) = 2 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; norm_num
  have h2 : (1 + (1 : ℝ)) ^ (2 : ℝ) = 4 := by
    simpa using (Real.rpow_natCast (1 + 1 : ℝ) 2).trans (by norm_num)
  refine ⟨by norm_num, by norm_num, ?_⟩; dsimp only; rw [Real.exp_neg, h1, h2, ← div_eq_mul_inv]
  norm_num; rw [div_le_one (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]

/-- At `r = 5`, $18 / 100 < \delta^{\mathrm{B}}_{\mathrm{true}}(5)$. -/
theorem eighteen_div_hundred_lt_trueBoundaryBayarri_five :
    (18 / 100 : ℝ) < trueBoundaryBayarri 5 := by
  have h5 : (5 : ℝ) ^ ((4 : ℝ) / 5) < 219 / 59 :=
    rpow_lt_of_lt_pow (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 5) (by norm_num)
  have h1 : 0 < 5 * ((5 : ℝ) ^ ((4 : ℝ) / 5) - 1) := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4 / 5)]
  rw [trueBoundaryBayarri_def, show ((5 : ℝ) - 1) / 5 = 4 / 5 by norm_num,
    lt_sub_iff_add_lt, lt_div_iff₀ h1]; linarith

/-- Separation at `(5, 18/100)` between `paperInconsistencySetBayarri` and
`trueInconsistencySetBayarri`. -/
theorem paperInconsistencySetBayarri_sep_five :
    (5, 18 / 100) ∉ paperInconsistencySetBayarri ∧
      (5, 18 / 100) ∈ trueInconsistencySetBayarri := by
  refine ⟨fun h ↦ ?_, (mem_trueInconsistencySetBayarri_iff _).mpr
    ⟨by norm_num, by norm_num, eighteen_div_hundred_lt_trueBoundaryBayarri_five⟩⟩
  rw [mem_paperInconsistencySetBayarri_iff] at h; have hle := h.2.2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)] at hle
  norm_num at hle; linarith [Real.exp_one_lt_d9]
end SeparationWitnesses
end Papers.arxiv_2505_11705
end
