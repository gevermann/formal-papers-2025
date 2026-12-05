module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "On the bias of
   the Gini coefficient estimator for zero-truncated Poisson distributions", arXiv:2504.04518
   (v1), https://arxiv.org/abs/2504.04518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarcumQ.Diagonal
public import Papers.arxiv_2504_04518.ZtpDistribution

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncated Laplace Transform and Size-Biased Limits for ZTP Distributions

Formalizes the truncated Laplace sum `H(x, x*)`, the Laplace
transform `ℒ_F`, Propositions 3.2, 3.3, and 3.4, and Lemma 3.5 of
Roberto Vila and Helton Saulo, *"On the bias of the Gini coefficient estimator for zero-truncated
Poisson distributions"* (`arXiv:2504.04518v1`), using canonical
`ProbabilityTheory.marcumQ` and `ProbabilityTheory.marcumQ1` from `PaperLib`:

1. **Truncated Laplace sum `H(x, x*)`**: `ztpH`,
   `ztpHReal`, and Proposition 3.2 (`ztpH_eq_upperIncompleteGamma`, `ztpH_eq_ztpHReal`).
2. **Laplace transform `ℒ_F`**: `ztpLaplace`, Proposition 3.3 (`ztpLaplace_eq`),
   and limit representations (`tendsto_ztpHReal_mul_atTop`, `tendsto_ztpH_atTop`).
3. **Size-biased expectation**: `ztpSizeBiasedExpH`,
   `ztpSizeBiasedExpH_eq_tsum`, and Proposition 3.4 (`ztpSizeBiasedExpH_eq_integral`).
4. **Lemma 3.5**: `ztpSizeBiasedExpH_one`,
   `tendsto_ztpSizeBiasedExpH_nhds_one`, and `tendsto_ztpSizeBiasedExpH_atTop` in terms of
   canonical `ProbabilityTheory.marcumQ 1`.

## Main declarations

* `Papers.arxiv_2504_04518.ztpH`, `Papers.arxiv_2504_04518.ztpHReal`,
  `Papers.arxiv_2504_04518.ztpH_eq_upperIncompleteGamma`,
  `Papers.arxiv_2504_04518.ztpH_eq_ztpHReal`, `Papers.arxiv_2504_04518.ztpLaplace`,
  `Papers.arxiv_2504_04518.ztpLaplace_eq`, `Papers.arxiv_2504_04518.tendsto_ztpH_atTop`.
* `Papers.arxiv_2504_04518.ztpSizeBiasedExpH`,
  `Papers.arxiv_2504_04518.ztpSizeBiasedExpH_eq_tsum`,
  `Papers.arxiv_2504_04518.ztpSizeBiasedExpH_eq_integral`,
  `Papers.arxiv_2504_04518.ztpSizeBiasedExpH_one`,
  `Papers.arxiv_2504_04518.tendsto_ztpSizeBiasedExpH_nhds_one`,
  `Papers.arxiv_2504_04518.tendsto_ztpSizeBiasedExpH_atTop`.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - `\label{def-H-function}` (lines 451–462): `ztpH`.
  - `\label{prop-1}` (Proposition 3.2, lines 483–520): `ztpH_eq_upperIncompleteGamma`,
    `ztpH_eq_ztpHReal`.
  - `\label{LT}` (Proposition 3.3, lines 524–542): `ztpLaplace`, `ztpLaplace_eq`,
    `tendsto_ztpH_atTop`, `tendsto_ztpHReal_mul_atTop`.
  - `\label{prop-exp}` & `\label{exp-int}` (Proposition 3.4, lines 547–632): `ztpSizeBiasedExpH`,
    `ztpSizeBiasedExpH_eq_tsum`, `ztpSizeBiasedExpH_eq_integral`.
  - `\label{lemma-main-1}` (Lemma 3.5, lines 640–738): `ztpSizeBiasedExpH_one`,
    `tendsto_ztpSizeBiasedExpH_nhds_one`, `tendsto_ztpSizeBiasedExpH_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Part 1: Truncated Laplace sum `H(x, x*)` and Proposition 3.2 -/

/-- The truncated Laplace sum `H(x, x*) = ∑_{k=1}^{x* - 1} exp (-x k) P_λ(k)` of the
zero-truncated Poisson distribution. -/
def ztpH (r x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 m, Real.exp (-x * (k : ℝ)) * ztpPmf r k

/-- Unfolding lemma for `ztpH`. -/
theorem ztpH_def (r x : ℝ) (m : ℕ) :
    ztpH r x m = ∑ k ∈ Finset.Ico 1 m, Real.exp (-x * (k : ℝ)) * ztpPmf r k := by rfl

@[simp, grind =]
theorem ztpH_zero (r x : ℝ) : ztpH r x 0 = 0 := by simp [ztpH_def]

@[simp, grind =]
theorem ztpH_one (r x : ℝ) : ztpH r x 1 = 0 := by simp [ztpH_def]

/-- Since `ztpPmf r 0 = 0`, the sum `ztpH r x m` over `Finset.Ico 1 m` coincides with the sum over
`Finset.range m`. -/
theorem ztpH_eq_sum_range (r x : ℝ) (m : ℕ) :
    ztpH r x m = ∑ k ∈ Finset.range m, Real.exp (-x * (k : ℝ)) * ztpPmf r k := by
  cases m with
  | zero => simp
  | succ n => rw [ztpH_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n)]; simp

/-- Real-shape incomplete-gamma representation of `H(x, s)`:
`(exp (-λ) / (1 - exp (-λ))) * (exp (λ * exp (-x)) * Γ(s, λ * exp (-x)) / Γ(s) - 1)`. -/
def ztpHReal (r x s : ℝ) : ℝ :=
  Real.exp (-r) / (1 - Real.exp (-r)) *
    (Real.exp (r * Real.exp (-x)) * Real.upperIncompleteGamma s (r * Real.exp (-x)) /
      Real.Gamma s - 1)

/-- Unfolding lemma for `ztpHReal`. -/
theorem ztpHReal_def (r x s : ℝ) :
    ztpHReal r x s =
      Real.exp (-r) / (1 - Real.exp (-r)) *
        (Real.exp (r * Real.exp (-x)) * Real.upperIncompleteGamma s (r * Real.exp (-x)) /
          Real.Gamma s - 1) := by rfl

/-- For `0 < s`, `ztpHReal r x s` is expressed in terms of `Real.regularizedUpperGamma`. -/
theorem ztpHReal_of_pos_left (r x : ℝ) {s : ℝ} (hs : 0 < s) :
    ztpHReal r x s =
      Real.exp (-r) / (1 - Real.exp (-r)) *
        (Real.exp (r * Real.exp (-x)) *
          Real.regularizedUpperGamma s (r * Real.exp (-x)) - 1) := by
  rw [ztpHReal_def, Real.regularizedUpperGamma_of_pos_left hs, mul_div_assoc]

private lemma hasSum_expSeries (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

/-- **Proposition 3.2**:
For `0 < λ`, `x : ℝ`, and integer `x* = m ≥ 1`,
`H(x, m) = (exp (-λ) / (1 - exp (-λ))) * (exp (λ * exp (-x)) * Γ(m, λ * exp (-x)) / Γ(m) - 1)`. -/
theorem ztpH_eq_upperIncompleteGamma {r : ℝ} (hr : 0 < r) (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ztpH r x m =
      Real.exp (-r) / (1 - Real.exp (-r)) *
        (Real.exp (r * Real.exp (-x)) *
          Real.upperIncompleteGamma (m : ℝ) (r * Real.exp (-x)) / Real.Gamma (m : ℝ) - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let u : ℝ := r * Real.exp (-x)
  have hu : 0 ≤ u := by positivity
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hreg := Real.regularizedUpperGamma_natCast (Nat.succ_ne_zero n) hu
  rw [Real.regularizedUpperGamma_of_pos_left hpos] at hreg
  have hexp_cancel : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiv :
      Real.exp u * Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) u /
          Real.Gamma ((n + 1 : ℕ) : ℝ) - 1 =
        (∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ)) - 1 := by
    rw [mul_div_assoc, hreg, ← mul_assoc, hexp_cancel, one_mul]
  rw [hdiv, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n)]
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    add_sub_cancel_left]
  rw [ztpH_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ztpPmf_of_ne_zero r (Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hk).1)]
  have hpow : u ^ k = r ^ k * Real.exp (-x * (k : ℝ)) := by
    dsimp [u]; rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) (-x)]
  rw [hpow]; ring

/-- For `0 < r` and `1 ≤ m`, `ztpH r x m` agrees with `ztpHReal r x (m : ℝ)`. -/
theorem ztpH_eq_ztpHReal {r : ℝ} (hr : 0 < r) (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ztpH r x m = ztpHReal r x (m : ℝ) :=
  ztpH_eq_upperIncompleteGamma hr x hm

/-! ### Part 2: Laplace transform `ℒ_F` and Proposition 3.3 -/

/-- The Laplace transform `ℒ_F(y) = ∑_{k=1}^∞ exp (-y k) P_λ(k)` of the zero-truncated Poisson
distribution. -/
def ztpLaplace (r y : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-y * ((k + 1 : ℕ) : ℝ)) * ztpPmf r (k + 1)

/-- Unfolding lemma for `ztpLaplace`. -/
theorem ztpLaplace_def (r y : ℝ) :
    ztpLaplace r y = ∑' k : ℕ, Real.exp (-y * ((k + 1 : ℕ) : ℝ)) * ztpPmf r (k + 1) := by rfl

/-- Since `ztpPmf r 0 = 0`, `ztpLaplace r y` equals the full series over `k : ℕ`. -/
theorem ztpLaplace_eq_tsum_nat (r y : ℝ) :
    ztpLaplace r y = ∑' k : ℕ, Real.exp (-y * (k : ℝ)) * ztpPmf r k := by
  rw [ztpLaplace_def]
  let f : ℕ → ℝ := fun k ↦ Real.exp (-y * (k : ℝ)) * ztpPmf r k
  refine Nat.succ_injective.tsum_eq (f := f) fun k hk ↦ ?_
  rcases k with _ | k
  · exact False.elim (hk (by simp [f]))
  · exact ⟨k, rfl⟩

/-- For `0 < r` and `0 ≤ y`, `ztpLaplace r y = ∫ k : ℕ, exp (-y k) ∂ztpMeasure r`. -/
theorem ztpLaplace_eq_integral {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) :
    ztpLaplace r y = ∫ k : ℕ, Real.exp (-y * (k : ℝ)) ∂ztpMeasure r := by
  have hint : Integrable (fun k : ℕ ↦ Real.exp (-y * (k : ℝ))) (ztpMeasure r) := by
    refine (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete
      (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ztpLaplace_eq_tsum_nat, integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, ztpMeasure_real_singleton hr k, mul_comm]

private lemma hasSum_ztpLaplace_term {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x * (k : ℝ)) * ztpPmf r k)
      (Real.exp (-r) / (1 - Real.exp (-r)) * (Real.exp (r * Real.exp (-x)) - 1)) := by
  let u : ℝ := r * Real.exp (-x)
  have h1 : 1 - Real.exp (-r) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)))
  have hexp := (hasSum_nat_add_iff' 1).mpr (hasSum_expSeries u)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
  have hmul := hexp.mul_left (Real.exp (-r) / (1 - Real.exp (-r)))
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.exp_zero, ztpPmf_zero, sub_zero]
  refine hmul.congr_fun fun k ↦ ?_
  have hpow : u ^ (k + 1) = r ^ (k + 1) * Real.exp (-x * ((k + 1 : ℕ) : ℝ)) := by
    dsimp [u]; rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((k + 1 : ℕ) : ℝ) (-x)]
  rw [ztpPmf_of_ne_zero r (by omega : k + 1 ≠ 0), hpow]; field_simp [h1]

/-- **Proposition 3.3**:
For `0 < λ` and `x : ℝ`, `ℒ_F(x) = (exp (-λ) / (1 - exp (-λ))) * (exp (λ * exp (-x)) - 1)`. -/
theorem ztpLaplace_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ztpLaplace r x =
      Real.exp (-r) / (1 - Real.exp (-r)) * (Real.exp (r * Real.exp (-x)) - 1) := by
  rw [ztpLaplace_eq_tsum_nat]; exact (hasSum_ztpLaplace_term hr x).tsum_eq

/-- Discrete limit `lim_{m → ∞} H(x, m) = ℒ_F(x)`. -/
theorem tendsto_ztpH_atTop {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Tendsto (fun m : ℕ ↦ ztpH r x m) atTop (𝓝 (ztpLaplace r x)) := by
  simp_rw [ztpH_eq_sum_range, ztpLaplace_eq hr x]
  exact (hasSum_ztpLaplace_term hr x).tendsto_sum_nat

private lemma lowerIncompleteGamma_le_rpow {s u : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) :
    TauCeti.lowerIncompleteGamma s u ≤ u ^ s := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hu]
  have hmono :
      (∫ t in (0 : ℝ)..u, t ^ (s - 1) * Real.exp (-t)) ≤ ∫ t in (0 : ℝ)..u, t ^ (s - 1) :=
    intervalIntegral.integral_mono_on hu
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 u)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦
      mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
        (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)), sub_add_cancel,
    Real.zero_rpow (by linarith : s ≠ 0), sub_zero] at hmono
  exact hmono.trans (div_le_self (Real.rpow_nonneg hu s) hs)

private lemma rpow_mul_exp_le_gamma {s u : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ u) :
    (u + 1) ^ (s - 1) * Real.exp (-(u + 1)) ≤ Real.Gamma s := by
  have hu1 : 0 < u + 1 := by linarith
  have h1 :
      (u + 1) ^ (s - 1) * Real.exp (-(u + 1)) =
        ∫ t in Ioi (u + 1), (u + 1) ^ (s - 1) * (t ^ ((1 : ℝ) - 1) * Real.exp (-t)) := by
    rw [integral_const_mul, ← Real.upperIncompleteGamma_eq_integral hu1.le,
      Real.upperIncompleteGamma_one_left hu1.le]
  have h2 :
      (∫ t in Ioi (u + 1), (u + 1) ^ (s - 1) * (t ^ ((1 : ℝ) - 1) * Real.exp (-t))) ≤
        Real.upperIncompleteGamma s (u + 1) := by
    rw [Real.upperIncompleteGamma_eq_integral hu1.le]
    refine setIntegral_mono_on
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu1).const_mul ((u + 1) ^ (s - 1)))
      (Real.integrableOn_rpow_mul_exp_neg_Ioi hu1) measurableSet_Ioi fun t ht ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hu1.le (le_of_lt ht) (by linarith)) (Real.exp_nonneg _)
  exact (h1.trans_le h2).trans (Real.upperIncompleteGamma_le_gamma (zero_lt_one.trans_le hs) _)

private lemma tendsto_regularizedGamma_atTop_left {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun s : ℝ ↦ TauCeti.regularizedGamma s u) atTop (𝓝 0) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · exact tendsto_const_nhds.congr fun s ↦
      (TauCeti.regularizedGamma_eq_zero_of_nonpos_right s le_rfl).symm
  · have hu1 : 0 < u + 1 := by linarith
    have hratio_pos : 0 < u / (u + 1) := div_pos hu_pos hu1
    have hlog_neg : Real.log (u / (u + 1)) < 0 :=
      Real.log_neg hratio_pos ((div_lt_one hu1).mpr (by linarith))
    have htend_rpow : Tendsto (fun s : ℝ ↦ (u / (u + 1)) ^ s) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hlog_neg tendsto_id)).congr fun s ↦
          (Real.rpow_def_of_pos hratio_pos s).symm
    have htend_bound :
        Tendsto (fun s : ℝ ↦ (u + 1) * Real.exp (u + 1) * (u / (u + 1)) ^ s) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_rpow.const_mul ((u + 1) * Real.exp (u + 1))
    refine squeeze_zero' (Eventually.of_forall fun s ↦ TauCeti.regularizedGamma_nonneg s u) ?_
      htend_bound
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [TauCeti.regularizedGamma_eq_div]
    calc
      TauCeti.lowerIncompleteGamma s u / Real.Gamma s ≤
          u ^ s / ((u + 1) ^ (s - 1) * Real.exp (-(u + 1))) :=
        div_le_div₀ (Real.rpow_nonneg hu_pos.le s) (lowerIncompleteGamma_le_rpow hs hu_pos.le)
          (by positivity) (rpow_mul_exp_le_gamma hs hu_pos.le)
      _ = (u + 1) * Real.exp (u + 1) * (u / (u + 1)) ^ s := by
        rw [Real.div_rpow hu_pos.le hu1.le, Real.rpow_sub_one hu1.ne', Real.exp_neg]
        field_simp [hu1.ne']

/-- For fixed `0 ≤ u`, `Real.regularizedUpperGamma s u → 1` as `s → ∞`. -/
theorem tendsto_regularizedUpperGamma_atTop_left {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun s : ℝ ↦ Real.regularizedUpperGamma s u) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ ↦ 1 - TauCeti.regularizedGamma s u) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_regularizedGamma_atTop_left hu)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (Real.regularizedUpperGamma_eq_one_sub hs u).symm

/-- Continuous-parameter limit identity from the proof of Proposition 3.3:
for `0 < r`, `x : ℝ`, and `1 ≤ m`, `lim_{ε → ∞} H(x, ε m) = ℒ_F(x)`. -/
theorem tendsto_ztpHReal_mul_atTop {r : ℝ} (hr : 0 < r) (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ ↦ ztpHReal r x (ε * (m : ℝ))) atTop (𝓝 (ztpLaplace r x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hreg :
      Tendsto (fun ε : ℝ ↦ Real.regularizedUpperGamma (ε * (m : ℝ)) (r * Real.exp (-x)))
        atTop (𝓝 1) :=
    (tendsto_regularizedUpperGamma_atTop_left (by positivity)).comp
      (Tendsto.atTop_mul_const hm_pos tendsto_id)
  have hcomb :
      Tendsto
        (fun ε : ℝ ↦ Real.exp (-r) / (1 - Real.exp (-r)) *
          (Real.exp (r * Real.exp (-x)) *
            Real.regularizedUpperGamma (ε * (m : ℝ)) (r * Real.exp (-x)) - 1))
        atTop (𝓝 (ztpLaplace r x)) := by
    rw [ztpLaplace_eq hr x]
    simpa only [mul_one] using
      ((hreg.const_mul (Real.exp (r * Real.exp (-x)))).sub tendsto_const_nhds).const_mul
        (Real.exp (-r) / (1 - Real.exp (-r)))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  exact (ztpHReal_of_pos_left r x (mul_pos hε hm_pos)).symm

/-! ### Part 3: Proposition 3.4 and Equation (12) -/

/-- The size-biased expectation `E[exp (-x X*) H(x, ε X*)]` appearing in `R_ε(F)`. -/
def ztpSizeBiasedExpH (r x ε : ℝ) : ℝ :=
  ∫ k : ℕ, Real.exp (-x * (k : ℝ)) * ztpHReal r x (ε * (k : ℝ)) ∂ztpSizeBiasedMeasure r

/-- Unfolding lemma for `ztpSizeBiasedExpH`. -/
theorem ztpSizeBiasedExpH_def (r x ε : ℝ) :
    ztpSizeBiasedExpH r x ε =
      ∫ k : ℕ, Real.exp (-x * (k : ℝ)) * ztpHReal r x (ε * (k : ℝ)) ∂ztpSizeBiasedMeasure r := by
  rfl

/-- At `ε = 1`, `ztpSizeBiasedExpH r x 1` agrees with the discrete size-biased expectation
`∫ k : ℕ, exp (-x k) * ztpH r x k ∂ztpSizeBiasedMeasure r`. -/
theorem ztpSizeBiasedExpH_one_eq_ztpH {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ztpSizeBiasedExpH r x 1 =
      ∫ k : ℕ, Real.exp (-x * (k : ℝ)) * ztpH r x k ∂ztpSizeBiasedMeasure r := by
  rw [ztpSizeBiasedExpH_def, integral_ztpSizeBiasedMeasure hr.le,
    integral_ztpSizeBiasedMeasure hr.le]
  refine tsum_congr fun m ↦ ?_
  rw [one_mul, ztpH_eq_ztpHReal hr x (Nat.le_add_left 1 m)]

private lemma summable_regularizedUpperGamma_mul_expSeries (f : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    Summable (fun k : ℕ ↦ Real.regularizedUpperGamma (f k) u * (u ^ k / (k.factorial : ℝ))) := by
  refine Summable.of_norm_bounded (hasSum_expSeries u).summable fun k ↦ ?_
  have h1 : 0 ≤ Real.regularizedUpperGamma (f k) u := Real.regularizedUpperGamma_nonneg _ _
  have h3 : 0 ≤ u ^ k / (k.factorial : ℝ) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
  exact mul_le_of_le_one_left h3 (Real.regularizedUpperGamma_le_one _ _)

/-- **Equation (12)** in the proof of Proposition 3.4. -/
theorem ztpSizeBiasedExpH_eq_tsum {r : ℝ} (hr : 0 < r) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ztpSizeBiasedExpH r x ε =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        ((∑' k : ℕ,
            (Real.upperIncompleteGamma (ε * ((k : ℝ) + 1)) (r * Real.exp (-x)) /
              Real.Gamma (ε * ((k : ℝ) + 1))) *
              ((r * Real.exp (-x)) ^ k / (k.factorial : ℝ))) - 1) := by
  let u : ℝ := r * Real.exp (-x)
  have hu : 0 ≤ u := by positivity
  rw [ztpSizeBiasedExpH_def, integral_ztpSizeBiasedMeasure hr.le]
  have hsum1 :
      Summable (fun k : ℕ ↦
        (Real.upperIncompleteGamma (ε * ((k : ℝ) + 1)) u / Real.Gamma (ε * ((k : ℝ) + 1))) *
          (u ^ k / (k.factorial : ℝ))) :=
    (summable_regularizedUpperGamma_mul_expSeries
      (fun k ↦ ε * ((k : ℝ) + 1)) u hu).congr fun k ↦ by
      rw [Real.regularizedUpperGamma_of_pos_left (mul_pos hε (by positivity))]
  have hsum2 : Summable (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) := (hasSum_expSeries u).summable
  let C1 : ℝ := Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (u - x)
  let C2 : ℝ := Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (-x)
  have hC : C2 * Real.exp u = C1 := by
    dsimp [C1, C2]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hterm :
      (fun m : ℕ ↦
        ztpSizeBiasedPmf r (m + 1) *
          (Real.exp (-x * ((m + 1 : ℕ) : ℝ)) * ztpHReal r x (ε * ((m + 1 : ℕ) : ℝ)))) =
      fun m : ℕ ↦
        C1 * ((Real.upperIncompleteGamma (ε * ((m : ℝ) + 1)) u /
            Real.Gamma (ε * ((m : ℝ) + 1))) * (u ^ m / (m.factorial : ℝ))) -
          C2 * (u ^ m / (m.factorial : ℝ)) := by
    ext m
    rw [ztpSizeBiasedPmf_succ, ztpHReal_def, Nat.cast_succ]
    have hexp_r : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_m : Real.exp (-x * ((m : ℝ) + 1)) = Real.exp (-x) * (Real.exp (-x)) ^ m := by
      rw [mul_add, mul_one, Real.exp_add, mul_comm (-x) (m : ℝ), Real.exp_nat_mul, mul_comm]
    have hexp_u : Real.exp (-x) * Real.exp u = Real.exp (u - x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow_u : r ^ m * (Real.exp (-x)) ^ m = u ^ m := (mul_pow r (Real.exp (-x)) m).symm
    dsimp [C1, C2]; rw [hexp_m]
    calc
      Real.exp (-r) * r ^ m / (m.factorial : ℝ) *
          (Real.exp (-x) * Real.exp (-x) ^ m *
            (Real.exp (-r) / (1 - Real.exp (-r)) *
              (Real.exp u * Real.upperIncompleteGamma (ε * ((m : ℝ) + 1)) u /
                Real.Gamma (ε * ((m : ℝ) + 1)) - 1))) =
        (Real.exp (-r) * Real.exp (-r)) / (1 - Real.exp (-r)) *
          ((Real.exp (-x) * Real.exp u) *
            ((Real.upperIncompleteGamma (ε * ((m : ℝ) + 1)) u /
              Real.Gamma (ε * ((m : ℝ) + 1))) *
              ((r ^ m * Real.exp (-x) ^ m) / (m.factorial : ℝ))) -
            Real.exp (-x) * ((r ^ m * Real.exp (-x) ^ m) / (m.factorial : ℝ))) := by ring
      _ = C1 * ((Real.upperIncompleteGamma (ε * ((m : ℝ) + 1)) u /
            Real.Gamma (ε * ((m : ℝ) + 1))) * (u ^ m / (m.factorial : ℝ))) -
          C2 * (u ^ m / (m.factorial : ℝ)) := by
        dsimp [C1, C2]; rw [hexp_r, hexp_u, hpow_u]; ring
  rw [hterm, Summable.tsum_sub (hsum1.mul_left C1) (hsum2.mul_left C2),
    tsum_mul_left, tsum_mul_left, (hasSum_expSeries u).tsum_eq, hC]
  dsimp [C1, u]; ring

/-- Regularized-gamma form of Equation (12), exposed for `TechnicalResults.lean`. -/
theorem ztpSizeBiasedExpH_eq_tsum_regularized {r : ℝ} (hr : 0 < r) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ztpSizeBiasedExpH r x ε =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        ((∑' k : ℕ,
          Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) (r * Real.exp (-x)) *
            ((r * Real.exp (-x)) ^ k / (k.factorial : ℝ))) - 1) := by
  rw [ztpSizeBiasedExpH_eq_tsum hr x hε]
  congr 2; refine tsum_congr fun k ↦ ?_
  rw [Real.regularizedUpperGamma_of_pos_left (mul_pos hε (by positivity))]

private lemma integral_tsum_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hf_meas : ∀ k, AEStronglyMeasurable (f k) μ)
    (hf_int : ∀ k, Integrable (f k) μ) (hf_nn : ∀ k, ∀ᵐ x ∂μ, 0 ≤ f k x)
    (hsum : Summable (fun k ↦ ∫ x, f k x ∂μ)) :
    (∑' k : ℕ, ∫ x, f k x ∂μ) = ∫ x, (∑' k : ℕ, f k x) ∂μ := by
  have hlintegral_ne_top : (∑' k : ℕ, ∫⁻ x, ‖f k x‖ₑ ∂μ) ≠ ⊤ := by
    have hterm (k : ℕ) : (∫⁻ x, ‖f k x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, f k x ∂μ) := by
      have h1 : (∫⁻ x, ‖f k x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (f k x) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf_nn k] with x hx using Real.eNorm_eq_ofReal hx
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hf_int k) (hf_nn k)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg_of_ae (hf_nn k)) hsum]
    exact ENNReal.ofReal_ne_top
  exact (MeasureTheory.integral_tsum hf_meas hlintegral_ne_top).symm

private lemma tsum_upperIncompleteGamma_eq_integral {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    (∑' k : ℕ,
        (Real.upperIncompleteGamma (ε * ((k : ℝ) + 1)) u /
          Real.Gamma (ε * ((k : ℝ) + 1))) * (u ^ k / (k.factorial : ℝ))) =
      ∫ t in Ioi u,
        (∑' k : ℕ,
          (t ^ (ε * ((k : ℝ) + 1) - 1) / Real.Gamma (ε * ((k : ℝ) + 1))) *
            (u ^ k / (k.factorial : ℝ))) * Real.exp (-t) := by
  let μ : Measure ℝ := volume.restrict (Ioi u)
  let s : ℕ → ℝ := fun k ↦ ε * ((k : ℝ) + 1)
  have hs_pos (k : ℕ) : 0 < s k := mul_pos hε (by positivity)
  let f : ℕ → ℝ → ℝ := fun k t ↦
    ((t ^ (s k - 1) / Real.Gamma (s k)) * (u ^ k / (k.factorial : ℝ))) * Real.exp (-t)
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) μ := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact ((((Real.continuousAt_rpow_const t (s k - 1) (Or.inl (hu.trans ht).ne')).div_const _).mul
      continuousAt_const).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hf_nn (k : ℕ) : ∀ᵐ t ∂μ, 0 ≤ f k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [f]
    have ht0 : 0 ≤ t := (hu.trans ht).le
    have hG : 0 < Real.Gamma (s k) := Real.Gamma_pos_of_pos (hs_pos k)
    positivity
  have hf_int_eq (k : ℕ) :
      ∫ t, f k t ∂μ =
        (Real.upperIncompleteGamma (s k) u / Real.Gamma (s k)) * (u ^ k / (k.factorial : ℝ)) := by
    have hrew :
        (∫ t, f k t ∂μ) = (u ^ k / (k.factorial : ℝ) / Real.Gamma (s k)) *
          ∫ t in Ioi u, t ^ (s k - 1) * Real.exp (-t) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [f]; ring
    rw [hrew, ← Real.upperIncompleteGamma_eq_integral hu.le]; ring
  have hf_int (k : ℕ) : Integrable (f k) μ :=
    IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi hu).const_mul
        (u ^ k / (k.factorial : ℝ) / Real.Gamma (s k)))
      (fun t _ ↦ by dsimp [f]; ring) measurableSet_Ioi
  have hsum_real : Summable (fun k : ℕ ↦ ∫ t, f k t ∂μ) := by
    simp_rw [hf_int_eq]
    refine (summable_regularizedUpperGamma_mul_expSeries s u hu.le).congr fun k ↦ ?_
    rw [Real.regularizedUpperGamma_of_pos_left (hs_pos k)]
  rw [← tsum_congr hf_int_eq, integral_tsum_of_nonneg hf_meas hf_int hf_nn hsum_real]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp [f, s]; rw [tsum_mul_right]

/-- **Proposition 3.4**:
For `0 < λ`, `x : ℝ`, and `0 < ε`, `E[exp (-x X*) H(x, ε X*)]` equals the tail incomplete-gamma
integral representation over `(λ exp (-x), ∞)`. -/
theorem ztpSizeBiasedExpH_eq_integral {r : ℝ} (hr : 0 < r) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ztpSizeBiasedExpH r x ε =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        ((∫ t in Ioi (r * Real.exp (-x)),
            (∑' k : ℕ,
              (t ^ (ε * ((k : ℝ) + 1) - 1) / Real.Gamma (ε * ((k : ℝ) + 1))) *
                ((r * Real.exp (-x)) ^ k / (k.factorial : ℝ))) * Real.exp (-t)) - 1) := by
  rw [ztpSizeBiasedExpH_eq_tsum hr x hε,
    tsum_upperIncompleteGamma_eq_integral (by positivity : 0 < r * Real.exp (-x)) hε]

/-! ### Part 4: Lemma 3.5 via canonical `ProbabilityTheory.marcumQ` -/

private lemma tsum_upperIncompleteGamma_one_eq_marcumQ {u : ℝ} (hu : 0 ≤ u) :
    (∑' k : ℕ,
        (Real.upperIncompleteGamma ((k : ℝ) + 1) u / Real.Gamma ((k : ℝ) + 1)) *
          (u ^ k / (k.factorial : ℝ))) =
      Real.exp u * ProbabilityTheory.marcumQ 1 (√(2 * u)) (√(2 * u)) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hlhs :
        (∑' k : ℕ,
          (Real.upperIncompleteGamma ((k : ℝ) + 1) 0 / Real.Gamma ((k : ℝ) + 1)) *
            ((0 : ℝ) ^ k / (k.factorial : ℝ))) = 1 := by
      have hcongr :
          (fun k : ℕ ↦
            (Real.upperIncompleteGamma ((k : ℝ) + 1) 0 / Real.Gamma ((k : ℝ) + 1)) *
              ((0 : ℝ) ^ k / (k.factorial : ℝ))) =
          fun k : ℕ ↦ (0 : ℝ) ^ k / (k.factorial : ℝ) := by
        ext k
        have hk : 0 < (k : ℝ) + 1 := by positivity
        rw [Real.upperIncompleteGamma_zero_right hk,
          div_self (Real.Gamma_pos_of_pos hk).ne', one_mul]
      rw [hcongr, (hasSum_expSeries 0).tsum_eq, Real.exp_zero]
    have hrhs := ProbabilityTheory.exp_mul_marcumQ_one_sqrt_eq_integral (u := 0) le_rfl
    have hint :
        (∫ t in Ioi (0 : ℝ), Real.besselI 0 (2 * √(0 * t)) * Real.exp (-t)) = 1 := by
      have h1 :
          (∫ t in Ioi (0 : ℝ), Real.besselI 0 (2 * √(0 * t)) * Real.exp (-t)) =
            ∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Real.besselI_zero]
      rw [h1, ← Real.upperIncompleteGamma_eq_integral le_rfl,
        Real.upperIncompleteGamma_one_left le_rfl, neg_zero, Real.exp_zero]
    rw [hlhs, hrhs, hint]
  · have h1 := tsum_upperIncompleteGamma_eq_integral hu_pos zero_lt_one
    simp only [one_mul, add_sub_cancel_right] at h1
    rw [h1, ProbabilityTheory.exp_mul_marcumQ_one_sqrt_eq_integral hu_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := hu_pos.trans ht
    have hb := (Real.hasSum_besselI_natCast 0 (2 * √(u * t))).mul_right (Real.exp (-t))
    rw [Nat.cast_zero] at hb; rw [← tsum_mul_right]
    refine (hb.congr_fun fun k ↦ ?_).tsum_eq
    rw [Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
    have harg : (2 * √(u * t) / 2) ^ (2 * k + 0) = t ^ k * u ^ k := by
      rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero, pow_mul,
        Real.sq_sqrt (mul_nonneg hu_pos.le ht_pos.le), mul_pow, mul_comm]
    rw [harg, add_zero]; ring

/-- Exact evaluation of `ztpSizeBiasedExpH r x 1` at `ε = 1` in terms of canonical
`ProbabilityTheory.marcumQ 1` (**Lemma 3.5, Item 1**). -/
theorem ztpSizeBiasedExpH_one {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ztpSizeBiasedExpH r x 1 =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) *
          ProbabilityTheory.marcumQ 1 (√(2 * r * Real.exp (-x))) (√(2 * r * Real.exp (-x))) -
          1) := by
  rw [ztpSizeBiasedExpH_eq_tsum hr x zero_lt_one]; simp only [one_mul]
  rw [tsum_upperIncompleteGamma_one_eq_marcumQ (by positivity : 0 ≤ r * Real.exp (-x)),
    mul_assoc 2 r (Real.exp (-x))]

private lemma continuousAt_upperIncompleteGamma_left (s₀ : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun s : ℝ ↦ Real.upperIncompleteGamma s u) s₀ := by
  let μ : Measure ℝ := volume.restrict (Ioi u)
  let F : ℝ → ℝ → ℝ := fun s t ↦ t ^ (s - 1) * Real.exp (-t)
  let bound : ℝ → ℝ := fun t ↦ (u ^ (s₀ - 2) + 1) * Real.exp (-t) + t ^ s₀ * Real.exp (-t)
  have h1 : ContinuousAt (fun s : ℝ ↦ ∫ t, F s t ∂μ) s₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := bound)
      (Eventually.of_forall fun s ↦ ?_) ?_ ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact ((Real.continuousAt_rpow_const t (s - 1) (Or.inl (hu.trans ht).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    · filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hu.trans ht
      dsimp [F, bound]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_nonneg _)),
        ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rcases le_or_gt 1 t with ht1 | ht1
      · linarith [Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hs.2] : s - 1 ≤ s₀),
          show 0 ≤ u ^ (s₀ - 2) + 1 by positivity]
      · rcases le_or_gt 0 (s - 1) with hs1 | hs1
        · linarith [Real.rpow_le_one ht_pos.le ht1.le hs1, Real.rpow_nonneg hu.le (s₀ - 2),
            Real.rpow_nonneg ht_pos.le s₀]
        · linarith [Real.rpow_le_rpow_of_nonpos hu ht.le hs1.le,
            Real.rpow_le_rpow_of_exponent_ge hu (ht.trans ht1).le
              (by linarith [hs.1] : s₀ - 2 ≤ s - 1),
            Real.rpow_nonneg ht_pos.le s₀]
    · refine IntegrableOn.congr_fun
        (((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hu).const_mul
          (u ^ (s₀ - 2) + 1)).add
            (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s₀ + 1) hu))
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp [bound]; rw [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp [F]
      exact ((Real.continuousAt_const_rpow (hu.trans ht).ne').comp
        (continuous_id.sub continuous_const).continuousAt).mul continuousAt_const
  simpa only [Real.upperIncompleteGamma_eq_integral hu.le] using h1

private lemma continuousAt_regularizedUpperGamma_left {s₀ u : ℝ} (hs₀ : 0 < s₀) (hu : 0 < u) :
    ContinuousAt (fun s : ℝ ↦ Real.regularizedUpperGamma s u) s₀ := by
  have h1 : ContinuousAt (fun s : ℝ ↦ Real.upperIncompleteGamma s u / Real.Gamma s) s₀ :=
    (continuousAt_upperIncompleteGamma_left s₀ hu).div
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      (Real.Gamma_pos_of_pos hs₀).ne'
  refine h1.congr ?_
  filter_upwards [eventually_gt_nhds hs₀] with s hs
  exact (Real.regularizedUpperGamma_of_pos_left hs u).symm

/-- **Lemma 3.5, Item 1**. -/
theorem tendsto_ztpSizeBiasedExpH_nhds_one {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ztpSizeBiasedExpH r x ε) (𝓝 1)
      (𝓝 (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) *
          ProbabilityTheory.marcumQ 1 (√(2 * r * Real.exp (-x))) (√(2 * r * Real.exp (-x))) -
          1))) := by
  rw [← ztpSizeBiasedExpH_one hr x]
  let u : ℝ := r * Real.exp (-x)
  have hu : 0 < u := by positivity
  have htsum_tendsto :
      Tendsto
        (fun ε : ℝ ↦ ∑' k : ℕ,
          Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u * (u ^ k / (k.factorial : ℝ)))
        (𝓝 1)
        (𝓝 (∑' k : ℕ,
          Real.regularizedUpperGamma (1 * ((k : ℝ) + 1)) u * (u ^ k / (k.factorial : ℝ)))) := by
    refine tendsto_tsum_of_dominated_convergence (hasSum_expSeries u).summable (fun k ↦ ?_) ?_
    · have hpos : 0 < (1 : ℝ) * ((k : ℝ) + 1) := by positivity
      have h1 : Tendsto (fun ε : ℝ ↦ ε * ((k : ℝ) + 1)) (𝓝 1) (𝓝 (1 * ((k : ℝ) + 1))) :=
        (continuous_id.mul continuous_const).tendsto 1
      exact ((continuousAt_regularizedUpperGamma_left hpos hu).tendsto.comp h1).mul_const _
    · refine Eventually.of_forall fun ε k ↦ ?_
      have h1 : 0 ≤ Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u :=
        Real.regularizedUpperGamma_nonneg _ _
      have h3 : 0 ≤ u ^ k / (k.factorial : ℝ) := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
      exact mul_le_of_le_one_left h3 (Real.regularizedUpperGamma_le_one _ _)
  have hcomb :
      Tendsto
        (fun ε : ℝ ↦ Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (u - x) *
          ((∑' k : ℕ,
            Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u * (u ^ k / (k.factorial : ℝ))) - 1))
        (𝓝 1) (𝓝 (ztpSizeBiasedExpH r x 1)) := by
    rw [ztpSizeBiasedExpH_eq_tsum_regularized hr x zero_lt_one]
    exact (htsum_tendsto.sub tendsto_const_nhds).const_mul _
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_nhds zero_lt_one] with ε hε
  exact (ztpSizeBiasedExpH_eq_tsum_regularized hr x hε).symm

/-- **Lemma 3.5, Item 2**. -/
theorem tendsto_ztpSizeBiasedExpH_atTop {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ztpSizeBiasedExpH r x ε) atTop
      (𝓝 (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) - 1))) := by
  let u : ℝ := r * Real.exp (-x)
  have hu : 0 ≤ u := by positivity
  have htsum_tendsto :
      Tendsto
        (fun ε : ℝ ↦ ∑' k : ℕ,
          Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u * (u ^ k / (k.factorial : ℝ)))
        atTop (𝓝 (Real.exp u)) := by
    rw [← (hasSum_expSeries u).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (hasSum_expSeries u).summable (fun k ↦ ?_) ?_
    · have hk : 0 < (k : ℝ) + 1 := by positivity
      have h1 : Tendsto (fun ε : ℝ ↦ Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u)
          atTop (𝓝 1) :=
        (tendsto_regularizedUpperGamma_atTop_left hu).comp
          (Tendsto.atTop_mul_const hk tendsto_id)
      simpa only [one_mul] using h1.mul_const (u ^ k / (k.factorial : ℝ))
    · refine Eventually.of_forall fun ε k ↦ ?_
      have h1 : 0 ≤ Real.regularizedUpperGamma (ε * ((k : ℝ) + 1)) u :=
        Real.regularizedUpperGamma_nonneg _ _
      have h3 : 0 ≤ u ^ k / (k.factorial : ℝ) := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
      exact mul_le_of_le_one_left h3 (Real.regularizedUpperGamma_le_one _ _)
  refine ((htsum_tendsto.sub tendsto_const_nhds).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  exact (ztpSizeBiasedExpH_eq_tsum_regularized hr x hε).symm

/-- The `ε → ∞` limit of `E[exp (-x X*) H(x, ε X*)]` also factors as `E[exp (-x X*)] * ℒ_F(x)`. -/
theorem ztpSizeBiasedExpH_limit_atTop_eq_mul_laplace {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫ k : ℕ, Real.exp (-x * (k : ℝ)) ∂ztpSizeBiasedMeasure r) * ztpLaplace r x =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (r * Real.exp (-x) - x) *
        (Real.exp (r * Real.exp (-x)) - 1) := by
  rw [integral_ztpSizeBiasedMeasure hr.le, ztpLaplace_eq hr x]
  let u : ℝ := r * Real.exp (-x)
  have hexp := (hasSum_expSeries u).mul_left (Real.exp (-r - x))
  have hcongr :
      HasSum (fun m : ℕ ↦ ztpSizeBiasedPmf r (m + 1) * Real.exp (-x * ((m + 1 : ℕ) : ℝ)))
        (Real.exp (-r - x) * Real.exp u) := by
    refine hexp.congr_fun fun m ↦ ?_
    have h1 : Real.exp (-x * ((m : ℝ) + 1)) = Real.exp (-x) * (Real.exp (-x)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-r - x) = Real.exp (-r) * Real.exp (-x) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have h3 : u ^ m = r ^ m * (Real.exp (-x)) ^ m := mul_pow r (Real.exp (-x)) m
    rw [ztpSizeBiasedPmf_succ, Nat.cast_succ, h1, h2, h3]; ring
  rw [hcongr.tsum_eq]
  have hcomb :
      Real.exp (-r - x) * Real.exp u * Real.exp (-r) = Real.exp (-2 * r) * Real.exp (u - x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-r - x) * Real.exp u * (Real.exp (-r) / (1 - Real.exp (-r)) * (Real.exp u - 1)) =
      (Real.exp (-r - x) * Real.exp u * Real.exp (-r)) / (1 - Real.exp (-r)) *
        (Real.exp u - 1) := by ring
    _ = Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.exp (u - x) * (Real.exp u - 1) := by
      rw [hcomb]; ring

end Papers.arxiv_2504_04518

end
