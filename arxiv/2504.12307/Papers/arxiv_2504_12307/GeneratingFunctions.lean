module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2504_12307.QuantileMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Moment, Characteristic, and Cumulant Generating Functions of `PGDUS-IW`

Formalization of the MGF, CF, and CGF of `PGDUS-IW(λ, θ, γ)` under standard Lean axioms: MGF
divergence for `s > 0` and existence/`N`-th order Taylor expansion on `s ≤ 0` (`(N : ℝ) < λ`),
`L^n` moments and `C^n` Peano Taylor expansion of the CF at `0`, CGF domain and first-order
asymptotics for `1 < λ`, and counterexamples to literal source formulas.

## Main declarations

* `ae_pos_pgdusIWMeasure`, `not_integrable_exp_mul_pgdusIWMeasure_of_pos`,
  `mgf_pgdusIWMeasure_of_pos`, `integrable_exp_mul_pgdusIWMeasure_of_nonpos`,
  `mgf_pgdusIWMeasure_pos_of_nonpos`, `mgf_pgdusIWMeasure_zero`,
  `mgf_pgdusIWMeasure_le_one_of_nonpos`, `mgf_pgdusIWMeasure_eq_integral_pdf`: MGF domain,
  divergence on `s > 0`, and density integral.
* `pgdusIWMGFTaylorPoly`, `pgdusIWMGFTaylorPoly_nat`, `pgdusIWMGF_taylor_isLittleO`: `N`-th order
  Taylor polynomial and `o(s^N)` MGF expansion as `s → 0⁻` for `(N : ℝ) < lam`.
* `charFun_pgdusIWMeasure_zero`, `norm_charFun_pgdusIWMeasure_le_one`,
  `continuous_charFun_pgdusIWMeasure`, `charFun_pgdusIWMeasure_eq_integral_pdf`,
  `memLp_id_pgdusIWMeasure_of_lt`, `not_memLp_id_pgdusIWMeasure_of_le`,
  `contDiff_charFun_pgdusIWMeasure`, `pgdusIWCFTaylorPoly`,
  `taylorWithinEval_charFun_pgdusIWMeasure_zero`, `pgdusIWCF_taylor_isLittleO`: `L^n` moments,
  `C^n` smoothness, and Peano Taylor expansion of the CF at `0`.
* `cgf_pgdusIWMeasure_zero`, `cgf_pgdusIWMeasure_of_pos`, `exp_cgf_pgdusIWMeasure_of_nonpos`,
  `cgf_pgdusIWMeasure_nonpos_of_nonpos`, `tendsto_cgf_pgdusIWMeasure_nhdsWithin_zero`,
  `cgf_pgdusIWMeasure_isLittleO_of_one_lt`: CGF properties and first-order expansion (`1 < lam`).
* `pgdusIWMGFPaperTrunc`, `pgdusIWCFPaperTrunc`, `pgdusIWCGFBracketPaperTrunc`,
  `pgdusIWCGFPaperTrunc`, `pgdusIWCGFPaperSignFixedTrunc`, and counterexample theorems.

## Source correspondence & errata

`main.tex:241-256` (`arXiv:2504.12307v1`):
* MGF (`main.tex:244`) and CF (`main.tex:249`): `(-1)^{k-1}` flips sign (`-1 ≠ 1` at `s = 0`,
  `γ = 1`), `k ≤ γ - 1` requires integer `γ ≥ 1`, `{n : ℕ | (n : ℝ) < λ}` is finite, and the MGF
  diverges for `s > 0`.
* CGF (`main.tex:255`): additionally writes `(m + 1)^{-n/λ} + 1` instead of `(m + 1)^{-n/λ + 1}`,
  giving negative log argument `-(e/2) < 0` at `s = 0` and `log(e / (2(e - 1))) < 0 ≠ 0` even
  after fixing `(-1)^k`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology Nat

namespace Papers.arxiv_2504_12307

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

private lemma tsum_inv_fact_eq_exp_one : (∑' m : ℕ, (m.factorial : ℝ)⁻¹) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; simp [one_div]

private lemma tsum_neg_inv_fact_mul_add_one :
    (∑' m : ℕ, -((m.factorial : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹)) = -(Real.exp 1 - 1) := by
  have hexp_sum : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n.factorial : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simpa only [one_pow] using (Real.summable_pow_div_factorial (1 : ℝ)).hasSum
  have hshift := by simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp_sum
  have heq : (fun m : ℕ ↦ -((m.factorial : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹)) =
      fun m : ℕ ↦ -((m + 1).factorial : ℝ)⁻¹ := by
    ext m; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm, mul_inv]
  rw [heq, tsum_neg, hshift.tsum_eq]

private lemma pgdusIWMomentSeries_zero_eq_one {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    pgdusIWMomentSeries lam θ γ 0 = 1 := by
  have h0 := integral_pow_pgdusIWMeasure hlam hθ hγ (Nat.cast_zero (R := ℝ) ▸ hlam)
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  simp only [Nat.cast_zero, pow_zero, integral_const, smul_eq_mul, mul_one, probReal_univ] at h0
  exact h0.symm

private lemma log_exp_div_two_exp_sub_one_neg :
    Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) < 0 := by
  have hpos : 0 < Real.exp 1 / (2 * (Real.exp 1 - 1)) := by
    have := exp_one_sub_one_pos; positivity
  have hlt1 : Real.exp 1 / (2 * (Real.exp 1 - 1)) < 1 := by
    have := exp_one_sub_one_pos
    rw [div_lt_one (by positivity)]; linarith [Real.exp_one_gt_two]
  exact Real.log_neg hpos hlt1

/-! ### Support and Moment Generating Function (MGF) -/

/-- For positive parameters, `pgdusIWMeasure lam θ γ` is supported almost everywhere on
`(0, ∞)`. -/
theorem ae_pos_pgdusIWMeasure {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    ∀ᵐ t ∂(pgdusIWMeasure lam θ γ), 0 < t := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  have hzero : pgdusIWMeasure lam θ γ (Iic 0) = 0 := by
    have hreal : (pgdusIWMeasure lam θ γ).real (Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ 0, pgdusIWCDF_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  rw [← compl_Ioi] at hzero
  exact ae_iff.mpr hzero

/-- For positive parameters and `s > 0`, `t ↦ Real.exp (s * t)` is not integrable with respect to
`pgdusIWMeasure lam θ γ`. -/
theorem not_integrable_exp_mul_pgdusIWMeasure_of_pos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : 0 < s) :
    ¬ Integrable (fun t : ℝ ↦ Real.exp (s * t)) (pgdusIWMeasure lam θ γ) := by
  intro hint
  let n : ℕ := ⌈lam⌉₊
  have hc_pos : 0 < s ^ n / (n ! : ℝ) := div_pos (pow_pos hs n) (Nat.cast_pos.mpr n.factorial_pos)
  have hpow_int : Integrable (fun t : ℝ ↦ (s ^ n / (n ! : ℝ)) * t ^ n)
      (pgdusIWMeasure lam θ γ) := by
    refine hint.mono' (by fun_prop) ?_
    filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
    have hst_nn : 0 ≤ s * t := mul_nonneg hs.le ht.le
    have hterm : (s * t) ^ n / (n ! : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), (s * t) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hst_nn i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr n.lt_succ_self)
    rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (pow_nonneg ht.le n))]
    calc (s ^ n / (n ! : ℝ)) * t ^ n = (s * t) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring
      _ ≤ Real.exp (s * t) := hterm.trans (Real.sum_le_exp_of_nonneg hst_nn (n + 1))
  have ht_int : Integrable (fun t : ℝ ↦ t ^ n) (pgdusIWMeasure lam θ γ) :=
    (hpow_int.const_mul (s ^ n / (n ! : ℝ))⁻¹).congr (ae_of_all _ fun t ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
  exact not_le_of_gt
    ((integrable_pow_pgdusIWMeasure_iff hlam hθ hγ n).mp ht_int) (Nat.le_ceil lam)

/-- For positive parameters and `s > 0`, `mgf id (pgdusIWMeasure lam θ γ) s = 0` by `mgf_undef`.
-/
theorem mgf_pgdusIWMeasure_of_pos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : 0 < s) :
    mgf id (pgdusIWMeasure lam θ γ) s = 0 :=
  mgf_undef (not_integrable_exp_mul_pgdusIWMeasure_of_pos hlam hθ hγ hs)

/-- For positive parameters and `s ≤ 0`, `t ↦ Real.exp (s * t)` is integrable with respect to
`pgdusIWMeasure lam θ γ`. -/
theorem integrable_exp_mul_pgdusIWMeasure_of_nonpos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s ≤ 0) :
    Integrable (fun t : ℝ ↦ Real.exp (s * t)) (pgdusIWMeasure lam θ γ) := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos (s * t)).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg hs ht.le

/-- For positive parameters and `s ≤ 0`, `mgf id (pgdusIWMeasure lam θ γ) s` is strictly positive.
-/
theorem mgf_pgdusIWMeasure_pos_of_nonpos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s ≤ 0) :
    0 < mgf id (pgdusIWMeasure lam θ γ) s := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact mgf_pos (integrable_exp_mul_pgdusIWMeasure_of_nonpos hlam hθ hγ hs)

/-- At `s = 0`, `mgf id (pgdusIWMeasure lam θ γ) 0 = 1`. -/
theorem mgf_pgdusIWMeasure_zero {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    mgf id (pgdusIWMeasure lam θ γ) 0 = 1 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact mgf_zero

/-- For positive parameters and `s ≤ 0`, `mgf id (pgdusIWMeasure lam θ γ) s ≤ 1`. -/
theorem mgf_pgdusIWMeasure_le_one_of_nonpos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s ≤ 0) :
    mgf id (pgdusIWMeasure lam θ γ) s ≤ 1 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [mgf]
  calc ∫ t, Real.exp (s * id t) ∂(pgdusIWMeasure lam θ γ)
      ≤ ∫ _, (1 : ℝ) ∂(pgdusIWMeasure lam θ γ) := by
        refine integral_mono_ae (integrable_exp_mul_pgdusIWMeasure_of_nonpos hlam hθ hγ hs)
          (integrable_const (1 : ℝ)) ?_
        filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs ht.le)
    _ = 1 := by simp only [integral_const, smul_eq_mul, mul_one, probReal_univ]

/-- Lebesgue density integral representation of `mgf id (pgdusIWMeasure lam θ γ) s`. -/
theorem mgf_pgdusIWMeasure_eq_integral_pdf {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (s : ℝ) :
    mgf id (pgdusIWMeasure lam θ γ) s =
      ∫ t : ℝ, Real.exp (s * t) * pgdusIWPDFReal lam θ γ t := by
  rw [mgf, pgdusIWMeasure_eq_withDensity hlam hθ hγ,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm, id_eq]

/-- `N`-th order Taylor polynomial of the MGF of `PGDUS-IW(λ, θ, γ)` at `0`. -/
def pgdusIWMGFTaylorPoly (lam θ γ : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (s ^ n / (n.factorial : ℝ)) * pgdusIWMomentSeries lam θ γ n

/-- Function-level unfolding of `pgdusIWMGFTaylorPoly`. -/
theorem pgdusIWMGFTaylorPoly_def (lam θ γ : ℝ) (N : ℕ) :
    pgdusIWMGFTaylorPoly lam θ γ N = fun s ↦
      ∑ n ∈ Finset.range (N + 1),
        (s ^ n / (n.factorial : ℝ)) * pgdusIWMomentSeries lam θ γ n := by
  unfold pgdusIWMGFTaylorPoly; rfl

/-- Pointwise evaluation of `pgdusIWMGFTaylorPoly`. -/
@[simp] theorem pgdusIWMGFTaylorPoly_apply (lam θ γ : ℝ) (N : ℕ) (s : ℝ) :
    pgdusIWMGFTaylorPoly lam θ γ N s =
      ∑ n ∈ Finset.range (N + 1),
        (s ^ n / (n.factorial : ℝ)) * pgdusIWMomentSeries lam θ γ n := by
  unfold pgdusIWMGFTaylorPoly; rfl

/-- Finite-`k`-sum form of `pgdusIWMGFTaylorPoly` when `γ = (m : ℝ)` with `m ≥ 1`. -/
theorem pgdusIWMGFTaylorPoly_nat {lam θ : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m)
    {N : ℕ} (hN : (N : ℝ) < lam) (s : ℝ) :
    pgdusIWMGFTaylorPoly lam θ (m : ℝ) N s =
      ((m : ℝ) / (Real.exp 1 - 1) ^ m) *
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m, ∑' j : ℕ,
          (-1 : ℝ) ^ k * (((m - 1).choose k : ℕ) : ℝ) *
            (((m : ℝ) - (k : ℝ)) ^ j * s ^ n * θ ^ n / ((j.factorial : ℝ) * (n.factorial : ℝ))) *
            (Real.Gamma (1 - (n : ℝ) / lam) / ((j : ℝ) + 1) ^ (1 - (n : ℝ) / lam)) := by
  rw [pgdusIWMGFTaylorPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : (n : ℝ) < lam :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_lt hN
  have hchoose (k : ℕ) : Ring.choose ((m : ℝ) - 1) k = (((m - 1).choose k : ℕ) : ℝ) := by
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
      Ring.choose_natCast]
  rw [pgdusIWMomentSeries_apply]; simp only [Real.rpow_natCast]
  rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
    have hk' : m - 1 < k := by have := Finset.mem_range.not.mp hk; omega
    simp [pgdusIWMomentTerm_apply, hchoose k, Nat.choose_eq_zero_of_lt hk']]
  rw [show (s ^ n / (n.factorial : ℝ)) * (((m : ℝ) * θ ^ n / (Real.exp 1 - 1) ^ m) *
      ∑ k ∈ Finset.range m, ∑' j : ℕ, pgdusIWMomentTerm lam θ (m : ℝ) n k j) =
      ((m : ℝ) / (Real.exp 1 - 1) ^ m) * ((s ^ n * θ ^ n / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range m, ∑' j : ℕ, pgdusIWMomentTerm lam θ (m : ℝ) n k j) by ring]
  refine congrArg (((m : ℝ) / (Real.exp 1 - 1) ^ m) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (summable_pgdusIWMomentTerm (θ := θ) (γ := (m : ℝ)) hlam hn_lt k).tsum_mul_left]
  refine tsum_congr fun j ↦ ?_; rw [pgdusIWMomentTerm_apply, hchoose k]; ring

private lemma hasDerivAt_exp_sub_sum_range_succ (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Real.exp u - ∑ n ∈ Finset.range (N + 2), u ^ n / (n.factorial : ℝ))
      (Real.exp t - ∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)) t := by
  have hsum_eq (u : ℝ) : ∑ n ∈ Finset.range (N + 2), u ^ n / (n.factorial : ℝ) =
      (∑ k ∈ Finset.range (N + 1), u ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1 := by
    rw [Finset.sum_range_succ']; simp
  have hpoly : HasDerivAt
      (fun u : ℝ ↦ (∑ k ∈ Finset.range (N + 1), u ^ (k + 1) / ((k + 1).factorial : ℝ)) + 1)
      (∑ k ∈ Finset.range (N + 1), t ^ k / (k.factorial : ℝ)) t := by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ))
          (t ^ k / (k.factorial : ℝ)) t := fun k _ ↦ by
      refine ((hasDerivAt_pow (k + 1) t).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [(Nat.cast_add_one_pos k).ne']
    simpa only [Finset.sum_fn] using (HasDerivAt.fun_sum hterm).add_const (1 : ℝ)
  simp_rw [hsum_eq]; exact (Real.hasDerivAt_exp t).sub hpoly

private lemma norm_exp_sub_sum_range_succ_le (N : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ‖Real.exp x - ∑ n ∈ Finset.range (N + 1), x ^ n / (n.factorial : ℝ)‖ ≤
      |x| ^ N / (N.factorial : ℝ) := by
  induction N generalizing x with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)), neg_sub]
    linarith [Real.exp_pos x]
  | succ N ih =>
    let R : ℝ → ℝ := fun u ↦ Real.exp u - ∑ n ∈ Finset.range (N + 2), u ^ n / (n.factorial : ℝ)
    let r : ℝ → ℝ := fun u ↦ Real.exp u - ∑ n ∈ Finset.range (N + 1), u ^ n / (n.factorial : ℝ)
    have hint_R : ∫ t in x..0, r t = R 0 - R x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_exp_sub_sum_range_succ N t)
        ((by fun_prop : Continuous r).intervalIntegrable x 0)
    have hR0 : R 0 = 0 := by
      dsimp only [R]; rw [Finset.sum_range_succ']; simp [Real.exp_zero]
    rw [hR0, zero_sub] at hint_R
    have hanti : ∀ t ∈ uIcc x 0,
        HasDerivAt (fun u : ℝ ↦ -((-u) ^ (N + 1) / ((N + 1).factorial : ℝ)))
          ((-t) ^ N / (N.factorial : ℝ)) t := fun t _ ↦ by
      have hneg : HasDerivAt (fun u : ℝ ↦ (-u) ^ (N + 1))
          (((N + 1 : ℕ) : ℝ) * (-t) ^ N * (-1)) t := by
        simpa using ((hasDerivAt_id t).neg.fun_pow (N + 1))
      refine (hneg.div_const _).neg.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(Nat.cast_add_one_pos N).ne']
    have hcont_maj : Continuous fun t : ℝ ↦ (-t) ^ N / (N.factorial : ℝ) := by fun_prop
    have hint_maj := intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      (hcont_maj.intervalIntegrable x 0)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hx
      (ae_of_all _ fun t ht ↦ by simpa only [abs_of_nonpos ht.2] using ih ht.2)
      (hcont_maj.intervalIntegrable x 0)
    rw [hint_maj] at hnorm; simp only [neg_zero] at hnorm
    calc ‖R x‖ = ‖∫ t in x..0, r t‖ := by rw [show R x = -∫ t in x..0, r t by linarith, norm_neg]
      _ ≤ (-(0 ^ (N + 1) / ((N + 1).factorial : ℝ))) -
            (-((-x) ^ (N + 1) / ((N + 1).factorial : ℝ))) := hnorm
      _ = |x| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
          rw [zero_pow (Nat.succ_ne_zero N), zero_div, neg_zero, zero_sub, neg_neg,
            abs_of_nonpos hx]

/-- Exact `N`-th order Taylor expansion of `mgf id (pgdusIWMeasure lam θ γ)` as `s → 0⁻` when
`(N : ℝ) < lam`. -/
theorem pgdusIWMGF_taylor_isLittleO {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {N : ℕ} (hN : (N : ℝ) < lam) :
    (fun s ↦ mgf id (pgdusIWMeasure lam θ γ) s - pgdusIWMGFTaylorPoly lam θ γ N s) =o[𝓝[≤] 0]
      (fun s ↦ s ^ N) := by
  let μ := pgdusIWMeasure lam θ γ
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Real.exp (s * t) - ∑ n ∈ Finset.range (N + 1), (s * t) ^ n / (n.factorial : ℝ)) / s ^ N
  have hF_meas : ∀ᶠ s in 𝓝[≤] (0 : ℝ), AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s ↦ (by fun_prop : Measurable (F s)).aestronglyMeasurable
  have hF_bound : ∀ᶠ s in 𝓝[≤] (0 : ℝ), ∀ᵐ t ∂μ, ‖F s t‖ ≤ t ^ N / (N.factorial : ℝ) := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : s ≤ 0) ↦ ?_)
    filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
    rcases eq_or_lt_of_le hs with rfl | hs_lt
    · have hzero : F 0 t = 0 := by dsimp only [F]; cases N <;> simp
      rw [hzero, norm_zero]; exact div_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg _)
    · have hrem :=
        norm_exp_sub_sum_range_succ_le N (mul_nonpos_of_nonpos_of_nonneg hs_lt.le ht.le)
      have hsn_pos : 0 < |s| ^ N := pow_pos (abs_pos.mpr hs_lt.ne) N
      rw [norm_div, Real.norm_eq_abs (s ^ N), abs_pow, div_le_iff₀ hsn_pos]
      calc ‖Real.exp (s * t) - ∑ n ∈ Finset.range (N + 1), (s * t) ^ n / (n.factorial : ℝ)‖
          ≤ |s * t| ^ N / (N.factorial : ℝ) := hrem
        _ = (t ^ N / (N.factorial : ℝ)) * |s| ^ N := by
            rw [abs_mul, abs_of_pos ht, mul_pow]; ring
  have hbound_int : Integrable (fun t : ℝ ↦ t ^ N / (N.factorial : ℝ)) μ :=
    ((integrable_pow_pgdusIWMeasure_iff hlam hθ hγ N).mpr hN).div_const _
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun s ↦ F s t) (𝓝[≤] 0) (𝓝 0) := by
    filter_upwards with t
    have htend_mul : Tendsto (fun s : ℝ ↦ s * t) (𝓝[≤] 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using
        ((continuousWithinAt_id (x := (0 : ℝ)) (s := Iic 0)).mul_const t).tendsto
    have hlo1 : (fun s : ℝ ↦ Real.exp (s * t) -
        ∑ n ∈ Finset.range (N + 1), (s * t) ^ n / (n.factorial : ℝ)) =o[𝓝[≤] 0]
        (fun s : ℝ ↦ (s * t) ^ N) :=
      (Real.exp_sub_sum_range_succ_isLittleO_pow N).comp_tendsto htend_mul
    have hbo : (fun s : ℝ ↦ (s * t) ^ N) =O[𝓝[≤] 0] (fun s : ℝ ↦ s ^ N) :=
      Asymptotics.IsBigO.of_bound |t ^ N| (Eventually.of_forall fun s ↦ by
        rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
    exact (hlo1.trans_isBigO hbo).tendsto_div_nhds_zero
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ t ^ N / (N.factorial : ℝ)) hF_meas hF_bound hbound_int hF_lim
  simp only [integral_zero] at hdct
  have hF_eq : ∀ᶠ s in 𝓝[≤] (0 : ℝ), ∫ t, F s t ∂μ =
      (mgf id μ s - pgdusIWMGFTaylorPoly lam θ γ N s) / s ^ N := by
    refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s (hs : s ≤ 0) ↦ ?_)
    have hexp_int := integrable_exp_mul_pgdusIWMeasure_of_nonpos hlam hθ hγ hs
    have hpoly_int : ∀ n ∈ Finset.range (N + 1),
        Integrable (fun t : ℝ ↦ (s * t) ^ n / (n.factorial : ℝ)) μ := fun n hn ↦ by
      have hn_lt := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_lt hN
      have ht_int := (integrable_pow_pgdusIWMeasure_iff hlam hθ hγ n).mpr hn_lt
      simpa only [mul_pow, mul_div_right_comm] using (ht_int.const_mul (s ^ n)).div_const _
    have hpoly_eq : pgdusIWMGFTaylorPoly lam θ γ N s =
        ∫ t, ∑ n ∈ Finset.range (N + 1), (s * t) ^ n / (n.factorial : ℝ) ∂μ := by
      rw [pgdusIWMGFTaylorPoly_apply, integral_finsetSum _ hpoly_int]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_lt := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_lt hN
      rw [← integral_pow_pgdusIWMeasure hlam hθ hγ hn_lt]
      simp_rw [mul_pow, integral_div, integral_const_mul]; ring
    rw [show (fun t ↦ F s t) = fun t ↦ (Real.exp (s * t) -
        ∑ n ∈ Finset.range (N + 1), (s * t) ^ n / (n.factorial : ℝ)) / s ^ N from rfl,
      integral_div, integral_sub hexp_int (integrable_finsetSum _ hpoly_int), ← hpoly_eq, mgf]
    rfl
  refine (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun s hsn ↦ ?_)).mpr
    (hdct.congr' hF_eq)
  have hs0 : s = 0 := by
    cases N with
    | zero => simp at hsn
    | succ k => exact eq_zero_of_pow_eq_zero hsn
  subst hs0
  rw [mgf_pgdusIWMeasure_zero hlam hθ hγ, pgdusIWMGFTaylorPoly_apply, Finset.sum_range_succ',
    Nat.cast_zero, pgdusIWMomentSeries_zero_eq_one hlam hθ hγ]
  simp only [Nat.cast_add, Nat.cast_one, zero_pow (Nat.add_one_ne_zero _), zero_div, zero_mul,
    Finset.sum_const_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, zero_add,
    sub_self]

/-! ### Characteristic Function (CF) -/

/-- At `s = 0`, `charFun (pgdusIWMeasure lam θ γ) 0 = 1`. -/
theorem charFun_pgdusIWMeasure_zero {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    charFun (pgdusIWMeasure lam θ γ) 0 = 1 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [charFun_zero, probReal_univ, Complex.ofReal_one]

/-- For positive parameters, the characteristic function is bounded in norm by `1`. -/
theorem norm_charFun_pgdusIWMeasure_le_one {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (s : ℝ) :
    ‖charFun (pgdusIWMeasure lam θ γ) s‖ ≤ 1 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact norm_charFun_le_one s

/-- For positive parameters, `charFun (pgdusIWMeasure lam θ γ)` is continuous. -/
theorem continuous_charFun_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Continuous (charFun (pgdusIWMeasure lam θ γ)) := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact continuous_charFun

/-- Lebesgue density integral representation of `charFun (pgdusIWMeasure lam θ γ) s`. -/
theorem charFun_pgdusIWMeasure_eq_integral_pdf {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (s : ℝ) :
    charFun (pgdusIWMeasure lam θ γ) s =
      ∫ t : ℝ, Complex.exp ((s * t : ℝ) * Complex.I) * (pgdusIWPDFReal lam θ γ t : ℂ) := by
  rw [charFun_apply_real, pgdusIWMeasure_eq_withDensity hlam hθ hγ,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [Complex.real_smul, mul_comm, Complex.ofReal_mul]

/-- `id` lies in `L^n(pgdusIWMeasure lam θ γ)` whenever `(n : ℝ) < lam`. -/
theorem memLp_id_pgdusIWMeasure_of_lt {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} (hn : (n : ℝ) < lam) :
    MemLp id n (pgdusIWMeasure lam θ γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr
      (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
  · have hne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [← integrable_norm_rpow_iff (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
      hne0 (ENNReal.natCast_ne_top n)]
    refine ((integrable_pow_pgdusIWMeasure_iff hlam hθ hγ n).mpr hn).congr ?_
    filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
    rw [id_eq, Real.norm_of_nonneg ht.le, ENNReal.toReal_natCast, Real.rpow_natCast]

/-- `id` fails to lie in `L^n(pgdusIWMeasure lam θ γ)` whenever `1 ≤ n` and `lam ≤ (n : ℝ)`. -/
theorem not_memLp_id_pgdusIWMeasure_of_le {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} (hn1 : 1 ≤ n) (hn : lam ≤ (n : ℝ)) :
    ¬ MemLp id n (pgdusIWMeasure lam θ γ) := by
  intro hmem
  have hnorm_int := hmem.integrable_norm_pow (Nat.one_le_iff_ne_zero.mp hn1)
  have hpow_int : Integrable (fun t : ℝ ↦ t ^ n) (pgdusIWMeasure lam θ γ) := by
    refine hnorm_int.congr ?_
    filter_upwards [ae_pos_pgdusIWMeasure hlam hθ hγ] with t ht
    rw [id_eq, Real.norm_of_nonneg ht.le]
  exact not_le_of_gt ((integrable_pow_pgdusIWMeasure_iff hlam hθ hγ n).mp hpow_int) hn

/-- For `(n : ℝ) < lam`, `charFun (pgdusIWMeasure lam θ γ)` is `C^n`. -/
theorem contDiff_charFun_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} (hn : (n : ℝ) < lam) :
    ContDiff ℝ n (charFun (pgdusIWMeasure lam θ γ)) := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact contDiff_charFun (memLp_id_pgdusIWMeasure_of_lt hlam hθ hγ hn)

/-- `N`-th order Taylor polynomial of the CF of `PGDUS-IW(λ, θ, γ)` at `0`. -/
def pgdusIWCFTaylorPoly (lam θ γ : ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    (n.factorial : ℂ)⁻¹ * ((s : ℂ) * Complex.I) ^ n * (pgdusIWMomentSeries lam θ γ n : ℂ)

/-- Function-level unfolding of `pgdusIWCFTaylorPoly`. -/
theorem pgdusIWCFTaylorPoly_def (lam θ γ : ℝ) (N : ℕ) :
    pgdusIWCFTaylorPoly lam θ γ N = fun s : ℝ ↦
      ∑ n ∈ Finset.range (N + 1),
        (n.factorial : ℂ)⁻¹ * ((s : ℂ) * Complex.I) ^ n *
          (pgdusIWMomentSeries lam θ γ n : ℂ) := by
  unfold pgdusIWCFTaylorPoly; rfl

/-- Pointwise evaluation of `pgdusIWCFTaylorPoly`. -/
@[simp] theorem pgdusIWCFTaylorPoly_apply (lam θ γ : ℝ) (N : ℕ) (s : ℝ) :
    pgdusIWCFTaylorPoly lam θ γ N s =
      ∑ n ∈ Finset.range (N + 1),
        (n.factorial : ℂ)⁻¹ * ((s : ℂ) * Complex.I) ^ n *
          (pgdusIWMomentSeries lam θ γ n : ℂ) := by
  unfold pgdusIWCFTaylorPoly; rfl

/-- Identification of `taylorWithinEval (charFun (pgdusIWMeasure lam θ γ)) N univ 0 s` with
`pgdusIWCFTaylorPoly lam θ γ N s` when `(N : ℝ) < lam`. -/
theorem taylorWithinEval_charFun_pgdusIWMeasure_zero {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {N : ℕ} (hN : (N : ℝ) < lam) (s : ℝ) :
    taylorWithinEval (charFun (pgdusIWMeasure lam θ γ)) N univ 0 s =
      pgdusIWCFTaylorPoly lam θ γ N s := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [taylorWithinEval_charFun_zero (memLp_id_pgdusIWMeasure_of_lt hlam hθ hγ hN) s,
    pgdusIWCFTaylorPoly_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans_lt hN
  rw [← integral_pow_pgdusIWMeasure hlam hθ hγ hn_lt]

/-- Peano Taylor expansion of `charFun (pgdusIWMeasure lam θ γ)` at `0` of order `N` for
`(N : ℝ) < lam`. -/
theorem pgdusIWCF_taylor_isLittleO {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) {N : ℕ} (hN : (N : ℝ) < lam) :
    (fun s : ℝ ↦ charFun (pgdusIWMeasure lam θ γ) s - pgdusIWCFTaylorPoly lam θ γ N s) =o[𝓝 0]
      (fun s ↦ s ^ N) := by
  have htay := taylor_isLittleO_univ (contDiff_charFun_pgdusIWMeasure hlam hθ hγ hN) (x₀ := 0)
  simpa only [sub_zero, taylorWithinEval_charFun_pgdusIWMeasure_zero hlam hθ hγ hN] using htay

/-! ### Cumulant Generating Function (CGF) -/

/-- At `s = 0`, `cgf id (pgdusIWMeasure lam θ γ) 0 = 0`. -/
theorem cgf_pgdusIWMeasure_zero {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    cgf id (pgdusIWMeasure lam θ γ) 0 = 0 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact cgf_zero

/-- For positive parameters and `s > 0`, `cgf id (pgdusIWMeasure lam θ γ) s = 0` by `cgf_undef`.
-/
theorem cgf_pgdusIWMeasure_of_pos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : 0 < s) :
    cgf id (pgdusIWMeasure lam θ γ) s = 0 :=
  cgf_undef (not_integrable_exp_mul_pgdusIWMeasure_of_pos hlam hθ hγ hs)

/-- For positive parameters and `s ≤ 0`, `Real.exp (cgf id (pgdusIWMeasure lam θ γ) s)` recovers
`mgf id (pgdusIWMeasure lam θ γ) s`. -/
theorem exp_cgf_pgdusIWMeasure_of_nonpos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s ≤ 0) :
    Real.exp (cgf id (pgdusIWMeasure lam θ γ) s) = mgf id (pgdusIWMeasure lam θ γ) s := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  exact exp_cgf (integrable_exp_mul_pgdusIWMeasure_of_nonpos hlam hθ hγ hs)

/-- For positive parameters and `s ≤ 0`, `cgf id (pgdusIWMeasure lam θ γ) s ≤ 0`. -/
theorem cgf_pgdusIWMeasure_nonpos_of_nonpos {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s ≤ 0) :
    cgf id (pgdusIWMeasure lam θ γ) s ≤ 0 := by
  rw [cgf]
  exact Real.log_nonpos (mgf_pgdusIWMeasure_pos_of_nonpos hlam hθ hγ hs).le
    (mgf_pgdusIWMeasure_le_one_of_nonpos hlam hθ hγ hs)

/-- As `s → 0⁻`, `cgf id (pgdusIWMeasure lam θ γ) s` converges to `0`. -/
theorem tendsto_cgf_pgdusIWMeasure_nhdsWithin_zero {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Tendsto (fun s ↦ cgf id (pgdusIWMeasure lam θ γ) s) (𝓝[≤] 0) (𝓝 0) := by
  have hlo := pgdusIWMGF_taylor_isLittleO hlam hθ hγ (N := 0) (Nat.cast_zero (R := ℝ) ▸ hlam)
  have hpoly0 (s : ℝ) : pgdusIWMGFTaylorPoly lam θ γ 0 s = 1 := by
    simp only [pgdusIWMGFTaylorPoly_apply, zero_add, Finset.sum_range_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero,
      pgdusIWMomentSeries_zero_eq_one hlam hθ hγ]
  have htend_mgf : Tendsto (fun s ↦ mgf id (pgdusIWMeasure lam θ γ) s) (𝓝[≤] 0) (𝓝 1) := by
    have h0 : Tendsto (fun s ↦ mgf id (pgdusIWMeasure lam θ γ) s - 1) (𝓝[≤] 0) (𝓝 0) := by
      simpa only [hpoly0, pow_zero] using (Asymptotics.isLittleO_one_iff ℝ).mp hlo
    simpa only [sub_add_cancel, zero_add] using h0.add_const (1 : ℝ)
  change Tendsto (fun s ↦ Real.log (mgf id (pgdusIWMeasure lam θ γ) s)) (𝓝[≤] 0) (𝓝 0)
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp htend_mgf

/-- First-order asymptotic expansion of `cgf id (pgdusIWMeasure lam θ γ)` as `s → 0⁻` when
`1 < lam`: `K(s) = E[T] * s + o(s)`. -/
theorem cgf_pgdusIWMeasure_isLittleO_of_one_lt {lam θ γ : ℝ}
    (hlam : 1 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    (fun s ↦ cgf id (pgdusIWMeasure lam θ γ) s - s * pgdusIWMomentSeries lam θ γ 1) =o[𝓝[≤] 0]
      (fun s ↦ s) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  let m₁ := pgdusIWMomentSeries lam θ γ 1
  let u : ℝ → ℝ := fun s ↦ mgf id (pgdusIWMeasure lam θ γ) s - 1
  have hpoly1 (s : ℝ) : pgdusIWMGFTaylorPoly lam θ γ 1 s = 1 + s * m₁ := by
    simp only [pgdusIWMGFTaylorPoly_apply, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      pow_one, Nat.factorial_one, Nat.cast_zero, pgdusIWMomentSeries_zero_eq_one hlam0 hθ hγ, m₁]
  have hu_lin : (fun s ↦ u s - s * m₁) =o[𝓝[≤] 0] (fun s ↦ s) := by
    have h1 := pgdusIWMGF_taylor_isLittleO hlam0 hθ hγ (N := 1) (Nat.cast_one (R := ℝ) ▸ hlam)
    simpa only [u, hpoly1, pow_one, sub_add_eq_sub_sub] using h1
  have hu_bigO : u =O[𝓝[≤] 0] (fun s ↦ s) := by
    have hsm : (fun s : ℝ ↦ s * m₁) =O[𝓝[≤] 0] (fun s ↦ s) :=
      Asymptotics.IsBigO.of_bound |m₁| (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm])
    simpa only [sub_add_cancel] using hu_lin.isBigO.add hsm
  have hu_tend : Tendsto u (𝓝[≤] 0) (𝓝 0) :=
    hu_bigO.trans_tendsto continuousWithinAt_id.tendsto
  have hlog_deriv : (fun x : ℝ ↦ Real.log (1 + x) - x) =o[𝓝 0] (fun x ↦ x) := by
    have hd := (Real.hasDerivAt_log one_ne_zero).isLittleO
    have h := hd.comp_tendsto ((continuous_const_add (1 : ℝ)).tendsto' 0 1 (add_zero 1))
    simpa only [Function.comp_def, Real.log_one, sub_zero, add_sub_cancel_left, smul_eq_mul,
      inv_one, mul_one] using h
  have hlog_u : (fun s ↦ Real.log (1 + u s) - u s) =o[𝓝[≤] 0] (fun s ↦ s) :=
    (hlog_deriv.comp_tendsto hu_tend).trans_isBigO hu_bigO
  have hcgf_eq : (fun s ↦ cgf id (pgdusIWMeasure lam θ γ) s - s * m₁) =
      fun s ↦ (Real.log (1 + u s) - u s) + (u s - s * m₁) := by
    ext s; simp only [cgf, u, add_sub_cancel]; ring
  rw [hcgf_eq]; exact hlog_u.add hu_lin

/-! ### Source discrepancy counterexamples -/

/-- Literal truncated paper MGF expression with alternating sign `(-1)^{k-1}` and `n`-summation
truncated at `0 ≤ n ≤ N`. -/
def pgdusIWMGFPaperTrunc (lam θ : ℝ) (γ N : ℕ) (s : ℝ) : ℝ :=
  ((γ : ℝ) / (Real.exp 1 - 1) ^ γ) *
    ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
        (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
        (Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1))

/-- Unfolding of `pgdusIWMGFPaperTrunc`. -/
theorem pgdusIWMGFPaperTrunc_def (lam θ : ℝ) (γ N : ℕ) : pgdusIWMGFPaperTrunc lam θ γ N =
    fun s : ℝ ↦ ((γ : ℝ) / (Real.exp 1 - 1) ^ γ) *
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
          (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
          (Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1)) := by
  unfold pgdusIWMGFPaperTrunc; rfl

/-- Pointwise evaluation of `pgdusIWMGFPaperTrunc`. -/
@[simp] theorem pgdusIWMGFPaperTrunc_apply (lam θ : ℝ) (γ N : ℕ) (s : ℝ) :
    pgdusIWMGFPaperTrunc lam θ γ N s = ((γ : ℝ) / (Real.exp 1 - 1) ^ γ) *
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
          (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
          (Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1)) := by
  unfold pgdusIWMGFPaperTrunc; rfl

/-- Literal truncated paper CF expression with alternating sign `(-1)^{k-1}` and `n`-summation
truncated at `0 ≤ n ≤ N`. -/
def pgdusIWCFPaperTrunc (lam θ : ℝ) (γ N : ℕ) (s : ℝ) : ℂ :=
  (((γ : ℝ) / (Real.exp 1 - 1) ^ γ : ℝ) : ℂ) *
    ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ ((k : ℤ) - 1) * ((((γ - 1).choose k : ℕ) : ℝ) : ℂ) *
        ((((γ : ℝ) - (k : ℝ)) ^ m : ℝ) : ℂ) * ((s : ℂ) * Complex.I) ^ n * (θ : ℂ) ^ n /
        (((m.factorial : ℝ) * (n.factorial : ℝ) : ℝ) : ℂ) *
        ((Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1) : ℝ) : ℂ)

/-- Unfolding of `pgdusIWCFPaperTrunc`. -/
theorem pgdusIWCFPaperTrunc_def (lam θ : ℝ) (γ N : ℕ) : pgdusIWCFPaperTrunc lam θ γ N =
    fun s : ℝ ↦ (((γ : ℝ) / (Real.exp 1 - 1) ^ γ : ℝ) : ℂ) *
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((((γ - 1).choose k : ℕ) : ℝ) : ℂ) *
          ((((γ : ℝ) - (k : ℝ)) ^ m : ℝ) : ℂ) * ((s : ℂ) * Complex.I) ^ n * (θ : ℂ) ^ n /
          (((m.factorial : ℝ) * (n.factorial : ℝ) : ℝ) : ℂ) *
          ((Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1) : ℝ) : ℂ) := by
  unfold pgdusIWCFPaperTrunc; rfl

/-- Pointwise evaluation of `pgdusIWCFPaperTrunc`. -/
@[simp] theorem pgdusIWCFPaperTrunc_apply (lam θ : ℝ) (γ N : ℕ) (s : ℝ) :
    pgdusIWCFPaperTrunc lam θ γ N s = (((γ : ℝ) / (Real.exp 1 - 1) ^ γ : ℝ) : ℂ) *
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ ((k : ℤ) - 1) * ((((γ - 1).choose k : ℕ) : ℝ) : ℂ) *
          ((((γ : ℝ) - (k : ℝ)) ^ m : ℝ) : ℂ) * ((s : ℂ) * Complex.I) ^ n * (θ : ℂ) ^ n /
          (((m.factorial : ℝ) * (n.factorial : ℝ) : ℝ) : ℂ) *
          ((Real.Gamma (-(n : ℝ) / lam + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / lam + 1) : ℝ) : ℂ) := by
  unfold pgdusIWCFPaperTrunc; rfl

/-- Inner bracket of the literal truncated paper CGF expression, featuring both `(-1)^{k-1}` and
the denominator `(m + 1)^{-n/λ} + 1`. -/
def pgdusIWCGFBracketPaperTrunc (lam θ : ℝ) (γ N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
      (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
      (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1))

/-- Unfolding of `pgdusIWCGFBracketPaperTrunc`. -/
theorem pgdusIWCGFBracketPaperTrunc_def (lam θ : ℝ) (γ N : ℕ) :
    pgdusIWCGFBracketPaperTrunc lam θ γ N = fun s : ℝ ↦
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
          (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
          (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1)) := by
  unfold pgdusIWCGFBracketPaperTrunc; rfl

/-- Pointwise evaluation of `pgdusIWCGFBracketPaperTrunc`. -/
@[simp] theorem pgdusIWCGFBracketPaperTrunc_apply (lam θ : ℝ) (γ N : ℕ) (s : ℝ) :
    pgdusIWCGFBracketPaperTrunc lam θ γ N s =
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
          (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
          (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1)) := by
  unfold pgdusIWCGFBracketPaperTrunc; rfl

/-- Literal truncated paper CGF expression. -/
def pgdusIWCGFPaperTrunc (lam θ : ℝ) (γ N : ℕ) (s : ℝ) : ℝ :=
  Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
    Real.log (pgdusIWCGFBracketPaperTrunc lam θ γ N s)

/-- Unfolding of `pgdusIWCGFPaperTrunc`. -/
theorem pgdusIWCGFPaperTrunc_def (lam θ : ℝ) (γ N : ℕ) : pgdusIWCGFPaperTrunc lam θ γ N =
    fun s : ℝ ↦ Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
      Real.log (pgdusIWCGFBracketPaperTrunc lam θ γ N s) := by
  unfold pgdusIWCGFPaperTrunc; rfl

/-- Pointwise evaluation of `pgdusIWCGFPaperTrunc`. -/
@[simp] theorem pgdusIWCGFPaperTrunc_apply (lam θ : ℝ) (γ N : ℕ) (s : ℝ) :
    pgdusIWCGFPaperTrunc lam θ γ N s = Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
      Real.log (pgdusIWCGFBracketPaperTrunc lam θ γ N s) := by
  unfold pgdusIWCGFPaperTrunc; rfl

/-- Sign-corrected paper CGF expression (`(-1)^k`) retaining the `(m + 1)^{-n/λ} + 1`
denominator term. -/
def pgdusIWCGFPaperSignFixedTrunc (lam θ : ℝ) (γ N : ℕ) (s : ℝ) : ℝ :=
  Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
    Real.log (∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ k * (((γ - 1).choose k : ℕ) : ℝ) *
        (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
        (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1)))

/-- Unfolding of `pgdusIWCGFPaperSignFixedTrunc`. -/
theorem pgdusIWCGFPaperSignFixedTrunc_def (lam θ : ℝ) (γ N : ℕ) :
    pgdusIWCGFPaperSignFixedTrunc lam θ γ N = fun s : ℝ ↦
      Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
        Real.log (∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * (((γ - 1).choose k : ℕ) : ℝ) *
            (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
            (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1))) := by
  unfold pgdusIWCGFPaperSignFixedTrunc; rfl

/-- Pointwise evaluation of `pgdusIWCGFPaperSignFixedTrunc`. -/
@[simp] theorem pgdusIWCGFPaperSignFixedTrunc_apply (lam θ : ℝ) (γ N : ℕ) (s : ℝ) :
    pgdusIWCGFPaperSignFixedTrunc lam θ γ N s =
      Real.log (γ : ℝ) - (γ : ℝ) * Real.log (Real.exp 1 - 1) +
        Real.log (∑ k ∈ Finset.range γ, ∑' m : ℕ, ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * (((γ - 1).choose k : ℕ) : ℝ) *
            (((γ : ℝ) - (k : ℝ)) ^ m * s ^ n * θ ^ n / ((m.factorial : ℝ) * (n.factorial : ℝ))) *
            (Real.Gamma (-(n : ℝ) / lam + 1) / (((m : ℝ) + 1) ^ (-(n : ℝ) / lam) + 1))) := by
  unfold pgdusIWCGFPaperSignFixedTrunc; rfl

/-- Counterexample showing `pgdusIWMGFPaperTrunc 1 1 1 N 0 = -1 ≠ 1` for every `N : ℕ`. -/
theorem pgdusIWMGFPaperTrunc_zero_eq_neg_one (N : ℕ) :
    pgdusIWMGFPaperTrunc 1 1 1 N 0 = -1 ∧ mgf id (pgdusIWMeasure 1 1 1) 0 = 1 ∧
      pgdusIWMGFPaperTrunc 1 1 1 N 0 ≠ mgf id (pgdusIWMeasure 1 1 1) 0 := by
  have h1 : pgdusIWMGFPaperTrunc 1 1 1 N 0 = -1 := by
    rw [pgdusIWMGFPaperTrunc_apply, Finset.sum_range_one]
    conv_lhs =>
      arg 2; arg 1; ext m
      rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [zero_pow hn])
        fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h]
    simp only [Nat.cast_one, Nat.cast_zero, Int.reduceSub, zpow_neg_one, inv_neg, inv_one,
      Nat.sub_self, Nat.choose_zero_right, sub_zero, one_pow, pow_zero, mul_one, one_mul,
      Nat.factorial_zero, neg_zero, zero_div, zero_add, Real.Gamma_one, Real.rpow_one, one_div,
      neg_mul, pow_one]
    rw [tsum_neg_inv_fact_mul_add_one]; field_simp [exp_one_sub_one_pos.ne']
  have h2 := mgf_pgdusIWMeasure_zero zero_lt_one zero_lt_one zero_lt_one
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Even with an untruncated `n`-series `∑' n : ℕ`, the literal paper MGF expression evaluates to
`-1 ≠ 1` at `lam = θ = γ = 1, s = 0`. -/
theorem pgdusIWMGFPaper_tsum_zero_eq_neg_one :
    ((1 : ℝ) / (Real.exp 1 - 1) ^ 1) *
        ∑ k ∈ Finset.range 1, ∑' m : ℕ, ∑' n : ℕ,
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (((1 - 1).choose k : ℕ) : ℝ) *
            (((1 : ℝ) - (k : ℝ)) ^ m * (0 : ℝ) ^ n * (1 : ℝ) ^ n /
              ((m.factorial : ℝ) * (n.factorial : ℝ))) *
            (Real.Gamma (-(n : ℝ) / 1 + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / 1 + 1)) = -1 ∧
      ((1 : ℝ) / (Real.exp 1 - 1) ^ 1) *
        ∑ k ∈ Finset.range 1, ∑' m : ℕ, ∑' n : ℕ,
          (-1 : ℝ) ^ ((k : ℤ) - 1) * (((1 - 1).choose k : ℕ) : ℝ) *
            (((1 : ℝ) - (k : ℝ)) ^ m * (0 : ℝ) ^ n * (1 : ℝ) ^ n /
              ((m.factorial : ℝ) * (n.factorial : ℝ))) *
            (Real.Gamma (-(n : ℝ) / 1 + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / 1 + 1)) ≠
        mgf id (pgdusIWMeasure 1 1 1) 0 := by
  have h1 : ((1 : ℝ) / (Real.exp 1 - 1) ^ 1) *
      ∑ k ∈ Finset.range 1, ∑' m : ℕ, ∑' n : ℕ,
        (-1 : ℝ) ^ ((k : ℤ) - 1) * (((1 - 1).choose k : ℕ) : ℝ) *
          (((1 : ℝ) - (k : ℝ)) ^ m * (0 : ℝ) ^ n * (1 : ℝ) ^ n /
            ((m.factorial : ℝ) * (n.factorial : ℝ))) *
          (Real.Gamma (-(n : ℝ) / 1 + 1) / ((m : ℝ) + 1) ^ (-(n : ℝ) / 1 + 1)) = -1 := by
    rw [Finset.sum_range_one]
    conv_lhs => arg 2; arg 1; ext m; rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp only [Nat.cast_zero, Int.reduceSub, zpow_neg_one, inv_neg, inv_one, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, sub_zero, one_pow, pow_zero,
      Nat.factorial_zero, neg_zero, zero_div, zero_add, Real.Gamma_one, Real.rpow_one, one_div,
      neg_mul, pow_one]
    rw [tsum_neg_inv_fact_mul_add_one]; field_simp [exp_one_sub_one_pos.ne']
  rw [h1, mgf_pgdusIWMeasure_zero zero_lt_one zero_lt_one zero_lt_one]
  exact ⟨rfl, by norm_num⟩

/-- Counterexample showing `pgdusIWCFPaperTrunc 1 1 1 N 0 = -1 ≠ 1` for every `N : ℕ`. -/
theorem pgdusIWCFPaperTrunc_zero_eq_neg_one (N : ℕ) :
    pgdusIWCFPaperTrunc 1 1 1 N 0 = -1 ∧ charFun (pgdusIWMeasure 1 1 1) 0 = 1 ∧
      pgdusIWCFPaperTrunc 1 1 1 N 0 ≠ charFun (pgdusIWMeasure 1 1 1) 0 := by
  have h1 : pgdusIWCFPaperTrunc 1 1 1 N 0 = -1 := by
    rw [pgdusIWCFPaperTrunc_apply, Finset.sum_range_one]
    conv_lhs =>
      arg 2; arg 1; ext m
      rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [zero_mul, zero_pow hn])
        fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h]
    simp only [Nat.cast_one, Nat.cast_zero, Int.reduceSub, zpow_neg_one, inv_neg, inv_one,
      Nat.sub_self, Nat.choose_zero_right, Complex.ofReal_one, mul_one, one_mul, sub_zero,
      one_pow, Complex.ofReal_zero, pow_zero, Nat.factorial_zero, neg_zero, zero_add,
      Real.Gamma_one, Real.rpow_one, div_eq_mul_inv, neg_mul, pow_one]
    have htsum : (∑' m : ℕ, -(((m.factorial : ℝ) : ℂ)⁻¹ * ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))) =
        ((-(Real.exp 1 - 1) : ℝ) : ℂ) := by
      have heq : (fun m : ℕ ↦ -(((m.factorial : ℝ) : ℂ)⁻¹ * ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))) =
          fun m : ℕ ↦ ((-((m.factorial : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹) : ℝ) : ℂ) := by
        ext m; push_cast; rfl
      rw [heq, ← Complex.ofReal_tsum, tsum_neg_inv_fact_mul_add_one]
    rw [htsum, ← Complex.ofReal_mul, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num]
    congr 1; field_simp [exp_one_sub_one_pos.ne']
  have h2 := charFun_pgdusIWMeasure_zero zero_lt_one zero_lt_one zero_lt_one
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Counterexample showing `pgdusIWCGFBracketPaperTrunc 1 1 1 N 0 = -(Real.exp 1 / 2) < 0`. -/
theorem pgdusIWCGFBracketPaperTrunc_zero_neg (N : ℕ) :
    pgdusIWCGFBracketPaperTrunc 1 1 1 N 0 = -(Real.exp 1 / 2) ∧
      pgdusIWCGFBracketPaperTrunc 1 1 1 N 0 < 0 := by
  have h1 : pgdusIWCGFBracketPaperTrunc 1 1 1 N 0 = -(Real.exp 1 / 2) := by
    rw [pgdusIWCGFBracketPaperTrunc_apply, Finset.sum_range_one]
    conv_lhs =>
      arg 1; ext m
      rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [zero_pow hn])
        fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h]
    simp only [Nat.cast_one, Nat.cast_zero, Int.reduceSub, zpow_neg_one, inv_neg, inv_one,
      Nat.sub_self, Nat.choose_zero_right, sub_zero, one_pow, pow_zero, mul_one, one_mul,
      Nat.factorial_zero, neg_zero, Real.rpow_zero, zero_add, Real.Gamma_one, neg_mul,
      div_eq_mul_inv, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [tsum_neg, tsum_mul_right, tsum_inv_fact_eq_exp_one]
  exact ⟨h1, by rw [h1]; linarith [Real.exp_pos 1]⟩

/-- Counterexample showing totalized `pgdusIWCGFPaperTrunc 1 1 1 N 0` equals
`Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) < 0 ≠ 0 = cgf id (pgdusIWMeasure 1 1 1) 0`. -/
theorem pgdusIWCGFPaperTrunc_zero_ne_cgf (N : ℕ) :
    pgdusIWCGFPaperTrunc 1 1 1 N 0 = Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) ∧
      pgdusIWCGFPaperTrunc 1 1 1 N 0 < 0 ∧ cgf id (pgdusIWMeasure 1 1 1) 0 = 0 ∧
      pgdusIWCGFPaperTrunc 1 1 1 N 0 ≠ cgf id (pgdusIWMeasure 1 1 1) 0 := by
  have he1_pos := exp_one_sub_one_pos
  have hval : pgdusIWCGFPaperTrunc 1 1 1 N 0 =
      Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) := by
    rw [pgdusIWCGFPaperTrunc_apply, (pgdusIWCGFBracketPaperTrunc_zero_neg N).1, Nat.cast_one,
      Real.log_one, one_mul, zero_sub, Real.log_neg_eq_log, neg_add_eq_sub,
      ← Real.log_div (div_pos (Real.exp_pos 1) two_pos).ne' he1_pos.ne']
    congr 1; field_simp [he1_pos.ne']
  have hneg : pgdusIWCGFPaperTrunc 1 1 1 N 0 < 0 := hval ▸ log_exp_div_two_exp_sub_one_neg
  have h0 := cgf_pgdusIWMeasure_zero zero_lt_one zero_lt_one zero_lt_one
  exact ⟨hval, hneg, h0, by rw [h0]; exact hneg.ne⟩

/-- Counterexample showing that even after fixing `(-1)^{k-1}` to `(-1)^k`, the
`(m + 1)^{-n/λ} + 1` denominator typo still yields
`Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) < 0 ≠ 0`. -/
theorem pgdusIWCGFPaperSignFixedTrunc_zero_ne_cgf (N : ℕ) :
    pgdusIWCGFPaperSignFixedTrunc 1 1 1 N 0 = Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) ∧
      pgdusIWCGFPaperSignFixedTrunc 1 1 1 N 0 < 0 ∧
      pgdusIWCGFPaperSignFixedTrunc 1 1 1 N 0 ≠ cgf id (pgdusIWMeasure 1 1 1) 0 := by
  have he1_pos := exp_one_sub_one_pos
  have hval : pgdusIWCGFPaperSignFixedTrunc 1 1 1 N 0 =
      Real.log (Real.exp 1 / (2 * (Real.exp 1 - 1))) := by
    rw [pgdusIWCGFPaperSignFixedTrunc_apply, Finset.sum_range_one]
    conv_lhs =>
      arg 2; arg 1; arg 1; ext m
      rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [zero_pow hn])
        fun h ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h]
    simp only [Nat.cast_one, Nat.cast_zero, pow_zero, Nat.sub_self, Nat.choose_zero_right,
      sub_zero, one_pow, mul_one, one_mul, inv_one, Nat.factorial_zero, neg_zero, Real.rpow_zero,
      zero_add, Real.Gamma_one, div_eq_mul_inv, show (1 : ℝ) + 1 = 2 by norm_num, Real.log_one,
      zero_sub]
    rw [tsum_mul_right, tsum_inv_fact_eq_exp_one, neg_add_eq_sub,
      ← Real.log_div (mul_pos (Real.exp_pos 1) (by norm_num)).ne' he1_pos.ne']
    congr 1; field_simp [he1_pos.ne']
  have hneg : pgdusIWCGFPaperSignFixedTrunc 1 1 1 N 0 < 0 :=
    hval ▸ log_exp_div_two_exp_sub_one_neg
  rw [cgf_pgdusIWMeasure_zero zero_lt_one zero_lt_one zero_lt_one]
  exact ⟨hval, hneg, hneg.ne⟩

/-- For finite `lam > 0`, the moment-existence condition `(n : ℝ) < lam` holds for only finitely
many `n : ℕ`, and every `n ≥ ⌈lam⌉₊` has divergent `n`-th raw moment. -/
theorem pgdusIWMGF_finite_moment_indices {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    {n : ℕ | (n : ℝ) < lam}.Finite ∧
      ∀ n : ℕ, ⌈lam⌉₊ ≤ n →
        ¬ (n : ℝ) < lam ∧ ¬ Integrable (fun t : ℝ ↦ t ^ n) (pgdusIWMeasure lam θ γ) := by
  refine ⟨(Set.finite_lt_nat ⌈lam⌉₊).subset fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · exact Nat.cast_lt.mp (lt_of_lt_of_le hn (Nat.le_ceil lam))
  · have hnot : ¬ (n : ℝ) < lam := not_lt.mpr ((Nat.le_ceil lam).trans (Nat.cast_le.mpr hn))
    exact ⟨hnot, fun hint ↦ hnot ((integrable_pow_pgdusIWMeasure_iff hlam hθ hγ n).mp hint)⟩

end Papers.arxiv_2504_12307
