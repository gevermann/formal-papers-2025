module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.WassersteinTransport

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Simple-Null Homogeneity Reduction, Reflection Symmetry, and Upper Bounds

Random-to-fixed reduction, moment $L^p$ inequality, reflection symmetry $p \mapsto 1 - p$, and
finite-sample Type I / II upper bounds for the mean and debiased $\ell_2$ homogeneity tests for
Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan, *Testing Random Effects for Binomial
Data* (`arXiv:2504.13977`, Section 4.1, Appendix F, Appendix G.1).

## Main declarations

* Reduction: `reductionConst`, `reduction_ext`, `reduction`.
* $L^p$ comparison and reflection: `norm_ineq`, `reflectUnit`, `reflectMixing`,
  `expectedFingerprint_reflectMixing`, `iidMarginalMeasure_reflectMixing`, `w1Dist_reflectMixing`,
  `localCriticalSeparation_reflect_dirac`.
* Tests and upper bounds: `kravchuk1Stat`, `meanTestRaw`, `meanTest`, `kravchuk2Stat`,
  `debiasedL2HomogTest`, `localMinimaxTest`, `t1_homogeneity`, `t2_homogeneity`,
  `condKernelProb`, `t2_homogeneity_truncated_p`.

## Formalization notes

* `\label{lemma:reduction_ext}` (line 1303): states $W_1(\tilde\pi, \pi_0) \ge \epsilon$, whereas
  the proof (line 1327) and `\label{lemma:reduction}` (line 461) yield $\epsilon / 2$.
* `\label{eq:1stmoment_test}` (line 470), `\label{lemma:t1homogeneity}` (line 1386): one-sided
  `meanTestRaw` fails when $d_1 < 0$ (`meanTestRaw_risk_one_at_one`); `meanTest` uses
  $|T_{1, p_0}|$ and requires $1 \le t$.
* `\label{lemma:t2homogeneity}` (line 1415): requires $2 \le t$ and $C(\alpha, \beta)$.
  Unconditional Chebyshev has a $1/\sqrt{n}$ floor (`t2_homogeneity`), sharpened to $1/n$ when
  $1/(t\sqrt{n}) \le \mu_{p_0}$ (`t2_homogeneity_truncated_p`).
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Reduction from Random to Fixed Effects -/

section Reduction

/-- Constant `C_δ = (2 * √3 * (2 + δ⁻¹/²))^2` in `\label{lemma:reduction_ext}`. -/
def reductionConst (δ : ℝ) : ℝ := (2 * Real.sqrt 3 * (2 + 1 / Real.sqrt δ)) ^ 2

/-- Unfolding lemma for `reductionConst`. -/
theorem reductionConst_def (δ : ℝ) :
    reductionConst δ = (2 * Real.sqrt 3 * (2 + 1 / Real.sqrt δ)) ^ 2 := rfl

/-- Positivity of `reductionConst δ` when `0 < δ`. -/
theorem reductionConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < reductionConst δ := by
  rw [reductionConst_def]; have : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ; positivity

private lemma empiricalMixingMeasure_tail_le {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (π : MixingDist) :
    (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real
      {p | w1Dist (empiricalMixingMeasure p) π ≤
        (1 + 1 / Real.sqrt δ) * bobkovConstant π / Real.sqrt n} ≥ 1 - δ := by
  let μπ := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let Z : (Fin n → unitInterval) → ℝ := fun p ↦ w1Dist (empiricalMixingMeasure p) π
  set b : ℝ := bobkovConstant π / Real.sqrt n; set s : ℝ := 1 / Real.sqrt δ
  have hZ_meas : Measurable Z := measurable_w1Dist_empiricalMixingMeasure π
  have hZ_mem : MemLp Z 2 μπ := memLp_w1Dist_empiricalMixingMeasure π _ 2
  have hm_compl : MeasurableSet {p : Fin n → unitInterval | (1 + s) * b < Z p} :=
    hZ_meas measurableSet_Ioi
  rw [show ({p : Fin n → unitInterval | Z p ≤ (1 + s) * bobkovConstant π / Real.sqrt n} :
    Set (Fin n → unitInterval)) = {p | (1 + s) * b < Z p}ᶜ from by ext p; simp [b, mul_div_assoc],
    probReal_compl_eq_one_sub hm_compl]
  suffices htail : μπ.real {p | (1 + s) * b < Z p} ≤ δ by linarith
  rcases (div_nonneg (bobkovConstant_nonneg π) (Real.sqrt_nonneg n)).eq_or_lt with hb0 | hb_pos
  · have hb0' : b = 0 := hb0.symm
    have hv := variance_w1Dist_empiricalMixingMeasure_le (n := n) π
    rw [show bobkovConstant π / Real.sqrt n = b from rfl, hb0', zero_pow (by norm_num)] at hv
    have hE0 : ∫ p, Z p ∂μπ = 0 := le_antisymm
      ((integral_w1Dist_empiricalMixingMeasure_le (n := n) π).trans_eq hb0')
      (integral_nonneg fun _ ↦ w1Dist_nonneg _ _)
    have hnull : μπ {p | (1 + s) * b < Z p} = 0 := measure_mono_null (fun p hp ↦ by
      change (1 + s) * b < Z p at hp; rw [hb0', mul_zero] at hp; exact hp.ne') (ae_iff.mp (by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hZ_mem
        (le_antisymm hv (variance_nonneg Z μπ))] with p hp; exact hp.trans hE0))
    simp [Measure.real, hnull, hδ.le]
  · change 0 < b at hb_pos; set m : ℝ := ∫ p, Z p ∂μπ; set c : ℝ := (1 + s) * b - m
    have hm_le : m ≤ b := integral_w1Dist_empiricalMixingMeasure_le (n := n) π
    have hv_le : variance Z μπ ≤ b ^ 2 := variance_w1Dist_empiricalMixingMeasure_le (n := n) π
    have hc_ge : s * b ≤ c := by dsimp only [c]; linarith
    have hc_pos : 0 < c := lt_of_lt_of_le (mul_pos (by positivity) hb_pos) hc_ge
    have hcheb : μπ.real {p | c ≤ |Z p - m|} ≤ variance Z μπ / c ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg Z _) (sq_nonneg c))
        (meas_ge_le_variance_div_sq hZ_mem hc_pos)
    have hssq : b ^ 2 / (s * b) ^ 2 = δ := by
      rw [mul_pow, show s ^ 2 = 1 / δ by rw [div_pow, one_pow, Real.sq_sqrt hδ.le]]
      field_simp [hb_pos.ne', hδ.ne']
    have hmono : μπ.real {p | (1 + s) * b < Z p} ≤ μπ.real {p | c ≤ |Z p - m|} :=
      measureReal_mono fun p (hp : (1 + s) * b < Z p) ↦
        (le_abs_self (Z p - m)).trans' (by dsimp only [c]; linarith)
    exact hmono.trans (hcheb.trans ((div_le_div_of_nonneg_right hv_le (sq_nonneg c)).trans
      ((div_le_div_of_nonneg_left (sq_nonneg b) (sq_pos_of_pos (mul_pos (by positivity) hb_pos))
        (pow_le_pow_left₀ (by positivity) hc_ge 2)).trans_eq hssq)))

/-- Extension of the random-to-fixed reduction (`\label{lemma:reduction_ext}`). -/
theorem reduction_ext {n : ℕ} [NeZero n] {δ : ℝ} (hδ0 : 0 < δ) (π₀ π : MixingDist) {ε : ℝ}
    (hε_lb : reductionConst δ * (bobkovConstant π₀ / Real.sqrt n + 1 / n) ≤ ε)
    (hε_w1 : ε ≤ w1Dist π π₀) :
    (Measure.pi fun _ : Fin n ↦ (π₀ : Measure unitInterval)).real
        {p | w1Dist (empiricalMixingMeasure p) π₀ ≤
          (2 + 1 / Real.sqrt δ) * bobkovConstant π₀ / Real.sqrt n} ≥ 1 - δ ∧
      (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real
        {p | ε / 2 ≤ w1Dist (empiricalMixingMeasure p) π₀} ≥ 1 - δ := by
  refine ⟨(empiricalMixingMeasure_tail_le (n := n) hδ0 π₀).trans (measureReal_mono fun p hp ↦ ?_),
    ?_⟩
  · change w1Dist (empiricalMixingMeasure p) π₀ ≤ _ at hp ⊢; rw [mul_div_assoc] at hp ⊢
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (bobkovConstant_nonneg π₀) (Real.sqrt_nonneg n)))
  · set s : ℝ := 1 / Real.sqrt δ; set D : ℝ := 2 + s; have hD_pos : 0 < D := by positivity
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    set J' : ℝ := bobkovConstant π₀ / Real.sqrt n; set W : ℝ := w1Dist π π₀
    have hJ'_nn : 0 ≤ J' := div_nonneg (bobkovConstant_nonneg π₀) (Real.sqrt_nonneg n)
    have hW_nn : 0 ≤ W := w1Dist_nonneg π π₀
    have hW_ge : 12 * D ^ 2 * (J' + 1 / (n : ℝ)) ≤ W :=
      (by rw [reductionConst_def, show 2 * Real.sqrt 3 * (2 + 1 / Real.sqrt δ) =
        2 * Real.sqrt 3 * D from rfl, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring :
        reductionConst δ = 12 * D ^ 2) ▸ hε_lb.trans hε_w1
    have hterm1 : (1 + s) * J' ≤ (1 / (12 * D)) * W :=
      (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hJ'_nn).trans
        (((show D * J' = (12 * D ^ 2 * J') / (12 * D) by field_simp [hD_pos.ne']).trans_le
          (div_le_div_of_nonneg_right (hW_ge.trans' (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) (by positivity)))
            (by positivity))).trans_eq (by ring))
    have hWN : 12 * D ^ 2 * (W / n) ≤ W ^ 2 :=
      (show 12 * D ^ 2 * (W / (n : ℝ)) = 12 * D ^ 2 * (1 / (n : ℝ)) * W by ring).trans_le
        ((mul_le_mul_of_nonneg_right (hW_ge.trans' (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hJ'_nn) (by positivity))) hW_nn).trans_eq (sq W).symm)
    have hsq : (Real.sqrt 3 * Real.sqrt (W / n)) ^ 2 ≤ (W / (2 * D)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hW_nn hn_pos.le),
        div_pow, le_div_iff₀ (by positivity)]
      linarith only [hWN, show 3 * (W / (n : ℝ)) * (2 * D) ^ 2 = 12 * D ^ 2 * (W / n) by ring]
    have hterm2 : (1 + s) * Real.sqrt 3 * Real.sqrt (W / n) ≤ ((1 + s) / (2 * D)) * W :=
      (show (1 + s) * Real.sqrt 3 * Real.sqrt (W / n) =
        (1 + s) * (Real.sqrt 3 * Real.sqrt (W / n)) by ring).trans_le ((mul_le_mul_of_nonneg_left
        (le_of_sq_le_sq hsq (div_nonneg hW_nn (by positivity))) (by positivity)).trans_eq (by ring))
    have hbob : (1 + s) * (bobkovConstant π / Real.sqrt n) ≤ W / 2 := by
      have h1 : bobkovConstant π / Real.sqrt n ≤ J' + Real.sqrt 3 * Real.sqrt (W / n) := by
        have h := div_le_div_of_nonneg_right
          (bobkovConstant_le_add_sqrt_three_mul_sqrt_w1 π π₀) (Real.sqrt_nonneg n)
        rwa [add_div, show Real.sqrt 3 * Real.sqrt W / Real.sqrt n =
          Real.sqrt 3 * Real.sqrt (W / n) by rw [Real.sqrt_div hW_nn n]; ring] at h
      have hcoeff : 1 / (12 * D) + (1 + s) / (2 * D) ≤ 1 / 2 := by
        rw [show 1 / (12 * D) + (1 + s) / (2 * D) = (7 + 6 * s) / (12 * D) by
          field_simp [hD_pos.ne']; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
        dsimp only [D]; linarith
      exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (by linarith only [hterm1, hterm2])).trans
        ((mul_le_mul_of_nonneg_right hcoeff hW_nn).trans_eq (by ring))
    refine (empiricalMixingMeasure_tail_le (n := n) hδ0 π).trans (measureReal_mono fun p hp ↦ ?_)
    change w1Dist (empiricalMixingMeasure p) π ≤ _ at hp
    change ε / 2 ≤ w1Dist (empiricalMixingMeasure p) π₀
    rw [w1Dist_comm (empiricalMixingMeasure p) π, mul_div_assoc] at hp
    linarith only [hε_w1, w1Dist_triangle π (empiricalMixingMeasure p) π₀, hp, hbob]

/-- Random-to-fixed reduction specialized to a point-mass null (`\label{lemma:reduction}`). -/
theorem reduction {n : ℕ} [NeZero n] {δ : ℝ} (hδ0 : 0 < δ) (p₀ : unitInterval)
    (π : MixingDist) {ε : ℝ} (hε_lb : reductionConst δ / (n : ℝ) ≤ ε)
    (hε_w1 : ε ≤ w1Dist π (diracMixing p₀)) :
    (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real
      {p | ε / 2 ≤ w1Dist (empiricalMixingMeasure p) (diracMixing p₀)} ≥ 1 - δ :=
  (reduction_ext hδ0 (diracMixing p₀) π
    (by simpa [bobkovConstant_dirac, div_eq_mul_inv] using hε_lb) hε_w1).2

end Reduction

/-! ### Moment $L^p$ Norm Inequality and Reflection Symmetry -/

section NormIneqAndReflection

private lemma sum_rpow_le_rpow_sum_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with hS0 | hS_pos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0.symm
    rw [← hS0, Real.zero_rpow (by linarith)]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, Real.zero_rpow (by linarith)]).le
  · have hdiv : ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ r ≤ 1 := (Finset.sum_le_sum fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (ha i hi) hS_pos.le)
        ((div_le_one hS_pos).mpr (Finset.single_le_sum ha hi)) hr).trans_eq
      (by rw [← Finset.sum_div, div_self hS_pos.ne'])
    have hmul := (mul_le_mul_of_nonneg_right hdiv
      (Real.rpow_nonneg hS_pos.le r)).trans_eq (one_mul _)
    rw [Finset.sum_mul] at hmul
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hmul
    rw [Real.div_rpow (ha i hi) hS_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos r).ne']

private lemma inv_eq_inv_sqrt_mul {x : ℝ} (hx : 0 ≤ x) :
    x⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hx]

/-- Empirical $L^p$–$L^q$ moment norm comparison (`\label{norm_ineq}`). -/
theorem norm_ineq {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {k : ℕ} [NeZero k] (f : Fin k → ℝ) :
    (k : ℝ)⁻¹ * ∑ i : Fin k, |f i| ^ q ≤
      (k : ℝ) ^ (q / p - 1) * ((k : ℝ)⁻¹ * ∑ i : Fin k, |f i| ^ p) ^ (q / p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsum := sum_rpow_le_rpow_sum_nonneg Finset.univ
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (f i)) p) ((one_le_div hp).mpr hpq)
  simp_rw [show ∀ i : Fin k, |f i| ^ q = (|f i| ^ p) ^ (q / p) from fun i ↦ by
    rw [← Real.rpow_mul (abs_nonneg (f i)), mul_div_cancel₀ q hp.ne']]
  have hfac : ((k : ℝ)⁻¹ * ∑ i : Fin k, |f i| ^ p) ^ (q / p) =
      (k : ℝ) ^ (-(q / p)) * (∑ i : Fin k, |f i| ^ p) ^ (q / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hk_pos.le)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le]
  have hk_pow : (k : ℝ) ^ (q / p - 1) * (k : ℝ) ^ (-(q / p)) = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_add hk_pos, show q / p - 1 + -(q / p) = -1 by ring, Real.rpow_neg_one]
  exact ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)).trans_eq
    (by rw [← hk_pow])).trans_eq (by rw [hfac]; ring)

/-- Reflection `p ↦ 1 - p` on `unitInterval`. -/
def reflectUnit (p : unitInterval) : unitInterval :=
  ⟨1 - (p : ℝ), sub_nonneg.mpr p.2.2, sub_le_self _ p.2.1⟩

/-- Unfolding lemma for `reflectUnit`. -/
theorem reflectUnit_def (p : unitInterval) :
    reflectUnit p = ⟨1 - (p : ℝ), sub_nonneg.mpr p.2.2, sub_le_self _ p.2.1⟩ := rfl

/-- Real coercion of `reflectUnit`. -/
@[simp, grind =]
theorem reflectUnit_coe (p : unitInterval) : (reflectUnit p : ℝ) = 1 - (p : ℝ) := rfl

/-- `reflectUnit` is an involution. -/
@[simp] theorem reflectUnit_reflectUnit (p : unitInterval) : reflectUnit (reflectUnit p) = p := by
  ext; simp

/-- Continuity of `reflectUnit`. -/
theorem continuous_reflectUnit : Continuous reflectUnit :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

/-- Measurability of `reflectUnit`. -/
theorem measurable_reflectUnit : Measurable reflectUnit := continuous_reflectUnit.measurable

/-- `reflectUnit` is an isometry of `unitInterval`. -/
theorem isometry_reflectUnit : Isometry reflectUnit := Isometry.of_dist_eq fun p q ↦ by
  simp only [Subtype.dist_eq, Real.dist_eq, reflectUnit_coe]
  rw [show (1 - (p : ℝ)) - (1 - (q : ℝ)) = -((p : ℝ) - (q : ℝ)) by ring, abs_neg]

/-- Reflection `π ↦ reflectUnit_* π` on mixing distributions. -/
def reflectMixing (π : MixingDist) : MixingDist := π.map reflectUnit

/-- Unfolding lemma for `reflectMixing`. -/
theorem reflectMixing_def (π : MixingDist) : reflectMixing π = π.map reflectUnit := rfl

/-- Underlying measure of `reflectMixing π`. -/
@[simp, grind =]
theorem reflectMixing_coe (π : MixingDist) :
    (reflectMixing π : Measure unitInterval) = (π : Measure unitInterval).map reflectUnit := rfl

/-- `reflectMixing` is an involution. -/
@[simp]
theorem reflectMixing_reflectMixing (π : MixingDist) : reflectMixing (reflectMixing π) = π := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [reflectMixing_coe, reflectMixing_coe,
    Measure.map_map measurable_reflectUnit measurable_reflectUnit,
    show reflectUnit ∘ reflectUnit = id from funext reflectUnit_reflectUnit, Measure.map_id]

/-- Reflection of `diracMixing p₀` is `diracMixing (reflectUnit p₀)`. -/
@[simp]
theorem reflectMixing_dirac (p₀ : unitInterval) :
    reflectMixing (diracMixing p₀) = diracMixing (reflectUnit p₀) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [reflectMixing_coe, diracMixing_coe, diracMixing_coe,
    Measure.map_dirac' measurable_reflectUnit p₀]

/-- `muVal` is invariant under `reflectUnit`. -/
theorem muVal_reflectUnit (p : unitInterval) :
    muVal (reflectUnit p : ℝ) = muVal (p : ℝ) := by rw [reflectUnit_coe, muVal_one_sub]

/-- Reflection reverses expected fingerprints: `b_{j,t}(reflectMixing π) = b_{t-j,t}(π)`. -/
theorem expectedFingerprint_reflectMixing {t j : ℕ} (hj : j ≤ t) (π : MixingDist) :
    expectedFingerprint t (reflectMixing π) j = expectedFingerprint t π (t - j) := by
  rw [expectedFingerprint_def, reflectMixing_coe,
    integral_map measurable_reflectUnit.aemeasurable
      (by simp_rw [bernsteinBasis_apply]; fun_prop :
        Continuous fun p : unitInterval ↦ bernsteinBasis t j (p : ℝ)).aestronglyMeasurable,
    expectedFingerprint_def]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Function.comp_apply]
  rw [reflectUnit_coe, bernsteinBasis_apply, bernsteinBasis_apply, Nat.choose_symm hj,
    Nat.sub_sub_self hj, show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring]; ring

/-- Marginal law under `reflectMixing π` is the pushforward along `k ↦ t - k`. -/
theorem marginalMeasure_reflectMixing (t : ℕ) (π : MixingDist) :
    marginalMeasure t (reflectMixing π) = (marginalMeasure t π).map (fun k ↦ t - k) := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
    ← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t (reflectMixing π)) {j}),
    ← measureReal_def, marginalMeasure_real_singleton]
  by_cases hj : j ≤ t
  · rw [expectedFingerprint_reflectMixing hj π, ← marginalMeasure_real_singleton t π (t - j),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t π) {t - j})]
    refine measure_congr ?_; filter_upwards [ae_le_marginalMeasure t π] with k hk
    simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
  · rw [expectedFingerprint_of_gt (Nat.lt_of_not_le hj), ENNReal.ofReal_zero]; symm
    refine measure_mono_null (fun k hk ↦ ?_) (ae_iff.mp (ae_le_marginalMeasure t π))
    change t - k = j at hk; change ¬ (k ≤ t); omega

/-- Product marginal law under `reflectMixing π` is the coordinatewise pushforward. -/
theorem iidMarginalMeasure_reflectMixing (n t : ℕ) (π : MixingDist) :
    iidMarginalMeasure n t (reflectMixing π) =
      (iidMarginalMeasure n t π).map (fun x i ↦ t - x i) := by
  rw [iidMarginalMeasure_def, iidMarginalMeasure_def,
    Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable]
  simp_rw [marginalMeasure_reflectMixing]

private lemma measurableEmbedding_reflectUnit : MeasurableEmbedding reflectUnit :=
  ⟨Function.LeftInverse.injective reflectUnit_reflectUnit, measurable_reflectUnit, fun {s} hs ↦
    (show reflectUnit '' s = reflectUnit ⁻¹' s from by ext x; exact
      ⟨fun ⟨_, hy, hyx⟩ ↦ by rw [← hyx, Set.mem_preimage, reflectUnit_reflectUnit]; exact hy,
       fun hx ↦ ⟨reflectUnit x, hx, reflectUnit_reflectUnit x⟩⟩) ▸ measurable_reflectUnit hs⟩

/-- Reflection is an isometry for `w1Dist`. -/
theorem w1Dist_reflectMixing (π₁ π₀ : MixingDist) :
    w1Dist (reflectMixing π₁) (reflectMixing π₀) = w1Dist π₁ π₀ := by
  rw [w1Dist_def, w1Dist_def, reflectMixing_coe, reflectMixing_coe]
  exact congrArg ENNReal.toReal (TauCeti.wassersteinEDist_map_eq (p := 1)
    measurableEmbedding_reflectUnit isometry_reflectUnit _ _)

private lemma localMinimaxRisk_reflect_dirac_le (n t : ℕ) (α : ℝ) (p₀ : unitInterval) (ε : ℝ) :
    localMinimaxRisk n t α (diracMixing (reflectUnit p₀)) ε ≤
      localMinimaxRisk n t α (diracMixing p₀) ε := by
  let R : (Fin n → ℕ) → (Fin n → ℕ) := fun x i ↦ t - x i
  have hmap (π : MixingDist) (ψ : (Fin n → ℕ) → Bool) (b : Bool) :
      (iidMarginalMeasure n t (reflectMixing π)).real {x | ψ x = b} =
        (iidMarginalMeasure n t π).real {x | ψ (R x) = b} := by
    rw [iidMarginalMeasure_reflectMixing, measureReal_def,
      Measure.map_apply Measurable.of_discrete {x : Fin n → ℕ | ψ x = b}.to_countable.measurableSet,
      ← measureReal_def]; rfl
  have hRR (π : MixingDist) (ψ : (Fin n → ℕ) → Bool) (b : Bool) :
      (iidMarginalMeasure n t π).real {x | ψ (R (R x)) = b} =
        (iidMarginalMeasure n t π).real {x | ψ x = b} :=
    (measureReal_def _ _).trans ((congrArg ENNReal.toReal (measure_congr (by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_le_iidMarginalMeasure n t π i] with x hx
      rw [show R (R x) = x from funext fun i ↦ Nat.sub_sub_self (hx i)]))).trans
      (measureReal_def _ _).symm)
  by_cases hα : 0 ≤ α
  · refine le_csInf ⟨_, _, validTest_false {diracMixing p₀} hα, rfl⟩ fun _ ⟨ψ, hψ, hr⟩ ↦ hr ▸ ?_
    have hψ' : ValidTest n t {diracMixing (reflectUnit p₀)} α (fun x ↦ ψ (R x)) := fun π₀ hπ₀ ↦ by
      rw [Set.mem_singleton_iff.mp hπ₀, ← reflectMixing_dirac, hmap, hRR]
      exact hψ (diracMixing p₀) rfl
    refine (localMinimaxRisk_le_testRisk hψ').trans
      (testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦ (hmap π ψ false).symm ▸
        le_csSup (bddAbove_testRisk_set _ _ _ _ _) ⟨reflectMixing π, by
          rwa [← w1Dist_reflectMixing (reflectMixing π) (diracMixing p₀),
            reflectMixing_reflectMixing, reflectMixing_dirac], rfl⟩)
  · have hemp (q₀ : unitInterval) : {r : ℝ | ∃ ψ : (Fin n → ℕ) → Bool,
        ValidTest n t {diracMixing q₀} α ψ ∧ r = testRisk n t ψ (diracMixing q₀) ε} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ψ hψ _; exact hα (measureReal_nonneg.trans (hψ (diracMixing q₀) rfl))
    rw [localMinimaxRisk_def, localMinimaxRisk_def, hemp, hemp]

/-- Reflection invariance of `localMinimaxRisk` at a point mass. -/
theorem localMinimaxRisk_reflect_dirac (n t : ℕ) (α : ℝ) (p₀ : unitInterval) (ε : ℝ) :
    localMinimaxRisk n t α (diracMixing (reflectUnit p₀)) ε =
      localMinimaxRisk n t α (diracMixing p₀) ε :=
  le_antisymm (localMinimaxRisk_reflect_dirac_le n t α p₀ ε) (by
    simpa [reflectUnit_reflectUnit] using
      localMinimaxRisk_reflect_dirac_le n t α (reflectUnit p₀) ε)

/-- Reflection invariance of `localCriticalSeparation` at a point mass. -/
theorem localCriticalSeparation_reflect_dirac (n t : ℕ) (α β : ℝ) (p₀ : unitInterval) :
    localCriticalSeparation n t α β (diracMixing (reflectUnit p₀)) =
      localCriticalSeparation n t α β (diracMixing p₀) := by
  simp_rw [localCriticalSeparation_def, localMinimaxRisk_reflect_dirac]

end NormIneqAndReflection

/-! ### Product Variance, Chebyshev Helpers, and $W_1(\pi, \delta_{p_0})$ -/

section ProductVarianceAndWasserstein

private lemma memLp_of_ae_le_nat {ν : Measure ℕ} [IsProbabilityMeasure ν] {t : ℕ}
    (hν : ∀ᵐ y ∂ν, y ≤ t) (g : ℕ → ℝ) (r : ℝ≥0∞) : MemLp g r ν := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ k ∈ Finset.Iic t, |g k|) ?_
  filter_upwards [hν] with y hy; rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k ↦ |g k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_Iic.mpr hy)

private lemma memLp_pi_avg {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Fin n → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] (g : α → ℝ) (hg : ∀ i, MemLp g 2 (μ i)) :
    MemLp (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)) 2 (Measure.pi μ) := by
  simpa only [Finset.sum_apply, Function.comp_apply, Function.eval] using
    (memLp_finsetSum' Finset.univ fun i _ ↦
      (hg i).comp_measurePreserving (measurePreserving_eval μ i)).const_mul (n : ℝ)⁻¹

private lemma integral_pi_avg {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Fin n → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] (g : α → ℝ) (hg : ∀ i, Integrable g (μ i)) :
    ∫ x : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)) ∂(Measure.pi μ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ y, g y ∂(μ i) := by
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ integrable_comp_eval (hg i)]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    integral_comp_eval (hg i).aestronglyMeasurable)

private lemma variance_pi_avg {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Fin n → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] (g : α → ℝ) (hg : ∀ i, MemLp g 2 (μ i)) :
    variance (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i)) (Measure.pi μ) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, variance g (μ i) := by
  rw [variance_const_mul, show (fun x : Fin n → α ↦ ∑ i : Fin n, g (x i)) =
    ∑ i : Fin n, fun x : Fin n → α ↦ g (x i) from by ext x; simp]
  exact congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (variance_sum_pi hg)

private lemma variance_abs_le_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    variance (fun x ↦ |f x|) P ≤ variance f P := by
  refine (variance_le_integral_sub_sq hf.abs |∫ y, f y ∂P|).trans
    ((integral_mono (hf.abs.sub (memLp_const _)).integrable_sq
      (hf.sub (memLp_const _)).integrable_sq fun x ↦ ?_).trans_eq
      (variance_eq_integral hf.aestronglyMeasurable.aemeasurable).symm)
  dsimp only [Pi.sub_apply, Pi.abs_apply]
  rw [← sq_abs (|f x| - |∫ y, f y ∂P|), ← sq_abs (f x - ∫ y, f y ∂P)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2

private lemma cheb_not_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : MemLp T 2 P) {q D γ : ℝ} (hD : 0 ≤ D)
    (hγ : 0 < γ) (hq : q < D / 2) (hE : D ≤ ∫ x, T x ∂P) (hV : variance T P ≤ (γ / 4) * D ^ 2) :
    P.real {x | ¬ (T x > q)} ≤ γ := by
  have hsq : Real.sqrt (variance T P / γ) ≤ D / 2 := (Real.sqrt_le_sqrt
    ((div_le_div_of_nonneg_right hV hγ.le).trans_eq (by field_simp [hγ.ne']; ring))).trans_eq
    (Real.sqrt_sq (by linarith))
  exact prob_not_gt_le_of_lt_expectation_sub hT hγ (by linarith)

/-- Closed form `W_1(π, δ_{p₀}) = ∫ |p - p₀| dπ`. -/
theorem w1Dist_dirac_eq (π : MixingDist) (p₀ : unitInterval) :
    w1Dist π (diracMixing p₀) =
      ∫ p : unitInterval, |(p : ℝ) - (p₀ : ℝ)| ∂(π : Measure unitInterval) := by
  refine le_antisymm ?_ ?_
  · rw [w1Dist_eq_iSup_lipschitzWith]
    refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; rw [diracMixing_coe, integral_dirac]
    have h1 := integrable_continuous_mixing π hf.continuous
    have h2 := integrable_continuous_mixing π
      (by fun_prop : Continuous fun p : unitInterval ↦ |(p : ℝ) - (p₀ : ℝ)|)
    have hsub : ∫ p, f p ∂(π : Measure unitInterval) - f p₀ =
        ∫ p, (f p - f p₀) ∂(π : Measure unitInterval) := by
      rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    refine hsub.trans_le ((integral_mono (h1.sub (integrable_const _))
      (h1.sub (integrable_const _)).abs fun _ ↦ le_abs_self _).trans
      (integral_mono (h1.sub (integrable_const _)).abs h2 fun p ↦ by
        simpa only [Pi.sub_apply, Pi.abs_apply, Real.dist_eq, Subtype.dist_eq, NNReal.coe_one,
          one_mul] using hf.dist_le_mul p p₀))
  · have hf : LipschitzWith 1 (fun p : unitInterval ↦ |(p : ℝ) - (p₀ : ℝ)|) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by
        simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        exact (abs_abs_sub_abs_le_abs_sub ((p : ℝ) - (p₀ : ℝ)) ((q : ℝ) - (p₀ : ℝ))).trans_eq
          (by rw [sub_sub_sub_cancel_right])
    have hdual := abs_integral_sub_integral_le_w1Dist (π₁ := π) (π₀ := diracMixing p₀) hf
    rw [diracMixing_coe, integral_dirac] at hdual
    simp only [sub_self, abs_zero, sub_zero] at hdual; exact (le_abs_self _).trans hdual

private lemma w1Dist_dirac_le_abs_centeredMoment_add (π : MixingDist) (p₀ : unitInterval) :
    w1Dist π (diracMixing p₀) ≤ |centeredMoment π (p₀ : ℝ) 1| + 4 * muVal (p₀ : ℝ) := by
  rw [w1Dist_dirac_eq]
  have ha := integrable_continuous_mixing π
    (by fun_prop : Continuous fun p : unitInterval ↦ |(p : ℝ) - (p₀ : ℝ)|)
  have hl := integrable_continuous_mixing π
    (by fun_prop : Continuous fun p : unitInterval ↦ ((p : ℝ) - (p₀ : ℝ)) ^ 1)
  by_cases hp : (p₀ : ℝ) ≤ 1 / 2
  · have hm := integral_mono ha (hl.add (integrable_const (2 * (p₀ : ℝ)))) fun p ↦ by
      dsimp only [Pi.add_apply]; rw [pow_one]
      exact abs_sub_le_iff.mpr ⟨by linarith [p₀.2.1], by linarith [p.2.1]⟩
    change _ ≤ ∫ x : unitInterval, (((x : ℝ) - (p₀ : ℝ)) ^ 1 + 2 * (p₀ : ℝ)) ∂_ at hm
    rw [integral_add hl (integrable_const _), ← centeredMoment_def, integral_const,
      probReal_univ, one_smul] at hm
    have hmu : 2 * (p₀ : ℝ) ≤ 4 * muVal (p₀ : ℝ) := by rw [muVal_apply]; nlinarith [p₀.2.1]
    linarith [le_abs_self (centeredMoment π (p₀ : ℝ) 1)]
  · push Not at hp
    have hm := integral_mono ha ((integrable_const (2 * (1 - (p₀ : ℝ)))).sub hl) fun p ↦ by
      dsimp only [Pi.sub_apply]; rw [pow_one]
      exact abs_sub_le_iff.mpr ⟨by linarith [p.2.2], by linarith [p₀.2.2]⟩
    change _ ≤ ∫ x : unitInterval, (2 * (1 - (p₀ : ℝ)) - ((x : ℝ) - (p₀ : ℝ)) ^ 1) ∂_ at hm
    rw [integral_sub (integrable_const _) hl, integral_const, probReal_univ, one_smul,
      ← centeredMoment_def] at hm
    have hmu : 2 * (1 - (p₀ : ℝ)) ≤ 4 * muVal (p₀ : ℝ) := by
      rw [muVal_apply]; nlinarith [sub_nonneg.mpr p₀.2.2]
    linarith [neg_le_abs (centeredMoment π (p₀ : ℝ) 1)]

end ProductVarianceAndWasserstein

/-! ### Simple-Null Homogeneity Tests and Separation Upper Bounds -/

section HomogeneityTestsAndUpperBounds

private lemma memLp_kravchukStat (k n t : ℕ) (π : MixingDist) (p₀ : ℝ) :
    MemLp (fun x : Fin n → ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk k (x i) p₀ t)
      2 (iidMarginalMeasure n t π) :=
  iidMarginalMeasure_def n t π ▸ memLp_pi_avg (fun y ↦ normKrawtchouk k y p₀ t)
    fun _ ↦ memLp_of_ae_le_nat (ae_le_marginalMeasure t π) _ 2

private lemma integral_kravchukStat (k : ℕ) {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    ∫ x : Fin n → ℕ, ((n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk k (x i) p₀ t)
        ∂(iidMarginalMeasure n t π) =
      ∫ y, normKrawtchouk k y p₀ t ∂(marginalMeasure t π) := by
  rw [iidMarginalMeasure_def, integral_pi_avg (fun y ↦ normKrawtchouk k y p₀ t) fun _ ↦
    (memLp_of_ae_le_nat (ae_le_marginalMeasure t π) _ 1).integrable le_rfl]
  simp [(Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n).ne']

private lemma variance_kravchukStat (k : ℕ) {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    variance (fun x : Fin n → ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk k (x i) p₀ t)
        (iidMarginalMeasure n t π) =
      (n : ℝ)⁻¹ * variance (fun y ↦ normKrawtchouk k y p₀ t) (marginalMeasure t π) := by
  rw [iidMarginalMeasure_def, variance_pi_avg (fun y ↦ normKrawtchouk k y p₀ t)
    fun _ ↦ memLp_of_ae_le_nat (ae_le_marginalMeasure t π) _ 2]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n).ne']

/-- First-order Kravchuk sample mean statistic `T_{1, p₀}(X) = n⁻¹ ∑ i, K̃_1(X_i, p₀, t)`. -/
def kravchuk1Stat (n t : ℕ) (p₀ : ℝ) (x : Fin n → ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk 1 (x i) p₀ t

/-- Unfolding lemma for `kravchuk1Stat`. -/
theorem kravchuk1Stat_def (n t : ℕ) (p₀ : ℝ) (x : Fin n → ℕ) :
    kravchuk1Stat n t p₀ x = (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk 1 (x i) p₀ t := rfl

private lemma memLp_kravchuk1Stat {n t : ℕ} (π : MixingDist) (p₀ : ℝ) :
    MemLp (kravchuk1Stat n t p₀) 2 (iidMarginalMeasure n t π) := memLp_kravchukStat 1 n t π p₀

private lemma integral_kravchuk1Stat {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    ∫ x, kravchuk1Stat n t p₀ x ∂(iidMarginalMeasure n t π) =
      ∫ y, normKrawtchouk 1 y p₀ t ∂(marginalMeasure t π) := integral_kravchukStat 1 π p₀

private lemma variance_kravchuk1Stat {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    variance (kravchuk1Stat n t p₀) (iidMarginalMeasure n t π) =
      (n : ℝ)⁻¹ * variance (fun y ↦ normKrawtchouk 1 y p₀ t) (marginalMeasure t π) :=
  variance_kravchukStat 1 π p₀

/-- Raw one-sided mean test `I(T_{1, p₀}(X) > q_α(P_{δ_{p₀}}, T_{1, p₀}))`
(`\label{eq:1stmoment_test}`). -/
def meanTestRaw (n t : ℕ) (p₀ : unitInterval) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  decide (kravchuk1Stat n t (p₀ : ℝ) x >
    quantile (iidMarginalMeasure n t (diracMixing p₀)) (kravchuk1Stat n t (p₀ : ℝ)) α)

/-- Unfolding lemma for `meanTestRaw`. -/
theorem meanTestRaw_def (n t : ℕ) (p₀ : unitInterval) (α : ℝ) (x : Fin n → ℕ) :
    meanTestRaw n t p₀ α x = decide (kravchuk1Stat n t (p₀ : ℝ) x >
      quantile (iidMarginalMeasure n t (diracMixing p₀)) (kravchuk1Stat n t (p₀ : ℝ)) α) := rfl

/-- `meanTestRaw` controls Type I error at level `α` for any `0 < α`. -/
theorem meanTestRaw_valid {n t : ℕ} (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {diracMixing p₀} α (meanTestRaw n t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Failure of `meanTestRaw` at `p₀ = 1` when `0 < α < 1`, `n ≥ 1`, `t ≥ 1`. -/
theorem meanTestRaw_risk_one_at_one {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    testRisk n t (meanTestRaw n t 1 α) (diracMixing 1) 1 = 1 := by
  have : NeZero n := ⟨by omega⟩
  have hae_const (q : unitInterval) (hq : muVal (q : ℝ) = 0) :
      kravchuk1Stat n t (1 : ℝ) =ᵐ[iidMarginalMeasure n t (diracMixing q)]
        fun _ ↦ (q : ℝ) - 1 := by
    have hE : ∫ x, kravchuk1Stat n t (1 : ℝ) x ∂(iidMarginalMeasure n t (diracMixing q)) =
        (q : ℝ) - 1 := by
      rw [integral_kravchuk1Stat, kravchuk1_expectation_marginal ht,
        centeredMoment_def, diracMixing_coe, integral_dirac, pow_one]
    have hV :
        variance (kravchuk1Stat n t (1 : ℝ)) (iidMarginalMeasure n t (diracMixing q)) = 0 := by
      rw [variance_kravchuk1Stat, marginalMeasure_dirac,
        (kravchuk1_variance_binomial ht q 1).1, hq]; simp
    filter_upwards [ae_eq_integral_of_variance_eq_zero (memLp_kravchuk1Stat _ _) hV] with x hx
    exact hx.trans hE
  have hq0 :
      quantile (iidMarginalMeasure n t (diracMixing 1)) (kravchuk1Stat n t (1 : ℝ)) α = 0 := by
    set P₀ := iidMarginalMeasure n t (diracMixing 1)
    have hT0 : kravchuk1Stat n t (1 : ℝ) =ᵐ[P₀] fun _ ↦ 0 := by
      simpa using hae_const 1 (by simp [muVal_apply])
    obtain ⟨hne, hbdd⟩ := quantile_set_nonempty_bddBelow (P := P₀) Measurable.of_discrete hα₀ hα₁
    refine le_antisymm (csInf_le hbdd ?_) (le_csInf hne fun u hu ↦ ?_)
    · have hnull : P₀ {x | kravchuk1Stat n t (1 : ℝ) x > 0} = 0 :=
        measure_mono_null (fun x (hx : kravchuk1Stat n t (1 : ℝ) x > 0) ↦ hx.ne') (ae_iff.mp hT0)
      change P₀.real {x | kravchuk1Stat n t (1 : ℝ) x > 0} ≤ α; simp [Measure.real, hnull, hα₀.le]
    · by_contra hlt; push Not at hlt
      have hfull : ({x : Fin n → ℕ | kravchuk1Stat n t (1 : ℝ) x > u}) =ᵐ[P₀] Set.univ :=
        eventuallyEqSet_univ.mpr (by filter_upwards [hT0] with x hx; linarith)
      change P₀.real _ ≤ α at hu
      rw [measureReal_def, measure_congr hfull, measure_univ, ENNReal.toReal_one] at hu; linarith
  refine le_antisymm (testRisk_le_one _ _ _ _ _) (le_csSup (bddAbove_testRisk_set _ _ _ _ _)
    ⟨diracMixing 0, by rw [w1Dist_dirac_eq, diracMixing_coe, integral_dirac]; norm_num, ?_⟩)
  have hae_acc : ({y : Fin n → ℕ | meanTestRaw n t 1 α y = false}) =ᵐ[_] Set.univ :=
    eventuallyEqSet_univ.mpr (by
      filter_upwards [hae_const 0 (by simp [muVal_apply])] with x hx
      simp only [meanTestRaw_def, Set.Icc.coe_one, hq0, decide_eq_false_iff_not, not_lt]
      linarith [show ((0 : unitInterval) : ℝ) = 0 from rfl])
  symm; rw [measureReal_def, measure_congr hae_acc, measure_univ, ENNReal.toReal_one]

/-- Repaired symmetric two-sided mean test
`I(|T_{1, p₀}(X)| > q_α(P_{δ_{p₀}}, |T_{1, p₀}|))`. -/
def meanTest (n t : ℕ) (p₀ : unitInterval) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  decide (|kravchuk1Stat n t (p₀ : ℝ) x| >
    quantile (iidMarginalMeasure n t (diracMixing p₀)) (fun y ↦ |kravchuk1Stat n t (p₀ : ℝ) y|) α)

/-- Unfolding lemma for `meanTest`. -/
theorem meanTest_def (n t : ℕ) (p₀ : unitInterval) (α : ℝ) (x : Fin n → ℕ) :
    meanTest n t p₀ α x = decide (|kravchuk1Stat n t (p₀ : ℝ) x| >
      quantile (iidMarginalMeasure n t (diracMixing p₀))
        (fun y ↦ |kravchuk1Stat n t (p₀ : ℝ) y|) α) := rfl

/-- `meanTest` controls Type I error at level `α` for any `0 < α`. -/
theorem meanTest_valid {n t : ℕ} (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {diracMixing p₀} α (meanTest n t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Second-order Kravchuk sample statistic `T_{2, p₀}(X) = n⁻¹ ∑ i, K̃_2(X_i, p₀, t)`. -/
def kravchuk2Stat (n t : ℕ) (p₀ : ℝ) (x : Fin n → ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk 2 (x i) p₀ t

/-- Unfolding lemma for `kravchuk2Stat`. -/
theorem kravchuk2Stat_def (n t : ℕ) (p₀ : ℝ) (x : Fin n → ℕ) :
    kravchuk2Stat n t p₀ x = (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk 2 (x i) p₀ t := rfl

private lemma memLp_kravchuk2Stat {n t : ℕ} (π : MixingDist) (p₀ : ℝ) :
    MemLp (kravchuk2Stat n t p₀) 2 (iidMarginalMeasure n t π) := memLp_kravchukStat 2 n t π p₀

private lemma integral_kravchuk2Stat {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    ∫ x, kravchuk2Stat n t p₀ x ∂(iidMarginalMeasure n t π) =
      ∫ y, normKrawtchouk 2 y p₀ t ∂(marginalMeasure t π) := integral_kravchukStat 2 π p₀

private lemma variance_kravchuk2Stat {n t : ℕ} [NeZero n] (π : MixingDist) (p₀ : ℝ) :
    variance (kravchuk2Stat n t p₀) (iidMarginalMeasure n t π) =
      (n : ℝ)⁻¹ * variance (fun y ↦ normKrawtchouk 2 y p₀ t) (marginalMeasure t π) :=
  variance_kravchukStat 2 π p₀

/-- Debiased $\ell_2$ homogeneity test `I(T_{2, p₀}(X) > q_α(P_{δ_{p₀}}, T_{2, p₀}))`. -/
def debiasedL2HomogTest (n t : ℕ) (p₀ : unitInterval) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  decide (kravchuk2Stat n t (p₀ : ℝ) x >
    quantile (iidMarginalMeasure n t (diracMixing p₀)) (kravchuk2Stat n t (p₀ : ℝ)) α)

/-- Unfolding lemma for `debiasedL2HomogTest`. -/
theorem debiasedL2HomogTest_def (n t : ℕ) (p₀ : unitInterval) (α : ℝ) (x : Fin n → ℕ) :
    debiasedL2HomogTest n t p₀ α x = decide (kravchuk2Stat n t (p₀ : ℝ) x >
      quantile (iidMarginalMeasure n t (diracMixing p₀)) (kravchuk2Stat n t (p₀ : ℝ)) α) := rfl

/-- `debiasedL2HomogTest` controls Type I error at level `α` for any `0 < α`. -/
theorem debiasedL2HomogTest_valid {n t : ℕ} (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {diracMixing p₀} α (debiasedL2HomogTest n t p₀ α) := fun _ hπ₀ ↦
  Set.mem_singleton_iff.mp hπ₀ ▸ quantile_test_typeI Measurable.of_discrete hα

/-- Bonferroni-combined local minimax homogeneity test (`\label{eq:max_test}`, using `meanTest`). -/
def localMinimaxTest (n t : ℕ) (p₀ : unitInterval) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  meanTest n t p₀ (α / 2) x || debiasedL2HomogTest n t p₀ (α / 2) x

/-- Unfolding lemma for `localMinimaxTest`. -/
theorem localMinimaxTest_def (n t : ℕ) (p₀ : unitInterval) (α : ℝ) (x : Fin n → ℕ) :
    localMinimaxTest n t p₀ α x =
      (meanTest n t p₀ (α / 2) x || debiasedL2HomogTest n t p₀ (α / 2) x) := rfl

/-- `localMinimaxTest` controls Type I error at level `α` for any `0 < α`. -/
theorem localMinimaxTest_valid {n t : ℕ} (p₀ : unitInterval) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {diracMixing p₀} α (localMinimaxTest n t p₀ α) := fun π₀ hπ₀ ↦ by
  rw [Set.mem_singleton_iff.mp hπ₀]
  have hsub : {x : Fin n → ℕ | localMinimaxTest n t p₀ α x = true} =
      {x | meanTest n t p₀ (α / 2) x = true} ∪
        {x | debiasedL2HomogTest n t p₀ (α / 2) x = true} := by
    ext x; simp [localMinimaxTest_def, Bool.or_eq_true]
  exact hsub ▸ (measureReal_union_le _ _).trans ((add_le_add
    (meanTest_valid p₀ (half_pos hα) (diracMixing p₀) rfl)
    (debiasedL2HomogTest_valid p₀ (half_pos hα) (diracMixing p₀) rfl)).trans_eq (add_halves α))

/-- Risk of `localMinimaxTest` is at most the risk of `meanTest` at level `α / 2`. -/
theorem testRisk_localMinimaxTest_le_meanTest (n t : ℕ) (p₀ : unitInterval) (α ε : ℝ) :
    testRisk n t (localMinimaxTest n t p₀ α) (diracMixing p₀) ε ≤
      testRisk n t (meanTest n t p₀ (α / 2)) (diracMixing p₀) ε :=
  testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦
    (measureReal_mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, localMinimaxTest_def, Bool.or_eq_false_iff] at hx
      exact hx.1).trans (le_csSup (bddAbove_testRisk_set _ _ _ _ _) ⟨π, hπ, rfl⟩)

/-- Risk of `localMinimaxTest` is at most the risk of `debiasedL2HomogTest` at level `α / 2`. -/
theorem testRisk_localMinimaxTest_le_debiasedL2HomogTest (n t : ℕ) (p₀ : unitInterval) (α ε : ℝ) :
    testRisk n t (localMinimaxTest n t p₀ α) (diracMixing p₀) ε ≤
      testRisk n t (debiasedL2HomogTest n t p₀ (α / 2)) (diracMixing p₀) ε :=
  testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦
    (measureReal_mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, localMinimaxTest_def, Bool.or_eq_false_iff] at hx
      exact hx.2).trans (le_csSup (bddAbove_testRisk_set _ _ _ _ _) ⟨π, hπ, rfl⟩)

private lemma t1_homogeneity_pointwise {n t : ℕ} [NeZero n] (ht : 1 ≤ t) {α β C ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hC8 : 8 ≤ C)
    (hCa : 4 * (1 + 1 / Real.sqrt α) < C) (hCb : 48 / β ≤ C)
    (p₀ : unitInterval) (π : MixingDist)
    (hε : C * max (muVal (p₀ : ℝ)) (1 / (n : ℝ)) ≤ ε) (hπ : ε ≤ w1Dist π (diracMixing p₀)) :
    (iidMarginalMeasure n t π).real {x | meanTest n t p₀ α x = false} ≤ β := by
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hmu_nn : 0 ≤ muVal (p₀ : ℝ) := muVal_unit_nonneg p₀
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity)
    (hε.trans' (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
  set P₀ := iidMarginalMeasure n t (diracMixing p₀); set P := iidMarginalMeasure n t π
  let T : (Fin n → ℕ) → ℝ := kravchuk1Stat n t (p₀ : ℝ)
  let tabs : (Fin n → ℕ) → ℝ := fun y ↦ |T y|
  have hT_mem₀ : MemLp T 2 P₀ := memLp_kravchuk1Stat (diracMixing p₀) (p₀ : ℝ)
  have hT_mem : MemLp T 2 P := memLp_kravchuk1Stat π (p₀ : ℝ)
  have htabs_mem₀ : MemLp tabs 2 P₀ := hT_mem₀.abs
  have hE₀_T : ∫ y, T y ∂P₀ = 0 := by
    dsimp only [T]; rw [integral_kravchuk1Stat, kravchuk1_expectation_marginal ht,
      centeredMoment_dirac_self p₀ zero_lt_one]
  have hV₀_T : variance T P₀ = muVal (p₀ : ℝ) / ((n : ℝ) * (t : ℝ)) := by
    dsimp only [T]
    rw [variance_kravchuk1Stat, marginalMeasure_dirac, kravchuk1_variance_binomial_self ht p₀]; ring
  set a₁ : ℝ := w1Dist π (diracMixing p₀); have ha₁_pos : 0 < a₁ := hε_pos.trans_le hπ
  have hmu_le_a : muVal (p₀ : ℝ) ≤ a₁ / C := (le_div_iff₀ hC_pos).mpr
    (by linarith [(mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hε])
  have hinv_le_a : 1 / (n : ℝ) ≤ a₁ / C := (le_div_iff₀ hC_pos).mpr
    (by linarith [(mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hε])
  have hq_lt : quantile P₀ tabs α < (a₁ / 2) / 2 := by
    have hq := quantile_le_expectation_add (P := P₀) (T := tabs) Measurable.of_discrete
      htabs_mem₀ hα₀ hα₁
    have hE_tabs : ∫ y, tabs y ∂P₀ ≤ Real.sqrt (muVal (p₀ : ℝ) / ((n : ℝ) * (t : ℝ))) := by
      have hv := variance_eq_sub hT_mem₀; simp only [Pi.pow_apply] at hv
      have hsq : ∫ y, tabs y ^ 2 ∂P₀ = variance T P₀ := by
        simp_rw [tabs, sq_abs]; rw [hE₀_T] at hv; linarith
      simpa only [hsq, hV₀_T] using integral_le_sqrt_integral_sq htabs_mem₀ (fun _ ↦ abs_nonneg _)
    have hsqrt_v : Real.sqrt (variance tabs P₀ / α) ≤
        (1 / Real.sqrt α) * Real.sqrt (muVal (p₀ : ℝ) / ((n : ℝ) * (t : ℝ))) :=
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        ((variance_abs_le_variance hT_mem₀).trans_eq hV₀_T) hα₀.le)).trans_eq
        (by rw [Real.sqrt_div (div_nonneg hmu_nn (mul_pos hn_pos ht_pos).le) α]; ring)
    have hnt_le : Real.sqrt (muVal (p₀ : ℝ) / ((n : ℝ) * (t : ℝ))) ≤ a₁ / C :=
      (Real.sqrt_le_sqrt (((div_le_div_of_nonneg_left hmu_nn hn_pos (le_mul_of_one_le_right
        hn_pos.le (by exact_mod_cast ht))).trans_eq (div_eq_mul_one_div _ _)).trans
        ((mul_le_mul hmu_le_a hinv_le_a (by positivity) (by positivity)).trans_eq
          (sq _).symm))).trans_eq (Real.sqrt_sq (by positivity))
    have hcoef : (1 + 1 / Real.sqrt α) / C < 1 / 4 := (div_lt_div_iff₀ hC_pos (by norm_num)).mpr
      (by linarith only [hCa])
    exact (by linarith only [hq, hE_tabs, hsqrt_v] : quantile P₀ tabs α ≤
      (1 + 1 / Real.sqrt α) * Real.sqrt (muVal (p₀ : ℝ) / ((n : ℝ) * (t : ℝ)))).trans_lt
      (((mul_le_mul_of_nonneg_left hnt_le (by positivity)).trans_eq (by ring)).trans_lt
        ((mul_lt_mul_of_pos_right hcoef ha₁_pos).trans_eq (by ring)))
  have hE_tabs : a₁ / 2 ≤ ∫ x, tabs x ∂P := by
    have h4mu : 4 * muVal (p₀ : ℝ) ≤ a₁ / 2 :=
      by linarith [hmu_le_a, show a₁ / C ≤ a₁ / 8 by gcongr]
    have hE_T : ∫ x, T x ∂P = centeredMoment π (p₀ : ℝ) 1 := by
      dsimp only [T]; rw [integral_kravchuk1Stat, kravchuk1_expectation_marginal ht]
    exact ((by rw [hE_T]; linarith only [w1Dist_dirac_le_abs_centeredMoment_add π p₀, h4mu] :
      a₁ / 2 ≤ |∫ x, T x ∂P|)).trans abs_integral_le_integral_abs
  have hV_tabs : variance tabs P ≤ (β / 4) * (a₁ / 2) ^ 2 := by
    have ha_int : ∫ q : unitInterval, |(q : ℝ) - (p₀ : ℝ)| ∂(π : Measure unitInterval) = a₁ :=
      (w1Dist_dirac_eq π p₀).symm
    have hd₂_le : centeredMoment π (p₀ : ℝ) 2 ≤ a₁ := by
      rw [centeredMoment_def, ← ha_int]
      refine integral_mono (integrable_continuous_mixing π (by fun_prop))
        (integrable_continuous_mixing π (by fun_prop)) fun q ↦ ?_
      have hq1 : |(q : ℝ) - (p₀ : ℝ)| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [q.2.2, p₀.2.1], by linarith [q.2.1, p₀.2.2]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg ((q : ℝ) - (p₀ : ℝ))]
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hV_marg : variance (fun y ↦ normKrawtchouk 1 y (p₀ : ℝ) t) (marginalMeasure t π) ≤
        3 * a₁ := by
      have hmarg := kravchuk1_variance_marginal_le ht π p₀.2.1 p₀.2.2; rw [ha_int] at hmarg
      have h1 : muVal (p₀ : ℝ) / (t : ℝ) ≤ a₁ :=
        (div_le_self hmu_nn ht1).trans (hmu_le_a.trans (div_le_self ha₁_pos.le (by linarith)))
      have h3 : (1 - 1 / (t : ℝ)) * centeredMoment π (p₀ : ℝ) 2 ≤ a₁ :=
        (mul_le_mul (by linarith [show 0 ≤ 1 / (t : ℝ) by positivity]) hd₂_le
          (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one).trans (by rw [one_mul])
      linarith only [hmarg, h1, div_le_self ha₁_pos.le ht1, h3,
        sq_nonneg (centeredMoment π (p₀ : ℝ) 1)]
    have h3C : 3 / C ≤ β / 16 := by
      rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith only [(div_le_iff₀ hβ).mp hCb]
    have hV1 : variance tabs P ≤ (1 / (n : ℝ)) * (3 * a₁) :=
      (variance_abs_le_variance hT_mem).trans (by
        dsimp only [T]; rw [variance_kravchuk1Stat, one_div]
        exact mul_le_mul_of_nonneg_left hV_marg (inv_nonneg.mpr hn_pos.le))
    have hV2 : (1 / (n : ℝ)) * (3 * a₁) ≤ (3 / C) * a₁ ^ 2 :=
      (mul_le_mul_of_nonneg_right hinv_le_a (by positivity)).trans_eq (by ring)
    exact (hV1.trans (hV2.trans (mul_le_mul_of_nonneg_right h3C (sq_nonneg _)))).trans_eq (by ring)
  simpa [meanTest_def, decide_eq_false_iff_not] using
    cheb_not_gt_le hT_mem.abs (by positivity) hβ hq_lt hE_tabs hV_tabs

/-- Separation upper bound for the symmetric mean test (`\label{lemma:t1homogeneity}`). -/
theorem t1_homogeneity {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 1 ≤ t → ∀ p₀ : unitInterval,
      ∀ ε ≥ C * max (muVal (p₀ : ℝ)) (1 / (n : ℝ)),
        ValidTest n t {diracMixing p₀} α (meanTest n t p₀ α) ∧
          testRisk n t (meanTest n t p₀ α) (diracMixing p₀) ε ≤ β := by
  let C : ℝ := max 8 (max (4 * (1 + 1 / Real.sqrt α) + 1) (48 / β))
  refine ⟨C, by linarith [le_max_left 8 (max (4 * (1 + 1 / Real.sqrt α) + 1) (48 / β))],
    fun n hn t ht p₀ ε hε ↦ ⟨meanTest_valid p₀ hα₀, testRisk_le_of_forall hβ.le fun π hπ ↦ ?_⟩⟩
  have : NeZero n := ⟨by omega⟩
  exact t1_homogeneity_pointwise ht hα₀ hα₁ hβ (le_max_left _ _)
    (lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans (le_max_right _ _)) p₀ π hε hπ

private lemma kravchuk2_mu_div_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (p₀ : unitInterval)
    {C ε D : ℝ} (hC : 0 < C)
    (hε : C * (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))) ≤ ε)
    (hD : ε ^ 2 ≤ D) : muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n) ≤ D / C ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hsq := pow_le_pow_left₀ (by positivity) hε 2
  have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (muVal_unit_nonneg p₀), Real.sq_sqrt ht_pos.le,
    hn4] at hsq
  exact (le_div_iff₀ (sq_pos_of_pos hC)).mpr (by linarith only [hsq, hD])

private lemma kravchuk2_threshold_lt_half {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (p₀ : unitInterval) {α D K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hD : 0 < D) (hK : 0 < K)
    (hM : muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n) ≤ D / K ^ 2) (hKa : 4 / Real.sqrt α < K ^ 2) :
    quantile (iidMarginalMeasure n t (diracMixing p₀)) (kravchuk2Stat n t (p₀ : ℝ)) α < D / 2 := by
  have : NeZero n := ⟨by omega⟩; set P₀ := iidMarginalMeasure n t (diracMixing p₀)
  let T₂ : (Fin n → ℕ) → ℝ := kravchuk2Stat n t (p₀ : ℝ)
  have hE₀ : ∫ x, T₂ x ∂P₀ = 0 := by
    dsimp only [T₂]; rw [integral_kravchuk2Stat, kravchuk2_expectation_marginal ht,
      centeredMoment_dirac_self p₀ (by omega)]
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := (by linarith); have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmu_nn : 0 ≤ muVal (p₀ : ℝ) := muVal_unit_nonneg p₀
  have hV₀ : variance T₂ P₀ ≤ 4 * muVal (p₀ : ℝ) ^ 2 / ((n : ℝ) * (t : ℝ) ^ 2) := by
    dsimp only [T₂]
    rw [variance_kravchuk2Stat, marginalMeasure_dirac, kravchuk2_variance_binomial_self ht p₀]
    refine (show (n : ℝ)⁻¹ * (2 * muVal (p₀ : ℝ) ^ 2 / (((t : ℝ) - 1) * (t : ℝ))) =
      4 * muVal (p₀ : ℝ) ^ 2 / (2 * (n : ℝ) * ((t : ℝ) - 1) * (t : ℝ)) by
      field_simp [hn_pos.ne', ht_pos.ne', ht1_pos.ne']; ring).trans_le
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((mul_le_mul_of_nonneg_left (by nlinarith : (t : ℝ) ^ 2 ≤ 2 * ((t : ℝ) - 1) * (t : ℝ))
          hn_pos.le).trans_eq (by ring)))
  have hq := quantile_le_expectation_add (P := P₀) (T := T₂) Measurable.of_discrete
    (memLp_kravchuk2Stat (diracMixing p₀) (p₀ : ℝ)) hα₀ hα₁
  rw [hE₀, zero_add] at hq
  have hsq : variance T₂ P₀ / α ≤
      ((2 / Real.sqrt α) * (muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n))) ^ 2 :=
    (div_le_div_of_nonneg_right hV₀ hα₀.le).trans_eq (by
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hα₀.le, Real.sq_sqrt hn_pos.le]; ring)
  have hq_le : quantile P₀ T₂ α ≤ (2 / Real.sqrt α / K ^ 2) * D :=
    ((hq.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))).trans_eq (by ring)
  have hcoef : 2 / Real.sqrt α / K ^ 2 < 1 / 2 := (div_lt_div_iff₀ (sq_pos_of_pos hK)
    (by norm_num)).mpr (by linarith only [hKa, show 2 / Real.sqrt α * 2 = 4 / Real.sqrt α by ring])
  exact hq_le.trans_lt ((mul_lt_mul_of_pos_right hcoef hD).trans_eq (by ring))

private lemma kravchuk2_base_terms_le {n t : ℕ} (hn : 1 ≤ n) {μ₀ D K : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hD : 0 < D) (hK : 1 ≤ K)
    (hM : μ₀ / ((t : ℝ) * Real.sqrt n) ≤ D / K ^ 2)
    (hN : 1 / ((t : ℝ) * Real.sqrt n) ≤ Real.sqrt D / K) :
    (n : ℝ)⁻¹ * (8 * μ₀ ^ 2 / (t : ℝ) ^ 2 + 8 * D / (t : ℝ) ^ 2 + 4 * μ₀ * D / (t : ℝ)) ≤
      (20 / K ^ 2) * D ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 / Real.sqrt n ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hn_pos)).mpr
    (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn))
  have hK4 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ 4)
  have h1 : (n : ℝ)⁻¹ * (8 * μ₀ ^ 2 / (t : ℝ) ^ 2) ≤ (8 / K ^ 2) * D ^ 2 := calc
    (n : ℝ)⁻¹ * (8 * μ₀ ^ 2 / (t : ℝ) ^ 2)
        = 8 * (μ₀ / ((t : ℝ) * Real.sqrt n)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    _ ≤ 8 * (D / K ^ 2) ^ 2 := by gcongr
    _ = (8 / K ^ 4) * D ^ 2 := by ring
    _ ≤ (8 / K ^ 2) * D ^ 2 := by gcongr
  have h2 : (n : ℝ)⁻¹ * (8 * D / (t : ℝ) ^ 2) ≤ (8 / K ^ 2) * D ^ 2 := calc
    (n : ℝ)⁻¹ * (8 * D / (t : ℝ) ^ 2)
        = 8 * (1 / ((t : ℝ) * Real.sqrt n)) ^ 2 * D := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    _ ≤ 8 * (Real.sqrt D / K) ^ 2 * D := by gcongr
    _ = (8 / K ^ 2) * D ^ 2 := by rw [div_pow (Real.sqrt D) K, Real.sq_sqrt hD.le]; ring
  have h3 : (n : ℝ)⁻¹ * (4 * μ₀ * D / (t : ℝ)) ≤ (4 / K ^ 2) * D ^ 2 := calc
    (n : ℝ)⁻¹ * (4 * μ₀ * D / (t : ℝ))
        = 4 * (μ₀ / ((t : ℝ) * Real.sqrt n)) * (1 / Real.sqrt n) * D := by
          rw [inv_eq_inv_sqrt_mul hn_pos.le]; ring
    _ ≤ 4 * (D / K ^ 2) * 1 * D := by gcongr
    _ = (4 / K ^ 2) * D ^ 2 := by ring
  exact ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)).trans_eq' (by ring)

private lemma t2_homogeneity_pointwise {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t) {α β C ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hC1 : 1 ≤ C)
    (hCa : 4 / Real.sqrt α < C ^ 2) (hCb : 124 / β ≤ C ^ 2)
    (p₀ : unitInterval) (π : MixingDist)
    (hε : C * max (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))
      (1 / Real.sqrt n) ≤ ε)
    (hπ : ε ≤ w1Dist π (diracMixing p₀)) :
    (iidMarginalMeasure n t π).real {x | debiasedL2HomogTest n t p₀ α x = false} ≤ β := by
  have : NeZero n := ⟨by omega⟩; have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hmu_nn : 0 ≤ muVal (p₀ : ℝ) := muVal_unit_nonneg p₀
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity)
    (hε.trans' (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
  set P := iidMarginalMeasure n t π; let T₂ : (Fin n → ℕ) → ℝ := kravchuk2Stat n t (p₀ : ℝ)
  set d₂ : ℝ := centeredMoment π (p₀ : ℝ) 2
  have hd₂_nn : 0 ≤ d₂ := by
    dsimp only [d₂]; rw [centeredMoment_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
  set a₁ : ℝ := ∫ q : unitInterval, |(q : ℝ) - (p₀ : ℝ)| ∂(π : Measure unitInterval)
  have ha₁_sq : a₁ ^ 2 ≤ d₂ := by
    simpa [a₁, d₂, centeredMoment_def, sq_abs] using sq_integral_le_integral_sq
      (memLp_continuous_mixing π
        (by fun_prop : Continuous fun q : unitInterval ↦ |(q : ℝ) - (p₀ : ℝ)|) 2)
  have hw1 : ε ≤ a₁ := by simpa only [a₁, ← w1Dist_dirac_eq π p₀] using hπ
  have hd₂_ge_eps : ε ^ 2 ≤ d₂ := (pow_le_pow_left₀ hε_pos.le hw1 2).trans ha₁_sq
  have hd₂_pos : 0 < d₂ := (sq_pos_of_pos hε_pos).trans_le hd₂_ge_eps
  have hM_le : muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n) ≤ d₂ / C ^ 2 :=
    kravchuk2_mu_div_le hn (by omega) p₀ hC_pos
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hε) hd₂_ge_eps
  have hN_le : 1 / (n : ℝ) ≤ d₂ / C ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hε) 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le] at hsq
    exact (le_div_iff₀ (sq_pos_of_pos hC_pos)).mpr (by linarith only [hsq, hd₂_ge_eps])
  have hq_lt := kravchuk2_threshold_lt_half hn ht p₀ hα₀ hα₁ hd₂_pos hC_pos hM_le hCa
  have hE_T₂ : ∫ x, T₂ x ∂P = d₂ := by
    dsimp only [T₂]; rw [integral_kravchuk2Stat, kravchuk2_expectation_marginal ht]
  have hV_T₂ : variance T₂ P ≤ (β / 4) * d₂ ^ 2 := by
    have hmarg := kravchuk2_variance_marginal_le ht π p₀.2.1 p₀.2.2
    have hq1 (q : unitInterval) : |(q : ℝ) - (p₀ : ℝ)| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [q.2.2, p₀.2.1], by linarith [q.2.1, p₀.2.2]⟩
    have ha₁_le : a₁ ≤ Real.sqrt d₂ := (Real.sqrt_sq (integral_nonneg fun _ ↦
      abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ha₁_sq)
    have ha₃_le :
        ∫ q : unitInterval, |(q : ℝ) - (p₀ : ℝ)| ^ 3 ∂(π : Measure unitInterval) ≤ d₂ :=
      integral_mono (integrable_continuous_mixing π (by fun_prop))
        (integrable_continuous_mixing π (by fun_prop)) fun q ↦ by
          rw [← sq_abs ((q : ℝ) - (p₀ : ℝ))]; nlinarith [abs_nonneg ((q : ℝ) - (p₀ : ℝ)), hq1 q]
    have hd₄_le : centeredMoment π (p₀ : ℝ) 4 ≤ d₂ :=
      integral_mono (integrable_continuous_mixing π (by fun_prop))
        (integrable_continuous_mixing π (by fun_prop)) fun q ↦ by
          have hsq1 : ((q : ℝ) - (p₀ : ℝ)) ^ 2 ≤ 1 :=
            (sq_abs ((q : ℝ) - (p₀ : ℝ))).symm ▸ pow_le_one₀ (abs_nonneg _) (hq1 q)
          nlinarith [sq_nonneg ((q : ℝ) - (p₀ : ℝ))]
    have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hV_marg_raw :
        variance (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t) (marginalMeasure t π) ≤
          (8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * d₂ / (t : ℝ) ^ 2 +
            4 * muVal (p₀ : ℝ) * d₂ / (t : ℝ)) +
            8 * muVal (p₀ : ℝ) * Real.sqrt d₂ / (t : ℝ) ^ 2 + (4 * d₂ / (t : ℝ) + d₂) := by
      have h1' : 4 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 ≤ 8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg (muVal (p₀ : ℝ))]) (sq_nonneg _)
      have h2' : 8 * muVal (p₀ : ℝ) * a₁ / (t : ℝ) ^ 2 ≤
          8 * muVal (p₀ : ℝ) * Real.sqrt d₂ / (t : ℝ) ^ 2 := by gcongr
      have h3' : 4 * (1 / (t : ℝ) ^ 2 + muVal (p₀ : ℝ) / (t : ℝ)) * d₂ ≤
          8 * d₂ / (t : ℝ) ^ 2 + 4 * muVal (p₀ : ℝ) * d₂ / (t : ℝ) := by
        have := div_le_div_of_nonneg_right (by linarith : 4 * d₂ ≤ 8 * d₂) (sq_nonneg (t : ℝ))
        linarith only [this, show 4 * (1 / (t : ℝ) ^ 2 + muVal (p₀ : ℝ) / (t : ℝ)) * d₂ =
          4 * d₂ / (t : ℝ) ^ 2 + 4 * muVal (p₀ : ℝ) * d₂ / (t : ℝ) by ring]
      have h4' : 4 * (∫ q : unitInterval, |(q : ℝ) - (p₀ : ℝ)| ^ 3 ∂(π : Measure unitInterval)) /
          (t : ℝ) ≤ 4 * d₂ / (t : ℝ) := by gcongr
      have h5' : (1 - 2 / (t : ℝ)) * centeredMoment π (p₀ : ℝ) 4 ≤ d₂ :=
        (mul_le_mul (by linarith [show 0 ≤ 2 / (t : ℝ) by positivity]) hd₄_le
          (integral_nonneg fun _ ↦ by positivity) zero_le_one).trans (by rw [one_mul])
      linarith only [hmarg, h1', h2', h3', h4', h5', sq_nonneg d₂]
    have hinv_t_sq : 1 / ((t : ℝ) * Real.sqrt n) ≤ Real.sqrt d₂ / C :=
      le_of_sq_le_sq (by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le, div_pow, Real.sq_sqrt hd₂_nn]
        exact (div_le_div_of_nonneg_left zero_le_one hn_pos
          (le_mul_of_one_le_left hn_pos.le (by nlinarith))).trans hN_le) (by positivity)
    have hbase := kravchuk2_base_terms_le hn hmu_nn hd₂_pos hC1 hM_le hinv_t_sq
    have hmid : (n : ℝ)⁻¹ * (8 * muVal (p₀ : ℝ) * Real.sqrt d₂ / (t : ℝ) ^ 2) ≤
        (8 / C ^ 2) * d₂ ^ 2 := by
      have hC3 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 3)
      have hmul : 8 * (muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n)) *
          (1 / ((t : ℝ) * Real.sqrt n)) * Real.sqrt d₂ ≤
          8 * (d₂ / C ^ 2) * (Real.sqrt d₂ / C) * Real.sqrt d₂ := by gcongr
      rw [show 8 * (d₂ / C ^ 2) * (Real.sqrt d₂ / C) * Real.sqrt d₂ =
        (8 / C ^ 3) * (Real.sqrt d₂ * Real.sqrt d₂ * d₂) by ring,
        Real.mul_self_sqrt hd₂_nn, ← sq] at hmul
      refine (hmul.trans (by gcongr)).trans_eq' ?_
      rw [inv_eq_inv_sqrt_mul hn_pos.le]; ring
    have htail : (n : ℝ)⁻¹ * (4 * d₂ / (t : ℝ) + d₂) ≤ (3 / C ^ 2) * d₂ ^ 2 := by
      have ht_half : 4 / (t : ℝ) ≤ 2 := by rw [div_le_iff₀ ht_pos]; linarith
      have hmul : (4 / (t : ℝ) + 1) * (1 / (n : ℝ)) * d₂ ≤ (2 + 1) * (d₂ / C ^ 2) * d₂ := by
        gcongr
      exact (hmul.trans_eq (by ring)).trans_eq' (by ring)
    have h31 : (31 / C ^ 2) * d₂ ^ 2 ≤ (β / 4) * d₂ ^ 2 := mul_le_mul_of_nonneg_right (by
      rw [div_le_div_iff₀ (sq_pos_of_pos hC_pos) (by norm_num)]
      linarith only [(div_le_iff₀ hβ).mp hCb]) (sq_nonneg _)
    have hV_split : variance T₂ P ≤
        (n : ℝ)⁻¹ * (8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * d₂ / (t : ℝ) ^ 2 +
          4 * muVal (p₀ : ℝ) * d₂ / (t : ℝ)) +
          (n : ℝ)⁻¹ * (8 * muVal (p₀ : ℝ) * Real.sqrt d₂ / (t : ℝ) ^ 2) +
          (n : ℝ)⁻¹ * (4 * d₂ / (t : ℝ) + d₂) := by
      dsimp only [T₂]; rw [variance_kravchuk2Stat]
      linarith only [mul_le_mul_of_nonneg_left hV_marg_raw (inv_nonneg.mpr hn_pos.le)]
    exact ((hV_split.trans (add_le_add (add_le_add hbase hmid) htail)).trans_eq (by ring)).trans h31
  simpa [debiasedL2HomogTest_def, decide_eq_false_iff_not] using
    cheb_not_gt_le (memLp_kravchuk2Stat π (p₀ : ℝ)) hd₂_nn hβ hq_lt hE_T₂.ge hV_T₂

/-- Separation upper bound for the debiased $\ell_2$ homogeneity test
(`\label{lemma:t2homogeneity}`). -/
theorem t2_homogeneity {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ p₀ : unitInterval,
      ∀ ε ≥ C * max (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))
          (1 / Real.sqrt n),
        ValidTest n t {diracMixing p₀} α (debiasedL2HomogTest n t p₀ α) ∧
          testRisk n t (debiasedL2HomogTest n t p₀ α) (diracMixing p₀) ε ≤ β := by
  let C : ℝ := max 1 (max (Real.sqrt (4 / Real.sqrt α) + 1) (Real.sqrt (124 / β)))
  have hCa : 4 / Real.sqrt α < C ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ 4 / Real.sqrt α)) ▸
    pow_lt_pow_left₀ (lt_of_lt_of_le (lt_add_one _)
      ((le_max_left _ _).trans (le_max_right _ _))) (Real.sqrt_nonneg _) (by norm_num)
  have hCb : 124 / β ≤ C ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ 124 / β)) ▸
    pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2
  refine ⟨C,
    by linarith [le_max_left 1 (max (Real.sqrt (4 / Real.sqrt α) + 1) (Real.sqrt (124 / β)))],
    fun n hn t ht p₀ ε hε ↦ ⟨debiasedL2HomogTest_valid p₀ hα₀,
      testRisk_le_of_forall hβ.le fun π hπ ↦
        t2_homogeneity_pointwise hn ht hα₀ hα₁ hβ (le_max_left _ _) hCa hCb p₀ π hε hπ⟩⟩

/-! ### Conditional Kernel Factorization and Truncated $T_2$ Rate (`1 / n` Floor) -/

/-- Product binomial conditional law `p ↦ ∏ᵢ Bin(t, p_i)` on `Fin n → ℕ`. -/
def condKernelProb (n t : ℕ) (p : Fin n → unitInterval) : Measure (Fin n → ℕ) :=
  Measure.pi fun i : Fin n ↦ ProbabilityTheory.binomial t (p i)

/-- Unfolding lemma for `condKernelProb`. -/
theorem condKernelProb_def (n t : ℕ) (p : Fin n → unitInterval) :
    condKernelProb n t p = Measure.pi fun i : Fin n ↦ ProbabilityTheory.binomial t (p i) := rfl

private lemma ae_le_binomial (t : ℕ) (q : unitInterval) :
    ∀ᵐ y ∂(ProbabilityTheory.binomial t q), y ≤ t :=
  marginalMeasure_dirac t q ▸ ae_le_marginalMeasure t (diracMixing q)

private lemma measurable_condKernelProb (n t : ℕ) : Measurable (condKernelProb n t) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsingle (x : Fin n → ℕ) :
      Measurable (fun p : Fin n → unitInterval ↦ condKernelProb n t p {x}) :=
    (show (fun p : Fin n → unitInterval ↦ condKernelProb n t p {x}) =
        fun p ↦ ∏ i : Fin n, binomialKernel t (p i) {x i} from by
      ext p; rw [condKernelProb_def, Measure.pi_singleton]; rfl) ▸
      Finset.measurable_prod Finset.univ fun i _ ↦
        ((Measure.measurable_coe (measurableSet_singleton _)).comp
          (binomialKernel t).measurable).comp (measurable_pi_apply i)
  have hsum : (fun p : Fin n → unitInterval ↦ condKernelProb n t p s) =
      fun p ↦ ∑' x : s, condKernelProb n t p {(x : Fin n → ℕ)} := funext fun p ↦
    (congrArg (condKernelProb n t p) (by ext y; simp : s = ⋃ x ∈ s, {x})).trans
      (measure_biUnion s.to_countable (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ measurableSet_singleton _)
  exact hsum ▸ Measurable.tsum fun x ↦ hsingle (x : Fin n → ℕ)

private lemma iidMarginalMeasure_real_eq_integral_condKernelProb (n t : ℕ) (π : MixingDist)
    (A : Set (Fin n → ℕ)) :
    (iidMarginalMeasure n t π).real A =
      ∫ p : Fin n → unitInterval, (condKernelProb n t p).real A
        ∂(Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)) := by
  classical
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let S_A : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic t).filter (· ∈ A)
  have hsplit (P : Measure (Fin n → ℕ)) [IsProbabilityMeasure P]
      (hP : ∀ᵐ x ∂P, ∀ i, x i ≤ t) : P.real A = ∑ x ∈ S_A, P.real {x} := by
    have heq : A =ᵐ[P] (S_A : Set (Fin n → ℕ)) := by
      filter_upwards [hP] with x hx; simp [S_A, Finset.mem_Iic, hx]
    have hfin : P (S_A : Set (Fin n → ℕ)) = ∑ x ∈ S_A, P {x} := by
      rw [show (S_A : Set (Fin n → ℕ)) = ⋃ x ∈ S_A, {x} from by ext; simp]
      exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        fun _ _ ↦ measurableSet_singleton _
    rw [measureReal_def, measure_congr heq, hfin, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  have hpi : (iidMarginalMeasure n t π).real A =
      ∑ x ∈ S_A, ∏ i : Fin n, expectedFingerprint t π (x i) := by
    rw [hsplit _ (ae_all_iff.mpr fun i ↦ ae_le_iidMarginalMeasure n t π i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [iidMarginalMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← measureReal_def, marginalMeasure_real_singleton]
  have hcond (p : Fin n → unitInterval) : (condKernelProb n t p).real A =
      ∑ x ∈ S_A, ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ) := by
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    rw [hsplit _ (ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((condKernelProb_def n t p ▸ (measurePreserving_eval (fun j ↦ ProbabilityTheory.binomial t
        (p j)) i).map_eq).symm ▸ ae_le_binomial t (p i)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [condKernelProb_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← measureReal_def, ← marginalMeasure_dirac, marginalMeasure_real_singleton,
        expectedFingerprint_dirac]
  have hint (x : Fin n → ℕ) :
      Integrable (fun p : Fin n → unitInterval ↦ ∏ i : Fin n, bernsteinBasis t (x i) (p i : ℝ))
        μn :=
    Integrable.fin_nat_prod fun i ↦ integrable_continuous_mixing π
      ((bernsteinPolynomial ℝ t (x i)).continuous.comp continuous_subtype_val)
  simp_rw [hcond]
  rw [hpi, integral_finsetSum S_A fun x _ ↦ hint x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦ (π : Measure unitInterval))
    fun i q ↦ bernsteinBasis t (x i) (q : ℝ)]
  simp_rw [expectedFingerprint_def]

private lemma kravchuk2Stat_variance_condKernelProb_le {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    (p₀ : unitInterval) (p : Fin n → unitInterval) :
    let D₂ := (n : ℝ)⁻¹ * ∑ i : Fin n, ((p i : ℝ) - (p₀ : ℝ)) ^ 2
    let D₃ := (n : ℝ)⁻¹ * ∑ i : Fin n, |(p i : ℝ) - (p₀ : ℝ)| ^ 3
    variance (kravchuk2Stat n t (p₀ : ℝ)) (condKernelProb n t p) ≤
      (n : ℝ)⁻¹ * (8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 +
        8 * D₂ / (t : ℝ) ^ 2 + 4 * muVal (p₀ : ℝ) * D₂ / (t : ℝ) + 4 * D₃ / (t : ℝ)) := by
  intro D₂ D₃; have : NeZero n := ⟨by omega⟩; have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_t : 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤ 4 / (t : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos ht_pos ht1_pos) (sq_pos_of_pos ht_pos)]; nlinarith
  have hV_eq : variance (kravchuk2Stat n t (p₀ : ℝ)) (condKernelProb n t p) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, variance (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t)
        (ProbabilityTheory.binomial t (p i)) :=
    condKernelProb_def n t p ▸ variance_pi_avg (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t)
      fun i ↦ memLp_of_ae_le_nat (ae_le_binomial t (p i)) _ 2
  have hterm (i : Fin n) :
      variance (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t) (ProbabilityTheory.binomial t (p i)) ≤
        8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 / (t : ℝ) ^ 2 +
          4 * muVal (p₀ : ℝ) * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 / (t : ℝ) +
          4 * |(p i : ℝ) - (p₀ : ℝ)| ^ 3 / (t : ℝ) := by
    have hcore :
        variance (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t) (ProbabilityTheory.binomial t (p i)) =
          4 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 * muVal (p i : ℝ) / (t : ℝ) +
            2 * muVal (p i : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
      have hv := (kravchuk2_variance_binomial_eq ht (p i) (p₀ : ℝ)).1
      have h2 : 4 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 * muVal (p i : ℝ) / (t : ℝ) +
          2 * muVal (p i : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) =
          2 * muVal (p i : ℝ) ^ 2 / ((t : ℝ) - 1) + 4 * (p₀ : ℝ) ^ 2 * (p i : ℝ) / (t : ℝ) -
            2 * (1 + 2 * (p₀ : ℝ) * (2 + (p₀ : ℝ))) * (p i : ℝ) ^ 2 / (t : ℝ) +
            8 * (1 + (p₀ : ℝ)) * (p i : ℝ) ^ 3 / (t : ℝ) - 6 * (p i : ℝ) ^ 4 / (t : ℝ) := by
        simp only [muVal_apply]; field_simp [ht_pos.ne', ht1_pos.ne']; ring
      linarith only [hv, h2]
    have hmupi_le : muVal (p i : ℝ) ≤ muVal (p₀ : ℝ) + |(p i : ℝ) - (p₀ : ℝ)| := by
      linarith only [(le_abs_self (muVal (p i : ℝ) - muVal (p₀ : ℝ))).trans
        (abs_muVal_sub_le (p i).2.1 (p i).2.2 p₀.2.1 p₀.2.2)]
    have hmupi_sq : muVal (p i : ℝ) ^ 2 ≤
        2 * muVal (p₀ : ℝ) ^ 2 + 2 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 :=
      by nlinarith only [pow_le_pow_left₀ (muVal_unit_nonneg (p i)) hmupi_le 2,
        sq_nonneg (muVal (p₀ : ℝ) - |(p i : ℝ) - (p₀ : ℝ)|), sq_abs ((p i : ℝ) - (p₀ : ℝ))]
    have ha : 4 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 * muVal (p i : ℝ) / (t : ℝ) ≤
        4 * muVal (p₀ : ℝ) * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 / (t : ℝ) +
          4 * |(p i : ℝ) - (p₀ : ℝ)| ^ 3 / (t : ℝ) := by
      have h1 : 4 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 * muVal (p i : ℝ) / (t : ℝ) ≤
          4 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 * (muVal (p₀ : ℝ) + |(p i : ℝ) - (p₀ : ℝ)|) / (t : ℝ) :=
        by gcongr
      exact h1.trans_eq (by rw [← sq_abs ((p i : ℝ) - (p₀ : ℝ))]; ring)
    have hb : 2 * muVal (p i : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤
        8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * ((p i : ℝ) - (p₀ : ℝ)) ^ 2 / (t : ℝ) ^ 2 :=
      ((by ring : 2 * muVal (p i : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) =
        (2 / ((t : ℝ) * ((t : ℝ) - 1))) * muVal (p i : ℝ) ^ 2).trans_le
        (mul_le_mul hinv_t hmupi_sq (sq_nonneg _) (by positivity))).trans_eq (by ring)
    linarith only [hcore, ha, hb]
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, variance (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t)
        (ProbabilityTheory.binomial t (p i)) ≤
      8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * D₂ / (t : ℝ) ^ 2 +
        4 * muVal (p₀ : ℝ) * D₂ / (t : ℝ) + 4 * D₃ / (t : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    dsimp only [D₂, D₃]; field_simp [hn_pos.ne', ht_pos.ne']
  rw [hV_eq, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)

private lemma prob_measure_pi_bad_latent_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (p₀ : unitInterval) (π : MixingDist) {ε : ℝ}
    (hε_lb : 2 * Real.log (2 / β) / (n : ℝ) ≤ ε) (hε_w1 : ε ≤ w1Dist π (diracMixing p₀)) :
    (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real
      {p : Fin n → unitInterval |
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((p i : ℝ) - (p₀ : ℝ)) ^ 2 < (β / 64) * ε ^ 2} ≤ β / 2 := by
  have : NeZero n := ⟨by omega⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 / β) := Real.log_pos (by rw [one_lt_div hβ₀]; linarith)
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lb
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let r : ℝ := (Real.sqrt β / 8) * Real.sqrt n * ε; have hr_pos : 0 < r := by positivity
  let S_in : Set unitInterval := {q : unitInterval | |(q : ℝ) - (p₀ : ℝ)| ≤ r}
  have hS_in_meas : MeasurableSet S_in :=
    (isClosed_le (by fun_prop : Continuous fun q : unitInterval ↦ |(q : ℝ) - (p₀ : ℝ)|)
      continuous_const).measurableSet
  let E_in : Set (Fin n → unitInterval) := Set.univ.pi fun _ : Fin n ↦ S_in
  let G_compl : Set (Fin n → unitInterval) :=
    {p | (n : ℝ)⁻¹ * ∑ i : Fin n, ((p i : ℝ) - (p₀ : ℝ)) ^ 2 < (β / 64) * ε ^ 2}
  have hr_sq : r ^ 2 / (n : ℝ) = (β / 64) * ε ^ 2 := by
    dsimp only [r]; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hβ₀.le, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; norm_num
  have hG_sub : G_compl ⊆ E_in := fun p hp ↦ by
    by_contra hp_not
    simp only [E_in, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hp_not
    obtain ⟨i, hi⟩ := hp_not
    have hsq : r ^ 2 < ((p i : ℝ) - (p₀ : ℝ)) ^ 2 := (sq_abs ((p i : ℝ) - (p₀ : ℝ))).symm ▸
      pow_lt_pow_left₀ (not_le.mp hi) hr_pos.le (by norm_num)
    have hsum_ge := Finset.single_le_sum (f := fun j : Fin n ↦ ((p j : ℝ) - (p₀ : ℝ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have havg : (β / 64) * ε ^ 2 < (n : ℝ)⁻¹ * ∑ j : Fin n, ((p j : ℝ) - (p₀ : ℝ)) ^ 2 :=
      (hr_sq.symm.trans (div_eq_inv_mul _ _)).trans_lt
        ((mul_lt_mul_of_pos_left hsq (inv_pos.mpr hn_pos)).trans_le
          (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)))
    exact not_lt.mpr havg.le hp
  set q_out : ℝ := (π : Measure unitInterval).real S_inᶜ
  set q_in : ℝ := (π : Measure unitInterval).real S_in
  have hq_sum : q_in + q_out = 1 := by
    have h := probReal_compl_eq_one_sub (μ := (π : Measure unitInterval)) hS_in_meas
    change q_out = 1 - q_in at h; linarith
  by_cases hcase : Real.log (2 / β) / (n : ℝ) ≤ q_out
  · have hE_real : μn.real E_in = q_in ^ n := by
      rw [measureReal_def, show μn E_in = ∏ _i : Fin n, (π : Measure unitInterval) S_in from
        Measure.pi_pi _ _, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]; rfl
    have h1 : q_in ≤ Real.exp (-q_out) := by linarith [Real.add_one_le_exp (-q_out)]
    have hpow : q_in ^ n ≤ Real.exp (-((n : ℝ) * q_out)) :=
      (pow_le_pow_left₀ measureReal_nonneg h1 n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hle : Real.log (2 / β) ≤ (n : ℝ) * q_out :=
      ((div_le_iff₀ hn_pos).mp hcase).trans_eq (mul_comm _ _)
    have hexp : Real.exp (-((n : ℝ) * q_out)) ≤ β / 2 :=
      (Real.exp_le_exp.mpr (by linarith only [hle]) :
        Real.exp (-((n : ℝ) * q_out)) ≤ Real.exp (-Real.log (2 / β))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    exact (measureReal_mono hG_sub).trans (hE_real.symm ▸ hpow.trans hexp)
  · push Not at hcase
    have hint_all := integrable_continuous_mixing π
      (by fun_prop : Continuous fun q : unitInterval ↦ |(q : ℝ) - (p₀ : ℝ)|)
    have hpt1 (q : unitInterval) : |(q : ℝ) - (p₀ : ℝ)| ≤ (1 : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith [q.2.2, p₀.2.1], by linarith [q.2.1, p₀.2.2]⟩
    have hout_le : ∫ q in S_inᶜ, |(q : ℝ) - (p₀ : ℝ)| ∂(π : Measure unitInterval) ≤ q_out :=
      (integral_mono hint_all.integrableOn integrableOn_const hpt1).trans_eq (by simp [q_out])
    have hin_ge : ε / 2 ≤ ∫ q in S_in, |(q : ℝ) - (p₀ : ℝ)| ∂(π : Measure unitInterval) := by
      have hq_out_lt : q_out < ε / 2 :=
        by linarith [show 2 * (Real.log (2 / β) / (n : ℝ)) ≤ ε by simpa [mul_div_assoc] using hε_lb]
      linarith only [w1Dist_dirac_eq π p₀, hε_w1, (integral_add_compl hS_in_meas hint_all).symm,
        hout_le, hq_out_lt]
    have hq_in_pos : 0 < q_in := lt_of_lt_of_le (half_pos hε_pos) (hin_ge.trans
      ((integral_mono hint_all.integrableOn integrableOn_const hpt1).trans_eq (by simp [q_in])))
    let π_in : MixingDist := ⟨ENNReal.ofReal q_in⁻¹ • (π : Measure unitInterval).restrict S_in, ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        ← ENNReal.ofReal_toReal (measure_ne_top (π : Measure unitInterval) S_in)]
      change ENNReal.ofReal q_in⁻¹ * ENNReal.ofReal q_in = 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hq_in_pos.le), inv_mul_cancel₀ hq_in_pos.ne',
        ENNReal.ofReal_one]⟩⟩
    let μ_in := Measure.pi fun _ : Fin n ↦ (π_in : Measure unitInterval)
    have hμ_in_eq : μ_in = ENNReal.ofReal (q_in⁻¹ ^ n) • μn.restrict E_in := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
        ← Set.pi_inter_distrib, Measure.pi_pi]
      simp_rw [show ∀ i : Fin n, (π_in : Measure unitInterval) (s i) =
        ENNReal.ofReal q_in⁻¹ * (π : Measure unitInterval) (s i ∩ S_in) from fun i ↦ by
          change (ENNReal.ofReal q_in⁻¹ • (π : Measure unitInterval).restrict S_in) (s i) = _
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
        ENNReal.ofReal_pow (inv_nonneg.mpr hq_in_pos.le)]
    have hG_meas : MeasurableSet G_compl :=
      (by fun_prop : Continuous fun p : Fin n → unitInterval ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((p i : ℝ) - (p₀ : ℝ)) ^ 2).measurable measurableSet_Iio
    have hμ_le_in : μn.real G_compl ≤ μ_in.real G_compl := by
      simp_rw [measureReal_def]; rw [hμ_in_eq, smul_apply, smul_eq_mul,
        Measure.restrict_apply hG_meas, Set.inter_eq_left.mpr hG_sub, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hq_in_pos.le) n)]
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg
        (one_le_pow₀ ((one_le_inv₀ hq_in_pos).mpr measureReal_le_one))
    let f : unitInterval → ℝ := fun q ↦ ((q : ℝ) - (p₀ : ℝ)) ^ 2
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    set m_f : ℝ := ∫ q : unitInterval, f q ∂(π_in : Measure unitInterval)
    have hm_f_ge : ε ^ 2 / 4 ≤ m_f := by
      have hmean_in_abs : ε / 2 ≤
          ∫ q : unitInterval, |(q : ℝ) - (p₀ : ℝ)| ∂(π_in : Measure unitInterval) := by
        rw [show (π_in : Measure unitInterval) = ENNReal.ofReal q_in⁻¹ •
          (π : Measure unitInterval).restrict S_in from rfl, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hq_in_pos.le), smul_eq_mul]
        exact hin_ge.trans (le_mul_of_one_le_left (integral_nonneg fun _ ↦ abs_nonneg _)
          ((one_le_inv₀ hq_in_pos).mpr measureReal_le_one))
      have hcs := sq_integral_le_integral_sq (memLp_continuous_mixing π_in
        (by fun_prop : Continuous fun q : unitInterval ↦ |(q : ℝ) - (p₀ : ℝ)|) 2)
      simp_rw [sq_abs] at hcs
      exact (by ring_nf : ε ^ 2 / 4 = (ε / 2) ^ 2).trans_le
        ((pow_le_pow_left₀ (half_pos hε_pos).le hmean_in_abs 2).trans hcs)
    have hm_f_pos : 0 < m_f := (by positivity : 0 < ε ^ 2 / 4).trans_le hm_f_ge
    let F : (Fin n → unitInterval) → ℝ := fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (p i)
    have hF_mem : MemLp F 2 μ_in :=
      memLp_pi_avg f fun _ ↦ memLp_continuous_mixing π_in hf_cont 2
    have hF_int : ∫ p, F p ∂μ_in = m_f := by
      dsimp only [F]; rw [integral_pi_avg f fun _ ↦ integrable_continuous_mixing π_in hf_cont]
      simp [m_f, hn_pos.ne']
    have hF_var : variance F μ_in ≤ (β / 16) * m_f ^ 2 := by
      have hV_eq : variance F μ_in = (n : ℝ)⁻¹ * variance f (π_in : Measure unitInterval) := by
        dsimp only [F]; rw [variance_pi_avg f fun _ ↦ memLp_continuous_mixing π_in hf_cont 2]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
      have hf_ae : ∀ᵐ q ∂(π_in : Measure unitInterval), f q ≤ r ^ 2 := by
        have hsupp : (π_in : Measure unitInterval) S_inᶜ = 0 := by
          change (ENNReal.ofReal q_in⁻¹ • (π : Measure unitInterval).restrict S_in) S_inᶜ = 0
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply hS_in_meas.compl,
            Set.compl_inter_self, measure_empty, mul_zero]
        filter_upwards [ae_iff.mpr hsupp] with q (hq : |(q : ℝ) - (p₀ : ℝ)| ≤ r)
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hq 2)
      have hV_in_le : variance f (π_in : Measure unitInterval) ≤ r ^ 2 * m_f := by
        have hv0 := variance_le_integral_sub_sq (memLp_continuous_mixing π_in hf_cont 2) 0
        simp only [sub_zero] at hv0
        refine hv0.trans ((integral_mono_ae ((memLp_continuous_mixing π_in hf_cont 2).integrable_sq)
          ((integrable_continuous_mixing π_in hf_cont).const_mul (r ^ 2)) ?_).trans_eq
          (integral_const_mul _ _))
        filter_upwards [hf_ae] with q hq; rw [sq]; exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      have hV1 := mul_le_mul_of_nonneg_left hV_in_le (inv_nonneg.mpr hn_pos.le)
      rw [← hV_eq, show (n : ℝ)⁻¹ * (r ^ 2 * m_f) = (r ^ 2 / n) * m_f by ring, hr_sq] at hV1
      have hV2 : (β / 64) * ε ^ 2 * m_f ≤ (β / 64) * (4 * m_f) * m_f := by
        gcongr; linarith only [hm_f_ge]
      linarith only [hV1, hV2]
    have hq_lt : (β / 64) * ε ^ 2 < m_f / 2 := by
      have hβ64 : (β / 64) * ε ^ 2 ≤ ε ^ 2 / 64 := by nlinarith [hβ₁, sq_nonneg ε]
      linarith only [hβ64, hm_f_ge, sq_pos_of_pos hε_pos]
    have hF_var' : variance F μ_in ≤ ((β / 2) / 4) * m_f ^ 2 :=
      hF_var.trans (mul_le_mul_of_nonneg_right (by linarith only [hβ₀]) (sq_nonneg _))
    exact hμ_le_in.trans ((measureReal_mono (show G_compl ⊆ {p | ¬ (F p > (β / 64) * ε ^ 2)} from
      fun p hp ↦ not_lt.mpr (by simpa only [F, f] using hp.le))).trans
      (cheb_not_gt_le hF_mem hm_f_pos.le (half_pos hβ₀) hq_lt hF_int.ge hF_var'))

private lemma t2_homogeneity_truncated_pointwise {n t : ℕ} (hn : 1 ≤ n) (ht : 2 ≤ t)
    {α β β' C ε : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ'₀ : 0 < β') (hβ'₁ : β' < 1)
    (hβ'le : β' ≤ β) (hC_log : 2 * Real.log (2 / β') ≤ C) (hC_k1 : 8 / Real.sqrt β' ≤ C)
    (hC_k2 : 1536 / (β' * Real.sqrt β') ≤ C) (hC_k3 : 16 / Real.sqrt (β' * Real.sqrt α) < C)
    (p₀ : unitInterval) (π : MixingDist) (hmu_ge : 1 / ((t : ℝ) * Real.sqrt n) ≤ muVal (p₀ : ℝ))
    (hε : C * max (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))
      (1 / (n : ℝ)) ≤ ε)
    (hπ : ε ≤ w1Dist π (diracMixing p₀)) :
    (iidMarginalMeasure n t π).real {x | debiasedL2HomogTest n t p₀ α x = false} ≤ β := by
  have : NeZero n := ⟨by omega⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hmu_nn : 0 ≤ muVal (p₀ : ℝ) := muVal_unit_nonneg p₀
  have hC_pos : 0 < C := (mul_pos zero_lt_two
    (Real.log_pos (by rw [one_lt_div hβ'₀]; linarith))).trans_le hC_log
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity)
    (hε.trans' (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le))
  let A : Set (Fin n → ℕ) := {x | debiasedL2HomogTest n t p₀ α x = false}
  let D₂ : (Fin n → unitInterval) → ℝ :=
    fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((p i : ℝ) - (p₀ : ℝ)) ^ 2
  let G : Set (Fin n → unitInterval) := {p | (β' / 64) * ε ^ 2 ≤ D₂ p}
  have hG_meas : MeasurableSet G := (by fun_prop : Continuous D₂).measurable measurableSet_Ici
  let μn := Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)
  let φ : (Fin n → unitInterval) → ℝ := fun p ↦ (condKernelProb n t p).real A
  have hφ_bd : ∀ p, |φ p| ≤ 1 := fun p ↦ by
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hφ_int : Integrable φ μn := Integrable.of_bound (ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe A.to_countable.measurableSet).comp
      (measurable_condKernelProb n t))).aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bd p)
  have hbad : μn.real Gᶜ ≤ β' / 2 := by
    rw [show Gᶜ = {p | D₂ p < (β' / 64) * ε ^ 2} by ext p; simp [G]]
    exact prob_measure_pi_bad_latent_le hn hβ'₀ hβ'₁ p₀ π
      ((by ring_nf : 2 * Real.log (2 / β') / (n : ℝ) =
        (2 * Real.log (2 / β')) * (1 / (n : ℝ))).trans_le
        ((mul_le_mul_of_nonneg_right hC_log (by positivity)).trans
          (hε.trans' (mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le)))) hπ
  let K : ℝ := C * Real.sqrt β' / 8
  have hK_ge1 : 1 ≤ K := by
    rw [show K = C * Real.sqrt β' / 8 from rfl, le_div_iff₀ (by norm_num), one_mul]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ'₀)).mp hC_k1
  have hK_pos : 0 < K := by linarith
  have hK_beta : 192 / β' ≤ K := (div_le_div_iff₀ hβ'₀ (by norm_num)).mpr
    (by linarith only [(div_le_iff₀ (mul_pos hβ'₀ (Real.sqrt_pos.mpr hβ'₀))).mp hC_k2])
  have hK_alpha : 4 / Real.sqrt α < K ^ 2 := by
    have h2 : 2 / Real.sqrt (Real.sqrt α) < K := (show 16 / Real.sqrt (β' * Real.sqrt α) *
      Real.sqrt β' / 8 = 2 / Real.sqrt (Real.sqrt α) by
      rw [Real.sqrt_mul hβ'₀.le]; field_simp [(Real.sqrt_pos.mpr hβ'₀).ne']; norm_num) ▸
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hC_k3 (Real.sqrt_pos.mpr hβ'₀))
      (by norm_num : (0 : ℝ) < 8)
    have hsq := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg α)] at hsq; linarith only [hsq]
  have hgood : ∀ p ∈ G, φ p ≤ β' / 2 := by
    intro p hp; change (β' / 64) * ε ^ 2 ≤ D₂ p at hp
    have : IsProbabilityMeasure (condKernelProb n t p) := by rw [condKernelProb_def]; infer_instance
    have hT₂_mem : MemLp (kravchuk2Stat n t (p₀ : ℝ)) 2 (condKernelProb n t p) :=
      condKernelProb_def n t p ▸ memLp_pi_avg (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t)
        fun i ↦ memLp_of_ae_le_nat (ae_le_binomial t (p i)) _ 2
    have hE_cond : ∫ x, kravchuk2Stat n t (p₀ : ℝ) x ∂(condKernelProb n t p) = D₂ p := by
      rw [show (fun x ↦ kravchuk2Stat n t (p₀ : ℝ) x) =
          fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, normKrawtchouk 2 (x i) (p₀ : ℝ) t from rfl,
        condKernelProb_def, integral_pi_avg (fun y ↦ normKrawtchouk 2 y (p₀ : ℝ) t)
          fun i ↦ (memLp_of_ae_le_nat (ae_le_binomial t (p i)) _ 1).integrable le_rfl]
      exact congrArg ((n : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun i _ ↦ kravchuk2_expectation_binomial ht (p i) (p₀ : ℝ))
    have hD₂_pos : 0 < D₂ p := lt_of_lt_of_le (by positivity) hp
    have hM_le_D₂ : muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n) ≤ D₂ p / K ^ 2 := by
      have hM0 := kravchuk2_mu_div_le hn (by omega) p₀ hC_pos
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hε) le_rfl
      have hM1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hC_pos)).mp hM0)
        (by positivity : 0 ≤ β' / 64)
      have hkeq : K ^ 2 = (β' / 64) * C ^ 2 := by
        dsimp only [K]; rw [div_pow, mul_pow, Real.sq_sqrt hβ'₀.le]; ring
      exact (le_div_iff₀ (sq_pos_of_pos hK_pos)).mpr (by rw [hkeq]; linarith only [hM1, hp])
    have hq_lt := kravchuk2_threshold_lt_half hn ht p₀ hα₀ hα₁ hD₂_pos hK_pos hM_le_D₂ hK_alpha
    have hinv_t : 1 / ((t : ℝ) * Real.sqrt n) ≤ Real.sqrt (D₂ p) / K := by
      have hKeq : (Real.sqrt (D₂ p) / K) ^ 2 = D₂ p / K ^ 2 := by
        rw [div_pow (Real.sqrt (D₂ p)) K, Real.sq_sqrt hD₂_pos.le]
      have hsq : (1 / ((t : ℝ) * Real.sqrt n)) ^ 2 ≤ (Real.sqrt (D₂ p) / K) ^ 2 :=
        ((sq (1 / ((t : ℝ) * Real.sqrt n))).symm ▸
          mul_le_mul_of_nonneg_right hmu_ge (by positivity)).trans
          ((show muVal (p₀ : ℝ) * (1 / ((t : ℝ) * Real.sqrt n)) =
            muVal (p₀ : ℝ) / ((t : ℝ) * Real.sqrt n) by ring).trans_le
            (hM_le_D₂.trans_eq hKeq.symm))
      exact le_of_sq_le_sq hsq (by positivity)
    have hV_le : variance (kravchuk2Stat n t (p₀ : ℝ)) (condKernelProb n t p) ≤
        ((β' / 2) / 4) * D₂ p ^ 2 := by
      let D₃ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, |(p i : ℝ) - (p₀ : ℝ)| ^ 3
      have hbase := kravchuk2Stat_variance_condKernelProb_le hn ht p₀ p
      change variance (kravchuk2Stat n t (p₀ : ℝ)) (condKernelProb n t p) ≤
        (n : ℝ)⁻¹ * (8 * muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 + 8 * D₂ p / (t : ℝ) ^ 2 +
          4 * muVal (p₀ : ℝ) * D₂ p / (t : ℝ) + 4 * D₃ / (t : ℝ)) at hbase
      have hD₃_le : D₃ ≤ Real.sqrt n * D₂ p * Real.sqrt (D₂ p) := by
        have hni := norm_ineq (p := 2) (q := 3) (by norm_num) (by norm_num)
          (fun i : Fin n ↦ (p i : ℝ) - (p₀ : ℝ))
        simp_rw [show ∀ u : ℝ, |u| ^ (3 : ℝ) = |u| ^ 3 from fun u ↦ by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
          show ∀ u : ℝ, |u| ^ (2 : ℝ) = u ^ 2 from fun u ↦ by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]] at hni
        change D₃ ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 1) * (D₂ p) ^ ((3 : ℝ) / 2) at hni
        rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add hD₂_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hni
        exact hni.trans_eq (mul_assoc _ _ _).symm
      have h3terms := kravchuk2_base_terms_le hn hmu_nn hD₂_pos hK_ge1 hM_le_D₂ hinv_t
      have hK2 : K ≤ K ^ 2 := by nlinarith only [hK_ge1]
      have h20K : (20 / K ^ 2) * D₂ p ^ 2 ≤ (20 / K) * D₂ p ^ 2 := by gcongr
      have hterm4 : (n : ℝ)⁻¹ * (4 * D₃ / (t : ℝ)) ≤ (4 / K) * D₂ p ^ 2 := by
        have hmul : 4 * (D₂ p * Real.sqrt (D₂ p)) * (1 / ((t : ℝ) * Real.sqrt n)) ≤
            4 * (D₂ p * Real.sqrt (D₂ p)) * (Real.sqrt (D₂ p) / K) := by gcongr
        rw [show 4 * (D₂ p * Real.sqrt (D₂ p)) * (Real.sqrt (D₂ p) / K) =
          (4 / K) * (D₂ p * (Real.sqrt (D₂ p) * Real.sqrt (D₂ p))) by ring,
          Real.mul_self_sqrt hD₂_pos.le, ← sq] at hmul
        refine ((by gcongr : (n : ℝ)⁻¹ * (4 * D₃ / (t : ℝ)) ≤
          (n : ℝ)⁻¹ * (4 * (Real.sqrt n * D₂ p * Real.sqrt (D₂ p)) / (t : ℝ))).trans_eq ?_).trans
          hmul
        rw [inv_eq_inv_sqrt_mul hn_pos.le]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', ht_pos.ne']
      have h24' : 24 / K ≤ (β' / 2) / 4 := by
        rw [div_div, div_le_div_iff₀ hK_pos (by norm_num)]
        linarith only [(div_le_iff₀ hβ'₀).mp hK_beta]
      exact (hbase.trans_eq (by ring)).trans ((add_le_add (h3terms.trans h20K) hterm4).trans
        ((by ring : (20 / K) * D₂ p ^ 2 + (4 / K) * D₂ p ^ 2 = (24 / K) * D₂ p ^ 2) ▸
          mul_le_mul_of_nonneg_right h24' (sq_nonneg _)))
    simpa only [φ, A, debiasedL2HomogTest_def, decide_eq_false_iff_not] using
      cheb_not_gt_le hT₂_mem hD₂_pos.le (half_pos hβ'₀) hq_lt hE_cond.ge hV_le
  have hG_int : ∫ p in G, φ p ∂μn ≤ (β' / 2) * μn.real G :=
    (setIntegral_mono_on hφ_int.integrableOn integrableOn_const hG_meas hgood).trans_eq
      (by simp [mul_comm])
  have hGc_int : ∫ p in Gᶜ, φ p ∂μn ≤ μn.real Gᶜ :=
    (setIntegral_mono_on hφ_int.integrableOn integrableOn_const hG_meas.compl
      fun p _ ↦ (le_abs_self (φ p)).trans (hφ_bd p)).trans_eq (by simp)
  exact (((iidMarginalMeasure_real_eq_integral_condKernelProb n t π A).trans
    (integral_add_compl hG_meas hφ_int).symm ▸ add_le_add hG_int hGc_int).trans
    (add_le_add (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)) hbad)).trans
    (by linarith only [hβ'le])

/-- Sharpened upper bound for `debiasedL2HomogTest` replacing the `1 / √n` floor by `1 / n`
under `1 / (t * √n) ≤ μ_{p₀}`. -/
theorem t2_homogeneity_truncated_p {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, 2 ≤ t → ∀ p₀ : unitInterval,
      1 / ((t : ℝ) * Real.sqrt n) ≤ muVal (p₀ : ℝ) →
      ∀ ε ≥ C * max (Real.sqrt (muVal (p₀ : ℝ)) / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))
          (1 / (n : ℝ)),
        testRisk n t (debiasedL2HomogTest n t p₀ α) (diracMixing p₀) ε ≤ β := by
  let β' : ℝ := min β (1 / 2)
  have hβ'₀ : 0 < β' := lt_min hβ (by norm_num)
  let C : ℝ := max (2 * Real.log (2 / β')) (max (8 / Real.sqrt β')
    (max (1536 / (β' * Real.sqrt β')) (16 / Real.sqrt (β' * Real.sqrt α) + 1)))
  have hC_log : 2 * Real.log (2 / β') ≤ C := le_max_left _ _
  have hC_pos : 0 < C := (mul_pos zero_lt_two
    (Real.log_pos (by rw [one_lt_div hβ'₀]; linarith [min_le_right β (1 / 2)]))).trans_le hC_log
  refine ⟨C, hC_pos, fun n hn t ht p₀ hmu_ge ε hε ↦ testRisk_le_of_forall hβ.le fun π hπ ↦
    t2_homogeneity_truncated_pointwise hn ht hα₀ hα₁ hβ'₀
      ((min_le_right β (1 / 2)).trans_lt (by norm_num)) (min_le_left _ _) hC_log
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (lt_of_lt_of_le (by linarith)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      p₀ π hmu_ge hε hπ⟩

end HomogeneityTestsAndUpperBounds

end

end Papers.arxiv_2504_13977
