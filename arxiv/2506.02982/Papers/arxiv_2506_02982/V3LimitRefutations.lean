module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.RayleighAndProbRefutations
public import Papers.arxiv_2506_02982.LukasiewiczAndHermite
public import Papers.arxiv_2506_02982.UnboundedBridges
public import Papers.arxiv_2506_02982.V3UpdatesAndLimits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# v3 Limit Repairs and Refutations (`eq:limdesire`, `eq:getorder3He`, `eq:ucond`)

Formalizes the v3 limit refutations and repairs from Sections 1, 4.1, 5.6, and 6.2 of
Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`, `rhbridge.tex`), using
standard Lean axioms: `eq_limdesire_literal_false`, `eq_limdesire_repaired`,
`theorem_rayleighperiodic_dyck_repaired`, `eq_getorder3He_v3_false_dyck`,
`eq_getorder3He_v3_false_probMotzkin`, `eq_getorder3He_poly_ne_eq_getorder3`,
`dyck_unbounded_sqrt2pin_expansion_false`, and `eq_ucond_order_false_probMotzkin`.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators
open Finset Filter
open Real (sqrt exp log cos sin)
open MeasureTheory (AEStronglyMeasurable Integrable IntegrableOn volume)

/-! ### Section 0: Walk Characterizations, Scaling, and Binomial Helpers -/

private lemma dyckProbWalk_data :
    dyckProbWalk.c = 1 ∧ dyckProbWalk.d = 1 ∧ dyckProbWalk.jumpRange = {-1, 0, 1} ∧
      ∀ j : ℤ, dyckProbWalk.weight j = if j = -1 ∨ j = 1 then (1 : ℚ) / 2 else 0 := by
  have ⟨_, hper, hred, hprob, hder1, hder2⟩ := dyckProbWalk_standing_hypotheses
  have hw0 : dyckProbWalk.weight 0 = 0 := by
    by_contra hne; have hadm := dyckProbWalk.admitsPeriod_fundamentalPeriod
    rw [hper, dyckProbWalk.admitsPeriod_iff] at hadm
    have h2c : (2 : ℤ) ∣ (dyckProbWalk.c : ℤ) := by
      simpa using hadm.2 0 (dyckProbWalk.mem_jumpSet_iff.mpr
        (lt_of_le_of_ne (dyckProbWalk.weight_nonneg 0) (Ne.symm hne)))
    have hdvd : 2 ∣ dyckProbWalk.jumpSet.gcd Int.natAbs := dvd_gcd fun j hj =>
      Int.ofNat_dvd_left.mp (by simpa using dvd_sub (hadm.2 j hj) h2c)
    rw [dyckProbWalk.isReduced_iff.mp hred] at hdvd; omega
  have hsq : ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) * (j : ℝ) ^ 2 = 1 := by
    rw [← hder2, ← add_zero (dyckProbWalk.deriv2PReal 1), ← hder1, dyckProbWalk.deriv2PReal_def,
      dyckProbWalk.derivPReal_def, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [one_zpow, mul_one]; ring
  have hterm0 := (sum_eq_zero_iff_of_nonneg (s := dyckProbWalk.jumpRange.erase 0)
    (f := fun j : ℤ => (dyckProbWalk.weight j : ℝ) * ((j : ℝ) ^ 2 - 1)) fun j hj => mul_nonneg
    (Rat.cast_nonneg.mpr (dyckProbWalk.weight_nonneg j)) (sub_nonneg.mpr (by
      have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs (mem_erase.mp hj).1
      rw [← sq_abs (j : ℝ)]; nlinarith))).mp (by
    have h0m : (0 : ℤ) ∈ dyckProbWalk.jumpRange := by
      rw [dyckProbWalk.mem_jumpRange_iff]; have := dyckProbWalk.hc; have := dyckProbWalk.hd; omega
    have hf : ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) * ((j : ℝ) ^ 2 - 1) =
        0 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hsq, (by
        exact_mod_cast dyckProbWalk.isProbabilityWalk_iff.mp hprob :
        ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) = 1), sub_self]
    rw [← add_sum_erase dyckProbWalk.jumpRange _ h0m] at hf; simpa [hw0] using hf)
  have hw_only (j : ℤ) (h1 : j ≠ -1) (h2 : j ≠ 1) : dyckProbWalk.weight j = 0 := by
    by_cases hj0 : j = 0; · exact hj0 ▸ hw0
    by_cases hmem : j ∈ dyckProbWalk.jumpRange
    · have hpos : (0 : ℝ) < (j : ℝ) ^ 2 - 1 := sub_pos.mpr (by
        rcases (by omega : j ≤ -2 ∨ 2 ≤ j) with hj | hj <;>
          exact_mod_cast (by nlinarith : (1 : ℤ) < j ^ 2))
      exact_mod_cast (mul_eq_zero.mp (hterm0 j (mem_erase.mpr ⟨hj0, hmem⟩))).resolve_right hpos.ne'
    · rw [dyckProbWalk.mem_jumpRange_iff] at hmem; push Not at hmem
      exact if hlt : j < -(dyckProbWalk.c : ℤ) then dyckProbWalk.weight_eq_zero_of_lt j hlt
        else dyckProbWalk.weight_eq_zero_of_gt j (hmem (not_lt.mp hlt))
  have hc1 : dyckProbWalk.c = 1 := by
    have := dyckProbWalk.weight_neg_c_pos; have := dyckProbWalk.hc; by_contra hne
    linarith [hw_only (-(dyckProbWalk.c : ℤ)) (by omega) (by omega)]
  have hd1 : dyckProbWalk.d = 1 := by
    have := dyckProbWalk.weight_d_pos; have := dyckProbWalk.hd; by_contra hne
    linarith [hw_only (dyckProbWalk.d : ℤ) (by omega) (by omega)]
  have hjr : dyckProbWalk.jumpRange = {-1, 0, 1} := by
    rw [dyckProbWalk.jumpRange_def, hc1, hd1]; decide
  have hp : (dyckProbWalk.weight (-1) : ℝ) + (dyckProbWalk.weight 1 : ℝ) = 1 := by
    have h := dyckProbWalk.isProbabilityWalk_iff.mp hprob
    rw [hjr, sum_insert (by decide), sum_insert (by decide), sum_singleton, hw0, zero_add] at h
    exact_mod_cast h
  have hd : -(dyckProbWalk.weight (-1) : ℝ) + (dyckProbWalk.weight 1 : ℝ) = 0 := by
    have h := hder1; rw [dyckProbWalk.derivPReal_def, hjr, sum_insert (by decide),
      sum_insert (by decide), sum_singleton] at h; simpa [hw0] using h
  refine ⟨hc1, hd1, hjr, fun j => ?_⟩; split_ifs with h
  · rcases h with rfl | rfl <;> exact Rat.cast_injective (α := ℝ) (by push_cast; linarith)
  · push Not at h; exact hw_only j h.1 h.2

private lemma walkWeight_scale_counts (W₁ W₂ : DirectedWalk) (hr : W₁.jumpRange = W₂.jumpRange)
    (c : ℚ) (hc : (c : ℝ) ≠ 0) (hw : ∀ j, W₁.weight j = W₂.weight j / c) (h : ℝ) (n : ℕ) :
    W₁.unboundedBridgeCount n = W₂.unboundedBridgeCount n / c ^ n ∧
      W₁.bridgeExceedanceProb h n = W₂.bridgeExceedanceProb h n := by
  classical
  let e : (Fin n → W₁.jumpRange) ≃ (Fin n → W₂.jumpRange) := Equiv.piCongrRight fun _ =>
    ⟨fun x => ⟨x.1, hr ▸ x.2⟩, fun x => ⟨x.1, hr.symm ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hes (s) (i) : (e s i).1 = (s i).1 := rfl
  have hwt (s) : W₁.walkWeight s = W₂.walkWeight (e s) / c ^ n := by
    rw [W₁.walkWeight_def, W₂.walkWeight_def, prod_congr rfl fun i _ => hw (s i).1,
      prod_div_distrib, prod_const, card_univ, Fintype.card_fin]; simp_rw [hes]
  have hb (s) : IsBridge s ↔ IsBridge (e s) := by simp [isBridge_iff, partialSum_last, hes]
  have he (s) : ExceedsHeight h s ↔ ExceedsHeight h (e s) := by
    simp [exceedsHeight_iff, partialSum_def, hes]
  have h1 : W₁.unboundedBridgeCount n = W₂.unboundedBridgeCount n / c ^ n := by
    rw [W₁.unboundedBridgeCount_def, W₂.unboundedBridgeCount_def, sum_div]
    exact Fintype.sum_equiv e _ _ fun s => by
      by_cases hs : IsBridge s <;> simp [hs, (hb s).symm, hwt s]
  have h2 : W₁.bridgeExceedingCount h n = W₂.bridgeExceedingCount h n / c ^ n := by
    rw [W₁.bridgeExceedingCount_def, W₂.bridgeExceedingCount_def, sum_div]
    exact Fintype.sum_equiv e _ _ fun s => by
      by_cases hs : IsBridge s ∧ ExceedsHeight h s <;>
        simp [hs, (hb s).symm, (he s).symm, hwt s]
  refine ⟨h1, ?_⟩; rw [W₁.bridgeExceedanceProb_def, W₂.bridgeExceedanceProb_def, h1, h2]
  push_cast; field_simp [pow_ne_zero n hc]

private lemma dyckProbWalk_scale (h : ℝ) (n : ℕ) :
    dyckProbWalk.unboundedBridgeCount n = dyckWalk.unboundedBridgeCount n / 2 ^ n ∧
      dyckProbWalk.bridgeExceedanceProb h n = dyckWalk.bridgeExceedanceProb h n :=
  walkWeight_scale_counts dyckProbWalk dyckWalk (dyckProbWalk_data.2.2.1.trans
    dyckWalk_jumpRange.symm) 2 (by norm_num) (fun j => by
    rw [dyckProbWalk_data.2.2.2 j, dyckWalk_weight]; split_ifs <;> norm_num) h n

private lemma central_binomial_choose_mono_right (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Nat.choose (2 * m) (m + k₂) ≤ Nat.choose (2 * m) (m + k₁) := by
  induction hk with | refl => exact le_rfl | @step k _ ih =>
    refine le_trans ?_ ih; by_cases hkm : k ≤ m
    · have hs := Nat.choose_succ_right_eq (2 * m) (m + k)
      rw [show 2 * m - (m + k) = m - k by omega] at hs; rw [Nat.succ_eq_add_one, ← add_assoc]
      exact Nat.le_of_mul_le_mul_right ((by rw [hs]; exact Nat.mul_le_mul_left _ (by omega) :
        Nat.choose (2 * m) (m + k + 1) * (m + k + 1) ≤ _)) (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-! ### Section 1: Elementary Exponential, Logarithmic, and Cosine Taylor Bounds -/

private lemma nonneg_on_Icc_of_hasDeriv {u : ℝ} (hu : 0 ≤ u) {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → x ≤ u → HasDerivAt f (f' x) x)
    (hpos : ∀ x : ℝ, 0 < x → x < u → 0 ≤ f' x) : 0 ≤ f u := by
  rcases eq_or_lt_of_le hu with rfl | hp; · exact ge_of_eq hf0
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' hp (fun x hx =>
    (hd x hx.1 hx.2).continuousAt.continuousWithinAt) fun x hx => hd x hx.1.le hx.2.le
  rw [hf0, sub_zero, sub_zero, eq_div_iff hp.ne'] at hs
  rw [← hs]; exact mul_nonneg (hpos c hc.1 hc.2) hu

private lemma log_one_sub_cubic_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 / 2 - 2 * u ^ 3 / 3 ≤ log (1 - u) ∧ log (1 - u) ≤ -u - u ^ 2 / 2 := by
  have hup := nonneg_on_Icc_of_hasDeriv hu0 (f := fun x => -log (1 - x) - x - x ^ 2 / 2)
    (f' := fun x => x ^ 2 / (1 - x)) (by norm_num) (fun x _ hxu => by
      have h1x : 1 - x ≠ 0 := by linarith
      exact ((((hasDerivAt_id' x).const_sub 1).log h1x).neg.fun_sub (hasDerivAt_id' x) |>.fun_sub
        ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by field_simp [h1x]; ring))
    fun x _ hxu => div_nonneg (sq_nonneg x) (by linarith)
  have hlo := nonneg_on_Icc_of_hasDeriv hu0 (f := fun x => log (1 - x) + x + x ^ 2 / 2 +
      2 * x ^ 3 / 3) (f' := fun x => x ^ 2 * (1 - 2 * x) / (1 - x)) (by norm_num) (fun x _ hxu =>
    by have h1x : 1 - x ≠ 0 := by linarith
       exact ((((((hasDerivAt_id' x).const_sub 1).log h1x).fun_add (hasDerivAt_id' x)).fun_add
         ((hasDerivAt_pow 2 x).div_const 2)).fun_add (((hasDerivAt_pow 3 x).const_mul 2).div_const
           3)).congr_deriv (by field_simp [h1x]; ring))
    fun x _ hxu => div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma abs_exp_sub_one_le (r : ℝ) : |exp r - 1| ≤ |r| * exp (max r 0) := by
  have hmvt : ‖(exp r - 1) - (exp 0 - 1)‖ ≤ exp (max r 0) * ‖r - 0‖ :=
    (convex_uIcc 0 r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => exp t - 1) (f' := fun t : ℝ => exp t) (fun t _ =>
        ((Real.hasDerivAt_exp t).sub_const 1).hasDerivWithinAt) (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), Real.exp_le_exp]
        rcases le_total 0 r with hr | hr
        · rw [Set.uIcc_of_le hr] at ht; exact ht.2.trans (le_max_left r 0)
        · rw [Set.uIcc_of_ge hr] at ht; exact ht.2.trans (le_max_right r 0))
      Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs] at hmvt
  simpa [mul_comm] using hmvt

private lemma abs_exp_sub_one_sub_le_of_one {r : ℝ} (hr : |r| ≤ 1) :
    |exp r - 1 - r| ≤ r ^ 2 := by
  have hb := Complex.exp_bound (x := (r : ℂ)) (by simpa using hr) (by norm_num : 0 < 2)
  rw [show ∑ m ∈ Finset.range 2, (r : ℂ) ^ m / m.factorial = ((1 + r : ℝ) : ℂ) by
    norm_num [Finset.sum_range_succ, Nat.factorial], ← Complex.ofReal_exp, ← Complex.ofReal_sub]
    at hb
  simp_rw [Complex.norm_real, Real.norm_eq_abs] at hb; rw [sq_abs, ← sub_sub] at hb
  norm_num at hb; exact hb.trans (mul_le_of_le_one_right (sq_nonneg r) (by norm_num))

private lemma cos_taylor_bounds (t : ℝ) :
    1 - t ^ 2 / 2 ≤ cos t ∧ cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 ∧
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ cos t := by
  have hnn (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
    have h1 (u : ℝ) (hu : 0 ≤ u) : cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
      linarith [nonneg_on_Icc_of_hasDeriv hu (f := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y)
        (f' := fun y => -y + y ^ 3 / 6 + sin y) (by norm_num) (fun y _ _ =>
          (((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).fun_add
            ((hasDerivAt_pow 4 y).div_const 24)).fun_sub (Real.hasDerivAt_cos y)).congr_deriv
            (by ring)) fun y hy _ => by
          have habs := (abs_le.mp (Real.abs_sub_sin_le y)).2
          rw [abs_of_pos hy] at habs; linarith]
    have hsin (u : ℝ) (hu : 0 ≤ u) : sin u - (u - u ^ 3 / 6) ≤ u ^ 5 / 120 := by
      linarith [nonneg_on_Icc_of_hasDeriv hu (f := fun y => y ^ 5 / 120 - (sin y - (y - y ^ 3 / 6)))
        (f' := fun y => y ^ 4 / 24 - (cos y - (1 - y ^ 2 / 2))) (by norm_num) (fun y _ _ =>
          (((hasDerivAt_pow 5 y).div_const 120).fun_sub ((Real.hasDerivAt_sin y).fun_sub
            ((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)))).congr_deriv
            (by ring)) fun y hy _ => by linarith [h1 y hy.le]]
    have := nonneg_on_Icc_of_hasDeriv hx
      (f := fun y => cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
      (f' := fun y => -sin y + (y - y ^ 3 / 6 + y ^ 5 / 120)) (by norm_num) (fun y _ _ =>
        ((Real.hasDerivAt_cos y).fun_sub (((((hasDerivAt_pow 2 y).div_const 2).const_sub
          1).fun_add ((hasDerivAt_pow 4 y).div_const 24)).fun_sub
          ((hasDerivAt_pow 6 y).div_const 720))).congr_deriv (by ring))
      fun y hy _ => by linarith [hsin y hy.le]
    exact ⟨h1 x hx, by linarith⟩
  refine ⟨Real.one_sub_sq_div_two_le_cos, ?_⟩
  rcases le_total 0 t with ht | ht; · exact hnn t ht
  simpa [Real.cos_neg, show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring,
    show (-t) ^ 6 = t ^ 6 by ring] using hnn (-t) (neg_nonneg.mpr ht)

/-! ### Section 2: `eq:limdesire` Disproof and Repaired Rayleigh Limits -/

private lemma dyck_exceedance_eq_ratio {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    dyckWalk.bridgeExceedanceProb (c * sqrt (n : ℝ)) (2 * n) =
      (Nat.choose (2 * n) (n + Nat.floor (c * sqrt (n : ℝ)) + 1) : ℝ) /
        (Nat.choose (2 * n) n : ℝ) := by
  rw [dyckWalk.bridgeExceedanceProb_def, dyck_bridgeExceedingCount_floor _ (by positivity) (2 * n),
    ← dyckWalk.bridgeExceedanceProb_def, dyck_bridgeExceedanceProb, add_assoc]

private lemma sqrt_four_pi_mul (m : ℕ) :
    sqrt (4 * Real.pi * (m : ℝ)) = 2 * sqrt (Real.pi * (m : ℝ)) := by
  rw [show 4 * Real.pi * (m : ℝ) = (2 : ℝ) ^ 2 * (Real.pi * (m : ℝ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private lemma dyck_central_binomial_sqrt_tendsto :
    Tendsto (fun m : ℕ => (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m * sqrt (Real.pi * (m : ℝ)))
      atTop (nhds 1) := by
  simpa [div_self (by norm_num : (2 : ℝ) ≠ 0)] using
    (dyckWalk_unboundedBridgeCount_asymptotic.div_const 2).congr' (Eventually.of_forall fun m => by
      rw [dyck_unboundedBridgeCount]; push_cast; rw [show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by
        rw [pow_mul]; norm_num, sqrt_four_pi_mul, Real.sqrt_mul Real.pi_pos.le]; ring)

private lemma block_ratio_tendsto (c₁ c₂ : ℝ) (hc1 : 0 ≤ c₁) (hc12 : c₁ ≤ c₂) :
    Tendsto (fun n : ℕ => ((Nat.floor (c₂ * sqrt (n : ℝ)) -
        Nat.floor (c₁ * sqrt (n : ℝ)) : ℕ) : ℝ) *
        (Nat.choose (2 * n) (n + Nat.floor (c₂ * sqrt (n : ℝ)) + 1) : ℝ) / (4 : ℝ) ^ n)
      atTop (nhds ((c₂ - c₁) * exp (-c₂ ^ 2) / sqrt Real.pi)) := by
  have hfl (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n : ℕ =>
      (Nat.floor (c * sqrt (n : ℝ)) : ℝ) / sqrt (n : ℝ)) atTop (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).neg.const_add c)
      tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_ge_atTop 1] with n hn
    · have hp : (0 : ℝ) < sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      rw [le_div_iff₀ hp, add_mul, neg_mul, inv_mul_cancel₀ hp.ne']
      linarith [Nat.lt_floor_add_one (c * sqrt (n : ℝ))]
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))]
      exact Nat.floor_le (mul_nonneg hc (Real.sqrt_nonneg _))
  have hlen : Tendsto (fun n : ℕ => ((Nat.floor (c₂ * sqrt (n : ℝ)) -
      Nat.floor (c₁ * sqrt (n : ℝ)) : ℕ) : ℝ) / sqrt (n : ℝ)) atTop (nhds (c₂ - c₁)) :=
    ((hfl c₂ (hc1.trans hc12)).sub (hfl c₁ hc1)).congr fun n => by rw [Nat.cast_sub
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hc12 (Real.sqrt_nonneg _))), sub_div]
  have hcent : Tendsto (fun n : ℕ => (Nat.choose (2 * n) n : ℝ) * sqrt (Real.pi * (n : ℝ)) /
      (4 : ℝ) ^ n) atTop (nhds 1) := dyck_central_binomial_sqrt_tendsto.congr fun n => by ring
  simpa only [mul_one] using ((hlen.mul ((central_binomial_ratio_sqrt_tendsto c₂
    (hc1.trans hc12)).mul hcent)).div_const (sqrt Real.pi)).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr
      (by exact_mod_cast hn : (0 : ℝ) < n)).ne', show (Nat.choose (2 * n) n : ℝ) ≠ 0 by
      exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'])

private lemma dyckProbWalk_exceeds_sqrt_lower :
    ∀ᶠ n : ℕ in atTop, (0.138 : ℝ) ≤ ∑ s : Fin (2 * n) → dyckProbWalk.jumpRange,
      @ite _ (ExceedsHeight (sqrt (n : ℝ)) s) (Classical.propDecidable _)
        (dyckProbWalk.walkWeight s : ℝ) 0 := by
  let block : ℝ → ℝ → ℕ → ℝ := fun c₁ c₂ n => ((Nat.floor (c₂ * sqrt (n : ℝ)) -
    Nat.floor (c₁ * sqrt (n : ℝ)) : ℕ) : ℝ) *
    (Nat.choose (2 * n) (n + Nat.floor (c₂ * sqrt (n : ℝ)) + 1) : ℝ) / (4 : ℝ) ^ n
  have hsum_lim : Tendsto (fun n : ℕ => block 0.5 0.8 n + block 0.8 1.2 n) atTop (nhds (((0.8 -
      0.5) * exp (-(0.8 : ℝ) ^ 2) + (1.2 - 0.8) * exp (-(1.2 : ℝ) ^ 2)) / sqrt Real.pi)) := by
    simpa only [block, ← add_div] using (block_ratio_tendsto 0.5 0.8 (by norm_num)
      (by norm_num)).add (block_ratio_tendsto 0.8 1.2 (by norm_num) (by norm_num))
  have hexp_inv (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
      (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * 5 / 96)⁻¹ ≤ exp (-y) := by
    have hb := Real.exp_bound' hy0 hy1 (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos y) (by linarith)
  have hlim_gt : (0.139 : ℝ) < ((0.8 - 0.5) * exp (-(0.8 : ℝ) ^ 2) +
      (1.2 - 0.8) * exp (-(1.2 : ℝ) ^ 2)) / sqrt Real.pi := by
    have he1 := (by norm_num : (0.526 : ℝ) ≤ _).trans (hexp_inv ((0.8 : ℝ) ^ 2) (by norm_num)
      (by norm_num))
    have he2 : (0.235 : ℝ) ≤ exp (-(1.2 : ℝ) ^ 2) := by
      rw [show -(1.2 : ℝ) ^ 2 = -(0.72 : ℝ) + -(0.72 : ℝ) by norm_num, Real.exp_add, ← sq]
      exact (by norm_num : (0.235 : ℝ) ≤ (0.485 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num)
        ((by norm_num : (0.485 : ℝ) ≤ _).trans (hexp_inv 0.72 (by norm_num) (by norm_num))) 2)
    have hsqrt_pi : sqrt Real.pi < 1.775 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; nlinarith
  filter_upwards [hsum_lim.eventually (lt_mem_nhds (by linarith : (0.138 : ℝ) < _))] with n hlim
  refine le_trans hlim.le ?_
  have h1m : (1 : ℤ) ∈ dyckProbWalk.jumpRange := by rw [dyckProbWalk_data.2.2.1]; decide
  have hm1m : (-1 : ℤ) ∈ dyckProbWalk.jumpRange := by rw [dyckProbWalk_data.2.2.1]; decide
  let k1 := Nat.floor (0.5 * sqrt (n : ℝ)); let k2 := Nat.floor (0.8 * sqrt (n : ℝ))
  let k3 := Nat.floor (1.2 * sqrt (n : ℝ)); let K : Finset ℕ := Ioc k1 k3
  let pathOf : Finset (Fin (2 * n)) → (Fin (2 * n) → dyckProbWalk.jumpRange) :=
    fun P i => if i ∈ P then ⟨1, h1m⟩ else ⟨-1, hm1m⟩
  have hpath_wt (P) : (dyckProbWalk.walkWeight (pathOf P) : ℝ) = (1 / 4 : ℝ) ^ n := by
    rw [dyckProbWalk.walkWeight_def, Rat.cast_prod, prod_congr rfl fun i _ => (by
        dsimp [pathOf]; split_ifs <;> simp [dyckProbWalk_data.2.2.2] :
        (dyckProbWalk.weight (pathOf P i).1 : ℝ) = 1 / 2), prod_const, card_univ,
      Fintype.card_fin, pow_mul]; norm_num
  have hpath_sum (P : Finset (Fin (2 * n))) :
      partialSum (pathOf P) (Fin.last (2 * n)) = 2 * (P.card : ℤ) - 2 * (n : ℤ) := by
    rw [partialSum_last]; simp_rw [show ∀ i : Fin (2 * n),
      (pathOf P i).1 = (if i ∈ P then (2 : ℤ) else 0) - 1 from fun i => by
        dsimp [pathOf]; split_ifs <;> ring,
      sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  let T := K.sigma fun k => powersetCard (n + k) (univ : Finset (Fin (2 * n)))
  have hinj : ∀ x ∈ T, ∀ y ∈ T, pathOf x.2 = pathOf y.2 → x = y := by
    rintro ⟨kx, Px⟩ hx ⟨ky, Py⟩ hy heq
    have hP : Px = Py := by
      ext i; have hi := congrArg (fun f => (f i).1 = 1) heq
      dsimp [pathOf] at hi; by_cases hx' : i ∈ Px <;> by_cases hy' : i ∈ Py <;> simp_all
    subst hP; simp only [T, mem_sigma, mem_powersetCard] at hx hy; congr 1; omega
  have hsum_T : (∑ x ∈ T, (dyckProbWalk.walkWeight (pathOf x.2) : ℝ)) ≤
      ∑ s : Fin (2 * n) → dyckProbWalk.jumpRange, @ite _ (ExceedsHeight (sqrt (n : ℝ)) s)
        (Classical.propDecidable _) (dyckProbWalk.walkWeight s : ℝ) 0 := by
    classical
    rw [← sum_image (f := fun s => (dyckProbWalk.walkWeight s : ℝ)) hinj, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ =>
      Rat.cast_nonneg.mpr (dyckProbWalk.walkWeight_nonneg s)
    rcases mem_image.mp hs with ⟨⟨k, P⟩, hx, rfl⟩
    simp only [T, K, mem_sigma, mem_Ioc, mem_powersetCard] at hx
    refine mem_filter.mpr ⟨mem_univ _, exceedsHeight_iff.mpr ⟨Fin.last (2 * n), ?_⟩⟩
    rw [hpath_sum P, hx.2.2]; push_cast; linarith [show (0.5 : ℝ) * sqrt (n : ℝ) <
      (k1 : ℝ) + 1 from Nat.lt_floor_add_one _, (by exact_mod_cast hx.1.1 : (k1 : ℝ) + 1 ≤ k)]
  have hT_eq : (∑ x ∈ T, (dyckProbWalk.walkWeight (pathOf x.2) : ℝ)) =
      ∑ k ∈ K, (Nat.choose (2 * n) (n + k) : ℝ) / (4 : ℝ) ^ n := by
    rw [sum_sigma]; refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun P _ => hpath_wt P, sum_const, card_powersetCard, card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
  have hblock_le (ka kb : ℕ) : ((kb - ka : ℕ) : ℝ) * (Nat.choose (2 * n) (n + kb + 1) : ℝ) /
      (4 : ℝ) ^ n ≤ ∑ k ∈ Ioc ka kb, (Nat.choose (2 * n) (n + k) : ℝ) / (4 : ℝ) ^ n := by
    rw [← Nat.card_Ioc ka kb, ← nsmul_eq_mul, ← sum_const, sum_div]
    refine sum_le_sum fun k hk => div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast central_binomial_choose_mono_right n
      (show k ≤ kb + 1 by have := (mem_Ioc.mp hk).2; omega)
  have hk12 : k1 ≤ k2 := Nat.floor_mono (by linarith [Real.sqrt_nonneg (n : ℝ)])
  have hk23 : k2 ≤ k3 := Nat.floor_mono (by linarith [Real.sqrt_nonneg (n : ℝ)])
  refine le_trans (add_le_add (hblock_le k1 k2) (hblock_le k2 k3)) ?_
  rw [← sum_union (disjoint_left.mpr fun k h1 h2 => by simp only [mem_Ioc] at h1 h2; omega)]
  exact (sum_le_sum_of_subset_of_nonneg (fun k hk => by
    simp only [K, mem_union, mem_Ioc] at hk ⊢; omega) fun _ _ _ => by positivity).trans
    (hT_eq ▸ hsum_T)

/-- Refutation of literal Section 1 `eq:limdesire` (`rhbridge.tex:235-247`): Gamma ratio &
`dyckWalk.bridgeExceedanceProb (x √n) (2n)` → `exp(-x^2) ≠ exp(-2 x^2)`; `dyckProbWalk` at `x=1`
does not converge to `exp(-2)`. -/
theorem eq_limdesire_literal_false :
    (∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => (Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) - x * Real.sqrt (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + x * Real.sqrt (n : ℝ) + 1))) / (Nat.choose (2 * n) n : ℝ))
        Filter.atTop (nhds (Real.exp (-x ^ 2))) ∧
      ¬ Filter.Tendsto (fun n : ℕ => (Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) - x * Real.sqrt (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + x * Real.sqrt (n : ℝ) + 1))) / (Nat.choose (2 * n) n : ℝ))
        Filter.atTop (nhds (Real.exp (-2 * x ^ 2)))) ∧
    (∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => dyckWalk.bridgeExceedanceProb (x * Real.sqrt (n : ℝ)) (2 * n))
        Filter.atTop (nhds (Real.exp (-x ^ 2))) ∧ ¬ Filter.Tendsto (fun n : ℕ =>
          dyckWalk.bridgeExceedanceProb (x * Real.sqrt (n : ℝ)) (2 * n))
        Filter.atTop (nhds (Real.exp (-2 * x ^ 2)))) ∧
    ¬ Filter.Tendsto (fun n : ℕ => ∑ s : Fin (2 * n) → dyckProbWalk.jumpRange,
      @ite _ (ExceedsHeight (Real.sqrt (n : ℝ)) s) (Classical.propDecidable _)
        (dyckProbWalk.walkWeight s : ℝ) 0) Filter.atTop (nhds (Real.exp (-2))) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun hbad => ?_⟩
  · have ht := gamma_ratio_sqrt_tendsto x hx.le
    exact ⟨ht, fun hbad => (by nlinarith [sq_pos_of_pos hx] : -x ^ 2 ≠ -2 * x ^ 2)
      (Real.exp_injective (tendsto_nhds_unique ht hbad))⟩
  · have ht := (central_binomial_ratio_sqrt_tendsto x hx.le).congr fun n =>
      (dyck_exceedance_eq_ratio hx.le n).symm
    exact ⟨ht, fun hbad => (by nlinarith [sq_pos_of_pos hx] : -x ^ 2 ≠ -2 * x ^ 2)
      (Real.exp_injective (tendsto_nhds_unique ht hbad))⟩
  · have hge := ge_of_tendsto hbad dyckProbWalk_exceeds_sqrt_lower
    have hsq : (2.71828 : ℝ) ^ 2 < exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]; nlinarith [Real.exp_one_gt_d9]
    have hexp2 : exp (-2) < (0.136 : ℝ) := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]; nlinarith
    linarith

/-- Repaired `eq:limdesire` (`rhbridge.tex:235-247`): using `h = x √(2n) = (x √2) √n`, both
the Gamma ratio and `dyckWalk.bridgeExceedanceProb (x √(2n)) (2n)` converge to `exp(-2 x^2)`. -/
theorem eq_limdesire_repaired :
    (∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => (Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) - (x * Real.sqrt 2) * Real.sqrt (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + (x * Real.sqrt 2) * Real.sqrt (n : ℝ) + 1))) /
        (Nat.choose (2 * n) n : ℝ)) Filter.atTop (nhds (Real.exp (-2 * x ^ 2)))) ∧
    (∀ x : ℝ, 0 < x → Filter.Tendsto (fun n : ℕ =>
      dyckWalk.bridgeExceedanceProb (x * Real.sqrt (2 * n)) (2 * n)) Filter.atTop
      (nhds (Real.exp (-2 * x ^ 2)))) := by
  have hsq2 (x : ℝ) : -(x * sqrt 2) ^ 2 = -2 * x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  refine ⟨fun x hx => hsq2 x ▸ gamma_ratio_sqrt_tendsto (x * sqrt 2) (by positivity),
    fun x hx => (hsq2 x ▸ central_binomial_ratio_sqrt_tendsto (x * sqrt 2) (by positivity)).congr
      fun n => by rw [show x * sqrt (2 * (n : ℝ)) = (x * sqrt 2) * sqrt (n : ℝ) by
        rw [Real.sqrt_mul (by norm_num), mul_assoc], ← dyck_exceedance_eq_ratio (by positivity) n]⟩

/-- Repaired periodic Rayleigh limit for Dyck bridges (`theo:rayleighperiodic`,
`rhbridge.tex:2297-2309`): `β_{2m}^{> x √2 √(2m)} → exp(-4 x^2)` for all `x > 0`. -/
theorem theorem_rayleighperiodic_dyck_repaired :
    ∀ x : ℝ, 0 < x → Filter.Tendsto
      (fun m : ℕ => dyckWalk.bridgeExceedanceProb (x * Real.sqrt 2 * Real.sqrt (2 * m)) (2 * m))
      Filter.atTop (nhds (Real.exp (-4 * x ^ 2))) := by
  intro x hx
  refine ((show -(2 * x) ^ 2 = -4 * x ^ 2 by ring) ▸
    central_binomial_ratio_sqrt_tendsto (2 * x) (by positivity)).congr fun m => by
    rw [show x * sqrt 2 * sqrt (2 * (m : ℝ)) = (2 * x) * sqrt (m : ℝ) by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, ← mul_assoc (sqrt 2),
        Real.mul_self_sqrt (by norm_num)]; ring, ← dyck_exceedance_eq_ratio (by positivity) m]

/-! ### Section 3: Section 6.2 `eq:getorder3He`, `eq:getorder3`, and `rhbridge.tex:2590` -/

/-- Refutation of v3 `eq:getorder3He` and `eq:getorder3` (`rhbridge.tex:2543-2569`) for
`dyckProbWalk` at `x = 1` along `n = 2m`: LHS → `+∞ ≠ 1 = He_0(4)`. -/
theorem eq_getorder3He_v3_false_dyck :
    Filter.Tendsto (fun m : ℕ =>
      dyckProbWalk.bridgeExceedanceProb (1 * 1 * Real.sqrt (2 * m)) (2 * m) *
        Real.sqrt (2 * Real.pi * (2 * m)) / Real.exp (-2)) Filter.atTop Filter.atTop ∧
    ¬ Filter.Tendsto (fun m : ℕ =>
      dyckProbWalk.bridgeExceedanceProb (1 * 1 * Real.sqrt (2 * m)) (2 * m) *
        Real.sqrt (2 * Real.pi * (2 * m)) / Real.exp (-2))
      Filter.atTop (nhds (Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0))) := by
  have hprob : Tendsto (fun m : ℕ => dyckProbWalk.bridgeExceedanceProb (1 * 1 * sqrt (2 * m))
      (2 * m)) atTop (nhds (exp (-2))) :=
    ((show -(sqrt 2) ^ 2 = (-2 : ℝ) by rw [Real.sq_sqrt (by norm_num)]) ▸
      central_binomial_ratio_sqrt_tendsto (sqrt 2) (by positivity)).congr fun m => by
      rw [(dyckProbWalk_scale _ (2 * m)).2, show 1 * 1 * sqrt (2 * (m : ℝ)) = sqrt 2 * sqrt m
        by rw [one_mul, one_mul, Real.sqrt_mul (by norm_num)], ← dyck_exceedance_eq_ratio
        (by positivity)]
  have htop : Tendsto (fun m : ℕ => dyckProbWalk.bridgeExceedanceProb (1 * 1 * sqrt (2 * m))
      (2 * m) * sqrt (2 * Real.pi * (2 * m)) / exp (-2)) atTop atTop :=
    ((by simpa [div_self (Real.exp_pos (-2 : ℝ)).ne'] using hprob.div_const (exp (-2)) :
        Tendsto (fun m : ℕ => dyckProbWalk.bridgeExceedanceProb (1 * 1 * sqrt (2 * m)) (2 * m) /
          exp (-2)) atTop (nhds 1)).pos_mul_atTop zero_lt_one (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b =>
          ⟨b, fun _ hm => by omega⟩ : Tendsto (fun m : ℕ => 2 * m) atTop atTop))))).congr
      fun m => by simp only [Function.comp_def]; push_cast; ring
  refine ⟨htop, fun hbad => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := ((htop.eventually (eventually_ge_atTop
    (Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0) + 1))).and
    (hbad.eventually (gt_mem_nhds (lt_add_one _)))).exists; linarith

private lemma motzkin_unboundedBridgeCount_pos (n : ℕ) :
    0 < (motzkinWalk.unboundedBridgeCount n : ℝ) := by
  rw [← walkTargetCount_zero_eq_unboundedBridgeCount, show (0 : ℤ) = (2 * (0 : ℕ) : ℤ) by simp,
    motzkin_walkTargetCount_even n 0]; push_cast
  linarith [single_le_sum (s := range (n / 2 + 1)) (f := fun j => (Nat.choose n (2 * j) : ℝ) *
    (Nat.choose (2 * j) (j + 0) : ℝ)) (fun _ _ => by positivity) (mem_range.mpr (Nat.succ_pos _)),
    show (0 : ℝ) < (Nat.choose n (2 * 0) : ℝ) * (Nat.choose (2 * 0) (0 + 0) : ℝ) by simp]

private lemma motzkin_small_j_sum_le (n : ℕ) :
    (∑ j ∈ (range (n / 2 + 1)).filter (fun j => 4 * j < n),
      (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) j : ℝ)) ≤ (2 * sqrt 2) ^ n := by
  let S := (range (n / 2 + 1)).filter (fun j => 4 * j < n)
  have hterm (j : ℕ) (hj : j ∈ S) : (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) j : ℝ) ≤
      (sqrt 2) ^ n * (Nat.choose n (2 * j) : ℝ) := by
    have hnat : Nat.choose (2 * j) j ≤ 2 ^ (2 * j) := (single_le_sum (s := range (2 * j + 1))
      (f := fun k => Nat.choose (2 * j) k) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))).trans (Nat.sum_range_choose (2 * j)).le
    have hc_le : (Nat.choose (2 * j) j : ℝ) ≤ (4 : ℝ) ^ j := by
      simpa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] using (by exact_mod_cast hnat :
        (Nat.choose (2 * j) j : ℝ) ≤ (2 : ℝ) ^ (2 * j))
    have hsq : ((4 : ℝ) ^ j) ^ 2 ≤ ((sqrt 2) ^ n) ^ 2 := by
      rw [show ((4 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (4 * j) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf,
        show ((sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n by
          rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]]
      exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hj).2.le
    rw [mul_comm ((sqrt 2) ^ n)]; exact mul_le_mul_of_nonneg_left (hc_le.trans (by
      nlinarith [sq_nonneg ((4 : ℝ) ^ j - (sqrt 2) ^ n), pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j,
        pow_nonneg (Real.sqrt_nonneg 2) n])) (by positivity)
  have hsum_even : ∑ j ∈ S, (Nat.choose n (2 * j) : ℝ) ≤ (2 : ℝ) ^ n := by
    have hsub : S.image (fun j => 2 * j) ⊆ range (n + 1) := fun x hx => by
      rcases mem_image.mp hx with ⟨j, hj, rfl⟩
      exact mem_range.mpr (by have := mem_range.mp ((filter_subset _ _) hj); omega)
    rw [← sum_image (f := fun x => (Nat.choose n x : ℝ)) fun a _ b _ hab => by omega]
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (by exact_mod_cast (Nat.sum_range_choose n).le)
  refine (sum_le_sum hterm).trans ?_; rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum_even (by positivity)).trans_eq (by rw [← mul_pow]; ring_nf)

/-- Refutation of v3 `eq:getorder3He` and `eq:getorder3` (`rhbridge.tex:2543-2569`) for
`probMotzkinWalk` (`P(1) = 1`, `P'(1) = 0`, `σ = √(2/3)`) at `x = 1`: LHS → `+∞ ≠ 1`. -/
theorem eq_getorder3He_v3_false_probMotzkin :
    Filter.Tendsto (fun n : ℕ =>
      probMotzkinWalk.bridgeExceedanceProb (1 * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n *
        Real.sqrt (2 * Real.pi * (n : ℝ)) / Real.exp (-2)) Filter.atTop Filter.atTop ∧
    ¬ Filter.Tendsto (fun n : ℕ =>
      probMotzkinWalk.bridgeExceedanceProb (1 * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n *
        Real.sqrt (2 * Real.pi * (n : ℝ)) / Real.exp (-2)) Filter.atTop (nhds 1) := by
  have hprob_ge : ∀ᶠ n : ℕ in atTop, exp (-3) / 2 ≤
      probMotzkinWalk.bridgeExceedanceProb (1 * sqrt (2 / 3) * sqrt (n : ℝ)) n := by
    let small : ℕ → ℝ := fun n => ∑ j ∈ (range (n / 2 + 1)).filter (fun j => 4 * j < n),
      (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) j : ℝ)
    let large : ℕ → ℝ := fun n => ∑ j ∈ (range (n / 2 + 1)).filter (fun j => n ≤ 4 * j),
      (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) j : ℝ)
    have hsplit (n : ℕ) : (motzkinWalk.unboundedBridgeCount n : ℝ) = small n + large n := by
      rw [← walkTargetCount_zero_eq_unboundedBridgeCount,
        show (0 : ℤ) = (2 * (0 : ℕ) : ℤ) by simp, motzkin_walkTargetCount_even n 0]; push_cast
      simpa [small, large, not_lt] using (sum_filter_add_sum_filter_not (range (n / 2 + 1))
        (fun j => 4 * j < n) (fun j => (Nat.choose n (2 * j) : ℝ) *
          (Nat.choose (2 * j) (j + 0) : ℝ))).symm
    have hsmall_zero : Tendsto (fun n : ℕ => small n * sqrt (2 * Real.pi * (n : ℝ)) / (3 : ℝ) ^ n)
        atTop (nhds 0) := by
      have hlt : 2 * sqrt 2 / 3 < 1 := by
        have : (2 * sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [sq_nonneg (3 - 2 * sqrt 2), Real.sqrt_nonneg 2]
      have hsm_bd : Tendsto (fun n : ℕ => sqrt (2 * Real.pi) *
          ((n : ℝ) ^ (1 : ℕ) * (2 * sqrt 2 / 3) ^ n)) atTop (nhds 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hlt).const_mul _
      refine squeeze_zero (fun n => by dsimp [small]; positivity) (fun n => ?_) hsm_bd
      have hsq_le : sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 : ℕ) := by
        rcases eq_or_ne n 0 with rfl | hn; · simp
        rw [pow_one, Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg n, by
          nlinarith [(by exact_mod_cast Nat.pos_of_ne_zero hn : (1 : ℝ) ≤ n)]⟩
      calc small n * sqrt (2 * Real.pi * (n : ℝ)) / (3 : ℝ) ^ n
          ≤ (2 * sqrt 2) ^ n * (sqrt (2 * Real.pi) * (n : ℝ) ^ (1 : ℕ)) / (3 : ℝ) ^ n := by
            rw [Real.sqrt_mul (by positivity)]; gcongr; exact motzkin_small_j_sum_le n
        _ = sqrt (2 * Real.pi) * ((n : ℝ) ^ (1 : ℕ) * (2 * sqrt 2 / 3) ^ n) := by rw [div_pow]; ring
    have hlarge_ratio : Tendsto (fun n : ℕ => large n / (motzkinWalk.unboundedBridgeCount n : ℝ))
        atTop (nhds 1) := by
      have hrat : Tendsto (fun n : ℕ => small n / (motzkinWalk.unboundedBridgeCount n : ℝ))
          atTop (nhds 0) := by
        simpa [zero_div] using (hsmall_zero.div motzkinWalk_unboundedBridgeCount_asymptotic
          (Real.sqrt_pos.mpr (by norm_num)).ne').congr' (by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hsq : sqrt (2 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
          simp only [Pi.div_apply]; field_simp [hsq, show (3 : ℝ) ^ n ≠ 0 by positivity,
            (motzkin_unboundedBridgeCount_pos n).ne'])
      simpa [sub_zero] using (hrat.const_sub (1 : ℝ)).congr' (Eventually.of_forall fun n => by
        have := hsplit n; field_simp [(motzkin_unboundedBridgeCount_pos n).ne']; linarith)
    have hR_lim : Tendsto (fun n : ℕ => (Nat.choose (2 * (n / 4)) (n / 4 + Nat.floor (sqrt 3 *
        sqrt ((n / 4 : ℕ) : ℝ)) + 1) : ℝ) / (Nat.choose (2 * (n / 4)) (n / 4) : ℝ))
        atTop (nhds (exp (-3))) := by
      simpa [Function.comp_def, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using
        (central_binomial_ratio_sqrt_tendsto (sqrt 3) (by positivity)).comp
          (tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun n hn => by omega⟩ :
            Tendsto (fun n : ℕ => n / 4) atTop atTop)
    filter_upwards [hlarge_ratio.eventually (le_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      hR_lim.eventually (le_mem_nhds (by linarith [Real.exp_pos (-3 : ℝ)] :
        (2 / 3 : ℝ) * exp (-3) < exp (-3))), eventually_ge_atTop 24] with n hlg hRn hn24
    rw [(walkWeight_scale_counts probMotzkinWalk motzkinWalk (probMotzkinWalk_jumpRange.trans
        motzkinWalk_jumpRange.symm) 3 (by norm_num) (fun j => by
          rw [probMotzkinWalk_weight, motzkinWalk_weight]; split_ifs <;> norm_num) _ n).2,
      motzkinWalk.bridgeExceedanceProb_def,
      motzkin_bridgeExceedingCount_floor _ (by positivity) n,
      motzkin_bridgeExceedingCount_eq_target]
    set h : ℕ := Nat.floor (1 * sqrt (2 / 3) * sqrt (n : ℝ))
    rw [show (2 * ((h : ℤ) + 1)) = (2 * (h + 1 : ℕ) : ℤ) by push_cast; ring,
      motzkin_walkTargetCount_even n (h + 1)]; push_cast
    let m := n / 4; let F := Nat.floor (sqrt 3 * sqrt (m : ℝ))
    set R : ℝ := (Nat.choose (2 * m) (m + h + 1) : ℝ) / (Nat.choose (2 * m) m : ℝ)
    have hnm : 2 * (n : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 9 * m)
    have hh_le : h ≤ F := Nat.floor_mono (by
      rw [one_mul, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith))
    have hch_le : Nat.choose (2 * m) (m + F + 1) ≤ Nat.choose (2 * m) (m + h + 1) := by
      simpa [add_assoc] using central_binomial_choose_mono_right m (show h + 1 ≤ F + 1 by omega)
    have hR_ge : (2 / 3 : ℝ) * exp (-3) ≤ R :=
      hRn.trans (div_le_div_of_nonneg_right (by exact_mod_cast hch_le) (by positivity))
    have hnum_ge : R * large n ≤ ∑ j ∈ range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℝ) * (Nat.choose (2 * j) (j + (h + 1)) : ℝ) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun j => n ≤ 4 * j) (range (n / 2 + 1))) fun _ _ _ => by positivity)
      rw [mul_sum]; refine sum_le_sum fun j hj => ?_; rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * j))]
      simpa [R, add_assoc] using central_binomial_ratio_mono (h + 1)
        (by have := (mem_filter.mp hj).2; omega : m ≤ j)
    calc exp (-3) / 2 = ((2 / 3 : ℝ) * exp (-3)) * (3 / 4) := by ring
      _ ≤ (R * large n) / (motzkinWalk.unboundedBridgeCount n : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul hR_ge hlg (by norm_num) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (motzkin_unboundedBridgeCount_pos n).le
  have htop : Tendsto (fun n : ℕ =>
      probMotzkinWalk.bridgeExceedanceProb (1 * sqrt (2 / 3) * sqrt (n : ℝ)) n *
        sqrt (2 * Real.pi * (n : ℝ)) / exp (-2)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Tendsto.const_mul_atTop
      (div_pos (div_pos (Real.exp_pos (-3)) (by norm_num : (0 : ℝ) < 2)) (Real.exp_pos (-2)))
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop
        (by positivity : (0 : ℝ) < 2 * Real.pi) tendsto_natCast_atTop_atTop)))
    filter_upwards [hprob_ge] with n hn
    dsimp only [Function.comp_def]; rw [div_mul_eq_mul_div]; gcongr
  refine ⟨htop, fun hbad => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((htop.eventually (eventually_ge_atTop (2 : ℝ))).and
    (hbad.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists; linarith

/-- Algebraic disproof comparing the `n⁻¹` polynomial coefficient of `eq:getorder3He`
(`He_i(4x)`) against `eq:getorder3` at `σ = 1, ξ = -3, θ = 12` (`x = 1` and `x = 0`). -/
theorem eq_getorder3He_poly_ne_eq_getorder3 :
    let He : ℕ → ℝ → ℝ := fun i y => Polynomial.aeval y (Polynomial.hermite i)
    let eqHe : ℝ → ℝ → ℝ → ℝ → ℝ := fun σ ξ θ x => He 4 (4 * x) / 128 +
      He 3 (4 * x) * (-1 / (12 * σ ^ 2) - ξ / (24 * σ ^ 4) + θ / (96 * σ ^ 4) -
        5 * ξ ^ 2 / (288 * σ ^ 6) - 1 / 16) * x +
      He 2 (4 * x) * (5 / (4 * σ ^ 2) + 7 * ξ / (24 * σ ^ 4) - θ / (32 * σ ^ 4) +
        5 * ξ ^ 2 / (96 * σ ^ 6) + 3 / 16)
    let eqPoly : ℝ → ℝ → ℝ → ℝ → ℝ := fun σ ξ θ x =>
      (-5 / σ ^ 2 + (-7 * ξ / 6 + θ / 8) / σ ^ 4 - 5 * ξ ^ 2 / (24 * σ ^ 6) - 3 / 8) +
        (24 / σ ^ 2 + (20 * ξ / 3 - θ) / σ ^ 4 + 5 * ξ ^ 2 / (3 * σ ^ 6) + 3) * x ^ 2 +
        (-16 / (3 * σ ^ 2) + (-8 * ξ + 2 * θ) / (3 * σ ^ 4) - 10 * ξ ^ 2 / (9 * σ ^ 6) - 2) *
          x ^ 4
    eqHe 1 (-3) 12 1 ≠ eqPoly 1 (-3) 12 1 ∧ eqHe 1 (-3) 12 0 ≠ eqPoly 1 (-3) 12 0 := by
  have h2p : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]; ring
  have h3p : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [Polynomial.hermite_succ 2, h2p, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, map_natCast]; norm_num; ring
  have h4p : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    rw [Polynomial.hermite_succ 3, h3p, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_ofNat,
      map_natCast]; norm_num; ring
  dsimp only; simp only [h2p, h3p, h4p, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.aeval_X]; norm_num

private lemma dyck_scaled_central_step {a : ℕ → ℝ}
    (ha_def : ∀ m, a m = (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m * sqrt (Real.pi * (m : ℝ)))
    {k : ℕ} (hk : 1 ≤ k) : a k / a (k + 1) = sqrt (1 - 1 / (2 * (k : ℝ) + 1) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hch_real : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by
      have h1 := Nat.add_one_mul_choose_eq (2 * k) k
      have h2 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have h3 := Nat.choose_succ_right_eq (2 * k + 1) k
      rw [show 2 * k + 1 - k = k + 1 by omega] at h3; rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      calc (k + 1) * Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1)
          = (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) := by rw [mul_assoc, ← h2]; ring
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k * (k + 1) := by rw [← h3, ← h1]; ring)
  have hprod_eq : a k / a (k + 1) =
      (2 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * sqrt ((k : ℝ) / ((k : ℝ) + 1)) := by
    rw [ha_def k, ha_def (k + 1), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_div hk_pos.le, show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by rw [pow_succ]; ring]
    have hc0 (j : ℕ) : (Nat.choose (2 * j) j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j ≤ 2 * j)).ne'
    push_cast; field_simp [hc0 k, hc0 (k + 1)]; linarith [hch_real]
  rw [hprod_eq, ← Real.sqrt_sq (show 0 ≤ 2 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) by positivity),
    ← Real.sqrt_mul (by positivity)]; congr 1
  field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma sum_inv_mul_succ (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∑ k ∈ range N, 1 / ((a + (k : ℝ)) * (a + (k : ℝ) + 1)) = 1 / a - 1 / (a + (N : ℝ)) := by
  induction N with | zero => simp | succ N ih =>
    rw [sum_range_succ, ih]; push_cast
    field_simp [ha.ne', show a + (N : ℝ) ≠ 0 by positivity,
      show a + (N : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma tendsto_mul_exp_sub_one {r : ℕ → ℝ} {L : ℝ} (hr0 : Tendsto r atTop (nhds 0))
    (hnr : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (exp (r n) - 1)) atTop (nhds L) := by
  have ha : Tendsto (fun n : ℕ => |r n|) atTop (nhds 0) := by simpa using hr0.abs
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ) * (exp (r n) - 1) - (n : ℝ) * r n)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hnr.abs.mul ha)
    filter_upwards [ha.eventually (ge_mem_nhds one_pos)] with n hr1
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le_of_one hr1)
      (Nat.cast_nonneg n)).trans_eq (by rw [← sq_abs (r n), sq]; ring)
  simpa using (hdiff.add hnr).congr fun n => by ring

/-- Refutation of the numerical check in `rhbridge.tex:2590` for `dyckProbWalk`:
(1) odd-length bridge counts vanish;
(2) `b_{2m}^{<∞} √(2π · 2m) → 2 ≠ 1`;
(3) `m ((1/2) b_{2m}^{<∞} √(2π · 2m) - 1) → -1/8` (so `(2m)((1/2) b_{2m}^{<∞} √(4πm) - 1) →
  -1/4 ≠ -4`). -/
theorem dyck_unbounded_sqrt2pin_expansion_false :
    (∀ m : ℕ, dyckProbWalk.unboundedBridgeCount (2 * m + 1) = 0) ∧
    (Filter.Tendsto (fun m : ℕ =>
        (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * Real.sqrt (2 * Real.pi * (2 * m)))
        Filter.atTop (nhds 2) ∧
      ¬ Filter.Tendsto (fun m : ℕ =>
        (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * Real.sqrt (2 * Real.pi * (2 * m)))
        Filter.atTop (nhds 1)) ∧
    (Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((1 / 2 : ℝ) *
        (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * Real.sqrt (2 * Real.pi * (2 * m)) - 1))
        Filter.atTop (nhds (-1 / 8)) ∧
      ¬ Filter.Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) *
        (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * Real.sqrt (2 * Real.pi * (2 * m)) - 1))
        Filter.atTop (nhds (-4))) := by
  have hodd : ∀ m : ℕ, dyckProbWalk.unboundedBridgeCount (2 * m + 1) = 0 := fun m =>
    dyckProbWalk.unboundedBridgeCount_eq_zero_of_not_dvd dyckProbWalk_standing_hypotheses.2.2.1
      (by rw [dyckProbWalk_standing_hypotheses.2.1]; omega)
  let a : ℕ → ℝ := fun m => (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m * sqrt (Real.pi * (m : ℝ))
  have ha_eq (m : ℕ) : (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) *
      sqrt (2 * Real.pi * (2 * (m : ℝ))) = 2 * a m := by
    rw [(dyckProbWalk_scale 0 (2 * m)).1, dyck_unboundedBridgeCount]; push_cast
    rw [show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num,
      show 2 * Real.pi * (2 * (m : ℝ)) = 4 * Real.pi * (m : ℝ) by ring, sqrt_four_pi_mul]
    dsimp [a]; ring
  have ha_lim : Tendsto a atTop (nhds 1) := dyck_central_binomial_sqrt_tendsto
  have ha_pos {m : ℕ} (hm : 1 ≤ m) : 0 < a m :=
    mul_pos (div_pos (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)) (by positivity))
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by exact_mod_cast hm)))
  have hstep {k : ℕ} (hk : 1 ≤ k) : log (a (k + 1)) - log (a k) =
      -(1 / 2 : ℝ) * log (1 - 1 / (2 * (k : ℝ) + 1) ^ 2) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [show log (a (k + 1)) - log (a k) = -log (a k / a (k + 1)) by
        rw [Real.log_div (ha_pos hk).ne' (ha_pos (by omega)).ne']; ring,
      dyck_scaled_central_step (fun _ => rfl) hk, Real.sqrt_eq_rpow,
      Real.log_rpow (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)))]; ring
  have hinv_add (c : ℝ) : Tendsto (fun N : ℕ => (c + (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_natCast_atTop_atTop)
  have hlog_sand {m : ℕ} (hm : 1 ≤ m) : -(1 / 8 + 1 / (16 * (m : ℝ) ^ 2)) / (m : ℝ) ≤ log (a m) ∧
      log (a m) ≤ -(1 / 8) / ((m : ℝ) + 1 / 2) := by
    let b : ℕ → ℝ := fun k => -(1 / 2 : ℝ) * log (1 - 1 / (2 * (k : ℝ) + 1) ^ 2)
    let invP : ℝ → ℝ := fun x => 1 / (x * (x + 1))
    have htele (N : ℕ) : log (a (m + N)) - log (a m) = ∑ k ∈ range N, b (m + k) := by
      induction N with | zero => simp | succ N ih =>
        have hs := hstep (show 1 ≤ m + N by omega); rw [add_assoc m N 1] at hs
        rw [sum_range_succ, ← ih]; dsimp [b] at *; push_cast at hs ⊢; linarith
    have hb_bounds (k : ℕ) : (1 / 8 : ℝ) * invP ((m : ℝ) + 1 / 2 + k) ≤ b (m + k) ∧
        b (m + k) ≤ (1 / 8 + 1 / (16 * (m : ℝ) ^ 2)) * invP ((m : ℝ) + k) := by
      set u : ℝ := 1 / (2 * ((m + k : ℕ) : ℝ) + 1) ^ 2
      have hk1 : (1 : ℝ) ≤ (m : ℝ) + k := by exact_mod_cast (by omega : 1 ≤ m + k)
      have hu12 : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
      have hlog := log_one_sub_cubic_bounds (u := u) (by positivity) hu12
      have hfrac_lo : (1 / 4 : ℝ) * invP ((m : ℝ) + 1 / 2 + k) ≤ u := by
        dsimp [u, invP]; rw [div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      have hfrac_hi : u ≤ (1 / 4 : ℝ) * invP ((m : ℝ) + k) := by
        dsimp [u, invP]; rw [div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      have hu_m : u ≤ 1 / (2 * (m : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity)
        (by nlinarith [(by exact_mod_cast Nat.le_add_right m k : (m : ℝ) ≤ ((m + k : ℕ) : ℝ))])
      have hdiv2 : 1 / (2 * (m : ℝ) ^ 2) / 2 = 1 / (4 * (m : ℝ) ^ 2) := by ring
      have hu_prod : (1 / 2 : ℝ) * (u + u ^ 2) ≤
          (1 / 8 + 1 / (16 * (m : ℝ) ^ 2)) * invP ((m : ℝ) + k) := by
        calc (1 / 2 : ℝ) * (u + u ^ 2) = (1 + u) / 2 * u := by ring
          _ ≤ (1 / 2 + 1 / (4 * (m : ℝ) ^ 2)) * ((1 / 4 : ℝ) * invP ((m : ℝ) + k)) :=
              mul_le_mul (by linarith [hu_m, hdiv2]) hfrac_hi (by dsimp [u]; positivity)
                (by positivity)
          _ = (1 / 8 + 1 / (16 * (m : ℝ) ^ 2)) * invP ((m : ℝ) + k) := by ring
      dsimp [b, u] at hlog hu_prod ⊢
      exact ⟨by linarith [sq_nonneg u], by nlinarith [sq_nonneg u, hlog.1, hu12]⟩
    have hlog_N : Tendsto (fun N : ℕ => log (a (m + N)) - log (a m)) atTop
        (nhds (-log (a m))) := by
      simpa [Function.comp_def, Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp ((ha_lim.comp
          (tendsto_add_atTop_nat m)).congr fun N => by rw [add_comm m N]; rfl)).sub_const _
    have hlo_l := le_of_tendsto_of_tendsto (by simpa [sub_zero, ← one_div] using
      ((hinv_add ((m : ℝ) + 1 / 2)).const_sub (((m : ℝ) + 1 / 2)⁻¹)).const_mul (1 / 8 : ℝ))
      hlog_N (Eventually.of_forall fun N => by dsimp only; rw [htele N, ← sum_inv_mul_succ
        ((m : ℝ) + 1 / 2) (by positivity) N, mul_sum]; exact sum_le_sum fun k _ => (hb_bounds k).1)
    have hhi_l := le_of_tendsto_of_tendsto hlog_N (by simpa [sub_zero, ← one_div] using
      ((hinv_add (m : ℝ)).const_sub ((m : ℝ)⁻¹)).const_mul (1 / 8 + 1 / (16 * (m : ℝ) ^ 2)))
      (Eventually.of_forall fun N => by dsimp only; rw [htele N, ← sum_inv_mul_succ (m : ℝ)
        (by exact_mod_cast hm) N, mul_sum]; exact sum_le_sum fun k _ => (hb_bounds k).2)
    rw [mul_one_div] at hlo_l hhi_l; rw [neg_div, neg_div]; exact ⟨by linarith, by linarith⟩
  have hmlog_bd : Tendsto (fun m : ℕ => (1 / 8 : ℝ) * (m : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 8 : ℝ)
  have hmlog_lim : Tendsto (fun m : ℕ => (m : ℝ) * log (a m)) atTop (nhds (-1 / 8)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hmlog_bd)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := mul_le_mul_of_nonneg_left (hlog_sand hm).1 hm_pos.le
    rw [mul_div_cancel₀ _ hm_pos.ne'] at h1
    have h16 : 1 / (16 * (m : ℝ) ^ 2) ≤ 1 / (8 * (m : ℝ)) := div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
    have h2 := mul_le_mul_of_nonneg_left (hlog_sand hm).2 hm_pos.le
    have h8 : (m : ℝ) * (-(1 / 8 : ℝ) / ((m : ℝ) + 1 / 2)) + 1 / 8 ≤ 1 / (8 * (m : ℝ)) := by
      rw [← sub_nonneg]; field_simp [hm_pos.ne', show (m : ℝ) + 1 / 2 ≠ 0 by positivity]; nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, show (-1 / 8 : ℝ) = -(1 / 8) by norm_num,
      sub_neg_eq_add, abs_le, show (1 / 8 : ℝ) * (m : ℝ)⁻¹ = 1 / (8 * (m : ℝ)) by ring]
    exact ⟨by linarith, by linarith⟩
  have hpart2 : Tendsto (fun m : ℕ => (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) *
      sqrt (2 * Real.pi * (2 * m))) atTop (nhds 2) := by
    simpa using (ha_lim.const_mul (2 : ℝ)).congr fun m => (ha_eq m).symm
  have hma_lim : Tendsto (fun m : ℕ => (m : ℝ) * (a m - 1)) atTop (nhds (-1 / 8)) :=
    (tendsto_mul_exp_sub_one (by simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ha_lim) hmlog_lim).congr' (by
      filter_upwards [eventually_ge_atTop 1] with m hm; rw [Real.exp_log (ha_pos hm)])
  have hpart3 : Tendsto (fun m : ℕ => (m : ℝ) * ((1 / 2 : ℝ) *
      (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * sqrt (2 * Real.pi * (2 * m)) - 1))
      atTop (nhds (-1 / 8)) := hma_lim.congr fun m => by rw [mul_assoc (1 / 2 : ℝ), ha_eq m]; ring
  refine ⟨hodd, ⟨hpart2, fun hbad => absurd (tendsto_nhds_unique hpart2 hbad) (by norm_num)⟩,
    ⟨hpart3, fun hbad => ?_⟩⟩
  have hsc : Tendsto (fun m : ℕ => ((2 * m : ℕ) : ℝ) * ((1 / 2 : ℝ) *
      (dyckProbWalk.unboundedBridgeCount (2 * m) : ℝ) * sqrt (2 * Real.pi * (2 * m)) - 1))
      atTop (nhds (-1 / 4)) := (show (-1 / 4 : ℝ) = 2 * (-1 / 8) by norm_num) ▸
    (hpart3.const_mul (2 : ℝ)).congr fun m => by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  exact absurd (tendsto_nhds_unique hsc hbad) (by norm_num)

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ exp x :=
  (single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ)) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hx (k + 1))

private lemma iteratedDeriv_probMotzkinP_of_ge_two {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : u ≠ 0) :
    iteratedDeriv k probMotzkinWalk.evalPReal u =
      ((-1 : ℝ) ^ k * (k.factorial : ℝ) / 3) * u ^ (-(k : ℤ) - 1) := by
  have hd1 (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt (fun s : ℝ => (s + 1 + s⁻¹) / 3) ((1 - t ^ (-2 : ℤ)) / 3) t := by
    have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ (-2 : ℤ))) t := by
      convert hasDerivAt_zpow (-1 : ℤ) t (Or.inl ht) using 1 <;> [ext s; norm_num]
      exact (zpow_neg_one s).symm
    exact (((hasDerivAt_id' t).add_const 1).fun_add hinv).div_const 3 |>.congr_deriv (by ring)
  rw [show probMotzkinWalk.evalPReal = fun t : ℝ => (t + 1 + t⁻¹) / 3 from
    funext fun t => by rw [probMotzkinWalk_evalPReal]; ring]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; induction m generalizing u with
  | zero =>
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s ^ (-2 : ℤ)) / 3) ((2 / 3 : ℝ) * u ^ (-3 : ℤ)) u :=
      ((hasDerivAt_zpow (-2 : ℤ) u (Or.inl hu)).const_sub 1).div_const 3 |>.congr_deriv
        (by norm_num; ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hu] with t ht; exact (hd1 t ht).deriv)).deriv]
    norm_num [Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ, (((hasDerivAt_zpow
        (-((m + 2 : ℕ) : ℤ) - 1) u (Or.inl hu)).const_mul ((-1 : ℝ) ^ (m + 2) *
        ((m + 2).factorial : ℝ) / 3)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hu] with t ht; exact ih ht)).deriv,
      show (-((m + 2 : ℕ) : ℤ) - 1) - 1 = -((m + 2 + 1 : ℕ) : ℤ) - 1 by omega,
      show ((m + 2 + 1).factorial : ℝ) = ((m + 3 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) by
        rw [Nat.factorial_succ (m + 2)]; push_cast; ring, pow_succ]; push_cast; ring

private lemma integrable_exp_neg_div {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ => exp (-s ^ 2 / c)) :=
  (funext fun s => by congr 1; ring : (fun s : ℝ => exp (-(1 / c) * s ^ 2)) = fun s : ℝ =>
    exp (-s ^ 2 / c)) ▸ integrable_exp_neg_mul_sq (div_pos one_pos hc)

private lemma integral_exp_neg_half : ∫ s : ℝ, exp (-s ^ 2 / 2) = sqrt (2 * Real.pi) := by
  have hg := integral_gaussian (1 / 2 : ℝ)
  rwa [(funext fun s => by congr 1; ring : (fun s : ℝ => exp (-(1 / 2 : ℝ) * s ^ 2)) =
    fun s : ℝ => exp (-s ^ 2 / 2)), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at hg

private lemma integral_pow_four_mul_exp_neg_half :
    ∫ s : ℝ, s ^ 4 * exp (-s ^ 2 / 2) = 3 * sqrt (2 * Real.pi) := by
  have hint_exp := integrable_exp_neg_div (by norm_num : (0 : ℝ) < 2)
  have hint_s4 : Integrable (fun s : ℝ => s ^ 4 * exp (-s ^ 2 / 2)) :=
    ((integrable_exp_neg_div (by norm_num : (0 : ℝ) < 4)).const_mul 32).mono' (by fun_prop)
      (Eventually.of_forall fun s => by
        have h2 := pow_div_factorial_le_exp (show 0 ≤ s ^ 2 / 4 by positivity) 2
        norm_num [Nat.factorial] at h2; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (by linarith : s ^ 4 ≤ 32 * exp (s ^ 2 / 4))
          (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring))
  have hanti (R : ℝ) : ∫ s in (-R)..R, (s ^ 4 - 3) * exp (-s ^ 2 / 2) =
      -2 * (R ^ 3 + 3 * R) * exp (-R ^ 2 / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ((((hasDerivAt_pow 3 s).fun_add
        ((hasDerivAt_id' s).const_mul 3)).fun_neg).fun_mul ((hasDerivAt_pow 2
        s).fun_neg.div_const 2).exp).congr_deriv (by ring)) ((by fun_prop : Continuous fun s : ℝ =>
      (s ^ 4 - 3) * exp (-s ^ 2 / 2)).intervalIntegrable (-R) R),
      show -(-R) ^ 2 / 2 = -R ^ 2 / 2 by ring]; ring
  have hlim_R : Tendsto (fun R : ℝ => -2 * (R ^ 3 + 3 * R) * exp (-R ^ 2 / 2)) atTop (nhds 0) := by
    have hpow := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ((tendsto_pow_atTop
      (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 32
    refine squeeze_zero_norm' ?_ (by simpa [Function.comp_def] using hpow)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _),
      show -R ^ 2 / 2 = -(R ^ 2 / 2) by ring]
    have hbd : 2 * (R ^ 3 + 3 * R) ≤ 8 * R ^ 4 := by
      have h1 : R ≤ R ^ 2 := by nlinarith
      have h2 : R ^ 2 ≤ R ^ 3 := by nlinarith
      have h3 : R ^ 3 ≤ R ^ 4 := by nlinarith
      linarith
    exact (mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le).trans_eq (by ring)
  have hint0 : ∫ s : ℝ, (s ^ 4 - 3) * exp (-s ^ 2 / 2) = 0 := tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral ((hint_s4.sub (hint_exp.const_mul 3)).congr
      (Eventually.of_forall fun s => by dsimp; ring)) tendsto_neg_atTop_atBot tendsto_id)
    (hlim_R.congr fun R => (hanti R).symm)
  have hs := MeasureTheory.integral_sub hint_s4 (hint_exp.const_mul 3); simp_rw [sub_mul] at hint0
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_half] at hs; linarith

private lemma probMotzkin_cos_integral (n : ℕ) : (probMotzkinWalk.unboundedBridgeCount n : ℝ) =
    (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, ((1 + 2 * cos t) / 3) ^ n := by
  have hC := probMotzkinWalk.unboundedBridgeCount_eq_integral n one_pos
  have hev (t : ℝ) : (probMotzkinWalk.evalP (((1 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ)))) ^ n = ((((1 + 2 * cos t) / 3 : ℝ) ^ n : ℝ) : ℂ) := by
    let z := Complex.exp (Complex.I * (t : ℂ))
    have hz : z = (cos t : ℂ) + (sin t : ℂ) * Complex.I := by
      dsimp [z]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hz' : z⁻¹ = (cos t : ℂ) - (sin t : ℂ) * Complex.I := by
      dsimp [z]; rw [← Complex.exp_neg, show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [Complex.ofReal_one, one_mul, probMotzkinWalk_evalP]
    change ((1 / 3 : ℂ) * (z⁻¹ + 1 + z)) ^ n = _
    rw [hz', hz, show (1 / 3 : ℂ) * (_ + 1 + _) = (((1 + 2 * cos t) / 3 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_pow]
  simp_rw [hev] at hC; rw [intervalIntegral.integral_ofReal] at hC
  simpa [Complex.ofReal_re] using congrArg Complex.re hC

private lemma motzkin_cos_log_bounds (t : ℝ) (ht : |t| ≤ 1 / 2) :
    0 < (1 + 2 * cos t) / 3 ∧ log ((1 + 2 * cos t) / 3) ≤ -t ^ 2 / 4 ∧
      |log ((1 + 2 * cos t) / 3) + t ^ 2 / 3 + t ^ 4 / 36| ≤ |t| ^ 6 / 27 := by
  have hcos := cos_taylor_bounds t; set u : ℝ := (2 / 3 : ℝ) * (1 - cos t)
  have hgt_eq : (1 + 2 * cos t) / 3 = 1 - u := by dsimp [u]; ring
  have ht2 : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one t]
  have hu_lo : t ^ 2 / 3 - t ^ 4 / 36 ≤ u := by dsimp [u]; linarith [hcos.2.1]
  have hu_le_sq : u ≤ t ^ 2 / 3 := by dsimp [u]; linarith [hcos.1]
  have hlog := log_one_sub_cubic_bounds hu0 (by linarith)
  refine ⟨by linarith, by rw [hgt_eq]; nlinarith [sq_nonneg t, hlog.2, sq_nonneg u], ?_⟩
  have h1 : 0 ≤ (t ^ 2 / 3 - u) * (t ^ 2 / 3 + u) := mul_nonneg (by linarith) (by positivity)
  have h2 : (t ^ 2 / 3 - u) * (t ^ 2 / 3 + u) ≤ (t ^ 4 / 36) * (2 * t ^ 2 / 3) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hu3 : u ^ 3 ≤ t ^ 6 / 27 := by have := pow_le_pow_left₀ hu0 hu_le_sq 3; linarith
  rw [hgt_eq, show |t| ^ 6 = t ^ 6 by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs], abs_le]
  exact ⟨by nlinarith [sq_nonneg t, hlog.1, h1, hu3], by nlinarith [sq_nonneg t, hlog.2, h2]⟩

private lemma motzkin_outer_integral_tendsto_zero (a b : ℝ)
    (hab : ∀ t ∈ Set.uIoc a b, 1 / 2 ≤ |t| ∧ |t| ≤ Real.pi) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((sqrt (2 * Real.pi) * sqrt (3 / (2 * (n : ℝ))))⁻¹ *
      ∫ t in a..b, ((1 + 2 * cos t) / 3) ^ n)) atTop (nhds 0) := by
  let θ : ℝ := 1 - 1 / (3 * Real.pi ^ 2); have := Real.pi_gt_three
  have hθ0 : 0 ≤ θ := by dsimp [θ]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [show (0 : ℝ) < 1 / (3 * Real.pi ^ 2) by positivity]
  have houter_bound (t : ℝ) (ht1 : 1 / 2 ≤ |t|) (htp : |t| ≤ Real.pi) :
      |(1 + 2 * cos t) / 3| ≤ θ := by
    have hcos_top : cos t ≤ 1 - 1 / (2 * Real.pi ^ 2) := by
      linarith [Real.cos_le_one_sub_mul_cos_sq htp, mul_le_mul_of_nonneg_left (show (1 / 4 : ℝ) ≤
        t ^ 2 by rw [← sq_abs t]; nlinarith) (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2),
        show 2 / Real.pi ^ 2 * (1 / 4) = 1 / (2 * Real.pi ^ 2) by ring]
    dsimp [θ]; exact abs_le.mpr ⟨(by
        linarith [Real.neg_one_le_cos t, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 27)
          (by nlinarith : 27 ≤ 3 * Real.pi ^ 2)]),
      (by linarith [show 2 * (1 / (2 * Real.pi ^ 2)) = 3 * (1 / (3 * Real.pi ^ 2)) by ring])⟩
  have hbd : Tendsto (fun n : ℕ => (|b - a| / sqrt (3 * Real.pi)) *
      ((n : ℝ) ^ (2 : ℕ) * θ ^ n)) atTop (nhds 0) := by simpa using
    (tendsto_pow_const_mul_const_pow_of_lt_one 2 hθ0 hθ1).const_mul (|b - a| / sqrt (3 * Real.pi))
  refine squeeze_zero_norm' ?_ hbd; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnorm : ‖∫ t in a..b, ((1 + 2 * cos t) / 3) ^ n‖ ≤ θ ^ n * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (houter_bound t (hab t ht).1 (hab t ht).2) n
  have hinv : (sqrt (2 * Real.pi) * sqrt (3 / (2 * (n : ℝ))))⁻¹ =
      sqrt (n : ℝ) / sqrt (3 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (3 / (2 * (n : ℝ))) =
      3 * Real.pi / (n : ℝ) by field_simp [hn_pos.ne'], Real.sqrt_div (by positivity), inv_div]
  have hsq : sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]⟩
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n),
    Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), hinv]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right hsq (by positivity))
    hnorm (norm_nonneg _) (by positivity)) (by positivity)).trans_eq (by ring)

private lemma motzkin_inner_rem_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : |s * sqrt (3 / (2 * (n : ℝ)))| ≤ 1 / 2) :
    let α := sqrt (3 / (2 * (n : ℝ)))
    let r := (n : ℝ) * log ((1 + 2 * cos (s * α)) / 3) + s ^ 2 / 2
    r ≤ s ^ 2 / 8 ∧ |(n : ℝ) * r - (-(s ^ 4 / 16))| ≤ s ^ 6 / (8 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set α := sqrt (3 / (2 * (n : ℝ))); have hα_sq : α ^ 2 = 3 / (2 * (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hlog := motzkin_cos_log_bounds (s * α) hs
  have hnt2 : (n : ℝ) ^ 2 * (s * α) ^ 2 / 3 = (n : ℝ) * s ^ 2 / 2 := by
    rw [mul_pow, hα_sq]; field_simp [hn_pos.ne']
  have hnt4 : (n : ℝ) ^ 2 * (s * α) ^ 4 / 36 = s ^ 4 / 16 := by
    rw [mul_pow, show α ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq]; field_simp [hn_pos.ne']; ring
  have hnt6 : (n : ℝ) * |s * α| ^ 6 = 27 / (8 * (n : ℝ) ^ 2) * s ^ 6 := by
    rw [show |s * α| ^ 6 = (s * α) ^ 6 by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul,
      sq_abs], mul_pow, show α ^ 6 = (α ^ 2) ^ 3 by ring, hα_sq]; field_simp [hn_pos.ne']; ring
  have hq : (n : ℝ) * (-(s * α) ^ 2 / 4) = -(3 / 8 : ℝ) * s ^ 2 := by
    rw [mul_pow, hα_sq]; field_simp [hn_pos.ne']; ring
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hlog.2.1 hn_pos.le, hq], ?_⟩
  rw [show (n : ℝ) * ((n : ℝ) * log ((1 + 2 * cos (s * α)) / 3) + s ^ 2 / 2) - (-(s ^ 4 / 16)) =
      (n : ℝ) ^ 2 * (log ((1 + 2 * cos (s * α)) / 3) + (s * α) ^ 2 / 3 + (s * α) ^ 4 / 36) by
    linear_combination -hnt2 - hnt4, abs_mul, abs_sq]
  exact (mul_le_mul_of_nonneg_left hlog.2.2 (sq_nonneg (n : ℝ))).trans (by
    linarith [show (n : ℝ) * ((n : ℝ) * |s * α| ^ 6) / 27 = s ^ 6 / (8 * (n : ℝ)) by
      rw [hnt6]; field_simp [hn_pos.ne']])

private lemma motzkin_rescaled_factor {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : |s| ≤ 1 / (2 * sqrt (3 / (2 * (n : ℝ))))) :
    let α := sqrt (3 / (2 * (n : ℝ)))
    |s * α| ≤ 1 / 2 ∧ ((1 + 2 * cos (s * α)) / 3) ^ n =
      exp (-s ^ 2 / 2) * exp ((n : ℝ) * log ((1 + 2 * cos (s * α)) / 3) + s ^ 2 / 2) := by
  have hα_pos : 0 < sqrt (3 / (2 * (n : ℝ))) := Real.sqrt_pos.mpr (by positivity)
  have habs_t : |s * sqrt (3 / (2 * (n : ℝ)))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hα_pos]
    exact (mul_le_mul_of_nonneg_right hs hα_pos.le).trans_eq (by field_simp [hα_pos.ne'])
  have hpos := (motzkin_cos_log_bounds (s * sqrt (3 / (2 * (n : ℝ)))) habs_t).1
  refine ⟨habs_t, ?_⟩; rw [show ((1 + 2 * cos (s * sqrt (3 / (2 * (n : ℝ))))) / 3) ^ n =
    exp ((n : ℝ) * log ((1 + 2 * cos (s * sqrt (3 / (2 * (n : ℝ))))) / 3)) by
    rw [Real.exp_nat_mul, Real.exp_log hpos], ← Real.exp_add]; congr 1; ring

private lemma motzkin_inner_dct_tendsto :
    Tendsto (fun n : ℕ => (sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ,
      ((Set.Ioc (-(1 / (2 * sqrt (3 / (2 * (n : ℝ))))))
        (1 / (2 * sqrt (3 / (2 * (n : ℝ)))))).indicator
        (fun u => (n : ℝ) * ((1 + 2 * cos (u * sqrt (3 / (2 * (n : ℝ))))) / 3) ^ n) s -
        (n : ℝ) * exp (-s ^ 2 / 2))) atTop (nhds (-3 / 16)) := by
  let g : ℝ → ℝ := fun t => (1 + 2 * cos t) / 3; have hg_cont : Continuous g := by fun_prop
  let α : ℕ → ℝ := fun n => sqrt (3 / (2 * (n : ℝ))); let L : ℕ → ℝ := fun n => 1 / (2 * α n)
  let G : ℕ → ℝ → ℝ := fun n s => (Set.Ioc (-L n) (L n)).indicator
    (fun u => (n : ℝ) * (g (u * α n)) ^ n) s - (n : ℝ) * exp (-s ^ 2 / 2)
  have hL2 {n : ℕ} (hn : 1 ≤ n) : (L n) ^ 2 = (n : ℝ) / 6 := by
    dsimp [L, α]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]; ring
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) volume := (((hg_cont.comp
    (continuous_id.mul continuous_const)).pow n).const_mul (n : ℝ)).aestronglyMeasurable.indicator
    measurableSet_Ioc |>.sub (by fun_prop)
  have hG_bound (n : ℕ) : ∀ᵐ s ∂volume, ‖G n s‖ ≤ 392 * exp (-s ^ 2 / 4) :=
    Eventually.of_forall fun s => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : G 0 s = 0 := by
        dsimp [G]; simp only [Nat.cast_zero, zero_mul, sub_zero, Set.indicator_apply, ite_self]
      rw [h0, norm_zero]; positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs]; by_cases hs : s ∈ Set.Ioc (-L n) (L n)
    · have hfac := motzkin_rescaled_factor hn (abs_le.mpr ⟨hs.1.le, hs.2⟩)
      have hrb := motzkin_inner_rem_bound hn hfac.1
      set r : ℝ := (n : ℝ) * log (g (s * α n)) + s ^ 2 / 2
      have hr_abs : (n : ℝ) * |r| ≤ s ^ 4 / 16 + s ^ 6 / 8 := by
        have hrem : |(n : ℝ) * r - -(s ^ 4 / 16)| ≤ s ^ 6 / 8 := hrb.2.trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast (by omega : 8 ≤ 8 * n)))
        have hsub := abs_sub_abs_le_abs_sub ((n : ℝ) * r) (-(s ^ 4 / 16))
        rw [abs_mul, abs_of_pos hn_pos, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 4 / 16)] at hsub; linarith
      have hexp_s : s ^ 4 / 16 + s ^ 6 / 8 ≤ 392 * exp (s ^ 2 / 8) := by
        have h2 := pow_div_factorial_le_exp (show 0 ≤ s ^ 2 / 8 by positivity) 2
        have h3 := pow_div_factorial_le_exp (show 0 ≤ s ^ 2 / 8 by positivity) 3
        norm_num [Nat.factorial] at h2 h3; nlinarith
      have h1 := (abs_exp_sub_one_le r).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (max_le hrb.1 (by positivity))) (abs_nonneg r))
      rw [show G n s = exp (-s ^ 2 / 2) * ((n : ℝ) * (exp r - 1)) by
            dsimp [G]; rw [Set.indicator_of_mem hs, hfac.2]; ring,
          abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq (by ring :
        (n : ℝ) * (|r| * exp (s ^ 2 / 8)) = ((n : ℝ) * |r|) * exp (s ^ 2 / 8)) |>.trans
        (mul_le_mul_of_nonneg_right (hr_abs.trans hexp_s) (Real.exp_pos _).le))
        (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, mul_comm (exp (-s ^ 2 / 2)),
        mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
    · dsimp [G]; rw [Set.indicator_of_notMem hs, zero_sub, abs_neg, abs_mul, abs_of_pos hn_pos,
        abs_of_pos (Real.exp_pos _)]
      have hs2_ge : (n : ℝ) / 6 ≤ s ^ 2 := by
        rw [← hL2 hn, ← sq_abs s]; refine pow_le_pow_left₀ (by positivity) ?_ 2
        simp only [Set.mem_Ioc, not_and, not_le] at hs
        by_cases h1 : -L n < s <;> [exact (hs h1).le.trans (le_abs_self s);
          exact (by linarith : L n ≤ -s).trans (neg_le_abs s)]
      have hhex : (n : ℝ) * exp (-s ^ 2 / 4) ≤ 24 := by
        have h3 : (n : ℝ) / 24 * exp (-((n : ℝ) / 24)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith [Real.add_one_le_exp ((n : ℝ) / 24)]
        linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith : -s ^ 2 / 4 ≤ -((n : ℝ) / 24))) (by positivity : (0 : ℝ) ≤ n)]
      rw [show exp (-s ^ 2 / 2) = exp (-s ^ 2 / 4) * exp (-s ^ 2 / 4) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right hhex (Real.exp_pos (-s ^ 2 / 4)).le,
        Real.exp_pos (-s ^ 2 / 4)]
  have hL_top : Tendsto L atTop atTop := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]; rw [← hL2 hn, Real.sqrt_sq (by dsimp [L, α]; positivity)])
  have hG_lim : ∀ᵐ s ∂volume,
      Tendsto (fun n : ℕ => G n s) atTop (nhds (-(s ^ 4 / 16) * exp (-s ^ 2 / 2))) :=
    Eventually.of_forall fun s => by
    let r : ℕ → ℝ := fun n => (n : ℝ) * log (g (s * α n)) + s ^ 2 / 2
    have hnr_bd : Tendsto (fun n : ℕ => s ^ 6 / (8 * (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) tendsto_natCast_atTop_atTop)
    have hnr_lim : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (nhds (-(s ^ 4 / 16))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ hnr_bd)
      filter_upwards [hL_top.eventually (eventually_gt_atTop |s|), eventually_ge_atTop 1] with n
        hL hn; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact (motzkin_inner_rem_bound hn (motzkin_rescaled_factor hn hL.le).1).2
    have hr_zero : Tendsto r atTop (nhds 0) :=
      (hnr_lim.div_atTop tendsto_natCast_atTop_atTop).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)])
    refine (mul_comm (exp (-s ^ 2 / 2)) (-(s ^ 4 / 16)) ▸
      (tendsto_mul_exp_sub_one hr_zero hnr_lim).const_mul (exp (-s ^ 2 / 2))).congr' (by
      filter_upwards [hL_top.eventually (eventually_gt_atTop |s|), eventually_ge_atTop 1] with n
        hL hn; have hs_mem : s ∈ Set.Ioc (-L n) (L n) := ⟨(abs_lt.mp hL).1, (abs_lt.mp hL).2.le⟩
      dsimp [G]; rw [Set.indicator_of_mem hs_mem, (motzkin_rescaled_factor hn hL.le).2]; ring)
  have hdct := (MeasureTheory.tendsto_integral_of_dominated_convergence (fun s : ℝ => 392 * exp
    (-s ^ 2 / 4)) hG_meas ((integrable_exp_neg_div (by norm_num : (0 : ℝ) < 4)).const_mul 392)
    hG_bound hG_lim).const_mul (sqrt (2 * Real.pi))⁻¹
  rwa [show (sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, -(s ^ 4 / 16) * exp (-s ^ 2 / 2) = -3 / 16 by
    rw [show (fun s : ℝ => -(s ^ 4 / 16) * exp (-s ^ 2 / 2)) = fun s : ℝ => -(1 / 16 : ℝ) *
      (s ^ 4 * exp (-s ^ 2 / 2)) from funext fun s => by ring, MeasureTheory.integral_const_mul,
      integral_pow_four_mul_exp_neg_half]; field_simp [Real.sqrt_pos.mpr (by positivity :
        0 < 2 * Real.pi) |>.ne']] at hdct

/-! ### Section 4: Section 4.1 `eq:ucond` Fourth-Order Term -/

/-- Refutation of `eq:ucond` (`rhbridge.tex:518-524`) for `probMotzkinWalk`: `σ^2 = 2/3, ξ = -2,
θ = 8` gives bracket `3 / 16`, while `n (b_n^{<∞} √(2π n (2/3)) - 1) → -3 / 16 ≠ 0`, refuting
`O(1/n^2)`. -/
theorem eq_ucond_order_false_probMotzkin :
    (probMotzkinWalk.evalPReal 1 = 1 ∧ probMotzkinWalk.derivPReal 1 = 0 ∧
      probMotzkinWalk.deriv2PReal 1 = 2 / 3 ∧ iteratedDeriv 3 probMotzkinWalk.evalPReal 1 = -2 ∧
      iteratedDeriv 4 probMotzkinWalk.evalPReal 1 = 8 ∧
      (let σ2 := probMotzkinWalk.deriv2PReal 1
       let ξ := iteratedDeriv 3 probMotzkinWalk.evalPReal 1
       let θ := iteratedDeriv 4 probMotzkinWalk.evalPReal 1
       (σ2 ^ 2 + (1 / 2) * σ2 * ξ - (1 / 8) * σ2 * θ + (3 / 8) * σ2 ^ 3 +
         (5 / 24) * ξ ^ 2) / σ2 ^ 3 = 3 / 16)) ∧
    (Filter.Tendsto (fun n : ℕ => (n : ℝ) * ((probMotzkinWalk.unboundedBridgeCount n : ℝ) *
        Real.sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) - 1)) Filter.atTop (nhds (-3 / 16)) ∧
      ¬ Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((probMotzkinWalk.unboundedBridgeCount n : ℝ) *
        Real.sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) - 1 + (3 / 16) / (n : ℝ) ^ 2))
        Filter.atTop (nhds 0)) := by
  have hder2 : probMotzkinWalk.deriv2PReal 1 = 2 / 3 := Complex.ofReal_injective (by
    have h := probMotzkinWalk_deriv2P (1 : ℂ)
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, probMotzkinWalk.deriv2P_ofReal] at h
    norm_num at h; simpa using h)
  have hder3 : iteratedDeriv 3 probMotzkinWalk.evalPReal 1 = -2 := by
    rw [iteratedDeriv_probMotzkinP_of_ge_two (by decide) (by norm_num)]; norm_num [Nat.factorial]
  have hder4 : iteratedDeriv 4 probMotzkinWalk.evalPReal 1 = 8 := by
    rw [iteratedDeriv_probMotzkinP_of_ge_two (by decide) (by norm_num)]; norm_num [Nat.factorial]
  have houter_L := motzkin_outer_integral_tendsto_zero (-Real.pi) (-1 / 2) fun t ht => by
    rw [Set.uIoc_of_le (by linarith [Real.pi_gt_three])] at ht
    rw [abs_of_neg (by linarith [ht.2])]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have houter_R := motzkin_outer_integral_tendsto_zero (1 / 2) Real.pi fun t ht => by
    rw [Set.uIoc_of_le (by linarith [Real.pi_gt_three])] at ht
    rw [abs_of_pos (by linarith [ht.1])]; exact ⟨by linarith [ht.1], ht.2⟩
  let g : ℝ → ℝ := fun t => (1 + 2 * cos t) / 3; have hg_cont : Continuous g := by fun_prop
  let α : ℕ → ℝ := fun n => sqrt (3 / (2 * (n : ℝ))); let L : ℕ → ℝ := fun n => 1 / (2 * α n)
  have hmain : Tendsto (fun n : ℕ => (n : ℝ) * ((probMotzkinWalk.unboundedBridgeCount n : ℝ) *
      sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) - 1)) atTop (nhds (-3 / 16)) := by
    have hcomb := (houter_L.add motzkin_inner_dct_tendsto).add houter_R
    rw [zero_add, add_zero] at hcomb; refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hα_pos : 0 < α n := Real.sqrt_pos.mpr (by positivity)
    have hi (a b : ℝ) : IntervalIntegrable (fun t => (g t) ^ n) volume a b :=
      (hg_cont.pow n).intervalIntegrable a b
    have hsplit_pi : ∫ t in (-Real.pi)..Real.pi, (g t) ^ n =
        (∫ t in (-Real.pi)..(-1 / 2), (g t) ^ n) + (∫ t in (-1 / 2)..(1 / 2), (g t) ^ n) +
          ∫ t in (1 / 2)..Real.pi, (g t) ^ n := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (1 / 2)) (hi (1 / 2)
        Real.pi), ← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-1 / 2))
        (hi (-1 / 2) (1 / 2))]
    have hsubst : ∫ s in (-L n)..(L n), (g (s * α n)) ^ n =
        (α n)⁻¹ * ∫ t in (-1 / 2)..(1 / 2), (g t) ^ n := by
      have hL_mul : L n * α n = 1 / 2 := by dsimp [L]; field_simp [hα_pos.ne']
      simpa [hL_mul, show -L n * α n = -1 / 2 by rw [neg_mul, hL_mul]; ring, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_right (f := fun t => (g t) ^ n)
          (a := -L n) (b := L n) hα_pos.ne'
    have hG_int : ∫ s : ℝ, ((Set.Ioc (-L n) (L n)).indicator (fun u => (n : ℝ) *
        (g (u * α n)) ^ n) s - (n : ℝ) * exp (-s ^ 2 / 2)) =
        (n : ℝ) * ((α n)⁻¹ * (∫ t in (-1 / 2)..(1 / 2), (g t) ^ n) - sqrt (2 * Real.pi)) := by
      have hint_ind : Integrable (fun u => (Set.Ioc (-L n) (L n)).indicator
          (fun u => (n : ℝ) * (g (u * α n)) ^ n) u) := ((by fun_prop : Continuous fun u : ℝ =>
        (n : ℝ) * (g (u * α n)) ^ n).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
      rw [MeasureTheory.integral_sub hint_ind ((integrable_exp_neg_div (by norm_num :
          (0 : ℝ) < 2)).const_mul _), MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ L n by dsimp [L]; positivity]),
        intervalIntegral.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_exp_neg_half, hsubst]; ring
    have h2pi_ne : sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hcoef : (1 / (2 * Real.pi)) * sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) =
        (sqrt (2 * Real.pi) * α n)⁻¹ := by
      have hsq : sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) = sqrt (2 * Real.pi) / α n := by
        dsimp [α]; rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hn_pos.ne']
      rw [hsq]; field_simp [h2pi_ne, hα_pos.ne']; rw [Real.sq_sqrt (by positivity)]
    dsimp only [g, α, L] at hG_int hsplit_pi hcoef ⊢
    rw [hG_int, probMotzkin_cos_integral n, mul_right_comm (1 / (2 * Real.pi)), hcoef, hsplit_pi]
    field_simp [h2pi_ne, show sqrt (3 / (2 * (n : ℝ))) ≠ 0 from hα_pos.ne']; ring
  refine ⟨⟨by rw [probMotzkinWalk_evalPReal]; norm_num,
    by rw [probMotzkinWalk_derivPReal]; norm_num, hder2, hder3, hder4,
    by dsimp only; rw [hder2, hder3, hder4]; norm_num⟩, ⟨hmain, fun hbad => ?_⟩⟩
  have hinv_n : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) * ((probMotzkinWalk.unboundedBridgeCount n : ℝ) *
      sqrt (2 * Real.pi * (n : ℝ) * (2 / 3)) - 1)) atTop (nhds 0) := by
    simpa only [mul_zero, sub_zero] using ((hinv_n.mul hbad).sub
      (hinv_n.const_mul (3 / 16 : ℝ))).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]; ring)
  exact absurd (tendsto_nhds_unique hmain h0) (by norm_num)

end

end Papers.arxiv_2506_02982
