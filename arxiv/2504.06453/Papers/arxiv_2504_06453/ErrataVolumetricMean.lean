module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.ErrataCounterexamples
public import Papers.arxiv_2504_06453.WassersteinConvergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volumetric Small-Ball Counterexample for Exponential Small-Ball Decay

This module constructs an explicit i.i.d. locally stationary covariate model under standard Lean
axioms establishing the necessity of Ferraty–Vieu's volumetric small-ball scaling
`HasVolumetricSmallBall` for stochastic boundedness `nwJ⁻¹ = O_P(1)` under exponential small-ball
decay `φ(h) = exp(-1 / h)`.

## Main declarations

* `e6ExpRowMeasure`, `instIsProbabilityMeasureE6ExpRowMeasure`, `e6ExpMap`, `e6ExpCovariate`,
  `e6ExpSmallBallPhi`, `e6ExpBandwidth`, `isLocallyStationaryArray_e6Exp`,
  `isSmallBallProcess_e6Exp`, `lipschitzOnWith_e6ExpSmallBallPhi`,
  `not_exists_hasVolumetricSmallBall_e6ExpSmallBallPhi`, `isRegularBandwidth_e6ExpBandwidth`,
  `exists_isBlockingSeq_e6Exp`, `isArithmeticBetaMixing_e6Exp`, `card_active_half_ge`,
  `not_isAsymptoticBigOInProbability_nwJ_inv_e6Exp`.

## Source correspondence

Corresponds to statement discrepancies documented in `README.md#formalization-notes` for
`wasslsfts.tex` (`arXiv:2504.06453v1`):
* Assumption 3 (`\label{Assumption: small ball}`, lines 342–349) and Section 2.3 exponential
  small-ball examples.
* Proposition 4 (`\label{lemma: J1 is Op(1)}`, lines 822–827) and Appendix C.2
  (`\label{Appendix: Proof of J1 is Op(1)}`, lines 1043–1050).

## Formalization notes

Demonstrates that under exponential small-ball decay `φ(h) = exp(-1 / h)` (even with `φ`
`2`-Lipschitz on `[0, 1 / 2]` and all standing local-stationarity, kernel, small-ball, bandwidth,
blocking, and `β`-mixing conditions satisfied), `HasVolumetricSmallBall` fails and `nwJ⁻¹` diverges
in probability (`𝔼[nwJ] = O(√h_T) → 0` while `P(0 < nwJ) → 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Necessity of Volumetric Small-Ball Scaling for Denominator Boundedness -/

/-- Row probability measure consisting of `T` i.i.d. Uniform`[0, 1]` coordinates on `Fin T → ℝ`. -/
def e6ExpRowMeasure (T : ℕ) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ : Fin T ↦ unitIntervalMeasure

/-- Every row measure `e6ExpRowMeasure T` is a probability measure. -/
instance instIsProbabilityMeasureE6ExpRowMeasure (T : ℕ) :
    IsProbabilityMeasure (e6ExpRowMeasure T) := by
  unfold e6ExpRowMeasure; infer_instance

/-- Monotone transformation mapping Uniform`(0, 1]` draws to a real random variable with
exponential small-ball probability `2 * exp(-1 / h)` near `0`. -/
def e6ExpMap (z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ 1 then 1 / (-Real.log (z / 2)) else 1

/-- I.i.d. real covariate array `X_{T,a}(ω) = e6ExpMap (ω a)` under `e6ExpRowMeasure T`. -/
def e6ExpCovariate (T : ℕ) (a : Fin T) (ω : Fin T → ℝ) : ℝ :=
  e6ExpMap (ω a)

/-- Exponential small-ball function `φ(h) = exp(-1 / h)` for `h > 0` and `0` for `h ≤ 0`. -/
def e6ExpSmallBallPhi (h : ℝ) : ℝ :=
  if 0 < h then Real.exp (-1 / h) else 0

/-- Logarithmic bandwidth schedule `h(T) = 4 / log(T + 16)`. -/
def e6ExpBandwidth (T : ℕ) : ℝ :=
  4 / Real.log ((T : ℝ) + 16)

private lemma measurable_e6ExpMap : Measurable e6ExpMap := by
  unfold e6ExpMap
  exact Measurable.ite measurableSet_Ioc
    (measurable_const.div (Real.measurable_log.comp (measurable_id.div_const 2)).neg)
    measurable_const

private lemma measurable_e6ExpCovariate (T : ℕ) (a : Fin T) : Measurable (e6ExpCovariate T a) :=
  measurable_e6ExpMap.comp (measurable_pi_apply a)

private lemma map_e6ExpCovariate (T : ℕ) (a : Fin T) :
    Measure.map (e6ExpCovariate T a) (e6ExpRowMeasure T) =
      Measure.map e6ExpMap unitIntervalMeasure := by
  change Measure.map (e6ExpMap ∘ Function.eval a)
    (Measure.pi fun _ : Fin T ↦ unitIntervalMeasure) = _
  rw [← Measure.map_map measurable_e6ExpMap (measurable_pi_apply a),
    (measurePreserving_eval (fun _ : Fin T ↦ unitIntervalMeasure) a).map_eq]

private lemma two_mul_exp_neg_inv_lt_one {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    2 * Real.exp (-1 / h) < 1 := by
  have h2_le : 2 ≤ 1 / h := (le_div_iff₀ hh.1).mpr (by linarith [hh.2])
  have hexp_le : Real.exp (-1 / h) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hexp2_gt : 2 < Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have hexp_neg2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two hexp2_gt
  linarith

private lemma preimage_e6ExpMap_ball_inter_Icc {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    e6ExpMap ⁻¹' {z : ℝ | dist (0 : ℝ) z ≤ h} ∩ Set.Icc 0 1 =
      Set.Ioc 0 (2 * Real.exp (-1 / h)) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨hdist, hz0, hz1⟩
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · simp only [e6ExpMap, lt_irrefl, false_and, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg,
        abs_one] at hdist
      linarith [hh.2]
    · have hz_mem : 0 < z ∧ z ≤ 1 := ⟨hz_pos, hz1⟩
      have hlog_neg : Real.log (z / 2) < 0 :=
        Real.log_neg (by positivity) (by linarith)
      have hneg_pos : 0 < -Real.log (z / 2) := neg_pos.mpr hlog_neg
      rw [Real.dist_eq, zero_sub, abs_neg, e6ExpMap,
        ite_eq_left_iff.mpr fun hc ↦ (hc hz_mem).elim,
        abs_of_pos (one_div_pos.mpr hneg_pos)] at hdist
      have hinv : 1 / h ≤ -Real.log (z / 2) := (one_div_le hneg_pos hh.1).mp hdist
      have hlog_le : Real.log (z / 2) ≤ -1 / h := by rw [neg_div]; linarith
      have hz2_le : z / 2 ≤ Real.exp (-1 / h) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        exact hlog_le
      exact ⟨hz_pos, by linarith⟩
  · rintro ⟨hz_pos, hz_le⟩
    have hz1 : z ≤ 1 := hz_le.trans (two_mul_exp_neg_inv_lt_one hh).le
    have hz_mem : 0 < z ∧ z ≤ 1 := ⟨hz_pos, hz1⟩
    have hlog_le : Real.log (z / 2) ≤ -1 / h :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)
    have hneg_ge : 1 / h ≤ -Real.log (z / 2) := by rw [neg_div] at hlog_le; linarith
    have hneg_pos : 0 < -Real.log (z / 2) := lt_of_lt_of_le (one_div_pos.mpr hh.1) hneg_ge
    refine ⟨?_, hz_pos.le, hz1⟩
    rw [Real.dist_eq, zero_sub, abs_neg, e6ExpMap,
      ite_eq_left_iff.mpr fun hc ↦ (hc hz_mem).elim,
      abs_of_pos (one_div_pos.mpr hneg_pos)]
    exact (one_div_le hneg_pos hh.1).mpr hneg_ge

private lemma e6Exp_smallBall_prob_eq {T : ℕ} (a : Fin T) {h : ℝ}
    (hh : h ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (e6ExpRowMeasure T).real {ω | dist (0 : ℝ) (e6ExpCovariate T a ω) ≤ h} =
      2 * e6ExpSmallBallPhi h := by
  have hm_ball : MeasurableSet {z : ℝ | dist (0 : ℝ) z ≤ h} :=
    measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
  have hpre : {ω : Fin T → ℝ | dist (0 : ℝ) (e6ExpCovariate T a ω) ≤ h} =
      e6ExpCovariate T a ⁻¹' {z : ℝ | dist (0 : ℝ) z ≤ h} := rfl
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_e6ExpCovariate T a) hm_ball,
    map_e6ExpCovariate T a, Measure.map_apply measurable_e6ExpMap hm_ball,
    Measure.restrict_apply (measurable_e6ExpMap hm_ball), preimage_e6ExpMap_ball_inter_Icc hh,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity),
    e6ExpSmallBallPhi, ite_eq_left_iff.mpr fun hc ↦ (hc hh.1).elim]

/-- `e6ExpCovariate` satisfies `IsLocallyStationaryArray` with `X = Xstat`, `U = 0`, `ρ = 2`,
and `C_U = 1`. -/
theorem isLocallyStationaryArray_e6Exp :
    IsLocallyStationaryArray e6ExpCovariate (fun _ ↦ e6ExpCovariate) (fun _ _ _ _ ↦ 0)
      e6ExpRowMeasure 2 1 where
  ρ_pos := zero_lt_two
  C_U_pos := zero_lt_one
  measurable_X := measurable_e6ExpCovariate
  measurable_Xstat _ _ := measurable_e6ExpCovariate
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ le_rfl
  dist_le _ _ _ _ := Eventually.of_forall fun _ ↦ by simp
  integrable_rpow_U _ _ _ _ := integrable_const _
  integral_rpow_U_lt _ _ _ _ := by simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  identDistrib_Xstat _ _ T t s := by rw [map_e6ExpCovariate T t, map_e6ExpCovariate T s]

private lemma exp_neg_inv_le_self {u : ℝ} (hu : 0 < u) : Real.exp (-1 / u) ≤ u := by
  have h1 : 1 / u ≤ Real.exp (1 / u) := by linarith [Real.add_one_le_exp (1 / u)]
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hu) h1

/-- `e6ExpCovariate` satisfies `IsSmallBallProcess` around `{0}` with exponential small-ball
function `e6ExpSmallBallPhi`, radius `h₀ = 1 / 2`, and `C_low = C_high = 2`. -/
theorem isSmallBallProcess_e6Exp :
    IsSmallBallProcess (fun _ ↦ e6ExpCovariate) e6ExpRowMeasure {0} e6ExpSmallBallPhi
      (fun _ ↦ 1) (1 / 2) 2 2 1 1 where
  S_nonempty := Set.singleton_nonempty 0
  h₀_pos := by norm_num
  C_low_pos := zero_lt_two
  C_low_le_C_high := le_rfl
  ψ_min_pos := zero_lt_one
  ψ_min_le_ψ_max := le_rfl
  ψ_bounds _ _ := ⟨le_rfl, le_rfl⟩
  φ_pos h hh := by simp only [e6ExpSmallBallPhi, hh.1, ↓reduceIte]; exact Real.exp_pos _
  tendsto_φ_zero := by
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
      (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    · simp only [e6ExpSmallBallPhi, hh.out, ↓reduceIte]; positivity
    · simp only [e6ExpSmallBallPhi, hh.out, ↓reduceIte, id_eq]
      exact exp_neg_inv_le_self hh.out
  smallBall_lower _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx, e6Exp_smallBall_prob_eq t hh, mul_one]
  smallBall_upper _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx, e6Exp_smallBall_prob_eq t hh, mul_one]

private lemma sq_div_exp_le_two (u : ℝ) (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hu2 : u ^ 2 / 2 ≤ Real.exp u := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  linarith

/-- `e6ExpSmallBallPhi` is `2`-Lipschitz (and therefore absolutely continuous) on `[0, 1 / 2]`. -/
theorem lipschitzOnWith_e6ExpSmallBallPhi :
    LipschitzOnWith 2 e6ExpSmallBallPhi (Set.Icc 0 (1 / 2)) := by
  have hle : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) (1 / 2) → y ∈ Set.Icc (0 : ℝ) (1 / 2) → x ≤ y →
      |e6ExpSmallBallPhi y - e6ExpSmallBallPhi x| ≤ 2 * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp only [e6ExpSmallBallPhi, hlt, lt_irrefl, ↓reduceIte, sub_zero,
          abs_of_pos (Real.exp_pos _)]
        linarith [exp_neg_inv_le_self hlt]
      · have hy_pos : 0 < y := hx_pos.trans hlt
        let g : ℝ → ℝ := fun t ↦ Real.exp ((-1 : ℝ) * t⁻¹)
        let B : ℝ → ℝ := fun t ↦ g x + 2 * (t - x)
        have hderiv : ∀ t ∈ Set.Icc x y,
            HasDerivAt g ((1 / t ^ 2) * g t) t := fun t ht ↦ by
          have ht_pos : 0 < t := hx_pos.trans_le ht.1
          have h1 : HasDerivAt (fun z : ℝ ↦ (-1 : ℝ) * z⁻¹) (1 / t ^ 2) t :=
            ((hasDerivAt_inv ht_pos.ne').const_mul (-1 : ℝ)).congr_deriv (by ring)
          exact (h1.exp).congr_deriv (by dsimp [g]; ring)
        have hcont : ContinuousOn g (Set.Icc x y) :=
          fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
        have hd_right : ∀ t ∈ Set.Ico x y,
            HasDerivWithinAt g ((1 / t ^ 2) * g t) (Set.Ici t) t :=
          fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
        have hB_deriv : ∀ t ∈ Set.Ico x y, HasDerivWithinAt B 2 (Set.Ici t) t := fun t _ ↦
          ((((hasDerivAt_id' t).sub_const x).const_mul 2).const_add (g x)
            |>.congr_deriv (by ring)).hasDerivWithinAt
        have hbound : ∀ t ∈ Set.Ico x y, (1 / t ^ 2) * g t ≤ 2 := fun t ht ↦ by
          have ht_pos : 0 < t := hx_pos.trans_le ht.1
          simpa [g, one_div, inv_pow] using sq_div_exp_le_two t⁻¹ (by positivity)
        have hupper : g y ≤ B y :=
          image_le_of_deriv_right_le_deriv_boundary hcont hd_right (by simp [B])
            (by fun_prop) hB_deriv hbound ⟨hlt.le, le_rfl⟩
        have hmono : g x ≤ g y := by
          apply Real.exp_le_exp.mpr
          have := one_div_le_one_div_of_le hx_pos hlt.le
          simp only [one_div] at this
          linarith
        have hgx : e6ExpSmallBallPhi x = g x := by
          simp [e6ExpSmallBallPhi, hx_pos, g, div_eq_mul_inv]
        have hgy : e6ExpSmallBallPhi y = g y := by
          simp [e6ExpSmallBallPhi, hy_pos, g, div_eq_mul_inv]
        rw [hgx, hgy, abs_of_nonneg (sub_nonneg.mpr hmono)]
        dsimp [B] at hupper
        linarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_sub_comm (e6ExpSmallBallPhi x) (e6ExpSmallBallPhi y)]
    exact hle hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle hy hx hyx

private lemma integral_e6ExpSmallBallPhi_scale_le {h : ℝ} (hh0 : 0 < h) (hh4 : h ≤ 1 / 4) :
    ∫ s in Set.Icc (0 : ℝ) 1, e6ExpSmallBallPhi (s * h) ≤ 2 * √h * e6ExpSmallBallPhi h := by
  have hsh_sqrt : √h ≤ 1 / 2 := by
    have h14 : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hh4).trans_eq h14
  have hsqrt_pos : 0 < √h := Real.sqrt_pos.mpr hh0
  have hφ_pos : 0 < e6ExpSmallBallPhi h := by
    simp only [e6ExpSmallBallPhi, hh0, ↓reduceIte]; exact Real.exp_pos _
  let dom : ℝ → ℝ := fun s ↦
    √h * e6ExpSmallBallPhi h + (Set.Ioc (1 - √h) 1).indicator (fun _ ↦ e6ExpSmallBallPhi h) s
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, e6ExpSmallBallPhi (s * h) ≤ dom s := by
    intro s hs
    dsimp [dom]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp only [zero_mul, e6ExpSmallBallPhi, lt_irrefl, ↓reduceIte]
      exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ hφ_pos.le) _)
    · by_cases hs_cut : s ≤ 1 - √h
      · have hprod : s * (1 + √h) ≤ 1 := by
          calc s * (1 + √h) ≤ (1 - √h) * (1 + √h) :=
                mul_le_mul_of_nonneg_right hs_cut (by positivity)
            _ = 1 - h := by nlinarith [Real.sq_sqrt hh0.le]
            _ ≤ 1 := by linarith
        have h1_s : 1 + √h ≤ 1 / s := (le_div_iff₀ hs_pos).mpr (by linarith)
        have hdiv_h : 1 / h + 1 / √h ≤ 1 / (s * h) := by
          have hm := div_le_div_of_nonneg_right h1_s hh0.le
          have hsq : √h / h = 1 / √h := by
            rw [div_eq_div_iff hh0.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hh0.le]
          rwa [add_div, div_div, hsq] at hm
        have hexp_le : Real.exp (-1 / (s * h)) ≤ √h * Real.exp (-1 / h) := by
          calc Real.exp (-1 / (s * h))
              ≤ Real.exp (-1 / √h + (-1 / h)) :=
                Real.exp_le_exp.mpr (by rw [neg_div, neg_div, neg_div]; linarith)
            _ = Real.exp (-1 / √h) * Real.exp (-1 / h) := Real.exp_add _ _
            _ ≤ √h * Real.exp (-1 / h) :=
                mul_le_mul_of_nonneg_right (exp_neg_inv_le_self hsqrt_pos) (Real.exp_pos _).le
        have hsh_pos : 0 < s * h := mul_pos hs_pos hh0
        simp only [e6ExpSmallBallPhi, hsh_pos, hh0, ↓reduceIte]
        exact le_add_of_le_of_nonneg hexp_le
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
      · push Not at hs_cut
        have hmem_ind : s ∈ Set.Ioc (1 - √h) 1 := ⟨hs_cut, hs.2⟩
        have hsh_le : s * h ≤ h := mul_le_of_le_one_left hh0.le hs.2
        have hsh_pos : 0 < s * h := mul_pos hs_pos hh0
        have hexp_le : Real.exp (-1 / (s * h)) ≤ Real.exp (-1 / h) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le hsh_pos hsh_le
        simp only [e6ExpSmallBallPhi, hsh_pos, hh0, ↓reduceIte, Set.indicator_of_mem hmem_ind]
        linarith [mul_nonneg hsqrt_pos.le (Real.exp_pos (-1 / h)).le]
  have hlip_s : ContinuousOn (fun s : ℝ ↦ e6ExpSmallBallPhi (s * h)) (Set.Icc 0 1) :=
    lipschitzOnWith_e6ExpSmallBallPhi.continuousOn.comp
      (continuous_id.mul continuous_const).continuousOn
      fun s hs ↦ ⟨mul_nonneg hs.1 hh0.le,
        (mul_le_of_le_one_left hh0.le hs.2).trans (hh4.trans (by norm_num))⟩
  have hint_dom : IntegrableOn dom (Set.Icc 0 1) volume :=
    (integrableOn_const measure_Icc_lt_top.ne).add
      ((integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Ioc)
  calc ∫ s in Set.Icc (0 : ℝ) 1, e6ExpSmallBallPhi (s * h)
      ≤ ∫ s in Set.Icc (0 : ℝ) 1, dom s :=
        setIntegral_mono_on hlip_s.integrableOn_Icc hint_dom measurableSet_Icc hpt
    _ = (∫ _ in Set.Icc (0 : ℝ) 1, √h * e6ExpSmallBallPhi h) +
          ∫ s in Set.Icc (0 : ℝ) 1,
            (Set.Ioc (1 - √h) 1).indicator (fun _ ↦ e6ExpSmallBallPhi h) s :=
        integral_add (integrableOn_const measure_Icc_lt_top.ne)
          ((integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Ioc)
    _ = 2 * √h * e6ExpSmallBallPhi h := by
        have hsub : Set.Ioc (1 - √h) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
          fun z hz ↦ ⟨by linarith [hz.1, hsh_sqrt], hz.2⟩
        rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal
          zero_le_one, one_smul, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr hsub, setIntegral_const, Measure.real, Real.volume_Ioc,
          show 1 - (1 - √h) = √h by ring, ENNReal.toReal_ofReal hsqrt_pos.le, smul_eq_mul]
        ring

/-- `e6ExpSmallBallPhi` violates `HasVolumetricSmallBall` on `(0, 1 / 2]` for every candidate
constant `c_φ : ℝ`. -/
theorem not_exists_hasVolumetricSmallBall_e6ExpSmallBallPhi :
    ¬ ∃ c_φ : ℝ, HasVolumetricSmallBall e6ExpSmallBallPhi (1 / 2) c_φ := by
  rintro ⟨c_φ, hvol⟩
  have hc_pos : 0 < c_φ := hvol.c_φ_pos
  let h : ℝ := min (1 / 4) ((c_φ / 3) ^ 2)
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh4 : h ≤ 1 / 4 := min_le_left _ _
  have hh_mem : h ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hh_pos, hh4.trans (by norm_num)⟩
  have hsqrt_le : √h ≤ c_φ / 3 := by
    calc √h ≤ √((c_φ / 3) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c_φ / 3 := Real.sqrt_sq (by positivity)
  have hge := hvol.integral_φ_ge h hh_mem
  have hle := integral_e6ExpSmallBallPhi_scale_le hh_pos hh4
  have hφ_pos : 0 < e6ExpSmallBallPhi h := by
    simp only [e6ExpSmallBallPhi, hh_pos, ↓reduceIte]; exact Real.exp_pos _
  have h2sqrt : 2 * √h < c_φ := by linarith
  nlinarith

private lemma e6ExpBandwidth_pos (T : ℕ) : 0 < e6ExpBandwidth T :=
  div_pos (by norm_num) (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) T]))

private lemma e6ExpBandwidth_ge_half_rpow (T : ℕ) :
    (1 / 2 : ℝ) * ((T : ℝ) + 16) ^ (-(1 / 8 : ℝ)) ≤ e6ExpBandwidth T := by
  set M : ℝ := (T : ℝ) + 16
  have hM_pos : 0 < M := by positivity
  have hlog_pos : 0 < Real.log M := Real.log_pos (by dsimp [M]; linarith)
  have h1 : Real.log (M ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log M := Real.log_rpow hM_pos _
  have h2 : Real.log (M ^ (1 / 8 : ℝ)) ≤ M ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos _)
  rw [e6ExpBandwidth, show (T : ℝ) + 16 = M from rfl]
  calc (1 / 2 : ℝ) * M ^ (-(1 / 8 : ℝ))
      = 4 / (8 * M ^ (1 / 8 : ℝ)) := by rw [Real.rpow_neg hM_pos.le]; field_simp; ring
    _ ≤ 4 / Real.log M := div_le_div_of_nonneg_left (by norm_num) hlog_pos (by linarith)

private lemma e6ExpSmallBallPhi_e6ExpBandwidth_eq (T : ℕ) :
    e6ExpSmallBallPhi (e6ExpBandwidth T) = ((T : ℝ) + 16) ^ (-(1 / 4 : ℝ)) := by
  set M : ℝ := (T : ℝ) + 16
  have hlog_pos : 0 < Real.log M :=
    Real.log_pos (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) T])
  have hh_pos : 0 < e6ExpBandwidth T := e6ExpBandwidth_pos T
  rw [e6ExpSmallBallPhi, ite_eq_left_iff.mpr fun hc ↦ (hc hh_pos).elim, e6ExpBandwidth]
  have hexp : -1 / (4 / Real.log M) = -(1 / 4 : ℝ) * Real.log M := by field_simp
  rw [show (T : ℝ) + 16 = M from rfl, hexp, mul_comm, ← Real.rpow_def_of_pos (by positivity)]

private lemma e6ExpSmallBallPhi_half_e6ExpBandwidth_eq (T : ℕ) :
    e6ExpSmallBallPhi (e6ExpBandwidth T / 2) = ((T : ℝ) + 16) ^ (-(1 / 2 : ℝ)) := by
  set M : ℝ := (T : ℝ) + 16
  have hlog_pos : 0 < Real.log M :=
    Real.log_pos (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) T])
  have hh2_pos : 0 < e6ExpBandwidth T / 2 := half_pos (e6ExpBandwidth_pos T)
  rw [e6ExpSmallBallPhi, ite_eq_left_iff.mpr fun hc ↦ (hc hh2_pos).elim, e6ExpBandwidth]
  have hexp : -1 / ((4 / Real.log M) / 2) = -(1 / 2 : ℝ) * Real.log M := by field_simp; ring
  rw [show (T : ℝ) + 16 = M from rfl, hexp, mul_comm, ← Real.rpow_def_of_pos (by positivity)]

/-- `e6ExpBandwidth` satisfies `IsRegularBandwidth` for `e6ExpSmallBallPhi`. -/
theorem isRegularBandwidth_e6ExpBandwidth :
    IsRegularBandwidth e6ExpBandwidth e6ExpSmallBallPhi where
  eventually_pos := Eventually.of_forall e6ExpBandwidth_pos
  tendsto_zero := tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 16 tendsto_natCast_atTop_atTop))
  tendsto_rate_atTop := by
    have hbase : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) * ((T : ℝ) + 16) ^ (1 / 8 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        (tendsto_atTop_add_const_right atTop 16 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 16] with T hT16
    rw [e6ExpSmallBallPhi_e6ExpBandwidth_eq]
    set M : ℝ := (T : ℝ) + 16
    have hM_pos : 0 < M := by positivity
    have hT_ge : M / 4 ≤ (T : ℝ) := by
      have : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT16
      dsimp [M]; linarith
    have hsqrt_ge : (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (1 / 2 : ℝ) * √M = √(M / 4) := by
            rw [Real.sqrt_div hM_pos.le, show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
        _ ≤ √(T : ℝ) := Real.sqrt_le_sqrt hT_ge
    calc (1 / 4 : ℝ) * M ^ (1 / 8 : ℝ)
        = ((1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * M ^ (-(1 / 8 : ℝ))) *
            M ^ (-(1 / 4 : ℝ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hM_pos, mul_assoc, ← Real.rpow_add hM_pos]; norm_num
      _ ≤ √(T : ℝ) * e6ExpBandwidth T * M ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hsqrt_ge (e6ExpBandwidth_ge_half_rpow T) (by positivity) (by positivity))
            (by positivity)

/-- Existence of a valid Bernstein blocking sequence for `e6ExpBandwidth` and
`e6ExpSmallBallPhi`. -/
theorem exists_isBlockingSeq_e6Exp :
    ∃ q : ℕ → ℕ, IsBlockingSeq e6ExpBandwidth e6ExpSmallBallPhi q :=
  exists_isBlockingSeq_of_isRegularBandwidth isRegularBandwidth_e6ExpBandwidth

/-- `e6ExpCovariate` is i.i.d. across coordinates, hence satisfies `IsArithmeticBetaMixing`. -/
theorem isArithmeticBetaMixing_e6Exp :
    IsArithmeticBetaMixing e6ExpCovariate e6ExpRowMeasure 1 3 4 1 :=
  IsArithmeticBetaMixing.of_iIndepFun measurable_e6ExpCovariate fun T ↦
    iIndepFun_pi (μ := fun _ : Fin T ↦ unitIntervalMeasure) (X := fun _ ↦ e6ExpMap)
      (fun _ ↦ measurable_e6ExpMap.aemeasurable)

private lemma expected_scaledKernel_e6Exp_le {T : ℕ} (a : Fin T)
    (hh4 : e6ExpBandwidth T ≤ 1 / 4) :
    ∫ ω, scaledKernel linearTypeIIKernel (e6ExpBandwidth T)
        (dist (0 : ℝ) (e6ExpCovariate T a ω)) ∂(e6ExpRowMeasure T) ≤
      8 * √(e6ExpBandwidth T) * e6ExpSmallBallPhi (e6ExpBandwidth T) := by
  set h : ℝ := e6ExpBandwidth T
  have hh_pos : 0 < h := e6ExpBandwidth_pos T
  have hX := measurable_e6ExpCovariate T a
  let P : Measure ℝ := Measure.map (e6ExpCovariate T a) (e6ExpRowMeasure T)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hKm : Measurable (fun z : ℝ ↦ scaledKernel linearTypeIIKernel h (dist (0 : ℝ) z)) :=
    isTypeIISpaceKernel_linearTypeIIKernel.measurable.comp
      ((continuous_const.dist continuous_id).measurable.div_const h)
  rw [← integral_map hX.aemeasurable hKm.aestronglyMeasurable,
    integral_scaledKernel_typeII_eq_neg_integral_deriv_mul_smallBall
      isTypeIISpaceKernel_linearTypeIIKernel P 0 hh_pos]
  have heq : Set.EqOn
      (fun s : ℝ ↦ (-(-2 : ℝ)) * P.real {z : ℝ | dist (0 : ℝ) z ≤ s * h})
      (fun s : ℝ ↦ 4 * e6ExpSmallBallPhi (s * h)) (Set.Ioc 0 1) := fun s hs ↦ by
    dsimp only
    have hm : MeasurableSet {z : ℝ | dist (0 : ℝ) z ≤ s * h} :=
      measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const
    have hP_eq : P.real {z : ℝ | dist (0 : ℝ) z ≤ s * h} =
        (e6ExpRowMeasure T).real {ω | dist (0 : ℝ) (e6ExpCovariate T a ω) ≤ s * h} := by
      simp only [P, Measure.real, Measure.map_apply hX hm]; rfl
    have hsh : s * h ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨mul_pos hs.1 hh_pos, (mul_le_of_le_one_left hh_pos.le hs.2).trans (hh4.trans (by norm_num))⟩
    rw [hP_eq, e6Exp_smallBall_prob_eq a hsh]; ring
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_const_mul]
  linarith [integral_e6ExpSmallBallPhi_scale_le hh_pos hh4]

private lemma expected_nwJ_e6Exp_le {T : ℕ} (hT1 : 1 ≤ T) (hh4 : e6ExpBandwidth T ≤ 1 / 4)
    (hTh1 : 1 ≤ (T : ℝ) * e6ExpBandwidth T) :
    ∫ ω, nwJ tentTimeKernel linearTypeIIKernel (e6ExpBandwidth T)
        (e6ExpSmallBallPhi (e6ExpBandwidth T)) (fun a ↦ e6ExpCovariate T a ω) (1 / 2) 0
      ∂(e6ExpRowMeasure T) ≤ 32 * √(e6ExpBandwidth T) := by
  set h : ℝ := e6ExpBandwidth T; set φh : ℝ := e6ExpSmallBallPhi h
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hh_pos : 0 < h := e6ExpBandwidth_pos T
  have hφ_pos : 0 < φh := by simp only [φh, e6ExpSmallBallPhi, hh_pos, ↓reduceIte]; positivity
  have hint_term : ∀ a : Fin T, Integrable (fun ω ↦
      scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a) *
        scaledKernel linearTypeIIKernel h (dist 0 (e6ExpCovariate T a ω)))
      (e6ExpRowMeasure T) := fun a ↦
    ((memLp_scaledKernel_typeII isTypeIISpaceKernel_linearTypeIIKernel
      (measurable_e6ExpCovariate T a) h 0 1).integrable le_rfl).const_mul _
  simp_rw [nwJ_def, nwDenomSum_def]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint_term a]
  have hsum_le : (∑ a : Fin T, ∫ ω, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a) *
        scaledKernel linearTypeIIKernel h (dist 0 (e6ExpCovariate T a ω))
        ∂(e6ExpRowMeasure T)) ≤
      (∑ a : Fin T, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a)) *
        (8 * √h * φh) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ ↦ ?_; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (expected_scaledKernel_e6Exp_le a hh4)
      (isSymmetricTimeKernel_tentTimeKernel.nonneg _)
  have hriem : (1 / ((T : ℝ) * h)) *
      ∑ a : Fin T, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a) ≤ 4 := by
    have hr := timeKernel_riemann_sum_le_const isSymmetricTimeKernel_tentTimeKernel hT1 hh_pos
      (1 / 2)
    linarith [div_le_self zero_le_two hTh1]
  calc (1 / ((T : ℝ) * h * φh)) *
          ∑ a : Fin T, ∫ ω, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a) *
            scaledKernel linearTypeIIKernel h (dist 0 (e6ExpCovariate T a ω))
            ∂(e6ExpRowMeasure T)
      ≤ (1 / ((T : ℝ) * h * φh)) *
          ((∑ a : Fin T, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a)) *
            (8 * √h * φh)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 / ((T : ℝ) * h)) *
          ∑ a : Fin T, scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a)) * (8 * √h) := by
        field_simp [hφ_pos.ne']
    _ ≤ 4 * (8 * √h) := mul_le_mul_of_nonneg_right hriem (by positivity)
    _ = 32 * √h := by ring

/-- When `u` lies in `interiorTimeInterval 1 h` and `8 ≤ T * h`, at least `T * h / 2` grid points
`a : Fin T` satisfy `|u - rescaledTime T a| ≤ h / 2`. -/
theorem card_active_half_ge {T : ℕ} {h u : ℝ} (hh_pos : 0 < h)
    (hu : u ∈ interiorTimeInterval 1 h) (hTh : 8 ≤ (T : ℝ) * h) :
    (T : ℝ) * h / 2 ≤
      ((Finset.univ.filter fun a : Fin T ↦ |u - rescaledTime T a| ≤ h / 2).card : ℝ) := by
  rw [mem_interiorTimeInterval_iff, one_mul] at hu
  have hT_pos : (0 : ℝ) < (T : ℝ) := pos_of_mul_pos_left (by linarith) hh_pos.le
  let lo : ℕ := ⌈(u - h / 2) * (T : ℝ)⌉₊; let hi : ℕ := ⌊(u + h / 2) * (T : ℝ)⌋₊
  have hlo_nn : 0 ≤ (u - h / 2) * (T : ℝ) := mul_nonneg (by linarith) hT_pos.le
  have hhi_nn : 0 ≤ (u + h / 2) * (T : ℝ) := mul_nonneg (by linarith) hT_pos.le
  have hlo_ge1 : 1 ≤ lo := Nat.ceil_pos.mpr (mul_pos (by linarith) hT_pos)
  have hhi_leT : hi ≤ T := Nat.floor_le_of_le (by nlinarith)
  have h1 : (lo : ℝ) < (u - h / 2) * (T : ℝ) + 1 := Nat.ceil_lt_add_one hlo_nn
  have h2 : (u + h / 2) * (T : ℝ) - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
  have hlo_le_hi : lo ≤ hi := by exact_mod_cast (by linarith : (lo : ℝ) ≤ (hi : ℝ))
  let S_nat : Finset ℕ := Finset.Ico (lo - 1) hi
  have hmap_sub : S_nat.attach.image
      (fun x ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le hhi_leT⟩ : Fin T)) ⊆
      Finset.univ.filter fun a : Fin T ↦ |u - rescaledTime T a| ≤ h / 2 := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨k, hk⟩, _, rfl⟩
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_le.mpr ?_⟩
    have hr_lo : u - h / 2 ≤ ((k : ℝ) + 1) / (T : ℝ) :=
      (le_div_iff₀ hT_pos).mpr ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : lo ≤ k + 1)))
    have hr_hi : ((k : ℝ) + 1) / (T : ℝ) ≤ u + h / 2 :=
      (div_le_iff₀ hT_pos).mpr ((by exact_mod_cast (by omega : k + 1 ≤ hi) :
        (k : ℝ) + 1 ≤ (hi : ℝ)).trans (Nat.floor_le hhi_nn))
    simp only [rescaledTime_apply]; exact ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn
      (fun x : {k // k ∈ S_nat} ↦ (⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le hhi_leT⟩ : Fin T))
      S_nat.attach := fun x _ y _ hxy ↦ Subtype.ext (Fin.mk.inj hxy)
  have hcard_ge : S_nat.card ≤
      (Finset.univ.filter fun a : Fin T ↦ |u - rescaledTime T a| ≤ h / 2).card := by
    calc S_nat.card = S_nat.attach.card := S_nat.card_attach.symm
      _ = (S_nat.attach.image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hmap_sub
  have hreal_card : ((S_nat.card : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
    rw [Nat.card_Ico, Nat.cast_sub (by omega : lo - 1 ≤ hi), Nat.cast_sub hlo_ge1, Nat.cast_one]
    ring
  have hcard_lb : (T : ℝ) * h / 2 ≤ (S_nat.card : ℝ) := by linarith
  exact hcard_lb.trans (by exact_mod_cast hcard_ge)

private lemma prob_nwJ_e6Exp_eq_zero_le {T : ℕ}
    (hh_le : e6ExpBandwidth T ≤ 1 / 2) (hTh : 8 ≤ (T : ℝ) * e6ExpBandwidth T) :
    (e6ExpRowMeasure T).real {ω |
      nwJ tentTimeKernel linearTypeIIKernel (e6ExpBandwidth T)
        (e6ExpSmallBallPhi (e6ExpBandwidth T))
        (fun a ↦ e6ExpCovariate T a ω) (1 / 2) 0 ≤ 0} ≤
      Real.exp (-((T : ℝ) * e6ExpBandwidth T *
        e6ExpSmallBallPhi (e6ExpBandwidth T / 2))) := by
  set h : ℝ := e6ExpBandwidth T
  have hh_pos : 0 < h := e6ExpBandwidth_pos T
  have hT_pos : (0 : ℝ) < (T : ℝ) := pos_of_mul_pos_left (by linarith) hh_pos.le
  have hφ_pos : 0 < e6ExpSmallBallPhi h := by
    simp only [e6ExpSmallBallPhi, hh_pos, ↓reduceIte]; positivity
  let A_T : Finset (Fin T) :=
    Finset.univ.filter fun a : Fin T ↦ |1 / 2 - rescaledTime T a| ≤ h / 2
  let B_miss : Set ℝ := (e6ExpMap ⁻¹' {z : ℝ | dist (0 : ℝ) z ≤ h / 2})ᶜ
  let S_miss : Fin T → Set ℝ := fun a ↦ if a ∈ A_T then B_miss else Set.univ
  have hsub : {ω : Fin T → ℝ |
      nwJ tentTimeKernel linearTypeIIKernel h (e6ExpSmallBallPhi h)
        (fun a ↦ e6ExpCovariate T a ω) (1 / 2) 0 ≤ 0} ⊆ Set.univ.pi S_miss := by
    intro ω hω a _; dsimp [S_miss]; split_ifs with ha
    · intro (hd_le : dist (0 : ℝ) (e6ExpCovariate T a ω) ≤ h / 2)
      have ha_le : |1 / 2 - rescaledTime T a| ≤ h / 2 := (Finset.mem_filter.mp ha).2
      have hK1_pos : 0 < scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T a) := by
        rw [scaledKernel_apply, tentTimeKernel_apply, abs_div, abs_of_pos hh_pos]
        exact lt_max_of_lt_right (by linarith [(div_le_iff₀ hh_pos).mpr (by linarith :
          |1 / 2 - rescaledTime T a| ≤ (1 / 2) * h)])
      have hK2_pos : 0 < scaledKernel linearTypeIIKernel h
          (dist (0 : ℝ) (e6ExpCovariate T a ω)) := by
        rw [scaledKernel_apply, linearTypeIIKernel_apply]
        have hlt1 : dist (0 : ℝ) (e6ExpCovariate T a ω) / h ≤ 1 / 2 :=
          (div_le_iff₀ hh_pos).mpr (by linarith)
        have hmem : dist (0 : ℝ) (e6ExpCovariate T a ω) / h ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg dist_nonneg hh_pos.le, hlt1.trans (by norm_num)⟩
        simp only [hmem, ↓reduceIte]; linarith
      have hden_pos : 0 < nwDenomSum tentTimeKernel linearTypeIIKernel h
          (fun b ↦ e6ExpCovariate T b ω) (1 / 2) 0 := by
        rw [nwDenomSum_def]
        exact lt_of_lt_of_le (mul_pos hK1_pos hK2_pos)
          (Finset.single_le_sum
            (f := fun b : Fin T ↦ scaledKernel tentTimeKernel h (1 / 2 - rescaledTime T b) *
              scaledKernel linearTypeIIKernel h (dist 0 (e6ExpCovariate T b ω)))
            (fun b _ ↦ mul_nonneg (isSymmetricTimeKernel_tentTimeKernel.nonneg _)
              (isTypeIISpaceKernel_linearTypeIIKernel.nonneg _)) (Finset.mem_univ a))
      have hJ_pos : 0 < nwJ tentTimeKernel linearTypeIIKernel h (e6ExpSmallBallPhi h)
          (fun b ↦ e6ExpCovariate T b ω) (1 / 2) 0 := by
        rw [nwJ_def]; exact mul_pos (by positivity) hden_pos
      exact not_lt_of_ge hω hJ_pos
    · exact Set.mem_univ _
  have hB_prob : unitIntervalMeasure.real B_miss = 1 - 2 * e6ExpSmallBallPhi (h / 2) := by
    have hh2_mem : h / 2 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨half_pos hh_pos, by linarith⟩
    have hm_hit : MeasurableSet (e6ExpMap ⁻¹' {z : ℝ | dist (0 : ℝ) z ≤ h / 2}) :=
      measurable_e6ExpMap (measurableSet_le (continuous_const.dist continuous_id).measurable
        measurable_const)
    rw [probReal_compl_eq_one_sub hm_hit]; congr 1
    rw [Measure.real, Measure.restrict_apply hm_hit, preimage_e6ExpMap_ball_inter_Icc hh2_mem,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity),
      e6ExpSmallBallPhi, ite_eq_left_iff.mpr fun hc ↦ (hc hh2_mem.1).elim]
  have hpi_prob : (e6ExpRowMeasure T).real (Set.univ.pi S_miss) =
      (1 - 2 * e6ExpSmallBallPhi (h / 2)) ^ A_T.card := by
    rw [Measure.real, e6ExpRowMeasure, Measure.pi_pi, ENNReal.toReal_prod]
    have hfac : ∀ a : Fin T, (unitIntervalMeasure (S_miss a)).toReal =
        if a ∈ A_T then 1 - 2 * e6ExpSmallBallPhi (h / 2) else 1 := fun a ↦ by
      dsimp [S_miss]; split_ifs <;> [exact hB_prob; simp]
    simp_rw [hfac, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1_sub_nn : 0 ≤ 1 - 2 * e6ExpSmallBallPhi (h / 2) := hB_prob ▸ measureReal_nonneg
  have h1_sub_le : 1 - 2 * e6ExpSmallBallPhi (h / 2) ≤
      Real.exp (-2 * e6ExpSmallBallPhi (h / 2)) := by
    linarith [Real.add_one_le_exp (-2 * e6ExpSmallBallPhi (h / 2))]
  have hpow_le : (1 - 2 * e6ExpSmallBallPhi (h / 2)) ^ A_T.card ≤
      Real.exp (-((T : ℝ) * h * e6ExpSmallBallPhi (h / 2))) := by
    calc (1 - 2 * e6ExpSmallBallPhi (h / 2)) ^ A_T.card
        ≤ (Real.exp (-2 * e6ExpSmallBallPhi (h / 2))) ^ A_T.card :=
          pow_le_pow_left₀ h1_sub_nn h1_sub_le A_T.card
      _ = Real.exp (-(2 * (A_T.card : ℝ) * e6ExpSmallBallPhi (h / 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((T : ℝ) * h * e6ExpSmallBallPhi (h / 2))) := by
          apply Real.exp_le_exp.mpr
          have hcard : (T : ℝ) * h / 2 ≤ (A_T.card : ℝ) := card_active_half_ge (u := 1 / 2) hh_pos
            (by rw [mem_interiorTimeInterval_iff]; exact ⟨by linarith, by linarith⟩) hTh
          have hφ2_nn : 0 ≤ e6ExpSmallBallPhi (h / 2) := by
            simp only [e6ExpSmallBallPhi, half_pos hh_pos, ↓reduceIte]; positivity
          nlinarith
  exact (measureReal_mono hsub).trans (hpi_prob ▸ hpow_le)

/-- Despite satisfying `IsLocallyStationaryArray`, `IsSymmetricTimeKernel`, `IsTypeIISpaceKernel`,
`IsSmallBallProcess`, Lipschitz small-ball continuity on `[0, 1 / 2]`, `IsRegularBandwidth`,
`IsBlockingSeq`, and `IsArithmeticBetaMixing`, the reciprocal denominator `nwJ⁻¹` at `(1 / 2, 0)`
under `e6ExpCovariate` fails `IsAsymptoticBigOInProbability` because `HasVolumetricSmallBall`
fails. -/
theorem not_isAsymptoticBigOInProbability_nwJ_inv_e6Exp :
    ¬ IsAsymptoticBigOInProbability e6ExpRowMeasure
      (fun T ω ↦ (nwJ tentTimeKernel linearTypeIIKernel (e6ExpBandwidth T)
        (e6ExpSmallBallPhi (e6ExpBandwidth T))
        (fun a ↦ e6ExpCovariate T a ω) (1 / 2) 0)⁻¹)
      (fun _ ↦ 1) := by
  intro hbigO
  rw [isAsymptoticBigOInProbability_iff] at hbigO
  obtain ⟨C, hC_pos, hevC⟩ := hbigO (1 / 4) (by norm_num)
  have hh_zero := isRegularBandwidth_e6ExpBandwidth.tendsto_zero
  have hsqrt_zero : Tendsto (fun T : ℕ ↦ 64 * C * √(e6ExpBandwidth T)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hh_zero).const_mul (64 * C)
  have hTh_top : Tendsto (fun T : ℕ ↦ (T : ℝ) * e6ExpBandwidth T) atTop atTop := by
    have hbase : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) * ((T : ℝ) + 16) ^ (7 / 8 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        (tendsto_atTop_add_const_right atTop 16 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 16] with T hT16
    set M : ℝ := (T : ℝ) + 16; have hM_pos : 0 < M := by positivity
    have hT_ge : M / 2 ≤ (T : ℝ) := by
      have : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT16
      dsimp [M]; linarith
    calc (1 / 4 : ℝ) * M ^ (7 / 8 : ℝ)
        = (M / 2) * ((1 / 2 : ℝ) * M ^ (-(1 / 8 : ℝ))) := by
          have hM1 : M / 2 = (1 / 2 : ℝ) * M ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          rw [hM1, mul_mul_mul_comm, ← Real.rpow_add hM_pos]; norm_num
      _ ≤ (T : ℝ) * e6ExpBandwidth T :=
          mul_le_mul hT_ge (e6ExpBandwidth_ge_half_rpow T) (by positivity) (by positivity)
  have hexp_zero : Tendsto (fun T : ℕ ↦
      Real.exp (-((T : ℝ) * e6ExpBandwidth T * e6ExpSmallBallPhi (e6ExpBandwidth T / 2))))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ?_)
    have hbase : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) * ((T : ℝ) + 16) ^ (3 / 8 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
        (tendsto_atTop_add_const_right atTop 16 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4)
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 16] with T hT16
    rw [e6ExpSmallBallPhi_half_e6ExpBandwidth_eq]
    set M : ℝ := (T : ℝ) + 16; have hM_pos : 0 < M := by positivity
    have hT_ge : M / 2 ≤ (T : ℝ) := by
      have : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT16
      dsimp [M]; linarith
    calc (1 / 4 : ℝ) * M ^ (3 / 8 : ℝ)
        = (M / 2) * ((1 / 2 : ℝ) * M ^ (-(1 / 8 : ℝ))) * M ^ (-(1 / 2 : ℝ)) := by
          have hM1 : M / 2 = (1 / 2 : ℝ) * M ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
          rw [hM1, mul_mul_mul_comm, ← Real.rpow_add hM_pos, mul_assoc, ← Real.rpow_add hM_pos]
          norm_num
      _ ≤ (T : ℝ) * e6ExpBandwidth T * M ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hT_ge (e6ExpBandwidth_ge_half_rpow T) (by positivity) (by positivity))
            (by positivity)
  obtain ⟨T, ⟨⟨⟨⟨hT1, hh4⟩, hTh8⟩, hmk_lt⟩, hexp_lt⟩, htailC⟩ :=
    (eventually_ge_atTop 1
      |>.and (hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      |>.and (hTh_top.eventually_ge_atTop 8)
      |>.and (hsqrt_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      |>.and (hexp_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      |>.and hevC).exists
  let J : (Fin T → ℝ) → ℝ := fun ω ↦
    nwJ tentTimeKernel linearTypeIIKernel (e6ExpBandwidth T)
      (e6ExpSmallBallPhi (e6ExpBandwidth T)) (fun a ↦ e6ExpCovariate T a ω) (1 / 2) 0
  have hJ_nn : ∀ ω, 0 ≤ J ω := fun ω ↦ by
    dsimp [J]; rw [nwJ_def]
    have hh_pos := e6ExpBandwidth_pos T
    have hφ_pos : 0 < e6ExpSmallBallPhi (e6ExpBandwidth T) := by
      simp only [e6ExpSmallBallPhi, hh_pos, ↓reduceIte]; positivity
    exact mul_nonneg (by positivity)
      (nwDenomSum_nonneg isSymmetricTimeKernel_tentTimeKernel.nonneg
        isTypeIISpaceKernel_linearTypeIIKernel.nonneg _ _ _ _)
  have hJ_int : Integrable J (e6ExpRowMeasure T) :=
    (memLp_nwJ tentTimeKernel isTypeIISpaceKernel_linearTypeIIKernel
      (measurable_e6ExpCovariate T) _ _ _ _ 1).integrable le_rfl
  have hmarkov : (1 / (2 * C)) * (e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω} ≤
      32 * √(e6ExpBandwidth T) :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hJ_nn) hJ_int (1 / (2 * C))).trans
      (expected_nwJ_e6Exp_le hT1 hh4 (by linarith))
  have hprob_hi : (e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω} < 1 / 4 := by
    have hle : (e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω} ≤ 64 * C * √(e6ExpBandwidth T) := by
      have := mul_le_mul_of_nonneg_left hmarkov (by positivity : 0 ≤ 2 * C)
      have h1 : (2 * C) * ((1 / (2 * C)) * (e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω}) =
          (e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω} := by field_simp
      linarith
    exact hle.trans_lt hmk_lt
  have hprob_zero : (e6ExpRowMeasure T).real {ω | J ω ≤ 0} < 1 / 4 :=
    (prob_nwJ_e6Exp_eq_zero_le (hh4.trans (by norm_num)) hTh8).trans_lt hexp_lt
  have hunion : (Set.univ : Set (Fin T → ℝ)) ⊆
      {ω | J ω ≤ 0} ∪ ({ω | 1 / (2 * C) ≤ J ω} ∪ {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|}) := by
    intro ω _
    rcases le_or_gt (J ω) 0 with h0 | hpos
    · exact Or.inl h0
    · rcases le_or_gt (1 / (2 * C)) (J ω) with hhi | hlo
      · exact Or.inr (Or.inl hhi)
      · refine Or.inr (Or.inr ?_)
        simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_inv, abs_of_pos hpos]
        linarith [show 2 * C ≤ (J ω)⁻¹ by simpa only [one_div, inv_inv] using inv_anti₀ hpos hlo.le]
  have hsum : (1 : ℝ) ≤ (e6ExpRowMeasure T).real {ω | J ω ≤ 0} +
      ((e6ExpRowMeasure T).real {ω | 1 / (2 * C) ≤ J ω} +
        (e6ExpRowMeasure T).real {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|}) := by
    calc (1 : ℝ) = (e6ExpRowMeasure T).real Set.univ := probReal_univ.symm
      _ ≤ (e6ExpRowMeasure T).real
            ({ω | J ω ≤ 0} ∪ ({ω | 1 / (2 * C) ≤ J ω} ∪ {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|})) :=
          measureReal_mono hunion
      _ ≤ (e6ExpRowMeasure T).real {ω | J ω ≤ 0} +
            (e6ExpRowMeasure T).real
              ({ω | 1 / (2 * C) ≤ J ω} ∪ {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|}) :=
          measureReal_union_le _ _
      _ ≤ _ := add_le_add_right (measureReal_union_le _ _) _
  have htailC' : (e6ExpRowMeasure T).real {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|} < 1 / 4 := htailC
  linarith

end Papers.arxiv_2504_06453

end
