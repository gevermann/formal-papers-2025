module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.MordellIntegralsAux
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Zwegers' Period Integral Identification with Watson's Mordell Integrals

Proof of Zwegers' identification of the period integral vector $R(\tau)$ with Watson's Mordell
integrals $(j_2(\tau), -j_1(\tau), j_3(\tau))^T$ (Section 1, Lemma 1.1 / Zwegers Lemma 3.3,
lines 143–176) of Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta
functions and new $q$-series identities* (`arXiv:2510.21157`), together with a counterexample
at $\tau = i/1000$ refuting the printed first-component typo $(j_1(\tau), -j_1(\tau), j_3(\tau))^T$.

## Main declarations

* `Papers.arxiv_2510_21157.periodRVec_eq_watsonMordell`: Zwegers' identification
  $R(\tau) = 4\sqrt{3}\sqrt{-i\tau}(j_2(\tau), -j_1(\tau), j_3(\tau))^T$ on $\mathbb{H}$.
* `Papers.arxiv_2510_21157.watson_R_unrepaired_false`: counterexample at $\tau = i/1000$
  refuting the printed first-component formula $(j_1(\tau), -j_1(\tau), j_3(\tau))^T$.

## Source correspondence

Corresponds to Section 1 (Lemma 1.1 / `lem:watsontrans` and Zwegers Lemma 3.3, lines 143–176)
of `MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

Line 150 of `MockThetaWWatson.tex` prints
$R(\tau) = 4\sqrt{3}\sqrt{-i\tau}(j_1(\tau), -j_1(\tau), j_3(\tau))^T$ with $j_1(\tau)$
duplicated in the first component; the correct first component is $j_2(\tau)$, verified by
`periodRVec_eq_watsonMordell` and refuted in its unrepaired form by `watson_R_unrepaired_false`.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. 1D Substitution and Paired-Series Summability on the Imaginary Axis -/

private lemma single_term_period_eq_mordell {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-3 * π * a ^ 2 * t) / Real.sqrt (t + y)) =
      2 * Real.sqrt y * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-3 * π * y * x ^ 2 - 6 * π * a * y * x) := by
  let φ : ℝ → ℝ := fun x ↦ 2 * y / a * x + y / a ^ 2 * x ^ 2
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; dsimp only [φ]; positivity
    · intro ht
      refine ⟨a * (Real.sqrt (1 + t / y) - 1), ?_, ?_⟩
      · have hgt : 1 < Real.sqrt (1 + t / y) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (1 + t / y) := Real.sqrt_lt_sqrt zero_le_one (by linarith [div_pos ht hy])
        exact mul_pos ha (by linarith)
      · dsimp only [φ]
        have hsq : Real.sqrt (1 + t / y) ^ 2 = 1 + t / y := Real.sq_sqrt (by positivity)
        have hexp : 2 * y / a * (a * (Real.sqrt (1 + t / y) - 1)) +
            y / a ^ 2 * (a * (Real.sqrt (1 + t / y) - 1)) ^ 2 =
            y * (Real.sqrt (1 + t / y) ^ 2 - 1) := by field_simp [ha.ne']; ring
        rw [hexp, hsq]; field_simp [hy.ne']; ring
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (2 * y / a * (1 + x / a)) (Set.Ioi 0) x := fun x _ ↦ by
    have h1 : HasDerivAt φ (2 * y / a * 1 + y / a ^ 2 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_id x).const_mul (2 * y / a)).add
        ((hasDerivAt_pow 2 x).const_mul (y / a ^ 2))
    refine h1.hasDerivWithinAt.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [ha.ne']
  have hφ_inj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun x₁ hx₁ x₂ hx₂ h ↦ by
    have hx₁' : 0 < x₁ := hx₁
    have hx₂' : 0 < x₂ := hx₂
    have hdiff : (x₁ - x₂) * (2 * y / a + y / a ^ 2 * (x₁ + x₂)) = 0 := by
      dsimp only [φ] at h; linear_combination h
    have hpos : 0 < 2 * y / a + y / a ^ 2 * (x₁ + x₂) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  nth_rw 1 [← hφ_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  rw [abs_of_pos (by positivity : 0 < 2 * y / a * (1 + x / a)), smul_eq_mul]
  have hφ_add : φ x + y = y * (1 + x / a) ^ 2 := by dsimp only [φ]; field_simp [ha.ne']; ring
  have hsqrt : Real.sqrt (φ x + y) = Real.sqrt y * (1 + x / a) := by
    rw [hφ_add, Real.sqrt_mul hy.le, Real.sqrt_sq (by positivity)]
  have hexp : -3 * π * a ^ 2 * φ x = -3 * π * y * x ^ 2 - 6 * π * a * y * x := by
    dsimp only [φ]; field_simp [ha.ne']; ring
  rw [hsqrt, hexp]
  have h1xa : (1 + x / a) ≠ 0 := by positivity
  have hsqy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  field_simp [ha.ne', h1xa, hsqy]
  rw [Real.sq_sqrt hy.le]

private lemma abs_pair_theta_term_le {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 ≤ t) :
    |a * Real.exp (-3 * π * a ^ 2 * t) - b * Real.exp (-3 * π * b ^ 2 * t)| ≤
      (b - a) * (1 + 6 * π * b ^ 2 * t) * Real.exp (-3 * π * a ^ 2 * t) := by
  let h : ℝ → ℝ := fun s ↦ s * Real.exp (-3 * π * s ^ 2 * t)
  have hderiv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt h ((1 - 6 * π * s ^ 2 * t) * Real.exp (-3 * π * s ^ 2 * t))
        (Set.Icc a b) s := fun s _ ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ -3 * π * u ^ 2 * t) (-6 * π * s * t) s :=
      ((hasDerivAt_pow 2 s).const_mul (-3 * π) |>.mul_const t).congr_deriv (by ring)
    have hexp := HasDerivAt.exp hsq
    have hmul := (hasDerivAt_id s).mul hexp
    refine hmul.hasDerivWithinAt.congr_deriv ?_; simp only [id_eq]; ring
  have hbound : ∀ s ∈ Set.Icc a b,
      ‖(1 - 6 * π * s ^ 2 * t) * Real.exp (-3 * π * s ^ 2 * t)‖ ≤
        (1 + 6 * π * b ^ 2 * t) * Real.exp (-3 * π * a ^ 2 * t) := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs1 : |1 - 6 * π * s ^ 2 * t| ≤ 1 + 6 * π * b ^ 2 * t := by
      have hsb : s ^ 2 ≤ b ^ 2 := by nlinarith [hs.1, hs.2]
      have hle : 6 * π * s ^ 2 * t ≤ 6 * π * b ^ 2 * t := by gcongr
      have hnn : 0 ≤ 6 * π * s ^ 2 * t := by positivity
      rw [abs_le]; constructor <;> linarith
    have hs2 : Real.exp (-3 * π * s ^ 2 * t) ≤ Real.exp (-3 * π * a ^ 2 * t) := by
      have hsa : a ^ 2 ≤ s ^ 2 := by nlinarith [hs.1]
      have hle : 3 * π * a ^ 2 * t ≤ 3 * π * s ^ 2 * t := by gcongr
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hs1 hs2 (Real.exp_pos _).le (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (h b) (h a),
    abs_of_pos (sub_pos.mpr hab)] at hmvt
  simpa only [h, mul_assoc, mul_left_comm, mul_comm] using hmvt

private lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t)) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  rw [h]; simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integral_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-c * t)) = 1 / c ^ 2 := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u / c + 1 / c ^ 2) * Real.exp (-c * u))
        (t * Real.exp (-c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / c + 1 / c ^ 2)) (-(1 / c)) t :=
      ((((hasDerivAt_id t).div_const c).add_const (1 / c ^ 2)).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-c * u)) (-c * Real.exp (-c * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      simpa [mul_comm] using HasDerivAt.exp hlin
    exact (h1.mul h2).congr_deriv (by field_simp [hc.ne']; ring)
  have hlim : Tendsto (fun u : ℝ ↦ -(u / c + 1 / c ^ 2) * Real.exp (-c * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-(c * u))) atTop (𝓝 0) := by
      have hdiv := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)).div_const c
      simp only [zero_div] at hdiv
      refine hdiv.congr fun u ↦ ?_
      simp only [Function.comp_apply, pow_one, id_eq]; field_simp [hc.ne']
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(c * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    have hcomb := ((h1.div_const c).add (h2.div_const (c ^ 2))).neg
    simp only [zero_div, add_zero, neg_zero] at hcomb
    refine hcomb.congr fun u ↦ ?_
    rw [show -c * u = -(c * u) by ring]; ring
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Set.Ioi (0 : ℝ)) := by
    have hdom := (integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) (0 : ℝ)).const_mul (2 / c)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (Real.exp_pos _)),
      show Real.exp (-c * t) = Real.exp (-(c / 2) * t) * (Real.exp (c / 2 * t))⁻¹ by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
    have hprod : t * (Real.exp (c / 2 * t))⁻¹ ≤ 2 / c := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have hle : c / 2 * t ≤ Real.exp (c / 2 * t) := by linarith [Real.add_one_le_exp (c / 2 * t)]
      have : 2 / c * (c / 2 * t) = t := by field_simp [hc.ne']
      nlinarith [show (0 : ℝ) < 2 / c by positivity]
    calc t * (Real.exp (-(c / 2) * t) * (Real.exp (c / 2 * t))⁻¹)
        = (t * (Real.exp (c / 2 * t))⁻¹) * Real.exp (-(c / 2) * t) := by ring
      _ ≤ 2 / c * Real.exp (-(c / 2) * t) := by gcongr
  have hcont : ContinuousAt (fun u : ℝ ↦ -(u / c + 1 / c ^ 2) * Real.exp (-c * u)) 0 := by
    fun_prop
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    hderiv hint hlim
  rw [hftc]; simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]

private lemma pair_period_lintegral_le {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
        ‖(a * Real.exp (-3 * π * a ^ 2 * t) - b * Real.exp (-3 * π * b ^ 2 * t)) /
          Real.sqrt (t + y)‖ₑ) ≤
      ENNReal.ofReal ((b - a) / Real.sqrt y * (1 / (3 * π * a ^ 2) + 2 * b ^ 2 / (3 * π * a ^ 4)))
      := by
  have hc : 0 < 3 * π * a ^ 2 := by positivity
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(3 * π * a ^ 2) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(3 * π * a ^ 2) * t)) (Set.Ioi 0) := by
    have hdom := (integrableOn_exp_mul_Ioi (a := -(3 * π * a ^ 2 / 2)) (by linarith) 0).const_mul
      (2 / (3 * π * a ^ 2))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (Real.exp_pos _)),
      show Real.exp (-(3 * π * a ^ 2) * t) =
        Real.exp (-(3 * π * a ^ 2 / 2) * t) * (Real.exp (3 * π * a ^ 2 / 2 * t))⁻¹ by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
    have hprod : t * (Real.exp (3 * π * a ^ 2 / 2 * t))⁻¹ ≤ 2 / (3 * π * a ^ 2) := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have hle : 3 * π * a ^ 2 / 2 * t ≤ Real.exp (3 * π * a ^ 2 / 2 * t) := by
        linarith [Real.add_one_le_exp (3 * π * a ^ 2 / 2 * t)]
      have : 2 / (3 * π * a ^ 2) * (3 * π * a ^ 2 / 2 * t) = t := by field_simp [hc.ne']
      nlinarith [show (0 : ℝ) < 2 / (3 * π * a ^ 2) by positivity]
    calc t * (Real.exp (-(3 * π * a ^ 2 / 2) * t) * (Real.exp (3 * π * a ^ 2 / 2 * t))⁻¹)
        = (t * (Real.exp (3 * π * a ^ 2 / 2 * t))⁻¹) * Real.exp (-(3 * π * a ^ 2 / 2) * t) := by
          ring
      _ ≤ 2 / (3 * π * a ^ 2) * Real.exp (-(3 * π * a ^ 2 / 2) * t) := by gcongr
  let dom : ℝ → ℝ := fun t ↦
    (b - a) / Real.sqrt y * (Real.exp (-(3 * π * a ^ 2) * t) +
      6 * π * b ^ 2 * (t * Real.exp (-(3 * π * a ^ 2) * t)))
  have hdom_int : IntegrableOn dom (Set.Ioi 0) :=
    (hint1.add (hint2.const_mul (6 * π * b ^ 2))).const_mul ((b - a) / Real.sqrt y)
  have hdom_eq : (∫ t in Set.Ioi (0 : ℝ), dom t) =
      (b - a) / Real.sqrt y * (1 / (3 * π * a ^ 2) + 2 * b ^ 2 / (3 * π * a ^ 4)) := by
    dsimp only [dom]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint1 (hint2.const_mul (6 * π * b ^ 2)),
      MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi hc,
      integral_mul_exp_neg_mul_Ioi hc]
    congr 1; field_simp [Real.pi_ne_zero, ha.ne']; ring
  have hofReal : ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), dom t) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (dom t) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdom_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          dsimp only [dom]; have : 0 < t := ht; positivity)
  rw [← hdom_eq, hofReal]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
  calc |a * Real.exp (-3 * π * a ^ 2 * t) - b * Real.exp (-3 * π * b ^ 2 * t)| /
        Real.sqrt (t + y)
      ≤ ((b - a) * (1 + 6 * π * b ^ 2 * t) * Real.exp (-3 * π * a ^ 2 * t)) / Real.sqrt y :=
        div_le_div₀ (by positivity) (abs_pair_theta_term_le ha hab ht0.le)
          (Real.sqrt_pos.mpr hy) (Real.sqrt_le_sqrt (by linarith))
    _ = dom t := by
        dsimp only [dom]
        rw [show -(3 * π * a ^ 2) * t = -3 * π * a ^ 2 * t by ring]; ring

private lemma pair_mordell_lintegral_le {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (∫⁻ x in Set.Ioi (0 : ℝ),
        ‖Real.exp (-3 * π * y * x ^ 2) *
          (Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x))‖ₑ) ≤
      ENNReal.ofReal ((b - a) / (6 * π * y * a * b)) := by
  have hb : 0 < b := ha.trans hab
  have hca : 0 < 6 * π * a * y := by positivity
  have hcb : 0 < 6 * π * b * y := by positivity
  have hint_a : IntegrableOn (fun x : ℝ ↦ Real.exp (-(6 * π * a * y) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_b : IntegrableOn (fun x : ℝ ↦ Real.exp (-(6 * π * b * y) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  let dom : ℝ → ℝ := fun x ↦ Real.exp (-(6 * π * a * y) * x) - Real.exp (-(6 * π * b * y) * x)
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := hint_a.sub hint_b
  have hdom_eq : (∫ x in Set.Ioi (0 : ℝ), dom x) = (b - a) / (6 * π * y * a * b) := by
    dsimp only [dom]
    rw [MeasureTheory.integral_sub hint_a hint_b,
      integral_exp_neg_mul_Ioi hca, integral_exp_neg_mul_Ioi hcb]
    field_simp [Real.pi_ne_zero, hy.ne', ha.ne', hb.ne']
  have hofReal : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), dom x) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (dom x) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdom_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          dsimp only [dom]
          have hle : 6 * π * a * y * x ≤ 6 * π * b * y * x := by gcongr
          exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  rw [← hdom_eq, hofReal]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle_ab : 6 * π * a * y * x ≤ 6 * π * b * y * x := by gcongr
  have hdiff_nn : 0 ≤ Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hg_le : Real.exp (-3 * π * y * x ^ 2) ≤ 1 := by
    have : 0 ≤ 3 * π * y * x ^ 2 := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hdiff_nn)]
  calc Real.exp (-3 * π * y * x ^ 2) *
        (Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x))
      ≤ 1 * (Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x)) := by gcongr
    _ = dom x := by dsimp only [dom]; ring_nf

private lemma pair_period_eq_mordell {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (∫ t in Set.Ioi (0 : ℝ),
        (a * Real.exp (-3 * π * a ^ 2 * t) - b * Real.exp (-3 * π * b ^ 2 * t)) /
          Real.sqrt (t + y)) =
      2 * Real.sqrt y * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-3 * π * y * x ^ 2) *
          (Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x)) := by
  have hb : 0 < b := ha.trans hab
  have hint_t : ∀ {c : ℝ}, 0 < c →
      IntegrableOn (fun t : ℝ ↦ c * Real.exp (-3 * π * c ^ 2 * t) / Real.sqrt (t + y))
        (Set.Ioi 0) := fun {c} hc ↦ by
    have hc2 : 0 < 3 * π * c ^ 2 := by positivity
    have hdom := (integrableOn_exp_mul_Ioi (a := -(3 * π * c ^ 2)) (by linarith) 0).const_mul
      (c / Real.sqrt y)
    have hnum : Continuous (fun t : ℝ ↦ c * Real.exp (-3 * π * c ^ 2 * t)) := by fun_prop
    have hden : Continuous (fun t : ℝ ↦ Real.sqrt (t + y)) := by fun_prop
    refine hdom.mono' (ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (hnum.continuousAt.div hden.continuousAt
        (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht])).ne').continuousWithinAt)
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos hc (Real.exp_pos _))
      (Real.sqrt_pos.mpr (by linarith))), show -3 * π * c ^ 2 * t = -(3 * π * c ^ 2) * t by ring]
    calc c * Real.exp (-(3 * π * c ^ 2) * t) / Real.sqrt (t + y)
        ≤ c * Real.exp (-(3 * π * c ^ 2) * t) / Real.sqrt y :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hy)
            (Real.sqrt_le_sqrt (by linarith))
      _ = c / Real.sqrt y * Real.exp (-(3 * π * c ^ 2) * t) := by ring
  have hint_x : ∀ {c : ℝ}, 0 < c →
      IntegrableOn (fun x : ℝ ↦ Real.exp (-3 * π * y * x ^ 2 - 6 * π * c * y * x))
        (Set.Ioi 0) := fun {c} hc ↦ by
    have hcc : 0 < 6 * π * c * y := by positivity
    have hdom := integrableOn_exp_mul_Ioi (a := -(6 * π * c * y)) (by linarith) 0
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ 3 * π * y * x ^ 2 := by positivity
    exact Real.exp_le_exp.mpr (by linarith)
  have hlhs : (∫ t in Set.Ioi (0 : ℝ),
        (a * Real.exp (-3 * π * a ^ 2 * t) - b * Real.exp (-3 * π * b ^ 2 * t)) /
          Real.sqrt (t + y)) =
      (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-3 * π * a ^ 2 * t) / Real.sqrt (t + y)) -
        (∫ t in Set.Ioi (0 : ℝ), b * Real.exp (-3 * π * b ^ 2 * t) / Real.sqrt (t + y)) := by
    simp_rw [sub_div]; exact MeasureTheory.integral_sub (hint_t ha) (hint_t hb)
  have hrhs : (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-3 * π * y * x ^ 2) *
          (Real.exp (-6 * π * a * y * x) - Real.exp (-6 * π * b * y * x))) =
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2 - 6 * π * a * y * x)) -
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2 - 6 * π * b * y * x)) := by
    rw [← MeasureTheory.integral_sub (hint_x ha) (hint_x hb)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hlhs, hrhs, single_term_period_eq_mordell ha hy, single_term_period_eq_mordell hb hy]; ring

private lemma summable_tsum_inv_shift_sq {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    Summable fun m : ℕ ↦ 1 / (d * (m : ℝ) + c) ^ 2 := by
  have h1 : Summable fun m : ℕ ↦ (1 / min c d ^ 2) * (1 / ((m : ℝ) + 1) ^ 2) := by
    have hsh := (summable_nat_add_iff 1).mpr
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
    refine (hsh.mul_left (1 / min c d ^ 2)).congr fun m ↦ ?_
    push_cast; simp only [one_div]
  refine h1.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  have hmin : 0 < min c d := lt_min hc hd
  have hle : min c d * ((m : ℝ) + 1) ≤ d * (m : ℝ) + c := by
    nlinarith [min_le_left c d, min_le_right c d, Nat.cast_nonneg (α := ℝ) m]
  calc 1 / (d * (m : ℝ) + c) ^ 2
      ≤ 1 / (min c d * ((m : ℝ) + 1)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
    _ = 1 / min c d ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by rw [mul_pow, one_div_mul_one_div]

private lemma pair_period_lintegral_sum_ne_top {α β δ y : ℝ} (hα : 0 < α) (hβ : α < β)
    (hδ : 0 < δ) (hy : 0 < y) :
    (∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ),
        ‖((δ * (m : ℝ) + α) * Real.exp (-3 * π * (δ * (m : ℝ) + α) ^ 2 * t) -
          (δ * (m : ℝ) + β) * Real.exp (-3 * π * (δ * (m : ℝ) + β) ^ 2 * t)) /
          Real.sqrt (t + y)‖ₑ) ≠ ⊤ := by
  let a : ℕ → ℝ := fun m ↦ δ * (m : ℝ) + α
  let b : ℕ → ℝ := fun m ↦ δ * (m : ℝ) + β
  have ha : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp only [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by dsimp only [a, b]; linarith
  have hsum_bd : Summable fun m : ℕ ↦
      (β - α) / Real.sqrt y * (1 / (3 * π) + 2 * (β / α) ^ 2 / (3 * π)) * (1 / a m ^ 2) :=
    (summable_tsum_inv_shift_sq hα hδ).mul_left _
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' m : ℕ,
      (β - α) / Real.sqrt y * (1 / (3 * π) + 2 * (β / α) ^ 2 / (3 * π)) * (1 / a m ^ 2))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_bd]
  refine tsum_le_tsum fun m ↦ ?_
  refine (pair_period_lintegral_le (ha m) (hab m) hy).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show b m - a m = β - α by dsimp only [a, b]; ring]
  have hratio : b m / a m ≤ β / α := by
    rw [div_le_div_iff₀ (ha m) hα]; dsimp only [a, b]
    have hdm : 0 ≤ δ * (m : ℝ) := by positivity
    nlinarith
  have hsq : b m ^ 2 / a m ^ 4 ≤ (β / α) ^ 2 * (1 / a m ^ 2) := by
    have h1 := pow_le_pow_left₀ (div_nonneg ((ha m).trans (hab m)).le (ha m).le) hratio 2
    rw [show b m ^ 2 / a m ^ 4 = (b m / a m) ^ 2 * (1 / a m ^ 2) by field_simp [(ha m).ne']]
    gcongr
  have hterm : 1 / (3 * π * a m ^ 2) + 2 * b m ^ 2 / (3 * π * a m ^ 4) ≤
      (1 / (3 * π) + 2 * (β / α) ^ 2 / (3 * π)) * (1 / a m ^ 2) := by
    have h3 : 2 / (3 * π) * (b m ^ 2 / a m ^ 4) ≤
        2 / (3 * π) * ((β / α) ^ 2 * (1 / a m ^ 2)) := by gcongr
    have heq1 : 1 / (3 * π * a m ^ 2) = 1 / (3 * π) * (1 / a m ^ 2) := by
      field_simp [Real.pi_ne_zero, (ha m).ne']
    have heq2 : 2 * b m ^ 2 / (3 * π * a m ^ 4) = 2 / (3 * π) * (b m ^ 2 / a m ^ 4) := by
      field_simp [Real.pi_ne_zero, (ha m).ne']
    have heq3 : 2 / (3 * π) * ((β / α) ^ 2 * (1 / a m ^ 2)) =
        2 * (β / α) ^ 2 / (3 * π) * (1 / a m ^ 2) := by ring
    linarith
  have hfac : 0 ≤ (β - α) / Real.sqrt y := by positivity
  calc (β - α) / Real.sqrt y * (1 / (3 * π * a m ^ 2) + 2 * b m ^ 2 / (3 * π * a m ^ 4))
      ≤ (β - α) / Real.sqrt y * ((1 / (3 * π) + 2 * (β / α) ^ 2 / (3 * π)) * (1 / a m ^ 2)) :=
        mul_le_mul_of_nonneg_left hterm hfac
    _ = _ := by ring

private lemma pair_mordell_lintegral_sum_ne_top {α β δ y : ℝ} (hα : 0 < α) (hβ : α < β)
    (hδ : 0 < δ) (hy : 0 < y) :
    (∑' m : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ),
        ‖Real.exp (-3 * π * y * x ^ 2) *
          (Real.exp (-6 * π * (δ * (m : ℝ) + α) * y * x) -
            Real.exp (-6 * π * (δ * (m : ℝ) + β) * y * x))‖ₑ) ≠ ⊤ := by
  let a : ℕ → ℝ := fun m ↦ δ * (m : ℝ) + α
  let b : ℕ → ℝ := fun m ↦ δ * (m : ℝ) + β
  have ha : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp only [a]; positivity
  have hab : ∀ m : ℕ, a m < b m := fun m ↦ by dsimp only [a, b]; linarith
  have hsum_bd : Summable fun m : ℕ ↦ ((β - α) / (6 * π * y)) * (1 / a m ^ 2) :=
    (summable_tsum_inv_shift_sq hα hδ).mul_left _
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' m : ℕ,
      ((β - α) / (6 * π * y)) * (1 / a m ^ 2))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_bd]
  refine tsum_le_tsum fun m ↦ ?_
  refine (pair_mordell_lintegral_le (ha m) (hab m) hy).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show b m - a m = β - α by dsimp only [a, b]; ring]
  have hle : a m ^ 2 ≤ a m * b m := by nlinarith [ha m, hab m]
  calc (β - α) / (6 * π * y * a m * b m)
      = (β - α) / (6 * π * y) * (1 / (a m * b m)) := by
        field_simp [Real.pi_ne_zero, hy.ne', (ha m).ne', ((ha m).trans (hab m)).ne']
    _ ≤ (β - α) / (6 * π * y) * (1 / a m ^ 2) := by gcongr

private lemma integrable_tsum_of_lintegral_ne_top {μ : Measure ℝ} {f : ℕ → ℝ → ℝ}
    (hmeas : ∀ m : ℕ, AEStronglyMeasurable (f m) μ)
    (hsum : (∑' m : ℕ, ∫⁻ x, ‖f m x‖ₑ ∂μ) ≠ ⊤) :
    Integrable (fun x ↦ ∑' m : ℕ, f m x) μ := by
  refine ⟨AEStronglyMeasurable.tsum hmeas, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hsum)
  rw [← MeasureTheory.lintegral_tsum (fun m ↦ (hmeas m).eNorm)]
  exact MeasureTheory.lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm

private lemma paired_series_period_eq_mordell {α β δ y : ℝ} (hα : 0 < α) (hβ : α < β)
    (hδ : 0 < δ) (hy : 0 < y) :
    (∫ t in Set.Ioi (0 : ℝ),
        (∑' m : ℕ, ((δ * (m : ℝ) + α) * Real.exp (-3 * π * (δ * (m : ℝ) + α) ^ 2 * t) -
          (δ * (m : ℝ) + β) * Real.exp (-3 * π * (δ * (m : ℝ) + β) ^ 2 * t))) /
          Real.sqrt (t + y)) =
      2 * Real.sqrt y * ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-3 * π * y * x ^ 2) *
          ∑' m : ℕ, (Real.exp (-6 * π * (δ * (m : ℝ) + α) * y * x) -
            Real.exp (-6 * π * (δ * (m : ℝ) + β) * y * x)) := by
  let ft : ℕ → ℝ → ℝ := fun m t ↦
    ((δ * (m : ℝ) + α) * Real.exp (-3 * π * (δ * (m : ℝ) + α) ^ 2 * t) -
      (δ * (m : ℝ) + β) * Real.exp (-3 * π * (δ * (m : ℝ) + β) ^ 2 * t)) / Real.sqrt (t + y)
  let fx : ℕ → ℝ → ℝ := fun m x ↦
    Real.exp (-3 * π * y * x ^ 2) *
      (Real.exp (-6 * π * (δ * (m : ℝ) + α) * y * x) -
        Real.exp (-6 * π * (δ * (m : ℝ) + β) * y * x))
  have hft_meas : ∀ m : ℕ, AEStronglyMeasurable (ft m) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro m
    have hnum : Continuous (fun t : ℝ ↦
      (δ * (m : ℝ) + α) * Real.exp (-3 * π * (δ * (m : ℝ) + α) ^ 2 * t) -
        (δ * (m : ℝ) + β) * Real.exp (-3 * π * (δ * (m : ℝ) + β) ^ 2 * t)) := by fun_prop
    have hden : Continuous (fun t : ℝ ↦ Real.sqrt (t + y)) := by fun_prop
    exact ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (hnum.continuousAt.div hden.continuousAt
        (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht])).ne').continuousWithinAt)
      measurableSet_Ioi
  have hfx_meas : ∀ m : ℕ, AEStronglyMeasurable (fx m) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun m ↦ Continuous.aestronglyMeasurable (by fun_prop)
  have hlhs_eq : (∫ t in Set.Ioi (0 : ℝ),
        (∑' m : ℕ, ((δ * (m : ℝ) + α) * Real.exp (-3 * π * (δ * (m : ℝ) + α) ^ 2 * t) -
          (δ * (m : ℝ) + β) * Real.exp (-3 * π * (δ * (m : ℝ) + β) ^ 2 * t))) /
          Real.sqrt (t + y)) = ∑' m : ℕ, ∫ t in Set.Ioi (0 : ℝ), ft m t := by
    rw [← MeasureTheory.integral_tsum hft_meas (pair_period_lintegral_sum_ne_top hα hβ hδ hy)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [ft]; rw [tsum_div_const]
  have hrhs_eq : (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-3 * π * y * x ^ 2) *
          ∑' m : ℕ, (Real.exp (-6 * π * (δ * (m : ℝ) + α) * y * x) -
            Real.exp (-6 * π * (δ * (m : ℝ) + β) * y * x))) =
      ∑' m : ℕ, ∫ x in Set.Ioi (0 : ℝ), fx m x := by
    rw [← MeasureTheory.integral_tsum hfx_meas (pair_mordell_lintegral_sum_ne_top hα hβ hδ hy)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [fx]; rw [← tsum_mul_left]
  rw [hlhs_eq, hrhs_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ pair_period_eq_mordell (by positivity) (by linarith) hy

private lemma real_integral_cast_eq {f : ℝ → ℝ} :
    ((∫ t in Set.Ioi (0 : ℝ), f t : ℝ) : ℂ) = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) :=
  (integral_ofReal (f := f)).symm

private lemma tsum_nat_geom_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c₁ c₂ : ℝ) :
    (∑' m : ℕ, (c₁ * r ^ m - c₂ * r ^ m)) = (c₁ - c₂) / (1 - r) := by
  have h1 := (summable_geometric_of_lt_one hr0 hr1).mul_left c₁
  have h2 := (summable_geometric_of_lt_one hr0 hr1).mul_left c₂
  rw [h1.tsum_sub h2, tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

private lemma g2_imag_axis_paired {t : ℝ} (ht : 0 < t) :
    g2 (I * (t : ℂ)) =
      ((∑' m : ℕ, (((m : ℝ) + 1 / 3) * Real.exp (-3 * π * ((m : ℝ) + 1 / 3) ^ 2 * t) -
        ((m : ℝ) + 2 / 3) * Real.exp (-3 * π * ((m : ℝ) + 2 / 3) ^ 2 * t)) : ℝ) : ℂ) := by
  rw [g2_def]
  let f : ℤ → ℝ := fun n ↦ ((n : ℝ) + 1 / 3) * Real.exp (-3 * π * ((n : ℝ) + 1 / 3) ^ 2 * t)
  have hsum_int : Summable f := by
    have h := summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos (by positivity : (0 : ℝ) < 3 * π) ht)
      (1 / 3)
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦
      |(n : ℝ) + 1 / 3| * Real.exp (-(3 * π * t) * ((n : ℝ) + 1 / 3) ^ 2)) h fun n ↦ ?_
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring_nf)
  have hcast : (∑' n : ℤ, ((n : ℂ) + 1 / 3) *
        Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * (I * (t : ℂ)))) =
      ((∑' n : ℤ, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]; rw [ofReal_mul, Complex.ofReal_exp]; push_cast; congr 2
    linear_combination 3 * π * ((n : ℂ) + 1 / 3) ^ 2 * (t : ℂ) * I_sq
  rw [hcast]; congr 1
  have hpos : Summable fun m : ℕ ↦ f m := hsum_int.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
    hsum_int.comp_injective fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hpos hneg, ← hpos.tsum_add hneg]
  refine tsum_congr fun m ↦ ?_
  dsimp only [f]; push_cast
  rw [show (-((m : ℝ) + 1) + 1 / 3) = -((m : ℝ) + 2 / 3) by ring, neg_sq]; ring

private lemma g1_imag_axis_paired {t : ℝ} (ht : 0 < t) :
    g1 (I * (t : ℂ)) =
      -((∑' m : ℕ, (((m : ℝ) + 1 / 6) * Real.exp (-3 * π * ((m : ℝ) + 1 / 6) ^ 2 * t) -
        ((m : ℝ) + 5 / 6) * Real.exp (-3 * π * ((m : ℝ) + 5 / 6) ^ 2 * t)) : ℝ) : ℂ) := by
  rw [g1_def]; congr 1
  let f : ℤ → ℝ := fun n ↦ ((n : ℝ) + 1 / 6) * Real.exp (-3 * π * ((n : ℝ) + 1 / 6) ^ 2 * t)
  have hsum_int : Summable f := by
    have h := summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos (by positivity : (0 : ℝ) < 3 * π) ht)
      (1 / 6)
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦
      |(n : ℝ) + 1 / 6| * Real.exp (-(3 * π * t) * ((n : ℝ) + 1 / 6) ^ 2)) h fun n ↦ ?_
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring_nf)
  have hcast : (∑' n : ℤ, ((n : ℂ) + 1 / 6) *
        Complex.exp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * (I * (t : ℂ)))) =
      ((∑' n : ℤ, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]; rw [ofReal_mul, Complex.ofReal_exp]; push_cast; congr 2
    linear_combination 3 * π * ((n : ℂ) + 1 / 6) ^ 2 * (t : ℂ) * I_sq
  rw [hcast]; congr 1
  have hpos : Summable fun m : ℕ ↦ f m := hsum_int.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
    hsum_int.comp_injective fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hpos hneg, ← hpos.tsum_add hneg]
  refine tsum_congr fun m ↦ ?_
  dsimp only [f]; push_cast
  rw [show (-((m : ℝ) + 1) + 1 / 6) = -((m : ℝ) + 5 / 6) by ring, neg_sq]; ring

private lemma g0_imag_axis_paired {t : ℝ} (ht : 0 < t) :
    g0 (I * (t : ℂ)) =
      ((∑' k : ℕ, ((2 * (k : ℝ) + 1 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 1 / 3) ^ 2 * t) -
          (2 * (k : ℝ) + 4 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 4 / 3) ^ 2 * t)) : ℝ) : ℂ) +
      ((∑' k : ℕ, ((2 * (k : ℝ) + 2 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 2 / 3) ^ 2 * t) -
          (2 * (k : ℝ) + 5 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 5 / 3) ^ 2 * t)) : ℝ) : ℂ) := by
  rw [g0_def]
  let f : ℤ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * ((n : ℝ) + 1 / 3) * Real.exp (-3 * π * ((n : ℝ) + 1 / 3) ^ 2 * t)
  have hsum_int : Summable f := by
    have h := summable_abs_mul_exp_neg_mul_int_add_sq (mul_pos (by positivity : (0 : ℝ) < 3 * π) ht)
      (1 / 3)
    refine Summable.of_norm_bounded (g := fun n : ℤ ↦
      |(n : ℝ) + 1 / 3| * Real.exp (-(3 * π * t) * ((n : ℝ) + 1 / 3) ^ 2)) h fun n ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _)]
    exact le_of_eq (by ring_nf)
  have hcast : (∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) *
        Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * (I * (t : ℂ)))) =
      ((∑' n : ℤ, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]; rw [ofReal_mul, ofReal_mul, Complex.ofReal_exp]; push_cast; congr 2
    linear_combination 3 * π * ((n : ℂ) + 1 / 3) ^ 2 * (t : ℂ) * I_sq
  rw [hcast, ← Complex.ofReal_add]; congr 1
  have hpos : Summable fun m : ℕ ↦ f m := hsum_int.comp_injective Nat.cast_injective
  have hneg : Summable fun m : ℕ ↦ f (-((m : ℤ) + 1)) :=
    hsum_int.comp_injective fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
  have hsplit : ∀ g : ℕ → ℝ, Summable g →
      (∑' m : ℕ, g m) = ∑' k : ℕ, (g (2 * k) + g (2 * k + 1)) := fun g hg ↦ by
    have he : Summable fun k : ℕ ↦ g (2 * k) :=
      hg.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)
    have ho : Summable fun k : ℕ ↦ g (2 * k + 1) :=
      hg.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hsplit _ hpos, hsplit _ hneg]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    have hpow1 : (-1 : ℝ) ^ ((2 * k : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, pow_mul, neg_one_sq, one_pow]
    have hpow2 : (-1 : ℝ) ^ ((2 * k + 1 : ℕ) : ℤ) = -1 := by
      rw [zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow1, hpow2]; push_cast; ring_nf
  · refine tsum_congr fun k ↦ ?_
    dsimp only [f]
    have hpow1 : (-1 : ℝ) ^ (-(((2 * k : ℕ) : ℤ) + 1)) = -1 := by
      rw [show -(((2 * k : ℕ) : ℤ) + 1) = -(↑(2 * k + 1) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul]
    have hpow2 : (-1 : ℝ) ^ (-(((2 * k + 1 : ℕ) : ℤ) + 1)) = 1 := by
      rw [show -(((2 * k + 1 : ℕ) : ℤ) + 1) = -(↑(2 * (k + 1)) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, pow_mul, neg_one_sq, one_pow]
    rw [hpow1, hpow2]; push_cast
    rw [show (-((2 : ℝ) * (k : ℝ) + 1) + 1 / 3) = -(2 * (k : ℝ) + 2 / 3) by ring,
      show (-((2 : ℝ) * (k : ℝ) + 1 + 1) + 1 / 3) = -(2 * (k : ℝ) + 5 / 3) by ring,
      neg_sq, neg_sq]; ring

private lemma integrableOn_paired_period_real {α β y : ℝ} (hα : 0 < α) (hβ : α < β) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦
      (∑' k : ℕ, ((2 * (k : ℝ) + α) * Real.exp (-3 * π * (2 * (k : ℝ) + α) ^ 2 * t) -
        (2 * (k : ℝ) + β) * Real.exp (-3 * π * (2 * (k : ℝ) + β) ^ 2 * t))) /
        Real.sqrt (t + y)) (Set.Ioi (0 : ℝ)) := by
  have hint := integrable_tsum_of_lintegral_ne_top
    (fun k : ℕ ↦ by
      have hnum : Continuous (fun t : ℝ ↦
        (2 * (k : ℝ) + α) * Real.exp (-3 * π * (2 * (k : ℝ) + α) ^ 2 * t) -
          (2 * (k : ℝ) + β) * Real.exp (-3 * π * (2 * (k : ℝ) + β) ^ 2 * t)) := by fun_prop
      have hden : Continuous (fun t : ℝ ↦ Real.sqrt (t + y)) := by fun_prop
      exact ContinuousOn.aestronglyMeasurable (fun t ht ↦
        (hnum.continuousAt.div hden.continuousAt
          (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp ht])).ne').continuousWithinAt)
        measurableSet_Ioi)
    (pair_period_lintegral_sum_ne_top hα hβ two_pos hy)
  exact hint.congr (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [tsum_div_const])

private lemma integrableOn_paired_mordell_real {α β y : ℝ} (hα : 0 < α) (hβ : α < β) (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦
      Real.exp (-3 * π * y * x ^ 2) *
        ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + α) * y * x) -
          Real.exp (-6 * π * (2 * (k : ℝ) + β) * y * x))) (Set.Ioi (0 : ℝ)) := by
  have hint := integrable_tsum_of_lintegral_ne_top
    (fun k : ℕ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (pair_mordell_lintegral_sum_ne_top hα hβ two_pos hy)
  exact hint.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [← tsum_mul_left])

private lemma periodRVec_eq_watsonMordell_imag {y : ℝ} (hy : 0 < y) :
    periodRVec (I * (y : ℂ)) =
      (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * (I * (y : ℂ)))) •
        ![watsonJ2 (I * (y : ℂ)), -watsonJ1 (I * (y : ℂ)), watsonJ3 (I * (y : ℂ))] := by
  have hsqy : Complex.sqrt (-I * (I * (y : ℂ))) = (Real.sqrt y : ℂ) := by
    rw [show -I * (I * (y : ℂ)) = (y : ℂ) by linear_combination -(y : ℂ) * I_sq,
      csqrt_ofReal_nonneg hy.le]
  rw [hsqy]
  ext i
  fin_cases i
  · -- Component 0: g0 ↔ watsonJ2
    simp only [Fin.zero_eta, Fin.isValue, periodRVec_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    rw [periodIntegralZero_imag_axis g0 hy]
    have hg0_eq : (∫ t in Set.Ioi (0 : ℝ), g0 (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) =
        ((∫ t in Set.Ioi (0 : ℝ),
            (∑' k : ℕ, ((2 * (k : ℝ) + 1 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 1 / 3) ^ 2 * t) -
              (2 * (k : ℝ) + 4 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 4 / 3) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ) +
        ((∫ t in Set.Ioi (0 : ℝ),
            (∑' k : ℕ, ((2 * (k : ℝ) + 2 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 2 / 3) ^ 2 * t) -
              (2 * (k : ℝ) + 5 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 5 / 3) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ) := by
      have h1 : IntegrableOn (fun t : ℝ ↦
          (((∑' k : ℕ, ((2 * (k : ℝ) + 1 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 1 / 3) ^ 2 * t) -
            (2 * (k : ℝ) + 4 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 4 / 3) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_paired_period_real (α := 1 / 3) (β := 4 / 3)
          (by norm_num) (by norm_num) hy).ofReal
      have h2 : IntegrableOn (fun t : ℝ ↦
          (((∑' k : ℕ, ((2 * (k : ℝ) + 2 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 2 / 3) ^ 2 * t) -
            (2 * (k : ℝ) + 5 / 3) * Real.exp (-3 * π * (2 * (k : ℝ) + 5 / 3) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_paired_period_real (α := 2 / 3) (β := 5 / 3)
          (by norm_num) (by norm_num) hy).ofReal
      rw [real_integral_cast_eq, real_integral_cast_eq, ← MeasureTheory.integral_add h1 h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [g0_imag_axis_paired ht, add_div]; push_cast; rfl
    rw [hg0_eq,
      paired_series_period_eq_mordell (α := 1 / 3) (β := 4 / 3) (δ := 2)
        (by norm_num) (by norm_num) two_pos hy,
      paired_series_period_eq_mordell (α := 2 / 3) (β := 5 / 3) (δ := 2)
        (by norm_num) (by norm_num) two_pos hy]
    have hj2_eq : watsonJ2 (I * (y : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-3 * π * y * x ^ 2) *
              ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 1 / 3) * y * x) -
                Real.exp (-6 * π * (2 * (k : ℝ) + 4 / 3) * y * x)) : ℝ) : ℂ) +
        ((∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-3 * π * y * x ^ 2) *
              ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 2 / 3) * y * x) -
                Real.exp (-6 * π * (2 * (k : ℝ) + 5 / 3) * y * x)) : ℝ) : ℂ) := by
      have h1 : IntegrableOn (fun x : ℝ ↦
          ((Real.exp (-3 * π * y * x ^ 2) *
            ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 1 / 3) * y * x) -
              Real.exp (-6 * π * (2 * (k : ℝ) + 4 / 3) * y * x)) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_paired_mordell_real (α := 1 / 3) (β := 4 / 3)
          (by norm_num) (by norm_num) hy).ofReal
      have h2 : IntegrableOn (fun x : ℝ ↦
          ((Real.exp (-3 * π * y * x ^ 2) *
            ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 2 / 3) * y * x) -
              Real.exp (-6 * π * (2 * (k : ℝ) + 5 / 3) * y * x)) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_paired_mordell_real (α := 2 / 3) (β := 5 / 3)
          (by norm_num) (by norm_num) hy).ofReal
      rw [watsonJ2_def, real_integral_cast_eq, real_integral_cast_eq,
        ← MeasureTheory.integral_add h1 h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hw : 0 < (π * (I * (y : ℂ)) * (x : ℂ)).im := by
        simp only [mul_im, mul_re, ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
          one_mul, zero_add, add_zero]
        exact mul_pos (mul_pos Real.pi_pos hy) hx0
      have hrat := cos_ratio_one_three_eq hw
      rw [show 3 * (π * (I * (y : ℂ)) * (x : ℂ)) = 3 * π * (I * (y : ℂ)) * (x : ℂ) by ring] at hrat
      rw [hrat]
      have hg : Complex.exp (3 * π * I * (I * (y : ℂ)) * (x : ℂ) ^ 2) =
          (Real.exp (-3 * π * y * x ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 3 * π * (y : ℂ) * (x : ℂ) ^ 2 * I_sq
      have he2 : Complex.exp (2 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-2 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 2 * π * (y : ℂ) * (x : ℂ) * I_sq
      have he4 : Complex.exp (4 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-4 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 4 * π * (y : ℂ) * (x : ℂ) * I_sq
      rw [hg, he2, he4]
      set u : ℝ := Real.exp (-2 * π * y * x)
      have hu0 : 0 < u := Real.exp_pos _
      have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < 2 * π * y * x := by positivity
        linarith)
      have hr1 : u ^ 6 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
      have ht1 : (∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 1 / 3) * y * x) -
          Real.exp (-6 * π * (2 * (k : ℝ) + 4 / 3) * y * x))) = (u - u ^ 4) / (1 - u ^ 6) := by
        rw [← tsum_nat_geom_sub (pow_nonneg hu0.le 6) hr1 u (u ^ 4)]
        refine tsum_congr fun k ↦ ?_
        have h1' : Real.exp (-6 * π * (2 * (k : ℝ) + 1 / 3) * y * x) = u * (u ^ 6) ^ k := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        have h2' : Real.exp (-6 * π * (2 * (k : ℝ) + 4 / 3) * y * x) = u ^ 4 * (u ^ 6) ^ k := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add]; congr 1; push_cast; ring
        rw [h1', h2']
      have ht2 : (∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 2 / 3) * y * x) -
          Real.exp (-6 * π * (2 * (k : ℝ) + 5 / 3) * y * x))) = (u ^ 2 - u ^ 5) / (1 - u ^ 6) := by
        rw [← tsum_nat_geom_sub (pow_nonneg hu0.le 6) hr1 (u ^ 2) (u ^ 5)]
        refine tsum_congr fun k ↦ ?_
        have h1' : Real.exp (-6 * π * (2 * (k : ℝ) + 2 / 3) * y * x) = u ^ 2 * (u ^ 6) ^ k := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add]; congr 1; push_cast; ring
        have h2' : Real.exp (-6 * π * (2 * (k : ℝ) + 5 / 3) * y * x) = u ^ 5 * (u ^ 6) ^ k := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add]; congr 1; push_cast; ring
        rw [h1', h2']
      rw [ht1, ht2, show Real.exp (-4 * π * y * x) = u ^ 2 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      have h1u6 : (1 : ℂ) - (u : ℂ) ^ 6 ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
      have hden_ne : (1 : ℂ) - (u : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
        have : 0 < 1 - u + u ^ 2 := by nlinarith
        exact_mod_cast this.ne'
      push_cast; field_simp [h1u6, hden_ne]; ring
    rw [hj2_eq]; push_cast
    linear_combination -2 * (Real.sqrt 3 : ℂ) * (2 * (Real.sqrt y : ℂ)) *
      ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2) *
          ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 1 / 3) * y * x) -
            Real.exp (-6 * π * (2 * (k : ℝ) + 4 / 3) * y * x)) : ℝ) +
       (∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2) *
          ∑' k : ℕ, (Real.exp (-6 * π * (2 * (k : ℝ) + 2 / 3) * y * x) -
            Real.exp (-6 * π * (2 * (k : ℝ) + 5 / 3) * y * x)) : ℝ)) * I_sq
  · -- Component 1: g1 ↔ -watsonJ1
    simp only [Fin.mk_one, Fin.isValue, periodRVec_one, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [periodIntegralZero_imag_axis g1 hy]
    have hg1_eq : (∫ t in Set.Ioi (0 : ℝ), g1 (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) =
        -((∫ t in Set.Ioi (0 : ℝ),
            (∑' m : ℕ, ((1 * (m : ℝ) + 1 / 6) * Real.exp (-3 * π * (1 * (m : ℝ) + 1 / 6) ^ 2 * t) -
              (1 * (m : ℝ) + 5 / 6) * Real.exp (-3 * π * (1 * (m : ℝ) + 5 / 6) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ) := by
      rw [real_integral_cast_eq, ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [g1_imag_axis_paired ht, neg_div]; simp only [one_mul]; push_cast; rfl
    rw [hg1_eq, paired_series_period_eq_mordell (α := 1 / 6) (β := 5 / 6) (δ := 1)
        (by norm_num) (by norm_num) one_pos hy]
    have hj1_eq : watsonJ1 (I * (y : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-3 * π * y * x ^ 2) *
              ∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 6) * y * x) -
                Real.exp (-6 * π * (1 * (m : ℝ) + 5 / 6) * y * x)) : ℝ) : ℂ) := by
      rw [watsonJ1_def, real_integral_cast_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hw : 0 < (π * (I * (y : ℂ)) * (x : ℂ)).im := by
        simp only [mul_im, mul_re, ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
          one_mul, zero_add, add_zero]
        exact mul_pos (mul_pos Real.pi_pos hy) hx0
      have hrat := sin_ratio_two_three_eq hw
      rw [show 2 * (π * (I * (y : ℂ)) * (x : ℂ)) = 2 * π * (I * (y : ℂ)) * (x : ℂ) by ring,
        show 3 * (π * (I * (y : ℂ)) * (x : ℂ)) = 3 * π * (I * (y : ℂ)) * (x : ℂ) by ring] at hrat
      rw [hrat]
      have hg : Complex.exp (3 * π * I * (I * (y : ℂ)) * (x : ℂ) ^ 2) =
          (Real.exp (-3 * π * y * x ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 3 * π * (y : ℂ) * (x : ℂ) ^ 2 * I_sq
      have he1 : Complex.exp (I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination π * (y : ℂ) * (x : ℂ) * I_sq
      have he2 : Complex.exp (2 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-2 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 2 * π * (y : ℂ) * (x : ℂ) * I_sq
      have he4 : Complex.exp (4 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-4 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 4 * π * (y : ℂ) * (x : ℂ) * I_sq
      rw [hg, he1, he2, he4]
      set u : ℝ := Real.exp (-π * y * x)
      have hu0 : 0 < u := Real.exp_pos _
      have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < π * y * x := by positivity
        linarith)
      have hr1 : u ^ 6 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
      have ht1 : (∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 6) * y * x) -
          Real.exp (-6 * π * (1 * (m : ℝ) + 5 / 6) * y * x))) = (u - u ^ 5) / (1 - u ^ 6) := by
        rw [← tsum_nat_geom_sub (pow_nonneg hu0.le 6) hr1 u (u ^ 5)]
        refine tsum_congr fun m ↦ ?_
        have h1' : Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 6) * y * x) = u * (u ^ 6) ^ m := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        have h2' : Real.exp (-6 * π * (1 * (m : ℝ) + 5 / 6) * y * x) = u ^ 5 * (u ^ 6) ^ m := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add]; congr 1; push_cast; ring
        rw [h1', h2']
      rw [ht1, show Real.exp (-2 * π * y * x) = u ^ 2 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
        show Real.exp (-4 * π * y * x) = u ^ 4 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      have h1u6 : (1 : ℂ) - (u : ℂ) ^ 6 ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
      have hden_ne : (1 : ℂ) + (u : ℂ) ^ 2 + (u : ℂ) ^ 4 ≠ 0 := by
        have : 0 < 1 + u ^ 2 + u ^ 4 := by positivity
        exact_mod_cast this.ne'
      push_cast; field_simp [h1u6, hden_ne]; ring
    rw [hj1_eq]; push_cast
    linear_combination 2 * (Real.sqrt 3 : ℂ) * (2 * (Real.sqrt y : ℂ)) *
      ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2) *
          ∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 6) * y * x) -
            Real.exp (-6 * π * (1 * (m : ℝ) + 5 / 6) * y * x)) : ℝ) : ℂ) * I_sq
  · -- Component 2: g2 ↔ watsonJ3
    simp only [Fin.reduceFinMk, Fin.isValue, periodRVec_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [periodIntegralZero_imag_axis g2 hy]
    have hg2_eq : (∫ t in Set.Ioi (0 : ℝ), g2 (I * (t : ℂ)) / (Real.sqrt (t + y) : ℂ)) =
        ((∫ t in Set.Ioi (0 : ℝ),
            (∑' m : ℕ, ((1 * (m : ℝ) + 1 / 3) * Real.exp (-3 * π * (1 * (m : ℝ) + 1 / 3) ^ 2 * t) -
              (1 * (m : ℝ) + 2 / 3) * Real.exp (-3 * π * (1 * (m : ℝ) + 2 / 3) ^ 2 * t))) /
            Real.sqrt (t + y) : ℝ) : ℂ) := by
      rw [real_integral_cast_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [g2_imag_axis_paired ht]; simp only [one_mul]; push_cast; rfl
    rw [hg2_eq, paired_series_period_eq_mordell (α := 1 / 3) (β := 2 / 3) (δ := 1)
        (by norm_num) (by norm_num) one_pos hy]
    have hj3_eq : watsonJ3 (I * (y : ℂ)) =
        ((∫ x in Set.Ioi (0 : ℝ),
            Real.exp (-3 * π * y * x ^ 2) *
              ∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 3) * y * x) -
                Real.exp (-6 * π * (1 * (m : ℝ) + 2 / 3) * y * x)) : ℝ) : ℂ) := by
      rw [watsonJ3_def, real_integral_cast_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hw : 0 < (π * (I * (y : ℂ)) * (x : ℂ)).im := by
        simp only [mul_im, mul_re, ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
          one_mul, zero_add, add_zero]
        exact mul_pos (mul_pos Real.pi_pos hy) hx0
      have hrat := sin_ratio_one_three_eq hw
      rw [show 3 * (π * (I * (y : ℂ)) * (x : ℂ)) = 3 * π * (I * (y : ℂ)) * (x : ℂ) by ring] at hrat
      rw [hrat]
      have hg : Complex.exp (3 * π * I * (I * (y : ℂ)) * (x : ℂ) ^ 2) =
          (Real.exp (-3 * π * y * x ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 3 * π * (y : ℂ) * (x : ℂ) ^ 2 * I_sq
      have he2 : Complex.exp (2 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-2 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 2 * π * (y : ℂ) * (x : ℂ) * I_sq
      have he4 : Complex.exp (4 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
          (Real.exp (-4 * π * y * x) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast
        linear_combination 4 * π * (y : ℂ) * (x : ℂ) * I_sq
      rw [hg, he2, he4]
      set u : ℝ := Real.exp (-2 * π * y * x)
      have hu0 : 0 < u := Real.exp_pos _
      have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < 2 * π * y * x := by positivity
        linarith)
      have hr1 : u ^ 3 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
      have ht1 : (∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 3) * y * x) -
          Real.exp (-6 * π * (1 * (m : ℝ) + 2 / 3) * y * x))) = (u - u ^ 2) / (1 - u ^ 3) := by
        rw [← tsum_nat_geom_sub (pow_nonneg hu0.le 3) hr1 u (u ^ 2)]
        refine tsum_congr fun m ↦ ?_
        have h1' : Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 3) * y * x) = u * (u ^ 3) ^ m := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        have h2' : Real.exp (-6 * π * (1 * (m : ℝ) + 2 / 3) * y * x) = u ^ 2 * (u ^ 3) ^ m := by
          dsimp only [u]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_add]; congr 1; push_cast; ring
        rw [h1', h2']
      rw [ht1, show Real.exp (-4 * π * y * x) = u ^ 2 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      have h1u3 : (1 : ℂ) - (u : ℂ) ^ 3 ≠ 0 := by exact_mod_cast (sub_pos.mpr hr1).ne'
      have hden_ne : (1 : ℂ) + (u : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
        have : 0 < 1 + u + u ^ 2 := by positivity
        exact_mod_cast this.ne'
      push_cast; field_simp [h1u3, hden_ne]; ring
    rw [hj3_eq]; push_cast
    linear_combination -2 * (Real.sqrt 3 : ℂ) * (2 * (Real.sqrt y : ℂ)) *
      ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-3 * π * y * x ^ 2) *
          ∑' m : ℕ, (Real.exp (-6 * π * (1 * (m : ℝ) + 1 / 3) * y * x) -
            Real.exp (-6 * π * (1 * (m : ℝ) + 2 / 3) * y * x)) : ℝ) : ℂ) * I_sq

/-! ### 2. Main Mordell-Integral Identification and Counterexample -/

/-- Zwegers' identification of the period integral vector $R(\tau)$ with Watson's Mordell
integrals (Section 1, Lemma 1.1 / Zwegers Lemma 3.3):
$R(\tau) = 4\sqrt{3}\sqrt{-i\tau}\,(j_2(\tau), -j_1(\tau), j_3(\tau))^T$ for $\tau \in \mathbb{H}$.
-/
theorem periodRVec_eq_watsonMordell {τ : ℂ} (hτ : 0 < τ.im) :
    periodRVec τ =
      (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * τ)) •
        ![watsonJ2 τ, -watsonJ1 τ, watsonJ3 τ] := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conn : IsPreconnected U := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  have hsqrt_diff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.sqrt (-I * z)) U := fun z hz ↦ by
    have hz' : 0 < z.im := hz
    have hre : 0 < (-I * z).re := by simpa [mul_comm] using hz'
    have hd : HasDerivAt (fun w : ℂ ↦ -I * w) (-I) z := by
      simpa using (hasDerivAt_id z).const_mul (-I)
    have hsq := Complex.hasDerivAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
    exact (HasDerivAt.comp z hsq hd).differentiableAt.differentiableWithinAt
  have hα : (0 : ℝ) < π / 24 := by positivity
  have hray0 := decay_along_imag_axis (ε := -1) hα (fun hz ↦ by simpa using g0_neg_inv hz)
    g0_decay g1_decay
  have hray1 := decay_along_imag_axis (ε := -1) hα (fun hz ↦ by simpa using g1_neg_inv hz)
    g1_decay g0_decay
  have hray2 := decay_along_imag_axis (ε := 1) hα (fun hz ↦ by simpa using g2_neg_inv hz)
    g2_decay g2_decay
  have hfreq_base : ∀ (f₁ f₂ : ℂ → ℂ), DifferentiableOn ℂ f₁ U → DifferentiableOn ℂ f₂ U →
      (∀ y : ℝ, 0 < y → f₁ (I * (y : ℂ)) = f₂ (I * (y : ℂ))) → f₁ τ = f₂ τ := by
    intro f₁ f₂ hf₁ hf₂ himag
    have hfreq : ∃ᶠ z in 𝓝[≠] I, f₁ z = f₂ z := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨t, ht_open, hI_mem, hsub⟩ := hs
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp ht_open I hI_mem
      let y : ℝ := 1 + r / 2
      have hy : 0 < y := by positivity
      have hIy_ne : I * (y : ℂ) ≠ I := fun h ↦ by
        have := congrArg Complex.im h
        simp only [y, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, one_mul, zero_add] at this
        linarith
      have hIy_ball : I * (y : ℂ) ∈ Metric.ball I r := by
        rw [Metric.mem_ball, dist_eq_norm,
          show I * (y : ℂ) - I = I * (((r / 2 : ℝ) : ℂ)) by dsimp only [y]; push_cast; ring,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr_pos).le]
        linarith
      exact ⟨I * (y : ℂ), hsub ⟨hr_ball hIy_ball, hIy_ne⟩, himag y hy⟩
    exact (hf₁.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hf₂.analyticOnNhd hU_open) hU_conn (by simp [U] : I ∈ U) hfreq hτ
  ext i
  fin_cases i
  · exact hfreq_base (fun z ↦ periodRVec z 0)
      (fun z ↦ (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * z)) * watsonJ2 z)
      (by
        have h := (differentiableOn_const (-2 * I * (Real.sqrt 3 : ℂ))).mul
          (differentiableOn_periodIntegralZero hα differentiableOn_g0 hray0)
        exact h.congr fun z _ ↦ periodRVec_zero z)
      (((differentiableOn_const _).mul hsqrt_diff).mul differentiableOn_watsonJ2)
      (fun y hy ↦ congrFun (periodRVec_eq_watsonMordell_imag hy) 0)
  · exact hfreq_base (fun z ↦ periodRVec z 1)
      (fun z ↦ (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * z)) * (-watsonJ1 z))
      (by
        have h := (differentiableOn_const (-2 * I * (Real.sqrt 3 : ℂ))).mul
          (differentiableOn_periodIntegralZero hα differentiableOn_g1 hray1)
        exact h.congr fun z _ ↦ periodRVec_one z)
      (((differentiableOn_const _).mul hsqrt_diff).mul differentiableOn_watsonJ1.neg)
      (fun y hy ↦ congrFun (periodRVec_eq_watsonMordell_imag hy) 1)
  · exact hfreq_base (fun z ↦ periodRVec z 2)
      (fun z ↦ (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * z)) * watsonJ3 z)
      (by
        have h := (differentiableOn_const (-2 * I * (Real.sqrt 3 : ℂ))).mul
          (differentiableOn_periodIntegralZero hα differentiableOn_g2 hray2)
        exact h.congr fun z _ ↦ periodRVec_two z)
      (((differentiableOn_const _).mul hsqrt_diff).mul differentiableOn_watsonJ3)
      (fun y hy ↦ congrFun (periodRVec_eq_watsonMordell_imag hy) 2)

/-- Counterexample to the printed first component of $R(\tau)$ on line 150 of
`MockThetaWWatson.tex` (`arXiv:2510.21157`): at $\tau = i/1000$,
$j_2(i/1000) \ne j_1(i/1000)$, so
$R(\tau) \ne 4\sqrt{3}\sqrt{-i\tau}(j_1(\tau), -j_1(\tau), j_3(\tau))^T$. -/
theorem watson_R_unrepaired_false :
    ∃ τ : ℂ, 0 < τ.im ∧
      periodRVec τ ≠
        (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * τ)) •
          ![watsonJ1 τ, -watsonJ1 τ, watsonJ3 τ] := by
  let y : ℝ := 1 / 1000
  have hy : 0 < y := by positivity
  refine ⟨I * (y : ℂ), by simp [y], fun heq ↦ ?_⟩
  have htrue := periodRVec_eq_watsonMordell (τ := I * (y : ℂ)) (by simp [y])
  have h0 : (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * (I * (y : ℂ)))) * watsonJ2 (I * (y : ℂ)) =
      (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * (I * (y : ℂ)))) * watsonJ1 (I * (y : ℂ)) := by
    have h1 := congrFun htrue 0
    have h2 := congrFun heq 0
    simpa using h1.symm.trans h2
  have hsqy : Complex.sqrt (-I * (I * (y : ℂ))) = (Real.sqrt y : ℂ) := by
    rw [show -I * (I * (y : ℂ)) = (y : ℂ) by linear_combination -(y : ℂ) * I_sq,
      csqrt_ofReal_nonneg hy.le]
  have hfac_ne : (4 * (Real.sqrt 3 : ℂ) * Complex.sqrt (-I * (I * (y : ℂ)))) ≠ 0 := by
    rw [hsqy]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')
  have hj_eq : watsonJ2 (I * (y : ℂ)) = watsonJ1 (I * (y : ℂ)) :=
    mul_left_cancel₀ hfac_ne h0
  let f2 : ℝ → ℝ := fun x ↦
    Real.exp (-3 * π * y * x ^ 2) *
      (Real.exp (-2 * π * y * x) / (1 - Real.exp (-2 * π * y * x) + Real.exp (-4 * π * y * x)))
  let f1 : ℝ → ℝ := fun x ↦
    Real.exp (-3 * π * y * x ^ 2) *
      (Real.exp (-π * y * x) * (1 + Real.exp (-2 * π * y * x)) /
        (1 + Real.exp (-2 * π * y * x) + Real.exp (-4 * π * y * x)))
  have hj2_real : watsonJ2 (I * (y : ℂ)) = ((∫ x in Set.Ioi (0 : ℝ), f2 x : ℝ) : ℂ) := by
    rw [watsonJ2_def, real_integral_cast_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hw : 0 < (π * (I * (y : ℂ)) * (x : ℂ)).im := by
      simp only [mul_im, mul_re, ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        one_mul, zero_add, add_zero]
      exact mul_pos (mul_pos Real.pi_pos hy) hx
    have hrat := cos_ratio_one_three_eq hw
    rw [show 3 * (π * (I * (y : ℂ)) * (x : ℂ)) = 3 * π * (I * (y : ℂ)) * (x : ℂ) by ring] at hrat
    rw [hrat]
    have hg : Complex.exp (3 * π * I * (I * (y : ℂ)) * (x : ℂ) ^ 2) =
        (Real.exp (-3 * π * y * x ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 3 * π * (y : ℂ) * (x : ℂ) ^ 2 * I_sq
    have he2 : Complex.exp (2 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
        (Real.exp (-2 * π * y * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 2 * π * (y : ℂ) * (x : ℂ) * I_sq
    have he4 : Complex.exp (4 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
        (Real.exp (-4 * π * y * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 4 * π * (y : ℂ) * (x : ℂ) * I_sq
    rw [hg, he2, he4]; dsimp only [f2]; push_cast; rfl
  have hj1_real : watsonJ1 (I * (y : ℂ)) = ((∫ x in Set.Ioi (0 : ℝ), f1 x : ℝ) : ℂ) := by
    rw [watsonJ1_def, real_integral_cast_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hw : 0 < (π * (I * (y : ℂ)) * (x : ℂ)).im := by
      simp only [mul_im, mul_re, ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
        one_mul, zero_add, add_zero]
      exact mul_pos (mul_pos Real.pi_pos hy) hx
    have hrat := sin_ratio_two_three_eq hw
    rw [show 2 * (π * (I * (y : ℂ)) * (x : ℂ)) = 2 * π * (I * (y : ℂ)) * (x : ℂ) by ring,
      show 3 * (π * (I * (y : ℂ)) * (x : ℂ)) = 3 * π * (I * (y : ℂ)) * (x : ℂ) by ring] at hrat
    rw [hrat]
    have hg : Complex.exp (3 * π * I * (I * (y : ℂ)) * (x : ℂ) ^ 2) =
        (Real.exp (-3 * π * y * x ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 3 * π * (y : ℂ) * (x : ℂ) ^ 2 * I_sq
    have he1 : Complex.exp (I * (π * (I * (y : ℂ)) * (x : ℂ))) =
        (Real.exp (-π * y * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination π * (y : ℂ) * (x : ℂ) * I_sq
    have he2 : Complex.exp (2 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
        (Real.exp (-2 * π * y * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 2 * π * (y : ℂ) * (x : ℂ) * I_sq
    have he4 : Complex.exp (4 * I * (π * (I * (y : ℂ)) * (x : ℂ))) =
        (Real.exp (-4 * π * y * x) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      linear_combination 4 * π * (y : ℂ) * (x : ℂ) * I_sq
    rw [hg, he1, he2, he4]; dsimp only [f1]; push_cast; rfl
  have hreal_eq : (∫ x in Set.Ioi (0 : ℝ), f2 x) = ∫ x in Set.Ioi (0 : ℝ), f1 x := by
    exact_mod_cast hj2_real.symm.trans (hj_eq.trans hj1_real)
  have hbound_f1 : ∀ x : ℝ, 0 < x → f1 x ≤ (2 / 3) * Real.exp (-3 * π * y * x ^ 2) := by
    intro x _
    dsimp only [f1]
    set u := Real.exp (-π * y * x)
    have hu0 : 0 < u := Real.exp_pos _
    rw [show Real.exp (-2 * π * y * x) = u ^ 2 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
      show Real.exp (-4 * π * y * x) = u ^ 4 by
        dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    have hq : u * (1 + u ^ 2) / (1 + u ^ 2 + u ^ 4) ≤ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have : 2 * (1 + u ^ 2 + u ^ 4) - 3 * (u * (1 + u ^ 2)) =
          (u - 1) ^ 2 * (2 * u ^ 2 + u + 2) := by ring
      nlinarith [sq_nonneg (u - 1), show 0 < 2 * u ^ 2 + u + 2 by positivity]
    nlinarith [Real.exp_pos (-3 * π * y * x ^ 2)]
  have hbound_f2_pos : ∀ x : ℝ, 0 < x → 0 < f2 x := fun x _ ↦ by
    dsimp only [f2]
    set v := Real.exp (-2 * π * y * x)
    rw [show Real.exp (-4 * π * y * x) = v ^ 2 by
      dsimp only [v]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (by nlinarith))
  have hbound_f2_le : ∀ x : ℝ, 0 < x → f2 x ≤ (4 / 3) * Real.exp (-3 * π * y * x ^ 2) :=
    fun x _ ↦ by
      dsimp only [f2]
      set v := Real.exp (-2 * π * y * x)
      rw [show Real.exp (-4 * π * y * x) = v ^ 2 by
        dsimp only [v]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      have hden : 0 < 1 - v + v ^ 2 := by nlinarith
      have hq : v / (1 - v + v ^ 2) ≤ 4 / 3 := by
        rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (2 * v - 1)]
      nlinarith [Real.exp_pos (-3 * π * y * x ^ 2)]
  have hbound_f2_near : ∀ x : ℝ, 0 < x → x ≤ 40 →
      (3 / 4) * Real.exp (-3 * π * y * x ^ 2) ≤ f2 x := by
    intro x hx hx40
    dsimp only [f2]
    set v := Real.exp (-2 * π * y * x)
    rw [show Real.exp (-4 * π * y * x) = v ^ 2 by
      dsimp only [v]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    have hv_gt : 2 / 3 ≤ v := by
      dsimp only [v]
      have harg : -(1 / 3 : ℝ) ≤ -2 * π * y * x := by
        dsimp only [y]; nlinarith [Real.pi_lt_four]
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ)), Real.exp_le_exp.mpr harg]
    have hv_le : v ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hpos : 0 < 2 * π * y * x := by positivity
      linarith)
    have hden : 0 < 1 - v + v ^ 2 := by nlinarith
    have hq : 3 / 4 ≤ v / (1 - v + v ^ 2) := by
      rw [le_div_iff₀ hden]
      have : 4 * v - 3 * (1 - v + v ^ 2) = (1 - v) * (3 * v - 2) + (2 * v - 1) := by ring
      nlinarith
    nlinarith [Real.exp_pos (-3 * π * y * x ^ 2)]
  have hf2_int : IntegrableOn f2 (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (4 / 3) * Real.exp (-3 * π * y * x ^ 2)) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_exp_neg_sq (c := 3 * π * y) (by positivity) 0).const_mul
        (4 / 3)).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [pow_zero, one_mul]; ring_nf)
    have hcont : Continuous f2 := by
      refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_)
      set v := Real.exp (-2 * π * y * x)
      rw [show Real.exp (-4 * π * y * x) = v ^ 2 by
        dsimp only [v]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      linarith [sq_nonneg (v - 1 / 2)]
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (hbound_f2_pos x hx)]
    exact hbound_f2_le x hx
  have hf1_int : IntegrableOn f1 (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (2 / 3) * Real.exp (-3 * π * y * x ^ 2)) (Set.Ioi 0) :=
      ((integrableOn_poly_mul_exp_neg_sq (c := 3 * π * y) (by positivity) 0).const_mul
        (2 / 3)).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [pow_zero, one_mul]; ring_nf)
    have hcont : Continuous f1 :=
      Continuous.mul (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by dsimp only [f1]; positivity)]
    exact hbound_f1 x hx
  let d : ℝ → ℝ := fun x ↦ f2 x - f1 x
  have hd_int : IntegrableOn d (Set.Ioi (0 : ℝ)) := hf2_int.sub hf1_int
  have hdiff_zero : (∫ x in Set.Ioi (0 : ℝ), d x) = 0 := by
    dsimp only [d]; rw [MeasureTheory.integral_sub hf2_int hf1_int, hreal_eq, sub_self]
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), d x) =
      (∫ x in Set.Ioc (0 : ℝ) 40, d x) + ∫ x in Set.Ioi (40 : ℝ), d x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 40),
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hd_int.mono_set Set.Ioc_subset_Ioi_self)
        (hd_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hlo : (2 / 3 : ℝ) * Real.exp (-1) ≤ ∫ x in Set.Ioc (0 : ℝ) 40, d x := by
    have hsplit8 : (∫ x in Set.Ioc (0 : ℝ) 40, d x) =
        (∫ x in Set.Ioc (0 : ℝ) 8, d x) + ∫ x in Set.Ioc (8 : ℝ) 40, d x := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 40),
        MeasureTheory.setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le (le_refl 8)) measurableSet_Ioc
          (hd_int.mono_set Set.Ioc_subset_Ioi_self)
          (hd_int.mono_set (fun x hx ↦ lt_trans (by norm_num : (0 : ℝ) < 8) hx.1))]
    have hge0 : 0 ≤ ∫ x in Set.Ioc (8 : ℝ) 40, d x := by
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp only [d]
      linarith [hbound_f2_near x hx0 hx.2, hbound_f1 x hx0, Real.exp_pos (-3 * π * y * x ^ 2)]
    have hge8 : (2 / 3 : ℝ) * Real.exp (-1) ≤ ∫ x in Set.Ioc (0 : ℝ) 8, d x := by
      have hconst : (∫ _ in Set.Ioc (0 : ℝ) 8, ((1 / 12 : ℝ) * Real.exp (-1))) =
          (2 / 3 : ℝ) * Real.exp (-1) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
        ring
      rw [← hconst]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hd_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have harg : -1 ≤ -3 * π * y * x ^ 2 := by
        dsimp only [y]
        have hx2 : x ^ 2 ≤ 64 := by nlinarith [hx.1, hx.2]
        nlinarith [Real.pi_lt_four]
      have hexp : Real.exp (-1) ≤ Real.exp (-3 * π * y * x ^ 2) := Real.exp_le_exp.mpr harg
      dsimp only [d]
      linarith [hbound_f2_near x hx0 (hx.2.trans (by norm_num)), hbound_f1 x hx0]
    linarith
  have hhi : -((2 : ℝ) * Real.exp (-14)) ≤ ∫ x in Set.Ioi (40 : ℝ), d x := by
    have hca : 0 < 3 * π * y * 40 := by positivity
    have hdom_int : IntegrableOn (fun x : ℝ ↦ -(2 / 3 : ℝ) * Real.exp (-(3 * π * y * 40) * x))
        (Set.Ioi (40 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -(3 * π * y * 40)) (by linarith) 40).const_mul _
    have hval : (∫ x in Set.Ioi (40 : ℝ), -(2 / 3 : ℝ) * Real.exp (-(3 * π * y * 40) * x)) =
        -(2 / 3 : ℝ) * (Real.exp (-(3 * π * y * 40) * 40) / (3 * π * y * 40)) := by
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (a := -(3 * π * y * 40)) (by linarith) 40]
      ring
    have hle_int : (∫ x in Set.Ioi (40 : ℝ), -(2 / 3 : ℝ) * Real.exp (-(3 * π * y * 40) * x)) ≤
        ∫ x in Set.Ioi (40 : ℝ), d x := by
      refine MeasureTheory.setIntegral_mono_on hdom_int
        (hd_int.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        measurableSet_Ioi fun x hx ↦ ?_
      have hx40 : 40 < x := hx
      have hx0 : 0 < x := by linarith
      have hc0 : 0 < 3 * π * y := by positivity
      have h40x : 40 * x ≤ x ^ 2 := by nlinarith
      have hexp : Real.exp (-3 * π * y * x ^ 2) ≤ Real.exp (-(3 * π * y * 40) * x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      dsimp only [d]
      linarith [hbound_f2_pos x hx0, hbound_f1 x hx0]
    have hnum_le : (2 / 3 : ℝ) * (Real.exp (-(3 * π * y * 40) * 40) / (3 * π * y * 40)) ≤
        2 * Real.exp (-14) := by
      have harg : -(3 * π * y * 40) * 40 ≤ -14 := by
        dsimp only [y]; nlinarith [Real.pi_gt_three]
      have hden : (1 / 3 : ℝ) ≤ 3 * π * y * 40 := by
        dsimp only [y]; nlinarith [Real.pi_gt_three]
      have hexp : Real.exp (-(3 * π * y * 40) * 40) ≤ Real.exp (-14) := Real.exp_le_exp.mpr harg
      have hdiv : Real.exp (-(3 * π * y * 40) * 40) / (3 * π * y * 40) ≤
          Real.exp (-14) / (1 / 3) :=
        div_le_div₀ (Real.exp_pos _).le hexp (by norm_num) hden
      linarith
    linarith
  have hexp13 : (3 : ℝ) < Real.exp 13 := by linarith [Real.add_one_le_exp (13 : ℝ)]
  have hstrict : 2 * Real.exp (-14) < (2 / 3 : ℝ) * Real.exp (-1) := by
    rw [show Real.exp (-1) = Real.exp (-14) * Real.exp 13 by rw [← Real.exp_add]; congr 1; ring]
    nlinarith [Real.exp_pos (-14 : ℝ)]
  linarith

end Papers.arxiv_2510_21157
