module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tillmann Bühler, Daniel Hug, Christoph
   Thäle, "High-dimensional limits arising from hyperbolic Poisson k-plane processes",
   arXiv:2511.20519, https://arxiv.org/abs/2511.20519, DOI: https://doi.org/10.1214/26-ecp794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Estimates for Beta and Gamma Functions and Beta Tails

Formalizes the Gamma, Beta, Stirling, and regularized incomplete Beta bounds from Section 3 of
`arXiv:2511.20519`, proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.beta_antitone_left`,
  `Papers.arxiv_2511_20519.beta_antitone_right`,
  `Papers.arxiv_2511_20519.beta_one_half_one_half`,
  `Papers.arxiv_2511_20519.beta_le_pi`,
  `Papers.arxiv_2511_20519.gamma_div_pi_le_gamma_add_div_gamma`: monotonicity of the Beta
  function, `B(1/2, 1/2) = π`, and the resulting Gamma-ratio bound (`eq:beta_bound_pi`).
* `Papers.arxiv_2511_20519.rpow_one_sub_le_gamma_add_one_div_gamma_add`: Wendel/Gautschi
  inequality (`eq:gautschi`).
* `Papers.arxiv_2511_20519.gamma_mul_sub_one_rpow_le_gamma_add`,
  `Papers.arxiv_2511_20519.gamma_add_le_gamma_mul_add_rpow`,
  `Papers.arxiv_2511_20519.tendsto_gamma_add_div_gamma_mul_rpow`: Gamma-ratio bounds and
  asymptotic equivalence (`lem:gamma_ratio`).
* `Papers.arxiv_2511_20519.stirling_lower_bound`,
  `Papers.arxiv_2511_20519.stirling_upper_bound`,
  `Papers.arxiv_2511_20519.stirling_bounds_of_one_le`: Stirling approximation bridge
  (`eq:Stirlingapp`).
* `Papers.arxiv_2511_20519.regularizedIncompleteBeta_le_of_lt_mean`,
  `Papers.arxiv_2511_20519.le_regularizedIncompleteBeta_of_mean_lt`: Chebyshev tail bounds for
  the regularized incomplete Beta function (`lem:chebyshef`).
* `Papers.arxiv_2511_20519.tendsto_regularizedIncompleteBeta_one_of_tendsto_div_atTop`,
  `Papers.arxiv_2511_20519.tendsto_regularizedIncompleteBeta_one_of_one_lt_liminf`,
  `Papers.arxiv_2511_20519.tendsto_regularizedIncompleteBeta_zero_of_limsup_lt_one`:
  asymptotic 0/1 limits for the regularized incomplete Beta function (`lem:consequences1`).

## Source correspondence

* `main.tex`: Section 3 (`sec:Beta`, L339–432).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Topology

/-! ### Beta monotonicity and the `π` bound -/

/-- The Beta function `B(p, q)` is antitone in its first argument on `(0, ∞)`. -/
theorem beta_antitone_left {p p' q : ℝ} (hp : 0 < p) (hpp' : p ≤ p') (hq : 0 < q) :
    ProbabilityTheory.beta p' q ≤ ProbabilityTheory.beta p q := by
  have hp' : 0 < p' := lt_of_lt_of_le hp hpp'
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow hp' hq,
    ← TauCeti.integral_rpow_mul_one_sub_rpow hp hq,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (p' - 1) * (1 - t) ^ (q - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hp' hq
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
  have hint2 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hp hq
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
  refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun t ht ↦ ?_
  have hpow : t ^ (p' - 1) ≤ t ^ (p - 1) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (sub_le_sub_right hpp' 1)
  have h1t : 0 ≤ (1 - t) ^ (q - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
  exact mul_le_mul_of_nonneg_right hpow h1t

/-- The Beta function `B(p, q)` is antitone in its second argument on `(0, ∞)`. -/
theorem beta_antitone_right {p q q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hqq' : q ≤ q') :
    ProbabilityTheory.beta p q' ≤ ProbabilityTheory.beta p q := by
  rw [ProbabilityTheory.beta_comm p q', ProbabilityTheory.beta_comm p q]
  exact beta_antitone_left hq hqq' hp

/-- Special value `B(1 / 2, 1 / 2) = π`. -/
theorem beta_one_half_one_half :
    ProbabilityTheory.beta (1 / 2 : ℝ) (1 / 2 : ℝ) = Real.pi := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- For `p ≥ 1 / 2` and `q ≥ 1 / 2`, `B(p, q) ≤ π`. -/
theorem beta_le_pi {p q : ℝ} (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) :
    ProbabilityTheory.beta p q ≤ Real.pi := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hqpos : 0 < q := lt_of_lt_of_le hhalf hq
  calc
    ProbabilityTheory.beta p q ≤ ProbabilityTheory.beta (1 / 2) q :=
      beta_antitone_left hhalf hp hqpos
    _ ≤ ProbabilityTheory.beta (1 / 2) (1 / 2) :=
      beta_antitone_right hhalf hhalf hq
    _ = Real.pi := beta_one_half_one_half

/-- For `p ≥ 1 / 2` and `q ≥ 1 / 2`, `Γ(q) / π ≤ Γ(p + q) / Γ(p)`. -/
theorem gamma_div_pi_le_gamma_add_div_gamma {p q : ℝ} (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) :
    Real.Gamma q / Real.pi ≤ Real.Gamma (p + q) / Real.Gamma p := by
  have hppos : 0 < p := by linarith
  have hqpos : 0 < q := by linarith
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hppos
  have hGpq : 0 < Real.Gamma (p + q) := Real.Gamma_pos_of_pos (add_pos hppos hqpos)
  have hbeta : Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) ≤ Real.pi := by
    simpa [ProbabilityTheory.beta] using beta_le_pi hp hq
  have hmul : Real.Gamma q * Real.Gamma p ≤ Real.Gamma (p + q) * Real.pi := by
    have h1 : Real.Gamma p * Real.Gamma q ≤ Real.pi * Real.Gamma (p + q) :=
      (div_le_iff₀ hGpq).mp hbeta
    linarith
  exact (div_le_div_iff₀ Real.pi_pos hGp).mpr hmul

/-! ### Wendel / Gautschi inequality and Gamma ratio asymptotics -/

/-- Wendel's inequality: for all `z ≥ 0` and `t ∈ [0, 1]`, `z ^ (1 - t) ≤ Γ(z + 1) / Γ(z + t)`. -/
theorem rpow_one_sub_le_gamma_add_one_div_gamma_add {z t : ℝ} (hz : 0 ≤ z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    z ^ (1 - t) ≤ Real.Gamma (z + 1) / Real.Gamma (z + t) := by
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · norm_num
    · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
      rw [Real.zero_rpow h1t, zero_add, zero_add, Real.Gamma_one]
      exact div_nonneg zero_le_one (Real.Gamma_nonneg_of_nonneg ht.1)
  · have hGt : 0 < Real.Gamma (z + t) :=
      Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hzpos ht.1)
    have hGz : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hzpos
    have hwendel : Real.Gamma (z + t) / Real.Gamma z ≤ z ^ t :=
      Real.Gamma_add_div_Gamma_le_rpow hzpos ht
    have hdiv_pos : 0 < Real.Gamma (z + t) / Real.Gamma z := div_pos hGt hGz
    have hinv : z / z ^ t ≤ z / (Real.Gamma (z + t) / Real.Gamma z) :=
      div_le_div_of_nonneg_left hzpos.le hdiv_pos hwendel
    have hrhs : z / (Real.Gamma (z + t) / Real.Gamma z) =
        Real.Gamma (z + 1) / Real.Gamma (z + t) := by
      rw [Real.Gamma_add_one hzpos.ne']
      field_simp [hGz.ne', hGt.ne']
    have hlhs : z ^ (1 - t) = z / z ^ t := by
      rw [Real.rpow_sub hzpos 1 t, Real.rpow_one]
    linarith

private lemma gamma_mul_pow_le_gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma x * x ^ n ≤ Real.Gamma (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxn.ne']
    calc
      Real.Gamma x * x ^ (n + 1) = x * (Real.Gamma x * x ^ n) := by ring
      _ ≤ (x + n) * Real.Gamma (x + n) :=
        mul_le_mul (by linarith) ih (mul_nonneg (Real.Gamma_pos_of_pos hx).le (by positivity))
          hxn.le

private lemma gamma_add_nat_le_gamma_mul_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) ≤ Real.Gamma x * (x + n) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : 0 < x + n := by positivity
    have hxnn : 0 ≤ x + n := hxn.le
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxn.ne']
    have hle1 : (x + n) * Real.Gamma (x + n) ≤ (x + n) * (Real.Gamma x * (x + n) ^ n) :=
      mul_le_mul_of_nonneg_left ih hxnn
    have hle2 : (x + n) * (Real.Gamma x * (x + n) ^ n) ≤
        (x + n + 1) * (Real.Gamma x * (x + n + 1) ^ n) := by
      have hpow : (x + n) ^ n ≤ (x + n + 1) ^ n := pow_le_pow_left₀ hxnn (by linarith) n
      have hr : Real.Gamma x * (x + n) ^ n ≤ Real.Gamma x * (x + n + 1) ^ n :=
        mul_le_mul_of_nonneg_left hpow (Real.Gamma_pos_of_pos hx).le
      exact mul_le_mul (by linarith) hr (mul_nonneg (Real.Gamma_pos_of_pos hx).le (by positivity))
        (by linarith)
    calc
      (x + n) * Real.Gamma (x + n) ≤ (x + n + 1) * (Real.Gamma x * (x + n + 1) ^ n) :=
        hle1.trans hle2
      _ = Real.Gamma x * (x + n + 1) ^ (n + 1) := by ring

/-- Lower bound for Gamma ratio: for `p ≥ 1` and `q ≥ 0`, `Γ(p) * (p - 1)^q ≤ Γ(p + q)`. -/
theorem gamma_mul_sub_one_rpow_le_gamma_add {p q : ℝ} (hp : 1 ≤ p) (hq : 0 ≤ q) :
    Real.Gamma p * (p - 1) ^ q ≤ Real.Gamma (p + q) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rcases eq_or_lt_of_le hq with rfl | hq0
    · simp
    · simp [Real.zero_rpow hq0.ne', (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + q)).le]
  · set n : ℕ := Nat.floor q
    set s : ℝ := Int.fract q
    have hs0 : 0 ≤ s := Int.fract_nonneg q
    have hs1 : s < 1 := Int.fract_lt_one q
    have hq_eq : (n : ℝ) + s = q := by
      have h1 : ((n : ℤ) : ℝ) = (⌊q⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hq
      rw [show (n : ℝ) = ((n : ℤ) : ℝ) by norm_cast, h1]
      exact Int.floor_add_fract q
    have hp_pos : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
    have hps_pos : 0 < p + s := by linarith
    have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp_pos
    have hstep1 : Real.Gamma (p + s) * (p + s) ^ n ≤ Real.Gamma (p + q) := by
      have htmp := gamma_mul_pow_le_gamma_add_nat hps_pos n
      rwa [show p + s + n = p + q by linarith] at htmp
    have hstep2 : Real.Gamma p * (p + s - 1) ^ s ≤ Real.Gamma (p + s) := by
      have hwen := rpow_one_sub_le_gamma_add_one_div_gamma_add (z := p + s - 1) (t := 1 - s)
        (by linarith) ⟨by linarith, by linarith⟩
      have h1 : (p + s - 1) ^ s ≤ Real.Gamma (p + s) / Real.Gamma p := by
        simpa [show 1 - (1 - s) = s by ring, show p + s - 1 + 1 = p + s by ring,
          show p + s - 1 + (1 - s) = p by ring] using hwen
      linarith [(le_div_iff₀ hGp).mp h1]
    have hpows : (p - 1) ^ s ≤ (p + s - 1) ^ s :=
      Real.rpow_le_rpow hp1_pos.le (by linarith) hs0
    have hpown : (p - 1) ^ n ≤ (p + s) ^ n :=
      pow_le_pow_left₀ hp1_pos.le (by linarith) n
    have hrpow_split : (p - 1) ^ q = (p - 1) ^ n * (p - 1) ^ s := by
      rw [← hq_eq, Real.rpow_add hp1_pos, Real.rpow_natCast]
    calc
      Real.Gamma p * (p - 1) ^ q = (Real.Gamma p * (p - 1) ^ s) * (p - 1) ^ n := by
        rw [hrpow_split]; ring
      _ ≤ (Real.Gamma p * (p + s - 1) ^ s) * (p + s) ^ n := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpows hGp.le) hpown (by positivity) ?_
        exact mul_nonneg hGp.le (Real.rpow_nonneg (by linarith) _)
      _ ≤ Real.Gamma (p + s) * (p + s) ^ n :=
        mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ ≤ Real.Gamma (p + q) := hstep1

/-- Upper bound for Gamma ratio: for `p > 0` and `q ≥ 0`, `Γ(p + q) ≤ Γ(p) * (p + q)^q`. -/
theorem gamma_add_le_gamma_mul_add_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    Real.Gamma (p + q) ≤ Real.Gamma p * (p + q) ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq0
  · simp
  · set m : ℕ := Nat.ceil q
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hq0
    set n : ℕ := m - 1
    have hm_eq : m = n + 1 := (Nat.sub_add_cancel hm_pos).symm
    have hn_lt : (n : ℝ) < q := by
      rw [← Nat.lt_ceil]
      omega
    have hq_le : q ≤ (n : ℝ) + 1 := by
      have := Nat.le_ceil q
      have hcast : (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm_eq
      linarith
    set s : ℝ := q - n
    have hs0 : 0 < s := sub_pos.mpr hn_lt
    have hs1 : s ≤ 1 := by linarith
    have hps_pos : 0 < p + s := by linarith
    have hpq_pos : 0 < p + q := by linarith
    have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
    have hstep1 : Real.Gamma (p + q) ≤ Real.Gamma (p + s) * (p + q) ^ n := by
      have htmp := gamma_add_nat_le_gamma_mul_pow hps_pos n
      rwa [show p + s + n = p + q by ring] at htmp
    have hstep2 : Real.Gamma (p + s) ≤ Real.Gamma p * p ^ s :=
      by linarith [(div_le_iff₀ hGp).mp (Real.Gamma_add_div_Gamma_le_rpow hp ⟨hs0.le, hs1⟩)]
    have hpows : p ^ s ≤ (p + q) ^ s :=
      Real.rpow_le_rpow hp.le (by linarith) hs0.le
    have hrpow_split : (p + q) ^ q = (p + q) ^ s * (p + q) ^ n := by
      have hq_eq : q = s + n := by ring
      rw [← Real.rpow_natCast (p + q) n, ← Real.rpow_add hpq_pos, ← hq_eq]
    calc
      Real.Gamma (p + q) ≤ Real.Gamma (p + s) * (p + q) ^ n := hstep1
      _ ≤ (Real.Gamma p * p ^ s) * (p + q) ^ n :=
        mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ ≤ (Real.Gamma p * (p + q) ^ s) * (p + q) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpows hGp.le) (by positivity)
      _ = Real.Gamma p * (p + q) ^ q := by rw [hrpow_split]; ring

/-- Asymptotic equivalence `Γ(p + q) / (Γ(p) * p^q) → 1` as `p → ∞` for fixed `q ≥ 0`. -/
theorem tendsto_gamma_add_div_gamma_mul_rpow {q : ℝ} (hq : 0 ≤ q) :
    Filter.Tendsto (fun p : ℝ ↦ Real.Gamma (p + q) / (Real.Gamma p * p ^ q))
      Filter.atTop (𝓝 1) := by
  have h_lower : ∀ᶠ p : ℝ in atTop,
      ((p - 1) / p) ^ q ≤ Real.Gamma (p + q) / (Real.Gamma p * p ^ q) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp0 : 0 < p := by linarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
    have hpq : 0 < p ^ q := Real.rpow_pos_of_pos hp0 q
    rw [Real.div_rpow hp1 hp0.le]
    have hnum := gamma_mul_sub_one_rpow_le_gamma_add hp.le hq
    calc
      (p - 1) ^ q / p ^ q = (Real.Gamma p * (p - 1) ^ q) / (Real.Gamma p * p ^ q) := by
        field_simp [hGp.ne', hpq.ne']
      _ ≤ Real.Gamma (p + q) / (Real.Gamma p * p ^ q) :=
        div_le_div_of_nonneg_right hnum (mul_pos hGp hpq).le
  have h_upper : ∀ᶠ p : ℝ in atTop,
      Real.Gamma (p + q) / (Real.Gamma p * p ^ q) ≤ ((p + q) / p) ^ q := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp0
    have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
    have hpq : 0 < p ^ q := Real.rpow_pos_of_pos hp0 q
    have hpq_nonneg : 0 ≤ p + q := by linarith
    rw [Real.div_rpow hpq_nonneg hp0.le]
    have hnum := gamma_add_le_gamma_mul_add_rpow hp0 hq
    calc
      Real.Gamma (p + q) / (Real.Gamma p * p ^ q)
          ≤ (Real.Gamma p * (p + q) ^ q) / (Real.Gamma p * p ^ q) :=
        div_le_div_of_nonneg_right hnum (mul_pos hGp hpq).le
      _ = (p + q) ^ q / p ^ q := by field_simp [hGp.ne', hpq.ne']
  have hlim_sub : Tendsto (fun p : ℝ ↦ (p - 1) / p) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ ↦ 1 - 1 / p) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with p hp
    field_simp [hp]
  have hlim_add : Tendsto (fun p : ℝ ↦ (p + q) / p) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ ↦ 1 + q / p) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with p hp
    field_simp [hp]
  have h_lpow : Tendsto (fun p : ℝ ↦ ((p - 1) / p) ^ q) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using hlim_sub.rpow_const (Or.inl one_ne_zero)
  have h_upow : Tendsto (fun p : ℝ ↦ ((p + q) / p) ^ q) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using hlim_add.rpow_const (Or.inl one_ne_zero)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lpow h_upow h_lower h_upper

/-! ### Stirling approximation bridge -/

private lemma stirling_expr_eq {z : ℝ} (hz : 0 < z) :
    Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z =
      Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * Real.exp (-z) := by
  have hexp : (Real.exp 1) ^ z = Real.exp z := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rw [Real.sqrt_div (by positivity), Real.div_rpow hz.le (Real.exp_pos 1).le, hexp,
    Real.sqrt_eq_rpow z, Real.rpow_sub hz z (1 / 2), Real.exp_neg]
  ring

/-- Continuous Stirling lower bound in standard normalized form for `z > 0`. -/
theorem stirling_lower_bound {z : ℝ} (hz : 0 < z) :
    Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z ≤ Real.Gamma z := by
  rw [stirling_expr_eq hz]
  exact Real.sqrt_two_pi_mul_rpow_le_Gamma hz

/-- Continuous Stirling upper bound in standard normalized form for `z > 0`. -/
theorem stirling_upper_bound {z : ℝ} (hz : 0 < z) :
    Real.Gamma z ≤
      Real.exp (1 / (12 * z)) * Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z := by
  have hlt := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hz).le
  rw [mul_assoc (Real.exp (1 / (12 * z))), stirling_expr_eq hz]
  linarith [hlt]

/-- Two-sided Stirling approximation for `z ≥ 1`. -/
theorem stirling_bounds_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z ≤ Real.Gamma z ∧
      Real.Gamma z ≤
        Real.exp (1 / (12 * z)) * Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z :=
  have hzpos : 0 < z := by linarith
  ⟨stirling_lower_bound hzpos, stirling_upper_bound hzpos⟩

/-! ### Chebyshev bounds and asymptotic limits for the regularized incomplete Beta function -/

private lemma betaMeasure_variance_div_sq_le {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x ≠ p / (p + q)) :
    variance id (betaMeasure p q) / (x - p / (p + q)) ^ 2 ≤
      1 / (p * (x / (p / (p + q)) - 1) ^ 2) := by
  rw [TauCeti.Probability.variance_id_betaMeasure hp hq]
  have hpq : 0 < p + q := add_pos hp hq
  have hμ : 0 < p / (p + q) := div_pos hp hpq
  have hsub : x / (p / (p + q)) - 1 ≠ 0 := by
    intro hzero
    apply hx
    have : x / (p / (p + q)) = 1 := sub_eq_zero.mp hzero
    exact (div_eq_one_iff_eq hμ.ne').mp this
  have hsq : (x - p / (p + q)) ^ 2 = (p / (p + q)) ^ 2 * (x / (p / (p + q)) - 1) ^ 2 := by
    field_simp [hpq.ne', hp.ne']
  rw [hsq]
  have hident :
      (p * q / ((p + q) ^ 2 * (p + q + 1))) /
          ((p / (p + q)) ^ 2 * (x / (p / (p + q)) - 1) ^ 2) =
        (q / (p + q + 1)) * (1 / (p * (x / (p / (p + q)) - 1) ^ 2)) := by
    field_simp [hp.ne', hpq.ne', hsub]
  rw [hident]
  have hq_le : q / (p + q + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hrhs_nonneg : 0 ≤ 1 / (p * (x / (p / (p + q)) - 1) ^ 2) := by positivity
  simpa using mul_le_mul_of_nonneg_right hq_le hrhs_nonneg

/-- Chebyshev upper bound for `I_x(p, q)` when `x < p / (p + q)`. -/
theorem regularizedIncompleteBeta_le_of_lt_mean {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : x < p / (p + q)) :
    TauCeti.regularizedIncompleteBeta p q x ≤
      1 / (p * (x / (p / (p + q)) - 1) ^ 2) := by
  let P := betaMeasure p q
  have hP : IsProbabilityMeasure P := isProbabilityMeasureBeta hp hq
  have hmem : MemLp id 2 P :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure p q) measurable_id.aestronglyMeasurable 2
  set μ : ℝ := p / (p + q)
  set c : ℝ := μ - x
  have hc : 0 < c := sub_pos.mpr hx
  have hmean : P[id] = μ := by
    simpa only [id_eq] using integral_id_betaMeasure hp hq
  have hsubset : Iic x ⊆ {y : ℝ | c ≤ |y - P[id]|} := by
    intro y hy
    rw [mem_ofPred_eq, hmean]
    have hyx : y ≤ x := hy
    have hle : c ≤ μ - y := by linarith
    exact hle.trans ((le_abs_self (μ - y)).trans_eq (abs_sub_comm μ y))
  have hmeas := (measure_mono hsubset).trans (meas_ge_le_variance_div_sq hmem hc)
  have hreal : P.real (Iic x) ≤ variance id P / c ^ 2 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
    rw [measureReal_def]
    exact htoReal.trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id P) (sq_nonneg c)))
  rw [measureReal_Iic_betaMeasure hp hq x] at hreal
  have hcsq : c ^ 2 = (x - μ) ^ 2 := by ring
  rw [hcsq] at hreal
  exact hreal.trans (betaMeasure_variance_div_sq_le hp hq hx.ne)

/-- Chebyshev lower bound for `I_x(p, q)` when `p / (p + q) < x`. -/
theorem le_regularizedIncompleteBeta_of_mean_lt {p q x : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : p / (p + q) < x) :
    1 - 1 / (p * (x / (p / (p + q)) - 1) ^ 2) ≤
      TauCeti.regularizedIncompleteBeta p q x := by
  let P := betaMeasure p q
  have hP : IsProbabilityMeasure P := isProbabilityMeasureBeta hp hq
  have hmem : MemLp id 2 P :=
    memLp_of_bounded (ae_mem_Icc_betaMeasure p q) measurable_id.aestronglyMeasurable 2
  set μ : ℝ := p / (p + q)
  set c : ℝ := x - μ
  have hc : 0 < c := sub_pos.mpr hx
  have hmean : P[id] = μ := by
    simpa only [id_eq] using integral_id_betaMeasure hp hq
  have hsubset : Ioi x ⊆ {y : ℝ | c ≤ |y - P[id]|} := by
    intro y hy
    rw [mem_ofPred_eq, hmean]
    have hxy : x < y := hy
    have hle : c ≤ y - μ := by linarith
    exact hle.trans (le_abs_self (y - μ))
  have hmeas := (measure_mono hsubset).trans (meas_ge_le_variance_div_sq hmem hc)
  have hreal : P.real (Ioi x) ≤ variance id P / c ^ 2 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
    rw [measureReal_def]
    exact htoReal.trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id P) (sq_nonneg c)))
  rw [measureReal_Ioi_betaMeasure hp hq x] at hreal
  have htail : 1 - TauCeti.regularizedIncompleteBeta p q x ≤
      1 / (p * (x / μ - 1) ^ 2) := hreal.trans (betaMeasure_variance_div_sq_le hp hq hx.ne')
  linarith

private lemma eventually_lt_of_coe_lt_liminf {u : ℕ → ℝ} {a : ℝ}
    (h : (a : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) Filter.atTop) :
    ∃ b : ℝ, a < b ∧ ∀ᶠ n in Filter.atTop, b < u n := by
  have hb : ∀ L : EReal, (a : EReal) < L → ∃ b : ℝ, a < b ∧ (b : EReal) < L := by
    intro L hL
    induction L using EReal.rec with
    | bot => exact False.elim (not_lt_bot hL)
    | top => exact ⟨a + 1, lt_add_one a, EReal.coe_lt_top (a + 1)⟩
    | coe r =>
      have har : a < r := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(a + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨b, hab, hbL⟩ := hb _ h
  refine ⟨b, hab, ?_⟩
  filter_upwards [Filter.eventually_lt_of_lt_liminf hbL] with n hn
  exact EReal.coe_lt_coe_iff.mp hn

private lemma eventually_lt_of_limsup_lt_coe {u : ℕ → ℝ} {a : ℝ}
    (h : Filter.limsup (fun n ↦ (u n : EReal)) Filter.atTop < (a : EReal)) :
    ∃ b : ℝ, b < a ∧ ∀ᶠ n in Filter.atTop, u n < b := by
  have hb : ∀ L : EReal, L < (a : EReal) → ∃ b : ℝ, b < a ∧ L < (b : EReal) := by
    intro L hL
    induction L using EReal.rec with
    | top => exact False.elim (not_top_lt hL)
    | bot => exact ⟨a - 1, sub_one_lt a, EReal.bot_lt_coe (a - 1)⟩
    | coe r =>
      have hra : r < a := EReal.coe_lt_coe_iff.mp hL
      exact ⟨(r + a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨b, hba, hLb⟩ := hb _ h
  refine ⟨b, hba, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hLb] with n hn
  exact EReal.coe_lt_coe_iff.mp hn

/-- If `x_n / μ_n → ∞` and `liminf p_n > 0`, then `I_{x_n}(p_n, q_n) → 1`. -/
theorem tendsto_regularizedIncompleteBeta_one_of_tendsto_div_atTop {p q x : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hx : Filter.Tendsto (fun n ↦ x n / (p n / (p n + q n))) Filter.atTop Filter.atTop)
    (hp_liminf : (0 : EReal) < Filter.liminf (fun n ↦ (p n : EReal)) Filter.atTop) :
    Filter.Tendsto (fun n ↦ TauCeti.regularizedIncompleteBeta (p n) (q n) (x n))
      Filter.atTop (𝓝 1) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := eventually_lt_of_coe_lt_liminf hp_liminf
  have hx2 : ∀ᶠ n in atTop, 2 < x n / (p n / (p n + q n)) := hx.eventually_gt_atTop 2
  have h_lower : ∀ᶠ n in atTop,
      1 - 1 / (c * (x n / (p n / (p n + q n)) - 1) ^ 2) ≤
        TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) := by
    filter_upwards [hc_ev, hx2] with n hcn hxn
    have hμ : 0 < p n / (p n + q n) := div_pos (hp n) (add_pos (hp n) (hq n))
    have hmean_lt : p n / (p n + q n) < x n := (one_lt_div hμ).mp (by linarith)
    have hcheb := le_regularizedIncompleteBeta_of_mean_lt (hp n) (hq n) hmean_lt
    have hsub_pos : 0 < (x n / (p n / (p n + q n)) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hinv : 1 / (p n * (x n / (p n / (p n + q n)) - 1) ^ 2) ≤
        1 / (c * (x n / (p n / (p n + q n)) - 1) ^ 2) :=
      one_div_le_one_div_of_le (mul_pos hc_pos hsub_pos)
        (mul_le_mul_of_nonneg_right hcn.le hsub_pos.le)
    linarith
  have h_upper : ∀ᶠ n in atTop,
      TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) ≤ (1 : ℝ) :=
    Eventually.of_forall fun n ↦ TauCeti.regularizedIncompleteBeta_le_one (p n) (q n) (x n)
  have h_sq_top : Tendsto (fun n ↦ (x n / (p n / (p n + q n)) - 1) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n ↦ x n / (p n / (p n + q n)) - 1) atTop atTop :=
      hx.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have h_den_top : Tendsto (fun n ↦ c * (x n / (p n / (p n + q n)) - 1) ^ 2) atTop atTop :=
    h_sq_top.const_mul_atTop hc_pos
  have h_zero : Tendsto (fun n ↦ 1 / (c * (x n / (p n / (p n + q n)) - 1) ^ 2))
      atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_den_top
  have h_lim : Tendsto (fun n ↦ 1 - 1 / (c * (x n / (p n / (p n + q n)) - 1) ^ 2))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim tendsto_const_nhds h_lower h_upper

/-- If `liminf (x_n / μ_n) > 1` and `p_n → ∞`, then `I_{x_n}(p_n, q_n) → 1`. -/
theorem tendsto_regularizedIncompleteBeta_one_of_one_lt_liminf {p q x : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hx : (1 : EReal) <
      Filter.liminf (fun n ↦ ((x n / (p n / (p n + q n))) : EReal)) Filter.atTop)
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ TauCeti.regularizedIncompleteBeta (p n) (q n) (x n))
      Filter.atTop (𝓝 1) := by
  obtain ⟨b, hb1, hb_ev⟩ := eventually_lt_of_coe_lt_liminf
    (u := fun n ↦ x n / (p n / (p n + q n))) hx
  have hb_sub : 0 < (b - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hb1)
  have h_lower : ∀ᶠ n in atTop,
      1 - 1 / (p n * (b - 1) ^ 2) ≤
        TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) := by
    filter_upwards [hb_ev] with n hbn
    change b < x n / (p n / (p n + q n)) at hbn
    have hμ : 0 < p n / (p n + q n) := div_pos (hp n) (add_pos (hp n) (hq n))
    have hmean_lt : p n / (p n + q n) < x n := (one_lt_div hμ).mp (hb1.trans hbn)
    have hcheb := le_regularizedIncompleteBeta_of_mean_lt (hp n) (hq n) hmean_lt
    have hsq : (b - 1) ^ 2 ≤ (x n / (p n / (p n + q n)) - 1) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hb1.le) (by linarith) 2
    have hinv : 1 / (p n * (x n / (p n / (p n + q n)) - 1) ^ 2) ≤
        1 / (p n * (b - 1) ^ 2) :=
      one_div_le_one_div_of_le (mul_pos (hp n) hb_sub)
        (mul_le_mul_of_nonneg_left hsq (hp n).le)
    linarith
  have h_upper : ∀ᶠ n in atTop,
      TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) ≤ (1 : ℝ) :=
    Eventually.of_forall fun n ↦ TauCeti.regularizedIncompleteBeta_le_one (p n) (q n) (x n)
  have h_den_top : Tendsto (fun n ↦ p n * (b - 1) ^ 2) atTop atTop :=
    hp_top.atTop_mul_const hb_sub
  have h_zero : Tendsto (fun n ↦ 1 / (p n * (b - 1) ^ 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_den_top
  have h_lim : Tendsto (fun n ↦ 1 - 1 / (p n * (b - 1) ^ 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim tendsto_const_nhds h_lower h_upper

/-- If `limsup (x_n / μ_n) < 1` and `p_n → ∞`, then `I_{x_n}(p_n, q_n) → 0`. -/
theorem tendsto_regularizedIncompleteBeta_zero_of_limsup_lt_one {p q x : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hx : Filter.limsup (fun n ↦ ((x n / (p n / (p n + q n))) : EReal)) Filter.atTop <
      (1 : EReal))
    (hp_top : Filter.Tendsto p Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ TauCeti.regularizedIncompleteBeta (p n) (q n) (x n))
      Filter.atTop (𝓝 0) := by
  obtain ⟨b, hb1, hb_ev⟩ := eventually_lt_of_limsup_lt_coe
    (u := fun n ↦ x n / (p n / (p n + q n))) hx
  have hb_sub : 0 < (1 - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hb1)
  have h_lower : ∀ᶠ n in atTop,
      (0 : ℝ) ≤ TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) :=
    Eventually.of_forall fun n ↦ TauCeti.regularizedIncompleteBeta_nonneg (p n) (q n) (x n)
  have h_upper : ∀ᶠ n in atTop,
      TauCeti.regularizedIncompleteBeta (p n) (q n) (x n) ≤ 1 / (p n * (1 - b) ^ 2) := by
    filter_upwards [hb_ev] with n hnb
    change x n / (p n / (p n + q n)) < b at hnb
    have hμ : 0 < p n / (p n + q n) := div_pos (hp n) (add_pos (hp n) (hq n))
    have hlt_mean : x n < p n / (p n + q n) := (div_lt_one hμ).mp (hnb.trans hb1)
    have hcheb := regularizedIncompleteBeta_le_of_lt_mean (hp n) (hq n) hlt_mean
    have hsq : (1 - b) ^ 2 ≤ (x n / (p n / (p n + q n)) - 1) ^ 2 := by
      have h1 : 1 - b ≤ 1 - x n / (p n / (p n + q n)) := by linarith
      have h2 : (1 - b) ^ 2 ≤ (1 - x n / (p n / (p n + q n))) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hb1.le) h1 2
      have h3 : (1 - x n / (p n / (p n + q n))) ^ 2 = (x n / (p n / (p n + q n)) - 1) ^ 2 := by
        ring
      linarith
    have hinv : 1 / (p n * (x n / (p n / (p n + q n)) - 1) ^ 2) ≤
        1 / (p n * (1 - b) ^ 2) :=
      one_div_le_one_div_of_le (mul_pos (hp n) hb_sub)
        (mul_le_mul_of_nonneg_left hsq (hp n).le)
    exact hcheb.trans hinv
  have h_den_top : Tendsto (fun n ↦ p n * (1 - b) ^ 2) atTop atTop :=
    hp_top.atTop_mul_const hb_sub
  have h_lim : Tendsto (fun n ↦ 1 / (p n * (1 - b) ^ 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_den_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lower h_upper

end Papers.arxiv_2511_20519
