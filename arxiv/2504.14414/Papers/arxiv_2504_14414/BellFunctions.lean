module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14414.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Localized Bell Functions for Semenov's Smoothed Prime Indicator

Formalization of the localized bell profiles from Section 3.3 (`main.tex:665-715`) of Stanislav
Semenov, *A Smooth Analytical Approximation of the Prime Characteristic Function*
(`arXiv:2504.14414v1`), together with `C^∞` regularity of the Gaussian localization series and
positivity/discontinuity analyses for the compactly supported bump and sine-squared profiles. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_14414.bellGaussian`, `Papers.arxiv_2504_14414.bellBump`,
  `Papers.arxiv_2504_14414.bellSinSq`, `Papers.arxiv_2504_14414.bellLocalization`: the
  Gaussian, compactly supported bump, truncated sine-squared, and localized series profiles.
- `Papers.arxiv_2504_14414.bellSinSq_not_continuousAt_half`,
  `Papers.arxiv_2504_14414.bellLocalization_sinSq_eq_zero_at_int`: discontinuity of `bellSinSq`
  at `1 / 2` and vanishing of its localization at integers `n ≥ 2` for `0 < σ ≤ 1`.
- `Papers.arxiv_2504_14414.contDiff_bellLocalization_gaussian`,
  `Papers.arxiv_2504_14414.integral_bellLocalization_gaussian_pos`: `C^∞` smoothness on `ℝ` and
  positivity of the Gaussian localization and its `[2, x]` integral for `σ > 0`.
- `Papers.arxiv_2504_14414.contDiff_bellLocalization_bump`,
  `Papers.arxiv_2504_14414.bellLocalization_bump_zero_at_half`,
  `Papers.arxiv_2504_14414.integral_bellLocalization_bump_pos`: `C^∞` smoothness of the bump
  localization for `σ > 0`, vanishing at `5 / 2` for `0 < σ ≤ 1 / 2`, and positivity of its
  `[2, x]` integral for all `σ > 0` and `x > 2`.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-- The Gaussian bell profile `exp(-x^2)`. -/
@[expose] noncomputable def bellGaussian (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- The compactly supported smooth bump profile. -/
@[expose] noncomputable def bellBump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (-(1 / (1 - x ^ 2))) else 0

/-- The truncated sine-squared bell profile. -/
@[expose] noncomputable def bellSinSq (x : ℝ) : ℝ :=
  if |x| < 1 / 2 then (Real.sin (Real.pi * x)) ^ 2 else 0

/-- Localized bell profile `Φ_σ(m) = ∑_{k=2}^∞ Φ((m - k)/σ)`. -/
noncomputable def bellLocalization (Φ : ℝ → ℝ) (σ m : ℝ) : ℝ :=
  ∑' k : ℕ, Φ ((m - ((k + 2 : ℕ) : ℝ)) / σ)

theorem bellGaussian_eq (x : ℝ) : bellGaussian x = Real.exp (-x ^ 2) := rfl

theorem bellBump_eq (x : ℝ) :
    bellBump x = if |x| < 1 then Real.exp (-(1 / (1 - x ^ 2))) else 0 := rfl

theorem bellSinSq_eq (x : ℝ) :
    bellSinSq x = if |x| < 1 / 2 then (Real.sin (Real.pi * x)) ^ 2 else 0 := rfl

theorem bellLocalization_eq (Φ : ℝ → ℝ) (σ m : ℝ) :
    bellLocalization Φ σ m = ∑' k : ℕ, Φ ((m - ((k + 2 : ℕ) : ℝ)) / σ) := by
  unfold bellLocalization; rfl

/-- `bellGaussian` is `C^∞` on `ℝ`. -/
theorem contDiff_bellGaussian : ContDiff ℝ (⊤ : ℕ∞) bellGaussian := by
  unfold bellGaussian; exact (contDiff_id.pow 2).neg.exp

theorem bellGaussian_pos (x : ℝ) : 0 < bellGaussian x := Real.exp_pos _

theorem bellGaussian_nonneg (x : ℝ) : 0 ≤ bellGaussian x := (bellGaussian_pos x).le

private theorem bellBump_eq_expNegInvGlue (x : ℝ) : bellBump x = expNegInvGlue (1 - x ^ 2) := by
  rw [bellBump_eq]
  by_cases hx : |x| < 1
  · have hsq : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, expNegInvGlue,
      ite_eq_right_iff.mpr fun h ↦ absurd (sub_pos.mpr hsq) (not_lt.mpr h), one_div]
  · have hsq : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [le_of_not_gt hx]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, expNegInvGlue,
      ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonpos.mpr hsq) h]

theorem bellBump_nonneg (x : ℝ) : 0 ≤ bellBump x :=
  bellBump_eq_expNegInvGlue x ▸ expNegInvGlue.nonneg _

/-- `bellBump` is `C^∞` on `ℝ`. -/
theorem contDiff_bellBump : ContDiff ℝ (⊤ : ℕ∞) bellBump :=
  (funext bellBump_eq_expNegInvGlue : bellBump = fun x ↦ expNegInvGlue (1 - x ^ 2)) ▸
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem continuous_bellBump : Continuous bellBump := contDiff_bellBump.continuous

theorem bellBump_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : bellBump x = 0 := by
  rw [bellBump_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

theorem bellSinSq_nonneg (x : ℝ) : 0 ≤ bellSinSq x := by
  rw [bellSinSq_eq]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]

theorem bellSinSq_le_one (x : ℝ) : bellSinSq x ≤ 1 := by
  rw [bellSinSq_eq]; split_ifs
  · rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
  · exact zero_le_one

theorem bellSinSq_zero : bellSinSq 0 = 0 := by
  rw [bellSinSq_eq, ite_eq_left_iff.mpr (by norm_num)]
  simp

theorem bellSinSq_half : bellSinSq (1 / 2) = 0 := by
  rw [bellSinSq_eq, ite_eq_right_iff.mpr (by norm_num)]

/-- The truncated sine-squared profile `bellSinSq` is discontinuous at `1 / 2`. -/
theorem bellSinSq_not_continuousAt_half : ¬ ContinuousAt bellSinSq (1 / 2) := by
  intro hc
  have h1 : Tendsto bellSinSq (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) :=
    bellSinSq_half ▸ hc.continuousWithinAt.tendsto
  have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin
  have heq : bellSinSq =ᶠ[𝓝[<] (1 / 2 : ℝ)] fun x ↦ (Real.sin (Real.pi * x)) ^ 2 := by
    filter_upwards [hmem] with x hx
    rw [bellSinSq_eq,
      ite_eq_left_iff.mpr fun h ↦ absurd (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) h]
  have hcont : Continuous (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have h2 : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ 2) (𝓝[<] (1 / 2 : ℝ)) (𝓝 1) := by
    have hval : (Real.sin (Real.pi * (1 / 2 : ℝ))) ^ 2 = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow]
    have ht : Tendsto (fun x : ℝ ↦ (Real.sin (Real.pi * x)) ^ 2)
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 ((Real.sin (Real.pi * (1 / 2 : ℝ))) ^ 2)) :=
      hcont.continuousWithinAt.tendsto
    rwa [hval] at ht
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique (h2.congr' heq.symm) h1
  norm_num at hne

/-- For `0 < σ ≤ 1`, the sine-squared localization vanishes identically at all integers `n ≥ 2`. -/
theorem bellLocalization_sinSq_eq_zero_at_int {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) : bellLocalization bellSinSq σ (n : ℝ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [bellLocalization_eq]
  have hzero : ∀ k : ℕ, bellSinSq ((((m + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ)) / σ) = 0 := by
    intro k
    rw [show (((m + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ)) = (m : ℝ) - (k : ℝ) by push_cast; ring]
    by_cases hkm : k = m
    · subst hkm; simp [bellSinSq_zero]
    · rw [bellSinSq_eq]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      rw [abs_div, abs_of_pos hσ0, div_lt_iff₀ hσ0] at h
      have habs : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hkm with hkm' | hkm'
        · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm'
          exact (by linarith : (1 : ℝ) ≤ (m : ℝ) - (k : ℝ)).trans (le_abs_self _)
        · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm'
          exact (by linarith : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ)).trans
            ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      linarith
  simp_rw [hzero, tsum_zero]

private theorem bellGaussian_shift_bound {σ R : ℝ} (hσ : 0 < σ) (k : ℕ) {m : ℝ} (hm : |m| ≤ R) :
    ‖bellGaussian ((m - ((k + 2 : ℕ) : ℝ)) / σ)‖ ≤
      Real.exp (1 / 4 + R / σ) * (Real.exp (-σ⁻¹)) ^ k := by
  rw [Real.norm_of_nonneg (bellGaussian_pos _).le, bellGaussian_eq]
  set x : ℝ := (m - ((k + 2 : ℕ) : ℝ)) / σ
  have hx1 : -x ^ 2 ≤ 1 / 4 - |x| := by linarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have hdiff : ((k : ℝ) - R) / σ ≤ |x| := by
    rw [show x = (m - ((k + 2 : ℕ) : ℝ)) / σ from rfl, abs_div, abs_of_pos hσ]
    have hle : (k : ℝ) - R ≤ ((k + 2 : ℕ) : ℝ) - m := by
      have : (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k 2
      linarith [(abs_le.mp hm).2]
    exact div_le_div_of_nonneg_right (hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
      hσ.le
  have hid : 1 / 4 - ((k : ℝ) - R) / σ = 1 / 4 + R / σ + (k : ℝ) * (-σ⁻¹) := by
    field_simp [hσ.ne']; ring
  exact (Real.exp_le_exp.mpr (by linarith : -x ^ 2 ≤ 1 / 4 + R / σ + (k : ℝ) * (-σ⁻¹))).trans_eq
    (by rw [Real.exp_add, Real.exp_nat_mul])

private theorem summable_bellGaussian_bound {σ R : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ Real.exp (1 / 4 + R / σ) * (Real.exp (-σ⁻¹)) ^ k) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hσ)))).mul_left _

/-- The Gaussian localization series converges for every `σ > 0` and `m : ℝ`. -/
theorem summable_bellLocalization_gaussian {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Summable (fun k : ℕ ↦ bellGaussian ((m - ((k + 2 : ℕ) : ℝ)) / σ)) :=
  Summable.of_norm_bounded (summable_bellGaussian_bound (R := |m|) hσ)
    fun k ↦ bellGaussian_shift_bound hσ k le_rfl

/-- `bellLocalization bellGaussian σ` is strictly positive everywhere when `σ > 0`. -/
theorem bellLocalization_gaussian_pos {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    0 < bellLocalization bellGaussian σ m := by
  rw [bellLocalization_eq]
  exact lt_of_lt_of_le (bellGaussian_pos ((m - ((0 + 2 : ℕ) : ℝ)) / σ))
    ((summable_bellLocalization_gaussian hσ m).le_tsum 0 fun _ _ ↦ bellGaussian_nonneg _)

/-- `bellLocalization bellGaussian σ` is everywhere nonnegative. -/
theorem bellLocalization_gaussian_nonneg (σ m : ℝ) : 0 ≤ bellLocalization bellGaussian σ m :=
  tsum_nonneg fun _ ↦ bellGaussian_nonneg _

private theorem iteratedDeriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (a b x : ℝ) :
    iteratedDeriv n (fun t ↦ f (a * t + b)) x = a ^ n * iteratedDeriv n f (a * x + b) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t ↦ f (a * t + b)) =
        fun y ↦ a ^ n * iteratedDeriv n f (a * y + b) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y ↦ a ^ n * iteratedDeriv n f (a * y + b))
        (a ^ n * (deriv (iteratedDeriv n f) (a * x + b) * a)) x := by
      refine HasDerivAt.const_mul (a ^ n) ?_
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (a * x + b) :=
        (ContDiff.differentiable_iteratedDeriv n hf
          (mod_cast (WithTop.coe_lt_top n))).differentiableAt
      convert hdiff.hasDerivAt.comp x ((hasDerivAt_id x).const_mul a |>.add_const b) using 1
      · ext y; simp
      · ring
    rw [hd.deriv]
    ring

private theorem iteratedDeriv_bellGaussian_eq (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ u : ℝ, iteratedDeriv n bellGaussian u = P.eval u * bellGaussian u := by
  induction n with
  | zero => exact ⟨1, fun u ↦ by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative - 2 * Polynomial.X * P, fun u ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n bellGaussian = fun y ↦ P.eval y * bellGaussian y := funext hP
    rw [hfun]
    have hg : HasDerivAt bellGaussian ((-2 * u) * bellGaussian u) u := by
      have h1 : HasDerivAt bellGaussian (Real.exp (-u ^ 2) * -(2 * u ^ (2 - 1) * 1)) u :=
        ((hasDerivAt_id u).pow 2).neg.exp
      convert h1 using 1
      rw [bellGaussian_eq]
      ring
    have hmul := (P.hasDerivAt u).mul hg
    rw [show (fun y ↦ P.eval y * bellGaussian y) = (fun x ↦ P.eval x) * bellGaussian from rfl,
      hmul.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private theorem exists_bound_bellGaussian_iteratedDeriv (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ℝ, |iteratedDeriv n bellGaussian u| ≤ C * Real.exp (-u ^ 2 / 2) := by
  obtain ⟨P, hP⟩ := iteratedDeriv_bellGaussian_eq n
  refine ⟨∑ m ∈ Finset.range (P.natDegree + 1),
      |P.coeff m| * (1 + 2 ^ m * (Nat.factorial m : ℝ)),
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (by positivity), fun u ↦ ?_⟩
  have hexp_split : Real.exp (-u ^ 2) = (Real.exp (u ^ 2 / 2))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [hP u, abs_mul, abs_of_pos (bellGaussian_pos u), bellGaussian_eq, hexp_split]
  have hpow : ∀ m : ℕ,
      |u| ^ m ≤ (1 + 2 ^ m * (Nat.factorial m : ℝ)) * Real.exp (u ^ 2 / 2) := by
    intro m
    rcases le_total |u| 1 with hu | hu
    · calc |u| ^ m ≤ 1 ^ m := pow_le_pow_left₀ (abs_nonneg u) hu m
        _ = 1 := one_pow m
        _ ≤ 1 * Real.exp (u ^ 2 / 2) := by
          rw [one_mul]; exact Real.one_le_exp (by positivity)
        _ ≤ (1 + 2 ^ m * (Nat.factorial m : ℝ)) * Real.exp (u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right
            (by linarith [show (0 : ℝ) ≤ 2 ^ m * (Nat.factorial m : ℝ) by positivity])
            (Real.exp_pos _).le
    · have hfac : (u ^ 2) ^ m ≤ 2 ^ m * (Nat.factorial m : ℝ) * Real.exp (u ^ 2 / 2) := by
        have hle := Real.pow_div_factorial_le_exp (u ^ 2 / 2) (by positivity) m
        rw [div_pow, div_le_iff₀ (by positivity)] at hle
        calc (u ^ 2) ^ m = (u ^ 2) ^ m / 2 ^ m * 2 ^ m := by
              rw [div_mul_cancel₀ _ (by positivity)]
          _ ≤ Real.exp (u ^ 2 / 2) * (Nat.factorial m : ℝ) * 2 ^ m :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = 2 ^ m * (Nat.factorial m : ℝ) * Real.exp (u ^ 2 / 2) := by ring
      calc |u| ^ m ≤ |u| ^ (2 * m) := pow_le_pow_right₀ hu (by omega)
        _ = (u ^ 2) ^ m := by rw [pow_mul, sq_abs]
        _ ≤ (1 + 2 ^ m * (Nat.factorial m : ℝ)) * Real.exp (u ^ 2 / 2) := by
          linarith [Real.exp_pos (u ^ 2 / 2)]
  calc |P.eval u| * ((Real.exp (u ^ 2 / 2))⁻¹ * Real.exp (-u ^ 2 / 2))
      = |∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * u ^ m| *
          ((Real.exp (u ^ 2 / 2))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
        rw [Polynomial.eval_eq_sum_range]
    _ ≤ (∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m| * |u| ^ m) *
          ((Real.exp (u ^ 2 / 2))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_pow])
    _ ≤ (∑ m ∈ Finset.range (P.natDegree + 1),
          |P.coeff m| * ((1 + 2 ^ m * (Nat.factorial m : ℝ)) * Real.exp (u ^ 2 / 2))) *
          ((Real.exp (u ^ 2 / 2))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hpow m) (abs_nonneg _)) (by positivity)
    _ = (∑ m ∈ Finset.range (P.natDegree + 1),
          |P.coeff m| * (1 + 2 ^ m * (Nat.factorial m : ℝ))) *
          Real.exp (-u ^ 2 / 2) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hexp : Real.exp (u ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp

private theorem exp_neg_sq_div_two_shift_bound {σ R : ℝ} (hσ : 0 < σ) (k : ℕ)
    {x : ℝ} (hx : |x| ≤ R) :
    Real.exp (-((x - ((k + 2 : ℕ) : ℝ)) / σ) ^ 2 / 2) ≤
      Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k := by
  set u : ℝ := (x - ((k + 2 : ℕ) : ℝ)) / σ
  have hu1 : -u ^ 2 / 2 ≤ 1 / 2 - |u| := by linarith [sq_nonneg (|u| - 1), sq_abs u]
  have hdiff : ((k : ℝ) - R) / σ ≤ |u| := by
    rw [show u = (x - ((k + 2 : ℕ) : ℝ)) / σ from rfl, abs_div, abs_of_pos hσ]
    have hle : (k : ℝ) - R ≤ ((k + 2 : ℕ) : ℝ) - x := by
      have : (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k 2
      linarith [(abs_le.mp hx).2]
    exact div_le_div_of_nonneg_right (hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
      hσ.le
  have hid : 1 / 2 - ((k : ℝ) - R) / σ = 1 / 2 + R / σ + (k : ℝ) * (-σ⁻¹) := by
    field_simp [hσ.ne']; ring
  exact (Real.exp_le_exp.mpr (by linarith : -u ^ 2 / 2 ≤ 1 / 2 + R / σ + (k : ℝ) * (-σ⁻¹))).trans_eq
    (by rw [Real.exp_add, Real.exp_nat_mul])

/-- `bellLocalization bellGaussian σ` is `C^∞` on `ℝ` for every `σ > 0`. -/
theorem contDiff_bellLocalization_gaussian {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (bellLocalization bellGaussian σ) := by
  rw [contDiff_iff_contDiffAt]
  intro m₀
  let χ : ℝ → ℝ := fun x ↦ Real.smoothTransition (4 - (x - m₀) ^ 2)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))
  let g : ℕ → ℝ → ℝ := fun k x ↦ bellGaussian ((x - ((k + 2 : ℕ) : ℝ)) / σ)
  let f : ℕ → ℝ → ℝ := fun k x ↦ χ x * g k x
  have hg_cd : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k ↦
    contDiff_bellGaussian.comp ((contDiff_id.sub contDiff_const).div_const σ)
  have hf_cd : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f k) := fun k ↦ hχ_cd.mul (hg_cd k)
  have hχ_bd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Metric.closedBall m₀ 2, |iteratedDeriv i χ y| ≤ B :=
    fun i ↦ by
      have hcont : Continuous (fun y ↦ |iteratedDeriv i χ y|) :=
        (ContDiff.continuous_iteratedDeriv i hχ_cd (mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).abs
      obtain ⟨B, hB⟩ := (isCompact_closedBall m₀ 2).bddAbove_image hcont.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun y hy ↦ (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB_nonneg hB_le using hχ_bd
  choose C hC_nonneg hC_le using exists_bound_bellGaussian_iteratedDeriv
  let R : ℝ := |m₀| + 2
  let M : ℕ → ℝ := fun n ↦
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i * (σ⁻¹ ^ (n - i) * C (n - i))
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nonneg i))
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) (hC_nonneg (n - i)))
  let v : ℕ → ℕ → ℝ := fun n k ↦
    M n * (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k)
  have hv_sum : ∀ n : ℕ, (n : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v n) := fun n _ ↦
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hσ)))).mul_left _).mul_left (M n)
  have hf_bd : ∀ (n k : ℕ) (x : ℝ), (n : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ n (f k) x‖ ≤ v n k := by
    intro n k x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    by_cases hx : x ∈ Metric.closedBall m₀ 2
    · have hxR : |x| ≤ R := by
        have hdist : |x - m₀| ≤ 2 := Real.dist_eq x m₀ ▸ Metric.mem_closedBall.mp hx
        have htri : |x| ≤ |x - m₀| + |m₀| := by
          simpa [sub_add_cancel] using abs_add_le (x - m₀) m₀
        linarith
      have hmul : iteratedDeriv n (f k) x = ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i χ x * iteratedDeriv (n - i) (g k) x := by
        have hχ_at : ContDiffAt ℝ n χ x :=
          (hχ_cd.of_le (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt
        have hg_at : ContDiffAt ℝ n (g k) x :=
          ((hg_cd k).of_le (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt
        change iteratedDeriv n (χ * g k) x = _
        simpa [smul_eq_mul] using iteratedDeriv_mul hχ_at hg_at
      rw [hmul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i χ x * iteratedDeriv (n - i) (g k) x| ≤
            ((n.choose i : ℝ) * B i * (σ⁻¹ ^ (n - i) * C (n - i))) *
              (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k) := by
        intro i _
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hgi : |iteratedDeriv (n - i) (g k) x| ≤
            σ⁻¹ ^ (n - i) * C (n - i) * (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k) := by
          have hg_eq : g k = fun t ↦
              bellGaussian (σ⁻¹ * t + (-(((k + 2 : ℕ) : ℝ) / σ))) := by
            ext t; simp only [g]; ring_nf
          rw [hg_eq, iteratedDeriv_comp_affine contDiff_bellGaussian (n - i) σ⁻¹
            (-(((k + 2 : ℕ) : ℝ) / σ)) x]
          rw [show σ⁻¹ * x + -(((k + 2 : ℕ) : ℝ) / σ) =
              (x - ((k + 2 : ℕ) : ℝ)) / σ by ring]
          rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hσ)]
          calc σ⁻¹ ^ (n - i) * |iteratedDeriv (n - i) bellGaussian ((x - ((k + 2 : ℕ) : ℝ)) / σ)|
              ≤ σ⁻¹ ^ (n - i) * (C (n - i) *
                  Real.exp (-((x - ((k + 2 : ℕ) : ℝ)) / σ) ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left (hC_le (n - i) _) (pow_nonneg (inv_nonneg.mpr hσ.le) _)
            _ ≤ σ⁻¹ ^ (n - i) * (C (n - i) *
                  (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (exp_neg_sq_div_two_shift_bound hσ k hxR) (hC_nonneg (n - i)))
                  (pow_nonneg (inv_nonneg.mpr hσ.le) _)
            _ = σ⁻¹ ^ (n - i) * C (n - i) *
                  (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k) := by ring
        calc (n.choose i : ℝ) * |iteratedDeriv i χ x| * |iteratedDeriv (n - i) (g k) x|
            ≤ (n.choose i : ℝ) * B i * (σ⁻¹ ^ (n - i) * C (n - i) *
                (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k)) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (hB_le i x hx) (Nat.cast_nonneg _))
                hgi (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB_nonneg i))
          _ = ((n.choose i : ℝ) * B i * (σ⁻¹ ^ (n - i) * C (n - i))) *
                (Real.exp (1 / 2 + R / σ) * (Real.exp (-σ⁻¹)) ^ k) := by ring
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
    · have hev : f k =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hdist : 2 < |y - m₀| :=
          Real.dist_eq y m₀ ▸ lt_of_not_ge (Metric.mem_closedBall.not.mp hy)
        have hnonpos : 4 - (y - m₀) ^ 2 ≤ 0 := by
          have hsq : 4 < (y - m₀) ^ 2 := by nlinarith [sq_abs (y - m₀)]
          linarith
        simp [f, χ, Real.smoothTransition.zero_of_nonpos hnonpos]
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_zero, abs_zero]
      exact mul_nonneg (hM_nonneg n) (by positivity)
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∑' k : ℕ, f k x) :=
    contDiff_tsum hf_cd hv_sum hf_bd
  refine hsum_cd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds m₀ zero_lt_one] with x hx
  have hdist : |x - m₀| < 1 := Real.dist_eq x m₀ ▸ Metric.mem_ball.mp hx
  have hone : 1 ≤ 4 - (x - m₀) ^ 2 := by
    have hsq : (x - m₀) ^ 2 < 1 := by nlinarith [sq_abs (x - m₀), abs_nonneg (x - m₀)]
    linarith
  have hχ1 : χ x = 1 := Real.smoothTransition.one_of_one_le hone
  rw [bellLocalization_eq]
  refine tsum_congr fun k ↦ ?_
  simp [f, g, hχ1]

/-- `bellLocalization bellGaussian σ` is continuous on `ℝ` for `σ > 0`. -/
theorem continuous_bellLocalization_gaussian {σ : ℝ} (hσ : 0 < σ) :
    Continuous (bellLocalization bellGaussian σ) :=
  (contDiff_bellLocalization_gaussian hσ).continuous

/-- The integral of `bellLocalization bellGaussian σ` over `[2, x]` is strictly positive
for `x > 2`. -/
theorem integral_bellLocalization_gaussian_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 2 < x) :
    0 < ∫ m in (2 : ℝ)..x, bellLocalization bellGaussian σ m :=
  intervalIntegral.integral_pos hx (continuous_bellLocalization_gaussian hσ).continuousOn
    (fun m _ ↦ (bellLocalization_gaussian_pos hσ m).le)
    ⟨2, ⟨le_rfl, hx.le⟩, bellLocalization_gaussian_pos hσ 2⟩

private theorem bellBump_shift_eq_zero_of_ge {σ b m : ℝ} (hσ : 0 < σ) (hm : m ≤ b) {k : ℕ}
    (hk : Nat.ceil (b + σ) + 1 ≤ k) : bellBump ((m - ((k + 2 : ℕ) : ℝ)) / σ) = 0 := by
  refine bellBump_eq_zero_of_one_le ?_
  rw [abs_div, abs_of_pos hσ, one_le_div hσ]
  have h1 : b + σ ≤ (Nat.ceil (b + σ) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (b + σ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h3 : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by norm_cast
  linarith [(le_abs_self (((k + 2 : ℕ) : ℝ) - m)).trans_eq (abs_sub_comm _ _)]

/-- On any bounded interval `[a, b]`, `bellLocalization bellBump σ` reduces to a finite sum. -/
theorem bellLocalization_bump_eq_finset {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    ∃ s : Finset ℕ, ∀ m ∈ Icc a b,
      bellLocalization bellBump σ m = ∑ k ∈ s, bellBump ((m - ((k + 2 : ℕ) : ℝ)) / σ) :=
  ⟨Finset.range (Nat.ceil (b + σ) + 1), fun _ hm ↦ (bellLocalization_eq _ _ _).symm ▸
    tsum_eq_sum fun _ hk ↦ bellBump_shift_eq_zero_of_ge hσ hm.2
      (not_lt.mp (Finset.mem_range.not.mp hk))⟩

/-- The compactly supported bump localization series is summable for `σ > 0`. -/
theorem summable_bellLocalization_bump {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Summable (fun k : ℕ ↦ bellBump ((m - ((k + 2 : ℕ) : ℝ)) / σ)) :=
  summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (m + σ) + 1)) fun _ hk ↦
    bellBump_shift_eq_zero_of_ge hσ le_rfl (not_lt.mp (Finset.mem_range.not.mp hk))

/-- `bellLocalization bellBump σ` is `C^∞` on `ℝ` for `σ > 0`. -/
theorem contDiff_bellLocalization_bump {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ (⊤ : ℕ∞) (bellLocalization bellBump σ) := by
  rw [contDiff_iff_contDiffAt]; intro m₀
  obtain ⟨s, hs⟩ := bellLocalization_bump_eq_finset hσ (m₀ - 1) (m₀ + 1)
  exact (ContDiff.sum fun (_ : ℕ) _ ↦ contDiff_bellBump.comp
      ((contDiff_id.sub contDiff_const).div_const σ)).contDiffAt.congr_of_eventuallyEq
    (mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hs)

/-- `bellLocalization bellBump σ` is everywhere nonnegative. -/
theorem bellLocalization_bump_nonneg (σ m : ℝ) : 0 ≤ bellLocalization bellBump σ m :=
  tsum_nonneg fun _ ↦ bellBump_nonneg _

/-- `bellLocalization bellBump σ` is strictly positive at `m = 2` for every `σ > 0`. -/
theorem bellLocalization_bump_pos_at_two {σ : ℝ} (hσ : 0 < σ) :
    0 < bellLocalization bellBump σ 2 := by
  rw [bellLocalization_eq]
  have h0 : 0 < bellBump ((2 - ((0 + 2 : ℕ) : ℝ)) / σ) := by
    rw [show (2 - ((0 + 2 : ℕ) : ℝ)) / σ = 0 by norm_num, bellBump_eq,
      ite_eq_left_iff.mpr (by norm_num)]
    exact Real.exp_pos _
  exact lt_of_lt_of_le h0
    ((summable_bellLocalization_bump hσ 2).le_tsum 0 fun _ _ ↦ bellBump_nonneg _)

/-- For `σ > 1 / 2`, `bellLocalization bellBump σ` is strictly positive on `[2, ∞)`. -/
theorem bellLocalization_bump_pos_on_Ici_two {σ : ℝ} (hσ : 1 / 2 < σ)
    {m : ℝ} (hm : m ∈ Ici (2 : ℝ)) : 0 < bellLocalization bellBump σ m := by
  have hσ0 : 0 < σ := by linarith
  let k : ℕ := Nat.floor (m - 3 / 2)
  have hk_le : (k : ℝ) ≤ m - 3 / 2 := Nat.floor_le (by have : 2 ≤ m := hm; linarith)
  have hk_lt : m - 3 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk2 : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by norm_cast
  have hdiv_lt : |(m - ((k + 2 : ℕ) : ℝ)) / σ| < 1 := by
    rw [abs_div, abs_of_pos hσ0, div_lt_one hσ0]
    have habs : |m - ((k + 2 : ℕ) : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hterm_pos : 0 < bellBump ((m - ((k + 2 : ℕ) : ℝ)) / σ) := by
    rw [bellBump_eq, ite_eq_left_iff.mpr fun h ↦ absurd hdiv_lt h]; exact Real.exp_pos _
  rw [bellLocalization_eq]
  exact lt_of_lt_of_le hterm_pos
    ((summable_bellLocalization_bump hσ0 m).le_tsum k fun _ _ ↦ bellBump_nonneg _)

/-- For `0 < σ ≤ 1 / 2`, `bellLocalization bellBump σ` vanishes at `m = 5 / 2`. -/
theorem bellLocalization_bump_zero_at_half {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) :
    bellLocalization bellBump σ (5 / 2) = 0 := by
  rw [bellLocalization_eq]
  have hzero : ∀ k : ℕ, bellBump ((5 / 2 - ((k + 2 : ℕ) : ℝ)) / σ) = 0 := by
    intro k
    refine bellBump_eq_zero_of_one_le ?_
    rw [abs_div, abs_of_pos hσ0, one_le_div hσ0]
    rcases k with _ | k
    · norm_num; linarith
    · have hk : (3 : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ k + 1 + 2)
      have habs : (1 / 2 : ℝ) ≤ |5 / 2 - ((k + 1 + 2 : ℕ) : ℝ)| :=
        (by linarith : (1 / 2 : ℝ) ≤ ((k + 1 + 2 : ℕ) : ℝ) - 5 / 2).trans
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      linarith
  simp_rw [hzero, tsum_zero]

/-- The integral of `bellLocalization bellBump σ` over `[2, x]` is strictly positive
for every `σ > 0` and `x > 2`. -/
theorem integral_bellLocalization_bump_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 2 < x) :
    0 < ∫ m in (2 : ℝ)..x, bellLocalization bellBump σ m :=
  intervalIntegral.integral_pos hx (contDiff_bellLocalization_bump hσ).continuous.continuousOn
    (fun m _ ↦ bellLocalization_bump_nonneg σ m)
    ⟨2, ⟨le_rfl, hx.le⟩, bellLocalization_bump_pos_at_two hσ⟩

end

end Papers.arxiv_2504_14414
