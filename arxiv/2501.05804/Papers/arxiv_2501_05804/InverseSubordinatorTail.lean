module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Papers.arxiv_2501_05804.InverseSubordinator

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Distributions.Stable.Smooth

/-!
# Laplace Identities, Scaling, and Tail Decay of `inverseStableDensity`

This module establishes the analytic prerequisites for `Proposition 2.2` (`\label{Prop2.2}`) of
`arXiv:2501.05804v1`:

* **Laplace–Mittag-Leffler identities**: `integral_exp_neg_mul_inverseStableDensity`,
  `integral_exp_neg_mul_inverseStableDensity_time`, `caputoDeriv_mittagLefflerOne_mul_rpow`,
  `caputoDeriv_integral_exp_neg_mul_inverseStableDensity`, and
  `weak_caputo_pde_inverseStableDensity_laplace`.
* **Smoothness, scaling, and heavy-tail density decay**:
  `eqOn_Ioi_of_continuousOn_of_forall_setIntegral_Ioo_eq`, `inverseStableDensity_contDiffOn_Ioi`,
  `stableSubDensity_scale`, and `stableSubDensity_one_decay`
  (`stableSubDensity (2 * β) 1 x ≤ C * x ^ (-1 - β)` for `x ≥ 1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Laplace–Mittag-Leffler identities -/

section LaplaceIdentities

/-- **Laplace–Mittag-Leffler identity for `inverseStableDensity`**: for `0 < β < 1`, `0 < t`, and
`0 ≤ lam`,
`∫ r in Ioi 0, Real.exp (-(lam * r)) * inverseStableDensity β r t =
  Real.mittagLefflerOne β (-lam * t ^ β)`. -/
theorem integral_exp_neg_mul_inverseStableDensity {β t lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hlam : 0 ≤ lam) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t) =
      Real.mittagLefflerOne β (-lam * t ^ β) := by
  let f : ℕ → ℝ → ℝ :=
    fun n r ↦ ((-lam * r) ^ n / (n.factorial : ℝ)) * inverseStableDensity β r t
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (((measurable_const.mul measurable_id).pow_const n).div_const _).mul
      (measurable_inverseStableDensity β t)
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Ioi 0) volume := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [f] using integrableOn_inverseStableDensity hβ0 hβ1 ht
    · have h1 := (integrableOn_rpow_mul_inverseStableDensity hβ0 hβ1 ht
        (Nat.cast_pos.mpr hn)).const_mul ((-lam) ^ n / (n.factorial : ℝ))
      refine IntegrableOn.congr_fun h1 (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp [f]
      rw [mul_pow, Real.rpow_natCast]
      ring
  have hf_integral : ∀ n : ℕ,
      (∫ r in Ioi (0 : ℝ), f n r) = (-lam * t ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [f, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        CharP.cast_eq_zero, mul_zero, zero_add, Real.Gamma_one]
      exact setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht
    · have hrew : (∫ r in Ioi (0 : ℝ), f n r) =
          ((-lam) ^ n / (n.factorial : ℝ)) *
            ∫ r in Ioi (0 : ℝ), r ^ (n : ℝ) * inverseStableDensity β r t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        dsimp [f]
        rw [mul_pow, Real.rpow_natCast]
        ring
      rw [hrew, integral_rpow_mul_inverseStableDensity hβ0 hβ1 ht (Nat.cast_pos.mpr hn),
        inverseStableMomentConst_def]
      have hΓ : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
        simpa using Real.Gamma_nat_eq_factorial n
      rw [hΓ, mul_pow, ← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le,
        mul_comm β (n : ℝ)]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hfac_ne]
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ r in Ioi (0 : ℝ), ‖f n r‖) := by
    have hterm : ∀ n : ℕ, (∫ r in Ioi (0 : ℝ), ‖f n r‖) =
        (lam * t ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1) := by
      intro n
      have hfn : ∀ r ∈ Ioi (0 : ℝ),
          ‖f n r‖ = ((lam * r) ^ n / (n.factorial : ℝ)) * inverseStableDensity β r t := by
        intro r hr
        dsimp [f]
        rw [abs_mul, abs_div, abs_pow, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_nonneg hr.le,
          Nat.abs_cast, abs_of_nonneg (inverseStableDensity_nonneg hβ0 r t)]
      rw [setIntegral_congr_fun measurableSet_Ioi hfn]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, CharP.cast_eq_zero,
          mul_zero, zero_add, Real.Gamma_one]
        exact setIntegral_inverseStableDensity_Ioi hβ0 hβ1 ht
      · have hrew : (∫ r in Ioi (0 : ℝ),
            ((lam * r) ^ n / (n.factorial : ℝ)) * inverseStableDensity β r t) =
            (lam ^ n / (n.factorial : ℝ)) *
              ∫ r in Ioi (0 : ℝ), r ^ (n : ℝ) * inverseStableDensity β r t := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [mul_pow, Real.rpow_natCast]
          ring
        rw [hrew, integral_rpow_mul_inverseStableDensity hβ0 hβ1 ht (Nat.cast_pos.mpr hn),
          inverseStableMomentConst_def]
        have hΓ : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
          simpa using Real.Gamma_nat_eq_factorial n
        rw [hΓ, mul_pow, ← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le, mul_comm β (n : ℝ)]
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfac_ne]
    simp_rw [hterm]
    have hML := Real.hasSum_mittagLeffler hβ0 1 (lam * t ^ β)
    simpa [Real.mittagLefflerOne_def] using hML.summable
  have hpointwise : ∀ r ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ ↦ f n r) (Real.exp (-(lam * r)) * inverseStableDensity β r t) := by
    intro r _
    have hexp :
        HasSum (fun n : ℕ ↦ (-lam * r) ^ n / (n.factorial : ℝ)) (Real.exp (-lam * r)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-lam * r)
    simpa [f, neg_mul] using hexp.mul_right (inverseStableDensity β r t)
  have htsum_eq :
      (∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t) =
        ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, f n r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    exact (hpointwise r hr).tsum_eq.symm
  have hlint_top : (∑' n : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖f n r‖ₑ) ≠ ⊤ := by
    have heq : ∀ n : ℕ, (∫⁻ r in Ioi (0 : ℝ), ‖f n r‖ₑ) =
        ENNReal.ofReal (∫ r in Ioi (0 : ℝ), ‖f n r‖) := by
      intro n
      rw [ofReal_integral_eq_lintegral_ofReal (hf_int n).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun r ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_ne_top
  rw [htsum_eq, integral_tsum (fun n ↦ (hf_int n).aestronglyMeasurable) hlint_top]
  simp_rw [hf_integral]
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_def]
  have hML := Real.hasSum_mittagLeffler hβ0 1 (-lam * t ^ β)
  exact hML.tsum_eq

/-- Time-domain Laplace transform of the spatial Laplace transform of `inverseStableDensity`:
`∫ t in Ioi 0, Real.exp (-s * t) *
  (∫ r in Ioi 0, Real.exp (-(lam * r)) * inverseStableDensity β r t) =
  s ^ (β - 1) / (s ^ β + lam)` for `0 < β < 1`, `0 ≤ lam`, and `lam < s ^ β`. -/
theorem integral_exp_neg_mul_inverseStableDensity_time {β lam s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 ≤ lam) (hs : 0 < s) (hslam : lam < s ^ β) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t)) =
      s ^ (β - 1) / (s ^ β + lam) := by
  have heq : EqOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t))
      (fun t : ℝ ↦ Real.exp (-s * t) * Real.mittagLefflerOne β (-lam * t ^ β)) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [integral_exp_neg_mul_inverseStableDensity hβ0 hβ1 ht hlam]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    Real.integral_exp_neg_mul_mittagLefflerOne hβ0 hs (by simpa [abs_of_nonneg hlam] using hslam)]
  ring_nf

/-- Eigenfunction property of `t ↦ Real.mittagLefflerOne β (w * t ^ β)` under the Caputo
fractional derivative `MeasureTheory.caputoDeriv β 0` for `0 < β < 1` and `t > 0`:
`caputoDeriv β 0 (fun τ ↦ Real.mittagLefflerOne β (w * τ ^ β)) t =
  w * Real.mittagLefflerOne β (w * t ^ β)`. -/
theorem caputoDeriv_mittagLefflerOne_mul_rpow {β w t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) :
    caputoDeriv β 0 (fun τ : ℝ ↦ Real.mittagLefflerOne β (w * τ ^ β)) t =
      w * Real.mittagLefflerOne β (w * t ^ β) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.mittagLefflerOne_zero, caputoDeriv_const]
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  have hderiv_eq : EqOn (deriv (fun τ : ℝ ↦ Real.mittagLefflerOne β (w * τ ^ β)))
      (fun τ : ℝ ↦ w * τ ^ (β - 1) * Real.mittagLeffler β β (w * τ ^ β)) (Ioo 0 t) := by
    intro τ hτ
    exact (Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ0 w hτ.1).deriv
  have hcongr :
      (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ ((1 - β) - 1) / Real.Gamma (1 - β)) •
        deriv (fun s : ℝ ↦ Real.mittagLefflerOne β (w * s ^ β)) τ) =
      ∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) / Real.Gamma (1 - β)) *
        (w * τ ^ (β - 1) * Real.mittagLeffler β β (w * τ ^ β)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [hderiv_eq hτ, smul_eq_mul, show (1 - β) - 1 = -β by ring]
  rw [hcongr]
  have hG1b : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hbeta_int : ∀ n : ℕ,
      (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1)) =
        t ^ (β * (n : ℝ)) *
          (Real.Gamma (β * ((n : ℝ) + 1)) * Real.Gamma (1 - β) /
            Real.Gamma (β * (n : ℝ) + 1)) := by
    intro n
    have hγ : -1 < β * ((n : ℝ) + 1) - 1 := by
      have hpos : 0 < β * ((n : ℝ) + 1) := by positivity
      linarith
    have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) (by linarith : 0 < 1 - β) hγ ht
    rw [riemannLiouvilleIntegral_def] at hrl
    simp only [sub_zero] at hrl
    have hrl' : (1 / Real.Gamma (1 - β)) *
        (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1)) =
        (Real.Gamma (β * ((n : ℝ) + 1) - 1 + 1) /
          Real.Gamma ((1 - β) + (β * ((n : ℝ) + 1) - 1) + 1)) *
          t ^ ((1 - β) + (β * ((n : ℝ) + 1) - 1)) := by
      rw [← hrl, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [smul_eq_mul, show (1 - β) - 1 = -β by ring]
      ring
    have he1 : β * ((n : ℝ) + 1) - 1 + 1 = β * ((n : ℝ) + 1) := by ring
    have he2 : (1 - β) + (β * ((n : ℝ) + 1) - 1) + 1 = β * (n : ℝ) + 1 := by ring
    have he3 : (1 - β) + (β * ((n : ℝ) + 1) - 1) = β * (n : ℝ) := by ring
    rw [he1, he2, he3] at hrl'
    calc (∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1))
        = Real.Gamma (1 - β) * ((1 / Real.Gamma (1 - β)) *
            ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1)) := by
          field_simp [hG1b.ne']
      _ = Real.Gamma (1 - β) *
            ((Real.Gamma (β * ((n : ℝ) + 1)) / Real.Gamma (β * (n : ℝ) + 1)) *
              t ^ (β * (n : ℝ))) := by
          rw [hrl']
      _ = t ^ (β * (n : ℝ)) *
            (Real.Gamma (β * ((n : ℝ) + 1)) * Real.Gamma (1 - β) /
              Real.Gamma (β * (n : ℝ) + 1)) := by
          ring
  let g : ℕ → ℝ → ℝ := fun n τ ↦
    ((t - τ) ^ (-β) / Real.Gamma (1 - β)) *
      (w * ((w ^ n / Real.Gamma (β * (n : ℝ) + β)) * τ ^ (β * ((n : ℝ) + 1) - 1)))
  have hg_integral : ∀ n : ℕ,
      (∫ τ in Ioo (0 : ℝ) t, g n τ) = w * ((w * t ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1)) := by
    intro n
    have hrew : (∫ τ in Ioo (0 : ℝ) t, g n τ) =
        ((w * (w ^ n / Real.Gamma (β * (n : ℝ) + β))) / Real.Gamma (1 - β)) *
          ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by dsimp [g]; ring
    rw [hrew, hbeta_int n]
    have hG_n : Real.Gamma (β * (n : ℝ) + β) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG_eq : β * (n : ℝ) + β = β * ((n : ℝ) + 1) := by ring
    rw [hG_eq, mul_pow, Real.rpow_mul ht.le, Real.rpow_natCast]
    field_simp [hG1b.ne', hG_n]
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Ioo 0 t) volume := by
    intro n
    have hne : (∫ τ in Ioo (0 : ℝ) t, g n τ) ≠ 0 := by
      rw [hg_integral n]
      have hG1 : 0 < Real.Gamma (β * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hpow_ne : (w * t ^ β) ^ n ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero hw (Real.rpow_pos_of_pos ht _).ne')
      exact mul_ne_zero hw (div_ne_zero hpow_ne hG1.ne')
    by_contra hnot
    exact hne (integral_undef hnot)
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ τ in Ioo (0 : ℝ) t, ‖g n τ‖) := by
    have hterm : ∀ n : ℕ, (∫ τ in Ioo (0 : ℝ) t, ‖g n τ‖) =
        |w| * ((|w| * t ^ β) ^ n / Real.Gamma (β * (n : ℝ) + 1)) := by
      intro n
      have hrew : (∫ τ in Ioo (0 : ℝ) t, ‖g n τ‖) =
          ((|w| * (|w| ^ n / Real.Gamma (β * (n : ℝ) + β))) / Real.Gamma (1 - β)) *
            ∫ τ in Ioo (0 : ℝ) t, (t - τ) ^ (-β) * τ ^ (β * ((n : ℝ) + 1) - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hG_n : 0 < Real.Gamma (β * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
        dsimp [g]
        rw [abs_mul, abs_div, abs_of_pos hG1b,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _),
          abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos hG_n,
          abs_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
        ring
      rw [hrew, hbeta_int n]
      have hG_n : Real.Gamma (β * (n : ℝ) + β) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hG_eq : β * (n : ℝ) + β = β * ((n : ℝ) + 1) := by ring
      rw [hG_eq, mul_pow, Real.rpow_mul ht.le, Real.rpow_natCast]
      field_simp [hG1b.ne', hG_n]
    simp_rw [hterm]
    have hML := Real.hasSum_mittagLeffler hβ0 1 (|w| * t ^ β)
    exact hML.summable.mul_left |w|
  have hpointwise : ∀ τ ∈ Ioo (0 : ℝ) t,
      HasSum (fun n : ℕ ↦ g n τ)
        (((t - τ) ^ (-β) / Real.Gamma (1 - β)) *
          (w * τ ^ (β - 1) * Real.mittagLeffler β β (w * τ ^ β))) := by
    intro τ hτ
    have hML := Real.hasSum_mittagLeffler hβ0 β (w * τ ^ β)
    have hscaled := hML.mul_left (((t - τ) ^ (-β) / Real.Gamma (1 - β)) * (w * τ ^ (β - 1)))
    rw [mul_assoc] at hscaled
    refine hscaled.congr_fun fun n ↦ ?_
    dsimp [g]
    rw [mul_pow, ← Real.rpow_natCast (τ ^ β), ← Real.rpow_mul hτ.1.le]
    have hpow : τ ^ (β - 1) * τ ^ (β * (n : ℝ)) = τ ^ (β * ((n : ℝ) + 1) - 1) := by
      rw [← Real.rpow_add hτ.1]
      congr 1; ring
    rw [← hpow]
    ring
  have htsum_eq :
      (∫ τ in Ioo (0 : ℝ) t, ((t - τ) ^ (-β) / Real.Gamma (1 - β)) *
        (w * τ ^ (β - 1) * Real.mittagLeffler β β (w * τ ^ β))) =
      ∫ τ in Ioo (0 : ℝ) t, ∑' n : ℕ, g n τ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    exact (hpointwise τ hτ).tsum_eq.symm
  have hlint_top : (∑' n : ℕ, ∫⁻ τ in Ioo (0 : ℝ) t, ‖g n τ‖ₑ) ≠ ⊤ := by
    have heq : ∀ n : ℕ, (∫⁻ τ in Ioo (0 : ℝ) t, ‖g n τ‖ₑ) =
        ENNReal.ofReal (∫ τ in Ioo (0 : ℝ) t, ‖g n τ‖) := by
      intro n
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int n).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun τ ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_ne_top
  rw [htsum_eq, integral_tsum (fun n ↦ (hg_int n).aestronglyMeasurable) hlint_top]
  simp_rw [hg_integral]
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_def]
  have hML := (Real.hasSum_mittagLeffler hβ0 1 (w * t ^ β)).mul_left w
  exact hML.tsum_eq

/-- Caputo fractional time derivative of the spatial Laplace transform of `inverseStableDensity`
(`Proposition 2.2` time-side evaluation):
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, Real.exp (-(lam * r)) * inverseStableDensity β r τ) t =
  -lam * ∫ r in Ioi 0, Real.exp (-(lam * r)) * inverseStableDensity β r t`. -/
theorem caputoDeriv_integral_exp_neg_mul_inverseStableDensity {β t lam : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (ht : 0 < t) (hlam : 0 ≤ lam) :
    caputoDeriv β 0
        (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r τ) t =
      -lam * ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t := by
  have hcongr : caputoDeriv β 0
      (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r τ) t =
      caputoDeriv β 0 (fun τ : ℝ ↦ Real.mittagLefflerOne β (-lam * τ ^ β)) t := by
    rw [caputoDeriv_def, caputoDeriv_def]
    refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hev :
        (fun s : ℝ ↦
          ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r s) =ᶠ[𝓝 τ]
        (fun s : ℝ ↦ Real.mittagLefflerOne β (-lam * s ^ β)) := by
      filter_upwards [Ioi_mem_nhds hτ.1] with s hs
      exact integral_exp_neg_mul_inverseStableDensity hβ0 hβ1 hs hlam
    rw [hev.deriv_eq]
  rw [hcongr, caputoDeriv_mittagLefflerOne_mul_rpow hβ0 hβ1 ht,
    integral_exp_neg_mul_inverseStableDensity hβ0 hβ1 ht hlam]

/-- **Proposition 2.2** (`\label{Prop2.2}`, weak fractional PDE tested against exponential Laplace
modes `φ(r) = exp (-lam * r)`): for `0 < β < 1`, `0 < t`, and `0 ≤ lam`,
`caputoDeriv β 0 (fun τ ↦ ∫ r in Ioi 0, Real.exp (-(lam * r)) * inverseStableDensity β r τ) t =
  ∫ r in Ioi 0, (-lam * Real.exp (-(lam * r))) * inverseStableDensity β r t`. -/
theorem weak_caputo_pde_inverseStableDensity_laplace {β t lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 < t) (hlam : 0 ≤ lam) :
    caputoDeriv β 0
        (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r τ) t =
      ∫ r in Ioi (0 : ℝ), (-lam * Real.exp (-(lam * r))) * inverseStableDensity β r t := by
  rw [caputoDeriv_integral_exp_neg_mul_inverseStableDensity hβ0 hβ1 ht hlam]
  have hpull :
      (∫ r in Ioi (0 : ℝ), (-lam * Real.exp (-(lam * r))) * inverseStableDensity β r t) =
        -lam * ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) * inverseStableDensity β r t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  exact hpull.symm

end LaplaceIdentities

/-! ### Part 2: Smoothness, scaling, and heavy-tail density decay -/

section SmoothnessAndTailDecay

/-- Two continuous functions on `(0, ∞)` with equal integrals over every bounded open interval
`(a, b) ⊆ (0, ∞)` coincide pointwise on `(0, ∞)`. -/
theorem eqOn_Ioi_of_continuousOn_of_forall_setIntegral_Ioo_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hI : ∀ a b : ℝ, 0 < a → a < b → ∫ r in Ioo a b, f r = ∫ r in Ioo a b, g r) :
    EqOn f g (Ioi 0) := by
  have hpos_contra : ∀ {p q : ℝ → ℝ}, ContinuousOn p (Ioi 0) → ContinuousOn q (Ioi 0) →
      (∀ a b : ℝ, 0 < a → a < b → ∫ r in Ioo a b, p r = ∫ r in Ioo a b, q r) →
      ∀ r ∈ Ioi (0 : ℝ), p r ≤ q r := by
    intro p q hp hq hpq r hr
    by_contra hlt
    rw [not_le] at hlt
    have hpos : ∀ᶠ x in 𝓝[Ioi 0] r, 0 < p x - q x := by
      have hcont : ContinuousWithinAt (fun x ↦ p x - q x) (Ioi 0) r := (hp r hr).sub (hq r hr)
      exact hcont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
    obtain ⟨δ, hδ, hmem⟩ := hpos
    let a : ℝ := max (r / 2) (r - δ / 2)
    let b : ℝ := r + δ / 2
    have ha0 : 0 < a := lt_max_of_lt_left (half_pos hr)
    have har : a ≤ r := max_le (half_le_self hr.le) (by linarith)
    have hab : a < b := by dsimp only [b]; linarith
    have hsub_icc : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha0 hx.1
    have hsub : Ioo a b ⊆ Ioi 0 := fun x hx ↦ lt_trans ha0 hx.1
    have hgt_on : ∀ x ∈ Ioo a b, 0 < p x - q x := by
      intro x hx
      refine hmem ?_ (hsub hx)
      rw [Real.dist_eq, abs_sub_lt_iff]
      have har_lo : r - δ / 2 ≤ a := le_max_right _ _
      dsimp only [b] at hx
      constructor <;> linarith [hx.1, hx.2]
    have hint_pq : IntegrableOn (fun x ↦ p x - q x) (Ioo a b) :=
      ((hp.sub hq).mono hsub_icc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpos_int : 0 < ∫ x in Ioo a b, (p x - q x) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hgt_on x hx).le) hint_pq]
      have hsupp : Ioo a b ⊆ Function.support (fun x ↦ p x - q x) ∩ Ioo a b :=
        fun x hx ↦ ⟨(hgt_on x hx).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsupp)
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    have hint_p : IntegrableOn p (Ioo a b) :=
      (hp.mono hsub_icc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_q : IntegrableOn q (Ioo a b) :=
      (hq.mono hsub_icc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hzero : ∫ x in Ioo a b, (p x - q x) = 0 := by
      rw [integral_sub hint_p hint_q, hpq a b ha0 hab, sub_self]
    linarith
  intro r hr
  exact le_antisymm (hpos_contra hf hg hI r hr)
    (hpos_contra hg hf (fun a b ha hab ↦ (hI a b ha hab).symm) r hr)

/-- Smoothness of `r ↦ inverseStableDensity β r t` on `(0, ∞)` for `t > 0`. -/
theorem inverseStableDensity_contDiffOn_Ioi {β t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun r : ℝ ↦ inverseStableDensity β r t) (Ioi 0) := by
  have hbase : ContDiff ℝ (∞ : ℕ∞ω) (fun u : ℝ ↦ stableSubDensity (2 * β) 1 u) := by
    have heq : (fun u : ℝ ↦ stableSubDensity (2 * β) 1 u) =
        TauCeti.Probability.stablePDFReal (2 * β / 2) 1
          (stableSubScale (2 * β) 1) (stableSubLoc (2 * β) 1) := by
      ext u
      simp [stableSubDensity_def]
    rw [heq]
    exact TauCeti.Probability.contDiff_stablePDFReal _ _ _ _
  have h1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun r : ℝ ↦ (t / β) * r ^ (-1 - 1 / β)) (Ioi 0) :=
    contDiffOn_const.mul
      (contDiffOn_id.rpow_const_of_ne (p := -1 - 1 / β) fun r hr ↦ ne_of_gt hr)
  have h2 : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun r : ℝ ↦ stableSubDensity (2 * β) 1 (t * r ^ (-1 / β))) (Ioi 0) :=
    hbase.comp_contDiffOn (contDiffOn_const.mul
      (contDiffOn_id.rpow_const_of_ne (p := -1 / β) fun r hr ↦ ne_of_gt hr))
  have heq : EqOn
      (fun r : ℝ ↦ (t / β) * r ^ (-1 - 1 / β) * stableSubDensity (2 * β) 1 (t * r ^ (-1 / β)))
      (fun r : ℝ ↦ inverseStableDensity β r t) (Ioi 0) := by
    intro r hr
    exact (inverseStableDensity_of_pos hr ht).symm
  exact (h1.mul h2).congr heq.symm

/-- Exact spatial scaling of the stable subordinator density: for `0 < α < 2`, `0 < r`, and
`w : ℝ`, `stableSubDensity α r w = r ^ (-(2 / α)) * stableSubDensity α 1 (w * r ^ (-(2 / α)))`. -/
theorem stableSubDensity_scale {α r : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hr : 0 < r) (w : ℝ) :
    stableSubDensity α r w =
      r ^ (-(2 / α)) * stableSubDensity α 1 (w * r ^ (-(2 / α))) := by
  rcases le_or_gt w 0 with hw | hw
  · have hwn : w * r ^ (-(2 / α)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hw (Real.rpow_nonneg hr.le _)
    rw [stableSubDensity_of_nonpos_right hα0 hα2 r hw,
      stableSubDensity_of_nonpos_right hα0 hα2 1 hwn, mul_zero]
  · let c : ℝ := r ^ (2 / α)
    have hc : 0 < c := Real.rpow_pos_of_pos hr _
    have hcinv : c⁻¹ = r ^ (-(2 / α)) := (Real.rpow_neg hr.le _).symm
    have hI : ∀ a b : ℝ, 0 < a → a < b →
        ∫ x in Ioo a b, stableSubDensity α r x =
          ∫ x in Ioo a b, r ^ (-(2 / α)) * stableSubDensity α 1 (x * r ^ (-(2 / α))) := by
      intro a b ha0 hab
      have hmeas_lhs : (stableSubMeasure α r).real (Ioo a b) =
          ∫ x in Ioo a b, stableSubDensity α r x := by
        rw [measureReal_def, stableSubMeasure_eq_withDensity hα0 hα2 hr,
          withDensity_apply _ measurableSet_Ioo]
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x ↦ stableSubDensity_nonneg α r x)
          (measurable_stableSubDensity α r).aestronglyMeasurable]
      have hmeas_rhs : (stableSubMeasure α r).real (Ioo a b) =
          ∫ x in Ioo a b, r ^ (-(2 / α)) * stableSubDensity α 1 (x * r ^ (-(2 / α))) := by
        rw [← stableSubMeasure_map_scale hα0 hα2 hr,
          map_measureReal_apply (continuous_const_mul c).measurable measurableSet_Ioo]
        have hpre : (fun s : ℝ ↦ c * s) ⁻¹' Ioo a b = Ioo (a * c⁻¹) (b * c⁻¹) := by
          ext s
          simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨by linarith [mul_lt_mul_of_pos_right h1 (inv_pos.mpr hc),
                show (c * s) * c⁻¹ = s by field_simp [hc.ne']],
              by linarith [mul_lt_mul_of_pos_right h2 (inv_pos.mpr hc),
                show (c * s) * c⁻¹ = s by field_simp [hc.ne']]⟩
          · exact ⟨by linarith [mul_lt_mul_of_pos_left h1 hc,
                show c * (a * c⁻¹) = a by field_simp [hc.ne']],
              by linarith [mul_lt_mul_of_pos_left h2 hc,
                show c * (b * c⁻¹) = b by field_simp [hc.ne']]⟩
        rw [hpre, measureReal_def, stableSubMeasure_eq_withDensity hα0 hα2 one_pos,
          withDensity_apply _ measurableSet_Ioo,
          ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x ↦ stableSubDensity_nonneg α 1 x)
            (measurable_stableSubDensity α 1).aestronglyMeasurable,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
            (mul_le_mul_of_nonneg_right hab.le (inv_nonneg.mpr hc.le))]
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun x : ℝ ↦ stableSubDensity α 1 x) (a := a) (b := b) (c := c⁻¹) (inv_ne_zero hc.ne')
        rw [smul_eq_mul, inv_inv] at hcomp
        have heq_sub : ∫ x in a * c⁻¹..b * c⁻¹, stableSubDensity α 1 x =
            c⁻¹ * ∫ x in a..b, stableSubDensity α 1 (x * c⁻¹) := by
          rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        rw [heq_sub, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [hcinv]
      linarith
    have hf : ContinuousOn (stableSubDensity α r) (Ioi 0) :=
      (continuous_stableSubDensity α r).continuousOn
    have hg : ContinuousOn
        (fun x : ℝ ↦ r ^ (-(2 / α)) * stableSubDensity α 1 (x * r ^ (-(2 / α)))) (Ioi 0) :=
      (continuous_const.mul ((continuous_stableSubDensity α 1).comp
        (continuous_id.mul continuous_const))).continuousOn
    exact eqOn_Ioi_of_continuousOn_of_forall_setIntegral_Ioo_eq hf hg hI hw

private theorem integrableOn_rpow_mul_exp_neg_mul_rpow {β s c : ℝ} (hβ : 0 < β)
    (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-c * t ^ β)) (Ioi 0) volume := by
  let k : ℝ := c ^ (1 / β)
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u ^ β)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_rpow hs hβ
  have hscaled : Integrable
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ u ^ s * Real.exp (-u ^ β)) (k * t))
      volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hbase).comp_mul_left' hk.ne'
  have h_ind : IntegrableOn (fun t : ℝ ↦ (k * t) ^ s * Real.exp (-(k * t) ^ β)) (Ioi 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hscaled.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht, mul_pos hk ht]
    · have hkt : ¬ 0 < k * t := fun h ↦ ht ((mul_pos_iff_of_pos_left hk).mp h)
      simp [ht, hkt]
  refine IntegrableOn.congr_fun (h_ind.const_mul (k ^ s)⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  have hpow_k : k ^ β = c := by
    dsimp [k]
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hks : k ^ s ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  rw [Real.mul_rpow hk.le (mem_Ioi.mp ht).le, Real.mul_rpow hk.le (mem_Ioi.mp ht).le, hpow_k]
  field_simp [hks]

/-- Heavy-tail polynomial decay of the unit-time `β`-stable subordinator density: for `0 < β < 1`,
there exists `C > 0` such that `stableSubDensity (2 * β) 1 x ≤ C * x ^ (-1 - β)` for all
`x ≥ 1`. -/
theorem stableSubDensity_one_decay {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → stableSubDensity (2 * β) 1 x ≤ C * x ^ (-1 - β) := by
  let s : ℝ≥0 := stableSubScale (2 * β) 1
  let m : ℝ := stableSubLoc (2 * β) 1
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (stableSubScale_pos (by linarith) (by linarith)
    one_pos)
  have hc0 : 0 < (s : ℝ) ^ β := Real.rpow_pos_of_pos hs_pos _
  let c₀ : ℝ := (s : ℝ) ^ β
  let A : ℂ := ((-c₀ : ℝ) : ℂ) + ((c₀ * Real.tan (Real.pi * β / 2) : ℝ) : ℂ) * Complex.I
  have hA_re : A.re = -c₀ := by
    change ((-c₀ : ℝ) + ((c₀ * Real.tan (Real.pi * β / 2) : ℝ) : ℂ) * Complex.I).re = -c₀
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hA_neg : A.re < 0 := by rw [hA_re]; linarith
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (((t ^ β : ℝ) : ℂ) * A)
  let φ' : ℝ → ℂ := fun t ↦ (β : ℂ) * A * (((t ^ (β - 1) : ℝ) : ℂ) * φ t)
  let φ'' : ℝ → ℂ := fun t ↦ (β : ℂ) * A *
    ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ) * φ t + ((t ^ (β - 1) : ℝ) : ℂ) * φ' t)
  have hφ_norm : ∀ {t : ℝ}, 0 ≤ t → ‖φ t‖ = Real.exp (-c₀ * t ^ β) := by
    intro t _
    dsimp [φ]
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hA_re]
    congr 1; ring
  have hφ_norm_le_one : ∀ {t : ℝ}, 0 ≤ t → ‖φ t‖ ≤ 1 := by
    intro t ht
    rw [hφ_norm ht, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0.le) (Real.rpow_nonneg ht _)
  have hφ'_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt φ (φ' t) t := by
    intro t ht
    have hr : HasDerivAt (fun r : ℝ ↦ (r ^ β : ℝ)) (β * t ^ (β - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hc : HasDerivAt (fun r : ℝ ↦ ((r ^ β : ℝ) : ℂ) * A)
        (((β * t ^ (β - 1) : ℝ) : ℂ) * A) t :=
      hr.ofReal_comp.mul_const A
    refine hc.cexp.congr_deriv ?_
    dsimp [φ', φ]
    push_cast
    ring
  have hφ''_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have hr1 : HasDerivAt (fun r : ℝ ↦ (r ^ (β - 1) : ℝ)) ((β - 1) * t ^ (β - 2)) t := by
      have h := Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl ht.ne')
      simpa only [show (β - 1) - 1 = β - 2 by ring] using h
    have hc1 : HasDerivAt (fun r : ℝ ↦ ((r ^ (β - 1) : ℝ) : ℂ))
        ((((β - 1) * t ^ (β - 2) : ℝ) : ℂ)) t := hr1.ofReal_comp
    have hprod := hc1.mul (hφ'_deriv ht)
    refine (hprod.const_mul ((β : ℂ) * A)).congr_deriv ?_
    dsimp [φ'', φ']
  have hφ'_norm : ∀ {t : ℝ}, 0 < t → ‖φ' t‖ ≤ (β * ‖A‖) * t ^ (β - 1) * ‖φ t‖ := by
    intro t ht
    dsimp [φ']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hβ0, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact le_of_eq (by ring)
  have hφ''_norm : ∀ {t : ℝ}, 0 < t →
      ‖φ'' t‖ ≤ (β * (1 - β) * ‖A‖) * t ^ (β - 2) + (β ^ 2 * ‖A‖ ^ 2) * t ^ (2 * β - 2) *
        Real.exp (-c₀ * t ^ β) := by
    intro t ht
    have hpow2 : ‖φ t‖ ≤ 1 := hφ_norm_le_one ht.le
    have hsub_abs : |β - 1| = 1 - β := (abs_of_neg (sub_neg.mpr hβ1)).trans (by ring)
    dsimp [φ'']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
    have h1 : ‖((((β - 1) * t ^ (β - 2) : ℝ) : ℂ) * φ t)‖ ≤ (1 - β) * t ^ (β - 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsub_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      exact mul_le_of_le_one_right (by positivity) hpow2
    have h2 : ‖((t ^ (β - 1) : ℝ) : ℂ) * φ' t‖ ≤
        (β * ‖A‖) * t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      have hφ't := hφ'_norm ht
      rw [hφ_norm ht.le] at hφ't
      calc
        t ^ (β - 1) * ‖φ' t‖ ≤ t ^ (β - 1) * (β * ‖A‖ * t ^ (β - 1) * Real.exp (-c₀ * t ^ β)) :=
          mul_le_mul_of_nonneg_left hφ't (Real.rpow_nonneg ht.le _)
        _ = β * ‖A‖ * (t ^ (β - 1) * t ^ (β - 1)) * Real.exp (-c₀ * t ^ β) := by ring
        _ = β * ‖A‖ * t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) := by
          rw [← Real.rpow_add ht, show (β - 1) + (β - 1) = 2 * β - 2 by ring]
    have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hβ0.le (norm_nonneg A))
    refine hmul.trans_eq ?_
    ring
  have hchar_eq : ∀ t : ℝ, 0 < t →
      Complex.exp (((m * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent β 1 ((s : ℝ) * t)) = φ t := by
    intro t ht
    have hlin := TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      hβ1.ne hβ0.ne' 1 s m t
    have hs1 : TauCeti.Probability.stableS1Location β 1 s m = 0 := by
      have h := stableS1Location_stableSub (α := 2 * β) (by linarith) 1
      have hhalf : (2 * β) / 2 = β := by ring
      simpa only [hhalf, s, m] using h
    rw [hlin, hs1, zero_mul, zero_add, Real.sign_of_pos ht, one_mul,
      abs_of_pos (mul_pos hs_pos ht), Real.mul_rpow hs_pos.le ht.le]
    dsimp [φ, A, c₀]
    congr 1
    push_cast
    ring
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-c₀ * t ^ β)) (Ioi 0) volume := by
    simpa [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hβ0 (by norm_num : (-1 : ℝ) < 0) hc0
  have hpow_exp_int :
      IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * Real.exp (-c₀ * t ^ β)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hβ0 (by linarith : -1 < β - 1) hc0
  have hexp_tend0 : Tendsto (fun t : ℝ ↦ Real.exp (-c₀ * t ^ β)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun t : ℝ ↦ (-c₀) * t ^ β) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_rpow_atTop hβ0)
    simpa using hneg
  let C_tail : ℝ := (2 * Real.pi)⁻¹ * 2 * (‖A‖ + β * ‖A‖ + (β * (1 - β) * ‖A‖) / (1 - β) +
    (β ^ 2 * ‖A‖ ^ 2) / (1 - β) + (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β))
  have hC_pos : 0 < C_tail := by
    have hnormA : 0 < ‖A‖ := norm_pos_iff.mpr fun hA0 ↦ by
      have := congrArg Complex.re hA0
      rw [hA_re, Complex.zero_re] at this
      linarith
    have hint_pos : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
    have hpi : 0 < (2 * Real.pi)⁻¹ * 2 := by positivity
    have hinner : 0 < ‖A‖ + β * ‖A‖ + (β * (1 - β) * ‖A‖) / (1 - β) +
        (β ^ 2 * ‖A‖ ^ 2) / (1 - β) +
        (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) := by
      have h1 : 0 ≤ β * ‖A‖ := by positivity
      have h2 : 0 ≤ (β * (1 - β) * ‖A‖) / (1 - β) := div_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ (β ^ 2 * ‖A‖ ^ 2) / (1 - β) := div_nonneg (by positivity) (by linarith)
      have h4 : 0 ≤ (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) :=
        mul_nonneg (by positivity) hint_pos
      linarith
    exact mul_pos hpi hinner
  refine ⟨C_tail, hC_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpdf_def : stableSubDensity (2 * β) 1 x =
      TauCeti.Probability.stablePDFReal β 1 s m x := by
    simp [stableSubDensity_def, s, m, show (2 * β) / 2 = β by ring]
  rw [hpdf_def, TauCeti.Probability.stablePDFReal_eq ⟨hβ0, by linarith⟩ (by norm_num) s m x]
  let G : ℝ → ℂ := fun t ↦
    Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((m * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent β 1 ((s : ℝ) * t))
  have hG_int : Integrable G volume := by
    have hchar_fun := TauCeti.Probability.integrable_charFun_stableMeasure β 1 hs_pos m
    have heq_f : ∀ t : ℝ,
        Complex.exp (((m * t : ℝ) : ℂ) * Complex.I +
          TauCeti.Probability.stableCharacteristicExponent β 1 ((s : ℝ) * t)) =
          charFun (TauCeti.Probability.stableMeasure β 1 s m) t := fun t ↦
      (TauCeti.Probability.charFun_stableMeasure ⟨hβ0, by linarith⟩ (by norm_num) s m t).symm
    have hG_eq : G = fun t ↦ Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) *
        charFun (TauCeti.Probability.stableMeasure β 1 s m) t := by
      ext t; dsimp [G]; rw [heq_f t]
    have hmeas : AEStronglyMeasurable G volume := by
      rw [hG_eq]
      have hc1 : Continuous (fun t : ℝ ↦ Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact hc1.aestronglyMeasurable.mul hchar_fun.aestronglyMeasurable
    refine hchar_fun.norm.mono' hmeas (ae_of_all _ fun t ↦ ?_)
    rw [hG_eq, norm_mul, show (-((t * x : ℝ) : ℂ) * Complex.I) =
        ((-(t * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hG_conj : ∀ t : ℝ, (G (-t)).re = (G t).re := by
    intro t
    have heq : G (-t) = starRingEnd ℂ (G t) := by
      dsimp [G]
      rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      congr 1
      · congr 1
        simp [Complex.conj_I]
      · congr 1
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          show ((s : ℝ) * -t : ℝ) = -((s : ℝ) * t) by ring,
          TauCeti.Probability.stableCharacteristicExponent_neg]
        push_cast
        ring
    rw [heq, Complex.conj_re]
  have hsplit_int : (∫ t : ℝ, G t).re = 2 * ∫ t in Ioi (0 : ℝ), (G t).re := by
    have hre_main : (∫ t : ℝ, G t).re = ∫ t : ℝ, (G t).re := by
      simpa using (integral_re hG_int).symm
    rw [hre_main]
    have hG_re_int : Integrable (fun t : ℝ ↦ (G t).re) volume :=
      Complex.reCLM.integrable_comp hG_int
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Iic 0) := by
      rw [Set.disjoint_left]
      intro t ht
      exact not_le.mpr (mem_Ioi.mp ht)
    have h1 : (∫ t in Ioi (0 : ℝ), (G t).re) + ∫ t in Iic (0 : ℝ), (G t).re =
        ∫ t : ℝ, (G t).re := by
      rw [← setIntegral_union hdisj measurableSet_Iic hG_re_int.integrableOn
        hG_re_int.integrableOn, Ioi_union_Iic, setIntegral_univ]
    have hneg : ∫ t in Iic (0 : ℝ), (G t).re = ∫ t in Ioi (0 : ℝ), (G t).re := by
      have hsub : (fun t : ℝ ↦ (G t).re) = fun t : ℝ ↦ (G (-(-t))).re := by ext t; simp
      conv_lhs => rw [hsub]
      have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ ↦ (G (-t)).re)
      rw [neg_zero] at hcomp
      rw [hcomp]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hG_conj t
    linarith [h1, hneg]
  have hG_eq_φ : EqOn G (fun t : ℝ ↦ Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * φ t)
      (Ioi 0) := fun t ht ↦ by dsimp [G]; rw [hchar_eq t ht]
  let E₁ : ℝ → ℂ := fun t ↦ (Complex.I / (x : ℂ)) * Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I)
  have hE₁_deriv : ∀ t : ℝ, HasDerivAt E₁ (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I)) t := by
    intro t
    have harg : HasDerivAt (fun r : ℝ ↦ -((r * x : ℝ) : ℂ) * Complex.I)
        ((-(x : ℂ)) * Complex.I) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -(r * x)) (-x) t :=
        ((hasDerivAt_id' t).mul_const x).neg.congr_deriv (by ring)
      have h2 := h1.ofReal_comp.mul_const Complex.I
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · push_cast; ring
      · simp
    refine (harg.cexp.const_mul (Complex.I / (x : ℂ))).congr_deriv ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    calc
      (Complex.I / (x : ℂ)) * (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) *
          (-(x : ℂ) * Complex.I)) =
          (-(Complex.I * Complex.I) * ((x : ℂ) / (x : ℂ))) *
            Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) := by ring
      _ = Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.I_mul_I, neg_neg, div_self hxC, one_mul, one_mul]
  have hE₁_norm : ∀ t : ℝ, ‖E₁ t‖ = x⁻¹ := by
    intro t
    dsimp [E₁]
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
      one_div, show -((t * x : ℝ) : ℂ) * Complex.I = ((-(t * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcont_prod1 : ContinuousWithinAt (fun t : ℝ ↦ E₁ t * φ t) (Ici 0) 0 := by
    have hcE : Continuous (fun t : ℝ ↦ E₁ t) := by dsimp [E₁]; fun_prop
    have hcφ : ContinuousWithinAt φ (Ici 0) 0 := by
      dsimp [φ]
      refine ContinuousAt.continuousWithinAt ?_
      exact Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          (continuous_id.rpow_const fun _ ↦ Or.inr hβ0.le).continuousAt).mul_const A)
    exact hcE.continuousWithinAt.mul hcφ
  have hderiv_prod1 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ E₁ r * φ r)
        (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * φ t + E₁ t * φ' t) t :=
    fun t ht ↦ (hE₁_deriv t).mul (hφ'_deriv ht)
  have hint_term1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * φ t) (Ioi 0) volume := by
    refine hexp_int.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hcE : Continuous (fun r : ℝ ↦ Complex.exp (-((r * x : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      exact (hcE.continuousAt.mul (hφ'_deriv ht).continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, show -((t * x : ℝ) : ℂ) * Complex.I = ((-(t * x) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, hφ_norm (mem_Ioi.mp ht).le]
  have hint_term2 : IntegrableOn (fun t : ℝ ↦ E₁ t * φ' t) (Ioi 0) volume := by
    refine (hpow_exp_int.const_mul (x⁻¹ * (β * ‖A‖))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hcE : Continuous (fun r : ℝ ↦ E₁ r) := by dsimp [E₁]; fun_prop
      exact (hcE.continuousAt.mul (hφ''_deriv ht).continuousAt).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [norm_mul, hE₁_norm t]
      have h1 := hφ'_norm ht_pos
      rw [hφ_norm ht_pos.le] at h1
      calc
        x⁻¹ * ‖φ' t‖ ≤ x⁻¹ * (β * ‖A‖ * t ^ (β - 1) * Real.exp (-c₀ * t ^ β)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hx_pos.le)
        _ = x⁻¹ * (β * ‖A‖) * (t ^ (β - 1) * Real.exp (-c₀ * t ^ β)) := by ring
  have htend_prod1 : Tendsto (fun t : ℝ ↦ E₁ t * φ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ t : ℝ in atTop, ‖E₁ t * φ t‖ = x⁻¹ * Real.exp (-c₀ * t ^ β) := by
      filter_upwards [Ici_mem_atTop 0] with t ht
      rw [norm_mul, hE₁_norm t, hφ_norm ht]
    refine Tendsto.congr' (EventuallyEq.symm hnorm) ?_
    simpa using tendsto_const_nhds.mul hexp_tend0
  have hibp1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont_prod1 hderiv_prod1
    (hint_term1.add hint_term2) htend_prod1
  rw [integral_add hint_term1 hint_term2] at hibp1
  have hval0 : (E₁ 0 * φ 0).re = 0 := by
    have hφ0 : φ 0 = 1 := by simp [φ, Real.zero_rpow hβ0.ne']
    rw [hφ0, mul_one]
    dsimp [E₁]
    simp [Complex.div_ofReal_re]
  have hIoi_re : ∫ t in Ioi (0 : ℝ), (G t).re =
      -∫ t in Ioi (0 : ℝ), (E₁ t * φ' t).re := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (G t).re =
        ∫ t in Ioi (0 : ℝ), (Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) * φ t).re :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hG_eq_φ ht]
    have hre1 : (∫ a in Ioi (0 : ℝ),
        Complex.exp (-((a * x : ℝ) : ℂ) * Complex.I) * φ a).re =
        ∫ a in Ioi (0 : ℝ), (Complex.exp (-((a * x : ℝ) : ℂ) * Complex.I) * φ a).re := by
      simpa using (integral_re hint_term1.integrable).symm
    have hre2 : (∫ a in Ioi (0 : ℝ), E₁ a * φ' a).re =
        ∫ a in Ioi (0 : ℝ), (E₁ a * φ' a).re := by
      simpa using (integral_re hint_term2.integrable).symm
    have hibp1_re := congrArg Complex.re hibp1
    rw [Complex.add_re, Complex.sub_re, Complex.zero_re, hval0, sub_zero, hre1, hre2] at hibp1_re
    linarith [hcongr]
  have hint_E₁φ'_re : IntegrableOn (fun t : ℝ ↦ (E₁ t * φ' t).re) (Ioi 0) volume :=
    Complex.reCLM.integrable_comp hint_term2
  have hinv_x_pos : 0 < 1 / x := div_pos zero_lt_one hx_pos
  have hinv_x_le_one : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx_pos.le
  have hsplit_E₁φ' : ∫ t in Ioi (0 : ℝ), (E₁ t * φ' t).re =
      (∫ t in Ioc (0 : ℝ) (1 / x), (E₁ t * φ' t).re) +
        (∫ t in Ioi (1 / x), (E₁ t * φ' t).re) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_E₁φ'_re.mono_set Ioc_subset_Ioi_self)
      (hint_E₁φ'_re.mono_set (Ioi_subset_Ioi hinv_x_pos.le)),
      Ioc_union_Ioi_eq_Ioi hinv_x_pos.le]
  have hbound_small : |∫ t in Ioc (0 : ℝ) (1 / x), (E₁ t * φ' t).re| ≤
      ‖A‖ * x ^ (-1 - β) := by
    have hint_pow_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (β - 1)) (Ioc (0 : ℝ) (1 / x)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1)).1
    have heval_ioc : ∫ t in Ioc (0 : ℝ) (1 / x), t ^ (β - 1) = (1 / x) ^ β / β := by
      have hβ_sub : β - 1 + 1 = β := by ring
      rw [← intervalIntegral.integral_of_le hinv_x_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < β - 1)), hβ_sub, Real.zero_rpow hβ0.ne',
        sub_zero]
    calc
      |∫ t in Ioc (0 : ℝ) (1 / x), (E₁ t * φ' t).re| ≤
          ∫ t in Ioc (0 : ℝ) (1 / x), ‖(E₁ t * φ' t).re‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) (1 / x), (x⁻¹ * (β * ‖A‖)) * t ^ (β - 1) := by
          refine setIntegral_mono_on (hint_E₁φ'_re.mono_set Ioc_subset_Ioi_self).norm
            (hint_pow_ioc.const_mul _) measurableSet_Ioc fun t ht ↦ ?_
          rw [Real.norm_eq_abs]
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, hE₁_norm t]
          calc
            x⁻¹ * ‖φ' t‖ ≤ x⁻¹ * (β * ‖A‖ * t ^ (β - 1) * ‖φ t‖) :=
              mul_le_mul_of_nonneg_left (hφ'_norm ht.1) (inv_nonneg.mpr hx_pos.le)
            _ ≤ x⁻¹ * (β * ‖A‖ * t ^ (β - 1) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ_norm_le_one ht.1.le)
                (mul_nonneg (mul_nonneg hβ0.le (norm_nonneg A))
                  (Real.rpow_nonneg ht.1.le _)))
                (inv_nonneg.mpr hx_pos.le)
            _ = (x⁻¹ * (β * ‖A‖)) * t ^ (β - 1) := by ring
      _ = (x⁻¹ * (β * ‖A‖)) * ((1 / x) ^ β / β) := by
          rw [integral_const_mul, heval_ioc]
      _ = ‖A‖ * x ^ (-1 - β) := by
          rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
            ← Real.rpow_neg_one x]
          have hadd : x ^ (-1 : ℝ) * x ^ (-β) = x ^ (-1 - β) := by
            rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
          have heq1 : (x ^ (-1 : ℝ) * (β * ‖A‖)) * (x ^ (-β) / β) =
              ‖A‖ * (x ^ (-1 : ℝ) * x ^ (-β)) := by field_simp [hβ0.ne']
          rw [heq1, hadd]
  let E₂ : ℝ → ℂ := fun t ↦ (Complex.I / (x : ℂ)) * E₁ t
  have hE₂_deriv : ∀ t : ℝ, HasDerivAt E₂ (E₁ t) t := fun t ↦ by
    have h := (hE₁_deriv t).const_mul (Complex.I / (x : ℂ))
    simpa [E₂, E₁] using h
  have hE₂_norm : ∀ t : ℝ, ‖E₂ t‖ = x ^ (-2 : ℝ) := by
    intro t
    dsimp [E₂]
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos,
      hE₁_norm t, one_div, ← Real.rpow_neg_one]
    rw [← Real.rpow_add hx_pos]; norm_num
  have hderiv_prod2 : ∀ t ∈ Ici (1 / x),
      HasDerivAt (fun r : ℝ ↦ E₂ r * φ' r) (E₁ t * φ' t + E₂ t * φ'' t) t :=
    fun t ht ↦ (hE₂_deriv t).mul (hφ''_deriv (lt_of_lt_of_le hinv_x_pos ht))
  have hint_E₁φ'_tail : IntegrableOn (fun t : ℝ ↦ E₁ t * φ' t) (Ioi (1 / x)) volume :=
    hint_term2.mono_set (Ioi_subset_Ioi hinv_x_pos.le)
  have hint_pow_tail : IntegrableOn (fun t : ℝ ↦ t ^ (β - 2)) (Ioi (1 / x)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith : β - 2 < -1) hinv_x_pos
  have hint2_ioc : IntegrableOn
      (fun t : ℝ ↦ t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β)) (Ioc (1 / x) 1) volume := by
    refine (hint_pow_tail.mono_set Ioc_subset_Ioi_self).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
      have ht_pos : 0 < t := lt_trans hinv_x_pos ht.1
      exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl ht_pos.ne')))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := lt_trans hinv_x_pos ht.1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)]
      have hexp1 : Real.exp (-c₀ * t ^ β) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0.le) (Real.rpow_nonneg ht_pos.le _))
      exact (mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) hexp1).trans
        (Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith))
  have hint2_ioi1 : IntegrableOn
      (fun t : ℝ ↦ t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β)) (Ioi 1) volume := by
    refine (hexp_int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl ht_pos.ne')))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_gt1 : 1 < t := mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht_gt1.le) _)
        (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos ht_gt1.le (by linarith))
  have hint2_all : IntegrableOn
      (fun t : ℝ ↦ t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β)) (Ioi (1 / x)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hinv_x_le_one]
    exact hint2_ioc.union hint2_ioi1
  have hint_E₂φ'' : IntegrableOn (fun t : ℝ ↦ E₂ t * φ'' t) (Ioi (1 / x)) volume := by
    have hdom := ((hint_pow_tail.const_mul (β * (1 - β) * ‖A‖)).add
      (hint2_all.const_mul (β ^ 2 * ‖A‖ ^ 2))).const_mul (x ^ (-2 : ℝ))
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans hinv_x_pos ht
      have hcE₂ : Continuous (fun r : ℝ ↦ E₂ r) := by dsimp [E₂, E₁]; fun_prop
      have hcφ'' : ContinuousAt φ'' t := by
        dsimp [φ'']
        refine ContinuousAt.mul continuousAt_const (ContinuousAt.add ?_ ?_)
        · exact (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
            (continuousAt_id.rpow_const (Or.inl ht_pos.ne')))).mul (hφ'_deriv ht_pos).continuousAt
        · exact (Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_id.rpow_const (Or.inl ht_pos.ne'))).mul (hφ''_deriv ht_pos).continuousAt
      exact (hcE₂.continuousAt.mul hcφ'').continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans hinv_x_pos (mem_Ioi.mp ht)
      rw [norm_mul, hE₂_norm t]
      refine (mul_le_mul_of_nonneg_left (hφ''_norm ht_pos) (Real.rpow_nonneg hx_pos.le _)).trans_eq
        ?_
      dsimp only [Pi.add_apply]
      ring
  have htend_prod2 : Tendsto (fun t : ℝ ↦ E₂ t * φ' t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖E₂ t * φ' t‖ ≤ (x ^ (-2 : ℝ) * (β * ‖A‖)) * Real.exp (-c₀ * t ^ β) := by
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      rw [norm_mul, hE₂_norm t]
      have hpow1 : t ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      have h1 := hφ'_norm ht_pos
      rw [hφ_norm ht_pos.le] at h1
      calc
        x ^ (-2 : ℝ) * ‖φ' t‖ ≤
            x ^ (-2 : ℝ) * ((β * ‖A‖) * t ^ (β - 1) * Real.exp (-c₀ * t ^ β)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le _)
        _ ≤ x ^ (-2 : ℝ) * ((β * ‖A‖) * 1 * Real.exp (-c₀ * t ^ β)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow1 (by positivity)) (Real.exp_pos _).le
        _ = (x ^ (-2 : ℝ) * (β * ‖A‖)) * Real.exp (-c₀ * t ^ β) := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using tendsto_const_nhds.mul hexp_tend0
  have hibp2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_prod2
    (hint_E₁φ'_tail.add hint_E₂φ'') htend_prod2
  rw [integral_add hint_E₁φ'_tail hint_E₂φ''] at hibp2
  have hval_bdry : ‖E₂ (1 / x) * φ' (1 / x)‖ ≤ (β * ‖A‖) * x ^ (-1 - β) := by
    rw [norm_mul, hE₂_norm (1 / x)]
    have h1 := (hφ'_norm hinv_x_pos).trans
      (mul_le_of_le_one_right (by positivity) (hφ_norm_le_one hinv_x_pos.le))
    have hadd : x ^ (-2 : ℝ) * x ^ (1 - β) = x ^ (-1 - β) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc
      x ^ (-2 : ℝ) * ‖φ' (1 / x)‖ ≤ x ^ (-2 : ℝ) * (β * ‖A‖ * (1 / x) ^ (β - 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le _)
      _ = (β * ‖A‖) * (x ^ (-2 : ℝ) * x ^ (1 - β)) := by
        rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
          show -((β : ℝ) - 1) = 1 - β by ring]
        ring
      _ = (β * ‖A‖) * x ^ (-1 - β) := by rw [hadd]
  have hint_E₂φ''_bound :
      ‖∫ t in Ioi (1 / x), E₂ t * φ'' t‖ ≤
        ((β * (1 - β) * ‖A‖) / (1 - β) + (β ^ 2 * ‖A‖ ^ 2) / (1 - β) +
          (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-1 - β) := by
    have heval_tail : ∫ t in Ioi (1 / x), t ^ (β - 2) = x ^ (1 - β) / (1 - β) := by
      rw [_root_.integral_Ioi_rpow_of_lt (by linarith : β - 2 < -1) hinv_x_pos,
        one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
        show -(β - 2 + 1) = 1 - β by ring, show (β - 2 + 1) = -(1 - β) by ring,
        neg_div, div_neg, neg_neg]
    have htail_piece1 : ∫ t in Ioc (1 / x) 1, t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
        x ^ (1 - β) / (1 - β) := by
      calc
        ∫ t in Ioc (1 / x) 1, t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
            ∫ t in Ioc (1 / x) 1, t ^ (β - 2) := by
          refine setIntegral_mono_on hint2_ioc (hint_pow_tail.mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_trans hinv_x_pos ht.1
          have hexp1 : Real.exp (-c₀ * t ^ β) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0.le) (Real.rpow_nonneg ht_pos.le _))
          exact (mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) hexp1).trans
            (Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith))
        _ ≤ ∫ t in Ioi (1 / x), t ^ (β - 2) := by
          refine setIntegral_mono_set hint_pow_tail ?_ Ioc_subset_Ioi_self.eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            Real.rpow_nonneg (lt_trans hinv_x_pos ht).le _
        _ = x ^ (1 - β) / (1 - β) := heval_tail
    have htail_piece2 : ∫ t in Ioi (1 : ℝ), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) := by
      calc
        ∫ t in Ioi (1 : ℝ), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
            ∫ t in Ioi (1 : ℝ), Real.exp (-c₀ * t ^ β) := by
          refine setIntegral_mono_on hint2_ioi1 (hexp_int.mono_set (Ioi_subset_Ioi zero_le_one))
            measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_of_le_one_left (Real.exp_pos _).le
            (Real.rpow_le_one_of_one_le_of_nonpos (mem_Ioi.mp ht).le (by linarith))
        _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) := by
          refine setIntegral_mono_set hexp_int ?_ (Ioi_subset_Ioi zero_le_one).eventuallySubset
          exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
    have hx_cmp : x ^ (-2 : ℝ) ≤ x ^ (-1 - β) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ (x ^ (-2 : ℝ) * (β * (1 - β) * ‖A‖)) * t ^ (β - 2))
        (Ioi (1 / x)) volume := hint_pow_tail.const_mul _
    have hint2 := hint2_all.const_mul (x ^ (-2 : ℝ) * (β ^ 2 * ‖A‖ ^ 2))
    have hmono : ∫ t in Ioi (1 / x), ‖E₂ t * φ'' t‖ ≤
        x ^ (-2 : ℝ) * (β * (1 - β) * ‖A‖) * (x ^ (1 - β) / (1 - β)) +
          x ^ (-2 : ℝ) * (β ^ 2 * ‖A‖ ^ 2) *
            ∫ t in Ioi (1 / x), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) := by
      have hset : ∫ t in Ioi (1 / x), ‖E₂ t * φ'' t‖ ≤
          ∫ t in Ioi (1 / x),
            ((x ^ (-2 : ℝ) * (β * (1 - β) * ‖A‖)) * t ^ (β - 2) +
              (x ^ (-2 : ℝ) * (β ^ 2 * ‖A‖ ^ 2)) *
                (t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β))) := by
        refine setIntegral_mono_on hint_E₂φ''.norm (hint1.add hint2) measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_trans hinv_x_pos (mem_Ioi.mp ht)
        rw [norm_mul, hE₂_norm t]
        refine (mul_le_mul_of_nonneg_left (hφ''_norm ht_pos)
          (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
        ring
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, heval_tail] at hset
      exact hset
    have hsplit2 : ∫ t in Ioi (1 / x), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) =
        (∫ t in Ioc (1 / x) 1, t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β)) +
          ∫ t in Ioi (1 : ℝ), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint2_ioc hint2_ioi1,
        Ioc_union_Ioi_eq_Ioi hinv_x_le_one]
    have hsum2 : ∫ t in Ioi (1 / x), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
        x ^ (1 - β) / (1 - β) + ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) := by
      rw [hsplit2]; exact add_le_add htail_piece1 htail_piece2
    have hpow_prod : x ^ (-2 : ℝ) * x ^ (1 - β) = x ^ (-1 - β) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hcomb1 : ∫ t in Ioi (1 / x), ‖E₂ t * φ'' t‖ ≤
        (β * (1 - β) * ‖A‖) / (1 - β) * x ^ (-1 - β) +
          (β ^ 2 * ‖A‖ ^ 2) / (1 - β) * x ^ (-1 - β) +
          (β ^ 2 * ‖A‖ ^ 2) * (∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-1 - β) := by
      have hterm1 : x ^ (-2 : ℝ) * (β * (1 - β) * ‖A‖) * (x ^ (1 - β) / (1 - β)) =
          (β * (1 - β) * ‖A‖) / (1 - β) * x ^ (-1 - β) := by
        rw [← hpow_prod]; ring
      have hint_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β) :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
      have hterm2_a : x ^ (-2 : ℝ) * (β ^ 2 * ‖A‖ ^ 2) *
          ∫ t in Ioi (1 / x), t ^ (2 * β - 2) * Real.exp (-c₀ * t ^ β) ≤
          (β ^ 2 * ‖A‖ ^ 2) / (1 - β) * (x ^ (-2 : ℝ) * x ^ (1 - β)) +
            (β ^ 2 * ‖A‖ ^ 2) * (∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-2 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hsum2
          (mul_nonneg (Real.rpow_nonneg hx_pos.le (-2 : ℝ))
            (by positivity : 0 ≤ β ^ 2 * ‖A‖ ^ 2))
        refine hm.trans_eq ?_
        ring
      have hterm2_b :
          (β ^ 2 * ‖A‖ ^ 2) / (1 - β) * (x ^ (-2 : ℝ) * x ^ (1 - β)) +
            (β ^ 2 * ‖A‖ ^ 2) * (∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-2 : ℝ) ≤
          (β ^ 2 * ‖A‖ ^ 2) / (1 - β) * x ^ (-1 - β) +
            (β ^ 2 * ‖A‖ ^ 2) * (∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-1 - β) := by
        rw [hpow_prod]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_cmp (by positivity))
      linarith [hmono, hterm1, hterm2_a, hterm2_b]
    refine (norm_integral_le_integral_norm _).trans (hcomb1.trans_eq ?_)
    ring
  have hbound_tail : |∫ t in Ioi (1 / x), (E₁ t * φ' t).re| ≤
      (β * ‖A‖ + (β * (1 - β) * ‖A‖) / (1 - β) + (β ^ 2 * ‖A‖ ^ 2) / (1 - β) +
        (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-1 - β) := by
    have hre_le : |∫ t in Ioi (1 / x), (E₁ t * φ' t).re| ≤ ‖∫ t in Ioi (1 / x), E₁ t * φ' t‖ := by
      have hre : (∫ t in Ioi (1 / x), E₁ t * φ' t).re =
          ∫ t in Ioi (1 / x), (E₁ t * φ' t).re := by
        simpa using (integral_re hint_E₁φ'_tail.integrable).symm
      rw [← hre]
      exact Complex.abs_re_le_norm _
    have hibp_eq : ∫ t in Ioi (1 / x), E₁ t * φ' t =
        -(E₂ (1 / x) * φ' (1 / x)) - ∫ t in Ioi (1 / x), E₂ t * φ'' t := by
      have h1 : (∫ t in Ioi (1 / x), E₁ t * φ' t) + (∫ t in Ioi (1 / x), E₂ t * φ'' t) =
          0 - E₂ (1 / x) * φ' (1 / x) := hibp2
      rw [zero_sub] at h1
      exact eq_sub_of_add_eq h1
    have hnorm_tail : ‖∫ t in Ioi (1 / x), E₁ t * φ' t‖ ≤
        ‖E₂ (1 / x) * φ' (1 / x)‖ + ‖∫ t in Ioi (1 / x), E₂ t * φ'' t‖ := by
      rw [hibp_eq, sub_eq_add_neg]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_neg])
    linarith [hre_le, hnorm_tail, hval_bdry, hint_E₂φ''_bound]
  have htot_re : |∫ t in Ioi (0 : ℝ), (G t).re| ≤
      (‖A‖ + β * ‖A‖ + (β * (1 - β) * ‖A‖) / (1 - β) + (β ^ 2 * ‖A‖ ^ 2) / (1 - β) +
        (β ^ 2 * ‖A‖ ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-c₀ * t ^ β)) * x ^ (-1 - β) := by
    rw [hIoi_re, abs_neg, hsplit_E₁φ']
    calc
      |(∫ t in Ioc (0 : ℝ) (1 / x), (E₁ t * φ' t).re) + ∫ t in Ioi (1 / x), (E₁ t * φ' t).re| ≤
          |∫ t in Ioc (0 : ℝ) (1 / x), (E₁ t * φ' t).re| +
            |∫ t in Ioi (1 / x), (E₁ t * φ' t).re| := abs_add_le _ _
      _ ≤ _ := by linarith [hbound_small, hbound_tail]
  have hG_eq_goal : (∫ t : ℝ,
      Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) *
        Complex.exp (((m * t : ℝ) : ℂ) * Complex.I +
          TauCeti.Probability.stableCharacteristicExponent β 1 ((s : ℝ) * t))) =
      ∫ t : ℝ, G t := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp [G]
    congr 2
    push_cast
    ring
  rw [hG_eq_goal, hsplit_int]
  calc
    (2 * Real.pi)⁻¹ * (2 * ∫ t in Ioi (0 : ℝ), (G t).re) ≤
        (2 * Real.pi)⁻¹ * (2 * |∫ t in Ioi (0 : ℝ), (G t).re|) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
        (by positivity)
    _ ≤ C_tail * x ^ (-1 - β) := by
      have hmul := mul_le_mul_of_nonneg_left htot_re (by positivity : 0 ≤ (2 * Real.pi)⁻¹ * 2)
      rw [← mul_assoc]
      refine hmul.trans_eq ?_
      dsimp [C_tail]
      ring

end SmoothnessAndTailDecay

end Papers.arxiv_2501_05804
