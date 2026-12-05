/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, Paulo Tabuada, "Event-Triggered Newton-Based Extremum Seeking
   Control", arXiv:2502.00930, https://arxiv.org/abs/2502.00930v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00930.AveragedSystem

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Stability Analysis of the Linearized and Nonlinear Averaged Systems

Formalizes Appendix A Part A ("Stability Analysis" of the averaged closed-loop system) of
`arXiv:2502.00930v1`: Lyapunov exponential decay for the linearized averaged system in both
stretched fast time `tBar = ω * t` and original time `t`, exact exponential decay with the
sharp Riccati transient pre-factor for the true nonlinear averaged system, piecewise event-triggered
Lyapunov comparison across switching instants, a counterexample proving necessity of the transient
pre-factor when `Γ(0) ≠ 1 / H^*`, and instantiation on the paper's benchmark parameters.

## Main declarations

- `Papers.arxiv_2502_00930.lyapunovAvg`, `hasDerivWithinAt_lyapunovAvg_linearized`,
  `hasDerivWithinAt_lyapunovAvg_linearized_orig`: quadratic Lyapunov candidate
  `V_av(tBar) = Ĝ_av(tBar)^2` and its exponential decay derivative inequalities.
- `Papers.arxiv_2502_00930.norm_gradAvg_le_of_linearized_Ico`,
  `norm_gradAvg_orig_le_of_linearized_Ico`, `norm_thetaTildeAvg_le_of_linearized_Ico`,
  `norm_gradAvg_le_of_linearized`, `norm_thetaTildeAvg_le_of_linearized`,
  `norm_gammaTildeAvg_eq_of_linearized`: local and global exponential stability bounds for the
  linearized averaged system.
- `Papers.arxiv_2502_00930.norm_gradAvg_le_of_nonlinear_Ico`,
  `norm_gradAvg_orig_le_of_nonlinear_Ico`, `norm_thetaTildeAvg_le_of_nonlinear_Ico`,
  `norm_gradAvg_le_of_nonlinear`, `norm_thetaTildeAvg_le_of_nonlinear`,
  `norm_gradAvg_le_of_nonlinear_piecewise`: local, global, and piecewise exponential stability for
  the nonlinear averaged system with `Γ_av = riccatiAvgExact`.
- `Papers.arxiv_2502_00930.nonlinear_averaged_requires_riccati_prefactor`,
  `benchmark_nonlinear_gradAvg_decay`: sharpness counterexample proving necessity of the Riccati
  transient pre-factor and benchmark simulation witness.

## Source correspondence

- Compiled source: `alcos2025.tex` (`arXiv:2502.00930v1`),
  Appendix `\label{goldenglobe}` Part A:
  - `(eq:Vav_event_siso)`–`(eq:normGammaAv_1_siso)`: `lyapunovAvg`,
    `hasDerivWithinAt_lyapunovAvg_linearized`, `norm_gradAvg_le_of_linearized_Ico`,
    `norm_thetaTildeAvg_le_of_linearized_Ico`, `norm_gradAvg_le_of_linearized`,
    `norm_thetaTildeAvg_le_of_linearized`, `norm_gammaTildeAvg_eq_of_linearized`.
  - Exact nonlinear averaged bounds on `(eq:dotHatGav_20250115_1_siso)`–
    `(eq:dotTildeGamma_20250115_1_siso)`:
    `norm_gradAvg_le_of_nonlinear_Ico`, `norm_gradAvg_orig_le_of_nonlinear_Ico`,
    `norm_thetaTildeAvg_le_of_nonlinear_Ico`, `norm_gradAvg_le_of_nonlinear`,
    `norm_thetaTildeAvg_le_of_nonlinear`, `norm_gradAvg_le_of_nonlinear_piecewise`.

## Formalization Notes

- In Appendix A Part A (`(eq:dotVav_event_1_siso)`–`(eq:normTildeThetaAv_1_siso)`), the unit
  pre-factor decay bound holds for the linearized averaged system `(eq:dotHatGav_20250115_2_siso)`.
  For the nonlinear averaged system `(eq:dotHatGav_20250115_1_siso)` with nonzero initial
  inverse-Hessian error `|H^* * Γ(0) - 1| ≤ δ < 1`, the bilinear coupling
  `-(a^2 / (2 * ω)) * H^* * K * Γtilde_av * Ĝ_av` introduces the transient pre-factor
  `exp ((a^2 * K / (2 * ω_r)) * (δ / (1 - δ)))` (`norm_gradAvg_le_of_nonlinear_Ico` and
  `nonlinear_averaged_requires_riccati_prefactor`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real Topology intervalIntegral

namespace Papers.arxiv_2502_00930

private lemma riccatiErrExact_eq (hStar omegaR gamma0 t : ℝ) :
    riccatiErrExact hStar omegaR gamma0 t =
      riccatiAvgExact hStar omegaR gamma0 t - 1 / hStar := rfl

private lemma riccatiAvgExact_eq (hStar omegaR gamma0 t : ℝ) :
    riccatiAvgExact hStar omegaR gamma0 t =
      gamma0 * Real.exp (omegaR * t) / (1 + hStar * gamma0 * (Real.exp (omegaR * t) - 1)) := rfl

private lemma mem_nhdsWithin_Ici_of_Ico {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Ico a b ∈ 𝓝[≥] s := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, IsOpen.mem_nhds isOpen_Iio hs.2, fun y hy ↦ ⟨hs.1.trans hy.2, hy.1⟩⟩

private lemma hasDerivWithinAt_Ici_of_Ico {f : ℝ → ℝ} {f' T_end s : ℝ}
    (hs : s ∈ Set.Ico 0 T_end) (hf : HasDerivWithinAt f f' (Set.Ico 0 T_end) s) :
    HasDerivWithinAt f f' (Set.Ici s) s :=
  (hf.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico hs)).mono (fun _ hy ↦ hy)

/-- Quadratic gradient-estimate Lyapunov candidate `V_av(tBar) = Ĝ_av(tBar)^2`
(`(eq:Vav_event_siso)`). -/
noncomputable def lyapunovAvg (gHat : ℝ) : ℝ := gHat ^ 2

/-- Definitional equation for `lyapunovAvg`. -/
theorem lyapunovAvg_def : lyapunovAvg = fun gHat : ℝ ↦ gHat ^ 2 := rfl

/-- Pointwise evaluation formula for `lyapunovAvg`. -/
@[simp, grind =] theorem lyapunovAvg_apply (gHat : ℝ) : lyapunovAvg gHat = gHat ^ 2 := rfl

private lemma lyapunov_deriv_bound {a hStar beta sigma gain omega g e gammaTilde : ℝ}
    (hβ : 0 < beta) (hH : |hStar| ≤ beta) (he : |e| ≤ (sigma / beta) * |g|)
    (hK : 0 < gain) (hω : 0 < omega) :
    2 * g * (-(a ^ 2 / (2 * omega)) * gain * g -
      (a ^ 2 / (2 * omega)) * hStar * gain * e -
      (a ^ 2 / (2 * omega)) * hStar * gain * gammaTilde * g) ≤
      (-((1 - sigma) * a ^ 2 * gain / omega) +
        (a ^ 2 * gain / omega) * |hStar * gammaTilde|) * g ^ 2 := by
  have hc_nn : 0 ≤ a ^ 2 * gain / omega := by positivity
  have hge_bd : -(hStar * g * e) ≤ sigma * g ^ 2 := by
    have h3 : |hStar * g * e| ≤ beta * |g| * ((sigma / beta) * |g|) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hH (abs_nonneg g)) he (abs_nonneg e)
        (mul_nonneg hβ.le (abs_nonneg g))
    have h4 : beta * |g| * ((sigma / beta) * |g|) = sigma * g ^ 2 := by
      rw [← sq_abs g]; field_simp [hβ.ne']
    linarith [neg_le_abs (hStar * g * e)]
  have hgt_bd : -(hStar * gammaTilde) * g ^ 2 ≤ |hStar * gammaTilde| * g ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg g)
  rw [show 2 * g * (-(a ^ 2 / (2 * omega)) * gain * g - (a ^ 2 / (2 * omega)) * hStar * gain * e -
      (a ^ 2 / (2 * omega)) * hStar * gain * gammaTilde * g) =
      (a ^ 2 * gain / omega) * (-g ^ 2 + -(hStar * g * e) + -(hStar * gammaTilde) * g ^ 2)
      by ring,
    show (-((1 - sigma) * a ^ 2 * gain / omega) + (a ^ 2 * gain / omega) * |hStar * gammaTilde|) *
      g ^ 2 = (a ^ 2 * gain / omega) * (-g ^ 2 + sigma * g ^ 2 + |hStar * gammaTilde| * g ^ 2)
      by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hc_nn

/-- Pointwise Lyapunov derivative inequality `(eq:dotVav_event_2_siso)` for the linearized averaged
system in stretched fast time `tBar`: when `|H^*| < β` and `|e_av(tBar)| ≤ (σ / β) * |Ĝ_av(tBar)|`,
`dV_av/dtBar ≤ -((1 - σ) * a^2 * K / ω) * V_av(tBar)`. -/
theorem hasDerivWithinAt_lyapunovAvg_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {S : Set ℝ} {tBar : ℝ}
    (hH : |m.hStar| < c.beta) (he : |eAv tBar| ≤ (c.sigma / c.beta) * |gHatAv tBar|)
    (hg : HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar) S tBar) :
    ∃ V' : ℝ, HasDerivWithinAt (fun s ↦ lyapunovAvg (gHatAv s)) V' S tBar ∧
      V' ≤ -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * lyapunovAvg (gHatAv tBar) :=
  ⟨2 * gHatAv tBar * (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv tBar -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv tBar),
    (hg.pow 2).congr_deriv (by ring), by
      simpa only [mul_zero, zero_mul, sub_zero, abs_zero, add_zero, lyapunovAvg_apply] using
        lyapunov_deriv_bound (a := d.amp) (gammaTilde := 0)
          c.beta_pos hH.le he c.gain_pos d.omega_pos⟩

/-- Pointwise Lyapunov derivative inequality in original time `t = tBar / ω` for the linearized
averaged system: `d(V_av(ω * t))/dt ≤ -(1 - σ) * a^2 * K * V_av(ω * t)`. -/
theorem hasDerivWithinAt_lyapunovAvg_linearized_orig {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv : ℝ → ℝ} {t : ℝ} (hH : |m.hStar| < c.beta)
    (he : |eAv (d.omega * t)| ≤ (c.sigma / c.beta) * |gHatAv (d.omega * t)|)
    (hg : HasDerivWithinAt gHatAv
      (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv (d.omega * t) -
        (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv (d.omega * t))
      (Set.Ici (d.omega * t)) (d.omega * t)) :
    ∃ V' : ℝ, HasDerivWithinAt (fun s ↦ lyapunovAvg (gHatAv (d.omega * s))) V' (Set.Ici t) t ∧
      V' ≤ -(1 - c.sigma) * d.amp ^ 2 * c.gain * lyapunovAvg (gHatAv (d.omega * t)) := by
  obtain ⟨V', hV', hV'_le⟩ := hasDerivWithinAt_lyapunovAvg_linearized hH he hg
  have hlin : HasDerivWithinAt (fun s ↦ d.omega * s) d.omega (Set.Ici t) t :=
    (((hasDerivAt_id' t).const_mul d.omega).congr_deriv (mul_one d.omega)).hasDerivWithinAt
  refine ⟨V' * d.omega,
    hV'.comp t hlin (fun s hs ↦ mul_le_mul_of_nonneg_left hs d.omega_pos.le), ?_⟩
  have hrhs : (-((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) *
        lyapunovAvg (gHatAv (d.omega * t))) * d.omega =
      -(1 - c.sigma) * d.amp ^ 2 * c.gain * lyapunovAvg (gHatAv (d.omega * t)) := by
    field_simp [d.omega_pos.ne']
  exact (mul_le_mul_of_nonneg_right hV'_le d.omega_pos.le).trans_eq hrhs

private lemma abs_le_mul_exp_of_sq_le {x M r t x₀ : ℝ} (hM : 0 ≤ M)
    (hx : x ^ 2 ≤ M ^ 2 * Real.exp (-2 * r * t) * x₀ ^ 2) :
    |x| ≤ M * Real.exp (-r * t) * |x₀| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp : (Real.exp (-r * t)) ^ 2 = Real.exp (-2 * r * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc |x| ^ 2 = x ^ 2 := sq_abs x
    _ ≤ M ^ 2 * Real.exp (-2 * r * t) * x₀ ^ 2 := hx
    _ = (M * Real.exp (-r * t) * |x₀|) ^ 2 := by rw [mul_pow, mul_pow, hexp, sq_abs]

private lemma abs_le_prefactor_exp_of_sq_le {g Φ B r t g₀ : ℝ}
    (hΦ : Φ ≤ B) (hsq : g ^ 2 ≤ Real.exp Φ * Real.exp (-2 * r * t) * g₀ ^ 2) :
    |g| ≤ Real.exp (B / 2) * Real.exp (-r * t) * |g₀| := by
  have hexp_sq : (Real.exp (B / 2)) ^ 2 = Real.exp B := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hM_sq : Real.exp Φ ≤ (Real.exp (B / 2)) ^ 2 := hexp_sq ▸ Real.exp_le_exp.mpr hΦ
  exact abs_le_mul_exp_of_sq_le (Real.exp_pos _).le (hsq.trans (by gcongr))

private lemma thetaTildeAvg_le_of_gradAvg_le {m : ExtremumMap} {d : DitherSignal}
    {gHatAv θtildeAv : ℝ → ℝ} (M : ℝ) {r tBar : ℝ}
    (hb : |gHatAv tBar| ≤ M * Real.exp (-r * tBar) * |gHatAv 0|)
    (heq : gHatAv tBar = (d.amp ^ 2 * m.hStar / 2) * θtildeAv tBar)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) :
    |θtildeAv tBar| ≤ M * Real.exp (-r * tBar) * |θtildeAv 0| := by
  rw [heq, h0, abs_mul, abs_mul] at hb
  have hk_pos : 0 < |d.amp ^ 2 * m.hStar / 2| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 d.amp_pos.ne') m.hStar_ne) (by norm_num))
  exact le_of_mul_le_mul_left (by linarith : |d.amp ^ 2 * m.hStar / 2| * |θtildeAv tBar| ≤
    |d.amp ^ 2 * m.hStar / 2| * (M * Real.exp (-r * tBar) * |θtildeAv 0|)) hk_pos

private lemma hasDerivWithinAt_exp_neg_integral {r : ℝ → ℝ} {b s : ℝ}
    (hr_cont : ContinuousOn r (Set.Icc 0 b)) (hs : s ∈ Set.Ico 0 b) :
    HasDerivWithinAt (fun u ↦ Real.exp (-∫ v in (0 : ℝ)..u, r v))
      (-r s * Real.exp (-∫ v in (0 : ℝ)..s, r v)) (Set.Ici s) s := by
  have hint_s : IntervalIntegrable r volume 0 s :=
    (hr_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1
  have hftc : Fact (s ∈ Set.Icc 0 b) := ⟨Set.Ico_subset_Icc_self hs⟩
  have hΦ_icc : HasDerivWithinAt (fun u ↦ ∫ v in (0 : ℝ)..u, r v) (r s) (Set.Icc 0 b) s :=
    intervalIntegral.integral_hasDerivWithinAt_right hint_s
      (hr_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
      (hr_cont s (Set.Ico_subset_Icc_self hs))
  exact (((hΦ_icc.mono Set.Ico_subset_Icc_self).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_Ici_of_Ico hs)).mono (fun _ hy ↦ hy)).neg.exp.congr_deriv
    (by dsimp only [Pi.neg_apply]; ring)

private lemma integrated_lyapunov_comparison_Icc {V V' r : ℝ → ℝ} {b lam : ℝ} (hb : 0 ≤ b)
    (hV_cont : ContinuousOn V (Set.Icc 0 b))
    (hVd : ∀ s ∈ Set.Ico 0 b, HasDerivWithinAt V (V' s) (Set.Ici s) s)
    (hr_cont : ContinuousOn r (Set.Icc 0 b))
    (hle : ∀ s ∈ Set.Ico 0 b, V' s ≤ (-lam + r s) * V s) :
    V b ≤ Real.exp (∫ u in (0 : ℝ)..b, r u) * Real.exp (-lam * b) * V 0 := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, r u
  let W : ℝ → ℝ := fun s ↦ Real.exp (-Φ s) * V s
  have hsub : Set.uIcc (0 : ℝ) b = Set.Icc 0 b := Set.uIcc_of_le hb
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 b) := by
    simpa only [Φ, hsub] using intervalIntegral.continuousOn_primitive_interval'
      ((hr_cont.mono hsub.le).intervalIntegrable) (left_mem_uIcc (a := (0 : ℝ)) (b := b))
  have hW_cont : ContinuousOn W (Set.Icc 0 b) :=
    (Continuous.continuousOn Real.continuous_exp |>.comp hΦ_cont.neg
      (fun _ _ ↦ Set.mem_univ _)).mul hV_cont
  have hWd : ∀ s ∈ Set.Ico 0 b,
      HasDerivWithinAt W (Real.exp (-Φ s) * (V' s - r s * V s)) (Set.Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_exp_neg_integral hr_cont hs).mul (hVd s hs)).congr_deriv
      (by dsimp [Φ]; ring)
  have hWle : ∀ s ∈ Set.Ico 0 b,
      Real.exp (-Φ s) * (V' s - r s * V s) ≤ -lam * W s := fun s hs ↦ by
    have hdiff : V' s - r s * V s ≤ -lam * V s := by linarith [hle s hs]
    calc Real.exp (-Φ s) * (V' s - r s * V s)
        ≤ Real.exp (-Φ s) * (-lam * V s) := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = -lam * W s := by dsimp [W]; ring
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hWd hWle ⟨hb, le_rfl⟩
  rw [show W 0 = V 0 by simp [W, Φ], sub_zero] at hbound
  calc V b = Real.exp (Φ b) * W b := by
        dsimp [W]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (Φ b) * (V 0 * Real.exp (-(lam * b))) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = Real.exp (∫ u in (0 : ℝ)..b, r u) * Real.exp (-lam * b) * V 0 := by dsimp [Φ]; ring

private lemma norm_gradAvg_le_of_derivWithinAt {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv eAv γtilde : ℝ → ℝ} {tBar B_Φ : ℝ} (ht : 0 ≤ tBar)
    (hg_cont : ContinuousOn gHatAv (Set.Icc 0 tBar))
    (hgd : ∀ s ∈ Set.Ico 0 tBar,
      HasDerivWithinAt gHatAv
        (-(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s -
          (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * γtilde s * gHatAv s)
        (Set.Ici s) s)
    (hγ_cont : ContinuousOn γtilde (Set.Icc 0 tBar)) (hH : |m.hStar| < c.beta)
    (he : ∀ s ∈ Set.Ico 0 tBar, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (hΦ : ∫ u in (0 : ℝ)..tBar,
      (d.amp ^ 2 * c.gain / d.omega) * |m.hStar * γtilde u| ≤ B_Φ) :
    |gHatAv tBar| ≤ Real.exp (B_Φ / 2) *
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| := by
  have hcomp := integrated_lyapunov_comparison_Icc ht (ContinuousOn.pow hg_cont 2)
    (fun s hs ↦ ((hgd s hs).pow 2).congr_deriv (by ring))
    (ContinuousOn.const_mul (ContinuousOn.abs (ContinuousOn.mul continuousOn_const hγ_cont)) _)
    (fun s hs ↦ lyapunov_deriv_bound (a := d.amp) (gammaTilde := γtilde s)
      c.beta_pos hH.le (he s hs) c.gain_pos d.omega_pos)
  rw [show -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * tBar =
      -2 * ((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar by ring] at hcomp
  exact abs_le_prefactor_exp_of_sq_le hΦ hcomp

/-- Exponential decay of `|Ĝ_av(tBar)|` (`(eq:normHatGav_1_siso)`) on `[0, T_end)` for the
linearized averaged system when `|H^*| < β` and `|e_av(tBar)| ≤ (σ / β) * |Ĝ_av(tBar)|`. -/
theorem norm_gradAvg_le_of_linearized_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {T_end tBar : ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (ht : tBar ∈ Set.Ico 0 T_end) :
    |gHatAv tBar| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| := by
  have hsub : Set.Icc 0 tBar ⊆ Set.Ico 0 T_end := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  simpa only [zero_div, Real.exp_zero, one_mul] using
    norm_gradAvg_le_of_derivWithinAt (m := m) (d := d) (c := c) (γtilde := 0) (B_Φ := 0) ht.1
      (fun s hs ↦ ((hsol s (hsub hs)).1.mono hsub).continuousWithinAt)
      (fun s hs ↦ by
        simpa only [Pi.zero_apply, mul_zero, zero_mul, sub_zero] using
          hasDerivWithinAt_Ici_of_Ico (hsub (Set.Ico_subset_Icc_self hs))
            (hsol s (hsub (Set.Ico_subset_Icc_self hs))).1)
      continuousOn_const hH (fun s hs ↦ he s (hsub (Set.Ico_subset_Icc_self hs))) (by simp)

/-- Original-time (`t = tBar / ω`) exponential decay of `|Ĝ_av(ω * t)|` on `[0, T_end)` for the
linearized averaged system. -/
theorem norm_gradAvg_orig_le_of_linearized_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {T_end t : ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (ht : d.omega * t ∈ Set.Ico 0 T_end) :
    |gHatAv (d.omega * t)| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |gHatAv 0| := by
  have hb := norm_gradAvg_le_of_linearized_Ico hsol hH he ht
  rwa [show -((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * (d.omega * t) =
      -((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t by field_simp [d.omega_pos.ne']] at hb

/-- Exponential decay of `|θtilde_av(tBar)|` (`(eq:normTildeThetaAv_1_siso)`) on `[0, T_end)` for
the linearized averaged system. -/
theorem norm_thetaTildeAvg_le_of_linearized_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ} {T_end tBar : ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) (ht : tBar ∈ Set.Ico 0 T_end) :
    |θtildeAv tBar| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) *
        |θtildeAv 0| := by
  simpa only [one_mul] using thetaTildeAvg_le_of_gradAvg_le 1
    (by simpa only [one_mul] using norm_gradAvg_le_of_linearized_Ico hsol hH he ht)
    (eqOn_gradAvg_of_isLinearizedAveragedSolOn hsol h0 tBar ht) h0

/-- Global `[0, ∞)` exponential decay of `|Ĝ_av(tBar)|` (`(eq:normHatGav_1_siso)`) for the
linearized averaged system. -/
theorem norm_gradAvg_le_of_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ici 0))
    (hH : |m.hStar| < c.beta) (he : ∀ s ∈ Set.Ici 0, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    {tBar : ℝ} (ht : 0 ≤ tBar) :
    |gHatAv tBar| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| :=
  norm_gradAvg_le_of_linearized_Ico
    (hsol.mono (fun _ h ↦ h.1 : Set.Ico 0 (tBar + 1) ⊆ Set.Ici 0)) hH
    (fun s hs ↦ he s hs.1) ⟨ht, lt_add_one tBar⟩

/-- Global `[0, ∞)` exponential decay of `|θtilde_av(tBar)|` (`(eq:normTildeThetaAv_1_siso)`) for
the linearized averaged system. -/
theorem norm_thetaTildeAvg_le_of_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ici 0))
    (hH : |m.hStar| < c.beta) (he : ∀ s ∈ Set.Ici 0, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) {tBar : ℝ} (ht : 0 ≤ tBar) :
    |θtildeAv tBar| ≤
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) *
        |θtildeAv 0| := by
  have hlin_ico := hsol.mono (fun _ h ↦ h.1 : Set.Ico 0 (tBar + 1) ⊆ Set.Ici 0)
  simpa only [one_mul] using thetaTildeAvg_le_of_gradAvg_le 1
    (by simpa only [one_mul] using norm_gradAvg_le_of_linearized hsol hH he ht)
    (eqOn_gradAvg_of_isLinearizedAveragedSolOn hlin_ico h0 tBar ⟨ht, lt_add_one tBar⟩) h0

/-- Exact exponential decay of `|Γtilde_av(tBar)|` (`(eq:normGammaAv_1_siso)`) for the linearized
averaged system. -/
theorem norm_gammaTildeAvg_eq_of_linearized {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv gammaTildeAv eAv : ℝ → ℝ}
    (hsol : IsLinearizedAveragedSolOn m d c gHatAv θtildeAv gammaTildeAv eAv (Set.Ici 0))
    {tBar : ℝ} (ht : 0 ≤ tBar) :
    |gammaTildeAv tBar| = Real.exp (-(c.omegaR / d.omega) * tBar) * |gammaTildeAv 0| := by
  let r := c.omegaR / d.omega
  let U : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * gammaTildeAv s ^ 2
  have hγ_cont : ContinuousOn gammaTildeAv (Set.Icc 0 tBar) := fun s hs ↦
    (hsol s hs.1).2.2.continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hU_cont : ContinuousOn U (Set.Icc 0 tBar) :=
    (by fun_prop : ContinuousOn (fun s ↦ Real.exp (2 * r * s)) (Set.Icc 0 tBar)).mul
      (ContinuousOn.pow hγ_cont 2)
  have hUd : ∀ s ∈ Set.Ico 0 tBar, HasDerivWithinAt U 0 (Set.Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * r * u))
        (2 * r * Real.exp (2 * r * s)) (Set.Ici s) s :=
      (((hasDerivAt_id' s).const_mul (2 * r)).exp.hasDerivWithinAt).congr_deriv
        (by simp only [mul_one]; ring)
    have hγ2 : HasDerivWithinAt (fun u ↦ gammaTildeAv u ^ 2)
        (2 * gammaTildeAv s * (-(c.omegaR / d.omega) * gammaTildeAv s)) (Set.Ici s) s :=
      ((hasDerivWithinAt_Ici_of_Ico hs
        ((hsol s hs.1).2.2.mono (fun _ h ↦ h.1 : Set.Ico 0 tBar ⊆ Set.Ici 0))).pow 2).congr_deriv
        (by ring)
    exact (hexp.mul hγ2).congr_deriv (by dsimp [r]; ring)
  have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V' := fun _ ↦ 0) (lam := 0)
    hU_cont hUd (fun _ _ ↦ by norm_num) ⟨ht, le_rfl⟩
  have hlow := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V' := fun _ ↦ 0) (lam := 0)
    hU_cont.neg (fun s hs ↦ (hUd s hs).neg.congr_deriv (by simp))
    (fun _ _ ↦ by norm_num) ⟨ht, le_rfl⟩
  dsimp only [Pi.neg_apply, U] at hup hlow
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at hup hlow
  have hsq : gammaTildeAv tBar ^ 2 = Real.exp (-2 * r * tBar) * gammaTildeAv 0 ^ 2 := by
    have hU_eq : Real.exp (2 * r * tBar) * gammaTildeAv tBar ^ 2 = gammaTildeAv 0 ^ 2 := by linarith
    rw [← hU_eq, ← mul_assoc, ← Real.exp_add, show -2 * r * tBar + 2 * r * tBar = 0 by ring,
      Real.exp_zero, one_mul]
  refine le_antisymm
    (by simpa only [one_mul] using
      abs_le_mul_exp_of_sq_le zero_le_one (by simpa only [one_pow, one_mul] using hsq.le))
    (le_of_sq_le_sq ?_ (abs_nonneg _))
  rw [mul_pow, show (Real.exp (-r * tBar)) ^ 2 = Real.exp (-2 * r * tBar) from by
    rw [← Real.exp_nat_mul]; congr 1; ring, sq_abs, sq_abs, hsq]

private lemma nonlinear_riccati_transient_integral_le {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gamma0 δ tBar : ℝ}
    (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1) (ht : 0 ≤ tBar) :
    ∫ u in (0 : ℝ)..tBar, (d.amp ^ 2 * c.gain / d.omega) *
        |m.hStar * riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0 u| ≤
      (d.amp ^ 2 * c.gain / c.omegaR) * (δ / (1 - δ)) := by
  have hc_nn : 0 ≤ d.amp ^ 2 * c.gain / d.omega :=
    div_nonneg (mul_nonneg (sq_nonneg _) c.gain_pos.le) d.omega_pos.le
  rw [intervalIntegral.integral_const_mul]
  calc (d.amp ^ 2 * c.gain / d.omega) *
        ∫ u in (0 : ℝ)..tBar, |m.hStar * riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0 u|
      ≤ (d.amp ^ 2 * c.gain / d.omega) * ((δ / (1 - δ)) / (c.omegaR / d.omega)) :=
        mul_le_mul_of_nonneg_left (integral_abs_hStar_mul_riccatiErrExact_le hδ hδ1
          (div_pos c.omegaR_pos d.omega_pos) ht) hc_nn
    _ = (d.amp ^ 2 * c.gain / c.omegaR) * (δ / (1 - δ)) := by
        field_simp [d.omega_pos.ne', c.omegaR_pos.ne']

/-- **Repaired exponential decay for the true nonlinear averaged system** on `[0, T_end)` with
exact Riccati solution `Γ_av = riccatiAvgExact` (`|H^* * γ₀ - 1| ≤ δ < 1`):
`|Ĝ_av(tBar)| ≤ exp ((a^2 * K / (2 * ω_r)) * (δ / (1 - δ))) *`
`exp (-((1 - σ) * a^2 * K / (2 * ω)) * tBar) * |Ĝ_av(0)|`. -/
theorem norm_gradAvg_le_of_nonlinear_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {gamma0 δ T_end tBar : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (ht : tBar ∈ Set.Ico 0 T_end) :
    |gHatAv tBar| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| := by
  have hpos : 0 < m.hStar * gamma0 := by linarith [(abs_le.mp hδ).1]
  have hsub : Set.Icc 0 tBar ⊆ Set.Ico 0 T_end := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hγ_cont : ContinuousOn (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0)
      (Set.Icc 0 tBar) := by
    simp only [riccatiErrExact_def, riccatiAvgExact_def]
    exact ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
      (riccatiAvgDenom_pos hpos (div_pos c.omegaR_pos d.omega_pos) hs.1).ne') continuousOn_const
  have hb := norm_gradAvg_le_of_derivWithinAt (m := m) (d := d) (c := c)
    (B_Φ := (d.amp ^ 2 * c.gain / c.omegaR) * (δ / (1 - δ))) ht.1
    (fun s hs ↦ ((hsol s (hsub hs)).1.mono hsub).continuousWithinAt)
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Ico (hsub (Set.Ico_subset_Icc_self hs))
      (hsol s (hsub (Set.Ico_subset_Icc_self hs))).1)
    hγ_cont hH (fun s hs ↦ he s (hsub (Set.Ico_subset_Icc_self hs)))
    (nonlinear_riccati_transient_integral_le hδ hδ1 ht.1)
  rwa [show (d.amp ^ 2 * c.gain / c.omegaR) * (δ / (1 - δ)) / 2 =
      (d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ)) by ring] at hb

/-- Original-time (`t = tBar / ω`) repaired exponential decay of `|Ĝ_av(ω * t)|` on `[0, T_end)`
for the nonlinear averaged system with `Γ_av = riccatiAvgExact`. -/
theorem norm_gradAvg_orig_le_of_nonlinear_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {gamma0 δ T_end t : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (ht : d.omega * t ∈ Set.Ico 0 T_end) :
    |gHatAv (d.omega * t)| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t) * |gHatAv 0| := by
  have hb := norm_gradAvg_le_of_nonlinear_Ico hsol hH hδ hδ1 he ht
  rwa [show -((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * (d.omega * t) =
      -((1 - c.sigma) * d.amp ^ 2 * c.gain / 2) * t by field_simp [d.omega_pos.ne']] at hb

/-- Repaired exponential decay for `|θtilde_av(tBar)|` on `[0, T_end)` for the true nonlinear
averaged system with `Γ_av = riccatiAvgExact`. -/
theorem norm_thetaTildeAvg_le_of_nonlinear_Ico {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {gamma0 δ T_end tBar : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ico 0 T_end))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ s ∈ Set.Ico 0 T_end, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) (ht : tBar ∈ Set.Ico 0 T_end) :
    |θtildeAv tBar| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |θtildeAv 0| :=
  thetaTildeAvg_le_of_gradAvg_le _ (norm_gradAvg_le_of_nonlinear_Ico hsol hH hδ hδ1 he ht)
    (eqOn_gradAvg_of_isNonlinearAveragedSolOn hsol h0 tBar ht) h0

/-- Global `[0, ∞)` repaired exponential decay of `|Ĝ_av(tBar)|` for the true nonlinear averaged
system with `Γ_av = riccatiAvgExact`. -/
theorem norm_gradAvg_le_of_nonlinear {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {gamma0 δ : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ici 0))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ s ∈ Set.Ici 0, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|) {tBar : ℝ} (ht : 0 ≤ tBar) :
    |gHatAv tBar| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| :=
  norm_gradAvg_le_of_nonlinear_Ico
    (hsol.mono (fun _ h ↦ h.1 : Set.Ico 0 (tBar + 1) ⊆ Set.Ici 0)) hH hδ hδ1
    (fun s hs ↦ he s hs.1) ⟨ht, lt_add_one tBar⟩

/-- Global `[0, ∞)` repaired exponential decay of `|θtilde_av(tBar)|` for the true nonlinear
averaged system with `Γ_av = riccatiAvgExact`. -/
theorem norm_thetaTildeAvg_le_of_nonlinear {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {gamma0 δ : ℝ}
    (hsol : IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ici 0))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ s ∈ Set.Ici 0, |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    (h0 : gHatAv 0 = (d.amp ^ 2 * m.hStar / 2) * θtildeAv 0) {tBar : ℝ} (ht : 0 ≤ tBar) :
    |θtildeAv tBar| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |θtildeAv 0| :=
  thetaTildeAvg_le_of_gradAvg_le _ (norm_gradAvg_le_of_nonlinear hsol hH hδ hδ1 he ht)
    (eqOn_gradAvg_of_isNonlinearAveragedSolOn
      (hsol.mono (fun _ h ↦ h.1 : Set.Ico 0 (tBar + 1) ⊆ Set.Ici 0)) h0 tBar ⟨ht, lt_add_one tBar⟩)
    h0

private lemma continuousOn_primitive_Ici {r : ℝ → ℝ} (hr : ContinuousOn r (Set.Ici 0)) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, r u) (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨x, hx⟩ ↦ ?_
  have hx0 : (0 : ℝ) ≤ x := hx
  have hsub : Set.uIcc (0 : ℝ) (x + 1) = Set.Icc 0 (x + 1) := Set.uIcc_of_le (by linarith)
  have hint_uIcc : IntervalIntegrable r volume 0 (x + 1) :=
    (hr.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
  have hc_icc : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, r u) (Set.Icc 0 (x + 1)) := by
    simpa only [hsub] using intervalIntegral.continuousOn_primitive_interval' hint_uIcc
      (left_mem_uIcc (a := (0 : ℝ)) (b := x + 1))
  have hnhds : Subtype.val ⁻¹' Set.Iio (x + 1) ∈ 𝓝 (⟨x, hx⟩ : Set.Ici (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_add_one x))
  exact (hc_icc.comp continuous_subtype_val.continuousOn
    (fun (z : Set.Ici (0 : ℝ)) (hz : z ∈ Subtype.val ⁻¹' Set.Iio (x + 1)) ↦ ⟨z.2, le_of_lt hz⟩)
    ⟨x, hx⟩ (mem_of_mem_nhds hnhds)).continuousAt hnhds

/-- Piecewise event-triggered global `[0, ∞)` exponential decay across an unbounded monotone
sequence of event instants `0 = tBar_0 ≤ tBar_1 ≤ ... → ∞` for the true nonlinear averaged
system with `Γ_av = riccatiAvgExact`. -/
theorem norm_gradAvg_le_of_nonlinear_piecewise {m : ExtremumMap} {d : DitherSignal}
    {c : NewtonController} {gHatAv θtildeAv eAv : ℝ → ℝ} {tEvt : ℕ → ℝ} {gamma0 δ : ℝ}
    (ht_mono : Monotone tEvt) (ht_top : Tendsto tEvt atTop atTop) (ht₀ : tEvt 0 = 0)
    (hg_cont : ContinuousOn gHatAv (Set.Ici 0))
    (hsol : ∀ k, IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
      (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) eAv (Set.Ico (tEvt k) (tEvt (k + 1))))
    (hH : |m.hStar| < c.beta) (hδ : |m.hStar * gamma0 - 1| ≤ δ) (hδ1 : δ < 1)
    (he : ∀ k, ∀ s ∈ Set.Ico (tEvt k) (tEvt (k + 1)), |eAv s| ≤ (c.sigma / c.beta) * |gHatAv s|)
    {tBar : ℝ} (ht : 0 ≤ tBar) :
    |gHatAv tBar| ≤
      Real.exp ((d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ))) *
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) * |gHatAv 0| := by
  have hpos : 0 < m.hStar * gamma0 := by linarith [(abs_le.mp hδ).1]
  let γtilde := riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0
  let r : ℝ → ℝ := fun s ↦ (d.amp ^ 2 * c.gain / d.omega) * |m.hStar * γtilde s|
  let Φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, r u
  let W : ℝ → ℝ := fun s ↦ Real.exp (-Φ s) * gHatAv s ^ 2
  let gRHS : ℝ → ℝ := fun s ↦
    -(d.amp ^ 2 / (2 * d.omega)) * c.gain * gHatAv s -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * eAv s -
      (d.amp ^ 2 / (2 * d.omega)) * m.hStar * c.gain * γtilde s * gHatAv s
  have hr_cont_ici : ContinuousOn r (Set.Ici 0) := by
    dsimp [r, γtilde]; simp only [riccatiErrExact_def, riccatiAvgExact_def]
    exact ContinuousOn.const_mul (ContinuousOn.abs (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
        (riccatiAvgDenom_pos hpos (div_pos c.omegaR_pos d.omega_pos) hs).ne')
        continuousOn_const))) _
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    ((Continuous.continuousOn Real.continuous_exp).comp
      (continuousOn_primitive_Ici hr_cont_ici).neg (fun _ _ ↦ Set.mem_univ _)).mul
      (ContinuousOn.pow hg_cont 2)
  let W' : ℝ → ℝ := fun s ↦ Real.exp (-Φ s) * (2 * gHatAv s * gRHS s - r s * gHatAv s ^ 2)
  have hWd : ∀ k, ∀ s ∈ Set.Ico (tEvt k) (tEvt (k + 1)),
      HasDerivWithinAt W (W' s) (Set.Ici s) s := fun k s hs ↦
    ((hasDerivWithinAt_exp_neg_integral (hr_cont_ici.mono Set.Icc_subset_Ici_self)
      ⟨(ht₀ ▸ ht_mono (Nat.zero_le k)).trans hs.1, hs.2⟩).mul
      ((((hsol k s hs).1.mono_of_mem_nhdsWithin (mem_nhdsWithin_Ici_of_Ico hs)).mono
        (fun _ hy ↦ hy)).pow 2)).congr_deriv (by dsimp [W', Φ]; ring)
  have hWle : ∀ k, ∀ s ∈ Set.Ico (tEvt k) (tEvt (k + 1)),
      W' s ≤ -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * W s := fun k s hs ↦ by
    have hbd := lyapunov_deriv_bound (a := d.amp) (gammaTilde := γtilde s)
      c.beta_pos hH.le (he k s hs) c.gain_pos d.omega_pos
    have hdiff : 2 * gHatAv s * gRHS s - r s * gHatAv s ^ 2 ≤
        -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * gHatAv s ^ 2 := by
      dsimp [gRHS, r]; linarith
    calc W' s ≤ Real.exp (-Φ s) * (-((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) *
          gHatAv s ^ 2) := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = -((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * W s := by dsimp [W]; ring
  have hbound := ODE.piecewise_le_mul_exp_of_hasDerivWithinAt ht_mono ht_top ht₀ hW_cont hWd hWle ht
  rw [show W 0 = gHatAv 0 ^ 2 by simp [W, Φ], sub_zero] at hbound
  have hsq : gHatAv tBar ^ 2 ≤ Real.exp (Φ tBar) *
      Real.exp (-2 * ((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) *
      gHatAv 0 ^ 2 := by
    have hW_eq : Real.exp (Φ tBar) * W tBar = gHatAv tBar ^ 2 := by
      dsimp [W]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← hW_eq, show Real.exp (Φ tBar) *
          Real.exp (-2 * ((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * tBar) *
          gHatAv 0 ^ 2 =
        Real.exp (Φ tBar) * (gHatAv 0 ^ 2 *
          Real.exp (-(((1 - c.sigma) * d.amp ^ 2 * c.gain / d.omega) * tBar))) by
        field_simp [d.omega_pos.ne']]
    exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
  rw [show (d.amp ^ 2 * c.gain / (2 * c.omegaR)) * (δ / (1 - δ)) =
      ((d.amp ^ 2 * c.gain / c.omegaR) * (δ / (1 - δ))) / 2 by ring]
  exact abs_le_prefactor_exp_of_sq_le (nonlinear_riccati_transient_integral_le hδ hδ1 ht) hsq

/-- Sharpness counterexample: for the nonlinear averaged system with `δ = 1 / 2 > 0`
(`H^* = 1`, `γ₀ = 1 / 2`, `a = 1`, `K = 1`, `ω = 1`, `ω_r = 1`, `σ = 1 / 10`, `β = 2`,
`e_av ≡ 0`), the exact trajectory satisfies
`|Ĝ_av(1 / 2)| > exp (-((1 - σ) * a^2 * K / (2 * ω)) * (1 / 2)) * |Ĝ_av(0)|`,
demonstrating that the Riccati transient pre-factor in `norm_gradAvg_le_of_nonlinear` cannot be
replaced by `1` when `Γ(0) ≠ 1 / H^*`. -/
theorem nonlinear_averaged_requires_riccati_prefactor :
    ∃ (m : ExtremumMap) (d : DitherSignal) (c : NewtonController)
      (gHatAv θtildeAv : ℝ → ℝ) (gamma0 δ : ℝ),
      |m.hStar| < c.beta ∧ |m.hStar * gamma0 - 1| ≤ δ ∧ δ < 1 ∧
      IsNonlinearAveragedSolOn m d c gHatAv θtildeAv
        (riccatiErrExact m.hStar (c.omegaR / d.omega) gamma0) 0 (Set.Ici 0) ∧
      Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * (1 / 2)) * |gHatAv 0| <
        |gHatAv (1 / 2)| := by
  let m : ExtremumMap := ⟨0, 0, 1, one_ne_zero⟩
  let d : DitherSignal := ⟨1, 1, zero_lt_one, zero_lt_one⟩
  let c : NewtonController :=
    ⟨1, 1, 1 / 10, 2, zero_lt_one, zero_lt_one, by norm_num, by norm_num, by norm_num⟩
  let gHatAv : ℝ → ℝ := fun tBar ↦ Real.sqrt (2 / (1 + Real.exp tBar))
  let θtildeAv : ℝ → ℝ := fun tBar ↦ 2 * Real.sqrt (2 / (1 + Real.exp tBar))
  refine ⟨m, d, c, gHatAv, θtildeAv, 1 / 2, 1 / 2,
    by norm_num [m, c], by norm_num [m], by norm_num, ?_, ?_⟩
  · intro tBar htBar
    have hpos_den : 0 < 1 + Real.exp tBar := by positivity
    have hpos_frac : 0 < 2 / (1 + Real.exp tBar) := by positivity
    have hg_d : HasDerivAt gHatAv
        ((-(Real.exp tBar / (1 + Real.exp tBar)) / 2) * gHatAv tBar) tBar := by
      have hden_d : HasDerivAt (fun x ↦ 1 + Real.exp x) (Real.exp tBar) tBar :=
        (Real.hasDerivAt_exp tBar).const_add 1
      refine (((hasDerivAt_const tBar (2 : ℝ)).div hden_d hpos_den.ne').sqrt
        hpos_frac.ne').congr_deriv ?_
      dsimp [gHatAv]; set s := Real.sqrt (2 / (1 + Real.exp tBar))
      have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos_frac).ne'
      rw [zero_mul, zero_sub, ← mul_left_inj' hs_ne]
      calc (-(2 * Real.exp tBar) / (1 + Real.exp tBar) ^ 2 / (2 * s)) * s
          = (-(2 * Real.exp tBar) / (1 + Real.exp tBar) ^ 2 / 2) * (s / s) := by ring
        _ = (-(Real.exp tBar / (1 + Real.exp tBar)) / 2) * (s * s) := by
            rw [div_self hs_ne, mul_one, Real.mul_self_sqrt hpos_frac.le]; field_simp [hpos_den.ne']
        _ = (-(Real.exp tBar / (1 + Real.exp tBar)) / 2) * s * s := by ring
    have hγ_eq : 1 + riccatiErrExact m.hStar (c.omegaR / d.omega) (1 / 2) tBar =
        Real.exp tBar / (1 + Real.exp tBar) := by
      rw [riccatiErrExact_eq, riccatiAvgExact_eq]
      dsimp [m, d, c]
      simp only [div_one, one_mul]
      rw [show 1 + (1 : ℝ) / 2 * (Real.exp tBar - 1) = (1 + Real.exp tBar) / 2 by ring]
      field_simp [hpos_den.ne']; ring
    refine ⟨hg_d.hasDerivWithinAt.congr_deriv ?_,
      (hg_d.const_mul 2).hasDerivWithinAt.congr_deriv ?_,
      (hasDerivAt_riccatiErrExact (hStar := m.hStar) (omegaR := c.omegaR / d.omega)
        (gamma0 := 1 / 2) (by norm_num [m]) (by norm_num [d, c]) htBar).hasDerivWithinAt⟩
    · simp only [m, d, c, Pi.zero_apply]
      rw [show -(1 ^ 2 / (2 * 1)) * 1 * gHatAv tBar - 1 ^ 2 / (2 * 1) * 1 * 1 * 0 -
          1 ^ 2 / (2 * 1) * 1 * 1 * riccatiErrExact 1 (1 / 1) (1 / 2) tBar * gHatAv tBar =
          -((1 + riccatiErrExact 1 (1 / 1) (1 / 2) tBar) / 2) * gHatAv tBar by ring, hγ_eq]; ring
    · simp only [θtildeAv, m, d, c, Pi.zero_apply]
      rw [show -(1 ^ 2 / (2 * 1)) * 1 * (2 * gHatAv tBar) - 1 / 1 * 1 * 0 -
          1 ^ 2 / (2 * 1) * 1 * 1 * riccatiErrExact 1 (1 / 1) (1 / 2) tBar * (2 * gHatAv tBar) =
          2 * (-((1 + riccatiErrExact 1 (1 / 1) (1 / 2) tBar) / 2) * gHatAv tBar) by ring,
        hγ_eq]; ring
  · rw [show |gHatAv 0| = 1 by dsimp [gHatAv]; norm_num, mul_one]
    have hg_gt : 18 / 25 ≤ gHatAv (1 / 2) ^ 2 := by
      have hexp_quarter : Real.exp (1 / 4) ≤ 4 / 3 := by
        have h := Real.add_one_le_exp (-1 / 4 : ℝ)
        rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg] at h
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4)
          (by linarith : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹)
      have hexp_half : Real.exp (1 / 2) ≤ 16 / 9 := by
        rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 4)]
      dsimp [gHatAv]; rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]; linarith
    have hexp_bound :
        Real.exp (-((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * (1 / 2)) ^ 2 <
          18 / 25 := by
      rw [show -((1 - c.sigma) * d.amp ^ 2 * c.gain / (2 * d.omega)) * (1 / 2) = -(9 / 40 : ℝ)
          from by dsimp [d, c]; norm_num,
        ← Real.exp_nat_mul, show (2 : ℕ) * -(9 / 40 : ℝ) = -(9 / 20 : ℝ) by norm_num, Real.exp_neg]
      have hinv := inv_strictAnti₀ (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (9 / 20 : ℝ) ≠ 0)] :
          (29 / 20 : ℝ) < Real.exp (9 / 20))
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; exact hexp_bound.trans_le hg_gt)

/-- Benchmark instantiation of `norm_gradAvg_le_of_nonlinear` on the paper's simulation
parameters (`H^* = -0.15`, `a = 0.1`, `ω = 3`, `K = 18`, `ω_r = 1`, `σ = 0.9`, `β = 1`,
`Γ(0) = -0.1`, `δ = 197 / 200 < 1`). -/
theorem benchmark_nonlinear_gradAvg_decay {gHatAv θtildeAv eAv : ℝ → ℝ}
    (hsol : IsNonlinearAveragedSolOn benchmarkExtremumMap benchmarkDitherSignal
      benchmarkNewtonController gHatAv θtildeAv
      (riccatiErrExact benchmarkExtremumMap.hStar
        (benchmarkNewtonController.omegaR / benchmarkDitherSignal.omega) (-1 / 10))
      eAv (Set.Ici 0))
    (he : ∀ s ∈ Set.Ici 0,
      |eAv s| ≤ (benchmarkNewtonController.sigma / benchmarkNewtonController.beta) * |gHatAv s|)
    {tBar : ℝ} (ht : 0 ≤ tBar) :
    |gHatAv tBar| ≤
      Real.exp ((benchmarkDitherSignal.amp ^ 2 * benchmarkNewtonController.gain /
        (2 * benchmarkNewtonController.omegaR)) * ((197 / 200) / (1 - 197 / 200))) *
        Real.exp (-((1 - benchmarkNewtonController.sigma) * benchmarkDitherSignal.amp ^ 2 *
          benchmarkNewtonController.gain / (2 * benchmarkDitherSignal.omega)) * tBar) *
        |gHatAv 0| :=
  norm_gradAvg_le_of_nonlinear hsol instIsNewtonWellPosedBenchmark.beta_gt_abs_hStar
    (by simp only [benchmarkExtremumMap_hStar]; norm_num) (by norm_num) he ht

end Papers.arxiv_2502_00930
