module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.Errata
public import Papers.arxiv_2509_17909.FractionalStockwellTauberian

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Errata Counterexamples for `arXiv:2509.17909v1`

This module formalizes Counterexamples 7, 8, 9, and 10 for Snježana Maksimović, *Asymptotic
results for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`), under standard Lean axioms.

## Main declarations

* **Counterexample 7 (Theorem 3.2 `\label{te1}`, lines 274–324)**:
  `erratum_te1_r_pos_forces_zero`, `erratum_te1_delta_contradicts_bound`,
  `erratum_te1_proof_kernel_tendsto_zero`, `erratum_te1_eps_eps_forces_zero`,
  `erratum_te1_repaired_nonvacuous_and_eps_eps_fails` — hypothesis `(ii)` with `|x|^r`
  (`r ≥ 1`) forces `frstDist α g f 0 (ε * ξ) = 0`, the proof's scaled kernel at `c₂ ε² ξ`
  tends to `0` as `ε → 0⁺`, any distribution satisfying the literal `(ε * x, ε * ξ)` scaling
  is forced to have Lizorkin limit `u = 0`, and on a concrete nonzero witness (`α = π / 2`,
  `f₀ = t₊²`, `m = 2`, `g₀ = M_{-1} h₀'''`) the repaired `(ε * x, ξ / ε)` hypotheses hold
  whereas literal `(ε * x, ε * ξ)` violates the Tauberian bound along `(1, ε⁻²)`.
* **Counterexample 8 (Theorem 4.7 `\label{te4}`, lines 445–457)**: `erratum_te4_delta_lhs_eq`,
  `erratum_te4_delta_rhs_eq`, `erratum_te4_phase_ne_one`, `erratum_te4_counterexample`,
  `erratum_te4_witnesses` — at `α = π / 4`, `f = u = delta 0`, `x = ξ = 1`, the stated RHS
  carries an extraneous phase factor `exp (i (√2 - 1)) ≠ 1`.
* **Counterexample 9 (Missing modulation in `\eqref{rez1}` and Theorem 4.6 `\label{te3}`,
  lines 232–234, 426–444)**: `erratum_rez1_te3_missing_modulation` — even on `𝓢'(ℝ, ℂ)` at
  `α = π / 4` (`c₂ = √2 ≠ 1`), for `f = u = heavisideReal` and a smooth bump supported in
  `[1/10, 1/5]`, the normalized limits involve `M_{c₂⁻¹ - 1} u` rather than `u`.
* **Counterexample 10 (Failure of Lemma 2.1 `\label{l1}` at `+∞`, Remark lines 326–328)**:
  `erratum_lemma_2_1_atTop_fails` — for `c = 1` and `f = volume.toTemperedDistribution`,
  `e^{i (λ x)² / 2} f(λ x)` tends to `0 ≠ √π = f gaussianOne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Counterexample 7: Theorem 3.2 (`\label{te1}`, lines 274–296) -/

/-- **Refutation of Theorem 3.2, Part 1**: for `Real.sin α ≠ 0`, the literal
factor `|x|^r` with `r ≥ 1` in Eq. `\eqref{ogranicuvanje11a}` (line 289) forces
`S_g^α f (0, ε ξ) = 0`. -/
theorem erratum_te1_r_pos_forces_zero {α : ℝ} (_hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ} {r : ℕ} (hr : 1 ≤ r) {C s ε₀ : ℝ}
    (hbound : ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
      ‖Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α g f (ε * x) (ε * ξ) / (((ε ^ m * L ε : ℝ) : ℂ))‖ ≤
        C * (|ξ| + |ξ|⁻¹) ^ (-s) * |x| ^ r)
    {ξ ε : ℝ} (hξ : ξ ≠ 0) (hε0 : 0 < ε) (hε1 : ε ≤ ε₀) (hL : L ε ≠ 0) :
    frstDist α g f 0 (ε * ξ) = 0 := by
  have hb := hbound 0 ξ ε hξ hε0 hε1
  rw [mul_zero, abs_zero, zero_pow (by omega), mul_zero] at hb
  have hnorm_zero : ‖Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
      frstDist α g f 0 (ε * ξ) / (((ε ^ m * L ε : ℝ) : ℂ))‖ = 0 :=
    le_antisymm hb (norm_nonneg _)
  rw [norm_div, norm_mul,
    show -Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ) =
      Complex.I * ((-(frftCot α * (ε * ξ) ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul, div_eq_zero_iff] at hnorm_zero
  rcases hnorm_zero with hnum | hden
  · exact norm_eq_zero.mp hnum
  · exfalso
    rw [norm_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero] at hden
    rcases hden with hpow | hL0
    · exact (Real.rpow_pos_of_pos hε0 m).ne' hpow
    · exact hL hL0

/-- For `Real.sin α ≠ 0`, `f = delta 0`, and any `g` with `g 0 ≠ 0` (such as `gaussianOne` or
`lizorkinBumpCenterPos`), `S_g^α (delta 0) (0, ε ξ) ≠ 0`, violating
Eq. `\eqref{ogranicuvanje11a}`. -/
theorem erratum_te1_delta_contradicts_bound (α : ℝ) (_hsin : Real.sin α ≠ 0) {g : 𝓢(ℝ, ℂ)}
    (hg0 : g 0 ≠ 0) {ξ ε : ℝ} (hξ : ξ ≠ 0) (hε : ε ≠ 0) :
    frstDist α g (TemperedDistribution.delta (0 : ℝ)) 0 (ε * ξ) ≠ 0 := by
  rw [frstDist_def, TemperedDistribution.delta_apply, frstTestSchwartz_apply, frstKernel_def,
    frftKernel_def]
  simp only [sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  refine mul_ne_zero (mul_ne_zero ?_ (star_ne_zero.mpr hg0)) ?_
  · exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (mul_ne_zero hε hξ))
  · exact mul_ne_zero (frftConst_ne_zero_all α) (Complex.exp_ne_zero _)

/-- **Refutation of Theorem 3.2, Part 2**: for `Real.sin α ≠ 0`, in line 308 of
the proof the scaled kernel
`stockwellFun (dilateFun (frftCsc α)⁻¹ ψ) (conjSchwartz φ) x (frftCsc α * ε² * ξ)` converges to `0`
as `ε → 0⁺` for every `φ, ψ ∈ 𝓢(ℝ, ℂ)`, `x, ξ ∈ ℝ`. -/
theorem erratum_te1_proof_kernel_tendsto_zero (α : ℝ) (_hsin : Real.sin α ≠ 0)
    (φ ψ : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        stockwellFun (dilateFun (frftCsc α)⁻¹ ψ) (conjSchwartz φ) x (frftCsc α * ε ^ 2 * ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let M : ℝ := (|frftCsc α * ξ| / Real.sqrt (2 * Real.pi)) *
    (SchwartzMap.seminorm ℂ 0 0 ψ * ∫ t : ℝ, ‖φ t‖)
  have hbound : ∀ ε : ℝ,
      ‖stockwellFun (dilateFun (frftCsc α)⁻¹ ψ) (conjSchwartz φ) x (frftCsc α * ε ^ 2 * ξ)‖ ≤
        M * ε ^ 2 := fun ε ↦ by
    rw [stockwellFun_def, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    let η : ℝ := frftCsc α * ε ^ 2 * ξ
    have hint_le : ‖∫ t : ℝ, conjSchwartz φ t *
        star (dilateFun (frftCsc α)⁻¹ ψ (η * (t - x))) *
        Complex.exp (-Complex.I * (η : ℂ) * (t : ℂ))‖ ≤
        ∫ t : ℝ, SchwartzMap.seminorm ℂ 0 0 ψ * ‖φ t‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) (φ.integrable.norm.const_mul _)
        (.of_forall fun t ↦ ?_))
      change ‖conjSchwartz φ t * star (dilateFun (frftCsc α)⁻¹ ψ (η * (t - x))) *
        Complex.exp (-Complex.I * (η : ℂ) * (t : ℂ))‖ ≤ _
      rw [norm_mul, norm_mul, conjSchwartz_apply, norm_star, norm_star, dilateFun_apply,
        show -Complex.I * (η : ℂ) * (t : ℂ) = Complex.I * ((-η * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one, mul_comm ‖φ t‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using ψ.le_seminorm' ℂ 0 0 ((frftCsc α)⁻¹ * (η * (t - x)))
    rw [integral_const_mul] at hint_le
    have habs_eq : |η| = |frftCsc α * ξ| * ε ^ 2 := by
      dsimp [η]
      rw [show frftCsc α * ε ^ 2 * ξ = (frftCsc α * ξ) * ε ^ 2 by ring, abs_mul,
        abs_of_nonneg (sq_nonneg ε)]
    calc |η| / Real.sqrt (2 * Real.pi) * ‖∫ t : ℝ, _‖
        ≤ (|frftCsc α * ξ| * ε ^ 2 / Real.sqrt (2 * Real.pi)) *
            (SchwartzMap.seminorm ℂ 0 0 ψ * ∫ t : ℝ, ‖φ t‖) := by rw [habs_eq]; gcongr
      _ = M * ε ^ 2 := by dsimp [M]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ norm_nonneg _) hbound
  have hlim : Tendsto (fun ε : ℝ ↦ M * ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (M * 0 ^ 2)) :=
    (continuous_const.mul (continuous_pow 2) |>.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  simpa using hlim

/-! ### 2. Counterexample 8: Theorem 4.7 (`\label{te4}`, lines 445–457) -/

/-- Exact evaluation of the LHS of Theorem 4.7 at `f = delta 0`, `x = 1`,
`ξ = 1`, for every `α : ℝ` (`Real.sin α ≠ 0`), `g : 𝓢(ℝ, ℂ)`, and `ε > 0`. -/
theorem erratum_te4_delta_lhs_eq (α : ℝ) (_hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    Complex.exp (Complex.I * ((frftCot α * (ε * 1) ^ 2 / 2 -
        frftCsc α * ε ^ 2 * 1 * 1 : ℝ) : ℂ)) *
      frwtKernelDist α
        (modulateCLM (frftCsc α)
          (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
        (TemperedDistribution.delta (0 : ℝ)) (ε * 1) (1 / (ε * 1)) =
      ((Real.sqrt ε : ℝ) : ℂ) * star (g (-1)) := by
  have hξ_pos : 0 < 1 / (ε * 1) := by positivity
  rw [frwtKernelDist_def, TemperedDistribution.delta_apply,
    frwtKernelSchwartz_apply_of_pos α _ (ε * 1) hξ_pos 0]
  simp only [mul_one, one_div, zero_sub, div_inv_eq_mul, modulateCLM_apply, modulateFun_apply,
    dilateCLM_apply, dilateFun_apply, chirpFun_apply]
  have harg : (ε ^ 2)⁻¹ * (-ε * ε) = -1 := by field_simp [hε.ne']
  rw [harg, Real.sqrt_inv, inv_inv, star_mul', ← starRingEnd_apply, ← Complex.exp_conj]
  have hconj :
      Complex.exp ((starRingEnd ℂ) (Complex.I * (frftCsc α : ℂ) * ((-ε * ε : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((frftCsc α * ε ^ 2 : ℝ) : ℂ)) := by
    congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  have hc0 : Complex.exp (Complex.I * (frftCot α : ℂ) * (0 : ℝ) ^ 2 / 2) = 1 := by simp
  rw [hconj, hc0, mul_one, Complex.ofReal_neg]
  calc Complex.exp (Complex.I * ((frftCot α * ε ^ 2 / 2 - frftCsc α * ε ^ 2 : ℝ) : ℂ)) *
        ((Real.sqrt ε : ℂ) * (Complex.exp (Complex.I * ((frftCsc α * ε ^ 2 : ℝ) : ℂ)) *
          star (g (-1))) * Complex.exp (Complex.I * -(frftCot α : ℂ) * (ε : ℂ) ^ 2 / 2))
      = (Real.sqrt ε : ℂ) * star (g (-1)) *
          (Complex.exp (Complex.I * ((frftCot α * ε ^ 2 / 2 - frftCsc α * ε ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((frftCsc α * ε ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * -(frftCot α : ℂ) * (ε : ℂ) ^ 2 / 2)) := by ring
    _ = (Real.sqrt ε : ℂ) * star (g (-1)) := by
          rw [← Complex.exp_add, ← Complex.exp_add,
            show Complex.I * ((frftCot α * ε ^ 2 / 2 - frftCsc α * ε ^ 2 : ℝ) : ℂ) +
              Complex.I * ((frftCsc α * ε ^ 2 : ℝ) : ℂ) +
              Complex.I * -(frftCot α : ℂ) * (ε : ℂ) ^ 2 / 2 = 0 by push_cast; ring,
            Complex.exp_zero, mul_one]

/-- Exact evaluation of the paper's RHS of Theorem 4.7 at `α = π / 4`,
`u = delta 0`, `m = -1`, `L = 1`, `x = 1`, `ξ = 1`, divided by `ε^{1/2}`. -/
theorem erratum_te4_delta_rhs_eq (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    (((ε ^ ((-1 : ℝ) + 3 / 2) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
      ((((ε ^ ((-1 : ℝ) + 3 / 2) / (frftCsc (Real.pi / 4)) ^ ((-1 : ℝ) + 1 / 2)) * 1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((1 * 1 * (frftCsc (Real.pi / 4) - 1) : ℝ) : ℂ)) *
        waveletDist g (TemperedDistribution.delta (0 : ℝ))
          (1 * frftCsc (Real.pi / 4)) (frftCsc (Real.pi / 4) / 1)) =
      Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * star (g (-1)) := by
  have hc2 : frftCsc (Real.pi / 4) = Real.sqrt 2 := by
    rw [frftCsc_def, Real.sin_pi_div_four]
    calc (Real.sqrt 2 / 2)⁻¹ = 2 / Real.sqrt 2 := by ring
      _ = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 := by field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hc2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [one_mul, div_one, waveletDist_def, TemperedDistribution.delta_apply]
  rw [hc2, waveletTestSchwartz_apply_of_pos g (Real.sqrt 2) hc2_pos 0,
    show (0 - Real.sqrt 2) / Real.sqrt 2 = -1 by field_simp [hc2_pos.ne']; ring]
  rw [show (-1 : ℝ) + 3 / 2 = 1 / 2 by norm_num,
    show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hc2_pos.le, div_inv_eq_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc (((Real.sqrt ε * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt ε * Real.sqrt (Real.sqrt 2) * 1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) *
          ((((Real.sqrt (Real.sqrt 2))⁻¹ : ℝ) : ℂ) * star (g (-1)))))
      = (((Real.sqrt ε)⁻¹ * Real.sqrt ε *
          (Real.sqrt (Real.sqrt 2) * (Real.sqrt (Real.sqrt 2))⁻¹) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * star (g (-1)) := by
        push_cast; ring
    _ = Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * star (g (-1)) := by
        rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne',
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hc2_pos).ne', mul_one, Complex.ofReal_one, one_mul]

theorem erratum_te4_phase_ne_one :
    Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) ≠ 1 := by
  have hgt1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsin_pos : 0 < Real.sin (Real.sqrt 2 - 1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  intro h1
  have him := congrArg Complex.im h1
  have hexp_im : (Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ))).im =
      Real.sin (Real.sqrt 2 - 1) := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  rw [hexp_im, Complex.one_im] at him
  exact hsin_pos.ne' him

/-- **Refutation of Theorem 4.7 (`\label{te4}`, lines 445–457)**: at `α = π / 4 ∈ (0, π / 2)`,
`f = u = delta 0`, `m = -1`, `L = 1`, `x = ξ = 1`, and any `g : 𝓢(ℝ, ℂ)` with `g (-1) ≠ 0`, the
normalized LHS converges to `star (g (-1))` whereas the paper's RHS carries the extraneous phase
factor `exp (i (√2 - 1)) ≠ 1`. -/
theorem erratum_te4_counterexample {g : 𝓢(ℝ, ℂ)} (hg : g (-1) ≠ 0) :
    Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        (((ε ^ ((-1 : ℝ) + 3 / 2) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((frftCot (Real.pi / 4) * (ε * 1) ^ 2 / 2 -
            frftCsc (Real.pi / 4) * ε ^ 2 * 1 * 1 : ℝ) : ℂ)) *
            frwtKernelDist (Real.pi / 4)
              (modulateCLM (frftCsc (Real.pi / 4))
                (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g))
              (TemperedDistribution.delta (0 : ℝ)) (ε * 1) (1 / (ε * 1)))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 (star (g (-1)))) ∧
      (∀ ε : ℝ, 0 < ε →
        (((ε ^ ((-1 : ℝ) + 3 / 2) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          ((((ε ^ ((-1 : ℝ) + 3 / 2) /
              (frftCsc (Real.pi / 4)) ^ ((-1 : ℝ) + 1 / 2)) * 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((1 * 1 * (frftCsc (Real.pi / 4) - 1) : ℝ) : ℂ)) *
            waveletDist g (TemperedDistribution.delta (0 : ℝ))
              (1 * frftCsc (Real.pi / 4)) (frftCsc (Real.pi / 4) / 1)) ≠
          star (g (-1))) := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε, ↓reduceDIte]
    rw [erratum_te4_delta_lhs_eq (Real.pi / 4) (by simp [Real.sin_pi_div_four]) g hε,
      show (-1 : ℝ) + 3 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, mul_one, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', Complex.ofReal_one, one_mul]
  · rw [erratum_te4_delta_rhs_eq g hε]
    intro heq
    have hphase : Complex.exp (Complex.I * ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * star (g (-1)) =
        1 * star (g (-1)) := by simpa using heq
    exact erratum_te4_phase_ne_one (mul_right_cancel₀ (star_ne_zero.mpr hg) hphase)

/-- Witness check for `erratum_te4_counterexample`: both `gaussianOne` and
`lizorkinBumpCenterPos` satisfy `g (-1) ≠ 0`. -/
theorem erratum_te4_witnesses :
    gaussianOne (-1) ≠ 0 ∧ (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) (-1) ≠ 0 :=
  ⟨by simp [gaussianOne_apply], lizorkinBumpCenterPos_apply_neg_one_ne_zero⟩

/-! ### 3. Counterexample 9: Missing modulation in `\eqref{rez1}` and `\label{te3}` -/

private def bumpRez1 : ContDiffBump (3 / 20 : ℝ) :=
  ⟨1 / 40, 1 / 20, by norm_num, by norm_num⟩

private def schwartzRez1 : 𝓢(ℝ, ℂ) :=
  (bumpRez1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bumpRez1.contDiff)

private def rezIntegral (a : ℝ) : ℂ :=
  ∫ s : ℝ, schwartzRez1 s * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))

private theorem bumpRez1_mem_Icc {t : ℝ} (ht : bumpRez1 t ≠ 0) :
    t ∈ Icc (1 / 10 : ℝ) (1 / 5) := by
  have hmem : t ∈ tsupport (bumpRez1 : ℝ → ℝ) := subset_closure (Function.mem_support.mpr ht)
  rw [bumpRez1.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  dsimp [bumpRez1] at hmem
  exact ⟨by linarith, by linarith⟩

private theorem rezIntegral_im_eq (a : ℝ) :
    (rezIntegral a).im = -∫ s : ℝ, bumpRez1 s * Real.sin (a * s) := by
  have hint : Integrable (fun s : ℝ ↦
      schwartzRez1 s * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))) volume :=
    (schwartzRez1.integrable (μ := volume)).norm.mono'
      (schwartzRez1.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (.of_forall fun s ↦ by
        rw [norm_mul, show -Complex.I * (a : ℂ) * (s : ℂ) =
          Complex.I * ((-a * s : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one])
  rw [rezIntegral, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  change ∫ s : ℝ, (schwartzRez1 s * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))).im = _
  have him : (fun s : ℝ ↦ (schwartzRez1 s * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))).im) =
      fun s : ℝ ↦ -(bumpRez1 s * Real.sin (a * s)) := by
    ext s
    have hexp : Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ)) =
        ((Real.cos (-a * s) : ℝ) : ℂ) + ((Real.sin (-a * s) : ℝ) : ℂ) * Complex.I := by
      rw [show -Complex.I * (a : ℂ) * (s : ℂ) = ((-a * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    change ((bumpRez1 s : ℂ) * Complex.exp (-Complex.I * (a : ℂ) * (s : ℂ))).im = _
    rw [hexp, neg_mul, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him, integral_neg]

/-- **Refutation of unshifted `\eqref{rez1}` and Theorem 4.6**: even on
`𝓢'(ℝ, ℂ)` at `α = π / 4` (`c₂ = √2 ≠ 1`), for `f = u = heavisideReal` (`m = 0, L = 1`) and a
nonnegative Schwartz bump `g` supported in `[1 / 10, 1 / 5]`, the limits at `(0, 1 / ε)` (FRST)
and `(0, ε)` (FRWT) involve `M_{c₂⁻¹ - 1} u` rather than `u`. -/
theorem erratum_rez1_te3_missing_modulation :
    let c₁ := frftCot (Real.pi / 4)
    let c₂ := frftCsc (Real.pi / 4)
    let u : 𝓢'(ℝ, ℂ) := TemperedDistribution.heavisideReal
    let uMod : 𝓢'(ℝ, ℂ) := TemperedDistribution.smulLeftCLM ℂ
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ))) u
    HasQuasiasymptoticAtZero u u 0 0 (fun _ ↦ 1) ∧
      ∃ g : 𝓢(ℝ, ℂ), g ≠ 0 ∧ (∀ t : ℝ, t ∉ Icc (1 / 10 : ℝ) (1 / 5) → g t = 0) ∧
        Tendsto (fun ε : ℝ ↦
          Complex.exp (-Complex.I * ((c₁ * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
            frstDist (Real.pi / 4) g u (ε * 0) (1 / ε))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / ((c₂ ^ (0 : ℝ) : ℝ) : ℂ) *
            stockwellDist g uMod (0 * c₂) (1 / c₂))) ∧
        Tendsto (fun ε : ℝ ↦ (((Real.sqrt ε : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((c₁ * (ε * 0) ^ 2 / 2 : ℝ) : ℂ)) *
            frwtKernelDist (Real.pi / 4) (modulateCLM c₂ g) u (ε * 0) (ε / 1)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((((c₂ ^ ((0 : ℝ) + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((0 * 1 * (c₂ - 1) : ℝ) : ℂ)) *
            waveletDist (modulateCLM 1 g) uMod (0 * c₂) (c₂ / 1))) ∧
        (stockwellDist g uMod (0 * c₂) (1 / c₂)).im ≠
          (stockwellDist g u (0 * c₂) (1 / c₂)).im ∧
        ((1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / ((c₂ ^ (0 : ℝ) : ℝ) : ℂ) *
          stockwellDist g uMod (0 * c₂) (1 / c₂)) ≠
          ((1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / ((c₂ ^ (0 : ℝ) : ℝ) : ℂ) *
            stockwellDist g u (0 * c₂) (1 / c₂)) ∧
        ((((c₂ ^ ((0 : ℝ) + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((0 * 1 * (c₂ - 1) : ℝ) : ℂ)) *
          waveletDist (modulateCLM 1 g) uMod (0 * c₂) (c₂ / 1)) ≠
          ((((c₂ ^ ((0 : ℝ) + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((0 * 1 * (c₂ - 1) : ℝ) : ℂ)) *
            waveletDist (modulateCLM 1 g) u (0 * c₂) (c₂ / 1)) := by
  intro c₁ c₂ u uMod
  have hc1 : c₁ = 1 := by simp [c₁, frftCot_def, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hc2 : c₂ = Real.sqrt 2 := by
    rw [show c₂ = frftCsc (Real.pi / 4) from rfl, frftCsc_def, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith
  have hc2_pos : 0 < c₂ := hc2.symm ▸ Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 1 < c₂ := hc2.symm ▸ (Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hlt2 : c₂ < 2 := hc2.symm ▸ by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hquasi : HasQuasiasymptoticAtZero u u 0 0 (fun _ ↦ 1) := by
    rw [hasQuasiasymptoticAtZero_iff]
    refine ⟨Asymptotics.isSlowlyVaryingAtZero_const one_pos, fun ψ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hshift0 : distShift 0 u = u := by ext φ; simp
    simp only [hε.ne', ↓reduceDIte, hshift0, distDilate_apply, abs_of_pos hε, Real.rpow_zero,
      one_mul, inv_one, Complex.ofReal_one, u, TemperedDistribution.heavisideReal_apply,
      dilateCLM_apply, dilateFun_apply]
    rw [MeasureTheory.integral_comp_mul_left_Ioi _ 0 (inv_pos.mpr hε), mul_zero, inv_inv,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
  have hnonpos : ∀ t : ℝ, t ≤ 0 → schwartzRez1 t = 0 := fun t ht ↦ by
    change (bumpRez1 t : ℂ) = 0
    by_contra hb; linarith [(bumpRez1_mem_Icc (Complex.ofReal_ne_zero.mp hb)).1]
  have hg_star : ∀ s : ℝ, star (schwartzRez1 s) = schwartzRez1 s := fun s ↦ by
    change star (bumpRez1 s : ℂ) = (bumpRez1 s : ℂ)
    exact Complex.conj_ofReal _
  have hfrftC : frftConst (Real.pi / 4) =
      (1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hs : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact eq_div_of_mul_eq hs (frftConst_mul_sqrt_two_pi (Real.pi / 4))
  have huMod : stockwellDist schwartzRez1 uMod (0 * c₂) (1 / c₂) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * rezIntegral c₂ := by
    rw [zero_mul, stockwellDist_def,
      show uMod = TemperedDistribution.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ))) u from rfl,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.heavisideReal_apply]
    have hsub : (fun t : ℝ ↦ SchwartzMap.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)))
        (stockwellTestSchwartz schwartzRez1 0 (1 / c₂)) t) =
        fun t : ℝ ↦ ((c₂⁻¹ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (schwartzRez1 (c₂⁻¹ * t) *
            Complex.exp (-Complex.I * (c₂ : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) := by
      ext t
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate (c₂⁻¹ - 1)),
        smul_eq_mul, stockwellTestSchwartz_apply, sub_zero, abs_of_pos (one_div_pos.mpr hc2_pos),
        one_div, hg_star, Complex.ofReal_div]
      have hexp : Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * ((c₂⁻¹ : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (-Complex.I * (c₂ : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hc2_pos.ne']; ring
      calc Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
            (((c₂⁻¹ : ℝ) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) * schwartzRez1 (c₂⁻¹ * t) *
              Complex.exp (-Complex.I * ((c₂⁻¹ : ℝ) : ℂ) * (t : ℂ)))
          = ((c₂⁻¹ : ℝ) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) * schwartzRez1 (c₂⁻¹ * t) *
              (Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * ((c₂⁻¹ : ℝ) : ℂ) * (t : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hsub t), integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)))
        0 (inv_pos.mpr hc2_pos),
      mul_zero, inv_inv, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul]),
      ← rezIntegral, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1; field_simp [hc2_pos.ne']
  have hu0 : stockwellDist schwartzRez1 u (0 * c₂) (1 / c₂) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * rezIntegral 1 := by
    rw [zero_mul, stockwellDist_def, TemperedDistribution.heavisideReal_apply]
    have hsub : (fun t : ℝ ↦ stockwellTestSchwartz schwartzRez1 0 (1 / c₂) t) =
        fun t : ℝ ↦ ((c₂⁻¹ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (schwartzRez1 (c₂⁻¹ * t) *
            Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) := by
      ext t
      rw [stockwellTestSchwartz_apply, sub_zero, abs_of_pos (one_div_pos.mpr hc2_pos), one_div,
        hg_star, Complex.ofReal_div]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hsub t), integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ)))
        0 (inv_pos.mpr hc2_pos),
      mul_zero, inv_inv, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul]),
      ← rezIntegral, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1; field_simp [hc2_pos.ne']
  have hwMod : (((c₂ ^ ((0 : ℝ) + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((0 * 1 * (c₂ - 1) : ℝ) : ℂ)) *
      waveletDist (modulateCLM 1 schwartzRez1) uMod (0 * c₂) (c₂ / 1) = rezIntegral c₂ := by
    simp only [zero_add, zero_mul, div_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    rw [← Real.sqrt_eq_rpow, waveletDist_def,
      show uMod = TemperedDistribution.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ))) u from rfl,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.heavisideReal_apply]
    have hsub : (fun t : ℝ ↦ SchwartzMap.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)))
        (waveletTestSchwartz (modulateCLM 1 schwartzRez1) 0 c₂) t) =
        fun t : ℝ ↦ (((Real.sqrt c₂)⁻¹ : ℝ) : ℂ) *
          (schwartzRez1 (c₂⁻¹ * t) *
            Complex.exp (-Complex.I * (c₂ : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) := by
      ext t
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate (c₂⁻¹ - 1)),
        smul_eq_mul, waveletTestSchwartz_apply_of_pos _ 0 hc2_pos t, sub_zero, div_eq_inv_mul,
        modulateCLM_apply, modulateFun_apply, star_mul', hg_star, ← starRingEnd_apply,
        ← Complex.exp_conj]
      have hc :
          Complex.exp ((starRingEnd ℂ) (Complex.I * ((1 : ℝ) : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((c₂⁻¹ * t : ℝ) : ℂ)) := by
        congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
      have hexp : Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * ((c₂⁻¹ * t : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (c₂ : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hc2_pos.ne']; ring
      rw [hc]
      calc Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
            ((((Real.sqrt c₂)⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * ((c₂⁻¹ * t : ℝ) : ℂ)) *
              schwartzRez1 (c₂⁻¹ * t))) = (((Real.sqrt c₂)⁻¹ : ℝ) : ℂ) *
            (schwartzRez1 (c₂⁻¹ * t) *
              (Complex.exp (Complex.I * ((c₂⁻¹ - 1 : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (-Complex.I * ((c₂⁻¹ * t : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hsub t), integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)))
        0 (inv_pos.mpr hc2_pos),
      mul_zero, inv_inv, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul]),
      ← rezIntegral, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hs : (Real.sqrt c₂)⁻¹ * (Real.sqrt c₂)⁻¹ * c₂ = 1 := by
      calc (Real.sqrt c₂)⁻¹ * (Real.sqrt c₂)⁻¹ * c₂
          = (Real.sqrt c₂ * Real.sqrt c₂)⁻¹ * c₂ := by ring
        _ = c₂⁻¹ * c₂ := by rw [Real.mul_self_sqrt hc2_pos.le]
        _ = 1 := inv_mul_cancel₀ hc2_pos.ne'
    rw [hs, Complex.ofReal_one, one_mul]
  have hw0 : (((c₂ ^ ((0 : ℝ) + 1 / 2) : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((0 * 1 * (c₂ - 1) : ℝ) : ℂ)) *
      waveletDist (modulateCLM 1 schwartzRez1) u (0 * c₂) (c₂ / 1) = rezIntegral 1 := by
    simp only [zero_add, zero_mul, div_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    rw [← Real.sqrt_eq_rpow, waveletDist_def, TemperedDistribution.heavisideReal_apply]
    have hsub : (fun t : ℝ ↦ waveletTestSchwartz (modulateCLM 1 schwartzRez1) 0 c₂ t) =
        fun t : ℝ ↦ (((Real.sqrt c₂)⁻¹ : ℝ) : ℂ) *
          (schwartzRez1 (c₂⁻¹ * t) *
            Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) := by
      ext t
      rw [waveletTestSchwartz_apply_of_pos _ 0 hc2_pos t, sub_zero, div_eq_inv_mul,
        modulateCLM_apply, modulateFun_apply, star_mul', hg_star, ← starRingEnd_apply,
        ← Complex.exp_conj]
      have hc :
          Complex.exp ((starRingEnd ℂ) (Complex.I * ((1 : ℝ) : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((c₂⁻¹ * t : ℝ) : ℂ)) := by
        congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hc]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hsub t), integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ)))
        0 (inv_pos.mpr hc2_pos),
      mul_zero, inv_inv, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul]),
      ← rezIntegral, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hs : (Real.sqrt c₂)⁻¹ * (Real.sqrt c₂)⁻¹ * c₂ = 1 := by
      calc (Real.sqrt c₂)⁻¹ * (Real.sqrt c₂)⁻¹ * c₂
          = (Real.sqrt c₂ * Real.sqrt c₂)⁻¹ * c₂ := by ring
        _ = c₂⁻¹ * c₂ := by rw [Real.mul_self_sqrt hc2_pos.le]
        _ = 1 := inv_mul_cancel₀ hc2_pos.ne'
    rw [hs, Complex.ofReal_one, one_mul]
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ s : ℝ, schwartzRez1 s *
      Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) * chirpFun c₁ (ε * s))
      (𝓝[>] (0 : ℝ)) (𝓝 (rezIntegral c₂)) := by
    rw [rezIntegral]
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ ‖schwartzRez1 s‖)
      (.of_forall fun ε ↦ Continuous.aestronglyMeasurable (by
        simp_rw [chirpFun_apply]
        have hc0 : Continuous (schwartzRez1 : ℝ → ℂ) := schwartzRez1.continuous
        fun_prop))
      (.of_forall fun ε ↦ .of_forall fun s ↦ by
        rw [norm_mul, norm_mul, norm_chirpFun, mul_one,
          show -Complex.I * (c₂ : ℂ) * (s : ℂ) = Complex.I * ((-c₂ * s : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one])
      schwartzRez1.integrable.norm (.of_forall fun s ↦ by
        simp_rw [chirpFun_apply]
        have hcont : Continuous fun ε : ℝ ↦
            Complex.exp (Complex.I * (c₁ : ℂ) * ((ε * s : ℝ) : ℂ) ^ 2 / 2) := by fun_prop
        have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using (tendsto_const_nhds (x := schwartzRez1 s *
          Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)))).mul ht)
  have him_ne : (rezIntegral c₂).im ≠ (rezIntegral 1).im := by
    rw [rezIntegral_im_eq, rezIntegral_im_eq]
    let d : ℝ → ℝ := fun s ↦ bumpRez1 s * (Real.sin (c₂ * s) - Real.sin s)
    have hint1 : Integrable (fun s : ℝ ↦ bumpRez1 s * Real.sin (c₂ * s)) volume :=
      (bumpRez1.continuous.mul (Real.continuous_sin.comp (continuous_const.mul
        continuous_id))).integrable_of_hasCompactSupport bumpRez1.hasCompactSupport.mul_right
    have hint2 : Integrable (fun s : ℝ ↦ bumpRez1 s * Real.sin s) volume :=
      (bumpRez1.continuous.mul Real.continuous_sin).integrable_of_hasCompactSupport
        bumpRez1.hasCompactSupport.mul_right
    have hint_d : Integrable d volume :=
      (bumpRez1.continuous.mul ((Real.continuous_sin.comp (continuous_const.mul
        continuous_id)).sub Real.continuous_sin)).integrable_of_hasCompactSupport
        bumpRez1.hasCompactSupport.mul_right
    have hpos : 0 < ∫ s : ℝ, d s := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun s ↦ by
        dsimp only [Pi.zero_apply, d]
        by_cases hs : bumpRez1 s = 0
        · simp [hs]
        · obtain ⟨hs1, hs2⟩ := bumpRez1_mem_Icc hs
          have hle : Real.sin s ≤ Real.sin (c₂ * s) :=
            Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
              ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_gt_three]⟩ (by nlinarith)
          exact mul_nonneg (bumpRez1.nonneg' s) (sub_nonneg.mpr hle)) hint_d]
      refine lt_of_lt_of_le
        (Metric.measure_ball_pos volume (3 / 20 : ℝ) (by norm_num : (0 : ℝ) < 1 / 40))
        (measure_mono fun s hs ↦ ?_)
      rw [Function.mem_support]
      have hb1 : bumpRez1 s = 1 := bumpRez1.one_of_mem_closedBall (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by dsimp [bumpRez1]; norm_num) hs))
      obtain ⟨hs1, hs2⟩ := bumpRez1_mem_Icc (by rw [hb1]; exact one_ne_zero)
      have hlt : Real.sin s < Real.sin (c₂ * s) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_gt_three]⟩ (by nlinarith)
      simp only [d, hb1, one_mul, sub_ne_zero]; exact hlt.ne'
    have heq_d : ∫ s : ℝ, d s =
        (∫ s : ℝ, bumpRez1 s * Real.sin (c₂ * s)) - ∫ s : ℝ, bumpRez1 s * Real.sin s := by
      simpa only [d, mul_sub] using integral_sub hint1 hint2
    intro him_eq
    simp only [one_mul] at him_eq
    linarith
  refine ⟨hquasi, schwartzRez1, fun h0 ↦ ?_, fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := congrFun (congrArg DFunLike.coe h0) (3 / 20 : ℝ)
    have hb : bumpRez1 (3 / 20 : ℝ) = 1 :=
      bumpRez1.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [bumpRez1]; norm_num))
    change (bumpRez1 (3 / 20 : ℝ) : ℂ) = 0 at h1
    rw [hb, Complex.ofReal_one] at h1; exact one_ne_zero h1
  · change (bumpRez1 t : ℂ) = 0
    by_contra hb; exact ht (bumpRez1_mem_Icc (Complex.ofReal_ne_zero.mp hb))
  · have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Complex.exp (-Complex.I * ((c₁ * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist (Real.pi / 4) schwartzRez1 u (ε * 0) (1 / ε) =
        ((1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) *
          ∫ s : ℝ, schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) *
            chirpFun c₁ (ε * s) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [u]
      rw [mul_zero, frstDist_def, TemperedDistribution.heavisideReal_apply, ← hfrftC]
      have hfun : (fun t : ℝ ↦ frstTestSchwartz (Real.pi / 4) schwartzRez1 0 (1 / ε) t) =
          fun t : ℝ ↦ (frftConst (Real.pi / 4) *
            Complex.exp (Complex.I * ((c₁ * (1 / ε) ^ 2 / 2 : ℝ) : ℂ))) *
            (((1 / ε : ℝ) : ℂ) * (schwartzRez1 ((1 / ε) * t) *
              Complex.exp (-Complex.I * (c₂ : ℂ) * (((1 / ε) * t : ℝ) : ℂ)) *
              chirpFun c₁ (ε * ((1 / ε) * t)))) := by
        ext t
        rw [frstTestSchwartz_apply, frstKernel_def, frftKernel_def, sub_zero,
          abs_of_pos (one_div_pos.mpr hε), hg_star, chirpFun_apply]
        have hexp : Complex.exp (Complex.I * ((c₁ * (1 / ε) ^ 2 / 2 : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (c₂ : ℂ) * (((1 / ε) * t : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (c₁ : ℂ) * ((ε * ((1 / ε) * t) : ℝ) : ℂ) ^ 2 / 2)) =
            Complex.exp (Complex.I * (((t ^ 2 + (1 / ε) ^ 2 : ℝ) / 2 * c₁ -
              t * (1 / ε) * c₂ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [hε.ne']; ring
        rw [← hexp]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hfun t), integral_const_mul,
        integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
          (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) *
            chirpFun c₁ (ε * s))
          0 (one_div_pos.mpr hε),
        one_div, mul_zero, inv_inv, Complex.real_smul,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul, zero_mul])]
      have hε_cancel : ((ε⁻¹ : ℝ) : ℂ) * ((ε : ℂ) * ∫ s : ℝ, schwartzRez1 s *
          Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) * chirpFun c₁ (ε * s)) =
          ∫ s : ℝ, schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) *
            chirpFun c₁ (ε * s) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one,
          one_mul]
      have hexp0 : Complex.exp (-Complex.I * ((c₁ * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c₁ * ε⁻¹ ^ 2 / 2 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
      rw [hε_cancel, ← mul_assoc, mul_left_comm _ (frftConst (Real.pi / 4)), hexp0, mul_one]
    rw [huMod, Real.rpow_zero, Complex.ofReal_one, div_one, ← mul_assoc, ← div_eq_mul_inv]
    exact (tendsto_const_nhds.mul hlim).congr' (EventuallyEq.symm heq)
  · have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0, (((Real.sqrt ε : ℝ)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((c₁ * (ε * 0) ^ 2 / 2 : ℝ) : ℂ)) *
          frwtKernelDist (Real.pi / 4) (modulateCLM c₂ schwartzRez1) u (ε * 0) (ε / 1)) =
        ∫ s : ℝ, schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) *
          chirpFun c₁ (ε * s) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [u]
      rw [mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, one_mul, div_one, frwtKernelDist_def,
        TemperedDistribution.heavisideReal_apply]
      have hfun : (fun t : ℝ ↦ frwtKernelSchwartz (Real.pi / 4)
            (modulateCLM c₂ schwartzRez1) 0 ε t) =
          fun t : ℝ ↦ (((Real.sqrt ε)⁻¹ : ℝ) : ℂ) * (schwartzRez1 (ε⁻¹ * t) *
            Complex.exp (-Complex.I * (c₂ : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)) *
            chirpFun c₁ (ε * (ε⁻¹ * t))) := by
        ext t
        rw [frwtKernelSchwartz_apply_of_pos _ _ 0 hε t, sub_zero, div_eq_inv_mul,
          modulateCLM_apply, modulateFun_apply, star_mul', hg_star, ← starRingEnd_apply,
          ← Complex.exp_conj, mul_inv_cancel_left₀ hε.ne']
        have hconj :
            Complex.exp ((starRingEnd ℂ) (Complex.I * (c₂ : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ))) =
            Complex.exp (-Complex.I * (c₂ : ℂ) * ((ε⁻¹ * t : ℝ) : ℂ)) := by
          congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
        have hc0 : chirpFun (-c₁) 0 = 1 := by simp [chirpFun_apply]
        rw [hconj, hc0, mul_one]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hfun t), integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi
          (fun s : ℝ ↦ schwartzRez1 s * Complex.exp (-Complex.I * (c₂ : ℂ) * (s : ℂ)) *
            chirpFun c₁ (ε * s))
          0 (inv_pos.mpr hε),
        mul_zero, inv_inv, Complex.real_smul, setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun s hs ↦ by rw [hnonpos s (not_lt.mp hs), zero_mul, zero_mul]),
        ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hs : (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ * ε = 1 := by
        calc (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ * ε
            = (Real.sqrt ε * Real.sqrt ε)⁻¹ * ε := by ring
          _ = ε⁻¹ * ε := by rw [Real.mul_self_sqrt hε.le]
          _ = 1 := inv_mul_cancel₀ hε.ne'
      rw [hs, Complex.ofReal_one, one_mul]
    rw [hwMod]
    exact hlim.congr' (EventuallyEq.symm heq)
  · rw [huMod, hu0, ← Complex.ofReal_inv]
    intro heq
    simp only [Complex.im_ofReal_mul] at heq
    exact him_ne (mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') heq)
  · rw [huMod, hu0]
    intro heq
    have hfac : (1 - Complex.I * (c₁ : ℂ)) ^ (1 / 2 : ℂ) / ((c₂ ^ (0 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc2_pos _).ne')
      rw [Complex.cpow_ne_zero_iff]; left
      intro h0; have hre := congrArg Complex.re h0; simp [Complex.mul_re] at hre
    have hst := mul_left_cancel₀ hfac heq
    rw [← Complex.ofReal_inv] at hst
    have him := congrArg Complex.im hst
    simp only [Complex.im_ofReal_mul] at him
    exact him_ne (mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') him)
  · rw [hwMod, hw0]
    intro heq; exact him_ne (congrArg Complex.im heq)

/-! ### 4. Counterexample 10: Failure of Lemma 2.1 at `+∞` -/

/-- **Refutation of Lemma 2.1 at `+∞` (Remark, lines 326–328)**: for `c = 1 ≠ 0`
and `f = volume.toTemperedDistribution`, `HasQuasiasymptoticAtTop f f 0 (fun _ ↦ 1)` holds,
whereas pairing `e^{i (λ x)² / 2} f(λ x)` with `gaussianOne` tends to `0 ≠ √π = f gaussianOne`
as `λ → +∞`, and `e^{i x² / 2} f` does not share the quasiasymptotics at `+∞`. -/
theorem erratum_lemma_2_1_atTop_fails :
    let f : 𝓢'(ℝ, ℂ) := volume.toTemperedDistribution
    HasQuasiasymptoticAtTop f f 0 (fun _ ↦ 1) ∧
      f gaussianOne = (Real.sqrt Real.pi : ℂ) ∧ f gaussianOne ≠ 0 ∧
      Tendsto (fun lam : ℝ ↦ if hlam : lam = 0 then 0 else
        (((lam ^ (0 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
          TemperedDistribution.smulLeftCLM ℂ (chirpFun (1 * lam ^ 2))
            (distDilate lam hlam f) gaussianOne) atTop (𝓝 0) ∧
      ¬ HasQuasiasymptoticAtTop (TemperedDistribution.smulLeftCLM ℂ (chirpFun 1) f) f 0
        (fun _ ↦ 1) := by
  intro f
  have hdil : ∀ {lam : ℝ} (hlam : 0 < lam) (ψ : 𝓢(ℝ, ℂ)),
      distDilate lam hlam.ne' f ψ = f ψ := by
    intro lam hlam ψ
    dsimp only [f]
    rw [distDilate_apply, Measure.toTemperedDistribution_apply volume, abs_of_pos hlam]
    simp_rw [dilateCLM_apply, dilateFun_apply]
    rw [Measure.integral_comp_mul_left (ψ : ℝ → ℂ) lam⁻¹]
    simp [abs_of_pos hlam, Complex.real_smul, hlam.ne']
  have hq : HasQuasiasymptoticAtTop f f 0 (fun _ ↦ 1) := by
    rw [hasQuasiasymptoticAtTop_iff]
    refine ⟨Asymptotics.isSlowlyVarying_const one_pos, fun ψ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp [hlam.ne', hdil hlam]
  have hfg : f gaussianOne = (Real.sqrt Real.pi : ℂ) := by
    dsimp only [f]
    rw [Measure.toTemperedDistribution_apply volume]
    have hint : (fun t : ℝ ↦ gaussianOne t) = fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2) :=
      funext fun t ↦ by simp [gaussianOne_apply]
    rw [hint, integral_gaussian_complex (by norm_num : (0 : ℂ).re < (1 : ℂ).re), div_one,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hfg_ne : f gaussianOne ≠ 0 := by
    rw [hfg]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim0 : Tendsto (fun lam : ℝ ↦ if hlam : lam = 0 then 0 else
      (((lam ^ (0 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (1 * lam ^ 2))
          (distDilate lam hlam f) gaussianOne) atTop (𝓝 0) := by
    have hev : ∀ᶠ lam : ℝ in atTop,
        ‖if hlam : lam = 0 then 0 else
          (((lam ^ (0 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
            TemperedDistribution.smulLeftCLM ℂ (chirpFun (1 * lam ^ 2))
              (distDilate lam hlam f) gaussianOne‖ ≤ Real.sqrt (2 * Real.pi) / lam := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      simp only [hlam.ne', ↓reduceDIte, Real.rpow_zero, mul_one, inv_one, Complex.ofReal_one,
        one_mul, TemperedDistribution.smulLeftCLM_apply_apply, hdil hlam]
      dsimp only [f]
      rw [Measure.toTemperedDistribution_apply volume]
      let b : ℂ := 1 - Complex.I * ((lam ^ 2 / 2 : ℝ) : ℂ)
      have hb : 0 < b.re := by
        simp only [b, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        norm_num
      have hint : (fun t : ℝ ↦ SchwartzMap.smulLeftCLM ℂ (chirpFun (lam ^ 2)) gaussianOne t) =
          fun t : ℝ ↦ Complex.exp (-b * (t : ℂ) ^ 2) := funext fun t ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpFun _), smul_eq_mul,
          chirpFun_apply, gaussianOne_apply, ← Complex.exp_add]
        congr 1; simp only [b]; push_cast; ring
      rw [hint, integral_gaussian_complex hb, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have him : lam ^ 2 / 2 ≤ ‖b‖ := by
        calc lam ^ 2 / 2 = |b.im| := by
              simp only [b, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re,
                Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
                zero_sub, abs_neg]
              rw [abs_of_pos (by positivity)]
          _ ≤ ‖b‖ := Complex.abs_im_le_norm b
      have hbd : Real.pi / ‖b‖ ≤ 2 * Real.pi / lam ^ 2 := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) him) (sq_pos_of_pos hlam)]
        nlinarith [Real.pi_pos]
      calc Real.sqrt (Real.pi / ‖b‖) ≤ Real.sqrt (2 * Real.pi / lam ^ 2) := Real.sqrt_le_sqrt hbd
        _ = Real.sqrt (2 * Real.pi) / lam := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hlam.le]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id) (.of_forall fun _ ↦ norm_nonneg _) hev
  refine ⟨hq, hfg, hfg_ne, hlim0, fun hbad ↦ hfg_ne ?_⟩
  have hlim1 := (hasQuasiasymptoticAtTop_iff _ _ _ _).mp hbad |>.2 gaussianOne
  have hlim1' : Tendsto (fun lam : ℝ ↦ if hlam : lam = 0 then 0 else
      (((lam ^ (0 : ℝ) * 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        TemperedDistribution.smulLeftCLM ℂ (chirpFun (1 * lam ^ 2))
          (distDilate lam hlam f) gaussianOne) atTop (𝓝 (f gaussianOne)) :=
    hlim1.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      simp only [hlam.ne', ↓reduceDIte]
      rw [distDilate_smulLeftCLM_chirp 1 hlam.ne' f gaussianOne])
  exact tendsto_nhds_unique hlim1' hlim0

/-! ### 5. Collapse and refutation of `(ε x, ε ξ)` scaling in Theorem 3.2 -/

/-- **Collapse of literal `(ε * x, ε * ξ)` scaling in Theorem 3.2**:
whenever `f : 𝓢'(ℝ, ℂ)` has Lizorkin quasiasymptotic `u` at `0⁺` of degree `m` with respect to
a measurable slowly varying function `L`, and satisfies the Tauberian polynomial bound under
the paper's `(ε * x, ε * ξ)` scaling for some `g ≠ 0` and `Real.sin α ≠ 0`, the `ε²` Jacobian
factor forces **`u = 0` identically**. -/
theorem erratum_te1_eps_eps_forces_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) {f : 𝓢'(ℝ, ℂ)} {m : ℝ} {L : ℝ → ℝ}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (hu : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L)
    (h_bd : ∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
      ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
        ‖(((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * x) (ε * ξ)‖ ≤
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) :
    u = 0 := by
  have hu_chirp := (lemma_2_1_toLizorkin_iff hL_meas (frftCot α)).mp hu
  rw [hasLizorkinQuasiasymptoticAtZero_iff] at hu_chirp
  obtain ⟨hL_sv, hu_lim⟩ := hu_chirp
  obtain ⟨ψ, hψ, hadm⟩ := exists_synthesisWindow_of_ne_zero hsin hg
  obtain ⟨r, s, hs, ε₀, hε₀_pos, C, hC0, hbd⟩ := h_bd
  obtain ⟨ε₁, hε₁_pos, hL_pos_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hL_sv.eventually_pos
  let ε_min : ℝ := min ε₀ (min ε₁ 1)
  have hε_min_pos : 0 < ε_min := lt_min hε₀_pos (lt_min hε₁_pos zero_lt_one)
  let T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ := scaledChirpLizorkin α f m L
  let c_adm : ℂ := (((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
    frftConst (-α)
  ext φ
  let F_ε : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if _hε : ε = 0 then 0
    else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
      frstDist α g f (ε * p.1) (ε * p.2)
  have hF_meas (ε : ℝ) (hε : 0 < ε) : AEStronglyMeasurable (F_ε ε) volume :=
    (aestronglyMeasurable_frstDist_scaled hsin (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) g f ε
      hε.ne').congr (.of_forall fun p ↦ by simp [F_ε, hε.ne'])
  obtain ⟨I, C_ψ, hbd_ψ⟩ := norm_lizorkin_synth_pairing_le (c₂ := frftCsc α) hψ (r + 2) 0
  let M : ℝ :=
    C * ((C_ψ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ))) * (2 ^ s)
  have hM0 : 0 ≤ M := by
    have hS0 : 0 ≤ (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ : 𝓢(ℝ, ℂ)) := apply_nonneg _ _
    positivity
  have hdom : ∀ ε ∈ Ioo (0 : ℝ) ε_min,
      Integrable (fun p : ℝ × ℝ ↦
        F_ε ε p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * p.2) p.1) volume ∧
      ∀ x ξ : ℝ, ξ ≠ 0 →
        ‖F_ε ε (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * ξ) x‖ ≤
          M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le0 : ε ≤ ε₀ := le_trans hε.2.le (min_le_left _ _)
    exact integrable_tauberian_prod φ (hF_meas ε hε_pos) hs hC0
      (fun φ₀ hφ₀ x η hη ↦ by simpa [synthPairing_def] using hbd_ψ φ₀ hφ₀ x η hη)
      (fun x ξ hξ ↦ by simpa [F_ε, hε_pos.ne'] using hbd x ξ ε hξ hε_pos hε_le0) (ε ^ 2)
  have hK_cont (ε : ℝ) : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * p.2) p.1) volume :=
    (continuous_synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ))
      (continuous_snd.const_mul (ε ^ 2)) continuous_fst).aestronglyMeasurable
  have hint_zero : Tendsto (fun ε : ℝ ↦ ∫ p : ℝ × ℝ,
      ((ε ^ 2 : ℝ) : ℂ) *
        (F_ε ε p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * p.2) p.1))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _p : ℝ × ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ M * ((1 + p.1 ^ 2)⁻¹ * (1 + |p.2|) ^ (-s))) ?_ ?_
      ((integrable_inv_one_add_sq_mul_one_add_abs_rpow hs).const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((hF_meas ε hε).mul (hK_cont ε)).const_mul _
    · filter_upwards [Ioo_mem_nhdsGT hε_min_pos] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le1 : ε ≤ 1 := le_trans hε.2.le (le_trans (min_le_right _ _) (min_le_right _ _))
      have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
      filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε)]
      have h1 := (hdom ε hε).2 x ξ hξ
      calc ε ^ 2 * ‖F_ε ε (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * ξ) x‖
          ≤ 1 * (M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) :=
            mul_le_mul hε2_le1 h1 (norm_nonneg _) zero_le_one
        _ = M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s)) := one_mul _
    · filter_upwards [ae_mem_ySpace] with ⟨x, ξ⟩ hξ
      have hpt_bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ‖((ε ^ 2 : ℝ) : ℂ) *
            (F_ε ε (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * ξ) x)‖ ≤
            (M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) * ε ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT hε_min_pos] with ε hε
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ε)]
        calc ε ^ 2 * ‖F_ε ε (x, ξ) * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * ξ) x‖
            ≤ ε ^ 2 * (M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) :=
              mul_le_mul_of_nonneg_left ((hdom ε hε).2 x ξ hξ) (sq_nonneg ε)
          _ = (M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) * ε ^ 2 := mul_comm _ _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (.of_forall fun _ ↦ norm_nonneg _) hpt_bd
      have h0 : Tendsto (fun ε : ℝ ↦ (M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) * ε ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((M * ((1 + x ^ 2)⁻¹ * (1 + |ξ|) ^ (-s))) * 0 ^ 2)) :=
        ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0
  have hT_zero : Tendsto (fun ε : ℝ ↦ T_liz ε φ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦ c_adm * ∫ p : ℝ × ℝ,
        ((ε ^ 2 : ℝ) : ℂ) *
          (F_ε ε p * synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε ^ 2 * p.2) p.1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c_adm)).mul hint_zero
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε_min_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt1 : ε < ε₁ := lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hL_pos : 0 < L ε := hL_pos_sub ⟨hε_pos, hε_lt1⟩
    have hG_int : Integrable (fun p : ℝ × ℝ ↦
        (Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α g f (ε * p.1) (ε * p.2)) *
        synthPairing ψ (frftCsc α) (φ : 𝓢(ℝ, ℂ)) (ε * ε * p.2) p.1) volume := by
      have hscale_ne : (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (inv_ne_zero (mul_pos (Real.rpow_pos_of_pos hε_pos m) hL_pos).ne')
      refine ((hdom ε hε).1.const_mul ((((ε ^ m * L ε)⁻¹ : ℝ) : ℂ)⁻¹)).congr
        (.of_forall fun p ↦ ?_)
      dsimp only [F_ε]
      simp only [hε_pos.ne', ↓reduceDIte, sq, ← mul_assoc, inv_mul_cancel₀ hscale_ne, one_mul]
    rw [show T_liz ε φ = _ from scaledChirpLizorkin_eq_c_adm_mul_integral hsin g ψ hψ hadm f m L φ
      hε_pos hε_pos hL_pos hG_int]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only [F_ε]
    simp only [hε_pos.ne', ↓reduceDIte, sq]; push_cast; ring
  have hT_u : Tendsto (fun ε : ℝ ↦ T_liz ε φ) (𝓝[>] (0 : ℝ)) (𝓝 (u φ)) := by
    refine (hu_lim φ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [T_liz]
    rw [scaledChirpLizorkin_apply f m L hε.ne' φ]
    simp only [hε.ne', ↓reduceDIte]
    congr 2; apply Subtype.ext; rw [dilateLizorkinCLM_apply_coe]; ext t; simp
  exact tendsto_nhds_unique hT_u hT_zero

private theorem derivCLM_mem_lizorkinSubmodule {φ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    SchwartzMap.derivCLM ℝ ℂ φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  have hpow : ∀ n : ℕ, ∫ x : ℝ, (x : ℂ) ^ n * deriv (φ : ℝ → ℂ) x = 0 := fun n ↦ by
    let F : 𝓢(ℝ, ℂ) := mulPowSchwartz n φ
    have hzero : ∫ x : ℝ, deriv (F : ℝ → ℂ) x = 0 := by
      have hderiv : ∀ x : ℝ, HasDerivAt (F : ℝ → ℂ) (SchwartzMap.derivCLM ℝ ℂ F x) x := fun x ↦ by
        rw [SchwartzMap.derivCLM_apply ℝ F x]
        exact ((F.smooth 1).differentiable (by simp) x).hasDerivAt
      have hbot : Tendsto (F : ℝ → ℂ) atBot (𝓝 0) :=
        F.tendsto_cocompact.mono_left atBot_le_cocompact
      have htop : Tendsto (F : ℝ → ℂ) atTop (𝓝 0) :=
        F.tendsto_cocompact.mono_left atTop_le_cocompact
      simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
        (SchwartzMap.derivCLM ℝ ℂ F).integrable hbot htop
    have hF_deriv (x : ℝ) : deriv (F : ℝ → ℂ) x =
        (match n with | 0 => 0 | k + 1 => ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * φ x) +
        (x : ℂ) ^ n * deriv (φ : ℝ → ℂ) x := by
      have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n)
          (match n with | 0 => 0 | k + 1 => ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
        cases n with
        | zero => simpa using hasDerivAt_const x (1 : ℂ)
        | succ k =>
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
            simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal
          exact (h1.pow (k + 1)).congr_deriv (by simp [add_tsub_cancel_right])
      have hφx : HasDerivAt (φ : ℝ → ℂ) (deriv (φ : ℝ → ℂ) x) x :=
        ((φ.smooth 1).differentiable (by simp) x).hasDerivAt
      have hmul := hx.mul hφx
      have heq : (F : ℝ → ℂ) = (fun t : ℝ ↦ (t : ℂ) ^ n) * (φ : ℝ → ℂ) :=
        funext fun t ↦ mulPowSchwartz_apply n φ t
      rw [heq, hmul.deriv]
      cases n <;> simp [mul_assoc]
    simp_rw [hF_deriv] at hzero
    cases n with
    | zero => simpa using hzero
    | succ k =>
      have h1 : Integrable (fun x : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * φ x) volume :=
        ((((k + 1 : ℕ) : ℂ) • mulPowSchwartz k φ : 𝓢(ℝ, ℂ)).integrable (μ := volume)).congr
          (.of_forall fun x ↦ by simp [mulPowSchwartz_apply, mul_assoc])
      have h2 : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) * deriv (φ : ℝ → ℂ) x) volume :=
        ((mulPowSchwartz (k + 1) (SchwartzMap.derivCLM ℝ ℂ φ) : 𝓢(ℝ, ℂ)).integrable
          (μ := volume)).congr
          (.of_forall fun x ↦ by simp [mulPowSchwartz_apply, SchwartzMap.derivCLM_apply ℝ])
      rw [integral_add h1 h2] at hzero
      have hk : ∫ x : ℝ, ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * φ x = 0 := by
        have hk0 := (SchwartzMap.mem_lizorkinSubmodule_iff.mp hφ) k (fun _ ↦ (1 : ℝ))
        have hpull : (fun x : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k * φ x) = fun x : ℝ ↦
            ((k + 1 : ℕ) : ℂ) * ((∏ _i : Fin k, (⟪x, (1 : ℝ)⟫ : ℂ)) * φ x) := by
          ext x; simp [RCLike.inner_apply, mul_assoc]
        rw [hpull, integral_const_mul, hk0, mul_zero]
      rwa [hk, zero_add] at hzero
  rw [SchwartzMap.mem_lizorkinSubmodule_iff]
  intro n v
  have hpull : (fun x : ℝ ↦ (∏ i : Fin n, (⟪x, v i⟫ : ℂ)) *
      SchwartzMap.derivCLM ℝ ℂ φ x) =
      fun x : ℝ ↦ ((∏ i : Fin n, (v i : ℂ))) * ((x : ℂ) ^ n * deriv (φ : ℝ → ℂ) x) := by
    ext x
    simp only [SchwartzMap.derivCLM_apply ℝ, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hpull, integral_const_mul, hpow n, mul_zero]

private theorem iteratedDeriv_derivCLM_apply (ψ : 𝓢(ℝ, ℂ)) :
    ∀ (k : ℕ) (t : ℝ), ((SchwartzMap.derivCLM ℝ ℂ)^[k] ψ) t = iteratedDeriv k (ψ : ℝ → ℂ) t := by
  intro k; induction k generalizing ψ with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have hd : (SchwartzMap.derivCLM ℝ ℂ ψ : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) :=
      funext (SchwartzMap.derivCLM_apply ℝ ψ)
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ ℂ ψ), hd, ← iteratedDeriv_succ']

private theorem integral_Ioi_sq_mul_iteratedDeriv_three (ψ : 𝓢(ℝ, ℂ)) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * iteratedDeriv 3 (ψ : ℝ → ℂ) t = -2 * ψ 0 := by
  let ψ1 := SchwartzMap.derivCLM ℝ ℂ ψ
  let ψ2 := SchwartzMap.derivCLM ℝ ℂ ψ1
  let G_sch : 𝓢(ℝ, ℂ) :=
    mulPowSchwartz 2 ψ2 - (2 : ℂ) • mulPowSchwartz 1 ψ1 + (2 : ℂ) • ψ
  have hG_deriv (t : ℝ) :
      HasDerivAt (G_sch : ℝ → ℂ) ((t : ℂ) ^ 2 * iteratedDeriv 3 (ψ : ℝ → ℂ) t) t := by
    have hψ0 : HasDerivAt (ψ : ℝ → ℂ) (iteratedDeriv 1 (ψ : ℝ → ℂ) t) t := by
      rw [iteratedDeriv_one]; exact ((ψ.smooth 1).differentiable (by simp) t).hasDerivAt
    have hψ1 : HasDerivAt (iteratedDeriv 1 (ψ : ℝ → ℂ)) (iteratedDeriv 2 (ψ : ℝ → ℂ) t) t := by
      rw [show iteratedDeriv 2 (ψ : ℝ → ℂ) t = deriv (iteratedDeriv 1 (ψ : ℝ → ℂ)) t from
        congrFun iteratedDeriv_succ t]
      exact ((ψ.smooth ⊤).differentiable_iteratedDeriv 1
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1)) t).hasDerivAt
    have hψ2 : HasDerivAt (iteratedDeriv 2 (ψ : ℝ → ℂ)) (iteratedDeriv 3 (ψ : ℝ → ℂ) t) t := by
      rw [show iteratedDeriv 3 (ψ : ℝ → ℂ) t = deriv (iteratedDeriv 2 (ψ : ℝ → ℂ)) t from
        congrFun iteratedDeriv_succ t]
      exact ((ψ.smooth ⊤).differentiable_iteratedDeriv 2
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) t).hasDerivAt
    have ht1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
    have ht2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t :=
      (ht1.pow 2).congr_deriv (by simp)
    have hG_eq : (G_sch : ℝ → ℂ) = fun s : ℝ ↦ (s : ℂ) ^ 2 * iteratedDeriv 2 (ψ : ℝ → ℂ) s -
        2 * (s : ℂ) * iteratedDeriv 1 (ψ : ℝ → ℂ) s + 2 * ψ s := by
      ext s
      simp only [G_sch, sub_apply, add_apply, smul_apply, smul_eq_mul, mulPowSchwartz_apply,
        pow_one]
      rw [show ψ2 s = ((SchwartzMap.derivCLM ℝ ℂ)^[2] ψ) s from rfl,
        show ψ1 s = ((SchwartzMap.derivCLM ℝ ℂ)^[1] ψ) s from rfl,
        iteratedDeriv_derivCLM_apply ψ 2 s, iteratedDeriv_derivCLM_apply ψ 1 s]
      ring
    rw [hG_eq]
    refine (((ht2.mul hψ2).sub ((ht1.const_mul (2 : ℂ)).mul hψ1)).add
      (hψ0.const_mul (2 : ℂ))).congr_deriv ?_
    ring
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ 2 * iteratedDeriv 3 (ψ : ℝ → ℂ) t)
      (Ioi 0) := by
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ 2 * iteratedDeriv 3 (ψ : ℝ → ℂ) t) =
        (mulPowSchwartz 2 ((SchwartzMap.derivCLM ℝ ℂ)^[3] ψ) : ℝ → ℂ) := by
      ext t; rw [mulPowSchwartz_apply, iteratedDeriv_derivCLM_apply ψ 3 t]
    rw [hfun]; exact (mulPowSchwartz 2 ((SchwartzMap.derivCLM ℝ ℂ)^[3] ψ)).integrable.integrableOn
  have htop : Tendsto (G_sch : ℝ → ℂ) atTop (𝓝 0) :=
    G_sch.tendsto_cocompact.mono_left atTop_le_cocompact
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hG_deriv t) hint htop
  have hG0 : G_sch 0 = 2 * ψ 0 := by
    simp [G_sch, mulPowSchwartz_apply]
  rw [hG0, zero_sub] at hres
  simpa [neg_mul] using hres

private theorem schwartz_eq_zero_of_deriv_eq_zero {φ : 𝓢(ℝ, ℂ)}
    (h : SchwartzMap.derivCLM ℝ ℂ φ = 0) : φ = 0 := by
  have hd : ∀ t : ℝ, deriv (φ : ℝ → ℂ) t = 0 := fun t ↦ by
    rw [← SchwartzMap.derivCLM_apply ℝ φ t, h, zero_apply]
  have hconst := is_const_of_deriv_eq_zero ((φ.smooth 1).differentiable (by simp)) hd
  have htop : Tendsto (φ : ℝ → ℂ) atTop (𝓝 0) :=
    φ.tendsto_cocompact.mono_left atTop_le_cocompact
  ext t
  have hlim : Tendsto (fun _ : ℝ ↦ φ t) atTop (𝓝 0) :=
    htop.congr fun s ↦ hconst s t
  exact tendsto_const_nhds_iff.mp hlim

private theorem iteratedDeriv_conjSchwartz (h : 𝓢(ℝ, ℂ)) :
    ∀ (k : ℕ) (u : ℝ), iteratedDeriv k (conjSchwartz h : ℝ → ℂ) u =
      star (iteratedDeriv k (h : ℝ → ℂ) u) := by
  intro k; induction k with
  | zero => intro u; simp [conjSchwartz_apply]
  | succ k ih =>
    intro u
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hdiff : HasDerivAt (iteratedDeriv k (h : ℝ → ℂ))
        (deriv (iteratedDeriv k (h : ℝ → ℂ)) u) u :=
      ((h.smooth ⊤).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) u).hasDerivAt
    have hconj := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hdiff)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, starRingEnd_apply] using hconj.deriv

private theorem iteratedDeriv_compSub_mul {φ : 𝓢(ℝ, ℂ)} (x' ξ' : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ ↦ φ (ξ' * (s - x'))) t =
        (ξ' : ℂ) ^ k * iteratedDeriv k (φ : ℝ → ℂ) (ξ' * (t - x')) := by
  intro k; induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have haff : HasDerivAt (fun s : ℝ ↦ ξ' * (s - x')) ξ' t := by
      simpa using ((hasDerivAt_id t).sub_const x').const_mul ξ'
    have hdiff : HasDerivAt (iteratedDeriv k (φ : ℝ → ℂ))
        (deriv (iteratedDeriv k (φ : ℝ → ℂ)) (ξ' * (t - x'))) (ξ' * (t - x')) :=
      ((φ.smooth ⊤).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) (ξ' * (t - x'))).hasDerivAt
    have hcomp := (hdiff.scomp t haff).const_mul ((ξ' : ℂ) ^ k)
    change deriv (fun y : ℝ ↦ (ξ' : ℂ) ^ k *
      (iteratedDeriv k (φ : ℝ → ℂ) ∘ fun s ↦ ξ' * (s - x')) y) t = _
    rw [hcomp.deriv, pow_succ']; simp [Complex.real_smul]; ring

/-- **Repaired Theorem 3.2 non-vacuity and literal `(ε x, ε ξ)` counterexample**:
at `α = π / 2`, `f₀(t) = (if 0 < t then t² else 0) ∈ 𝓢'(ℝ, ℂ)` has nonzero Lizorkin
quasiasymptotic `toLizorkin f₀ ≠ 0` of degree `m = 2` with `L ≡ 1`, and for the nonzero
Schwartz window `g₀ = M_{-1} h₀'''` (`h₀ = t⁴ * lizorkinBumpCenterPos`):
1. `f₀` satisfies both hypotheses `(h_pt)` and `(h_bd)` (`r = 4, s = 2 > 1`) of Repaired
   Theorem 3.2 (`frst_tauberian_lizorkin_pi_div_two`) under `(ε * x, ξ / ε)` scaling.
2. Literal `(ε * x, ε * ξ)` scaling **violates** the Tauberian bound `(ii)` for **every**
   `(r, s, ε₀, C)` with `1 < s`, `0 < ε₀`, `0 ≤ C` along `(x = 1, ξ = ε⁻²)`. -/
theorem erratum_te1_repaired_nonvacuous_and_eps_eps_fails :
    let f₀ : 𝓢'(ℝ, ℂ) :=
      TemperedDistribution.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ 2)
        TemperedDistribution.heavisideReal
    let h₀ : 𝓢(ℝ, ℂ) := mulPowSchwartz 4 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))
    let g₀ : 𝓢(ℝ, ℂ) := modulateCLM (-1) ((SchwartzMap.derivCLM ℝ ℂ)^[3] h₀)
    g₀ ≠ 0 ∧ TemperedDistribution.toLizorkin f₀ ≠ 0 ∧
      HasLizorkinQuasiasymptoticAtZero
        (TemperedDistribution.toLizorkin f₀) (TemperedDistribution.toLizorkin f₀)
        0 2 (fun _ ↦ 1) ∧
      (∀ x ξ : ℝ, ξ ≠ 0 → ∃ z : ℂ,
        Tendsto (fun ε : ℝ ↦
          if _hε : ε = 0 then 0
          else (((ε ^ (2 : ℝ) * 1)⁻¹ : ℝ) : ℂ) * stockwellDist g₀ f₀ (ε * x) (ξ / ε))
          (𝓝[>] (0 : ℝ)) (𝓝 z)) ∧
      (∃ (r : ℕ) (s : ℝ), 1 < s ∧ ∃ ε₀ > 0, ∃ C ≥ 0,
        ∀ x ξ ε : ℝ, ξ ≠ 0 → 0 < ε → ε ≤ ε₀ →
          ‖(((ε ^ (2 : ℝ) * 1)⁻¹ : ℝ) : ℂ) * stockwellDist g₀ f₀ (ε * x) (ξ / ε)‖ ≤
            C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s)) ∧
      (∀ (r : ℕ) (s : ℝ), 1 < s → ∀ ε₀ > 0, ∀ C ≥ 0,
        ∃ x ξ ε : ℝ, ξ ≠ 0 ∧ 0 < ε ∧ ε ≤ ε₀ ∧
          C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ (-s) <
            ‖(((ε ^ (2 : ℝ) * 1)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((frftCot (Real.pi / 2) * (ε * ξ) ^ 2 / 2 : ℝ) : ℂ)) *
              frstDist (Real.pi / 2) g₀ f₀ (ε * x) (ε * ξ)‖) := by
  intro f₀ h₀ g₀
  have hf₀_apply (φ : 𝓢(ℝ, ℂ)) : f₀ φ = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * φ t := by
    change TemperedDistribution.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ 2)
      TemperedDistribution.heavisideReal φ = _
    have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ (t : ℂ) ^ 2) :=
      (Complex.ofRealCLM.hasTemperateGrowth).pow 2
    rw [TemperedDistribution.smulLeftCLM_apply_apply _ _ _,
      TemperedDistribution.heavisideReal_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  have hh₀_neg1 : h₀ (-1) ≠ 0 := by
    simp only [h₀, mulPowSchwartz_apply, Complex.ofReal_neg, Complex.ofReal_one]
    have h1 : ((-1 : ℂ) ^ 4) = 1 := by norm_num
    rw [h1, one_mul]
    exact lizorkinBumpCenterPos_apply_neg_one_ne_zero
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have hd3 : (SchwartzMap.derivCLM ℝ ℂ)^[3] h₀ = 0 := by
      ext t
      have h1 := congrFun (congrArg DFunLike.coe h0) t
      rw [zero_apply, modulateCLM_apply, modulateFun_apply, mul_eq_zero] at h1
      exact h1.resolve_left (Complex.exp_ne_zero _)
    have hh₀_zero : h₀ = 0 := by
      apply schwartz_eq_zero_of_deriv_eq_zero
      apply schwartz_eq_zero_of_deriv_eq_zero
      apply schwartz_eq_zero_of_deriv_eq_zero
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hd3
    exact hh₀_neg1 (by simp [hh₀_zero])
  have hf₀_liz_ne : TemperedDistribution.toLizorkin f₀ ≠ 0 := by
    let φ₁ : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℝ ℂ)^[3] (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))
    have hφ₁_mem : φ₁ ∈ SchwartzMap.lizorkinSubmodule ℝ :=
      derivCLM_mem_lizorkinSubmodule (derivCLM_mem_lizorkinSubmodule
        (derivCLM_mem_lizorkinSubmodule lizorkinBumpCenterPos.2))
    intro h0
    have heval := congrFun (congrArg DFunLike.coe h0) ⟨φ₁, hφ₁_mem⟩
    rw [TemperedDistribution.toLizorkin_apply, zero_apply, hf₀_apply] at heval
    have hcomp : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * φ₁ t =
        -2 * (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) 0 := by
      have hfun : (fun t : ℝ ↦ (t : ℂ) ^ 2 * φ₁ t) = fun t : ℝ ↦
          (t : ℂ) ^ 2 * iteratedDeriv 3 (lizorkinBumpCenterPos : ℝ → ℂ) t := by
        ext t; rw [iteratedDeriv_derivCLM_apply (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) 3 t]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun hfun t]
      exact integral_Ioi_sq_mul_iteratedDeriv_three (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))
    rw [hcomp, mul_eq_zero] at heval
    exact lizorkinBumpCenterPos_apply_zero_ne_zero (heval.resolve_left (by norm_num))
  have hf₀_quasi : HasQuasiasymptoticAtZero f₀ f₀ 0 2 (fun _ ↦ 1) := by
    rw [hasQuasiasymptoticAtZero_iff]
    refine ⟨Asymptotics.isSlowlyVaryingAtZero_const one_pos, fun ψ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hshift0 : distShift 0 f₀ = f₀ := by ext χ; simp
    simp only [hε.ne', ↓reduceDIte, hshift0, distDilate_apply, abs_of_pos hε, hf₀_apply,
      dilateCLM_apply, dilateFun_apply]
    have hsub : (fun t : ℝ ↦ (t : ℂ) ^ 2 * ψ (ε⁻¹ * t)) = fun t : ℝ ↦
        ((ε ^ 2 : ℝ) : ℂ) * ((ε⁻¹ * t : ℝ) ^ 2 * ψ (ε⁻¹ * t)) := funext fun t ↦ by
      push_cast; field_simp [hε.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun hsub t, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ (s : ℂ) ^ 2 * ψ s) 0 (inv_pos.mpr hε),
      mul_zero, inv_inv, Complex.real_smul, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hpow : (ε ^ (2 : ℝ))⁻¹ * ε⁻¹ * ε ^ 2 * ε = 1 := by
      rw [Real.rpow_two]; field_simp [hε.ne']
    rw [hpow, Complex.ofReal_one, one_mul]
  have hf₀_liz_quasi : HasLizorkinQuasiasymptoticAtZero
      (TemperedDistribution.toLizorkin f₀) (TemperedDistribution.toLizorkin f₀)
      0 2 (fun _ ↦ 1) := by
    rw [hasLizorkinQuasiasymptoticAtZero_iff]
    refine ⟨Asymptotics.isSlowlyVaryingAtZero_const one_pos, fun φ ↦ ?_⟩
    have hqφ := ((hasQuasiasymptoticAtZero_iff f₀ f₀ 0 2 (fun _ ↦ 1)).mp hf₀_quasi).2
      (φ : 𝓢(ℝ, ℂ))
    refine hqφ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hshift0 : distShift 0 f₀ = f₀ := by ext χ; simp
    simp only [hε.ne', ↓reduceDIte, hshift0, distDilate_apply,
      TemperedDistribution.toLizorkin_apply, abs_of_pos hε]
    rw [show SchwartzMap.compSubConstCLM ℂ (0 : ℝ) (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
        (φ : 𝓢(ℝ, ℂ))) = dilateCLM ε⁻¹ (inv_ne_zero hε.ne') (φ : 𝓢(ℝ, ℂ)) by
      ext t; simp [dilateCLM_apply]]
    push_cast; ring
  have hS_eval (x' ξ' : ℝ) (hξ' : ξ' ≠ 0) :
      stockwellDist g₀ f₀ x' ξ' =
        (((-2 * |ξ'| / (Real.sqrt (2 * Real.pi) * ξ' ^ 3) : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * (ξ' : ℂ) * (x' : ℂ)) * star (h₀ (-ξ' * x')) := by
    rw [stockwellDist_def, hf₀_apply]
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ x'
      (dilateCLM ξ' hξ' (conjSchwartz h₀))
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ 2 * stockwellTestSchwartz g₀ x' ξ' t) = fun t : ℝ ↦
        ((|ξ'| / (Real.sqrt (2 * Real.pi) * ξ' ^ 3) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ξ' : ℂ) * (x' : ℂ)) *
          ((t : ℂ) ^ 2 * iteratedDeriv 3 (ψ : ℝ → ℂ) t) := by
      ext t
      rw [stockwellTestSchwartz_apply g₀ x' ξ' t]
      have hg₀_star : star (g₀ (ξ' * (t - x'))) =
          Complex.exp (Complex.I * (ξ' : ℂ) * ((t - x' : ℝ) : ℂ)) *
            star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x'))) := by
        simp only [g₀, modulateCLM_apply, modulateFun_apply, star_mul']
        have hexp : star (Complex.exp (Complex.I * (-1 : ℝ) * (ξ' * (t - x') : ℝ))) =
            Complex.exp (Complex.I * (ξ' : ℂ) * ((t - x' : ℝ) : ℂ)) := by
          rw [← starRingEnd_apply, ← Complex.exp_conj]
          congr 1; simp [Complex.conj_I, Complex.conj_ofReal]; ring
        rw [hexp, iteratedDeriv_derivCLM_apply h₀ 3 (ξ' * (t - x'))]
      have hψ_deriv : iteratedDeriv 3 (ψ : ℝ → ℂ) t =
          (ξ' : ℂ) ^ 3 * star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x'))) := by
        have hψ_fun : (ψ : ℝ → ℂ) = fun s : ℝ ↦ conjSchwartz h₀ (ξ' * (s - x')) := funext fun s ↦ by
          simp [ψ, dilateCLM_apply, dilateFun_apply]
        rw [hψ_fun, iteratedDeriv_compSub_mul x' ξ' 3 t, iteratedDeriv_conjSchwartz]
      have hexp2 : Complex.exp (Complex.I * (ξ' : ℂ) * ((t - x' : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (ξ' : ℂ) * (t : ℂ)) =
          Complex.exp (-Complex.I * (ξ' : ℂ) * (x' : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hξ3 : ((ξ' : ℂ) ^ 3)⁻¹ * (ξ' : ℂ) ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 (by
        exact_mod_cast hξ'))
      rw [hg₀_star, hψ_deriv, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
      have hξ3' : ((ξ' : ℂ) ^ 3)⁻¹ *
          ((ξ' : ℂ) ^ 3 * star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x')))) =
          star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x'))) := by
        rw [← mul_assoc, hξ3, one_mul]
      calc (t : ℂ) ^ 2 *
            ((((|ξ'| : ℝ) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ)) *
              (Complex.exp (Complex.I * (ξ' : ℂ) * ((t - x' : ℝ) : ℂ)) *
                star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x')))) *
              Complex.exp (-Complex.I * (ξ' : ℂ) * (t : ℂ)))
          = ((((|ξ'| : ℝ) : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ))) *
              (Complex.exp (Complex.I * (ξ' : ℂ) * ((t - x' : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (ξ' : ℂ) * (t : ℂ))) *
              ((t : ℂ) ^ 2 * (((ξ' : ℂ) ^ 3)⁻¹ *
                ((ξ' : ℂ) ^ 3 * star (iteratedDeriv 3 (h₀ : ℝ → ℂ) (ξ' * (t - x')))))) := by
              rw [hξ3']; ring
        _ = _ := by rw [hexp2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun hfun t, integral_const_mul,
      integral_Ioi_sq_mul_iteratedDeriv_three ψ]
    have hψ0 : ψ 0 = star (h₀ (-ξ' * x')) := by
      simp [ψ, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
    rw [hψ0]
    push_cast; ring
  have hS_hom (x ξ ε : ℝ) (hξ : ξ ≠ 0) (hε : 0 < ε) :
      (((ε ^ (2 : ℝ) * 1)⁻¹ : ℝ) : ℂ) * stockwellDist g₀ f₀ (ε * x) (ξ / ε) =
        stockwellDist g₀ f₀ x ξ := by
    have hξε : ξ / ε ≠ 0 := div_ne_zero hξ hε.ne'
    rw [hS_eval (ε * x) (ξ / ε) hξε, hS_eval x ξ hξ]
    have harg1 : -(ξ / ε) * (ε * x) = -ξ * x := by field_simp [hε.ne']
    have harg2 : -Complex.I * ((ξ / ε : ℝ) : ℂ) * ((ε * x : ℝ) : ℂ) =
        -Complex.I * (ξ : ℂ) * (x : ℂ) := by push_cast; field_simp [hε.ne']
    have hr_eq : (ε ^ (2 : ℝ) * 1)⁻¹ * (-2 * |ξ / ε| / (Real.sqrt (2 * Real.pi) * (ξ / ε) ^ 3)) =
        -2 * |ξ| / (Real.sqrt (2 * Real.pi) * ξ ^ 3) := by
      rw [show (ε ^ (2 : ℝ) : ℝ) = ε ^ 2 by norm_cast, mul_one, abs_div, abs_of_pos hε]
      field_simp [hε.ne', hξ]
    rw [harg1, harg2, ← hr_eq, Complex.ofReal_mul]
    ring
  refine ⟨hg₀_ne, hf₀_liz_ne, hf₀_liz_quasi, ?_, ?_, ?_⟩
  · intro x ξ hξ
    refine ⟨stockwellDist g₀ f₀ x ξ, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [hε.ne', ↓reduceDIte]
    exact (hS_hom x ξ ε hξ hε).symm
  · let C₀ : ℝ := max (8 / Real.sqrt (2 * Real.pi) * SchwartzMap.seminorm ℂ 0 0 h₀)
      (8 / Real.sqrt (2 * Real.pi) *
        SchwartzMap.seminorm ℂ 0 0 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)))
    refine ⟨4, 2, one_lt_two, 1, zero_lt_one, C₀, by positivity, fun x ξ ε hξ hε _ ↦ ?_⟩
    rw [hS_hom x ξ ε hξ hε, hS_eval x ξ hξ, norm_mul, norm_mul,
      show -Complex.I * (ξ : ℂ) * (x : ℂ) = Complex.I * ((-ξ * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, norm_star]
    have hpow_bd : (|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) ≥ 1 / 4 * (min |ξ| |ξ|⁻¹) ^ 2 := by
      have hξp : 0 < |ξ| := abs_pos.mpr hξ
      have hm_le : |ξ| + |ξ|⁻¹ ≤ 2 * max |ξ| |ξ|⁻¹ := by
        linarith [le_max_left |ξ| |ξ|⁻¹, le_max_right |ξ| |ξ|⁻¹]
      have hinv_m : (max |ξ| |ξ|⁻¹)⁻¹ = min |ξ| |ξ|⁻¹ := by
        rcases le_total |ξ| |ξ|⁻¹ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]
          exact inv_inv |ξ|
        · rw [max_eq_left hle, min_eq_right hle]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
      calc ((|ξ| + |ξ|⁻¹) ^ 2)⁻¹
          ≥ ((2 * max |ξ| |ξ|⁻¹) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm_le 2)
        _ = 1 / 4 * ((max |ξ| |ξ|⁻¹)⁻¹) ^ 2 := by rw [mul_pow, mul_inv]; ring
        _ = 1 / 4 * (min |ξ| |ξ|⁻¹) ^ 2 := by rw [hinv_m]
    have hcoeff : |-2 * |ξ| / (Real.sqrt (2 * Real.pi) * ξ ^ 3)| =
        2 / Real.sqrt (2 * Real.pi) * |ξ| ^ (-2 : ℝ) := by
      rw [abs_div, abs_mul, abs_neg, abs_two, abs_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_pow,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg ξ),
        Real.rpow_natCast]
      have hξp : 0 < |ξ| := abs_pos.mpr hξ
      field_simp [hξp.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rw [Real.norm_eq_abs, hcoeff]
    have h2 : |ξ| ^ (-2 : ℝ) = (|ξ|⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg ξ),
        Real.rpow_natCast, inv_pow]
    rcases le_total |ξ| 1 with hle1 | hge1
    · have hmin : min |ξ| |ξ|⁻¹ = |ξ| :=
        min_eq_left (hle1.trans ((one_le_inv₀ (abs_pos.mpr hξ)).mpr hle1))
      have hh₀_bd : ‖h₀ (-ξ * x)‖ ≤ |ξ| ^ 4 * (1 + |x|) ^ 4 *
          SchwartzMap.seminorm ℂ 0 0 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) := by
        rw [show h₀ (-ξ * x) =
            ((-ξ * x : ℝ) : ℂ) ^ 4 * (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)) (-ξ * x)
          from mulPowSchwartz_apply 4 _ _]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, mul_pow]
        have hx4 : |x| ^ 4 ≤ (1 + |x|) ^ 4 := by gcongr; linarith [abs_nonneg x]
        have hsn := (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ)).norm_le_seminorm ℂ (-ξ * x)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx4 (by positivity)) hsn (norm_nonneg _)
          (by positivity)
      have hξ_sq : |ξ| ^ (-2 : ℝ) * |ξ| ^ 4 = |ξ| ^ 2 := by
        rw [h2]; have hξp := (abs_pos.mpr hξ).ne'; field_simp [hξp]
      have hle_rhs : (1 / 4 * |ξ| ^ 2) * (1 + |x|) ^ 4 ≤
          (|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) * (1 + |x|) ^ 4 := by
        gcongr; simpa [hmin] using hpow_bd
      calc (2 / Real.sqrt (2 * Real.pi) * |ξ| ^ (-2 : ℝ)) * ‖h₀ (-ξ * x)‖
          ≤ (2 / Real.sqrt (2 * Real.pi) * |ξ| ^ (-2 : ℝ)) * (|ξ| ^ 4 * (1 + |x|) ^ 4 *
              SchwartzMap.seminorm ℂ 0 0 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))) := by gcongr
        _ = (2 / Real.sqrt (2 * Real.pi)) *
              ((|ξ| ^ (-2 : ℝ) * |ξ| ^ 4) * (1 + |x|) ^ 4 *
                SchwartzMap.seminorm ℂ 0 0 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))) := by ring
        _ = (8 / Real.sqrt (2 * Real.pi) *
              SchwartzMap.seminorm ℂ 0 0 (lizorkinBumpCenterPos : 𝓢(ℝ, ℂ))) *
              ((1 / 4 * |ξ| ^ 2) * (1 + |x|) ^ 4) := by rw [hξ_sq]; ring
        _ ≤ C₀ * ((|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) * (1 + |x|) ^ 4) :=
            mul_le_mul (le_max_right _ _) hle_rhs (by positivity) (by positivity)
        _ = C₀ * (1 + |x|) ^ 4 * (|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) := by ring
    · have hmin : min |ξ| |ξ|⁻¹ = |ξ|⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ hge1).trans hge1)
      have hh₀_bd : ‖h₀ (-ξ * x)‖ ≤ SchwartzMap.seminorm ℂ 0 0 h₀ := h₀.norm_le_seminorm ℂ _
      have hx4 : (1 : ℝ) ≤ (1 + |x|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg x])
      have hle_rhs : 1 / 4 * (|ξ|⁻¹) ^ 2 * 1 ≤ (|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) * (1 + |x|) ^ 4 :=
        mul_le_mul (by simpa [hmin] using hpow_bd) hx4 zero_le_one (by positivity)
      calc (2 / Real.sqrt (2 * Real.pi) * |ξ| ^ (-2 : ℝ)) * ‖h₀ (-ξ * x)‖
          ≤ (2 / Real.sqrt (2 * Real.pi) * (|ξ|⁻¹) ^ 2) * SchwartzMap.seminorm ℂ 0 0 h₀ := by
            rw [h2]; gcongr
        _ = (8 / Real.sqrt (2 * Real.pi) * SchwartzMap.seminorm ℂ 0 0 h₀) *
              (1 / 4 * (|ξ|⁻¹) ^ 2 * 1) := by ring
        _ ≤ C₀ * ((|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) * (1 + |x|) ^ 4) :=
            mul_le_mul (le_max_left _ _) hle_rhs (by positivity) (by positivity)
        _ = C₀ * (1 + |x|) ^ 4 * (|ξ| + |ξ|⁻¹) ^ (-2 : ℝ) := by ring
  · intro r s hs ε₀ hε₀ C hC0
    let c : ℝ := 2 / Real.sqrt (2 * Real.pi) * ‖h₀ (-1)‖
    have hc_pos : 0 < c :=
      mul_pos (div_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity)))
        (norm_pos_iff.mpr hh₀_neg1)
    let rhs : ℝ → ℝ :=
      fun ε ↦ C * (1 + |(1 : ℝ)|) ^ r * (|ε ^ (-2 : ℝ)| + |ε ^ (-2 : ℝ)|⁻¹) ^ (-s)
    have hrhs_lim : Tendsto rhs (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hev_le : ∀ᶠ ε : ℝ in 𝓝[>] 0, rhs ε ≤ (C * (2 : ℝ) ^ r) * ε ^ (2 * s) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hpos_ep : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε (-2)
        have hge : ε ^ (-2 : ℝ) ≤ |ε ^ (-2 : ℝ)| + |ε ^ (-2 : ℝ)|⁻¹ := by
          rw [abs_of_pos hpos_ep]; linarith [inv_pos.mpr hpos_ep]
        have hrpow := Real.rpow_le_rpow_of_nonpos hpos_ep hge (neg_nonpos.mpr (by linarith : 0 ≤ s))
        have heq_p : (ε ^ (-2 : ℝ)) ^ (-s) = ε ^ (2 * s) := by
          rw [← Real.rpow_mul hε.le]; norm_num
        rw [heq_p] at hrpow
        dsimp [rhs]
        rw [abs_one, show (1 + 1 : ℝ) = 2 by norm_num, mul_assoc]
        rw [← mul_assoc C ((2 : ℝ) ^ r)]
        exact mul_le_mul_of_nonneg_left (a := C * (2 : ℝ) ^ r) hrpow (by positivity)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (.of_forall fun ε ↦ by
          dsimp [rhs]; positivity)
        hev_le
      have hpow0 : Tendsto (fun ε : ℝ ↦ (C * (2 : ℝ) ^ r) * ε ^ (2 * s))
          (𝓝[>] (0 : ℝ)) (𝓝 ((C * (2 : ℝ) ^ r) * (0 : ℝ) ^ (2 * s))) :=
        (((continuous_id.rpow_const (fun _ ↦ by right; positivity)).tendsto 0).const_mul
          _).mono_left nhdsWithin_le_nhds
      simpa [show 2 * s ≠ 0 by linarith] using hpow0
    have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, rhs ε < c := hrhs_lim.eventually (gt_mem_nhds hc_pos)
    have hIoc : Ioc (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hε₀
    obtain ⟨ε, hlt, hε_pos, hε_le⟩ := (hev_lt.and hIoc).exists
    refine ⟨1, ε ^ (-2 : ℝ), ε, (Real.rpow_pos_of_pos hε_pos (-2)).ne', hε_pos, hε_le, ?_⟩
    rw [show frftCot (Real.pi / 2) = 0 by simp [frftCot_def, Real.cos_pi_div_two],
      frstDist_pi_div_two]
    simp only [zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hε_eq : ε * (ε ^ (-2 : ℝ)) = ε⁻¹ := by
      rw [show ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ by norm_cast, sq, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ hε_pos.ne', one_mul]
    rw [hε_eq, hS_eval ε ε⁻¹ (inv_ne_zero hε_pos.ne'), norm_mul, norm_mul, norm_mul,
      show -Complex.I * ((ε⁻¹ : ℝ) : ℂ) * (ε : ℂ) = Complex.I * ((-1 : ℝ) : ℂ) by
        push_cast; field_simp [hε_pos.ne'],
      Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Complex.norm_real, norm_star,
      show -(ε⁻¹) * ε = -1 by field_simp [hε_pos.ne'], Real.rpow_two]
    have hlhs : ‖((ε ^ 2 : ℝ)⁻¹ : ℝ)‖ *
        ‖-2 * |ε⁻¹| / (Real.sqrt (2 * Real.pi) * (ε⁻¹) ^ 3)‖ * ‖h₀ (-1)‖ = c := by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)), Real.norm_eq_abs,
        abs_div, abs_mul, abs_neg, abs_two, abs_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_pow, abs_inv, abs_of_pos hε_pos]
      dsimp [c]; field_simp [hε_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rwa [← mul_assoc, hlhs]

end Papers.arxiv_2509_17909
