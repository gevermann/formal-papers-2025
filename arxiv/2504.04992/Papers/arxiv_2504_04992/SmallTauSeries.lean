module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04992.SaddlePoints
public import Papers.arxiv_2504_04992.SmallTauPolys
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic Power Series for the `ρ = 1` Steepest-Descent Integrand

This module constructs the analytic uniformizing coordinate `w = U(u)` (`u = ζ^2`,
`w^2 = -24 τ`) near `u = 0` for the fourth-order coalescent saddle point `i π` at `ρ = 1`,
inverts `U` locally to obtain `u = V(w)`, proves that all Taylor coefficients of the transformed
integrand `Ψ(w) = (S₁(V(w)) * B(V(w))) / (6 * S₃(V(w)))` at `w = 0` are real, and computes the
exact rational Taylor coefficients up to degree `10`.

## Main declarations

- `s1Series`, `s3Series`, `aSeries`, `bSeries`, `uMap`, `vMap`, `psiFun`
- `cosh_eq_series`, `sinh_eq_series`, `sinh_sub_eq_series`
- `analyticAt_psiFun`, `psiSeries`, `hasFPowerSeriesAt_psiFun`, `psiCoeff`,
  `psiSeries_coeff_eq`
- `psiCoeff_zero`, `psiCoeff_one`, `psiCoeff_two`, `psiCoeff_three`, `psiCoeff_four`,
  `psiCoeff_five`, `psiCoeff_six`, `psiCoeff_seven`, `psiCoeff_eight`, `psiCoeff_nine`,
  `psiCoeff_ten`

## Source correspondence

Formalizes the local inversion and power-series expansion of Section 3.1 (`\eqref{zetaeq}`,
`\eqref{gzeta}`) in Dan Pirjol, *Error bound for the asymptotic expansion of the
Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

open Filter Topology

@[expose] public section

/-! ### Entire Power Series for `sinh` and `cosh` -/

/-- Coefficient sequence `1 / (2 k + 1)!` for `sinh ζ / ζ`. -/
noncomputable def s1Coeff (k : ℕ) : ℂ :=
  1 / ((2 * k + 1).factorial : ℂ)

/-- Coefficient sequence `1 / (2 k + 3)!` for `(sinh ζ - ζ) / ζ^3`. -/
noncomputable def s3Coeff (k : ℕ) : ℂ :=
  1 / ((2 * k + 3).factorial : ℂ)

/-- Coefficient sequence `24 / (2 k + 4)!` for `24 * (cosh ζ - 1 - ζ^2 / 2) / ζ^4`. -/
noncomputable def aCoeff (k : ℕ) : ℂ :=
  24 / ((2 * k + 4).factorial : ℂ)

/-- Analytic series `S₁(u) = ∑_{k=0}^∞ u^k / (2 k + 1)!`. -/
noncomputable def s1Series (u : ℂ) : ℂ :=
  (FormalMultilinearSeries.ofScalars ℂ s1Coeff).sum u

/-- Analytic series `S₃(u) = ∑_{k=0}^∞ u^k / (2 k + 3)!`. -/
noncomputable def s3Series (u : ℂ) : ℂ :=
  (FormalMultilinearSeries.ofScalars ℂ s3Coeff).sum u

/-- Analytic series `A(u) = 24 ∑_{k=0}^∞ u^k / (2 k + 4)!`. -/
noncomputable def aSeries (u : ℂ) : ℂ :=
  (FormalMultilinearSeries.ofScalars ℂ aCoeff).sum u

private lemma ofScalars_even_inv_factorial_radius_eq_top (C : ℂ) (hC : C ≠ 0) (m : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun k : ℕ ↦ C / ((2 * k + m).factorial : ℂ))).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ
    (fun k : ℕ ↦ C / ((2 * k + m).factorial : ℂ)) ?_ ?_
  · exact Eventually.of_forall fun k ↦
      div_ne_zero hC (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · have hlim : Tendsto (fun k : ℕ ↦
        (1 : ℝ) / (((2 * k + m + 1 : ℕ) : ℝ) * ((2 * k + m + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have h1 : Tendsto (fun k : ℕ ↦ ((2 * k + m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
      have h2 : Tendsto (fun k : ℕ ↦ ((2 * k + m + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
      exact Tendsto.atTop_mul_atTop₀ h1 h2
    refine hlim.congr fun k ↦ ?_
    have hfact : (2 * (k + 1) + m).factorial =
        (2 * k + m + 2) * (2 * k + m + 1) * (2 * k + m).factorial := by
      rw [show 2 * (k + 1) + m = (2 * k + m + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have hC0 : ‖C‖ ≠ 0 := norm_ne_zero_iff.mpr hC
    have hf0 : ((2 * k + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf1 : ((2 * k + m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf2 : ((2 * k + m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, hfact, Nat.cast_mul,
      Nat.cast_mul]
    field_simp

private lemma ofScalars_sum_eq_tsum (c : ℕ → ℂ) (u : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ c).sum u = ∑' k : ℕ, c k * u ^ k := by
  rw [FormalMultilinearSeries.sum]
  refine tsum_congr fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma s1Series_radius_eq_top :
    (FormalMultilinearSeries.ofScalars ℂ s1Coeff).radius = ⊤ := by
  change (FormalMultilinearSeries.ofScalars ℂ
    (fun k : ℕ ↦ (1 : ℂ) / ((2 * k + 1).factorial : ℂ))).radius = ⊤
  exact ofScalars_even_inv_factorial_radius_eq_top 1 one_ne_zero 1

private lemma s3Series_radius_eq_top :
    (FormalMultilinearSeries.ofScalars ℂ s3Coeff).radius = ⊤ := by
  change (FormalMultilinearSeries.ofScalars ℂ
    (fun k : ℕ ↦ (1 : ℂ) / ((2 * k + 3).factorial : ℂ))).radius = ⊤
  exact ofScalars_even_inv_factorial_radius_eq_top 1 one_ne_zero 3

private lemma aSeries_radius_eq_top :
    (FormalMultilinearSeries.ofScalars ℂ aCoeff).radius = ⊤ := by
  change (FormalMultilinearSeries.ofScalars ℂ
    (fun k : ℕ ↦ (24 : ℂ) / ((2 * k + 4).factorial : ℂ))).radius = ⊤
  exact ofScalars_even_inv_factorial_radius_eq_top 24 (by norm_num) 4

private lemma hasFPowerSeriesOnBall_s1Series :
    HasFPowerSeriesOnBall s1Series (FormalMultilinearSeries.ofScalars ℂ s1Coeff) 0 ⊤ :=
  s1Series_radius_eq_top ▸ (FormalMultilinearSeries.ofScalars ℂ s1Coeff).hasFPowerSeriesOnBall
    (by rw [s1Series_radius_eq_top]; simp)

private lemma hasFPowerSeriesOnBall_s3Series :
    HasFPowerSeriesOnBall s3Series (FormalMultilinearSeries.ofScalars ℂ s3Coeff) 0 ⊤ :=
  s3Series_radius_eq_top ▸ (FormalMultilinearSeries.ofScalars ℂ s3Coeff).hasFPowerSeriesOnBall
    (by rw [s3Series_radius_eq_top]; simp)

private lemma hasFPowerSeriesOnBall_aSeries :
    HasFPowerSeriesOnBall aSeries (FormalMultilinearSeries.ofScalars ℂ aCoeff) 0 ⊤ :=
  aSeries_radius_eq_top ▸ (FormalMultilinearSeries.ofScalars ℂ aCoeff).hasFPowerSeriesOnBall
    (by rw [aSeries_radius_eq_top]; simp)

private lemma summable_exp_term (z : ℂ) :
    Summable (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) := by
  simpa [div_eq_mul_inv, mul_comm] using
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) z)

private lemma exp_eq_tsum_div (z : ℂ) :
    Complex.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, mul_comm, div_eq_mul_inv]

private lemma complex_exp_eq_cos_sub_sin (z : ℂ) :
    Complex.exp z = Complex.cos (z * Complex.I) - Complex.sin (z * Complex.I) * Complex.I := by
  have hz : z = (-z * Complex.I) * Complex.I := by
    simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
  conv_lhs => rw [hz, Complex.exp_mul_I, neg_mul, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma complex_exp_neg_eq_cos_add_sin (z : ℂ) :
    Complex.exp (-z) = Complex.cos (z * Complex.I) + Complex.sin (z * Complex.I) * Complex.I := by
  simpa [neg_mul, Complex.cos_neg, Complex.sin_neg] using complex_exp_eq_cos_sub_sin (-z)

private lemma complex_cosh_eq (z : ℂ) :
    Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := by
  have hc : Complex.cosh z = Complex.cos (z * Complex.I) := by
    have hz : z = (-z * Complex.I) * Complex.I := by
      simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
    conv_lhs => rw [hz, Complex.cosh_mul_I, neg_mul, Complex.cos_neg]
  rw [hc, complex_exp_eq_cos_sub_sin z, complex_exp_neg_eq_cos_add_sin z]
  ring

private lemma complex_sinh_eq (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := by
  have hs : Complex.sinh z = -Complex.sin (z * Complex.I) * Complex.I := by
    have hz : z = (-z * Complex.I) * Complex.I := by
      simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
    conv_lhs => rw [hz, Complex.sinh_mul_I, neg_mul, Complex.sin_neg]
  rw [hs, complex_exp_eq_cos_sub_sin z, complex_exp_neg_eq_cos_add_sin z]
  ring

private lemma summable_exp_even (z : ℂ) :
    Summable (fun k : ℕ ↦ z ^ (2 * k) / ((2 * k).factorial : ℂ)) :=
  (summable_exp_term z).comp_injective (fun _ _ h ↦ by omega)

private lemma summable_exp_odd (z : ℂ) :
    Summable (fun k : ℕ ↦ z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) :=
  (summable_exp_term z).comp_injective (fun _ _ h ↦ by omega)

private lemma complex_sinh_eq_tsum (ζ : ℂ) :
    Complex.sinh ζ = ∑' k : ℕ, ζ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) := by
  have hs1 := tsum_even_add_odd (f := fun n : ℕ ↦ ζ ^ n / (n.factorial : ℂ))
    (summable_exp_even ζ) (summable_exp_odd ζ)
  have hs2 := tsum_even_add_odd (f := fun n : ℕ ↦ (-ζ) ^ n / (n.factorial : ℂ))
    (summable_exp_even (-ζ)) (summable_exp_odd (-ζ))
  rw [← exp_eq_tsum_div] at hs1 hs2
  have hev : (∑' k : ℕ, (-ζ) ^ (2 * k) / ((2 * k).factorial : ℂ)) =
      ∑' k : ℕ, ζ ^ (2 * k) / ((2 * k).factorial : ℂ) :=
    tsum_congr fun k ↦ by rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : (∑' k : ℕ, (-ζ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
      -(∑' k : ℕ, ζ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) := by
    rw [← tsum_neg]
    exact tsum_congr fun k ↦ by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
  rw [complex_sinh_eq, ← hs1, ← hs2, hev, hodd]
  ring

private lemma complex_cosh_eq_tsum (ζ : ℂ) :
    Complex.cosh ζ = ∑' k : ℕ, ζ ^ (2 * k) / ((2 * k).factorial : ℂ) := by
  have hs1 := tsum_even_add_odd (f := fun n : ℕ ↦ ζ ^ n / (n.factorial : ℂ))
    (summable_exp_even ζ) (summable_exp_odd ζ)
  have hs2 := tsum_even_add_odd (f := fun n : ℕ ↦ (-ζ) ^ n / (n.factorial : ℂ))
    (summable_exp_even (-ζ)) (summable_exp_odd (-ζ))
  rw [← exp_eq_tsum_div] at hs1 hs2
  have hev : (∑' k : ℕ, (-ζ) ^ (2 * k) / ((2 * k).factorial : ℂ)) =
      ∑' k : ℕ, ζ ^ (2 * k) / ((2 * k).factorial : ℂ) :=
    tsum_congr fun k ↦ by rw [pow_mul, neg_sq, ← pow_mul]
  have hodd : (∑' k : ℕ, (-ζ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) =
      -(∑' k : ℕ, ζ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) := by
    rw [← tsum_neg]
    exact tsum_congr fun k ↦ by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
  rw [complex_cosh_eq, ← hs1, ← hs2, hev, hodd]
  ring

/-- Exact series identity `sinh ζ = ζ * S₁(ζ^2)` for all `ζ : ℂ`. -/
theorem sinh_eq_series (ζ : ℂ) :
    Complex.sinh ζ = ζ * s1Series (ζ ^ 2) := by
  rw [complex_sinh_eq_tsum, s1Series, ofScalars_sum_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [s1Coeff, ← pow_mul, pow_succ']
  ring

/-- Exact series identity `sinh ζ - ζ = ζ^3 * S₃(ζ^2)` for all `ζ : ℂ`. -/
theorem sinh_sub_eq_series (ζ : ℂ) :
    Complex.sinh ζ - ζ = ζ ^ 3 * s3Series (ζ ^ 2) := by
  have hsum : Summable (fun k : ℕ ↦ ζ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) :=
    (summable_exp_term ζ).comp_injective (fun _ _ h ↦ by omega)
  rw [complex_sinh_eq_tsum, hsum.tsum_eq_zero_add]
  have hk0 : ζ ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℂ) = ζ := by simp
  rw [hk0, add_sub_cancel_left, s3Series, ofScalars_sum_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [s3Coeff, ← pow_mul]
  have hp : ζ ^ (2 * (k + 1) + 1) = ζ ^ 3 * ζ ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hf : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [hp, hf]
  ring

/-- Exact series identity `cosh ζ = 1 + ζ^2 / 2 + (ζ^4 / 24) * A(ζ^2)` for all `ζ : ℂ`. -/
theorem cosh_eq_series (ζ : ℂ) :
    Complex.cosh ζ = 1 + ζ ^ 2 / 2 + (ζ ^ 4 / 24) * aSeries (ζ ^ 2) := by
  have hsum : Summable (fun k : ℕ ↦ ζ ^ (2 * k) / ((2 * k).factorial : ℂ)) :=
    (summable_exp_term ζ).comp_injective (fun _ _ h ↦ by omega)
  have hsum1 : Summable (fun k : ℕ ↦ ζ ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℂ)) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [complex_cosh_eq_tsum, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hk0 : ζ ^ (2 * 0) / ((2 * 0).factorial : ℂ) = 1 := by simp
  have hk1 : ζ ^ (2 * (0 + 1)) / ((2 * (0 + 1)).factorial : ℂ) = ζ ^ 2 / 2 := by
    simp [Nat.factorial]
  rw [hk0, hk1, ← add_assoc, aSeries, ofScalars_sum_eq_tsum, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [aCoeff, ← pow_mul]
  have hp : ζ ^ (2 * (k + 1 + 1)) = ζ ^ 4 * ζ ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  have hf : 2 * (k + 1 + 1) = 2 * k + 4 := by omega
  rw [hp, hf]
  ring

/-- Value `s1Series 0 = 1`. -/
@[simp] theorem s1Series_zero : s1Series 0 = 1 := by
  rw [s1Series, ofScalars_sum_eq_tsum, tsum_eq_single 0]
  · simp [s1Coeff]
  · intro k hk; simp [hk]

/-- Value `s3Series 0 = 1 / 6`. -/
@[simp] theorem s3Series_zero : s3Series 0 = 1 / 6 := by
  rw [s3Series, ofScalars_sum_eq_tsum, tsum_eq_single 0]
  · simp [s3Coeff, Nat.factorial]
  · intro k hk; simp [hk]

/-- Value `aSeries 0 = 1`. -/
@[simp] theorem aSeries_zero : aSeries 0 = 1 := by
  rw [aSeries, ofScalars_sum_eq_tsum, tsum_eq_single 0]
  · simp [aCoeff, Nat.factorial]
  · intro k hk; simp [hk]

private lemma s1Series_ofReal_im (x : ℝ) : (s1Series (x : ℂ)).im = 0 := by
  rw [s1Series, ofScalars_sum_eq_tsum]
  have hsum : Summable (fun k : ℕ ↦ s1Coeff k * (x : ℂ) ^ k) := by
    have hs := (FormalMultilinearSeries.ofScalars ℂ s1Coeff).summable (x := (x : ℂ))
      (by rw [s1Series_radius_eq_top]; simp)
    simpa [smul_eq_mul, mul_comm] using hs
  rw [Complex.im_tsum hsum]
  convert tsum_zero with k
  have hid : s1Coeff k * (x : ℂ) ^ k = ((x ^ k / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) := by
    rw [s1Coeff]; push_cast; ring
  rw [hid, Complex.ofReal_im]

private lemma s3Series_ofReal_im (x : ℝ) : (s3Series (x : ℂ)).im = 0 := by
  rw [s3Series, ofScalars_sum_eq_tsum]
  have hsum : Summable (fun k : ℕ ↦ s3Coeff k * (x : ℂ) ^ k) := by
    have hs := (FormalMultilinearSeries.ofScalars ℂ s3Coeff).summable (x := (x : ℂ))
      (by rw [s3Series_radius_eq_top]; simp)
    simpa [smul_eq_mul, mul_comm] using hs
  rw [Complex.im_tsum hsum]
  convert tsum_zero with k
  have hid : s3Coeff k * (x : ℂ) ^ k = ((x ^ k / ((2 * k + 3).factorial : ℝ) : ℝ) : ℂ) := by
    rw [s3Coeff]; push_cast; ring
  rw [hid, Complex.ofReal_im]

private lemma aSeries_ofReal_im (x : ℝ) : (aSeries (x : ℂ)).im = 0 := by
  rw [aSeries, ofScalars_sum_eq_tsum]
  have hsum : Summable (fun k : ℕ ↦ aCoeff k * (x : ℂ) ^ k) := by
    have hs := (FormalMultilinearSeries.ofScalars ℂ aCoeff).summable (x := (x : ℂ))
      (by rw [aSeries_radius_eq_top]; simp)
    simpa [smul_eq_mul, mul_comm] using hs
  rw [Complex.im_tsum hsum]
  convert tsum_zero with k
  have hid : aCoeff k * (x : ℂ) ^ k = ((24 * x ^ k / ((2 * k + 4).factorial : ℝ) : ℝ) : ℂ) := by
    rw [aCoeff]; push_cast; ring
  rw [hid, Complex.ofReal_im]

/-! ### Uniformizing Coordinate `w = u B(u)`, Local Inverse `u = V(w)`, and `Ψ(w)` -/

/-- Holomorphic square root `B(u) = exp((1 / 2) * log (A(u)))` near `u = 0`. -/
noncomputable def bSeries (u : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (aSeries u))

/-- Unfolding lemma for `bSeries`. -/
theorem bSeries_def (u : ℂ) :
    bSeries u = Complex.exp ((1 / 2 : ℂ) * Complex.log (aSeries u)) := rfl

/-- Uniformizing coordinate `U(u) = u * B(u)` with `U(0) = 0`, `U'(0) = 1`, `U(u)^2 = u^2 A(u)`. -/
noncomputable def uMap (u : ℂ) : ℂ :=
  u * bSeries u

/-- Unfolding lemma for `uMap`. -/
theorem uMap_def (u : ℂ) : uMap u = u * bSeries u := rfl

private lemma analyticAt_bSeries : AnalyticAt ℂ bSeries 0 := by
  refine AnalyticAt.cexp (analyticAt_const.mul ?_)
  exact hasFPowerSeriesOnBall_aSeries.analyticAt.clog (by simp)

/-- Analyticity of `uMap` at `0`. -/
theorem analyticAt_uMap : AnalyticAt ℂ uMap 0 :=
  analyticAt_id.mul analyticAt_bSeries

/-- Value `bSeries 0 = 1`. -/
@[simp] theorem bSeries_zero : bSeries 0 = 1 := by
  simp [bSeries]

/-- Value `uMap 0 = 0`. -/
@[simp] theorem uMap_zero : uMap 0 = 0 := by
  simp [uMap]

/-- Limit `bSeries u → 1` as `u → 0`. -/
theorem tendsto_bSeries_zero : Tendsto bSeries (𝓝 (0 : ℂ)) (𝓝 1) := by
  simpa [bSeries_zero] using analyticAt_bSeries.continuousAt.tendsto

private lemma hasDerivAt_uMap_zero : HasDerivAt uMap 1 0 := by
  have hb : HasDerivAt bSeries (deriv bSeries 0) 0 :=
    analyticAt_bSeries.differentiableAt.hasDerivAt
  have hm := (hasDerivAt_id (0 : ℂ)).mul hb
  refine hm.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl) |>.congr_deriv ?_
  simp

/-- Non-vanishing of `deriv uMap 0`. -/
theorem deriv_uMap_zero_ne_zero : deriv uMap 0 ≠ 0 := by
  rw [hasDerivAt_uMap_zero.deriv]
  exact one_ne_zero

/-- Local analytic inverse `u = V(w)` of `w = U(u)` near `w = 0`. -/
noncomputable def vMap (w : ℂ) : ℂ :=
  HasStrictDerivAt.localInverse uMap (deriv uMap 0) 0 (analyticAt_uMap.hasStrictDerivAt)
    deriv_uMap_zero_ne_zero w

/-- Analyticity of `vMap` at `0`. -/
theorem analyticAt_vMap : AnalyticAt ℂ vMap 0 := by
  have h := analyticAt_uMap.analyticAt_localInverse deriv_uMap_zero_ne_zero
  rwa [uMap_zero] at h

@[simp] theorem vMap_zero : vMap 0 = 0 := by
  have h := (analyticAt_uMap.hasStrictDerivAt.hasStrictFDerivAt_equiv
    deriv_uMap_zero_ne_zero).localInverse_apply_image
  rw [uMap_zero] at h
  exact h

/-- Local left inverse property `vMap (uMap u) = u` near `u = 0`. -/
theorem eventually_vMap_uMap : ∀ᶠ u in 𝓝 (0 : ℂ), vMap (uMap u) = u :=
  (analyticAt_uMap.hasStrictDerivAt).eventually_left_inverse deriv_uMap_zero_ne_zero

/-- Local right inverse property `uMap (vMap w) = w` near `w = 0`. -/
theorem eventually_uMap_vMap : ∀ᶠ w in 𝓝 (0 : ℂ), uMap (vMap w) = w := by
  have h := (analyticAt_uMap.hasStrictDerivAt).eventually_right_inverse deriv_uMap_zero_ne_zero
  rwa [uMap_zero] at h

/-- Local square identity `bSeries u ^ 2 = aSeries u` near `u = 0`. -/
theorem eventually_bSeries_sq : ∀ᶠ u in 𝓝 (0 : ℂ), bSeries u ^ 2 = aSeries u := by
  have ha_ne : ∀ᶠ u in 𝓝 (0 : ℂ), aSeries u ≠ 0 :=
    hasFPowerSeriesOnBall_aSeries.analyticAt.continuousAt.eventually_ne (by simp)
  filter_upwards [ha_ne] with u hu
  rw [bSeries, ← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (aSeries u)) = Complex.log (aSeries u) := by
    push_cast; ring
  rw [h2, Complex.exp_log hu]

/-- Transformed integrand `Ψ(w) = (S₁(V(w)) * B(V(w))) / (6 * S₃(V(w)))`, holomorphic at `0` with
`Ψ(0) = 1`. -/
noncomputable def psiFun (w : ℂ) : ℂ :=
  (s1Series (vMap w) * bSeries (vMap w)) / (6 * s3Series (vMap w))

/-- Unfolding lemma for `psiFun`. -/
theorem psiFun_def (w : ℂ) :
    psiFun w = (s1Series (vMap w) * bSeries (vMap w)) / (6 * s3Series (vMap w)) := rfl

/-- Local composition identity `psiFun (uMap u) = (s1Series u * bSeries u) / (6 * s3Series u)` near
`u = 0`. -/
theorem eventually_psiFun_uMap :
    ∀ᶠ u in 𝓝 (0 : ℂ), psiFun (uMap u) = (s1Series u * bSeries u) / (6 * s3Series u) := by
  filter_upwards [eventually_vMap_uMap] with u hu
  rw [psiFun_def, hu]

/-- Analyticity of `psiFun` at `0`. -/
theorem analyticAt_psiFun : AnalyticAt ℂ psiFun 0 := by
  have hs1 : AnalyticAt ℂ (fun w ↦ s1Series (vMap w)) 0 :=
    (hasFPowerSeriesOnBall_s1Series.analyticAt.comp_of_eq analyticAt_vMap vMap_zero)
  have hb : AnalyticAt ℂ (fun w ↦ bSeries (vMap w)) 0 :=
    (analyticAt_bSeries.comp_of_eq analyticAt_vMap vMap_zero)
  have hs3 : AnalyticAt ℂ (fun w ↦ 6 * s3Series (vMap w)) 0 :=
    analyticAt_const.mul
      (hasFPowerSeriesOnBall_s3Series.analyticAt.comp_of_eq analyticAt_vMap vMap_zero)
  refine (hs1.mul hb).div hs3 ?_
  simp

@[simp] theorem psiFun_zero : psiFun 0 = 1 := by
  simp [psiFun]

private lemma eventually_psiFun_real : ∀ᶠ x : ℝ in 𝓝 0, (psiFun (x : ℂ)).im = 0 := by
  have hofReal : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
  have ha_pos : ∀ᶠ x : ℝ in 𝓝 0, 0 < (aSeries (x : ℂ)).re := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (aSeries (x : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := aSeries) (f := Complex.ofReal)
          (by simpa using hasFPowerSeriesOnBall_aSeries.analyticAt.continuousAt) hofReal)
    exact hcont.eventually (eventually_gt_nhds (by simp))
  have hb_real : ∀ᶠ x : ℝ in 𝓝 0, (bSeries (x : ℂ)).im = 0 := by
    filter_upwards [ha_pos] with x hx
    have ha_eq : aSeries (x : ℂ) = ((aSeries (x : ℂ)).re : ℂ) :=
      Complex.ext rfl (aSeries_ofReal_im x)
    rw [bSeries, ha_eq, ← Complex.ofReal_log hx.le]
    have hexp : ((1 / 2 : ℂ) * ((Real.log (aSeries (x : ℂ)).re : ℝ) : ℂ)) =
        (((1 / 2) * Real.log (aSeries (x : ℂ)).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hu_real : ∀ᶠ x : ℝ in 𝓝 0, (uMap (x : ℂ)).im = 0 := by
    filter_upwards [hb_real] with x hx
    have hb_eq : bSeries (x : ℂ) = ((bSeries (x : ℂ)).re : ℂ) := Complex.ext rfl hx
    rw [uMap, hb_eq, ← Complex.ofReal_mul, Complex.ofReal_im]
  let uReal : ℝ → ℝ := fun x ↦ (uMap (x : ℂ)).re
  have huReal_deriv : HasStrictDerivAt uReal 1 0 := by
    have hd : HasDerivAt uReal 1 0 := by
      have hcomp : HasDerivAt (fun x : ℝ ↦ uMap (x : ℂ)) 1 0 := by
        simpa using hasDerivAt_uMap_zero.comp_ofReal
      simpa [uReal, Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp)
    have hcont : ContDiffAt ℝ 1 uReal 0 := (analyticAt_uMap.re_ofReal).contDiffAt
    exact hcont.hasStrictDerivAt hd one_ne_zero
  let vReal : ℝ → ℝ := HasStrictDerivAt.localInverse uReal 1 0 huReal_deriv one_ne_zero
  have hvReal_cont : ContinuousAt vReal 0 := by
    have h0 : uReal 0 = 0 := by simp [uReal]
    have hc := (huReal_deriv.hasStrictFDerivAt_equiv one_ne_zero).localInverse_continuousAt
    rw [h0] at hc
    exact hc
  have hvReal_right : ∀ᶠ y : ℝ in 𝓝 0, uReal (vReal y) = y := by
    simpa [uReal, vReal] using huReal_deriv.eventually_right_inverse (hf' := one_ne_zero)
  have hv0 : vReal 0 = 0 := by
    have h := (huReal_deriv.hasStrictFDerivAt_equiv one_ne_zero).localInverse_apply_image
    simpa [vReal, HasStrictDerivAt.localInverse, uReal] using h
  have hv_comp : ∀ᶠ y : ℝ in 𝓝 0, vMap (uMap ((vReal y : ℝ) : ℂ)) = ((vReal y : ℝ) : ℂ) := by
    have ht : Tendsto (fun y : ℝ ↦ ((vReal y : ℝ) : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
      simpa [hv0, Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.comp_of_eq hvReal_cont hv0).tendsto
    exact ht.eventually eventually_vMap_uMap
  have hu_comp : ∀ᶠ y : ℝ in 𝓝 0, (uMap ((vReal y : ℝ) : ℂ)).im = 0 := by
    have ht : Tendsto vReal (𝓝 0) (𝓝 0) := by simpa [hv0] using hvReal_cont.tendsto
    exact ht.eventually hu_real
  have hv_real : ∀ᶠ y : ℝ in 𝓝 0, (vMap (y : ℂ)).im = 0 := by
    filter_upwards [hvReal_right, hv_comp, hu_comp] with y hy_inv hv_c hu_im
    have hu_eq : uMap ((vReal y : ℝ) : ℂ) = (y : ℂ) := by
      apply Complex.ext
      · exact hy_inv
      · simp [hu_im]
    rw [← hu_eq, hv_c, Complex.ofReal_im]
  have hvb_real : ∀ᶠ y : ℝ in 𝓝 0, (bSeries (vMap (y : ℂ))).im = 0 := by
    have hv_cont : ContinuousAt (fun y : ℝ ↦ (vMap (y : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := vMap) (f := Complex.ofReal)
          (by simpa [vMap_zero] using analyticAt_vMap.continuousAt) hofReal)
    have hvb : ∀ᶠ y : ℝ in 𝓝 0, (bSeries (((vMap (y : ℂ)).re : ℝ) : ℂ)).im = 0 := by
      have hv0' : (vMap ((0 : ℝ) : ℂ)).re = 0 := by simp
      have ht : Tendsto (fun y : ℝ ↦ (vMap (y : ℂ)).re) (𝓝 0) (𝓝 0) := by
        simpa [hv0'] using hv_cont.tendsto
      exact ht.eventually hb_real
    filter_upwards [hv_real, hvb] with y hy hby
    have hveq : vMap (y : ℂ) = (((vMap (y : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hy
    rwa [hveq]
  filter_upwards [hv_real, hvb_real] with y hy hby
  have hveq : vMap (y : ℂ) = (((vMap (y : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hy
  have hs1_eq : s1Series (vMap (y : ℂ)) = ((s1Series (vMap (y : ℂ))).re : ℂ) :=
    Complex.ext rfl (by rw [hveq]; exact s1Series_ofReal_im _)
  have hs3_eq : s3Series (vMap (y : ℂ)) = ((s3Series (vMap (y : ℂ))).re : ℂ) :=
    Complex.ext rfl (by rw [hveq]; exact s3Series_ofReal_im _)
  have hb_eq : bSeries (vMap (y : ℂ)) = ((bSeries (vMap (y : ℂ))).re : ℂ) :=
    Complex.ext rfl hby
  rw [psiFun, hs1_eq, hs3_eq, hb_eq]
  have hreal : (((s1Series (vMap (y : ℂ))).re : ℂ) * ((bSeries (vMap (y : ℂ))).re : ℂ)) /
      (6 * ((s3Series (vMap (y : ℂ))).re : ℂ)) =
      ((((s1Series (vMap (y : ℂ))).re * (bSeries (vMap (y : ℂ))).re) /
        (6 * (s3Series (vMap (y : ℂ))).re) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, Complex.ofReal_im]

/-- Power series expansion of `psiFun` at `0`. -/
noncomputable def psiSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ iteratedDeriv n psiFun 0 / (n.factorial : ℂ))

/-- `psiFun` admits `psiSeries` as its power series at `0`. -/
theorem hasFPowerSeriesAt_psiFun : HasFPowerSeriesAt psiFun psiSeries 0 :=
  analyticAt_psiFun.hasFPowerSeriesAt

/-- Real Taylor coefficients `aₙ` of `psiFun` at `0` (`Ψ(w) = ∑ aₙ w^n`). -/
noncomputable def psiCoeff (n : ℕ) : ℝ :=
  (psiSeries.coeff n).re

private lemma psiSeries_coeff_im_eq_zero (n : ℕ) : (psiSeries.coeff n).im = 0 := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_psiFun
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hr₁_pos' : (0 : ℝ) < r₁ := mod_cast hr₁_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp eventually_psiFun_real
  set ρ : ℝ := min r₁ r₂
  have hρ_pos : 0 < ρ := lt_min hr₁_pos' hr₂_pos
  have hball_sub : Metric.ball (0 : ℂ) ρ ⊆ Metric.eball 0 r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖z‖ₑ < (r₁ : ENNReal) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos').mpr (hz.trans_le (min_le_left _ _))
    exact hlt.trans hr₁_lt
  have hdiff_on : DifferentiableOn ℂ psiFun (Metric.ball 0 ρ) :=
    fun z hz ↦ (hr.analyticOnNhd z (hball_sub hz)).differentiableAt.differentiableWithinAt
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k psiFun) (Metric.ball 0 ρ) := by
    intro k
    induction k with
    | zero => simpa using hdiff_on
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv Metric.isOpen_ball
  have hiter_im : ∀ k : ℕ, ∀ x : ℝ, |x| < ρ → (iteratedDeriv k psiFun (x : ℂ)).im = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa using hr₂ (by simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _))
    | succ k ih =>
      intro x hx
      have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hx
      have hdC :
          HasDerivAt (iteratedDeriv k psiFun) (iteratedDeriv (k + 1) psiFun (x : ℂ)) (x : ℂ) := by
        rw [iteratedDeriv_succ]
        exact ((hiter_diff k) (x : ℂ) hx_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx_ball) |>.hasDerivAt
      have hdR : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k psiFun (t : ℂ)).im)
          ((iteratedDeriv (k + 1) psiFun (x : ℂ)).im) x := by
        simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdC.comp_ofReal
      have hev0 : (fun t : ℝ ↦ (iteratedDeriv k psiFun (t : ℂ)).im) =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have htri : |t| ≤ |t - x| + |x| := by
          simpa [sub_add_cancel] using abs_add_le (t - x) x
        exact ih t (lt_of_le_of_lt htri (by linarith))
      simpa using ((hdR.congr_of_eventuallyEq hev0.symm).deriv).symm
  have him0 : (iteratedDeriv n psiFun 0).im = 0 := by
    simpa using hiter_im n 0 (by simpa using hρ_pos)
  rw [psiSeries, FormalMultilinearSeries.coeff_ofScalars, div_eq_mul_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, him0]
  ring

/-- Exact realness identity `psiSeries.coeff n = (psiCoeff n : ℂ)` for all `n : ℕ`. -/
theorem psiSeries_coeff_eq (n : ℕ) : psiSeries.coeff n = (psiCoeff n : ℂ) :=
  Complex.ext rfl (psiSeries_coeff_im_eq_zero n)

/-! ### Exact Rational Taylor Coefficients via Horner Polynomial Identities -/

private lemma sum_range_11_s1Coeff (u : ℂ) :
    (∑ k ∈ Finset.range 11, s1Coeff k * u ^ k) = s1Poly u := by
  rw [s1Poly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, s1Coeff, Nat.factorial]
  ring

private lemma sum_range_11_s3Coeff (u : ℂ) :
    (∑ k ∈ Finset.range 11, s3Coeff k * u ^ k) = s3Poly u := by
  rw [s3Poly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, s3Coeff, Nat.factorial]
  ring

private lemma sum_range_11_aCoeff (u : ℂ) :
    (∑ k ∈ Finset.range 11, aCoeff k * u ^ k) = aPoly u := by
  rw [aPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, aCoeff, Nat.factorial]
  ring

private lemma isBigO_ofScalars_sub_sum {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤) (N : ℕ) :
    (fun u : ℂ ↦ f u - ∑ k ∈ Finset.range N, c k * u ^ k) =O[𝓝 0] fun u ↦ ‖u‖ ^ N := by
  have hO := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  refine hO.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [zero_add]
  congr 1
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]

private lemma isBigO_pow_mul_continuousAt {g : ℂ → ℂ} (hg : ContinuousAt g 0) (k : ℕ) :
    (fun u : ℂ ↦ u ^ k * g u) =O[𝓝 0] fun u ↦ ‖u‖ ^ k := by
  have hgb : (fun u : ℂ ↦ g u) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    hg.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpow : (fun u : ℂ ↦ u ^ k) =O[𝓝 0] fun u ↦ ‖u‖ ^ k :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun u ↦ by simp⟩
  simpa using hpow.mul hgb

private lemma isBigO_pow_mono_nhds {m n : ℕ} (hmn : m ≤ n) :
    (fun u : ℂ ↦ ‖u‖ ^ n) =O[𝓝 0] fun u ↦ ‖u‖ ^ m := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg u) hu.le hmn

private lemma bSeries_sub_poly_isBigO :
    (fun u : ℂ ↦ bSeries u - bPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
  have ha : (fun u : ℂ ↦ aSeries u - aPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    simpa [sum_range_11_aCoeff] using isBigO_ofScalars_sub_sum hasFPowerSeriesOnBall_aSeries 11
  have hq : (fun u : ℂ ↦ bPoly u ^ 2 - aPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    simp_rw [poly_step_B]
    exact isBigO_pow_mul_continuousAt continuous_qBPoly.continuousAt 11
  have hsq : (fun u : ℂ ↦ bSeries u ^ 2 - bPoly u ^ 2) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    refine (ha.sub hq).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_bSeries_sq] with u hu
    rw [hu]
    ring
  have hsum_lim : Tendsto (fun u : ℂ ↦ bSeries u + bPoly u) (𝓝 0) (𝓝 2) := by
    have hcont : ContinuousAt (fun u : ℂ ↦ bSeries u + bPoly u) 0 :=
      analyticAt_bSeries.continuousAt.add continuous_bPoly.continuousAt
    simpa [bPoly_zero, one_add_one_eq_two] using hcont.tendsto
  have hsum_lb : ∀ᶠ u : ℂ in 𝓝 0, 1 ≤ ‖bSeries u + bPoly u‖ := by
    have hlim_norm : Tendsto (fun u : ℂ ↦ ‖bSeries u + bPoly u‖) (𝓝 0) (𝓝 2) := by
      simpa using hsum_lim.norm
    exact hlim_norm.eventually (eventually_ge_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨C, hC⟩ := hsq.bound
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC, hsum_lb] with u hu hlb
  have hmul : ‖bSeries u - bPoly u‖ * 1 ≤ ‖bSeries u - bPoly u‖ * ‖bSeries u + bPoly u‖ :=
    mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
  rw [mul_one, ← norm_mul, show (bSeries u - bPoly u) * (bSeries u + bPoly u) =
      bSeries u ^ 2 - bPoly u ^ 2 by ring] at hmul
  exact hmul.trans hu

private lemma horner_step_isBigO {k : ℕ} (hk : k ≤ 9) {tCurr tNext qStep : ℂ → ℂ}
    (hstep : ∀ u : ℂ, psiPolyCoeff k + (u * bPoly u) * tNext u = tCurr u + u ^ (11 - k) * qStep u)
    (hq : ContinuousAt qStep 0)
    (hnext : (fun u : ℂ ↦ hHorner (10 - (k + 1)) (u * bPoly u) - tNext u) =O[𝓝 0]
      fun u ↦ ‖u‖ ^ (10 - k)) :
    (fun u : ℂ ↦ hHorner (10 - k) (u * bPoly u) - tCurr u) =O[𝓝 0]
      fun u ↦ ‖u‖ ^ (11 - k) := by
  have hw : (fun u : ℂ ↦ u * bPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 1 := by
    simpa using isBigO_pow_mul_continuousAt continuous_bPoly.continuousAt 1
  have hmul : (fun u : ℂ ↦ (u * bPoly u) * (hHorner (10 - (k + 1)) (u * bPoly u) - tNext u)) =O[𝓝 0]
      fun u ↦ ‖u‖ ^ (11 - k) := by
    refine (hw.mul hnext).congr' EventuallyEq.rfl (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← pow_add, show 1 + (10 - k) = 11 - k by omega]
  have hrem : (fun u : ℂ ↦ u ^ (11 - k) * qStep u) =O[𝓝 0] fun u ↦ ‖u‖ ^ (11 - k) :=
    isBigO_pow_mul_continuousAt hq (11 - k)
  refine (hmul.add hrem).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hm : 10 - k = (10 - (k + 1)) + 1 := by omega
  have hk' : 10 - ((10 - (k + 1)) + 1) = k := by omega
  rw [hm, hHorner_succ, hk']
  linear_combination -(hstep u)

private lemma psiPoly_uPoly_sub_tPoly0_isBigO :
    (fun u : ℂ ↦ psiPoly (u * bPoly u) - tPoly0 u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
  have h10 : (fun u : ℂ ↦ hHorner (10 - 10) (u * bPoly u) - psiPolyCoeff 10) =O[𝓝 0]
      fun u ↦ ‖u‖ ^ (10 - 9) := by
    have hzero : (fun u : ℂ ↦ hHorner (10 - 10) (u * bPoly u) - psiPolyCoeff 10) = 0 := by
      ext u; simp
    rw [hzero]
    exact Asymptotics.isBigO_zero _ _
  have h9 := horner_step_isBigO (by decide : 9 ≤ 9) poly_step_9
    continuous_qStepPoly9.continuousAt h10
  have h8 := horner_step_isBigO (by decide : 8 ≤ 9) poly_step_8
    continuous_qStepPoly8.continuousAt h9
  have h7 := horner_step_isBigO (by decide : 7 ≤ 9) poly_step_7
    continuous_qStepPoly7.continuousAt h8
  have h6 := horner_step_isBigO (by decide : 6 ≤ 9) poly_step_6
    continuous_qStepPoly6.continuousAt h7
  have h5 := horner_step_isBigO (by decide : 5 ≤ 9) poly_step_5
    continuous_qStepPoly5.continuousAt h6
  have h4 := horner_step_isBigO (by decide : 4 ≤ 9) poly_step_4
    continuous_qStepPoly4.continuousAt h5
  have h3 := horner_step_isBigO (by decide : 3 ≤ 9) poly_step_3
    continuous_qStepPoly3.continuousAt h4
  have h2 := horner_step_isBigO (by decide : 2 ≤ 9) poly_step_2
    continuous_qStepPoly2.continuousAt h3
  have h1 := horner_step_isBigO (by decide : 1 ≤ 9) poly_step_1
    continuous_qStepPoly1.continuousAt h2
  have h0 := horner_step_isBigO (by decide : 0 ≤ 9) poly_step_0
    continuous_qStepPoly0.continuousAt h1
  simpa [hHorner_ten] using h0

private lemma psiPoly_sub_psiPoly_uPoly_isBigO :
    (fun u : ℂ ↦ psiPoly (u * bSeries u) - psiPoly (u * bPoly u)) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
  have hsub : ∀ z₁ z₂ : ℂ,
      psiPoly z₁ - psiPoly z₂ =
        (z₁ - z₂) * ∑ k ∈ Finset.range 11, psiPolyCoeff k *
          ∑ j ∈ Finset.range k, z₁ ^ j * z₂ ^ (k - 1 - j) := by
    intro z₁ z₂
    rw [← sum_range_11_psiPolyCoeff z₁, ← sum_range_11_psiPolyCoeff z₂, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, mul_left_comm]
    congr 1
    rw [mul_comm]
    exact (geom_sum₂_mul z₁ z₂ k).symm
  let R : ℂ → ℂ := fun u ↦
    u * ∑ k ∈ Finset.range 11, psiPolyCoeff k *
      ∑ j ∈ Finset.range k, (u * bSeries u) ^ j * (u * bPoly u) ^ (k - 1 - j)
  have hR_cont : ContinuousAt R 0 := by
    have hb1 : ContinuousAt bSeries 0 := analyticAt_bSeries.continuousAt
    have hb2 : ContinuousAt bPoly 0 := continuous_bPoly.continuousAt
    unfold R
    fun_prop
  have hR_O : R =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    hR_cont.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
  have hid : (fun u : ℂ ↦ psiPoly (u * bSeries u) - psiPoly (u * bPoly u)) =
      fun u : ℂ ↦ (bSeries u - bPoly u) * R u := by
    ext u
    rw [hsub (u * bSeries u) (u * bPoly u)]
    dsimp [R]
    ring
  rw [hid]
  simpa using bSeries_sub_poly_isBigO.mul hR_O

private lemma psiFun_sub_psiPoly_isBigO :
    (fun w : ℂ ↦ psiFun w - psiPoly w) =O[𝓝 0] fun w ↦ ‖w‖ ^ 11 := by
  have hs1 : (fun u : ℂ ↦ s1Series u - s1Poly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    simpa [sum_range_11_s1Coeff] using isBigO_ofScalars_sub_sum hasFPowerSeriesOnBall_s1Series 11
  have hs3 : (fun u : ℂ ↦ s3Series u - s3Poly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    simpa [sum_range_11_s3Coeff] using isBigO_ofScalars_sub_sum hasFPowerSeriesOnBall_s3Series 11
  have hb : (fun u : ℂ ↦ bSeries u - bPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 :=
    bSeries_sub_poly_isBigO
  have hpsi_u : (fun u : ℂ ↦ psiPoly (u * bSeries u) - tPoly0 u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
    refine (psiPoly_sub_psiPoly_uPoly_isBigO.add psiPoly_uPoly_sub_tPoly0_isBigO).congr'
      (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only; ring
  have hnum_u : (fun u : ℂ ↦
      s1Series u * bSeries u - 6 * s3Series u * psiPoly (u * bSeries u)) =O[𝓝 0]
      fun u ↦ ‖u‖ ^ 11 := by
    have hs1_bd : s1Series =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      hasFPowerSeriesOnBall_s1Series.analyticAt.continuousAt.norm.isBoundedUnder_le.isBigO_const
        (one_ne_zero : (1 : ℝ) ≠ 0)
    have hb_bd : bPoly =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      continuous_bPoly.continuousAt.norm.isBoundedUnder_le.isBigO_const
        (one_ne_zero : (1 : ℝ) ≠ 0)
    have hs3_bd : (fun u : ℂ ↦ 6 * s3Series u) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (hasFPowerSeriesOnBall_s3Series.analyticAt.continuousAt.const_mul
        6).norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
    have ht0_bd : tPoly0 =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      continuous_tPoly0.continuousAt.norm.isBoundedUnder_le.isBigO_const
        (one_ne_zero : (1 : ℝ) ≠ 0)
    have hq_fin : (fun u : ℂ ↦ s1Poly u * bPoly u - 6 * s3Poly u * tPoly0 u) =O[𝓝 0]
        fun u ↦ ‖u‖ ^ 11 := by
      simp_rw [poly_step_final]
      exact isBigO_pow_mul_continuousAt continuous_qFinalPoly.continuousAt 11
    have hpart1 : (fun u : ℂ ↦ s1Series u * (bSeries u - bPoly u)) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
      simpa using hs1_bd.mul hb
    have hpart2 : (fun u : ℂ ↦ (s1Series u - s1Poly u) * bPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
      simpa using hs1.mul hb_bd
    have hpart3 : (fun u : ℂ ↦
        6 * s3Series u * (psiPoly (u * bSeries u) - tPoly0 u)) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 := by
      simpa using hs3_bd.mul hpsi_u
    have hpart4 : (fun u : ℂ ↦ 6 * (s3Series u - s3Poly u) * tPoly0 u) =O[𝓝 0]
        fun u ↦ ‖u‖ ^ 11 := by
      have h6 : (fun u : ℂ ↦ 6 * (s3Series u - s3Poly u)) =O[𝓝 0] fun u ↦ ‖u‖ ^ 11 :=
        hs3.const_mul_left 6
      simpa using h6.mul ht0_bd
    refine (((hpart1.add hpart2).add hq_fin).sub (hpart3.add hpart4)).congr'
      (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only; ring
  have hv_tend : Tendsto vMap (𝓝 0) (𝓝 0) := by
    simpa [vMap_zero] using analyticAt_vMap.continuousAt.tendsto
  have hnum_w := hnum_u.comp_tendsto hv_tend
  have hv_lin : (fun w : ℂ ↦ vMap w) =O[𝓝 0] fun w ↦ w := by
    simpa [vMap_zero] using analyticAt_vMap.differentiableAt.hasDerivAt.isBigO_sub
  have hv_pow : (fun w : ℂ ↦ ‖vMap w‖ ^ 11) =O[𝓝 0] fun w ↦ ‖w‖ ^ 11 := by
    simpa using hv_lin.norm_norm.pow 11
  have hnum_w' := hnum_w.trans hv_pow
  have hs3_lb : ∀ᶠ w : ℂ in 𝓝 0, (1 / 2 : ℝ) ≤ ‖6 * s3Series (vMap w)‖ := by
    have hcont : ContinuousAt (fun w : ℂ ↦ ‖6 * s3Series (vMap w)‖) 0 :=
      ((hasFPowerSeriesOnBall_s3Series.analyticAt.comp_of_eq
        analyticAt_vMap vMap_zero).continuousAt.const_mul 6).norm
    have hval0 : ‖6 * s3Series (vMap 0)‖ = 1 := by
      simp [vMap_zero, s3Series_zero]
    have hlim : Tendsto (fun w : ℂ ↦ ‖6 * s3Series (vMap w)‖) (𝓝 0) (𝓝 1) :=
      hval0 ▸ hcont.tendsto
    filter_upwards [hlim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with w hw
    exact hw.le
  obtain ⟨C, hC⟩ := hnum_w'.bound
  refine Asymptotics.isBigO_iff.mpr ⟨2 * max C 0, ?_⟩
  filter_upwards [hC, hs3_lb, eventually_uMap_vMap] with w hw hlb hu_inv
  have hden_ne : 6 * s3Series (vMap w) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlb)
  have hs3_ne : s3Series (vMap w) ≠ 0 := fun h0 ↦ hden_ne (by simp [h0])
  have hu_eq : vMap w * bSeries (vMap w) = w := hu_inv
  have hdiff : psiFun w - psiPoly w =
      (s1Series (vMap w) * bSeries (vMap w) - 6 * s3Series (vMap w) * psiPoly (vMap w *
        bSeries (vMap w))) / (6 * s3Series (vMap w)) := by
    rw [psiFun, hu_eq]
    field_simp [hs3_ne]
  rw [hdiff, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 11)]
  have hw' : ‖s1Series (vMap w) * bSeries (vMap w) -
      6 * s3Series (vMap w) * psiPoly (vMap w * bSeries (vMap w))‖ ≤ max C 0 * ‖w‖ ^ 11 := by
    have hw_le : ‖s1Series (vMap w) * bSeries (vMap w) -
        6 * s3Series (vMap w) * psiPoly (vMap w * bSeries (vMap w))‖ ≤ C * ‖w‖ ^ 11 := by
      simpa [hu_eq, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 11)] using hw
    exact hw_le.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg (norm_nonneg w) 11))
  calc ‖s1Series (vMap w) * bSeries (vMap w) -
          6 * s3Series (vMap w) * psiPoly (vMap w * bSeries (vMap w))‖ / ‖6 * s3Series (vMap w)‖
    _ ≤ (max C 0 * ‖w‖ ^ 11) / (1 / 2 : ℝ) :=
        div_le_div₀ (by positivity) hw' (by norm_num) hlb
    _ = (2 * max C 0) * ‖w‖ ^ 11 := by ring

private lemma coeff_eq_of_hasFPowerSeriesAt_of_isBigO {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (c : ℕ → ℂ) (N : ℕ)
    (hO : (fun w : ℂ ↦ f w - ∑ k ∈ Finset.range N, c k * w ^ k) =O[𝓝 0] fun w ↦ ‖w‖ ^ N) :
    ∀ k < N, p.coeff k = c k := by
  let d : ℕ → ℂ := fun k ↦ p.coeff k - c k
  have hpO := hp.isBigO_sub_partialSum_pow N
  have hsumO : (fun w : ℂ ↦ ∑ k ∈ Finset.range N, d k * w ^ k) =O[𝓝 0] fun w ↦ ‖w‖ ^ N := by
    refine (hO.sub hpO).congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    dsimp only [d]
    rw [zero_add, FormalMultilinearSeries.partialSum]
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
    rw [show (f w - ∑ k ∈ Finset.range N, c k * w ^ k) -
        (f w - ∑ k ∈ Finset.range N, w ^ k * p.coeff k) =
        ∑ k ∈ Finset.range N, w ^ k * p.coeff k - ∑ k ∈ Finset.range N, c k * w ^ k by ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  intro k hk
  induction k using Nat.strong_induction_on with | _ k ih
  have hk_le : k + 1 ≤ N := hk
  have hsumO_k : (fun w : ℂ ↦ ∑ j ∈ Finset.range N, d j * w ^ j) =O[𝓝 0]
      fun w ↦ ‖w‖ ^ (k + 1) :=
    hsumO.trans (isBigO_pow_mono_nhds hk_le)
  have hsplit : ∀ w : ℂ, w ≠ 0 →
      (∑ j ∈ Finset.range N, d j * w ^ j) / w ^ k =
        d k + ∑ j ∈ Finset.Ico (k + 1) N, d j * w ^ (j - k) := by
    intro w hw
    have hsplit_sum : (∑ j ∈ Finset.range N, d j * w ^ j) =
        (∑ j ∈ Finset.range k, d j * w ^ j) +
          (d k * w ^ k + ∑ j ∈ Finset.Ico (k + 1) N, d j * w ^ j) := by
      rw [← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_sum_Ico_succ_bot hk]
    have hprev : (∑ j ∈ Finset.range k, d j * w ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp [d, ih j hj (hj.trans hk)]
    rw [hsplit_sum, hprev, zero_add, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hw),
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hjk : j = (j - k) + k := by omega
    have hpow : w ^ j = w ^ (j - k) * w ^ k := by
      conv_lhs => rw [hjk, pow_add]
    rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hw)]
  have hlim_zero : Tendsto (fun w : ℂ ↦ (∑ j ∈ Finset.range N, d j * w ^ j) / w ^ k)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hO_ne := hsumO_k.mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    obtain ⟨C, hC⟩ := hO_ne.bound
    have htop : Tendsto (fun w : ℂ ↦ C * ‖w‖) (𝓝[≠] 0) (𝓝 (C * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [norm_zero, mul_zero] at htop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, hC] with w (hw : w ≠ 0) hbd
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw) k)]
    simpa [pow_succ', mul_assoc] using hbd
  have hlim_sum : Tendsto (fun w : ℂ ↦ ∑ j ∈ Finset.Ico (k + 1) N, d j * w ^ (j - k))
      (𝓝[≠] 0) (𝓝 0) := by
    have hlim_term : ∀ j ∈ Finset.Ico (k + 1) N,
        Tendsto (fun w : ℂ ↦ d j * w ^ (j - k)) (𝓝[≠] 0) (𝓝 0) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hpos : j - k ≠ 0 := by omega
      have hcont : ContinuousAt (fun w : ℂ ↦ d j * w ^ (j - k)) 0 := by fun_prop
      have h0 : d j * (0 : ℂ) ^ (j - k) = 0 := by simp [zero_pow hpos]
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hfin : ∀ s : Finset ℕ, (∀ j ∈ s, Tendsto (fun w : ℂ ↦ d j * w ^ (j - k)) (𝓝[≠] 0) (𝓝 0)) →
        Tendsto (fun w : ℂ ↦ ∑ j ∈ s, d j * w ^ (j - k)) (𝓝[≠] 0) (𝓝 0) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        simp_rw [Finset.sum_insert ha]
        simpa using (hs a (Finset.mem_insert_self a s)).add
          (ihs fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact hfin (Finset.Ico (k + 1) N) hlim_term
  have hlim_dk : Tendsto (fun w : ℂ ↦ d k + ∑ j ∈ Finset.Ico (k + 1) N, d j * w ^ (j - k))
      (𝓝[≠] 0) (𝓝 (d k)) := by
    simpa using tendsto_const_nhds.add hlim_sum
  have hlim_eq : Tendsto (fun w : ℂ ↦ (∑ j ∈ Finset.range N, d j * w ^ j) / w ^ k)
      (𝓝[≠] 0) (𝓝 (d k)) :=
    hlim_dk.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ (hsplit w hw).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_eq hlim_zero)

private lemma psiSeries_coeff_lt_11 {k : ℕ} (hk : k < 11) :
    psiSeries.coeff k = psiPolyCoeff k := by
  refine coeff_eq_of_hasFPowerSeriesAt_of_isBigO hasFPowerSeriesAt_psiFun psiPolyCoeff 11 ?_ k hk
  simpa [sum_range_11_psiPolyCoeff] using psiFun_sub_psiPoly_isBigO

private lemma psiCoeff_eq_of_lt_11 {k : ℕ} (hk : k < 11) :
    psiCoeff k = (psiPolyCoeff k).re := by
  rw [psiCoeff, psiSeries_coeff_lt_11 hk]

/-- Exact Taylor coefficient `psiCoeff 0 = 1`. -/
theorem psiCoeff_zero : psiCoeff 0 = 1 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 1 = 2 / 15`. -/
theorem psiCoeff_one : psiCoeff 1 = 2 / 15 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 2 = 1 / 840`. -/
theorem psiCoeff_two : psiCoeff 2 = 1 / 840 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 3 = -1 / 23625`. -/
theorem psiCoeff_three : psiCoeff 3 = -1 / 23625 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 4 = 7 / 4752000`. -/
theorem psiCoeff_four : psiCoeff 4 = 7 / 4752000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 5 = -353 / 7094587500`. -/
theorem psiCoeff_five : psiCoeff 5 = -353 / 7094587500 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 6 = 44081 / 27243216000000`. -/
theorem psiCoeff_six : psiCoeff 6 = 44081 / 27243216000000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 7 = -761 / 15196606425000`. -/
theorem psiCoeff_seven : psiCoeff 7 = -761 / 15196606425000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 8 = 1495665023 / 1034828111116800000000`. -/
theorem psiCoeff_eight : psiCoeff 8 = 1495665023 / 1034828111116800000000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 9 = -3196177 / 85754450056275000000`. -/
theorem psiCoeff_nine : psiCoeff 9 = -3196177 / 85754450056275000000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Exact Taylor coefficient `psiCoeff 10 = 136866795413 / 179935911960989184000000000`. -/
theorem psiCoeff_ten : psiCoeff 10 = 136866795413 / 179935911960989184000000000 := by
  rw [psiCoeff_eq_of_lt_11 (by decide)]
  simp

/-- Continuity of `s3Series` at `0`. -/
theorem continuousAt_s3Series_zero : ContinuousAt s3Series 0 :=
  hasFPowerSeriesOnBall_s3Series.analyticAt.continuousAt

/-- Partial sum formula `psiSeries.partialSum N w = ∑ k ∈ Finset.range N, (psiCoeff k : ℂ) * w ^ k`
for all `N : ℕ` and `w : ℂ`. -/
theorem psiSeries_partialSum_eq (N : ℕ) (w : ℂ) :
    psiSeries.partialSum N w = ∑ k ∈ Finset.range N, (psiCoeff k : ℂ) * w ^ k := by
  rw [FormalMultilinearSeries.partialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, psiSeries_coeff_eq, smul_eq_mul, mul_comm]

/-- Convergent power-series representation `HasSum (fun n ↦ (psiCoeff n : ℂ) * w ^ n) (psiFun w)`
near `w = 0`. -/
theorem eventually_hasSum_psiFun :
    ∀ᶠ w : ℂ in 𝓝 0, HasSum (fun n : ℕ ↦ (psiCoeff n : ℂ) * w ^ n) (psiFun w) := by
  filter_upwards [hasFPowerSeriesAt_psiFun.eventually_hasSum] with w hw
  rw [zero_add] at hw
  refine hw.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, psiSeries_coeff_eq, smul_eq_mul, mul_comm]

/-- Cubic Taylor expansion `vMap w = w - (1 / 60) * w^2 + (1 / 2520) * w^3 + O(‖w‖^4)` near
`w = 0`. -/
theorem vMap_sub_cubic_isBigO :
    (fun w : ℂ ↦ vMap w - (w - (1 / 60 : ℂ) * w ^ 2 + (1 / 2520 : ℂ) * w ^ 3)) =O[𝓝 0]
      fun w ↦ ‖w‖ ^ 4 := by
  let v3 : ℂ → ℂ := fun w ↦ w - (1 / 60 : ℂ) * w ^ 2 + (1 / 2520 : ℂ) * w ^ 3
  let b2 : ℂ → ℂ := fun u ↦ 1 + (1 / 60 : ℂ) * u + (1 / 6300 : ℂ) * u ^ 2
  have hb_b2 : (fun u : ℂ ↦ bSeries u - b2 u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 3 := by
    have h1 : (fun u : ℂ ↦ bSeries u - bPoly u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 3 :=
      bSeries_sub_poly_isBigO.trans (isBigO_pow_mono_nhds (by decide : 3 ≤ 11))
    have h2 : (fun u : ℂ ↦ bPoly u - b2 u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 3 := by
      have hrem : (fun u : ℂ ↦ u ^ 3 * bPolyRem3 u) =O[𝓝 0] fun u ↦ ‖u‖ ^ 3 :=
        isBigO_pow_mul_continuousAt continuous_bPolyRem3.continuousAt 3
      refine hrem.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
      exact (bPoly_sub_quad_eq u).symm
    exact (h1.add h2).congr' (Eventually.of_forall fun u ↦ by dsimp only; ring) EventuallyEq.rfl
  have hv3_tend : Tendsto v3 (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt v3 0 := by dsimp [v3]; fun_prop
    simpa [v3] using hc.tendsto
  have hv3_lin : v3 =O[𝓝 0] fun w : ℂ ↦ ‖w‖ ^ 1 := by
    let r3 : ℂ → ℂ := fun w ↦ 1 - (1 / 60 : ℂ) * w + (1 / 2520 : ℂ) * w ^ 2
    have hr3 : (fun w : ℂ ↦ w ^ 1 * r3 w) =O[𝓝 0] fun w ↦ ‖w‖ ^ 1 :=
      isBigO_pow_mul_continuousAt (by dsimp [r3]; fun_prop) 1
    exact hr3.congr' (Eventually.of_forall fun w ↦ by dsimp [v3, r3]; ring) EventuallyEq.rfl
  have hcomp_b : (fun w : ℂ ↦ bSeries (v3 w) - b2 (v3 w)) =O[𝓝 0] fun w ↦ ‖w‖ ^ 3 := by
    have h1 := hb_b2.comp_tendsto hv3_tend
    have h2 : (fun w : ℂ ↦ ‖v3 w‖ ^ 3) =O[𝓝 0] fun w ↦ ‖w‖ ^ 3 := by
      simpa using hv3_lin.norm_left.pow 3
    exact h1.trans h2
  have hu_v3 : (fun w : ℂ ↦ uMap (v3 w) - w) =O[𝓝 0] fun w ↦ ‖w‖ ^ 4 := by
    have hp1 : (fun w : ℂ ↦ v3 w * (bSeries (v3 w) - b2 (v3 w))) =O[𝓝 0] fun w ↦ ‖w‖ ^ 4 := by
      refine (hv3_lin.mul hcomp_b).congr' EventuallyEq.rfl (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    let q3 : ℂ → ℂ := fun w ↦
      (1 / 100800 : ℂ) + w * ((1 / 9922500 : ℂ) + w * ((-1 / 226800000 : ℂ) +
      w * ((17 / 133358400000 : ℂ) + w * ((-1 / 800150400000 : ℂ) +
      w * (1 / 100818950400000 : ℂ)))))
    have hp2 : (fun w : ℂ ↦ v3 w * b2 (v3 w) - w) =O[𝓝 0] fun w ↦ ‖w‖ ^ 4 := by
      have hq : (fun w : ℂ ↦ w ^ 4 * q3 w) =O[𝓝 0] fun w ↦ ‖w‖ ^ 4 :=
        isBigO_pow_mul_continuousAt (by dsimp [q3]; fun_prop) 4
      refine hq.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
      dsimp [v3, b2, q3]; ring
    refine (hp1.add hp2).congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    dsimp only [uMap]; ring
  obtain ⟨L, hL_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((analyticAt_vMap.eventually_analyticAt).and
      (analyticAt_vMap.deriv.continuousAt.eventually
        (Metric.ball_mem_nhds (deriv vMap 0) one_pos)))
  have hlip : ∀ z z' : ℂ, z' ∈ Metric.ball (0 : ℂ) L → z ∈ Metric.ball (0 : ℂ) L →
      ‖vMap z - vMap z'‖ ≤ (‖deriv vMap 0‖ + 1) * ‖z - z'‖ := by
    intro z z' hz' hz
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (hball hy).1.differentiableAt)
      (fun y hy ↦ ?_) (convex_ball 0 L) hz' hz
    have hlt : ‖deriv vMap y - deriv vMap 0‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hball hy).2
    linarith [norm_sub_norm_le (deriv vMap y) (deriv vMap 0)]
  have hu_tend : Tendsto (fun w : ℂ ↦ uMap (v3 w)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def, uMap_zero] using
      (analyticAt_uMap.continuousAt.tendsto.comp hv3_tend)
  obtain ⟨C, hC⟩ := hu_v3.bound
  set K := ‖deriv vMap 0‖ + 1
  have hK_nn : 0 ≤ K := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨K * C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hL_pos,
    hu_tend.eventually (Metric.ball_mem_nhds (0 : ℂ) hL_pos),
    hv3_tend.eventually eventually_vMap_uMap, hC] with w hw_ball hu_ball hv_left hbd
  have hle := hlip w (uMap (v3 w)) hu_ball hw_ball
  rw [hv_left] at hle
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) 4)] at hbd ⊢
  calc ‖vMap w - v3 w‖ ≤ K * ‖w - uMap (v3 w)‖ := hle
    _ = K * ‖uMap (v3 w) - w‖ := by rw [norm_sub_rev]
    _ ≤ K * (C * ‖w‖ ^ 4) := mul_le_mul_of_nonneg_left hbd hK_nn
    _ = (K * C) * ‖w‖ ^ 4 := by ring

end

end Papers.arxiv_2504_04992
