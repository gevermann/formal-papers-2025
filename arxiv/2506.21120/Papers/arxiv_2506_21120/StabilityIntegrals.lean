module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.LinearizedStability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation-of-Parameters Integrals and Antiderivative Bounds

This module formalizes the variation-of-parameters antiderivative `variationAntideriv`, the
integrability of `U₁(s) (s + α) sech(s / β)` on `ℝ`, its semi-infinite integral on `Set.Iic zt`,
and the exact improper integral `∫_{-∞}^∞ U₁(s) (s + α) sech(s / β) ds = β² / 2` from Section 5
of Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `variationAntideriv`, `hasDerivAt_variationAntideriv`, `integrable_u1_mul_w1`,
  `integral_Iic_u1_mul_w1`, `integral_u1_mul_w1`: antiderivative, integrability, and exact
  improper integral evaluation (`\eqref{e:v1c}`, lines 631–638).

## Source correspondence

- `Main_ArXiv.tex`, Section 5 (`\eqref{e:v1c}`, lines 630–638).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology MeasureTheory

public section

/-- Antiderivative `-(u / 2) sech² u + (1 / 2) tanh u - (c / 2) sech² u` (`\eqref{e:v1c}`). -/
@[expose] noncomputable def variationAntideriv (c u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u * (Real.sech u) ^ 2 + (1 / 2 : ℝ) * Real.tanh u - (c / 2 : ℝ) * (Real.sech u) ^ 2

theorem variationAntideriv_def (c u : ℝ) : variationAntideriv c u = -(1 / 2 : ℝ) * u *
    (Real.sech u) ^ 2 + (1 / 2 : ℝ) * Real.tanh u - (c / 2 : ℝ) * (Real.sech u) ^ 2 := rfl

/-- Derivative of `variationAntideriv c u` equals `(u + c) * tanh u * sech² u`. -/
theorem hasDerivAt_variationAntideriv (c u : ℝ) :
    HasDerivAt (variationAntideriv c) ((u + c) * Real.tanh u * (Real.sech u) ^ 2) u := by
  have hsec2 : HasDerivAt (fun s : ℝ ↦ (Real.sech s) ^ 2)
      (-2 * (Real.sech u) ^ 2 * Real.tanh u) u := by
    convert (Real.hasDerivAt_sech u).pow 2 using 1; ring
  have ht : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.tanh s) ((1 / 2 : ℝ) * (Real.sech u) ^ 2)
      u := (by convert Real.hasDerivAt_tanh u using 1; rw [Real.sech_def, one_div, inv_pow] :
    HasDerivAt Real.tanh (Real.sech u ^ 2) u).const_mul _
  have h1 := ((by simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) (-(1 / 2 : ℝ)) u)).mul hsec2
  rw [show variationAntideriv c = fun s ↦ -(1 / 2 : ℝ) * s * (Real.sech s) ^ 2 +
      (1 / 2 : ℝ) * Real.tanh s - (c / 2 : ℝ) * (Real.sech s) ^ 2 from
    funext fun s ↦ variationAntideriv_def c s]
  convert (h1.add ht).sub (hsec2.const_mul (c / 2 : ℝ)) using 1; ring

theorem abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [Real.one_sub_tanh_sq_eq_sech_sq u, sq_nonneg (Real.sech u)]

theorem sech_le_two_exp_neg_abs (u : ℝ) : Real.sech u ≤ 2 * Real.exp (-|u|) := by
  have hexp : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
    rcases abs_choice u with h | h <;> rw [h] <;> linarith [Real.exp_pos (-u), Real.exp_pos u]
  calc Real.sech u = (Real.cosh u)⁻¹ := Real.sech_def u
    _ ≤ (Real.exp |u| / 2)⁻¹ := inv_anti₀ (by positivity) (by rw [Real.cosh_eq]; linarith)
    _ = 2 * Real.exp (-|u|) := by rw [Real.exp_neg]; ring

theorem abs_mul_exp_neg_abs_le_one (u : ℝ) : |u| * Real.exp (-|u|) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos |u|)).mpr (by linarith [Real.add_one_le_exp |u|])

/-- For `-1 / 4 < μ` and `α : ℝ`, `s ↦ U₁(s) (s + α) sech(s / β)` is integrable on `ℝ`. -/
theorem integrable_u1_mul_w1 {μ : ℝ} (hμ : -1 / 4 < μ) (α : ℝ) :
    Integrable (fun s : ℝ ↦ prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ))) := by
  let b := beta μ; have hb : 0 < b := beta_pos hμ
  have hcont : Continuous (fun s : ℝ ↦ prefactorU1 μ s * ((s + α) * Real.sech (s / b))) := by
    have hd := continuous_id.div_const b; simp only [prefactorU1_def]
    exact ((continuous_const.mul (Real.continuous_tanh.comp hd)).mul (Real.continuous_sech.comp
      hd)).mul ((continuous_id.add continuous_const).mul (Real.continuous_sech.comp hd))
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-|s / b|)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s / b|)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hb)) 0).congr_fun
        (fun s hs ↦ by
          rw [abs_of_pos (div_pos hs hb), div_eq_mul_inv]
          simp [mul_comm, ← div_eq_mul_inv]) measurableSet_Ioi
    have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-|s / b|)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (one_div_pos.mpr hb) 0).congr_fun
        (fun s hs ↦ by
          rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hb.le), div_eq_mul_inv]
          simp [mul_comm, ← div_eq_mul_inv]) measurableSet_Iic
    exact integrableOn_univ.mp (by rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact h2.union h1)
  refine (hint.const_mul (2 * (b + |α|))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  set u := s / b
  have h1 : |s + α| ≤ b * |u| + |α| := (abs_add_le s α).trans_eq
    (by rw [show s = b * u by dsimp [u]; field_simp, abs_mul, abs_of_pos hb])
  have hsec2 : Real.sech u ^ 2 ≤ 4 * Real.exp (-|u|) := by
    have hmul := mul_le_mul (sech_le_two_exp_neg_abs u) (Real.sech_le_one u)
      (Real.sech_pos u).le (by positivity)
    linarith [Real.exp_pos (-|u|), show Real.sech u ^ 2 = Real.sech u * Real.sech u by ring]
  have hsec2_u : Real.sech u ^ 2 * |u| ≤ 4 * Real.exp (-|u|) := by
    have hsq := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sech_pos u).le (sech_le_two_exp_neg_abs u) 2) (abs_nonneg u)
    nlinarith [abs_mul_exp_neg_abs_le_one u, Real.exp_pos (-|u|)]
  rw [Real.norm_eq_abs, prefactorU1_def]
  change |(1 / 2 : ℝ) * Real.tanh u * Real.sech u * ((s + α) * Real.sech u)| ≤ _
  rw [show (1 / 2 : ℝ) * Real.tanh u * Real.sech u * ((s + α) * Real.sech u) =
      (1 / 2 : ℝ) * Real.tanh u * (Real.sech u ^ 2 * (s + α)) by ring, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg (Real.sech u))]
  calc (1 / 2 : ℝ) * |Real.tanh u| * (Real.sech u ^ 2 * |s + α|)
      ≤ (1 / 2 : ℝ) * 1 * (Real.sech u ^ 2 * (b * |u| + |α|)) := by gcongr; exact abs_tanh_le_one u
    _ = (1 / 2 : ℝ) * (b * (Real.sech u ^ 2 * |u|) + |α| * Real.sech u ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * (b * (4 * Real.exp (-|u|)) + |α| * (4 * Real.exp (-|u|))) := by gcongr
    _ = 2 * (b + |α|) * Real.exp (-|u|) := by ring

theorem variationAntideriv_tendsto_atTop (c : ℝ) :
    Tendsto (variationAntideriv c) atTop (nhds (1 / 2 : ℝ)) := by
  have husech : Tendsto (fun u : ℝ ↦ u * (Real.sech u) ^ 2) atTop (nhds 0) := by
    refine squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ mul_nonneg hu (sq_nonneg _)) ?_
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have hs := (sech_le_two_exp_neg_abs u).trans_eq (by rw [abs_of_nonneg hu])
    have hsq : Real.sech u ^ 2 ≤ 2 * Real.exp (-u) := by
      simpa [sq] using mul_le_mul hs (Real.sech_le_one u) (Real.sech_pos u).le (by positivity)
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hsq hu
  rw [show variationAntideriv c = fun u : ℝ ↦ -(1 / 2 : ℝ) * (u * (Real.sech u) ^ 2) +
      (1 / 2 : ℝ) * Real.tanh u - (c / 2 : ℝ) * (Real.sech u) ^ 2 from
    funext fun u ↦ by rw [variationAntideriv_def]; ring]
  simpa using ((husech.const_mul (-(1 / 2 : ℝ))).add (Real.tendsto_tanh_atTop.const_mul
    (1 / 2 : ℝ))).sub ((Real.tendsto_sech_atTop.pow 2).const_mul (c / 2 : ℝ))

private lemma variationAntideriv_tendsto_atBot (c : ℝ) :
    Tendsto (variationAntideriv c) atBot (nhds (-(1 / 2 : ℝ))) := by
  have heq : variationAntideriv c = fun u : ℝ ↦ -variationAntideriv (-c) (-u) := by
    ext u; simp only [variationAntideriv_def, Real.sech_neg, Real.tanh_neg]; ring
  simpa [heq] using ((variationAntideriv_tendsto_atTop (-c)).comp tendsto_neg_atBot_atTop).neg

private lemma integral_interval_u1_mul_w1 {μ : ℝ} (hμ : -1 / 4 < μ) (α a b : ℝ) :
    ∫ s in a..b, prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ)) =
      ((beta μ) ^ 2 / 2) * variationAntideriv (α / beta μ) (b / beta μ) -
        ((beta μ) ^ 2 / 2) * variationAntideriv (α / beta μ) (a / beta μ) := by
  have hb : beta μ ≠ 0 := beta_ne_zero hμ
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦
      ((beta μ) ^ 2 / 2) * variationAntideriv (α / beta μ) (y / beta μ))
      (prefactorU1 μ x * ((x + α) * Real.sech (x / beta μ))) x := fun x ↦ by
    convert ((hasDerivAt_variationAntideriv (α / beta μ) (x / beta μ)).comp x
      ((hasDerivAt_id x).div_const (beta μ))).const_mul ((beta μ) ^ 2 / 2) using 1
    · ext y; rfl
    · rw [prefactorU1_def]; field_simp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (integrable_u1_mul_w1 hμ α).intervalIntegrable

theorem integral_Iic_u1_mul_w1 {μ : ℝ} (hμ : -1 / 4 < μ) (α zt : ℝ) :
    ∫ s in Set.Iic zt, prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ)) =
      ((beta μ) ^ 2 / 2) * (variationAntideriv (α / beta μ) (zt / beta μ) + 1 / 2) := by
  have hb := beta_pos hμ
  have h1 := intervalIntegral_tendsto_integral_Iic zt (integrable_u1_mul_w1 hμ α).integrableOn
    tendsto_id
  have h2 := (tendsto_const_nhds (x := ((beta μ) ^ 2 / 2) * variationAntideriv (α / beta μ)
    (zt / beta μ))).sub (((variationAntideriv_tendsto_atBot (α / beta μ)).comp
      (tendsto_id.atBot_div_const hb)).const_mul ((beta μ) ^ 2 / 2))
  rw [show ((beta μ) ^ 2 / 2) * variationAntideriv (α / beta μ) (zt / beta μ) -
      ((beta μ) ^ 2 / 2) * (-(1 / 2 : ℝ)) =
      ((beta μ) ^ 2 / 2) * (variationAntideriv (α / beta μ) (zt / beta μ) + 1 / 2) by ring] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun a ↦ (integral_interval_u1_mul_w1 hμ α a zt).symm)

/-- Exact improper integral `∫_{-∞}^∞ U₁(s) (s + α) sech(s / β) ds = β² / 2` (`\eqref{e:v1c}`). -/
theorem integral_u1_mul_w1 {μ : ℝ} (hμ : -1 / 4 < μ) (α : ℝ) :
    ∫ s : ℝ, prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ)) = (beta μ) ^ 2 / 2 := by
  have hb := beta_pos hμ
  have h1 := intervalIntegral_tendsto_integral (integrable_u1_mul_w1 hμ α)
    tendsto_neg_atTop_atBot tendsto_id
  have h2 := (((variationAntideriv_tendsto_atTop (α / beta μ)).comp
    (tendsto_id.atTop_div_const hb)).const_mul ((beta μ) ^ 2 / 2)).sub
    (((variationAntideriv_tendsto_atBot (α / beta μ)).comp
      (tendsto_neg_atTop_atBot.atBot_div_const hb)).const_mul ((beta μ) ^ 2 / 2))
  rw [show ((beta μ) ^ 2 / 2) * (1 / 2 : ℝ) - ((beta μ) ^ 2 / 2) * (-(1 / 2 : ℝ)) =
      (beta μ) ^ 2 / 2 by ring] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun R ↦ (integral_interval_u1_mul_w1 hμ α (-R) R).symm)

end

end Papers.arxiv_2506_21120
