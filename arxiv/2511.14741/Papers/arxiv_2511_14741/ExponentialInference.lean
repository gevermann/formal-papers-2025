module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_14741.ExponentialModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Exponential Pseudo-Poisson Correlation Limits, Table 1 Bounds, and Case IV Errata

Formalization of Section 2.3 and Table 1 of Jared N. Lakhani, "Pseudo-Poisson Distributions with
Nonlinear Conditional Rates" (arXiv:2511.14741). Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open Filter Topology

/-! ### Exponential, scaling, and Taylor-polynomial helpers -/

private lemma exp_rpow_eq (a b : ℝ) : (Real.exp a) ^ b = Real.exp (a * b) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]

private lemma tendsto_exp_sub_one_div_zero :
    Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
  refine ((by simpa using Real.hasDerivAt_exp 0 :
    HasDerivAt Real.exp 1 0).tendsto_slope_zero).congr fun t ↦ ?_
  simp only [zero_add, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_div_exp_sub_one_zero_right :
    Tendsto (fun t : ℝ ↦ t / (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_exp_sub_one_div_zero.inv₀ one_ne_zero).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht)
  rw [inv_one] at h; exact h.congr fun t ↦ inv_div _ _

private lemma tendsto_exp_mul_sub_one_div_zero_right (c : ℝ) :
    Tendsto (fun α : ℝ ↦ (Real.exp (α * c) - 1) / α) (𝓝[>] 0) (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp only [mul_zero, Real.exp_zero, sub_self, zero_div]; exact tendsto_const_nhds
  · have hc_cont : ContinuousAt (fun α : ℝ ↦ α * c) 0 := by fun_prop
    have hmul : Tendsto (fun α : ℝ ↦ α * c) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc_cont.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α); exact mul_ne_zero hα.ne' hc⟩
    have hlim := (tendsto_exp_sub_one_div_zero.comp hmul).mul_const c
    rw [one_mul] at hlim; refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [Function.comp_apply]; have hα0 := hα.ne'; field_simp

private lemma tendsto_exp_sub_exp_div_zero_right (a b : ℝ) :
    Tendsto (fun α : ℝ ↦ (Real.exp (α * a) - Real.exp (α * b)) / α) (𝓝[>] 0) (𝓝 (a - b)) :=
  ((tendsto_exp_mul_sub_one_div_zero_right a).sub
    (tendsto_exp_mul_sub_one_div_zero_right b)).congr fun _ ↦ by ring

private lemma tendsto_mul_const_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ α * c) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc_cont : ContinuousAt (fun α : ℝ ↦ α * c) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hc_cont.tendsto.mono_left nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α); exact mul_pos hα hc⟩

private lemma tendsto_one_sub_exp_neg : Tendsto (fun γ : ℝ ↦ 1 - Real.exp (-γ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

private lemma div_sqrt_eq_sqrt_div {a b : ℝ} (ha : 0 ≤ a) :
    a / Real.sqrt b = Real.sqrt (a ^ 2 / b) :=
  ((Real.sqrt_div (sq_nonneg a) b).trans (by rw [Real.sqrt_sq ha])).symm

private lemma sqrt_div_eq_sqrt_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a / b = Real.sqrt (a / b ^ 2) :=
  ((Real.sqrt_div ha (b ^ 2)).trans (by rw [Real.sqrt_sq hb])).symm

private lemma expRho_eq_scaled (α β γ δ : ℝ) :
    expRho α β γ δ = Real.sqrt α * β * (1 - Real.exp (-γ)) /
      Real.sqrt (β ^ 2 * (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1) +
        β * (Real.exp (2 * α * (1 - Real.exp (-γ))) - Real.exp (α * (1 - Real.exp (-γ)))) +
        δ * Real.exp (2 * α * (1 - Real.exp (-γ)))) := by
  rw [expRho_def, exp_rpow_eq, exp_rpow_eq, exp_rpow_eq]
  set ν := Real.exp (-γ); set t := 1 - ν; have hexp := Real.exp_pos (α * t)
  have hnum : Real.sqrt α * β * (1 - ν) * Real.exp (α * (ν - 1)) =
      Real.sqrt α * β * t / Real.exp (α * t) := by
    rw [show α * (ν - 1) = -(α * t) by dsimp only [t]; ring, Real.exp_neg]; dsimp only [t]; ring
  have e1 : Real.exp (2 * α * t) * Real.exp (α * (ν ^ 2 - 1)) = Real.exp (α * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have e2 : Real.exp (2 * α * t) * Real.exp (α * (2 * ν - 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; dsimp only [t]; ring
  have e3 : Real.exp (2 * α * t) * Real.exp (α * (ν - 1)) = Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have hden : Real.exp (2 * α * t) * (β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) -
      Real.exp (α * (2 * ν - 2))) + β * (1 - Real.exp (α * (ν - 1))) + δ) =
      β ^ 2 * (Real.exp (α * t ^ 2) - 1) + β * (Real.exp (2 * α * t) - Real.exp (α * t)) +
        δ * Real.exp (2 * α * t) := by linear_combination β ^ 2 * e1 - β ^ 2 * e2 - β * e3
  have hsq : Real.exp (2 * α * t) = Real.exp (α * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR : β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) - Real.exp (α * (2 * ν - 2))) +
      β * (1 - Real.exp (α * (ν - 1))) + δ = (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)) /
        Real.exp (α * t) ^ 2 := by
    rw [← hden, ← hsq]; have := Real.exp_ne_zero (2 * α * t); field_simp
  rw [hnum, hR, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hexp.le]
  have := hexp.ne'; field_simp

private lemma expRho_eq_sign_scaled {α β γ δ : ℝ} (hβ : β ≠ 0) :
    expRho α β γ δ = (β / |β|) * (Real.sqrt α * (1 - Real.exp (-γ)) /
      Real.sqrt ((Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1) +
        (Real.exp (2 * α * (1 - Real.exp (-γ))) - Real.exp (α * (1 - Real.exp (-γ)))) / β +
        δ * Real.exp (2 * α * (1 - Real.exp (-γ))) / β ^ 2)) := by
  rw [expRho_eq_scaled]; set t := 1 - Real.exp (-γ)
  rw [show β ^ 2 * (Real.exp (α * t ^ 2) - 1) + β * (Real.exp (2 * α * t) - Real.exp (α * t)) +
      δ * Real.exp (2 * α * t) = β ^ 2 * ((Real.exp (α * t ^ 2) - 1) +
        (Real.exp (2 * α * t) - Real.exp (α * t)) / β + δ * Real.exp (2 * α * t) / β ^ 2) by
      field_simp, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]; field_simp

private noncomputable abbrev t8 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320

private noncomputable abbrev t9 (x : ℝ) : ℝ := t8 x + x ^ 9 / 326592

private lemma t8_le_exp {x : ℝ} (hx : 0 ≤ x) : t8 x ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; dsimp only [t8]; linarith

private lemma exp_le_t9 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ t9 x := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 9)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; dsimp only [t9, t8]; linarith

private lemma exp_tangent_le (a y : ℝ) : Real.exp a * (1 + (y - a)) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp (y - a)] : 1 + (y - a) ≤ Real.exp (y - a))
    (Real.exp_pos a).le
  rwa [← Real.exp_add, add_sub_cancel] at h

private lemma exp_comb_gt_linear (A B q c z₁ z₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hc : 0 < c) (hz : z₁ ≤ z₂) (hd1 : A * q * Real.exp (q * z₁) + B * Real.exp z₁ < c)
    (hd2 : c < A * q * Real.exp (q * z₂) + B * Real.exp z₂)
    (hmid : 0 < A * Real.exp (q * z₁) + B * Real.exp z₁ - 1 - c * z₂) (y : ℝ) :
    c * y < A * Real.exp (q * y) + B * Real.exp y - 1 := by
  have hv1 : 0 < A * Real.exp (q * z₁) + B * Real.exp z₁ - 1 - c * z₁ := by nlinarith
  have hv2 : 0 < A * Real.exp (q * z₂) + B * Real.exp z₂ - 1 - c * z₂ := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hq)) hA
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hB]
  rcases le_or_gt y z₁ with hy1 | hy1
  · have hq1 := mul_le_mul_of_nonneg_left (exp_tangent_le (q * z₁) (q * y)) hA
    rw [show q * y - q * z₁ = q * (y - z₁) by ring] at hq1
    have h1 := mul_le_mul_of_nonneg_left (exp_tangent_le z₁ y) hB
    have hs := mul_nonneg (sub_nonneg.mpr hd1.le) (sub_nonneg.mpr hy1); linarith
  · rcases le_or_gt y z₂ with hy2 | hy2
    · have h1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy1.le hq)) hA
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy1.le) hB; nlinarith
    · have hq2 := mul_le_mul_of_nonneg_left (exp_tangent_le (q * z₂) (q * y)) hA
      rw [show q * y - q * z₂ = q * (y - z₂) by ring] at hq2
      have h2 := mul_le_mul_of_nonneg_left (exp_tangent_le z₂ y) hB
      have hs := mul_nonneg (sub_nonneg.mpr hd2.le) (sub_nonneg.mpr hy2.le); linarith

private lemma neg_div_sqrt_lt_of_sq {a d b : ℝ} (ha : a ≤ 0) (hd : 0 < d) (hb : 0 ≤ b)
    (hsq : b ^ 2 * d < a ^ 2) : a / Real.sqrt d < -b := by
  have hsd := Real.sqrt_pos.mpr hd
  have hlt : b * Real.sqrt d < -a := (sq_lt_sq₀ (mul_nonneg hb hsd.le) (neg_nonneg.mpr ha)).mp
    (by rw [mul_pow, Real.sq_sqrt hd.le, neg_sq]; exact hsq)
  rw [div_lt_iff₀ hsd]; linarith

private lemma abs_div_sqrt_lt_of_sq {a d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hsq : a ^ 2 < b ^ 2 * d) : |a / Real.sqrt d| < b := by
  have hsd := Real.sqrt_pos.mpr hd; rw [abs_div, abs_of_pos hsd, div_lt_iff₀ hsd]
  exact (sq_lt_sq₀ (abs_nonneg a) (mul_nonneg hb hsd.le)).mp
    (by rw [sq_abs, mul_pow, Real.sq_sqrt hd.le]; exact hsq)


/-! ### Correlation limits, Table 1 bounds, and Case IV erratum (`main.tex:401-513`) -/

/-- For `0 < δ`, `expRho α β γ δ → 0` as `α → 0+` (`main.tex:402`). -/
theorem tendsto_expRho_alpha_zero_right {β γ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun α : ℝ ↦ expRho α β γ δ) (𝓝[>] 0) (𝓝 0) := by
  have hc_den : ContinuousAt (fun α : ℝ ↦
      β ^ 2 * (Real.exp (α * ((Real.exp (-γ)) ^ 2 - 1)) -
        Real.exp (α * (2 * Real.exp (-γ) - 2))) +
        β * (1 - Real.exp (α * (Real.exp (-γ) - 1))) + δ) 0 := by fun_prop
  have hc : ContinuousAt (fun α : ℝ ↦ Real.sqrt α * β * (1 - Real.exp (-γ)) *
      Real.exp (α * (Real.exp (-γ) - 1)) /
      Real.sqrt (β ^ 2 * (Real.exp (α * ((Real.exp (-γ)) ^ 2 - 1)) -
        Real.exp (α * (2 * Real.exp (-γ) - 2))) +
        β * (1 - Real.exp (α * (Real.exp (-γ) - 1))) + δ)) 0 := by
    refine ContinuousAt.div (by fun_prop) (Real.continuous_sqrt.continuousAt.comp hc_den) ?_
    simp only [zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, zero_add]
    exact (Real.sqrt_pos.mpr hδ).ne'
  have hc' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp_rw [expRho_def, exp_rpow_eq]
  have h0 : Real.sqrt 0 * β * (1 - Real.exp (-γ)) * Real.exp (0 * (Real.exp (-γ) - 1)) /
      Real.sqrt (β ^ 2 * (Real.exp (0 * (Real.exp (-γ) ^ 2 - 1)) -
        Real.exp (0 * (2 * Real.exp (-γ) - 2))) +
        β * (1 - Real.exp (0 * (Real.exp (-γ) - 1))) + δ) = 0 := by simp
  rwa [h0] at hc'

private lemma tendsto_expRho_delta_zero_of_den_pos {β γ : ℝ} (hγ : 0 < γ)
    (hden_pos : 0 < β ^ 2 * (1 - Real.exp (-γ)) ^ 2 + β * (1 - Real.exp (-γ))) :
    Tendsto (fun α : ℝ ↦ expRho α β γ 0) (𝓝[>] 0)
      (𝓝 (β * (1 - Real.exp (-γ)) /
        Real.sqrt (β ^ 2 * (1 - Real.exp (-γ)) ^ 2 + β * (1 - Real.exp (-γ))))) := by
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hlim_den : Tendsto (fun α : ℝ ↦ β ^ 2 * ((Real.exp (α * t ^ 2) - 1) / α) +
      β * ((Real.exp (α * (2 * t)) - Real.exp (α * t)) / α))
      (𝓝[>] 0) (𝓝 (β ^ 2 * t ^ 2 + β * t)) := by
    rw [show β ^ 2 * t ^ 2 + β * t = β ^ 2 * t ^ 2 + β * (2 * t - t) by ring]
    exact ((tendsto_exp_mul_sub_one_div_zero_right (t ^ 2)).const_mul (β ^ 2)).add
      ((tendsto_exp_sub_exp_div_zero_right (2 * t) t).const_mul β)
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_den)
    (Real.sqrt_pos.mpr hden_pos).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [expRho_eq_scaled, show 1 - Real.exp (-γ) = t from rfl]
  have hsq : Real.sqrt (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
      β * (Real.exp (2 * α * t) - Real.exp (α * t)) + 0 * Real.exp (2 * α * t)) =
      Real.sqrt α * Real.sqrt (β ^ 2 * ((Real.exp (α * t ^ 2) - 1) / α) +
        β * ((Real.exp (α * (2 * t)) - Real.exp (α * t)) / α)) := by
    rw [← Real.sqrt_mul hα.le]; congr 1
    rw [show Real.exp (α * (2 * t)) = Real.exp (2 * α * t) by congr 1; ring]
    have hα0 := hα.ne'; field_simp; ring
  rw [hsq]; have hsα := (Real.sqrt_pos.mpr hα).ne'; field_simp

/-- When `δ = 0, 0 < β, 0 < γ`, `expRho α β γ 0` converges to a nonzero limit at `α → 0+`. -/
theorem tendsto_expRho_alpha_zero_right_delta_zero {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Tendsto (fun α : ℝ ↦ expRho α β γ 0) (𝓝[>] 0)
      (𝓝 (β * (1 - Real.exp (-γ)) /
        Real.sqrt (β ^ 2 * (1 - Real.exp (-γ)) ^ 2 + β * (1 - Real.exp (-γ))))) := by
  have ht_pos : 0 < 1 - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  exact tendsto_expRho_delta_zero_of_den_pos hγ (by positivity)

private lemma tendsto_expRho_beta_sign_lim {α γ δ s : ℝ} {F : Filter ℝ} (hα : 0 < α)
    (hγ : 0 < γ) (hs : Tendsto (fun β : ℝ ↦ β / |β|) F (𝓝 s))
    (h1 : Tendsto (fun β : ℝ ↦ (Real.exp (2 * α * (1 - Real.exp (-γ))) -
        Real.exp (α * (1 - Real.exp (-γ)))) / β) F (𝓝 0))
    (h2 : Tendsto (fun β : ℝ ↦ δ * Real.exp (2 * α * (1 - Real.exp (-γ))) / β ^ 2) F (𝓝 0))
    (h0 : ∀ᶠ β in F, β ≠ 0) :
    Tendsto (fun β : ℝ ↦ expRho α β γ δ) F
      (𝓝 (s * (Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1)))) := by
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hexp_pos : 0 < Real.exp (α * t ^ 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα (sq_pos_of_pos ht_pos)))
  have hden : Tendsto (fun β : ℝ ↦ (Real.exp (α * t ^ 2) - 1) +
      (Real.exp (2 * α * t) - Real.exp (α * t)) / β + δ * Real.exp (2 * α * t) / β ^ 2)
      F (𝓝 (Real.exp (α * t ^ 2) - 1)) := by simpa using (tendsto_const_nhds.add h1).add h2
  refine (hs.mul (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hexp_pos).ne')).congr' ?_
  filter_upwards [h0] with β hβ
  simp only [Pi.div_apply, Function.comp_apply]
  rw [expRho_eq_sign_scaled hβ, show 1 - Real.exp (-γ) = t from rfl]

/-- Full-model `β → ∞` limit (`main.tex:409`). -/
theorem tendsto_expRho_beta_atTop {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ ↦ expRho α β γ δ) atTop
      (𝓝 (Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1))) := by
  have hs : Tendsto (fun β : ℝ ↦ β / |β|) atTop (𝓝 1) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; rw [abs_of_pos hβ, div_self hβ.ne'])
  simpa using tendsto_expRho_beta_sign_lim hα hγ hs (tendsto_const_nhds.div_atTop tendsto_id)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; exact hβ.ne')

/-- Full-model `β → -∞` limit for fixed `δ` (`main.tex:439, 490`). -/
theorem tendsto_expRho_beta_atBot {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ ↦ expRho α β γ δ) atBot
      (𝓝 (-(Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1)))) := by
  have hs : Tendsto (fun β : ℝ ↦ β / |β|) atBot (𝓝 (-1)) := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ
        rw [abs_of_neg hβ, div_neg_self hβ.ne])
  have hsq : Tendsto (fun β : ℝ ↦ β ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) :
      Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop).comp tendsto_neg_atBot_atTop).congr
      fun _ ↦ by simp
  simpa using tendsto_expRho_beta_sign_lim hα hγ hs (tendsto_const_nhds.div_atBot tendsto_id)
    (tendsto_const_nhds.div_atTop hsq)
    (by filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ; exact hβ.ne)

private lemma tendsto_expRho_gamma_atTop_of_pos {α β δ : ℝ}
    (hden : 0 < β ^ 2 * (Real.exp α - 1) + β * (Real.exp (2 * α) - Real.exp α) +
      δ * Real.exp (2 * α)) :
    Tendsto (fun γ : ℝ ↦ expRho α β γ δ) atTop
      (𝓝 (Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)))) := by
  have hc : ContinuousAt (fun t : ℝ ↦ Real.sqrt α * β * t /
      Real.sqrt (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t))) 1 :=
    ContinuousAt.div (by fun_prop) (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (by simpa using (Real.sqrt_pos.mpr hden).ne')
  have heq : Real.sqrt α * β * 1 / Real.sqrt (β ^ 2 * (Real.exp (α * 1 ^ 2) - 1) +
      β * (Real.exp (2 * α * 1) - Real.exp (α * 1)) + δ * Real.exp (2 * α * 1)) =
      Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)) := by simp
  rw [← heq]
  exact (hc.tendsto.comp tendsto_one_sub_exp_neg).congr fun γ ↦ by
    simp only [Function.comp_apply, expRho_eq_scaled]

/-- Full-model iterated limit (`eq: full rho bounds 1`, `main.tex:409`). -/
theorem tendsto_expRho_full_pos_lim {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1))
      atTop (𝓝 (Real.sqrt (α / (Real.exp α - 1)))) := by
  have hden : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hc : ContinuousAt (fun t : ℝ ↦ Real.sqrt α * t / Real.sqrt (Real.exp (α * t ^ 2) - 1)) 1 :=
    ContinuousAt.div (by fun_prop) (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (by simpa using (Real.sqrt_pos.mpr hden).ne')
  have heq : Real.sqrt α * 1 / Real.sqrt (Real.exp (α * 1 ^ 2) - 1) =
      Real.sqrt (α / (Real.exp α - 1)) := by rw [one_pow, mul_one, mul_one, Real.sqrt_div hα.le]
  rw [← heq]; exact (hc.tendsto.comp tendsto_one_sub_exp_neg).congr fun _ ↦ rfl

/-- Full-model `γ → ∞` limit (`main.tex:407-409`) for fixed `0 < α, 0 < β, 0 ≤ δ`. -/
theorem tendsto_expRho_gamma_atTop_pos {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) :
    Tendsto (fun γ : ℝ ↦ expRho α β γ δ) atTop
      (𝓝 (Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)))) := by
  have he1 : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have he2 : 0 < Real.exp (2 * α) - Real.exp α := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  exact tendsto_expRho_gamma_atTop_of_pos (by positivity)

/-- Full-model commuted iterated limit (`eq: full rho bounds 1`, `main.tex:407-409`). -/
theorem tendsto_expRho_full_pos_lim_comm {α δ : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)))
      atTop (𝓝 (Real.sqrt (α / (Real.exp α - 1)))) := by
  have he1 : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h1 : Tendsto (fun β : ℝ ↦ (Real.exp (2 * α) - Real.exp α) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β : ℝ ↦ δ * Real.exp (2 * α) / β ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have hden : Tendsto (fun β : ℝ ↦ (Real.exp α - 1) +
      (Real.exp (2 * α) - Real.exp α) / β + δ * Real.exp (2 * α) / β ^ 2)
      atTop (𝓝 (Real.exp α - 1)) := by simpa using (tendsto_const_nhds.add h1).add h2
  rw [Real.sqrt_div hα.le]
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr he1).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ0 := hβ.ne'; simp only [Pi.div_apply, Function.comp_apply]
  have hsq : Real.sqrt (β ^ 2 * (Real.exp α - 1) +
      β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)) =
      β * Real.sqrt ((Real.exp α - 1) + (Real.exp (2 * α) - Real.exp α) / β +
        δ * Real.exp (2 * α) / β ^ 2) := by
    rw [show β ^ 2 * (Real.exp α - 1) + β * (Real.exp (2 * α) - Real.exp α) +
        δ * Real.exp (2 * α) = β ^ 2 * ((Real.exp α - 1) +
        (Real.exp (2 * α) - Real.exp α) / β + δ * Real.exp (2 * α) / β ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  rw [hsq]; field_simp

/-- Full-model `β → -∞` limit along the parameter-space boundary `δ = -β` (`main.tex:413`). -/
theorem tendsto_expRho_beta_atBot_neg_self {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun β : ℝ ↦ expRho α β γ (-β)) atBot
      (𝓝 (-(Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1)))) := by
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hexp_pos : 0 < Real.exp (α * t ^ 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα (sq_pos_of_pos ht_pos)))
  have hden : Tendsto (fun β : ℝ ↦ (Real.exp (α * t ^ 2) - 1) - Real.exp (α * t) / β)
      atBot (𝓝 (Real.exp (α * t ^ 2) - 1)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := Real.exp (α * t))).div_atBot tendsto_id)
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hexp_pos).ne').neg.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β hβ
  have hβ0 := hβ.ne; simp only [Pi.div_apply, Function.comp_apply]
  rw [expRho_eq_sign_scaled hβ0, abs_of_neg hβ, div_neg_self hβ0,
    show 1 - Real.exp (-γ) = t from rfl]
  have heq : (Real.exp (α * t ^ 2) - 1) + (Real.exp (2 * α * t) - Real.exp (α * t)) / β +
      (-β) * Real.exp (2 * α * t) / β ^ 2 = (Real.exp (α * t ^ 2) - 1) - Real.exp (α * t) / β := by
    field_simp; ring
  rw [heq]; ring

/-- Full-model negative iterated limit (`eq: full rho bounds 2`, `main.tex:413`). -/
theorem tendsto_expRho_full_neg_lim {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ -(Real.sqrt α * (1 - Real.exp (-γ)) /
        Real.sqrt (Real.exp (α * (1 - Real.exp (-γ)) ^ 2) - 1)))
      atTop (𝓝 (-Real.sqrt (α / (Real.exp α - 1)))) :=
  (tendsto_expRho_full_pos_lim hα).neg

/-- Asymptotic limit of the full-model upper bound (`main.tex:415`): `lim_{α→0+} = 1`. -/
theorem tendsto_sqrt_div_exp_sub_one_zero_right :
    Tendsto (fun α : ℝ ↦ Real.sqrt (α / (Real.exp α - 1))) (𝓝[>] 0) (𝓝 1) := by
  simpa [Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_div_exp_sub_one_zero_right

/-- Strict global correlation bounds `-1 < expRho α β γ δ < 1` under `IsExpParams`
(`main.tex:415`, Table 1). -/
theorem expRho_strict_bounds {α β γ δ : ℝ} (h : IsExpParams α β γ δ) :
    -1 < expRho α β γ δ ∧ expRho α β γ δ < 1 := by
  rw [isExpParams_iff] at h; rcases h with ⟨hα, hγ, hβ, hδ_ge, hδ_nn⟩
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hexp_gt : α * t ^ 2 < Real.exp (α * t ^ 2) - 1 := by
    linarith [Real.add_one_lt_exp (mul_pos hα (sq_pos_of_pos ht_pos)).ne']
  have hmean : 0 < β * (1 - Real.exp (-(α * t))) + δ := by
    have h1m : 0 < 1 - Real.exp (-(α * t)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα ht_pos)))
    have h1m_lt : 1 - Real.exp (-(α * t)) < 1 := sub_lt_self 1 (Real.exp_pos _)
    rcases lt_or_gt_of_ne hβ with hβn | hβp
    · exact lt_of_lt_of_le (mul_pos (neg_pos.mpr hβn) (Real.exp_pos _)) (by linarith)
    · positivity
  have htail : 0 < β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t) := by
    have hexp : Real.exp (2 * α * t) * Real.exp (-(α * t)) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t) =
        Real.exp (2 * α * t) * (β * (1 - Real.exp (-(α * t))) + δ) := by
      linear_combination β * hexp
    rw [heq]; exact mul_pos (Real.exp_pos _) hmean
  have hden : 0 < β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
      β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t) := by
    have hαt : 0 < α * t ^ 2 := mul_pos hα (sq_pos_of_pos ht_pos)
    have h1 := mul_pos (sq_pos_of_ne_zero hβ) (lt_trans hαt hexp_gt); linarith
  have hnum : (Real.sqrt α * β * t) ^ 2 < 1 ^ 2 *
      (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)) := by
    rw [show (Real.sqrt α * β * t) ^ 2 = β ^ 2 * (α * t ^ 2) by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring]
    nlinarith [sq_pos_of_ne_zero hβ]
  rw [expRho_eq_scaled]; exact abs_lt.mp (abs_div_sqrt_lt_of_sq hden zero_le_one hnum)

/-! #### Case I (`β = 1` and `β = -1`, `main.tex:416-430`) -/

/-- Case I (`β = 1`) limit as `δ → 0+` (`main.tex:418-420`). -/
theorem tendsto_expRho_caseI_pos_delta_zero {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun δ : ℝ ↦ expRho α 1 γ δ) (𝓝[>] 0) (𝓝 (expRho α 1 γ 0)) := by
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have he1 : 0 < Real.exp (α * t ^ 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα (sq_pos_of_pos ht_pos)))
  have he2 : 0 < Real.exp (2 * α * t) - Real.exp (α * t) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [mul_pos hα ht_pos]))
  have hc : ContinuousAt (fun δ : ℝ ↦ Real.sqrt α * 1 * t /
      Real.sqrt (1 ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        1 * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t))) 0 :=
    ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (Real.sqrt_pos.mpr (by linarith)).ne'
  simp_rw [expRho_eq_scaled]; exact hc.continuousWithinAt

/-- Case I (`β = 1`) iterated limit (`eq: case1 rho bounds 1`, `main.tex:420`). -/
theorem tendsto_expRho_caseI_pos_lim {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ expRho α 1 γ 0) atTop (𝓝 (Real.sqrt (α / (Real.exp (2 * α) - 1)))) := by
  have hden : 0 < (1 : ℝ) ^ 2 * (Real.exp α - 1) +
      1 * (Real.exp (2 * α) - Real.exp α) + 0 * Real.exp (2 * α) := by
    rw [show (1 : ℝ) ^ 2 * (Real.exp α - 1) + 1 * (Real.exp (2 * α) - Real.exp α) +
        0 * Real.exp (2 * α) = Real.exp (2 * α) - 1 by ring]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have h := tendsto_expRho_gamma_atTop_of_pos hden
  rwa [show Real.sqrt α * 1 / Real.sqrt ((1 : ℝ) ^ 2 * (Real.exp α - 1) +
      1 * (Real.exp (2 * α) - Real.exp α) + 0 * Real.exp (2 * α)) =
      Real.sqrt (α / (Real.exp (2 * α) - 1)) by
    rw [show (1 : ℝ) ^ 2 * (Real.exp α - 1) + 1 * (Real.exp (2 * α) - Real.exp α) +
        0 * Real.exp (2 * α) = Real.exp (2 * α) - 1 by ring, mul_one, Real.sqrt_div hα.le]] at h

/-- Asymptotic limit of the Case I (`β = 1`) upper bound (`main.tex:422`): `√2 / 2`. -/
theorem tendsto_caseI_pos_alpha_zero_right :
    Tendsto (fun α : ℝ ↦ Real.sqrt (α / (Real.exp (2 * α) - 1)))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2 / 2)) := by
  have h2 : Tendsto (fun α : ℝ ↦ 2 * α) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [mul_comm] using tendsto_mul_const_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)
  have hcomp : Tendsto (fun α : ℝ ↦ α / (Real.exp (2 * α) - 1)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    ((tendsto_div_exp_sub_one_zero_right.comp h2).div_const 2).congr fun α ↦ by
      simp only [Function.comp_apply]; ring
  have hval : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [sqrt_div_eq_sqrt_div zero_le_two zero_le_two]; norm_num
  rw [← hval]; exact (Real.continuous_sqrt.continuousAt.tendsto.comp hcomp).congr fun _ ↦ rfl

private lemma expRho_one_bounds_aux {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 ≤ δ) :
    0 < expRho α 1 γ δ ∧
      expRho α 1 γ δ < Real.sqrt ((1 - Real.exp (-γ)) / (1 + (1 - Real.exp (-γ)))) := by
  rw [expRho_eq_scaled]; set t := 1 - Real.exp (-γ); set u := α * t
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hu : 0 < u := mul_pos hα ht_pos
  have h1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h2 : u < Real.exp u - 1 := by linarith [Real.add_one_lt_exp hu.ne']
  have h3 : t * u < Real.exp (t * u) - 1 := by
    linarith [Real.add_one_lt_exp (mul_pos ht_pos hu).ne']
  set D := 1 ^ 2 * (Real.exp (α * t ^ 2) - 1) +
    1 * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)
  have he : Real.exp (2 * α * t) = Real.exp u * Real.exp u := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hD_eq : D = Real.exp u * (Real.exp u - 1) +
      (Real.exp (t * u) - 1) + δ * Real.exp (2 * α * t) := by
    have htu : α * t ^ 2 = t * u := by dsimp only [u]; ring
    dsimp only [D]; rw [he, htu]; change _ = _; dsimp only [u]; ring
  have hD_gt : (1 + t) * u < D := by
    rw [hD_eq]; have hδt := mul_nonneg hδ (Real.exp_pos (2 * α * t)).le
    have hmul : u < Real.exp u * (Real.exp u - 1) := by nlinarith
    nlinarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hsq : (Real.sqrt α * 1 * t) ^ 2 < (Real.sqrt (t / (1 + t))) ^ 2 * D := by
    rw [Real.sq_sqrt (by positivity), show (Real.sqrt α * 1 * t) ^ 2 = t * u by
      dsimp only [u]; rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring,
      div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 1 + t)]
    nlinarith
  exact ⟨div_pos (by positivity) (Real.sqrt_pos.mpr hD_pos),
    (abs_lt.mp (abs_div_sqrt_lt_of_sq hD_pos (Real.sqrt_nonneg _) hsq)).2⟩

/-- Sharp global Case I (`β = 1`) correlation bounds (`main.tex:422`, Table 1). -/
theorem expRho_caseI_pos_bounds {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 ≤ δ) :
    0 < expRho α 1 γ δ ∧ expRho α 1 γ δ < Real.sqrt 2 / 2 := by
  obtain ⟨hpos, hlt⟩ := expRho_one_bounds_aux hα hγ hδ
  have ht_pos : 0 < 1 - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have ht_lt : 1 - Real.exp (-γ) < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hhalf : (1 - Real.exp (-γ)) / (1 + (1 - Real.exp (-γ))) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hval : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [sqrt_div_eq_sqrt_div zero_le_two zero_le_two]; norm_num
  have hrt : Real.sqrt ((1 - Real.exp (-γ)) / (1 + (1 - Real.exp (-γ)))) < Real.sqrt 2 / 2 := by
    rw [← hval]; exact Real.sqrt_lt_sqrt (by positivity) hhalf
  exact ⟨hpos, hlt.trans hrt⟩

/-- Case I (`β = -1`) limit as `δ → 1+` (`main.tex:425-427`). -/
theorem tendsto_expRho_caseI_neg_delta_one {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun δ : ℝ ↦ expRho α (-1) γ δ) (𝓝[>] 1) (𝓝 (expRho α (-1) γ 1)) := by
  set t := 1 - Real.exp (-γ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have hden : 0 < (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
      (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + 1 * Real.exp (2 * α * t) := by
    rw [show (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + 1 * Real.exp (2 * α * t) =
        (Real.exp (α * t ^ 2) - 1) + Real.exp (α * t) by ring]
    linarith [Real.one_lt_exp_iff.mpr (mul_pos hα (sq_pos_of_pos ht_pos)), Real.exp_pos (α * t)]
  have hc : ContinuousAt (fun δ : ℝ ↦ Real.sqrt α * (-1) * t /
      Real.sqrt ((-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t))) 1 :=
    ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (Real.sqrt_pos.mpr hden).ne'
  simp_rw [expRho_eq_scaled]; exact hc.continuousWithinAt

/-- Case I (`β = -1`) iterated limit (`eq: case1 neg rho bounds 1`, `main.tex:427`). -/
theorem tendsto_expRho_caseI_neg_lim {α : ℝ} (hα : 0 < α) :
    Tendsto (fun γ : ℝ ↦ expRho α (-1) γ 1) atTop
      (𝓝 (-Real.sqrt (α / (2 * Real.exp α - 1)))) := by
  have hden : 0 < (-1 : ℝ) ^ 2 * (Real.exp α - 1) +
      (-1) * (Real.exp (2 * α) - Real.exp α) + 1 * Real.exp (2 * α) := by
    rw [show (-1 : ℝ) ^ 2 * (Real.exp α - 1) + (-1) * (Real.exp (2 * α) - Real.exp α) +
        1 * Real.exp (2 * α) = 2 * Real.exp α - 1 by ring]
    linarith [Real.one_lt_exp_iff.mpr hα]
  have h := tendsto_expRho_gamma_atTop_of_pos hden
  rwa [show Real.sqrt α * (-1) / Real.sqrt ((-1 : ℝ) ^ 2 * (Real.exp α - 1) +
      (-1) * (Real.exp (2 * α) - Real.exp α) + 1 * Real.exp (2 * α)) =
      -Real.sqrt (α / (2 * Real.exp α - 1)) by
    rw [show (-1 : ℝ) ^ 2 * (Real.exp α - 1) + (-1) * (Real.exp (2 * α) - Real.exp α) +
        1 * Real.exp (2 * α) = 2 * Real.exp α - 1 by ring, Real.sqrt_div hα.le]; ring] at h

private lemma two_exp_sub_one_gt (y : ℝ) : (1000 / 482 : ℝ) ^ 2 * y < 2 * Real.exp y - 1 := by
  set c : ℝ := (1000 / 482 : ℝ) ^ 2; set y₁ : ℝ := 7663 / 10000; set y₂ : ℝ := 7666 / 10000
  have hy1_hi := mul_le_mul_of_nonneg_left
    (exp_le_t9 (x := y₁) (by norm_num) (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
  have hy1_lo := mul_le_mul_of_nonneg_left (t8_le_exp (x := y₁) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 2)
  have hy2_lo := mul_le_mul_of_nonneg_left (t8_le_exp (x := y₂) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 2)
  have h1 : 2 * t9 y₁ < c := by dsimp only [t9, t8, y₁, c]; norm_num
  have h2 : c < 2 * t8 y₂ := by dsimp only [t8, y₂, c]; norm_num
  have h3 : 0 < 2 * t8 y₁ - 1 - c * y₂ := by dsimp only [t8, y₁, y₂, c]; norm_num
  have h := exp_comb_gt_linear 0 2 1 c y₁ y₂ le_rfl (by norm_num) zero_le_one
    (by dsimp only [c]; positivity) (by dsimp only [y₁, y₂]; norm_num)
    (by linarith) (by linarith) (by linarith) y
  linarith

/-- Sharp global Case I (`β = -1`) correlation bounds (`main.tex:429`, Table 1). -/
theorem expRho_caseI_neg_bounds {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 1 ≤ δ) :
    -(482 / 1000) < expRho α (-1) γ δ ∧ expRho α (-1) γ δ < 0 := by
  rw [expRho_eq_scaled]; set t := 1 - Real.exp (-γ); set y := α * t ^ 2
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have ht_lt : t < 1 := sub_lt_self 1 (Real.exp_pos _)
  set D := (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
    (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)
  have hD_ge : 2 * Real.exp y - 1 < D := by
    have hD1 : (Real.exp y - 1) + Real.exp (α * t) ≤ D := by
      have := mul_nonneg (sub_nonneg.mpr hδ) (Real.exp_pos (2 * α * t)).le
      dsimp only [D, y]; linarith
    have hy_lt : y < α * t := calc y = α * t * t := by dsimp only [y]; ring
      _ < α * t * 1 := by gcongr
      _ = α * t := mul_one _
    linarith [Real.exp_lt_exp.mpr hy_lt]
  have hD_pos : 0 < D := by linarith [Real.one_lt_exp_iff.mpr (mul_pos hα (sq_pos_of_pos ht_pos))]
  have hbound : (1000 / 482 : ℝ) ^ 2 * y < D := lt_trans (two_exp_sub_one_gt y) hD_ge
  have hsq : (Real.sqrt α * (-1) * t) ^ 2 < (482 / 1000 : ℝ) ^ 2 * D := by
    rw [show (Real.sqrt α * (-1) * t) ^ 2 = y by
      dsimp only [y]; rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring]
    nlinarith [show (482 / 1000 : ℝ) ^ 2 * (1000 / 482 : ℝ) ^ 2 = 1 by norm_num]
  exact ⟨(abs_lt.mp (abs_div_sqrt_lt_of_sq hD_pos (by norm_num) hsq)).1,
    div_neg_of_neg_of_pos (by nlinarith [Real.sqrt_pos.mpr hα]) (Real.sqrt_pos.mpr hD_pos)⟩

/-- Concrete Case I (`β = -1`) witness (`main.tex:429`): `< -(4816 / 10000)`. -/
theorem expRho_caseI_neg_witness : expRho (76804 / 100000) (-1) 15 1 < -(4816 / 10000) := by
  rw [expRho_eq_scaled]; set α : ℝ := 76804 / 100000; set t : ℝ := 1 - Real.exp (-15)
  have ht_lo : 99999 / 100000 < t := by
    have h1 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 15 ≠ 0)
    rw [← Real.exp_nat_mul] at h1
    have hpow : (100000 : ℝ) < Real.exp 15 := by
      linarith [show (100000 : ℝ) < (5 / 2 : ℝ) ^ 15 by norm_num,
        show Real.exp ((15 : ℕ) * (1 : ℝ)) = Real.exp 15 by norm_num]
    have hinv : Real.exp (-15) < 1 / 100000 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hpow
    dsimp only [t]; linarith
  have ht_lt : t < 1 := sub_lt_self 1 (Real.exp_pos _)
  have ht_pos : 0 < t := lt_trans (by norm_num) ht_lo
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  have hexp_α := exp_le_t9 (x := α) hα_pos.le (by dsimp only [α]; norm_num)
  rw [show (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
      (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + 1 * Real.exp (2 * α * t) =
      (Real.exp (α * t ^ 2) - 1) + Real.exp (α * t) by ring]
  have hD_pos : 0 < (Real.exp (α * t ^ 2) - 1) + Real.exp (α * t) := by
    have h1 := Real.one_lt_exp_iff.mpr (mul_pos hα_pos (sq_pos_of_pos ht_pos))
    linarith [h1, Real.exp_pos (α * t)]
  have hD_lt : (Real.exp (α * t ^ 2) - 1) + Real.exp (α * t) < 2 * Real.exp α - 1 := by
    have ht2 : α * t ^ 2 < α := by dsimp only [α]; nlinarith
    have hαt : α * t < α := by dsimp only [α]; nlinarith
    linarith [Real.exp_lt_exp.mpr ht2, Real.exp_lt_exp.mpr hαt]
  have hpoly : (4816 / 10000 : ℝ) ^ 2 * (2 * t9 α - 1) < α * (99999 / 100000) ^ 2 := by
    dsimp only [t9, t8, α]; norm_num
  have ht_sq := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ ht_lo (by norm_num) (by norm_num : 2 ≠ 0)) hα_pos
  have hD_ub : (Real.exp (α * t ^ 2) - 1) + Real.exp (α * t) < 2 * t9 α - 1 := by linarith
  have hmul_c := mul_lt_mul_of_pos_left hD_ub (by positivity : (0 : ℝ) < (4816 / 10000 : ℝ) ^ 2)
  have hsq_gt : (4816 / 10000 : ℝ) ^ 2 * ((Real.exp (α * t ^ 2) - 1) + Real.exp (α * t)) <
      (Real.sqrt α * (-1) * t) ^ 2 := by
    rw [show (Real.sqrt α * (-1) * t) ^ 2 = α * t ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le]; ring]
    exact (hmul_c.trans hpoly).trans ht_sq
  exact neg_div_sqrt_lt_of_sq (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by norm_num)) ht_pos.le)
    hD_pos (by norm_num) hsq_gt

/-! #### Case II (`γ = 1`, `main.tex:432-441`) -/

private lemma one_sub_exp_neg_one_eq :
    1 - Real.exp (-1 : ℝ) = -((1 - Real.exp 1) / Real.exp 1) := by
  rw [Real.exp_neg]; have := Real.exp_ne_zero 1; field_simp; ring

/-- Case II (`γ = 1`) positive `β → ∞` limit (`eq: case2 rho bounds 1`, `main.tex:435`). -/
theorem tendsto_expRho_caseII_pos {α δ : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ expRho α β 1 δ) atTop
      (𝓝 (-(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1)) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))) := by
  have h := tendsto_expRho_beta_atTop (δ := δ) hα one_pos
  rw [one_sub_exp_neg_one_eq] at h; simpa [neg_sq, mul_neg, neg_mul] using h

/-- Case II (`γ = 1`) negative `β → -∞` limit along `δ = -β` (`eq: case2 rho bounds 2`,
`main.tex:439`). -/
theorem tendsto_expRho_caseII_neg {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ expRho α β 1 (-β)) atBot
      (𝓝 (Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))) := by
  have h := tendsto_expRho_beta_atBot_neg_self hα one_pos
  rw [one_sub_exp_neg_one_eq] at h; simpa [neg_sq, mul_neg, neg_div] using h

/-- Asymptotic limit of the Case II (`γ = 1`) upper limit as `α → 0+` (`main.tex:441`): `1`. -/
theorem tendsto_caseII_pos_alpha_zero_right :
    Tendsto (fun α : ℝ ↦ -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1)) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))
      (𝓝[>] 0) (𝓝 1) := by
  set c : ℝ := (1 - Real.exp 1) / Real.exp 1
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos 1)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_neg.ne
  have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_div_exp_sub_one_zero_right.comp (tendsto_mul_const_nhdsGT_zero hc2_pos))
  simp only [Real.sqrt_one] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  simp only [Function.comp_apply]
  rw [Real.sqrt_div (mul_pos hα hc2_pos).le, Real.sqrt_mul hα.le, Real.sqrt_sq_eq_abs,
    abs_of_neg hc_neg]; ring

/-- Asymptotic limit of the Case II (`γ = 1`) lower limit as `α → 0+` (`main.tex:441`): `-1`. -/
theorem tendsto_caseII_neg_alpha_zero_right :
    Tendsto (fun α : ℝ ↦ Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))
      (𝓝[>] 0) (𝓝 (-1)) :=
  (tendsto_caseII_pos_alpha_zero_right.neg).congr fun _ ↦ by ring

/-! #### Case IV (`β = 1, γ = 1` erratum and `β = -1, γ = 1`, `main.tex:443-460`) -/

/-- Erroneous Case IV (`β = 1, γ = 1`) limit formula printed in `main.tex:447`. -/
noncomputable def expCaseIVWrongLimit (α : ℝ) : ℝ :=
  -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
    Real.sqrt (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) -
      Real.exp (α / Real.exp 1 + α) *
        (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1))

/-- Unapplied definitional equality for `expCaseIVWrongLimit`. -/
theorem expCaseIVWrongLimit_def : expCaseIVWrongLimit = fun α ↦
    -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
      Real.sqrt (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) -
        Real.exp (α / Real.exp 1 + α) *
          (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1)) := by
  rfl

/-- Definitional simplification for `expCaseIVWrongLimit`. -/
@[simp] theorem expCaseIVWrongLimit_apply (α : ℝ) : expCaseIVWrongLimit α =
    -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
      Real.sqrt (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) -
        Real.exp (α / Real.exp 1 + α) *
          (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1)) := by
  rfl

private lemma expRho_caseIV_aux (α β δ : ℝ) :
    expRho α β 1 δ =
      -(Real.sqrt α * β * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
        Real.sqrt (β ^ 2 * (Real.exp (α / Real.exp 1 + α) *
            Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) -
            Real.exp (2 * α) * Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) +
          β * (Real.exp (2 * α) - Real.exp (α / Real.exp 1 + α)) + δ * Real.exp (2 * α)) := by
  rw [expRho_def, exp_rpow_eq, exp_rpow_eq, exp_rpow_eq]
  set ν := Real.exp (-1 : ℝ); have hν : ν = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have he := Real.exp_ne_zero 1; have heα := Real.exp_ne_zero α
  have hexp_eq : Real.exp (α * (ν - 1)) = Real.exp (α / Real.exp 1) / Real.exp α := by
    rw [← Real.exp_sub]; congr 1; rw [hν]; ring
  have hnum : Real.sqrt α * β * (1 - ν) * Real.exp (α * (ν - 1)) =
      -(Real.sqrt α * β * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
        Real.exp α := by rw [one_sub_exp_neg_one_eq, hexp_eq]; ring
  have h1 : Real.exp (2 * α) * Real.exp (α * (ν ^ 2 - 1)) = Real.exp (α / Real.exp 1 + α) *
      Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hν]; field_simp; ring
  have h2 : Real.exp (2 * α) * Real.exp (α * (2 * ν - 2)) =
      Real.exp (2 * α) * Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hν]; field_simp
  have h3 : Real.exp (2 * α) * Real.exp (α * (ν - 1)) = Real.exp (α / Real.exp 1 + α) := by
    rw [← Real.exp_add]; congr 1; rw [hν]; ring
  have hden : Real.exp (2 * α) * (β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) -
      Real.exp (α * (2 * ν - 2))) + β * (1 - Real.exp (α * (ν - 1))) + δ) =
      β ^ 2 * (Real.exp (α / Real.exp 1 + α) *
          Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) -
          Real.exp (2 * α) * Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) +
        β * (Real.exp (2 * α) - Real.exp (α / Real.exp 1 + α)) + δ * Real.exp (2 * α) := by
    linear_combination β ^ 2 * (h1 - h2) - β * h3
  have hsq : Real.exp (2 * α) = Real.exp α ^ 2 := by rw [← Real.exp_nat_mul]; simp
  have hR : β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) - Real.exp (α * (2 * ν - 2))) +
      β * (1 - Real.exp (α * (ν - 1))) + δ =
      (β ^ 2 * (Real.exp (α / Real.exp 1 + α) *
          Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) -
          Real.exp (2 * α) * Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) +
        β * (Real.exp (2 * α) - Real.exp (α / Real.exp 1 + α)) + δ * Real.exp (2 * α)) /
        Real.exp α ^ 2 := by
    rw [← hden, ← hsq]; have := Real.exp_ne_zero (2 * α); field_simp
  rw [hnum, hR, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (Real.exp_pos α).le]; field_simp

private lemma caseIV_pos_scaled_eq (α : ℝ) :
    expRho α 1 1 0 =
      -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
        Real.sqrt (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) +
          Real.exp (α / Real.exp 1 + α) *
            (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1)) := by
  rw [expRho_caseIV_aux]; congr 2 <;> ring

/-- **Case IV (`β = 1, γ = 1`) Erratum (Disproof of `main.tex:447` at `α = 1`)**. -/
theorem expCaseIVWrongLimit_lt_at_one : expCaseIVWrongLimit 1 < expRho 1 1 1 0 := by
  rw [expCaseIVWrongLimit_apply, caseIV_pos_scaled_eq]
  have he_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hnum_pos : 0 < -(Real.sqrt 1 * ((1 - Real.exp 1) / Real.exp 1) *
      Real.exp (1 / Real.exp 1)) := by
    rw [Real.sqrt_one, one_mul, ← neg_mul]
    exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) (Real.exp_pos 1)))
      (Real.exp_pos _)
  set A := Real.exp (2 * 1) * (1 - Real.exp (2 * 1 * ((1 - Real.exp 1) / Real.exp 1)))
  set B := Real.exp (1 / Real.exp 1 + 1) *
    (Real.exp (1 * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1)
  have hneg_exp : 1 * ((1 - Real.exp 1) / (Real.exp 1) ^ 2) < 0 := by
    rw [one_mul]; exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.exp_pos 1))
  have hB_neg : B < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg_exp))
  have hAB_pos : 0 < A + B := by
    have hpos_val := (expRho_caseI_pos_bounds one_pos one_pos le_rfl).1
    rw [caseIV_pos_scaled_eq] at hpos_val; by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle, div_zero] at hpos_val; linarith
  exact div_lt_div_of_pos_left hnum_pos (Real.sqrt_pos.mpr hAB_pos)
    (Real.sqrt_lt_sqrt hAB_pos.le (by linarith))

/-- **Case IV (`β = 1, γ = 1`) Erratum (Wrong `α → 0+` limit of `main.tex:447`)**. -/
theorem tendsto_expCaseIVWrongLimit_zero_right :
    Tendsto expCaseIVWrongLimit (𝓝[>] 0)
        (𝓝 (Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 + 1)))) ∧
      Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 + 1)) ≠
        Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 - 1)) := by
  set e := Real.exp 1; have he_gt : 1 < e := Real.one_lt_exp_iff.mpr one_pos
  have he_ne := Real.exp_ne_zero 1
  have hden_pos : 0 < (e - 1) * (2 * e + 1) / e ^ 2 := by positivity
  have hlim_den : Tendsto (fun α : ℝ ↦
      (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - e) / e))) -
        Real.exp (α / e + α) * (Real.exp (α * ((1 - e) / e ^ 2)) - 1)) / α)
      (𝓝[>] 0) (𝓝 ((e - 1) * (2 * e + 1) / e ^ 2)) := by
    have hlim := (tendsto_exp_sub_exp_div_zero_right 2 (2 / e)).sub
      (tendsto_exp_sub_exp_div_zero_right (1 / e + 1 + (1 - e) / e ^ 2) (1 / e + 1))
    rw [show (2 - 2 / e) - ((1 / e + 1 + (1 - e) / e ^ 2) - (1 / e + 1)) =
        (e - 1) * (2 * e + 1) / e ^ 2 by field_simp; ring] at hlim
    refine hlim.congr fun α ↦ ?_
    have e1 : Real.exp (2 * α) * Real.exp (2 * α * ((1 - e) / e)) = Real.exp (α * (2 / e)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : Real.exp (α / e + α) * Real.exp (α * ((1 - e) / e ^ 2)) =
        Real.exp (α * (1 / e + 1 + (1 - e) / e ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (2 * α) = Real.exp (α * 2) := by congr 1; ring
    have e4 : Real.exp (α / e + α) = Real.exp (α * (1 / e + 1)) := by congr 1; ring
    linear_combination (e1 + e2 - e3 - e4) / α
  have hnum : Tendsto (fun α : ℝ ↦ -(((1 - e) / e) * Real.exp (α / e)))
      (𝓝[>] 0) (𝓝 ((e - 1) / e)) := by
    have hc : ContinuousAt (fun α : ℝ ↦ -(((1 - e) / e) * Real.exp (α / e))) 0 := by fun_prop
    have hc' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [show -(((1 - e) / e) * Real.exp ((0 : ℝ) / e)) = (e - 1) / e by simp; ring] at hc'
  have hq := hnum.div (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_den)
    (Real.sqrt_pos.mpr hden_pos).ne'
  rw [show ((e - 1) / e) / Real.sqrt ((e - 1) * (2 * e + 1) / e ^ 2) =
      Real.sqrt ((e - 1) / (2 * e + 1)) by
    rw [div_sqrt_eq_sqrt_div (by positivity)]; congr 1; field_simp] at hq
  refine ⟨hq.congr' ?_, fun heq ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [Pi.div_apply, Function.comp_apply, expCaseIVWrongLimit_apply]
    set D := Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - e) / e))) -
      Real.exp (α / e + α) * (Real.exp (α * ((1 - e) / e ^ 2)) - 1)
    have hD_pos : 0 < D / α := by
      have h1e : (1 - e) / e < 0 := div_neg_of_neg_of_pos (by linarith) (Real.exp_pos 1)
      have harg1 : 2 * α * ((1 - e) / e) < 0 := mul_neg_of_pos_of_neg (mul_pos zero_lt_two hα) h1e
      have he1 := mul_pos (Real.exp_pos (2 * α)) (sub_pos.mpr (Real.exp_lt_one_iff.mpr harg1))
      have h1e2 : (1 - e) / e ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (Real.exp_pos 1))
      have he2 := mul_neg_of_pos_of_neg (Real.exp_pos (α / e + α))
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα h1e2)))
      exact div_pos (by dsimp only [D]; linarith) hα
    rw [show Real.sqrt D = Real.sqrt α * Real.sqrt (D / α) by
      rw [← Real.sqrt_mul hα.le, mul_div_cancel₀ D hα.ne']]
    have hsα := (Real.sqrt_pos.mpr hα).ne'; field_simp; ring
  · have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      div_eq_div_iff (by linarith) (by linarith)] at hsq; nlinarith

/-- **Case IV (`β = 1, γ = 1`) sharp repaired limit (`main.tex:447` repaired)**. -/
theorem tendsto_expRho_caseIV_pos_delta_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun δ : ℝ ↦ expRho α 1 1 δ) (𝓝[>] 0)
      (𝓝 (-(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1)) /
        Real.sqrt (Real.exp (2 * α) * (1 - Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1))) +
          Real.exp (α / Real.exp 1 + α) *
            (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) - 1)))) := by
  rw [← caseIV_pos_scaled_eq α]; exact tendsto_expRho_caseI_pos_delta_zero hα one_pos

/-- Asymptotic limit of the repaired Case IV (`β = 1, γ = 1`) upper limit (`main.tex:449`). -/
theorem tendsto_caseIV_pos_alpha_zero_right :
    Tendsto (fun α : ℝ ↦ expRho α 1 1 0) (𝓝[>] 0)
      (𝓝 (Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 - 1)))) := by
  set t := 1 - Real.exp (-1 : ℝ)
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have ht_eq : t = (Real.exp 1 - 1) / Real.exp 1 := by
    dsimp only [t]; rw [Real.exp_neg]; have := Real.exp_ne_zero 1; field_simp
  have hval : 1 * t / Real.sqrt (1 ^ 2 * t ^ 2 + 1 * t) =
      Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 - 1)) := by
    simp only [one_mul, one_pow]; rw [div_sqrt_eq_sqrt_div ht_pos.le]; congr 1
    rw [ht_eq]; have := Real.exp_ne_zero 1; field_simp; ring
  rw [← hval]; exact tendsto_expRho_alpha_zero_right_delta_zero one_pos one_pos

/-- Sharp global Case IV (`β = 1, γ = 1`) correlation bounds (`main.tex:449`, Table 1). -/
theorem expRho_caseIV_pos_bounds {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    0 < expRho α 1 1 δ ∧
      expRho α 1 1 δ < Real.sqrt ((Real.exp 1 - 1) / (2 * Real.exp 1 - 1)) := by
  obtain ⟨hpos, hlt⟩ := expRho_one_bounds_aux hα one_pos hδ
  have hrat : (1 - Real.exp (-1 : ℝ)) / (1 + (1 - Real.exp (-1 : ℝ))) =
      (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
    rw [Real.exp_neg]; have := Real.exp_ne_zero 1; field_simp; ring
  rw [hrat] at hlt; exact ⟨hpos, hlt⟩

/-- Case IV (`β = -1, γ = 1`) limit as `δ → 1+` (`eq: case4 neg rho bounds 1`,
`main.tex:458`, for `β = -1`). -/
theorem tendsto_expRho_caseIV_neg_delta_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun δ : ℝ ↦ expRho α (-1) 1 δ) (𝓝[>] 1)
      (𝓝 (Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1) /
        Real.sqrt (Real.exp (α / Real.exp 1 + α) *
          (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) -
            Real.exp (α * ((1 - Real.exp 1) / Real.exp 1)) + 1)))) := by
  have heq : expRho α (-1) 1 1 =
      Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) * Real.exp (α / Real.exp 1) /
        Real.sqrt (Real.exp (α / Real.exp 1 + α) *
          (Real.exp (α * ((1 - Real.exp 1) / (Real.exp 1) ^ 2)) -
            Real.exp (α * ((1 - Real.exp 1) / Real.exp 1)) + 1)) := by
    rw [expRho_caseIV_aux]
    have hexp : Real.exp (2 * α) * Real.exp (2 * α * ((1 - Real.exp 1) / Real.exp 1)) =
        Real.exp (α / Real.exp 1 + α) * Real.exp (α * ((1 - Real.exp 1) / Real.exp 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; have := Real.exp_ne_zero 1; field_simp; ring
    congr 1
    · ring
    · congr 1; linear_combination -hexp
  rw [← heq]; exact tendsto_expRho_caseI_neg_delta_one hα one_pos

private lemma exp_q_add_exp_sub_one_gt (y : ℝ) :
    (1000 / 420 : ℝ) ^ 2 * y <
      Real.exp (y * (Real.exp 1 / (Real.exp 1 - 1))) + Real.exp y - 1 := by
  set c : ℝ := (1000 / 420 : ℝ) ^ 2; set q : ℝ := Real.exp 1 / (Real.exp 1 - 1)
  set q_lo : ℝ := (2.7182818286 : ℝ) / (2.7182818286 - 1)
  set q_hi : ℝ := (2.7182818283 : ℝ) / (2.7182818283 - 1)
  have he_lo := Real.exp_one_gt_d9; have he_hi := Real.exp_one_lt_d9
  have hq1 : q = 1 + 1 / (Real.exp 1 - 1) := by
    dsimp only [q]; have : Real.exp 1 - 1 ≠ 0 := by linarith
    field_simp; ring
  have hq_lo : q_lo < q := by
    rw [hq1, show q_lo = 1 + 1 / ((2.7182818286 : ℝ) - 1) by dsimp only [q_lo]; norm_num,
      one_div, one_div]
    linarith [inv_strictAnti₀ (by linarith : (0 : ℝ) < Real.exp 1 - 1)
      (by linarith : Real.exp 1 - 1 < 2.7182818286 - 1)]
  have hq_hi : q < q_hi := by
    rw [hq1, show q_hi = 1 + 1 / ((2.7182818283 : ℝ) - 1) by dsimp only [q_hi]; norm_num,
      one_div, one_div]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2.7182818283 - 1)
      (by linarith : 2.7182818283 - 1 < Real.exp 1 - 1)]
  set z₁ : ℝ := 57034 / 100000; set z₂ : ℝ := 57039 / 100000
  have hq_lo_nn : 0 ≤ q_lo := by dsimp only [q_lo]; norm_num
  have hq_hi_nn : 0 ≤ q_hi := by dsimp only [q_hi]; norm_num
  have hz1_hi := exp_le_t9 (x := z₁) (by norm_num) (by norm_num)
  have hqz1_hi := mul_le_mul_of_nonneg_left (exp_le_t9 (x := q_hi * z₁)
    (by dsimp only [q_hi, z₁]; norm_num) (by dsimp only [q_hi, z₁]; norm_num)) hq_hi_nn
  have hz2_lo := t8_le_exp (x := z₂) (by norm_num)
  have hqz2_lo := mul_le_mul_of_nonneg_left (t8_le_exp (x := q_lo * z₂)
    (mul_nonneg hq_lo_nn (by norm_num))) hq_lo_nn
  have hqz1_lo := t8_le_exp (x := q_lo * z₁) (mul_nonneg hq_lo_nn (by norm_num))
  have hz1_lo := t8_le_exp (x := z₁) (by norm_num)
  have hd_hi_num : q_hi * t9 (q_hi * z₁) + t9 z₁ < c := by
    dsimp only [t9, t8, q_hi, z₁, c]; norm_num
  have hd_lo_num : c < q_lo * t8 (q_lo * z₂) + t8 z₂ := by
    dsimp only [t8, q_lo, z₂, c]; norm_num
  have hv_num : 0 < t8 (q_lo * z₁) + t8 z₁ - 1 - c * z₂ := by
    dsimp only [t8, q_lo, z₁, z₂, c]; norm_num
  have hqz1_le : Real.exp (q * z₁) ≤ Real.exp (q_hi * z₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq_hi.le (by norm_num))
  have hqz1_ge : Real.exp (q_lo * z₁) ≤ Real.exp (q * z₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq_lo.le (by norm_num))
  have hqz2_ge : Real.exp (q_lo * z₂) ≤ Real.exp (q * z₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq_lo.le (by norm_num))
  have hmul1 : q * Real.exp (q * z₁) < q_hi * Real.exp (q_hi * z₁) :=
    (mul_le_mul_of_nonneg_left hqz1_le (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hq_hi (Real.exp_pos _))
  have hmul2 : q_lo * Real.exp (q_lo * z₂) ≤ q * Real.exp (q * z₂) :=
    mul_le_mul hq_lo.le hqz2_ge (Real.exp_pos _).le (by positivity)
  rw [mul_comm y q]
  simpa only [one_mul] using exp_comb_gt_linear 1 1 q c z₁ z₂ zero_le_one zero_le_one
    (by positivity) (by dsimp only [c]; positivity) (by dsimp only [z₁, z₂]; norm_num)
    (by linarith) (by linarith) (by linarith) y

/-- Sharp global Case IV (`β = -1, γ = 1`) correlation bounds (`main.tex:460`, Table 1). -/
theorem expRho_caseIV_neg_bounds {α δ : ℝ} (hα : 0 < α) (hδ : 1 ≤ δ) :
    -(420 / 1000) < expRho α (-1) 1 δ ∧ expRho α (-1) 1 δ < 0 := by
  rw [expRho_eq_scaled]; set t := 1 - Real.exp (-1 : ℝ); set y := α * t ^ 2
  have ht_pos : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have ht_eq : t = (Real.exp 1 - 1) / Real.exp 1 := by
    dsimp only [t]; rw [Real.exp_neg]; have := Real.exp_ne_zero 1; field_simp
  have hαt_eq : α * t = y * (Real.exp 1 / (Real.exp 1 - 1)) := by
    dsimp only [y]; rw [ht_eq]
    have : Real.exp 1 - 1 ≠ 0 := by linarith [Real.exp_one_gt_d9]
    have := Real.exp_ne_zero 1; field_simp
  set D := (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
    (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)
  have hD_ge : Real.exp (y * (Real.exp 1 / (Real.exp 1 - 1))) + Real.exp y - 1 ≤ D := by
    have := mul_nonneg (sub_nonneg.mpr hδ) (Real.exp_pos (2 * α * t)).le
    rw [← hαt_eq]; dsimp only [D, y]; linarith
  have hbound : (1000 / 420 : ℝ) ^ 2 * y < D := lt_of_lt_of_le (exp_q_add_exp_sub_one_gt y) hD_ge
  have hD_pos : 0 < D := lt_trans (by positivity) hbound
  have hsq : (Real.sqrt α * (-1) * t) ^ 2 < (420 / 1000 : ℝ) ^ 2 * D := by
    rw [show (Real.sqrt α * (-1) * t) ^ 2 = y by
      dsimp only [y]; rw [mul_pow, mul_pow, Real.sq_sqrt hα.le]; ring]
    nlinarith [show (420 / 1000 : ℝ) ^ 2 * (1000 / 420 : ℝ) ^ 2 = 1 by norm_num]
  exact ⟨(abs_lt.mp (abs_div_sqrt_lt_of_sq hD_pos (by norm_num) hsq)).1,
    div_neg_of_neg_of_pos (by nlinarith [Real.sqrt_pos.mpr hα]) (Real.sqrt_pos.mpr hD_pos)⟩

/-- Concrete Case IV (`β = -1, γ = 1`) witness (`main.tex:460`): `< -(4199 / 10000)`. -/
theorem expRho_caseIV_neg_witness :
    expRho (1427885 / 1000000) (-1) 1 1 < -(4199 / 10000) := by
  rw [expRho_eq_scaled]; set α : ℝ := 1427885 / 1000000; set t : ℝ := 1 - Real.exp (-1 : ℝ)
  set t_lo : ℝ := 1 - 1 / (2.7182818283 : ℝ); set t_hi : ℝ := 1 - 1 / (2.7182818286 : ℝ)
  have ht_lo : t_lo < t := by
    dsimp only [t, t_lo]; rw [Real.exp_neg]; simp only [one_div]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2.7182818283) Real.exp_one_gt_d9]
  have ht_hi : t < t_hi := by
    dsimp only [t, t_hi]; rw [Real.exp_neg]; simp only [one_div]
    linarith [inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_d9]
  have ht_pos : 0 < t := lt_trans (by dsimp only [t_lo]; norm_num) ht_lo
  have hα_pos : 0 < α := by dsimp only [α]; norm_num
  rw [show (-1 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1) +
      (-1) * (Real.exp (2 * α * t) - Real.exp (α * t)) + 1 * Real.exp (2 * α * t) =
      Real.exp (α * t ^ 2) - 1 + Real.exp (α * t) by ring]
  have hD_pos : 0 < Real.exp (α * t ^ 2) - 1 + Real.exp (α * t) := by
    have h1 := Real.one_lt_exp_iff.mpr (mul_pos hα_pos (sq_pos_of_pos ht_pos))
    linarith [h1, Real.exp_pos (α * t)]
  have h1_hi := exp_le_t9 (x := α * t_hi ^ 2)
    (by dsimp only [α, t_hi]; norm_num) (by dsimp only [α, t_hi]; norm_num)
  have h2_hi := exp_le_t9 (x := α * t_hi)
    (by dsimp only [α, t_hi]; norm_num) (by dsimp only [α, t_hi]; norm_num)
  have hexp1 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ ht_hi ht_pos.le (by norm_num : 2 ≠ 0)) hα_pos)
  have hexp2 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht_hi hα_pos)
  have hpoly : (4199 / 10000 : ℝ) ^ 2 * (t9 (α * t_hi ^ 2) - 1 + t9 (α * t_hi)) <
      α * t_lo ^ 2 := by dsimp only [t9, t8, α, t_lo, t_hi]; norm_num
  have ht_sq := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ ht_lo (by dsimp only [t_lo]; norm_num) (by norm_num : 2 ≠ 0)) hα_pos
  have hmul_c := mul_lt_mul_of_pos_left (by linarith :
      Real.exp (α * t ^ 2) - 1 + Real.exp (α * t) < t9 (α * t_hi ^ 2) - 1 + t9 (α * t_hi))
    (by positivity : (0 : ℝ) < (4199 / 10000 : ℝ) ^ 2)
  have hsq_gt : (4199 / 10000 : ℝ) ^ 2 * (Real.exp (α * t ^ 2) - 1 + Real.exp (α * t)) <
      (Real.sqrt α * (-1) * t) ^ 2 := by
    rw [show (Real.sqrt α * (-1) * t) ^ 2 = α * t ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le]; ring]
    exact (hmul_c.trans hpoly).trans ht_sq
  exact neg_div_sqrt_lt_of_sq (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by norm_num)) ht_pos.le)
    hD_pos (by norm_num) hsq_gt

/-! #### Case III (`δ = 0`, `main.tex:415, 502`) & Case V (`γ = 1, δ = 0`, `main.tex:483-508`) -/

/-- Erratum (`main.tex:415, 502`): Case III (`δ = 0`) parameters with `β < 0` violate
admissibility `IsExpParams α β γ 0`. -/
theorem not_isExpParams_caseIII_of_beta_neg {α β γ : ℝ} (hβ : β < 0) :
    ¬ IsExpParams α β γ 0 := fun h ↦ by
  have hle := ((isExpParams_iff _ _ _ _).mp h).2.2.2.1
  linarith

/-- Erratum (`main.tex:490, 492, 508`): Case V (`γ = 1, δ = 0`) parameters with `β < 0` violate
admissibility `IsExpParams α β 1 0`. -/
theorem not_isExpParams_caseV_of_beta_neg {α β : ℝ} (hβ : β < 0) :
    ¬ IsExpParams α β 1 0 :=
  not_isExpParams_caseIII_of_beta_neg hβ

/-- **Case III (`δ = 0`) sharp global correlation bounds (`main.tex:192, 415, 502`)**: under
admissible `IsExpCaseIII` (`δ = 0`, forcing `0 < β`), `0 < expRho < 1` rather than `-1 < ρ < 1`. -/
theorem expRho_caseIII_pos_bounds {α β γ δ : ℝ} (h : IsExpCaseIII α β γ δ) :
    0 < expRho α β γ δ ∧ expRho α β γ δ < 1 := by
  refine ⟨?_, (expRho_strict_bounds h.isExpParams).2⟩
  rw [← pearsonCorr_expMeasure h.isExpParams, pearsonCorr_expMeasure_pos_iff h.isExpParams]
  exact h.beta_pos

/-- **Case V (`γ = 1, δ = 0`) sharp global correlation bounds (`main.tex:192, 492, 508`)**: under
admissible `IsExpCaseV` (`γ = 1, δ = 0`, forcing `0 < β`), `0 < expRho < 1` rather than
`-1 < ρ < 1`. -/
theorem expRho_caseV_pos_bounds {α β γ δ : ℝ} (h : IsExpCaseV α β γ δ) :
    0 < expRho α β γ δ ∧ expRho α β γ δ < 1 :=
  expRho_caseIII_pos_bounds h.isExpCaseIII

section Lifted
variable {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X₁ X₂ : Ω → ℕ}
  {α β γ δ : ℝ}

/-- Lifted Case III (`δ = 0`) correlation bounds: `0 < pearsonCorr < 1` (`main.tex:415, 502`). -/
theorem IsExpPseudoPoisson.pearsonCorr_caseIII_pos_bounds
    (hlaw : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpCaseIII α β γ δ) :
    0 < ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 1 := by
  rw [hlaw.pearsonCorr h.isExpParams]; exact expRho_caseIII_pos_bounds h

/-- Lifted Case V (`γ = 1, δ = 0`) correlation bounds: `0 < pearsonCorr < 1`
(`main.tex:492, 508`). -/
theorem IsExpPseudoPoisson.pearsonCorr_caseV_pos_bounds
    (hlaw : IsExpPseudoPoisson P X₁ X₂ α β γ δ) (h : IsExpCaseV α β γ δ) :
    0 < ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      ProbabilityTheory.pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 1 :=
  hlaw.pearsonCorr_caseIII_pos_bounds h.isExpCaseIII

end Lifted

/-- Case V (`γ = 1, δ = 0`) inner `β → ∞` limit (`main.tex:486`). -/
theorem tendsto_expRho_caseV_beta_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ expRho α β 1 0) atTop
      (𝓝 (-(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1)) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))) :=
  tendsto_expRho_caseII_pos hα

/-- Case V (`γ = 1, δ = 0`) positive iterated limit (`main.tex:486`): `1`. -/
theorem tendsto_expRho_caseV_pos :
    Tendsto (fun α : ℝ ↦ -(Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1)) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))
      (𝓝[>] 0) (𝓝 1) := tendsto_caseII_pos_alpha_zero_right

/-- Admissible Case V (`0 < β`) limit as `α → 0+` (`main.tex:484-486`):
`expRho α β 1 0 → β (1 - e⁻¹) / √(β² (1 - e⁻¹)² + β (1 - e⁻¹))`. -/
theorem tendsto_expRho_caseV_alpha_zero_right {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun α : ℝ ↦ expRho α β 1 0) (𝓝[>] 0)
      (𝓝 (β * (1 - Real.exp (-1)) /
        Real.sqrt (β ^ 2 * (1 - Real.exp (-1)) ^ 2 + β * (1 - Real.exp (-1))))) :=
  tendsto_expRho_alpha_zero_right_delta_zero hβ one_pos

/-- Admissible Case V reversed iterated limit (`lim_{β→∞} lim_{α→0+} expRho = 1`): confirms
limit commutativity on the admissible `β > 0` half-line. -/
theorem tendsto_expRho_caseV_pos_repaired :
    Tendsto (fun β : ℝ ↦ β * (1 - Real.exp (-1)) /
        Real.sqrt (β ^ 2 * (1 - Real.exp (-1)) ^ 2 + β * (1 - Real.exp (-1))))
      atTop (𝓝 1) := by
  set t : ℝ := 1 - Real.exp (-1)
  have ht : 0 < t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden : Tendsto (fun β : ℝ ↦ t ^ 2 + t / β) atTop (𝓝 (t ^ 2)) := by
    simpa using (tendsto_const_nhds (x := t ^ 2)).add
      ((tendsto_const_nhds (x := t)).div_atTop tendsto_id)
  have hq := (tendsto_const_nhds (x := t)).div
    (Real.continuous_sqrt.continuousAt.tendsto.comp hden) (Real.sqrt_pos.mpr (sq_pos_of_pos ht)).ne'
  rw [Real.sqrt_sq ht.le, div_self ht.ne'] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ0 := hβ.ne'; simp only [Pi.div_apply, Function.comp_apply]
  rw [show β ^ 2 * t ^ 2 + β * t = β ^ 2 * (t ^ 2 + t / β) by field_simp [hβ0],
    Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  field_simp [hβ0]

/-- Unguarded Case V (`γ = 1, δ = 0`) inner `β → -∞` limit of the raw formula (`main.tex:490`),
which evaluates outside `IsExpParams`. -/
theorem tendsto_expRho_caseV_beta_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ expRho α β 1 0) atBot
      (𝓝 (Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))) := by
  have h := tendsto_expRho_beta_atBot (δ := 0) hα one_pos
  rw [one_sub_exp_neg_one_eq] at h; simpa [neg_sq, mul_neg, neg_div] using h

/-- Unguarded Case V negative iterated limit of the raw formula (`main.tex:490`): `-1`. -/
theorem tendsto_expRho_caseV_neg :
    Tendsto (fun α : ℝ ↦ Real.sqrt α * ((1 - Real.exp 1) / Real.exp 1) /
        Real.sqrt (Real.exp (α * ((1 - Real.exp 1) / Real.exp 1) ^ 2) - 1))
      (𝓝[>] 0) (𝓝 (-1)) := tendsto_caseII_neg_alpha_zero_right

/-- **Case V (`γ = 1, δ = 0`) Erratum (`main.tex:490, 492, 508`)**: for any fixed inadmissible
`β < -exp 1 / (exp 1 - 1)`, `lim_{α→0+} expRho α β 1 0` exists and is strictly below `-1`
(refuting both `-1 < ρ` and limit commutativity with `main.tex:490`). -/
theorem tendsto_expRho_caseV_alpha_zero_right_of_lt {β : ℝ}
    (hβ : β < -Real.exp 1 / (Real.exp 1 - 1)) :
    Tendsto (fun α : ℝ ↦ expRho α β 1 0) (𝓝[>] 0)
        (𝓝 (β * (1 - Real.exp (-1)) /
          Real.sqrt (β ^ 2 * (1 - Real.exp (-1)) ^ 2 + β * (1 - Real.exp (-1))))) ∧
      β * (1 - Real.exp (-1)) /
        Real.sqrt (β ^ 2 * (1 - Real.exp (-1)) ^ 2 + β * (1 - Real.exp (-1))) < -1 := by
  set t : ℝ := 1 - Real.exp (-1)
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have ht_eq : t = (Real.exp 1 - 1) / Real.exp 1 := by
    dsimp only [t]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  have hbt : β * t < -1 := by
    rw [ht_eq, mul_div_assoc', div_lt_iff₀ (Real.exp_pos 1)]
    have := (lt_div_iff₀ he1).mp hβ; linarith
  have hden_pos : 0 < β ^ 2 * t ^ 2 + β * t := by nlinarith
  have hlt : β * t / Real.sqrt (β ^ 2 * t ^ 2 + β * t) < -1 :=
    neg_div_sqrt_lt_of_sq (by linarith) hden_pos zero_le_one (by nlinarith)
  exact ⟨tendsto_expRho_delta_zero_of_den_pos one_pos hden_pos, hlt⟩

private lemma exp_le_one_add_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; nlinarith [sq_nonneg x]

/-- **Case V (`γ = 1, δ = 0`) Erratum (Concrete disproof of `-1 < ρ < 1` at `α = 1 / 100,
β = -10`)**: `β = -10` violates `IsExpParams α β 1 0` (`main.tex:192, 492, 508`), and evaluating
the raw formula yields `expRho (1 / 100) (-10) 1 0 < -1` (whereas admissible Case III/V parameters
satisfy `0 < expRho < 1`). -/
theorem main_tex_492_caseV_disproof :
    ¬ IsExpParams (1 / 100) (-10) 1 0 ∧ expRho (1 / 100) (-10) 1 0 < -1 := by
  refine ⟨not_isExpParams_caseV_of_beta_neg (by norm_num), ?_⟩
  set a : ℝ := 1 / 100
  have ha_eq : a = 1 / 100 := rfl
  set t : ℝ := 1 - Real.exp (-1)
  have ht_lb : 1 / 2 < t := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hi : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) h2
    dsimp only [t]; linarith
  have ht_ub : t < 1 := sub_lt_self 1 (Real.exp_pos _)
  have ha_pos : 0 < a := by rw [ha_eq]; norm_num
  have hat_pos : 0 ≤ a * t := mul_nonneg ha_pos.le (by linarith)
  have hat_le : a * t ≤ 1 / 100 := by
    calc a * t ≤ a * 1 := mul_le_mul_of_nonneg_left ht_ub.le ha_pos.le
      _ = 1 / 100 := by rw [ha_eq, mul_one]
  have hat2_le : a * t ^ 2 ≤ 1 / 100 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    calc a * t ^ 2 ≤ a * 1 := mul_le_mul_of_nonneg_left ht2 ha_pos.le
      _ = 1 / 100 := by rw [ha_eq, mul_one]
  have hexp_at : Real.exp (a * t) ≤ 1 + a * t + (a * t) ^ 2 :=
    exp_le_one_add_sq hat_pos (hat_le.trans (by norm_num))
  have hexp_at2 : Real.exp (a * t ^ 2) ≤ 1 + a * t ^ 2 + (a * t ^ 2) ^ 2 :=
    exp_le_one_add_sq (by positivity) (hat2_le.trans (by norm_num))
  have h2at_eq : Real.exp (2 * a * t) - Real.exp (a * t) =
      Real.exp (a * t) * (Real.exp (a * t) - 1) := by
    rw [show 2 * a * t = a * t + a * t by ring, Real.exp_add]; ring
  set D : ℝ := (-10 : ℝ) ^ 2 * (Real.exp (a * t ^ 2) - 1) +
    (-10) * (Real.exp (2 * a * t) - Real.exp (a * t)) + 0 * Real.exp (2 * a * t)
  have hD_eq : D = 100 * (Real.exp (a * t ^ 2) - 1) -
      10 * (Real.exp (2 * a * t) - Real.exp (a * t)) := by
    dsimp only [D]; ring
  have hD_pos : 0 < D := by
    have hmul : (1 / 4 : ℝ) * a ≤ a * t ^ 2 := by
      have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
      calc (1 / 4 : ℝ) * a = a * (1 / 4) := mul_comm _ _
        _ ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left ht2 ha_pos.le
    have h1 : (1 / 4 : ℝ) * a ≤ Real.exp (a * t ^ 2) - 1 :=
      hmul.trans (le_sub_iff_add_le.mpr (Real.add_one_le_exp (a * t ^ 2)))
    have h2 : Real.exp (2 * a * t) - Real.exp (a * t) ≤ (11 / 10 : ℝ) * a := by
      rw [h2at_eq]
      have hat_sq : (a * t) ^ 2 ≤ (1 / 100 : ℝ) * (a * t) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hat_le hat_pos
      have hsq_num : (a * t) ^ 2 ≤ (1 / 10000 : ℝ) :=
        hat_sq.trans ((mul_le_mul_of_nonneg_left hat_le (by norm_num)).trans_eq (by norm_num))
      have ha1 : Real.exp (a * t) ≤ 102 / 100 := by
        calc Real.exp (a * t) ≤ 1 + a * t + (a * t) ^ 2 := hexp_at
          _ ≤ 1 + (1 / 100 : ℝ) + 1 / 10000 :=
              add_le_add (add_le_add le_rfl hat_le) hsq_num
          _ ≤ 102 / 100 := by norm_num
      have ha2 : Real.exp (a * t) - 1 ≤ (101 / 100 : ℝ) * a := by
        have hlt_a : a * t ≤ a := mul_le_of_le_one_right ha_pos.le ht_ub.le
        have hsq_a : (a * t) ^ 2 ≤ (1 / 100 : ℝ) * a :=
          hat_sq.trans (mul_le_mul_of_nonneg_left hlt_a (by norm_num))
        calc Real.exp (a * t) - 1 ≤ (1 + a * t + (a * t) ^ 2) - 1 :=
            sub_le_sub_right hexp_at 1
          _ = a * t + (a * t) ^ 2 := by ring
          _ ≤ a + (1 / 100 : ℝ) * a := add_le_add hlt_a hsq_a
          _ = (101 / 100 : ℝ) * a := by ring
      have hm : Real.exp (a * t) * (Real.exp (a * t) - 1) ≤ (102 / 100) * ((101 / 100 : ℝ) * a) :=
        mul_le_mul ha1 ha2 (sub_nonneg.mpr (Real.one_le_exp hat_pos)) (by norm_num)
      rw [← mul_assoc] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) ha_pos.le)
    have h100 : 25 * a ≤ 100 * (Real.exp (a * t ^ 2) - 1) := by
      calc 25 * a = 100 * ((1 / 4 : ℝ) * a) := by ring
        _ ≤ 100 * (Real.exp (a * t ^ 2) - 1) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h10 : 10 * (Real.exp (2 * a * t) - Real.exp (a * t)) ≤ 11 * a := by
      calc 10 * (Real.exp (2 * a * t) - Real.exp (a * t))
          ≤ 10 * ((11 / 10 : ℝ) * a) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 11 * a := by ring
    rw [hD_eq]
    calc (0 : ℝ) < 14 * a := by positivity
      _ = 25 * a - 11 * a := by ring
      _ ≤ 100 * (Real.exp (a * t ^ 2) - 1) - 10 * (Real.exp (2 * a * t) - Real.exp (a * t)) :=
          sub_le_sub h100 h10
  have hD_lt : D < 100 * a * t ^ 2 := by
    have h1 : Real.exp (a * t ^ 2) - 1 ≤ a * t ^ 2 + a ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have hsq : (a * t ^ 2) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right ha_pos.le ht2) 2
      linarith
    have h2 : a / 2 < Real.exp (2 * a * t) - Real.exp (a * t) := by
      rw [h2at_eq]
      have hl1 : 1 ≤ Real.exp (a * t) := Real.one_le_exp hat_pos
      have hl2 : a * t ≤ Real.exp (a * t) - 1 := by linarith [Real.add_one_le_exp (a * t)]
      have hl3 : a / 2 < a * t := by nlinarith
      calc a / 2 < a * t := hl3
        _ ≤ Real.exp (a * t) - 1 := hl2
        _ = 1 * (Real.exp (a * t) - 1) := (one_mul _).symm
        _ ≤ Real.exp (a * t) * (Real.exp (a * t) - 1) :=
            mul_le_mul_of_nonneg_right hl1 (by linarith)
    have ha2_lt : 100 * a ^ 2 < 5 * a := by rw [ha_eq]; norm_num
    have h100 : 100 * (Real.exp (a * t ^ 2) - 1) ≤ 100 * a * t ^ 2 + 100 * a ^ 2 := by
      calc 100 * (Real.exp (a * t ^ 2) - 1)
          ≤ 100 * (a * t ^ 2 + a ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 100 * a * t ^ 2 + 100 * a ^ 2 := by ring
    have h10 : 5 * a < 10 * (Real.exp (2 * a * t) - Real.exp (a * t)) := by
      calc 5 * a = 10 * (a / 2) := by ring
        _ < 10 * (Real.exp (2 * a * t) - Real.exp (a * t)) :=
            mul_lt_mul_of_pos_left h2 (by norm_num)
    have hsub : 100 * (Real.exp (a * t ^ 2) - 1) - 10 * (Real.exp (2 * a * t) - Real.exp (a * t)) <
        (100 * a * t ^ 2 + 100 * a ^ 2) - 5 * a := by
      rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_lt_add_of_le_of_lt h100 (neg_lt_neg h10)
    rw [add_sub_assoc] at hsub
    rw [hD_eq]
    exact hsub.trans ((add_lt_iff_neg_left _).mpr (sub_neg.mpr ha2_lt))
  have hnum_neg : Real.sqrt a * (-10) * t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by norm_num)) (by linarith)
  have hsq : 1 ^ 2 * D < (Real.sqrt a * (-10) * t) ^ 2 := by
    rw [show (Real.sqrt a * (-10) * t) ^ 2 = 100 * a * t ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le]; ring]
    linarith
  rw [expRho_eq_scaled]
  exact neg_div_sqrt_lt_of_sq hnum_neg hD_pos zero_le_one hsq

end Papers.arxiv_2511_14741
