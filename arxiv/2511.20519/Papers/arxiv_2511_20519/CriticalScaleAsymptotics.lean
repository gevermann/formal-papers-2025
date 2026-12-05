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

public import Papers.arxiv_2511_20519.Defs
public import Papers.arxiv_2511_20519.BetaGammaBounds
public import Papers.arxiv_2511_20519.VarianceAndRatioCLT

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical-Scale Gamma and Variance Asymptotics (`k_n / d_n → 1/2`)

Formalizes the Gamma/Stirling ratio asymptotics and the key critical-scale equivalence
(`eq:later`) for `σ_{d_n, k_n}^{4/(k_n - 1)} ((k_n - 1)/r_n)^2` and its `ε`-corrected version
`((σ_{d_n, k_n} ε)^{2/(k_n - 1)} (k_n - 1)/r_n)^2` from `arXiv:2511.20519`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20519.tendsto_k_atTop_of_div`,
  `Papers.arxiv_2511_20519.tendsto_d_div_k_two`: dimension-ratio limit helpers.
* `Papers.arxiv_2511_20519.tendsto_sigma_rpow_mul_sq_div_later`: key asymptotic (`eq:later`).
* `Papers.arxiv_2511_20519.tendsto_x_mul_ratio_sq_div_later`: `ε`-corrected version of
  `eq:later` used in the proof of Proposition `prop:k/d_to_1/2`.

## Source correspondence

* `main.tex`: Section 4.1 (`eq:later`, `L568–591`, and
  repaired `L597` with explicit `ε` factor).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_20519

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Dimension-ratio and elementary sequence helpers -/

private lemma tendsto_sub_one_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ f n - 1) Filter.atTop Filter.atTop := by
  simpa [sub_eq_add_neg] using hf.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))

private lemma tendsto_rpow_zero_nhds_one' {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ c ^ f n) Filter.atTop (𝓝 1) := by
  simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow hf (Or.inl hc.ne')

theorem tendsto_k_atTop_of_div {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2))) :
    Filter.Tendsto (fun n ↦ (k n : ℝ)) Filter.atTop Filter.atTop :=
  (hk.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    (tendsto_natCast_atTop_atTop.comp hd)).congr
    (fun n ↦ by
      dsimp only [Function.comp_def]
      have hd_ne := (hadm n).d_pos_real.ne'; field_simp [hd_ne])

theorem tendsto_d_div_k_two {k d : ℕ → ℕ}
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2))) :
    Filter.Tendsto (fun n ↦ (d n : ℝ) / (k n : ℝ)) Filter.atTop (𝓝 2) := by
  simpa using hk.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)

/-! ### Stirling and Gamma-ratio limits at `k_n / d_n → 1/2` -/

private lemma tendsto_k_div_k_sub_one {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hk_top : Filter.Tendsto (fun n ↦ (k n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (k n : ℝ) / ((k n : ℝ) - 1)) Filter.atTop (𝓝 1) := by
  have hden : Filter.Tendsto (fun n ↦ (1 : ℝ) - 1 / (k n : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_top)
  have h1 := hden.inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr (fun n ↦ ?_)
  have hk_ne := (hadm n).k_pos_real.ne'; have hk1_ne := (hadm n).sub_one_pos_real.ne'
  field_simp [hk_ne, hk1_ne]

private lemma tendsto_r_rpow_inv_k_sub_one {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hk_top : Filter.Tendsto (fun n ↦ (k n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (1 / ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 1) := by
  have h_lower : ∀ᶠ n in Filter.atTop,
      (1 : ℝ) ≤ ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (1 / ((k n : ℝ) - 1)) :=
    Eventually.of_forall fun n ↦ Real.one_le_rpow (by exact_mod_cast (hadm n).one_le_two_mul_sub)
      (by have := (hadm n).sub_one_pos_real; positivity)
  have h_upper : ∀ᶠ n in Filter.atTop,
      ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (1 / ((k n : ℝ) - 1)) ≤
        (2 * (k n : ℝ)) ^ (1 / ((k n : ℝ) - 1)) :=
    Eventually.of_forall fun n ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (by omega : 2 * k n - d n - 1 ≤ 2 * k n))
      (by have := (hadm n).sub_one_pos_real; positivity)
  have h2_lim := tendsto_rpow_zero_nhds_one' two_pos
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_sub_one_atTop hk_top))
  have hk_upper_lim : Filter.Tendsto (fun n ↦ (2 * (k n : ℝ)) ^ (1 / ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 1) := by
    have hprod : Filter.Tendsto (fun n ↦ (2 : ℝ) ^ (1 / ((k n : ℝ) - 1)) *
        ((k n : ℝ) ^ ((1 : ℝ) / (k n : ℝ))) ^ ((k n : ℝ) / ((k n : ℝ) - 1)))
        Filter.atTop (𝓝 1) := by
      simpa [Real.one_rpow] using h2_lim.mul
        ((tendsto_rpow_div.comp hk_top).rpow (tendsto_k_div_k_sub_one hadm hk_top)
          (Or.inl one_ne_zero))
    refine hprod.congr (fun n ↦ ?_)
    have hk_pos := (hadm n).k_pos_real; have hk1_ne := (hadm n).sub_one_pos_real.ne'
    rw [Real.mul_rpow (by positivity) hk_pos.le, ← Real.rpow_mul hk_pos.le]
    congr 2; field_simp [hk_pos.ne', hk1_ne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk_upper_lim h_lower h_upper

private lemma tendsto_gamma_r_rpow_div {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2))) :
    Filter.Tendsto (fun n ↦
      Real.Gamma (((2 * k n - d n - 1 : ℕ) : ℝ) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) /
        ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (((2 * k n - d n - 1 : ℕ) : ℝ) / ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 1) := by
  have hk_top := tendsto_k_atTop_of_div hadm hd hk
  have hk1_top := tendsto_sub_one_atTop hk_top
  have hrk_lim : Filter.Tendsto
      (fun n ↦ ((2 * k n - d n - 1 : ℕ) : ℝ) / ((k n : ℝ) - 1)) Filter.atTop (𝓝 0) := by
    have hnum : Filter.Tendsto (fun n ↦ 2 - (d n : ℝ) / (k n : ℝ) - 1 / (k n : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa [one_div] using ((tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_d_div_k_two hk)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_top)
    have hden : Filter.Tendsto (fun n ↦ 1 - 1 / (k n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_top)
    have hq := hnum.div hden one_ne_zero
    rw [zero_div] at hq
    refine hq.congr (fun n ↦ ?_)
    dsimp only [Pi.div_apply]
    have hk_ne := (hadm n).k_pos_real.ne'; have hk1_ne := (hadm n).sub_one_pos_real.ne'
    rw [(hadm n).r_cast_eq]; field_simp [hk_ne, hk1_ne]
  have hr_inv_lim : Filter.Tendsto
      (fun n ↦ ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (-(1 / ((k n : ℝ) - 1)))) Filter.atTop (𝓝 1) := by
    have h := (tendsto_r_rpow_inv_k_sub_one hadm hk_top).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr (fun n ↦ (Real.rpow_neg (hadm n).r_pos_real.le _).symm)
  have hpi_lim := tendsto_rpow_zero_nhds_one' (by positivity : (0 : ℝ) < 4 * Real.pi)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk1_top)
  have h2e_lim := tendsto_rpow_zero_nhds_one' (by positivity : (0 : ℝ) < 2 * Real.exp 1)
    (by simpa using hrk_lim.neg)
  have hlower_lim : Filter.Tendsto (fun n ↦
      (4 * Real.pi) ^ (1 / ((k n : ℝ) - 1)) *
        ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (-(1 / ((k n : ℝ) - 1))) *
        (2 * Real.exp 1) ^ (-(((2 * k n - d n - 1 : ℕ) : ℝ) / ((k n : ℝ) - 1))))
      Filter.atTop (𝓝 1) := by
    simpa only [one_mul] using (hpi_lim.mul hr_inv_lim).mul h2e_lim
  have hexp_lim : Filter.Tendsto
      (fun n ↦ Real.exp (1 / (3 * ((2 * k n - d n - 1 : ℕ) : ℝ) * ((k n : ℝ) - 1))))
      Filter.atTop (𝓝 1) := by
    have hden_top : Filter.Tendsto
        (fun n ↦ 3 * ((2 * k n - d n - 1 : ℕ) : ℝ) * ((k n : ℝ) - 1))
        Filter.atTop Filter.atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) (hk1_top.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
      have hr1 : (1 : ℝ) ≤ ((2 * k n - d n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (hadm n).one_le_two_mul_sub
      have hk1 := (hadm n).sub_one_pos_real.le; nlinarith
    have hcomp := (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top)
    rw [Real.exp_zero] at hcomp
    exact hcomp.congr (fun n ↦ by dsimp only [Function.comp_def])
  have hupper_lim : Filter.Tendsto (fun n ↦
      Real.exp (1 / (3 * ((2 * k n - d n - 1 : ℕ) : ℝ) * ((k n : ℝ) - 1))) *
        ((4 * Real.pi) ^ (1 / ((k n : ℝ) - 1)) *
          ((2 * k n - d n - 1 : ℕ) : ℝ) ^ (-(1 / ((k n : ℝ) - 1))) *
          (2 * Real.exp 1) ^ (-(((2 * k n - d n - 1 : ℕ) : ℝ) / ((k n : ℝ) - 1)))))
      Filter.atTop (𝓝 1) := by
    simpa only [one_mul] using hexp_lim.mul hlower_lim
  have hbase_id : ∀ n : ℕ,
      let r : ℝ := ((2 * k n - d n - 1 : ℕ) : ℝ)
      (Real.sqrt (2 * Real.pi / (r / 2)) * (r / 2 / Real.exp 1) ^ (r / 2)) ^
          ((2 : ℝ) / ((k n : ℝ) - 1)) / r ^ (r / ((k n : ℝ) - 1)) =
        (4 * Real.pi) ^ (1 / ((k n : ℝ) - 1)) * r ^ (-(1 / ((k n : ℝ) - 1))) *
          (2 * Real.exp 1) ^ (-(r / ((k n : ℝ) - 1))) := by
    intro n r
    have hr_pos := (hadm n).r_pos_real
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (2 / ((k n : ℝ) - 1)) = 1 / ((k n : ℝ) - 1) by ring,
      show r / 2 * (2 / ((k n : ℝ) - 1)) = r / ((k n : ℝ) - 1) by ring,
      show 2 * Real.pi / (r / 2) = 4 * Real.pi / r by ring,
      show r / 2 / Real.exp 1 = r / (2 * Real.exp 1) by ring,
      Real.div_rpow (by positivity) hr_pos.le, Real.div_rpow hr_pos.le (by positivity),
      Real.rpow_neg hr_pos.le, Real.rpow_neg (by positivity)]
    have hr_pow_ne : r ^ (r / ((k n : ℝ) - 1)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    dsimp only [r] at hr_pow_ne ⊢
    field_simp [hr_pow_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · set r : ℝ := ((2 * k n - d n - 1 : ℕ) : ℝ)
    have hr_pos := (hadm n).r_pos_real
    have hst := Real.rpow_le_rpow (by positivity)
      (stirling_lower_bound (div_pos hr_pos two_pos))
      (by have := (hadm n).sub_one_pos_real; positivity : 0 ≤ 2 / ((k n : ℝ) - 1))
    rw [← hbase_id n]
    exact div_le_div_of_nonneg_right hst (Real.rpow_nonneg hr_pos.le _)
  · set r : ℝ := ((2 * k n - d n - 1 : ℕ) : ℝ)
    have hr_pos := (hadm n).r_pos_real; have hk1 := (hadm n).sub_one_pos_real
    have hst := Real.rpow_le_rpow (Real.Gamma_pos_of_pos (div_pos hr_pos two_pos)).le
      (stirling_upper_bound (div_pos hr_pos two_pos)) (by positivity : 0 ≤ 2 / ((k n : ℝ) - 1))
    have hexp_rpow : (Real.exp (1 / (12 * (r / 2)))) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) =
        Real.exp (1 / (3 * r * ((k n : ℝ) - 1))) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hr_pos.ne', hk1.ne']; ring
    have hrhs : (Real.exp (1 / (12 * (r / 2))) * Real.sqrt (2 * Real.pi / (r / 2)) *
          (r / 2 / Real.exp 1) ^ (r / 2)) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) /
          r ^ (r / ((k n : ℝ) - 1)) =
        Real.exp (1 / (3 * r * ((k n : ℝ) - 1))) *
          ((4 * Real.pi) ^ (1 / ((k n : ℝ) - 1)) * r ^ (-(1 / ((k n : ℝ) - 1))) *
            (2 * Real.exp 1) ^ (-(r / ((k n : ℝ) - 1)))) := by
      rw [mul_assoc (Real.exp (1 / (12 * (r / 2)))),
        Real.mul_rpow (Real.exp_pos _).le (by positivity), hexp_rpow,
        mul_div_assoc, hbase_id n]
    rw [← hrhs]
    exact div_le_div_of_nonneg_right hst (Real.rpow_nonneg hr_pos.le _)

private lemma tendsto_gamma_k_sub_one_rpow_div {d k : ℕ → ℕ}
    (hadm : ∀ n, IsAdmissible (d n) (k n)) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2))) :
    Filter.Tendsto (fun n ↦ ((k n : ℝ) / (2 * Real.exp 1)) /
        Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 1) := by
  have hk_top := tendsto_k_atTop_of_div hadm hd hk
  have hk1_top := tendsto_sub_one_atTop hk_top
  have hz_top := hk1_top.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have h2pi_z := tendsto_rpow_zero_nhds_one' (by positivity : (0 : ℝ) < 2 * Real.pi)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk1_top)
  have hsqrt_z : Filter.Tendsto
      (fun n ↦ ((((k n : ℝ) - 1) / 2) ^ (1 / (((k n : ℝ) - 1) / 2))) ^ (1 / 2 : ℝ))
      Filter.atTop (𝓝 1) := by
    have hcomp : Filter.Tendsto
        (fun n ↦ (((k n : ℝ) - 1) / 2) ^ (1 / (((k n : ℝ) - 1) / 2))) Filter.atTop (𝓝 1) :=
      (tendsto_rpow_div.comp hz_top).congr (fun n ↦ by dsimp only [Function.comp_def]; ring_nf)
    simpa [Real.one_rpow] using hcomp.rpow_const (Or.inl one_ne_zero)
  have hbase_lim : Filter.Tendsto
      (fun n ↦ (2 * Real.pi / (((k n : ℝ) - 1) / 2)) ^ (1 / ((k n : ℝ) - 1)))
      Filter.atTop (𝓝 1) := by
    have hdiv := h2pi_z.div hsqrt_z one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr (fun n ↦ ?_)
    dsimp only [Pi.div_apply]
    have hk1 := (hadm n).sub_one_pos_real
    rw [← Real.rpow_mul (by positivity),
      show 1 / (((k n : ℝ) - 1) / 2) * (1 / 2 : ℝ) = 1 / ((k n : ℝ) - 1) by field_simp [hk1.ne'],
      ← Real.div_rpow (by positivity) (by positivity)]
  have hexp_lim : Filter.Tendsto
      (fun n ↦ Real.exp (1 / (6 * (((k n : ℝ) - 1) ^ 2 / 2)))) Filter.atTop (𝓝 1) := by
    have hden_top := (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      hk1_top).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 6)
    have hcomp := (Real.continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_top)
    rw [Real.exp_zero] at hcomp
    exact hcomp.congr (fun n ↦ by dsimp only [Function.comp_def]; ring_nf)
  have hupper_lim : Filter.Tendsto (fun n ↦
      Real.exp (1 / (6 * (((k n : ℝ) - 1) ^ 2 / 2))) *
        (2 * Real.pi / (((k n : ℝ) - 1) / 2)) ^ (1 / ((k n : ℝ) - 1))) Filter.atTop (𝓝 1) := by
    simpa only [one_mul] using hexp_lim.mul hbase_lim
  have hbase_id : ∀ n : ℕ,
      let z : ℝ := ((k n : ℝ) - 1) / 2
      (Real.sqrt (2 * Real.pi / z) * (z / Real.exp 1) ^ z) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) /
          (z / Real.exp 1) = (2 * Real.pi / z) ^ (1 / ((k n : ℝ) - 1)) := by
    intro n z
    have hk1 := (hadm n).sub_one_pos_real
    have hz : 0 < z := by dsimp [z]; positivity
    have he1 : z * (2 / ((k n : ℝ) - 1)) = 1 := by dsimp [z]; field_simp [hk1.ne']
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), he1, Real.rpow_one,
      show (1 / 2 : ℝ) * (2 / ((k n : ℝ) - 1)) = 1 / ((k n : ℝ) - 1) by ring]
    field_simp [(div_pos hz (Real.exp_pos 1)).ne']
  have hratio_lim : Filter.Tendsto (fun n ↦
      Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) /
        ((((k n : ℝ) - 1) / 2) / Real.exp 1)) Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase_lim hupper_lim
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · set z : ℝ := ((k n : ℝ) - 1) / 2
      have hk1 := (hadm n).sub_one_pos_real; have hz : 0 < z := by dsimp [z]; positivity
      have hst := Real.rpow_le_rpow (by positivity) (stirling_lower_bound hz)
        (by positivity : 0 ≤ 2 / ((k n : ℝ) - 1))
      rw [← hbase_id n]; exact div_le_div_of_nonneg_right hst (div_pos hz (Real.exp_pos 1)).le
    · set z : ℝ := ((k n : ℝ) - 1) / 2
      have hk1 := (hadm n).sub_one_pos_real; have hz : 0 < z := by dsimp [z]; positivity
      have hst := Real.rpow_le_rpow (Real.Gamma_pos_of_pos hz).le (stirling_upper_bound hz)
        (by positivity : 0 ≤ 2 / ((k n : ℝ) - 1))
      have hexp_rpow : (Real.exp (1 / (12 * z))) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) =
          Real.exp (1 / (6 * (((k n : ℝ) - 1) ^ 2 / 2))) := by
        rw [← Real.exp_mul]; congr 1; dsimp [z]; field_simp [hk1.ne']; ring
      have hrhs : (Real.exp (1 / (12 * z)) * Real.sqrt (2 * Real.pi / z) *
            (z / Real.exp 1) ^ z) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) / (z / Real.exp 1) =
          Real.exp (1 / (6 * (((k n : ℝ) - 1) ^ 2 / 2))) *
            (2 * Real.pi / z) ^ (1 / ((k n : ℝ) - 1)) := by
        rw [mul_assoc (Real.exp (1 / (12 * z))),
          Real.mul_rpow (Real.exp_pos _).le (by positivity), hexp_rpow,
          mul_div_assoc, hbase_id n]
      rw [← hrhs]
      exact div_le_div_of_nonneg_right hst (div_pos hz (Real.exp_pos 1)).le
  have hprod := (hratio_lim.inv₀ one_ne_zero).mul (tendsto_k_div_k_sub_one hadm hk_top)
  rw [inv_one, one_mul] at hprod
  refine hprod.congr (fun n ↦ ?_)
  have hk1_ne := (hadm n).sub_one_pos_real.ne'
  have hG_ne : Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith [(hadm n).sub_one_pos_real])) _).ne'
  field_simp [hk1_ne, hG_ne, (Real.exp_pos 1).ne']

/-! ### Key critical-scale asymptotic (`eq:later`) -/

/-- Key asymptotic (`eq:later`): for admissible `(d_n, k_n)` with `d_n → ∞` and
`k_n / d_n → 1 / 2`,
`σ_n^{4/(k_n - 1)} * ((k_n - 1) / r_n)^2 / (e * π * d_n / r_n^{d_n/k_n}) → 1`. -/
theorem tendsto_sigma_rpow_mul_sq_div_later {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2))) :
    Filter.Tendsto (fun n ↦
      sigma (d n) (k n) ^ ((4 : ℝ) / ((k n : ℝ) - 1)) *
          (((k n : ℝ) - 1) / ((2 * k n - d n - 1 : ℕ) : ℝ)) ^ 2 /
        (Real.exp 1 * Real.pi * (d n : ℝ) /
          ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))) Filter.atTop (𝓝 1) := by
  have hk_top := tendsto_k_atTop_of_div hadm hd hk
  have hdk := tendsto_d_div_k_two hk
  have hA : Filter.Tendsto
      (fun n ↦ Real.pi ^ (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) / Real.pi)
      Filter.atTop (𝓝 1) := by
    have hexp : Filter.Tendsto
        (fun n ↦ ((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) Filter.atTop (𝓝 1) := by
      have hden : Filter.Tendsto (fun n ↦ 1 - 1 / (k n : ℝ)) Filter.atTop (𝓝 1) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hk_top)
      have hq := (hdk.sub_const (1 : ℝ)).div hden one_ne_zero
      norm_num at hq
      refine hq.congr (fun n ↦ ?_)
      dsimp only [Pi.div_apply]
      have hk_ne := (hadm n).k_pos_real.ne'; have hk1_ne := (hadm n).sub_one_pos_real.ne'
      field_simp [hk_ne, hk1_ne]
    have hpi := (tendsto_const_nhds (x := Real.pi)).rpow hexp (Or.inl Real.pi_pos.ne')
    rw [Real.rpow_one] at hpi
    simpa [div_self Real.pi_pos.ne'] using hpi.div_const Real.pi
  have hD : Filter.Tendsto (fun n ↦ 2 * (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 1) := by
    simpa [mul_div_assoc] using hk.const_mul 2
  have hE : Filter.Tendsto (fun n ↦ (((k n : ℝ) - 1) / (k n : ℝ)) ^ 2) Filter.atTop (𝓝 1) := by
    have h1 := (tendsto_k_div_k_sub_one hadm hk_top).inv₀ one_ne_zero
    rw [inv_one] at h1
    simpa using (h1.congr (fun n ↦ inv_div _ _)).pow 2
  have hF : Filter.Tendsto (fun n ↦
      (((2 * k n - d n - 1 : ℕ) : ℝ) ^ (1 / ((k n : ℝ) - 1))) ^ (1 - (d n : ℝ) / (k n : ℝ)))
      Filter.atTop (𝓝 1) := by
    simpa [Real.one_rpow] using (tendsto_r_rpow_inv_k_sub_one hadm hk_top).rpow
      (by simpa [show (1 : ℝ) - 2 = -1 by norm_num] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hdk)
      (Or.inl one_ne_zero)
  have hprod := ((((hA.mul (tendsto_gamma_r_rpow_div hadm hd hk)).mul
    (tendsto_gamma_k_sub_one_rpow_div hadm hd hk)).mul hD).mul hE).mul hF
  simp only [one_mul] at hprod
  refine hprod.congr (fun n ↦ ?_)
  have hn := hadm n
  have hd_pos := hn.d_pos_real; have hk_pos := hn.k_pos_real; have hk1_pos := hn.sub_one_pos_real
  set r : ℝ := ((2 * k n - d n - 1 : ℕ) : ℝ)
  have hr_pos := hn.r_pos_real
  have hr_eq : r = 2 * (k n : ℝ) - (d n : ℝ) - 1 := hn.r_cast_eq
  have hsig_eq : sigma (d n) (k n) ^ ((4 : ℝ) / ((k n : ℝ) - 1)) =
      Real.pi ^ (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) *
        Real.Gamma (r / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) /
          Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) := by
    have hsq_pow : sigma (d n) (k n) ^ ((4 : ℝ) / ((k n : ℝ) - 1)) =
        sigmaSq (d n) (k n) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) := by
      rw [← sigma_sq hn, ← Real.rpow_natCast (sigma (d n) (k n)) 2,
        ← Real.rpow_mul (sigma_pos hn).le]
      congr 1; push_cast; ring
    have hexp_pi : (((d n : ℝ) - (k n : ℝ)) / 2) * ((2 : ℝ) / ((k n : ℝ) - 1)) =
        ((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1) := by
      field_simp [hk1_pos.ne']
    rw [hsq_pow, sigmaSq_eq_gamma hn, ← hr_eq,
      Real.div_rpow (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le,
      Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _)
        (Real.Gamma_pos_of_pos (by positivity)).le,
      ← Real.rpow_mul Real.pi_pos.le, hexp_pi]
  set A : ℝ := r ^ (2 - r / ((k n : ℝ) - 1))
  have hFr : (r ^ (1 / ((k n : ℝ) - 1))) ^ (1 - (d n : ℝ) / (k n : ℝ)) =
      r ^ ((d n : ℝ) / (k n : ℝ)) / A := by
    rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_sub hr_pos]
    congr 1; rw [hr_eq]; field_simp [hk_pos.ne', hk1_pos.ne']; ring
  have hr_sq : r ^ (r / ((k n : ℝ) - 1)) = r ^ 2 / A := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]; congr 1; push_cast; ring
  change Real.pi ^ (((d n : ℝ) - (k n : ℝ)) / ((k n : ℝ) - 1)) / Real.pi *
      (Real.Gamma (r / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) / r ^ (r / ((k n : ℝ) - 1))) *
      (((k n : ℝ) / (2 * Real.exp 1)) /
        Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1))) *
      (2 * (k n : ℝ) / (d n : ℝ)) * (((k n : ℝ) - 1) / (k n : ℝ)) ^ 2 *
      (r ^ (1 / ((k n : ℝ) - 1))) ^ (1 - (d n : ℝ) / (k n : ℝ)) =
    sigma (d n) (k n) ^ ((4 : ℝ) / ((k n : ℝ) - 1)) * (((k n : ℝ) - 1) / r) ^ 2 /
      (Real.exp 1 * Real.pi * (d n : ℝ) / r ^ ((d n : ℝ) / (k n : ℝ)))
  rw [hsig_eq, hFr, hr_sq]
  have hGr_ne : Real.Gamma (r / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (div_pos hr_pos two_pos)) _).ne'
  have hGk_ne : Real.Gamma (((k n : ℝ) - 1) / 2) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _).ne'
  have hA_ne : A ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  have hrdk_ne : r ^ ((d n : ℝ) / (k n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  dsimp only [r] at hGr_ne hA_ne hrdk_ne ⊢
  field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', hGr_ne, hGk_ne, hA_ne, hrdk_ne,
    hd_pos.ne', hk_pos.ne', hr_pos.ne']

/-- Corrected key asymptotic (`eq:later` with `ε` factor): for `ε > 0` and admissible
`(d_n, k_n)` with `d_n → ∞` and `k_n / d_n → 1 / 2`, setting `x_n = (σ_n * ε)^{2/(k_n - 1)}`,
we have `(x_n * (k_n - 1) / r_n)^2 / (e * π * d_n / r_n^{d_n / k_n}) → 1`. -/
theorem tendsto_x_mul_ratio_sq_div_later {d k : ℕ → ℕ} (hadm : ∀ n, IsAdmissible (d n) (k n))
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (d n : ℝ)) Filter.atTop (𝓝 (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n ↦
      ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1)) *
            ((k n : ℝ) - 1) / ((2 * k n - d n - 1 : ℕ) : ℝ)) ^ 2 /
        (Real.exp 1 * Real.pi * (d n : ℝ) /
          ((2 * k n - d n - 1 : ℕ) : ℝ) ^ ((d n : ℝ) / (k n : ℝ)))) Filter.atTop (𝓝 1) := by
  have heps_lim := tendsto_rpow_zero_nhds_one' hε ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
    (tendsto_sub_one_atTop (tendsto_k_atTop_of_div hadm hd hk)))
  have hprod := heps_lim.mul (tendsto_sigma_rpow_mul_sq_div_later hadm hd hk)
  rw [one_mul] at hprod
  refine hprod.congr (fun n ↦ ?_)
  have hsig_pos := sigma_pos (hadm n)
  have h1 : ((sigma (d n) (k n) * ε) ^ ((2 : ℝ) / ((k n : ℝ) - 1))) ^ 2 =
      ε ^ ((4 : ℝ) / ((k n : ℝ) - 1)) * sigma (d n) (k n) ^ ((4 : ℝ) / ((k n : ℝ) - 1)) := by
    rw [Real.mul_rpow hsig_pos.le hε.le, mul_pow,
      ← Real.rpow_natCast (sigma (d n) (k n) ^ _) 2, ← Real.rpow_natCast (ε ^ _) 2,
      ← Real.rpow_mul hsig_pos.le, ← Real.rpow_mul hε.le]
    push_cast; rw [show (2 : ℝ) / ((k n : ℝ) - 1) * 2 = 4 / ((k n : ℝ) - 1) by ring]; ring
  rw [mul_div_assoc ((sigma (d n) (k n) * ε) ^ _), mul_pow, div_pow, h1, ← div_pow]; ring

end Papers.arxiv_2511_20519
