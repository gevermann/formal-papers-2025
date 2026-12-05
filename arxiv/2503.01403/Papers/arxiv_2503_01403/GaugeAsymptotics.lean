module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.FundamentalSolution
public import «Papers».arxiv_2503_01403.OscillatoryAsymptotics
public import «Papers».arxiv_2503_01403.VolterraBounds
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Expansion of the Gauge-Transformed Volterra Solution

Establishes the uniform $o(e^{|\mathrm{Im}\mu| (x - a)} / \mu)$ asymptotic expansion of the
gauge-transformed Volterra solution `gaugeVolterraSol` and its trigonometric back-transformation.

## Main declarations

- `Papers.arxiv_2503_01403.gaugeAsympApprox`: two-term $O(1/\mu)$ asymptotic approximation of
  the gauge-transformed Volterra solution.
- `Papers.arxiv_2503_01403.gaugeVolterraSol_asymp`: uniform
  $o(e^{|\mathrm{Im}\mu| (x - a)} / \mu)$ remainder bound on $[a, b]$.
- `Papers.arxiv_2503_01403.norm_gaugeAsympApprox_sub`: Lipschitz dependence of `gaugeAsympApprox`
  on the initial data.
- `Papers.arxiv_2503_01403.backTransform_gaugeAsympApprox_eq`: algebraic back-transformation of
  `gaugeAsympApprox` into trigonometric form.
- `Papers.arxiv_2503_01403.complex_cos_exp`, `Papers.arxiv_2503_01403.complex_sin_exp`,
  `Papers.arxiv_2503_01403.complex_cos_real_exp`,
  `Papers.arxiv_2503_01403.complex_sin_real_exp`: Euler exponential identities used across the
  trigonometric asymptotic reductions.

## Source correspondence

- Gauge-transformed asymptotic expansion supporting Theorem 1 in Section 2:
  `main.tex`, lines 211–437.
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral Asymptotics
open scoped Topology

namespace Papers.arxiv_2503_01403

/-- Two-term $O(1/\mu)$ asymptotic approximation of `gaugeVolterraSol` on $[a, b]$. -/
noncomputable def gaugeAsympApprox (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (a : ℝ)
    (w₁₀ w₂₀ : ℂ) (x : ℝ) : ℂ × ℂ :=
  (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
      ((m : ℂ) * w₂₀ / (2 * μ)) *
        (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ))) +
      (I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀,
   Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ +
      ((m : ℂ) * w₁₀ / (2 * μ)) *
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ))) -
      (I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀)

private lemma continuous_gaugeAsympApprox (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V) (μ : ℂ)
    (a : ℝ) (w₁₀ w₂₀ : ℂ) :
    Continuous (gaugeAsympApprox m V μ a w₁₀ w₂₀) := by
  have hrho : Continuous (rho V) := continuous_rho hV
  unfold gaugeAsympApprox
  fun_prop

private lemma gaugeVolterraSol_asymp_residual (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ (w₁₀ w₂₀ : ℂ),
      let M₀ : ℝ := max ‖w₁₀‖ ‖w₂₀‖
      let w₁ : ℝ → ℂ := fun x ↦ (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1
      let w₂ : ℝ → ℂ := fun x ↦ (gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2
      let wh₁ : ℝ → ℂ := fun x ↦ (gaugeAsympApprox m V μ a w₁₀ w₂₀ x).1
      let wh₂ : ℝ → ℂ := fun x ↦ (gaugeAsympApprox m V μ a w₁₀ w₂₀ x).2
      ∀ x ∈ Icc a b,
        ‖(w₁ x - wh₁ x) - I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ)) * (w₂ t - wh₂ t)‖ ≤
          ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) ∧
        ‖(w₂ x - wh₂ x) + I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ)) * (w₁ t - wh₁ t)‖ ≤
          ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
  intro ε hε
  have hrho : Continuous (rho V) := continuous_rho hV
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hV.norm.continuousOn
  set MV : ℝ := max ‖V x₀‖ 1
  have hMV_pos : 0 < MV := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMV_bound : ∀ t ∈ Icc a b, |V t| ≤ MV := fun t ht ↦ by
    rw [← Real.norm_eq_abs]; exact (hx₀ ht).trans (le_max_left _ _)
  let h₁ : ℝ → ℂ := fun t ↦ (V t : ℂ) * Complex.exp (-2 * I * (rho V t : ℂ))
  let h₂ : ℝ → ℂ := fun t ↦ (V t : ℂ) * Complex.exp (2 * I * (rho V t : ℂ))
  have hh₁ : Continuous h₁ := by dsimp only [h₁]; fun_prop
  have hh₂ : Continuous h₂ := by dsimp only [h₂]; fun_prop
  let C_rl : ℝ := |m| + 1
  set δ₀ : ℝ := ε / (2 * C_rl)
  have hδ₀ : 0 < δ₀ := div_pos hε (by dsimp only [C_rl]; positivity)
  obtain ⟨R₁, hR₁, hRL₁⟩ :=
    riemann_lebesgue_shifted_exp (s := 1) (by norm_num) hab hh₁ δ₀ hδ₀
  obtain ⟨R₂, hR₂, hRL₂⟩ :=
    riemann_lebesgue_shifted_exp (s := -1) (by norm_num) hab hh₂ δ₀ hδ₀
  let C_ibp1 : ℝ := (2 + 2 * MV * (b - a)) / 2
  let C_ibp2 : ℝ := (2 * (b - a) + (1 + 2 * (b - a) * MV) * (b - a)) / 2
  let C_quad : ℝ := |m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2 + 1
  have hC_quad : 0 < C_quad := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 : 0 ≤ C_ibp1 := by dsimp only [C_ibp1]; positivity
    have h2 : 0 ≤ C_ibp2 := by dsimp only [C_ibp2]; positivity
    dsimp only [C_quad]; positivity
  set R : ℝ := max (max R₁ R₂) (2 * C_quad / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨R, hR_pos, ?_⟩
  intro μ hμ w₁₀ w₂₀ M₀ w₁ w₂ wh₁ wh₂ x hx
  have hμR₁ : R₁ ≤ ‖μ‖ := (le_max_left R₁ R₂ |>.trans (le_max_left _ _)).trans hμ
  have hμR₂ : R₂ ≤ ‖μ‖ := (le_max_right R₁ R₂ |>.trans (le_max_left _ _)).trans hμ
  have hμ_quad : 2 * C_quad / ε ≤ ‖μ‖ :=
    (show 2 * C_quad / ε ≤ 2 * C_quad / ε + 1 by linarith).trans ((le_max_right _ _).trans hμ)
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le hR_pos hμ
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  have hhw₁ : M₀ ≥ ‖w₁₀‖ := le_max_left _ _
  have hhw₂ : M₀ ≥ ‖w₂₀‖ := le_max_right _ _
  have hM₀ : 0 ≤ M₀ := le_trans (norm_nonneg _) hhw₁
  have hwf1 :
      w₁ x = Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
        I * (m : ℂ) * ∫ t in a..x,
          Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) * w₂ t := by
    have hfp := congrArg Prod.fst (gaugeVolterraSol_fixedPoint m hV μ hab w₁₀ w₂₀ hx)
    simpa [gaugePicardStep, w₁, w₂] using hfp
  have hwf2 :
      w₂ x = Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ -
        I * (m : ℂ) * ∫ t in a..x,
          Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) * w₁ t := by
    have hfp := congrArg Prod.snd (gaugeVolterraSol_fixedPoint m hV μ hab w₁₀ w₂₀ hx)
    simpa [gaugePicardStep, w₁, w₂] using hfp
  let w₁_free : ℝ → ℂ := fun t ↦ Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * w₁₀
  let w₂_free : ℝ → ℂ := fun t ↦ Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * w₂₀
  let g_free1 : ℝ → ℂ := fun t ↦
    ((m : ℂ) * w₂₀ / (2 * μ)) *
      (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) -
        Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ)))
  let g_free2 : ℝ → ℂ := fun t ↦
    ((m : ℂ) * w₁₀ / (2 * μ)) *
      (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) -
        Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ)))
  let g_quad1 : ℝ → ℂ := fun t ↦
    (I * (m : ℂ) ^ 2 * ((t - a : ℝ) : ℂ) / (2 * μ)) *
      Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * w₁₀
  let g_quad2 : ℝ → ℂ := fun t ↦
    -(I * (m : ℂ) ^ 2 * ((t - a : ℝ) : ℂ) / (2 * μ)) *
      Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * w₂₀
  let K₁_2 : ℝ → ℂ := fun t ↦
    I * (m : ℂ) * ∫ u in a..t,
      Complex.exp (-I * μ * ((t - u : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V u : ℂ)) * w₂_free u
  let K₂_1 : ℝ → ℂ := fun t ↦
    -I * (m : ℂ) * ∫ u in a..t,
      Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V u : ℂ)) * w₁_free u
  have hK₁_eq :
      K₁_2 x = I * (m : ℂ) * w₂₀ *
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ u in a..x, Complex.exp (2 * I * μ * ((u - a : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V u : ℂ))) := by
    dsimp only [K₁_2, w₂_free]
    rw [← intervalIntegral.integral_const_mul]
    conv_rhs =>
      rw [mul_assoc, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : Complex.exp (-I * μ * ((x - u : ℝ) : ℂ)) *
        Complex.exp (I * μ * ((u - a : ℝ) : ℂ)) =
        Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
          Complex.exp (2 * I * μ * ((u - a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc I * (m : ℂ) * (Complex.exp (-I * μ * ((x - u : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V u : ℂ)) *
            (Complex.exp (I * μ * ((u - a : ℝ) : ℂ)) * w₂₀))
        = I * (m : ℂ) * (w₂₀ * ((Complex.exp (-I * μ * ((x - u : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((u - a : ℝ) : ℂ))) *
            Complex.exp (-2 * I * (rho V u : ℂ)))) := by ring
      _ = I * (m : ℂ) * (w₂₀ * (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            (Complex.exp (2 * I * μ * ((u - a : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V u : ℂ))))) := by rw [hexp]; ring
  have hK₂_eq :
      K₂_1 x = -I * (m : ℂ) * w₁₀ *
        (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ u in a..x, Complex.exp (-2 * I * μ * ((u - a : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V u : ℂ))) := by
    dsimp only [K₂_1, w₁_free]
    rw [← intervalIntegral.integral_const_mul]
    conv_rhs =>
      rw [mul_assoc, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : Complex.exp (I * μ * ((x - u : ℝ) : ℂ)) *
        Complex.exp (-I * μ * ((u - a : ℝ) : ℂ)) =
        Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
          Complex.exp (-2 * I * μ * ((u - a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc -I * (m : ℂ) * (Complex.exp (I * μ * ((x - u : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V u : ℂ)) *
            (Complex.exp (-I * μ * ((u - a : ℝ) : ℂ)) * w₁₀))
        = -I * (m : ℂ) * (w₁₀ * ((Complex.exp (I * μ * ((x - u : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((u - a : ℝ) : ℂ))) *
            Complex.exp (2 * I * (rho V u : ℂ)))) := by ring
      _ = -I * (m : ℂ) * (w₁₀ * (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            (Complex.exp (-2 * I * μ * ((u - a : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V u : ℂ))))) := by rw [hexp]; ring
  let g₁ : ℝ → ℂ := fun t ↦ Complex.exp (-2 * I * (rho V t : ℂ))
  let g₁' : ℝ → ℂ := fun t ↦ -2 * I * (V t : ℂ) * Complex.exp (-2 * I * (rho V t : ℂ))
  let g₂ : ℝ → ℂ := fun t ↦ Complex.exp (2 * I * (rho V t : ℂ))
  let g₂' : ℝ → ℂ := fun t ↦ 2 * I * (V t : ℂ) * Complex.exp (2 * I * (rho V t : ℂ))
  have hg₁_d : ∀ t ∈ Icc a b, HasDerivAt g₁ (g₁' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ ((rho V u : ℝ) : ℂ)) (V t : ℂ) t := by
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := rho V t)).comp_hasDerivAt t
        (hasDerivAt_rho hV t)
      convert hc using 1
      · rfl
      · rfl
    have h2 := h1.const_mul (-2 * I)
    convert (Complex.hasDerivAt_exp _).comp t h2 using 1
    · ext u; dsimp only [g₁, Function.comp_apply]
    · dsimp only [g₁']; ring
  have hg₂_d : ∀ t ∈ Icc a b, HasDerivAt g₂ (g₂' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ ((rho V u : ℝ) : ℂ)) (V t : ℂ) t := by
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := rho V t)).comp_hasDerivAt t
        (hasDerivAt_rho hV t)
      convert hc using 1
      · rfl
      · rfl
    have h2 := h1.const_mul (2 * I)
    convert (Complex.hasDerivAt_exp _).comp t h2 using 1
    · ext u; dsimp only [g₂, Function.comp_apply]
    · dsimp only [g₂']; ring
  have hg₁'_c : ContinuousOn g₁' (Icc a b) := by
    dsimp only [g₁']; fun_prop (disch := exact hV)
  have hg₂'_c : ContinuousOn g₂' (Icc a b) := by
    dsimp only [g₂']; fun_prop (disch := exact hV)
  have hg₁_b : ∀ t ∈ Icc a b, ‖g₁ t‖ ≤ 1 := fun t _ ↦ by
    dsimp only [g₁]; rw [Complex.norm_exp]; simp
  have hg₂_b : ∀ t ∈ Icc a b, ‖g₂ t‖ ≤ 1 := fun t _ ↦ by
    dsimp only [g₂]; rw [Complex.norm_exp]; simp
  have hg₁'_b : ∀ t ∈ Icc a b, ‖g₁' t‖ ≤ 2 * MV := fun t ht ↦ by
    dsimp only [g₁']
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    simp
    linarith [hMV_bound t ht]
  have hg₂'_b : ∀ t ∈ Icc a b, ‖g₂' t‖ ≤ 2 * MV := fun t ht ↦ by
    dsimp only [g₂']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    simp
    linarith [hMV_bound t ht]
  let R_rl1 : ℂ :=
    ((m : ℂ) * w₂₀ / (2 * μ)) *
      ∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
        ((2 * I * (V u : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)))
  let R_rl2 : ℂ :=
    (-(m : ℂ) * w₁₀ / (2 * μ)) *
      ∫ u in a..x, Complex.exp (-I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
        ((2 * I * (V u : ℂ)) * Complex.exp (2 * I * (rho V u : ℂ)))
  have hK₁_split : K₁_2 x = g_free1 x + R_rl1 := by
    rw [hK₁_eq]
    have hibp := ibp_shifted_exp_eq 1 one_ne_zero μ hμ_ne a x
      (fun u hu ↦ hg₁_d u ⟨(uIcc_of_le hx.1 ▸ hu).1, (uIcc_of_le hx.1 ▸ hu).2.trans hx.2⟩)
      ((hg₁'_c.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable)
    have hibp' : Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ u in a..x, Complex.exp (2 * I * μ * ((u - a : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V u : ℂ)) =
        (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ))) /
          (2 * I * μ) -
        (∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
          (-2 * I * (V u : ℂ) * Complex.exp (-2 * I * (rho V u : ℂ)))) / (2 * I * μ) := by
      simpa [g₁, g₁'] using hibp
    rw [hibp']
    dsimp only [g_free1, R_rl1]
    have hneg_int : (∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
        (-2 * I * (V u : ℂ) * Complex.exp (-2 * I * (rho V u : ℂ)))) =
        -(∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
          ((2 * I * (V u : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [hneg_int]
    field_simp [hμ_ne]
    ring
  have hK₂_split : K₂_1 x = g_free2 x + R_rl2 := by
    rw [hK₂_eq]
    have hibp := ibp_shifted_exp_eq (-1) (by norm_num) μ hμ_ne a x
      (fun u hu ↦ hg₂_d u ⟨(uIcc_of_le hx.1 ▸ hu).1, (uIcc_of_le hx.1 ▸ hu).2.trans hx.2⟩)
      ((hg₂'_c.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable)
    have hibp' : Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ u in a..x, Complex.exp (-2 * I * μ * ((u - a : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V u : ℂ)) =
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ))) /
          (-2 * I * μ) -
        (∫ u in a..x, Complex.exp (-I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
          (2 * I * (V u : ℂ) * Complex.exp (2 * I * (rho V u : ℂ)))) / (-2 * I * μ) := by
      simpa [g₂, g₂'] using hibp
    rw [hibp']
    dsimp only [g_free2, R_rl2]
    field_simp [hμ_ne]
    ring
  have hRrl1_b : ‖R_rl1‖ ≤ |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
    dsimp only [R_rl1]
    rw [norm_mul]
    have hfac : ‖(m : ℂ) * w₂₀ / (2 * μ)‖ ≤ |m| * M₀ / (2 * ‖μ‖) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₂ (abs_nonneg _))
        (by positivity)
    have hrl := hRL₁ μ hμR₁ x hx
    have h2 : ‖∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
        ((2 * I * (V u : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)))‖ ≤
        2 * δ₀ * Real.exp (|μ.im| * (x - a)) := by
      have hrw : (∫ u in a..x, Complex.exp (I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
          ((2 * I * (V u : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)))) =
          (2 * I) * ∫ u in a..x,
            Complex.exp (((1 : ℝ) : ℂ) * I * μ * ((2 * u - x - a : ℝ) : ℂ)) * h₁ u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [h₁]; simp only [Complex.ofReal_one, one_mul]; ring
      rw [hrw, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have h2' := mul_le_mul_of_nonneg_left hrl zero_le_two
      linarith
    calc ‖(m : ℂ) * w₂₀ / (2 * μ)‖ * ‖∫ u in a..x, _‖
        ≤ (|m| * M₀ / (2 * ‖μ‖)) * (2 * δ₀ * Real.exp (|μ.im| * (x - a))) :=
          mul_le_mul hfac h2 (norm_nonneg _) (by positivity)
      _ = |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          field_simp [hμ_pos.ne']
  have hRrl2_b : ‖R_rl2‖ ≤ |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
    dsimp only [R_rl2]
    rw [norm_mul]
    have hfac : ‖-(m : ℂ) * w₁₀ / (2 * μ)‖ ≤ |m| * M₀ / (2 * ‖μ‖) := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₁ (abs_nonneg _))
        (by positivity)
    have hrl := hRL₂ μ hμR₂ x hx
    have h2 : ‖∫ u in a..x, Complex.exp (-I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
        ((2 * I * (V u : ℂ)) * Complex.exp (2 * I * (rho V u : ℂ)))‖ ≤
        2 * δ₀ * Real.exp (|μ.im| * (x - a)) := by
      have hrw : (∫ u in a..x, Complex.exp (-I * μ * ((2 * u - x - a : ℝ) : ℂ)) *
          ((2 * I * (V u : ℂ)) * Complex.exp (2 * I * (rho V u : ℂ)))) =
          (2 * I) * ∫ u in a..x,
            Complex.exp (((-1 : ℝ) : ℂ) * I * μ * ((2 * u - x - a : ℝ) : ℂ)) * h₂ u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp only [h₂]; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]; ring
      rw [hrw, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have h2' := mul_le_mul_of_nonneg_left hrl zero_le_two
      linarith
    calc ‖-(m : ℂ) * w₁₀ / (2 * μ)‖ * ‖∫ u in a..x, _‖
        ≤ (|m| * M₀ / (2 * ‖μ‖)) * (2 * δ₀ * Real.exp (|μ.im| * (x - a))) :=
          mul_le_mul hfac h2 (norm_nonneg _) (by positivity)
      _ = |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          field_simp [hμ_pos.ne']
  have hb_free1 : ‖(I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
        g_free2 t) - g_quad1 x‖ ≤
      (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
    have hterm1 : (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V t : ℂ)) *
        (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)))) =
        ((x - a : ℝ) : ℂ) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) := by
      have hconst : (fun t : ℝ ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) *
          (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)))) =
          fun _ ↦ Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) := by
        ext t
        have h1 : Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) =
            Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (-2 * I * (rho V t : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        calc _ = (Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (-I * μ * ((t - a : ℝ) : ℂ))) *
              (Complex.exp (-2 * I * (rho V t : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ))) := by
              ring
          _ = Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * 1 := by rw [h1, h2]
          _ = Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) := mul_one _
      rw [hconst, intervalIntegral.integral_const, Complex.real_smul]
    have hterm2 : (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V t : ℂ)) *
        (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ)))) =
        Complex.exp (2 * I * (rho V a : ℂ)) * (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) =
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc _ = Complex.exp (2 * I * (rho V a : ℂ)) *
              ((Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (I * μ * ((t - a : ℝ) : ℂ))) *
                Complex.exp (-2 * I * (rho V t : ℂ))) := by ring
        _ = Complex.exp (2 * I * (rho V a : ℂ)) *
              (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                (Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * (rho V t : ℂ)))) := by rw [hexp]; ring
    have hsplit_eq : (I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
          g_free2 t) - g_quad1 x =
        -(I * (m : ℂ) ^ 2 * w₁₀ * Complex.exp (2 * I * (rho V a : ℂ)) / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ))) := by
      have hsplit_int : (∫ t in a..x,
          Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
            g_free2 t) =
          ((m : ℂ) * w₁₀ / (2 * μ)) *
            (((x - a : ℝ) : ℂ) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) -
              Complex.exp (2 * I * (rho V a : ℂ)) * (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
                  Complex.exp (-2 * I * (rho V t : ℂ)))) := by
        rw [← hterm1, ← hterm2, ← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) a x)
          (Continuous.intervalIntegrable (by fun_prop) a x), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [g_free2]; ring
      rw [hsplit_int]
      dsimp only [g_quad1]; ring
    rw [hsplit_eq, norm_mul]
    have hibp := ibp_shifted_exp_bound (s := 1) (by norm_num) μ hμ_ne hx.1 hx.2
      hg₁_d hg₁'_c zero_le_one (by positivity) hg₁_b hg₁'_b
    have hmul1 : Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) * g₁ t =
        Complex.exp (-((1 : ℝ) : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (((1 : ℝ) : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) * g₁ t := by
      simp
    have hfac : ‖-(I * (m : ℂ) ^ 2 * w₁₀ * Complex.exp (2 * I * (rho V a : ℂ)) / (2 * μ))‖ ≤
        (|m| ^ 2 / 2) * M₀ / ‖μ‖ := by
      rw [norm_neg, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
      have he0 : ‖Complex.exp (2 * I * (rho V a : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [he0, mul_one]
      calc |m| ^ 2 * ‖w₁₀‖ / (2 * ‖μ‖)
          ≤ |m| ^ 2 * M₀ / (2 * ‖μ‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₁ (sq_nonneg _))
              (by positivity)
        _ = (|m| ^ 2 / 2) * M₀ / ‖μ‖ := by ring
    calc ‖-(I * (m : ℂ) ^ 2 * w₁₀ * Complex.exp (2 * I * (rho V a : ℂ)) / (2 * μ))‖ *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ))‖
        ≤ ((|m| ^ 2 / 2) * M₀ / ‖μ‖) *
            (((2 * 1 + (2 * MV) * (b - a)) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a))) := by
            refine mul_le_mul hfac ?_ (norm_nonneg _) (by positivity)
            dsimp only [g₁] at hibp
            simpa [hmul1] using hibp
      _ = (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
            dsimp only [C_ibp1]; ring
  have hb_free2 : ‖(-I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
        g_free1 t) - g_quad2 x‖ ≤
      (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
    have hterm1 : (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V t : ℂ)) *
        (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)))) =
        ((x - a : ℝ) : ℂ) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) := by
      have hconst : (fun t : ℝ ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) *
          (Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)))) =
          fun _ ↦ Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) := by
        ext t
        have h1 : Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) =
            Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (2 * I * (rho V t : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        calc _ = (Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (I * μ * ((t - a : ℝ) : ℂ))) *
              (Complex.exp (2 * I * (rho V t : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ))) := by
              ring
          _ = Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * 1 := by rw [h1, h2]
          _ = Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) := mul_one _
      rw [hconst, intervalIntegral.integral_const, Complex.real_smul]
    have hterm2 : (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V t : ℂ)) *
        (Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ)))) =
        Complex.exp (-2 * I * (rho V a : ℂ)) * (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) =
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc _ = Complex.exp (-2 * I * (rho V a : ℂ)) *
              ((Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (-I * μ * ((t - a : ℝ) : ℂ))) *
                Complex.exp (2 * I * (rho V t : ℂ))) := by ring
        _ = Complex.exp (-2 * I * (rho V a : ℂ)) *
              (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                (Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
                  Complex.exp (2 * I * (rho V t : ℂ)))) := by rw [hexp]; ring
    have hsplit_eq : (-I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
          g_free1 t) - g_quad2 x =
        (I * (m : ℂ) ^ 2 * w₂₀ * Complex.exp (-2 * I * (rho V a : ℂ)) / (2 * μ)) *
          (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ))) := by
      have hsplit_int : (∫ t in a..x,
          Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
            g_free1 t) =
          ((m : ℂ) * w₂₀ / (2 * μ)) *
            (((x - a : ℝ) : ℂ) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) -
              Complex.exp (-2 * I * (rho V a : ℂ)) * (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
                  Complex.exp (2 * I * (rho V t : ℂ)))) := by
        rw [← hterm1, ← hterm2, ← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) a x)
          (Continuous.intervalIntegrable (by fun_prop) a x), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [g_free1]; ring
      rw [hsplit_int]
      dsimp only [g_quad2]; ring
    rw [hsplit_eq, norm_mul]
    have hibp := ibp_shifted_exp_bound (s := -1) (by norm_num) μ hμ_ne hx.1 hx.2
      hg₂_d hg₂'_c zero_le_one (by positivity) hg₂_b hg₂'_b
    have hmul2 : Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) * g₂ t =
        Complex.exp (-((-1 : ℝ) : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) * g₂ t := by
      simp
    have hfac : ‖I * (m : ℂ) ^ 2 * w₂₀ * Complex.exp (-2 * I * (rho V a : ℂ)) / (2 * μ)‖ ≤
        (|m| ^ 2 / 2) * M₀ / ‖μ‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
      have he0 : ‖Complex.exp (-2 * I * (rho V a : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [he0, mul_one]
      calc |m| ^ 2 * ‖w₂₀‖ / (2 * ‖μ‖)
          ≤ |m| ^ 2 * M₀ / (2 * ‖μ‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₂ (sq_nonneg _))
              (by positivity)
        _ = (|m| ^ 2 / 2) * M₀ / ‖μ‖ := by ring
    calc ‖I * (m : ℂ) ^ 2 * w₂₀ * Complex.exp (-2 * I * (rho V a : ℂ)) / (2 * μ)‖ *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ))‖
        ≤ ((|m| ^ 2 / 2) * M₀ / ‖μ‖) *
            (((2 * 1 + (2 * MV) * (b - a)) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a))) := by
            refine mul_le_mul hfac ?_ (norm_nonneg _) (by positivity)
            dsimp only [g₂] at hibp
            simpa [hmul2] using hibp
      _ = (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
            dsimp only [C_ibp1]; ring
  let q₁ : ℝ → ℂ := fun t ↦ ((t - a : ℝ) : ℂ) * Complex.exp (-2 * I * (rho V t : ℂ))
  let q₁' : ℝ → ℂ := fun t ↦
    (1 - 2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ))
  let q₂ : ℝ → ℂ := fun t ↦ ((t - a : ℝ) : ℂ) * Complex.exp (2 * I * (rho V t : ℂ))
  let q₂' : ℝ → ℂ := fun t ↦
    (1 + 2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ))
  have hq₁_d : ∀ t ∈ Icc a b, HasDerivAt q₁ (q₁' t) t := by
    intro t ht
    have ht_d : HasDerivAt (fun u : ℝ ↦ ((u - a : ℝ) : ℂ)) (1 : ℂ) t := by
      have hd0 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := t - a)).comp_hasDerivAt t hd0
      convert hc using 1
      · ext u; simp
      · simp
    convert ht_d.mul (hg₁_d t ht) using 1
    dsimp only [q₁, q₁', g₁']; ring
  have hq₂_d : ∀ t ∈ Icc a b, HasDerivAt q₂ (q₂' t) t := by
    intro t ht
    have ht_d : HasDerivAt (fun u : ℝ ↦ ((u - a : ℝ) : ℂ)) (1 : ℂ) t := by
      have hd0 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := (hasDerivAt_id t).sub_const a
      have hc := (Complex.ofRealCLM.hasFDerivAt (x := t - a)).comp_hasDerivAt t hd0
      convert hc using 1
      · ext u; simp
      · simp
    convert ht_d.mul (hg₂_d t ht) using 1
    dsimp only [q₂, q₂', g₂']; ring
  have hq₁'_c : ContinuousOn q₁' (Icc a b) := by
    dsimp only [q₁']; fun_prop (disch := exact hV)
  have hq₂'_c : ContinuousOn q₂' (Icc a b) := by
    dsimp only [q₂']; fun_prop (disch := exact hV)
  have hq₁_b : ∀ t ∈ Icc a b, ‖q₁ t‖ ≤ b - a := fun t ht ↦ by
    dsimp only [q₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1),
      show ‖Complex.exp (-2 * I * (rho V t : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]
    linarith [ht.2]
  have hq₂_b : ∀ t ∈ Icc a b, ‖q₂ t‖ ≤ b - a := fun t ht ↦ by
    dsimp only [q₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1),
      show ‖Complex.exp (2 * I * (rho V t : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]
    linarith [ht.2]
  have hq₁'_b : ∀ t ∈ Icc a b, ‖q₁' t‖ ≤ 1 + 2 * (b - a) * MV := fun t ht ↦ by
    dsimp only [q₁']
    rw [norm_mul,
      show ‖Complex.exp (-2 * I * (rho V t : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]
    calc ‖1 - 2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 2 * |t - a| * |V t| := by
          rw [norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + 2 * (b - a) * MV := by
          have ht1 : |t - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
          have ht2 := hMV_bound t ht
          gcongr
  have hq₂'_b : ∀ t ∈ Icc a b, ‖q₂' t‖ ≤ 1 + 2 * (b - a) * MV := fun t ht ↦ by
    dsimp only [q₂']
    rw [norm_mul,
      show ‖Complex.exp (2 * I * (rho V t : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp, mul_one]
    calc ‖1 + 2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖2 * I * ((t - a : ℝ) : ℂ) * (V t : ℂ)‖ := norm_add_le _ _
      _ = 1 + 2 * |t - a| * |V t| := by
          rw [norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + 2 * (b - a) * MV := by
          have ht1 : |t - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
          have ht2 := hMV_bound t ht
          gcongr
  have hquad1_b : ‖I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
        g_quad2 t‖ ≤
      (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
    have heq : I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
          g_quad2 t =
        ((m : ℂ) ^ 3 * w₂₀ / (2 * μ)) *
          (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) * q₁ t) := by
      rw [← intervalIntegral.integral_const_mul, ← mul_assoc ((m : ℂ) ^ 3 * w₂₀ / (2 * μ)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) =
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [g_quad2, q₁]
      calc I * (m : ℂ) * (Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (-(I * (m : ℂ) ^ 2 * ((t - a : ℝ) : ℂ) / (2 * μ)) *
                Complex.exp (I * μ * ((t - a : ℝ) : ℂ)) * w₂₀))
          = -(I ^ 2) * ((m : ℂ) ^ 3 * w₂₀ * ((t - a : ℝ) : ℂ) / (2 * μ) *
              Complex.exp (-2 * I * (rho V t : ℂ)) *
              (Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (I * μ * ((t - a : ℝ) : ℂ)))) := by ring
        _ = (m : ℂ) ^ 3 * w₂₀ / (2 * μ) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
              (Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) *
                (((t - a : ℝ) : ℂ) * Complex.exp (-2 * I * (rho V t : ℂ)))) := by
            rw [Complex.I_sq, hexp]; ring
    rw [heq, norm_mul]
    have hibp := ibp_shifted_exp_bound (s := 1) (by norm_num) μ hμ_ne hx.1 hx.2
      hq₁_d hq₁'_c (sub_nonneg.mpr hab) (by have := sub_nonneg.mpr hab; positivity) hq₁_b hq₁'_b
    have hmul1 : Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) * q₁ t =
        Complex.exp (-((1 : ℝ) : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (((1 : ℝ) : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) * q₁ t := by
      simp
    have hfac : ‖(m : ℂ) ^ 3 * w₂₀ / (2 * μ)‖ ≤ (|m| ^ 3 / 2) * M₀ / ‖μ‖ := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_ofNat]
      calc |m| ^ 3 * ‖w₂₀‖ / (2 * ‖μ‖)
          ≤ |m| ^ 3 * M₀ / (2 * ‖μ‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₂ (by positivity))
              (by positivity)
        _ = (|m| ^ 3 / 2) * M₀ / ‖μ‖ := by ring
    calc ‖(m : ℂ) ^ 3 * w₂₀ / (2 * μ)‖ *
          ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (2 * I * μ * ((t - a : ℝ) : ℂ)) * q₁ t‖
        ≤ ((|m| ^ 3 / 2) * M₀ / ‖μ‖) *
            (((2 * (b - a) + (1 + 2 * (b - a) * MV) * (b - a)) / (2 * ‖μ‖)) *
              Real.exp (|μ.im| * (x - a))) := by
            refine mul_le_mul hfac ?_ (norm_nonneg _) (by positivity)
            simpa [hmul1] using hibp
      _ = (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
            dsimp only [C_ibp2]; ring
  have hquad2_b : ‖-I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
        g_quad1 t‖ ≤
      (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
    have heq : -I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
          g_quad1 t =
        ((m : ℂ) ^ 3 * w₁₀ / (2 * μ)) *
          (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) * q₂ t) := by
      rw [← intervalIntegral.integral_const_mul, ← mul_assoc ((m : ℂ) ^ 3 * w₁₀ / (2 * μ)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hexp : Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) =
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [g_quad1, q₂]
      calc -I * (m : ℂ) * (Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (I * (m : ℂ) ^ 2 * ((t - a : ℝ) : ℂ) / (2 * μ) *
                Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)) * w₁₀))
          = -(I ^ 2) * ((m : ℂ) ^ 3 * w₁₀ * ((t - a : ℝ) : ℂ) / (2 * μ) *
              Complex.exp (2 * I * (rho V t : ℂ)) *
              (Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
                Complex.exp (-I * μ * ((t - a : ℝ) : ℂ)))) := by ring
        _ = (m : ℂ) ^ 3 * w₁₀ / (2 * μ) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
              (Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) *
                (((t - a : ℝ) : ℂ) * Complex.exp (2 * I * (rho V t : ℂ)))) := by
            rw [Complex.I_sq, hexp]; ring
    rw [heq, norm_mul]
    have hibp := ibp_shifted_exp_bound (s := -1) (by norm_num) μ hμ_ne hx.1 hx.2
      hq₂_d hq₂'_c (sub_nonneg.mpr hab) (by have := sub_nonneg.mpr hab; positivity) hq₂_b hq₂'_b
    have hmul2 : Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
        ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) * q₂ t =
        Complex.exp (-((-1 : ℝ) : ℂ) * I * μ * ((x - a : ℝ) : ℂ)) *
          ∫ t in a..x, Complex.exp (((-1 : ℝ) : ℂ) * 2 * I * μ * ((t - a : ℝ) : ℂ)) * q₂ t := by
      simp
    have hfac : ‖(m : ℂ) ^ 3 * w₁₀ / (2 * μ)‖ ≤ (|m| ^ 3 / 2) * M₀ / ‖μ‖ := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_ofNat]
      calc |m| ^ 3 * ‖w₁₀‖ / (2 * ‖μ‖)
          ≤ |m| ^ 3 * M₀ / (2 * ‖μ‖) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhw₁ (by positivity))
              (by positivity)
        _ = (|m| ^ 3 / 2) * M₀ / ‖μ‖ := by ring
    calc ‖(m : ℂ) ^ 3 * w₁₀ / (2 * μ)‖ *
          ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
            ∫ t in a..x, Complex.exp (-2 * I * μ * ((t - a : ℝ) : ℂ)) * q₂ t‖
        ≤ ((|m| ^ 3 / 2) * M₀ / ‖μ‖) *
            (((2 * (b - a) + (1 + 2 * (b - a) * MV) * (b - a)) / (2 * ‖μ‖)) *
              Real.exp (|μ.im| * (x - a))) := by
            refine mul_le_mul hfac ?_ (norm_nonneg _) (by positivity)
            simpa [hmul2] using hibp
      _ = (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) := by
            dsimp only [C_ibp2]; ring
  have hw_cont := continuousOn_gaugeVolterraSol m hV μ hab w₁₀ w₂₀
  have hind_k₁ : ∀ f : ℝ → ℂ, Continuous f →
      IntervalIntegrable (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V t : ℂ)) * f t) volume a x := fun f hf ↦
    Continuous.intervalIntegrable (by fun_prop (disch := exact hf)) a x
  have hind_k₂ : ∀ f : ℝ → ℂ, Continuous f →
      IntervalIntegrable (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V t : ℂ)) * f t) volume a x := fun f hf ↦
    Continuous.intervalIntegrable (by fun_prop (disch := exact hf)) a x
  have hid₁ : (w₁ x - wh₁ x) - I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
        (w₂ t - wh₂ t) =
      R_rl1 +
      ((I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
          g_free2 t) - g_quad1 x) +
      I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
          g_quad2 t := by
    have hwh₁_eq : wh₁ x = w₁_free x + g_free1 x + g_quad1 x := by
      dsimp only [wh₁, gaugeAsympApprox, w₁_free, g_free1, g_quad1]
    have hwh₂_fn : ∀ t, wh₂ t = w₂_free t + g_free2 t + g_quad2 t := fun t ↦ by
      dsimp only [wh₂, gaugeAsympApprox, w₂_free, g_free2, g_quad2]; ring
    have hk₁_w₂ : (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V t : ℂ)) * (w₂ t - wh₂ t)) =
        (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * w₂ t) -
        (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * w₂_free t) -
        (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * g_free2 t) -
        (∫ t in a..x, Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * g_quad2 t) := by
      have ha : IntervalIntegrable (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * w₂ t) volume a x := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx.1]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ))).continuousOn.mul
          ((continuous_snd.comp_continuousOn hw_cont).mono (Icc_subset_Icc_right hx.2))
      have hb : IntervalIntegrable (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * w₂_free t) volume a x :=
        hind_k₁ w₂_free (by dsimp only [w₂_free]; fun_prop)
      have hc : IntervalIntegrable (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * g_free2 t) volume a x :=
        hind_k₁ g_free2 (by dsimp only [g_free2]; fun_prop)
      have hd : IntervalIntegrable (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * g_quad2 t) volume a x :=
        hind_k₁ g_quad2 (by dsimp only [g_quad2]; fun_prop)
      have hrew : (fun t ↦ Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V t : ℂ)) * (w₂ t - wh₂ t)) =
          fun t ↦ ((Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) * w₂ t -
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) * w₂_free t) -
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) * g_free2 t) -
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (-2 * I * (rho V t : ℂ)) * g_quad2 t := by
        ext t; rw [hwh₂_fn t]; ring
      rw [hrew, intervalIntegral.integral_sub ((ha.sub hb).sub hc) hd,
        intervalIntegral.integral_sub (ha.sub hb) hc, intervalIntegral.integral_sub ha hb]
    rw [hwf1, hwh₁_eq, hk₁_w₂]
    have hk₁_val : K₁_2 x = g_free1 x + R_rl1 := hK₁_split
    dsimp only [K₁_2, w₁_free] at hk₁_val ⊢
    linear_combination hk₁_val
  have hid₂ : (w₂ x - wh₂ x) + I * (m : ℂ) * ∫ t in a..x,
      Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
        (w₁ t - wh₁ t) =
      R_rl2 +
      ((-I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
          g_free1 t) - g_quad2 x) +
      -I * (m : ℂ) * ∫ t in a..x,
        Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
          g_quad1 t := by
    have hwh₂_eq : wh₂ x = w₂_free x + g_free2 x + g_quad2 x := by
      dsimp only [wh₂, gaugeAsympApprox, w₂_free, g_free2, g_quad2]; ring
    have hwh₁_fn : ∀ t, wh₁ t = w₁_free t + g_free1 t + g_quad1 t := fun t ↦ by
      dsimp only [wh₁, gaugeAsympApprox, w₁_free, g_free1, g_quad1]
    have hk₂_w₁ : (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V t : ℂ)) * (w₁ t - wh₁ t)) =
        (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * w₁ t) -
        (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * w₁_free t) -
        (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * g_free1 t) -
        (∫ t in a..x, Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * g_quad1 t) := by
      have ha : IntervalIntegrable (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * w₁ t) volume a x := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hx.1]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ))).continuousOn.mul
          ((continuous_fst.comp_continuousOn hw_cont).mono (Icc_subset_Icc_right hx.2))
      have hb : IntervalIntegrable (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * w₁_free t) volume a x :=
        hind_k₂ w₁_free (by dsimp only [w₁_free]; fun_prop)
      have hc : IntervalIntegrable (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * g_free1 t) volume a x :=
        hind_k₂ g_free1 (by dsimp only [g_free1]; fun_prop)
      have hd : IntervalIntegrable (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * g_quad1 t) volume a x :=
        hind_k₂ g_quad1 (by dsimp only [g_quad1]; fun_prop)
      have hrew : (fun t ↦ Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V t : ℂ)) * (w₁ t - wh₁ t)) =
          fun t ↦ ((Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) * w₁ t -
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) * w₁_free t) -
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) * g_free1 t) -
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) *
            Complex.exp (2 * I * (rho V t : ℂ)) * g_quad1 t := by
        ext t; rw [hwh₁_fn t]; ring
      rw [hrew, intervalIntegral.integral_sub ((ha.sub hb).sub hc) hd,
        intervalIntegral.integral_sub (ha.sub hb) hc, intervalIntegral.integral_sub ha hb]
    rw [hwf2, hwh₂_eq, hk₂_w₁]
    have hk₂_val : K₂_1 x = g_free2 x + R_rl2 := hK₂_split
    dsimp only [K₂_1, w₂_free, g_quad2] at hk₂_val ⊢
    linear_combination hk₂_val
  have hrl_comb : |m| * δ₀ ≤ ε / 2 := by
    dsimp only [δ₀, C_rl]
    have hm_le : |m| ≤ |m| + 1 := by linarith
    calc |m| * (ε / (2 * (|m| + 1)))
        ≤ (|m| + 1) * (ε / (2 * (|m| + 1))) := by gcongr
      _ = ε / 2 := by field_simp [show (|m| + 1 : ℝ) ≠ 0 by positivity]
  have hquad_comb : (|m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2) / ‖μ‖ ≤ ε / 2 := by
    have hc_le : |m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2 ≤ C_quad := by
      dsimp only [C_quad]; linarith
    have hmul : C_quad ≤ ‖μ‖ * (ε / 2) := by
      have h := (div_le_iff₀ hε).mp hμ_quad
      linarith
    rw [div_le_iff₀ hμ_pos]
    calc |m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2
        ≤ C_quad := hc_le
      _ ≤ ‖μ‖ * (ε / 2) := hmul
      _ = ε / 2 * ‖μ‖ := mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hid₁]
    calc ‖R_rl1 + ((I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_free2 t) - g_quad1 x) +
          I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_quad2 t‖
        ≤ ‖R_rl1 + ((I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_free2 t) - g_quad1 x)‖ +
          ‖I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_quad2 t‖ := norm_add_le _ _
      _ ≤ ‖R_rl1‖ + ‖(I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_free2 t) - g_quad1 x‖ +
          ‖I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (-I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V t : ℂ)) *
              g_quad2 t‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) +
            (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) +
            (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) :=
          add_le_add (add_le_add hRrl1_b hb_free1) hquad1_b
      _ = (|m| * δ₀ + (|m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2) / ‖μ‖) *
            M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          field_simp [hμ_pos.ne']
          ring
      _ ≤ (ε / 2 + ε / 2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          gcongr
      _ = ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by ring
  · rw [hid₂]
    calc ‖R_rl2 + ((-I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_free1 t) - g_quad2 x) +
          -I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_quad1 t‖
        ≤ ‖R_rl2 + ((-I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_free1 t) - g_quad2 x)‖ +
          ‖-I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_quad1 t‖ := norm_add_le _ _
      _ ≤ ‖R_rl2‖ + ‖(-I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_free1 t) - g_quad2 x‖ +
          ‖-I * (m : ℂ) * ∫ t in a..x,
            Complex.exp (I * μ * ((x - t : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V t : ℂ)) *
              g_quad1 t‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ |m| * M₀ * δ₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) +
            (|m| ^ 2 / 2 * C_ibp1) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) +
            (|m| ^ 3 / 2 * C_ibp2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖ ^ 2) :=
          add_le_add (add_le_add hRrl2_b hb_free2) hquad2_b
      _ = (|m| * δ₀ + (|m| ^ 2 / 2 * C_ibp1 + |m| ^ 3 / 2 * C_ibp2) / ‖μ‖) *
            M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          field_simp [hμ_pos.ne']
          ring
      _ ≤ (ε / 2 + ε / 2) * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
          gcongr
      _ = ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by ring

/-- Uniform $o(e^{|\mathrm{Im}\mu| (x - a)} / \mu)$ asymptotic expansion of `gaugeVolterraSol`
on $[a, b]$. -/
lemma gaugeVolterraSol_asymp (m : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ (w₁₀ w₂₀ : ℂ),
      let M₀ : ℝ := max ‖w₁₀‖ ‖w₂₀‖
      ∀ x ∈ Icc a b,
        ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).1 -
            (gaugeAsympApprox m V μ a w₁₀ w₂₀ x).1‖ ≤
          ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) ∧
        ‖(gaugeVolterraSol m V μ a w₁₀ w₂₀ x).2 -
            (gaugeAsympApprox m V μ a w₁₀ w₂₀ x).2‖ ≤
          ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
  intro ε hε
  let K : ℝ := 2 * Real.exp (|m| * (b - a))
  have hK : 0 < K := by positivity
  obtain ⟨R, hR, hres⟩ := gaugeVolterraSol_asymp_residual m hV hab (ε / K) (div_pos hε hK)
  refine ⟨R, hR, fun μ hμ w₁₀ w₂₀ x hx ↦ ?_⟩
  let M₀ : ℝ := max ‖w₁₀‖ ‖w₂₀‖
  have hμ_pos : 0 < ‖μ‖ := lt_of_lt_of_le hR hμ
  have hw_cont := continuousOn_gaugeVolterraSol m hV μ hab w₁₀ w₂₀
  have hwh_cont := continuous_gaugeAsympApprox m hV μ a w₁₀ w₂₀
  let clamp : ℝ → ℝ := fun s ↦ max a (min s b)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc a b := fun s ↦
    ⟨le_max_left a _, max_le hab (min_le_right s b)⟩
  have hclamp_eq : ∀ s ∈ Icc a b, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let y₁ : ℝ → ℂ := fun t ↦
    (gaugeVolterraSol m V μ a w₁₀ w₂₀ (clamp t)).1 - (gaugeAsympApprox m V μ a w₁₀ w₂₀ t).1
  let y₂ : ℝ → ℂ := fun t ↦
    (gaugeVolterraSol m V μ a w₁₀ w₂₀ (clamp t)).2 - (gaugeAsympApprox m V μ a w₁₀ w₂₀ t).2
  have hy₁c : Continuous y₁ :=
    ((continuous_fst.comp_continuousOn hw_cont).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem).sub
      (continuous_fst.comp hwh_cont)
  have hy₂c : Continuous y₂ :=
    ((continuous_snd.comp_continuousOn hw_cont).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem).sub
      (continuous_snd.comp hwh_cont)
  let f₁ : ℝ → ℂ := fun t ↦
    y₁ t - I * (m : ℂ) * ∫ u in a..t,
      Complex.exp (-I * μ * ((t - u : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)) * y₂ u
  let f₂ : ℝ → ℂ := fun t ↦
    y₂ t + I * (m : ℂ) * ∫ u in a..t,
      Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V u : ℂ)) * y₁ u
  have hM₀ : 0 ≤ M₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  let Cf : ℝ := (ε / K) * M₀ / ‖μ‖
  have hCf : 0 ≤ Cf := by positivity
  have hf : ∀ t ∈ Icc a b,
      ‖f₁ t‖ ≤ Cf * Real.exp (|μ.im| * (t - a)) ∧
      ‖f₂ t‖ ≤ Cf * Real.exp (|μ.im| * (t - a)) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hres μ hμ w₁₀ w₂₀ t ht
    have hy_eq₁ : y₁ t = (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).1 -
        (gaugeAsympApprox m V μ a w₁₀ w₂₀ t).1 := by
      simp only [y₁, hclamp_eq t ht]
    have hy_eq₂ : y₂ t = (gaugeVolterraSol m V μ a w₁₀ w₂₀ t).2 -
        (gaugeAsympApprox m V μ a w₁₀ w₂₀ t).2 := by
      simp only [y₂, hclamp_eq t ht]
    have hint_eq₁ : (∫ u in a..t, Complex.exp (-I * μ * ((t - u : ℝ) : ℂ)) *
        Complex.exp (-2 * I * (rho V u : ℂ)) * y₂ u) =
        ∫ u in a..t, Complex.exp (-I * μ * ((t - u : ℝ) : ℂ)) *
          Complex.exp (-2 * I * (rho V u : ℂ)) *
          ((gaugeVolterraSol m V μ a w₁₀ w₂₀ u).2 - (gaugeAsympApprox m V μ a w₁₀ w₂₀ u).2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht.1] at hu
      dsimp only [y₂]; rw [hclamp_eq u ⟨hu.1, hu.2.trans ht.2⟩]
    have hint_eq₂ : (∫ u in a..t, Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) *
        Complex.exp (2 * I * (rho V u : ℂ)) * y₁ u) =
        ∫ u in a..t, Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) *
          Complex.exp (2 * I * (rho V u : ℂ)) *
          ((gaugeVolterraSol m V μ a w₁₀ w₂₀ u).1 - (gaugeAsympApprox m V μ a w₁₀ w₂₀ u).1) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht.1] at hu
      dsimp only [y₁]; rw [hclamp_eq u ⟨hu.1, hu.2.trans ht.2⟩]
    refine ⟨?_, ?_⟩
    · dsimp only [f₁]; rw [hy_eq₁, hint_eq₁]
      exact h1.trans_eq (by dsimp only [Cf, M₀]; ring)
    · dsimp only [f₂]; rw [hy_eq₂, hint_eq₂]
      exact h2.trans_eq (by dsimp only [Cf, M₀]; ring)
  have heq : ∀ t ∈ Icc a b,
      y₁ t = f₁ t + I * (m : ℂ) * ∫ u in a..t,
        Complex.exp (-I * μ * ((t - u : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V u : ℂ)) * y₂ u ∧
      y₂ t = f₂ t - I * (m : ℂ) * ∫ u in a..t,
        Complex.exp (I * μ * ((t - u : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V u : ℂ)) * y₁ u :=
    fun t _ ↦ ⟨by dsimp only [f₁]; ring, by dsimp only [f₂]; ring⟩
  obtain ⟨hb1, hb2⟩ := forced_volterra_weighted_bound m hV μ hab hy₁c hy₂c hCf hf heq x hx
  have hKeq : 2 * Cf * Real.exp (|m| * (b - a)) * Real.exp (|μ.im| * (x - a)) =
      ε * M₀ * (Real.exp (|μ.im| * (x - a)) / ‖μ‖) := by
    dsimp only [Cf, K]
    field_simp [hμ_pos.ne']
  rw [hKeq] at hb1 hb2
  refine ⟨?_, ?_⟩
  · simpa only [y₁, hclamp_eq x hx] using hb1
  · simpa only [y₂, hclamp_eq x hx] using hb2

/-! ### Theorem 1: Uniform Asymptotic Representations (9)–(12) -/

/-- Exponential formula for `Complex.cos`. -/
lemma complex_cos_exp (z : ℂ) :
    Complex.cos z = (Complex.exp (I * z) + Complex.exp (-(I * z))) / 2 := by
  rw [Complex.cos]
  congr 2 <;> (congr 1; ring)

/-- Exponential formula for `Complex.sin`. -/
lemma complex_sin_exp (z : ℂ) :
    Complex.sin z = (Complex.exp (-(I * z)) - Complex.exp (I * z)) * I / 2 := by
  rw [Complex.sin]
  congr 3 <;> (congr 1; ring)

/-- Exponential formula for `(Real.sin r : ℂ)`. -/
lemma complex_sin_real_exp (r : ℝ) :
    (Real.sin r : ℂ) = (Complex.exp (I * (r : ℂ)) - Complex.exp (-(I * (r : ℂ)))) / (2 * I) := by
  rw [Complex.ofReal_sin, complex_sin_exp]
  field_simp [Complex.I_ne_zero]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Exponential formula for `(Real.cos r : ℂ)`. -/
lemma complex_cos_real_exp (r : ℝ) :
    (Real.cos r : ℂ) = (Complex.exp (I * (r : ℂ)) + Complex.exp (-(I * (r : ℂ)))) / 2 := by
  rw [Complex.ofReal_cos, complex_cos_exp]

/-- Algebraic back-transformation of `gaugeAsympApprox` into trigonometric form. -/
lemma backTransform_gaugeAsympApprox_eq (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (hμ : μ ≠ 0)
    (a x : ℝ) (w₁₀ w₂₀ : ℂ) :
    let α : ℂ := μ * ((x - a : ℝ) : ℂ) - (rho V x : ℂ) + (rho V a : ℂ)
    let e₁ : ℂ := Complex.exp (I * (rho V a : ℂ)) * w₁₀
    let e₂ : ℂ := Complex.exp (-I * (rho V a : ℂ)) * w₂₀
    let A : ℂ := (e₁ + e₂) / 2
    let B : ℂ := I * (e₁ - e₂) / 2
    let w := gaugeAsympApprox m V μ a w₁₀ w₂₀ x
    ((Complex.exp (I * (rho V x : ℂ)) * w.1 + Complex.exp (-I * (rho V x : ℂ)) * w.2) / 2 =
        (A * Complex.cos α - B * Complex.sin α) -
          ((m : ℂ) / μ) * B * Complex.sin (μ * ((x - a : ℝ) : ℂ) - (rho V x : ℂ) + (rho V a : ℂ)) +
          ((m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) * (A * Complex.sin α + B * Complex.cos α)) ∧
      (I * (Complex.exp (I * (rho V x : ℂ)) * w.1 - Complex.exp (-I * (rho V x : ℂ)) * w.2) / 2 =
        (A * Complex.sin α + B * Complex.cos α) -
          ((m : ℂ) / μ) * A * Complex.sin (μ * ((x - a : ℝ) : ℂ) - (rho V x : ℂ) + (rho V a : ℂ)) -
          ((m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
            (A * Complex.cos α - B * Complex.sin α)) := by
  intro α e₁ e₂ A B w
  have hcos : Complex.cos α = (Complex.exp (I * α) + Complex.exp (-(I * α))) / 2 :=
    complex_cos_exp α
  have hsin : Complex.sin α = (Complex.exp (-(I * α)) - Complex.exp (I * α)) * I / 2 :=
    complex_sin_exp α
  have he1_id : Complex.exp (I * (rho V x : ℂ)) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ =
      Complex.exp (-(I * α)) * e₁ := by
    dsimp only [α, e₁]
    rw [← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he2_id : Complex.exp (-I * (rho V x : ℂ)) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ =
      Complex.exp (I * α) * e₂ := by
    dsimp only [α, e₂]
    rw [← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he1_free : Complex.exp (-I * (rho V x : ℂ)) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
      Complex.exp (2 * I * (rho V x : ℂ)) * w₁₀ = Complex.exp (-(I * α)) * e₁ := by
    dsimp only [α, e₁]
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he2_free : Complex.exp (I * (rho V x : ℂ)) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
      Complex.exp (-2 * I * (rho V x : ℂ)) * w₂₀ = Complex.exp (I * α) * e₂ := by
    dsimp only [α, e₂]
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he1_a : Complex.exp (-I * (rho V x : ℂ)) * Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
      Complex.exp (2 * I * (rho V a : ℂ)) * w₁₀ = Complex.exp (I * α) * e₁ := by
    dsimp only [α, e₁]
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have he2_a : Complex.exp (I * (rho V x : ℂ)) * Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
      Complex.exp (-2 * I * (rho V a : ℂ)) * w₂₀ = Complex.exp (-(I * α)) * e₂ := by
    dsimp only [α, e₂]
    rw [← Complex.exp_add, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hAB : (A * Complex.cos α - B * Complex.sin α) =
      (Complex.exp (-(I * α)) * e₁ + Complex.exp (I * α) * e₂) / 2 := by
    dsimp only [A, B]; rw [hcos, hsin]
    ring_nf; simp only [Complex.I_sq]; ring
  have hAB_s : (A * Complex.sin α + B * Complex.cos α) =
      I * (Complex.exp (-(I * α)) * e₁ - Complex.exp (I * α) * e₂) / 2 := by
    dsimp only [A, B]; rw [hcos, hsin]
    ring
  have hm_sin : Complex.sin (μ * ((x - a : ℝ) : ℂ) - (rho V x : ℂ) + (rho V a : ℂ)) =
      (Complex.exp (-(I * α)) - Complex.exp (I * α)) * I / 2 := hsin
  refine ⟨?_, ?_⟩
  · dsimp only [w, gaugeAsympApprox]
    rw [hAB, hAB_s, hm_sin]
    calc (Complex.exp (I * (rho V x : ℂ)) *
            (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
              (m : ℂ) * w₂₀ / (2 * μ) *
                (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
                  Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho V a : ℂ))) +
              I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ) *
                Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀) +
          Complex.exp (-I * (rho V x : ℂ)) *
            (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ +
              (m : ℂ) * w₁₀ / (2 * μ) *
                (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
                  Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho V a : ℂ))) -
              I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ) *
                Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀)) / 2
        = (Complex.exp (-(I * α)) * e₁ + Complex.exp (I * α) * e₂) / 2 +
            ((m : ℂ) / (4 * μ)) *
              ((Complex.exp (I * α) * e₂ - Complex.exp (-(I * α)) * e₂) +
                (Complex.exp (-(I * α)) * e₁ - Complex.exp (I * α) * e₁)) +
            I * ((m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (-(I * α)) * e₁ - Complex.exp (I * α) * e₂) := by
          linear_combination (he1_id + he2_id) / 2 +
            ((m : ℂ) / (4 * μ)) * (he2_free - he2_a + he1_free - he1_a) +
            (I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (4 * μ)) * (he1_id - he2_id)
      _ = _ := by
          dsimp only [A, B]
          field_simp [hμ]
          ring_nf; simp only [Complex.I_sq]; ring
  · dsimp only [w, gaugeAsympApprox]
    rw [hAB, hAB_s, hm_sin]
    calc I * (Complex.exp (I * (rho V x : ℂ)) *
            (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀ +
              (m : ℂ) * w₂₀ / (2 * μ) *
                (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
                  Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) *
                    Complex.exp (-2 * I * (rho V a : ℂ))) +
              I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ) *
                Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * w₁₀) -
          Complex.exp (-I * (rho V x : ℂ)) *
            (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀ +
              (m : ℂ) * w₁₀ / (2 * μ) *
                (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
                  Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) *
                    Complex.exp (2 * I * (rho V a : ℂ))) -
              I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ) *
                Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * w₂₀)) / 2
        = I * (Complex.exp (-(I * α)) * e₁ - Complex.exp (I * α) * e₂) / 2 +
            I * ((m : ℂ) / (4 * μ)) *
              ((Complex.exp (I * α) * e₂ - Complex.exp (-(I * α)) * e₂) -
                (Complex.exp (-(I * α)) * e₁ - Complex.exp (I * α) * e₁)) +
            I ^ 2 * ((m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (4 * μ)) *
              (Complex.exp (-(I * α)) * e₁ + Complex.exp (I * α) * e₂) := by
          linear_combination (I / 2) * (he1_id - he2_id) +
            (I * (m : ℂ) / (4 * μ)) * (he2_free - he2_a - he1_free + he1_a) +
            (I ^ 2 * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (4 * μ)) * (he1_id + he2_id)
      _ = _ := by
          dsimp only [A, B]
          field_simp [hμ]
          ring_nf; simp only [Complex.I_sq]; ring


/-- Lipschitz bound for `gaugeAsympApprox` with respect to initial data. -/
lemma norm_gaugeAsympApprox_sub (m : ℝ) (V : ℝ → ℝ) (μ : ℂ) (hμ : μ ≠ 0)
    (a x b : ℝ) (hax : a ≤ x) (hxb : x ≤ b) (u₁ u₂ v₁ v₂ : ℂ) :
    let δ : ℝ := max ‖u₁ - v₁‖ ‖u₂ - v₂‖
    let C_lin : ℝ := 1 + |m| / ‖μ‖ + |m| ^ 2 * (b - a) / (2 * ‖μ‖)
    ‖(gaugeAsympApprox m V μ a u₁ u₂ x).1 - (gaugeAsympApprox m V μ a v₁ v₂ x).1‖ ≤
        C_lin * δ * Real.exp (|μ.im| * (x - a)) ∧
      ‖(gaugeAsympApprox m V μ a u₁ u₂ x).2 - (gaugeAsympApprox m V μ a v₁ v₂ x).2‖ ≤
        C_lin * δ * Real.exp (|μ.im| * (x - a)) := by
  intro δ C_lin
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hax
  have hxab : x - a ≤ b - a := sub_le_sub_right hxb a
  have hba : 0 ≤ b - a := hxa.trans hxab
  have hδ₁ : ‖u₁ - v₁‖ ≤ δ := le_max_left _ _
  have hδ₂ : ‖u₂ - v₂‖ ≤ δ := le_max_right _ _
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hδ₁
  have hexp1 : ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ))‖ ≤ Real.exp (|μ.im| * (x - a)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-I * μ * ((x - a : ℝ) : ℂ)).re = μ.im * (x - a) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hxa
  have hexp2 : ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ))‖ ≤ Real.exp (|μ.im| * (x - a)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (I * μ * ((x - a : ℝ) : ℂ)).re = -μ.im * (x - a) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) hxa
  have hr1 : ∀ r : ℝ, ‖Complex.exp (-2 * I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [Complex.norm_exp]; simp
  have hr2 : ∀ r : ℝ, ‖Complex.exp (2 * I * (r : ℂ))‖ = 1 := fun r ↦ by
    rw [Complex.norm_exp]; simp
  have hd1 : (gaugeAsympApprox m V μ a u₁ u₂ x).1 - (gaugeAsympApprox m V μ a v₁ v₂ x).1 =
      Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * (u₁ - v₁) +
      ((m : ℂ) * (u₂ - v₂) / (2 * μ)) *
        (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ))) +
      (I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * (u₁ - v₁) := by
    dsimp only [gaugeAsympApprox]; ring
  have hd2 : (gaugeAsympApprox m V μ a u₁ u₂ x).2 - (gaugeAsympApprox m V μ a v₁ v₂ x).2 =
      Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * (u₂ - v₂) +
      ((m : ℂ) * (u₁ - v₁) / (2 * μ)) *
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ))) -
      (I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * (u₂ - v₂) := by
    dsimp only [gaugeAsympApprox]; ring
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  refine ⟨?_, ?_⟩
  · rw [hd1]
    have h1 : ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * (u₁ - v₁)‖ ≤
        δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul]
      calc _ ≤ Real.exp (|μ.im| * (x - a)) * δ :=
            mul_le_mul hexp1 hδ₁ (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    have h2 : ‖((m : ℂ) * (u₂ - v₂) / (2 * μ)) *
        (Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ)))‖ ≤
        (|m| / ‖μ‖) * δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_ofNat]
      have hf : |m| * ‖u₂ - v₂‖ / (2 * ‖μ‖) ≤ |m| * δ / (2 * ‖μ‖) := by gcongr
      have he : ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ)) -
          Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ))‖ ≤
          2 * Real.exp (|μ.im| * (x - a)) := by
        calc _ ≤ ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V x : ℂ))‖ +
              ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (-2 * I * (rho V a : ℂ))‖ :=
                norm_sub_le _ _
          _ ≤ Real.exp (|μ.im| * (x - a)) + Real.exp (|μ.im| * (x - a)) := by
                rw [norm_mul, hr1, mul_one, norm_mul, hr1, mul_one]; exact add_le_add hexp2 hexp1
          _ = 2 * Real.exp (|μ.im| * (x - a)) := by ring
      calc _ ≤ (|m| * δ / (2 * ‖μ‖)) * (2 * Real.exp (|μ.im| * (x - a))) :=
            mul_le_mul hf he (norm_nonneg _) (by positivity)
        _ = (|m| / ‖μ‖) * δ * Real.exp (|μ.im| * (x - a)) := by
            field_simp [hμ_pos.ne']
    have h3 : ‖(I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * (u₁ - v₁)‖ ≤
        (|m| ^ 2 * (b - a) / (2 * ‖μ‖)) * δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hxa, norm_mul, Complex.norm_ofNat]
      have hf : |m| ^ 2 * (x - a) / (2 * ‖μ‖) ≤ |m| ^ 2 * (b - a) / (2 * ‖μ‖) := by gcongr
      calc _ ≤ (|m| ^ 2 * (b - a) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) * δ := by gcongr
        _ = _ := by ring
    exact (norm_add_le _ _).trans
      ((add_le_add_left (norm_add_le _ _) _).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp only [C_lin]; ring)))
  · rw [hd2]
    have h1 : ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * (u₂ - v₂)‖ ≤
        δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul]
      calc _ ≤ Real.exp (|μ.im| * (x - a)) * δ :=
            mul_le_mul hexp2 hδ₂ (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    have h2 : ‖((m : ℂ) * (u₁ - v₁) / (2 * μ)) *
        (Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ)))‖ ≤
        (|m| / ‖μ‖) * δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_ofNat]
      have hf : |m| * ‖u₁ - v₁‖ / (2 * ‖μ‖) ≤ |m| * δ / (2 * ‖μ‖) := by gcongr
      have he : ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ)) -
          Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ))‖ ≤
          2 * Real.exp (|μ.im| * (x - a)) := by
        calc _ ≤ ‖Complex.exp (-I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V x : ℂ))‖ +
              ‖Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * Complex.exp (2 * I * (rho V a : ℂ))‖ :=
                norm_sub_le _ _
          _ ≤ Real.exp (|μ.im| * (x - a)) + Real.exp (|μ.im| * (x - a)) := by
                rw [norm_mul, hr2, mul_one, norm_mul, hr2, mul_one]; exact add_le_add hexp1 hexp2
          _ = 2 * Real.exp (|μ.im| * (x - a)) := by ring
      calc _ ≤ (|m| * δ / (2 * ‖μ‖)) * (2 * Real.exp (|μ.im| * (x - a))) :=
            mul_le_mul hf he (norm_nonneg _) (by positivity)
        _ = (|m| / ‖μ‖) * δ * Real.exp (|μ.im| * (x - a)) := by
            field_simp [hμ_pos.ne']
    have h3 : ‖(I * (m : ℂ) ^ 2 * ((x - a : ℝ) : ℂ) / (2 * μ)) *
        Complex.exp (I * μ * ((x - a : ℝ) : ℂ)) * (u₂ - v₂)‖ ≤
        (|m| ^ 2 * (b - a) / (2 * ‖μ‖)) * δ * Real.exp (|μ.im| * (x - a)) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hxa, norm_mul, Complex.norm_ofNat]
      have hf : |m| ^ 2 * (x - a) / (2 * ‖μ‖) ≤ |m| ^ 2 * (b - a) / (2 * ‖μ‖) := by gcongr
      calc _ ≤ (|m| ^ 2 * (b - a) / (2 * ‖μ‖)) * Real.exp (|μ.im| * (x - a)) * δ := by gcongr
        _ = _ := by ring
    exact (norm_sub_le _ _).trans
      ((add_le_add_left (norm_add_le _ _) _).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp only [C_lin]; ring)))


end Papers.arxiv_2503_01403
