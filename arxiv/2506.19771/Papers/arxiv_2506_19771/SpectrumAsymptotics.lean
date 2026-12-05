/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.ContourAsymptotics
public import Papers.arxiv_2506_19771.PhaseDiagram
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Asymptotic Soliton, Bound-State, and Mid-Gap Spectrum from Bethe Integrals

This module instantiates the general strip-contour asymptotics from `ContourAsymptotics` on the
Fredholm Bethe root densities from `ThermodynamicDensities` to prove the renormalized soliton
dispersion and short boundary-string bound-state energies of `arXiv:2506.19771v1` (Sections 3–5),
together with formal disproofs of literal integral expressions in `PRB.tex`:

* `solitonHoleEnergy`, `abs_solitonHoleEnergy_sub_le`, `tendsto_solitonHoleEnergy_rg`,
  `tendsto_solitonHoleEnergy_rel`: soliton dispersion `E_θ = m cosh(γ θ)` (Eqs. (\ref{enholeeq}),
  (\ref{etheta})), and `solitonHoleBackflowEnergy_ne_solitonDispersion` for the unshifted real-space
  integral at `PRB.tex:774`.
* `enbseqIntegrand`, `not_integrable_enbseqIntegrand`: disproof that Eq. (\ref{enbseq})
  (`PRB.tex:912`) fails Lebesgue integrability on `ℝ` due to exponential growth `~ e^{(u - φ_b)|ω|}`
  when formal `δ(α ± i(u - φ_b))` transforms are substituted into the cutoff-cosh integral.
* `boundStateAsymptoticEnergy`, `abs_boundStateAsymptoticEnergy_sub_le`,
  `tendsto_boundStateAsymptoticEnergy_rg`, `boundStateAsymptoticEnergy_A2_signs`: bound-state
  energy `E_{φ_b} = -m sin(γ φ_b)` from the convergent real-space pairing at `PRB.tex:904`
  (Eq. (\ref{ebs})) and `A₂` sign relations (Eqs. (1085), (1143)).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2506_19771

/-! ### 1. Complex Hyperbolic Growth Bounds and RG Mass Inversion -/

private lemma abs_sinh_add_cosh (x : ℝ) : |Real.sinh x| + Real.cosh x = Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx), abs_of_nonneg hx, Real.sinh_eq, Real.cosh_eq]
    ring
  · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), abs_of_nonpos hx, Real.sinh_eq, Real.cosh_eq]
    ring

private lemma norm_csinh_le (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
  have hz : Complex.sinh z =
      (Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
        (Real.cosh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hz]
  calc ‖(Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ) +
          (Real.cosh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I)‖
      ≤ ‖(Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ)‖ +
          ‖(Real.cosh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = |Real.sinh z.re| * |Real.cos z.im| + Real.cosh z.re * |Real.sin z.im| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos z.re)]
    _ ≤ |Real.sinh z.re| * 1 + Real.cosh z.re * 1 := by
          gcongr
          · exact Real.abs_cos_le_one z.im
          · exact Real.abs_sin_le_one z.im
    _ = Real.exp |z.re| := by rw [mul_one, mul_one, abs_sinh_add_cosh]

private lemma norm_ccosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  have hz : Complex.cosh z =
      (Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ) +
        (Real.sinh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hz]
  calc ‖(Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ) +
          (Real.sinh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I)‖
      ≤ ‖(Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ)‖ +
          ‖(Real.sinh z.re : ℂ) * ((Real.sin z.im : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = Real.cosh z.re * |Real.cos z.im| + |Real.sinh z.re| * |Real.sin z.im| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos z.re)]
    _ ≤ Real.cosh z.re * 1 + |Real.sinh z.re| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one z.im
          · exact Real.abs_sin_le_one z.im
    _ = Real.exp |z.re| := by rw [mul_one, mul_one, add_comm, abs_sinh_add_cosh]

private lemma norm_ccos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hz : Complex.cos z =
      (Real.cos z.re : ℂ) * (Real.cosh z.im : ℂ) -
        (Real.sin z.re : ℂ) * ((Real.sinh z.im : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [hz]
  calc ‖(Real.cos z.re : ℂ) * (Real.cosh z.im : ℂ) -
          (Real.sin z.re : ℂ) * ((Real.sinh z.im : ℂ) * Complex.I)‖
      ≤ ‖(Real.cos z.re : ℂ) * (Real.cosh z.im : ℂ)‖ +
          ‖(Real.sin z.re : ℂ) * ((Real.sinh z.im : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ = |Real.cos z.re| * Real.cosh z.im + |Real.sin z.re| * |Real.sinh z.im| := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos z.im)]
    _ ≤ 1 * Real.cosh z.im + 1 * |Real.sinh z.im| := by
          gcongr
          · exact Real.abs_cos_le_one z.re
          · exact Real.abs_sin_le_one z.re
    _ = Real.exp |z.im| := by rw [one_mul, one_mul, add_comm, abs_sinh_add_cosh]

private lemma scalingGamma_trig_props {u : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) :
    let γ : ℝ := scalingGamma u
    1 < γ ∧ γ < 3 / 2 ∧ Real.cos (Real.pi * γ) < 0 ∧ Real.sin (Real.pi * γ) < 0 ∧
      0 < Real.tan (Real.pi * γ) ∧ γ * u = Real.pi / 2 := by
  intro γ
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hγ := scalingGamma_mem_Ioo hu1 hu2
  have hsin : Real.sin (Real.pi * γ) < 0 := by
    have harg : Real.pi * γ - Real.pi ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by nlinarith [hγ.1, Real.pi_pos], by nlinarith [hγ.2, Real.pi_pos]⟩
    have hpos := Real.sin_pos_of_pos_of_lt_pi harg.1 (by linarith [harg.2, Real.pi_pos])
    rw [Real.sin_sub_pi] at hpos
    linarith
  have hcos : Real.cos (Real.pi * γ) < 0 := by
    have harg : Real.pi * γ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by nlinarith [hγ.1, Real.pi_pos], by nlinarith [hγ.2, Real.pi_pos]⟩
    have hpos := Real.cos_pos_of_mem_Ioo harg
    rw [Real.cos_sub_pi] at hpos
    linarith
  have htan : 0 < Real.tan (Real.pi * γ) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos_of_neg_of_neg hsin hcos
  have hγu : γ * u = Real.pi / 2 := by
    dsimp [γ]
    rw [scalingGamma_def]
    field_simp [hu0.ne']
  exact ⟨hγ.1, hγ.2, hcos, hsin, htan, hγu⟩

private lemma sinh_pi_add_sinh_sub_eq_prod (u ω : ℝ) :
    Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω) =
      2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) := by
  rw [show Real.pi * ω = (Real.pi - u) * ω + u * ω by ring,
    show (Real.pi - 2 * u) * ω = (Real.pi - u) * ω - u * ω by ring,
    Real.sinh_add, Real.sinh_sub]
  ring

private lemma cutoffCosh_mul_integrable {Λ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x : ℝ ↦ cutoffCosh Λ x * f x) := by
  have hfn : (fun x : ℝ ↦ cutoffCosh Λ x * f x) =
      Set.indicator (Set.Icc (-Λ) Λ) (fun x : ℝ ↦ Real.cosh x * f x) := by
    ext x
    by_cases hx : x ∈ Set.Icc (-Λ) Λ <;> simp [cutoffCosh_def, hx]
  rw [hfn]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    ((Real.continuous_cosh.mul hf).continuousOn.integrableOn_Icc)

/-- Bare Thirring mass `m₀(m, u, Λ)` inverting `solitonMass m₀ u Λ = m` for `m₀ > 0`
in the regularized repulsive regime `π / 3 < u < π / 2`. -/
@[expose] def bareMassOfSolitonMass (m u Λ : ℝ) : ℝ :=
  if u = Real.pi / 2 then m
  else m * (Real.pi * (scalingGamma u - 1)) /
    (scalingGamma u * Real.tan (Real.pi * scalingGamma u)) *
    Real.exp (Λ * (scalingGamma u - 1))

/-- Unfolding lemma for `bareMassOfSolitonMass`. -/
theorem bareMassOfSolitonMass_def (m u Λ : ℝ) :
    bareMassOfSolitonMass m u Λ =
      if u = Real.pi / 2 then m
      else m * (Real.pi * (scalingGamma u - 1)) /
        (scalingGamma u * Real.tan (Real.pi * scalingGamma u)) *
        Real.exp (Λ * (scalingGamma u - 1)) := rfl

/-- Positivity of `bareMassOfSolitonMass` for `m > 0` and `π / 3 < u < π / 2`. -/
theorem bareMassOfSolitonMass_pos {m u Λ : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) :
    0 < bareMassOfSolitonMass m u Λ := by
  obtain ⟨hγ1, _, _, _, htan, _⟩ := scalingGamma_trig_props hu1 hu2
  rw [bareMassOfSolitonMass_def, ite_eq_right_iff.mpr fun h ↦ (hu2.ne h).elim]
  have h1 : 0 < Real.pi * (scalingGamma u - 1) := mul_pos Real.pi_pos (sub_pos.mpr hγ1)
  have h2 : 0 < scalingGamma u * Real.tan (Real.pi * scalingGamma u) :=
    mul_pos (lt_trans zero_lt_one hγ1) htan
  positivity

/-- Exact inversion: `solitonMass (bareMassOfSolitonMass m u Λ) u Λ = m`. -/
@[simp] theorem solitonMass_bareMassOfSolitonMass {m u Λ : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) :
    solitonMass (bareMassOfSolitonMass m u Λ) u Λ = m := by
  obtain ⟨hγ1, _, _, _, htan, _⟩ := scalingGamma_trig_props hu1 hu2
  have hm0_pos := bareMassOfSolitonMass_pos (Λ := Λ) hm hu1 hu2
  rw [solitonMass_of_ne hu2.ne, abs_of_pos hm0_pos, bareMassOfSolitonMass_def,
    ite_eq_right_iff.mpr fun h ↦ (hu2.ne h).elim]
  have hγ_ne : scalingGamma u ≠ 0 := (lt_trans zero_lt_one hγ1).ne'
  have hγm1_ne : scalingGamma u - 1 ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hexp : Real.exp (Λ * (scalingGamma u - 1)) * Real.exp (Λ * (1 - scalingGamma u)) = 1 := by
    rw [← Real.exp_add, show Λ * (scalingGamma u - 1) + Λ * (1 - scalingGamma u) = 0 by ring,
      Real.exp_zero]
  calc (m * (Real.pi * (scalingGamma u - 1)) /
          (scalingGamma u * Real.tan (Real.pi * scalingGamma u)) *
          Real.exp (Λ * (scalingGamma u - 1)) * scalingGamma u /
          (Real.pi * (scalingGamma u - 1))) *
        Real.tan (Real.pi * scalingGamma u) * Real.exp (Λ * (1 - scalingGamma u))
      = m * ((Real.pi * (scalingGamma u - 1)) / (Real.pi * (scalingGamma u - 1))) *
          ((scalingGamma u * Real.tan (Real.pi * scalingGamma u)) /
            (scalingGamma u * Real.tan (Real.pi * scalingGamma u))) *
          (Real.exp (Λ * (scalingGamma u - 1)) * Real.exp (Λ * (1 - scalingGamma u))) := by ring
    _ = m * 1 * 1 * 1 := by
          rw [div_self (mul_ne_zero Real.pi_ne_zero hγm1_ne),
            div_self (mul_ne_zero hγ_ne htan.ne'), hexp]
    _ = m := by ring

private lemma tendsto_bareMass_error {m u K : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    Tendsto (fun Λ : ℝ ↦
      K * bareMassOfSolitonMass m u Λ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) atTop (𝓝 0) := by
  intro γ η
  obtain ⟨_, hγ2, _, _, _, _⟩ := scalingGamma_trig_props hu1 hu2
  let C : ℝ := K * (m * (Real.pi * (γ - 1)) / (γ * Real.tan (Real.pi * γ)))
  have h_eq : (fun Λ : ℝ ↦
      K * bareMassOfSolitonMass m u Λ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) =
      fun Λ : ℝ ↦ C * (Real.exp (Λ * (γ - 2)) + Real.exp (Λ * (γ - η))) := by
    ext Λ
    rw [bareMassOfSolitonMass_def, ite_eq_right_iff.mpr fun h ↦ (hu2.ne h).elim]
    dsimp only [C, γ]
    have he1 : Real.exp (Λ * (scalingGamma u - 1)) * Real.exp (-Λ) =
        Real.exp (Λ * (scalingGamma u - 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (Λ * (scalingGamma u - 1)) * Real.exp (Λ * (1 - η)) =
        Real.exp (Λ * (scalingGamma u - η)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination C * (he1 + he2)
  rw [h_eq]
  have ht1 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (γ - 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id)
  have ht2 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (γ - η))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg (by dsimp [η]; linarith) tendsto_id)
  simpa using tendsto_const_nhds.mul (ht1.add ht2)

private lemma tendsto_of_bareMass_error (m u : ℝ)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {g : ℝ → ℝ} {target K Λ₀ : ℝ}
    (hbd : ∀ Λ : ℝ, Λ₀ ≤ Λ →
      |g Λ - target| ≤ K * bareMassOfSolitonMass m u Λ *
        (Real.exp (-Λ) + Real.exp (Λ * (1 - (scalingGamma u + 3 / 2) / 2)))) :
    Tendsto g atTop (𝓝 target) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_bareMass_error (m := m) (K := K) hu1 hu2)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ
  rw [Real.norm_eq_abs]
  exact hbd Λ hΛ

private lemma tendsto_of_fixedBare_rel_error {m₀ u : ℝ} (hm₀ : m₀ ≠ 0)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {g : ℝ → ℝ} {target K Λ₀ : ℝ}
    (hbd : ∀ Λ : ℝ, Λ₀ ≤ Λ →
      |g Λ - solitonMass m₀ u Λ * target| ≤ K * |m₀| *
        (Real.exp (-Λ) + Real.exp (Λ * (1 - (scalingGamma u + 3 / 2) / 2)))) :
    Tendsto (fun Λ : ℝ ↦ g Λ / solitonMass m₀ u Λ) atTop (𝓝 target) := by
  obtain ⟨hγ1, hγ2, _, _, htan, _⟩ := scalingGamma_trig_props hu1 hu2
  let γ : ℝ := scalingGamma u
  let η : ℝ := (γ + 3 / 2) / 2
  let c_m : ℝ := (|m₀| * γ / (Real.pi * (γ - 1))) * Real.tan (Real.pi * γ)
  have hc_m : 0 < c_m := by
    dsimp [c_m]
    have h1 : 0 < |m₀| := abs_pos.mpr hm₀
    have h2 : 0 < Real.pi * (γ - 1) := mul_pos Real.pi_pos (sub_pos.mpr hγ1)
    positivity
  have hm_eq : ∀ Λ : ℝ, solitonMass m₀ u Λ = c_m * Real.exp (Λ * (1 - γ)) := fun Λ ↦ by
    rw [solitonMass_of_ne hu2.ne]
  have herr_tend : Tendsto (fun Λ : ℝ ↦
      (K * |m₀| / c_m) * (Real.exp (Λ * (γ - 2)) + Real.exp (Λ * (γ - η)))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (γ - 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id)
    have ht2 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (γ - η))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.atTop_mul_const_of_neg (by dsimp [η]; linarith) tendsto_id)
    simpa using tendsto_const_nhds.mul (ht1.add ht2)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ
  have hm_pos : 0 < solitonMass m₀ u Λ := solitonMass_pos hm₀ hu1 hu2
  rw [Real.norm_eq_abs, show g Λ / solitonMass m₀ u Λ - target =
      (g Λ - solitonMass m₀ u Λ * target) / solitonMass m₀ u Λ by
    field_simp [hm_pos.ne'], abs_div, abs_of_pos hm_pos]
  calc |g Λ - solitonMass m₀ u Λ * target| / solitonMass m₀ u Λ
      ≤ (K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) / solitonMass m₀ u Λ :=
        div_le_div_of_nonneg_right (hbd Λ hΛ) hm_pos.le
    _ = (K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) /
          (c_m * Real.exp (Λ * (1 - γ))) := by rw [hm_eq Λ]
    _ = (K * |m₀| / c_m) * (Real.exp (Λ * (γ - 2)) + Real.exp (Λ * (γ - η))) := by
        have he1 : Real.exp (-Λ) / Real.exp (Λ * (1 - γ)) = Real.exp (Λ * (γ - 2)) := by
          rw [← Real.exp_sub]; congr 1; ring
        have he2 : Real.exp (Λ * (1 - η)) / Real.exp (Λ * (1 - γ)) =
            Real.exp (Λ * (γ - η)) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [mul_div_mul_comm (K * |m₀|), add_div, he1, he2]

/-! ### 2. Soliton Dispersion `E_θ = m cosh(γ θ)` (Eqs. (\ref{enholeeq}), (\ref{etheta})) -/

/-- Literal real-space backflow energy `-|m₀| L ∫_{-Λ}^Λ cosh α Δρ_θ(α) dα` (`PRB.tex:774`),
which omits the bare hole energy `+|m₀| cosh θ` included in Eq. (\ref{enholeeq}) (`PRB.tex:778`). -/
@[expose] def solitonHoleBackflowEnergy (m₀ u L θ Λ : ℝ) : ℝ :=
  -|m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoHoleSmooth u L θ α

/-- Unfolding lemma for `solitonHoleBackflowEnergy`. -/
theorem solitonHoleBackflowEnergy_def (m₀ u L θ Λ : ℝ) :
    solitonHoleBackflowEnergy m₀ u L θ Λ =
      -|m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoHoleSmooth u L θ α := rfl

/-- Total soliton excitation energy `|m₀| cutoffCosh Λ θ - |m₀| L ∫_{-Λ}^Λ cosh α Δρ_θ(α) dα`
corresponding to Eq. (\ref{enholeeq}) (`PRB.tex:778`). -/
@[expose] def solitonHoleEnergy (m₀ u L θ Λ : ℝ) : ℝ :=
  |m₀| * cutoffCosh Λ θ - |m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoHoleSmooth u L θ α

/-- Unfolding lemma for `solitonHoleEnergy`. -/
theorem solitonHoleEnergy_def (m₀ u L θ Λ : ℝ) :
    solitonHoleEnergy m₀ u L θ Λ =
      |m₀| * cutoffCosh Λ θ - |m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoHoleSmooth u L θ α :=
  rfl

/-- `solitonHoleEnergy` equals `|m₀| cutoffCosh Λ θ + solitonHoleBackflowEnergy m₀ u L θ Λ`. -/
theorem solitonHoleEnergy_eq_add_backflow (m₀ u L θ Λ : ℝ) :
    solitonHoleEnergy m₀ u L θ Λ =
      |m₀| * cutoffCosh Λ θ + solitonHoleBackflowEnergy m₀ u L θ Λ := by
  rw [solitonHoleEnergy_def, solitonHoleBackflowEnergy_def]; ring

private lemma deltaRhoHoleSmooth_continuous {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (L θ : ℝ) : Continuous (deltaRhoHoleSmooth u L θ) := by
  rw [deltaRhoHoleSmooth_def]
  refine continuous_fredholmSolve hu0 hupi ?_ (integrable_holeSmoothSource hu0 hupi L θ)
  have hcos := Fourier.cos_lt_one_of_mem_Ioo (y := 2 * u) (by linarith) (by linarith)
  have hK := Fourier.continuous_hyperbolicPoissonKernel hcos
  exact continuous_const.mul
    ((hK.comp (continuous_id.sub continuous_const)).add
      (hK.comp (continuous_id.add continuous_const)))

private lemma deltaRhoHoleSmooth_strip_bound {u L : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hL : L ≠ 0) (θ : ℝ) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      |(∫ x : ℝ, cutoffCosh Λ x * deltaRhoHoleSmooth u L θ x) -
        ((1 / L) * Real.cosh θ - (1 / L) * (γ / (Real.pi * (γ - 1))) *
          Real.tan (Real.pi * γ) * Real.cosh (γ * θ) * Real.exp (Λ * (1 - γ)))| ≤
        K₀ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  obtain ⟨hγ1, _, hcos_neg, hsin_neg, _, hγu⟩ := scalingGamma_trig_props hu1 hu2
  let N : ℂ → ℂ := fun z ↦
    (1 / (L : ℂ)) * Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z) * Complex.cos ((θ : ℂ) * z)
  have hcos_an : ∀ w : ℂ, AnalyticAt ℂ Complex.cos w := fun w ↦ by
    have h : AnalyticAt ℂ (fun x : ℂ ↦ Complex.cosh (x * Complex.I)) w :=
      AnalyticAt.comp (g := Complex.cosh) (f := fun x : ℂ ↦ x * Complex.I)
        Complex.analyticAt_cosh (analyticAt_id.mul analyticAt_const)
    simpa only [Complex.cosh_mul_I] using h
  have hN_an : ∀ z : ℂ, AnalyticAt ℂ N z := fun z ↦
    ((analyticAt_const.mul (Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id))).mul
      ((hcos_an ((θ : ℂ) * z)).comp (analyticAt_const.mul analyticAt_id)))
  have hN_odd : ∀ z : ℂ, N (-z) = -N z := fun z ↦ by
    simp only [N, mul_neg, Complex.sinh_neg, Complex.cos_neg]; ring
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hN_bd : ∀ x y : ℝ, 0 ≤ y → y ≤ η →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ((1 / |L|) * Real.exp (|θ| * η)) * Real.exp ((Real.pi - 2 * u) * |x|) := by
    intro x y hy0 hyη
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have h1 : ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ ≤
        Real.exp ((Real.pi - 2 * u) * |x|) := by
      have hle := norm_csinh_le (((Real.pi - 2 * u : ℝ) : ℂ) * z)
      have hre : (((Real.pi - 2 * u : ℝ) : ℂ) * z).re = (Real.pi - 2 * u) * x := by simp [z]
      rwa [hre, abs_mul, abs_of_pos (by linarith : 0 < Real.pi - 2 * u)] at hle
    have h2 : ‖Complex.cos ((θ : ℂ) * z)‖ ≤ Real.exp (|θ| * η) := by
      have hle := norm_ccos_le ((θ : ℂ) * z)
      have him : ((θ : ℂ) * z).im = θ * y := by simp [z]
      rw [him, abs_mul, abs_of_nonneg hy0] at hle
      exact hle.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyη (abs_nonneg _)))
    change ‖(1 / (L : ℂ)) * Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z) *
        Complex.cos ((θ : ℂ) * z)‖ ≤ _
    rw [norm_mul, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← one_div]
    calc (1 / |L|) * ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ *
          ‖Complex.cos ((θ : ℂ) * z)‖
        ≤ (1 / |L|) * Real.exp ((Real.pi - 2 * u) * |x|) * Real.exp (|θ| * η) := by
          gcongr
      _ = ((1 / |L|) * Real.exp (|θ| * η)) * Real.exp ((Real.pi - 2 * u) * |x|) := by ring
  have hft : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (deltaRhoHoleSmooth u L θ x : ℂ) =
        N (ω : ℂ) / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) *
          Complex.cosh ((u : ℂ) * (ω : ℂ))) := by
    intro ω hω
    have h0 := deltaRhoHole_fourier_of_ne (L := L) (θ := θ) hu0 hupi hω
    have hcos : Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)) +
        Complex.exp (-Complex.I * (θ : ℂ) * (ω : ℂ)) = ((2 * Real.cos (θ * ω) : ℝ) : ℂ) := by
      rw [show Complex.I * (θ : ℂ) * (ω : ℂ) = ((θ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -Complex.I * (θ : ℂ) * (ω : ℂ) = -((θ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← Complex.two_cos]
      push_cast; rfl
    rw [hcos] at h0
    have hint : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
          (deltaRhoHoleSmooth u L θ x : ℂ) =
        (((1 / L) * Real.cos (θ * ω) -
          (1 / (2 * L)) * (Real.sinh (Real.pi * ω) * Real.cos (θ * ω)) /
            (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) : ℝ) : ℂ) := by
      have h0' : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
            (deltaRhoHoleSmooth u L θ x : ℂ) =
          ↑(-(1 / (2 * L)) * (Real.sinh (Real.pi * ω) * Real.cos (θ * ω)) /
              (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) +
            1 / (2 * (L : ℂ)) * ↑(2 * Real.cos (θ * ω)) := by
        linear_combination h0
      rw [h0']
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hint]
    have hsinh_eq : Real.sinh (Real.pi * ω) =
        2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) - Real.sinh ((Real.pi -
          2 * u) * ω) := by
      linarith [sinh_pi_add_sinh_sub_eq_prod u ω]
    have hSu : Real.sinh ((Real.pi - u) * ω) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hupi.ne') hω)
    have hCu : Real.cosh (u * ω) ≠ 0 := (Real.cosh_pos _).ne'
    have hreal : (1 / L) * Real.cos (θ * ω) -
          (1 / (2 * L)) * (Real.sinh (Real.pi * ω) * Real.cos (θ * ω)) /
            (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) =
        ((1 / L) * Real.sinh ((Real.pi - 2 * u) * ω) * Real.cos (θ * ω)) /
          (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) := by
      rw [hsinh_eq]
      field_simp [hL, hSu, hCu]
      ring
    rw [hreal]
    dsimp only [N]
    push_cast
    rfl
  let r₀ : ℝ := (1 / L) * Real.cosh θ
  let r₁ : ℝ := -(1 / L) * (γ / (Real.pi * (γ - 1))) * Real.tan (Real.pi * γ) * Real.cosh (γ * θ)
  have hr₀ : -(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) =
      (r₀ : ℂ) := by
    have hN1 : N Complex.I =
        (1 / (L : ℂ)) * (Complex.I * (Real.sin (Real.pi - 2 * u) : ℂ)) * (Real.cosh θ : ℂ) := by
      dsimp only [N]
      rw [Complex.sinh_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh]
      push_cast; ring
    have hsin2u : Real.sin (Real.pi - 2 * u) = 2 * Real.sin u * Real.cos u := by
      rw [Real.sin_pi_sub, Real.sin_two_mul]
    rw [hN1, hsin2u]
    have hsin_ne : Complex.sin (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu0 hupi).ne'
    have hcos_ne : Complex.cos (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩).ne'
    dsimp only [r₀]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL, hsin_ne, hcos_ne]
    ring_nf; simp [Complex.I_sq]
  have hr₁ : -(((γ : ℂ) * Complex.I) /
        ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
        N ((γ : ℂ) * Complex.I) = (r₁ : ℂ) := by
    have hN2 : N ((γ : ℂ) * Complex.I) =
        (1 / (L : ℂ)) * (-Complex.I * (Real.sin (Real.pi * γ) : ℂ)) *
          (Real.cosh (γ * θ) : ℂ) := by
      have harg : (Real.pi - 2 * u) * γ = Real.pi * γ - Real.pi := by
        linear_combination -2 * hγu
      dsimp only [N]
      rw [← mul_assoc, ← Complex.ofReal_mul, harg, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        Real.sin_sub_pi, show (θ : ℂ) * ((γ : ℂ) * Complex.I) =
          ((γ * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.cos_mul_I, ← Complex.ofReal_cosh]
      push_cast; ring
    rw [hN2]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hγm1_ne : (γ : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ1.ne')
    have hcos_ne : (Real.cos (Real.pi * γ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hcos_neg.ne
    dsimp only [r₁]
    rw [Real.tan_eq_sin_div_cos]
    push_cast
    field_simp [hpi_ne, hL_ne, hγm1_ne, hcos_ne]
    ring_nf; simp [Complex.I_sq]
  obtain ⟨K₀, hK₀, hbd⟩ := stripContour_cutoffCosh_bound_real hu1 hu2 hN_an hN_odd
    (by positivity) (by positivity : 0 < 2 * u) hN_bd
    (deltaRhoHoleSmooth_continuous hu0 hupi L θ) (deltaRhoHoleSmooth_integrable hu0 hupi L θ)
    hft hr₀ hr₁
  refine ⟨K₀, hK₀, fun Λ hΛ ↦ ?_⟩
  have h1 := hbd Λ hΛ
  dsimp only [r₀, r₁] at h1
  convert h1 using 2
  ring

/-- Quantitative strip-contour error bound for `solitonHoleEnergy` (`PRB.tex:778`–`783`,
Eqs. (\ref{enholeeq}), (\ref{etheta})): for `π / 3 < u < π / 2`, `L ≠ 0`, and `|θ| ≤ Λ`,
`|solitonHoleEnergy m₀ u L θ Λ - solitonDispersion (solitonMass m₀ u Λ) u θ| ≤
K * |m₀| * (exp (-Λ) + exp (Λ * (1 - η)))` with `η = (γ + 3 / 2) / 2 > γ`. -/
theorem abs_solitonHoleEnergy_sub_le {u L : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    (hL : L ≠ 0) (θ : ℝ) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m₀ Λ : ℝ), |θ| ≤ Λ →
      |solitonHoleEnergy m₀ u L θ Λ - solitonDispersion (solitonMass m₀ u Λ) u θ| ≤
        K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  obtain ⟨K₀, hK₀, hbd⟩ := deltaRhoHoleSmooth_strip_bound hu1 hu2 hL θ
  refine ⟨K₀ * |L|, by positivity, fun m₀ Λ hθΛ ↦ ?_⟩
  have hΛ : 0 ≤ Λ := le_trans (abs_nonneg θ) hθΛ
  have hIcc : θ ∈ Set.Icc (-Λ) Λ := abs_le.mp hθΛ
  have hcc : cutoffCosh Λ θ = Real.cosh θ := by simp [cutoffCosh_def, hIcc]
  have hdiff : solitonHoleEnergy m₀ u L θ Λ - solitonDispersion (solitonMass m₀ u Λ) u θ =
      -(|m₀| * L) * ((∫ x : ℝ, cutoffCosh Λ x * deltaRhoHoleSmooth u L θ x) -
        ((1 / L) * Real.cosh θ - (1 / L) * (γ / (Real.pi * (γ - 1))) *
          Real.tan (Real.pi * γ) * Real.cosh (γ * θ) * Real.exp (Λ * (1 - γ)))) := by
    rw [solitonHoleEnergy_def, hcc, solitonDispersion_def, solitonMass_of_ne hu2.ne]
    dsimp only [γ]
    field_simp [hL]
    ring
  rw [hdiff, abs_mul, abs_neg, abs_mul, abs_abs]
  calc |m₀| * |L| * |(∫ x : ℝ, cutoffCosh Λ x * deltaRhoHoleSmooth u L θ x) -
          ((1 / L) * Real.cosh θ - (1 / L) * (γ / (Real.pi * (γ - 1))) *
            Real.tan (Real.pi * γ) * Real.cosh (γ * θ) * Real.exp (Λ * (1 - γ)))|
      ≤ |m₀| * |L| * (K₀ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) :=
        mul_le_mul_of_nonneg_left (hbd Λ hΛ) (by positivity)
    _ = (K₀ * |L|) * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by ring

/-- Fixed-`m` RG convergence (`Λ → +∞` with `m₀ = bareMassOfSolitonMass m u Λ`) of
`solitonHoleEnergy` to `solitonDispersion m u θ = m cosh(γ θ)` (Eq. (\ref{etheta})). -/
theorem tendsto_solitonHoleEnergy_rg {m u L : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) (hL : L ≠ 0) (θ : ℝ) :
    Tendsto (fun Λ : ℝ ↦ solitonHoleEnergy (bareMassOfSolitonMass m u Λ) u L θ Λ)
      atTop (𝓝 (solitonDispersion m u θ)) := by
  obtain ⟨K, _, hbd⟩ := abs_solitonHoleEnergy_sub_le hu1 hu2 hL θ
  refine tendsto_of_bareMass_error m u hu1 hu2 (K := K) (Λ₀ := |θ|) fun Λ hΛ ↦ ?_
  have hm0_pos := bareMassOfSolitonMass_pos hm hu1 hu2 (Λ := Λ)
  have hspec := hbd (bareMassOfSolitonMass m u Λ) Λ hΛ
  rwa [solitonMass_bareMassOfSolitonMass hm hu1 hu2, abs_of_pos hm0_pos] at hspec

/-- Fixed-`m₀` relative RG convergence `solitonHoleEnergy m₀ u L θ Λ / m → cosh(γ θ)` as
`Λ → +∞`. -/
theorem tendsto_solitonHoleEnergy_rel {m₀ u L : ℝ} (hm₀ : m₀ ≠ 0)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) (hL : L ≠ 0) (θ : ℝ) :
    Tendsto (fun Λ : ℝ ↦ solitonHoleEnergy m₀ u L θ Λ / solitonMass m₀ u Λ)
      atTop (𝓝 (Real.cosh (scalingGamma u * θ))) := by
  obtain ⟨K, _, hbd⟩ := abs_solitonHoleEnergy_sub_le hu1 hu2 hL θ
  refine tendsto_of_fixedBare_rel_error hm₀ hu1 hu2 (K := K) (Λ₀ := |θ|) fun Λ hΛ ↦ ?_
  simpa [solitonDispersion_def] using hbd m₀ Λ hΛ

/-- Disproof showing `solitonHoleBackflowEnergy` (`PRB.tex:774` without the `+m₀ cosh θ` hole term)
converges to `-|m₀| cosh θ ≠ 0` rather than `solitonDispersion (solitonMass m₀ u Λ) u θ → 0` at
fixed bare mass `m₀ ≠ 0`. -/
theorem solitonHoleBackflowEnergy_ne_solitonDispersion {m₀ u L : ℝ} (hm₀ : m₀ ≠ 0)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) (hL : L ≠ 0) (θ : ℝ) :
    ∃ Λ₀ : ℝ, ∀ Λ : ℝ, Λ₀ ≤ Λ →
      solitonHoleBackflowEnergy m₀ u L θ Λ ≠ solitonDispersion (solitonMass m₀ u Λ) u θ := by
  obtain ⟨hγ1, _, _, _, htan, _⟩ := scalingGamma_trig_props hu1 hu2
  obtain ⟨K, _, hbd⟩ := abs_solitonHoleEnergy_sub_le hu1 hu2 hL θ
  let γ : ℝ := scalingGamma u
  let η : ℝ := (γ + 3 / 2) / 2
  have ht1 : Tendsto (fun Λ : ℝ ↦ K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Λ : ℝ ↦ Real.exp (-Λ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (1 - η))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.atTop_mul_const_of_neg (by dsimp [η]; linarith) tendsto_id)
    simpa using tendsto_const_nhds.mul (h1.add h2)
  have ht2 : Tendsto (fun Λ : ℝ ↦ 2 * solitonDispersion (solitonMass m₀ u Λ) u θ)
      atTop (𝓝 0) := by
    have hm_tend : Tendsto (solitonMass m₀ u) atTop (𝓝 0) := by
      have h_eq : solitonMass m₀ u = fun Λ : ℝ ↦
          ((|m₀| * γ / (Real.pi * (γ - 1))) * Real.tan (Real.pi * γ)) *
            Real.exp (Λ * (1 - γ)) := by
        ext Λ; rw [solitonMass_of_ne hu2.ne]
      rw [h_eq]
      have h3 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (1 - γ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id)
      simpa using tendsto_const_nhds.mul h3
    have h4 : Tendsto (fun Λ : ℝ ↦ (2 : ℝ) * solitonMass m₀ u Λ * Real.cosh (γ * θ))
        atTop (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hm_tend).mul_const (Real.cosh (γ * θ))
    refine h4.congr fun Λ ↦ ?_
    rw [solitonDispersion_def]
    dsimp only [γ]
    ring
  have hsum_tend : Tendsto (fun Λ : ℝ ↦
      K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) +
        2 * solitonDispersion (solitonMass m₀ u Λ) u θ) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  have hpos : 0 < |m₀| * Real.cosh θ := mul_pos (abs_pos.mpr hm₀) (Real.cosh_pos θ)
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.mp (hsum_tend (Iio_mem_nhds hpos))
  refine ⟨max |θ| Λ₁, fun Λ hΛ heq ↦ ?_⟩
  have hθΛ : |θ| ≤ Λ := le_trans (le_max_left _ _) hΛ
  have hΛ1_le : Λ₁ ≤ Λ := le_trans (le_max_right _ _) hΛ
  have hcc : cutoffCosh Λ θ = Real.cosh θ := by simp [cutoffCosh_def, abs_le.mp hθΛ]
  have hsol_eq : solitonHoleEnergy m₀ u L θ Λ =
      |m₀| * Real.cosh θ + solitonDispersion (solitonMass m₀ u Λ) u θ := by
    rw [solitonHoleEnergy_eq_add_backflow, hcc, heq]
  have hspec := hbd m₀ Λ hθΛ
  rw [hsol_eq, add_sub_cancel_right, abs_of_pos hpos] at hspec
  change |m₀| * Real.cosh θ ≤ K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) at hspec
  have hlt : K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) +
      2 * solitonDispersion (solitonMass m₀ u Λ) u θ < |m₀| * Real.cosh θ := hΛ₁ Λ hΛ1_le
  have hdisp_pos : 0 < solitonDispersion (solitonMass m₀ u Λ) u θ := by
    rw [solitonDispersion_def]
    exact mul_pos (solitonMass_pos hm₀ hu1 hu2) (Real.cosh_pos _)
  linarith

/-! ### 3. Disproof of Eq. (\ref{enbseq}) and Convergent Bound-State Energy (Eq. (\ref{ebs})) -/

/-- Literal integrand of Eq. (\ref{enbseq}) (`PRB.tex:912`) obtained by formally substituting the
Fourier transform of `δ(α ± i(u - φ_b))` into the cutoff-cosh integral. -/
@[expose] def enbseqIntegrand (m₀ u Λ φ_b ω : ℝ) : ℂ :=
  -((m₀ : ℂ) / (4 * (Real.pi : ℂ))) * (Complex.exp (Λ : ℂ) / 2) *
    (Complex.exp (Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 + Complex.I * (ω : ℂ)) +
     Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 - Complex.I * (ω : ℂ))) *
    ((Complex.sinh ((Real.pi : ℂ) * (ω : ℂ)) * Complex.cosh (((u - φ_b : ℝ) : ℂ) * (ω : ℂ))) /
     (Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) * Complex.cosh ((u : ℂ) * (ω : ℂ))))

/-- Unfolding lemma for `enbseqIntegrand`. -/
theorem enbseqIntegrand_def (m₀ u Λ φ_b ω : ℝ) :
    enbseqIntegrand m₀ u Λ φ_b ω =
      -((m₀ : ℂ) / (4 * (Real.pi : ℂ))) * (Complex.exp (Λ : ℂ) / 2) *
        (Complex.exp (Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 + Complex.I * (ω : ℂ)) +
         Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 - Complex.I * (ω : ℂ))) *
        ((Complex.sinh ((Real.pi : ℂ) * (ω : ℂ)) *
          Complex.cosh (((u - φ_b : ℝ) : ℂ) * (ω : ℂ))) /
         (Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) * Complex.cosh ((u : ℂ) * (ω : ℂ)))) :=
  rfl

private lemma enbseqIntegrand_norm_eq {m₀ u Λ φ_b ω : ℝ} (hu : u ≤ Real.pi) :
    ‖enbseqIntegrand m₀ u Λ φ_b ω‖ =
      (|m₀| * Real.exp Λ / (4 * Real.pi)) *
        (|Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| / (1 + ω ^ 2)) *
        (Real.sinh (Real.pi * ω) * Real.cosh ((u - φ_b) * ω) /
          (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) := by
  have h1p : (1 + Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1m : (1 - Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have htrig : Complex.exp (Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 + Complex.I * (ω : ℂ)) +
      Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 - Complex.I * (ω : ℂ)) =
      ((2 * (Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)) / (1 + ω ^ 2) : ℝ) : ℂ) := by
    have he1 : Complex.exp (Complex.I * (Λ : ℂ) * (ω : ℂ)) =
        (Real.cos (Λ * ω) : ℂ) + Complex.I * (Real.sin (Λ * ω) : ℂ) := by
      rw [show Complex.I * (Λ : ℂ) * (ω : ℂ) = ((Λ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    have he2 : Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ)) =
        (Real.cos (Λ * ω) : ℂ) - Complex.I * (Real.sin (Λ * ω) : ℂ) := by
      rw [show -Complex.I * (Λ : ℂ) * (ω : ℂ) = ((-Λ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show -Λ * ω = -(Λ * ω) by ring, Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_neg]
      ring
    rw [he1, he2]
    have hden : (1 + (ω : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (1 + ω ^ 2 : ℝ) ≠ 0)
    have h1p' : (1 + (ω : ℂ) * Complex.I) ≠ 0 := by convert h1p using 2; ring
    have h1m' : (1 - (ω : ℂ) * Complex.I) ≠ 0 := by convert h1m using 2; ring
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow]
    field_simp [h1p, h1m, h1p', h1m', hden]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcast : enbseqIntegrand m₀ u Λ φ_b ω =
      ((-(m₀ / (4 * Real.pi)) * (Real.exp Λ / 2) *
        (2 * (Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)) / (1 + ω ^ 2)) *
        (Real.sinh (Real.pi * ω) * Real.cosh ((u - φ_b) * ω) /
          (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) : ℝ) : ℂ) := by
    rw [enbseqIntegrand_def, htrig]
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_div, abs_div, abs_div, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi),
    abs_of_pos (Real.exp_pos Λ),
    show |(2 : ℝ)| = 2 from abs_of_pos two_pos,
    abs_of_pos (by positivity : 0 < 1 + ω ^ 2),
    show |2 * (Real.cos (Λ * ω) + ω * Real.sin (Λ * ω))| =
      2 * |Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| by rw [abs_mul, abs_of_pos two_pos]]
  have hsign : |Real.sinh (Real.pi * ω) * Real.cosh ((u - φ_b) * ω)| /
      |Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)| =
      Real.sinh (Real.pi * ω) * Real.cosh ((u - φ_b) * ω) /
        (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) := by
    rcases le_total 0 ω with hω | hω
    · rw [abs_of_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hω))
          (Real.cosh_pos _).le),
        abs_of_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith) hω))
          (Real.cosh_pos _).le)]
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hω))
          (Real.cosh_pos _).le),
        abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hω))
          (Real.cosh_pos _).le),
        neg_div_neg_eq]
  rw [hsign]
  ring

private lemma enbseqIntegrand_lower_bound {m₀ u Λ φ_b ω : ℝ} (hu0 : 0 < u)
    (hu2 : u < Real.pi / 2) (hφ : φ_b < u)
    (hωW : max 4 (54 / (u - φ_b) ^ 3) ≤ ω)
    (htrig : 1 ≤ Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)) :
    |m₀| * Real.exp Λ / (16 * Real.pi) ≤ ‖enbseqIntegrand m₀ u Λ φ_b ω‖ := by
  let d : ℝ := u - φ_b
  have hd : 0 < d := sub_pos.mpr hφ
  have hω4 : 4 ≤ ω := le_trans (le_max_left _ _) hωW
  have hωd : 54 / d ^ 3 ≤ ω := le_trans (le_max_right _ _) hωW
  have hexp_poly : 1 + ω ^ 2 ≤ Real.exp (d * ω) := by
    have h1 : d * ω / 3 ≤ Real.exp (d * ω / 3) := by linarith [Real.add_one_le_exp (d * ω / 3)]
    have h3 : (d * ω / 3) ^ 3 ≤ Real.exp (d * ω) := by
      calc (d * ω / 3) ^ 3 ≤ Real.exp (d * ω / 3) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (3 * (d * ω / 3)) := (Real.exp_nat_mul (d * ω / 3) 3).symm
        _ = Real.exp (d * ω) := by ring_nf
    have hdω : 54 ≤ d ^ 3 * ω := by
      rw [mul_comm]
      exact (div_le_iff₀ (pow_pos hd 3)).mp hωd
    have h2ω : 1 + ω ^ 2 ≤ 2 * ω ^ 2 := by nlinarith
    have hcub : 2 * ω ^ 2 ≤ (d * ω / 3) ^ 3 := by
      calc 2 * ω ^ 2 = (54 * ω ^ 2) / 27 := by ring
        _ ≤ ((d ^ 3 * ω) * ω ^ 2) / 27 := by gcongr
        _ = (d * ω / 3) ^ 3 := by ring
    linarith
  have hsinh_pi : (1 / 4 : ℝ) * Real.exp (Real.pi * ω) ≤ Real.sinh (Real.pi * ω) := by
    have hexp_ge : 2 ≤ Real.exp (Real.pi * ω) := by
      have h1 := Real.add_one_le_exp (Real.pi * ω)
      nlinarith [Real.two_le_pi]
    have hexp_neg : Real.exp (-(Real.pi * ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    rw [Real.sinh_eq]
    linarith
  have hcosh_d : (1 / 2 : ℝ) * Real.exp (d * ω) ≤ Real.cosh (d * ω) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(d * ω))]
  have hden_pos : 0 < Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) :=
    mul_pos (Real.sinh_pos_iff.mpr (by nlinarith [Real.pi_pos])) (Real.cosh_pos _)
  have hden_le : Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) ≤
      (1 / 2 : ℝ) * Real.exp (Real.pi * ω) := by
    have hs1 : Real.sinh ((Real.pi - u) * ω) ≤ (1 / 2 : ℝ) * Real.exp ((Real.pi - u) * ω) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos (-((Real.pi - u) * ω))]
    have hs2 : Real.cosh (u * ω) ≤ Real.exp (u * ω) := by
      rw [Real.cosh_eq]
      have hle : Real.exp (-(u * ω)) ≤ Real.exp (u * ω) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    calc Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)
        ≤ ((1 / 2 : ℝ) * Real.exp ((Real.pi - u) * ω)) * Real.exp (u * ω) :=
          mul_le_mul hs1 hs2 (Real.cosh_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (Real.pi * ω) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hhyp : (1 / 4 : ℝ) * Real.exp (d * ω) ≤
      Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
        (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) := by
    rw [le_div_iff₀ hden_pos]
    calc (1 / 4 : ℝ) * Real.exp (d * ω) * (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))
        ≤ (1 / 4 : ℝ) * Real.exp (d * ω) * ((1 / 2 : ℝ) * Real.exp (Real.pi * ω)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = ((1 / 4 : ℝ) * Real.exp (Real.pi * ω)) * ((1 / 2 : ℝ) * Real.exp (d * ω)) := by ring
      _ ≤ Real.sinh (Real.pi * ω) * Real.cosh (d * ω) :=
          mul_le_mul hsinh_pi hcosh_d (by positivity) (by positivity)
  have hrat : 1 / (1 + ω ^ 2) ≤
      |Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| / (1 + ω ^ 2) :=
    div_le_div_of_nonneg_right (le_trans htrig (le_abs_self _)) (by positivity)
  have hden_sinh_nonneg : 0 ≤ Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
      (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) :=
    div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le)
      hden_pos.le
  have hhyp_comb : (1 / 4 : ℝ) ≤
      (|Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| / (1 + ω ^ 2)) *
        (Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
          (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) := by
    calc (1 / 4 : ℝ) = (1 / (1 + ω ^ 2)) * ((1 / 4 : ℝ) * (1 + ω ^ 2)) := by
          field_simp [show 1 + ω ^ 2 ≠ 0 by positivity]
      _ ≤ (1 / (1 + ω ^ 2)) * ((1 / 4 : ℝ) * Real.exp (d * ω)) := by
          gcongr
      _ ≤ (1 / (1 + ω ^ 2)) * (Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
            (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) := by
          gcongr
      _ ≤ (|Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| / (1 + ω ^ 2)) *
            (Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
              (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω))) :=
          mul_le_mul_of_nonneg_right hrat hden_sinh_nonneg
  rw [enbseqIntegrand_norm_eq (by linarith [Real.pi_pos]), mul_assoc]
  calc |m₀| * Real.exp Λ / (16 * Real.pi)
      = (|m₀| * Real.exp Λ / (4 * Real.pi)) * (1 / 4 : ℝ) := by ring
    _ ≤ (|m₀| * Real.exp Λ / (4 * Real.pi)) *
          ((|Real.cos (Λ * ω) + ω * Real.sin (Λ * ω)| / (1 + ω ^ 2)) *
            (Real.sinh (Real.pi * ω) * Real.cosh (d * ω) /
              (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)))) :=
        mul_le_mul_of_nonneg_left hhyp_comb (by positivity)

private lemma sin_ge_half_of_mem_Icc {θ : ℝ}
    (h1 : Real.pi / 4 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 4) : 1 / 2 ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hle | hge
  · calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
      _ ≤ Real.sin θ := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hle⟩ (by linarith [Real.pi_pos])
  · rw [← Real.sin_pi_sub]
    calc (1 / 2 : ℝ) = Real.sin (Real.pi / 6) := Real.sin_pi_div_six.symm
      _ ≤ Real.sin (Real.pi - θ) := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith [Real.pi_pos])

/-- Disproof of Eq. (\ref{enbseq}) (`PRB.tex:912`): for any `m₀ ≠ 0`, `0 < u < π / 2`, `φ_b < u`,
and `0 ≤ Λ`, formally substituting the Fourier transform of the `±i(u - φ_b)` delta functions
into the cutoff-cosh pairing yields an exponentially growing integrand `~ e^{(u - φ_b) |ω|}`
that is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_enbseqIntegrand {m₀ u Λ φ_b : ℝ} (hm₀ : m₀ ≠ 0)
    (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (hφ : φ_b < u) (hΛ : 0 ≤ Λ) :
    ¬ Integrable (enbseqIntegrand m₀ u Λ φ_b) := by
  intro hf
  let W : ℝ := max 4 (54 / (u - φ_b) ^ 3)
  let c : ℝ := |m₀| * Real.exp Λ / (16 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcontra : ∀ (a b : ℕ → ℝ) (δ₀ : ℝ), 0 < δ₀ →
      (∀ n : ℕ, b n - a n = δ₀) →
      (∀ n : ℕ, b n < a (n + 1)) →
      (∀ (n : ℕ) (ω : ℝ), ω ∈ Set.Icc (a n) (b n) →
        c ≤ ‖enbseqIntegrand m₀ u Λ φ_b ω‖) → False := by
    intro a b δ₀ hδ₀ hlen hstep hbd
    let s : ℕ → Set ℝ := fun n ↦ Set.Icc (a n) (b n)
    have hs_meas : ∀ n : ℕ, MeasurableSet (s n) := fun _ ↦ measurableSet_Icc
    have hmono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ by
      have h1 : a n < b n := by linarith [hlen n]
      exact lt_trans h1 (hstep n)
    have hs_disj : Pairwise fun m n ↦ Disjoint (s m) (s n) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro ω hm hn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hba : b m < a n :=
          lt_of_lt_of_le (hstep m) (hmono.monotone (Nat.succ_le_of_lt hlt))
        linarith [hm.2, hn.1]
      · have hba : b n < a m :=
          lt_of_lt_of_le (hstep n) (hmono.monotone (Nat.succ_le_of_lt hgt))
        linarith [hn.2, hm.1]
    let α : ENNReal := ENNReal.ofReal c * ENNReal.ofReal δ₀
    have hα_ne : α ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
      (ENNReal.ofReal_pos.mpr hδ₀).ne'
    have h_each : ∀ n : ℕ, α ≤ ∫⁻ ω in s n, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ := by
      intro n
      have hsub : ∫⁻ _ in s n, ENNReal.ofReal c ≤ ∫⁻ ω in s n, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ :=
        MeasureTheory.setLIntegral_mono' (hs_meas n) fun ω hω ↦ by
          rw [← eNorm_eq_nnNorm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbd n ω hω)
      rw [MeasureTheory.setLIntegral_const, Real.volume_Icc, hlen n] at hsub
      exact hsub
    have h_tsum_le : ∑' n : ℕ, ∫⁻ ω in s n, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ ≤
        ∫⁻ ω : ℝ, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ := by
      rw [← MeasureTheory.lintegral_iUnion hs_meas hs_disj]
      exact MeasureTheory.setLIntegral_le_lintegral _ _
    have htop : (⊤ : ENNReal) ≤ ∫⁻ ω : ℝ, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ := by
      calc (⊤ : ENNReal) = ∑' _ : ℕ, α := (ENNReal.tsum_const_eq_top_of_ne_zero hα_ne).symm
        _ ≤ ∑' n : ℕ, ∫⁻ ω in s n, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ := tsum_le_tsum h_each
        _ ≤ ∫⁻ ω : ℝ, ‖enbseqIntegrand m₀ u Λ φ_b ω‖₊ := h_tsum_le
    exact not_top_lt (lt_of_le_of_lt htop hf.hasFiniteIntegral)
  rcases eq_or_lt_of_le hΛ with rfl | hΛpos
  · refine hcontra (fun n : ℕ ↦ W + (n : ℝ)) (fun n : ℕ ↦ W + (n : ℝ) + 1 / 2)
      (1 / 2) (by norm_num) (fun n ↦ by ring)
      (fun n ↦ by push_cast; linarith) fun n ω hω ↦ ?_
    refine enbseqIntegrand_lower_bound hu0 hu2 hφ ?_ ?_
    · have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith [hω.1]
    · simp
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (W * Λ / (2 * Real.pi))
    have hWN₀ : W < 2 * (N₀ : ℝ) * Real.pi / Λ := by
      rw [lt_div_iff₀ hΛpos]
      calc W * Λ = (W * Λ / (2 * Real.pi)) * (2 * Real.pi) := by
            field_simp [Real.pi_ne_zero]
        _ < (N₀ : ℝ) * (2 * Real.pi) := mul_lt_mul_of_pos_right hN₀ Real.two_pi_pos
        _ = 2 * (N₀ : ℝ) * Real.pi := by ring
    let a : ℕ → ℝ := fun n ↦ (2 * ((n + N₀ : ℕ) : ℝ) * Real.pi + Real.pi / 4) / Λ
    let b : ℕ → ℝ := fun n ↦ (2 * ((n + N₀ : ℕ) : ℝ) * Real.pi + 3 * Real.pi / 4) / Λ
    refine hcontra a b (Real.pi / (2 * Λ)) (by positivity)
      (fun n ↦ by dsimp only [a, b]; field_simp [hΛpos.ne']; ring)
      (fun n ↦ by
        dsimp only [a, b]
        rw [div_lt_div_iff_of_pos_right hΛpos]
        push_cast
        linarith [Real.pi_pos])
      fun n ω hω ↦ ?_
    have hω4 : 4 ≤ ω := by
      have hN_le : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
      have hWa : W ≤ a n := by
        dsimp only [a]
        calc W ≤ 2 * (N₀ : ℝ) * Real.pi / Λ := hWN₀.le
          _ ≤ (2 * ((n + N₀ : ℕ) : ℝ) * Real.pi + Real.pi / 4) / Λ := by
              rw [div_le_div_iff_of_pos_right hΛpos]
              nlinarith [Real.pi_pos]
      exact le_trans (le_max_left _ _) (le_trans hWa hω.1)
    have hsin : 1 / 2 ≤ Real.sin (Λ * ω) := by
      let θ : ℝ := Λ * ω - 2 * ((n + N₀ : ℕ) : ℝ) * Real.pi
      have hθ1 : Real.pi / 4 ≤ θ := by
        have h1 : a n * Λ ≤ ω * Λ := mul_le_mul_of_nonneg_right hω.1 hΛpos.le
        dsimp only [a] at h1
        rw [div_mul_cancel₀ _ hΛpos.ne'] at h1
        dsimp only [θ]; linarith
      have hθ2 : θ ≤ 3 * Real.pi / 4 := by
        have h2 : ω * Λ ≤ b n * Λ := mul_le_mul_of_nonneg_right hω.2 hΛpos.le
        dsimp only [b] at h2
        rw [div_mul_cancel₀ _ hΛpos.ne'] at h2
        dsimp only [θ]; linarith
      rw [show Λ * ω = θ + ((n + N₀ : ℕ) : ℝ) * (2 * Real.pi) by dsimp only [θ]; ring,
        Real.sin_add_nat_mul_two_pi]
      exact sin_ge_half_of_mem_Icc hθ1 hθ2
    refine enbseqIntegrand_lower_bound hu0 hu2 hφ ?_ ?_
    · have hN_le : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ n
      calc W ≤ 2 * (N₀ : ℝ) * Real.pi / Λ := hWN₀.le
        _ ≤ a n := by
            dsimp only [a]; rw [div_le_div_iff_of_pos_right hΛpos]; nlinarith [Real.pi_pos]
        _ ≤ ω := hω.1
    · nlinarith [Real.neg_one_le_cos (Λ * ω)]

/-- Convergent real-space short boundary-string energy `E_{φ_b}` from `PRB.tex:904`:
`-|m₀| cos(u - φ_b) - |m₀| L ∫_{-Λ}^Λ cosh α Δρ_{φ_b}(α) dα`. -/
@[expose] def boundStateAsymptoticEnergy (m₀ u L φ_b Λ : ℝ) : ℝ :=
  -|m₀| * Real.cos (u - φ_b) -
    |m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoBoundStateSmooth u L φ_b α

/-- Unfolding lemma for `boundStateAsymptoticEnergy`. -/
theorem boundStateAsymptoticEnergy_def (m₀ u L φ_b Λ : ℝ) :
    boundStateAsymptoticEnergy m₀ u L φ_b Λ =
      -|m₀| * Real.cos (u - φ_b) -
        |m₀| * L * ∫ α : ℝ, cutoffCosh Λ α * deltaRhoBoundStateSmooth u L φ_b α := rfl

private lemma deltaRhoBoundStateSmooth_continuous {u φ_b : ℝ} (hu0 : 0 < u)
    (hu2 : u < Real.pi / 2) (hφ : InRegionI u φ_b) (L : ℝ) :
    Continuous (deltaRhoBoundStateSmooth u L φ_b) := by
  have hI := (inRegionI_iff u φ_b).mp hφ
  rw [deltaRhoBoundStateSmooth_def]
  refine continuous_fredholmSolve hu0 (by linarith) ?_
    (integrable_bsSmoothSource hu0 hu2 hφ L)
  have hK1 := Fourier.continuous_hyperbolicPoissonKernel
    (Fourier.cos_lt_one_of_mem_Ioo (y := 3 * u - φ_b) (by linarith) (by linarith))
  have hK2 := Fourier.continuous_hyperbolicPoissonKernel
    (Fourier.cos_lt_one_of_mem_Ioo (y := u + φ_b) (by linarith) (by linarith))
  exact continuous_const.mul (hK1.add hK2)

private lemma deltaRhoBoundStateSmooth_strip_bound {u L φ_b : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hφ : InRegionI u φ_b) (hL : L ≠ 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      |(∫ x : ℝ, cutoffCosh Λ x * deltaRhoBoundStateSmooth u L φ_b x) -
        (-(1 / L) * Real.cos (u - φ_b) + (1 / L) * (γ / (Real.pi * (γ - 1))) *
          Real.tan (Real.pi * γ) * Real.sin (γ * φ_b) * Real.exp (Λ * (1 - γ)))| ≤
        K₀ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  have hI := (inRegionI_iff u φ_b).mp hφ
  obtain ⟨hγ1, _, hcos_neg, _, _, hγu⟩ := scalingGamma_trig_props hu1 hu2
  let N : ℂ → ℂ := fun z ↦
    -(1 / (L : ℂ)) * Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z) *
      Complex.cosh (((u - φ_b : ℝ) : ℂ) * z)
  have hN_an : ∀ z : ℂ, AnalyticAt ℂ N z := fun z ↦
    ((analyticAt_const.mul (Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id))).mul
      (Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)))
  have hN_odd : ∀ z : ℂ, N (-z) = -N z := fun z ↦ by
    simp only [N, mul_neg, Complex.sinh_neg, Complex.cosh_neg]; ring
  have hδ : 0 < u + φ_b := by linarith
  have hN_bd : ∀ x y : ℝ, 0 ≤ y → y ≤ η →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (1 / |L|) * Real.exp ((Real.pi - (u + φ_b)) * |x|) := by
    intro x y _ _
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have h1 : ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ ≤
        Real.exp ((Real.pi - 2 * u) * |x|) := by
      have hle := norm_csinh_le (((Real.pi - 2 * u : ℝ) : ℂ) * z)
      have hre : (((Real.pi - 2 * u : ℝ) : ℂ) * z).re = (Real.pi - 2 * u) * x := by simp [z]
      rwa [hre, abs_mul, abs_of_pos (by linarith : 0 < Real.pi - 2 * u)] at hle
    have h2 : ‖Complex.cosh (((u - φ_b : ℝ) : ℂ) * z)‖ ≤ Real.exp ((u - φ_b) * |x|) := by
      have hle := norm_ccosh_le (((u - φ_b : ℝ) : ℂ) * z)
      have hre : (((u - φ_b : ℝ) : ℂ) * z).re = (u - φ_b) * x := by simp [z]
      rwa [hre, abs_mul, abs_of_pos (by linarith : 0 < u - φ_b)] at hle
    change ‖-(1 / (L : ℂ)) * Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z) *
        Complex.cosh (((u - φ_b : ℝ) : ℂ) * z)‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      ← one_div]
    calc (1 / |L|) * ‖Complex.sinh (((Real.pi - 2 * u : ℝ) : ℂ) * z)‖ *
          ‖Complex.cosh (((u - φ_b : ℝ) : ℂ) * z)‖
        ≤ (1 / |L|) * Real.exp ((Real.pi - 2 * u) * |x|) * Real.exp ((u - φ_b) * |x|) := by
          gcongr
      _ = (1 / |L|) * Real.exp ((Real.pi - (u + φ_b)) * |x|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hft : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
          (deltaRhoBoundStateSmooth u L φ_b x : ℂ) =
        N (ω : ℂ) / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) *
          Complex.cosh ((u : ℂ) * (ω : ℂ))) := by
    intro ω hω
    rw [deltaRhoBoundState_fourier_of_ne hu0 hu2 hφ hω, sinh_pi_add_sinh_sub_eq_prod u ω]
    dsimp only [N]
    push_cast
    ring
  let r₀ : ℝ := -(1 / L) * Real.cos (u - φ_b)
  let r₁ : ℝ := (1 / L) * (γ / (Real.pi * (γ - 1))) * Real.tan (Real.pi * γ) * Real.sin (γ * φ_b)
  have hr₀ : -(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) =
      (r₀ : ℂ) := by
    have hN1 : N Complex.I =
        -(1 / (L : ℂ)) * (Complex.I * (Real.sin (Real.pi - 2 * u) : ℂ)) *
          (Real.cos (u - φ_b) : ℂ) := by
      dsimp only [N]
      rw [Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      push_cast; ring
    have hsin2u : Real.sin (Real.pi - 2 * u) = 2 * Real.sin u * Real.cos u := by
      rw [Real.sin_pi_sub, Real.sin_two_mul]
    rw [hN1, hsin2u]
    have hsin_ne : Complex.sin (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu0 hupi).ne'
    have hcos_ne : Complex.cos (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩).ne'
    dsimp only [r₀]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL, hsin_ne, hcos_ne]
    ring_nf; simp [Complex.I_sq]
  have hr₁ : -(((γ : ℂ) * Complex.I) /
        ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
        N ((γ : ℂ) * Complex.I) = (r₁ : ℂ) := by
    have hN2 : N ((γ : ℂ) * Complex.I) =
        -(1 / (L : ℂ)) * (-Complex.I * (Real.sin (Real.pi * γ) : ℂ)) *
          (Real.sin (γ * φ_b) : ℂ) := by
      have harg1 : (Real.pi - 2 * u) * γ = Real.pi * γ - Real.pi := by
        linear_combination -2 * hγu
      have harg2 : (u - φ_b) * γ = Real.pi / 2 - γ * φ_b := by
        linear_combination hγu
      have harg2C : (((u - φ_b : ℝ) : ℂ) * ((γ : ℂ) * Complex.I)) =
          (((Real.pi / 2 - γ * φ_b : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, harg2]
      dsimp only [N]
      rw [← mul_assoc, ← Complex.ofReal_mul, harg1, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        Real.sin_sub_pi, harg2C, Complex.cosh_mul_I, ← Complex.ofReal_cos,
        Real.cos_pi_div_two_sub]
      push_cast; ring
    rw [hN2]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hγm1_ne : (γ : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ1.ne')
    have hcos_ne : (Real.cos (Real.pi * γ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hcos_neg.ne
    dsimp only [r₁]
    rw [Real.tan_eq_sin_div_cos]
    push_cast
    field_simp [hpi_ne, hL_ne, hγm1_ne, hcos_ne]
    ring_nf; simp [Complex.I_sq]
  obtain ⟨K₀, hK₀, hbd⟩ := stripContour_cutoffCosh_bound_real hu1 hu2 hN_an hN_odd
    (by positivity) hδ hN_bd
    (deltaRhoBoundStateSmooth_continuous hu0 hu2 hφ L)
    (deltaRhoBoundStateSmooth_integrable hu0 hu2 hφ L) hft hr₀ hr₁
  refine ⟨K₀, hK₀, fun Λ hΛ ↦ ?_⟩
  have h1 := hbd Λ hΛ
  dsimp only [r₀, r₁] at h1
  convert h1 using 2

/-- Quantitative strip-contour error bound for `boundStateAsymptoticEnergy` (`PRB.tex:904`,
Eq. (\ref{ebs})): for `π / 3 < u < π / 2`, `φ_b ∈ (-u, u)`, and `L ≠ 0`,
`|boundStateAsymptoticEnergy m₀ u L φ_b Λ - (-boundStateEnergy (solitonMass m₀ u Λ) u φ_b)| ≤
K * |m₀| * (exp (-Λ) + exp (Λ * (1 - η)))`. -/
theorem abs_boundStateAsymptoticEnergy_sub_le {u L φ_b : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hφ : InRegionI u φ_b) (hL : L ≠ 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m₀ Λ : ℝ), 0 ≤ Λ →
      |boundStateAsymptoticEnergy m₀ u L φ_b Λ -
        (-boundStateEnergy (solitonMass m₀ u Λ) u φ_b)| ≤
        K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  obtain ⟨K₀, hK₀, hbd⟩ := deltaRhoBoundStateSmooth_strip_bound hu1 hu2 hφ hL
  refine ⟨K₀ * |L|, by positivity, fun m₀ Λ hΛ ↦ ?_⟩
  have hdiff : boundStateAsymptoticEnergy m₀ u L φ_b Λ -
        (-boundStateEnergy (solitonMass m₀ u Λ) u φ_b) =
      -(|m₀| * L) * ((∫ x : ℝ, cutoffCosh Λ x * deltaRhoBoundStateSmooth u L φ_b x) -
        (-(1 / L) * Real.cos (u - φ_b) + (1 / L) * (γ / (Real.pi * (γ - 1))) *
          Real.tan (Real.pi * γ) * Real.sin (γ * φ_b) * Real.exp (Λ * (1 - γ)))) := by
    rw [boundStateAsymptoticEnergy_def, boundStateEnergy_def, solitonMass_of_ne hu2.ne]
    dsimp only [γ]
    field_simp [hL]
    ring
  rw [hdiff, abs_mul, abs_neg, abs_mul, abs_abs]
  calc |m₀| * |L| * |(∫ x : ℝ, cutoffCosh Λ x * deltaRhoBoundStateSmooth u L φ_b x) -
          (-(1 / L) * Real.cos (u - φ_b) + (1 / L) * (γ / (Real.pi * (γ - 1))) *
            Real.tan (Real.pi * γ) * Real.sin (γ * φ_b) * Real.exp (Λ * (1 - γ)))|
      ≤ |m₀| * |L| * (K₀ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) :=
        mul_le_mul_of_nonneg_left (hbd Λ hΛ) (by positivity)
    _ = (K₀ * |L|) * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by ring

/-- Fixed-`m` RG convergence of `boundStateAsymptoticEnergy` to `-boundStateEnergy m u φ_b = -m_b`
(Eq. (\ref{ebs})). -/
theorem tendsto_boundStateAsymptoticEnergy_rg {m u L φ_b : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2) (hφ : InRegionI u φ_b) (hL : L ≠ 0) :
    Tendsto (fun Λ : ℝ ↦ boundStateAsymptoticEnergy (bareMassOfSolitonMass m u Λ) u L φ_b Λ)
      atTop (𝓝 (-boundStateEnergy m u φ_b)) := by
  obtain ⟨K, _, hbd⟩ := abs_boundStateAsymptoticEnergy_sub_le hu1 hu2 hφ hL
  refine tendsto_of_bareMass_error m u hu1 hu2 (K := K) (Λ₀ := 0) fun Λ hΛ ↦ ?_
  have hm0_pos := bareMassOfSolitonMass_pos hm hu1 hu2 (Λ := Λ)
  have hspec := hbd (bareMassOfSolitonMass m u Λ) Λ hΛ
  rwa [solitonMass_bareMassOfSolitonMass hm hu1 hu2, abs_of_pos hm0_pos] at hspec

/-- Sub-phase `A₂` boundary-string energy sign relations (`PRB.tex:1085, 1143`) for `φ'_L = -φ_L`
(`φ_L ∈ (-u, 0)`): `E_{φ'_L} = boundStateAsymptoticEnergy m₀ u L (-φ'_L) Λ → +m'_L = -m_L`, while
`E_{φ_L} = boundStateAsymptoticEnergy m₀ u L φ'_L Λ → -m'_L = m_L` and
`E_{φ'_R} = boundStateAsymptoticEnergy m₀ u L (-φ_R) Λ → +m_R`. -/
theorem boundStateAsymptoticEnergy_A2_signs {m u L φ_L φ_R : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    (hA2 : InSubPhase u φ_L φ_R .A2) (hL : L ≠ 0) :
    let φ'_L : ℝ := -φ_L
    InRegionI u φ'_L ∧
      Tendsto (fun Λ : ℝ ↦
          boundStateAsymptoticEnergy (bareMassOfSolitonMass m u Λ) u L (-φ'_L) Λ)
        atTop (𝓝 (boundStateEnergy m u φ'_L)) ∧
      Tendsto (fun Λ : ℝ ↦
          boundStateAsymptoticEnergy (bareMassOfSolitonMass m u Λ) u L φ'_L Λ)
        atTop (𝓝 (boundStateEnergy m u φ_L)) ∧
      Tendsto (fun Λ : ℝ ↦
          boundStateAsymptoticEnergy (bareMassOfSolitonMass m u Λ) u L (-φ_R) Λ)
        atTop (𝓝 (boundStateEnergy m u φ_R)) := by
  intro φ'_L
  rcases hA2 with ⟨hL1, hL2, hR1, hR2⟩
  have hφ'_I : InRegionI u φ'_L := (inRegionI_iff u φ'_L).mpr ⟨by linarith, by linarith⟩
  have hφL_I : InRegionI u (-φ'_L) := (inRegionI_iff u (-φ'_L)).mpr ⟨by linarith, by linarith⟩
  have hφR_I : InRegionI u (-φ_R) := (inRegionI_iff u (-φ_R)).mpr ⟨by linarith, by linarith⟩
  refine ⟨hφ'_I, ?_, ?_, ?_⟩
  · simpa [boundStateEnergy_neg] using
      tendsto_boundStateAsymptoticEnergy_rg hm hu1 hu2 hφL_I hL
  · simpa [φ'_L, boundStateEnergy_neg] using
      tendsto_boundStateAsymptoticEnergy_rg hm hu1 hu2 hφ'_I hL
  · simpa [boundStateEnergy_neg] using
      tendsto_boundStateAsymptoticEnergy_rg hm hu1 hu2 hφR_I hL

end Papers.arxiv_2506_19771

end
