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

public import Papers.arxiv_2506_19771.SpectrumAsymptotics
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mid-Gap `|+1⟩` vs `|-1⟩` Offset and Four-State Mid-Gap Spectrum

This module establishes the asymptotic four-state mid-gap spectrum of `arXiv:2506.19771v1`
(Eqs. (\ref{diffen}), (\ref{MSenergies}), `PRB.tex:924`–`939`, `1085`–`1091`):

* `midGapDiffEnergyLiteral`, `uvVacuumOffset`, `midGapDiffEnergyRenorm`: defines the literal
  cutoff-cosh pairing `E_{|+1⟩} - E_{|-1⟩}`, the bare UV vacuum energy offset
  `-|m₀| (sin φ_L + sin φ_R) / (2 sin u)` from the `ω = i` pole of `ρ_{|1⟩} - ρ_{|-1⟩}`, and
  the renormalized difference `midGapDiffEnergyRenorm`.
* `abs_midGapDiffEnergyLiteral_sub_le`, `abs_midGapDiffEnergyRenorm_sub_le`: quantitative
  strip-contour error bounds `O(|m₀| (e^{-Λ} + e^{Λ(1 - η)}))` with `η = (γ + 3 / 2) / 2 > γ`.
* `midGapDiffEnergyLiteral_ne_of_large_cutoff`: disproof showing `midGapDiffEnergyLiteral` fails
  `E_{|+1⟩} - E_{|-1⟩} = m_L + m_R` at fixed bare mass `m₀ ≠ 0` whenever
  `sin φ_L + sin φ_R ≠ 0` unless `uvVacuumOffset` is subtracted.
* `tendsto_midGapDiffEnergyRenorm_rg`, `midGapBetheRelEnergy`, `tendsto_midGapBetheRelEnergy_rg`:
  fixed-`m` RG convergence of all four mid-gap states (`|-1⟩`, `|0⟩_L`, `|0⟩_R`, `|+1⟩`) to
  `MidGapState.relEnergy m u φ_L φ_R` across all four sub-phases `A₁`–`A₄`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2506_19771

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

/-- Literal energy difference
`E_{|+1⟩} - E_{|-1⟩} = -|m₀| L ∫_{-Λ}^Λ cosh α (ρ_{|1⟩} - ρ_{|-1⟩}) dα`
from `PRB.tex:924` (where bulk and boundary terms cancel identically between `ρ_{|1⟩}` and
`ρ_{|-1⟩}`). -/
@[expose] def midGapDiffEnergyLiteral (m₀ u L φ_L φ_R Λ : ℝ) : ℝ :=
  -|m₀| * L * ∫ α : ℝ, cutoffCosh Λ α *
    ((rhoTopPosField u L φ_L α - rhoTopNegField u L φ_L α) +
     (rhoTopPosField u L φ_R α - rhoTopNegField u L φ_R α))

/-- Unfolding lemma for `midGapDiffEnergyLiteral`. -/
theorem midGapDiffEnergyLiteral_def (m₀ u L φ_L φ_R Λ : ℝ) :
    midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ =
      -|m₀| * L * ∫ α : ℝ, cutoffCosh Λ α *
        ((rhoTopPosField u L φ_L α - rhoTopNegField u L φ_L α) +
         (rhoTopPosField u L φ_R α - rhoTopNegField u L φ_R α)) := rfl

/-- Bare UV vacuum energy offset `-|m₀| (sin φ_L + sin φ_R) / (2 sin u)` arising from the `ω = i`
pole of `ρ_{|1⟩} - ρ_{|-1⟩}` in Eq. (\ref{diffen}) (`PRB.tex:924`). -/
@[expose] def uvVacuumOffset (m₀ u φ_L φ_R : ℝ) : ℝ :=
  -|m₀| * (Real.sin φ_L + Real.sin φ_R) / (2 * Real.sin u)

/-- Unfolding lemma for `uvVacuumOffset`. -/
theorem uvVacuumOffset_def (m₀ u φ_L φ_R : ℝ) :
    uvVacuumOffset m₀ u φ_L φ_R =
      -|m₀| * (Real.sin φ_L + Real.sin φ_R) / (2 * Real.sin u) := rfl

/-- Renormalized energy difference `E_{|+1⟩} - E_{|-1⟩}` obtained by subtracting the UV vacuum
offset `uvVacuumOffset` from `midGapDiffEnergyLiteral` (Eq. (\ref{diffen})). -/
@[expose] def midGapDiffEnergyRenorm (m₀ u L φ_L φ_R Λ : ℝ) : ℝ :=
  midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ - uvVacuumOffset m₀ u φ_L φ_R

/-- Unfolding lemma for `midGapDiffEnergyRenorm`. -/
theorem midGapDiffEnergyRenorm_def (m₀ u L φ_L φ_R Λ : ℝ) :
    midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ =
      midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ - uvVacuumOffset m₀ u φ_L φ_R := rfl

private lemma rhoTopDiff_continuous {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) :
    Continuous (fun α : ℝ ↦ rhoTopPosField u L φ α - rhoTopNegField u L φ α) := by
  have hI := (inRegionI_iff u φ).mp hφ
  have hp : Continuous (rhoTopPosField u L φ) := by
    rw [rhoTopPosField_def, rhoTopNegField_def]
    refine continuous_fredholmSolve hu0 (by linarith) ?_
      (integrable_topNegFieldSource hu0 hu2 ⟨by linarith, by linarith⟩ L)
    exact continuous_const.mul (Fourier.continuous_hyperbolicPoissonKernel
      (Fourier.cos_lt_one_of_mem_Ioo (y := -φ + u) (by linarith) (by linarith)))
  have hn : Continuous (rhoTopNegField u L φ) := by
    rw [rhoTopNegField_def]
    refine continuous_fredholmSolve hu0 (by linarith) ?_
      (integrable_topNegFieldSource hu0 hu2 hφ L)
    exact continuous_const.mul (Fourier.continuous_hyperbolicPoissonKernel
      (Fourier.cos_lt_one_of_mem_Ioo (y := φ + u) (by linarith) (by linarith)))
  exact hp.sub hn

private lemma rhoTopDiff_strip_bound {u L φ : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hφ : InRegionI u φ) (hL : L ≠ 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      |(∫ x : ℝ, cutoffCosh Λ x * (rhoTopPosField u L φ x - rhoTopNegField u L φ x)) -
        ((1 / L) * Real.sin φ / (2 * Real.sin u) - (1 / L) * (γ / (Real.pi * (γ - 1))) *
          Real.tan (Real.pi * γ) * Real.sin (γ * φ) * Real.exp (Λ * (1 - γ)))| ≤
        K₀ * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  have hI := (inRegionI_iff u φ).mp hφ
  obtain ⟨hγ1, _, hcos_neg, _, _, hγu⟩ := scalingGamma_trig_props hu1 hu2
  let f : ℝ → ℝ := fun x ↦ rhoTopPosField u L φ x - rhoTopNegField u L φ x
  let N : ℂ → ℂ := fun z ↦
    -(1 / (L : ℂ)) * Complex.sinh ((φ : ℂ) * z) * Complex.cosh (((Real.pi - u : ℝ) : ℂ) * z)
  have hN_an : ∀ z : ℂ, AnalyticAt ℂ N z := fun z ↦
    ((analyticAt_const.mul (Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id))).mul
      (Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)))
  have hN_odd : ∀ z : ℂ, N (-z) = -N z := fun z ↦ by
    simp only [N, mul_neg, Complex.sinh_neg, Complex.cosh_neg]; ring
  have hδ : 0 < u - |φ| := sub_pos.mpr (abs_lt.mpr hI)
  have hN_bd : ∀ x y : ℝ, 0 ≤ y → y ≤ η →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (1 / |L|) * Real.exp ((Real.pi - (u - |φ|)) * |x|) := by
    intro x y _ _
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have h1 : ‖Complex.sinh ((φ : ℂ) * z)‖ ≤ Real.exp (|φ| * |x|) := by
      have hle := norm_csinh_le ((φ : ℂ) * z)
      have hre : ((φ : ℂ) * z).re = φ * x := by simp [z]
      rwa [hre, abs_mul] at hle
    have h2 : ‖Complex.cosh (((Real.pi - u : ℝ) : ℂ) * z)‖ ≤
        Real.exp ((Real.pi - u) * |x|) := by
      have hle := norm_ccosh_le (((Real.pi - u : ℝ) : ℂ) * z)
      have hre : (((Real.pi - u : ℝ) : ℂ) * z).re = (Real.pi - u) * x := by simp [z]
      rwa [hre, abs_mul, abs_of_pos (by linarith : 0 < Real.pi - u)] at hle
    change ‖-(1 / (L : ℂ)) * Complex.sinh ((φ : ℂ) * z) *
        Complex.cosh (((Real.pi - u : ℝ) : ℂ) * z)‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      ← one_div]
    calc (1 / |L|) * ‖Complex.sinh ((φ : ℂ) * z)‖ *
          ‖Complex.cosh (((Real.pi - u : ℝ) : ℂ) * z)‖
        ≤ (1 / |L|) * Real.exp (|φ| * |x|) * Real.exp ((Real.pi - u) * |x|) := by gcongr
      _ = (1 / |L|) * Real.exp ((Real.pi - (u - |φ|)) * |x|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hf_int : Integrable f :=
    (rhoTopPosField_integrable hu0 hu2 hφ L).sub (rhoTopNegField_integrable hu0 hu2 hφ L)
  have hft : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) =
        N (ω : ℂ) / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) *
          Complex.cosh ((u : ℂ) * (ω : ℂ))) := by
    intro ω hω
    have hi1 : Integrable (fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopPosField u L φ x : ℂ)) :=
      (rhoTopPosField_integrable hu0 hu2 hφ L).ofReal.bdd_mul (c := 1)
        ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp
          |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 by simp, Real.exp_zero])
    have hi2 : Integrable (fun x : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopNegField u L φ x : ℂ)) :=
      (rhoTopNegField_integrable hu0 hu2 hφ L).ofReal.bdd_mul (c := 1)
        ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp
          |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (ω : ℂ)).re = 0 by simp, Real.exp_zero])
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ)) =
        fun x : ℝ ↦
          Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopPosField u L φ x : ℂ) -
          Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopNegField u L φ x : ℂ) by
        ext x; dsimp only [f]; push_cast; ring,
      MeasureTheory.integral_sub hi1 hi2,
      rhoTopPosField_fourier_of_ne hu0 hu2 hφ hω,
      rhoTopNegField_fourier_of_ne hu0 hu2 hφ hω,
      ← Complex.ofReal_sub, sinh_pi_add_sinh_sub_eq_prod u ω]
    have hnum_eq : Real.sinh ((Real.pi - (u - φ)) * ω) - Real.sinh ((Real.pi - (φ + u)) * ω) =
        2 * Real.sinh (φ * ω) * Real.cosh ((Real.pi - u) * ω) := by
      rw [show (Real.pi - (u - φ)) * ω = (Real.pi - u) * ω + φ * ω by ring,
        show (Real.pi - (φ + u)) * ω = (Real.pi - u) * ω - φ * ω by ring,
        Real.sinh_add, Real.sinh_sub]
      ring
    have hreal : -(1 / (2 * L)) * Real.sinh ((Real.pi - (u - φ)) * ω) /
          (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) -
        -(1 / (2 * L)) * Real.sinh ((Real.pi - (φ + u)) * ω) /
          (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) =
        (-(1 / L) * Real.sinh (φ * ω) * Real.cosh ((Real.pi - u) * ω)) /
          (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) := by
      have hSu : Real.sinh ((Real.pi - u) * ω) ≠ 0 :=
        Real.sinh_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hupi.ne') hω)
      have hCu : Real.cosh (u * ω) ≠ 0 := (Real.cosh_pos _).ne'
      rw [show -(1 / (2 * L)) * Real.sinh ((Real.pi - (u - φ)) * ω) /
            (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) -
          -(1 / (2 * L)) * Real.sinh ((Real.pi - (φ + u)) * ω) /
            (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) =
          -(1 / (2 * L)) *
            (Real.sinh ((Real.pi - (u - φ)) * ω) - Real.sinh ((Real.pi - (φ + u)) * ω)) /
            (2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) by ring,
        hnum_eq]
      field_simp [hL, hSu, hCu]
    rw [hreal]
    dsimp only [N]
    push_cast
    rfl
  let r₀ : ℝ := (1 / L) * Real.sin φ / (2 * Real.sin u)
  let r₁ : ℝ := -(1 / L) * (γ / (Real.pi * (γ - 1))) * Real.tan (Real.pi * γ) * Real.sin (γ * φ)
  have hr₀ : -(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) =
      (r₀ : ℂ) := by
    have hN1 : N Complex.I =
        (1 / (L : ℂ)) * Complex.I * (Real.sin φ : ℂ) * (Real.cos u : ℂ) := by
      dsimp only [N]
      rw [Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
        Real.cos_pi_sub]
      push_cast; ring
    rw [hN1]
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
        -(1 / (L : ℂ)) * Complex.I * (Real.sin (γ * φ) : ℂ) * (Real.sin (Real.pi * γ) : ℂ) := by
      have harg : (Real.pi - u) * γ = Real.pi * γ - Real.pi / 2 := by
        linear_combination -hγu
      have hargC : (((Real.pi - u : ℝ) : ℂ) * ((γ : ℂ) * Complex.I)) =
          (((Real.pi * γ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, harg]
      dsimp only [N]
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        hargC, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_sub_pi_div_two]
      push_cast; ring_nf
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
    (by positivity) hδ hN_bd (rhoTopDiff_continuous hu0 hu2 hφ L) hf_int hft hr₀ hr₁
  refine ⟨K₀, hK₀, fun Λ hΛ ↦ ?_⟩
  have h1 := hbd Λ hΛ
  dsimp only [f, r₀, r₁] at h1
  convert h1 using 2
  ring

/-- Quantitative strip-contour bound for `midGapDiffEnergyLiteral` (`PRB.tex:924`):
`midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ` equals `uvVacuumOffset m₀ u φ_L φ_R + (m_L + m_R)`
up to `K * |m₀| * (exp (-Λ) + exp (Λ * (1 - η)))`. -/
theorem abs_midGapDiffEnergyLiteral_sub_le {u L φ_L φ_R : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hL_I : InRegionI u φ_L) (hR_I : InRegionI u φ_R) (hL : L ≠ 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m₀ Λ : ℝ), 0 ≤ Λ →
      |midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ -
        (uvVacuumOffset m₀ u φ_L φ_R +
          (boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
           boundStateEnergy (solitonMass m₀ u Λ) u φ_R))| ≤
        K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  obtain ⟨KL, hKL, hbdL⟩ := rhoTopDiff_strip_bound hu1 hu2 hL_I hL
  obtain ⟨KR, hKR, hbdR⟩ := rhoTopDiff_strip_bound hu1 hu2 hR_I hL
  refine ⟨(KL + KR) * |L|, by positivity, fun m₀ Λ hΛ ↦ ?_⟩
  let fL : ℝ → ℝ := fun α ↦ rhoTopPosField u L φ_L α - rhoTopNegField u L φ_L α
  let fR : ℝ → ℝ := fun α ↦ rhoTopPosField u L φ_R α - rhoTopNegField u L φ_R α
  have hint : ∫ α : ℝ, cutoffCosh Λ α * (fL α + fR α) =
      (∫ α : ℝ, cutoffCosh Λ α * fL α) + ∫ α : ℝ, cutoffCosh Λ α * fR α := by
    rw [show (fun α : ℝ ↦ cutoffCosh Λ α * (fL α + fR α)) =
        fun α : ℝ ↦ cutoffCosh Λ α * fL α + cutoffCosh Λ α * fR α by ext α; ring]
    exact MeasureTheory.integral_add
      (cutoffCosh_mul_integrable (rhoTopDiff_continuous hu0 hu2 hL_I L))
      (cutoffCosh_mul_integrable (rhoTopDiff_continuous hu0 hu2 hR_I L))
  have hdiff : midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ -
        (uvVacuumOffset m₀ u φ_L φ_R +
          (boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
           boundStateEnergy (solitonMass m₀ u Λ) u φ_R)) =
      -(|m₀| * L) *
        (((∫ x : ℝ, cutoffCosh Λ x * fL x) -
            ((1 / L) * Real.sin φ_L / (2 * Real.sin u) - (1 / L) * (γ / (Real.pi * (γ - 1))) *
              Real.tan (Real.pi * γ) * Real.sin (γ * φ_L) * Real.exp (Λ * (1 - γ)))) +
         ((∫ x : ℝ, cutoffCosh Λ x * fR x) -
            ((1 / L) * Real.sin φ_R / (2 * Real.sin u) - (1 / L) * (γ / (Real.pi * (γ - 1))) *
              Real.tan (Real.pi * γ) * Real.sin (γ * φ_R) * Real.exp (Λ * (1 - γ))))) := by
    rw [midGapDiffEnergyLiteral_def]
    change -|m₀| * L * (∫ α : ℝ, cutoffCosh Λ α * (fL α + fR α)) - _ = _
    rw [hint, uvVacuumOffset_def, boundStateEnergy_def, boundStateEnergy_def,
      solitonMass_of_ne hu2.ne]
    dsimp only [γ]
    field_simp [hL]
    ring
  rw [hdiff, abs_mul, abs_neg, abs_mul, abs_abs]
  have htri := abs_add_le
    ((∫ x : ℝ, cutoffCosh Λ x * fL x) -
      ((1 / L) * Real.sin φ_L / (2 * Real.sin u) - (1 / L) * (γ / (Real.pi * (γ - 1))) *
        Real.tan (Real.pi * γ) * Real.sin (γ * φ_L) * Real.exp (Λ * (1 - γ))))
    ((∫ x : ℝ, cutoffCosh Λ x * fR x) -
      ((1 / L) * Real.sin φ_R / (2 * Real.sin u) - (1 / L) * (γ / (Real.pi * (γ - 1))) *
        Real.tan (Real.pi * γ) * Real.sin (γ * φ_R) * Real.exp (Λ * (1 - γ))))
  have hsum_le : |m₀| * |L| * |((∫ x : ℝ, cutoffCosh Λ x * fL x) - _) +
        ((∫ x : ℝ, cutoffCosh Λ x * fR x) - _)| ≤
      |m₀| * |L| * (KL * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) +
        KR * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))) :=
    mul_le_mul_of_nonneg_left (le_trans htri (add_le_add (hbdL Λ hΛ) (hbdR Λ hΛ))) (by positivity)
  linarith

/-- Quantitative strip-contour bound for `midGapDiffEnergyRenorm`:
`|midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ - (m_L + m_R)| ≤ K * |m₀| * (e^{-Λ} + e^{Λ(1 - η)})`. -/
theorem abs_midGapDiffEnergyRenorm_sub_le {u L φ_L φ_R : ℝ} (hu1 : Real.pi / 3 < u)
    (hu2 : u < Real.pi / 2) (hL_I : InRegionI u φ_L) (hR_I : InRegionI u φ_R) (hL : L ≠ 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m₀ Λ : ℝ), 0 ≤ Λ →
      |midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ -
        (boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
         boundStateEnergy (solitonMass m₀ u Λ) u φ_R)| ≤
        K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  obtain ⟨K, hK, hbd⟩ := abs_midGapDiffEnergyLiteral_sub_le hu1 hu2 hL_I hR_I hL
  refine ⟨K, hK, fun m₀ Λ hΛ ↦ ?_⟩
  rw [midGapDiffEnergyRenorm_def, show midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ -
      uvVacuumOffset m₀ u φ_L φ_R -
      (boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
       boundStateEnergy (solitonMass m₀ u Λ) u φ_R) =
    midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ -
      (uvVacuumOffset m₀ u φ_L φ_R +
        (boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
         boundStateEnergy (solitonMass m₀ u Λ) u φ_R)) by ring]
  exact hbd m₀ Λ hΛ

/-- Disproof showing `midGapDiffEnergyLiteral` (`PRB.tex:924`) retains the nonzero UV vacuum offset
`uvVacuumOffset m₀ u φ_L φ_R` whenever `m₀ ≠ 0` and `sin φ_L + sin φ_R ≠ 0`, so Eq. (\ref{diffen})
(`E_{|+1⟩} - E_{|-1⟩} = m_L + m_R`) fails at fixed `m₀` for all sufficiently large `Λ` unless
`uvVacuumOffset` is subtracted. -/
theorem midGapDiffEnergyLiteral_ne_of_large_cutoff {m₀ u L φ_L φ_R : ℝ} (hm₀ : m₀ ≠ 0)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φ_L) (hR_I : InRegionI u φ_R) (hL : L ≠ 0)
    (hsin : Real.sin φ_L + Real.sin φ_R ≠ 0) :
    ∃ Λ₀ : ℝ, ∀ Λ : ℝ, Λ₀ ≤ Λ →
      midGapDiffEnergyLiteral m₀ u L φ_L φ_R Λ ≠
        boundStateEnergy (solitonMass m₀ u Λ) u φ_L +
          boundStateEnergy (solitonMass m₀ u Λ) u φ_R := by
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  obtain ⟨K, _, hbd⟩ := abs_midGapDiffEnergyLiteral_sub_le hu1 hu2 hL_I hR_I hL
  let γ : ℝ := scalingGamma u
  let η : ℝ := (γ + 3 / 2) / 2
  have hγ1 : 1 < γ := (scalingGamma_mem_Ioo hu1 hu2).1
  have herr_tend : Tendsto (fun Λ : ℝ ↦ K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Λ : ℝ ↦ Real.exp (-Λ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun Λ : ℝ ↦ Real.exp (Λ * (1 - η))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.atTop_mul_const_of_neg (by dsimp [η]; linarith) tendsto_id)
    simpa using tendsto_const_nhds.mul (h1.add h2)
  have huv_pos : 0 < |uvVacuumOffset m₀ u φ_L φ_R| := by
    have hden_pos : 0 < 2 * Real.sin u :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hu0 hupi)
    rw [uvVacuumOffset_def, abs_div, abs_mul, abs_neg, abs_abs, abs_of_pos hden_pos]
    exact div_pos (mul_pos (abs_pos.mpr hm₀) (abs_pos.mpr hsin)) hden_pos
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.mp (herr_tend (Iio_mem_nhds huv_pos))
  refine ⟨max 0 Λ₁, fun Λ hΛ heq ↦ ?_⟩
  have h0Λ : 0 ≤ Λ := le_trans (le_max_left _ _) hΛ
  have h1Λ : Λ₁ ≤ Λ := le_trans (le_max_right _ _) hΛ
  have hspec := hbd m₀ Λ h0Λ
  rw [heq, sub_add_cancel_right, abs_neg] at hspec
  change |uvVacuumOffset m₀ u φ_L φ_R| ≤
    K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) at hspec
  have hlt : K * |m₀| * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) <
      |uvVacuumOffset m₀ u φ_L φ_R| := hΛ₁ Λ h1Λ
  linarith

/-- Fixed-`m` RG convergence of `midGapDiffEnergyRenorm` to `m_L + m_R` (Eq. (\ref{diffen})). -/
theorem tendsto_midGapDiffEnergyRenorm_rg {m u L φ_L φ_R : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φ_L) (hR_I : InRegionI u φ_R) (hL : L ≠ 0) :
    Tendsto (fun Λ : ℝ ↦
        midGapDiffEnergyRenorm (bareMassOfSolitonMass m u Λ) u L φ_L φ_R Λ)
      atTop (𝓝 (boundStateEnergy m u φ_L + boundStateEnergy m u φ_R)) := by
  obtain ⟨K, _, hbd⟩ := abs_midGapDiffEnergyRenorm_sub_le hu1 hu2 hL_I hR_I hL
  refine tendsto_of_bareMass_error m u hu1 hu2 (K := K) (Λ₀ := 0) fun Λ hΛ ↦ ?_
  have hm0_pos := bareMassOfSolitonMass_pos hm hu1 hu2 (Λ := Λ)
  have hspec := hbd (bareMassOfSolitonMass m u Λ) Λ hΛ
  rwa [solitonMass_bareMassOfSolitonMass hm hu1 hu2, abs_of_pos hm0_pos] at hspec

/-- Bethe-integral energy of a mid-gap state relative to `|-1⟩`:
* `|-1⟩ ↦ 0`,
* `|0⟩_L ↦ (E_{|+1⟩} - E_{|-1⟩})_{renorm} + E_{φ_R}` (adding right boundary string to `|+1⟩`),
* `|0⟩_R ↦ (E_{|+1⟩} - E_{|-1⟩})_{renorm} + E_{φ_L}` (adding left boundary string to `|+1⟩`),
* `|+1⟩ ↦ (E_{|+1⟩} - E_{|-1⟩})_{renorm}`. -/
@[expose] def midGapBetheRelEnergy (m₀ u L φ_L φ_R Λ : ℝ) : MidGapState → ℝ
  | .ketNegOne => 0
  | .ketZeroL =>
      midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ + boundStateAsymptoticEnergy m₀ u L φ_R Λ
  | .ketZeroR =>
      midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ + boundStateAsymptoticEnergy m₀ u L φ_L Λ
  | .ketPosOne => midGapDiffEnergyRenorm m₀ u L φ_L φ_R Λ

/-- Full four-state mid-gap spectrum convergence (Eq. (\ref{MSenergies}), `PRB.tex:927`–`939`,
`1085`–`1091`): for every `s : MidGapState`, the Bethe-integral energy `midGapBetheRelEnergy`
converges in the physical RG limit `Λ → +∞` (`m₀ = bareMassOfSolitonMass m u Λ`) to
`s.relEnergy m u φ_L φ_R` across all four sub-phases `A₁`–`A₄`. -/
theorem tendsto_midGapBetheRelEnergy_rg {m u L φ_L φ_R : ℝ} (hm : 0 < m)
    (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    (hL_I : InRegionI u φ_L) (hR_I : InRegionI u φ_R) (hL : L ≠ 0) (s : MidGapState) :
    Tendsto (fun Λ : ℝ ↦
        midGapBetheRelEnergy (bareMassOfSolitonMass m u Λ) u L φ_L φ_R Λ s)
      atTop (𝓝 (s.relEnergy m u φ_L φ_R)) := by
  have hdiff := tendsto_midGapDiffEnergyRenorm_rg hm hu1 hu2 hL_I hR_I hL
  have hbsL := tendsto_boundStateAsymptoticEnergy_rg hm hu1 hu2 hL_I hL
  have hbsR := tendsto_boundStateAsymptoticEnergy_rg hm hu1 hu2 hR_I hL
  cases s with
  | ketNegOne => simp [midGapBetheRelEnergy]
  | ketZeroL =>
      simpa [midGapBetheRelEnergy, show (boundStateEnergy m u φ_L + boundStateEnergy m u φ_R) +
        (-boundStateEnergy m u φ_R) = boundStateEnergy m u φ_L by ring] using hdiff.add hbsR
  | ketZeroR =>
      simpa [midGapBetheRelEnergy, show (boundStateEnergy m u φ_L + boundStateEnergy m u φ_R) +
        (-boundStateEnergy m u φ_L) = boundStateEnergy m u φ_R by ring] using hdiff.add hbsL
  | ketPosOne => simpa [midGapBetheRelEnergy] using hdiff

end Papers.arxiv_2506_19771

end
