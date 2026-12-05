module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Ian P. Roberts, Wonjae Shin,
   "Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow
   Beamforming", arXiv:2512.22828 (v1), https://arxiv.org/abs/2512.22828v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22828.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# System Model and Angle-Dependent Doppler Geometry (`arXiv:2512.22828v1`, Section II)

This module proves the field-of-view properties, Euclidean satellite-user-Earth triangle
law-of-sines relations, angle-dependent Doppler projection identity, JPTA passband delay-phase
factorization, Nyquist sampling bounds for `simLink`, and Subsection II-A sign-convention
counterexamples from Section II of Park, Roberts, and Shin (`arXiv:2512.22828v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22828.zero_mem_fov`, `Papers.arxiv_2512_22828.neg_mem_fov_iff`,
  `Papers.arxiv_2512_22828.abs_sin_le_cos_of_mem_fov`,
  `Papers.arxiv_2512_22828.sin_strictMonoOn_fov`, `Papers.arxiv_2512_22828.sin_injOn_fov`:
  Symmetry, sine bounds, and strict monotonicity over `fov β`.
- `Papers.arxiv_2512_22828.dopplerCoeff_pos`, `Papers.arxiv_2512_22828.abs_dopplerFreq_le`,
  `Papers.arxiv_2512_22828.dopplerFreq_strictAntiOn_fov`,
  `Papers.arxiv_2512_22828.dopplerFreq_injOn_fov`: Positivity, envelope bound, and injectivity
  of the angle-dependent Doppler shift.
- `Papers.arxiv_2512_22828.slant_eq_dist`, `Papers.arxiv_2512_22828.slant_mul_sin_theta`,
  `Papers.arxiv_2512_22828.sin_psi_div_slant`, `Papers.arxiv_2512_22828.sin_sub_div_radius`,
  `Papers.arxiv_2512_22828.doppler_cosine_projection`,
  `Papers.arxiv_2512_22828.doppler_from_geometry`: Euclidean triangle identities and geometric
  derivation of `f_D(θ) = -α sin θ`.
- `Papers.arxiv_2512_22828.norm_arrayResponse_entry`,
  `Papers.arxiv_2512_22828.normSq_arrayResponse`,
  `Papers.arxiv_2512_22828.star_jptaBeamformer_apply`,
  `Papers.arxiv_2512_22828.jptaBeamformer_add_two_pi`,
  `Papers.arxiv_2512_22828.jpta_passband_element_eq`: ULA norm, JPTA periodicity, and passband
  delay-phase identity.
- `Papers.arxiv_2512_22828.simLink_dopplerCoeff_div_fc`,
  `Papers.arxiv_2512_22828.simLink_nyquist`, `Papers.arxiv_2512_22828.simLink_nyquist_fov`,
  `Papers.arxiv_2512_22828.simLink_abs_dopplerFreq_lt_half_fs`: Benchmark Doppler ratio and
  Nyquist sampling inequalities.
- `Papers.arxiv_2512_22828.source_sine_law_counterexample`,
  `Papers.arxiv_2512_22828.source_doppler_projection_counterexample`: Counterexamples on
  `leoThirtyDegGeometry` and `simLink` for the `ψ - θ` vs. `θ - ψ` sign discrepancy.

## Source correspondence

- Section II, field of view `\boldsymbol{\Psi}`: `zero_mem_fov` through
  `sin_sq_le_cos_sq_of_mem_fov`.
- Section II, Eqs. (1)–(3): `norm_arrayResponse_entry`,
  `normSq_arrayResponse`, `star_jptaBeamformer_apply`, `jptaBeamformer_add_two_pi`,
  `jptaBeamformer_add_int_mul_two_pi`, `jpta_passband_element_eq`.
- Subsection II-A, Eqs. (4)–(7) and Fig. 2 (`Doppler_Geometry.png`):
  `slant_eq_dist`, `slant_mul_sin_theta`, `sin_psi_div_slant`, `sin_sub_div_radius`,
  `doppler_cosine_projection`, `doppler_from_geometry`.
- Section V Nyquist sampling check: `simLink_dopplerCoeff_div_fc`, `simLink_nyquist`,
  `simLink_nyquist_fov`, `simLink_abs_dopplerFreq_lt_half_fs`.

## Formalization Notes

- Subsection II-A (`arXiv:2512.22828v1`), intermediate Doppler and law-of-sines expressions
  `\label{Basic Doppler Formula}` and `\label{Sine law}` (and the interior angle label in
  `Fig_arXiv/Doppler_Geometry.png`): the compiled preprint writes `\psi - \theta` in place of
  `\theta - \psi`. Because the satellite orbital radius `r_E + a_sat` exceeds Earth's radius `r_E`
  (`a_sat > 0`), for off-boresight angles `0 < \theta < \pi / 2` one has `\theta > \psi`, so the
  interior angle at the satellite in triangle `SUO` is `\theta - \psi` and
  `\sin(\psi - \theta) / r_E = -\sin\psi / d` rather than `+\sin\psi / d`. Replacing `\psi - \theta`
  with `\theta - \psi` (`sin_sub_div_radius`, `doppler_cosine_projection`, `doppler_from_geometry`)
  yields the paper's target Doppler equation `\label{Doppler equation}` (`f_D(\theta) = -\alpha
  \sin\theta`). Counterexamples on `leoThirtyDegGeometry` and `simLink` are proved in
  `source_sine_law_counterexample` and `source_doppler_projection_counterexample`.
-/

public section

namespace Papers.arxiv_2512_22828

noncomputable section

/-- Boresight angle `0` lies in the field of view whenever `β ≤ π / 2`. -/
theorem zero_mem_fov {beta : ℝ} (hbeta : beta ≤ Real.pi / 2) : 0 ∈ fov beta := by
  rw [mem_fov_iff]
  constructor <;> linarith

/-- Membership in the field of view is invariant under angle negation. -/
theorem neg_mem_fov_iff {beta θ : ℝ} : -θ ∈ fov beta ↔ θ ∈ fov beta := by
  rw [mem_fov_iff, mem_fov_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For nonnegative minimum elevation `β`, the field of view is contained in `[-π / 2, π / 2]`. -/
theorem fov_subset_Icc {beta : ℝ} (hbeta : 0 ≤ beta) :
    fov beta ⊆ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
  intro θ hθ
  rw [mem_fov_iff] at hθ
  rw [Set.mem_Icc]
  constructor <;> linarith

/-- Over the field of view with `0 ≤ β`, `|sin θ|` is bounded above by `cos β`. -/
theorem abs_sin_le_cos_of_mem_fov {beta θ : ℝ} (hbeta : 0 ≤ beta) (hθ : θ ∈ fov beta) :
    |Real.sin θ| ≤ Real.cos beta := by
  rw [mem_fov_iff] at hθ
  have hle : beta ≤ Real.pi / 2 := by linarith
  have hθ_icc : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hupper_icc : Real.pi / 2 - beta ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hlower_icc : -Real.pi / 2 + beta ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hmono := Real.strictMonoOn_sin.monotoneOn
  have hsin_le : Real.sin θ ≤ Real.cos beta := by
    have h1 := hmono hθ_icc hupper_icc hθ.2
    rwa [Real.sin_pi_div_two_sub] at h1
  have hneg_le_sin : -Real.cos beta ≤ Real.sin θ := by
    have h1 := hmono hlower_icc hθ_icc hθ.1
    have h2 : Real.sin (-Real.pi / 2 + beta) = -Real.cos beta := by
      have heq : -Real.pi / 2 + beta = -(Real.pi / 2 - beta) := by ring
      rw [heq, Real.sin_neg, Real.sin_pi_div_two_sub]
    linarith
  exact abs_le.mpr ⟨hneg_le_sin, hsin_le⟩

/-- Sine is strictly increasing on the field of view when `0 ≤ β`. -/
theorem sin_strictMonoOn_fov {beta : ℝ} (hbeta : 0 ≤ beta) :
    StrictMonoOn Real.sin (fov beta) := by
  have hsub : fov beta ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro θ hθ
    have h := fov_subset_Icc hbeta hθ
    rwa [Set.mem_Icc, show -Real.pi / 2 = -(Real.pi / 2) by ring] at h
  exact Real.strictMonoOn_sin.mono hsub

/-- Sine is injective on the field of view when `0 ≤ β`. -/
theorem sin_injOn_fov {beta : ℝ} (hbeta : 0 ≤ beta) :
    Set.InjOn Real.sin (fov beta) :=
  (sin_strictMonoOn_fov hbeta).injOn

/-- Over the field of view with `0 ≤ β`, `sin² θ ≤ cos² β`. -/
theorem sin_sq_le_cos_sq_of_mem_fov {beta θ : ℝ} (hbeta : 0 ≤ beta) (hθ : θ ∈ fov beta) :
    Real.sin θ ^ 2 ≤ Real.cos beta ^ 2 := by
  have habs := abs_sin_le_cos_of_mem_fov hbeta hθ
  nlinarith [abs_nonneg (Real.sin θ), sq_abs (Real.sin θ)]

/-- Positivity of the Doppler scale factor `α` under physical link parameters. -/
theorem dopplerCoeff_pos (p : SatelliteLink) : 0 < dopplerCoeff p := by
  rw [dopplerCoeff_def]
  exact div_pos
    (mul_pos (mul_pos p.f_p_pos p.v_sat_pos) p.r_E_pos)
    (mul_pos p.c_pos (add_pos p.r_E_pos p.a_sat_pos))

/-- Magnitude bound `|f_D(θ)| ≤ α cos β` for angles `θ` inside the field of view. -/
theorem abs_dopplerFreq_le (p : SatelliteLink) {θ : ℝ} (hθ : θ ∈ fov p.beta) :
    |dopplerFreq p θ| ≤ dopplerCoeff p * Real.cos p.beta := by
  rw [dopplerFreq_def, abs_mul, abs_neg, abs_of_pos (dopplerCoeff_pos p)]
  exact mul_le_mul_of_nonneg_left
    (abs_sin_le_cos_of_mem_fov p.beta_nonneg hθ)
    (dopplerCoeff_pos p).le

/-- Doppler frequency is strictly decreasing on the field of view. -/
theorem dopplerFreq_strictAntiOn_fov (p : SatelliteLink) :
    StrictAntiOn (dopplerFreq p) (fov p.beta) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have hsin := sin_strictMonoOn_fov p.beta_nonneg h₁ h₂ hlt
  rw [dopplerFreq_def, dopplerFreq_def]
  exact mul_lt_mul_of_neg_left hsin (neg_lt_zero.mpr (dopplerCoeff_pos p))

/-- Distinct angles in the field of view induce distinct Doppler frequencies. -/
theorem dopplerFreq_injOn_fov (p : SatelliteLink) :
    Set.InjOn (dopplerFreq p) (fov p.beta) :=
  (dopplerFreq_strictAntiOn_fov p).injOn

/-- Consistency of the slant range `d` with the Euclidean distance `dist U S` in `ℝ²`. -/
theorem slant_eq_dist (g : SatelliteGeometry) : g.d = dist g.U g.S := by
  have hd_ne : g.d ≠ 0 := g.d_pos.ne'
  have htrig : Real.sin g.θ ^ 2 + Real.cos g.θ ^ 2 = 1 := Real.sin_sq_add_cos_sq g.θ
  rw [g.sin_theta_eq, g.cos_theta_eq] at htrig
  have hsq_coord :
      ((g.r_E + g.a_sat) * Real.sin g.ψ) ^ 2 +
        ((g.r_E + g.a_sat) * Real.cos g.ψ - g.r_E) ^ 2 = g.d ^ 2 := by
    field_simp [hd_ne] at htrig
    linarith
  have hdist_sq : dist g.U g.S ^ 2 = g.d ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, g.U_eq, g.S_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    linarith
  have hdist_nonneg : 0 ≤ dist g.U g.S := dist_nonneg
  nlinarith [g.d_pos]

/-- Horizontal projection identity `d sin θ = (r_E + a_sat) sin ψ` in triangle `SUO`. -/
theorem slant_mul_sin_theta (g : SatelliteGeometry) :
    g.d * Real.sin g.θ = (g.r_E + g.a_sat) * Real.sin g.ψ := by
  rw [g.sin_theta_eq, mul_div_cancel₀ _ g.d_pos.ne']

/-- Law-of-sines ratio `sin ψ / d = sin θ / (r_E + a_sat)` in triangle `SUO`. -/
theorem sin_psi_div_slant (g : SatelliteGeometry) :
    Real.sin g.ψ / g.d = Real.sin g.θ / (g.r_E + g.a_sat) := by
  have hden : g.r_E + g.a_sat ≠ 0 := (add_pos g.r_E_pos g.a_sat_pos).ne'
  rw [div_eq_div_iff g.d_pos.ne' hden]
  linarith [slant_mul_sin_theta g]

/-- Law of sines relating the interior angle `θ - ψ` at the satellite to `r_E`, `ψ`, and `d`. -/
theorem sin_sub_div_radius (g : SatelliteGeometry) :
    Real.sin (g.θ - g.ψ) / g.r_E = Real.sin g.ψ / g.d := by
  rw [Real.sin_sub, g.sin_theta_eq, g.cos_theta_eq]
  field_simp [g.r_E_pos.ne', g.d_pos.ne']
  ring

/-- Velocity-projection identity
`(f_p v_sat / c) cos(π / 2 + (θ - ψ)) = -(f_p v_sat / c) sin(θ - ψ)`. -/
theorem doppler_cosine_projection (f_p v_sat c θ ψ : ℝ) :
    (f_p * v_sat / c) * Real.cos (Real.pi / 2 + (θ - ψ)) =
      -(f_p * v_sat / c) * Real.sin (θ - ψ) := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Equivalence of the geometric velocity-projection Doppler formula and `dopplerFreq p g.θ`. -/
theorem doppler_from_geometry (p : SatelliteLink) (g : SatelliteGeometry)
    (hr : g.r_E = p.r_E) (ha : g.a_sat = p.a_sat) :
    (p.f_p * p.v_sat / p.c) * Real.cos (Real.pi / 2 + (g.θ - g.ψ)) =
      dopplerFreq p g.θ := by
  rw [doppler_cosine_projection]
  have hsine : Real.sin (g.θ - g.ψ) / g.r_E = Real.sin g.θ / (g.r_E + g.a_sat) :=
    (sin_sub_div_radius g).trans (sin_psi_div_slant g)
  have hsin_sub : Real.sin (g.θ - g.ψ) = p.r_E * Real.sin g.θ / (p.r_E + p.a_sat) := by
    have hr_ne : g.r_E ≠ 0 := g.r_E_pos.ne'
    have h1 : Real.sin (g.θ - g.ψ) = g.r_E * Real.sin g.θ / (g.r_E + g.a_sat) := by
      field_simp [hr_ne] at hsine ⊢
      linarith
    simpa [hr, ha] using h1
  rw [hsin_sub, dopplerFreq_def, dopplerCoeff_def]
  have hc_ne : p.c ≠ 0 := p.c_pos.ne'
  have hden_ne : p.r_E + p.a_sat ≠ 0 := (add_pos p.r_E_pos p.a_sat_pos).ne'
  field_simp [hc_ne, hden_ne]

/-- Each entry of the array steering vector has unit complex modulus. -/
theorem norm_arrayResponse_entry (N : ℕ) (f_c f θ : ℝ) (n : Fin N) :
    ‖arrayResponse N f_c f θ n‖ = 1 := by
  rw [arrayResponse_apply]
  have hexp :
      -Complex.I * Real.pi * (f / f_c) * ((n : ℕ) : ℝ) * Real.sin θ =
        ((-Real.pi * (f / f_c) * (n : ℕ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The squared Euclidean norm of the `N`-element array steering vector equals `N`. -/
theorem normSq_arrayResponse (N : ℕ) (f_c f θ : ℝ) :
    ∑ n : Fin N, ‖arrayResponse N f_c f θ n‖ ^ 2 = N := by
  simp only [norm_arrayResponse_entry, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Conjugate entry of the JPTA beamformer: `star (w(f, τ, φ)_n) = exp(j n (φ - 2π f τ))`. -/
theorem star_jptaBeamformer_apply (N : ℕ) (f τ φ : ℝ) (n : Fin N) :
    star (jptaBeamformer N f τ φ n) =
      Complex.exp (Complex.I * ((n : ℕ) : ℝ) * (φ - 2 * Real.pi * f * τ)) := by
  rw [jptaBeamformer_apply]
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_sub, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  ring

/-- Periodicity of the JPTA beamformer under adding `2π` to the progressive phase shift `φ`. -/
theorem jptaBeamformer_add_two_pi (N : ℕ) (f τ φ : ℝ) :
    jptaBeamformer N f τ (φ + 2 * Real.pi) = jptaBeamformer N f τ φ := by
  ext n
  simp only [jptaBeamformer_apply]
  have hexp :
      -Complex.I * (((n : ℕ) : ℝ) : ℂ) * (((φ + 2 * Real.pi : ℝ) : ℂ) - 2 * Real.pi * f * τ) =
        -Complex.I * (((n : ℕ) : ℝ) : ℂ) * (φ - 2 * Real.pi * f * τ) +
          (((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of the JPTA beamformer under shifting `φ` by an integer multiple of `2π`. -/
theorem jptaBeamformer_add_int_mul_two_pi (N : ℕ) (f τ φ : ℝ) (γ : ℤ) :
    jptaBeamformer N f τ (φ + 2 * γ * Real.pi) = jptaBeamformer N f τ φ := by
  ext n
  simp only [jptaBeamformer_apply]
  have hexp :
      -Complex.I * (((n : ℕ) : ℝ) : ℂ) *
          (((φ + 2 * (γ : ℝ) * Real.pi : ℝ) : ℂ) - 2 * Real.pi * f * τ) =
        -Complex.I * (((n : ℕ) : ℝ) : ℂ) * (φ - 2 * Real.pi * f * τ) +
          (((-(n : ℤ) * γ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Algebraic JPTA passband identity at element `n`: applying true time delay `n τ` and phase shift
`n φ` to the noiseless received passband signal produces the frequency-dependent JPTA response
`exp(j n (φ - 2π (f_p + f_D(θ_k)) τ))` on each satellite component. -/
theorem jpta_passband_element_eq (p : SatelliteLink) {K : ℕ} (g : Fin K → ℝ → ℂ)
    (θ : Fin K → ℝ) (x : Fin K → ℂ) (τ φ t : ℝ) (n : Fin p.N) :
    Complex.re (∑ k : Fin K, channelVec p (g k) (θ k) n * x k *
      Complex.exp (Complex.I * 2 * Real.pi * (p.f_p + dopplerFreq p (θ k)) *
        (t - (n : ℕ) * τ)) *
      Complex.exp (Complex.I * (n : ℕ) * φ)) =
    Complex.re (∑ k : Fin K, channelVec p (g k) (θ k) n * x k *
      Complex.exp (Complex.I * (n : ℕ) *
        (φ - 2 * Real.pi * (p.f_p + dopplerFreq p (θ k)) * τ)) *
      Complex.exp (Complex.I * 2 * Real.pi * (p.f_p + dopplerFreq p (θ k)) * t)) := by
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (channelVec p (g k) (θ k) n * x k),
    mul_assoc (channelVec p (g k) (θ k) n * x k),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

/-- Exact rational ratio `dopplerCoeff simLink / simLink.f_c = 16175969 / 687100000000`. -/
theorem simLink_dopplerCoeff_div_fc :
    dopplerCoeff simLink / simLink.f_c = 16175969 / 687100000000 := by
  rw [dopplerCoeff_def]
  simp only [simLink_f_c, simLink_f_p, simLink_c, simLink_r_E, simLink_a_sat, simLink_v_sat]
  norm_num

/-- Verification of the strict Nyquist sampling condition `2 α < f_s` on `simLink`. -/
theorem simLink_nyquist : 2 * dopplerCoeff simLink < simLink.f_s := by
  have hα : dopplerCoeff simLink = (16175969 / 687100000000 : ℝ) * 20e9 := by
    rw [← div_mul_cancel₀ (dopplerCoeff simLink) simLink.f_c_pos.ne',
      simLink_dopplerCoeff_div_fc, simLink_f_c]
  rw [simLink_f_s, hα]
  norm_num

/-- Verification of the field-of-view Nyquist condition `2 α cos β < f_s` on `simLink`. -/
theorem simLink_nyquist_fov :
    2 * dopplerCoeff simLink * Real.cos simLink.beta < simLink.f_s := by
  have hpos : 0 < 2 * dopplerCoeff simLink := mul_pos zero_lt_two (dopplerCoeff_pos simLink)
  have hle : 2 * dopplerCoeff simLink * Real.cos simLink.beta ≤ 2 * dopplerCoeff simLink :=
    mul_le_of_le_one_right hpos.le (Real.cos_le_one _)
  exact lt_of_le_of_lt hle simLink_nyquist

/-- Every Doppler frequency `f_D(θ)` on `simLink` satisfies `|f_D(θ)| < f_s / 2`. -/
theorem simLink_abs_dopplerFreq_lt_half_fs (θ : ℝ) :
    |dopplerFreq simLink θ| < simLink.f_s / 2 := by
  rw [dopplerFreq_def, abs_mul, abs_neg, abs_of_pos (dopplerCoeff_pos simLink)]
  have hle := mul_le_of_le_one_right (dopplerCoeff_pos simLink).le (Real.abs_sin_le_one θ)
  linarith [simLink_nyquist]

/-- Counterexample showing that writing `ψ - θ` in the law of sines reverses the sign on
`leoThirtyDegGeometry`. -/
theorem source_sine_law_counterexample :
    let g := leoThirtyDegGeometry
    Real.sin (g.ψ - g.θ) / g.r_E ≠ Real.sin g.ψ / g.d := by
  intro g h
  have hpos : 0 < Real.sin g.ψ / g.d := by
    rw [sin_psi_div_slant]
    have hsin : Real.sin g.θ = 1 / 2 := by
      rw [show g.θ = Real.pi / 6 from leoThirtyDegGeometry_theta]
      exact Real.sin_pi_div_six
    have hden : 0 < g.r_E + g.a_sat := add_pos g.r_E_pos g.a_sat_pos
    rw [hsin]
    positivity
  have hneg : Real.sin (g.ψ - g.θ) / g.r_E = -(Real.sin g.ψ / g.d) := by
    rw [show g.ψ - g.θ = -(g.θ - g.ψ) by ring, Real.sin_neg, neg_div, sin_sub_div_radius]
  linarith

/-- Counterexample showing that writing `ψ - θ` in the velocity-projection cosine formula gives the
opposite sign from `dopplerFreq simLink g.θ` on `leoThirtyDegGeometry`. -/
theorem source_doppler_projection_counterexample :
    let g := leoThirtyDegGeometry
    (simLink.f_p * simLink.v_sat / simLink.c) *
      Real.cos (Real.pi / 2 + (g.ψ - g.θ)) ≠ dopplerFreq simLink g.θ := by
  intro g h
  have hr : g.r_E = simLink.r_E := by simp [g]
  have ha : g.a_sat = simLink.a_sat := by simp [g]
  have hrep := doppler_from_geometry simLink g hr ha
  have hopp :
      (simLink.f_p * simLink.v_sat / simLink.c) *
        Real.cos (Real.pi / 2 + (g.ψ - g.θ)) = -dopplerFreq simLink g.θ := by
    rw [← hrep]
    have hcos :
        Real.cos (Real.pi / 2 + (g.ψ - g.θ)) =
          -Real.cos (Real.pi / 2 + (g.θ - g.ψ)) := by
      rw [Real.cos_add, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        show g.ψ - g.θ = -(g.θ - g.ψ) by ring, Real.sin_neg]
      ring
    rw [hcos]
    ring
  have hdop_neg : dopplerFreq simLink g.θ < 0 := by
    rw [dopplerFreq_def]
    have hsin : Real.sin g.θ = 1 / 2 := by
      rw [show g.θ = Real.pi / 6 from leoThirtyDegGeometry_theta]
      exact Real.sin_pi_div_six
    have hcoeff := dopplerCoeff_pos simLink
    rw [hsin]
    nlinarith
  linarith

end

end Papers.arxiv_2512_22828

end
