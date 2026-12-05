module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Papers.arxiv_2504_00268.KBMAveraging
public import Papers.arxiv_2504_00268.PoincareOscillator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Return-Map Asymptotic and Difference Expansions for the Perturbed Oscillator

Establishes the uniform third-order asymptotic expansion and variational difference expansion for
the clamped polar Poincaré return map of the perturbed planar oscillator `\eqref{varsigma2}` in
`arXiv:2504.00268`, building on `PoincareOscillator`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2504_00268.poincareReturnMap_oscillator_asymptotic`: uniform trajectory bounds
  and third-order asymptotic expansion for `ODE.poincareReturnMap` of the clamped polar oscillator.
* `Papers.arxiv_2504_00268.poincareReturnMap_oscillator_diff_asymptotic`: uniform third-order
  difference expansion of `P r₂ - P r₁` with $O(\varepsilon^3 |r₂ - r₁|)$ error.
* `Papers.arxiv_2504_00268.choose_radial_deriv`: extracts a radial derivative function on an
  annular interval from pointwise existence and uniform bounds.
* `Papers.arxiv_2504_00268.abs_q3Integral_le`: uniform bound on the cubic phase-shift integral
  `q3Integral G₃ δ` over `δ ∈ [δ_min, δ_max]` and `‖G₃‖ ≤ M₃`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{varsigma2}`, `\label{3rdLC}`): return-map asymptotic expansion and
    variational difference estimate supporting fixed-point contraction/expansion.
-/

public section

open Filter Function intervalIntegral Matrix Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2504_00268

/-! ### 1. Algebraic Helpers and Return-Map Asymptotic Wrapper -/

private lemma abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma abs_add_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_sub_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

private lemma abs_pow_le_pow {a A : ℝ} (ha : |a| ≤ A) (n : ℕ) : |a ^ n| ≤ A ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha n

private lemma abs_div_le_div {a b A B : ℝ} (hB : 0 < B) (ha : |a| ≤ A) (hb : B ≤ b) :
    |a / b| ≤ A / B := by
  rw [abs_div, abs_of_pos (hB.trans_le hb)]
  exact (div_le_div_of_nonneg_right ha (hB.le.trans hb)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans ha) hB hb)

/-- Extracts a global radial derivative function `dE φ s` on `s ∈ [a, b]` from pointwise existence
and uniform upper bounds. -/
lemma choose_radial_deriv {E : ℝ → ℝ → ℝ} {a b B : ℝ}
    (h : ∀ φ, ∀ s ∈ Icc a b,
      ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧ |dE| ≤ B) :
    ∃ dE : ℝ → ℝ → ℝ,
      (∀ φ, ∀ s ∈ Icc a b, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) (dE φ s) s) ∧
      (∀ φ, ∀ s ∈ Icc a b, |dE φ s| ≤ B) := by
  classical
  refine ⟨fun φ s ↦ if hs : s ∈ Icc a b then (h φ s hs).choose else 0, fun φ s hs ↦ ?_,
    fun φ s hs ↦ ?_⟩
  · dsimp only; split_ifs; exact (h φ s hs).choose_spec.1
  · dsimp only; split_ifs; exact (h φ s hs).choose_spec.2

/-- Uniform upper bound on the cubic phase-shift integral `q3Integral G₃ δ` for
`δ ∈ [δ_min, δ_max]` and `‖G₃‖ ≤ M₃`. -/
lemma abs_q3Integral_le {δ_min δ_max M₃ δ : ℝ} {G₃ : Fin 4 → ℝ}
    (hδ_min : 0 < δ_min) (hδ : δ ∈ Icc δ_min δ_max) (hG₃ : ‖G₃‖ ≤ M₃) :
    |q3Integral G₃ δ| ≤
      δ_max * ((M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)) := by
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set K_R := (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg G₃).trans hG₃
  have hδmax : 0 < δ_max := hδ0.trans_le hδ.2
  have hKR : 0 ≤ K_R := by positivity
  rw [q3Integral_apply, abs_mul, abs_of_pos (one_div_pos.mpr h2pi)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun φ ↦ (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ)
    (C := δ_max * K_R) (fun φ _ ↦ by
      rw [Real.norm_eq_abs]
      have h1 := abs_cubicPolar_le hδ_min hδ hG₃ φ
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hδ0), one_div_mul_eq_div, div_le_iff₀ hδ0] at h1
      have h1' : |G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)| ≤ δ_max * K_R :=
        h1.trans ((mul_le_mul_of_nonneg_left hδ.2 hKR).trans_eq (mul_comm _ _))
      exact (abs_mul_le_mul h1' (abs_cos_le_one φ)).trans_eq (mul_one _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi.le] at hnorm
  calc 1 / (2 * π) * |∫ φ in (0 : ℝ)..(2 * π),
        (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ)) * cos φ|
    _ ≤ 1 / (2 * π) * (δ_max * K_R * (2 * π)) :=
        mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr h2pi.le)
    _ = δ_max * K_R := by field_simp [pi_ne_zero]

private lemma abs_oscillatorPert_tail_diff_le {l u τ δ K_R K_S C_E' : ℝ}
    {G₃ : Fin 4 → ℝ} {E dE : ℝ → ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hCE' : 0 ≤ C_E') (hε_one : Real.sqrt |τ| ≤ 1)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_deriv : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) (dE φ s) s)
    (hE_dbound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u), |dE φ s| ≤ C_E' * Real.sqrt |τ| ^ 3)
    (φ : ℝ) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (l / 2) (2 * u)) (hs₂ : s₂ ∈ Icc (l / 2) (2 * u)) :
    let ε := Real.sqrt |τ|
    let R := (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
    let e := fun s ↦ ε ^ 2 * (-(Real.sign τ / Real.sqrt δ) * s * sin φ + s ^ 3 * R) +
      E (s * cos φ) (-s * sin φ)
    |e s₂ - e s₁| ≤ (K_S + 12 * u ^ 2 * K_R + C_E') * ε ^ 2 * |s₂ - s₁| ∧
    |E (s₂ * cos φ) (-s₂ * sin φ) - E (s₁ * cos φ) (-s₁ * sin φ)| ≤
      C_E' * ε ^ 3 * |s₂ - s₁| := by
  intro ε R e
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hs₁0 : 0 < s₁ := hl'.trans_le hs₁.1
  have hs₂0 : 0 < s₂ := hl'.trans_le hs₂.1
  have hEdiff : |E (s₂ * cos φ) (-s₂ * sin φ) - E (s₁ * cos φ) (-s₁ * sin φ)| ≤
      C_E' * ε ^ 3 * |s₂ - s₁| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (l / 2) (2 * u)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ E (s * cos φ) (-s * sin φ)) (f' := dE φ)
        (fun s hs ↦ (hE_deriv φ s hs).hasDerivWithinAt)
        (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hE_dbound φ s hs) hs₁ hs₂
  refine ⟨?_, hEdiff⟩
  rw [show e s₂ - e s₁ = -(ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (s₂ - s₁) * sin φ) +
      ε ^ 2 * ((s₂ - s₁) * (s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2)) * R +
      (E (s₂ * cos φ) (-s₂ * sin φ) - E (s₁ * cos φ) (-s₁ * sin φ)) by dsimp only [e]; ring]
  have hε2 : |ε ^ 2| ≤ ε ^ 2 := by rw [abs_of_nonneg (sq_nonneg ε)]
  have ht1 : |-(ε ^ 2 * (Real.sign τ / Real.sqrt δ) * (s₂ - s₁) * sin φ)| ≤
      K_S * ε ^ 2 * |s₂ - s₁| := by
    rw [abs_neg]
    exact (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hε2 hSb) le_rfl)
      (abs_sin_le_one φ)).trans_eq (by ring)
  have hfac : |s₂ ^ 2 + s₂ * s₁ + s₁ ^ 2| ≤ 12 * u ^ 2 := by
    rw [abs_of_pos (by nlinarith only [hs₁0, hs₂0])]
    nlinarith only [hs₁0, hs₂0, hs₁.2, hs₂.2, hu0]
  have ht2 := (abs_mul_le_mul (abs_mul_le_mul hε2 (abs_mul_le_mul le_rfl hfac)) (hRb φ)).trans_eq
    (show ε ^ 2 * (|s₂ - s₁| * (12 * u ^ 2)) * K_R = 12 * u ^ 2 * K_R * ε ^ 2 * |s₂ - s₁| by ring)
  have ht3 : |E (s₂ * cos φ) (-s₂ * sin φ) - E (s₁ * cos φ) (-s₁ * sin φ)| ≤
      C_E' * ε ^ 2 * |s₂ - s₁| :=
    hEdiff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [Real.sqrt_nonneg |τ|, hε_one]) hCE')
      (abs_nonneg _))
  exact (abs_add_le_add (abs_add_le_add ht1 ht2) ht3).trans_eq (by ring)

/-- Uniform trajectory bounds and third-order asymptotic expansion for the Poincaré return map
`ODE.poincareReturnMap (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l/2) (2u)) 0 (2π)`. -/
theorem poincareReturnMap_oscillator_asymptotic
    {l u δ_min δ_max M₂ M₃ C_E C_E' : ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E') :
    ∃ ε₀ > 0, ∃ B₀_c > 0, ∃ C_traj > 0, ∃ C_4 > 0,
      ∀ {τ δ : ℝ} {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ},
        0 < Real.sqrt |τ| → Real.sqrt |τ| ≤ ε₀ →
        δ ∈ Icc δ_min δ_max → ‖G₂‖ ≤ M₂ → ‖G₃‖ ≤ M₃ →
        (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (s * cos φ) (-s * sin φ)) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧
            |dE| ≤ C_E' * Real.sqrt |τ| ^ 3) →
        ∀ {r : ℝ}, r ∈ Icc l u →
          let ε := Real.sqrt |τ|
          let g := polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)
          ∃ ρ : ℝ → ℝ,
            ContinuousOn ρ (Icc 0 (2 * π)) ∧ ρ 0 = r ∧
            ODE.IsNonautODESolOn g ρ (Icc 0 (2 * π)) ∧
            ρ (2 * π) = ODE.poincareReturnMap g 0 (2 * π) r ∧
            (∀ φ ∈ Icc 0 (2 * π), |ρ φ - r| ≤ (4 * π * B₀_c) * ε) ∧
            (∀ φ ∈ Icc 0 (2 * π), ρ φ ∈ Icc (l / 2) (2 * u)) ∧
            (∀ φ ∈ Icc 0 (2 * π),
              |ρ φ - (r + ε * r ^ 2 * quadPolarProfile G₂ δ φ)| ≤ C_traj * ε ^ 2) ∧
            |ODE.poincareReturnMap g 0 (2 * π) r - r -
              2 * π * ε ^ 2 *
                ((Real.sign τ / (2 * Real.sqrt δ)) * r -
                  (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3)| ≤ C_4 * ε ^ 3 := by
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  set K_Q := (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max)
  set K_R := (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)
  set K_S := 1 / Real.sqrt δ_min
  set K_Φ := (M₂ / δ_min) * (1 + Real.sqrt δ_max + 3 * δ_max)
  set B₀_c := (2 * u) ^ 2 * K_Q + (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
  set C₁ := 4 * π * B₀_c
  set K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
  set K_h := 2 * B₀_c ^ 2 / (l / 2) + 4 * u * C₁ * K_Q + K_e
  set C_traj := 2 * π * K_h
  set K_4 := K_Q * (u ^ 4 * K_Φ ^ 2 + (4 * u + u ^ 2 * K_Φ) * C_traj) +
    K_S * C₁ + 12 * u ^ 2 * C₁ * K_R + C_E +
    12 * u ^ 2 * C₁ * K_Q ^ 2 + 4 * u * K_Q * K_e + K_e ^ 2 / (l / 2) +
    2 * B₀_c ^ 3 / (l / 2) ^ 2
  have hKQ : 0 ≤ K_Q := by positivity
  have hKR : 0 ≤ K_R := by positivity
  have hKS : 0 < K_S := by positivity
  have hKΦ : 0 ≤ K_Φ := by positivity
  have hB0 : 0 < B₀_c := by positivity
  have hC1 : 0 < C₁ := by positivity
  have hKe : 0 < K_e := by positivity
  have hKh : 0 < K_h := by positivity
  have hCtr : 0 < C_traj := by positivity
  have hK4 : 0 < K_4 := by positivity
  set ε₀ := min 1 (min ((l / 4) / B₀_c) ((l / 2) / C₁))
  refine ⟨ε₀, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    B₀_c, hB0, C_traj, hCtr, 2 * π * K_4, by positivity, ?_⟩
  intro τ δ G₂ G₃ E hε_pos hε_le hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex r hr
  set ε := Real.sqrt |τ|
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  simp only [ε₀, le_min_iff] at hε_le
  obtain ⟨hε_one, hε_b, hε_c⟩ := hε_le
  have hsmall : B₀_c * ε ≤ l / 4 := by linarith only [(le_div_iff₀ hB0).mp hε_b, mul_comm ε B₀_c]
  have hstep : C₁ * ε ≤ l / 2 := by linarith only [(le_div_iff₀ hC1).mp hε_c, mul_comm ε C₁]
  obtain ⟨dE, hE_deriv, hE_dbound⟩ := choose_radial_deriv hE_deriv_ex
  obtain ⟨hΔ_bd, hden_mem, hg_cont, hg_lip, hg_bd, hΔ_joint, -⟩ :=
    oscillatorPert_polar_bounds hl hlu hδ_min hδ hG₂ hG₃ hCE hCE' hε_pos hε_one
      hE_cont hE_bound hE_deriv hE_dbound hsmall
  obtain ⟨ρ, hρ_cont, hρ_0, hρ_sol, hρ_end, -⟩ :=
    ODE.poincareReturnMap_spec (f := g) (t₀ := 0) (ω := 2 * π) h2pi
      (fun s ↦ by simpa only [zero_add] using (hg_cont s).continuousOn) (fun φ _ ↦ hg_lip φ) r
  simp only [zero_add] at hρ_cont hρ_sol hρ_end
  have hρ_close : ∀ φ ∈ Icc 0 (2 * π), |ρ φ - r| ≤ C₁ * ε := fun φ hφ ↦ by
    have hmvt := (convex_Icc (0 : ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ρ) (f' := fun ψ ↦ g ψ (ρ ψ)) (C := 2 * B₀_c * ε)
      (fun ψ hψ ↦ hρ_sol ψ hψ) (fun ψ _ ↦ by simpa only [Real.norm_eq_abs] using hg_bd ψ (ρ ψ))
      ⟨le_rfl, h2pi⟩ hφ
    rw [hρ_0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hφ.2 (by positivity)).trans_eq (by
      dsimp only [C₁]; ring))
  have hρ_in : ∀ φ ∈ Icc 0 (2 * π), ρ φ ∈ Icc (l / 2) (2 * u) := fun φ hφ ↦ by
    have hcl := abs_le.mp ((hρ_close φ hφ).trans hstep)
    exact ⟨by linarith only [hr.1, hcl.1], by linarith only [hr.2, hcl.2, hl, hlu]⟩
  have hQb (φ : ℝ) := abs_quadPolar_le hδ_min hδ hG₂ φ
  have hRb (φ : ℝ) := abs_cubicPolar_le hδ_min hδ hG₃ φ
  have hΦb (φ : ℝ) : |quadPolarProfile G₂ δ φ| ≤ K_Φ := abs_quadPolarProfile_le hδ_min hδ hG₂ φ
  have hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S :=
    abs_div_le_div (Real.sqrt_pos.mpr hδ_min) (abs_sign_le_one τ) (Real.sqrt_le_sqrt hδ.1)
  have htraj := oscillator_traj_quad_expansion hl hlu hKQ hKR hKS.le hCE hB0.le hε_pos hε_one hr
    hQb hRb hSb hE_bound hΔ_bd hden_mem hρ_0 hρ_sol hρ_in hρ_close
  have hgρ_cont : ContinuousOn (fun φ ↦ g φ (ρ φ)) (Icc 0 (2 * π)) := by
    have hΔρ : ContinuousOn (fun φ ↦ Δ (ρ φ * cos φ) (-ρ φ * sin φ)) (Icc 0 (2 * π)) :=
      hΔ_joint.comp (continuousOn_id.prodMk hρ_cont) fun φ hφ ↦ ⟨mem_univ _, hρ_in φ hφ⟩
    exact ((hΔρ.neg.mul continuous_sin.continuousOn).div
      (continuousOn_const.sub ((hΔρ.mul continuous_cos.continuousOn).div hρ_cont
        fun φ hφ ↦ (hl'.trans_le (hρ_in φ hφ).1).ne'))
      fun φ hφ ↦ show 1 - Δ (ρ φ * cos φ) (-ρ φ * sin φ) * cos φ / ρ φ ≠ 0 by
        linarith only [(hden_mem φ (ρ φ) (hρ_in φ hφ)).1]).congr
      fun φ hφ ↦ polarClampedField_of_mem Δ (hρ_in φ hφ) φ
  have hret := oscillator_return_asymptotic hl hlu hδ0 hKQ hKR hKS.le hKΦ hCE hB0.le hCtr.le
    hε_pos hε_one hr hQb hRb hΦb hSb hE_bound hΔ_bd hden_mem hρ_cont hρ_0 hρ_sol hρ_in
    hρ_close htraj hgρ_cont
  rw [hρ_end] at hret
  exact ⟨ρ, hρ_cont, hρ_0, hρ_sol, hρ_end, hρ_close, hρ_in, htraj, hret⟩

/-! ### 2. Variational Trajectory and Return-Map Difference Expansion -/

private lemma oscillator_w_deriv_bound
    {l u ε r₁ r₂ ρ₁ ρ₂ d₁ d₂ D₁ D₂ e₁ e₂ Q s c K_Q B₀_c B₁_c C₁ C₁_diff K_e' : ℝ}
    (hl : 0 < l) (hlu : l < u) (hB1 : 0 ≤ B₁_c)
    (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    (hρ₁ : ρ₁ ∈ Icc (l / 2) (2 * u)) (hρ₂ : ρ₂ ∈ Icc (l / 2) (2 * u))
    (hs_le : |s| ≤ 1) (hc_le : |c| ≤ 1) (hQ : |Q| ≤ K_Q)
    (hD₁ : 1 / 2 ≤ D₁) (hD₂ : 1 / 2 ≤ D₂)
    (hD₁_def : D₁ = 1 - d₁ * c / ρ₁) (hD₂_def : D₂ = 1 - d₂ * c / ρ₂)
    (hd₁_eq : d₁ = ε * ρ₁ ^ 2 * Q + e₁) (hd₂_eq : d₂ = ε * ρ₂ ^ 2 * Q + e₂)
    (hd₁_le : |d₁| ≤ B₀_c * ε) (hd₂_le : |d₂| ≤ B₀_c * ε)
    (hd_diff : |d₂ - d₁| ≤ 3 * B₁_c * ε * |r₂ - r₁|)
    (he_diff : |e₂ - e₁| ≤ K_e' * ε ^ 2 * |r₂ - r₁|)
    (hρ₁_cl : |ρ₁ - r₁| ≤ C₁ * ε) (hρ₂_cl : |ρ₂ - r₂| ≤ C₁ * ε)
    (hδρ_le : |ρ₂ - ρ₁| ≤ 3 * |r₂ - r₁|)
    (hδρ_first : |(ρ₂ - ρ₁) - (r₂ - r₁)| ≤ C₁_diff * ε * |r₂ - r₁|) :
    |(-d₂ * s) / D₂ - (-d₁ * s) / D₁ - ε * (r₂ ^ 2 - r₁ ^ 2) * (-Q * s)| ≤
      ((4 / (l / 2) ^ 2) * (12 * u * B₀_c * B₁_c + 3 * B₀_c ^ 2 + 3 * B₀_c ^ 2 * B₁_c) +
        (4 * u * C₁_diff + 2 * C₁) * K_Q + K_e') * ε ^ 2 * |r₂ - r₁| := by
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hρ₁0 : 0 < ρ₁ := hl'.trans_le hρ₁.1
  have hρ₂0 : 0 < ρ₂ := hl'.trans_le hρ₂.1
  have hD₁0 : 0 < D₁ := by linarith only [hD₁]
  have hD₂0 : 0 < D₂ := by linarith only [hD₂]
  have hρ₁_a : |ρ₁| ≤ 2 * u := by rw [abs_of_pos hρ₁0]; exact hρ₁.2
  have hρ₂_a : |ρ₂| ≤ 2 * u := by rw [abs_of_pos hρ₂0]; exact hρ₂.2
  have hε_a : |ε| ≤ ε := by rw [abs_of_pos hε_pos]
  have hε3 : ε ^ 3 ≤ ε ^ 2 :=
    (show ε ^ 3 = ε ^ 2 * ε by ring) ▸
      (mul_le_mul_of_nonneg_left hε_one (sq_nonneg ε)).trans_eq (mul_one _)
  have hsplit : (-d₂ * s) / D₂ - (-d₁ * s) / D₁ - ε * (r₂ ^ 2 - r₁ ^ 2) * (-Q * s) =
      -(s * c) * (((d₂ - d₁) * (d₂ + d₁) * ρ₁ - d₁ ^ 2 * (ρ₂ - ρ₁) -
          d₁ * d₂ * c * (d₂ - d₁)) / (ρ₂ * D₂ * (ρ₁ * D₁))) -
      ε * ((ρ₂ + ρ₁) * ((ρ₂ - ρ₁) - (r₂ - r₁)) + ((ρ₂ - r₂) + (ρ₁ - r₁)) * (r₂ - r₁)) * Q * s -
      (e₂ - e₁) * s := by
    have hρD₁ : ρ₁ * D₁ = ρ₁ - d₁ * c := by rw [hD₁_def]; field_simp [hρ₁0.ne']
    have hρD₂ : ρ₂ * D₂ = ρ₂ - d₂ * c := by rw [hD₂_def]; field_simp [hρ₂0.ne']
    have h1 : (-d₂ * s) / D₂ - (-d₂ * s) = -(s * c) * (d₂ ^ 2 / (ρ₂ * D₂)) := by
      field_simp [hD₂0.ne', hρ₂0.ne']; rw [hD₂_def]; field_simp [hρ₂0.ne']; ring
    have h2 : (-d₁ * s) / D₁ - (-d₁ * s) = -(s * c) * (d₁ ^ 2 / (ρ₁ * D₁)) := by
      field_simp [hD₁0.ne', hρ₁0.ne']; rw [hD₁_def]; field_simp [hρ₁0.ne']; ring
    have hfrac : d₂ ^ 2 / (ρ₂ * D₂) - d₁ ^ 2 / (ρ₁ * D₁) =
        ((d₂ - d₁) * (d₂ + d₁) * ρ₁ - d₁ ^ 2 * (ρ₂ - ρ₁) -
          d₁ * d₂ * c * (d₂ - d₁)) / (ρ₂ * D₂ * (ρ₁ * D₁)) := by
      rw [div_sub_div _ _ (mul_pos hρ₂0 hD₂0).ne' (mul_pos hρ₁0 hD₁0).ne']
      congr 1; rw [hρD₁, hρD₂]; ring
    have hlin : (-d₂ * s) - (-d₁ * s) - ε * (r₂ ^ 2 - r₁ ^ 2) * (-Q * s) =
        -ε * ((ρ₂ + ρ₁) * ((ρ₂ - ρ₁) - (r₂ - r₁)) + ((ρ₂ - r₂) + (ρ₁ - r₁)) * (r₂ - r₁)) *
          Q * s - (e₂ - e₁) * s := by rw [hd₂_eq, hd₁_eq]; ring
    linear_combination h1 - h2 - s * c * hfrac + hlin
  rw [hsplit]
  have hsc : |-(s * c)| ≤ 1 := by
    rw [abs_neg]; exact (abs_mul_le_mul hs_le hc_le).trans_eq (mul_one _)
  have ha := abs_mul_le_mul (abs_mul_le_mul hd_diff (abs_add_le_add hd₂_le hd₁_le)) hρ₁_a
  have hb := abs_mul_le_mul (abs_pow_le_pow hd₁_le 2) hδρ_le
  have hc : |d₁ * d₂ * c * (d₂ - d₁)| ≤ 3 * B₀_c ^ 2 * B₁_c * ε ^ 2 * |r₂ - r₁| :=
    (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hd₁_le hd₂_le) hc_le) hd_diff).trans <|
      (show B₀_c * ε * (B₀_c * ε) * 1 * (3 * B₁_c * ε * |r₂ - r₁|) =
          3 * B₀_c ^ 2 * B₁_c * ε ^ 3 * |r₂ - r₁| by ring) ▸
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε3 (by positivity)) (abs_nonneg _)
  have hden : (l / 2) ^ 2 / 4 ≤ ρ₂ * D₂ * (ρ₁ * D₁) :=
    (mul_le_mul (mul_le_mul hρ₂.1 hD₂ (by norm_num) hρ₂0.le)
      (mul_le_mul hρ₁.1 hD₁ (by norm_num) hρ₁0.le) (by positivity) (by positivity)).trans_eq'
      (by ring)
  have ht1 := abs_mul_le_mul hsc (abs_div_le_div (b := ρ₂ * D₂ * (ρ₁ * D₁)) (by positivity)
    (abs_sub_le_add (abs_sub_le_add ha hb) hc) hden)
  have ht2 := abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hε_a
    (abs_add_le_add (abs_mul_le_mul (abs_add_le_add hρ₂_a hρ₁_a) hδρ_first)
      (abs_mul_le_mul (abs_add_le_add hρ₂_cl hρ₁_cl) (le_refl |r₂ - r₁|)))) hQ) hs_le
  have ht3 := abs_mul_le_mul he_diff hs_le
  exact (abs_sub_le_add (abs_sub_le_add ht1 ht2) ht3).trans_eq (by ring)

private lemma oscillator_diff_pt_bound
    {l u ε r₁ r₂ ρ₁ ρ₂ d₁ d₂ D₁ D₂ e₁ e₂ E₁ E₂ Q R Φ s c s_val
      K_Q K_R K_S K_Φ C_E' B₀_c B₁_c C₁ C₁_diff K_e K_e' C_traj C_w : ℝ}
    (hl : 0 < l) (hlu : l < u)
    (hB0 : 0 ≤ B₀_c) (hB1 : 0 ≤ B₁_c) (hKe : 0 ≤ K_e) (hKe' : 0 ≤ K_e')
    (hε_pos : 0 < ε) (hε_one : ε ≤ 1)
    (hr₁ : r₁ ∈ Icc l u) (hr₂ : r₂ ∈ Icc l u)
    (hρ₁ : ρ₁ ∈ Icc (l / 2) (2 * u)) (hρ₂ : ρ₂ ∈ Icc (l / 2) (2 * u))
    (hs_le : |s| ≤ 1) (hc_le : |c| ≤ 1)
    (hQ : |Q| ≤ K_Q) (hR : |R| ≤ K_R) (hΦ : |Φ| ≤ K_Φ) (hSv : |s_val| ≤ K_S)
    (hD₁ : 1 / 2 ≤ D₁) (hD₂ : 1 / 2 ≤ D₂)
    (hD₁_def : D₁ = 1 - d₁ * c / ρ₁) (hD₂_def : D₂ = 1 - d₂ * c / ρ₂)
    (hd₁_eq : d₁ = ε * ρ₁ ^ 2 * Q + e₁) (hd₂_eq : d₂ = ε * ρ₂ ^ 2 * Q + e₂)
    (he₁_eq : e₁ = ε ^ 2 * (-s_val * ρ₁ * s + ρ₁ ^ 3 * R) + E₁)
    (he₂_eq : e₂ = ε ^ 2 * (-s_val * ρ₂ * s + ρ₂ ^ 3 * R) + E₂)
    (hd₁_le : |d₁| ≤ B₀_c * ε) (hd₂_le : |d₂| ≤ B₀_c * ε)
    (hd_diff : |d₂ - d₁| ≤ 3 * B₁_c * ε * |r₂ - r₁|)
    (he₁_le : |e₁| ≤ K_e * ε ^ 2) (he₂_le : |e₂| ≤ K_e * ε ^ 2)
    (he_diff : |e₂ - e₁| ≤ K_e' * ε ^ 2 * |r₂ - r₁|)
    (hE_diff : |E₂ - E₁| ≤ 3 * C_E' * ε ^ 3 * |r₂ - r₁|)
    (hρ₁_cl : |ρ₁ - r₁| ≤ C₁ * ε) (htraj₂ : |ρ₂ - (r₂ + ε * r₂ ^ 2 * Φ)| ≤ C_traj * ε ^ 2)
    (hδρ_le : |ρ₂ - ρ₁| ≤ 3 * |r₂ - r₁|)
    (hδρ_first : |(ρ₂ - ρ₁) - (r₂ - r₁)| ≤ C₁_diff * ε * |r₂ - r₁|)
    (hw_le : |(ρ₂ - ρ₁) - (r₂ - r₁) * (1 + ε * (r₁ + r₂) * Φ)| ≤ C_w * ε ^ 2 * |r₂ - r₁|) :
    let I := fun r ↦
      ε * r ^ 2 * (-Q * s) + 2 * ε ^ 2 * r ^ 3 * Φ * (-Q * s) +
      ε ^ 2 * (s_val * r * s ^ 2 - r ^ 3 * R * s) + ε ^ 2 * r ^ 3 * (-Q ^ 2 * s * c)
    let C_cb := 12 * u ^ 2 * C₁_diff + 19 * u * C₁
    |((-d₂ * s) / D₂ - I r₂) - ((-d₁ * s) / D₁ - I r₁)| ≤
      (K_Q * (4 * u ^ 3 * K_Φ ^ 2 + (4 + 2 * u * K_Φ) * C_traj + (4 * u + u ^ 2 * K_Φ) * C_w) +
        K_S * C₁_diff + C_cb * K_R + 3 * C_E' +
        (C_cb * K_Q ^ 2 + 2 * K_Q * (3 * K_e + 2 * u * K_e') +
          (4 * u * K_e * K_e' + 3 * K_e ^ 2) / (l / 2) ^ 2) +
        (4 / (l / 2) ^ 4) *
          (36 * u ^ 2 * B₀_c ^ 2 * B₁_c + 12 * u * B₀_c ^ 3 +
            12 * u * B₀_c ^ 3 * B₁_c + 3 * B₀_c ^ 4)) * ε ^ 3 * |r₂ - r₁| := by
  intro I C_cb
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hr₁0 : 0 < r₁ := hl.trans_le hr₁.1
  have hr₂0 : 0 < r₂ := hl.trans_le hr₂.1
  have hρ₁0 : 0 < ρ₁ := hl'.trans_le hρ₁.1
  have hρ₂0 : 0 < ρ₂ := hl'.trans_le hρ₂.1
  have hD₁0 : 0 < D₁ := by linarith only [hD₁]
  have hD₂0 : 0 < D₂ := by linarith only [hD₂]
  have hε_a : |ε| ≤ ε := by rw [abs_of_pos hε_pos]
  have hε2_a : |ε ^ 2| ≤ ε ^ 2 := by rw [abs_of_nonneg (sq_nonneg ε)]
  have hε4 : ε ^ 4 ≤ ε ^ 3 :=
    (show ε ^ 4 = ε ^ 3 * ε by ring) ▸
      (mul_le_mul_of_nonneg_left hε_one (pow_nonneg hε_pos.le 3)).trans_eq (mul_one _)
  have hsc : |s * c| ≤ 1 := (abs_mul_le_mul hs_le hc_le).trans_eq (mul_one _)
  have hr₁_a : |r₁| ≤ u := by rw [abs_of_pos hr₁0]; exact hr₁.2
  have hr₂_a : |r₂| ≤ u := by rw [abs_of_pos hr₂0]; exact hr₂.2
  have hρ₁_a : |ρ₁| ≤ 2 * u := by rw [abs_of_pos hρ₁0]; exact hρ₁.2
  have hρ₂_a : |ρ₂| ≤ 2 * u := by rw [abs_of_pos hρ₂0]; exact hρ₂.2
  have hcb_diff : |(ρ₂ ^ 3 - r₂ ^ 3) - (ρ₁ ^ 3 - r₁ ^ 3)| ≤ C_cb * ε * |r₂ - r₁| := by
    set S₂ := ρ₂ ^ 2 + ρ₂ * r₂ + r₂ ^ 2; set S₁ := ρ₁ ^ 2 + ρ₁ * r₁ + r₁ ^ 2
    rw [show (ρ₂ ^ 3 - r₂ ^ 3) - (ρ₁ ^ 3 - r₁ ^ 3) =
      ((ρ₂ - ρ₁) - (r₂ - r₁)) * S₂ + (ρ₁ - r₁) * (S₂ - S₁) by dsimp only [S₁, S₂]; ring]
    have hS₂ : |S₂| ≤ 12 * u ^ 2 :=
      (abs_add_le_add (abs_add_le_add (abs_pow_le_pow hρ₂_a 2) (abs_mul_le_mul hρ₂_a hr₂_a))
        (abs_pow_le_pow hr₂_a 2)).trans (by nlinarith only [sq_nonneg u])
    have hSd : |S₂ - S₁| ≤ 19 * u * |r₂ - r₁| := by
      rw [show S₂ - S₁ = (ρ₂ + ρ₁) * (ρ₂ - ρ₁) + ρ₂ * (r₂ - r₁) +
          r₁ * (ρ₂ - ρ₁) + (r₂ + r₁) * (r₂ - r₁) by dsimp only [S₁, S₂]; ring]
      exact (abs_add_le_add (abs_add_le_add (abs_add_le_add
        (abs_mul_le_mul (abs_add_le_add hρ₂_a hρ₁_a) hδρ_le) (abs_mul_le_mul hρ₂_a le_rfl))
        (abs_mul_le_mul hr₁_a hδρ_le))
        (abs_mul_le_mul (abs_add_le_add hr₂_a hr₁_a) le_rfl)).trans_eq (by ring)
    exact (abs_add_le_add (abs_mul_le_mul hδρ_first hS₂)
      (abs_mul_le_mul hρ₁_cl hSd)).trans_eq (by dsimp only [C_cb]; ring)
  have ht1 : |ε * ((ρ₂ ^ 2 - r₂ ^ 2 - 2 * ε * r₂ ^ 3 * Φ) -
      (ρ₁ ^ 2 - r₁ ^ 2 - 2 * ε * r₁ ^ 3 * Φ)) * (-Q * s)| ≤
      K_Q * (4 * u ^ 3 * K_Φ ^ 2 + (4 + 2 * u * K_Φ) * C_traj +
        (4 * u + u ^ 2 * K_Φ) * C_w) * ε ^ 3 * |r₂ - r₁| := by
    set h₁ := ρ₁ - (r₁ + ε * r₁ ^ 2 * Φ); set h₂ := ρ₂ - (r₂ + ε * r₂ ^ 2 * Φ)
    set A₁ := ρ₁ + r₁ + ε * r₁ ^ 2 * Φ; set A₂ := ρ₂ + r₂ + ε * r₂ ^ 2 * Φ
    rw [show (ρ₂ ^ 2 - r₂ ^ 2 - 2 * ε * r₂ ^ 3 * Φ) - (ρ₁ ^ 2 - r₁ ^ 2 - 2 * ε * r₁ ^ 3 * Φ) =
        ε ^ 2 * (r₂ - r₁) * (r₂ + r₁) * (r₂ ^ 2 + r₁ ^ 2) * Φ ^ 2 + (A₂ - A₁) * h₂ +
          A₁ * (h₂ - h₁) by dsimp only [h₁, h₂, A₁, A₂]; ring]
    have ha := (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hε2_a le_rfl)
      (abs_add_le_add hr₂_a hr₁_a)) (abs_add_le_add (abs_pow_le_pow hr₂_a 2)
      (abs_pow_le_pow hr₁_a 2))) (abs_pow_le_pow hΦ 2)).trans_eq
      (show ε ^ 2 * |r₂ - r₁| * (u + u) * (u ^ 2 + u ^ 2) * K_Φ ^ 2 =
        4 * u ^ 3 * K_Φ ^ 2 * ε ^ 2 * |r₂ - r₁| by ring)
    have hAd : |A₂ - A₁| ≤ (4 + 2 * u * K_Φ) * |r₂ - r₁| := by
      rw [show A₂ - A₁ = (ρ₂ - ρ₁) + (r₂ - r₁) + ε * (r₂ + r₁) * (r₂ - r₁) * Φ by
        dsimp only [A₁, A₂]; ring]
      exact (abs_add_le_add (abs_add_le_add hδρ_le le_rfl)
        (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (hε_a.trans hε_one)
          (abs_add_le_add hr₂_a hr₁_a)) le_rfl) hΦ)).trans_eq (by ring)
    have hA₁ : |A₁| ≤ 4 * u + u ^ 2 * K_Φ := abs_add_le_add
      ((abs_add_le_add hρ₁_a hr₁_a).trans (by linarith only [hu0]))
      ((abs_mul_le_mul (abs_mul_le_mul (hε_a.trans hε_one) (abs_pow_le_pow hr₁_a 2)) hΦ).trans_eq
        (by ring))
    have hhd : |h₂ - h₁| ≤ C_w * ε ^ 2 * |r₂ - r₁| := by
      rwa [show h₂ - h₁ = (ρ₂ - ρ₁) - (r₂ - r₁) * (1 + ε * (r₁ + r₂) * Φ) by
        dsimp only [h₁, h₂]; ring]
    have hqs : |-Q * s| ≤ K_Q := by
      rw [neg_mul, abs_neg]; exact (abs_mul_le_mul hQ hs_le).trans_eq (mul_one _)
    exact (abs_mul_le_mul (abs_mul_le_mul hε_a (abs_add_le_add (abs_add_le_add ha
      (abs_mul_le_mul hAd htraj₂)) (abs_mul_le_mul hA₁ hhd))) hqs).trans_eq (by ring)
  have ht2 : |ε ^ 2 * s_val * ((ρ₂ - r₂) - (ρ₁ - r₁)) * s ^ 2| ≤
      K_S * C₁_diff * ε ^ 3 * |r₂ - r₁| := by
    rw [show (ρ₂ - r₂) - (ρ₁ - r₁) = (ρ₂ - ρ₁) - (r₂ - r₁) by ring]
    exact (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hε2_a hSv) hδρ_first)
      ((abs_pow_le_pow hs_le 2).trans_eq (one_pow 2))).trans_eq (by ring)
  have ht3 := (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul hε2_a hcb_diff) hR) hs_le).trans_eq
    (show ε ^ 2 * (C_cb * ε * |r₂ - r₁|) * K_R * 1 = C_cb * K_R * ε ^ 3 * |r₂ - r₁| by ring)
  have ht4 := (abs_mul_le_mul hE_diff hs_le).trans_eq (mul_one _)
  have ht5 : |((ε ^ 2 * (ρ₂ ^ 3 - r₂ ^ 3) * Q ^ 2 + 2 * ε * ρ₂ * Q * e₂ + e₂ ^ 2 / ρ₂) -
      (ε ^ 2 * (ρ₁ ^ 3 - r₁ ^ 3) * Q ^ 2 + 2 * ε * ρ₁ * Q * e₁ + e₁ ^ 2 / ρ₁)) * (s * c)| ≤
      (C_cb * K_Q ^ 2 + 2 * K_Q * (3 * K_e + 2 * u * K_e') +
        (4 * u * K_e * K_e' + 3 * K_e ^ 2) / (l / 2) ^ 2) * ε ^ 3 * |r₂ - r₁| := by
    rw [show (ε ^ 2 * (ρ₂ ^ 3 - r₂ ^ 3) * Q ^ 2 + 2 * ε * ρ₂ * Q * e₂ + e₂ ^ 2 / ρ₂) -
        (ε ^ 2 * (ρ₁ ^ 3 - r₁ ^ 3) * Q ^ 2 + 2 * ε * ρ₁ * Q * e₁ + e₁ ^ 2 / ρ₁) =
        ε ^ 2 * ((ρ₂ ^ 3 - r₂ ^ 3) - (ρ₁ ^ 3 - r₁ ^ 3)) * Q ^ 2 +
        2 * ε * Q * ((ρ₂ - ρ₁) * e₂ + ρ₁ * (e₂ - e₁)) +
        ((e₂ - e₁) * (e₂ + e₁) * ρ₁ - e₁ ^ 2 * (ρ₂ - ρ₁)) / (ρ₂ * ρ₁) by
      field_simp [hρ₁0.ne', hρ₂0.ne']; ring]
    have h5a := abs_mul_le_mul (abs_mul_le_mul hε2_a hcb_diff) (abs_pow_le_pow hQ 2)
    have htwo : |(2 : ℝ)| ≤ 2 := by norm_num
    have h5b := abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul htwo hε_a)
      hQ) (abs_add_le_add (abs_mul_le_mul hδρ_le he₂_le) (abs_mul_le_mul hρ₁_a he_diff))
    have h5c_n := (abs_sub_le_add
      (abs_mul_le_mul (abs_mul_le_mul he_diff (abs_add_le_add he₂_le he₁_le)) hρ₁_a)
      (abs_mul_le_mul (abs_pow_le_pow he₁_le 2) hδρ_le)).trans <|
      (show K_e' * ε ^ 2 * |r₂ - r₁| * (K_e * ε ^ 2 + K_e * ε ^ 2) * (2 * u) +
          (K_e * ε ^ 2) ^ 2 * (3 * |r₂ - r₁|) =
          (4 * u * K_e * K_e' + 3 * K_e ^ 2) * ε ^ 4 * |r₂ - r₁| by ring) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε4 (by positivity)) (abs_nonneg _)
    have h5c := abs_div_le_div (b := ρ₂ * ρ₁) (sq_pos_of_pos hl') h5c_n
      ((mul_le_mul hρ₂.1 hρ₁.1 hl'.le hρ₂0.le).trans_eq' (sq (l / 2)).symm)
    exact (abs_mul_le_mul (abs_add_le_add (abs_add_le_add h5a h5b) h5c) hsc).trans_eq (by ring)
  have ht6 : |(d₂ ^ 3 * s * c ^ 2) / (ρ₂ ^ 2 * D₂) - (d₁ ^ 3 * s * c ^ 2) / (ρ₁ ^ 2 * D₁)| ≤
      (4 / (l / 2) ^ 4) *
        (36 * u ^ 2 * B₀_c ^ 2 * B₁_c + 12 * u * B₀_c ^ 3 +
          12 * u * B₀_c ^ 3 * B₁_c + 3 * B₀_c ^ 4) * ε ^ 3 * |r₂ - r₁| := by
    rw [show (d₂ ^ 3 * s * c ^ 2) / (ρ₂ ^ 2 * D₂) - (d₁ ^ 3 * s * c ^ 2) / (ρ₁ ^ 2 * D₁) =
        (s * c ^ 2) *
          (((d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2) * ρ₁ ^ 2 -
            d₁ ^ 3 * (ρ₂ + ρ₁) * (ρ₂ - ρ₁) -
            d₁ * d₂ * c * (d₂ - d₁) * (d₂ + d₁) * ρ₁ +
            d₁ ^ 3 * d₂ * c * (ρ₂ - ρ₁)) / (ρ₂ ^ 2 * D₂ * (ρ₁ ^ 2 * D₁))) by
      have hρD₁ : ρ₁ ^ 2 * D₁ = ρ₁ * (ρ₁ - d₁ * c) := by rw [hD₁_def]; field_simp [hρ₁0.ne']
      have hρD₂ : ρ₂ ^ 2 * D₂ = ρ₂ * (ρ₂ - d₂ * c) := by rw [hD₂_def]; field_simp [hρ₂0.ne']
      rw [div_sub_div _ _ (mul_pos (sq_pos_of_pos hρ₂0) hD₂0).ne'
        (mul_pos (sq_pos_of_pos hρ₁0) hD₁0).ne', ← mul_div_assoc]
      congr 1; rw [hρD₁, hρD₂]; ring]
    have hq := abs_add_le_add (abs_add_le_add (abs_pow_le_pow hd₂_le 2)
      (abs_mul_le_mul hd₂_le hd₁_le)) (abs_pow_le_pow hd₁_le 2)
    have ha := abs_mul_le_mul (abs_mul_le_mul hd_diff hq) (abs_pow_le_pow hρ₁_a 2)
    have hb := abs_mul_le_mul (abs_mul_le_mul (abs_pow_le_pow hd₁_le 3)
      (abs_add_le_add hρ₂_a hρ₁_a)) hδρ_le
    have hc := (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul
      hd₁_le hd₂_le) hc_le) hd_diff) (abs_add_le_add hd₂_le hd₁_le)) hρ₁_a).trans <|
      (show B₀_c * ε * (B₀_c * ε) * 1 * (3 * B₁_c * ε * |r₂ - r₁|) * (B₀_c * ε + B₀_c * ε) *
          (2 * u) = 12 * u * B₀_c ^ 3 * B₁_c * ε ^ 4 * |r₂ - r₁| by ring) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε4 (by positivity)) (abs_nonneg _)
    have hd := (abs_mul_le_mul (abs_mul_le_mul (abs_mul_le_mul (abs_pow_le_pow hd₁_le 3) hd₂_le)
      hc_le) hδρ_le).trans <|
      (show (B₀_c * ε) ^ 3 * (B₀_c * ε) * 1 * (3 * |r₂ - r₁|) =
          3 * B₀_c ^ 4 * ε ^ 4 * |r₂ - r₁| by ring) ▸
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε4 (by positivity)) (abs_nonneg _)
    have hden : (l / 2) ^ 4 / 4 ≤ ρ₂ ^ 2 * D₂ * (ρ₁ ^ 2 * D₁) :=
      (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hl'.le hρ₂.1 2) hD₂ (by norm_num) (sq_nonneg _))
        (mul_le_mul (pow_le_pow_left₀ hl'.le hρ₁.1 2) hD₁ (by norm_num) (sq_nonneg _))
        (by positivity) (by positivity)).trans_eq' (by ring)
    have hsc2 : |s * c ^ 2| ≤ 1 :=
      (abs_mul_le_mul hs_le (abs_pow_le_pow hc_le 2)).trans_eq (by ring)
    exact (abs_mul_le_mul hsc2 (abs_div_le_div (b := ρ₂ ^ 2 * D₂ * (ρ₁ ^ 2 * D₁)) (by positivity)
      (abs_add_le_add (abs_sub_le_add (abs_sub_le_add ha hb) hc) hd) hden)).trans_eq (by ring)
  dsimp only [I]
  rw [oscillator_return_integrand_alg hρ₂0.ne' hD₂0.ne' hD₂_def hd₂_eq he₂_eq,
    oscillator_return_integrand_alg hρ₁0.ne' hD₁0.ne' hD₁_def hd₁_eq he₁_eq]
  rw [show (ε * (ρ₂ ^ 2 - r₂ ^ 2 - 2 * ε * r₂ ^ 3 * Φ) * (-Q * s) +
        ε ^ 2 * s_val * (ρ₂ - r₂) * s ^ 2 - ε ^ 2 * (ρ₂ ^ 3 - r₂ ^ 3) * R * s - E₂ * s -
        (ε ^ 2 * (ρ₂ ^ 3 - r₂ ^ 3) * Q ^ 2 + 2 * ε * ρ₂ * Q * e₂ + e₂ ^ 2 / ρ₂) * (s * c) -
        (d₂ ^ 3 * s * c ^ 2) / (ρ₂ ^ 2 * D₂)) -
      (ε * (ρ₁ ^ 2 - r₁ ^ 2 - 2 * ε * r₁ ^ 3 * Φ) * (-Q * s) +
        ε ^ 2 * s_val * (ρ₁ - r₁) * s ^ 2 - ε ^ 2 * (ρ₁ ^ 3 - r₁ ^ 3) * R * s - E₁ * s -
        (ε ^ 2 * (ρ₁ ^ 3 - r₁ ^ 3) * Q ^ 2 + 2 * ε * ρ₁ * Q * e₁ + e₁ ^ 2 / ρ₁) * (s * c) -
        (d₁ ^ 3 * s * c ^ 2) / (ρ₁ ^ 2 * D₁)) =
      ε * ((ρ₂ ^ 2 - r₂ ^ 2 - 2 * ε * r₂ ^ 3 * Φ) - (ρ₁ ^ 2 - r₁ ^ 2 - 2 * ε * r₁ ^ 3 * Φ)) *
        (-Q * s) +
      ε ^ 2 * s_val * ((ρ₂ - r₂) - (ρ₁ - r₁)) * s ^ 2 -
      ε ^ 2 * ((ρ₂ ^ 3 - r₂ ^ 3) - (ρ₁ ^ 3 - r₁ ^ 3)) * R * s - (E₂ - E₁) * s -
      ((ε ^ 2 * (ρ₂ ^ 3 - r₂ ^ 3) * Q ^ 2 + 2 * ε * ρ₂ * Q * e₂ + e₂ ^ 2 / ρ₂) -
        (ε ^ 2 * (ρ₁ ^ 3 - r₁ ^ 3) * Q ^ 2 + 2 * ε * ρ₁ * Q * e₁ + e₁ ^ 2 / ρ₁)) * (s * c) -
      ((d₂ ^ 3 * s * c ^ 2) / (ρ₂ ^ 2 * D₂) - (d₁ ^ 3 * s * c ^ 2) / (ρ₁ ^ 2 * D₁)) by ring]
  exact (abs_sub_le_add (abs_sub_le_add (abs_sub_le_add (abs_sub_le_add
    (abs_add_le_add ht1 ht2) ht3) ht4) ht5) ht6).trans_eq (by ring)

private lemma oscillator_diff_variational_bounds
    {l u τ δ K_Q K_R K_S C_E' B₀_c B₁_c L_c C₁ C₁_diff K_e' K_w C_w r₁ r₂ : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E dE : ℝ → ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hCE' : 0 ≤ C_E')
    (hB0 : 0 ≤ B₀_c) (hB1 : 0 ≤ B₁_c) (hLc : 0 ≤ L_c)
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hgr_small : L_c * Real.sqrt |τ| * (2 * π) ≤ 1)
    (hC1d_eq : C₁_diff = 6 * π * L_c)
    (hKe'_eq : K_e' = 3 * (K_S + 12 * u ^ 2 * K_R + C_E'))
    (hKw_eq : K_w = (4 / (l / 2) ^ 2) * (12 * u * B₀_c * B₁_c + 3 * B₀_c ^ 2 +
        3 * B₀_c ^ 2 * B₁_c) + (4 * u * C₁_diff + 2 * C₁) * K_Q + K_e')
    (hCw_eq : C_w = 2 * π * K_w)
    (hQb : ∀ φ, |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_deriv : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) (dE φ s) s)
    (hE_dbound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u), |dE φ s| ≤ C_E' * Real.sqrt |τ| ^ 3)
    {ρ₁ ρ₂ : ℝ → ℝ}
    (hΔ_bd : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ)| ≤ B₀_c * Real.sqrt |τ|)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hg_lip : ∀ φ, LipschitzWith (Real.toNNReal (L_c * Real.sqrt |τ|))
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u) φ))
    (hΔ_lip : ∀ φ, ∀ s₁ ∈ Icc (l / 2) (2 * u), ∀ s₂ ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s₂ * cos φ) (-s₂ * sin φ) -
        oscillatorPert G₂ G₃ E τ δ (s₁ * cos φ) (-s₁ * sin φ)| ≤
        B₁_c * Real.sqrt |τ| * |s₂ - s₁|)
    (hρ₁_cont : ContinuousOn ρ₁ (Icc 0 (2 * π))) (hρ₁_0 : ρ₁ 0 = r₁)
    (hρ₁_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ₁ (Icc 0 (2 * π)))
    (hρ₁_in : ∀ φ ∈ Icc 0 (2 * π), ρ₁ φ ∈ Icc (l / 2) (2 * u))
    (hρ₁_close : ∀ φ ∈ Icc 0 (2 * π), |ρ₁ φ - r₁| ≤ C₁ * Real.sqrt |τ|)
    (hρ₂_cont : ContinuousOn ρ₂ (Icc 0 (2 * π))) (hρ₂_0 : ρ₂ 0 = r₂)
    (hρ₂_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ₂ (Icc 0 (2 * π)))
    (hρ₂_in : ∀ φ ∈ Icc 0 (2 * π), ρ₂ φ ∈ Icc (l / 2) (2 * u))
    (hρ₂_close : ∀ φ ∈ Icc 0 (2 * π), |ρ₂ φ - r₂| ≤ C₁ * Real.sqrt |τ|) :
    let ε := Real.sqrt |τ|
    (∀ φ ∈ Icc 0 (2 * π), |ρ₂ φ - ρ₁ φ| ≤ 3 * |r₂ - r₁|) ∧
    (∀ φ ∈ Icc 0 (2 * π), |(ρ₂ φ - ρ₁ φ) - (r₂ - r₁)| ≤ C₁_diff * ε * |r₂ - r₁|) ∧
    (∀ φ ∈ Icc 0 (2 * π),
      |(ρ₂ φ - ρ₁ φ) - (r₂ - r₁) * (1 + ε * (r₁ + r₂) * quadPolarProfile G₂ δ φ)| ≤
        C_w * ε ^ 2 * |r₂ - r₁|) := by
  intro ε
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  have hu0 : 0 < u := hl.trans hlu
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hKS : 0 ≤ K_S := (abs_nonneg _).trans hSb
  have hKR : 0 ≤ K_R := (abs_nonneg _).trans (hRb 0)
  have hKQ : 0 ≤ K_Q := (abs_nonneg _).trans (hQb 0)
  have hC1 : 0 ≤ C₁ := by
    have h0 := hρ₁_close 0 ⟨le_rfl, h2pi⟩
    have hnn : 0 ≤ C₁ * ε := (abs_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left hnn hε_pos
  have hC1d : 0 ≤ C₁_diff := by rw [hC1d_eq]; positivity
  have hKe' : 0 ≤ K_e' := by rw [hKe'_eq]; positivity
  have hKw : 0 ≤ K_w := by rw [hKw_eq]; positivity
  have hδρ_le : ∀ φ ∈ Icc 0 (2 * π), |ρ₂ φ - ρ₁ φ| ≤ 3 * |r₂ - r₁| := fun φ hφ ↦ by
    have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := g) (v₂ := g) (s := fun _ ↦ univ)
      (a := 0) (b := 2 * π) (L := L_c * ε) (δ := 0) hρ₂_cont
      (fun ψ hψ ↦ hρ₂_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc])) (fun _ _ ↦ mem_univ _)
      hρ₁_cont (fun ψ hψ ↦ hρ₁_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      (fun _ _ ↦ mem_univ _)
      (fun ψ _ x _ y _ ↦ by
        have h := (hg_lip ψ).norm_sub_le x y; rwa [Real.coe_toNNReal _ (by positivity)] at h)
      (fun _ _ ↦ by simp) φ hφ
    rw [hρ₂_0, hρ₁_0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hgr
    simp only [gronwallBound, zero_div, add_zero, zero_mul] at hgr
    have hgr' : |ρ₂ φ - ρ₁ φ| ≤ |r₂ - r₁| * Real.exp (L_c * ε * φ) := by
      split_ifs at hgr with h0
      · rw [h0, zero_mul, Real.exp_zero, mul_one]; exact hgr
      · exact hgr
    have hexp1 : L_c * ε * φ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hφ.2 (mul_nonneg hLc hε_pos.le)).trans hgr_small
    have hexp : Real.exp (L_c * ε * φ) ≤ 3 :=
      (Real.exp_le_exp.mpr hexp1).trans (by linarith only [Real.exp_one_lt_d9])
    exact hgr'.trans ((mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hδρ_first : ∀ φ ∈ Icc 0 (2 * π), |(ρ₂ φ - ρ₁ φ) - (r₂ - r₁)| ≤ C₁_diff * ε * |r₂ - r₁| :=
    fun φ hφ ↦ by
      have hmvt := (convex_Icc (0 : ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun ψ ↦ ρ₂ ψ - ρ₁ ψ) (f' := fun ψ ↦ g ψ (ρ₂ ψ) - g ψ (ρ₁ ψ))
        (C := 3 * L_c * ε * |r₂ - r₁|) (fun ψ hψ ↦ (hρ₂_sol ψ hψ).sub (hρ₁_sol ψ hψ))
        (fun ψ hψ ↦ by
          have h1 := (hg_lip ψ).norm_sub_le (ρ₂ ψ) (ρ₁ ψ)
          rw [Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, Real.norm_eq_abs] at h1
          simpa only [Real.norm_eq_abs] using
            (h1.trans (mul_le_mul_of_nonneg_left (hδρ_le ψ hψ) (by positivity))).trans_eq (by ring))
        ⟨le_rfl, h2pi⟩ hφ
      rw [hρ₂_0, hρ₁_0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ.1] at hmvt
      exact hmvt.trans ((mul_le_mul_of_nonneg_left hφ.2 (by positivity)).trans_eq
        (by rw [hC1d_eq]; ring))
  let w : ℝ → ℝ := fun φ ↦
    (ρ₂ φ - ρ₁ φ) - (r₂ - r₁) * (1 + ε * (r₁ + r₂) * quadPolarProfile G₂ δ φ)
  have hw_le : ∀ φ ∈ Icc 0 (2 * π), |w φ| ≤ C_w * ε ^ 2 * |r₂ - r₁| := fun φ hφ ↦ by
    have hmvt := (convex_Icc (0 : ℝ) (2 * π)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := w) (f' := fun ψ ↦ g ψ (ρ₂ ψ) - g ψ (ρ₁ ψ) - ε * (r₂ ^ 2 - r₁ ^ 2) * (-Q ψ * sin ψ))
      (C := K_w * ε ^ 2 * |r₂ - r₁|)
      (fun ψ hψ ↦ ((hρ₂_sol ψ hψ).sub (hρ₁_sol ψ hψ)).sub
        (((((hasDerivAt_quadPolarProfile G₂ δ ψ).const_mul (ε * (r₁ + r₂))).const_add 1).const_mul
          (r₂ - r₁)).congr_deriv (by dsimp only [Q]; ring)).hasDerivWithinAt)
      (fun ψ hψ ↦ by
        have h1m := hρ₁_in ψ hψ; have h2m := hρ₂_in ψ hψ
        rw [Real.norm_eq_abs]; dsimp only [g]
        rw [polarClampedField_of_mem Δ h2m ψ, polarClampedField_of_mem Δ h1m ψ]
        have hlip_ψ : |Δ (ρ₂ ψ * cos ψ) (-ρ₂ ψ * sin ψ) - Δ (ρ₁ ψ * cos ψ) (-ρ₁ ψ * sin ψ)| ≤
            3 * B₁_c * ε * |r₂ - r₁| :=
          (hΔ_lip ψ (ρ₁ ψ) h1m (ρ₂ ψ) h2m).trans
            ((mul_le_mul_of_nonneg_left (hδρ_le ψ hψ) (mul_nonneg hB1 hε_pos.le)).trans_eq
              (by ring))
        have hed_ψ := (abs_oscillatorPert_tail_diff_le hl hlu hCE' hε_one hRb hSb hE_deriv
          hE_dbound ψ h1m h2m).1.trans
          ((mul_le_mul_of_nonneg_left (hδρ_le ψ hψ) (by positivity)).trans_eq
            (show (K_S + 12 * u ^ 2 * K_R + C_E') * ε ^ 2 * (3 * |r₂ - r₁|) =
              K_e' * ε ^ 2 * |r₂ - r₁| by rw [hKe'_eq]; ring))
        rw [hKw_eq]
        exact oscillator_w_deriv_bound hl hlu hB1 hε_pos hε_one h1m h2m
          (abs_sin_le_one ψ) (abs_cos_le_one ψ) (hQb ψ) (hden_mem ψ (ρ₁ ψ) h1m).1
          (hden_mem ψ (ρ₂ ψ) h2m).1 rfl rfl
          (by dsimp only [Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q]; ring)
          (by dsimp only [Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q]; ring)
          (hΔ_bd ψ (ρ₁ ψ) h1m) (hΔ_bd ψ (ρ₂ ψ) h2m) hlip_ψ hed_ψ
          (hρ₁_close ψ hψ) (hρ₂_close ψ hψ) (hδρ_le ψ hψ) (hδρ_first ψ hψ))
      ⟨le_rfl, h2pi⟩ hφ
    have hw0 : w 0 = 0 := by dsimp only [w]; simp [hρ₁_0, hρ₂_0]
    rw [hw0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hφ.1] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hφ.2 (by positivity)).trans_eq
      (by rw [hCw_eq]; ring))
  exact ⟨hδρ_le, hδρ_first, hw_le⟩

private lemma oscillator_diff_return_step
    {l u τ δ K_Q K_R K_S K_Φ C_E C_E' B₀_c B₁_c C₁ C₁_diff K_e K_e' C_traj C_w K_diff r₁ r₂ : ℝ}
    {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E dE : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ0 : 0 < δ) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E')
    (hB0 : 0 ≤ B₀_c) (hB1 : 0 ≤ B₁_c) (hKe : 0 ≤ K_e) (hKe' : 0 ≤ K_e')
    (hε_pos : 0 < Real.sqrt |τ|) (hε_one : Real.sqrt |τ| ≤ 1)
    (hr₁ : r₁ ∈ Icc l u) (hr₂ : r₂ ∈ Icc l u)
    (hKe_eq : K_e = (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E)
    (hKe'_eq : K_e' = 3 * (K_S + 12 * u ^ 2 * K_R + C_E'))
    (hKdiff_eq : K_diff =
      K_Q * (4 * u ^ 3 * K_Φ ^ 2 + (4 + 2 * u * K_Φ) * C_traj + (4 * u + u ^ 2 * K_Φ) * C_w) +
      K_S * C₁_diff + (12 * u ^ 2 * C₁_diff + 19 * u * C₁) * K_R + 3 * C_E' +
      ((12 * u ^ 2 * C₁_diff + 19 * u * C₁) * K_Q ^ 2 + 2 * K_Q * (3 * K_e + 2 * u * K_e') +
        (4 * u * K_e * K_e' + 3 * K_e ^ 2) / (l / 2) ^ 2) +
      (4 / (l / 2) ^ 4) *
        (36 * u ^ 2 * B₀_c ^ 2 * B₁_c + 12 * u * B₀_c ^ 3 +
          12 * u * B₀_c ^ 3 * B₁_c + 3 * B₀_c ^ 4))
    (hQb : ∀ φ, |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q)
    (hRb : ∀ φ, |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R)
    (hΦb : ∀ φ, |quadPolarProfile G₂ δ φ| ≤ K_Φ)
    (hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S)
    (hE_bound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3)
    (hE_deriv : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) (dE φ s) s)
    (hE_dbound : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u), |dE φ s| ≤ C_E' * Real.sqrt |τ| ^ 3)
    (hΔ_bd : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ)| ≤ B₀_c * Real.sqrt |τ|)
    (hden_mem : ∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
      1 - oscillatorPert G₂ G₃ E τ δ (s * cos φ) (-s * sin φ) * cos φ / s ∈ Icc (1 / 2) (3 / 2))
    (hΔ_joint : ContinuousOn
      (fun p : ℝ × ℝ ↦ oscillatorPert G₂ G₃ E τ δ (p.2 * cos p.1) (-p.2 * sin p.1))
      (univ ×ˢ Icc (l / 2) (2 * u)))
    (hΔ_lip : ∀ φ, ∀ s₁ ∈ Icc (l / 2) (2 * u), ∀ s₂ ∈ Icc (l / 2) (2 * u),
      |oscillatorPert G₂ G₃ E τ δ (s₂ * cos φ) (-s₂ * sin φ) -
        oscillatorPert G₂ G₃ E τ δ (s₁ * cos φ) (-s₁ * sin φ)| ≤
        B₁_c * Real.sqrt |τ| * |s₂ - s₁|)
    (hρ₁_cont : ContinuousOn ρ₁ (Icc 0 (2 * π))) (hρ₁_0 : ρ₁ 0 = r₁)
    (hρ₁_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ₁ (Icc 0 (2 * π)))
    (hρ₁_end : ρ₁ (2 * π) = ODE.poincareReturnMap
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) 0 (2 * π) r₁)
    (hρ₁_in : ∀ φ ∈ Icc 0 (2 * π), ρ₁ φ ∈ Icc (l / 2) (2 * u))
    (hρ₁_close : ∀ φ ∈ Icc 0 (2 * π), |ρ₁ φ - r₁| ≤ C₁ * Real.sqrt |τ|)
    (hρ₂_cont : ContinuousOn ρ₂ (Icc 0 (2 * π))) (hρ₂_0 : ρ₂ 0 = r₂)
    (hρ₂_sol : ODE.IsNonautODESolOn
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) ρ₂ (Icc 0 (2 * π)))
    (hρ₂_end : ρ₂ (2 * π) = ODE.poincareReturnMap
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) 0 (2 * π) r₂)
    (hρ₂_in : ∀ φ ∈ Icc 0 (2 * π), ρ₂ φ ∈ Icc (l / 2) (2 * u))
    (htraj₂ : ∀ φ ∈ Icc 0 (2 * π),
      |ρ₂ φ - (r₂ + Real.sqrt |τ| * r₂ ^ 2 * quadPolarProfile G₂ δ φ)| ≤
        C_traj * Real.sqrt |τ| ^ 2)
    (hδρ_le : ∀ φ ∈ Icc 0 (2 * π), |ρ₂ φ - ρ₁ φ| ≤ 3 * |r₂ - r₁|)
    (hδρ_first : ∀ φ ∈ Icc 0 (2 * π),
      |(ρ₂ φ - ρ₁ φ) - (r₂ - r₁)| ≤ C₁_diff * Real.sqrt |τ| * |r₂ - r₁|)
    (hw_le : ∀ φ ∈ Icc 0 (2 * π),
      |(ρ₂ φ - ρ₁ φ) - (r₂ - r₁) * (1 + Real.sqrt |τ| * (r₁ + r₂) * quadPolarProfile G₂ δ φ)| ≤
        C_w * Real.sqrt |τ| ^ 2 * |r₂ - r₁|) :
    let ε := Real.sqrt |τ|
    let P := ODE.poincareReturnMap
      (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) 0 (2 * π)
    |P r₂ - P r₁ -
      (r₂ - r₁) * (1 + 2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) -
          (p3EffIntegral G₂ G₃ δ / δ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2)))| ≤
      (2 * π * K_diff) * ε ^ 3 * |r₂ - r₁| := by
  intro ε P
  have hl' : 0 < l / 2 := by linarith
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hKS : 0 ≤ K_S := (abs_nonneg _).trans hSb
  have hKR : 0 ≤ K_R := (abs_nonneg _).trans (hRb 0)
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  let Q : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))
  let R : ℝ → ℝ := fun φ ↦ (1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))
  let Φ : ℝ → ℝ := quadPolarProfile G₂ δ
  let I_lead : ℝ → ℝ → ℝ := fun r φ ↦
    ε * r ^ 2 * (-Q φ * sin φ) + 2 * ε ^ 2 * r ^ 3 * Φ φ * (-Q φ * sin φ) +
    ε ^ 2 * ((Real.sign τ / Real.sqrt δ) * r * sin φ ^ 2 - r ^ 3 * R φ * sin φ) +
    ε ^ 2 * r ^ 3 * (-Q φ ^ 2 * sin φ * cos φ)
  have hI_cont (r : ℝ) : Continuous (I_lead r) := by
    have hQc := continuous_quadPolar G₂ δ; have hRc := continuous_cubicPolar G₃ δ
    have hΦc := continuous_quadPolarProfile G₂ δ
    exact (((continuous_const.mul (hQc.neg.mul continuous_sin)).add
      ((continuous_const.mul hΦc).mul (hQc.neg.mul continuous_sin))).add
      (continuous_const.mul ((continuous_const.mul (continuous_sin.pow 2)).sub
        ((continuous_const.mul hRc).mul continuous_sin)))).add
      (continuous_const.mul ((((hQc.pow 2).neg).mul continuous_sin).mul continuous_cos))
  have hgρ_cont {ρ : ℝ → ℝ} (hρc : ContinuousOn ρ (Icc 0 (2 * π)))
      (hρm : ∀ φ ∈ Icc 0 (2 * π), ρ φ ∈ Icc (l / 2) (2 * u)) :
      ContinuousOn (fun φ ↦ g φ (ρ φ)) (Icc 0 (2 * π)) := by
    have hΔρ : ContinuousOn (fun φ ↦ Δ (ρ φ * cos φ) (-ρ φ * sin φ)) (Icc 0 (2 * π)) :=
      hΔ_joint.comp (continuousOn_id.prodMk hρc) fun φ hφ ↦ ⟨mem_univ _, hρm φ hφ⟩
    exact ((hΔρ.neg.mul continuous_sin.continuousOn).div
      (continuousOn_const.sub ((hΔρ.mul continuous_cos.continuousOn).div hρc
        fun φ hφ ↦ (hl'.trans_le (hρm φ hφ).1).ne'))
      fun φ hφ ↦ show 1 - Δ (ρ φ * cos φ) (-ρ φ * sin φ) * cos φ / ρ φ ≠ 0 by
        linarith only [(hden_mem φ (ρ φ) (hρm φ hφ)).1]).congr
      fun φ hφ ↦ polarClampedField_of_mem Δ (hρm φ hφ) φ
  have hgρ₁_c := hgρ_cont hρ₁_cont hρ₁_in; have hgρ₂_c := hgρ_cont hρ₂_cont hρ₂_in
  have hftc₁ : ∫ φ in (0 : ℝ)..(2 * π), g φ (ρ₁ φ) = P r₁ - r₁ := by
    dsimp only [P]; rw [← hρ₁_end, ← hρ₁_0]
    exact integral_eq_sub_of_hasDerivAt_of_le h2pi hρ₁_cont
      (fun φ hφ ↦ hρ₁_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      (hgρ₁_c.intervalIntegrable_of_Icc h2pi)
  have hftc₂ : ∫ φ in (0 : ℝ)..(2 * π), g φ (ρ₂ φ) = P r₂ - r₂ := by
    dsimp only [P]; rw [← hρ₂_end, ← hρ₂_0]
    exact integral_eq_sub_of_hasDerivAt_of_le h2pi hρ₂_cont
      (fun φ hφ ↦ hρ₂_sol.hasDerivAt_of_mem_interior (by rwa [interior_Icc]))
      (hgρ₂_c.intervalIntegrable_of_Icc h2pi)
  have hdiff_eq : P r₂ - P r₁ -
      (r₂ - r₁) * (1 + 2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) -
          (p3EffIntegral G₂ G₃ δ / δ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2))) =
      ∫ φ in (0 : ℝ)..(2 * π), ((g φ (ρ₂ φ) - I_lead r₂ φ) - (g φ (ρ₁ φ) - I_lead r₁ φ)) := by
    rw [intervalIntegral.integral_sub
      ((hgρ₂_c.intervalIntegrable_of_Icc h2pi).sub ((hI_cont r₂).intervalIntegrable _ _))
      ((hgρ₁_c.intervalIntegrable_of_Icc h2pi).sub ((hI_cont r₁).intervalIntegrable _ _)),
      intervalIntegral.integral_sub (hgρ₂_c.intervalIntegrable_of_Icc h2pi)
        ((hI_cont r₂).intervalIntegrable _ _),
      intervalIntegral.integral_sub (hgρ₁_c.intervalIntegrable_of_Icc h2pi)
        ((hI_cont r₁).intervalIntegrable _ _),
      hftc₁, hftc₂, integral_oscillator_lead_eq G₂ G₃ hδ0, integral_oscillator_lead_eq G₂ G₃ hδ0]
    ring
  rw [hdiff_eq]
  have hpt_bd : ∀ φ ∈ Icc (0 : ℝ) (2 * π),
      |(g φ (ρ₂ φ) - I_lead r₂ φ) - (g φ (ρ₁ φ) - I_lead r₁ φ)| ≤ K_diff * ε ^ 3 * |r₂ - r₁| := by
    intro φ hφ
    have hρ₁m := hρ₁_in φ hφ; have hρ₂m := hρ₂_in φ hφ
    dsimp only [g]
    rw [polarClampedField_of_mem Δ hρ₂m φ, polarClampedField_of_mem Δ hρ₁m φ]
    obtain ⟨he_d0, hE_d0⟩ := abs_oscillatorPert_tail_diff_le hl hlu hCE' hε_one hRb hSb
      hE_deriv hE_dbound φ hρ₁m hρ₂m
    have hd_lip' : |Δ (ρ₂ φ * cos φ) (-ρ₂ φ * sin φ) - Δ (ρ₁ φ * cos φ) (-ρ₁ φ * sin φ)| ≤
        3 * B₁_c * ε * |r₂ - r₁| :=
      (hΔ_lip φ (ρ₁ φ) hρ₁m (ρ₂ φ) hρ₂m).trans
        ((mul_le_mul_of_nonneg_left (hδρ_le φ hφ) (mul_nonneg hB1 hε_pos.le)).trans_eq (by ring))
    have he_d' := he_d0.trans
      ((mul_le_mul_of_nonneg_left (hδρ_le φ hφ) (by positivity)).trans_eq
        (show (K_S + 12 * u ^ 2 * K_R + C_E') * ε ^ 2 * (3 * |r₂ - r₁|) =
          K_e' * ε ^ 2 * |r₂ - r₁| by rw [hKe'_eq]; ring))
    have hE_d' := hE_d0.trans
      ((mul_le_mul_of_nonneg_left (hδρ_le φ hφ) (mul_nonneg hCE' (pow_nonneg hε_pos.le 3))).trans_eq
        (show C_E' * ε ^ 3 * (3 * |r₂ - r₁|) = 3 * C_E' * ε ^ 3 * |r₂ - r₁| by ring))
    have he₁_bd := abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound φ hρ₁m
    have he₂_bd := abs_oscillatorPert_tail_le hl hlu hKS hCE hε_one hRb hSb hE_bound φ hρ₂m
    rw [← hKe_eq] at he₁_bd he₂_bd
    rw [hKdiff_eq]
    exact oscillator_diff_pt_bound hl hlu hB0 hB1 hKe hKe' hε_pos hε_one hr₁ hr₂ hρ₁m hρ₂m
      (abs_sin_le_one φ) (abs_cos_le_one φ) (hQb φ) (hRb φ) (hΦb φ) hSb
      (hden_mem φ (ρ₁ φ) hρ₁m).1 (hden_mem φ (ρ₂ φ) hρ₂m).1 rfl rfl
      (by dsimp only [Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q, R]; ring)
      (by dsimp only [Δ]; rw [oscillatorPert_polar_eq]; dsimp only [ε, Q, R]; ring) rfl rfl
      (hΔ_bd φ (ρ₁ φ) hρ₁m) (hΔ_bd φ (ρ₂ φ) hρ₂m) hd_lip' he₁_bd he₂_bd he_d' hE_d'
      (hρ₁_close φ hφ) (htraj₂ φ hφ) (hδρ_le φ hφ) (hδρ_first φ hφ) (hw_le φ hφ)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun φ ↦ (g φ (ρ₂ φ) - I_lead r₂ φ) - (g φ (ρ₁ φ) - I_lead r₁ φ))
    (C := K_diff * ε ^ 3 * |r₂ - r₁|) (fun φ (hφ_ioc : φ ∈ uIoc (0 : ℝ) (2 * π)) ↦ by
      rw [uIoc_of_le h2pi] at hφ_ioc
      simpa only [Real.norm_eq_abs] using hpt_bd φ ⟨hφ_ioc.1.le, hφ_ioc.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h2pi] at hnorm
  linarith only [hnorm,
    show K_diff * ε ^ 3 * |r₂ - r₁| * (2 * π) = (2 * π * K_diff) * ε ^ 3 * |r₂ - r₁| by ring]

/-- Uniform third-order difference expansion of the oscillator Poincaré return map:
`|P r₂ - P r₁ - (r₂ - r₁) * (1 + 2π ε² ((sign τ / (2√δ)) - (p3Eff / δ) * (r₂² + r₂ r₁ + r₁²)))| ≤
C_diff * ε³ * |r₂ - r₁|` for `r₁, r₂ ∈ [l, u]`. -/
theorem poincareReturnMap_oscillator_diff_asymptotic
    {l u δ_min δ_max M₂ M₃ C_E C_E' : ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E') :
    ∃ ε₀ > 0, ∃ C_diff > 0,
      ∀ {τ δ : ℝ} {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ},
        0 < Real.sqrt |τ| → Real.sqrt |τ| ≤ ε₀ →
        δ ∈ Icc δ_min δ_max → ‖G₂‖ ≤ M₂ → ‖G₃‖ ≤ M₃ →
        (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (s * cos φ) (-s * sin φ)) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧
            |dE| ≤ C_E' * Real.sqrt |τ| ^ 3) →
        ∀ {r₁ r₂ : ℝ}, r₁ ∈ Icc l u → r₂ ∈ Icc l u →
          let ε := Real.sqrt |τ|
          let P := ODE.poincareReturnMap
            (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) 0 (2 * π)
          |P r₂ - P r₁ -
            (r₂ - r₁) * (1 + 2 * π * ε ^ 2 *
              ((Real.sign τ / (2 * Real.sqrt δ)) -
                (p3EffIntegral G₂ G₃ δ / δ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2)))| ≤
            C_diff * ε ^ 3 * |r₂ - r₁| := by
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  obtain ⟨ε₀_a, hε₀_a, B₀_a, hB0_a, C_traj, hCtr, _, _, hret_a⟩ :=
    poincareReturnMap_oscillator_asymptotic hl hlu hδ_min hδ_le hM₂ hM₃ hCE hCE'
  obtain ⟨K_Q, hKQ_def⟩ : ∃ x, x = (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max) := ⟨_, rfl⟩
  obtain ⟨K_R, hKR_def⟩ :
      ∃ x, x = (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max) := ⟨_, rfl⟩
  obtain ⟨K_S, hKS_def⟩ : ∃ x, x = 1 / Real.sqrt δ_min := ⟨_, rfl⟩
  obtain ⟨K_Φ, hKΦ_def⟩ : ∃ x, x = (M₂ / δ_min) * (1 + Real.sqrt δ_max + 3 * δ_max) := ⟨_, rfl⟩
  obtain ⟨B₀_c, hB0_def⟩ :
      ∃ x, x = (2 * u) ^ 2 * K_Q + (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E := ⟨_, rfl⟩
  obtain ⟨B₁_c, hB1_def⟩ :
      ∃ x, x = 2 * (2 * u) * K_Q + K_S + 3 * (2 * u) ^ 2 * K_R + C_E' := ⟨_, rfl⟩
  obtain ⟨L_c, hLc_def⟩ : ∃ x, x = 8 * B₁_c + 12 * (B₀_c / (l / 2)) := ⟨_, rfl⟩
  obtain ⟨C₁, hC1_def⟩ : ∃ x, x = 4 * π * max B₀_a B₀_c := ⟨_, rfl⟩
  obtain ⟨C₁_diff, hC1d_def⟩ : ∃ x, x = 6 * π * L_c := ⟨_, rfl⟩
  obtain ⟨K_e, hKe_def⟩ : ∃ x, x = (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E := ⟨_, rfl⟩
  obtain ⟨K_e', hKe'_def⟩ : ∃ x, x = 3 * (K_S + 12 * u ^ 2 * K_R + C_E') := ⟨_, rfl⟩
  obtain ⟨K_w, hKw_def⟩ : ∃ x, x =
      (4 / (l / 2) ^ 2) * (12 * u * B₀_c * B₁_c + 3 * B₀_c ^ 2 + 3 * B₀_c ^ 2 * B₁_c) +
        (4 * u * C₁_diff + 2 * C₁) * K_Q + K_e' := ⟨_, rfl⟩
  obtain ⟨C_w, hCw_def⟩ : ∃ x, x = 2 * π * K_w := ⟨_, rfl⟩
  obtain ⟨K_diff, hKdiff_def⟩ : ∃ x, x =
      K_Q * (4 * u ^ 3 * K_Φ ^ 2 + (4 + 2 * u * K_Φ) * C_traj + (4 * u + u ^ 2 * K_Φ) * C_w) +
      K_S * C₁_diff + (12 * u ^ 2 * C₁_diff + 19 * u * C₁) * K_R + 3 * C_E' +
      ((12 * u ^ 2 * C₁_diff + 19 * u * C₁) * K_Q ^ 2 + 2 * K_Q * (3 * K_e + 2 * u * K_e') +
        (4 * u * K_e * K_e' + 3 * K_e ^ 2) / (l / 2) ^ 2) +
      (4 / (l / 2) ^ 4) *
        (36 * u ^ 2 * B₀_c ^ 2 * B₁_c + 12 * u * B₀_c ^ 3 +
          12 * u * B₀_c ^ 3 * B₁_c + 3 * B₀_c ^ 4) := ⟨_, rfl⟩
  have hKQ : 0 ≤ K_Q := by rw [hKQ_def]; positivity
  have hKR : 0 ≤ K_R := by rw [hKR_def]; positivity
  have hKS : 0 < K_S := by rw [hKS_def]; positivity
  have hKΦ : 0 ≤ K_Φ := by rw [hKΦ_def]; positivity
  have hB0 : 0 < B₀_c := by rw [hB0_def]; positivity
  have hB1 : 0 < B₁_c := by rw [hB1_def]; positivity
  have hLc : 0 < L_c := by rw [hLc_def]; positivity
  have hC1 : 0 < C₁ := by rw [hC1_def]; positivity
  have hC1d : 0 < C₁_diff := by rw [hC1d_def]; positivity
  have hKe : 0 < K_e := by rw [hKe_def]; positivity
  have hKe' : 0 < K_e' := by rw [hKe'_def]; positivity
  have hKw : 0 < K_w := by rw [hKw_def]; positivity
  have hCw : 0 < C_w := by rw [hCw_def]; positivity
  have hKdiff : 0 < K_diff := by rw [hKdiff_def]; positivity
  set ε₀ := min ε₀_a (min 1 (min ((l / 4) / B₀_c) (1 / (2 * π * L_c))))
  refine ⟨ε₀, lt_min hε₀_a (lt_min zero_lt_one (lt_min (by positivity) (by positivity))),
    2 * π * K_diff, mul_pos (by positivity) hKdiff, ?_⟩
  intro τ δ G₂ G₃ E hε_pos hε_le hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex r₁ r₂ hr₁ hr₂
  set ε := Real.sqrt |τ|
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  simp only [ε₀, le_min_iff] at hε_le
  obtain ⟨hε_a, hε_one, hε_b, hε_g⟩ := hε_le
  have hsmall : B₀_c * ε ≤ l / 4 := by linarith only [(le_div_iff₀ hB0).mp hε_b, mul_comm ε B₀_c]
  have hgr_small : L_c * ε * (2 * π) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * π * L_c)).mp hε_g
    linarith only [h1, show L_c * ε * (2 * π) = ε * (2 * π * L_c) by ring]
  obtain ⟨dE, hE_deriv, hE_dbound⟩ := choose_radial_deriv hE_deriv_ex
  have hbounds := oscillatorPert_polar_bounds hl hlu hδ_min hδ hG₂ hG₃ hCE hCE' hε_pos hε_one
    hE_cont hE_bound hE_deriv hE_dbound
    (by rwa [← hKQ_def, ← hKS_def, ← hKR_def, ← hB0_def])
  dsimp only at hbounds
  rw [← hKQ_def, ← hKS_def, ← hKR_def, ← hB0_def, ← hB1_def, ← hLc_def] at hbounds
  obtain ⟨hΔ_bd, hden_mem, -, hg_lip, -, hΔ_joint, hΔ_lip⟩ := hbounds
  obtain ⟨ρ₁, hρ₁_cont, hρ₁_0, hρ₁_sol, hρ₁_end, hρ₁_cl0, hρ₁_in, -, -⟩ :=
    hret_a hε_pos hε_a hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex hr₁
  obtain ⟨ρ₂, hρ₂_cont, hρ₂_0, hρ₂_sol, hρ₂_end, hρ₂_cl0, hρ₂_in, htraj₂, -⟩ :=
    hret_a hε_pos hε_a hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex hr₂
  have hρ₁_close : ∀ φ ∈ Icc 0 (2 * π), |ρ₁ φ - r₁| ≤ C₁ * ε := fun φ hφ ↦ by
    rw [hC1_def]
    exact (hρ₁_cl0 φ hφ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hε_pos.le)
  have hρ₂_close : ∀ φ ∈ Icc 0 (2 * π), |ρ₂ φ - r₂| ≤ C₁ * ε := fun φ hφ ↦ by
    rw [hC1_def]
    exact (hρ₂_cl0 φ hφ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hε_pos.le)
  have hQb (φ : ℝ) : |(1 / δ) * (G₂ ⬝ᵥ monomialVec 2 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_Q := by
    rw [hKQ_def]; exact abs_quadPolar_le hδ_min hδ hG₂ φ
  have hRb (φ : ℝ) : |(1 / δ) * (G₃ ⬝ᵥ monomialVec 3 (cos φ) (-Real.sqrt δ * sin φ))| ≤ K_R := by
    rw [hKR_def]; exact abs_cubicPolar_le hδ_min hδ hG₃ φ
  have hΦb (φ : ℝ) : |quadPolarProfile G₂ δ φ| ≤ K_Φ := by
    rw [hKΦ_def]; exact abs_quadPolarProfile_le hδ_min hδ hG₂ φ
  have hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S := by
    rw [hKS_def]
    exact abs_div_le_div (Real.sqrt_pos.mpr hδ_min) (abs_sign_le_one τ) (Real.sqrt_le_sqrt hδ.1)
  obtain ⟨hδρ_le, hδρ_first, hw_le⟩ := oscillator_diff_variational_bounds hl hlu hCE' hB0.le hB1.le
    hLc.le hε_pos hε_one hgr_small hC1d_def hKe'_def hKw_def hCw_def hQb hRb hSb hE_deriv
    hE_dbound hΔ_bd hden_mem hg_lip hΔ_lip hρ₁_cont hρ₁_0 hρ₁_sol hρ₁_in hρ₁_close
    hρ₂_cont hρ₂_0 hρ₂_sol hρ₂_in hρ₂_close
  exact oscillator_diff_return_step hl hlu hδ0 hCE hCE' hB0.le hB1.le hKe.le hKe'.le hε_pos hε_one
    hr₁ hr₂ hKe_def hKe'_def hKdiff_def hQb hRb hΦb hSb hE_bound hE_deriv hE_dbound hΔ_bd
    hden_mem hΔ_joint hΔ_lip hρ₁_cont hρ₁_0 hρ₁_sol hρ₁_end hρ₁_in hρ₁_close
    hρ₂_cont hρ₂_0 hρ₂_sol hρ₂_end hρ₂_in htraj₂ hδρ_le hδρ_first hw_le

end Papers.arxiv_2504_00268
