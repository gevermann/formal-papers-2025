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
public import Papers.arxiv_2504_00268.OscillatorLifting
public import Papers.arxiv_2504_00268.OscillatorReturnDiff
public import Papers.arxiv_2504_00268.PoincareOscillator

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Limit-Cycle Existence, Uniqueness, Stability, and Nonexistence for the Perturbed Oscillator

Completes the rigorous Poincaré return-map analysis for the perturbed planar oscillator
`\eqref{varsigma2}` of `arXiv:2504.00268`, combining the third-order return-map asymptotic and
difference expansions from `OscillatorReturnDiff` with the polar-to-Cartesian lifting, isolation,
and period estimates from `OscillatorLifting`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2504.00268».oscillator_fixedPoint_and_stability`: existence and uniqueness of the
  fixed point `r* ∈ (l, u)` with `|r* - r₀| ≤ C_r * ε`, supercritical (`τ > 0`) strict contraction
  and exponential convergence, and subcritical (`τ < 0`) strict expansion and instability.
* `Papers.«arxiv-2504.00268».oscillator_limit_cycle_exists`: master limit-cycle existence,
  uniqueness, stability, sinusoidal approximation, sharp `G₂ = 0` period/frequency, and annulus
  isolation theorem for `\eqref{varsigma2}` when `sign τ = sign p3EffIntegral`.
* `Papers.«arxiv-2504.00268».oscillator_no_limit_cycle_opposite_sign`: nonexistence of fixed
  points of `P` and periodic orbits of `\eqref{varsigma2}` in `[l, u]` when
  `sign τ = -sign p3EffIntegral`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{varsigma2}`, `\label{3rdLC}`): limit-cycle existence, uniqueness, stability,
    waveform approximation, period/frequency asymptotics, and opposite-sign nonexistence.
-/

public section

open Filter Function intervalIntegral Matrix Metric Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2504_00268

/-! ### 1. Fixed Point Existence, Uniqueness, and Stability (Case A) -/

private lemma lead_coeff_eq {τ δ p3 : ℝ} (hδ : 0 < δ)
    (hsign : Real.sign τ = Real.sign p3) :
    p3 / δ = (Real.sign τ / (2 * Real.sqrt δ)) / (kbmSteadyRadius δ p3 ^ 2) := by
  have hr₀_sq : kbmSteadyRadius δ p3 ^ 2 = Real.sqrt δ / (2 * |p3|) := by
    rw [kbmSteadyRadius_apply]; exact Real.sq_sqrt (by positivity)
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  rw [hr₀_sq, hsign, div_div_div_eq, mul_assoc 2, hsq, mul_left_comm, sign_mul_abs,
    mul_div_mul_left _ _ two_ne_zero]

private lemma drift_mag_lower {l u δ sδ_max r₀ r d : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) (hsδ_le : Real.sqrt δ ≤ sδ_max)
    (hr_ge : l ≤ r) (hr₀_ge : l ≤ r₀) (hr₀_le : r₀ ≤ u)
    (hd_nn : 0 ≤ d) (hsep : d ≤ |r₀ - r|) :
    (l ^ 2 * d) / (sδ_max * u ^ 2) ≤ (1 / (2 * Real.sqrt δ)) * r * |1 - r ^ 2 / r₀ ^ 2| := by
  have hr_pos : 0 < r := hl.trans_le hr_ge
  have hr₀_pos : 0 < r₀ := hl.trans_le hr₀_ge
  have hu0 : 0 < u := hr₀_pos.trans_le hr₀_le
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ_max : 0 < sδ_max := hsδ_pos.trans_le hsδ_le
  have hfac : |1 - r ^ 2 / r₀ ^ 2| = |r₀ - r| * (r₀ + r) / r₀ ^ 2 := by
    rw [show 1 - r ^ 2 / r₀ ^ 2 = (r₀ - r) * (r₀ + r) / r₀ ^ 2 by field_simp [hr₀_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos (by linarith only [hr₀_pos, hl, hr_ge] : 0 < r₀ + r),
      abs_of_pos (sq_pos_of_pos hr₀_pos)]
  rw [hfac]
  have hnum : d * (2 * l) ≤ |r₀ - r| * (r₀ + r) :=
    mul_le_mul hsep (by linarith only [hr_ge, hr₀_ge]) (by linarith only [hl]) (abs_nonneg _)
  have hdiv : d * (2 * l) / u ^ 2 ≤ |r₀ - r| * (r₀ + r) / r₀ ^ 2 :=
    (div_le_div_of_nonneg_left (mul_nonneg hd_nn (by linarith only [hl]))
      (sq_pos_of_pos hr₀_pos) (pow_le_pow_left₀ hr₀_pos.le hr₀_le 2)).trans
      (div_le_div_of_nonneg_right hnum (sq_nonneg r₀))
  have hinv : 1 / (2 * sδ_max) ≤ 1 / (2 * Real.sqrt δ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hsδ_le])
  have hcoef : l / (2 * sδ_max) ≤ (1 / (2 * Real.sqrt δ)) * r := by
    calc l / (2 * sδ_max) = (1 / (2 * sδ_max)) * l := by ring
      _ ≤ (1 / (2 * Real.sqrt δ)) * r := mul_le_mul hinv hr_ge hl.le (by positivity)
  calc (l ^ 2 * d) / (sδ_max * u ^ 2)
    _ = (l / (2 * sδ_max)) * (d * (2 * l) / u ^ 2) := by field_simp [hsδ_max.ne', hu0.ne']
    _ ≤ ((1 / (2 * Real.sqrt δ)) * r) * (|r₀ - r| * (r₀ + r) / r₀ ^ 2) :=
        mul_le_mul hcoef hdiv (div_nonneg (mul_nonneg hd_nn (by linarith only [hl])) (sq_nonneg u))
          (by positivity)
    _ = (1 / (2 * Real.sqrt δ)) * r * (|r₀ - r| * (r₀ + r) / r₀ ^ 2) := rfl

/-- Case A (`sign τ = sign p3EffIntegral`) return-map theorem: existence and uniqueness of the
fixed point `r* ∈ (l, u)` with `|r* - r₀| ≤ C_r * ε`, supercritical (`τ > 0`) strict contraction
and exponential convergence on `[l₁, u]`, and subcritical (`τ < 0`) strict expansion and escape
from `[l₁, u]`, where `l₁ = max l ((2 / 3) * r₀)`. -/
theorem oscillator_fixedPoint_and_stability
    {l u η δ_min δ_max M₂ M₃ C_E C_E' m_p M_p : ℝ}
    (hl : 0 < l) (hlu : l < u) (hη : 0 < η) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E')
    (hmp : 0 < m_p) (hmp_le : m_p ≤ M_p) :
    ∃ ε₀ > 0, ∃ C_r > 0, ∃ c_stab > 0,
      ∀ {τ δ : ℝ} {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ},
        0 < Real.sqrt |τ| → Real.sqrt |τ| ≤ ε₀ →
        δ ∈ Icc δ_min δ_max → ‖G₂‖ ≤ M₂ → ‖G₃‖ ≤ M₃ →
        |p3EffIntegral G₂ G₃ δ| ∈ Icc m_p M_p →
        Real.sign τ = Real.sign (p3EffIntegral G₂ G₃ δ) →
        kbmSteadyRadius δ (p3EffIntegral G₂ G₃ δ) ∈ Icc (l + η) (u - η) →
        (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (s * cos φ) (-s * sin φ)) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧
            |dE| ≤ C_E' * Real.sqrt |τ| ^ 3) →
        let ε := Real.sqrt |τ|
        let r₀ := kbmSteadyRadius δ (p3EffIntegral G₂ G₃ δ)
        let l₁ := max l ((2 / 3) * r₀)
        let P := ODE.poincareReturnMap
          (polarClampedField (oscillatorPert G₂ G₃ E τ δ) (l / 2) (2 * u)) 0 (2 * π)
        ∃ rStar ∈ Ioo l u,
          P rStar = rStar ∧
          |rStar - r₀| ≤ C_r * ε ∧
          (∀ r ∈ Icc l u, P r = r → r = rStar) ∧
          (0 < τ →
            (∀ r ∈ Icc l₁ u, P r ∈ Icc l₁ u) ∧
            (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
              |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁|) ∧
            (∀ r ∈ Icc l₁ u, ∀ k : ℕ,
              |P^[k] r - rStar| ≤ (1 - c_stab * ε ^ 2) ^ k * |r - rStar|) ∧
            (∀ r ∈ Icc l₁ u, Tendsto (fun k ↦ P^[k] r) atTop (nhds rStar))) ∧
          (τ < 0 →
            (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
              (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁|) ∧
            (∀ r ∈ Icc l₁ u, r ≠ rStar → ∃ k : ℕ, P^[k] r ∉ Icc l₁ u)) := by
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  have hMp : 0 < M_p := hmp.trans_le hmp_le
  obtain ⟨ε₀_a, hε₀_a, _, _, _, _, C_4, hC4, hret_a⟩ :=
    poincareReturnMap_oscillator_asymptotic hl hlu hδ_min hδ_le hM₂ hM₃ hCE hCE'
  obtain ⟨ε₀_d, hε₀_d, C_diff, hCdiff, hdiff_a⟩ :=
    poincareReturnMap_oscillator_diff_asymptotic hl hlu hδ_min hδ_le hM₂ hM₃ hCE hCE'
  set sδ_max := Real.sqrt δ_max; set sδ_min := Real.sqrt δ_min
  have hsδ_max : 0 < sδ_max := Real.sqrt_pos.mpr hδmax
  have hsδ_min : 0 < sδ_min := Real.sqrt_pos.mpr hδ_min
  set B₀_c := (2 * u) ^ 2 * ((M₂ / δ_min) * (1 + sδ_max + δ_max)) + (2 * u) * (1 / sδ_min) +
    (2 * u) ^ 3 * ((M₃ / δ_min) * (1 + sδ_max + δ_max + δ_max * sδ_max)) + C_E
  set K_4 := C_4 / (2 * π)
  set C_r := (2 * sδ_max * u ^ 2 * (K_4 + 1)) / l ^ 2
  set c_stab := π / (6 * sδ_max)
  set γ_margin := min η (l / 3)
  set c_bdry := (l ^ 2 * γ_margin) / (sδ_max * u ^ 2)
  set M_lip := 2 * π * (1 / (2 * sδ_min) + (M_p / δ_min) * (3 * u ^ 2))
  have hB0c : 0 < B₀_c := by positivity
  have hK4 : 0 < K_4 := by positivity
  have hCr : 0 < C_r := by positivity
  have hcs : 0 < c_stab := by positivity
  have hγm : 0 < γ_margin := lt_min hη (by linarith)
  have hcb : 0 < c_bdry := by positivity
  have hMl : 0 < M_lip := by positivity
  set ε₀ := min (min ε₀_a ε₀_d)
    (min (min 1 ((l / 4) / B₀_c))
      (min (min (γ_margin / (2 * C_r)) (c_bdry / (2 * K_4)))
        (min (c_stab / C_diff) (min (1 / (2 * (M_lip + C_diff)))
          ((5 * l) / (36 * sδ_max * K_4))))))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε₀_a hε₀_d)
    (lt_min (lt_min zero_lt_one (by positivity))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨ε₀, hε₀_pos, C_r, hCr, c_stab, hcs, ?_⟩
  intro τ δ G₂ G₃ E hε_pos hε_le hδ hG₂ hG₃ hp3 hsign hr₀ hE_cont hE_bound hE_deriv_ex
  set ε := Real.sqrt |τ|
  set p3 := p3EffIntegral G₂ G₃ δ
  set r₀ := kbmSteadyRadius δ p3
  set l₁ := max l ((2 / 3) * r₀)
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  let P := ODE.poincareReturnMap g 0 (2 * π)
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsδ_le : Real.sqrt δ ≤ sδ_max := Real.sqrt_le_sqrt hδ.2
  have hsδ_mm : sδ_min ≤ sδ_max := Real.sqrt_le_sqrt hδ_le
  have hγ_η : γ_margin ≤ η := min_le_left _ _
  have hγ_l : γ_margin ≤ l / 3 := min_le_right _ _
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < Real.sqrt |τ| := hε_pos
    rw [h0, abs_zero, Real.sqrt_zero] at this; exact lt_irrefl _ this
  have hr₀_ge_l : l ≤ r₀ := by linarith only [hη, hr₀.1]
  have hr₀_pos : 0 < r₀ := hl.trans_le hr₀_ge_l
  have hr₀_le_u : r₀ ≤ u := by linarith only [hη, hr₀.2]
  simp only [ε₀, le_min_iff] at hε_le
  obtain ⟨⟨hε_a, hε_d⟩, ⟨hε_one, hε_b⟩, ⟨hε_cr, hε_cb⟩, hε_cd, hε_ml, hε_l1⟩ := hε_le
  have hsmall : B₀_c * ε ≤ l / 4 := by linarith only [(le_div_iff₀ hB0c).mp hε_b, mul_comm ε B₀_c]
  have hCr_eps : C_r * ε ≤ γ_margin / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * C_r)).mp hε_cr
    linarith only [h1, show ε * (2 * C_r) = 2 * (C_r * ε) by ring]
  have hK4_bdry : K_4 * ε ≤ c_bdry / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * K_4)).mp hε_cb
    linarith only [h1, show ε * (2 * K_4) = 2 * (K_4 * ε) by ring]
  have hCd_eps : C_diff * ε ≤ c_stab := by
    linarith only [(le_div_iff₀ hCdiff).mp hε_cd, mul_comm ε C_diff]
  have hMl_eps : (M_lip + C_diff) * ε ^ 2 ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (M_lip + C_diff))).mp hε_ml
    have h2 : (M_lip + C_diff) * ε ≤ 1 / 2 := by
      linarith only [h1, show ε * (2 * (M_lip + C_diff)) = 2 * ((M_lip + C_diff) * ε) by ring]
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [hε_pos, hε_one]) (by positivity)).trans h2
  have hK4_l1 : K_4 * ε ≤ (5 * l) / (36 * sδ_max) := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 36 * sδ_max * K_4)).mp hε_l1
    rw [le_div_iff₀ (by positivity : 0 < 36 * sδ_max)]
    linarith only [h1, show K_4 * ε * (36 * sδ_max) = ε * (36 * sδ_max * K_4) by ring]
  obtain ⟨dE, hE_deriv, hE_dbound⟩ := choose_radial_deriv hE_deriv_ex
  obtain ⟨-, -, hg_cont, hg_lip, -, -, -⟩ :=
    oscillatorPert_polar_bounds hl hlu hδ_min hδ hG₂ hG₃ hCE hCE' hε_pos hε_one
      hE_cont hE_bound hE_deriv hE_dbound hsmall
  have hP_cont : Continuous P := ODE.continuous_poincareReturnMap (by positivity)
    (fun s ↦ by simpa only [zero_add] using (hg_cont s).continuousOn) (fun φ _ ↦ hg_lip φ)
  have hP_mono : StrictMono P := strictMono_poincareReturnMap_of_lipschitz
    (fun s ↦ (hg_cont s).continuousOn) (fun φ _ ↦ hg_lip φ)
  have hlead_r₀ : p3 / δ = (Real.sign τ / (2 * Real.sqrt δ)) / r₀ ^ 2 :=
    lead_coeff_eq hδ0 hsign
  have hret_r : ∀ r ∈ Icc l u,
      |P r - r - 2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) * r * (1 - r ^ 2 / r₀ ^ 2))| ≤
        2 * π * K_4 * ε ^ 3 := fun r hr ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, hret⟩ :=
      hret_a hε_pos hε_a hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex hr
    have heq : (Real.sign τ / (2 * Real.sqrt δ)) * r - (p3 / δ) * r ^ 3 =
        (Real.sign τ / (2 * Real.sqrt δ)) * r * (1 - r ^ 2 / r₀ ^ 2) := by
      rw [hlead_r₀]; field_simp [hr₀_pos.ne']
    have hC4_eq : C_4 = 2 * π * K_4 := by dsimp only [K_4]; field_simp [pi_ne_zero]
    change |P r - r - 2 * π * ε ^ 2 *
      ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3 / δ) * r ^ 3)| ≤ C_4 * ε ^ 3 at hret
    rwa [heq, hC4_eq] at hret
  have hdiff_r : ∀ r₁ ∈ Icc l u, ∀ r₂ ∈ Icc l u,
      |P r₂ - P r₁ - (r₂ - r₁) * (1 + 2 * π * ε ^ 2 *
        ((Real.sign τ / (2 * Real.sqrt δ)) * (1 - (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2)))| ≤
        C_diff * ε ^ 3 * |r₂ - r₁| := fun r₁ hr₁ r₂ hr₂ ↦ by
    have hd := hdiff_a hε_pos hε_d hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex hr₁ hr₂
    have heq : Real.sign τ / (2 * Real.sqrt δ) - p3 / δ * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) =
        (Real.sign τ / (2 * Real.sqrt δ)) * (1 - (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2) := by
      rw [hlead_r₀]; field_simp [hr₀_pos.ne']
    change |P r₂ - P r₁ - (r₂ - r₁) * (1 + 2 * π * ε ^ 2 *
      (Real.sign τ / (2 * Real.sqrt δ) - p3 / δ * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2)))| ≤
      C_diff * ε ^ 3 * |r₂ - r₁| at hd
    rwa [heq] at hd
  have hl₁_mem : l₁ ∈ Icc l u :=
    ⟨le_max_left _ _, max_le hlu.le (by linarith only [hr₀_pos, hr₀_le_u])⟩
  have hl₁_le_r₀ : l₁ ≤ r₀ - γ_margin :=
    max_le (by linarith only [hr₀.1, hγ_η]) (by linarith only [hr₀.1, hη, hγ_l])
  have hsub_Icc : Icc l₁ u ⊆ Icc l u := Icc_subset_Icc_left (le_max_left _ _)
  have hCd3 : C_diff * ε ^ 3 ≤ c_stab * ε ^ 2 :=
    (show C_diff * ε ^ 3 = (C_diff * ε) * ε ^ 2 by ring) ▸
      mul_le_mul_of_nonneg_right hCd_eps (sq_nonneg ε)
  have h1m_nn : 0 ≤ 1 - c_stab * ε ^ 2 := by
    have hcs_le : c_stab ≤ M_lip := by
      have h1 := one_div_le_one_div_of_le (by positivity : 0 < 2 * sδ_min)
        (by linarith only [hsδ_mm] : 2 * sδ_min ≤ 2 * sδ_max)
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < 2 * sδ_max)
        (by linarith only [hsδ_max] : 2 * sδ_max ≤ 12 * sδ_max)
      have h3 : 0 ≤ (M_p / δ_min) * (3 * u ^ 2) := by positivity
      dsimp only [c_stab, M_lip]
      nlinarith only [h1, h2, h3, pi_pos,
        show π / (6 * sδ_max) = 2 * π * (1 / (12 * sδ_max)) by ring]
    nlinarith only [hcs_le, hMl_eps, hCdiff, sq_nonneg ε]
  have hμ_ge_core : ∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
      1 / (6 * sδ_max) ≤
        (1 / (2 * Real.sqrt δ)) * ((r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2 - 1) := by
    intro r₁ hr₁ r₂ hr₂
    have hq_ge : (4 / 3 : ℝ) ≤ (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr₀_pos)]
      nlinarith only [(le_max_right l ((2 / 3) * r₀)).trans hr₁.1,
        (le_max_right l ((2 / 3) * r₀)).trans hr₂.1, hr₀_pos]
    have hinv : 1 / (2 * sδ_max) ≤ 1 / (2 * Real.sqrt δ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hsδ_le])
    have h2 := mul_le_mul hinv
      (by linarith only [hq_ge] : 1 / 3 ≤ (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2 - 1)
      (by norm_num) (by positivity)
    linarith only [h2, show (1 / (2 * sδ_max)) * (1 / 3) = 1 / (6 * sδ_max) by ring]
  have hcontr : 0 < τ → ∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
      |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁| := fun hτ r₁ hr₁ r₂ hr₂ ↦ by
    have hd := hdiff_r r₁ (hsub_Icc hr₁) r₂ (hsub_Icc hr₂)
    rw [Real.sign_of_pos hτ] at hd
    set μ := (1 / (2 * Real.sqrt δ)) * (1 - (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2)
    have hμ_le : μ ≤ -(1 / (6 * sδ_max)) := by
      have h := hμ_ge_core r₁ hr₁ r₂ hr₂
      have heq : μ = -((1 / (2 * Real.sqrt δ)) * ((r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2 - 1)) := by
        dsimp only [μ]; ring
      linarith only [h, heq]
    have hμ_lo : -(M_lip / (2 * π)) ≤ μ := by
      have hp_le : p3 / δ ≤ M_p / δ_min :=
        (div_le_div_of_nonneg_right ((le_abs_self p3).trans hp3.2) hδ0.le).trans
          (div_le_div_of_nonneg_left hMp.le hδ_min hδ.1)
      have hsum_le : r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 ≤ 3 * u ^ 2 := by
        nlinarith only [hl.le.trans (hsub_Icc hr₁).1, hl.le.trans (hsub_Icc hr₂).1, hr₁.2, hr₂.2]
      have h2 := mul_le_mul hp_le hsum_le
        (by nlinarith only [hl.le.trans (hsub_Icc hr₁).1, hl.le.trans (hsub_Icc hr₂).1])
        (by positivity)
      have hle := hlead_r₀; rw [Real.sign_of_pos hτ] at hle
      have hμ_eq : μ = 1 / (2 * Real.sqrt δ) - (p3 / δ) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) := by
        dsimp only [μ]; rw [hle]; field_simp [hr₀_pos.ne']
      have hMl_div : M_lip / (2 * π) = 1 / (2 * sδ_min) + (M_p / δ_min) * (3 * u ^ 2) := by
        dsimp only [M_lip]; field_simp [pi_ne_zero]
      rw [hμ_eq]
      linarith only [h2, hMl_div, show (0 : ℝ) < 1 / (2 * Real.sqrt δ) by positivity,
        show (0 : ℝ) < 1 / (2 * sδ_min) by positivity]
    have hfac_pos : 0 ≤ 1 + 2 * π * ε ^ 2 * μ := by
      have h1 := mul_le_mul_of_nonneg_left hμ_lo (by positivity : 0 ≤ 2 * π * ε ^ 2)
      have h1' : -(M_lip * ε ^ 2) ≤ 2 * π * ε ^ 2 * μ := by
        linarith only [h1, show 2 * π * ε ^ 2 * -(M_lip / (2 * π)) = -(M_lip * ε ^ 2) by
          field_simp [pi_ne_zero]]
      nlinarith only [h1', hMl_eps, hCdiff, sq_nonneg ε]
    have hfac_le : 1 + 2 * π * ε ^ 2 * μ ≤ 1 - 2 * c_stab * ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hμ_le (by positivity : 0 ≤ 2 * π * ε ^ 2)
      linarith only [h1, show 2 * π * ε ^ 2 * -(1 / (6 * sδ_max)) = -(2 * c_stab * ε ^ 2) by
        dsimp only [c_stab]; ring]
    have htri := abs_sub_abs_le_abs_sub (P r₂ - P r₁) ((r₂ - r₁) * (1 + 2 * π * ε ^ 2 * μ))
    rw [abs_mul, abs_of_nonneg hfac_pos] at htri
    nlinarith only [htri, hd, mul_le_mul_of_nonneg_right hfac_le (abs_nonneg (r₂ - r₁)),
      mul_le_mul_of_nonneg_right hCd3 (abs_nonneg (r₂ - r₁))]
  have hexp : τ < 0 → ∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
      (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁| := fun hτ r₁ hr₁ r₂ hr₂ ↦ by
    have hd := hdiff_r r₁ (hsub_Icc hr₁) r₂ (hsub_Icc hr₂)
    rw [Real.sign_of_neg hτ] at hd
    set μ := (-1 / (2 * Real.sqrt δ)) * (1 - (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2)
    have hμ_ge : 1 / (6 * sδ_max) ≤ μ := by
      have h := hμ_ge_core r₁ hr₁ r₂ hr₂
      have heq : μ = (1 / (2 * Real.sqrt δ)) * ((r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) / r₀ ^ 2 - 1) := by
        dsimp only [μ]; ring
      linarith only [h, heq]
    have hfac_ge : 1 + 2 * c_stab * ε ^ 2 ≤ 1 + 2 * π * ε ^ 2 * μ := by
      have h1 := mul_le_mul_of_nonneg_left hμ_ge (by positivity : 0 ≤ 2 * π * ε ^ 2)
      linarith only [h1, show 2 * π * ε ^ 2 * (1 / (6 * sδ_max)) = 2 * c_stab * ε ^ 2 by
        dsimp only [c_stab]; ring]
    have hfac_pos : 0 ≤ 1 + 2 * π * ε ^ 2 * μ := by
      linarith only [hfac_ge, mul_nonneg hcs.le (sq_nonneg ε)]
    have htri := abs_sub_abs_le_abs_sub ((r₂ - r₁) * (1 + 2 * π * ε ^ 2 * μ)) (P r₂ - P r₁)
    rw [abs_sub_comm ((r₂ - r₁) * _), abs_mul, abs_of_nonneg hfac_pos] at htri
    nlinarith only [htri, hd, mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg (r₂ - r₁)),
      mul_le_mul_of_nonneg_right hCd3 (abs_nonneg (r₂ - r₁))]
  have hdrift_sign : ∀ r ∈ Icc l u, ∀ c > 0, K_4 * ε < c →
      c ≤ (1 / (2 * Real.sqrt δ)) * r * |1 - r ^ 2 / r₀ ^ 2| →
      ((0 < 1 - r ^ 2 / r₀ ^ 2 → (0 < τ → r < P r) ∧ (τ < 0 → P r < r)) ∧
       (1 - r ^ 2 / r₀ ^ 2 < 0 → (0 < τ → P r < r) ∧ (τ < 0 → r < P r))) := by
    intro r hr c _ hK4_lt hmag
    have hret := abs_le.mp (hret_r r hr)
    have h2piε2 : 0 < 2 * π * ε ^ 2 := by positivity
    have herr : 2 * π * K_4 * ε ^ 3 < 2 * π * ε ^ 2 * c := by nlinarith only [h2piε2, hK4_lt]
    refine ⟨fun hpos ↦ ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩, fun hneg ↦ ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩⟩
    · rw [Real.sign_of_pos hτ] at hret; rw [abs_of_pos hpos] at hmag
      nlinarith only [hret.1, herr, hmag, h2piε2]
    · rw [Real.sign_of_neg hτ, neg_div, neg_mul, neg_mul] at hret; rw [abs_of_pos hpos] at hmag
      nlinarith only [hret.2, herr, hmag, h2piε2]
    · rw [Real.sign_of_pos hτ] at hret; rw [abs_of_neg hneg] at hmag
      nlinarith only [hret.2, herr, hmag, h2piε2]
    · rw [Real.sign_of_neg hτ, neg_div, neg_mul, neg_mul] at hret; rw [abs_of_neg hneg] at hmag
      nlinarith only [hret.1, herr, hmag, h2piε2]
  set r_lo := r₀ - C_r * ε; set r_hi := r₀ + C_r * ε
  have hr_lo_mem : r_lo ∈ Ioo l u :=
    ⟨by dsimp only [r_lo]; linarith only [hr₀.1, hCr_eps, hγ_η, hγm],
     by dsimp only [r_lo]; linarith only [hr₀.2, hη, mul_pos hCr hε_pos]⟩
  have hr_hi_mem : r_hi ∈ Ioo l u :=
    ⟨by dsimp only [r_hi]; linarith only [hr₀.1, hη, mul_pos hCr hε_pos],
     by dsimp only [r_hi]; linarith only [hr₀.2, hCr_eps, hγ_η, hγm]⟩
  have hCr_mag : (l ^ 2 * (C_r * ε)) / (sδ_max * u ^ 2) = 2 * (K_4 + 1) * ε := by
    dsimp only [C_r]; field_simp [hsδ_max.ne', hu0.ne', hl.ne']
  have hlo_pos : 0 < 1 - r_lo ^ 2 / r₀ ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hr₀_pos)]
    exact pow_lt_pow_left₀ (by dsimp only [r_lo]; linarith only [mul_pos hCr hε_pos])
      (hl.trans hr_lo_mem.1).le two_ne_zero
  have hhi_neg : 1 - r_hi ^ 2 / r₀ ^ 2 < 0 := by
    rw [sub_neg, one_lt_div (sq_pos_of_pos hr₀_pos)]
    exact pow_lt_pow_left₀ (by dsimp only [r_hi]; linarith only [mul_pos hCr hε_pos])
      hr₀_pos.le two_ne_zero
  have hlo_sign := (hdrift_sign r_lo ⟨hr_lo_mem.1.le, hr_lo_mem.2.le⟩ (2 * (K_4 + 1) * ε)
    (by positivity) (by nlinarith only [hK4, hε_pos]) (hCr_mag ▸ drift_mag_lower hl hδ0 hsδ_le
      hr_lo_mem.1.le hr₀_ge_l hr₀_le_u (by positivity)
      (by rw [show r₀ - r_lo = C_r * ε by dsimp only [r_lo]; ring,
        abs_of_pos (mul_pos hCr hε_pos)]))).1 hlo_pos
  have hhi_sign := (hdrift_sign r_hi ⟨hr_hi_mem.1.le, hr_hi_mem.2.le⟩ (2 * (K_4 + 1) * ε)
    (by positivity) (by nlinarith only [hK4, hε_pos]) (hCr_mag ▸ drift_mag_lower hl hδ0 hsδ_le
      hr_hi_mem.1.le hr₀_ge_l hr₀_le_u (by positivity)
      (by rw [show r₀ - r_hi = -(C_r * ε) by dsimp only [r_hi]; ring, abs_neg,
        abs_of_pos (mul_pos hCr hε_pos)]))).2 hhi_neg
  have hex_fix : ∃ rStar ∈ Icc r_lo r_hi, P rStar = rStar := by
    have hcont : ContinuousOn (fun r ↦ P r - r) (Icc r_lo r_hi) :=
      (hP_cont.sub continuous_id).continuousOn
    have hle : r_lo ≤ r_hi := by dsimp only [r_lo, r_hi]; linarith only [mul_pos hCr hε_pos]
    rcases lt_or_gt_of_ne hτ_ne with hτ | hτ
    · obtain ⟨rStar, hrStar_m, hrStar_eq⟩ := intermediate_value_Icc hle hcont
        ⟨sub_nonpos.mpr (hlo_sign.2 hτ).le, sub_nonneg.mpr (hhi_sign.2 hτ).le⟩
      exact ⟨rStar, hrStar_m, sub_eq_zero.mp hrStar_eq⟩
    · obtain ⟨rStar, hrStar_m, hrStar_eq⟩ := intermediate_value_Icc' hle hcont
        ⟨sub_nonpos.mpr (hhi_sign.1 hτ).le, sub_nonneg.mpr (hlo_sign.1 hτ).le⟩
      exact ⟨rStar, hrStar_m, sub_eq_zero.mp hrStar_eq⟩
  obtain ⟨rStar, hrStar_box, hP_rStar⟩ := hex_fix
  have hrStar_Ioo : rStar ∈ Ioo l u :=
    ⟨hr_lo_mem.1.trans_le hrStar_box.1, hrStar_box.2.trans_lt hr_hi_mem.2⟩
  have hrStar_close : |rStar - r₀| ≤ C_r * ε :=
    abs_le.mpr ⟨by linarith only [hrStar_box.1], by linarith only [hrStar_box.2]⟩
  have hrStar_l1 : rStar ∈ Icc l₁ u :=
    ⟨by linarith only [hl₁_le_r₀, hCr_eps, hrStar_box.1, hγm], hrStar_Ioo.2.le⟩
  have huniq : ∀ r ∈ Icc l u, P r = r → r = rStar := by
    intro r hr hPr
    by_cases hge : l₁ ≤ r
    · rcases lt_or_gt_of_ne hτ_ne with hτ | hτ
      · have h1 := hexp hτ rStar hrStar_l1 r ⟨hge, hr.2⟩; rw [hPr, hP_rStar] at h1
        exact sub_eq_zero.mp (abs_eq_zero.mp (by
          nlinarith only [h1, mul_pos hcs (sq_pos_of_pos hε_pos), abs_nonneg (r - rStar)]))
      · have h1 := hcontr hτ rStar hrStar_l1 r ⟨hge, hr.2⟩; rw [hPr, hP_rStar] at h1
        exact sub_eq_zero.mp (abs_eq_zero.mp (by
          nlinarith only [h1, mul_pos hcs (sq_pos_of_pos hε_pos), abs_nonneg (r - rStar)]))
    · push Not at hge
      have hr_pos : 0 < r := hl.trans_le hr.1
      have hr_le : r ≤ (2 / 3) * r₀ := by
        have hlt : l < l₁ := hr.1.trans_lt hge
        have hl1_eq : l₁ = (2 / 3) * r₀ := max_eq_right_of_lt (by
          by_contra hle; push Not at hle
          dsimp only [l₁] at hlt; rw [max_eq_left hle] at hlt; exact lt_irrefl _ hlt)
        linarith only [hge, hl1_eq]
      have hpos : (5 / 9 : ℝ) ≤ 1 - r ^ 2 / r₀ ^ 2 := by
        have hsq : r ^ 2 / r₀ ^ 2 ≤ 4 / 9 := by
          rw [div_le_iff₀ (sq_pos_of_pos hr₀_pos)]
          nlinarith only [hr_le, hr_pos, hr₀_pos]
        linarith only [hsq]
      have hmag : (5 * l) / (18 * sδ_max) ≤ (1 / (2 * Real.sqrt δ)) * r * |1 - r ^ 2 / r₀ ^ 2| := by
        rw [abs_of_pos (by linarith only [hpos])]
        have hinv : 1 / (2 * sδ_max) ≤ 1 / (2 * Real.sqrt δ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith only [hsδ_le])
        have ha : l / (2 * sδ_max) ≤ (1 / (2 * Real.sqrt δ)) * r := by
          calc l / (2 * sδ_max) = (1 / (2 * sδ_max)) * l := by ring
            _ ≤ (1 / (2 * Real.sqrt δ)) * r := mul_le_mul hinv hr.1 hl.le (by positivity)
        calc (5 * l) / (18 * sδ_max) = (l / (2 * sδ_max)) * (5 / 9) := by ring
          _ ≤ ((1 / (2 * Real.sqrt δ)) * r) * (1 - r ^ 2 / r₀ ^ 2) :=
              mul_le_mul ha hpos (by norm_num) (by positivity)
      have hlt_l1 : K_4 * ε < (5 * l) / (18 * sδ_max) := by
        have hpos36 : 0 < (5 * l) / (36 * sδ_max) := by positivity
        linarith only [hK4_l1, hpos36,
          show (5 * l) / (18 * sδ_max) = 2 * ((5 * l) / (36 * sδ_max)) by ring]
      have hds := (hdrift_sign r hr ((5 * l) / (18 * sδ_max)) (by positivity) hlt_l1 hmag).1
        (by linarith only [hpos])
      rcases lt_or_gt_of_ne hτ_ne with hτ | hτ
      · exact ((hds.2 hτ).ne hPr).elim
      · exact ((hds.1 hτ).ne' hPr).elim
  have hmaps : 0 < τ → ∀ r ∈ Icc l₁ u, P r ∈ Icc l₁ u := fun hτ r hr ↦ by
    have hl1_pos : 0 < 1 - l₁ ^ 2 / r₀ ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hr₀_pos)]
      exact pow_lt_pow_left₀ (by linarith only [hl₁_le_r₀, hγm])
        (hl.trans_le hl₁_mem.1).le two_ne_zero
    have hPl1 : l₁ < P l₁ := ((hdrift_sign l₁ hl₁_mem c_bdry hcb (by linarith only [hK4_bdry, hcb])
      (drift_mag_lower hl hδ0 hsδ_le hl₁_mem.1 hr₀_ge_l hr₀_le_u hγm.le
        (by rw [abs_of_pos (by linarith only [hl₁_le_r₀, hγm])]; linarith only [hl₁_le_r₀]))).1
      hl1_pos).1 hτ
    have hu_neg : 1 - u ^ 2 / r₀ ^ 2 < 0 := by
      rw [sub_neg, one_lt_div (sq_pos_of_pos hr₀_pos)]
      exact pow_lt_pow_left₀ (by linarith only [hr₀.2, hη]) hr₀_pos.le two_ne_zero
    have hPu : P u < u := ((hdrift_sign u ⟨hlu.le, le_rfl⟩ c_bdry hcb
      (by linarith only [hK4_bdry, hcb])
      (drift_mag_lower hl hδ0 hsδ_le hlu.le hr₀_ge_l hr₀_le_u hγm.le
        (by rw [abs_of_neg (by linarith only [hr₀.2, hη])]; linarith only [hr₀.2, hγ_η]))).2
      hu_neg).1 hτ
    exact ⟨hPl1.le.trans (hP_mono.monotone hr.1), (hP_mono.monotone hr.2).trans hPu.le⟩
  refine ⟨rStar, hrStar_Ioo, hP_rStar, hrStar_close, huniq, fun hτ ↦ ?_, fun hτ ↦ ?_⟩
  · have hiter_mem : ∀ r ∈ Icc l₁ u, ∀ k : ℕ, P^[k] r ∈ Icc l₁ u := fun r hr k ↦ by
      induction k with
      | zero => exact hr
      | succ m ih => rw [Function.iterate_succ_apply']; exact hmaps hτ _ ih
    have hiter_bd : ∀ r ∈ Icc l₁ u, ∀ k : ℕ,
        |P^[k] r - rStar| ≤ (1 - c_stab * ε ^ 2) ^ k * |r - rStar| := fun r hr k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        have hstep := hcontr hτ rStar hrStar_l1 (P^[m] r) (hiter_mem r hr m)
        rw [hP_rStar] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left ih h1m_nn)
    refine ⟨hmaps hτ, hcontr hτ, hiter_bd, fun r hr ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hiter_bd r hr k)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1m_nn
          (by nlinarith only [hcs, sq_pos_of_pos hε_pos])).mul_const |r - rStar|)
  · refine ⟨hexp hτ, fun r hr hne ↦ ?_⟩
    by_contra hall; push Not at hall
    have hgrow : ∀ k : ℕ, (1 + c_stab * ε ^ 2) ^ k * |r - rStar| ≤ |P^[k] r - rStar| := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        have hstep := hexp hτ rStar hrStar_l1 (P^[m] r) (hall m)
        rw [hP_rStar] at hstep
        exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hstep
    have hd_pos : 0 < |r - rStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hce_pos : 0 < c_stab * ε ^ 2 := mul_pos hcs (sq_pos_of_pos hε_pos)
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (c_stab * ε ^ 2) ≤ (1 + c_stab * ε ^ 2) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, pow_succ]
        have hsq_nn : 0 ≤ (m : ℝ) * (c_stab * ε ^ 2) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
        calc 1 + ((m : ℝ) + 1) * (c_stab * ε ^ 2)
          _ ≤ (1 + (m : ℝ) * (c_stab * ε ^ 2)) * (1 + c_stab * ε ^ 2) := by
              nlinarith only [hsq_nn]
          _ ≤ (1 + c_stab * ε ^ 2) ^ m * (1 + c_stab * ε ^ 2) :=
              mul_le_mul_of_nonneg_right ih (by linarith only [hce_pos])
    obtain ⟨k, hk⟩ := exists_nat_gt ((u - l) / (|r - rStar| * (c_stab * ε ^ 2)))
    have hbd : |P^[k] r - rStar| ≤ u - l :=
      abs_le.mpr ⟨by linarith only [(hsub_Icc (hall k)).1, hrStar_Ioo.2],
        by linarith only [(hsub_Icc (hall k)).2, hrStar_Ioo.1]⟩
    have hgt : u - l < (k : ℝ) * (|r - rStar| * (c_stab * ε ^ 2)) :=
      (div_lt_iff₀ (mul_pos hd_pos hce_pos)).mp hk
    nlinarith only [hgrow k, hbd, hgt, mul_le_mul_of_nonneg_right (hbern k) hd_pos.le, hd_pos]

/-! ### 2. Master Limit-Cycle Theorem (Case A) -/

/-- Master limit-cycle theorem for the perturbed planar oscillator `\eqref{varsigma2}` in Case A
(`sign τ = sign p3EffIntegral`): combines fixed-point existence, uniqueness, and stability of the
Poincaré return map with polar-to-Cartesian lifting to a `T`-periodic `C²` solution `(ς, ς')`,
$O(\varepsilon^2)$ general period estimate, sharp $O(\varepsilon^3)$ period and frequency
estimates when `G₂ = 0`, $O(\varepsilon)$ sinusoidal waveform approximation on `[0, T_max]`, and
annulus isolation up to time translation. -/
theorem oscillator_limit_cycle_exists
    {l u η δ_min δ_max M₂ M₃ C_E C_E' m_p M_p T_max M_ω : ℝ}
    (hl : 0 < l) (hlu : l < u) (hη : 0 < η) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E')
    (hmp : 0 < m_p) (hmp_le : m_p ≤ M_p) (hT_max : 0 ≤ T_max) (hMω : 0 ≤ M_ω) :
    ∃ ε₀ > 0, ∃ C_r > 0, ∃ C_T > 0, ∃ C_T3 > 0, ∃ C_ω3 > 0, ∃ C_approx > 0, ∃ c_stab > 0,
      ∀ {τ δ : ℝ} {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ},
        0 < Real.sqrt |τ| → Real.sqrt |τ| ≤ ε₀ →
        δ ∈ Icc δ_min δ_max → ‖G₂‖ ≤ M₂ → ‖G₃‖ ≤ M₃ →
        |p3EffIntegral G₂ G₃ δ| ∈ Icc m_p M_p →
        Real.sign τ = Real.sign (p3EffIntegral G₂ G₃ δ) →
        kbmSteadyRadius δ (p3EffIntegral G₂ G₃ δ) ∈ Icc (l + η) (u - η) →
        (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (s * cos φ) (-s * sin φ)) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧
            |dE| ≤ C_E' * Real.sqrt |τ| ^ 3) →
        let ε := Real.sqrt |τ|
        let r₀ := kbmSteadyRadius δ (p3EffIntegral G₂ G₃ δ)
        let l₁ := max l ((2 / 3) * r₀)
        let Δ := oscillatorPert G₂ G₃ E τ δ
        let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
        ∃ rStar ∈ Ioo l u, ∃ T > 0, ∃ ς ς' : ℝ → ℝ,
          P rStar = rStar ∧
          |rStar - r₀| ≤ C_r * ε ∧
          (∀ r ∈ Icc l u, P r = r → r = rStar) ∧
          (0 < τ →
            (∀ r ∈ Icc l₁ u, P r ∈ Icc l₁ u) ∧
            (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
              |P r₂ - P r₁| ≤ (1 - c_stab * ε ^ 2) * |r₂ - r₁|) ∧
            (∀ r ∈ Icc l₁ u, Tendsto (fun k ↦ P^[k] r) atTop (nhds rStar))) ∧
          (τ < 0 →
            (∀ r₁ ∈ Icc l₁ u, ∀ r₂ ∈ Icc l₁ u,
              (1 + c_stab * ε ^ 2) * |r₂ - r₁| ≤ |P r₂ - P r₁|) ∧
            (∀ r ∈ Icc l₁ u, r ≠ rStar → ∃ k : ℕ, P^[k] r ∉ Icc l₁ u)) ∧
          ς 0 = 0 ∧ 0 < ς' 0 ∧
          (∀ t, HasDerivAt ς (ς' t) t) ∧
          (∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t) ∧
          Function.Periodic ς T ∧ Function.Periodic ς' T ∧
          (∃ t₁ t₂, ς t₁ ≠ ς t₂) ∧
          (∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) ∈ Icc (l / 2) (2 * u)) ∧
          |T - 2 * π| ≤ C_T * ε ^ 2 ∧
          (∀ ω, |ω - 1| ≤ M_ω * ε ^ 2 → ∀ t ∈ Icc 0 T_max,
            |ς t - r₀ * sin (ω * t)| ≤ C_approx * ε ∧
            |ς' t - r₀ * ω * cos (ω * t)| ≤ C_approx * ε) ∧
          (G₂ = 0 →
            |T - 2 * π * (1 + (τ / (2 * Real.sqrt δ)) *
              (q3Integral G₃ δ / p3Integral G₃ δ))| ≤ C_T3 * ε ^ 3 ∧
            |2 * π / T - kbmPhaseFreq τ δ (p3Integral G₃ δ) (q3Integral G₃ δ)| ≤
              C_ω3 * ε ^ 3) ∧
          (∀ {T' : ℝ} {ς₁ ς₁' : ℝ → ℝ}, 0 < T' → Function.Periodic ς₁ T' →
            (∀ t, HasDerivAt ς₁ (ς₁' t) t) →
            (∀ t, HasDerivAt ς₁' (-ς₁ t + Δ (ς₁ t) (ς₁' t)) t) →
            (∀ t, Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) ∈ Icc l u) →
            ∃ s₀ : ℝ, ∀ t, ς₁ t = ς (t + s₀) ∧ ς₁' t = ς' (t + s₀)) := by
  have hl' : 0 < l / 2 := by linarith
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  obtain ⟨ε₀_fp, hε₀_fp, C_r, hCr, c_stab, hcs, hfp⟩ :=
    oscillator_fixedPoint_and_stability hl hlu hη hδ_min hδ_le hM₂ hM₃ hCE hCE' hmp hmp_le
  obtain ⟨ε₀_a, hε₀_a, B₀_a, hB0_a, _, _, _, _, hret_a⟩ :=
    poincareReturnMap_oscillator_asymptotic hl hlu hδ_min hδ_le hM₂ hM₃ hCE hCE'
  set K_Q := (M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max)
  set K_R := (M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)
  set K_S := 1 / Real.sqrt δ_min
  set B₀_c := (2 * u) ^ 2 * K_Q + (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
  set C₁ := 4 * π * max B₀_a B₀_c
  set K_e := (2 * u) * K_S + (2 * u) ^ 3 * K_R + C_E
  set C_T := 2 * π * (C₁ * K_Q + K_e / (l / 2) + 2 * B₀_c ^ 2 / (l / 2) ^ 2)
  set C_rad := C_r + C₁
  set M_q := δ_max * K_R
  set K_T3 := 3 * u * C_rad * K_R + C_E / (l / 2) + 2 * K_e ^ 2 / (l / 2) ^ 2
  set A_α := (K_S / 2) * (M_q / m_p)
  set C_T3 := 2 * π * K_T3
  set C_ω3 := 2 * A_α ^ 2 + (C_T3 / π) * (1 + A_α)
  set C_approx := C_rad + u * ((3 * B₀_c / (l / 2) + M_ω) * T_max + M_ω)
  have hKQ : 0 ≤ K_Q := by positivity
  have hKR : 0 ≤ K_R := by positivity
  have hKS : 0 < K_S := by positivity
  have hB0c : 0 < B₀_c := by positivity
  have hC1 : 0 < C₁ := by positivity
  have hKe : 0 < K_e := by positivity
  have hCT : 0 < C_T := by positivity
  have hCrad : 0 < C_rad := by positivity
  have hMq : 0 ≤ M_q := by positivity
  have hKT3 : 0 < K_T3 := by positivity
  have hCT3 : 0 < C_T3 := by positivity
  have hCω3 : 0 < C_ω3 := by positivity
  have hCap : 0 < C_approx := by positivity
  set ε₀ := min (min ε₀_fp ε₀_a) (min 1 (min ((l / 4) / B₀_c) (π / C_T)))
  refine ⟨ε₀, lt_min (lt_min hε₀_fp hε₀_a)
      (lt_min zero_lt_one (lt_min (by positivity) (by positivity))),
    C_r, hCr, C_T, hCT, C_T3, hCT3, C_ω3, hCω3, C_approx, hCap, c_stab, hcs, ?_⟩
  intro τ δ G₂ G₃ E hε_pos hε_le hδ hG₂ hG₃ hp3 hsign hr₀ hE_cont hE_bound hE_deriv_ex
  set ε := Real.sqrt |τ|
  set r₀ := kbmSteadyRadius δ (p3EffIntegral G₂ G₃ δ)
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let g := polarClampedField Δ (l / 2) (2 * u)
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  simp only [ε₀, le_min_iff] at hε_le
  obtain ⟨⟨hε_fp, hε_a⟩, hε_one, hε_b, hε_ct⟩ := hε_le
  have hsmall : B₀_c * ε ≤ l / 4 := by linarith only [(le_div_iff₀ hB0c).mp hε_b, mul_comm ε B₀_c]
  have hCT_pi : C_T * ε ^ 2 ≤ π := by
    have h1 := (le_div_iff₀ hCT).mp hε_ct
    have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_one]
    nlinarith only [h1, hε2, hCT]
  obtain ⟨rStar, hrStar_Ioo, hP_rStar, hrStar_cl, huniq, hsuper, hsub⟩ :=
    hfp hε_pos hε_fp hδ hG₂ hG₃ hp3 hsign hr₀ hE_cont hE_bound hE_deriv_ex
  obtain ⟨dE, hE_deriv, hE_dbound⟩ := choose_radial_deriv hE_deriv_ex
  obtain ⟨hΔ_bd, hden_mem, hg_cont, hg_lip, -, hΔ_joint, -⟩ :=
    oscillatorPert_polar_bounds hl hlu hδ_min hδ hG₂ hG₃ hCE hCE' hε_pos hε_one
      hE_cont hE_bound hE_deriv hE_dbound hsmall
  obtain ⟨ρ, -, hρ_0, hρ_sol, hρ_end, hρ_cl0, hρ_in, -, -⟩ :=
    hret_a hε_pos hε_a hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex ⟨hrStar_Ioo.1.le, hrStar_Ioo.2.le⟩
  have hρ_eq_end : ρ (0 + 2 * π) = ρ 0 := by rw [zero_add, hρ_end, hP_rStar, hρ_0]
  obtain ⟨ρStar, hρStar_per, hρStar_eq, hρStar_mem⟩ :=
    ODE.exists_isNonautPeriodicODESol_of_eq_endpoint h2pi
      (fun φ r ↦ polarClampedField_periodic Δ (l / 2) (2 * u) φ r)
      (by simpa only [zero_add] using hρ_in) (by simpa only [zero_add] using hρ_sol) hρ_eq_end
  simp only [zero_add] at hρStar_eq
  have hρStar_0 : ρStar 0 = rStar := (hρStar_eq ⟨le_rfl, h2pi.le⟩).trans hρ_0
  have hΔ_cont : Continuous fun s ↦ Δ (ρStar s * cos s) (-ρStar s * sin s) :=
    hΔ_joint.comp_continuous (continuous_id.prodMk hρStar_per.continuous) fun s ↦
      ⟨mem_univ _, hρStar_mem s⟩
  obtain ⟨hT_pos, φ, ς, ς', -, hφ_right, -, -, -, hς_eq, hς'_eq, hς0, hς'0,
      hς_d, hς'_d, hς_per, hς'_per, hrad_eq, hnonconst⟩ :=
    lift_periodic_polar_to_cartesian hl hρStar_per hρStar_mem hΔ_cont
      (fun s ↦ hden_mem s (ρStar s) (hρStar_mem s))
  set T := polarTimeMap Δ ρStar (2 * π)
  have hQb (s : ℝ) := abs_quadPolar_le hδ_min hδ hG₂ s
  have hRb (s : ℝ) := abs_cubicPolar_le hδ_min hδ hG₃ s
  have hSb : |Real.sign τ / Real.sqrt δ| ≤ K_S := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hδ0)]
    exact (div_le_div_of_nonneg_right (abs_sign_le_one τ) (Real.sqrt_nonneg δ)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ_min) (Real.sqrt_le_sqrt hδ.1))
  have hρStar_cl_Icc : ∀ s ∈ Icc 0 (2 * π), |ρStar s - ρStar 0| ≤ C₁ * ε := fun s hs ↦ by
    rw [hρStar_eq hs, hρStar_0]
    exact (hρ_cl0 s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hε_pos.le)
  have hT_gen : |T - 2 * π| ≤ C_T * ε ^ 2 :=
    oscillator_period_approx_general hl hlu hKQ hKR hKS.le hCE hC1.le hε_pos hε_one
      hQb hRb hSb hE_bound hΔ_bd hden_mem hρStar_per.continuous hΔ_cont
      (fun s _ ↦ hρStar_mem s) hρStar_cl_Icc
  have hρStar_r₀ : ∀ s, |ρStar s - r₀| ≤ C_rad * ε := fun s ↦ by
    set k : ℤ := ⌊s / (2 * π)⌋
    set s' := s - (k : ℝ) * (2 * π)
    have hs' : s' ∈ Icc 0 (2 * π) :=
      ⟨by linarith only [(le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * π)))],
       by linarith only [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
    have hper_eq : ρStar s = ρStar s' := by
      have h := hρStar_per.1.int_mul k s'
      rw [show s' + (k : ℝ) * (2 * π) = s by dsimp only [s']; ring] at h; exact h
    rw [hper_eq, show ρStar s' - r₀ = (ρStar s' - ρStar 0) + (rStar - r₀) by rw [hρStar_0]; ring]
    exact ((abs_add_le _ _).trans (add_le_add (hρStar_cl_Icc s' hs') hrStar_cl)).trans_eq
      (by dsimp only [C_rad]; ring)
  refine ⟨rStar, hrStar_Ioo, T, hT_pos, ς, ς', hP_rStar, hrStar_cl, huniq,
    fun hτ ↦ ⟨(hsuper hτ).1, (hsuper hτ).2.1, (hsuper hτ).2.2.2⟩, hsub,
    hς0, by rw [hς'0]; exact hl'.trans_le (hρStar_mem _).1, hς_d, hς'_d, hς_per, hς'_per,
    hnonconst, fun t ↦ by rw [hrad_eq t]; exact hρStar_mem _, hT_gen, ?_, ?_, ?_⟩
  · intro ω hω t ht
    exact oscillator_sinusoidal_approx hl (by linarith only [hl, hη, hr₀.1])
      (by linarith only [hη, hr₀.2]) hB0c.le hMω hε_pos hε_one hρStar_per.continuous hρStar_mem
      hρStar_r₀ hΔ_cont (fun s ↦ hΔ_bd s (ρStar s) (hρStar_mem s))
      (fun s ↦ hden_mem s (ρStar s) (hρStar_mem s)) hφ_right hς_eq hς'_eq hω ht
  · intro hG₂0
    subst hG₂0
    rw [p3EffIntegral_zero_quad] at hp3 hsign
    have hr₀_eq : r₀ = kbmSteadyRadius δ (p3Integral G₃ δ) := by
      dsimp only [r₀]; rw [p3EffIntegral_zero_quad]
    have hT_ge : π ≤ T := by linarith only [(abs_le.mp hT_gen).1, hCT_pi]
    exact oscillator_period_freq_approx_zero_quad hl hlu hδ0 hKR hKS.le hCE hCrad.le hMq hmp
      hε_pos hε_one hp3.1 (abs_q3Integral_le hδ_min hδ hG₃) hsign hRb hSb hE_bound hden_mem
      hρStar_per.continuous hΔ_cont (fun s _ ↦ hρStar_mem s)
      (by rw [← hr₀_eq]; linarith only [hη, hr₀.2])
      (fun s _ ↦ by rw [← hr₀_eq]; exact hρStar_r₀ s) hT_ge
  · intro T' ς₁ ς₁' hT' hς₁_per hς₁_d hς₁'_d hrad₁
    have hrad₁_big : ∀ t, Real.sqrt (ς₁ t ^ 2 + ς₁' t ^ 2) ∈ Icc (l / 2) (2 * u) := fun t ↦
      ⟨by linarith only [(hrad₁ t).1, hl], by linarith only [(hrad₁ t).2, hu0]⟩
    obtain ⟨t₀, ht₀_pos, ht₀_zero⟩ := periodic_cartesian_exists_pos_crossing hl hT' hς₁_per
      hς₁_d hς₁'_d hrad₁ (fun ψ s hs ↦ (hΔ_bd ψ s ⟨by linarith only [hs.1, hl],
        by linarith only [hs.2, hu0]⟩).trans (by linarith only [hsmall, hl]))
    have ht₀_mem : ς₁ t₀ ∈ Icc l u := by
      have h := hrad₁ t₀
      rwa [ht₀_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht₀_pos.le] at h
    obtain ⟨hfix₁, htrans⟩ := cartesian_periodic_to_poincare_fixed hl hT'
      (fun s ↦ (hg_cont s).continuousOn) (fun ψ _ ↦ hg_lip ψ) hς₁_per hς₁_d hς₁'_d hrad₁_big
      ht₀_pos ht₀_zero hΔ_joint hden_mem
    exact htrans hρStar_per hρStar_mem (hρStar_0.trans (huniq (ς₁ t₀) ht₀_mem hfix₁).symm)
      hφ_right hς_eq hς'_eq

/-! ### 3. Opposite-Sign Nonexistence (Case B) -/

/-- Case B (`sign τ = -sign p3EffIntegral`): uniform nonexistence of fixed points of the polar
Poincaré return map `P` in `[l, u]` and of periodic `C²` solutions of `\eqref{varsigma2}` whose
polar radius stays in `[l, u]`. -/
theorem oscillator_no_limit_cycle_opposite_sign
    {l u δ_min δ_max M₂ M₃ C_E C_E' : ℝ}
    (hl : 0 < l) (hlu : l < u) (hδ_min : 0 < δ_min) (hδ_le : δ_min ≤ δ_max)
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCE : 0 ≤ C_E) (hCE' : 0 ≤ C_E') :
    ∃ ε₀ > 0,
      ∀ {τ δ : ℝ} {G₂ : Fin 3 → ℝ} {G₃ : Fin 4 → ℝ} {E : ℝ → ℝ → ℝ},
        0 < Real.sqrt |τ| → Real.sqrt |τ| ≤ ε₀ →
        δ ∈ Icc δ_min δ_max → ‖G₂‖ ≤ M₂ → ‖G₃‖ ≤ M₃ →
        Real.sign τ = -Real.sign (p3EffIntegral G₂ G₃ δ) →
        (∀ s ∈ Icc (l / 2) (2 * u), Continuous fun φ ↦ E (s * cos φ) (-s * sin φ)) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          |E (s * cos φ) (-s * sin φ)| ≤ C_E * Real.sqrt |τ| ^ 3) →
        (∀ φ, ∀ s ∈ Icc (l / 2) (2 * u),
          ∃ dE, HasDerivAt (fun ρ ↦ E (ρ * cos φ) (-ρ * sin φ)) dE s ∧
            |dE| ≤ C_E' * Real.sqrt |τ| ^ 3) →
        let Δ := oscillatorPert G₂ G₃ E τ δ
        let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
        (∀ r ∈ Icc l u, P r ≠ r) ∧
        ∀ {T' : ℝ} {ς ς' : ℝ → ℝ}, 0 < T' → Function.Periodic ς T' →
          (∀ t, HasDerivAt ς (ς' t) t) →
          (∀ t, HasDerivAt ς' (-ς t + Δ (ς t) (ς' t)) t) →
          ¬ (∀ t, Real.sqrt (ς t ^ 2 + ς' t ^ 2) ∈ Icc l u) := by
  have hu0 : 0 < u := hl.trans hlu
  have hδmax : 0 < δ_max := hδ_min.trans_le hδ_le
  have hsδ_max : 0 < Real.sqrt δ_max := Real.sqrt_pos.mpr hδmax
  obtain ⟨ε₀_a, hε₀_a, _, _, _, _, C_4, hC4, hret_a⟩ :=
    poincareReturnMap_oscillator_asymptotic hl hlu hδ_min hδ_le hM₂ hM₃ hCE hCE'
  set B₀_c := (2 * u) ^ 2 * ((M₂ / δ_min) * (1 + Real.sqrt δ_max + δ_max)) +
    (2 * u) * (1 / Real.sqrt δ_min) +
    (2 * u) ^ 3 * ((M₃ / δ_min) * (1 + Real.sqrt δ_max + δ_max + δ_max * Real.sqrt δ_max)) + C_E
  have hB0c : 0 < B₀_c := by positivity
  set ε₀ := min ε₀_a (min 1 (min ((l / 4) / B₀_c) ((π * l) / (2 * Real.sqrt δ_max * C_4))))
  refine ⟨ε₀, lt_min hε₀_a (lt_min zero_lt_one (lt_min (by positivity) (by positivity))), ?_⟩
  intro τ δ G₂ G₃ E hε_pos hε_le hδ hG₂ hG₃ hsign hE_cont hE_bound hE_deriv_ex
  set ε := Real.sqrt |τ|
  let Δ := oscillatorPert G₂ G₃ E τ δ
  let P := ODE.poincareReturnMap (polarClampedField Δ (l / 2) (2 * u)) 0 (2 * π)
  have hδ0 : 0 < δ := hδ_min.trans_le hδ.1
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by
    have : (0 : ℝ) < Real.sqrt |τ| := hε_pos
    rw [h0, abs_zero, Real.sqrt_zero] at this; exact lt_irrefl _ this
  simp only [ε₀, le_min_iff] at hε_le
  obtain ⟨hε_a, hε_one, hε_b, hε_c4⟩ := hε_le
  have hsmall : B₀_c * ε ≤ l / 4 := by linarith only [(le_div_iff₀ hB0c).mp hε_b, mul_comm ε B₀_c]
  have hC4_lt : C_4 * ε < 2 * π * (l / (2 * Real.sqrt δ_max)) := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt δ_max * C_4)).mp hε_c4
    have hle : C_4 * ε ≤ π * l / (2 * Real.sqrt δ_max) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt δ_max)]
      linarith only [h1,
        show C_4 * ε * (2 * Real.sqrt δ_max) = ε * (2 * Real.sqrt δ_max * C_4) by ring]
    have hpos : 0 < π * l / (2 * Real.sqrt δ_max) := by positivity
    linarith only [hle, hpos, show 2 * π * (l / (2 * Real.sqrt δ_max)) =
      2 * (π * l / (2 * Real.sqrt δ_max)) by ring]
  have hnofix : ∀ r ∈ Icc l u, P r ≠ r := by
    intro r hr hfix
    obtain ⟨_, _, _, _, _, _, _, _, hret⟩ :=
      hret_a hε_pos hε_a hδ hG₂ hG₃ hE_cont hE_bound hE_deriv_ex hr
    change |P r - r - 2 * π * ε ^ 2 *
      ((Real.sign τ / (2 * Real.sqrt δ)) * r - (p3EffIntegral G₂ G₃ δ / δ) * r ^ 3)| ≤
      C_4 * ε ^ 3 at hret
    rw [hfix, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * π * ε ^ 2)] at hret
    set p3 := p3EffIntegral G₂ G₃ δ
    have hlead : l / (2 * Real.sqrt δ_max) ≤
        |(Real.sign τ / (2 * Real.sqrt δ)) * r - (p3 / δ) * r ^ 3| := by
      have hp3_eq : -p3 = Real.sign τ * |p3| := by rw [hsign, neg_mul, sign_mul_abs]
      have hfac : (Real.sign τ / (2 * Real.sqrt δ)) * r - (p3 / δ) * r ^ 3 =
          Real.sign τ * (r / (2 * Real.sqrt δ) + (|p3| / δ) * r ^ 3) := by
        have : -(p3 / δ) = (Real.sign τ * |p3|) / δ := by rw [← hp3_eq]; ring
        linear_combination r ^ 3 * this
      rw [hfac, abs_mul]
      have hs1 : |Real.sign τ| = 1 := by
        rcases lt_or_gt_of_ne hτ_ne with h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have hr0 : 0 ≤ r := hl.le.trans hr.1
      rw [hs1, one_mul, abs_of_nonneg (by positivity)]
      have hdiv : l / (2 * Real.sqrt δ_max) ≤ r / (2 * Real.sqrt δ) :=
        (div_le_div_of_nonneg_right hr.1 (by positivity)).trans'
          (div_le_div_of_nonneg_left hl.le (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ.2) two_pos.le))
      have hcub : 0 ≤ (|p3| / δ) * r ^ 3 := by positivity
      linarith only [hdiv, hcub]
    have h2 : 2 * π * ε ^ 2 * (l / (2 * Real.sqrt δ_max)) ≤ C_4 * ε ^ 3 :=
      (mul_le_mul_of_nonneg_left hlead (by positivity)).trans hret
    have h3 : 2 * π * (l / (2 * Real.sqrt δ_max)) ≤ C_4 * ε := by
      nlinarith only [h2, sq_pos_of_pos hε_pos]
    linarith only [h3, hC4_lt]
  refine ⟨hnofix, fun {T' ς ς'} hT' hς_per hς_d hς'_d hrad ↦ ?_⟩
  obtain ⟨dE, hE_deriv, hE_dbound⟩ := choose_radial_deriv hE_deriv_ex
  obtain ⟨hΔ_bd, hden_mem, hg_cont, hg_lip, -, hΔ_joint, -⟩ :=
    oscillatorPert_polar_bounds hl hlu hδ_min hδ hG₂ hG₃ hCE hCE' hε_pos hε_one
      hE_cont hE_bound hE_deriv hE_dbound hsmall
  obtain ⟨t₀, ht₀_pos, ht₀_zero⟩ := periodic_cartesian_exists_pos_crossing hl hT' hς_per
    hς_d hς'_d hrad (fun ψ s hs ↦ (hΔ_bd ψ s ⟨by linarith only [hs.1, hl],
      by linarith only [hs.2, hu0]⟩).trans (by linarith only [hsmall, hl]))
  have ht₀_mem : ς t₀ ∈ Icc l u := by
    have h := hrad t₀
    rwa [ht₀_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht₀_pos.le] at h
  have hfix := (cartesian_periodic_to_poincare_fixed hl hT' (fun s ↦ (hg_cont s).continuousOn)
    (fun ψ _ ↦ hg_lip ψ) hς_per hς_d hς'_d
    (fun t ↦ ⟨by linarith only [(hrad t).1, hl], by linarith only [(hrad t).2, hu0]⟩)
    ht₀_pos ht₀_zero hΔ_joint hden_mem).1
  exact hnofix _ ht₀_mem hfix

end Papers.arxiv_2504_00268
