module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, "Continuous-Time Reinforcement
   Learning for Asset-Liability Management", arXiv:2509.23280 (v1),
   https://arxiv.org/abs/2509.23280, DOI: https://doi.org/10.1145/3768292.3770337. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2509_23280.Algorithm

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Almost-Sure Convergence Analysis for the Continuous-Time ALM-RL Algorithm

Formalizes Section 4 (`\label{sec:theorem}`, Theorem 1 `\label{thm_convergence}`) of Yilie Huang,
*"Continuous-Time Reinforcement Learning for Asset–Liability Management"* (`arXiv:2509.23280v1`):

1. **Uniform coercivity, drift bounds, and conditional noise variance envelope**
   (`\label{eq:noise_upper1}`–`\label{eq_l_definition}`): positive lower bounds on
   `l(ϕ₁, ϕ₂; θ)`, asymptotic positivity of `h_2(ϕ₁, ϕ₂; θ, γ_n)` once
   `γ_n ≤ (1 / 2) D^2 ε k_{1, min}`, uniform upper bounds on `|h_1|` and `|h_2|` over
   `K_1 × K_2`, and the uniform upper bound on the polynomial-exponential noise variance envelope
   `c' (1 + |ϕ_1|^8 + (log ϕ_2)^8) exp(c' |ϕ_1|^6)` (`noiseVarUpperBound_le`).
2. **One-step conditional Lyapunov inequalities**: using nonexpansiveness
   of convex interval projections `Π_{K_1}` and `Π_{K_2}` (`abs_projInterval_sub_of_mem_Icc`)
   and conditional martingale-difference orthogonality (`condExp_stronglyMeasurable_mul_of_bound`),
   establishes the conditional second-moment contractions for `U_{1, n} = ϕ_{1, n} - ϕ_1^*` and
   `U_{2, n} = ϕ_{2, n} - ε`.
3. **Almost-sure convergence via Robbins–Siegmund**: wires the
   ALM-RL expected policy-gradient drifts (`actorMeanDrift`, `actorVarDrift`), scheduled critic
   temperature (`criticTempSchedule`), drift coercivity/upper bounds, and Equation (22) noise
   variance bound into `MeasureTheory.IsAlmostSupermartingale` and
   `ProbabilityTheory.IsRobbinsMonroStepSize` to prove `ϕ_{1, n} → -(B + C D) / D^2` and
   `ϕ_{2, n} → ε` almost surely.

## Main declarations

* `Papers.arxiv_2509_23280.actorMeanCoercivity_ge_pos`,
  `Papers.arxiv_2509_23280.abs_actorMeanDrift_le`,
  `Papers.arxiv_2509_23280.actorVarDrift_ge_pos_of_temp_le`,
  `Papers.arxiv_2509_23280.abs_actorVarDrift_le`,
  `Papers.arxiv_2509_23280.noiseVarUpperBound_le`.
* `Papers.arxiv_2509_23280.condExp_sq_sub_mean_le`,
  `Papers.arxiv_2509_23280.condExp_sq_sub_var_le`,
  `Papers.arxiv_2509_23280.ae_tendsto_of_lyapunov_condExp`.
* `Papers.arxiv_2509_23280.thm_convergence_phi1`,
  `Papers.arxiv_2509_23280.thm_convergence_phi2`,
  `Papers.arxiv_2509_23280.thm_convergence`.

## Source correspondence

* `\label{eq:noise_upper1}`–`\label{eq_l_definition}`: `actorMeanCoercivity_ge_pos`,
  `abs_actorMeanDrift_le`, `actorVarDrift_ge_pos_of_temp_le`, `abs_actorVarDrift_le`,
  `noiseVarUpperBound_le`.
* `\label{thm_convergence}` & Proof (Section 4): `condExp_sq_sub_mean_le`,
  `condExp_sq_sub_var_le`, `ae_tendsto_of_lyapunov_condExp`, `thm_convergence_phi1`,
  `thm_convergence_phi2`, `thm_convergence`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_23280

/-! ### Uniform Coercivity and Drift Upper Bounds -/

section DriftBounds

/-- Positive lower bound on `l(ϕ₁, ϕ₂; θ) = D^2 ϕ₂ ∫_0^T k_1(t; θ) m_2(t) dt` when `D ≠ 0`,
`0 < ε ≤ ϕ₂`, `0 < T`, and `k_1(t; θ) m_2(t) ≥ k_{1, min} m_{2, min} > 0` on `[0, T]`. -/
theorem actorMeanCoercivity_ge_pos {Θ : Type*}
    {D ε ϕ₂ T k₁_min m₂_min : ℝ} {k₁ : ℝ → Θ → ℝ} {θ : Θ} {m₂ : ℝ → ℝ}
    (hD : D ≠ 0) (hε : 0 < ε) (hϕ₂ : ε ≤ ϕ₂) (hT : 0 < T)
    (hk_min : 0 < k₁_min) (hm_min : 0 < m₂_min)
    (hint_prod : IntervalIntegrable (fun t ↦ k₁ t θ * m₂ t) volume 0 T)
    (hlb : ∀ t ∈ Set.Icc (0 : ℝ) T, k₁_min * m₂_min ≤ k₁ t θ * m₂ t) :
    0 < D ^ 2 * ε * (k₁_min * m₂_min * T) ∧
      D ^ 2 * ε * (k₁_min * m₂_min * T) ≤ actorMeanCoercivity D ϕ₂ k₁ θ m₂ T := by
  have hpos : 0 < D ^ 2 * ε * (k₁_min * m₂_min * T) := by positivity
  refine ⟨hpos, ?_⟩
  have hint_le : k₁_min * m₂_min * T ≤ ∫ t in (0 : ℝ)..T, k₁ t θ * m₂ t := by
    have hconst : (∫ _ in (0 : ℝ)..T, k₁_min * m₂_min) = k₁_min * m₂_min * T := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hint_prod hlb
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have hkmT : 0 < k₁_min * m₂_min * T := by positivity
  have hϕ₂_pos : 0 < ϕ₂ := lt_of_lt_of_le hε hϕ₂
  rw [actorMeanCoercivity_def]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂ hD2.le) hint_le hkmT.le (by positivity)

/-- Uniform upper bound on `|h_1(ϕ₁, ϕ₂; θ)|` over `ϕ₁ ∈ [-U₁, U₁]` and `ϕ₂ ∈ [0, U₂]`. -/
theorem abs_actorMeanDrift_le {Θ : Type*}
    {B C D U₁ U₂ M_int ϕ₁ ϕ₂ T : ℝ} {k₁ : ℝ → Θ → ℝ} {θ : Θ} {m₂ : ℝ → ℝ}
    (hϕ₁ : |ϕ₁| ≤ U₁) (hstar : |-((B + C * D) / D ^ 2)| ≤ U₁)
    (hϕ₂_nonneg : 0 ≤ ϕ₂) (hϕ₂_le : ϕ₂ ≤ U₂)
    (hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, k₁ t θ * m₂ t)
    (hint_le : (∫ t in (0 : ℝ)..T, k₁ t θ * m₂ t) ≤ M_int) :
    |actorMeanDrift B C D ϕ₁ ϕ₂ k₁ θ m₂ T| ≤ D ^ 2 * U₂ * M_int * (2 * U₁) := by
  have hU₂ : 0 ≤ U₂ := le_trans hϕ₂_nonneg hϕ₂_le
  have hM : 0 ≤ M_int := le_trans hint_nonneg hint_le
  have hcoerc_nonneg : 0 ≤ actorMeanCoercivity D ϕ₂ k₁ θ m₂ T := by
    rw [actorMeanCoercivity_def]
    positivity
  have hcoerc_le : actorMeanCoercivity D ϕ₂ k₁ θ m₂ T ≤ D ^ 2 * U₂ * M_int := by
    rw [actorMeanCoercivity_def]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    exact mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂_le hD2) hint_le hint_nonneg (by positivity)
  have hdiff : |ϕ₁ - (-((B + C * D) / D ^ 2))| ≤ 2 * U₁ := by
    calc
      |ϕ₁ - (-((B + C * D) / D ^ 2))|
        ≤ |ϕ₁| + |-((B + C * D) / D ^ 2)| := abs_sub _ _
      _ ≤ U₁ + U₁ := add_le_add hϕ₁ hstar
      _ = 2 * U₁ := by ring
  rw [actorMeanDrift_def, abs_mul, abs_neg, abs_of_nonneg hcoerc_nonneg]
  exact mul_le_mul hcoerc_le hdiff (abs_nonneg _) (by positivity)

/-- Asymptotic coercivity of `h_2(ϕ₁, ϕ₂; θ, γ)`: once `γ ≤ (1 / 2) D^2 ε k_{1, min}`, the
exploration drift satisfies `h_2 ≥ (1 / 4) D^2 ε^2 k_{1, min} T > 0` for all `ϕ₂ ≥ ε > 0`. -/
theorem actorVarDrift_ge_pos_of_temp_le {Θ : Type*}
    {D ε ϕ₂ γ T k₁_min : ℝ} {k₁ : ℝ → Θ → ℝ} {θ : Θ}
    (hD : D ≠ 0) (hε : 0 < ε) (hϕ₂ : ε ≤ ϕ₂) (hT : 0 < T) (hk_min : 0 < k₁_min)
    (hγ_le : γ ≤ (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min)
    (hint_k : IntervalIntegrable (fun t ↦ k₁ t θ) volume 0 T)
    (hlb : ∀ t ∈ Set.Icc (0 : ℝ) T, k₁_min ≤ k₁ t θ) :
    0 < (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T ∧
      (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T ≤ actorVarDrift D ϕ₂ γ k₁ θ T := by
  have hpos : 0 < (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T := by positivity
  have hϕ₂_pos : 0 < ϕ₂ := lt_of_lt_of_le hε hϕ₂
  refine ⟨hpos, ?_⟩
  have hint_le : k₁_min * T ≤ ∫ t in (0 : ℝ)..T, k₁ t θ := by
    have hconst : (∫ _ in (0 : ℝ)..T, k₁_min) = k₁_min * T := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hint_k hlb
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have hkT : 0 < k₁_min * T := by positivity
  have h1 : D ^ 2 * ε * (k₁_min * T) ≤ D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂ hD2.le) hint_le hkT.le (by positivity)
  have h2 : γ * T ≤ (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min * T := by nlinarith
  have hinner : (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min * T ≤
      D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T := by
    linarith [show D ^ 2 * ε * (k₁_min * T) = D ^ 2 * ε * k₁_min * T by ring]
  rw [actorVarDrift_def]
  have hinner_nonneg : 0 ≤ (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min * T := by positivity
  calc
    (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T
      = (1 / 2 : ℝ) * ε * ((1 / 2 : ℝ) * D ^ 2 * ε * k₁_min * T) := by ring
    _ ≤ (1 / 2 : ℝ) * ϕ₂ * (D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂ (by norm_num))
          hinner hinner_nonneg (by positivity)

/-- Uniform upper bound on `|h_2(ϕ₁, ϕ₂; θ, γ)|` over `ϕ₂ ∈ [0, U₂]` and `γ ∈ [0, γ_max]`. -/
theorem abs_actorVarDrift_le {Θ : Type*}
    {D U₂ γ_max K_int ϕ₂ γ T : ℝ} {k₁ : ℝ → Θ → ℝ} {θ : Θ}
    (hϕ₂_nonneg : 0 ≤ ϕ₂) (hϕ₂_le : ϕ₂ ≤ U₂) (hT : 0 ≤ T)
    (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ γ_max)
    (hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, k₁ t θ)
    (hint_le : (∫ t in (0 : ℝ)..T, k₁ t θ) ≤ K_int) :
    |actorVarDrift D ϕ₂ γ k₁ θ T| ≤
      (1 / 2 : ℝ) * U₂ * (D ^ 2 * U₂ * K_int + γ_max * T) := by
  have hU₂ : 0 ≤ U₂ := le_trans hϕ₂_nonneg hϕ₂_le
  have hK : 0 ≤ K_int := le_trans hint_nonneg hint_le
  have hγ_max : 0 ≤ γ_max := le_trans hγ_nonneg hγ_le
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hterm1_nonneg : 0 ≤ D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) := by positivity
  have hterm1_le : D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) ≤ D ^ 2 * U₂ * K_int :=
    mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂_le hD2) hint_le hint_nonneg (by positivity)
  have hterm2_nonneg : 0 ≤ γ * T := by positivity
  have hterm2_le : γ * T ≤ γ_max * T := by nlinarith
  have habs_inner : |D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T| ≤
      D ^ 2 * U₂ * K_int + γ_max * T := by
    calc
      |D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) - γ * T|
        ≤ |D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ)| + |γ * T| := abs_sub _ _
      _ = D ^ 2 * ϕ₂ * (∫ t in (0 : ℝ)..T, k₁ t θ) + γ * T := by
          rw [abs_of_nonneg hterm1_nonneg, abs_of_nonneg hterm2_nonneg]
      _ ≤ D ^ 2 * U₂ * K_int + γ_max * T := add_le_add hterm1_le hterm2_le
  rw [actorVarDrift_def, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hϕ₂_nonneg]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hϕ₂_le (by norm_num))
    habs_inner (abs_nonneg _) (by positivity)

end DriftBounds

/-! ### One-Step Conditional Lyapunov Inequalities and Robbins–Siegmund Convergence -/

section StochasticConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **One-step conditional Lyapunov contraction for the policy mean `ϕ₁`**
(`\label{sec:theorem}`, lines 543–557): under projected Robbins–Monro updates
`ϕ_{1, n+1} = Π_{[-U₁, U₁]}(ϕ_{1, n} + a_n (h_{1, n} + ξ_{1, n}))`, martingale-difference noise
`𝔼[ξ_{1, n} | 𝒢_n] = 0`, conditional variance bound `𝔼[ξ_{1, n}^2 | 𝒢_n] ≤ σ₁^2`, and drift
coercivity `(ϕ_{1, n} - ϕ_1^*) h_{1, n} ≤ -c₁ (ϕ_{1, n} - ϕ_1^*)^2`, we have
`𝔼[(ϕ_{1, n+1} - ϕ_1^*)^2 | 𝒢_n] ≤_{a.s.} (ϕ_{1, n} - ϕ_1^*)^2 - 2 c₁ a_n (ϕ_{1, n} - ϕ_1^*)^2 +
(H₁^2 + σ₁^2) a_n^2`. -/
theorem condExp_sq_sub_mean_le
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {U₁ ϕ₁_star a H₁ c₁ σ₁_sq : ℝ} (hU₁ : -U₁ ≤ U₁)
    (hstar_mem : ϕ₁_star ∈ Set.Icc (-U₁) U₁)
    (ha : 0 ≤ a) (hH₁ : 0 ≤ H₁)
    {ϕ₁_curr ϕ₁_next h₁ ξ₁ : Ω → ℝ}
    (hstep : ∀ ω, ϕ₁_next ω =
      projInterval (-U₁) U₁ hU₁ (ϕ₁_curr ω + a * (h₁ ω + ξ₁ ω)))
    (hϕ₁_meas : StronglyMeasurable[𝒢 n] ϕ₁_curr)
    (hh₁_meas : StronglyMeasurable[𝒢 n] h₁)
    (hϕ₁_bdd : ∀ ω, |ϕ₁_curr ω| ≤ U₁)
    (hh₁_bdd : ∀ ω, |h₁ ω| ≤ H₁)
    (hcoerc : ∀ ω, (ϕ₁_curr ω - ϕ₁_star) * h₁ ω ≤ -c₁ * (ϕ₁_curr ω - ϕ₁_star) ^ 2)
    (hint_next : Integrable (fun ω ↦ (ϕ₁_next ω - ϕ₁_star) ^ 2) P)
    (hint_curr : Integrable (fun ω ↦ (ϕ₁_curr ω - ϕ₁_star) ^ 2) P)
    (hint_h1sq : Integrable (fun ω ↦ h₁ ω ^ 2) P)
    (hint_cross0 : Integrable (fun ω ↦ (ϕ₁_curr ω - ϕ₁_star) * h₁ ω) P)
    (hint_ξ : Integrable ξ₁ P)
    (hint_ξsq : Integrable (fun ω ↦ ξ₁ ω ^ 2) P)
    (hint_crossξ : Integrable
      (fun ω ↦ ((ϕ₁_curr ω - ϕ₁_star) + a * h₁ ω) * ξ₁ ω) P)
    (hξ_mart : P[ξ₁ | 𝒢 n] =ᵐ[P] 0)
    (hξ_var : P[fun ω ↦ ξ₁ ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ₁_sq) :
    P[fun ω ↦ (ϕ₁_next ω - ϕ₁_star) ^ 2 | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ (ϕ₁_curr ω - ϕ₁_star) ^ 2 -
        (2 * c₁ * a) * (ϕ₁_curr ω - ϕ₁_star) ^ 2 +
        (H₁ ^ 2 + σ₁_sq) * a ^ 2 := by
  let g : Ω → ℝ := fun ω ↦ (ϕ₁_curr ω - ϕ₁_star) + a * h₁ ω
  let q_det : Ω → ℝ := fun ω ↦ (g ω) ^ 2
  let q_cross : Ω → ℝ := fun ω ↦ (2 * a) * (g ω * ξ₁ ω)
  let q_noise : Ω → ℝ := fun ω ↦ a ^ 2 * ξ₁ ω ^ 2
  have hg_meas : StronglyMeasurable[𝒢 n] g :=
    (hϕ₁_meas.sub stronglyMeasurable_const).add (hh₁_meas.const_mul a)
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ (U₁ + |ϕ₁_star|) + a * H₁ := by
    intro ω
    rw [Real.norm_eq_abs]
    calc
      |(ϕ₁_curr ω - ϕ₁_star) + a * h₁ ω|
        ≤ |ϕ₁_curr ω - ϕ₁_star| + |a * h₁ ω| := abs_add_le _ _
      _ ≤ (|ϕ₁_curr ω| + |ϕ₁_star|) + a * |h₁ ω| := by
          rw [abs_mul, abs_of_nonneg ha]
          exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ (U₁ + |ϕ₁_star|) + a * H₁ := by
          nlinarith [hϕ₁_bdd ω, hh₁_bdd ω]
  have hint_qdet : Integrable q_det P := by
    have heq : q_det = fun ω ↦ (ϕ₁_curr ω - ϕ₁_star) ^ 2 +
        2 * a * ((ϕ₁_curr ω - ϕ₁_star) * h₁ ω) + a ^ 2 * h₁ ω ^ 2 := by
      ext ω; dsimp only [q_det, g]; ring
    rw [heq]
    exact (hint_curr.add (hint_cross0.const_mul (2 * a))).add (hint_h1sq.const_mul (a ^ 2))
  have hint_qcross : Integrable q_cross P := hint_crossξ.const_mul (2 * a)
  have hint_qnoise : Integrable q_noise P := hint_ξsq.const_mul (a ^ 2)
  have hpw : ∀ ω, (ϕ₁_next ω - ϕ₁_star) ^ 2 ≤ q_det ω + q_cross ω + q_noise ω := by
    intro ω
    have hproj := abs_projInterval_sub_of_mem_Icc hU₁ hstar_mem
      (x := ϕ₁_curr ω + a * (h₁ ω + ξ₁ ω))
    rw [← hstep ω] at hproj
    have hsq_le : (ϕ₁_next ω - ϕ₁_star) ^ 2 ≤
        ((ϕ₁_curr ω + a * (h₁ ω + ξ₁ ω)) - ϕ₁_star) ^ 2 :=
      sq_le_sq.mpr hproj
    have hexp : ((ϕ₁_curr ω + a * (h₁ ω + ξ₁ ω)) - ϕ₁_star) ^ 2 =
        q_det ω + q_cross ω + q_noise ω := by
      dsimp only [q_det, q_cross, q_noise, g]
      ring
    linarith
  have hmono := MeasureTheory.condExp_mono (m := 𝒢 n) hint_next
    ((hint_qdet.add hint_qcross).add hint_qnoise) (ae_of_all _ hpw)
  have hadd1 := MeasureTheory.condExp_add (m := 𝒢 n) (hint_qdet.add hint_qcross) hint_qnoise
  have hadd2 := MeasureTheory.condExp_add (m := 𝒢 n) hint_qdet hint_qcross
  have hdet_eq : P[q_det | 𝒢 n] = q_det :=
    MeasureTheory.condExp_of_stronglyMeasurable (𝒢.le n) (hg_meas.pow 2) hint_qdet
  have hcross_eq : P[q_cross | 𝒢 n] =ᵐ[P] 0 := by
    have hcm := MeasureTheory.condExp_smul (μ := P) (m := 𝒢 n) (2 * a) (fun ω ↦ g ω * ξ₁ ω)
    have hpull := MeasureTheory.condExp_stronglyMeasurable_mul_of_bound (𝒢.le n)
      hg_meas hint_ξ ((U₁ + |ϕ₁_star|) + a * H₁) (ae_of_all _ hg_bdd)
    filter_upwards [hcm, hpull, hξ_mart] with ω h1 h2 h3
    change P[(2 * a) • fun ω ↦ g ω * ξ₁ ω | 𝒢 n] ω = 0
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h2' : P[fun ω ↦ g ω * ξ₁ ω | 𝒢 n] ω = g ω * P[ξ₁ | 𝒢 n] ω := h2
    rw [h2', h3]
    simp
  have hnoise_le : P[q_noise | 𝒢 n] ≤ᵐ[P] fun _ ↦ a ^ 2 * σ₁_sq := by
    have hcm := MeasureTheory.condExp_smul (μ := P) (m := 𝒢 n) (a ^ 2) (fun ω ↦ ξ₁ ω ^ 2)
    filter_upwards [hcm, hξ_var] with ω h1 h2
    change P[(a ^ 2) • fun ω ↦ ξ₁ ω ^ 2 | 𝒢 n] ω ≤ a ^ 2 * σ₁_sq
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
  filter_upwards [hmono, hadd1, hadd2, hcross_eq, hnoise_le] with ω hm ha1 ha2 hc hn
  have h1 : P[fun ω ↦ (ϕ₁_next ω - ϕ₁_star) ^ 2 | 𝒢 n] ω ≤
      q_det ω + 0 + a ^ 2 * σ₁_sq := by
    have hstep1 : P[q_det + q_cross + q_noise | 𝒢 n] ω =
        P[q_det | 𝒢 n] ω + P[q_cross | 𝒢 n] ω + P[q_noise | 𝒢 n] ω := by
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply]
    rw [hdet_eq, hc, Pi.zero_apply] at hstep1
    linarith [show P[fun ω ↦ (ϕ₁_next ω - ϕ₁_star) ^ 2 | 𝒢 n] ω ≤
      P[q_det + q_cross + q_noise | 𝒢 n] ω from hm]
  have hdet_bound : q_det ω ≤ (ϕ₁_curr ω - ϕ₁_star) ^ 2 -
      (2 * c₁ * a) * (ϕ₁_curr ω - ϕ₁_star) ^ 2 + H₁ ^ 2 * a ^ 2 := by
    dsimp only [q_det, g]
    have h1' : (ϕ₁_curr ω - ϕ₁_star) * h₁ ω ≤ -c₁ * (ϕ₁_curr ω - ϕ₁_star) ^ 2 := hcoerc ω
    have h2' : h₁ ω ^ 2 ≤ H₁ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hH₁]; exact hh₁_bdd ω)
    have hexp' : ((ϕ₁_curr ω - ϕ₁_star) + a * h₁ ω) ^ 2 =
        (ϕ₁_curr ω - ϕ₁_star) ^ 2 + 2 * a * ((ϕ₁_curr ω - ϕ₁_star) * h₁ ω) + a ^ 2 * h₁ ω ^ 2 := by
      ring
    nlinarith [sq_nonneg a]
  linarith [show a ^ 2 * σ₁_sq + H₁ ^ 2 * a ^ 2 = (H₁ ^ 2 + σ₁_sq) * a ^ 2 by ring]

/-- **One-step conditional Lyapunov contraction for adaptive exploration `ϕ₂`**
(`\label{sec:theorem}`, line 562): under projected updates
`ϕ_{2, n+1} = Π_{[ε, U₂]}(ϕ_{2, n} - a_n (h_{2, n} + ξ_{2, n}))` with `ϕ_{2, n} ≥ ε > 0`,
martingale-difference noise `𝔼[ξ_{2, n} | 𝒢_n] = 0`, conditional variance bound `σ₂^2`, and
asymptotic drift positivity `h_{2, n} ≥ c₂ (ϕ_{2, n} - ε)`, we have
`𝔼[(ϕ_{2, n+1} - ε)^2 | 𝒢_n] ≤_{a.s.} (ϕ_{2, n} - ε)^2 - 2 c₂ a_n (ϕ_{2, n} - ε)^2 +
(H₂^2 + σ₂^2) a_n^2`. -/
theorem condExp_sq_sub_var_le
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {ε U₂ a H₂ c₂ σ₂_sq : ℝ} (hε : 0 < ε) (hεU₂ : ε ≤ U₂)
    (ha : 0 ≤ a) (hH₂ : 0 ≤ H₂)
    {ϕ₂_curr ϕ₂_next h₂ ξ₂ : Ω → ℝ}
    (hstep : ∀ ω, ϕ₂_next ω =
      projInterval ε U₂ hεU₂ (ϕ₂_curr ω - a * (h₂ ω + ξ₂ ω)))
    (hϕ₂_meas : StronglyMeasurable[𝒢 n] ϕ₂_curr)
    (hh₂_meas : StronglyMeasurable[𝒢 n] h₂)
    (hϕ₂_mem : ∀ ω, ϕ₂_curr ω ∈ Set.Icc ε U₂)
    (hh₂_bdd : ∀ ω, |h₂ ω| ≤ H₂)
    (hcoerc : ∀ ω, c₂ * (ϕ₂_curr ω - ε) ≤ h₂ ω)
    (hint_next : Integrable (fun ω ↦ (ϕ₂_next ω - ε) ^ 2) P)
    (hint_curr : Integrable (fun ω ↦ (ϕ₂_curr ω - ε) ^ 2) P)
    (hint_h2sq : Integrable (fun ω ↦ h₂ ω ^ 2) P)
    (hint_cross0 : Integrable (fun ω ↦ (ϕ₂_curr ω - ε) * h₂ ω) P)
    (hint_ξ : Integrable ξ₂ P)
    (hint_ξsq : Integrable (fun ω ↦ ξ₂ ω ^ 2) P)
    (hint_crossξ : Integrable
      (fun ω ↦ ((ϕ₂_curr ω - ε) - a * h₂ ω) * ξ₂ ω) P)
    (hξ_mart : P[ξ₂ | 𝒢 n] =ᵐ[P] 0)
    (hξ_var : P[fun ω ↦ ξ₂ ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ₂_sq) :
    P[fun ω ↦ (ϕ₂_next ω - ε) ^ 2 | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ (ϕ₂_curr ω - ε) ^ 2 -
        (2 * c₂ * a) * (ϕ₂_curr ω - ε) ^ 2 +
        (H₂ ^ 2 + σ₂_sq) * a ^ 2 := by
  have hε_mem : ε ∈ Set.Icc ε U₂ := ⟨le_rfl, hεU₂⟩
  let g : Ω → ℝ := fun ω ↦ (ϕ₂_curr ω - ε) - a * h₂ ω
  let q_det : Ω → ℝ := fun ω ↦ (g ω) ^ 2
  let q_cross : Ω → ℝ := fun ω ↦ (-2 * a) * (g ω * ξ₂ ω)
  let q_noise : Ω → ℝ := fun ω ↦ a ^ 2 * ξ₂ ω ^ 2
  have hg_meas : StronglyMeasurable[𝒢 n] g :=
    (hϕ₂_meas.sub stronglyMeasurable_const).sub (hh₂_meas.const_mul a)
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ (U₂ + ε) + a * H₂ := by
    intro ω
    rw [Real.norm_eq_abs]
    have hlo := (hϕ₂_mem ω).1
    have hhi := (hϕ₂_mem ω).2
    have hdiff_abs : |ϕ₂_curr ω - ε| ≤ U₂ + ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    calc
      |(ϕ₂_curr ω - ε) - a * h₂ ω|
        ≤ |ϕ₂_curr ω - ε| + |a * h₂ ω| := abs_sub _ _
      _ ≤ (U₂ + ε) + a * H₂ := by
          rw [abs_mul, abs_of_nonneg ha]
          nlinarith [hh₂_bdd ω]
  have hint_qdet : Integrable q_det P := by
    have heq : q_det = fun ω ↦ (ϕ₂_curr ω - ε) ^ 2 -
        2 * a * ((ϕ₂_curr ω - ε) * h₂ ω) + a ^ 2 * h₂ ω ^ 2 := by
      ext ω; dsimp only [q_det, g]; ring
    rw [heq]
    exact (hint_curr.sub (hint_cross0.const_mul (2 * a))).add (hint_h2sq.const_mul (a ^ 2))
  have hint_qcross : Integrable q_cross P := hint_crossξ.const_mul (-2 * a)
  have hint_qnoise : Integrable q_noise P := hint_ξsq.const_mul (a ^ 2)
  have hpw : ∀ ω, (ϕ₂_next ω - ε) ^ 2 ≤ q_det ω + q_cross ω + q_noise ω := by
    intro ω
    have hproj := abs_projInterval_sub_of_mem_Icc hεU₂ hε_mem
      (x := ϕ₂_curr ω - a * (h₂ ω + ξ₂ ω))
    rw [← hstep ω] at hproj
    have hsq_le : (ϕ₂_next ω - ε) ^ 2 ≤
        ((ϕ₂_curr ω - a * (h₂ ω + ξ₂ ω)) - ε) ^ 2 :=
      sq_le_sq.mpr hproj
    have hexp : ((ϕ₂_curr ω - a * (h₂ ω + ξ₂ ω)) - ε) ^ 2 =
        q_det ω + q_cross ω + q_noise ω := by
      dsimp only [q_det, q_cross, q_noise, g]
      ring
    linarith
  have hmono := MeasureTheory.condExp_mono (m := 𝒢 n) hint_next
    ((hint_qdet.add hint_qcross).add hint_qnoise) (ae_of_all _ hpw)
  have hadd1 := MeasureTheory.condExp_add (m := 𝒢 n) (hint_qdet.add hint_qcross) hint_qnoise
  have hadd2 := MeasureTheory.condExp_add (m := 𝒢 n) hint_qdet hint_qcross
  have hdet_eq : P[q_det | 𝒢 n] = q_det :=
    MeasureTheory.condExp_of_stronglyMeasurable (𝒢.le n) (hg_meas.pow 2) hint_qdet
  have hcross_eq : P[q_cross | 𝒢 n] =ᵐ[P] 0 := by
    have hcm := MeasureTheory.condExp_smul (μ := P) (m := 𝒢 n) (-2 * a) (fun ω ↦ g ω * ξ₂ ω)
    have hpull := MeasureTheory.condExp_stronglyMeasurable_mul_of_bound (𝒢.le n)
      hg_meas hint_ξ ((U₂ + ε) + a * H₂) (ae_of_all _ hg_bdd)
    filter_upwards [hcm, hpull, hξ_mart] with ω h1 h2 h3
    change P[(-2 * a) • fun ω ↦ g ω * ξ₂ ω | 𝒢 n] ω = 0
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    have h2' : P[fun ω ↦ g ω * ξ₂ ω | 𝒢 n] ω = g ω * P[ξ₂ | 𝒢 n] ω := h2
    rw [h2', h3]
    simp
  have hnoise_le : P[q_noise | 𝒢 n] ≤ᵐ[P] fun _ ↦ a ^ 2 * σ₂_sq := by
    have hcm := MeasureTheory.condExp_smul (μ := P) (m := 𝒢 n) (a ^ 2) (fun ω ↦ ξ₂ ω ^ 2)
    filter_upwards [hcm, hξ_var] with ω h1 h2
    change P[(a ^ 2) • fun ω ↦ ξ₂ ω ^ 2 | 𝒢 n] ω ≤ a ^ 2 * σ₂_sq
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
  filter_upwards [hmono, hadd1, hadd2, hcross_eq, hnoise_le] with ω hm ha1 ha2 hc hn
  have h1 : P[fun ω ↦ (ϕ₂_next ω - ε) ^ 2 | 𝒢 n] ω ≤
      q_det ω + 0 + a ^ 2 * σ₂_sq := by
    have hstep1 : P[q_det + q_cross + q_noise | 𝒢 n] ω =
        P[q_det | 𝒢 n] ω + P[q_cross | 𝒢 n] ω + P[q_noise | 𝒢 n] ω := by
      rw [ha1, Pi.add_apply, ha2, Pi.add_apply]
    rw [hdet_eq, hc, Pi.zero_apply] at hstep1
    linarith [show P[fun ω ↦ (ϕ₂_next ω - ε) ^ 2 | 𝒢 n] ω ≤
      P[q_det + q_cross + q_noise | 𝒢 n] ω from hm]
  have hdet_bound : q_det ω ≤ (ϕ₂_curr ω - ε) ^ 2 -
      (2 * c₂ * a) * (ϕ₂_curr ω - ε) ^ 2 + H₂ ^ 2 * a ^ 2 := by
    dsimp only [q_det, g]
    have hdiff_nonneg : 0 ≤ ϕ₂_curr ω - ε := sub_nonneg.mpr (hϕ₂_mem ω).1
    have h1' : c₂ * (ϕ₂_curr ω - ε) ^ 2 ≤ (ϕ₂_curr ω - ε) * h₂ ω := by
      nlinarith [hcoerc ω]
    have h2' : h₂ ω ^ 2 ≤ H₂ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hH₂]; exact hh₂_bdd ω)
    have hexp' : ((ϕ₂_curr ω - ε) - a * h₂ ω) ^ 2 =
        (ϕ₂_curr ω - ε) ^ 2 - 2 * a * ((ϕ₂_curr ω - ε) * h₂ ω) + a ^ 2 * h₂ ω ^ 2 := by
      ring
    nlinarith [sq_nonneg a]
  linarith [show a ^ 2 * σ₂_sq + H₂ ^ 2 * a ^ 2 = (H₂ ^ 2 + σ₂_sq) * a ^ 2 by ring]

/-- **Robbins–Siegmund Lyapunov convergence engine**: any nonnegative `𝒢`-adapted integrable
process `V_n` satisfying `𝔼[V_{n+1} | 𝒢_n] ≤_{a.s.} V_n - c a_n V_n + C a_n^2` with `c > 0`,
`C ≥ 0`, and Robbins–Monro step sizes `IsRobbinsMonroStepSize a` converges almost surely to `0`. -/
theorem ae_tendsto_of_lyapunov_condExp
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {a : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {V : ℕ → Ω → ℝ}
    (hV_adp : StronglyAdapted 𝒢 V)
    (hV_int : ∀ n, Integrable (V n) P)
    (hV_nonneg : ∀ n ω, 0 ≤ V n ω)
    (hV_step : ∀ n, P[V (n + 1) | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ V n ω - (c * a n) * V n ω + C * a n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ V n ω) atTop (𝓝 0) := by
  let D_proc : ℕ → Ω → ℝ := fun n ω ↦ (c * a n) * V n ω
  let ξ_sched : ℕ → Ω → ℝ := fun n _ ↦ C * a n ^ 2
  have hD_adp : StronglyAdapted 𝒢 D_proc := fun n ↦ (hV_adp n).const_mul (c * a n)
  have hD_nonneg : ∀ n, 0 ≤ᵐ[P] D_proc n := fun n ↦ ae_of_all _ fun ω ↦ by
    dsimp only [D_proc]
    have := ha.nonneg n
    have := hV_nonneg n ω
    positivity
  have hξ_adp : StronglyAdapted 𝒢 ξ_sched := fun _ ↦ stronglyMeasurable_const
  have hξ_nonneg : ∀ n, 0 ≤ᵐ[P] ξ_sched n := fun n ↦ ae_of_all _ fun _ ↦ by
    dsimp only [ξ_sched]
    positivity
  have hξ_int : ∀ n, Integrable (ξ_sched n) P := fun _ ↦ integrable_const _
  have hξ_sum : Summable (fun n ↦ ∫ ω, ξ_sched n ω ∂P) := by
    have heq : (fun n ↦ ∫ ω, ξ_sched n ω ∂P) = fun n ↦ C * a n ^ 2 := by
      ext n
      dsimp only [ξ_sched]
      simp [MeasureTheory.integral_const]
    rw [heq]
    exact ha.summable_sq.mul_left C
  have hasm : MeasureTheory.IsAlmostSupermartingale V
      (fun _ _ ↦ 0) D_proc ξ_sched 𝒢 P := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ stronglyMeasurable_const, hD_adp, hξ_adp, hV_int,
      fun n ↦ ae_of_all _ (hV_nonneg n), fun _ ↦ ae_of_all _ fun _ ↦ le_rfl,
      hD_nonneg, hξ_nonneg, fun n ↦ ?_⟩
    filter_upwards [hV_step n] with ω hω
    dsimp only [D_proc, ξ_sched]
    linarith
  obtain ⟨_, _, hD_sum, hV_lim⟩ :=
    hasm.ae_summable_and_exists_tendsto_of_summable_integral
      (fun _ ↦ integrable_const 0) hξ_int
      (by simp : Summable (fun _ : ℕ ↦ ∫ _ : Ω, (0 : ℝ) ∂P)) hξ_sum
  filter_upwards [hD_sum, hV_lim] with ω hDω ⟨r, hr_nonneg, hr_tendsto⟩
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
    have hev : ∀ᶠ n in atTop, r / 2 ≤ V n ω :=
      ((tendsto_order.mp hr_tendsto).1 (r / 2) (by linarith)).mono fun _ h ↦ h.le
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hcomp : Summable (fun k ↦ (c * (r / 2)) * a (k + N)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ by have := ha.nonneg (k + N); positivity)
        (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hDω)
      dsimp only [D_proc]
      have hk := hN (k + N) (Nat.le_add_left N k)
      have ha_nn := ha.nonneg (k + N)
      calc
        c * (r / 2) * a (k + N)
          = c * a (k + N) * (r / 2) := by ring
        _ ≤ c * a (k + N) * V (k + N) ω :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le ha_nn)
    have ha_shift_sum : Summable (fun k ↦ a (k + N)) := by
      have hpos_cr : 0 < c * (r / 2) := by positivity
      simpa [mul_assoc] using (summable_mul_left_iff hpos_cr.ne').mp hcomp
    exact ha.not_summable ((summable_nat_add_iff N).mp ha_shift_sum)
  rw [hr_zero] at hr_tendsto
  exact hr_tendsto

/-- **Theorem 1, Part I**: under Robbins–Monro learning rates
`IsRobbinsMonroStepSize a` (`∑ a_n = ∞`, `∑ a_n^2 < ∞`, `a_n ≥ 0`), the projected policy-mean
iterates `ϕ_{1, n}` converge almost surely to the oracle value `ϕ_1^* = -(B + C D) / D^2`. -/
theorem thm_convergence_phi1
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {B C D U₁ H₁ c₁ σ₁_sq : ℝ} (hU₁ : -U₁ ≤ U₁)
    (hstar_mem : -((B + C * D) / D ^ 2) ∈ Set.Icc (-U₁) U₁)
    {a : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hc₁ : 0 < c₁) (hH₁ : 0 ≤ H₁) (hσ₁ : 0 ≤ σ₁_sq)
    {ϕ₁ : ℕ → Ω → ℝ} {h₁ ξ₁ : ℕ → Ω → ℝ}
    (hstep : ∀ n ω, ϕ₁ (n + 1) ω =
      projInterval (-U₁) U₁ hU₁ (ϕ₁ n ω + a n * (h₁ n ω + ξ₁ n ω)))
    (hϕ₁_adp : StronglyAdapted 𝒢 ϕ₁)
    (hh₁_adp : StronglyAdapted 𝒢 h₁)
    (hϕ₁_bdd : ∀ n ω, |ϕ₁ n ω| ≤ U₁)
    (hh₁_bdd : ∀ n ω, |h₁ n ω| ≤ H₁)
    (hcoerc : ∀ n ω, (ϕ₁ n ω - (-((B + C * D) / D ^ 2))) * h₁ n ω ≤
      -c₁ * (ϕ₁ n ω - (-((B + C * D) / D ^ 2))) ^ 2)
    (hint_sq : ∀ n, Integrable (fun ω ↦ (ϕ₁ n ω - (-((B + C * D) / D ^ 2))) ^ 2) P)
    (hint_h1sq : ∀ n, Integrable (fun ω ↦ h₁ n ω ^ 2) P)
    (hint_cross0 : ∀ n, Integrable
      (fun ω ↦ (ϕ₁ n ω - (-((B + C * D) / D ^ 2))) * h₁ n ω) P)
    (hint_ξ : ∀ n, Integrable (ξ₁ n) P)
    (hint_ξsq : ∀ n, Integrable (fun ω ↦ ξ₁ n ω ^ 2) P)
    (hint_crossξ : ∀ n, Integrable
      (fun ω ↦ ((ϕ₁ n ω - (-((B + C * D) / D ^ 2))) + a n * h₁ n ω) * ξ₁ n ω) P)
    (hξ_mart : ∀ n, P[ξ₁ n | 𝒢 n] =ᵐ[P] 0)
    (hξ_var : ∀ n, P[fun ω ↦ ξ₁ n ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ₁_sq) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ϕ₁ n ω) atTop (𝓝 (-((B + C * D) / D ^ 2))) := by
  let ϕ₁_star : ℝ := -((B + C * D) / D ^ 2)
  let V₁ : ℕ → Ω → ℝ := fun n ω ↦ (ϕ₁ n ω - ϕ₁_star) ^ 2
  have hV₁_adp : StronglyAdapted 𝒢 V₁ := fun n ↦ (hϕ₁_adp n).sub stronglyMeasurable_const |>.pow 2
  have hV₁_step : ∀ n, P[V₁ (n + 1) | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ V₁ n ω - (2 * c₁ * a n) * V₁ n ω + (H₁ ^ 2 + σ₁_sq) * a n ^ 2 := fun n ↦
    condExp_sq_sub_mean_le hU₁ hstar_mem (ha.nonneg n) hH₁ (hstep n)
      (hϕ₁_adp n) (hh₁_adp n) (hϕ₁_bdd n) (hh₁_bdd n) (hcoerc n)
      (hint_sq (n + 1)) (hint_sq n) (hint_h1sq n) (hint_cross0 n)
      (hint_ξ n) (hint_ξsq n) (hint_crossξ n) (hξ_mart n) (hξ_var n)
  have hV₁_zero := ae_tendsto_of_lyapunov_condExp ha (c := 2 * c₁) (C := H₁ ^ 2 + σ₁_sq)
    (by positivity) (by positivity) hV₁_adp hint_sq (fun _ _ ↦ sq_nonneg _) hV₁_step
  filter_upwards [hV₁_zero] with ω hω
  have habs_zero : Tendsto (fun n ↦ |ϕ₁ n ω - ϕ₁_star|) atTop (𝓝 0) := by
    have hsqrt := hω.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    dsimp only [V₁, Function.comp_apply]
    exact Real.sqrt_sq_eq_abs _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs_zero

/-- **Theorem 1, Part II**: under Robbins–Monro learning rates
`IsRobbinsMonroStepSize a` and scheduled critic temperatures `γ_n = c_γ / b_n → 0` (`b_n → ∞`),
once `n ≥ N₀` places `γ_n` below the asymptotic drift threshold, the projected adaptive actor
exploration iterates `ϕ_{2, n}` converge almost surely to `ε`. -/
theorem thm_convergence_phi2
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {ε U₂ H₂ c₂ σ₂_sq : ℝ} (hε : 0 < ε) (hεU₂ : ε ≤ U₂)
    {a : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hc₂ : 0 < c₂) (hH₂ : 0 ≤ H₂) (hσ₂ : 0 ≤ σ₂_sq)
    {ϕ₂ : ℕ → Ω → ℝ} {h₂ ξ₂ : ℕ → Ω → ℝ}
    (hstep : ∀ n ω, ϕ₂ (n + 1) ω =
      projInterval ε U₂ hεU₂ (ϕ₂ n ω - a n * (h₂ n ω + ξ₂ n ω)))
    (hϕ₂_adp : StronglyAdapted 𝒢 ϕ₂)
    (hh₂_adp : StronglyAdapted 𝒢 h₂)
    (hϕ₂_mem : ∀ n ω, ϕ₂ n ω ∈ Set.Icc ε U₂)
    (hh₂_bdd : ∀ n ω, |h₂ n ω| ≤ H₂)
    (N₀ : ℕ)
    (hcoerc : ∀ n, N₀ ≤ n → ∀ ω, c₂ * (ϕ₂ n ω - ε) ≤ h₂ n ω)
    (hint_sq : ∀ n, Integrable (fun ω ↦ (ϕ₂ n ω - ε) ^ 2) P)
    (hint_h2sq : ∀ n, Integrable (fun ω ↦ h₂ n ω ^ 2) P)
    (hint_cross0 : ∀ n, Integrable (fun ω ↦ (ϕ₂ n ω - ε) * h₂ n ω) P)
    (hint_ξ : ∀ n, Integrable (ξ₂ n) P)
    (hint_ξsq : ∀ n, Integrable (fun ω ↦ ξ₂ n ω ^ 2) P)
    (hint_crossξ : ∀ n, Integrable
      (fun ω ↦ ((ϕ₂ n ω - ε) - a n * h₂ n ω) * ξ₂ n ω) P)
    (hξ_mart : ∀ n, P[ξ₂ n | 𝒢 n] =ᵐ[P] 0)
    (hξ_var : ∀ n, P[fun ω ↦ ξ₂ n ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ₂_sq) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ϕ₂ n ω) atTop (𝓝 ε) := by
  let 𝒢' : Filtration ℕ mΩ :=
    { seq := fun k ↦ 𝒢 (k + N₀)
      mono' := fun i j hij ↦ 𝒢.mono (Nat.add_le_add_right hij N₀)
      le' := fun k ↦ 𝒢.le (k + N₀) }
  let V₂ : ℕ → Ω → ℝ := fun k ω ↦ (ϕ₂ (k + N₀) ω - ε) ^ 2
  have ha' : ProbabilityTheory.IsRobbinsMonroStepSize (fun k ↦ a (k + N₀)) := ha.shift N₀
  have hV₂_adp : StronglyAdapted 𝒢' V₂ := fun k ↦
    ((hϕ₂_adp (k + N₀)).sub stronglyMeasurable_const).pow 2
  have hV₂_step : ∀ k, P[V₂ (k + 1) | 𝒢' k] ≤ᵐ[P]
      fun ω ↦ V₂ k ω - (2 * c₂ * a (k + N₀)) * V₂ k ω +
        (H₂ ^ 2 + σ₂_sq) * a (k + N₀) ^ 2 := by
    intro k
    have hidx : k + 1 + N₀ = (k + N₀) + 1 := by ring
    dsimp only [V₂, 𝒢']
    rw [hidx]
    exact condExp_sq_sub_var_le hε hεU₂ (ha.nonneg (k + N₀)) hH₂
      (hstep (k + N₀)) (hϕ₂_adp (k + N₀)) (hh₂_adp (k + N₀))
      (hϕ₂_mem (k + N₀)) (hh₂_bdd (k + N₀))
      (hcoerc (k + N₀) (Nat.le_add_left N₀ k))
      (hint_sq ((k + N₀) + 1)) (hint_sq (k + N₀)) (hint_h2sq (k + N₀))
      (hint_cross0 (k + N₀)) (hint_ξ (k + N₀)) (hint_ξsq (k + N₀))
      (hint_crossξ (k + N₀)) (hξ_mart (k + N₀)) (hξ_var (k + N₀))
  have hV₂_zero := ae_tendsto_of_lyapunov_condExp ha' (c := 2 * c₂) (C := H₂ ^ 2 + σ₂_sq)
    (by positivity) (by positivity) hV₂_adp (fun k ↦ hint_sq (k + N₀))
    (fun _ _ ↦ sq_nonneg _) hV₂_step
  filter_upwards [hV₂_zero] with ω hω
  have habs_shift : Tendsto (fun k ↦ |ϕ₂ (k + N₀) ω - ε|) atTop (𝓝 0) := by
    have hsqrt := hω.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    dsimp only [V₂, Function.comp_apply]
    exact Real.sqrt_sq_eq_abs _
  have habs_zero : Tendsto (fun n ↦ |ϕ₂ n ω - ε|) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N₀).mp habs_shift
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs_zero

/-- Uniform upper bound on the polynomial-exponential conditional noise variance envelope of
Equation (22) over `ϕ₁ ∈ [-U₁, U₁]` and `ϕ₂ ∈ [ε, U₂]` with
`0 < ε ≤ U₂` and `0 ≤ c'`:
`c' (1 + |ϕ₁|^8 + (log ϕ₂)^8) exp(c' |ϕ₁|^6) ≤`
`c' (1 + U₁^8 + (log U₂)^8 + (log ε)^8) exp(c' U₁^6)`. -/
theorem noiseVarUpperBound_le {c' U₁ ε U₂ ϕ₁ ϕ₂ : ℝ}
    (hc' : 0 ≤ c') (hϕ₁ : |ϕ₁| ≤ U₁) (hε : 0 < ε) (hϕ₂_lo : ε ≤ ϕ₂) (hϕ₂_hi : ϕ₂ ≤ U₂) :
    c' * (1 + |ϕ₁| ^ 8 + Real.log ϕ₂ ^ 8) * Real.exp (c' * |ϕ₁| ^ 6) ≤
      c' * (1 + U₁ ^ 8 + Real.log U₂ ^ 8 + Real.log ε ^ 8) *
        Real.exp (c' * U₁ ^ 6) := by
  have hϕ₂_pos : 0 < ϕ₂ := lt_of_lt_of_le hε hϕ₂_lo
  have hpow8 : |ϕ₁| ^ 8 ≤ U₁ ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hϕ₁ 8
  have hpow6 : |ϕ₁| ^ 6 ≤ U₁ ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hϕ₁ 6
  have hexp : Real.exp (c' * |ϕ₁| ^ 6) ≤ Real.exp (c' * U₁ ^ 6) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow6 hc')
  have hlog_lo : Real.log ε ≤ Real.log ϕ₂ := Real.log_le_log hε hϕ₂_lo
  have hlog_hi : Real.log ϕ₂ ≤ Real.log U₂ := Real.log_le_log hϕ₂_pos hϕ₂_hi
  have hlog_abs : |Real.log ϕ₂| ≤ max |Real.log U₂| |Real.log ε| := by
    rw [abs_le]
    constructor
    · have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith [le_max_right |Real.log U₂| |Real.log ε|]
    · have : Real.log U₂ ≤ |Real.log U₂| := le_abs_self _
      linarith [le_max_left |Real.log U₂| |Real.log ε|]
  have hlog8 : Real.log ϕ₂ ^ 8 ≤ Real.log U₂ ^ 8 + Real.log ε ^ 8 := by
    have h1 : |Real.log ϕ₂| ^ 8 ≤ (max |Real.log U₂| |Real.log ε|) ^ 8 :=
      pow_le_pow_left₀ (abs_nonneg _) hlog_abs 8
    have heven : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x ↦ by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [heven] at h1
    rcases le_total |Real.log U₂| |Real.log ε| with hle | hle
    · rw [max_eq_right hle, heven] at h1
      linarith [show 0 ≤ Real.log U₂ ^ 8 by positivity]
    · rw [max_eq_left hle, heven] at h1
      linarith [show 0 ≤ Real.log ε ^ 8 by positivity]
  have hpoly_nonneg : 0 ≤ 1 + |ϕ₁| ^ 8 + Real.log ϕ₂ ^ 8 := by positivity
  have hpoly_le : 1 + |ϕ₁| ^ 8 + Real.log ϕ₂ ^ 8 ≤
      1 + U₁ ^ 8 + Real.log U₂ ^ 8 + Real.log ε ^ 8 := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly_le hc') hexp (Real.exp_nonneg _) (by positivity)

/-- **Theorem 1**: Main convergence result of Yilie Huang
(`arXiv:2509.23280v1`, Section 4). Suppose the learning-rate sequence `{a_n}` satisfies the
Robbins–Monro conditions (`a_n ≥ 0`, `∑ a_n = ∞`, `∑ a_n^2 < ∞`) and the critic temperature
schedule `γ_n = c_γ / b_n` satisfies `b_n ≥ 1` and `b_n → ∞`. For the ALM-RL policy iterates
`(ϕ_{1, n}, ϕ_{2, n})` driven by the expected policy-gradient drifts `actorMeanDrift` and
`actorVarDrift` and martingale-difference noise
satisfying Equation (22), `(ϕ_{1, n}, ϕ_{2, n})` converges almost
surely to `(ϕ_1^*, ε) = (-(B + C D) / D^2, ε)`. -/
theorem thm_convergence {Θ : Type*}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {B C D T U₁ ε U₂ cγ c' k₁_min k₁_max m₂_min m₂_max : ℝ}
    (hD : D ≠ 0) (hT : 0 < T)
    (hU₁ : -U₁ ≤ U₁) (hstar_mem : -((B + C * D) / D ^ 2) ∈ Set.Icc (-U₁) U₁)
    (hε : 0 < ε) (hεU₂ : ε ≤ U₂)
    (hcγ : 0 < cγ) (hc' : 0 ≤ c')
    (hk_min : 0 < k₁_min) (hm_min : 0 < m₂_min)
    {a b : ℕ → ℝ} (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hb_one : ∀ n, 1 ≤ b n) (hb_tendsto : Tendsto b atTop atTop)
    {k₁ : ℝ → Θ → ℝ} {m₂ : ℕ → Ω → ℝ → ℝ}
    {θ : ℕ → Ω → Θ} {ϕ₁ ϕ₂ Z₁ Z₂ : ℕ → Ω → ℝ}
    (hint_k : ∀ n ω, IntervalIntegrable (fun t ↦ k₁ t (θ n ω)) volume 0 T)
    (hint_prod : ∀ n ω, IntervalIntegrable (fun t ↦ k₁ t (θ n ω) * m₂ n ω t) volume 0 T)
    (hk_bounds : ∀ n ω, ∀ t ∈ Set.Icc (0 : ℝ) T, k₁_min ≤ k₁ t (θ n ω) ∧ k₁ t (θ n ω) ≤ k₁_max)
    (hm_bounds : ∀ n ω, ∀ t ∈ Set.Icc (0 : ℝ) T, m₂_min ≤ m₂ n ω t ∧ m₂ n ω t ≤ m₂_max)
    (hϕ₁_init : ∀ ω, |ϕ₁ 0 ω| ≤ U₁)
    (hϕ₂_init : ∀ ω, ϕ₂ 0 ω ∈ Set.Icc ε U₂)
    (hstep₁ : ∀ n ω, ϕ₁ (n + 1) ω =
      projInterval (-U₁) U₁ hU₁ (ϕ₁ n ω + a n * Z₁ n ω))
    (hstep₂ : ∀ n ω, ϕ₂ (n + 1) ω =
      projInterval ε U₂ hεU₂ (ϕ₂ n ω - a n * Z₂ n ω))
    (hϕ₁_adp : StronglyAdapted 𝒢 ϕ₁) (hϕ₂_adp : StronglyAdapted 𝒢 ϕ₂)
    (hh₁_adp : StronglyAdapted 𝒢
      (fun n ω ↦ actorMeanDrift B C D (ϕ₁ n ω) (ϕ₂ n ω) k₁ (θ n ω) (m₂ n ω) T))
    (hh₂_adp : StronglyAdapted 𝒢
      (fun n ω ↦ actorVarDrift D (ϕ₂ n ω) (criticTempSchedule cγ b n) k₁ (θ n ω) T))
    (hZ₁_mean : ∀ n, P[Z₁ n | 𝒢 n] =ᵐ[P]
      fun ω ↦ actorMeanDrift B C D (ϕ₁ n ω) (ϕ₂ n ω) k₁ (θ n ω) (m₂ n ω) T)
    (hZ₂_mean : ∀ n, P[Z₂ n | 𝒢 n] =ᵐ[P]
      fun ω ↦ actorVarDrift D (ϕ₂ n ω) (criticTempSchedule cγ b n) k₁ (θ n ω) T)
    (hZ₁_var : ∀ n,
      P[fun ω ↦ (Z₁ n ω -
          actorMeanDrift B C D (ϕ₁ n ω) (ϕ₂ n ω) k₁ (θ n ω) (m₂ n ω) T) ^ 2 | 𝒢 n] ≤ᵐ[P]
        fun ω ↦ c' * (1 + |ϕ₁ n ω| ^ 8 + Real.log (ϕ₂ n ω) ^ 8) * Real.exp (c' * |ϕ₁ n ω| ^ 6))
    (hZ₂_var : ∀ n,
      P[fun ω ↦ (Z₂ n ω -
          actorVarDrift D (ϕ₂ n ω) (criticTempSchedule cγ b n) k₁ (θ n ω) T) ^ 2 | 𝒢 n] ≤ᵐ[P]
        fun ω ↦ c' * (1 + |ϕ₁ n ω| ^ 8 + Real.log (ϕ₂ n ω) ^ 8) * Real.exp (c' * |ϕ₁ n ω| ^ 6))
    (hint_Z₁ : ∀ n, Integrable (Z₁ n) P) (hint_Z₁sq : ∀ n, Integrable (fun ω ↦ Z₁ n ω ^ 2) P)
    (hint_Z₂ : ∀ n, Integrable (Z₂ n) P) (hint_Z₂sq : ∀ n, Integrable (fun ω ↦ Z₂ n ω ^ 2) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ϕ₁ n ω) atTop (𝓝 (-((B + C * D) / D ^ 2))) ∧
        Tendsto (fun n ↦ ϕ₂ n ω) atTop (𝓝 ε) := by
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  obtain ⟨ω₀⟩ := hΩ_ne
  let ϕ₁_star : ℝ := -((B + C * D) / D ^ 2)
  let h₁ : ℕ → Ω → ℝ :=
    fun n ω ↦ actorMeanDrift B C D (ϕ₁ n ω) (ϕ₂ n ω) k₁ (θ n ω) (m₂ n ω) T
  let h₂ : ℕ → Ω → ℝ :=
    fun n ω ↦ actorVarDrift D (ϕ₂ n ω) (criticTempSchedule cγ b n) k₁ (θ n ω) T
  let ξ₁ : ℕ → Ω → ℝ := fun n ω ↦ Z₁ n ω - h₁ n ω
  let ξ₂ : ℕ → Ω → ℝ := fun n ω ↦ Z₂ n ω - h₂ n ω
  have hU₁_nonneg : 0 ≤ U₁ := by linarith
  have hstar_abs : |ϕ₁_star| ≤ U₁ := abs_le.mpr hstar_mem
  have hϕ₁_bdd : ∀ n ω, |ϕ₁ n ω| ≤ U₁ := by
    intro n
    induction n with
    | zero => exact hϕ₁_init
    | succ n _ =>
        intro ω
        rw [hstep₁]
        exact abs_le.mpr (projInterval_mem_Icc hU₁ _)
  have hϕ₂_mem : ∀ n ω, ϕ₂ n ω ∈ Set.Icc ε U₂ := by
    intro n
    induction n with
    | zero => exact hϕ₂_init
    | succ n _ =>
        intro ω
        rw [hstep₂]
        exact projInterval_mem_Icc hεU₂ _
  have hU₂_pos : 0 < U₂ := lt_of_lt_of_le hε hεU₂
  have hk_max_pos : 0 < k₁_max :=
    lt_of_lt_of_le hk_min ((hk_bounds 0 ω₀ 0 ⟨le_rfl, hT.le⟩).1.trans
      (hk_bounds 0 ω₀ 0 ⟨le_rfl, hT.le⟩).2)
  have hm_max_pos : 0 < m₂_max :=
    lt_of_lt_of_le hm_min ((hm_bounds 0 ω₀ 0 ⟨le_rfl, hT.le⟩).1.trans
      (hm_bounds 0 ω₀ 0 ⟨le_rfl, hT.le⟩).2)
  have hint_prod_bounds : ∀ n ω,
      0 ≤ (∫ t in (0 : ℝ)..T, k₁ t (θ n ω) * m₂ n ω t) ∧
        (∫ t in (0 : ℝ)..T, k₁ t (θ n ω) * m₂ n ω t) ≤ k₁_max * m₂_max * T := by
    intro n ω
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, k₁ t (θ n ω) * m₂ n ω t := by
      refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
      have hk := le_trans hk_min.le (hk_bounds n ω t ht).1
      have hm := le_trans hm_min.le (hm_bounds n ω t ht).1
      positivity
    have hle : (∫ t in (0 : ℝ)..T, k₁ t (θ n ω) * m₂ n ω t) ≤ k₁_max * m₂_max * T := by
      have hconst : (∫ _ in (0 : ℝ)..T, k₁_max * m₂_max) = k₁_max * m₂_max * T := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT.le (hint_prod n ω) intervalIntegrable_const ?_
      intro t ht
      have hk := hk_bounds n ω t ht
      have hm := hm_bounds n ω t ht
      have hk_nn : 0 ≤ k₁ t (θ n ω) := le_trans hk_min.le hk.1
      have hm_nn : 0 ≤ m₂ n ω t := le_trans hm_min.le hm.1
      exact mul_le_mul hk.2 hm.2 hm_nn hk_max_pos.le
    exact ⟨hnonneg, hle⟩
  have hint_k_bounds : ∀ n ω,
      0 ≤ (∫ t in (0 : ℝ)..T, k₁ t (θ n ω)) ∧
        (∫ t in (0 : ℝ)..T, k₁ t (θ n ω)) ≤ k₁_max * T := by
    intro n ω
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, k₁ t (θ n ω) := by
      refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
      exact le_trans hk_min.le (hk_bounds n ω t ht).1
    have hle : (∫ t in (0 : ℝ)..T, k₁ t (θ n ω)) ≤ k₁_max * T := by
      have hconst : (∫ _ in (0 : ℝ)..T, k₁_max) = k₁_max * T := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT.le (hint_k n ω) intervalIntegrable_const ?_
      intro t ht
      exact (hk_bounds n ω t ht).2
    exact ⟨hnonneg, hle⟩
  let c₁ : ℝ := D ^ 2 * ε * (k₁_min * m₂_min * T)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hcoerc₁ : ∀ n ω, (ϕ₁ n ω - ϕ₁_star) * h₁ n ω ≤ -c₁ * (ϕ₁ n ω - ϕ₁_star) ^ 2 := by
    intro n ω
    have hlb := (actorMeanCoercivity_ge_pos hD hε (hϕ₂_mem n ω).1 hT hk_min hm_min
      (hint_prod n ω) fun t ht ↦ mul_le_mul (hk_bounds n ω t ht).1 (hm_bounds n ω t ht).1
        hm_min.le (le_trans hk_min.le (hk_bounds n ω t ht).1)).2
    have hprod : (ϕ₁ n ω - ϕ₁_star) * h₁ n ω =
        -actorMeanCoercivity D (ϕ₂ n ω) k₁ (θ n ω) (m₂ n ω) T * (ϕ₁ n ω - ϕ₁_star) ^ 2 := by
      dsimp only [h₁, ϕ₁_star]
      rw [actorMeanDrift_def]
      ring
    rw [hprod]
    nlinarith [sq_nonneg (ϕ₁ n ω - ϕ₁_star)]
  let H₁ : ℝ := D ^ 2 * U₂ * (k₁_max * m₂_max * T) * (2 * U₁)
  have hH₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  have hh₁_bdd : ∀ n ω, |h₁ n ω| ≤ H₁ := by
    intro n ω
    exact abs_actorMeanDrift_le (hϕ₁_bdd n ω) hstar_abs
      (le_trans hε.le (hϕ₂_mem n ω).1) (hϕ₂_mem n ω).2
      (hint_prod_bounds n ω).1 (hint_prod_bounds n ω).2
  have hγ_bounds : ∀ n, 0 ≤ criticTempSchedule cγ b n ∧ criticTempSchedule cγ b n ≤ cγ := by
    intro n
    have hb_pos : 0 < b n := lt_of_lt_of_le zero_lt_one (hb_one n)
    refine ⟨div_nonneg hcγ.le hb_pos.le, ?_⟩
    rw [criticTempSchedule_def, div_le_iff₀ hb_pos]
    nlinarith [hb_one n]
  let H₂ : ℝ := (1 / 2 : ℝ) * U₂ * (D ^ 2 * U₂ * (k₁_max * T) + cγ * T)
  have hH₂ : 0 ≤ H₂ := by dsimp only [H₂]; positivity
  have hh₂_bdd : ∀ n ω, |h₂ n ω| ≤ H₂ := by
    intro n ω
    exact abs_actorVarDrift_le (le_trans hε.le (hϕ₂_mem n ω).1) (hϕ₂_mem n ω).2 hT.le
      (hγ_bounds n).1 (hγ_bounds n).2 (hint_k_bounds n ω).1 (hint_k_bounds n ω).2
  have hγ_tendsto := @tendsto_criticTempSchedule_zero cγ b hb_tendsto
  have hthresh_pos : 0 < (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min := by
    have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    positivity
  have hev_γ : ∀ᶠ n in atTop, criticTempSchedule cγ b n ≤ (1 / 2 : ℝ) * D ^ 2 * ε * k₁_min :=
    ((tendsto_order.mp hγ_tendsto).2 ((1 / 2 : ℝ) * D ^ 2 * ε * k₁_min) hthresh_pos).mono
      fun _ h ↦ h.le
  rw [Filter.eventually_atTop] at hev_γ
  obtain ⟨N₀, hN₀⟩ := hev_γ
  let c₂ : ℝ := (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * (T / U₂)
  have hc₂ : 0 < c₂ := by
    have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    dsimp only [c₂]
    positivity
  have hcoerc₂ : ∀ n, N₀ ≤ n → ∀ ω, c₂ * (ϕ₂ n ω - ε) ≤ h₂ n ω := by
    intro n hn ω
    have hlb := (actorVarDrift_ge_pos_of_temp_le hD hε (hϕ₂_mem n ω).1 hT hk_min (hN₀ n hn)
      (hint_k n ω) fun t ht ↦ (hk_bounds n ω t ht).1).2
    have hdiff_nn : 0 ≤ ϕ₂ n ω - ε := sub_nonneg.mpr (hϕ₂_mem n ω).1
    have hdiff_le : ϕ₂ n ω - ε ≤ U₂ := by linarith [(hϕ₂_mem n ω).2]
    have hfrac : (ϕ₂ n ω - ε) / U₂ ≤ 1 := (div_le_one hU₂_pos).mpr hdiff_le
    have hbase_nn : 0 ≤ (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T := by positivity
    calc
      c₂ * (ϕ₂ n ω - ε)
        = ((1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T) * ((ϕ₂ n ω - ε) / U₂) := by
            dsimp only [c₂]
            ring
      _ ≤ ((1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T) * 1 :=
            mul_le_mul_of_nonneg_left hfrac hbase_nn
      _ = (1 / 4 : ℝ) * D ^ 2 * ε ^ 2 * k₁_min * T := mul_one _
      _ ≤ h₂ n ω := hlb
  let σ_sq : ℝ := c' * (1 + U₁ ^ 8 + Real.log U₂ ^ 8 + Real.log ε ^ 8) * Real.exp (c' * U₁ ^ 6)
  have hσ_nonneg : 0 ≤ σ_sq := by dsimp only [σ_sq]; positivity
  have hξ_var₁ : ∀ n, P[fun ω ↦ ξ₁ n ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ_sq := by
    intro n
    filter_upwards [hZ₁_var n] with ω hω
    exact hω.trans (noiseVarUpperBound_le hc' (hϕ₁_bdd n ω) hε (hϕ₂_mem n ω).1 (hϕ₂_mem n ω).2)
  have hξ_var₂ : ∀ n, P[fun ω ↦ ξ₂ n ω ^ 2 | 𝒢 n] ≤ᵐ[P] fun _ ↦ σ_sq := by
    intro n
    filter_upwards [hZ₂_var n] with ω hω
    exact hω.trans (noiseVarUpperBound_le hc' (hϕ₁_bdd n ω) hε (hϕ₂_mem n ω).1 (hϕ₂_mem n ω).2)
  have hh₁_int : ∀ n, Integrable (h₁ n) P := fun n ↦
    Integrable.of_bound ((hh₁_adp n).mono (𝒢.le n)).aestronglyMeasurable H₁
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh₁_bdd n ω)
  have hh₂_int : ∀ n, Integrable (h₂ n) P := fun n ↦
    Integrable.of_bound ((hh₂_adp n).mono (𝒢.le n)).aestronglyMeasurable H₂
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh₂_bdd n ω)
  have hξ_mart₁ : ∀ n, P[ξ₁ n | 𝒢 n] =ᵐ[P] 0 := by
    intro n
    have hsub := MeasureTheory.condExp_sub (hint_Z₁ n) (hh₁_int n) (𝒢 n)
    have hself := MeasureTheory.condExp_of_stronglyMeasurable (𝒢.le n) (hh₁_adp n) (hh₁_int n)
    filter_upwards [hsub, hZ₁_mean n] with ω h1 h2
    change P[Z₁ n - h₁ n | 𝒢 n] ω = 0
    rw [h1, Pi.sub_apply, hself, h2, sub_self]
  have hξ_mart₂ : ∀ n, P[ξ₂ n | 𝒢 n] =ᵐ[P] 0 := by
    intro n
    have hsub := MeasureTheory.condExp_sub (hint_Z₂ n) (hh₂_int n) (𝒢 n)
    have hself := MeasureTheory.condExp_of_stronglyMeasurable (𝒢.le n) (hh₂_adp n) (hh₂_int n)
    filter_upwards [hsub, hZ₂_mean n] with ω h1 h2
    change P[Z₂ n - h₂ n | 𝒢 n] ω = 0
    rw [h1, Pi.sub_apply, hself, h2, sub_self]
  have hint_sq₁ : ∀ n, Integrable (fun ω ↦ (ϕ₁ n ω - ϕ₁_star) ^ 2) P := by
    intro n
    refine Integrable.of_bound
      ((((hϕ₁_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).pow 2).aestronglyMeasurable
      ((2 * U₁) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have h2U₁ : 0 ≤ 2 * U₁ := by positivity
    have hd : |ϕ₁ n ω - ϕ₁_star| ≤ 2 * U₁ := by
      calc
        |ϕ₁ n ω - ϕ₁_star| ≤ |ϕ₁ n ω| + |ϕ₁_star| := abs_sub _ _
        _ ≤ U₁ + U₁ := add_le_add (hϕ₁_bdd n ω) hstar_abs
        _ = 2 * U₁ := by ring
    exact sq_le_sq.mpr (by rw [abs_of_nonneg h2U₁]; exact hd)
  have hint_h1sq : ∀ n, Integrable (fun ω ↦ h₁ n ω ^ 2) P := by
    intro n
    refine Integrable.of_bound (((hh₁_adp n).mono (𝒢.le n)).pow 2).aestronglyMeasurable (H₁ ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hH₁]; exact hh₁_bdd n ω)
  have hint_cross0₁ : ∀ n, Integrable (fun ω ↦ (ϕ₁ n ω - ϕ₁_star) * h₁ n ω) P := by
    intro n
    refine Integrable.of_bound
      ((((hϕ₁_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).mul
        ((hh₁_adp n).mono (𝒢.le n))).aestronglyMeasurable
      ((2 * U₁) * H₁) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hd : |ϕ₁ n ω - ϕ₁_star| ≤ 2 * U₁ := by
      calc
        |ϕ₁ n ω - ϕ₁_star| ≤ |ϕ₁ n ω| + |ϕ₁_star| := abs_sub _ _
        _ ≤ U₁ + U₁ := add_le_add (hϕ₁_bdd n ω) hstar_abs
        _ = 2 * U₁ := by ring
    exact mul_le_mul hd (hh₁_bdd n ω) (abs_nonneg _) (by positivity)
  have hint_ξ₁ : ∀ n, Integrable (ξ₁ n) P := fun n ↦ (hint_Z₁ n).sub (hh₁_int n)
  have hint_ξsq₁ : ∀ n, Integrable (fun ω ↦ ξ₁ n ω ^ 2) P := by
    intro n
    refine Integrable.mono' (((hint_Z₁sq n).const_mul 2).add ((hint_h1sq n).const_mul 2))
      ((hint_ξ₁ n).aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    dsimp only [ξ₁, Pi.add_apply]
    nlinarith [sq_nonneg (Z₁ n ω + h₁ n ω)]
  have hint_crossξ₁ : ∀ n, Integrable
      (fun ω ↦ ((ϕ₁ n ω - ϕ₁_star) + a n * h₁ n ω) * ξ₁ n ω) P := by
    intro n
    let M₁ : ℝ := 2 * U₁ + |a n| * H₁
    refine Integrable.mono' ((hint_ξ₁ n).norm.const_mul M₁)
      (((((hϕ₁_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).add
        (((hh₁_adp n).mono (𝒢.le n)).const_mul (a n))).aestronglyMeasurable.mul
        (hint_ξ₁ n).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ξ₁ n ω)]
    have hg : |(ϕ₁ n ω - ϕ₁_star) + a n * h₁ n ω| ≤ M₁ := by
      calc
        |(ϕ₁ n ω - ϕ₁_star) + a n * h₁ n ω|
          ≤ |ϕ₁ n ω - ϕ₁_star| + |a n * h₁ n ω| := abs_add_le _ _
        _ ≤ (|ϕ₁ n ω| + |ϕ₁_star|) + |a n| * |h₁ n ω| := by
            rw [abs_mul]; exact add_le_add (abs_sub _ _) le_rfl
        _ ≤ (U₁ + U₁) + |a n| * H₁ := by
            nlinarith [hϕ₁_bdd n ω, hh₁_bdd n ω, abs_nonneg (a n)]
        _ = M₁ := by dsimp only [M₁]; ring
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have hint_sq₂ : ∀ n, Integrable (fun ω ↦ (ϕ₂ n ω - ε) ^ 2) P := by
    intro n
    refine Integrable.of_bound
      ((((hϕ₂_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).pow 2).aestronglyMeasurable
      (U₂ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have hd : |ϕ₂ n ω - ε| ≤ U₂ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hϕ₂_mem n ω).1)]
      linarith [(hϕ₂_mem n ω).2]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hU₂_pos.le]; exact hd)
  have hint_h2sq : ∀ n, Integrable (fun ω ↦ h₂ n ω ^ 2) P := by
    intro n
    refine Integrable.of_bound (((hh₂_adp n).mono (𝒢.le n)).pow 2).aestronglyMeasurable (H₂ ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hH₂]; exact hh₂_bdd n ω)
  have hint_cross0₂ : ∀ n, Integrable (fun ω ↦ (ϕ₂ n ω - ε) * h₂ n ω) P := by
    intro n
    refine Integrable.of_bound
      ((((hϕ₂_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).mul
        ((hh₂_adp n).mono (𝒢.le n))).aestronglyMeasurable
      (U₂ * H₂) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hd : |ϕ₂ n ω - ε| ≤ U₂ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hϕ₂_mem n ω).1)]
      linarith [(hϕ₂_mem n ω).2]
    exact mul_le_mul hd (hh₂_bdd n ω) (abs_nonneg _) hU₂_pos.le
  have hint_ξ₂ : ∀ n, Integrable (ξ₂ n) P := fun n ↦ (hint_Z₂ n).sub (hh₂_int n)
  have hint_ξsq₂ : ∀ n, Integrable (fun ω ↦ ξ₂ n ω ^ 2) P := by
    intro n
    refine Integrable.mono' (((hint_Z₂sq n).const_mul 2).add ((hint_h2sq n).const_mul 2))
      ((hint_ξ₂ n).aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    dsimp only [ξ₂, Pi.add_apply]
    nlinarith [sq_nonneg (Z₂ n ω + h₂ n ω)]
  have hint_crossξ₂ : ∀ n, Integrable
      (fun ω ↦ ((ϕ₂ n ω - ε) - a n * h₂ n ω) * ξ₂ n ω) P := by
    intro n
    let M₂ : ℝ := U₂ + |a n| * H₂
    refine Integrable.mono' ((hint_ξ₂ n).norm.const_mul M₂)
      (((((hϕ₂_adp n).mono (𝒢.le n)).sub stronglyMeasurable_const).sub
        (((hh₂_adp n).mono (𝒢.le n)).const_mul (a n))).aestronglyMeasurable.mul
        (hint_ξ₂ n).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ξ₂ n ω)]
    have hg : |(ϕ₂ n ω - ε) - a n * h₂ n ω| ≤ M₂ := by
      have hd : |ϕ₂ n ω - ε| ≤ U₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hϕ₂_mem n ω).1)]
        linarith [(hϕ₂_mem n ω).2]
      calc
        |(ϕ₂ n ω - ε) - a n * h₂ n ω|
          ≤ |ϕ₂ n ω - ε| + |a n * h₂ n ω| := abs_sub _ _
        _ ≤ U₂ + |a n| * |h₂ n ω| := by
            rw [abs_mul]; exact add_le_add hd le_rfl
        _ ≤ U₂ + |a n| * H₂ := by
            nlinarith [hh₂_bdd n ω, abs_nonneg (a n)]
        _ = M₂ := rfl
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have hstep₁' : ∀ n ω, ϕ₁ (n + 1) ω =
      projInterval (-U₁) U₁ hU₁ (ϕ₁ n ω + a n * (h₁ n ω + ξ₁ n ω)) := by
    intro n ω
    rw [hstep₁]
    congr 2
    dsimp only [ξ₁]
    ring
  have hstep₂' : ∀ n ω, ϕ₂ (n + 1) ω =
      projInterval ε U₂ hεU₂ (ϕ₂ n ω - a n * (h₂ n ω + ξ₂ n ω)) := by
    intro n ω
    rw [hstep₂]
    congr 2
    dsimp only [ξ₂]
    ring
  have hconv₁ := thm_convergence_phi1 hU₁ hstar_mem ha hc₁ hH₁ hσ_nonneg hstep₁' hϕ₁_adp hh₁_adp
    hϕ₁_bdd hh₁_bdd hcoerc₁ hint_sq₁ hint_h1sq hint_cross0₁ hint_ξ₁ hint_ξsq₁ hint_crossξ₁
    hξ_mart₁ hξ_var₁
  have hconv₂ := thm_convergence_phi2 hε hεU₂ ha hc₂ hH₂ hσ_nonneg hstep₂' hϕ₂_adp hh₂_adp
    hϕ₂_mem hh₂_bdd N₀ hcoerc₂ hint_sq₂ hint_h2sq hint_cross0₂ hint_ξ₂ hint_ξsq₂ hint_crossξ₂
    hξ_mart₂ hξ_var₂
  filter_upwards [hconv₁, hconv₂] with ω h1 h2
  exact ⟨h1, h2⟩

end StochasticConvergence

end Papers.arxiv_2509_23280
