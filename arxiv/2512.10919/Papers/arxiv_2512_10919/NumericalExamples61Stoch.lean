module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.LocalStability
public import Papers.arxiv_2512_10919.NoisyGlobalWitnesses
public import Papers.arxiv_2512_10919.StochasticLocal
public import Papers.arxiv_2512_10919.StochasticPreliminaries
public import Papers.arxiv_2512_10919.VariableControlStability
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Tactic.FinCases

/-!
# Numerical Example 6.1 (Stochastic): Spectral Norm and Maximum Norm

Stochastic spectral-norm (`(2a)`) and maximum-norm (`(2b)`) computations for Example 6.1
(`\label{ex:р3с2.5}`, Section 6) of Braverman and Rodkina, *Global stabilization of the planar
Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.example61_2a_spectral_norm`,
  `Papers.arxiv_2512_10919.example61_2a_below_threshold_spectral_norm_ge`: spectral-norm
  stochastic stabilization at $(\alpha, \beta, \ell, \bar\ell) = (0.34, 0.15, 0.2, 0.1)$ and
  inapplicability of the direct spectral-norm criterion at $(0.34, 0.1)$ for noise levels
  $(0.08, 0.02)$, $(0.12, 0.05)$, $(0.12, 0.08)$, and $(0.2, 0.08)$.
* `Papers.arxiv_2512_10919.example61_2b_max_norm`: maximum-norm stochastic stabilization at
  $(\alpha, \beta, \ell, \bar\ell) = (0.36, 0.132, 0.211, 0.118)$ with shared Rademacher noise.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section SpectralNormExample61

private lemma example61_stoch_pq :
    RickerParams.example61Params.p = 7 / 3 ∧ RickerParams.example61Params.q = 4 / 3 ∧
      RickerParams.example61Params.a = 1 / 2 ∧ RickerParams.example61Params.b = 1 / 2 := by
  have hr : RickerParams.example61Params.r = 3 := by rw [RickerParams.example61Params_def]
  have hs : RickerParams.example61Params.s = 5 / 2 := by rw [RickerParams.example61Params_def]
  have ha : RickerParams.example61Params.a = 1 / 2 := by rw [RickerParams.example61Params_def]
  have hb : RickerParams.example61Params.b = 1 / 2 := by rw [RickerParams.example61Params_def]
  have hp : RickerParams.example61Params.p = 7 / 3 := by
    rw [RickerParams.p_def, hr, hs, ha, hb]; norm_num
  have hq : RickerParams.example61Params.q = 4 / 3 := by
    rw [RickerParams.q_def, hr, hs, ha, hb]; norm_num
  exact ⟨hp, hq, ha, hb⟩

private lemma example61_l2_sq_lt {α β hi : ℝ}
    (h1 : ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).trace < 2 * hi)
    (hc : ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
          RickerParams.example61Params.pbcJacobian α β).trace ^ 2 -
        4 * ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
          RickerParams.example61Params.pbcJacobian α β).det <
      (2 * hi - ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).trace) ^ 2) :
    (RickerParams.example61Params.pbcJacobian α β).l2OpNorm ^ 2 < hi := by
  rw [RickerParams.l2OpNorm_sq_fin_two]
  have h2 := (Real.sqrt_lt' (by linarith)).mpr hc
  linarith

private lemma example61_l2_sq_gt {α β lo : ℝ}
    (hc : (max (2 * lo - ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).trace) 0) ^ 2 <
      ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).trace ^ 2 -
      4 * ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).det) :
    lo < (RickerParams.example61Params.pbcJacobian α β).l2OpNorm ^ 2 := by
  rw [RickerParams.l2OpNorm_sq_fin_two]
  have h1 : max (2 * lo - ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
        RickerParams.example61Params.pbcJacobian α β).trace) 0 <
      √(((RickerParams.example61Params.pbcJacobian α β)ᵀ *
          RickerParams.example61Params.pbcJacobian α β).trace ^ 2 -
        4 * ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
          RickerParams.example61Params.pbcJacobian α β).det) :=
    (Real.lt_sqrt (le_max_right _ _)).mpr hc
  linarith [le_max_left (2 * lo - ((RickerParams.example61Params.pbcJacobian α β)ᵀ *
    RickerParams.example61Params.pbcJacobian α β).trace) 0]

private lemma example61_spectral_prod_gt_one
    (α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ b₁ b₂ b₃ b₄ : ℝ)
    (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
    (h₁ : b₁ < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm ^ 2)
    (h₂ : b₂ < (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm ^ 2)
    (h₃ : b₃ < (RickerParams.example61Params.pbcJacobian α₃ β₃).l2OpNorm ^ 2)
    (h₄ : b₄ < (RickerParams.example61Params.pbcJacobian α₄ β₄).l2OpNorm ^ 2)
    (hprod : 1 < b₁ * b₂ * b₃ * b₄) :
    1 < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₃ β₃).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₄ β₄).l2OpNorm := by
  have hsq_gt : 1 ^ 2 < ((RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm *
      (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm *
      (RickerParams.example61Params.pbcJacobian α₃ β₃).l2OpNorm *
      (RickerParams.example61Params.pbcJacobian α₄ β₄).l2OpNorm) ^ 2 := by
    rw [one_pow, mul_pow, mul_pow, mul_pow]
    have h12 : b₁ * b₂ < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm ^ 2 :=
      mul_lt_mul h₁ h₂.le hb₂ (sq_nonneg _)
    have h123 : b₁ * b₂ * b₃ < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₃ β₃).l2OpNorm ^ 2 :=
      mul_lt_mul h12 h₃.le hb₃ (by positivity)
    have h1234 : b₁ * b₂ * b₃ * b₄ <
        (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₂ β₂).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₃ β₃).l2OpNorm ^ 2 *
        (RickerParams.example61Params.pbcJacobian α₄ β₄).l2OpNorm ^ 2 :=
      mul_lt_mul h123 h₄.le hb₄ (by positivity)
    linarith
  have hn1 := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian α₁ β₁)
  have hn2 := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian α₂ β₂)
  have hn3 := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian α₃ β₃)
  have hn4 := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian α₄ β₄)
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (mul_nonneg (mul_nonneg hn1 hn2) hn3) hn4) hsq_gt

/-- Spectral-norm stochastic stabilization on `example61Params` at
$(\alpha, \beta, \ell, \bar\ell) = (0.34, 0.15, 0.2, 0.1)$ under independent clamped Rademacher
noise. Proves the four exact $\ell^2$ eigenvalue intervals around $2.43701$, $0.314298$, $2.15317$,
$0.592392$, that the product of the four spectral norms lies in $(0.988, 0.989) < 1$, and full
`thm_locKolm` exponential stabilization on `EuclideanSpace ℝ (Fin 2)`. -/
theorem example61_2a_spectral_norm :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
    let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
    let e₂ := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    StochControlAdmissible (17 / 50) (3 / 20) (1 / 5) (1 / 10) ∧
      (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm ^ 2 ∈
        Set.Ioo (2.43700 : ℝ) 2.43702 ∧
      (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm ^ 2 ∈
        Set.Ioo (0.31429 : ℝ) 0.31430 ∧
      (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm ^ 2 ∈
        Set.Ioo (2.15317 : ℝ) 2.15318 ∧
      (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm ^ 2 ∈
        Set.Ioo (0.59239 : ℝ) 0.59240 ∧
      (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm ∈
          Set.Ioo (0.988 : ℝ) 0.989 ∧
      (∫ ω, Real.log ‖RickerParams.conjCLM e₂
        (RickerParams.example61Params.pbcJacobian (17 / 50 + 1 / 5 * ξ 0 ω)
          (3 / 20 + 1 / 10 * χ 0 ω))‖ ∂μ < 0) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
        ∀ (u₀ : Fin 2 → ℝ) (τ : (ℕ → ℝ × ℝ) → WithTop ℕ),
          IsStoppingTime (stochFiltration ξ χ
            rademacherProd_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_ξ
            rademacherProd_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_χ) τ →
          (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
          (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
            ‖e₂ (RickerParams.example61Params.stochTrajectory (17 / 50) (3 / 20) (1 / 5) (1 / 10)
              ξ χ u₀ ω k - RickerParams.example61Params.equilibrium)‖ < δ) →
          (∃ Ωγ, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
            ∀ ω ∈ Ωγ,
              (∀ m ≥ (τ ω).untopD 0,
                ‖e₂ (RickerParams.example61Params.stochTrajectory (17 / 50) (3 / 20) (1 / 5)
                  (1 / 10) ξ χ u₀ ω m - RickerParams.example61Params.equilibrium)‖ ≤
                  η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
              Tendsto (fun m ↦ RickerParams.example61Params.stochTrajectory (17 / 50) (3 / 20)
                (1 / 5) (1 / 10) ξ χ u₀ ω m) atTop
                (𝓝 RickerParams.example61Params.equilibrium)) ∧
          (∃ Ωγ1 n₀, MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
            ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
              ‖e₂ (RickerParams.example61Params.stochTrajectory (17 / 50) (3 / 20) (1 / 5) (1 / 10)
                ξ χ u₀ ω m - RickerParams.example61Params.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  intro ν_rad ν μ ξ χ e₂
  obtain ⟨hp, hq, ha, hb⟩ := example61_stoch_pq
  have hctrl : StochControlAdmissible (17 / 50) (3 / 20) (1 / 5) (1 / 10) := by
    rw [stochControlAdmissible_iff]; norm_num
  have hJ1_mem : (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm ^ 2 ∈
      Set.Ioo (2.43700 : ℝ) 2.43702 := by
    refine ⟨example61_l2_sq_gt ?_, example61_l2_sq_lt ?_ ?_⟩ <;>
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hJ2_mem : (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm ^ 2 ∈
      Set.Ioo (0.31429 : ℝ) 0.31430 := by
    refine ⟨example61_l2_sq_gt ?_, example61_l2_sq_lt ?_ ?_⟩ <;>
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hJ3_mem : (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm ^ 2 ∈
      Set.Ioo (2.15317 : ℝ) 2.15318 := by
    refine ⟨example61_l2_sq_gt ?_, example61_l2_sq_lt ?_ ?_⟩ <;>
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hJ4_mem : (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm ^ 2 ∈
      Set.Ioo (0.59239 : ℝ) 0.59240 := by
    refine ⟨example61_l2_sq_gt ?_, example61_l2_sq_lt ?_ ?_⟩ <;>
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb] <;> norm_num
  have hn₁ := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20))
  have hn₂ := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4))
  have hn₃ := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4))
  have hn₄ := Matrix.l2OpNorm_nonneg (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20))
  have hprod_lo : (0.988 : ℝ) <
      (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm := by
    have hsq_gt : (0.988 : ℝ) ^ 2 <
        ((RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow]
      have h12 : (2.43700 : ℝ) * 0.31429 <
          (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm ^ 2 *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm ^ 2 :=
        mul_lt_mul hJ1_mem.1 hJ2_mem.1.le (by norm_num) (sq_nonneg _)
      have h123 : (2.43700 : ℝ) * 0.31429 * 2.15317 < _ :=
        mul_lt_mul h12 hJ3_mem.1.le (by norm_num) (by positivity)
      have h1234 : (2.43700 : ℝ) * 0.31429 * 2.15317 * 0.59239 < _ :=
        mul_lt_mul h123 hJ4_mem.1.le (by norm_num) (by positivity)
      linarith [show (0.988 : ℝ) ^ 2 < 2.43700 * 0.31429 * 2.15317 * 0.59239 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_gt
  have hprod_hi :
      (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm < 0.989 := by
    have hsq_lt :
        ((RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm) ^ 2 <
          (0.989 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow]
      have h12 :
          (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm ^ 2 *
          (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm ^ 2 <
            2.43702 * 0.31430 :=
        mul_lt_mul' hJ1_mem.2.le hJ2_mem.2 (sq_nonneg _) (by positivity)
      have h123 : _ < (2.43702 : ℝ) * 0.31430 * 2.15318 :=
        mul_lt_mul' h12.le hJ3_mem.2 (sq_nonneg _) (by positivity)
      have h1234 : _ < (2.43702 : ℝ) * 0.31430 * 2.15318 * 0.59240 :=
        mul_lt_mul' h123.le hJ4_mem.2 (sq_nonneg _) (by positivity)
      linarith [show (2.43702 : ℝ) * 0.31430 * 2.15318 * 0.59240 < (0.989 : ℝ) ^ 2 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hlog :
      ∫ ω, Real.log ‖RickerParams.conjCLM e₂
        (RickerParams.example61Params.pbcJacobian (17 / 50 + 1 / 5 * ξ 0 ω)
          (3 / 20 + 1 / 10 * χ 0 ω))‖ ∂μ < 0 := by
    let F : ℝ × ℝ → ℝ := fun q ↦ Real.log ‖RickerParams.conjCLM e₂
      (RickerParams.example61Params.pbcJacobian (17 / 50 + 1 / 5 * q.1)
        (3 / 20 + 1 / 10 * q.2))‖
    have hF_cont : Continuous F :=
      (RickerParams.example61Params.continuous_log_norm_conjCLM_pbcJacobian e₂).comp
        (f := fun q : ℝ × ℝ ↦ (17 / 50 + 1 / 5 * q.1, 3 / 20 + 1 / 10 * q.2)) (by fun_prop)
    change ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ < 0
    rw [integral_rademacherProd_of_continuous hF_cont]
    dsimp [F, e₂]
    simp only [RickerParams.norm_conjCLM_euclidean]
    have h_m1_m1 : (17 / 50 + 1 / 5 * (-1 : ℝ)) = 7 / 50 ∧
        (3 / 20 + 1 / 10 * (-1 : ℝ)) = 1 / 20 := ⟨by norm_num, by norm_num⟩
    have h_m1_p1 : (3 / 20 + 1 / 10 * (1 : ℝ)) = 1 / 4 := by norm_num
    have h_p1_m1 : (17 / 50 + 1 / 5 * (1 : ℝ)) = 27 / 50 := by norm_num
    rw [h_m1_m1.1, h_m1_m1.2, h_m1_p1, h_p1_m1]
    have hp₁ : 0 < (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 hn₁ (by linarith [hJ1_mem.1])
    have hp₂ : 0 < (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 hn₂ (by linarith [hJ2_mem.1])
    have hp₃ : 0 < (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 hn₃ (by linarith [hJ3_mem.1])
    have hp₄ : 0 < (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 hn₄ (by linarith [hJ4_mem.1])
    have hlog_sum :
        Real.log (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm =
          Real.log ((RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm) := by
      rw [← Real.log_mul hp₁.ne' hp₃.ne',
        ← Real.log_mul (mul_pos hp₁ hp₃).ne' hp₄.ne',
        ← Real.log_mul (mul_pos (mul_pos hp₁ hp₃) hp₄).ne' hp₂.ne']
      ring
    have hlog_neg :
        Real.log ((RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 20)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (7 / 50) (1 / 4)).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian (27 / 50) (1 / 20)).l2OpNorm) < 0 :=
      Real.log_neg (by positivity) (by linarith [hprod_hi])
    linarith
  exact ⟨hctrl, hJ1_mem, hJ2_mem, hJ3_mem, hJ4_mem, ⟨hprod_lo, hprod_hi⟩, hlog,
    fun γ hγ ↦ RickerParams.example61Params.thm_locKolm e₂ hctrl
      rademacherProd_noiseAssumptions2Joint.toNoiseAssumptions1 hlog hγ⟩

/-- On `example61Params` at `α = 0.34, β = 0.1`, direct evaluation with the spectral norm fails
(`∫ log ‖conjCLM e₂ J‖ > 0`) for all four noise amplitude pairs `(0.08, 0.02)`,
`(0.12, 0.05)`, `(0.12, 0.08)`, and `(0.2, 0.08)`. -/
theorem example61_2a_below_threshold_spectral_norm_ge :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
    let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
    let e₂ := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    (∀ l lbar : ℝ, (l = 2 / 25 ∧ lbar = 1 / 50) ∨ (l = 3 / 25 ∧ lbar = 1 / 20) ∨
        (l = 3 / 25 ∧ lbar = 2 / 25) ∨ (l = 1 / 5 ∧ lbar = 2 / 25) →
      0 < ∫ ω, Real.log ‖RickerParams.conjCLM e₂
        (RickerParams.example61Params.pbcJacobian (17 / 50 + l * ξ 0 ω)
          (1 / 10 + lbar * χ 0 ω))‖ ∂μ) := by
  intro ν_rad ν μ ξ χ e₂ l lbar hcase
  obtain ⟨hp, hq, ha, hb⟩ := example61_stoch_pq
  have hmain (α₁ α₂ β₁ β₃ b₁ b₂ b₃ b₄ : ℝ)
      (h1 : (17 / 50 : ℝ) - l = α₁ ∧ (17 / 50 : ℝ) + l = α₂ ∧
        (1 / 10 : ℝ) - lbar = β₁ ∧ (1 / 10 : ℝ) + lbar = β₃)
      (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hb₄ : 0 < b₄)
      (hJ₁ : b₁ < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm ^ 2)
      (hJ₂ : b₂ < (RickerParams.example61Params.pbcJacobian α₂ β₁).l2OpNorm ^ 2)
      (hJ₃ : b₃ < (RickerParams.example61Params.pbcJacobian α₁ β₃).l2OpNorm ^ 2)
      (hJ₄ : b₄ < (RickerParams.example61Params.pbcJacobian α₂ β₃).l2OpNorm ^ 2)
      (hprod : 1 < b₁ * b₂ * b₃ * b₄) :
      0 < ∫ ω, Real.log ‖RickerParams.conjCLM e₂
        (RickerParams.example61Params.pbcJacobian (17 / 50 + l * ξ 0 ω)
          (1 / 10 + lbar * χ 0 ω))‖ ∂μ := by
    let F : ℝ × ℝ → ℝ := fun q ↦ Real.log ‖RickerParams.conjCLM e₂
      (RickerParams.example61Params.pbcJacobian (17 / 50 + l * q.1)
        (1 / 10 + lbar * q.2))‖
    have hF_cont : Continuous F :=
      (RickerParams.example61Params.continuous_log_norm_conjCLM_pbcJacobian e₂).comp
        (f := fun q : ℝ × ℝ ↦ (17 / 50 + l * q.1, 1 / 10 + lbar * q.2)) (by fun_prop)
    change 0 < ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ
    rw [integral_rademacherProd_of_continuous hF_cont]
    dsimp [F, e₂]
    simp only [RickerParams.norm_conjCLM_euclidean]
    have hm1 : 17 / 50 + l * (-1 : ℝ) = α₁ := by linarith [h1.1]
    have hp1 : 17 / 50 + l * (1 : ℝ) = α₂ := by linarith [h1.2.1]
    have hm2 : 1 / 10 + lbar * (-1 : ℝ) = β₁ := by linarith [h1.2.2.1]
    have hp2 : 1 / 10 + lbar * (1 : ℝ) = β₃ := by linarith [h1.2.2.2]
    rw [hm1, hp1, hm2, hp2]
    have hp₁ : 0 < (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith [hJ₁, hb₁])
    have hp₂ : 0 < (RickerParams.example61Params.pbcJacobian α₂ β₁).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith [hJ₂, hb₂])
    have hp₃ : 0 < (RickerParams.example61Params.pbcJacobian α₁ β₃).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith [hJ₃, hb₃])
    have hp₄ : 0 < (RickerParams.example61Params.pbcJacobian α₂ β₃).l2OpNorm :=
      lt_of_pow_lt_pow_left₀ 2 (Matrix.l2OpNorm_nonneg _) (by linarith [hJ₄, hb₄])
    have hpgt := example61_spectral_prod_gt_one α₁ β₁ α₂ β₁ α₁ β₃ α₂ β₃ b₁ b₂ b₃ b₄
      hb₂ hb₃ hb₄ hJ₁ hJ₂ hJ₃ hJ₄ hprod
    have hlog_sum :
        Real.log (RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian α₁ β₃).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian α₂ β₁).l2OpNorm +
          Real.log (RickerParams.example61Params.pbcJacobian α₂ β₃).l2OpNorm =
          Real.log ((RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian α₂ β₁).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian α₁ β₃).l2OpNorm *
            (RickerParams.example61Params.pbcJacobian α₂ β₃).l2OpNorm) := by
      rw [← Real.log_mul hp₁.ne' hp₃.ne',
        ← Real.log_mul (mul_pos hp₁ hp₃).ne' hp₂.ne',
        ← Real.log_mul (mul_pos (mul_pos hp₁ hp₃) hp₂).ne' hp₄.ne']
      ring
    have hpos : 0 < Real.log ((RickerParams.example61Params.pbcJacobian α₁ β₁).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₂ β₁).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₁ β₃).l2OpNorm *
        (RickerParams.example61Params.pbcJacobian α₂ β₃).l2OpNorm) := Real.log_pos hpgt
    linarith
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine hmain (13 / 50) (21 / 50) (2 / 25) (3 / 25)
      (161 / 100) (88 / 100) (155 / 100) (81 / 100)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) <;>
      · refine example61_l2_sq_gt ?_
        simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
  · refine hmain (11 / 50) (23 / 50) (1 / 20) (3 / 20)
      (190 / 100) (80 / 100) (174 / 100) (64 / 100)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) <;>
      · refine example61_l2_sq_gt ?_
        simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
  · refine hmain (11 / 50) (23 / 50) (1 / 50) (9 / 50)
      (196 / 100) (85 / 100) (170 / 100) (60 / 100)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) <;>
      · refine example61_l2_sq_gt ?_
        simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
  · refine hmain (7 / 50) (27 / 50) (1 / 50) (9 / 50)
      (249 / 100) (64 / 100) (223 / 100) (39 / 100)
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) <;>
      · refine example61_l2_sq_gt ?_
        simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num

end SpectralNormExample61

section MaxNormExample61

/-- Maximum-norm stochastic stabilization on `example61Params` at
$(\alpha, \beta, \ell, \bar\ell) = (0.36, 0.132, 0.211, 0.118)$ with shared clamped Rademacher
noise (`χ = ξ`). Proves exact $\ell^\infty$ norms $0.5015 = 1003/2000$ at $\xi = 1$ and
$1.9785 = 3957/2000$ at $\xi = -1$, expected log norm $\frac{1}{2} \ln(3968871 / 4000000) < 0$
(where $3968871 / 4000000 = 0.99221775 < 0.992218$), and full `thm_locKolm` exponential
stabilization. -/
theorem example61_2b_max_norm :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν_rad)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    let e_inf := LinearEquiv.refl ℝ (Fin 2 → ℝ)
    StochControlAdmissible (9 / 25) (33 / 250) (211 / 1000) (59 / 500) ∧
      (RickerParams.example61Params.pbcJacobian (571 / 1000) (1 / 4)).linftyOpNorm =
        1003 / 2000 ∧
      (RickerParams.example61Params.pbcJacobian (149 / 1000) (7 / 500)).linftyOpNorm =
        3957 / 2000 ∧
      ∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (RickerParams.example61Params.pbcJacobian (9 / 25 + 211 / 1000 * ξ 0 ω)
          (33 / 250 + 59 / 500 * ξ 0 ω))‖ ∂μ = (1 / 2 : ℝ) * Real.log (3968871 / 4000000) ∧
      (∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (RickerParams.example61Params.pbcJacobian (9 / 25 + 211 / 1000 * ξ 0 ω)
          (33 / 250 + 59 / 500 * ξ 0 ω))‖ ∂μ < 0) ∧
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ μ_rate > 0, ∃ η > 0, ∃ δ > 0,
        ∀ (u₀ : Fin 2 → ℝ) (τ : (ℕ → ℝ) → WithTop ℕ),
          IsStoppingTime (stochFiltration ξ ξ
            rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_ξ
            rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1.measurable_χ) τ →
          (∀ᵐ ω ∂μ, τ ω ≠ ⊤) →
          (∀ᵐ ω ∂μ, ∀ k : ℕ, τ ω = k →
            ‖e_inf (RickerParams.example61Params.stochTrajectory (9 / 25) (33 / 250) (211 / 1000)
              (59 / 500) ξ ξ u₀ ω k - RickerParams.example61Params.equilibrium)‖ < δ) →
          (∃ Ωγ, MeasurableSet Ωγ ∧ ENNReal.ofReal (1 - γ) < μ Ωγ ∧
            ∀ ω ∈ Ωγ,
              (∀ m ≥ (τ ω).untopD 0,
                ‖e_inf (RickerParams.example61Params.stochTrajectory (9 / 25) (33 / 250)
                  (211 / 1000) (59 / 500) ξ ξ u₀ ω m -
                  RickerParams.example61Params.equilibrium)‖ ≤
                  η * Real.exp (-μ_rate * ((m : ℝ) - (((τ ω).untopD 0 : ℕ) : ℝ)))) ∧
              Tendsto (fun m ↦ RickerParams.example61Params.stochTrajectory (9 / 25) (33 / 250)
                (211 / 1000) (59 / 500) ξ ξ u₀ ω m) atTop
                (𝓝 RickerParams.example61Params.equilibrium)) ∧
          (∃ Ωγ1 n₀, MeasurableSet Ωγ1 ∧ ENNReal.ofReal (1 - γ) < μ Ωγ1 ∧
            ∀ ω ∈ Ωγ1, ∀ m ≥ n₀,
              ‖e_inf (RickerParams.example61Params.stochTrajectory (9 / 25) (33 / 250) (211 / 1000)
                (59 / 500) ξ ξ u₀ ω m - RickerParams.example61Params.equilibrium)‖ ≤
                η * Real.exp (-μ_rate * ((m : ℝ) - (n₀ : ℝ)))) := by
  intro ν_rad μ ξ e_inf
  obtain ⟨hp, hq, ha, hb⟩ := example61_stoch_pq
  have hctrl : StochControlAdmissible (9 / 25) (33 / 250) (211 / 1000) (59 / 500) := by
    rw [stochControlAdmissible_iff]; norm_num
  have hnorm_hi :
      (RickerParams.example61Params.pbcJacobian (571 / 1000) (1 / 4)).linftyOpNorm =
        1003 / 2000 := by
    rw [RickerParams.example61Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
  have hnorm_lo :
      (RickerParams.example61Params.pbcJacobian (149 / 1000) (7 / 500)).linftyOpNorm =
        3957 / 2000 := by
    rw [RickerParams.example61Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, ha, hb]; norm_num
  have hint_eq :
      ∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (RickerParams.example61Params.pbcJacobian (9 / 25 + 211 / 1000 * ξ 0 ω)
          (33 / 250 + 59 / 500 * ξ 0 ω))‖ ∂μ =
        (1 / 2 : ℝ) * Real.log (3968871 / 4000000) := by
    let F : ℝ → ℝ := fun x ↦ Real.log ‖RickerParams.conjCLM e_inf
      (RickerParams.example61Params.pbcJacobian (9 / 25 + 211 / 1000 * x)
        (33 / 250 + 59 / 500 * x))‖
    have hF_meas : Measurable F :=
      ((RickerParams.example61Params.continuous_log_norm_conjCLM_pbcJacobian e_inf).comp
        (f := fun x : ℝ ↦ (9 / 25 + 211 / 1000 * x, 33 / 250 + 59 / 500 * x))
        (by fun_prop)).measurable
    change ∫ ω, F (ξ 0 ω) ∂μ = _
    rw [integral_rademacherDiag hF_meas]
    dsimp [F, e_inf]
    simp only [RickerParams.norm_conjCLM_refl]
    rw [show (9 / 25 : ℝ) + 211 / 1000 * (-1) = 149 / 1000 by norm_num,
      show (33 / 250 : ℝ) + 59 / 500 * (-1) = 7 / 500 by norm_num,
      show (9 / 25 : ℝ) + 211 / 1000 * 1 = 571 / 1000 by norm_num,
      show (33 / 250 : ℝ) + 59 / 500 * 1 = 1 / 4 by norm_num,
      hnorm_lo, hnorm_hi, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num; ring
  have hlog :
      ∫ ω, Real.log ‖RickerParams.conjCLM e_inf
        (RickerParams.example61Params.pbcJacobian (9 / 25 + 211 / 1000 * ξ 0 ω)
          (33 / 250 + 59 / 500 * ξ 0 ω))‖ ∂μ < 0 := by
    rw [hint_eq]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨hctrl, hnorm_hi, hnorm_lo, hint_eq, hlog,
    fun γ hγ ↦ RickerParams.example61Params.thm_locKolm e_inf hctrl
      rademacherDiag_noiseAssumptions2Joint.toNoiseAssumptions1 hlog hγ⟩

end MaxNormExample61

end Papers.arxiv_2512_10919
