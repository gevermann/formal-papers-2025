module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.LocalDescent

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Finite-Horizon Local Basin Convergence Theorems, Counterexample, and Nonconvex Witness

This module establishes the main finite-horizon local convergence and basin-stability theorems for
preconditioned stochastic gradient descent (PSGD) in a nonconvex local `M`-Polyak–Łojasiewicz
basin on `EuclideanSpace ℝ ι`, together with a genuine-carrier step-cap counterexample and a
joint nonconvex stochastic witness on an infinite product space:

1. **Fixed and diminishing learning-rate theorems (`psgd_local_fixed_lr_convergence`,
   `psgd_local_fixed_lr_cond_gap_of_pos_stability`, `psgd_local_diminishing_lr_convergence`,
   `psgd_local_diminishing_lr_cond_gap_of_pos_stability`)**: conditional geometric convergence to
   the preconditioned noise floor `α_bar * L * K / (2 * μPL * μ)` under constant stepsizes and
   conditional `O(1 / k)` convergence under harmonic stepsizes, paired with explicit finite-horizon
   survival-probability lower bounds.
2. **Harmonic step-cap counterexample and nonconvex infinite-product witness**:
   `not_psgd_local_diminishing_lr_without_step_cap_counterexample` on `EuclideanSpace ℝ (Fin 1)`
   and `psgd_local_nonconvex_infinitePi_witness_fin_two` on `EuclideanSpace ℝ (Fin 2)` with
   anisotropic `M = diag(1, 4)`, globally nonconvex quartic objective `F`, and i.i.d. Bernoulli
   noise on `ℕ → Bool`.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».psgd_local_fixed_lr_convergence`
- `Papers.«arxiv-2511.19716».psgd_local_fixed_lr_cond_gap_of_pos_stability`
- `Papers.«arxiv-2511.19716».psgd_local_diminishing_lr_convergence`
- `Papers.«arxiv-2511.19716».psgd_local_diminishing_lr_cond_gap_of_pos_stability`
- `Papers.«arxiv-2511.19716».not_psgd_local_diminishing_lr_without_step_cap_counterexample`
- `Papers.«arxiv-2511.19716».psgd_local_nonconvex_infinitePi_witness_fin_two`

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{thm:3rdmainthm}` (lines 490–536, 1445–1604): `psgd_local_fixed_lr_convergence`,
  `psgd_local_fixed_lr_cond_gap_of_pos_stability`.
- `\label{thm:4thmainthm}` (lines 544–594, 1610–1743): `psgd_local_diminishing_lr_convergence`,
  `psgd_local_diminishing_lr_cond_gap_of_pos_stability`,
  `not_psgd_local_diminishing_lr_without_step_cap_counterexample`.
- `\label{sec:local}` nonconvex basin model: `psgd_local_nonconvex_infinitePi_witness_fin_two`.

## Formalization notes

- `\label{thm:4thmainthm}` (lines 564–566): the harmonic stepsize assumptions impose
  `0 < α₁ = β / (γ + 1) ≤ μ / (L * KG)` (if `KG > 0`) and `β > 1 / (μ * μPL)`, omitting the
  contraction-factor cap `α₁ = β / (γ + 1) ≤ 1 / (μ * μPL)` needed to keep
  `1 - a / (γ + k) = 1 - α_k * μ * μPL ≥ 0` in the induction step (lines 1668–1670) when
  `KG < μ * μPL / L`. `not_psgd_local_diminishing_lr_without_step_cap_counterexample` satisfies all
  assumptions (i)–(v) on `EuclideanSpace ℝ (Fin 1)` (including `0 < KG`,
  `β / (γ + 1) ≤ μ / (L * KG)`, `β > 2 / (μ * μPL)`, and `P(Ω_T) = 1`) while violating the stated
  bound (`1 / 2 > 16 / 35`); `psgd_local_diminishing_lr_convergence` adds
  `β / (γ + 1) ≤ 1 / (μ * μPL)` while retaining line 566's sharper `β > 1 / (μ * μPL)`.
-/

public section

namespace Papers.arxiv_2511_19716

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder RealInnerProductSpace Topology

/-! ### Section 4: Main Local Basin Convergence Theorems -/

section MainLocalTheorems

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]
  {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)}

/-- Constant-stepsize finite-horizon local basin convergence and survival-probability guarantee:
for `0 < α_bar`, `(0 < KG → α_bar ≤ μ / (L * KG))`, and `α_bar < 1 / (μ * μPL)`, the conditional
expected optimality gap on `survivalEvent` contracts geometrically at rate `1 - α_bar * μPL * μ`
toward `α_bar * L * K / (2 * μPL * μ)` while `P.real (survivalEvent ...)` satisfies the explicit
barrier-and-overshoot lower bound. -/
theorem psgd_local_fixed_lr_convergence
    {r r_plus μPL L αQG μ KG K α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {δ : ℕ → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hT : 1 ≤ T) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hPL : HasLocalMPL M U r μPL F) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) μ KG K)
    (hov : HasControlledOneStepOvershoot P M U r r_plus F (fun _ ↦ α_bar) g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) T δ)
    (hcond : HasCondLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) T μ KG K)
    (hw₁ : w₁ ∈ metricBasin M (localMinSet U F) r)
    (hα_pos : 0 < α_bar) (hα_kg : 0 < KG → α_bar ≤ μ / (L * KG)) (hα_pl : α_bar < 1 / (μ * μPL)) :
    let w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
    let ρ := α_bar * μPL * μ
    let C := α_bar * L * K / (2 * μPL * μ)
    let B := (αQG / 2) * r ^ 2
    (P (survivalEvent M U r F w T) ≠ 0 →
      ∀ k : ℕ, 1 ≤ k → k ≤ T →
        ∫ ω, (F (w k ω) - localMinVal U F) ∂(ProbabilityTheory.cond P
            (survivalEvent M U r F w T)) ≤
          C + (1 - ρ) ^ (k - 1) * (F w₁ - localMinVal U F - C)) ∧
    max 0 (1 - (F w₁ - localMinVal U F +
        (L / 2) * α_bar ^ 2 * K * ((T - 1 : ℕ) : ℝ)) / B -
        ∑ k ∈ Finset.Icc 1 (T - 1), δ k) ≤
      P.real (survivalEvent M U r F w T) := by
  dsimp only
  let w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
  have hμ_pos : 0 < μ := (hasLocalMMomentBounds_iff.mp hmom).1
  have hμPL_pos : 0 < μPL := hPL.pos
  have hρ_pos : 0 < α_bar * μPL * μ := by positivity
  have hρ_lt : α_bar * μPL * μ < 1 := by
    have hprod_pos : 0 < μ * μPL := mul_pos hμ_pos hμPL_pos
    have hmul := mul_lt_mul_of_pos_right hα_pl hprod_pos
    rw [one_div_mul_cancel hprod_pos.ne'] at hmul; linarith
  refine ⟨fun hP_T k hk1 hkT ↦ ?_, ?_⟩
  · let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
    have hprob_PT : IsProbabilityMeasure P_T := ProbabilityTheory.cond_isProbabilityMeasure hP_T
    have hrec := linear_recurrence_le
      (x := fun j ↦ ∫ ω, (F (w j ω) - localMinVal U F) ∂P_T) hρ_pos hρ_lt.le
      (fun j hj1 hjT1 ↦ psgd_local_cond_survival_gap_step_le hM hr hrr hS hsub hVU hPL hL hξ_meas
        hmom hcond hP_T hj1 hjT1 hα_pos.le hα_kg) hk1 hkT
    have hw1 : ∫ ω, (F (w 1 ω) - localMinVal U F) ∂P_T = F w₁ - localMinVal U F := by
      simp [w, integral_const]
    have hfloor : ((L / 2) * α_bar ^ 2 * K) / (α_bar * μPL * μ) =
        α_bar * L * K / (2 * μPL * μ) := by
      have := hα_pos.ne'; have := hμ_pos.ne'; have := hμPL_pos.ne'; field_simp
    rwa [hw1, hfloor] at hrec
  · have hsurv := psgd_local_basin_survival_prob_ge hM hr hrr hT hS hsub hVU hL hQG hξ_meas
      hmom hov hw₁ (fun _ _ _ ↦ ⟨hα_pos.le, hα_kg⟩)
    have hsum_const : (L / 2) * K * ∑ _k ∈ Finset.Icc 1 (T - 1), α_bar ^ 2 =
        (L / 2) * α_bar ^ 2 * K * ((T - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show T - 1 + 1 - 1 = T - 1 by omega]; ring
    rwa [hsum_const] at hsurv

/-- Corollary of `psgd_local_fixed_lr_convergence` automatically discharging
`P (survivalEvent M U r F w T) ≠ 0` whenever the stability lower bound's inner expression is
strictly positive. -/
theorem psgd_local_fixed_lr_cond_gap_of_pos_stability
    {r r_plus μPL L αQG μ KG K α_bar : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {δ : ℕ → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hT : 1 ≤ T) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hPL : HasLocalMPL M U r μPL F) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) μ KG K)
    (hov : HasControlledOneStepOvershoot P M U r r_plus F (fun _ ↦ α_bar) g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) T δ)
    (hcond : HasCondLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) T μ KG K)
    (hw₁ : w₁ ∈ metricBasin M (localMinSet U F) r)
    (hα_pos : 0 < α_bar) (hα_kg : 0 < KG → α_bar ≤ μ / (L * KG)) (hα_pl : α_bar < 1 / (μ * μPL))
    (hstab_pos : 0 < 1 - (F w₁ - localMinVal U F +
        (L / 2) * α_bar ^ 2 * K * ((T - 1 : ℕ) : ℝ)) / ((αQG / 2) * r ^ 2) -
        ∑ k ∈ Finset.Icc 1 (T - 1), δ k) :
    let w := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
    let ρ := α_bar * μPL * μ
    let C := α_bar * L * K / (2 * μPL * μ)
    P (survivalEvent M U r F w T) ≠ 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ T →
        ∫ ω, (F (w k ω) - localMinVal U F) ∂(ProbabilityTheory.cond P
            (survivalEvent M U r F w T)) ≤
          C + (1 - ρ) ^ (k - 1) * (F w₁ - localMinVal U F - C) := by
  dsimp only
  obtain ⟨hgap, hprob⟩ := psgd_local_fixed_lr_convergence hM hr hrr hT hS hsub hVU hPL hL hQG
    hξ_meas hmom hov hcond hw₁ hα_pos hα_kg hα_pl
  have hreal_pos := (hstab_pos.trans_le (le_max_right 0 _)).trans_le hprob
  have hP_ne : P (survivalEvent M U r F (psgdIterates M (fun _ ↦ α_bar) w₁ g ξ) T) ≠ 0 :=
    fun hzero ↦ by simp [Measure.real, hzero] at hreal_pos
  exact ⟨hP_ne, hgap hP_ne⟩

/-- Harmonic-stepsize finite-horizon local basin convergence and survival-probability guarantee:
with `α k = β / (γ + k)`, `0 < γ`, `(0 < KG → β / (γ + 1) ≤ μ / (L * KG))`, `1 / (μ * μPL) < β`,
and the initial contraction-factor cap `β / (γ + 1) ≤ 1 / (μ * μPL)`, the conditional expected
optimality gap on `survivalEvent` decays at rate `ν / (γ + k)` for `1 ≤ k ≤ T` while
`P.real (survivalEvent ...)` satisfies the harmonic barrier-and-overshoot lower bound. -/
theorem psgd_local_diminishing_lr_convergence
    {r r_plus μPL L αQG μ KG K β γ : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {δ : ℕ → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hT : 1 ≤ T) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hPL : HasLocalMPL M U r μPL F) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) μ KG K)
    (hov : HasControlledOneStepOvershoot P M U r r_plus F (fun k ↦ β / (γ + (k : ℝ))) g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) T δ)
    (hcond : HasCondLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) T μ KG K)
    (hw₁ : w₁ ∈ metricBasin M (localMinSet U F) r) (hγ : 0 < γ)
    (hα₁_kg : 0 < KG → β / (γ + 1) ≤ μ / (L * KG))
    (hβ : 1 / (μ * μPL) < β) (hα₁_pl : β / (γ + 1) ≤ 1 / (μ * μPL)) :
    let α : ℕ → ℝ := fun k ↦ β / (γ + (k : ℝ))
    let w := psgdIterates M α w₁ g ξ
    let m := μ * μPL
    let c := L * K / 2
    let B := (αQG / 2) * r ^ 2
    let ν := max (c * β ^ 2 / (β * m - 1)) ((γ + 1) * (F w₁ - localMinVal U F))
    (P (survivalEvent M U r F w T) ≠ 0 →
      ∀ k : ℕ, 1 ≤ k → k ≤ T →
        ∫ ω, (F (w k ω) - localMinVal U F) ∂(ProbabilityTheory.cond P
            (survivalEvent M U r F w T)) ≤
          ν / (γ + (k : ℝ))) ∧
    max 0 (1 - (F w₁ - localMinVal U F +
        c * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2) / B -
        ∑ k ∈ Finset.Icc 1 (T - 1), δ k) ≤
      P.real (survivalEvent M U r F w T) := by
  dsimp only
  let α : ℕ → ℝ := fun k ↦ β / (γ + (k : ℝ))
  let w := psgdIterates M α w₁ g ξ
  rcases hasLocalMMomentBounds_iff.mp hmom with ⟨hμ_pos, _, _, hK_nn, _, _, _⟩
  have hμPL_pos : 0 < μPL := hPL.pos
  have hL_pos : 0 < L := hL.pos
  have hm_pos : 0 < μ * μPL := mul_pos hμ_pos hμPL_pos
  have hβ_pos : 0 < β := (one_div_pos.mpr hm_pos).trans hβ
  have ha_gt : 1 < β * (μ * μPL) := by
    have hmul := mul_lt_mul_of_pos_right hβ hm_pos
    rw [one_div_mul_cancel hm_pos.ne'] at hmul; linarith
  have hα_le_one (j : ℕ) (hj1 : 1 ≤ j) : α j ≤ β / (γ + 1) := by
    have hj_cast : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    exact div_le_div_of_nonneg_left hβ_pos.le (by linarith) (by linarith)
  have hα_nn (j : ℕ) : 0 ≤ α j :=
    div_nonneg hβ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨fun hP_T k hk1 hkT ↦ ?_, ?_⟩
  · let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
    have hprob_PT : IsProbabilityMeasure P_T := ProbabilityTheory.cond_isProbabilityMeasure hP_T
    have hnonneg : ∀ j : ℕ, 1 ≤ j → j ≤ T - 1 →
        0 ≤ 1 - (β * (μ * μPL)) / (γ + (j : ℝ)) := fun j hj1 _ ↦ by
      have hprod : (β * (μ * μPL)) / (γ + (j : ℝ)) = α j * (μ * μPL) := by dsimp only [α]; ring
      have hle : α j * (μ * μPL) ≤ 1 :=
        (mul_le_mul_of_nonneg_right ((hα_le_one j hj1).trans hα₁_pl) hm_pos.le).trans_eq
          (one_div_mul_cancel hm_pos.ne')
      linarith
    have hx : ∀ j : ℕ, 1 ≤ j → j ≤ T - 1 →
        ∫ ω, (F (w (j + 1) ω) - localMinVal U F) ∂P_T ≤
          (1 - (β * (μ * μPL)) / (γ + (j : ℝ))) * ∫ ω, (F (w j ω) - localMinVal U F) ∂P_T +
            ((L * K / 2) * β ^ 2) / (γ + (j : ℝ)) ^ 2 := fun j hj1 hjT1 ↦ by
      have hstep := psgd_local_cond_survival_gap_step_le hM hr hrr hS hsub hVU hPL hL hξ_meas
        hmom hcond hP_T hj1 hjT1 (hα_nn j) (fun hKG ↦ (hα_le_one j hj1).trans (hα₁_kg hKG))
      have heq1 : α j * μPL * μ = (β * (μ * μPL)) / (γ + (j : ℝ)) := by dsimp only [α]; ring
      have heq2 : (L / 2) * (α j) ^ 2 * K = ((L * K / 2) * β ^ 2) / (γ + (j : ℝ)) ^ 2 := by
        dsimp only [α]
        have := (add_pos_of_pos_of_nonneg hγ (Nat.cast_nonneg j)).ne'; field_simp
      rwa [heq1, heq2] at hstep
    have hrec := harmonic_recurrence_le
      (x := fun j ↦ ∫ ω, (F (w j ω) - localMinVal U F) ∂P_T)
      hγ ha_gt (by positivity) hnonneg hx hk1 hkT
    have hw1 : ∫ ω, (F (w 1 ω) - localMinVal U F) ∂P_T = F w₁ - localMinVal U F := by
      simp [w, integral_const]
    rwa [hw1] at hrec
  · have hsurv := psgd_local_basin_survival_prob_ge hM hr hrr hT hS hsub hVU hL hQG hξ_meas hmom
      hov hw₁ (fun j hj1 _ ↦ ⟨hα_nn j, fun hKG ↦ (hα_le_one j hj1).trans (hα₁_kg hKG)⟩)
    rwa [show (L / 2) * K = L * K / 2 by ring] at hsurv

/-- Corollary of `psgd_local_diminishing_lr_convergence` automatically discharging
`P (survivalEvent M U r F w T) ≠ 0` whenever the harmonic stability lower bound's inner expression
is strictly positive. -/
theorem psgd_local_diminishing_lr_cond_gap_of_pos_stability
    {r r_plus μPL L αQG μ KG K β γ : ℝ} {F : EuclideanSpace ℝ ι → ℝ} {δ : ℕ → ℝ}
    {w₁ : EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hT : 1 ≤ T) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hPL : HasLocalMPL M U r μPL F) (hL : HasLocalMLipschitzGradOn M V L F)
    (hQG : HasLocalQuadraticGrowth M U r_plus αQG F) (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) μ KG K)
    (hov : HasControlledOneStepOvershoot P M U r r_plus F (fun k ↦ β / (γ + (k : ℝ))) g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) T δ)
    (hcond : HasCondLocalMMomentBounds P M U r F g hξ_meas
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) T μ KG K)
    (hw₁ : w₁ ∈ metricBasin M (localMinSet U F) r) (hγ : 0 < γ)
    (hα₁_kg : 0 < KG → β / (γ + 1) ≤ μ / (L * KG))
    (hβ : 1 / (μ * μPL) < β) (hα₁_pl : β / (γ + 1) ≤ 1 / (μ * μPL))
    (hstab_pos : 0 < 1 - (F w₁ - localMinVal U F +
        (L * K / 2) * ∑ k ∈ Finset.Icc 1 (T - 1), (β / (γ + (k : ℝ))) ^ 2) /
          ((αQG / 2) * r ^ 2) - ∑ k ∈ Finset.Icc 1 (T - 1), δ k) :
    let α : ℕ → ℝ := fun k ↦ β / (γ + (k : ℝ))
    let w := psgdIterates M α w₁ g ξ
    let m := μ * μPL
    let c := L * K / 2
    let ν := max (c * β ^ 2 / (β * m - 1)) ((γ + 1) * (F w₁ - localMinVal U F))
    P (survivalEvent M U r F w T) ≠ 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ T →
        ∫ ω, (F (w k ω) - localMinVal U F) ∂(ProbabilityTheory.cond P
            (survivalEvent M U r F w T)) ≤
          ν / (γ + (k : ℝ)) := by
  dsimp only
  obtain ⟨hgap, hprob⟩ := psgd_local_diminishing_lr_convergence hM hr hrr hT hS hsub hVU hPL hL
    hQG hξ_meas hmom hov hcond hw₁ hγ hα₁_kg hβ hα₁_pl
  have hreal_pos := (hstab_pos.trans_le (le_max_right 0 _)).trans_le hprob
  have hP_ne : P (survivalEvent M U r F
      (psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ) T) ≠ 0 :=
    fun hzero ↦ by simp [Measure.real, hzero] at hreal_pos
  exact ⟨hP_ne, hgap hP_ne⟩

end MainLocalTheorems

/-! ### Section 5: Step-Cap Counterexample and Nonconvex Infinite-Product Witness -/

section CounterexampleAndWitness

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the harmonic-stepsize bound when the
initial contraction-factor cap `β / (γ + 1) ≤ 1 / (μ * μPL)` is omitted: with `M = 1`,
`F(w) = (1 / 2) ‖w‖²`, exact deterministic gradient `g(w, ξ) = w`, `r = 1`, `r_plus = 10`, `T = 2`,
`μ = 1`, `KG = 1 / 2`, `K = 1 / 2`, `μPL = 1`, `L = 1`, `αQG = 1`, `δ _ = 4 / 81`, `γ = 3`,
`β = 8`, and `w₁ = single 0 1`, all local assumptions (including `0 < KG`,
`β / (γ + 1) ≤ μ / (L * KG)`, `2 / (μ * μPL) < β`, and `P(survivalEvent ...) = 1 ≠ 0`) hold while
the conditional gap at `k = 2` equals `1 / 2 > 16 / 35`. -/
theorem not_psgd_local_diminishing_lr_without_step_cap_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ w
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let hξ_meas : ∀ j, Measurable (ξ j) := fun _ ↦ measurable_const
    let γ : ℝ := 3
    let β : ℝ := 8
    let α : ℕ → ℝ := fun k ↦ β / (γ + (k : ℝ))
    let w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let w := psgdIterates M α w₁ g ξ
    let μ : ℝ := 1
    let KG : ℝ := 1 / 2
    let K : ℝ := 1 / 2
    let μPL : ℝ := 1
    let L : ℝ := 1
    let αQG : ℝ := 1
    let δ : ℕ → ℝ := fun _ ↦ 4 / 81
    M.PosDef ∧ (localMinSet Set.univ F).Nonempty ∧
      HasLocalMPL M Set.univ 1 μPL F ∧ HasLocalMLipschitzGradOn M Set.univ L F ∧
      HasLocalQuadraticGrowth M Set.univ 10 αQG F ∧
      HasLocalMMomentBounds P M Set.univ 1 F g hξ_meas w μ KG K ∧
      HasControlledOneStepOvershoot P M Set.univ 1 10 F α g hξ_meas w 2 δ ∧
      HasCondLocalMMomentBounds P M Set.univ 1 F g hξ_meas w 2 μ KG K ∧
      w₁ ∈ metricBasin M (localMinSet Set.univ F) 1 ∧
      0 < KG ∧ 0 < β / (γ + 1) ∧ β / (γ + 1) ≤ μ / (L * KG) ∧
      2 / (μ * μPL) < β ∧ 1 / (μ * μPL) < β ∧ P (survivalEvent M Set.univ 1 F w 2) ≠ 0 ∧
      ¬ (∫ ω, (F (w 2 ω) - localMinVal Set.univ F) ∂(ProbabilityTheory.cond P
            (survivalEvent M Set.univ 1 F w 2)) ≤
          max ((L * K / 2) * β ^ 2 / (β * (μ * μPL) - 1))
            ((γ + 1) * (F w₁ - localMinVal Set.univ F)) / (γ + (2 : ℝ))) := by
  dsimp only
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun w _ ↦ w
  let P : Measure Unit := Measure.dirac ()
  let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
  let hξ_meas : ∀ j, Measurable (ξ j) := fun _ ↦ measurable_const
  let α : ℕ → ℝ := fun k ↦ (8 : ℝ) / (3 + (k : ℝ))
  let w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let w := psgdIterates M α w₁ g ξ
  have hM : M.PosDef := Matrix.PosDef.one
  have hgrad_at (x : EuclideanSpace ℝ (Fin 1)) : HasGradientAt F x x := by
    have hF_eq : F = fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := funext fun y ↦ by
      dsimp only [F]; rw [real_inner_self_eq_norm_sq]
    rw [hasGradientAt_iff_hasFDerivAt, hF_eq]
    refine (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, toDual_apply_apply, smul_eq_mul,
      real_inner_comm v x]
    ring
  have hF_diff : Differentiable ℝ F := fun x ↦ (hgrad_at x).differentiableAt
  have hF_grad (x : EuclideanSpace ℝ (Fin 1)) : gradient F x = x := (hgrad_at x).gradient
  have hF0 : F 0 = 0 := by simp [F]
  have hmin_set : localMinSet Set.univ F = {0} := by
    ext x; rw [mem_localMinSet_iff]; simp only [Set.mem_univ, true_and, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hle := (hx 0 trivial).trans_eq hF0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by dsimp [F] at hle; linarith)
        (sq_nonneg _)))
    · subst hx; exact fun y _ ↦ hF0.trans_le (mul_nonneg (by norm_num) (sq_nonneg _))
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ localMinSet Set.univ F := by simp [hmin_set]
  have hS : (localMinSet Set.univ F).Nonempty := ⟨0, h0_mem⟩
  have hmin_val : localMinVal Set.univ F = 0 := (localMinVal_eq_apply h0_mem).trans hF0
  have hdist_eq (x : EuclideanSpace ℝ (Fin 1)) :
      weightedSetDist M x (localMinSet Set.univ F) = ‖x‖ := by
    rw [weightedSetDist_def, hmin_set, Set.image_singleton, sub_zero, Matrix.weightedNorm_one,
      csInf_singleton]
  have hbasin_iff (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      x ∈ metricBasin M (localMinSet Set.univ F) ρ ↔ ‖x‖ ≤ ρ := by
    rw [mem_metricBasin_iff, hdist_eq]
  have hPL : HasLocalMPL M Set.univ 1 1 F := hasLocalMPL_iff.mpr
    ⟨zero_lt_one, fun x _ ↦ by
      rw [hmin_val, sub_zero, hF_grad, inv_one, Matrix.weightedNorm_one]; dsimp [F]; linarith⟩
  have hL : HasLocalMLipschitzGradOn M Set.univ 1 F := hasLocalMLipschitzGradOn_iff.mpr
    ⟨isOpen_univ, convex_univ, zero_lt_one, hF_diff.differentiableOn, fun x _ y _ ↦ by
      rw [hF_grad, hF_grad, inv_one, Matrix.weightedNorm_one, one_mul]⟩
  have hQG : HasLocalQuadraticGrowth M Set.univ 10 1 F := hasLocalQuadraticGrowth_iff.mpr
    ⟨zero_lt_one, fun x _ ↦ by rw [hmin_val, sub_zero, hdist_eq]⟩
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases hall : ∀ i ∈ S, () ∈ sets i
    · have h1 : (⋂ i ∈ S, ξ i ⁻¹' sets i) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ Set.mem_biInter fun i hi ↦ hall i hi
      have h2 : ∀ i ∈ S, P (ξ i ⁻¹' sets i) = 1 := fun i hi ↦ by
        rw [Set.eq_univ_of_forall fun _ ↦ hall i hi]; simp [P]
      rw [h1, Finset.prod_congr rfl h2, Finset.prod_const_one]; simp [P]
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      have h1 : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hm ↦ hnot (Set.mem_iInter₂.mp hm i₀ hi₀)
      have h2 : P (ξ i₀ ⁻¹' sets i₀) = 0 := by
        rw [Set.eq_empty_of_forall_notMem fun _ ↦ hnot]; simp [P]
      rw [h1, measure_empty, eq_comm]; exact Finset.prod_eq_zero hi₀ h2
  have hmom : HasLocalMMomentBounds P M Set.univ 1 F g hξ_meas w 1 (1 / 2) (1 / 2) := by
    refine HasLocalMMomentBounds.of_iIndepFun (V := Set.univ) (L := 1) α w₁ hξ_meas hM hS
      zero_le_one (Set.subset_univ _) (Set.subset_univ _) hL hξ_indep zero_lt_one le_rfl
      (by norm_num) (by norm_num) continuous_fst.measurable (fun _ _ x _ ↦ memLp_const x)
      (fun _ _ x _ ↦ ?_) (fun _ _ x hx ↦ ?_)
    · dsimp only [g, ξ]
      rw [integral_const, probReal_univ, one_smul, hF_grad, inv_one, Matrix.weightedNorm_one,
        Matrix.weightedInner_one, real_inner_self_eq_norm_sq, one_mul]
    · have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [(hbasin_iff 1 x).mp hx, norm_nonneg x]
      dsimp only [g, ξ]
      rw [integral_const, probReal_univ, one_smul, hF_grad, inv_one, Matrix.weightedNorm_one]
      linarith
  have hov : HasControlledOneStepOvershoot P M Set.univ 1 10 F α g hξ_meas w 2
      (fun _ ↦ 4 / 81) := by
    refine HasControlledOneStepOvershoot.of_hasLocalMMomentBounds (V := Set.univ) (L := 1)
      zero_le_one (by norm_num) hS (Set.subset_univ _) (Set.subset_univ _) hL hmom
      (fun k hk1 hk2 ↦ ?_) (fun _ _ _ ↦ by norm_num)
    obtain rfl : k = 1 := by omega
    norm_num [α]
  have hw₁_norm : ‖w₁‖ = 1 := by simp [w₁, PiLp.norm_single]
  have hw₁_mem : w₁ ∈ metricBasin M (localMinSet Set.univ F) 1 := by rw [hbasin_iff, hw₁_norm]
  have hw2_eq : w 2 () = -w₁ := by
    change psgdIterates M α w₁ g ξ (1 + 1) () = -w₁
    rw [psgdIterates_succ M α w₁ g ξ le_rfl (), psgdIterates_one, show α 1 = 2 by norm_num [α],
      psgdStep_one]
    dsimp only [g]; module
  have hsurv_univ : survivalEvent M Set.univ 1 F w 2 = Set.univ := by
    ext u; cases u; simp only [Set.mem_univ, iff_true, mem_survivalEvent_iff]
    intro k hk1 hk2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · simpa [w] using hw₁_mem
    · rw [hbasin_iff, hw2_eq, norm_neg, hw₁_norm]
  have hcond : HasCondLocalMMomentBounds P M Set.univ 1 F g hξ_meas w 2 1 (1 / 2) (1 / 2) :=
    hmom.hasCondLocalMMomentBounds_of_ae_mem
      (Eventually.of_forall fun u ↦ hsurv_univ.symm ▸ Set.mem_univ u)
  have hP_surv_ne : P (survivalEvent M Set.univ 1 F w 2) ≠ 0 := by rw [hsurv_univ]; simp [P]
  refine ⟨hM, hS, hPL, hL, hQG, hmom, hov, hcond, hw₁_mem,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hP_surv_ne, ?_⟩
  change ¬ (∫ ω, (F (w 2 ω) - localMinVal Set.univ F) ∂(ProbabilityTheory.cond P
      (survivalEvent M Set.univ 1 F w 2)) ≤
    max ((1 * (1 / 2) / 2) * 8 ^ 2 / (8 * (1 * 1) - 1))
      ((3 + 1) * (F w₁ - localMinVal Set.univ F)) / (3 + 2))
  rw [hsurv_univ, ProbabilityTheory.cond_univ, MeasureTheory.integral_dirac, hw2_eq, hmin_val]
  simp only [F, norm_neg, hw₁_norm]
  norm_num

private lemma nonconvex_quartic_hasGradientAt (w : EuclideanSpace ℝ (Fin 2)) :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - (1 / 12 : ℝ) * (x 0) ^ 4
    let gradF : EuclideanSpace ℝ (Fin 2) :=
      (w 0 - (1 / 3 : ℝ) * (w 0) ^ 3) • EuclideanSpace.single 0 1 +
        (4 * w 1) • EuclideanSpace.single 1 1
    HasGradientAt F gradF w := by
  dsimp only
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) ((2 * w 0) • π₀) w := by
    simpa [π₀, smul_eq_mul, mul_comm] using (π₀.hasFDerivAt (x := w)).pow 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) ((2 * w 1) • π₁) w := by
    simpa [π₁, smul_eq_mul, mul_comm] using (π₁.hasFDerivAt (x := w)).pow 2
  have h4 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 4)
      ((4 * (w 0) ^ 3) • π₀) w := by
    simpa [π₀, smul_eq_mul, mul_comm] using (π₀.hasFDerivAt (x := w)).pow 4
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((h0.const_mul (1 / 2 : ℝ)).add (h1.const_mul (2 : ℝ))).sub
    (h4.const_mul (1 / 12 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, add_apply, smul_apply, toDual_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, π₀, π₁, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  change (1 / 2) * (2 * w 0 * v 0) + 2 * (2 * w 1 * v 1) - (1 / 12) * (4 * (w 0) ^ 3 * v 0) = _
  norm_num; ring

/-- Intended-domain joint witness on `EuclideanSpace ℝ (Fin 2)` with anisotropic preconditioner
`M = diag(1, 4)`, globally nonconvex smooth objective
`F(w) = (1 / 2) w₀² + 2 w₁² - (1 / 12) w₀⁴`, open neighborhoods `U` and convex `V`, positive noise
floor `K > 0` under i.i.d. fair Bernoulli sampling on `ℕ → Bool`, and non-stationary initial
iterate `w₁ ≠ 0` jointly satisfying all hypotheses of `psgd_local_fixed_lr_convergence`,
`psgd_local_fixed_lr_cond_gap_of_pos_stability`, and `psgd_local_diminishing_lr_convergence`. -/
theorem psgd_local_nonconvex_infinitePi_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + 2 * (w 1) ^ 2 - (1 / 12 : ℝ) * (w 0) ^ 4
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | Matrix.weightedNorm M w < 3 / 2}
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {w | Matrix.weightedNorm M w < 5 / 4}
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    let hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ measurable_pi_apply j
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (w₁ : EuclideanSpace ℝ (Fin 2)) (μPL L αQG μ KG K α_bar β γ : ℝ) (δ : ℕ → ℝ),
      let w_fix := psgdIterates M (fun _ ↦ α_bar) w₁ g ξ
      let w_dim := psgdIterates M (fun k ↦ β / (γ + (k : ℝ))) w₁ g ξ
      Nontrivial (Fin 2) ∧ M.PosDef ∧ M ≠ 1 ∧ ¬ ConvexOn ℝ Set.univ F ∧
        IsOpen U ∧ localMinSet U F = {0} ∧ localMinVal U F = 0 ∧
        metricBasin M (localMinSet U F) 1 ⊆ V ∧ V ⊆ U ∧
        (∀ k, P {ω | ξ k ω = true} = 1 / 2 ∧ P {ω | ξ k ω = false} = 1 / 2) ∧
        0 < KG ∧ 0 < K ∧ w₁ ≠ 0 ∧ w₁ ∈ metricBasin M (localMinSet U F) (1 / 2) ∧
        HasLocalMPL M U (1 / 2) μPL F ∧ HasLocalMLipschitzGradOn M V L F ∧
        HasLocalQuadraticGrowth M U 1 αQG F ∧
        HasLocalMMomentBounds P M U (1 / 2) F g hξ_meas w_fix μ KG K ∧
        HasControlledOneStepOvershoot P M U (1 / 2) 1 F (fun _ ↦ α_bar) g hξ_meas w_fix 2 δ ∧
        HasCondLocalMMomentBounds P M U (1 / 2) F g hξ_meas w_fix 2 μ KG K ∧
        0 < α_bar ∧ α_bar ≤ μ / (L * KG) ∧ α_bar < 1 / (μ * μPL) ∧
        0 < 1 - (F w₁ - localMinVal U F +
            (L / 2) * α_bar ^ 2 * K * ((2 - 1 : ℕ) : ℝ)) / ((αQG / 2) * (1 / 2) ^ 2) -
            ∑ k ∈ Finset.Icc 1 (2 - 1), δ k ∧
        HasLocalMMomentBounds P M U (1 / 2) F g hξ_meas w_dim μ KG K ∧
        HasControlledOneStepOvershoot P M U (1 / 2) 1 F
          (fun k ↦ β / (γ + (k : ℝ))) g hξ_meas w_dim 2 δ ∧
        HasCondLocalMMomentBounds P M U (1 / 2) F g hξ_meas w_dim 2 μ KG K ∧
        0 < γ ∧ β / (γ + 1) ≤ μ / (L * KG) ∧ 1 / (μ * μPL) < β ∧
        β / (γ + 1) ≤ 1 / (μ * μPL) ∧ 0 < P.real (survivalEvent M U (1 / 2) F w_fix 2) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + 2 * (w 1) ^ 2 - (1 / 12 : ℝ) * (w 0) ^ 4
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {w | Matrix.weightedNorm M w < 3 / 2}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {w | Matrix.weightedNorm M w < 5 / 4}
  let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ measurable_pi_apply j
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_ne_one : M ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) h; norm_num [M] at h11
  have hMinv : M⁻¹ = Matrix.diagonal ![1, 1 / 4] :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hdiag_lin (d0 d1 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      ((Matrix.diagonal ![d0, d1]).toEuclideanLin x) 0 = d0 * x 0 ∧
        ((Matrix.diagonal ![d0, d1]).toEuclideanLin x) 1 = d1 * x 1 := by
    constructor <;> simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hwn_M_sq (x : EuclideanSpace ℝ (Fin 2)) :
      Matrix.weightedNorm M x ^ 2 = (x 0) ^ 2 + 4 * (x 1) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef, PiLp.inner_apply, Fin.sum_univ_two,
      (hdiag_lin 1 4 x).1, (hdiag_lin 1 4 x).2]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hwn_Minv_sq (x : EuclideanSpace ℝ (Fin 2)) :
      Matrix.weightedNorm M⁻¹ x ^ 2 = (x 0) ^ 2 + (1 / 4) * (x 1) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef, hMinv, PiLp.inner_apply,
      Fin.sum_univ_two, (hdiag_lin 1 (1 / 4) x).1, (hdiag_lin 1 (1 / 4) x).2]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hcont_wn : Continuous (Matrix.weightedNorm M) := by
    have hfn : Matrix.weightedNorm M = fun u ↦
        Real.sqrt ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ :=
      funext fun u ↦ by rw [Matrix.weightedNorm_def, Matrix.toEuclideanCLM_apply]
    exact hfn ▸ Real.continuous_sqrt.comp
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous)
  have hU_open : IsOpen U := isOpen_lt hcont_wn continuous_const
  have hV_open : IsOpen V := isOpen_lt hcont_wn continuous_const
  have hV_cvx : Convex ℝ V := fun x hx y hy a b ha hb hab ↦ by
    change Matrix.weightedNorm M (a • x + b • y) < 5 / 4
    have hx' : Matrix.weightedNorm M x < 5 / 4 := hx
    have hy' : Matrix.weightedNorm M y < 5 / 4 := hy
    calc Matrix.weightedNorm M (a • x + b • y)
        ≤ Matrix.weightedNorm M (a • x) + Matrix.weightedNorm M (b • y) :=
          Matrix.weightedNorm_add_le_of_posSemidef hM.posSemidef _ _
      _ = a * Matrix.weightedNorm M x + b * Matrix.weightedNorm M y := by
          rw [Matrix.weightedNorm_smul, Matrix.weightedNorm_smul, abs_of_nonneg ha,
            abs_of_nonneg hb]
      _ < 5 / 4 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · obtain rfl : b = 1 := by linarith
            linarith
          · linarith [mul_lt_mul_of_pos_left hx' ha_pos, mul_le_mul_of_nonneg_left hy'.le hb]
  have hVU : V ⊆ U := fun _ (hx : Matrix.weightedNorm M _ < 5 / 4) ↦ lt_trans hx (by norm_num)
  have hnot_cvx : ¬ ConvexOn ℝ Set.univ F := fun hcvx ↦ by
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
    have hmid := hcvx.2 (Set.mem_univ p) (Set.mem_univ q)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [F, p, q, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul] at hmid
    norm_num at hmid
  have hF_diff : Differentiable ℝ F := fun x ↦ (nonconvex_quartic_hasGradientAt x).differentiableAt
  have hF_grad (x : EuclideanSpace ℝ (Fin 2)) := (nonconvex_quartic_hasGradientAt x).gradient
  have hgrad0 (x : EuclideanSpace ℝ (Fin 2)) : (gradient F x) 0 = x 0 - (1 / 3) * (x 0) ^ 3 := by
    rw [hF_grad]; simp
  have hgrad1 (x : EuclideanSpace ℝ (Fin 2)) : (gradient F x) 1 = 4 * x 1 := by rw [hF_grad]; simp
  have hF0 : F 0 = 0 := by simp [F]
  have h0_mem_U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
    change Matrix.weightedNorm M 0 < 3 / 2; rw [Matrix.weightedNorm_zero]; norm_num
  have hF_coer_U {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
      (5 / 16 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 ≤ F x := by
    have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg M x)
      (show Matrix.weightedNorm M x ≤ 3 / 2 from le_of_lt hx) 2
    rw [hwn_M_sq] at hsq
    have hx0_sq : (x 0) ^ 2 ≤ 9 / 4 := by nlinarith [sq_nonneg (x 1)]
    have hpow4 : (x 0) ^ 4 = (x 0) ^ 2 * (x 0) ^ 2 := by ring
    dsimp only [F]; nlinarith [sq_nonneg (x 0)]
  have hmin_set : localMinSet U F = {0} := by
    ext x; rw [mem_localMinSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxU, hx_le⟩ ↦ ?_, fun hx0 ↦ ?_⟩
    · have hle0 : F x ≤ 0 := (hx_le 0 h0_mem_U).trans_eq hF0
      have hcoer := hF_coer_U hxU
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i; fin_cases i
      · exact hx0
      · exact hx1
    · subst hx0; exact ⟨h0_mem_U, fun y hy ↦ hF0.trans_le
        ((by positivity : (0 : ℝ) ≤ (5 / 16) * (y 0) ^ 2 + 2 * (y 1) ^ 2).trans (hF_coer_U hy))⟩
  have h0_mem_S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ localMinSet U F := by simp [hmin_set]
  have hS : (localMinSet U F).Nonempty := ⟨0, h0_mem_S⟩
  have hmin_val : localMinVal U F = 0 := (localMinVal_eq_apply h0_mem_S).trans hF0
  have hdist_eq (x : EuclideanSpace ℝ (Fin 2)) :
      weightedSetDist M x (localMinSet U F) = Matrix.weightedNorm M x := by
    rw [weightedSetDist_def, hmin_set, Set.image_singleton, sub_zero, csInf_singleton]
  have hbasin_iff (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ metricBasin M (localMinSet U F) ρ ↔ Matrix.weightedNorm M x ≤ ρ := by
    rw [mem_metricBasin_iff, hdist_eq]
  have hsub_V : metricBasin M (localMinSet U F) 1 ⊆ V := fun x hx ↦
    lt_of_le_of_lt ((hbasin_iff 1 x).mp hx) (by norm_num)
  have hPL : HasLocalMPL M U (1 / 2) (1 / 2) F := hasLocalMPL_iff.mpr
    ⟨by norm_num, fun x hx ↦ by
      have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg M x) ((hbasin_iff _ x).mp hx) 2
      rw [hwn_M_sq] at hsq
      have hx0_sq : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1)]
      rw [hmin_val, sub_zero, hwn_Minv_sq, hgrad0, hgrad1]; dsimp only [F]
      have h_alg : (x 0 - (1 / 3) * (x 0) ^ 3) ^ 2 =
          (1 - (1 / 3) * (x 0) ^ 2) ^ 2 * (x 0) ^ 2 := by ring
      have h_fac : 1 / 2 ≤ (1 - (1 / 3) * (x 0) ^ 2) ^ 2 := by nlinarith
      rw [h_alg]; have : (x 0) ^ 4 = (x 0) ^ 2 * (x 0) ^ 2 := by ring
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hL : HasLocalMLipschitzGradOn M V 1 F := hasLocalMLipschitzGradOn_iff.mpr
    ⟨hV_open, hV_cvx, zero_lt_one, hF_diff.differentiableOn, fun x hx y hy ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
      rw [hwn_Minv_sq, hwn_M_sq]
      have hx_sq : (x 0) ^ 2 ≤ 25 / 16 := by
        have h1 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg M x) (le_of_lt hx) 2
        rw [hwn_M_sq] at h1; nlinarith [sq_nonneg (x 1)]
      have hy_sq : (y 0) ^ 2 ≤ 25 / 16 := by
        have h1 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg M y) (le_of_lt hy) 2
        rw [hwn_M_sq] at h1; nlinarith [sq_nonneg (y 1)]
      have hd0 : (gradient F x - gradient F y) 0 =
          (x 0 - y 0) * (1 - (1 / 3) * ((x 0) ^ 2 + x 0 * y 0 + (y 0) ^ 2)) := by
        simp only [PiLp.sub_apply, hgrad0]; ring
      have hd1 : (gradient F x - gradient F y) 1 = 4 * (x 1 - y 1) := by
        simp only [PiLp.sub_apply, hgrad1]; ring
      rw [hd0, hd1]; change _ ≤ (x 0 - y 0) ^ 2 + 4 * (x 1 - y 1) ^ 2
      let q := (x 0) ^ 2 + x 0 * y 0 + (y 0) ^ 2
      have hq_nn : 0 ≤ q := by nlinarith [sq_nonneg (x 0 + y 0 / 2), sq_nonneg (y 0)]
      have hq_ub : q ≤ 75 / 16 := by nlinarith [sq_nonneg (x 0 - y 0)]
      have hc_sq : (1 - (1 / 3) * q) ^ 2 ≤ 1 := by nlinarith
      have hmul_sq : ((x 0 - y 0) * (1 - (1 / 3) * q)) ^ 2 ≤ (x 0 - y 0) ^ 2 :=
        ((by ring : ((x 0 - y 0) * (1 - (1 / 3) * q)) ^ 2 =
          (1 - (1 / 3) * q) ^ 2 * (x 0 - y 0) ^ 2).trans_le
          (mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _))).trans_eq (one_mul _)
      nlinarith⟩
  have hQG : HasLocalQuadraticGrowth M U 1 (1 / 2) F := hasLocalQuadraticGrowth_iff.mpr
    ⟨by norm_num, fun x hx ↦ by
      rw [hmin_val, sub_zero, hdist_eq, hwn_M_sq]
      nlinarith [hF_coer_U (hVU (hsub_V hx)), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let μ_b : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμb_prob : IsProbabilityMeasure μ_b := ⟨by simp [μ_b, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ_b)
  have hξ_indep : iIndepFun ξ P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ_b)
  have hμb_true : μ_b {true} = 1 / 2 := by simp [μ_b]
  have hμb_false : μ_b {false} = 1 / 2 := by simp [μ_b]
  have hP_eval (k : ℕ) : P.map (ξ k) = μ_b := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ_b) k
  have hP_half (k : ℕ) : P {ω | ξ k ω = true} = 1 / 2 ∧ P {ω | ξ k ω = false} = 1 / 2 := by
    rw [show {ω : ℕ → Bool | ξ k ω = true} = (ξ k) ⁻¹' {true} from rfl,
      show {ω : ℕ → Bool | ξ k ω = false} = (ξ k) ⁻¹' {false} from rfl,
      ← Measure.map_apply (hξ_meas k) (MeasurableSet.singleton true),
      ← Measure.map_apply (hξ_meas k) (MeasurableSet.singleton false), hP_eval k]
    exact ⟨hμb_true, hμb_false⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 64 : ℝ)
  let g : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun x b ↦ gradient F x + (if b then e₀ else -e₀)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hgrad_cont : Continuous (gradient F) := by
      rw [funext hF_grad]
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
        (EuclideanSpace.proj 0).continuous
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        (EuclideanSpace.proj 1).continuous
      exact ((hc0.sub ((hc0.pow 3).const_mul (1 / 3))).smul continuous_const).add
        ((hc1.const_mul 4).smul continuous_const)
    exact (continuous_add.comp ((hgrad_cont.comp continuous_fst).prodMk
      ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then e₀ else -e₀)).comp
        continuous_snd))).measurable
  have hg_memLp (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
      MemLp (fun ω' ↦ g x (ξ k ω')) 2 P := by
    refine MemLp.of_bound (hg_meas.comp (measurable_const.prodMk (hξ_meas k))).aestronglyMeasurable
      (‖gradient F x‖ + ‖e₀‖) (Eventually.of_forall fun ω' ↦ ?_)
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    cases ξ k ω' <;> simp
  have hg_mean (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ ω', g x (ξ k ω') ∂P = gradient F x := by
    rw [(integral_map (hξ_meas k).aemeasurable
      continuous_of_discreteTopology.aestronglyMeasurable).symm, hP_eval k,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, hμb_true, hμb_false, g, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    module
  have hg_sq (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ ω', Matrix.weightedNorm M⁻¹ (g x (ξ k ω')) ^ 2 ∂P =
        Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 + 1 / 4096 := by
    rw [(integral_map (f := fun b ↦ Matrix.weightedNorm M⁻¹ (g x b) ^ 2) (hξ_meas k).aemeasurable
      continuous_of_discreteTopology.aestronglyMeasurable).symm, hP_eval k,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, hμb_true, hμb_false, g, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      hwn_Minv_sq, PiLp.add_apply, PiLp.neg_apply, show e₀ 0 = 1 / 64 by simp [e₀],
      show e₀ 1 = 0 by simp [e₀]]
    norm_num; ring
  let w₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 16 : ℝ)
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [w₁] at h0
  have hw₁_mem : w₁ ∈ metricBasin M (localMinSet U F) (1 / 2) := by
    rw [hbasin_iff]
    refine (sq_le_sq₀ (Matrix.weightedNorm_nonneg M w₁) (by norm_num)).mp ?_
    rw [hwn_M_sq]; simp [w₁]; norm_num
  let α_bar : ℝ := 3 / 4
  let β : ℝ := 3
  let γ : ℝ := 3
  let δ : ℕ → ℝ := fun _ ↦ 1 / 64
  have hNr_V : metricBasin M (localMinSet U F) (1 / 2) ⊆ V :=
    (metricBasin_mono M (localMinSet U F) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans hsub_V
  have hmom_any (α_seq : ℕ → ℝ) :
      HasLocalMMomentBounds P M U (1 / 2) F g hξ_meas (psgdIterates M α_seq w₁ g ξ)
        1 1 (1 / 4096) :=
    HasLocalMMomentBounds.of_iIndepFun α_seq w₁ hξ_meas hM hS (by norm_num) hNr_V hVU hL
      hξ_indep zero_lt_one le_rfl zero_le_one (by norm_num) hg_meas
      (fun k _ x _ ↦ hg_memLp k x)
      (fun k _ x _ ↦ by
        rw [hg_mean k x, Matrix.weightedInner_def,
          Matrix.weightedNorm_sq_of_posSemidef hM.inv.posSemidef, one_mul])
      (fun k _ x _ ↦ by rw [hg_sq k x, one_mul])
  have hgrad_w₁_sq : Matrix.weightedNorm M⁻¹ (gradient F w₁) ^ 2 ≤ 1 / 256 := by
    rw [hwn_Minv_sq, hgrad0, hgrad1]; simp [w₁]; norm_num
  have hov_any (α_seq : ℕ → ℝ) (hα1 : α_seq 1 = 3 / 4) :
      HasControlledOneStepOvershoot P M U (1 / 2) 1 F α_seq g hξ_meas
        (psgdIterates M α_seq w₁ g ξ) 2 δ := by
    rw [hasControlledOneStepOvershoot_iff]
    refine ⟨fun _ _ _ ↦ ⟨by norm_num [δ], by norm_num [δ]⟩, fun k hk1 hk2 ↦ ?_⟩
    obtain rfl : k = 1 := by omega
    rcases hasLocalMMomentBounds_iff.mp (hmom_any α_seq) with ⟨_, _, _, _, _, hint, hbd⟩
    refine ⟨(hint 1 le_rfl).2, ?_⟩
    filter_upwards [hbd 1 le_rfl] with ω hω
    have hw1_eq : psgdIterates M α_seq w₁ g ξ 1 ω = w₁ := psgdIterates_one _ _ _ _ _ _
    have hmem1 : ω ∈ {ω' | psgdIterates M α_seq w₁ g ξ 1 ω' ∈
        metricBasin M (localMinSet U F) (1 / 2)} := by simpa [hw1_eq] using hw₁_mem
    rw [Set.indicator_of_mem hmem1, Pi.one_apply, one_mul, hα1]
    have hce_le := (hω (by simpa [hw1_eq] using hw₁_mem)).2
    rw [hw1_eq] at hce_le
    have hce_num : P[{ω' | psgdIterates M α_seq w₁ g ξ 1 ω' ∈
        metricBasin M (localMinSet U F) (1 / 2)}.indicator
          (fun ω' ↦ Matrix.weightedNorm M⁻¹
            (g (psgdIterates M α_seq w₁ g ξ 1 ω') (ξ 1 ω')) ^ 2) |
          (sampleFiltration ξ hξ_meas) 1] ω ≤ 17 / 4096 :=
      hce_le.trans (by linarith [hgrad_w₁_sq])
    exact (mul_le_mul_of_nonneg_left hce_num (by norm_num)).trans (by norm_num [δ])
  have hsurv_univ_any (α_seq : ℕ → ℝ) (hα1 : α_seq 1 = 3 / 4) :
      survivalEvent M U (1 / 2) F (psgdIterates M α_seq w₁ g ξ) 2 = Set.univ := by
    ext ω; simp only [Set.mem_univ, iff_true, mem_survivalEvent_iff]
    intro k hk1 hk2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · simpa using hw₁_mem
    · rw [psgdIterates_succ M α_seq w₁ g ξ le_rfl ω, psgdIterates_one, hα1, hbasin_iff]
      refine (sq_le_sq₀ (Matrix.weightedNorm_nonneg M _) (by norm_num)).mp ?_
      rw [hwn_M_sq, psgdStep_def, hMinv]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        (hdiag_lin 1 (1 / 4) (g w₁ (ξ 1 ω))).1, (hdiag_lin 1 (1 / 4) (g w₁ (ξ 1 ω))).2]
      cases ξ 1 ω <;> simp [g, hgrad0, hgrad1, w₁, e₀] <;> norm_num
  have hsurv_fix := hsurv_univ_any (fun _ ↦ α_bar) rfl
  have hsurv_dim := hsurv_univ_any (fun k ↦ β / (γ + (k : ℝ))) (by norm_num [β, γ])
  refine ⟨P, inferInstance, g, w₁, 1 / 2, 1, 1 / 2, 1, 1, 1 / 4096, α_bar, β, γ, δ,
    inferInstance, hM, hM_ne_one, hnot_cvx, hU_open, hmin_set, hmin_val, hsub_V, hVU,
    hP_half, by norm_num, by norm_num, hw₁_ne, hw₁_mem, hPL, hL, hQG,
    hmom_any (fun _ ↦ α_bar), hov_any (fun _ ↦ α_bar) rfl,
    (hmom_any (fun _ ↦ α_bar)).hasCondLocalMMomentBounds_of_ae_mem (T := 2)
      (Eventually.of_forall fun ω ↦ hsurv_fix.symm ▸ Set.mem_univ ω),
    by norm_num [α_bar], by norm_num [α_bar], by norm_num [α_bar], ?_,
    hmom_any (fun k ↦ β / (γ + (k : ℝ))),
    hov_any (fun k ↦ β / (γ + (k : ℝ))) (by norm_num [β, γ]),
    (hmom_any (fun k ↦ β / (γ + (k : ℝ)))).hasCondLocalMMomentBounds_of_ae_mem (T := 2)
      (Eventually.of_forall fun ω ↦ hsurv_dim.symm ▸ Set.mem_univ ω),
    by norm_num [γ], by norm_num [β, γ], by norm_num [β], by norm_num [β, γ], ?_⟩
  · dsimp only [F, α_bar, δ]; rw [hmin_val]; simp [w₁]; norm_num
  · rw [hsurv_fix, probReal_univ]; exact zero_lt_one

end CounterexampleAndWitness

end Papers.arxiv_2511_19716
