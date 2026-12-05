module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Gomez, Cesar Guayasamin,
   "Heteroclinic Connection in a Nicholson's delayed model with Harvesting term",
   arXiv:2505.11657, https://arxiv.org/abs/2505.11657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_11657.MonotoneIteration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nicholson Delay Functional, Characteristic Roots, and Upper/Lower Solutions

This module formalizes Section 3.1 and the first part of Section 3.2 of Adrian Gomez and
Cesar Guayasamin, *Heteroclinic Connection in a Nicholson's delayed model with Harvesting term*
(`arXiv:2505.11657`), instantiating the monotone iteration framework of
`Papers/arxiv_2505_11657/MonotoneIteration.lean` for the two-delay Nicholson equation with linear
harvesting under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_11657.nicholsonEquilibrium`,
  `Papers.arxiv_2505_11657.nicholsonFunctional`: positive equilibrium
  $\kappa = \ln(\rho / (\delta + H))$, delay functional
  $f(\phi) = -\delta \phi(0) - H \phi(-\sigma) + \rho \phi(-r) e^{-\phi(-r)}$, continuity,
  equilibrium classification, and `(H1)` verification
  `hasNoIntermediateEquilibrium_nicholsonFunctional`.
* `Papers.arxiv_2505_11657.isExpQuasiMonotone_nicholsonFunctional_of_le`,
  `Papers.arxiv_2505_11657.exists_sigma_isExpQuasiMonotone_nicholsonFunctional`: exponential
  quasi-monotonicity criterion `(H2)` for small harvesting delay $\sigma$.
* `Papers.arxiv_2505_11657.charZero`, `Papers.arxiv_2505_11657.exists_pos_root_charZero`,
  `Papers.arxiv_2505_11657.existsUnique_pos_root_charZero_of_le_sigma0`,
  `Papers.arxiv_2505_11657.existsUnique_pos_sigma0`: zero-equilibrium characteristic function
  $\chi_0$, existence (and uniqueness for $\sigma \le \sigma_0$) of its positive root $\lambda$,
  and existence/uniqueness of the threshold delay $\sigma_0$.
* `Papers.arxiv_2505_11657.mu0_sub_delta_sub_exp_nonneg`,
  `Papers.arxiv_2505_11657.exists_nhds_mu0_nonneg_of_lt_sigma0`,
  `Papers.arxiv_2505_11657.mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0`,
  `Papers.arxiv_2505_11657.not_exists_nhds_mu0_nonneg_at_sigma0`: pointwise and neighborhood
  parameter inequalities for $\mu_0 = 1/\sigma + \delta$, together with the endpoint disproof at
  $\sigma = \sigma_0$.
* `Papers.arxiv_2505_11657.nicholsonUpperSol`,
  `Papers.arxiv_2505_11657.isUpperSolution_nicholsonUpperSol`,
  `Papers.arxiv_2505_11657.isUpperSolution_nicholsonUpperSol_mu0`: everywhere-differentiable
  upper solution $\bar{\varphi}$ and upper-solution verification.
* `Papers.arxiv_2505_11657.nicholsonLowerSol`,
  `Papers.arxiv_2505_11657.isLowerSolution_nicholsonLowerSol`: piecewise lower solution
  $\underline{\varphi}$ and lower-solution verification.

## Source correspondence

* Positive equilibrium and functional `\label{fun}` (lines 144, 555–566):
  `nicholsonEquilibrium`, `nicholsonFunctional`, `hasNoIntermediateEquilibrium_nicholsonFunctional`.
* Section 3.1, Lemma 3.1 `\label{lemaH2}` (lines 568–609):
  `isExpQuasiMonotone_nicholsonFunctional_of_le`,
  `exists_sigma_isExpQuasiMonotone_nicholsonFunctional`.
* Section 3.2, Lemma 3.2 `\label{lema_realroot}` (lines 614–635):
  `charZero`, `exists_pos_root_charZero`, `strictAntiOn_charZero_of_le_sigma0`,
  `existsUnique_pos_root_charZero_of_le_sigma0`.
* Section 3.2, Lemma 3.3 `\label{lema_cond1}` (lines 637–675):
  `existsUnique_pos_sigma0`, `mu0_sub_delta_sub_exp_nonneg`,
  `exists_nhds_mu0_nonneg_of_lt_sigma0`, `mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0`,
  `not_exists_nhds_mu0_nonneg_at_sigma0`.
* Section 3.2, Lemma 3.4 `\label{supersol}` (lines 678–762):
  `nicholsonUpperSol`, `isUpperSolution_nicholsonUpperSol`,
  `isUpperSolution_nicholsonUpperSol_mu0`.
* Section 3.2, Lemma 3.5 `\label{lema_subsol}` (lines 778–866):
  `nicholsonLowerSol`, `isLowerSolution_nicholsonLowerSol`.

## Formalization Notes

* Section 3.2, Lemma 3.3 `\label{lema_cond1}` (lines 637–675 of `arXiv:2505.11657v1`):
  The paper states that for every $\sigma \in (0, \sigma_0]$ there exists $\epsilon > 0$ such that
  $\mu - \delta - H e^{\sigma \mu} \ge 0$ for all $\mu \in [\mu_0 - \epsilon, \mu_0 + \epsilon]$,
  where $\mu_0 = 1/\sigma + \delta$ and $1 = \sigma_0 H e^{1 + \sigma_0 \delta}$. At the right
  endpoint $\sigma = \sigma_0$, the function $g(\mu) = \mu - \delta - H e^{\sigma_0 \mu}$ is
  strictly concave with $g(\mu_0) = 0$ and $g'(\mu_0) = 0$, so $g(\mu) < 0$ for every
  $\mu \neq \mu_0$ (`mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0`), and no $\epsilon > 0$
  neighborhood exists (`not_exists_nhds_mu0_nonneg_at_sigma0`). The neighborhood conclusion holds
  on the open interval $\sigma \in (0, \sigma_0)$ (`exists_nhds_mu0_nonneg_of_lt_sigma0`), while
  the pointwise inequality at $\mu_0 = 1/\sigma + \delta$ holds on the full half-open interval
  $\sigma \in (0, \sigma_0]$ (`mu0_sub_delta_sub_exp_nonneg`), which suffices for Lemma 3.4
  `\label{supersol}` (`isUpperSolution_nicholsonUpperSol_mu0`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_11657

/-! ### Nicholson Positive Equilibrium and Delay Functional -/

/-- The positive equilibrium $\kappa = \ln(\rho / (\delta + H))$ of the delayed Nicholson model
with linear harvesting. -/
def nicholsonEquilibrium (δ H ρ : ℝ) : ℝ := Real.log (ρ / (δ + H))

theorem nicholsonEquilibrium_def (δ H ρ : ℝ) :
    nicholsonEquilibrium δ H ρ = Real.log (ρ / (δ + H)) := by rfl

/-- Positivity of $\kappa = \ln(\rho / (\delta + H))$ when $\rho / (\delta + H) > 1$. -/
theorem nicholsonEquilibrium_pos {δ H ρ : ℝ} (hρ : 1 < ρ / (δ + H)) :
    0 < nicholsonEquilibrium δ H ρ :=
  Real.log_pos hρ

/-- Upper bound $\kappa \le 1$ when $0 < \rho / (\delta + H) \le e$. -/
theorem nicholsonEquilibrium_le_one {δ H ρ : ℝ} (hρ_pos : 0 < ρ / (δ + H))
    (hρ_le : ρ / (δ + H) ≤ Real.exp 1) : nicholsonEquilibrium δ H ρ ≤ 1 := by
  rw [nicholsonEquilibrium_def, ← Real.log_exp 1]
  exact Real.log_le_log hρ_pos hρ_le

/-- Exponential identity $e^{\kappa} = \rho / (\delta + H)$ for positive $\delta + H$ and $\rho$. -/
theorem exp_nicholsonEquilibrium {δ H ρ : ℝ} (hδH : 0 < δ + H) (hρ : 0 < ρ) :
    Real.exp (nicholsonEquilibrium δ H ρ) = ρ / (δ + H) :=
  Real.exp_log (div_pos hρ hδH)

/-- Equilibrium balance $\rho e^{-\kappa} = \delta + H$ for positive $\delta + H$ and $\rho$. -/
theorem rho_mul_exp_neg_nicholsonEquilibrium {δ H ρ : ℝ} (hδH : 0 < δ + H) (hρ : 0 < ρ) :
    ρ * Real.exp (-nicholsonEquilibrium δ H ρ) = δ + H := by
  rw [Real.exp_neg, exp_nicholsonEquilibrium hδH hρ, inv_div]
  field_simp [hρ.ne']

/-- The function $y \mapsto y e^{-y}$ is non-decreasing on $[0, 1]$. -/
theorem monotoneOn_mul_exp_neg_Icc :
    MonotoneOn (fun y : ℝ ↦ y * Real.exp (-y)) (Set.Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y : ℝ ↦ (1 - y) * Real.exp (-y))
    (convex_Icc 0 1)
    ((continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn) ?_ ?_
  · intro y _
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x))
        (1 * Real.exp (-y) + y * (Real.exp (-y) * (-1))) y :=
      (hasDerivAt_id y).mul ((hasDerivAt_neg y).exp)
    exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact mul_nonneg (sub_nonneg.2 hy.2.le) (Real.exp_pos _).le

/-- The Nicholson delay functional
$f(\phi) = -\delta \phi(0) - H \phi(-\sigma) + \rho \phi(-r) e^{-\phi(-r)}$ on
$C([-r, 0], \mathbb{R})$ for $0 \le \sigma \le r$. -/
def nicholsonFunctional (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r)
    (φ : C(Set.Icc (-r) 0, ℝ)) : ℝ :=
  -δ * φ ⟨0, ⟨by linarith, le_rfl⟩⟩ - H * φ ⟨-σ, ⟨by linarith, by linarith⟩⟩ +
    ρ * φ ⟨-r, ⟨le_rfl, by linarith⟩⟩ * Real.exp (-φ ⟨-r, ⟨le_rfl, by linarith⟩⟩)

theorem nicholsonFunctional_def (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r)
    (φ : C(Set.Icc (-r) 0, ℝ)) :
    nicholsonFunctional δ H ρ σ r hσ₀ hσr φ =
      -δ * φ ⟨0, ⟨by linarith, le_rfl⟩⟩ - H * φ ⟨-σ, ⟨by linarith, by linarith⟩⟩ +
        ρ * φ ⟨-r, ⟨le_rfl, by linarith⟩⟩ * Real.exp (-φ ⟨-r, ⟨le_rfl, by linarith⟩⟩) := by
  rfl

@[simp, grind =]
theorem nicholsonFunctional_apply (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r)
    (φ : C(Set.Icc (-r) 0, ℝ)) :
    nicholsonFunctional δ H ρ σ r hσ₀ hσr φ =
      -δ * φ ⟨0, ⟨by linarith, le_rfl⟩⟩ - H * φ ⟨-σ, ⟨by linarith, by linarith⟩⟩ +
        ρ * φ ⟨-r, ⟨le_rfl, by linarith⟩⟩ * Real.exp (-φ ⟨-r, ⟨le_rfl, by linarith⟩⟩) := by
  rfl

/-- Continuity of the Nicholson delay functional on $C([-r, 0], \mathbb{R})$. -/
theorem continuous_nicholsonFunctional (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) :
    Continuous (nicholsonFunctional δ H ρ σ r hσ₀ hσr) := by
  unfold nicholsonFunctional
  have h0 : Continuous fun φ : C(Set.Icc (-r) 0, ℝ) ↦ φ ⟨0, ⟨by linarith, le_rfl⟩⟩ :=
    continuous_eval_const _
  have hσ : Continuous fun φ : C(Set.Icc (-r) 0, ℝ) ↦ φ ⟨-σ, ⟨by linarith, by linarith⟩⟩ :=
    continuous_eval_const _
  have hr : Continuous fun φ : C(Set.Icc (-r) 0, ℝ) ↦ φ ⟨-r, ⟨le_rfl, by linarith⟩⟩ :=
    continuous_eval_const _
  exact ((continuous_const.mul h0).sub (continuous_const.mul hσ)).add
    ((continuous_const.mul hr).mul (Real.continuous_exp.comp hr.neg))

/-- Evaluation of `nicholsonFunctional` along a history segment `historySegment r u t`. -/
theorem nicholsonFunctional_historySegment_apply (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r)
    (u : C(ℝ, ℝ)) (t : ℝ) :
    nicholsonFunctional δ H ρ σ r hσ₀ hσr (historySegment r u t) =
      -δ * u t - H * u (t - σ) + ρ * u (t - r) * Real.exp (-u (t - r)) := by
  simp only [nicholsonFunctional_apply, historySegment_apply, zero_add, neg_add_eq_sub]

/-- Equilibria of `nicholsonFunctional`: a constant history $\widehat{u}$ is a zero of the
Nicholson functional if and only if $u = 0$ or $u = \ln(\rho / (\delta + H))$. -/
theorem nicholsonFunctional_constSegment_eq_zero_iff {δ H ρ σ r : ℝ} (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r)
    (hδH : 0 < δ + H) (hρ : 1 < ρ / (δ + H)) (u : ℝ) :
    nicholsonFunctional δ H ρ σ r hσ₀ hσr (constSegment r u) = 0 ↔
      u = 0 ∨ u = nicholsonEquilibrium δ H ρ := by
  have hρ_pos : 0 < ρ := by
    have := (one_lt_div hδH).1 hρ
    linarith
  have hfac : nicholsonFunctional δ H ρ σ r hσ₀ hσr (constSegment r u) =
      u * (ρ * Real.exp (-u) - (δ + H)) := by
    simp only [nicholsonFunctional_apply, constSegment_apply]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      have hexp : Real.exp (-u) = (δ + H) / ρ := by
        rw [eq_div_iff hρ_pos.ne', mul_comm]; exact h
      have hlog : -u = Real.log ((δ + H) / ρ) := by
        rw [← Real.log_exp (-u), hexp]
      rw [nicholsonEquilibrium_def, ← inv_div, Real.log_inv]
      linarith
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      exact rho_mul_exp_neg_nicholsonEquilibrium hδH hρ_pos

/-- Equilibrium non-degeneracy `(H1)` for `nicholsonFunctional` at `nicholsonEquilibrium δ H ρ`. -/
theorem hasNoIntermediateEquilibrium_nicholsonFunctional {δ H ρ σ r : ℝ} (hσ₀ : 0 ≤ σ)
    (hσr : σ ≤ r) (hδH : 0 < δ + H) (hρ : 1 < ρ / (δ + H)) :
    HasNoIntermediateEquilibrium r (nicholsonFunctional δ H ρ σ r hσ₀ hσr)
      (nicholsonEquilibrium δ H ρ) := by
  rw [hasNoIntermediateEquilibrium_iff]
  refine ⟨nicholsonEquilibrium_pos hρ, ?_, ?_, ?_⟩
  · exact (nicholsonFunctional_constSegment_eq_zero_iff hσ₀ hσr hδH hρ 0).2 (Or.inl rfl)
  · exact (nicholsonFunctional_constSegment_eq_zero_iff hσ₀ hσr hδH hρ _).2 (Or.inr rfl)
  · intro u hu hzero
    rcases (nicholsonFunctional_constSegment_eq_zero_iff hσ₀ hσr hδH hρ u).1 hzero with rfl | rfl
    · exact hu.1.ne' rfl
    · exact hu.2.ne rfl

/-! ### Section 3.1 — Exponential Quasi-Monotonicity (H2) -/

/-- Quantitative exponential quasi-monotonicity criterion: if
$0 \le \beta - \delta - H e^{\beta \sigma}$ and $1 < \rho / (\delta + H) \le e$, then
`nicholsonFunctional` satisfies `IsExpQuasiMonotone` with exponent $\beta$. -/
theorem isExpQuasiMonotone_nicholsonFunctional_of_le {δ H ρ σ r β : ℝ} (hH : 0 ≤ H)
    (hδH : 0 < δ + H) (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1)
    (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) (hβ₀ : 0 ≤ β)
    (hβ : 0 ≤ β - δ - H * Real.exp (β * σ)) :
    IsExpQuasiMonotone r (hσ₀.trans hσr) (nicholsonFunctional δ H ρ σ r hσ₀ hσr)
      (nicholsonEquilibrium δ H ρ) β := by
  rw [isExpQuasiMonotone_iff]
  refine ⟨hβ₀, fun φ ψ hbounds hmono ↦ ?_⟩
  have hρ_pos : 0 < ρ := by
    have := (one_lt_div hδH).1 hρ_gt
    linarith
  have hκ_le : nicholsonEquilibrium δ H ρ ≤ 1 :=
    nicholsonEquilibrium_le_one (zero_lt_one.trans hρ_gt) hρ_le
  let p0 : Set.Icc (-r) 0 := ⟨0, ⟨neg_nonpos.2 (hσ₀.trans hσr), le_rfl⟩⟩
  let pσ : Set.Icc (-r) 0 := ⟨-σ, ⟨by linarith, by linarith⟩⟩
  let pr : Set.Icc (-r) 0 := ⟨-r, ⟨le_rfl, neg_nonpos.2 (hσ₀.trans hσr)⟩⟩
  have h0_diff : 0 ≤ φ p0 - ψ p0 := sub_nonneg.2 (hbounds p0).2.1
  have hineq_exp : Real.exp (β * (-σ)) * (φ pσ - ψ pσ) ≤
      Real.exp (β * 0) * (φ p0 - ψ p0) :=
    hmono (show pσ ≤ p0 by change (-σ : ℝ) ≤ 0; linarith)
  have hσ_diff : φ pσ - ψ pσ ≤ Real.exp (β * σ) * (φ p0 - ψ p0) := by
    rw [mul_zero, Real.exp_zero, one_mul, mul_neg, Real.exp_neg] at hineq_exp
    have := mul_le_mul_of_nonneg_left hineq_exp (Real.exp_pos (β * σ)).le
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos (β * σ)).ne', one_mul] at this
    exact this
  have hψr_mem : ψ pr ∈ Set.Icc 0 1 :=
    ⟨(hbounds pr).1, (hbounds pr).2.1.trans ((hbounds pr).2.2.trans hκ_le)⟩
  have hφr_mem : φ pr ∈ Set.Icc 0 1 :=
    ⟨(hbounds pr).1.trans (hbounds pr).2.1, (hbounds pr).2.2.trans hκ_le⟩
  have hmono_r : ψ pr * Real.exp (-ψ pr) ≤ φ pr * Real.exp (-φ pr) :=
    monotoneOn_mul_exp_neg_Icc hψr_mem hφr_mem (hbounds pr).2.1
  have hH_bound : -H * (φ pσ - ψ pσ) ≥ -H * (Real.exp (β * σ) * (φ p0 - ψ p0)) := by
    linarith [mul_le_mul_of_nonneg_left hσ_diff hH]
  have hρ_bound : 0 ≤ ρ * (φ pr * Real.exp (-φ pr) - ψ pr * Real.exp (-ψ pr)) :=
    mul_nonneg hρ_pos.le (sub_nonneg.2 hmono_r)
  have hident : nicholsonFunctional δ H ρ σ r hσ₀ hσr φ -
        nicholsonFunctional δ H ρ σ r hσ₀ hσr ψ + β * (φ p0 - ψ p0) =
      (β - δ) * (φ p0 - ψ p0) - H * (φ pσ - ψ pσ) +
        ρ * (φ pr * Real.exp (-φ pr) - ψ pr * Real.exp (-ψ pr)) := by
    simp only [nicholsonFunctional_apply, p0, pσ, pr]; ring
  rw [hident]
  have hmain : (β - δ - H * Real.exp (β * σ)) * (φ p0 - ψ p0) ≤
      (β - δ) * (φ p0 - ψ p0) - H * (φ pσ - ψ pσ) := by
    linarith
  exact (mul_nonneg hβ h0_diff).trans (by linarith)

/-- Small-delay exponential quasi-monotonicity: under $0 \le \delta$, $0 < H$,
$1 < \rho / (\delta + H) \le e$, $r > 0$, and $\beta > \delta + H$, there exists
$\sigma_{\max} > 0$ such that `nicholsonFunctional` satisfies `IsExpQuasiMonotone` for all
$\sigma \in (0, \min(\sigma_{\max}, r)]$. -/
theorem exists_sigma_isExpQuasiMonotone_nicholsonFunctional {δ H ρ r β : ℝ} (hδ : 0 ≤ δ)
    (hH : 0 < H) (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hr : 0 < r)
    (hβ : δ + H < β) :
    ∃ σ_max > 0, ∀ (σ : ℝ) (hσ_pos : 0 < σ) (hσ_le : σ ≤ min σ_max r),
      IsExpQuasiMonotone r hr.le
        (nicholsonFunctional δ H ρ σ r hσ_pos.le (hσ_le.trans (min_le_right _ _)))
        (nicholsonEquilibrium δ H ρ) β := by
  have hδH : 0 < δ + H := by linarith
  have hβ_pos : 0 < β := hδH.trans hβ
  have hratio : 1 < (β - δ) / H := (one_lt_div hH).2 (by linarith)
  refine ⟨Real.log ((β - δ) / H) / β, div_pos (Real.log_pos hratio) hβ_pos, ?_⟩
  intro σ hσ_pos hσ_le
  have hσ_max : σ ≤ Real.log ((β - δ) / H) / β := hσ_le.trans (min_le_left _ _)
  have hmul : β * σ ≤ Real.log ((β - δ) / H) := by
    rw [mul_comm]
    exact (le_div_iff₀ hβ_pos).1 hσ_max
  have hexp : Real.exp (β * σ) ≤ (β - δ) / H := by
    calc Real.exp (β * σ) ≤ Real.exp (Real.log ((β - δ) / H)) := Real.exp_le_exp.2 hmul
      _ = (β - δ) / H := Real.exp_log (zero_lt_one.trans hratio)
  have hcond : 0 ≤ β - δ - H * Real.exp (β * σ) := by
    have := (le_div_iff₀' hH).1 hexp
    linarith
  exact isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le
    (hσ_le.trans (min_le_right _ _)) hβ_pos.le hcond

/-! ### Section 3.2 — Zero-Equilibrium Characteristic Function and Threshold Delay -/

/-- The characteristic quasi-polynomial at the zero equilibrium:
$\chi_0(z) = -z - \delta - H e^{-\sigma z} + \rho e^{-r z}$. -/
def charZero (δ H ρ σ r z : ℝ) : ℝ :=
  -z - δ - H * Real.exp (-σ * z) + ρ * Real.exp (-r * z)

theorem charZero_def (δ H ρ σ r z : ℝ) :
    charZero δ H ρ σ r z = -z - δ - H * Real.exp (-σ * z) + ρ * Real.exp (-r * z) := by rfl

@[simp]
theorem charZero_zero (δ H ρ σ r : ℝ) : charZero δ H ρ σ r 0 = ρ - (δ + H) := by
  simp only [charZero, neg_zero, mul_zero, Real.exp_zero, mul_one]
  ring

private theorem continuous_charZero (δ H ρ σ r : ℝ) : Continuous (charZero δ H ρ σ r) := by
  unfold charZero
  exact (((continuous_id.neg.sub continuous_const).sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

private theorem hasDerivAt_charZero (δ H ρ σ r z : ℝ) :
    HasDerivAt (charZero δ H ρ σ r)
      (-1 + σ * H * Real.exp (-σ * z) - r * ρ * Real.exp (-r * z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x - δ) (-1) z := (hasDerivAt_neg z).sub_const δ
  have h2 := (((hasDerivAt_id z).const_mul (-σ)).exp).const_mul H
  have h3 := (((hasDerivAt_id z).const_mul (-r)).exp).const_mul ρ
  exact (((h1.sub h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    simp [charZero_def])).congr_deriv (by simp only [id_eq]; ring)

/-- Existence of a positive real root $\lambda > 0$ of $\chi_0(z) = 0$ whenever
$1 < \rho / (\delta + H)$. -/
theorem exists_pos_root_charZero {δ H ρ σ r : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H)
    (hρ : 1 < ρ / (δ + H)) (hr : 0 < r) :
    ∃ lam > 0, charZero δ H ρ σ r lam = 0 := by
  have hδH : 0 < δ + H := by linarith
  have hρ_gt : δ + H < ρ := (one_lt_div hδH).1 hρ
  have hρ_pos : 0 < ρ := hδH.trans hρ_gt
  have h0 : 0 < charZero δ H ρ σ r 0 := by rw [charZero_zero]; linarith
  have hρ_val : charZero δ H ρ σ r ρ < 0 := by
    have hexp_r : Real.exp (-r * ρ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) hρ_pos.le)
    have hmul_r : ρ * Real.exp (-r * ρ) ≤ ρ := mul_le_of_le_one_right hρ_pos.le hexp_r
    have hexp_σ : 0 < H * Real.exp (-σ * ρ) := mul_pos hH (Real.exp_pos _)
    change -ρ - δ - H * Real.exp (-σ * ρ) + ρ * Real.exp (-r * ρ) < 0
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (charZero δ H ρ σ r ρ) (charZero δ H ρ σ r 0) :=
    ⟨hρ_val.le, h0.le⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hρ_pos.le (continuous_charZero δ H ρ σ r).continuousOn hmem
  refine ⟨lam, lt_of_le_of_ne hlam_mem.1 ?_, hlam_eq⟩
  rintro rfl
  linarith

/-- Strict anti-monotonicity of $\chi_0$ on $[0, \infty)$ when $0 < \sigma \le \sigma_0$ with
$H \sigma_0 e^{1 + \sigma_0 \delta} = 1$. -/
theorem strictAntiOn_charZero_of_le_sigma0 {δ H ρ σ r σ₀ : ℝ} (hδ : 0 ≤ δ) (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ σ₀) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hρ : 1 < ρ / (δ + H))
    (hr : 0 < r) :
    StrictAntiOn (charZero δ H ρ σ r) (Set.Ici 0) := by
  have hσ₀_pos : 0 < σ₀ := hσ_pos.trans_le hσ_le
  have hH_pos : 0 < H := by
    by_contra hle
    push Not at hle
    have : H * σ₀ * Real.exp (1 + σ₀ * δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hσ₀_pos.le)
        (Real.exp_pos _).le
    linarith
  have hδH : 0 < δ + H := by linarith
  have hρ_pos : 0 < ρ := hδH.trans ((one_lt_div hδH).1 hρ)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_charZero δ H ρ σ r).continuousOn
    (fun z _ ↦ (hasDerivAt_charZero δ H ρ σ r z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Ici] at hz
  have hσH_eq : H * σ₀ = Real.exp (-(1 + σ₀ * δ)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hσ₀
  have hexp_σ₀ : Real.exp (-(1 + σ₀ * δ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hσ₀_pos.le hδ])
  have hσH_le : σ * H ≤ Real.exp (-1) := by
    calc σ * H ≤ σ₀ * H := mul_le_mul_of_nonneg_right hσ_le hH_pos.le
      _ = H * σ₀ := mul_comm _ _
      _ = Real.exp (-(1 + σ₀ * δ)) := hσH_eq
      _ ≤ Real.exp (-1) := hexp_σ₀
  have hexp_z : Real.exp (-σ * z) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hσ_pos.le) hz.le)
  have hterm1 : σ * H * Real.exp (-σ * z) ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right (mul_nonneg hσ_pos.le hH_pos.le) hexp_z).trans hσH_le
  have hexp_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hterm2 : 0 < r * ρ * Real.exp (-r * z) := mul_pos (mul_pos hr hρ_pos) (Real.exp_pos _)
  linarith

/-- Uniqueness and existence of the positive root $\lambda > 0$ of $\chi_0(z) = 0$ for
$0 < \sigma \le \sigma_0$. -/
theorem existsUnique_pos_root_charZero_of_le_sigma0 {δ H ρ σ r σ₀ : ℝ} (hδ : 0 ≤ δ)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ σ₀) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1)
    (hρ : 1 < ρ / (δ + H)) (hr : 0 < r) :
    ∃! lam : ℝ, 0 < lam ∧ charZero δ H ρ σ r lam = 0 := by
  have hσ₀_pos : 0 < σ₀ := hσ_pos.trans_le hσ_le
  have hH_pos : 0 < H := by
    by_contra hle
    push Not at hle
    have : H * σ₀ * Real.exp (1 + σ₀ * δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hσ₀_pos.le)
        (Real.exp_pos _).le
    linarith
  obtain ⟨lam, hlam_pos, hlam_root⟩ := exists_pos_root_charZero hδ hH_pos hρ hr
  refine ⟨lam, ⟨hlam_pos, hlam_root⟩, fun μ hμ ↦ ?_⟩
  have hanti := strictAntiOn_charZero_of_le_sigma0 hδ hσ_pos hσ_le hσ₀ hρ hr
  rcases lt_trichotomy μ lam with hlt | rfl | hgt
  · have := hanti hμ.1.le hlam_pos.le hlt
    linarith [hμ.2, hlam_root]
  · rfl
  · have := hanti hlam_pos.le hμ.1.le hgt
    linarith [hμ.2, hlam_root]

/-- Existence and uniqueness of the positive threshold delay $\sigma_0 > 0$ satisfying
$H \sigma_0 e^{1 + \sigma_0 \delta} = 1$ for $\delta \ge 0$ and $H > 0$. -/
theorem existsUnique_pos_sigma0 {δ H : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H) :
    ∃! σ₀ : ℝ, 0 < σ₀ ∧ H * σ₀ * Real.exp (1 + σ₀ * δ) = 1 := by
  let F : ℝ → ℝ := fun x ↦ H * x * Real.exp (1 + x * δ)
  have hF_cont : Continuous F :=
    (continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.add (continuous_id.mul continuous_const)))
  let b : ℝ := 2 / (H * Real.exp 1)
  have hb_pos : 0 < b := div_pos (by norm_num) (mul_pos hH (Real.exp_pos 1))
  have hF0 : F 0 = 0 := by simp [F]
  have hFb : 1 ≤ F b := by
    have hexp : Real.exp 1 ≤ Real.exp (1 + b * δ) :=
      Real.exp_le_exp.2 (le_add_of_nonneg_right (mul_nonneg hb_pos.le hδ))
    have hHb : H * b = 2 / Real.exp 1 := by
      dsimp [b]; field_simp [hH.ne', (Real.exp_pos 1).ne']
    have hmul : 2 ≤ (2 / Real.exp 1) * Real.exp (1 + b * δ) := by
      calc (2 : ℝ) = (2 / Real.exp 1) * Real.exp 1 := by field_simp [(Real.exp_pos 1).ne']
        _ ≤ (2 / Real.exp 1) * Real.exp (1 + b * δ) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg (by norm_num) (Real.exp_pos 1).le)
    change 1 ≤ H * b * Real.exp (1 + b * δ)
    rw [hHb]
    linarith
  obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ :=
    intermediate_value_Icc hb_pos.le hF_cont.continuousOn ⟨by linarith, hFb⟩
  have hσ₀_pos : 0 < σ₀ := by
    refine lt_of_le_of_ne hσ₀_mem.1 ?_
    rintro rfl
    linarith [hF0, hσ₀_eq]
  refine ⟨σ₀, ⟨hσ₀_pos, hσ₀_eq⟩, fun σ₁ hσ₁ ↦ ?_⟩
  have hstrict : StrictMonoOn F (Set.Ioi 0) := by
    intro x _ y hy hxy
    have h1 : H * x < H * y := mul_lt_mul_of_pos_left hxy hH
    have h2 : Real.exp (1 + x * δ) ≤ Real.exp (1 + y * δ) :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hxy.le hδ])
    calc H * x * Real.exp (1 + x * δ)
        < H * y * Real.exp (1 + x * δ) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ ≤ H * y * Real.exp (1 + y * δ) := mul_le_mul_of_nonneg_left h2 (mul_pos hH hy).le
  rcases lt_trichotomy σ₁ σ₀ with hlt | rfl | hgt
  · have := hstrict hσ₁.1 hσ₀_pos hlt; linarith [hσ₁.2, hσ₀_eq]
  · rfl
  · have := hstrict hσ₀_pos hσ₁.1 hgt; linarith [hσ₁.2, hσ₀_eq]

/-! ### Section 3.2 — Inequalities for $\mu_0 = 1/\sigma + \delta$ and Endpoint Disproof -/

/-- Positivity $H > 0$ deduced from the threshold relation $1 = \sigma_0 H e^{1 + \sigma_0 \delta}$
with $\sigma_0 > 0$. -/
theorem pos_H_of_sigma0_eq {δ H σ₀ : ℝ} (hσ₀_pos : 0 < σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) : 0 < H := by
  by_contra hle
  push Not at hle
  have : σ₀ * H * Real.exp (1 + σ₀ * δ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ₀_pos.le hle)
      (Real.exp_pos _).le
  linarith

/-- Pointwise non-negativity $\mu_0 - \delta - H e^{\sigma \mu_0} \ge 0$ at
$\mu_0 = 1/\sigma + \delta$ on the full half-open interval $\sigma \in (0, \sigma_0]$. -/
theorem mu0_sub_delta_sub_exp_nonneg {δ H σ σ₀ : ℝ} (hδ : 0 ≤ δ) (hσ : σ ∈ Set.Ioc 0 σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) :
    0 ≤ (1 / σ + δ) - δ - H * Real.exp (σ * (1 / σ + δ)) := by
  have hσ₀_pos : 0 < σ₀ := hσ.1.trans_le hσ.2
  have hH_pos : 0 < H := pos_H_of_sigma0_eq hσ₀_pos hσ₀
  have harg : σ * (1 / σ + δ) = 1 + σ * δ := by field_simp [hσ.1.ne']
  have hexp : Real.exp (σ * (1 / σ + δ)) ≤ Real.exp (1 + σ₀ * δ) := by
    rw [harg]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hσ.2 hδ])
  have hinv_le : 1 / σ₀ ≤ 1 / σ := one_div_le_one_div_of_le hσ.1 hσ.2
  have hH_eq : H * Real.exp (1 + σ₀ * δ) = 1 / σ₀ := by
    rw [eq_div_iff hσ₀_pos.ne']
    linarith
  have hH_le : H * Real.exp (σ * (1 / σ + δ)) ≤ 1 / σ :=
    (mul_le_mul_of_nonneg_left hexp hH_pos.le).trans (hH_eq.le.trans hinv_le)
  linarith

/-- Strict lower bound $\delta + H < 1/\sigma + \delta$ for $\sigma \in (0, \sigma_0]$ and
$\delta \ge 0$. -/
theorem delta_add_H_lt_mu0 {δ H σ σ₀ : ℝ} (hδ : 0 ≤ δ) (hσ : σ ∈ Set.Ioc 0 σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) : δ + H < 1 / σ + δ := by
  have hσ₀_pos : 0 < σ₀ := hσ.1.trans_le hσ.2
  have hH_pos : 0 < H := pos_H_of_sigma0_eq hσ₀_pos hσ₀
  have hexp_gt : 1 < Real.exp (1 + σ₀ * δ) :=
    Real.one_lt_exp_iff.2 (by nlinarith [mul_nonneg hσ₀_pos.le hδ])
  have hH_eq : H * Real.exp (1 + σ₀ * δ) = 1 / σ₀ := by
    rw [eq_div_iff hσ₀_pos.ne']; linarith
  have hH_lt : H < 1 / σ₀ := by
    calc H = H * 1 := (mul_one H).symm
      _ < H * Real.exp (1 + σ₀ * δ) := mul_lt_mul_of_pos_left hexp_gt hH_pos
      _ = 1 / σ₀ := hH_eq
  linarith [one_div_le_one_div_of_le hσ.1 hσ.2]

/-- Positivity of $\mu_0 = 1/\sigma + \delta$ for $\delta \ge 0$ and $\sigma > 0$. -/
theorem mu0_pos {δ σ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) : 0 < 1 / σ + δ :=
  add_pos_of_pos_of_nonneg (one_div_pos.2 hσ) hδ

/-- Repaired open-interval neighborhood statement: for $\sigma \in (0, \sigma_0)$, there exists
$\epsilon > 0$ such that $\mu - \delta - H e^{\sigma \mu} \ge 0$ on
$[\mu_0 - \epsilon, \mu_0 + \epsilon]$. -/
theorem exists_nhds_mu0_nonneg_of_lt_sigma0 {δ H σ σ₀ : ℝ} (hδ : 0 ≤ δ) (hσ : σ ∈ Set.Ioo 0 σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) :
    ∃ ε > 0, ∀ μ ∈ Set.Icc ((1 / σ + δ) - ε) ((1 / σ + δ) + ε),
      0 ≤ μ - δ - H * Real.exp (σ * μ) := by
  have hσ₀_pos : 0 < σ₀ := hσ.1.trans hσ.2
  have hH_pos : 0 < H := pos_H_of_sigma0_eq hσ₀_pos hσ₀
  let g : ℝ → ℝ := fun μ ↦ μ - δ - H * Real.exp (σ * μ)
  have hg_cont : Continuous g :=
    (continuous_id.sub continuous_const).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  let μ₀ : ℝ := 1 / σ + δ
  have harg : σ * μ₀ = 1 + σ * δ := by dsimp [μ₀]; field_simp [hσ.1.ne']
  have hexp : Real.exp (σ * μ₀) ≤ Real.exp (1 + σ₀ * δ) := by
    rw [harg]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hσ.2.le hδ])
  have hH_eq : H * Real.exp (1 + σ₀ * δ) = 1 / σ₀ := by
    rw [eq_div_iff hσ₀_pos.ne']; linarith
  have hinv_lt : 1 / σ₀ < 1 / σ := one_div_lt_one_div_of_lt hσ.1 hσ.2
  have hg_pos : 0 < g μ₀ := by
    have hH_le : H * Real.exp (σ * μ₀) ≤ 1 / σ₀ :=
      (mul_le_mul_of_nonneg_left hexp hH_pos.le).trans hH_eq.le
    change 0 < μ₀ - δ - H * Real.exp (σ * μ₀)
    dsimp [μ₀]
    linarith
  have hopen : IsOpen {μ : ℝ | 0 < g μ} := isOpen_lt continuous_const hg_cont
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.1 hopen μ₀ hg_pos
  refine ⟨ε / 2, half_pos hε_pos, fun μ hμ ↦ ?_⟩
  have hdist : dist μ μ₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  exact (hball hdist).le

/-- Endpoint strict negativity at $\sigma = \sigma_0$: for every $\mu \neq 1/\sigma_0 + \delta$,
$\mu - \delta - H e^{\sigma_0 \mu} < 0$. -/
theorem mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0 {δ H σ₀ μ : ℝ} (hσ₀_pos : 0 < σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) (hμ : μ ≠ 1 / σ₀ + δ) :
    μ - δ - H * Real.exp (σ₀ * μ) < 0 := by
  let s : ℝ := μ - (1 / σ₀ + δ)
  have hs : s ≠ 0 := sub_ne_zero.2 hμ
  have hσs : σ₀ * s ≠ 0 := mul_ne_zero hσ₀_pos.ne' hs
  have hexp_gt : σ₀ * s + 1 < Real.exp (σ₀ * s) := Real.add_one_lt_exp hσs
  have harg : σ₀ * μ = (1 + σ₀ * δ) + σ₀ * s := by
    dsimp [s]; field_simp [hσ₀_pos.ne']; ring
  have hH_eq : H * Real.exp (1 + σ₀ * δ) = 1 / σ₀ := by
    rw [eq_div_iff hσ₀_pos.ne']; linarith
  have hmain : (1 / σ₀) * (σ₀ * s + 1) < (1 / σ₀) * Real.exp (σ₀ * s) :=
    mul_lt_mul_of_pos_left hexp_gt (one_div_pos.2 hσ₀_pos)
  have hlhs : (1 / σ₀) * (σ₀ * s + 1) = μ - δ := by
    dsimp [s]; field_simp [hσ₀_pos.ne']; ring
  have hrhs : (1 / σ₀) * Real.exp (σ₀ * s) = H * Real.exp (σ₀ * μ) := by
    rw [harg, Real.exp_add, ← mul_assoc, hH_eq]
  linarith

/-- Endpoint disproof at $\sigma = \sigma_0$: no $\epsilon > 0$ neighborhood around
$\mu_0 = 1/\sigma_0 + \delta$ satisfies $\mu - \delta - H e^{\sigma_0 \mu} \ge 0$ on
$[\mu_0 - \epsilon, \mu_0 + \epsilon]$. -/
theorem not_exists_nhds_mu0_nonneg_at_sigma0 {δ H σ₀ : ℝ} (hσ₀_pos : 0 < σ₀)
    (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) :
    ¬ ∃ ε > 0, ∀ μ ∈ Set.Icc ((1 / σ₀ + δ) - ε) ((1 / σ₀ + δ) + ε),
      0 ≤ μ - δ - H * Real.exp (σ₀ * μ) := by
  rintro ⟨ε, hε, hmem⟩
  have hpt := hmem ((1 / σ₀ + δ) + ε) ⟨by linarith, le_rfl⟩
  have hlt := mu_sub_delta_sub_exp_lt_zero_of_ne_at_sigma0 hσ₀_pos hσ₀
    (μ := 1 / σ₀ + δ + ε) (by linarith)
  linarith

/-! ### Section 3.2 — Upper Solution $\bar{\varphi}$ and Verification -/

/-- Pointwise formula for the upper solution $\bar{\varphi}(t)$:
$\frac{\mu}{\mu + \lambda}\kappa e^{\lambda t}$ for $t \le 0$ and
$\kappa \left(1 - \frac{\lambda}{\mu + \lambda} e^{-\mu t}\right)$ for $t > 0$. -/
def nicholsonUpperSolFun (κ lam mu t : ℝ) : ℝ :=
  if t ≤ 0 then mu / (mu + lam) * κ * Real.exp (lam * t)
  else κ * (1 - lam / (mu + lam) * Real.exp (-mu * t))

/-- Continuity of `nicholsonUpperSolFun` whenever $\mu + \lambda \neq 0$. -/
theorem continuous_nicholsonUpperSolFun {κ lam mu : ℝ} (hsum : mu + lam ≠ 0) :
    Continuous (nicholsonUpperSolFun κ lam mu) := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · exact (continuous_const.mul
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).continuousOn
  · intro t ht
    have ht0 : t = 0 := ht
    subst ht0
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hsum]
    ring

/-- The upper solution $\bar{\varphi} \in C(\mathbb{R}, \mathbb{R})$ bundled as a continuous map. -/
def nicholsonUpperSol (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) : C(ℝ, ℝ) :=
  ⟨nicholsonUpperSolFun κ lam mu, continuous_nicholsonUpperSolFun hsum⟩

theorem nicholsonUpperSol_def (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) :
    nicholsonUpperSol κ lam mu hsum =
      ⟨nicholsonUpperSolFun κ lam mu, continuous_nicholsonUpperSolFun hsum⟩ := by rfl

@[simp, grind =]
theorem nicholsonUpperSol_apply (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) (t : ℝ) :
    nicholsonUpperSol κ lam mu hsum t = nicholsonUpperSolFun κ lam mu t := by rfl

/-- Evaluation of `nicholsonUpperSol` on $(-\infty, 0]$. -/
theorem nicholsonUpperSol_of_nonpos (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    nicholsonUpperSol κ lam mu hsum t = mu / (mu + lam) * κ * Real.exp (lam * t) := by
  simp only [nicholsonUpperSol_apply, nicholsonUpperSolFun]
  split_ifs
  rfl

/-- Evaluation of `nicholsonUpperSol` on $(0, \infty)$. -/
theorem nicholsonUpperSol_of_pos (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) {t : ℝ} (ht : 0 < t) :
    nicholsonUpperSol κ lam mu hsum t = κ * (1 - lam / (mu + lam) * Real.exp (-mu * t)) := by
  simp only [nicholsonUpperSol_apply, nicholsonUpperSolFun]
  exact ite_eq_right (not_le_of_gt ht)

/-- Evaluation of `nicholsonUpperSol` on $[0, \infty)$, including the splice point $t = 0$. -/
theorem nicholsonUpperSol_of_nonneg (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    nicholsonUpperSol κ lam mu hsum t = κ * (1 - lam / (mu + lam) * Real.exp (-mu * t)) := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [nicholsonUpperSol_of_nonpos _ _ _ _ le_rfl, mul_zero, Real.exp_zero, mul_one, mul_zero,
      Real.exp_zero, mul_one]
    field_simp [hsum]; ring
  · exact nicholsonUpperSol_of_pos κ lam mu hsum hpos

/-- Everywhere differentiability of `nicholsonUpperSol` for $\mu + \lambda \neq 0$, with matching
left and right derivatives at $t = 0$. -/
theorem hasDerivAt_nicholsonUpperSol (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) (t : ℝ) :
    HasDerivAt (nicholsonUpperSol κ lam mu hsum)
      (if t ≤ 0 then lam * mu * κ / (mu + lam) * Real.exp (lam * t)
       else lam * mu * κ / (mu + lam) * Real.exp (-mu * t)) t := by
  let fL : ℝ → ℝ := fun s ↦ mu / (mu + lam) * κ * Real.exp (lam * s)
  let fR : ℝ → ℝ := fun s ↦ κ * (1 - lam / (mu + lam) * Real.exp (-mu * s))
  have hfL : ∀ s : ℝ, HasDerivAt fL (lam * mu * κ / (mu + lam) * Real.exp (lam * s)) s := by
    intro s
    have h := (((hasDerivAt_id s).const_mul lam).exp).const_mul (mu / (mu + lam) * κ)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq]; ring)
  have hfR : ∀ s : ℝ, HasDerivAt fR (lam * mu * κ / (mu + lam) * Real.exp (-mu * s)) s := by
    intro s
    have h := (((((hasDerivAt_id s).const_mul (-mu)).exp).const_mul
      (lam / (mu + lam))).const_sub 1).const_mul κ
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq]; ring)
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have hev : nicholsonUpperSol κ lam mu hsum =ᶠ[𝓝 t] fL :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
        nicholsonUpperSol_of_nonpos κ lam mu hsum hs.le
    exact (hfL t).congr_of_eventuallyEq hev
  · rw [ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt (nicholsonUpperSol κ lam mu hsum)
        (lam * mu * κ / (mu + lam) * Real.exp (lam * 0)) (Set.Iic 0) 0 :=
      (hfL 0).hasDerivWithinAt.congr_of_mem
        (fun s hs ↦ nicholsonUpperSol_of_nonpos κ lam mu hsum hs) le_rfl
    have hright : HasDerivWithinAt (nicholsonUpperSol κ lam mu hsum)
        (lam * mu * κ / (mu + lam) * Real.exp (lam * 0)) (Set.Ici 0) 0 := by
      have h0 := ((hfR 0).hasDerivWithinAt (s := Set.Ici 0)).congr_of_mem
        (fun s hs ↦ nicholsonUpperSol_of_nonneg κ lam mu hsum hs) le_rfl
      simpa only [mul_zero, neg_zero] using h0
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_right (not_le_of_gt hgt)]
    have hev : nicholsonUpperSol κ lam mu hsum =ᶠ[𝓝 t] fR :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
        nicholsonUpperSol_of_pos κ lam mu hsum hs
    exact (hfR t).congr_of_eventuallyEq hev

/-- Derivative of `nicholsonUpperSol` for $t \le 0$. -/
theorem hasDerivAt_nicholsonUpperSol_of_nonpos (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) {t : ℝ}
    (ht : t ≤ 0) :
    HasDerivAt (nicholsonUpperSol κ lam mu hsum)
      (lam * mu * κ / (mu + lam) * Real.exp (lam * t)) t := by
  have h := hasDerivAt_nicholsonUpperSol κ lam mu hsum t
  rwa [ite_eq_left ht] at h

/-- Derivative of `nicholsonUpperSol` for $t \ge 0$. -/
theorem hasDerivAt_nicholsonUpperSol_of_nonneg (κ lam mu : ℝ) (hsum : mu + lam ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (nicholsonUpperSol κ lam mu hsum)
      (lam * mu * κ / (mu + lam) * Real.exp (-mu * t)) t := by
  have h := hasDerivAt_nicholsonUpperSol κ lam mu hsum t
  rcases ht.eq_or_lt with rfl | hgt
  · rw [ite_eq_left le_rfl] at h
    simpa only [mul_zero, Real.exp_zero, neg_zero] using h
  · rwa [ite_eq_right (not_le_of_gt hgt)] at h

/-- Essential boundedness $\bar{\varphi}' \in L^\infty(\mathbb{R})$ of the derivative of
`nicholsonUpperSol` when $\kappa \ge 0$ and $\lambda, \mu > 0$. -/
theorem memLp_deriv_nicholsonUpperSol {κ lam mu : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (hmu : 0 < mu) :
    MemLp (deriv (nicholsonUpperSol κ lam mu (add_pos hmu hlam).ne')) ⊤ volume := by
  have hsum : mu + lam ≠ 0 := (add_pos hmu hlam).ne'
  let d : ℝ → ℝ := fun t ↦
    if t ≤ 0 then lam * mu * κ / (mu + lam) * Real.exp (lam * t)
    else lam * mu * κ / (mu + lam) * Real.exp (-mu * t)
  have hd_eq : deriv (nicholsonUpperSol κ lam mu hsum) = d :=
    funext fun t ↦ (hasDerivAt_nicholsonUpperSol κ lam mu hsum t).deriv
  have hd_cont : Continuous d := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn ?_
    intro t ht; subst ht; simp
  rw [hd_eq]
  refine memLp_top_of_bound hd_cont.aestronglyMeasurable (lam * mu * κ / (mu + lam)) ?_
  refine ae_of_all _ fun t ↦ ?_
  have hc_nonneg : 0 ≤ lam * mu * κ / (mu + lam) := by positivity
  by_cases ht : t ≤ 0
  · have hd_t : d t = lam * mu * κ / (mu + lam) * Real.exp (lam * t) := by
      dsimp [d]; exact ite_eq_left ht
    rw [hd_t, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hc_nonneg
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le ht))
  · push Not at ht
    have hd_t : d t = lam * mu * κ / (mu + lam) * Real.exp (-mu * t) := by
      dsimp [d]; exact ite_eq_right (not_le_of_gt ht)
    rw [hd_t, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hc_nonneg
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hmu.le) ht.le))

/-- Strict pointwise bounds $0 < \bar{\varphi}(t) < \kappa$ when $\kappa, \lambda, \mu > 0$. -/
theorem nicholsonUpperSol_bounds {κ lam mu : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu)
    (t : ℝ) :
    0 < nicholsonUpperSol κ lam mu (add_pos hmu hlam).ne' t ∧
      nicholsonUpperSol κ lam mu (add_pos hmu hlam).ne' t < κ := by
  have hsum : mu + lam ≠ 0 := (add_pos hmu hlam).ne'
  have hsum_pos : 0 < mu + lam := add_pos hmu hlam
  by_cases ht : t ≤ 0
  · rw [nicholsonUpperSol_of_nonpos κ lam mu hsum ht]
    have hpos : 0 < mu / (mu + lam) * κ * Real.exp (lam * t) := by positivity
    have hfrac : mu / (mu + lam) < 1 := (div_lt_one hsum_pos).2 (by linarith)
    have hexp : Real.exp (lam * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le ht)
    have hlt : mu / (mu + lam) * κ * Real.exp (lam * t) < κ := by
      calc mu / (mu + lam) * κ * Real.exp (lam * t)
          ≤ mu / (mu + lam) * κ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (mu / (mu + lam)) * κ := by ring
        _ < 1 * κ := mul_lt_mul_of_pos_right hfrac hκ
        _ = κ := one_mul κ
    exact ⟨hpos, hlt⟩
  · push Not at ht
    rw [nicholsonUpperSol_of_pos κ lam mu hsum ht]
    have hexp_pos : 0 < Real.exp (-mu * t) := Real.exp_pos _
    have hexp_lt : Real.exp (-mu * t) < 1 :=
      Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hmu) ht)
    have hfrac_pos : 0 < lam / (mu + lam) := div_pos hlam hsum_pos
    have hfrac_lt : lam / (mu + lam) < 1 := (div_lt_one hsum_pos).2 (by linarith)
    have hprod_lt : lam / (mu + lam) * Real.exp (-mu * t) < 1 :=
      (mul_lt_of_lt_one_right hfrac_pos hexp_lt).trans hfrac_lt
    have hprod_pos : 0 < lam / (mu + lam) * Real.exp (-mu * t) := mul_pos hfrac_pos hexp_pos
    exact ⟨mul_pos hκ (sub_pos.2 hprod_lt), by nlinarith⟩

/-- Upper-solution verification for `nicholsonUpperSol`: if $\lambda > 0$ solves
$\chi_0(\lambda) = 0$ and $\mu > 0$ satisfies $\mu - \delta - H e^{\sigma \mu} \ge 0$, then
$\bar{\varphi}$ is an upper solution of the Nicholson functional differential equation. -/
theorem isUpperSolution_nicholsonUpperSol {δ H ρ σ r lam mu : ℝ} (hδ : 0 ≤ δ) (hH : 0 < H)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hlam : 0 < lam) (hchar : charZero δ H ρ σ r lam = 0) (hmu : 0 < mu)
    (hcond : 0 ≤ mu - δ - H * Real.exp (σ * mu)) :
    IsUpperSolution r (nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le)
      (nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam mu (add_pos hmu hlam).ne') := by
  rw [isUpperSolution_iff]
  let κ : ℝ := nicholsonEquilibrium δ H ρ
  have hsum : mu + lam ≠ 0 := (add_pos hmu hlam).ne'
  have hsum_pos : 0 < mu + lam := add_pos hmu hlam
  let u := nicholsonUpperSol κ lam mu hsum
  have hδH : 0 < δ + H := by linarith
  have hρ_pos : 0 < ρ := hδH.trans ((one_lt_div hδH).1 hρ_gt)
  have hκ_pos : 0 < κ := nicholsonEquilibrium_pos hρ_gt
  have hκ_le : κ ≤ 1 := nicholsonEquilibrium_le_one (zero_lt_one.trans hρ_gt) hρ_le
  have hbal : ρ * Real.exp (-κ) = δ + H := rho_mul_exp_neg_nicholsonEquilibrium hδH hρ_pos
  have hu_bounds : ∀ s : ℝ, 0 < u s ∧ u s < κ := nicholsonUpperSol_bounds hκ_pos hlam hmu
  refine ⟨ae_of_all _ fun t ↦ (hasDerivAt_nicholsonUpperSol κ lam mu hsum t).differentiableAt,
    memLp_deriv_nicholsonUpperSol hκ_pos.le hlam hmu, ae_of_all _ fun t ↦ ?_⟩
  rw [nicholsonFunctional_historySegment_apply]
  change -deriv u t + (-δ * u t - H * u (t - σ) + ρ * u (t - r) * Real.exp (-u (t - r))) ≤ 0
  by_cases ht0 : t ≤ 0
  · have htσ : t - σ ≤ 0 := by linarith
    have htr : t - r ≤ 0 := by linarith
    have hd : deriv u t = lam * mu * κ / (mu + lam) * Real.exp (lam * t) :=
      (hasDerivAt_nicholsonUpperSol_of_nonpos κ lam mu hsum ht0).deriv
    have hexp_u : Real.exp (-u (t - r)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [(hu_bounds (t - r)).1])
    have hnonneg_r : 0 ≤ ρ * u (t - r) := mul_nonneg hρ_pos.le (hu_bounds (t - r)).1.le
    have h1 : ρ * u (t - r) * Real.exp (-u (t - r)) ≤ ρ * u (t - r) :=
      mul_le_of_le_one_right hnonneg_r hexp_u
    rw [nicholsonUpperSol_of_nonpos κ lam mu hsum htr] at h1
    rw [hd, nicholsonUpperSol_of_nonpos κ lam mu hsum ht0,
      nicholsonUpperSol_of_nonpos κ lam mu hsum htσ,
      nicholsonUpperSol_of_nonpos κ lam mu hsum htr]
    have hlin : -(lam * mu * κ / (mu + lam) * Real.exp (lam * t)) -
          δ * (mu / (mu + lam) * κ * Real.exp (lam * t)) -
          H * (mu / (mu + lam) * κ * Real.exp (lam * (t - σ))) +
          ρ * (mu / (mu + lam) * κ * Real.exp (lam * (t - r))) =
        mu / (mu + lam) * κ * Real.exp (lam * t) * charZero δ H ρ σ r lam := by
      have hσ_exp : Real.exp (lam * (t - σ)) = Real.exp (lam * t) * Real.exp (-σ * lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have hr_exp : Real.exp (lam * (t - r)) = Real.exp (lam * t) * Real.exp (-r * lam) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hσ_exp, hr_exp, charZero_def]
      ring
    rw [hchar, mul_zero] at hlin
    linarith
  · push Not at ht0
    have hd : deriv u t = lam * mu * κ / (mu + lam) * Real.exp (-mu * t) :=
      (hasDerivAt_nicholsonUpperSol_of_nonneg κ lam mu hsum ht0.le).deriv
    have hκ_mem : κ ∈ Set.Icc 0 1 := ⟨hκ_pos.le, hκ_le⟩
    have hur_mem : u (t - r) ∈ Set.Icc 0 1 :=
      ⟨(hu_bounds (t - r)).1.le, (hu_bounds (t - r)).2.le.trans hκ_le⟩
    have hmono_r : u (t - r) * Real.exp (-u (t - r)) ≤ κ * Real.exp (-κ) :=
      monotoneOn_mul_exp_neg_Icc hur_mem hκ_mem (hu_bounds (t - r)).2.le
    have hρ_r : ρ * u (t - r) * Real.exp (-u (t - r)) ≤ κ * (δ + H) := by
      calc ρ * u (t - r) * Real.exp (-u (t - r))
          = ρ * (u (t - r) * Real.exp (-u (t - r))) := by ring
        _ ≤ ρ * (κ * Real.exp (-κ)) := mul_le_mul_of_nonneg_left hmono_r hρ_pos.le
        _ = κ * (ρ * Real.exp (-κ)) := by ring
        _ = κ * (δ + H) := by rw [hbal]
    by_cases htσ : t ≤ σ
    · have htσ0 : t - σ ≤ 0 := by linarith
      let g : ℝ → ℝ := fun s ↦
        -(lam * mu * κ / (mu + lam) * Real.exp (-mu * s)) + H * κ +
          δ * (κ * (lam / (mu + lam) * Real.exp (-mu * s))) -
          H * (mu / (mu + lam) * κ * Real.exp (lam * (s - σ)))
      have hg_mono : MonotoneOn g (Set.Icc 0 σ) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun s ↦ (lam * mu * κ / (mu + lam)) *
            ((mu - δ) * Real.exp (-mu * s) - H * Real.exp (lam * (s - σ))))
          (convex_Icc 0 σ) ?_ ?_ ?_
        · exact (((((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).neg.add continuous_const).add
              (continuous_const.mul (continuous_const.mul (continuous_const.mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))).sub
              (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_id.sub continuous_const))))))).continuousOn
        · intro s _
          have d1 := (((hasDerivAt_id s).const_mul (-mu)).exp).const_mul
            (-(lam * mu * κ / (mu + lam)))
          have d2 := (((hasDerivAt_id s).const_mul (-mu)).exp).const_mul
            (δ * (κ * (lam / (mu + lam))))
          have d3 := ((((hasDerivAt_id s).sub_const σ).const_mul lam).exp).const_mul
            (H * (mu / (mu + lam) * κ))
          have hder : HasDerivAt g
              ((lam * mu * κ / (mu + lam)) *
                ((mu - δ) * Real.exp (-mu * s) - H * Real.exp (lam * (s - σ)))) s :=
            (((d1.add_const (H * κ)).add d2).sub d3).congr_of_eventuallyEq
              (Eventually.of_forall fun x ↦ by dsimp [g]; ring) |>.congr_deriv
              (by simp only [id_eq]; ring)
          exact hder.hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hexp_ge : Real.exp (lam * (s - σ)) ≤ Real.exp (mu * (σ - s)) :=
            Real.exp_le_exp.2 (by
              have h1 : lam * (s - σ) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.2 hs.2.le)
              have h2 : 0 ≤ mu * (σ - s) := mul_nonneg hmu.le (sub_nonneg.2 hs.2.le)
              linarith)
          have hmul_exp : H * Real.exp (lam * (s - σ)) ≤
              (mu - δ) * Real.exp (-mu * s) := by
            have h1 : H * Real.exp (σ * mu) ≤ mu - δ := by linarith
            calc H * Real.exp (lam * (s - σ))
                ≤ H * Real.exp (mu * (σ - s)) := mul_le_mul_of_nonneg_left hexp_ge hH.le
              _ = H * Real.exp (σ * mu) * Real.exp (-mu * s) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ (mu - δ) * Real.exp (-mu * s) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          exact mul_nonneg (by positivity) (sub_nonneg.2 hmul_exp)
      have hgσ : g σ ≤ 0 := by
        have hident : g σ = -(κ * lam / (mu + lam) * Real.exp (-mu * σ)) *
            (mu - δ - H * Real.exp (σ * mu)) := by
          dsimp [g]
          have hcancel : Real.exp (-mu * σ) * Real.exp (σ * mu) = 1 := by
            rw [← Real.exp_add, show -mu * σ + σ * mu = 0 by ring, Real.exp_zero]
          have hsub0 : Real.exp (lam * (σ - σ)) = 1 := by simp
          rw [hsub0]
          calc -(lam * mu * κ / (mu + lam) * Real.exp (-mu * σ)) + H * κ +
                δ * (κ * (lam / (mu + lam) * Real.exp (-mu * σ))) -
                H * (mu / (mu + lam) * κ * 1)
              = -(κ * lam / (mu + lam) * Real.exp (-mu * σ)) * (mu - δ) +
                  κ * lam / (mu + lam) * H * 1 := by
                field_simp [hsum]; ring
            _ = -(κ * lam / (mu + lam) * Real.exp (-mu * σ)) * (mu - δ) +
                  κ * lam / (mu + lam) * H * (Real.exp (-mu * σ) * Real.exp (σ * mu)) := by
                rw [hcancel]
            _ = -(κ * lam / (mu + lam) * Real.exp (-mu * σ)) *
                  (mu - δ - H * Real.exp (σ * mu)) := by ring
        rw [hident]
        nlinarith [show 0 ≤ κ * lam / (mu + lam) * Real.exp (-mu * σ) by positivity]
      have hgt : g t ≤ g σ := hg_mono ⟨ht0.le, htσ⟩ ⟨hσ_pos.le, le_rfl⟩ htσ
      have hrewrite : -deriv u t - δ * u t - H * u (t - σ) +
            ρ * u (t - r) * Real.exp (-u (t - r)) ≤ g t := by
        rw [hd, nicholsonUpperSol_of_pos κ lam mu hsum ht0,
          nicholsonUpperSol_of_nonpos κ lam mu hsum htσ0]
        dsimp [g]
        linarith
      linarith
    · push Not at htσ
      have htσ0 : 0 < t - σ := sub_pos.2 htσ
      rw [hd, nicholsonUpperSol_of_pos κ lam mu hsum ht0,
        nicholsonUpperSol_of_pos κ lam mu hsum htσ0]
      have hexp_shift : Real.exp (-mu * (t - σ)) = Real.exp (-mu * t) * Real.exp (σ * mu) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlin : -(lam * mu * κ / (mu + lam) * Real.exp (-mu * t)) -
            δ * (κ * (1 - lam / (mu + lam) * Real.exp (-mu * t))) -
            H * (κ * (1 - lam / (mu + lam) * Real.exp (-mu * (t - σ)))) =
          -(κ * lam / (mu + lam) * Real.exp (-mu * t)) * (mu - δ - H * Real.exp (σ * mu)) -
            κ * (δ + H) := by
        rw [hexp_shift]; field_simp [hsum]; ring
      have hfirst : 0 ≤ (κ * lam / (mu + lam) * Real.exp (-mu * t)) *
          (mu - δ - H * Real.exp (σ * mu)) :=
        mul_nonneg (by positivity) hcond
      linarith

/-- Corollary of Lemma 3.4 at the canonical parameter $\mu = 1/\sigma + \delta$ for any
$\sigma \in (0, \sigma_0]$. -/
theorem isUpperSolution_nicholsonUpperSol_mu0 {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ : σ ∈ Set.Ioc 0 σ₀)
    (hσr : σ < r) (hσ₀ : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ)) (hlam : 0 < lam)
    (hchar : charZero δ H ρ σ r lam = 0) :
    IsUpperSolution r (nicholsonFunctional δ H ρ σ r hσ.1.le hσr.le)
      (nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam (1 / σ + δ)
        (add_pos (mu0_pos hδ hσ.1) hlam).ne') :=
  isUpperSolution_nicholsonUpperSol hδ (pos_H_of_sigma0_eq (hσ.1.trans_le hσ.2) hσ₀) hρ_gt hρ_le
    hσ.1 hσr hlam hchar (mu0_pos hδ hσ.1) (mu0_sub_delta_sub_exp_nonneg hδ hσ hσ₀)

/-! ### Section 3.2 — Lower Solution $\underline{\varphi}$ and Verification -/

/-- Pointwise formula for the lower solution $\underline{\varphi}(t)$:
$\alpha (1 - e^{\epsilon (t - t_0)}) e^{\lambda t}$ for $t \le t_0$ and $0$ for $t > t_0$. -/
def nicholsonLowerSolFun (α ε lam t₀ t : ℝ) : ℝ :=
  if t ≤ t₀ then α * (1 - Real.exp (ε * (t - t₀))) * Real.exp (lam * t) else 0

/-- Continuity of `nicholsonLowerSolFun` for all parameters $\alpha, \epsilon, \lambda, t_0$. -/
theorem continuous_nicholsonLowerSolFun (α ε lam t₀ : ℝ) :
    Continuous (nicholsonLowerSolFun α ε lam t₀) := by
  refine continuous_if_le continuous_id continuous_const ?_ continuousOn_const ?_
  · exact ((continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro t ht
    rw [ht, sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_mul]

/-- The lower solution $\underline{\varphi} \in C(\mathbb{R}, \mathbb{R})$ bundled as a
continuous map. -/
def nicholsonLowerSol (α ε lam t₀ : ℝ) : C(ℝ, ℝ) :=
  ⟨nicholsonLowerSolFun α ε lam t₀, continuous_nicholsonLowerSolFun α ε lam t₀⟩

theorem nicholsonLowerSol_def (α ε lam t₀ : ℝ) :
    nicholsonLowerSol α ε lam t₀ =
      ⟨nicholsonLowerSolFun α ε lam t₀, continuous_nicholsonLowerSolFun α ε lam t₀⟩ := by rfl

@[simp, grind =]
theorem nicholsonLowerSol_apply (α ε lam t₀ t : ℝ) :
    nicholsonLowerSol α ε lam t₀ t = nicholsonLowerSolFun α ε lam t₀ t := by rfl

/-- Evaluation of `nicholsonLowerSol` on $(-\infty, t_0]$. -/
theorem nicholsonLowerSol_of_le (α ε lam t₀ : ℝ) {t : ℝ} (ht : t ≤ t₀) :
    nicholsonLowerSol α ε lam t₀ t = α * (1 - Real.exp (ε * (t - t₀))) * Real.exp (lam * t) := by
  simp only [nicholsonLowerSol_apply, nicholsonLowerSolFun]
  split_ifs
  rfl

/-- Evaluation of `nicholsonLowerSol` on $(t_0, \infty)$. -/
theorem nicholsonLowerSol_of_gt (α ε lam t₀ : ℝ) {t : ℝ} (ht : t₀ < t) :
    nicholsonLowerSol α ε lam t₀ t = 0 := by
  simp only [nicholsonLowerSol_apply, nicholsonLowerSolFun]
  exact ite_eq_right (not_le_of_gt ht)

/-- Non-negativity $\underline{\varphi}(t) \ge 0$ for all $t \in \mathbb{R}$ when
$\alpha, \epsilon \ge 0$. -/
theorem nicholsonLowerSol_nonneg {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (lam t₀ t : ℝ) :
    0 ≤ nicholsonLowerSol α ε lam t₀ t := by
  by_cases ht : t ≤ t₀
  · rw [nicholsonLowerSol_of_le α ε lam t₀ ht]
    have hexp : Real.exp (ε * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hε (sub_nonpos.2 ht))
    exact mul_nonneg (mul_nonneg hα (sub_nonneg.2 hexp)) (Real.exp_pos _).le
  · push Not at ht
    rw [nicholsonLowerSol_of_gt α ε lam t₀ ht]

/-- Exponential upper bound $\underline{\varphi}(t) \le \alpha e^{\lambda t}$ for $t \le t_0$
when $\alpha \ge 0$. -/
theorem nicholsonLowerSol_le_mul_exp {α ε lam t₀ t : ℝ} (hα : 0 ≤ α) (ht : t ≤ t₀) :
    nicholsonLowerSol α ε lam t₀ t ≤ α * Real.exp (lam * t) := by
  rw [nicholsonLowerSol_of_le α ε lam t₀ ht]
  have h1 : 1 - Real.exp (ε * (t - t₀)) ≤ 1 := by linarith [Real.exp_pos (ε * (t - t₀))]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα h1) (Real.exp_pos _).le

/-- Non-triviality witness `(C2)` for `nicholsonLowerSol` when $\alpha, \epsilon > 0$. -/
theorem exists_nicholsonLowerSol_ne_zero {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (lam t₀ : ℝ) :
    ∃ t : ℝ, nicholsonLowerSol α ε lam t₀ t ≠ 0 := by
  refine ⟨t₀ - 1, ?_⟩
  rw [nicholsonLowerSol_of_le α ε lam t₀ (by linarith)]
  have hexp : Real.exp (ε * (t₀ - 1 - t₀)) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith)
  exact ne_of_gt (mul_pos (mul_pos hα (sub_pos.2 hexp)) (Real.exp_pos _))

/-- Derivative of `nicholsonLowerSol` on $(-\infty, t_0)$. -/
theorem hasDerivAt_nicholsonLowerSol_of_lt (α ε lam t₀ : ℝ) {t : ℝ} (ht : t < t₀) :
    HasDerivAt (nicholsonLowerSol α ε lam t₀)
      (α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t)) t := by
  let fL : ℝ → ℝ := fun s ↦ α * (1 - Real.exp (ε * (s - t₀))) * Real.exp (lam * s)
  have hfL : HasDerivAt fL
      (α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t)) t := by
    have h := ((((((hasDerivAt_id t).sub_const t₀).const_mul ε).exp).const_sub 1).const_mul α).mul
      (((hasDerivAt_id t).const_mul lam).exp)
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [id_eq]; ring)
  have hev : nicholsonLowerSol α ε lam t₀ =ᶠ[𝓝 t] fL :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
      nicholsonLowerSol_of_le α ε lam t₀ hs.le
  exact hfL.congr_of_eventuallyEq hev

/-- Derivative of `nicholsonLowerSol` on $(t_0, \infty)$. -/
theorem hasDerivAt_nicholsonLowerSol_of_gt (α ε lam t₀ : ℝ) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (nicholsonLowerSol α ε lam t₀) 0 t := by
  have hev : nicholsonLowerSol α ε lam t₀ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ nicholsonLowerSol_of_gt α ε lam t₀ hs
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Almost-everywhere differentiability of `nicholsonLowerSol` on $\mathbb{R}$. -/
theorem ae_differentiableAt_nicholsonLowerSol (α ε lam t₀ : ℝ) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ (nicholsonLowerSol α ε lam t₀) t := by
  have hne : ∀ᵐ t ∂volume, t ≠ t₀ := compl_mem_ae_iff.2 (measure_singleton t₀)
  refine hne.mono fun t ht ↦ ?_
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact (hasDerivAt_nicholsonLowerSol_of_lt α ε lam t₀ hlt).differentiableAt
  · exact (hasDerivAt_nicholsonLowerSol_of_gt α ε lam t₀ hgt).differentiableAt

/-- Essential boundedness $\underline{\varphi}' \in L^\infty(\mathbb{R})$ of the derivative of
`nicholsonLowerSol` when $t_0 < 0$ and $\alpha, \epsilon, \lambda > 0$. -/
theorem memLp_deriv_nicholsonLowerSol {α ε lam t₀ : ℝ} (ht₀ : t₀ < 0) (hα : 0 < α)
    (hε : 0 < ε) (hlam : 0 < lam) :
    MemLp (deriv (nicholsonLowerSol α ε lam t₀)) ⊤ volume := by
  let d : ℝ → ℝ := fun t ↦
    if t < t₀ then α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t) else 0
  have hd_meas : Measurable d := by
    refine Measurable.ite measurableSet_Iio ?_ measurable_const
    exact ((continuous_const.mul (continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hne : ∀ᵐ t ∂volume, t ≠ t₀ := compl_mem_ae_iff.2 (measure_singleton t₀)
  have hae_eq : deriv (nicholsonLowerSol α ε lam t₀) =ᵐ[volume] d := by
    refine hne.mono fun t ht ↦ ?_
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [(hasDerivAt_nicholsonLowerSol_of_lt α ε lam t₀ hlt).deriv]
      dsimp [d]; exact (ite_eq_left hlt).symm
    · rw [(hasDerivAt_nicholsonLowerSol_of_gt α ε lam t₀ hgt).deriv]
      dsimp [d]; exact (ite_eq_right (not_lt_of_gt hgt)).symm
  refine memLp_top_of_bound (hd_meas.aestronglyMeasurable.congr hae_eq.symm)
    (α * (2 * lam + ε)) (ae_of_all _ fun t ↦ ?_)
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · rw [(hasDerivAt_nicholsonLowerSol_of_lt α ε lam t₀ hlt).deriv, Real.norm_eq_abs]
    have hexp_ε : Real.exp (ε * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hlt.le))
    have hexp_lam : Real.exp (lam * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le (hlt.trans ht₀).le)
    have hcoeff : |lam - (ε + lam) * Real.exp (ε * (t - t₀))| ≤ 2 * lam + ε := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [Real.exp_pos (ε * (t - t₀))]
      · nlinarith [Real.exp_pos (ε * (t - t₀))]
    calc |α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t)|
        = α * |lam - (ε + lam) * Real.exp (ε * (t - t₀))| * Real.exp (lam * t) := by
          rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
      _ ≤ α * (2 * lam + ε) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoeff hα.le) hexp_lam (Real.exp_pos _).le
            (by positivity)
      _ = α * (2 * lam + ε) := mul_one _
  · rw [heq]
    have hndiff : ¬ DifferentiableAt ℝ (nicholsonLowerSol α ε lam t₀) t₀ := by
      intro hd
      have hL : HasDerivWithinAt (nicholsonLowerSol α ε lam t₀) (-α * ε * Real.exp (lam * t₀))
          (Set.Iic t₀) t₀ := by
        let fL : ℝ → ℝ := fun s ↦ α * (1 - Real.exp (ε * (s - t₀))) * Real.exp (lam * s)
        have hfL : HasDerivAt fL (-α * ε * Real.exp (lam * t₀)) t₀ := by
          have h := ((((((hasDerivAt_id t₀).sub_const t₀).const_mul ε).exp).const_sub
            1).const_mul α).mul (((hasDerivAt_id t₀).const_mul lam).exp)
          refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          simp only [id_eq, sub_self, mul_zero, Real.exp_zero, sub_self, mul_one, zero_mul,
            add_zero, neg_mul]
          ring
        exact (hfL.hasDerivWithinAt (s := Set.Iic t₀)).congr_of_mem
          (fun s hs ↦ nicholsonLowerSol_of_le α ε lam t₀ hs) le_rfl
      have hR : HasDerivWithinAt (nicholsonLowerSol α ε lam t₀) 0 (Set.Ici t₀) t₀ :=
        ((hasDerivAt_const t₀ (0 : ℝ)).hasDerivWithinAt (s := Set.Ici t₀)).congr_of_mem
          (fun s hs ↦ by
            rcases hs.eq_or_lt with rfl | hgt
            · rw [nicholsonLowerSol_of_le α ε lam t₀ le_rfl, sub_self, mul_zero, Real.exp_zero,
                sub_self, mul_zero, zero_mul]
            · exact nicholsonLowerSol_of_gt α ε lam t₀ hgt) le_rfl
      have hEq1 : deriv (nicholsonLowerSol α ε lam t₀) t₀ = -α * ε * Real.exp (lam * t₀) :=
        ((hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic t₀)).derivWithin
          (uniqueDiffWithinAt_Iic t₀)).symm.trans (hL.derivWithin (uniqueDiffWithinAt_Iic t₀))
      have hEq2 : deriv (nicholsonLowerSol α ε lam t₀) t₀ = 0 :=
        ((hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici t₀)).derivWithin
          (uniqueDiffWithinAt_Ici t₀)).symm.trans (hR.derivWithin (uniqueDiffWithinAt_Ici t₀))
      have hneg : -α * ε * Real.exp (lam * t₀) < 0 := by
        nlinarith [mul_pos hα hε, Real.exp_pos (lam * t₀)]
      linarith
    rw [deriv_zero_of_not_differentiableAt hndiff, norm_zero]
    positivity
  · rw [(hasDerivAt_nicholsonLowerSol_of_gt α ε lam t₀ hgt).deriv, norm_zero]
    positivity

private theorem rpow_mul_one_sub_sq_le {a y : ℝ} (ha : 0 < a) (hy0 : 0 < y) (hy1 : y < 1) :
    y ^ a * (1 - y) ^ 2 ≤ (a / (a + 2)) ^ a * (2 / (a + 2)) ^ 2 := by
  let yStar : ℝ := a / (a + 2)
  have hyStar_pos : 0 < yStar := div_pos ha (by linarith)
  have h1yStar_eq : 1 - yStar = 2 / (a + 2) := by
    dsimp [yStar]; field_simp [show a + 2 ≠ 0 by linarith]; ring
  have h1yStar_pos : 0 < 1 - yStar := by rw [h1yStar_eq]; positivity
  let w₁ : ℝ := y / yStar - 1
  let w₂ : ℝ := (1 - y) / (1 - yStar) - 1
  have hr₁ : y / yStar ≤ Real.exp w₁ := by
    have := Real.add_one_le_exp w₁
    dsimp [w₁] at this ⊢; linarith
  have hr₂ : (1 - y) / (1 - yStar) ≤ Real.exp w₂ := by
    have := Real.add_one_le_exp w₂
    dsimp [w₂] at this ⊢; linarith
  have hp₁ : (y / yStar) ^ a ≤ Real.exp (a * w₁) := by
    calc (y / yStar) ^ a ≤ (Real.exp w₁) ^ a :=
          Real.rpow_le_rpow (div_pos hy0 hyStar_pos).le hr₁ ha.le
      _ = Real.exp (w₁ * a) := (Real.exp_mul w₁ a).symm
      _ = Real.exp (a * w₁) := by rw [mul_comm]
  have hp₂ : ((1 - y) / (1 - yStar)) ^ 2 ≤ Real.exp (2 * w₂) := by
    calc ((1 - y) / (1 - yStar)) ^ 2 ≤ (Real.exp w₂) ^ 2 :=
          pow_le_pow_left₀ (div_pos (sub_pos.2 hy1) h1yStar_pos).le hr₂ 2
      _ = Real.exp (2 * w₂) := by rw [← Real.exp_nat_mul]; norm_num
  have hsum_w : a * w₁ + 2 * w₂ = 0 := by
    dsimp [w₁, w₂]; rw [h1yStar_eq]; dsimp [yStar]
    field_simp [ha.ne', show a + 2 ≠ 0 by linarith]
    ring
  have hprod : (y / yStar) ^ a * ((1 - y) / (1 - yStar)) ^ 2 ≤ 1 := by
    calc (y / yStar) ^ a * ((1 - y) / (1 - yStar)) ^ 2
        ≤ Real.exp (a * w₁) * Real.exp (2 * w₂) :=
          mul_le_mul hp₁ hp₂ (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (a * w₁ + 2 * w₂) := (Real.exp_add _ _).symm
      _ = 1 := by rw [hsum_w, Real.exp_zero]
  rw [Real.div_rpow hy0.le hyStar_pos.le, div_pow] at hprod
  have hden_pos : 0 < yStar ^ a * (1 - yStar) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hyStar_pos a) (sq_pos_of_pos h1yStar_pos)
  calc y ^ a * (1 - y) ^ 2
      = (y ^ a / yStar ^ a * ((1 - y) ^ 2 / (1 - yStar) ^ 2)) * (yStar ^ a * (1 - yStar) ^ 2) := by
        field_simp [(Real.rpow_pos_of_pos hyStar_pos a).ne', (sq_pos_of_pos h1yStar_pos).ne']
    _ ≤ 1 * (yStar ^ a * (1 - yStar) ^ 2) := mul_le_mul_of_nonneg_right hprod hden_pos.le
    _ = (a / (a + 2)) ^ a * (2 / (a + 2)) ^ 2 := by rw [one_mul, h1yStar_eq]

/-- Lower-solution verification for `nicholsonLowerSol`: under `t₀ < 0`, `0 < ε < lam`, `α > 0`,
`charZero δ H ρ σ r lam = 0`, and the parameter inequalities `(A)` and `(B)`, `nicholsonLowerSol`
is a lower solution of the Nicholson functional differential equation. -/
theorem isLowerSolution_nicholsonLowerSol {δ H ρ σ r lam α ε t₀ : ℝ} (hδ : 0 ≤ δ)
    (hρ : 0 < ρ) (hσ_pos : 0 < σ) (hσr : σ < r) (hlam : 0 < lam)
    (hchar : charZero δ H ρ σ r lam = 0) (ht₀ : t₀ < 0) (hε_pos : 0 < ε) (hε_lt : ε < lam)
    (hα_pos : 0 < α)
    (hA : 0 ≤ H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
    (hB : α < (1 / ρ) * min
      (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
      ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
        (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε)))) :
    IsLowerSolution r (nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le)
      (nicholsonLowerSol α ε lam t₀) := by
  rw [isLowerSolution_iff]
  let v := nicholsonLowerSol α ε lam t₀
  have hv_nonneg : ∀ s : ℝ, 0 ≤ v s := nicholsonLowerSol_nonneg hα_pos.le hε_pos.le lam t₀
  have hne : ∀ᵐ t ∂volume, t ≠ t₀ := compl_mem_ae_iff.2 (measure_singleton t₀)
  refine ⟨ae_differentiableAt_nicholsonLowerSol α ε lam t₀,
    memLp_deriv_nicholsonLowerSol ht₀ hα_pos hε_pos hlam, hne.mono fun t ht ↦ ?_⟩
  rw [nicholsonFunctional_historySegment_apply]
  change 0 ≤ -deriv v t + (-δ * v t - H * v (t - σ) + ρ * v (t - r) * Real.exp (-v (t - r)))
  have hexp_sq_bound : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-x) ≥ x - x ^ 2 := by
    intro x hx
    have := Real.add_one_le_exp (-x)
    nlinarith
  rcases lt_or_gt_of_ne ht with ht_lt | ht_gt
  · have htσ : t - σ ≤ t₀ := by linarith
    have htr : t - r ≤ t₀ := by linarith
    have hderiv : deriv v t =
        α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t) :=
      (hasDerivAt_nicholsonLowerSol_of_lt α ε lam t₀ ht_lt).deriv
    have hquad := mul_le_mul_of_nonneg_left (hexp_sq_bound (v (t - r)) (hv_nonneg (t - r))) hρ.le
    have hquad' : ρ * v (t - r) * Real.exp (-v (t - r)) ≥
        ρ * v (t - r) - ρ * (v (t - r)) ^ 2 := by linarith
    have hlin : -deriv v t - δ * v t - H * v (t - σ) + ρ * v (t - r) =
        -charZero δ H ρ σ r (lam + ε) * α * Real.exp ((ε + lam) * t - ε * t₀) := by
      rw [hderiv, nicholsonLowerSol_of_le α ε lam t₀ ht_lt.le,
        nicholsonLowerSol_of_le α ε lam t₀ htσ, nicholsonLowerSol_of_le α ε lam t₀ htr,
        show t - σ - t₀ = t - t₀ - σ by ring, show t - r - t₀ = t - t₀ - r by ring]
      have h1 : Real.exp (lam * (t - σ)) = Real.exp (lam * t) * Real.exp (-σ * lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (lam * (t - r)) = Real.exp (lam * t) * Real.exp (-r * lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (ε * (t - t₀)) * Real.exp (lam * t) =
          Real.exp ((ε + lam) * t - ε * t₀) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (ε * (t - t₀ - σ)) * Real.exp (lam * (t - σ)) =
          Real.exp ((ε + lam) * t - ε * t₀) * Real.exp (-σ * (lam + ε)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h5 : Real.exp (ε * (t - t₀ - r)) * Real.exp (lam * (t - r)) =
          Real.exp ((ε + lam) * t - ε * t₀) * Real.exp (-r * (lam + ε)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hc0 : -lam - δ - H * Real.exp (-σ * lam) + ρ * Real.exp (-r * lam) = 0 := by
        simpa [charZero_def] using hchar
      rw [charZero_def]
      calc -(α * (lam - (ε + lam) * Real.exp (ε * (t - t₀))) * Real.exp (lam * t)) -
            δ * (α * (1 - Real.exp (ε * (t - t₀))) * Real.exp (lam * t)) -
            H * (α * (1 - Real.exp (ε * (t - t₀ - σ))) * Real.exp (lam * (t - σ))) +
            ρ * (α * (1 - Real.exp (ε * (t - t₀ - r))) * Real.exp (lam * (t - r)))
          = α * Real.exp (lam * t) *
              (-lam - δ - H * (Real.exp (lam * (t - σ)) / Real.exp (lam * t)) +
                ρ * (Real.exp (lam * (t - r)) / Real.exp (lam * t))) +
            α * ((ε + lam + δ) * (Real.exp (ε * (t - t₀)) * Real.exp (lam * t)) +
              H * (Real.exp (ε * (t - t₀ - σ)) * Real.exp (lam * (t - σ))) -
              ρ * (Real.exp (ε * (t - t₀ - r)) * Real.exp (lam * (t - r)))) := by
            field_simp [(Real.exp_pos (lam * t)).ne']; ring
        _ = α * Real.exp (lam * t) *
              (-lam - δ - H * Real.exp (-σ * lam) + ρ * Real.exp (-r * lam)) +
              α * Real.exp ((ε + lam) * t - ε * t₀) *
                ((lam + ε) + δ + H * Real.exp (-σ * (lam + ε)) -
                  ρ * Real.exp (-r * (lam + ε))) := by
            rw [h4, h5, h1, h2, h3]
            field_simp [(Real.exp_pos (lam * t)).ne']; ring
        _ = -(-(lam + ε) - δ - H * Real.exp (-σ * (lam + ε)) + ρ * Real.exp (-r * (lam + ε))) *
              α * Real.exp ((ε + lam) * t - ε * t₀) := by
            rw [hc0]; ring
    let u : ℝ := t - t₀ - r
    have hu_neg : u < 0 := by dsimp [u]; linarith
    let y : ℝ := Real.exp (ε * u)
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y < 1 := Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hε_pos hu_neg)
    let a : ℝ := (lam - ε) / ε
    have ha : 0 < a := div_pos (sub_pos.2 hε_lt) hε_pos
    have ha_add2 : a + 2 = (lam + ε) / ε := by dsimp [a]; field_simp [hε_pos.ne']; ring
    have ha_div : a / (a + 2) = (lam - ε) / (lam + ε) := by
      rw [ha_add2]; dsimp [a]; field_simp [hε_pos.ne', (add_pos hlam hε_pos).ne']
    have h2_div : 2 / (a + 2) = (2 * ε) / (lam + ε) := by
      rw [ha_add2]; field_simp [hε_pos.ne', (add_pos hlam hε_pos).ne']
    have hy_pow : y ^ a = Real.exp ((lam - ε) * u) := by
      dsimp [y, a]
      rw [← Real.exp_mul]
      congr 1
      field_simp [hε_pos.ne']
    have hrpow_star : (a / (a + 2)) ^ a * (2 / (a + 2)) ^ 2 =
        4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) / (lam + ε) ^ ((lam + ε) / ε) := by
      rw [ha_div, h2_div, Real.div_rpow (sub_pos.2 hε_lt).le (add_pos hlam hε_pos).le, div_pow]
      have hlam_add : (lam + ε) ^ ((lam + ε) / ε) =
          (lam + ε) ^ ((lam - ε) / ε) * (lam + ε) ^ 2 := by
        have hpos : 0 < lam + ε := add_pos hlam hε_pos
        rw [show (lam + ε) / ε = (lam - ε) / ε + 2 by field_simp [hε_pos.ne']; ring,
          Real.rpow_add hpos, Real.rpow_two]
      rw [hlam_add]
      dsimp [a]
      field_simp [(Real.rpow_pos_of_pos (add_pos hlam hε_pos) _).ne',
        (add_pos hlam hε_pos).ne']
      ring
    have hmax_y := rpow_mul_one_sub_sq_le ha hy0 hy1
    rw [hy_pow, hrpow_star] at hmax_y
    have hexp_tail : Real.exp (lam * t₀ - (lam + ε) * r) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have h1 : lam * t₀ < 0 := mul_neg_of_pos_of_neg hlam ht₀
      have h2 : 0 < (lam + ε) * r := mul_pos (add_pos hlam hε_pos) (hσ_pos.trans hσr)
      linarith
    have hsq_bound : (v (t - r)) ^ 2 ≤ α ^ 2 * Real.exp ((ε + lam) * t - ε * t₀) *
        (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) / (lam + ε) ^ ((lam + ε) / ε)) := by
      rw [nicholsonLowerSol_of_le α ε lam t₀ htr]
      have hexp_split : (Real.exp (lam * (t - r))) ^ 2 =
          Real.exp ((ε + lam) * t - ε * t₀) * Real.exp ((lam - ε) * u) *
            Real.exp (lam * t₀ - (lam + ε) * r) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp [u]; ring
      calc (α * (1 - Real.exp (ε * (t - r - t₀))) * Real.exp (lam * (t - r))) ^ 2
          = α ^ 2 * ((1 - y) ^ 2 * (Real.exp (lam * (t - r))) ^ 2) := by
            dsimp [y, u]; rw [show t - r - t₀ = t - t₀ - r by ring]; ring
        _ = α ^ 2 * Real.exp ((ε + lam) * t - ε * t₀) *
              (Real.exp ((lam - ε) * u) * (1 - y) ^ 2) * Real.exp (lam * t₀ - (lam + ε) * r) := by
            rw [hexp_split]; ring
        _ ≤ α ^ 2 * Real.exp ((ε + lam) * t - ε * t₀) *
              (Real.exp ((lam - ε) * u) * (1 - y) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hexp_tail (by positivity)
        _ ≤ α ^ 2 * Real.exp ((ε + lam) * t - ε * t₀) *
              (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) / (lam + ε) ^ ((lam + ε) / ε)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hmax_y (by positivity)
    have hB2 : α < (1 / ρ) * ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
        (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε))) :=
      lt_of_lt_of_le hB (mul_le_mul_of_nonneg_left (min_le_right _ _) (one_div_nonneg.2 hρ.le))
    have hden_pos : 0 < 4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (sub_pos.2 hε_lt) _)
    have hnum_pos : 0 < (lam + ε) ^ ((lam + ε) / ε) :=
      Real.rpow_pos_of_pos (add_pos hlam hε_pos) _
    have hB2' : ρ * α * (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) /
        (lam + ε) ^ ((lam + ε) / ε)) < -charZero δ H ρ σ r (lam + ε) := by
      rw [one_div_mul_eq_div] at hB2
      have h1 := (lt_div_iff₀' hρ).1 hB2
      rw [lt_div_iff₀ hden_pos] at h1
      rw [mul_div_assoc', div_lt_iff₀ hnum_pos]
      linarith
    have hmain : 0 ≤ α * Real.exp ((ε + lam) * t - ε * t₀) *
        (-charZero δ H ρ σ r (lam + ε) -
          ρ * α * (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) / (lam + ε) ^ ((lam + ε) / ε))) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hB2'.le)
    linarith [mul_le_mul_of_nonneg_left hsq_bound hρ.le]
  · by_cases htσ : t ≤ t₀ + σ
    · have hderiv : deriv v t = 0 := (hasDerivAt_nicholsonLowerSol_of_gt α ε lam t₀ ht_gt).deriv
      have hvt : v t = 0 := nicholsonLowerSol_of_gt α ε lam t₀ ht_gt
      have htσ0 : t - σ ≤ t₀ := by linarith
      have htr0 : t - r ≤ t₀ := by linarith
      have hquad := mul_le_mul_of_nonneg_left (hexp_sq_bound (v (t - r)) (hv_nonneg (t - r))) hρ.le
      have hquad' : ρ * v (t - r) * Real.exp (-v (t - r)) ≥
          ρ * v (t - r) - ρ * (v (t - r)) ^ 2 := by linarith
      have hlin : -H * v (t - σ) + ρ * v (t - r) =
          α * Real.exp (lam * t) * (lam + δ) +
            α * Real.exp ((lam + ε) * t - ε * t₀) *
              (H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) := by
        rw [nicholsonLowerSol_of_le α ε lam t₀ htσ0, nicholsonLowerSol_of_le α ε lam t₀ htr0,
          show t - σ - t₀ = t - t₀ - σ by ring, show t - r - t₀ = t - t₀ - r by ring]
        have h1 : Real.exp (lam * (t - σ)) = Real.exp (lam * t) * Real.exp (-σ * lam) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (lam * (t - r)) = Real.exp (lam * t) * Real.exp (-r * lam) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (ε * (t - t₀ - σ)) * Real.exp (lam * (t - σ)) =
            Real.exp ((lam + ε) * t - ε * t₀) * Real.exp (-(lam + ε) * σ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h4 : Real.exp (ε * (t - t₀ - r)) * Real.exp (lam * (t - r)) =
            Real.exp ((lam + ε) * t - ε * t₀) * Real.exp (-(lam + ε) * r) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hc0 : -H * Real.exp (-σ * lam) + ρ * Real.exp (-r * lam) = lam + δ := by
          have := hchar; rw [charZero_def] at this; linarith
        have hexpand : -H * (α * (1 - Real.exp (ε * (t - t₀ - σ))) * Real.exp (lam * (t - σ))) +
              ρ * (α * (1 - Real.exp (ε * (t - t₀ - r))) * Real.exp (lam * (t - r))) =
            -H * α * Real.exp (lam * (t - σ)) +
              H * α * (Real.exp (ε * (t - t₀ - σ)) * Real.exp (lam * (t - σ))) +
              ρ * α * Real.exp (lam * (t - r)) -
              ρ * α * (Real.exp (ε * (t - t₀ - r)) * Real.exp (lam * (t - r))) := by ring
        rw [hexpand, h3, h4, h1, h2, ← hc0]
        ring
      have hterm1 : α * Real.exp (lam * t₀) * (lam + δ) ≤ α * Real.exp (lam * t) * (lam + δ) := by
        have hexp : Real.exp (lam * t₀) ≤ Real.exp (lam * t) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht_gt.le hlam.le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα_pos.le) (by linarith)
      have hterm2 : α * Real.exp (lam * t₀) *
            (H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) ≤
          α * Real.exp ((lam + ε) * t - ε * t₀) *
            (H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) := by
        have hexp : Real.exp (lam * t₀) ≤ Real.exp ((lam + ε) * t - ε * t₀) :=
          Real.exp_le_exp.2 (by nlinarith [add_pos hlam hε_pos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα_pos.le) hA
      have hsq : (v (t - r)) ^ 2 ≤ α ^ 2 * Real.exp (lam * t₀) := by
        have hv_le := nicholsonLowerSol_le_mul_exp (ε := ε) (lam := lam) hα_pos.le htr0
        have hexp_sq : (Real.exp (lam * (t - r))) ^ 2 ≤ Real.exp (lam * t₀) := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have htr_lt : t - r < t₀ := by linarith
          norm_num
          nlinarith [mul_neg_of_pos_of_neg hlam ht₀]
        calc (v (t - r)) ^ 2 ≤ (α * Real.exp (lam * (t - r))) ^ 2 :=
              pow_le_pow_left₀ (hv_nonneg (t - r)) hv_le 2
          _ = α ^ 2 * (Real.exp (lam * (t - r))) ^ 2 := by ring
          _ ≤ α ^ 2 * Real.exp (lam * t₀) := mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg α)
      have hB1 : α < (1 / ρ) *
          (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) :=
        lt_of_lt_of_le hB (mul_le_mul_of_nonneg_left (min_le_left _ _) (one_div_nonneg.2 hρ.le))
      have hB1' :
          ρ * α < lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r) := by
        rw [one_div_mul_eq_div] at hB1
        exact (lt_div_iff₀' hρ).1 hB1
      have hmain : 0 ≤ α * Real.exp (lam * t₀) *
          (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r) - ρ * α) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hB1'.le)
      rw [hderiv, hvt]
      linarith [mul_le_mul_of_nonneg_left hsq hρ.le]
    · push Not at htσ
      have ht_gt' : t₀ < t := by linarith
      have htσ_gt : t₀ < t - σ := by linarith
      rw [(hasDerivAt_nicholsonLowerSol_of_gt α ε lam t₀ ht_gt').deriv,
        nicholsonLowerSol_of_gt α ε lam t₀ ht_gt',
        nicholsonLowerSol_of_gt α ε lam t₀ htσ_gt]
      have hnonneg_r : 0 ≤ ρ * v (t - r) * Real.exp (-v (t - r)) :=
        mul_nonneg (mul_nonneg hρ.le (hv_nonneg (t - r))) (Real.exp_pos _).le
      linarith

end Papers.arxiv_2505_11657
