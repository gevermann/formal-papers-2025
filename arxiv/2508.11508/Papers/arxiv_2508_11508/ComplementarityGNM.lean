module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nevland, Inga Berre, Jakub Wiktor
   Both, Eirik Keilegavlen, "Augmented Lagrangian Solvers for Poroelasticity with Fracture
   Contact Mechanics", arXiv:2508.11508, https://arxiv.org/abs/2508.11508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2508_11508.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Complementarity Reformulations, Clarke Generalized Jacobians, and Generalized Newton Method

Exact complementarity reformulations, nonsmooth Clarke differential calculus, primal-dual active
set (PDAS) linearizations, and Generalized Newton Method (GNM) step properties in Lean with
standard axioms for the poromechanical fracture-contact formulation of Nevland, Berre, Both, and
Keilegavlen (`arXiv:2508.11508`).

1. **Normal complementarity exactness and parameter invariance**: active and inactive branch
   reductions of `normalComplFun`, exact equivalence with `IsNonpenetrating` for every positive
   augmentation parameter $c > 0$, sharpness counterexamples at $c = 0$ and $c < 0$ yielding an
   exact $c > 0$ characterization, and invariance of the normal zero set across $c > 0$.
2. **Tangential and full-system complementarity exactness**: stick and slip branch reductions of
   `tangentialComplFun` on general real normed spaces, frictionless specialization at $\mu = 0$,
   exact equivalence with `IsCoulombFriction` for $\mu > 0$, $c > 0$, and $\lambda_n \le 0$,
   coupled normal-tangential contact equivalence (discharging $\lambda_n \le 0$ automatically),
   and independence of the zero set of `fullSystemResidual` from $c > 0$.
3. **Lipschitz regularity, Rademacher differentiability, and Clarke generalized Jacobians**:
   global Lipschitz continuity of `normalComplPair`, Lebesgue almost-everywhere Fréchet
   differentiability via Rademacher's theorem alongside everywhere non-differentiability along the
   kink hyperplane, universal nonemptiness and compactness of the Clarke Jacobian, exact Bouligand
   and Clarke Jacobians in the inactive, active, and kink regimes, and Hilbert-space strict
   Fréchet derivatives and Clarke Jacobians of `tangentialComplPair` on the stick and slip open
   sets together with Bouligand radial limits on the stick-slip transition sphere.
4. **PDAS linearization equivalence and GNM solver properties**: equivalence between Newton
   linearizations on the inactive, active, and stick branches and primal-dual active set boundary
   conditions ($\lambda_n^{\mathrm{next}} = 0$, $d_n^{\mathrm{next}} - g^{\mathrm{next}} = 0$, and
   $v_\tau^{\mathrm{next}} = 0$), `IsGNMStep` root stationarity and nonsingular root rigidity,
   one-step exact convergence on continuous affine maps and active-set-invariant contact branches,
   and `IsSolverConvergedAt` residual and approximate nonpenetration bounds.

## Main declarations

- Normal complementarity: `normalComplFun_of_sub_nonpos`, `normalComplFun_of_sub_nonneg`,
  `normalComplFun_eq_max`, `normalComplFun_eq_sub_normalReturnMap`,
  `normalComplFun_eq_zero_iff_isNonpenetrating`, `normalComplFun_zero_aug_counterexample`,
  `normalComplFun_neg_aug_counterexample`,
  `forall_normalComplFun_eq_zero_iff_isNonpenetrating_iff`,
  `normalComplFun_eq_zero_iff_normalComplFun_eq_zero`.
- Tangential and full-system complementarity: `tangentialComplFun_of_norm_le`,
  `tangentialComplFun_of_le_norm`, `tangentialComplFun_zero_friction_eq_zero_iff`,
  `tangentialComplFun_eq_zero_iff_isCoulombFriction`,
  `normalComplFun_and_tangentialComplFun_eq_zero_iff`, `fullSystemResidual_eq_zero_iff_contact`,
  `setOf_fullSystemResidual_eq_zero_eq`.
- Nonsmooth calculus and Clarke Jacobians: `normalComplPair`, `inactiveNormalJacCLM`,
  `activeNormalJacCLM`, `lipschitzWith_normalComplPair`, `ae_differentiableAt_normalComplPair`,
  `not_differentiableAt_normalComplPair_of_sub_eq_zero`, `differentiableAt_normalComplPair_iff`,
  `clarkeJacobian_normalComplPair_of_sub_neg`, `clarkeJacobian_normalComplPair_of_sub_pos`,
  `bouligandJacobian_normalComplPair_of_sub_eq_zero`,
  `clarkeJacobian_normalComplPair_of_sub_eq_zero`, `tangentialComplPair`, `stickTangentialJacCLM`,
  `slipTangentialJacCLM`, `clarkeJacobian_tangentialComplPair_of_norm_lt`,
  `clarkeJacobian_tangentialComplPair_of_lt_norm`,
  `slipTangentialJacCLM_mem_clarkeJacobian_of_norm_eq`.
- PDAS equivalence and GNM step theory: `pdas_normal_inactive_iff`, `pdas_normal_active_iff`,
  `pdas_tangential_stick_iff`, `isGNMStep_normalComplPair_of_sub_neg_iff`,
  `isGNMStep_normalComplPair_of_sub_pos_iff`, `isGNMStep_tangentialComplPair_of_norm_lt_iff`,
  `IsGNMStep.root_of_self`, `isGNMStep_self_iff`, `IsGNMStep.eq_of_injective_of_root`,
  `isGNMStep_affine_iff_eq_zero`, `IsGNMStep.isNonpenetrating_of_sub_neg`,
  `IsGNMStep.isNonpenetrating_of_sub_pos`, `IsGNMStep.isCoulombFriction_of_norm_lt`,
  `IsSolverConvergedAt.fullSystemResidual_bounds`, `approx_nonpenetrating_of_abs_normalComplFun_lt`.

## Source correspondence

- `Manuscript_Revised.tex`:
  - `\label{sec:generalized_newton}`, `\label{nonpen}`:
    `normalComplFun_of_sub_nonpos`, `normalComplFun_of_sub_nonneg`,
    `normalComplFun_eq_zero_iff_isNonpenetrating`,
    `forall_normalComplFun_eq_zero_iff_isNonpenetrating_iff`,
    `normalComplFun_eq_zero_iff_normalComplFun_eq_zero`.
  - `\label{compl_func_tangential}`, `\label{algebraic_system}`:
    `tangentialComplFun_eq_zero_iff_isCoulombFriction`,
    `normalComplFun_and_tangentialComplFun_eq_zero_iff`, `fullSystemResidual_eq_zero_iff_contact`,
    `setOf_fullSystemResidual_eq_zero_eq`.
  - `\label{sec:generalized_newton}` (Lebesgue a.e. differentiability and Clarke generalized
    Jacobians $\partial F(x^*)$) and `\label{sec:technical_details}` (stick-slip tie-breaking):
    `normalComplPair`, `lipschitzWith_normalComplPair`, `ae_differentiableAt_normalComplPair`,
    `not_differentiableAt_normalComplPair_of_sub_eq_zero`,
    `clarkeJacobian_normalComplPair_of_sub_neg`, `clarkeJacobian_normalComplPair_of_sub_pos`,
    `bouligandJacobian_normalComplPair_of_sub_eq_zero`,
    `clarkeJacobian_normalComplPair_of_sub_eq_zero`, `tangentialComplPair`,
    `clarkeJacobian_tangentialComplPair_of_norm_lt`,
    `clarkeJacobian_tangentialComplPair_of_lt_norm`,
    `slipTangentialJacCLM_mem_clarkeJacobian_of_norm_eq`.
  - `\label{alg:generalized_newton}`, `\label{eq:newton_iteration}`:
    `pdas_normal_inactive_iff`, `pdas_normal_active_iff`, `pdas_tangential_stick_iff`,
    `isGNMStep_self_iff`, `IsGNMStep.eq_of_injective_of_root`, `isGNMStep_affine_iff_eq_zero`,
    `IsSolverConvergedAt.fullSystemResidual_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_11508

open Filter Set MeasureTheory
open scoped Topology NNReal InnerProductSpace

/-! ### 1. Normal Complementarity Exactness and Parameter Invariance -/

section NormalComplementarity

/-- Inactive (open-fracture) branch of `normalComplFun`: when $-\lambda_n - c(d_n - g) \le 0$,
the complementarity residual reduces to $\lambda_n$. -/
theorem normalComplFun_of_sub_nonpos {c d_n gVal lam_n : ℝ}
    (h : -lam_n - c * (d_n - gVal) ≤ 0) :
    normalComplFun c d_n gVal lam_n = lam_n := by
  rw [normalComplFun_def, max_eq_left h, add_zero]

/-- Active (closed-contact) branch of `normalComplFun`: when $0 \le -\lambda_n - c(d_n - g)$,
the complementarity residual reduces to $-c(d_n - g)$. -/
theorem normalComplFun_of_sub_nonneg {c d_n gVal lam_n : ℝ}
    (h : 0 ≤ -lam_n - c * (d_n - gVal)) :
    normalComplFun c d_n gVal lam_n = -c * (d_n - gVal) := by
  rw [normalComplFun_def, max_eq_right h]; ring

/-- Max-function identity $\mathcal{C}_n = \max(\lambda_n, -c(d_n - g))$ for `normalComplFun`. -/
theorem normalComplFun_eq_max (c d_n gVal lam_n : ℝ) :
    normalComplFun c d_n gVal lam_n = max lam_n (-c * (d_n - gVal)) := by
  rcases le_total (-lam_n - c * (d_n - gVal)) 0 with h | h
  · rw [normalComplFun_of_sub_nonpos h, max_eq_left (by linarith)]
  · rw [normalComplFun_of_sub_nonneg h, max_eq_right (by linarith)]

/-- Fixed-point residual representation of `normalComplFun` via `normalReturnMap` and
`trialNormalTraction`. -/
theorem normalComplFun_eq_sub_normalReturnMap (c d_n gVal lam_n : ℝ) :
    normalComplFun c d_n gVal lam_n =
      lam_n - normalReturnMap (trialNormalTraction c d_n gVal lam_n) := by
  rw [← regNormalComplFun_self, regNormalComplFun_eq_sub_normalReturnMapMax,
    normalReturnMapMax_eq_normalReturnMap]

/-- Every state satisfying `IsNonpenetrating` annihilates `normalComplFun` for any $c \ge 0$. -/
theorem IsNonpenetrating.normalComplFun_eq_zero {c d_n gVal lam_n : ℝ}
    (hc : 0 ≤ c) (h : IsNonpenetrating d_n gVal lam_n) :
    normalComplFun c d_n gVal lam_n = 0 := by
  rw [isNonpenetrating_iff] at h
  obtain ⟨hgap, hlam, hcomp⟩ := h
  rw [normalComplFun_eq_max]
  rcases mul_eq_zero.mp hcomp with rfl | hgap0
  · exact max_eq_left (by nlinarith)
  · rw [hgap0, mul_zero]
    exact max_eq_right hlam

/-- Exact equivalence between `normalComplFun c d_n gVal lam_n = 0` and Signorini nonpenetration
`IsNonpenetrating d_n gVal lam_n` for every augmentation parameter $c > 0$. -/
theorem normalComplFun_eq_zero_iff_isNonpenetrating {c : ℝ} (hc : 0 < c)
    (d_n gVal lam_n : ℝ) :
    normalComplFun c d_n gVal lam_n = 0 ↔ IsNonpenetrating d_n gVal lam_n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.normalComplFun_eq_zero hc.le⟩
  rw [normalComplFun_eq_max] at h
  have hlam : lam_n ≤ 0 := by linarith [le_max_left lam_n (-c * (d_n - gVal))]
  have hneg : -c * (d_n - gVal) ≤ 0 := by linarith [le_max_right lam_n (-c * (d_n - gVal))]
  have hgap : 0 ≤ d_n - gVal := by nlinarith
  rw [isNonpenetrating_iff]
  refine ⟨hgap, hlam, ?_⟩
  rcases le_total (-c * (d_n - gVal)) lam_n with hle | hle
  · have hlam0 : lam_n = 0 := by rw [max_eq_left hle] at h; exact h
    rw [hlam0, zero_mul]
  · have hgap0 : d_n - gVal = 0 := by
      rw [max_eq_right hle] at h
      rcases mul_eq_zero.mp h with hc0 | hd0
      · linarith
      · exact hd0
    rw [hgap0, mul_zero]

/-- Sharpness at $c = 0$: interpenetration $d_n = -1 < 0 = g$ with $\lambda_n = 0$ satisfies
`normalComplFun 0 (-1) 0 0 = 0` while violating `IsNonpenetrating (-1) 0 0`. -/
theorem normalComplFun_zero_aug_counterexample :
    normalComplFun 0 (-1) 0 0 = 0 ∧ ¬IsNonpenetrating (-1) 0 0 := by
  refine ⟨?_, ?_⟩
  · rw [normalComplFun_def]; simp
  · rw [isNonpenetrating_iff]; norm_num

/-- Sharpness at $c < 0$: the strictly open traction-free state $(d_n, g, \lambda_n) = (1, 0, 0)$
satisfies `IsNonpenetrating 1 0 0` while `normalComplFun c 1 0 0 ≠ 0`. -/
theorem normalComplFun_neg_aug_counterexample {c : ℝ} (hc : c < 0) :
    IsNonpenetrating 1 0 0 ∧ normalComplFun c 1 0 0 ≠ 0 := by
  refine ⟨by rw [isNonpenetrating_iff]; norm_num, ?_⟩
  rw [normalComplFun_eq_max, sub_zero, mul_one, max_eq_right (by linarith)]
  linarith

/-- Universal equivalence between `normalComplFun c = 0` and `IsNonpenetrating` holds if and only
if the augmentation parameter satisfies $c > 0$. -/
theorem forall_normalComplFun_eq_zero_iff_isNonpenetrating_iff {c : ℝ} :
    (∀ d_n gVal lam_n : ℝ, normalComplFun c d_n gVal lam_n = 0 ↔
      IsNonpenetrating d_n gVal lam_n) ↔ 0 < c := by
  refine ⟨fun hall ↦ ?_, fun hc d_n gVal lam_n ↦
    normalComplFun_eq_zero_iff_isNonpenetrating hc d_n gVal lam_n⟩
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · obtain ⟨hnp, hne⟩ := normalComplFun_neg_aug_counterexample hlt
    exact absurd ((hall 1 0 0).mpr hnp) hne
  · obtain ⟨hz, hnot⟩ := normalComplFun_zero_aug_counterexample
    exact absurd ((hall (-1) 0 0).mp hz) hnot
  · exact hgt

/-- Augmentation-parameter invariance of the normal complementarity root condition across all
$c_1 > 0$ and $c_2 > 0$. -/
theorem normalComplFun_eq_zero_iff_normalComplFun_eq_zero {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (d_n gVal lam_n : ℝ) :
    normalComplFun c₁ d_n gVal lam_n = 0 ↔ normalComplFun c₂ d_n gVal lam_n = 0 := by
  rw [normalComplFun_eq_zero_iff_isNonpenetrating hc₁,
    normalComplFun_eq_zero_iff_isNonpenetrating hc₂]

/-- Invariance of the normal complementarity zero set across positive augmentation parameters. -/
theorem setOf_normalComplFun_eq_zero_eq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    {p : ℝ × ℝ × ℝ | normalComplFun c₁ p.1 p.2.1 p.2.2 = 0} =
      {p : ℝ × ℝ × ℝ | normalComplFun c₂ p.1 p.2.1 p.2.2 = 0} := by
  ext ⟨d_n, gVal, lam_n⟩
  exact normalComplFun_eq_zero_iff_normalComplFun_eq_zero hc₁ hc₂ d_n gVal lam_n

end NormalComplementarity

/-! ### 2. Tangential and Full-System Complementarity Exactness -/

section TangentialAndFullComplementarity

/-- Stick-branch reduction of `tangentialComplFun` when $b = -\mu \lambda_n \ne 0$ and
$\|\bm{\lambda}_\tau + c \bm{v}_\tau\| \le b$: the residual simplifies to $(b c) \bm{v}_\tau$. -/
theorem tangentialComplFun_of_norm_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {μ c lam_n : ℝ} {lam_tau v_tau : E} (hb : frictionBound μ lam_n ≠ 0)
    (hstick : ‖lam_tau + c • v_tau‖ ≤ frictionBound μ lam_n) :
    tangentialComplFun μ c lam_n lam_tau v_tau = (frictionBound μ lam_n * c) • v_tau := by
  rw [tangentialComplFun_of_frictionBound_ne_zero hb, max_eq_left hstick, smul_add,
    add_sub_cancel_left, smul_smul]

/-- Slip-branch reduction of `tangentialComplFun` when $b = -\mu \lambda_n \ne 0$ and
$b \le \|\bm{\lambda}_\tau + c \bm{v}_\tau\|$: the residual simplifies to
$b(\bm{\lambda}_\tau + c \bm{v}_\tau) - \|\bm{\lambda}_\tau + c \bm{v}_\tau\| \bm{\lambda}_\tau$. -/
theorem tangentialComplFun_of_le_norm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {μ c lam_n : ℝ} {lam_tau v_tau : E} (hb : frictionBound μ lam_n ≠ 0)
    (hslip : frictionBound μ lam_n ≤ ‖lam_tau + c • v_tau‖) :
    tangentialComplFun μ c lam_n lam_tau v_tau =
      frictionBound μ lam_n • (lam_tau + c • v_tau) - ‖lam_tau + c • v_tau‖ • lam_tau := by
  rw [tangentialComplFun_of_frictionBound_ne_zero hb, max_eq_right hslip]

/-- Frictionless ($\mu = 0$) evaluation of `tangentialComplFun`. -/
@[simp, grind =] theorem tangentialComplFun_zero_friction {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (c lam_n : ℝ) (lam_tau v_tau : E) :
    tangentialComplFun 0 c lam_n lam_tau v_tau = lam_tau :=
  tangentialComplFun_of_frictionBound_eq_zero (frictionBound_zero_left lam_n) c lam_tau v_tau

/-- Frictionless ($\mu = 0$) specialization: `tangentialComplFun 0 c lam_n lam_tau v_tau = 0` is
equivalent to vanishing tangential traction $\bm{\lambda}_\tau = 0$. -/
theorem tangentialComplFun_zero_friction_eq_zero_iff {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (c lam_n : ℝ) (lam_tau v_tau : E) :
    tangentialComplFun 0 c lam_n lam_tau v_tau = 0 ↔ lam_tau = 0 := by
  rw [tangentialComplFun_zero_friction]

/-- Coupled frictionless ($\mu = 0$) contact characterization for $c > 0$. -/
theorem normalComplFun_and_tangentialComplFun_zero_friction_eq_zero_iff {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] {c : ℝ} (hc : 0 < c)
    (d_n gVal lam_n : ℝ) (lam_tau v_tau : E) :
    (normalComplFun c d_n gVal lam_n = 0 ∧ tangentialComplFun 0 c lam_n lam_tau v_tau = 0) ↔
      (IsNonpenetrating d_n gVal lam_n ∧ lam_tau = 0) := by
  rw [normalComplFun_eq_zero_iff_isNonpenetrating hc, tangentialComplFun_zero_friction_eq_zero_iff]

/-- Exact equivalence between `tangentialComplFun μ c lam_n lam_tau v_tau = 0` and the Coulomb
friction law `IsCoulombFriction μ lam_n lam_tau v_tau` on any real normed space for $\mu > 0$,
$c > 0$, and compressive/zero normal traction $\lambda_n \le 0$. -/
theorem tangentialComplFun_eq_zero_iff_isCoulombFriction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hlam : lam_n ≤ 0) (lam_tau v_tau : E) :
    tangentialComplFun μ c lam_n lam_tau v_tau = 0 ↔ IsCoulombFriction μ lam_n lam_tau v_tau := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_neg
  · rw [tangentialComplFun_zero_normal, isCoulombFriction_zero_normal_iff]
  · have hb_pos : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam_neg
    set b := frictionBound μ lam_n with hb_eq
    have hb_def : b = -μ * lam_n := by rw [hb_eq, frictionBound_def]
    constructor
    · intro h0
      rw [isCoulombFriction_iff]
      refine ⟨fun h ↦ absurd h hlam_neg.ne, fun _ ↦ ?_⟩
      rw [← hb_def]
      rcases le_or_gt ‖lam_tau + c • v_tau‖ b with hstick | hslip
      · have hv0 : v_tau = 0 := by
          rw [tangentialComplFun_of_norm_le hb_pos.ne' hstick, smul_eq_zero] at h0
          exact h0.resolve_left (mul_ne_zero hb_pos.ne' hc.ne')
        have hlt_le : ‖lam_tau‖ ≤ b := by simpa [hv0] using hstick
        exact ⟨hlt_le, fun _ ↦ hv0, fun _ ↦ ⟨0, le_rfl, by simp [hv0]⟩⟩
      · rw [tangentialComplFun_of_le_norm hb_pos.ne' hslip.le, sub_eq_zero] at h0
        set w := lam_tau + c • v_tau
        have hw_pos : 0 < ‖w‖ := hb_pos.trans hslip
        have hlam_eq : lam_tau = (b / ‖w‖) • w := by
          calc lam_tau = ‖w‖⁻¹ • (‖w‖ • lam_tau) := by
                rw [inv_smul_smul₀ hw_pos.ne']
            _ = ‖w‖⁻¹ • (b • w) := by rw [h0]
            _ = (b / ‖w‖) • w := by rw [smul_smul, inv_mul_eq_div]
        have hnorm_eq : ‖lam_tau‖ = b := by
          rw [hlam_eq, norm_smul, Real.norm_of_nonneg (div_nonneg hb_pos.le hw_pos.le),
            div_mul_cancel₀ b hw_pos.ne']
        have hbc_v : (b * c) • v_tau = (‖w‖ - b) • lam_tau := by
          calc (b * c) • v_tau = b • (lam_tau + c • v_tau) - b • lam_tau := by
                rw [smul_add, add_sub_cancel_left, smul_smul]
            _ = ‖w‖ • lam_tau - b • lam_tau := by rw [h0]
            _ = (‖w‖ - b) • lam_tau := (sub_smul ‖w‖ b lam_tau).symm
        refine ⟨hnorm_eq.le, fun hlt ↦ absurd hnorm_eq hlt.ne, fun _ ↦ ?_⟩
        refine ⟨(‖w‖ - b) / (b * c),
          div_nonneg (sub_nonneg.mpr hslip.le) (mul_pos hb_pos hc).le, ?_⟩
        calc v_tau = (b * c)⁻¹ • ((b * c) • v_tau) := by
              rw [inv_smul_smul₀ (mul_ne_zero hb_pos.ne' hc.ne')]
          _ = (b * c)⁻¹ • ((‖w‖ - b) • lam_tau) := by rw [hbc_v]
          _ = ((‖w‖ - b) / (b * c)) • lam_tau := by rw [smul_smul, inv_mul_eq_div]
    · intro hcf
      rw [isCoulombFriction_iff] at hcf
      obtain ⟨hle, hstick, hslip⟩ := hcf.2 hlam_neg.ne
      rw [← hb_def] at hle hstick hslip
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hv0 : v_tau = 0 := hstick hlt
        rw [hv0, tangentialComplFun_of_norm_le hb_pos.ne' (by simpa using hlt.le), smul_zero]
      · obtain ⟨ζ, hζ, rfl⟩ := hslip heq
        have h1pos : 0 ≤ 1 + c * ζ := by nlinarith
        have hw_eq : lam_tau + c • (ζ • lam_tau) = (1 + c * ζ) • lam_tau := by
          rw [smul_smul, add_smul, one_smul]
        have hnorm_w : ‖lam_tau + c • (ζ • lam_tau)‖ = (1 + c * ζ) * b := by
          rw [hw_eq, norm_smul, Real.norm_of_nonneg h1pos, heq]
        have hb_le_w : b ≤ ‖lam_tau + c • (ζ • lam_tau)‖ := by
          rw [hnorm_w]
          exact le_mul_of_one_le_left hb_pos.le (le_add_of_nonneg_right (mul_nonneg hc.le hζ))
        rw [tangentialComplFun_of_le_norm hb_pos.ne' hb_le_w, hnorm_w, hw_eq, smul_smul,
          mul_comm b (1 + c * ζ), sub_self]

/-- Augmentation-parameter invariance of `tangentialComplFun = 0` across $c_1 > 0$ and $c_2 > 0$
whenever $\mu \ge 0$ and $\lambda_n \le 0$. -/
theorem tangentialComplFun_eq_zero_iff_tangentialComplFun_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c₁ c₂ lam_n : ℝ}
    (hμ : 0 ≤ μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlam : lam_n ≤ 0) (lam_tau v_tau : E) :
    tangentialComplFun μ c₁ lam_n lam_tau v_tau = 0 ↔
      tangentialComplFun μ c₂ lam_n lam_tau v_tau = 0 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp
  · rw [tangentialComplFun_eq_zero_iff_isCoulombFriction hμ_pos hc₁ hlam,
      tangentialComplFun_eq_zero_iff_isCoulombFriction hμ_pos hc₂ hlam]

/-- Coupled normal and tangential complementarity exactness with independent positive augmentation
parameters $c_n > 0$ and $c_\tau > 0$ (discharging $\lambda_n \le 0$ from normal complementarity).
-/
theorem normalComplFun_and_tangentialComplFun_eq_zero_iff_of_two_aug {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c_n c_tau : ℝ}
    (hμ : 0 < μ) (hcn : 0 < c_n) (hct : 0 < c_tau) (d_n gVal lam_n : ℝ) (lam_tau v_tau : E) :
    (normalComplFun c_n d_n gVal lam_n = 0 ∧
      tangentialComplFun μ c_tau lam_n lam_tau v_tau = 0) ↔
      (IsNonpenetrating d_n gVal lam_n ∧ IsCoulombFriction μ lam_n lam_tau v_tau) := by
  rw [normalComplFun_eq_zero_iff_isNonpenetrating hcn]
  exact and_congr_right fun hnp ↦ tangentialComplFun_eq_zero_iff_isCoulombFriction hμ hct
    ((isNonpenetrating_iff d_n gVal lam_n).mp hnp).2.1 lam_tau v_tau

/-- Coupled normal and tangential complementarity exactness for $\mu > 0$ and $c > 0$, discharging
$\lambda_n \le 0$ automatically. -/
theorem normalComplFun_and_tangentialComplFun_eq_zero_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (d_n gVal lam_n : ℝ) (lam_tau v_tau : E) :
    (normalComplFun c d_n gVal lam_n = 0 ∧ tangentialComplFun μ c lam_n lam_tau v_tau = 0) ↔
      (IsNonpenetrating d_n gVal lam_n ∧ IsCoulombFriction μ lam_n lam_tau v_tau) :=
  normalComplFun_and_tangentialComplFun_eq_zero_iff_of_two_aug hμ hc hc d_n gVal lam_n lam_tau v_tau

/-- Exact equivalence between a zero of `fullSystemResidual` and simultaneous satisfaction of the
bulk/interface conservation residual $G(x) = 0$, Signorini nonpenetration, and Coulomb friction
for $\mu > 0$ and $c > 0$. -/
theorem fullSystemResidual_eq_zero_iff_contact {X GOut E : Type*} [Zero GOut]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : X → GOut) (d_n gVal lam_n : X → ℝ) (lam_tau v_tau : X → E)
    {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) (x : X) :
    fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c x = 0 ↔
      G x = 0 ∧ IsNonpenetrating (d_n x) (gVal x) (lam_n x) ∧
        IsCoulombFriction μ (lam_n x) (lam_tau x) (v_tau x) := by
  rw [fullSystemResidual_eq_zero_iff, normalComplFun_and_tangentialComplFun_eq_zero_iff hμ hc]

/-- Pointwise invariance of `fullSystemResidual = 0` across positive augmentation parameters
$c_1 > 0$ and $c_2 > 0$ for $\mu > 0$. -/
theorem fullSystemResidual_eq_zero_iff_fullSystemResidual_eq_zero {X GOut E : Type*} [Zero GOut]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : X → GOut) (d_n gVal lam_n : X → ℝ) (lam_tau v_tau : X → E)
    {μ c₁ c₂ : ℝ} (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : X) :
    fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c₁ x = 0 ↔
      fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c₂ x = 0 := by
  rw [fullSystemResidual_eq_zero_iff_contact G d_n gVal lam_n lam_tau v_tau hμ hc₁,
    fullSystemResidual_eq_zero_iff_contact G d_n gVal lam_n lam_tau v_tau hμ hc₂]

/-- Exact independence of the solution set of `fullSystemResidual` from the augmentation parameter
$c > 0$ (for $\mu > 0$). -/
theorem setOf_fullSystemResidual_eq_zero_eq {X GOut E : Type*} [Zero GOut]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : X → GOut) (d_n gVal lam_n : X → ℝ) (lam_tau v_tau : X → E)
    {μ c₁ c₂ : ℝ} (hμ : 0 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    {x : X | fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c₁ x = 0} =
      {x : X | fullSystemResidual G d_n gVal lam_n lam_tau v_tau μ c₂ x = 0} := by
  ext x
  exact fullSystemResidual_eq_zero_iff_fullSystemResidual_eq_zero G d_n gVal lam_n lam_tau v_tau
    hμ hc₁ hc₂ x

end TangentialAndFullComplementarity

/-! ### 3. Lipschitz Continuity, a.e. Differentiability, and Clarke Generalized Jacobians -/

section ClarkeGeneralizedJacobians

private lemma tendsto_inv_add_one_atTop :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma inv_add_one_pos_nat (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  constructor
  · have h1 : a₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_max_left a₁ b₁, neg_abs_le (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have h2 : b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_max_right a₁ b₁, neg_abs_le (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [max_le h1 h2]
  · have h1 : a₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_max_left a₂ b₂, le_abs_self (a₁ - a₂), le_max_left |a₁ - a₂| |b₁ - b₂|]
    have h2 : b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| := by
      linarith [le_max_right a₂ b₂, le_abs_self (b₁ - b₂), le_max_right |a₁ - a₂| |b₁ - b₂|]
    linarith [max_le h1 h2]

private lemma fst_norm_le_of_L2 {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (x : WithLp 2 (α × β)) :
    ‖(WithLp.ofLp x).1‖ ≤ ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.ofLp_fst]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

private lemma snd_norm_le_of_L2 {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (x : WithLp 2 (α × β)) :
    ‖(WithLp.ofLp x).2‖ ≤ ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.ofLp_snd]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- Two-dimensional coordinate representation of `normalComplFun` on `WithLp 2 (ℝ × ℝ)` mapping
$(d_{\mathrm{eff}}, \lambda_n) = (d_n - g, \lambda_n)$ to
$\lambda_n + \max(0, -\lambda_n - c d_{\mathrm{eff}})$. -/
def normalComplPair (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  normalComplFun c (WithLp.ofLp z).1 0 (WithLp.ofLp z).2

theorem normalComplPair_def (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    normalComplPair c z = normalComplFun c (WithLp.ofLp z).1 0 (WithLp.ofLp z).2 := rfl

@[simp, grind =] theorem normalComplPair_apply (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    normalComplPair c z =
      (WithLp.ofLp z).2 + max 0 (-(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1) := by
  rw [normalComplPair_def, normalComplFun_def, sub_zero]

/-- Shift-invariance factorization expressing `normalComplFun` through `normalComplPair`. -/
theorem normalComplFun_eq_normalComplPair (c d_n gVal lam_n : ℝ) :
    normalComplFun c d_n gVal lam_n = normalComplPair c (WithLp.toLp 2 (d_n - gVal, lam_n)) := by
  rw [normalComplPair_apply, normalComplFun_def]

/-- Inactive-branch Jacobian $(h_d, h_\lambda) \mapsto h_\lambda$ of `normalComplPair`. -/
def inactiveNormalJacCLM : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ

theorem inactiveNormalJacCLM_def :
    inactiveNormalJacCLM = WithLp.sndL 2 ℝ ℝ ℝ := rfl

@[simp, grind =] theorem inactiveNormalJacCLM_apply (h : WithLp 2 (ℝ × ℝ)) :
    inactiveNormalJacCLM h = (WithLp.ofLp h).2 := rfl

/-- Active-branch Jacobian $(h_d, h_\lambda) \mapsto -c h_d$ of `normalComplPair`. -/
def activeNormalJacCLM (c : ℝ) : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  (-c) • WithLp.fstL 2 ℝ ℝ ℝ

theorem activeNormalJacCLM_def (c : ℝ) :
    activeNormalJacCLM c = (-c) • WithLp.fstL 2 ℝ ℝ ℝ := rfl

@[simp, grind =] theorem activeNormalJacCLM_apply (c : ℝ) (h : WithLp 2 (ℝ × ℝ)) :
    activeNormalJacCLM c h = -c * (WithLp.ofLp h).1 := by
  rw [activeNormalJacCLM_def]; simp

/-- Distinctness of the active and inactive normal branch Jacobians for every $c \in \mathbb{R}$. -/
theorem activeNormalJacCLM_ne_inactiveNormalJacCLM (c : ℝ) :
    activeNormalJacCLM c ≠ inactiveNormalJacCLM := by
  intro h
  have heval := DFunLike.congr_fun h (WithLp.toLp 2 (0, 1))
  simp at heval

/-- Pointwise representation of `normalComplPair c` as the maximum of `inactiveNormalJacCLM` and
`activeNormalJacCLM c`. -/
theorem normalComplPair_eq_max_jacCLM (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    normalComplPair c z = max (inactiveNormalJacCLM z) (activeNormalJacCLM c z) := by
  rw [normalComplPair_def, normalComplFun_eq_max, sub_zero, inactiveNormalJacCLM_apply,
    activeNormalJacCLM_apply]

/-- Global $\max(1, |c|)$-Lipschitz continuity of `normalComplPair c` on `WithLp 2 (ℝ × ℝ)`. -/
theorem lipschitzWith_normalComplPair (c : ℝ) :
    LipschitzWith (max 1 ‖c‖₊) (normalComplPair c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq, normalComplPair_eq_max_jacCLM, normalComplPair_eq_max_jacCLM]
  have hmax := abs_max_sub_max_le (inactiveNormalJacCLM z) (activeNormalJacCLM c z)
    (inactiveNormalJacCLM w) (activeNormalJacCLM c w)
  have h1 : |inactiveNormalJacCLM z - inactiveNormalJacCLM w| ≤
      (max 1 ‖c‖₊ : ℝ≥0) * dist z w := by
    have hsnd : |inactiveNormalJacCLM (z - w)| ≤ ‖z - w‖ := by
      simpa [Real.norm_eq_abs] using snd_norm_le_of_L2 (z - w)
    have hk : (1 : ℝ) ≤ (max 1 ‖c‖₊ : ℝ≥0) := by exact_mod_cast le_max_left 1 ‖c‖₊
    rw [← map_sub, dist_eq_norm]
    exact hsnd.trans (by nlinarith [norm_nonneg (z - w)])
  have h2 : |activeNormalJacCLM c z - activeNormalJacCLM c w| ≤
      (max 1 ‖c‖₊ : ℝ≥0) * dist z w := by
    have hfst : |(WithLp.ofLp (z - w)).1| ≤ ‖z - w‖ := by
      simpa [Real.norm_eq_abs] using fst_norm_le_of_L2 (z - w)
    have hk : |c| ≤ (max 1 ‖c‖₊ : ℝ≥0) := by simp [coe_nnNorm, Real.norm_eq_abs]
    have hact : |activeNormalJacCLM c (z - w)| = |c| * |(WithLp.ofLp (z - w)).1| := by
      rw [activeNormalJacCLM_apply, abs_mul, abs_neg]
    rw [← map_sub, hact, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hfst (abs_nonneg c)).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg (z - w)))
  exact hmax.trans (max_le h1 h2)

/-- Lebesgue almost-everywhere Fréchet differentiability of `normalComplPair c` on
`WithLp 2 (ℝ × ℝ)` deduced from Rademacher's theorem. -/
theorem ae_differentiableAt_normalComplPair (c : ℝ) :
    ∀ᵐ z ∂MeasureTheory.volume, DifferentiableAt ℝ (normalComplPair c) z := by
  have hloc : LocallyLipschitzOn Set.univ (normalComplPair c) :=
    (lipschitzWith_normalComplPair c).locallyLipschitz.locallyLipschitzOn
  filter_upwards [hloc.ae_differentiableAt_of_mem (μ := MeasureTheory.volume) isOpen_univ]
    with z hz
  exact hz trivial

/-- Nonemptiness of the Clarke generalized Jacobian of `normalComplPair c` at every point. -/
theorem nonempty_clarkeJacobian_normalComplPair (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    (VariationalAnalysis.clarkeJacobian (normalComplPair c) z).Nonempty :=
  VariationalAnalysis.nonempty_clarkeJacobian univ_mem
    (lipschitzWith_normalComplPair c).lipschitzOnWith

/-- Compactness of the Clarke generalized Jacobian of `normalComplPair c` at every point. -/
theorem isCompact_clarkeJacobian_normalComplPair (c : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    IsCompact (VariationalAnalysis.clarkeJacobian (normalComplPair c) z) :=
  VariationalAnalysis.isCompact_clarkeJacobian univ_mem
    (lipschitzWith_normalComplPair c).lipschitzOnWith

/-- Strict Fréchet differentiability of `normalComplPair c` on the strict inactive (open) region
$-z_2 - c z_1 < 0$ with derivative `inactiveNormalJacCLM`. -/
theorem hasStrictFDerivAt_normalComplPair_of_sub_neg {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 < 0) :
    HasStrictFDerivAt (normalComplPair c) inactiveNormalJacCLM z := by
  have hopen : IsOpen {w : WithLp 2 (ℝ × ℝ) | -(WithLp.ofLp w).2 - c * (WithLp.ofLp w).1 < 0} :=
    isOpen_lt ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.neg.sub
      (continuous_const.mul (WithLp.fstL 2 ℝ ℝ ℝ).continuous)) continuous_const
  have hev : normalComplPair c =ᶠ[𝓝 z] inactiveNormalJacCLM :=
    Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw ↦ by
      change normalComplPair c w = inactiveNormalJacCLM w
      have hw' : -(WithLp.ofLp w).2 - c * (WithLp.ofLp w).1 ≤ 0 := (Set.mem_ofPred.mp hw).le
      rw [normalComplPair_def, normalComplFun_of_sub_nonpos (by simpa [sub_zero] using hw'),
        inactiveNormalJacCLM_apply]
  exact inactiveNormalJacCLM.hasStrictFDerivAt.congr_of_eventuallyEq hev.symm

/-- Bouligand limiting Jacobian of `normalComplPair c` on the strict inactive region
$-z_2 - c z_1 < 0$. -/
theorem bouligandJacobian_normalComplPair_of_sub_neg {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 < 0) :
    VariationalAnalysis.bouligandJacobian (normalComplPair c) z = {inactiveNormalJacCLM} :=
  (hasStrictFDerivAt_normalComplPair_of_sub_neg hz).bouligandJacobian_eq_singleton

/-- Clarke generalized Jacobian of `normalComplPair c` on the strict inactive region
$-z_2 - c z_1 < 0$. -/
theorem clarkeJacobian_normalComplPair_of_sub_neg {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 < 0) :
    VariationalAnalysis.clarkeJacobian (normalComplPair c) z = {inactiveNormalJacCLM} :=
  (hasStrictFDerivAt_normalComplPair_of_sub_neg hz).clarkeJacobian_eq_singleton

/-- Strict Fréchet differentiability of `normalComplPair c` on the strict active (contact) region
$0 < -z_2 - c z_1$ with derivative `activeNormalJacCLM c`. -/
theorem hasStrictFDerivAt_normalComplPair_of_sub_pos {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1) :
    HasStrictFDerivAt (normalComplPair c) (activeNormalJacCLM c) z := by
  have hopen : IsOpen {w : WithLp 2 (ℝ × ℝ) | 0 < -(WithLp.ofLp w).2 - c * (WithLp.ofLp w).1} :=
    isOpen_lt continuous_const ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.neg.sub
      (continuous_const.mul (WithLp.fstL 2 ℝ ℝ ℝ).continuous))
  have hev : normalComplPair c =ᶠ[𝓝 z] activeNormalJacCLM c :=
    Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw ↦ by
      change normalComplPair c w = activeNormalJacCLM c w
      have hw' : 0 ≤ -(WithLp.ofLp w).2 - c * (WithLp.ofLp w).1 := (Set.mem_ofPred.mp hw).le
      rw [normalComplPair_def, normalComplFun_of_sub_nonneg (by simpa [sub_zero] using hw'),
        sub_zero, activeNormalJacCLM_apply]
  exact (activeNormalJacCLM c).hasStrictFDerivAt.congr_of_eventuallyEq hev.symm

/-- Bouligand limiting Jacobian of `normalComplPair c` on the strict active region
$0 < -z_2 - c z_1$. -/
theorem bouligandJacobian_normalComplPair_of_sub_pos {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1) :
    VariationalAnalysis.bouligandJacobian (normalComplPair c) z = {activeNormalJacCLM c} :=
  (hasStrictFDerivAt_normalComplPair_of_sub_pos hz).bouligandJacobian_eq_singleton

/-- Clarke generalized Jacobian of `normalComplPair c` on the strict active region
$0 < -z_2 - c z_1$. -/
theorem clarkeJacobian_normalComplPair_of_sub_pos {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1) :
    VariationalAnalysis.clarkeJacobian (normalComplPair c) z = {activeNormalJacCLM c} :=
  (hasStrictFDerivAt_normalComplPair_of_sub_pos hz).clarkeJacobian_eq_singleton

/-- Non-differentiability of `normalComplPair c` at every point on the kink line
$-z_2 - c z_1 = 0$. -/
theorem not_differentiableAt_normalComplPair_of_sub_eq_zero {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 = 0) :
    ¬DifferentiableAt ℝ (normalComplPair c) z := by
  intro hd
  let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ z + t • e₂) 0 :=
    (differentiableAt_id.smul_const e₂).const_add z
  have hd' : DifferentiableAt ℝ (normalComplPair c) (z + (0 : ℝ) • e₂) := by simpa using hd
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ normalComplPair c (z + t • e₂)) 0 := by
    change DifferentiableAt ℝ ((normalComplPair c) ∘ fun t : ℝ ↦ z + t • e₂) 0
    exact DifferentiableAt.comp (0 : ℝ) hd' hline
  have hg_lin : DifferentiableAt ℝ
      (fun t : ℝ ↦ (2 : ℝ) * (normalComplPair c (z + t • e₂) - (WithLp.ofLp z).2) - t) 0 :=
    ((hg.sub_const (WithLp.ofLp z).2).const_mul (2 : ℝ)).sub (differentiableAt_id (𝕜 := ℝ))
  have habs_eq : (fun t : ℝ ↦
      (2 : ℝ) * (normalComplPair c (z + t • e₂) - (WithLp.ofLp z).2) - t) = abs := by
    ext t
    rw [normalComplPair_apply]
    have hfst : (WithLp.ofLp (z + t • e₂)).1 = (WithLp.ofLp z).1 := by simp [e₂]
    have hsnd : (WithLp.ofLp (z + t • e₂)).2 = (WithLp.ofLp z).2 + t := by simp [e₂]
    rw [hfst, hsnd]
    have harg : -((WithLp.ofLp z).2 + t) - c * (WithLp.ofLp z).1 = -t := by linarith
    rw [harg]
    rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left (by linarith), abs_of_nonneg ht]; ring
    · rw [max_eq_right (by linarith), abs_of_neg ht]; ring
  exact not_differentiableAt_abs_zero (habs_eq ▸ hg_lin)

/-- Exact characterization of the Fréchet differentiability locus $\Omega_{\mathcal{C}_n}$ of
`normalComplPair c`. -/
theorem differentiableAt_normalComplPair_iff {c : ℝ} {z : WithLp 2 (ℝ × ℝ)} :
    DifferentiableAt ℝ (normalComplPair c) z ↔ -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 ≠ 0 := by
  refine ⟨fun hd heq ↦ not_differentiableAt_normalComplPair_of_sub_eq_zero heq hd, fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hasStrictFDerivAt_normalComplPair_of_sub_neg hlt).differentiableAt
  · exact (hasStrictFDerivAt_normalComplPair_of_sub_pos hgt).differentiableAt

/-- Exact two-point Bouligand limiting Jacobian of `normalComplPair c` along the kink hyperplane
$-z_2 - c z_1 = 0$. -/
theorem bouligandJacobian_normalComplPair_of_sub_eq_zero {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 = 0) :
    VariationalAnalysis.bouligandJacobian (normalComplPair c) z =
      {inactiveNormalJacCLM, activeNormalJacCLM c} := by
  let e₂ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
  ext M
  rw [VariationalAnalysis.mem_bouligandJacobian_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u, _, hud, huf⟩
    refine (isClosed_singleton.union isClosed_singleton).mem_of_tendsto huf (.of_forall fun k ↦ ?_)
    have hne : -(WithLp.ofLp (u k)).2 - c * (WithLp.ofLp (u k)).1 ≠ 0 :=
      differentiableAt_normalComplPair_iff.mp (hud k)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact .inl (hasStrictFDerivAt_normalComplPair_of_sub_neg hlt).hasFDerivAt.fderiv
    · exact .inr (hasStrictFDerivAt_normalComplPair_of_sub_pos hgt).hasFDerivAt.fderiv
  · rintro (rfl | rfl)
    · let u : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ z + ((k : ℝ) + 1)⁻¹ • e₂
      have hux : Tendsto u atTop (𝓝 z) := by
        simpa [u] using (tendsto_const_nhds (x := z)).add (tendsto_inv_add_one_atTop.smul_const e₂)
      have hneg (k : ℕ) : -(WithLp.ofLp (u k)).2 - c * (WithLp.ofLp (u k)).1 < 0 := by
        have h1 : (WithLp.ofLp (u k)).1 = (WithLp.ofLp z).1 := by simp [u, e₂]
        have h2 : (WithLp.ofLp (u k)).2 = (WithLp.ofLp z).2 + ((k : ℝ) + 1)⁻¹ := by simp [u, e₂]
        rw [h1, h2]
        linarith [inv_add_one_pos_nat k]
      exact ⟨u, hux,
        fun k ↦ (hasStrictFDerivAt_normalComplPair_of_sub_neg (hneg k)).differentiableAt,
        tendsto_const_nhds.congr fun k ↦
          (hasStrictFDerivAt_normalComplPair_of_sub_neg (hneg k)).hasFDerivAt.fderiv.symm⟩
    · let u : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ z - ((k : ℝ) + 1)⁻¹ • e₂
      have hux : Tendsto u atTop (𝓝 z) := by
        simpa [u] using (tendsto_const_nhds (x := z)).sub (tendsto_inv_add_one_atTop.smul_const e₂)
      have hpos (k : ℕ) : 0 < -(WithLp.ofLp (u k)).2 - c * (WithLp.ofLp (u k)).1 := by
        have h1 : (WithLp.ofLp (u k)).1 = (WithLp.ofLp z).1 := by simp [u, e₂]
        have h2 : (WithLp.ofLp (u k)).2 = (WithLp.ofLp z).2 - ((k : ℝ) + 1)⁻¹ := by simp [u, e₂]
        rw [h1, h2]
        linarith [inv_add_one_pos_nat k]
      exact ⟨u, hux,
        fun k ↦ (hasStrictFDerivAt_normalComplPair_of_sub_pos (hpos k)).differentiableAt,
        tendsto_const_nhds.congr fun k ↦
          (hasStrictFDerivAt_normalComplPair_of_sub_pos (hpos k)).hasFDerivAt.fderiv.symm⟩

/-- Exact convex-segment Clarke generalized Jacobian of `normalComplPair c` along the kink
hyperplane $-z_2 - c z_1 = 0$:
$\partial \mathcal{C}_n(z) = \{\theta \cdot \mathrm{activeNormalJacCLM}(c) +
(1 - \theta) \cdot \mathrm{inactiveNormalJacCLM} \mid \theta \in [0, 1]\}$. -/
theorem clarkeJacobian_normalComplPair_of_sub_eq_zero {c : ℝ} {z : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z).2 - c * (WithLp.ofLp z).1 = 0) :
    VariationalAnalysis.clarkeJacobian (normalComplPair c) z =
      {θ • activeNormalJacCLM c + (1 - θ) • inactiveNormalJacCLM | θ ∈ Set.Icc (0 : ℝ) 1} := by
  rw [VariationalAnalysis.clarkeJacobian_def, bouligandJacobian_normalComplPair_of_sub_eq_zero hz,
    convexHull_pair, segment_eq_image ℝ inactiveNormalJacCLM (activeNormalJacCLM c)]
  ext L
  simp only [mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  rw [add_comm]

/-! #### Hilbert-Space Tangential Complementarity Jacobians -/

/-- Coordinate pair map on `WithLp 2 (E × E)` sending $(\bm{\lambda}_\tau, \bm{v}_\tau)$ to
`tangentialComplFun μ c lam_n lam_tau v_tau`. -/
def tangentialComplPair {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c lam_n : ℝ) (z : WithLp 2 (E × E)) : E :=
  tangentialComplFun μ c lam_n (WithLp.ofLp z).1 (WithLp.ofLp z).2

theorem tangentialComplPair_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (μ c lam_n : ℝ) (z : WithLp 2 (E × E)) :
    tangentialComplPair μ c lam_n z =
      tangentialComplFun μ c lam_n (WithLp.ofLp z).1 (WithLp.ofLp z).2 := rfl

@[simp, grind =] theorem tangentialComplPair_apply {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] (μ c lam_n : ℝ) (lam_tau v_tau : E) :
    tangentialComplPair μ c lam_n (WithLp.toLp 2 (lam_tau, v_tau)) =
      tangentialComplFun μ c lam_n lam_tau v_tau := rfl

/-- Stick-branch Fréchet derivative $(d\bm{\lambda}_\tau, d\bm{v}_\tau) \mapsto (b c) d\bm{v}_\tau$
of `tangentialComplPair` at friction bound $b$ and augmentation parameter $c$. -/
def stickTangentialJacCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b c : ℝ) : WithLp 2 (E × E) →L[ℝ] E :=
  (b * c) • WithLp.sndL 2 ℝ E E

theorem stickTangentialJacCLM_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b c : ℝ) :
    stickTangentialJacCLM E b c = (b * c) • WithLp.sndL 2 ℝ E E := rfl

@[simp, grind =] theorem stickTangentialJacCLM_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b c : ℝ) (dz : WithLp 2 (E × E)) :
    stickTangentialJacCLM E b c dz = (b * c) • (WithLp.ofLp dz).2 := by
  rw [stickTangentialJacCLM_def]; simp

/-- Slip-branch radial Fréchet derivative of `tangentialComplPair` on a real inner product space,
mapping $(d\bm{\lambda}_\tau, d\bm{v}_\tau)$ to
$b(d\bm{\lambda}_\tau + c d\bm{v}_\tau) - \|\bm{w}\| d\bm{\lambda}_\tau -
\frac{\langle \bm{w}, d\bm{\lambda}_\tau + c d\bm{v}_\tau \rangle}{\|\bm{w}\|} \bm{\lambda}_\tau$
with $\bm{w} = \bm{\lambda}_\tau + c \bm{v}_\tau$. -/
def slipTangentialJacCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b c : ℝ) (lam_tau v_tau : E) : WithLp 2 (E × E) →L[ℝ] E :=
  let w := lam_tau + c • v_tau
  let W : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E + c • WithLp.sndL 2 ℝ E E
  b • W - (‖w‖ • WithLp.fstL 2 ℝ E E + (‖w‖⁻¹ • (innerSL ℝ w).comp W).smulRight lam_tau)

theorem slipTangentialJacCLM_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b c : ℝ) (lam_tau v_tau : E) :
    slipTangentialJacCLM b c lam_tau v_tau =
      let w := lam_tau + c • v_tau
      let W : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E + c • WithLp.sndL 2 ℝ E E
      b • W - (‖w‖ • WithLp.fstL 2 ℝ E E + (‖w‖⁻¹ • (innerSL ℝ w).comp W).smulRight lam_tau) :=
  rfl

@[simp, grind =] theorem slipTangentialJacCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b c : ℝ) (lam_tau v_tau : E) (dz : WithLp 2 (E × E)) :
    slipTangentialJacCLM b c lam_tau v_tau dz =
      b • ((WithLp.ofLp dz).1 + c • (WithLp.ofLp dz).2) -
        ‖lam_tau + c • v_tau‖ • (WithLp.ofLp dz).1 -
        (⟪lam_tau + c • v_tau, (WithLp.ofLp dz).1 + c • (WithLp.ofLp dz).2⟫_ℝ /
          ‖lam_tau + c • v_tau‖) • lam_tau := by
  rw [slipTangentialJacCLM_def]
  dsimp only
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd, smul_eq_mul, inv_mul_eq_div, sub_add_eq_sub_sub]

private lemma hasStrictFDerivAt_norm_innerProduct {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) :
    HasStrictFDerivAt (fun y : E ↦ ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hsqrt := (hasStrictFDerivAt_norm_sq w).sqrt hsq_ne
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  have hclm : (1 / (2 * √(‖w‖ ^ 2))) • (2 • innerSL ℝ w) = ‖w‖⁻¹ • innerSL ℝ w := by
    rw [Real.sqrt_sq hpos.le, two_smul]
    ext v
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  rwa [hfun, hclm] at hsqrt

/-- Strict Fréchet differentiability of `tangentialComplPair` in the strict stick open region
$\|\bm{\lambda}_\tau + c \bm{v}_\tau\| < -\mu \lambda_n$ ($\mu > 0$, $\lambda_n < 0$). -/
theorem hasStrictFDerivAt_tangentialComplPair_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hstick : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ < frictionBound μ lam_n) :
    HasStrictFDerivAt (tangentialComplPair μ c lam_n)
      (stickTangentialJacCLM E (frictionBound μ lam_n) c) z := by
  have hb : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam
  let W : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E + c • WithLp.sndL 2 ℝ E E
  have hopen : IsOpen {q : WithLp 2 (E × E) | ‖W q‖ < frictionBound μ lam_n} :=
    isOpen_lt W.continuous.norm continuous_const
  have hz_mem : z ∈ {q : WithLp 2 (E × E) | ‖W q‖ < frictionBound μ lam_n} := by
    simpa [W] using hstick
  have hev : tangentialComplPair μ c lam_n =ᶠ[𝓝 z]
      stickTangentialJacCLM E (frictionBound μ lam_n) c :=
    Filter.mem_of_superset (hopen.mem_nhds hz_mem) fun q hq ↦ by
      change tangentialComplPair μ c lam_n q = stickTangentialJacCLM E (frictionBound μ lam_n) c q
      rw [tangentialComplPair_def, tangentialComplFun_of_norm_le hb.ne' (by simpa [W] using hq.le),
        stickTangentialJacCLM_apply]
  exact (stickTangentialJacCLM E (frictionBound μ lam_n) c).hasStrictFDerivAt.congr_of_eventuallyEq
    hev.symm

/-- Singleton Bouligand limiting Jacobian of `tangentialComplPair` in the strict stick open set. -/
theorem bouligandJacobian_tangentialComplPair_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hstick : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ < frictionBound μ lam_n) :
    VariationalAnalysis.bouligandJacobian (tangentialComplPair μ c lam_n) z =
      {stickTangentialJacCLM E (frictionBound μ lam_n) c} :=
  (hasStrictFDerivAt_tangentialComplPair_of_norm_lt hμ hlam hstick).bouligandJacobian_eq_singleton

/-- Singleton Clarke generalized Jacobian of `tangentialComplPair` in the strict stick open set. -/
theorem clarkeJacobian_tangentialComplPair_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hstick : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ < frictionBound μ lam_n) :
    VariationalAnalysis.clarkeJacobian (tangentialComplPair μ c lam_n) z =
      {stickTangentialJacCLM E (frictionBound μ lam_n) c} :=
  (hasStrictFDerivAt_tangentialComplPair_of_norm_lt hμ hlam hstick).clarkeJacobian_eq_singleton

/-- Strict Fréchet differentiability of `tangentialComplPair` on a real inner product space in the
strict slip open region $-\mu \lambda_n < \|\bm{\lambda}_\tau + c \bm{v}_\tau\|$
($\mu > 0$, $\lambda_n < 0$). -/
theorem hasStrictFDerivAt_tangentialComplPair_of_lt_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hslip : frictionBound μ lam_n < ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖) :
    HasStrictFDerivAt (tangentialComplPair μ c lam_n)
      (slipTangentialJacCLM (frictionBound μ lam_n) c (WithLp.ofLp z).1 (WithLp.ofLp z).2) z := by
  have hb : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam
  set b := frictionBound μ lam_n
  let W : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E + c • WithLp.sndL 2 ℝ E E
  have hw_pos : 0 < ‖W z‖ := hb.trans (by simpa [W] using hslip)
  have hw_ne : W z ≠ 0 := norm_pos_iff.mp hw_pos
  have hnormW : HasStrictFDerivAt (fun q : WithLp 2 (E × E) ↦ ‖W q‖)
      (‖W z‖⁻¹ • (innerSL ℝ (W z)).comp W) z := by
    have hcomp := (hasStrictFDerivAt_norm_innerProduct hw_ne).comp z W.hasStrictFDerivAt
    simpa [ContinuousLinearMap.smul_comp] using hcomp
  have hprod : HasStrictFDerivAt
      (fun q : WithLp 2 (E × E) ↦ ‖W q‖ • WithLp.fstL 2 ℝ E E q)
      (‖W z‖ • WithLp.fstL 2 ℝ E E +
        (‖W z‖⁻¹ • (innerSL ℝ (W z)).comp W).smulRight (WithLp.fstL 2 ℝ E E z)) z :=
    hnormW.smul (WithLp.fstL 2 ℝ E E).hasStrictFDerivAt
  have hdiff : HasStrictFDerivAt
      (fun q : WithLp 2 (E × E) ↦ b • W q - ‖W q‖ • WithLp.fstL 2 ℝ E E q)
      (slipTangentialJacCLM b c (WithLp.ofLp z).1 (WithLp.ofLp z).2) z :=
    (b • W).hasStrictFDerivAt.sub hprod
  have hopen : IsOpen {q : WithLp 2 (E × E) | b < ‖W q‖} :=
    isOpen_lt continuous_const W.continuous.norm
  have hz_mem : z ∈ {q : WithLp 2 (E × E) | b < ‖W q‖} := by simpa [W] using hslip
  have hev : tangentialComplPair μ c lam_n =ᶠ[𝓝 z]
      fun q : WithLp 2 (E × E) ↦ b • W q - ‖W q‖ • WithLp.fstL 2 ℝ E E q :=
    Filter.mem_of_superset (hopen.mem_nhds hz_mem) fun q hq ↦ by
      change tangentialComplPair μ c lam_n q = b • W q - ‖W q‖ • WithLp.fstL 2 ℝ E E q
      rw [tangentialComplPair_def, tangentialComplFun_of_le_norm hb.ne' (by simpa [W] using hq.le)]
      simp [W, b]
  exact hdiff.congr_of_eventuallyEq hev.symm

/-- Singleton Bouligand limiting Jacobian of `tangentialComplPair` in the strict slip open set. -/
theorem bouligandJacobian_tangentialComplPair_of_lt_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hslip : frictionBound μ lam_n < ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖) :
    VariationalAnalysis.bouligandJacobian (tangentialComplPair μ c lam_n) z =
      {slipTangentialJacCLM (frictionBound μ lam_n) c (WithLp.ofLp z).1 (WithLp.ofLp z).2} :=
  (hasStrictFDerivAt_tangentialComplPair_of_lt_norm hμ hlam hslip).bouligandJacobian_eq_singleton

/-- Singleton Clarke generalized Jacobian of `tangentialComplPair` in the strict slip open set. -/
theorem clarkeJacobian_tangentialComplPair_of_lt_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (hslip : frictionBound μ lam_n < ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖) :
    VariationalAnalysis.clarkeJacobian (tangentialComplPair μ c lam_n) z =
      {slipTangentialJacCLM (frictionBound μ lam_n) c (WithLp.ofLp z).1 (WithLp.ofLp z).2} :=
  (hasStrictFDerivAt_tangentialComplPair_of_lt_norm hμ hlam hslip).clarkeJacobian_eq_singleton

/-- On the stick-slip transition sphere $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| = -\mu \lambda_n$
($\mu > 0$, $\lambda_n < 0$), `stickTangentialJacCLM` belongs to the Bouligand limiting Jacobian via
inward radial approach. -/
theorem stickTangentialJacCLM_mem_bouligandJacobian_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (heq : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ = frictionBound μ lam_n) :
    stickTangentialJacCLM E (frictionBound μ lam_n) c ∈
      VariationalAnalysis.bouligandJacobian (tangentialComplPair μ c lam_n) z := by
  have hb : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam
  let w : E := (WithLp.ofLp z).1 + c • (WithLp.ofLp z).2
  let d : WithLp 2 (E × E) := WithLp.toLp 2 (w, 0)
  let t : ℕ → ℝ := fun k ↦ (2 * ((k : ℝ) + 1))⁻¹
  let u : ℕ → WithLp 2 (E × E) := fun k ↦ z - t k • d
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_inv_add_one_atTop.const_mul (2⁻¹ : ℝ)
    simpa [t, mul_inv, mul_comm] using h
  have hux : Tendsto u atTop (𝓝 z) := by
    simpa [u] using (tendsto_const_nhds (x := z)).sub (ht0.smul_const d)
  have hlt (k : ℕ) : ‖(WithLp.ofLp (u k)).1 + c • (WithLp.ofLp (u k)).2‖ <
      frictionBound μ lam_n := by
    have htk_pos : 0 < t k := by positivity
    have htk_lt : t k < 1 := by
      have hden : (1 : ℝ) < 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact inv_lt_one_of_one_lt₀ hden
    have hw_k : (WithLp.ofLp (u k)).1 + c • (WithLp.ofLp (u k)).2 = (1 - t k) • w := by
      simp only [u, d, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero]
      rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_right_comm]
    rw [hw_k, norm_smul, Real.norm_of_nonneg (by linarith), heq]
    nlinarith
  rw [VariationalAnalysis.mem_bouligandJacobian_iff]
  exact ⟨u, hux, fun k ↦
      (hasStrictFDerivAt_tangentialComplPair_of_norm_lt hμ hlam (hlt k)).differentiableAt,
    tendsto_const_nhds.congr fun k ↦
      (hasStrictFDerivAt_tangentialComplPair_of_norm_lt hμ hlam (hlt k)).hasFDerivAt.fderiv.symm⟩

/-- On the stick-slip transition sphere $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| = -\mu \lambda_n$,
`stickTangentialJacCLM` is a valid Clarke generalized Jacobian element. -/
theorem stickTangentialJacCLM_mem_clarkeJacobian_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (heq : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ = frictionBound μ lam_n) :
    stickTangentialJacCLM E (frictionBound μ lam_n) c ∈
      VariationalAnalysis.clarkeJacobian (tangentialComplPair μ c lam_n) z :=
  VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _
    (stickTangentialJacCLM_mem_bouligandJacobian_of_norm_eq hμ hlam heq)

/-- On the stick-slip transition sphere $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| = -\mu \lambda_n$
($\mu > 0$, $\lambda_n < 0$), `slipTangentialJacCLM` belongs to the Bouligand limiting Jacobian via
outward radial approach. -/
theorem slipTangentialJacCLM_mem_bouligandJacobian_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (heq : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ = frictionBound μ lam_n) :
    slipTangentialJacCLM (frictionBound μ lam_n) c (WithLp.ofLp z).1 (WithLp.ofLp z).2 ∈
      VariationalAnalysis.bouligandJacobian (tangentialComplPair μ c lam_n) z := by
  have hb : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam
  set b := frictionBound μ lam_n
  set lam_tau := (WithLp.ofLp z).1
  set v_tau := (WithLp.ofLp z).2
  set w : E := lam_tau + c • v_tau
  have hw_pos : 0 < ‖w‖ := by rwa [heq]
  let d : WithLp 2 (E × E) := WithLp.toLp 2 (w, 0)
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let u : ℕ → WithLp 2 (E × E) := fun k ↦ z + t k • d
  let W : WithLp 2 (E × E) →L[ℝ] E := WithLp.fstL 2 ℝ E E + c • WithLp.sndL 2 ℝ E E
  let α : WithLp 2 (E × E) →L[ℝ] ℝ := ‖w‖⁻¹ • (innerSL ℝ w).comp W
  have hux : Tendsto u atTop (𝓝 z) := by
    simpa [u, t] using (tendsto_const_nhds (x := z)).add (tendsto_inv_add_one_atTop.smul_const d)
  have hw_u (k : ℕ) : (WithLp.ofLp (u k)).1 + c • (WithLp.ofLp (u k)).2 = (1 + t k) • w := by
    simp only [u, d, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
    rw [add_smul, one_smul, add_right_comm]
  have hgt (k : ℕ) : b < ‖(WithLp.ofLp (u k)).1 + c • (WithLp.ofLp (u k)).2‖ := by
    have htk : 0 < t k := inv_add_one_pos_nat k
    rw [hw_u k, norm_smul, Real.norm_of_nonneg (by linarith), heq]
    nlinarith
  have hjac_eq (k : ℕ) :
      slipTangentialJacCLM b c (WithLp.ofLp (u k)).1 (WithLp.ofLp (u k)).2 =
        b • W - (((1 + t k) * ‖w‖) • WithLp.fstL 2 ℝ E E +
          α.smulRight (lam_tau + t k • w)) := by
    have h1pos : 0 < 1 + t k := by linarith [inv_add_one_pos_nat k]
    ext dz
    rw [slipTangentialJacCLM_apply, hw_u k, norm_smul, Real.norm_of_nonneg h1pos.le]
    have hfst_u : (WithLp.ofLp (u k)).1 = lam_tau + t k • w := by simp [u, d, lam_tau]
    have hunit : ⟪(1 + t k) • w, (WithLp.ofLp dz).1 + c • (WithLp.ofLp dz).2⟫_ℝ /
        ((1 + t k) * ‖w‖) = α dz := by
      rw [real_inner_smul_left, mul_div_mul_left _ _ h1pos.ne', div_eq_inv_mul]
      rfl
    rw [hfst_u, hunit]
    simp [W, sub_add_eq_sub_sub]
  have hlim : Tendsto (fun k ↦
      slipTangentialJacCLM b c (WithLp.ofLp (u k)).1 (WithLp.ofLp (u k)).2) atTop
      (𝓝 (slipTangentialJacCLM b c lam_tau v_tau)) := by
    have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_inv_add_one_atTop
    have hnorm_t : Tendsto (fun k ↦ (1 + t k) * ‖w‖) atTop (𝓝 ‖w‖) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ht0).mul tendsto_const_nhds
    have hlam_t : Tendsto (fun k ↦ lam_tau + t k • w) atTop (𝓝 lam_tau) := by
      simpa using (tendsto_const_nhds (x := lam_tau)).add (ht0.smul_const w)
    have hsmulR_cont : Continuous (fun y : E ↦ α.smulRight y) :=
      (ContinuousLinearMap.smulRightL ℝ (WithLp 2 (E × E)) E α).continuous
    have hrhs : Tendsto (fun k ↦
        b • W - (((1 + t k) * ‖w‖) • WithLp.fstL 2 ℝ E E + α.smulRight (lam_tau + t k • w)))
        atTop (𝓝 (b • W - (‖w‖ • WithLp.fstL 2 ℝ E E + α.smulRight lam_tau))) :=
      tendsto_const_nhds.sub
        ((hnorm_t.smul_const (WithLp.fstL 2 ℝ E E)).add ((hsmulR_cont.tendsto lam_tau).comp hlam_t))
    have htarget : b • W - (‖w‖ • WithLp.fstL 2 ℝ E E + α.smulRight lam_tau) =
        slipTangentialJacCLM b c lam_tau v_tau := by
      rw [slipTangentialJacCLM_def]
    rw [← htarget]
    exact hrhs.congr fun k ↦ (hjac_eq k).symm
  rw [VariationalAnalysis.mem_bouligandJacobian_iff]
  exact ⟨u, hux, fun k ↦
      (hasStrictFDerivAt_tangentialComplPair_of_lt_norm hμ hlam (hgt k)).differentiableAt,
    hlim.congr fun k ↦
      (hasStrictFDerivAt_tangentialComplPair_of_lt_norm hμ hlam (hgt k)).hasFDerivAt.fderiv.symm⟩

/-- On the stick-slip transition sphere $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| = -\mu \lambda_n$
($\mu > 0$, $\lambda_n < 0$), choosing the second-argument (slip) Jacobian `slipTangentialJacCLM`
selects a genuine element of `clarkeJacobian (tangentialComplPair μ c lam_n) z`. -/
theorem slipTangentialJacCLM_mem_clarkeJacobian_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ c lam_n : ℝ} {z : WithLp 2 (E × E)}
    (hμ : 0 < μ) (hlam : lam_n < 0)
    (heq : ‖(WithLp.ofLp z).1 + c • (WithLp.ofLp z).2‖ = frictionBound μ lam_n) :
    slipTangentialJacCLM (frictionBound μ lam_n) c (WithLp.ofLp z).1 (WithLp.ofLp z).2 ∈
      VariationalAnalysis.clarkeJacobian (tangentialComplPair μ c lam_n) z :=
  VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _
    (slipTangentialJacCLM_mem_bouligandJacobian_of_norm_eq hμ hlam heq)

end ClarkeGeneralizedJacobians

/-! ### 4. PDAS Linearization Equivalence and GNM Step Properties -/

section PDASAndGNM

/-- PDAS inactive normal linearization equivalence on `WithLp 2 (ℝ × ℝ)`: when the current state
lies in the inactive regime $-z_2 - c z_1 \le 0$, the Newton step equation with
`inactiveNormalJacCLM` holds if and only if the updated normal traction vanishes ($z_2^+ = 0$). -/
theorem pdas_normalComplPair_inactive_iff {c : ℝ} {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hinact : -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1 ≤ 0) :
    inactiveNormalJacCLM (z_next - z_curr) = -normalComplPair c z_curr ↔
      (WithLp.ofLp z_next).2 = 0 := by
  rw [inactiveNormalJacCLM_apply, normalComplPair_def,
    normalComplFun_of_sub_nonpos (by simpa [sub_zero] using hinact)]
  simp only [WithLp.ofLp_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

/-- PDAS inactive normal linearization equivalence in $(d_n, g, \lambda_n)$ variables: a Newton
linearization step with `inactiveNormalJacCLM` enforces the open-fracture boundary condition
$\lambda_n^{\mathrm{next}} = 0$. -/
theorem pdas_normal_inactive_iff {c d_n_curr g_curr lam_n_curr d_n_next g_next lam_n_next : ℝ}
    (hinact : -lam_n_curr - c * (d_n_curr - g_curr) ≤ 0) :
    inactiveNormalJacCLM
        (WithLp.toLp 2 ((d_n_next - g_next) - (d_n_curr - g_curr), lam_n_next - lam_n_curr)) =
      -normalComplFun c d_n_curr g_curr lam_n_curr ↔ lam_n_next = 0 := by
  rw [inactiveNormalJacCLM_apply, normalComplFun_of_sub_nonpos hinact]
  dsimp only [WithLp.ofLp_toLp]
  constructor <;> intro h <;> linarith

/-- PDAS active normal linearization equivalence on `WithLp 2 (ℝ × ℝ)`: when $c \ne 0$ and the
current state lies in the active regime $0 \le -z_2 - c z_1$, the Newton step equation with
`activeNormalJacCLM c` holds if and only if the updated effective gap vanishes ($z_1^+ = 0$). -/
theorem pdas_normalComplPair_active_iff {c : ℝ} (hc : c ≠ 0) {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hact : 0 ≤ -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1) :
    activeNormalJacCLM c (z_next - z_curr) = -normalComplPair c z_curr ↔
      (WithLp.ofLp z_next).1 = 0 := by
  rw [activeNormalJacCLM_apply, normalComplPair_def,
    normalComplFun_of_sub_nonneg (by simpa [sub_zero] using hact), sub_zero]
  simp only [WithLp.ofLp_sub, Prod.fst_sub]
  constructor
  · intro h
    have hcz : c * (WithLp.ofLp z_next).1 = 0 := by linarith
    exact (mul_eq_zero.mp hcz).resolve_left hc
  · intro h
    rw [h]; ring

/-- PDAS active normal linearization equivalence in $(d_n, g, \lambda_n)$ variables: for $c \ne 0$,
a Newton linearization step with `activeNormalJacCLM c` enforces closed mechanical contact
$d_n^{\mathrm{next}} - g^{\mathrm{next}} = 0$. -/
theorem pdas_normal_active_iff {c d_n_curr g_curr lam_n_curr d_n_next g_next lam_n_next : ℝ}
    (hc : c ≠ 0) (hact : 0 ≤ -lam_n_curr - c * (d_n_curr - g_curr)) :
    activeNormalJacCLM c
        (WithLp.toLp 2 ((d_n_next - g_next) - (d_n_curr - g_curr), lam_n_next - lam_n_curr)) =
      -normalComplFun c d_n_curr g_curr lam_n_curr ↔ d_n_next - g_next = 0 := by
  rw [activeNormalJacCLM_apply, normalComplFun_of_sub_nonneg hact]
  dsimp only [WithLp.ofLp_toLp]
  constructor
  · intro h
    have hcz : c * (d_n_next - g_next) = 0 := by linarith
    exact (mul_eq_zero.mp hcz).resolve_left hc
  · intro h
    rw [h]; ring

/-- On the strict inactive normal region $-z_2 - c z_1 < 0$, `IsGNMStep` on `normalComplPair c` is
equivalent to setting the next normal traction to zero. -/
theorem isGNMStep_normalComplPair_of_sub_neg_iff {c : ℝ} {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1 < 0) :
    IsGNMStep (normalComplPair c) z_curr z_next ↔ (WithLp.ofLp z_next).2 = 0 := by
  rw [isGNMStep_iff, clarkeJacobian_normalComplPair_of_sub_neg hz]
  simp only [mem_singleton_iff, exists_eq_left]
  exact pdas_normalComplPair_inactive_iff hz.le

/-- On the strict active normal region $0 < -z_2 - c z_1$ with $c \ne 0$, `IsGNMStep` on
`normalComplPair c` is equivalent to setting the next effective normal gap to zero. -/
theorem isGNMStep_normalComplPair_of_sub_pos_iff {c : ℝ} (hc : c ≠ 0)
    {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1) :
    IsGNMStep (normalComplPair c) z_curr z_next ↔ (WithLp.ofLp z_next).1 = 0 := by
  rw [isGNMStep_iff, clarkeJacobian_normalComplPair_of_sub_pos hz]
  simp only [mem_singleton_iff, exists_eq_left]
  exact pdas_normalComplPair_active_iff hc hz.le

/-- PDAS stick tangential linearization equivalence: for $b = -\mu \lambda_n > 0$ and $c \ne 0$
in the stick regime $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| \le b$, the Newton step equation with
`stickTangentialJacCLM` holds if and only if the updated slip increment vanishes
($\bm{v}_\tau^{\mathrm{next}} = 0$). -/
theorem pdas_tangential_stick_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ c lam_n : ℝ} (hb : 0 < frictionBound μ lam_n) (hc : c ≠ 0)
    {z_curr z_next : WithLp 2 (E × E)}
    (hstick : ‖(WithLp.ofLp z_curr).1 + c • (WithLp.ofLp z_curr).2‖ ≤ frictionBound μ lam_n) :
    stickTangentialJacCLM E (frictionBound μ lam_n) c (z_next - z_curr) =
      -tangentialComplPair μ c lam_n z_curr ↔ (WithLp.ofLp z_next).2 = 0 := by
  rw [stickTangentialJacCLM_apply, tangentialComplPair_def,
    tangentialComplFun_of_norm_le hb.ne' hstick]
  simp only [WithLp.ofLp_sub, Prod.snd_sub, smul_sub]
  constructor
  · intro h
    have hsmul : (frictionBound μ lam_n * c) • (WithLp.ofLp z_next).2 = 0 := by
      calc (frictionBound μ lam_n * c) • (WithLp.ofLp z_next).2
          = (frictionBound μ lam_n * c) • (WithLp.ofLp z_next).2 -
              (frictionBound μ lam_n * c) • (WithLp.ofLp z_curr).2 +
              (frictionBound μ lam_n * c) • (WithLp.ofLp z_curr).2 := by abel
        _ = -((frictionBound μ lam_n * c) • (WithLp.ofLp z_curr).2) +
              (frictionBound μ lam_n * c) • (WithLp.ofLp z_curr).2 := by rw [h]
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp hsmul).resolve_left (mul_ne_zero hb.ne' hc)
  · intro h
    rw [h, smul_zero, zero_sub]

/-- On the strict stick open set $\|\bm{\lambda}_\tau + c \bm{v}_\tau\| < -\mu \lambda_n$
($\mu > 0$, $\lambda_n < 0$, $c \ne 0$), `IsGNMStep` on `tangentialComplPair` is equivalent to
zero updated tangential slip increment $\bm{v}_\tau^{\mathrm{next}} = 0$. -/
theorem isGNMStep_tangentialComplPair_of_norm_lt_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ}
    (hμ : 0 < μ) (hc : c ≠ 0) (hlam : lam_n < 0) {z_curr z_next : WithLp 2 (E × E)}
    (hstick : ‖(WithLp.ofLp z_curr).1 + c • (WithLp.ofLp z_curr).2‖ < frictionBound μ lam_n) :
    IsGNMStep (tangentialComplPair μ c lam_n) z_curr z_next ↔ (WithLp.ofLp z_next).2 = 0 := by
  rw [isGNMStep_iff, clarkeJacobian_tangentialComplPair_of_norm_lt hμ hlam hstick]
  simp only [mem_singleton_iff, exists_eq_left]
  exact pdas_tangential_stick_iff (frictionBound_pos hμ hlam) hc hstick.le

/-! #### General `IsGNMStep` Stationarity, Rigidity, One-Step Exactness, and Stopping Bounds -/

/-- Any stationary GNM step `IsGNMStep F x x` forces $F(x) = 0$. -/
theorem IsGNMStep.root_of_self {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x : X}
    (h : IsGNMStep F x x) : F x = 0 := by
  rw [isGNMStep_iff] at h
  obtain ⟨V, _, hV⟩ := h
  rw [sub_self, map_zero, eq_comm, neg_eq_zero] at hV
  exact hV

/-- Root stationarity characterization: when `clarkeJacobian F x` is nonempty, `x` is a stationary
point of `IsGNMStep` if and only if $F(x) = 0$. -/
theorem isGNMStep_self_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x : X}
    (hne : (VariationalAnalysis.clarkeJacobian F x).Nonempty) :
    IsGNMStep F x x ↔ F x = 0 :=
  ⟨IsGNMStep.root_of_self, fun hroot ↦ IsGNMStep.of_root hroot hne⟩

/-- Root rigidity under nonsingular Clarke Jacobians: at a root $F(x) = 0$ where every
$V \in \partial F(x)$ is injective, any GNM step from $x$ must satisfy $x_{\mathrm{next}} = x$. -/
theorem IsGNMStep.eq_of_injective_of_root {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x x_next : X}
    (hstep : IsGNMStep F x x_next) (hroot : F x = 0)
    (hinj : ∀ V ∈ VariationalAnalysis.clarkeJacobian F x, Function.Injective V) :
    x_next = x := by
  rw [isGNMStep_iff] at hstep
  obtain ⟨V, hV, heq⟩ := hstep
  rw [hroot, neg_zero, ← map_zero V] at heq
  exact sub_eq_zero.mp (hinj V hV heq)

/-- Exact fixed-point step characterization at a nonsingular root $F(x) = 0$: when
`clarkeJacobian F x` is nonempty and every $V \in \partial F(x)$ is injective,
`IsGNMStep F x x_next ↔ x_next = x`. -/
theorem isGNMStep_iff_eq_of_root {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {x x_next : X}
    (hroot : F x = 0) (hne : (VariationalAnalysis.clarkeJacobian F x).Nonempty)
    (hinj : ∀ V ∈ VariationalAnalysis.clarkeJacobian F x, Function.Injective V) :
    IsGNMStep F x x_next ↔ x_next = x := by
  refine ⟨fun h ↦ h.eq_of_injective_of_root hroot hinj, ?_⟩
  rintro rfl
  exact IsGNMStep.of_root hroot hne

/-- One-step exactness of `IsGNMStep` on any continuous affine map $x \mapsto L x + b_0$: a step
from an arbitrary $x_{\mathrm{curr}}$ to $x_{\mathrm{next}}$ is a valid GNM step if and only if
$x_{\mathrm{next}}$ is an exact root $L x_{\mathrm{next}} + b_0 = 0$. -/
theorem isGNMStep_affine_iff_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (b₀ : Y) (x_curr x_next : X) :
    IsGNMStep (fun x ↦ L x + b₀) x_curr x_next ↔ L x_next + b₀ = 0 := by
  have hstrict : HasStrictFDerivAt (fun x ↦ L x + b₀) L x_curr :=
    L.hasStrictFDerivAt.add_const b₀
  rw [isGNMStep_iff, hstrict.clarkeJacobian_eq_singleton]
  simp only [mem_singleton_iff, exists_eq_left, map_sub]
  constructor
  · intro h
    calc L x_next + b₀
        = (L x_next - L x_curr) + (L x_curr + b₀) := by abel
      _ = -(L x_curr + b₀) + (L x_curr + b₀) := by rw [h]
      _ = 0 := neg_add_cancel _
  · intro h
    calc L x_next - L x_curr
        = (L x_next + b₀) - (L x_curr + b₀) := by abel
      _ = 0 - (L x_curr + b₀) := by rw [h]
      _ = -(L x_curr + b₀) := zero_sub _

/-- One-step exactness of `IsGNMStep` on the inactive branch of `normalComplPair c`: if $c \ge 0$,
$z_{\mathrm{curr}}$ lies in the strict inactive region, and the updated gap remains nonnegative
($0 \le z_{1,\mathrm{next}}$), then `normalComplPair c z_next = 0` in one step. -/
theorem IsGNMStep.normalComplPair_eq_zero_of_sub_neg {c : ℝ} (hc : 0 ≤ c)
    {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1 < 0)
    (hstep : IsGNMStep (normalComplPair c) z_curr z_next)
    (hgap : 0 ≤ (WithLp.ofLp z_next).1) :
    normalComplPair c z_next = 0 := by
  have hlam0 : (WithLp.ofLp z_next).2 = 0 :=
    (isGNMStep_normalComplPair_of_sub_neg_iff hz).mp hstep
  rw [normalComplPair_def, normalComplFun_of_sub_nonpos
    (by rw [hlam0, sub_zero]; nlinarith), hlam0]

/-- One-step nonpenetration satisfaction on the strict inactive normal branch for $c > 0$. -/
theorem IsGNMStep.isNonpenetrating_of_sub_neg {c : ℝ} (hc : 0 < c)
    {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1 < 0)
    (hstep : IsGNMStep (normalComplPair c) z_curr z_next)
    (hgap : 0 ≤ (WithLp.ofLp z_next).1) :
    IsNonpenetrating (WithLp.ofLp z_next).1 0 (WithLp.ofLp z_next).2 :=
  (normalComplFun_eq_zero_iff_isNonpenetrating hc _ _ _).mp
    (hstep.normalComplPair_eq_zero_of_sub_neg hc.le hz hgap)

/-- One-step exactness of `IsGNMStep` on the active branch of `normalComplPair c`: if $c \ne 0$,
$z_{\mathrm{curr}}$ lies in the strict active region, and the updated normal traction remains
compressive ($z_{2,\mathrm{next}} \le 0$), then `normalComplPair c z_next = 0` in one step. -/
theorem IsGNMStep.normalComplPair_eq_zero_of_sub_pos {c : ℝ} (hc : c ≠ 0)
    {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1)
    (hstep : IsGNMStep (normalComplPair c) z_curr z_next)
    (hlam : (WithLp.ofLp z_next).2 ≤ 0) :
    normalComplPair c z_next = 0 := by
  have hgap0 : (WithLp.ofLp z_next).1 = 0 :=
    (isGNMStep_normalComplPair_of_sub_pos_iff hc hz).mp hstep
  rw [normalComplPair_def, normalComplFun_of_sub_nonneg
    (by rw [hgap0, sub_zero, mul_zero, sub_zero]; linarith), hgap0, sub_zero, mul_zero]

/-- One-step nonpenetration satisfaction on the strict active normal branch for $c > 0$. -/
theorem IsGNMStep.isNonpenetrating_of_sub_pos {c : ℝ} (hc : 0 < c)
    {z_curr z_next : WithLp 2 (ℝ × ℝ)}
    (hz : 0 < -(WithLp.ofLp z_curr).2 - c * (WithLp.ofLp z_curr).1)
    (hstep : IsGNMStep (normalComplPair c) z_curr z_next)
    (hlam : (WithLp.ofLp z_next).2 ≤ 0) :
    IsNonpenetrating (WithLp.ofLp z_next).1 0 (WithLp.ofLp z_next).2 :=
  (normalComplFun_eq_zero_iff_isNonpenetrating hc _ _ _).mp
    (hstep.normalComplPair_eq_zero_of_sub_pos hc.ne' hz hlam)

/-- One-step exactness of `IsGNMStep` on the strict stick tangential branch: if $\mu > 0$,
$\lambda_n < 0$, $c \ne 0$, $z_{\mathrm{curr}}$ lies in the strict stick open set, and the updated
tangential traction stays inside the Coulomb disk
$\|\bm{\lambda}_\tau^{\mathrm{next}}\| \le -\mu \lambda_n$, then
`tangentialComplPair μ c lam_n z_next = 0` in one step. -/
theorem IsGNMStep.tangentialComplPair_eq_zero_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ}
    (hμ : 0 < μ) (hc : c ≠ 0) (hlam : lam_n < 0) {z_curr z_next : WithLp 2 (E × E)}
    (hstick : ‖(WithLp.ofLp z_curr).1 + c • (WithLp.ofLp z_curr).2‖ < frictionBound μ lam_n)
    (hstep : IsGNMStep (tangentialComplPair μ c lam_n) z_curr z_next)
    (hcone : ‖(WithLp.ofLp z_next).1‖ ≤ frictionBound μ lam_n) :
    tangentialComplPair μ c lam_n z_next = 0 := by
  have hv0 : (WithLp.ofLp z_next).2 = 0 :=
    (isGNMStep_tangentialComplPair_of_norm_lt_iff hμ hc hlam hstick).mp hstep
  have hb : 0 < frictionBound μ lam_n := frictionBound_pos hμ hlam
  have hstick_next : ‖(WithLp.ofLp z_next).1 + c • (WithLp.ofLp z_next).2‖ ≤
      frictionBound μ lam_n := by
    rw [hv0, smul_zero, add_zero]; exact hcone
  rw [tangentialComplPair_def, tangentialComplFun_of_norm_le hb.ne' hstick_next, hv0, smul_zero]

/-- One-step Coulomb friction satisfaction on the strict stick tangential branch for $\mu > 0$,
$c > 0$, and $\lambda_n < 0$. -/
theorem IsGNMStep.isCoulombFriction_of_norm_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ c lam_n : ℝ}
    (hμ : 0 < μ) (hc : 0 < c) (hlam : lam_n < 0) {z_curr z_next : WithLp 2 (E × E)}
    (hstick : ‖(WithLp.ofLp z_curr).1 + c • (WithLp.ofLp z_curr).2‖ < frictionBound μ lam_n)
    (hstep : IsGNMStep (tangentialComplPair μ c lam_n) z_curr z_next)
    (hcone : ‖(WithLp.ofLp z_next).1‖ ≤ frictionBound μ lam_n) :
    IsCoulombFriction μ lam_n (WithLp.ofLp z_next).1 (WithLp.ofLp z_next).2 :=
  (tangentialComplFun_eq_zero_iff_isCoulombFriction hμ hc hlam.le _ _).mp
    (hstep.tangentialComplPair_eq_zero_of_norm_lt hμ hc.ne' hlam hstick hcone)

/-- Step-increment norm bound extracted from `IsSolverConvergedAt`. -/
theorem IsSolverConvergedAt.step_norm_lt {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Y} {tol1 tol2 : ℝ} {x_prev x_curr : X}
    (h : IsSolverConvergedAt F tol1 tol2 x_prev x_curr) :
    ‖x_curr - x_prev‖ < tol1 :=
  ((isSolverConvergedAt_iff F tol1 tol2 x_prev x_curr).mp h).1

/-- Residual norm bound $\|F(x_{\mathrm{curr}})\| < \mathrm{tol}_2$ extracted from
`IsSolverConvergedAt`. -/
theorem IsSolverConvergedAt.residual_norm_lt {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Y} {tol1 tol2 : ℝ} {x_prev x_curr : X}
    (h : IsSolverConvergedAt F tol1 tol2 x_prev x_curr) :
    ‖F x_curr‖ < tol2 :=
  ((isSolverConvergedAt_iff F tol1 tol2 x_prev x_curr).mp h).2

/-- Strict positivity of the step tolerance $\mathrm{tol}_1 > 0$ whenever `IsSolverConvergedAt`
is satisfied. -/
theorem IsSolverConvergedAt.tol1_pos {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Y} {tol1 tol2 : ℝ} {x_prev x_curr : X}
    (h : IsSolverConvergedAt F tol1 tol2 x_prev x_curr) :
    0 < tol1 :=
  (norm_nonneg _).trans_lt h.step_norm_lt

/-- Strict positivity of the residual tolerance $\mathrm{tol}_2 > 0$ whenever `IsSolverConvergedAt`
is satisfied. -/
theorem IsSolverConvergedAt.tol2_pos {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Y} {tol1 tol2 : ℝ} {x_prev x_curr : X}
    (h : IsSolverConvergedAt F tol1 tol2 x_prev x_curr) :
    0 < tol2 :=
  (norm_nonneg _).trans_lt h.residual_norm_lt

/-- Prior-iterate residual bound $\|F(x_{\mathrm{prev}})\| \le K \cdot \mathrm{tol}_1$ when a GNM
step from $x_{\mathrm{prev}}$ to $x_{\mathrm{curr}}$ satisfies `IsSolverConvergedAt` and $F$ is
locally $K$-Lipschitz at $x_{\mathrm{prev}}$. -/
theorem IsSolverConvergedAt.prev_residual_norm_le_of_isGNMStep {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {tol1 tol2 : ℝ} {K : ℝ≥0} {U : Set X} {x_prev x_curr : X}
    (hconv : IsSolverConvergedAt F tol1 tol2 x_prev x_curr)
    (hstep : IsGNMStep F x_prev x_curr) (hU : U ∈ 𝓝 x_prev) (hlip : LipschitzOnWith K F U) :
    ‖F x_prev‖ ≤ K * tol1 := by
  rw [isGNMStep_iff] at hstep
  obtain ⟨V, hV, heq⟩ := hstep
  have hV_le : ‖V‖ ≤ K := VariationalAnalysis.norm_le_of_mem_clarkeJacobian hU hlip hV
  calc ‖F x_prev‖ = ‖-F x_prev‖ := (norm_neg (F x_prev)).symm
    _ = ‖V (x_curr - x_prev)‖ := by rw [← heq]
    _ ≤ ‖V‖ * ‖x_curr - x_prev‖ := V.le_opNorm (x_curr - x_prev)
    _ ≤ K * tol1 := mul_le_mul hV_le hconv.step_norm_lt.le (norm_nonneg _) K.coe_nonneg

/-- Componentwise bulk, normal-complementarity, and tangential-complementarity residual bounds
implied by `IsSolverConvergedAt` on the $L^2$-equipped full system residual. -/
theorem IsSolverConvergedAt.fullSystemResidual_bounds {X GOut E : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup GOut]
    [SeminormedAddCommGroup E] [Module ℝ E]
    {G : X → GOut} {d_n gVal lam_n : X → ℝ} {lam_tau v_tau : X → E}
    {μ c tol1 tol2 : ℝ} {x_prev x_curr : X}
    (h : IsSolverConvergedAt
      (fun x ↦ WithLp.toLp 2 (G x, WithLp.toLp 2
        (normalComplFun c (d_n x) (gVal x) (lam_n x),
          tangentialComplFun μ c (lam_n x) (lam_tau x) (v_tau x))))
      tol1 tol2 x_prev x_curr) :
    ‖G x_curr‖ < tol2 ∧
      |normalComplFun c (d_n x_curr) (gVal x_curr) (lam_n x_curr)| < tol2 ∧
      ‖tangentialComplFun μ c (lam_n x_curr) (lam_tau x_curr) (v_tau x_curr)‖ < tol2 := by
  let pairC := WithLp.toLp 2
    (normalComplFun c (d_n x_curr) (gVal x_curr) (lam_n x_curr),
      tangentialComplFun μ c (lam_n x_curr) (lam_tau x_curr) (v_tau x_curr))
  let full := WithLp.toLp 2 (G x_curr, pairC)
  have hres : ‖full‖ < tol2 := h.residual_norm_lt
  have hG : ‖G x_curr‖ ≤ ‖full‖ := fst_norm_le_of_L2 full
  have hC : ‖pairC‖ ≤ ‖full‖ := snd_norm_le_of_L2 full
  have hCn : |normalComplFun c (d_n x_curr) (gVal x_curr) (lam_n x_curr)| ≤ ‖pairC‖ := by
    simpa [pairC, Real.norm_eq_abs] using fst_norm_le_of_L2 pairC
  have hCt : ‖tangentialComplFun μ c (lam_n x_curr) (lam_tau x_curr) (v_tau x_curr)‖ ≤ ‖pairC‖ :=
    snd_norm_le_of_L2 pairC
  exact ⟨hG.trans_lt hres, (hCn.trans hC).trans_lt hres, (hCt.trans hC).trans_lt hres⟩

/-- Quantitative approximate nonpenetration guaranteed by a normal complementarity residual bound
$|\mathcal{C}_n| < \mathrm{tol}_2$ for $c > 0$: normal traction satisfies
$\lambda_n < \mathrm{tol}_2$ and interpenetration is bounded by $d_n - g > -\mathrm{tol}_2 / c$. -/
theorem approx_nonpenetrating_of_abs_normalComplFun_lt {c d_n gVal lam_n tol2 : ℝ}
    (hc : 0 < c) (hres : |normalComplFun c d_n gVal lam_n| < tol2) :
    lam_n < tol2 ∧ -(tol2 / c) < d_n - gVal := by
  have hlt : max lam_n (-c * (d_n - gVal)) < tol2 := by
    rw [← normalComplFun_eq_max]
    exact (le_abs_self _).trans_lt hres
  refine ⟨(le_max_left _ _).trans_lt hlt, ?_⟩
  have hneg : -c * (d_n - gVal) < tol2 := (le_max_right _ _).trans_lt hlt
  rw [neg_lt]
  exact (lt_div_iff₀ hc).mpr (by linarith)

end PDASAndGNM

end Papers.arxiv_2508_11508
