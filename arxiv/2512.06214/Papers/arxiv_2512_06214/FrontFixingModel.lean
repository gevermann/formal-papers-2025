module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2512_06214.CaputoFabrizio
public import Papers.arxiv_2512_06214.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# American Put Option Model, Front-Fixing Transformation, and Caputo–Fabrizio PDE

Formalization of Sections 2.1 and 2.2 of Z. I. Ali and M. A. Abebe,
*A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`):

1. **Black–Scholes American put (`\eqref{Eeq1}`–`\eqref{eq1}`)**: API for `BlackScholesParams`,
   `equalDriftParams`, `bsBackwardOp`, `printedBSBackwardOp` (`Defs.lean`), `IsAmericanPutSolution`.
2. **Front-fixing (`\eqref{eq2}`–`\eqref{eq3}`)**: coordinate round-trips (`frontFixedVar_eq`,
   `frontFixedPrice_optionValueFromFixed`, `optionValueFromFixed_frontFixedPrice`),
   `frontFixing_pde_equiv`, `frontFixing_boundary_equiv`, `IsFixedDomainAmericanPutSolution`,
   and `frontFixing_solution_equiv`.
3. **Caputo–Fabrizio fixed-domain model (`\eqref{eq4}`–`\eqref{eq7}`, `\eqref{14}`)**:
   `cfFixedDomainOp`, `IsCFAmericanPutSolution`, `cfFixedDomainOp_at_zero_eq`,
   `printedBoundaryOp14`, `printedBSBackwardOp_ne_witness`, `printedBoundaryOp14_ne_witness`,
   `frontFixing_witness`.

## Formalization Notes

- `\eqref{Eeq1}` (line 141) prints `X = X^*(t)` instead of `X > X^*(t)` with reversed spatial
  signs (`printedBSBackwardOp`), and line 145 prints `V(X, T) → 0` instead of `V(X, t) → 0`.
- `\eqref{14}` (line 418) reverses the signs of `-(σ² / 2) X_f + X_f' + r` and the
  Caputo–Fabrizio integral when substituting `\eqref{eq7}` into `\eqref{eq4}` at `y = 0`; see
  `cfFixedDomainOp_at_zero_eq`, `printedBoundaryOp14_ne_witness`, and
  `Papers/arxiv_2512_06214/README.md` (`## Formalization Notes`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2512_06214

noncomputable section

/-! ### 1. Black–Scholes Parameters and Definitional API -/

lemma equalDriftParams_r_eq : equalDriftParams.r = equalDriftParams.σ ^ 2 / 2 := by simp; norm_num

lemma bsBackwardOp_def (p : BlackScholesParams) (V : ℝ → ℝ → ℝ) (X t : ℝ) :
    bsBackwardOp p V X t = deriv (fun s ↦ V X s) t +
      (1 / 2) * p.σ ^ 2 * X ^ 2 * iteratedDeriv 2 (fun u ↦ V u t) X +
      p.r * X * deriv (fun u ↦ V u t) X - p.r * V X t := rfl

lemma printedBSBackwardOp_def (p : BlackScholesParams) (V : ℝ → ℝ → ℝ) (X t : ℝ) :
    printedBSBackwardOp p V X t = deriv (fun s ↦ V X s) t -
      (1 / 2) * p.σ ^ 2 * X ^ 2 * iteratedDeriv 2 (fun u ↦ V u t) X -
      p.r * X * deriv (fun u ↦ V u t) X + p.r * V X t := rfl

lemma frontFixedVar_def (XStar : ℝ → ℝ) (X τ : ℝ) :
    frontFixedVar XStar X τ = Real.log (X / XStar τ) := rfl

lemma normalizedFreeBoundary_def (E : ℝ) (XStar : ℝ → ℝ) (τ : ℝ) :
    normalizedFreeBoundary E XStar τ = XStar τ / E := rfl

lemma frontFixedPrice_def (E : ℝ) (XStar : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (T y τ : ℝ) :
    frontFixedPrice E XStar V T y τ = V (XStar τ * Real.exp y) (T - τ) / E := rfl

lemma optionValueFromFixed_def (E T : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (X t : ℝ) :
    optionValueFromFixed E T Xf v X t = E * v (Real.log (X / (E * Xf (T - t)))) (T - t) := rfl

@[simp, grind =]
lemma optionValueFromFixed_eval (p : BlackScholesParams) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    {y τ : ℝ} (hXf : 0 < Xf τ) :
    optionValueFromFixed p.E p.T Xf v (p.E * Xf τ * Real.exp y) (p.T - τ) = p.E * v y τ := by
  rw [optionValueFromFixed_def, show p.T - (p.T - τ) = τ by ring,
    show p.E * Xf τ * Real.exp y / (p.E * Xf τ) = Real.exp y by field_simp [p.hE.ne', hXf.ne'],
    Real.log_exp]

/-- Round-trip evaluation of the front-fixing spatial coordinate `y = log (X / X*(τ))`. -/
@[simp, grind =]
lemma frontFixedVar_eq (XStar : ℝ → ℝ) {y τ : ℝ} (hXStar : XStar τ ≠ 0) :
    frontFixedVar XStar (XStar τ * Real.exp y) τ = y := by
  rw [frontFixedVar_def, mul_div_cancel_left₀ _ hXStar, Real.log_exp]

/-- Recover `v` from `frontFixedPrice` applied to `optionValueFromFixed`. -/
lemma frontFixedPrice_optionValueFromFixed (E T : ℝ) (XStar : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    {y τ : ℝ} (hE : E ≠ 0) (hXStar : XStar τ ≠ 0) :
    frontFixedPrice E XStar (optionValueFromFixed E T (normalizedFreeBoundary E XStar) v)
        T y τ = v y τ := by
  rw [frontFixedPrice_def, optionValueFromFixed_def, normalizedFreeBoundary_def,
    show T - (T - τ) = τ by ring, mul_div_cancel₀ _ hE, mul_div_cancel_left₀ _ hXStar,
    Real.log_exp, mul_div_cancel_left₀ _ hE]

/-- Recover `V` on `X > 0` from `optionValueFromFixed` applied to `frontFixedPrice`. -/
lemma optionValueFromFixed_frontFixedPrice (E T : ℝ) (XStar : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    {X t : ℝ} (hE : E ≠ 0) (hX : 0 < X) (hXStar : 0 < XStar (T - t)) :
    optionValueFromFixed E T (normalizedFreeBoundary E XStar)
        (frontFixedPrice E XStar V T) X t = V X t := by
  rw [optionValueFromFixed_def, frontFixedPrice_def, normalizedFreeBoundary_def,
    show E * (XStar (T - t) / E) = XStar (T - t) from mul_div_cancel₀ _ hE,
    Real.exp_log (div_pos hX hXStar), mul_div_cancel₀ _ hXStar.ne',
    show T - (T - t) = t by ring, mul_div_cancel₀ _ hE]

lemma fixedDomainBSOp_def (p : BlackScholesParams) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (y τ : ℝ) :
    fixedDomainBSOp p Xf v y τ = deriv (fun s ↦ v y s) τ -
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) y -
      (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u τ) y -
      (deriv Xf τ / Xf τ) * deriv (fun u ↦ v u τ) y + p.r * v y τ := rfl

/-! ### 2. Front-Fixing PDE, Boundary, and Solution Equivalences -/

/-- **Front-fixing PDE transformation** (`\eqref{Eeq3}`, line 168): under
`V(X, t) = E * v(log(X / (E * X_f(T - t))), T - t)` at `X = E * X_f(τ) * exp y`, `t = T - τ`,
`bsBackwardOp` transforms to `-E * fixedDomainBSOp p Xf v y τ`. -/
theorem frontFixing_pde_equiv (p : BlackScholesParams) {Xf : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {y τ : ℝ}
    (hXf_pos : 0 < Xf τ) (hXf_diff : DifferentiableAt ℝ Xf τ)
    (hv : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ v q.1 q.2) (y, τ)) :
    bsBackwardOp p (optionValueFromFixed p.E p.T Xf v) (p.E * Xf τ * Real.exp y) (p.T - τ) =
      -p.E * fixedDomainBSOp p Xf v y τ := by
  set V := optionValueFromFixed p.E p.T Xf v
  set X := p.E * Xf τ * Real.exp y; set t := p.T - τ
  have hX_pos : 0 < X := mul_pos (mul_pos p.hE hXf_pos) (Real.exp_pos y)
  have hE_ne : p.E ≠ 0 := p.hE.ne'; have hXf_ne : Xf τ ≠ 0 := hXf_pos.ne'
  have hX_ne : X ≠ 0 := hX_pos.ne'; have ht_eq : p.T - t = τ := by dsimp only [t]; ring
  have hdiv_eq : X / (p.E * Xf τ) = Real.exp y := by dsimp only [X]; field_simp [hE_ne, hXf_ne]
  have hv_diff := hv.differentiableAt (by norm_num)
  have h_vy : HasDerivAt (fun u ↦ v u τ)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ v q.1 q.2) (y, τ) (1, 0)) y := by
    exact hv_diff.hasFDerivAt.comp_hasDerivAt y (show HasDerivAt (fun u ↦ (u, τ))
      ((1 : ℝ), (0 : ℝ)) y from (hasDerivAt_id y).prodMk (hasDerivAt_const y τ))
  have h_vτ : HasDerivAt (fun s ↦ v y s)
      (fderiv ℝ (fun q : ℝ × ℝ ↦ v q.1 q.2) (y, τ) (0, 1)) τ := by
    exact hv_diff.hasFDerivAt.comp_hasDerivAt τ (show HasDerivAt (fun s ↦ (y, s))
      ((0 : ℝ), (1 : ℝ)) τ from (hasDerivAt_const τ y).prodMk (hasDerivAt_id τ))
  have hT_s : HasDerivAt (fun s ↦ p.T - s) (-1) t := by
    simpa using (hasDerivAt_const t p.T).fun_sub (hasDerivAt_id t)
  have hg_t : HasDerivAt (fun s ↦ Real.log (X / (p.E * Xf (p.T - s)))) (deriv Xf τ / Xf τ) t := by
    have hXf' : HasDerivAt Xf (deriv Xf τ) (p.T - t) := by rw [ht_eq]; exact hXf_diff.hasDerivAt
    have hXf_s : HasDerivAt (fun s ↦ Xf (p.T - s)) (-deriv Xf τ) t := by
      refine (hXf'.comp t hT_s).congr_deriv ?_; ring
    have hratio : HasDerivAt (fun s ↦ X / (p.E * Xf (p.T - s)))
        ((X / (p.E * Xf τ)) * (deriv Xf τ / Xf τ)) t := by
      refine ((hasDerivAt_const t X).fun_div (hXf_s.const_mul p.E)
        (by rw [ht_eq]; exact mul_ne_zero hE_ne hXf_ne)).congr_deriv ?_
      rw [ht_eq]; field_simp [hE_ne, hXf_ne]; ring
    have harg : X / (p.E * Xf (p.T - t)) = Real.exp y := by rw [ht_eq, hdiv_eq]
    refine (hratio.log (by rw [harg]; exact (Real.exp_pos y).ne')).congr_deriv ?_
    rw [harg, hdiv_eq]; field_simp [(Real.exp_pos y).ne']
  have h_Vt : deriv (fun s ↦ V X s) t =
      p.E * ((deriv Xf τ / Xf τ) * deriv (fun u ↦ v u τ) y - deriv (fun s ↦ v y s) τ) := by
    have hv' : HasFDerivAt (fun q : ℝ × ℝ ↦ v q.1 q.2) (fderiv ℝ (fun q : ℝ × ℝ ↦ v q.1 q.2)
        (y, τ)) (Real.log (X / (p.E * Xf (p.T - t))), p.T - t) := by
      rw [ht_eq, hdiv_eq, Real.log_exp]; exact hv_diff.hasFDerivAt
    have hV_deriv : HasDerivAt (fun s ↦ V X s)
        (p.E * (fderiv ℝ (fun q : ℝ × ℝ ↦ v q.1 q.2) (y, τ) (deriv Xf τ / Xf τ, -1))) t := by
      have hpair_t : HasDerivAt (fun s ↦ (Real.log (X / (p.E * Xf (p.T - s))), p.T - s))
          (deriv Xf τ / Xf τ, -1) t := hg_t.prodMk hT_s
      convert (hv'.comp_hasDerivAt t hpair_t).const_mul p.E using 1
      ext s; simp [V, optionValueFromFixed_def]
    have hlin : (deriv Xf τ / Xf τ, (-1 : ℝ)) = (deriv Xf τ / Xf τ) • ((1 : ℝ), (0 : ℝ)) +
        (-1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hV_deriv.deriv, hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← h_vy.deriv, ← h_vτ.deriv]; ring
  set w : ℝ → ℝ := fun u ↦ v u τ
  have hw_c2 : ContDiffAt ℝ 2 w y := by exact hv.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hw_nhd : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ w u ∧ DifferentiableAt ℝ (deriv w) u :=
    (hw_c2.eventually (by simp)).mono fun u hu ↦ ⟨hu.differentiableAt (by norm_num),
      (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have hlog_nhd : ∀ᶠ z in 𝓝 X, HasDerivAt (fun u ↦ Real.log (u / (p.E * Xf τ))) (z⁻¹) z ∧
      Real.log (z / (p.E * Xf τ)) ∈
        {u | DifferentiableAt ℝ w u ∧ DifferentiableAt ℝ (deriv w) u} := by
    have h_cont : ContinuousAt (fun z ↦ Real.log (z / (p.E * Xf τ))) X := by
      refine (Real.continuousAt_log ?_).comp (continuousAt_id.div_const _)
      exact div_ne_zero hX_ne (mul_ne_zero hE_ne hXf_ne)
    rw [ContinuousAt, hdiv_eq, Real.log_exp] at h_cont
    filter_upwards [isOpen_Ioi.mem_nhds hX_pos, h_cont.eventually hw_nhd] with z (hz : 0 < z) hz_w
    refine ⟨?_, hz_w⟩
    have hdiv : HasDerivAt (fun u ↦ u / (p.E * Xf τ)) (1 / (p.E * Xf τ)) z := by
      simpa using (hasDerivAt_id z).div_const (p.E * Xf τ)
    refine (hdiv.log (div_ne_zero hz.ne' (mul_ne_zero hE_ne hXf_ne))).congr_deriv ?_
    field_simp [hz.ne', hE_ne, hXf_ne]
  have h_Vx_deriv : ∀ᶠ z in 𝓝 X,
      HasDerivAt (fun u ↦ V u t) (p.E * deriv w (Real.log (z / (p.E * Xf τ))) * z⁻¹) z := by
    rw [show (fun u ↦ V u t) = fun u ↦ p.E * w (Real.log (u / (p.E * Xf τ))) from by
      ext u; dsimp only [V, w]; rw [optionValueFromFixed_def, ht_eq]]
    filter_upwards [hlog_nhd] with z ⟨hz_log, hz_w⟩
    refine ((hz_w.1.hasDerivAt.comp z hz_log).const_mul p.E).congr_deriv ?_; ring
  have h_Vx : deriv (fun u ↦ V u t) X = p.E * deriv w y * X⁻¹ := by
    simpa [hdiv_eq, Real.log_exp] using h_Vx_deriv.self_of_nhds.deriv
  have h_Vxx : iteratedDeriv 2 (fun u ↦ V u t) X =
      p.E * (iteratedDeriv 2 w y * (X⁻¹) ^ 2 + deriv w y * (-(X ^ 2)⁻¹)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_at : HasDerivAt (fun z ↦ p.E * deriv w (Real.log (z / (p.E * Xf τ))) * z⁻¹)
        (p.E * (deriv (deriv w) (Real.log (X / (p.E * Xf τ))) * X⁻¹) * X⁻¹ +
          (p.E * deriv w (Real.log (X / (p.E * Xf τ)))) * (-(X ^ 2)⁻¹)) X := by
      obtain ⟨hX_log, hX_w⟩ := hlog_nhd.self_of_nhds
      exact ((hX_w.2.hasDerivAt.comp X hX_log).const_mul p.E).fun_mul (hasDerivAt_inv hX_ne)
    rw [Filter.EventuallyEq.deriv_eq (h_Vx_deriv.mono fun z hz ↦ hz.deriv), hderiv_at.deriv,
      hdiv_eq, Real.log_exp, ← iteratedDeriv_one, ← iteratedDeriv_succ']; ring
  have h_Vval : V X t = p.E * v y τ := optionValueFromFixed_eval p Xf v hXf_pos
  rw [bsBackwardOp_def, fixedDomainBSOp_def, h_Vt, h_Vxx, h_Vx, h_Vval]
  dsimp only [w]; field_simp [hX_ne, hXf_ne]; ring

private lemma hasDerivAt_optionValueFromFixed (p : BlackScholesParams) {Xf : ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} {τ : ℝ} (hXf : 0 < Xf τ) (hv0 : DifferentiableAt ℝ (fun u ↦ v u τ) 0) :
    HasDerivAt (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - τ))
      (deriv (fun u ↦ v u τ) 0 / Xf τ) (p.E * Xf τ) := by
  have hE_ne : p.E ≠ 0 := p.hE.ne'; have hX : p.E * Xf τ ≠ 0 := mul_ne_zero hE_ne hXf.ne'
  have h_log : HasDerivAt (fun u ↦ Real.log (u / (p.E * Xf τ)))
      (p.E * Xf τ)⁻¹ (p.E * Xf τ) := by
    refine (((hasDerivAt_id (p.E * Xf τ)).div_const (p.E * Xf τ)).log ?_).congr_deriv ?_
    · rw [id_eq, div_self hX]; exact one_ne_zero
    · rw [id_eq, div_self hX]; ring
  rw [show (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - τ)) = fun u ↦
    p.E * v (Real.log (u / (p.E * Xf τ))) τ from by
    ext u; rw [optionValueFromFixed_def, sub_sub_cancel]]
  have hv0' : HasDerivAt (fun u ↦ v u τ) (deriv (fun u ↦ v u τ) 0)
      (Real.log (p.E * Xf τ / (p.E * Xf τ))) := by
    rw [div_self hX, Real.log_one]; exact hv0.hasDerivAt
  refine ((hv0'.comp (p.E * Xf τ) h_log).const_mul p.E).congr_deriv ?_
  field_simp [hE_ne, hXf.ne']

/-- **Boundary, smooth-pasting, initial, and far-field equivalences** (`\eqref{eq3}`). -/
theorem frontFixing_boundary_equiv (p : BlackScholesParams) {Xf : ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    (∀ τ, 0 < Xf τ →
      (optionValueFromFixed p.E p.T Xf v (p.E * Xf τ) (p.T - τ) = p.E - p.E * Xf τ ↔
        v 0 τ = 1 - Xf τ)) ∧
    (∀ τ, 0 < Xf τ → DifferentiableAt ℝ (fun u ↦ v u τ) 0 →
      (deriv (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - τ)) (p.E * Xf τ) = -1 ↔
        deriv (fun u ↦ v u τ) 0 = -Xf τ)) ∧
    (Xf 0 = 1 → ∀ y,
      (optionValueFromFixed p.E p.T Xf v (p.E * Real.exp y) p.T = max (p.E - p.E * Real.exp y) 0 ↔
        v y 0 = if 0 ≤ y then 0 else 1 - Real.exp y)) ∧
    (∀ τ, 0 < Xf τ →
      (Tendsto (fun X ↦ optionValueFromFixed p.E p.T Xf v X (p.T - τ)) atTop (𝓝 0) ↔
        Tendsto (fun y ↦ v y τ) atTop (𝓝 0))) := by
  have hE_ne : p.E ≠ 0 := p.hE.ne'; refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ hXf
    have hev := optionValueFromFixed_eval p Xf v (y := 0) hXf
    simp only [Real.exp_zero, mul_one] at hev; rw [hev]
    exact ⟨fun h ↦ mul_left_cancel₀ hE_ne (by linarith), fun h ↦ by rw [h]; ring⟩
  · intro τ hXf hv0
    rw [(hasDerivAt_optionValueFromFixed p hXf hv0).deriv, div_eq_iff hXf.ne', neg_one_mul]
  · intro hXf0 y
    rw [show optionValueFromFixed p.E p.T Xf v (p.E * Real.exp y) p.T = p.E * v y 0 from by
      rw [optionValueFromFixed_def, sub_self, hXf0, mul_one, mul_div_cancel_left₀ _ hE_ne,
        Real.log_exp]]
    split_ifs with hy
    · rw [max_eq_right (by nlinarith [p.hE, Real.one_le_exp hy])]
      exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hE_ne, fun h ↦ by rw [h, mul_zero]⟩
    · rw [max_eq_left (by nlinarith [p.hE, Real.exp_lt_one_iff.mpr (not_le.mp hy)])]
      exact ⟨fun h ↦ mul_left_cancel₀ hE_ne (by linarith), fun h ↦ by rw [h]; ring⟩
  · intro τ hXf
    have hpos_c : 0 < p.E * Xf τ := mul_pos p.hE hXf
    rw [show (fun X ↦ optionValueFromFixed p.E p.T Xf v X (p.T - τ)) =
        fun X ↦ p.E * v (Real.log (X / (p.E * Xf τ))) τ from by
      ext X; simp [optionValueFromFixed_def]]
    refine ⟨fun h ↦ ?_, fun h ↦ (by simpa using h.const_mul p.E :
        Tendsto (fun y ↦ p.E * v y τ) atTop (𝓝 0)).comp
        (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hpos_c))⟩
    have h1 : Tendsto (fun y ↦ p.E * v y τ) atTop (𝓝 0) :=
      (h.comp (Real.tendsto_exp_atTop.const_mul_atTop hpos_c)).congr' (Filter.Eventually.of_forall
        fun y ↦ by simp [Function.comp_apply, mul_div_cancel_left₀ _ hpos_c.ne', Real.log_exp])
    simpa [inv_mul_cancel_left₀ hE_ne] using h1.const_mul (p.E)⁻¹

/-- Predicate expressing that `(XStar, V)` solves the classical Black–Scholes American put
free-boundary problem (`\eqref{Eeq1}`–`\eqref{eq1}`, lines 141–151; using `bsBackwardOp` on
`X > X*(t)` and `V(X, t) → 0` for `t ∈ [0, T]`). -/
def IsAmericanPutSolution (p : BlackScholesParams) (XStar : ℝ → ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ico 0 p.T, 0 < XStar t) ∧
  (∀ t ∈ Ico 0 p.T, ∀ X ∈ Ioi (XStar t), bsBackwardOp p V X t = 0) ∧
  (∀ X ≥ (0 : ℝ), V X p.T = max (p.E - X) 0) ∧ XStar p.T = p.E ∧
  (∀ t ∈ Icc 0 p.T, Tendsto (fun X ↦ V X t) atTop (𝓝 0)) ∧
  (∀ t ∈ Icc 0 p.T, V (XStar t) t = p.E - XStar t) ∧
  (∀ t ∈ Ico 0 p.T, deriv (fun u ↦ V u t) (XStar t) = -1) ∧
  (∀ t ∈ Icc 0 p.T, ∀ X ∈ Ico 0 (XStar t), V X t = p.E - X)

lemma isAmericanPutSolution_iff (p : BlackScholesParams) (XStar : ℝ → ℝ) (V : ℝ → ℝ → ℝ) :
    IsAmericanPutSolution p XStar V ↔ (∀ t ∈ Ico 0 p.T, 0 < XStar t) ∧
      (∀ t ∈ Ico 0 p.T, ∀ X ∈ Ioi (XStar t), bsBackwardOp p V X t = 0) ∧
      (∀ X ≥ (0 : ℝ), V X p.T = max (p.E - X) 0) ∧ XStar p.T = p.E ∧
      (∀ t ∈ Icc 0 p.T, Tendsto (fun X ↦ V X t) atTop (𝓝 0)) ∧
      (∀ t ∈ Icc 0 p.T, V (XStar t) t = p.E - XStar t) ∧
      (∀ t ∈ Ico 0 p.T, deriv (fun u ↦ V u t) (XStar t) = -1) ∧
      (∀ t ∈ Icc 0 p.T, ∀ X ∈ Ico 0 (XStar t), V X t = p.E - X) := Iff.rfl

/-- Predicate expressing that `(Xf, v)` solves the front-fixed Black–Scholes American put
problem (`\eqref{Eeq3}`–`\eqref{eq3}`, lines 168–182). -/
def IsFixedDomainAmericanPutSolution (p : BlackScholesParams) (Xf : ℝ → ℝ)
    (v : ℝ → ℝ → ℝ) : Prop :=
  (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) ∧
  (∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T, fixedDomainBSOp p Xf v y τ = 0) ∧
  (∀ y ≥ (0 : ℝ), v y 0 = 0) ∧ Xf 0 = 1 ∧
  (∀ τ ∈ Icc 0 p.T, Tendsto (fun y ↦ v y τ) atTop (𝓝 0)) ∧
  (∀ τ ∈ Icc 0 p.T, v 0 τ = 1 - Xf τ) ∧ (∀ τ ∈ Ioc 0 p.T, deriv (fun u ↦ v u τ) 0 = -Xf τ)

lemma isFixedDomainAmericanPutSolution_iff (p : BlackScholesParams) (Xf : ℝ → ℝ)
    (v : ℝ → ℝ → ℝ) :
    IsFixedDomainAmericanPutSolution p Xf v ↔ (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) ∧
      (∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T, fixedDomainBSOp p Xf v y τ = 0) ∧
      (∀ y ≥ (0 : ℝ), v y 0 = 0) ∧ Xf 0 = 1 ∧
      (∀ τ ∈ Icc 0 p.T, Tendsto (fun y ↦ v y τ) atTop (𝓝 0)) ∧
      (∀ τ ∈ Icc 0 p.T, v 0 τ = 1 - Xf τ) ∧
      (∀ τ ∈ Ioc 0 p.T, deriv (fun u ↦ v u τ) 0 = -Xf τ) := Iff.rfl

/-- **Full solution equivalence under front-fixing** (`\eqref{Eeq1}`–`\eqref{eq1}` ↔
`\eqref{Eeq3}`–`\eqref{eq3}`): with `X*(t) = E * X_f(T - t)` and `V(X, t)` extended by
`E - X` on `[0, X*(t))`, `(X*, V)` satisfies `IsAmericanPutSolution` iff `(X_f, v)` satisfies
`IsFixedDomainAmericanPutSolution`. -/
theorem frontFixing_solution_equiv (p : BlackScholesParams) {Xf : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hXf_diff : ∀ τ ∈ Ioc 0 p.T, DifferentiableAt ℝ Xf τ)
    (hv_diff : ∀ τ ∈ Ioc 0 p.T, DifferentiableAt ℝ (fun u ↦ v u τ) 0)
    (hv_c2 : ∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T,
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ v q.1 q.2) (y, τ)) :
    IsAmericanPutSolution p (fun t ↦ p.E * Xf (p.T - t))
        (fun X t ↦ if X < p.E * Xf (p.T - t) then p.E - X
          else optionValueFromFixed p.E p.T Xf v X t) ↔
      IsFixedDomainAmericanPutSolution p Xf v := by
  set XStar : ℝ → ℝ := fun t ↦ p.E * Xf (p.T - t)
  set V : ℝ → ℝ → ℝ := fun X t ↦
    if X < XStar t then p.E - X else optionValueFromFixed p.E p.T Xf v X t
  have hb := frontFixing_boundary_equiv p (Xf := Xf) (v := v)
  have h_pos_iff : (∀ t ∈ Ico 0 p.T, 0 < XStar t) ↔ (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) :=
    ⟨fun h τ hτ ↦ (mul_pos_iff_of_pos_left p.hE).mp
      (by simpa [XStar] using h (p.T - τ) ⟨sub_nonneg.mpr hτ.2, sub_lt_self p.T hτ.1⟩),
     fun h t ht ↦ mul_pos p.hE (h _ ⟨sub_pos.mpr ht.2, sub_le_self p.T ht.1⟩)⟩
  have h_xf0_iff : XStar p.T = p.E ↔ Xf 0 = 1 :=
    ⟨fun h ↦ mul_left_cancel₀ p.hE.ne' (by simpa [XStar] using h), fun h ↦ by simp [XStar, h]⟩
  have h_bs_eq : ∀ t ∈ Ico 0 p.T, ∀ X ∈ Ioi (XStar t),
      bsBackwardOp p V X t = bsBackwardOp p (optionValueFromFixed p.E p.T Xf v) X t := by
    intro t ht X (hX : XStar t < X)
    have h_ev_x : (fun u ↦ V u t) =ᶠ[𝓝 X] fun u ↦ optionValueFromFixed p.E p.T Xf v u t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hX) fun _ hu ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd hu hlt.not_gt
    have h_cont : ContinuousAt XStar t := continuousAt_const.mul ((hXf_diff _
      ⟨sub_pos.mpr ht.2, sub_le_self p.T ht.1⟩).continuousAt.comp
      (continuousAt_const.sub continuousAt_id))
    have h_ev_t : (fun s ↦ V X s) =ᶠ[𝓝 t] fun s ↦ optionValueFromFixed p.E p.T Xf v X s :=
      Filter.Eventually.mono (h_cont.eventually_lt continuousAt_const hX) fun _ hs ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd hs hlt.not_gt
    have hVx : V X t = optionValueFromFixed p.E p.T Xf v X t :=
      ite_eq_right_iff.mpr fun hlt ↦ absurd hX hlt.not_gt
    rw [bsBackwardOp_def, bsBackwardOp_def, h_ev_t.deriv_eq, h_ev_x.deriv_eq,
      h_ev_x.iteratedDeriv_eq 2, hVx]
  have h_pde_iff : (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) →
      ((∀ t ∈ Ico 0 p.T, ∀ X ∈ Ioi (XStar t), bsBackwardOp p V X t = 0) ↔
        (∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T, fixedDomainBSOp p Xf v y τ = 0)) := by
    intro hpos; refine ⟨fun h y hy τ hτ ↦ ?_, fun h t ht X hX ↦ ?_⟩
    · have ht : p.T - τ ∈ Ico 0 p.T := ⟨sub_nonneg.mpr hτ.2, sub_lt_self p.T hτ.1⟩
      have hX_gt : XStar (p.T - τ) < p.E * Xf τ * Real.exp y := by
        simpa [XStar] using lt_mul_of_one_lt_right (mul_pos p.hE (hpos τ hτ))
          (Real.one_lt_exp_iff.mpr hy)
      have h0 := h (p.T - τ) ht (p.E * Xf τ * Real.exp y) hX_gt
      rw [h_bs_eq _ ht _ hX_gt, frontFixing_pde_equiv p (hpos τ hτ) (hXf_diff τ hτ)
        (hv_c2 y hy τ hτ)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr p.hE.ne')
    · set τ := p.T - t; have hτ : τ ∈ Ioc 0 p.T := ⟨sub_pos.mpr ht.2, sub_le_self p.T ht.1⟩
      have hm : 0 < p.E * Xf τ := mul_pos p.hE (hpos τ hτ)
      set y := Real.log (X / (p.E * Xf τ))
      have hy : 0 < y := Real.log_pos ((one_lt_div hm).mpr hX)
      have h_pde := frontFixing_pde_equiv p (hpos τ hτ) (hXf_diff τ hτ) (hv_c2 y hy τ hτ)
      rw [show p.E * Xf τ * Real.exp y = X from by
          rw [Real.exp_log (div_pos (hm.trans hX) hm), mul_div_cancel₀ _ hm.ne'],
        show p.T - τ = t by dsimp only [τ]; ring] at h_pde
      rw [h_bs_eq t ht X hX, h_pde, h y hy τ hτ, mul_zero]
  have h_term_iff : Xf 0 = 1 →
      ((∀ X ≥ (0 : ℝ), V X p.T = max (p.E - X) 0) ↔ (∀ y ≥ (0 : ℝ), v y 0 = 0)) := by
    intro hxf0; refine ⟨fun h y hy ↦ ?_, fun h X _ ↦ ?_⟩
    · have hnot : ¬ p.E * Real.exp y < XStar p.T := by
        simp only [XStar, sub_self, hxf0, mul_one, not_lt]; nlinarith [p.hE, Real.one_le_exp hy]
      have hV := h (p.E * Real.exp y) (mul_nonneg p.hE.le (Real.exp_pos y).le)
      have hev := optionValueFromFixed_eval p Xf v (y := y) (τ := 0) (by simp [hxf0])
      simp only [hxf0, mul_one, sub_zero] at hev; dsimp only [V] at hV
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot, hev,
        max_eq_right (by nlinarith [p.hE, Real.one_le_exp hy])] at hV
      exact (mul_eq_zero.mp hV).resolve_left p.hE.ne'
    · by_cases hlt : X < XStar p.T
      · have hlt' : X < p.E := by simpa [XStar, hxf0] using hlt
        dsimp only [V]; rw [ite_eq_left_iff.mpr fun hge ↦ absurd hlt hge, max_eq_left (by linarith)]
      · have hge : p.E ≤ X := by simpa [XStar, hxf0, not_lt] using hlt
        have hev := optionValueFromFixed_eval p Xf v (y := Real.log (X / p.E)) (τ := 0)
          (by simp [hxf0])
        rw [hxf0, mul_one, Real.exp_log (div_pos (lt_of_lt_of_le p.hE hge) p.hE),
          mul_div_cancel₀ _ p.hE.ne', sub_zero] at hev
        dsimp only [V]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlt, hev,
          h _ (Real.log_nonneg ((one_le_div p.hE).mpr hge)), mul_zero, max_eq_right (by linarith)]
  have h_far_iff : (∀ τ ∈ Icc 0 p.T, 0 < Xf τ) →
      ((∀ t ∈ Icc 0 p.T, Tendsto (fun X ↦ V X t) atTop (𝓝 0)) ↔
        (∀ τ ∈ Icc 0 p.T, Tendsto (fun y ↦ v y τ) atTop (𝓝 0))) := by
    intro hpos
    have hev_top : ∀ t, (fun X ↦ V X t) =ᶠ[atTop] fun X ↦ optionValueFromFixed p.E p.T Xf v X t :=
      fun t ↦ Filter.Eventually.mono (eventually_ge_atTop (XStar t)) fun _ hX ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hX.not_gt
    refine ⟨fun h τ hτ ↦ (hb.2.2.2 τ (hpos τ hτ)).mp ((h (p.T - τ)
      ⟨sub_nonneg.mpr hτ.2, sub_le_self p.T hτ.1⟩).congr' (hev_top _)), fun h t ht ↦ ?_⟩
    have hτ : p.T - t ∈ Icc 0 p.T := ⟨sub_nonneg.mpr ht.2, sub_le_self p.T ht.1⟩
    have h' := (hb.2.2.2 (p.T - t) (hpos _ hτ)).mpr (h _ hτ)
    simp only [sub_sub_cancel] at h'; exact h'.congr' (hev_top t).symm
  have h_val_iff : (∀ τ ∈ Icc 0 p.T, 0 < Xf τ) →
      ((∀ t ∈ Icc 0 p.T, V (XStar t) t = p.E - XStar t) ↔
        (∀ τ ∈ Icc 0 p.T, v 0 τ = 1 - Xf τ)) := by
    intro hpos; refine ⟨fun h τ hτ ↦ ?_, fun h t ht ↦ ?_⟩
    · have h1 := h (p.T - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self p.T hτ.1⟩
      dsimp only [V] at h1; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl _)] at h1
      simpa [XStar] using (hb.1 τ (hpos τ hτ)).mp (by simpa [XStar] using h1)
    · have hτ : p.T - t ∈ Icc 0 p.T := ⟨sub_nonneg.mpr ht.2, sub_le_self p.T ht.1⟩
      dsimp only [V]; rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl _)]
      simpa [XStar] using (hb.1 (p.T - t) (hpos _ hτ)).mpr (h _ hτ)
  have h_paste_iff : (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) →
      (∀ t ∈ Icc 0 p.T, V (XStar t) t = p.E - XStar t) →
      ((∀ t ∈ Ico 0 p.T, deriv (fun u ↦ V u t) (XStar t) = -1) ↔
        (∀ τ ∈ Ioc 0 p.T, deriv (fun u ↦ v u τ) 0 = -Xf τ)) := by
    intro hpos hval; refine ⟨fun h τ hτ ↦ ?_, fun h t ht ↦ ?_⟩
    · have h1 := h (p.T - τ) ⟨sub_nonneg.mpr hτ.2, sub_lt_self p.T hτ.1⟩
      have hdiff : DifferentiableAt ℝ (fun u ↦ V u (p.T - τ)) (XStar (p.T - τ)) := by
        by_contra hn; rw [deriv_zero_of_not_differentiableAt hn] at h1; norm_num at h1
      have h_ici' : HasDerivWithinAt (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - τ))
          (-1) (Ici (XStar (p.T - τ))) (XStar (p.T - τ)) :=
        (h1 ▸ hdiff.hasDerivAt.hasDerivWithinAt).congr_of_mem
          (fun u (hu : XStar (p.T - τ) ≤ u) ↦
            (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hu.not_gt).symm) (mem_Ici.mpr le_rfl)
      have h_ici : HasDerivWithinAt (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - τ))
          (-1) (Ici (p.E * Xf τ)) (p.E * Xf τ) := by
        simpa only [XStar, sub_sub_cancel] using h_ici'
      have h_opt := (hasDerivAt_optionValueFromFixed p (hpos τ hτ)
        (hv_diff τ hτ)).hasDerivWithinAt (s := Ici (p.E * Xf τ))
      exact ((div_eq_iff (hpos τ hτ).ne').mp (by rw [← h_opt.derivWithin
        (uniqueDiffWithinAt_Ici _), h_ici.derivWithin (uniqueDiffWithinAt_Ici _)])).trans
        (by ring)
    · set τ := p.T - t; have hτ : τ ∈ Ioc 0 p.T := ⟨sub_pos.mpr ht.2, sub_le_self p.T ht.1⟩
      have h_opt := hasDerivAt_optionValueFromFixed p (hpos τ hτ) (hv_diff τ hτ)
      rw [h τ hτ, neg_div_self (hpos τ hτ).ne', sub_sub_cancel p.T t] at h_opt
      have h_ici : HasDerivWithinAt (fun u ↦ V u t) (-1) (Ici (XStar t)) (XStar t) :=
        h_opt.hasDerivWithinAt.congr_of_mem (fun u (hu : XStar t ≤ u) ↦
          ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hu.not_gt) (mem_Ici.mpr le_rfl)
      have h_iic : HasDerivWithinAt (fun u ↦ V u t) (-1) (Iic (XStar t)) (XStar t) := by
        have hlin : HasDerivAt (fun u ↦ p.E - u) (-1) (XStar t) := by
          simpa using (hasDerivAt_const (XStar t) p.E).fun_sub (hasDerivAt_id (XStar t))
        refine hlin.hasDerivWithinAt.congr_of_mem (fun u hu ↦ ?_) (mem_Iic.mpr le_rfl)
        exact (eq_or_lt_of_le hu).elim (fun e ↦ e ▸ hval t ⟨ht.1, ht.2.le⟩)
          fun hlt ↦ ite_eq_left_iff.mpr fun hge ↦ absurd hlt hge
      have h_all := h_iic.union h_ici
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h_all; exact h_all.deriv
  have h_icc_mk : Xf 0 = 1 → (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) → ∀ τ ∈ Icc 0 p.T, 0 < Xf τ :=
    fun h0 h1 τ hτ ↦ (eq_or_lt_of_le hτ.1).elim (fun e ↦ e ▸ h0.symm ▸ one_pos)
      fun hp ↦ h1 τ ⟨hp, hτ.2⟩
  rw [isAmericanPutSolution_iff, isFixedDomainAmericanPutSolution_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_⟩
  · have h1' := h_pos_iff.mp h1; have h4' := h_xf0_iff.mp h4; have h_icc := h_icc_mk h4' h1'
    exact ⟨h1', (h_pde_iff h1').mp h2, (h_term_iff h4').mp h3, h4', (h_far_iff h_icc).mp h5,
      (h_val_iff h_icc).mp h6, (h_paste_iff h1' h6).mp h7⟩
  · have h_icc := h_icc_mk h4 h1; have h6' := (h_val_iff h_icc).mpr h6
    exact ⟨h_pos_iff.mpr h1, (h_pde_iff h1).mpr h2, (h_term_iff h4).mpr h3, h_xf0_iff.mpr h4,
      (h_far_iff h_icc).mpr h5, h6', (h_paste_iff h1 h6').mpr h7,
      fun _ _ _ hX ↦ ite_eq_left_iff.mpr fun hge ↦ absurd hX.2 hge⟩

/-! ### 3. Time-Fractional Caputo–Fabrizio Fixed-Domain Model -/

/-- Time-fractional Caputo–Fabrizio fixed-domain Black–Scholes operator (`\eqref{eq4}`). -/
def cfFixedDomainOp (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (y τ : ℝ) : ℝ :=
  caputoFabrizioDeriv α (fun s ↦ v y s) τ -
    (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) y -
    (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u τ) y -
    (deriv Xf τ / Xf τ) * deriv (fun u ↦ v u τ) y + p.r * v y τ

lemma cfFixedDomainOp_def (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (y τ : ℝ) :
    cfFixedDomainOp p α Xf v y τ = caputoFabrizioDeriv α (fun s ↦ v y s) τ -
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) y -
      (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u τ) y -
      (deriv Xf τ / Xf τ) * deriv (fun u ↦ v u τ) y + p.r * v y τ := by rw [cfFixedDomainOp]

/-- Predicate expressing that `(Xf, v)` solves the Caputo–Fabrizio fixed-domain American put
free-boundary problem (`\eqref{eq4}`–`\eqref{eq7}`, lines 186–200) for `α ∈ (0, 1)`. -/
def IsCFAmericanPutSolution (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ)
    (v : ℝ → ℝ → ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) ∧
  (∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T, cfFixedDomainOp p α Xf v y τ = 0) ∧
  (∀ y ≥ (0 : ℝ), v y 0 = 0) ∧ Xf 0 = 1 ∧
  (∀ τ ∈ Icc 0 p.T, Tendsto (fun y ↦ v y τ) atTop (𝓝 0)) ∧
  (∀ τ ∈ Icc 0 p.T, v 0 τ = 1 - Xf τ) ∧ (∀ τ ∈ Ioc 0 p.T, deriv (fun u ↦ v u τ) 0 = -Xf τ)

lemma isCFAmericanPutSolution_iff (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsCFAmericanPutSolution p α Xf v ↔
      0 < α ∧ α < 1 ∧ (∀ τ ∈ Ioc 0 p.T, 0 < Xf τ) ∧
      (∀ y ∈ Ioi (0 : ℝ), ∀ τ ∈ Ioc 0 p.T, cfFixedDomainOp p α Xf v y τ = 0) ∧
      (∀ y ≥ (0 : ℝ), v y 0 = 0) ∧ Xf 0 = 1 ∧
      (∀ τ ∈ Icc 0 p.T, Tendsto (fun y ↦ v y τ) atTop (𝓝 0)) ∧
      (∀ τ ∈ Icc 0 p.T, v 0 τ = 1 - Xf τ) ∧
      (∀ τ ∈ Ioc 0 p.T, deriv (fun u ↦ v u τ) 0 = -Xf τ) := Iff.rfl

/-- Exact boundary differential relation obtained by substituting `v(0, s) = 1 - X_f(s)` on
`[0, τ]` and `∂_y v(0, τ) = -X_f(τ)` (`\eqref{eq7}`) into `\eqref{eq4}` at `y = 0`. -/
theorem cfFixedDomainOp_at_zero_eq (p : BlackScholesParams) {α τ : ℝ} (hτ : 0 ≤ τ)
    {Xf : ℝ → ℝ} (hXf : Xf τ ≠ 0) {v : ℝ → ℝ → ℝ}
    (hv0 : ∀ s ∈ Icc 0 τ, v 0 s = 1 - Xf s) (hvy0 : deriv (fun u ↦ v u τ) 0 = -Xf τ) :
    cfFixedDomainOp p α Xf v 0 τ = caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) τ -
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) 0 -
      (p.σ ^ 2 / 2) * Xf τ + deriv Xf τ + p.r := by
  have hcf : caputoFabrizioDeriv α (fun s ↦ v 0 s) τ =
      caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) τ :=
    caputoFabrizioDeriv_congr (fun s hs ↦ hv0 s (Ioo_subset_Icc_self hs))
  rw [cfFixedDomainOp_def, hcf, hv0 τ ⟨hτ, le_rfl⟩, hvy0]; field_simp [hXf]; ring

/-- Printed boundary equation operator from `\eqref{14}` (line 418) with reversed signs. -/
def printedBoundaryOp14 (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (τ : ℝ) : ℝ :=
  -caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) τ -
    (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) 0 +
    (p.σ ^ 2 / 2) * Xf τ - deriv Xf τ - p.r

lemma printedBoundaryOp14_def (p : BlackScholesParams) (α : ℝ) (Xf : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (τ : ℝ) :
    printedBoundaryOp14 p α Xf v τ = -caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) τ -
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u τ) 0 +
      (p.σ ^ 2 / 2) * Xf τ - deriv Xf τ - p.r := by rw [printedBoundaryOp14]

/-! ### 4. Sign-Slip Refutation and Non-Degenerate Witnesses -/

/-- Witness refuting `\eqref{Eeq1}` (`printedBSBackwardOp`) on `paperBenchmarkParams`. -/
theorem printedBSBackwardOp_ne_witness :
    let V : ℝ → ℝ → ℝ :=
      fun X t ↦ X ^ 2 * Real.exp (-(paperBenchmarkParams.σ ^ 2 + paperBenchmarkParams.r) * t)
    bsBackwardOp paperBenchmarkParams V 1 (1 / 2) = 0 ∧
      printedBSBackwardOp paperBenchmarkParams V 1 (1 / 2) ≠ 0 := by
  intro V; set c : ℝ := -(paperBenchmarkParams.σ ^ 2 + paperBenchmarkParams.r)
  have ht : deriv (fun s ↦ V 1 s) (1 / 2) = c * Real.exp (c * (1 / 2)) := by
    have hd := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul c).exp.deriv; simp only [id_eq] at hd
    rw [show (fun s ↦ V 1 s) = fun s ↦ Real.exp (c * s) from by ext s; simp [V, c], hd]; ring
  have hx_fn : deriv (fun u ↦ V u (1 / 2)) = fun u ↦ 2 * u * Real.exp (c * (1 / 2)) := by
    ext u; have hd := ((hasDerivAt_pow 2 u).mul_const (Real.exp (c * (1 / 2)))).deriv
    dsimp only [V]; rw [hd]; norm_num
  have hxx : iteratedDeriv 2 (fun u ↦ V u (1 / 2)) 1 = 2 * Real.exp (c * (1 / 2)) := by
    have hd := (((hasDerivAt_id (1 : ℝ)).const_mul 2).mul_const (Real.exp (c * (1 / 2)))).deriv
    simp only [id_eq] at hd; rw [iteratedDeriv_succ', iteratedDeriv_one, hx_fn, hd]; ring
  have hx1 : deriv (fun u ↦ V u (1 / 2)) 1 = 2 * Real.exp (c * (1 / 2)) := by rw [hx_fn]; ring
  have hV1 : V 1 (1 / 2) = Real.exp (c * (1 / 2)) := by simp [V, c]
  refine ⟨by rw [bsBackwardOp_def, ht, hx1, hxx, hV1]; dsimp only [c]; ring, ?_⟩
  rw [printedBSBackwardOp_def, ht, hx1, hxx, hV1]
  intro h; have h2 : 2 * c * Real.exp (c * (1 / 2)) = 0 := by rw [← h]; dsimp only [c]; ring
  simp only [c, paperBenchmarkParams_σ, paperBenchmarkParams_r] at h2
  exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne' h2

/-- Witness refuting `\eqref{14}` (`printedBoundaryOp14`) on `paperBenchmarkParams`. -/
theorem printedBoundaryOp14_ne_witness :
    let Xf : ℝ → ℝ := fun s ↦ 1 - s / 4
    let c : ℝ := 50 * ((1 / 2 : ℝ) * (1 - Real.exp (-1)) - 33 / 200)
    let v : ℝ → ℝ → ℝ := fun u s ↦ (1 - Xf s) - Xf s * u + (c / 2) * u ^ 2
    (∀ s ∈ Icc (0 : ℝ) 1, v 0 s = 1 - Xf s) ∧ deriv (fun u ↦ v u 1) 0 = -Xf 1 ∧
      cfFixedDomainOp paperBenchmarkParams (1 / 2) Xf v 0 1 = 0 ∧
      printedBoundaryOp14 paperBenchmarkParams (1 / 2) Xf v 1 ≠ 0 := by
  intro Xf c v
  have hv0 : ∀ s ∈ Icc (0 : ℝ) 1, v 0 s = 1 - Xf s := fun s _ ↦ by simp [v]
  have hvy_fn : deriv (fun u ↦ v u 1) = fun u ↦ -Xf 1 + c * u := by
    ext u; have hd := (((hasDerivAt_const u (1 - Xf 1)).fun_sub
      ((hasDerivAt_id u).const_mul (Xf 1))).fun_add ((hasDerivAt_pow 2 u).const_mul (c / 2))).deriv
    simp only [id_eq] at hd; dsimp only [v]; rw [hd]; norm_num; ring
  have hvy0 : deriv (fun u ↦ v u 1) 0 = -Xf 1 := by rw [hvy_fn]; ring
  have hvyy : iteratedDeriv 2 (fun u ↦ v u 1) 0 = c := by
    have hd := ((hasDerivAt_const 0 (-Xf 1)).fun_add ((hasDerivAt_id 0).const_mul c)).deriv
    simp only [id_eq] at hd; rw [iteratedDeriv_succ', iteratedDeriv_one, hvy_fn, hd]; ring
  have hXf_der : deriv Xf 1 = -1 / 4 := by
    have hd := ((hasDerivAt_const 1 (1 : ℝ)).fun_sub ((hasDerivAt_id 1).div_const 4)).deriv
    simp only [id_eq] at hd; change deriv (fun s ↦ 1 - s / 4) 1 = -1 / 4; rw [hd]; ring
  have hcf : caputoFabrizioDeriv (1 / 2) (fun s ↦ 1 - Xf s) 1 =
      (1 / 2 : ℝ) * (1 - Real.exp (-1)) := by
    rw [show (fun s ↦ 1 - Xf s) = fun s ↦ (1 / 4 : ℝ) * s + 0 from by ext s; dsimp [Xf]; ring,
      caputoFabrizioDeriv_linear (by norm_num) (by norm_num) (1 / 4) 0 (by norm_num)]; norm_num
  have h_cf_eq := cfFixedDomainOp_at_zero_eq paperBenchmarkParams (α := 1 / 2) (τ := 1)
    (by norm_num) (by norm_num [Xf]) hv0 hvy0
  have hXf1 : Xf 1 = 3 / 4 := by norm_num [Xf]
  refine ⟨hv0, hvy0, ?_, ?_⟩
  · rw [h_cf_eq, hcf, hvyy, hXf_der, hXf1]
    simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; dsimp only [c]; ring
  · rw [printedBoundaryOp14_def, hcf, hvyy, hXf_der, hXf1]
    simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]
    have h_exp : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    dsimp only [c]; linarith

/-- Unconditional witness instantiating PDE, boundary, and CF boundary relations. -/
theorem frontFixing_witness :
    let p := paperBenchmarkParams; let Xf : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
    let v : ℝ → ℝ → ℝ := fun y τ ↦ (1 - Xf τ + (1 - 2 * Xf τ) * y) * Real.exp (-y)
    bsBackwardOp p (optionValueFromFixed p.E p.T Xf v)
        (p.E * Xf (1 / 2) * Real.exp 1) (p.T - 1 / 2) =
      -p.E * fixedDomainBSOp p Xf v 1 (1 / 2) ∧
    (optionValueFromFixed p.E p.T Xf v (p.E * Xf (1 / 2)) (p.T - 1 / 2) =
        p.E - p.E * Xf (1 / 2) ↔ v 0 (1 / 2) = 1 - Xf (1 / 2)) ∧
    (deriv (fun u ↦ optionValueFromFixed p.E p.T Xf v u (p.T - 1 / 2)) (p.E * Xf (1 / 2)) = -1 ↔
      deriv (fun u ↦ v u (1 / 2)) 0 = -Xf (1 / 2)) ∧
    (optionValueFromFixed p.E p.T Xf v (p.E * Real.exp 1) p.T =
        max (p.E - p.E * Real.exp 1) 0 ↔ v 1 0 = if (0 : ℝ) ≤ 1 then 0 else 1 - Real.exp 1) ∧
    (Tendsto (fun X ↦ optionValueFromFixed p.E p.T Xf v X (p.T - 1 / 2)) atTop (𝓝 0) ↔
      Tendsto (fun y ↦ v y (1 / 2)) atTop (𝓝 0)) ∧
    v 0 (1 / 2) = 1 - Xf (1 / 2) ∧ deriv (fun u ↦ v u (1 / 2)) 0 = -Xf (1 / 2) ∧
    cfFixedDomainOp p (1 / 2) Xf v 0 (1 / 2) = caputoFabrizioDeriv (1 / 2) (fun s ↦ 1 - Xf s)
      (1 / 2) - (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u (1 / 2)) 0 -
      (p.σ ^ 2 / 2) * Xf (1 / 2) + deriv Xf (1 / 2) + p.r := by
  intro p Xf v
  have hXf_pos : 0 < Xf (1 / 2) := Real.exp_pos _
  have hXf_diff : DifferentiableAt ℝ Xf (1 / 2) := by dsimp only [Xf]; fun_prop
  have hv0_all : ∀ s ∈ Icc (0 : ℝ) (1 / 2), v 0 s = 1 - Xf s := fun s _ ↦ by simp [v]
  have hvy_has : HasDerivAt (fun u ↦ v u (1 / 2)) (-Xf (1 / 2)) 0 := by
    have h := ((hasDerivAt_const 0 (1 - Xf (1 / 2))).fun_add ((hasDerivAt_id 0).const_mul
      (1 - 2 * Xf (1 / 2)))).mul (hasDerivAt_id (0 : ℝ)).neg.exp
    refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq, neg_zero, Real.exp_zero]; ring
  have hb := frontFixing_boundary_equiv p (Xf := Xf) (v := v)
  exact ⟨frontFixing_pde_equiv p hXf_pos hXf_diff (by dsimp only [v, Xf]; fun_prop),
    hb.1 (1 / 2) hXf_pos, hb.2.1 (1 / 2) hXf_pos hvy_has.differentiableAt,
    hb.2.2.1 (by simp [Xf]) 1, hb.2.2.2 (1 / 2) hXf_pos,
    hv0_all (1 / 2) (by norm_num), hvy_has.deriv,
    cfFixedDomainOp_at_zero_eq p (by norm_num) hXf_pos.ne' hv0_all hvy_has.deriv⟩

end

end Papers.arxiv_2512_06214
