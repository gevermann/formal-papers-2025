module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Nonlinear Volterra Integral Operator and Global Linearized Invertibility

This module formalizes the functional-analytic setting on the Banach space $C([0, T], \mathbb{R})$
equipped with the supremum norm $\|u\|_\infty = \max_{t \in [0, T]} |u(t)|$, the nonlinear
Volterra residual operator
$$F(u)(t) = u(t) - b - \int_0^t K(t, s, u(s))\,ds,$$
its linearized operator
$$(F'(u) v)(t) = v(t) - \int_0^t \frac{\partial K}{\partial u}(t, s, u(s))\,v(s)\,ds,$$
and unconditional global invertibility of $F'(u)$ as a continuous linear equivalence with
Grönwall–Neumann inverse norm bound $\|[F'(u)]^{-1}\| \le \exp(B T)$. Fréchet
differentiability of $F$, Lipschitz continuity of $F'$ in $u$, and uniqueness of continuous
Volterra solutions are formalized in `Papers.arxiv_2510_27302.VolterraCalculus`.

## Main declarations

* `Papers.arxiv_2510_27302.extendVolterraFn`: continuous clamping extension of
  `u : C(Set.Icc (0 : ℝ) T, ℝ)` to `ℝ → ℝ` via `Set.projIcc`.
* `Papers.arxiv_2510_27302.exists_max_abs_eq_norm`: attainment of the supremum norm on
  `C(Set.Icc (0 : ℝ) T, ℝ)`.
* `Papers.arxiv_2510_27302.intervalIntegrable_volterraKernel`,
  `Papers.arxiv_2510_27302.intervalIntegrable_volterraLinearIntegrand`: interval integrability
  of the nonlinear and linearized Volterra integrands on `[0, t]`.
* `Papers.arxiv_2510_27302.volterraIntegralMap`,
  `Papers.arxiv_2510_27302.volterraResidual`,
  `Papers.arxiv_2510_27302.volterraResidual_eq_zero_iff`: nonlinear Volterra integral map,
  residual operator `F`, and equivalence of `F(u) = 0` with the Volterra integral equation.
* `Papers.arxiv_2510_27302.volterraLinearIntegralCLM`,
  `Papers.arxiv_2510_27302.volterraLinearDerivCLM`,
  `Papers.arxiv_2510_27302.norm_volterraLinearDerivCLM_le`,
  `Papers.arxiv_2510_27302.volterraLinearDerivCLE`,
  `Papers.arxiv_2510_27302.isInvertible_volterraLinearDerivCLM`,
  `Papers.arxiv_2510_27302.norm_volterraLinearDerivCLE_symm_le`,
  `Papers.arxiv_2510_27302.norm_inverse_volterraLinearDerivCLM_le`: linearized Volterra
  operator `F'(u)`, operator-norm bound, global invertibility, and exponential inverse-norm bound.

## Source correspondence

* `\label{eq:volterra}` (`template.tex`, lines 139–143):
  `Papers.arxiv_2510_27302.volterraResidual_eq_zero_iff`.
* Section `\label{sec:theory}` (`template.tex`, lines 180–194):
  `Papers.arxiv_2510_27302.exists_max_abs_eq_norm`,
  `Papers.arxiv_2510_27302.volterraResidual`,
  `Papers.arxiv_2510_27302.volterraLinearDerivCLM`,
  `Papers.arxiv_2510_27302.volterraLinearDerivCLE`,
  `Papers.arxiv_2510_27302.isInvertible_volterraLinearDerivCLM`.
-/

public section

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped NNReal

/-! ### 1. Extension of `C([0, T], ℝ)` Maps, Norm Attainment, and Integral Continuity -/

section BasicExtension

variable {T : ℝ}

/-- Continuous clamping extension of `u : C(Set.Icc (0 : ℝ) T, ℝ)` to `ℝ → ℝ` via
`Set.projIcc 0 T hT`. -/
@[expose] noncomputable def extendVolterraFn (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ))
    (s : ℝ) : ℝ :=
  u (Set.projIcc 0 T hT s)

theorem extendVolterraFn_def (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    extendVolterraFn hT u = fun s ↦ u (Set.projIcc 0 T hT s) := rfl

@[simp, grind =]
theorem extendVolterraFn_apply (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ)) (s : ℝ) :
    extendVolterraFn hT u s = u (Set.projIcc 0 T hT s) := rfl

/-- Inside `[0, T]`, `extendVolterraFn hT u` agrees with `u`. -/
theorem extendVolterraFn_of_mem (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    extendVolterraFn hT u s = u ⟨s, hs⟩ := by
  rw [extendVolterraFn_apply, Set.projIcc_of_mem hT hs]

/-- Continuity of the clamped extension `extendVolterraFn hT u` on `ℝ`. -/
theorem continuous_extendVolterraFn (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Continuous (extendVolterraFn hT u) :=
  u.continuous.comp continuous_projIcc

/-- Attainment of the supremum norm `‖u‖ = max_{t ∈ [0, T]} |u(t)|` on the nonempty compact
interval `[0, T]`. -/
theorem exists_max_abs_eq_norm (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ∃ t : Set.Icc (0 : ℝ) T,
      ‖u‖ = |u t| ∧ IsMaxOn (fun t : Set.Icc (0 : ℝ) T ↦ |u t|) Set.univ t := by
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) T)).Nonempty := ⟨⟨0, left_mem_Icc.mpr hT⟩, mem_univ _⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn hne (u.continuous.abs.continuousOn)
  refine ⟨t, le_antisymm ?_ ?_, ht⟩
  · exact (ContinuousMap.norm_le u (abs_nonneg (u t))).2 fun s ↦ by
      have hts : |u s| ≤ |u t| := ht (mem_univ s)
      simpa only [Real.norm_eq_abs] using hts
  · simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm t

/-- Continuity on `ℝ` of the clamped integrand `p ↦ K (proj t) (proj s) (u (proj s))` when
`K` is continuous on `[0, T] × [0, T] × ℝ`. -/
private lemma continuous_clampedKernel (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦
      K (Set.projIcc 0 T hT p.1 : ℝ) (Set.projIcc 0 T hT p.2 : ℝ)
        (u (Set.projIcc 0 T hT p.2))) := by
  let hmap : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦
    ((Set.projIcc 0 T hT p.1 : ℝ), ((Set.projIcc 0 T hT p.2 : ℝ), u (Set.projIcc 0 T hT p.2)))
  have hmap_cont : Continuous hmap := by
    refine Continuous.prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)) ?_
    exact Continuous.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      (u.continuous.comp (continuous_projIcc.comp continuous_snd))
  exact hK.comp_continuous hmap_cont fun p ↦
    ⟨(Set.projIcc 0 T hT p.1).2, ⟨(Set.projIcc 0 T hT p.2).2, mem_univ _⟩⟩

/-- Continuity on `Set.Icc (0 : ℝ) T` of `t ↦ ∫ s in 0..t, K t s (u (projIcc 0 T hT s))` whenever
`K` is continuous on `[0, T] × [0, T] × ℝ` and `u : C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem continuous_volterraIntegral (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Continuous (fun t : Set.Icc (0 : ℝ) T ↦
      ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s))) := by
  let G : ℝ → ℝ → ℝ := fun r s ↦
    K (Set.projIcc 0 T hT r : ℝ) (Set.projIcc 0 T hT s : ℝ) (u (Set.projIcc 0 T hT s))
  have hG : Continuous (Function.uncurry G) := continuous_clampedKernel hT K hK u
  have hparam : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, G r s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_id
  refine (hparam.comp continuous_subtype_val).congr fun t ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.2.1] at hs
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
  simp only [Set.projIcc_of_mem hT t.2, Set.projIcc_of_mem hT hsT]

/-- Integrability of `s ↦ K t s (u (projIcc 0 T hT s))` on `0..t` for `t ∈ [0, T]`. -/
theorem intervalIntegrable_volterraKernel (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s ↦ K (t : ℝ) s (u (Set.projIcc 0 T hT s))) volume 0 (t : ℝ) := by
  have hcont : ContinuousOn (fun s ↦ K (t : ℝ) s (u (Set.projIcc 0 T hT s)))
      (Set.uIcc (0 : ℝ) (t : ℝ)) := by
    have hsub : Set.uIcc (0 : ℝ) (t : ℝ) ⊆ Set.Icc (0 : ℝ) T := by
      rw [uIcc_of_le t.2.1]
      exact Icc_subset_Icc_right t.2.2
    have hmap : Continuous (fun s : ℝ ↦ ((t : ℝ), (s, u (Set.projIcc 0 T hT s)))) := by
      refine Continuous.prodMk continuous_const ?_
      exact Continuous.prodMk continuous_id (u.continuous.comp continuous_projIcc)
    exact (hK.comp hmap.continuousOn fun s hs ↦ ⟨t.2, ⟨hsub hs, mem_univ _⟩⟩)
  exact hcont.intervalIntegrable

end BasicExtension

/-! ### 2. Nonlinear Volterra Integral Map and Residual Operator -/

section NonlinearOperator

variable {T : ℝ}

/-- The nonlinear Volterra integral operator on `C(Set.Icc (0 : ℝ) T, ℝ)` sending `u` to
`t ↦ ∫ s in 0..t, K t s (u (projIcc 0 T hT s))`. -/
@[expose] noncomputable def volterraIntegralMap (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s))
  continuous_toFun := continuous_volterraIntegral hT K hK u

theorem volterraIntegralMap_def (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (volterraIntegralMap hT K hK u : Set.Icc (0 : ℝ) T → ℝ) =
      fun t : Set.Icc (0 : ℝ) T ↦
        ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s)) := rfl

@[simp, grind =]
theorem volterraIntegralMap_apply (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraIntegralMap hT K hK u t =
      ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s)) := rfl

/-- The nonlinear Volterra integral operator vanishes at `t = 0`. -/
@[grind =]
theorem volterraIntegralMap_zero_apply (hT : 0 ≤ T) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraIntegralMap hT K hK u ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
  simp [volterraIntegralMap_apply]

/-- The nonlinear Volterra residual operator `F : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ)`
defined by `F(u)(t) = u(t) - b - ∫ s in 0..t, K t s (u (projIcc 0 T hT s))`. -/
@[expose] noncomputable def volterraResidual (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  u - ContinuousMap.const (Set.Icc (0 : ℝ) T) b - volterraIntegralMap hT K hK u

theorem volterraResidual_def (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    volterraResidual hT b K hK =
      fun u ↦ u - ContinuousMap.const (Set.Icc (0 : ℝ) T) b - volterraIntegralMap hT K hK u := rfl

@[simp, grind =]
theorem volterraResidual_apply (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraResidual hT b K hK u t =
      u t - b - ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s)) := rfl

/-- Evaluation of `volterraResidual hT b K hK u` at `t = 0` equals `u 0 - b`. -/
@[grind =]
theorem volterraResidual_zero_apply (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraResidual hT b K hK u ⟨0, left_mem_Icc.mpr hT⟩ =
      u ⟨0, left_mem_Icc.mpr hT⟩ - b := by
  simp [volterraResidual_apply]

/-- Equivalence between zeros of `volterraResidual` and solutions of the nonlinear Volterra
integral equation `u(t) = b + ∫ s in 0..t, K t s (u s)`. -/
theorem volterraResidual_eq_zero_iff (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraResidual hT b K hK u = 0 ↔
      ∀ t : Set.Icc (0 : ℝ) T,
        u t = b + ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s (u (Set.projIcc 0 T hT s)) := by
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun t ↦ ?_
  simp only [volterraResidual_apply, ContinuousMap.zero_apply]
  constructor <;> intro h <;> linarith

end NonlinearOperator

/-! ### 3. Linearized Volterra Derivative Operator and Global Invertibility -/

section LinearDerivative

variable {T : ℝ}

/-- Helper continuous map for the linearized integral term
`v ↦ (t ↦ ∫ s in 0..t, K_u t s (u (proj s)) * v (proj s))`. -/
private noncomputable def volterraLinearIntegralMap (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t :=
    ∫ s in (0 : ℝ)..(t : ℝ),
      K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)
  continuous_toFun := by
    let G : ℝ → ℝ → ℝ := fun r s ↦
      K_u (Set.projIcc 0 T hT r : ℝ) (Set.projIcc 0 T hT s : ℝ) (u (Set.projIcc 0 T hT s)) *
        v (Set.projIcc 0 T hT s)
    have hKu_cont : Continuous (fun p : ℝ × ℝ ↦
        K_u (Set.projIcc 0 T hT p.1 : ℝ) (Set.projIcc 0 T hT p.2 : ℝ)
          (u (Set.projIcc 0 T hT p.2))) :=
      continuous_clampedKernel hT K_u hKu u
    have hv_cont : Continuous (fun p : ℝ × ℝ ↦ v (Set.projIcc 0 T hT p.2)) :=
      v.continuous.comp (continuous_projIcc.comp continuous_snd)
    have hG : Continuous (Function.uncurry G) := hKu_cont.mul hv_cont
    have hparam : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, G r s :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_id
    refine (hparam.comp continuous_subtype_val).congr fun t ↦ ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    simp only [Set.projIcc_of_mem hT t.2, Set.projIcc_of_mem hT hsT]

/-- Integrability of `s ↦ K_u t s (u (projIcc 0 T hT s)) * v (projIcc 0 T hT s)` on `0..t` for
`t ∈ [0, T]`. -/
theorem intervalIntegrable_volterraLinearIntegrand (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    IntervalIntegrable
      (fun s ↦ K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s))
      volume 0 (t : ℝ) := by
  have hsub : Set.uIcc (0 : ℝ) (t : ℝ) ⊆ Set.Icc (0 : ℝ) T := by
    rw [uIcc_of_le t.2.1]
    exact Icc_subset_Icc_right t.2.2
  have hmap : Continuous (fun s : ℝ ↦ ((t : ℝ), (s, u (Set.projIcc 0 T hT s)))) :=
    Continuous.prodMk continuous_const
      (Continuous.prodMk continuous_id (u.continuous.comp continuous_projIcc))
  have h1 : ContinuousOn (fun s ↦ K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)))
      (Set.uIcc (0 : ℝ) (t : ℝ)) :=
    hKu.comp hmap.continuousOn fun s hs ↦ ⟨t.2, ⟨hsub hs, mem_univ _⟩⟩
  have h2 : ContinuousOn (fun s ↦ v (Set.projIcc 0 T hT s)) (Set.uIcc (0 : ℝ) (t : ℝ)) :=
    (v.continuous.comp continuous_projIcc).continuousOn
  exact (h1.mul h2).intervalIntegrable

/-- Linearized Volterra integral operator `v ↦ (t ↦ ∫ s in 0..t, K_u t s (u s) v(s))` as a
continuous linear map on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
noncomputable def volterraLinearIntegralCLM (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  let L : C(Set.Icc (0 : ℝ) T, ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
    { toFun := volterraLinearIntegralMap hT K_u hKu u
      map_add' := fun v₁ v₂ ↦ ContinuousMap.ext fun t ↦ by
        simp only [volterraLinearIntegralMap, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hi₁ := intervalIntegrable_volterraLinearIntegrand hT K_u hKu u v₁ t
        have hi₂ := intervalIntegrable_volterraLinearIntegrand hT K_u hKu u v₂ t
        simp_rw [mul_add]
        exact intervalIntegral.integral_add hi₁ hi₂
      map_smul' := fun c v ↦ ContinuousMap.ext fun t ↦ by
        simp only [volterraLinearIntegralMap, ContinuousMap.coe_mk, RingHom.id_apply,
          ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm _ c _]
        exact intervalIntegral.integral_const_mul c _ }
  have hcompact : IsCompact ((Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (0 : ℝ) T)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_Ku : ContinuousOn
      (fun p : ℝ × ℝ ↦ K_u p.1 p.2 (u (Set.projIcc 0 T hT p.2)))
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (0 : ℝ) T)) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, (p.2, u (Set.projIcc 0 T hT p.2)))) :=
      Continuous.prodMk continuous_fst
        (Continuous.prodMk continuous_snd
          (u.continuous.comp (continuous_projIcc.comp continuous_snd)))
    exact hKu.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, ⟨hp.2, mem_univ _⟩⟩
  let M : ℝ := Classical.choose (hcompact.exists_bound_of_continuousOn hcont_Ku)
  have hM : ∀ p ∈ (Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (0 : ℝ) T),
      ‖K_u p.1 p.2 (u (Set.projIcc 0 T hT p.2))‖ ≤ M :=
    Classical.choose_spec (hcompact.exists_bound_of_continuousOn hcont_Ku)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (0, 0) ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr hT⟩)
  L.mkContinuous (T * M) fun v ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
    change |volterraLinearIntegralMap hT K_u hKu u v t| ≤ (T * M) * ‖v‖
    dsimp [volterraLinearIntegralMap]
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
        ‖K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)‖ ≤ M * ‖v‖ := by
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
      have hk := hM ((t : ℝ), s) ⟨t.2, hsT⟩
      have hv : |v (Set.projIcc 0 T hT s)| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm (Set.projIcc 0 T hT s)
      rw [Real.norm_eq_abs, abs_mul]
      rw [Real.norm_eq_abs] at hk
      exact mul_le_mul hk hv (abs_nonneg _) hM0
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (f := fun s ↦ K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s))
      (C := M * ‖v‖) fun s hs ↦ hbound s (by
        rw [Set.uIoc_of_le t.2.1] at hs
        exact Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1), sub_zero] at hint
    calc |∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)|
        ≤ (M * ‖v‖) * (t : ℝ) := hint
      _ ≤ (M * ‖v‖) * T := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
      _ = (T * M) * ‖v‖ := by ring

/-- Definitional expansion of `volterraLinearIntegralCLM`. -/
theorem volterraLinearIntegralCLM_def (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (volterraLinearIntegralCLM hT K_u hKu u v : Set.Icc (0 : ℝ) T → ℝ) =
      fun t : Set.Icc (0 : ℝ) T ↦
        ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s) := by
  ext t
  rfl

/-- Pointwise evaluation of `volterraLinearIntegralCLM`. -/
@[simp, grind =]
theorem volterraLinearIntegralCLM_apply (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraLinearIntegralCLM hT K_u hKu u v t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s) := by
  rfl

/-- The linearized Volterra derivative operator `F'(u) : C([0, T], ℝ) →L[ℝ] C([0, T], ℝ)` given by
`(F'(u) v)(t) = v(t) - ∫ s in 0..t, K_u t s (u (projIcc 0 T hT s)) * v (projIcc 0 T hT s)`. -/
@[expose] noncomputable def volterraLinearDerivCLM (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  ContinuousLinearMap.id ℝ (C(Set.Icc (0 : ℝ) T, ℝ)) -
    volterraLinearIntegralCLM hT K_u hKu u

theorem volterraLinearDerivCLM_def (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraLinearDerivCLM hT K_u hKu u =
      ContinuousLinearMap.id ℝ (C(Set.Icc (0 : ℝ) T, ℝ)) -
        volterraLinearIntegralCLM hT K_u hKu u := rfl

@[simp, grind =]
theorem volterraLinearDerivCLM_apply (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraLinearDerivCLM hT K_u hKu u v t =
      v t - ∫ s in (0 : ℝ)..(t : ℝ),
        K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s) := by
  simp only [volterraLinearDerivCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousMap.sub_apply, volterraLinearIntegralCLM_apply]

/-- Evaluation of `volterraLinearDerivCLM hT K_u hKu u v` at `t = 0` equals `v 0`. -/
@[grind =]
theorem volterraLinearDerivCLM_zero_apply (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraLinearDerivCLM hT K_u hKu u v ⟨0, left_mem_Icc.mpr hT⟩ =
      v ⟨0, left_mem_Icc.mpr hT⟩ := by
  simp [volterraLinearDerivCLM_apply]

/-- Operator-norm bound `‖volterraLinearDerivCLM hT K_u hKu u‖ ≤ 1 + T * M` when `|K_u| ≤ M` on
`[0, T] × [0, T]` along `u`. -/
theorem norm_volterraLinearDerivCLM_le (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u ⟨s, hs⟩)| ≤ M) :
    ‖volterraLinearDerivCLM hT K_u hKu u‖ ≤ 1 + T * M := by
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT) 0 (left_mem_Icc.mpr hT))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  rw [volterraLinearDerivCLM_apply, Real.norm_eq_abs]
  have hvt : |v t| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm t
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)‖ ≤ M * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hk : |K_u (t : ℝ) s (u (Set.projIcc 0 T hT s))| ≤ M := by
      simpa only [Set.projIcc_of_mem hT hsT] using hM (t : ℝ) t.2 s hsT
    have hv : |v (Set.projIcc 0 T hT s)| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm (Set.projIcc 0 T hT s)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hk hv (abs_nonneg _) hM0
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1), sub_zero] at hint
  calc |v t - ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)|
      ≤ |v t| + |∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)| := abs_sub _ _
    _ ≤ ‖v‖ + (M * ‖v‖) * (t : ℝ) := add_le_add hvt hint
    _ ≤ ‖v‖ + (M * ‖v‖) * T := by gcongr; exact t.2.2
    _ = (1 + T * M) * ‖v‖ := by ring

/-- Operator-valued linear Volterra kernel on `ℝ` associated with `(K_u, u)`. -/
private noncomputable def linearDerivKernel (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  K_u (Set.projIcc 0 T hT t : ℝ) (Set.projIcc 0 T hT s : ℝ) (u (Set.projIcc 0 T hT s)) •
    ContinuousLinearMap.id ℝ ℝ

private lemma continuousOn_linearDerivKernel (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ContinuousOn (linearDerivKernel hT K_u u).uncurry
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) := by
  have hscalar : Continuous (fun p : ℝ × ℝ ↦
      K_u (Set.projIcc 0 T hT p.1 : ℝ) (Set.projIcc 0 T hT p.2 : ℝ)
        (u (Set.projIcc 0 T hT p.2))) :=
    continuous_clampedKernel hT K_u hKu u
  exact (hscalar.smul (continuous_const : Continuous fun _ : ℝ × ℝ ↦
    ContinuousLinearMap.id ℝ ℝ)).continuousOn

private lemma volterraLinearDerivCLM_eq_sub_volterraOp (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    volterraLinearDerivCLM hT K_u hKu u v ⟨t, ht⟩ =
      extendVolterraFn hT v t -
        volterraOp (linearDerivKernel hT K_u u) 0 (extendVolterraFn hT v) t := by
  rw [volterraLinearDerivCLM_apply, extendVolterraFn_of_mem hT v ht, volterraOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  simp [linearDerivKernel, extendVolterraFn_apply, Set.projIcc_of_mem hT ht,
    Set.projIcc_of_mem hT hsT]

private noncomputable def volterraLinearDerivInvFun (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u g : C(Set.Icc (0 : ℝ) T, ℝ)) : C(Set.Icc (0 : ℝ) T, ℝ) where
  toFun t :=
    volterraNeumannSolution (linearDerivKernel hT K_u u) 0 (extendVolterraFn hT g) (t : ℝ)
  continuous_toFun := by
    have hcont : ContinuousOn
        (volterraNeumannSolution (linearDerivKernel hT K_u u) 0 (extendVolterraFn hT g))
        (Set.Icc (0 : ℝ) T) :=
      continuousOn_volterraNeumannSolution hT (continuousOn_linearDerivKernel hT K_u hKu u)
        (continuous_extendVolterraFn hT g).continuousOn
    exact continuousOn_iff_continuous_domRestrict.mp hcont

private lemma volterraLinearDerivCLM_invFun_right (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u g : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraLinearDerivCLM hT K_u hKu u (volterraLinearDerivInvFun hT K_u hKu u g) = g := by
  have hsol : IsVolterraSecondKindSolutionOn (linearDerivKernel hT K_u u) 0 T
      (extendVolterraFn hT g)
      (volterraNeumannSolution (linearDerivKernel hT K_u u) 0 (extendVolterraFn hT g)) :=
    isVolterraSecondKindSolutionOn_volterraNeumannSolution hT
      (continuousOn_linearDerivKernel hT K_u hKu u)
      (continuous_extendVolterraFn hT g).continuousOn
  ext t
  rw [volterraLinearDerivCLM_eq_sub_volterraOp hT K_u hKu u _ t.2]
  have heqOn : EqOn (extendVolterraFn hT (volterraLinearDerivInvFun hT K_u hKu u g))
      (volterraNeumannSolution (linearDerivKernel hT K_u u) 0 (extendVolterraFn hT g))
      (Set.Icc (0 : ℝ) T) := fun s hs ↦ by
    rw [extendVolterraFn_of_mem hT _ hs]
    rfl
  rw [heqOn t.2, volterraOp_congr_Icc hT heqOn t.2, hsol.2 t.1 t.2,
    extendVolterraFn_of_mem hT g t.2]

private lemma volterraLinearDerivCLM_invFun_left (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) :
    volterraLinearDerivInvFun hT K_u hKu u (volterraLinearDerivCLM hT K_u hKu u v) = v := by
  have hK_cont := continuousOn_linearDerivKernel hT K_u hKu u
  let f : ℝ → ℝ := extendVolterraFn hT (volterraLinearDerivCLM hT K_u hKu u v)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) T) :=
    (continuous_extendVolterraFn hT _).continuousOn
  have hv_sol : IsVolterraSecondKindSolutionOn (linearDerivKernel hT K_u u) 0 T f
      (extendVolterraFn hT v) := by
    refine ⟨(continuous_extendVolterraFn hT v).continuousOn, fun t ht ↦ ?_⟩
    rw [← volterraLinearDerivCLM_eq_sub_volterraOp hT K_u hKu u v ht]
    exact (extendVolterraFn_of_mem hT _ ht).symm
  ext t
  change volterraNeumannSolution (linearDerivKernel hT K_u u) 0 f t.1 = v t
  rw [← hv_sol.eq_volterraNeumannSolution hT hK_cont hf_cont t.2, extendVolterraFn_of_mem hT v t.2]

private lemma norm_volterraLinearDerivInvFun_le (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u g : C(Set.Icc (0 : ℝ) T, ℝ)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u ⟨s, hs⟩)| ≤ B) :
    ‖volterraLinearDerivInvFun hT K_u hKu u g‖ ≤ Real.exp (B * T) * ‖g‖ := by
  have hB0 : 0 ≤ B :=
    (abs_nonneg _).trans (hB 0 (left_mem_Icc.mpr hT) 0 (left_mem_Icc.mpr hT))
  have hK_cont := continuousOn_linearDerivKernel hT K_u hKu u
  have hg_cont : ContinuousOn (extendVolterraFn hT g) (Set.Icc (0 : ℝ) T) :=
    (continuous_extendVolterraFn hT g).continuousOn
  have hsol := isVolterraSecondKindSolutionOn_volterraNeumannSolution hT hK_cont hg_cont
  have hKM : ∀ t' ∈ Set.Icc (0 : ℝ) T, ∀ s' ∈ Set.Icc (0 : ℝ) T,
      ‖linearDerivKernel hT K_u u t' s'‖ ≤ B := by
    intro t' ht' s' hs'
    simp only [linearDerivKernel, Set.projIcc_of_mem hT ht', Set.projIcc_of_mem hT hs',
      norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    exact hB t' ht' s' hs'
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  have hle := hsol.norm_le_exp hK_cont hKM hg_cont t.2 fun s _ ↦ by
    simpa only [Real.norm_eq_abs, extendVolterraFn_apply] using
      g.norm_coe_le_norm (Set.projIcc 0 T hT s)
  have hexp : Real.exp (B * (t.1 - 0)) ≤ Real.exp (B * T) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left t.2.2 hB0
  calc ‖volterraLinearDerivInvFun hT K_u hKu u g t‖
      ≤ ‖g‖ * Real.exp (B * (t.1 - 0)) := hle
    _ ≤ ‖g‖ * Real.exp (B * T) := mul_le_mul_of_nonneg_left hexp (norm_nonneg g)
    _ = Real.exp (B * T) * ‖g‖ := mul_comm _ _

private noncomputable def volterraLinearDerivInvCLM (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  have hcompact : IsCompact ((Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (0 : ℝ) T)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_Ku : ContinuousOn
      (fun p : ℝ × ℝ ↦ K_u p.1 p.2 (u (Set.projIcc 0 T hT p.2)))
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (0 : ℝ) T)) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, (p.2, u (Set.projIcc 0 T hT p.2)))) :=
      Continuous.prodMk continuous_fst
        (Continuous.prodMk continuous_snd
          (u.continuous.comp (continuous_projIcc.comp continuous_snd)))
    exact hKu.comp hmap.continuousOn fun p hp ↦ ⟨hp.1, ⟨hp.2, mem_univ _⟩⟩
  let B : ℝ := Classical.choose (hcompact.exists_bound_of_continuousOn hcont_Ku)
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u ⟨s, hs⟩)| ≤ B := fun t ht s hs ↦ by
    have hb := Classical.choose_spec (hcompact.exists_bound_of_continuousOn hcont_Ku)
      (t, s) ⟨ht, hs⟩
    simpa only [Real.norm_eq_abs, Set.projIcc_of_mem hT hs] using hb
  let invLM : C(Set.Icc (0 : ℝ) T, ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
    { toFun := volterraLinearDerivInvFun hT K_u hKu u
      map_add' := fun g₁ g₂ ↦ by
        apply Function.LeftInverse.injective (volterraLinearDerivCLM_invFun_left hT K_u hKu u)
        rw [map_add, volterraLinearDerivCLM_invFun_right, volterraLinearDerivCLM_invFun_right,
          volterraLinearDerivCLM_invFun_right]
      map_smul' := fun c g ↦ by
        apply Function.LeftInverse.injective (volterraLinearDerivCLM_invFun_left hT K_u hKu u)
        rw [map_smul, RingHom.id_apply, volterraLinearDerivCLM_invFun_right,
          volterraLinearDerivCLM_invFun_right] }
  invLM.mkContinuous (Real.exp (B * T)) fun g ↦
    norm_volterraLinearDerivInvFun_le hT K_u hKu u g hB

/-- Global invertibility of the linearized Volterra derivative operator `volterraLinearDerivCLM`
as a continuous linear equivalence `C([0, T], ℝ) ≃L[ℝ] C([0, T], ℝ)`. -/
noncomputable def volterraLinearDerivCLE (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    C(Set.Icc (0 : ℝ) T, ℝ) ≃L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (volterraLinearDerivCLM hT K_u hKu u)
    (volterraLinearDerivInvCLM hT K_u hKu u)
    (volterraLinearDerivCLM_invFun_left hT K_u hKu u)
    (volterraLinearDerivCLM_invFun_right hT K_u hKu u)

@[simp]
theorem coe_volterraLinearDerivCLE (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (volterraLinearDerivCLE hT K_u hKu u :
        C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ)) =
      volterraLinearDerivCLM hT K_u hKu u := by
  ext v t
  rfl

@[simp, grind =]
theorem volterraLinearDerivCLE_apply (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u v : C(Set.Icc (0 : ℝ) T, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    volterraLinearDerivCLE hT K_u hKu u v t =
      volterraLinearDerivCLM hT K_u hKu u v t := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_volterraLinearDerivCLE]

/-- The linearized Volterra derivative operator `volterraLinearDerivCLM hT K_u hKu u` is globally
invertible for every `u : C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem isInvertible_volterraLinearDerivCLM (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (volterraLinearDerivCLM hT K_u hKu u).IsInvertible :=
  ⟨volterraLinearDerivCLE hT K_u hKu u, coe_volterraLinearDerivCLE hT K_u hKu u⟩

/-- Explicit Grönwall–Neumann bound on the inverse operator norm of `volterraLinearDerivCLE`:
if `|K_u t s (u s)| ≤ B` for `t, s ∈ [0, T]`, then `‖(F'(u))⁻¹‖ ≤ exp (B * T)`. -/
theorem norm_volterraLinearDerivCLE_symm_le (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u ⟨s, hs⟩)| ≤ B) :
    ‖((volterraLinearDerivCLE hT K_u hKu u).symm :
        C(Set.Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ))‖ ≤ Real.exp (B * T) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun g ↦ ?_
  have hsymm : (volterraLinearDerivCLE hT K_u hKu u).symm g =
      volterraLinearDerivInvFun hT K_u hKu u g := by
    apply (volterraLinearDerivCLE hT K_u hKu u).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearEquiv.coe_coe,
      coe_volterraLinearDerivCLE]
    exact (volterraLinearDerivCLM_invFun_right hT K_u hKu u g).symm
  change ‖(volterraLinearDerivCLE hT K_u hKu u).symm g‖ ≤ Real.exp (B * T) * ‖g‖
  rw [hsymm]
  exact norm_volterraLinearDerivInvFun_le hT K_u hKu u g hB

/-- Explicit Grönwall–Neumann bound on `(volterraLinearDerivCLM hT K_u hKu u).inverse`:
`‖(volterraLinearDerivCLM hT K_u hKu u).inverse‖ ≤ Real.exp (B * T)`. -/
theorem norm_inverse_volterraLinearDerivCLM_le (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u ⟨s, hs⟩)| ≤ B) :
    ‖(volterraLinearDerivCLM hT K_u hKu u).inverse‖ ≤ Real.exp (B * T) := by
  rw [← coe_volterraLinearDerivCLE hT K_u hKu u, ContinuousLinearMap.inverse_equiv]
  exact norm_volterraLinearDerivCLE_symm_le hT K_u hKu u hB

end LinearDerivative

end Papers.arxiv_2510_27302
