/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Li, Deren Han, Tanxing Wang, Xingju
   Cai, "Research on the descent direction of prediction correction algorithms for
   pseudo-convex/convex optimization problems", arXiv:2512.04575,
   https://arxiv.org/abs/2512.04575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2512_04575.ConvexIPC
public import Papers.arxiv_2512_04575.PseudoConvexIPC

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Intended-Domain Witnesses on Two-Dimensional Euclidean Space

This module constructs concrete, non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` verifying
joint satisfiability of the standing assumptions, parameter bundles, convergence and ergodic-rate
theorems, fixed-stepsize alignment, and directional rotation geometry across
`Papers.arxiv_2512_04575`:

1. **Non-convex smooth pseudo-convex 2D witness**: a shifted and scaled inverted-Gaussian objective
   `pcObj2` centered at `pcCenter2 = !₂[1, -2]` with `2`-Lipschitz gradient `pcGrad2`, verified to
   satisfy `IsPseudoConvexOptProblem 2 pcObj2 pcGrad2` while failing global convexity
   (`not_convexOn_pcObj2`), instantiating Algorithm 1 (`alg1Params_2D`) and Algorithm 2
   (`alg2Params_exp1`).
2. **Anisotropic non-diagonal smooth convex 2D witness**: a scaled `arctan`-logarithmic-quadratic
   objective `cvxObj2` with non-diagonal coupling `(1 / 2) * x 0 * x 1` and shifted nonzero
   minimizer `cvxStar2 = !₂[1, -1]`, verified to satisfy `IsConvexOptProblem 1 cvxObj2 cvxGrad2`,
   instantiating Algorithm 3 (`alg3Params_exp2`) and the fixed-stepsize alignment with `ipcStep`.
3. **Non-collinear directional rotation witness**: an anisotropic quadratic potential `rotObj2`
   whose prediction step at `x = !₂[3, 2]`, `h = 1 / 2` produces non-collinear gradients,
   exhibiting strictly decreasing directional cosine across `β ∈ Set.Icc 0 1`.
4. **Two-dimensional adaptive line-search counterexample**: a `EuclideanSpace ℝ (Fin 2)` quadratic
   witness confirming that the nominal lower bound `alg2Hmin` can fail when `p.overlineH * L < 1`,
   while `alg2HminRepaired` holds unconditionally.

## Main declarations

- **Pseudo-convex 2D witness**: `pcCenter2`, `pcObj2`, `pcGrad2`, `pcCenter2_ne_zero`,
  `pcCenter2_mem_stationarySet`, `pcGrad2_zero_ne_zero`, `hasLipschitzGrad_pcObj2`,
  `isPseudoConvex_pcObj2`, `isPseudoConvexOptProblem_pcObj2`, `not_convexOn_pcObj2`,
  `alg1Params_2D`, `pcObj2_alg1_tendsto_stationary`, `pcObj2_alg1_ergodic_rate`,
  `pcObj2_alg2_h_ge_hmin_of_one_le`, `pcObj2_alg2_tendsto_stationary`,
  `pcObj2_alg2_ergodic_rate`, `pcObj2_alg2_ergodic_rate_of_one_le`.
- **Smooth convex 2D witness**: `cvxPhi1D`, `hasDerivAt_cvxPhi1D`,
  `abs_arctan_sub_arctan_le`, `monotone_arctan`, `cvxStar2`, `cvxShift2`, `cvxObj2`, `cvxGrad2`,
  `hasFDerivAt_cvxObj2`, `isMonotoneOperatorOn_cvxGrad2`, `convexOn_cvxObj2`,
  `hasLipschitzGrad_cvxObj2`, `cvxStar2_ne_zero`, `cvxStar2_mem_stationarySet`,
  `cvxGrad2_zero_ne_zero`, `isConvexOptProblem_cvxObj2`, `cvxObj2_alg3_tendsto_stationary`,
  `cvxObj2_alg3_ergodic_rate`, `cvxObj2_alg3_ergodic_rate_of_one_le`,
  `cvxObj2_fixed_step_eta_mem_Ioo_and_eq_ipcStep`, `cvxObj2_fixed_step_half_beta`.
- **Directional rotation 2D witness**: `rotObj2`, `rotGrad2`, `isConvexOptProblem_rotObj2`,
  `rotGrad2_noncollinear`, `rotGrad2_strictAntiOn_cos_ipcDir`,
  `rotGrad2_cos_ipcDir_half_between`.
- **Adaptive stepsize counterexample in 2D**: `alg2H_lt_alg2Hmin_counterexample_euclidean2`.

## Source correspondence

Anchored to `cas-sc-sample.tex`:

- Sections 3.1, 3.2, and 3.3 (`\label{as1}`, `\label{the3-1}`, `\label{the3-2}`,
  `\label{lem3-1-2}`, `\label{the3-3}`, `\label{the3-5}`, `\label{as2}`, `\label{the3-4}`,
  `\label{the3-6}`, `\label{eqn3-22}`, `\label{eqn1-11}`): verified non-vacuous on
  `EuclideanSpace ℝ (Fin 2)` via `(pcObj2, pcGrad2)` and `(cvxObj2, cvxGrad2)`.
- Section 2.2 (`\label{fig3}` directional rotation): instantiated via `rotGrad2` and
  `strictAntiOn_cos_ipcDir`.
- Section 4, Experiment 2 (`\label{eqn4-29}`): instantiated in 2D with non-diagonal coupling and
  exact `arctan`-logarithmic structure via `(cvxObj2, cvxGrad2)` and `alg3Params_exp2`.
- `\label{lem3-1-2}`: 1D counterexample `alg2H_lt_alg2Hmin_counterexample` (in
  `Papers.arxiv_2512_04575.PseudoConvexIPC`) supplemented here on `EuclideanSpace ℝ (Fin 2)`
  by `alg2H_lt_alg2Hmin_counterexample_euclidean2`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04575

/-! ### Non-Convex Smooth Pseudo-Convex Witness on `EuclideanSpace ℝ (Fin 2)` -/

section PseudoConvex2DWitness

/-- Non-origin target stationary point `!₂[1, -2]` in `EuclideanSpace ℝ (Fin 2)`. -/
def pcCenter2 : EuclideanSpace ℝ (Fin 2) := !₂[1, -2]

/-- Definitional formula for `pcCenter2`. -/
lemma pcCenter2_def : pcCenter2 = !₂[1, -2] := rfl

/-- The target center `pcCenter2` is nonzero. -/
theorem pcCenter2_ne_zero : pcCenter2 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  norm_num [pcCenter2] at h0

/-- Shifted and scaled inverted-Gaussian objective
`x ↦ 2 * (1 - Real.exp (-‖x - pcCenter2‖ ^ 2 / 2))` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pcObj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (1 - Real.exp (-‖x - pcCenter2‖ ^ 2 / 2))

/-- Definitional formula for `pcObj2`. -/
lemma pcObj2_def (x : EuclideanSpace ℝ (Fin 2)) :
    pcObj2 x = 2 * (1 - Real.exp (-‖x - pcCenter2‖ ^ 2 / 2)) := rfl

/-- Gradient field of `pcObj2`:
`x ↦ (2 * Real.exp (-‖x - pcCenter2‖ ^ 2 / 2)) • (x - pcCenter2)`. -/
noncomputable def pcGrad2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.exp (-‖x - pcCenter2‖ ^ 2 / 2)) • (x - pcCenter2)

/-- Definitional formula for `pcGrad2`. -/
lemma pcGrad2_def (x : EuclideanSpace ℝ (Fin 2)) :
    pcGrad2 x = (2 * Real.exp (-‖x - pcCenter2‖ ^ 2 / 2)) • (x - pcCenter2) := rfl

/-- `pcCenter2` is a stationary point of `pcGrad2`. -/
theorem pcCenter2_mem_stationarySet : pcCenter2 ∈ stationarySet pcGrad2 := by
  simp [mem_stationarySet_iff, pcGrad2]

/-- The origin `0` is non-stationary for `pcGrad2`. -/
theorem pcGrad2_zero_ne_zero : pcGrad2 0 ≠ 0 := by
  rw [pcGrad2_def, zero_sub, smul_ne_zero_iff]
  refine ⟨mul_ne_zero two_ne_zero (Real.exp_ne_zero _), ?_⟩
  exact neg_ne_zero.mpr pcCenter2_ne_zero

/-- Smoothness of `(pcObj2, pcGrad2)` with gradient Lipschitz constant `2`. -/
theorem hasLipschitzGrad_pcObj2 : TauCeti.HasLipschitzGrad 2 pcObj2 pcGrad2 := by
  have hbase :=
    Optimization.hasLipschitzGrad_one_sub_exp (E := EuclideanSpace ℝ (Fin 2))
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - pcCenter2)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const pcCenter2
    have hcomp := (hbase.hasFDerivAt (x - pcCenter2)).comp x hshift
    have hscaled := hcomp.const_mul (2 : ℝ)
    refine hscaled.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul, pcGrad2_def, real_inner_smul_left]
    ring
  · have hdiff : pcGrad2 x - pcGrad2 y =
        (2 : ℝ) • (Real.exp (-‖x - pcCenter2‖ ^ 2 / 2) • (x - pcCenter2) -
          Real.exp (-‖y - pcCenter2‖ ^ 2 / 2) • (y - pcCenter2)) := by
      simp only [pcGrad2_def, smul_sub, ← smul_assoc, smul_eq_mul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hlip := hbase.lipschitz (x - pcCenter2) (y - pcCenter2)
    rw [one_mul, sub_sub_sub_cancel_right] at hlip
    exact mul_le_mul_of_nonneg_left hlip (by norm_num)

/-- Global Mangasarian pseudo-convexity of `(pcObj2, pcGrad2)`. -/
theorem isPseudoConvex_pcObj2 : Optimization.IsPseudoConvex pcObj2 pcGrad2 := by
  rw [Optimization.isPseudoConvex_iff]
  intro x y hxy
  have hbase := Optimization.isPseudoConvex_one_sub_exp (E := EuclideanSpace ℝ (Fin 2))
  rw [pcGrad2_def, real_inner_smul_left] at hxy
  have hxy' : 0 ≤ ⟪Real.exp (-‖x - pcCenter2‖ ^ 2 / 2) • (x - pcCenter2),
      (y - pcCenter2) - (x - pcCenter2)⟫_ℝ := by
    rw [real_inner_smul_left, sub_sub_sub_cancel_right]
    linarith
  have hle := hbase (x - pcCenter2) (y - pcCenter2) hxy'
  dsimp only [pcObj2]
  linarith

/-- Standing smooth pseudo-convex optimization assumption for `(pcObj2, pcGrad2)` at `L = 2`. -/
theorem isPseudoConvexOptProblem_pcObj2 : IsPseudoConvexOptProblem 2 pcObj2 pcGrad2 :=
  ⟨⟨pcCenter2, pcCenter2_mem_stationarySet⟩, isPseudoConvex_pcObj2, hasLipschitzGrad_pcObj2⟩

/-- `pcObj2` is not globally convex on `EuclideanSpace ℝ (Fin 2)`, separating smooth
pseudo-convexity from convexity in dimension two. -/
theorem not_convexOn_pcObj2 : ¬ ConvexOn ℝ Set.univ pcObj2 := by
  intro hconv
  have hconv0 : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h := hconv.2 (Set.mem_univ (u + pcCenter2)) (Set.mem_univ (v + pcCenter2)) ha hb hab
    have hcomb : a • (u + pcCenter2) + b • (v + pcCenter2) = (a • u + b • v) + pcCenter2 := by
      calc a • (u + pcCenter2) + b • (v + pcCenter2)
          = (a • u + b • v) + (a + b) • pcCenter2 := by module
        _ = (a • u + b • v) + pcCenter2 := by rw [hab, one_smul]
    rw [hcomb] at h
    dsimp only [pcObj2] at h
    simp only [add_sub_cancel_right, smul_eq_mul] at h ⊢
    linarith
  exact Optimization.not_convexOn_one_sub_exp hconv0

/-- Rational Algorithm 1 parameter bundle at `L = 2`, `h = 2 / 5`, `beta = 3 / 4`. -/
noncomputable def alg1Params_2D : Alg1Params where
  h := 2 / 5
  L := 2
  beta := 3 / 4
  h_pos := by norm_num
  L_pos := by norm_num
  h_lt := by norm_num
  beta_gt := by
    rw [show (1 : ℝ) - (2 / 5 : ℝ) ^ 2 * 2 ^ 2 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  beta_le := by norm_num

/-- Global convergence of Algorithm 1 on `(pcObj2, pcGrad2)` starting from `0`. -/
theorem pcObj2_alg1_tendsto_stationary :
    ∃ xStar ∈ stationarySet pcGrad2,
      Tendsto (alg1Iter pcGrad2 alg1Params_2D 0) atTop (𝓝 xStar) :=
  alg1_tendsto_stationary alg1Params_2D isPseudoConvex_pcObj2 hasLipschitzGrad_pcObj2
    ⟨pcCenter2, pcCenter2_mem_stationarySet⟩ 0

/-- Ergodic $O(1 / K)$ convergence rate of Algorithm 1 on `(pcObj2, pcGrad2)` from `0` toward
`pcCenter2`. -/
theorem pcObj2_alg1_ergodic_rate {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖pcGrad2 (alg1Iter pcGrad2 alg1Params_2D 0 k)‖ ^ 2 ≤
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - pcCenter2‖ ^ 2 /
        ((K : ℝ) * alg1Kappa1 alg1Params_2D * alg1Params_2D.h ^ 2) :=
  alg1_ergodic_rate alg1Params_2D isPseudoConvex_pcObj2 hasLipschitzGrad_pcObj2 0
    pcCenter2_mem_stationarySet hK

/-- Uniform positive lower bound `alg2Hmin 2 alg2Params_exp1 ≤ alg2H pcGrad2 alg2Params_exp1 0 k`
on the adaptive line-search stepsize for `(pcObj2, pcGrad2)` (`1 ≤ 3 * 2`). -/
theorem pcObj2_alg2_h_ge_hmin_of_one_le (k : ℕ) :
    alg2Hmin 2 alg2Params_exp1 ≤ alg2H pcGrad2 alg2Params_exp1 0 k :=
  alg2_h_ge_hmin_of_one_le (by norm_num : (0 : ℝ) < 2) hasLipschitzGrad_pcObj2.lipschitz
    alg2Params_exp1 0 k (by linarith [alg2Params_exp1.one_le_overlineH])

/-- Global convergence of Algorithm 2 on `(pcObj2, pcGrad2)` starting from `0` with
`alg2Params_exp1`. -/
theorem pcObj2_alg2_tendsto_stationary :
    ∃ xStar ∈ stationarySet pcGrad2,
      Tendsto (alg2X pcGrad2 alg2Params_exp1 0) atTop (𝓝 xStar) :=
  alg2_tendsto_stationary isPseudoConvex_pcObj2 hasLipschitzGrad_pcObj2
    ⟨pcCenter2, pcCenter2_mem_stationarySet⟩ alg2Params_exp1 0

/-- Unconditional ergodic $O(1 / K)$ convergence rate of Algorithm 2 on `(pcObj2, pcGrad2)`. -/
theorem pcObj2_alg2_ergodic_rate {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖pcGrad2 (alg2X pcGrad2 alg2Params_exp1 0 k)‖ ^ 2 ≤
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - pcCenter2‖ ^ 2 /
        ((K : ℝ) * alg2Kappa2 alg2Params_exp1 * alg2HminRepaired 2 alg2Params_exp1 ^ 2) :=
  alg2_ergodic_rate (by norm_num : (0 : ℝ) < 2) isPseudoConvex_pcObj2 hasLipschitzGrad_pcObj2
    alg2Params_exp1 0 pcCenter2_mem_stationarySet hK

/-- Simplified-stepsize ergodic $O(1 / K)$ convergence rate of Algorithm 2 on `(pcObj2, pcGrad2)`
using `alg2Hmin 2 alg2Params_exp1`. -/
theorem pcObj2_alg2_ergodic_rate_of_one_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖pcGrad2 (alg2X pcGrad2 alg2Params_exp1 0 k)‖ ^ 2 ≤
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - pcCenter2‖ ^ 2 /
        ((K : ℝ) * alg2Kappa2 alg2Params_exp1 * alg2Hmin 2 alg2Params_exp1 ^ 2) :=
  alg2_ergodic_rate_of_one_le (by norm_num : (0 : ℝ) < 2) isPseudoConvex_pcObj2
    hasLipschitzGrad_pcObj2 alg2Params_exp1 0 pcCenter2_mem_stationarySet
    (by linarith [alg2Params_exp1.one_le_overlineH]) hK

end PseudoConvex2DWitness

/-! ### Smooth Convex `arctan`-Logarithmic-Quadratic Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Convex2DWitness

/-- One-dimensional smooth convex potential `t * Real.arctan t - Real.log (1 + t ^ 2) / 2` with
derivative `Real.arctan t`. -/
noncomputable def cvxPhi1D (t : ℝ) : ℝ :=
  t * Real.arctan t - Real.log (1 + t ^ 2) / 2

/-- Definitional formula for `cvxPhi1D`. -/
lemma cvxPhi1D_def (t : ℝ) :
    cvxPhi1D t = t * Real.arctan t - Real.log (1 + t ^ 2) / 2 := rfl

/-- Exact derivative `HasDerivAt cvxPhi1D (Real.arctan t) t`. -/
theorem hasDerivAt_cvxPhi1D (t : ℝ) : HasDerivAt cvxPhi1D (Real.arctan t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.arctan s)
      (1 * Real.arctan t + t * (1 / (1 + t ^ 2))) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_arctan t)
  have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2) / 2)
      ((2 * t / (1 + t ^ 2)) / 2) t :=
    (hpoly.log (by positivity)).div_const 2
  refine (h1.sub hlog).congr_deriv ?_
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Global `1`-Lipschitz continuity of `Real.arctan`:
`|Real.arctan u - Real.arctan v| ≤ |u - v|`. -/
theorem abs_arctan_sub_arctan_le (u v : ℝ) :
    |Real.arctan u - Real.arctan v| ≤ |u - v| := by
  have hmono_lip : ∀ a b : ℝ, a ≤ b →
      0 ≤ Real.arctan b - Real.arctan a ∧ Real.arctan b - Real.arctan a ≤ b - a := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2))
        hlt Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hslope_eq : Real.arctan b - Real.arctan a = (1 / (1 + c ^ 2)) * (b - a) := by
        rw [hc, div_mul_cancel₀ _ hba.ne']
      have hpos_den : 0 < 1 + c ^ 2 := by positivity
      have hle_one : 1 / (1 + c ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg c]) hpos_den.le
      rw [hslope_eq]
      exact ⟨mul_nonneg (div_nonneg zero_le_one hpos_den.le) hba.le,
        mul_le_of_le_one_left hba.le hle_one⟩
  rcases le_total u v with huv | hvu
  · obtain ⟨h0, h1⟩ := hmono_lip u v huv
    rw [abs_sub_comm (Real.arctan u), abs_sub_comm u v,
      abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h1
  · obtain ⟨h0, h1⟩ := hmono_lip v u hvu
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h1

/-- Monotonicity of `Real.arctan` (`Monotone Real.arctan`). -/
theorem monotone_arctan : Monotone Real.arctan :=
  Real.arctan_mono

private lemma arctan_sub_mul_sub_nonneg (u v : ℝ) :
    0 ≤ (Real.arctan u - Real.arctan v) * (u - v) := by
  rcases le_total u v with huv | hvu
  · have ha : Real.arctan u - Real.arctan v ≤ 0 := sub_nonpos.mpr (monotone_arctan huv)
    exact mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr huv)
  · have ha : 0 ≤ Real.arctan u - Real.arctan v := sub_nonneg.mpr (monotone_arctan hvu)
    exact mul_nonneg ha (sub_nonneg.mpr hvu)

/-- Nonzero minimizer `!₂[1, -1]` of the 2D smooth convex `arctan`-logarithmic-quadratic
problem. -/
def cvxStar2 : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]

/-- Definitional formula for `cvxStar2`. -/
lemma cvxStar2_def : cvxStar2 = !₂[1, -1] := rfl

/-- The minimizer `cvxStar2` is nonzero. -/
theorem cvxStar2_ne_zero : cvxStar2 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  norm_num [cvxStar2] at h0

/-- Linear shift vector `q` chosen so that `cvxGrad2 cvxStar2 = 0`. -/
noncomputable def cvxShift2 : EuclideanSpace ℝ (Fin 2) :=
  -((1 / 4 : ℝ) •
    !₂[Real.arctan (cvxStar2 0) + cvxStar2 0 + (1 / 2) * cvxStar2 1,
      Real.arctan (cvxStar2 1) + (1 / 2) * cvxStar2 0 + cvxStar2 1])

/-- Definitional formula for `cvxShift2`. -/
lemma cvxShift2_def :
    cvxShift2 =
      -((1 / 4 : ℝ) •
        !₂[Real.arctan (cvxStar2 0) + cvxStar2 0 + (1 / 2) * cvxStar2 1,
          Real.arctan (cvxStar2 1) + (1 / 2) * cvxStar2 0 + cvxStar2 1]) := rfl

/-- Anisotropic non-diagonal smooth convex 2D objective with `arctan`-logarithmic-quadratic
structure on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cvxObj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4) * ((cvxPhi1D (x 0) + cvxPhi1D (x 1)) +
      (1 / 2) * ((x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2)) +
    ⟪cvxShift2, x⟫_ℝ

/-- Definitional formula for `cvxObj2`. -/
lemma cvxObj2_def (x : EuclideanSpace ℝ (Fin 2)) :
    cvxObj2 x =
      (1 / 4) * ((cvxPhi1D (x 0) + cvxPhi1D (x 1)) +
          (1 / 2) * ((x 0) ^ 2 + x 0 * x 1 + (x 1) ^ 2)) +
        ⟪cvxShift2, x⟫_ℝ := rfl

/-- Gradient field of `cvxObj2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cvxGrad2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 4 : ℝ) •
      !₂[Real.arctan (x 0) + x 0 + (1 / 2) * x 1,
        Real.arctan (x 1) + (1 / 2) * x 0 + x 1] +
    cvxShift2

/-- Definitional formula for `cvxGrad2`. -/
lemma cvxGrad2_def (x : EuclideanSpace ℝ (Fin 2)) :
    cvxGrad2 x =
      (1 / 4 : ℝ) •
          !₂[Real.arctan (x 0) + x 0 + (1 / 2) * x 1,
            Real.arctan (x 1) + (1 / 2) * x 0 + x 1] +
        cvxShift2 := rfl

/-- Fréchet differentiability of `cvxObj2` with gradient `cvxGrad2 x` at every `x`. -/
theorem hasFDerivAt_cvxObj2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cvxObj2 (innerSL ℝ (cvxGrad2 x)) x := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hphi0_raw := (hasDerivAt_cvxPhi1D (x 0)).comp_hasFDerivAt x hp0
  have hphi0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cvxPhi1D (y 0))
      (Real.arctan (x 0) • p0) x := hphi0_raw
  have hphi1_raw := (hasDerivAt_cvxPhi1D (x 1)).comp_hasFDerivAt x hp1
  have hphi1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ cvxPhi1D (y 1))
      (Real.arctan (x 1) • p1) x := hphi1_raw
  have hquad : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 + y 0 * y 1 + (y 1) ^ 2))
      ((1 / 2 : ℝ) • ((2 * x 0) • p0 + (x 0 • p1 + x 1 • p0) + (2 * x 1) • p1)) x := by
    have h00_raw := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x hp0
    have h00 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
        ((2 * x 0) • p0) x :=
      h00_raw.congr_fderiv (by ext v; simp [smul_eq_mul])
    have h01 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
        (x 0 • p1 + x 1 • p0) x := hp0.fun_mul hp1
    have h11_raw := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x hp1
    have h11 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
        ((2 * x 1) • p1) x :=
      h11_raw.congr_fderiv (by ext v; simp [smul_eq_mul])
    exact ((h00.fun_add h01).fun_add h11).const_mul (1 / 2 : ℝ)
  have hmain := ((hphi0.fun_add hphi1).fun_add hquad).const_mul (1 / 4 : ℝ)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪cvxShift2, y⟫_ℝ)
      (innerSL ℝ cvxShift2) x :=
    (innerSL ℝ cvxShift2).hasFDerivAt
  refine (hmain.fun_add hlin).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, p0, p1,
    EuclideanSpace.coe_proj]
  simp_rw [cvxGrad2_def, inner_add_left, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Global monotonicity of `cvxGrad2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperatorOn_cvxGrad2 :
    GameTheory.IsMonotoneOperatorOn Set.univ cvxGrad2 := by
  intro u _ v _
  rw [inner_sub_left, cvxGrad2_def, cvxGrad2_def]
  have hsub :
      ((1 / 4 : ℝ) • !₂[Real.arctan (u 0) + u 0 + (1 / 2) * u 1,
          Real.arctan (u 1) + (1 / 2) * u 0 + u 1] + cvxShift2) -
        ((1 / 4 : ℝ) • !₂[Real.arctan (v 0) + v 0 + (1 / 2) * v 1,
          Real.arctan (v 1) + (1 / 2) * v 0 + v 1] + cvxShift2) =
      (1 / 4 : ℝ) •
        !₂[(Real.arctan (u 0) - Real.arctan (v 0)) + (u 0 - v 0) + (1 / 2) * (u 1 - v 1),
          (Real.arctan (u 1) - Real.arctan (v 1)) + (1 / 2) * (u 0 - v 0) + (u 1 - v 1)] := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [← inner_sub_left, hsub, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  have ha0 := arctan_sub_mul_sub_nonneg (u 0) (v 0)
  have ha1 := arctan_sub_mul_sub_nonneg (u 1) (v 1)
  have hq : 0 ≤ (u 0 - v 0) ^ 2 + (u 0 - v 0) * (u 1 - v 1) + (u 1 - v 1) ^ 2 := by
    nlinarith [sq_nonneg ((u 0 - v 0) + (u 1 - v 1) / 2), sq_nonneg (u 1 - v 1)]
  nlinarith

/-- Global convexity of `cvxObj2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_cvxObj2 : ConvexOn ℝ Set.univ cvxObj2 :=
  (convexOn_univ_iff_isMonotoneOperatorOn hasFDerivAt_cvxObj2).mpr isMonotoneOperatorOn_cvxGrad2

/-- Smoothness of `(cvxObj2, cvxGrad2)` with gradient Lipschitz constant `1`. -/
theorem hasLipschitzGrad_cvxObj2 : TauCeti.HasLipschitzGrad 1 cvxObj2 cvxGrad2 := by
  refine ⟨zero_le_one, hasFDerivAt_cvxObj2, fun u v ↦ ?_⟩
  have hsq : ‖cvxGrad2 u - cvxGrad2 v‖ ^ 2 ≤ (1 * ‖u - v‖) ^ 2 := by
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, cvxGrad2_def, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    set d0 : ℝ := u 0 - v 0
    set d1 : ℝ := u 1 - v 1
    set a0 : ℝ := Real.arctan (u 0) - Real.arctan (v 0)
    set a1 : ℝ := Real.arctan (u 1) - Real.arctan (v 1)
    have ha0_sq : a0 ^ 2 ≤ d0 ^ 2 := by
      have h := abs_arctan_sub_arctan_le (u 0) (v 0)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
    have ha1_sq : a1 ^ 2 ≤ d1 ^ 2 := by
      have h := abs_arctan_sub_arctan_le (u 1) (v 1)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
    have hrewrite :
        (1 / 4 * (Real.arctan (u 0) + u 0 + 1 / 2 * u 1) + cvxShift2 0 -
            (1 / 4 * (Real.arctan (v 0) + v 0 + 1 / 2 * v 1) + cvxShift2 0)) ^ 2 +
          (1 / 4 * (Real.arctan (u 1) + 1 / 2 * u 0 + u 1) + cvxShift2 1 -
            (1 / 4 * (Real.arctan (v 1) + 1 / 2 * v 0 + v 1) + cvxShift2 1)) ^ 2 =
          (1 / 16 : ℝ) * ((a0 + (d0 + d1 / 2)) ^ 2 + (a1 + (d0 / 2 + d1)) ^ 2) := by
      dsimp only [a0, a1, d0, d1]
      ring
    rw [hrewrite]
    have hcomb : (a0 + (d0 + d1 / 2)) ^ 2 + (a1 + (d0 / 2 + d1)) ^ 2 ≤
        (13 / 2 : ℝ) * (d0 ^ 2 + d1 ^ 2) := by
      nlinarith [sq_nonneg (a0 - (d0 + d1 / 2)), sq_nonneg (a1 - (d0 / 2 + d1)),
        sq_nonneg (d0 - d1)]
    nlinarith [sq_nonneg d0, sq_nonneg d1]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp hsq

/-- `cvxStar2` is a stationary point (hence global minimizer) of `cvxObj2`. -/
theorem cvxStar2_mem_stationarySet : cvxStar2 ∈ stationarySet cvxGrad2 := by
  rw [mem_stationarySet_iff, cvxGrad2_def, cvxShift2, add_neg_cancel]

/-- The origin `0` is non-stationary for `cvxGrad2`. -/
theorem cvxGrad2_zero_ne_zero : cvxGrad2 0 ≠ 0 := by
  intro h
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp only [cvxGrad2_def, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.zero_apply,
    mul_zero, add_zero, smul_eq_mul, cvxShift2, PiLp.neg_apply, Matrix.cons_val_zero,
    cvxStar2] at h0
  have h0' : (1 / 4 : ℝ) * Real.arctan 0 -
      (1 / 4 : ℝ) * (Real.arctan 1 + 1 + 1 / 2 * (-1 : ℝ)) = 0 := by
    simpa using h0
  rw [Real.arctan_zero] at h0'
  have harctan_pos : 0 < Real.arctan 1 := Real.arctan_pos.mpr zero_lt_one
  linarith

/-- Standing smooth convex optimization assumption for `(cvxObj2, cvxGrad2)` at `L = 1`. -/
theorem isConvexOptProblem_cvxObj2 : IsConvexOptProblem 1 cvxObj2 cvxGrad2 :=
  ⟨⟨cvxStar2, cvxStar2_mem_stationarySet⟩, convexOn_cvxObj2, hasLipschitzGrad_cvxObj2⟩

/-- Global convergence of Algorithm 3 on `(cvxObj2, cvxGrad2)` starting from `0` with
`alg3Params_exp2`. -/
theorem cvxObj2_alg3_tendsto_stationary :
    ∃ xStar ∈ stationarySet cvxGrad2,
      Tendsto (alg3X cvxGrad2 alg3Params_exp2 0) atTop (𝓝 xStar) :=
  alg3_tendsto_stationary convexOn_cvxObj2 hasLipschitzGrad_cvxObj2
    ⟨cvxStar2, cvxStar2_mem_stationarySet⟩ 0

/-- Ergodic $O(1 / K)$ convergence rate of Algorithm 3 on `(cvxObj2, cvxGrad2)` from `0` toward
`cvxStar2`. -/
theorem cvxObj2_alg3_ergodic_rate {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ‖cvxGrad2 (alg3X cvxGrad2 alg3Params_exp2 0 k)‖ ^ 2 ≤
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - cvxStar2‖ ^ 2 /
        ((K : ℝ) * alg3Kappa4 alg3Params_exp2 * (alg3Hmin alg3Params_exp2) ^ 2) :=
  alg3_ergodic_rate convexOn_cvxObj2 hasLipschitzGrad_cvxObj2 0 cvxStar2_mem_stationarySet hK

/-- Simplified-stepsize ergodic $O(1 / K)$ convergence rate of Algorithm 3 on `(cvxObj2, cvxGrad2)`
using `alg3HminPaper alg3Params_exp2` (`1 ≤ 2 * 1`). -/
theorem cvxObj2_alg3_ergodic_rate_of_one_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ‖cvxGrad2 (alg3X cvxGrad2 alg3Params_exp2 0 k)‖ ^ 2 ≤
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - cvxStar2‖ ^ 2 /
        ((K : ℝ) * alg3Kappa4 alg3Params_exp2 * (alg3HminPaper alg3Params_exp2) ^ 2) :=
  alg3_ergodic_rate_of_one_le convexOn_cvxObj2 hasLipschitzGrad_cvxObj2 0
    cvxStar2_mem_stationarySet
    (by change 1 ≤ alg3Params_exp2.overlineH * 1; linarith [alg3Params_exp2.one_le_overlineH]) hK

/-- Fixed-stepsize `h = (9 / 10) / 1` correspondence with `ipcStep` on `cvxGrad2` at `x = 0` for
every `β ∈ Set.Icc 0 1`. -/
theorem cvxObj2_fixed_step_eta_mem_Ioo_and_eq_ipcStep {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let α := alg3Alpha cvxGrad2 1 β ((9 / 10 : ℝ) / 1) 0
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧ η * α = 1 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / 1) β cvxGrad2 0 =
        ipcStep ((9 / 10 : ℝ) / 1) β cvxGrad2 0 :=
  alg3_fixed_step_eta_mem_Ioo_and_eq_ipcStep zero_lt_one hasLipschitzGrad_cvxObj2.lipschitz
    hβ0 hβ1 cvxGrad2_zero_ne_zero

/-- Trapezoidal predictor-corrector (`β = 1 / 2`) specialization of fixed-stepsize alignment on
`cvxGrad2` at `x = 0`. -/
theorem cvxObj2_fixed_step_half_beta :
    let α := alg3Alpha cvxGrad2 1 (1 / 2) ((9 / 10 : ℝ) / 1) 0
    let η := α⁻¹
    η ∈ Set.Ioo (0 : ℝ) 2 ∧
      scaledIpcStep η α ((9 / 10 : ℝ) / 1) (1 / 2) cvxGrad2 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) - (((9 / 10 : ℝ) / 1) / 2) •
          (cvxGrad2 0 + cvxGrad2 ((0 : EuclideanSpace ℝ (Fin 2)) -
            ((9 / 10 : ℝ) / 1) • cvxGrad2 0)) :=
  alg3_fixed_step_half_beta zero_lt_one hasLipschitzGrad_cvxObj2.lipschitz cvxGrad2_zero_ne_zero

end Convex2DWitness

/-! ### Non-Collinear Directional Rotation Witness on `EuclideanSpace ℝ (Fin 2)` -/

section DirectionalRotation2DWitness

/-- Anisotropic convex quadratic objective `(1 / 2) * (x 0 ^ 2 + 2 * x 1 ^ 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotObj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2)

/-- Definitional formula for `rotObj2`. -/
lemma rotObj2_def (x : EuclideanSpace ℝ (Fin 2)) :
    rotObj2 x = (1 / 2 : ℝ) * ((x 0) ^ 2 + 2 * (x 1) ^ 2) := rfl

/-- Gradient field `!₂[x 0, 2 * x 1]` of `rotObj2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotGrad2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, 2 * x 1]

/-- Definitional formula for `rotGrad2`. -/
lemma rotGrad2_def (x : EuclideanSpace ℝ (Fin 2)) :
    rotGrad2 x = !₂[x 0, 2 * x 1] := rfl

/-- Smooth convex optimization witness for `(rotObj2, rotGrad2)` with gradient Lipschitz
constant `2`. -/
theorem isConvexOptProblem_rotObj2 : IsConvexOptProblem 2 rotObj2 rotGrad2 := by
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt rotObj2 (innerSL ℝ (rotGrad2 x)) x := by
    intro x
    let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
    have h00_raw := (hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x hp0
    have h00 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
        ((2 * x 0) • p0) x :=
      h00_raw.congr_fderiv (by ext v; simp [smul_eq_mul])
    have h11_raw := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x hp1
    have h11 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y 1) ^ 2)
        ((2 : ℝ) • ((2 * x 1) • p1)) x :=
      (h11_raw.congr_fderiv (by ext v; simp [smul_eq_mul])).const_mul (2 : ℝ)
    refine ((h00.fun_add h11).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, p0, p1,
      EuclideanSpace.coe_proj]
    rw [rotGrad2, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    ring
  have hmono : GameTheory.IsMonotoneOperatorOn Set.univ rotGrad2 := by
    intro u _ v _
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotGrad2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
  have hconv : ConvexOn ℝ Set.univ rotObj2 :=
    (convexOn_univ_iff_isMonotoneOperatorOn hfd).mpr hmono
  have hlip : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖rotGrad2 u - rotGrad2 v‖ ≤ 2 * ‖u - v‖ := by
    intro u v
    have hsq : ‖rotGrad2 u - rotGrad2 v‖ ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, rotGrad2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp hsq
  exact ⟨⟨0, by ext i; fin_cases i <;> simp [rotGrad2]⟩, hconv, ⟨by norm_num, hfd, hlip⟩⟩

/-- Non-collinearity of `rotGrad2 !₂[3, 2]` and `rotGrad2 (!₂[3, 2] - (1 / 2) • rotGrad2 !₂[3, 2])`:
the inner product absolute value `9 / 2` is strictly smaller than `5 * (3 / 2) = 15 / 2`. -/
theorem rotGrad2_noncollinear :
    |⟪rotGrad2 !₂[3, 2],
        rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2])⟫_ℝ| <
      ‖rotGrad2 !₂[3, 2]‖ *
        ‖rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2])‖ := by
  have hu : rotGrad2 !₂[3, 2] = !₂[3, 4] := by
    ext i
    fin_cases i <;> simp [rotGrad2]
    norm_num
  have hz : rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2]) = !₂[3 / 2, 0] := by
    ext i
    fin_cases i <;> simp [rotGrad2]
    norm_num
  rw [hz, hu]
  have hinner : ⟪(!₂[3, 4] : EuclideanSpace ℝ (Fin 2)), !₂[3 / 2, 0]⟫_ℝ = 9 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hnorm1 : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm2 : ‖(!₂[3 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (3 / 2 : ℝ) ^ 2 + 0 ^ 2 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hinner, hnorm1, hnorm2]
  norm_num

/-- Strict antitonicity of the angle cosine of `adjustedDir β (g x) (g (x - h • g x))` on
`β ∈ Set.Icc 0 1` for `rotGrad2` at `x = !₂[3, 2]` and `h = 1 / 2`. -/
theorem rotGrad2_strictAntiOn_cos_ipcDir :
    StrictAntiOn (fun β : ℝ ↦
      ⟪rotGrad2 !₂[3, 2],
          adjustedDir β (rotGrad2 !₂[3, 2])
            (rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2]))⟫_ℝ /
        (‖rotGrad2 !₂[3, 2]‖ *
          ‖adjustedDir β (rotGrad2 !₂[3, 2])
            (rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2]))‖)) (Set.Icc 0 1) :=
  strictAntiOn_cos_ipcDir rotGrad2_noncollinear

/-- Explicit separation of directional cosines at `β = 1`, `β = 1 / 2`, and `β = 0` for
`rotGrad2` at `x = !₂[3, 2]` and `h = 1 / 2`. -/
theorem rotGrad2_cos_ipcDir_half_between :
    let cosDir := fun β : ℝ ↦
      ⟪rotGrad2 !₂[3, 2],
          adjustedDir β (rotGrad2 !₂[3, 2])
            (rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2]))⟫_ℝ /
        (‖rotGrad2 !₂[3, 2]‖ *
          ‖adjustedDir β (rotGrad2 !₂[3, 2])
            (rotGrad2 (!₂[3, 2] - (1 / 2 : ℝ) • rotGrad2 !₂[3, 2]))‖)
    cosDir 1 < cosDir (1 / 2) ∧ cosDir (1 / 2) < cosDir 0 := by
  refine ⟨rotGrad2_strictAntiOn_cos_ipcDir ?_ ?_ (by norm_num),
      rotGrad2_strictAntiOn_cos_ipcDir ?_ ?_ (by norm_num)⟩ <;>
    constructor <;> norm_num

end DirectionalRotation2DWitness

/-! ### Two-Dimensional Counterexample to Nominal `alg2Hmin` When `p.overlineH * L < 1` -/

section AdaptiveStepsizeCounterexample2D

/-- Two-dimensional `EuclideanSpace ℝ (Fin 2)` counterexample showing that the nominal lower bound
`alg2Hmin L p ≤ alg2H g p x0 k` can fail when `p.overlineH * L < 1`, whereas the repaired bound
`alg2HminRepaired L p ≤ alg2H g p x0 k` still holds. Here `f x = (2 / 5) * ‖x‖ ^ 2`,
`g x = (4 / 5) • x`, `L = 4 / 5`, and `x0 = !₂[1, 0]`, giving
`alg2H g p x0 0 < alg2Hmin (4 / 5) p` and `alg2HminRepaired (4 / 5) p ≤ alg2H g p x0 0`. -/
theorem alg2H_lt_alg2Hmin_counterexample_euclidean2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : Alg2Params),
      IsPseudoConvexOptProblem (4 / 5) f g ∧
        p.overlineH * (4 / 5) < 1 ∧
        alg2H g p !₂[1, 0] 0 < alg2Hmin (4 / 5) p ∧
        alg2HminRepaired (4 / 5) p ≤ alg2H g p !₂[1, 0] 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 / 5 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (4 / 5 : ℝ) • x
  let p : Alg2Params :=
    { mu := 1 / 2
      nu := 3 / 4
      underlineH := 3 / 4
      gamma00 := 1
      overlineH := 1
      theta := 1 / 2
      tau := 2
      beta := 9 / 10
      mu_pos := by norm_num
      mu_lt_nu := by norm_num
      nu_lt_one := by norm_num
      underlineH_pos := by norm_num
      underlineH_lt_one := by norm_num
      one_le_gamma00 := by norm_num
      gamma00_le_overlineH := by norm_num
      theta_pos := by norm_num
      theta_lt_one := by norm_num
      one_lt_tau := by norm_num
      beta_gt := by
        have hsqrt : (1 / 2 : ℝ) < Real.sqrt (1 - (3 / 4 : ℝ) ^ 2) := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        have hnum : 1 - Real.sqrt (1 - (3 / 4 : ℝ) ^ 2) < 1 / 2 := by linarith
        have hdiv : (1 - Real.sqrt (1 - (3 / 4 : ℝ) ^ 2)) / (3 / 4 : ℝ) ^ 2 <
            (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ 2 :=
          div_lt_div_of_pos_right hnum (by norm_num)
        linarith [show (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ 2 = 8 / 9 by norm_num]
      beta_le := by norm_num }
  have hprob : IsPseudoConvexOptProblem (4 / 5) f g := by
    refine ⟨⟨0, by simp [mem_stationarySet_iff, g]⟩, ?_, ?_⟩
    · rw [Optimization.isPseudoConvex_iff]
      intro x y hxy
      rw [real_inner_smul_left] at hxy
      have hxy' : 0 ≤ ⟪x, y - x⟫_ℝ := by linarith
      have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        have hs : y = x + (y - x) := by abel
        conv_lhs => rw [hs]
        rw [norm_add_sq_real]
      have hnorm_le : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y - x‖]
      dsimp only [f]
      linarith
    · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have hd := ((TauCeti.hasLipschitzGrad_half_norm_sq
            (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt x).const_smul (4 / 5 : ℝ)
        have hfeq : ((4 / 5 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) = f := by
          ext y
          simp only [Pi.smul_apply, smul_eq_mul, f]
          ring
        have hdeq : (4 / 5 : ℝ) • innerSL ℝ (id x) = innerSL ℝ (g x) := by
          ext v
          simp [g]
        rwa [hfeq, hdeq] at hd
      · have hdiff : g x - g y = (4 / 5 : ℝ) • (x - y) := by
          dsimp only [g]
          rw [smul_sub]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  refine ⟨f, g, p, hprob, by norm_num [p], ?_,
    alg2_h_ge_hmin_repaired (by norm_num : (0 : ℝ) < 4 / 5) hprob.hasLipschitzGrad.lipschitz p
      !₂[1, 0] 0⟩
  have hlip := hprob.hasLipschitzGrad.lipschitz
  have hx0_ne : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num at h0
  have hz_ne : lineSearchZ g (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 - !₂[1, 0] ≠ 0 := by
    rw [lineSearchZ_sub]
    simp only [g, one_smul, neg_ne_zero, smul_ne_zero_iff]
    exact ⟨by norm_num, hx0_ne⟩
  have hr0 : lineSearchRatio g (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 4 / 5 := by
    rw [lineSearchRatio_def, one_mul]
    have hnum : g (lineSearchZ g (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1) - g !₂[1, 0] =
        (4 / 5 : ℝ) • (lineSearchZ g (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 - !₂[1, 0]) := by
      dsimp only [g]
      rw [smul_sub]
    rw [hnum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz_ne)]
  have hgamma1 : lineSearchGamma g (1 / 2) (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 1 = 1 / 2 := by
    rw [lineSearchGamma_succ, lineSearchGamma_zero, hr0]
    norm_num
  have hh_le : alg2H g p !₂[1, 0] 0 ≤ 1 / 2 := by
    rcases alg2H_eq_init_or_succ hlip p !₂[1, 0] 0 with ⟨_, hbad⟩ | ⟨l, hl, _⟩
    · simp only [alg2X_zero, alg2Gamma0_zero] at hbad
      change lineSearchRatio g !₂[1, 0] 1 ≤ 3 / 4 at hbad
      rw [hr0] at hbad
      norm_num at hbad
    · simp only [alg2X_zero, alg2Gamma0_zero] at hl
      change alg2H g p !₂[1, 0] 0 = lineSearchGamma g (1 / 2) !₂[1, 0] 1 (l + 1) at hl
      have hant : lineSearchGamma g (1 / 2) !₂[1, 0] 1 (l + 1) ≤
          lineSearchGamma g (1 / 2) !₂[1, 0] 1 1 :=
        lineSearchGamma_antitone g (by norm_num) (by norm_num) !₂[1, 0] zero_le_one
          (Nat.succ_le_succ (Nat.zero_le l))
      linarith
  have hhmin : alg2Hmin (4 / 5) p = 75 / 128 := by
    rw [alg2Hmin_def]
    dsimp only [p]
    norm_num
  linarith

end AdaptiveStepsizeCounterexample2D

end Papers.arxiv_2512_04575
