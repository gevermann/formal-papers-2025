/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.DisjointSuperposition
public import Papers.arxiv_2508_17106.Operators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2508_17106.TheoremOnSums
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Introduction Examples and Lindgren Perturbation

Formalization of the Introduction examples and Lindgren perturbation theory
(`2509010Revision.tex`, lines 115--143) of Qing Liu, Juan J. Manfredi, and Xiaodan Zhou,
*Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`), proved under standard Lean axioms.

## Contents

1. **Failure of common-variable superposition vs. disjoint-variable superposition**
   (`2509010Revision.tex`, lines 117--124): on `posQuadrant`,
   `introExU(x₁, x₂) = x₁^{4/3} - x₂^{4/3}` and `introExV(x₁, x₂) = -x₁` are viscosity solutions
   of `-\Delta_\infty u = 0`, while their common-variable sum `introExU + introExV` fails to be a
   viscosity subsolution (witnessed at `(1, 1)` where `-\Delta_\infty = 20/27 > 0`), whereas the
   four-dimensional disjoint sum `w(z) = z₀^{4/3} - z₁^{4/3} - z₂` (`introExW_apply`,
   `isViscositySolutionOn_introExW`) is a viscosity solution of `-\Delta_\infty w = 0` on
   `posQuadrant × posQuadrant`.
2. **Repaired Lindgren perturbation** (`2509010Revision.tex`, lines 131--142):
   `lindgrenAux a b (y₁, y₂) = a y₁ - b |y₂|^{4/3}` is a global viscosity solution of
   `-\Delta_\infty v = (64/81) b³` on `ℝ²` across `y₂ < 0`, `y₂ = 0`, and `y₂ > 0`
   (`isViscositySolutionOn_lindgrenAux`), so for any viscosity solution `u` of
   `-\Delta_\infty u = f` on open `U ⊆ ℝⁿ`, `disjointSum u (lindgrenAux a b)` solves
   `-\Delta_\infty w = f(x) + (64/81) b³` on `prodDomain U Set.univ`
   (`isViscositySolutionOn_lindgrenPerturbation`), achieving a uniformly strictly positive
   right-hand side whenever `f` is bounded below (`exists_lindgrenPerturbation_pos_rhs`).
3. **Gradient, neighborhood slope, and unconditional viscosity-test gradient lower bounds**
   (`2509010Revision.tex`, line 142):
   - Classical gradient bound `a² ≤ ‖∇ w (x₀, y₀)‖²` where `u` is differentiable at `x₀`
     (`sq_le_norm_sq_gradient_lindgrenPerturbation`).
   - Exact line-increment identity `lindgrenPerturbation_line_sub` and unconditional neighborhood
     slope lower bound `exists_slope_ge_lindgrenPerturbation` requiring zero regularity on `u`.
   - Unconditional viscosity-test gradient lower bounds `|a| ≤ ‖∇ φ z₀‖` and `a² ≤ ‖∇ φ z₀‖²`
     for any touching `φ` differentiable at `z₀` (or `C²` on `prodDomain U Set.univ`) with zero
     regularity assumptions on `u` (`norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation`,
     `norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation`, and `_contDiffOn` corollaries).
4. **Joint non-vacuity witness** (`lindgrenPerturbation_witness`): on the bounded connected open
   domain `Metric.ball 0 1 ⊆ ℝ¹`, `u(x) = x₀³` has a vanishing gradient at `0` and solves
   `-\Delta_\infty u = f` for the bounded sign-changing RHS `f(x) = -54 x₀⁵`, simultaneously
   realizing `exists_lindgrenPerturbation_pos_rhs`, `exists_slope_ge_lindgrenPerturbation`, and the
   unconditional viscosity-test gradient bounds.

## Main declarations

* `posQuadrant`, `introExU`, `introExV`, `isViscositySolutionOn_introExU`,
  `isViscositySolutionOn_introExV`, `not_isViscositySubsolutionOn_introExU_add_introExV`,
  `not_isViscositySolutionOn_introExU_add_introExV`,
  `isViscositySolutionOn_disjointSum_introEx`, `isViscositySolutionOn_introExW`,
  `introExW_apply`.
* `lindgrenAux`, `isViscositySolutionOn_lindgrenAux`,
  `isViscositySolutionOn_lindgrenPerturbation`, `sq_le_norm_sq_gradient_lindgrenPerturbation`,
  `exists_lindgrenPerturbation_pos_rhs`.
* `lindgrenPerturbation_line_sub`, `exists_slope_ge_lindgrenPerturbation`,
  `norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation`,
  `norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation`,
  `norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation_contDiffOn`,
  `norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation_contDiffOn`,
  `lindgrenPerturbation_witness`.

## Source correspondence

* `2509010Revision.tex`:
  Introduction examples (`\eqref{inftyL}`, lines 117--124; `\eqref{inf-laplace}`, lines 125--127)
  and Lindgren perturbation (`\cite{Lin14}`, lines 131--142).

## Formalization Notes

See `Papers/arxiv_2508_17106/Errata.lean` for the literal `+ b` sign discrepancy in the
Introduction Lindgren perturbation (`2509010Revision.tex`, lines 133--142).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Coordinate Calculus Helpers -/

section CoordinateCalculus

private def coordProjCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma contDiffAt_rpow_four_thirds {c t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ c * s ^ (4 / 3 : ℝ)) t :=
  contDiffAt_const.mul ((contDiffAt_id (n := 2)).rpow_const_of_ne ht)

private lemma gradient_coord_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {f' : ℝ} {i : ι} {x : EuclideanSpace ℝ ι} (hf : HasDerivAt f f' (x i)) :
    ∇ (fun y : EuclideanSpace ℝ ι ↦ f (y i)) x = f' • EuclideanSpace.single i 1 := by
  apply ext_inner_right ℝ; intro v
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ f (y i))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) f').comp
        (coordProjCLM i)) x := hf.hasFDerivAt.comp x (coordProjCLM i).hasFDerivAt
  rw [gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    show coordProjCLM i v = v i from rfl, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

private lemma hessianOperator_coord_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → ℝ} {f'' : ℝ} {i : ι} {x₀ : EuclideanSpace ℝ ι}
    (hf : ∀ᶠ t in 𝓝 (x₀ i), HasDerivAt f (g t) t) (hg : HasDerivAt g f'' (x₀ i))
    (v : EuclideanSpace ℝ ι) :
    TauCeti.hessianOperator (fun y : EuclideanSpace ℝ ι ↦ f (y i)) x₀ v =
      (f'' * v i) • EuclideanSpace.single i 1 := by
  have hgrad_ev : ∇ (fun y : EuclideanSpace ℝ ι ↦ f (y i)) =ᶠ[𝓝 x₀]
      fun y : EuclideanSpace ℝ ι ↦ g (y i) • EuclideanSpace.single i (1 : ℝ) :=
    ((coordProjCLM i).continuous.continuousAt.eventually hf).mono fun _ hy ↦
      gradient_coord_comp hy
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ g (y i))
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) f'').comp
        (coordProjCLM i)) x₀ := hg.hasFDerivAt.comp x₀ (coordProjCLM i).hasFDerivAt
  rw [← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq,
    (h1.smul_const (EuclideanSpace.single i (1 : ℝ))).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, show coordProjCLM i v = v i from rfl, mul_comm]

private lemma hessianOperator_add_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ₁ φ₂ : E → ℝ} {x : E}
    (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x) :
    TauCeti.hessianOperator (φ₁ + φ₂) x =
      TauCeti.hessianOperator φ₁ x + TauCeti.hessianOperator φ₂ x := by
  have hgrad_ev : ∇ (φ₁ + φ₂) =ᶠ[𝓝 x] ∇ φ₁ + ∇ φ₂ := by
    filter_upwards [(hφ₁.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp),
      (hφ₂.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)] with y h1 h2
    exact TauCeti.gradient_add h1 h2
  have hdiff : ∀ {φ : E → ℝ}, ContDiffAt ℝ 2 φ x → DifferentiableAt ℝ (∇ φ) x :=
    fun {φ} hφ ↦ by
      rw [show ∇ φ = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘
          fderiv ℝ φ from funext fun _ ↦ rfl]
      exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
        |>.differentiableAt.comp x ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    hgrad_ev.fderiv_eq, fderiv_add (hdiff hφ₁) (hdiff hφ₂)]

private lemma infinityLaplacian_fin1_coord {f g : ℝ → ℝ} {f'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)}
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : HasDerivAt g f'' (x 0)) :
    TauCeti.PDE.infinityLaplacian (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x =
      f'' * (g (x 0)) ^ 2 := by
  have hgrad := gradient_coord_comp (hf (x 0))
  have hgrad0 : ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x 0 = g (x 0) := by
    rw [hgrad]; simp
  rw [TauCeti.PDE.infinityLaplacian_def, hessianOperator_coord_comp (.of_forall hf) hg, hgrad0,
    hgrad, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp [sq]; ring

private lemma infinityLaplacian_fin2_add {f₀ f₁ g₀ g₁ : ℝ → ℝ} {f₀'' f₁'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hf₀_cont : ContDiffAt ℝ 2 f₀ (x 0)) (hf₁_cont : ContDiffAt ℝ 2 f₁ (x 1))
    (hf₀ : ∀ᶠ t in 𝓝 (x 0), HasDerivAt f₀ (g₀ t) t) (hg₀ : HasDerivAt g₀ f₀'' (x 0))
    (hf₁ : ∀ᶠ t in 𝓝 (x 1), HasDerivAt f₁ (g₁ t) t) (hg₁ : HasDerivAt g₁ f₁'' (x 1)) :
    TauCeti.PDE.infinityLaplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) + f₁ (y 1)) x =
      f₀'' * (g₀ (x 0)) ^ 2 + f₁'' * (g₁ (x 1)) ^ 2 := by
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f₀ (y 0)
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f₁ (y 1)
  have hφ₀ : ContDiffAt ℝ 2 φ₀ x :=
    hf₀_cont.comp x ((coordProjCLM (ι := Fin 2) 0).contDiff (n := 2)).contDiffAt
  have hφ₁ : ContDiffAt ℝ 2 φ₁ x :=
    hf₁_cont.comp x ((coordProjCLM (ι := Fin 2) 1).contDiff (n := 2)).contDiffAt
  have hgrad : ∇ (φ₀ + φ₁) x =
      g₀ (x 0) • EuclideanSpace.single 0 1 + g₁ (x 1) • EuclideanSpace.single 1 1 := by
    rw [TauCeti.gradient_add (hφ₀.differentiableAt (by simp)) (hφ₁.differentiableAt (by simp)),
      gradient_coord_comp hf₀.self_of_nhds, gradient_coord_comp hf₁.self_of_nhds]
  have hgrad0 : ∇ (φ₀ + φ₁) x 0 = g₀ (x 0) := by rw [hgrad]; simp
  have hgrad1 : ∇ (φ₀ + φ₁) x 1 = g₁ (x 1) := by rw [hgrad]; simp
  have hhess : TauCeti.hessianOperator (φ₀ + φ₁) x (∇ (φ₀ + φ₁) x) =
      (f₀'' * g₀ (x 0)) • EuclideanSpace.single 0 1 +
        (f₁'' * g₁ (x 1)) • EuclideanSpace.single 1 1 := by
    rw [hessianOperator_add_of_contDiffAt hφ₀ hφ₁, add_apply,
      hessianOperator_coord_comp hf₀ hg₀, hessianOperator_coord_comp hf₁ hg₁, hgrad0, hgrad1]
  rw [TauCeti.PDE.infinityLaplacian_def,
    show (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) + f₁ (y 1)) = φ₀ + φ₁ from rfl, hhess, hgrad]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, PiLp.single_apply,
    (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]
  norm_num; ring

private lemma rpow_four_thirds_deriv {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ (4 / 3 : ℝ)) (c * ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))) t := by
  simpa only [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] using
    (Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl ht.ne')).const_mul c

private lemma rpow_one_third_deriv {c t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ c * ((4 / 3 : ℝ) * s ^ (1 / 3 : ℝ)))
      (c * ((4 / 9 : ℝ) * t ^ (-2 / 3 : ℝ))) t := by
  have hd := ((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl ht.ne')).const_mul
    (4 / 3 : ℝ)).const_mul c
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num] at hd; convert hd using 1; ring

private lemma rpow_four_thirds_term {c t : ℝ} (ht : 0 < t) :
    (c * ((4 / 9 : ℝ) * t ^ (-2 / 3 : ℝ))) *
      (c * ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))) ^ 2 = (64 / 81 : ℝ) * c ^ 3 := by
  have hrpow : t ^ (-2 / 3 : ℝ) * (t ^ (1 / 3 : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    norm_num
  calc (c * ((4 / 9 : ℝ) * t ^ (-2 / 3 : ℝ))) * (c * ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ))) ^ 2
      = (64 / 81 : ℝ) * c ^ 3 * (t ^ (-2 / 3 : ℝ) * (t ^ (1 / 3 : ℝ)) ^ 2) := by ring
    _ = (64 / 81 : ℝ) * c ^ 3 := by rw [hrpow, mul_one]

private lemma isViscositySolutionOn_inftyLaplace_of_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {f u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (heq : ∀ x ∈ Ω, TauCeti.PDE.infinityLaplacian u x = -f x) :
    IsViscositySolutionOn Ω (inftyLaplaceOp f) u := by
  rw [isViscositySolutionOn_iff]
  refine ⟨isViscositySubsolutionOn_of_contDiffOn hΩ (isEllipticOp_inftyLaplaceOp f) hu
      fun x hx ↦ ?_,
    isViscositySupersolutionOn_of_contDiffOn hΩ (isEllipticOp_inftyLaplaceOp f) hu
      fun x hx ↦ ?_⟩ <;>
    · rw [inftyLaplaceOp_hessianOperator, heq x hx]; simp

end CoordinateCalculus

/-! ### Section 2: Concrete Introduction Examples (`2509010Revision.tex`, lines 117--124) -/

section IntroductionExamples

/-- The positive open quadrant `{(x₁, x₂) ∈ ℝ² : x₁ > 0, x₂ > 0}`. -/
def posQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}

/-- Definitional unfolding of `posQuadrant`. -/
theorem posQuadrant_def : posQuadrant = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1} := by
  rw [posQuadrant]

@[simp, grind =]
theorem mem_posQuadrant_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ posQuadrant ↔ 0 < x 0 ∧ 0 < x 1 := by rw [posQuadrant_def]; rfl

/-- `posQuadrant` is open in `ℝ²`. -/
theorem isOpen_posQuadrant : IsOpen posQuadrant := by
  rw [posQuadrant_def]
  exact (isOpen_lt continuous_const (coordProjCLM (ι := Fin 2) 0).continuous).inter
    (isOpen_lt continuous_const (coordProjCLM (ι := Fin 2) 1).continuous)

/-- First solution `u(x₁, x₂) = x₁^{4/3} - x₂^{4/3}` (`2509010Revision.tex:120`). -/
def introExU (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ (4 / 3 : ℝ) - (x 1) ^ (4 / 3 : ℝ)

/-- Definitional unfolding of `introExU`. -/
theorem introExU_def (x : EuclideanSpace ℝ (Fin 2)) :
    introExU x = (x 0) ^ (4 / 3 : ℝ) - (x 1) ^ (4 / 3 : ℝ) := by rw [introExU]

@[simp, grind =]
theorem introExU_apply (x : EuclideanSpace ℝ (Fin 2)) :
    introExU x = (x 0) ^ (4 / 3 : ℝ) - (x 1) ^ (4 / 3 : ℝ) := by rw [introExU_def]

/-- Second solution `v(x₁, x₂) = -x₁` (`2509010Revision.tex:120`). -/
def introExV (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -x 0

/-- Definitional unfolding of `introExV`. -/
theorem introExV_def (x : EuclideanSpace ℝ (Fin 2)) : introExV x = -x 0 := by rw [introExV]

@[simp, grind =]
theorem introExV_apply (x : EuclideanSpace ℝ (Fin 2)) : introExV x = -x 0 := by rw [introExV_def]

private lemma contDiffOn_introExU : ContDiffOn ℝ 2 introExU posQuadrant := by
  intro x hx; have hx' := mem_posQuadrant_iff.mp hx
  rw [show introExU = fun y ↦ (y 0) ^ (4 / 3 : ℝ) - (y 1) ^ (4 / 3 : ℝ) from funext introExU_apply]
  exact ((((coordProjCLM (ι := Fin 2) 0).contDiff (n := 2)).contDiffAt.rpow_const_of_ne
    hx'.1.ne').sub (((coordProjCLM (ι := Fin 2) 1).contDiff (n := 2)).contDiffAt.rpow_const_of_ne
      hx'.2.ne')).contDiffWithinAt

private lemma contDiffOn_introExV : ContDiffOn ℝ 2 introExV posQuadrant := by
  rw [show introExV = fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0) from funext introExV_apply]
  exact ((coordProjCLM (ι := Fin 2) 0).contDiff (n := 2)).neg.contDiffOn

/-- `introExU` is a viscosity solution of `-\Delta_\infty u = 0` on `posQuadrant`. -/
theorem isViscositySolutionOn_introExU :
    IsViscositySolutionOn posQuadrant (inftyLaplaceOp 0) introExU := by
  refine isViscositySolutionOn_inftyLaplace_of_eq isOpen_posQuadrant contDiffOn_introExU
    fun x hx ↦ ?_
  have hx' := mem_posQuadrant_iff.mp hx
  rw [show introExU = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ) * (y 0) ^ (4 / 3 : ℝ) + (-1 : ℝ) * (y 1) ^ (4 / 3 : ℝ) from by
        ext y; simp [introExU_apply]; ring,
    infinityLaplacian_fin2_add (contDiffAt_rpow_four_thirds hx'.1.ne')
      (contDiffAt_rpow_four_thirds hx'.2.ne')
      ((eventually_gt_nhds hx'.1).mono fun _ ht ↦ rpow_four_thirds_deriv ht)
      (rpow_one_third_deriv hx'.1)
      ((eventually_gt_nhds hx'.2).mono fun _ ht ↦ rpow_four_thirds_deriv ht)
      (rpow_one_third_deriv hx'.2),
    rpow_four_thirds_term hx'.1, rpow_four_thirds_term hx'.2]
  norm_num

/-- `introExV` is a viscosity solution of `-\Delta_\infty v = 0` on `posQuadrant`. -/
theorem isViscositySolutionOn_introExV :
    IsViscositySolutionOn posQuadrant (inftyLaplaceOp 0) introExV := by
  refine isViscositySolutionOn_inftyLaplace_of_eq isOpen_posQuadrant contDiffOn_introExV
    fun x _ ↦ ?_
  have h0 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (-1 : ℝ) * t) (x 0) :=
    contDiffAt_const.mul (contDiffAt_id (n := 2))
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (0 : ℝ) * t) (x 1) :=
    contDiffAt_const.mul (contDiffAt_id (n := 2))
  rw [show introExV = fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) * y 0 + (0 : ℝ) * y 1 from by
      ext y; simp [introExV_apply],
    infinityLaplacian_fin2_add h0 h1
      (.of_forall fun t ↦ by simpa using (hasDerivAt_id t).const_mul (-1)) (hasDerivAt_const _ _)
      (.of_forall fun t ↦ by simpa using (hasDerivAt_id t).const_mul 0) (hasDerivAt_const _ _)]
  simp

/-- The common-variable sum `introExU + introExV` fails to be a viscosity subsolution of
`-\Delta_\infty w = 0` on `posQuadrant` (witnessed at `(1, 1)` where `-\Delta_\infty = 20/27`). -/
theorem not_isViscositySubsolutionOn_introExU_add_introExV :
    ¬ IsViscositySubsolutionOn posQuadrant (inftyLaplaceOp 0) (introExU + introExV) := by
  intro hsub; rw [isViscositySubsolutionOn_iff] at hsub
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₀ : x₀ ∈ posQuadrant := by simp [x₀]
  have hle := hsub.2 x₀ hx₀ (introExU + introExV) (contDiffOn_introExU.add contDiffOn_introExV)
    (by simp only [sub_self]; exact isLocalMaxOn_const)
  rw [inftyLaplaceOp_hessianOperator] at hle
  have hx0 : (0 : ℝ) < x₀ 0 := by simp [x₀]
  have hx1 : (0 : ℝ) < x₀ 1 := by simp [x₀]
  have hf0 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (4 / 3 : ℝ) - t) (x₀ 0) :=
    ((contDiffAt_id (n := 2)).rpow_const_of_ne hx0.ne').sub (contDiffAt_id (n := 2))
  have hg0 : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (1 / 3 : ℝ) - 1)
      ((4 / 9 : ℝ) * (x₀ 0) ^ (-2 / 3 : ℝ)) (x₀ 0) := by
    have hd := ((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hx0.ne')).const_mul
      (4 / 3 : ℝ)).sub_const (1 : ℝ)
    rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num] at hd; convert hd using 1; ring
  have hinf : TauCeti.PDE.infinityLaplacian (introExU + introExV) x₀ = -(20 / 27 : ℝ) := by
    rw [show introExU + introExV = fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((y 0) ^ (4 / 3 : ℝ) - y 0) + (-1 : ℝ) * (y 1) ^ (4 / 3 : ℝ) from by
          ext y; simp [introExU_apply, introExV_apply]; ring,
      infinityLaplacian_fin2_add hf0 (contDiffAt_rpow_four_thirds hx1.ne')
        ((eventually_gt_nhds hx0).mono fun t ht ↦ by
          have hd := (Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl ht.ne')).fun_sub
            (hasDerivAt_id t)
          rwa [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at hd)
        hg0 ((eventually_gt_nhds hx1).mono fun _ ht ↦ rpow_four_thirds_deriv ht)
        (rpow_one_third_deriv hx1),
      show x₀ 0 = 1 by simp [x₀], show x₀ 1 = 1 by simp [x₀]]
    norm_num
  rw [hinf] at hle; norm_num at hle

/-- The common-variable sum `introExU + introExV` is NOT a viscosity solution of
`-\Delta_\infty = 0` on `posQuadrant` (`2509010Revision.tex:120`). -/
theorem not_isViscositySolutionOn_introExU_add_introExV :
    ¬ IsViscositySolutionOn posQuadrant (inftyLaplaceOp 0) (introExU + introExV) :=
  fun h ↦ not_isViscositySubsolutionOn_introExU_add_introExV (isViscositySolutionOn_iff.mp h).1

/-- Disjoint sum `disjointSum introExU introExV` is a viscosity solution on
`prodDomain posQuadrant posQuadrant`. -/
theorem isViscositySolutionOn_disjointSum_introEx :
    IsViscositySolutionOn (prodDomain posQuadrant posQuadrant) (inftyLaplaceOp 0)
      (disjointSum introExU introExV) := by
  rw [show (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ) =
    disjointSum 0 0 from by ext z; simp [disjointSum_apply]]
  exact isViscositySolutionOn_disjointSum_inftyLaplace isOpen_posQuadrant isOpen_posQuadrant
    continuousOn_const continuousOn_const isViscositySolutionOn_introExU
    isViscositySolutionOn_introExV

/-- Four-dimensional disjoint sum `w(x₁, x₂, x₃, x₄) = x₁^{4/3} - x₂^{4/3} - x₃` is a viscosity
solution of `-\Delta_\infty w = 0` on `posQuadrant × posQuadrant ⊆ ℝ⁴`
(`2509010Revision.tex:122`). -/
theorem isViscositySolutionOn_introExW :
    IsViscositySolutionOn ((euclideanSumEquiv 2 2).symm ⁻¹' prodDomain posQuadrant posQuadrant)
      (inftyLaplaceOp 0) (disjointSum introExU introExV ∘ (euclideanSumEquiv 2 2).symm) := by
  have h0 : (fun x p X ↦ inftyLaplaceOp 0 x p X -
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x) = inftyLaplaceOp 0 := by
    ext x p X; simp [inftyLaplaceOp_apply]
  have h := (satisfiesDisjointSuperposition_def (fun _ ↦ inftyLaplaceOp 0)).mp
    satisfiesDisjointSuperposition_inftyLaplace isOpen_posQuadrant isOpen_posQuadrant
    continuousOn_const continuousOn_const (h0 ▸ isViscositySolutionOn_introExU)
    (h0 ▸ isViscositySolutionOn_introExV)
  dsimp only at h
  rwa [show (fun z r Z ↦ inftyLaplaceOp 0 z r Z -
      (disjointSum (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∘ (euclideanSumEquiv 2 2).symm) z) =
      inftyLaplaceOp 0 from by ext z r Z; simp [inftyLaplaceOp_apply, disjointSum_apply]] at h

/-- Explicit coordinate evaluation of the four-dimensional disjoint sum
`w(z) = z₀^{4/3} - z₁^{4/3} - z₂` (`2509010Revision.tex:122`). -/
theorem introExW_apply (z : EuclideanSpace ℝ (Fin (2 + 2))) :
    (disjointSum introExU introExV ∘ (euclideanSumEquiv 2 2).symm) z =
      (z 0) ^ (4 / 3 : ℝ) - (z 1) ^ (4 / 3 : ℝ) - z 2 := by
  simp only [Function.comp_apply, disjointSum_apply, euclideanSumEquiv_symm_apply,
    introExU_apply, introExV_apply]
  have h0 : finSumFinEquiv (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) = 0 := by decide
  have h1 : finSumFinEquiv (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2) = 1 := by decide
  have h2 : finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) = 2 := by decide
  rw [h0, h1, h2]
  ring

end IntroductionExamples

/-! ### Section 3: Lindgren Perturbation (`2509010Revision.tex`, lines 131--142) -/

section LindgrenPerturbation

/-- Repaired Lindgren auxiliary function `v(y₁, y₂) = a y₁ - b |y₂|^{4/3}` on `ℝ²`
(`2509010Revision.tex:134`), satisfying `-\Delta_\infty v = (64/81) b³` on all of `ℝ²`
(using `- b` rather than the source's `+ b` sign; see `Errata.lean`). -/
def lindgrenAux (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a * y 0 - b * |y 1| ^ (4 / 3 : ℝ)

/-- Definitional unfolding of `lindgrenAux`. -/
theorem lindgrenAux_def (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    lindgrenAux a b y = a * y 0 - b * |y 1| ^ (4 / 3 : ℝ) := by rw [lindgrenAux]

@[simp, grind =]
theorem lindgrenAux_apply (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    lindgrenAux a b y = a * y 0 - b * |y 1| ^ (4 / 3 : ℝ) := by rw [lindgrenAux_def]

private lemma hasDerivAt_abs_rpow_four_thirds (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s : ℝ ↦ |s| ^ (4 / 3 : ℝ)) d t ∧ (t = 0 → d = 0) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ (4 / 3 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ (4 / 3 : ℝ) :=
      (eventually_lt_nhds ht).mono fun s (hs : s < 0) ↦ by dsimp only; rw [abs_of_neg hs]
    have hneg : HasDerivAt (fun s : ℝ ↦ (-s) ^ (4 / 3 : ℝ))
        (-(4 / 3 : ℝ) * (-t) ^ (1 / 3 : ℝ)) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ))
        (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_id t).neg)
      rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at h1
      exact h1.congr_deriv (by ring)
    exact ⟨_, hneg.congr_of_eventuallyEq hev, fun h ↦ absurd h ht.ne⟩
  · refine ⟨0, hasDerivAt_iff_tendsto_slope_zero.mpr ?_, fun _ ↦ rfl⟩
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hcont : Tendsto (fun s : ℝ ↦ |s| ^ (1 / 3 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s| ^ (1 / 3 : ℝ)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have hs_abs : 0 < |s| := abs_pos.mpr hs
    have hpow : |s| ^ (4 / 3 : ℝ) = |s| * |s| ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hs_abs, Real.rpow_one]
    simp only [zero_add, abs_zero, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0), sub_zero,
      smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs, hpow,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    rw [inv_mul_cancel_left₀ hs_abs.ne']
  · have hev : (fun s : ℝ ↦ |s| ^ (4 / 3 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (4 / 3 : ℝ) :=
      (eventually_gt_nhds ht).mono fun s (hs : 0 < s) ↦ by dsimp only; rw [abs_of_pos hs]
    have hpos : HasDerivAt (fun s : ℝ ↦ s ^ (4 / 3 : ℝ)) ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ)) t := by
      simpa only [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] using
        Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl ht.ne')
    exact ⟨_, hpos.congr_of_eventuallyEq hev, fun h ↦ absurd h ht.ne'⟩

private lemma differentiableAt_lindgrenAux (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (lindgrenAux a b) y := by
  obtain ⟨d, hd, _⟩ := hasDerivAt_abs_rpow_four_thirds (y 1)
  rw [show lindgrenAux a b = fun w ↦ a * w 0 - b * |w 1| ^ (4 / 3 : ℝ) from
    funext (lindgrenAux_apply a b)]
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0) y :=
    ((hasDerivAt_id (y 0)).const_mul a).hasFDerivAt.comp y
      (coordProjCLM (ι := Fin 2) 0).hasFDerivAt |>.differentiableAt
  have hd1 : HasDerivAt (fun s : ℝ ↦ b * |s| ^ (4 / 3 : ℝ)) (b * d)
      (coordProjCLM (ι := Fin 2) 1 y) := hd.const_mul b
  have h1 : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ b * |w 1| ^ (4 / 3 : ℝ)) y :=
    (hd1.hasFDerivAt.comp y (coordProjCLM (ι := Fin 2) 1).hasFDerivAt).differentiableAt
  exact h0.sub h1

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {y e : E} {t₀ : ℝ} (hf : DifferentiableAt ℝ f (y + t₀ • e)) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • e)) (fderiv ℝ f (y + t₀ • e) e) t₀ := by
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • e) e t₀ :=
    (HasDerivAt.const_add y ((hasDerivAt_id t₀).smul_const e)).congr_deriv (one_smul ℝ e)
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
    (hf.hasFDerivAt.comp t₀ hγ.hasFDerivAt).hasDerivAt

private lemma gradient_lindgrenAux_fst (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ∇ (lindgrenAux a b) y 0 = a := by
  have hd := differentiableAt_lindgrenAux a b y
  have hline :
      HasDerivAt (fun t : ℝ ↦ lindgrenAux a b (y + t • EuclideanSpace.single 0 1)) a 0 := by
    have heq : (fun t : ℝ ↦ lindgrenAux a b (y + t • EuclideanSpace.single 0 1)) =
        fun t : ℝ ↦ a * (y 0 + t) - b * |y 1| ^ (4 / 3 : ℝ) := by
      ext t; simp [lindgrenAux_apply]
    rw [heq]
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_add (y 0)).const_mul a).sub_const
      (b * |y 1| ^ (4 / 3 : ℝ))
    simpa [mul_one] using h1
  have hd0 : DifferentiableAt ℝ (lindgrenAux a b) (y + (0 : ℝ) • EuclideanSpace.single 0 1) := by
    simpa using hd
  have heq_f : fderiv ℝ (lindgrenAux a b) y (EuclideanSpace.single 0 1) = a := by
    simpa using (hasDerivAt_comp_line hd0).unique hline
  calc ∇ (lindgrenAux a b) y 0
      = ⟪∇ (lindgrenAux a b) y, EuclideanSpace.single 0 1⟫_ℝ := by
          rw [EuclideanSpace.inner_single_right]; simp
    _ = fderiv ℝ (lindgrenAux a b) y (EuclideanSpace.single 0 1) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
    _ = a := heq_f

private lemma gradient_lindgrenAux_at_zero (a b : ℝ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y 1 = 0) :
    ∇ (lindgrenAux a b) y = a • EuclideanSpace.single 0 1 := by
  obtain ⟨d, hd, hd0⟩ := hasDerivAt_abs_rpow_four_thirds (y 1)
  rw [hd0 hy] at hd
  have hline :
      HasDerivAt (fun t : ℝ ↦ lindgrenAux a b (y + t • EuclideanSpace.single 1 1)) 0 0 := by
    have heq : (fun t : ℝ ↦ lindgrenAux a b (y + t • EuclideanSpace.single 1 1)) =
        fun t : ℝ ↦ a * y 0 - b * |y 1 + t| ^ (4 / 3 : ℝ) := by
      ext t; simp [lindgrenAux_apply]
    rw [heq]
    have hadd : HasDerivAt (fun t : ℝ ↦ y 1 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (y 1)
    have hd' : HasDerivAt (fun s : ℝ ↦ |s| ^ (4 / 3 : ℝ)) 0 (y 1 + 0) := by
      simpa using hd
    exact ((hasDerivAt_const (0 : ℝ) (a * y 0)).sub ((hd'.comp 0 hadd).const_mul b)).congr_deriv
      (by ring)
  have hd_at : DifferentiableAt ℝ (lindgrenAux a b)
      (y + (0 : ℝ) • EuclideanSpace.single 1 1) := by
    simpa using differentiableAt_lindgrenAux a b y
  have heq_f : fderiv ℝ (lindgrenAux a b) y (EuclideanSpace.single 1 1) = 0 := by
    simpa using (hasDerivAt_comp_line hd_at).unique hline
  have h1 : ∇ (lindgrenAux a b) y 1 = 0 := by
    calc ∇ (lindgrenAux a b) y 1
        = ⟪∇ (lindgrenAux a b) y, EuclideanSpace.single 1 1⟫_ℝ := by
            rw [EuclideanSpace.inner_single_right]; simp
      _ = fderiv ℝ (lindgrenAux a b) y (EuclideanSpace.single 1 1) := by
            rw [gradient, InnerProductSpace.toDual_symm_apply]
      _ = 0 := heq_f
  ext i; fin_cases i
  · simpa using gradient_lindgrenAux_fst a b y
  · simpa using h1

private def reflectSnd : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 ![y 0, -y 1]
  invFun y := WithLp.toLp 2 ![y 0, -y 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp
    · simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma reflectSnd_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd.symm y = WithLp.toLp 2 ![y 0, -y 1] := by
  apply reflectSnd.injective
  ext i; fin_cases i <;> simp [reflectSnd]

private lemma inftyLaplaceOp_comp_linearIsometryEquiv_symm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (f : E₁ → ℝ) (x p : E₁) (X : E₁ →L[ℝ] E₁) :
    inftyLaplaceOp (f ∘ e.symm) (e x) (e p)
      ((e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂) ∘L X ∘L
        (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁)) = inftyLaplaceOp f x p X := by
  simp

private lemma isViscositySolutionOn_lindgrenAux_pos (a b : ℝ) :
    IsViscositySolutionOn {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1}
      (inftyLaplaceOp (fun _ ↦ (64 / 81 : ℝ) * b ^ 3)) (lindgrenAux a b) := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} :=
    isOpen_lt continuous_const (coordProjCLM (ι := Fin 2) 1).continuous
  have hcd : ContDiffOn ℝ 2 (lindgrenAux a b) {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} := by
    intro y hy
    have hcd_loc : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦
        a * w 0 - b * (w 1) ^ (4 / 3 : ℝ)) y :=
      (contDiffAt_const.mul ((coordProjCLM (ι := Fin 2) 0).contDiff (n := 2)).contDiffAt).sub
        (contDiffAt_const.mul (((coordProjCLM (ι := Fin 2) 1).contDiff
          (n := 2)).contDiffAt.rpow_const_of_ne (by exact (hy : 0 < y 1).ne')))
    have hev : (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 - b * (w 1) ^ (4 / 3 : ℝ)) =ᶠ[𝓝 y]
        lindgrenAux a b :=
      Filter.Eventually.mono (hopen.mem_nhds hy) fun w (hw : 0 < w 1) ↦ by
        simp [lindgrenAux_apply, abs_of_pos hw]
    exact (hcd_loc.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  refine isViscositySolutionOn_inftyLaplace_of_eq hopen hcd fun y hy ↦ ?_
  have hy' : 0 < y 1 := hy
  have hev_fn : lindgrenAux a b =ᶠ[𝓝 y]
      fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 + (-b) * (w 1) ^ (4 / 3 : ℝ) :=
    Filter.Eventually.mono (hopen.mem_nhds hy) fun w (hw : 0 < w 1) ↦ by
      simp [lindgrenAux_apply, abs_of_pos hw]; ring
  have h0 : ContDiffAt ℝ 2 (fun t : ℝ ↦ a * t) (y 0) :=
    contDiffAt_const.mul (contDiffAt_id (n := 2))
  have hgrad_ev : ∇ (lindgrenAux a b) =ᶠ[𝓝 y]
      ∇ (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 + (-b) * (w 1) ^ (4 / 3 : ℝ)) :=
    (hev_fn.fderiv (𝕜 := ℝ)).mono fun w hw ↦ by simp only [gradient, hw]
  have hinf_eq : TauCeti.PDE.infinityLaplacian (lindgrenAux a b) y =
      TauCeti.PDE.infinityLaplacian
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 + (-b) * (w 1) ^ (4 / 3 : ℝ)) y := by
    rw [TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
      ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_ev.fderiv_eq,
      hgrad_ev.eq_of_nhds]
  rw [hinf_eq, infinityLaplacian_fin2_add h0 (contDiffAt_rpow_four_thirds hy'.ne')
    (.of_forall fun t ↦ by simpa using (hasDerivAt_id t).const_mul a) (hasDerivAt_const _ _)
    ((eventually_gt_nhds hy').mono fun _ ht ↦ rpow_four_thirds_deriv ht)
    (rpow_one_third_deriv hy'), rpow_four_thirds_term hy']
  ring

private lemma isViscositySolutionOn_lindgrenAux_neg (a b : ℝ) :
    IsViscositySolutionOn {y : EuclideanSpace ℝ (Fin 2) | y 1 < 0}
      (inftyLaplaceOp (fun _ ↦ (64 / 81 : ℝ) * b ^ 3)) (lindgrenAux a b) := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} :=
    isOpen_lt continuous_const (coordProjCLM (ι := Fin 2) 1).continuous
  have htrans := isViscositySolutionOn_comp_linearIsometryEquiv_symm reflectSnd hopen
    (fun x _ p X _ ↦ inftyLaplaceOp_comp_linearIsometryEquiv_symm reflectSnd _ x p X)
    (isViscositySolutionOn_lindgrenAux_pos a b)
  have hpre : reflectSnd.symm ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} =
      {y : EuclideanSpace ℝ (Fin 2) | y 1 < 0} := by
    ext y; simp [reflectSnd_symm_apply]
  have hcomp : lindgrenAux a b ∘ reflectSnd.symm = lindgrenAux a b := by
    ext y; simp [lindgrenAux_apply, reflectSnd_symm_apply]
  rwa [hpre, hcomp] at htrans

private lemma deriv_deriv_comp_line {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y₀ e : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ y₀) :
    deriv (deriv (fun t : ℝ ↦ φ (y₀ + t • e))) 0 =
      ⟪TauCeti.hessianOperator φ y₀ e, e⟫_ℝ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y₀ + t • e
  have hγ : ∀ t : ℝ, HasDerivAt γ e t := fun t ↦
    (HasDerivAt.const_add y₀ ((hasDerivAt_id t).smul_const e)).congr_deriv (one_smul ℝ e)
  have hφ_ev : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hγ_tend : Tendsto γ (𝓝 0) (𝓝 y₀) := by
    simpa [γ] using (hγ 0).continuousAt.tendsto
  have hderiv_ev : (fun t : ℝ ↦ deriv (φ ∘ γ) t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ⟪∇ φ (γ t), e⟫_ℝ := by
    filter_upwards [hγ_tend.eventually hφ_ev] with t ht
    have hcomp := (hasDerivAt_comp_line ht).deriv
    change deriv (φ ∘ γ) t = ⟪∇ φ (γ t), e⟫_ℝ
    rw [show φ ∘ γ = fun s ↦ φ (y₀ + s • e) from rfl, hcomp,
      ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient]
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) y₀ := by
    let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    rw [show ∇ φ = iso.toContinuousLinearEquiv ∘ fderiv ℝ φ from funext fun _ ↦ rfl]
    exact iso.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp y₀
      ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hinner_d : HasDerivAt (fun t : ℝ ↦ ⟪∇ φ (γ t), e⟫_ℝ)
      ⟪fderiv ℝ (∇ φ) y₀ e, e⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun t ↦ ∇ φ (γ t)) (fderiv ℝ (∇ φ) y₀ e) 0 := by
      have hgrad_at : HasFDerivAt (∇ φ) (fderiv ℝ (∇ φ) y₀) (γ 0) := by
        simpa [γ] using hgrad_diff.hasFDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
        (hgrad_at.comp 0 (hγ 0).hasFDerivAt).hasDerivAt
    simpa using h1.inner ℝ (hasDerivAt_const 0 e)
  rw [show (fun t : ℝ ↦ φ (y₀ + t • e)) = φ ∘ γ from rfl, hderiv_ev.deriv_eq, hinner_d.deriv,
    TauCeti.fderiv_gradient]

private lemma continuous_lindgrenAux (a b : ℝ) : Continuous (lindgrenAux a b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0) :=
    continuous_const.mul (coordProjCLM (ι := Fin 2) 0).continuous
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ b * |y 1| ^ (4 / 3 : ℝ)) :=
    continuous_const.mul
      ((coordProjCLM (ι := Fin 2) 1).continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num))
  rw [show lindgrenAux a b = fun y ↦ a * y 0 - b * |y 1| ^ (4 / 3 : ℝ) from
    funext (lindgrenAux_apply a b)]
  exact h0.sub h1

private lemma gradient_eq_of_sub_fderiv_zero {a b : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy : y₀ 1 = 0)
    (hf0 : fderiv ℝ (lindgrenAux a b - φ) y₀ = 0) (hφ : ContDiffAt ℝ 2 φ y₀) :
    ∇ φ y₀ = a • EuclideanSpace.single 0 1 := by
  rw [fderiv_sub (differentiableAt_lindgrenAux a b y₀) (hφ.differentiableAt (by simp)),
    sub_eq_zero] at hf0
  rw [show ∇ φ y₀ = ∇ (lindgrenAux a b) y₀ from by simp only [gradient, hf0],
    gradient_lindgrenAux_at_zero a b hy]

private lemma isViscositySubsolutionOn_lindgrenAux_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsViscositySubsolutionOn Set.univ
      (inftyLaplaceOp (fun _ ↦ (64 / 81 : ℝ) * b ^ 3)) (lindgrenAux a b) := by
  rw [isViscositySubsolutionOn_iff]
  refine ⟨(continuous_lindgrenAux a b).continuousOn.upperSemicontinuousOn,
    fun y₀ _ φ hφ hmax ↦ ?_⟩
  rcases lt_trichotomy (y₀ 1) 0 with hy_neg | hy_zero | hy_pos
  · exact (isViscositySubsolutionOn_iff.mp
      (isViscositySolutionOn_iff.mp (isViscositySolutionOn_lindgrenAux_neg a b)).1).2
        y₀ hy_neg φ (hφ.mono (Set.subset_univ _)) (hmax.mono (Set.subset_univ _))
  · have hφ_at : ContDiffAt ℝ 2 φ y₀ := hφ.contDiffAt Filter.univ_mem
    have hmax' : IsLocalMax (fun y ↦ lindgrenAux a b y - φ y) y₀ := by
      rwa [IsLocalMaxOn, nhdsWithin_univ] at hmax
    have hgrad_φ := gradient_eq_of_sub_fderiv_zero hy_zero hmax'.fderiv_eq_zero hφ_at
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let h : ℝ → ℝ := fun t ↦ a * (y₀ 0 + t) - φ (y₀ + t • e₀)
    have hh_max : IsLocalMax h 0 := by
      have hγ_cont : Continuous (fun t : ℝ ↦ y₀ + t • e₀) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hγ_tend : Tendsto (fun t : ℝ ↦ y₀ + t • e₀) (𝓝 0) (𝓝 y₀) := by
        simpa using (hγ_cont.continuousAt (x := 0)).tendsto
      filter_upwards [hγ_tend.eventually hmax'] with t ht
      simpa [h, lindgrenAux_apply, e₀, hy_zero] using ht
    have hh_cd : ContDiffAt ℝ 2 h 0 :=
      (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).sub
        ((by simpa using hφ_at : ContDiffAt ℝ 2 φ (y₀ + (0 : ℝ) • e₀)).comp 0
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    have hh_d2 : deriv (deriv h) 0 ≤ 0 :=
      TauCeti.deriv_deriv_nonpos_of_isLocalMax hh_cd.continuousAt hh_max
    have hh_d2_eq : deriv (deriv h) 0 = -⟪TauCeti.hessianOperator φ y₀ e₀, e₀⟫_ℝ := by
      have hd1 : deriv h = fun t : ℝ ↦ a - deriv (fun s : ℝ ↦ φ (y₀ + s • e₀)) t := by
        ext t
        have h1 : HasDerivAt (fun s : ℝ ↦ a * (y₀ 0 + s)) a t :=
          (((hasDerivAt_id t).const_add (y₀ 0)).const_mul a).congr_deriv (mul_one a)
        have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ φ (y₀ + s • e₀)) t :=
          ((hφ.contDiffAt Filter.univ_mem).comp t
            ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))).differentiableAt
              (by simp)
        exact (h1.sub h2.hasDerivAt).deriv
      have hcd_line : ContDiff ℝ 2 (fun s : ℝ ↦ φ (y₀ + s • e₀)) :=
        (contDiff_iff_contDiffAt.mpr fun _ ↦ hφ.contDiffAt Filter.univ_mem).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hd_diff : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ φ (y₀ + s • e₀))) 0 :=
        ((contDiff_succ_iff_deriv.mp hcd_line).2.2.contDiffAt).differentiableAt one_ne_zero
      have hsub_d : HasDerivAt (fun t : ℝ ↦ a - deriv (fun s : ℝ ↦ φ (y₀ + s • e₀)) t)
          (-deriv (deriv (fun s : ℝ ↦ φ (y₀ + s • e₀))) 0) 0 :=
        ((hasDerivAt_const 0 a).sub hd_diff.hasDerivAt).congr_deriv (by ring)
      rw [hd1, hsub_d.deriv, deriv_deriv_comp_line hφ_at]
    have hhess_nonneg : 0 ≤ ⟪TauCeti.hessianOperator φ y₀ e₀, e₀⟫_ℝ := by linarith
    rw [inftyLaplaceOp_apply, hgrad_φ, map_smul, real_inner_smul_left, real_inner_smul_right]
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb 3
    nlinarith
  · exact (isViscositySubsolutionOn_iff.mp
      (isViscositySolutionOn_iff.mp (isViscositySolutionOn_lindgrenAux_pos a b)).1).2
        y₀ hy_pos φ (hφ.mono (Set.subset_univ _)) (hmax.mono (Set.subset_univ _))

private lemma inftyLaplaceOp_neg_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ) (x p : E) (X : E →L[ℝ] E) :
    -inftyLaplaceOp f x (-p) (-X) = inftyLaplaceOp (-f) x p X := by
  simp only [inftyLaplaceOp_apply, neg_apply, map_neg, inner_neg_left, inner_neg_right,
    Pi.neg_apply]
  ring

private lemma isViscositySolutionOn_lindgrenAux_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IsViscositySolutionOn Set.univ
      (inftyLaplaceOp (fun _ ↦ (64 / 81 : ℝ) * b ^ 3)) (lindgrenAux a b) := by
  rw [isViscositySolutionOn_iff]
  refine ⟨isViscositySubsolutionOn_lindgrenAux_nonneg a hb, ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [isViscositySupersolutionOn_iff_neg]
    have hsub := isViscositySubsolutionOn_lindgrenAux_nonneg (-a) le_rfl
    have hneg_u : -lindgrenAux a 0 = lindgrenAux (-a) 0 := by ext y; simp [lindgrenAux_apply]
    have hneg_f : -(fun _ : EuclideanSpace ℝ (Fin 2) ↦ (64 / 81 : ℝ) * (0 : ℝ) ^ 3) =
        fun _ ↦ (64 / 81 : ℝ) * (0 : ℝ) ^ 3 := by ext y; simp
    rw [hneg_u]
    simpa only [inftyLaplaceOp_neg_dual, hneg_f] using hsub
  · rw [isViscositySupersolutionOn_iff]
    refine ⟨(continuous_lindgrenAux a b).continuousOn.lowerSemicontinuousOn,
      fun y₀ _ φ hφ hmin ↦ ?_⟩
    rcases lt_trichotomy (y₀ 1) 0 with hy_neg | hy_zero | hy_pos
    · exact (isViscositySupersolutionOn_iff.mp
        (isViscositySolutionOn_iff.mp (isViscositySolutionOn_lindgrenAux_neg a b)).2).2
          y₀ hy_neg φ (hφ.mono (Set.subset_univ _)) (hmin.mono (Set.subset_univ _))
    · exfalso
      have hφ_at : ContDiffAt ℝ 2 φ y₀ := hφ.contDiffAt Filter.univ_mem
      have hmin' : IsLocalMin (fun y ↦ lindgrenAux a b y - φ y) y₀ := by
        rwa [IsLocalMinOn, nhdsWithin_univ] at hmin
      have hgrad_φ := gradient_eq_of_sub_fderiv_zero hy_zero hmin'.fderiv_eq_zero hφ_at
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      let g : ℝ → ℝ := fun t ↦ φ (y₀ + t • e₁)
      have hg_cd : ContDiff ℝ 2 g :=
        (contDiff_iff_contDiffAt.mpr fun _ ↦ hφ.contDiffAt Filter.univ_mem).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hg_d0 : deriv g 0 = 0 := by
        have hd_φ : DifferentiableAt ℝ φ (y₀ + (0 : ℝ) • e₁) := by
          simpa using hφ_at.differentiableAt (by simp)
        rw [show g = fun t ↦ φ (y₀ + t • e₁) from rfl, (hasDerivAt_comp_line hd_φ).deriv]
        simp only [zero_smul, add_zero]
        rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient, hgrad_φ,
          real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp [e₁]
      have hg'_diff : DifferentiableAt ℝ (deriv g) 0 :=
        ((contDiff_succ_iff_deriv.mp hg_cd).2.2.contDiffAt).differentiableAt one_ne_zero
      let C : ℝ := |deriv (deriv g) 0| + 1
      have hC_pos : 0 < C := by positivity
      have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ * deriv g t - deriv (deriv g) 0| < 1 := by
        have ht := hasDerivAt_iff_tendsto_slope_zero.mp hg'_diff.hasDerivAt
        filter_upwards [Metric.tendsto_nhds.mp ht 1 one_pos] with t ht'
        simpa [hg_d0, Real.dist_eq] using ht'
      have hmin_t : ∀ᶠ t in 𝓝 (0 : ℝ),
          lindgrenAux a b y₀ - φ y₀ ≤ lindgrenAux a b (y₀ + t • e₁) - φ (y₀ + t • e₁) := by
        have hγ_cont : Continuous (fun t : ℝ ↦ y₀ + t • e₁) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hγ_tend : Tendsto (fun t : ℝ ↦ y₀ + t • e₁) (𝓝 0) (𝓝 y₀) := by
          simpa using (hγ_cont.continuousAt (x := 0)).tendsto
        exact hγ_tend.eventually hmin'
      rw [eventually_nhdsWithin_iff] at hslope
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hslope.and hmin_t)
      let t₀ : ℝ := min (δ / 2) ((b / (2 * C)) ^ (3 / 2 : ℝ))
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (Real.rpow_pos_of_pos (by positivity) _)
      have ht₀_lt : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hderiv_bd : ∀ s ∈ Set.Icc 0 t₀, ‖deriv g s‖ ≤ C * t₀ := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rw [hg_d0, norm_zero]; positivity
        · have hs1 := (hδ (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
            exact lt_of_le_of_lt hs.2 ht₀_lt)).1 hs_pos.ne'
          have habs_inv : |s⁻¹ * deriv g s| ≤ C := by
            linarith [abs_sub_abs_le_abs_sub (s⁻¹ * deriv g s) (deriv (deriv g) 0)]
          rw [abs_mul, abs_inv, abs_of_pos hs_pos] at habs_inv
          have hs2 : |deriv g s| ≤ C * s := ((inv_mul_le_iff₀ hs_pos).mp habs_inv).trans_eq
            (mul_comm s C)
          simpa [Real.norm_eq_abs] using hs2.trans (mul_le_mul_of_nonneg_left hs.2 hC_pos.le)
      have hg_mv : |g t₀ - g 0| ≤ C * t₀ ^ 2 := by
        have hm := (convex_Icc 0 t₀).norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hg_cd.differentiable (by simp) s)) hderiv_bd
          (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le)
        simpa [Real.norm_eq_abs, abs_of_pos ht₀_pos, sq, mul_assoc] using hm
      have ht₀_min := (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt)).2
      rw [show lindgrenAux a b (y₀ + t₀ • e₁) = lindgrenAux a b y₀ - b * t₀ ^ (4 / 3 : ℝ) by
        simp [lindgrenAux_apply, e₁, hy_zero, abs_of_pos ht₀_pos]] at ht₀_min
      have hlow : b * t₀ ^ (4 / 3 : ℝ) ≤ g 0 - g t₀ := by
        change lindgrenAux a b y₀ - φ y₀ ≤ _ at ht₀_min
        dsimp only [g]; simp only [zero_smul, add_zero]; linarith
      have hpow_le : t₀ ^ (2 / 3 : ℝ) ≤ b / (2 * C) := by
        have h1 := Real.rpow_le_rpow ht₀_pos.le
          (min_le_right (δ / 2) ((b / (2 * C)) ^ (3 / 2 : ℝ))) (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one] at h1
      have hupp : C * t₀ ^ 2 ≤ (b / 2) * t₀ ^ (4 / 3 : ℝ) := by
        rw [show t₀ ^ 2 = t₀ ^ (2 / 3 : ℝ) * t₀ ^ (4 / 3 : ℝ) by
          rw [← Real.rpow_add ht₀_pos, show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two],
          ← mul_assoc]
        have hmul : C * t₀ ^ (2 / 3 : ℝ) ≤ b / 2 := by
          calc C * t₀ ^ (2 / 3 : ℝ) ≤ C * (b / (2 * C)) :=
                mul_le_mul_of_nonneg_left hpow_le hC_pos.le
            _ = b / 2 := by field_simp
        exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ht₀_pos.le _)
      have hb_rpow : 0 < b * t₀ ^ (4 / 3 : ℝ) := mul_pos hb_pos (Real.rpow_pos_of_pos ht₀_pos _)
      linarith [(abs_le.mp hg_mv).1]
    · exact (isViscositySupersolutionOn_iff.mp
        (isViscositySolutionOn_iff.mp (isViscositySolutionOn_lindgrenAux_pos a b)).2).2
          y₀ hy_pos φ (hφ.mono (Set.subset_univ _)) (hmin.mono (Set.subset_univ _))

private lemma isViscositySolutionOn_inftyLaplace_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {f u : E → ℝ}
    (hu : IsViscositySolutionOn Ω (inftyLaplaceOp f) u) :
    IsViscositySolutionOn Ω (inftyLaplaceOp (-f)) (-u) := by
  rw [isViscositySolutionOn_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · have h := isViscositySupersolutionOn_iff_neg.mp hu.2
    simpa only [inftyLaplaceOp_neg_dual] using h
  · rw [isViscositySupersolutionOn_iff_neg, neg_neg]
    simpa only [inftyLaplaceOp_neg_dual, neg_neg] using hu.1

/-- `lindgrenAux a b` is a global viscosity solution of `-\Delta_\infty v = (64/81) b³` on `ℝ²`
(`Set.univ`) for all `a, b : ℝ`. -/
theorem isViscositySolutionOn_lindgrenAux (a b : ℝ) :
    IsViscositySolutionOn Set.univ (inftyLaplaceOp (fun _ ↦ (64 / 81 : ℝ) * b ^ 3))
      (lindgrenAux a b) := by
  rcases le_total 0 b with hb | hb
  · exact isViscositySolutionOn_lindgrenAux_nonneg a hb
  · have h := isViscositySolutionOn_inftyLaplace_neg
      (isViscositySolutionOn_lindgrenAux_nonneg (-a) (neg_nonneg.mpr hb))
    have hneg_u : -lindgrenAux (-a) (-b) = lindgrenAux a b := by
      ext y; simp [lindgrenAux_apply]; ring
    have hneg_f : -(fun _ : EuclideanSpace ℝ (Fin 2) ↦ (64 / 81 : ℝ) * (-b) ^ 3) =
        fun _ ↦ (64 / 81 : ℝ) * b ^ 3 := by
      ext y; simp; ring
    rwa [hneg_u, hneg_f] at h

/-- **Lindgren perturbation (`2509010Revision.tex:133-142`)**: if `u` is a viscosity solution of
`-\Delta_\infty u = f` on open `U ⊆ ℝⁿ`, then `w(x, y₁, y₂) = u(x) + a y₁ - b |y₂|^{4/3}` is a
viscosity solution of `-\Delta_\infty w = f(x) + (64/81) b³` on `prodDomain U Set.univ`. -/
theorem isViscositySolutionOn_lindgrenPerturbation
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U)
    (hu : IsViscositySolutionOn U (inftyLaplaceOp f) u) (a b : ℝ) :
    IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      (inftyLaplaceOp (fun z ↦ f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3))
      (disjointSum u (lindgrenAux a b)) := by
  rw [show (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) ↦
      f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3) =
      disjointSum f (fun _ ↦ (64 / 81 : ℝ) * b ^ 3) from by ext z; simp [disjointSum_apply]]
  exact isViscositySolutionOn_disjointSum_inftyLaplace hU isOpen_univ hf
    continuousOn_const hu (isViscositySolutionOn_lindgrenAux a b)

private def withLpFstCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ where
  toFun z := (WithLp.ofLp z).1; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)

private def withLpSndCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : WithLp 2 (E₁ × E₂) →L[ℝ] E₂ where
  toFun z := (WithLp.ofLp z).2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)

/-- At any point `(x₀, y₀)` with `y₀ ∈ ℝ²` where `u` is differentiable, Lindgren's perturbation
satisfies `a² ≤ ‖∇ w (x₀, y₀)‖²`, ensuring non-vanishing gradient when `a ≠ 0`
(`2509010Revision.tex:142`). -/
theorem sq_le_norm_sq_gradient_lindgrenPerturbation
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (y₀ : EuclideanSpace ℝ (Fin 2))
    (hu : DifferentiableAt ℝ u x₀) :
    a ^ 2 ≤ ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 := by
  have hv_diff : DifferentiableAt ℝ (lindgrenAux a b) y₀ := differentiableAt_lindgrenAux a b y₀
  have hw_diff : DifferentiableAt ℝ (disjointSum u (lindgrenAux a b))
      (WithLp.toLp 2 (x₀, y₀)) := by
    rw [show disjointSum u (lindgrenAux a b) =
        (u ∘ withLpFstCLM (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 2))) +
          (lindgrenAux a b ∘
            withLpSndCLM (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 2))) from by
      ext z; simp only [Pi.add_apply, Function.comp_apply, disjointSum_apply]; rfl]
    exact ((by simpa [withLpFstCLM] using hu : DifferentiableAt ℝ u
        (withLpFstCLM _ _ (WithLp.toLp 2 (x₀, y₀)))).comp _
        (withLpFstCLM _ _).differentiableAt).add
      ((by simpa [withLpSndCLM] using hv_diff : DifferentiableAt ℝ (lindgrenAux a b)
        (withLpSndCLM _ _ (WithLp.toLp 2 (x₀, y₀)))).comp _
        (withLpSndCLM _ _).differentiableAt)
  have hgrad_snd : (WithLp.ofLp (∇ (disjointSum u (lindgrenAux a b))
      (WithLp.toLp 2 (x₀, y₀)))).2 = ∇ (lindgrenAux a b) y₀ := by
    rw [snd_gradient_withLp hw_diff, show (fun y ↦ disjointSum u (lindgrenAux a b)
      (WithLp.toLp 2 (x₀, y))) = fun y ↦ lindgrenAux a b y + u x₀ from by
        ext y; simp [disjointSum_apply]; ring, gradient, fderiv_add_const, ← gradient]
  have hnorm_ge : a ^ 2 ≤ ‖∇ (lindgrenAux a b) y₀‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, gradient_lindgrenAux_fst a b y₀]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hprod_sq : ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 =
      ‖(WithLp.ofLp (∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀)))).1‖ ^ 2 +
        ‖(WithLp.ofLp (∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀)))).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hprod_sq, hgrad_snd]; exact hnorm_ge.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- If `f` is bounded below on `U`, choosing `b > 0` sufficiently large in Lindgren's perturbation
produces a uniformly strictly positive right-hand side `f(x) + (64/81) b³` on `prodDomain U univ`
while preserving the viscosity solution property and non-vanishing gradient
(`2509010Revision.tex:131-142`). -/
theorem exists_lindgrenPerturbation_pos_rhs
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U)
    (hbdd : ∃ M : ℝ, ∀ x ∈ U, M ≤ f x)
    (hu : IsViscositySolutionOn U (inftyLaplaceOp f) u) {a : ℝ} (ha : a ≠ 0) :
    ∃ b > 0, ∃ δ > 0,
      IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
        (inftyLaplaceOp (fun z ↦ f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3))
        (disjointSum u (lindgrenAux a b)) ∧
      (∀ z ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        δ ≤ f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3) ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ u x₀ →
        a ^ 2 ≤ ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ∧
        0 < ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖) := by
  obtain ⟨M, hM⟩ := hbdd
  let b : ℝ := max 1 ((81 / 64 : ℝ) * (max 0 (-M) + 1))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb_cube : b ≤ b ^ 3 := by have h1 : 1 ≤ b ^ 2 := one_le_pow₀ hb1; nlinarith
  have hshift : -M + 1 ≤ (64 / 81 : ℝ) * b ^ 3 := by
    have h2 : (81 / 64 : ℝ) * (max 0 (-M) + 1) ≤ b := le_max_right _ _
    linarith [le_max_right (0 : ℝ) (-M), hb_cube]
  refine ⟨b, lt_of_lt_of_le zero_lt_one hb1, 1, one_pos,
    isViscositySolutionOn_lindgrenPerturbation hU hf hu a b,
    fun z hz ↦ by linarith [hM (WithLp.ofLp z).1 (mem_prodDomain_iff.mp hz).1, hshift],
    fun x₀ y₀ hux ↦ ?_⟩
  have hsq := sq_le_norm_sq_gradient_lindgrenPerturbation (a := a) (b := b) y₀ hux
  refine ⟨hsq, ?_⟩
  by_contra! hle
  rw [le_antisymm hle (norm_nonneg _)] at hsq
  nlinarith [sq_pos_of_ne_zero ha]

end LindgrenPerturbation

/-! ### Section 4: Unconditional Slope and Viscosity-Gradient Bounds (`2509010Revision.tex:142`) -/

section UnconditionalGradientBounds

/-- For any function `u : ℝⁿ → ℝ` (with no continuity or differentiability assumptions),
translating `(x₀, y₀)` along the `y₁` unit vector `(0, e₀)` shifts Lindgren's perturbation by
`a * t`. -/
theorem lindgrenPerturbation_line_sub
    {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    disjointSum u (lindgrenAux a b) (WithLp.toLp 2 (x₀, y₀ + t • EuclideanSpace.single 0 1)) -
      disjointSum u (lindgrenAux a b) (WithLp.toLp 2 (x₀, y₀)) = a * t := by
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  simp only [disjointSum_apply, lindgrenAux_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    h0, h1]
  ring

private lemma norm_prod_zero_single_zero (n : ℕ) :
    ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ =
      1 := by
  have hsq :
      ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2
    ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))]

/-- **Unconditional neighborhood slope lower bound (`2509010Revision.tex:142`)**: for ANY function
`u : ℝⁿ → ℝ` (requiring no continuity or differentiability), any `a, b : ℝ`, any point `z₀`, and
any radius `r > 0`, there exists `z ∈ B(z₀, r)` with `z ≠ z₀` whose difference quotient for
`w = disjointSum u (lindgrenAux a b)` equals `|a|` (and hence is at least `|a|`). -/
theorem exists_slope_ge_lindgrenPerturbation
    {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ)
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)))
    {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball z₀ r, z ≠ z₀ ∧
      |disjointSum u (lindgrenAux a b) z - disjointSum u (lindgrenAux a b) z₀| =
        |a| * dist z z₀ ∧
      |a| ≤ |disjointSum u (lindgrenAux a b) z - disjointSum u (lindgrenAux a b) z₀| /
        dist z z₀ := by
  let x₀ : EuclideanSpace ℝ (Fin n) := (WithLp.ofLp z₀).1
  let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.ofLp z₀).2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  let z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (x₀, y₀ + t • e₀)
  have hsub_eq : z - z₀ = t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin n)), e₀) := by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [z, x₀, y₀]
  have hdist : dist z z₀ = t := by
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      norm_prod_zero_single_zero n, mul_one]
  have hz_ball : z ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, hdist]
    exact half_lt_self hr
  have hz_ne : z ≠ z₀ := fun h ↦ by
    rw [h, dist_self] at hdist
    linarith
  have hdiff_val :
      disjointSum u (lindgrenAux a b) z - disjointSum u (lindgrenAux a b) z₀ = a * t :=
    lindgrenPerturbation_line_sub u a b x₀ y₀ t
  have habs :
      |disjointSum u (lindgrenAux a b) z - disjointSum u (lindgrenAux a b) z₀| =
        |a| * dist z z₀ := by
    rw [hdiff_val, abs_mul, abs_of_pos ht, hdist]
  refine ⟨z, hz_ball, hz_ne, habs, ?_⟩
  rw [habs, mul_div_cancel_right₀ _ (by rw [hdist]; exact ht.ne')]

private lemma norm_gradient_ge_of_line_extremum_lindgrenPerturbation
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hz₀ : z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hφ : DifferentiableAt ℝ φ z₀)
    (hext :
      IsLocalMaxOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
          (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀ ∨
        IsLocalMinOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
          (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) :
    |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2 := by
  let x₀ : EuclideanSpace ℝ (Fin n) := (WithLp.ofLp z₀).1
  let y₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.ofLp z₀).2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let E₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (0, e₀)
  let γ : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ z₀ + t • E₀
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_eq : ∀ t : ℝ, γ t = WithLp.toLp 2 (x₀, y₀ + t • e₀) := fun t ↦ by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [γ, E₀, x₀, y₀]
  have hγ_mem : ∀ t : ℝ, γ t ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun t ↦ by
      rw [hγ_eq t, mem_prodDomain_iff, WithLp.ofLp_toLp]
      exact ⟨(mem_prodDomain_iff.mp hz₀).1, Set.mem_univ _⟩
  have hγ_deriv : HasDerivAt γ E₀ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const E₀).const_add z₀
    exact h1.congr_deriv (one_smul ℝ E₀)
  have hγ_tend :
      Tendsto γ (𝓝 0) (𝓝[prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))] (γ 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hγ_mem⟩
    exact hγ_deriv.continuousAt.tendsto
  let g : ℝ → ℝ := fun t ↦ disjointSum u (lindgrenAux a b) (γ t) - φ (γ t)
  have hg_deriv : HasDerivAt g (a - fderiv ℝ φ z₀ E₀) 0 := by
    have hg_eq : g = fun t : ℝ ↦
        (disjointSum u (lindgrenAux a b) z₀ + a * t) - φ (γ t) := by
      ext t
      have hsub := lindgrenPerturbation_line_sub u a b x₀ y₀ t
      rw [← hγ_eq t] at hsub
      have hz₀_eq : WithLp.toLp 2 (x₀, y₀) = z₀ := rfl
      rw [hz₀_eq] at hsub
      dsimp only [g]
      linarith
    rw [hg_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ disjointSum u (lindgrenAux a b) z₀ + a * t) a 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add
        (disjointSum u (lindgrenAux a b) z₀)).congr_deriv (by ring)
    have hφγ : HasDerivAt (fun t : ℝ ↦ φ (γ t)) (fderiv ℝ φ z₀ E₀) 0 := by
      have hφ0 : HasFDerivAt φ (fderiv ℝ φ z₀) (γ 0) := by
        rw [hγ0]
        exact hφ.hasFDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
        (hφ0.comp 0 hγ_deriv.hasFDerivAt).hasDerivAt
    exact hlin.sub hφγ
  have hg_zero : deriv g 0 = 0 := by
    rcases hext with hmax | hmin
    · rw [← hγ0] at hmax
      have hmax' : IsLocalMax g 0 := hmax.comp_of_tendsto hγ_tend
      exact hmax'.deriv_eq_zero
    · rw [← hγ0] at hmin
      have hmin' : IsLocalMin g 0 := hmin.comp_of_tendsto hγ_tend
      exact hmin'.deriv_eq_zero
  have hfderiv_eq : fderiv ℝ φ z₀ E₀ = a := by
    have h1 := hg_deriv.deriv
    rw [hg_zero] at h1
    linarith
  have hinner_eq : ⟪∇ φ z₀, E₀⟫_ℝ = a := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), ← gradient] at hfderiv_eq
    exact hfderiv_eq
  have hnorm_E₀ : ‖E₀‖ = 1 := norm_prod_zero_single_zero n
  have habs_le : |a| ≤ ‖∇ φ z₀‖ := by
    calc |a| = |⟪∇ φ z₀, E₀⟫_ℝ| := by rw [hinner_eq]
      _ ≤ ‖∇ φ z₀‖ * ‖E₀‖ := abs_real_inner_le_norm (∇ φ z₀) E₀
      _ = ‖∇ φ z₀‖ := by rw [hnorm_E₀, mul_one]
  refine ⟨habs_le, ?_⟩
  calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    _ ≤ ‖∇ φ z₀‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg a) habs_le 2

/-- **Unconditional viscosity-test gradient lower bound from above (`2509010Revision.tex:142`)**:
for ANY `u : ℝⁿ → ℝ` (requiring no continuity or differentiability), if `φ` is differentiable at
`z₀ ∈ prodDomain U univ` and `disjointSum u (lindgrenAux a b) - φ` attains a local maximum on
`prodDomain U univ` at `z₀`, then `|a| ≤ ‖∇ φ z₀‖` and `a² ≤ ‖∇ φ z₀‖²`. -/
theorem norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hz₀ : z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hφ : DifferentiableAt ℝ φ z₀)
    (hmax : IsLocalMaxOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
      (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) :
    |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2 :=
  norm_gradient_ge_of_line_extremum_lindgrenPerturbation hz₀ hφ (Or.inl hmax)

/-- **Unconditional viscosity-test gradient lower bound from below (`2509010Revision.tex:142`)**:
for ANY `u : ℝⁿ → ℝ` (requiring no continuity or differentiability), if `φ` is differentiable at
`z₀ ∈ prodDomain U univ` and `disjointSum u (lindgrenAux a b) - φ` attains a local minimum on
`prodDomain U univ` at `z₀`, then `|a| ≤ ‖∇ φ z₀‖` and `a² ≤ ‖∇ φ z₀‖²`. -/
theorem norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hz₀ : z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hφ : DifferentiableAt ℝ φ z₀)
    (hmin : IsLocalMinOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
      (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) :
    |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2 :=
  norm_gradient_ge_of_line_extremum_lindgrenPerturbation hz₀ hφ (Or.inr hmin)

/-- `C²` viscosity-subsolution test corollary of
`norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation` on open `U`. -/
theorem norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation_contDiffOn
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hz₀ : z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hφ : ContDiffOn ℝ 2 φ (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsLocalMaxOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
      (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) :
    |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2 :=
  norm_gradient_ge_of_isLocalMaxOn_lindgrenPerturbation hz₀
    ((hφ.contDiffAt ((isOpen_prodDomain hU isOpen_univ).mem_nhds hz₀)).differentiableAt (by simp))
    hmax

/-- `C²` viscosity-supersolution test corollary of
`norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation` on open `U`. -/
theorem norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation_contDiffOn
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    {z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2))}
    {φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hz₀ : z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hφ : ContDiffOn ℝ 2 φ (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmin : IsLocalMinOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
      (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) :
    |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2 :=
  norm_gradient_ge_of_isLocalMinOn_lindgrenPerturbation hz₀
    ((hφ.contDiffAt ((isOpen_prodDomain hU isOpen_univ).mem_nhds hz₀)).differentiableAt (by simp))
    hmin

end UnconditionalGradientBounds

/-! ### Section 5: Joint Non-Vacuity Witness for the Lindgren Perturbation -/

section Witness

/-- Joint non-vacuity witness for the Lindgren perturbation (`2509010Revision.tex:131-142`): on
the bounded connected open ball `U = B(0, 1) ⊆ ℝ¹`, `u(x) = x₀³` has a vanishing gradient at `0 ∈ U`
and solves `-\Delta_\infty u = f` for the bounded sign-changing RHS `f(x) = -54 x₀⁵`
(`f(-1/2) > 0` and `f(1/2) < 0`). For every `a ≠ 0`, `exists_lindgrenPerturbation_pos_rhs` produces
`b > 0` and `δ > 0` yielding a viscosity solution on `prodDomain U univ` with RHS `≥ δ`, non-zero
classical gradient everywhere, exact neighborhood slope `|a|`, and unconditional viscosity-test
gradient lower bounds `|a| ≤ ‖∇ φ z₀‖`. -/
theorem lindgrenPerturbation_witness :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 3
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -54 * (x 0) ^ 5
    IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧ ∇ u 0 = 0 ∧
      WithLp.toLp 2 ![-1 / 2] ∈ U ∧ 0 < f (WithLp.toLp 2 ![-1 / 2]) ∧
      WithLp.toLp 2 ![1 / 2] ∈ U ∧ f (WithLp.toLp 2 ![1 / 2]) < 0 ∧
      ContinuousOn f U ∧ Bornology.IsBounded (f '' U) ∧
      IsViscositySolutionOn U (inftyLaplaceOp f) u ∧
      ∀ {a : ℝ}, a ≠ 0 →
        ∃ b > 0, ∃ δ > 0,
          IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
            (inftyLaplaceOp (fun z ↦ f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3))
            (disjointSum u (lindgrenAux a b)) ∧
          (∀ z ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
            δ ≤ f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * b ^ 3) ∧
          (∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (y₀ : EuclideanSpace ℝ (Fin 2)),
            a ^ 2 ≤ ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖ ^ 2 ∧
            0 < ‖∇ (disjointSum u (lindgrenAux a b)) (WithLp.toLp 2 (x₀, y₀))‖) ∧
          (∀ (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
            {r : ℝ}, 0 < r →
            ∃ z ∈ Metric.ball z₀ r, z ≠ z₀ ∧
              |disjointSum u (lindgrenAux a b) z - disjointSum u (lindgrenAux a b) z₀| =
                |a| * dist z z₀ ∧
              |a| ≤ |disjointSum u (lindgrenAux a b) z -
                disjointSum u (lindgrenAux a b) z₀| / dist z z₀) ∧
          (∀ (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
            (φ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → ℝ),
            z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
            DifferentiableAt ℝ φ z₀ →
            (IsLocalMaxOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
                (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀ ∨
              IsLocalMinOn (fun z ↦ disjointSum u (lindgrenAux a b) z - φ z)
                (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) z₀) →
            |a| ≤ ‖∇ φ z₀‖ ∧ a ^ 2 ≤ ‖∇ φ z₀‖ ^ 2) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 3
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -54 * (x 0) ^ 5
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := Metric.mem_ball_self zero_lt_one
  have hU_conn : IsConnected U :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isConnected ⟨0, h0_mem⟩
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  have hu_cd : ContDiff ℝ 2 u := ((coordProjCLM (ι := Fin 1) 0).contDiff (n := 2)).pow 3
  have hgrad0 : ∇ u 0 = 0 := by
    have hd := gradient_coord_comp (f := fun t : ℝ ↦ t ^ 3) (f' := 3 * (0 : ℝ) ^ 2)
      (i := (0 : Fin 1)) (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (by simpa using hasDerivAt_pow 3 ((0 : EuclideanSpace ℝ (Fin 1)) 0))
    simpa [u] using hd
  have hxm_mem : WithLp.toLp 2 ![(-1 / 2 : ℝ)] ∈ U := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))]
  have hxp_mem : WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈ U := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))]
  have hfm_pos : 0 < f (WithLp.toLp 2 ![(-1 / 2 : ℝ)]) := by
    simp only [f, Matrix.cons_val_zero]
    norm_num
  have hfp_neg : f (WithLp.toLp 2 ![(1 / 2 : ℝ)]) < 0 := by
    simp only [f, Matrix.cons_val_zero]
    norm_num
  have hf_cont : ContinuousOn f U :=
    (continuous_const.mul ((coordProjCLM (ι := Fin 1) 0).continuous.pow 5)).continuousOn
  have hf_bdd_pt : ∀ x ∈ U, |f x| ≤ 54 := fun x hx ↦ by
    have hx_norm : ‖x‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have hx0 : |x 0| ≤ 1 := by
      have hle : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      exact hle.trans hx_norm.le
    calc |f x| = 54 * |x 0| ^ 5 := by
          simp only [f, abs_mul, abs_neg, abs_pow]; norm_num
      _ ≤ 54 * 1 ^ 5 := by
          gcongr
      _ = 54 := by norm_num
  have hf_bdd : Bornology.IsBounded (f '' U) := by
    have hcb : Bornology.IsBounded (Metric.closedBall (0 : ℝ) 54) := Metric.isBounded_closedBall
    refine hcb.subset ?_
    rintro y ⟨x, hx, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hf_bdd_pt x hx
  have hbdd_below : ∃ M : ℝ, ∀ x ∈ U, M ≤ f x :=
    ⟨-54, fun x hx ↦ by linarith [(abs_le.mp (hf_bdd_pt x hx)).1]⟩
  have hu_sol : IsViscositySolutionOn U (inftyLaplaceOp f) u := by
    refine isViscositySolutionOn_inftyLaplace_of_eq hU_open hu_cd.contDiffOn fun x _ ↦ ?_
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := fun t ↦ by
      simpa using hasDerivAt_pow 3 t
    have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x 0) (x 0) := by
      have h := (hasDerivAt_pow 2 (x 0)).const_mul 3
      convert h using 1; ring
    have hinf := infinityLaplacian_fin1_coord hd1 hd2
    change TauCeti.PDE.infinityLaplacian u x = -f x
    rw [hinf]
    simp only [f]
    ring
  refine ⟨hU_open, hU_conn, hU_bdd, h0_mem, hgrad0, hxm_mem, hfm_pos, hxp_mem, hfp_neg,
    hf_cont, hf_bdd, hu_sol, fun {a} ha ↦ ?_⟩
  obtain ⟨b, hb_pos, δ, hδ_pos, hw_sol, hrhs_ge, hgrad_ge⟩ :=
    exists_lindgrenPerturbation_pos_rhs hU_open hf_cont hbdd_below hu_sol ha
  refine ⟨b, hb_pos, δ, hδ_pos, hw_sol, hrhs_ge,
    fun x₀ y₀ ↦ hgrad_ge x₀ y₀ ((hu_cd.differentiable (by simp)) x₀),
    fun z₀ {r} hr ↦ exists_slope_ge_lindgrenPerturbation u a b z₀ hr,
    fun z₀ φ hz₀ hφ hext ↦
      norm_gradient_ge_of_line_extremum_lindgrenPerturbation hz₀ hφ hext⟩

end Witness

end Papers.arxiv_2508_17106

end
