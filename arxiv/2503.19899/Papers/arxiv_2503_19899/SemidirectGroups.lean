module
/- Source paper attribution (adapted work):
   Title: Observability on the classes of non-nilpotent solvable three-dimensional Lie groups
   Creators: Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   Source: arXiv:2503.19899v1 (2025-03-25), https://arxiv.org/abs/2503.19899
   Copyright: Copyright © 2025 Victor Ayala, Thiago Matheus Cavalheiro, Alexandre José Santana
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_19899.SemidirectAlgebras

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Simply Connected 3D Semidirect Lie Groups, Linear Drift Flows, and Fixed Points

This module formalizes the simply connected semidirect-product Lie groups
$R_2, R_3, R_{3,\lambda}, R'_{3,\lambda}, E$ realized as $\mathbb{R} \ltimes_\rho \mathbb{R}^2$
($\rho_t = e^{t\theta}$), together with the exponential cocycle $\Lambda_t^\theta$, the integral
operator $F_s$, linear drift vector fields, their smooth flows, the automorphism criterion, and
fixed-point characterizations from Sections 3 and 3.1 of Ayala, Cavalheiro, and Santana
(`arXiv:2503.19899v1`).

## Main declarations

* `SemidirectLieGroup3D`, `R₂Group`, `R₃Group`, `R₃LambdaGroup`, `R₃LambdaPrimeGroup`, `EGroup`,
  `AffPlus2R`: simply connected smooth Lie groups and explicit coordinate multiplication formulas.
* `cocycleMatrix`, `propIntegralMatrix`, `semidirectDrift`, `semidirectFlowMap`,
  `semidirectFlowMap_mul_iff_commute`, `forall_semidirectFlowMap_eq_self_iff`: the cocycle
  $\Lambda_t^\theta$, integral operator $F_s$, linear drift vector fields, smooth flows,
  automorphism criterion, and fixed-point equations (both nonsingular and singular $\mathcal{D}^*$
  regimes on $R_2$).

## Source correspondence

* `arXiv:2503.19899v1`, Section 3 (lines 320, 397–401, 929–933, 999–1003) and Section 3.1
  (lines 324–389), including Eq. (4) and Eq. (6).

## Formalization Notes

* In `arXiv:2503.19899v1`, Section 3.1.1 (lines 384–388), for singular $\mathcal{D}^*$ ($ad = bc$)
  with $a \ne 0$, solving the first row $ax + by + t\xi_1 = 0$ gives $x = (-t\xi_1 - by)/a$, which
  satisfies the second row $cx + dy + (e^t - 1)\xi_2 = 0$ if and only if the compatibility
  condition $a(e^t - 1)\xi_2 = c t \xi_1$ holds; without that relation (for example
  $\mathcal{D}^* = \mathrm{diag}(1, 0)$, $\xi = (0, 1)$, $t = 1$), no fixed point exists at height
  $t$. Both the exact compatibility characterization (`r2Group_fixedPoint_singular_iff`) and a
  concrete witness on $R_2$ (`r2Group_not_fixedPoint_singular_counterexample`) are proved below.
-/

public section

namespace Papers.arxiv_2503_19899

open Bundle LieGroup Manifold MeasureTheory
open scoped ContDiff Manifold Matrix

noncomputable section

/-! ### 1. Simply Connected 3D Semidirect Lie Groups and 2D Affine Group -/

/-- The simply connected three-dimensional semidirect-product Lie group
$\mathbb{R} \ltimes_\rho \mathbb{R}^2$ ($\rho_t = e^{t\theta}$) on `ℝ × (Fin 2 → ℝ)`. -/
@[expose] def SemidirectLieGroup3D (_θ : Matrix (Fin 2) (Fin 2) ℝ) : Type := ℝ × (Fin 2 → ℝ)

namespace SemidirectLieGroup3D

variable {θ : Matrix (Fin 2) (Fin 2) ℝ}

/-- Global coordinate equivalence `SemidirectLieGroup3D θ ≃ ℝ × (Fin 2 → ℝ)`. -/
@[expose] def toProd (θ : Matrix (Fin 2) (Fin 2) ℝ) : SemidirectLieGroup3D θ ≃ ℝ × (Fin 2 → ℝ) :=
  Equiv.refl _
/-- Construct a point of `SemidirectLieGroup3D θ` from height `t : ℝ` and `v : Fin 2 → ℝ`. -/
@[expose] def mk (t : ℝ) (v : Fin 2 → ℝ) : SemidirectLieGroup3D θ := (toProd θ).symm (t, v)
/-- Construct a point of `SemidirectLieGroup3D θ` from scalar coordinates `(t, x, y)`. -/
@[expose] def mkCoord (t x y : ℝ) : SemidirectLieGroup3D θ := mk t ![x, y]
/-- Real-line coordinate `t` of a point of `SemidirectLieGroup3D θ`. -/
@[expose] def t (p : SemidirectLieGroup3D θ) : ℝ := (toProd θ p).1
/-- Planar vector component `v : Fin 2 → ℝ` of a point of `SemidirectLieGroup3D θ`. -/
@[expose] def v (p : SemidirectLieGroup3D θ) : Fin 2 → ℝ := (toProd θ p).2
/-- First planar coordinate `x = v 0` of a point of `SemidirectLieGroup3D θ`. -/
@[expose] def x (p : SemidirectLieGroup3D θ) : ℝ := p.v 0
/-- Second planar coordinate `y = v 1` of a point of `SemidirectLieGroup3D θ`. -/
@[expose] def y (p : SemidirectLieGroup3D θ) : ℝ := p.v 1

theorem mk_def (t : ℝ) (v : Fin 2 → ℝ) : mk (θ := θ) t v = (toProd θ).symm (t, v) := by rfl
theorem mkCoord_def (t x y : ℝ) : mkCoord (θ := θ) t x y = mk t ![x, y] := by rfl
theorem t_def (p : SemidirectLieGroup3D θ) : p.t = (toProd θ p).1 := by rfl
theorem v_def (p : SemidirectLieGroup3D θ) : p.v = (toProd θ p).2 := by rfl
theorem x_def (p : SemidirectLieGroup3D θ) : p.x = p.v 0 := by rfl
theorem y_def (p : SemidirectLieGroup3D θ) : p.y = p.v 1 := by rfl

@[simp] theorem t_mk (a : ℝ) (u : Fin 2 → ℝ) : (mk (θ := θ) a u).t = a := by rfl
@[simp] theorem v_mk (a : ℝ) (u : Fin 2 → ℝ) : (mk (θ := θ) a u).v = u := by rfl
@[simp] theorem x_mk (a : ℝ) (u : Fin 2 → ℝ) : (mk (θ := θ) a u).x = u 0 := by rfl
@[simp] theorem y_mk (a : ℝ) (u : Fin 2 → ℝ) : (mk (θ := θ) a u).y = u 1 := by rfl
@[simp] theorem toProd_mk (a : ℝ) (u : Fin 2 → ℝ) : toProd θ (mk (θ := θ) a u) = (a, u) := by rfl
@[simp] theorem t_mkCoord (a b c : ℝ) : (mkCoord (θ := θ) a b c).t = a := by rfl
@[simp] theorem v_mkCoord (a b c : ℝ) : (mkCoord (θ := θ) a b c).v = ![b, c] := by rfl
@[simp] theorem x_mkCoord (a b c : ℝ) : (mkCoord (θ := θ) a b c).x = b := by rfl
@[simp] theorem y_mkCoord (a b c : ℝ) : (mkCoord (θ := θ) a b c).y = c := by rfl
@[simp] theorem v_apply_zero (p : SemidirectLieGroup3D θ) : p.v 0 = p.x := by rfl
@[simp] theorem v_apply_one (p : SemidirectLieGroup3D θ) : p.v 1 = p.y := by rfl

@[ext] theorem ext {p q : SemidirectLieGroup3D θ} (ht : p.t = q.t) (hv : p.v = q.v) : p = q :=
  (toProd θ).injective (Prod.ext ht hv)

/-- Coordinate extensionality on `SemidirectLieGroup3D θ` in terms of `(t, x, y)`. -/
theorem ext_coord {p q : SemidirectLieGroup3D θ}
    (ht : p.t = q.t) (hx : p.x = q.x) (hy : p.y = q.y) : p = q :=
  ext ht (funext fun i ↦ by fin_cases i; (· exact hx); exact hy)

@[simp] theorem mk_t_v (p : SemidirectLieGroup3D θ) : mk p.t p.v = p := by rfl
@[simp] theorem mkCoord_t_x_y (p : SemidirectLieGroup3D θ) : mkCoord p.t p.x p.y = p :=
  ext_coord rfl rfl rfl

instance : TopologicalSpace (SemidirectLieGroup3D θ) :=
  inferInstanceAs (TopologicalSpace (ℝ × (Fin 2 → ℝ)))
instance : T2Space (SemidirectLieGroup3D θ) := inferInstanceAs (T2Space (ℝ × (Fin 2 → ℝ)))
instance : ContractibleSpace (SemidirectLieGroup3D θ) :=
  inferInstanceAs (ContractibleSpace (ℝ × (Fin 2 → ℝ)))
instance : SimplyConnectedSpace (SemidirectLieGroup3D θ) :=
  SimplyConnectedSpace.ofContractible (SemidirectLieGroup3D θ)
instance : ChartedSpace (ℝ × (Fin 2 → ℝ)) (SemidirectLieGroup3D θ) :=
  inferInstanceAs (ChartedSpace (ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)))
instance : IsManifold 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞ (SemidirectLieGroup3D θ) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞ (ℝ × (Fin 2 → ℝ)))

/-- Global coordinate diffeomorphism `SemidirectLieGroup3D θ ≃ₘ (ℝ × (Fin 2 → ℝ))`. -/
def toProdDiffeomorph (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    SemidirectLieGroup3D θ ≃ₘ⟮𝓘(ℝ, ℝ × (Fin 2 → ℝ)), 𝓘(ℝ, ℝ × (Fin 2 → ℝ))⟯
      (ℝ × (Fin 2 → ℝ)) where
  toEquiv := toProd θ
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ⇑(toProdDiffeomorph θ) = toProd θ := by rfl
@[simp] theorem coe_toProdDiffeomorph_symm (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ⇑(toProdDiffeomorph θ).symm = (toProd θ).symm := by rfl

instance : Mul (SemidirectLieGroup3D θ) :=
  ⟨fun p q ↦ mk (p.t + q.t) (p.v + NormedSpace.exp (p.t • θ) *ᵥ q.v)⟩
instance : One (SemidirectLieGroup3D θ) := ⟨mk 0 0⟩
instance : Inv (SemidirectLieGroup3D θ) :=
  ⟨fun p ↦ mk (-p.t) (-(NormedSpace.exp ((-p.t) • θ) *ᵥ p.v))⟩

@[simp] theorem t_mul (p q : SemidirectLieGroup3D θ) : (p * q).t = p.t + q.t := by rfl
@[simp] theorem v_mul (p q : SemidirectLieGroup3D θ) :
    (p * q).v = p.v + NormedSpace.exp (p.t • θ) *ᵥ q.v := by rfl
@[simp] theorem t_one : (1 : SemidirectLieGroup3D θ).t = 0 := by rfl
@[simp] theorem v_one : (1 : SemidirectLieGroup3D θ).v = 0 := by rfl
@[simp] theorem x_one : (1 : SemidirectLieGroup3D θ).x = 0 := by rfl
@[simp] theorem y_one : (1 : SemidirectLieGroup3D θ).y = 0 := by rfl
@[simp] theorem t_inv (p : SemidirectLieGroup3D θ) : p⁻¹.t = -p.t := by rfl
@[simp] theorem v_inv (p : SemidirectLieGroup3D θ) :
    p⁻¹.v = -(NormedSpace.exp ((-p.t) • θ) *ᵥ p.v) := by rfl

/-- `SemidirectLieGroup3D θ` is a group under the semidirect-product multiplication. -/
instance instGroup : Group (SemidirectLieGroup3D θ) where
  mul_assoc p q r := by
    ext i; (· simp [add_assoc])
    simp only [v_mul, t_mul, Matrix.mulVec_add, exp_add_smul_matrix, Matrix.mulVec_mulVec,
      Pi.add_apply]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext; (· simp); rw [v_mul, t_inv, v_inv, v_one]; simp

private theorem contDiff_exp_mulVec (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ ∞ (fun tw : ℝ × (Fin 2 → ℝ) ↦ NormedSpace.exp (tw.1 • θ) *ᵥ tw.2) := by
  rw [contDiff_pi]; intro i
  rw [show (fun tw : ℝ × (Fin 2 → ℝ) ↦ (NormedSpace.exp (tw.1 • θ) *ᵥ tw.2) i) =
      fun tw ↦ ∑ j : Fin 2, NormedSpace.exp (tw.1 • θ) i j * tw.2 j from
    funext fun tw ↦ by simp [Matrix.mulVec, dotProduct]]
  exact ContDiff.sum fun j _ ↦
    ((contDiff_exp_smul_matrix_elem θ i j).comp contDiff_fst).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff).comp contDiff_snd)

/-- `SemidirectLieGroup3D θ` is a smooth Lie group modelled on `ℝ × (Fin 2 → ℝ)`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞ (SemidirectLieGroup3D θ) where
  contMDiff_mul := by
    change ContMDiff
      (ModelWithCorners.prod 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) 𝓘(ℝ, ℝ × (Fin 2 → ℝ)))
      𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞
      (fun pq : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) ↦
        (pq.1.1 + pq.2.1, pq.1.2 + NormedSpace.exp (pq.1.1 • θ) *ᵥ pq.2.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_snd.comp contDiff_fst).add
        ((contDiff_exp_mulVec θ).comp
          ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))))).contMDiff
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞
      (fun p : ℝ × (Fin 2 → ℝ) ↦ (-p.1, -(NormedSpace.exp ((-p.1) • θ) *ᵥ p.2)))
    exact (contDiff_fst.neg.prodMk
      (((contDiff_exp_mulVec θ).comp (contDiff_fst.neg.prodMk contDiff_snd)).neg)).contMDiff

end SemidirectLieGroup3D

/-- The simply connected 3D affine Lie group $R_2$. -/
abbrev R₂Group : Type := SemidirectLieGroup3D thetaR2
/-- The simply connected 3D solvable Lie group $R_3$. -/
abbrev R₃Group : Type := SemidirectLieGroup3D thetaR3
/-- The simply connected 3D solvable Lie group $R_{3,\lambda}$. -/
abbrev R₃LambdaGroup (lam : ℝ) : Type := SemidirectLieGroup3D (thetaR3Lambda lam)
/-- The simply connected 3D solvable Lie group $R'_{3,\lambda}$. -/
abbrev R₃LambdaPrimeGroup (lam : ℝ) : Type := SemidirectLieGroup3D (thetaR3LambdaPrime lam)
/-- The simply connected universal cover $E = \widetilde{\mathrm{SE}}(2)$. -/
abbrev EGroup : Type := SemidirectLieGroup3D thetaE

/-- Explicit coordinate multiplication law on `R₂Group`:
`(t, x, y) * (s, z, w) = (t + s, x + z, y + e^t w)`. -/
theorem r2Group_mkCoord_mul (t x y s z w : ℝ) :
    (SemidirectLieGroup3D.mkCoord (θ := thetaR2) t x y) *
      (SemidirectLieGroup3D.mkCoord s z w) =
      SemidirectLieGroup3D.mkCoord (t + s) (x + z) (y + Real.exp t * w) := by
  refine SemidirectLieGroup3D.ext_coord rfl ?_ ?_
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR2) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 0 = x + z
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR2) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 1 = y + Real.exp t * w
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit coordinate multiplication law on `R₃Group`:
`(t, x, y) * (s, z, w) = (t + s, x + e^t (z + t w), y + e^t w)`. -/
theorem r3Group_mkCoord_mul (t x y s z w : ℝ) :
    (SemidirectLieGroup3D.mkCoord (θ := thetaR3) t x y) *
      (SemidirectLieGroup3D.mkCoord s z w) =
      SemidirectLieGroup3D.mkCoord (t + s)
        (x + Real.exp t * (z + t * w)) (y + Real.exp t * w) := by
  refine SemidirectLieGroup3D.ext_coord rfl ?_ ?_
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 0 = x + Real.exp t * (z + t * w)
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3]
    simp only [SemidirectLieGroup3D.v_mkCoord, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one]; ring
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 1 = y + Real.exp t * w
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3]
    simp only [SemidirectLieGroup3D.v_mkCoord, Pi.add_apply, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero]; ring

/-- Explicit coordinate multiplication law on `R₃LambdaGroup lam`:
`(t, x, y) * (s, z, w) = (t + s, x + e^t z, y + e^{\lambda t} w)`. -/
theorem r3LambdaGroup_mkCoord_mul (lam t x y s z w : ℝ) :
    (SemidirectLieGroup3D.mkCoord (θ := thetaR3Lambda lam) t x y) *
      (SemidirectLieGroup3D.mkCoord s z w) =
      SemidirectLieGroup3D.mkCoord (t + s)
        (x + Real.exp t * z) (y + Real.exp (lam * t) * w) := by
  refine SemidirectLieGroup3D.ext_coord rfl ?_ ?_
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3Lambda lam) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 0 = x + Real.exp t * z
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3Lambda]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3Lambda lam) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 1 = y + Real.exp (lam * t) * w
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3Lambda,
      mul_comm t lam]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit coordinate multiplication law on `R₃LambdaPrimeGroup lam`. -/
theorem r3LambdaPrimeGroup_mkCoord_mul (lam t x y s z w : ℝ) :
    (SemidirectLieGroup3D.mkCoord (θ := thetaR3LambdaPrime lam) t x y) *
      (SemidirectLieGroup3D.mkCoord s z w) =
      SemidirectLieGroup3D.mkCoord (t + s)
        (x + Real.exp (lam * t) * (z * Real.cos t - w * Real.sin t))
        (y + Real.exp (lam * t) * (z * Real.sin t + w * Real.cos t)) := by
  refine SemidirectLieGroup3D.ext_coord rfl ?_ ?_
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3LambdaPrime lam) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 0 =
        x + Real.exp (lam * t) * (z * Real.cos t - w * Real.sin t)
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3LambdaPrime,
      mul_comm t lam]
    simp only [SemidirectLieGroup3D.v_mkCoord, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_zero_zero,
      rotScaleMat2_zero_one, Matrix.cons_val_one, smul_eq_mul]; ring
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaR3LambdaPrime lam) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 1 =
        y + Real.exp (lam * t) * (z * Real.sin t + w * Real.cos t)
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaR3LambdaPrime,
      mul_comm t lam]
    simp only [SemidirectLieGroup3D.v_mkCoord, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_one_zero,
      rotScaleMat2_one_one, Matrix.cons_val_zero, smul_eq_mul]; ring

/-- Explicit coordinate multiplication law on `EGroup`:
`(t, x, y) * (s, z, w) = (t + s, x + z \cos t - w \sin t, y + z \sin t + w \cos t)`. -/
theorem eGroup_mkCoord_mul (t x y s z w : ℝ) :
    (SemidirectLieGroup3D.mkCoord (θ := thetaE) t x y) *
      (SemidirectLieGroup3D.mkCoord s z w) =
      SemidirectLieGroup3D.mkCoord (t + s)
        (x + (z * Real.cos t - w * Real.sin t))
        (y + (z * Real.sin t + w * Real.cos t)) := by
  refine SemidirectLieGroup3D.ext_coord rfl ?_ ?_
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaE) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 0 = x + (z * Real.cos t - w * Real.sin t)
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaE]
    simp only [SemidirectLieGroup3D.v_mkCoord, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_zero_zero,
      rotScaleMat2_zero_one, Matrix.cons_val_one]; ring
  · change (SemidirectLieGroup3D.mkCoord (θ := thetaE) t x y *
      SemidirectLieGroup3D.mkCoord s z w).v 1 = y + (z * Real.sin t + w * Real.cos t)
    rw [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mkCoord, exp_smul_thetaE]
    simp only [SemidirectLieGroup3D.v_mkCoord, Pi.add_apply, Matrix.cons_val_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_one_zero,
      rotScaleMat2_one_one, Matrix.cons_val_zero]; ring

/-- The simply connected two-dimensional affine Lie group $\mathrm{Aff}_2(\mathbb{R})$ on
`ℝ × ℝ`, with multiplication `(t, x) * (s, y) = (t + s, x + e^t y)`. -/
@[expose] def AffPlus2R : Type := ℝ × ℝ

namespace AffPlus2R

/-- Global coordinate equivalence `AffPlus2R ≃ ℝ × ℝ`. -/
@[expose] def toProd : AffPlus2R ≃ ℝ × ℝ := Equiv.refl _
/-- Construct a point of `AffPlus2R` from coordinates `(t, x)`. -/
@[expose] def mk (t x : ℝ) : AffPlus2R := toProd.symm (t, x)
/-- First coordinate `t` of `AffPlus2R`. -/
@[expose] def t (p : AffPlus2R) : ℝ := (toProd p).1
/-- Second coordinate `x` of `AffPlus2R`. -/
@[expose] def x (p : AffPlus2R) : ℝ := (toProd p).2

theorem mk_def (t x : ℝ) : mk t x = toProd.symm (t, x) := by rfl
@[simp] theorem t_mk (a b : ℝ) : (mk a b).t = a := by rfl
@[simp] theorem x_mk (a b : ℝ) : (mk a b).x = b := by rfl
@[simp] theorem toProd_mk (a b : ℝ) : toProd (mk a b) = (a, b) := by rfl

@[ext] theorem ext {p q : AffPlus2R} (ht : p.t = q.t) (hx : p.x = q.x) : p = q :=
  toProd.injective (Prod.ext ht hx)

@[simp] theorem mk_t_x (p : AffPlus2R) : mk p.t p.x = p := by rfl

instance : TopologicalSpace AffPlus2R := inferInstanceAs (TopologicalSpace (ℝ × ℝ))
instance : T2Space AffPlus2R := inferInstanceAs (T2Space (ℝ × ℝ))
instance : ContractibleSpace AffPlus2R := inferInstanceAs (ContractibleSpace (ℝ × ℝ))
instance : SimplyConnectedSpace AffPlus2R := SimplyConnectedSpace.ofContractible AffPlus2R
instance : ChartedSpace (ℝ × ℝ) AffPlus2R := inferInstanceAs (ChartedSpace (ℝ × ℝ) (ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ AffPlus2R :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ))

instance : Mul AffPlus2R := ⟨fun p q ↦ mk (p.t + q.t) (p.x + Real.exp p.t * q.x)⟩
instance : One AffPlus2R := ⟨mk 0 0⟩
instance : Inv AffPlus2R := ⟨fun p ↦ mk (-p.t) (-(Real.exp (-p.t) * p.x))⟩

@[simp] theorem t_mul (p q : AffPlus2R) : (p * q).t = p.t + q.t := by rfl
@[simp] theorem x_mul (p q : AffPlus2R) : (p * q).x = p.x + Real.exp p.t * q.x := by rfl
@[simp] theorem t_one : (1 : AffPlus2R).t = 0 := by rfl
@[simp] theorem x_one : (1 : AffPlus2R).x = 0 := by rfl
@[simp] theorem t_inv (p : AffPlus2R) : p⁻¹.t = -p.t := by rfl
@[simp] theorem x_inv (p : AffPlus2R) : p⁻¹.x = -(Real.exp (-p.t) * p.x) := by rfl

/-- `AffPlus2R` is a group under `(t, x) * (s, y) = (t + s, x + Real.exp t * y)`. -/
instance instGroup : Group AffPlus2R where
  mul_assoc p q r := by ext; (· simp [add_assoc]); simp [Real.exp_add]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext; (· simp); rw [x_mul, t_inv, x_inv, x_one]; exact neg_add_cancel (Real.exp (-p.t) * p.x)

/-- `AffPlus2R` is a smooth Lie group modelled on `ℝ × ℝ`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ AffPlus2R where
  contMDiff_mul := by
    change ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pq.1.1 + pq.2.1, pq.1.2 + Real.exp pq.1.1 * pq.2.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_snd.comp contDiff_fst).add
        ((contDiff_fst.comp contDiff_fst).exp.mul (contDiff_snd.comp contDiff_snd)))).contMDiff
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ ↦ (-p.1, -(Real.exp (-p.1) * p.2)))
    exact (contDiff_fst.neg.prodMk (contDiff_fst.neg.exp.mul contDiff_snd).neg).contMDiff

end AffPlus2R

/-! ### 5. Cocycle $\Lambda_t^\theta$, Operator $F_s$, Linear Drift, Flow, and Fixed Points -/

/-- The exponential cocycle matrix $\Lambda_t^\theta = \int_0^t e^{\tau \theta}\,d\tau$, defined
entrywise on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def cocycleMatrix (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..t, NormedSpace.exp (τ • θ) i j

theorem cocycleMatrix_def (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    cocycleMatrix θ t =
      Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..t, NormedSpace.exp (τ • θ) i j := by rfl

@[simp] theorem cocycleMatrix_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    cocycleMatrix θ t i j = ∫ τ in (0 : ℝ)..t, NormedSpace.exp (τ • θ) i j := by rfl

/-- The propagator integral matrix $F_s(\mathcal{D}^*) = \sum_{j \ge 1} \frac{s^j}{j!}
(\mathcal{D}^*)^{j-1} = \Lambda_s^{\mathcal{D}^*}$. -/
def propIntegralMatrix (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  cocycleMatrix Dstar s

theorem propIntegralMatrix_def (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    propIntegralMatrix Dstar s = cocycleMatrix Dstar s := by rfl

@[simp] theorem cocycleMatrix_zero (θ : Matrix (Fin 2) (Fin 2) ℝ) : cocycleMatrix θ 0 = 0 := by
  ext i j; simp
@[simp] theorem propIntegralMatrix_zero (Dstar : Matrix (Fin 2) (Fin 2) ℝ) :
    propIntegralMatrix Dstar 0 = 0 := cocycleMatrix_zero Dstar

/-- Entrywise derivative of `t ↦ cocycleMatrix θ t i j` is `NormedSpace.exp (t • θ) i j`. -/
theorem hasDerivAt_cocycleMatrix_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ cocycleMatrix θ s i j) (NormedSpace.exp (t • θ) i j) t := by
  have hcont := (contDiff_exp_smul_matrix_elem θ i j).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Entrywise smoothness `ContDiff ℝ ∞ (fun t ↦ cocycleMatrix θ t i j)`. -/
theorem contDiff_cocycleMatrix_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ cocycleMatrix θ t i j) := by
  have hd : Differentiable ℝ (fun t : ℝ ↦ cocycleMatrix θ t i j) :=
    fun t ↦ (hasDerivAt_cocycleMatrix_apply θ t i j).differentiableAt
  have hderiv_eq : deriv (fun t : ℝ ↦ cocycleMatrix θ t i j) =
      fun t : ℝ ↦ NormedSpace.exp (t • θ) i j :=
    funext fun t ↦ (hasDerivAt_cocycleMatrix_apply θ t i j).deriv
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_deriv.mpr ⟨hd, by simp, ?_⟩
    rw [hderiv_eq]
    exact (contDiff_exp_smul_matrix_elem θ i j).of_le (by exact_mod_cast le_top)

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma eq_of_hasDerivAt_eq_zero_at {f g : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (f' x) x)
    (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have hconst :=
    is_const_of_deriv_eq_zero (fun y ↦ ((hf y).sub (hg y)).differentiableAt)
      (fun y ↦ by rw [((hf y).sub (hg y)).deriv, sub_self])
  have h := hconst x 0
  simp only [Pi.sub_apply] at h
  linarith

private theorem commute_of_forall_exp_commute {Dstar θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hexp_comm : ∀ s t : ℝ, NormedSpace.exp (s • Dstar) * NormedSpace.exp (t • θ) =
      NormedSpace.exp (t • θ) * NormedSpace.exp (s • Dstar)) : Commute Dstar θ := by
  have hexp_θ : ∀ s : ℝ, NormedSpace.exp (s • Dstar) * θ = θ * NormedSpace.exp (s • Dstar) :=
    fun s ↦ Matrix.ext fun i j ↦ by
      have hd1 : HasDerivAt
          (fun t : ℝ ↦ (NormedSpace.exp (s • Dstar) * NormedSpace.exp (t • θ)) i j)
          ((NormedSpace.exp (s • Dstar) * θ) i j) 0 := by
        have hsum : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (s • Dstar) i 0 *
              NormedSpace.exp (t • θ) 0 j +
            NormedSpace.exp (s • Dstar) i 1 * NormedSpace.exp (t • θ) 1 j)
            (NormedSpace.exp (s • Dstar) i 0 * ((NormedSpace.exp ((0 : ℝ) • θ) * θ) 0 j) +
             NormedSpace.exp (s • Dstar) i 1 * ((NormedSpace.exp ((0 : ℝ) • θ) * θ) 1 j)) 0 :=
          ((hasDerivAt_exp_smul_matrix_elem θ 0 0 j).const_mul _).add
            ((hasDerivAt_exp_smul_matrix_elem θ 0 1 j).const_mul _)
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hsum
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ (NormedSpace.exp (t • θ) * NormedSpace.exp (s • Dstar)) i j)
          ((θ * NormedSpace.exp (s • Dstar)) i j) 0 := by
        have hsum : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • θ) i 0 *
              NormedSpace.exp (s • Dstar) 0 j +
            NormedSpace.exp (t • θ) i 1 * NormedSpace.exp (s • Dstar) 1 j)
            (((NormedSpace.exp ((0 : ℝ) • θ) * θ) i 0) * NormedSpace.exp (s • Dstar) 0 j +
             ((NormedSpace.exp ((0 : ℝ) • θ) * θ) i 1) * NormedSpace.exp (s • Dstar) 1 j) 0 :=
          ((hasDerivAt_exp_smul_matrix_elem θ 0 i 0).mul_const _).add
            ((hasDerivAt_exp_smul_matrix_elem θ 0 i 1).mul_const _)
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hsum
      rw [show (fun t : ℝ ↦ (NormedSpace.exp (s • Dstar) * NormedSpace.exp (t • θ)) i j) =
          (fun t : ℝ ↦ (NormedSpace.exp (t • θ) * NormedSpace.exp (s • Dstar)) i j) from
        funext fun t ↦ congrFun (congrFun (hexp_comm s t) i) j] at hd1
      exact hd1.unique hd2
  exact Matrix.ext fun i j ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • Dstar) * θ) i j)
        ((Dstar * θ) i j) 0 := by
      have hsum : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Dstar) i 0 * θ 0 j +
            NormedSpace.exp (s • Dstar) i 1 * θ 1 j)
          (((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) i 0) * θ 0 j +
           ((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) i 1) * θ 1 j) 0 :=
        ((hasDerivAt_exp_smul_matrix_elem Dstar 0 i 0).mul_const _).add
          ((hasDerivAt_exp_smul_matrix_elem Dstar 0 i 1).mul_const _)
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hsum
    have hd2 : HasDerivAt (fun s : ℝ ↦ (θ * NormedSpace.exp (s • Dstar)) i j)
        ((θ * Dstar) i j) 0 := by
      have hsum : HasDerivAt (fun s : ℝ ↦ θ i 0 * NormedSpace.exp (s • Dstar) 0 j +
            θ i 1 * NormedSpace.exp (s • Dstar) 1 j)
          (θ i 0 * ((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 0 j) +
           θ i 1 * ((NormedSpace.exp ((0 : ℝ) • Dstar) * Dstar) 1 j)) 0 :=
        ((hasDerivAt_exp_smul_matrix_elem Dstar 0 0 j).const_mul _).add
          ((hasDerivAt_exp_smul_matrix_elem Dstar 0 1 j).const_mul _)
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hsum
    rw [show (fun s : ℝ ↦ (NormedSpace.exp (s • Dstar) * θ) i j) =
        (fun s : ℝ ↦ (θ * NormedSpace.exp (s • Dstar)) i j) from
      funext fun s ↦ congrFun (congrFun (hexp_θ s) i) j] at hd1
    exact hd1.unique hd2

/-- Cocycle identity `Λ_{t+s} = Λ_t + e^{t θ} * Λ_s`. -/
theorem cocycleMatrix_add (θ : Matrix (Fin 2) (Fin 2) ℝ) (t s : ℝ) :
    cocycleMatrix θ (t + s) =
      cocycleMatrix θ t + NormedSpace.exp (t • θ) * cocycleMatrix θ s := by
  refine Matrix.ext fun i j ↦ eq_of_hasDerivAt_eq_zero_at
    (f := fun r ↦ cocycleMatrix θ (t + r) i j)
    (g := fun r ↦ (cocycleMatrix θ t + NormedSpace.exp (t • θ) * cocycleMatrix θ r) i j)
    (f' := fun r ↦ NormedSpace.exp ((t + r) • θ) i j)
    (fun r ↦ ?_) (fun r ↦ ?_) (by simp) s
  · simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_cocycleMatrix_apply θ (t + r) i j).comp r ((hasDerivAt_id r).const_add t)
  · have hsum : HasDerivAt (fun u : ℝ ↦ cocycleMatrix θ t i j +
          (NormedSpace.exp (t • θ) i 0 * cocycleMatrix θ u 0 j +
           NormedSpace.exp (t • θ) i 1 * cocycleMatrix θ u 1 j))
        (NormedSpace.exp (t • θ) i 0 * NormedSpace.exp (r • θ) 0 j +
         NormedSpace.exp (t • θ) i 1 * NormedSpace.exp (r • θ) 1 j) r :=
      (((hasDerivAt_cocycleMatrix_apply θ r 0 j).const_mul _).add
        ((hasDerivAt_cocycleMatrix_apply θ r 1 j).const_mul _)).const_add _
    rw [exp_add_smul_matrix]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    exact hsum

/-- Fundamental left identity `θ * cocycleMatrix θ t = exp(t • θ) - 1`. -/
theorem mul_cocycleMatrix (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    θ * cocycleMatrix θ t = NormedSpace.exp (t • θ) - 1 := by
  refine Matrix.ext fun i j ↦ eq_of_hasDerivAt_eq_zero_at
    (f := fun r ↦ (θ * cocycleMatrix θ r) i j)
    (g := fun r ↦ (NormedSpace.exp (r • θ) - 1) i j)
    (f' := fun r ↦ (NormedSpace.exp (r • θ) * θ) i j)
    (fun r ↦ ?_) (fun r ↦ ?_) (by simp) t
  · have hcomm : θ * NormedSpace.exp (r • θ) = NormedSpace.exp (r • θ) * θ :=
      (((Commute.refl θ).smul_left r).exp_left).symm.eq
    have hsum : HasDerivAt (fun u : ℝ ↦ θ i 0 * cocycleMatrix θ u 0 j +
          θ i 1 * cocycleMatrix θ u 1 j)
        (θ i 0 * NormedSpace.exp (r • θ) 0 j + θ i 1 * NormedSpace.exp (r • θ) 1 j) r :=
      ((hasDerivAt_cocycleMatrix_apply θ r 0 j).const_mul _).add
        ((hasDerivAt_cocycleMatrix_apply θ r 1 j).const_mul _)
    rw [← hcomm]
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hsum
  · simpa using
      (hasDerivAt_exp_smul_matrix_elem θ r i j).sub_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

/-- Fundamental right identity `cocycleMatrix θ t * θ = exp(t • θ) - 1`. -/
theorem cocycleMatrix_mul (θ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    cocycleMatrix θ t * θ = NormedSpace.exp (t • θ) - 1 := by
  refine Matrix.ext fun i j ↦ eq_of_hasDerivAt_eq_zero_at
    (f := fun r ↦ (cocycleMatrix θ r * θ) i j)
    (g := fun r ↦ (NormedSpace.exp (r • θ) - 1) i j)
    (f' := fun r ↦ (NormedSpace.exp (r • θ) * θ) i j)
    (fun r ↦ ?_) (fun r ↦ ?_) (by simp) t
  · have hsum : HasDerivAt (fun u : ℝ ↦ cocycleMatrix θ u i 0 * θ 0 j +
          cocycleMatrix θ u i 1 * θ 1 j)
        (NormedSpace.exp (r • θ) i 0 * θ 0 j + NormedSpace.exp (r • θ) i 1 * θ 1 j) r :=
      ((hasDerivAt_cocycleMatrix_apply θ r i 0).mul_const _).add
        ((hasDerivAt_cocycleMatrix_apply θ r i 1).mul_const _)
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hsum
  · simpa using
      (hasDerivAt_exp_smul_matrix_elem θ r i j).sub_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)

/-- If `M` commutes with `θ`, then `M` commutes with `NormedSpace.exp (t • θ)`. -/
theorem commute_exp_smul_of_commute {M θ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Commute M θ) (t : ℝ) : Commute M (NormedSpace.exp (t • θ)) := by
  open scoped Matrix.Norms.Operator in
  let _ := TauCeti.normedAlgebraRatOfReal (R := Matrix (Fin 2) (Fin 2) ℝ)
  exact (h.smul_right t).exp_right

/-- If `M` commutes with `θ`, then `M` commutes with `cocycleMatrix θ t`. -/
theorem commute_cocycleMatrix_of_commute {M θ : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Commute M θ) (t : ℝ) : Commute M (cocycleMatrix θ t) := by
  refine Matrix.ext fun i j ↦ eq_of_hasDerivAt_eq_zero_at
    (f := fun r ↦ (M * cocycleMatrix θ r) i j)
    (g := fun r ↦ (cocycleMatrix θ r * M) i j)
    (f' := fun r ↦ (M * NormedSpace.exp (r • θ)) i j)
    (fun r ↦ ?_) (fun r ↦ ?_) (by simp) t
  · have hsum : HasDerivAt (fun u : ℝ ↦ M i 0 * cocycleMatrix θ u 0 j +
          M i 1 * cocycleMatrix θ u 1 j)
        (M i 0 * NormedSpace.exp (r • θ) 0 j + M i 1 * NormedSpace.exp (r • θ) 1 j) r :=
      ((hasDerivAt_cocycleMatrix_apply θ r 0 j).const_mul _).add
        ((hasDerivAt_cocycleMatrix_apply θ r 1 j).const_mul _)
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hsum
  · have hsum : HasDerivAt (fun u : ℝ ↦ cocycleMatrix θ u i 0 * M 0 j +
          cocycleMatrix θ u i 1 * M 1 j)
        (NormedSpace.exp (r • θ) i 0 * M 0 j + NormedSpace.exp (r • θ) i 1 * M 1 j) r :=
      ((hasDerivAt_cocycleMatrix_apply θ r i 0).mul_const _).add
        ((hasDerivAt_cocycleMatrix_apply θ r i 1).mul_const _)
    rw [(commute_exp_smul_of_commute h r).eq]
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hsum

/-- Closed-form cocycle matrix on `R₂Group`: `cocycleMatrix thetaR2 s = diagMat2 s (exp s - 1)`. -/
theorem cocycleMatrix_thetaR2 (s : ℝ) :
    cocycleMatrix thetaR2 s = diagMat2 s (Real.exp s - 1) := by
  refine mat2_ext (by simp [cocycleMatrix_apply, exp_smul_thetaR2])
    (by simp [cocycleMatrix_apply, exp_smul_thetaR2])
    (by simp [cocycleMatrix_apply, exp_smul_thetaR2]) ?_
  rw [cocycleMatrix_apply, diagMat2_one_one, show (∫ τ in (0 : ℝ)..s,
      NormedSpace.exp (τ • thetaR2) 1 1) = ∫ τ in (0 : ℝ)..s, Real.exp τ from
    intervalIntegral.integral_congr fun τ _ ↦ by rw [exp_smul_thetaR2]; simp,
    integral_exp, Real.exp_zero]

/-- Closed-form cocycle matrix for `thetaR3Lambda 1`. -/
theorem cocycleMatrix_thetaR3Lambda_one (s : ℝ) :
    cocycleMatrix (thetaR3Lambda 1) s = diagMat2 (Real.exp s - 1) (Real.exp s - 1) := by
  have hm := mul_cocycleMatrix (thetaR3Lambda 1) s
  have h1 : thetaR3Lambda 1 * cocycleMatrix (thetaR3Lambda 1) s =
      cocycleMatrix (thetaR3Lambda 1) s := by
    rw [show thetaR3Lambda 1 = 1 from mat2_ext (by simp) (by simp) (by simp) (by simp),
      Matrix.one_mul]
  rw [h1, exp_smul_thetaR3Lambda, mul_one] at hm
  rw [hm]; exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Candidate linear drift vector field $\mathcal{X}(t, v) = (0, \mathcal{D}^* v + \Lambda_t^\theta
\xi)$ on `SemidirectLieGroup3D θ`. -/
def semidirectDrift (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : SemidirectLieGroup3D θ) : TangentSpace 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) p :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) p).symm
    (0, Dstar *ᵥ p.v + cocycleMatrix θ p.t *ᵥ ξ)

theorem semidirectDrift_def (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : SemidirectLieGroup3D θ) :
    semidirectDrift θ Dstar ξ p =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) p).symm
        (0, Dstar *ᵥ p.v + cocycleMatrix θ p.t *ᵥ ξ) := by rfl

@[simp] theorem tangentSpaceCastModel_semidirectDrift
    (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) (p : SemidirectLieGroup3D θ) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) p (semidirectDrift θ Dstar ξ p) =
      (0, Dstar *ᵥ p.v + cocycleMatrix θ p.t *ᵥ ξ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Closed-form flow map $\varphi_s(t, v) = (t, e^{s\mathcal{D}^*} v + F_s(\mathcal{D}^*)
\Lambda_t^\theta \xi)$ on `SemidirectLieGroup3D θ`. -/
def semidirectFlowMap (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s : ℝ) (p : SemidirectLieGroup3D θ) : SemidirectLieGroup3D θ :=
  SemidirectLieGroup3D.mk p.t
    (NormedSpace.exp (s • Dstar) *ᵥ p.v +
      propIntegralMatrix Dstar s *ᵥ (cocycleMatrix θ p.t *ᵥ ξ))

theorem semidirectFlowMap_def (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s : ℝ) (p : SemidirectLieGroup3D θ) :
    semidirectFlowMap θ Dstar ξ s p =
      SemidirectLieGroup3D.mk p.t
        (NormedSpace.exp (s • Dstar) *ᵥ p.v +
          propIntegralMatrix Dstar s *ᵥ (cocycleMatrix θ p.t *ᵥ ξ)) := by rfl

@[simp] theorem t_semidirectFlowMap (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s : ℝ) (p : SemidirectLieGroup3D θ) :
    (semidirectFlowMap θ Dstar ξ s p).t = p.t := by rfl

@[simp] theorem v_semidirectFlowMap (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s : ℝ) (p : SemidirectLieGroup3D θ) :
    (semidirectFlowMap θ Dstar ξ s p).v =
      NormedSpace.exp (s • Dstar) *ᵥ p.v +
        propIntegralMatrix Dstar s *ᵥ (cocycleMatrix θ p.t *ᵥ ξ) := by rfl

@[simp] theorem semidirectFlowMap_zero (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : SemidirectLieGroup3D θ) : semidirectFlowMap θ Dstar ξ 0 p = p := by ext <;> simp

/-- One-parameter flow composition law `φ_{s + r} = φ_s ∘ φ_r` on `SemidirectLieGroup3D θ`. -/
theorem semidirectFlowMap_add (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (s r : ℝ) (p : SemidirectLieGroup3D θ) :
    semidirectFlowMap θ Dstar ξ (s + r) p =
      semidirectFlowMap θ Dstar ξ s (semidirectFlowMap θ Dstar ξ r p) := by
  ext i; (· rfl)
  simp only [v_semidirectFlowMap, t_semidirectFlowMap, exp_add_smul_matrix, propIntegralMatrix_def,
    cocycleMatrix_add, Matrix.mulVec_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.add_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Pi.add_apply]; ring

/-- Joint smoothness `ContMDiff` of `(s, p) ↦ semidirectFlowMap θ Dstar ξ s p`. -/
theorem contMDiff_semidirectFlowMap (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (Fin 2 → ℝ)))
      𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞
      (fun sp : ℝ × SemidirectLieGroup3D θ ↦ semidirectFlowMap θ Dstar ξ sp.1 sp.2) := by
  change ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (Fin 2 → ℝ)))
    𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞
    (fun sp : ℝ × (ℝ × (Fin 2 → ℝ)) ↦
      (sp.2.1, NormedSpace.exp (sp.1 • Dstar) *ᵥ sp.2.2 +
        cocycleMatrix Dstar sp.1 *ᵥ (cocycleMatrix θ sp.2.1 *ᵥ ξ)))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hcoc_vec : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      ContDiff ℝ ∞ (fun tw : ℝ × (Fin 2 → ℝ) ↦ cocycleMatrix M tw.1 *ᵥ tw.2) := fun M ↦ by
    rw [contDiff_pi]; intro i
    rw [show (fun tw : ℝ × (Fin 2 → ℝ) ↦ (cocycleMatrix M tw.1 *ᵥ tw.2) i) =
        fun tw ↦ ∑ j : Fin 2, cocycleMatrix M tw.1 i j * tw.2 j from
      funext fun tw ↦ by simp [Matrix.mulVec, dotProduct]]
    exact ContDiff.sum fun j _ ↦ ((contDiff_cocycleMatrix_apply M i j).comp contDiff_fst).mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff).comp contDiff_snd)
  exact ((contDiff_fst.comp contDiff_snd).prodMk
    (((SemidirectLieGroup3D.contDiff_exp_mulVec Dstar).comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).add
      ((hcoc_vec Dstar).comp (contDiff_fst.prodMk
        ((hcoc_vec θ).comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)))))).contMDiff

/-- In global coordinates, `s ↦ toProd θ (semidirectFlowMap θ Dstar ξ s p)` solves the linear drift
ODE `u'(s) = (0, Dstar *ᵥ u_v(s) + cocycleMatrix θ p.t *ᵥ ξ)`. -/
theorem hasDerivAt_semidirectFlowMap (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : SemidirectLieGroup3D θ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ SemidirectLieGroup3D.toProd θ (semidirectFlowMap θ Dstar ξ r p))
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × (Fin 2 → ℝ))
        (semidirectFlowMap θ Dstar ξ s p)
        (semidirectDrift θ Dstar ξ (semidirectFlowMap θ Dstar ξ s p))) s := by
  rw [tangentSpaceCastModel_semidirectDrift, t_semidirectFlowMap]
  refine (hasDerivAt_const s p.t).prodMk (hasDerivAt_pi.mpr fun i ↦ ?_)
  set w : Fin 2 → ℝ := cocycleMatrix θ p.t *ᵥ ξ
  have h1 : HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp (r • Dstar) i 0 * p.v 0 +
        NormedSpace.exp (r • Dstar) i 1 * p.v 1)
      ((NormedSpace.exp (s • Dstar) * Dstar) i 0 * p.v 0 +
        (NormedSpace.exp (s • Dstar) * Dstar) i 1 * p.v 1) s :=
    ((hasDerivAt_exp_smul_matrix_elem Dstar s i 0).mul_const (p.v 0)).add
      ((hasDerivAt_exp_smul_matrix_elem Dstar s i 1).mul_const (p.v 1))
  have h2 : HasDerivAt
      (fun r : ℝ ↦ cocycleMatrix Dstar r i 0 * w 0 + cocycleMatrix Dstar r i 1 * w 1)
      (NormedSpace.exp (s • Dstar) i 0 * w 0 + NormedSpace.exp (s • Dstar) i 1 * w 1) s :=
    ((hasDerivAt_cocycleMatrix_apply Dstar s i 0).mul_const (w 0)).add
      ((hasDerivAt_cocycleMatrix_apply Dstar s i 1).mul_const (w 1))
  have hcomm_exp : NormedSpace.exp (s • Dstar) * Dstar = Dstar * NormedSpace.exp (s • Dstar) :=
    (commute_exp_smul_of_commute (Commute.refl Dstar) s).symm.eq
  have hvec_lhs : ((NormedSpace.exp (s • Dstar) * Dstar) *ᵥ p.v +
        NormedSpace.exp (s • Dstar) *ᵥ w) i =
      ((NormedSpace.exp (s • Dstar) * Dstar) i 0 * p.v 0 +
        (NormedSpace.exp (s • Dstar) * Dstar) i 1 * p.v 1) +
      (NormedSpace.exp (s • Dstar) i 0 * w 0 + NormedSpace.exp (s • Dstar) i 1 * w 1) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrhs : ((NormedSpace.exp (s • Dstar) * Dstar) i 0 * p.v 0 +
        (NormedSpace.exp (s • Dstar) * Dstar) i 1 * p.v 1) +
      (NormedSpace.exp (s • Dstar) i 0 * w 0 + NormedSpace.exp (s • Dstar) i 1 * w 1) =
      (Dstar *ᵥ (semidirectFlowMap θ Dstar ξ s p).v + w) i := by
    have hDcoc : Dstar *ᵥ (cocycleMatrix Dstar s *ᵥ (cocycleMatrix θ p.t *ᵥ ξ)) =
        (NormedSpace.exp (s • Dstar) - 1) *ᵥ (cocycleMatrix θ p.t *ᵥ ξ) := by
      rw [Matrix.mulVec_mulVec, mul_cocycleMatrix Dstar s]
    rw [← hvec_lhs, hcomm_exp, v_semidirectFlowMap, Matrix.mulVec_add, propIntegralMatrix_def,
      hDcoc, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_) |> fun h ↦ by
    rwa [hrhs] at h
  change (NormedSpace.exp (r • Dstar) *ᵥ p.v + propIntegralMatrix Dstar r *ᵥ w) i = _
  simp [propIntegralMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit coordinate `(t, x, y)` ODE system satisfied by `semidirectFlowMap thetaR2 Dstar ξ` on
`R₂Group`. -/
theorem hasDerivAt_r2Group_flow_coords (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : R₂Group) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (semidirectFlowMap thetaR2 Dstar ξ r p).t) 0 s ∧
    HasDerivAt (fun r : ℝ ↦ (semidirectFlowMap thetaR2 Dstar ξ r p).x)
      (Dstar 0 0 * (semidirectFlowMap thetaR2 Dstar ξ s p).x +
        Dstar 0 1 * (semidirectFlowMap thetaR2 Dstar ξ s p).y + p.t * ξ 0) s ∧
    HasDerivAt (fun r : ℝ ↦ (semidirectFlowMap thetaR2 Dstar ξ r p).y)
      (Dstar 1 0 * (semidirectFlowMap thetaR2 Dstar ξ s p).x +
        Dstar 1 1 * (semidirectFlowMap thetaR2 Dstar ξ s p).y +
        (Real.exp p.t - 1) * ξ 1) s := by
  have hd := hasDerivAt_semidirectFlowMap thetaR2 Dstar ξ p s
  rw [tangentSpaceCastModel_semidirectDrift, t_semidirectFlowMap, cocycleMatrix_thetaR2] at hd
  have hdt : HasDerivAt (fun r : ℝ ↦ (semidirectFlowMap thetaR2 Dstar ξ r p).t) 0 s :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  have hdv := hasDerivAt_pi.mp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt s hd)
  refine ⟨hdt, ?_, ?_⟩
  · convert hdv 0 using 1
    · rfl
    · simp [-v_semidirectFlowMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · convert hdv 1 using 1
    · rfl
    · simp [-v_semidirectFlowMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Automorphism criterion**: `semidirectFlowMap θ Dstar ξ s` is a group homomorphism of
`SemidirectLieGroup3D θ` for all `s : ℝ` if and only if `Commute Dstar θ`. -/
theorem semidirectFlowMap_mul_iff_commute (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ) :
    (∀ (s : ℝ) (p q : SemidirectLieGroup3D θ),
      semidirectFlowMap θ Dstar ξ s (p * q) =
        semidirectFlowMap θ Dstar ξ s p * semidirectFlowMap θ Dstar ξ s q) ↔
      Commute Dstar θ := by
  refine ⟨fun hmul ↦ commute_of_forall_exp_commute fun s t ↦ Matrix.ext fun i j ↦ ?_,
    fun hcomm s p q ↦ ?_⟩
  · have hpq := congrArg (fun z : SemidirectLieGroup3D θ ↦ z.v i)
      (hmul s (SemidirectLieGroup3D.mk t 0) (SemidirectLieGroup3D.mk 0 (Pi.single j 1)))
    simp only [SemidirectLieGroup3D.v_mul, SemidirectLieGroup3D.t_mul, t_semidirectFlowMap,
      SemidirectLieGroup3D.t_mk, SemidirectLieGroup3D.v_mk, add_zero, zero_add,
      v_semidirectFlowMap, Matrix.mulVec_zero, cocycleMatrix_zero, Matrix.zero_mulVec,
      Pi.add_apply] at hpq
    have hsub : (NormedSpace.exp (s • Dstar) *ᵥ (NormedSpace.exp (t • θ) *ᵥ Pi.single j 1)) i =
        (NormedSpace.exp (t • θ) *ᵥ (NormedSpace.exp (s • Dstar) *ᵥ Pi.single j 1)) i := by linarith
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hsub
    simpa [Matrix.mulVec_single] using hsub
  · ext i; (· rfl)
    have h1 : Commute Dstar (NormedSpace.exp (p.t • θ)) := commute_exp_smul_of_commute hcomm p.t
    have hc_exp : NormedSpace.exp (s • Dstar) * NormedSpace.exp (p.t • θ) =
        NormedSpace.exp (p.t • θ) * NormedSpace.exp (s • Dstar) :=
      (commute_exp_smul_of_commute h1.symm s).symm.eq
    have hc_coc : propIntegralMatrix Dstar s * NormedSpace.exp (p.t • θ) =
        NormedSpace.exp (p.t • θ) * propIntegralMatrix Dstar s :=
      (commute_cocycleMatrix_of_commute h1.symm s).symm.eq
    simp only [v_semidirectFlowMap, SemidirectLieGroup3D.t_mul, SemidirectLieGroup3D.v_mul,
      t_semidirectFlowMap, cocycleMatrix_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [hc_exp, Matrix.mul_add, ← Matrix.mul_assoc, hc_coc, Matrix.mul_assoc, Matrix.add_mulVec]
    simp only [Pi.add_apply]; ring

/-- Explicit counterexample on `R₂Group`: `rotScaleMat2 0 1` does not commute with `thetaR2`, so
its flow fails to preserve group multiplication on `R₂Group`. -/
theorem not_forall_r2Group_flow_mul_rotScaleMat2 (ξ : Fin 2 → ℝ) :
    ¬ ∀ (s : ℝ) (p q : R₂Group),
      semidirectFlowMap thetaR2 (rotScaleMat2 0 1) ξ s (p * q) =
        semidirectFlowMap thetaR2 (rotScaleMat2 0 1) ξ s p *
          semidirectFlowMap thetaR2 (rotScaleMat2 0 1) ξ s q := by
  rw [semidirectFlowMap_mul_iff_commute, commute_thetaR2_iff]
  rintro ⟨a, d, h⟩; have h10 := congrArg (fun M ↦ M 1 0) h; simp at h10

/-- Explicit counterexample on `R₂Group`: `jordanMat2 0` does not commute with `thetaR2`, so its
flow fails to preserve group multiplication on `R₂Group`. -/
theorem not_forall_r2Group_flow_mul_jordanMat2_zero (ξ : Fin 2 → ℝ) :
    ¬ ∀ (s : ℝ) (p q : R₂Group),
      semidirectFlowMap thetaR2 (jordanMat2 0) ξ s (p * q) =
        semidirectFlowMap thetaR2 (jordanMat2 0) ξ s p *
          semidirectFlowMap thetaR2 (jordanMat2 0) ξ s q := by
  rw [semidirectFlowMap_mul_iff_commute, commute_thetaR2_iff]
  rintro ⟨a, d, h⟩; have h01 := congrArg (fun M ↦ M 0 1) h; simp at h01

/-- A point `p : SemidirectLieGroup3D θ` is fixed by `semidirectFlowMap θ Dstar ξ s` for all
`s : ℝ` if and only if `Dstar *ᵥ p.v + cocycleMatrix θ p.t *ᵥ ξ = 0`. -/
theorem forall_semidirectFlowMap_eq_self_iff (θ Dstar : Matrix (Fin 2) (Fin 2) ℝ)
    (ξ : Fin 2 → ℝ) (p : SemidirectLieGroup3D θ) :
    (∀ s : ℝ, semidirectFlowMap θ Dstar ξ s p = p) ↔
      Dstar *ᵥ p.v + cocycleMatrix θ p.t *ᵥ ξ = 0 := by
  refine ⟨fun hfix ↦ ?_, fun hzero s ↦ ?_⟩
  · have hd := hasDerivAt_semidirectFlowMap θ Dstar ξ p 0
    rw [show (fun r : ℝ ↦ SemidirectLieGroup3D.toProd θ (semidirectFlowMap θ Dstar ξ r p)) =
        fun _ : ℝ ↦ SemidirectLieGroup3D.toProd θ p from
      funext fun r ↦ congrArg (SemidirectLieGroup3D.toProd θ) (hfix r),
      tangentSpaceCastModel_semidirectDrift, semidirectFlowMap_zero] at hd
    exact (Prod.mk.inj (hd.unique (hasDerivAt_const 0 (SemidirectLieGroup3D.toProd θ p)))).2
  · have hv_zero : cocycleMatrix θ p.t *ᵥ ξ = -(Dstar *ᵥ p.v) := eq_neg_of_add_eq_zero_right hzero
    ext i; (· rfl)
    rw [v_semidirectFlowMap, hv_zero, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec p.v (propIntegralMatrix Dstar s) Dstar,
      propIntegralMatrix_def, cocycleMatrix_mul, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp

/-- Explicit fixed-point linear system on `R₂Group`: `p` is a fixed point
of the flow iff `a x + b y + t ξ₁ = 0` and `c x + d y + (e^t - 1) ξ₂ = 0`. -/
theorem r2Group_fixedPoint_iff_system (Dstar : Matrix (Fin 2) (Fin 2) ℝ) (ξ : Fin 2 → ℝ)
    (p : R₂Group) :
    (∀ s : ℝ, semidirectFlowMap thetaR2 Dstar ξ s p = p) ↔
      Dstar 0 0 * p.x + Dstar 0 1 * p.y + p.t * ξ 0 = 0 ∧
      Dstar 1 0 * p.x + Dstar 1 1 * p.y + (Real.exp p.t - 1) * ξ 1 = 0 := by
  rw [forall_semidirectFlowMap_eq_self_iff, cocycleMatrix_thetaR2]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using And.intro h0 h1
  · rintro ⟨h0, h1⟩; ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- Cramer's rule fixed-point formula on `R₂Group` when `Dstar.det ≠ 0`. -/
theorem r2Group_fixedPoint_iff_of_det_ne_zero {Dstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : Dstar.det ≠ 0) (ξ : Fin 2 → ℝ) (p : R₂Group) :
    (∀ s : ℝ, semidirectFlowMap thetaR2 Dstar ξ s p = p) ↔
      p.x = (-p.t * ξ 0 * Dstar 1 1 + (Real.exp p.t - 1) * ξ 1 * Dstar 0 1) /
          (Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0) ∧
      p.y = (-Dstar 0 0 * (Real.exp p.t - 1) * ξ 1 + p.t * ξ 0 * Dstar 1 0) /
          (Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0) := by
  rw [r2Group_fixedPoint_iff_system]
  have hd : Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0 ≠ 0 := by
    rwa [Matrix.det_fin_two] at hdet
  refine ⟨fun ⟨h0, h1⟩ ↦
      ⟨(eq_div_iff hd).mpr (by linear_combination Dstar 1 1 * h0 - Dstar 0 1 * h1),
        (eq_div_iff hd).mpr (by linear_combination -Dstar 1 0 * h0 + Dstar 0 0 * h1)⟩,
    fun ⟨hx, hy⟩ ↦ ?_⟩
  rw [eq_div_iff hd] at hx hy
  exact ⟨(mul_eq_zero.mp (by linear_combination Dstar 0 0 * hx + Dstar 0 1 * hy :
      (Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0) *
        (Dstar 0 0 * p.x + Dstar 0 1 * p.y + p.t * ξ 0) = 0)).resolve_left hd,
    (mul_eq_zero.mp (by linear_combination Dstar 1 0 * hx + Dstar 1 1 * hy :
      (Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0) *
        (Dstar 1 0 * p.x + Dstar 1 1 * p.y + (Real.exp p.t - 1) * ξ 1) = 0)).resolve_left hd⟩

/-- Exact fixed-point characterization on `R₂Group` for singular `Dstar` (`Dstar.det = 0`) with
`Dstar 0 0 ≠ 0`: `x = (-t ξ₁ - b y) / a` together with the compatibility relation
`a (e^t - 1) ξ₂ = c t ξ₁`. -/
theorem r2Group_fixedPoint_singular_iff {Dstar : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : Dstar.det = 0) (ha : Dstar 0 0 ≠ 0) (ξ : Fin 2 → ℝ) (p : R₂Group) :
    (∀ s : ℝ, semidirectFlowMap thetaR2 Dstar ξ s p = p) ↔
      p.x = (-p.t * ξ 0 - Dstar 0 1 * p.y) / Dstar 0 0 ∧
      Dstar 0 0 * (Real.exp p.t - 1) * ξ 1 = Dstar 1 0 * p.t * ξ 0 := by
  rw [r2Group_fixedPoint_iff_system]
  have hd : Dstar 0 0 * Dstar 1 1 - Dstar 0 1 * Dstar 1 0 = 0 := by
    rwa [Matrix.det_fin_two] at hdet
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨(eq_div_iff ha).mpr (by linarith),
      by linear_combination Dstar 0 0 * h1 - Dstar 1 0 * h0 - p.y * hd⟩,
    fun ⟨hx, hcompat⟩ ↦ ?_⟩
  rw [eq_div_iff ha] at hx
  exact ⟨by linarith, (mul_eq_zero.mp
    (by linear_combination Dstar 1 0 * hx + p.y * hd + hcompat :
      Dstar 0 0 * (Dstar 1 0 * p.x + Dstar 1 1 * p.y + (Real.exp p.t - 1) * ξ 1) = 0)).resolve_left
      ha⟩

/-- Concrete counterexample on `R₂Group` for singular `Dstar` without the compatibility condition:
`Dstar = diagMat2 1 0` commutes with `thetaR2`, satisfies `Dstar.det = 0` and `Dstar 0 0 ≠ 0`, and
at `ξ = ![0, 1]`, `p = mkCoord 1 0 0`, satisfies `p.x = (-p.t * ξ 0 - Dstar 0 1 * p.y) / Dstar 0 0`
yet is not a fixed point of the flow. -/
theorem r2Group_not_fixedPoint_singular_counterexample :
    let Dstar := diagMat2 1 0
    let ξ : Fin 2 → ℝ := ![0, 1]
    let p : R₂Group := SemidirectLieGroup3D.mkCoord 1 0 0
    Commute Dstar thetaR2 ∧ Dstar.det = 0 ∧ Dstar 0 0 ≠ 0 ∧
    p.x = (-p.t * ξ 0 - Dstar 0 1 * p.y) / Dstar 0 0 ∧
    ¬ ∀ s : ℝ, semidirectFlowMap thetaR2 Dstar ξ s p = p := by
  dsimp only
  refine ⟨(commute_thetaR2_iff _).mpr ⟨1, 0, rfl⟩, ?_, by simp, by simp, ?_⟩
  · rw [Matrix.det_fin_two]; simp
  · rw [r2Group_fixedPoint_iff_system]; rintro ⟨_, h2⟩
    simp only [diagMat2_one_zero, diagMat2_one_one, SemidirectLieGroup3D.x_mkCoord,
      SemidirectLieGroup3D.y_mkCoord, SemidirectLieGroup3D.t_mkCoord, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, add_zero, mul_one, zero_add] at h2
    have hexp : 1 < Real.exp 1 := by simp
    linarith

end
end Papers.arxiv_2503_19899
