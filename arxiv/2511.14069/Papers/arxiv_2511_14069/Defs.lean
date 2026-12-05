module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Problem Formulation, Lagrangians, Dual Functions, and Primal-Dual Bundle Algorithms

Core problem geometry, Lagrangian and augmented Lagrangian dual functions, smoothness and strong
convexity characterizations, and primal-dual bundle update predicates for `arXiv:2511.14069v1`
(*Primal-Dual Bundle Methods for Linear Equality-Constrained Problems* by Zhuoqing Zheng, Tao Liu,
and Xuyang Wu), verified under standard Lean axioms.

## Main declarations

* **Problem, Lagrangians, dual functions, and primal-dual geometry**:
  `IsFeasible`, `IsPrimalOpt`, `lagrangian`, `realLagrangian`, `augLagrangian`,
  `realAugLagrangian`, `dualFunc`, `augDualFunc`, `nullProj`, `pdWeightedNormSq`, `IsBetaSmooth`,
  `strongConvexOn_univ_iff_gradient_mono`, `strongConvexOn_univ_iff_subgradient_mono`.
* **Dual ascent, method of multipliers, and primal-dual bundle algorithms**:
  `IsBDAPrimalStep`, `IsBMMPrimalStep`, `IsDAPrimalStep`, `IsMMPrimalStep`, `IsBDADualStep`,
  `IsBMMDualStep`, `IsDASeq`, `IsMMSeq`, `IsBDASeq`, `IsBDAPSeq`, `IsBDADSeq`, `IsBMMSeq`,
  `IsBMMPSeq`, `IsBMMDSeq`, `isBDADualStep_affine_iff`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.14069v1`):

* Section 1 (`\label{problem}`, smoothness and strong convexity definitions): `IsFeasible`,
  `IsPrimalOpt`, `IsBetaSmooth`, `strongConvexOn_univ_iff_subgradient_mono`.
* Section 2.1–2.2 (`\label{eq:DA_x}`–`\label{eq:BMM-x}`): `lagrangian`,
  `augLagrangian`, `dualFunc`, `augDualFunc`, primal/dual step and iterate predicates, and
  `isBDADualStep_affine_iff`.
* Section 3.2–3.3 (`\label{eq:KKT_BMM2}`, weighted primal-dual norm): `nullProj`,
  `pdWeightedNormSq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set
open scoped RealInnerProductSpace Matrix Pointwise Matrix.Norms.L2Operator

/-! ### 1. Problem formulation, Lagrangians, dual functions, and geometry -/

section ProblemAndGeometry

variable {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EReal)
  (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Linear equality feasibility `A x = b` on Euclidean space. -/
def IsFeasible (x : EuclideanSpace ℝ (Fin n)) : Prop := A.toEuclideanLin x = b

theorem isFeasible_def (x : EuclideanSpace ℝ (Fin n)) :
    IsFeasible A b x ↔ A.toEuclideanLin x = b := by rfl

variable {A b} in
@[simp, grind =] theorem isFeasible_iff {x : EuclideanSpace ℝ (Fin n)} :
    IsFeasible A b x ↔ A.toEuclideanLin x = b := by rfl

/-- Primal optimality of `xStar` with finite regularizer value for minimizing `f + h`
subject to `A x = b`. -/
def IsPrimalOpt (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  A.toEuclideanLin xStar = b ∧ h xStar ≠ ⊥ ∧ h xStar ≠ ⊤ ∧
    ∀ x, A.toEuclideanLin x = b →
      TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h x

theorem isPrimalOpt_def (xStar : EuclideanSpace ℝ (Fin n)) :
    IsPrimalOpt f h A b xStar ↔ A.toEuclideanLin xStar = b ∧ h xStar ≠ ⊥ ∧ h xStar ≠ ⊤ ∧
      ∀ x, A.toEuclideanLin x = b →
        TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h x := by rfl

variable {f h A b} in
@[simp, grind =] theorem isPrimalOpt_iff {xStar : EuclideanSpace ℝ (Fin n)} :
    IsPrimalOpt f h A b xStar ↔ A.toEuclideanLin xStar = b ∧ h xStar ≠ ⊥ ∧ h xStar ≠ ⊤ ∧
      ∀ x, A.toEuclideanLin x = b →
        TauCeti.erealCompositeObj f h xStar ≤ TauCeti.erealCompositeObj f h x := by rfl

/-- Extended-real Lagrangian `L(x, v) = F(x) + ⟪v, A x - b⟫`. -/
def lagrangian (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : EReal :=
  TauCeti.erealCompositeObj f h x + ((⟪v, A.toEuclideanLin x - b⟫ : ℝ) : EReal)

theorem lagrangian_def : lagrangian f h A b = fun x v ↦
    TauCeti.erealCompositeObj f h x + ((⟪v, A.toEuclideanLin x - b⟫ : ℝ) : EReal) := by rfl

theorem lagrangian_apply (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    lagrangian f h A b x v =
      TauCeti.erealCompositeObj f h x + ((⟪v, A.toEuclideanLin x - b⟫ : ℝ) : EReal) := by rfl

/-- Real-valued Lagrangian `(f x + (h x).toReal) + ⟪v, A x - b⟫` on the effective domain of `h`. -/
def realLagrangian (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫

theorem realLagrangian_def : realLagrangian f h A b = fun x v ↦
    TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫ := by rfl

theorem realLagrangian_apply (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    realLagrangian f h A b x v = TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫ := by
  rfl

variable {f h A b} in
/-- When `h x` is finite, `lagrangian` equals `realLagrangian` coerced to `EReal`. -/
theorem lagrangian_eq_coe_realLagrangian {x : EuclideanSpace ℝ (Fin n)}
    (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) (v : EuclideanSpace ℝ (Fin m)) :
    lagrangian f h A b x v = ((realLagrangian f h A b x v : ℝ) : EReal) := by
  rw [lagrangian_apply, realLagrangian_apply,
    TauCeti.erealCompositeObj_eq_coe_compositeObj hbot htop, EReal.coe_add]

/-- Extended-real augmented Lagrangian `L_ρ(x, v) = F(x) + ⟪v, A x - b⟫ + (ρ / 2) ‖A x - b‖²`. -/
def augLagrangian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : EReal :=
  TauCeti.erealCompositeObj f h x +
    ((⟪v, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 : ℝ) : EReal)

theorem augLagrangian_def (ρ : ℝ) : augLagrangian f h A b ρ = fun x v ↦
    TauCeti.erealCompositeObj f h x +
      ((⟪v, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 : ℝ) : EReal) := by rfl

theorem augLagrangian_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : augLagrangian f h A b ρ x v =
      TauCeti.erealCompositeObj f h x +
        ((⟪v, A.toEuclideanLin x - b⟫ + ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Real-valued augmented Lagrangian on the effective domain of `h`. -/
def realAugLagrangian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫ +
    ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2

theorem realAugLagrangian_def (ρ : ℝ) : realAugLagrangian f h A b ρ = fun x v ↦
    TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫ +
      ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

theorem realAugLagrangian_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : realAugLagrangian f h A b ρ x v =
      TauCeti.compositeObj f h x + ⟪v, A.toEuclideanLin x - b⟫ +
        ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := by rfl

variable {f h A b} in
/-- When `h x` is finite, `augLagrangian` equals `realAugLagrangian` coerced to `EReal`. -/
theorem augLagrangian_eq_coe_realAugLagrangian {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hbot : h x ≠ ⊥) (htop : h x ≠ ⊤) (v : EuclideanSpace ℝ (Fin m)) :
    augLagrangian f h A b ρ x v = ((realAugLagrangian f h A b ρ x v : ℝ) : EReal) := by
  rw [augLagrangian_apply, realAugLagrangian_apply,
    TauCeti.erealCompositeObj_eq_coe_compositeObj hbot htop]
  simp only [EReal.coe_add, add_assoc]

@[simp, grind =] theorem augLagrangian_zero_rho (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : augLagrangian f h A b 0 x v = lagrangian f h A b x v := by
  simp [augLagrangian_apply, lagrangian_apply]

@[simp, grind =] theorem realAugLagrangian_zero_rho (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    realAugLagrangian f h A b 0 x v = realLagrangian f h A b x v := by
  simp [realAugLagrangian_apply, realLagrangian_apply]

/-- Lagrange dual function `q(v) = ⨅ x, L(x, v)`. -/
def dualFunc (v : EuclideanSpace ℝ (Fin m)) : EReal := ⨅ x, lagrangian f h A b x v

theorem dualFunc_def : dualFunc f h A b = fun v ↦ ⨅ x, lagrangian f h A b x v := by rfl

theorem dualFunc_apply (v : EuclideanSpace ℝ (Fin m)) :
    dualFunc f h A b v = ⨅ x, lagrangian f h A b x v := by rfl

/-- Augmented Lagrange dual function `q_ρ(v) = ⨅ x, L_ρ(x, v)`. -/
def augDualFunc (ρ : ℝ) (v : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ x, augLagrangian f h A b ρ x v

theorem augDualFunc_def (ρ : ℝ) :
    augDualFunc f h A b ρ = fun v ↦ ⨅ x, augLagrangian f h A b ρ x v := by rfl

theorem augDualFunc_apply (ρ : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    augDualFunc f h A b ρ v = ⨅ x, augLagrangian f h A b ρ x v := by rfl

@[simp, grind =] theorem augDualFunc_zero_rho (v : EuclideanSpace ℝ (Fin m)) :
    augDualFunc f h A b 0 v = dualFunc f h A b v := by simp [augDualFunc_apply, dualFunc_apply]

theorem dualFunc_le_lagrangian (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    dualFunc f h A b v ≤ lagrangian f h A b x v :=
  iInf_le (fun z ↦ lagrangian f h A b z v) x

theorem augDualFunc_le_augLagrangian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : augDualFunc f h A b ρ v ≤ augLagrangian f h A b ρ x v :=
  iInf_le (fun z ↦ augLagrangian f h A b ρ z v) x

variable {f h A b} in
theorem dualFunc_le_augDualFunc {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin m)) :
    dualFunc f h A b v ≤ augDualFunc f h A b ρ v := by
  rw [dualFunc_apply, augDualFunc_apply]
  refine iInf_mono fun x ↦ ?_
  rw [lagrangian_apply, augLagrangian_apply]
  gcongr
  have hpen : 0 ≤ ρ / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := by positivity
  exact le_add_of_nonneg_right hpen

variable {f h A b} in
/-- Weak duality for the standard Lagrangian: `dualFunc f h A b v ≤ F(x)` for feasible `x`. -/
theorem dualFunc_le_of_isFeasible {x : EuclideanSpace ℝ (Fin n)} (hx : IsFeasible A b x)
    (v : EuclideanSpace ℝ (Fin m)) : dualFunc f h A b v ≤ TauCeti.erealCompositeObj f h x := by
  refine (dualFunc_le_lagrangian f h A b x v).trans_eq ?_
  simp [lagrangian_apply, isFeasible_iff.mp hx]

variable {f h A b} in
/-- Weak duality for the augmented Lagrangian: `augDualFunc f h A b ρ v ≤ F(x)` for feasible `x`. -/
theorem augDualFunc_le_of_isFeasible (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : IsFeasible A b x) (v : EuclideanSpace ℝ (Fin m)) :
    augDualFunc f h A b ρ v ≤ TauCeti.erealCompositeObj f h x := by
  refine (augDualFunc_le_augLagrangian f h A b ρ x v).trans_eq ?_
  simp [augLagrangian_apply, isFeasible_iff.mp hx]

/-- Orthogonal projection `P_N` onto the null space `ker(A)`. -/
def nullProj : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearMap.ker A.toEuclideanLin).starProjection

theorem nullProj_def : nullProj A = (LinearMap.ker A.toEuclideanLin).starProjection := by rfl

theorem nullProj_apply (g : EuclideanSpace ℝ (Fin n)) :
    nullProj A g = (LinearMap.ker A.toEuclideanLin).starProjection g := by rfl

theorem norm_nullProj_apply_le (g : EuclideanSpace ℝ (Fin n)) : ‖nullProj A g‖ ≤ ‖g‖ :=
  (LinearMap.ker A.toEuclideanLin).norm_starProjection_apply_le g

variable {A} in
@[simp, grind =] theorem nullProj_eq_zero_iff_mem_range_transpose {g : EuclideanSpace ℝ (Fin n)} :
    nullProj A g = 0 ↔ g ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  have hadj : ContinuousLinearMap.adjoint A.toEuclideanLin.toContinuousLinearMap =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
    rw [← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have horth : (LinearMap.ker A.toEuclideanLin)ᗮ = LinearMap.range Aᵀ.toEuclideanLin := by
    change (A.toEuclideanLin.toContinuousLinearMap.ker)ᗮ =
      Aᵀ.toEuclideanLin.toContinuousLinearMap.range
    rw [ContinuousLinearMap.orthogonal_ker, hadj, Submodule.topologicalClosure_eq_self]
  have hker : (LinearMap.ker A.toEuclideanLin).starProjection g = 0 ↔
      g ∈ (LinearMap.ker A.toEuclideanLin).starProjection.ker := Iff.rfl
  rw [nullProj_apply, hker, Submodule.ker_starProjection, horth]

@[simp, grind =] theorem nullProj_transpose_toEuclideanLin_apply
    (v : EuclideanSpace ℝ (Fin m)) : nullProj A (Aᵀ.toEuclideanLin v) = 0 :=
  nullProj_eq_zero_iff_mem_range_transpose.mpr ⟨v, rfl⟩

/-- Primal-dual Λ-weighted squared distance `(c_p / 2) ‖xStar - x‖² + (c_d / 2) ‖vStar - v‖²`. -/
def pdWeightedNormSq (c_p c_d : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  c_p / 2 * ‖xStar - x‖ ^ 2 + c_d / 2 * ‖vStar - v‖ ^ 2

theorem pdWeightedNormSq_def (c_p c_d : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) : pdWeightedNormSq c_p c_d xStar vStar = fun x v ↦
      c_p / 2 * ‖xStar - x‖ ^ 2 + c_d / 2 * ‖vStar - v‖ ^ 2 := by rfl

@[simp, grind =] theorem pdWeightedNormSq_apply (c_p c_d : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    pdWeightedNormSq c_p c_d xStar vStar x v =
      c_p / 2 * ‖xStar - x‖ ^ 2 + c_d / 2 * ‖vStar - v‖ ^ 2 := by rfl

theorem pdWeightedNormSq_nonneg {c_p c_d : ℝ} (hp : 0 ≤ c_p) (hd : 0 ≤ c_d)
    (xStar : EuclideanSpace ℝ (Fin n)) (vStar : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ pdWeightedNormSq c_p c_d xStar vStar x v := by rw [pdWeightedNormSq_apply]; positivity

theorem pdWeightedNormSq_symm (c_p c_d : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    pdWeightedNormSq c_p c_d x v xStar vStar = pdWeightedNormSq c_p c_d xStar vStar x v := by
  simp only [pdWeightedNormSq_apply, norm_sub_rev]

variable {f} in
private lemma hasFDerivAt_innerSL_gradient {x : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ f x) : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  have hg := hd.hasGradientAt.hasFDerivAt
  have heq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = innerSL ℝ (gradient f x) := by ext y; simp
  rwa [heq] at hg

variable {f} in
private lemma mem_subdifferential_coe_iff_eq_gradient {x g : EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Set.univ f) (hd : DifferentiableAt ℝ f x) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (f z : EReal)) x ↔ g = gradient f x := by
  have hdf := hasFDerivAt_innerSL_gradient hd
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun hg ↦ ?_, fun hEq z ↦ ?_⟩
  · refine ext_inner_right ℝ fun v ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪g, v⟫
    have hloc : IsLocalMin ψ 0 := Filter.Eventually.of_forall fun t ↦ by
      have hstep := hg (x + t • v)
      simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero, add_sub_cancel_left,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_comm v g] at hstep ⊢
      linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (gradient f x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hdf
    have hdψ : HasDerivAt ψ (⟪gradient f x, v⟫ - ⟪g, v⟫) 0 := by
      simpa [ψ, Function.comp_def, one_mul] using
        (hf0.comp_hasDerivAt (0 : ℝ) hpath).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪g, v⟫)
    linarith [hloc.hasDerivAt_eq_zero hdψ]
  · rw [hEq, innerₗ_apply_apply, real_inner_comm]
    exact hf.add_inner_le_of_hasFDerivAt hdf z

/-- Global `β`-smoothness (`β > 0`, differentiability, and `β`-Lipschitz `gradient f`). -/
def IsBetaSmooth (β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < β ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

theorem isBetaSmooth_def (β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBetaSmooth β f ↔
      0 < β ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ := by rfl

variable {f} in
@[simp, grind =] theorem isBetaSmooth_iff {β : ℝ} :
    IsBetaSmooth β f ↔
      0 < β ∧ Differentiable ℝ f ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖ := by rfl

variable {f} in
/-- Bridge from `IsBetaSmooth β f` to `TauCeti.HasLipschitzGrad β f (gradient f)`. -/
theorem IsBetaSmooth.hasLipschitzGrad {β : ℝ} (hs : IsBetaSmooth β f) :
    TauCeti.HasLipschitzGrad β f (gradient f) :=
  ⟨hs.1.le, fun x ↦ hasFDerivAt_innerSL_gradient (hs.2.1 x), hs.2.2⟩

variable {f} in
/-- For differentiable `f`, `StrongConvexOn Set.univ μ f` holds iff `gradient f` is `μ`-strongly
monotone. -/
theorem strongConvexOn_univ_iff_gradient_mono {μ : ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y, μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
  refine ⟨fun hsc x y ↦ ?_, fun hmono ↦ ?_⟩
  · have hxy := hsc.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_gradient (hf x)) y
    have hyx := hsc.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_gradient (hf y)) x
    rw [norm_sub_rev] at hxy
    have hinner : ⟪gradient f x - gradient f y, x - y⟫ =
        -⟪gradient f x, y - x⟫ - ⟪gradient f y, x - y⟫ := by
      rw [inner_sub_left, ← inner_neg_right, neg_sub]
    linarith
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    let v := x - y
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • v
    let φ : ℝ → ℝ := fun t ↦ f (γ t) - μ / 2 * ‖γ t‖ ^ 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (⟪gradient f (γ t), v⟫ - μ * (⟪y, v⟫ + t * ‖v‖ ^ 2)) t := fun t ↦ by
      have hγ : HasDerivAt γ v t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add y
      have hfγ : HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), v⟫ t := by
        simpa [Function.comp_def] using
          (hasFDerivAt_innerSL_gradient (hf (γ t))).comp_hasDerivAt t hγ
      have hquad_eq : (fun s : ℝ ↦ μ / 2 * ‖γ s‖ ^ 2) =
          fun s ↦ μ / 2 * ((‖y‖ ^ 2 + 2 * s * ⟪y, v⟫) + (s * s) * ‖v‖ ^ 2) := by
        ext s; simp only [γ, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]; ring
      have hquad : HasDerivAt (fun s : ℝ ↦ μ / 2 * ‖γ s‖ ^ 2)
          (μ * (⟪y, v⟫ + t * ‖v‖ ^ 2)) t := by
        rw [hquad_eq]
        have h1 : HasDerivAt (fun s : ℝ ↦ ‖y‖ ^ 2 + 2 * s * ⟪y, v⟫) (2 * ⟪y, v⟫) t := by
          simpa [mul_assoc] using
            (((hasDerivAt_id' t).const_mul (2 : ℝ)).mul_const ⟪y, v⟫).const_add (‖y‖ ^ 2)
        have h2 : HasDerivAt (fun s : ℝ ↦ s * s * ‖v‖ ^ 2) (2 * t * ‖v‖ ^ 2) t := by
          have hss : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
            (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
          convert hss.mul_const (‖v‖ ^ 2) using 1; ring
        convert (h1.fun_add h2).const_mul (μ / 2) using 1; ring
      exact hfγ.fun_sub hquad
    have hφ_mono : Monotone (deriv φ) := fun s t hst ↦ by
      rw [(hφ_deriv s).deriv, (hφ_deriv t).deriv]
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · have hδ : 0 < t - s := sub_pos.mpr hlt
        have hm := hmono (γ t) (γ s)
        rw [show γ t - γ s = (t - s) • v by simp [γ, sub_smul], norm_smul,
          Real.norm_of_nonneg hδ.le, mul_pow, real_inner_smul_right, inner_sub_left] at hm
        have hdiv : μ * ((t - s) * ‖v‖ ^ 2) ≤
            ⟪gradient f (γ t), v⟫ - ⟪gradient f (γ s), v⟫ :=
          le_of_mul_le_mul_left (by nlinarith) hδ
        linarith
    have hconv := hφ_mono.convexOn_univ_of_deriv (fun t ↦ (hφ_deriv t).differentiableAt)
    have hstep := hconv.2 (mem_univ (1 : ℝ)) (mem_univ (0 : ℝ)) ha hb hab
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hstep
    have hγa : γ a = a • x + b • y := by
      have hb' : b = 1 - a := by linarith
      simp [γ, v, hb', smul_sub, sub_smul]; abel
    simpa only [φ, hγa, show γ 1 = x by simp [γ, v], show γ 0 = y by simp [γ]] using hstep

variable {f} in
/-- Subgradient monotonicity characterization of `μ`-strong convexity for convex differentiable
functions on Euclidean space. -/
theorem strongConvexOn_univ_iff_subgradient_mono {μ : ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y g_x g_y,
        g_x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (f z : EReal)) x →
        g_y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (f z : EReal)) y →
        μ * ‖x - y‖ ^ 2 ≤ ⟪g_x - g_y, x - y⟫ := by
  rw [strongConvexOn_univ_iff_gradient_mono hf_diff]
  refine ⟨fun hm x y g_x g_y hgx hgy ↦ ?_, fun hm x y ↦ hm x y (gradient f x) (gradient f y)
    ((mem_subdifferential_coe_iff_eq_gradient hf_conv (hf_diff x)).mpr rfl)
    ((mem_subdifferential_coe_iff_eq_gradient hf_conv (hf_diff y)).mpr rfl)⟩
  rw [(mem_subdifferential_coe_iff_eq_gradient hf_conv (hf_diff x)).mp hgx,
    (mem_subdifferential_coe_iff_eq_gradient hf_conv (hf_diff y)).mp hgy]
  exact hm x y

end ProblemAndGeometry

/-! ### 2. Dual ascent, method of multipliers, and primal-dual bundle update predicates -/

section Algorithms

variable {m n : ℕ} (f fHat : EuclideanSpace ℝ (Fin n) → ℝ)
  (fHatSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EReal)
  (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Primal bundle update in BDA minimizing `L(fHat, h; x, vk) + (c_p / 2) ‖x - xk‖²`. -/
def IsBDAPrimalStep (c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (vk : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun x ↦ lagrangian fHat h A b x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
    Set.univ xNext

theorem isBDAPrimalStep_def (c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsBDAPrimalStep fHat h A b c_p xk vk xNext ↔
      IsMinOn (fun x ↦ lagrangian fHat h A b x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext := by rfl

variable {fHat h A b} in
@[simp, grind =] theorem isBDAPrimalStep_iff {c_p : ℝ} {xk xNext : EuclideanSpace ℝ (Fin n)}
    {vk : EuclideanSpace ℝ (Fin m)} :
    IsBDAPrimalStep fHat h A b c_p xk vk xNext ↔
      IsMinOn (fun x ↦ lagrangian fHat h A b x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext := by rfl

/-- Primal bundle update in BMM minimizing `L_ρ(fHat, h; x, vk) + (c_p / 2) ‖x - xk‖²`. -/
def IsBMMPrimalStep (ρ c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (vk : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun x ↦ augLagrangian fHat h A b ρ x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
    Set.univ xNext

theorem isBMMPrimalStep_def (ρ c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsBMMPrimalStep fHat h A b ρ c_p xk vk xNext ↔
      IsMinOn (fun x ↦ augLagrangian fHat h A b ρ x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext := by rfl

variable {fHat h A b} in
@[simp, grind =] theorem isBMMPrimalStep_iff {ρ c_p : ℝ} {xk xNext : EuclideanSpace ℝ (Fin n)}
    {vk : EuclideanSpace ℝ (Fin m)} :
    IsBMMPrimalStep fHat h A b ρ c_p xk vk xNext ↔
      IsMinOn (fun x ↦ augLagrangian fHat h A b ρ x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal))
        Set.univ xNext := by rfl

/-- Exact primal update in dual ascent minimizing `L(f, h; x, vk)`. -/
def IsDAPrimalStep (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun x ↦ lagrangian f h A b x vk) Set.univ xNext

theorem isDAPrimalStep_def (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsDAPrimalStep f h A b vk xNext ↔
      IsMinOn (fun x ↦ lagrangian f h A b x vk) Set.univ xNext := by rfl

variable {f h A b} in
@[simp, grind =] theorem isDAPrimalStep_iff {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} :
    IsDAPrimalStep f h A b vk xNext ↔
      IsMinOn (fun x ↦ lagrangian f h A b x vk) Set.univ xNext := by rfl

theorem isBDAPrimalStep_zero_iff (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsBDAPrimalStep f h A b 0 xk vk xNext ↔ IsDAPrimalStep f h A b vk xNext := by simp

variable {f h A b} in
/-- At an exact DA primal step `xNext`, `dualFunc f h A b vk = lagrangian f h A b xNext vk`. -/
theorem IsDAPrimalStep.dualFunc_eq {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} (hx : IsDAPrimalStep f h A b vk xNext) :
    dualFunc f h A b vk = lagrangian f h A b xNext vk :=
  le_antisymm (dualFunc_le_lagrangian f h A b xNext vk)
    (by rw [dualFunc_apply]; exact le_iInf fun x ↦ isDAPrimalStep_iff.mp hx (mem_univ x))

/-- Exact primal update in the method of multipliers minimizing `L_ρ(f, h; x, vk)`. -/
def IsMMPrimalStep (ρ : ℝ) (vk : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsMinOn (fun x ↦ augLagrangian f h A b ρ x vk) Set.univ xNext

theorem isMMPrimalStep_def (ρ : ℝ) (vk : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) :
    IsMMPrimalStep f h A b ρ vk xNext ↔
      IsMinOn (fun x ↦ augLagrangian f h A b ρ x vk) Set.univ xNext := by rfl

variable {f h A b} in
@[simp, grind =] theorem isMMPrimalStep_iff {ρ : ℝ} {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} :
    IsMMPrimalStep f h A b ρ vk xNext ↔
      IsMinOn (fun x ↦ augLagrangian f h A b ρ x vk) Set.univ xNext := by rfl

theorem isBMMPrimalStep_zero_cp_iff (ρ : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (xNext : EuclideanSpace ℝ (Fin n)) :
    IsBMMPrimalStep f h A b ρ 0 xk vk xNext ↔ IsMMPrimalStep f h A b ρ vk xNext := by simp

variable {f h A b} in
/-- At an exact MM primal step `xNext`,
`augDualFunc f h A b ρ vk = augLagrangian f h A b ρ xNext vk`. -/
theorem IsMMPrimalStep.augDualFunc_eq {ρ : ℝ} {vk : EuclideanSpace ℝ (Fin m)}
    {xNext : EuclideanSpace ℝ (Fin n)} (hx : IsMMPrimalStep f h A b ρ vk xNext) :
    augDualFunc f h A b ρ vk = augLagrangian f h A b ρ xNext vk :=
  le_antisymm (augDualFunc_le_augLagrangian f h A b ρ xNext vk)
    (by rw [augDualFunc_apply]; exact le_iInf fun x ↦ isMMPrimalStep_iff.mp hx (mem_univ x))

/-- Dual bundle update minimizing `-qHat v + (c_d / 2) ‖v - vk‖²`. -/
def IsBDADualStep (qHat : EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (vk vNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (fun v ↦ -qHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext

theorem isBDADualStep_def (qHat : EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (vk vNext : EuclideanSpace ℝ (Fin m)) : IsBDADualStep qHat c_d vk vNext ↔
      IsMinOn (fun v ↦ -qHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext := by rfl

@[simp, grind =] theorem isBDADualStep_iff {qHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    {vk vNext : EuclideanSpace ℝ (Fin m)} : IsBDADualStep qHat c_d vk vNext ↔
      IsMinOn (fun v ↦ -qHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext := by rfl

/-- Dual bundle update in BMM minimizing `-qRhoHat v + (c_d / 2) ‖v - vk‖²`. -/
def IsBMMDualStep (qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (vk vNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (fun v ↦ -qRhoHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext

theorem isBMMDualStep_def (qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (vk vNext : EuclideanSpace ℝ (Fin m)) : IsBMMDualStep qRhoHat c_d vk vNext ↔
      IsMinOn (fun v ↦ -qRhoHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext := by rfl

@[simp, grind =] theorem isBMMDualStep_iff {qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    {vk vNext : EuclideanSpace ℝ (Fin m)} : IsBMMDualStep qRhoHat c_d vk vNext ↔
      IsMinOn (fun v ↦ -qRhoHat v + c_d / 2 * ‖v - vk‖ ^ 2) Set.univ vNext := by rfl

/-- Proximal-linear dual step equivalence: for `0 < c_d` and affine dual surrogate
`qHat v = q0 + ⟪g, v - vk⟫`, minimizing `-qHat v + (c_d / 2) ‖v - vk‖²` is equivalent to the
explicit ascent step `vNext = vk + c_d⁻¹ • g`. -/
theorem isBDADualStep_affine_iff {c_d : ℝ} (hcd : 0 < c_d) (q0 : ℝ)
    (g vk vNext : EuclideanSpace ℝ (Fin m)) :
    IsBDADualStep (fun v ↦ q0 + ⟪g, v - vk⟫) c_d vk vNext ↔ vNext = vk + c_d⁻¹ • g := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin m),
      -(q0 + ⟪g, v - vk⟫) + c_d / 2 * ‖v - vk‖ ^ 2 =
        (-q0 - ‖g‖ ^ 2 / (2 * c_d)) + c_d / 2 * ‖v - (vk + c_d⁻¹ • g)‖ ^ 2 := fun v ↦ by
    have hn : ‖(v - vk) - c_d⁻¹ • g‖ ^ 2 =
        ‖v - vk‖ ^ 2 - 2 * c_d⁻¹ * ⟪g, v - vk⟫ + (c_d⁻¹) ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hcd.le), mul_pow]; ring
    rw [sub_add_eq_sub_sub v vk _, hn]; have hne : c_d ≠ 0 := hcd.ne'; field_simp [hne]; ring
  rw [isBDADualStep_iff, isMinOn_univ_iff]; simp_rw [hsq]
  refine ⟨fun hmin ↦ ?_, fun hEq v ↦ ?_⟩
  · have hle := hmin (vk + c_d⁻¹ • g)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hle
    have h0 : ‖vNext - (vk + c_d⁻¹ • g)‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (half_pos hcd)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  · simp only [hEq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    linarith [show 0 ≤ c_d / 2 * ‖v - (vk + c_d⁻¹ • g)‖ ^ 2 by positivity]

/-- Dual ascent iterate sequence predicate. -/
def IsDASeq (α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧
    v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b)

theorem isDASeq_def (α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : IsDASeq f h A b α x v ↔
      ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧
        v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

variable {f h A b} in
@[simp, grind =] theorem isDASeq_iff {α : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} : IsDASeq f h A b α x v ↔
      ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧
        v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

/-- Method of multipliers iterate sequence predicate. -/
def IsMMSeq (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
    v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b)

theorem isMMSeq_def (ρ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : IsMMSeq f h A b ρ x v ↔
      ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
        v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

variable {f h A b} in
@[simp, grind =] theorem isMMSeq_iff {ρ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} : IsMMSeq f h A b ρ x v ↔
      ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
        v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

/-- Bundle dual ascent (BDA) iterate sequence predicate. -/
def IsBDASeq (qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (c_p c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
    IsBDADualStep (qHat k) c_d (v k) (v (k + 1))

theorem isBDASeq_def (qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (c_p c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsBDASeq fHatSeq h A b qHat c_p c_d x v ↔
      ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
        IsBDADualStep (qHat k) c_d (v k) (v (k + 1)) := by rfl

variable {fHatSeq h A b} in
@[simp, grind =] theorem isBDASeq_iff {qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {c_p c_d : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsBDASeq fHatSeq h A b qHat c_p c_d x v ↔
      ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
        IsBDADualStep (qHat k) c_d (v k) (v (k + 1)) := by rfl

/-- Primal-bundle dual ascent (BDA-P) iterate sequence predicate. -/
def IsBDAPSeq (c_p α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
    v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b)

theorem isBDAPSeq_def (c_p α : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : IsBDAPSeq fHatSeq h A b c_p α x v ↔
      ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
        v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

variable {fHatSeq h A b} in
@[simp, grind =] theorem isBDAPSeq_iff {c_p α : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} : IsBDAPSeq fHatSeq h A b c_p α x v ↔
      ∀ k, IsBDAPrimalStep (fHatSeq k) h A b c_p (x k) (v k) (x (k + 1)) ∧
        v (k + 1) = v k + α • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

/-- Dual-bundle dual ascent (BDA-D) iterate sequence predicate. -/
def IsBDADSeq (qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧ IsBDADualStep (qHat k) c_d (v k) (v (k + 1))

theorem isBDADSeq_def (qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsBDADSeq f h A b qHat c_d x v ↔
      ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧
        IsBDADualStep (qHat k) c_d (v k) (v (k + 1)) := by rfl

variable {f h A b} in
@[simp, grind =] theorem isBDADSeq_iff {qHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {c_d : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsBDADSeq f h A b qHat c_d x v ↔
      ∀ k, IsDAPrimalStep f h A b (v k) (x (k + 1)) ∧
        IsBDADualStep (qHat k) c_d (v k) (v (k + 1)) := by rfl

/-- Bundle method of multipliers (BMM) iterate sequence predicate. -/
def IsBMMSeq (qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (ρ c_p c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
    IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1))

theorem isBMMSeq_def (qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (ρ c_p c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsBMMSeq fHatSeq h A b qRhoHat ρ c_p c_d x v ↔
      ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
        IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1)) := by rfl

variable {fHatSeq h A b} in
@[simp, grind =] theorem isBMMSeq_iff {qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {ρ c_p c_d : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsBMMSeq fHatSeq h A b qRhoHat ρ c_p c_d x v ↔
      ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
        IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1)) := by rfl

/-- Primal-bundle method of multipliers (BMM-P) iterate sequence predicate. -/
def IsBMMPSeq (ρ c_p : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
    v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b)

theorem isBMMPSeq_def (ρ c_p : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (v : ℕ → EuclideanSpace ℝ (Fin m)) : IsBMMPSeq fHatSeq h A b ρ c_p x v ↔
      ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
        v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

variable {fHatSeq h A b} in
@[simp, grind =] theorem isBMMPSeq_iff {ρ c_p : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : ℕ → EuclideanSpace ℝ (Fin m)} : IsBMMPSeq fHatSeq h A b ρ c_p x v ↔
      ∀ k, IsBMMPrimalStep (fHatSeq k) h A b ρ c_p (x k) (v k) (x (k + 1)) ∧
        v (k + 1) = v k + ρ • (A.toEuclideanLin (x (k + 1)) - b) := by rfl

/-- Dual-bundle method of multipliers (BMM-D) iterate sequence predicate. -/
def IsBMMDSeq (qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (ρ c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
    IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1))

theorem isBMMDSeq_def (qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (ρ c_d : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (v : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsBMMDSeq f h A b qRhoHat ρ c_d x v ↔
      ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
        IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1)) := by rfl

variable {f h A b} in
@[simp, grind =] theorem isBMMDSeq_iff {qRhoHat : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {ρ c_d : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {v : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsBMMDSeq f h A b qRhoHat ρ c_d x v ↔
      ∀ k, IsMMPrimalStep f h A b ρ (v k) (x (k + 1)) ∧
        IsBDADualStep (qRhoHat k) c_d (v k) (v (k + 1)) := by rfl

end Algorithms

end Papers.arxiv_2511_14069
