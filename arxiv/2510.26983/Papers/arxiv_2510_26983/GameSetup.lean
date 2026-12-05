module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Rossella Foglia, Francesco Sergio
   Pisani, Vittorio Colao, "Limited-Memory LRSGA: An Iterative Method for Computing Nash
   Equilibria in Competitive Optimization Problems", arXiv:2510.26983,
   https://arxiv.org/abs/2510.26983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BroydenTwoLoop
public import PaperLib.Optimization.GameTheory.SymplecticGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Competitive Optimization Setup, Game Differential Calculus, and LRSGA Iterations

Formalization of the mathematical framework, first- and second-order Nash equilibrium conditions,
symplectic gradient adjustment (SGA), full and mixed-block Broyden LRSGA updates, and
regularized LRSGA iterations from Foglia, Pisani, and Colao (`arXiv:2510.26983`).

## Main declarations

* **Joint Euclidean space & coordinate splitting**: `splitLeft`, `splitRight`, `joinVec`,
  `splitLeft_joinVec`, `splitRight_joinVec`, `joinVec_splitLeft_splitRight`, `norm_sq_joinVec`,
  `norm_splitLeft_le`, `norm_splitRight_le`, `splitLeftCLM`, `splitRightCLM`, `joinLeftCLM`,
  `joinRightCLM`, `productSet`.
* **Competitive optimization & Nash equilibria**: `IsCompetitiveNashEq`, `IsCompetitiveNashEq_def`,
  `IsCompetitiveNashEq_iff`.
* **Game gradient, game Hessian, and equilibrium conditions**: `partialX`, `partialY`,
  `gameGrad`, `gameHessian`, `gameSymPart`, `gameSkewPart`, `gameSymPart_add_gameSkewPart`,
  `hessianXX`, `hessianXY`, `hessianYX`, `hessianYY`, `gameGrad_eq_zero_of_interior_nash`,
  `posSemidef_hessianXX_of_interior_nash`, `posSemidef_hessianYY_of_interior_nash`,
  `gameSkewPart_eq_blockSkewFin`.
* **SGA, full Broyden LRSGA, mixed-block equivalence, and regularized LRSGA**: `sgaStep`,
  `blockLeft`, `blockRight`, `broydenMuStep`, `broydenNuStep`, `blockRight_broydenMuStep_eq`,
  `blockLeft_broydenNuStep_eq`, `lrsgaSkewMatrix`, `lrsgaStep`, `regBlockMStep`, `regBlockNStep`,
  `lrsgaRegStep`, `lrsgaRegSeq`, `lrsgaPrecond_mulVec_gameGrad_eq_zero_iff`,
  `lrsgaStep_eq_self_iff`.

## Source correspondence

Anchored to `Chapters/LRSGAspiegazione.tex` and `Chapters/limited_katherine.tex`:
* `\label{problemacomp}`: `IsCompetitiveNashEq`.
* `\label{equiHess1NE}`: `gameGrad_eq_zero_of_interior_nash`,
  `posSemidef_hessianXX_of_interior_nash`, `posSemidef_hessianYY_of_interior_nash`.
* `\label{SGA}`: `sgaStep`, `gameSkewPart_eq_blockSkewFin`.
* `\label{eq:mu-nu-interif}`, `\label{eq:mu-nu-interig}`: `broydenMuStep`, `broydenNuStep`.
* `\label{lrsga-alpha}`, `\label{alphak}`: `lrsgaStep`, `lrsgaSkewMatrix`.
* `\label{mu-nu}`: `blockRight_broydenMuStep_eq`, `blockLeft_broydenNuStep_eq`.
* `\label{iterazconeps}`, `\label{alg:LRSGA}`: `regBlockMStep`,
  `regBlockNStep`, `lrsgaSkewMatrix`, `lrsgaRegStep`, `lrsgaRegSeq`,
  `lrsgaPrecond_mulVec_gameGrad_eq_zero_iff`, `lrsgaStep_eq_self_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_26983

section JointEuclideanSpace

/-- Left coordinate projection `w ↦ x` from `EuclideanSpace ℝ (Fin (m + n))` to
`EuclideanSpace ℝ (Fin m)`. -/
def splitLeft {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ w (Fin.castAdd n i))

/-- Right coordinate projection `w ↦ y` from `EuclideanSpace ℝ (Fin (m + n))` to
`EuclideanSpace ℝ (Fin n)`. -/
def splitRight {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ w (Fin.natAdd m j))

/-- Joint strategy concatenation `(x, y) ↦ w` into `EuclideanSpace ℝ (Fin (m + n))`. -/
def joinVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

/-- Definitional unfolding of `splitLeft`. -/
theorem splitLeft_def {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitLeft w = WithLp.toLp 2 (fun i ↦ w (Fin.castAdd n i)) := rfl

/-- Definitional unfolding of `splitRight`. -/
theorem splitRight_def {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitRight w = WithLp.toLp 2 (fun j ↦ w (Fin.natAdd m j)) := rfl

/-- Definitional unfolding of `joinVec`. -/
theorem joinVec_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    joinVec x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := rfl

/-- Coordinate evaluation of `splitLeft`. -/
@[simp, grind =]
theorem splitLeft_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) (i : Fin m) :
    splitLeft w i = w (Fin.castAdd n i) := rfl

/-- Coordinate evaluation of `splitRight`. -/
@[simp, grind =]
theorem splitRight_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) (j : Fin n) :
    splitRight w j = w (Fin.natAdd m j) := rfl

/-- Left-block coordinate evaluation of `joinVec`. -/
@[simp, grind =]
theorem joinVec_castAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    joinVec x y (Fin.castAdd n i) = x i := by
  simp [joinVec_def]

/-- Right-block coordinate evaluation of `joinVec`. -/
@[simp, grind =]
theorem joinVec_natAdd {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    joinVec x y (Fin.natAdd m j) = y j := by
  simp [joinVec_def]

/-- Left projection of `joinVec x y` recovers `x`. -/
@[simp, grind =]
theorem splitLeft_joinVec {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    splitLeft (joinVec x y) = x := by
  ext i
  simp

/-- Right projection of `joinVec x y` recovers `y`. -/
@[simp, grind =]
theorem splitRight_joinVec {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    splitRight (joinVec x y) = y := by
  ext j
  simp

/-- Recombining `splitLeft w` and `splitRight w` recovers `w`. -/
@[simp, grind =]
theorem joinVec_splitLeft_splitRight {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    joinVec (splitLeft w) (splitRight w) = w := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Injectivity of `joinVec`. -/
theorem joinVec_inj {m n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin m)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} :
    joinVec x₁ y₁ = joinVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg splitLeft h
  · simpa using congrArg splitRight h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `joinVec` of zero vectors is zero. -/
@[simp]
theorem joinVec_zero (m n : ℕ) :
    joinVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Addition distributes over `joinVec`. -/
@[simp]
theorem joinVec_add {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    joinVec x₁ y₁ + joinVec x₂ y₂ = joinVec (x₁ + x₂) (y₁ + y₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Subtraction distributes over `joinVec`. -/
@[simp]
theorem joinVec_sub {m n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    joinVec x₁ y₁ - joinVec x₂ y₂ = joinVec (x₁ - x₂) (y₁ - y₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Scalar multiplication distributes over `joinVec`. -/
@[simp]
theorem joinVec_smul {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    c • joinVec x y = joinVec (c • x) (c • y) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Pythagorean decomposition of the squared Euclidean norm on `joinVec x y`. -/
@[simp]
theorem norm_sq_joinVec {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖joinVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp

/-- Pythagorean decomposition of the squared Euclidean norm on `w`. -/
theorem norm_sq_splitLeft_add_splitRight {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    ‖splitLeft w‖ ^ 2 + ‖splitRight w‖ ^ 2 = ‖w‖ ^ 2 := by
  conv_rhs => rw [← joinVec_splitLeft_splitRight w, norm_sq_joinVec]

/-- Left coordinate projection is non-expansive. -/
@[simp]
theorem norm_splitLeft_le {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    ‖splitLeft w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sq_splitLeft_add_splitRight w
  linarith [sq_nonneg ‖splitRight w‖]

/-- Right coordinate projection is non-expansive. -/
@[simp]
theorem norm_splitRight_le {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    ‖splitRight w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := norm_sq_splitLeft_add_splitRight w
  linarith [sq_nonneg ‖splitLeft w‖]

/-- Left coordinate projection as a continuous linear map. -/
noncomputable def splitLeftCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    ({ toFun := splitLeft, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (m + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    1 (fun w ↦ by rw [one_mul]; exact norm_splitLeft_le (m := m) (n := n) w)

/-- Right coordinate projection as a continuous linear map. -/
noncomputable def splitRightCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    ({ toFun := splitRight, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (m + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    1 (fun w ↦ by rw [one_mul]; exact norm_splitRight_le (m := m) (n := n) w)

/-- Left injection `x ↦ (x, 0)` as a continuous linear map. -/
noncomputable def joinLeftCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ joinVec x 0
      map_add' := fun x₁ x₂ ↦ by simp
      map_smul' := fun c x ↦ by simp }
    1 (fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simp))

/-- Right injection `y ↦ (0, y)` as a continuous linear map. -/
noncomputable def joinRightCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ joinVec 0 y
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun c y ↦ by simp }
    1 (fun y ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by simp))

/-- Evaluation of `splitLeftCLM`. -/
@[simp]
theorem splitLeftCLM_apply (m n : ℕ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitLeftCLM m n w = splitLeft w := rfl

/-- Evaluation of `splitRightCLM`. -/
@[simp]
theorem splitRightCLM_apply (m n : ℕ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitRightCLM m n w = splitRight w := rfl

/-- Evaluation of `joinLeftCLM`. -/
@[simp]
theorem joinLeftCLM_apply (m n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    joinLeftCLM m n x = joinVec x 0 := rfl

/-- Evaluation of `joinRightCLM`. -/
@[simp]
theorem joinRightCLM_apply (m n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    joinRightCLM m n y = joinVec 0 y := rfl

/-- Decomposition of `joinVec x y` into left and right continuous linear injections. -/
theorem joinVec_eq_joinLeftCLM_add_joinRightCLM {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    joinVec x y = joinLeftCLM m n x + joinRightCLM m n y := by
  simp

/-- `joinLeftCLM` maps standard basis vectors to the leading block of standard basis vectors. -/
theorem joinLeftCLM_basisFun (m n : ℕ) (i : Fin m) :
    joinLeftCLM m n (EuclideanSpace.basisFun (Fin m) ℝ i) =
      EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i) := by
  classical
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · simp [EuclideanSpace.basisFun_apply, Fin.castAdd_inj]
  · have hne : Fin.natAdd m j' ≠ Fin.castAdd n i := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    simp [EuclideanSpace.basisFun_apply, hne]

/-- `joinRightCLM` maps standard basis vectors to the trailing block of standard basis vectors. -/
theorem joinRightCLM_basisFun (m n : ℕ) (j : Fin n) :
    joinRightCLM m n (EuclideanSpace.basisFun (Fin n) ℝ j) =
      EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j) := by
  classical
  ext k
  refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · have hne : Fin.castAdd n i' ≠ Fin.natAdd m j := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp [EuclideanSpace.basisFun_apply, hne]
  · simp [EuclideanSpace.basisFun_apply, Fin.natAdd_inj]

/-- Cartesian product `X × Y` embedded into `EuclideanSpace ℝ (Fin (m + n))`. -/
def productSet {m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (Y : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {w | splitLeft w ∈ X ∧ splitRight w ∈ Y}

/-- Definitional unfolding of `productSet`. -/
theorem productSet_def {m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (Y : Set (EuclideanSpace ℝ (Fin n))) :
    productSet X Y = {w | splitLeft w ∈ X ∧ splitRight w ∈ Y} := rfl

/-- Membership characterization for `productSet`. -/
@[simp]
theorem mem_productSet {m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (Y : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin (m + n))) :
    w ∈ productSet X Y ↔ splitLeft w ∈ X ∧ splitRight w ∈ Y := Iff.rfl

/-- Membership of `joinVec x y` in `productSet X Y`. -/
theorem joinVec_mem_productSet {m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (Y : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    joinVec x y ∈ productSet X Y ↔ x ∈ X ∧ y ∈ Y := by
  simp

end JointEuclideanSpace

section CompetitiveNash

/-- Two-player competitive optimization Nash equilibrium `(xStar, yStar) ∈ X × Y` where
`xStar` minimizes `f (·, yStar)` over `X` and `yStar` minimizes `g (xStar, ·)` over `Y`. -/
def IsCompetitiveNashEq {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ X ∧ yStar ∈ Y ∧
    (∀ x ∈ X, f (joinVec xStar yStar) ≤ f (joinVec x yStar)) ∧
    (∀ y ∈ Y, g (joinVec xStar yStar) ≤ g (joinVec xStar y))

/-- Definitional unfolding of `IsCompetitiveNashEq`. -/
theorem IsCompetitiveNashEq_def {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    IsCompetitiveNashEq X Y f g xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧
        (∀ x ∈ X, f (joinVec xStar yStar) ≤ f (joinVec x yStar)) ∧
        (∀ y ∈ Y, g (joinVec xStar yStar) ≤ g (joinVec xStar y)) :=
  Iff.rfl

/-- Characterization of `IsCompetitiveNashEq`. -/
theorem IsCompetitiveNashEq_iff {m n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin m)) (yStar : EuclideanSpace ℝ (Fin n)) :
    IsCompetitiveNashEq X Y f g xStar yStar ↔
      xStar ∈ X ∧ yStar ∈ Y ∧
        (∀ x ∈ X, f (joinVec xStar yStar) ≤ f (joinVec x yStar)) ∧
        (∀ y ∈ Y, g (joinVec xStar yStar) ≤ g (joinVec xStar y)) :=
  Iff.rfl

end CompetitiveNash

section GameCalculusAndNecessaryConditions

/-- Partial gradient `∂ₓ f(w)` of Player 1's objective with respect to `x`. -/
noncomputable def partialX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ f w (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))

/-- Partial gradient `∂_y g(w)` of Player 2's objective with respect to `y`. -/
noncomputable def partialY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ g w (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))

/-- Simultaneous game gradient `F(w) = (∂ₓ f(w), ∂_y g(w))`. -/
noncomputable def gameGrad {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  joinVec (WithLp.toLp 2 (partialX f w)) (WithLp.toLp 2 (partialY g w))

/-- Game Jacobian (game Hessian) `H(w) = DF(w)` in the standard Euclidean basis. -/
noncomputable def gameHessian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
    (fderiv ℝ (gameGrad f g) w : _ →ₗ[ℝ] _)

/-- Symmetric part `S(w) = ½(H(w) + H(w)ᵀ)` of the game Hessian. -/
noncomputable def gameSymPart {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  GameTheory.symPart (gameHessian f g w)

/-- Antisymmetric part `A(w) = ½(H(w) - H(w)ᵀ)` of the game Hessian. -/
noncomputable def gameSkewPart {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  GameTheory.skewPart (gameHessian f g w)

/-- Own-variable Hessian block `∂²_{xx} f(w)` of Player 1's objective. -/
noncomputable def hessianXX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ f) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))

/-- Mixed second-derivative block `∂²_{xy} f(w)` of Player 1's objective. -/
noncomputable def hessianXY {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ f) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))

/-- Mixed second-derivative block `∂²_{yx} g(w)` of Player 2's objective. -/
noncomputable def hessianYX {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))

/-- Own-variable Hessian block `∂²_{yy} g(w)` of Player 2's objective. -/
noncomputable def hessianYY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    partialX f w =
      fun i ↦ fderiv ℝ f w (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)) := rfl

/-- Definitional unfolding of `partialY`. -/
theorem partialY_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    partialY g w =
      fun j ↦ fderiv ℝ g w (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)) := rfl

/-- Definitional unfolding of `gameGrad`. -/
theorem gameGrad_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gameGrad f g w = joinVec (WithLp.toLp 2 (partialX f w)) (WithLp.toLp 2 (partialY g w)) := rfl

/-- Left coordinate split of `gameGrad f g w` is `partialX f w`. -/
@[simp]
theorem splitLeft_gameGrad {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitLeft (gameGrad f g w) = WithLp.toLp 2 (partialX f w) := by
  simp [gameGrad_def]

/-- Right coordinate split of `gameGrad f g w` is `partialY g w`. -/
@[simp]
theorem splitRight_gameGrad {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitRight (gameGrad f g w) = WithLp.toLp 2 (partialY g w) := by
  simp [gameGrad_def]

/-- Definitional unfolding of `gameHessian`. -/
theorem gameHessian_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gameHessian f g w =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ).toBasis
        (fderiv ℝ (gameGrad f g) w : _ →ₗ[ℝ] _) := rfl

/-- Definitional unfolding of `gameSymPart`. -/
theorem gameSymPart_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gameSymPart f g w = GameTheory.symPart (gameHessian f g w) := rfl

/-- Definitional unfolding of `gameSkewPart`. -/
theorem gameSkewPart_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gameSkewPart f g w = GameTheory.skewPart (gameHessian f g w) := rfl

/-- Decomposition `S(w) + A(w) = H(w)` of the game Hessian into symmetric and skew parts. -/
theorem gameSymPart_add_gameSkewPart {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    gameSymPart f g w + gameSkewPart f g w = gameHessian f g w :=
  GameTheory.symPart_add_skewPart (gameHessian f g w)

/-- Entrywise evaluation of `hessianXX`. -/
@[simp, grind =]
theorem hessianXX_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) (i j : Fin m) :
    hessianXX f w i j = fderiv ℝ (fderiv ℝ f) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j)) := rfl

/-- Entrywise evaluation of `hessianXY`. -/
@[simp, grind =]
theorem hessianXY_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n)))
    (i : Fin m) (j : Fin n) :
    hessianXY f w i j = fderiv ℝ (fderiv ℝ f) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)) := rfl

/-- Entrywise evaluation of `hessianYX`. -/
@[simp, grind =]
theorem hessianYX_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n)))
    (i : Fin n) (j : Fin m) :
    hessianYX g w i j = fderiv ℝ (fderiv ℝ g) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j)) := rfl

/-- Entrywise evaluation of `hessianYY`. -/
@[simp, grind =]
theorem hessianYY_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) (i j : Fin n) :
    hessianYY g w i j = fderiv ℝ (fderiv ℝ g) w
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)) := rfl

/-- Symmetry of `hessianXX f w` when `f` is twice continuously differentiable at `w`. -/
theorem hessianXX_isSymm {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) :
    (hessianXX f w).IsSymm := by
  ext i j
  exact (hf.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))

/-- Symmetry of `hessianYY g w` when `g` is twice continuously differentiable at `w`. -/
theorem hessianYY_isSymm {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hg : ContDiffAt ℝ 2 g w) :
    (hessianYY g w).IsSymm := by
  ext i j
  exact (hg.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))

/-- First-order stationarity of `partialX` at an interior Nash equilibrium. -/
theorem partialX_eq_zero_of_interior_nash {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hf : DifferentiableAt ℝ f (joinVec xStar yStar)) :
    partialX f (joinVec xStar yStar) = 0 := by
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + n)) :=
    fun x ↦ joinLeftCLM m n x + joinVec 0 yStar
  have hψ_eq : ∀ x, ψ x = joinVec x yStar := fun x ↦ by simp [ψ]
  have hmin : IsLocalMin (f ∘ ψ) xStar := by
    have hmem : ψ ⁻¹' interior (productSet X Y) ∈ 𝓝 xStar :=
      ((joinLeftCLM m n).continuous.add continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [hψ_eq] using isOpen_interior.mem_nhds hw)
    filter_upwards [hmem] with x hx
    have hxX : x ∈ X :=
      ((joinVec_mem_productSet X Y x yStar).mp (hψ_eq x ▸ interior_subset hx)).1
    simpa [Function.comp_apply, hψ_eq] using hNE.2.2.1 x hxX
  have hfderiv_zero : fderiv ℝ (f ∘ ψ) xStar = 0 := hmin.fderiv_eq_zero
  have hf_at : HasFDerivAt f (fderiv ℝ f (joinVec xStar yStar)) (ψ xStar) := by
    simpa [hψ_eq] using hf.hasFDerivAt
  have hcomp : fderiv ℝ (f ∘ ψ) xStar =
      (fderiv ℝ f (joinVec xStar yStar)).comp (joinLeftCLM m n) :=
    (hf_at.comp xStar ((joinLeftCLM m n).hasFDerivAt.add_const (joinVec 0 yStar))).fderiv
  ext i
  have h0 : fderiv ℝ (f ∘ ψ) xStar (EuclideanSpace.basisFun (Fin m) ℝ i) = 0 := by
    rw [hfderiv_zero, zero_apply]
  rw [hcomp, ContinuousLinearMap.comp_apply, joinLeftCLM_basisFun] at h0
  exact h0

/-- First-order stationarity of `partialY` at an interior Nash equilibrium. -/
theorem partialY_eq_zero_of_interior_nash {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hg : DifferentiableAt ℝ g (joinVec xStar yStar)) :
    partialY g (joinVec xStar yStar) = 0 := by
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + n)) :=
    fun y ↦ joinVec xStar 0 + joinRightCLM m n y
  have hψ_eq : ∀ y, ψ y = joinVec xStar y := fun y ↦ by simp [ψ]
  have hmin : IsLocalMin (g ∘ ψ) yStar := by
    have hmem : ψ ⁻¹' interior (productSet X Y) ∈ 𝓝 yStar :=
      (continuous_const.add (joinRightCLM m n).continuous).continuousAt.preimage_mem_nhds
        (by simpa [hψ_eq] using isOpen_interior.mem_nhds hw)
    filter_upwards [hmem] with y hy
    have hyY : y ∈ Y :=
      ((joinVec_mem_productSet X Y xStar y).mp (hψ_eq y ▸ interior_subset hy)).2
    simpa [Function.comp_apply, hψ_eq] using hNE.2.2.2 y hyY
  have hgderiv_zero : fderiv ℝ (g ∘ ψ) yStar = 0 := hmin.fderiv_eq_zero
  have hg_at : HasFDerivAt g (fderiv ℝ g (joinVec xStar yStar)) (ψ yStar) := by
    simpa [hψ_eq] using hg.hasFDerivAt
  have hcomp : fderiv ℝ (g ∘ ψ) yStar =
      (fderiv ℝ g (joinVec xStar yStar)).comp (joinRightCLM m n) :=
    (hg_at.comp yStar ((joinRightCLM m n).hasFDerivAt.const_add (joinVec xStar 0))).fderiv
  ext j
  have h0 : fderiv ℝ (g ∘ ψ) yStar (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
    rw [hgderiv_zero, zero_apply]
  rw [hcomp, ContinuousLinearMap.comp_apply, joinRightCLM_basisFun] at h0
  exact h0

/-- First-order stationarity `F(w*) = 0` at an interior Nash equilibrium. -/
theorem gameGrad_eq_zero_of_interior_nash {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hf : DifferentiableAt ℝ f (joinVec xStar yStar))
    (hg : DifferentiableAt ℝ g (joinVec xStar yStar)) :
    gameGrad f g (joinVec xStar yStar) = 0 := by
  simp [gameGrad_def, partialX_eq_zero_of_interior_nash hNE hw hf,
    partialY_eq_zero_of_interior_nash hNE hw hg]

/-- First-order stationarity `F(w*) = 0` at an interior Nash equilibrium on an open domain `Ω`. -/
theorem gameGrad_eq_zero_of_interior_nash_on {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hΩ_open : IsOpen Ω) (hΩ : productSet X Y ⊆ Ω)
    (hf : DifferentiableOn ℝ f Ω) (hg : DifferentiableOn ℝ g Ω) :
    gameGrad f g (joinVec xStar yStar) = 0 := by
  have hwΩ : joinVec xStar yStar ∈ Ω := hΩ (interior_subset hw)
  exact gameGrad_eq_zero_of_interior_nash hNE hw
    (hf.differentiableAt (hΩ_open.mem_nhds hwΩ))
    (hg.differentiableAt (hΩ_open.mem_nhds hwΩ))

private lemma second_deriv_nonneg_of_isLocalMin {φ : ℝ → ℝ}
    (hmin : IsLocalMin φ 0) (hφ : ContDiffAt ℝ 2 φ 0) :
    0 ≤ deriv (deriv φ) 0 := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hu_nhds with ⟨r, hr_pos, hr_sub⟩
  let s : Set ℝ := Metric.ball 0 r
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_pos
  have htay : Tendsto (fun t ↦ (φ t - taylorWithinEval φ 2 s 0 t) / (t - 0) ^ 2)
      (𝓝[s] 0) (𝓝 0) :=
    Real.taylor_tendsto (convex_ball 0 r) (Metric.mem_ball_self hr_pos) (hu_cd.mono hr_sub)
  rw [nhdsWithin_eq_nhds.mpr hs_nhds] at htay
  have htay_ne : Tendsto (fun t ↦ (φ t - taylorWithinEval φ 2 s 0 t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_zero] using htay.mono_left nhdsWithin_le_nhds
  have hid0 : iteratedDerivWithin 0 φ s 0 = φ 0 := by simp
  have hid1 : iteratedDerivWithin 1 φ s 0 = 0 := by
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hs_nhds]
    exact hmin.deriv_eq_zero
  have hid2 : iteratedDerivWithin 2 φ s 0 = deriv (deriv φ) 0 := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hev : derivWithin φ s =ᶠ[𝓝 0] deriv φ := by
      filter_upwards [hs_nhds] with y hy
      exact derivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)
    rw [derivWithin_of_mem_nhds hs_nhds, hev.deriv_eq]
  have htay_eval : ∀ t, taylorWithinEval φ 2 s 0 t = φ 0 + (2⁻¹ * t ^ 2) * deriv (deriv φ) 0 := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
      hid0, Nat.factorial_one, pow_one, hid1, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul, hid2]
    ring
  have htay_lim : Tendsto (fun t ↦ (φ t - φ 0) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2⁻¹ * deriv (deriv φ) 0)) := by
    have hsum : Tendsto
        (fun t ↦ (φ t - taylorWithinEval φ 2 s 0 t) / t ^ 2 + 2⁻¹ * deriv (deriv φ) 0)
        (𝓝[≠] 0) (𝓝 (0 + 2⁻¹ * deriv (deriv φ) 0)) :=
      htay_ne.add tendsto_const_nhds
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    rw [htay_eval t]
    field_simp
    ring
  have hnonneg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 ≤ (φ t - φ 0) / t ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hmin] with t ht
    exact div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)
  have hhalf : 0 ≤ 2⁻¹ * deriv (deriv φ) 0 := ge_of_tendsto htay_lim hnonneg
  linarith

private lemma second_deriv_along_dir_nonneg {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {wStar z : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f wStar)
    (hmin : IsLocalMin (fun t : ℝ ↦ f (wStar + t • z)) 0) :
    0 ≤ fderiv ℝ (fderiv ℝ f) wStar z z := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + n)) := fun t ↦ wStar + t • z
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf0 : ContDiffAt ℝ 2 f (γ 0) := by simpa [γ] using hf
  have hge : 0 ≤ deriv (deriv φ) 0 :=
    second_deriv_nonneg_of_isLocalMin hmin (hf0.comp 0 hγ_cd.contDiffAt)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + n)) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z
  have hγ_deriv : ∀ t, HasFDerivAt γ L t := fun t ↦ by
    have hL_eq : (fun s : ℝ ↦ wStar + L s) = γ := by
      ext s k
      simp [γ, L]
    rw [← hL_eq]
    exact L.hasFDerivAt.const_add wStar
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hu_nhds with ⟨v, hv_sub, hv_open, hwStar_v⟩
  have hv_mem : γ ⁻¹' v ∈ 𝓝 (0 : ℝ) :=
    hγ_cd.continuous.continuousAt.preimage_mem_nhds (by simpa [γ] using hv_open.mem_nhds hwStar_v)
  have hderiv_ev : deriv φ =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (γ t) z := by
    filter_upwards [hv_mem] with t ht
    have hf_diff : DifferentiableAt ℝ f (γ t) :=
      ((hu_cd.mono hv_sub) (γ t) ht).contDiffAt (hv_open.mem_nhds ht) |>.differentiableAt
        two_ne_zero
    calc
      deriv φ t = fderiv ℝ (f ∘ γ) t 1 := rfl
      _ = ((fderiv ℝ f (γ t)).comp L) 1 := by rw [(hf_diff.hasFDerivAt.comp t (hγ_deriv t)).fderiv]
      _ = fderiv ℝ f (γ t) z := by simp [L]
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) wStar :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have h0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) wStar) (γ 0) := by
    simpa [γ] using hf'_diff.hasFDerivAt
  have hf'_comp : HasFDerivAt (fun t ↦ fderiv ℝ f (γ t))
      ((fderiv ℝ (fderiv ℝ f) wStar).comp L) 0 :=
    h0.comp 0 (hγ_deriv 0)
  have heval_deriv : HasFDerivAt (fun t ↦ fderiv ℝ f (γ t) z)
      ((ContinuousLinearMap.apply ℝ ℝ z).comp ((fderiv ℝ (fderiv ℝ f) wStar).comp L)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp 0 hf'_comp
  have hderiv2 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ f) wStar z z := by
    rw [hderiv_ev.deriv_eq]
    calc
      deriv (fun t ↦ fderiv ℝ f (γ t) z) 0
          = fderiv ℝ (fun t ↦ fderiv ℝ f (γ t) z) 0 1 := rfl
      _ = ((ContinuousLinearMap.apply ℝ ℝ z).comp
            ((fderiv ℝ (fderiv ℝ f) wStar).comp L)) 1 := by rw [heval_deriv.fderiv]
      _ = fderiv ℝ (fderiv ℝ f) wStar z z := by simp [L]
  linarith

private lemma bilinear_basis_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (B : E →L[ℝ] E →L[ℝ] ℝ) (e : ι → E) (v : ι → ℝ) :
    B (∑ i, v i • e i) (∑ j, v j • e j) =
      ∑ i, v i * (∑ j, B (e i) (e j) * v j) := by
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Second-order necessary condition `∂²_{xx} f(w*) ⪰ 0` at an interior Nash equilibrium. -/
theorem posSemidef_hessianXX_of_interior_nash {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hf : ContDiffAt ℝ 2 f (joinVec xStar yStar)) :
    (hessianXX f (joinVec xStar yStar)).PosSemidef := by
  let wStar : EuclideanSpace ℝ (Fin (m + n)) := joinVec xStar yStar
  have hsymm : (hessianXX f wStar).IsHermitian := by
    ext i j
    exact (hessianXX_isSymm hf).apply i j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  let z : EuclideanSpace ℝ (Fin (m + n)) := joinLeftCLM m n u
  have hmin : IsLocalMin (fun t : ℝ ↦ f (wStar + t • z)) 0 := by
    have hcont : Continuous (fun t : ℝ ↦ wStar + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : (fun t : ℝ ↦ wStar + t • z) ⁻¹' interior (productSet X Y) ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [wStar] using isOpen_interior.mem_nhds hw)
    filter_upwards [hmem] with t ht
    have hjoin : wStar + t • z = joinVec (xStar + t • u) yStar := by simp [wStar, z]
    have hxX : xStar + t • u ∈ X :=
      ((joinVec_mem_productSet X Y (xStar + t • u) yStar).mp (hjoin ▸ interior_subset ht)).1
    rw [hjoin]
    simpa [wStar] using hNE.2.2.1 (xStar + t • u) hxX
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ f) wStar z z :=
    second_deriv_along_dir_nonneg hf hmin
  have hz_sum : z = ∑ i : Fin m,
      v i • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i) := by
    have hu_sum : u = ∑ i : Fin m, v i • EuclideanSpace.basisFun (Fin m) ℝ i := by
      simpa [u] using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u).symm
    calc
      z = joinLeftCLM m n (∑ i : Fin m, v i • EuclideanSpace.basisFun (Fin m) ℝ i) := by
        rw [← hu_sum]
      _ = ∑ i : Fin m, v i • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, joinLeftCLM_basisFun]
  have hquad : star v ⬝ᵥ (hessianXX f wStar *ᵥ v) = fderiv ℝ (fderiv ℝ f) wStar z z := by
    conv_rhs => rw [hz_sum]
    rw [bilinear_basis_expand]
    simp [dotProduct, Matrix.mulVec]
  linarith

/-- Second-order necessary condition `∂²_{yy} g(w*) ⪰ 0` at an interior Nash equilibrium. -/
theorem posSemidef_hessianYY_of_interior_nash {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin m)} {yStar : EuclideanSpace ℝ (Fin n)}
    (hNE : IsCompetitiveNashEq X Y f g xStar yStar)
    (hw : joinVec xStar yStar ∈ interior (productSet X Y))
    (hg : ContDiffAt ℝ 2 g (joinVec xStar yStar)) :
    (hessianYY g (joinVec xStar yStar)).PosSemidef := by
  let wStar : EuclideanSpace ℝ (Fin (m + n)) := joinVec xStar yStar
  have hsymm : (hessianYY g wStar).IsHermitian := by
    ext i j
    exact (hessianYY_isSymm hg).apply i j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let z : EuclideanSpace ℝ (Fin (m + n)) := joinRightCLM m n u
  have hmin : IsLocalMin (fun t : ℝ ↦ g (wStar + t • z)) 0 := by
    have hcont : Continuous (fun t : ℝ ↦ wStar + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : (fun t : ℝ ↦ wStar + t • z) ⁻¹' interior (productSet X Y) ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [wStar] using isOpen_interior.mem_nhds hw)
    filter_upwards [hmem] with t ht
    have hjoin : wStar + t • z = joinVec xStar (yStar + t • u) := by simp [wStar, z]
    have hyY : yStar + t • u ∈ Y :=
      ((joinVec_mem_productSet X Y xStar (yStar + t • u)).mp (hjoin ▸ interior_subset ht)).2
    rw [hjoin]
    simpa [wStar] using hNE.2.2.2 (yStar + t • u) hyY
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ g) wStar z z :=
    second_deriv_along_dir_nonneg hg hmin
  have hz_sum : z = ∑ j : Fin n,
      v j • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j) := by
    have hu_sum : u = ∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j := by
      simpa [u] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
    calc
      z = joinRightCLM m n (∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j) := by
        rw [← hu_sum]
      _ = ∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, joinRightCLM_basisFun]
  have hquad : star v ⬝ᵥ (hessianYY g wStar *ᵥ v) = fderiv ℝ (fderiv ℝ g) wStar z z := by
    conv_rhs => rw [hz_sum]
    rw [bilinear_basis_expand]
    simp [dotProduct, Matrix.mulVec]
  linarith

private lemma fderiv_gameGrad_apply_coord {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w z : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) :
    (∀ i : Fin m, fderiv ℝ (gameGrad f g) w z (Fin.castAdd n i) =
      fderiv ℝ (fderiv ℝ f) w z (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))) ∧
    (∀ j : Fin n, fderiv ℝ (gameGrad f g) w z (Fin.natAdd m j) =
      fderiv ℝ (fderiv ℝ g) w z (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))) := by
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hpartialX_diff : ∀ i : Fin m, DifferentiableAt ℝ (partialX f · i) w := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))).differentiableAt.comp
      w hf'_diff
  have hpartialY_diff : ∀ j : Fin n, DifferentiableAt ℝ (partialY g · j) w := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))).differentiableAt.comp
      w hg'_diff
  have hgrad_sum : gameGrad f g = fun w' ↦
      (∑ i : Fin m, partialX f w' i •
        EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)) +
      (∑ j : Fin n, partialY g w' j •
        EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)) := by
    ext w' k
    let e := EuclideanSpace.basisFun (Fin (m + n)) ℝ
    have hsum : gameGrad f g w' = ∑ r : Fin (m + n), (gameGrad f g w' r) • e r :=
      (e.sum_repr (gameGrad f g w')).symm
    rw [hsum, Fin.sum_univ_add]
    simp [e, gameGrad_def]
  have hgrad_diff : DifferentiableAt ℝ (gameGrad f g) w := by
    rw [hgrad_sum]
    exact DifferentiableAt.add
      (DifferentiableAt.fun_sum fun i _ ↦ (hpartialX_diff i).smul_const _)
      (DifferentiableAt.fun_sum fun j _ ↦ (hpartialY_diff j).smul_const _)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · let projX : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd n i) |>.comp
        (WithLp.linearEquiv 2 ℝ (Fin (m + n) → ℝ)).toContinuousLinearMap
    have hcomp_eq : projX ∘ gameGrad f g = fun w' ↦ partialX f w' i := by
      ext w'
      simp [projX, gameGrad_def]
    have h1 : fderiv ℝ (projX ∘ gameGrad f g) w z =
        fderiv ℝ (gameGrad f g) w z (Fin.castAdd n i) := by
      rw [(projX.hasFDerivAt.comp w hgrad_diff.hasFDerivAt).fderiv]
      rfl
    have hcomp_f : (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))) ∘ fderiv ℝ f =
        fun w' ↦ partialX f w' i := rfl
    have h2 : fderiv ℝ (fun w' ↦ partialX f w' i) w z =
        fderiv ℝ (fderiv ℝ f) w z (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i)) := by
      rw [← hcomp_f, ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))).hasFDerivAt.comp
        w hf'_diff.hasFDerivAt).fderiv]
      rfl
    rw [← h1, hcomp_eq, h2]
  · let projY : EuclideanSpace ℝ (Fin (m + n)) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd m j) |>.comp
        (WithLp.linearEquiv 2 ℝ (Fin (m + n) → ℝ)).toContinuousLinearMap
    have hcomp_eq : projY ∘ gameGrad f g = fun w' ↦ partialY g w' j := by
      ext w'
      simp [projY, gameGrad_def]
    have h1 : fderiv ℝ (projY ∘ gameGrad f g) w z =
        fderiv ℝ (gameGrad f g) w z (Fin.natAdd m j) := by
      rw [(projY.hasFDerivAt.comp w hgrad_diff.hasFDerivAt).fderiv]
      rfl
    have hcomp_g : (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))) ∘ fderiv ℝ g =
        fun w' ↦ partialY g w' j := rfl
    have h2 : fderiv ℝ (fun w' ↦ partialY g w' j) w z =
        fderiv ℝ (fderiv ℝ g) w z (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j)) := by
      rw [← hcomp_g, ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))).hasFDerivAt.comp
        w hg'_diff.hasFDerivAt).fderiv]
      rfl
    rw [← h1, hcomp_eq, h2]

/-- Top-left block entry of `gameHessian` equals `hessianXX` for `C²` objectives. -/
theorem gameHessian_castAdd_castAdd {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i j : Fin m) :
    gameHessian f g w (Fin.castAdd n i) (Fin.castAdd n j) = hessianXX f w i j := by
  rw [gameHessian_def, LinearMap.toMatrix_apply]
  change (fderiv ℝ (gameGrad f g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))) (Fin.castAdd n i) = _
  rw [(fderiv_gameGrad_apply_coord hf hg).1 i]
  exact (hf.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))

/-- Top-right block entry of `gameHessian` equals `hessianXY` for `C²` objectives. -/
theorem gameHessian_castAdd_natAdd {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i : Fin m) (j : Fin n) :
    gameHessian f g w (Fin.castAdd n i) (Fin.natAdd m j) = hessianXY f w i j := by
  rw [gameHessian_def, LinearMap.toMatrix_apply]
  change (fderiv ℝ (gameGrad f g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))) (Fin.castAdd n i) = _
  rw [(fderiv_gameGrad_apply_coord hf hg).1 i]
  exact (hf.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n i))

/-- Bottom-left block entry of `gameHessian` equals `hessianYX` for `C²` objectives. -/
theorem gameHessian_natAdd_castAdd {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i : Fin n) (j : Fin m) :
    gameHessian f g w (Fin.natAdd m i) (Fin.castAdd n j) = hessianYX g w i j := by
  rw [gameHessian_def, LinearMap.toMatrix_apply]
  change (fderiv ℝ (gameGrad f g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))) (Fin.natAdd m i) = _
  rw [(fderiv_gameGrad_apply_coord hf hg).2 i]
  exact (hg.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.castAdd n j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))

/-- Bottom-right block entry of `gameHessian` equals `hessianYY` for `C²` objectives. -/
theorem gameHessian_natAdd_natAdd {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ} {w : EuclideanSpace ℝ (Fin (m + n))}
    (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w) (i j : Fin n) :
    gameHessian f g w (Fin.natAdd m i) (Fin.natAdd m j) = hessianYY g w i j := by
  rw [gameHessian_def, LinearMap.toMatrix_apply]
  change (fderiv ℝ (gameGrad f g) w
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))) (Fin.natAdd m i) = _
  rw [(fderiv_gameGrad_apply_coord hf hg).2 i]
  exact (hg.isSymmSndFDerivAt (by simp))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m j))
    (EuclideanSpace.basisFun (Fin (m + n)) ℝ (Fin.natAdd m i))

/-- Block-antisymmetric representation of `gameSkewPart f g w` for `C²` objectives on an open
domain `Ω`. -/
theorem gameSkewPart_eq_blockSkewFin {m n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + n)))} {f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ}
    {w : EuclideanSpace ℝ (Fin (m + n))}
    (hΩ : IsOpen Ω) (hw : w ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    gameSkewPart f g w =
      GameTheory.blockSkewFin ((1 / 2 : ℝ) • (hessianXY f w - (hessianYX g w)ᵀ)) := by
  have hf_at : ContDiffAt ℝ 2 f w := hf.contDiffAt (hΩ.mem_nhds hw)
  have hg_at : ContDiffAt ℝ 2 g w := hg.contDiffAt (hΩ.mem_nhds hw)
  ext r c
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) c) r
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_castAdd_castAdd hf_at hg_at, GameTheory.blockSkewFin_castAdd_castAdd]
    rw [(hessianXX_isSymm hf_at).apply i₁ j₁]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_castAdd_natAdd hf_at hg_at, gameHessian_natAdd_castAdd hf_at hg_at,
      GameTheory.blockSkewFin_castAdd_natAdd, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_natAdd_castAdd hf_at hg_at, gameHessian_castAdd_natAdd hf_at hg_at,
      GameTheory.blockSkewFin_natAdd_castAdd, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  · simp only [gameSkewPart_def, GameTheory.skewPart_apply,
      gameHessian_natAdd_natAdd hf_at hg_at, GameTheory.blockSkewFin_natAdd_natAdd]
    rw [(hessianYY_isSymm hg_at).apply i₂ j₂]
    ring

end GameCalculusAndNecessaryConditions

section SGAAdjustmentAndLRSGA

/-- Symplectic Gradient Adjustment (SGA) step `w - η (I - τ A(w)) F(w)`. -/
noncomputable def sgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  w - η • WithLp.toLp 2 ((1 - τ • gameSkewPart f g w) *ᵥ (gameGrad f g w).ofLp)

/-- Definitional unfolding of `sgaStep`. -/
theorem sgaStep_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    sgaStep f g η τ w =
      w - η • WithLp.toLp 2 ((1 - τ • gameSkewPart f g w) *ᵥ (gameGrad f g w).ofLp) := rfl

/-- Leading `m`-column block `[B]₁` of a matrix `B : Matrix ι (Fin (m + n)) ℝ`. -/
def blockLeft {ι : Type*} {m n : ℕ} (B : Matrix ι (Fin (m + n)) ℝ) : Matrix ι (Fin m) ℝ :=
  B.submatrix id (Fin.castAdd n)

/-- Trailing `n`-column block `[B]₂` of a matrix `B : Matrix ι (Fin (m + n)) ℝ`. -/
def blockRight {ι : Type*} {m n : ℕ} (B : Matrix ι (Fin (m + n)) ℝ) : Matrix ι (Fin n) ℝ :=
  B.submatrix id (Fin.natAdd m)

/-- Definitional unfolding of `blockLeft`. -/
theorem blockLeft_def {ι : Type*} {m n : ℕ} (B : Matrix ι (Fin (m + n)) ℝ) :
    blockLeft B = B.submatrix id (Fin.castAdd n) := rfl

/-- Definitional unfolding of `blockRight`. -/
theorem blockRight_def {ι : Type*} {m n : ℕ} (B : Matrix ι (Fin (m + n)) ℝ) :
    blockRight B = B.submatrix id (Fin.natAdd m) := rfl

/-- Entrywise evaluation of `blockLeft`. -/
@[simp, grind =]
theorem blockLeft_apply {ι : Type*} {m n : ℕ}
    (B : Matrix ι (Fin (m + n)) ℝ) (i : ι) (j : Fin m) :
    blockLeft B i j = B i (Fin.castAdd n j) := rfl

/-- Entrywise evaluation of `blockRight`. -/
@[simp, grind =]
theorem blockRight_apply {ι : Type*} {m n : ℕ}
    (B : Matrix ι (Fin (m + n)) ℝ) (i : ι) (j : Fin n) :
    blockRight B i j = B i (Fin.natAdd m j) := rfl

/-- Full Broyden rank-one update for `μ ≈ D(∂ₓ f)` from `w` to `wNext`. -/
noncomputable def broydenMuStep {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (μ : Matrix (Fin m) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) : Matrix (Fin m) (Fin (m + n)) ℝ :=
  let s : Fin (m + n) → ℝ := (wNext - w).ofLp
  Optimization.broydenUpdate μ (1 / (s ⬝ᵥ s)) s (partialX f wNext - partialX f w)

/-- Full Broyden rank-one update for `ν ≈ D(∂_y g)` from `w` to `wNext`. -/
noncomputable def broydenNuStep {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ν : Matrix (Fin n) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) : Matrix (Fin n) (Fin (m + n)) ℝ :=
  let s : Fin (m + n) → ℝ := (wNext - w).ofLp
  Optimization.broydenUpdate ν (1 / (s ⬝ᵥ s)) s (partialY g wNext - partialY g w)

/-- Definitional unfolding of `broydenMuStep`. -/
theorem broydenMuStep_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (μ : Matrix (Fin m) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    broydenMuStep f μ w wNext =
      Optimization.broydenUpdate μ (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
        (wNext - w).ofLp (partialX f wNext - partialX f w) := rfl

/-- Definitional unfolding of `broydenNuStep`. -/
theorem broydenNuStep_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ν : Matrix (Fin n) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    broydenNuStep g ν w wNext =
      Optimization.broydenUpdate ν (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
        (wNext - w).ofLp (partialY g wNext - partialY g w) := rfl

/-- Residual rank-one outer-product form of `broydenMuStep`. -/
theorem broydenMuStep_eq_add_vecMulVec {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (μ : Matrix (Fin m) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    broydenMuStep f μ w wNext =
      μ + (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
        Matrix.vecMulVec
          (partialX f wNext - partialX f w - μ *ᵥ (wNext - w).ofLp)
          (wNext - w).ofLp :=
  Optimization.broydenUpdate_eq_add_vecMulVec μ _ _ _

/-- Residual rank-one outer-product form of `broydenNuStep`. -/
theorem broydenNuStep_eq_add_vecMulVec {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ν : Matrix (Fin n) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    broydenNuStep g ν w wNext =
      ν + (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
        Matrix.vecMulVec
          (partialY g wNext - partialY g w - ν *ᵥ (wNext - w).ofLp)
          (wNext - w).ofLp :=
  Optimization.broydenUpdate_eq_add_vecMulVec ν _ _ _

/-- Exact algebraic equivalence between extracting `[μ_{k+1}]₂` from `broydenMuStep` and updating
the mixed block directly. -/
theorem blockRight_broydenMuStep_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (μ : Matrix (Fin m) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    blockRight (broydenMuStep f μ w wNext) =
      blockRight μ +
        (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
          Matrix.vecMulVec
            (partialX f wNext - partialX f w -
              blockLeft μ *ᵥ (splitLeft wNext - splitLeft w).ofLp -
              blockRight μ *ᵥ (splitRight wNext - splitRight w).ofLp)
            (splitRight wNext - splitRight w).ofLp := by
  rw [blockRight_def, broydenMuStep_def, Optimization.broydenUpdate_submatrix_natAdd]
  rfl

/-- Exact algebraic equivalence between extracting `[ν_{k+1}]₁` from `broydenNuStep` and updating
the mixed block directly. -/
theorem blockLeft_broydenNuStep_eq {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (ν : Matrix (Fin n) (Fin (m + n)) ℝ)
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    blockLeft (broydenNuStep g ν w wNext) =
      blockLeft ν +
        (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
          Matrix.vecMulVec
            (partialY g wNext - partialY g w -
              blockRight ν *ᵥ (splitRight wNext - splitRight w).ofLp -
              blockLeft ν *ᵥ (splitLeft wNext - splitLeft w).ofLp)
            (splitLeft wNext - splitLeft w).ofLp := by
  rw [blockLeft_def, broydenNuStep_def, Optimization.broydenUpdate_submatrix_castAdd]
  change blockLeft ν + (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
    Matrix.vecMulVec
      (partialY g wNext - partialY g w -
        blockLeft ν *ᵥ (splitLeft wNext - splitLeft w).ofLp -
        blockRight ν *ᵥ (splitRight wNext - splitRight w).ofLp)
      (splitLeft wNext - splitLeft w).ofLp = _
  congr 3
  ext i
  simp only [Pi.sub_apply]
  ring

/-- Antisymmetric LRSGA preconditioner matrix `α(M, N)` formed from mixed-derivative blocks
`M : Matrix (Fin m) (Fin n) ℝ` and `N : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def lrsgaSkewMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  GameTheory.blockSkewFin ((1 / 2 : ℝ) • (M - Nᵀ))

/-- Definitional unfolding of `lrsgaSkewMatrix`. -/
theorem lrsgaSkewMatrix_def {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    lrsgaSkewMatrix M N = GameTheory.blockSkewFin ((1 / 2 : ℝ) • (M - Nᵀ)) := rfl

/-- `lrsgaSkewMatrix M N` is antisymmetric. -/
theorem transpose_lrsgaSkewMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) :
    (lrsgaSkewMatrix M N)ᵀ = -lrsgaSkewMatrix M N :=
  GameTheory.transpose_blockSkewFin ((1 / 2 : ℝ) • (M - Nᵀ))

/-- Top-left block of `lrsgaSkewMatrix M N` is zero. -/
@[simp]
theorem lrsgaSkewMatrix_castAdd_castAdd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    lrsgaSkewMatrix M N (Fin.castAdd n i) (Fin.castAdd n j) = 0 :=
  GameTheory.blockSkewFin_castAdd_castAdd _ i j

/-- Top-right block of `lrsgaSkewMatrix M N` is `½(M - Nᵀ)`. -/
@[simp]
theorem lrsgaSkewMatrix_castAdd_natAdd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    lrsgaSkewMatrix M N (Fin.castAdd n i) (Fin.natAdd m j) = (1 / 2 : ℝ) * (M i j - N j i) :=
  GameTheory.blockSkewFin_castAdd_natAdd _ i j

/-- Bottom-left block of `lrsgaSkewMatrix M N` is `½(N - Mᵀ)`. -/
@[simp]
theorem lrsgaSkewMatrix_natAdd_castAdd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    lrsgaSkewMatrix M N (Fin.natAdd m i) (Fin.castAdd n j) = (1 / 2 : ℝ) * (N i j - M j i) := by
  rw [lrsgaSkewMatrix_def, GameTheory.blockSkewFin_natAdd_castAdd]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Bottom-right block of `lrsgaSkewMatrix M N` is zero. -/
@[simp]
theorem lrsgaSkewMatrix_natAdd_natAdd {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    lrsgaSkewMatrix M N (Fin.natAdd m i) (Fin.natAdd m j) = 0 :=
  GameTheory.blockSkewFin_natAdd_natAdd _ i j

/-- LRSGA iteration step `w - η (I - τ α(M, N)) F(w)`. -/
noncomputable def lrsgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  w - η • WithLp.toLp 2 ((1 - τ • lrsgaSkewMatrix M N) *ᵥ (gameGrad f g w).ofLp)

/-- Definitional unfolding of `lrsgaStep`. -/
theorem lrsgaStep_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    lrsgaStep f g M N η τ w =
      w - η • WithLp.toLp 2 ((1 - τ • lrsgaSkewMatrix M N) *ᵥ (gameGrad f g w).ofLp) := rfl

/-- Left-block update rule of `lrsgaStep`. -/
theorem splitLeft_lrsgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitLeft (lrsgaStep f g M N η τ w) =
      splitLeft w - η • WithLp.toLp 2
        (partialX f w - (τ / 2) • ((M - Nᵀ) *ᵥ partialY g w)) := by
  ext i
  simp only [splitLeft_apply, lrsgaStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply]
  have hmul : (lrsgaSkewMatrix M N *ᵥ (gameGrad f g w).ofLp) (Fin.castAdd n i) =
      (1 / 2 : ℝ) * ((M - Nᵀ) *ᵥ partialY g w) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, lrsgaSkewMatrix_castAdd_castAdd,
      zero_mul, Finset.sum_const_zero, zero_add, lrsgaSkewMatrix_castAdd_natAdd,
      Matrix.sub_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgrad : (gameGrad f g w).ofLp (Fin.natAdd m j) = partialY g w j := by
      simp [gameGrad_def]
    rw [hgrad, mul_assoc]
  have hgradX : (gameGrad f g w).ofLp (Fin.castAdd n i) = partialX f w i := by
    simp [gameGrad_def]
  rw [hgradX, hmul, Matrix.sub_mulVec, Pi.sub_apply]
  ring

/-- Right-block update rule of `lrsgaStep`. -/
theorem splitRight_lrsgaStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (η τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    splitRight (lrsgaStep f g M N η τ w) =
      splitRight w - η • WithLp.toLp 2
        (partialY g w - (τ / 2) • ((N - Mᵀ) *ᵥ partialX f w)) := by
  ext j
  simp only [splitRight_apply, lrsgaStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply]
  have hmul : (lrsgaSkewMatrix M N *ᵥ (gameGrad f g w).ofLp) (Fin.natAdd m j) =
      (1 / 2 : ℝ) * ((N - Mᵀ) *ᵥ partialX f w) j := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, lrsgaSkewMatrix_natAdd_natAdd,
      zero_mul, Finset.sum_const_zero, add_zero, lrsgaSkewMatrix_natAdd_castAdd,
      Matrix.sub_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgrad : (gameGrad f g w).ofLp (Fin.castAdd n i) = partialX f w i := by
      simp [gameGrad_def]
    rw [hgrad, mul_assoc]
  have hgradY : (gameGrad f g w).ofLp (Fin.natAdd m j) = partialY g w j := by
    simp [gameGrad_def]
  rw [hgradY, hmul, Matrix.sub_mulVec, Pi.sub_apply]
  ring

/-- Regularized mixed-block secant update for `M ≈ ∂²_{xy} f` with diagonal regularization
parameter `εx`. -/
noncomputable def regBlockMStep {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin m) (Fin n) ℝ :=
  Optimization.broydenUpdate M (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
    (splitRight wNext - splitRight w).ofLp
    (partialX f wNext - partialX f w - εx • (splitLeft wNext - splitLeft w).ofLp)

/-- Regularized mixed-block secant update for `N ≈ ∂²_{yx} g` with diagonal regularization
parameter `εy`. -/
noncomputable def regBlockNStep {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εy : ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix (Fin n) (Fin m) ℝ :=
  Optimization.broydenUpdate N (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
    (splitLeft wNext - splitLeft w).ofLp
    (partialY g wNext - partialY g w - εy • (splitRight wNext - splitRight w).ofLp)

/-- Definitional unfolding of `regBlockMStep`. -/
theorem regBlockMStep_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    regBlockMStep f εx M w wNext =
      Optimization.broydenUpdate M (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
        (splitRight wNext - splitRight w).ofLp
        (partialX f wNext - partialX f w - εx • (splitLeft wNext - splitLeft w).ofLp) := rfl

/-- Definitional unfolding of `regBlockNStep`. -/
theorem regBlockNStep_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εy : ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    regBlockNStep g εy N w wNext =
      Optimization.broydenUpdate N (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp))
        (splitLeft wNext - splitLeft w).ofLp
        (partialY g wNext - partialY g w - εy • (splitRight wNext - splitRight w).ofLp) := rfl

/-- Residual rank-one outer-product form of `regBlockMStep`. -/
theorem regBlockMStep_eq_add_vecMulVec {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    regBlockMStep f εx M w wNext =
      M + (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
        Matrix.vecMulVec
          (partialX f wNext - partialX f w -
            εx • (splitLeft wNext - splitLeft w).ofLp -
            M *ᵥ (splitRight wNext - splitRight w).ofLp)
          (splitRight wNext - splitRight w).ofLp :=
  Optimization.broydenUpdate_eq_add_vecMulVec M _ _ _

/-- Residual rank-one outer-product form of `regBlockNStep`. -/
theorem regBlockNStep_eq_add_vecMulVec {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εy : ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    regBlockNStep g εy N w wNext =
      N + (1 / ((wNext - w).ofLp ⬝ᵥ (wNext - w).ofLp)) •
        Matrix.vecMulVec
          (partialY g wNext - partialY g w -
            εy • (splitRight wNext - splitRight w).ofLp -
            N *ᵥ (splitLeft wNext - splitLeft w).ofLp)
          (splitLeft wNext - splitLeft w).ofLp :=
  Optimization.broydenUpdate_eq_add_vecMulVec N _ _ _

/-- When `[μ]₁ = εx I`, `blockRight (broydenMuStep f μ w wNext)` coincides with
`regBlockMStep f εx (blockRight μ) w wNext`. -/
theorem blockRight_broydenMuStep_eq_regBlockMStep {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx : ℝ)
    (μ : Matrix (Fin m) (Fin (m + n)) ℝ)
    (hμ : blockLeft μ = εx • (1 : Matrix (Fin m) (Fin m) ℝ))
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    blockRight (broydenMuStep f μ w wNext) =
      regBlockMStep f εx (blockRight μ) w wNext := by
  rw [blockRight_broydenMuStep_eq, regBlockMStep_eq_add_vecMulVec, hμ, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- When `[ν]₂ = εy I`, `blockLeft (broydenNuStep g ν w wNext)` coincides with
`regBlockNStep g εy (blockLeft ν) w wNext`. -/
theorem blockLeft_broydenNuStep_eq_regBlockNStep {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εy : ℝ)
    (ν : Matrix (Fin n) (Fin (m + n)) ℝ)
    (hν : blockRight ν = εy • (1 : Matrix (Fin n) (Fin n) ℝ))
    (w wNext : EuclideanSpace ℝ (Fin (m + n))) :
    blockLeft (broydenNuStep g ν w wNext) =
      regBlockNStep g εy (blockLeft ν) w wNext := by
  rw [blockLeft_broydenNuStep_eq, regBlockNStep_eq_add_vecMulVec, hν, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- One iteration of the regularized LRSGA algorithm updating `(wPrev, wCurr, MPrev, NPrev)`
to `(wCurr, wNext, MCurr, NCurr)`. -/
noncomputable def lrsgaRegStep {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx εy η τ : ℝ)
    (state : EuclideanSpace ℝ (Fin (m + n)) × EuclideanSpace ℝ (Fin (m + n)) ×
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin (m + n)) × EuclideanSpace ℝ (Fin (m + n)) ×
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let (wPrev, wCurr, MPrev, NPrev) := state
  let MCurr := regBlockMStep f εx MPrev wPrev wCurr
  let NCurr := regBlockNStep g εy NPrev wPrev wCurr
  let wNext := lrsgaStep f g MCurr NCurr η τ wCurr
  (wCurr, wNext, MCurr, NCurr)

/-- Sequence of iterates `(w_k, w_{k+1}, M_k, N_k)` generated by the regularized LRSGA algorithm
from initial data `(w₀, w₁, M₀, N₀)`. -/
noncomputable def lrsgaRegSeq {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx εy η τ : ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin (m + n)))
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (N₀ : Matrix (Fin n) (Fin m) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin (m + n)) × EuclideanSpace ℝ (Fin (m + n)) ×
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ
  | 0 => (w₀, w₁, M₀, N₀)
  | k + 1 => lrsgaRegStep f g εx εy η τ (lrsgaRegSeq f g εx εy η τ w₀ w₁ M₀ N₀ k)

/-- Definitional unfolding of `lrsgaRegStep`. -/
theorem lrsgaRegStep_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx εy η τ : ℝ)
    (wPrev wCurr : EuclideanSpace ℝ (Fin (m + n)))
    (MPrev : Matrix (Fin m) (Fin n) ℝ) (NPrev : Matrix (Fin n) (Fin m) ℝ) :
    lrsgaRegStep f g εx εy η τ (wPrev, wCurr, MPrev, NPrev) =
      let MCurr := regBlockMStep f εx MPrev wPrev wCurr
      let NCurr := regBlockNStep g εy NPrev wPrev wCurr
      (wCurr, lrsgaStep f g MCurr NCurr η τ wCurr, MCurr, NCurr) := rfl

/-- Initial state of `lrsgaRegSeq`. -/
@[simp]
theorem lrsgaRegSeq_zero {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx εy η τ : ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin (m + n)))
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (N₀ : Matrix (Fin n) (Fin m) ℝ) :
    lrsgaRegSeq f g εx εy η τ w₀ w₁ M₀ N₀ 0 = (w₀, w₁, M₀, N₀) := rfl

/-- Step recurrence of `lrsgaRegSeq`. -/
@[simp]
theorem lrsgaRegSeq_succ {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ) (εx εy η τ : ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin (m + n)))
    (M₀ : Matrix (Fin m) (Fin n) ℝ) (N₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    lrsgaRegSeq f g εx εy η τ w₀ w₁ M₀ N₀ (k + 1) =
      lrsgaRegStep f g εx εy η τ (lrsgaRegSeq f g εx εy η τ w₀ w₁ M₀ N₀ k) := rfl

/-- Skew preconditioning `(I - τ α(M, N)) F(w) = 0` preserves equilibria `F(w) = 0`. -/
theorem lrsgaPrecond_mulVec_gameGrad_eq_zero_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    (1 - τ • lrsgaSkewMatrix M N) *ᵥ (gameGrad f g w).ofLp = 0 ↔
      gameGrad f g w = 0 := by
  rw [GameTheory.one_sub_smul_skew_mulVec_eq_zero_iff (transpose_lrsgaSkewMatrix M N) τ]
  exact WithLp.ofLp_eq_zero 2

/-- For nonzero stepsize `η ≠ 0`, `w` is a fixed point of the LRSGA step if and only if
`gameGrad f g w = 0`. -/
theorem lrsgaStep_eq_self_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin (m + n)) → ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    {η : ℝ} (hη : η ≠ 0) (τ : ℝ) (w : EuclideanSpace ℝ (Fin (m + n))) :
    w - η • WithLp.toLp 2 ((1 - τ • lrsgaSkewMatrix M N) *ᵥ (gameGrad f g w).ofLp) = w ↔
      gameGrad f g w = 0 := by
  rw [sub_eq_self, smul_eq_zero, or_iff_right hη, WithLp.toLp_eq_zero]
  exact lrsgaPrecond_mulVec_gameGrad_eq_zero_iff f g M N τ w

end SGAAdjustmentAndLRSGA

end Papers.arxiv_2510_26983
