module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Continuous Hyperbolic Differential Operators, Laplace Series, and Darboux Formulae

This module formalizes Sections 2 and 3 of Sergey V. Smirnov, *"Darboux formulae for linear
hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`), on real-calculus (`deriv`) and
matrix-determinant (`Matrix.det`) carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.adjugate_mul_eval_zero_of_tail_eq_zero`,
  `Papers.arxiv_2506_18603.eval_zero_eq_div_mul_det_of_tail_eq_zero`,
  `Papers.arxiv_2506_18603.adjugate_apply_zero_indep_of_row_zero`,
  `Papers.arxiv_2506_18603.det_eq_sum_row_zero_mul_adjugate`: projective Cramer and row-0
  adjugate cofactor expansion helpers.
* `Papers.arxiv_2506_18603.partialX`, `Papers.arxiv_2506_18603.partialY`,
  `Papers.arxiv_2506_18603.partialXY`, `Papers.arxiv_2506_18603.partialYX`: partial derivative
  operators on `ℝ → ℝ → ℝ`.
* `Papers.arxiv_2506_18603.ContinuousHyperbolicOp`: second-order linear hyperbolic differential
  operator $\mathcal{L} = \partial_x \partial_y + a \partial_x + b \partial_y + c$, Laplace
  invariants `kInv` and `hInv`, factorizations, gauge invariance, `factorizedSolH`,
  `factorizedSolK`, `laplaceForward`, `laplaceBackward`, Toda lattice relations, and cascade
  operators `contCascadeInvPos` and `contCascadeInvNeg`.
* `Papers.arxiv_2506_18603.continuousDarbouxExpansion`,
  `Papers.arxiv_2506_18603.continuousDarbouxMatrix`,
  `Papers.arxiv_2506_18603.continuousDarbouxSol`: continuous Darboux derivative expansion and
  Wronskian determinant formula.

## Source correspondence

* Section 2, Eqs. (1)–(7), Proposition 1, Theorem 1: `ContinuousHyperbolicOp`, `kInv`, `hInv`,
  `gaugeTransform_kInv`, `gaugeTransform_hInv`, `factorizedSolH`, `factorizedSolK`,
  `laplaceForward_intertwine`, `laplaceBackward_intertwine`, `forwardDarbouxInvOp_forwardDarbouxOp`,
  `backwardDarbouxInvOp_backwardDarbouxOp`, `laplaceForward_kInv`, `laplaceForward_hInv`,
  `isSolution_contCascadeInvPos`, `isSolution_contCascadeInvNeg`.
* Section 3, Eqs. (8)–(10), Theorem 2, Remark 2, Theorem 3, Example 1:
  `continuousDarbouxExpansion`, `eval_order_zero_expansion_eq_zero_iff`,
  `order_zero_expansion_compatibility`, `example1Op_eval_eq_zero`, `continuousDarbouxMatrix`,
  `continuousDarbouxSol_eq_expansion`, `continuousDarbouxExpansion_eq_continuousDarbouxSol`,
  `continuousDarbouxSol_eq_zero_of_eq_seed`.
-/

public section

open Matrix

namespace Papers.arxiv_2506_18603

/-! ### Projective Cramer's Rule and Row-0 Adjugate Cofactor Expansion Helpers -/

/-- Projective Cramer's rule in multiplicative form: if `(A *ᵥ v) i.succ = 0` for all `i : Fin n`,
then `A.adjugate k 0 * (A *ᵥ v) 0 = A.det * v k` for every `k : Fin (n + 1)`. -/
theorem adjugate_mul_eval_zero_of_tail_eq_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
    (htail : ∀ i : Fin n, (A *ᵥ v) i.succ = 0) (k : Fin (n + 1)) :
    A.adjugate k 0 * (A *ᵥ v) 0 = A.det * v k := by
  have hmul : (A.adjugate *ᵥ (A *ᵥ v)) k = A.det * v k := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hsum : (A.adjugate *ᵥ (A *ᵥ v)) k = A.adjugate k 0 * (A *ᵥ v) 0 := by
    change ∑ j : Fin (n + 1), A.adjugate k j * (A *ᵥ v) j = A.adjugate k 0 * (A *ᵥ v) 0
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by rw [htail i, mul_zero], add_zero]
  linarith

/-- Projective Cramer's rule in division form: if `(A *ᵥ v) i.succ = 0` for all `i : Fin n` and
`A.adjugate k 0 ≠ 0`, then `(A *ᵥ v) 0 = (v k / A.adjugate k 0) * A.det`. -/
theorem eval_zero_eq_div_mul_det_of_tail_eq_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ)
    (htail : ∀ i : Fin n, (A *ᵥ v) i.succ = 0) {k : Fin (n + 1)} (hadj : A.adjugate k 0 ≠ 0) :
    (A *ᵥ v) 0 = (v k / A.adjugate k 0) * A.det :=
  mul_left_cancel₀ hadj ((adjugate_mul_eval_zero_of_tail_eq_zero A v htail k).trans
    (by field_simp [hadj]))

/-- The row-0 cofactors `A.adjugate k 0` depend only on rows `i.succ` for `i : Fin n`. -/
theorem adjugate_apply_zero_indep_of_row_zero {n : ℕ}
    (A₁ A₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrows : ∀ (i : Fin n) (j : Fin (n + 1)), A₁ i.succ j = A₂ i.succ j) (k : Fin (n + 1)) :
    A₁.adjugate k 0 = A₂.adjugate k 0 := by
  classical
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]; congr 1; ext i j
  refine Fin.cases (by simp [Matrix.updateRow_self]) (fun i' ↦ ?_) i
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero i'), Matrix.updateRow_ne (Fin.succ_ne_zero i')]
  exact hrows i' j

/-- Cofactor expansion of `A.det` along row `0` in terms of `A.adjugate k 0`. -/
theorem det_eq_sum_row_zero_mul_adjugate {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A.det = ∑ k : Fin (n + 1), A 0 k * A.adjugate k 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    (congr_fun (congr_fun (Matrix.mul_adjugate A) 0) 0).symm

/-! ### Partial Derivative Operators on Two-Variable Real Functions -/

/-- Partial derivative $\partial_x \psi(x, y)$ with respect to $x$. -/
noncomputable def partialX (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun x' ↦ ψ x' y) x

/-- Definitional unfolding of `partialX`. -/
@[simp, grind =] theorem partialX_def (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX ψ x y = deriv (fun x' ↦ ψ x' y) x := by rfl

/-- Partial derivative $\partial_y \psi(x, y)$ with respect to $y$. -/
noncomputable def partialY (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (ψ x) y

/-- Definitional unfolding of `partialY`. -/
@[simp, grind =] theorem partialY_def (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY ψ x y = deriv (ψ x) y := by rfl

/-- Mixed partial derivative $\partial_x \partial_y \psi(x, y)$. -/
noncomputable def partialXY (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := partialX (partialY ψ) x y

/-- Definitional unfolding of `partialXY`. -/
@[simp, grind =] theorem partialXY_def (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXY ψ x y = deriv (fun x' ↦ deriv (ψ x') y) x := by rfl

/-- Mixed partial derivative $\partial_y \partial_x \psi(x, y)$. -/
noncomputable def partialYX (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := partialY (partialX ψ) x y

/-- Definitional unfolding of `partialYX`. -/
@[simp, grind =] theorem partialYX_def (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialYX ψ x y = deriv (fun y' ↦ deriv (fun x' ↦ ψ x' y') x) y := by rfl

/-- Linearity of `partialX` on a sum of functions differentiable in `x`. -/
theorem partialX_add {φ ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ x' y) x) (hψ : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x) :
    partialX (fun x' y' ↦ φ x' y' + ψ x' y') x y = partialX φ x y + partialX ψ x y :=
  (hφ.hasDerivAt.add hψ.hasDerivAt).deriv

/-- Linearity of `partialY` on a sum of functions differentiable in `y`. -/
theorem partialY_add {φ ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ (φ x) y) (hψ : DifferentiableAt ℝ (ψ x) y) :
    partialY (fun x' y' ↦ φ x' y' + ψ x' y') x y = partialY φ x y + partialY ψ x y :=
  (hφ.hasDerivAt.add hψ.hasDerivAt).deriv

/-- Product rule for `partialX`. -/
theorem partialX_mul {φ ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ (fun x' ↦ φ x' y) x) (hψ : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x) :
    partialX (fun x' y' ↦ φ x' y' * ψ x' y') x y =
      partialX φ x y * ψ x y + φ x y * partialX ψ x y :=
  (hφ.hasDerivAt.mul hψ.hasDerivAt).deriv

/-- Product rule for `partialY`. -/
theorem partialY_mul {φ ψ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ (φ x) y) (hψ : DifferentiableAt ℝ (ψ x) y) :
    partialY (fun x' y' ↦ φ x' y' * ψ x' y') x y =
      partialY φ x y * ψ x y + φ x y * partialY ψ x y :=
  (hφ.hasDerivAt.mul hψ.hasDerivAt).deriv

/-- Chain rule for `partialY` composed with `Real.log`. -/
theorem partialY_log {φ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ (φ x) y) (h0 : φ x y ≠ 0) :
    partialY (fun x' y' ↦ Real.log (φ x' y')) x y = partialY φ x y / φ x y :=
  (hφ.hasDerivAt.log h0).deriv

/-- Mixed partial derivative $\partial_x \partial_y (\ln \varphi)(x, y)$. -/
theorem partialXY_log {φ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hφy : ∀ x', DifferentiableAt ℝ (φ x') y) (h0 : ∀ x', φ x' y ≠ 0)
    (hφxy : DifferentiableAt ℝ (fun x' ↦ partialY φ x' y) x)
    (hφx : DifferentiableAt ℝ (fun x' ↦ φ x' y) x) :
    partialXY (fun x' y' ↦ Real.log (φ x' y')) x y =
      (partialXY φ x y * φ x y - partialY φ x y * partialX φ x y) / (φ x y) ^ 2 := by
  have hfun : (fun x' ↦ deriv (fun y' ↦ Real.log (φ x' y')) y) =
      (fun x' ↦ partialY φ x' y / φ x' y) := funext fun x' ↦ partialY_log (hφy x') (h0 x')
  change deriv (fun x' ↦ deriv (fun y' ↦ Real.log (φ x' y')) y) x = _
  rw [hfun]; exact (hφxy.hasDerivAt.div hφx.hasDerivAt (h0 x)).deriv

/-! ### Section 2: Continuous Hyperbolic Differential Operators and Laplace Invariants -/

/-- A linear second-order hyperbolic partial differential operator in two continuous variables
$\mathcal{L} = \partial_x \partial_y + a(x, y) \partial_x + b(x, y) \partial_y + c(x, y)$. -/
@[ext]
structure ContinuousHyperbolicOp where
  /-- Coefficient $a(x, y)$ of $\partial_x$. -/
  a : ℝ → ℝ → ℝ
  /-- Coefficient $b(x, y)$ of $\partial_y$. -/
  b : ℝ → ℝ → ℝ
  /-- Zero-order potential coefficient $c(x, y)$. -/
  c : ℝ → ℝ → ℝ

namespace ContinuousHyperbolicOp

/-- Evaluation $(\mathcal{L}\psi)(x, y) = \psi_{xy} + a \psi_x + b \psi_y + c \psi$. -/
noncomputable def eval (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialXY ψ x y + L.a x y * partialX ψ x y + L.b x y * partialY ψ x y + L.c x y * ψ x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.eval`. -/
@[simp, grind =] theorem eval_def (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    L.eval ψ x y = partialXY ψ x y + L.a x y * partialX ψ x y + L.b x y * partialY ψ x y +
      L.c x y * ψ x y := by rfl

/-- Global solution predicate $\forall x y, (\mathcal{L}\psi)(x, y) = 0$. -/
def IsSolution (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) : Prop := ∀ x y : ℝ, L.eval ψ x y = 0

/-- Characterization of `ContinuousHyperbolicOp.IsSolution`. -/
@[simp, grind =] theorem isSolution_iff (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) :
    L.IsSolution ψ ↔ ∀ x y : ℝ, L.eval ψ x y = 0 := Iff.rfl

/-- The first Laplace invariant $k(x, y) = c(x, y) - a(x, y) b(x, y) - \partial_x a(x, y)$. -/
noncomputable def kInv (L : ContinuousHyperbolicOp) (x y : ℝ) : ℝ :=
  L.c x y - L.a x y * L.b x y - partialX L.a x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.kInv`. -/
@[simp, grind =] theorem kInv_def (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.kInv x y = L.c x y - L.a x y * L.b x y - partialX L.a x y := by rfl

/-- The second Laplace invariant $h(x, y) = c(x, y) - a(x, y) b(x, y) - \partial_y b(x, y)$. -/
noncomputable def hInv (L : ContinuousHyperbolicOp) (x y : ℝ) : ℝ :=
  L.c x y - L.a x y * L.b x y - partialY L.b x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.hInv`. -/
@[simp, grind =] theorem hInv_def (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.hInv x y = L.c x y - L.a x y * L.b x y - partialY L.b x y := by rfl

/-- Difference between the Laplace invariants $h - k = \partial_x a - \partial_y b$. -/
theorem hInv_sub_kInv (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.hInv x y - L.kInv x y = partialX L.a x y - partialY L.b x y := by
  simp only [hInv_def, kInv_def]; ring

/-- The forward first-order Darboux operator $\mathcal{D} = \partial_x + b(x, y)$. -/
noncomputable def forwardDarbouxOp (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX ψ x y + L.b x y * ψ x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.forwardDarbouxOp`. -/
@[simp, grind =] theorem forwardDarbouxOp_def (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (x y : ℝ) : L.forwardDarbouxOp ψ x y = partialX ψ x y + L.b x y * ψ x y := by rfl

/-- The backward first-order Darboux operator $\mathcal{D}' = \partial_y + a(x, y)$. -/
noncomputable def backwardDarbouxOp (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY ψ x y + L.a x y * ψ x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.backwardDarbouxOp`. -/
@[simp, grind =] theorem backwardDarbouxOp_def (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (x y : ℝ) : L.backwardDarbouxOp ψ x y = partialY ψ x y + L.a x y * ψ x y := by rfl

/-- First Darboux factorization identity:
$((\partial_x + b)(\partial_y + a)\psi)(x, y) + k(x, y)\psi(x, y) = (\mathcal{L}\psi)(x, y)$. -/
theorem forward_backward_add_kInv (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hψy : DifferentiableAt ℝ (fun x' ↦ partialY ψ x' y) x)
    (ha : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hψ : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x) :
    L.forwardDarbouxOp (L.backwardDarbouxOp ψ) x y + L.kInv x y * ψ x y = L.eval ψ x y := by
  have hdx : partialX (L.backwardDarbouxOp ψ) x y =
      partialXY ψ x y + (partialX L.a x y * ψ x y + L.a x y * partialX ψ x y) :=
    (hψy.hasDerivAt.add (ha.hasDerivAt.mul hψ.hasDerivAt)).deriv
  rw [forwardDarbouxOp_def, hdx]
  simp only [backwardDarbouxOp_def, kInv_def, eval_def, partialXY_def]; ring

/-- Second Darboux factorization identity:
$((\partial_y + a)(\partial_x + b)\psi)(x, y) + h(x, y)\psi(x, y) = (\mathcal{L}\psi)(x, y)$. -/
theorem backward_forward_add_hInv (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hψx : DifferentiableAt ℝ (partialX ψ x) y) (hb : DifferentiableAt ℝ (L.b x) y)
    (hψ : DifferentiableAt ℝ (ψ x) y) (hcomm : partialYX ψ x y = partialXY ψ x y) :
    L.backwardDarbouxOp (L.forwardDarbouxOp ψ) x y + L.hInv x y * ψ x y = L.eval ψ x y := by
  have hdy : partialY (L.forwardDarbouxOp ψ) x y =
      partialXY ψ x y + (partialY L.b x y * ψ x y + L.b x y * partialY ψ x y) := by
    have h := (hψx.hasDerivAt.add (hb.hasDerivAt.mul hψ.hasDerivAt)).deriv
    change partialY (L.forwardDarbouxOp ψ) x y =
      partialYX ψ x y + (partialY L.b x y * ψ x y + L.b x y * partialY ψ x y) at h
    rw [h, hcomm]
  rw [backwardDarbouxOp_def, hdy]
  simp only [forwardDarbouxOp_def, hInv_def, eval_def, partialXY_def]; ring

/-- Gauge transformation $\bar{\mathcal{L}} = \omega^{-1} \circ \mathcal{L} \circ \omega$ of a
continuous hyperbolic operator $\mathcal{L}$ by a weight function $\omega(x, y)$. -/
noncomputable def gaugeTransform (L : ContinuousHyperbolicOp) (ω : ℝ → ℝ → ℝ) :
    ContinuousHyperbolicOp where
  a x y := L.a x y + partialY ω x y / ω x y
  b x y := L.b x y + partialX ω x y / ω x y
  c x y := L.c x y + L.a x y * (partialX ω x y / ω x y) +
    L.b x y * (partialY ω x y / ω x y) + partialXY ω x y / ω x y

/-- The gauge-transformed operator $\bar{\mathcal{L}} = \text{gaugeTransform } \mathcal{L}\ \omega$
satisfies $(\bar{\mathcal{L}}\psi)(x, y) = \omega(x, y)^{-1} \mathcal{L}(\omega \psi)(x, y)$. -/
theorem gaugeTransform_eval (L : ContinuousHyperbolicOp) (ω ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hω0 : ω x y ≠ 0) (hωy : ∀ x', DifferentiableAt ℝ (ω x') y)
    (hψy : ∀ x', DifferentiableAt ℝ (ψ x') y)
    (hωx : DifferentiableAt ℝ (fun x' ↦ ω x' y) x) (hψx : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x)
    (hωxy : DifferentiableAt ℝ (fun x' ↦ partialY ω x' y) x)
    (hψxy : DifferentiableAt ℝ (fun x' ↦ partialY ψ x' y) x) :
    (L.gaugeTransform ω).eval ψ x y =
      (ω x y)⁻¹ * L.eval (fun x' y' ↦ ω x' y' * ψ x' y') x y := by
  have hpy : (fun x' ↦ partialY (fun x'' y' ↦ ω x'' y' * ψ x'' y') x' y) =
      (fun x' ↦ partialY ω x' y * ψ x' y + ω x' y * partialY ψ x' y) :=
    funext fun x' ↦ partialY_mul (hωy x') (hψy x')
  have hpxy : partialXY (fun x' y' ↦ ω x' y' * ψ x' y') x y =
      (partialXY ω x y * ψ x y + partialY ω x y * partialX ψ x y) +
        (partialX ω x y * partialY ψ x y + ω x y * partialXY ψ x y) := by
    change deriv (fun x' ↦ partialY (fun x'' y' ↦ ω x'' y' * ψ x'' y') x' y) x = _
    rw [hpy]
    exact ((hωxy.hasDerivAt.mul hψx.hasDerivAt).add (hωx.hasDerivAt.mul hψxy.hasDerivAt)).deriv
  rw [eval_def, eval_def, hpxy, partialX_mul hωx hψx, partialY_mul (hωy x) (hψy x)]
  simp only [gaugeTransform, partialXY_def, partialX_def, partialY_def]
  field_simp [hω0]; ring

/-- Gauge invariance of the first Laplace invariant $k = c - a b - a_x$. -/
theorem gaugeTransform_kInv (L : ContinuousHyperbolicOp) (ω : ℝ → ℝ → ℝ) (x y : ℝ)
    (hω0 : ω x y ≠ 0) (ha : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hωxy : DifferentiableAt ℝ (fun x' ↦ partialY ω x' y) x)
    (hωx : DifferentiableAt ℝ (fun x' ↦ ω x' y) x) :
    (L.gaugeTransform ω).kInv x y = L.kInv x y := by
  have hd : partialX (L.gaugeTransform ω).a x y =
      partialX L.a x y +
        (partialXY ω x y * ω x y - partialY ω x y * partialX ω x y) / (ω x y) ^ 2 :=
    (ha.hasDerivAt.add (hωxy.hasDerivAt.div hωx.hasDerivAt hω0)).deriv
  rw [kInv_def, hd]; simp only [kInv_def, gaugeTransform, partialXY_def]
  field_simp [hω0]; ring

/-- Gauge invariance of the second Laplace invariant $h = c - a b - b_y$. -/
theorem gaugeTransform_hInv (L : ContinuousHyperbolicOp) (ω : ℝ → ℝ → ℝ) (x y : ℝ)
    (hω0 : ω x y ≠ 0) (hb : DifferentiableAt ℝ (L.b x) y)
    (hωyx : DifferentiableAt ℝ (partialX ω x) y) (hωy : DifferentiableAt ℝ (ω x) y)
    (hcomm : partialYX ω x y = partialXY ω x y) :
    (L.gaugeTransform ω).hInv x y = L.hInv x y := by
  have hd : partialY (L.gaugeTransform ω).b x y =
      partialY L.b x y +
        (partialXY ω x y * ω x y - partialX ω x y * partialY ω x y) / (ω x y) ^ 2 := by
    have h := (hb.hasDerivAt.add (hωyx.hasDerivAt.div hωy.hasDerivAt hω0)).deriv
    change partialY (L.gaugeTransform ω).b x y =
      partialY L.b x y +
        (partialYX ω x y * ω x y - partialX ω x y * partialY ω x y) / (ω x y) ^ 2 at h
    rw [h, hcomm]
  rw [hInv_def, hd]; simp only [hInv_def, gaugeTransform, partialXY_def]
  field_simp [hω0]; ring

end ContinuousHyperbolicOp

/-! ### Closed-Form General Solutions for Factorized Operators ($h = 0$ and $k = 0$) -/

/-- Closed-form general solution formula for $\mathcal{L}\psi = 0$ when $h = 0$:
$\psi(x, y) = (I(x, y) + Y(y)) e^{-B(x, y)}$. -/
noncomputable def factorizedSolH (B I : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (I x y + Y y) * Real.exp (-B x y)

/-- Definitional unfolding of `factorizedSolH`. -/
@[simp, grind =] theorem factorizedSolH_def (B I : ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (x y : ℝ) :
    factorizedSolH B I Y x y = (I x y + Y y) * Real.exp (-B x y) := by rfl

/-- Closed-form general solution formula for $\mathcal{L}\psi = 0$ when $k = 0$:
$\psi(x, y) = (J(x, y) + X(x)) e^{-A(x, y)}$. -/
noncomputable def factorizedSolK (A J : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (J x y + X x) * Real.exp (-A x y)

/-- Definitional unfolding of `factorizedSolK`. -/
@[simp, grind =] theorem factorizedSolK_def (A J : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x y : ℝ) :
    factorizedSolK A J X x y = (J x y + X x) * Real.exp (-A x y) := by rfl

/-- Applying $\partial_x + b$ to `factorizedSolH B I Y` yields $X(x) e^{-A(x, y)}$. -/
theorem forwardDarbouxOp_factorizedSolH (L : ContinuousHyperbolicOp) (A B I : ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (hB : DifferentiableAt ℝ (fun x' ↦ B x' y) x)
    (hI : DifferentiableAt ℝ (fun x' ↦ I x' y) x) (hdB : partialX B x y = L.b x y)
    (hdI : partialX I x y = X x * Real.exp (B x y - A x y)) :
    L.forwardDarbouxOp (factorizedSolH B I Y) x y = X x * Real.exp (-A x y) := by
  have hd_prod : partialX (factorizedSolH B I Y) x y =
      partialX I x y * Real.exp (-B x y) +
        (I x y + Y y) * (Real.exp (-B x y) * (-partialX B x y)) :=
    ((hI.hasDerivAt.add_const (Y y)).mul (hB.hasDerivAt.neg).exp).deriv
  rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, hd_prod, factorizedSolH_def, hdB, hdI]
  have hexp : Real.exp (B x y - A x y) * Real.exp (-B x y) = Real.exp (-A x y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc X x * Real.exp (B x y - A x y) * Real.exp (-B x y) +
        (I x y + Y y) * (Real.exp (-B x y) * -L.b x y) +
        L.b x y * ((I x y + Y y) * Real.exp (-B x y))
      = X x * (Real.exp (B x y - A x y) * Real.exp (-B x y)) := by ring
    _ = X x * Real.exp (-A x y) := by rw [hexp]

/-- When $h(x, y) = 0$, `factorizedSolH B I Y` satisfies $\mathcal{L}\psi = 0$ at $(x, y)$. -/
theorem eval_factorizedSolH_eq_zero (L : ContinuousHyperbolicOp) (A B I : ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (hB : ∀ y', DifferentiableAt ℝ (fun x' ↦ B x' y') x)
    (hI : ∀ y', DifferentiableAt ℝ (fun x' ↦ I x' y') x)
    (hdB : ∀ y', partialX B x y' = L.b x y')
    (hdI : ∀ y', partialX I x y' = X x * Real.exp (B x y' - A x y'))
    (hA : DifferentiableAt ℝ (A x) y) (hdA : partialY A x y = L.a x y)
    (hsolx : DifferentiableAt ℝ (partialX (factorizedSolH B I Y) x) y)
    (hb : DifferentiableAt ℝ (L.b x) y) (hsoly : DifferentiableAt ℝ (factorizedSolH B I Y x) y)
    (hcomm : partialYX (factorizedSolH B I Y) x y = partialXY (factorizedSolH B I Y) x y)
    (hh : L.hInv x y = 0) :
    L.eval (factorizedSolH B I Y) x y = 0 := by
  rw [← L.backward_forward_add_hInv (factorizedSolH B I Y) x y hsolx hb hsoly hcomm,
    hh, zero_mul, add_zero]
  have hfun : L.forwardDarbouxOp (factorizedSolH B I Y) x =
      (fun y' ↦ X x * Real.exp (-A x y')) :=
    funext fun y' ↦ forwardDarbouxOp_factorizedSolH L A B I X Y x y' (hB y') (hI y') (hdB y')
      (hdI y')
  have hd : partialY (fun x' y' ↦ X x' * Real.exp (-A x' y')) x y =
      X x * (Real.exp (-A x y) * (-partialY A x y)) :=
    ((hA.hasDerivAt.neg.exp).const_mul (X x)).deriv
  rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, partialY_def, hfun]
  change partialY (fun x' y' ↦ X x' * Real.exp (-A x' y')) x y +
      L.a x y * (X x * Real.exp (-A x y)) = 0
  rw [hd, hdA]; ring

/-- Applying $\partial_y + a$ to `factorizedSolK A J X` yields $Y(y) e^{-B(x, y)}$. -/
theorem backwardDarbouxOp_factorizedSolK (L : ContinuousHyperbolicOp) (A B J : ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (hA : DifferentiableAt ℝ (A x) y) (hJ : DifferentiableAt ℝ (J x) y)
    (hdA : partialY A x y = L.a x y)
    (hdJ : partialY J x y = Y y * Real.exp (A x y - B x y)) :
    L.backwardDarbouxOp (factorizedSolK A J X) x y = Y y * Real.exp (-B x y) := by
  have hd_prod : partialY (factorizedSolK A J X) x y =
      partialY J x y * Real.exp (-A x y) +
        (J x y + X x) * (Real.exp (-A x y) * (-partialY A x y)) :=
    ((hJ.hasDerivAt.add_const (X x)).mul (hA.hasDerivAt.neg).exp).deriv
  rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, hd_prod, factorizedSolK_def, hdA, hdJ]
  have hexp : Real.exp (A x y - B x y) * Real.exp (-A x y) = Real.exp (-B x y) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Y y * Real.exp (A x y - B x y) * Real.exp (-A x y) +
        (J x y + X x) * (Real.exp (-A x y) * -L.a x y) +
        L.a x y * ((J x y + X x) * Real.exp (-A x y))
      = Y y * (Real.exp (A x y - B x y) * Real.exp (-A x y)) := by ring
    _ = Y y * Real.exp (-B x y) := by rw [hexp]

/-- When $k(x, y) = 0$, `factorizedSolK A J X` satisfies $\mathcal{L}\psi = 0$ at $(x, y)$. -/
theorem eval_factorizedSolK_eq_zero (L : ContinuousHyperbolicOp) (A B J : ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (hA : ∀ x', DifferentiableAt ℝ (A x') y)
    (hJ : ∀ x', DifferentiableAt ℝ (J x') y) (hdA : ∀ x', partialY A x' y = L.a x' y)
    (hdJ : ∀ x', partialY J x' y = Y y * Real.exp (A x' y - B x' y))
    (hB : DifferentiableAt ℝ (fun x' ↦ B x' y) x) (hdB : partialX B x y = L.b x y)
    (hsoly : DifferentiableAt ℝ (fun x' ↦ partialY (factorizedSolK A J X) x' y) x)
    (ha : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hsolx : DifferentiableAt ℝ (fun x' ↦ factorizedSolK A J X x' y) x)
    (hk : L.kInv x y = 0) :
    L.eval (factorizedSolK A J X) x y = 0 := by
  rw [← L.forward_backward_add_kInv (factorizedSolK A J X) x y hsoly ha hsolx,
    hk, zero_mul, add_zero]
  have hfun : (fun x' ↦ L.backwardDarbouxOp (factorizedSolK A J X) x' y) =
      (fun x' ↦ Y y * Real.exp (-B x' y)) :=
    funext fun x' ↦ backwardDarbouxOp_factorizedSolK L A B J X Y x' y (hA x') (hJ x') (hdA x')
      (hdJ x')
  have hd : partialX (fun x' y' ↦ Y y' * Real.exp (-B x' y')) x y =
      Y y * (Real.exp (-B x y) * (-partialX B x y)) :=
    ((hB.hasDerivAt.neg.exp).const_mul (Y y)).deriv
  rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def, hfun, congr_fun hfun x]
  change partialX (fun x' y' ↦ Y y' * Real.exp (-B x' y')) x y +
      L.b x y * (Y y * Real.exp (-B x y)) = 0
  rw [hd, hdB]; ring

/-! ### Classical Laplace Transformations, Proposition 1, Toda Lattice, and Theorem 1 -/

namespace ContinuousHyperbolicOp

/-- Forward Laplace transformation $\mathcal{L} \mapsto \mathcal{L}_1$ defined by
$\mathcal{D} = \partial_x + b$: $a_1 = a$, $b_1 = b - \partial_x h / h$,
$c_1 = h + a b_1 + \partial_x a$. -/
noncomputable def laplaceForward (L : ContinuousHyperbolicOp) : ContinuousHyperbolicOp where
  a := L.a
  b x y := L.b x y - partialX L.hInv x y / L.hInv x y
  c x y := L.hInv x y + L.a x y * (L.b x y - partialX L.hInv x y / L.hInv x y) +
    partialX L.a x y

/-- Backward Laplace transformation $\mathcal{L} \mapsto \mathcal{L}_{-1}$ defined by
$\mathcal{D}' = \partial_y + a$: $a_{-1} = a - \partial_y k / k$, $b_{-1} = b$,
$c_{-1} = k + a_{-1} b + \partial_y b$. -/
noncomputable def laplaceBackward (L : ContinuousHyperbolicOp) : ContinuousHyperbolicOp where
  a x y := L.a x y - partialY L.kInv x y / L.kInv x y
  b := L.b
  c x y := L.kInv x y + (L.a x y - partialY L.kInv x y / L.kInv x y) * L.b x y +
    partialY L.b x y

/-- First Toda lattice relation for the forward Laplace transformation: $k_1 = h_0$. -/
theorem laplaceForward_kInv (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.laplaceForward.kInv x y = L.hInv x y := by
  simp only [kInv_def, laplaceForward]; ring

/-- First Toda lattice relation for the backward Laplace transformation: $h_{-1} = k_0$. -/
theorem laplaceBackward_hInv (L : ContinuousHyperbolicOp) (x y : ℝ) :
    L.laplaceBackward.hInv x y = L.kInv x y := by
  simp only [hInv_def, laplaceBackward]; ring

/-- Second Toda lattice relation (continuous two-dimensional Toda lattice) for the forward
Laplace transformation:
$h_1(x, y) = 2 h_0(x, y) - k_0(x, y) + \partial_x \partial_y (\ln h_0)(x, y)$. -/
theorem laplaceForward_hInv (L : ContinuousHyperbolicOp) (x y : ℝ)
    (hb : DifferentiableAt ℝ (L.b x) y) (hhx_y : DifferentiableAt ℝ (partialX L.hInv x) y)
    (hhy_all : ∀ x', DifferentiableAt ℝ (L.hInv x') y) (hh0_all : ∀ x', L.hInv x' y ≠ 0)
    (hhy_x : DifferentiableAt ℝ (fun x' ↦ partialY L.hInv x' y) x)
    (hh_x : DifferentiableAt ℝ (fun x' ↦ L.hInv x' y) x)
    (hcomm : partialYX L.hInv x y = partialXY L.hInv x y) :
    L.laplaceForward.hInv x y =
      2 * L.hInv x y - L.kInv x y + partialXY (fun x' y' ↦ Real.log (L.hInv x' y')) x y := by
  have hdb1 : partialY L.laplaceForward.b x y =
      partialY L.b x y -
        (partialXY L.hInv x y * L.hInv x y - partialX L.hInv x y * partialY L.hInv x y) /
          (L.hInv x y) ^ 2 := by
    have h := (hb.hasDerivAt.sub (hhx_y.hasDerivAt.div (hhy_all x).hasDerivAt (hh0_all x))).deriv
    change partialY L.laplaceForward.b x y =
      partialY L.b x y -
        (partialYX L.hInv x y * L.hInv x y - partialX L.hInv x y * partialY L.hInv x y) /
          (L.hInv x y) ^ 2 at h
    rw [h, hcomm]
  rw [partialXY_log hhy_all hh0_all hhy_x hh_x, hInv_def, hdb1]
  change (L.hInv x y + L.a x y * (L.b x y - partialX L.hInv x y / L.hInv x y) +
      partialX L.a x y) - L.a x y * (L.b x y - partialX L.hInv x y / L.hInv x y) -
    (partialY L.b x y -
      (partialXY L.hInv x y * L.hInv x y - partialX L.hInv x y * partialY L.hInv x y) /
        L.hInv x y ^ 2) = _
  have hdiff := L.hInv_sub_kInv x y
  linear_combination -hdiff

/-- Second Toda lattice relation for the backward Laplace transformation:
$k_{-1}(x, y) = 2 k_0(x, y) - h_0(x, y) + \partial_x \partial_y (\ln k_0)(x, y)$. -/
theorem laplaceBackward_kInv (L : ContinuousHyperbolicOp) (x y : ℝ)
    (ha : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hky_x : DifferentiableAt ℝ (fun x' ↦ partialY L.kInv x' y) x)
    (hky_all : ∀ x', DifferentiableAt ℝ (L.kInv x') y) (hk0_all : ∀ x', L.kInv x' y ≠ 0)
    (hk_x : DifferentiableAt ℝ (fun x' ↦ L.kInv x' y) x) :
    L.laplaceBackward.kInv x y =
      2 * L.kInv x y - L.hInv x y + partialXY (fun x' y' ↦ Real.log (L.kInv x' y')) x y := by
  have hda1 : partialX L.laplaceBackward.a x y =
      partialX L.a x y -
        (partialXY L.kInv x y * L.kInv x y - partialY L.kInv x y * partialX L.kInv x y) /
          (L.kInv x y) ^ 2 :=
    (ha.hasDerivAt.sub (hky_x.hasDerivAt.div hk_x.hasDerivAt (hk0_all x))).deriv
  rw [partialXY_log hky_all hk0_all hky_x hk_x, kInv_def, hda1]
  change (L.kInv x y + (L.a x y - partialY L.kInv x y / L.kInv x y) * L.b x y +
      partialY L.b x y) - (L.a x y - partialY L.kInv x y / L.kInv x y) * L.b x y -
    (partialX L.a x y -
      (partialXY L.kInv x y * L.kInv x y - partialY L.kInv x y * partialX L.kInv x y) /
        L.kInv x y ^ 2) = _
  have hdiff := L.hInv_sub_kInv x y
  linear_combination hdiff

/-- Forward Darboux-Laplace operator intertwining identity
$\mathcal{L}_1 (\mathcal{D} \psi) = \hat{\mathcal{D}} (\mathcal{L} \psi)$. -/
theorem laplaceForward_intertwine (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hψx_y : ∀ x', DifferentiableAt ℝ (partialX ψ x') y)
    (hb_y : ∀ x', DifferentiableAt ℝ (L.b x') y) (hψ_y : ∀ x', DifferentiableAt ℝ (ψ x') y)
    (hcomm : ∀ x', partialYX ψ x' y = partialXY ψ x' y)
    (hDψ_y : DifferentiableAt ℝ (fun x' ↦ partialY (L.forwardDarbouxOp ψ) x' y) x)
    (ha_x : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hDψ_x : DifferentiableAt ℝ (fun x' ↦ L.forwardDarbouxOp ψ x' y) x)
    (hLψ_x : DifferentiableAt ℝ (fun x' ↦ L.eval ψ x' y) x)
    (hh_x : DifferentiableAt ℝ (fun x' ↦ L.hInv x' y) x)
    (hψ_x : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x) (hh0 : L.hInv x y ≠ 0) :
    L.laplaceForward.eval (L.forwardDarbouxOp ψ) x y =
      L.laplaceForward.forwardDarbouxOp (L.eval ψ) x y := by
  have hfac1 : L.laplaceForward.eval (L.forwardDarbouxOp ψ) x y =
      L.laplaceForward.forwardDarbouxOp (L.backwardDarbouxOp (L.forwardDarbouxOp ψ)) x y +
        L.hInv x y * L.forwardDarbouxOp ψ x y := by
    have h := (L.laplaceForward.forward_backward_add_kInv (L.forwardDarbouxOp ψ) x y
      hDψ_y ha_x hDψ_x).symm
    rw [laplaceForward_kInv] at h; exact h
  have hbf : (fun x' ↦ L.backwardDarbouxOp (L.forwardDarbouxOp ψ) x' y) =
      (fun x' ↦ L.eval ψ x' y - L.hInv x' y * ψ x' y) := funext fun x' ↦ by
    have h := L.backward_forward_add_hInv ψ x' y (hψx_y x') (hb_y x') (hψ_y x') (hcomm x')
    linarith
  have hd_bf : partialX (L.backwardDarbouxOp (L.forwardDarbouxOp ψ)) x y =
      partialX (L.eval ψ) x y - (partialX L.hInv x y * ψ x y + L.hInv x y * partialX ψ x y) := by
    change deriv (fun x' ↦ L.backwardDarbouxOp (L.forwardDarbouxOp ψ) x' y) x = _
    rw [hbf]; exact (hLψ_x.hasDerivAt.sub (hh_x.hasDerivAt.mul hψ_x.hasDerivAt)).deriv
  rw [hfac1, forwardDarbouxOp_def, hd_bf, congr_fun hbf x]
  simp only [forwardDarbouxOp_def, laplaceForward]; field_simp [hh0]; ring

/-- Backward Darboux-Laplace operator intertwining identity
$\mathcal{L}_{-1} (\mathcal{D}' \psi) = \hat{\mathcal{D}}' (\mathcal{L} \psi)$. -/
theorem laplaceBackward_intertwine (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hψy_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ partialY ψ x' y') x)
    (ha_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ L.a x' y') x)
    (hψ_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ ψ x' y') x)
    (hDψ_x : DifferentiableAt ℝ (partialX (L.backwardDarbouxOp ψ) x) y)
    (hb_y : DifferentiableAt ℝ (L.b x) y)
    (hDψ_y : DifferentiableAt ℝ (L.backwardDarbouxOp ψ x) y)
    (hcommD : partialYX (L.backwardDarbouxOp ψ) x y = partialXY (L.backwardDarbouxOp ψ) x y)
    (hLψ_y : DifferentiableAt ℝ (L.eval ψ x) y) (hk_y : DifferentiableAt ℝ (L.kInv x) y)
    (hψ_y : DifferentiableAt ℝ (ψ x) y) (hk0 : L.kInv x y ≠ 0) :
    L.laplaceBackward.eval (L.backwardDarbouxOp ψ) x y =
      L.laplaceBackward.backwardDarbouxOp (L.eval ψ) x y := by
  have hfac1 : L.laplaceBackward.eval (L.backwardDarbouxOp ψ) x y =
      L.laplaceBackward.backwardDarbouxOp (L.forwardDarbouxOp (L.backwardDarbouxOp ψ)) x y +
        L.kInv x y * L.backwardDarbouxOp ψ x y := by
    have h := (L.laplaceBackward.backward_forward_add_hInv (L.backwardDarbouxOp ψ) x y
      hDψ_x hb_y hDψ_y hcommD).symm
    rw [laplaceBackward_hInv] at h; exact h
  have hfb : (fun y' ↦ L.forwardDarbouxOp (L.backwardDarbouxOp ψ) x y') =
      (fun y' ↦ L.eval ψ x y' - L.kInv x y' * ψ x y') := funext fun y' ↦ by
    have h := L.forward_backward_add_kInv ψ x y' (hψy_x y') (ha_x y') (hψ_x y')
    linarith
  have hd_fb : partialY (L.forwardDarbouxOp (L.backwardDarbouxOp ψ)) x y =
      partialY (L.eval ψ) x y - (partialY L.kInv x y * ψ x y + L.kInv x y * partialY ψ x y) := by
    change deriv (fun y' ↦ L.forwardDarbouxOp (L.backwardDarbouxOp ψ) x y') y = _
    rw [hfb]; exact (hLψ_y.hasDerivAt.sub (hk_y.hasDerivAt.mul hψ_y.hasDerivAt)).deriv
  rw [hfac1, backwardDarbouxOp_def, hd_fb, congr_fun hfb y]
  simp only [backwardDarbouxOp_def, laplaceBackward]; field_simp [hk0]; ring

/-- The inverse forward Darboux operator $-h^{-1}(\partial_y + a)$. -/
noncomputable def forwardDarbouxInvOp (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(L.hInv x y)⁻¹ * L.backwardDarbouxOp φ x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.forwardDarbouxInvOp`. -/
@[simp, grind =] theorem forwardDarbouxInvOp_def (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (x y : ℝ) : L.forwardDarbouxInvOp φ x y = -(L.hInv x y)⁻¹ * L.backwardDarbouxOp φ x y := by rfl

/-- The inverse backward Darboux operator $-k^{-1}(\partial_x + b)$. -/
noncomputable def backwardDarbouxInvOp (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(L.kInv x y)⁻¹ * L.forwardDarbouxOp φ x y

/-- Definitional unfolding of `ContinuousHyperbolicOp.backwardDarbouxInvOp`. -/
@[simp, grind =] theorem backwardDarbouxInvOp_def (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (x y : ℝ) : L.backwardDarbouxInvOp φ x y = -(L.kInv x y)⁻¹ * L.forwardDarbouxOp φ x y := by rfl

/-- Invertibility of $\mathcal{D} = \partial_x + b$ on $\ker \mathcal{L}$ when $h \ne 0$:
$-h^{-1}(\partial_y + a)(\partial_x + b)\psi = \psi$. -/
theorem forwardDarbouxInvOp_forwardDarbouxOp (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (x y : ℝ) (hψx : DifferentiableAt ℝ (partialX ψ x) y) (hb : DifferentiableAt ℝ (L.b x) y)
    (hψ : DifferentiableAt ℝ (ψ x) y) (hcomm : partialYX ψ x y = partialXY ψ x y)
    (hsol : L.eval ψ x y = 0) (hh0 : L.hInv x y ≠ 0) :
    L.forwardDarbouxInvOp (L.forwardDarbouxOp ψ) x y = ψ x y := by
  have hfac := L.backward_forward_add_hInv ψ x y hψx hb hψ hcomm
  rw [hsol] at hfac
  have hback : L.backwardDarbouxOp (L.forwardDarbouxOp ψ) x y = -L.hInv x y * ψ x y := by linarith
  rw [forwardDarbouxInvOp_def, hback]; field_simp [hh0]

/-- Invertibility of $\mathcal{D}' = \partial_y + a$ on $\ker \mathcal{L}$ when $k \ne 0$:
$-k^{-1}(\partial_x + b)(\partial_y + a)\psi = \psi$. -/
theorem backwardDarbouxInvOp_backwardDarbouxOp (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (x y : ℝ) (hψy : DifferentiableAt ℝ (fun x' ↦ partialY ψ x' y) x)
    (ha : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hψ : DifferentiableAt ℝ (fun x' ↦ ψ x' y) x)
    (hsol : L.eval ψ x y = 0) (hk0 : L.kInv x y ≠ 0) :
    L.backwardDarbouxInvOp (L.backwardDarbouxOp ψ) x y = ψ x y := by
  have hfac := L.forward_backward_add_kInv ψ x y hψy ha hψ
  rw [hsol] at hfac
  have hforw : L.forwardDarbouxOp (L.backwardDarbouxOp ψ) x y = -L.kInv x y * ψ x y := by linarith
  rw [backwardDarbouxInvOp_def, hforw]; field_simp [hk0]

/-- Right-inverse identity for `forwardDarbouxInvOp`: if $\mathcal{L}_1 \varphi = 0$ and
$h \ne 0$, then $(\partial_x + b)(-h^{-1}(\partial_y + a)\varphi) = \varphi$. -/
theorem forwardDarbouxOp_forwardDarbouxInvOp (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (x y : ℝ) (hh_x : DifferentiableAt ℝ (fun x' ↦ L.hInv x' y) x)
    (hφy_x : DifferentiableAt ℝ (fun x' ↦ partialY φ x' y) x)
    (ha_x : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hφ_x : DifferentiableAt ℝ (fun x' ↦ φ x' y) x) (hh0 : L.hInv x y ≠ 0)
    (hsol1 : L.laplaceForward.eval φ x y = 0) :
    L.forwardDarbouxOp (L.forwardDarbouxInvOp φ) x y = φ x y := by
  have hfac1 := L.laplaceForward.forward_backward_add_kInv φ x y hφy_x ha_x hφ_x
  rw [laplaceForward_kInv, hsol1] at hfac1
  have hback_x : DifferentiableAt ℝ (fun x' ↦ L.backwardDarbouxOp φ x' y) x :=
    hφy_x.add (ha_x.mul hφ_x)
  have hd_inv : partialX (L.forwardDarbouxInvOp φ) x y =
      -((partialX (L.backwardDarbouxOp φ) x y * L.hInv x y -
          L.backwardDarbouxOp φ x y * partialX L.hInv x y) / (L.hInv x y) ^ 2) := by
    have hfun : (fun x' ↦ L.forwardDarbouxInvOp φ x' y) =
        (fun x' ↦ -(L.backwardDarbouxOp φ x' y / L.hInv x' y)) := by
      ext x'; simp only [forwardDarbouxInvOp_def]; ring
    change deriv (fun x' ↦ L.forwardDarbouxInvOp φ x' y) x = _
    rw [hfun]; exact ((hback_x.hasDerivAt.div hh_x.hasDerivAt hh0).neg).deriv
  have hforw1 : partialX (L.backwardDarbouxOp φ) x y =
      -L.hInv x y * φ x y -
        (L.b x y - partialX L.hInv x y / L.hInv x y) * L.backwardDarbouxOp φ x y := by
    change L.laplaceForward.forwardDarbouxOp (L.backwardDarbouxOp φ) x y +
        L.hInv x y * φ x y = 0 at hfac1
    rw [forwardDarbouxOp_def] at hfac1
    change partialX (L.backwardDarbouxOp φ) x y +
      (L.b x y - partialX L.hInv x y / L.hInv x y) * L.backwardDarbouxOp φ x y +
      L.hInv x y * φ x y = 0 at hfac1
    linarith
  rw [forwardDarbouxOp_def, hd_inv, forwardDarbouxInvOp_def, hforw1]; field_simp [hh0]; ring

/-- The inverse forward Darboux operator `-h⁻¹ (∂_y + a)` maps any solution of
$\mathcal{L}_1 \varphi = 0$ to a solution of $\mathcal{L}\psi = 0$. -/
theorem eval_forwardDarbouxInvOp_eq_zero (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hh_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ L.hInv x' y') x)
    (hφy_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ partialY φ x' y') x)
    (ha_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ L.a x' y') x)
    (hφ_x : ∀ y', DifferentiableAt ℝ (fun x' ↦ φ x' y') x)
    (hh0 : ∀ y', L.hInv x y' ≠ 0) (hsol1 : ∀ y', L.laplaceForward.eval φ x y' = 0)
    (hinv_xy : DifferentiableAt ℝ (partialX (L.forwardDarbouxInvOp φ) x) y)
    (hb_y : DifferentiableAt ℝ (L.b x) y)
    (hinv_y : DifferentiableAt ℝ (L.forwardDarbouxInvOp φ x) y)
    (hcomm : partialYX (L.forwardDarbouxInvOp φ) x y = partialXY (L.forwardDarbouxInvOp φ) x y) :
    L.eval (L.forwardDarbouxInvOp φ) x y = 0 := by
  rw [← L.backward_forward_add_hInv (L.forwardDarbouxInvOp φ) x y hinv_xy hb_y hinv_y hcomm]
  have hfun : L.forwardDarbouxOp (L.forwardDarbouxInvOp φ) x = φ x :=
    funext fun y' ↦ L.forwardDarbouxOp_forwardDarbouxInvOp φ x y' (hh_x y') (hφy_x y') (ha_x y')
      (hφ_x y') (hh0 y') (hsol1 y')
  have hback : L.backwardDarbouxOp (L.forwardDarbouxOp (L.forwardDarbouxInvOp φ)) x y =
      L.backwardDarbouxOp φ x y := by
    rw [backwardDarbouxOp_def, backwardDarbouxOp_def, partialY_def, partialY_def, hfun]
  rw [hback, forwardDarbouxInvOp_def]
  have h0 := hh0 y; field_simp [h0]; ring

/-- Right-inverse identity for `backwardDarbouxInvOp`: if $\mathcal{L}_{-1} \varphi = 0$ and
$k \ne 0$, then $(\partial_y + a)(-k^{-1}(\partial_x + b)\varphi) = \varphi$. -/
theorem backwardDarbouxOp_backwardDarbouxInvOp (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ)
    (x y : ℝ) (hk_y : DifferentiableAt ℝ (L.kInv x) y)
    (hφx_y : DifferentiableAt ℝ (partialX φ x) y) (hb_y : DifferentiableAt ℝ (L.b x) y)
    (hφ_y : DifferentiableAt ℝ (φ x) y) (hcomm : partialYX φ x y = partialXY φ x y)
    (hk0 : L.kInv x y ≠ 0) (hsol1 : L.laplaceBackward.eval φ x y = 0) :
    L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) x y = φ x y := by
  have hfac1 := L.laplaceBackward.backward_forward_add_hInv φ x y hφx_y hb_y hφ_y hcomm
  rw [laplaceBackward_hInv, hsol1] at hfac1
  have hforw_y : DifferentiableAt ℝ (L.forwardDarbouxOp φ x) y := hφx_y.add (hb_y.mul hφ_y)
  have hd_inv : partialY (L.backwardDarbouxInvOp φ) x y =
      -((partialY (L.forwardDarbouxOp φ) x y * L.kInv x y -
          L.forwardDarbouxOp φ x y * partialY L.kInv x y) / (L.kInv x y) ^ 2) := by
    have hfun : L.backwardDarbouxInvOp φ x =
        (fun y' ↦ -(L.forwardDarbouxOp φ x y' / L.kInv x y')) := by
      ext y'; simp only [backwardDarbouxInvOp_def]; ring
    change deriv (L.backwardDarbouxInvOp φ x) y = _
    rw [hfun]; exact ((hforw_y.hasDerivAt.div hk_y.hasDerivAt hk0).neg).deriv
  have hback1 : partialY (L.forwardDarbouxOp φ) x y =
      -L.kInv x y * φ x y -
        (L.a x y - partialY L.kInv x y / L.kInv x y) * L.forwardDarbouxOp φ x y := by
    change L.laplaceBackward.backwardDarbouxOp (L.forwardDarbouxOp φ) x y +
        L.kInv x y * φ x y = 0 at hfac1
    rw [backwardDarbouxOp_def] at hfac1
    change partialY (L.forwardDarbouxOp φ) x y +
      (L.a x y - partialY L.kInv x y / L.kInv x y) * L.forwardDarbouxOp φ x y +
      L.kInv x y * φ x y = 0 at hfac1
    linarith
  rw [backwardDarbouxOp_def, hd_inv, backwardDarbouxInvOp_def, hback1]; field_simp [hk0]; ring

/-- The inverse backward Darboux operator `-k⁻¹ (∂_x + b)` maps any solution of
$\mathcal{L}_{-1} \varphi = 0$ to a solution of $\mathcal{L}\psi = 0$. -/
theorem eval_backwardDarbouxInvOp_eq_zero (L : ContinuousHyperbolicOp) (φ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hk_y : ∀ x', DifferentiableAt ℝ (L.kInv x') y)
    (hφx_y : ∀ x', DifferentiableAt ℝ (partialX φ x') y)
    (hb_y : ∀ x', DifferentiableAt ℝ (L.b x') y) (hφ_y : ∀ x', DifferentiableAt ℝ (φ x') y)
    (hcomm : ∀ x', partialYX φ x' y = partialXY φ x' y) (hk0 : ∀ x', L.kInv x' y ≠ 0)
    (hsol1 : ∀ x', L.laplaceBackward.eval φ x' y = 0)
    (hinv_yx : DifferentiableAt ℝ (fun x' ↦ partialY (L.backwardDarbouxInvOp φ) x' y) x)
    (ha_x : DifferentiableAt ℝ (fun x' ↦ L.a x' y) x)
    (hinv_x : DifferentiableAt ℝ (fun x' ↦ L.backwardDarbouxInvOp φ x' y) x) :
    L.eval (L.backwardDarbouxInvOp φ) x y = 0 := by
  rw [← L.forward_backward_add_kInv (L.backwardDarbouxInvOp φ) x y hinv_yx ha_x hinv_x]
  have hfun : (fun x' ↦ L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) x' y) =
      (fun x' ↦ φ x' y) :=
    funext fun x' ↦ L.backwardDarbouxOp_backwardDarbouxInvOp φ x' y (hk_y x') (hφx_y x') (hb_y x')
      (hφ_y x') (hcomm x') (hk0 x') (hsol1 x')
  have hforw : L.forwardDarbouxOp (L.backwardDarbouxOp (L.backwardDarbouxInvOp φ)) x y =
      L.forwardDarbouxOp φ x y := by
    rw [forwardDarbouxOp_def, partialX_def, hfun, congr_fun hfun x]; rfl
  rw [hforw, backwardDarbouxInvOp_def]
  have h0 := hk0 x; field_simp [h0]; ring

/-- The $r$-th forward Laplace transform $\mathcal{L}_r$ in the Laplace series of $\mathcal{L}$. -/
noncomputable def laplaceSeriesPos (L : ContinuousHyperbolicOp) : ℕ → ContinuousHyperbolicOp
  | 0 => L
  | r + 1 => (laplaceSeriesPos L r).laplaceForward

/-- Shift identity `(L.laplaceForward).laplaceSeriesPos r = L.laplaceSeriesPos (r + 1)`. -/
theorem laplaceForward_laplaceSeriesPos (L : ContinuousHyperbolicOp) (r : ℕ) :
    L.laplaceForward.laplaceSeriesPos r = L.laplaceSeriesPos (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [laplaceSeriesPos, ih]

/-- The $s$-th backward Laplace transform $\mathcal{L}_{-s}$ in the Laplace series of
$\mathcal{L}$. -/
noncomputable def laplaceSeriesNeg (L : ContinuousHyperbolicOp) : ℕ → ContinuousHyperbolicOp
  | 0 => L
  | s + 1 => (laplaceSeriesNeg L s).laplaceBackward

/-- Shift identity `(L.laplaceBackward).laplaceSeriesNeg s = L.laplaceSeriesNeg (s + 1)`. -/
theorem laplaceBackward_laplaceSeriesNeg (L : ContinuousHyperbolicOp) (s : ℕ) :
    L.laplaceBackward.laplaceSeriesNeg s = L.laplaceSeriesNeg (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih => simp [laplaceSeriesNeg, ih]

end ContinuousHyperbolicOp

/-- Iterated inverse Laplace cascade operator in the positive direction:
$\psi_0 = -h_0^{-1}(\partial_y + a_0)(\cdots(-h_{r-1}^{-1}(\partial_y + a_{r-1})\psi_r))$. -/
noncomputable def contCascadeInvPos (L : ContinuousHyperbolicOp) :
    ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, ψ => ψ
  | r + 1, ψ => L.forwardDarbouxInvOp (contCascadeInvPos L.laplaceForward r ψ)

/-- Iterated inverse Laplace cascade operator in the negative direction:
$\psi_0 = -k_0^{-1}(\partial_x + b_0)(\cdots(-k_{-s+1}^{-1}(\partial_x + b_{-s+1})\psi_{-s}))$. -/
noncomputable def contCascadeInvNeg (L : ContinuousHyperbolicOp) :
    ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, ψ => ψ
  | s + 1, ψ => L.backwardDarbouxInvOp (contCascadeInvNeg L.laplaceBackward s ψ)

/-- Step-by-step well-posedness and smoothness predicate for the positive Laplace cascade of length
`r` applied to a seed solution `ψ_r`. -/
def ValidPosCascade : ℕ → ContinuousHyperbolicOp → (ℝ → ℝ → ℝ) → Prop
  | 0, _, _ => True
  | r + 1, L, ψ =>
      ValidPosCascade r L.laplaceForward ψ ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ L.hInv x' y) x) ∧
      (∀ x y, DifferentiableAt ℝ
        (fun x' ↦ partialY (contCascadeInvPos L.laplaceForward r ψ) x' y) x) ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ L.a x' y) x) ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ contCascadeInvPos L.laplaceForward r ψ x' y) x) ∧
      (∀ x y, L.hInv x y ≠ 0) ∧
      (∀ x y, DifferentiableAt ℝ (partialX (contCascadeInvPos L (r + 1) ψ) x) y) ∧
      (∀ x y, DifferentiableAt ℝ (L.b x) y) ∧
      (∀ x y, DifferentiableAt ℝ (contCascadeInvPos L (r + 1) ψ x) y) ∧
      (∀ x y, partialYX (contCascadeInvPos L (r + 1) ψ) x y =
        partialXY (contCascadeInvPos L (r + 1) ψ) x y)

/-- Step-by-step well-posedness and smoothness predicate for the negative Laplace cascade of length
`s` applied to a seed solution `ψ_{-s}`. -/
def ValidNegCascade : ℕ → ContinuousHyperbolicOp → (ℝ → ℝ → ℝ) → Prop
  | 0, _, _ => True
  | s + 1, L, ψ =>
      ValidNegCascade s L.laplaceBackward ψ ∧
      (∀ x y, DifferentiableAt ℝ (L.kInv x) y) ∧
      (∀ x y, DifferentiableAt ℝ (partialX (contCascadeInvNeg L.laplaceBackward s ψ) x) y) ∧
      (∀ x y, DifferentiableAt ℝ (L.b x) y) ∧
      (∀ x y, DifferentiableAt ℝ (contCascadeInvNeg L.laplaceBackward s ψ x) y) ∧
      (∀ x y, partialYX (contCascadeInvNeg L.laplaceBackward s ψ) x y =
        partialXY (contCascadeInvNeg L.laplaceBackward s ψ) x y) ∧
      (∀ x y, L.kInv x y ≠ 0) ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ partialY (contCascadeInvNeg L (s + 1) ψ) x' y) x) ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ L.a x' y) x) ∧
      (∀ x y, DifferentiableAt ℝ (fun x' ↦ contCascadeInvNeg L (s + 1) ψ x' y) x)

/-- Positive Laplace cascade solution theorem: if $\psi_r$ is a solution of
$\mathcal{L}_r \psi_r = 0$, then `contCascadeInvPos L r ψ_r` is a solution of
$\mathcal{L}\psi_0 = 0$. -/
theorem isSolution_contCascadeInvPos (r : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hvalid : ValidPosCascade r L ψ) (hsol : (L.laplaceSeriesPos r).IsSolution ψ) :
    L.IsSolution (contCascadeInvPos L r ψ) := by
  induction r generalizing L with
  | zero => exact hsol
  | succ r ih =>
    rcases hvalid with ⟨hrec, hh_x, hφy_x, ha_x, hφ_x, hh0, hinv_xy, hb_y, hinv_y, hcomm⟩
    have hsol_shift : (L.laplaceForward.laplaceSeriesPos r).IsSolution ψ := by
      rw [L.laplaceForward_laplaceSeriesPos r]; exact hsol
    have hsol1 := ih L.laplaceForward hrec hsol_shift
    intro x y
    exact L.eval_forwardDarbouxInvOp_eq_zero (contCascadeInvPos L.laplaceForward r ψ) x y
      (hh_x x) (hφy_x x) (ha_x x) (hφ_x x) (hh0 x) (hsol1 x)
      (hinv_xy x y) (hb_y x y) (hinv_y x y) (hcomm x y)

/-- Negative Laplace cascade solution theorem: if $\psi_{-s}$ is a solution of
$\mathcal{L}_{-s} \psi_{-s} = 0$, then `contCascadeInvNeg L s ψ_{-s}` is a solution of
$\mathcal{L}\psi_0 = 0$. -/
theorem isSolution_contCascadeInvNeg (s : ℕ) (L : ContinuousHyperbolicOp) (ψ : ℝ → ℝ → ℝ)
    (hvalid : ValidNegCascade s L ψ) (hsol : (L.laplaceSeriesNeg s).IsSolution ψ) :
    L.IsSolution (contCascadeInvNeg L s ψ) := by
  induction s generalizing L with
  | zero => exact hsol
  | succ s ih =>
    rcases hvalid with ⟨hrec, hk_y, hφx_y, hb_y, hφ_y, hcomm, hk0, hinv_yx, ha_x, hinv_x⟩
    have hsol_shift : (L.laplaceBackward.laplaceSeriesNeg s).IsSolution ψ := by
      rw [L.laplaceBackward_laplaceSeriesNeg s]; exact hsol
    have hsol1 := ih L.laplaceBackward hrec hsol_shift
    intro x y
    exact L.eval_backwardDarbouxInvOp_eq_zero (contCascadeInvNeg L.laplaceBackward s ψ) x y
      (fun x' ↦ hk_y x' y) (fun x' ↦ hφx_y x' y) (fun x' ↦ hb_y x' y)
      (fun x' ↦ hφ_y x' y) (fun x' ↦ hcomm x' y) (fun x' ↦ hk0 x' y)
      (fun x' ↦ hsol1 x' y) (hinv_yx x y) (ha_x x y) (hinv_x x y)

/-! ### Section 3: Continuous Darboux Derivative Expansion, Remark 2, and Example 1 -/

/-- The continuous Darboux derivative expansion of orders $(s, r)$ in arbitrary single-variable
functions $X(x)$ and $Y(y)$:
$\psi(x, y) = \sum_{i=0}^s A_i(x, y) X^{(i)}(x) + \sum_{j=0}^r B_j(x, y) Y^{(j)}(y)$. -/
noncomputable def continuousDarbouxExpansion {r s : ℕ}
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∑ i : Fin (s + 1), A i x y * (deriv^[i.val] X x)) +
    (∑ j : Fin (r + 1), B j x y * (deriv^[j.val] Y y))

/-- Definitional unfolding of `continuousDarbouxExpansion`. -/
@[simp, grind =] theorem continuousDarbouxExpansion_def {r s : ℕ}
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) :
    continuousDarbouxExpansion A B X Y x y =
      (∑ i : Fin (s + 1), A i x y * (deriv^[i.val] X x)) +
        (∑ j : Fin (r + 1), B j x y * (deriv^[j.val] Y y)) := by rfl

/-- Order-`(0, 0)` specialization of `continuousDarbouxExpansion`:
$\psi(x, y) = A_0(x, y) X(x) + B_0(x, y) Y(y)$. -/
theorem continuousDarbouxExpansion_zero_zero
    (A : Fin 1 → ℝ → ℝ → ℝ) (B : Fin 1 → ℝ → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) :
    continuousDarbouxExpansion A B X Y x y = A 0 x y * X x + B 0 x y * Y y := by
  simp [continuousDarbouxExpansion]

/-- Action of a continuous hyperbolic operator $\mathcal{L}_0$ on an order-`(0, 0)` Darboux
expansion $\psi(x, y) = A(x, y) X(x) + B(x, y) Y(y)$. -/
theorem eval_order_zero_expansion (L₀ : ContinuousHyperbolicOp) (A B : ℝ → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (hAy : ∀ x', DifferentiableAt ℝ (A x') y)
    (hBy : ∀ x', DifferentiableAt ℝ (B x') y)
    (hAx : DifferentiableAt ℝ (fun x' ↦ A x' y) x)
    (hBx : DifferentiableAt ℝ (fun x' ↦ B x' y) x)
    (hAxy : DifferentiableAt ℝ (fun x' ↦ partialY A x' y) x)
    (hBxy : DifferentiableAt ℝ (fun x' ↦ partialY B x' y) x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y y) :
    L₀.eval (fun x' y' ↦ A x' y' * X x' + B x' y' * Y y') x y =
      L₀.backwardDarbouxOp A x y * deriv X x + L₀.eval A x y * X x +
        L₀.forwardDarbouxOp B x y * deriv Y y + L₀.eval B x y * Y y := by
  have hpy : (fun x' ↦ partialY (fun x'' y' ↦ A x'' y' * X x'' + B x'' y' * Y y') x' y) =
      (fun x' ↦ partialY A x' y * X x' + (partialY B x' y * Y y + B x' y * deriv Y y)) :=
    funext fun x' ↦ (((hAy x').hasDerivAt.mul_const (X x')).add
      ((hBy x').hasDerivAt.mul hY.hasDerivAt)).deriv
  have hpxy : partialXY (fun x' y' ↦ A x' y' * X x' + B x' y' * Y y') x y =
      (partialXY A x y * X x + partialY A x y * deriv X x) +
        (partialXY B x y * Y y + partialX B x y * deriv Y y) := by
    change deriv (fun x' ↦ partialY (fun x'' y' ↦ A x'' y' * X x'' + B x'' y' * Y y') x' y) x = _
    rw [hpy]
    exact ((hAxy.hasDerivAt.mul hX.hasDerivAt).add
      ((hBxy.hasDerivAt.mul_const (Y y)).add (hBx.hasDerivAt.mul_const (deriv Y y)))).deriv
  have hpx : partialX (fun x' y' ↦ A x' y' * X x' + B x' y' * Y y') x y =
      (partialX A x y * X x + A x y * deriv X x) + partialX B x y * Y y :=
    ((hAx.hasDerivAt.mul hX.hasDerivAt).add (hBx.hasDerivAt.mul_const (Y y))).deriv
  have hpy_at : partialY (fun x' y' ↦ A x' y' * X x' + B x' y' * Y y') x y =
      partialY A x y * X x + (partialY B x y * Y y + B x y * deriv Y y) := congr_fun hpy x
  rw [ContinuousHyperbolicOp.eval_def, ContinuousHyperbolicOp.backwardDarbouxOp_def,
    ContinuousHyperbolicOp.forwardDarbouxOp_def, ContinuousHyperbolicOp.eval_def,
    ContinuousHyperbolicOp.eval_def, hpxy, hpx, hpy_at]
  ring

/-- Characterization of order-`(0, 0)` Darboux solutions $\psi = A X + B Y$:
$\mathcal{L}_0(A X + B Y)(x, y) = 0$ for all differentiable $X, Y$ if and only if
$(\partial_y + a_0) A = 0$, $(\partial_x + b_0) B = 0$, $\mathcal{L}_0 A = 0$, and
$\mathcal{L}_0 B = 0$ at $(x, y)$. -/
theorem eval_order_zero_expansion_eq_zero_iff (L₀ : ContinuousHyperbolicOp) (A B : ℝ → ℝ → ℝ)
    (x y : ℝ) (hAy : ∀ x', DifferentiableAt ℝ (A x') y)
    (hBy : ∀ x', DifferentiableAt ℝ (B x') y)
    (hAx : DifferentiableAt ℝ (fun x' ↦ A x' y) x)
    (hBx : DifferentiableAt ℝ (fun x' ↦ B x' y) x)
    (hAxy : DifferentiableAt ℝ (fun x' ↦ partialY A x' y) x)
    (hBxy : DifferentiableAt ℝ (fun x' ↦ partialY B x' y) x) :
    (∀ X Y : ℝ → ℝ, DifferentiableAt ℝ X x → DifferentiableAt ℝ Y y →
      L₀.eval (fun x' y' ↦ A x' y' * X x' + B x' y' * Y y') x y = 0) ↔
      (L₀.backwardDarbouxOp A x y = 0 ∧ L₀.forwardDarbouxOp B x y = 0 ∧
        L₀.eval A x y = 0 ∧ L₀.eval B x y = 0) := by
  constructor
  · intro hall
    have hLA : L₀.eval A x y = 0 := by
      have h := hall (fun _ ↦ 1) (fun _ ↦ 0) (differentiableAt_const 1) (differentiableAt_const 0)
      rw [eval_order_zero_expansion L₀ A B (fun _ ↦ 1) (fun _ ↦ 0) x y hAy hBy hAx hBx hAxy hBxy
        (differentiableAt_const 1) (differentiableAt_const 0)] at h
      simpa using h
    have hLB : L₀.eval B x y = 0 := by
      have h := hall (fun _ ↦ 0) (fun _ ↦ 1) (differentiableAt_const 0) (differentiableAt_const 1)
      rw [eval_order_zero_expansion L₀ A B (fun _ ↦ 0) (fun _ ↦ 1) x y hAy hBy hAx hBx hAxy hBxy
        (differentiableAt_const 0) (differentiableAt_const 1)] at h
      simpa using h
    have hDA : L₀.backwardDarbouxOp A x y = 0 := by
      have hdiffX : DifferentiableAt ℝ (fun x' ↦ x' - x) x :=
        differentiableAt_id.sub (differentiableAt_const x)
      have hdX : deriv (fun x' ↦ x' - x) x = 1 := ((hasDerivAt_id x).sub_const x).deriv
      have h := hall (fun x' ↦ x' - x) (fun _ ↦ 0) hdiffX (differentiableAt_const 0)
      rw [eval_order_zero_expansion L₀ A B (fun x' ↦ x' - x) (fun _ ↦ 0) x y
        hAy hBy hAx hBx hAxy hBxy hdiffX (differentiableAt_const 0), hdX] at h
      simpa using h
    have hDB : L₀.forwardDarbouxOp B x y = 0 := by
      have hdiffY : DifferentiableAt ℝ (fun y' ↦ y' - y) y :=
        differentiableAt_id.sub (differentiableAt_const y)
      have hdY : deriv (fun y' ↦ y' - y) y = 1 := ((hasDerivAt_id y).sub_const y).deriv
      have h := hall (fun _ ↦ 0) (fun y' ↦ y' - y) (differentiableAt_const 0) hdiffY
      rw [eval_order_zero_expansion L₀ A B (fun _ ↦ 0) (fun y' ↦ y' - y) x y
        hAy hBy hAx hBx hAxy hBxy (differentiableAt_const 0) hdiffY, hdY] at h
      simpa using h
    exact ⟨hDA, hDB, hLA, hLB⟩
  · rintro ⟨hDA, hDB, hLA, hLB⟩ X Y hX hY
    rw [eval_order_zero_expansion L₀ A B X Y x y hAy hBy hAx hBx hAxy hBxy hX hY,
      hDA, hDB, hLA, hLB]; ring

/-- Consequences of the order-`(0, 0)` Darboux conditions when $A(x, y) \ne 0$ and
$B(x, y) \ne 0$: $a_0 = -\partial_y A / A$, $b_0 = -\partial_x B / B$, both Laplace invariants
$k_0$ and $h_0$ vanish, and $\partial_x \partial_y (\ln A) = \partial_x \partial_y (\ln B)$. -/
theorem order_zero_expansion_compatibility (L₀ : ContinuousHyperbolicOp) (A B : ℝ → ℝ → ℝ)
    (x y : ℝ) (hA0 : ∀ x', A x' y ≠ 0) (hB0 : ∀ x', B x' y ≠ 0)
    (hAy : ∀ x', DifferentiableAt ℝ (A x') y) (hBy : ∀ x', DifferentiableAt ℝ (B x') y)
    (hAx : DifferentiableAt ℝ (fun x' ↦ A x' y) x)
    (hBx : DifferentiableAt ℝ (fun x' ↦ B x' y) x)
    (hAxy : DifferentiableAt ℝ (fun x' ↦ partialY A x' y) x)
    (hBxy : DifferentiableAt ℝ (fun x' ↦ partialY B x' y) x)
    (ha_x : DifferentiableAt ℝ (fun x' ↦ L₀.a x' y) x)
    (hb_y : DifferentiableAt ℝ (L₀.b x) y)
    (hBx_y : DifferentiableAt ℝ (partialX B x) y)
    (hcommB : partialYX B x y = partialXY B x y)
    (hDA : ∀ x', L₀.backwardDarbouxOp A x' y = 0)
    (hDB : ∀ y', L₀.forwardDarbouxOp B x y' = 0)
    (hLA : L₀.eval A x y = 0) (hLB : L₀.eval B x y = 0) :
    L₀.a x y = -partialY A x y / A x y ∧
      L₀.b x y = -partialX B x y / B x y ∧
      L₀.kInv x y = 0 ∧
      L₀.hInv x y = 0 ∧
      partialXY (fun x' y' ↦ Real.log (A x' y')) x y =
        partialXY (fun x' y' ↦ Real.log (B x' y')) x y := by
  have ha : L₀.a x y = -partialY A x y / A x y := by
    have h := hDA x; rw [ContinuousHyperbolicOp.backwardDarbouxOp_def] at h
    exact eq_div_of_mul_eq (hA0 x) (by linarith)
  have hb : L₀.b x y = -partialX B x y / B x y := by
    have h := hDB y; rw [ContinuousHyperbolicOp.forwardDarbouxOp_def] at h
    exact eq_div_of_mul_eq (hB0 x) (by linarith)
  have hk : L₀.kInv x y = 0 := by
    have hfac := L₀.forward_backward_add_kInv A x y hAxy ha_x hAx
    have hfun : (fun x' ↦ L₀.backwardDarbouxOp A x' y) = (fun _ ↦ 0) := funext hDA
    have hforw : L₀.forwardDarbouxOp (L₀.backwardDarbouxOp A) x y = 0 := by
      rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, partialX_def, hfun, hDA x,
        deriv_const, mul_zero, add_zero]
    rw [hforw, zero_add, hLA] at hfac
    exact (mul_eq_zero.mp hfac).resolve_right (hA0 x)
  have hh : L₀.hInv x y = 0 := by
    have hfac := L₀.backward_forward_add_hInv B x y hBx_y hb_y (hBy x) hcommB
    have hfun : L₀.forwardDarbouxOp B x = (fun _ ↦ 0) := funext hDB
    have hback : L₀.backwardDarbouxOp (L₀.forwardDarbouxOp B) x y = 0 := by
      rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, partialY_def, hDB y, hfun,
        deriv_const, mul_zero, add_zero]
    rw [hback, zero_add, hLB] at hfac
    exact (mul_eq_zero.mp hfac).resolve_right (hB0 x)
  have hlog : partialXY (fun x' y' ↦ Real.log (A x' y')) x y =
      partialXY (fun x' y' ↦ Real.log (B x' y')) x y := by
    rw [partialXY_log hAy hA0 hAxy hAx, partialXY_log hBy hB0 hBxy hBx]
    rw [ContinuousHyperbolicOp.eval_def] at hLA hLB
    have hA0x := hA0 x; have hB0x := hB0 x
    have h1 : (partialXY A x y * A x y - partialY A x y * partialX A x y) / (A x y) ^ 2 =
        L₀.a x y * L₀.b x y - L₀.c x y := by
      rw [ha] at hLA ⊢; field_simp [hA0x] at hLA ⊢; linarith
    have h2 : (partialXY B x y * B x y - partialY B x y * partialX B x y) / (B x y) ^ 2 =
        L₀.a x y * L₀.b x y - L₀.c x y := by
      rw [hb] at hLB ⊢; field_simp [hB0x] at hLB ⊢; linarith
    rw [h1, h2]
  exact ⟨ha, hb, hk, hh, hlog⟩

/-- The continuous hyperbolic operator from Example 1 with $h_0 = k_0 = 0$ associated to two
single-variable functions $\xi(x)$ and $\eta(y)$, having $a_0 = -\eta'(y)/\eta(y)$,
$b_0 = -\xi'(x)/\xi(x)$, and $c_0 = a_0 b_0$. -/
noncomputable def example1Op (ξ η : ℝ → ℝ) : ContinuousHyperbolicOp where
  a _ y := -deriv η y / η y
  b x _ := -deriv ξ x / ξ x
  c x y := (-deriv η y / η y) * (-deriv ξ x / ξ x)

/-- The first Laplace invariant $k_0$ of `example1Op ξ η` vanishes identically. -/
theorem example1Op_kInv (ξ η : ℝ → ℝ) (x y : ℝ) :
    (example1Op ξ η).kInv x y = 0 := by
  have hd : partialX (example1Op ξ η).a x y = 0 := deriv_const x (-deriv η y / η y)
  rw [ContinuousHyperbolicOp.kInv_def, hd]; simp only [example1Op]; ring

/-- The second Laplace invariant $h_0$ of `example1Op ξ η` vanishes identically. -/
theorem example1Op_hInv (ξ η : ℝ → ℝ) (x y : ℝ) :
    (example1Op ξ η).hInv x y = 0 := by
  have hd : partialY (example1Op ξ η).b x y = 0 := deriv_const y (-deriv ξ x / ξ x)
  rw [ContinuousHyperbolicOp.hInv_def, hd]; simp only [example1Op]; ring

/-- In Example 1, $\psi(x, y) = \eta(y) X(x) - \xi(x) Y(y)$ satisfies
$(\text{example1Op }\xi\ \eta)\psi = 0$ for all differentiable functions $X(x)$ and $Y(y)$. -/
theorem example1Op_eval_eq_zero (ξ η X Y : ℝ → ℝ) (x y : ℝ)
    (hξ0 : ξ x ≠ 0) (hη0 : η y ≠ 0) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η y)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y y) :
    (example1Op ξ η).eval (fun x' y' ↦ η y' * X x' - ξ x' * Y y') x y = 0 := by
  have heq : (fun x' y' ↦ η y' * X x' - ξ x' * Y y') =
      (fun x' y' ↦ η y' * X x' + (-ξ x') * Y y') := by ext x' y'; ring
  have hpyB : ∀ x', partialY (fun x'' _ ↦ -ξ x'') x' y = 0 := fun x' ↦ deriv_const y (-ξ x')
  have hBxy : DifferentiableAt ℝ (fun x' ↦ partialY (fun x'' _ ↦ -ξ x'') x' y) x := by
    simp only [hpyB]; exact differentiableAt_const (0 : ℝ)
  rw [heq, eval_order_zero_expansion (example1Op ξ η) (fun _ y' ↦ η y') (fun x' _ ↦ -ξ x')
    X Y x y (fun _ ↦ hη) (fun x' ↦ differentiableAt_const (-ξ x'))
    (differentiableAt_const (η y)) hξ.neg (differentiableAt_const (deriv η y)) hBxy hX hY]
  have hpyA : partialY (fun _ y' ↦ η y') x y = deriv η y := rfl
  have hpxA : partialX (fun _ y' ↦ η y') x y = 0 := deriv_const x (η y)
  have hpxyA : partialXY (fun _ y' ↦ η y') x y = 0 := deriv_const x (deriv η y)
  have hpxB : partialX (fun x' _ ↦ -ξ x') x y = -deriv ξ x := (hξ.hasDerivAt.neg).deriv
  have hpxyB : partialXY (fun x' _ ↦ -ξ x') x y = 0 := by
    change deriv (fun x' ↦ partialY (fun x'' _ ↦ -ξ x'') x' y) x = 0
    simp only [hpyB, deriv_const]
  rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, ContinuousHyperbolicOp.forwardDarbouxOp_def,
    ContinuousHyperbolicOp.eval_def, ContinuousHyperbolicOp.eval_def,
    hpyA, hpxA, hpxyA, hpyB x, hpxB, hpxyB]
  simp only [example1Op]; field_simp [hξ0, hη0]; ring

/-! ### Continuous Darboux Determinant Matrix and Theorem 2 & Theorem 3 -/

/-- Row vector of length $r + s + 2$ generated by a pair of single-variable functions $(f, g)$ at
$(x, y)$: the first $s + 1$ entries are $(f(x), f'(x), \dots, f^{(s)}(x))$ and the remaining
$r + 1$ entries are $(g(y), g'(y), \dots, g^{(r)}(y))$. -/
noncomputable def continuousDarbouxRow (r s : ℕ) (f g : ℝ → ℝ) (x y : ℝ)
    (j : Fin (r + s + 2)) : ℝ :=
  if j.val < s + 1 then deriv^[j.val] f x else deriv^[j.val - (s + 1)] g y

/-- Definitional unfolding of `continuousDarbouxRow`. -/
theorem continuousDarbouxRow_def (r s : ℕ) (f g : ℝ → ℝ) (x y : ℝ) (j : Fin (r + s + 2)) :
    continuousDarbouxRow r s f g x y j =
      if j.val < s + 1 then deriv^[j.val] f x else deriv^[j.val - (s + 1)] g y := by rfl

/-- Column index in `Fin (r + s + 2)` corresponding to $X^{(i)}(x)$ for `i : Fin (s + 1)`. -/
def darbouxColX (r s : ℕ) (i : Fin (s + 1)) : Fin (r + s + 2) := ⟨i.val, by omega⟩

/-- Column index in `Fin (r + s + 2)` corresponding to $Y^{(j)}(y)$ for `j : Fin (r + 1)`. -/
def darbouxColY (r s : ℕ) (j : Fin (r + 1)) : Fin (r + s + 2) := ⟨s + 1 + j.val, by omega⟩

/-- Evaluation of `continuousDarbouxRow` at `darbouxColX r s i`. -/
@[simp, grind =] theorem continuousDarbouxRow_darbouxColX (r s : ℕ) (f g : ℝ → ℝ) (x y : ℝ)
    (i : Fin (s + 1)) :
    continuousDarbouxRow r s f g x y (darbouxColX r s i) = deriv^[i.val] f x := by
  simp [continuousDarbouxRow, darbouxColX, i.isLt]

/-- Evaluation of `continuousDarbouxRow` at `darbouxColY r s j`. -/
@[simp, grind =] theorem continuousDarbouxRow_darbouxColY (r s : ℕ) (f g : ℝ → ℝ) (x y : ℝ)
    (j : Fin (r + 1)) :
    continuousDarbouxRow r s f g x y (darbouxColY r s j) = deriv^[j.val] g y := by
  have hnot : ¬ (s + 1 + j.val < s + 1) := by omega
  simp [continuousDarbouxRow, darbouxColY, hnot]

/-- Splitting a finite sum over `Fin (r + s + 2)` into the first `s + 1` columns (`darbouxColX`)
and the remaining `r + 1` columns (`darbouxColY`). -/
theorem sum_fin_split_darbouxCol {r s : ℕ} (F : Fin (r + s + 2) → ℝ) :
    (∑ k : Fin (r + s + 2), F k) =
      (∑ i : Fin (s + 1), F (darbouxColX r s i)) +
        (∑ j : Fin (r + 1), F (darbouxColY r s j)) := by
  let g : ℕ → ℝ := fun m ↦ if h : m < r + s + 2 then F ⟨m, h⟩ else 0
  have hL : (∑ k : Fin (r + s + 2), F k) = ∑ m ∈ Finset.range (r + s + 2), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]
  have hlen : r + s + 2 = (s + 1) + (r + 1) := by omega
  rw [hL, hlen, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < r + s + 2 := by omega
    simp [g, hi, darbouxColX]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : s + 1 + j.val < r + s + 2 := by omega
    simp [g, hj, darbouxColY]

/-- The $(r + s + 2) \times (r + s + 2)$ continuous Darboux Wronskian matrix whose row $0$ is
`continuousDarbouxRow r s X Y x y` and whose rows $i + 1$ ($i \in \text{Fin}(r + s + 1)$) are
`continuousDarbouxRow r s (ξ i) (η i) x y`. -/
noncomputable def continuousDarbouxMatrix (r s : ℕ) (ξ η : Fin (r + s + 1) → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) : Matrix (Fin (r + s + 2)) (Fin (r + s + 2)) ℝ :=
  Fin.cases (continuousDarbouxRow r s X Y x y)
    (fun i ↦ continuousDarbouxRow r s (ξ i) (η i) x y)

/-- Row `0` of `continuousDarbouxMatrix`. -/
@[simp, grind =] theorem continuousDarbouxMatrix_zero (r s : ℕ) (ξ η : Fin (r + s + 1) → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (j : Fin (r + s + 2)) :
    continuousDarbouxMatrix r s ξ η X Y x y 0 j = continuousDarbouxRow r s X Y x y j := by rfl

/-- Row `i.succ` of `continuousDarbouxMatrix`. -/
@[simp, grind =] theorem continuousDarbouxMatrix_succ (r s : ℕ) (ξ η : Fin (r + s + 1) → ℝ → ℝ)
    (X Y : ℝ → ℝ) (x y : ℝ) (i : Fin (r + s + 1)) (j : Fin (r + s + 2)) :
    continuousDarbouxMatrix r s ξ η X Y x y i.succ j =
      continuousDarbouxRow r s (ξ i) (η i) x y j := by rfl

/-- The continuous Darboux determinant formula
$\psi(x, y) = \omega(x, y) \det(\text{continuousDarbouxMatrix } r\ s\ \xi\ \eta\ X\ Y\ x\ y)$. -/
noncomputable def continuousDarbouxSol (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ω x y * (continuousDarbouxMatrix r s ξ η X Y x y).det

/-- Definitional unfolding of `continuousDarbouxSol`. -/
@[simp, grind =] theorem continuousDarbouxSol_def (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) :
    continuousDarbouxSol r s ω ξ η X Y x y =
      ω x y * (continuousDarbouxMatrix r s ξ η X Y x y).det := by rfl

/-- The Darboux determinant solution vanishes identically whenever $(X, Y) = (\xi_i, \eta_i)$ for
some seed index `i : Fin (r + s + 1)`. -/
theorem continuousDarbouxSol_eq_zero_of_eq_seed (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (i : Fin (r + s + 1)) (x y : ℝ) :
    continuousDarbouxSol r s ω ξ η (ξ i) (η i) x y = 0 := by
  rw [continuousDarbouxSol_def]
  have hdet : (continuousDarbouxMatrix r s ξ η (ξ i) (η i) x y).det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm rfl
  rw [hdet, mul_zero]

/-- Explicit $X^{(i)}$-coefficient $A_i(x, y)$ obtained by expanding `continuousDarbouxSol` along
row `0`; notice that it depends only on $\omega, \xi, \eta$ and is independent of $X$ and $Y$. -/
noncomputable def darbouxCoeffA (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (i : Fin (s + 1)) (x y : ℝ) : ℝ :=
  ω x y * (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate (darbouxColX r s i) 0

/-- Explicit $Y^{(j)}$-coefficient $B_j(x, y)$ obtained by expanding `continuousDarbouxSol` along
row `0`; notice that it depends only on $\omega, \xi, \eta$ and is independent of $X$ and $Y$. -/
noncomputable def darbouxCoeffB (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (j : Fin (r + 1)) (x y : ℝ) : ℝ :=
  ω x y * (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate (darbouxColY r s j) 0

/-- First-row cofactor independence for `continuousDarbouxMatrix`: the row-`0` adjugate entry
`(continuousDarbouxMatrix r s ξ η X Y x y).adjugate k 0` does not depend on `X` or `Y`. -/
theorem continuousDarbouxMatrix_adjugate_zero_eq (r s : ℕ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (X₁ Y₁ X₂ Y₂ : ℝ → ℝ) (x y : ℝ) (k : Fin (r + s + 2)) :
    (continuousDarbouxMatrix r s ξ η X₁ Y₁ x y).adjugate k 0 =
      (continuousDarbouxMatrix r s ξ η X₂ Y₂ x y).adjugate k 0 := by
  apply adjugate_apply_zero_indep_of_row_zero
  intro i j; rfl

/-- Row-`0` cofactor expansion of the continuous Darboux determinant formula into a
`continuousDarbouxExpansion` whose coefficients `darbouxCoeffA` and `darbouxCoeffB` depend only on
`ω, ξ, η` and are independent of `X, Y`. -/
theorem continuousDarbouxSol_eq_expansion (r s : ℕ) (ω : ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) :
    continuousDarbouxSol r s ω ξ η X Y x y =
      continuousDarbouxExpansion (darbouxCoeffA r s ω ξ η) (darbouxCoeffB r s ω ξ η)
        X Y x y := by
  rw [continuousDarbouxSol_def, det_eq_sum_row_zero_mul_adjugate, Finset.mul_sum,
    sum_fin_split_darbouxCol, continuousDarbouxExpansion_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj := continuousDarbouxMatrix_adjugate_zero_eq r s ξ η X Y 0 0 x y (darbouxColX r s i)
    simp only [continuousDarbouxMatrix_zero, continuousDarbouxRow_darbouxColX,
      darbouxCoeffA, hadj]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj := continuousDarbouxMatrix_adjugate_zero_eq r s ξ η X Y 0 0 x y (darbouxColY r s j)
    simp only [continuousDarbouxMatrix_zero, continuousDarbouxRow_darbouxColY,
      darbouxCoeffB, hadj]; ring

/-- Combined coefficient vector in $\mathbb{R}^{r + s + 2}$ stacking $(A_0, \dots, A_s)$ and
$(B_0, \dots, B_r)$ at $(x, y)$. -/
def darbouxCoeffVec {r s : ℕ} (A : Fin (s + 1) → ℝ → ℝ → ℝ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (x y : ℝ) (k : Fin (r + s + 2)) : ℝ :=
  if h : k.val < s + 1 then A ⟨k.val, h⟩ x y else B ⟨k.val - (s + 1), by omega⟩ x y

/-- Evaluation of `darbouxCoeffVec` at `darbouxColX r s i`. -/
@[simp, grind =] theorem darbouxCoeffVec_darbouxColX {r s : ℕ} (A : Fin (s + 1) → ℝ → ℝ → ℝ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (x y : ℝ) (i : Fin (s + 1)) :
    darbouxCoeffVec A B x y (darbouxColX r s i) = A i x y := by
  simp [darbouxCoeffVec, darbouxColX, i.isLt]

/-- Evaluation of `darbouxCoeffVec` at `darbouxColY r s j`. -/
@[simp, grind =] theorem darbouxCoeffVec_darbouxColY {r s : ℕ} (A : Fin (s + 1) → ℝ → ℝ → ℝ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (x y : ℝ) (j : Fin (r + 1)) :
    darbouxCoeffVec A B x y (darbouxColY r s j) = B j x y := by
  have hnot : ¬ (s + 1 + j.val < s + 1) := by omega
  simp [darbouxCoeffVec, darbouxColY, hnot]

/-- The dot product of `continuousDarbouxRow r s f g x y` with `darbouxCoeffVec A B x y` equals
`continuousDarbouxExpansion A B f g x y`. -/
theorem sum_continuousDarbouxRow_mul_darbouxCoeffVec {r s : ℕ}
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ) (x y : ℝ) :
    (∑ k : Fin (r + s + 2),
        continuousDarbouxRow r s f g x y k * darbouxCoeffVec A B x y k) =
      continuousDarbouxExpansion A B f g x y := by
  rw [sum_fin_split_darbouxCol, continuousDarbouxExpansion_def]
  simp only [continuousDarbouxRow_darbouxColX, darbouxCoeffVec_darbouxColX,
    continuousDarbouxRow_darbouxColY, darbouxCoeffVec_darbouxColY]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Projective Cramer reconstruction of the continuous Darboux determinant formula from a
derivative expansion: if `continuousDarbouxExpansion A B` vanishes on every seed pair
$(\xi_i, \eta_i)$ for $i \in \text{Fin}(r + s + 1)$ and the $k$-th row-`0` cofactor is nonzero,
then `continuousDarbouxExpansion A B X Y x y = continuousDarbouxSol r s ω ξ η X Y x y` with
$\omega(x, y)$ independent of $X$ and $Y$. -/
theorem continuousDarbouxExpansion_eq_continuousDarbouxSol {r s : ℕ}
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (B : Fin (r + 1) → ℝ → ℝ → ℝ)
    (ξ η : Fin (r + s + 1) → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ)
    (hseeds : ∀ i : Fin (r + s + 1), continuousDarbouxExpansion A B (ξ i) (η i) x y = 0)
    {k : Fin (r + s + 2)}
    (hadj : (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate k 0 ≠ 0) :
    continuousDarbouxExpansion A B X Y x y =
      continuousDarbouxSol r s
        (fun x' y' ↦ darbouxCoeffVec A B x' y' k /
          (continuousDarbouxMatrix r s ξ η 0 0 x' y').adjugate k 0)
        ξ η X Y x y := by
  let M := continuousDarbouxMatrix r s ξ η X Y x y
  let v := darbouxCoeffVec A B x y
  have hrow0 : (M *ᵥ v) 0 = continuousDarbouxExpansion A B X Y x y :=
    sum_continuousDarbouxRow_mul_darbouxCoeffVec A B X Y x y
  have htail : ∀ i : Fin (r + s + 1), (M *ᵥ v) i.succ = 0 := fun i ↦ by
    change (∑ j : Fin (r + s + 2),
        continuousDarbouxRow r s (ξ i) (η i) x y j * darbouxCoeffVec A B x y j) = 0
    rw [sum_continuousDarbouxRow_mul_darbouxCoeffVec, hseeds i]
  have hadj_eq : M.adjugate k 0 = (continuousDarbouxMatrix r s ξ η 0 0 x y).adjugate k 0 :=
    continuousDarbouxMatrix_adjugate_zero_eq r s ξ η X Y 0 0 x y k
  have hadjM : M.adjugate k 0 ≠ 0 := by rw [hadj_eq]; exact hadj
  have hcramer := eval_zero_eq_div_mul_det_of_tail_eq_zero M v htail hadjM
  rw [← hrow0, hcramer, hadj_eq, continuousDarbouxSol_def]

/-- Order-`(0, 0)` specialization of the continuous Darboux determinant formula with weight
$\omega = 1$: $\det \begin{pmatrix} X(x) & Y(y) \\ \xi_0(x) & \eta_0(y) \end{pmatrix} =
\eta_0(y) X(x) - \xi_0(x) Y(y)$ (recovering Example 1). -/
theorem continuousDarbouxSol_zero_zero (ξ η : Fin 1 → ℝ → ℝ) (X Y : ℝ → ℝ) (x y : ℝ) :
    continuousDarbouxSol 0 0 (fun _ _ ↦ 1) ξ η X Y x y = η 0 y * X x - ξ 0 x * Y y := by
  rw [continuousDarbouxSol_def, one_mul, Matrix.det_fin_two]
  have h00 : continuousDarbouxMatrix 0 0 ξ η X Y x y 0 0 = X x := rfl
  have h01 : continuousDarbouxMatrix 0 0 ξ η X Y x y 0 1 = Y y := rfl
  have h10 : continuousDarbouxMatrix 0 0 ξ η X Y x y 1 0 = ξ 0 x := rfl
  have h11 : continuousDarbouxMatrix 0 0 ξ η X Y x y 1 1 = η 0 y := rfl
  rw [h00, h01, h10, h11]; ring

/-- Action of the forward Darboux operator $\partial_x + b$ on a pure $Y$-derivative expansion
$\sum_{j=0}^{r+1} B_j(x, y) Y^{(j)}(y)$ whose top coefficient satisfies
$(\partial_x + b) B_{r+1} = 0$: the order in $Y$ decreases from $r + 1$ to $r$. -/
theorem forwardDarbouxOp_expansionY_succ (L : ContinuousHyperbolicOp) (r : ℕ)
    (B : Fin (r + 2) → ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (x y : ℝ)
    (hBx : ∀ j : Fin (r + 2), DifferentiableAt ℝ (fun x' ↦ B j x' y) x)
    (htop : L.forwardDarbouxOp (B (Fin.last (r + 1))) x y = 0) :
    L.forwardDarbouxOp (fun x' y' ↦ ∑ j : Fin (r + 2), B j x' y' * (deriv^[j.val] Y y')) x y =
      ∑ j : Fin (r + 1), L.forwardDarbouxOp (B j.castSucc) x y * (deriv^[j.val] Y y) := by
  have hd : partialX (fun x' y' ↦ ∑ j : Fin (r + 2), B j x' y' * (deriv^[j.val] Y y')) x y =
      ∑ j : Fin (r + 2), partialX (B j) x y * (deriv^[j.val] Y y) :=
    (HasDerivAt.fun_sum fun j _ ↦ (hBx j).hasDerivAt.mul_const (deriv^[j.val] Y y)).deriv
  rw [ContinuousHyperbolicOp.forwardDarbouxOp_def, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : (∑ j : Fin (r + 2), (partialX (B j) x y * (deriv^[j.val] Y y) +
        L.b x y * (B j x y * (deriv^[j.val] Y y)))) =
      ∑ j : Fin (r + 2), L.forwardDarbouxOp (B j) x y * (deriv^[j.val] Y y) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [ContinuousHyperbolicOp.forwardDarbouxOp_def]; ring
  rw [hsum, Fin.sum_univ_castSucc, htop, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc]

/-- Action of the backward Darboux operator $\partial_y + a$ on a pure $X$-derivative expansion
$\sum_{i=0}^{s+1} A_i(x, y) X^{(i)}(x)$ whose top coefficient satisfies
$(\partial_y + a) A_{s+1} = 0$: the order in $X$ decreases from $s + 1$ to $s$. -/
theorem backwardDarbouxOp_expansionX_succ (L : ContinuousHyperbolicOp) (s : ℕ)
    (A : Fin (s + 2) → ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x y : ℝ)
    (hAy : ∀ i : Fin (s + 2), DifferentiableAt ℝ (A i x) y)
    (htop : L.backwardDarbouxOp (A (Fin.last (s + 1))) x y = 0) :
    L.backwardDarbouxOp (fun x' y' ↦ ∑ i : Fin (s + 2), A i x' y' * (deriv^[i.val] X x')) x y =
      ∑ i : Fin (s + 1), L.backwardDarbouxOp (A i.castSucc) x y * (deriv^[i.val] X x) := by
  have hd : partialY (fun x' y' ↦ ∑ i : Fin (s + 2), A i x' y' * (deriv^[i.val] X x')) x y =
      ∑ i : Fin (s + 2), partialY (A i) x y * (deriv^[i.val] X x) :=
    (HasDerivAt.fun_sum fun i _ ↦ (hAy i).hasDerivAt.mul_const (deriv^[i.val] X x)).deriv
  rw [ContinuousHyperbolicOp.backwardDarbouxOp_def, hd, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hsum : (∑ i : Fin (s + 2), (partialY (A i) x y * (deriv^[i.val] X x) +
        L.a x y * (A i x y * (deriv^[i.val] X x)))) =
      ∑ i : Fin (s + 2), L.backwardDarbouxOp (A i) x y * (deriv^[i.val] X x) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [ContinuousHyperbolicOp.backwardDarbouxOp_def]; ring
  rw [hsum, Fin.sum_univ_castSucc, htop, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc]

/-- Action of the inverse forward Darboux operator $-h^{-1}(\partial_y + a)$ on an $X$-derivative
expansion of order $s$: the order $s$ in $X$ is preserved and each coefficient $A_i$ is transformed
to `L.forwardDarbouxInvOp (A i)`. -/
theorem forwardDarbouxInvOp_expansionX (L : ContinuousHyperbolicOp) (s : ℕ)
    (A : Fin (s + 1) → ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x y : ℝ)
    (hAy : ∀ i : Fin (s + 1), DifferentiableAt ℝ (A i x) y) :
    L.forwardDarbouxInvOp (fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * (deriv^[i.val] X x')) x y =
      ∑ i : Fin (s + 1), L.forwardDarbouxInvOp (A i) x y * (deriv^[i.val] X x) := by
  have hd : partialY (fun x' y' ↦ ∑ i : Fin (s + 1), A i x' y' * (deriv^[i.val] X x')) x y =
      ∑ i : Fin (s + 1), partialY (A i) x y * (deriv^[i.val] X x) :=
    (HasDerivAt.fun_sum fun i _ ↦ (hAy i).hasDerivAt.mul_const (deriv^[i.val] X x)).deriv
  simp only [ContinuousHyperbolicOp.forwardDarbouxInvOp_def,
    ContinuousHyperbolicOp.backwardDarbouxOp_def, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of the inverse backward Darboux operator $-k^{-1}(\partial_x + b)$ on a $Y$-derivative
expansion of order $r$: the order $r$ in $Y$ is preserved and each coefficient $B_j$ is transformed
to `L.backwardDarbouxInvOp (B j)`. -/
theorem backwardDarbouxInvOp_expansionY (L : ContinuousHyperbolicOp) (r : ℕ)
    (B : Fin (r + 1) → ℝ → ℝ → ℝ) (Y : ℝ → ℝ) (x y : ℝ)
    (hBx : ∀ j : Fin (r + 1), DifferentiableAt ℝ (fun x' ↦ B j x' y) x) :
    L.backwardDarbouxInvOp (fun x' y' ↦ ∑ j : Fin (r + 1), B j x' y' * (deriv^[j.val] Y y')) x y =
      ∑ j : Fin (r + 1), L.backwardDarbouxInvOp (B j) x y * (deriv^[j.val] Y y) := by
  have hd : partialX (fun x' y' ↦ ∑ j : Fin (r + 1), B j x' y' * (deriv^[j.val] Y y')) x y =
      ∑ j : Fin (r + 1), partialX (B j) x y * (deriv^[j.val] Y y) :=
    (HasDerivAt.fun_sum fun j _ ↦ (hBx j).hasDerivAt.mul_const (deriv^[j.val] Y y)).deriv
  simp only [ContinuousHyperbolicOp.backwardDarbouxInvOp_def,
    ContinuousHyperbolicOp.forwardDarbouxOp_def, hd, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2506_18603
