module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gradient Descent, Matrix Calculus, and Logistic Regression

Formalization of the optimization, matrix calculus, and logistic regression results from Tsemo
Aristide, *The algebra and the geometry aspect of Deep learning*, using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Gradient descent**: `gradient_descent_strict_decrease` proves local strict decrease along the
  negative gradient at any non-critical point of a differentiable function on a real Hilbert space,
  with specialization `gradient_descent_strict_decrease_euclidean` on `EuclideanSpace ℝ (Fin n)`.
* **Matrix calculus**: `hasGradientAt_comp` and `gradient_comp` prove the adjoint chain rule for
  gradients; `matrixTraceDualEquiv` and `matrixTraceStrongDualEquiv` identify the algebraic and
  continuous dual spaces of real matrices via trace pairing;
  `frobenius_inner_eq_trace_transpose_mul` and `matrixSingle_orthonormal` connect the Frobenius
  inner product with the canonical matrix basis; and `hasGradientAt_matrix_of_trace_fderiv`
  recovers the gradient `Dᵀ` from a trace differential `B ↦ tr(D B)`.
* **Logistic regression**: `logisticPointLoss`, `logisticLoss`, `hasDerivAt_logisticPointLoss`,
  `hasGradientAt_logisticLoss_weight`, `fderiv_logisticLoss_weight_eq_trace`,
  `hasDerivAt_logisticLoss_bias`, positivity for binary labels, and a concrete `2 × 2` witness
  (`logisticLoss_nonvacuity_two_by_two`).
-/

public section

namespace Papers.arxiv_2510_18862

open scoped InnerProductSpace Matrix

/-! ### Gradient Descent Local Decrease -/

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of gradient descent moving from `x` in the negative gradient direction with step
size `α`. -/
noncomputable def gradientDescentStep (f : E → ℝ) (α : ℝ) (x : E) : E :=
  x - α • gradient f x

/-- Unapplied definitional equation for `gradientDescentStep`. -/
theorem gradientDescentStep_def :
    (gradientDescentStep (E := E)) = fun f α x ↦ x - α • gradient f x := by
  rfl

/-- Evaluation of `gradientDescentStep` at a function, step size, and point. -/
@[simp]
theorem gradientDescentStep_apply (f : E → ℝ) (α : ℝ) (x : E) :
    gradientDescentStep f α x = x - α • gradient f x := by
  rfl

/-- Along the positive gradient ray `t ↦ x + t • ∇ f x`, the derivative at `t = 0` equals
`‖∇ f x‖ ^ 2`. -/
theorem hasDerivAt_along_gradient {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • gradient f x)) (‖gradient f x‖ ^ 2) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient f x) (gradient f x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (gradient f x)).const_add x
  have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x))
      (x + (0 : ℝ) • gradient f x) := by
    simpa only [zero_smul, add_zero, ← hasGradientAt_iff_hasFDerivAt] using hf.hasGradientAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
    using hgrad.comp_hasDerivAt (0 : ℝ) hline

/-- Along the negative gradient ray `t ↦ x - t • ∇ f x`, the derivative at `t = 0` equals
`-‖∇ f x‖ ^ 2`. -/
theorem hasDerivAt_along_neg_gradient {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x - t • gradient f x)) (-(‖gradient f x‖ ^ 2)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • gradient f x) (-(gradient f x)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (gradient f x)).const_sub x
  have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x))
      (x - (0 : ℝ) • gradient f x) := by
    simpa only [zero_smul, sub_zero, ← hasGradientAt_iff_hasFDerivAt] using hf.hasGradientAt
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right,
    real_inner_self_eq_norm_sq] using hgrad.comp_hasDerivAt (0 : ℝ) hline

/-- The difference quotient `(f (x - t • ∇ f x) - f x) / t` converges to `-‖∇ f x‖ ^ 2` as
`t → 0` through nonzero reals. -/
theorem tendsto_slope_along_neg_gradient {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x - t • gradient f x) - f x))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(‖gradient f x‖ ^ 2))) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero).mp (hasDerivAt_along_neg_gradient hf)
  simpa only [zero_add, zero_smul, sub_zero, smul_eq_mul] using h

/-- At any non-critical point `x` of a differentiable scalar function `f` on a real Hilbert space,
there exists `ε > 0` such that moving in the negative gradient direction by any step `t ∈ (0, ε)`
strictly decreases `f`. -/
theorem gradient_descent_strict_decrease {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hgrad : gradient f x ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → f (x - t • gradient f x) < f x := by
  have hneg : -(‖gradient f x‖ ^ 2) < 0 := by
    have hpos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
    nlinarith
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      t⁻¹ * (f (x - t • gradient f x) - f x) < 0 :=
    (tendsto_slope_along_neg_gradient hf).eventually (Iio_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨ε, hε, fun t ht0 htε ↦ ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, Set.mem_compl_singleton_iff.mpr (ne_of_gt ht0)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htε
  have hslope : t⁻¹ * (f (x - t • gradient f x) - f x) < 0 := hball hmem
  have hmul : t * (t⁻¹ * (f (x - t • gradient f x) - f x)) < t * 0 :=
    mul_lt_mul_of_pos_left hslope ht0
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul, mul_zero] at hmul
  linarith

/-- Restated in terms of `gradientDescentStep`, sufficiently small positive learning rates strictly
decrease a differentiable objective at any non-critical point. -/
theorem gradient_descent_step_strict_decrease {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hgrad : gradient f x ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → f (gradientDescentStep f t x) < f x :=
  gradient_descent_strict_decrease hf hgrad

/-- Specialization of `gradient_descent_strict_decrease` to the canonical finite-dimensional
Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_descent_strict_decrease_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hgrad : gradient f x ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → f (x - t • gradient f x) < f x :=
  gradient_descent_strict_decrease hf hgrad

end GradientDescent

/-! ### Gradient Chain Rule and Matrix Calculus -/

section GradientChainRule

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Chain rule for `HasGradientAt`: if `g` has Fréchet derivative `g'` at `x` and `f` has gradient
`f'` at `g x`, then `f ∘ g` has gradient `g'† f'` at `x`. -/
theorem hasGradientAt_comp {g : E → F} {g' : E →L[ℝ] F} {f : F → ℝ} {f' : F} {x : E}
    (hf : HasGradientAt f f' (g x)) (hg : HasFDerivAt g g' x) :
    HasGradientAt (f ∘ g) (g'.adjoint f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert hf.comp x hg using 1
  ext u
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Chain rule for `gradient`: for differentiable maps `g : E → F` and `f : F → ℝ` between real
Hilbert spaces, `∇ (f ∘ g) x = (fderiv ℝ g x)† (∇ f (g x))`. -/
theorem gradient_comp {g : E → F} {f : F → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f (g x)) :
    gradient (f ∘ g) x = (fderiv ℝ g x).adjoint (gradient f (g x)) :=
  (hasGradientAt_comp hf.hasGradientAt hg.hasFDerivAt).gradient

end GradientChainRule

section MatrixTraceDuality

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma matrix_eq_sum_single [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    A = ∑ i : m, ∑ j : n, A i j • Matrix.single i j (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro j _ hj
      simp only [hj, and_false, ↓reduceIte, mul_zero]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp only [hi, false_and, ↓reduceIte, mul_zero]
  · intro hr; exact (hr (Finset.mem_univ r)).elim

private lemma trace_mul_single [DecidableEq m] [DecidableEq n]
    (B : Matrix n m ℝ) (i : m) (j : n) :
    (B * Matrix.single i j (1 : ℝ)).trace = B j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro l _ hl
      simp only [hl.symm, false_and, ↓reduceIte, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ ↦ by simp only [hk.symm, and_false, ↓reduceIte, mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- The linear functional `A ↦ tr(B * A)` on `Matrix m n ℝ` associated to `B : Matrix n m ℝ`. -/
def matrixTraceLinearForm (B : Matrix n m ℝ) : Module.Dual ℝ (Matrix m n ℝ) where
  toFun A := (B * A).trace
  map_add' A₁ A₂ := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' r A := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- Unapplied definitional equation for `matrixTraceLinearForm`. -/
theorem matrixTraceLinearForm_def :
    (matrixTraceLinearForm (m := m) (n := n)) = fun B ↦
      { toFun := fun A ↦ (B * A).trace
        map_add' := fun A₁ A₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun r A ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } := by
  rfl

/-- Evaluation of `matrixTraceLinearForm` on matrices `B` and `A`. -/
@[simp]
theorem matrixTraceLinearForm_apply (B : Matrix n m ℝ) (A : Matrix m n ℝ) :
    matrixTraceLinearForm B A = (B * A).trace := by
  rfl

/-- The canonical algebraic isomorphism `Matrix n m ℝ ≃ₗ[ℝ] Module.Dual ℝ (Matrix m n ℝ)` sending
`B` to the trace functional `A ↦ tr(B * A)`. -/
noncomputable def matrixTraceDualEquiv :
    Matrix n m ℝ ≃ₗ[ℝ] Module.Dual ℝ (Matrix m n ℝ) := by
  classical
  exact
    { toFun := matrixTraceLinearForm
      map_add' := fun B₁ B₂ ↦ by
        ext A
        simp only [matrixTraceLinearForm_apply, LinearMap.add_apply, Matrix.add_mul,
          Matrix.trace_add]
      map_smul' := fun r B ↦ by
        ext A
        simp only [matrixTraceLinearForm_apply, LinearMap.smul_apply, Matrix.smul_mul,
          Matrix.trace_smul, RingHom.id_apply]
      invFun := fun φ j i ↦ φ (Matrix.single i j (1 : ℝ))
      left_inv := fun B ↦ by
        ext j i
        simpa only [matrixTraceLinearForm_apply] using trace_mul_single B i j
      right_inv := fun φ ↦ by
        ext A
        conv_rhs => rw [matrix_eq_sum_single A]
        change (Matrix.of (fun j i ↦ φ (Matrix.single i j (1 : ℝ))) * A).trace = _
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
          map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Unapplied definitional equation for `matrixTraceDualEquiv`. -/
theorem matrixTraceDualEquiv_def :
    (matrixTraceDualEquiv (m := m) (n := n)).toLinearMap =
      { toFun := matrixTraceLinearForm
        map_add' := fun B₁ B₂ ↦ by
          ext A
          simp only [matrixTraceLinearForm_apply, LinearMap.add_apply, Matrix.add_mul,
            Matrix.trace_add]
        map_smul' := fun r B ↦ by
          ext A
          simp only [matrixTraceLinearForm_apply, LinearMap.smul_apply, Matrix.smul_mul,
            Matrix.trace_smul, RingHom.id_apply] } := by
  rfl

/-- Evaluation of `matrixTraceDualEquiv` on matrices `B` and `A`. -/
@[simp]
theorem matrixTraceDualEquiv_apply (B : Matrix n m ℝ) (A : Matrix m n ℝ) :
    matrixTraceDualEquiv B A = (B * A).trace := by
  rfl

/-- Entrywise formula for the inverse of `matrixTraceDualEquiv`. -/
@[simp]
theorem matrixTraceDualEquiv_symm_apply [DecidableEq m] [DecidableEq n]
    (φ : Module.Dual ℝ (Matrix m n ℝ)) (j : n) (i : m) :
    matrixTraceDualEquiv.symm φ j i = φ (Matrix.single i j (1 : ℝ)) := by
  rw [← trace_mul_single (matrixTraceDualEquiv.symm φ) i j, ← matrixTraceDualEquiv_apply,
    LinearEquiv.apply_symm_apply]

end MatrixTraceDuality

section MatrixFrobeniusCalculus

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n]

/-- On real matrices equipped with the Frobenius inner product, `⟪A, B⟫_ℝ = tr(Bᵀ * A)`. -/
theorem frobenius_inner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Bᵀ * A).trace := by
  rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- On real matrices equipped with the Frobenius inner product, `⟪A, B⟫_ℝ = tr(Aᵀ * B)`. -/
theorem frobenius_inner_eq_trace_transpose_left_mul (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- The Frobenius inner product of `A` with the canonical basis matrix `e_{i,j}` recovers the
`(i, j)` entry of `A`. -/
theorem frobenius_inner_matrixSingle_right [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    ⟪A, Matrix.single i j (1 : ℝ)⟫_ℝ = A i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [and_self, ↓reduceIte, mul_one]
    · intro c _ hc; simp only [hc.symm, and_false, ↓reduceIte, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ ↦ by simp only [hr.symm, false_and, ↓reduceIte, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The canonical matrix basis `(e_{i,j})_{(i,j) ∈ m × n}` is orthonormal with respect to the
Frobenius inner product on `Matrix m n ℝ`. -/
theorem matrixSingle_orthonormal [DecidableEq m] [DecidableEq n] :
    Orthonormal ℝ (fun p : m × n ↦ Matrix.single p.1 p.2 (1 : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [frobenius_inner_matrixSingle_right]
  by_cases h : p = q
  · subst h
    simp only [Matrix.single_apply, and_self, ↓reduceIte]
  · have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)
    simp only [Matrix.single_apply, hne, h, ↓reduceIte]

/-- The canonical continuous linear isomorphism `Matrix n m ℝ ≃L[ℝ] StrongDual ℝ (Matrix m n ℝ)`
identifying `B` with the continuous trace functional `A ↦ tr(B * A)`. -/
noncomputable def matrixTraceStrongDualEquiv :
    Matrix n m ℝ ≃L[ℝ] StrongDual ℝ (Matrix m n ℝ) := by
  classical
  exact
    { toFun := fun B ↦ (matrixTraceLinearForm B).toContinuousLinearMap
      map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun A ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', matrixTraceLinearForm_apply,
          add_apply, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r B ↦ ContinuousLinearMap.ext fun A ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', matrixTraceLinearForm_apply,
          RingHom.id_apply, smul_apply, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul]
      invFun := fun φ ↦ matrixTraceDualEquiv.symm φ.toLinearMap
      left_inv := fun B ↦ matrixTraceDualEquiv.left_inv B
      right_inv := fun φ ↦ ContinuousLinearMap.ext fun A ↦ by
        change matrixTraceDualEquiv (matrixTraceDualEquiv.symm φ.toLinearMap) A = φ A
        rw [LinearEquiv.apply_symm_apply]
        rfl
      continuous_toFun := by
        let toLM : Matrix n m ℝ →ₗ[ℝ] StrongDual ℝ (Matrix m n ℝ) :=
          { toFun := fun B ↦ (matrixTraceLinearForm B).toContinuousLinearMap
            map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.ext fun A ↦ by
              simp only [LinearMap.coe_toContinuousLinearMap', matrixTraceLinearForm_apply,
                add_apply, Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun r B ↦ ContinuousLinearMap.ext fun A ↦ by
              simp only [LinearMap.coe_toContinuousLinearMap', matrixTraceLinearForm_apply,
                RingHom.id_apply, smul_apply, Matrix.smul_mul,
                Matrix.trace_smul, smul_eq_mul] }
        exact toLM.continuous_of_finiteDimensional
      continuous_invFun := by
        let invLM : StrongDual ℝ (Matrix m n ℝ) →ₗ[ℝ] Matrix n m ℝ :=
          { toFun := fun φ ↦ matrixTraceDualEquiv.symm φ.toLinearMap
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact invLM.continuous_of_finiteDimensional }

/-- Evaluation of `matrixTraceStrongDualEquiv` on matrices `B` and `A`. -/
@[simp]
theorem matrixTraceStrongDualEquiv_apply (B : Matrix n m ℝ) (A : Matrix m n ℝ) :
    matrixTraceStrongDualEquiv B A = (B * A).trace := by
  change ((matrixTraceLinearForm B).toContinuousLinearMap : Matrix m n ℝ → ℝ) A = (B * A).trace
  rw [LinearMap.coe_toContinuousLinearMap']
  rfl

/-- Entrywise formula for the inverse of `matrixTraceStrongDualEquiv`. -/
@[simp]
theorem matrixTraceStrongDualEquiv_symm_apply [DecidableEq m] [DecidableEq n]
    (φ : StrongDual ℝ (Matrix m n ℝ)) (j : n) (i : m) :
    matrixTraceStrongDualEquiv.symm φ j i = φ (Matrix.single i j (1 : ℝ)) := by
  rw [← trace_mul_single (matrixTraceStrongDualEquiv.symm φ) i j,
    ← matrixTraceStrongDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- If `f : Matrix m n ℝ → ℝ` has Fréchet derivative `B ↦ tr(D * B)` at `A`, then its Frobenius
gradient at `A` is `Dᵀ`. -/
theorem hasGradientAt_matrix_of_trace_fderiv
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {D : Matrix n m ℝ}
    (hf : HasFDerivAt f (matrixTraceStrongDualEquiv D) A) :
    HasGradientAt f Dᵀ A := by
  rw [hasGradientAt_iff_isLittleO]
  refine hf.isLittleO.congr' (Filter.Eventually.of_forall fun A' ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  congr 1
  rw [frobenius_inner_eq_trace_transpose_left_mul, Matrix.transpose_transpose]
  rfl

/-- If `f : Matrix m n ℝ → ℝ` has Fréchet derivative `B ↦ tr(D * B)` at `A`, then
`gradient f A = Dᵀ`. -/
theorem gradient_matrix_of_trace_fderiv
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} {D : Matrix n m ℝ}
    (hf : HasFDerivAt f (matrixTraceStrongDualEquiv D) A) :
    gradient f A = Dᵀ :=
  (hasGradientAt_matrix_of_trace_fderiv hf).gradient

/-- For any differentiable function `f : Matrix m n ℝ → ℝ` at `A`, its Frobenius gradient is the
transpose of the matrix representing `fderiv ℝ f A` under `matrixTraceStrongDualEquiv`. -/
theorem gradient_matrix_eq_transpose_symm_fderiv
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} (hf : DifferentiableAt ℝ f A) :
    gradient f A = (matrixTraceStrongDualEquiv.symm (fderiv ℝ f A))ᵀ := by
  apply gradient_matrix_of_trace_fderiv
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hf.hasFDerivAt

/-- For any differentiable function `f : Matrix m n ℝ → ℝ` at `A`, its Fréchet derivative in
direction `B` equals `tr((∇ f A)ᵀ * B)`. -/
theorem fderiv_matrix_eq_trace_gradient_transpose
    {f : Matrix m n ℝ → ℝ} {A : Matrix m n ℝ} (hf : DifferentiableAt ℝ f A)
    (B : Matrix m n ℝ) :
    fderiv ℝ f A B = ((gradient f A)ᵀ * B).trace := by
  have h1 : fderiv ℝ f A B =
      matrixTraceStrongDualEquiv (matrixTraceStrongDualEquiv.symm (fderiv ℝ f A)) B := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [h1, matrixTraceStrongDualEquiv_apply, gradient_matrix_eq_transpose_symm_fderiv hf,
    Matrix.transpose_transpose]

end MatrixFrobeniusCalculus

/-! ### Logistic Regression Loss and Gradients -/

section LogisticRegression

/-- Binary cross-entropy point loss `-(y * log(σ(z)) + (1 - y) * log(1 - σ(z)))` at label `y`
and logit `z`. -/
noncomputable def logisticPointLoss (y z : ℝ) : ℝ :=
  -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z))

/-- Unapplied definitional equation for `logisticPointLoss`. -/
theorem logisticPointLoss_def :
    logisticPointLoss = fun y z ↦
      -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z)) := by
  rfl

/-- Evaluation of `logisticPointLoss` at label `y` and logit `z`. -/
@[simp]
theorem logisticPointLoss_apply (y z : ℝ) :
    logisticPointLoss y z =
      -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z)) := by
  rfl

/-- For a positive label `y = 1`, the point loss simplifies to `-log(σ(z))`. -/
theorem logisticPointLoss_one (z : ℝ) :
    logisticPointLoss 1 z = -Real.log (Real.sigmoid z) := by
  simp only [logisticPointLoss_apply, one_mul, sub_self, zero_mul, add_zero]

/-- For a negative label `y = 0`, the point loss simplifies to `-log(1 - σ(z))`. -/
theorem logisticPointLoss_zero (z : ℝ) :
    logisticPointLoss 0 z = -Real.log (1 - Real.sigmoid z) := by
  simp only [logisticPointLoss_apply, zero_mul, sub_zero, one_mul, zero_add]

/-- For binary labels `y ∈ {0, 1}`, the logistic point loss is strictly positive for all `z`. -/
theorem logisticPointLoss_pos_of_binary {y : ℝ} (hy : y = 0 ∨ y = 1) (z : ℝ) :
    0 < logisticPointLoss y z := by
  have hpos : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hlt : Real.sigmoid z < 1 := Real.sigmoid_lt_one z
  rcases hy with rfl | rfl
  · rw [logisticPointLoss_zero]
    linarith [Real.log_neg (sub_pos.mpr hlt) (by linarith : 1 - Real.sigmoid z < 1)]
  · rw [logisticPointLoss_one]
    linarith [Real.log_neg hpos hlt]

/-- The derivative of the logistic point loss with respect to the logit `z` equals `σ(z) - y`. -/
theorem hasDerivAt_logisticPointLoss (y z : ℝ) :
    HasDerivAt (logisticPointLoss y) (Real.sigmoid z - y) z := by
  have hsig := Real.hasDerivAt_sigmoid z
  have hpos : Real.sigmoid z ≠ 0 := ne_of_gt (Real.sigmoid_pos z)
  have h1pos : 1 - Real.sigmoid z ≠ 0 := ne_of_gt (sub_pos.mpr (Real.sigmoid_lt_one z))
  have hlog1 := hsig.log hpos
  have hlog2 := (hsig.const_sub 1).log h1pos
  have hcomb := ((hlog1.const_mul y).add (hlog2.const_mul (1 - y))).neg
  have hfun : logisticPointLoss y =
      -((fun t ↦ y * Real.log (Real.sigmoid t)) +
        (fun t ↦ (1 - y) * Real.log (1 - Real.sigmoid t))) := by
    funext t
    simp only [logisticPointLoss_apply, Pi.neg_apply, Pi.add_apply]
  have hval : Real.sigmoid z - y =
      -(y * (Real.sigmoid z * (1 - Real.sigmoid z) / Real.sigmoid z) +
        (1 - y) * (-(Real.sigmoid z * (1 - Real.sigmoid z)) / (1 - Real.sigmoid z))) := by
    field_simp [hpos, h1pos]
    ring
  rw [hfun, hval]
  exact hcomb

/-- The derivative `deriv (logisticPointLoss y) z` equals `σ(z) - y`. -/
@[simp]
theorem deriv_logisticPointLoss (y z : ℝ) :
    deriv (logisticPointLoss y) z = Real.sigmoid z - y :=
  (hasDerivAt_logisticPointLoss y z).deriv

/-- Empirical logistic regression loss over a dataset matrix `X : Matrix (Fin N) (Fin D) ℝ`,
labels `y : Fin N → ℝ`, weight vector `W : EuclideanSpace ℝ (Fin D)`, and bias `b : ℝ`. -/
noncomputable def logisticLoss {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b)

/-- Unapplied definitional equation for `logisticLoss`. -/
theorem logisticLoss_def {N D : ℕ} :
    (logisticLoss (N := N) (D := D)) = fun X y W b ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b) := by
  rfl

/-- Evaluation of `logisticLoss` at dataset `X`, labels `y`, weight `W`, and bias `b`. -/
@[simp]
theorem logisticLoss_apply {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    logisticLoss X y W b =
      (N : ℝ)⁻¹ * ∑ i : Fin N, logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b) := by
  rfl

/-- For binary labels `y i ∈ {0, 1}`, the empirical logistic loss is nonnegative. -/
theorem logisticLoss_nonneg {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ) {y : Fin N → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    0 ≤ logisticLoss X y W b := by
  rw [logisticLoss_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (logisticPointLoss_pos_of_binary (hy i) _)

/-- For a nonempty dataset (`0 < N`) with binary labels `y i ∈ {0, 1}`, the empirical logistic
loss is strictly positive. -/
theorem logisticLoss_pos {N D : ℕ} (hN : 0 < N) (X : Matrix (Fin N) (Fin D) ℝ) {y : Fin N → ℝ}
    (hy : ∀ i, y i = 0 ∨ y i = 1) (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    0 < logisticLoss X y W b := by
  rw [logisticLoss_apply]
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact mul_pos hNpos (Finset.sum_pos (fun i _ ↦ logisticPointLoss_pos_of_binary (hy i) _) hne)

private lemma inner_transpose_mulVec_eq_sum {N D : ℕ} (X : Matrix (Fin N) (Fin D) ℝ)
    (r : Fin N → ℝ) (U : EuclideanSpace ℝ (Fin D)) :
    ⟪WithLp.toLp 2 ((N : ℝ)⁻¹ • Xᵀ.mulVec r), U⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, r i * (X.mulVec U.ofLp) i := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The Euclidean weight gradient of `logisticLoss X y · b` at `W` equals
`(1 / N) • Xᵀ *ᵥ (σ(X W + b) - y)`. -/
theorem hasGradientAt_logisticLoss_weight {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    HasGradientAt (fun w ↦ logisticLoss X y w b)
      (WithLp.toLp 2 ((N : ℝ)⁻¹ • Xᵀ.mulVec
        (fun i ↦ Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i))) W := by
  let r : Fin N → ℝ := fun i ↦ Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i
  let rowDual : Fin N → StrongDual ℝ (EuclideanSpace ℝ (Fin D)) :=
    fun i ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D)) (WithLp.toLp 2 (X i))
  have hrow_apply : ∀ (i : Fin N) (w : EuclideanSpace ℝ (Fin D)),
      rowDual i w = (X.mulVec w.ofLp) i := by
    intro i w
    change ⟪WithLp.toLp 2 (X i), w⟫_ℝ = ∑ j : Fin D, X i j * w.ofLp j
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hrow : ∀ i : Fin N,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ (X.mulVec w.ofLp) i + b) (rowDual i) W := by
    intro i
    have hfun : (fun w : EuclideanSpace ℝ (Fin D) ↦ (X.mulVec w.ofLp) i + b) =
        (fun w ↦ rowDual i w + b) := by
      funext w; rw [hrow_apply]
    rw [hfun]
    exact (rowDual i).hasFDerivAt.add_const b
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦
        logisticPointLoss (y i) ((X.mulVec w.ofLp) i + b)) (r i • rowDual i) W := by
    intro i _
    have hc := (hasDerivAt_logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b)).comp_hasFDerivAt
      W (hrow i)
    exact hc
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin D) ↦
        ∑ i : Fin N, logisticPointLoss (y i) ((X.mulVec w.ofLp) i + b))
      (∑ i : Fin N, r i • rowDual i) W := by
    convert HasFDerivAt.sum hterm using 1
    funext w; simp only [Finset.sum_apply]
  have hloss : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ logisticLoss X y w b)
      ((N : ℝ)⁻¹ • ∑ i : Fin N, r i • rowDual i) W := by
    simpa only [logisticLoss_apply] using hsum.const_mul (N : ℝ)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hloss using 1
  ext U
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
    FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hrow_apply]
  exact inner_transpose_mulVec_eq_sum X r U

/-- Closed-form expression for the weight gradient `gradient (fun w ↦ logisticLoss X y w b) W`. -/
theorem gradient_logisticLoss_weight {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    gradient (fun w ↦ logisticLoss X y w b) W =
      WithLp.toLp 2 ((N : ℝ)⁻¹ • Xᵀ.mulVec
        (fun i ↦ Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i)) :=
  (hasGradientAt_logisticLoss_weight X y W b).gradient

/-- Directional (Fréchet) derivative of the logistic loss with respect to the weight vector in
direction `U`. -/
theorem fderiv_logisticLoss_weight_apply {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W U : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    fderiv ℝ (fun w ↦ logisticLoss X y w b) W U =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i) * (X.mulVec U.ofLp) i := by
  rw [(hasGradientAt_logisticLoss_weight X y W b).fderiv_apply]
  exact inner_transpose_mulVec_eq_sum X _ U

/-- Matrix trace expression for the weight directional derivative of the logistic loss:
`dL(W)(U) = (1 / N) * tr((Xᵀ * (Ŷ - Y))ᵀ * U)`. -/
theorem fderiv_logisticLoss_weight_eq_trace {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W U : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    fderiv ℝ (fun w ↦ logisticLoss X y w b) W U =
      (N : ℝ)⁻¹ *
        ((Xᵀ * Matrix.replicateCol (Fin 1)
          (fun i ↦ Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i))ᵀ *
          Matrix.replicateCol (Fin 1) U.ofLp).trace := by
  rw [fderiv_logisticLoss_weight_apply, ← Matrix.replicateCol_mulVec]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The derivative of `logisticLoss X y W ·` with respect to the bias `b` equals
`(1 / N) * ∑ i, (σ((X W)_i + b) - y_i)`. -/
theorem hasDerivAt_logisticLoss_bias {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    HasDerivAt (fun b' ↦ logisticLoss X y W b')
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i)) b := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun b' : ℝ ↦ logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b'))
        (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i) b := by
    intro i _
    have hshift : HasDerivAt (fun b' : ℝ ↦ (X.mulVec W.ofLp) i + b') 1 b :=
      (hasDerivAt_id' b).const_add ((X.mulVec W.ofLp) i)
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b)).comp b hshift
  have hsum : HasDerivAt
      (fun b' : ℝ ↦ ∑ i : Fin N, logisticPointLoss (y i) ((X.mulVec W.ofLp) i + b'))
      (∑ i : Fin N, (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i)) b := by
    convert HasDerivAt.sum hterm using 1
    funext b'; simp only [Finset.sum_apply]
  simpa only [logisticLoss_apply] using hsum.const_mul (N : ℝ)⁻¹

/-- Closed-form expression for the bias derivative `deriv (fun b' ↦ logisticLoss X y W b') b`. -/
theorem deriv_logisticLoss_bias {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    deriv (fun b' ↦ logisticLoss X y W b') b =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i) :=
  (hasDerivAt_logisticLoss_bias X y W b).deriv

/-- Gradient form of the bias derivative on `ℝ`. -/
theorem gradient_logisticLoss_bias {N D : ℕ}
    (X : Matrix (Fin N) (Fin D) ℝ) (y : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin D)) (b : ℝ) :
    gradient (fun b' ↦ logisticLoss X y W b') b =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Real.sigmoid ((X.mulVec W.ofLp) i + b) - y i) := by
  rw [gradient_eq_deriv', deriv_logisticLoss_bias]

/-! ### Non-Vacuity Witness on a Concrete `2 × 2` Dataset -/

/-- Intended-domain witness on `N = 2, D = 2` with dataset `X = !![1, 0; 0, 1]` and binary labels
`y = ![1, 0]`: at `W = 0, b = 0`, the logistic loss is strictly positive, the weight gradient is
nonzero, and sufficiently small gradient descent steps strictly decrease the loss. -/
theorem logisticLoss_nonvacuity_two_by_two :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let y : Fin 2 → ℝ := ![1, 0]
    let W₀ : EuclideanSpace ℝ (Fin 2) := 0
    0 < logisticLoss X y W₀ 0 ∧
      gradient (fun w ↦ logisticLoss X y w 0) W₀ ≠ 0 ∧
      ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
        logisticLoss X y (W₀ - t • gradient (fun w ↦ logisticLoss X y w 0) W₀) 0 <
          logisticLoss X y W₀ 0 := by
  intro X y W₀
  have hy : ∀ i : Fin 2, y i = 0 ∨ y i = 1 := by
    intro i
    fin_cases i
    · right; rfl
    · left; rfl
  have hpos : 0 < logisticLoss X y W₀ 0 :=
    logisticLoss_pos (by decide : 0 < 2) X hy W₀ 0
  have hgrad_ne : gradient (fun w ↦ logisticLoss X y w 0) W₀ ≠ 0 := by
    rw [gradient_logisticLoss_weight]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hzero
    simp only [X, y, W₀, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_zero, Pi.zero_apply,
      mul_zero, add_zero, Real.sigmoid_zero, zero_mul] at h0
    norm_num at h0
  have hdiff : DifferentiableAt ℝ (fun w ↦ logisticLoss X y w 0) W₀ :=
    (hasGradientAt_logisticLoss_weight X y W₀ 0).differentiableAt
  exact ⟨hpos, hgrad_ne, gradient_descent_strict_decrease_euclidean hdiff hgrad_ne⟩

end LogisticRegression

end Papers.arxiv_2510_18862
