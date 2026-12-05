module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.NoncommRing

/-!
# Euler–Bernoulli Beam Reduction, Clifford Frames, and Zero-Curvature Compatibility

This module establishes the foundational algebraic and differential-equation framework for the
generalized Euler–Bernoulli beam and Clifford matrix string problem of Beals and Szmigielski
(`arXiv:2509.14639v1`, Sections 1 and 2):

1. **Clifford algebra orthonormal frames and normed algebra structure**:
   `CliffordOrthonormalFrame` packages an orthonormal basis `{e_μ}` of a finite-dimensional real
   quadratic space `(W, B)` satisfying `B e_μ e_ν = ε_μ δ_{μν}` with `ε_μ ∈ {1, -1}`,
   illustrated by the concrete Minkowski plane `minkowskiFrame` on `ℝ²` with signature `(+, -)`
   and Euclidean space `euclidFrame`. Via the left regular representation into continuous linear
   operators on `EuclideanSpace ℝ (Fin (2 ^ d))`, `CliffordAlgebra Q` carries canonical scoped
   `NormedRing`, `NormedAlgebra ℝ`, and `CompleteSpace` instances.
2. **Euler–Bernoulli beam to matrix string reduction**:
   `eulerBernoulli_iff_matrixString` proves the equivalence between the fourth-order Euler–Bernoulli
   beam ODE `D_x^2 (r(x) D_x^2 φ) = λ^2 m(x) φ` and the `2 × 2` first-order matrix string system
   `D_x^2 φ = λ M φ` with `M = !![0, r⁻¹; m, 0]`.
3. **Symmetric compatibility conditions (`lem:ZCC` and `lem:alphaZCC`)**:
   For the isospectral deformation flow `D_t φ = ((a - b_x) / 2 + b D_x) φ` in any normed
   associative `ℝ`-algebra `A`, `alpha_zeroCurvature_identity` derives the exact
   commutator-anticommutator compatibility identity, `deformFlow_boundary_zero` proves Dirichlet
   boundary preservation when `b(±1) = 0`, and `alpha_zeroCurvature_of_compat`,
   `zeroCurvature_of_compat`, `alpha_zeroCurvature_of_fundamentalPair`,
   `alpha_zeroCurvature_of_local_solutions`, `zeroCurvature_of_local_solutions`, and
   `alpha_zeroCurvature_of_pde` prove sufficiency and necessity of the symmetric zero-curvature
   system for both `α = 0` and general `α`.

## Main declarations

* `CliffordOrthonormalFrame`, `minkowskiBilin`, `minkowskiFrame`, `euclidBilin`, `euclidFrame`
* `cliffordNormedRing`, `cliffordNormedAlgebra`
* `eulerBernoulli_iff_matrixString`
* `symmOp`, `symmOp_eq`, `symmOp_right_add_left`
* `deformFlow`, `deformFlow_boundary_zero`
* `alpha_zeroCurvature_identity`, `alpha_zeroCurvature_of_compat`, `zeroCurvature_of_compat`
* `alpha_zeroCurvature_of_fundamentalPair`, `alpha_zeroCurvature_of_local_solutions`,
  `zeroCurvature_of_local_solutions`, `alpha_zeroCurvature_of_pde`

## Source correspondence

* Section 1 & Section 2 (`\eqref{eq:EBbeam}`–`\eqref{eq:Mstring}`):
  `eulerBernoulli_iff_matrixString`.
* Definition `\eqref{eq:t-flow-differential form}`, Lemma `\label{lem:ZCC}`, and Remark 2.3:
  `deformFlow`, `deformFlow_boundary_zero`, `symmOp_right_add_left`, `zeroCurvature_of_compat`,
  `zeroCurvature_of_local_solutions`.
* Subsection `\label{sec:Clifford beam}` (`\eqref{eq:Clifdef}`–`\eqref{eq:Clifdef2}`):
  `CliffordOrthonormalFrame`, `clifford_ι_mul_add`, `clifford_basis_mul_add`.
* Definitions `\label{def:alphaMstring}`, and
  Lemma `\label{lem:alphaZCC}`: `alpha_zeroCurvature_identity`, `alpha_zeroCurvature_of_compat`,
  `alpha_zeroCurvature_of_fundamentalPair`, `alpha_zeroCurvature_of_local_solutions`,
  `alpha_zeroCurvature_of_pde`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal

/-! ### Normed Algebra Structure on Finite-Dimensional Real Algebras & Clifford Algebras -/

/-- Left regular representation of a finite-dimensional real algebra into bounded linear
operators on Euclidean space. -/
noncomputable def lmulOpAlgHom (A : Type*) [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] :
    A →ₐ[ℝ] (EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ A))) :=
  let b := Module.finBasis ℝ A
  let e : A ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ A) → ℝ)).symm
  { toFun := fun a ↦
      ⟨(e.toLinearMap.comp (Algebra.lmul ℝ A a)).comp e.symm.toLinearMap,
        LinearMap.continuous_of_finiteDimensional _⟩
    map_one' := by ext x; simp [LinearMap.comp_apply]
    map_mul' := fun a b ↦ by ext x; simp [LinearMap.comp_apply, mul_assoc]
    map_zero' := by ext x; simp
    map_add' := fun a b ↦ by ext x; simp [LinearMap.comp_apply]
    commutes' := fun r ↦ by
      ext x
      rw [Algebra.algebraMap_eq_smul_one]
      simp [LinearMap.comp_apply] }

/-- Injectivity of the left regular representation `lmulOpAlgHom`. -/
lemma lmulOpAlgHom_injective (A : Type*) [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] :
    Function.Injective (lmulOpAlgHom A) := by
  intro a b hab
  let e : A ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ A)) :=
    (Module.finBasis ℝ A).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ A) → ℝ)).symm
  have h1 := DFunLike.congr_fun hab (e 1)
  simpa [lmulOpAlgHom, e] using h1

/-- Canonical normed ring structure on the Clifford algebra of a finite-dimensional real quadratic
space, induced by the left regular representation into bounded operators on Euclidean space. -/
@[instance_reducible]
noncomputable def cliffordNormedRing {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) :
    NormedRing (CliffordAlgebra Q) :=
  NormedRing.induced (CliffordAlgebra Q) _ (lmulOpAlgHom (CliffordAlgebra Q))
    (lmulOpAlgHom_injective (CliffordAlgebra Q))

/-- Scoped `NormedRing` instance on `CliffordAlgebra Q` via `cliffordNormedRing`. -/
noncomputable scoped instance instNormedRingCliffordAlgebra {W : Type*} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) :
    NormedRing (CliffordAlgebra Q) :=
  cliffordNormedRing Q

/-- Canonical normed `ℝ`-algebra structure on the Clifford algebra of a finite-dimensional real
quadratic space. -/
@[instance_reducible]
noncomputable def cliffordNormedAlgebra {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) :
    NormedAlgebra ℝ (CliffordAlgebra Q) :=
  NormedAlgebra.induced ℝ (CliffordAlgebra Q) _ (lmulOpAlgHom (CliffordAlgebra Q))

/-- Scoped `NormedAlgebra ℝ` instance on `CliffordAlgebra Q` via `cliffordNormedAlgebra`. -/
noncomputable scoped instance instNormedAlgebraCliffordAlgebra {W : Type*} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) :
    NormedAlgebra ℝ (CliffordAlgebra Q) :=
  cliffordNormedAlgebra Q

/-! ### Clifford Algebra Orthonormal Frames -/

/-- An orthonormal basis `{e_μ}` of a `d`-dimensional real vector space `W` equipped with a
symmetric bilinear form `B`, satisfying `B (e μ) (e ν) = if μ = ν then sign μ else 0` where
each `sign μ ∈ {1, -1}`. -/
structure CliffordOrthonormalFrame {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (d : ℕ) where
  /-- The basis vectors indexed by `Fin d`. -/
  basis : Module.Basis (Fin d) ℝ W
  /-- The signature signs `ε_μ ∈ {1, -1}`. -/
  sign : Fin d → ℝ
  /-- Each signature sign equals `1` or `-1`. -/
  sign_eq : ∀ μ, sign μ = 1 ∨ sign μ = -1
  /-- Orthogonality and normalization of the basis with respect to `B`. -/
  bilin_basis : ∀ μ ν, B (basis μ) (basis ν) = if μ = ν then sign μ else 0

namespace CliffordOrthonormalFrame

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
  (F : CliffordOrthonormalFrame B d)

@[simp]
lemma sign_sq (μ : Fin d) : F.sign μ * F.sign μ = 1 := by
  rcases F.sign_eq μ with h | h <;> rw [h] <;> norm_num

@[simp]
lemma sign_ne_zero (μ : Fin d) : F.sign μ ≠ 0 := by
  rcases F.sign_eq μ with h | h <;> rw [h] <;> norm_num

/-- Fundamental Clifford anticommutation relation `w₁ w₂ + w₂ w₁ = 2 B(w₁, w₂)` in
`CliffordAlgebra B.toQuadraticMap` for a symmetric bilinear form `B`. -/
theorem clifford_ι_mul_add (hB : B.IsSymm) (w₁ w₂ : W) :
    CliffordAlgebra.ι B.toQuadraticMap w₁ * CliffordAlgebra.ι B.toQuadraticMap w₂ +
      CliffordAlgebra.ι B.toQuadraticMap w₂ * CliffordAlgebra.ι B.toQuadraticMap w₁ =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B w₁ w₂) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  congr 1
  change B (w₁ + w₂) (w₁ + w₂) - B w₁ w₁ - B w₂ w₂ = 2 * B w₁ w₂
  simp only [map_add, LinearMap.add_apply, hB.eq w₂ w₁]
  ring

/-- Orthonormal basis Clifford relation `e_μ e_ν + e_ν e_μ = 2 ε_μ δ_{μν}`. -/
theorem clifford_basis_mul_add (hB : B.IsSymm) (μ ν : Fin d) :
    CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis ν) +
      CliffordAlgebra.ι B.toQuadraticMap (F.basis ν) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap)
        (if μ = ν then 2 * F.sign μ else 0) := by
  rw [clifford_ι_mul_add hB, F.bilin_basis]
  split_ifs <;> simp

/-- Coordinates of a vector `w` against the basis `{e_μ}` equal `ε_μ B(w, e_μ)`. -/
theorem repr_eq_sign_mul_bilin (w : W) (μ : Fin d) :
    F.basis.repr w μ = F.sign μ * B w (F.basis μ) := by
  conv_rhs => rw [← Module.Basis.sum_repr F.basis w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    F.bilin_basis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_left_comm, F.sign_sq, mul_one]

/-- Expansion of any vector `w` in the orthonormal basis as `∑ μ, (ε_μ B(w, e_μ)) • e_μ`. -/
theorem eq_sum_bilin_smul (w : W) :
    w = ∑ μ : Fin d, (F.sign μ * B w (F.basis μ)) • F.basis μ := by
  conv_lhs => rw [← Module.Basis.sum_repr F.basis w]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [F.repr_eq_sign_mul_bilin]

/-- Expanding `B u v` in coordinates as `∑ μ, ε_μ u_μ v_μ`. -/
theorem bilin_eq_sum (u v : W) :
    B u v = ∑ μ : Fin d, F.sign μ * (F.basis.repr u μ * F.basis.repr v μ) := by
  conv_lhs => rw [← Module.Basis.sum_repr F.basis u, ← Module.Basis.sum_repr F.basis v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    F.bilin_basis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- In an orthonormal frame, `B` is automatically symmetric. -/
theorem isSymm (F : CliffordOrthonormalFrame B d) : B.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [F.bilin_eq_sum u v, F.bilin_eq_sum v u]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- In an orthonormal frame, `B` is automatically nondegenerate. -/
theorem nondegenerate (F : CliffordOrthonormalFrame B d) : B.Nondegenerate := by
  have hO : B.iIsOrtho F.basis := fun μ ν hμν ↦ by
    change B (F.basis μ) (F.basis ν) = 0
    simp [F.bilin_basis, hμν]
  refine (hO.nondegenerate_iff_not_isOrtho_basis_self B F.basis).mpr fun μ ↦ ?_
  simp [F.bilin_basis, F.sign_ne_zero μ]

end CliffordOrthonormalFrame

/-- Minkowski bilinear form of signature `(+, -)` on `ℝ² = Fin 2 → ℝ`. -/
def minkowskiBilin : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 - u 1 * v 1)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma minkowskiBilin_apply (u v : Fin 2 → ℝ) :
    minkowskiBilin u v = u 0 * v 0 - u 1 * v 1 :=
  rfl

/-- Concrete orthonormal frame for `minkowskiBilin` on `ℝ²` with signature `(1, -1)`. -/
noncomputable def minkowskiFrame : CliffordOrthonormalFrame minkowskiBilin 2 where
  basis := Pi.basisFun ℝ (Fin 2)
  sign := ![1, -1]
  sign_eq := fun μ ↦ by fin_cases μ <;> simp
  bilin_basis := fun μ ν ↦ by fin_cases μ <;> fin_cases ν <;> simp

@[simp]
lemma minkowskiFrame_basis : minkowskiFrame.basis = Pi.basisFun ℝ (Fin 2) :=
  rfl

@[simp]
lemma minkowskiFrame_sign : minkowskiFrame.sign = ![1, -1] :=
  rfl

/-- Standard Euclidean bilinear form on `Fin d → ℝ`. -/
def euclidBilin (d : ℕ) : LinearMap.BilinForm ℝ (Fin d → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ μ : Fin d, u μ * v μ)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum])

/-- Concrete orthonormal frame for `euclidBilin d` on `ℝ^d` with signature `(1, ..., 1)`. -/
noncomputable def euclidFrame (d : ℕ) : CliffordOrthonormalFrame (euclidBilin d) d where
  basis := Pi.basisFun ℝ (Fin d)
  sign := fun _ ↦ 1
  sign_eq := fun _ ↦ Or.inl rfl
  bilin_basis := fun μ ν ↦ by
    simp only [euclidBilin, LinearMap.mk₂_apply, Pi.basisFun_apply]
    by_cases h : μ = ν
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h, Ne.symm h]

@[simp]
lemma euclidFrame_basis (d : ℕ) : (euclidFrame d).basis = Pi.basisFun ℝ (Fin d) :=
  rfl

@[simp]
lemma euclidFrame_sign (d : ℕ) (μ : Fin d) : (euclidFrame d).sign μ = 1 :=
  rfl

/-! ### Euler–Bernoulli Beam to Matrix String Equivalence -/

/-- Equivalence between the fourth-order Euler–Bernoulli beam equation
`D_x^2 (r(x) D_x^2 φ) = λ^2 m(x) φ` and the `2 × 2` matrix string equation `D_x^2 Φ = λ M Φ`
where `Φ = ![φ, (λ n)⁻¹ D_x^2 φ]`, `n = r⁻¹`, and `M = !![0, n; m, 0]`. -/
theorem eulerBernoulli_iff_matrixString {r m φ : ℝ → ℝ} {lam : ℝ} {x : ℝ}
    (hr : ∀ᶠ y in 𝓝 x, r y ≠ 0) (hlam : lam ≠ 0) :
    let n : ℝ → ℝ := fun y ↦ (r y)⁻¹
    let φ₁ : ℝ → ℝ := φ
    let φ₂ : ℝ → ℝ := fun y ↦ (lam * n y)⁻¹ * deriv (deriv φ) y
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.of ![![0, n y], ![m y, 0]]
    deriv (deriv (fun y ↦ r y * deriv (deriv φ) y)) x = lam ^ 2 * m x * φ x ↔
      deriv (deriv φ₁) x = lam * ((M x *ᵥ ![φ₁ x, φ₂ x]) 0) ∧
      deriv (deriv φ₂) x = lam * ((M x *ᵥ ![φ₁ x, φ₂ x]) 1) := by
  intro n φ₁ φ₂ M
  have hrx : r x ≠ 0 := hr.self_of_nhds
  have hn : n x ≠ 0 := inv_ne_zero hrx
  have h1 : deriv (deriv φ₁) x = lam * ((M x *ᵥ ![φ₁ x, φ₂ x]) 0) := by
    simp only [M, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, φ₁, φ₂]
    field_simp [hlam, hn]
  have h2 : (fun y ↦ r y * deriv (deriv φ) y) =ᶠ[𝓝 x] fun y ↦ lam * φ₂ y := by
    refine hr.mono fun y hry ↦ ?_
    have hny : n y ≠ 0 := inv_ne_zero hry
    simp only [φ₂, n]
    field_simp [hlam, hny, hry]
  have hd1 : deriv (fun y ↦ r y * deriv (deriv φ) y) =ᶠ[𝓝 x]
      fun y ↦ lam * deriv φ₂ y := by
    refine h2.deriv.trans (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [deriv_const_mul_field]
  have hderiv : deriv (deriv (fun y ↦ r y * deriv (deriv φ) y)) x = lam * deriv (deriv φ₂) x := by
    change deriv (fun y ↦ deriv (fun z ↦ r z * deriv (deriv φ) z) y) x = _
    rw [hd1.deriv_eq, deriv_const_mul_field]
  have hrhs1 : (M x *ᵥ ![φ₁ x, φ₂ x]) 1 = m x * φ₁ x := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hderiv, hrhs1]
  refine ⟨fun h ↦ ⟨h1, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · apply mul_left_cancel₀ hlam
    linear_combination h
  · linear_combination lam * h

/-! ### Symmetric Differential Operator and Isospectral Deformation Flow -/

/-- The right-acting symmetric Camassa–Holm differential operator `L_M^→ f = (M * f)_x + M * f_x`
on functions valued in an associative `ℝ`-algebra `A`. -/
noncomputable def symmOp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M f : ℝ → A) (x : ℝ) : A :=
  deriv (fun y ↦ M y * f y) x + M x * deriv f x

/-- The left-acting symmetric Camassa–Holm differential operator `b L_M^← = (b * M)_x + b_x * M`
on functions valued in an associative `ℝ`-algebra `A`. -/
noncomputable def symmOpLeft {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M f : ℝ → A) (x : ℝ) : A :=
  deriv (fun y ↦ f y * M y) x + deriv f x * M x

theorem symmOp_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {M f : ℝ → A} {M' f' : A} {x : ℝ} (hM : HasDerivAt M M' x) (hf : HasDerivAt f f' x) :
    symmOp M f x = M' * f x + M x * f' + M x * f' := by
  change deriv (M * f) x + M x * deriv f x = _
  rw [(hM.mul hf).deriv, hf.deriv]

theorem symmOpLeft_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {M f : ℝ → A} {M' f' : A} {x : ℝ} (hM : HasDerivAt M M' x) (hf : HasDerivAt f f' x) :
    symmOpLeft M f x = f' * M x + f x * M' + f' * M x := by
  change deriv (f * M) x + deriv f x * M x = _
  rw [(hf.mul hM).deriv, hf.deriv]

/-- Anticommutator expansion of the symmetric operator sum
`L_M^→ b + b L_M^← = (M b + b M)_x + M b_x + b_x M`. -/
theorem symmOp_right_add_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {M b : ℝ → A} {M' b' : A} {x : ℝ} (hM : HasDerivAt M M' x) (hb : HasDerivAt b b' x) :
    symmOp M b x + symmOpLeft M b x =
      deriv (fun y ↦ M y * b y + b y * M y) x + M x * b' + b' * M x := by
  have hsum : HasDerivAt (fun y ↦ M y * b y + b y * M y)
      ((M' * b x + M x * b') + (b' * M x + b x * M')) x :=
    (hM.mul hb).add (hb.mul hM)
  rw [symmOp_eq hM hb, symmOpLeft_eq hM hb, hsum.deriv]
  abel

/-- Isospectral deformation operator `D_t φ = ((a - b_x) / 2 + b D_x) φ`. -/
noncomputable def deformFlow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a b φ : ℝ → A) (x : ℝ) : A :=
  ((1 / 2 : ℝ) • (a x - deriv b x)) * φ x + b x * deriv φ x

lemma deformFlow_def {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a b φ : ℝ → A) (x : ℝ) :
    deformFlow a b φ x = ((1 / 2 : ℝ) • (a x - deriv b x)) * φ x + b x * deriv φ x :=
  rfl

/-- Preservation of Dirichlet boundary conditions at `x = ±1` under `deformFlow` whenever
`b (-1) = 0` and `b 1 = 0`. -/
theorem deformFlow_boundary_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {a b φ : ℝ → A} (hφm : φ (-1) = 0) (hφp : φ 1 = 0) (hbm : b (-1) = 0) (hbp : b 1 = 0) :
    deformFlow a b φ (-1) = 0 ∧ deformFlow a b φ 1 = 0 := by
  simp [deformFlow, hφm, hφp, hbm, hbp]

/-! ### General Zero-Curvature Compatibility Identity and Equivalence (`lem:ZCC`, `lem:alphaZCC`) -/

section Compatibility

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Core differential identity for the zero-curvature compatibility of the `α`-matrix string
equation `φ_xx = (α • 1 + λ • M) * φ` and the deformation flow `ψ = deformFlow a b φ`.

Computes `ψ_xx - (α • 1 + λ • M) * ψ - λ • (M_t * φ)` directly as a linear combination of
`φ` and `φ_x` whose coefficients are the two symmetric compatibility expressions. -/
theorem alpha_zeroCurvature_identity {M M' b b' b'' b''' a a' a'' φ φ' : ℝ → A}
    {M_t : A} {alpha lam x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x)
    (hM₁ : HasDerivAt M (M' x) x)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : HasDerivAt b'' (b''' x) x)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : HasDerivAt a' (a'' x) x)
    (hφ₁ : ∀ y ∈ s, HasDerivAt φ (φ' y) y)
    (hφ₂ : ∀ y ∈ s, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y) :
    let ψ : ℝ → A := fun y ↦ ((1 / 2 : ℝ) • (a y - b' y)) * φ y + b y * φ' y
    let ψ' : ℝ → A := fun y ↦
      ((1 / 2 : ℝ) • (a' y - b'' y) + alpha • b y + lam • (b y * M y)) * φ y +
        ((1 / 2 : ℝ) • (a y + b' y)) * φ' y
    (∀ y ∈ s, HasDerivAt ψ (ψ' y) y) ∧
    ∃ ψ'' : A, HasDerivAt ψ' ψ'' x ∧
      ψ'' - (alpha • 1 + lam • M x) * ψ x - lam • (M_t * φ x) =
        (-(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
          (lam / 2) • (M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) +
            b x * M' x + (a x * M x - M x * a x)) -
          lam • M_t +
          (1 / 2 : ℝ) • (a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x))) *
          φ x +
        (a' x + lam • (b x * M x - M x * b x)) * φ' x := by
  intro ψ ψ'
  have hψ : ∀ y ∈ s, HasDerivAt ψ (ψ' y) y := by
    intro y hy
    have hc : HasDerivAt (fun z ↦ (1 / 2 : ℝ) • (a z - b' z))
        ((1 / 2 : ℝ) • (a' y - b'' y)) y :=
      ((ha₁ y hy).sub (hb₂ y hy)).const_smul (1 / 2 : ℝ)
    have h1 := hc.mul (hφ₁ y hy)
    have h2 := (hb₁ y hy).mul (hφ₂ y hy)
    refine (h1.add h2).congr_deriv ?_
    dsimp only [ψ']
    simp only [smul_add, smul_sub, add_mul, sub_mul, mul_add, one_mul,
      mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    module
  refine ⟨hψ, ?_⟩
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hc1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) • (a' y - b'' y) + alpha • b y +
      lam • (b y * M y))
      ((1 / 2 : ℝ) • (a'' x - b''' x) + alpha • b' x +
        lam • (b' x * M x + b x * M' x)) x :=
    (((ha₂.sub hb₃).const_smul (1 / 2 : ℝ)).add ((hb₁ x hx).const_smul alpha)).add
      (((hb₁ x hx).mul hM₁).const_smul lam)
  have hc2 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) • (a y + b' y))
      ((1 / 2 : ℝ) • (a' x + b'' x)) x :=
    ((ha₁ x hx).add (hb₂ x hx)).const_smul (1 / 2 : ℝ)
  have hψ' := (hc1.mul (hφ₁ x hx)).add (hc2.mul (hφ₂ x hx))
  refine ⟨_, hψ', ?_⟩
  dsimp only [ψ]
  simp only [smul_add, smul_sub, neg_smul, add_mul, sub_mul, neg_mul,
    mul_add, mul_sub, one_mul, mul_assoc,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  module

private lemma second_deriv_deformFlow_eq {M M' b b' b'' b''' a a' a'' φ φ' : ℝ → A}
    {alpha lam x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x)
    (hM₁ : HasDerivAt M (M' x) x)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : HasDerivAt b'' (b''' x) x)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : HasDerivAt a' (a'' x) x)
    (hφ₁ : ∀ y ∈ s, HasDerivAt φ (φ' y) y)
    (hφ₂ : ∀ y ∈ s, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y) :
    let ψ : ℝ → A := fun y ↦ ((1 / 2 : ℝ) • (a y - b' y)) * φ y + b y * φ' y
    let ψ' : ℝ → A := fun y ↦
      ((1 / 2 : ℝ) • (a' y - b'' y) + alpha • b y + lam • (b y * M y)) * φ y +
        ((1 / 2 : ℝ) • (a y + b' y)) * φ' y
    deformFlow a b φ x = ψ x ∧
      ∀ ψ'' : A, HasDerivAt ψ' ψ'' x → deriv (deriv (deformFlow a b φ)) x = ψ'' := by
  intro ψ ψ'
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hdeform : ∀ y ∈ s, deformFlow a b φ y = ψ y := by
    intro y hy
    rw [deformFlow, (hb₁ y hy).deriv, (hφ₁ y hy).deriv]
  obtain ⟨hψ, _, _, _⟩ :=
    alpha_zeroCurvature_identity (M_t := (0 : A)) hs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hφ₁ hφ₂
  refine ⟨hdeform x hx, fun ψ'' hψ' ↦ ?_⟩
  have hnhds : ∀ᶠ y in 𝓝 x, s ∈ 𝓝 y := eventually_eventually_nhds.mpr hs
  have hd1 : deriv (deformFlow a b φ) =ᶠ[𝓝 x] ψ' := by
    filter_upwards [hnhds] with y hy
    have heq : deformFlow a b φ =ᶠ[𝓝 y] ψ := by
      filter_upwards [hy] with z hz
      exact hdeform z hz
    rw [heq.deriv_eq, (hψ y (mem_of_mem_nhds hy)).deriv]
  rw [hd1.deriv_eq, hψ'.deriv]

/-- Sufficiency of the symmetric compatibility equations for the `α`-shifted matrix string:
if `a_x + λ [b, M] = 0` and
`λ M_t = -b_xxx / 2 + 2 α b_x + (λ / 2) ((M b + b M)_x + M b_x + b_x M + [a, M])`,
then every solution `φ` of `φ_xx = (α • 1 + λ • M) * φ` satisfies
`(deformFlow a b φ)_xx = (α • 1 + λ • M) * (deformFlow a b φ) + λ • (M_t * φ)`. -/
theorem alpha_zeroCurvature_of_compat {M M' b b' b'' b''' a a' a'' φ φ' : ℝ → A}
    {M_t : A} {alpha lam x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x)
    (hM₁ : HasDerivAt M (M' x) x)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : HasDerivAt b'' (b''' x) x)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : HasDerivAt a' (a'' x) x)
    (hφ₁ : ∀ y ∈ s, HasDerivAt φ (φ' y) y)
    (hφ₂ : ∀ y ∈ s, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y)
    (hcompat₂ : ∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0)
    (hcompat₁ : lam • M_t = -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
      (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
        M x * b' x + b' x * M x + (a x * M x - M x * a x))) :
    deriv (deriv (deformFlow a b φ)) x =
      (alpha • 1 + lam • M x) * deformFlow a b φ x + lam • (M_t * φ x) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  obtain ⟨_, ψ'', hψ', hid⟩ :=
    alpha_zeroCurvature_identity (M_t := M_t) hs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hφ₁ hφ₂
  obtain ⟨hdefx, hdd⟩ :=
    second_deriv_deformFlow_eq hs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hφ₁ hφ₂
  rw [hdd ψ'' hψ', hdefx]
  have hzero : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y)) 0 x :=
    (hasDerivAt_const x (0 : A)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hs (fun y hy ↦ hcompat₂ y hy))
  have hderiv2 : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y))
      (a'' x + lam • (b' x * M x + b x * M' x - (M' x * b x + M x * b' x))) x :=
    ha₂.add ((((hb₁ x hx).mul hM₁).sub (hM₁.mul (hb₁ x hx))).const_smul lam)
  have ha''_eq : a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x) = 0 := by
    have h := hderiv2.unique hzero
    simpa only [sub_add_eq_sub_sub] using h
  have hsymm := symmOp_right_add_left hM₁ (hb₁ x hx)
  rw [symmOp_eq hM₁ (hb₁ x hx), symmOpLeft_eq hM₁ (hb₁ x hx)] at hsymm
  have hexp : M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) + b x * M' x =
      deriv (fun y ↦ M y * b y + b y * M y) x + M x * b' x + b' x * M x := by
    rw [← hsymm, two_smul, two_smul]; abel
  have hcoeff1 : -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
      (lam / 2) • (M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) +
        b x * M' x + (a x * M x - M x * a x)) -
      lam • M_t +
      (1 / 2 : ℝ) • (a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x)) = 0 := by
    rw [hexp, ha''_eq, smul_zero, add_zero, ← hcompat₁, sub_self]
  have hcoeff2 : a' x + lam • (b x * M x - M x * b x) = 0 := hcompat₂ x hx
  rw [hcoeff1, hcoeff2, zero_mul, zero_mul, add_zero] at hid
  exact sub_eq_zero.mp (by simpa only [sub_add_eq_sub_sub] using hid)

/-- Sufficiency of the symmetric compatibility equations for the unshifted (`α = 0`)
matrix string. -/
theorem zeroCurvature_of_compat {M M' b b' b'' b''' a a' a'' φ φ' : ℝ → A}
    {M_t : A} {lam x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x)
    (hM₁ : HasDerivAt M (M' x) x)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : HasDerivAt b'' (b''' x) x)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : HasDerivAt a' (a'' x) x)
    (hφ₁ : ∀ y ∈ s, HasDerivAt φ (φ' y) y)
    (hφ₂ : ∀ y ∈ s, HasDerivAt φ' ((lam • M y) * φ y) y)
    (hcompat₂ : ∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0)
    (hcompat₁ : lam • M_t = -(1 / 2 : ℝ) • b''' x +
      (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
        M x * b' x + b' x * M x + (a x * M x - M x * a x))) :
    deriv (deriv (deformFlow a b φ)) x =
      (lam • M x) * deformFlow a b φ x + lam • (M_t * φ x) := by
  have hcompat₁' : lam • M_t = -(1 / 2 : ℝ) • b''' x + (2 * (0 : ℝ)) • b' x +
      (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
        M x * b' x + b' x * M x + (a x * M x - M x * a x)) := by
    simpa using hcompat₁
  have hφ₂' : ∀ y ∈ s, HasDerivAt φ' (((0 : ℝ) • 1 + lam • M y) * φ y) y := by
    simpa using hφ₂
  simpa using alpha_zeroCurvature_of_compat hs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hφ₁ hφ₂' hcompat₂ hcompat₁'

/-- Necessity of the symmetric compatibility equations from a fundamental pair of
solutions `(φ₁, φ₂)` whose Wronskian matrix at `x` is a unit in `Matrix (Fin 2) (Fin 2) A`. -/
theorem alpha_zeroCurvature_of_fundamentalPair {M M' b b' b'' b''' a a' a'' : ℝ → A}
    {M_t : ℝ → A} {alpha lam : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hM₁ : ∀ y ∈ s, HasDerivAt M (M' y) y)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : ∀ y ∈ s, HasDerivAt b'' (b''' y) y)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : ∀ y ∈ s, HasDerivAt a' (a'' y) y)
    {φ₁ φ₁' φ₂ φ₂' : ℝ → A}
    (hφ₁_d1 : ∀ y ∈ s, HasDerivAt φ₁ (φ₁' y) y)
    (hφ₁_d2 : ∀ y ∈ s, HasDerivAt φ₁' ((alpha • 1 + lam • M y) * φ₁ y) y)
    (hφ₂_d1 : ∀ y ∈ s, HasDerivAt φ₂ (φ₂' y) y)
    (hφ₂_d2 : ∀ y ∈ s, HasDerivAt φ₂' ((alpha • 1 + lam • M y) * φ₂ y) y)
    (hlax₁ : ∀ y ∈ s, deriv (deriv (deformFlow a b φ₁)) y =
      (alpha • 1 + lam • M y) * deformFlow a b φ₁ y + lam • (M_t y * φ₁ y))
    (hlax₂ : ∀ y ∈ s, deriv (deriv (deformFlow a b φ₂)) y =
      (alpha • 1 + lam • M y) * deformFlow a b φ₂ y + lam • (M_t y * φ₂ y))
    (hwronsk : ∀ y ∈ s, IsUnit (Matrix.of ![![φ₁ y, φ₂ y], ![φ₁' y, φ₂' y]])) :
    ∀ x ∈ s,
      a' x + lam • (b x * M x - M x * b x) = 0 ∧
      lam • M_t x = -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * b' x + b' x * M x + (a x * M x - M x * a x)) := by
  have hcompat₂ : ∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0 := by
    intro y hy
    have hys : s ∈ 𝓝 y := hs.mem_nhds hy
    obtain ⟨_, ψ₁'', hψ₁', hid₁⟩ :=
      alpha_zeroCurvature_identity (M_t := M_t y) hys (hM₁ y hy) hb₁ hb₂ (hb₃ y hy)
        ha₁ (ha₂ y hy) hφ₁_d1 hφ₁_d2
    obtain ⟨hdef₁, hdd₁⟩ :=
      second_deriv_deformFlow_eq hys (hM₁ y hy) hb₁ hb₂ (hb₃ y hy) ha₁ (ha₂ y hy) hφ₁_d1 hφ₁_d2
    obtain ⟨_, ψ₂'', hψ₂', hid₂⟩ :=
      alpha_zeroCurvature_identity (M_t := M_t y) hys (hM₁ y hy) hb₁ hb₂ (hb₃ y hy)
        ha₁ (ha₂ y hy) hφ₂_d1 hφ₂_d2
    obtain ⟨hdef₂, hdd₂⟩ :=
      second_deriv_deformFlow_eq hys (hM₁ y hy) hb₁ hb₂ (hb₃ y hy) ha₁ (ha₂ y hy) hφ₂_d1 hφ₂_d2
    have heq₁ :
        ψ₁'' - (alpha • 1 + lam • M y) * deformFlow a b φ₁ y - lam • (M_t y * φ₁ y) = 0 := by
      rw [← hdd₁ ψ₁'' hψ₁', hlax₁ y hy]
      abel
    have heq₂ :
        ψ₂'' - (alpha • 1 + lam • M y) * deformFlow a b φ₂ y - lam • (M_t y * φ₂ y) = 0 := by
      rw [← hdd₂ ψ₂'' hψ₂', hlax₂ y hy]
      abel
    rw [hdef₁] at heq₁
    rw [hdef₂] at heq₂
    set C₁ : A := -(1 / 2 : ℝ) • b''' y + (2 * alpha) • b' y +
      (lam / 2) • (M' y * b y + (2 : ℝ) • (M y * b' y) + (2 : ℝ) • (b' y * M y) +
        b y * M' y + (a y * M y - M y * a y)) -
      lam • M_t y +
      (1 / 2 : ℝ) • (a'' y + lam • (b' y * M y + b y * M' y - M' y * b y - M y * b' y))
    set C₂ : A := a' y + lam • (b y * M y - M y * b y)
    have hrow₁ : C₁ * φ₁ y + C₂ * φ₁' y = 0 := hid₁.symm.trans heq₁
    have hrow₂ : C₁ * φ₂ y + C₂ * φ₂' y = 0 := hid₂.symm.trans heq₂
    obtain ⟨U, hU⟩ := hwronsk y hy
    have hmul : (![C₁, C₂] ᵥ* (U : Matrix (Fin 2) (Fin 2) A)) = 0 := by
      rw [hU]
      ext j
      fin_cases j
      · simpa [Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_two] using hrow₁
      · simpa [Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_two] using hrow₂
    have hvec : ![C₁, C₂] = 0 := by
      calc ![C₁, C₂] = ![C₁, C₂] ᵥ* ((U : Matrix (Fin 2) (Fin 2) A) *
            (↑U⁻¹ : Matrix (Fin 2) (Fin 2) A)) := by simp
        _ = (![C₁, C₂] ᵥ* (U : Matrix (Fin 2) (Fin 2) A)) ᵥ*
            (↑U⁻¹ : Matrix (Fin 2) (Fin 2) A) := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.zero_vecMul]
    exact congrFun hvec 1
  intro x hx
  refine ⟨hcompat₂ x hx, ?_⟩
  have hxs : s ∈ 𝓝 x := hs.mem_nhds hx
  obtain ⟨_, ψ₁'', hψ₁', hid₁⟩ :=
    alpha_zeroCurvature_identity (M_t := M_t x) hxs (hM₁ x hx) hb₁ hb₂ (hb₃ x hx)
      ha₁ (ha₂ x hx) hφ₁_d1 hφ₁_d2
  obtain ⟨hdef₁, hdd₁⟩ :=
    second_deriv_deformFlow_eq hxs (hM₁ x hx) hb₁ hb₂ (hb₃ x hx) ha₁ (ha₂ x hx) hφ₁_d1 hφ₁_d2
  obtain ⟨_, ψ₂'', hψ₂', hid₂⟩ :=
    alpha_zeroCurvature_identity (M_t := M_t x) hxs (hM₁ x hx) hb₁ hb₂ (hb₃ x hx)
      ha₁ (ha₂ x hx) hφ₂_d1 hφ₂_d2
  obtain ⟨hdef₂, hdd₂⟩ :=
    second_deriv_deformFlow_eq hxs (hM₁ x hx) hb₁ hb₂ (hb₃ x hx) ha₁ (ha₂ x hx) hφ₂_d1 hφ₂_d2
  have heq₁ : ψ₁'' - (alpha • 1 + lam • M x) * deformFlow a b φ₁ x -
      lam • (M_t x * φ₁ x) = 0 := by
    rw [← hdd₁ ψ₁'' hψ₁', hlax₁ x hx]; abel
  have heq₂ : ψ₂'' - (alpha • 1 + lam • M x) * deformFlow a b φ₂ x -
      lam • (M_t x * φ₂ x) = 0 := by
    rw [← hdd₂ ψ₂'' hψ₂', hlax₂ x hx]; abel
  rw [hdef₁] at heq₁
  rw [hdef₂] at heq₂
  set C₁ : A := -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
    (lam / 2) • (M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) +
      b x * M' x + (a x * M x - M x * a x)) -
    lam • M_t x +
    (1 / 2 : ℝ) • (a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x))
  have hrow₁ : C₁ * φ₁ x = 0 := by
    have h := hid₁.symm.trans heq₁
    rw [hcompat₂ x hx, zero_mul, add_zero] at h
    exact h
  have hrow₂ : C₁ * φ₂ x = 0 := by
    have h := hid₂.symm.trans heq₂
    rw [hcompat₂ x hx, zero_mul, add_zero] at h
    exact h
  obtain ⟨U, hU⟩ := hwronsk x hx
  have hC₁ : C₁ = 0 := by
    have hmul : (![C₁, (0 : A)] ᵥ* (U : Matrix (Fin 2) (Fin 2) A)) = 0 := by
      rw [hU]
      ext j
      fin_cases j
      · simpa [Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_two] using hrow₁
      · simpa [Matrix.vecMul, Matrix.of_apply, Fin.sum_univ_two] using hrow₂
    have hvec : ![C₁, (0 : A)] = 0 := by
      calc ![C₁, (0 : A)] = ![C₁, (0 : A)] ᵥ* ((U : Matrix (Fin 2) (Fin 2) A) *
            (↑U⁻¹ : Matrix (Fin 2) (Fin 2) A)) := by simp
        _ = (![C₁, (0 : A)] ᵥ* (U : Matrix (Fin 2) (Fin 2) A)) ᵥ*
            (↑U⁻¹ : Matrix (Fin 2) (Fin 2) A) := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.zero_vecMul]
    exact congrFun hvec 0
  have hzero : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y)) 0 x :=
    (hasDerivAt_const x (0 : A)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hxs (fun y hy ↦ hcompat₂ y hy))
  have hderiv2 : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y))
      (a'' x + lam • (b' x * M x + b x * M' x - (M' x * b x + M x * b' x))) x :=
    (ha₂ x hx).add ((((hb₁ x hx).mul (hM₁ x hx)).sub ((hM₁ x hx).mul (hb₁ x hx))).const_smul lam)
  have ha''_eq : a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x) = 0 := by
    have h := hderiv2.unique hzero
    simpa only [sub_add_eq_sub_sub] using h
  have hsymm := symmOp_right_add_left (hM₁ x hx) (hb₁ x hx)
  rw [symmOp_eq (hM₁ x hx) (hb₁ x hx), symmOpLeft_eq (hM₁ x hx) (hb₁ x hx)] at hsymm
  have hexp : M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) + b x * M' x =
      deriv (fun y ↦ M y * b y + b y * M y) x + M x * b' x + b' x * M x := by
    rw [← hsymm, two_smul, two_smul]; abel
  dsimp only [C₁] at hC₁
  rw [hexp, ha''_eq, smul_zero, add_zero] at hC₁
  exact (sub_eq_zero.mp hC₁).symm

/-- Existence of local solutions to the second-order linear ODE `φ_xx = (α • 1 + λ • M) * φ` with
arbitrary initial values `(u₀, v₀) : A × A` at `x₀ ∈ s`, via Picard–Lindelöf. -/
private lemma exists_local_matrixString_ivp [CompleteSpace A]
    {M M' : ℝ → A} {s : Set ℝ} (hs : IsOpen s) (hM : ∀ y ∈ s, HasDerivAt M (M' y) y)
    (alpha lam : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ s) (u₀ v₀ : A) :
    ∃ r > 0, Metric.ball x₀ r ⊆ s ∧ ∃ φ φ' : ℝ → A,
      φ x₀ = u₀ ∧ φ' x₀ = v₀ ∧
      (∀ y ∈ Metric.ball x₀ r, HasDerivAt φ (φ' y) y) ∧
      (∀ y ∈ Metric.ball x₀ r, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  have hcontM : ContinuousOn M (Metric.closedBall x₀ (r₀ / 2)) := by
    intro y hy
    have hyB : y ∈ Metric.ball x₀ r₀ := Metric.closedBall_subset_ball (by linarith) hy
    exact (hM y (hball hyB)).continuousAt.continuousWithinAt
  have hcontCoeff : ContinuousOn (fun y ↦ alpha • (1 : A) + lam • M y)
      (Metric.closedBall x₀ (r₀ / 2)) :=
    continuousOn_const.add (continuousOn_const.smul hcontM)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (r₀ / 2)).exists_bound_of_continuousOn hcontCoeff
  set Cnn : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  set K : ℝ≥0 := max 1 Cnn
  set L : ℝ≥0 := K * (‖(u₀, v₀)‖₊ + 1)
  set r : ℝ := min (r₀ / 4) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by positivity
  have hr_le : r ≤ r₀ / 4 := min_le_left _ _
  have hIcc_sub : Set.Icc (x₀ - r) (x₀ + r) ⊆ Metric.closedBall x₀ (r₀ / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hy.1, hy.2, hr_le, hr₀]
  let F : ℝ → A × A → A × A := fun y p ↦ (p.2, (alpha • (1 : A) + lam • M y) * p.1)
  have ht0 : x₀ ∈ Set.Icc (x₀ - r) (x₀ + r) := by constructor <;> linarith
  have hPL : IsPicardLindelof F (tmin := x₀ - r) (tmax := x₀ + r)
      ⟨x₀, ht0⟩ (u₀, v₀) 1 0 L K :=
    { lipschitzOnWith := by
        intro y hy p _ q _
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
          dist_eq_norm, dist_eq_norm]
        have hCy : ‖alpha • (1 : A) + lam • M y‖ ≤ (K : ℝ) :=
          le_trans (hC y (hIcc_sub hy)) (le_trans (le_max_left C 0) (le_max_right 1 Cnn))
        have h1 : ‖p.2 - q.2‖ ≤ (K : ℝ) * ‖p - q‖ :=
          calc ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
            _ ≤ (K : ℝ) * ‖p - q‖ := le_mul_of_one_le_left (norm_nonneg _)
              (by exact_mod_cast le_max_left (1 : ℝ≥0) Cnn)
        have h2 : ‖(alpha • (1 : A) + lam • M y) * p.1 -
            (alpha • (1 : A) + lam • M y) * q.1‖ ≤ (K : ℝ) * ‖p - q‖ := by
          rw [← mul_sub]
          calc ‖(alpha • (1 : A) + lam • M y) * (p.1 - q.1)‖
              ≤ ‖alpha • (1 : A) + lam • M y‖ * ‖p.1 - q.1‖ := norm_mul_le _ _
            _ ≤ (K : ℝ) * ‖p - q‖ :=
              mul_le_mul hCy (norm_fst_le (p - q)) (norm_nonneg _) (by positivity)
        exact max_le h1 h2
      continuousOn := by
        intro p _
        refine ContinuousOn.prodMk continuousOn_const ?_
        exact (hcontCoeff.mono hIcc_sub).mul continuousOn_const
      norm_le := by
        intro y hy p hp
        rw [Metric.mem_closedBall, dist_eq_norm, NNReal.coe_one] at hp
        have hp_norm : ‖p‖ ≤ ‖(u₀, v₀)‖ + 1 := by
          calc ‖p‖ = ‖(p - (u₀, v₀)) + (u₀, v₀)‖ := by rw [sub_add_cancel]
            _ ≤ ‖p - (u₀, v₀)‖ + ‖(u₀, v₀)‖ := norm_add_le _ _
            _ ≤ 1 + ‖(u₀, v₀)‖ := by linarith
            _ = ‖(u₀, v₀)‖ + 1 := add_comm _ _
        have hCy : ‖alpha • (1 : A) + lam • M y‖ ≤ (K : ℝ) :=
          le_trans (hC y (hIcc_sub hy)) (le_trans (le_max_left C 0) (le_max_right 1 Cnn))
        have h1 : ‖p.2‖ ≤ (L : ℝ) := by
          calc ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
            _ ≤ 1 * (‖(u₀, v₀)‖ + 1) := by linarith
            _ ≤ (K : ℝ) * (‖(u₀, v₀)‖ + 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (1 : ℝ≥0) Cnn)
                (by positivity)
        have h2 : ‖(alpha • (1 : A) + lam • M y) * p.1‖ ≤ (L : ℝ) := by
          calc ‖(alpha • (1 : A) + lam • M y) * p.1‖
              ≤ ‖alpha • (1 : A) + lam • M y‖ * ‖p.1‖ := norm_mul_le _ _
            _ ≤ (K : ℝ) * (‖(u₀, v₀)‖ + 1) :=
              mul_le_mul hCy (le_trans (norm_fst_le p) hp_norm) (norm_nonneg _) (by positivity)
        exact max_le h1 h2
      mul_max_le := by
        dsimp only
        simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_one, NNReal.coe_zero,
          sub_zero]
        have hr2 : r ≤ 1 / (2 * ((L : ℝ) + 1)) := min_le_right _ _
        calc (L : ℝ) * r ≤ (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hr2 (by positivity)
          _ ≤ 1 := by
              rw [mul_one_div, div_le_one (by positivity)]
              linarith [L.coe_nonneg] }
  obtain ⟨γ, hγ0, hγd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hsub : Metric.ball x₀ r ⊆ s := fun y hy ↦
    hball (Metric.closedBall_subset_ball (by linarith) (Metric.ball_subset_closedBall hy))
  refine ⟨r, hr, hsub,
    fun y ↦ (γ y).1, fun y ↦ (γ y).2, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, ?_, ?_⟩
  · intro y hy
    have hIoo : Set.Ioo (x₀ - r) (x₀ + r) ∈ 𝓝 y := by
      apply Ioo_mem_nhds <;> linarith [abs_lt.mp (Metric.mem_ball.mp hy)]
    have hyIcc : y ∈ Set.Icc (x₀ - r) (x₀ + r) := by
      have := abs_lt.mp (Metric.mem_ball.mp hy)
      constructor <;> linarith
    have hd := (hγd y hyIcc).hasDerivAt (Filter.mem_of_superset hIoo Ioo_subset_Icc_self)
    exact (((ContinuousLinearMap.fst ℝ A A).hasFDerivAt.comp y hd).hasDerivAt).congr_deriv
      (by simp [F])
  · intro y hy
    have hIoo : Set.Ioo (x₀ - r) (x₀ + r) ∈ 𝓝 y := by
      apply Ioo_mem_nhds <;> linarith [abs_lt.mp (Metric.mem_ball.mp hy)]
    have hyIcc : y ∈ Set.Icc (x₀ - r) (x₀ + r) := by
      have := abs_lt.mp (Metric.mem_ball.mp hy)
      constructor <;> linarith
    have hd := (hγd y hyIcc).hasDerivAt (Filter.mem_of_superset hIoo Ioo_subset_Icc_self)
    exact (((ContinuousLinearMap.snd ℝ A A).hasFDerivAt.comp y hd).hasDerivAt).congr_deriv
      (by simp [F])

/-- Unconditional necessity of the symmetric compatibility equations:
if every local solution `φ` of `φ_xx = (α • 1 + λ • M) * φ` on open subsets of `s` satisfies
`(deformFlow a b φ)_xx = (α • 1 + λ • M) * (deformFlow a b φ) + λ • (M_t * φ)`, then
`a_x + λ [b, M] = 0` and
`λ M_t = -b_xxx / 2 + 2 α b_x + (λ / 2) ((M b + b M)_x + M b_x + b_x M + [a, M])` on `s`. -/
theorem alpha_zeroCurvature_of_local_solutions [CompleteSpace A]
    {M M' b b' b'' b''' a a' a'' : ℝ → A} {M_t : ℝ → A} {alpha lam : ℝ}
    {s : Set ℝ} (hs : IsOpen s)
    (hM₁ : ∀ y ∈ s, HasDerivAt M (M' y) y)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : ∀ y ∈ s, HasDerivAt b'' (b''' y) y)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : ∀ y ∈ s, HasDerivAt a' (a'' y) y)
    (hlax : ∀ (U : Set ℝ), IsOpen U → U ⊆ s → ∀ φ φ' : ℝ → A,
      (∀ y ∈ U, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ U, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y) →
      ∀ y ∈ U, deriv (deriv (deformFlow a b φ)) y =
        (alpha • 1 + lam • M y) * deformFlow a b φ y + lam • (M_t y * φ y)) :
    ∀ x ∈ s,
      a' x + lam • (b x * M x - M x * b x) = 0 ∧
      lam • M_t x = -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * b' x + b' x * M x + (a x * M x - M x * a x)) := by
  have hcompat₂ : ∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0 := by
    intro y hy
    obtain ⟨r, hr, hball, φ, φ', hφ0, hφ'0, hd1, hd2⟩ :=
      exists_local_matrixString_ivp hs hM₁ alpha lam hy (0 : A) (1 : A)
    have hyB : y ∈ Metric.ball y r := Metric.mem_ball_self hr
    have hBs : Metric.ball y r ∈ 𝓝 y := Metric.ball_mem_nhds y hr
    obtain ⟨_, ψ'', hψ', hid⟩ :=
      alpha_zeroCurvature_identity (M_t := M_t y) hBs (hM₁ y hy)
        (fun z hz ↦ hb₁ z (hball hz)) (fun z hz ↦ hb₂ z (hball hz)) (hb₃ y hy)
        (fun z hz ↦ ha₁ z (hball hz)) (ha₂ y hy) hd1 hd2
    obtain ⟨hdef, hdd⟩ :=
      second_deriv_deformFlow_eq hBs (hM₁ y hy)
        (fun z hz ↦ hb₁ z (hball hz)) (fun z hz ↦ hb₂ z (hball hz)) (hb₃ y hy)
        (fun z hz ↦ ha₁ z (hball hz)) (ha₂ y hy) hd1 hd2
    have heq : ψ'' - (alpha • 1 + lam • M y) * deformFlow a b φ y = 0 := by
      simpa [hφ0] using sub_eq_zero.mpr ((hdd ψ'' hψ').symm.trans
        (hlax (Metric.ball y r) Metric.isOpen_ball hball φ φ' hd1 hd2 y hyB))
    rw [← hdef, hφ0, hφ'0] at hid
    simpa [heq] using hid.symm
  intro x hx
  refine ⟨hcompat₂ x hx, ?_⟩
  obtain ⟨r, hr, hball, φ, φ', hφ0, hφ'0, hd1, hd2⟩ :=
    exists_local_matrixString_ivp hs hM₁ alpha lam hx (1 : A) (0 : A)
  have hxB : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hBs : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  obtain ⟨_, ψ'', hψ', hid⟩ :=
    alpha_zeroCurvature_identity (M_t := M_t x) hBs (hM₁ x hx)
      (fun z hz ↦ hb₁ z (hball hz)) (fun z hz ↦ hb₂ z (hball hz)) (hb₃ x hx)
      (fun z hz ↦ ha₁ z (hball hz)) (ha₂ x hx) hd1 hd2
  obtain ⟨hdef, hdd⟩ :=
    second_deriv_deformFlow_eq hBs (hM₁ x hx)
      (fun z hz ↦ hb₁ z (hball hz)) (fun z hz ↦ hb₂ z (hball hz)) (hb₃ x hx)
      (fun z hz ↦ ha₁ z (hball hz)) (ha₂ x hx) hd1 hd2
  have heq : ψ'' - (alpha • 1 + lam • M x) * deformFlow a b φ x - lam • M_t x = 0 := by
    simpa [hφ0, ← sub_sub] using sub_eq_zero.mpr ((hdd ψ'' hψ').symm.trans
      (hlax (Metric.ball x r) Metric.isOpen_ball hball φ φ' hd1 hd2 x hxB))
  rw [← hdef, hφ0, hφ'0] at hid
  have hC₁ : -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
      (lam / 2) • (M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) +
        b x * M' x + (a x * M x - M x * a x)) -
      lam • M_t x +
      (1 / 2 : ℝ) • (a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x)) = 0 := by
    simpa [heq] using hid.symm
  have hxs : s ∈ 𝓝 x := hs.mem_nhds hx
  have hzero : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y)) 0 x :=
    (hasDerivAt_const x (0 : A)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hxs (fun y hy ↦ hcompat₂ y hy))
  have hderiv2 : HasDerivAt (fun y ↦ a' y + lam • (b y * M y - M y * b y))
      (a'' x + lam • (b' x * M x + b x * M' x - (M' x * b x + M x * b' x))) x :=
    (ha₂ x hx).add ((((hb₁ x hx).mul (hM₁ x hx)).sub ((hM₁ x hx).mul (hb₁ x hx))).const_smul lam)
  have ha''_eq : a'' x + lam • (b' x * M x + b x * M' x - M' x * b x - M x * b' x) = 0 := by
    have h := hderiv2.unique hzero
    simpa only [sub_add_eq_sub_sub] using h
  have hsymm := symmOp_right_add_left (hM₁ x hx) (hb₁ x hx)
  rw [symmOp_eq (hM₁ x hx) (hb₁ x hx), symmOpLeft_eq (hM₁ x hx) (hb₁ x hx)] at hsymm
  have hexp : M' x * b x + (2 : ℝ) • (M x * b' x) + (2 : ℝ) • (b' x * M x) + b x * M' x =
      deriv (fun y ↦ M y * b y + b y * M y) x + M x * b' x + b' x * M x := by
    rw [← hsymm, two_smul, two_smul]; abel
  rw [ha''_eq, smul_zero, add_zero, hexp] at hC₁
  exact (sub_eq_zero.mp hC₁).symm

/-- Unconditional necessity of the symmetric compatibility equations for `α = 0`. -/
theorem zeroCurvature_of_local_solutions [CompleteSpace A]
    {M M' b b' b'' b''' a a' a'' : ℝ → A} {M_t : ℝ → A} {lam : ℝ}
    {s : Set ℝ} (hs : IsOpen s)
    (hM₁ : ∀ y ∈ s, HasDerivAt M (M' y) y)
    (hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y) (hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y)
    (hb₃ : ∀ y ∈ s, HasDerivAt b'' (b''' y) y)
    (ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y) (ha₂ : ∀ y ∈ s, HasDerivAt a' (a'' y) y)
    (hlax : ∀ (U : Set ℝ), IsOpen U → U ⊆ s → ∀ φ φ' : ℝ → A,
      (∀ y ∈ U, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ U, HasDerivAt φ' ((lam • M y) * φ y) y) →
      ∀ y ∈ U, deriv (deriv (deformFlow a b φ)) y =
        (lam • M y) * deformFlow a b φ y + lam • (M_t y * φ y)) :
    ∀ x ∈ s,
      a' x + lam • (b x * M x - M x * b x) = 0 ∧
      lam • M_t x = -(1 / 2 : ℝ) • b''' x +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * b' x + b' x * M x + (a x * M x - M x * a x)) := by
  have hlax' : ∀ (U : Set ℝ), IsOpen U → U ⊆ s → ∀ φ φ' : ℝ → A,
      (∀ y ∈ U, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ U, HasDerivAt φ' (((0 : ℝ) • 1 + lam • M y) * φ y) y) →
      ∀ y ∈ U, deriv (deriv (deformFlow a b φ)) y =
        ((0 : ℝ) • 1 + lam • M y) * deformFlow a b φ y + lam • (M_t y * φ y) := by
    simpa using hlax
  have hres := alpha_zeroCurvature_of_local_solutions hs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hlax'
  intro x hx
  simpa using hres x hx

/-- Schwarz mixed-partial commutativity for a `C^2` map `f : ℝ × ℝ → E` into a normed space. -/
theorem mixed_partials_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x t : ℝ) (hf : ContDiffAt ℝ 2 f (x, t)) :
    deriv (fun y ↦ deriv (fun s ↦ f (y, s)) t) x =
      deriv (fun s ↦ deriv (fun y ↦ f (y, s)) x) t := by
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ f p := by
    filter_upwards [hf.eventually (by norm_num)] with p hp
    exact hp.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun y ↦ deriv (fun s ↦ f (y, s)) t)
      (((fderiv ℝ (fderiv ℝ f) (x, t)) (1, 0)) (0, 1)) x := by
    have hcomp := hdf.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x) :
        HasFDerivAt (fun y : ℝ ↦ (y, t)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) x)
    have happ := (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp x hcomp
    refine happ.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [((continuousAt_id.prodMk continuousAt_const).eventually hev)] with y hy
    have hy' : HasDerivAt (fun s ↦ f (y, s)) (fderiv ℝ f (y, t) (0, 1)) t :=
      (hy.hasFDerivAt.comp t ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t) :
        HasFDerivAt (fun s : ℝ ↦ (y, s))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t)).hasDerivAt
    exact hy'.deriv
  have h2 : HasDerivAt (fun s ↦ deriv (fun y ↦ f (y, s)) x)
      (((fderiv ℝ (fderiv ℝ f) (x, t)) (0, 1)) (1, 0)) t := by
    have hcomp := hdf.hasFDerivAt.comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t) :
        HasFDerivAt (fun s : ℝ ↦ (x, s))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t)
    have happ := (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp t hcomp
    refine happ.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hev)] with s hs
    have hs' : HasDerivAt (fun y ↦ f (y, s)) (fderiv ℝ f (x, s) (1, 0)) x :=
      (hs.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x) :
        HasFDerivAt (fun y : ℝ ↦ (y, s)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) x)).hasDerivAt
    exact hs'.deriv
  rw [h1.deriv, h2.deriv, hsym]

/-- PDE zero-curvature compatibility: if `Φ(x, t)` is `C^3` in `(x, t)` on `s × ℝ` and solves both
`∂_x^2 Φ(x, t) = (α • 1 + λ • M(x, t)) * Φ(x, t)` and
`∂_t Φ(x, t) = deformFlow (a · t) (b · t) (Φ · t) x`, then
`∂_x^2 (deformFlow (a · t) (b · t) (Φ · t)) x =`
`(α • 1 + λ • M(x, t)) * ∂_t Φ(x, t) + λ • (∂_t M(x, t) * Φ(x, t))`. -/
theorem alpha_zeroCurvature_of_pde {Φ : ℝ × ℝ → A} {M a b : ℝ → ℝ → A}
    {alpha lam x t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x)
    (hΦ : ContDiff ℝ 3 Φ)
    (hM_t : HasDerivAt (fun τ ↦ M x τ) (deriv (fun τ ↦ M x τ) t) t)
    (hx_eq : ∀ y ∈ s, ∀ τ : ℝ,
      deriv (fun z ↦ deriv (fun w ↦ Φ (w, τ)) z) y = (alpha • 1 + lam • M y τ) * Φ (y, τ))
    (ht_eq : ∀ y ∈ s, ∀ τ : ℝ,
      deriv (fun σ ↦ Φ (y, σ)) τ =
        deformFlow (fun z ↦ a z τ) (fun z ↦ b z τ) (fun z ↦ Φ (z, τ)) y) :
    deriv (fun y ↦ deriv (deformFlow (fun z ↦ a z t) (fun z ↦ b z t) (fun z ↦ Φ (z, t))) y) x =
      (alpha • 1 + lam • M x t) *
          deformFlow (fun z ↦ a z t) (fun z ↦ b z t) (fun z ↦ Φ (z, t)) x +
        lam • (deriv (fun τ ↦ M x τ) t * Φ (x, t)) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hnhds : ∀ᶠ y in 𝓝 x, s ∈ 𝓝 y := eventually_eventually_nhds.mpr hs
  have hdeform_x : (fun y ↦ deformFlow (fun z ↦ a z t) (fun z ↦ b z t) (fun z ↦ Φ (z, t)) y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun σ ↦ Φ (y, σ)) t := by
    filter_upwards [hs] with y hy
    exact (ht_eq y hy t).symm
  have hd1_x : (fun y ↦ deriv (deformFlow (fun z ↦ a z t) (fun z ↦ b z t)
      (fun z ↦ Φ (z, t))) y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ deriv (fun σ ↦ Φ (z, σ)) t) y := by
    filter_upwards [hnhds] with y hy
    have heq : (fun z ↦ deformFlow (fun w ↦ a w t) (fun w ↦ b w t) (fun w ↦ Φ (w, t)) z) =ᶠ[𝓝 y]
        fun z ↦ deriv (fun σ ↦ Φ (z, σ)) t :=
      Filter.eventuallyEq_of_mem hy (fun z hz ↦ (ht_eq z hz t).symm)
    exact heq.deriv_eq
  rw [hd1_x.deriv_eq]
  have hmixed1 : (fun y ↦ deriv (fun z ↦ deriv (fun σ ↦ Φ (z, σ)) t) y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun σ ↦ deriv (fun z ↦ Φ (z, σ)) y) t := by
    filter_upwards with y
    exact mixed_partials_eq Φ y t (hΦ.contDiffAt.of_le (by norm_num))
  rw [hmixed1.deriv_eq]
  let Φ_x : ℝ × ℝ → A := fun p ↦ fderiv ℝ Φ p (1, 0)
  have hΦ_x_cd : ContDiff ℝ 2 Φ_x := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ A ((1, 0) : ℝ × ℝ)).contDiff.comp h1
  have hΦ_x_eq : ∀ p : ℝ × ℝ, Φ_x p = deriv (fun z ↦ Φ (z, p.2)) p.1 := by
    intro p
    have hd : DifferentiableAt ℝ Φ p := hΦ.differentiable (by norm_num) p
    have hcomp := (hd.hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1) :
        HasFDerivAt (fun z : ℝ ↦ (z, p.2)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1)).hasDerivAt
    exact hcomp.deriv.symm
  have hmixed2 : deriv (fun y ↦ deriv (fun σ ↦ deriv (fun z ↦ Φ (z, σ)) y) t) x =
      deriv (fun σ ↦ deriv (fun y ↦ deriv (fun z ↦ Φ (z, σ)) y) x) t := by
    have he1 : (fun y ↦ deriv (fun σ ↦ deriv (fun z ↦ Φ (z, σ)) y) t) =
        fun y ↦ deriv (fun σ ↦ Φ_x (y, σ)) t := by
      ext y; congr 1; ext σ; exact (hΦ_x_eq (y, σ)).symm
    have he2 : (fun σ ↦ deriv (fun y ↦ deriv (fun z ↦ Φ (z, σ)) y) x) =
        fun σ ↦ deriv (fun y ↦ Φ_x (y, σ)) x := by
      ext σ; congr 1; ext y; exact (hΦ_x_eq (y, σ)).symm
    rw [he1, he2]
    exact mixed_partials_eq Φ_x x t hΦ_x_cd.contDiffAt
  rw [hmixed2]
  have hrhs_eq : (fun σ ↦ deriv (fun y ↦ deriv (fun z ↦ Φ (z, σ)) y) x) =
      fun σ ↦ (alpha • 1 + lam • M x σ) * Φ (x, σ) := by
    ext σ
    exact hx_eq x hx σ
  rw [hrhs_eq]
  have hΦ_t : HasDerivAt (fun σ ↦ Φ (x, σ))
      (deformFlow (fun z ↦ a z t) (fun z ↦ b z t) (fun z ↦ Φ (z, t)) x) t := by
    have hd : DifferentiableAt ℝ Φ (x, t) := hΦ.differentiable (by norm_num) (x, t)
    have hcomp : HasDerivAt (fun σ ↦ Φ (x, σ))
        ((fderiv ℝ Φ (x, t) ∘SL ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)) 1) t :=
      (hd.hasFDerivAt.comp t
        ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t) :
          HasFDerivAt (fun σ : ℝ ↦ (x, σ))
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t)).hasDerivAt
    rwa [← hcomp.deriv, ht_eq x hx t] at hcomp
  have hprod : HasDerivAt (fun σ ↦ (alpha • (1 : A) + lam • M x σ) * Φ (x, σ))
      ((lam • deriv (fun τ ↦ M x τ) t) * Φ (x, t) +
        (alpha • 1 + lam • M x t) *
          deformFlow (fun z ↦ a z t) (fun z ↦ b z t) (fun z ↦ Φ (z, t)) x) t := by
    have hc : HasDerivAt (fun σ ↦ alpha • (1 : A) + lam • M x σ)
        (lam • deriv (fun τ ↦ M x τ) t) t := by
      simpa using (hM_t.const_smul lam).const_add (alpha • (1 : A))
    exact hc.mul hΦ_t
  rw [hprod.deriv]
  simp only [Algebra.smul_def]
  noncomm_ring

end Compatibility

end Papers.arxiv_2509_14639
