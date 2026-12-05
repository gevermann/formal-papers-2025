module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Gregorio Rodríguez-Nieto, Olga Patricia Salazar-Díaz, Andrés Sarrazola-Alzate, and Raúl
Velásquez, "On Derivations of Tensor Products of Perm Algebras and Associative Algebras",
arXiv:2510.23613 (2025-10-08), https://arxiv.org/abs/2510.23613. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2510_23613.Derivations
public import Papers.arxiv_2510_23613.Diderivations

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Formal Counterexamples to Statement and Proof-Step Discrepancies (`arXiv:2510.23613`)

Explicit characteristic-zero counterexamples over `ℚ` (satisfying every standing hypothesis of
`On_Derivations_of_Tensor_Products.tex`) documenting the
mathematical discrepancies in Sections 2 and 3.

## Main declarations

- `ratDerivMonomialCoordProj`,
  `erratum_lemma22_monomial_coord_not_derivation`: the `(0, 0)`-monomial
  coordinate projection of `(id ⊗ d/dX) ⊗ id` on `BipolyDialg ℚ ℚ` fails to be a derivation of
  `BipolyPerm ℚ`.
- `matDerivBasisCoordProj`,
  `erratum_lemma23_basis_coord_not_derivation`,
  `matDiderivBasisCoordProj`,
  `erratum_lemma32_basis_coord_not_derivation`: over
  `A = Matrix (Fin 2) (Fin 2) ℚ` with `Matrix.stdBasis ℚ (Fin 2) (Fin 2)` and inner derivation
  `ad E₀₁`, the `((0, 0), (0, 0))`-coordinate projections of `L_{1 ⊗ 1} ⊗ ad E₀₁` and
  `R_{1 ⊗ 1} ⊗ ad E₀₁` fail to be derivations of `A`.
- `polyShiftDeriv`,
  `erratum_thm24_perm_infDim_counterexample`: on `A = ℚ[X]`, for every
  `ℚ`-basis `u` of `ℚ[X]`, `polyShiftDeriv` admits no decomposition with operator-level finite
  support on the perm-side derivation family `d'`.
- `mvPolyDeriv`,
  `erratum_thm24_alg_infDim_counterexample`: on `A = MvPolynomial ℕ ℚ`, for
  every `ℚ`-basis `u` of `MvPolynomial ℕ ℚ`, `mvPolyDeriv` admits no decomposition with
  operator-level finite support on the algebra-side derivation family `D`.
- `ratEvalDideriv`, `ratEvalMonomialCoordProj`,
  `erratum_lemma31_monomial_coord_not_leftDerivation`: the `(0, 0)`-monomial
  coordinate projection of `ratEvalDideriv` on `BipolyDialg ℚ ℚ` fails to be a left derivation of
  `BipolyPerm ℚ`.
- `erratum_thm33_rightDeriv_false`: on `A = ℚ` (1-dimensional) and for every
  `ℚ`-basis `u` of `ℚ`, `ratEvalDideriv` admits no decomposition with perm-side maps in
  `rightDerivationSubmodule ℚ (BipolyPerm ℚ)`.
- `erratum_thm33_infDim_counterexample`: on `A = MvPolynomial ℕ ℚ` and for
  every `ℚ`-basis `u` of `MvPolynomial ℕ ℚ`, the diderivation from
  `dider_infDim_not_uniformFinite` admits no `(ℕ × ℕ) × I`-indexed decomposition with
  operator-level finite support on `δ'`.

## Source correspondence

- `On_Derivations_of_Tensor_Products.tex`:
  - Section 2, Lemma 2.2 (`\label{Der_Perm}`, lines 319–347; proof line 332):
    `erratum_lemma22_monomial_coord_not_derivation`.
  - Section 2, Lemma 2.3 (`\label{Der_Alg}`, lines 351–386; proof line 362):
    `erratum_lemma23_basis_coord_not_derivation`.
  - Section 2, Theorem 2.4 (lines 399–419): `erratum_thm24_perm_infDim_counterexample`,
    `erratum_thm24_alg_infDim_counterexample`.
  - Section 3, Lemma 3.1 (lines 430–446; proof line 439):
    `erratum_lemma31_monomial_coord_not_leftDerivation`.
  - Section 3, Lemma 3.2 (lines 466–480; proof line 471):
    `erratum_lemma32_basis_coord_not_derivation`.
  - Section 3, Theorem 3.3 (lines 484–501): `erratum_thm33_rightDeriv_false`,
    `erratum_thm33_infDim_counterexample`.

## Formalization Notes

- Lemma 2.2 proof (line 332) and Lemma 3.1 proof (line 439) define monomial rank-one coordinate
  projections `d_{(i, k)}(P) = λ_{(i, k)}(P) x^i` and `dcap_{(i, k)}(P) = λ_{(i, k)}(P) x^i`,
  which need not be derivations or left derivations of `BipolyPerm k`; the statements hold by
  placing the full `u_k`-coordinate map at `((0, 0), k)` and `0` elsewhere (`der_perm_lemma`,
  `dider_perm_lemma`).
- Lemma 2.3 proof (line 362) and Lemma 3.2 proof (line 471) define rank-one basis projections onto
  individual basis vectors `u_k` of `A`, which need not be derivations of `A`; the full
  `x^{(0, j)}`- or `x^i`-coordinate map is a derivation of `A` and can be assigned to one basis
  index (`der_alg_lemma`, `dider_alg_lemma`).
- Theorem 2.4 (line 404) and Theorem 3.3 (line 489) assert uniform operator-level finite support
  without assuming finite dimensionality of `A`, which fails on `ℚ[X]` and `MvPolynomial ℕ ℚ`;
  pointwise finite support holds in general (`der_decomp_repaired`, `dider_decomp_repaired`), and
  uniform operator-level finite support holds under `FiniteDimensional k A`
  (`der_decomp_finiteDimensional`, `dider_decomp_finiteDimensional_end`).
- Theorem 3.3 (line 489) states `dcap_{(i, k)} ∈ RDer(P)` (`rightDerivationSubmodule`), whereas the
  mixed Leibniz rule places `dcap_{(i, k)}` in `LDer(P)` (`leftDerivationSubmodule`), and no
  `rightDerivationSubmodule` decomposition exists even for `A = ℚ`.
-/

public section

namespace Papers.arxiv_2510_23613

open PermAlgebra
open Dialgebra (TensorDialgebra)
open scoped Polynomial TensorProduct

noncomputable section

/-! ### 1. Proof-Step Coordinate Projection Counterexamples (Lemmas 2.2, 2.3, 3.1, 3.2) -/

section ProofStepCounterexamples

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The `(0, 0)`-monomial coordinate projection `BipolyPerm ℚ →ₗ[ℚ] BipolyPerm ℚ` extracted from
`mapLeftIdDeriv` of `PermPolynomial.ratTensorDeriv` on `BipolyDialg ℚ ℚ` with respect to
`Module.Basis.singleton Unit ℚ`. -/
def ratDerivMonomialCoordProj : Module.End ℚ (BipolyPerm ℚ) :=
  LinearMap.toSpanSingleton ℚ (BipolyPerm ℚ) (bipolyOne ℚ) ∘ₗ
    (bipolyBasis ℚ).coord (0, 0) ∘ₗ
      TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) () ∘ₗ
        (mapLeftIdDeriv (A := ℚ)
          ⟨PermPolynomial.ratTensorDeriv,
            PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra⟩ :
            Module.End ℚ (BipolyDialg ℚ ℚ)) ∘ₗ
          (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
            (TensorProduct.mk ℚ (BipolyPerm ℚ) ℚ).flip (1 : ℚ))

/-- Definitional formula for `ratDerivMonomialCoordProj`. -/
theorem ratDerivMonomialCoordProj_def :
    ratDerivMonomialCoordProj =
      LinearMap.toSpanSingleton ℚ (BipolyPerm ℚ) (bipolyOne ℚ) ∘ₗ
        (bipolyBasis ℚ).coord (0, 0) ∘ₗ
          TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) () ∘ₗ
            (mapLeftIdDeriv (A := ℚ)
              ⟨PermPolynomial.ratTensorDeriv,
                PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra⟩ :
                Module.End ℚ (BipolyDialg ℚ ℚ)) ∘ₗ
              (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
                (TensorProduct.mk ℚ (BipolyPerm ℚ) ℚ).flip (1 : ℚ)) :=
  (rfl)

/-- Evaluation of `ratDerivMonomialCoordProj` matching the monomial coordinate formula. -/
@[simp, grind =]
theorem ratDerivMonomialCoordProj_apply (p : BipolyPerm ℚ) :
    ratDerivMonomialCoordProj p =
      ((bipolyBasis ℚ).repr
        (TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) ()
          ((mapLeftIdDeriv (A := ℚ)
            ⟨PermPolynomial.ratTensorDeriv,
              PermPolynomial.ratTensorDeriv_mem_derivationLieAlgebra⟩ :
              Module.End ℚ (BipolyDialg ℚ ℚ))
            (TensorDialgebra.tmul p (1 : ℚ)))) (0, 0)) • bipolyOne ℚ :=
  (rfl)

/-- Counterexample showing that the `(0, 0)`-monomial coordinate projection
`ratDerivMonomialCoordProj` of `mapLeftIdDeriv` on `PermPolynomial.ratTensorDeriv` over
`BipolyDialg ℚ ℚ` is not a derivation of `BipolyPerm ℚ`. -/
theorem erratum_lemma22_monomial_coord_not_derivation :
    ratDerivMonomialCoordProj ∉ TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ) := by
  intro hmem
  let x : BipolyPerm ℚ := PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hmem x x
  have hxx : x * x = PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ 2) := by
    simp only [x, Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul, sq]
  have hL : ratDerivMonomialCoordProj (x * x) = 0 := by
    have hder : Polynomial.derivative ((Polynomial.X : ℚ[X]) ^ 2) = 2 * Polynomial.X := by
      simp [sq, Polynomial.derivative_mul, two_mul]
    rw [hxx, ratDerivMonomialCoordProj_apply, mapLeftIdDeriv_tmul,
      PermPolynomial.ratTensorDeriv_tmul, hder, TensorDialgebra.coordRight_tmul,
      Module.Basis.singleton_repr, one_smul, bipolyBasis_repr_tmul,
      Polynomial.coeff_mul_X_zero, zero_mul, zero_smul]
  have hx : ratDerivMonomialCoordProj x = bipolyOne ℚ := by
    rw [ratDerivMonomialCoordProj_apply, mapLeftIdDeriv_tmul]
    simp only [x, PermPolynomial.ratTensorDeriv_tmul, Polynomial.derivative_X,
      TensorDialgebra.coordRight_tmul, Module.Basis.singleton_repr, one_smul,
      bipolyBasis_repr_tmul, AddMonoidAlgebra.coeff_one_zero, LinearEquiv.symm_apply_apply, mul_one]
  have hxone : x * bipolyOne ℚ = x := by
    simp only [x, bipolyOne_def, Algebra.TensorProduct.tmul_mul_tmul,
      PermPolynomial.ofPoly_one_mul, mul_one]
  rw [hL, hx, bipolyOne_mul, hxone] at hleib
  have hcoord := congrArg (fun z ↦ (bipolyBasis ℚ).repr z (0, 1)) hleib
  simp only [map_zero, Finsupp.zero_apply, map_add, Finsupp.add_apply, x, bipolyBasis_repr_tmul,
    LinearEquiv.symm_apply_apply, Polynomial.coeff_X_one, AddMonoidAlgebra.coeff_one_zero,
    mul_one] at hcoord
  norm_num at hcoord

/-- The `((0, 0), (0, 0))`-coordinate projection on `Matrix (Fin 2) (Fin 2) ℚ` extracted from
`TensorDialgebra.mapMulLeftDeriv (bipolyOne ℚ) (TauCeti.innerDerivation ℚ (Matrix.single 0 1 1))`
along `bipolyBasis ℚ` and `Matrix.stdBasis ℚ (Fin 2) (Fin 2)`. -/
def matDerivBasisCoordProj : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  let D := TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
  let d := TensorDialgebra.mapMulLeftDeriv (bipolyOne ℚ) D
  LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) (u (0, 0)) ∘ₗ
    u.coord (0, 0) ∘ₗ
      TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, 0) ∘ₗ
        (d : Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∘ₗ
          (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
            TensorProduct.mk ℚ (BipolyPerm ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (bipolyOne ℚ))

/-- Definitional formula for `matDerivBasisCoordProj`. -/
theorem matDerivBasisCoordProj_def :
    matDerivBasisCoordProj =
      let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
      let D := TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
      let d := TensorDialgebra.mapMulLeftDeriv (bipolyOne ℚ) D
      LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) (u (0, 0)) ∘ₗ
        u.coord (0, 0) ∘ₗ
          TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, 0) ∘ₗ
            (d : Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∘ₗ
              (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
                TensorProduct.mk ℚ (BipolyPerm ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (bipolyOne ℚ)) :=
  (rfl)

/-- Evaluation of `matDerivBasisCoordProj` matching the `((0, 0), (0, 0))`-coordinate projection
formula. -/
@[simp, grind =]
theorem matDerivBasisCoordProj_apply (a : Matrix (Fin 2) (Fin 2) ℚ) :
    matDerivBasisCoordProj a =
      ((Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr
        (TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, 0)
          ((TensorDialgebra.mapMulLeftDeriv (bipolyOne ℚ)
            (TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) :
              Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
            (TensorDialgebra.tmul (bipolyOne ℚ) a))) (0, 0)) •
        Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 0) :=
  (rfl)

/-- The `((0, 0), (0, 0))`-coordinate projection on `Matrix (Fin 2) (Fin 2) ℚ` extracted from
`TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ) (TauCeti.innerDerivation ℚ E₀₁)`
along `diderBipolyBasis ℚ` and `Matrix.stdBasis ℚ (Fin 2) (Fin 2)`. -/
def matDiderivBasisCoordProj : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  let D := TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
  let δ := TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ) D
  LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) (u (0, 0)) ∘ₗ
    u.coord (0, 0) ∘ₗ
      TensorDialgebra.coordLeft (diderBipolyBasis ℚ) (0, 0) ∘ₗ
        (δ : Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∘ₗ
          (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
            TensorProduct.mk ℚ (BipolyPerm ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (diderBipolyOne ℚ))

/-- Definitional formula for `matDiderivBasisCoordProj`. -/
theorem matDiderivBasisCoordProj_def :
    matDiderivBasisCoordProj =
      let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
      let D := TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
      let δ := TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ) D
      LinearMap.toSpanSingleton ℚ (Matrix (Fin 2) (Fin 2) ℚ) (u (0, 0)) ∘ₗ
        u.coord (0, 0) ∘ₗ
          TensorDialgebra.coordLeft (diderBipolyBasis ℚ) (0, 0) ∘ₗ
            (δ : Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∘ₗ
              (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
                TensorProduct.mk ℚ (BipolyPerm ℚ) (Matrix (Fin 2) (Fin 2) ℚ) (diderBipolyOne ℚ)) :=
  (rfl)

/-- Evaluation of `matDiderivBasisCoordProj` matching the `((0, 0), (0, 0))`-coordinate projection
formula. -/
@[simp, grind =]
theorem matDiderivBasisCoordProj_apply (a : Matrix (Fin 2) (Fin 2) ℚ) :
    matDiderivBasisCoordProj a =
      ((Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr
        (TensorDialgebra.coordLeft (diderBipolyBasis ℚ) (0, 0)
          ((TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ)
            (TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) :
              Module.End ℚ (BipolyDialg ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
            (TensorDialgebra.tmul (diderBipolyOne ℚ) a))) (0, 0)) •
        Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 0) :=
  (rfl)

private lemma innerDeriv_proj_not_mem_derivationLieAlgebra
    (f : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (hf : ∀ a : Matrix (Fin 2) (Fin 2) ℚ,
      f a = ((Matrix.stdBasis ℚ (Fin 2) (Fin 2)).repr
        ((TauCeti.innerDerivation ℚ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) :
          Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) a) (0, 0)) •
        Matrix.stdBasis ℚ (Fin 2) (Fin 2) (0, 0)) :
    f ∉ TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hmem
  let u := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  let E00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let E11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hmem E10 E01
  have hxy : E10 * E01 = E11 := by
    simp only [E10, E01, E11, Matrix.single_mul_single_same, mul_one]
  have hDxy :
      (TauCeti.innerDerivation ℚ E01 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E11 =
        u (0, 1) := by
    rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
      Matrix.stdBasis_eq_single]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E01, E11]
  have hfxy : f (E10 * E01) = 0 := by
    rw [hxy, hf, hDxy, u.repr_self, Finsupp.single_eq_of_ne (by decide), zero_smul]
  have hDx :
      (TauCeti.innerDerivation ℚ E01 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E10 =
        u (0, 0) - u (1, 1) := by
    rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
      Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
    simp only [E01, E10, Matrix.single_mul_single_same, mul_one]
  have hfx : f E10 = E00 := by
    rw [hf, hDx, map_sub, u.repr_self, u.repr_self, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), sub_zero, one_smul, Matrix.stdBasis_eq_single]
  have hDy :
      (TauCeti.innerDerivation ℚ E01 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ)) E01 = 0 := by
    rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, sub_self]
  have hfy : f E01 = 0 := by
    rw [hf, hDy, map_zero, Finsupp.zero_apply, zero_smul]
  rw [hfxy, hfx, hfy, mul_zero, add_zero] at hleib
  have hE00_E01 : E00 * E01 = E01 := by
    simp only [E00, E01, Matrix.single_mul_single_same, mul_one]
  rw [hE00_E01] at hleib
  have h01 := congrFun (congrFun hleib 0) 1
  simp only [E01, Matrix.zero_apply, Matrix.single_apply, and_self, ↓reduceIte] at h01
  exact zero_ne_one h01

/-- Counterexample showing that the `((0, 0), (0, 0))`-coordinate projection
`matDerivBasisCoordProj` of `TensorDialgebra.mapMulLeftDeriv (bipolyOne ℚ) (innerDerivation ℚ E₀₁)`
is not a derivation of `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem erratum_lemma23_basis_coord_not_derivation :
    matDerivBasisCoordProj ∉ TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine innerDeriv_proj_not_mem_derivationLieAlgebra matDerivBasisCoordProj fun a ↦ ?_
  rw [matDerivBasisCoordProj_apply, TensorDialgebra.mapMulLeftDeriv_tmul, bipolyOne_mul,
    TensorDialgebra.coordLeft_tmul, ← bipolyBasis_zero_zero ℚ, (bipolyBasis ℚ).repr_self,
    Finsupp.single_eq_same, one_smul]

/-- Counterexample showing that the `((0, 0), (0, 0))`-coordinate projection
`matDiderivBasisCoordProj` of
`TensorDialgebra.mapMulRightDideriv (diderBipolyOne ℚ) (innerDerivation ℚ E₀₁)` is not a derivation
of `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem erratum_lemma32_basis_coord_not_derivation :
    matDiderivBasisCoordProj ∉ TauCeti.derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  refine innerDeriv_proj_not_mem_derivationLieAlgebra matDiderivBasisCoordProj fun a ↦ ?_
  rw [matDiderivBasisCoordProj_apply, TensorDialgebra.mapMulRightDideriv_tmul,
    isLeftUnit_diderBipolyOne, TensorDialgebra.coordLeft_tmul, diderBipolyOne_def,
    diderBipolyBasis_repr_tmul, LinearEquiv.symm_apply_apply, AddMonoidAlgebra.coeff_one_zero,
    mul_one, one_smul]

private lemma ratEvalLeftDeriv_mul_comm_local (p q : BipolyPerm ℚ) :
    PermPolynomial.ratTensorEvalLeftDeriv (p * q) =
      PermPolynomial.ratTensorEvalLeftDeriv (q * p) := by
  induction p using TensorProduct.inductionOn with
  | tmul P f =>
    induction q using TensorProduct.inductionOn with
    | tmul Q g =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul,
        PermPolynomial.ratTensorEvalLeftDeriv_tmul,
        PermPolynomial.toPoly_mul, Polynomial.eval_smul, smul_eq_mul,
        mul_comm ((PermPolynomial.ofPoly.symm P).eval 0), mul_comm f g]
    | add q₁ q₂ hq₁ hq₂ =>
      simp only [mul_add, add_mul, map_add, hq₁, hq₂]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [add_mul, mul_add, map_add, hp₁, hp₂]

private lemma ratEvalLeftDeriv_id_mem_dideriv :
    TensorDialgebra.mapLeftDerivMulRight
        ⟨PermPolynomial.ratTensorEvalLeftDeriv,
          PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
        (1 : ℚ) ∈
      Dialgebra.diderivationSubmodule ℚ (BipolyDialg ℚ ℚ) := by
  rw [Dialgebra.mem_diderivationSubmodule]
  intro x y
  induction x using TensorDialgebra.induction_on with
  | tmul p₁ a₁ =>
    induction y using TensorDialgebra.induction_on with
    | tmul p₂ a₂ =>
      have hLD := (mem_leftDerivationSubmodule).mp
        PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule p₁ p₂
      refine ⟨?_, ?_⟩
      · simp only [TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
          TensorDialgebra.mapLeftDerivMulRight_tmul, mul_one,
          ratEvalLeftDeriv_mul_comm_local p₁ p₂]
      · simp only [TensorDialgebra.tmul_vdash_tmul, TensorDialgebra.tmul_dashv_tmul,
          TensorDialgebra.mapLeftDerivMulRight_tmul, mul_one, hLD, add_comm]
        rw [TensorDialgebra.add_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      refine ⟨?_, ?_⟩
      · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.1, hy₂.1]
      · simp only [DialgebraRing.vdash_add, DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
        abel
  | add x₁ x₂ hx₁ hx₂ =>
    refine ⟨?_, ?_⟩
    · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.1, hx₂.1]
    · simp only [DialgebraRing.add_vdash, DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
      abel

/-- Explicit diderivation on `BipolyDialg ℚ ℚ` acting by
`(P ⊗ f) ⊗ c ↦ PermPolynomial.ratTensorEvalLeftDeriv (P ⊗ f) ⊗ c`. -/
def ratEvalDideriv : Dialgebra.diderivationSubmodule ℚ (BipolyDialg ℚ ℚ) :=
  ⟨TensorDialgebra.mapLeftDerivMulRight
      ⟨PermPolynomial.ratTensorEvalLeftDeriv,
        PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
      (1 : ℚ),
    ratEvalLeftDeriv_id_mem_dideriv⟩

/-- Definitional formula for `ratEvalDideriv` as an underlying endomorphism. -/
theorem ratEvalDideriv_def :
    (ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ)) =
      TensorDialgebra.mapLeftDerivMulRight
        ⟨PermPolynomial.ratTensorEvalLeftDeriv,
          PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
        (1 : ℚ) :=
  (rfl)

/-- Evaluation of `ratEvalDideriv` on pure tensors `p ⊗ c`. -/
@[simp, grind =]
theorem ratEvalDideriv_tmul (p : BipolyPerm ℚ) (c : ℚ) :
    (ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ)) (TensorDialgebra.tmul p c) =
      TensorDialgebra.tmul (PermPolynomial.ratTensorEvalLeftDeriv p) c := by
  change TensorDialgebra.mapLeftDerivMulRight
    ⟨PermPolynomial.ratTensorEvalLeftDeriv,
      PermPolynomial.ratTensorEvalLeftDeriv_mem_leftDerivationSubmodule⟩
    (1 : ℚ) (TensorDialgebra.tmul p c) = _
  rw [TensorDialgebra.mapLeftDerivMulRight_tmul, mul_one]

/-- The `(0, 0)`-monomial coordinate projection `BipolyPerm ℚ →ₗ[ℚ] BipolyPerm ℚ` extracted from
`ratEvalDideriv` on `BipolyDialg ℚ ℚ` with respect to `Module.Basis.singleton Unit ℚ`. -/
def ratEvalMonomialCoordProj : Module.End ℚ (BipolyPerm ℚ) :=
  LinearMap.toSpanSingleton ℚ (BipolyPerm ℚ) (diderBipolyOne ℚ) ∘ₗ
    (diderBipolyBasis ℚ).coord (0, 0) ∘ₗ
      TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) () ∘ₗ
        (ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ)) ∘ₗ
          (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
            (TensorProduct.mk ℚ (BipolyPerm ℚ) ℚ).flip (1 : ℚ))

/-- Definitional formula for `ratEvalMonomialCoordProj`. -/
theorem ratEvalMonomialCoordProj_def :
    ratEvalMonomialCoordProj =
      LinearMap.toSpanSingleton ℚ (BipolyPerm ℚ) (diderBipolyOne ℚ) ∘ₗ
        (diderBipolyBasis ℚ).coord (0, 0) ∘ₗ
          TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) () ∘ₗ
            (ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ)) ∘ₗ
              (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
                (TensorProduct.mk ℚ (BipolyPerm ℚ) ℚ).flip (1 : ℚ)) :=
  (rfl)

/-- Evaluation of `ratEvalMonomialCoordProj` matching the monomial coordinate projection
formula. -/
@[simp, grind =]
theorem ratEvalMonomialCoordProj_apply (p : BipolyPerm ℚ) :
    ratEvalMonomialCoordProj p =
      ((diderBipolyBasis ℚ).repr
        (TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) ()
          ((ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ))
            (TensorDialgebra.tmul p (1 : ℚ)))) (0, 0)) • diderBipolyOne ℚ :=
  (rfl)

/-- Counterexample showing that the `(0, 0)`-monomial coordinate projection
`ratEvalMonomialCoordProj` of `ratEvalDideriv` on `BipolyDialg ℚ ℚ` is not a left derivation of
`BipolyPerm ℚ`. -/
theorem erratum_lemma31_monomial_coord_not_leftDerivation :
    ratEvalMonomialCoordProj ∉ leftDerivationSubmodule ℚ (BipolyPerm ℚ) := by
  intro hmem
  let x : BipolyPerm ℚ := PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X
  have hLD := mem_leftDerivationSubmodule.mp hmem x x
  have hxx : x * x = PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] (Polynomial.X ^ 2) := by
    simp only [x, Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul, sq]
  have hL : ratEvalMonomialCoordProj (x * x) = 0 := by
    have hder : Polynomial.derivative ((Polynomial.X : ℚ[X]) ^ 2) = 2 * Polynomial.X := by
      simp [sq, Polynomial.derivative_mul, two_mul]
    rw [hxx, ratEvalMonomialCoordProj_apply, ratEvalDideriv_tmul,
      PermPolynomial.ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply,
      Polynomial.eval_one, one_smul, hder, TensorDialgebra.coordRight_tmul,
      Module.Basis.singleton_repr, one_smul, diderBipolyBasis_repr_tmul,
      Polynomial.coeff_mul_X_zero, zero_mul, zero_smul]
  have hx : ratEvalMonomialCoordProj x = diderBipolyOne ℚ := by
    rw [ratEvalMonomialCoordProj_apply, ratEvalDideriv_tmul]
    simp only [x, PermPolynomial.ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply,
      Polynomial.eval_one, one_smul, Polynomial.derivative_X, TensorDialgebra.coordRight_tmul,
      Module.Basis.singleton_repr, one_smul, diderBipolyBasis_repr_tmul,
      AddMonoidAlgebra.coeff_one_zero, mul_one]
  have hxd : x * diderBipolyOne ℚ = x := by
    simp only [x, diderBipolyOne_def, Algebra.TensorProduct.tmul_mul_tmul,
      PermPolynomial.ofPoly_one_mul, mul_one]
  rw [hL, hx, hxd] at hLD
  have hcoord := congrArg (fun z ↦ (diderBipolyBasis ℚ).repr z (0, 1)) hLD
  simp only [map_zero, Finsupp.zero_apply, map_add, Finsupp.add_apply, x,
    diderBipolyBasis_repr_tmul, LinearEquiv.symm_apply_apply, Polynomial.coeff_X_one,
    AddMonoidAlgebra.coeff_one_zero, mul_one] at hcoord
  norm_num at hcoord

end ProofStepCounterexamples

/-! ### 2. Infinite-Dimensional Operator-Finiteness Counterexamples (Section 2) -/

section Theorem24Counterexamples

private def polyShiftFun (P f a : ℚ[X]) : BipolyDialg ℚ ℚ[X] :=
  ∑ n ∈ P.support.erase 0,
    TensorDialgebra.tmul
      (PermPolynomial.ofPoly (P.coeff n • Polynomial.X ^ n) ⊗ₜ[ℚ] f)
      (Polynomial.X ^ n * a)

private lemma polyShiftFun_def (P f a : ℚ[X]) :
    polyShiftFun P f a =
      ∑ n ∈ P.support.erase 0,
        TensorDialgebra.tmul
          (PermPolynomial.ofPoly (P.coeff n • Polynomial.X ^ n) ⊗ₜ[ℚ] f)
          (Polynomial.X ^ n * a) :=
  rfl

private lemma polyShiftFun_eq_sum (P f a : ℚ[X]) {s : Finset ℕ}
    (hs : P.support.erase 0 ⊆ s) (h0 : 0 ∉ s) :
    polyShiftFun P f a =
      ∑ n ∈ s,
        TensorDialgebra.tmul
          (PermPolynomial.ofPoly (P.coeff n • Polynomial.X ^ n) ⊗ₜ[ℚ] f)
          (Polynomial.X ^ n * a) := by
  refine Finset.sum_subset hs fun n hns hn ↦ ?_
  have hn0 : n ≠ 0 := fun h ↦ h0 (h ▸ hns)
  have hnsupp : n ∉ P.support := fun h ↦ hn (Finset.mem_erase.mpr ⟨hn0, h⟩)
  rw [Polynomial.notMem_support_iff.mp hnsupp, zero_smul, map_zero, TensorProduct.zero_tmul,
    TensorDialgebra.zero_tmul]

private def polyShiftMap : Module.End ℚ (BipolyDialg ℚ ℚ[X]) :=
  TensorDialgebra.lift
    (TensorProduct.lift
      (LinearMap.mk₂ ℚ
        (fun p f ↦
          LinearMap.mk₂ ℚ
            (fun f' a ↦ polyShiftFun (PermPolynomial.ofPoly.symm p) f' a)
            (fun f₁ f₂ a ↦ by
              simp only [polyShiftFun, TensorProduct.tmul_add, TensorDialgebra.add_tmul,
                Finset.sum_add_distrib])
            (fun c f' a ↦ by
              simp only [polyShiftFun, TensorProduct.tmul_smul, TensorDialgebra.smul_tmul,
                Finset.smul_sum])
            (fun f' a₁ a₂ ↦ by
              simp only [polyShiftFun, mul_add, TensorDialgebra.tmul_add, Finset.sum_add_distrib])
            (fun c f' a ↦ by
              simp only [polyShiftFun, mul_smul_comm, TensorDialgebra.tmul_smul,
                Finset.smul_sum]) f)
        (fun p₁ p₂ f ↦ by
          refine LinearMap.ext fun a ↦ ?_
          simp only [LinearMap.add_apply]
          let P₁ := PermPolynomial.ofPoly.symm p₁
          let P₂ := PermPolynomial.ofPoly.symm p₂
          let s := (P₁.support ∪ P₂.support).erase 0
          have hs0 : 0 ∉ s := Finset.notMem_erase 0 _
          have hs12 : (P₁ + P₂).support.erase 0 ⊆ s :=
            Finset.erase_subset_erase 0 Polynomial.support_add
          have hs1 : P₁.support.erase 0 ⊆ s :=
            Finset.erase_subset_erase 0 Finset.subset_union_left
          have hs2 : P₂.support.erase 0 ⊆ s :=
            Finset.erase_subset_erase 0 Finset.subset_union_right
          change polyShiftFun (PermPolynomial.ofPoly.symm (p₁ + p₂)) f a =
            polyShiftFun P₁ f a + polyShiftFun P₂ f a
          rw [map_add]
          change polyShiftFun (P₁ + P₂) f a = polyShiftFun P₁ f a + polyShiftFun P₂ f a
          rw [polyShiftFun_eq_sum (P₁ + P₂) f a hs12 hs0,
            polyShiftFun_eq_sum P₁ f a hs1 hs0, polyShiftFun_eq_sum P₂ f a hs2 hs0,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [P₁, P₂, Polynomial.coeff_add, add_smul, map_add, TensorProduct.add_tmul,
            TensorDialgebra.add_tmul])
        (fun c p f ↦ by
          refine LinearMap.ext fun a ↦ ?_
          simp only [LinearMap.smul_apply]
          let P := PermPolynomial.ofPoly.symm p
          let s := P.support.erase 0
          have hs0 : 0 ∉ s := Finset.notMem_erase 0 _
          have hsc : (c • P).support.erase 0 ⊆ s :=
            Finset.erase_subset_erase 0 (Polynomial.support_smul c P)
          change polyShiftFun (PermPolynomial.ofPoly.symm (c • p)) f a =
            c • polyShiftFun P f a
          rw [map_smul]
          change polyShiftFun (c • P) f a = c • polyShiftFun P f a
          rw [polyShiftFun_eq_sum (c • P) f a hsc hs0, polyShiftFun_def P f a, Finset.smul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [P, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul, map_smul,
            ← TensorProduct.smul_tmul', TensorDialgebra.smul_tmul])
        (fun p f₁ f₂ ↦ by
          refine LinearMap.ext fun a ↦ ?_
          simp only [LinearMap.add_apply]
          change polyShiftFun (PermPolynomial.ofPoly.symm p) (f₁ + f₂) a =
            polyShiftFun (PermPolynomial.ofPoly.symm p) f₁ a +
              polyShiftFun (PermPolynomial.ofPoly.symm p) f₂ a
          simp only [polyShiftFun, TensorProduct.tmul_add, TensorDialgebra.add_tmul,
            Finset.sum_add_distrib])
        (fun c p f ↦ by
          refine LinearMap.ext fun a ↦ ?_
          simp only [LinearMap.smul_apply]
          change polyShiftFun (PermPolynomial.ofPoly.symm p) (c • f) a =
            c • polyShiftFun (PermPolynomial.ofPoly.symm p) f a
          simp only [polyShiftFun, TensorProduct.tmul_smul, TensorDialgebra.smul_tmul,
            Finset.smul_sum])))

private lemma polyShiftMap_tmul (P f a : ℚ[X]) :
    polyShiftMap (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
      polyShiftFun P f a := by
  simp only [polyShiftMap, TensorDialgebra.lift_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    LinearEquiv.symm_apply_apply]

private lemma polyShiftMap_mem :
    polyShiftMap ∈ Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ ℚ[X]) := by
  rw [Dialgebra.mem_derivationLieAlgebra]
  have hv_hd : ∀ x y : BipolyDialg ℚ ℚ[X],
      polyShiftMap (DialgebraRing.vdash x y) =
        DialgebraRing.vdash (polyShiftMap x) y + DialgebraRing.vdash x (polyShiftMap y) ∧
      polyShiftMap (DialgebraRing.dashv x y) =
        DialgebraRing.dashv (polyShiftMap x) y + DialgebraRing.dashv x (polyShiftMap y) := by
    intro x y
    induction x using TensorDialgebra.induction_on with
    | tmul p₁ a₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ a₂ =>
        induction p₁ using TensorProduct.inductionOn with
        | tmul q₁ f₁ =>
          induction p₂ using TensorProduct.inductionOn with
          | tmul q₂ f₂ =>
            let P₁ := PermPolynomial.ofPoly.symm q₁
            let P₂ := PermPolynomial.ofPoly.symm q₂
            have hq₁ : PermPolynomial.ofPoly P₁ = q₁ := PermPolynomial.ofPoly.apply_symm_apply q₁
            have hq₂ : PermPolynomial.ofPoly P₂ = q₂ := PermPolynomial.ofPoly.apply_symm_apply q₂
            rw [← hq₁, ← hq₂]
            refine ⟨?_, ?_⟩
            · simp only [TensorDialgebra.tmul_vdash_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                PermPolynomial.ofPoly_mul_ofPoly, polyShiftMap_tmul]
              have hvanish :
                  DialgebraRing.vdash (polyShiftFun P₁ f₁ a₁)
                    (TensorDialgebra.tmul (PermPolynomial.ofPoly P₂ ⊗ₜ[ℚ] f₂) a₂) = 0 := by
                rw [← DialgebraModule.vdashRight_apply ℚ, polyShiftFun_def, map_sum]
                refine Finset.sum_eq_zero fun n hn ↦ ?_
                have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
                simp only [DialgebraModule.vdashRight_apply, TensorDialgebra.tmul_vdash_tmul,
                  Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_mul_ofPoly,
                  Polynomial.eval_smul, Polynomial.eval_X_pow, zero_pow hn0, smul_eq_mul, mul_zero,
                  zero_smul, map_zero, TensorProduct.zero_tmul, TensorDialgebra.zero_tmul]
              rw [hvanish, zero_add, ← DialgebraModule.vdashLeft_apply ℚ,
                polyShiftFun_def P₂ f₂ a₂, map_sum,
                polyShiftFun_eq_sum (P₁.eval 0 • P₂) (f₁ * f₂) (a₁ * a₂)
                  (Finset.erase_subset_erase 0 (Polynomial.support_smul (P₁.eval 0) P₂))
                  (Finset.notMem_erase 0 _)]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              simp only [DialgebraModule.vdashLeft_apply, TensorDialgebra.tmul_vdash_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_mul_ofPoly,
                AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul,
                mul_left_comm a₁ (Polynomial.X ^ n) a₂]
            · simp only [TensorDialgebra.tmul_dashv_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                PermPolynomial.ofPoly_mul_ofPoly, polyShiftMap_tmul]
              have hvanish :
                  DialgebraRing.dashv
                    (TensorDialgebra.tmul (PermPolynomial.ofPoly P₁ ⊗ₜ[ℚ] f₁) a₁)
                    (polyShiftFun P₂ f₂ a₂) = 0 := by
                rw [← DialgebraModule.dashvLeft_apply ℚ, polyShiftFun_def, map_sum]
                refine Finset.sum_eq_zero fun n hn ↦ ?_
                have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
                simp only [DialgebraModule.dashvLeft_apply, TensorDialgebra.tmul_dashv_tmul,
                  Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_mul_ofPoly,
                  Polynomial.eval_smul, Polynomial.eval_X_pow, zero_pow hn0, smul_eq_mul, mul_zero,
                  zero_smul, map_zero, TensorProduct.zero_tmul, TensorDialgebra.zero_tmul]
              rw [hvanish, add_zero, ← DialgebraModule.dashvRight_apply ℚ,
                polyShiftFun_def P₁ f₁ a₁, map_sum,
                polyShiftFun_eq_sum (P₂.eval 0 • P₁) (f₂ * f₁) (a₁ * a₂)
                  (Finset.erase_subset_erase 0 (Polynomial.support_smul (P₂.eval 0) P₁))
                  (Finset.notMem_erase 0 _)]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              simp only [DialgebraModule.dashvRight_apply, TensorDialgebra.tmul_dashv_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_mul_ofPoly,
                AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul, mul_comm f₂ f₁,
                mul_assoc (Polynomial.X ^ n) a₁ a₂]
          | add r₁ r₂ hr₁ hr₂ =>
            refine ⟨?_, ?_⟩
            · simp only [TensorDialgebra.add_tmul, DialgebraRing.vdash_add, map_add, hr₁.1, hr₂.1]
              abel
            · simp only [TensorDialgebra.add_tmul, DialgebraRing.dashv_add, map_add, hr₁.2, hr₂.2]
              abel
        | add q₁ q₂ hq₁ hq₂ =>
          refine ⟨?_, ?_⟩
          · simp only [TensorDialgebra.add_tmul, DialgebraRing.add_vdash, map_add, hq₁.1, hq₂.1]
            abel
          · simp only [TensorDialgebra.add_tmul, DialgebraRing.add_dashv, map_add, hq₁.2, hq₂.2]
            abel
      | add y₁ y₂ hy₁ hy₂ =>
        refine ⟨?_, ?_⟩
        · simp only [DialgebraRing.vdash_add, map_add, hy₁.1, hy₂.1]
          abel
        · simp only [DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
          abel
    | add x₁ x₂ hx₁ hx₂ =>
      refine ⟨?_, ?_⟩
      · simp only [DialgebraRing.add_vdash, map_add, hx₁.1, hx₂.1]
        abel
      · simp only [DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
        abel
  exact ⟨fun x y ↦ (hv_hd x y).1, fun x y ↦ (hv_hd x y).2⟩

/-- Explicit dialgebra derivation on `BipolyDialg ℚ ℚ[X]` sending
`(ofPoly P ⊗ f) ⊗ a` to `∑ n ∈ P.support.erase 0, ((P.coeff n • X ^ n) ⊗ f) ⊗ (X ^ n * a)`. -/
def polyShiftDeriv : Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ ℚ[X]) :=
  ⟨polyShiftMap, polyShiftMap_mem⟩

/-- Evaluation of `polyShiftDeriv` on pure tensors `(ofPoly P ⊗ f) ⊗ a`. -/
@[simp, grind =]
theorem polyShiftDeriv_tmul (P f a : ℚ[X]) :
    (polyShiftDeriv : Module.End ℚ (BipolyDialg ℚ ℚ[X]))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
      ∑ n ∈ P.support.erase 0,
        TensorDialgebra.tmul
          (PermPolynomial.ofPoly (P.coeff n • Polynomial.X ^ n) ⊗ₜ[ℚ] f)
          (Polynomial.X ^ n * a) :=
  polyShiftMap_tmul P f a

/-- Perm-side infinite-dimensional counterexample over `A = ℚ[X]`: for every `ℚ`-basis `u` of
`ℚ[X]`, `polyShiftDeriv` admits no decomposition with operator-level finite support on the perm
derivation family `d'` (even when the algebra derivation family `D` is only required to have
pointwise finite support). -/
theorem erratum_thm24_perm_infDim_counterexample {I : Type*} (u : Module.Basis I ℚ ℚ[X]) :
    ¬ ∃ (D : ℕ × I → TauCeti.derivationLieAlgebra ℚ ℚ[X])
      (d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ))
      (s₂ : Finset ((ℕ × ℕ) × I)),
      (∀ a : ℚ[X], Function.HasFiniteSupport (fun jk ↦ (D jk : Module.End ℚ ℚ[X]) a)) ∧
      (∀ ik ∉ s₂, d' ik = 0) ∧
      ∀ P f a : ℚ[X],
        (polyShiftDeriv : Module.End ℚ (BipolyDialg ℚ ℚ[X]))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
          (∑ᶠ jk : ℕ × I,
            TensorDialgebra.tmul
              (PermPolynomial.ofPoly P ⊗ₜ[ℚ] (Polynomial.X ^ jk.1 * f))
              ((D jk : Module.End ℚ ℚ[X]) a)) +
          (∑ᶠ ik : (ℕ × ℕ) × I,
            TensorDialgebra.tmul
              ((d' ik : Module.End ℚ (BipolyPerm ℚ))
                (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
              (a * u ik.2)) := by
  rintro ⟨D, d', s₂, _, hd'_zero, hrec⟩
  let M : ℕ := s₂.sup (fun ik ↦ (u ik.2).natDegree)
  let n : ℕ := M + 1
  have hn0 : n ≠ 0 := Nat.succ_ne_zero M
  have hsupp : (Polynomial.X ^ n : ℚ[X]).support.erase 0 = {n} := by
    rw [Polynomial.support_X_pow n,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hn0.symm)]
  have heval := hrec (Polynomial.X ^ n) 1 1
  have hL :
      (polyShiftDeriv : Module.End ℚ (BipolyDialg ℚ ℚ[X]))
          (TensorDialgebra.tmul (PermPolynomial.ofPoly (Polynomial.X ^ n) ⊗ₜ[ℚ] 1) 1) =
        TensorDialgebra.tmul (bipolyBasis ℚ (n, 0)) (Polynomial.X ^ n) := by
    rw [polyShiftDeriv_tmul, hsupp, Finset.sum_singleton, Polynomial.coeff_X_pow_self, one_smul,
      mul_one, bipolyBasis_apply, pow_zero]
  have hD0 :
      (∑ᶠ jk : ℕ × I,
        TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly ((Polynomial.X : ℚ[X]) ^ n) ⊗ₜ[ℚ]
            ((Polynomial.X : ℚ[X]) ^ jk.1 * 1))
          ((D jk : Module.End ℚ ℚ[X]) (1 : ℚ[X]))) = 0 := by
    simp only [TauCeti.derivationLieAlgebra.apply_one_eq_zero, TensorDialgebra.tmul_zero,
      finsum_zero]
  have hR_supp : Function.support (fun ik : (ℕ × ℕ) × I ↦
      TensorDialgebra.tmul (R := ℚ)
        ((d' ik : Module.End ℚ (BipolyPerm ℚ))
          (PermPolynomial.ofPoly (Polynomial.X ^ n) ⊗ₜ[ℚ] (1 : ℚ[X])))
        (1 * u ik.2)) ⊆ (s₂ : Set ((ℕ × ℕ) × I)) := by
    intro ik hik
    by_contra hmem
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hik hmem
    exact hik (by simp only [hd'_zero ik hmem, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      TensorDialgebra.zero_tmul])
  rw [hL, hD0, zero_add, finsum_eq_sum_of_support_subset _ hR_supp] at heval
  have hcoord := congrArg (TensorDialgebra.coordLeft (bipolyBasis ℚ) (n, 0)) heval
  rw [TensorDialgebra.coordLeft_tmul, (bipolyBasis ℚ).repr_self, Finsupp.single_eq_same,
    one_smul, map_sum] at hcoord
  simp only [TensorDialgebra.coordLeft_tmul, one_mul] at hcoord
  have hdeg : (Polynomial.X ^ n : ℚ[X]).natDegree ≤ M := by
    classical
    rw [hcoord]
    have hsum_deg : ∀ s : Finset ((ℕ × ℕ) × I),
        (∑ ik ∈ s,
          ((bipolyBasis ℚ).repr ((d' ik : Module.End ℚ (BipolyPerm ℚ))
            (PermPolynomial.ofPoly (Polynomial.X ^ n) ⊗ₜ[ℚ] (1 : ℚ[X]))) (n, 0)) •
            u ik.2).natDegree ≤ s.sup (fun ik ↦ (u ik.2).natDegree) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert ik s hi ih =>
        rw [Finset.sum_insert hi, Finset.sup_insert]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_smul_le _ _).trans (le_max_left _ _))
            (ih.trans (le_max_right _ _)))
    exact hsum_deg s₂
  rw [Polynomial.natDegree_X_pow] at hdeg
  omega

private def mvPderivLie (n : ℕ) :
    TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ) :=
  TauCeti.derivationEquivDerivationLieAlgebra (MvPolynomial.pderiv n)

private lemma mvPderivLie_apply (n : ℕ) (a : MvPolynomial ℕ ℚ) :
    (mvPderivLie n : Module.End ℚ (MvPolynomial ℕ ℚ)) a = MvPolynomial.pderiv n a :=
  TauCeti.derivationEquivDerivationLieAlgebra_apply (MvPolynomial.pderiv n) a

private def mvPderivDeriv (n : ℕ) :
    Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)) :=
  TensorDialgebra.mapMulLeftDeriv (bipolyBasis ℚ (0, n)) (mvPderivLie n)

private lemma mvPderiv_term_support (p : BipolyPerm ℚ) (a : MvPolynomial ℕ ℚ) :
    Function.support (fun n : ℕ ↦
        (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p a)) ⊆ (a.vars : Set ℕ) := by
  intro n hn
  by_contra hns
  simp only [Function.mem_support, ne_eq, mvPderivDeriv, TensorDialgebra.mapMulLeftDeriv_tmul,
    mvPderivLie_apply, MvPolynomial.pderiv_eq_zero_of_notMem_vars hns,
    TensorDialgebra.tmul_zero, not_true_eq_false] at hn

private lemma mvPderiv_term_hasFiniteSupport (p : BipolyPerm ℚ) (a : MvPolynomial ℕ ℚ) :
    Function.HasFiniteSupport (fun n : ℕ ↦
        (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p a)) :=
  a.vars.finite_toSet.subset (mvPderiv_term_support p a)

private def mvPolyDerivMap : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)) :=
  TensorDialgebra.lift
    (LinearMap.mk₂ ℚ
      (fun p a ↦ ∑ᶠ n : ℕ,
        (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul p a))
      (fun p₁ p₂ a ↦ by
        rw [← finsum_add_distrib (mvPderiv_term_hasFiniteSupport p₁ a)
          (mvPderiv_term_hasFiniteSupport p₂ a)]
        refine finsum_congr fun n ↦ ?_
        simp only [TensorDialgebra.add_tmul, map_add])
      (fun r p a ↦ by
        simp only [TensorDialgebra.smul_tmul, map_smul]
        rw [smul_finsum' r]
        exact mvPderiv_term_hasFiniteSupport p a)
      (fun p a₁ a₂ ↦ by
        rw [← finsum_add_distrib (mvPderiv_term_hasFiniteSupport p a₁)
          (mvPderiv_term_hasFiniteSupport p a₂)]
        refine finsum_congr fun n ↦ ?_
        simp only [TensorDialgebra.tmul_add, map_add])
      (fun r p a ↦ by
        simp only [TensorDialgebra.tmul_smul, map_smul]
        rw [smul_finsum' r]
        exact mvPderiv_term_hasFiniteSupport p a))

private lemma mvPolyDerivMap_mem :
    mvPolyDerivMap ∈ Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)) := by
  rw [Dialgebra.mem_derivationLieAlgebra]
  have hv_hd : ∀ x y : BipolyDialg ℚ (MvPolynomial ℕ ℚ),
      mvPolyDerivMap (DialgebraRing.vdash x y) =
        DialgebraRing.vdash (mvPolyDerivMap x) y + DialgebraRing.vdash x (mvPolyDerivMap y) ∧
      mvPolyDerivMap (DialgebraRing.dashv x y) =
        DialgebraRing.dashv (mvPolyDerivMap x) y + DialgebraRing.dashv x (mvPolyDerivMap y) := by
    intro x y
    induction x using TensorDialgebra.induction_on with
    | tmul p₁ g₁ =>
      induction y using TensorDialgebra.induction_on with
      | tmul p₂ g₂ =>
        let s : Finset ℕ := g₁.vars ∪ g₂.vars ∪ (g₁ * g₂).vars
        have hsv : Function.support (fun n : ℕ ↦
            (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul (p₁ * p₂) (g₁ * g₂))) ⊆ (s : Set ℕ) :=
          (mvPderiv_term_support (p₁ * p₂) (g₁ * g₂)).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := g₁.vars ∪ g₂.vars)))
        have hsd : Function.support (fun n : ℕ ↦
            (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul (p₂ * p₁) (g₁ * g₂))) ⊆ (s : Set ℕ) :=
          (mvPderiv_term_support (p₂ * p₁) (g₁ * g₂)).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ := g₁.vars ∪ g₂.vars)))
        have hs₁ : Function.support (fun n : ℕ ↦
            (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul p₁ g₁)) ⊆ (s : Set ℕ) :=
          (mvPderiv_term_support p₁ g₁).trans
            (Finset.coe_subset.mpr (Finset.subset_union_left.trans
              (Finset.subset_union_left (s₂ := (g₁ * g₂).vars))))
        have hs₂ : Function.support (fun n : ℕ ↦
            (mvPderivDeriv n : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
              (TensorDialgebra.tmul p₂ g₂)) ⊆ (s : Set ℕ) :=
          (mvPderiv_term_support p₂ g₂).trans
            (Finset.coe_subset.mpr (Finset.subset_union_right.trans
              (Finset.subset_union_left (s₂ := (g₁ * g₂).vars))))
        have hdx : mvPolyDerivMap (TensorDialgebra.tmul (R := ℚ) p₁ g₁) =
            ∑ n ∈ s, (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul p₁ g₁) := by
          simp only [mvPolyDerivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
          exact finsum_eq_sum_of_support_subset _ hs₁
        have hdy : mvPolyDerivMap (TensorDialgebra.tmul (R := ℚ) p₂ g₂) =
            ∑ n ∈ s, (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul p₂ g₂) := by
          simp only [mvPolyDerivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
          exact finsum_eq_sum_of_support_subset _ hs₂
        refine ⟨?_, ?_⟩
        · have heq : mvPolyDerivMap (DialgebraRing.vdash (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
              (TensorDialgebra.tmul p₂ g₂)) =
              ∑ n ∈ s, (mvPderivDeriv n : Module.End ℚ _)
                (DialgebraRing.vdash (TensorDialgebra.tmul p₁ g₁)
                  (TensorDialgebra.tmul p₂ g₂)) := by
            simp only [TensorDialgebra.tmul_vdash_tmul, mvPolyDerivMap, TensorDialgebra.lift_tmul,
              LinearMap.mk₂_apply]
            exact finsum_eq_sum_of_support_subset _ hsv
          have hsum_l :
              DialgebraRing.vdash
                  (∑ n ∈ s,
                    (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₁ g₁))
                  (TensorDialgebra.tmul (R := ℚ) p₂ g₂) =
                ∑ n ∈ s, DialgebraRing.vdash
                  ((mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₁ g₁))
                  (TensorDialgebra.tmul (R := ℚ) p₂ g₂) :=
            (_root_.map_sum
              (DialgebraModule.vdashRight ℚ (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) _ s)
          have hsum_r :
              DialgebraRing.vdash (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
                  (∑ n ∈ s,
                    (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) =
                ∑ n ∈ s, DialgebraRing.vdash (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
                  ((mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) :=
            (_root_.map_sum
              (DialgebraModule.vdashLeft ℚ (TensorDialgebra.tmul (R := ℚ) p₁ g₁)) _ s)
          rw [heq, hdx, hdy, hsum_l, hsum_r, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact Dialgebra.derivationLieAlgebra.vdash_leibniz (mvPderivDeriv n) _ _
        · have heq : mvPolyDerivMap (DialgebraRing.dashv (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
              (TensorDialgebra.tmul p₂ g₂)) =
              ∑ n ∈ s, (mvPderivDeriv n : Module.End ℚ _)
                (DialgebraRing.dashv (TensorDialgebra.tmul p₁ g₁)
                  (TensorDialgebra.tmul p₂ g₂)) := by
            simp only [TensorDialgebra.tmul_dashv_tmul, mvPolyDerivMap, TensorDialgebra.lift_tmul,
              LinearMap.mk₂_apply]
            exact finsum_eq_sum_of_support_subset _ hsd
          have hsum_l :
              DialgebraRing.dashv
                  (∑ n ∈ s,
                    (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₁ g₁))
                  (TensorDialgebra.tmul (R := ℚ) p₂ g₂) =
                ∑ n ∈ s, DialgebraRing.dashv
                  ((mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₁ g₁))
                  (TensorDialgebra.tmul (R := ℚ) p₂ g₂) :=
            (_root_.map_sum
              (DialgebraModule.dashvRight ℚ (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) _ s)
          have hsum_r :
              DialgebraRing.dashv (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
                  (∑ n ∈ s,
                    (mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) =
                ∑ n ∈ s, DialgebraRing.dashv (TensorDialgebra.tmul (R := ℚ) p₁ g₁)
                  ((mvPderivDeriv n : Module.End ℚ _) (TensorDialgebra.tmul (R := ℚ) p₂ g₂)) :=
            (_root_.map_sum
              (DialgebraModule.dashvLeft ℚ (TensorDialgebra.tmul (R := ℚ) p₁ g₁)) _ s)
          rw [heq, hdx, hdy, hsum_l, hsum_r, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact Dialgebra.derivationLieAlgebra.dashv_leibniz (mvPderivDeriv n) _ _
      | add y₁ y₂ hy₁ hy₂ =>
        refine ⟨?_, ?_⟩
        · simp only [DialgebraRing.vdash_add, map_add, hy₁.1, hy₂.1]
          abel
        · simp only [DialgebraRing.dashv_add, map_add, hy₁.2, hy₂.2]
          abel
    | add x₁ x₂ hx₁ hx₂ =>
      refine ⟨?_, ?_⟩
      · simp only [DialgebraRing.add_vdash, map_add, hx₁.1, hx₂.1]
        abel
      · simp only [DialgebraRing.add_dashv, map_add, hx₁.2, hx₂.2]
        abel
  exact ⟨fun x y ↦ (hv_hd x y).1, fun x y ↦ (hv_hd x y).2⟩

/-- Explicit dialgebra derivation on `BipolyDialg ℚ (MvPolynomial ℕ ℚ)` sending
`(ofPoly P ⊗ f) ⊗ a` to `∑ᶠ n : ℕ, (ofPoly P ⊗ (X ^ n * f)) ⊗ MvPolynomial.pderiv n a`. -/
def mvPolyDeriv : Dialgebra.derivationLieAlgebra ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)) :=
  ⟨mvPolyDerivMap, mvPolyDerivMap_mem⟩

/-- Evaluation of `mvPolyDeriv` on pure tensors `(ofPoly P ⊗ f) ⊗ a`. -/
@[simp, grind =]
theorem mvPolyDeriv_tmul (P f : ℚ[X]) (a : MvPolynomial ℕ ℚ) :
    (mvPolyDeriv : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
        (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
      ∑ᶠ n : ℕ,
        TensorDialgebra.tmul
          (PermPolynomial.ofPoly P ⊗ₜ[ℚ] (Polynomial.X ^ n * f))
          (MvPolynomial.pderiv n a) := by
  change mvPolyDerivMap (TensorDialgebra.tmul _ a) = _
  simp only [mvPolyDerivMap, TensorDialgebra.lift_tmul, LinearMap.mk₂_apply]
  refine finsum_congr fun n ↦ ?_
  simp only [mvPderivDeriv, TensorDialgebra.mapMulLeftDeriv_tmul, bipolyBasis_apply, pow_zero,
    Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_one_mul, mvPderivLie_apply]

/-- Algebra-side infinite-dimensional counterexample over `A = MvPolynomial ℕ ℚ`: for every
`ℚ`-basis `u` of `MvPolynomial ℕ ℚ`, `mvPolyDeriv` admits no decomposition with operator-level
finite support on the algebra derivation family `D` (even when the perm derivation family `d'` is
only required to have pointwise finite support). -/
theorem erratum_thm24_alg_infDim_counterexample {I : Type*}
    (u : Module.Basis I ℚ (MvPolynomial ℕ ℚ)) :
    ¬ ∃ (D : ℕ × I → TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))
      (d' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ))
      (s₁ : Finset (ℕ × I)),
      (∀ jk ∉ s₁, D jk = 0) ∧
      (∀ p : BipolyPerm ℚ,
        Function.HasFiniteSupport (fun ik ↦ (d' ik : Module.End ℚ (BipolyPerm ℚ)) p)) ∧
      ∀ P f : ℚ[X], ∀ a : MvPolynomial ℕ ℚ,
        (mvPolyDeriv : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
          (∑ᶠ jk : ℕ × I,
            TensorDialgebra.tmul
              (PermPolynomial.ofPoly P ⊗ₜ[ℚ] (Polynomial.X ^ jk.1 * f))
              ((D jk : Module.End ℚ (MvPolynomial ℕ ℚ)) a)) +
          (∑ᶠ ik : (ℕ × ℕ) × I,
            TensorDialgebra.tmul
              ((d' ik : Module.End ℚ (BipolyPerm ℚ))
                (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
              (a * u ik.2)) := by
  rintro ⟨D, d', s₁, hD_zero, hd'_supp, hrec⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s₁.image Prod.fst)
  have heval := hrec 1 1 (MvPolynomial.X n)
  have hL :
      (mvPolyDeriv : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] 1)
            (MvPolynomial.X n)) =
        TensorDialgebra.tmul (bipolyBasis ℚ (0, n)) (1 : MvPolynomial ℕ ℚ) := by
    rw [mvPolyDeriv_tmul]
    refine (finsum_eq_single _ n fun m hm ↦ ?_).trans ?_
    · simp only [MvPolynomial.pderiv_X_of_ne hm.symm, TensorDialgebra.tmul_zero]
    · simp only [MvPolynomial.pderiv_X_self, mul_one, bipolyBasis_apply, pow_zero]
  have hD_supp : Function.support (fun jk : ℕ × I ↦
      TensorDialgebra.tmul (R := ℚ)
        (PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ]
          ((Polynomial.X : ℚ[X]) ^ jk.1 * 1))
        ((D jk : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n))) ⊆ (s₁ : Set (ℕ × I)) := by
    intro jk hjk
    by_contra hmem
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hjk hmem
    exact hjk (by simp only [hD_zero jk hmem, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      TensorDialgebra.tmul_zero])
  have hd'_tmul_supp : Function.HasFiniteSupport (fun ik : (ℕ × ℕ) × I ↦
      TensorDialgebra.tmul (R := ℚ)
        ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
        (MvPolynomial.X n * u ik.2)) :=
    (hd'_supp (bipolyOne ℚ)).subset fun ik hik ↦ by
      simp only [Function.mem_support, ne_eq] at hik ⊢
      exact fun h ↦ hik (by rw [h, TensorDialgebra.zero_tmul])
  have hd'_one_zero_coord : ∀ δ : TauCeti.derivationLieAlgebra ℚ (BipolyPerm ℚ),
      (bipolyBasis ℚ).repr ((δ : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ)) (0, n) = 0 := by
    intro δ
    have h1 := TauCeti.derivationLieAlgebra.leibniz δ (bipolyOne ℚ) (bipolyOne ℚ)
    rw [bipolyOne_mul, bipolyOne_mul] at h1
    have hmul : (δ : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ) * bipolyOne ℚ = 0 :=
      add_eq_right.mp h1.symm
    rw [← bipoly_repr_mul_one (k := ℚ) _ n, hmul, map_zero, Finsupp.zero_apply]
  have heval' :
      TensorDialgebra.tmul (R := ℚ) (bipolyBasis ℚ (0, n)) (1 : MvPolynomial ℕ ℚ) =
        (∑ jk ∈ s₁,
          TensorDialgebra.tmul (R := ℚ) (bipolyBasis ℚ (0, jk.1))
            ((D jk : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n))) +
        ∑ᶠ ik : (ℕ × ℕ) × I,
          TensorDialgebra.tmul (R := ℚ)
            ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
            (MvPolynomial.X n * u ik.2) := by
    rw [hL, finsum_eq_sum_of_support_subset _ hD_supp] at heval
    simpa only [bipolyOne_def, mul_one, bipolyBasis_apply, pow_zero] using heval
  have hcoord := congrArg (TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, n)) heval'
  rw [TensorDialgebra.coordLeft_tmul, (bipolyBasis ℚ).repr_self, Finsupp.single_eq_same,
    one_smul, map_add, map_sum] at hcoord
  have hsum1 :
      (∑ jk ∈ s₁,
        TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, n)
          (TensorDialgebra.tmul (R := ℚ) (bipolyBasis ℚ (0, jk.1))
            ((D jk : Module.End ℚ (MvPolynomial ℕ ℚ)) (MvPolynomial.X n)))) = 0 := by
    refine Finset.sum_eq_zero fun jk hjk ↦ ?_
    have hne : jk.1 ≠ n := fun h ↦ hn (Finset.mem_image.mpr ⟨jk, hjk, h⟩)
    rw [TensorDialgebra.coordLeft_tmul, (bipolyBasis ℚ).repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ hne (congrArg Prod.snd h).symm), zero_smul]
  have hsum2 :
      TensorDialgebra.coordLeft (bipolyBasis ℚ) (0, n)
        (∑ᶠ ik : (ℕ × ℕ) × I,
          TensorDialgebra.tmul (R := ℚ)
            ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
            (MvPolynomial.X n * u ik.2)) = 0 := by
    classical
    have hsub : Function.support (fun ik : (ℕ × ℕ) × I ↦
        TensorDialgebra.tmul (R := ℚ)
          ((d' ik : Module.End ℚ (BipolyPerm ℚ)) (bipolyOne ℚ))
          (MvPolynomial.X n * u ik.2)) ⊆ (hd'_tmul_supp.toFinset : Set ((ℕ × ℕ) × I)) :=
      fun ik hik ↦ Finset.mem_coe.mpr (hd'_tmul_supp.mem_toFinset.mpr hik)
    rw [finsum_eq_sum_of_support_subset _ hsub, map_sum]
    refine Finset.sum_eq_zero fun ik _ ↦ ?_
    simp only [TensorDialgebra.coordLeft_tmul, hd'_one_zero_coord (d' ik), zero_smul]
  rw [hsum1, hsum2, add_zero] at hcoord
  exact one_ne_zero hcoord

end Theorem24Counterexamples

/-! ### 3. Section 3 Counterexamples: `rightDerivationSubmodule` and Operator Finiteness -/

section Theorem33Counterexamples

/-- Counterexample on `A = ℚ` (1-dimensional): for every `ℚ`-basis `u` of `ℚ`, `ratEvalDideriv`
admits no decomposition with perm-side coordinate maps in
`rightDerivationSubmodule ℚ (BipolyPerm ℚ)`. -/
theorem erratum_thm33_rightDeriv_false {I : Type*} (u : Module.Basis I ℚ ℚ) :
    ¬ ∃ (δ' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra ℚ ℚ)
      (dcap : (ℕ × ℕ) × I → rightDerivationSubmodule ℚ (BipolyPerm ℚ)),
      (∀ a : ℚ, Function.HasFiniteSupport (fun ik ↦ (δ' ik : Module.End ℚ ℚ) a)) ∧
      (∀ p : BipolyPerm ℚ,
        Function.HasFiniteSupport (fun ik ↦ (dcap ik : Module.End ℚ (BipolyPerm ℚ)) p)) ∧
      ∀ (P f : ℚ[X]) (a : ℚ),
        (ratEvalDideriv : Module.End ℚ (BipolyDialg ℚ ℚ))
            (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) a) =
          (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ ik.1.1) ⊗ₜ[ℚ]
              (Polynomial.X ^ ik.1.2 * f))
            ((δ' ik : Module.End ℚ ℚ) a)) +
          (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
            ((dcap ik : Module.End ℚ (BipolyPerm ℚ))
              (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
            (a * u ik.2)) := by
  classical
  rintro ⟨δ', dcap, _, hdcap_supp, hrec⟩
  let x : BipolyPerm ℚ := PermPolynomial.ofPoly Polynomial.X ⊗ₜ[ℚ] (1 : ℚ[X])
  let y : BipolyPerm ℚ := PermPolynomial.ofPoly (1 : ℚ[X]) ⊗ₜ[ℚ] Polynomial.X
  let s : Finset ((ℕ × ℕ) × I) := (hdcap_supp x).toFinset ∪ (hdcap_supp y).toFinset
  have extract (P f : ℚ[X]) (hp : PermPolynomial.ofPoly P ⊗ₜ[ℚ] f ∈ ({x, y} : Set _)) :
      PermPolynomial.ratTensorEvalLeftDeriv (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) =
        ∑ ik ∈ s, (u ik.2) •
          (dcap ik : Module.End ℚ (BipolyPerm ℚ))
            (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) := by
    have heval := hrec P f 1
    have hδ0 :
        (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly (P.eval 0 • (Polynomial.X : ℚ[X]) ^ ik.1.1) ⊗ₜ[ℚ]
            ((Polynomial.X : ℚ[X]) ^ ik.1.2 * f))
          ((δ' ik : Module.End ℚ ℚ) (1 : ℚ))) = 0 := by
      simp only [TauCeti.derivationLieAlgebra.apply_one_eq_zero, TensorDialgebra.tmul_zero,
        finsum_zero]
    have hsupp : Function.support (fun ik : (ℕ × ℕ) × I ↦
        TensorDialgebra.tmul (R := ℚ)
          ((dcap ik : Module.End ℚ (BipolyPerm ℚ))
            (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
          (1 * u ik.2)) ⊆ (s : Set ((ℕ × ℕ) × I)) := by
      intro ik hik
      rw [Finset.mem_coe]
      rcases hp with hpx | hpy
      · rw [hpx] at hik
        refine Finset.mem_union_left _ ((hdcap_supp x).mem_toFinset.mpr fun h0 ↦ hik ?_)
        simp only [h0, TensorDialgebra.zero_tmul]
      · rw [Set.mem_singleton_iff] at hpy
        rw [hpy] at hik
        refine Finset.mem_union_right _ ((hdcap_supp y).mem_toFinset.mpr fun h0 ↦ hik ?_)
        simp only [h0, TensorDialgebra.zero_tmul]
    rw [ratEvalDideriv_tmul, hδ0, zero_add, finsum_eq_sum_of_support_subset _ hsupp] at heval
    have hc := congrArg (TensorDialgebra.coordRight (Module.Basis.singleton Unit ℚ) ()) heval
    rw [TensorDialgebra.coordRight_tmul, Module.Basis.singleton_repr, one_smul, map_sum] at hc
    rw [hc]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    rw [TensorDialgebra.coordRight_tmul, Module.Basis.singleton_repr, one_mul]
  have hx_eq := extract Polynomial.X 1 (Or.inl rfl)
  have hy_eq := extract 1 Polynomial.X (Or.inr rfl)
  have hx_mul_y : x * y = 0 := by
    simp only [x, y, Algebra.TensorProduct.tmul_mul_tmul, PermPolynomial.ofPoly_X_mul,
      TensorProduct.zero_tmul]
  have hsum_zero :
      PermPolynomial.ratTensorEvalLeftDeriv x * y +
        PermPolynomial.ratTensorEvalLeftDeriv y * x = 0 := by
    rw [hx_eq, hy_eq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ik _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, ← smul_add,
      ← (mem_rightDerivationSubmodule.mp (dcap ik).2 x y), hx_mul_y, map_zero, smul_zero]
  have hLx : PermPolynomial.ratTensorEvalLeftDeriv x = 0 := by
    simp only [x, PermPolynomial.ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply,
      Polynomial.eval_X, zero_smul]
  have hLy : PermPolynomial.ratTensorEvalLeftDeriv y = diderBipolyOne ℚ := by
    simp only [y, PermPolynomial.ratTensorEvalLeftDeriv_tmul, LinearEquiv.symm_apply_apply,
      Polynomial.eval_one, one_smul, Polynomial.derivative_X, diderBipolyOne_def]
  rw [hLx, zero_mul, zero_add, hLy, isLeftUnit_diderBipolyOne] at hsum_zero
  have hcoord := congrArg (fun z ↦ (diderBipolyBasis ℚ).repr z (1, 0)) hsum_zero
  simp only [x, diderBipolyBasis_repr_tmul, AddMonoidAlgebra.coeff_one_zero,
    LinearEquiv.symm_apply_apply, Polynomial.coeff_X_one, mul_one, map_zero,
    Finsupp.zero_apply] at hcoord
  exact one_ne_zero hcoord

/-- Infinite-dimensional operator-finiteness counterexample over `A = MvPolynomial ℕ ℚ` for
`(ℕ × ℕ) × I`-indexed diderivation decompositions: referencing `dider_infDim_not_uniformFinite`,
for every `ℚ`-basis `u` of `MvPolynomial ℕ ℚ`, no operator-level finitely supported algebra
derivation family `δ'` satisfies the decomposition formula even when `dcap` takes values in
`leftDerivationSubmodule ℚ (BipolyPerm ℚ)`. -/
theorem erratum_thm33_infDim_counterexample :
    ∃ δ : Dialgebra.diderivationSubmodule ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)),
      ∀ {I : Type*} (u : Module.Basis I ℚ (MvPolynomial ℕ ℚ)),
        ¬ ∃ (δ' : (ℕ × ℕ) × I → TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ))
          (dcap : (ℕ × ℕ) × I → leftDerivationSubmodule ℚ (BipolyPerm ℚ))
          (s₁ : Finset ((ℕ × ℕ) × I)),
          (∀ ik ∉ s₁, δ' ik = 0) ∧
          (∀ p : BipolyPerm ℚ,
            Function.HasFiniteSupport (fun ik ↦ (dcap ik : Module.End ℚ (BipolyPerm ℚ)) p)) ∧
          ∀ (P f : ℚ[X]) (g : MvPolynomial ℕ ℚ),
            (δ : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
                (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) g) =
              (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
                (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ ik.1.1) ⊗ₜ[ℚ]
                  (Polynomial.X ^ ik.1.2 * f))
                ((δ' ik : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) +
              (∑ᶠ ik : (ℕ × ℕ) × I, TensorDialgebra.tmul
                ((dcap ik : Module.End ℚ (BipolyPerm ℚ))
                  (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
                (g * u ik.2)) := by
  classical
  obtain ⟨δ, hδ⟩ := dider_infDim_not_uniformFinite
  refine ⟨δ, fun {I} u ⟨δ', dcap, s₁, hδ'_zero, hdcap_supp, hrec⟩ ↦ ?_⟩
  let sN : Finset (ℕ × ℕ) := s₁.image Prod.fst
  let sI : Finset I := s₁.image Prod.snd
  let δ'₀ : ℕ × ℕ → TauCeti.derivationLieAlgebra ℚ (MvPolynomial ℕ ℚ) :=
    fun i ↦ ∑ k ∈ sI, δ' (i, k)
  have hdcap_slice : ∀ (k : I) (p : BipolyPerm ℚ),
      Function.HasFiniteSupport
        (fun i : ℕ × ℕ ↦ (dcap (i, k) : Module.End ℚ (BipolyPerm ℚ)) p) :=
    fun k p ↦ (hdcap_supp p).preimage fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  let dcap₀Map : I → Module.End ℚ (BipolyPerm ℚ) := fun l ↦
    { toFun := fun p ↦ ∑ᶠ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) p
      map_add' := fun p q ↦ by
        simp only [map_add]
        exact finsum_add_distrib (hdcap_slice l p) (hdcap_slice l q)
      map_smul' := fun r p ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact (smul_finsum' r (hdcap_slice l p)).symm }
  have hdcap₀_mem : ∀ l, dcap₀Map l ∈ leftDerivationSubmodule ℚ (BipolyPerm ℚ) := by
    intro l
    rw [mem_leftDerivationSubmodule]
    intro p q
    let t := (hdcap_slice l (p * q)).toFinset ∪
      (hdcap_slice l p).toFinset ∪ (hdcap_slice l q).toFinset
    have htpq : Function.support (fun i : ℕ × ℕ ↦
        (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) (p * q)) ⊆ (t : Set (ℕ × ℕ)) :=
      fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        ((hdcap_slice l (p * q)).mem_toFinset.mpr hi)))
    have htp : Function.support (fun i : ℕ × ℕ ↦
        (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) p) ⊆ (t : Set (ℕ × ℕ)) :=
      fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        ((hdcap_slice l p).mem_toFinset.mpr hi)))
    have htq : Function.support (fun i : ℕ × ℕ ↦
        (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) q) ⊆ (t : Set (ℕ × ℕ)) :=
      fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_union_right _
        ((hdcap_slice l q).mem_toFinset.mpr hi))
    change (∑ᶠ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ _) (p * q)) =
      p * (∑ᶠ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ _) q) +
        q * (∑ᶠ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ _) p)
    rw [finsum_eq_sum_of_support_subset _ htpq, finsum_eq_sum_of_support_subset _ htq,
      finsum_eq_sum_of_support_subset _ htp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mem_leftDerivationSubmodule.mp (dcap (i, l)).2 p q
  let dcap₀ : I → leftDerivationSubmodule ℚ (BipolyPerm ℚ) :=
    fun l ↦ ⟨dcap₀Map l, hdcap₀_mem l⟩
  have hδ'₀_zero : ∀ i ∉ sN, δ'₀ i = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun k _ ↦ hδ'_zero (i, k) fun hmem ↦ ?_
    exact hi (Finset.mem_image.mpr ⟨(i, k), hmem, rfl⟩)
  have hδ'₀_supp : ∀ g : MvPolynomial ℕ ℚ,
      Function.HasFiniteSupport (fun i ↦ (δ'₀ i : Module.End ℚ (MvPolynomial ℕ ℚ)) g) := by
    intro g
    refine sN.finite_toSet.subset fun i hi ↦ ?_
    by_contra hns
    simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hi hns
    exact hi (by simp only [hδ'₀_zero i hns, ZeroMemClass.coe_zero, LinearMap.zero_apply])
  have hrec₀ : ∀ (P f : ℚ[X]) (g : MvPolynomial ℕ ℚ),
      (δ : Module.End ℚ (BipolyDialg ℚ (MvPolynomial ℕ ℚ)))
          (TensorDialgebra.tmul (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f) g) =
        (∑ᶠ i : ℕ × ℕ, TensorDialgebra.tmul
          (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
            (Polynomial.X ^ i.2 * f))
          ((δ'₀ i : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) +
        (∑ᶠ l : I, TensorDialgebra.tmul
          ((dcap₀ l : Module.End ℚ (BipolyPerm ℚ))
            (PermPolynomial.ofPoly P ⊗ₜ[ℚ] f))
          (g * u l)) := by
    intro P f g
    rw [hrec P f g]
    congr 1
    · have hsupp₁ : Function.support (fun ik : (ℕ × ℕ) × I ↦ TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly (P.eval 0 • (Polynomial.X : ℚ[X]) ^ ik.1.1) ⊗ₜ[ℚ]
            ((Polynomial.X : ℚ[X]) ^ ik.1.2 * f))
          ((δ' ik : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) ⊆
          ((sN ×ˢ sI : Finset _) : Set _) := by
        rintro ⟨i, k⟩ hik
        by_contra hmem
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_product] at hik hmem
        have hnot : (i, k) ∉ s₁ := fun h ↦
          hmem ⟨Finset.mem_image.mpr ⟨(i, k), h, rfl⟩, Finset.mem_image.mpr ⟨(i, k), h, rfl⟩⟩
        exact hik (by simp only [hδ'_zero (i, k) hnot, ZeroMemClass.coe_zero,
          LinearMap.zero_apply, TensorDialgebra.tmul_zero])
      have hsupp₂ : Function.support (fun i : ℕ × ℕ ↦ TensorDialgebra.tmul (R := ℚ)
          (PermPolynomial.ofPoly (P.eval 0 • (Polynomial.X : ℚ[X]) ^ i.1) ⊗ₜ[ℚ]
            ((Polynomial.X : ℚ[X]) ^ i.2 * f))
          ((δ'₀ i : Module.End ℚ (MvPolynomial ℕ ℚ)) g)) ⊆ (sN : Set (ℕ × ℕ)) := by
        intro i hi
        by_contra hmem
        simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hi hmem
        exact hi (by simp only [hδ'₀_zero i hmem, ZeroMemClass.coe_zero,
          LinearMap.zero_apply, TensorDialgebra.tmul_zero])
      rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let tmulLeft : MvPolynomial ℕ ℚ →+ BipolyDialg ℚ (MvPolynomial ℕ ℚ) :=
        (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
          TensorProduct.mk ℚ (BipolyPerm ℚ) (MvPolynomial ℕ ℚ)
            (PermPolynomial.ofPoly (P.eval 0 • Polynomial.X ^ i.1) ⊗ₜ[ℚ]
              (Polynomial.X ^ i.2 * f))).toAddMonoidHom
      change _ = tmulLeft ((δ'₀ i : Module.End ℚ (MvPolynomial ℕ ℚ)) g)
      have hcoe : (δ'₀ i : Module.End ℚ (MvPolynomial ℕ ℚ)) g =
          ∑ k ∈ sI, (δ' (i, k) : Module.End ℚ (MvPolynomial ℕ ℚ)) g := by
        dsimp only [δ'₀]
        clear hsupp₁ hsupp₂
        induction sI using Finset.induction_on with
        | empty => simp
        | @insert k t hk ih =>
          rw [Finset.sum_insert hk, AddMemClass.coe_add, LinearMap.add_apply, ih,
            Finset.sum_insert hk]
      rw [hcoe, map_sum]
      rfl
    · let p : BipolyPerm ℚ := PermPolynomial.ofPoly P ⊗ₜ[ℚ] f
      let S := (hdcap_supp p).toFinset
      let SN := S.image Prod.fst
      let SI := S.image Prod.snd
      have hsupp₁ : Function.support (fun ik : (ℕ × ℕ) × I ↦ TensorDialgebra.tmul (R := ℚ)
          ((dcap ik : Module.End ℚ (BipolyPerm ℚ)) p) (g * u ik.2)) ⊆
          ((SN ×ˢ SI : Finset _) : Set _) := by
        rintro ⟨i, k⟩ hik
        by_contra hmem
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_product] at hik hmem
        have hnot : (i, k) ∉ S := fun h ↦
          hmem ⟨Finset.mem_image.mpr ⟨(i, k), h, rfl⟩, Finset.mem_image.mpr ⟨(i, k), h, rfl⟩⟩
        have h0 : (dcap (i, k) : Module.End ℚ (BipolyPerm ℚ)) p = 0 :=
          not_not.mp fun hne ↦ hnot ((hdcap_supp p).mem_toFinset.mpr hne)
        exact hik (by simp only [h0, TensorDialgebra.zero_tmul])
      have hsupp₂ : Function.support (fun l : I ↦ TensorDialgebra.tmul (R := ℚ)
          ((dcap₀ l : Module.End ℚ (BipolyPerm ℚ)) p) (g * u l)) ⊆ (SI : Set I) := by
        intro l hl
        by_contra hmem
        simp only [Function.mem_support, ne_eq, Finset.mem_coe] at hl hmem
        have h0 : (dcap₀ l : Module.End ℚ (BipolyPerm ℚ)) p = 0 := by
          suffices hvan : ∀ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) p = 0 by
            change ∑ᶠ i : ℕ × ℕ, (dcap (i, l) : Module.End ℚ (BipolyPerm ℚ)) p = 0
            simp only [hvan, finsum_zero]
          intro i
          have hnot : (i, l) ∉ S := fun h ↦ hmem (Finset.mem_image.mpr ⟨(i, l), h, rfl⟩)
          exact not_not.mp fun hne ↦ hnot ((hdcap_supp p).mem_toFinset.mpr hne)
        exact hl (by simp only [h0, TensorDialgebra.zero_tmul])
      rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂,
        Finset.sum_product_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hslice_supp : Function.support (fun i : ℕ × ℕ ↦
          (dcap (i, k) : Module.End ℚ (BipolyPerm ℚ)) p) ⊆ (SN : Set (ℕ × ℕ)) := by
        intro i hi
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(i, k), (hdcap_supp p).mem_toFinset.mpr hi, rfl⟩)
      have hdcap_eq : (dcap₀ k : Module.End ℚ (BipolyPerm ℚ)) p =
          ∑ i ∈ SN, (dcap (i, k) : Module.End ℚ (BipolyPerm ℚ)) p := by
        change (∑ᶠ i : ℕ × ℕ, (dcap (i, k) : Module.End ℚ (BipolyPerm ℚ)) p) = _
        exact finsum_eq_sum_of_support_subset _ hslice_supp
      let tmulRight : BipolyPerm ℚ →+ BipolyDialg ℚ (MvPolynomial ℕ ℚ) :=
        (TensorDialgebra.ofTensor.toLinearMap ∘ₗ
          (TensorProduct.mk ℚ (BipolyPerm ℚ) (MvPolynomial ℕ ℚ)).flip (g * u k)).toAddMonoidHom
      rw [hdcap_eq]
      exact (map_sum tmulRight (fun i ↦ (dcap (i, k) : Module.End ℚ _) p) SN).symm
  exact (hδ u δ'₀ dcap₀ hδ'₀_supp hrec₀).2 ⟨sN, hδ'₀_zero⟩

end Theorem33Counterexamples

end

end Papers.arxiv_2510_23613
