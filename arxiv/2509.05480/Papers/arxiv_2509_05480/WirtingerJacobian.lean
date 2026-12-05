module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.SeveralComplexVariables.Rado
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Block-Matrix Complex Linearity, Complex Jacobians, and Radó's Theorem

This module formalizes under standard Lean axioms the block-matrix characterization of
`(anti)ℂ`-linearity, complex Jacobian matrices, setwise antiholomorphicity, and multivariate
Radó's theorem from `arXiv:2509.05480`:

1. **Block-matrix characterization of `(anti)ℂ`-linearity**: With respect to the standard
   `(Fin n ⊕ Fin n)`-indexed real coordinate basis `stdBlockRealBasis n` of `Fin n → ℂ`
   (`inl k ↦ e_k`, `inr k ↦ i e_k`) and the `2n × 2n` block almost-complex matrix
   `stdComplexBlockMatrix n = [[0, -I], [I, 0]]`, an `ℝ`-linear endomorphism (or isomorphism) `T`
   of `Fin n → ℂ` is `ℂ`-linear iff `[T][J] = [J][T]`, and conjugate-`ℂ`-linear iff
   `[T][J] = -[J][T]`.
2. **Complex Jacobian matrices and antiholomorphicity**: The `m × n` holomorphic and
   antiholomorphic Jacobian matrices `holomorphicJacobianMatrix F p` (`F_z(p)`) and
   `antiholomorphicJacobianMatrix F p` (`F_{\bar z}(p)`), their exact characterizations via
   `TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`, and `(anti)ℂ`-linearity of
   `fderiv ℝ`, and the setwise antiholomorphicity predicate `IsAntiholomorphicOn`.
3. **Radó's theorem on coordinate domains**: `rado_differentiableOn` on open sets
   `D ⊆ (Fin n → ℂ)` into `Fin m → ℂ`.

## Main declarations

* `Papers.arxiv_2509_05480.stdComplexBlockMatrix`,
  `Papers.arxiv_2509_05480.stdBlockRealBasis`,
  `Papers.arxiv_2509_05480.map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix`,
  `Papers.arxiv_2509_05480.map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix`:
  block-matrix commutation and anticommutation criteria `[T][J] = ±[J][T]` for `ℂ`-linearity and
  conjugate-`ℂ`-linearity.
* `Papers.arxiv_2509_05480.holomorphicJacobianMatrix`,
  `Papers.arxiv_2509_05480.antiholomorphicJacobianMatrix`,
  `Papers.arxiv_2509_05480.IsAntiholomorphicOn`: complex Jacobian matrices
  `F_z(p), F_{\bar z}(p)` and setwise antiholomorphic maps.
* `Papers.arxiv_2509_05480.rado_differentiableOn`: multivariate Radó theorem on
  `D ⊆ (Fin n → ℂ)` into `Fin m → ℂ`.

## Source correspondence

In `main.tex` (`arXiv:2509.05480`):

* Section 2.1 (`[T][J] = ±[J][T]`, lines 204–210): `stdComplexBlockMatrix`,
  `stdBlockRealBasis`, `map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix`,
  `map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix`,
  `equiv_map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix`,
  `equiv_map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix`.
* Section 3 (`\label{8}`, lines 286–288): `rado_differentiableOn`.
* Section 3 (`F_z(p), F_{\bar z}(p)`, lines 291–300): `holomorphicJacobianMatrix`,
  `antiholomorphicJacobianMatrix`,
  `antiholomorphicJacobianMatrix_eq_zero_iff_conjWirtingerDeriv_eq_zero`,
  `antiholomorphicJacobianMatrix_eq_zero_iff_fderiv_smul`,
  `holomorphicJacobianMatrix_eq_zero_iff_wirtingerDeriv_eq_zero`,
  `holomorphicJacobianMatrix_eq_zero_iff_fderiv_conj_smul`, `IsAntiholomorphicOn`.

## Formalization Notes

None.
-/

public section

open Complex Set
open scoped ComplexConjugate

namespace Papers.arxiv_2509_05480

/-! ### Part 1: Block-matrix characterization `[T][J] = ±[J][T]` of `(anti)ℂ`-linearity -/

section BlockMatrix

/-- The standard `2n × 2n` real almost-complex block matrix `[[0, -I], [I, 0]]` representing
multiplication by `Complex.I` on `Fin n → ℂ` in the block real coordinate basis
`(e_k, i e_k)`. -/
def stdComplexBlockMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem stdComplexBlockMatrix_def (n : ℕ) :
    stdComplexBlockMatrix n = Matrix.fromBlocks 0 (-1) 1 0 := by
  rfl

@[simp, grind =]
theorem stdComplexBlockMatrix_inl_inl (n : ℕ) (j k : Fin n) :
    stdComplexBlockMatrix n (Sum.inl j) (Sum.inl k) = 0 := by
  rfl

@[simp, grind =]
theorem stdComplexBlockMatrix_inl_inr (n : ℕ) (j k : Fin n) :
    stdComplexBlockMatrix n (Sum.inl j) (Sum.inr k) = -(1 : Matrix (Fin n) (Fin n) ℝ) j k := by
  rfl

@[simp, grind =]
theorem stdComplexBlockMatrix_inr_inl (n : ℕ) (j k : Fin n) :
    stdComplexBlockMatrix n (Sum.inr j) (Sum.inl k) = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
  rfl

@[simp, grind =]
theorem stdComplexBlockMatrix_inr_inr (n : ℕ) (j k : Fin n) :
    stdComplexBlockMatrix n (Sum.inr j) (Sum.inr k) = 0 := by
  rfl

/-- The standard block almost-complex matrix squares to `-1`. -/
@[simp]
theorem stdComplexBlockMatrix_mul_self (n : ℕ) :
    stdComplexBlockMatrix n * stdComplexBlockMatrix n = -1 := by
  rw [stdComplexBlockMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.mul_one, neg_zero]
  rw [show (-1 : Matrix (Fin n) (Fin n) ℝ) = -(1 : Matrix (Fin n) (Fin n) ℝ) from rfl]
  rw [show (0 : Matrix (Fin n) (Fin n) ℝ) = -(0 : Matrix (Fin n) (Fin n) ℝ) from
    neg_zero.symm]
  rw [← Matrix.fromBlocks_neg, Matrix.fromBlocks_one]

/-- The canonical real basis of `Fin n → ℂ` indexed by `Fin n ⊕ Fin n`, sending `Sum.inl k`
to the real unit vector `Pi.single k 1` and `Sum.inr k` to the imaginary unit vector
`Pi.single k Complex.I`. -/
noncomputable def stdBlockRealBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (Fin n → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ Sum.elim (fun k ↦ (z k).re) (fun k ↦ (z k).im)
      invFun := fun c k ↦ ⟨c (Sum.inl k), c (Sum.inr k)⟩
      left_inv := fun z ↦ funext fun k ↦ Complex.eta (z k)
      right_inv := fun c ↦ funext fun s ↦ by cases s <;> rfl
      map_add' := fun z w ↦ funext fun s ↦ by cases s <;> simp
      map_smul' := fun r z ↦ funext fun s ↦ by cases s <;> simp }

@[simp, grind =]
theorem stdBlockRealBasis_repr_inl (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    (stdBlockRealBasis n).repr z (Sum.inl k) = (z k).re := by
  rfl

@[simp, grind =]
theorem stdBlockRealBasis_repr_inr (n : ℕ) (z : Fin n → ℂ) (k : Fin n) :
    (stdBlockRealBasis n).repr z (Sum.inr k) = (z k).im := by
  rfl

@[simp, grind =]
theorem stdBlockRealBasis_inl (n : ℕ) (k : Fin n) :
    stdBlockRealBasis n (Sum.inl k) = Pi.single k 1 := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    apply Complex.ext <;> simp [stdBlockRealBasis]
  · apply Complex.ext <;> simp [stdBlockRealBasis, hjk]

@[simp, grind =]
theorem stdBlockRealBasis_inr (n : ℕ) (k : Fin n) :
    stdBlockRealBasis n (Sum.inr k) = Pi.single k I := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    apply Complex.ext <;> simp [stdBlockRealBasis]
  · apply Complex.ext <;> simp [stdBlockRealBasis, hjk]

/-- In the canonical block real basis `stdBlockRealBasis n`, multiplication by `Complex.I` has
matrix `stdComplexBlockMatrix n = [[0, -I], [I, 0]]`. -/
@[simp]
theorem toMatrix_stdBlockRealBasis_smulI (n : ℕ) :
    LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n)
        (DistribSMul.toLinearMap ℝ (Fin n → ℂ) I) =
      stdComplexBlockMatrix n := by
  ext (j | j) (k | k)
  · by_cases hjk : j = k <;> simp [LinearMap.toMatrix_apply, hjk]
  · by_cases hjk : j = k <;> simp [LinearMap.toMatrix_apply, hjk]
  · by_cases hjk : j = k <;> simp [LinearMap.toMatrix_apply, hjk]
  · by_cases hjk : j = k <;> simp [LinearMap.toMatrix_apply, hjk]

/-- A real-linear map between complex modules commutes with all complex scalars iff it commutes
with multiplication by `Complex.I`. -/
theorem map_complex_smul_iff_map_I_smul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℝ] W) :
    (∀ (c : ℂ) (v : V), T (c • v) = c • T v) ↔ ∀ v : V, T (I • v) = I • T v := by
  refine ⟨fun h v ↦ h I v, fun h c v ↦ ?_⟩
  rw [← re_smul_add_im_smul c v, map_add, map_smul, map_smul, h v, re_smul_add_im_smul]

/-- A real-linear map between complex modules is conjugate-linear iff it anti-intertwines
multiplication by `Complex.I`. -/
theorem map_complex_conj_smul_iff_map_I_smul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℝ] W) :
    (∀ (c : ℂ) (v : V), T (c • v) = conj c • T v) ↔ ∀ v : V, T (I • v) = -(I • T v) := by
  refine ⟨fun h v ↦ by simpa [conj_I, neg_smul] using h I v, fun h c v ↦ ?_⟩
  rw [← re_smul_add_im_smul c v, ← re_smul_add_im_smul (conj c) (T v), map_add, map_smul,
    map_smul, h v, conj_re, conj_im, smul_neg, neg_smul]

/-- **Block-matrix criterion for `ℂ`-linearity**: an `ℝ`-linear map
`T : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)` is `ℂ`-linear iff its matrix in `stdBlockRealBasis n`
commutes with `stdComplexBlockMatrix n`. -/
theorem map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix {n : ℕ}
    (T : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) :
    (∀ (c : ℂ) (z : Fin n → ℂ), T (c • z) = c • T z) ↔
      LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T *
          stdComplexBlockMatrix n =
        stdComplexBlockMatrix n *
          LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T := by
  let J : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := DistribSMul.toLinearMap ℝ (Fin n → ℂ) I
  rw [map_complex_smul_iff_map_I_smul]
  have hlin : (∀ z : Fin n → ℂ, T (I • z) = I • T z) ↔ T ∘ₗ J = J ∘ₗ T :=
    (LinearMap.ext_iff (f := T ∘ₗ J) (g := J ∘ₗ T)).symm
  rw [hlin, ← (LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n)).injective.eq_iff,
    LinearMap.toMatrix_comp (stdBlockRealBasis n) (stdBlockRealBasis n) (stdBlockRealBasis n),
    LinearMap.toMatrix_comp (stdBlockRealBasis n) (stdBlockRealBasis n) (stdBlockRealBasis n),
    toMatrix_stdBlockRealBasis_smulI]

/-- **Block-matrix criterion for conjugate-`ℂ`-linearity**: an `ℝ`-linear map
`T : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)` is conjugate-`ℂ`-linear iff its matrix in
`stdBlockRealBasis n` anticommutes with `stdComplexBlockMatrix n`. -/
theorem map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix {n : ℕ}
    (T : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) :
    (∀ (c : ℂ) (z : Fin n → ℂ), T (c • z) = conj c • T z) ↔
      LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T *
          stdComplexBlockMatrix n =
        -(stdComplexBlockMatrix n *
          LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T) := by
  let J : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := DistribSMul.toLinearMap ℝ (Fin n → ℂ) I
  rw [map_complex_conj_smul_iff_map_I_smul]
  have hanti : (∀ z : Fin n → ℂ, T (I • z) = -(I • T z)) ↔ T ∘ₗ J = -(J ∘ₗ T) :=
    (LinearMap.ext_iff (f := T ∘ₗ J) (g := -(J ∘ₗ T))).symm
  rw [hanti, ← (LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n)).injective.eq_iff,
    map_neg,
    LinearMap.toMatrix_comp (stdBlockRealBasis n) (stdBlockRealBasis n) (stdBlockRealBasis n),
    LinearMap.toMatrix_comp (stdBlockRealBasis n) (stdBlockRealBasis n) (stdBlockRealBasis n),
    toMatrix_stdBlockRealBasis_smulI]

/-- **Block-matrix criterion for `ℂ`-linearity of an `ℝ`-linear isomorphism** on
`Fin n → ℂ`. -/
theorem equiv_map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix {n : ℕ}
    (T : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)) :
    (∀ (c : ℂ) (z : Fin n → ℂ), T (c • z) = c • T z) ↔
      LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T.toLinearMap *
          stdComplexBlockMatrix n =
        stdComplexBlockMatrix n *
          LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T.toLinearMap :=
  map_complex_smul_iff_toMatrix_mul_stdComplexBlockMatrix T.toLinearMap

/-- **Block-matrix criterion for conjugate-`ℂ`-linearity of an `ℝ`-linear isomorphism** on
`Fin n → ℂ`. -/
theorem equiv_map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix {n : ℕ}
    (T : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ)) :
    (∀ (c : ℂ) (z : Fin n → ℂ), T (c • z) = conj c • T z) ↔
      LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T.toLinearMap *
          stdComplexBlockMatrix n =
        -(stdComplexBlockMatrix n *
          LinearMap.toMatrix (stdBlockRealBasis n) (stdBlockRealBasis n) T.toLinearMap) :=
  map_complex_conj_smul_iff_toMatrix_mul_stdComplexBlockMatrix T.toLinearMap

end BlockMatrix

/-! ### Part 2: Complex Jacobian matrices `F_z(p), F_{\bar z}(p)` and `IsAntiholomorphicOn` -/

section ComplexJacobian

/-- The `m × n` **holomorphic Jacobian matrix** `F_z(p)` of a map
`F : (Fin n → ℂ) → (Fin m → ℂ)` at `p`, with `(j, k)`-entry `(∂F_j / ∂z_k)(p)`. -/
noncomputable def holomorphicJacobianMatrix {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun j k ↦ TauCeti.wirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1)

theorem holomorphicJacobianMatrix_def {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) :
    holomorphicJacobianMatrix F p =
      Matrix.of fun j k ↦ TauCeti.wirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1) := by
  rfl

@[simp, grind =]
theorem holomorphicJacobianMatrix_apply {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) (j : Fin m) (k : Fin n) :
    holomorphicJacobianMatrix F p j k =
      TauCeti.wirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1) := by
  rfl

/-- The `m × n` **antiholomorphic Jacobian matrix** `F_{\bar z}(p)` of a map
`F : (Fin n → ℂ) → (Fin m → ℂ)` at `p`, with `(j, k)`-entry `(∂F_j / ∂\bar z_k)(p)`. -/
noncomputable def antiholomorphicJacobianMatrix {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun j k ↦ TauCeti.conjWirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1)

theorem antiholomorphicJacobianMatrix_def {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) :
    antiholomorphicJacobianMatrix F p =
      Matrix.of fun j k ↦ TauCeti.conjWirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1) := by
  rfl

@[simp, grind =]
theorem antiholomorphicJacobianMatrix_apply {n m : ℕ}
    (F : (Fin n → ℂ) → (Fin m → ℂ)) (p : Fin n → ℂ) (j : Fin m) (k : Fin n) :
    antiholomorphicJacobianMatrix F p j k =
      TauCeti.conjWirtingerDeriv (fun z ↦ F z j) p (Pi.single k 1) := by
  rfl

private lemma complexAntilinearPart_eq_zero_iff_map_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℝ] F) :
    L.complexAntilinearPart = 0 ↔ ∀ (c : ℂ) (v : E), L (c • v) = c • L v := by
  have hsmul : (∀ (c : ℂ) (v : E), L (c • v) = c • L v) ↔ ∀ v : E, L (I • v) = I • L v :=
    map_complex_smul_iff_map_I_smul L.toLinearMap
  rw [hsmul]
  have hsq : DistribSMul.toLinearMap ℝ F I ∘ₗ DistribSMul.toLinearMap ℝ F I = -LinearMap.id :=
    toLinearMap_I_comp_toLinearMap_I
  have hlin : (∀ v : E, L (I • v) = I • L v) ↔
      TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ E I)
        (DistribSMul.toLinearMap ℝ F I) L.toLinearMap :=
    ⟨fun h ↦ TauCeti.isComplexLinear_of_apply h, fun h v ↦ h.apply v⟩
  rw [hlin, TauCeti.isComplexLinear_iff_complexAntilinearPart_eq_zero hsq]
  constructor
  · intro h
    ext v
    have hv := congrFun L.coe_complexAntilinearPart v
    simpa [hv] using DFunLike.congr_fun h v
  · intro h
    ext v
    have hv := congrFun L.coe_complexAntilinearPart v
    rw [hv]
    simpa using LinearMap.congr_fun h v

private lemma complexLinearPart_eq_zero_iff_map_conj_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℝ] F) :
    L.complexLinearPart = 0 ↔ ∀ (c : ℂ) (v : E), L (c • v) = conj c • L v := by
  have hsmul : (∀ (c : ℂ) (v : E), L (c • v) = conj c • L v) ↔
      ∀ v : E, L (I • v) = -(I • L v) :=
    map_complex_conj_smul_iff_map_I_smul L.toLinearMap
  rw [hsmul]
  have hsq : DistribSMul.toLinearMap ℝ F I ∘ₗ DistribSMul.toLinearMap ℝ F I = -LinearMap.id :=
    toLinearMap_I_comp_toLinearMap_I
  have hanti : (∀ v : E, L (I • v) = -(I • L v)) ↔
      TauCeti.IsComplexAntilinear (DistribSMul.toLinearMap ℝ E I)
        (DistribSMul.toLinearMap ℝ F I) L.toLinearMap :=
    ⟨fun h ↦ TauCeti.isComplexAntilinear_of_apply h, fun h v ↦ h.apply v⟩
  rw [hanti, TauCeti.isComplexAntilinear_iff_complexLinearPart_eq_zero hsq]
  constructor
  · intro h
    ext v
    have hv := congrFun L.coe_complexLinearPart v
    simpa [hv] using DFunLike.congr_fun h v
  · intro h
    ext v
    have hv := congrFun L.coe_complexLinearPart v
    rw [hv]
    simpa using LinearMap.congr_fun h v

/-- The conjugate Wirtinger derivative of `f` at `p` vanishes iff `fderiv ℝ f p` is
`ℂ`-linear. -/
theorem conjWirtingerDeriv_eq_zero_iff_fderiv_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (p : E) :
    TauCeti.conjWirtingerDeriv f p = 0 ↔
      ∀ (c : ℂ) (v : E), fderiv ℝ f p (c • v) = c • fderiv ℝ f p v := by
  rw [TauCeti.conjWirtingerDeriv_eq_complexAntilinearPart]
  exact complexAntilinearPart_eq_zero_iff_map_smul (fderiv ℝ f p)

/-- The holomorphic Wirtinger derivative of `f` at `p` vanishes iff `fderiv ℝ f p` is
conjugate-`ℂ`-linear. -/
theorem wirtingerDeriv_eq_zero_iff_fderiv_conj_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (p : E) :
    TauCeti.wirtingerDeriv f p = 0 ↔
      ∀ (c : ℂ) (v : E), fderiv ℝ f p (c • v) = conj c • fderiv ℝ f p v := by
  rw [TauCeti.wirtingerDeriv_eq_complexLinearPart]
  exact complexLinearPart_eq_zero_iff_map_conj_smul (fderiv ℝ f p)

/-- Postcomposing a real-differentiable map with a continuous `ℂ`-linear map commutes with
`TauCeti.wirtingerDeriv`. -/
theorem wirtingerDeriv_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (φ : F →L[ℂ] G) {f : E → F} {p : E} (hf : DifferentiableAt ℝ f p) :
    TauCeti.wirtingerDeriv (fun z ↦ φ (f z)) p = φ.comp (TauCeti.wirtingerDeriv f p) := by
  have hf' : fderiv ℝ (fun z ↦ φ (f z)) p = (φ.restrictScalars ℝ).comp (fderiv ℝ f p) :=
    ((φ.restrictScalars ℝ).hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  rw [TauCeti.wirtingerDeriv_eq_complexLinearPart, TauCeti.wirtingerDeriv_eq_complexLinearPart,
    hf', ContinuousLinearMap.complexLinearPart_restrictScalars_comp]

/-- Postcomposing a real-differentiable map with a continuous `ℂ`-linear map commutes with
`TauCeti.conjWirtingerDeriv`. -/
theorem conjWirtingerDeriv_clm_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (φ : F →L[ℂ] G) {f : E → F} {p : E} (hf : DifferentiableAt ℝ f p) :
    TauCeti.conjWirtingerDeriv (fun z ↦ φ (f z)) p =
      φ.comp (TauCeti.conjWirtingerDeriv f p) := by
  have hf' : fderiv ℝ (fun z ↦ φ (f z)) p = (φ.restrictScalars ℝ).comp (fderiv ℝ f p) :=
    ((φ.restrictScalars ℝ).hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_eq_complexAntilinearPart,
    TauCeti.conjWirtingerDeriv_eq_complexAntilinearPart, hf',
    ContinuousLinearMap.complexAntilinearPart_restrictScalars_comp]

/-- On `Fin n → ℂ`, a continuous `ℂ`-linear map vanishes iff it vanishes on all coordinate basis
vectors `Pi.single k 1`. -/
theorem clm_pi_eq_zero_iff {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : (Fin n → ℂ) →L[ℂ] W) :
    L = 0 ↔ ∀ k : Fin n, L (Pi.single k 1) = 0 := by
  refine ⟨fun h k ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [L.map_smul, h k]

/-- On `Fin n → ℂ`, a continuous conjugate-`ℂ`-linear map vanishes iff it vanishes on all
coordinate basis vectors `Pi.single k 1`. -/
theorem cslm_pi_eq_zero_iff {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : (Fin n → ℂ) →L⋆[ℂ] W) :
    L = 0 ↔ ∀ k : Fin n, L (Pi.single k 1) = 0 := by
  refine ⟨fun h k ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [L.map_smulₛₗ, h k]

/-- For a real-differentiable map `F : (Fin n → ℂ) → (Fin m → ℂ)` at `p`, the `(j, k)`-entry of
`holomorphicJacobianMatrix F p` is the `j`-th coordinate of
`TauCeti.wirtingerDeriv F p (Pi.single k 1)`. -/
theorem holomorphicJacobianMatrix_apply_eq_wirtingerDeriv {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p)
    (j : Fin m) (k : Fin n) :
    holomorphicJacobianMatrix F p j k = TauCeti.wirtingerDeriv F p (Pi.single k 1) j := by
  have hcomp := wirtingerDeriv_clm_comp (ContinuousLinearMap.proj (R := ℂ) j) hF
  simpa [holomorphicJacobianMatrix_apply] using DFunLike.congr_fun hcomp (Pi.single k 1)

/-- For a real-differentiable map `F : (Fin n → ℂ) → (Fin m → ℂ)` at `p`, the `(j, k)`-entry of
`antiholomorphicJacobianMatrix F p` is the `j`-th coordinate of
`TauCeti.conjWirtingerDeriv F p (Pi.single k 1)`. -/
theorem antiholomorphicJacobianMatrix_apply_eq_conjWirtingerDeriv {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p)
    (j : Fin m) (k : Fin n) :
    antiholomorphicJacobianMatrix F p j k =
      TauCeti.conjWirtingerDeriv F p (Pi.single k 1) j := by
  have hcomp := conjWirtingerDeriv_clm_comp (ContinuousLinearMap.proj (R := ℂ) j) hF
  simpa [antiholomorphicJacobianMatrix_apply] using DFunLike.congr_fun hcomp (Pi.single k 1)

/-- For a map `F : (Fin n → ℂ) → (Fin m → ℂ)` real-differentiable at `p`, the antiholomorphic
Jacobian matrix `F_{\bar z}(p)` vanishes iff `TauCeti.conjWirtingerDeriv F p = 0`. -/
theorem antiholomorphicJacobianMatrix_eq_zero_iff_conjWirtingerDeriv_eq_zero {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p) :
    antiholomorphicJacobianMatrix F p = 0 ↔ TauCeti.conjWirtingerDeriv F p = 0 := by
  rw [← Matrix.ext_iff, cslm_pi_eq_zero_iff]
  refine ⟨fun h k ↦ funext fun j ↦ ?_, fun h j k ↦ ?_⟩
  · have hj : antiholomorphicJacobianMatrix F p j k = 0 := h j k
    rwa [antiholomorphicJacobianMatrix_apply_eq_conjWirtingerDeriv hF j k] at hj
  · rw [antiholomorphicJacobianMatrix_apply_eq_conjWirtingerDeriv hF j k, h k]
    rfl

/-- For a map `F : (Fin n → ℂ) → (Fin m → ℂ)` real-differentiable at `p`, `F_{\bar z}(p) = 0`
iff `fderiv ℝ F p` is `ℂ`-linear. -/
theorem antiholomorphicJacobianMatrix_eq_zero_iff_fderiv_smul {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p) :
    antiholomorphicJacobianMatrix F p = 0 ↔
      ∀ (c : ℂ) (v : Fin n → ℂ), fderiv ℝ F p (c • v) = c • fderiv ℝ F p v :=
  (antiholomorphicJacobianMatrix_eq_zero_iff_conjWirtingerDeriv_eq_zero hF).trans
    (conjWirtingerDeriv_eq_zero_iff_fderiv_smul F p)

/-- For a map `F : (Fin n → ℂ) → (Fin m → ℂ)` real-differentiable at `p`, `F_{\bar z}(p) = 0`
iff `F` is `ℂ`-differentiable at `p`. -/
theorem antiholomorphicJacobianMatrix_eq_zero_iff_differentiableAt {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p) :
    antiholomorphicJacobianMatrix F p = 0 ↔ DifferentiableAt ℂ F p :=
  (antiholomorphicJacobianMatrix_eq_zero_iff_conjWirtingerDeriv_eq_zero hF).trans
    (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hF).symm

/-- For a map `F : (Fin n → ℂ) → (Fin m → ℂ)` real-differentiable at `p`, the holomorphic
Jacobian matrix `F_z(p)` vanishes iff `TauCeti.wirtingerDeriv F p = 0`. -/
theorem holomorphicJacobianMatrix_eq_zero_iff_wirtingerDeriv_eq_zero {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p) :
    holomorphicJacobianMatrix F p = 0 ↔ TauCeti.wirtingerDeriv F p = 0 := by
  rw [← Matrix.ext_iff, clm_pi_eq_zero_iff]
  refine ⟨fun h k ↦ funext fun j ↦ ?_, fun h j k ↦ ?_⟩
  · have hj : holomorphicJacobianMatrix F p j k = 0 := h j k
    rwa [holomorphicJacobianMatrix_apply_eq_wirtingerDeriv hF j k] at hj
  · rw [holomorphicJacobianMatrix_apply_eq_wirtingerDeriv hF j k, h k]
    rfl

/-- For a map `F : (Fin n → ℂ) → (Fin m → ℂ)` real-differentiable at `p`, `F_z(p) = 0` iff
`fderiv ℝ F p` is conjugate-`ℂ`-linear. -/
theorem holomorphicJacobianMatrix_eq_zero_iff_fderiv_conj_smul {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {p : Fin n → ℂ} (hF : DifferentiableAt ℝ F p) :
    holomorphicJacobianMatrix F p = 0 ↔
      ∀ (c : ℂ) (v : Fin n → ℂ), fderiv ℝ F p (c • v) = conj c • fderiv ℝ F p v :=
  (holomorphicJacobianMatrix_eq_zero_iff_wirtingerDeriv_eq_zero hF).trans
    (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul F p)

/-- A map `f : E → F` between complex normed spaces is **antiholomorphic** on `D : Set E` if at
every `p ∈ D` it is real-differentiable within `D` and `fderivWithin ℝ f D p` is
conjugate-`ℂ`-linear. -/
def IsAntiholomorphicOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (D : Set E) : Prop :=
  ∀ p ∈ D, DifferentiableWithinAt ℝ f D p ∧
    ∀ (c : ℂ) (v : E), fderivWithin ℝ f D p (c • v) = conj c • fderivWithin ℝ f D p v

@[simp, grind =]
theorem isAntiholomorphicOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {D : Set E} :
    IsAntiholomorphicOn f D ↔
      ∀ p ∈ D, DifferentiableWithinAt ℝ f D p ∧
        ∀ (c : ℂ) (v : E), fderivWithin ℝ f D p (c • v) = conj c • fderivWithin ℝ f D p v := by
  rfl

/-- On an open set `D ⊆ E`, `f : E → F` is antiholomorphic iff at every `p ∈ D` it is
real-differentiable and its holomorphic Wirtinger derivative vanishes. -/
theorem isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {D : Set E} (hD : IsOpen D) :
    IsAntiholomorphicOn f D ↔
      ∀ p ∈ D, DifferentiableAt ℝ f p ∧ TauCeti.wirtingerDeriv f p = 0 := by
  refine forall₂_congr fun p hp ↦ ?_
  have hDnhds : DifferentiableWithinAt ℝ f D p ↔ DifferentiableAt ℝ f p :=
    ⟨fun h ↦ h.differentiableAt (hD.mem_nhds hp), fun h ↦ h.differentiableWithinAt⟩
  rw [hDnhds, fderivWithin_of_isOpen hD hp, wirtingerDeriv_eq_zero_iff_fderiv_conj_smul]

/-- Coordinatewise conjugation on `Fin m → ℂ` as a continuous `ℝ`-linear equivalence. -/
private noncomputable def piConjCLE (m : ℕ) : (Fin m → ℂ) ≃L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ conjCLE

@[simp]
private lemma coe_piConjCLE (m : ℕ) :
    ⇑(piConjCLE m) = (star : (Fin m → ℂ) → (Fin m → ℂ)) := by
  ext w j
  simp [piConjCLE]

/-- On an open set `D ⊆ E`, a scalar map `f : E → ℂ` is antiholomorphic iff `conj ∘ f` is
`ℂ`-differentiable on `D`. -/
theorem isAntiholomorphicOn_iff_differentiableOn_conj {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {D : Set E} (hD : IsOpen D) :
    IsAntiholomorphicOn f D ↔ DifferentiableOn ℂ (conj ∘ f) D := by
  rw [isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero hD]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hfR, hw⟩ := h p hp
    have hgR : DifferentiableAt ℝ (conj ∘ f) p :=
      conjCLE.differentiableAt.comp p hfR
    have hanti := (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul f p).mp hw
    have hg_fderiv : fderiv ℝ (conj ∘ f) p =
        conjCLE.toContinuousLinearMap.comp (fderiv ℝ f p) :=
      (conjCLE.hasFDerivAt.comp p hfR.hasFDerivAt).fderiv
    have hcw : TauCeti.conjWirtingerDeriv (conj ∘ f) p = 0 := by
      rw [conjWirtingerDeriv_eq_zero_iff_fderiv_smul, hg_fderiv]
      intro c v
      simp [hanti c v]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hgR).mpr
      hcw).differentiableWithinAt
  · have hgC : DifferentiableAt ℂ (conj ∘ f) p := (h p hp).differentiableAt (hD.mem_nhds hp)
    have hf_eq : f = conjCLE ∘ (conj ∘ f) := by
      ext z
      simp
    have hfR : DifferentiableAt ℝ f p := by
      rw [hf_eq]
      exact conjCLE.differentiableAt.comp p (hgC.restrictScalars ℝ)
    have hf_fderiv : fderiv ℝ f p =
        conjCLE.toContinuousLinearMap.comp ((fderiv ℂ (conj ∘ f) p).restrictScalars ℝ) := by
      have h1 := conjCLE.hasFDerivAt.comp p (hgC.hasFDerivAt.restrictScalars ℝ)
      exact (hf_eq.symm ▸ h1).fderiv
    refine ⟨hfR, (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul f p).mpr fun c v ↦ ?_⟩
    simp [hf_fderiv]

/-- On an open set `D ⊆ E`, a tuple-valued map `f : E → (Fin m → ℂ)` is antiholomorphic iff
`star ∘ f` is `ℂ`-differentiable on `D`. -/
theorem isAntiholomorphicOn_pi_iff_differentiableOn_star {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} {f : E → (Fin m → ℂ)} {D : Set E}
    (hD : IsOpen D) :
    IsAntiholomorphicOn f D ↔ DifferentiableOn ℂ (star ∘ f) D := by
  rw [isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero hD]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hfR, hw⟩ := h p hp
    have hstar_eq : star ∘ f = piConjCLE m ∘ f := by
      ext z j
      simp
    have hgR : DifferentiableAt ℝ (star ∘ f) p := by
      rw [hstar_eq]
      exact (piConjCLE m).differentiableAt.comp p hfR
    have hanti := (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul f p).mp hw
    have hg_fderiv : fderiv ℝ (star ∘ f) p =
        (piConjCLE m).toContinuousLinearMap.comp (fderiv ℝ f p) := by
      rw [hstar_eq]
      exact ((piConjCLE m).hasFDerivAt.comp p hfR.hasFDerivAt).fderiv
    have hcw : TauCeti.conjWirtingerDeriv (star ∘ f) p = 0 := by
      rw [conjWirtingerDeriv_eq_zero_iff_fderiv_smul, hg_fderiv]
      intro c v
      ext j
      simp [hanti c v]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hgR).mpr
      hcw).differentiableWithinAt
  · have hgC : DifferentiableAt ℂ (star ∘ f) p := (h p hp).differentiableAt (hD.mem_nhds hp)
    have hf_eq : f = piConjCLE m ∘ (star ∘ f) := by
      ext z j
      simp
    have hfR : DifferentiableAt ℝ f p := by
      rw [hf_eq]
      exact (piConjCLE m).differentiableAt.comp p (hgC.restrictScalars ℝ)
    have hf_fderiv : fderiv ℝ f p =
        (piConjCLE m).toContinuousLinearMap.comp
          ((fderiv ℂ (star ∘ f) p).restrictScalars ℝ) := by
      have h1 := (piConjCLE m).hasFDerivAt.comp p (hgC.hasFDerivAt.restrictScalars ℝ)
      exact (hf_eq.symm ▸ h1).fderiv
    refine ⟨hfR, (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul f p).mpr fun c v ↦ ?_⟩
    ext j
    simp [hf_fderiv]

/-- On an open set `D ⊆ (Fin n → ℂ)`, `F : (Fin n → ℂ) → (Fin m → ℂ)` is antiholomorphic iff
it is real-differentiable at every `p ∈ D` and `holomorphicJacobianMatrix F p = 0`. -/
theorem isAntiholomorphicOn_iff_holomorphicJacobianMatrix_eq_zero {n m : ℕ}
    {F : (Fin n → ℂ) → (Fin m → ℂ)} {D : Set (Fin n → ℂ)} (hD : IsOpen D) :
    IsAntiholomorphicOn F D ↔
      ∀ p ∈ D, DifferentiableAt ℝ F p ∧ holomorphicJacobianMatrix F p = 0 := by
  rw [isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero hD]
  exact forall₂_congr fun p _ ↦ and_congr_right fun hF ↦
    (holomorphicJacobianMatrix_eq_zero_iff_wirtingerDeriv_eq_zero hF).symm

end ComplexJacobian

/-! ### Part 3: Radó's theorem on `D ⊆ (Fin n → ℂ)` into `Fin m → ℂ` -/

/-- **Radó's theorem on coordinate spaces**: if `D ⊆ (Fin n → ℂ)` is open and
`f : (Fin n → ℂ) → (Fin m → ℂ)` is continuous on `D` and `ℂ`-differentiable on
`D \ {z ∈ D | f z = 0}`, then `f` is `ℂ`-differentiable throughout `D`. -/
theorem rado_differentiableOn {n m : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D)
    {f : (Fin n → ℂ) → (Fin m → ℂ)} (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f (D \ {z ∈ D | f z = 0})) :
    DifferentiableOn ℂ f D := by
  have hsub : D \ f ⁻¹' {0} ⊆ D \ {z ∈ D | f z = 0} := by
    intro z hz
    exact ⟨hz.1, fun h0 ↦ hz.2 h0.2⟩
  exact Complex.differentiableOn_pi_of_continuousOn_of_differentiableOn_compl_zero hD hcont
    (hholo.mono hsub)

end Papers.arxiv_2509_05480
