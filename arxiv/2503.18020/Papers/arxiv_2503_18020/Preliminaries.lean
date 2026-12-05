module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Anjali, Akhil Prakash, Amita,
   Prabhat Kumar, "A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear
   Operators", arXiv:2503.18020, https://arxiv.org/abs/2503.18020. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Bicomplex Preliminaries, Idempotent Products, Matrices, and Linear Maps

This module formalizes Section 1 (`Preliminaries and Notations`) of
`arXiv:2503.18020` ("A New Perspective on Eigenvalues and Eigenvectors of Bicomplex Linear
Operators" by Anjali Anjali, Akhil Prakash, Amita, and Prabhat Kumar) on the canonical bicomplex
algebra `Multicomplex ℝ 2` from `PaperLib.Algebra.Multicomplex`.

## Main declarations

- `Papers.arxiv_2503_18020.Bicomplex`, `i₁`, `i₂`, `e₁`, `e₂`: bicomplex space `ℂ₂`, imaginary
  units, and nontrivial idempotents, with `isIdempotentElem_iff`.
- `Papers.arxiv_2503_18020.mkComplex`, `compZ₁`, `compZ₂`, `idemMinus`, `idemPlus`: complex and
  idempotent component decompositions `ξ = z₁ + i₂ z₂ = ξ⁻ e₁ + ξ⁺ e₂`.
- `Papers.arxiv_2503_18020.principalIdeal₁`, `principalIdeal₂`, `IsSingular`, `IsNonSingular`,
  `isSingular_iff_mem_union`: proper principal ideals `I₁`, `I₂` and singular-element
  characterization.
- `Papers.arxiv_2503_18020.BicomplexVec`, `vecMinus`, `vecPlus`, `idemProdVec`,
  `idemProdSubmodule`, `idemProdMat`, `idemProdOp`: Cartesian idempotent products on vectors,
  matrices, and linear maps.
- `Papers.arxiv_2503_18020.L₁`, `L₂`, `finrank_L₁`, `finrank_L₂`, `finrank_bicomplexMatrix`,
  `idemOp`, `idemOpSubspace`, `finrank_idemOpSubspace`, `matrixEquivIdemOp`,
  `matrixEquivIdemOp_apply`: spaces of `ℂ₁`-linear maps, bicomplex matrix representations, and
  `L₁^{nm} ×_e L₁^{nm}`.
- `Papers.arxiv_2503_18020.idemOp_add`, `idemOp_smul`, `ker_idemOp`, `range_idemOp`: linearity,
  kernel, and image of `T = e₁ T₁ + e₂ T₂`.

## Source correspondence

- Section 1 (`Preliminaries and Notations`, `arXiv:2503.18020`):
  - Principal ideals `I₁`, `I₂` and Theorem `\label{price.1}`: `principalIdeal₁`,
    `principalIdeal₂`, `isSingular_iff_mem_union`.
  - Cartesian idempotent products: `idemProdVec`, `idemProdMat`, `mem_idemProdMat_iff`,
    `idemProdOp`,
    `finrank_L₁`, `finrank_L₂`.
  - Definition `\label{matrix def}`: `finrank_bicomplexMatrix`, `matMinus`, `matPlus`,
    `mat_idem_decomp`.
  - Definition `\label{defid}`: `idemOp`,
    `idemOpSubspace`, `finrank_idemOpSubspace`, `matrixEquivIdemOp`, `matrixEquivIdemOp_apply`.
  - Proposition `\label{Proposition1}`: `idemOp_add`, `idemOp_smul`.
  - Theorem `\label{Kernel}`: `ker_idemOp`, `range_idemOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_18020

/-- The bicomplex algebra `ℂ₂`, realized as `Multicomplex ℝ 2`. -/
abbrev Bicomplex : Type := Multicomplex ℝ 2

/-- The first principal imaginary unit `i₁` of `ℂ₂`. -/
noncomputable def i₁ : Bicomplex := Multicomplex.unit ℝ 2 0

/-- The second principal imaginary unit `i₂` of `ℂ₂`. -/
noncomputable def i₂ : Bicomplex := Multicomplex.unit ℝ 2 1

/-- The first nontrivial idempotent `e₁ = (1 + i₁ i₂) / 2` in `ℂ₂`. -/
noncomputable def e₁ : Bicomplex := Multicomplex.stdGamma ℝ 0

/-- The second nontrivial idempotent `e₂ = (1 - i₁ i₂) / 2` in `ℂ₂`. -/
noncomputable def e₂ : Bicomplex := Multicomplex.stdGammaConj ℝ 0

/-- The complex-component embedding `ℂ →ₐ[ℂ] ℂ₂`, identifying `ℂ₁` inside `ℂ₂`. -/
noncomputable def embedComplex : ℂ →ₐ[ℂ] Bicomplex := Algebra.ofId ℂ Bicomplex

/-- Evaluation of `embedComplex` equals `algebraMap ℂ Bicomplex`. -/
@[simp]
theorem embedComplex_apply (z : ℂ) : embedComplex z = algebraMap ℂ Bicomplex z :=
  rfl

/-- `embedComplex Complex.I = i₁`. -/
theorem embedComplex_I : embedComplex Complex.I = i₁ := by
  change Multicomplex.complexToMulticomplex 1 Complex.I = Multicomplex.unit ℝ 2 0
  exact Multicomplex.complexToMulticomplex_I 1

/-- `i₁ ^ 2 = -1`. -/
@[simp]
theorem i₁_sq : i₁ ^ 2 = -1 :=
  Multicomplex.unit_sq 2 0

/-- `i₂ ^ 2 = -1`. -/
@[simp]
theorem i₂_sq : i₂ ^ 2 = -1 :=
  Multicomplex.unit_sq 2 1

/-- `i₁ * i₂ = i₂ * i₁`. -/
theorem i₁_mul_i₂ : i₁ * i₂ = i₂ * i₁ :=
  mul_comm i₁ i₂

/-- Explicit formula `e₁ = (1 / 2 : ℝ) • (1 + i₁ * i₂)`. -/
theorem e₁_def : e₁ = (2 : ℝ)⁻¹ • (1 + i₁ * i₂) := by
  change Multicomplex.stdGamma ℝ 0 = _
  rw [Multicomplex.stdGamma_def]
  rfl

/-- Explicit formula `e₂ = (1 / 2 : ℝ) • (1 - i₁ * i₂)`. -/
theorem e₂_def : e₂ = (2 : ℝ)⁻¹ • (1 - i₁ * i₂) := by
  change Multicomplex.stdGammaConj ℝ 0 = _
  rw [Multicomplex.stdGammaConj_def]
  rfl

/-- `e₁ = Multicomplex.canonIdem ℝ 1 0`. -/
theorem e₁_eq_canonIdem : e₁ = Multicomplex.canonIdem ℝ 1 0 := by
  have hidx : (0 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) := rfl
  rw [hidx, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_zero, map_one, one_mul]
  rfl

/-- `e₂ = Multicomplex.canonIdem ℝ 1 1`. -/
theorem e₂_eq_canonIdem : e₂ = Multicomplex.canonIdem ℝ 1 1 := by
  have hidx : (1 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) := rfl
  rw [hidx, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_zero, map_one, one_mul]
  rfl

/-- `e₁ + e₂ = 1`. -/
@[simp]
theorem e₁_add_e₂ : e₁ + e₂ = 1 :=
  Multicomplex.stdGamma_add_stdGammaConj 0

/-- `e₁ * e₂ = 0`. -/
@[simp]
theorem e₁_mul_e₂ : e₁ * e₂ = 0 :=
  Multicomplex.stdGamma_mul_stdGammaConj 0

/-- `e₂ * e₁ = 0`. -/
@[simp]
theorem e₂_mul_e₁ : e₂ * e₁ = 0 :=
  Multicomplex.stdGammaConj_mul_stdGamma 0

/-- `e₁ * e₁ = e₁`. -/
@[simp]
theorem e₁_mul_self : e₁ * e₁ = e₁ :=
  Multicomplex.stdGamma_mul_self 0

/-- `e₂ * e₂ = e₂`. -/
@[simp]
theorem e₂_mul_self : e₂ * e₂ = e₂ :=
  Multicomplex.stdGammaConj_mul_self 0

/-- `e₁ ^ 2 = e₁`. -/
@[simp]
theorem e₁_sq : e₁ ^ 2 = e₁ := by
  rw [sq, e₁_mul_self]

/-- `e₂ ^ 2 = e₂`. -/
@[simp]
theorem e₂_sq : e₂ ^ 2 = e₂ := by
  rw [sq, e₂_mul_self]

/-- `e₁ ≠ 0`. -/
theorem e₁_ne_zero : e₁ ≠ 0 := by
  rw [e₁_eq_canonIdem]
  exact Multicomplex.canonIdem_ne_zero 1 0

/-- `e₂ ≠ 0`. -/
theorem e₂_ne_zero : e₂ ≠ 0 := by
  rw [e₂_eq_canonIdem]
  exact Multicomplex.canonIdem_ne_zero 1 1

/-- `e₁ ≠ e₂`. -/
theorem e₁_ne_e₂ : e₁ ≠ e₂ := by
  rw [e₁_eq_canonIdem, e₂_eq_canonIdem]
  exact (Multicomplex.canonIdem_injective (R := ℝ) 1).ne (by decide)

section IdempotentComponents

/-- The first idempotent component `ξ⁻ = projℂ 1 0 ξ` of a bicomplex number `ξ`. -/
noncomputable def idemMinus : Bicomplex →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 0

/-- The second idempotent component `ξ⁺ = projℂ 1 1 ξ` of a bicomplex number `ξ`. -/
noncomputable def idemPlus : Bicomplex →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 1

/-- Evaluation of `idemMinus` on `e₁`. -/
@[simp]
theorem idemMinus_e₁ : idemMinus e₁ = 1 := by
  rw [idemMinus, e₁_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- Evaluation of `idemMinus` on `e₂`. -/
@[simp]
theorem idemMinus_e₂ : idemMinus e₂ = 0 := by
  rw [idemMinus, e₂_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- Evaluation of `idemPlus` on `e₁`. -/
@[simp]
theorem idemPlus_e₁ : idemPlus e₁ = 0 := by
  rw [idemPlus, e₁_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- Evaluation of `idemPlus` on `e₂`. -/
@[simp]
theorem idemPlus_e₂ : idemPlus e₂ = 1 := by
  rw [idemPlus, e₂_eq_canonIdem, Multicomplex.projℂ_canonIdem]
  simp

/-- Evaluation of `idemMinus` on `i₁`. -/
@[simp]
theorem idemMinus_i₁ : idemMinus i₁ = Complex.I := by
  rw [← embedComplex_I]
  exact idemMinus.commutes Complex.I

/-- Evaluation of `idemPlus` on `i₁`. -/
@[simp]
theorem idemPlus_i₁ : idemPlus i₁ = Complex.I := by
  rw [← embedComplex_I]
  exact idemPlus.commutes Complex.I

/-- Evaluation of `idemMinus` on `i₂`. -/
@[simp]
theorem idemMinus_i₂ : idemMinus i₂ = -Complex.I := by
  have hi₂ : i₂ = -(i₁ * (e₁ - e₂)) := by
    have hu : i₁ = Multicomplex.stepHom ℝ 1 (Multicomplex.omegaSucc ℝ 0) := by
      rw [i₁, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, Multicomplex.unit_castSucc,
        Multicomplex.unit_last]
    rw [e₁, e₂, i₂, show (1 : Fin 2) = Fin.last 1 from rfl, Multicomplex.unit_last,
      Multicomplex.omegaSucc_eq_sub_stdGamma, ← hu]
    ring
  rw [hi₂, map_neg, map_mul, map_sub, idemMinus_i₁, idemMinus_e₁, idemMinus_e₂, sub_zero, mul_one]

/-- Evaluation of `idemPlus` on `i₂`. -/
@[simp]
theorem idemPlus_i₂ : idemPlus i₂ = Complex.I := by
  have hi₂ : i₂ = -(i₁ * (e₁ - e₂)) := by
    have hu : i₁ = Multicomplex.stepHom ℝ 1 (Multicomplex.omegaSucc ℝ 0) := by
      rw [i₁, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, Multicomplex.unit_castSucc,
        Multicomplex.unit_last]
    rw [e₁, e₂, i₂, show (1 : Fin 2) = Fin.last 1 from rfl, Multicomplex.unit_last,
      Multicomplex.omegaSucc_eq_sub_stdGamma, ← hu]
    ring
  rw [hi₂, map_neg, map_mul, map_sub, idemPlus_i₁, idemPlus_e₁, idemPlus_e₂, zero_sub, mul_neg_one,
    neg_neg]

/-- Canonical idempotent decomposition `ξ = ξ⁻ • e₁ + ξ⁺ • e₂`. -/
theorem idem_decomp (ξ : Bicomplex) : ξ = idemMinus ξ • e₁ + idemPlus ξ • e₂ := by
  conv_lhs => rw [Multicomplex.canonIdem_repr 1 ξ]
  have hsum : (∑ k : Fin (2 ^ 1),
      Multicomplex.projℂ 1 k ξ • Multicomplex.canonIdem ℝ 1 k) =
      Multicomplex.projℂ 1 0 ξ • Multicomplex.canonIdem ℝ 1 0 +
      Multicomplex.projℂ 1 1 ξ • Multicomplex.canonIdem ℝ 1 1 :=
    Fin.sum_univ_two _
  rw [hsum, ← e₁_eq_canonIdem, ← e₂_eq_canonIdem]
  rfl

/-- Uniqueness of the idempotent decomposition `ξ = z₁ • e₁ + z₂ • e₂`. -/
theorem eq_idemMinus_idemPlus {ξ : Bicomplex} {z₁ z₂ : ℂ}
    (h : ξ = z₁ • e₁ + z₂ • e₂) : z₁ = idemMinus ξ ∧ z₂ = idemPlus ξ := by
  constructor
  · have h1 := congrArg idemMinus h
    simpa using h1.symm
  · have h2 := congrArg idemPlus h
    simpa using h2.symm

/-- Extensionality for bicomplex numbers via `idemMinus` and `idemPlus`. -/
theorem bicomplex_ext {ξ η : Bicomplex}
    (hm : idemMinus ξ = idemMinus η) (hp : idemPlus ξ = idemPlus η) : ξ = η := by
  rw [idem_decomp ξ, idem_decomp η, hm, hp]

/-- Idempotent representation of a product `(ξ * η) = (ξ⁻ η⁻) • e₁ + (ξ⁺ η⁺) • e₂`. -/
theorem mul_idem_decomp (ξ η : Bicomplex) :
    ξ * η = (idemMinus ξ * idemMinus η) • e₁ + (idemPlus ξ * idemPlus η) • e₂ := by
  rw [idem_decomp (ξ * η), map_mul, map_mul]

/-- The complex-component constructor `z₁ + i₂ z₂` in `ℂ₂`. -/
noncomputable def mkComplex (z₁ z₂ : ℂ) : Bicomplex :=
  embedComplex z₁ + i₂ * embedComplex z₂

/-- The first complex component `z₁` of `ξ = z₁ + i₂ z₂`. -/
noncomputable def compZ₁ : Bicomplex →ₗ[ℂ] ℂ where
  toFun ξ := (2 : ℂ)⁻¹ * (idemMinus ξ + idemPlus ξ)
  map_add' ξ η := by simp [mul_add]; ring
  map_smul' z ξ := by simp [smul_eq_mul]; ring

/-- The second complex component `z₂` of `ξ = z₁ + i₂ z₂`. -/
noncomputable def compZ₂ : Bicomplex →ₗ[ℂ] ℂ where
  toFun ξ := (2 : ℂ)⁻¹ * Complex.I * (idemMinus ξ - idemPlus ξ)
  map_add' ξ η := by simp; ring
  map_smul' z ξ := by simp [smul_eq_mul]; ring

/-- `idemMinus (z₁ + i₂ z₂) = z₁ - i₁ z₂`. -/
@[simp]
theorem idemMinus_mkComplex (z₁ z₂ : ℂ) :
    idemMinus (mkComplex z₁ z₂) = z₁ - Complex.I * z₂ := by
  simp only [mkComplex, map_add, map_mul, embedComplex_apply, idemMinus.commutes, idemMinus_i₂,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- `idemPlus (z₁ + i₂ z₂) = z₁ + i₁ z₂`. -/
@[simp]
theorem idemPlus_mkComplex (z₁ z₂ : ℂ) :
    idemPlus (mkComplex z₁ z₂) = z₁ + Complex.I * z₂ := by
  simp only [mkComplex, map_add, map_mul, embedComplex_apply, idemPlus.commutes, idemPlus_i₂,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Every `ξ ∈ ℂ₂` decomposes uniquely as `mkComplex (compZ₁ ξ) (compZ₂ ξ)`. -/
@[simp]
theorem mkComplex_compZ₁_compZ₂ (ξ : Bicomplex) :
    mkComplex (compZ₁ ξ) (compZ₂ ξ) = ξ := by
  apply bicomplex_ext
  · simp only [idemMinus_mkComplex, compZ₁, compZ₂, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (2 : ℂ)⁻¹ * (idemMinus ξ + idemPlus ξ) -
          Complex.I * ((2 : ℂ)⁻¹ * Complex.I * (idemMinus ξ - idemPlus ξ))
          = (2 : ℂ)⁻¹ * (idemMinus ξ + idemPlus ξ) -
              (2 : ℂ)⁻¹ * (Complex.I * Complex.I) * (idemMinus ξ - idemPlus ξ) := by ring
      _ = idemMinus ξ := by rw [Complex.I_mul_I]; ring
  · simp only [idemPlus_mkComplex, compZ₁, compZ₂, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (2 : ℂ)⁻¹ * (idemMinus ξ + idemPlus ξ) +
          Complex.I * ((2 : ℂ)⁻¹ * Complex.I * (idemMinus ξ - idemPlus ξ))
          = (2 : ℂ)⁻¹ * (idemMinus ξ + idemPlus ξ) +
              (2 : ℂ)⁻¹ * (Complex.I * Complex.I) * (idemMinus ξ - idemPlus ξ) := by ring
      _ = idemPlus ξ := by rw [Complex.I_mul_I]; ring

/-- Uniqueness of the complex-component form `ξ = z₁ + i₂ z₂`. -/
theorem eq_compZ₁_compZ₂ {ξ : Bicomplex} {z₁ z₂ : ℂ} (h : ξ = mkComplex z₁ z₂) :
    z₁ = compZ₁ ξ ∧ z₂ = compZ₂ ξ := by
  subst h
  constructor
  · simp only [compZ₁, LinearMap.coe_mk, AddHom.coe_mk, idemMinus_mkComplex, idemPlus_mkComplex]
    ring
  · simp only [compZ₂, LinearMap.coe_mk, AddHom.coe_mk, idemMinus_mkComplex, idemPlus_mkComplex]
    calc
      z₂ = -(Complex.I * Complex.I) * z₂ := by rw [Complex.I_mul_I]; ring
      _ = (2 : ℂ)⁻¹ * Complex.I * (z₁ - Complex.I * z₂ - (z₁ + Complex.I * z₂)) := by ring

/-- In `ℂ₂`, there are exactly four idempotent elements: `0`, `1`, `e₁`, and `e₂`. -/
theorem isIdempotentElem_iff (ξ : Bicomplex) :
    IsIdempotentElem ξ ↔ ξ = 0 ∨ ξ = 1 ∨ ξ = e₁ ∨ ξ = e₂ := by
  constructor
  · intro h
    have hm : idemMinus ξ * idemMinus ξ = idemMinus ξ := by
      rw [← map_mul, h.eq]
    have hp : idemPlus ξ * idemPlus ξ = idemPlus ξ := by
      rw [← map_mul, h.eq]
    have hm01 : idemMinus ξ = 0 ∨ idemMinus ξ = 1 := by
      have hfac : idemMinus ξ * (idemMinus ξ - 1) = 0 := by linear_combination hm
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hp01 : idemPlus ξ = 0 ∨ idemPlus ξ = 1 := by
      have hfac : idemPlus ξ * (idemPlus ξ - 1) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hm01 with hm0 | hm1 <;> rcases hp01 with hp0 | hp1
    · left; exact bicomplex_ext (by simpa using hm0) (by simpa using hp0)
    · right; right; right; exact bicomplex_ext (by simpa using hm0) (by simpa using hp1)
    · right; right; left; exact bicomplex_ext (by simpa using hm1) (by simpa using hp0)
    · right; left; exact bicomplex_ext (by simpa using hm1) (by simpa using hp1)
  · rintro (rfl | rfl | rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact Multicomplex.isIdempotentElem_stdGamma 0
    · exact Multicomplex.isIdempotentElem_stdGammaConj 0

end IdempotentComponents

section IdealsAndSingularity

/-- The proper principal ideal `I₁ = ⟨e₁⟩` generated by `e₁` in `ℂ₂`. -/
noncomputable def principalIdeal₁ : Ideal Bicomplex := Ideal.span {e₁}

/-- The proper principal ideal `I₂ = ⟨e₂⟩` generated by `e₂` in `ℂ₂`. -/
noncomputable def principalIdeal₂ : Ideal Bicomplex := Ideal.span {e₂}

/-- Characterization of `ξ ∈ I₁` via bicomplex multiples of `e₁`. -/
theorem mem_principalIdeal₁_iff (ξ : Bicomplex) :
    ξ ∈ principalIdeal₁ ↔ ∃ η : Bicomplex, ξ = η * e₁ := by
  rw [principalIdeal₁, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨η, mul_comm _ _⟩
  · rintro ⟨η, rfl⟩
    exact ⟨η, mul_comm _ _⟩

/-- Characterization of `ξ ∈ I₁` via complex multiples `z • e₁`. -/
theorem mem_principalIdeal₁_iff_complex (ξ : Bicomplex) :
    ξ ∈ principalIdeal₁ ↔ ∃ z : ℂ, ξ = z • e₁ := by
  rw [mem_principalIdeal₁_iff]
  constructor
  · rintro ⟨η, rfl⟩
    refine ⟨idemMinus η, ?_⟩
    apply bicomplex_ext <;> simp [map_mul]
  · rintro ⟨z, rfl⟩
    refine ⟨embedComplex z, ?_⟩
    rw [Algebra.smul_def, embedComplex_apply]

/-- `ξ ∈ I₁` iff `idemPlus ξ = 0`. -/
@[simp]
theorem mem_principalIdeal₁_iff_idemPlus_eq_zero (ξ : Bicomplex) :
    ξ ∈ principalIdeal₁ ↔ idemPlus ξ = 0 := by
  rw [mem_principalIdeal₁_iff_complex]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hp
    refine ⟨idemMinus ξ, ?_⟩
    conv_lhs => rw [idem_decomp ξ, hp, zero_smul, add_zero]

/-- Characterization of `ξ ∈ I₂` via multiples of `e₂`. -/
theorem mem_principalIdeal₂_iff (ξ : Bicomplex) :
    ξ ∈ principalIdeal₂ ↔ ∃ η : Bicomplex, ξ = η * e₂ := by
  rw [principalIdeal₂, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨η, mul_comm _ _⟩
  · rintro ⟨η, rfl⟩
    exact ⟨η, mul_comm _ _⟩

/-- Characterization of `ξ ∈ I₂` as `ξ⁺ • e₂`. -/
theorem mem_principalIdeal₂_iff_complex (ξ : Bicomplex) :
    ξ ∈ principalIdeal₂ ↔ ∃ z : ℂ, ξ = z • e₂ := by
  rw [mem_principalIdeal₂_iff]
  constructor
  · rintro ⟨η, rfl⟩
    refine ⟨idemPlus η, ?_⟩
    apply bicomplex_ext <;> simp [map_mul]
  · rintro ⟨z, rfl⟩
    refine ⟨embedComplex z, ?_⟩
    rw [Algebra.smul_def, embedComplex_apply]

/-- `ξ ∈ I₂` iff `idemMinus ξ = 0`. -/
@[simp]
theorem mem_principalIdeal₂_iff_idemMinus_eq_zero (ξ : Bicomplex) :
    ξ ∈ principalIdeal₂ ↔ idemMinus ξ = 0 := by
  rw [mem_principalIdeal₂_iff_complex]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hm
    refine ⟨idemPlus ξ, ?_⟩
    conv_lhs => rw [idem_decomp ξ, hm, zero_smul, zero_add]

/-- Both `I₁` and `I₂` are proper ideals of `ℂ₂`. -/
theorem principalIdeal₁_ne_top : principalIdeal₁ ≠ ⊤ := by
  intro h
  have h1 : (1 : Bicomplex) ∈ principalIdeal₁ := h ▸ Submodule.mem_top
  rw [mem_principalIdeal₁_iff_idemPlus_eq_zero, map_one] at h1
  exact one_ne_zero h1

/-- `I₂` is a proper ideal of `ℂ₂`. -/
theorem principalIdeal₂_ne_top : principalIdeal₂ ≠ ⊤ := by
  intro h
  have h1 : (1 : Bicomplex) ∈ principalIdeal₂ := h ▸ Submodule.mem_top
  rw [mem_principalIdeal₂_iff_idemMinus_eq_zero, map_one] at h1
  exact one_ne_zero h1

/-- A bicomplex number `ξ` is non-singular if it possesses a multiplicative inverse in `ℂ₂`. -/
def IsNonSingular (ξ : Bicomplex) : Prop := IsUnit ξ

/-- A bicomplex number `ξ` is singular if it lacks a multiplicative inverse in `ℂ₂`. -/
def IsSingular (ξ : Bicomplex) : Prop := ¬ IsUnit ξ

/-- `IsNonSingular ξ ↔ idemMinus ξ ≠ 0 ∧ idemPlus ξ ≠ 0`. -/
@[simp]
theorem isNonSingular_iff (ξ : Bicomplex) :
    IsNonSingular ξ ↔ idemMinus ξ ≠ 0 ∧ idemPlus ξ ≠ 0 := by
  rw [IsNonSingular, Multicomplex.isUnit_iff_forall_projℂ_ne_zero]
  exact Fin.forall_fin_two

/-- `IsSingular ξ ↔ idemMinus ξ = 0 ∨ idemPlus ξ = 0`. -/
@[simp]
theorem isSingular_iff (ξ : Bicomplex) :
    IsSingular ξ ↔ idemMinus ξ = 0 ∨ idemPlus ξ = 0 := by
  rw [IsSingular, ← not_iff_not]
  push Not
  exact isNonSingular_iff ξ

/-- A bicomplex number `ξ` is singular iff `ξ ∈ I₁ ∪ I₂`. -/
theorem isSingular_iff_mem_union (ξ : Bicomplex) :
    IsSingular ξ ↔ ξ ∈ (principalIdeal₁ : Set Bicomplex) ∪ (principalIdeal₂ : Set Bicomplex) := by
  rw [isSingular_iff, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
    mem_principalIdeal₁_iff_idemPlus_eq_zero, mem_principalIdeal₂_iff_idemMinus_eq_zero, or_comm]

/-- Non-singular characterization: `ξ ∈ ℂ₂` is non-singular iff `ξ ∉ I₁ ∪ I₂`. -/
theorem isNonSingular_iff_not_mem_union (ξ : Bicomplex) :
    IsNonSingular ξ ↔
      ξ ∉ (principalIdeal₁ : Set Bicomplex) ∪ (principalIdeal₂ : Set Bicomplex) := by
  rw [← isSingular_iff_mem_union, IsSingular, IsNonSingular, not_not]

/-- Singularity in terms of complex components: `IsSingular ξ ↔ ‖z₁ ^ 2 + z₂ ^ 2‖ = 0`. -/
theorem isSingular_iff_norm_sq_add_sq_eq_zero (ξ : Bicomplex) :
    IsSingular ξ ↔ ‖(compZ₁ ξ) ^ 2 + (compZ₂ ξ) ^ 2‖ = 0 := by
  have hid : (compZ₁ ξ) ^ 2 + (compZ₂ ξ) ^ 2 = idemMinus ξ * idemPlus ξ := by
    have h1 := idemMinus_mkComplex (compZ₁ ξ) (compZ₂ ξ)
    have h2 := idemPlus_mkComplex (compZ₁ ξ) (compZ₂ ξ)
    rw [mkComplex_compZ₁_compZ₂] at h1 h2
    rw [h1, h2]
    calc
      (compZ₁ ξ) ^ 2 + (compZ₂ ξ) ^ 2
          = (compZ₁ ξ) ^ 2 - (Complex.I * Complex.I) * (compZ₂ ξ) ^ 2 := by
              rw [Complex.I_mul_I]; ring
      _ = (compZ₁ ξ - Complex.I * compZ₂ ξ) * (compZ₁ ξ + Complex.I * compZ₂ ξ) := by ring
  rw [norm_eq_zero, hid, mul_eq_zero, isSingular_iff]

end IdealsAndSingularity

section CartesianAndIdempotentProduct

/-- The `n`-fold Cartesian product `ℂ₁^n`. -/
abbrev ComplexVec (n : ℕ) : Type := Fin n → ℂ

/-- The `n`-fold Cartesian product `ℂ₂^n`. -/
abbrev BicomplexVec (n : ℕ) : Type := Fin n → Bicomplex

/-- Componentwise embedding `ℂ₁^n →ₗ[ℂ] ℂ₂^n`. -/
noncomputable def embedComplexVec (n : ℕ) : ComplexVec n →ₗ[ℂ] BicomplexVec n where
  toFun v i := embedComplex (v i)
  map_add' u v := funext fun i ↦ map_add embedComplex (u i) (v i)
  map_smul' z v := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, embedComplex_apply, Algebra.algebraMap_eq_smul_one,
      smul_eq_mul, ← smul_assoc]

/-- Componentwise minus idempotent projection `ℂ₂^n →ₗ[ℂ] ℂ₁^n`. -/
noncomputable def vecMinus (n : ℕ) : BicomplexVec n →ₗ[ℂ] ComplexVec n where
  toFun ξ i := idemMinus (ξ i)
  map_add' ξ η := funext fun i ↦ map_add idemMinus (ξ i) (η i)
  map_smul' z ξ := funext fun i ↦ map_smul idemMinus z (ξ i)

/-- Componentwise plus idempotent projection `ℂ₂^n →ₗ[ℂ] ℂ₁^n`. -/
noncomputable def vecPlus (n : ℕ) : BicomplexVec n →ₗ[ℂ] ComplexVec n where
  toFun ξ i := idemPlus (ξ i)
  map_add' ξ η := funext fun i ↦ map_add idemPlus (ξ i) (η i)
  map_smul' z ξ := funext fun i ↦ map_smul idemPlus z (ξ i)

@[simp]
theorem embedComplexVec_apply {n : ℕ} (v : ComplexVec n) (i : Fin n) :
    embedComplexVec n v i = embedComplex (v i) :=
  rfl

theorem vecMinus_apply {n : ℕ} (ξ : BicomplexVec n) (i : Fin n) :
    vecMinus n ξ i = idemMinus (ξ i) :=
  rfl

theorem vecPlus_apply {n : ℕ} (ξ : BicomplexVec n) (i : Fin n) :
    vecPlus n ξ i = idemPlus (ξ i) :=
  rfl

/-- `vecMinus n (embedComplexVec n v) = v`. -/
@[simp]
theorem vecMinus_embedComplexVec {n : ℕ} (v : ComplexVec n) :
    vecMinus n (embedComplexVec n v) = v :=
  funext fun i ↦ idemMinus.commutes (v i)

/-- `vecPlus n (embedComplexVec n v) = v`. -/
@[simp]
theorem vecPlus_embedComplexVec {n : ℕ} (v : ComplexVec n) :
    vecPlus n (embedComplexVec n v) = v :=
  funext fun i ↦ idemPlus.commutes (v i)

/-- `vecMinus n (κ • ξ) = idemMinus κ • vecMinus n ξ` for `κ : Bicomplex`. -/
@[simp]
theorem vecMinus_smul {n : ℕ} (κ : Bicomplex) (ξ : BicomplexVec n) :
    vecMinus n (κ • ξ) = idemMinus κ • vecMinus n ξ :=
  funext fun i ↦ map_mul idemMinus κ (ξ i)

/-- `vecPlus n (κ • ξ) = idemPlus κ • vecPlus n ξ` for `κ : Bicomplex`. -/
@[simp]
theorem vecPlus_smul {n : ℕ} (κ : Bicomplex) (ξ : BicomplexVec n) :
    vecPlus n (κ • ξ) = idemPlus κ • vecPlus n ξ :=
  funext fun i ↦ map_mul idemPlus κ (ξ i)

/-- `vecMinus n (e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) = x`. -/
@[simp]
theorem vecMinus_idemPair {n : ℕ} (x y : ComplexVec n) :
    vecMinus n (e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) = x := by
  rw [map_add, vecMinus_smul, vecMinus_smul, vecMinus_embedComplexVec, vecMinus_embedComplexVec,
    idemMinus_e₁, idemMinus_e₂, one_smul, zero_smul, add_zero]

/-- `vecPlus n (e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) = y`. -/
@[simp]
theorem vecPlus_idemPair {n : ℕ} (x y : ComplexVec n) :
    vecPlus n (e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) = y := by
  rw [map_add, vecPlus_smul, vecPlus_smul, vecPlus_embedComplexVec, vecPlus_embedComplexVec,
    idemPlus_e₁, idemPlus_e₂, zero_smul, one_smul, zero_add]

/-- Unique idempotent representation of any vector `ξ ∈ ℂ₂^n`:
`ξ = e₁ • embedComplexVec n (vecMinus n ξ) + e₂ • embedComplexVec n (vecPlus n ξ)`. -/
theorem vec_idem_decomp {n : ℕ} (ξ : BicomplexVec n) :
    ξ = e₁ • embedComplexVec n (vecMinus n ξ) + e₂ • embedComplexVec n (vecPlus n ξ) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedComplexVec, LinearMap.coe_mk,
    AddHom.coe_mk, embedComplex_apply, vecMinus, vecPlus]
  conv_lhs => rw [idem_decomp (ξ i)]
  simp only [Algebra.smul_def, mul_comm e₁, mul_comm e₂]

/-- Uniqueness of the idempotent representation of a vector in `ℂ₂^n`. -/
theorem eq_vecMinus_vecPlus {n : ℕ} {ξ : BicomplexVec n} {x y : ComplexVec n}
    (h : ξ = e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) :
    x = vecMinus n ξ ∧ y = vecPlus n ξ := by
  constructor
  · have hm := congrArg (vecMinus n) h
    simpa using hm.symm
  · have hp := congrArg (vecPlus n) h
    simpa using hp.symm

/-- Extensionality for vectors in `ℂ₂^n` via `vecMinus` and `vecPlus`. -/
theorem vec_ext {n : ℕ} {ξ η : BicomplexVec n}
    (hm : vecMinus n ξ = vecMinus n η) (hp : vecPlus n ξ = vecPlus n η) : ξ = η := by
  rw [vec_idem_decomp ξ, vec_idem_decomp η, hm, hp]

/-- Scalar multiplication by `z : ℂ` on `BicomplexVec n` agrees with multiplying by
`embedComplex z`. -/
theorem embedComplex_smul_vec {n : ℕ} (z : ℂ) (ξ : BicomplexVec n) :
    embedComplex z • ξ = z • ξ := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, embedComplex_apply, ← Algebra.smul_def]

/-- Cartesian idempotent product `S₁ ×_e S₂` of subsets `S₁, S₂ ⊆ ℂ₁^n`. -/
def idemProdVec {n : ℕ} (S₁ S₂ : Set (ComplexVec n)) : Set (BicomplexVec n) :=
  { ξ | ∃ x ∈ S₁, ∃ y ∈ S₂, ξ = e₁ • embedComplexVec n x + e₂ • embedComplexVec n y }

/-- Membership in `idemProdVec S₁ S₂` iff `vecMinus n ξ ∈ S₁ ∧ vecPlus n ξ ∈ S₂`. -/
@[simp]
theorem mem_idemProdVec_iff {n : ℕ} {S₁ S₂ : Set (ComplexVec n)} {ξ : BicomplexVec n} :
    ξ ∈ idemProdVec S₁ S₂ ↔ vecMinus n ξ ∈ S₁ ∧ vecPlus n ξ ∈ S₂ := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simpa using ⟨hx, hy⟩
  · rintro ⟨hm, hp⟩
    exact ⟨vecMinus n ξ, hm, vecPlus n ξ, hp, vec_idem_decomp ξ⟩

/-- Cartesian idempotent product of `ℂ₁`-subspaces of `ℂ₁^n` as a `ℂ₁`-submodule of `ℂ₂^n`. -/
noncomputable def idemProdSubmodule {n : ℕ} (S₁ S₂ : Submodule ℂ (ComplexVec n)) :
    Submodule ℂ (BicomplexVec n) where
  carrier := idemProdVec S₁ S₂
  zero_mem' := by
    rw [mem_idemProdVec_iff, map_zero, map_zero]
    exact ⟨S₁.zero_mem, S₂.zero_mem⟩
  add_mem' ha hb := by
    rw [mem_idemProdVec_iff] at ha hb ⊢
    rw [map_add, map_add]
    exact ⟨S₁.add_mem ha.1 hb.1, S₂.add_mem ha.2 hb.2⟩
  smul_mem' c a ha := by
    rw [mem_idemProdVec_iff] at ha ⊢
    rw [map_smul, map_smul]
    exact ⟨S₁.smul_mem c ha.1, S₂.smul_mem c ha.2⟩

/-- Carrier of `idemProdSubmodule S₁ S₂` equals `idemProdVec S₁ S₂`. -/
@[simp]
theorem coe_idemProdSubmodule {n : ℕ} (S₁ S₂ : Submodule ℂ (ComplexVec n)) :
    (idemProdSubmodule S₁ S₂ : Set (BicomplexVec n)) = idemProdVec S₁ S₂ :=
  rfl

/-- Membership in `idemProdSubmodule S₁ S₂` iff `vecMinus n ξ ∈ S₁ ∧ vecPlus n ξ ∈ S₂`. -/
@[simp]
theorem mem_idemProdSubmodule_iff {n : ℕ} {S₁ S₂ : Submodule ℂ (ComplexVec n)}
    {ξ : BicomplexVec n} :
    ξ ∈ idemProdSubmodule S₁ S₂ ↔ vecMinus n ξ ∈ S₁ ∧ vecPlus n ξ ∈ S₂ :=
  mem_idemProdVec_iff

/-- Space of `ℂ₁`-linear maps `L₁^{nm} = Hom_{ℂ₁}(ℂ₁^n, ℂ₁^m)`. -/
abbrev L₁ (m n : ℕ) : Type := ComplexVec n →ₗ[ℂ] ComplexVec m

/-- Space of `ℂ₁`-linear maps `L₂^{nm} = Hom_{ℂ₁}(ℂ₂^n, ℂ₂^m)`. -/
abbrev L₂ (m n : ℕ) : Type := BicomplexVec n →ₗ[ℂ] BicomplexVec m

/-- `dim_{ℂ₁}(L₁^{nm}) = m * n`. -/
theorem finrank_L₁ (m n : ℕ) : Module.finrank ℂ (L₁ m n) = m * n := by
  have he := LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin m))
  rw [he.finrank_eq, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    Fintype.card_fin, mul_one]

private noncomputable def bicomplexVecEquivFun (k : ℕ) :
    BicomplexVec k ≃ₗ[ℂ] (Fin k × Fin 2 → ℂ) :=
  (LinearEquiv.piCongrRight fun _ : Fin k ↦ (Multicomplex.canonBasis 1).equivFun).trans
    (LinearEquiv.curry ℂ ℂ (Fin k) (Fin 2)).symm

/-- `dim_{ℂ₁}(L₂^{nm}) = 4 * m * n`. -/
theorem finrank_L₂ (m n : ℕ) : Module.finrank ℂ (L₂ m n) = 4 * m * n := by
  let eDom : BicomplexVec n ≃ₗ[ℂ] (Fin n × Fin 2 → ℂ) := bicomplexVecEquivFun n
  let eCod : BicomplexVec m ≃ₗ[ℂ] (Fin m × Fin 2 → ℂ) := bicomplexVecEquivFun m
  let eHom : L₂ m n ≃ₗ[ℂ] ((Fin n × Fin 2 → ℂ) →ₗ[ℂ] (Fin m × Fin 2 → ℂ)) :=
    LinearEquiv.arrowCongr eDom eCod
  have he := LinearMap.toMatrix (Pi.basisFun ℂ (Fin n × Fin 2)) (Pi.basisFun ℂ (Fin m × Fin 2))
  rw [eHom.finrank_eq, he.finrank_eq, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

end CartesianAndIdempotentProduct

section MatricesAndIdemOp

/-- Entrywise embedding of a complex matrix into `Matrix (Fin m) (Fin n) ℂ₂`. -/
noncomputable def embedComplexMat (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex where
  toFun A i j := embedComplex (A i j)
  map_add' A B := Matrix.ext fun i j ↦ map_add embedComplex (A i j) (B i j)
  map_smul' z A := Matrix.ext fun i j ↦ map_smul embedComplex z (A i j)

/-- Minus idempotent component matrix `A⁻` of `A ∈ ℂ₂^{m × n}`. -/
noncomputable def matMinus (m n : ℕ) :
    Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A i j := idemMinus (A i j)
  map_add' A B := Matrix.ext fun i j ↦ map_add idemMinus (A i j) (B i j)
  map_smul' z A := Matrix.ext fun i j ↦ map_smul idemMinus z (A i j)

/-- Plus idempotent component matrix `A⁺` of `A ∈ ℂ₂^{m × n}`. -/
noncomputable def matPlus (m n : ℕ) :
    Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A i j := idemPlus (A i j)
  map_add' A B := Matrix.ext fun i j ↦ map_add idemPlus (A i j) (B i j)
  map_smul' z A := Matrix.ext fun i j ↦ map_smul idemPlus z (A i j)

/-- Evaluation of `embedComplexMat`. -/
@[simp]
theorem embedComplexMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    embedComplexMat m n A i j = embedComplex (A i j) :=
  rfl

/-- Evaluation of `matMinus`. -/
@[simp]
theorem matMinus_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matMinus m n A i j = idemMinus (A i j) :=
  rfl

/-- Evaluation of `matPlus`. -/
@[simp]
theorem matPlus_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matPlus m n A i j = idemPlus (A i j) :=
  rfl

/-- The complex dimension of the space of `m × n` bicomplex matrices `ℂ₂^{m × n}` is `2 * m * n`. -/
theorem finrank_bicomplexMatrix (m n : ℕ) :
    Module.finrank ℂ (Matrix (Fin m) (Fin n) Bicomplex) = 2 * m * n := by
  have _ : Module.Free ℂ Bicomplex := Module.Free.of_basis (Multicomplex.canonBasis 1)
  have _ : Module.Finite ℂ Bicomplex := Module.Finite.of_basis (Multicomplex.canonBasis 1)
  rw [Module.finrank_matrix, Multicomplex.finrank_complex_eq_two_pow 1, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- Unique idempotent decomposition of a bicomplex matrix: `A = e₁ • A⁻ + e₂ • A⁺`. -/
theorem mat_idem_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) :
    A = e₁ • embedComplexMat m n (matMinus m n A) +
      e₂ • embedComplexMat m n (matPlus m n A) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, embedComplexMat_apply,
    matMinus_apply, matPlus_apply, embedComplex_apply]
  conv_lhs => rw [idem_decomp (A i j)]
  simp only [Algebra.smul_def, mul_comm e₁, mul_comm e₂]

/-- Cartesian idempotent product `H₁ ×_e H₂` of bicomplex matrix subsets `H₁, H₂ ⊆ ℂ₂^{m × n}`. -/
def idemProdMat {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) Bicomplex)) :
    Set (Matrix (Fin m) (Fin n) Bicomplex) :=
  { M | ∃ A ∈ H₁, ∃ B ∈ H₂, M = e₁ • A + e₂ • B }

/-- `M ∈ idemProdMat H₁ H₂` iff there exist `A ∈ H₁` and `B ∈ H₂` with `M⁻ = A⁻` and
`M⁺ = B⁺`. -/
theorem mem_idemProdMat_iff {m n : ℕ} {H₁ H₂ : Set (Matrix (Fin m) (Fin n) Bicomplex)}
    {M : Matrix (Fin m) (Fin n) Bicomplex} :
    M ∈ idemProdMat H₁ H₂ ↔
      ∃ A ∈ H₁, ∃ B ∈ H₂, matMinus m n M = matMinus m n A ∧ matPlus m n M = matPlus m n B := by
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    refine ⟨A, hA, B, hB, Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;> simp
  · rintro ⟨A, hA, B, hB, hm, hp⟩
    refine ⟨A, hA, B, hB, Matrix.ext fun i j ↦ ?_⟩
    apply bicomplex_ext
    · simpa using congrFun (congrFun hm i) j
    · simpa using congrFun (congrFun hp i) j

/-- Given `T₁, T₂ ∈ L₁^{nm}`, the `ℂ₁`-linear map `e₁ T₁ + e₂ T₂ ∈ L₂^{nm}` defined by
`T(ξ) = e₁ • T₁(ξ⁻) + e₂ • T₂(ξ⁺)`. -/
noncomputable def idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) : L₂ m n where
  toFun ξ := e₁ • embedComplexVec m (T₁ (vecMinus n ξ)) +
    e₂ • embedComplexVec m (T₂ (vecPlus n ξ))
  map_add' ξ η := by
    simp only [map_add, smul_add]
    abel
  map_smul' z ξ := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_comm e₁ z, smul_comm e₂ z]

/-- Evaluation formula for `idemOp T₁ T₂` on `ξ`. -/
theorem idemOp_def {m n : ℕ} (T₁ T₂ : L₁ m n) (ξ : BicomplexVec n) :
    idemOp T₁ T₂ ξ =
      e₁ • embedComplexVec m (T₁ (vecMinus n ξ)) + e₂ • embedComplexVec m (T₂ (vecPlus n ξ)) :=
  rfl

/-- `vecMinus` of `idemOp T₁ T₂ ξ` is `T₁ (vecMinus n ξ)`. -/
@[simp]
theorem vecMinus_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) (ξ : BicomplexVec n) :
    vecMinus m (idemOp T₁ T₂ ξ) = T₁ (vecMinus n ξ) := by
  rw [idemOp_def, vecMinus_idemPair]

/-- `vecPlus` of `idemOp T₁ T₂ ξ` is `T₂ (vecPlus n ξ)`. -/
@[simp]
theorem vecPlus_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) (ξ : BicomplexVec n) :
    vecPlus m (idemOp T₁ T₂ ξ) = T₂ (vecPlus n ξ) := by
  rw [idemOp_def, vecPlus_idemPair]

/-- Action of `idemOp T₁ T₂` on `e₁ • x + e₂ • y`. -/
@[simp]
theorem idemOp_apply_idem {m n : ℕ} (T₁ T₂ : L₁ m n) (x y : ComplexVec n) :
    idemOp T₁ T₂ (e₁ • embedComplexVec n x + e₂ • embedComplexVec n y) =
      e₁ • embedComplexVec m (T₁ x) + e₂ • embedComplexVec m (T₂ y) := by
  rw [idemOp_def, vecMinus_idemPair, vecPlus_idemPair]

/-- Injectivity of `(T₁, T₂) ↦ idemOp T₁ T₂` (`idemOp` determines `T₁` and `T₂` uniquely). -/
theorem idemOp_injective {m n : ℕ} {T₁ T₂ S₁ S₂ : L₁ m n}
    (h : idemOp T₁ T₂ = idemOp S₁ S₂) : T₁ = S₁ ∧ T₂ = S₂ := by
  constructor
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    have hx := congrArg (fun f : L₂ m n ↦ vecMinus m (f (e₁ • embedComplexVec n x)) i) h
    have hm1 : vecMinus n (e₁ • embedComplexVec n x) = x := by simp
    have hm2 : vecPlus n (e₁ • embedComplexVec n x) = 0 := by simp
    simpa [hm1, hm2] using hx
  · refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
    have hy := congrArg (fun f : L₂ m n ↦ vecPlus m (f (e₂ • embedComplexVec n y)) i) h
    have hp1 : vecMinus n (e₂ • embedComplexVec n y) = 0 := by simp
    have hp2 : vecPlus n (e₂ • embedComplexVec n y) = y := by simp
    simpa [hp1, hp2] using hy

/-- Cartesian idempotent product `A₁ ×_e A₂` of subsets `A₁, A₂ ⊆ L₁^{nm}`. -/
def idemProdOp {m n : ℕ} (A₁ A₂ : Set (L₁ m n)) : Set (L₂ m n) :=
  { T | ∃ T₁ ∈ A₁, ∃ T₂ ∈ A₂, T = idemOp T₁ T₂ }

/-- Additivity of `idemOp`: `(e₁ T₁ + e₂ T₂) + (e₁ S₁ + e₂ S₂) = e₁ (T₁ + S₁) +
e₂ (T₂ + S₂)`. -/
theorem idemOp_add {m n : ℕ} (T₁ T₂ S₁ S₂ : L₁ m n) :
    idemOp T₁ T₂ + idemOp S₁ S₂ = idemOp (T₁ + S₁) (T₂ + S₂) := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp only [LinearMap.add_apply, idemOp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, embedComplexVec, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- `ℂ₁`-homogeneity of `idemOp`: `α • (e₁ T₁ + e₂ T₂) = e₁ (α • T₁) + e₂ (α • T₂)` for
`α ∈ ℂ₁`. -/
theorem idemOp_smul {m n : ℕ} (α : ℂ) (T₁ T₂ : L₁ m n) :
    α • idemOp T₁ T₂ = idemOp (α • T₁) (α • T₂) := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp only [LinearMap.smul_apply, idemOp_def, Pi.smul_apply, Pi.add_apply, LinearMap.map_smul,
    smul_add, smul_comm α e₁, smul_comm α e₂]

/-- `idemOp 0 0 = 0`. -/
@[simp]
theorem idemOp_zero {m n : ℕ} : idemOp (0 : L₁ m n) 0 = 0 := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp [idemOp_def]

/-- `idemOp LinearMap.id LinearMap.id = LinearMap.id`. -/
@[simp]
theorem idemOp_id {n : ℕ} :
    idemOp (LinearMap.id : L₁ n n) LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun ξ ↦ vec_ext ?_ ?_ <;> simp

/-- `idemOp (-T₁) (-T₂) = -idemOp T₁ T₂`. -/
@[simp]
theorem idemOp_neg {m n : ℕ} (T₁ T₂ : L₁ m n) :
    idemOp (-T₁) (-T₂) = -idemOp T₁ T₂ := by
  refine LinearMap.ext fun ξ ↦ funext fun i ↦ ?_
  simp [idemOp_def]
  ring

/-- `idemOp (T₁ - S₁) (T₂ - S₂) = idemOp T₁ T₂ - idemOp S₁ S₂`. -/
theorem idemOp_sub {m n : ℕ} (T₁ T₂ S₁ S₂ : L₁ m n) :
    idemOp (T₁ - S₁) (T₂ - S₂) = idemOp T₁ T₂ - idemOp S₁ S₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← idemOp_add, idemOp_neg, sub_eq_add_neg]

/-- The subspace `L₁^{nm} ×_e L₁^{nm}` inside `L₂^{nm}`. -/
noncomputable def idemOpSubspace (m n : ℕ) : Submodule ℂ (L₂ m n) where
  carrier := idemProdOp Set.univ Set.univ
  zero_mem' := ⟨0, Set.mem_univ _, 0, Set.mem_univ _, idemOp_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨T₁, _, T₂, _, rfl⟩ ⟨S₁, _, S₂, _, rfl⟩
    exact ⟨T₁ + S₁, Set.mem_univ _, T₂ + S₂, Set.mem_univ _, idemOp_add T₁ T₂ S₁ S₂⟩
  smul_mem' := by
    rintro α _ ⟨T₁, _, T₂, _, rfl⟩
    exact ⟨α • T₁, Set.mem_univ _, α • T₂, Set.mem_univ _, idemOp_smul α T₁ T₂⟩

/-- `ℂ₁`-linear equivalence `(L₁^{nm} × L₁^{nm}) ≃ₗ[ℂ] (L₁^{nm} ×_e L₁^{nm})`. -/
noncomputable def prodEquivIdemOpSubspace (m n : ℕ) :
    (L₁ m n × L₁ m n) ≃ₗ[ℂ] idemOpSubspace m n where
  toFun p := ⟨idemOp p.1 p.2, ⟨p.1, Set.mem_univ _, p.2, Set.mem_univ _, rfl⟩⟩
  invFun T := (Classical.choose T.2, Classical.choose (Classical.choose_spec T.2).2)
  left_inv p := by
    dsimp only
    set T := (⟨idemOp p.1 p.2, ⟨p.1, Set.mem_univ _, p.2, Set.mem_univ _, rfl⟩⟩ :
      idemOpSubspace m n)
    have h := (Classical.choose_spec (Classical.choose_spec T.2).2).2
    have hid := idemOp_injective h
    exact Prod.ext hid.1.symm hid.2.symm
  right_inv T := by
    apply Subtype.ext
    exact (Classical.choose_spec (Classical.choose_spec T.2).2).2.symm
  map_add' p q := by
    apply Subtype.ext
    exact (idemOp_add p.1 p.2 q.1 q.2).symm
  map_smul' α p := by
    apply Subtype.ext
    exact (idemOp_smul α p.1 p.2).symm

/-- `dim_{ℂ₁}(L₁^{nm} ×_e L₁^{nm}) = 2 * m * n`. -/
theorem finrank_idemOpSubspace (m n : ℕ) :
    Module.finrank ℂ (idemOpSubspace m n) = 2 * m * n := by
  rw [← (prodEquivIdemOpSubspace m n).finrank_eq, Module.finrank_prod, finrank_L₁]
  ring

/-- `ℂ₁`-linear isomorphism between bicomplex matrices `ℂ₂^{m × n}` and `L₁^{nm} ×_e L₁^{nm}`
relative to ordered bases `B₁` of `ℂ₁^n` and `B₂` of `ℂ₁^m`. -/
noncomputable def matrixEquivIdemOp {m n : ℕ}
    (B₁ : Module.Basis (Fin n) ℂ (ComplexVec n))
    (B₂ : Module.Basis (Fin m) ℂ (ComplexVec m)) :
    idemOpSubspace m n ≃ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex :=
  let toMatPair : (L₁ m n × L₁ m n) ≃ₗ[ℂ]
      (Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ) :=
    LinearEquiv.prodCongr (LinearMap.toMatrix B₁ B₂) (LinearMap.toMatrix B₁ B₂)
  let matPairToBicomplex :
      (Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ) ≃ₗ[ℂ]
        Matrix (Fin m) (Fin n) Bicomplex :=
    { toFun p := e₁ • embedComplexMat m n p.1 + e₂ • embedComplexMat m n p.2
      invFun A := (matMinus m n A, matPlus m n A)
      left_inv p := Prod.ext
        (Matrix.ext fun i j ↦ by
          simp [embedComplex_apply])
        (Matrix.ext fun i j ↦ by
          simp [embedComplex_apply])
      right_inv A := (mat_idem_decomp A).symm
      map_add' p q := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel
      map_smul' z p := by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
          smul_comm e₁ z, smul_comm e₂ z] }
  (prodEquivIdemOpSubspace m n).symm.trans (toMatPair.trans matPairToBicomplex)

/-- Matrix representation `[T]^{B₁}_{B₂} = e₁ [T₁]^{B₁}_{B₂} + e₂ [T₂]^{B₁}_{B₂}` for
`T = e₁ T₁ + e₂ T₂`. -/
theorem matrixEquivIdemOp_apply {m n : ℕ}
    (B₁ : Module.Basis (Fin n) ℂ (ComplexVec n))
    (B₂ : Module.Basis (Fin m) ℂ (ComplexVec m)) (T₁ T₂ : L₁ m n) :
    matrixEquivIdemOp B₁ B₂
        ⟨idemOp T₁ T₂, ⟨T₁, Set.mem_univ _, T₂, Set.mem_univ _, rfl⟩⟩ =
      e₁ • embedComplexMat m n (LinearMap.toMatrix B₁ B₂ T₁) +
        e₂ • embedComplexMat m n (LinearMap.toMatrix B₁ B₂ T₂) := by
  change (matrixEquivIdemOp B₁ B₂)
      (prodEquivIdemOpSubspace m n (T₁, T₂)) = _
  dsimp [matrixEquivIdemOp]
  rw [LinearEquiv.symm_apply_apply]

/-- Kernel decomposition: `ker (e₁ T₁ + e₂ T₂) = ker T₁ ×_e ker T₂` as `ℂ₁`-submodules. -/
theorem ker_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) :
    LinearMap.ker (idemOp T₁ T₂) =
      idemProdSubmodule (LinearMap.ker T₁) (LinearMap.ker T₂) := by
  ext ξ
  simp only [LinearMap.mem_ker, mem_idemProdSubmodule_iff]
  constructor
  · intro h
    have hm := congrArg (vecMinus m) h
    have hp := congrArg (vecPlus m) h
    simp only [vecMinus_idemOp, vecPlus_idemOp, map_zero] at hm hp
    exact ⟨hm, hp⟩
  · rintro ⟨h1, h2⟩
    apply vec_ext
    · simp [h1]
    · simp [h2]

/-- Set-level kernel decomposition `ker (e₁ T₁ + e₂ T₂) = ker T₁ ×_e ker T₂`. -/
theorem coe_ker_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) :
    (LinearMap.ker (idemOp T₁ T₂) : Set (BicomplexVec n)) =
      idemProdVec (LinearMap.ker T₁ : Set (ComplexVec n)) (LinearMap.ker T₂) := by
  rw [ker_idemOp, coe_idemProdSubmodule]

/-- Image decomposition: `Im (e₁ T₁ + e₂ T₂) = Im T₁ ×_e Im T₂` as `ℂ₁`-submodules. -/
theorem range_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) :
    LinearMap.range (idemOp T₁ T₂) =
      idemProdSubmodule (LinearMap.range T₁) (LinearMap.range T₂) := by
  ext η
  simp only [LinearMap.mem_range, mem_idemProdSubmodule_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨⟨vecMinus n ξ, by simp⟩, ⟨vecPlus n ξ, by simp⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨e₁ • embedComplexVec n x + e₂ • embedComplexVec n y, ?_⟩
    rw [idemOp_apply_idem, hx, hy, ← vec_idem_decomp]

/-- Set-level image decomposition `Im (e₁ T₁ + e₂ T₂) = Im T₁ ×_e Im T₂`. -/
theorem coe_range_idemOp {m n : ℕ} (T₁ T₂ : L₁ m n) :
    (LinearMap.range (idemOp T₁ T₂) : Set (BicomplexVec m)) =
      idemProdVec (LinearMap.range T₁ : Set (ComplexVec m)) (LinearMap.range T₂) := by
  rw [range_idemOp, coe_idemProdSubmodule]

end MatricesAndIdemOp

end Papers.arxiv_2503_18020
