module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Amita, Akhil Prakash, Mamta Amol
   Wagh, Suman Kumar, "Rank Of bicomplex matrices and system of algebraic equations",
   arXiv:2505.12295, https://arxiv.org/abs/2505.12295. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.Structure
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bicomplex Numbers, Idempotent Coordinates, and Matrix Subspaces

This module formalizes Section 1 (Definitions 1.1–1.7 and Theorems 1.8–1.9) of
`arXiv:2505.12295` (*Rank Of bicomplex matrices and system of algebraic equations*) on the
canonical quadratic-algebra carrier `Bicomplex := QuadraticAlgebra ℂ (-1) 0`.

## Main declarations

- `Papers.arxiv_2505_12295.Bicomplex`: bicomplex numbers `ℂ₂ = QuadraticAlgebra ℂ (-1) 0`.
- `Papers.arxiv_2505_12295.i₁`, `Papers.arxiv_2505_12295.i₂`: commuting imaginary units
  with `i₁ ^ 2 = -1` and `i₂ ^ 2 = -1`, plus the real 4-coordinate decomposition
  `bicomplex_real_decomp`.
- `Papers.arxiv_2505_12295.e₁`, `Papers.arxiv_2505_12295.e₂`: the two nontrivial
  orthogonal idempotents `(1 + i₁ * i₂) / 2` and `(1 - i₁ * i₂) / 2`, together with
  `isIdempotentElem_iff_four` proving that `0, 1, e₁, e₂` are the sole idempotents in `ℂ₂`,
  and `linearIndependent_e₁_e₂` proving `ℂ`-linear independence of `{e₁, e₂}`.
- `Papers.arxiv_2505_12295.comp1`, `Papers.arxiv_2505_12295.comp2`,
  `Papers.arxiv_2505_12295.idemEquiv`: idempotent components and the `ℂ`-algebra
  equivalence `Bicomplex ≃ₐ[ℂ] ℂ × ℂ`.
- `Papers.arxiv_2505_12295.vecComp1`, `Papers.arxiv_2505_12295.vecComp2`,
  `Papers.arxiv_2505_12295.embedE1`, `Papers.arxiv_2505_12295.embedE2`,
  `Papers.arxiv_2505_12295.vecIdemEquiv`: idempotent decomposition of `n → Bicomplex`
  (`ℂ₂ⁿ`) as a `ℂ`-algebra and `Bicomplex`-module.
- `Papers.arxiv_2505_12295.matComp1`, `Papers.arxiv_2505_12295.matComp2`,
  `Papers.arxiv_2505_12295.matIdemEquiv`: idempotent decomposition of bicomplex matrices.
- `Papers.arxiv_2505_12295.rowSpace`, `Papers.arxiv_2505_12295.colSpace`,
  `Papers.arxiv_2505_12295.rowRank`, `Papers.arxiv_2505_12295.colRank`,
  `Papers.arxiv_2505_12295.idemRowSpace`, `Papers.arxiv_2505_12295.idemColSpace`,
  `Papers.arxiv_2505_12295.idemRowRank`, `Papers.arxiv_2505_12295.idemColRank`:
  `ℂ`-linear row, column, and idempotent row/column spaces and ranks.
- `Papers.arxiv_2505_12295.rowSpace_le_idemRowSpace`,
  `Papers.arxiv_2505_12295.colSpace_le_idemColSpace`: inclusions of row/column spaces into
  the corresponding idempotent row/column spaces.

## Source correspondence

- `\label{21}` (Definition 1.1): `Bicomplex`, `i₁`, `i₂`, `bicomplex_real_decomp`, `e₁`, `e₂`,
  `isIdempotentElem_iff_four`, `linearIndependent_e₁_e₂`, `comp1`, `comp2`, `idemEquiv`.
- `\label{22}` (Definition 1.2): `vecComp1`, `vecComp2`, `embedE1`, `embedE2`, `vecIdemEquiv`,
  `vec_eq_embedE1_add_embedE2`, `vec_mul_e₁`, `vec_mul_e₂`.
- `\label{23}` (Definition 1.3): `matComp1`, `matComp2`, `matIdemEquiv`, `mat_eq_idem`.
- Definitions 1.4–1.6 & `\label{27}` (Definition 1.7): `rowSpace`, `colSpace`, `rowRank`,
  `colRank`, `idemRowSpace`, `idemColSpace`, `idemRowRank`, `idemColRank`.
- Theorem 1.8 & `\label{2120}` (Theorem 1.9): `rowSpace_le_idemRowSpace`,
  `colSpace_le_idemColSpace`.

## Formalization Notes

None in the sections covered by this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_12295

open Matrix

/-! ### Bicomplex numbers and idempotent representation -/

/-- The ring and `ℂ`-algebra of bicomplex numbers `ℂ₂ = {z₁ + i₂ z₂ : z₁, z₂ ∈ ℂ}` with
`i₂ ^ 2 = -1`, realized as `QuadraticAlgebra ℂ (-1) 0`. -/
abbrev Bicomplex : Type := QuadraticAlgebra ℂ (-1) 0

/-- First imaginary unit `i₁ ∈ ℂ₂`, embedding `Complex.I : ℂ`. -/
noncomputable def i₁ : Bicomplex := algebraMap ℂ Bicomplex Complex.I

/-- Second imaginary unit `i₂ ∈ ℂ₂`, the quadratic generator `ω` satisfying `i₂ ^ 2 = -1`. -/
def i₂ : Bicomplex := QuadraticAlgebra.omega

/-- Definitional formula for `i₁`. -/
theorem i₁_def : i₁ = algebraMap ℂ Bicomplex Complex.I := rfl

/-- Definitional formula for `i₂`. -/
theorem i₂_def : i₂ = (QuadraticAlgebra.omega : Bicomplex) := rfl

/-- The first imaginary unit satisfies `i₁ ^ 2 = -1`. -/
@[simp]
theorem i₁_sq : i₁ ^ 2 = -1 := by
  rw [i₁_def, ← map_pow, Complex.I_sq, map_neg, map_one]

/-- The second imaginary unit satisfies `i₂ ^ 2 = -1`. -/
@[simp]
theorem i₂_sq : i₂ ^ 2 = -1 := by
  rw [i₂_def, sq, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, add_zero,
    ← Algebra.algebraMap_eq_smul_one, map_neg, map_one]

/-- Every bicomplex number `ξ` decomposes over `ℝ` in the basis `{1, i₁, i₂, i₁ * i₂}`. -/
theorem bicomplex_real_decomp (ξ : Bicomplex) :
    ∃ u₁ u₂ u₃ u₄ : ℝ,
      ξ = algebraMap ℂ Bicomplex (u₁ : ℂ) + algebraMap ℂ Bicomplex (u₂ : ℂ) * i₁ +
        algebraMap ℂ Bicomplex (u₃ : ℂ) * i₂ +
        algebraMap ℂ Bicomplex (u₄ : ℂ) * (i₁ * i₂) := by
  refine ⟨ξ.re.re, ξ.re.im, ξ.im.re, ξ.im.im, ?_⟩
  ext <;> simp [i₁_def, i₂_def]

/-- First nontrivial idempotent `e₁ = (1 + i₁ * i₂) / 2` in `ℂ₂`. -/
noncomputable def e₁ : Bicomplex := ⟨1 / 2, Complex.I / 2⟩

/-- Second nontrivial idempotent `e₂ = (1 - i₁ * i₂) / 2` in `ℂ₂`. -/
noncomputable def e₂ : Bicomplex := ⟨1 / 2, -Complex.I / 2⟩

/-- Definitional coordinates of `e₁`. -/
theorem e₁_def : e₁ = (⟨1 / 2, Complex.I / 2⟩ : Bicomplex) := rfl

/-- Definitional coordinates of `e₂`. -/
theorem e₂_def : e₂ = (⟨1 / 2, -Complex.I / 2⟩ : Bicomplex) := rfl

/-- Algebraic formula `e₁ = (1 + i₁ * i₂) / 2`. -/
theorem e₁_eq : e₁ = (2⁻¹ : ℂ) • (1 + i₁ * i₂) := by
  rw [e₁_def, i₁_def, i₂_def, Algebra.algebraMap_eq_smul_one]
  apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    div_eq_inv_mul]

/-- Algebraic formula `e₂ = (1 - i₁ * i₂) / 2`. -/
theorem e₂_eq : e₂ = (2⁻¹ : ℂ) • (1 - i₁ * i₂) := by
  rw [e₂_def, i₁_def, i₂_def, Algebra.algebraMap_eq_smul_one]
  apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    div_eq_inv_mul]

/-- Quadratic conjugation exchanges `e₁` and `e₂`. -/
@[simp]
theorem star_e₁ : star e₁ = e₂ := by
  apply QuadraticAlgebra.ext <;> simp [e₁_def, e₂_def]; ring

/-- Quadratic conjugation exchanges `e₂` and `e₁`. -/
@[simp]
theorem star_e₂ : star e₂ = e₁ := by
  apply QuadraticAlgebra.ext <;> simp [e₁_def, e₂_def]; ring

/-- Trace of `e₁` over `ℂ`. -/
@[simp]
theorem trace_e₁ : QuadraticAlgebra.trace e₁ = 1 := by
  simp [QuadraticAlgebra.trace_def, e₁_def]

/-- Norm of `e₁` over `ℂ`. -/
@[simp]
theorem norm_e₁ : QuadraticAlgebra.norm e₁ = 0 := by
  rw [QuadraticAlgebra.norm_def, e₁_def]
  ring_nf
  simp

/-- `e₁` is idempotent: `e₁ * e₁ = e₁`. -/
@[simp]
theorem e₁_mul_e₁ : e₁ * e₁ = e₁ :=
  QuadraticAlgebra.isIdempotentElem_of_trace_one_norm_zero trace_e₁ norm_e₁

/-- `e₂` is idempotent: `e₂ * e₂ = e₂`. -/
@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by
  rw [← star_e₁]
  exact QuadraticAlgebra.isIdempotentElem_star_of_trace_one_norm_zero trace_e₁ norm_e₁

/-- `e₁` and `e₂` are orthogonal: `e₁ * e₂ = 0`. -/
@[simp]
theorem e₁_mul_e₂ : e₁ * e₂ = 0 := by
  rw [← star_e₁]
  exact QuadraticAlgebra.mul_star_eq_zero_of_norm_zero norm_e₁

/-- `e₂` and `e₁` are orthogonal: `e₂ * e₁ = 0`. -/
@[simp]
theorem e₂_mul_e₁ : e₂ * e₁ = 0 := by
  rw [mul_comm, e₁_mul_e₂]

/-- `e₁` and `e₂` sum to `1`. -/
@[simp]
theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  rw [← star_e₁]
  exact QuadraticAlgebra.add_star_eq_one_of_trace_one trace_e₁

/-- `e₁` is nonzero. -/
theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  norm_num [e₁_def] at this

/-- `e₂` is nonzero. -/
theorem e₂_ne_zero : e₂ ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  norm_num [e₂_def] at this

/-- `e₁` is not `1`. -/
theorem e₁_ne_one : e₁ ≠ 1 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  simp [e₁_def, QuadraticAlgebra.re_one] at this

/-- `e₂` is not `1`. -/
theorem e₂_ne_one : e₂ ≠ 1 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  simp [e₂_def, QuadraticAlgebra.re_one] at this

/-- `e₁` and `e₂` are distinct. -/
theorem e₁_ne_e₂ : e₁ ≠ e₂ := by
  intro h
  have := congrArg (fun z : Bicomplex ↦ z.im.im) h
  norm_num [e₁_def, e₂_def] at this

/-- Classification of idempotents in `ℂ₂`: `0`, `1`, `e₁`, and `e₂` are the precisely four
idempotent elements of `Bicomplex`. -/
theorem isIdempotentElem_iff_four (z : Bicomplex) :
    IsIdempotentElem z ↔ z = 0 ∨ z = 1 ∨ z = e₁ ∨ z = e₂ := by
  rw [QuadraticAlgebra.isIdempotentElem_iff_of_isDomain]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | ⟨htr, hnm⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [QuadraticAlgebra.trace_def, zero_mul, add_zero] at htr
      rw [QuadraticAlgebra.norm_def] at hnm
      have hre : z.re = 1 / 2 := by linear_combination (1 / 2 : ℂ) * htr
      have him_sq : z.im ^ 2 = (Complex.I / 2) ^ 2 := by
        rw [hre] at hnm
        ring_nf at hnm ⊢
        rw [Complex.I_sq]
        linear_combination hnm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
      · exact Or.inr (Or.inr (Or.inl (QuadraticAlgebra.ext hre him)))
      · exact Or.inr (Or.inr (Or.inr (QuadraticAlgebra.ext hre (by simp [e₂_def, him, neg_div]))))
  · rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨trace_e₁, norm_e₁⟩)
    · exact Or.inr (Or.inr ⟨by rw [← star_e₁, QuadraticAlgebra.trace_star, trace_e₁],
        by rw [← star_e₁, QuadraticAlgebra.norm_star, norm_e₁]⟩)

/-- `{e₁, e₂}` is `ℂ`-linearly independent in `Bicomplex`. -/
theorem linearIndependent_e₁_e₂ : LinearIndependent ℂ ![e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrArg (fun z : Bicomplex ↦ z * e₁) hc
  have h2 := congrArg (fun z : Bicomplex ↦ z * e₂) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul,
    smul_mul_assoc, e₁_mul_e₁, e₂_mul_e₁, e₁_mul_e₂, e₂_mul_e₂, smul_zero, add_zero, zero_add,
    zero_mul] at h1 h2
  intro i
  fin_cases i
  · by_contra h0
    have h0' : c 0 ≠ 0 := h0
    have h1' := congrArg (fun x : Bicomplex ↦ (c 0)⁻¹ • x) h1
    rw [smul_zero, smul_smul, inv_mul_cancel₀ h0', one_smul] at h1'
    exact e₁_ne_zero h1'
  · by_contra h0
    have h0' : c 1 ≠ 0 := h0
    have h2' := congrArg (fun x : Bicomplex ↦ (c 1)⁻¹ • x) h2
    rw [smul_zero, smul_smul, inv_mul_cancel₀ h0', one_smul] at h2'
    exact e₂_ne_zero h2'

/-- First idempotent component `¹ξ = z₁ - i₁ z₂` of `ξ = z₁ + i₂ z₂`. -/
noncomputable def comp1 (ξ : Bicomplex) : ℂ := ξ.re - Complex.I * ξ.im

/-- Second idempotent component `²ξ = z₁ + i₁ z₂` of `ξ = z₁ + i₂ z₂`. -/
noncomputable def comp2 (ξ : Bicomplex) : ℂ := ξ.re + Complex.I * ξ.im

/-- Definitional formula for `comp1`. -/
theorem comp1_def (ξ : Bicomplex) : comp1 ξ = ξ.re - Complex.I * ξ.im := rfl

/-- Definitional formula for `comp2`. -/
theorem comp2_def (ξ : Bicomplex) : comp2 ξ = ξ.re + Complex.I * ξ.im := rfl

/-- The canonical `ℂ`-algebra splitting `Bicomplex ≃ₐ[ℂ] ℂ × ℂ` induced by `e₁` and `e₂`. -/
noncomputable def idemEquiv : Bicomplex ≃ₐ[ℂ] ℂ × ℂ :=
  QuadraticAlgebra.algEquivProdOfTraceOneNormZero e₁ trace_e₁ norm_e₁

private theorem trace_mul_e₁ (ξ : Bicomplex) :
    QuadraticAlgebra.trace (ξ * e₁) = comp1 ξ := by
  rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul, e₁_def, comp1_def]
  ring

private theorem trace_mul_e₂ (ξ : Bicomplex) :
    QuadraticAlgebra.trace (ξ * e₂) = comp2 ξ := by
  rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.re_mul, e₂_def, comp2_def]
  ring

/-- Forward application of `idemEquiv` extracts `(comp1 ξ, comp2 ξ)`. -/
@[simp, grind =]
theorem idemEquiv_apply (ξ : Bicomplex) : idemEquiv ξ = (comp1 ξ, comp2 ξ) := by
  rw [idemEquiv, QuadraticAlgebra.algEquivProdOfTraceOneNormZero_apply, star_e₁,
    trace_mul_e₁, trace_mul_e₂]

/-- Inverse application of `idemEquiv` forms `a • e₁ + b • e₂`. -/
@[simp, grind =]
theorem idemEquiv_symm_apply (p : ℂ × ℂ) : idemEquiv.symm p = p.1 • e₁ + p.2 • e₂ := by
  rw [idemEquiv, QuadraticAlgebra.algEquivProdOfTraceOneNormZero_symm_apply, star_e₁]

/-- Every bicomplex number equals `comp1 ξ • e₁ + comp2 ξ • e₂`. -/
theorem eq_comp1_smul_e₁_add_comp2_smul_e₂ (ξ : Bicomplex) :
    ξ = comp1 ξ • e₁ + comp2 ξ • e₂ := by
  simpa using (idemEquiv.symm_apply_apply ξ).symm

/-- Two bicomplex numbers are equal iff both idempotent components agree. -/
theorem ext_comp {ξ η : Bicomplex} : ξ = η ↔ comp1 ξ = comp1 η ∧ comp2 ξ = comp2 η := by
  rw [← idemEquiv.injective.eq_iff, idemEquiv_apply, idemEquiv_apply, Prod.ext_iff]

@[simp, grind =]
theorem comp1_zero : comp1 0 = 0 := by
  simpa using congrArg Prod.fst (map_zero idemEquiv)

@[simp, grind =]
theorem comp2_zero : comp2 0 = 0 := by
  simpa using congrArg Prod.snd (map_zero idemEquiv)

@[simp, grind =]
theorem comp1_one : comp1 1 = 1 := by
  simpa using congrArg Prod.fst (map_one idemEquiv)

@[simp, grind =]
theorem comp2_one : comp2 1 = 1 := by
  simpa using congrArg Prod.snd (map_one idemEquiv)

@[simp, grind =]
theorem comp1_add (ξ η : Bicomplex) : comp1 (ξ + η) = comp1 ξ + comp1 η := by
  simpa using congrArg Prod.fst (map_add idemEquiv ξ η)

@[simp, grind =]
theorem comp2_add (ξ η : Bicomplex) : comp2 (ξ + η) = comp2 ξ + comp2 η := by
  simpa using congrArg Prod.snd (map_add idemEquiv ξ η)

@[simp, grind =]
theorem comp1_neg (ξ : Bicomplex) : comp1 (-ξ) = -comp1 ξ := by
  simpa using congrArg Prod.fst (map_neg idemEquiv ξ)

@[simp, grind =]
theorem comp2_neg (ξ : Bicomplex) : comp2 (-ξ) = -comp2 ξ := by
  simpa using congrArg Prod.snd (map_neg idemEquiv ξ)

@[simp, grind =]
theorem comp1_sub (ξ η : Bicomplex) : comp1 (ξ - η) = comp1 ξ - comp1 η := by
  simpa using congrArg Prod.fst (map_sub idemEquiv ξ η)

@[simp, grind =]
theorem comp2_sub (ξ η : Bicomplex) : comp2 (ξ - η) = comp2 ξ - comp2 η := by
  simpa using congrArg Prod.snd (map_sub idemEquiv ξ η)

@[simp, grind =]
theorem comp1_mul (ξ η : Bicomplex) : comp1 (ξ * η) = comp1 ξ * comp1 η := by
  simpa using congrArg Prod.fst (map_mul idemEquiv ξ η)

@[simp, grind =]
theorem comp2_mul (ξ η : Bicomplex) : comp2 (ξ * η) = comp2 ξ * comp2 η := by
  simpa using congrArg Prod.snd (map_mul idemEquiv ξ η)

@[simp, grind =]
theorem comp1_smul (c : ℂ) (ξ : Bicomplex) : comp1 (c • ξ) = c * comp1 ξ := by
  have h := congrArg Prod.fst (map_smul idemEquiv c ξ)
  simp only [idemEquiv_apply, Prod.smul_fst, smul_eq_mul] at h
  exact h

@[simp, grind =]
theorem comp2_smul (c : ℂ) (ξ : Bicomplex) : comp2 (c • ξ) = c * comp2 ξ := by
  have h := congrArg Prod.snd (map_smul idemEquiv c ξ)
  simp only [idemEquiv_apply, Prod.smul_snd, smul_eq_mul] at h
  exact h

@[simp, grind =]
theorem comp1_e₁ : comp1 e₁ = 1 := by
  rw [comp1_def, e₁_def]
  ring_nf
  norm_num

@[simp, grind =]
theorem comp2_e₁ : comp2 e₁ = 0 := by
  rw [comp2_def, e₁_def]
  ring_nf
  simp

@[simp, grind =]
theorem comp1_e₂ : comp1 e₂ = 0 := by
  rw [comp1_def, e₂_def]
  ring_nf
  simp

@[simp, grind =]
theorem comp2_e₂ : comp2 e₂ = 1 := by
  rw [comp2_def, e₂_def]
  ring_nf
  norm_num

@[simp]
theorem comp1_algebraMap (c : ℂ) : comp1 (algebraMap ℂ Bicomplex c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, comp1_smul, comp1_one, mul_one]

@[simp]
theorem comp2_algebraMap (c : ℂ) : comp2 (algebraMap ℂ Bicomplex c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, comp2_smul, comp2_one, mul_one]

/-! ### Cartesian product `ℂ₂ⁿ` and idempotent decomposition -/

section VectorSpace

variable {n : Type*}

/-- First idempotent component vector `(¹ξ₁, …, ¹ξₙ) ∈ ℂⁿ` of `x : n → Bicomplex`. -/
noncomputable def vecComp1 (x : n → Bicomplex) : n → ℂ := fun i ↦ comp1 (x i)

/-- Second idempotent component vector `(²ξ₁, …, ²ξₙ) ∈ ℂⁿ` of `x : n → Bicomplex`. -/
noncomputable def vecComp2 (x : n → Bicomplex) : n → ℂ := fun i ↦ comp2 (x i)

/-- Definitional formula for `vecComp1`. -/
theorem vecComp1_def (x : n → Bicomplex) : vecComp1 x = fun i ↦ comp1 (x i) := rfl

/-- Definitional formula for `vecComp2`. -/
theorem vecComp2_def (x : n → Bicomplex) : vecComp2 x = fun i ↦ comp2 (x i) := rfl

@[simp, grind =]
theorem vecComp1_apply (x : n → Bicomplex) (i : n) : vecComp1 x i = comp1 (x i) := rfl

@[simp, grind =]
theorem vecComp2_apply (x : n → Bicomplex) (i : n) : vecComp2 x i = comp2 (x i) := rfl

/-- `ℂ`-linear embedding of `ℂⁿ` onto the `e₁`-factor `(ℂⁿ) e₁ ⊆ ℂ₂ⁿ`. -/
noncomputable def embedE1 : (n → ℂ) →ₗ[ℂ] (n → Bicomplex) where
  toFun v i := v i • e₁
  map_add' u v := by funext i; simp [add_smul]
  map_smul' c v := by funext i; simp [smul_smul]

/-- `ℂ`-linear embedding of `ℂⁿ` onto the `e₂`-factor `(ℂⁿ) e₂ ⊆ ℂ₂ⁿ`. -/
noncomputable def embedE2 : (n → ℂ) →ₗ[ℂ] (n → Bicomplex) where
  toFun v i := v i • e₂
  map_add' u v := by funext i; simp [add_smul]
  map_smul' c v := by funext i; simp [smul_smul]

@[simp, grind =]
theorem embedE1_apply (v : n → ℂ) (i : n) : embedE1 v i = v i • e₁ := rfl

@[simp, grind =]
theorem embedE2_apply (v : n → ℂ) (i : n) : embedE2 v i = v i • e₂ := rfl

/-- `embedE1` is injective. -/
theorem embedE1_injective : Function.Injective (embedE1 (n := n)) := by
  intro u v h
  funext i
  have hi := congrArg (fun w : n → Bicomplex ↦ comp1 (w i)) h
  simpa using hi

/-- `embedE2` is injective. -/
theorem embedE2_injective : Function.Injective (embedE2 (n := n)) := by
  intro u v h
  funext i
  have hi := congrArg (fun w : n → Bicomplex ↦ comp2 (w i)) h
  simpa using hi

/-- The `e₁`-factor and `e₂`-factor of `ℂ₂ⁿ` are disjoint as `ℂ`-submodules. -/
theorem disjoint_range_embedE1_embedE2 :
    Disjoint (LinearMap.range (embedE1 (n := n))) (LinearMap.range (embedE2 (n := n))) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  funext i
  have h1 := congrArg (fun w : n → Bicomplex ↦ comp1 (w i)) hv
  simp only [embedE2_apply, comp1_smul, comp1_e₂, mul_zero, embedE1_apply, comp1_e₁,
    mul_one] at h1
  simp [← h1]

/-- Unique idempotent decomposition of `x ∈ ℂ₂ⁿ` as
`embedE1 (vecComp1 x) + embedE2 (vecComp2 x)`. -/
theorem vec_eq_embedE1_add_embedE2 (x : n → Bicomplex) :
    x = embedE1 (vecComp1 x) + embedE2 (vecComp2 x) := by
  funext i
  exact eq_comp1_smul_e₁_add_comp2_smul_e₂ (x i)

/-- `ℂ`-algebra equivalence `(n → Bicomplex) ≃ₐ[ℂ] (n → ℂ) × (n → ℂ)` matching the component
splitting of `ℂ₂ⁿ`. -/
noncomputable def vecIdemEquiv (n : Type*) :
    (n → Bicomplex) ≃ₐ[ℂ] (n → ℂ) × (n → ℂ) where
  toFun x := (vecComp1 x, vecComp2 x)
  invFun p := embedE1 p.1 + embedE2 p.2
  left_inv x := (vec_eq_embedE1_add_embedE2 x).symm
  right_inv p := by
    ext i <;> simp
  map_mul' x y := by
    ext i <;> simp
  map_add' x y := by
    ext i <;> simp
  commutes' c := by
    ext i <;> simp

@[simp, grind =]
theorem vecIdemEquiv_apply (x : n → Bicomplex) :
    vecIdemEquiv n x = (vecComp1 x, vecComp2 x) := rfl

@[simp, grind =]
theorem vecIdemEquiv_symm_apply (p : (n → ℂ) × (n → ℂ)) :
    (vecIdemEquiv n).symm p = embedE1 p.1 + embedE2 p.2 := rfl

@[simp]
theorem vecComp1_embedE1 (v : n → ℂ) : vecComp1 (embedE1 v) = v := by
  funext i; simp

@[simp]
theorem vecComp2_embedE1 (v : n → ℂ) : vecComp2 (embedE1 v) = 0 := by
  funext i; simp

@[simp]
theorem vecComp1_embedE2 (v : n → ℂ) : vecComp1 (embedE2 v) = 0 := by
  funext i; simp

@[simp]
theorem vecComp2_embedE2 (v : n → ℂ) : vecComp2 (embedE2 v) = v := by
  funext i; simp

@[simp]
theorem vecComp1_zero : vecComp1 (0 : n → Bicomplex) = 0 := by funext i; simp

@[simp]
theorem vecComp2_zero : vecComp2 (0 : n → Bicomplex) = 0 := by funext i; simp

@[simp]
theorem vecComp1_add (x y : n → Bicomplex) :
    vecComp1 (x + y) = vecComp1 x + vecComp1 y := by funext i; simp

@[simp]
theorem vecComp2_add (x y : n → Bicomplex) :
    vecComp2 (x + y) = vecComp2 x + vecComp2 y := by funext i; simp

@[simp]
theorem vecComp1_sub (x y : n → Bicomplex) :
    vecComp1 (x - y) = vecComp1 x - vecComp1 y := by funext i; simp

@[simp]
theorem vecComp2_sub (x y : n → Bicomplex) :
    vecComp2 (x - y) = vecComp2 x - vecComp2 y := by funext i; simp

@[simp]
theorem vecComp1_smul (c : ℂ) (x : n → Bicomplex) :
    vecComp1 (c • x) = c • vecComp1 x := by funext i; simp

@[simp]
theorem vecComp2_smul (c : ℂ) (x : n → Bicomplex) :
    vecComp2 (c • x) = c • vecComp2 x := by funext i; simp

/-- Two elements of `ℂ₂ⁿ` are equal iff their two idempotent component vectors coincide. -/
theorem vec_ext_comp {x y : n → Bicomplex} :
    x = y ↔ vecComp1 x = vecComp1 y ∧ vecComp2 x = vecComp2 y := by
  rw [← (vecIdemEquiv n).injective.eq_iff, vecIdemEquiv_apply, vecIdemEquiv_apply, Prod.ext_iff]

/-- Componentwise product with `e₁` in `ℂ₂ⁿ`: `x * (fun _ ↦ e₁) = embedE1 (vecComp1 x)`. -/
theorem vec_mul_e₁ (x : n → Bicomplex) :
    x * (fun _ ↦ e₁) = embedE1 (vecComp1 x) := by
  funext i
  rw [Pi.mul_apply, embedE1_apply, vecComp1_apply, ext_comp]
  simp

/-- Componentwise product with `e₂` in `ℂ₂ⁿ`: `x * (fun _ ↦ e₂) = embedE2 (vecComp2 x)`. -/
theorem vec_mul_e₂ (x : n → Bicomplex) :
    x * (fun _ ↦ e₂) = embedE2 (vecComp2 x) := by
  funext i
  rw [Pi.mul_apply, embedE2_apply, vecComp2_apply, ext_comp]
  simp

/-- Scalar multiplication by `κ ∈ ℂ₂` acts componentwise on `ℂ₂ⁿ` as `(κ * x i)`. -/
theorem bicomplex_smul_eq_mul (κ : Bicomplex) (x : n → Bicomplex) :
    κ • x = (fun _ ↦ κ) * x := rfl

/-- Over `ℂ`, the space `ℂ₂ⁿ` has dimension `2 * Fintype.card n`. -/
theorem finrank_bicomplex_fun (n : Type*) [Fintype n] :
    Module.finrank ℂ (n → Bicomplex) = 2 * Fintype.card n := by
  rw [(vecIdemEquiv n).toLinearEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, two_mul]

end VectorSpace

/-! ### Bicomplex matrices and idempotent decomposition -/

section Matrices

variable {m n k : Type*}

/-- First idempotent matrix component `¹A = [¹ξᵢⱼ]` of a bicomplex matrix `A`. -/
noncomputable def matComp1 (A : Matrix m n Bicomplex) : Matrix m n ℂ := A.map comp1

/-- Second idempotent matrix component `²A = [²ξᵢⱼ]` of a bicomplex matrix `A`. -/
noncomputable def matComp2 (A : Matrix m n Bicomplex) : Matrix m n ℂ := A.map comp2

/-- Definitional formula for `matComp1`. -/
theorem matComp1_def (A : Matrix m n Bicomplex) : matComp1 A = A.map comp1 := rfl

/-- Definitional formula for `matComp2`. -/
theorem matComp2_def (A : Matrix m n Bicomplex) : matComp2 A = A.map comp2 := rfl

@[simp, grind =]
theorem matComp1_apply (A : Matrix m n Bicomplex) (i : m) (j : n) :
    matComp1 A i j = comp1 (A i j) := rfl

@[simp, grind =]
theorem matComp2_apply (A : Matrix m n Bicomplex) (i : m) (j : n) :
    matComp2 A i j = comp2 (A i j) := rfl

/-- Embed a complex matrix into `e₁ · ℂ^{m × n}`. -/
noncomputable def matEmbedE1 (M : Matrix m n ℂ) : Matrix m n Bicomplex :=
  M.map (· • e₁)

/-- Embed a complex matrix into `e₂ · ℂ^{m × n}`. -/
noncomputable def matEmbedE2 (M : Matrix m n ℂ) : Matrix m n Bicomplex :=
  M.map (· • e₂)

@[simp, grind =]
theorem matEmbedE1_apply (M : Matrix m n ℂ) (i : m) (j : n) :
    matEmbedE1 M i j = M i j • e₁ := rfl

@[simp, grind =]
theorem matEmbedE2_apply (M : Matrix m n ℂ) (i : m) (j : n) :
    matEmbedE2 M i j = M i j • e₂ := rfl

/-- Every bicomplex matrix decomposes uniquely as
`matEmbedE1 (matComp1 A) + matEmbedE2 (matComp2 A)`. -/
theorem mat_eq_idem (A : Matrix m n Bicomplex) :
    A = matEmbedE1 (matComp1 A) + matEmbedE2 (matComp2 A) := by
  ext1 i j
  exact eq_comp1_smul_e₁_add_comp2_smul_e₂ (A i j)

/-- `ℂ`-linear equivalence `Matrix m n Bicomplex ≃ₗ[ℂ] Matrix m n ℂ × Matrix m n ℂ`. -/
noncomputable def matIdemEquiv (m n : Type*) :
    Matrix m n Bicomplex ≃ₗ[ℂ] Matrix m n ℂ × Matrix m n ℂ where
  toFun A := (matComp1 A, matComp2 A)
  invFun p := matEmbedE1 p.1 + matEmbedE2 p.2
  left_inv A := (mat_eq_idem A).symm
  right_inv p := by ext i j <;> simp
  map_add' A B := by ext i j <;> simp
  map_smul' c A := by ext i j <;> simp

@[simp, grind =]
theorem matIdemEquiv_apply (A : Matrix m n Bicomplex) :
    matIdemEquiv m n A = (matComp1 A, matComp2 A) := rfl

@[simp, grind =]
theorem matIdemEquiv_symm_apply (p : Matrix m n ℂ × Matrix m n ℂ) :
    (matIdemEquiv m n).symm p = matEmbedE1 p.1 + matEmbedE2 p.2 := rfl

@[simp]
theorem matComp1_row (A : Matrix m n Bicomplex) (i : m) :
    (matComp1 A).row i = vecComp1 (A.row i) := rfl

@[simp]
theorem matComp2_row (A : Matrix m n Bicomplex) (i : m) :
    (matComp2 A).row i = vecComp2 (A.row i) := rfl

@[simp]
theorem matComp1_col (A : Matrix m n Bicomplex) (j : n) :
    (matComp1 A).col j = vecComp1 (A.col j) := rfl

@[simp]
theorem matComp2_col (A : Matrix m n Bicomplex) (j : n) :
    (matComp2 A).col j = vecComp2 (A.col j) := rfl

@[simp]
theorem matComp1_zero : matComp1 (0 : Matrix m n Bicomplex) = 0 := by ext i j; simp

@[simp]
theorem matComp2_zero : matComp2 (0 : Matrix m n Bicomplex) = 0 := by ext i j; simp

@[simp]
theorem matComp1_add (A B : Matrix m n Bicomplex) :
    matComp1 (A + B) = matComp1 A + matComp1 B := by ext i j; simp

@[simp]
theorem matComp2_add (A B : Matrix m n Bicomplex) :
    matComp2 (A + B) = matComp2 A + matComp2 B := by ext i j; simp

@[simp]
theorem matComp1_smul (c : ℂ) (A : Matrix m n Bicomplex) :
    matComp1 (c • A) = c • matComp1 A := by ext i j; simp

@[simp]
theorem matComp2_smul (c : ℂ) (A : Matrix m n Bicomplex) :
    matComp2 (c • A) = c • matComp2 A := by ext i j; simp

@[simp]
theorem matComp1_mul [Fintype n] (A : Matrix m n Bicomplex) (B : Matrix n k Bicomplex) :
    matComp1 (A * B) = matComp1 A * matComp1 B := by
  ext i j
  simp only [matComp1_apply, Matrix.mul_apply]
  have h := congrArg Prod.fst (map_sum idemEquiv (fun l ↦ A i l * B l j) Finset.univ)
  simp only [idemEquiv_apply, Prod.fst_sum, comp1_mul] at h
  exact h

@[simp]
theorem matComp2_mul [Fintype n] (A : Matrix m n Bicomplex) (B : Matrix n k Bicomplex) :
    matComp2 (A * B) = matComp2 A * matComp2 B := by
  ext i j
  simp only [matComp2_apply, Matrix.mul_apply]
  have h := congrArg Prod.snd (map_sum idemEquiv (fun l ↦ A i l * B l j) Finset.univ)
  simp only [idemEquiv_apply, Prod.snd_sum, comp2_mul] at h
  exact h

@[simp]
theorem vecComp1_mulVec [Fintype n] (A : Matrix m n Bicomplex) (x : n → Bicomplex) :
    vecComp1 (A *ᵥ x) = matComp1 A *ᵥ vecComp1 x := by
  ext i
  simp only [vecComp1_apply, Matrix.mulVec, dotProduct]
  have h := congrArg Prod.fst (map_sum idemEquiv (fun j ↦ A i j * x j) Finset.univ)
  simp only [idemEquiv_apply, Prod.fst_sum, comp1_mul] at h
  exact h

@[simp]
theorem vecComp2_mulVec [Fintype n] (A : Matrix m n Bicomplex) (x : n → Bicomplex) :
    vecComp2 (A *ᵥ x) = matComp2 A *ᵥ vecComp2 x := by
  ext i
  simp only [vecComp2_apply, Matrix.mulVec, dotProduct]
  have h := congrArg Prod.snd (map_sum idemEquiv (fun j ↦ A i j * x j) Finset.univ)
  simp only [idemEquiv_apply, Prod.snd_sum, comp2_mul] at h
  exact h

/-- Multiplication of a bicomplex matrix by a vector splits componentwise in idempotent form. -/
theorem mulVec_eq_idem [Fintype n] (A : Matrix m n Bicomplex) (x : n → Bicomplex) :
    A *ᵥ x = embedE1 (matComp1 A *ᵥ vecComp1 x) + embedE2 (matComp2 A *ᵥ vecComp2 x) := by
  rw [vec_eq_embedE1_add_embedE2 (A *ᵥ x), vecComp1_mulVec, vecComp2_mulVec]

/-! ### Row, column, and idempotent spaces and ranks -/

/-- Row space of a bicomplex matrix `A` over `ℂ` inside `ℂ₂ⁿ`. -/
noncomputable def rowSpace (A : Matrix m n Bicomplex) : Submodule ℂ (n → Bicomplex) :=
  Submodule.span ℂ (Set.range A.row)

/-- Column space of a bicomplex matrix `A` over `ℂ` inside `ℂ₂ᵐ`. -/
noncomputable def colSpace (A : Matrix m n Bicomplex) : Submodule ℂ (m → Bicomplex) :=
  Submodule.span ℂ (Set.range A.col)

/-- Row rank `ρ_r(A)` of a bicomplex matrix `A`. -/
noncomputable def rowRank (A : Matrix m n Bicomplex) : ℕ :=
  Module.finrank ℂ (rowSpace A)

/-- Column rank `ρ_c(A)` of a bicomplex matrix `A`. -/
noncomputable def colRank (A : Matrix m n Bicomplex) : ℕ :=
  Module.finrank ℂ (colSpace A)

/-- Idempotent row space `(row space of ¹A) e₁ + (row space of ²A) e₂` of `A` over `ℂ`. -/
noncomputable def idemRowSpace (A : Matrix m n Bicomplex) : Submodule ℂ (n → Bicomplex) :=
  (Submodule.span ℂ (Set.range (matComp1 A).row)).map embedE1 ⊔
    (Submodule.span ℂ (Set.range (matComp2 A).row)).map embedE2

/-- Idempotent column space `(column space of ¹A) e₁ + (column space of ²A) e₂` of `A` over `ℂ`. -/
noncomputable def idemColSpace (A : Matrix m n Bicomplex) : Submodule ℂ (m → Bicomplex) :=
  (Submodule.span ℂ (Set.range (matComp1 A).col)).map embedE1 ⊔
    (Submodule.span ℂ (Set.range (matComp2 A).col)).map embedE2

/-- Idempotent row rank `ρ_{ir}(A)` of a bicomplex matrix `A`. -/
noncomputable def idemRowRank (A : Matrix m n Bicomplex) : ℕ :=
  Module.finrank ℂ (idemRowSpace A)

/-- Idempotent column rank `ρ_{ic}(A)` of a bicomplex matrix `A`. -/
noncomputable def idemColRank (A : Matrix m n Bicomplex) : ℕ :=
  Module.finrank ℂ (idemColSpace A)

/-- Definitional formula for `rowSpace`. -/
theorem rowSpace_def (A : Matrix m n Bicomplex) :
    rowSpace A = Submodule.span ℂ (Set.range A.row) := rfl

/-- Definitional formula for `colSpace`. -/
theorem colSpace_def (A : Matrix m n Bicomplex) :
    colSpace A = Submodule.span ℂ (Set.range A.col) := rfl

/-- Definitional formula for `idemRowSpace`. -/
theorem idemRowSpace_def (A : Matrix m n Bicomplex) :
    idemRowSpace A =
      (Submodule.span ℂ (Set.range (matComp1 A).row)).map embedE1 ⊔
        (Submodule.span ℂ (Set.range (matComp2 A).row)).map embedE2 := rfl

/-- Definitional formula for `idemColSpace`. -/
theorem idemColSpace_def (A : Matrix m n Bicomplex) :
    idemColSpace A =
      (Submodule.span ℂ (Set.range (matComp1 A).col)).map embedE1 ⊔
        (Submodule.span ℂ (Set.range (matComp2 A).col)).map embedE2 := rfl

/-- Definitional formula for `rowRank`. -/
theorem rowRank_def (A : Matrix m n Bicomplex) :
    rowRank A = Module.finrank ℂ (rowSpace A) := rfl

/-- Definitional formula for `colRank`. -/
theorem colRank_def (A : Matrix m n Bicomplex) :
    colRank A = Module.finrank ℂ (colSpace A) := rfl

/-- Definitional formula for `idemRowRank`. -/
theorem idemRowRank_def (A : Matrix m n Bicomplex) :
    idemRowRank A = Module.finrank ℂ (idemRowSpace A) := rfl

/-- Definitional formula for `idemColRank`. -/
theorem idemColRank_def (A : Matrix m n Bicomplex) :
    idemColRank A = Module.finrank ℂ (idemColSpace A) := rfl

/-- Membership characterization for `idemRowSpace A` as sums `embedE1 u + embedE2 v`. -/
theorem mem_idemRowSpace_iff (A : Matrix m n Bicomplex) (x : n → Bicomplex) :
    x ∈ idemRowSpace A ↔
      vecComp1 x ∈ Submodule.span ℂ (Set.range (matComp1 A).row) ∧
        vecComp2 x ∈ Submodule.span ℂ (Set.range (matComp2 A).row) := by
  rw [idemRowSpace_def, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hxy⟩
    have h1 := congrArg vecComp1 hxy
    have h2 := congrArg vecComp2 hxy
    simp only [vecComp1_add, vecComp1_embedE1, vecComp1_embedE2, add_zero,
      vecComp2_add, vecComp2_embedE1, vecComp2_embedE2, zero_add] at h1 h2
    exact ⟨h1 ▸ hu, h2 ▸ hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨embedE1 (vecComp1 x), ⟨vecComp1 x, h1, rfl⟩,
      embedE2 (vecComp2 x), ⟨vecComp2 x, h2, rfl⟩, (vec_eq_embedE1_add_embedE2 x).symm⟩

/-- Membership characterization for `idemColSpace A` as sums `embedE1 u + embedE2 v`. -/
theorem mem_idemColSpace_iff (A : Matrix m n Bicomplex) (y : m → Bicomplex) :
    y ∈ idemColSpace A ↔
      vecComp1 y ∈ Submodule.span ℂ (Set.range (matComp1 A).col) ∧
        vecComp2 y ∈ Submodule.span ℂ (Set.range (matComp2 A).col) := by
  rw [idemColSpace_def, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hxy⟩
    have h1 := congrArg vecComp1 hxy
    have h2 := congrArg vecComp2 hxy
    simp only [vecComp1_add, vecComp1_embedE1, vecComp1_embedE2, add_zero,
      vecComp2_add, vecComp2_embedE1, vecComp2_embedE2, zero_add] at h1 h2
    exact ⟨h1 ▸ hu, h2 ▸ hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨embedE1 (vecComp1 y), ⟨vecComp1 y, h1, rfl⟩,
      embedE2 (vecComp2 y), ⟨vecComp2 y, h2, rfl⟩, (vec_eq_embedE1_add_embedE2 y).symm⟩

/-- For any bicomplex matrix `A`, the `ℂ`-row space of `A` is contained in the idempotent row space
of `A`. -/
theorem rowSpace_le_idemRowSpace (A : Matrix m n Bicomplex) :
    rowSpace A ≤ idemRowSpace A := by
  rw [rowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change A.row i ∈ idemRowSpace A
  rw [mem_idemRowSpace_iff, ← matComp1_row, ← matComp2_row]
  exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩

/-- For any bicomplex matrix `A`, the `ℂ`-column space of `A` is contained in the idempotent column
space of `A`. -/
theorem colSpace_le_idemColSpace (A : Matrix m n Bicomplex) :
    colSpace A ≤ idemColSpace A := by
  rw [colSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  change A.col j ∈ idemColSpace A
  rw [mem_idemColSpace_iff, ← matComp1_col, ← matComp2_col]
  exact ⟨Submodule.subset_span ⟨j, rfl⟩, Submodule.subset_span ⟨j, rfl⟩⟩

end Matrices

end Papers.arxiv_2505_12295
