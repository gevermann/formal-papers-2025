module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Generalized Operator-Based Prony (GOP) Method

This module formalizes the generalized operator-based Prony (GOP) method over an arbitrary complex
vector space `V` (without finite-dimensionality assumptions on `V`): signal spaces spanned by Prony
atoms, iteration operators, evaluation and sampling schemes, canonical evaluation schemes, unique
signal recovery from the rectangular sampling matrix, the Prony polynomial annihilation identity,
Hankel-like recovery equations (and zero-coefficient degeneracy), Vandermonde recovery of linear
parameters, and the classical Prony sequence-space instantiation.

## Main declarations

- **Signal space and generator**: `Papers.arxiv_2510_03510.signalSpace`,
  `Papers.arxiv_2510_03510.signalSpace_def`, `Papers.arxiv_2510_03510.mem_signalSpace_iff`,
  `Papers.arxiv_2510_03510.atom`, `Papers.arxiv_2510_03510.atom_def`,
  `Papers.arxiv_2510_03510.atom_coe`, `Papers.arxiv_2510_03510.signalBasis`,
  `Papers.arxiv_2510_03510.finrank_signalSpace`,
  `Papers.arxiv_2510_03510.finiteDimensional_signalSpace`,
  `Papers.arxiv_2510_03510.existsUnique_coeffs_signalSpace`,
  `Papers.arxiv_2510_03510.signalSpace_invariant_generator`,
  `Papers.arxiv_2510_03510.linearIndependent_of_generator_eigenvectors`.
- **Iteration operators**: `Papers.arxiv_2510_03510.IsIterationOp`,
  `Papers.arxiv_2510_03510.isIterationOp_def`, `Papers.arxiv_2510_03510.isIterationOp_iff`,
  `Papers.arxiv_2510_03510.mkIterationOp`,
  `Papers.arxiv_2510_03510.isIterationOp_mkIterationOp`,
  `Papers.arxiv_2510_03510.existsUnique_isIterationOp`,
  `Papers.arxiv_2510_03510.iterOp_pow_atom`, `Papers.arxiv_2510_03510.iterOp_pow_sum`.
- **Evaluation and sampling schemes**: `Papers.arxiv_2510_03510.evalMatrix`,
  `Papers.arxiv_2510_03510.IsAdmissibleEvalScheme`,
  `Papers.arxiv_2510_03510.canonicalEvalScheme`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_canonical`,
  `Papers.arxiv_2510_03510.linearIndependent_of_isAdmissibleEvalScheme`,
  `Papers.arxiv_2510_03510.samplingScheme`, `Papers.arxiv_2510_03510.samplingMatrix`,
  `Papers.arxiv_2510_03510.samplingMatrixRect`.
- **GOP uniqueness**: `Papers.arxiv_2510_03510.samplingMatrixRect_eq_mul`,
  `Papers.arxiv_2510_03510.samplingMatrixRect_eq_zero_iff`,
  `Papers.arxiv_2510_03510.gop_unique`.
- **Prony polynomial, annihilation, Hankel, & Vandermonde**: `Papers.arxiv_2510_03510.pronyPoly`,
  `Papers.arxiv_2510_03510.pronyPoly_monic`, `Papers.arxiv_2510_03510.pronyPoly_natDegree`,
  `Papers.arxiv_2510_03510.isRoot_pronyPoly_iff`, `Papers.arxiv_2510_03510.annihilation_eq`,
  `Papers.arxiv_2510_03510.hankel_mulVec_pronyPoly`,
  `Papers.arxiv_2510_03510.hankel_unique_solution`,
  `Papers.arxiv_2510_03510.exists_ne_hankel_solution_of_coeff_zero`,
  `Papers.arxiv_2510_03510.vandermonde_eq_transpose_samplingMatrixRect_mulVec`,
  `Papers.arxiv_2510_03510.existsUnique_linearParams_of_vandermonde`,
  `Papers.arxiv_2510_03510.exists_weight_of_isAdmissibleEvalScheme`.
- **Classical Prony sequence instantiation & witness**: `Papers.arxiv_2510_03510.seqShiftOp`,
  `Papers.arxiv_2510_03510.seqAtom`, `Papers.arxiv_2510_03510.seqAtom_linearIndependent`,
  `Papers.arxiv_2510_03510.not_finiteDimensional_seqSpace`,
  `Papers.arxiv_2510_03510.seqShiftIterOp`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_seqCanonical`,
  `Papers.arxiv_2510_03510.classicalProny_gop_unique`,
  `Papers.arxiv_2510_03510.classicalProny_two_pole_separation`,
  `Papers.arxiv_2510_03510.hankel_degeneracy_one_pole_witness`,
  `Papers.arxiv_2510_03510.exp_injOn_imagIco`,
  `Papers.arxiv_2510_03510.classicalPronyExpAtom`,
  `Papers.arxiv_2510_03510.classicalPronyExpAtom_apply`,
  `Papers.arxiv_2510_03510.seqShiftOp_classicalPronyExpAtom`,
  `Papers.arxiv_2510_03510.classicalPronyExpAtom_linearIndependent`,
  `Papers.arxiv_2510_03510.classicalPronyExpIterOp`,
  `Papers.arxiv_2510_03510.classicalPronyExpIterOp_apply_coe`,
  `Papers.arxiv_2510_03510.isIterationOp_classicalPronyExpIterOp`,
  `Papers.arxiv_2510_03510.classicalPronyExpZeroEval`,
  `Papers.arxiv_2510_03510.classicalPronyExpZeroEval_apply`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_classicalPronyExpCanonical`,
  `Papers.arxiv_2510_03510.classicalProny_exp_gop_unique`,
  `Papers.arxiv_2510_03510.classicalProny_exp_two_pole_separation`.

## Source correspondence

- `arXiv:2510.03510` (Sections 1 & 2.1, `arxiv_version.tex`):
  - Signal representation & classical Prony (`\label{eq:PronySig}`, line 81):
    `Papers.arxiv_2510_03510.mem_signalSpace_iff`, `Papers.arxiv_2510_03510.seqShiftOp`,
    `Papers.arxiv_2510_03510.seqAtom`, `Papers.arxiv_2510_03510.classicalProny_gop_unique`,
    `Papers.arxiv_2510_03510.exp_injOn_imagIco`,
    `Papers.arxiv_2510_03510.classicalPronyExpAtom`,
    `Papers.arxiv_2510_03510.classicalPronyExpAtom_apply`,
    `Papers.arxiv_2510_03510.seqShiftOp_classicalPronyExpAtom`,
    `Papers.arxiv_2510_03510.classicalPronyExpAtom_linearIndependent`,
    `Papers.arxiv_2510_03510.classicalPronyExpIterOp`,
    `Papers.arxiv_2510_03510.classicalPronyExpIterOp_apply_coe`,
    `Papers.arxiv_2510_03510.isIterationOp_classicalPronyExpIterOp`,
    `Papers.arxiv_2510_03510.classicalPronyExpZeroEval`,
    `Papers.arxiv_2510_03510.classicalPronyExpZeroEval_apply`,
    `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_classicalPronyExpCanonical`,
    `Papers.arxiv_2510_03510.classicalProny_exp_gop_unique`,
    `Papers.arxiv_2510_03510.classicalProny_exp_two_pole_separation`.
  - Signal space & spectrum:
    `Papers.arxiv_2510_03510.signalSpace`, `Papers.arxiv_2510_03510.signalBasis`,
    `Papers.arxiv_2510_03510.finrank_signalSpace`,
    `Papers.arxiv_2510_03510.existsUnique_coeffs_signalSpace`,
    `Papers.arxiv_2510_03510.signalSpace_invariant_generator`.
  - Iteration operator: `Papers.arxiv_2510_03510.IsIterationOp`,
    `Papers.arxiv_2510_03510.mkIterationOp`, `Papers.arxiv_2510_03510.iterOp_pow_atom`,
    `Papers.arxiv_2510_03510.iterOp_pow_sum`.
  - Evaluation & sampling schemes:
    `Papers.arxiv_2510_03510.evalMatrix`, `Papers.arxiv_2510_03510.IsAdmissibleEvalScheme`,
    `Papers.arxiv_2510_03510.canonicalEvalScheme`,
    `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_canonical`,
    `Papers.arxiv_2510_03510.samplingScheme`, `Papers.arxiv_2510_03510.samplingMatrix`,
    `Papers.arxiv_2510_03510.samplingMatrixRect`.
  - GOP theorem:
    `Papers.arxiv_2510_03510.samplingMatrixRect_eq_mul`,
    `Papers.arxiv_2510_03510.samplingMatrixRect_eq_zero_iff`,
    `Papers.arxiv_2510_03510.gop_unique`.
  - Prony polynomial, annihilation, Hankel, & Vandermonde:
    `Papers.arxiv_2510_03510.pronyPoly`, `Papers.arxiv_2510_03510.annihilation_eq`,
    `Papers.arxiv_2510_03510.hankel_mulVec_pronyPoly`,
    `Papers.arxiv_2510_03510.hankel_unique_solution`,
    `Papers.arxiv_2510_03510.vandermonde_eq_transpose_samplingMatrixRect_mulVec`,
    `Papers.arxiv_2510_03510.existsUnique_linearParams_of_vandermonde`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_03510

open scoped Matrix Polynomial

section SignalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The complex signal space spanned by a finite family of Prony atoms `v : Fin M → V`. -/
def signalSpace {M : ℕ} (v : Fin M → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range v)

theorem signalSpace_def {M : ℕ} (v : Fin M → V) :
    signalSpace v = Submodule.span ℂ (Set.range v) := rfl

theorem mem_signalSpace_iff {M : ℕ} (v : Fin M → V) {f : V} :
    f ∈ signalSpace v ↔ ∃ c : Fin M → ℂ, f = ∑ k : Fin M, c k • v k := by
  rw [signalSpace_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ eq_comm

/-- The `k`-th Prony atom viewed as an element of `signalSpace v`. -/
def atom {M : ℕ} (v : Fin M → V) (k : Fin M) : signalSpace v :=
  ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩

theorem atom_def {M : ℕ} (v : Fin M → V) (k : Fin M) :
    atom v k = ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩ := rfl

@[simp]
theorem atom_coe {M : ℕ} (v : Fin M → V) (k : Fin M) :
    ((atom v k : signalSpace v) : V) = v k := rfl

theorem sum_smul_atom_coe {M : ℕ} (v : Fin M → V) (c : Fin M → ℂ) :
    ((∑ k : Fin M, c k • atom v k : signalSpace v) : V) = ∑ k : Fin M, c k • v k := by simp

/-- Every finite complex linear combination of `v` belongs to `signalSpace v`. -/
theorem sum_smul_mem_signalSpace {M : ℕ} (v : Fin M → V) (c : Fin M → ℂ) :
    (∑ k : Fin M, c k • v k) ∈ signalSpace v :=
  (mem_signalSpace_iff v).2 ⟨c, rfl⟩

/-- Every element of `signalSpace v` can be expanded as a linear combination of the atoms. -/
theorem eq_sum_smul_atom_of_mem {M : ℕ} {v : Fin M → V} (f : signalSpace v) :
    ∃ c : Fin M → ℂ, f = ∑ k : Fin M, c k • atom v k := by
  obtain ⟨c, hc⟩ := (mem_signalSpace_iff v).1 f.2
  exact ⟨c, Subtype.ext (by simpa using hc)⟩

/-- The canonical basis of `signalSpace v` when `v : Fin M → V` is linearly independent. -/
noncomputable def signalBasis {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v) :
    Module.Basis (Fin M) ℂ (signalSpace v) :=
  Module.Basis.span hv

@[simp]
theorem signalBasis_apply {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v) (k : Fin M) :
    signalBasis hv k = atom v k :=
  Module.Basis.span_apply hv k

/-- The dimension of `signalSpace v` equals `M` when the atoms `v` are linearly independent. -/
theorem finrank_signalSpace {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v) :
    Module.finrank ℂ (signalSpace v) = M := by
  rw [Module.finrank_eq_card_basis (signalBasis hv), Fintype.card_fin]

/-- The signal space `signalSpace v` is finite-dimensional over `ℂ` for any `v : Fin M → V`. -/
theorem finiteDimensional_signalSpace {M : ℕ} (v : Fin M → V) :
    FiniteDimensional ℂ (signalSpace v) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range v)

/-- A linearly independent family of Prony atoms gives unique expansion coefficients on
`signalSpace v`. -/
theorem existsUnique_coeffs_signalSpace {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    (f : signalSpace v) : ∃! c : Fin M → ℂ, f = ∑ k : Fin M, c k • atom v k := by
  refine ⟨(signalBasis hv).equivFun f, ?_, fun c hc ↦ ?_⟩
  · simpa [signalBasis_apply] using ((signalBasis hv).sum_equivFun f).symm
  · have hsymm : (signalBasis hv).equivFun.symm c = f := by
      simpa [Module.Basis.equivFun_symm_apply, signalBasis_apply] using hc.symm
    exact (signalBasis hv).equivFun.symm_apply_eq.mp hsymm

/-- A linear operator `A` on `V` having each `v k` as an eigenvector preserves `signalSpace v`. -/
theorem signalSpace_invariant_generator {M : ℕ} {v : Fin M → V} (A : V →ₗ[ℂ] V)
    (Λ : Fin M → ℂ) (hA : ∀ k : Fin M, A (v k) = Λ k • v k) :
    ∀ f ∈ signalSpace v, A f ∈ signalSpace v := by
  intro f hf
  obtain ⟨c, rfl⟩ := (mem_signalSpace_iff v).1 hf
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, hA k, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Nonzero eigenvectors of a linear operator `A : V →ₗ[ℂ] V` attached to pairwise distinct
eigenvalues `Λ : Fin M → ℂ` are linearly independent. -/
theorem linearIndependent_of_generator_eigenvectors {M : ℕ} {v : Fin M → V} (A : V →ₗ[ℂ] V)
    {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) (hv0 : ∀ k : Fin M, v k ≠ 0)
    (hA : ∀ k : Fin M, A (v k) = Λ k • v k) : LinearIndependent ℂ v :=
  Module.End.eigenvectors_linearIndependent' A Λ hΛ v fun k ↦
    ⟨by rw [Module.End.mem_eigenspace_iff]; exact hA k, hv0 k⟩

end SignalSpace

section IterationOp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `Ψ : signalSpace v →ₗ[ℂ] signalSpace v` is an iteration operator with symbol `φ` over `Λ`
when `φ` is injective on `Set.range Λ` and `Ψ` scales each atom `atom v k` by `φ (Λ k)`. -/
def IsIterationOp {M : ℕ} {v : Fin M → V} (Λ : Fin M → ℂ) (φ : ℂ → ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) : Prop :=
  Set.InjOn φ (Set.range Λ) ∧ ∀ k : Fin M, Ψ (atom v k) = φ (Λ k) • atom v k

theorem isIterationOp_def {M : ℕ} {v : Fin M → V} (Λ : Fin M → ℂ) (φ : ℂ → ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) :
    IsIterationOp Λ φ Ψ =
      (Set.InjOn φ (Set.range Λ) ∧ ∀ k : Fin M, Ψ (atom v k) = φ (Λ k) • atom v k) := rfl

theorem isIterationOp_iff {M : ℕ} {v : Fin M → V} (Λ : Fin M → ℂ) (φ : ℂ → ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) :
    IsIterationOp Λ φ Ψ ↔
      Set.InjOn φ (Set.range Λ) ∧ ∀ k : Fin M, ((Ψ (atom v k) : V) = φ (Λ k) • v k) := by
  simp [isIterationOp_def, Subtype.ext_iff]

/-- The injectivity of `φ` on `Set.range Λ` carried by an iteration operator. -/
theorem IsIterationOp.injOn {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) :
    Set.InjOn φ (Set.range Λ) := hΨ.1

/-- The eigenvalue relation on each atom carried by an iteration operator. -/
theorem IsIterationOp.apply_atom {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (k : Fin M) :
    Ψ (atom v k) = φ (Λ k) • atom v k := hΨ.2 k

/-- If `Λ` is injective and `Ψ` is an iteration operator for `φ`, then `φ ∘ Λ` is injective. -/
theorem IsIterationOp.comp_injective {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΛ : Function.Injective Λ)
    (hΨ : IsIterationOp Λ φ Ψ) : Function.Injective (φ ∘ Λ) :=
  fun i j hij ↦ hΛ (hΨ.injOn ⟨i, rfl⟩ ⟨j, rfl⟩ hij)

/-- Construct the linear endomorphism on `signalSpace v` scaling each atom by `φ (Λ k)`. -/
noncomputable def mkIterationOp {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    (Λ : Fin M → ℂ) (φ : ℂ → ℂ) : signalSpace v →ₗ[ℂ] signalSpace v :=
  (signalBasis hv).constr ℂ fun k ↦ φ (Λ k) • atom v k

@[simp]
theorem mkIterationOp_apply_atom {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (k : Fin M) :
    mkIterationOp hv Λ φ (atom v k) = φ (Λ k) • atom v k := by
  conv_lhs => rw [← signalBasis_apply hv k]
  rw [mkIterationOp, Module.Basis.constr_basis]

/-- If `φ` is injective on `Set.range Λ`, then `mkIterationOp hv Λ φ` is an iteration
operator. -/
theorem isIterationOp_mkIterationOp {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    (Λ : Fin M → ℂ) {φ : ℂ → ℂ} (hφ : Set.InjOn φ (Set.range Λ)) :
    IsIterationOp Λ φ (mkIterationOp hv Λ φ) :=
  ⟨hφ, mkIterationOp_apply_atom hv Λ φ⟩

/-- Existence and uniqueness of the iteration operator on `signalSpace v` for linearly
independent atoms `v` and `φ` injective on `Set.range Λ`. -/
theorem existsUnique_isIterationOp {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    (Λ : Fin M → ℂ) {φ : ℂ → ℂ} (hφ : Set.InjOn φ (Set.range Λ)) :
    ∃! Ψ : signalSpace v →ₗ[ℂ] signalSpace v, IsIterationOp Λ φ Ψ := by
  refine ⟨mkIterationOp hv Λ φ, isIterationOp_mkIterationOp hv Λ hφ, fun Ψ hΨ ↦ ?_⟩
  refine (signalBasis hv).ext fun k ↦ ?_
  rw [signalBasis_apply, hΨ.apply_atom, mkIterationOp_apply_atom]

/-- Powers of an iteration operator scale each Prony atom by `(φ (Λ k)) ^ m`. -/
theorem iterOp_pow_atom {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (m : ℕ) (k : Fin M) :
    (Ψ ^ m) (atom v k) = (φ (Λ k)) ^ m • atom v k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hΨ.apply_atom, smul_smul, ← pow_succ]

/-- Action of `(Ψ ^ m)` on a linear combination of atoms `∑ k, c k • atom v k`. -/
theorem iterOp_pow_sum_atom {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (m : ℕ) (c : Fin M → ℂ) :
    (Ψ ^ m) (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, (c k * (φ (Λ k)) ^ m) • atom v k := by
  simp_rw [map_sum, map_smul, iterOp_pow_atom hΨ, smul_smul]

/-- Action of `(Ψ ^ m)` on a signal `⟨∑ k, c k • v k, _⟩` in `signalSpace v`. -/
theorem iterOp_pow_sum {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (m : ℕ)
    (c : Fin M → ℂ) (hc : (∑ k : Fin M, c k • v k) ∈ signalSpace v) :
    (Ψ ^ m) ⟨∑ k : Fin M, c k • v k, hc⟩ = ∑ k : Fin M, (c k * (φ (Λ k)) ^ m) • atom v k := by
  have hsub : (⟨∑ k : Fin M, c k • v k, hc⟩ : signalSpace v) = ∑ k : Fin M, c k • atom v k :=
    Subtype.ext (sum_smul_atom_coe v c).symm
  rw [hsub, iterOp_pow_sum_atom hΨ]

end IterationOp

section SchemesAndGOP

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma mulVec_injective_of_rank_eq_card {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hr : A.rank = n) : Function.Injective A.mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- The evaluation matrix `E_ℱ ∈ ℂ^{(N+1) × M}` with entries `ℱ m (atom v k)`. -/
def evalMatrix {M : ℕ} (v : Fin M → V) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin M) ℂ :=
  Matrix.of fun m k ↦ ℱ m.1 (atom v k)

@[simp]
theorem evalMatrix_apply {M : ℕ} (v : Fin M → V) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) (N : ℕ)
    (m : Fin (N + 1)) (k : Fin M) : evalMatrix v ℱ N m k = ℱ m.1 (atom v k) := rfl

/-- An evaluation scheme `ℱ` is admissible when `evalMatrix v ℱ N` has full column rank `M`
for every `N` with `M ≤ N + 1` (equivalently `M - 1 ≤ N`, safely guarded at `M = 0`). -/
def IsAdmissibleEvalScheme {M : ℕ} (v : Fin M → V) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) : Prop :=
  ∀ N : ℕ, M ≤ N + 1 → (evalMatrix v ℱ N).rank = M

theorem isAdmissibleEvalScheme_def {M : ℕ} (v : Fin M → V) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) :
    IsAdmissibleEvalScheme v ℱ ↔ ∀ N : ℕ, M ≤ N + 1 → (evalMatrix v ℱ N).rank = M := Iff.rfl

theorem isAdmissibleEvalScheme_iff_sub {M : ℕ} (v : Fin M → V) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) :
    IsAdmissibleEvalScheme v ℱ ↔ ∀ N : ℕ, M - 1 ≤ N → (evalMatrix v ℱ N).rank = M := by
  rw [IsAdmissibleEvalScheme]; simp only [Nat.sub_le_iff_le_add]

/-- Any admissible evaluation scheme forces the Prony atoms `v : Fin M → V` to be linearly
independent. -/
theorem linearIndependent_of_isAdmissibleEvalScheme {M : ℕ} {v : Fin M → V}
    {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ} (hℱ : IsAdmissibleEvalScheme v ℱ) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsub : (∑ k : Fin M, c k • atom v k : signalSpace v) = 0 := Subtype.ext (by simpa using hc)
  have hmul : evalMatrix v ℱ M *ᵥ c = 0 := by
    ext m
    have hm := congrArg (ℱ m.1) hsub
    simpa [Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm] using hm
  have hc0 := mulVec_injective_of_rank_eq_card (evalMatrix v ℱ M) (hℱ M (Nat.le_succ M))
    (hmul.trans (Matrix.mulVec_zero _).symm)
  exact congrFun hc0

/-- The canonical evaluation scheme `m ↦ 𝔉 ∘ (Ψ ^ m)` generated by a functional `𝔉` and an
iteration operator `Ψ`. -/
def canonicalEvalScheme {M : ℕ} {v : Fin M → V} (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (m : ℕ) : signalSpace v →ₗ[ℂ] ℂ :=
  𝔉.comp (Ψ ^ m)

@[simp]
theorem canonicalEvalScheme_apply {M : ℕ} {v : Fin M → V} (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (m : ℕ) (f : signalSpace v) :
    canonicalEvalScheme 𝔉 Ψ m f = 𝔉 ((Ψ ^ m) f) := rfl

/-- A canonical evaluation scheme `𝔉 ∘ (Ψ ^ m)` is admissible whenever `Λ` is injective,
`Ψ` is an iteration operator for `φ` over `Λ`, and `𝔉 (atom v k) ≠ 0` for all `k`. -/
theorem isAdmissibleEvalScheme_canonical {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΛ : Function.Injective Λ)
    (hΨ : IsIterationOp Λ φ Ψ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (h𝔉 : ∀ k : Fin M, 𝔉 (atom v k) ≠ 0) :
    IsAdmissibleEvalScheme v (canonicalEvalScheme 𝔉 Ψ) := by
  intro N hMN
  let E := evalMatrix v (canonicalEvalScheme 𝔉 Ψ) N
  let ETop := E.submatrix (Fin.castLE hMN) id
  have hETop :
      ETop = (Matrix.vandermonde (φ ∘ Λ))ᵀ * Matrix.diagonal (fun k : Fin M ↦ 𝔉 (atom v k)) := by
    ext i k
    simp [ETop, E, Matrix.mul_diagonal, iterOp_pow_atom hΨ, map_smul, smul_eq_mul]
  have hdet : ETop.det ≠ 0 := by
    rw [hETop, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (hΨ.comp_injective hΛ))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ h𝔉 k)
  have hrankTop : ETop.rank = M := by simpa using Matrix.rank_of_det_ne_zero hdet
  refine le_antisymm E.rank_le_width ?_
  conv_lhs => rw [← hrankTop]
  exact Matrix.rank_submatrix_le E (Fin.castLE hMN) id

/-- The sampling scheme `(m, j) ↦ ℱ m ∘ (Ψ ^ j)`. -/
def samplingScheme {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (m j : ℕ) : signalSpace v →ₗ[ℂ] ℂ :=
  (ℱ m).comp (Ψ ^ j)

@[simp]
theorem samplingScheme_apply {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (m j : ℕ) (f : signalSpace v) :
    samplingScheme ℱ Ψ m j f = ℱ m ((Ψ ^ j) f) := rfl

/-- The `(N + 1) × (J + 1)` sampling matrix `𝒳_{N, J}` of a signal `f : signalSpace v`. -/
def samplingMatrix {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N J : ℕ) (f : signalSpace v) :
    Matrix (Fin (N + 1)) (Fin (J + 1)) ℂ :=
  Matrix.of fun m j ↦ samplingScheme ℱ Ψ m.1 j.1 f

@[simp]
theorem samplingMatrix_apply {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N J : ℕ) (f : signalSpace v)
    (m : Fin (N + 1)) (j : Fin (J + 1)) :
    samplingMatrix ℱ Ψ N J f m j = ℱ m.1 ((Ψ ^ j.1) f) := rfl

/-- The `(N + 1) × M` rectangular sampling matrix `𝒳_{N, M-1}` of `f : signalSpace v`. -/
def samplingMatrixRect {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) (f : signalSpace v) :
    Matrix (Fin (N + 1)) (Fin M) ℂ :=
  Matrix.of fun m j ↦ samplingScheme ℱ Ψ m.1 j.1 f

@[simp]
theorem samplingMatrixRect_apply {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) (f : signalSpace v)
    (m : Fin (N + 1)) (j : Fin M) :
    samplingMatrixRect ℱ Ψ N f m j = ℱ m.1 ((Ψ ^ j.1) f) := rfl

@[simp]
theorem samplingMatrixRect_zero {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) :
    samplingMatrixRect ℱ Ψ N (0 : signalSpace v) = 0 := by ext m j; simp
@[simp]
theorem samplingMatrixRect_add {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) (f₁ f₂ : signalSpace v) :
    samplingMatrixRect ℱ Ψ N (f₁ + f₂) =
      samplingMatrixRect ℱ Ψ N f₁ + samplingMatrixRect ℱ Ψ N f₂ := by ext m j; simp
@[simp]
theorem samplingMatrixRect_smul {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) (a : ℂ) (f : signalSpace v) :
    samplingMatrixRect ℱ Ψ N (a • f) = a • samplingMatrixRect ℱ Ψ N f := by
  ext m j; simp [smul_eq_mul]
@[simp]
theorem samplingMatrixRect_sub {M : ℕ} {v : Fin M → V} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    (Ψ : signalSpace v →ₗ[ℂ] signalSpace v) (N : ℕ) (f₁ f₂ : signalSpace v) :
    samplingMatrixRect ℱ Ψ N (f₁ - f₂) =
      samplingMatrixRect ℱ Ψ N f₁ - samplingMatrixRect ℱ Ψ N f₂ := by ext m j; simp

/-- Exact matrix factorization of `samplingMatrixRect ℱ Ψ N f` as
`evalMatrix v ℱ N * Matrix.diagonal c * Matrix.vandermonde (φ ∘ Λ)` whenever
`f = ∑ k, c k • atom v k` and `Ψ` is an iteration operator for `φ` over `Λ`. -/
theorem samplingMatrixRect_eq_mul {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (hΨ : IsIterationOp Λ φ Ψ) (N : ℕ) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) :
    samplingMatrixRect ℱ Ψ N f =
      evalMatrix v ℱ N * Matrix.diagonal c * Matrix.vandermonde (φ ∘ Λ) := by
  ext m j
  rw [samplingMatrixRect_apply, hf, iterOp_pow_sum_atom hΨ, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, smul_eq_mul, Matrix.mul_diagonal, evalMatrix_apply,
    Matrix.vandermonde_apply, Function.comp_apply]
  ring

/-- A signal `f : signalSpace v` has zero rectangular sampling matrix `samplingMatrixRect ℱ Ψ N f`
if and only if `f = 0`, under the GOP admissibility hypotheses. -/
theorem samplingMatrixRect_eq_zero_iff {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    {Λ : Fin M → ℂ} {φ : ℂ → ℂ} (hΛ : Function.Injective Λ)
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ)
    {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ} (hℱ : IsAdmissibleEvalScheme v ℱ)
    {N : ℕ} (hN : M ≤ N + 1) (f : signalSpace v) :
    samplingMatrixRect ℱ Ψ N f = 0 ↔ f = 0 := by
  constructor
  · intro hzero
    classical
    let c : Fin M → ℂ := fun k ↦ (signalBasis hv).repr f k
    have hf : f = ∑ k : Fin M, c k • atom v k := by
      simpa [c, signalBasis_apply] using ((signalBasis hv).sum_repr f).symm
    have hfac := samplingMatrixRect_eq_mul ℱ hΨ N hf
    rw [hzero] at hfac
    have hvdet : (Matrix.vandermonde (φ ∘ Λ)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (hΨ.comp_injective hΛ)
    have hED : evalMatrix v ℱ N * Matrix.diagonal c = 0 := by
      have hmul := congrArg (· * (Matrix.vandermonde (φ ∘ Λ))⁻¹) hfac
      rw [Matrix.zero_mul, Matrix.mul_nonsing_inv_cancel_right (Matrix.vandermonde (φ ∘ Λ))
        (evalMatrix v ℱ N * Matrix.diagonal c) (Ne.isUnit hvdet)] at hmul
      exact hmul.symm
    have hinj := mulVec_injective_of_rank_eq_card (evalMatrix v ℱ N) (hℱ N hN)
    have hc0 : ∀ k : Fin M, c k = 0 := by
      intro k
      have hcol : evalMatrix v ℱ N *ᵥ (Matrix.diagonal c *ᵥ Pi.single k (1 : ℂ)) = 0 := by
        rw [Matrix.mulVec_mulVec, hED, Matrix.zero_mulVec]
      have hck : Matrix.diagonal c *ᵥ Pi.single k (1 : ℂ) = 0 :=
        hinj (hcol.trans (Matrix.mulVec_zero _).symm)
      simpa [Matrix.mulVec_diagonal] using congrFun hck k
    rw [hf]; simp [hc0]
  · intro hf; rw [hf, samplingMatrixRect_zero]

/-- Generalized operator-based Prony (GOP) uniqueness theorem: every signal in `signalSpace v` is
uniquely determined by its `(N + 1) × M` rectangular sampling matrix when `M ≤ N + 1`. -/
theorem gop_unique {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ}
    {φ : ℂ → ℂ} (hΛ : Function.Injective Λ) {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (hΨ : IsIterationOp Λ φ Ψ) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : IsAdmissibleEvalScheme v ℱ) {N : ℕ} (hN : M ≤ N + 1) {f₁ f₂ : signalSpace v}
    (h : samplingMatrixRect ℱ Ψ N f₁ = samplingMatrixRect ℱ Ψ N f₂) : f₁ = f₂ :=
  sub_eq_zero.mp <| (samplingMatrixRect_eq_zero_iff hv hΛ hΨ hℱ hN (f₁ - f₂)).mp <| by
    rw [samplingMatrixRect_sub, h, sub_self]

end SchemesAndGOP

section PronyPolynomialAndHankel

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The monic Prony polynomial `∏ k : Fin M, (X - C (φ (Λ k)))` whose roots are `φ (Λ k)`. -/
noncomputable def pronyPoly {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) : ℂ[X] :=
  ∏ k : Fin M, (Polynomial.X - Polynomial.C (φ (Λ k)))

theorem pronyPoly_def {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) :
    pronyPoly Λ φ = ∏ k : Fin M, (Polynomial.X - Polynomial.C (φ (Λ k))) := rfl

/-- The Prony polynomial is monic. -/
theorem pronyPoly_monic {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) : (pronyPoly Λ φ).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (φ (Λ k))

/-- The Prony polynomial is nonzero. -/
theorem pronyPoly_ne_zero {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) : pronyPoly Λ φ ≠ 0 :=
  (pronyPoly_monic Λ φ).ne_zero

/-- The natural degree of `pronyPoly Λ φ` equals `M`. -/
theorem pronyPoly_natDegree {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) :
    (pronyPoly Λ φ).natDegree = M := by
  rw [pronyPoly_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
    Fintype.card_fin]

/-- The degree of `pronyPoly Λ φ` equals `M`. -/
theorem pronyPoly_degree {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) : (pronyPoly Λ φ).degree = M := by
  rw [Polynomial.degree_eq_natDegree (pronyPoly_ne_zero Λ φ), pronyPoly_natDegree]

/-- The leading coefficient `(pronyPoly Λ φ).coeff M` equals `1`. -/
@[simp]
theorem pronyPoly_coeff_top {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) :
    (pronyPoly Λ φ).coeff M = 1 := by
  have hlead := (pronyPoly_monic Λ φ).leadingCoeff
  rwa [Polynomial.leadingCoeff, pronyPoly_natDegree] at hlead

theorem pronyPoly_eval {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    (pronyPoly Λ φ).eval z = ∏ k : Fin M, (z - φ (Λ k)) := by
  simp [pronyPoly_def, Polynomial.eval_prod]

theorem isRoot_pronyPoly_iff {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (z : ℂ) :
    (pronyPoly Λ φ).IsRoot z ↔ ∃ k : Fin M, z = φ (Λ k) := by
  simp [Polynomial.IsRoot, pronyPoly_eval, Finset.prod_eq_zero_iff, sub_eq_zero]

@[simp]
theorem eval_pronyPoly_apply_eq_zero {M : ℕ} (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (k : Fin M) :
    (pronyPoly Λ φ).eval (φ (Λ k)) = 0 := (isRoot_pronyPoly_iff Λ φ (φ (Λ k))).2 ⟨k, rfl⟩

/-- The annihilation equation: the coefficients of `pronyPoly Λ φ` annihilate every signal
`f : signalSpace v` under powers of the iteration operator `Ψ`. -/
theorem annihilation_eq {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (f : signalSpace v) :
    ∑ k ∈ Finset.range (M + 1), (pronyPoly Λ φ).coeff k • (Ψ ^ k) f = 0 := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  simp_rw [map_sum, map_smul, iterOp_pow_atom hΨ, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsum : (∑ k ∈ Finset.range (M + 1), (pronyPoly Λ φ).coeff k * (c i * (φ (Λ i)) ^ k)) •
      atom v i = (c i * (pronyPoly Λ φ).eval (φ (Λ i))) • atom v i := by
    congr 1
    rw [Polynomial.eval_eq_sum_range, pronyPoly_natDegree, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, hsum, eval_pronyPoly_apply_eq_zero, mul_zero, zero_smul]

/-- The Hankel-like linear system satisfied by the lower `M` coefficients of `pronyPoly Λ φ`. -/
theorem hankel_mulVec_pronyPoly {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (hΨ : IsIterationOp Λ φ Ψ) (N : ℕ) (f : signalSpace v) :
    samplingMatrixRect ℱ Ψ N f *ᵥ (fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1) =
      -(fun m : Fin (N + 1) ↦ ℱ m.1 ((Ψ ^ M) f)) := by
  ext m
  have hann := congrArg (ℱ m.1) (annihilation_eq hΨ f)
  rw [map_zero, map_sum, Finset.sum_range_succ] at hann
  simp only [map_smul, smul_eq_mul, pronyPoly_coeff_top, one_mul] at hann
  have hleft :
      (samplingMatrixRect ℱ Ψ N f *ᵥ (fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1)) m =
        ∑ k ∈ Finset.range M, (pronyPoly Λ φ).coeff k * ℱ m.1 ((Ψ ^ k) f) := by
    rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [samplingMatrixRect_apply, mul_comm]
  rw [hleft]
  exact eq_neg_of_add_eq_zero_left hann

/-- Uniqueness of the Hankel-like system solution: if all linear parameters `c k` are nonzero,
`ℱ` is admissible, `M ≤ N + 1`, `Λ` is injective, and `Ψ` is an iteration operator, then
`(fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1)` is the unique solution. -/
theorem hankel_unique_solution {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ} {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    {N : ℕ} {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) (hc : ∀ k : Fin M, c k ≠ 0)
    (hΛ : Function.Injective Λ) (hΨ : IsIterationOp Λ φ Ψ)
    (hℱ : IsAdmissibleEvalScheme v ℱ) (hN : M ≤ N + 1) {q : Fin M → ℂ}
    (hq : samplingMatrixRect ℱ Ψ N f *ᵥ q = -(fun m : Fin (N + 1) ↦ ℱ m.1 ((Ψ ^ M) f))) :
    q = fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1 := by
  have hfac := samplingMatrixRect_eq_mul ℱ hΨ N hf
  have hinjE := mulVec_injective_of_rank_eq_card (evalMatrix v ℱ N) (hℱ N hN)
  have hDdet : (Matrix.diagonal c).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k
  have hinjD := Matrix.mulVec_injective_of_det_ne_zero hDdet
  have hinjV := Matrix.mulVec_injective_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hΨ.comp_injective hΛ))
  have hinjX : Function.Injective (samplingMatrixRect ℱ Ψ N f).mulVec := by
    rw [hfac]
    intro x y hxy
    simp only [← Matrix.mulVec_mulVec] at hxy
    exact hinjV (hinjD (hinjE hxy))
  exact hinjX (by rw [hq, hankel_mulVec_pronyPoly ℱ hΨ N f])

/-- Degeneracy when a linear parameter vanishes: if `c k₀ = 0` for some `k₀ : Fin M`, then the
Hankel-like system admits a distinct solution `q ≠ fun k ↦ (pronyPoly Λ φ).coeff k.1`. -/
theorem exists_ne_hankel_solution_of_coeff_zero {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ}
    {φ : ℂ → ℂ} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (N : ℕ) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) (hc0 : ∃ k₀ : Fin M, c k₀ = 0)
    (hΛ : Function.Injective Λ) (hΨ : IsIterationOp Λ φ Ψ) :
    ∃ q : Fin M → ℂ,
      samplingMatrixRect ℱ Ψ N f *ᵥ q = -(fun m : Fin (N + 1) ↦ ℱ m.1 ((Ψ ^ M) f)) ∧
        q ≠ fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hc0
  have hVunit : IsUnit (Matrix.vandermonde (φ ∘ Λ)).det :=
    Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr (hΨ.comp_injective hΛ))
  let d : Fin M → ℂ := (Matrix.vandermonde (φ ∘ Λ))⁻¹ *ᵥ Pi.single k₀ (1 : ℂ)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hmul := congrArg ((Matrix.vandermonde (φ ∘ Λ)).mulVec) hd0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    simpa using congrFun hmul k₀
  have hXd : samplingMatrixRect ℱ Ψ N f *ᵥ d = 0 := by
    rw [samplingMatrixRect_eq_mul ℱ hΨ N hf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hVd : Matrix.vandermonde (φ ∘ Λ) *ᵥ d = Pi.single k₀ (1 : ℂ) := by
      dsimp [d]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVunit, Matrix.one_mulVec]
    have hD : Matrix.diagonal c *ᵥ Pi.single k₀ (1 : ℂ) = 0 := by
      ext i
      by_cases hi : i = k₀
      · subst hi; simp [hk₀]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    rw [hVd, hD, Matrix.mulVec_zero]
  refine ⟨(fun k : Fin M ↦ (pronyPoly Λ φ).coeff k.1) + d, ?_, fun hp ↦ hd_ne (add_eq_left.mp hp)⟩
  rw [Matrix.mulVec_add, hXd, add_zero]
  exact hankel_mulVec_pronyPoly ℱ hΨ N f

/-- Vandermonde equation for the linear parameters: for any weight vector `ω : Fin (N + 1) → ℂ`,
`(samplingMatrixRect ℱ Ψ N f)ᵀ *ᵥ ω = (Matrix.vandermonde (φ ∘ Λ))ᵀ *ᵥ ctilde` where
`ctilde k = c k * ∑ m, ω m * ℱ m.1 (atom v k)`. -/
theorem vandermonde_eq_transpose_samplingMatrixRect_mulVec {M : ℕ} {v : Fin M → V}
    {Λ : Fin M → ℂ} {φ : ℂ → ℂ} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ)
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ) (N : ℕ)
    {f : signalSpace v} {c : Fin M → ℂ} (hf : f = ∑ k : Fin M, c k • atom v k)
    (ω : Fin (N + 1) → ℂ) :
    (samplingMatrixRect ℱ Ψ N f)ᵀ *ᵥ ω =
      (Matrix.vandermonde (φ ∘ Λ))ᵀ *ᵥ
        (fun k : Fin M ↦ c k * ∑ m : Fin (N + 1), ω m * ℱ m.1 (atom v k)) := by
  rw [samplingMatrixRect_eq_mul ℱ hΨ N hf, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
  congr 1; rw [← Matrix.mulVec_mulVec]; ext k; rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, evalMatrix_apply]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm (ℱ m.1 (atom v k)) (ω m)

/-- Unique recovery of the linear parameters `c` (and weighted parameters `ctilde`) from the
Vandermonde system whenever `∑ m, ω m * ℱ m.1 (atom v k) ≠ 0` for all `k` and `Λ` is
injective. -/
theorem existsUnique_linearParams_of_vandermonde {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ}
    {φ : ℂ → ℂ} (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (N : ℕ) {f : signalSpace v} {c : Fin M → ℂ} (hf : f = ∑ k : Fin M, c k • atom v k)
    (hΛ : Function.Injective Λ) (hΨ : IsIterationOp Λ φ Ψ) {ω : Fin (N + 1) → ℂ}
    (hω : ∀ k : Fin M, ∑ m : Fin (N + 1), ω m * ℱ m.1 (atom v k) ≠ 0) :
    ∃! c' : Fin M → ℂ,
      (Matrix.vandermonde (φ ∘ Λ))ᵀ *ᵥ
          (fun k : Fin M ↦ c' k * ∑ m : Fin (N + 1), ω m * ℱ m.1 (atom v k)) =
        (samplingMatrixRect ℱ Ψ N f)ᵀ *ᵥ ω := by
  refine ⟨c, (vandermonde_eq_transpose_samplingMatrixRect_mulVec ℱ hΨ N hf ω).symm, ?_⟩
  intro c' hc'
  rw [vandermonde_eq_transpose_samplingMatrixRect_mulVec ℱ hΨ N hf ω] at hc'
  have hdet : ((Matrix.vandermonde (φ ∘ Λ))ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hΨ.comp_injective hΛ)
  have hmul := Matrix.mulVec_injective_of_det_ne_zero hdet hc'
  ext k
  exact mul_right_cancel₀ (hω k) (congrFun hmul k)

/-- An admissible evaluation scheme always admits a weight vector `ω : Fin (N + 1) → ℂ`
satisfying `∑ m, ω m * ℱ m.1 (atom v k) = 1 ≠ 0` for every `k : Fin M`. -/
theorem exists_weight_of_isAdmissibleEvalScheme {M : ℕ} {v : Fin M → V}
    {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ} (hℱ : IsAdmissibleEvalScheme v ℱ) {N : ℕ}
    (hN : M ≤ N + 1) :
    ∃ ω : Fin (N + 1) → ℂ, ∀ k : Fin M, ∑ m : Fin (N + 1), ω m * ℱ m.1 (atom v k) ≠ 0 := by
  have hr : ((evalMatrix v ℱ N)ᵀ).rank = Fintype.card (Fin M) := by
    rw [Matrix.rank_transpose, hℱ N hN, Fintype.card_fin]
  obtain ⟨ω, hω⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr (fun _ ↦ (1 : ℂ))
  refine ⟨ω, fun k ↦ ?_⟩
  have hsum : (∑ m : Fin (N + 1), ω m * ℱ m.1 (atom v k)) = 1 := by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hω k
  rw [hsum]; exact one_ne_zero

end PronyPolynomialAndHankel

section ClassicalSequenceInstantiation

/-- The forward shift operator `(A x) n = x (n + 1)` on the infinite-dimensional complex
sequence space `ℕ → ℂ`. -/
def seqShiftOp : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x n := x (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem seqShiftOp_apply (x : ℕ → ℂ) (n : ℕ) : seqShiftOp x n = x (n + 1) := rfl

/-- Geometric sequence atoms `v_k(n) = (z k) ^ n` in `ℕ → ℂ`. -/
def seqAtom {M : ℕ} (z : Fin M → ℂ) (k : Fin M) : ℕ → ℂ := fun n ↦ (z k) ^ n

@[simp]
theorem seqAtom_apply {M : ℕ} (z : Fin M → ℂ) (k : Fin M) (n : ℕ) :
    seqAtom z k n = (z k) ^ n := rfl

/-- Each geometric sequence `seqAtom z k` is an eigenvector of `seqShiftOp` with eigenvalue
`z k`. -/
theorem seqShiftOp_seqAtom {M : ℕ} (z : Fin M → ℂ) (k : Fin M) :
    seqShiftOp (seqAtom z k) = z k • seqAtom z k := by ext n; simp [pow_succ']

/-- For any injective `z : Fin M → ℂ`, the geometric sequence atoms `seqAtom z` are linearly
independent in `ℕ → ℂ`. -/
theorem seqAtom_linearIndependent {M : ℕ} {z : Fin M → ℂ} (hz : Function.Injective z) :
    LinearIndependent ℂ (seqAtom z) :=
  linearIndependent_of_generator_eigenvectors seqShiftOp hz
    (fun k h0 ↦ one_ne_zero (α := ℂ) (by simpa using congrFun h0 (0 : ℕ))) (seqShiftOp_seqAtom z)

/-- The sequence space `ℕ → ℂ` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_seqSpace : ¬ FiniteDimensional ℂ (ℕ → ℂ) := by
  intro hfd
  let M := Module.finrank ℂ (ℕ → ℂ) + 1
  let z : Fin M → ℂ := fun k ↦ (k : ℂ)
  have hz : Function.Injective z := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hcard := (seqAtom_linearIndependent hz).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- The restriction of `seqShiftOp` to `signalSpace (seqAtom z)`. -/
def seqShiftIterOp {M : ℕ} (z : Fin M → ℂ) :
    signalSpace (seqAtom z) →ₗ[ℂ] signalSpace (seqAtom z) :=
  LinearMap.restrict seqShiftOp
    (signalSpace_invariant_generator seqShiftOp z (seqShiftOp_seqAtom z))

@[simp]
theorem seqShiftIterOp_apply_coe {M : ℕ} (z : Fin M → ℂ) (f : signalSpace (seqAtom z)) :
    ((seqShiftIterOp z f : signalSpace (seqAtom z)) : ℕ → ℂ) = seqShiftOp f.1 := rfl

/-- `seqShiftIterOp z` is an iteration operator with symbol `id` over `z`. -/
theorem isIterationOp_seqShiftIterOp {M : ℕ} (z : Fin M → ℂ) :
    IsIterationOp z id (seqShiftIterOp z) :=
  ⟨Set.injOn_id _, fun k ↦ Subtype.ext (by simp [seqShiftOp_seqAtom])⟩

/-- Evaluation at time index `0` on `signalSpace (seqAtom z)`. -/
def seqZeroEval {M : ℕ} (z : Fin M → ℂ) : signalSpace (seqAtom z) →ₗ[ℂ] ℂ where
  toFun f := f.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem seqZeroEval_apply {M : ℕ} (z : Fin M → ℂ) (f : signalSpace (seqAtom z)) :
    seqZeroEval z f = f.1 0 := rfl

/-- The canonical evaluation scheme induced by `seqZeroEval z` and `seqShiftIterOp z` is
admissible for any injective `z : Fin M → ℂ`. -/
theorem isAdmissibleEvalScheme_seqCanonical {M : ℕ} {z : Fin M → ℂ} (hz : Function.Injective z) :
    IsAdmissibleEvalScheme (seqAtom z) (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z)) :=
  isAdmissibleEvalScheme_canonical hz (isIterationOp_seqShiftIterOp z) (seqZeroEval z)
    fun k ↦ by simp

/-- Joint instantiation of the GOP uniqueness theorem on `ℕ → ℂ`: every signal in
`signalSpace (seqAtom z)` is uniquely determined by its `(N + 1) × M` Hankel sampling matrix when
`M ≤ N + 1`. -/
theorem classicalProny_gop_unique {M : ℕ} {z : Fin M → ℂ} (hz : Function.Injective z)
    {N : ℕ} (hN : M ≤ N + 1) {f₁ f₂ : signalSpace (seqAtom z)}
    (h : samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) N f₁ =
      samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) N f₂) : f₁ = f₂ :=
  gop_unique (seqAtom_linearIndependent hz) hz (isIterationOp_seqShiftIterOp z)
    (isAdmissibleEvalScheme_seqCanonical hz) hN h

/-- Non-degenerate 2-pole witness in `ℕ → ℂ` showing distinct Prony signals produce distinct
canonical Hankel sampling matrices. -/
theorem classicalProny_two_pole_separation :
    ∃ (z : Fin 2 → ℂ) (f₁ f₂ : signalSpace (seqAtom z)),
      Function.Injective z ∧ f₁ ≠ f₂ ∧
      samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) 1 f₁ ≠
      samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) 1 f₂ := by
  let z : Fin 2 → ℂ := ![1, 2]
  have hz : Function.Injective z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  let f₁ : signalSpace (seqAtom z) := atom (seqAtom z) 0 + atom (seqAtom z) 1
  let f₂ : signalSpace (seqAtom z) := atom (seqAtom z) 0
  have hne : f₁ ≠ f₂ := fun heq ↦ one_ne_zero (α := ℂ)
    (by simpa [f₁, f₂, z] using congrFun (congrArg Subtype.val heq) (0 : ℕ))
  refine ⟨z, f₁, f₂, hz, hne, fun hmat ↦ hne (classicalProny_gop_unique hz (le_refl 2) hmat)⟩

/-- Concrete 1-pole degeneracy witness (`M = 1`, `c 0 = 0`, `f = 0`) showing why nonzero linear
parameters `c k ≠ 0` are assumed for unique solution of the Hankel-like system. -/
theorem hankel_degeneracy_one_pole_witness :
    ∃ (z : Fin 1 → ℂ) (q₁ q₂ : Fin 1 → ℂ), Function.Injective z ∧ q₁ ≠ q₂ ∧
      samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) 0 (0 : signalSpace (seqAtom z)) *ᵥ q₁ =
        -(fun m : Fin 1 ↦ canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z) m.1
            ((seqShiftIterOp z ^ 1) (0 : signalSpace (seqAtom z)))) ∧
      samplingMatrixRect (canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z))
        (seqShiftIterOp z) 0 (0 : signalSpace (seqAtom z)) *ᵥ q₂ =
        -(fun m : Fin 1 ↦ canonicalEvalScheme (seqZeroEval z) (seqShiftIterOp z) m.1
            ((seqShiftIterOp z ^ 1) (0 : signalSpace (seqAtom z)))) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j, ?_, ?_, ?_⟩
  · intro h; simpa using congrFun h 0
  · ext m; simp
  · ext m; simp

/-- The complex exponential function is injective on the horizontal strip
`ℝ + i[0, 2π) = {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi}`. -/
theorem exp_injOn_imagIco :
    Set.InjOn Complex.exp {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * Real.pi} := by
  rintro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : z₁.im = z₂.im + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hn_int : (-1 : ℤ) < n ∧ n < (1 : ℤ) :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos, hz₁.1, hz₂.2, him] : (-1 : ℝ) < n),
     by exact_mod_cast (by nlinarith [Real.pi_pos, hz₁.2, hz₂.1, him] : (n : ℝ) < 1)⟩
  have hn0 : n = 0 := by omega
  simpa [hn0] using hn

/-- Classical Prony exponential sequence atoms `v_{λ_k} = (e^{λ_k}, e^{2λ_k}, e^{3λ_k}, ...)`
indexed by `n : ℕ` as `n ↦ Complex.exp (((n + 1 : ℕ) : ℂ) * lam k)`. -/
noncomputable def classicalPronyExpAtom {M : ℕ} (lam : Fin M → ℂ) (k : Fin M) (n : ℕ) : ℂ :=
  Complex.exp (((n + 1 : ℕ) : ℂ) * lam k)

@[simp]
theorem classicalPronyExpAtom_apply {M : ℕ} (lam : Fin M → ℂ) (k : Fin M) (n : ℕ) :
    classicalPronyExpAtom lam k n = Complex.exp (((n + 1 : ℕ) : ℂ) * lam k) := rfl

/-- Each classical Prony exponential atom `classicalPronyExpAtom lam k` is an eigenvector of
`seqShiftOp` with eigenvalue `Complex.exp (lam k)`. -/
theorem seqShiftOp_classicalPronyExpAtom {M : ℕ} (lam : Fin M → ℂ) (k : Fin M) :
    seqShiftOp (classicalPronyExpAtom lam k) =
      Complex.exp (lam k) • classicalPronyExpAtom lam k := by
  ext n
  simp only [seqShiftOp_apply, classicalPronyExpAtom_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For pairwise distinct exponents `lam : Fin M → ℂ` lying in the strip `ℝ + i[0, 2π)`, the
classical Prony exponential atoms `classicalPronyExpAtom lam` are linearly independent in
`ℕ → ℂ`. -/
theorem classicalPronyExpAtom_linearIndependent {M : ℕ} {lam : Fin M → ℂ}
    (hlam : Function.Injective lam) (hstrip : ∀ k : Fin M, 0 ≤ (lam k).im ∧
      (lam k).im < 2 * Real.pi) :
    LinearIndependent ℂ (classicalPronyExpAtom lam) := by
  have hexp_inj : Function.Injective (fun k : Fin M ↦ Complex.exp (lam k)) :=
    fun i j hij ↦ hlam (exp_injOn_imagIco (hstrip i) (hstrip j) hij)
  refine linearIndependent_of_generator_eigenvectors seqShiftOp hexp_inj ?_
    (seqShiftOp_classicalPronyExpAtom lam)
  intro k h0
  exact Complex.exp_ne_zero (lam k) (by simpa using congrFun h0 (0 : ℕ))

/-- The restriction of `seqShiftOp` to `signalSpace (classicalPronyExpAtom lam)`. -/
noncomputable def classicalPronyExpIterOp {M : ℕ} (lam : Fin M → ℂ) :
    signalSpace (classicalPronyExpAtom lam) →ₗ[ℂ] signalSpace (classicalPronyExpAtom lam) :=
  LinearMap.restrict seqShiftOp
    (signalSpace_invariant_generator seqShiftOp (fun k ↦ Complex.exp (lam k))
      (seqShiftOp_classicalPronyExpAtom lam))

@[simp]
theorem classicalPronyExpIterOp_apply_coe {M : ℕ} (lam : Fin M → ℂ)
    (f : signalSpace (classicalPronyExpAtom lam)) :
    ((classicalPronyExpIterOp lam f : signalSpace (classicalPronyExpAtom lam)) : ℕ → ℂ) =
      seqShiftOp f.1 := rfl

/-- `classicalPronyExpIterOp lam` is an iteration operator with symbol `id` over
`fun k ↦ Complex.exp (lam k)`. -/
theorem isIterationOp_classicalPronyExpIterOp {M : ℕ} (lam : Fin M → ℂ) :
    IsIterationOp (fun k : Fin M ↦ Complex.exp (lam k)) id (classicalPronyExpIterOp lam) :=
  ⟨Set.injOn_id _, fun k ↦ Subtype.ext (by simp [seqShiftOp_classicalPronyExpAtom])⟩

/-- Evaluation at the first sequence entry (`n = 0`, corresponding to `e^{λ_k}`) on
`signalSpace (classicalPronyExpAtom lam)`. -/
def classicalPronyExpZeroEval {M : ℕ} (lam : Fin M → ℂ) :
    signalSpace (classicalPronyExpAtom lam) →ₗ[ℂ] ℂ where
  toFun f := f.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem classicalPronyExpZeroEval_apply {M : ℕ} (lam : Fin M → ℂ)
    (f : signalSpace (classicalPronyExpAtom lam)) :
    classicalPronyExpZeroEval lam f = f.1 0 := rfl

/-- The canonical evaluation scheme induced by `classicalPronyExpZeroEval lam` and
`classicalPronyExpIterOp lam` is admissible whenever `lam : Fin M → ℂ` is injective on
`ℝ + i[0, 2π)`. -/
theorem isAdmissibleEvalScheme_classicalPronyExpCanonical {M : ℕ} {lam : Fin M → ℂ}
    (hlam : Function.Injective lam)
    (hstrip : ∀ k : Fin M, 0 ≤ (lam k).im ∧ (lam k).im < 2 * Real.pi) :
    IsAdmissibleEvalScheme (classicalPronyExpAtom lam)
      (canonicalEvalScheme (classicalPronyExpZeroEval lam) (classicalPronyExpIterOp lam)) := by
  have hexp_inj : Function.Injective (fun k : Fin M ↦ Complex.exp (lam k)) :=
    fun i j hij ↦ hlam (exp_injOn_imagIco (hstrip i) (hstrip j) hij)
  refine isAdmissibleEvalScheme_canonical hexp_inj (isIterationOp_classicalPronyExpIterOp lam)
    (classicalPronyExpZeroEval lam) fun k ↦ ?_
  simp

/-- GOP uniqueness for the literal classical Prony exponential-sequence instantiation on
`ℝ + i[0, 2π)`: every signal in `signalSpace (classicalPronyExpAtom lam)` is uniquely determined
by its `(N + 1) × M` rectangular sampling matrix when `M ≤ N + 1`. -/
theorem classicalProny_exp_gop_unique {M : ℕ} {lam : Fin M → ℂ} (hlam : Function.Injective lam)
    (hstrip : ∀ k : Fin M, 0 ≤ (lam k).im ∧ (lam k).im < 2 * Real.pi) {N : ℕ}
    (hN : M ≤ N + 1) {f₁ f₂ : signalSpace (classicalPronyExpAtom lam)}
    (h : samplingMatrixRect
          (canonicalEvalScheme (classicalPronyExpZeroEval lam) (classicalPronyExpIterOp lam))
          (classicalPronyExpIterOp lam) N f₁ =
        samplingMatrixRect
          (canonicalEvalScheme (classicalPronyExpZeroEval lam) (classicalPronyExpIterOp lam))
          (classicalPronyExpIterOp lam) N f₂) : f₁ = f₂ :=
  gop_unique (classicalPronyExpAtom_linearIndependent hlam hstrip)
    (fun i j hij ↦ hlam (exp_injOn_imagIco (hstrip i) (hstrip j) hij))
    (isIterationOp_classicalPronyExpIterOp lam)
    (isAdmissibleEvalScheme_classicalPronyExpCanonical hlam hstrip) hN h

/-- Concrete non-degenerate 2-pole witness for the literal classical Prony exponential-sequence
instantiation on `ℝ + i[0, 2π)`: distinct signals in
`signalSpace (classicalPronyExpAtom ![0, Complex.I])` produce distinct rectangular sampling
matrices. -/
theorem classicalProny_exp_two_pole_separation :
    ∃ (lam : Fin 2 → ℂ) (f₁ f₂ : signalSpace (classicalPronyExpAtom lam)),
      Function.Injective lam ∧ (∀ k : Fin 2, 0 ≤ (lam k).im ∧ (lam k).im < 2 * Real.pi) ∧
      f₁ ≠ f₂ ∧
      samplingMatrixRect
          (canonicalEvalScheme (classicalPronyExpZeroEval lam) (classicalPronyExpIterOp lam))
          (classicalPronyExpIterOp lam) 1 f₁ ≠
        samplingMatrixRect
          (canonicalEvalScheme (classicalPronyExpZeroEval lam) (classicalPronyExpIterOp lam))
          (classicalPronyExpIterOp lam) 1 f₂ := by
  let lam : Fin 2 → ℂ := ![0, Complex.I]
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [lam] using hij.symm) Complex.I_ne_zero
    · simp [lam] at hij
    · rfl
  have hstrip : ∀ k : Fin 2, 0 ≤ (lam k).im ∧ (lam k).im < 2 * Real.pi := by
    intro k
    fin_cases k
    · exact ⟨by simp [lam], by simpa [lam] using mul_pos two_pos Real.pi_pos⟩
    · exact ⟨by simp [lam],
      by simpa [lam] using (by linarith [Real.two_le_pi] : (1 : ℝ) < 2 * Real.pi)⟩
  let f₁ : signalSpace (classicalPronyExpAtom lam) :=
    atom (classicalPronyExpAtom lam) 0 + atom (classicalPronyExpAtom lam) 1
  let f₂ : signalSpace (classicalPronyExpAtom lam) :=
    atom (classicalPronyExpAtom lam) 0
  have hne : f₁ ≠ f₂ := by
    intro heq
    have h1 : atom (classicalPronyExpAtom lam) 1 = 0 := by
      simpa [f₁, f₂] using heq
    have h0val := congrFun (congrArg Subtype.val h1) (0 : ℕ)
    simp [classicalPronyExpAtom] at h0val
  refine ⟨lam, f₁, f₂, hlam, hstrip, hne, ?_⟩
  intro hmat
  exact hne (classicalProny_exp_gop_unique hlam hstrip (le_refl 2) hmat)

end ClassicalSequenceInstantiation

end Papers.arxiv_2510_03510
