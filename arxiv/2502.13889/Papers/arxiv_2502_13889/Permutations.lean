module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.SplitAlgos
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Permutation Isomorphisms and Automorphism Counting (Section 5.1)

Formalizes Section 5.1 of Guyot–Jaques (`arXiv:2502.13889`) for qudit CSS codes over an arbitrary
finite field `F`:

* Physical qudit permutation unitaries `permUnitary F σ` and the set `permUnitarySet F ι`.
* Permutation isomorphisms and automorphisms for classical linear codes (`main.tex:671-686`),
  including equivalence between parity-check and generator matrices (`main.tex:678-686`).
* Permutation isomorphisms and automorphisms for CSS codes (`main.tex:689-702`), characterization
  `IsLogicalOp (cssCodespace Q) (permUnitary F τ) ↔ IsCSSPermAut Q τ`, and worked Example
  (`main.tex:704-729`).
* Proposition `equality_carnical` (`main.tex:741-751`): invariance of `(U, P)` and `U` counts under
  basis changes and column permutations.
* Lemma `lem:count-u-and-pairs` (`main.tex:755-764`): coset relation and
  `m_p = m = m_u * |Sym(H₁)|`.
* Lemma `lem:duplicate-columns` (`main.tex:770-787`) and Corollary `cor:identity-automorphisms`
  (`main.tex:789-796`): on a distance `≥ 3` CSS code, duplicate-column swaps and all elements of
  `Sym(H_A)` / `Sym(H_B)` act as logical identities.
* Proposition `upp nbr permutation` (`main.tex:801-834`) & Remark (`main.tex:836-838`):
  counterexample to the literal pair bound `m ≤ n! / (n - r)!`, sharp repaired bounds
  `p ≤ m`, `p_u ≤ m_u ≤ n! / (n - r)!`, and column membership of `U⁻¹` in `H̄₂`.
* Theorem `thm:logical-permutation-count` (`main.tex:842-858`): at most `n! / k_max!` distinct
  logical operations are implementable by physical qudit permutations on a distance `≥ 3` CSS code.

## Main results

* `isLinearCodePermIso_euclideanDual_iff`, `isMatrixPermIso_parityCheck_iff_generator`.
* `isLogicalOp_permUnitary_iff`, `example_stacked_perm_aut_not_css_aut`.
* `validUPPairs_equiv_of_basis_and_perm`, `card_validUPPairs_eq_of_generatedBy_eq`.
* `card_validPermutations_eq_card_validUPPairs`,
  `card_validUPPairs_eq_card_validUMatrices_mul_colSymGroup` (Lemma `lem:count-u-and-pairs`).
* `swap_logicalIdentity_or_minDistance_le_two_of_eq_col_xCode`,
  `swap_logicalIdentity_or_minDistance_le_two_of_eq_col_zCode` (Lemma `lem:duplicate-columns`).
* `permUnitary_logicalIdentity_of_mem_colSymGroup_xCode`,
  `permUnitary_logicalIdentity_of_mem_colSymGroup_zCode` (Corollary `cor:identity-automorphisms`).
* `counterexample_upp_nbr_permutation_pairs`, `card_validUMatrices_le_factorial_div`,
  `card_rightBlockPermPairs_le_validUPPairs`, `card_rightBlockLeftPerms_le_validUMatrices`
  (Proposition `upp nbr permutation`).
* `card_permLogicalActions_le`, `card_basis_nonCollinear_perm_le`
  (Theorem `thm:logical-permutation-count`).
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Physical Qudit Permutation Unitaries -/

/-- Physical qudit permutation unitary associated to `σ : Equiv.Perm ι`:
`(permUnitary F σ ψ).ofLp x = ψ.ofLp (x ∘ σ)`, which maps computational basis state
`|x⟩ ↦ |x ∘ σ⁻¹⟩`. -/
noncomputable def permUnitary {ι : Type*} (F : Type*) [Fintype F] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : UnitaryOp F ι where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun x : ι → F ↦ ψ.ofLp (x ∘ σ))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun x : ι → F ↦ ψ.ofLp (x ∘ σ.symm))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ by
        ext x; exact congrArg ψ.ofLp (by ext i; simp)
      right_inv := fun ψ ↦ by
        ext x; exact congrArg ψ.ofLp (by ext i; simp) }
  norm_map' := fun ψ ↦ by
    let e : (ι → F) ≃ (ι → F) := Equiv.arrowCongr σ.symm (Equiv.refl F)
    change ‖WithLp.toLp 2 (fun x : ι → F ↦ ψ.ofLp (e x))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun x : ι → F ↦ ψ.ofLp (e x))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun x : ι → F ↦ ψ.ofLp (e x))), norm_nonneg ψ]

/-- Set of physical qudit permutation unitaries on `ι`. -/
@[expose] noncomputable def permUnitarySet (F ι : Type*) [Fintype F]
    [Fintype ι] [DecidableEq ι] : Set (UnitaryOp F ι) :=
  Set.range (permUnitary (ι := ι) F)

section PermUnitary

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι]

theorem permUnitary_apply (σ : Equiv.Perm ι) (ψ : QuditSpace F ι) (x : ι → F) :
    (permUnitary F σ ψ).ofLp x = ψ.ofLp (x ∘ σ) := by rfl

theorem permUnitary_one :
    permUnitary F (1 : Equiv.Perm ι) = LinearIsometryEquiv.refl ℂ (QuditSpace F ι) := by
  ext ψ x; rfl

theorem permUnitary_mul (σ τ : Equiv.Perm ι) :
    permUnitary F (σ * τ) = compUnitary (permUnitary F σ) (permUnitary F τ) := by
  ext ψ x
  rw [compUnitary_apply, permUnitary_apply, permUnitary_apply, permUnitary_apply]
  rfl

theorem permUnitary_symm (σ : Equiv.Perm ι) :
    (permUnitary F σ).symm = permUnitary F σ⁻¹ := by
  apply LinearIsometryEquiv.ext; intro ψ
  apply (permUnitary F σ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← compUnitary_apply, ← permUnitary_mul,
    mul_inv_cancel, permUnitary_one]
  rfl

theorem permUnitary_mem_permUnitarySet (σ : Equiv.Perm ι) :
    permUnitary F σ ∈ permUnitarySet F ι :=
  ⟨σ, rfl⟩

theorem permUnitary_mul_mem_permUnitarySet {U V : UnitaryOp F ι}
    (hU : U ∈ permUnitarySet F ι) (hV : V ∈ permUnitarySet F ι) :
    compUnitary U V ∈ permUnitarySet F ι := by
  rcases hU with ⟨σ, rfl⟩
  rcases hV with ⟨τ, rfl⟩
  exact ⟨σ * τ, permUnitary_mul σ τ⟩

theorem permUnitary_refl_mem_permUnitarySet :
    LinearIsometryEquiv.refl ℂ (QuditSpace F ι) ∈ permUnitarySet F ι :=
  ⟨1, permUnitary_one⟩

theorem conjUnitary_permUnitary_pauli [Field F] (σ : Equiv.Perm ι) (a b : ι → F) :
    conjUnitary (permUnitary F σ) (stdQuditPauliUnitary a b) =
      stdQuditPauliUnitary (a ∘ σ.symm) (b ∘ σ.symm) := by
  ext ψ y
  simp only [conjUnitary_apply, permUnitary_symm, permUnitary_apply, stdQuditPauliUnitary_apply,
    stdQuditPauli_apply]
  have hdot : b ⬝ᵥ (y ∘ σ) = (b ∘ σ.symm) ⬝ᵥ y := by
    simp only [dotProduct]
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have harg : (y ∘ σ - a) ∘ σ.symm = y - a ∘ σ.symm := by
    ext i; simp
  change AddChar.FiniteField.primitiveChar_to_Complex F (b ⬝ᵥ (y ∘ σ)) *
      ψ.ofLp ((y ∘ σ - a) ∘ σ.symm) =
    AddChar.FiniteField.primitiveChar_to_Complex F ((b ∘ σ.symm) ⬝ᵥ y) *
      ψ.ofLp (y - a ∘ σ.symm)
  rw [hdot, harg]

theorem permUnitary_cssCosetVector [Field F] {C : LinearCode F ι} {σ : Equiv.Perm ι}
    (hC : ∀ a : ι → F, a ∈ C ↔ a ∘ σ ∈ C) (x : ι → F) :
    permUnitary F σ (cssCosetVector C x) = cssCosetVector C (x ∘ σ.symm) := by
  classical
  ext y
  rw [permUnitary_apply]
  have hiff : y ∘ σ - x ∈ C ↔ y - x ∘ σ.symm ∈ C := by
    rw [hC (y - x ∘ σ.symm)]
    have heq : (y - x ∘ σ.symm) ∘ σ = y ∘ σ - x := by ext i; simp
    rw [heq]
  by_cases hy : y ∘ σ - x ∈ C
  · rw [cssCosetVector_apply_of_mem hy, cssCosetVector_apply_of_mem (hiff.mp hy)]
  · rw [cssCosetVector_apply_of_notMem hy, cssCosetVector_apply_of_notMem (mt hiff.mpr hy)]

end PermUnitary

/-! ### 2. Permutation Isomorphisms of Classical and CSS Codes (`main.tex:671-736`) -/

section PermIsoDefs

variable {F r ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Entry formula for a permutation matrix: `(σ.permMatrix F) i j = if σ i = j then 1 else 0`. -/
theorem permMatrix_apply_eq [Finite ι] (σ : Equiv.Perm ι) (i j : ι) :
    (σ.permMatrix F) i j = if σ i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  have h := congrFun (Matrix.permMatrix_mulVec (R := F) (σ := σ) (v := Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply] at h
  exact h

/-- Entry formula for right multiplication by a permutation matrix:
`(A * σ.permMatrix F) i j = A i (σ⁻¹ j)`. -/
theorem mul_permMatrix_apply {m : Type*} (A : Matrix m ι F) (σ : Equiv.Perm ι) (i : m) (j : ι) :
    (A * σ.permMatrix F) i j = A i (σ⁻¹ j) := by
  have h := congrFun (Matrix.vecMul_permMatrix (v := A.row i) (σ := σ) (R := F)) j
  simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row_apply] using h

theorem mul_permMatrix_col {m : Type*} (A : Matrix m ι F) (σ : Equiv.Perm ι) (j : ι) :
    (A * σ.permMatrix F).col j = A.col (σ⁻¹ j) := by
  ext i; exact mul_permMatrix_apply A σ i j

theorem mul_permMatrix_row {m : Type*} (A : Matrix m ι F) (σ : Equiv.Perm ι) (i : m) :
    (A * σ.permMatrix F).row i = A.row i ∘ σ.symm := by
  ext j; exact mul_permMatrix_apply A σ i j

omit [DecidableEq ι] in
theorem dotProduct_comp_perm (τ : Equiv.Perm ι) (u v : ι → F) :
    (u ∘ τ) ⬝ᵥ (v ∘ τ) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp τ (fun i ↦ u i * v i)

/-- **Section 5.1 Definition (matrix form)** (`main.tex:671-676`): `τ ∈ S_n` is a matrix
permutation isomorphism from `H₁` to `H₂` iff there exists `U ∈ GL_r(F)` with
`U * H₁ = H₂ * P_τ`. -/
@[expose] def IsMatrixPermIso [Fintype r] [DecidableEq r] (H₁ H₂ : Matrix r ι F)
    (τ : Equiv.Perm ι) : Prop :=
  ∃ U : GL r F, (U : Matrix r r F) * H₁ = H₂ * τ.permMatrix F

/-- **Section 5.1 Definition (code form)** (`main.tex:671-676`): `τ ∈ S_n` is a permutation
isomorphism from classical linear code `C₁` to `C₂` iff `c ∈ C₁ ↔ c ∘ τ ∈ C₂` for all `c`. -/
@[expose] def IsLinearCodePermIso (C₁ C₂ : LinearCode F ι) (τ : Equiv.Perm ι) : Prop :=
  ∀ c : ι → F, c ∈ C₁ ↔ c ∘ τ ∈ C₂

/-- A permutation automorphism of a classical linear code `C`. -/
@[expose] def IsLinearCodePermAut (C : LinearCode F ι) (τ : Equiv.Perm ι) : Prop :=
  IsLinearCodePermIso C C τ

omit [Fintype ι] [DecidableEq ι] in
theorem isLinearCodePermIso_iff_inv {C₁ C₂ : LinearCode F ι} {τ : Equiv.Perm ι} :
    IsLinearCodePermIso C₁ C₂ τ ↔ ∀ c : ι → F, c ∈ C₂ ↔ c ∘ τ.symm ∈ C₁ := by
  constructor
  · intro h c
    have hc := h (c ∘ τ.symm)
    have hcomp : (c ∘ τ.symm) ∘ τ = c := by ext i; simp
    rw [hcomp] at hc; exact hc.symm
  · intro h c
    have hc := h (c ∘ τ)
    have hcomp : (c ∘ τ) ∘ τ.symm = c := by ext i; simp
    rw [hcomp] at hc; exact hc.symm

omit [DecidableEq ι] in
/-- **Section 5.1 Remark (duality invariance)** (`main.tex:678-686`): a permutation `τ` is a
permutation isomorphism from `C₁` to `C₂` iff it is a permutation isomorphism from
`C₁.euclideanDual` to `C₂.euclideanDual`. -/
theorem isLinearCodePermIso_euclideanDual_iff (C₁ C₂ : LinearCode F ι) (τ : Equiv.Perm ι) :
    IsLinearCodePermIso C₁.euclideanDual C₂.euclideanDual τ ↔ IsLinearCodePermIso C₁ C₂ τ := by
  have hfwd : ∀ (D₁ D₂ : LinearCode F ι), IsLinearCodePermIso D₁ D₂ τ →
      IsLinearCodePermIso D₁.euclideanDual D₂.euclideanDual τ := by
    intro D₁ D₂ h v
    simp only [Submodule.mem_euclideanDual']
    constructor
    · intro hv w hw
      have hw' : w ∘ τ.symm ∈ D₁ := (isLinearCodePermIso_iff_inv.mp h w).mp hw
      have hdot := hv (w ∘ τ.symm) hw'
      have heq : (v ∘ τ) ⬝ᵥ w = v ⬝ᵥ (w ∘ τ.symm) := by
        rw [← dotProduct_comp_perm τ v (w ∘ τ.symm)]
        congr 1; ext i; simp
      rw [heq]; exact hdot
    · intro hv w hw
      have hw' : w ∘ τ ∈ D₂ := (h w).mp hw
      rw [← dotProduct_comp_perm τ v w]
      exact hv (w ∘ τ) hw'
  constructor
  · intro h
    have h' := hfwd C₁.euclideanDual C₂.euclideanDual h
    rwa [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_euclideanDual] at h'
  · exact hfwd C₁ C₂

omit [Fintype ι] [DecidableEq ι] in
private lemma mul_left_eq_self_of_linearIndependent_row [Fintype r] [DecidableEq r]
    {M : Matrix r ι F} (hM : LinearIndependent F M.row) {A : Matrix r r F}
    (hA : A * M = M) : A = 1 := by
  ext i j
  let ei : r → F := Pi.single i 1
  have hrow : (A.row i) ᵥ* M = ei ᵥ* M := by
    ext k
    have h1 := congrFun (congrFun hA i) k
    simpa [ei, Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row_apply, Pi.single_apply]
      using h1
  have hsub : (A.row i - ei) ᵥ* M = 0 := by
    rw [Matrix.sub_vecMul, hrow, sub_self]
  have hlin : ∑ l : r, (A.row i l - ei l) • M.row l = 0 := by
    ext k
    have hk := congrFun hsub k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using hk
  have hzero := Fintype.linearIndependent_iff.mp hM _ hlin j
  rw [sub_eq_zero] at hzero
  simpa [ei, Matrix.row_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hzero

/-- Equivalence between matrix form `∃ U ∈ GL_r(F), U * M₁ = M₂ * P_τ` and row-space permutation
isomorphism for full-row-rank matrices `M₁, M₂`. -/
theorem isMatrixPermIso_iff_generatedBy [Fintype r] [DecidableEq r] {M₁ M₂ : Matrix r ι F}
    (hM₁ : LinearIndependent F M₁.row) (hM₂ : LinearIndependent F M₂.row) (τ : Equiv.Perm ι) :
    IsMatrixPermIso M₁ M₂ τ ↔ IsLinearCodePermIso M₁.generatedBy M₂.generatedBy τ := by
  constructor
  · rintro ⟨U, hU⟩ v
    rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ᵥ* (U⁻¹ : GL r F).val, ?_⟩
      ext j
      have h1 : (a ᵥ* (U⁻¹ : GL r F).val) ᵥ* (M₂ * τ.permMatrix F) = a ᵥ* M₁ := by
        rw [← hU, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      have h2 := congrFun h1 (τ j)
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix] at h2
      simpa using h2
    · rintro ⟨b, hb⟩
      refine ⟨b ᵥ* (U : Matrix r r F), ?_⟩
      ext j
      have h1 : b ᵥ* M₂ ᵥ* τ.permMatrix F = (b ᵥ* (U : Matrix r r F)) ᵥ* M₁ := by
        rw [Matrix.vecMul_vecMul, ← hU, Matrix.vecMul_vecMul]
      have h2 := congrFun h1 j
      rw [Matrix.vecMul_permMatrix] at h2
      have h3 := congrFun hb (τ.symm j)
      simpa [← h2] using h3
  · intro h
    have hrow₂ : ∀ i : r, ∃ a : r → F, a ᵥ* M₁ = M₂.row i ∘ τ.symm := by
      intro i
      have hmem : M₂.row i ∘ τ.symm ∈ M₁.generatedBy :=
        (isLinearCodePermIso_iff_inv.mp h (M₂.row i)).mp (Matrix.row_mem_generatedBy M₂ i)
      exact Matrix.mem_generatedBy_iff.mp hmem
    choose A hA using hrow₂
    let Amat : Matrix r r F := Matrix.of A
    have hAM₁ : Amat * M₁ = M₂ * τ.permMatrix F := by
      ext i j
      have h1 := congrFun (hA i) j
      rw [mul_permMatrix_apply]
      simpa [Amat, Matrix.vecMul, Matrix.mul_apply, dotProduct] using h1
    have hrow₁ : ∀ i : r, ∃ b : r → F, b ᵥ* M₂ = M₁.row i ∘ τ := by
      intro i
      have hmem : M₁.row i ∘ τ ∈ M₂.generatedBy :=
        (h (M₁.row i)).mp (Matrix.row_mem_generatedBy M₁ i)
      exact Matrix.mem_generatedBy_iff.mp hmem
    choose B hB using hrow₁
    let Bmat : Matrix r r F := Matrix.of B
    have hBM₂ : Bmat * (M₂ * τ.permMatrix F) = M₁ := by
      ext i j
      rw [← Matrix.mul_assoc, mul_permMatrix_apply]
      have h1 := congrFun (hB i) (τ⁻¹ j)
      simpa [Bmat, Matrix.vecMul, Matrix.mul_apply, dotProduct] using h1
    have hBA : Bmat * Amat = 1 := by
      apply mul_left_eq_self_of_linearIndependent_row hM₁
      rw [Matrix.mul_assoc, hAM₁, hBM₂]
    have hAB : Amat * Bmat = 1 := by
      have hM₂P : LinearIndependent F (M₂ * τ.permMatrix F).row := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        apply Fintype.linearIndependent_iff.mp hM₂ c
        ext j
        have hj := congrFun hc (τ j)
        simpa [Finset.sum_apply, mul_permMatrix_row] using hj
      apply mul_left_eq_self_of_linearIndependent_row hM₂P
      rw [Matrix.mul_assoc, hBM₂, hAM₁]
    exact ⟨⟨Amat, Bmat, hAB, hBA⟩, hAM₁⟩

/-- **Section 5.1 Remark** (`main.tex:678-686`): a permutation `τ` is a matrix permutation
isomorphism of full-row-rank parity-check matrices `H₁, H₂` of `C₁, C₂` iff it is a matrix
permutation isomorphism of full-row-rank generator matrices `G₁, G₂` of `C₁, C₂` (and iff
`IsLinearCodePermIso C₁ C₂ τ`). -/
theorem isMatrixPermIso_parityCheck_iff_generator {rH rG : Type*}
    [Fintype rH] [DecidableEq rH] [Fintype rG] [DecidableEq rG]
    {C₁ C₂ : LinearCode F ι}
    {H₁ H₂ : Matrix rH ι F} (hH₁ : C₁.IsParityCheckMatrix H₁) (hH₂ : C₂.IsParityCheckMatrix H₂)
    (hliH₁ : LinearIndependent F H₁.row) (hliH₂ : LinearIndependent F H₂.row)
    {G₁ G₂ : Matrix rG ι F} (hG₁ : C₁.IsGeneratorMatrix G₁) (hG₂ : C₂.IsGeneratorMatrix G₂)
    (hliG₁ : LinearIndependent F G₁.row) (hliG₂ : LinearIndependent F G₂.row)
    (τ : Equiv.Perm ι) :
    IsMatrixPermIso H₁ H₂ τ ↔ IsMatrixPermIso G₁ G₂ τ := by
  have hH₁_gen : H₁.generatedBy = C₁.euclideanDual := by
    rw [← (LinearCode.isParityCheckMatrix_def C₁ H₁).mp hH₁,
      Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hH₂_gen : H₂.generatedBy = C₂.euclideanDual := by
    rw [← (LinearCode.isParityCheckMatrix_def C₂ H₂).mp hH₂,
      Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  have hG₁_gen : G₁.generatedBy = C₁ := (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁
  have hG₂_gen : G₂.generatedBy = C₂ := (LinearCode.isGeneratorMatrix_def C₂ G₂).mp hG₂
  rw [isMatrixPermIso_iff_generatedBy hliH₁ hliH₂, hH₁_gen, hH₂_gen,
    isLinearCodePermIso_euclideanDual_iff, ← hG₁_gen, ← hG₂_gen,
    ← isMatrixPermIso_iff_generatedBy hliG₁ hliG₂]

/-- **Section 5.1 CSS Permutation Isomorphism** (`main.tex:689-694`): `τ ∈ S_n` is a permutation
isomorphism from `Q₁` to `Q₂` iff it is a permutation isomorphism from `Q₁.xCode` to `Q₂.xCode`
and from `Q₁.zCode` to `Q₂.zCode`. -/
@[expose] def IsCSSPermIso {mX₁ mZ₁ mX₂ mZ₂ : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι) (τ : Equiv.Perm ι) : Prop :=
  IsLinearCodePermIso Q₁.xCode Q₂.xCode τ ∧ IsLinearCodePermIso Q₁.zCode Q₂.zCode τ

/-- A permutation automorphism of a CSS code `Q`. -/
@[expose] def IsCSSPermAut {mX mZ : Type*} [Fintype mX] [Fintype mZ]
    (Q : CSSCode F mX mZ ι) (τ : Equiv.Perm ι) : Prop :=
  IsCSSPermIso Q Q τ

omit [DecidableEq ι] in
theorem isCSSPermIso_iff_stabilizers {mX₁ mZ₁ mX₂ mZ₂ : Type*}
    [Fintype mX₁] [Fintype mZ₁] [Fintype mX₂] [Fintype mZ₂]
    (Q₁ : CSSCode F mX₁ mZ₁ ι) (Q₂ : CSSCode F mX₂ mZ₂ ι) (τ : Equiv.Perm ι) :
    IsCSSPermIso Q₁ Q₂ τ ↔
      IsLinearCodePermIso Q₁.xStabilizer Q₂.xStabilizer τ ∧
      IsLinearCodePermIso Q₁.zStabilizer Q₂.zStabilizer τ := by
  unfold IsCSSPermIso
  rw [← Q₁.euclideanDual_xStabilizer, ← Q₂.euclideanDual_xStabilizer,
    ← Q₁.euclideanDual_zStabilizer, ← Q₂.euclideanDual_zStabilizer,
    isLinearCodePermIso_euclideanDual_iff, isLinearCodePermIso_euclideanDual_iff]

/-- Stacked parity-check block-diagonal equation (`main.tex:695-702`): if `U₁ * H₁₁ = H₂₁ * P_τ`
and `U₂ * H₁₂ = H₂₂ * P_τ`, then `diag(U₁, U₂) * [H₁₁; H₁₂] = [H₂₁; H₂₂] * P_τ`. -/
theorem fromRows_blockDiag_mul_eq {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    {H₁₁ H₂₁ : Matrix r₁ ι F} {H₁₂ H₂₂ : Matrix r₂ ι F}
    {U₁ : Matrix r₁ r₁ F} {U₂ : Matrix r₂ r₂ F} {τ : Equiv.Perm ι}
    (h1 : U₁ * H₁₁ = H₂₁ * τ.permMatrix F) (h2 : U₂ * H₁₂ = H₂₂ * τ.permMatrix F) :
    Matrix.fromBlocks U₁ 0 0 U₂ * Matrix.fromRows H₁₁ H₁₂ =
      Matrix.fromRows H₂₁ H₂₂ * τ.permMatrix F := by
  ext i j
  rw [mul_permMatrix_apply]
  cases i with
  | inl a =>
    have ha := congrFun (congrFun h1 a) j
    rw [mul_permMatrix_apply, Matrix.mul_apply] at ha
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ a₁, U₁ a a₁ * H₁₁ a₁ j) + (∑ a₂, (0 : F) * H₁₂ a₂ j) = H₂₁ a (τ⁻¹ j)
    simpa using ha
  | inr b =>
    have hb := congrFun (congrFun h2 b) j
    rw [mul_permMatrix_apply, Matrix.mul_apply] at hb
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (∑ a₁, (0 : F) * H₁₁ a₁ j) + (∑ a₂, U₂ b a₂ * H₁₂ a₂ j) = H₂₂ b (τ⁻¹ j)
    simpa using hb

/-- Characterization of logical physical-permutation operators on a qudit CSS code:
`permUnitary F τ` is a logical operator on `cssCodespace Q` if and only if `τ` is a permutation
automorphism of `Q`. -/
theorem isLogicalOp_permUnitary_iff [Fintype F] {mX mZ : Type*}
    [Fintype mX] [Fintype mZ] (Q : CSSCode F mX mZ ι) (τ : Equiv.Perm ι) :
    IsLogicalOp (cssCodespace Q) (permUnitary F τ) ↔ IsCSSPermAut Q τ := by
  classical
  rw [IsCSSPermAut, isCSSPermIso_iff_stabilizers]
  constructor
  · intro hlog
    have hlog_inv : IsLogicalOp (cssCodespace Q) (permUnitary F τ⁻¹) := by
      rw [← permUnitary_symm]
      let f : cssCodespace Q →ₗ[ℂ] cssCodespace Q :=
        { toFun := fun u ↦ ⟨permUnitary F τ u.1, hlog u.1 u.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      have hinj : Function.Injective f := fun u v h ↦
        Subtype.ext ((permUnitary F τ).injective (congrArg Subtype.val h))
      have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
      intro u hu
      obtain ⟨v, hv⟩ := hsurj ⟨u, hu⟩
      have heq : (permUnitary F τ).symm u = v.1 := by
        apply (permUnitary F τ).injective
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact (congrArg Subtype.val hv).symm
      rw [heq]; exact v.2
    have hfwd : ∀ σ : Equiv.Perm ι, IsLogicalOp (cssCodespace Q) (permUnitary F σ) →
        (∀ a ∈ Q.xStabilizer, a ∘ σ.symm ∈ Q.xStabilizer) ∧
        (∀ b ∈ Q.zStabilizer, b ∘ σ.symm ∈ Q.zStabilizer) := by
      intro σ hσ
      constructor
      · intro a ha
        have hid : IsUnitaryLogicalIdentity (cssCodespace Q) (stdQuditPauliUnitary a 0) := by
          intro u hu; rw [stdQuditPauliUnitary_apply]
          exact stdQuditPauli_x_eq_self_of_mem_cssCodespace Q ha hu
        have hconj := (isLogicalOp_iff_conj_unitaryLogicalIdentity (cssCodespace Q) _).mp hσ _ hid
        rw [conjUnitary_permUnitary_pauli] at hconj
        have hact : ∀ u ∈ cssCodespace Q, stdQuditPauli (a ∘ σ.symm) 0 u = (1 : ℂ) • u := by
          intro u hu; simpa [stdQuditPauliUnitary_apply] using hconj u hu
        exact ((stdQuditPauli_acts_as_scalar_on_codespace_iff Q _ _ 1).mp hact).1
      · intro b hb
        have hid : IsUnitaryLogicalIdentity (cssCodespace Q) (stdQuditPauliUnitary 0 b) := by
          intro u hu; rw [stdQuditPauliUnitary_apply]
          exact stdQuditPauli_z_eq_self_of_mem_cssCodespace Q hb hu
        have hconj := (isLogicalOp_iff_conj_unitaryLogicalIdentity (cssCodespace Q) _).mp hσ _ hid
        rw [conjUnitary_permUnitary_pauli] at hconj
        have hact : ∀ u ∈ cssCodespace Q, stdQuditPauli 0 (b ∘ σ.symm) u = (1 : ℂ) • u := by
          intro u hu; simpa [stdQuditPauliUnitary_apply] using hconj u hu
        exact ((stdQuditPauli_acts_as_scalar_on_codespace_iff Q _ _ 1).mp hact).2.1
    obtain ⟨hX1, hZ1⟩ := hfwd τ hlog
    obtain ⟨hX2, hZ2⟩ := hfwd τ⁻¹ hlog_inv
    have hinv_symm : (τ⁻¹).symm = τ := rfl
    refine ⟨fun a ↦ ⟨fun ha ↦ hinv_symm ▸ hX2 a ha, fun ha ↦ ?_⟩,
      fun b ↦ ⟨fun hb ↦ hinv_symm ▸ hZ2 b hb, fun hb ↦ ?_⟩⟩
    · have h1 := hX1 (a ∘ τ) ha
      have heq : (a ∘ τ) ∘ τ.symm = a := by ext i; simp
      rwa [heq] at h1
    · have h1 := hZ1 (b ∘ τ) hb
      have heq : (b ∘ τ) ∘ τ.symm = b := by ext i; simp
      rwa [heq] at h1
  · rintro ⟨hX, hZ⟩ u hu
    rw [mem_cssCodespace_iff_stabilized] at hu ⊢
    constructor
    · intro a ha
      have ha' : a ∘ τ ∈ Q.xStabilizer := (hX a).mp ha
      have hconj := congrArg (fun (U : UnitaryOp F ι) ↦ U (permUnitary F τ u))
        (conjUnitary_permUnitary_pauli (F := F) τ (a ∘ τ) 0)
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply] at hconj
      have heq : (a ∘ τ) ∘ τ.symm = a := by ext i; simp
      have h0 : (0 : ι → F) ∘ τ.symm = 0 := rfl
      rw [heq, h0, stdQuditPauliUnitary_apply, stdQuditPauliUnitary_apply] at hconj
      rw [← hconj, hu.1 (a ∘ τ) ha']
    · intro b hb
      have hb' : b ∘ τ ∈ Q.zStabilizer := (hZ b).mp hb
      have hconj := congrArg (fun (U : UnitaryOp F ι) ↦ U (permUnitary F τ u))
        (conjUnitary_permUnitary_pauli (F := F) τ 0 (b ∘ τ))
      rw [conjUnitary_apply, LinearIsometryEquiv.symm_apply_apply] at hconj
      have heq : (b ∘ τ) ∘ τ.symm = b := by ext i; simp
      have h0 : (0 : ι → F) ∘ τ.symm = 0 := rfl
      rw [heq, h0, stdQuditPauliUnitary_apply, stdQuditPauliUnitary_apply] at hconj
      rw [← hconj, hu.2 (b ∘ τ) hb']

/-- **Section 5.1 Worked Example** (`main.tex:704-729`): for `H₁ = !![1, 1, 0]` and
`H₂ = !![0, 1, 1]` over `ZMod 2`, the 3-cycle `σ = (0 1 2)` is a permutation automorphism of the
stacked matrix `H = [H₁; H₂]` (with `U = !![0, 1; 1, 1]`), yet `σ` is not a permutation
automorphism of `H₁.checkedBy` (hence not of a CSS code with checks `H₁, H₂`). -/
theorem example_stacked_perm_aut_not_css_aut :
    let H₁ : Matrix (Fin 1) (Fin 3) (ZMod 2) := !![1, 1, 0]
    let H₂ : Matrix (Fin 1) (Fin 3) (ZMod 2) := !![0, 1, 1]
    let H : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]
    let U : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
        left_inv := by decide, right_inv := by decide }
    (∃ Ugl : GL (Fin 2) (ZMod 2), (Ugl : Matrix (Fin 2) (Fin 2) (ZMod 2)) = U ∧
      U * H = H * σ.permMatrix (ZMod 2)) ∧
    ¬ IsLinearCodePermAut H₁.checkedBy σ ∧ ¬ IsLinearCodePermAut H₂.checkedBy σ := by
  intro H₁ H₂ H U σ
  refine ⟨?_, ?_, ?_⟩
  · let V : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 0]
    have hUV : U * V = 1 := by decide
    have hVU : V * U = 1 := by decide
    refine ⟨⟨U, V, hUV, hVU⟩, rfl, ?_⟩
    ext i j
    rw [mul_permMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  · intro haut
    have hmem : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ H₁.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]; decide
    have hmem' : (![1, 1, 0] : Fin 3 → ZMod 2) ∘ σ ∈ H₁.checkedBy := (haut _).mp hmem
    rw [Matrix.mem_checkedBy_iff] at hmem'
    have h0 := congrFun hmem' 0
    have hne : (H₁ *ᵥ ((![1, 1, 0] : Fin 3 → ZMod 2) ∘ σ)) 0 ≠ 0 := by decide
    exact hne h0
  · intro haut
    have hmem : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ H₂.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]; decide
    have hmem' : (![0, 1, 1] : Fin 3 → ZMod 2) ∘ σ ∈ H₂.checkedBy := (haut _).mp hmem
    rw [Matrix.mem_checkedBy_iff] at hmem'
    have h0 := congrFun hmem' 0
    have hne : (H₂ *ᵥ ((![0, 1, 1] : Fin 3 → ZMod 2) ∘ σ)) 0 ≠ 0 := by decide
    exact hne h0

end PermIsoDefs

/-! ### 3. Counting Pairs, Matrices, and Cosets (`equality_carnical`, `lem:count-u-and-pairs`) -/

section CountingPairs

variable {F r ι : Type*} [Field F] [Fintype r] [DecidableEq r] [Fintype ι] [DecidableEq ι]

/-- Set of valid pairs `(U, τ)` satisfying `U * H₂ = H₁ * τ.permMatrix F` (`main.tex:742, 756`). -/
@[expose] def validUPPairs (H₁ H₂ : Matrix r ι F) : Set (GL r F × Equiv.Perm ι) :=
  {p | (p.1 : Matrix r r F) * H₂ = H₁ * p.2.permMatrix F}

/-- Set of invertible matrices `U` appearing in at least one valid pair `(U, τ)` for `(H₁, H₂)`. -/
@[expose] def validUMatrices (H₁ H₂ : Matrix r ι F) : Set (GL r F) :=
  Prod.fst '' validUPPairs H₁ H₂

/-- Set of permutations `τ` appearing in at least one valid pair `(U, τ)` for `(H₁, H₂)`. -/
@[expose] def validPermutations (H₁ H₂ : Matrix r ι F) : Set (Equiv.Perm ι) :=
  Prod.snd '' validUPPairs H₁ H₂

omit [Fintype r] [DecidableEq r] in
/-- Subgroup `Sym(H₁) := {σ ∈ S_n : H₁ * P_σ = H₁}` of column-preserving permutations
(`main.tex:756`). -/
def colSymGroup (H₁ : Matrix r ι F) : Subgroup (Equiv.Perm ι) where
  carrier := {σ | H₁ * σ.permMatrix F = H₁}
  one_mem' := by simp [Matrix.permMatrix_one]
  mul_mem' {σ τ} hσ hτ := by
    change H₁ * (σ * τ).permMatrix F = H₁
    rw [Matrix.permMatrix_mul, ← Matrix.mul_assoc, hτ, hσ]
  inv_mem' {σ} hσ := by
    change H₁ * (σ⁻¹).permMatrix F = H₁
    calc H₁ * (σ⁻¹).permMatrix F
        = (H₁ * σ.permMatrix F) * (σ⁻¹).permMatrix F := by rw [hσ]
      _ = H₁ * (σ.permMatrix F * (σ⁻¹).permMatrix F) := by rw [Matrix.mul_assoc]
      _ = H₁ * (σ⁻¹ * σ).permMatrix F := by rw [Matrix.permMatrix_mul]
      _ = H₁ := by simp [Matrix.permMatrix_one]

omit [Fintype r] [DecidableEq r] in
theorem mem_colSymGroup_iff (H₁ : Matrix r ι F) (σ : Equiv.Perm ι) :
    σ ∈ colSymGroup H₁ ↔ H₁ * σ.permMatrix F = H₁ := by rfl

omit [Fintype r] [DecidableEq r] in
theorem mem_colSymGroup_iff_col_eq (H₁ : Matrix r ι F) (σ : Equiv.Perm ι) :
    σ ∈ colSymGroup H₁ ↔ ∀ j : ι, H₁.col (σ j) = H₁.col j := by
  rw [mem_colSymGroup_iff]
  constructor
  · intro h j
    ext i
    have hij := congrFun (congrFun h i) (σ j)
    rw [mul_permMatrix_apply] at hij
    simpa using hij.symm
  · intro h
    ext i j
    rw [mul_permMatrix_apply]
    have hj := congrFun (h (σ⁻¹ j)) i
    simpa using hj.symm

/-- **Proposition `equality_carnical` (explicit bijection)** (`main.tex:741-751`): left-multiplying
`H₁, H₂` by invertible matrices `W₁, W₂` and right-multiplying by permutation matrices `P₁, P₂`
induces an explicit bijection on valid `(U, τ)` pairs. -/
def validUPPairs_equiv_of_basis_and_perm (H₁ H₂ : Matrix r ι F)
    (W₁ W₂ : GL r F) (σ₁ σ₂ : Equiv.Perm ι) :
    validUPPairs H₁ H₂ ≃
      validUPPairs ((W₁ : Matrix r r F) * H₁ * σ₁.permMatrix F)
        ((W₂ : Matrix r r F) * H₂ * σ₂.permMatrix F) where
  toFun p :=
    ⟨(W₁ * p.1.1 * W₂⁻¹, σ₂ * p.1.2 * σ₁⁻¹), by
      have hp : (p.1.1 : Matrix r r F) * H₂ = H₁ * p.1.2.permMatrix F := p.2
      change (W₁.val * p.1.1.val * (W₂⁻¹).val) * (W₂.val * H₂ * σ₂.permMatrix F) =
        (W₁.val * H₁ * σ₁.permMatrix F) * (σ₂ * p.1.2 * σ₁⁻¹).permMatrix F
      calc (W₁.val * p.1.1.val * (W₂⁻¹).val) * (W₂.val * H₂ * σ₂.permMatrix F)
          = W₁.val * p.1.1.val * ((W₂⁻¹).val * W₂.val) * H₂ * σ₂.permMatrix F := by
              simp only [Matrix.mul_assoc]
        _ = W₁.val * (p.1.1.val * H₂) * σ₂.permMatrix F := by
              rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W₁.val * (H₁ * p.1.2.permMatrix F) * σ₂.permMatrix F := by rw [hp]
        _ = W₁.val * H₁ * (σ₁.permMatrix F * (σ₁⁻¹).permMatrix F) *
              p.1.2.permMatrix F * σ₂.permMatrix F := by
              rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (W₁.val * H₁ * σ₁.permMatrix F) * (σ₂ * p.1.2 * σ₁⁻¹).permMatrix F := by
              rw [Matrix.permMatrix_mul, Matrix.permMatrix_mul]; simp only [Matrix.mul_assoc]⟩
  invFun q :=
    ⟨(W₁⁻¹ * q.1.1 * W₂, σ₂⁻¹ * q.1.2 * σ₁), by
      have hq : q.1.1.val * (W₂.val * H₂ * σ₂.permMatrix F) =
          (W₁.val * H₁ * σ₁.permMatrix F) * q.1.2.permMatrix F := q.2
      change ((W₁⁻¹).val * q.1.1.val * W₂.val) * H₂ = H₁ * (σ₂⁻¹ * q.1.2 * σ₁).permMatrix F
      have h1 := congrArg (fun M ↦ (W₁⁻¹).val * M * (σ₂⁻¹).permMatrix F) hq
      have hL : (W₁⁻¹).val * (q.1.1.val * (W₂.val * H₂ * σ₂.permMatrix F)) * (σ₂⁻¹).permMatrix F =
          ((W₁⁻¹).val * q.1.1.val * W₂.val) * H₂ := by
        calc _ = (W₁⁻¹).val * q.1.1.val * W₂.val * H₂ * (σ₂.permMatrix F * (σ₂⁻¹).permMatrix F) :=
              by simp only [Matrix.mul_assoc]
          _ = ((W₁⁻¹).val * q.1.1.val * W₂.val) * H₂ := by
              rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, Matrix.mul_one]
      have hR : (W₁⁻¹).val * ((W₁.val * H₁ * σ₁.permMatrix F) * q.1.2.permMatrix F) *
          (σ₂⁻¹).permMatrix F = H₁ * (σ₂⁻¹ * q.1.2 * σ₁).permMatrix F := by
        calc _ = ((W₁⁻¹).val * W₁.val) * H₁ *
              (σ₁.permMatrix F * q.1.2.permMatrix F * (σ₂⁻¹).permMatrix F) := by
              simp only [Matrix.mul_assoc]
          _ = H₁ * (σ₂⁻¹ * q.1.2 * σ₁).permMatrix F := by
              rw [Units.inv_mul, Matrix.one_mul, Matrix.permMatrix_mul, Matrix.permMatrix_mul]
              simp only [Matrix.mul_assoc]
      rw [hL, hR] at h1; exact h1⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> group
  right_inv q := by
    apply Subtype.ext; apply Prod.ext <;> group

/-- **Proposition `equality_carnical` (`U`-count invariance)** (`main.tex:741-751`): left
multiplication by invertible `W₁, W₂` and permuting columns by `σ₁, σ₂` preserves the number of
distinct valid matrices `U`. -/
def validUMatrices_equiv_of_basis_and_perm (H₁ H₂ : Matrix r ι F)
    (W₁ W₂ : GL r F) (σ₁ σ₂ : Equiv.Perm ι) :
    validUMatrices H₁ H₂ ≃
      validUMatrices ((W₁ : Matrix r r F) * H₁ * σ₁.permMatrix F)
        ((W₂ : Matrix r r F) * H₂ * σ₂.permMatrix F) where
  toFun u :=
    ⟨W₁ * u.1 * W₂⁻¹, by
      obtain ⟨⟨_, τ⟩, hmem, rfl⟩ := u.2
      exact ⟨(validUPPairs_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂ ⟨(u.1, τ), hmem⟩).1,
        (validUPPairs_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂ ⟨(u.1, τ), hmem⟩).2, rfl⟩⟩
  invFun v :=
    ⟨W₁⁻¹ * v.1 * W₂, by
      obtain ⟨⟨_, τ⟩, hmem, rfl⟩ := v.2
      exact ⟨((validUPPairs_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂).symm ⟨(v.1, τ), hmem⟩).1,
        ((validUPPairs_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂).symm ⟨(v.1, τ), hmem⟩).2, rfl⟩⟩
  left_inv u := Subtype.ext (by group)
  right_inv v := Subtype.ext (by group)

/-- **Proposition `equality_carnical` (row-space invariance)** (`main.tex:741-751`): for
full-row-rank matrices `H₁, H₁', H₂, H₂'` with `H₁.generatedBy = H₁'.generatedBy` and
`H₂.generatedBy = H₂'.generatedBy`, and any column permutations `σ₁, σ₂`, the numbers of valid
pairs `(U, P)` and valid matrices `U` for `(H₁, H₂)` equal those for `(H₁' * P₁, H₂' * P₂)`. -/
theorem card_validUPPairs_eq_of_generatedBy_eq {H₁ H₁' H₂ H₂' : Matrix r ι F}
    (hli₁ : LinearIndependent F H₁.row) (hli₁' : LinearIndependent F H₁'.row)
    (hli₂ : LinearIndependent F H₂.row) (hli₂' : LinearIndependent F H₂'.row)
    (hspan₁ : H₁.generatedBy = H₁'.generatedBy) (hspan₂ : H₂.generatedBy = H₂'.generatedBy)
    (σ₁ σ₂ : Equiv.Perm ι) :
    Nat.card (validUPPairs H₁ H₂) =
      Nat.card (validUPPairs (H₁' * σ₁.permMatrix F) (H₂' * σ₂.permMatrix F)) ∧
    Nat.card (validUMatrices H₁ H₂) =
      Nat.card (validUMatrices (H₁' * σ₁.permMatrix F) (H₂' * σ₂.permMatrix F)) := by
  have h1 : IsMatrixPermIso H₁ H₁' 1 :=
    (isMatrixPermIso_iff_generatedBy hli₁ hli₁' 1).mpr (fun v ↦ by simp [hspan₁])
  have h2 : IsMatrixPermIso H₂ H₂' 1 :=
    (isMatrixPermIso_iff_generatedBy hli₂ hli₂' 1).mpr (fun v ↦ by simp [hspan₂])
  obtain ⟨W₁, hW₁⟩ := h1
  obtain ⟨W₂, hW₂⟩ := h2
  simp only [Matrix.permMatrix_one, Matrix.mul_one] at hW₁ hW₂
  have eP := validUPPairs_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂
  have eU := validUMatrices_equiv_of_basis_and_perm H₁ H₂ W₁ W₂ σ₁ σ₂
  rw [hW₁, hW₂] at eP eU
  exact ⟨Nat.card_congr eP, Nat.card_congr eU⟩

/-- **Lemma `lem:count-u-and-pairs` (coset equivalence)** (`main.tex:755-764`): if `(U, τ₁)` is a
valid pair for `(H₁, H₂)`, then `(U, τ₂)` is a valid pair iff `τ₁⁻¹ * τ₂ ∈ colSymGroup H₁`
(equivalently `τ₂.permMatrix F = σ.permMatrix F * τ₁.permMatrix F` for some
`σ ∈ colSymGroup H₁`). -/
theorem mem_validUPPairs_same_U_iff_colSymGroup {H₁ H₂ : Matrix r ι F} {U : GL r F}
    {τ₁ : Equiv.Perm ι} (h₁ : (U, τ₁) ∈ validUPPairs H₁ H₂) (τ₂ : Equiv.Perm ι) :
    (U, τ₂) ∈ validUPPairs H₁ H₂ ↔ τ₁⁻¹ * τ₂ ∈ colSymGroup H₁ := by
  change (U : Matrix r r F) * H₂ = H₁ * τ₂.permMatrix F ↔ H₁ * (τ₁⁻¹ * τ₂).permMatrix F = H₁
  have h₁' : (U : Matrix r r F) * H₂ = H₁ * τ₁.permMatrix F := h₁
  rw [h₁', Matrix.permMatrix_mul]
  constructor
  · intro h
    calc H₁ * (τ₂.permMatrix F * (τ₁⁻¹).permMatrix F)
        = (H₁ * τ₂.permMatrix F) * (τ₁⁻¹).permMatrix F := by rw [Matrix.mul_assoc]
      _ = (H₁ * τ₁.permMatrix F) * (τ₁⁻¹).permMatrix F := by rw [← h]
      _ = H₁ * (τ₁.permMatrix F * (τ₁⁻¹).permMatrix F) := by rw [Matrix.mul_assoc]
      _ = H₁ * (τ₁⁻¹ * τ₁).permMatrix F := by rw [Matrix.permMatrix_mul]
      _ = H₁ := by simp [Matrix.permMatrix_one]
  · intro h
    calc H₁ * τ₁.permMatrix F
        = (H₁ * (τ₂.permMatrix F * (τ₁⁻¹).permMatrix F)) * τ₁.permMatrix F := by rw [h]
      _ = H₁ * τ₂.permMatrix F * ((τ₁⁻¹).permMatrix F * τ₁.permMatrix F) := by
            simp only [Matrix.mul_assoc]
      _ = H₁ * τ₂.permMatrix F * (τ₁ * τ₁⁻¹).permMatrix F := by rw [Matrix.permMatrix_mul]
      _ = H₁ * τ₂.permMatrix F := by simp [Matrix.permMatrix_one]

/-- **Lemma `lem:count-u-and-pairs`, part 1 (`m_p = m`)** (`main.tex:755-764`): when `H₂` has
linearly independent rows, each permutation `τ` determines at most one `U`, so
`Nat.card (validPermutations H₁ H₂) = Nat.card (validUPPairs H₁ H₂)`. -/
theorem card_validPermutations_eq_card_validUPPairs {H₁ H₂ : Matrix r ι F}
    (hH₂ : LinearIndependent F H₂.row) :
    Nat.card (validPermutations H₁ H₂) = Nat.card (validUPPairs H₁ H₂) := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p : validUPPairs H₁ H₂ ↦ (⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩ : validPermutations H₁ H₂)) ⟨?_, ?_⟩)
  · intro p₁ p₂ h
    have hτ : p₁.1.2 = p₂.1.2 := congrArg Subtype.val h
    have h1 : p₁.1.1.val * H₂ = H₁ * p₁.1.2.permMatrix F := p₁.2
    have h2 : p₂.1.1.val * H₂ = H₁ * p₂.1.2.permMatrix F := p₂.2
    have hmul : ((p₂.1.1⁻¹ : GL r F).val * p₁.1.1.val) * H₂ = H₂ := by
      rw [Matrix.mul_assoc, h1, hτ, ← h2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hI := mul_left_eq_self_of_linearIndependent_row hH₂ hmul
    have hU : p₁.1.1 = p₂.1.1 := by
      apply Units.ext
      calc p₁.1.1.val = (p₂.1.1.val * (p₂.1.1⁻¹).val) * p₁.1.1.val := by
              rw [Units.mul_inv, Matrix.one_mul]
        _ = p₂.1.1.val * ((p₂.1.1⁻¹).val * p₁.1.1.val) := by rw [Matrix.mul_assoc]
        _ = p₂.1.1.val := by rw [hI, Matrix.mul_one]
    exact Subtype.ext (Prod.ext hU hτ)
  · rintro ⟨τ, ⟨⟨U, τ'⟩, hmem, rfl⟩⟩
    exact ⟨⟨(U, τ'), hmem⟩, rfl⟩

/-- **Lemma `lem:count-u-and-pairs`, part 2 (`m = m_u * |Sym(H₁)|`)** (`main.tex:755-764`):
`Nat.card (validUPPairs H₁ H₂) = Nat.card (validUMatrices H₁ H₂) * Nat.card (colSymGroup H₁)`. -/
theorem card_validUPPairs_eq_card_validUMatrices_mul_colSymGroup (H₁ H₂ : Matrix r ι F) :
    Nat.card (validUPPairs H₁ H₂) =
      Nat.card (validUMatrices H₁ H₂) * Nat.card (colSymGroup H₁) := by
  classical
  have hex : ∀ u : validUMatrices H₁ H₂, ∃ τ : Equiv.Perm ι, (u.1, τ) ∈ validUPPairs H₁ H₂ := by
    rintro ⟨U, ⟨⟨U', τ⟩, hmem, rfl⟩⟩; exact ⟨τ, hmem⟩
  choose τ₀ hτ₀ using hex
  let e : validUPPairs H₁ H₂ ≃ validUMatrices H₁ H₂ × colSymGroup H₁ :=
    { toFun := fun p ↦
        let u : validUMatrices H₁ H₂ := ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
        (u, ⟨(τ₀ u)⁻¹ * p.1.2,
          (mem_validUPPairs_same_U_iff_colSymGroup (hτ₀ u) p.1.2).mp p.2⟩)
      invFun := fun q ↦
        ⟨(q.1.1, τ₀ q.1 * q.2.1),
          (mem_validUPPairs_same_U_iff_colSymGroup (hτ₀ q.1) (τ₀ q.1 * q.2.1)).mpr
            (by simp [q.2.2])⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · simp
      right_inv := fun q ↦ by
        apply Prod.ext
        · exact Subtype.ext rfl
        · exact Subtype.ext (by simp) }
  rw [Nat.card_congr e, Nat.card_prod]

end CountingPairs

/-! ### 4. Duplicate Columns & Identity Automorphisms (`lem:duplicate-columns`) -/

section DuplicateColumns

variable {F mX mZ r ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

omit [Fintype F] in
private lemma hammingNorm_single_sub_single {i j : ι} (hij : i ≠ j) :
    hammingNorm (Pi.single (M := fun _ ↦ F) i 1 - Pi.single j 1) = 2 := by
  let v : ι → F := Pi.single i 1 - Pi.single j 1
  change hammingNorm v = 2
  unfold hammingNorm
  have hfilt : (Finset.univ.filter fun k : ι ↦ v k ≠ 0) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki; simp [v, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [v, Ne.symm hij]
      · simp [v, hki, hkj]
  rw [hfilt, Finset.card_pair hij]

omit [DecidableEq F] in
private lemma unitary_logicalIdentity_of_fix_coset (Q : CSSCode F mX mZ ι)
    {U : UnitaryOp F ι}
    (hfix : ∀ x ∈ Q.zCode, U (cssCosetVector Q.xStabilizer x) = cssCosetVector Q.xStabilizer x) :
    IsUnitaryLogicalIdentity (cssCodespace Q) U := by
  classical
  obtain ⟨B⟩ := exists_cssLogicalBasis Q
  intro u hu
  let ψ : QuditSpace F (Fin Q.logicalDim) := B.encode.symm ⟨u, hu⟩
  have hu_eq : u = (B.encode ψ : QuditSpace F ι) := by simp [ψ]
  have hdecomp : ψ = ∑ v : Fin Q.logicalDim → F,
      ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
    ext v
    have h := map_sum (EuclideanSpace.projₗ v : QuditSpace F (Fin Q.logicalDim) →ₗ[ℂ] ℂ)
      (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
    change ψ.ofLp v = (EuclideanSpace.projₗ v) _
    rw [h]; simp [EuclideanSpace.projₗ]
  rw [hu_eq, hdecomp]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [B.encode_single v, hfix (B.xComb v) (B.xComb_mem v)]

/-- **Lemma `lem:duplicate-columns` (`xCode` parity-check side)** (`main.tex:770-787`):
if `H` is a parity-check matrix for `Q.xCode` and two distinct columns `i ≠ j` of `H` are
identical, then either `Q.minDistance ≤ 2` or `permUnitary F (Equiv.swap i j)` acts as the
identity on `cssCodespace Q`. -/
theorem swap_logicalIdentity_or_minDistance_le_two_of_eq_col_xCode
    (Q : CSSCode F mX mZ ι) {H : Matrix r ι F} (hH : Q.xCode.IsParityCheckMatrix H)
    {i j : ι} (hij : i ≠ j) (hcol : H.col i = H.col j) :
    Q.minDistance ≤ 2 ∨
      IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F (Equiv.swap i j)) := by
  let v : ι → F := Pi.single i 1 - Pi.single j 1
  have hv_xCode : v ∈ Q.xCode := by
    rw [← (LinearCode.isParityCheckMatrix_def Q.xCode H).mp hH, Matrix.mem_checkedBy_iff]
    ext a
    simp only [v, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_single_one]
    rw [congrFun hcol a, sub_self]
  by_cases hv_zStab : v ∈ Q.zStabilizer
  · right
    have hx_eq : ∀ x ∈ Q.zCode, x i = x j := by
      intro x hx
      have hdot : x ⬝ᵥ v = 0 :=
        (Submodule.mem_euclideanDual'.mp (Q.euclideanDual_zStabilizer.symm ▸ hx)) v hv_zStab
      rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one, sub_eq_zero]
        at hdot
      exact hdot
    refine unitary_logicalIdentity_of_fix_coset Q fun x hx ↦ ?_
    ext y
    rw [permUnitary_apply]
    by_cases hy : y - x ∈ Q.xStabilizer
    · have hy_z : y ∈ Q.zCode := by
        have := Q.zCode.add_mem (Q.xStabilizer_le_zCode hy) hx
        simpa using this
      have hswap_y : y ∘ Equiv.swap i j = y := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [hx_eq y hy_z]
        · by_cases hkj : k = j
          · subst hkj; simp [hx_eq y hy_z]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hswap_y]
    · have hy' : y ∘ Equiv.swap i j - x ∉ Q.xStabilizer := by
        intro hmem
        have hy'_z : y ∘ Equiv.swap i j ∈ Q.zCode := by
          have := Q.zCode.add_mem (Q.xStabilizer_le_zCode hmem) hx
          simpa using this
        have hyeq := hx_eq (y ∘ Equiv.swap i j) hy'_z
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hyeq
        have hswap_y : y ∘ Equiv.swap i j = y := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hyeq]
          · by_cases hkj : k = j
            · subst hkj; simp [hyeq]
            · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hswap_y] at hmem; exact hy hmem
      rw [cssCosetVector_apply_of_notMem hy', cssCosetVector_apply_of_notMem hy]
  · left
    have hle := Q.minDistance_le (Or.inr ⟨hv_xCode, hv_zStab⟩)
    rw [hammingNorm_single_sub_single hij] at hle
    exact hle

/-- **Lemma `lem:duplicate-columns` (`zCode` parity-check side)** (`main.tex:770-787`):
if `H` is a parity-check matrix for `Q.zCode` and two distinct columns `i ≠ j` of `H` are
identical, then either `Q.minDistance ≤ 2` or `permUnitary F (Equiv.swap i j)` acts as the
identity on `cssCodespace Q`. -/
theorem swap_logicalIdentity_or_minDistance_le_two_of_eq_col_zCode
    (Q : CSSCode F mX mZ ι) {H : Matrix r ι F} (hH : Q.zCode.IsParityCheckMatrix H)
    {i j : ι} (hij : i ≠ j) (hcol : H.col i = H.col j) :
    Q.minDistance ≤ 2 ∨
      IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F (Equiv.swap i j)) := by
  let v : ι → F := Pi.single i 1 - Pi.single j 1
  have hv_zCode : v ∈ Q.zCode := by
    rw [← (LinearCode.isParityCheckMatrix_def Q.zCode H).mp hH, Matrix.mem_checkedBy_iff]
    ext a
    simp only [v, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec_single_one]
    rw [congrFun hcol a, sub_self]
  by_cases hv_xStab : v ∈ Q.xStabilizer
  · right
    refine unitary_logicalIdentity_of_fix_coset Q fun x _ ↦ ?_
    ext y
    rw [permUnitary_apply]
    have hdiff : y ∘ Equiv.swap i j - y = (y j - y i) • v := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [v, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [v, Ne.symm hij]
        · simp [v, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    have hiff : y ∘ Equiv.swap i j - x ∈ Q.xStabilizer ↔ y - x ∈ Q.xStabilizer := by
      have hstep : y ∘ Equiv.swap i j - y ∈ Q.xStabilizer := by
        rw [hdiff]; exact Q.xStabilizer.smul_mem _ hv_xStab
      constructor
      · intro h
        have h1 := Q.xStabilizer.sub_mem h hstep
        have heq : (y ∘ Equiv.swap i j - x) - (y ∘ Equiv.swap i j - y) = y - x := by
          ext k; simp
        rwa [heq] at h1
      · intro h
        have h1 := Q.xStabilizer.add_mem h hstep
        have heq : (y - x) + (y ∘ Equiv.swap i j - y) = y ∘ Equiv.swap i j - x := by
          ext k; simp
        rwa [heq] at h1
    by_cases hy : y - x ∈ Q.xStabilizer
    · rw [cssCosetVector_apply_of_mem (hiff.mpr hy), cssCosetVector_apply_of_mem hy]
    · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hy), cssCosetVector_apply_of_notMem hy]
  · left
    have hle := Q.minDistance_le (Or.inl ⟨hv_zCode, hv_xStab⟩)
    rw [hammingNorm_single_sub_single hij] at hle
    exact hle

omit [DecidableEq F] in
private lemma permUnitary_logicalIdentity_of_swap_fiber
    (Q : CSSCode F mX mZ ι) {H : Matrix r ι F}
    (hswap : ∀ i j : ι, i ≠ j → H.col i = H.col j →
      IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F (Equiv.swap i j)))
    {τ : Equiv.Perm ι} (hτ : τ ∈ colSymGroup H) :
    IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F τ) := by
  have hcol : ∀ j : ι, H.col (τ j) = H.col j := (mem_colSymGroup_iff_col_eq H τ).mp hτ
  suffices ∀ n : ℕ, ∀ σ : Equiv.Perm ι, (∀ j, H.col (σ j) = H.col j) →
      (Finset.univ.filter fun j : ι ↦ σ j ≠ j).card ≤ n →
      IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F σ) by
    exact this (Fintype.card ι) τ hcol (Finset.card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro σ _ hcard
    have h1 : σ = 1 := by
      ext j
      by_contra hne
      have hmem : j ∈ Finset.univ.filter fun j : ι ↦ σ j ≠ j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hpos : 0 < (Finset.univ.filter fun j : ι ↦ σ j ≠ j).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    rw [h1, permUnitary_one]; intro u _; rfl
  | succ n ih =>
    intro σ hσ hcard
    by_cases hemp : (Finset.univ.filter fun j : ι ↦ σ j ≠ j).card = 0
    · exact ih σ hσ (by omega)
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hemp)
      have hjne : σ j ≠ j := (Finset.mem_filter.mp hj).2
      let k := σ j
      have hjk : j ≠ k := hjne.symm
      let s := Equiv.swap j k
      let σ' := s * σ
      have hσ'_col : ∀ x : ι, H.col (σ' x) = H.col x := by
        intro x
        change H.col (Equiv.swap j k (σ x)) = H.col x
        by_cases hx1 : σ x = j
        · rw [hx1, Equiv.swap_apply_left]; exact (hσ j).trans (hx1 ▸ hσ x)
        · by_cases hx2 : σ x = k
          · rw [hx2, Equiv.swap_apply_right]
            have hkx : H.col k = H.col x := by rw [← hx2]; exact hσ x
            exact (hσ j).symm.trans hkx
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact hσ x
      have hsub : (Finset.univ.filter fun x : ι ↦ σ' x ≠ x) ⊂
          (Finset.univ.filter fun x : ι ↦ σ x ≠ x) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · have hxne : σ' x ≠ x := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hfix ↦ hxne ?_⟩
          have hxj : x ≠ j := fun h ↦ hjne (h ▸ hfix)
          have hxk : x ≠ k := fun h ↦ by
            have : σ k = k := h ▸ hfix
            exact hjk (σ.injective (show σ j = σ k from this.symm))
          change Equiv.swap j k (σ x) = x
          rw [hfix, Equiv.swap_apply_of_ne_of_ne hxj hxk]
        · have hj' : j ∈ Finset.univ.filter fun x : ι ↦ σ' x ≠ x := heq ▸ hj
          have hfix : σ' j = j := by
            change Equiv.swap j k (σ j) = j
            exact Equiv.swap_apply_right j k
          exact (Finset.mem_filter.mp hj').2 hfix
      have hcard' : (Finset.univ.filter fun x : ι ↦ σ' x ≠ x).card ≤ n := by
        have hlt := Finset.card_lt_card hsub; omega
      have hid_σ' := ih σ' hσ'_col hcard'
      have hid_s := hswap j k hjk (hσ j).symm
      have hdecomp : σ = s * σ' := by simp [σ', s]
      rw [hdecomp, permUnitary_mul]
      intro u hu
      rw [compUnitary_apply, hid_σ' u hu, hid_s u hu]

/-- **Corollary `cor:identity-automorphisms` (`xCode` parity-check side)** (`main.tex:789-796`):
on any CSS code `Q` of distance at least `3`, every permutation `τ ∈ colSymGroup H` for a
parity-check matrix `H` of `Q.xCode` acts as a logical identity on `cssCodespace Q`. -/
theorem permUnitary_logicalIdentity_of_mem_colSymGroup_xCode
    (Q : CSSCode F mX mZ ι) (hd : 3 ≤ Q.minDistance) {H : Matrix r ι F}
    (hH : Q.xCode.IsParityCheckMatrix H) {τ : Equiv.Perm ι} (hτ : τ ∈ colSymGroup H) :
    IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F τ) := by
  refine permUnitary_logicalIdentity_of_swap_fiber Q (fun i j hij hcol ↦ ?_) hτ
  rcases swap_logicalIdentity_or_minDistance_le_two_of_eq_col_xCode Q hH hij hcol with hle | hid
  · omega
  · exact hid

/-- **Corollary `cor:identity-automorphisms` (`zCode` parity-check side)** (`main.tex:789-796`):
on any CSS code `Q` of distance at least `3`, every permutation `τ ∈ colSymGroup H` for a
parity-check matrix `H` of `Q.zCode` acts as a logical identity on `cssCodespace Q`. -/
theorem permUnitary_logicalIdentity_of_mem_colSymGroup_zCode
    (Q : CSSCode F mX mZ ι) (hd : 3 ≤ Q.minDistance) {H : Matrix r ι F}
    (hH : Q.zCode.IsParityCheckMatrix H) {τ : Equiv.Perm ι} (hτ : τ ∈ colSymGroup H) :
    IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F τ) := by
  refine permUnitary_logicalIdentity_of_swap_fiber Q (fun i j hij hcol ↦ ?_) hτ
  rcases swap_logicalIdentity_or_minDistance_le_two_of_eq_col_zCode Q hH hij hcol with hle | hid
  · omega
  · exact hid

end DuplicateColumns

/-! ### 5. Proposition `upp nbr permutation` and Remark (`main.tex:801-838`) -/

section UppNbrPermutation

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

private lemma gl_fin1_zmod2_eq_one (U : GL (Fin 1) (ZMod 2)) : U = 1 := by
  apply Units.ext; ext a b; fin_cases a; fin_cases b
  have hmul := congrFun (congrFun U.mul_inv 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.one_apply_eq] at hmul
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases (U.val 0 0) with h0 | h1
  · rw [h0, zero_mul] at hmul; exact absurd hmul (by decide)
  · exact h1

/-- **Counterexample to the literal pair bound `m ≤ n! / (n - r)!` in Proposition
`upp nbr permutation`** (`main.tex:801-834`): for `H = !![1, 1, 1]` over `ZMod 2` (`n = 3`,
`r = 1`), `H` has linearly independent rows, `m = Nat.card (validUPPairs H H) = 6 > 3 = 3! / 2!`,
while `m_u = Nat.card (validUMatrices H H) = 1 ≤ 3`. -/
theorem counterexample_upp_nbr_permutation_pairs :
    let H : Matrix (Fin 1) (Fin 3) (ZMod 2) := !![1, 1, 1]
    LinearIndependent (ZMod 2) H.row ∧
    Nat.card (validUPPairs H H) = 6 ∧
    Nat.card (validUPPairs H H) > Nat.factorial 3 / Nat.factorial (3 - 1) ∧
    Nat.card (validUMatrices H H) = 1 := by
  intro H
  have hli : LinearIndependent (ZMod 2) H.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i
    have h0 := congrFun hc 0
    simpa [H, Finset.sum_apply] using h0
  have hH_const : ∀ j : Fin 3, H 0 j = 1 := by intro j; fin_cases j <;> rfl
  have hvalid : ∀ p : GL (Fin 1) (ZMod 2) × Equiv.Perm (Fin 3), p ∈ validUPPairs H H := by
    rintro ⟨U, τ⟩
    change U.val * H = H * τ.permMatrix (ZMod 2)
    rw [gl_fin1_zmod2_eq_one U, Units.val_one, Matrix.one_mul]
    ext a b; rw [mul_permMatrix_apply]
    fin_cases a; change H 0 b = H 0 (τ⁻¹ b); rw [hH_const b, hH_const (τ⁻¹ b)]
  have hcardP : Nat.card (validUPPairs H H) = 6 := by
    have huniv : validUPPairs H H = Set.univ := Set.eq_univ_of_forall hvalid
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_prod]
    have hGL : Nat.card (GL (Fin 1) (ZMod 2)) = 1 := by
      have : Subsingleton (GL (Fin 1) (ZMod 2)) :=
        ⟨fun a b ↦ (gl_fin1_zmod2_eq_one a).trans (gl_fin1_zmod2_eq_one b).symm⟩
      exact Nat.card_unique
    rw [hGL, one_mul, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardU : Nat.card (validUMatrices H H) = 1 := by
    have h1 : validUMatrices H H = {1} := by
      ext U; constructor
      · rintro ⟨_, _, rfl⟩; exact gl_fin1_zmod2_eq_one _
      · rintro rfl; exact ⟨(1, 1), hvalid (1, 1), rfl⟩
    rw [h1, Nat.card_coe_set_eq, Set.ncard_singleton]
  exact ⟨hli, hcardP, by rw [hcardP]; decide, hcardU⟩

/-- **Proposition `upp nbr permutation` (repaired upper bound)** (`main.tex:801-834`):
for any `r`-row matrices `H₁, H₂ : Matrix (Fin r) ι F` where `H₂` has linearly independent rows,
`Nat.card (validUMatrices H₁ H₂) ≤ n! / (n - r)!`. -/
theorem card_validUMatrices_le_factorial_div {r : ℕ} {H₁ H₂ : Matrix (Fin r) ι F}
    (hH₂ : LinearIndependent F H₂.row) :
    Nat.card (validUMatrices H₁ H₂) ≤
      (Fintype.card ι).factorial / (Fintype.card ι - r).factorial := by
  classical
  have hfin : Module.finrank F H₂.generatedBy = r := by
    have hspan : H₂.generatedBy = Submodule.span F (Set.range H₂.row) := by
      ext v
      rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_range_iff_exists_fun]
      constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨a, by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply]⟩
    rw [hspan, finrank_span_eq_card hH₂, Fintype.card_fin]
  have hr_le : r ≤ Fintype.card ι := by
    rw [← hfin]
    calc Module.finrank F H₂.generatedBy
        ≤ Module.finrank F (ι → F) := Submodule.finrank_le _
      _ = Fintype.card ι := Module.finrank_pi F
  obtain ⟨M₀, hM₀_gen, p₀, hp₀⟩ := exists_pivotedRREF_generator H₂.generatedBy
  let e : Fin r ≃ Fin (Module.finrank F H₂.generatedBy) := finCongr hfin.symm
  let M : Matrix (Fin r) ι F := M₀.submatrix e id
  let p : Fin r ↪ ι := e.toEmbedding.trans p₀
  have hp : ∀ i j : Fin r, M i (p j) = if i = j then 1 else 0 := by
    intro i j
    change M₀ (e i) (p₀ (e j)) = if i = j then 1 else 0
    rw [hp₀ (e i) (e j)]
    simp [e.injective.eq_iff]
  have hM_gen : M.generatedBy = H₂.generatedBy := by
    have hM₀_eq : M₀.generatedBy = H₂.generatedBy :=
      (LinearCode.isGeneratorMatrix_def _ _).mp hM₀_gen
    rw [← hM₀_eq]
    ext v; simp only [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, ?_⟩
      ext j; simp only [Matrix.vecMul, dotProduct, Function.comp_apply, M, Matrix.submatrix_apply,
        id_eq]
      rw [← Equiv.sum_comp e]; simp
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, ?_⟩
      ext j; simp only [Matrix.vecMul, dotProduct, Function.comp_apply, M, Matrix.submatrix_apply,
        id_eq]
      exact Equiv.sum_comp e (fun k ↦ a k * M₀ k j)
  have hM_li : LinearIndependent F M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hpi := congrFun hc (p i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hpi
    rw [Finset.sum_eq_single i] at hpi
    · simpa [hp i i] using hpi
    · intro k _ hki; simp [hp k i, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hiso : IsMatrixPermIso H₂ M 1 :=
    (isMatrixPermIso_iff_generatedBy hH₂ hM_li 1).mpr (fun v ↦ by simp [hM_gen])
  obtain ⟨W₂, hW₂⟩ := hiso
  simp only [Matrix.permMatrix_one, Matrix.mul_one] at hW₂
  have hcard_eq : Nat.card (validUMatrices H₁ H₂) = Nat.card (validUMatrices H₁ M) := by
    have eU := validUMatrices_equiv_of_basis_and_perm H₁ H₂ 1 W₂ 1 1
    simp only [Units.val_one, Matrix.one_mul, Matrix.permMatrix_one, Matrix.mul_one, hW₂] at eU
    exact Nat.card_congr eU
  rw [hcard_eq]
  have hex : ∀ u : validUMatrices H₁ M, ∃ τ : Equiv.Perm ι, (u.1, τ) ∈ validUPPairs H₁ M := by
    rintro ⟨U, ⟨⟨_, τ⟩, hmem, rfl⟩⟩; exact ⟨τ, hmem⟩
  choose τof hτof using hex
  let embOf : validUMatrices H₁ M → (Fin r ↪ ι) :=
    fun u ↦ p.trans (τof u)⁻¹.toEmbedding
  have hemb_inj : Function.Injective embOf := by
    intro u₁ u₂ heq
    apply Subtype.ext; apply Units.ext
    ext i j
    have h1 : (u₁.1.val * M) i (p j) = u₁.1.val i j := by
      simp only [Matrix.mul_apply, hp]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : (u₂.1.val * M) i (p j) = u₂.1.val i j := by
      simp only [Matrix.mul_apply, hp]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hp₁ : u₁.1.val * M = H₁ * (τof u₁).permMatrix F := hτof u₁
    have hp₂ : u₂.1.val * M = H₁ * (τof u₂).permMatrix F := hτof u₂
    rw [← h1, ← h2, hp₁, hp₂, mul_permMatrix_apply, mul_permMatrix_apply]
    have hpt : (τof u₁)⁻¹ (p j) = (τof u₂)⁻¹ (p j) := congrArg (fun f : Fin r ↪ ι ↦ f j) heq
    rw [hpt]
  have hle := Nat.card_le_card_of_injective embOf hemb_inj
  have hcard_emb : Nat.card (Fin r ↪ ι) =
      (Fintype.card ι).factorial / (Fintype.card ι - r).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.descFactorial_eq_div hr_le]
  exact hle.trans_eq hcard_emb

/-- **Proposition `upp nbr permutation` (lower bound on pairs and `U`s)** (`main.tex:817-833`):
for block matrices `H̄₁ = [I_r | H₁']` and `H̄₂ = [I_r | H₂']`, every pair of permutations
`(σ₁, σ₂) ∈ S_r × S_s` satisfying `σ₁.permMatrix F * H₂' = H₁' * σ₂.permMatrix F` extends
injectively into `validUPPairs H̄₁ H̄₂`, giving `p ≤ m` and `p_u ≤ m_u`. -/
theorem card_rightBlockPermPairs_le_validUPPairs [Finite F] {r s : Type*}
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] (H₁' H₂' : Matrix r s F) :
    let H₁ : Matrix r (r ⊕ s) F := Matrix.fromCols 1 H₁'
    let H₂ : Matrix r (r ⊕ s) F := Matrix.fromCols 1 H₂'
    let Pset : Set (Equiv.Perm r × Equiv.Perm s) :=
      {p | p.1.permMatrix F * H₂' = H₁' * p.2.permMatrix F}
    Nat.card Pset ≤ Nat.card (validUPPairs H₁ H₂) ∧
    Nat.card (Prod.fst '' Pset) ≤ Nat.card (validUMatrices H₁ H₂) := by
  classical
  have := Fintype.ofFinite F
  intro H₁ H₂ Pset
  have hunit : ∀ σ : Equiv.Perm r, IsUnit (σ.permMatrix F) := fun σ ↦
    ⟨⟨σ.permMatrix F, (σ⁻¹).permMatrix F,
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩, rfl⟩
  let toGL : Equiv.Perm r → GL r F := fun σ ↦ (hunit σ).unit
  have htoGL_val : ∀ σ : Equiv.Perm r, (toGL σ : Matrix r r F) = σ.permMatrix F := fun σ ↦
    (hunit σ).unit_spec
  have htoGL_inj : Function.Injective toGL := by
    intro σ₁ σ₂ h
    have hmat : σ₁.permMatrix F = σ₂.permMatrix F := by
      rw [← htoGL_val σ₁, ← htoGL_val σ₂, h]
    ext i
    have h1 := congrFun (congrFun hmat i) (σ₁ i)
    rw [permMatrix_apply_eq, permMatrix_apply_eq] at h1
    by_contra hne
    have hne' : σ₂ i ≠ σ₁ i := Ne.symm hne
    simp [hne'] at h1
  have hmem : ∀ p : Pset,
      (toGL p.1.1, Equiv.Perm.sumCongr p.1.1 p.1.2) ∈ validUPPairs H₁ H₂ := by
    rintro ⟨⟨σ₁, σ₂⟩, hp⟩
    change (toGL σ₁ : Matrix r r F) * H₂ = H₁ * (Equiv.Perm.sumCongr σ₁ σ₂).permMatrix F
    rw [htoGL_val]
    ext i j
    rw [mul_permMatrix_apply]
    cases j with
    | inl a =>
      have hL : (σ₁.permMatrix F * H₂) i (Sum.inl a) = (σ₁.permMatrix F) i a := by
        simp only [Matrix.mul_apply, H₂, Matrix.fromCols]
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hR : H₁ i ((Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inl a)) =
          (1 : Matrix r r F) i (σ₁.symm a) := by
        change H₁ i (Sum.inl (σ₁.symm a)) = _
        simp [H₁, Matrix.fromCols]
      rw [hL, hR, Matrix.one_apply, permMatrix_apply_eq]
      have hiff : σ₁ i = a ↔ i = σ₁.symm a :=
        ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
      by_cases h : i = σ₁.symm a
      · simp [h]
      · simp [h, mt hiff.mp h]
    | inr b =>
      have hL : (σ₁.permMatrix F * H₂) i (Sum.inr b) = (σ₁.permMatrix F * H₂') i b := by
        simp [Matrix.mul_apply, H₂, Matrix.fromCols]
      have hR : H₁ i ((Equiv.Perm.sumCongr σ₁ σ₂)⁻¹ (Sum.inr b)) = H₁' i (σ₂⁻¹ b) := by
        change H₁ i (Sum.inr (σ₂⁻¹ b)) = _
        simp [H₁, Matrix.fromCols]
      have hp' : (σ₁.permMatrix F * H₂') i b = (H₁' * σ₂.permMatrix F) i b :=
        congrFun (congrFun hp i) b
      rw [hL, hR, hp', mul_permMatrix_apply]
  have hf_inj : Function.Injective
      (fun p : Pset ↦ (⟨(toGL p.1.1, Equiv.Perm.sumCongr p.1.1 p.1.2), hmem p⟩ :
        validUPPairs H₁ H₂)) := by
    rintro ⟨⟨σ₁, σ₂⟩, _⟩ ⟨⟨τ₁, τ₂⟩, _⟩ h
    have h1 : toGL σ₁ = toGL τ₁ := congrArg (fun x ↦ x.1.1) h
    have h2 : Equiv.Perm.sumCongr σ₁ σ₂ = Equiv.Perm.sumCongr τ₁ τ₂ := congrArg (fun x ↦ x.1.2) h
    have hσ1 : σ₁ = τ₁ := htoGL_inj h1
    have hσ2 : σ₂ = τ₂ := by
      ext b
      have hb := congrArg (fun e : Equiv.Perm (r ⊕ s) ↦ e (Sum.inr b)) h2
      simpa using hb
    exact Subtype.ext (Prod.ext hσ1 hσ2)
  have hmemU : ∀ u : (Prod.fst '' Pset), toGL u.1 ∈ validUMatrices H₁ H₂ := by
    rintro ⟨_, ⟨⟨σ₁, σ₂⟩, hp, rfl⟩⟩
    exact ⟨(toGL σ₁, Equiv.Perm.sumCongr σ₁ σ₂), hmem ⟨(σ₁, σ₂), hp⟩, rfl⟩
  have hfU_inj : Function.Injective
      (fun u : (Prod.fst '' Pset) ↦ (⟨toGL u.1, hmemU u⟩ : validUMatrices H₁ H₂)) := by
    intro u₁ u₂ h
    exact Subtype.ext (htoGL_inj (congrArg Subtype.val h))
  exact ⟨Nat.card_le_card_of_injective _ hf_inj, Nat.card_le_card_of_injective _ hfU_inj⟩

/-- **Section 5.1 Remark** (`main.tex:836-838`): if `(U, τ)` is a valid pair for `(H₁, H₂)` and
`H₁` is in pivoted RREF with pivot embedding `p : Fin r ↪ ι`, then every column of `U⁻¹` appears
as a column of `H₂`. -/
theorem inv_col_mem_of_mem_validUPPairs_pivoted {r : ℕ} {H₁ H₂ : Matrix (Fin r) ι F}
    {p : Fin r ↪ ι} (hp : ∀ i j : Fin r, H₁ i (p j) = if i = j then 1 else 0)
    {U : GL (Fin r) F} {τ : Equiv.Perm ι} (hmem : (U, τ) ∈ validUPPairs H₁ H₂) (j : Fin r) :
    ((U⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F).col j = H₂.col (τ (p j)) := by
  have h1 : (U : Matrix (Fin r) (Fin r) F) * H₂ = H₁ * τ.permMatrix F := hmem
  have h2 : (U⁻¹ : GL (Fin r) F).val * H₁ = H₂ * (τ⁻¹).permMatrix F := by
    calc (U⁻¹).val * H₁
        = (U⁻¹).val * (H₁ * τ.permMatrix F) * (τ⁻¹).permMatrix F := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.permMatrix_mul, inv_mul_cancel,
              Matrix.permMatrix_one, Matrix.mul_one]
      _ = (U⁻¹).val * (U.val * H₂) * (τ⁻¹).permMatrix F := by rw [← h1]
      _ = ((U⁻¹).val * U.val) * H₂ * (τ⁻¹).permMatrix F := by simp only [Matrix.mul_assoc]
      _ = H₂ * (τ⁻¹).permMatrix F := by rw [Units.inv_mul, Matrix.one_mul]
  ext i
  have hij := congrFun (congrFun h2 i) (p j)
  rw [mul_permMatrix_apply, inv_inv] at hij
  have hL : ((U⁻¹).val * H₁) i (p j) = (U⁻¹).val i j := by
    simp only [Matrix.mul_apply, hp]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hL] at hij
  exact hij

end UppNbrPermutation

/-! ### 6. Theorem `thm:logical-permutation-count` (`main.tex:842-858`) -/

section LogicalPermutationCount

variable {F mX mZ ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

/-- The set of distinct logical operators on `cssCodespace Q` implementable by physical qudit
permutations `permUnitary F τ`. -/
@[expose] def permLogicalActions (Q : CSSCode F mX mZ ι) :
    Set (cssCodespace Q →ₗᵢ[ℂ] cssCodespace Q) :=
  {L | ∃ τ : Equiv.Perm ι, IsCSSPermAut Q τ ∧
    ∀ u : cssCodespace Q, (L u : QuditSpace F ι) = permUnitary F τ u.1}

omit [DecidableEq F] in
private lemma card_permLogicalActions_le_of_side (Q : CSSCode F mX mZ ι)
    (S C : LinearCode F ι) (hSC : S.euclideanDual = C)
    (hpreserve : ∀ τ : Equiv.Perm ι, IsCSSPermAut Q τ → IsLinearCodePermIso S S τ)
    (hid_col : ∀ {H : Matrix (Fin (Module.finrank F S)) ι F},
      C.IsParityCheckMatrix H → ∀ {τ : Equiv.Perm ι}, τ ∈ colSymGroup H →
        IsUnitaryLogicalIdentity (cssCodespace Q) (permUnitary F τ)) :
    Nat.card (permLogicalActions Q) ≤
      (Fintype.card ι).factorial / (Module.finrank F C).factorial := by
  classical
  obtain ⟨H, hH_gen, p, hp⟩ := exists_pivotedRREF_generator S
  let r := Module.finrank F S
  have hH_eq : H.generatedBy = S := (LinearCode.isGeneratorMatrix_def _ _).mp hH_gen
  have hH_pc : C.IsParityCheckMatrix H := by
    rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_eq_euclideanDual_generatedBy, hH_eq,
      hSC]
  have hH_li : LinearIndependent F H.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hpi := congrFun hc (p i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at hpi
    rw [Finset.sum_eq_single i] at hpi
    · simpa [hp i i] using hpi
    · intro k _ hki; simp [hp k i, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hex_U : ∀ L : permLogicalActions Q, ∃ (U : GL (Fin r) F) (τ : Equiv.Perm ι),
      (U, τ) ∈ validUPPairs H H ∧
      ∀ u : cssCodespace Q, (L.1 u : QuditSpace F ι) = permUnitary F τ u.1 := by
    rintro ⟨L, τ, hτ, hL⟩
    have hiso : IsLinearCodePermIso H.generatedBy H.generatedBy τ := by
      rw [hH_eq]; exact hpreserve τ hτ
    obtain ⟨U, hU⟩ := (isMatrixPermIso_iff_generatedBy hH_li hH_li τ).mpr hiso
    exact ⟨U, τ, hU, hL⟩
  choose Uof τof hpair hact using hex_U
  let f : permLogicalActions Q → validUMatrices H H :=
    fun L ↦ ⟨Uof L, ⟨(Uof L, τof L), hpair L, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro L₁ L₂ heq
    have hUeq : Uof L₁ = Uof L₂ := congrArg Subtype.val heq
    have hpair₂ : (Uof L₁, τof L₂) ∈ validUPPairs H H := hUeq ▸ hpair L₂
    have hcoset : (τof L₁)⁻¹ * τof L₂ ∈ colSymGroup H :=
      (mem_validUPPairs_same_U_iff_colSymGroup (hpair L₁) (τof L₂)).mp hpair₂
    have hid := hid_col hH_pc hcoset
    apply Subtype.ext; apply LinearIsometry.ext; intro u
    apply Subtype.ext
    rw [hact L₁ u, hact L₂ u]
    have hcomp : τof L₂ = τof L₁ * ((τof L₁)⁻¹ * τof L₂) := by simp
    rw [hcomp, permUnitary_mul, compUnitary_apply, hid u.1 u.2]
  have hle1 := Nat.card_le_card_of_injective f hf_inj
  have hle2 := card_validUMatrices_le_factorial_div (H₁ := H) hH_li
  have hdim : Fintype.card ι - r = Module.finrank F C := by
    have hdu := Submodule.finrank_add_finrank_euclideanDual S
    rw [hSC] at hdu
    change Fintype.card ι - Module.finrank F S = Module.finrank F C
    omega
  rw [hdim] at hle2
  exact le_trans hle1 hle2

/-- **Theorem `thm:logical-permutation-count`** (`main.tex:842-858`): on any qudit CSS code `Q`
with distance `d ≥ 3`, the number of distinct logical operations implementable by physical qudit
permutations is at most `n! / k_max!`, where `k_max = max (dim Q.xCode) (dim Q.zCode)`. -/
theorem card_permLogicalActions_le (Q : CSSCode F mX mZ ι) (hd : 3 ≤ Q.minDistance) :
    Nat.card (permLogicalActions Q) ≤
      (Fintype.card ι).factorial /
        (max (Module.finrank F Q.xCode) (Module.finrank F Q.zCode)).factorial := by
  have hbound_x := card_permLogicalActions_le_of_side Q Q.xStabilizer Q.xCode
    Q.euclideanDual_xStabilizer
    (fun τ hτ ↦ ((isCSSPermIso_iff_stabilizers Q Q τ).mp hτ).1)
    (fun {_} hH {_} hτ ↦ permUnitary_logicalIdentity_of_mem_colSymGroup_xCode Q hd hH hτ)
  have hbound_z := card_permLogicalActions_le_of_side Q Q.zStabilizer Q.zCode
    Q.euclideanDual_zStabilizer
    (fun τ hτ ↦ ((isCSSPermIso_iff_stabilizers Q Q τ).mp hτ).2)
    (fun {_} hH {_} hτ ↦ permUnitary_logicalIdentity_of_mem_colSymGroup_zCode Q hd hH hτ)
  rcases le_total (Module.finrank F Q.xCode) (Module.finrank F Q.zCode) with hxz | hzx
  · rw [max_eq_right hxz]; exact hbound_z
  · rw [max_eq_left hzx]; exact hbound_x

/-- Basis-level consequence of `thm:logical-permutation-count`: on any CSS code `Q` with `d ≥ 3`
and any logical basis `B`, any finite family `S` of logical unitaries that are pairwise distinct up
to global phase and each implementable up to phase by a physical permutation satisfies
`S.card ≤ n! / k_max!`. -/
theorem card_basis_nonCollinear_perm_le {Q : CSSCode F mX mZ ι} (hd : 3 ≤ Q.minDistance)
    (B : CSSLogicalBasis Q) (S : Finset (UnitaryOp F (Fin Q.logicalDim)))
    (hnoncol : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V)
    (himpl : ∀ U ∈ S, ∃ τ : Equiv.Perm ι, HasLogicalActionUpToPhase B (permUnitary F τ) U) :
    S.card ≤
      (Fintype.card ι).factorial /
        (max (Module.finrank F Q.xCode) (Module.finrank F Q.zCode)).factorial := by
  classical
  have hex_L : ∀ U : {U // U ∈ S}, ∃ L : permLogicalActions Q,
      ∃ (c : ℂ) (hc : ‖c‖ = 1), ∀ ψ : QuditSpace F (Fin Q.logicalDim),
        (L.1 (B.encode ψ) : QuditSpace F ι) = c • (B.encode (U.1 ψ) : QuditSpace F ι) := by
    rintro ⟨U, hU⟩
    obtain ⟨τ, hlog, c, hc, hact⟩ := himpl U hU
    have haut : IsCSSPermAut Q τ := (isLogicalOp_permUnitary_iff Q τ).mp hlog
    let Llin : cssCodespace Q →ₗ[ℂ] cssCodespace Q :=
      { toFun := fun u ↦ ⟨permUnitary F τ u.1, hlog u.1 u.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have hL_inj : Function.Injective Llin := fun u v h ↦
      Subtype.ext ((permUnitary F τ).injective (congrArg Subtype.val h))
    have hL_surj : Function.Surjective Llin := LinearMap.injective_iff_surjective.mp hL_inj
    let Leq : cssCodespace Q ≃ₗᵢ[ℂ] cssCodespace Q :=
      { toLinearEquiv := LinearEquiv.ofBijective Llin ⟨hL_inj, hL_surj⟩
        norm_map' := fun u ↦ (permUnitary F τ).norm_map u.1 }
    exact ⟨⟨Leq.toLinearIsometry, τ, haut, fun _ ↦ rfl⟩, c, hc, hact⟩
  choose Lof cof hcof hact using hex_L
  have hL_inj : Function.Injective Lof := by
    intro U₁ U₂ heq
    by_contra hne
    have hne_val : U₁.1 ≠ U₂.1 := fun h ↦ hne (Subtype.ext h)
    have hc10 : cof U₁ ≠ 0 := by intro hz; have h := hcof U₁; rw [hz, norm_zero] at h; norm_num at h
    let μ : ℂ := (cof U₁)⁻¹ * cof U₂
    have hμ : ‖μ‖ = 1 := by
      rw [norm_mul, norm_inv, hcof U₁, hcof U₂, inv_one, mul_one]
    apply hnoncol U₁.1 U₁.2 U₂.1 U₂.2 hne_val μ hμ
    apply LinearIsometryEquiv.ext; intro ψ
    rw [smulUnitary_apply]
    have h1 := hact U₁ ψ
    have h2 := hact U₂ ψ
    rw [heq] at h1
    have h3 : cof U₁ • (B.encode (U₁.1 ψ) : QuditSpace F ι) =
        cof U₂ • (B.encode (U₂.1 ψ) : QuditSpace F ι) := h1.symm.trans h2
    have h4 := congrArg ((cof U₁)⁻¹ • ·) h3
    simp only [smul_smul, inv_mul_cancel₀ hc10, one_smul] at h4
    have h5 : B.encode (U₁.1 ψ) = B.encode (μ • U₂.1 ψ) := by
      apply Subtype.ext; simpa [μ] using h4
    exact B.encode.injective h5
  have hfin_act : Finite (permLogicalActions Q) := by
    have hg_ex : ∀ L : permLogicalActions Q, ∃ τ : Equiv.Perm ι,
        IsCSSPermAut Q τ ∧ ∀ u : cssCodespace Q, (L.1 u : QuditSpace F ι) = permUnitary F τ u :=
      fun L ↦ L.2
    let g : permLogicalActions Q → Equiv.Perm ι := fun L ↦ (hg_ex L).choose
    have hg_inj : Function.Injective g := by
      intro L₁ L₂ h
      apply Subtype.ext; apply LinearIsometry.ext; intro u; apply Subtype.ext
      rw [(hg_ex L₁).choose_spec.2 u, (hg_ex L₂).choose_spec.2 u]
      exact congrArg (fun τ ↦ permUnitary F τ u) h
    exact Finite.of_injective g hg_inj
  have hle1 : Nat.card {U // U ∈ S} ≤ Nat.card (permLogicalActions Q) :=
    Nat.card_le_card_of_injective Lof hL_inj
  have hScard : Nat.card {U // U ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hScard] at hle1
  exact le_trans hle1 (card_permLogicalActions_le Q hd)

end LogicalPermutationCount

end Papers.arxiv_2502_13889
