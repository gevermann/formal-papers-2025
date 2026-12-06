module

/- Source paper attribution (adapted work):
Title: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
Authors: Altaf Alshuhail
Source: arXiv:2508.16344 (v1), https://arxiv.org/abs/2508.16344
Copyright: Copyright (c) 2025 Altaf Alshuhail
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.LinearAlgebra.BilinearForm.IsotropicCount
public import Mathlib.FieldTheory.Finiteness
public import Papers.arxiv_2508_16344.SymplecticCodes
public import TauCeti.InformationTheory.Coding.Equivalence

/-!
# Finite-Field Symplectic Duality Bounds, Permutations, and Isotropic Enumeration

This module develops finite-field symplectic dimension and cardinality identities, coordinate
permutations and permutation-automorphism groups (`permLinearCode`, `permAut`), self-orthogonality
of singleton-generated codes, and the exact enumeration of `k`-dimensional symplectic
self-orthogonal subspaces of `Fin (2 * m) → ZMod p`.

## Main declarations

- **Field and finite-field symplectic duality bounds**:
  `Papers.arxiv_2508_16344.symplecticDual_symplecticDual`,
  `Papers.arxiv_2508_16344.finrank_add_finrank_symplecticDual`,
  `Papers.arxiv_2508_16344.natCard_mul_natCard_symplecticDual`,
  `Papers.arxiv_2508_16344.IsSymplecticSelfOrthogonal.natCard_le_zmodTwo`,
  `Papers.arxiv_2508_16344.IsSymplecticSelfOrthogonal.natCard_le_zmodThree`,
  `Papers.arxiv_2508_16344.IsSymplecticSelfDual.natCard_eq_zmodTwo`, and
  `Papers.arxiv_2508_16344.IsSymplecticSelfDual.natCard_eq_zmodThree`.
- **Coordinate permutations and automorphism groups**:
  `Papers.arxiv_2508_16344.permLinearCode`,
  `Papers.arxiv_2508_16344.permLinearCode_injective`,
  `Papers.arxiv_2508_16344.isPermutationEquivalent_iff_exists_permLinearCode`,
  `Papers.arxiv_2508_16344.permAut`, and
  `Papers.arxiv_2508_16344.permAutEquivPermutationAut`.
- **Vector self-orthogonality and isotropic subspace enumeration**:
  `Papers.arxiv_2508_16344.symplecticBilin_self_eq_zero`,
  `Papers.arxiv_2508_16344.isSymplecticSelfOrthogonal_span_singleton`,
  `Papers.arxiv_2508_16344.natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount`,
  `Papers.arxiv_2508_16344.isotropicSubspaceCount_mul_prod_sub_one`,
  `Papers.arxiv_2508_16344.prod_sub_one_dvd_prod_symplectic`,
  `Papers.arxiv_2508_16344.natCard_symplecticSelfOrthogonal_finrank_eq`,
  `Papers.arxiv_2508_16344.natCard_symplecticSelfOrthogonal_finrank_eq_rat`, and
  `Papers.arxiv_2508_16344.prod_symplectic_reflect`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`), Section 2
  (lines 118–165): finite-field symplectic duality and permutation equivalence.
- Section 5 (lines 933–1051): coordinate-permutation automorphism group (`permAut`,
  `permAutEquivPermutationAut`), self-orthogonality of singletons under the symplectic form
  (`symplecticBilin_self_eq_zero`, `isSymplecticSelfOrthogonal_span_singleton`), and exact
  enumeration of `k`-dimensional symplectic self-orthogonal subspaces of `(ZMod p) ^ (2 * m)`
  (`natCard_symplecticSelfOrthogonal_finrank_eq`,
  `natCard_symplecticSelfOrthogonal_finrank_eq_rat`, `prod_symplectic_reflect`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16344

open LinearMap (BilinForm)
open Module Submodule

/-! ### Part 1: Field and Finite-Field Symplectic Duality Identities -/

section SymplecticDualField

variable {m : ℕ} {K : Type*} [Field K]

@[simp]
lemma symplecticDual_symplecticDual (C : TauCeti.LinearCode K (Fin (2 * m))) :
    symplecticDual (symplecticDual C) = C := by
  simpa only [symplecticDual_def] using
    BilinForm.orthogonal_orthogonal (nondegenerate_symplecticBilin m K)
      (isRefl_symplecticBilin m K) C

/-- Taking the symplectic dual is injective over a field. -/
theorem symplecticDual_injective :
    Function.Injective (symplecticDual (m := m) (R := K)) := by
  intro C D h
  simpa only [symplecticDual_symplecticDual] using congrArg symplecticDual h

/-- Symplectic dual inclusion over a field is equivalent to the reverse inclusion. -/
theorem symplecticDual_le_symplecticDual_iff {C D : TauCeti.LinearCode K (Fin (2 * m))} :
    symplecticDual C ≤ symplecticDual D ↔ D ≤ C :=
  ⟨fun h ↦ by simpa only [symplecticDual_symplecticDual] using symplecticDual_antitone h,
    fun h ↦ symplecticDual_antitone h⟩

@[simp]
lemma symplecticDual_inf (C D : TauCeti.LinearCode K (Fin (2 * m))) :
    symplecticDual (C ⊓ D) = symplecticDual C ⊔ symplecticDual D := by
  apply symplecticDual_injective
  simp only [symplecticDual_symplecticDual, symplecticDual_sup]

/-- The dimensions of a linear code and its symplectic dual sum to `2 * m`. -/
theorem finrank_add_finrank_symplecticDual (C : TauCeti.LinearCode K (Fin (2 * m))) :
    Module.finrank K C + Module.finrank K (symplecticDual C) = 2 * m := by
  have h := BilinForm.finrank_add_finrank_orthogonal' (B := symplecticBilin m K) C
  rw [(nondegenerate_symplecticBilin m K).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_fin_fun] at h
  exact h

/-- A symplectic self-orthogonal code over a field has at most half the ambient dimension:
`2 * finrank K C ≤ 2 * m`. -/
theorem IsSymplecticSelfOrthogonal.two_mul_finrank_le
    {C : TauCeti.LinearCode K (Fin (2 * m))} (hC : IsSymplecticSelfOrthogonal C) :
    2 * Module.finrank K C ≤ 2 * m := by
  have h := finrank_add_finrank_symplecticDual C
  have hle := Submodule.finrank_mono hC.le_symplecticDual
  omega

/-- A symplectic self-orthogonal code over a field has dimension at most `m`. -/
theorem IsSymplecticSelfOrthogonal.finrank_le {C : TauCeti.LinearCode K (Fin (2 * m))}
    (hC : IsSymplecticSelfOrthogonal C) : Module.finrank K C ≤ m := by
  have := hC.two_mul_finrank_le
  omega

/-- A symplectic self-dual code over a field has dimension `m`. -/
theorem IsSymplecticSelfDual.finrank_eq {C : TauCeti.LinearCode K (Fin (2 * m))}
    (hC : IsSymplecticSelfDual C) : Module.finrank K C = m := by
  have h := finrank_add_finrank_symplecticDual C
  rw [hC.symplecticDual_eq] at h
  omega

/-- A code over a field is symplectic self-dual iff it is symplectic self-orthogonal of dimension
`m`. -/
theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq
    {C : TauCeti.LinearCode K (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfOrthogonal C ∧ Module.finrank K C = m := by
  refine ⟨fun h ↦ ⟨h.isSymplecticSelfOrthogonal, h.finrank_eq⟩, fun ⟨hSO, hdim⟩ ↦ ?_⟩
  rw [isSymplecticSelfDual_iff]
  refine Submodule.eq_of_le_of_finrank_le hSO.le_symplecticDual ?_
  have h := finrank_add_finrank_symplecticDual C
  omega

@[simp]
lemma isSymplecticLCD_symplecticDual_iff {C : TauCeti.LinearCode K (Fin (2 * m))} :
    IsSymplecticLCD (symplecticDual C) ↔ IsSymplecticLCD C := by
  rw [isSymplecticLCD_def, symplecticDual_symplecticDual, disjoint_comm, isSymplecticLCD_def]

/-- Over a field, a code is symplectic LCD iff `C` and `symplecticDual C` are complementary. -/
theorem isSymplecticLCD_iff_isCompl {C : TauCeti.LinearCode K (Fin (2 * m))} :
    IsSymplecticLCD C ↔ IsCompl C (symplecticDual C) := by
  rw [isSymplecticLCD_def, symplecticDual_def]
  exact (BilinForm.isCompl_orthogonal_iff_disjoint (isRefl_symplecticBilin m K)).symm

/-- Over a field, a code is symplectic LCD iff `C ⊔ symplecticDual C = ⊤`. -/
theorem isSymplecticLCD_iff_sup_symplecticDual_eq_top
    {C : TauCeti.LinearCode K (Fin (2 * m))} :
    IsSymplecticLCD C ↔ C ⊔ symplecticDual C = ⊤ := by
  refine ⟨fun h ↦ (isSymplecticLCD_iff_isCompl.mp h).sup_eq_top, fun htop ↦ ?_⟩
  rw [isSymplecticLCD_iff_inf_eq_bot]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (symplecticDual C)
  rw [htop, finrank_top, Module.finrank_fin_fun, finrank_add_finrank_symplecticDual C] at h1
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Over a field `K`, the cardinalities of a code and its symplectic dual multiply to
`Nat.card K ^ (2 * m)`. -/
theorem natCard_mul_natCard_symplecticDual (C : TauCeti.LinearCode K (Fin (2 * m))) :
    Nat.card C * Nat.card (symplecticDual C) = Nat.card K ^ (2 * m) := by
  calc
    Nat.card C * Nat.card (symplecticDual C)
      = Nat.card K ^ Module.finrank K C * Nat.card K ^ Module.finrank K (symplecticDual C) := by
        rw [Module.natCard_eq_pow_finrank (K := K) (V := C),
          Module.natCard_eq_pow_finrank (K := K) (V := symplecticDual C)]
    _ = Nat.card K ^ (2 * m) := by
        rw [← pow_add, finrank_add_finrank_symplecticDual]

/-- A symplectic self-dual code over a field `K` has `Nat.card K ^ m` codewords. -/
theorem IsSymplecticSelfDual.natCard_eq {C : TauCeti.LinearCode K (Fin (2 * m))}
    (hC : IsSymplecticSelfDual C) : Nat.card C = Nat.card K ^ m := by
  rw [Module.natCard_eq_pow_finrank (K := K), hC.finrank_eq]

section Finite

variable [Finite K]

/-- A symplectic self-orthogonal code over a finite field `K` has at most `Nat.card K ^ m`
codewords. -/
theorem IsSymplecticSelfOrthogonal.natCard_le {C : TauCeti.LinearCode K (Fin (2 * m))}
    (hC : IsSymplecticSelfOrthogonal C) : Nat.card C ≤ Nat.card K ^ m := by
  rw [Module.natCard_eq_pow_finrank (K := K)]
  exact Nat.pow_le_pow_right Nat.card_pos hC.finrank_le

/-- Over a finite field `K`, a code is symplectic self-dual iff it is symplectic self-orthogonal
and has `Nat.card K ^ m` codewords. -/
theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq
    {C : TauCeti.LinearCode K (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfOrthogonal C ∧ Nat.card C = Nat.card K ^ m := by
  have hlt : 1 < Nat.card K := Finite.one_lt_card
  rw [isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq,
    Module.natCard_eq_pow_finrank (K := K)]
  exact and_congr_right fun _ ↦ (Nat.pow_right_injective hlt).eq_iff.symm

end Finite

end SymplecticDualField

section ZModCard

variable {m : ℕ}

/-- A binary symplectic self-orthogonal code of length `2 * m` has at most `2 ^ m` codewords. -/
theorem IsSymplecticSelfOrthogonal.natCard_le_zmodTwo
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} (hC : IsSymplecticSelfOrthogonal C) :
    Nat.card C ≤ 2 ^ m := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa [Nat.card_zmod] using hC.natCard_le

/-- A binary symplectic self-dual code of length `2 * m` has `2 ^ m` codewords. -/
theorem IsSymplecticSelfDual.natCard_eq_zmodTwo
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} (hC : IsSymplecticSelfDual C) :
    Nat.card C = 2 ^ m := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa [Nat.card_zmod] using hC.natCard_eq

/-- A binary code of length `2 * m` is symplectic self-dual iff it is symplectic self-orthogonal
and has `2 ^ m` codewords. -/
theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq_zmodTwo
    {C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfOrthogonal C ∧ Nat.card C = 2 ^ m := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa [Nat.card_zmod] using
    (isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq (C := C))

/-- A ternary symplectic self-orthogonal code of length `2 * m` has at most `3 ^ m` codewords. -/
theorem IsSymplecticSelfOrthogonal.natCard_le_zmodThree
    {C : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))} (hC : IsSymplecticSelfOrthogonal C) :
    Nat.card C ≤ 3 ^ m := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Nat.card_zmod] using hC.natCard_le

/-- A ternary symplectic self-dual code of length `2 * m` has `3 ^ m` codewords. -/
theorem IsSymplecticSelfDual.natCard_eq_zmodThree
    {C : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))} (hC : IsSymplecticSelfDual C) :
    Nat.card C = 3 ^ m := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Nat.card_zmod] using hC.natCard_eq

/-- A ternary code of length `2 * m` is symplectic self-dual iff it is symplectic self-orthogonal
and has `3 ^ m` codewords. -/
theorem isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq_zmodThree
    {C : TauCeti.LinearCode (ZMod 3) (Fin (2 * m))} :
    IsSymplecticSelfDual C ↔ IsSymplecticSelfOrthogonal C ∧ Nat.card C = 3 ^ m := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Nat.card_zmod] using
    (isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_natCard_eq (C := C))

end ZModCard

/-! ### Part 2: Coordinate Permutations and Automorphism Groups -/

section Permutations

variable {R : Type*} [Semiring R] {n : ℕ}

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin n)` on a linear code `C` of length
`n` over a semiring `R`, transporting each codeword `x ∈ C` to `fun j ↦ x (σ.symm j)`. -/
@[expose] def permLinearCode (σ : Equiv.Perm (Fin n)) (C : TauCeti.LinearCode R (Fin n)) :
    TauCeti.LinearCode R (Fin n) :=
  C.map (LinearEquiv.funCongrLeft R R σ.symm : (Fin n → R) →ₗ[R] (Fin n → R))

/-- Definitional unfolding of `permLinearCode`. -/
lemma permLinearCode_def (σ : Equiv.Perm (Fin n)) (C : TauCeti.LinearCode R (Fin n)) :
    permLinearCode σ C =
      C.map (LinearEquiv.funCongrLeft R R σ.symm : (Fin n → R) →ₗ[R] (Fin n → R)) := rfl

@[simp]
lemma mem_permLinearCode {σ : Equiv.Perm (Fin n)} {C : TauCeti.LinearCode R (Fin n)}
    {v : Fin n → R} : v ∈ permLinearCode σ C ↔ v ∘ σ ∈ C := by
  rw [permLinearCode_def, Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm,
    Equiv.symm_symm, LinearEquiv.funCongrLeft_apply]
  rfl

@[simp]
lemma permLinearCode_one (C : TauCeti.LinearCode R (Fin n)) :
    permLinearCode (1 : Equiv.Perm (Fin n)) C = C := by
  ext v
  simp

@[simp]
lemma permLinearCode_mul (σ τ : Equiv.Perm (Fin n)) (C : TauCeti.LinearCode R (Fin n)) :
    permLinearCode (σ * τ) C = permLinearCode σ (permLinearCode τ C) := by
  ext v
  simp [Equiv.Perm.mul_def, Function.comp_assoc]

@[simp]
lemma permLinearCode_inv_permLinearCode (σ : Equiv.Perm (Fin n))
    (C : TauCeti.LinearCode R (Fin n)) :
    permLinearCode σ⁻¹ (permLinearCode σ C) = C := by
  rw [← permLinearCode_mul, inv_mul_cancel, permLinearCode_one]

@[simp]
lemma permLinearCode_permLinearCode_inv (σ : Equiv.Perm (Fin n))
    (C : TauCeti.LinearCode R (Fin n)) :
    permLinearCode σ (permLinearCode σ⁻¹ C) = C := by
  rw [← permLinearCode_mul, mul_inv_cancel, permLinearCode_one]

@[simp]
lemma permLinearCode_bot (σ : Equiv.Perm (Fin n)) :
    permLinearCode σ (⊥ : TauCeti.LinearCode R (Fin n)) = ⊥ := by
  simp [permLinearCode_def]

@[simp]
lemma permLinearCode_top (σ : Equiv.Perm (Fin n)) :
    permLinearCode σ (⊤ : TauCeti.LinearCode R (Fin n)) = ⊤ := by
  rw [permLinearCode_def, Submodule.map_top, LinearMap.range_eq_top.mpr]
  exact (LinearEquiv.funCongrLeft R R σ.symm).surjective

@[simp]
lemma permLinearCode_sup (σ : Equiv.Perm (Fin n)) (C D : TauCeti.LinearCode R (Fin n)) :
    permLinearCode σ (C ⊔ D) = permLinearCode σ C ⊔ permLinearCode σ D :=
  Submodule.map_sup _ _ _

@[simp]
lemma permLinearCode_inf (σ : Equiv.Perm (Fin n)) (C D : TauCeti.LinearCode R (Fin n)) :
    permLinearCode σ (C ⊓ D) = permLinearCode σ C ⊓ permLinearCode σ D :=
  Submodule.map_inf _ (LinearEquiv.funCongrLeft R R σ.symm).injective

/-- Coordinate permutations preserve the cardinality of a linear code. -/
@[simp↓]
lemma natCard_permLinearCode (σ : Equiv.Perm (Fin n)) (C : TauCeti.LinearCode R (Fin n)) :
    Nat.card (permLinearCode σ C) = Nat.card C :=
  Nat.card_congr ((LinearEquiv.funCongrLeft R R σ.symm).submoduleMap C).toEquiv.symm

@[simp]
lemma finrank_permLinearCode (σ : Equiv.Perm (Fin n)) (C : TauCeti.LinearCode R (Fin n)) :
    Module.finrank R (permLinearCode σ C) = Module.finrank R C := by
  rw [permLinearCode_def]
  exact LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft R R σ.symm) C

/-- For each fixed permutation `σ`, `permLinearCode σ` is injective on linear codes. -/
theorem permLinearCode_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permLinearCode (R := R) (n := n) σ) :=
  Submodule.map_injective_of_injective (LinearEquiv.funCongrLeft R R σ.symm).injective

/-- Two linear codes of length `n` are permutation equivalent in the sense of
`TauCeti.IsPermutationEquivalent` if and only if some `σ : Equiv.Perm (Fin n)` sends one to the
other via `permLinearCode`. -/
theorem isPermutationEquivalent_iff_exists_permLinearCode
    {C D : TauCeti.LinearCode R (Fin n)} :
    TauCeti.IsPermutationEquivalent C D ↔ ∃ σ : Equiv.Perm (Fin n), permLinearCode σ C = D := by
  rw [TauCeti.isPermutationEquivalent_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [permLinearCode_def]
    exact hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [← permLinearCode_def]
    exact hσ

/-- The coordinate-permutation automorphism group of a linear code `C`, realized as a subgroup of
`Equiv.Perm (Fin n)`. -/
@[expose] def permAut (C : TauCeti.LinearCode R (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | permLinearCode σ C = C}
  one_mem' := permLinearCode_one C
  mul_mem' hσ hτ := by
    change permLinearCode (_ * _) C = C
    rw [permLinearCode_mul, hτ, hσ]
  inv_mem' {σ} hσ := by
    change permLinearCode σ⁻¹ C = C
    calc
      permLinearCode σ⁻¹ C = permLinearCode σ⁻¹ (permLinearCode σ C) := by rw [hσ]
      _ = permLinearCode (σ⁻¹ * σ) C := (permLinearCode_mul σ⁻¹ σ C).symm
      _ = C := by rw [inv_mul_cancel, permLinearCode_one]

@[simp]
lemma mem_permAut {C : TauCeti.LinearCode R (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permAut C ↔ permLinearCode σ C = C := Iff.rfl

/-- Over a nontrivial semiring `R`, the permutation automorphism subgroup `permAut C` in
`Equiv.Perm (Fin n)` is canonically isomorphic to `TauCeti.permutationAut C`. -/
@[expose] noncomputable def permAutEquivPermutationAut [Nontrivial R]
    (C : TauCeti.LinearCode R (Fin n)) : permAut C ≃* TauCeti.permutationAut C :=
  { toFun := fun σ ↦
      ⟨LinearEquiv.funCongrLeft R R (σ : Equiv.Perm (Fin n)).symm,
        TauCeti.mem_permutationAut.2
          ⟨TauCeti.funCongrLeft_mem_permutationGroup (R := R) (ι := Fin n) σ,
            mem_permAut.1 σ.2⟩⟩
    invFun := fun f ↦
      ⟨(TauCeti.mem_permutationGroup.1 (TauCeti.permutationAut_le_permutationGroup f.2)).choose,
        mem_permAut.2 <| by
          have hspec :=
            (TauCeti.mem_permutationGroup.1
              (TauCeti.permutationAut_le_permutationGroup f.2)).choose_spec
          rw [permLinearCode_def, hspec]
          exact (TauCeti.mem_permutationAut.1 f.2).2⟩
    left_inv := fun σ ↦ by
      apply Subtype.ext
      let g : TauCeti.permutationAut C :=
        ⟨LinearEquiv.funCongrLeft R R (σ : Equiv.Perm (Fin n)).symm,
          TauCeti.mem_permutationAut.2
            ⟨TauCeti.funCongrLeft_mem_permutationGroup (R := R) (ι := Fin n) σ,
              mem_permAut.1 σ.2⟩⟩
      let τ : Equiv.Perm (Fin n) :=
        (TauCeti.mem_permutationGroup.1
          (TauCeti.permutationAut_le_permutationGroup g.2)).choose
      have hspec :
          LinearEquiv.funCongrLeft R R τ.symm =
            LinearEquiv.funCongrLeft R R (σ : Equiv.Perm (Fin n)).symm :=
        (TauCeti.mem_permutationGroup.1
          (TauCeti.permutationAut_le_permutationGroup g.2)).choose_spec
      change τ = (σ : Equiv.Perm (Fin n))
      apply Equiv.Perm.ext
      intro i
      have hi := congrFun
        (congrArg (fun f : (Fin n → R) ≃ₗ[R] (Fin n → R) ↦ f (Pi.single i (1 : R))) hspec)
        (τ i)
      simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply,
        Pi.single_eq_same] at hi
      by_contra hne
      have hzero :
          (Pi.single i (1 : R) : Fin n → R) ((σ : Equiv.Perm (Fin n)).symm (τ i)) = 0 := by
        refine Pi.single_eq_of_ne ?_ _
        intro heq
        exact hne (by
          simpa [heq] using (Equiv.apply_symm_apply (σ : Equiv.Perm (Fin n)) (τ i)).symm)
      rw [hzero] at hi
      exact one_ne_zero hi
    right_inv := fun f ↦ Subtype.ext <|
      (TauCeti.mem_permutationGroup.1
        (TauCeti.permutationAut_le_permutationGroup f.2)).choose_spec
    map_mul' := fun σ τ ↦ by
      apply Subtype.ext
      ext v i
      rfl }

@[simp]
lemma coe_permAutEquivPermutationAut_apply [Nontrivial R]
    (C : TauCeti.LinearCode R (Fin n)) (σ : permAut C) :
    (permAutEquivPermutationAut C σ : (Fin n → R) ≃ₗ[R] (Fin n → R)) =
      LinearEquiv.funCongrLeft R R (σ : Equiv.Perm (Fin n)).symm := rfl

/-- The inverse of `permAutEquivPermutationAut` acts by the underlying permutation linear
equivalence. -/
lemma coe_permAutEquivPermutationAut_symm_apply [Nontrivial R]
    (C : TauCeti.LinearCode R (Fin n)) (f : TauCeti.permutationAut C) :
    LinearEquiv.funCongrLeft R R ((permAutEquivPermutationAut C).symm f : Equiv.Perm (Fin n)).symm =
      (f : (Fin n → R) ≃ₗ[R] (Fin n → R)) := by
  rw [← coe_permAutEquivPermutationAut_apply C ((permAutEquivPermutationAut C).symm f)]
  exact congrArg Subtype.val ((permAutEquivPermutationAut C).apply_symm_apply f)

end Permutations

/-! ### Part 3: Vector Self-Orthogonality and Isotropic Subspace Enumeration -/

section VectorSelfOrthogonal

variable {m : ℕ} {F : Type*} [CommRing F]

/-- Every vector `v : Fin (2 * m) → F` has zero symplectic self-pairing. -/
theorem symplecticBilin_self_eq_zero (v : Fin (2 * m) → F) :
    symplecticBilin m F v v = 0 :=
  isAlt_symplecticBilin m F v

/-- Every `F`-span of a single vector `v : Fin (2 * m) → F` is symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_span_singleton (v : Fin (2 * m) → F) :
    IsSymplecticSelfOrthogonal (Submodule.span F {v}) := by
  rw [isSymplecticSelfOrthogonal_iff_isIsotropic,
    PaperLib.LinearMap.BilinForm.isIsotropic_span_iff]
  rintro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
  exact symplecticBilin_self_eq_zero v

end VectorSelfOrthogonal

section IsotropicEnumeration

/-- Over any finite field `F`, the number of `k`-dimensional symplectic self-orthogonal linear
codes of length `2 * m` equals `BilinForm.isotropicSubspaceCount (Nat.card F) (2 * m) k`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount_of_field
    (F : Type*) [Field F] [Finite F] (m k : ℕ) :
    Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} =
      BilinForm.isotropicSubspaceCount (Nat.card F) (2 * m) k := by
  have hcongr :
      Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
          IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} =
        Nat.card {U : Submodule F (Fin (2 * m) → F) |
          PaperLib.LinearMap.BilinForm.IsIsotropic (symplecticBilin m F) U ∧
            Module.finrank F U = k} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun C ↦ by
      simp only [Set.mem_ofPred_eq, isSymplecticSelfOrthogonal_iff_isIsotropic]
  rw [hcongr]
  exact BilinForm.natCard_isotropicSubspace_eq (isAlt_symplecticBilin m F)
    (nondegenerate_symplecticBilin m F) (Module.finrank_fin_fun (R := F) (n := 2 * m)) k

/-- Over `ZMod p` for prime `p`, the number of `k`-dimensional symplectic self-orthogonal linear
codes of length `2 * m` equals `BilinForm.isotropicSubspaceCount p (2 * m) k`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount
    (p m k : ℕ) [Fact p.Prime] :
    Nat.card {C : TauCeti.LinearCode (ZMod p) (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank (ZMod p) C = k} =
      BilinForm.isotropicSubspaceCount p (2 * m) k := by
  simpa [Nat.card_zmod] using
    natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount_of_field (ZMod p) m k

/-- Clearing-denominator identity relating `BilinForm.isotropicSubspaceCount q (2 * m) k` to the
symplectic subspace product for all natural numbers `q, m, k`. -/
theorem isotropicSubspaceCount_mul_prod_sub_one (q m k : ℕ) :
    BilinForm.isotropicSubspaceCount q (2 * m) k * ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1) =
      ∏ i ∈ Finset.range k, (q ^ (2 * m - 2 * i) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge m (k + 1) with hgt | hle
    · have hzero : BilinForm.isotropicSubspaceCount q (2 * m) (k + 1) = 0 :=
        BilinForm.isotropicSubspaceCount_eq_zero_of_gt q (by omega)
      rw [hzero, zero_mul]
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by simp)
    · have hd : 2 * (k + 1) ≤ 2 * m := by omega
      calc
        BilinForm.isotropicSubspaceCount q (2 * m) (k + 1) *
            ∏ j ∈ Finset.Icc 1 (k + 1), (q ^ j - 1)
          = (BilinForm.isotropicSubspaceCount q (2 * m) (k + 1) * (q ^ (k + 1) - 1)) *
              ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1) := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
            ring
        _ = (BilinForm.isotropicSubspaceCount q (2 * m) k * (q ^ (2 * m - 2 * k) - 1)) *
              ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1) := by
            rw [BilinForm.isotropicSubspaceCount_succ_mul_sub_one q (even_two_mul m) hd]
        _ = (BilinForm.isotropicSubspaceCount q (2 * m) k *
              ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)) * (q ^ (2 * m - 2 * k) - 1) := by ring
        _ = ∏ i ∈ Finset.range (k + 1), (q ^ (2 * m - 2 * i) - 1) := by
            rw [ih, Finset.prod_range_succ]

/-- Divisibility of the symplectic numerator product by `∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)` for
all natural numbers `q, m, k`. -/
theorem prod_sub_one_dvd_prod_symplectic (q m k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)) ∣
      ∏ i ∈ Finset.range k, (q ^ (2 * m - 2 * i) - 1) :=
  ⟨BilinForm.isotropicSubspaceCount q (2 * m) k,
    (isotropicSubspaceCount_mul_prod_sub_one q m k).symm.trans (mul_comm _ _)⟩

private lemma prod_Icc_pow_sub_one_pos {q : ℕ} (hq : 1 < q) (k : ℕ) :
    0 < ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1) :=
  Finset.prod_pos fun _ hj ↦ Nat.sub_pos_of_lt <|
    Nat.one_lt_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1) hq

/-- Closed-form natural-number count of `k`-dimensional symplectic self-orthogonal linear codes
of length `2 * m` over any finite field `F`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq_of_field
    (F : Type*) [Field F] [Finite F] (m k : ℕ) :
    Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} =
      (∏ i ∈ Finset.range k, (Nat.card F ^ (2 * m - 2 * i) - 1)) /
        (∏ j ∈ Finset.Icc 1 k, (Nat.card F ^ j - 1)) := by
  rw [natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount_of_field]
  have hpos := prod_Icc_pow_sub_one_pos (Finite.one_lt_card (α := F)) k
  exact Nat.eq_div_of_mul_eq_left hpos.ne'
    (isotropicSubspaceCount_mul_prod_sub_one (Nat.card F) m k)

/-- Closed-form natural-number count of `k`-dimensional symplectic self-orthogonal linear codes
of length `2 * m` over `ZMod p` for prime `p`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq (p m k : ℕ) [Fact p.Prime] :
    Nat.card {C : TauCeti.LinearCode (ZMod p) (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank (ZMod p) C = k} =
      (∏ i ∈ Finset.range k, (p ^ (2 * m - 2 * i) - 1)) /
        (∏ j ∈ Finset.Icc 1 k, (p ^ j - 1)) := by
  simpa [Nat.card_zmod] using
    natCard_symplecticSelfOrthogonal_finrank_eq_of_field (ZMod p) m k

/-- Exact rational formula for the count of `k`-dimensional symplectic self-orthogonal linear codes
of length `2 * m` over any finite field `F`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq_rat_of_field
    (F : Type*) [Field F] [Finite F] (m k : ℕ) :
    (Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} : ℚ) =
      (∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (2 * m - 2 * i) - 1)) /
        (∏ j ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ j - 1)) := by
  have hq1 : 1 ≤ Nat.card F := Nat.card_pos
  have hq_gt : 1 < Nat.card F := Finite.one_lt_card
  have hdenom_pos : 0 < ∏ j ∈ Finset.Icc 1 k, (Nat.card F ^ j - 1) :=
    prod_Icc_pow_sub_one_pos hq_gt k
  have hmul :
      (Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
          IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} : ℚ) *
        (∏ j ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ j - 1)) =
      ∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (2 * m - 2 * i) - 1) := by
    have hnat := isotropicSubspaceCount_mul_prod_sub_one (Nat.card F) m k
    rw [← natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount_of_field F m k]
      at hnat
    have hcast := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at hcast
    have hnum_cast :
        (∏ i ∈ Finset.range k, ((Nat.card F ^ (2 * m - 2 * i) - 1 : ℕ) : ℚ)) =
          ∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (2 * m - 2 * i) - 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1)]
      push_cast
      rfl
    have hden_cast :
        (∏ j ∈ Finset.Icc 1 k, ((Nat.card F ^ j - 1 : ℕ) : ℚ)) =
          ∏ j ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ j - 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1)]
      push_cast
      rfl
    simpa [hnum_cast, hden_cast] using hcast
  have hdenom_ne : (∏ j ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ j - 1)) ≠ 0 := by
    have hcast_pos : (0 : ℚ) < ((∏ j ∈ Finset.Icc 1 k, (Nat.card F ^ j - 1) : ℕ) : ℚ) :=
      Nat.cast_pos.mpr hdenom_pos
    have hden_cast :
        ((∏ j ∈ Finset.Icc 1 k, (Nat.card F ^ j - 1) : ℕ) : ℚ) =
          ∏ j ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ j - 1) := by
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1)]
      push_cast
      rfl
    rw [hden_cast] at hcast_pos
    exact hcast_pos.ne'
  exact eq_div_of_mul_eq hdenom_ne hmul

/-- Exact rational formula for the count of `k`-dimensional symplectic self-orthogonal linear codes
of length `2 * m` over `ZMod p` for prime `p`. -/
theorem natCard_symplecticSelfOrthogonal_finrank_eq_rat (p m k : ℕ) [Fact p.Prime] :
    (Nat.card {C : TauCeti.LinearCode (ZMod p) (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank (ZMod p) C = k} : ℚ) =
      (∏ i ∈ Finset.range k, ((p : ℚ) ^ (2 * m - 2 * i) - 1)) /
        (∏ j ∈ Finset.Icc 1 k, ((p : ℚ) ^ j - 1)) := by
  simpa [Nat.card_zmod] using
    natCard_symplecticSelfOrthogonal_finrank_eq_rat_of_field (ZMod p) m k

/-- Reversing the order of factors in the symplectic numerator product when `k ≤ m`:
`∏ i ∈ Finset.range k, (p ^ (2 * m - 2 * i) - 1) =
  ∏ j ∈ Finset.range k, (p ^ (2 * m - 2 * k + 2 + 2 * j) - 1)`. -/
theorem prod_symplectic_reflect (p m k : ℕ) (hk : k ≤ m) :
    ∏ i ∈ Finset.range k, (p ^ (2 * m - 2 * i) - 1) =
      ∏ j ∈ Finset.range k, (p ^ (2 * m - 2 * k + 2 + 2 * j) - 1) := by
  rw [← Finset.prod_range_reflect (fun i ↦ p ^ (2 * m - 2 * i) - 1) k]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hexp : 2 * m - 2 * (k - 1 - j) = 2 * m - 2 * k + 2 + 2 * j := by omega
  rw [hexp]

end IsotropicEnumeration

end Papers.arxiv_2508_16344
