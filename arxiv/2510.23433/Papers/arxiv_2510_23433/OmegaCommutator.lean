module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23433.Defs

/-!
# Ternary `ω`-Associators, `ω`-Commutators, and Associative Ternary `ω`-Lie Algebras

Formalization of Section 3 of `arXiv:2510.23433v1` under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Real trilinearity of any `TernaryAlgebra` (`ComplexTernaryAlgebra` or
  `ConjLinearTernaryAlgebra`), quinary `ω`- and `ω̄`-associators (`firstKindOmegaAssoc`,
  `firstKindOmegaConjAssoc`, `secondKindOmegaAssoc`, `secondKindOmegaConjAssoc`), ternary
  associators (`firstKindAssocOne`, `firstKindAssocTwo`, `secondKindAssocOne`,
  `secondKindAssocTwo`), linear reconstruction, and characterization of ternary associativity.
- Reflection, cyclic `ω`- and `ω̄`-symmetry, additivity, `ℂ`-trilinearity, and `ℝ`-trilinearity
  of `omegaCommutator` and `omegaConjCommutator`, plus the conjugate-linear witness
  `(ℂ, complexConjMul)` failing `ℂ`- and conjugate-homogeneity in every argument.
- Commutativity classes (`IsLeftTernaryCommutative`, `IsCyclicTernaryCommutative`,
  `IsTernaryCommutative`), vanishing under cyclic or full commutativity, and reduction to
  `-truncatedOmegaCommutator` under left-commutativity.
- Vanishing of `ga15Sum (omegaCommutator ω)` under first- or second-kind associativity (or
  vanishing of the corresponding `ω`- and `ω̄`-associators) on any `TernaryAlgebra`, together
  with `TernaryOmegaLieAlgebra` and `ComplexTernaryOmegaLieAlgebra` constructors.

## Main declarations

- `Papers.arxiv_2510_23433.firstKindOmegaAssoc`,
  `Papers.arxiv_2510_23433.secondKindOmegaAssoc`,
  `Papers.arxiv_2510_23433.isFirstKindAssoc_iff_omegaAssoc_eq_zero`,
  `Papers.arxiv_2510_23433.isSecondKindAssoc_iff_omegaAssoc_eq_zero`
- `Papers.arxiv_2510_23433.omegaConjCommutator_eq_conjBracket`,
  `Papers.arxiv_2510_23433.omegaCommutator_omega_symm`,
  `Papers.arxiv_2510_23433.not_complexHomogeneous_omegaCommutator_complexConjMul`,
  `Papers.arxiv_2510_23433.not_conjHomogeneous_omegaCommutator_complexConjMul`
- `Papers.arxiv_2510_23433.IsLeftTernaryCommutative`,
  `Papers.arxiv_2510_23433.IsCyclicTernaryCommutative`,
  `Papers.arxiv_2510_23433.IsTernaryCommutative`,
  `Papers.arxiv_2510_23433.isTernaryCommutative_iff_left_and_cyclic`,
  `Papers.arxiv_2510_23433.omegaCommutator_eq_neg_truncatedOmegaCommutator`
- `Papers.arxiv_2510_23433.ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc`,
  `Papers.arxiv_2510_23433.ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc`,
  `Papers.arxiv_2510_23433.ternaryOmegaLieOfFirstKindAssoc`,
  `Papers.arxiv_2510_23433.ternaryOmegaLieOfSecondKindAssoc`,
  `Papers.arxiv_2510_23433.complexTernaryOmegaLieOfFirstKindAssoc`,
  `Papers.arxiv_2510_23433.complexTernaryOmegaLieOfSecondKindAssoc`,
  `Papers.arxiv_2510_23433.complexTernaryOmegaLieOfLeftCommFirstKind`,
  `Papers.arxiv_2510_23433.complexTernaryOmegaLieOfLeftCommSecondKind`

## Source correspondence

`preprint.tex` (`arXiv:2510.23433v1`), Section 3, lines 238-343:
- Lines 248-279:
  `TernaryAlgebra.mul_real_smul_left`, `TernaryAlgebra.mul_real_smul_mid`,
  `TernaryAlgebra.mul_real_smul_right`, `IsFirstKindAssoc.br_assoc_mid_right`,
  `IsSecondKindAssoc.br_assoc_mid_right`.
- Lines 283-308 (Proposition 1): `firstKindOmegaAssoc`, `firstKindOmegaConjAssoc`,
  `secondKindOmegaAssoc`, `secondKindOmegaConjAssoc`, `firstKindAssocOne`, `firstKindAssocTwo`,
  `secondKindAssocOne`, `secondKindAssocTwo`, `firstKindAssocOne_eq_omegaAssoc`,
  `firstKindAssocTwo_eq_omegaAssoc`, `secondKindAssocOne_eq_omegaAssoc`,
  `secondKindAssocTwo_eq_omegaAssoc`, `isFirstKindAssoc_iff_omegaAssoc_eq_zero`,
  `isSecondKindAssoc_iff_omegaAssoc_eq_zero`.
- Lines 309-322:
  `omegaConjCommutator_eq_conjBracket`, `omegaCommutator_omega_symm`,
  `omegaConjCommutator_omega_conj_symm`, `omegaCommutator_add_left`,
  `omegaCommutator_real_smul_left`, `omegaCommutator_smul_left`, `complexConjMul`,
  `complexConjTernaryAlgebra`, `not_complexHomogeneous_omegaCommutator_complexConjMul`,
  `not_conjHomogeneous_omegaCommutator_complexConjMul`.
- Lines 323-335: `IsLeftTernaryCommutative`, `IsCyclicTernaryCommutative`,
  `IsTernaryCommutative`, `isTernaryCommutative_iff_left_and_cyclic`,
  `omegaCommutator_eq_zero_of_isCyclicTernaryCommutative`,
  `omegaCommutator_eq_zero_of_isTernaryCommutative`,
  `omegaCommutator_eq_neg_truncatedOmegaCommutator`, `truncatedOmegaCommutator_omega_symm`.
- Lines 336-343 (Theorem 1 and proof remark):
  `ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc`,
  `ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc`,
  `ga15Sum_omegaCommutator_eq_zero_of_firstKindOmegaAssoc`,
  `ga15Sum_omegaCommutator_eq_zero_of_secondKindOmegaAssoc`,
  `ternaryOmegaLieOfFirstKindAssoc`, `ternaryOmegaLieOfSecondKindAssoc`,
  `complexTernaryOmegaLieOfFirstKindAssoc`, `complexTernaryOmegaLieOfSecondKindAssoc`,
  `complexTernaryOmegaLieOfLeftCommFirstKind`, `complexTernaryOmegaLieOfLeftCommSecondKind`.

## Formalization Notes

None in this module. See `README.md#formalization-notes` for Section 5 notes.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Section 1: Real Trilinearity and Associativity Helpers -/

section TernaryAlgebraProps
variable {A : Type*} [AddCommGroup A] [Module ℂ A] [TernaryAlgebra A]

theorem TernaryAlgebra.mul_real_smul_left (r : ℝ) (u v w : A) :
    Ternar.br ((r : ℂ) • u) v w = (r : ℂ) • Ternar.br u v w := by
  rcases TernaryAlgebra.linear_or_conjLinear (A := A) with h | h
  · exact ((isComplexTrilinear_iff _).mp h).1 (r : ℂ) u v w
  · exact ((isConjLinearTernary_iff _).mp h).1 (r : ℂ) u v w

theorem TernaryAlgebra.mul_real_smul_mid (r : ℝ) (u v w : A) :
    Ternar.br u ((r : ℂ) • v) w = (r : ℂ) • Ternar.br u v w := by
  rcases TernaryAlgebra.linear_or_conjLinear (A := A) with h | h
  · exact ((isComplexTrilinear_iff _).mp h).2.1 (r : ℂ) u v w
  · rw [((isConjLinearTernary_iff _).mp h).2.1 (r : ℂ) u v w, Complex.star_def,
      Complex.conj_ofReal]

theorem TernaryAlgebra.mul_real_smul_right (r : ℝ) (u v w : A) :
    Ternar.br u v ((r : ℂ) • w) = (r : ℂ) • Ternar.br u v w := by
  rcases TernaryAlgebra.linear_or_conjLinear (A := A) with h | h
  · exact ((isComplexTrilinear_iff _).mp h).2.2 (r : ℂ) u v w
  · exact ((isConjLinearTernary_iff _).mp h).2.2 (r : ℂ) u v w
end TernaryAlgebraProps

theorem IsFirstKindAssoc.br_assoc_mid_right {T : Type*} [Ternar T] [IsFirstKindAssoc T]
    (s u v x y : T) : Ternar.br s (Ternar.br u v x) y = Ternar.br s u (Ternar.br v x y) :=
  (IsFirstKindAssoc.br_assoc_mid s u v x y).symm.trans (IsFirstKindAssoc.br_assoc_right s u v x y)

theorem IsSecondKindAssoc.br_assoc_mid_right {T : Type*} [Ternar T] [IsSecondKindAssoc T]
    (s u v x y : T) : Ternar.br s (Ternar.br x v u) y = Ternar.br s u (Ternar.br v x y) :=
  (IsSecondKindAssoc.br_assoc_left s u v x y).symm.trans
    (IsSecondKindAssoc.br_assoc_right s u v x y)

/-! ### Section 2: Quinary `ω`- and `ω̄`-Associators and Ternary Associators -/

section OmegaAssocDefs
variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A]

/-- Ternary `ω`-associator of the first kind `(s·u·v)·x·y + ω s·(u·v·x)·y + ω̄ s·u·(v·x·y)`. -/
def firstKindOmegaAssoc (ω : ℂ) (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y + ω • Ternar.br s (Ternar.br u v x) y +
    star ω • Ternar.br s u (Ternar.br v x y)
theorem firstKindOmegaAssoc_def (ω : ℂ) : (firstKindOmegaAssoc ω : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br (Ternar.br s u v) x y + ω • Ternar.br s (Ternar.br u v x) y +
      star ω • Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem firstKindOmegaAssoc_apply (ω : ℂ) (s u v x y : A) :
    firstKindOmegaAssoc ω s u v x y = Ternar.br (Ternar.br s u v) x y +
      ω • Ternar.br s (Ternar.br u v x) y + star ω • Ternar.br s u (Ternar.br v x y) := by rfl

/-- Ternary `ω̄`-associator of the first kind `(s·u·v)·x·y + ω̄ s·(u·v·x)·y + ω s·u·(v·x·y)`. -/
def firstKindOmegaConjAssoc (ω : ℂ) (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y + star ω • Ternar.br s (Ternar.br u v x) y +
    ω • Ternar.br s u (Ternar.br v x y)
theorem firstKindOmegaConjAssoc_def (ω : ℂ) :
    (firstKindOmegaConjAssoc ω : A → A → A → A → A → A) = fun s u v x y ↦
      Ternar.br (Ternar.br s u v) x y + star ω • Ternar.br s (Ternar.br u v x) y +
        ω • Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem firstKindOmegaConjAssoc_apply (ω : ℂ) (s u v x y : A) :
    firstKindOmegaConjAssoc ω s u v x y = Ternar.br (Ternar.br s u v) x y +
      star ω • Ternar.br s (Ternar.br u v x) y + ω • Ternar.br s u (Ternar.br v x y) := by rfl

/-- Ternary `ω`-associator of the second kind `(s·u·v)·x·y + ω s·(x·v·u)·y + ω̄ s·u·(v·x·y)`. -/
def secondKindOmegaAssoc (ω : ℂ) (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y + ω • Ternar.br s (Ternar.br x v u) y +
    star ω • Ternar.br s u (Ternar.br v x y)
theorem secondKindOmegaAssoc_def (ω : ℂ) : (secondKindOmegaAssoc ω : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br (Ternar.br s u v) x y + ω • Ternar.br s (Ternar.br x v u) y +
      star ω • Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem secondKindOmegaAssoc_apply (ω : ℂ) (s u v x y : A) :
    secondKindOmegaAssoc ω s u v x y = Ternar.br (Ternar.br s u v) x y +
      ω • Ternar.br s (Ternar.br x v u) y + star ω • Ternar.br s u (Ternar.br v x y) := by rfl

/-- Ternary `ω̄`-associator of the second kind `(s·u·v)·x·y + ω̄ s·(x·v·u)·y + ω s·u·(v·x·y)`. -/
def secondKindOmegaConjAssoc (ω : ℂ) (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y + star ω • Ternar.br s (Ternar.br x v u) y +
    ω • Ternar.br s u (Ternar.br v x y)
theorem secondKindOmegaConjAssoc_def (ω : ℂ) :
    (secondKindOmegaConjAssoc ω : A → A → A → A → A → A) = fun s u v x y ↦
      Ternar.br (Ternar.br s u v) x y + star ω • Ternar.br s (Ternar.br x v u) y +
        ω • Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem secondKindOmegaConjAssoc_apply (ω : ℂ) (s u v x y : A) :
    secondKindOmegaConjAssoc ω s u v x y = Ternar.br (Ternar.br s u v) x y +
      star ω • Ternar.br s (Ternar.br x v u) y + ω • Ternar.br s u (Ternar.br v x y) := by rfl
end OmegaAssocDefs

section TernaryAssocDefs
variable {A : Type*} [AddCommGroup A] [Ternar A]

/-- First ternary associator `(s·u·v)·x·y - s·(u·v·x)·y` of first-kind associativity. -/
def firstKindAssocOne (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br u v x) y
theorem firstKindAssocOne_def : (firstKindAssocOne : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br u v x) y := by rfl
@[simp] theorem firstKindAssocOne_apply (s u v x y : A) : firstKindAssocOne s u v x y =
    Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br u v x) y := by rfl

/-- Second ternary associator `s·(u·v·x)·y - s·u·(v·x·y)` of first-kind associativity. -/
def firstKindAssocTwo (s u v x y : A) : A :=
  Ternar.br s (Ternar.br u v x) y - Ternar.br s u (Ternar.br v x y)
theorem firstKindAssocTwo_def : (firstKindAssocTwo : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br s (Ternar.br u v x) y - Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem firstKindAssocTwo_apply (s u v x y : A) : firstKindAssocTwo s u v x y =
    Ternar.br s (Ternar.br u v x) y - Ternar.br s u (Ternar.br v x y) := by rfl

/-- First ternary associator `(s·u·v)·x·y - s·(x·v·u)·y` of second-kind associativity. -/
def secondKindAssocOne (s u v x y : A) : A :=
  Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br x v u) y
theorem secondKindAssocOne_def : (secondKindAssocOne : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br x v u) y := by rfl
@[simp] theorem secondKindAssocOne_apply (s u v x y : A) : secondKindAssocOne s u v x y =
    Ternar.br (Ternar.br s u v) x y - Ternar.br s (Ternar.br x v u) y := by rfl

/-- Second ternary associator `s·(x·v·u)·y - s·u·(v·x·y)` of second-kind associativity. -/
def secondKindAssocTwo (s u v x y : A) : A :=
  Ternar.br s (Ternar.br x v u) y - Ternar.br s u (Ternar.br v x y)
theorem secondKindAssocTwo_def : (secondKindAssocTwo : A → A → A → A → A → A) =
    fun s u v x y ↦ Ternar.br s (Ternar.br x v u) y - Ternar.br s u (Ternar.br v x y) := by rfl
@[simp] theorem secondKindAssocTwo_apply (s u v x y : A) : secondKindAssocTwo s u v x y =
    Ternar.br s (Ternar.br x v u) y - Ternar.br s u (Ternar.br v x y) := by rfl

theorem isFirstKindAssoc_iff_assoc_eq_zero :
    IsFirstKindAssoc A ↔ (∀ s u v x y : A, firstKindAssocOne s u v x y = 0) ∧
      (∀ s u v x y : A, firstKindAssocTwo s u v x y = 0) :=
  ⟨fun h ↦ ⟨fun s u v x y ↦ sub_eq_zero.mpr (h.br_assoc_mid s u v x y),
    fun s u v x y ↦ sub_eq_zero.mpr (IsFirstKindAssoc.br_assoc_mid_right s u v x y)⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun s u v x y ↦ sub_eq_zero.mp (h₁ s u v x y),
    fun s u v x y ↦ (sub_eq_zero.mp (h₁ s u v x y)).trans (sub_eq_zero.mp (h₂ s u v x y))⟩⟩

theorem isSecondKindAssoc_iff_assoc_eq_zero :
    IsSecondKindAssoc A ↔ (∀ s u v x y : A, secondKindAssocOne s u v x y = 0) ∧
      (∀ s u v x y : A, secondKindAssocTwo s u v x y = 0) :=
  ⟨fun h ↦ ⟨fun s u v x y ↦ sub_eq_zero.mpr (h.br_assoc_left s u v x y),
    fun s u v x y ↦ sub_eq_zero.mpr (IsSecondKindAssoc.br_assoc_mid_right s u v x y)⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun s u v x y ↦ sub_eq_zero.mp (h₁ s u v x y),
    fun s u v x y ↦ (sub_eq_zero.mp (h₁ s u v x y)).trans (sub_eq_zero.mp (h₂ s u v x y))⟩⟩
end TernaryAssocDefs

private theorem reconstruct_assoc_one {A : Type*} [AddCommGroup A] [Module ℂ A] {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) (a₁ a₂ a₃ : A) :
    a₁ - a₂ = (1 - ω)⁻¹ • ((a₁ + ω • a₂ + star ω • a₃) - ω • (a₁ + star ω • a₂ + ω • a₃)) := by
  have hsq : star ω - ω * ω = 0 := by rw [star_cubeRoot_eq_sq hω, pow_two, sub_self]
  have hcomb : (a₁ + ω • a₂ + star ω • a₃) - ω • (a₁ + star ω • a₂ + ω • a₃) =
      (1 - ω) • (a₁ - a₂) := by
    calc (a₁ + ω • a₂ + star ω • a₃) - ω • (a₁ + star ω • a₂ + ω • a₃)
      _ = (1 - ω) • a₁ + (ω - ω * star ω) • a₂ + (star ω - ω * ω) • a₃ := by module
      _ = (1 - ω) • a₁ + (ω - 1) • a₂ := by rw [cubeRoot_mul_star hω, hsq, zero_smul, add_zero]
      _ = (1 - ω) • (a₁ - a₂) := by module
  rw [hcomb, smul_smul, inv_mul_cancel₀ (one_sub_cubeRoot_ne_zero hω), one_smul]

private theorem reconstruct_assoc_two {A : Type*} [AddCommGroup A] [Module ℂ A] {ω : ℂ}
    (hω : IsPrimitiveRoot ω 3) (a₁ a₂ a₃ : A) :
    a₂ - a₃ = (ω - star ω)⁻¹ • ((a₁ + ω • a₂ + star ω • a₃) - (a₁ + star ω • a₂ + ω • a₃)) := by
  have hcomb : (a₁ + ω • a₂ + star ω • a₃) - (a₁ + star ω • a₂ + ω • a₃) =
      (ω - star ω) • (a₂ - a₃) := by module
  rw [hcomb, smul_smul, inv_mul_cancel₀ (cubeRoot_sub_star_ne_zero hω), one_smul]

section OmegaAssociatorCharacterization
variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] {ω : ℂ}

theorem firstKindOmegaAssoc_eq_zero [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (s u v x y : A) : firstKindOmegaAssoc ω s u v x y = 0 := by
  rw [firstKindOmegaAssoc_apply, ← IsFirstKindAssoc.br_assoc_mid s u v x y,
    ← IsFirstKindAssoc.br_assoc_right s u v x y]
  simpa [add_smul, one_smul] using
    congrArg (· • Ternar.br (Ternar.br s u v) x y) (one_add_cubeRoot_add_star hω)

theorem firstKindOmegaConjAssoc_eq_zero [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (s u v x y : A) : firstKindOmegaConjAssoc ω s u v x y = 0 := by
  simpa [firstKindOmegaConjAssoc_apply, firstKindOmegaAssoc_apply] using
    firstKindOmegaAssoc_eq_zero (isPrimitiveRoot_star_cubeRoot hω) s u v x y

theorem secondKindOmegaAssoc_eq_zero [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (s u v x y : A) : secondKindOmegaAssoc ω s u v x y = 0 := by
  rw [secondKindOmegaAssoc_apply, ← IsSecondKindAssoc.br_assoc_left s u v x y,
    ← IsSecondKindAssoc.br_assoc_right s u v x y]
  simpa [add_smul, one_smul] using
    congrArg (· • Ternar.br (Ternar.br s u v) x y) (one_add_cubeRoot_add_star hω)

theorem secondKindOmegaConjAssoc_eq_zero [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (s u v x y : A) : secondKindOmegaConjAssoc ω s u v x y = 0 := by
  simpa [secondKindOmegaConjAssoc_apply, secondKindOmegaAssoc_apply] using
    secondKindOmegaAssoc_eq_zero (isPrimitiveRoot_star_cubeRoot hω) s u v x y

theorem firstKindAssocOne_eq_omegaAssoc (hω : IsPrimitiveRoot ω 3) (s u v x y : A) :
    firstKindAssocOne s u v x y =
      (1 - ω)⁻¹ • (firstKindOmegaAssoc ω s u v x y - ω • firstKindOmegaConjAssoc ω s u v x y) :=
  reconstruct_assoc_one hω _ _ _

theorem firstKindAssocTwo_eq_omegaAssoc (hω : IsPrimitiveRoot ω 3) (s u v x y : A) :
    firstKindAssocTwo s u v x y =
      (ω - star ω)⁻¹ • (firstKindOmegaAssoc ω s u v x y - firstKindOmegaConjAssoc ω s u v x y) :=
  reconstruct_assoc_two hω _ _ _

theorem secondKindAssocOne_eq_omegaAssoc (hω : IsPrimitiveRoot ω 3) (s u v x y : A) :
    secondKindAssocOne s u v x y = (1 - ω)⁻¹ •
      (secondKindOmegaAssoc ω s u v x y - ω • secondKindOmegaConjAssoc ω s u v x y) :=
  reconstruct_assoc_one hω _ _ _

theorem secondKindAssocTwo_eq_omegaAssoc (hω : IsPrimitiveRoot ω 3) (s u v x y : A) :
    secondKindAssocTwo s u v x y = (ω - star ω)⁻¹ •
      (secondKindOmegaAssoc ω s u v x y - secondKindOmegaConjAssoc ω s u v x y) :=
  reconstruct_assoc_two hω _ _ _

/-- A ternary operation on a complex vector space `A` is associative of the first kind if and
only if its first-kind `ω`- and `ω̄`-associators vanish identically. -/
theorem isFirstKindAssoc_iff_omegaAssoc_eq_zero (hω : IsPrimitiveRoot ω 3) :
    IsFirstKindAssoc A ↔ (∀ s u v x y : A, firstKindOmegaAssoc ω s u v x y = 0) ∧
      (∀ s u v x y : A, firstKindOmegaConjAssoc ω s u v x y = 0) := by
  refine ⟨fun _ ↦ ⟨firstKindOmegaAssoc_eq_zero hω, firstKindOmegaConjAssoc_eq_zero hω⟩, ?_⟩
  rintro ⟨h₁, h₂⟩; rw [isFirstKindAssoc_iff_assoc_eq_zero]
  exact ⟨fun s u v x y ↦ by rw [firstKindAssocOne_eq_omegaAssoc hω, h₁, h₂, smul_zero, sub_zero,
      smul_zero],
    fun s u v x y ↦ by rw [firstKindAssocTwo_eq_omegaAssoc hω, h₁, h₂, sub_zero, smul_zero]⟩

/-- A ternary operation on a complex vector space `A` is associative of the second kind if and
only if its second-kind `ω`- and `ω̄`-associators vanish identically. -/
theorem isSecondKindAssoc_iff_omegaAssoc_eq_zero (hω : IsPrimitiveRoot ω 3) :
    IsSecondKindAssoc A ↔ (∀ s u v x y : A, secondKindOmegaAssoc ω s u v x y = 0) ∧
      (∀ s u v x y : A, secondKindOmegaConjAssoc ω s u v x y = 0) := by
  refine ⟨fun _ ↦ ⟨secondKindOmegaAssoc_eq_zero hω, secondKindOmegaConjAssoc_eq_zero hω⟩, ?_⟩
  rintro ⟨h₁, h₂⟩; rw [isSecondKindAssoc_iff_assoc_eq_zero]
  exact ⟨fun s u v x y ↦ by rw [secondKindAssocOne_eq_omegaAssoc hω, h₁, h₂, smul_zero, sub_zero,
      smul_zero],
    fun s u v x y ↦ by rw [secondKindAssocTwo_eq_omegaAssoc hω, h₁, h₂, sub_zero, smul_zero]⟩
end OmegaAssociatorCharacterization

/-! ### Section 3: Symmetry, Linearity, and Non-Homogeneity of `ω`- and `ω̄`-Commutators -/

section OmegaCommutatorSymm
variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] {ω : ℂ}

theorem omegaConjCommutator_eq_conjBracket (ω : ℂ) (s u v : A) :
    omegaConjCommutator ω s u v = omegaCommutator ω v u s := by
  simp only [omegaConjCommutator_apply, omegaCommutator_apply]; abel

theorem omegaConjCommutator_eq_conjBracket_of_ternar (ω : ℂ) (s u v : A) :
    omegaConjCommutator ω s u v = @conjBracket A ⟨omegaCommutator ω⟩ s u v := by
  rw [@conjBracket_apply A ⟨omegaCommutator ω⟩]; exact omegaConjCommutator_eq_conjBracket ω s u v

theorem omegaConjCommutator_eq_omegaCommutator_star (ω : ℂ) (s u v : A) :
    omegaConjCommutator ω s u v = omegaCommutator (star ω) s u v := by
  simp [omegaConjCommutator_apply, omegaCommutator_apply]

theorem omegaCommutator_omega_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    omegaCommutator ω s u v = ω • omegaCommutator ω u v s := by
  rw [omegaCommutator_apply, omegaCommutator_apply]
  simp only [smul_add, smul_smul, cubeRoot_mul_star hω, ← pow_two,
    ← star_cubeRoot_eq_sq hω, one_smul]; abel

theorem omegaCommutator_omega_conj_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    omegaCommutator ω s u v = star ω • omegaCommutator ω v s u := by
  rw [omegaCommutator_omega_symm hω s u v, omegaCommutator_omega_symm hω u v s,
    smul_smul, ← pow_two, ← star_cubeRoot_eq_sq hω]

theorem omegaConjCommutator_omega_conj_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    omegaConjCommutator ω s u v = star ω • omegaConjCommutator ω u v s := by
  rw [omegaConjCommutator_eq_omegaCommutator_star, omegaConjCommutator_eq_omegaCommutator_star]
  exact omegaCommutator_omega_symm (isPrimitiveRoot_star_cubeRoot hω) s u v

theorem omegaConjCommutator_omega_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    omegaConjCommutator ω s u v = ω • omegaConjCommutator ω v s u := by
  rw [omegaConjCommutator_eq_omegaCommutator_star, omegaConjCommutator_eq_omegaCommutator_star]
  simpa [star_star] using omegaCommutator_omega_conj_symm (isPrimitiveRoot_star_cubeRoot hω) s u v
end OmegaCommutatorSymm

section OmegaCommutatorLinearity
variable {A : Type*} [AddCommGroup A] [Module ℂ A]

section TernaryAlgebra
variable [TernaryAlgebra A]
theorem omegaCommutator_add_left (ω : ℂ) (s₁ s₂ u v : A) :
    omegaCommutator ω (s₁ + s₂) u v = omegaCommutator ω s₁ u v + omegaCommutator ω s₂ u v := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_add_left, TernaryAlgebra.mul_add_mid,
    TernaryAlgebra.mul_add_right, smul_add]; abel
theorem omegaCommutator_add_mid (ω : ℂ) (s u₁ u₂ v : A) :
    omegaCommutator ω s (u₁ + u₂) v = omegaCommutator ω s u₁ v + omegaCommutator ω s u₂ v := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_add_left, TernaryAlgebra.mul_add_mid,
    TernaryAlgebra.mul_add_right, smul_add]; abel
theorem omegaCommutator_add_right (ω : ℂ) (s u v₁ v₂ : A) :
    omegaCommutator ω s u (v₁ + v₂) = omegaCommutator ω s u v₁ + omegaCommutator ω s u v₂ := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_add_left, TernaryAlgebra.mul_add_mid,
    TernaryAlgebra.mul_add_right, smul_add]; abel
theorem omegaConjCommutator_add_left (ω : ℂ) (s₁ s₂ u v : A) :
    omegaConjCommutator ω (s₁ + s₂) u v =
      omegaConjCommutator ω s₁ u v + omegaConjCommutator ω s₂ u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_add_left]
theorem omegaConjCommutator_add_mid (ω : ℂ) (s u₁ u₂ v : A) :
    omegaConjCommutator ω s (u₁ + u₂) v =
      omegaConjCommutator ω s u₁ v + omegaConjCommutator ω s u₂ v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_add_mid]
theorem omegaConjCommutator_add_right (ω : ℂ) (s u v₁ v₂ : A) :
    omegaConjCommutator ω s u (v₁ + v₂) =
      omegaConjCommutator ω s u v₁ + omegaConjCommutator ω s u v₂ := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_add_right]

theorem omegaCommutator_real_smul_left (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaCommutator ω ((r : ℂ) • s) u v = (r : ℂ) • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_real_smul_left,
    TernaryAlgebra.mul_real_smul_mid, TernaryAlgebra.mul_real_smul_right, smul_add,
    smul_comm ω (r : ℂ), smul_comm (star ω) (r : ℂ)]
theorem omegaCommutator_real_smul_mid (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaCommutator ω s ((r : ℂ) • u) v = (r : ℂ) • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_real_smul_left,
    TernaryAlgebra.mul_real_smul_mid, TernaryAlgebra.mul_real_smul_right, smul_add,
    smul_comm ω (r : ℂ), smul_comm (star ω) (r : ℂ)]
theorem omegaCommutator_real_smul_right (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaCommutator ω s u ((r : ℂ) • v) = (r : ℂ) • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, TernaryAlgebra.mul_real_smul_left,
    TernaryAlgebra.mul_real_smul_mid, TernaryAlgebra.mul_real_smul_right, smul_add,
    smul_comm ω (r : ℂ), smul_comm (star ω) (r : ℂ)]
theorem omegaConjCommutator_real_smul_left (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaConjCommutator ω ((r : ℂ) • s) u v = (r : ℂ) • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_real_smul_left]
theorem omegaConjCommutator_real_smul_mid (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaConjCommutator ω s ((r : ℂ) • u) v = (r : ℂ) • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_real_smul_mid]
theorem omegaConjCommutator_real_smul_right (ω : ℂ) (r : ℝ) (s u v : A) :
    omegaConjCommutator ω s u ((r : ℂ) • v) = (r : ℂ) • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_real_smul_right]

/-- Negation in the first argument of `omegaCommutator`. -/
theorem omegaCommutator_neg_left (ω : ℂ) (s u v : A) :
    omegaCommutator ω (-s) u v = -omegaCommutator ω s u v := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
    omegaCommutator_real_smul_left ω (-1) s u v

/-- Negation in the second argument of `omegaCommutator`. -/
theorem omegaCommutator_neg_mid (ω : ℂ) (s u v : A) :
    omegaCommutator ω s (-u) v = -omegaCommutator ω s u v := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
    omegaCommutator_real_smul_mid ω (-1) s u v

/-- Negation in the third argument of `omegaCommutator`. -/
theorem omegaCommutator_neg_right (ω : ℂ) (s u v : A) :
    omegaCommutator ω s u (-v) = -omegaCommutator ω s u v := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
    omegaCommutator_real_smul_right ω (-1) s u v
end TernaryAlgebra

section ComplexTernaryAlgebra
variable [ComplexTernaryAlgebra A]
theorem omegaCommutator_smul_left (ω c : ℂ) (s u v : A) :
    omegaCommutator ω (c • s) u v = c • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, ComplexTernaryAlgebra.mul_smul_left,
    ComplexTernaryAlgebra.mul_smul_mid, ComplexTernaryAlgebra.mul_smul_right, smul_add,
    smul_comm ω c, smul_comm (star ω) c]
theorem omegaCommutator_smul_mid (ω c : ℂ) (s u v : A) :
    omegaCommutator ω s (c • u) v = c • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, ComplexTernaryAlgebra.mul_smul_left,
    ComplexTernaryAlgebra.mul_smul_mid, ComplexTernaryAlgebra.mul_smul_right, smul_add,
    smul_comm ω c, smul_comm (star ω) c]
theorem omegaCommutator_smul_right (ω c : ℂ) (s u v : A) :
    omegaCommutator ω s u (c • v) = c • omegaCommutator ω s u v := by
  simp only [omegaCommutator_apply, ComplexTernaryAlgebra.mul_smul_left,
    ComplexTernaryAlgebra.mul_smul_mid, ComplexTernaryAlgebra.mul_smul_right, smul_add,
    smul_comm ω c, smul_comm (star ω) c]
theorem omegaConjCommutator_smul_left (ω c : ℂ) (s u v : A) :
    omegaConjCommutator ω (c • s) u v = c • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_smul_left]
theorem omegaConjCommutator_smul_mid (ω c : ℂ) (s u v : A) :
    omegaConjCommutator ω s (c • u) v = c • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_smul_mid]
theorem omegaConjCommutator_smul_right (ω c : ℂ) (s u v : A) :
    omegaConjCommutator ω s u (c • v) = c • omegaConjCommutator ω s u v := by
  simp only [omegaConjCommutator_eq_omegaCommutator_star, omegaCommutator_smul_right]
end ComplexTernaryAlgebra
end OmegaCommutatorLinearity

section ConjLinearNonHomogeneity

/-- Standard conjugate-linear ternary product `u · v · w = u * star v * w` on `ℂ`. -/
def complexConjMul (u v w : ℂ) : ℂ := u * star v * w
theorem complexConjMul_def : complexConjMul = fun u v w : ℂ ↦ u * star v * w := by rfl
@[simp] theorem complexConjMul_apply (u v w : ℂ) : complexConjMul u v w = u * star v * w := by rfl

/-- `ConjLinearTernaryAlgebra` structure on `ℂ` with ternary product `u * star v * w`. -/
@[instance_reducible] def complexConjTernaryAlgebra : ConjLinearTernaryAlgebra ℂ where
  br := complexConjMul
  mul_add_left _ _ _ _ := by simp only [complexConjMul_apply]; ring
  mul_add_mid _ _ _ _ := by simp only [complexConjMul_apply, star_add]; ring
  mul_add_right _ _ _ _ := by simp only [complexConjMul_apply]; ring
  mul_smul_left _ _ _ _ := by simp only [complexConjMul_apply, smul_eq_mul]; ring
  mul_smul_mid _ _ _ _ := by simp only [complexConjMul_apply, smul_eq_mul, star_mul]; ring
  mul_smul_right _ _ _ _ := by simp only [complexConjMul_apply, smul_eq_mul]; ring

/-- Second-kind associativity (`Semiheap`) of `complexConjMul` on `ℂ`. -/
@[instance_reducible] def complexConjSemiheap : Semiheap ℂ where
  br := complexConjMul
  br_assoc_left _ _ _ _ _ := by simp only [complexConjMul_apply, star_mul, star_star]; ring
  br_assoc_right _ _ _ _ _ := by simp only [complexConjMul_apply]; ring

private theorem not_scale_homogeneous_omegaCommutator_complexConjMul (φ : ℂ → ℂ) :
    let inst := complexConjTernaryAlgebra.toTernar
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot (α • s) u v =
      φ α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s (α • u) v =
      φ α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s u (α • v) =
      φ α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) := by
  let inst : Ternar ℂ := complexConjTernaryAlgebra.toTernar
  have hbr : ∀ a b c : ℂ, @Ternar.br ℂ inst a b c = a * star b * c := fun _ _ _ ↦ rfl
  have hω := isPrimitiveRoot_stdCubeRoot
  have h0 : @omegaCommutator ℂ _ _ inst stdCubeRoot 1 1 1 = 0 := by
    simp only [@omegaCommutator_apply ℂ _ _ inst, hbr, star_one, mul_one, smul_eq_mul]
    linear_combination 2 * one_add_cubeRoot_add_star hω
  have hI : @omegaCommutator ℂ _ _ inst stdCubeRoot (Complex.I • 1) 1 1 ≠ 0 := by
    have heq : @omegaCommutator ℂ _ _ inst stdCubeRoot (Complex.I • 1) 1 1 =
        (-4 : ℂ) * Complex.I * star stdCubeRoot := by
      have hIstar : star Complex.I = -Complex.I := Complex.conj_I
      simp only [@omegaCommutator_apply ℂ _ _ inst, hbr, smul_eq_mul, mul_one, one_mul, star_one,
        hIstar]
      linear_combination 2 * Complex.I * one_add_cubeRoot_add_star hω
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (cubeRoot_ne_zero (isPrimitiveRoot_star_cubeRoot hω))
  refine ⟨fun h ↦ hI (by rw [h Complex.I 1 1 1, h0, smul_zero]), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsym := @omegaCommutator_omega_conj_symm ℂ _ _ inst stdCubeRoot hω (Complex.I • 1) 1 1
    rw [h Complex.I 1 1 1, h0, smul_zero, smul_zero] at hsym; exact hI hsym
  · have hsym := @omegaCommutator_omega_symm ℂ _ _ inst stdCubeRoot hω (Complex.I • 1) 1 1
    rw [h Complex.I 1 1 1, h0, smul_zero, smul_zero] at hsym; exact hI hsym

/-- On `(ℂ, complexConjMul)`, `omegaCommutator stdCubeRoot` fails `ℂ`-homogeneity in all three
arguments. -/
theorem not_complexHomogeneous_omegaCommutator_complexConjMul :
    let inst := complexConjTernaryAlgebra.toTernar
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot (α • s) u v =
      α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s (α • u) v =
      α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s u (α • v) =
      α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) :=
  not_scale_homogeneous_omegaCommutator_complexConjMul id

/-- On `(ℂ, complexConjMul)`, `omegaCommutator stdCubeRoot` fails conjugate-homogeneity in all
three arguments. -/
theorem not_conjHomogeneous_omegaCommutator_complexConjMul :
    let inst := complexConjTernaryAlgebra.toTernar
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot (α • s) u v =
      star α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s (α • u) v =
      star α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) ∧
    (¬ ∀ α s u v : ℂ, @omegaCommutator ℂ _ _ inst stdCubeRoot s u (α • v) =
      star α • @omegaCommutator ℂ _ _ inst stdCubeRoot s u v) :=
  not_scale_homogeneous_omegaCommutator_complexConjMul star
end ConjLinearNonHomogeneity

/-! ### Section 4: Ternary Commutativity Hierarchy and Truncated `ω`-Commutator -/

/-- *Left-commutativity* of a ternary operation (`s · u · v = u · s · v`). -/
class IsLeftTernaryCommutative (T : Type*) [Ternar T] : Prop where
  /-- Swapping the first two factors preserves the ternary product. -/
  br_left_comm : ∀ s u v : T, Ternar.br s u v = Ternar.br u s v

@[simp] theorem isLeftTernaryCommutative_iff {T : Type*} [Ternar T] :
    IsLeftTernaryCommutative T ↔ ∀ s u v : T, Ternar.br s u v = Ternar.br u s v := by
  exact ⟨fun h ↦ h.br_left_comm, fun h ↦ ⟨h⟩⟩

/-- *Cyclic commutativity* of a ternary operation (`s · u · v = u · v · s`). -/
class IsCyclicTernaryCommutative (T : Type*) [Ternar T] : Prop where
  /-- Cyclic permutation of arguments preserves the ternary product. -/
  br_cyclic_comm : ∀ s u v : T, Ternar.br s u v = Ternar.br u v s

@[simp] theorem isCyclicTernaryCommutative_iff {T : Type*} [Ternar T] :
    IsCyclicTernaryCommutative T ↔ ∀ s u v : T, Ternar.br s u v = Ternar.br u v s := by
  exact ⟨fun h ↦ h.br_cyclic_comm, fun h ↦ ⟨h⟩⟩

theorem IsCyclicTernaryCommutative.br_cyclic_comm_two {T : Type*} [Ternar T]
    [IsCyclicTernaryCommutative T] (s u v : T) : Ternar.br s u v = Ternar.br v s u :=
  (IsCyclicTernaryCommutative.br_cyclic_comm s u v).trans
    (IsCyclicTernaryCommutative.br_cyclic_comm u v s)

/-- *Commutativity* of a ternary operation: invariance under every permutation in `S₃`. -/
class IsTernaryCommutative (T : Type*) [Ternar T] : Prop where
  /-- Every permutation of `Fin 3` preserves the ternary product. -/
  br_perm : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → T),
    Ternar.br (x (σ 0)) (x (σ 1)) (x (σ 2)) = Ternar.br (x 0) (x 1) (x 2)

@[simp] theorem isTernaryCommutative_iff {T : Type*} [Ternar T] :
    IsTernaryCommutative T ↔ ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → T),
      Ternar.br (x (σ 0)) (x (σ 1)) (x (σ 2)) = Ternar.br (x 0) (x 1) (x 2) := by
  exact ⟨fun h ↦ h.br_perm, fun h ↦ ⟨h⟩⟩

instance instIsLeftTernaryCommutativeOfComm (T : Type*) [Ternar T] [IsTernaryCommutative T] :
    IsLeftTernaryCommutative T where
  br_left_comm s u v := by
    have hp := IsTernaryCommutative.br_perm (Equiv.swap (0 : Fin 3) 1) ![u, s, v]
    simpa [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide,
      show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
      show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using hp

instance instIsCyclicTernaryCommutativeOfComm (T : Type*) [Ternar T] [IsTernaryCommutative T] :
    IsCyclicTernaryCommutative T where
  br_cyclic_comm s u v := by
    let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hp := IsTernaryCommutative.br_perm cyc ![s, u, v]
    exact (by simpa [show cyc 0 = 1 by decide, show cyc 1 = 2 by decide,
      show cyc 2 = 0 by decide] using hp : Ternar.br u v s = Ternar.br s u v).symm

private theorem perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
    (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
    (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by revert σ; decide

/-- A ternary operation is commutative under `S₃` iff it is left- and cyclically commutative. -/
theorem isTernaryCommutative_iff_left_and_cyclic (T : Type*) [Ternar T] :
    IsTernaryCommutative T ↔ IsLeftTernaryCommutative T ∧ IsCyclicTernaryCommutative T := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hl, hc⟩ ↦ ⟨fun σ x ↦ ?_⟩⟩
  rcases perm_fin3_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp only [h0, h1, h2]
  · exact (hc.br_cyclic_comm (x 0) (x 1) (x 2)).symm
  · exact (IsCyclicTernaryCommutative.br_cyclic_comm_two (x 0) (x 1) (x 2)).symm
  · exact hl.br_left_comm (x 1) (x 0) (x 2)
  · exact (hl.br_left_comm (x 0) (x 2) (x 1)).trans (hc.br_cyclic_comm (x 2) (x 0) (x 1))
  · exact (hl.br_left_comm (x 2) (x 1) (x 0)).trans (hc.br_cyclic_comm (x 0) (x 1) (x 2)).symm

/-- Any commutative semigroup wrapped in `BinaryTernary A` is `IsTernaryCommutative`. -/
instance instIsTernaryCommutativeBinaryTernary {A : Type*} [CommSemigroup A] :
    IsTernaryCommutative (BinaryTernary A) where
  br_perm σ x := by
    apply BinaryTernary.ext
    rcases perm_fin3_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [BinaryTernary.val_br, h0, h1, h2]
    all_goals ac_rfl

/-- Any commutative semigroup wrapped in `RevBinaryTernary A` is `IsTernaryCommutative`. -/
instance instIsTernaryCommutativeRevBinaryTernary {A : Type*} [CommSemigroup A] :
    IsTernaryCommutative (RevBinaryTernary A) where
  br_perm σ x := by
    apply RevBinaryTernary.ext
    rcases perm_fin3_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp only [RevBinaryTernary.val_br, h0, h1, h2]
    all_goals ac_rfl

section CommutativeVanishing
variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Ternar A] {ω : ℂ}

theorem omegaCommutator_eq_zero_of_isCyclicTernaryCommutative [IsCyclicTernaryCommutative A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) : omegaCommutator ω s u v = 0 := by
  rw [omegaCommutator_apply, ← IsCyclicTernaryCommutative.br_cyclic_comm s u v,
    ← IsCyclicTernaryCommutative.br_cyclic_comm_two s u v,
    ← IsCyclicTernaryCommutative.br_cyclic_comm s v u,
    ← IsCyclicTernaryCommutative.br_cyclic_comm_two s v u]
  have h : (1 + ω + star ω) • (Ternar.br s u v + Ternar.br s v u) = 0 := by
    rw [one_add_cubeRoot_add_star hω, zero_smul]
  rw [← h]; module

theorem omegaCommutator_eq_zero_of_isTernaryCommutative [IsTernaryCommutative A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) : omegaCommutator ω s u v = 0 :=
  omegaCommutator_eq_zero_of_isCyclicTernaryCommutative hω s u v

theorem omegaCommutator_eq_of_isLeftTernaryCommutative [IsLeftTernaryCommutative A]
    (ω : ℂ) (s u v : A) : omegaCommutator ω s u v =
      (1 + star ω) • Ternar.br s u v + (1 + ω) • Ternar.br u v s +
        (ω + star ω) • Ternar.br v s u := by
  rw [omegaCommutator_apply, IsLeftTernaryCommutative.br_left_comm u s v,
    IsLeftTernaryCommutative.br_left_comm v u s, IsLeftTernaryCommutative.br_left_comm s v u]
  module

theorem omegaCommutator_eq_neg_truncatedOmegaCommutator [IsLeftTernaryCommutative A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    omegaCommutator ω s u v = -truncatedOmegaCommutator ω s u v := by
  rw [omegaCommutator_eq_of_isLeftTernaryCommutative, truncatedOmegaCommutator_apply]
  have h1 : 1 + star ω = -ω := by linear_combination one_add_cubeRoot_add_star hω
  have h2 : 1 + ω = -star ω := by linear_combination one_add_cubeRoot_add_star hω
  rw [h1, h2, cubeRoot_add_star_eq_neg_one hω]; module

theorem truncatedOmegaCommutator_eq_neg_omegaCommutator [IsLeftTernaryCommutative A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    truncatedOmegaCommutator ω s u v = -omegaCommutator ω s u v := by
  rw [omegaCommutator_eq_neg_truncatedOmegaCommutator hω, neg_neg]

theorem truncatedOmegaCommutator_omega_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    truncatedOmegaCommutator ω s u v = ω • truncatedOmegaCommutator ω u v s := by
  rw [truncatedOmegaCommutator_apply, truncatedOmegaCommutator_apply]
  simp only [smul_add, smul_smul, cubeRoot_mul_star hω, ← pow_two,
    ← star_cubeRoot_eq_sq hω, one_smul]; abel

theorem truncatedOmegaCommutator_omega_conj_symm (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    truncatedOmegaCommutator ω s u v = star ω • truncatedOmegaCommutator ω v s u := by
  rw [truncatedOmegaCommutator_omega_symm hω s u v, truncatedOmegaCommutator_omega_symm hω u v s,
    smul_smul, ← pow_two, ← star_cubeRoot_eq_sq hω]
end CommutativeVanishing

/-! ### Section 5: `GA(1, 5)` Identity and Ternary `ω`-Lie Algebras -/

section GA15Engine

private def cubePow (ω : ℂ) : Fin 3 → ℂ | 0 => 1 | 1 => ω | 2 => star ω
private def addMod3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def negMod3 (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem cubePow_addMod3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b : Fin 3) :
    cubePow ω (addMod3 a b) = cubePow ω a * cubePow ω b := by
  fin_cases a <;> fin_cases b <;> dsimp [cubePow, addMod3]
  all_goals first
    | exact (one_mul _).symm | exact (mul_one _).symm
    | exact (cubeRoot_mul_star hω).symm | exact (star_mul_cubeRoot hω).symm
    | exact (star_cubeRoot_eq_sq hω).trans (pow_two ω)
    | exact (star_cubeRoot_sq hω).symm.trans (pow_two (star ω))

private theorem star_cubePow (ω : ℂ) (a : Fin 3) :
    star (cubePow ω a) = cubePow ω (negMod3 a) := by fin_cases a <;> simp [cubePow, negMod3]

private def s3Fin5 : Fin 6 → Fin 5 × Fin 5 × Fin 5
  | 0 => (0, 1, 2) | 1 => (1, 2, 0) | 2 => (2, 0, 1)
  | 3 => (2, 1, 0) | 4 => (1, 0, 2) | 5 => (0, 2, 1)
private def s3Exp : Fin 6 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 2 | 5 => 1
private def outerPos : Fin 6 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2
private def outerExp : Fin 6 → Fin 3 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0
private def outerXY : Fin 6 → Fin 5 × Fin 5
  | 0 => (3, 4) | 1 => (4, 3) | 2 => (3, 4) | 3 => (4, 3) | 4 => (3, 4) | 5 => (4, 3)
private def totExp (conj : Bool) (i j : Fin 6) : Fin 3 :=
  addMod3 (outerExp i) (if conj && outerPos i == 1 then negMod3 (s3Exp j) else s3Exp j)

private def termTuple (kind : Bool) (i j : Fin 6) : Fin 5 → Fin 5 :=
  let (a, b, c) := s3Fin5 j; let (x, y) := outerXY i
  match outerPos i with
  | 0 => ![a, b, c, x, y]
  | 1 => if kind then ![x, c, b, a, y] else ![x, a, b, c, y]
  | 2 => ![x, y, a, b, c]

private def ga15Action (bk : Fin 5 × Fin 4) (i : Fin 5) : Fin 5 :=
  let m : ℕ := match bk.2 with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 2
  ⟨(bk.1.val + m * i.val) % 5, Nat.mod_lt _ (by decide)⟩

private def cosetRep : Fin 6 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 3, 4] | 1 => ![0, 1, 2, 4, 3] | 2 => ![0, 1, 3, 2, 4]
  | 3 => ![0, 1, 3, 4, 2] | 4 => ![0, 1, 4, 2, 3] | 5 => ![0, 1, 4, 3, 2]

private def cosetShift20 (kind : Bool) (ij : Fin 6 × Fin 6) : Fin 5 × Fin 4 :=
  let f := termTuple kind ij.1 ij.2; let d := ((f 1).val + 5 - (f 0).val) % 5
  (f 0, if d = 3 then 1 else if d = 4 then 2 else if d = 2 then 3 else 0)

private def cosetIdx (kind : Bool) (ij : Fin 6 × Fin 6) : Fin 6 :=
  let h := cosetShift20 kind ij; let f := termTuple kind ij.1 ij.2
  let mInv : ℕ := match h.2 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3
  let p2 : Fin 5 := ⟨(mInv * ((f 2).val + 5 - h.1.val)) % 5, Nat.mod_lt _ (by decide)⟩
  let p3 : Fin 5 := ⟨(mInv * ((f 3).val + 5 - h.1.val)) % 5, Nat.mod_lt _ (by decide)⟩
  if p2 = 2 ∧ p3 = 3 then 0 else if p2 = 2 ∧ p3 = 4 then 1
  else if p2 = 3 ∧ p3 = 2 then 2 else if p2 = 3 ∧ p3 = 4 then 3
  else if p2 = 4 ∧ p3 = 2 then 4 else 5

private theorem termTuple_eq_ga15_coset (kind : Bool) (ij : Fin 6 × Fin 6) (t : Fin 5) :
    termTuple kind ij.1 ij.2 t =
      ga15Action (cosetShift20 kind ij) (cosetRep (cosetIdx kind ij) t) := by
  cases kind <;> (revert ij t; decide)

private def ga15Mul (g h : Fin 5 × Fin 4) : Fin 5 × Fin 4 :=
  (ga15Action g h.1, ⟨(g.2.val + h.2.val) % 4, Nat.mod_lt _ (by decide)⟩)

private theorem ga15Action_comp (g h : Fin 5 × Fin 4) (t : Fin 5) :
    ga15Action g (ga15Action h t) = ga15Action (ga15Mul g h) t := by
  rcases g with ⟨b₁, k₁⟩; rcases h with ⟨b₂, k₂⟩
  fin_cases k₁ <;> fin_cases k₂ <;> (ext; dsimp [ga15Action, ga15Mul]; omega)

private def ga15MulRightEquiv (h : Fin 5 × Fin 4) : (Fin 5 × Fin 4) ≃ (Fin 5 × Fin 4) where
  toFun g := ga15Mul g h
  invFun g' :=
    let k : Fin 4 := ⟨(g'.2.val + 4 - h.2.val) % 4, Nat.mod_lt _ (by decide)⟩
    let m : ℕ := match k with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 2
    (⟨(g'.1.val + 5 - (m * h.1.val) % 5) % 5, Nat.mod_lt _ (by decide)⟩, k)
  left_inv := fun ⟨b, k⟩ ↦ by
    rcases h with ⟨hb, hk⟩
    fin_cases k <;> fin_cases hk <;> (ext <;> dsimp [ga15Mul, ga15Action]; omega)
  right_inv := fun ⟨b, k⟩ ↦ by
    rcases h with ⟨hb, hk⟩
    fin_cases k <;> fin_cases hk <;> (ext <;> dsimp [ga15Mul, ga15Action]; omega)

private def allFin6Pairs : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun i ↦ (List.finRange 6).map fun j ↦ (i, j)

private def bijMap (kind conj : Bool) (ij : Fin 6 × Fin 6) : Fin 6 × Bool × Fin 3 :=
  let r := cosetIdx kind ij; let e := totExp conj ij.1 ij.2
  let p := allFin6Pairs.find? fun xy ↦ cosetIdx kind xy == r && totExp conj xy.1 xy.2 == e
  (r, p != some ij, e)

private def bijEquiv (kind conj : Bool) : (Fin 6 × Fin 6) ≃ (Fin 6 × Bool × Fin 3) where
  toFun := bijMap kind conj
  invFun rbe := (allFin6Pairs.find? fun ij ↦ bijMap kind conj ij == rbe).getD (0, 0)
  left_inv ij := by cases kind <;> cases conj <;> (revert ij; decide)
  right_inv rbe := by cases kind <;> cases conj <;> (revert rbe; decide)

private theorem bijEquiv_symm_props (kind conj : Bool) (rbe : Fin 6 × Bool × Fin 3) :
    cosetIdx kind ((bijEquiv kind conj).symm rbe) = rbe.1 ∧
      totExp conj ((bijEquiv kind conj).symm rbe).1 ((bijEquiv kind conj).symm rbe).2 =
        rbe.2.2 := by
  cases kind <;> cases conj <;> (revert rbe; decide)

private def outerSlot {A : Type*} [Ternar A] (i : Fin 6) (s : A) (u : Fin 5 → A) : A :=
  let (x, y) := outerXY i
  match outerPos i with
  | 0 => Ternar.br s (u x) (u y) | 1 => Ternar.br (u x) s (u y) | 2 => Ternar.br (u x) (u y) s

private theorem ga15Sum_eq_zero_of_assoc {A : Type*} [AddCommGroup A] [Module ℂ A]
    [TernaryAlgebra A] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (kind : Bool)
    (hmid : ∀ s u v x y : A,
      (if kind then Ternar.br s (Ternar.br x v u) y else Ternar.br s (Ternar.br u v x) y) =
        Ternar.br (Ternar.br s u v) x y)
    (hright : ∀ s u v x y : A,
      Ternar.br s u (Ternar.br v x y) = Ternar.br (Ternar.br s u v) x y)
    (v : Fin 5 → A) : ga15Sum (omegaCommutator ω) (v 0) (v 1) (v 2) (v 3) (v 4) = 0 := by
  have hinner : ∀ u : Fin 5 → A, omegaCommutator ω (u 0) (u 1) (u 2) = ∑ j : Fin 6,
      cubePow ω (s3Exp j) • Ternar.br (u (s3Fin5 j).1) (u (s3Fin5 j).2.1) (u (s3Fin5 j).2.2) :=
    fun u ↦ by rw [Fin.sum_univ_six, omegaCommutator_apply]; simp [cubePow, s3Exp, s3Fin5]
  have houter : ∀ s (u : Fin 5 → A), omegaCommutator ω s (u 3) (u 4) =
      ∑ i : Fin 6, cubePow ω (outerExp i) • outerSlot i s u := fun s u ↦ by
    rw [Fin.sum_univ_six, omegaCommutator_apply]
    simp only [cubePow, outerExp, outerSlot, outerXY, outerPos, one_smul]; abel
  have hbl : ∀ (f : Fin 6 → A) a b, Ternar.br (∑ j, f j) a b = ∑ j, Ternar.br (f j) a b :=
    fun f a b ↦ by simp only [Fin.sum_univ_six, TernaryAlgebra.mul_add_left]
  have hbm : ∀ a (f : Fin 6 → A) b, Ternar.br a (∑ j, f j) b = ∑ j, Ternar.br a (f j) b :=
    fun a f b ↦ by simp only [Fin.sum_univ_six, TernaryAlgebra.mul_add_mid]
  have hbr : ∀ a b (f : Fin 6 → A), Ternar.br a b (∑ j, f j) = ∑ j, Ternar.br a b (f j) :=
    fun a b f ↦ by simp only [Fin.sum_univ_six, TernaryAlgebra.mul_add_right]
  have hsmul : ∃ conj : Bool, ∀ (a : Fin 3) (u w z : A),
      Ternar.br (cubePow ω a • u) w z = cubePow ω a • Ternar.br u w z ∧
      Ternar.br u (cubePow ω a • w) z =
        cubePow ω (if conj then negMod3 a else a) • Ternar.br u w z ∧
      Ternar.br u w (cubePow ω a • z) = cubePow ω a • Ternar.br u w z := by
    rcases TernaryAlgebra.linear_or_conjLinear (A := A) with hlin | hconj
    · obtain ⟨hl, hm, hr⟩ := (isComplexTrilinear_iff _).mp hlin
      exact ⟨false, fun a u w z ↦ ⟨hl _ _ _ _, hm _ _ _ _, hr _ _ _ _⟩⟩
    · obtain ⟨hl, hm, hr⟩ := (isConjLinearTernary_iff _).mp hconj
      exact ⟨true, fun a u w z ↦ ⟨hl _ _ _ _, by rw [hm, star_cubePow]; rfl, hr _ _ _ _⟩⟩
  obtain ⟨conj, hsm⟩ := hsmul
  have hl := fun a u w z ↦ (hsm a u w z).1
  have hm := fun a u w z ↦ (hsm a u w z).2.1
  have hr := fun a u w z ↦ (hsm a u w z).2.2
  let leftBr : (Fin 5 → A) → A := fun w ↦ Ternar.br (Ternar.br (w 0) (w 1) (w 2)) (w 3) (w 4)
  have hdouble : ∀ u : Fin 5 → A,
      omegaCommutator ω (omegaCommutator ω (u 0) (u 1) (u 2)) (u 3) (u 4) =
        ∑ ij : Fin 6 × Fin 6, cubePow ω (totExp conj ij.1 ij.2) •
          leftBr (fun t ↦ u (termTuple kind ij.1 ij.2 t)) := fun u ↦ by
    rw [houter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hinner]
    cases kind
    · have hm0 : ∀ s a b c y : A,
          Ternar.br s (Ternar.br a b c) y = Ternar.br (Ternar.br s a b) c y := hmid
      fin_cases i <;> cases conj <;>
      · simp only [outerSlot, outerXY, outerPos, hbl, hbm, hbr, hl, hm, hr, hm0, hright,
          Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← cubePow_addMod3 hω]; rfl
    · have hm1 : ∀ s a b c y : A,
          Ternar.br s (Ternar.br c b a) y = Ternar.br (Ternar.br s a b) c y := hmid
      fin_cases i <;> cases conj <;>
      · simp only [outerSlot, outerXY, outerPos, hbl, hbm, hbr, hl, hm, hr, hm1, hright,
          Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← cubePow_addMod3 hω]; rfl
  have hga : ga15Sum (omegaCommutator ω) (v 0) (v 1) (v 2) (v 3) (v 4) =
      ∑ g : Fin 5 × Fin 4, omegaCommutator ω (omegaCommutator ω (v (ga15Action g 0))
        (v (ga15Action g 1)) (v (ga15Action g 2))) (v (ga15Action g 3)) (v (ga15Action g 4)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_five]
    simp only [Fin.sum_univ_four, ga15Sum_apply, ga15FourSum_apply]; rfl
  rw [hga]
  have hexp : ∀ g : Fin 5 × Fin 4,
      omegaCommutator ω (omegaCommutator ω (v (ga15Action g 0)) (v (ga15Action g 1))
        (v (ga15Action g 2))) (v (ga15Action g 3)) (v (ga15Action g 4)) =
      ∑ ij : Fin 6 × Fin 6, cubePow ω (totExp conj ij.1 ij.2) •
        leftBr (fun t ↦ v (ga15Action (ga15Mul g (cosetShift20 kind ij))
          (cosetRep (cosetIdx kind ij) t))) := fun g ↦ by
    rw [hdouble (fun t ↦ v (ga15Action g t))]
    exact Finset.sum_congr rfl fun ij _ ↦ by
      have hw : (fun t ↦ v (ga15Action g (termTuple kind ij.1 ij.2 t))) =
          fun t ↦ v (ga15Action (ga15Mul g (cosetShift20 kind ij))
            (cosetRep (cosetIdx kind ij) t)) :=
        funext fun t ↦ by rw [termTuple_eq_ga15_coset, ga15Action_comp]
      rw [hw]
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hshift : ∀ ij : Fin 6 × Fin 6,
      (∑ g : Fin 5 × Fin 4, cubePow ω (totExp conj ij.1 ij.2) •
        leftBr (fun t ↦ v (ga15Action (ga15Mul g (cosetShift20 kind ij))
          (cosetRep (cosetIdx kind ij) t)))) =
      ∑ g : Fin 5 × Fin 4, cubePow ω (totExp conj ij.1 ij.2) •
        leftBr (fun t ↦ v (ga15Action g (cosetRep (cosetIdx kind ij) t))) :=
    fun ij ↦ Fintype.sum_equiv (ga15MulRightEquiv (cosetShift20 kind ij)) _ _ fun _ ↦ rfl
  simp_rw [hshift]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [← (bijEquiv kind conj).symm.sum_comp]
  have hbij : ∀ rbe : Fin 6 × Bool × Fin 3,
      (let ij := (bijEquiv kind conj).symm rbe
       cubePow ω (totExp conj ij.1 ij.2) •
         leftBr (fun t ↦ v (ga15Action g (cosetRep (cosetIdx kind ij) t)))) =
      cubePow ω rbe.2.2 • leftBr (fun t ↦ v (ga15Action g (cosetRep rbe.1 t))) := fun rbe ↦ by
    obtain ⟨h1, h2⟩ := bijEquiv_symm_props kind conj rbe
    dsimp only; rw [h1, h2]
  simp_rw [hbij]; rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [Fin.sum_univ_three]
  simpa [cubePow, add_smul, one_smul] using
    congrArg (· • leftBr (fun t ↦ v (ga15Action g (cosetRep r t))))
      (one_add_cubeRoot_add_star hω)
end GA15Engine

section TheoremOneAndConstructors
variable {ω : ℂ} {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- On any `TernaryAlgebra` (both `ℂ`-linear and conjugate-linear) associative of the first kind,
`omegaCommutator ω` satisfies the 20-term `GA(1, 5)`-identity. -/
theorem ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc [TernaryAlgebra A]
    [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3) (u v w x y : A) :
    ga15Sum (omegaCommutator ω) u v w x y = 0 :=
  ga15Sum_eq_zero_of_assoc hω false (fun s a b c d ↦ (IsFirstKindAssoc.br_assoc_mid s a b c d).symm)
    (fun s a b c d ↦ (IsFirstKindAssoc.br_assoc_right s a b c d).symm) ![u, v, w, x, y]

/-- On any `TernaryAlgebra` (both `ℂ`-linear and conjugate-linear) associative of the second kind,
`omegaCommutator ω` satisfies the 20-term `GA(1, 5)`-identity. -/
theorem ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc [TernaryAlgebra A]
    [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) (u v w x y : A) :
    ga15Sum (omegaCommutator ω) u v w x y = 0 :=
  ga15Sum_eq_zero_of_assoc hω true
    (fun s a b c d ↦ (IsSecondKindAssoc.br_assoc_left s a b c d).symm)
    (fun s a b c d ↦ (IsSecondKindAssoc.br_assoc_right s a b c d).symm) ![u, v, w, x, y]

/-- Vanishing of the first-kind `ω`- and `ω̄`-associators implies the `GA(1, 5)`-identity for
`omegaCommutator ω`. -/
theorem ga15Sum_omegaCommutator_eq_zero_of_firstKindOmegaAssoc [TernaryAlgebra A]
    (hω : IsPrimitiveRoot ω 3) (h₁ : ∀ s u v x y : A, firstKindOmegaAssoc ω s u v x y = 0)
    (h₂ : ∀ s u v x y : A, firstKindOmegaConjAssoc ω s u v x y = 0) (u v w x y : A) :
    ga15Sum (omegaCommutator ω) u v w x y = 0 := by
  have : IsFirstKindAssoc A := (isFirstKindAssoc_iff_omegaAssoc_eq_zero hω).mpr ⟨h₁, h₂⟩
  exact ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc hω u v w x y

/-- Vanishing of the second-kind `ω`- and `ω̄`-associators implies the `GA(1, 5)`-identity for
`omegaCommutator ω`. -/
theorem ga15Sum_omegaCommutator_eq_zero_of_secondKindOmegaAssoc [TernaryAlgebra A]
    (hω : IsPrimitiveRoot ω 3) (h₁ : ∀ s u v x y : A, secondKindOmegaAssoc ω s u v x y = 0)
    (h₂ : ∀ s u v x y : A, secondKindOmegaConjAssoc ω s u v x y = 0) (u v w x y : A) :
    ga15Sum (omegaCommutator ω) u v w x y = 0 := by
  have : IsSecondKindAssoc A := (isSecondKindAssoc_iff_omegaAssoc_eq_zero hω).mpr ⟨h₁, h₂⟩
  exact ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc hω u v w x y

theorem ga15Sum_truncatedOmegaCommutator_eq_ga15Sum_omegaCommutator [TernaryAlgebra A]
    [IsLeftTernaryCommutative A] (hω : IsPrimitiveRoot ω 3) (u v w x y : A) :
    ga15Sum (truncatedOmegaCommutator ω) u v w x y = ga15Sum (omegaCommutator ω) u v w x y := by
  have hdouble : ∀ a b c d e : A,
      truncatedOmegaCommutator ω (truncatedOmegaCommutator ω a b c) d e =
        omegaCommutator ω (omegaCommutator ω a b c) d e := fun a b c d e ↦ by
    rw [truncatedOmegaCommutator_eq_neg_omegaCommutator hω a b c,
      truncatedOmegaCommutator_eq_neg_omegaCommutator hω _ d e, omegaCommutator_neg_left, neg_neg]
  simp only [ga15Sum_apply, ga15FourSum_apply, hdouble]

theorem ga15Sum_truncatedOmegaCommutator_eq_zero_of_isFirstKindAssoc [TernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (u v w x y : A) : ga15Sum (truncatedOmegaCommutator ω) u v w x y = 0 := by
  rw [ga15Sum_truncatedOmegaCommutator_eq_ga15Sum_omegaCommutator hω]
  exact ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc hω u v w x y

theorem ga15Sum_truncatedOmegaCommutator_eq_zero_of_isSecondKindAssoc [TernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3)
    (u v w x y : A) : ga15Sum (truncatedOmegaCommutator ω) u v w x y = 0 := by
  rw [ga15Sum_truncatedOmegaCommutator_eq_ga15Sum_omegaCommutator hω]
  exact ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc hω u v w x y

@[instance_reducible]
private def mkTernaryOmegaLie [TernaryAlgebra A] (hω : IsPrimitiveRoot ω 3)
    (hga : ∀ u v w x y : A, ga15Sum (omegaCommutator ω) u v w x y = 0) :
    TernaryOmegaLieAlgebra ω A :=
  { br := omegaCommutator ω, isPrimitiveRoot_omega := hω
    br_add_left := omegaCommutator_add_left ω, br_add_mid := omegaCommutator_add_mid ω
    br_add_right := omegaCommutator_add_right ω
    br_real_smul_left := omegaCommutator_real_smul_left ω
    br_real_smul_mid := omegaCommutator_real_smul_mid ω
    br_real_smul_right := omegaCommutator_real_smul_right ω
    br_omega_symm := omegaCommutator_omega_symm hω
    br_omega_conj_symm := omegaCommutator_omega_conj_symm hω, ga15_identity := hga }

/-- Equips a first-kind associative `TernaryAlgebra` with `omegaCommutator ω` to form a
`TernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def ternaryOmegaLieOfFirstKindAssoc [TernaryAlgebra A] [IsFirstKindAssoc A]
    (hω : IsPrimitiveRoot ω 3) : TernaryOmegaLieAlgebra ω A :=
  mkTernaryOmegaLie hω (ga15Sum_omegaCommutator_eq_zero_of_isFirstKindAssoc hω)

/-- Equips a second-kind associative `TernaryAlgebra` with `omegaCommutator ω` to form a
`TernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def ternaryOmegaLieOfSecondKindAssoc [TernaryAlgebra A]
    [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) : TernaryOmegaLieAlgebra ω A :=
  mkTernaryOmegaLie hω (ga15Sum_omegaCommutator_eq_zero_of_isSecondKindAssoc hω)

/-- Equips a first-kind associative `ComplexTernaryAlgebra` with `omegaCommutator ω` to form a
`ComplexTernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def complexTernaryOmegaLieOfFirstKindAssoc [ComplexTernaryAlgebra A]
    [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3) : ComplexTernaryOmegaLieAlgebra ω A :=
  { toTernaryOmegaLieAlgebra := ternaryOmegaLieOfFirstKindAssoc hω
    br_smul_left := omegaCommutator_smul_left ω, br_smul_mid := omegaCommutator_smul_mid ω
    br_smul_right := omegaCommutator_smul_right ω }

/-- Equips a second-kind associative `ComplexTernaryAlgebra` with `omegaCommutator ω` to form a
`ComplexTernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def complexTernaryOmegaLieOfSecondKindAssoc [ComplexTernaryAlgebra A]
    [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) : ComplexTernaryOmegaLieAlgebra ω A :=
  { toTernaryOmegaLieAlgebra := ternaryOmegaLieOfSecondKindAssoc hω
    br_smul_left := omegaCommutator_smul_left ω, br_smul_mid := omegaCommutator_smul_mid ω
    br_smul_right := omegaCommutator_smul_right ω }

@[instance_reducible]
private def mkLeftCommComplexTernaryOmegaLie [ComplexTernaryAlgebra A]
    [IsLeftTernaryCommutative A] (hω : IsPrimitiveRoot ω 3)
    (hga : ∀ u v w x y : A, ga15Sum (truncatedOmegaCommutator ω) u v w x y = 0) :
    ComplexTernaryOmegaLieAlgebra ω A where
  br := truncatedOmegaCommutator ω
  isPrimitiveRoot_omega := hω
  br_add_left _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_add_left]; abel
  br_add_mid _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_add_mid]; abel
  br_add_right _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_add_right]; abel
  br_real_smul_left _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_real_smul_left, smul_neg]
  br_real_smul_mid _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_real_smul_mid, smul_neg]
  br_real_smul_right _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_real_smul_right, smul_neg]
  br_omega_symm := truncatedOmegaCommutator_omega_symm hω
  br_omega_conj_symm := truncatedOmegaCommutator_omega_conj_symm hω
  ga15_identity := hga
  br_smul_left _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_smul_left, smul_neg]
  br_smul_mid _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_smul_mid, smul_neg]
  br_smul_right _ _ _ _ := by simp only [truncatedOmegaCommutator_eq_neg_omegaCommutator hω,
    omegaCommutator_smul_right, smul_neg]

/-- Equips a left-commutative first-kind associative `ComplexTernaryAlgebra` with
`truncatedOmegaCommutator ω` to form a `ComplexTernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def complexTernaryOmegaLieOfLeftCommFirstKind [ComplexTernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3) :
    ComplexTernaryOmegaLieAlgebra ω A :=
  mkLeftCommComplexTernaryOmegaLie hω
    (ga15Sum_truncatedOmegaCommutator_eq_zero_of_isFirstKindAssoc hω)

/-- Equips a left-commutative second-kind associative `ComplexTernaryAlgebra` with
`truncatedOmegaCommutator ω` to form a `ComplexTernaryOmegaLieAlgebra ω A`. -/
@[instance_reducible] def complexTernaryOmegaLieOfLeftCommSecondKind [ComplexTernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) :
    ComplexTernaryOmegaLieAlgebra ω A :=
  mkLeftCommComplexTernaryOmegaLie hω
    (ga15Sum_truncatedOmegaCommutator_eq_zero_of_isSecondKindAssoc hω)

@[simp] theorem ternaryOmegaLieOfFirstKindAssoc_br [TernaryAlgebra A] [IsFirstKindAssoc A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (ternaryOmegaLieOfFirstKindAssoc (A := A) hω).br s u v = omegaCommutator ω s u v := by rfl
@[simp] theorem ternaryOmegaLieOfSecondKindAssoc_br [TernaryAlgebra A] [IsSecondKindAssoc A]
    (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (ternaryOmegaLieOfSecondKindAssoc (A := A) hω).br s u v = omegaCommutator ω s u v := by rfl
/-- Evaluation of the bracket on `complexTernaryOmegaLieOfFirstKindAssoc`. -/
theorem complexTernaryOmegaLieOfFirstKindAssoc_br [ComplexTernaryAlgebra A]
    [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (complexTernaryOmegaLieOfFirstKindAssoc (A := A) hω).br s u v =
      omegaCommutator ω s u v := by rfl

/-- Evaluation of the bracket on `complexTernaryOmegaLieOfSecondKindAssoc`. -/
theorem complexTernaryOmegaLieOfSecondKindAssoc_br [ComplexTernaryAlgebra A]
    [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (complexTernaryOmegaLieOfSecondKindAssoc (A := A) hω).br s u v =
      omegaCommutator ω s u v := by rfl
@[simp] theorem complexTernaryOmegaLieOfLeftCommFirstKind_br [ComplexTernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsFirstKindAssoc A] (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (complexTernaryOmegaLieOfLeftCommFirstKind (A := A) hω).br s u v =
      truncatedOmegaCommutator ω s u v := by rfl
@[simp] theorem complexTernaryOmegaLieOfLeftCommSecondKind_br [ComplexTernaryAlgebra A]
    [IsLeftTernaryCommutative A] [IsSecondKindAssoc A] (hω : IsPrimitiveRoot ω 3) (s u v : A) :
    (complexTernaryOmegaLieOfLeftCommSecondKind (A := A) hω).br s u v =
      truncatedOmegaCommutator ω s u v := by rfl

/-- Non-`ℂ`-linear `TernaryOmegaLieAlgebra` on `(ℂ, complexConjMul)` via second-kind
associativity. -/
@[instance_reducible] noncomputable def complexConjTernaryOmegaLie :
    TernaryOmegaLieAlgebra stdCubeRoot ℂ :=
  @ternaryOmegaLieOfSecondKindAssoc stdCubeRoot ℂ _ _
    (@instTernaryAlgebraOfConjLinear ℂ _ _ complexConjTernaryAlgebra)
    (@IsSecondKindAssoc.mk ℂ complexConjTernaryAlgebra.toTernar
      complexConjSemiheap.br_assoc_left complexConjSemiheap.br_assoc_right)
    isPrimitiveRoot_stdCubeRoot
end TheoremOneAndConstructors

end Papers.arxiv_2510_23433
