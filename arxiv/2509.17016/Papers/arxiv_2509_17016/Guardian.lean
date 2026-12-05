module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Guardian Maps and Guardian Representations

This module formalizes the foundational theory of continuous-time guardian maps and guardian
representations from Bar-Shalom, Ovseevich, and Margaliot, *Guardian maps for continuous-time
systems: A Lie-algebraic approach* (`arXiv:2509.17016`), building on `Matrix.IsHurwitzStable`,
`Matrix.kroneckerSum`, and Schur unitary triangularization.

## Main declarations

* `IsStrongGuardianMap`, `IsWeakGuardianMap`, `isStrongGuardianMap_det_mul`: strong and weak
  continuous-time guardian maps for Hurwitz stability and promotion of weak guardian maps by
  multiplication with `Matrix.det`.
* `IsLieAlgebraRep`, `IsGuardianRep`, `IsLieAlgebraRep.toLieHom`, `lieHomEquivIsLieAlgebraRep`:
  Lie algebra representations `gl(n, ℝ) → gl(ι, ℝ)`, equivalence with bundled `→ₗ⁅ℝ⁆`
  homomorphisms, and guardian representations.
* `kroneckerSumSelf`, `kroneckerSumSelfFin`, `kroneckerSumSelf_isLieAlgebraRep`,
  `charpoly_kroneckerSum_eq_prod`, `roots_charpoly_kroneckerSum_real`,
  `aeval_charpoly_kroneckerSum_eq_zero_iff`, `det_kroneckerSumSelf_isStrongGuardianMap`,
  `kroneckerSumSelf_isGuardianRep`: the Kronecker sum representation `A ↦ A ⊕ A`, its Schur
  spectral theorem, and verification that `kroneckerSumSelf` is a guardian representation.
* `simGuardianRepOfGL`, `simGuardianRep`, `simGuardianRepOfIsUnit`,
  `contragradientGuardianRep`, `IsGuardianRep.sim`, `IsGuardianRep.contragradient`:
  preservation of guardian representations under similarity and contragradient duality.
* `hurwitzWitness2`, `imagWitness2`, `hurwitzWitness3`, `imagWitness3`: concrete non-degenerate
  `2 × 2` and `3 × 3` matrices witnessing both clauses of the guardian map conditions.

## Source correspondence

- `\eqref{eq:defn}`: `IsStrongGuardianMap`.
- `\eqref{eq:defm}` and line 243: `IsWeakGuardianMap`, `isStrongGuardianMap_det_mul`.
- `\eqref{eq:lie_bracket}`, `\eqref{eq:def_rep}`, `Definition \ref{def:guar_rep}`:
  `IsLieAlgebraRep`, `IsGuardianRep`, `lieHomEquivIsLieAlgebraRep`.
- `Example \ref{exa:kron_sum_is_repres}` and spectral formula for `A ⊕ A`:
  `kroneckerSumSelf`, `kroneckerSumSelf_isLieAlgebraRep`, `charpoly_kroneckerSum_eq_prod`,
  `roots_charpoly_kroneckerSum_real`, `det_kroneckerSumSelf_isStrongGuardianMap`,
  `kroneckerSumSelf_isGuardianRep`.
- `Proposition \ref{prop:2}`: `simGuardianRep`, `IsGuardianRep.sim`,
  `contragradientGuardianRep`, `IsGuardianRep.contragradient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17016

open Polynomial
open scoped Kronecker Matrix

/-! ### 1. Guardian maps -/

section GuardianMaps

/-- A scalar map `f : Matrix (Fin n) (Fin n) ℝ → ℝ` is a **strong guardian map** for
continuous-time Hurwitz stability if `f A ≠ 0` whenever `A` is Hurwitz stable and `f A = 0`
whenever `A` has an eigenvalue on the imaginary axis (`z.re = 0`). -/
def IsStrongGuardianMap {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  (∀ A, A.IsHurwitzStable → f A ≠ 0) ∧
    (∀ A, (∃ z : ℂ, aeval z A.charpoly = 0 ∧ z.re = 0) → f A = 0)

/-- Definitional unfolding of `IsStrongGuardianMap`. -/
theorem isStrongGuardianMap_def {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    IsStrongGuardianMap f =
      ((∀ A, A.IsHurwitzStable → f A ≠ 0) ∧
        (∀ A, (∃ z : ℂ, aeval z A.charpoly = 0 ∧ z.re = 0) → f A = 0)) := by rfl

/-- Characterization of `IsStrongGuardianMap`. -/
@[grind =]
theorem isStrongGuardianMap_iff {n : ℕ} {f : Matrix (Fin n) (Fin n) ℝ → ℝ} :
    IsStrongGuardianMap f ↔
      (∀ A, A.IsHurwitzStable → f A ≠ 0) ∧
        (∀ A, (∃ z : ℂ, aeval z A.charpoly = 0 ∧ z.re = 0) → f A = 0) := by rfl

/-- A scalar map `g : Matrix (Fin n) (Fin n) ℝ → ℝ` is a **weak guardian map** for
continuous-time Hurwitz stability if `g A ≠ 0` whenever `A` is Hurwitz stable and `g A = 0`
whenever `A` has a nonzero purely imaginary eigenvalue `i * β` (`β ≠ 0`). -/
def IsWeakGuardianMap {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ → ℝ) : Prop :=
  (∀ A, A.IsHurwitzStable → g A ≠ 0) ∧
    (∀ A, (∃ β : ℝ, β ≠ 0 ∧ aeval (Complex.I * β) A.charpoly = 0) → g A = 0)

/-- Definitional unfolding of `IsWeakGuardianMap`. -/
theorem isWeakGuardianMap_def {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    IsWeakGuardianMap g =
      ((∀ A, A.IsHurwitzStable → g A ≠ 0) ∧
        (∀ A, (∃ β : ℝ, β ≠ 0 ∧ aeval (Complex.I * β) A.charpoly = 0) → g A = 0)) := by rfl

/-- Characterization of `IsWeakGuardianMap`. -/
@[grind =]
theorem isWeakGuardianMap_iff {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ → ℝ} :
    IsWeakGuardianMap g ↔
      (∀ A, A.IsHurwitzStable → g A ≠ 0) ∧
        (∀ A, (∃ β : ℝ, β ≠ 0 ∧ aeval (Complex.I * β) A.charpoly = 0) → g A = 0) := by rfl

/-- Every strong guardian map is a weak guardian map. -/
theorem IsStrongGuardianMap.isWeakGuardianMap {n : ℕ} {f : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : IsStrongGuardianMap f) : IsWeakGuardianMap f := by
  refine ⟨hf.1, fun A ⟨β, _, hβ⟩ ↦ hf.2 A ⟨Complex.I * β, hβ, ?_⟩⟩
  simp

/-- Scaling a strong guardian map by a nonzero scalar preserves `IsStrongGuardianMap`. -/
theorem IsStrongGuardianMap.const_mul {n : ℕ} {f : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hf : IsStrongGuardianMap f) {c : ℝ} (hc : c ≠ 0) :
    IsStrongGuardianMap (fun A ↦ c * f A) := by
  refine ⟨fun A hA ↦ mul_ne_zero hc (hf.1 A hA), fun A hzero ↦ ?_⟩
  dsimp only
  rw [hf.2 A hzero, mul_zero]

/-- Scaling a weak guardian map by a nonzero scalar preserves `IsWeakGuardianMap`. -/
theorem IsWeakGuardianMap.const_mul {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hg : IsWeakGuardianMap g) {c : ℝ} (hc : c ≠ 0) :
    IsWeakGuardianMap (fun A ↦ c * g A) := by
  refine ⟨fun A hA ↦ mul_ne_zero hc (hg.1 A hA), fun A himag ↦ ?_⟩
  dsimp only
  rw [hg.2 A himag, mul_zero]

private lemma aeval_zero_charpoly_iff_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    aeval (0 : ℂ) A.charpoly = 0 ↔ A.det = 0 := by
  have h0 : aeval (0 : ℂ) A.charpoly = algebraMap ℝ ℂ (A.charpoly.eval 0) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rw [h0, FaithfulSMul.algebraMap_eq_zero_iff, Matrix.eval_charpoly]
  have hneg : Matrix.scalar ι (0 : ℝ) - A = -A := by
    ext i j; simp
  rw [hneg, Matrix.det_neg, mul_eq_zero]
  simp

/-- Multiplying a weak guardian map `g` by `Matrix.det` yields a strong guardian map
`A ↦ A.det * g A`. -/
theorem isStrongGuardianMap_det_mul {n : ℕ} {g : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hg : IsWeakGuardianMap g) : IsStrongGuardianMap (fun A ↦ A.det * g A) := by
  refine ⟨fun A hA ↦ ?_, fun A ⟨z, hz, hzre⟩ ↦ ?_⟩
  · have hdet : A.det ≠ 0 := by
      intro h0
      have h0_eig : aeval (0 : ℂ) A.charpoly = 0 := (aeval_zero_charpoly_iff_det_eq_zero A).2 h0
      rw [Matrix.isHurwitzStable_iff] at hA
      have hlt := hA 0 h0_eig
      simp at hlt
    exact mul_ne_zero hdet (hg.1 A hA)
  · dsimp only
    by_cases hzim : z.im = 0
    · have hz0 : z = 0 := Complex.ext hzre hzim
      rw [hz0, aeval_zero_charpoly_iff_det_eq_zero] at hz
      rw [hz, zero_mul]
    · have hz_eq : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hzre]
      rw [hz_eq] at hz
      rw [hg.2 A ⟨z.im, hzim, hz⟩, mul_zero]

end GuardianMaps

/-! ### 2. Lie algebra representations and guardian representations -/

section GuardianReps

/-- A real linear map `ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ` is a **Lie algebra
representation** if it preserves the matrix commutator `A * B - B * A`. -/
def IsLieAlgebraRep {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) : Prop :=
  ∀ A B, ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A

/-- Definitional unfolding of `IsLieAlgebraRep`. -/
theorem isLieAlgebraRep_def {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) :
    IsLieAlgebraRep ρ = (∀ A B, ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A) := by rfl

/-- Characterization of `IsLieAlgebraRep`. -/
@[grind =]
theorem isLieAlgebraRep_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} :
    IsLieAlgebraRep ρ ↔ ∀ A B, ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A := by rfl

/-- A real linear map `ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ` is a **guardian
representation** if it is a Lie algebra representation and `A ↦ (ρ A).det` is either a strong or
a weak guardian map. -/
def IsGuardianRep {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) : Prop :=
  IsLieAlgebraRep ρ ∧
    (IsStrongGuardianMap (fun A ↦ (ρ A).det) ∨ IsWeakGuardianMap (fun A ↦ (ρ A).det))

/-- Definitional unfolding of `IsGuardianRep`. -/
theorem isGuardianRep_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) :
    IsGuardianRep ρ =
      (IsLieAlgebraRep ρ ∧
        (IsStrongGuardianMap (fun A ↦ (ρ A).det) ∨ IsWeakGuardianMap (fun A ↦ (ρ A).det))) := by
  rfl

/-- Characterization of `IsGuardianRep`. -/
@[grind =]
theorem isGuardianRep_iff {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} :
    IsGuardianRep ρ ↔
      IsLieAlgebraRep ρ ∧
        (IsStrongGuardianMap (fun A ↦ (ρ A).det) ∨ IsWeakGuardianMap (fun A ↦ (ρ A).det)) := by
  rfl

/-- Construct `IsGuardianRep` from a Lie algebra representation whose determinant is a strong
guardian map. -/
theorem IsGuardianRep.of_strong {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ}
    (hrep : IsLieAlgebraRep ρ) (hguard : IsStrongGuardianMap (fun A ↦ (ρ A).det)) :
    IsGuardianRep ρ :=
  ⟨hrep, Or.inl hguard⟩

/-- Construct `IsGuardianRep` from a Lie algebra representation whose determinant is a weak
guardian map. -/
theorem IsGuardianRep.of_weak {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ}
    (hrep : IsLieAlgebraRep ρ) (hguard : IsWeakGuardianMap (fun A ↦ (ρ A).det)) :
    IsGuardianRep ρ :=
  ⟨hrep, Or.inr hguard⟩

section LieHomBridge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Promote a linear map satisfying `IsLieAlgebraRep` to a bundled Lie algebra homomorphism
`Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ`. -/
@[expose] def IsLieAlgebraRep.toLieHom {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hρ : IsLieAlgebraRep ρ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ :=
  { ρ with map_lie' := fun {A B} ↦ (isLieAlgebraRep_iff.1 hρ) A B }

/-- Applying `IsLieAlgebraRep.toLieHom` agrees with applying `ρ`. -/
@[simp, grind =]
theorem toLieHom_apply {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hρ : IsLieAlgebraRep ρ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    hρ.toLieHom ρ A = ρ A := rfl

/-- The underlying `ℝ`-linear map of a bundled Lie algebra homomorphism
`Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ` satisfies `IsLieAlgebraRep`. -/
theorem isLieAlgebraRep_of_lieHom {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ) :
    IsLieAlgebraRep (φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) :=
  fun A B ↦ by simpa [LieRing.of_associative_ring_bracket] using φ.map_lie A B

/-- Equivalence between bundled Lie algebra homomorphisms
`Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ` and `ℝ`-linear maps satisfying `IsLieAlgebraRep`. -/
@[expose] def lieHomEquivIsLieAlgebraRep (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ) ≃
      { ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ // IsLieAlgebraRep ρ } where
  toFun φ := ⟨(φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ), isLieAlgebraRep_of_lieHom φ⟩
  invFun ρ := ρ.2.toLieHom ρ.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- An `ℝ`-linear map satisfies `IsLieAlgebraRep` if and only if it underlies a bundled Lie
algebra homomorphism `Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ`. -/
theorem isLieAlgebraRep_iff_exists_lieHom {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) :
    IsLieAlgebraRep ρ ↔
      ∃ φ : Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℝ, (φ : _ →ₗ[ℝ] _) = ρ := by
  constructor
  · intro hρ
    exact ⟨hρ.toLieHom ρ, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact isLieAlgebraRep_of_lieHom φ

end LieHomBridge

end GuardianReps

/-! ### 3. Kronecker sum representation and spectral theorem -/

section KroneckerSumRep

/-- The Kronecker sum self-representation `A ↦ A.kroneckerSum A` (`A ⊗ₖ 1 + 1 ⊗ₖ A`) as an
`ℝ`-linear map `Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ`. -/
@[expose] def kroneckerSumSelf (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ where
  toFun A := A.kroneckerSum A
  map_add' A B := (Matrix.kroneckerSum_add_kroneckerSum A B A B).symm
  map_smul' c A := (Matrix.smul_kroneckerSum c A A).symm

/-- Definitional unfolding of `kroneckerSumSelf`. -/
theorem kroneckerSumSelf_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerSumSelf n A = A.kroneckerSum A := by rfl

/-- Evaluation of `kroneckerSumSelf`. -/
@[simp, grind =]
theorem kroneckerSumSelf_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerSumSelf n A = A.kroneckerSum A := by rfl

/-- The Kronecker sum self-map `A ↦ A ⊕ A` is a Lie algebra representation. -/
theorem kroneckerSumSelf_isLieAlgebraRep (n : ℕ) : IsLieAlgebraRep (kroneckerSumSelf n) := by
  intro A B
  simp only [kroneckerSumSelf_apply, Matrix.kroneckerSum_def]
  have hAB : (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *
      (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B) =
      (A * B) ⊗ₖ 1 + A ⊗ₖ B + B ⊗ₖ A + 1 ⊗ₖ (A * B) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, add_assoc]
  have hBA : (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ B) *
      (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) + (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) =
      (B * A) ⊗ₖ 1 + B ⊗ₖ A + A ⊗ₖ B + 1 ⊗ₖ (B * A) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, add_assoc]
  rw [hAB, hBA]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {R m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [CommRing R] [StarRing R]
    {U : Matrix m m R} {V : Matrix k k R}
    (hU : U ∈ Matrix.unitaryGroup m R) (hV : V ∈ Matrix.unitaryGroup k R) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (m × k) R := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hU, hV,
    Matrix.one_kronecker_one]

/-- Unitary conjugation of a Kronecker sum by `U ⊗ₖ V` conjugates each summand separately. -/
theorem star_kronecker_mul_kroneckerSum_mul_kronecker {R m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [CommRing R] [StarRing R]
    {U : Matrix m m R} {V : Matrix k k R}
    (hU : U ∈ Matrix.unitaryGroup m R) (hV : V ∈ Matrix.unitaryGroup k R)
    (A : Matrix m m R) (B : Matrix k k R) :
    star (U ⊗ₖ V) * A.kroneckerSum B * (U ⊗ₖ V) =
      (star U * A * U).kroneckerSum (star V * B * V) := by
  have hU_star : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hV_star : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  rw [Matrix.kroneckerSum_def, Matrix.kroneckerSum_def, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV_star,
    Matrix.mul_one, hU_star]

/-- Reindexing the Kronecker sum of two upper-triangular matrices along `toLex` yields an
upper-triangular matrix on `m ×ₗ k`. -/
theorem isUpperTriangular_reindex_toLex_kroneckerSum {R m k : Type*} [Semiring R]
    [LinearOrder m] [LinearOrder k] {TA : Matrix m m R} {TB : Matrix k k R}
    (hTA : TA.IsUpperTriangular) (hTB : TB.IsUpperTriangular) :
    ((TA.kroneckerSum TB).reindex toLex toLex).IsUpperTriangular := by
  intro x y hyx
  change y < x at hyx
  rw [Prod.Lex.lt_iff] at hyx
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, toLex_symm_eq, Matrix.kroneckerSum_apply]
  rcases hyx with h1 | ⟨h1eq, h2⟩
  · have hne1 : (ofLex x).1 ≠ (ofLex y).1 := ne_of_gt h1
    have hA0 : TA (ofLex x).1 (ofLex y).1 = 0 := hTA h1
    simp [hne1, hA0]
  · have hne2 : (ofLex x).2 ≠ (ofLex y).2 := ne_of_gt h2
    have hB0 : TB (ofLex x).2 (ofLex y).2 = 0 := hTB h2
    simp [hne2, hB0]

private lemma charpoly_conj_unitary_prod {R ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] {W : Matrix ι ι R} (hW : W ∈ Matrix.unitaryGroup ι R)
    (M : Matrix ι ι R) :
    (star W * M * W).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hW,
    Matrix.one_mul]

/-- **Schur spectral polynomial formula for `kroneckerSum`**: if `U` and `V` are unitary matrices
putting `A` and `B` into upper-triangular form `TA = star U * A * U` and `TB = star V * B * V`,
then the characteristic polynomial of `A.kroneckerSum B` is
`∏ p, (X - C (TA p.1 p.1 + TB p.2 p.2))`. -/
theorem charpoly_kroneckerSum_eq_prod {R m k : Type*} [Fintype m] [Fintype k]
    [LinearOrder m] [LinearOrder k] [CommRing R] [StarRing R]
    {A U : Matrix m m R} {B V : Matrix k k R}
    (hU : U ∈ Matrix.unitaryGroup m R) (hV : V ∈ Matrix.unitaryGroup k R)
    (hTA : (star U * A * U).IsUpperTriangular)
    (hTB : (star V * B * V).IsUpperTriangular) :
    (A.kroneckerSum B).charpoly =
      ∏ p : m × k, (X - C ((star U * A * U) p.1 p.1 + (star V * B * V) p.2 p.2)) := by
  let W := U ⊗ₖ V
  have hW : W ∈ Matrix.unitaryGroup (m × k) R := kronecker_mem_unitaryGroup hU hV
  have hconj : star W * A.kroneckerSum B * W =
      (star U * A * U).kroneckerSum (star V * B * V) :=
    star_kronecker_mul_kroneckerSum_mul_kronecker hU hV A B
  have htri :
      (((star U * A * U).kroneckerSum (star V * B * V)).reindex toLex toLex).IsUpperTriangular :=
    isUpperTriangular_reindex_toLex_kroneckerSum hTA hTB
  rw [← charpoly_conj_unitary_prod hW (A.kroneckerSum B), hconj,
    ← Matrix.charpoly_reindex toLex ((star U * A * U).kroneckerSum (star V * B * V)),
    Matrix.charpoly_of_isUpperTriangular _ htri]
  refine Fintype.prod_equiv toLex.symm _ _ fun p ↦ ?_
  simp [Matrix.kroneckerSum_apply]

/-- Characteristic roots (with multiplicity) of `A.kroneckerSum B` from Schur triangularizations
of `A` and `B` over `ℂ`. -/
theorem roots_charpoly_kroneckerSum_eq_map {m k : Type*} [Fintype m] [Fintype k]
    [LinearOrder m] [LinearOrder k] {A U : Matrix m m ℂ} {B V : Matrix k k ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup k ℂ)
    (hTA : (star U * A * U).IsUpperTriangular)
    (hTB : (star V * B * V).IsUpperTriangular) :
    (A.kroneckerSum B).charpoly.roots =
      Finset.univ.val.map fun p : m × k ↦
        (star U * A * U) p.1 p.1 + (star V * B * V) p.2 p.2 := by
  rw [charpoly_kroneckerSum_eq_prod hU hV hTA hTB]
  have hprod : (∏ p : m × k, (X - C ((star U * A * U) p.1 p.1 + (star V * B * V) p.2 p.2))) =
      ((Finset.univ.val.map fun p : m × k ↦
        (star U * A * U) p.1 p.1 + (star V * B * V) p.2 p.2).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Schur spectral polynomial formula for `A.kroneckerSum A`**: if `U` unitarily
upper-triangularizes `A`, then `(A.kroneckerSum A).charpoly = ∏ p, (X - C (lam p.1 + lam p.2))`,
where `lam i = (star U * A * U) i i`. -/
theorem charpoly_kroneckerSum_self_eq_prod {R m : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] [StarRing R] {A U : Matrix m m R} (hU : U ∈ Matrix.unitaryGroup m R)
    (hT : (star U * A * U).IsUpperTriangular) :
    (A.kroneckerSum A).charpoly =
      ∏ p : m × m, (X - C ((star U * A * U) p.1 p.1 + (star U * A * U) p.2 p.2)) :=
  charpoly_kroneckerSum_eq_prod hU hU hT hT

private lemma kroneckerSum_map_algebraMap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A.kroneckerSum B).map (algebraMap ℝ ℂ) =
      (A.map (algebraMap ℝ ℂ)).kroneckerSum (B.map (algebraMap ℝ ℂ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.map_apply, Matrix.kroneckerSum_apply, map_add]
  split_ifs <;> simp

/-- **Complex eigenvalue pairs of `A.kroneckerSum A` for a real matrix `A`**: given a unitary
upper triangularization `U` of `A.map (algebraMap ℝ ℂ)` with diagonal `lam`, the complex roots of
`(A.kroneckerSum A).charpoly` counted with multiplicity are `lam p.1 + lam p.2`. -/
theorem roots_charpoly_kroneckerSum_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A.map (algebraMap ℝ ℂ) * U).IsUpperTriangular) :
    let lam : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
    ((A.kroneckerSum A).charpoly.map (algebraMap ℝ ℂ)).roots =
      Finset.univ.val.map fun p : Fin n × Fin n ↦ lam p.1 + lam p.2 := by
  intro lam
  rw [← Matrix.charpoly_map, kroneckerSum_map_algebraMap]
  exact roots_charpoly_kroneckerSum_eq_map hU hU hT hT

/-- Existential form of `roots_charpoly_kroneckerSum_real`: every real `n × n` matrix `A` admits
an enumeration `lam : Fin n → ℂ` of its eigenvalues (with multiplicity) such that the complex
roots of `(A.kroneckerSum A).charpoly` are `{lam p.1 + lam p.2}`. -/
theorem exists_roots_charpoly_kroneckerSum_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ lam : Fin n → ℂ,
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam ∧
      ((A.kroneckerSum A).charpoly.map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map fun p : Fin n × Fin n ↦ lam p.1 + lam p.2 := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map (algebraMap ℝ ℂ))
  refine ⟨fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i, ?_,
    roots_charpoly_kroneckerSum_real A hU hT⟩
  rw [← Matrix.charpoly_map]
  exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT

/-- A complex number `w` is a root of `(A.kroneckerSum B).charpoly` for real matrices `A, B` if
and only if `w = z₁ + z₂` for roots `z₁` of `A.charpoly` and `z₂` of `B.charpoly`. -/
theorem aeval_charpoly_kroneckerSum_eq_zero_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (w : ℂ) :
    aeval w (A.kroneckerSum B).charpoly = 0 ↔
      ∃ z₁ z₂ : ℂ, aeval z₁ A.charpoly = 0 ∧ aeval z₂ B.charpoly = 0 ∧ w = z₁ + z₂ := by
  obtain ⟨U, hU, hTA⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (A.map (algebraMap ℝ ℂ))
  obtain ⟨V, hV, hTB⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (B.map (algebraMap ℝ ℂ))
  let lamA : Fin n → ℂ := fun i ↦ (star U * A.map (algebraMap ℝ ℂ) * U) i i
  let lamB : Fin n → ℂ := fun i ↦ (star V * B.map (algebraMap ℝ ℂ) * V) i i
  have hrootsA : (A.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lamA := by
    rw [← Matrix.charpoly_map]
    exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTA
  have hrootsB : (B.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lamB := by
    rw [← Matrix.charpoly_map]
    exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hV hTB
  have hrootsAB : ((A.kroneckerSum B).charpoly.map (algebraMap ℝ ℂ)).roots =
      Finset.univ.val.map fun p : Fin n × Fin n ↦ lamA p.1 + lamB p.2 := by
    rw [← Matrix.charpoly_map, kroneckerSum_map_algebraMap]
    exact roots_charpoly_kroneckerSum_eq_map hU hV hTA hTB
  have hmem_iff (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
      (hroots : (M.charpoly.map (algebraMap ℝ ℂ)).roots = Finset.univ.val.map lam) (z : ℂ) :
      aeval z M.charpoly = 0 ↔ ∃ i : Fin n, lam i = z := by
    have hne : (M.charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
      (Matrix.charpoly_monic M).map (algebraMap ℝ ℂ) |>.ne_zero
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def,
      ← Polynomial.mem_roots hne, hroots, Multiset.mem_map]
    simp only [Finset.mem_val, Finset.mem_univ, true_and]
  have hmemAB : aeval w (A.kroneckerSum B).charpoly = 0 ↔
      ∃ p : Fin n × Fin n, lamA p.1 + lamB p.2 = w := by
    have hne : ((A.kroneckerSum B).charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
      ((Matrix.charpoly_monic (A.kroneckerSum B)).map (algebraMap ℝ ℂ)).ne_zero
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.IsRoot.def,
      ← Polynomial.mem_roots hne, hrootsAB, Multiset.mem_map]
    simp only [Finset.mem_val, Finset.mem_univ, true_and]
  rw [hmemAB]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨lamA i, lamB j, (hmem_iff A lamA hrootsA _).2 ⟨i, rfl⟩,
      (hmem_iff B lamB hrootsB _).2 ⟨j, rfl⟩, rfl⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂, rfl⟩
    obtain ⟨i, hi⟩ := (hmem_iff A lamA hrootsA z₁).1 hz₁
    obtain ⟨j, hj⟩ := (hmem_iff B lamB hrootsB z₂).1 hz₂
    exact ⟨(i, j), by rw [hi, hj]⟩

/-- The determinant of `kroneckerSumSelf n` is a strong guardian map for Hurwitz stability. -/
theorem det_kroneckerSumSelf_isStrongGuardianMap (n : ℕ) :
    IsStrongGuardianMap (fun A ↦ (kroneckerSumSelf n A).det) := by
  refine ⟨fun A hA hdet ↦ ?_, fun A ⟨z, hz, hzre⟩ ↦ ?_⟩
  · dsimp only at hdet
    rw [kroneckerSumSelf_apply, ← aeval_zero_charpoly_iff_det_eq_zero,
      aeval_charpoly_kroneckerSum_eq_zero_iff] at hdet
    obtain ⟨z₁, z₂, hz₁, hz₂, hsum⟩ := hdet
    rw [Matrix.isHurwitzStable_iff] at hA
    have hre1 : z₁.re < 0 := hA z₁ hz₁
    have hre2 : z₂.re < 0 := hA z₂ hz₂
    have hre0 : (0 : ℂ).re = (z₁ + z₂).re := congrArg Complex.re hsum
    rw [Complex.zero_re, Complex.add_re] at hre0
    linarith
  · dsimp only
    have hconj : aeval (star z) A.charpoly = 0 := by
      change aeval (starRingEnd ℂ z) A.charpoly = 0
      rw [Polynomial.aeval_conj, hz, map_zero]
    have hsum0 : (0 : ℂ) = z + star z := by
      apply Complex.ext
      · simp [hzre]
      · simp
    rw [kroneckerSumSelf_apply, ← aeval_zero_charpoly_iff_det_eq_zero,
      aeval_charpoly_kroneckerSum_eq_zero_iff]
    exact ⟨z, star z, hz, hconj, hsum0⟩

/-- The Kronecker sum self-representation `kroneckerSumSelf n` is a guardian representation. -/
theorem kroneckerSumSelf_isGuardianRep (n : ℕ) : IsGuardianRep (kroneckerSumSelf n) :=
  IsGuardianRep.of_strong (kroneckerSumSelf_isLieAlgebraRep n)
    (det_kroneckerSumSelf_isStrongGuardianMap n)

/-- Reindexed `Fin (n * n)` version of `kroneckerSumSelf`, obtained via `finProdFinEquiv`. -/
@[expose] def kroneckerSumSelfFin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin (n * n)) (Fin (n * n)) ℝ where
  toFun A := (kroneckerSumSelf n A).reindex finProdFinEquiv finProdFinEquiv
  map_add' A B := by
    rw [map_add]
    ext i j
    simp [Matrix.reindex_apply]
  map_smul' c A := by
    rw [map_smul]
    ext i j
    simp [Matrix.reindex_apply]

/-- Definitional unfolding of `kroneckerSumSelfFin`. -/
theorem kroneckerSumSelfFin_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerSumSelfFin n A =
      (kroneckerSumSelf n A).reindex finProdFinEquiv finProdFinEquiv := by rfl

/-- Evaluation of `kroneckerSumSelfFin`. -/
@[simp, grind =]
theorem kroneckerSumSelfFin_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    kroneckerSumSelfFin n A =
      (A.kroneckerSum A).reindex finProdFinEquiv finProdFinEquiv := by rfl

/-- The determinant of `kroneckerSumSelfFin n A` equals `(A.kroneckerSum A).det`. -/
@[grind =]
theorem det_kroneckerSumSelfFin_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (kroneckerSumSelfFin n A).det = (A.kroneckerSum A).det := by
  rw [kroneckerSumSelfFin_apply, Matrix.det_reindex_self]

/-- `kroneckerSumSelfFin n` is a Lie algebra representation. -/
theorem kroneckerSumSelfFin_isLieAlgebraRep (n : ℕ) : IsLieAlgebraRep (kroneckerSumSelfFin n) := by
  intro A B
  let φ := Matrix.reindexRingEquiv ℝ (finProdFinEquiv (m := n) (n := n))
  have hφ : ∀ M, M.reindex finProdFinEquiv finProdFinEquiv = φ M := fun _ ↦ rfl
  simp only [kroneckerSumSelfFin_def, hφ, ← map_mul, ← map_sub]
  rw [kroneckerSumSelf_isLieAlgebraRep n A B]

/-- The determinant of `kroneckerSumSelfFin n` is a strong guardian map. -/
theorem det_kroneckerSumSelfFin_isStrongGuardianMap (n : ℕ) :
    IsStrongGuardianMap (fun A ↦ (kroneckerSumSelfFin n A).det) := by
  simpa [det_kroneckerSumSelfFin_eq] using det_kroneckerSumSelf_isStrongGuardianMap n

/-- `kroneckerSumSelfFin n` is a guardian representation. -/
theorem kroneckerSumSelfFin_isGuardianRep (n : ℕ) : IsGuardianRep (kroneckerSumSelfFin n) :=
  IsGuardianRep.of_strong (kroneckerSumSelfFin_isLieAlgebraRep n)
    (det_kroneckerSumSelfFin_isStrongGuardianMap n)

end KroneckerSumRep

/-! ### 4. Similarity and contragradient transformations -/

section Transformations

/-- Similarity transformation of a representation `ρ` by `T : GL ι ℝ`, sending
`A ↦ (T : Matrix ι ι ℝ) * ρ A * ((T⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)`. -/
@[expose] def simGuardianRepOfGL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (T : GL ι ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun A := (T : Matrix ι ι ℝ) * ρ A * ((T⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  map_add' A B := by
    rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Definitional unfolding of `simGuardianRepOfGL`. -/
theorem simGuardianRepOfGL_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (T : GL ι ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    simGuardianRepOfGL ρ T A =
      (T : Matrix ι ι ℝ) * ρ A * ((T⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := by rfl

/-- Evaluation of `simGuardianRepOfGL`. -/
@[simp, grind =]
theorem simGuardianRepOfGL_apply {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (T : GL ι ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    simGuardianRepOfGL ρ T A =
      (T : Matrix ι ι ℝ) * ρ A * ((T⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := by rfl

/-- Similarity by `T : GL ι ℝ` preserves determinants. -/
@[grind =]
theorem det_simGuardianRepOfGL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (T : GL ι ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (simGuardianRepOfGL ρ T A).det = (ρ A).det := by
  rw [simGuardianRepOfGL_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]

/-- Similarity by `T : GL ι ℝ` preserves `IsLieAlgebraRep`. -/
theorem IsLieAlgebraRep.simOfGL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} (hρ : IsLieAlgebraRep ρ)
    (T : GL ι ℝ) :
    IsLieAlgebraRep (simGuardianRepOfGL ρ T) := by
  intro A B
  simp only [simGuardianRepOfGL_apply]
  rw [hρ A B, Matrix.mul_sub, Matrix.sub_mul]
  let Tm : Matrix ι ι ℝ := T
  let Tinv : Matrix ι ι ℝ := ((T⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  have hTT : Tinv * Tm = 1 := by
    dsimp only [Tm, Tinv]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hconj (X Y : Matrix ι ι ℝ) :
      (Tm * X * Tinv) * (Tm * Y * Tinv) = Tm * (X * Y) * Tinv := by
    calc (Tm * X * Tinv) * (Tm * Y * Tinv)
        = Tm * X * (Tinv * Tm) * Y * Tinv := by simp only [Matrix.mul_assoc]
      _ = Tm * (X * Y) * Tinv := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  change Tm * (ρ A * ρ B) * Tinv - Tm * (ρ B * ρ A) * Tinv =
    (Tm * ρ A * Tinv) * (Tm * ρ B * Tinv) - (Tm * ρ B * Tinv) * (Tm * ρ A * Tinv)
  rw [hconj (ρ A) (ρ B), hconj (ρ B) (ρ A)]

/-- Similarity transformation by `T : GL ι ℝ` preserves `IsGuardianRep`. -/
theorem IsGuardianRep.simOfGL {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} (hρ : IsGuardianRep ρ)
    (T : GL ι ℝ) :
    IsGuardianRep (simGuardianRepOfGL ρ T) := by
  have hdet : (fun A ↦ (simGuardianRepOfGL ρ T A).det) = fun A ↦ (ρ A).det := by
    funext A
    exact det_simGuardianRepOfGL ρ T A
  refine ⟨hρ.1.simOfGL T, ?_⟩
  simpa only [hdet] using hρ.2

/-- Similarity transformation of a representation `ρ` on `Fin m` by `T : GL (Fin m) ℝ`,
sending `A ↦ (T : Matrix _ _ ℝ) * ρ A * ((T⁻¹ : GL (Fin m) ℝ) : Matrix _ _ ℝ)`. -/
@[expose] def simGuardianRep {n m : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) (T : GL (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  simGuardianRepOfGL ρ T

/-- Definitional unfolding of `simGuardianRep`. -/
theorem simGuardianRep_def {n m : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) (T : GL (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    simGuardianRep ρ T A =
      (T : Matrix (Fin m) (Fin m) ℝ) * ρ A * ((T⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Evaluation of `simGuardianRep`. -/
@[simp, grind =]
theorem simGuardianRep_apply {n m : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) (T : GL (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    simGuardianRep ρ T A =
      (T : Matrix (Fin m) (Fin m) ℝ) * ρ A * ((T⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

/-- Similarity by `T : GL (Fin m) ℝ` preserves determinants. -/
@[grind =]
theorem det_simGuardianRep {n m : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) (T : GL (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (simGuardianRep ρ T A).det = (ρ A).det :=
  det_simGuardianRepOfGL ρ T A

/-- Similarity by `T : GL (Fin m) ℝ` preserves `IsLieAlgebraRep`. -/
theorem IsLieAlgebraRep.sim {n m : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ} (hρ : IsLieAlgebraRep ρ)
    (T : GL (Fin m) ℝ) :
    IsLieAlgebraRep (simGuardianRep ρ T) :=
  hρ.simOfGL T

/-- Similarity by `T : GL (Fin m) ℝ` preserves `IsGuardianRep`. -/
theorem IsGuardianRep.sim {n m : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ} (hρ : IsGuardianRep ρ)
    (T : GL (Fin m) ℝ) :
    IsGuardianRep (simGuardianRep ρ T) :=
  hρ.simOfGL T

/-- Similarity transformation of a representation `ρ` by an invertible matrix `T` (given
`hT : IsUnit T`). -/
@[expose] noncomputable def simGuardianRepOfIsUnit {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) {T : Matrix ι ι ℝ} (hT : IsUnit T) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  simGuardianRepOfGL ρ hT.unit

/-- Evaluation of `simGuardianRepOfIsUnit`. -/
@[simp, grind =]
theorem simGuardianRepOfIsUnit_apply {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) {T : Matrix ι ι ℝ} (hT : IsUnit T)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    simGuardianRepOfIsUnit ρ hT A =
      T * ρ A * ((hT.unit⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := rfl

/-- Similarity by an invertible matrix preserves `IsGuardianRep`. -/
theorem IsGuardianRep.simOfIsUnit {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} (hρ : IsGuardianRep ρ)
    {T : Matrix ι ι ℝ} (hT : IsUnit T) :
    IsGuardianRep (simGuardianRepOfIsUnit ρ hT) :=
  hρ.simOfGL hT.unit

/-- Contragradient (dual) representation `A ↦ (ρ (-A))ᵀ` associated to a representation `ρ`. -/
@[expose] def contragradientGuardianRep {n : ℕ} {ι : Type*}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun A := (ρ (-A))ᵀ
  map_add' A B := by rw [neg_add, map_add, Matrix.transpose_add]
  map_smul' c A := by rw [← smul_neg, map_smul, Matrix.transpose_smul]; rfl

/-- Definitional unfolding of `contragradientGuardianRep`. -/
theorem contragradientGuardianRep_def {n : ℕ} {ι : Type*}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    contragradientGuardianRep ρ A = (ρ (-A))ᵀ := by rfl

/-- Evaluation of `contragradientGuardianRep`. -/
@[simp, grind =]
theorem contragradientGuardianRep_apply {n : ℕ} {ι : Type*}
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    contragradientGuardianRep ρ A = (ρ (-A))ᵀ := by rfl

/-- Determinant formula for the contragradient representation:
`(contragradientGuardianRep ρ A).det = (-1) ^ |ι| * (ρ A).det`. -/
@[grind =]
theorem det_contragradientGuardianRep {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (contragradientGuardianRep ρ A).det = (-1 : ℝ) ^ Fintype.card ι * (ρ A).det := by
  rw [contragradientGuardianRep_apply, Matrix.det_transpose, map_neg, Matrix.det_neg]

/-- Contragradient transformation preserves `IsLieAlgebraRep`. -/
theorem IsLieAlgebraRep.contragradient {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} (hρ : IsLieAlgebraRep ρ) :
    IsLieAlgebraRep (contragradientGuardianRep ρ) := by
  intro A B
  simp only [contragradientGuardianRep_apply, map_neg, Matrix.transpose_neg]
  rw [hρ A B, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub,
    neg_mul_neg, neg_mul_neg]

/-- Contragradient transformation preserves `IsGuardianRep`. -/
theorem IsGuardianRep.contragradient {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix ι ι ℝ} (hρ : IsGuardianRep ρ) :
    IsGuardianRep (contragradientGuardianRep ρ) := by
  have hdet : (fun A ↦ (contragradientGuardianRep ρ A).det) =
      fun A ↦ (-1 : ℝ) ^ Fintype.card ι * (ρ A).det := by
    funext A
    exact det_contragradientGuardianRep ρ A
  have hsign : (-1 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨hρ.1.contragradient, ?_⟩
  rw [hdet]
  rcases hρ.2 with hstrong | hweak
  · exact Or.inl (hstrong.const_mul hsign)
  · exact Or.inr (hweak.const_mul hsign)

end Transformations

/-! ### 5. Concrete non-degenerate `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Concrete non-diagonal `2 × 2` Hurwitz-stable matrix with eigenvalues `-1 ± i`. -/
def hurwitzWitness2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![-1, -1], ![1, -1] ]

/-- Characteristic polynomial of `hurwitzWitness2` is `X ^ 2 + C 2 * X + C 2`. -/
theorem charpoly_hurwitzWitness2 :
    hurwitzWitness2.charpoly = X ^ 2 + C 2 * X + C 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [hurwitzWitness2, Matrix.charmatrix, map_ofNat]
  ring

private lemma re_lt_zero_of_sq_add_two_mul_add_two_eq_zero {z : ℂ}
    (hz : z ^ 2 + 2 * z + 2 = 0) : z.re < 0 := by
  have hsq : (z + 1) ^ 2 = -1 := by linear_combination hz
  have him : (z + 1).re * (z + 1).im + (z + 1).im * (z + 1).re = 0 := by
    have h := congrArg Complex.im hsq
    simpa [pow_two, Complex.mul_im] using h
  have hre : (z + 1).re ^ 2 - (z + 1).im ^ 2 = -1 := by
    have h := congrArg Complex.re hsq
    simpa [pow_two, Complex.mul_re] using h
  have hz1_re : (z + 1).re = 0 := by
    by_cases him0 : (z + 1).im = 0
    · exfalso
      rw [him0] at hre
      nlinarith [sq_nonneg (z + 1).re]
    · have h2 : 2 * (z + 1).re * (z + 1).im = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h2r | him'
      · linarith
      · exact absurd him' him0
  have hz_re : z.re = -1 := by
    have h := hz1_re
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  linarith

/-- `hurwitzWitness2` is Hurwitz stable (both eigenvalues have real part `-1`). -/
theorem hurwitzWitness2_isHurwitzStable : hurwitzWitness2.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_hurwitzWitness2] at hz
  have hpoly : z ^ 2 + 2 * z + 2 = 0 := by
    simpa [map_add, map_pow, map_mul, map_ofNat] using hz
  exact re_lt_zero_of_sq_add_two_mul_add_two_eq_zero hpoly

/-- The strong guardian map `A ↦ (kroneckerSumSelf 2 A).det` is nonzero at `hurwitzWitness2`. -/
theorem det_kroneckerSumSelf_hurwitzWitness2_ne_zero :
    (kroneckerSumSelf 2 hurwitzWitness2).det ≠ 0 :=
  (det_kroneckerSumSelf_isStrongGuardianMap 2).1 hurwitzWitness2 hurwitzWitness2_isHurwitzStable

/-- Concrete `2 × 2` rotation-generator matrix with purely imaginary eigenvalues `±i`. -/
def imagWitness2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![ ![0, -1], ![1, 0] ]

/-- Characteristic polynomial of `imagWitness2` is `X ^ 2 + 1`. -/
theorem charpoly_imagWitness2 : imagWitness2.charpoly = X ^ 2 + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [imagWitness2, Matrix.charmatrix]
  ring

/-- `Complex.I` is a purely imaginary nonzero root of `imagWitness2.charpoly`. -/
theorem aeval_I_charpoly_imagWitness2 :
    aeval Complex.I imagWitness2.charpoly = 0 := by
  rw [charpoly_imagWitness2]
  simp [Complex.I_sq]

/-- The strong guardian map `A ↦ (kroneckerSumSelf 2 A).det` vanishes at `imagWitness2`. -/
theorem det_kroneckerSumSelf_imagWitness2_eq_zero :
    (kroneckerSumSelf 2 imagWitness2).det = 0 :=
  (det_kroneckerSumSelf_isStrongGuardianMap 2).2 imagWitness2
    ⟨Complex.I, aeval_I_charpoly_imagWitness2, Complex.I_re⟩

/-- Concrete non-diagonal `3 × 3` Hurwitz-stable matrix with eigenvalues `-1 ± i` and `-2`. -/
def hurwitzWitness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![ ![-1, -1, 0], ![1, -1, 0], ![0, 0, -2] ]

/-- Characteristic polynomial of `hurwitzWitness3` is `(X ^ 2 + C 2 * X + C 2) * (X + C 2)`. -/
theorem charpoly_hurwitzWitness3 :
    hurwitzWitness3.charpoly = (X ^ 2 + C 2 * X + C 2) * (X + C 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [hurwitzWitness3, Matrix.charmatrix, map_ofNat]
  ring

/-- `hurwitzWitness3` is Hurwitz stable. -/
theorem hurwitzWitness3_isHurwitzStable : hurwitzWitness3.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_hurwitzWitness3] at hz
  have hpoly : (z ^ 2 + 2 * z + 2) * (z + 2) = 0 := by
    simpa [map_add, map_pow, map_mul, map_ofNat] using hz
  rcases mul_eq_zero.mp hpoly with hquad | hlin
  · exact re_lt_zero_of_sq_add_two_mul_add_two_eq_zero hquad
  · have hlin' : z.re + 2 = 0 := by
      simpa using congrArg Complex.re hlin
    linarith

/-- The strong guardian map `A ↦ (kroneckerSumSelf 3 A).det` is nonzero at `hurwitzWitness3`. -/
theorem det_kroneckerSumSelf_hurwitzWitness3_ne_zero :
    (kroneckerSumSelf 3 hurwitzWitness3).det ≠ 0 :=
  (det_kroneckerSumSelf_isStrongGuardianMap 3).1 hurwitzWitness3 hurwitzWitness3_isHurwitzStable

/-- Concrete `3 × 3` matrix with eigenvalues `±i` and `-1`. -/
def imagWitness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![ ![0, -1, 0], ![1, 0, 0], ![0, 0, -1] ]

/-- Characteristic polynomial of `imagWitness3` is `(X ^ 2 + 1) * (X + 1)`. -/
theorem charpoly_imagWitness3 :
    imagWitness3.charpoly = (X ^ 2 + 1) * (X + 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [imagWitness3, Matrix.charmatrix]
  ring

/-- `Complex.I` is a purely imaginary nonzero root of `imagWitness3.charpoly`. -/
theorem aeval_I_charpoly_imagWitness3 :
    aeval Complex.I imagWitness3.charpoly = 0 := by
  rw [charpoly_imagWitness3]
  simp [Complex.I_sq]

/-- The strong guardian map `A ↦ (kroneckerSumSelf 3 A).det` vanishes at `imagWitness3`. -/
theorem det_kroneckerSumSelf_imagWitness3_eq_zero :
    (kroneckerSumSelf 3 imagWitness3).det = 0 :=
  (det_kroneckerSumSelf_isStrongGuardianMap 3).2 imagWitness3
    ⟨Complex.I, aeval_I_charpoly_imagWitness3, Complex.I_re⟩

/-- Non-vacuity witness bundling `Fin 2` and `Fin 3` Hurwitz and imaginary-eigenvalue matrices
together with the similarity and contragradient transformations of `kroneckerSumSelf`. -/
theorem exists_guardianRep_fin_two_and_fin_three_witnesses (T : GL (Fin (2 * 2)) ℝ) :
    IsGuardianRep (simGuardianRep (kroneckerSumSelfFin 2) T) ∧
      IsGuardianRep (contragradientGuardianRep (kroneckerSumSelf 2)) ∧
      (kroneckerSumSelf 2 hurwitzWitness2).det ≠ 0 ∧
      (kroneckerSumSelf 2 imagWitness2).det = 0 ∧
      (kroneckerSumSelf 3 hurwitzWitness3).det ≠ 0 ∧
      (kroneckerSumSelf 3 imagWitness3).det = 0 :=
  ⟨(kroneckerSumSelfFin_isGuardianRep 2).sim T,
    (kroneckerSumSelf_isGuardianRep 2).contragradient,
    det_kroneckerSumSelf_hurwitzWitness2_ne_zero,
    det_kroneckerSumSelf_imagWitness2_eq_zero,
    det_kroneckerSumSelf_hurwitzWitness3_ne_zero,
    det_kroneckerSumSelf_imagWitness3_eq_zero⟩

end Witnesses

end Papers.arxiv_2509_17016
