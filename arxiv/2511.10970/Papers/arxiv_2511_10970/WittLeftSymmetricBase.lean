module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Papers.arxiv_2511_10970.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Compatible Witt Left-Symmetric Structures: Families, Counterexamples, and Reductions

This module formalizes the sub-adjacent Lie algebra bridges, the natural grading condition `(3.1)`,
the counterexample to the printed formula of Lemma 12, the repaired regular and singular
Kong–Chen–Bai Witt coefficient families (`wittRegCoeff`, `wittSingCoeff`), and Steps A–C of the
Witt classification proof (`invWittCoeff`, `wittPhi`, and uniqueness from rows `±1`), in Lean with
standard axioms. The full `↔` classification theorem and graded Witt Lie involution live in
`Papers/arxiv_2511_10970/WittLeftSymmetric.lean`.

## Main declarations

- **Sub-adjacent Lie algebra and left-multiplication bridges**:
  `IsCompatibleLeftSymmetric.isLieAdmissible`, `IsCompatibleLeftSymmetric.leftMul_lie`,
  `IsCompatibleLeftSymmetric.leftMulLieHom`, `IsCompatibleLeftSymmetric.leftPreLieRing`,
  `IsCompatibleLeftSymmetric.leftPreLieAlgebra`, `IsCompatibleLeftSymmetric.lieAdmissibleRing`,
  `IsCompatibleLeftSymmetric.lieAdmissibleAlgebra`,
  `IsCompatibleLeftSymmetric.subAdjacentLieRing`,
  `IsCompatibleLeftSymmetric.subAdjacentLieAlgebra`,
  `IsCompatibleLeftSymmetric.ofBilinAlg_lie`, `IsCompatibleLeftSymmetric.toBilinAlg_lie`,
  `IsCompatibleLeftSymmetric.subAdjacentLieEquiv`.
- **Natural grading condition on `wittSubalgebra Γ h1`**:
  `wittGradedMul`, `IsNaturalGradedWittMul`, `IsWittCompatibleCoeff`,
  `isCompatibleLeftSymmetric_wittGradedMul_iff`.
- **Discrepancy in printed Lemma 12**:
  `printedWittCoeff`, `printedWittCoeff_never_compatible`,
  `printedWittCoeff_counterexample_zero_two_div_three`.
- **Repaired Kong–Chen–Bai families and Witt reduction lemmas**:
  `wittRegCoeff`, `isWittCompatibleCoeff_wittRegCoeff`, `isCompatibleLeftSymmetric_wittRegCoeff`,
  `isCompatibleLeftSymmetric_wittRegCoeff_zero`, `wittSingCoeff`,
  `isWittCompatibleCoeff_wittSingCoeff`, `isCompatibleLeftSymmetric_wittSingCoeff`,
  `invWittCoeff`, `wittPhi`, `wittPhi_spec`, `wittPhi_adj`, `wittPhi_invWittCoeff`,
  `eq_of_isWittCompatibleCoeff_of_eq_one_neg_one`.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3:
  - Lines 425–437 (Definition 11 and sub-adjacent Lie algebra): Section 1 declarations.
  - Lines 438–442 (natural grading condition `(3.1)`): Section 2 declarations.
  - Lines 444–450 (Lemma 12, citing Kong–Chen–Bai (2011), *Internat. J. Math.* 22(2), 201–222):
    Sections 3–5 declarations.

## Formalization Notes

- **`arXiv:2511.10970v1`, Section 3, Lemma 12 (lines 444–450)**:
  The printed formula `L_{m,0} L_{n,0} = ((α + n + α ε m) / (1 + ε(m + n))) L_{m+n,0}` omits
  `(1 + ε n)` in the numerator and flips `- n` to `+ n`; it fails commutator compatibility for
  every `α ∈ ℂ` and every admissible `ε ∈ ℂ` (`printedWittCoeff_never_compatible`).
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

/-! ### 1. Sub-Adjacent Lie Algebra and Left-Multiplication Bridges -/

section SubAdjacentBridges

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {mul : L →ₗ[ℂ] L →ₗ[ℂ] L}

/-- Every compatible left-symmetric product on a complex Lie algebra is Lie-admissible. -/
theorem IsCompatibleLeftSymmetric.isLieAdmissible (h : IsCompatibleLeftSymmetric mul) :
    LinearMap.IsLieAdmissible mul := h.isLeftSymmetric.isLieAdmissible

/-- For a compatible left-symmetric product `mul`, `L_{⁅x, y⁆} = ⁅L_x, L_y⁆` in `Module.End ℂ L`. -/
theorem IsCompatibleLeftSymmetric.leftMul_lie (h : IsCompatibleLeftSymmetric mul) (x y : L) :
    LinearMap.leftMul mul ⁅x, y⁆ = ⁅LinearMap.leftMul mul x, LinearMap.leftMul mul y⁆ := by
  rw [← LieAlgebra.lieBracket_apply ℂ L, ← h.commBracket_eq_lieBracket,
    h.isLeftSymmetric.leftMul_commBracket]

/-- Operator-composition form `L_{⁅x, y⁆} = L_x ∘ₗ L_y - L_y ∘ₗ L_x`. -/
theorem IsCompatibleLeftSymmetric.leftMul_lie_eq_sub_comp (h : IsCompatibleLeftSymmetric mul)
    (x y : L) :
    LinearMap.leftMul mul ⁅x, y⁆ =
      LinearMap.leftMul mul x ∘ₗ LinearMap.leftMul mul y -
        LinearMap.leftMul mul y ∘ₗ LinearMap.leftMul mul x := h.leftMul_lie x y

/-- Elementwise representation identity `mul ⁅x, y⁆ z = mul x (mul y z) - mul y (mul x z)`. -/
theorem IsCompatibleLeftSymmetric.leftMul_lie_apply (h : IsCompatibleLeftSymmetric mul)
    (x y z : L) : mul ⁅x, y⁆ z = mul x (mul y z) - mul y (mul x z) :=
  LinearMap.congr_fun (h.leftMul_lie_eq_sub_comp x y) z

/-- Left multiplication `x ↦ L_x` as a Lie algebra homomorphism `L →ₗ⁅ℂ⁆ Module.End ℂ L`. -/
def IsCompatibleLeftSymmetric.leftMulLieHom (h : IsCompatibleLeftSymmetric mul) :
    L →ₗ⁅ℂ⁆ Module.End ℂ L where
  toLinearMap := mul
  map_lie' {x y} := h.leftMul_lie x y

/-- Definitional unfolding of `IsCompatibleLeftSymmetric.leftMulLieHom`. -/
theorem IsCompatibleLeftSymmetric.leftMulLieHom_def (h : IsCompatibleLeftSymmetric mul) (x : L) :
    h.leftMulLieHom x = LinearMap.leftMul mul x := rfl

@[simp, grind =]
theorem IsCompatibleLeftSymmetric.leftMulLieHom_apply (h : IsCompatibleLeftSymmetric mul)
    (x y : L) : h.leftMulLieHom x y = mul x y := rfl

/-- Canonical `LeftPreLieRing` structure on `LinearMap.BilinAlg mul`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.leftPreLieRing (h : IsCompatibleLeftSymmetric mul) :
    LeftPreLieRing (LinearMap.BilinAlg mul) := LinearMap.BilinAlg.leftPreLieRing h.isLeftSymmetric

/-- Canonical `LeftPreLieAlgebra ℂ` structure on `LinearMap.BilinAlg mul`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.leftPreLieAlgebra (h : IsCompatibleLeftSymmetric mul) :
    @LeftPreLieAlgebra ℂ _ (LinearMap.BilinAlg mul) h.leftPreLieRing :=
  LinearMap.BilinAlg.leftPreLieAlgebra h.isLeftSymmetric

/-- Canonical `LieAdmissibleRing` structure on `LinearMap.BilinAlg mul`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.lieAdmissibleRing (h : IsCompatibleLeftSymmetric mul) :
    LieAdmissibleRing (LinearMap.BilinAlg mul) :=
  LinearMap.BilinAlg.lieAdmissibleRing h.isLieAdmissible

/-- Canonical `LieAdmissibleAlgebra ℂ` structure on `LinearMap.BilinAlg mul`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.lieAdmissibleAlgebra (h : IsCompatibleLeftSymmetric mul) :
    @LieAdmissibleAlgebra ℂ (LinearMap.BilinAlg mul) _ h.lieAdmissibleRing :=
  LinearMap.BilinAlg.lieAdmissibleAlgebra h.isLieAdmissible

/-- Sub-adjacent `LieRing` structure on `LinearMap.BilinAlg mul` with `⁅x, y⁆ = x * y - y * x`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.subAdjacentLieRing (h : IsCompatibleLeftSymmetric mul) :
    LieRing (LinearMap.BilinAlg mul) :=
  @LieAdmissibleRing.instLieRing (LinearMap.BilinAlg mul) h.lieAdmissibleRing

/-- Sub-adjacent `LieAlgebra ℂ` structure on `LinearMap.BilinAlg mul`. -/
@[instance_reducible]
def IsCompatibleLeftSymmetric.subAdjacentLieAlgebra (h : IsCompatibleLeftSymmetric mul) :
    @LieAlgebra ℂ (LinearMap.BilinAlg mul) _ h.subAdjacentLieRing :=
  @LieAdmissibleAlgebra.instLieAlgebra ℂ (LinearMap.BilinAlg mul) _
    h.lieAdmissibleRing h.lieAdmissibleAlgebra

/-- `LinearMap.ofBilinAlg mul` intertwines the commutator bracket with the Lie bracket of `L`. -/
theorem IsCompatibleLeftSymmetric.ofBilinAlg_lie (h : IsCompatibleLeftSymmetric mul)
    (x y : LinearMap.BilinAlg mul) :
    LinearMap.ofBilinAlg mul ⁅x, y⁆ = ⁅LinearMap.ofBilinAlg mul x, LinearMap.ofBilinAlg mul y⁆ := by
  rw [LinearMap.ofBilinAlg_lie, h.commBracket_eq_lieBracket, LieAlgebra.lieBracket_apply]

/-- `LinearMap.toBilinAlg mul` intertwines the Lie bracket of `L` with the commutator bracket. -/
theorem IsCompatibleLeftSymmetric.toBilinAlg_lie (h : IsCompatibleLeftSymmetric mul) (u v : L) :
    LinearMap.toBilinAlg mul ⁅u, v⁆ = ⁅LinearMap.toBilinAlg mul u, LinearMap.toBilinAlg mul v⁆ := by
  rw [← LieAlgebra.lieBracket_apply ℂ L, ← h.commBracket_eq_lieBracket,
    LinearMap.toBilinAlg_commBracket]

/-- Canonical Lie algebra isomorphism between the sub-adjacent Lie algebra on
`LinearMap.BilinAlg mul` and `L`. -/
def IsCompatibleLeftSymmetric.subAdjacentLieEquiv (h : IsCompatibleLeftSymmetric mul) :
    @LieEquiv ℂ (LinearMap.BilinAlg mul) L _ h.subAdjacentLieRing h.subAdjacentLieAlgebra _ _ :=
  let _ : LieRing (LinearMap.BilinAlg mul) := h.subAdjacentLieRing
  let _ : LieAlgebra ℂ (LinearMap.BilinAlg mul) := h.subAdjacentLieAlgebra
  { LinearMap.ofBilinAlg mul with map_lie' := fun {x y} ↦ h.ofBilinAlg_lie x y }

end SubAdjacentBridges

/-! ### 2. Natural Grading Condition `(3.1)` on the Witt Subalgebra -/

noncomputable section WittNaturalGrading

/-- Every canonical generator `wittGen h1 n` of `wittSubalgebra Γ h1` is nonzero. -/
@[simp]
theorem wittGen_ne_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) : wittGen h1 n ≠ 0 :=
  fun h ↦ virGen_ne_zero (intMem h1 n) 0 (congr_arg Subtype.val h)

/-- Scalar multiples of a Witt basis vector `wittGen h1 n` determine the scalar uniquely. -/
theorem smul_wittGen_inj {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) {c₁ c₂ : ℂ}
    (h : c₁ • wittGen h1 n = c₂ • wittGen h1 n) : c₁ = c₂ := by
  simpa [wittBasis_repr_wittGen] using congr_arg (fun x ↦ (wittBasis Γ h1).repr x n) h

/-- Naturally graded `ℂ`-bilinear multiplication on `wittSubalgebra Γ h1` associated to a scalar
coefficient table `f : ℤ → ℤ → ℂ`, characterized by `L_{m,0} L_{n,0} = f(m, n) L_{m+n,0}`. -/
def wittGradedMul {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (f : ℤ → ℤ → ℂ) :
    wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 :=
  (wittBasis Γ h1).constr ℂ fun m ↦
    (wittBasis Γ h1).constr ℂ fun n ↦ f m n • wittGen h1 (m + n)

/-- Definitional unfolding of `wittGradedMul`. -/
theorem wittGradedMul_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (f : ℤ → ℤ → ℂ) :
    wittGradedMul h1 f = (wittBasis Γ h1).constr ℂ fun m ↦
      (wittBasis Γ h1).constr ℂ fun n ↦ f m n • wittGen h1 (m + n) := rfl

@[simp, grind =]
theorem wittGradedMul_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (f : ℤ → ℤ → ℂ) (m n : ℤ) :
    wittGradedMul h1 f (wittGen h1 m) (wittGen h1 n) = f m n • wittGen h1 (m + n) := by
  rw [wittGradedMul_def, ← wittBasis_apply Γ h1 m, ← wittBasis_apply Γ h1 n,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

private theorem wittLinearMap_ext {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {g₁ g₂ : wittSubalgebra Γ h1 →ₗ[ℂ] M}
    (h : ∀ m : ℤ, g₁ (wittGen h1 m) = g₂ (wittGen h1 m)) : g₁ = g₂ :=
  (wittBasis Γ h1).ext fun m ↦ by simpa using h m

private theorem wittBilin_ext {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B₁ B₂ : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] M}
    (h : ∀ m n : ℤ, B₁ (wittGen h1 m) (wittGen h1 n) = B₂ (wittGen h1 m) (wittGen h1 n)) :
    B₁ = B₂ := wittLinearMap_ext h1 fun m ↦ wittLinearMap_ext h1 fun n ↦ h m n

/-- The constructor `wittGradedMul h1` from scalar tables `ℤ → ℤ → ℂ` is injective. -/
theorem wittGradedMul_injective {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    Function.Injective (wittGradedMul h1) := fun f₁ f₂ hEq ↦ by
  ext m n
  have hmn := LinearMap.congr_fun (LinearMap.congr_fun hEq (wittGen h1 m)) (wittGen h1 n)
  rw [wittGradedMul_wittGen, wittGradedMul_wittGen] at hmn
  exact smul_wittGen_inj h1 (m + n) hmn

@[simp, grind =]
theorem wittGradedMul_inj {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) {f₁ f₂ : ℤ → ℤ → ℂ} :
    wittGradedMul h1 f₁ = wittGradedMul h1 f₂ ↔ f₁ = f₂ := (wittGradedMul_injective h1).eq_iff

/-- Predicate expressing that `mul` on `wittSubalgebra Γ h1` satisfies
`L_{m,0} L_{n,0} = f(m, n) L_{m+n,0}` for some `f : ℤ → ℤ → ℂ`. -/
def IsNaturalGradedWittMul {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (mul : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1) : Prop :=
  ∃ f : ℤ → ℤ → ℂ, mul = wittGradedMul h1 f

/-- Definitional unfolding of `IsNaturalGradedWittMul`. -/
theorem isNaturalGradedWittMul_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (mul : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1) :
    IsNaturalGradedWittMul h1 mul = (∃ f : ℤ → ℤ → ℂ, mul = wittGradedMul h1 f) := rfl

@[simp, grind =]
theorem isNaturalGradedWittMul_iff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {mul : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1} :
    IsNaturalGradedWittMul h1 mul ↔ ∃ f : ℤ → ℤ → ℂ, mul = wittGradedMul h1 f := Iff.rfl

/-- Every `wittGradedMul h1 f` satisfies `IsNaturalGradedWittMul h1`. -/
theorem isNaturalGradedWittMul_wittGradedMul {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (f : ℤ → ℤ → ℂ) : IsNaturalGradedWittMul h1 (wittGradedMul h1 f) := ⟨f, rfl⟩

/-- Equivalence between `IsNaturalGradedWittMul` and the basis multiplication relation. -/
theorem isNaturalGradedWittMul_iff_exists_basis {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {mul : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1} :
    IsNaturalGradedWittMul h1 mul ↔ ∃ f : ℤ → ℤ → ℂ,
      ∀ m n : ℤ, mul (wittGen h1 m) (wittGen h1 n) = f m n • wittGen h1 (m + n) :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun m n ↦ by simp [hf]⟩,
   fun ⟨f, hf⟩ ↦ ⟨f, wittBilin_ext h1 fun m n ↦ by simp [hf m n]⟩⟩

/-- Scalar compatibility conditions on `f : ℤ → ℤ → ℂ` characterizing when `wittGradedMul h1 f`
is a compatible left-symmetric algebra structure on the Witt subalgebra. -/
def IsWittCompatibleCoeff (f : ℤ → ℤ → ℂ) : Prop :=
  (∀ m n : ℤ, f m n - f n m = (m : ℂ) - (n : ℂ)) ∧
    (∀ m n k : ℤ,
      f n k * f m (n + k) - f m k * f n (m + k) = ((m : ℂ) - (n : ℂ)) * f (m + n) k)

/-- Definitional unfolding of `IsWittCompatibleCoeff`. -/
theorem isWittCompatibleCoeff_def (f : ℤ → ℤ → ℂ) :
    IsWittCompatibleCoeff f =
      ((∀ m n : ℤ, f m n - f n m = (m : ℂ) - (n : ℂ)) ∧
        (∀ m n k : ℤ,
          f n k * f m (n + k) - f m k * f n (m + k) = ((m : ℂ) - (n : ℂ)) * f (m + n) k)) := rfl

/-- Commutator identity `f m n - f n m = m - n` extracted from `IsWittCompatibleCoeff f`. -/
theorem IsWittCompatibleCoeff.comm {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (m n : ℤ) :
    f m n - f n m = (m : ℂ) - (n : ℂ) := hf.1 m n

/-- Left-symmetric associator identity extracted from `IsWittCompatibleCoeff f`. -/
theorem IsWittCompatibleCoeff.assoc {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (m n k : ℤ) :
    f n k * f m (n + k) - f m k * f n (m + k) = ((m : ℂ) - (n : ℂ)) * f (m + n) k := hf.2 m n k

/-- A naturally graded Witt product `wittGradedMul h1 f` is a compatible left-symmetric algebra
structure on `wittSubalgebra Γ h1` if and only if `IsWittCompatibleCoeff f` holds. -/
theorem isCompatibleLeftSymmetric_wittGradedMul_iff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {f : ℤ → ℤ → ℂ} :
    IsCompatibleLeftSymmetric (wittGradedMul h1 f) ↔ IsWittCompatibleCoeff f := by
  let M := wittGradedMul h1 f
  constructor
  · intro h
    have hcomm : ∀ m n : ℤ, f m n - f n m = (m : ℂ) - (n : ℂ) := fun m n ↦ by
      have hlie := h.sub_swap_eq_lie (wittGen h1 m) (wittGen h1 n)
      rw [wittGradedMul_wittGen, wittGradedMul_wittGen, add_comm n m, ← sub_smul, lie_wittGen]
        at hlie
      exact smul_wittGen_inj h1 (m + n) hlie
    refine ⟨hcomm, fun m n k ↦ ?_⟩
    have hass := h.assoc_symm (wittGen h1 m) (wittGen h1 n) (wittGen h1 k)
    simp only [wittGradedMul_wittGen, map_smul, LinearMap.smul_apply, smul_smul] at hass
    rw [show m + (n + k) = m + n + k by omega, show n + m + k = m + n + k by omega,
      show n + (m + k) = m + n + k by omega, add_comm n m, ← sub_smul, ← sub_smul] at hass
    have hsc := smul_wittGen_inj h1 (m + n + k) hass
    linear_combination -hsc + f (m + n) k * hcomm m n
  · rintro ⟨hcomm, hassoc⟩
    refine isCompatibleLeftSymmetric_iff.mpr ⟨?_, ?_⟩
    · have hbasis : ∀ m n k : ℤ,
          M (M (wittGen h1 m) (wittGen h1 n)) (wittGen h1 k) -
              M (wittGen h1 m) (M (wittGen h1 n) (wittGen h1 k)) =
            M (M (wittGen h1 n) (wittGen h1 m)) (wittGen h1 k) -
              M (wittGen h1 n) (M (wittGen h1 m) (wittGen h1 k)) := by
        intro m n k
        simp only [M, wittGradedMul_wittGen, map_smul, LinearMap.smul_apply, smul_smul]
        rw [show m + (n + k) = m + n + k by omega, show n + m + k = m + n + k by omega,
          show n + (m + k) = m + n + k by omega, add_comm n m, ← sub_smul, ← sub_smul]
        congr 1
        linear_combination -hassoc m n k + f (m + n) k * hcomm m n
      have hstep1 : ∀ (m n : ℤ) (z : wittSubalgebra Γ h1),
          M (M (wittGen h1 m) (wittGen h1 n)) z - M (wittGen h1 m) (M (wittGen h1 n) z) =
            M (M (wittGen h1 n) (wittGen h1 m)) z - M (wittGen h1 n) (M (wittGen h1 m) z) :=
        fun m n z ↦ LinearMap.congr_fun (wittLinearMap_ext h1
          (g₁ := M (M (wittGen h1 m) (wittGen h1 n)) - (M (wittGen h1 m)).comp (M (wittGen h1 n)))
          (g₂ := M (M (wittGen h1 n) (wittGen h1 m)) - (M (wittGen h1 n)).comp (M (wittGen h1 m)))
          fun k ↦ hbasis m n k) z
      have hstep2 : ∀ (m : ℤ) (y z : wittSubalgebra Γ h1),
          M (M (wittGen h1 m) y) z - M (wittGen h1 m) (M y z) =
            M (M y (wittGen h1 m)) z - M y (M (wittGen h1 m) z) :=
        fun m y z ↦ LinearMap.congr_fun (wittLinearMap_ext h1
          (g₁ := (M.flip z).comp (M (wittGen h1 m)) - (M (wittGen h1 m)).comp (M.flip z))
          (g₂ := (M.flip z).comp (M.flip (wittGen h1 m)) - M.flip (M (wittGen h1 m) z))
          fun n ↦ hstep1 m n z) y
      exact fun x y z ↦ LinearMap.congr_fun (wittLinearMap_ext h1
        (g₁ := (M.flip z).comp (M.flip y) - M.flip (M y z))
        (g₂ := (M.flip z).comp (M y) - (M y).comp (M.flip z))
        fun m ↦ hstep2 m y z) x
    · have hB : M - M.flip = LieAlgebra.lieBracket ℂ (wittSubalgebra Γ h1) :=
        wittBilin_ext h1 fun m n ↦ by
          simp only [LinearMap.sub_apply, LinearMap.flip_apply, M, wittGradedMul_wittGen,
            add_comm n m, ← sub_smul, LieAlgebra.lieBracket_apply, lie_wittGen, hcomm m n]
      exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hB x) y

end WittNaturalGrading

/-! ### 3. Counterexamples to Printed Lemma 12 -/

noncomputable section PrintedWittCounterexample

/-- Un-factored Witt scalar table `f(m, n) = (α + n + α ε m) / (1 + ε(m + n))` omitting the
`(1 + ε n)` numerator factor and flipping the sign of `n`. -/
def printedWittCoeff (α ε : ℂ) (m n : ℤ) : ℂ :=
  (α + (n : ℂ) + α * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ)))

/-- Definitional unfolding of `printedWittCoeff`. -/
theorem printedWittCoeff_def (α ε : ℂ) (m n : ℤ) :
    printedWittCoeff α ε m n =
      (α + (n : ℂ) + α * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ))) := rfl

@[simp, grind =]
theorem printedWittCoeff_apply (α ε : ℂ) (m n : ℤ) :
    printedWittCoeff α ε m n =
      (α + (n : ℂ) + α * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ))) := rfl

/-- Whenever `1 + ε ≠ 0` and `1 + 2 ε ≠ 0`, `printedWittCoeff α ε` violates the commutator
compatibility equation `f m n - f n m = m - n`. -/
theorem not_isWittCompatibleCoeff_printedWittCoeff_of_denom_ne_zero {α ε : ℂ}
    (h1 : 1 + ε ≠ 0) (h2 : 1 + ε * 2 ≠ 0) :
    ¬ IsWittCompatibleCoeff (printedWittCoeff α ε) := by
  intro hf
  have hc1 := hf.comm 1 0; have hc2 := hf.comm 2 0
  simp only [printedWittCoeff_apply, Int.cast_zero, Int.cast_one, Int.cast_ofNat, add_zero,
    zero_add, mul_zero, mul_one, sub_zero] at hc1 hc2
  have heq1 : (α - 1) * ε = 2 := by
    have hclear : α * (1 + ε) - (α + 1) = 1 * (1 + ε) := by
      field_simp [h1] at hc1; linear_combination hc1
    linear_combination hclear
  have heq2 : (α - 2) * ε = 2 := by
    have hclear : α * (1 + ε * 2) - (α + 2) = 2 * (1 + ε * 2) := by
      field_simp [h2] at hc2; linear_combination hc2
    linear_combination (1 / 2 : ℂ) * hclear
  have hε0 : ε = 0 := by linear_combination heq1 - heq2
  rw [hε0, mul_zero] at heq1; norm_num at heq1

/-- For every `α ∈ ℂ` and every admissible `ε ∈ ℂ`, `printedWittCoeff α ε` does not satisfy
`IsWittCompatibleCoeff`. -/
theorem not_isWittCompatibleCoeff_printedWittCoeff (α ε : ℂ) (hε : IsAdmissibleEps ε) :
    ¬ IsWittCompatibleCoeff (printedWittCoeff α ε) :=
  not_isWittCompatibleCoeff_printedWittCoeff_of_denom_ne_zero
    (by simpa using hε.one_add_mul_intCast_ne_zero 1)
    (by simpa using hε.one_add_mul_intCast_ne_zero 2)

/-- For every additive subgroup `Γ ≤ ℂ` with `1 ∈ Γ`, every `α ∈ ℂ`, and every admissible
parameter `ε ∈ ℂ` (`IsAdmissibleEps ε`), the graded multiplication defined by
`printedWittCoeff α ε` is *not* a compatible left-symmetric algebra structure on
`wittSubalgebra Γ h1`. -/
theorem printedWittCoeff_never_compatible {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (α ε : ℂ) (hε : IsAdmissibleEps ε) :
    ¬ IsCompatibleLeftSymmetric (wittGradedMul h1 (printedWittCoeff α ε)) :=
  mt (isCompatibleLeftSymmetric_wittGradedMul_iff h1).mp
    (not_isWittCompatibleCoeff_printedWittCoeff α ε hε)

/-- Concrete counterexample on `Γ = ℤ ≤ ℂ` (`intAddSubgroup`) at `α = 0` and `ε = 2 / 3`
(`isAdmissibleEps_two_div_three`) showing `printedWittCoeff 0 (2 / 3)` is not compatible. -/
theorem printedWittCoeff_counterexample_zero_two_div_three :
    ¬ IsCompatibleLeftSymmetric
      (wittGradedMul one_mem_intAddSubgroup (printedWittCoeff 0 (2 / 3))) :=
  printedWittCoeff_never_compatible one_mem_intAddSubgroup 0 (2 / 3) isAdmissibleEps_two_div_three

end PrintedWittCounterexample

/-! ### 4. Repaired Lemma 12: Regular and Singular Kong–Chen–Bai Families -/

noncomputable section WittCoefficientFamilies

/-- **Regular Kong–Chen–Bai family** of graded Witt left-symmetric structure coefficients:
`f(m, n) = (1 + ε n)(α₀ - n + α₀ ε m) / (1 + ε(m + n))`. -/
def wittRegCoeff (α₀ ε : ℂ) (m n : ℤ) : ℂ :=
  (1 + ε * (n : ℂ)) * (α₀ - (n : ℂ) + α₀ * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ)))

/-- Definitional unfolding of `wittRegCoeff`. -/
theorem wittRegCoeff_def (α₀ ε : ℂ) (m n : ℤ) :
    wittRegCoeff α₀ ε m n =
      (1 + ε * (n : ℂ)) * (α₀ - (n : ℂ) + α₀ * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ))) := rfl

@[simp, grind =]
theorem wittRegCoeff_apply (α₀ ε : ℂ) (m n : ℤ) :
    wittRegCoeff α₀ ε m n =
      (1 + ε * (n : ℂ)) * (α₀ - (n : ℂ) + α₀ * ε * (m : ℂ)) / (1 + ε * ((m : ℂ) + (n : ℂ))) := rfl

/-- Specialization of `wittRegCoeff` at `ε = 0` yields `f(m, n) = α₀ - n`. -/
theorem wittRegCoeff_zero_eps (α₀ : ℂ) (m n : ℤ) :
    wittRegCoeff α₀ 0 m n = α₀ - (n : ℂ) := by simp [wittRegCoeff]

/-- Partial-fraction decomposition
`wittRegCoeff α₀ ε m n = (α₀ - n) + m n ε (1 + α₀ ε) / (1 + ε(m + n))` whenever
`1 + ε(m + n) ≠ 0`. -/
theorem wittRegCoeff_eq_add_div {α₀ ε : ℂ} {m n : ℤ}
    (hmn : 1 + ε * ((m : ℂ) + (n : ℂ)) ≠ 0) :
    wittRegCoeff α₀ ε m n =
      (α₀ - (n : ℂ)) +
        (m : ℂ) * (n : ℂ) * (ε * (1 + α₀ * ε)) / (1 + ε * ((m : ℂ) + (n : ℂ))) := by
  rw [wittRegCoeff_apply]; field_simp [hmn]; ring

/-- For any `α₀, ε ∈ ℂ` satisfying `∀ k : ℤ, 1 + ε k ≠ 0`, `wittRegCoeff α₀ ε` satisfies
`IsWittCompatibleCoeff`. -/
theorem isWittCompatibleCoeff_wittRegCoeff (α₀ ε : ℂ)
    (hε : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) :
    IsWittCompatibleCoeff (wittRegCoeff α₀ ε) := by
  have hd : ∀ a b : ℤ, 1 + ε * ((a : ℂ) + (b : ℂ)) ≠ 0 := fun a b ↦ by
    simpa [Int.cast_add] using hε (a + b)
  refine ⟨fun m n ↦ ?_, fun m n k ↦ ?_⟩
  · have hmn := hd m n
    rw [wittRegCoeff_apply, wittRegCoeff_apply,
      show 1 + ε * ((n : ℂ) + (m : ℂ)) = 1 + ε * ((m : ℂ) + (n : ℂ)) by ring]
    field_simp [hmn]; ring
  · have hnk := hd n k; have hmk := hd m k
    have hmn_k : 1 + ε * (((m + n : ℤ) : ℂ) + (k : ℂ)) ≠ 0 := by
      simpa [Int.cast_add, add_assoc] using hε (m + n + k)
    simp only [wittRegCoeff_apply,
      show 1 + ε * ((m : ℂ) + ((n + k : ℤ) : ℂ)) = 1 + ε * (((m + n : ℤ) : ℂ) + (k : ℂ)) by
        push_cast; ring,
      show 1 + ε * ((n : ℂ) + ((m + k : ℤ) : ℂ)) = 1 + ε * (((m + n : ℤ) : ℂ) + (k : ℂ)) by
        push_cast; ring]
    push_cast at hnk hmk hmn_k ⊢; field_simp [hnk, hmk, hmn_k]; ring

/-- For any `α₀, ε ∈ ℂ` satisfying `∀ k : ℤ, 1 + ε k ≠ 0`, `wittGradedMul h1 (wittRegCoeff α₀ ε)`
is a compatible left-symmetric algebra structure on `wittSubalgebra Γ h1`. -/
theorem isCompatibleLeftSymmetric_wittRegCoeff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (α₀ ε : ℂ) (hε : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) :
    IsCompatibleLeftSymmetric (wittGradedMul h1 (wittRegCoeff α₀ ε)) :=
  (isCompatibleLeftSymmetric_wittGradedMul_iff h1).mpr (isWittCompatibleCoeff_wittRegCoeff α₀ ε hε)

/-- Admissible-parameter specialization of `isWittCompatibleCoeff_wittRegCoeff`. -/
theorem isWittCompatibleCoeff_wittRegCoeff_of_admissible (α₀ ε : ℂ) (hε : IsAdmissibleEps ε) :
    IsWittCompatibleCoeff (wittRegCoeff α₀ ε) :=
  isWittCompatibleCoeff_wittRegCoeff α₀ ε hε.one_add_mul_intCast_ne_zero

/-- Admissible-parameter specialization of `isCompatibleLeftSymmetric_wittRegCoeff`. -/
theorem isCompatibleLeftSymmetric_wittRegCoeff_of_admissible {Γ : AddSubgroup ℂ}
    (h1 : (1 : ℂ) ∈ Γ) (α₀ ε : ℂ) (hε : IsAdmissibleEps ε) :
    IsCompatibleLeftSymmetric (wittGradedMul h1 (wittRegCoeff α₀ ε)) :=
  isCompatibleLeftSymmetric_wittRegCoeff h1 α₀ ε hε.one_add_mul_intCast_ne_zero

/-- At `ε = 0`, `wittRegCoeff α₀ 0` (`f(m, n) = α₀ - n`) satisfies `IsWittCompatibleCoeff`,
showing that `ε = 0` also yields compatible graded Witt structures. -/
theorem isWittCompatibleCoeff_wittRegCoeff_zero (α₀ : ℂ) :
    IsWittCompatibleCoeff (wittRegCoeff α₀ 0) :=
  isWittCompatibleCoeff_wittRegCoeff α₀ 0 (by simp)

/-- At `ε = 0`, `wittGradedMul h1 (wittRegCoeff α₀ 0)` is a compatible left-symmetric algebra
structure on `wittSubalgebra Γ h1`. -/
theorem isCompatibleLeftSymmetric_wittRegCoeff_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (α₀ : ℂ) :
    IsCompatibleLeftSymmetric (wittGradedMul h1 (wittRegCoeff α₀ 0)) :=
  isCompatibleLeftSymmetric_wittRegCoeff h1 α₀ 0 (by simp)

/-- **Singular integer-line Kong–Chen–Bai family** of graded Witt left-symmetric structure
coefficients: `f(m, n) = (k₀ - n) + δ_{m+n, k₀} β₀ (k₀ - m)(k₀ - n)`. -/
def wittSingCoeff (k₀ : ℤ) (β₀ : ℂ) (m n : ℤ) : ℂ :=
  ((k₀ : ℂ) - (n : ℂ)) +
    if m + n = k₀ then β₀ * ((k₀ : ℂ) - (m : ℂ)) * ((k₀ : ℂ) - (n : ℂ)) else 0

/-- Definitional unfolding of `wittSingCoeff`. -/
theorem wittSingCoeff_def (k₀ : ℤ) (β₀ : ℂ) (m n : ℤ) :
    wittSingCoeff k₀ β₀ m n =
      ((k₀ : ℂ) - (n : ℂ)) +
        if m + n = k₀ then β₀ * ((k₀ : ℂ) - (m : ℂ)) * ((k₀ : ℂ) - (n : ℂ)) else 0 := rfl

@[simp, grind =]
theorem wittSingCoeff_apply (k₀ : ℤ) (β₀ : ℂ) (m n : ℤ) :
    wittSingCoeff k₀ β₀ m n =
      ((k₀ : ℂ) - (n : ℂ)) +
        if m + n = k₀ then β₀ * ((k₀ : ℂ) - (m : ℂ)) * ((k₀ : ℂ) - (n : ℂ)) else 0 := rfl

/-- Equivalent product form `wittSingCoeff k₀ β₀ m n = (k₀ - n) + δ_{m+n, k₀} β₀ m n`, since
`m + n = k₀` implies `(k₀ - m)(k₀ - n) = n m = m n`. -/
theorem wittSingCoeff_eq_add_ite_mul (k₀ : ℤ) (β₀ : ℂ) (m n : ℤ) :
    wittSingCoeff k₀ β₀ m n =
      ((k₀ : ℂ) - (n : ℂ)) + if m + n = k₀ then β₀ * (m : ℂ) * (n : ℂ) else 0 := by
  rw [wittSingCoeff_apply]; split_ifs with h
  · rw [show (k₀ : ℂ) = (m : ℂ) + (n : ℂ) by exact_mod_cast h.symm]; ring
  · rfl

/-- For every `k₀ ∈ ℤ` and `β₀ ∈ ℂ`, `wittSingCoeff k₀ β₀` satisfies `IsWittCompatibleCoeff`. -/
theorem isWittCompatibleCoeff_wittSingCoeff (k₀ : ℤ) (β₀ : ℂ) :
    IsWittCompatibleCoeff (wittSingCoeff k₀ β₀) := by
  let δ : ℤ → ℂ := fun s ↦ if s = k₀ then β₀ else 0
  have hform : ∀ a b : ℤ,
      wittSingCoeff k₀ β₀ a b = ((k₀ : ℂ) - (b : ℂ)) + (a : ℂ) * (b : ℂ) * δ (a + b) := by
    intro a b; rw [wittSingCoeff_eq_add_ite_mul]; simp only [δ]; split_ifs <;> ring
  have hkill1 : ∀ s : ℤ, ((k₀ : ℂ) - (s : ℂ)) * δ s = 0 := by
    intro s; simp only [δ]; split_ifs with hs; · subst hs; ring
    · ring
  have hkill2 : ∀ a s : ℤ, (a : ℂ) * δ s * δ (a + s) = 0 := by
    intro a s; simp only [δ]; split_ifs with h1 h2
    · obtain rfl : a = 0 := by omega
      simp
    · ring
    · ring
    · ring
  refine ⟨fun m n ↦ ?_, fun m n k ↦ ?_⟩
  · rw [hform m n, hform n m, add_comm n m]; ring
  · have hprod : ∀ a b : ℤ,
        wittSingCoeff k₀ β₀ b k * wittSingCoeff k₀ β₀ a (b + k) =
          ((k₀ : ℂ) - (k : ℂ)) * ((k₀ : ℂ) - ((b + k : ℤ) : ℂ)) +
            ((k₀ : ℂ) - (k : ℂ)) * (a : ℂ) * ((b + k : ℤ) : ℂ) * δ (a + (b + k)) := by
      intro a b; rw [hform b k, hform a (b + k)]
      linear_combination (b : ℂ) * (k : ℂ) * hkill1 (b + k) +
        (b : ℂ) * (k : ℂ) * ((b + k : ℤ) : ℂ) * hkill2 a (b + k)
    rw [hprod m n, hprod n m, hform (m + n) k, show n + (m + k) = m + (n + k) by omega,
      add_assoc m n k]
    have hmatch : ((k₀ : ℂ) - (k : ℂ)) * δ (m + (n + k)) =
        (((m + n : ℤ) : ℂ)) * δ (m + (n + k)) := by
      have z := hkill1 (m + (n + k)); push_cast at z ⊢; linear_combination z
    push_cast at hmatch ⊢
    linear_combination ((m : ℂ) - (n : ℂ)) * (k : ℂ) * hmatch

/-- For every `k₀ ∈ ℤ` and `β₀ ∈ ℂ`, `wittGradedMul h1 (wittSingCoeff k₀ β₀)` is a compatible
left-symmetric algebra structure on `wittSubalgebra Γ h1`. -/
theorem isCompatibleLeftSymmetric_wittSingCoeff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (k₀ : ℤ) (β₀ : ℂ) :
    IsCompatibleLeftSymmetric (wittGradedMul h1 (wittSingCoeff k₀ β₀)) :=
  (isCompatibleLeftSymmetric_wittGradedMul_iff h1).mpr (isWittCompatibleCoeff_wittSingCoeff k₀ β₀)

end WittCoefficientFamilies

/-! ### 5. Complete `↔` Classification of Compatible Witt Coefficients -/

noncomputable section WittClassificationProof

/-- Coefficient involution `f ↦ (m, n) ↦ -f(-m, -n)` induced by `L_{m,0} ↦ -L_{-m,0}`. -/
def invWittCoeff (f : ℤ → ℤ → ℂ) (m n : ℤ) : ℂ := -f (-m) (-n)

/-- Definitional unfolding of `invWittCoeff`. -/
theorem invWittCoeff_def (f : ℤ → ℤ → ℂ) (m n : ℤ) :
    invWittCoeff f m n = -f (-m) (-n) := rfl

@[simp, grind =]
theorem invWittCoeff_apply (f : ℤ → ℤ → ℂ) (m n : ℤ) :
    invWittCoeff f m n = -f (-m) (-n) := rfl

/-- `invWittCoeff` is an involution on scalar tables `ℤ → ℤ → ℂ`. -/
theorem invWittCoeff_invWittCoeff (f : ℤ → ℤ → ℂ) :
    invWittCoeff (invWittCoeff f) = f := by ext m n; simp [invWittCoeff]

/-- `invWittCoeff` preserves `IsWittCompatibleCoeff`. -/
theorem isWittCompatibleCoeff_invWittCoeff {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) :
    IsWittCompatibleCoeff (invWittCoeff f) := by
  refine ⟨fun m n ↦ ?_, fun m n k ↦ ?_⟩
  · have hc := hf.comm (-m) (-n); simp only [invWittCoeff, Int.cast_neg] at hc ⊢
    linear_combination -hc
  · have ha := hf.assoc (-m) (-n) (-k)
    rw [show -n + -k = -(n + k) by omega, show -m + -k = -(m + k) by omega,
      show -m + -n = -(m + n) by omega] at ha
    simp only [invWittCoeff, Int.cast_neg] at ha ⊢; linear_combination ha

/-- `invWittCoeff` negates both parameters of `wittRegCoeff`. -/
theorem invWittCoeff_wittRegCoeff (α₀ ε : ℂ) :
    invWittCoeff (wittRegCoeff α₀ ε) = wittRegCoeff (-α₀) (-ε) := by
  ext m n; simp only [invWittCoeff, wittRegCoeff_apply, Int.cast_neg]
  rw [show 1 + ε * (-(m : ℂ) + -(n : ℂ)) = 1 + -ε * ((m : ℂ) + (n : ℂ)) by ring,
    show (1 + ε * -(n : ℂ)) * (α₀ - -(n : ℂ) + α₀ * ε * -(m : ℂ)) =
      -((1 + -ε * (n : ℂ)) * (-α₀ - (n : ℂ) + -α₀ * -ε * (m : ℂ))) by ring, neg_div, neg_neg]

/-- `invWittCoeff` negates both parameters of `wittSingCoeff`. -/
theorem invWittCoeff_wittSingCoeff (k₀ : ℤ) (β₀ : ℂ) :
    invWittCoeff (wittSingCoeff k₀ β₀) = wittSingCoeff (-k₀) (-β₀) := by
  ext m n; rw [invWittCoeff, wittSingCoeff_eq_add_ite_mul, wittSingCoeff_eq_add_ite_mul]
  simp only [Int.cast_neg]
  by_cases h : m + n = -k₀
  · simp [h, show -m + -n = k₀ by omega]; ring
  · simp [h, show -m + -n ≠ k₀ by omega]; ring

/-! #### Step A: Boundary Values `f m 0 = f 0 0` and `f 0 n = f 0 0 - n` -/

/-- Compatibility forces the `n = 0` column to be constant: `f m 0 = f 0 0`. -/
theorem wittCoeff_zero_right {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (m : ℤ) :
    f m 0 = f 0 0 := by
  let a₀ : ℂ := f 0 0; let h : ℤ → ℤ → ℂ := fun x y ↦ f x y + (y : ℂ)
  have hsymm : ∀ x y : ℤ, h x y = h y x := fun x y ↦ by
    simp only [h]; linear_combination hf.comm x y
  have h00 : h 0 0 = a₀ := by simp [h, a₀]
  have hH3 : ∀ x y : ℤ, (h y 0 - h x 0) * h x y =
      ((x : ℂ) - (y : ℂ)) * h (x + y) 0 + (y : ℂ) * h y 0 - (x : ℂ) * h x 0 := by
    intro x y; have ha := hf.assoc x y 0; simp only [add_zero] at ha
    have hf5 : f y x = h x y - (x : ℂ) := by rw [← hsymm y x]; simp [h]
    rw [show f y 0 = h y 0 by simp [h], show f x 0 = h x 0 by simp [h],
      show f (x + y) 0 = h (x + y) 0 by simp [h], show f x y = h x y - (y : ℂ) by simp [h],
      hf5] at ha
    linear_combination ha
  have hdic : ∀ x : ℤ, h x 0 = a₀ ∨ h x 0 = 0 := fun x ↦ by
    have h0 := hH3 x 0; simp only [h00, add_zero, Int.cast_zero, sub_zero, zero_mul] at h0
    exact (mul_eq_zero.mp (show (a₀ - h x 0) * h x 0 = 0 by linear_combination h0)).imp
      (fun h1 ↦ (sub_eq_zero.mp h1).symm) id
  suffices hmain : h m 0 = a₀ by simpa [h] using hmain
  rcases eq_or_ne a₀ 0 with ha₀ | ha₀; · rcases hdic m with hm | hm <;> simp [hm, ha₀]
  rcases hdic m with hm | hm₀; · exact hm
  exfalso
  have hm_ne : m ≠ 0 := by rintro rfl; exact ha₀ (h00.symm.trans hm₀)
  have hm_cast_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hneg_zero_step : ∀ {r : ℤ}, r ≠ 0 → h r 0 = 0 → h (-r) 0 = a₀ ∧ h r (-r) = (r : ℂ) := by
    intro r hr hr0; have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have heq := hH3 r (-r)
    simp only [hr0, add_neg_cancel, h00, Int.cast_neg, sub_zero, mul_zero] at heq
    have hnr : h (-r) 0 = a₀ := (hdic (-r)).resolve_right fun h0 ↦ by
      rw [h0] at heq
      exact mul_ne_zero (mul_ne_zero two_ne_zero hrC) ha₀ (by linear_combination -heq)
    rw [hnr] at heq; have hval : a₀ * (h r (-r) - (r : ℂ)) = 0 := by linear_combination heq
    exact ⟨hnr, sub_eq_zero.mp ((mul_eq_zero.mp hval).resolve_left ha₀)⟩
  obtain ⟨h_nm, h_m_nm⟩ := hneg_zero_step hm_ne hm₀
  have h_2m_0 : h (2 * m) 0 = 0 := (hdic (2 * m)).resolve_left fun h2a ↦ by
    have heq := hH3 (2 * m) (-m)
    rw [show 2 * m + -m = m by omega, hm₀, h_nm, h2a] at heq; push_cast at heq
    have h3 : (3 : ℂ) * (m : ℂ) * a₀ = 0 := by linear_combination heq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hm_cast_ne) ha₀ h3
  have h_2m_nm : h (2 * m) (-m) = -(m : ℂ) := by
    have heq := hH3 (2 * m) (-m)
    rw [show 2 * m + -m = m by omega, hm₀, h_nm, h_2m_0] at heq; push_cast at heq
    have hval : a₀ * (h (2 * m) (-m) + (m : ℂ)) = 0 := by linear_combination heq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hval).resolve_left ha₀)
  obtain ⟨h_n2m, h_2m_n2m⟩ := hneg_zero_step (show 2 * m ≠ 0 by omega) h_2m_0
  have h_n2m' : h (-2 * m) 0 = a₀ := by simpa [neg_mul] using h_n2m
  have h_2m_n2m' : h (2 * m) (-2 * m) = 2 * (m : ℂ) := by
    simpa [neg_mul, Int.cast_mul] using h_2m_n2m
  have h_3m_0 : h (3 * m) 0 = 0 := (hdic (3 * m)).resolve_left fun h3a ↦ by
    have heq := hH3 (3 * m) (-m)
    rw [show 3 * m + -m = 2 * m by omega, h_2m_0, h_nm, h3a] at heq; push_cast at heq
    have h4 : (4 : ℂ) * (m : ℂ) * a₀ = 0 := by linear_combination heq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hm_cast_ne) ha₀ h4
  have h_3m_nm : h (3 * m) (-m) = -(m : ℂ) := by
    have heq := hH3 (3 * m) (-m)
    rw [show 3 * m + -m = 2 * m by omega, h_2m_0, h_nm, h_3m_0] at heq; push_cast at heq
    have hval : a₀ * (h (3 * m) (-m) + (m : ℂ)) = 0 := by linear_combination heq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hval).resolve_left ha₀)
  have h_3m_n2m : h (3 * m) (-2 * m) = -2 * (m : ℂ) := by
    have heq := hH3 (3 * m) (-2 * m)
    rw [show 3 * m + -2 * m = m by omega, hm₀, h_n2m', h_3m_0] at heq; push_cast at heq
    have hval : a₀ * (h (3 * m) (-2 * m) + 2 * (m : ℂ)) = 0 := by linear_combination heq
    linear_combination (mul_eq_zero.mp hval).resolve_left ha₀
  have hf_eq : ∀ x y : ℤ, f x y = h x y - (y : ℂ) := fun x y ↦ by simp [h]
  have hc_1 : (3 : ℂ) * h m m = (m : ℂ) := by
    have ha := hf.assoc m (-m) m
    rw [show -m + m = 0 by omega, show m + m = 2 * m by omega, show m + -m = 0 by omega] at ha
    simp only [hf_eq, hsymm (-m) m, h_m_nm, hm₀, hsymm (-m) (2 * m), h_2m_nm, hsymm 0 m] at ha
    push_cast at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (m : ℂ) * ((3 : ℂ) * h m m - (m : ℂ)) = 0 by linear_combination ha)).resolve_left
      hm_cast_ne)
  have hc_2 : (2 : ℂ) * h (2 * m) m = (m : ℂ) := by
    have ha := hf.assoc (2 * m) (-m) m
    rw [show -m + m = 0 by omega, show 2 * m + m = 3 * m by omega,
      show 2 * m + -m = m by omega] at ha
    simp only [hf_eq, hsymm (-m) m, h_m_nm, h_2m_0, hsymm (-m) (3 * m), h_3m_nm] at ha
    push_cast at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (m : ℂ) *
      ((2 : ℂ) * h (2 * m) m - (m : ℂ)) = 0 by linear_combination ha + (m : ℂ) * hc_1)).resolve_left
      (mul_ne_zero two_ne_zero hm_cast_ne))
  have hc_3 : (5 : ℂ) * h m (2 * m) = (m : ℂ) := by
    have ha := hf.assoc m (-2 * m) (2 * m)
    rw [show -2 * m + 2 * m = 0 by omega, show m + 2 * m = 3 * m by omega,
      show m + -2 * m = -m by omega] at ha
    simp only [hf_eq, hsymm (-2 * m) (2 * m), h_2m_n2m', hm₀, hsymm (-2 * m) (3 * m),
      h_3m_n2m, hsymm (-m) (2 * m), h_2m_nm] at ha; push_cast at ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m : ℂ) * ((5 : ℂ) * h m (2 * m) - (m : ℂ)) = 0 by
      linear_combination ha)).resolve_left hm_cast_ne)
  have h3m : (3 : ℂ) * (m : ℂ) = 0 := by
    linear_combination -(5 : ℂ) * hc_2 + (2 : ℂ) * hc_3 + (10 : ℂ) * hsymm (2 * m) m
  exact mul_ne_zero (by norm_num) hm_cast_ne h3m

/-- Compatibility forces the `m = 0` row to be linear: `f 0 n = f 0 0 - n`. -/
theorem wittCoeff_zero_left {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (n : ℤ) :
    f 0 n = f 0 0 - (n : ℂ) := by
  have hc := hf.comm n 0; rw [wittCoeff_zero_right hf n, Int.cast_zero, sub_zero] at hc
  linear_combination -hc

/-! #### Step B: Extraction of `φ : ℤ → ℂ` on Rows `±1` and Adjacency Identity -/

/-- Auxiliary sequence `φ : ℤ → ℂ` encoding rows `±1` of `f`. -/
def wittPhi (f : ℤ → ℤ → ℂ) (s : ℤ) : ℂ :=
  if s = 1 then -(f (-1) 2 - (f 0 0 - 2)) / 2
  else (f 1 (s - 1) - (f 0 0 - ((s : ℂ) - 1))) / ((s : ℂ) - 1)

/-- Characterization of rows `±1` of a Witt-compatible table `f` in terms of `wittPhi f`. -/
theorem wittPhi_spec {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) :
    (∀ k : ℤ, f 1 k = f 0 0 - (k : ℂ) + (k : ℂ) * wittPhi f (k + 1)) ∧
      (∀ k : ℤ, f (-1) k = f 0 0 - (k : ℂ) - (k : ℂ) * wittPhi f (k - 1)) := by
  let a₀ : ℂ := f 0 0; let F : ℤ → ℤ → ℂ := fun m n ↦ f m n - (a₀ - (n : ℂ))
  have hFsymm : ∀ m n : ℤ, F m n = F n m := fun m n ↦ by
    simp only [F]; linear_combination hf.comm m n
  have hF0 : ∀ m : ℤ, F m 0 = 0 := fun m ↦ by simp [F, a₀, wittCoeff_zero_right hf m]
  let X : ℤ → ℂ := fun s ↦ F 1 (s - 1); let Y : ℤ → ℂ := fun s ↦ F (-1) (s + 1)
  let G : ℤ → ℂ := fun s ↦ ((s : ℂ) + 1) * X s + ((s : ℂ) - 1) * Y s
  have hG_step : ∀ s : ℤ, G s = G (s - 1) := fun s ↦ by
    have eq1 := hf.assoc s 1 (-1); have eq2 := hf.assoc (s - 1) (-1) 1
    rw [show (1 : ℤ) + -1 = 0 by omega, show s + (-1 : ℤ) = s - 1 by omega] at eq1
    rw [show (-1 : ℤ) + 1 = 0 by omega, show s - 1 + 1 = s by omega,
      show s - 1 + (-1 : ℤ) = s - 2 by omega] at eq2
    have f_m1_1 : f (-1) 1 = F 1 (-1) + a₀ - 1 := by
      simp only [F]; linear_combination hf.comm (-1) 1
    have f_s_m1 : f s (-1) = Y (s - 1) + a₀ + 1 := by
      simp only [Y, sub_add_cancel, F]; linear_combination hf.comm s (-1)
    have f_sm1_1 : f (s - 1) 1 = X s + a₀ - 1 := by
      simp only [X, F]; linear_combination hf.comm (s - 1) 1
    have f_sp1_m1 : f (s + 1) (-1) = Y s + a₀ + 1 := by
      simp only [Y, F]; linear_combination hf.comm (s + 1) (-1)
    have f_sm2_1 : f (s - 2) 1 = X (s - 1) + a₀ - 1 := by
      simp only [X, show s - 1 - 1 = s - 2 by omega, F]; linear_combination hf.comm (s - 2) 1
    rw [show f 1 (-1) = F 1 (-1) + a₀ + 1 by simp [F]; ring, wittCoeff_zero_right hf s, f_s_m1,
      show f 1 (s - 1) = X s + a₀ - (s : ℂ) + 1 by simp [X, F]; ring, f_sp1_m1] at eq1
    rw [f_m1_1, wittCoeff_zero_right hf (s - 1), f_sm1_1,
      show f (-1) s = Y (s - 1) + a₀ - (s : ℂ) by simp [Y, sub_add_cancel, F]; ring,
      f_sm2_1] at eq2
    simp only [G]; push_cast at eq1 eq2 ⊢; linear_combination -eq1 + eq2
  have hG_zero : ∀ s : ℤ, G s = 0 := fun s ↦ by
    induction s using Int.induction_on with
    | zero =>
      simp only [G, X, Y, Int.cast_zero, zero_add, zero_sub, one_mul, neg_one_mul]
      exact sub_eq_zero.mpr (hFsymm 1 (-1))
    | succ n ih => have hs := hG_step (n + 1); rw [add_sub_cancel_right] at hs; exact hs.trans ih
    | pred n ih => exact (hG_step (-n)).symm.trans ih
  have hXY : ∀ s : ℤ, X s = ((s : ℂ) - 1) * wittPhi f s ∧ Y s = -((s : ℂ) + 1) * wittPhi f s := by
    intro s; by_cases hs : s = 1
    · subst hs; refine ⟨by simpa [X] using hF0 1, ?_⟩
      simp only [wittPhi, ↓reduceIte, Y, F, a₀]; norm_num; ring
    · have hsC : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs)
      have hXs : X s = ((s : ℂ) - 1) * wittPhi f s := by
        simp only [wittPhi, hs, ↓reduceIte, X, F, a₀, Int.cast_sub, Int.cast_one]
        exact (mul_div_cancel₀ _ hsC).symm
      have hGs := hG_zero s; simp only [G, hXs] at hGs
      refine ⟨hXs, by linear_combination ((mul_eq_zero.mp (show ((s : ℂ) - 1) *
        (Y s + ((s : ℂ) + 1) * wittPhi f s) = 0 by linear_combination hGs)).resolve_left hsC)⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := (hXY (k + 1)).1
    simp only [X, F, a₀, add_sub_cancel_right, Int.cast_add, Int.cast_one] at hk
    linear_combination hk
  · have hk := (hXY (k - 1)).2
    simp only [Y, F, a₀, sub_add_cancel, Int.cast_sub, Int.cast_one] at hk
    linear_combination hk

/-- Column `n = 1` expression of a Witt-compatible table `f` in terms of `wittPhi f`. -/
theorem wittCoeff_col_one {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (m : ℤ) :
    f m 1 = f 0 0 - 1 + (m : ℂ) * wittPhi f (m + 1) := by
  linear_combination hf.comm m 1 + (wittPhi_spec hf).1 m

/-- Column `n = -1` expression of a Witt-compatible table `f` in terms of `wittPhi f`. -/
theorem wittCoeff_col_neg_one {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (m : ℤ) :
    f m (-1) = f 0 0 + 1 - (m : ℂ) * wittPhi f (m - 1) := by
  have hc := hf.comm m (-1); have hr := (wittPhi_spec hf).2 m; push_cast at hc hr
  linear_combination hc + hr

/-- Two-step quadratic adjacency relation satisfied by `wittPhi f`. -/
theorem wittPhi_adj {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (s : ℤ) :
    (s : ℂ) * ((s : ℂ) - 1) * wittPhi f s * wittPhi f (s - 1) -
        ((s : ℂ) - 1) * (f 0 0 - (s : ℂ)) * wittPhi f s +
        (s : ℂ) * (f 0 0 - (s : ℂ) + 1) * wittPhi f (s - 1) - f 0 0 * wittPhi f 0 = 0 := by
  have eq2 := hf.assoc (s - 1) (-1) 1
  rw [show (-1 : ℤ) + 1 = 0 by omega, show s - 1 + 1 = s by omega,
    show s - 1 + (-1 : ℤ) = s - 2 by omega] at eq2
  have t5 : f (s - 2) 1 = f 0 0 - 1 + ((s : ℂ) - 2) * wittPhi f (s - 1) := by
    have h := wittCoeff_col_one hf (s - 2)
    rw [show s - 2 + 1 = s - 1 by omega] at h; push_cast at h; simpa [sub_sub] using h
  rw [show f (-1) 1 = f 0 0 - 1 - wittPhi f 0 by simpa using (wittPhi_spec hf).2 1,
    wittCoeff_zero_right hf (s - 1),
    show f (s - 1) 1 = f 0 0 - 1 + ((s : ℂ) - 1) * wittPhi f s by
      simpa [sub_add_cancel] using wittCoeff_col_one hf (s - 1),
    (wittPhi_spec hf).2 s, t5] at eq2
  push_cast at eq2; linear_combination eq2

/-- Compatibility of `wittPhi` with the coefficient involution `invWittCoeff`. -/
theorem wittPhi_invWittCoeff {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (s : ℤ) :
    wittPhi (invWittCoeff f) s = -wittPhi f (-s) := by
  by_cases hs : s = 1
  · subst hs
    have lhs_eq : 2 * wittPhi (invWittCoeff f) 1 = f 1 (-2) - f 0 0 - 2 := by
      simp [wittPhi, invWittCoeff]; ring
    have hf1 : f 1 (-2) = f 0 0 + 2 - 2 * wittPhi f (-1) := by
      have h := (wittPhi_spec hf).1 (-2)
      rw [show (-2 : ℤ) + 1 = -1 by rfl] at h; push_cast at h; linear_combination h
    linear_combination (1 / 2 : ℂ) * (lhs_eq + hf1)
  · have hsC : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs)
    have hfm1 : f (-1) (1 - s) = f 0 0 - (1 - (s : ℂ)) - (1 - (s : ℂ)) * wittPhi f (-s) := by
      have h := (wittPhi_spec hf).2 (1 - s)
      rw [show 1 - s - 1 = -s by omega] at h; push_cast at h; exact h
    simp only [wittPhi, hs, ↓reduceIte, invWittCoeff, show -(s - 1) = 1 - s by omega, neg_zero,
      hfm1]
    field_simp [hsC]; ring

/-! #### Step C: Uniqueness of `f` from Rows `1` and `-1` -/

/-- Either `f 1 1 ≠ 0` or `f (-1) (-1) ≠ 0` for every Witt-compatible table `f`. -/
theorem wittCoeff_one_one_or_neg_one_ne_zero {f : ℤ → ℤ → ℂ}
    (hf : IsWittCompatibleCoeff f) : f 1 1 ≠ 0 ∨ f (-1) (-1) ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨h11, hm11⟩ := hboth; let a₀ := f 0 0
  have eq_pos := hf.assoc 2 1 (-1); have eq_neg := hf.assoc (-2) (-1) 1
  rw [show (1 : ℤ) + -1 = 0 by rfl, show (2 : ℤ) + -1 = 1 by rfl, show (2 : ℤ) + 1 = 3 by rfl,
    wittCoeff_zero_right hf 2, h11] at eq_pos
  rw [show (-1 : ℤ) + 1 = 0 by rfl, show (-2 : ℤ) + 1 = -1 by rfl,
    show (-2 : ℤ) + -1 = -3 by rfl, wittCoeff_zero_right hf (-2), hm11] at eq_neg
  have hf11 : (0 : ℂ) = a₀ - 1 + wittPhi f 2 := by
    rw [← h11]; simpa [a₀] using (wittPhi_spec hf).1 1
  have hfm11 : (0 : ℂ) = a₀ + 1 + wittPhi f (-2) := by
    rw [← hm11]; have h := (wittPhi_spec hf).2 (-1)
    rw [show (-1 : ℤ) - 1 = -2 by rfl] at h; push_cast at h; linear_combination h
  have hf3m1 : f 3 (-1) = a₀ + 1 - 3 * wittPhi f 2 := by simpa [a₀] using wittCoeff_col_neg_one hf 3
  have hfm31 : f (-3) 1 = a₀ - 1 - 3 * wittPhi f (-2) := by
    have h := wittCoeff_col_one hf (-3)
    rw [show (-3 : ℤ) + 1 = -2 by rfl] at h; push_cast at h; linear_combination h
  have hc1m1 : f 1 (-1) - f (-1) 1 = 2 := by have hc := hf.comm 1 (-1); norm_num at hc; exact hc
  change f 1 (-1) * a₀ - f 2 (-1) * 0 = ((2 : ℤ) - (1 : ℤ)) * f 3 (-1) at eq_pos
  change f (-1) 1 * a₀ - f (-2) 1 * 0 = ((-2 : ℤ) - (-1 : ℤ)) * f (-3) 1 at eq_neg
  push_cast at eq_pos eq_neg
  have ha0 : (6 : ℂ) * a₀ = 0 := by
    linear_combination -eq_pos + eq_neg + a₀ * hc1m1 - hf3m1 - (3 : ℂ) * hf11 - hfm31 -
      (3 : ℂ) * hfm11
  have ha0_eq : a₀ = 0 := (mul_eq_zero.mp ha0).resolve_left (by norm_num)
  have hcomb : f 1 (-1) * a₀ - 4 * a₀ + 2 = 0 := by
    linear_combination eq_pos + hf3m1 + (3 : ℂ) * hf11
  rw [ha0_eq] at hcomb; exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination hcomb)

private theorem eq_of_isWittCompatibleCoeff_of_f11_ne_zero {f₁ f₂ : ℤ → ℤ → ℂ}
    (hf₁ : IsWittCompatibleCoeff f₁) (hf₂ : IsWittCompatibleCoeff f₂)
    (h1 : f₁ 1 = f₂ 1) (hm1 : f₁ (-1) = f₂ (-1)) (hf11 : f₁ 1 1 ≠ 0) : f₁ = f₂ := by
  have ha0 : f₁ 0 0 = f₂ 0 0 := by
    rw [← wittCoeff_zero_right hf₁ 1, ← wittCoeff_zero_right hf₂ 1, congr_fun h1 0]
  have hrow0 : ∀ k : ℤ, f₁ 0 k = f₂ 0 k := fun k ↦ by
    rw [wittCoeff_zero_left hf₁ k, wittCoeff_zero_left hf₂ k, ha0]
  have hcol0 : ∀ m : ℤ, f₁ m 0 = f₂ m 0 := fun m ↦ by
    rw [wittCoeff_zero_right hf₁ m, wittCoeff_zero_right hf₂ m, ha0]
  have hcol_eq : ∀ {n : ℤ}, (∀ k : ℤ, f₁ n k = f₂ n k) → ∀ m : ℤ, f₁ m n = f₂ m n := by
    intro n hrow m; linear_combination hf₁.comm m n - hf₂.comm m n + hrow m
  have hcol1 : ∀ m : ℤ, f₁ m 1 = f₂ m 1 := hcol_eq (congr_fun h1)
  have hrow2 : ∀ k : ℤ, f₁ 2 k = f₂ 2 k := by
    have hcol2 : ∀ k : ℤ, f₁ k 2 = f₂ k 2 := fun k ↦ by
      have e1 := hf₁.assoc k 1 1; have e2 := hf₂.assoc k 1 1
      rw [show (1 : ℤ) + 1 = 2 from rfl, congr_fun h1 1, hcol1 k, congr_fun h1 (k + 1),
        hcol1 (k + 1)] at e1
      rw [show (1 : ℤ) + 1 = 2 from rfl] at e2
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show f₂ 1 1 * (f₁ k 2 - f₂ k 2) = 0 by linear_combination e1 - e2)).resolve_left
        (congr_fun h1 1 ▸ hf11))
    exact fun k ↦ by linear_combination hf₁.comm 2 k - hf₂.comm 2 k + hcol2 k
  have hpos : ∀ d : ℕ, ∀ k : ℤ, f₁ ((d : ℤ) + 2) k = f₂ ((d : ℤ) + 2) k := fun d ↦ by
    induction d with
    | zero => simpa using hrow2
    | succ d ih =>
      intro k; let m : ℤ := (d : ℤ) + 2; have e1 := hf₁.assoc m 1 k; have e2 := hf₂.assoc m 1 k
      rw [add_comm 1 k, congr_fun h1 k, ih (k + 1), ih k, congr_fun h1 (m + k)] at e1
      rw [add_comm 1 k] at e2; rw [show m + 1 = (↑(d + 1) : ℤ) + 2 by simp [m]; omega] at e1 e2
      have hne : (m : ℂ) - 1 ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by simp [m]; omega)
      have hdiff : ((m : ℂ) - 1) * (f₁ (↑(d + 1) + 2) k - f₂ (↑(d + 1) + 2) k) = 0 := by
        linear_combination -e1 + e2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hge_m1 : ∀ {m : ℤ}, -1 ≤ m → ∀ k : ℤ, f₁ m k = f₂ m k := fun {m} hm k ↦ by
    rcases eq_or_ne m (-1) with rfl | _; · exact congr_fun hm1 k
    rcases eq_or_ne m 0 with rfl | _; · exact hrow0 k
    rcases eq_or_ne m 1 with rfl | _; · exact congr_fun h1 k
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (d : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
    exact hpos d k
  have hcol_ge_m1 : ∀ {n : ℤ}, -1 ≤ n → ∀ m : ℤ, f₁ m n = f₂ m n := fun hn ↦ hcol_eq (hge_m1 hn)
  have hrow_m2_neg : ∀ d : ℕ, f₁ (-2) (-2 - (d : ℤ)) = f₂ (-2) (-2 - (d : ℤ)) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      let k : ℤ := -2 - (d : ℤ)
      have hk_p2 : f₁ (-2) (k + 2) = f₂ (-2) (k + 2) := by
        rcases Nat.lt_or_ge d 2 with hd2 | hd2
        · exact hcol_ge_m1 (by simp [k]; omega) (-2)
        · obtain ⟨d', rfl⟩ : ∃ d' : ℕ, d = d' + 2 := ⟨d - 2, by omega⟩
          rw [show k + 2 = -2 - (d' : ℤ) by simp [k]; omega]; exact ih d' (by omega)
      have eA1 := hf₁.assoc (k - 2) (-2) 2; have eA2 := hf₂.assoc (k - 2) (-2) 2
      rw [show (-2 : ℤ) + 2 = 0 by rfl, show k - 2 + 2 = k by omega] at eA1 eA2
      have c2_ge : (-1 : ℤ) ≤ 2 := by omega
      rw [hcol_ge_m1 c2_ge (-2), hcol0 (k - 2), hcol_ge_m1 c2_ge (k - 2),
        hcol_ge_m1 c2_ge (k - 2 + -2)] at eA1
      have hmulA : f₂ (k - 2) 2 * (f₁ (-2) k - f₂ (-2) k) = 0 := by linear_combination -eA1 + eA2
      have eB1 := hf₁.assoc 2 (-2) k; have eB2 := hf₂.assoc 2 (-2) k
      rw [show (-2 : ℤ) + k = k - 2 by omega, show (2 : ℤ) + k = k + 2 by omega,
        show (2 : ℤ) + -2 = 0 by rfl] at eB1 eB2
      rw [hrow2 (k - 2), hrow2 k, hk_p2, hrow0 k] at eB1
      have hmulB : f₂ 2 (k - 2) * (f₁ (-2) k - f₂ (-2) k) = 0 := by linear_combination eB1 - eB2
      have hc2k := hf₂.comm 2 (k - 2); push_cast at hc2k
      have hdiff : ((4 : ℂ) - (k : ℂ)) * (f₁ (-2) k - f₂ (-2) k) = 0 := by
        linear_combination hmulB - hmulA - (f₁ (-2) k - f₂ (-2) k) * hc2k
      have h4k : (4 : ℂ) - (k : ℂ) ≠ 0 := by
        exact_mod_cast (show (4 : ℤ) - k ≠ 0 by simp [k]; omega)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h4k)
  have hrow_m2 : ∀ k : ℤ, f₁ (-2) k = f₂ (-2) k := fun k ↦ by
    by_cases hk : -1 ≤ k; · exact hcol_ge_m1 hk (-2)
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = -2 - (d : ℤ) := ⟨(-2 - k).toNat, by omega⟩; exact hrow_m2_neg d
  have hneg : ∀ d : ℕ, ∀ k : ℤ, f₁ (-2 - (d : ℤ)) k = f₂ (-2 - (d : ℤ)) k := fun d ↦ by
    induction d with
    | zero => simpa using hrow_m2
    | succ d ih =>
      intro k; let m : ℤ := -2 - (d : ℤ)
      have e1 := hf₁.assoc m (-1) k; have e2 := hf₂.assoc m (-1) k
      rw [show (-1 : ℤ) + k = k - 1 by omega, congr_fun hm1 k, ih (k - 1), ih k,
        congr_fun hm1 (m + k)] at e1
      rw [show (-1 : ℤ) + k = k - 1 by omega] at e2
      rw [show m + -1 = -2 - (↑(d + 1) : ℤ) by simp [m]; omega] at e1 e2
      have hne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by simp [m]; omega)
      have hdiff : ((m : ℂ) + 1) * (f₁ (-2 - ↑(d + 1)) k - f₂ (-2 - ↑(d + 1)) k) = 0 := by
        linear_combination -e1 + e2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  ext m k; by_cases hm : -1 ≤ m; · exact hge_m1 hm k
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = -2 - (d : ℤ) := ⟨(-2 - m).toNat, by omega⟩; exact hneg d k

/-- Two Witt-compatible tables agreeing on rows `1` and `-1` are equal everywhere. -/
theorem eq_of_isWittCompatibleCoeff_of_eq_one_neg_one {f₁ f₂ : ℤ → ℤ → ℂ}
    (hf₁ : IsWittCompatibleCoeff f₁) (hf₂ : IsWittCompatibleCoeff f₂)
    (h1 : f₁ 1 = f₂ 1) (hm1 : f₁ (-1) = f₂ (-1)) : f₁ = f₂ := by
  rcases wittCoeff_one_one_or_neg_one_ne_zero hf₁ with hf11 | hfm11
  · exact eq_of_isWittCompatibleCoeff_of_f11_ne_zero hf₁ hf₂ h1 hm1 hf11
  · have hEq := eq_of_isWittCompatibleCoeff_of_f11_ne_zero
      (isWittCompatibleCoeff_invWittCoeff hf₁) (isWittCompatibleCoeff_invWittCoeff hf₂)
      (by ext k; simp [invWittCoeff, congr_fun hm1 (-k)])
      (by ext k; simp [invWittCoeff, congr_fun h1 (-k)])
      (by simpa [invWittCoeff] using hfm11)
    rw [← invWittCoeff_invWittCoeff f₁, ← invWittCoeff_invWittCoeff f₂, hEq]


end WittClassificationProof

end Papers.arxiv_2511_10970
