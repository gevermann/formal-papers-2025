module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Alhussein, "A New Approach to
   Defining Cochain Complexes for Tri-dendriform algebra", arXiv:2512.19322 (v1),
   https://arxiv.org/abs/2512.19322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinatewise Signed-Idempotent Tridendriform Algebras and Low-Dimensional Examples

This module formalizes the tridendriform algebra examples of Section II of H. Alhussein, *A New
Approach to Defining Cochain Complexes for Tri-dendriform algebra* (`arXiv:2512.19322v1`), modeled
on coordinatewise function modules `ι → R` over a commutative ring `R`.

For any index type `ι` and commutative ring `R`, the operations
`(x ≺ y) i = x i * y i`, `(x ≻ y) i = x i * y i`, and `(x · y) i = -(x i * y i)`
satisfy all seven Loday–Ronco tridendriform identities (`signedCoord`), with associative total
product `(x ∘ y) i = x i * y i`. Specializing `ι` to `Fin 1` and `Fin 2` yields the 1-dimensional
(`oneDimExample`) and 2-dimensional (`twoDimExample`) tridendriform algebras on standard basis
vectors together with their unique coordinate decompositions, complete basis multiplication tables,
`Module.finrank` formulas, and `[Nontrivial R]` non-degeneracy witnesses.

## Main declarations

- `Papers.«arxiv-2512.19322».isTridendriformTriple_signedCoord`,
  `Papers.«arxiv-2512.19322».signedCoord`, `Papers.«arxiv-2512.19322».signedCoord_def`,
  `Papers.«arxiv-2512.19322».signedCoord_prec_apply`,
  `Papers.«arxiv-2512.19322».signedCoord_succ_apply`,
  `Papers.«arxiv-2512.19322».signedCoord_dot_apply`,
  `Papers.«arxiv-2512.19322».signedCoord_totalMul_apply`: coordinatewise signed-idempotent
  tridendriform algebra family on `ι → R` and its associative total product.
- `Papers.«arxiv-2512.19322».oneDimExample`, `Papers.«arxiv-2512.19322».oneDimExample_def`,
  `Papers.«arxiv-2512.19322».oneDimBasisVec`, `Papers.«arxiv-2512.19322».oneDimBasisVec_def`,
  `Papers.«arxiv-2512.19322».oneDimBasis`, `Papers.«arxiv-2512.19322».oneDimBasis_def`,
  `Papers.«arxiv-2512.19322».finrank_oneDim`,
  `Papers.«arxiv-2512.19322».eq_smul_oneDimBasisVec`,
  `Papers.«arxiv-2512.19322».existsUnique_smul_oneDimBasisVec`,
  `Papers.«arxiv-2512.19322».oneDimExample_prec_basis`,
  `Papers.«arxiv-2512.19322».oneDimExample_succ_basis`,
  `Papers.«arxiv-2512.19322».oneDimExample_dot_basis`,
  `Papers.«arxiv-2512.19322».oneDimExample_totalMul_basis`: 1-dimensional tridendriform algebra
  with basis `{e}` (`e ≺ e = e`, `e ≻ e = e`, `e · e = -e`) and `[Nontrivial R]` non-degeneracy
  theorems (`oneDimBasisVec_ne_zero`, `oneDimExample_prec_ne_zero`, `oneDimExample_succ_ne_zero`,
  `oneDimExample_dot_ne_zero`).
- `Papers.«arxiv-2512.19322».twoDimExample`, `Papers.«arxiv-2512.19322».twoDimExample_def`,
  `Papers.«arxiv-2512.19322».twoDimBasisVec₁`, `Papers.«arxiv-2512.19322».twoDimBasisVec₁_def`,
  `Papers.«arxiv-2512.19322».twoDimBasisVec₂`, `Papers.«arxiv-2512.19322».twoDimBasisVec₂_def`,
  `Papers.«arxiv-2512.19322».twoDimBasis`, `Papers.«arxiv-2512.19322».twoDimBasis_def`,
  `Papers.«arxiv-2512.19322».finrank_twoDim`,
  `Papers.«arxiv-2512.19322».eq_smul_twoDimBasisVec`,
  `Papers.«arxiv-2512.19322».existsUnique_smul_twoDimBasisVec`: 2-dimensional tridendriform algebra
  with basis `{e₁, e₂}`, all twelve basis multiplication identities, total multiplication
  identities, and `[Nontrivial R]` non-degeneracy theorems (`twoDimBasisVec₁_ne_zero`,
  `twoDimBasisVec₂_ne_zero`, `twoDimBasisVec₁_ne_twoDimBasisVec₂`, `twoDimExample_prec_ne_zero`,
  `twoDimExample_succ_ne_zero`, `twoDimExample_dot_ne_zero`).

## Source correspondence

- `main__2_.tex`:
  - Section II tridendriform definition and total-product associativity (lines 155–168):
    `IsTridendriformTriple`, `TridendriformAlgebra`, `TridendriformAlgebra.totalMul`,
    `TridendriformAlgebra.totalMul_assoc` (imported from
    `PaperLib.RingTheory.RotaBaxter.Tridendriform`), specialized in
    `signedCoord_totalMul_assoc`, `oneDimExample_totalMul_assoc`, and
    `twoDimExample_totalMul_assoc`.
  - Example 3 (lines 171–177, referenced in Section III, Example 8, line 1069):
    `oneDimExample`, `oneDimBasisVec`, `oneDimBasis`, `finrank_oneDim`,
    `eq_smul_oneDimBasisVec`, `existsUnique_smul_oneDimBasisVec`, `oneDimExample_prec_basis`,
    `oneDimExample_succ_basis`, `oneDimExample_dot_basis`, `oneDimExample_totalMul_basis`.
  - Example 4 (lines 179–196): `twoDimExample`, `twoDimBasisVec₁`,
    `twoDimBasisVec₂`, `twoDimBasis`, `finrank_twoDim`, `eq_smul_twoDimBasisVec`,
    `existsUnique_smul_twoDimBasisVec`, `twoDimExample_prec_basis_one_one`,
    `twoDimExample_succ_basis_one_one`, `twoDimExample_dot_basis_one_one`,
    `twoDimExample_prec_basis_two_two`, `twoDimExample_succ_basis_two_two`,
    `twoDimExample_dot_basis_two_two`, `twoDimExample_prec_basis_one_two`,
    `twoDimExample_succ_basis_one_two`, `twoDimExample_dot_basis_one_two`,
    `twoDimExample_prec_basis_two_one`, `twoDimExample_succ_basis_two_one`,
    `twoDimExample_dot_basis_two_one`, `twoDimExample_totalMul_basis_one_one`,
    `twoDimExample_totalMul_basis_two_two`, `twoDimExample_totalMul_basis_one_two`,
    `twoDimExample_totalMul_basis_two_one`.
-/

public section

namespace Papers.arxiv_2512_19322

open TridendriformAlgebra

/-! ### 1. Coordinatewise signed-idempotent tridendriform family -/

section SignedCoord

variable (R ι : Type*) [CommRing R]

/-- The triple `(LinearMap.mul R (ι → R), LinearMap.mul R (ι → R), -LinearMap.mul R (ι → R))` of
coordinatewise multiplication, coordinatewise multiplication, and negated coordinatewise
multiplication on `ι → R` satisfies all seven Loday–Ronco tridendriform identities. -/
theorem isTridendriformTriple_signedCoord :
    IsTridendriformTriple (LinearMap.mul R (ι → R)) (LinearMap.mul R (ι → R))
      (-LinearMap.mul R (ι → R)) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_,
    fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    ext i <;>
    simp only [LinearMap.mul_apply', LinearMap.neg_apply, Pi.mul_apply, Pi.add_apply,
      Pi.neg_apply] <;>
    ring

/-- Coordinatewise signed-idempotent tridendriform algebra on `ι → R` over a commutative ring `R`,
with operations `(x ≺ y) i = x i * y i`, `(x ≻ y) i = x i * y i`, and
`(x · y) i = -(x i * y i)`. -/
def signedCoord : TridendriformAlgebra R (ι → R) :=
  ofIsTridendriformTriple (LinearMap.mul R (ι → R)) (LinearMap.mul R (ι → R))
    (-LinearMap.mul R (ι → R)) (isTridendriformTriple_signedCoord R ι)

theorem signedCoord_def :
    signedCoord R ι =
      ofIsTridendriformTriple (LinearMap.mul R (ι → R)) (LinearMap.mul R (ι → R))
        (-LinearMap.mul R (ι → R)) (isTridendriformTriple_signedCoord R ι) := by rfl

@[simp, grind =] theorem signedCoord_prec (x y : ι → R) :
    (signedCoord R ι).prec x y = x * y := by rfl

@[simp, grind =] theorem signedCoord_succ (x y : ι → R) :
    (signedCoord R ι).succ x y = x * y := by rfl

@[simp, grind =] theorem signedCoord_dot (x y : ι → R) :
    (signedCoord R ι).dot x y = -(x * y) := by rfl

@[simp, grind =] theorem signedCoord_prec_apply (x y : ι → R) (i : ι) :
    (signedCoord R ι).prec x y i = x i * y i := by rfl

@[simp, grind =] theorem signedCoord_succ_apply (x y : ι → R) (i : ι) :
    (signedCoord R ι).succ x y i = x i * y i := by rfl

@[simp, grind =] theorem signedCoord_dot_apply (x y : ι → R) (i : ι) :
    (signedCoord R ι).dot x y i = -(x i * y i) := by rfl

@[grind =] theorem signedCoord_totalMul (x y : ι → R) :
    (signedCoord R ι).totalMul x y = x * y := by
  ext i
  simp only [totalMul_apply, signedCoord_prec, signedCoord_succ, signedCoord_dot, Pi.add_apply,
    Pi.mul_apply, Pi.neg_apply, add_neg_cancel_right]

@[grind =] theorem signedCoord_totalMul_apply (x y : ι → R) (i : ι) :
    (signedCoord R ι).totalMul x y i = x i * y i := by
  rw [signedCoord_totalMul, Pi.mul_apply]

/-- Total multiplication on `signedCoord R ι` is associative. -/
theorem signedCoord_totalMul_assoc (x y z : ι → R) :
    (signedCoord R ι).totalMul ((signedCoord R ι).totalMul x y) z =
      (signedCoord R ι).totalMul x ((signedCoord R ι).totalMul y z) :=
  (signedCoord R ι).totalMul_assoc x y z

end SignedCoord

/-! ### 2. One-dimensional tridendriform algebra with basis `{e}` -/

section OneDimExample

variable (R : Type*) [CommRing R]

/-- The 1-dimensional tridendriform algebra on `Fin 1 → R` with basis `{e}` (`oneDimBasisVec R`)
and operations `e ≺ e = e`, `e ≻ e = e`, and `e · e = -e`. -/
def oneDimExample : TridendriformAlgebra R (Fin 1 → R) :=
  signedCoord R (Fin 1)

theorem oneDimExample_def : oneDimExample R = signedCoord R (Fin 1) := by rfl

/-- The standard basis vector `e = Pi.single 0 1` of the 1-dimensional tridendriform algebra
`oneDimExample R`. -/
def oneDimBasisVec : Fin 1 → R :=
  Pi.single 0 1

theorem oneDimBasisVec_def : oneDimBasisVec R = Pi.single 0 1 := by rfl

@[simp, grind =] theorem oneDimBasisVec_apply_zero : oneDimBasisVec R 0 = 1 := by
  rw [oneDimBasisVec_def]
  exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ R) 0 (1 : R)

/-- Standard `R`-module basis of `Fin 1 → R` indexed by `Fin 1`, whose single basis vector at `0`
is `oneDimBasisVec R`. -/
noncomputable def oneDimBasis : Module.Basis (Fin 1) R (Fin 1 → R) :=
  Pi.basisFun R (Fin 1)

theorem oneDimBasis_def : oneDimBasis R = Pi.basisFun R (Fin 1) := by rfl

@[simp, grind =] theorem oneDimBasis_zero : oneDimBasis R 0 = oneDimBasisVec R := by
  rw [oneDimBasis_def, Pi.basisFun_apply, oneDimBasisVec_def]

@[simp, grind =] theorem oneDimBasis_repr_apply (x : Fin 1 → R) (i : Fin 1) :
    (oneDimBasis R).repr x i = x i := by
  rw [oneDimBasis_def]
  exact Pi.basisFun_repr R (Fin 1) x i

/-- Over a commutative ring `R` satisfying `StrongRankCondition`, the carrier `Fin 1 → R` of
`oneDimExample R` has `Module.finrank` equal to `1`. -/
theorem finrank_oneDim [StrongRankCondition R] : Module.finrank R (Fin 1 → R) = 1 :=
  Module.finrank_fin_fun R

/-- Every element `x : Fin 1 → R` decomposes as `x 0 • e`, with unique scalar coordinate `x 0`
along `oneDimBasisVec R`. -/
theorem eq_smul_oneDimBasisVec (x : Fin 1 → R) : x = x 0 • oneDimBasisVec R := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Pi.smul_apply, oneDimBasisVec_apply_zero, smul_eq_mul, mul_one]

@[grind =] theorem smul_oneDimBasisVec_apply_zero (c : R) :
    (c • oneDimBasisVec R) 0 = c := by
  simp only [Pi.smul_apply, oneDimBasisVec_apply_zero, smul_eq_mul, mul_one]

/-- Unique scalar decomposition of every `x : Fin 1 → R` as `c • oneDimBasisVec R`. -/
theorem existsUnique_smul_oneDimBasisVec (x : Fin 1 → R) :
    ∃! c : R, x = c • oneDimBasisVec R := by
  refine ⟨x 0, eq_smul_oneDimBasisVec R x, fun c hc ↦ ?_⟩
  have h0 := congrFun hc 0
  rw [smul_oneDimBasisVec_apply_zero] at h0
  exact h0.symm

/-- Basis identity `e ≺ e = e` in `oneDimExample R`. -/
@[simp, grind =] theorem oneDimExample_prec_basis :
    (oneDimExample R).prec (oneDimBasisVec R) (oneDimBasisVec R) = oneDimBasisVec R := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, oneDimExample_def, signedCoord_prec_apply, oneDimBasisVec_apply_zero,
    mul_one]

/-- Basis identity `e ≻ e = e` in `oneDimExample R`. -/
@[simp, grind =] theorem oneDimExample_succ_basis :
    (oneDimExample R).succ (oneDimBasisVec R) (oneDimBasisVec R) = oneDimBasisVec R := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, oneDimExample_def, signedCoord_succ_apply, oneDimBasisVec_apply_zero,
    mul_one]

/-- Basis identity `e · e = -e` in `oneDimExample R`. -/
@[simp, grind =] theorem oneDimExample_dot_basis :
    (oneDimExample R).dot (oneDimBasisVec R) (oneDimBasisVec R) = -oneDimBasisVec R := by
  ext i
  fin_cases i
  simp only [Fin.zero_eta, oneDimExample_def, signedCoord_dot_apply, oneDimBasisVec_apply_zero,
    mul_one, Pi.neg_apply]

/-- Total product identity `e ∘ e = e` in `oneDimExample R`. -/
@[grind =] theorem oneDimExample_totalMul_basis :
    (oneDimExample R).totalMul (oneDimBasisVec R) (oneDimBasisVec R) = oneDimBasisVec R := by
  rw [totalMul_apply, oneDimExample_prec_basis, oneDimExample_succ_basis,
    oneDimExample_dot_basis, add_neg_cancel_right]

/-- Associativity of the total product on `oneDimExample R`. -/
theorem oneDimExample_totalMul_assoc (x y z : Fin 1 → R) :
    (oneDimExample R).totalMul ((oneDimExample R).totalMul x y) z =
      (oneDimExample R).totalMul x ((oneDimExample R).totalMul y z) :=
  (oneDimExample R).totalMul_assoc x y z

/-- Over a nontrivial commutative ring `R`, the basis vector `e` of `oneDimExample R` is
nonzero. -/
theorem oneDimBasisVec_ne_zero [Nontrivial R] : oneDimBasisVec R ≠ 0 := by
  intro h
  have h0 : oneDimBasisVec R 0 = (0 : Fin 1 → R) 0 := congrFun h 0
  rw [oneDimBasisVec_apply_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- Over a nontrivial commutative ring `R`, the left operation `≺` of `oneDimExample R` is
nonzero. -/
theorem oneDimExample_prec_ne_zero [Nontrivial R] : (oneDimExample R).prec ≠ 0 := by
  intro h
  have he : (oneDimExample R).prec (oneDimBasisVec R) (oneDimBasisVec R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [oneDimExample_prec_basis] at he
  exact oneDimBasisVec_ne_zero R he

/-- Over a nontrivial commutative ring `R`, the right operation `≻` of `oneDimExample R` is
nonzero. -/
theorem oneDimExample_succ_ne_zero [Nontrivial R] : (oneDimExample R).succ ≠ 0 := by
  intro h
  have he : (oneDimExample R).succ (oneDimBasisVec R) (oneDimBasisVec R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [oneDimExample_succ_basis] at he
  exact oneDimBasisVec_ne_zero R he

/-- Over a nontrivial commutative ring `R`, the middle operation `·` of `oneDimExample R` is
nonzero. -/
theorem oneDimExample_dot_ne_zero [Nontrivial R] : (oneDimExample R).dot ≠ 0 := by
  intro h
  have he : (oneDimExample R).dot (oneDimBasisVec R) (oneDimBasisVec R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [oneDimExample_dot_basis, neg_eq_zero] at he
  exact oneDimBasisVec_ne_zero R he

end OneDimExample

/-! ### 3. Two-dimensional tridendriform algebra with basis `{e₁, e₂}` -/

section TwoDimExample

variable (R : Type*) [CommRing R]

/-- The 2-dimensional tridendriform algebra on `Fin 2 → R` with basis `{e₁, e₂}`
(`twoDimBasisVec₁ R`, `twoDimBasisVec₂ R`), diagonal operations `eᵢ ≺ eᵢ = eᵢ`, `eᵢ ≻ eᵢ = eᵢ`,
`eᵢ · eᵢ = -eᵢ`, and orthogonal cross-products zero for `i ≠ j`. -/
def twoDimExample : TridendriformAlgebra R (Fin 2 → R) :=
  signedCoord R (Fin 2)

theorem twoDimExample_def : twoDimExample R = signedCoord R (Fin 2) := by rfl

/-- First standard basis vector `e₁ = Pi.single 0 1` of `twoDimExample R`. -/
def twoDimBasisVec₁ : Fin 2 → R :=
  Pi.single 0 1

theorem twoDimBasisVec₁_def : twoDimBasisVec₁ R = Pi.single 0 1 := by rfl

/-- Second standard basis vector `e₂ = Pi.single 1 1` of `twoDimExample R`. -/
def twoDimBasisVec₂ : Fin 2 → R :=
  Pi.single 1 1

theorem twoDimBasisVec₂_def : twoDimBasisVec₂ R = Pi.single 1 1 := by rfl

@[simp, grind =] theorem twoDimBasisVec₁_apply_zero : twoDimBasisVec₁ R 0 = 1 := by
  rw [twoDimBasisVec₁_def]
  exact Pi.single_eq_same (M := fun _ : Fin 2 ↦ R) 0 (1 : R)

@[simp, grind =] theorem twoDimBasisVec₁_apply_one : twoDimBasisVec₁ R 1 = 0 := by
  rw [twoDimBasisVec₁_def]
  exact Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ R) (by decide : (1 : Fin 2) ≠ 0) (1 : R)

@[simp, grind =] theorem twoDimBasisVec₂_apply_zero : twoDimBasisVec₂ R 0 = 0 := by
  rw [twoDimBasisVec₂_def]
  exact Pi.single_eq_of_ne (M := fun _ : Fin 2 ↦ R) (by decide : (0 : Fin 2) ≠ 1) (1 : R)

@[simp, grind =] theorem twoDimBasisVec₂_apply_one : twoDimBasisVec₂ R 1 = 1 := by
  rw [twoDimBasisVec₂_def]
  exact Pi.single_eq_same (M := fun _ : Fin 2 ↦ R) 1 (1 : R)

/-- Standard `R`-module basis of `Fin 2 → R` indexed by `Fin 2`, sending `0` to `twoDimBasisVec₁ R`
and `1` to `twoDimBasisVec₂ R`. -/
noncomputable def twoDimBasis : Module.Basis (Fin 2) R (Fin 2 → R) :=
  Pi.basisFun R (Fin 2)

theorem twoDimBasis_def : twoDimBasis R = Pi.basisFun R (Fin 2) := by rfl

@[simp, grind =] theorem twoDimBasis_zero : twoDimBasis R 0 = twoDimBasisVec₁ R := by
  rw [twoDimBasis_def, Pi.basisFun_apply, twoDimBasisVec₁_def]

@[simp, grind =] theorem twoDimBasis_one : twoDimBasis R 1 = twoDimBasisVec₂ R := by
  rw [twoDimBasis_def, Pi.basisFun_apply, twoDimBasisVec₂_def]

@[simp, grind =] theorem twoDimBasis_repr_apply (x : Fin 2 → R) (i : Fin 2) :
    (twoDimBasis R).repr x i = x i := by
  rw [twoDimBasis_def]
  exact Pi.basisFun_repr R (Fin 2) x i

/-- Over a commutative ring `R` satisfying `StrongRankCondition`, the carrier `Fin 2 → R` of
`twoDimExample R` has `Module.finrank` equal to `2`. -/
theorem finrank_twoDim [StrongRankCondition R] : Module.finrank R (Fin 2 → R) = 2 :=
  Module.finrank_fin_fun R

/-- Every element `x : Fin 2 → R` decomposes as `x 0 • e₁ + x 1 • e₂` along the basis
`{twoDimBasisVec₁ R, twoDimBasisVec₂ R}`. -/
theorem eq_smul_twoDimBasisVec (x : Fin 2 → R) :
    x = x 0 • twoDimBasisVec₁ R + x 1 • twoDimBasisVec₂ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, twoDimBasisVec₁_apply_zero,
      twoDimBasisVec₂_apply_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, twoDimBasisVec₁_apply_one,
      twoDimBasisVec₂_apply_one, smul_eq_mul, mul_zero, mul_one, zero_add]

/-- Unique coordinate pair `(c₁, c₂) = (x 0, x 1)` decomposing `x : Fin 2 → R` as
`c₁ • e₁ + c₂ • e₂`. -/
theorem existsUnique_smul_twoDimBasisVec (x : Fin 2 → R) :
    ∃! c : R × R, x = c.1 • twoDimBasisVec₁ R + c.2 • twoDimBasisVec₂ R := by
  refine ⟨(x 0, x 1), eq_smul_twoDimBasisVec R x, fun ⟨c₁, c₂⟩ hc ↦ ?_⟩
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Pi.add_apply, Pi.smul_apply, twoDimBasisVec₁_apply_zero, twoDimBasisVec₂_apply_zero,
    twoDimBasisVec₁_apply_one, twoDimBasisVec₂_apply_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  exact Prod.ext h0.symm h1.symm

/-- Basis identity `e₁ ≺ e₁ = e₁` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_prec_basis_one_one :
    (twoDimExample R).prec (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = twoDimBasisVec₁ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₁_apply_zero, mul_one]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₁_apply_one, mul_zero]

/-- Basis identity `e₁ ≻ e₁ = e₁` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_succ_basis_one_one :
    (twoDimExample R).succ (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = twoDimBasisVec₁ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₁_apply_zero, mul_one]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₁_apply_one, mul_zero]

/-- Basis identity `e₁ · e₁ = -e₁` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_dot_basis_one_one :
    (twoDimExample R).dot (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = -twoDimBasisVec₁ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₁_apply_zero, mul_one, Pi.neg_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₁_apply_one, mul_zero, Pi.neg_apply]

/-- Basis identity `e₂ ≺ e₂ = e₂` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_prec_basis_two_two :
    (twoDimExample R).prec (twoDimBasisVec₂ R) (twoDimBasisVec₂ R) = twoDimBasisVec₂ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₂_apply_zero, mul_zero]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₂_apply_one, mul_one]

/-- Basis identity `e₂ ≻ e₂ = e₂` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_succ_basis_two_two :
    (twoDimExample R).succ (twoDimBasisVec₂ R) (twoDimBasisVec₂ R) = twoDimBasisVec₂ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₂_apply_zero, mul_zero]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₂_apply_one, mul_one]

/-- Basis identity `e₂ · e₂ = -e₂` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_dot_basis_two_two :
    (twoDimExample R).dot (twoDimBasisVec₂ R) (twoDimBasisVec₂ R) = -twoDimBasisVec₂ R := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₂_apply_zero, mul_zero, Pi.neg_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₂_apply_one, mul_one, Pi.neg_apply]

/-- Basis identity `e₁ ≺ e₂ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_prec_basis_one_two :
    (twoDimExample R).prec (twoDimBasisVec₁ R) (twoDimBasisVec₂ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₁_apply_zero, twoDimBasisVec₂_apply_zero, mul_zero, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₁_apply_one, twoDimBasisVec₂_apply_one, zero_mul, Pi.zero_apply]

/-- Basis identity `e₁ ≻ e₂ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_succ_basis_one_two :
    (twoDimExample R).succ (twoDimBasisVec₁ R) (twoDimBasisVec₂ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₁_apply_zero, twoDimBasisVec₂_apply_zero, mul_zero, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₁_apply_one, twoDimBasisVec₂_apply_one, zero_mul, Pi.zero_apply]

/-- Basis identity `e₁ · e₂ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_dot_basis_one_two :
    (twoDimExample R).dot (twoDimBasisVec₁ R) (twoDimBasisVec₂ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₁_apply_zero, twoDimBasisVec₂_apply_zero, mul_zero, neg_zero, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₁_apply_one, twoDimBasisVec₂_apply_one, zero_mul, neg_zero, Pi.zero_apply]

/-- Basis identity `e₂ ≺ e₁ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_prec_basis_two_one :
    (twoDimExample R).prec (twoDimBasisVec₂ R) (twoDimBasisVec₁ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₂_apply_zero, twoDimBasisVec₁_apply_zero, zero_mul, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_prec_apply,
      twoDimBasisVec₂_apply_one, twoDimBasisVec₁_apply_one, mul_zero, Pi.zero_apply]

/-- Basis identity `e₂ ≻ e₁ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_succ_basis_two_one :
    (twoDimExample R).succ (twoDimBasisVec₂ R) (twoDimBasisVec₁ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₂_apply_zero, twoDimBasisVec₁_apply_zero, zero_mul, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_succ_apply,
      twoDimBasisVec₂_apply_one, twoDimBasisVec₁_apply_one, mul_zero, Pi.zero_apply]

/-- Basis identity `e₂ · e₁ = 0` in `twoDimExample R`. -/
@[simp, grind =] theorem twoDimExample_dot_basis_two_one :
    (twoDimExample R).dot (twoDimBasisVec₂ R) (twoDimBasisVec₁ R) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₂_apply_zero, twoDimBasisVec₁_apply_zero, zero_mul, neg_zero, Pi.zero_apply]
  · simp only [Fin.mk_one, twoDimExample_def, signedCoord_dot_apply,
      twoDimBasisVec₂_apply_one, twoDimBasisVec₁_apply_one, mul_zero, neg_zero, Pi.zero_apply]

/-- Total product identity `e₁ ∘ e₁ = e₁` in `twoDimExample R`. -/
@[grind =] theorem twoDimExample_totalMul_basis_one_one :
    (twoDimExample R).totalMul (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = twoDimBasisVec₁ R := by
  rw [totalMul_apply, twoDimExample_prec_basis_one_one, twoDimExample_succ_basis_one_one,
    twoDimExample_dot_basis_one_one, add_neg_cancel_right]

/-- Total product identity `e₂ ∘ e₂ = e₂` in `twoDimExample R`. -/
@[grind =] theorem twoDimExample_totalMul_basis_two_two :
    (twoDimExample R).totalMul (twoDimBasisVec₂ R) (twoDimBasisVec₂ R) = twoDimBasisVec₂ R := by
  rw [totalMul_apply, twoDimExample_prec_basis_two_two, twoDimExample_succ_basis_two_two,
    twoDimExample_dot_basis_two_two, add_neg_cancel_right]

/-- Total product identity `e₁ ∘ e₂ = 0` in `twoDimExample R`. -/
@[grind =] theorem twoDimExample_totalMul_basis_one_two :
    (twoDimExample R).totalMul (twoDimBasisVec₁ R) (twoDimBasisVec₂ R) = 0 := by
  rw [totalMul_apply, twoDimExample_prec_basis_one_two, twoDimExample_succ_basis_one_two,
    twoDimExample_dot_basis_one_two, add_zero, add_zero]

/-- Total product identity `e₂ ∘ e₁ = 0` in `twoDimExample R`. -/
@[grind =] theorem twoDimExample_totalMul_basis_two_one :
    (twoDimExample R).totalMul (twoDimBasisVec₂ R) (twoDimBasisVec₁ R) = 0 := by
  rw [totalMul_apply, twoDimExample_prec_basis_two_one, twoDimExample_succ_basis_two_one,
    twoDimExample_dot_basis_two_one, add_zero, add_zero]

/-- Associativity of the total product on `twoDimExample R`. -/
theorem twoDimExample_totalMul_assoc (x y z : Fin 2 → R) :
    (twoDimExample R).totalMul ((twoDimExample R).totalMul x y) z =
      (twoDimExample R).totalMul x ((twoDimExample R).totalMul y z) :=
  (twoDimExample R).totalMul_assoc x y z

/-- Over a nontrivial commutative ring `R`, the first basis vector `e₁` of `twoDimExample R` is
nonzero. -/
theorem twoDimBasisVec₁_ne_zero [Nontrivial R] : twoDimBasisVec₁ R ≠ 0 := by
  intro h
  have h0 : twoDimBasisVec₁ R 0 = (0 : Fin 2 → R) 0 := congrFun h 0
  rw [twoDimBasisVec₁_apply_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- Over a nontrivial commutative ring `R`, the second basis vector `e₂` of `twoDimExample R` is
nonzero. -/
theorem twoDimBasisVec₂_ne_zero [Nontrivial R] : twoDimBasisVec₂ R ≠ 0 := by
  intro h
  have h1 : twoDimBasisVec₂ R 1 = (0 : Fin 2 → R) 1 := congrFun h 1
  rw [twoDimBasisVec₂_apply_one, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring `R`, the two basis vectors `e₁` and `e₂` of
`twoDimExample R` are distinct. -/
theorem twoDimBasisVec₁_ne_twoDimBasisVec₂ [Nontrivial R] :
    twoDimBasisVec₁ R ≠ twoDimBasisVec₂ R := by
  intro h
  have h0 : twoDimBasisVec₁ R 0 = twoDimBasisVec₂ R 0 := congrFun h 0
  rw [twoDimBasisVec₁_apply_zero, twoDimBasisVec₂_apply_zero] at h0
  exact one_ne_zero h0

/-- Over a nontrivial commutative ring `R`, the left operation `≺` of `twoDimExample R` is
nonzero. -/
theorem twoDimExample_prec_ne_zero [Nontrivial R] : (twoDimExample R).prec ≠ 0 := by
  intro h
  have he : (twoDimExample R).prec (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [twoDimExample_prec_basis_one_one] at he
  exact twoDimBasisVec₁_ne_zero R he

/-- Over a nontrivial commutative ring `R`, the right operation `≻` of `twoDimExample R` is
nonzero. -/
theorem twoDimExample_succ_ne_zero [Nontrivial R] : (twoDimExample R).succ ≠ 0 := by
  intro h
  have he : (twoDimExample R).succ (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [twoDimExample_succ_basis_one_one] at he
  exact twoDimBasisVec₁_ne_zero R he

/-- Over a nontrivial commutative ring `R`, the middle operation `·` of `twoDimExample R` is
nonzero. -/
theorem twoDimExample_dot_ne_zero [Nontrivial R] : (twoDimExample R).dot ≠ 0 := by
  intro h
  have he : (twoDimExample R).dot (twoDimBasisVec₁ R) (twoDimBasisVec₁ R) = 0 := by
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [twoDimExample_dot_basis_one_one, neg_eq_zero] at he
  exact twoDimBasisVec₁_ne_zero R he

end TwoDimExample

end Papers.arxiv_2512_19322

end
