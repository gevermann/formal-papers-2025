module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename

import Mathlib.Tactic.Ring

/-!
# Coefficient Polynomials for the Perspective Four-Point Problem

This module defines the six explicit coefficient polynomials `X_{0,0}, X_{0,1}, X_{0,2}` and
`X_{3,0}, X_{3,1}, X_{3,2}` from Appendix B of David Lehavi and
Brian Osserman, *A polynomial formula for the perspective four points problem*
(`arXiv:2501.13058v2`), together with the `S₃`-permutation symmetry producing `X_{1,j}` (swapping
`0 ↔ 1`) and `X_{2,j}` (swapping `0 ↔ 2`), and proves the exact polynomial resultant identities
linking them to two-step algebraic elimination.

## Main declarations

* `Papers.arxiv_2501_13058.CoordVar`, `Papers.arxiv_2501_13058.FullVar`
* `Papers.arxiv_2501_13058.permCoordVar`, `Papers.arxiv_2501_13058.permFullVar`,
  `Papers.arxiv_2501_13058.permCoordEquiv`, `Papers.arxiv_2501_13058.permFullEquiv`,
  `Papers.arxiv_2501_13058.permCoordAlgEquiv`, `Papers.arxiv_2501_13058.permFullAlgEquiv`
* `Papers.arxiv_2501_13058.coordVal`, `Papers.arxiv_2501_13058.fullVal`
* `Papers.arxiv_2501_13058.evalX00`, `Papers.arxiv_2501_13058.evalX01`,
  `Papers.arxiv_2501_13058.evalX02`, `Papers.arxiv_2501_13058.evalX30`,
  `Papers.arxiv_2501_13058.evalX31`, `Papers.arxiv_2501_13058.evalX32`
* `Papers.arxiv_2501_13058.polyX00`, `Papers.arxiv_2501_13058.polyX01`,
  `Papers.arxiv_2501_13058.polyX02`, `Papers.arxiv_2501_13058.polyX30`,
  `Papers.arxiv_2501_13058.polyX31`, `Papers.arxiv_2501_13058.polyX32`
* `Papers.arxiv_2501_13058.coeffPoly`, `Papers.arxiv_2501_13058.evalCoeff`,
  `Papers.arxiv_2501_13058.aeval_coeffPoly`, `Papers.arxiv_2501_13058.evalCoeff_zero_ac`
* `Papers.arxiv_2501_13058.q3_resultant_identity`,
  `Papers.arxiv_2501_13058.q0_resultant_identity`

## Source correspondence

* `four_point_correspondence.tex`
  (Appendix `\label{app:coef-formulas}`, Appendix `\label{app:singular}`,
  Proof of Theorem `\label{thm:main-qi}`):
  - `Papers.arxiv_2501_13058.polyX00`, `Papers.arxiv_2501_13058.polyX01`,
    `Papers.arxiv_2501_13058.polyX02`, `Papers.arxiv_2501_13058.polyX30`,
    `Papers.arxiv_2501_13058.polyX31`, `Papers.arxiv_2501_13058.polyX32`,
    `Papers.arxiv_2501_13058.coeffPoly`, `Papers.arxiv_2501_13058.evalCoeff`
  - `Papers.arxiv_2501_13058.q3_resultant_identity`,
    `Papers.arxiv_2501_13058.q0_resultant_identity`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13058

open MvPolynomial

/-- The 12 coordinate indeterminates `(a₀, a₁, a₂, c₀, c₁, c₂, b₀, b₁, b₂, d₀, d₁, d₂)`
representing squared inter-point distances and normalized canvas inner products. -/
inductive CoordVar : Type
  /-- Squared distance indeterminate `aᵢ` between pairs among the first three 3D points. -/
  | a : Fin 3 → CoordVar
  /-- Squared distance indeterminate `cᵢ` between the `i`-th 3D point and the fourth 3D point. -/
  | c : Fin 3 → CoordVar
  /-- Normalized canvas self-inner-product indeterminate `bᵢ`. -/
  | b : Fin 3 → CoordVar
  /-- Normalized canvas cross-inner-product indeterminate `dᵢ`. -/
  | d : Fin 3 → CoordVar
  deriving DecidableEq, Repr

/-- Default coordinate indeterminate `a₀`. -/
instance : Inhabited CoordVar := ⟨.a 0⟩

/-- The 16 polynomial indeterminates consisting of the 12 coordinate indeterminates in `CoordVar`
together with the four depth indeterminates `z₀, z₁, z₂, z₃`. -/
inductive FullVar : Type
  /-- Inclusion of one of the 12 coordinate indeterminates into `FullVar`. -/
  | coord : CoordVar → FullVar
  /-- Depth indeterminate `zᵢ` for `i : Fin 4`. -/
  | z : Fin 4 → FullVar
  deriving DecidableEq, Repr

/-- Default polynomial indeterminate `z₀`. -/
instance : Inhabited FullVar := ⟨.z 0⟩

/-- Action of a permutation `σ : Equiv.Perm (Fin 3)` on `CoordVar`. -/
def permCoordVar (σ : Equiv.Perm (Fin 3)) : CoordVar → CoordVar
  | .a i => .a (σ i)
  | .c i => .c (σ i)
  | .b i => .b (σ i)
  | .d i => .d (σ i)

/-- Definitional unfolding of `permCoordVar`. -/
theorem permCoordVar_def (σ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    permCoordVar σ v = match v with
      | .a i => .a (σ i) | .c i => .c (σ i) | .b i => .b (σ i) | .d i => .d (σ i) := rfl

/-- Action of a permutation `σ : Equiv.Perm (Fin 3)` on `FullVar`, permuting `z₀, z₁, z₂`
and fixing `z₃`. -/
def permFullVar (σ : Equiv.Perm (Fin 3)) : FullVar → FullVar
  | .coord v => .coord (permCoordVar σ v)
  | .z i =>
      if h : i.val < 3 then .z (σ ⟨i.val, h⟩).castSucc else .z 3

/-- Definitional unfolding of `permFullVar`. -/
theorem permFullVar_def (σ : Equiv.Perm (Fin 3)) (v : FullVar) :
    permFullVar σ v = match v with
      | .coord w => .coord (permCoordVar σ w)
      | .z i => if h : i.val < 3 then .z (σ ⟨i.val, h⟩).castSucc else .z 3 := rfl

@[simp, grind =]
theorem permCoordVar_one (v : CoordVar) : permCoordVar 1 v = v := by
  cases v <;> rfl

@[simp, grind =]
theorem permCoordVar_mul (σ τ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    permCoordVar (σ * τ) v = permCoordVar σ (permCoordVar τ v) := by
  cases v <;> rfl

@[simp, grind =]
theorem permFullVar_one (v : FullVar) : permFullVar 1 v = v := by
  cases v with
  | coord w => cases w <;> rfl
  | z i => fin_cases i <;> rfl

@[simp, grind =]
theorem permFullVar_mul (σ τ : Equiv.Perm (Fin 3)) (v : FullVar) :
    permFullVar (σ * τ) v = permFullVar σ (permFullVar τ v) := by
  cases v with
  | coord w => cases w <;> rfl
  | z i => fin_cases i <;> simp [permFullVar]

/-- Equivalence on `CoordVar` induced by `σ : Equiv.Perm (Fin 3)`. -/
def permCoordEquiv (σ : Equiv.Perm (Fin 3)) : CoordVar ≃ CoordVar where
  toFun := permCoordVar σ
  invFun := permCoordVar σ⁻¹
  left_inv v := by rw [← permCoordVar_mul, inv_mul_cancel, permCoordVar_one]
  right_inv v := by rw [← permCoordVar_mul, mul_inv_cancel, permCoordVar_one]

@[simp, grind =]
theorem permCoordEquiv_apply (σ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    permCoordEquiv σ v = permCoordVar σ v := rfl

@[simp, grind =]
theorem permCoordEquiv_symm_apply (σ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    (permCoordEquiv σ).symm v = permCoordVar σ⁻¹ v := rfl

/-- Equivalence on `FullVar` induced by `σ : Equiv.Perm (Fin 3)`. -/
def permFullEquiv (σ : Equiv.Perm (Fin 3)) : FullVar ≃ FullVar where
  toFun := permFullVar σ
  invFun := permFullVar σ⁻¹
  left_inv v := by rw [← permFullVar_mul, inv_mul_cancel, permFullVar_one]
  right_inv v := by rw [← permFullVar_mul, mul_inv_cancel, permFullVar_one]

@[simp, grind =]
theorem permFullEquiv_apply (σ : Equiv.Perm (Fin 3)) (v : FullVar) :
    permFullEquiv σ v = permFullVar σ v := rfl

@[simp, grind =]
theorem permFullEquiv_symm_apply (σ : Equiv.Perm (Fin 3)) (v : FullVar) :
    (permFullEquiv σ).symm v = permFullVar σ⁻¹ v := rfl

@[simp, grind =]
theorem permCoordVar_a (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permCoordVar σ (.a i) = .a (σ i) := rfl

@[simp, grind =]
theorem permCoordVar_c (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permCoordVar σ (.c i) = .c (σ i) := rfl

@[simp, grind =]
theorem permCoordVar_b (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permCoordVar σ (.b i) = .b (σ i) := rfl

@[simp, grind =]
theorem permCoordVar_d (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permCoordVar σ (.d i) = .d (σ i) := rfl

@[simp, grind =]
theorem permFullVar_coord (σ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    permFullVar σ (.coord v) = .coord (permCoordVar σ v) := rfl

@[simp, grind =]
theorem permFullVar_z_castSucc (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permFullVar σ (.z i.castSucc) = .z (σ i).castSucc := by
  simp [permFullVar]

@[simp, grind =]
theorem permFullVar_z_zero (σ : Equiv.Perm (Fin 3)) :
    permFullVar σ (.z 0) = .z (σ 0).castSucc := rfl

@[simp, grind =]
theorem permFullVar_z_one (σ : Equiv.Perm (Fin 3)) :
    permFullVar σ (.z 1) = .z (σ 1).castSucc := rfl

@[simp, grind =]
theorem permFullVar_z_two (σ : Equiv.Perm (Fin 3)) :
    permFullVar σ (.z 2) = .z (σ 2).castSucc := rfl

@[simp, grind =]
theorem permFullVar_z_three (σ : Equiv.Perm (Fin 3)) :
    permFullVar σ (.z 3) = .z 3 := rfl

/-- `R`-algebra automorphism of `MvPolynomial CoordVar R` induced by `σ : Equiv.Perm (Fin 3)`. -/
noncomputable def permCoordAlgEquiv (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial CoordVar R ≃ₐ[R] MvPolynomial CoordVar R :=
  MvPolynomial.renameEquiv R (permCoordEquiv σ)

/-- Definitional unfolding of `permCoordAlgEquiv`. -/
theorem permCoordAlgEquiv_def (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    permCoordAlgEquiv R σ = MvPolynomial.renameEquiv R (permCoordEquiv σ) := rfl

@[simp, grind =]
theorem permCoordAlgEquiv_X (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) (v : CoordVar) :
    permCoordAlgEquiv R σ (X v) = X (permCoordVar σ v) := by
  simp [permCoordAlgEquiv_def]

@[simp, grind =]
theorem permCoordAlgEquiv_C (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) (r : R) :
    permCoordAlgEquiv R σ (C r) = C r := by
  simp [permCoordAlgEquiv_def]

/-- `R`-algebra automorphism of `MvPolynomial FullVar R` induced by `σ : Equiv.Perm (Fin 3)`. -/
noncomputable def permFullAlgEquiv (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial FullVar R ≃ₐ[R] MvPolynomial FullVar R :=
  MvPolynomial.renameEquiv R (permFullEquiv σ)

/-- Definitional unfolding of `permFullAlgEquiv`. -/
theorem permFullAlgEquiv_def (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    permFullAlgEquiv R σ = MvPolynomial.renameEquiv R (permFullEquiv σ) := rfl

@[simp, grind =]
theorem permFullAlgEquiv_X (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) (v : FullVar) :
    permFullAlgEquiv R σ (X v) = X (permFullVar σ v) := by
  simp [permFullAlgEquiv_def]

@[simp, grind =]
theorem permFullAlgEquiv_C (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) (r : R) :
    permFullAlgEquiv R σ (C r) = C r := by
  simp [permFullAlgEquiv_def]

/-- Evaluation of `CoordVar` at a tuple `(a, c, b, d) : (Fin 3 → R)⁴`. -/
def coordVal {R : Type*} (a c b d : Fin 3 → R) : CoordVar → R
  | .a i => a i
  | .c i => c i
  | .b i => b i
  | .d i => d i

/-- Definitional unfolding of `coordVal`. -/
theorem coordVal_def {R : Type*} (a c b d : Fin 3 → R) (v : CoordVar) :
    coordVal a c b d v = match v with
      | .a i => a i | .c i => c i | .b i => b i | .d i => d i := rfl

@[simp, grind =]
theorem coordVal_a {R : Type*} (a c b d : Fin 3 → R) (i : Fin 3) :
    coordVal a c b d (.a i) = a i := rfl

@[simp, grind =]
theorem coordVal_c {R : Type*} (a c b d : Fin 3 → R) (i : Fin 3) :
    coordVal a c b d (.c i) = c i := rfl

@[simp, grind =]
theorem coordVal_b {R : Type*} (a c b d : Fin 3 → R) (i : Fin 3) :
    coordVal a c b d (.b i) = b i := rfl

@[simp, grind =]
theorem coordVal_d {R : Type*} (a c b d : Fin 3 → R) (i : Fin 3) :
    coordVal a c b d (.d i) = d i := rfl

@[simp, grind =]
theorem coordVal_comp_permCoordVar {R : Type*} (σ : Equiv.Perm (Fin 3))
    (a c b d : Fin 3 → R) (v : CoordVar) :
    coordVal a c b d (permCoordVar σ v) =
      coordVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ) v := by
  cases v <;> rfl

/-- Evaluation of `FullVar` at `(a, c, b, d, z)`. -/
def fullVal {R : Type*} (a c b d : Fin 3 → R) (z : Fin 4 → R) : FullVar → R
  | .coord v => coordVal a c b d v
  | .z i => z i

/-- Definitional unfolding of `fullVal`. -/
theorem fullVal_def {R : Type*} (a c b d : Fin 3 → R) (z : Fin 4 → R) (v : FullVar) :
    fullVal a c b d z v = match v with
      | .coord w => coordVal a c b d w | .z i => z i := rfl

@[simp, grind =]
theorem fullVal_coord {R : Type*} (a c b d : Fin 3 → R) (z : Fin 4 → R) (v : CoordVar) :
    fullVal a c b d z (.coord v) = coordVal a c b d v := rfl

@[simp, grind =]
theorem fullVal_z {R : Type*} (a c b d : Fin 3 → R) (z : Fin 4 → R) (i : Fin 4) :
    fullVal a c b d z (.z i) = z i := rfl

@[simp, grind =]
theorem fullVal_comp_permFullVar {R : Type*} (σ : Equiv.Perm (Fin 3))
    (a c b d : Fin 3 → R) (z : Fin 4 → R) (v : FullVar) :
    fullVal a c b d z (permFullVar σ v) =
      fullVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ)
        (fun i ↦ if h : i.val < 3 then z (σ ⟨i.val, h⟩).castSucc else z 3) v := by
  cases v with
  | coord w => cases w <;> rfl
  | z i => fin_cases i <;> rfl

/-- Constant coefficient `X₀₀` of the eliminated depth-squared quadratic `Q₀`, evaluated at
`(a, c, b, d)` over any commutative ring `R`. -/
def evalX00 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    c 0 ^ 2 * a 0 * b 1 * d 0 * d 1 - 2 * c 0 * c 1 * a 0 * b 1 * d 0 * d 1
    + c 1 ^ 2 * a 0 * b 1 * d 0 * d 1 + c 0 ^ 2 * a 1 * b 1 * d 0 * d 1
    - 2 * c 0 * c 1 * a 1 * b 1 * d 0 * d 1 + c 1 ^ 2 * a 1 * b 1 * d 0 * d 1
    - c 0 ^ 2 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * c 1 * a 2 * b 1 * d 0 * d 1
    - c 1 ^ 2 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * a 0 * a 2 * b 1 * d 0 * d 1
    - 2 * c 1 * a 0 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * a 1 * a 2 * b 1 * d 0 * d 1
    - 2 * c 1 * a 1 * a 2 * b 1 * d 0 * d 1 - 2 * c 0 * a 2 ^ 2 * b 1 * d 0 * d 1
    + 2 * c 1 * a 2 ^ 2 * b 1 * d 0 * d 1 + a 0 * a 2 ^ 2 * b 1 * d 0 * d 1
  let p1 : R :=
    a 1 * a 2 ^ 2 * b 1 * d 0 * d 1 - a 2 ^ 3 * b 1 * d 0 * d 1
    - c 0 ^ 2 * a 0 * b 1 * b 2 * d 2 + 2 * c 0 * c 1 * a 0 * b 1 * b 2 * d 2
    - c 1 ^ 2 * a 0 * b 1 * b 2 * d 2 - c 0 * a 0 ^ 2 * b 1 * b 2 * d 2
    + c 1 * a 0 ^ 2 * b 1 * b 2 * d 2 + c 0 ^ 2 * a 1 * b 1 * b 2 * d 2
    - 2 * c 0 * c 1 * a 1 * b 1 * b 2 * d 2 + c 1 ^ 2 * a 1 * b 1 * b 2 * d 2
    + 2 * c 0 * a 0 * a 1 * b 1 * b 2 * d 2 - 2 * c 1 * a 0 * a 1 * b 1 * b 2 * d 2
    - c 0 * a 1 ^ 2 * b 1 * b 2 * d 2 + c 1 * a 1 ^ 2 * b 1 * b 2 * d 2
    + c 0 ^ 2 * a 2 * b 1 * b 2 * d 2 - 2 * c 0 * c 1 * a 2 * b 1 * b 2 * d 2
  let p2 : R :=
    c 1 ^ 2 * a 2 * b 1 * b 2 * d 2 - a 0 ^ 2 * a 2 * b 1 * b 2 * d 2
    + 2 * a 0 * a 1 * a 2 * b 1 * b 2 * d 2 - a 1 ^ 2 * a 2 * b 1 * b 2 * d 2
    + c 0 * a 2 ^ 2 * b 1 * b 2 * d 2 - c 1 * a 2 ^ 2 * b 1 * b 2 * d 2
    + a 0 * a 2 ^ 2 * b 1 * b 2 * d 2 - a 1 * a 2 ^ 2 * b 1 * b 2 * d 2
    - 2 * c 0 ^ 2 * a 1 * d 0 ^ 2 * d 2 + 4 * c 0 * c 1 * a 1 * d 0 ^ 2 * d 2
    - 2 * c 1 ^ 2 * a 1 * d 0 ^ 2 * d 2 + 2 * a 1 * a 2 ^ 2 * d 0 ^ 2 * d 2
    - c 0 * a 0 ^ 2 * b 1 * b 2 - c 1 * a 0 ^ 2 * b 1 * b 2 + 2 * c 0 * a 0 * a 1 * b 1 * b 2
    + 2 * c 1 * a 0 * a 1 * b 1 * b 2
  let p3 : R :=
    -c 0 * a 1 ^ 2 * b 1 * b 2 - c 1 * a 1 ^ 2 * b 1 * b 2 + 2 * c 0 * a 0 * a 2 * b 1 * b 2
    + 2 * c 1 * a 0 * a 2 * b 1 * b 2 + a 0 ^ 2 * a 2 * b 1 * b 2
    - 2 * c 0 * a 1 * a 2 * b 1 * b 2 - 2 * c 1 * a 1 * a 2 * b 1 * b 2
    - 2 * a 0 * a 1 * a 2 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 1 * b 2 - c 0 * a 2 ^ 2 * b 1 * b 2
    - c 1 * a 2 ^ 2 * b 1 * b 2 - 2 * a 0 * a 2 ^ 2 * b 1 * b 2 + 2 * a 1 * a 2 ^ 2 * b 1 * b 2
    + a 2 ^ 3 * b 1 * b 2 + 4 * c 0 * a 1 * a 2 * d 0 ^ 2 + 4 * c 1 * a 1 * a 2 * d 0 ^ 2
  let p4 : R :=
    -4 * a 1 * a 2 ^ 2 * d 0 ^ 2 - 4 * c 0 * a 0 * a 2 * d 0 * d 1
    - 4 * c 0 * a 1 * a 2 * d 0 * d 1 + 4 * c 0 * a 2 ^ 2 * d 0 * d 1
    + 2 * c 0 * a 0 ^ 2 * b 2 * d 2 - 4 * c 0 * a 0 * a 1 * b 2 * d 2
    + 2 * c 0 * a 1 ^ 2 * b 2 * d 2 - 2 * c 0 * a 2 ^ 2 * b 2 * d 2
  p0 + p1 + p2 + p3 + p4

/-- Constant coefficient polynomial `X₀₀ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₀` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX00 : MvPolynomial CoordVar ℤ :=
  evalX00 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX00`. -/
theorem polyX00_def :
    polyX00 =
      evalX00 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Linear coefficient `X₀₁` of the eliminated depth-squared quadratic `Q₀`, evaluated at
`(a, c, b, d)` over any commutative ring `R`. -/
def evalX01 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    -4 * c 0 * a 0 * b 0 * b 1 * d 0 * d 1 + 4 * c 1 * a 0 * b 0 * b 1 * d 0 * d 1
    - 4 * c 0 * a 1 * b 0 * b 1 * d 0 * d 1 + 4 * c 1 * a 1 * b 0 * b 1 * d 0 * d 1
    + 4 * c 0 * a 2 * b 0 * b 1 * d 0 * d 1 - 4 * c 1 * a 2 * b 0 * b 1 * d 0 * d 1
    - 4 * a 0 * a 2 * b 0 * b 1 * d 0 * d 1 - 4 * a 1 * a 2 * b 0 * b 1 * d 0 * d 1
    + 4 * a 2 ^ 2 * b 0 * b 1 * d 0 * d 1 - 2 * c 0 ^ 2 * b 0 * b 1 * b 2 * d 2
    + 4 * c 0 * c 1 * b 0 * b 1 * b 2 * d 2 - 2 * c 1 ^ 2 * b 0 * b 1 * b 2 * d 2
    + 2 * a 0 ^ 2 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * a 1 * b 0 * b 1 * b 2 * d 2
    + 2 * a 1 ^ 2 * b 0 * b 1 * b 2 * d 2 - 4 * c 0 * a 2 * b 0 * b 1 * b 2 * d 2
  let p1 : R :=
    4 * c 1 * a 2 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * a 2 * b 0 * b 1 * b 2 * d 2
    + 4 * a 1 * a 2 * b 0 * b 1 * b 2 * d 2 + 2 * c 0 ^ 2 * b 0 * d 0 ^ 2 * d 2
    - 4 * c 0 * c 1 * b 0 * d 0 ^ 2 * d 2 + 2 * c 1 ^ 2 * b 0 * d 0 ^ 2 * d 2
    + 4 * c 0 * a 1 * b 0 * d 0 ^ 2 * d 2 - 4 * c 1 * a 1 * b 0 * d 0 ^ 2 * d 2
    - 4 * a 1 * a 2 * b 0 * d 0 ^ 2 * d 2 - 2 * a 2 ^ 2 * b 0 * d 0 ^ 2 * d 2
    + 2 * c 0 ^ 2 * b 1 * d 1 ^ 2 * d 2 - 4 * c 0 * c 1 * b 1 * d 1 ^ 2 * d 2
    + 2 * c 1 ^ 2 * b 1 * d 1 ^ 2 * d 2 + 4 * c 0 * a 0 * b 1 * d 1 ^ 2 * d 2
    - 4 * c 1 * a 0 * b 1 * d 1 ^ 2 * d 2 + 4 * a 0 * a 2 * b 1 * d 1 ^ 2 * d 2
  let p2 : R :=
    -2 * a 2 ^ 2 * b 1 * d 1 ^ 2 * d 2 - 4 * c 0 ^ 2 * d 0 * d 1 * d 2 ^ 2
    + 8 * c 0 * c 1 * d 0 * d 1 * d 2 ^ 2 - 4 * c 1 ^ 2 * d 0 * d 1 * d 2 ^ 2
    + 4 * a 0 * a 2 * d 0 * d 1 * d 2 ^ 2 + 4 * a 1 * a 2 * d 0 * d 1 * d 2 ^ 2
    + 2 * c 0 ^ 2 * b 2 * d 2 ^ 3 - 4 * c 0 * c 1 * b 2 * d 2 ^ 3 + 2 * c 1 ^ 2 * b 2 * d 2 ^ 3
    - 2 * a 0 ^ 2 * b 2 * d 2 ^ 3 + 4 * a 0 * a 1 * b 2 * d 2 ^ 3 - 2 * a 1 ^ 2 * b 2 * d 2 ^ 3
    - 4 * c 0 * a 0 * b 0 * b 1 * b 2 - 4 * c 1 * a 0 * b 0 * b 1 * b 2
    + 4 * c 0 * a 1 * b 0 * b 1 * b 2 + 4 * c 1 * a 1 * b 0 * b 1 * b 2
  let p3 : R :=
    4 * c 0 * a 2 * b 0 * b 1 * b 2 + 4 * c 1 * a 2 * b 0 * b 1 * b 2
    + 4 * a 0 * a 2 * b 0 * b 1 * b 2 - 4 * a 1 * a 2 * b 0 * b 1 * b 2
    - 4 * a 2 ^ 2 * b 0 * b 1 * b 2 - 4 * c 0 * a 1 * b 0 * d 0 ^ 2
    - 4 * c 1 * a 1 * b 0 * d 0 ^ 2 - 4 * c 0 * a 2 * b 0 * d 0 ^ 2
    - 4 * c 1 * a 2 * b 0 * d 0 ^ 2 + 4 * a 1 * a 2 * b 0 * d 0 ^ 2
    + 4 * a 2 ^ 2 * b 0 * d 0 ^ 2 + 4 * c 0 * a 0 * b 0 * d 0 * d 1
    + 4 * c 0 * a 1 * b 0 * d 0 * d 1 - 4 * c 0 * a 2 * b 0 * d 0 * d 1
    + 4 * a 0 * a 2 * b 0 * d 0 * d 1 + 4 * a 1 * a 2 * b 0 * d 0 * d 1
  let p4 : R :=
    -4 * a 2 ^ 2 * b 0 * d 0 * d 1 - 4 * c 1 * a 0 * b 1 * d 0 * d 1
    - 4 * c 1 * a 1 * b 1 * d 0 * d 1 + 4 * c 1 * a 2 * b 1 * d 0 * d 1
    + 4 * a 0 * a 2 * b 1 * d 0 * d 1 + 4 * a 1 * a 2 * b 1 * d 0 * d 1
    - 4 * a 2 ^ 2 * b 1 * d 0 * d 1 + 4 * c 0 * a 0 * b 1 * d 1 ^ 2
    + 4 * c 1 * a 0 * b 1 * d 1 ^ 2 - 4 * c 0 * a 2 * b 1 * d 1 ^ 2
    - 4 * c 1 * a 2 * b 1 * d 1 ^ 2 - 4 * a 0 * a 2 * b 1 * d 1 ^ 2
    + 4 * a 2 ^ 2 * b 1 * d 1 ^ 2 + 4 * c 0 * a 0 * b 0 * b 2 * d 2
    - 2 * a 0 ^ 2 * b 0 * b 2 * d 2 - 4 * c 0 * a 1 * b 0 * b 2 * d 2
  let p5 : R :=
    4 * a 0 * a 1 * b 0 * b 2 * d 2 - 2 * a 1 ^ 2 * b 0 * b 2 * d 2
    + 4 * c 0 * a 2 * b 0 * b 2 * d 2 + 2 * a 2 ^ 2 * b 0 * b 2 * d 2
    + 4 * c 1 * a 0 * b 1 * b 2 * d 2 - 2 * a 0 ^ 2 * b 1 * b 2 * d 2
    - 4 * c 1 * a 1 * b 1 * b 2 * d 2 + 4 * a 0 * a 1 * b 1 * b 2 * d 2
    - 2 * a 1 ^ 2 * b 1 * b 2 * d 2 - 4 * c 1 * a 2 * b 1 * b 2 * d 2
    + 2 * a 2 ^ 2 * b 1 * b 2 * d 2 + 8 * c 1 * a 1 * d 0 ^ 2 * d 2
    + 8 * c 0 * a 2 * d 0 * d 1 * d 2 + 8 * c 1 * a 2 * d 0 * d 1 * d 2
    - 8 * a 0 * a 2 * d 0 * d 1 * d 2 - 8 * a 1 * a 2 * d 0 * d 1 * d 2
  let p6 : R :=
    -8 * c 0 * a 0 * d 1 ^ 2 * d 2 + 4 * a 0 ^ 2 * b 2 * d 2 ^ 2 - 8 * a 0 * a 1 * b 2 * d 2 ^ 2
    + 4 * a 1 ^ 2 * b 2 * d 2 ^ 2 - 4 * c 0 * a 2 * b 2 * d 2 ^ 2
    - 4 * c 1 * a 2 * b 2 * d 2 ^ 2
  p0 + p1 + p2 + p3 + p4 + p5 + p6

/-- Linear coefficient polynomial `X₀₁ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₀` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX01 : MvPolynomial CoordVar ℤ :=
  evalX01 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX01`. -/
theorem polyX01_def :
    polyX01 =
      evalX01 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Quadratic leading coefficient `X₀₂` of the eliminated depth-squared quadratic `Q₀`, evaluated
at `(a, c, b, d)` over any commutative ring `R`. -/
def evalX02 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    4 * a 0 * b 0 ^ 2 * b 1 * d 0 * d 1 + 4 * a 1 * b 0 ^ 2 * b 1 * d 0 * d 1
    - 4 * a 2 * b 0 ^ 2 * b 1 * d 0 * d 1 + 4 * c 0 * b 0 ^ 2 * b 1 * b 2 * d 2
    - 4 * c 1 * b 0 ^ 2 * b 1 * b 2 * d 2 + 4 * a 0 * b 0 ^ 2 * b 1 * b 2 * d 2
    - 4 * a 1 * b 0 ^ 2 * b 1 * b 2 * d 2 - 4 * c 0 * b 0 ^ 2 * d 0 ^ 2 * d 2
    + 4 * c 1 * b 0 ^ 2 * d 0 ^ 2 * d 2 + 4 * a 2 * b 0 ^ 2 * d 0 ^ 2 * d 2
    - 4 * c 0 * b 0 * b 1 * d 1 ^ 2 * d 2 + 4 * c 1 * b 0 * b 1 * d 1 ^ 2 * d 2
    - 8 * a 0 * b 0 * b 1 * d 1 ^ 2 * d 2 + 4 * a 2 * b 0 * b 1 * d 1 ^ 2 * d 2
    + 8 * c 0 * b 0 * d 0 * d 1 * d 2 ^ 2 - 8 * c 1 * b 0 * d 0 * d 1 * d 2 ^ 2
  let p1 : R :=
    -4 * a 0 * b 0 * d 0 * d 1 * d 2 ^ 2 - 4 * a 1 * b 0 * d 0 * d 1 * d 2 ^ 2
    - 4 * a 2 * b 0 * d 0 * d 1 * d 2 ^ 2 - 4 * c 0 * b 0 * b 2 * d 2 ^ 3
    + 4 * c 1 * b 0 * b 2 * d 2 ^ 3 - 4 * a 0 * b 0 * b 2 * d 2 ^ 3
    + 4 * a 1 * b 0 * b 2 * d 2 ^ 3 + 8 * a 0 * d 1 ^ 2 * d 2 ^ 3
    - 4 * c 0 * b 0 ^ 2 * b 1 * b 2 - 4 * c 1 * b 0 ^ 2 * b 1 * b 2
    + 4 * a 2 * b 0 ^ 2 * b 1 * b 2 + 4 * c 0 * b 0 ^ 2 * d 0 ^ 2 + 4 * c 1 * b 0 ^ 2 * d 0 ^ 2
    - 4 * a 2 * b 0 ^ 2 * d 0 ^ 2 - 4 * a 0 * b 0 ^ 2 * d 0 * d 1
    - 4 * a 1 * b 0 ^ 2 * d 0 * d 1
  let p2 : R :=
    4 * a 2 * b 0 ^ 2 * d 0 * d 1 - 4 * a 0 * b 0 * b 1 * d 0 * d 1
    - 4 * a 1 * b 0 * b 1 * d 0 * d 1 + 4 * a 2 * b 0 * b 1 * d 0 * d 1
    + 4 * c 0 * b 0 * b 1 * d 1 ^ 2 + 4 * c 1 * b 0 * b 1 * d 1 ^ 2
    - 4 * a 2 * b 0 * b 1 * d 1 ^ 2 - 4 * a 0 * b 0 ^ 2 * b 2 * d 2
    + 4 * a 1 * b 0 ^ 2 * b 2 * d 2 - 4 * a 2 * b 0 ^ 2 * b 2 * d 2
    + 8 * c 1 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * b 0 * b 1 * b 2 * d 2
    + 4 * a 1 * b 0 * b 1 * b 2 * d 2 - 4 * a 2 * b 0 * b 1 * b 2 * d 2
    - 8 * c 1 * b 0 * d 0 ^ 2 * d 2 - 8 * c 0 * b 0 * d 0 * d 1 * d 2
  let p3 : R :=
    -8 * c 1 * b 0 * d 0 * d 1 * d 2 + 8 * a 0 * b 0 * d 0 * d 1 * d 2
    + 8 * a 1 * b 0 * d 0 * d 1 * d 2 + 8 * a 0 * b 0 * d 1 ^ 2 * d 2
    - 8 * c 1 * b 1 * d 1 ^ 2 * d 2 + 8 * a 0 * b 1 * d 1 ^ 2 * d 2
    + 4 * c 0 * b 0 * b 2 * d 2 ^ 2 + 4 * c 1 * b 0 * b 2 * d 2 ^ 2
    + 8 * a 0 * b 0 * b 2 * d 2 ^ 2 - 8 * a 1 * b 0 * b 2 * d 2 ^ 2
    + 4 * a 2 * b 0 * b 2 * d 2 ^ 2 + 16 * c 1 * d 0 * d 1 * d 2 ^ 2
    - 16 * a 0 * d 1 ^ 2 * d 2 ^ 2 - 8 * c 1 * b 2 * d 2 ^ 3
  p0 + p1 + p2 + p3

/-- Quadratic leading coefficient polynomial `X₀₂ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₀` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX02 : MvPolynomial CoordVar ℤ :=
  evalX02 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX02`. -/
theorem polyX02_def :
    polyX02 =
      evalX02 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Constant coefficient `X₃₀` of the eliminated depth-squared quadratic `Q₃`, evaluated at
`(a, c, b, d)` over any commutative ring `R`. -/
def evalX30 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    c 0 ^ 2 * c 1 * b 0 * b 1 * b 2 + c 0 * c 1 ^ 2 * b 0 * b 1 * b 2
    - c 0 ^ 2 * c 2 * b 0 * b 1 * b 2 + c 1 ^ 2 * c 2 * b 0 * b 1 * b 2
    - c 0 * c 2 ^ 2 * b 0 * b 1 * b 2 - c 1 * c 2 ^ 2 * b 0 * b 1 * b 2
    + c 0 ^ 2 * a 1 * b 0 * b 1 * b 2 - c 1 ^ 2 * a 1 * b 0 * b 1 * b 2
    + 2 * c 0 * c 2 * a 1 * b 0 * b 1 * b 2 + 2 * c 1 * c 2 * a 1 * b 0 * b 1 * b 2
    - c 0 * a 1 ^ 2 * b 0 * b 1 * b 2 - c 1 * a 1 ^ 2 * b 0 * b 1 * b 2
    - c 0 ^ 2 * a 2 * b 0 * b 1 * b 2 - 2 * c 0 * c 1 * a 2 * b 0 * b 1 * b 2
    - 2 * c 1 * c 2 * a 2 * b 0 * b 1 * b 2 + c 2 ^ 2 * a 2 * b 0 * b 1 * b 2
  let p1 : R :=
    2 * c 1 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * c 2 * a 1 * a 2 * b 0 * b 1 * b 2
    + a 1 ^ 2 * a 2 * b 0 * b 1 * b 2 + c 0 * a 2 ^ 2 * b 0 * b 1 * b 2
    + c 2 * a 2 ^ 2 * b 0 * b 1 * b 2 - a 1 * a 2 ^ 2 * b 0 * b 1 * b 2
    - c 0 ^ 3 * b 0 * b 1 * d 1 - 2 * c 0 ^ 2 * c 1 * b 0 * b 1 * d 1
    - c 0 * c 1 ^ 2 * b 0 * b 1 * d 1 + c 0 ^ 2 * c 2 * b 0 * b 1 * d 1
    + 2 * c 0 * c 1 * c 2 * b 0 * b 1 * d 1 + c 1 ^ 2 * c 2 * b 0 * b 1 * d 1
    + c 0 ^ 2 * a 1 * b 0 * b 1 * d 1 + 2 * c 0 * c 1 * a 1 * b 0 * b 1 * d 1
    + c 1 ^ 2 * a 1 * b 0 * b 1 * d 1 + 2 * c 0 ^ 2 * a 2 * b 0 * b 1 * d 1
  let p2 : R :=
    2 * c 0 * c 1 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 * c 2 * a 2 * b 0 * b 1 * d 1
    - 2 * c 1 * c 2 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 * a 1 * a 2 * b 0 * b 1 * d 1
    - 2 * c 1 * a 1 * a 2 * b 0 * b 1 * d 1 - c 0 * a 2 ^ 2 * b 0 * b 1 * d 1
    + c 2 * a 2 ^ 2 * b 0 * b 1 * d 1 + a 1 * a 2 ^ 2 * b 0 * b 1 * d 1
    + 2 * c 0 ^ 2 * c 2 * b 1 * d 1 ^ 2 - 2 * c 1 ^ 2 * c 2 * b 1 * d 1 ^ 2
    + 4 * c 1 * c 2 * a 2 * b 1 * d 1 ^ 2 - 2 * c 2 * a 2 ^ 2 * b 1 * d 1 ^ 2
    + c 0 ^ 3 * b 0 * b 2 * d 2 - c 0 ^ 2 * c 1 * b 0 * b 2 * d 2
    + 2 * c 0 ^ 2 * c 2 * b 0 * b 2 * d 2 - 2 * c 0 * c 1 * c 2 * b 0 * b 2 * d 2
  let p3 : R :=
    c 0 * c 2 ^ 2 * b 0 * b 2 * d 2 - c 1 * c 2 ^ 2 * b 0 * b 2 * d 2
    - 2 * c 0 ^ 2 * a 1 * b 0 * b 2 * d 2 + 2 * c 0 * c 1 * a 1 * b 0 * b 2 * d 2
    - 2 * c 0 * c 2 * a 1 * b 0 * b 2 * d 2 + 2 * c 1 * c 2 * a 1 * b 0 * b 2 * d 2
    + c 0 * a 1 ^ 2 * b 0 * b 2 * d 2 - c 1 * a 1 ^ 2 * b 0 * b 2 * d 2
    - c 0 ^ 2 * a 2 * b 0 * b 2 * d 2 - 2 * c 0 * c 2 * a 2 * b 0 * b 2 * d 2
    - c 2 ^ 2 * a 2 * b 0 * b 2 * d 2 + 2 * c 0 * a 1 * a 2 * b 0 * b 2 * d 2
    + 2 * c 2 * a 1 * a 2 * b 0 * b 2 * d 2 - a 1 ^ 2 * a 2 * b 0 * b 2 * d 2
    - 4 * c 0 ^ 2 * c 2 * d 1 ^ 2 * d 2 + 4 * c 0 * c 1 * c 2 * d 1 ^ 2 * d 2
  let p4 : R :=
    4 * c 0 * c 2 * a 2 * d 1 ^ 2 * d 2 - 2 * c 0 ^ 2 * c 1 * b 2 * d 2 ^ 2
    + 2 * c 1 * c 2 ^ 2 * b 2 * d 2 ^ 2 - 4 * c 1 * c 2 * a 1 * b 2 * d 2 ^ 2
    + 2 * c 1 * a 1 ^ 2 * b 2 * d 2 ^ 2 + 4 * c 0 ^ 2 * c 1 * d 1 * d 2 ^ 2
    - 4 * c 0 * c 1 * c 2 * d 1 * d 2 ^ 2 - 4 * c 0 * c 1 * a 1 * d 1 * d 2 ^ 2
  p0 + p1 + p2 + p3 + p4

/-- Constant coefficient polynomial `X₃₀ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₃` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX30 : MvPolynomial CoordVar ℤ :=
  evalX30 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX30`. -/
theorem polyX30_def :
    polyX30 =
      evalX30 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Linear coefficient `X₃₁` of the eliminated depth-squared quadratic `Q₃`, evaluated at
`(a, c, b, d)` over any commutative ring `R`. -/
def evalX31 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    -4 * c 0 * c 1 * b 0 * b 1 * b 2 - 2 * c 1 ^ 2 * b 0 * b 1 * b 2
    + 4 * c 0 * c 2 * b 0 * b 1 * b 2 + 2 * c 2 ^ 2 * b 0 * b 1 * b 2
    - 4 * c 0 * a 1 * b 0 * b 1 * b 2 - 4 * c 2 * a 1 * b 0 * b 1 * b 2
    + 2 * a 1 ^ 2 * b 0 * b 1 * b 2 + 4 * c 0 * a 2 * b 0 * b 1 * b 2
    + 4 * c 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 2 ^ 2 * b 0 * b 1 * b 2
    + 4 * c 0 ^ 2 * b 0 * b 1 * d 1 + 4 * c 0 * c 1 * b 0 * b 1 * d 1
    - 4 * c 0 * c 2 * b 0 * b 1 * d 1 - 4 * c 1 * c 2 * b 0 * b 1 * d 1
    - 4 * c 0 * a 1 * b 0 * b 1 * d 1 - 4 * c 1 * a 1 * b 0 * b 1 * d 1
  let p1 : R :=
    -4 * c 0 * a 2 * b 0 * b 1 * d 1 + 4 * c 2 * a 2 * b 0 * b 1 * d 1
    + 4 * a 1 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 ^ 2 * b 1 * d 1 ^ 2
    + 2 * c 1 ^ 2 * b 1 * d 1 ^ 2 - 4 * c 0 * c 2 * b 1 * d 1 ^ 2
    + 4 * c 1 * c 2 * b 1 * d 1 ^ 2 - 4 * c 1 * a 2 * b 1 * d 1 ^ 2
    - 4 * c 2 * a 2 * b 1 * d 1 ^ 2 + 2 * a 2 ^ 2 * b 1 * d 1 ^ 2
    - 4 * c 0 ^ 2 * b 0 * b 2 * d 2 + 4 * c 0 * c 1 * b 0 * b 2 * d 2
    - 4 * c 0 * c 2 * b 0 * b 2 * d 2 + 4 * c 1 * c 2 * b 0 * b 2 * d 2
    + 4 * c 0 * a 1 * b 0 * b 2 * d 2 - 4 * c 1 * a 1 * b 0 * b 2 * d 2
  let p2 : R :=
    4 * c 0 * a 2 * b 0 * b 2 * d 2 + 4 * c 2 * a 2 * b 0 * b 2 * d 2
    - 4 * a 1 * a 2 * b 0 * b 2 * d 2 + 4 * c 0 ^ 2 * d 1 ^ 2 * d 2
    - 4 * c 0 * c 1 * d 1 ^ 2 * d 2 + 4 * c 0 * c 2 * d 1 ^ 2 * d 2
    - 4 * c 1 * c 2 * d 1 ^ 2 * d 2 - 4 * c 0 * a 2 * d 1 ^ 2 * d 2
    - 4 * c 2 * a 2 * d 1 ^ 2 * d 2 + 2 * c 0 ^ 2 * b 2 * d 2 ^ 2
    + 4 * c 0 * c 1 * b 2 * d 2 ^ 2 - 4 * c 1 * c 2 * b 2 * d 2 ^ 2
    - 2 * c 2 ^ 2 * b 2 * d 2 ^ 2 + 4 * c 1 * a 1 * b 2 * d 2 ^ 2
    + 4 * c 2 * a 1 * b 2 * d 2 ^ 2 - 2 * a 1 ^ 2 * b 2 * d 2 ^ 2
  let p3 : R :=
    -4 * c 0 ^ 2 * d 1 * d 2 ^ 2 - 4 * c 0 * c 1 * d 1 * d 2 ^ 2 + 4 * c 0 * c 2 * d 1 * d 2 ^ 2
    + 4 * c 1 * c 2 * d 1 * d 2 ^ 2 + 4 * c 0 * a 1 * d 1 * d 2 ^ 2
    + 4 * c 1 * a 1 * d 1 * d 2 ^ 2 - 2 * c 0 ^ 2 * b 0 * b 1 + 2 * c 1 ^ 2 * b 0 * b 1
    + 4 * c 0 * a 1 * b 0 * b 1 + 4 * c 1 * a 1 * b 0 * b 1 - 4 * c 1 * a 2 * b 0 * b 1
    - 4 * a 1 * a 2 * b 0 * b 1 + 2 * a 2 ^ 2 * b 0 * b 1 + 2 * c 0 ^ 2 * b 0 * b 2
    - 2 * c 2 ^ 2 * b 0 * b 2 + 4 * c 2 * a 1 * b 0 * b 2
  let p4 : R :=
    -2 * a 1 ^ 2 * b 0 * b 2 - 4 * c 0 * a 2 * b 0 * b 2 - 4 * c 2 * a 2 * b 0 * b 2
    + 4 * a 1 * a 2 * b 0 * b 2 + 2 * c 1 ^ 2 * b 1 * b 2 - 2 * c 2 ^ 2 * b 1 * b 2
    + 4 * c 2 * a 1 * b 1 * b 2 - 2 * a 1 ^ 2 * b 1 * b 2 - 4 * c 1 * a 2 * b 1 * b 2
    + 2 * a 2 ^ 2 * b 1 * b 2 - 4 * c 0 ^ 2 * b 0 * d 1 + 4 * c 0 * c 2 * b 0 * d 1
    + 4 * c 0 * a 1 * b 0 * d 1 + 4 * c 0 * a 2 * b 0 * d 1 - 4 * c 2 * a 2 * b 0 * d 1
    - 4 * a 1 * a 2 * b 0 * d 1
  let p5 : R :=
    -4 * c 1 ^ 2 * b 1 * d 1 + 4 * c 0 * c 2 * b 1 * d 1 + 4 * c 0 * a 1 * b 1 * d 1
    + 8 * c 1 * a 2 * b 1 * d 1 - 4 * a 2 ^ 2 * b 1 * d 1 + 8 * c 2 * a 2 * d 1 ^ 2
    + 4 * c 0 ^ 2 * b 0 * d 2 - 4 * c 0 * c 1 * b 0 * d 2 - 4 * c 0 * a 1 * b 0 * d 2
    + 4 * c 1 * a 1 * b 0 * d 2 - 4 * c 0 * a 2 * b 0 * d 2 + 4 * a 1 * a 2 * b 0 * d 2
    - 4 * c 0 * c 1 * b 2 * d 2 + 4 * c 2 ^ 2 * b 2 * d 2 - 8 * c 2 * a 1 * b 2 * d 2
    + 4 * a 1 ^ 2 * b 2 * d 2
  let p6 : R :=
    -4 * c 0 * a 2 * b 2 * d 2 + 8 * c 0 * c 1 * d 1 * d 2 - 8 * c 0 * c 2 * d 1 * d 2
    - 8 * c 0 * a 1 * d 1 * d 2 + 8 * c 0 * a 2 * d 1 * d 2 - 8 * c 1 * a 1 * d 2 ^ 2
  p0 + p1 + p2 + p3 + p4 + p5 + p6

/-- Linear coefficient polynomial `X₃₁ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₃` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX31 : MvPolynomial CoordVar ℤ :=
  evalX31 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX31`. -/
theorem polyX31_def :
    polyX31 =
      evalX31 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Quadratic leading coefficient `X₃₂` of the eliminated depth-squared quadratic `Q₃`, evaluated
at `(a, c, b, d)` over any commutative ring `R`. -/
def evalX32 {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : R :=
  let p0 : R :=
    4 * c 1 * b 0 * b 1 * b 2 - 4 * c 2 * b 0 * b 1 * b 2 + 4 * a 1 * b 0 * b 1 * b 2
    - 4 * a 2 * b 0 * b 1 * b 2 - 4 * c 0 * b 0 * b 1 * d 1 + 4 * c 2 * b 0 * b 1 * d 1
    + 4 * a 1 * b 0 * b 1 * d 1 + 4 * c 0 * b 1 * d 1 ^ 2 - 4 * c 1 * b 1 * d 1 ^ 2
    + 4 * a 2 * b 1 * d 1 ^ 2 + 4 * c 0 * b 0 * b 2 * d 2 - 4 * c 1 * b 0 * b 2 * d 2
    - 4 * a 2 * b 0 * b 2 * d 2 - 4 * c 0 * d 1 ^ 2 * d 2 + 4 * c 1 * d 1 ^ 2 * d 2
    + 4 * a 2 * d 1 ^ 2 * d 2
  let p1 : R :=
    -4 * c 0 * b 2 * d 2 ^ 2 + 4 * c 2 * b 2 * d 2 ^ 2 - 4 * a 1 * b 2 * d 2 ^ 2
    + 4 * c 0 * d 1 * d 2 ^ 2 - 4 * c 2 * d 1 * d 2 ^ 2 - 4 * a 1 * d 1 * d 2 ^ 2
    + 4 * c 0 * b 0 * b 1 - 4 * c 1 * b 0 * b 1 - 8 * a 1 * b 0 * b 1 + 4 * a 2 * b 0 * b 1
    - 4 * c 0 * b 0 * b 2 + 4 * c 2 * b 0 * b 2 - 4 * a 1 * b 0 * b 2 + 8 * a 2 * b 0 * b 2
    - 4 * c 1 * b 1 * b 2 + 4 * c 2 * b 1 * b 2
  let p2 : R :=
    -4 * a 1 * b 1 * b 2 + 4 * a 2 * b 1 * b 2 + 4 * c 0 * b 0 * d 1 - 4 * c 2 * b 0 * d 1
    - 4 * a 1 * b 0 * d 1 - 4 * c 0 * b 1 * d 1 + 8 * c 1 * b 1 * d 1 - 4 * c 2 * b 1 * d 1
    - 4 * a 1 * b 1 * d 1 - 8 * a 2 * b 1 * d 1 - 8 * a 2 * d 1 ^ 2 - 4 * c 0 * b 0 * d 2
    + 4 * c 1 * b 0 * d 2 + 4 * a 2 * b 0 * d 2 + 4 * c 0 * b 2 * d 2 + 4 * c 1 * b 2 * d 2
  let p3 : R :=
    -8 * c 2 * b 2 * d 2 + 8 * a 1 * b 2 * d 2 + 4 * a 2 * b 2 * d 2 - 8 * c 1 * d 1 * d 2
    + 8 * c 2 * d 1 * d 2 + 8 * a 1 * d 1 * d 2 - 8 * a 2 * d 1 * d 2 + 8 * a 1 * d 2 ^ 2
    + 8 * a 1 * b 0 - 8 * a 2 * b 0 + 8 * a 1 * b 1 - 8 * a 2 * b 2 + 16 * a 2 * d 1
    - 16 * a 1 * d 2
  p0 + p1 + p2 + p3

/-- Quadratic leading coefficient polynomial `X₃₂ ∈ ℤ[a, c, b, d]` of the eliminated depth-squared
quadratic `Q₃` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def polyX32 : MvPolynomial CoordVar ℤ :=
  evalX32 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Definitional unfolding of `polyX32`. -/
theorem polyX32_def :
    polyX32 =
      evalX32 (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i)) := rfl

/-- Definitional unfolding of `evalX00`. -/
theorem evalX00_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX00 a c b d =
      let p0 : R :=
        c 0 ^ 2 * a 0 * b 1 * d 0 * d 1 - 2 * c 0 * c 1 * a 0 * b 1 * d 0 * d 1
        + c 1 ^ 2 * a 0 * b 1 * d 0 * d 1 + c 0 ^ 2 * a 1 * b 1 * d 0 * d 1
        - 2 * c 0 * c 1 * a 1 * b 1 * d 0 * d 1 + c 1 ^ 2 * a 1 * b 1 * d 0 * d 1
        - c 0 ^ 2 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * c 1 * a 2 * b 1 * d 0 * d 1
        - c 1 ^ 2 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * a 0 * a 2 * b 1 * d 0 * d 1
        - 2 * c 1 * a 0 * a 2 * b 1 * d 0 * d 1 + 2 * c 0 * a 1 * a 2 * b 1 * d 0 * d 1
        - 2 * c 1 * a 1 * a 2 * b 1 * d 0 * d 1 - 2 * c 0 * a 2 ^ 2 * b 1 * d 0 * d 1
        + 2 * c 1 * a 2 ^ 2 * b 1 * d 0 * d 1 + a 0 * a 2 ^ 2 * b 1 * d 0 * d 1
      let p1 : R :=
        a 1 * a 2 ^ 2 * b 1 * d 0 * d 1 - a 2 ^ 3 * b 1 * d 0 * d 1
        - c 0 ^ 2 * a 0 * b 1 * b 2 * d 2 + 2 * c 0 * c 1 * a 0 * b 1 * b 2 * d 2
        - c 1 ^ 2 * a 0 * b 1 * b 2 * d 2 - c 0 * a 0 ^ 2 * b 1 * b 2 * d 2
        + c 1 * a 0 ^ 2 * b 1 * b 2 * d 2 + c 0 ^ 2 * a 1 * b 1 * b 2 * d 2
        - 2 * c 0 * c 1 * a 1 * b 1 * b 2 * d 2 + c 1 ^ 2 * a 1 * b 1 * b 2 * d 2
        + 2 * c 0 * a 0 * a 1 * b 1 * b 2 * d 2 - 2 * c 1 * a 0 * a 1 * b 1 * b 2 * d 2
        - c 0 * a 1 ^ 2 * b 1 * b 2 * d 2 + c 1 * a 1 ^ 2 * b 1 * b 2 * d 2
        + c 0 ^ 2 * a 2 * b 1 * b 2 * d 2 - 2 * c 0 * c 1 * a 2 * b 1 * b 2 * d 2
      let p2 : R :=
        c 1 ^ 2 * a 2 * b 1 * b 2 * d 2 - a 0 ^ 2 * a 2 * b 1 * b 2 * d 2
        + 2 * a 0 * a 1 * a 2 * b 1 * b 2 * d 2 - a 1 ^ 2 * a 2 * b 1 * b 2 * d 2
        + c 0 * a 2 ^ 2 * b 1 * b 2 * d 2 - c 1 * a 2 ^ 2 * b 1 * b 2 * d 2
        + a 0 * a 2 ^ 2 * b 1 * b 2 * d 2 - a 1 * a 2 ^ 2 * b 1 * b 2 * d 2
        - 2 * c 0 ^ 2 * a 1 * d 0 ^ 2 * d 2 + 4 * c 0 * c 1 * a 1 * d 0 ^ 2 * d 2
        - 2 * c 1 ^ 2 * a 1 * d 0 ^ 2 * d 2 + 2 * a 1 * a 2 ^ 2 * d 0 ^ 2 * d 2
        - c 0 * a 0 ^ 2 * b 1 * b 2 - c 1 * a 0 ^ 2 * b 1 * b 2 + 2 * c 0 * a 0 * a 1 * b 1 * b 2
        + 2 * c 1 * a 0 * a 1 * b 1 * b 2
      let p3 : R :=
        -c 0 * a 1 ^ 2 * b 1 * b 2 - c 1 * a 1 ^ 2 * b 1 * b 2 + 2 * c 0 * a 0 * a 2 * b 1 * b 2
        + 2 * c 1 * a 0 * a 2 * b 1 * b 2 + a 0 ^ 2 * a 2 * b 1 * b 2
        - 2 * c 0 * a 1 * a 2 * b 1 * b 2 - 2 * c 1 * a 1 * a 2 * b 1 * b 2
        - 2 * a 0 * a 1 * a 2 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 1 * b 2 - c 0 * a 2 ^ 2 * b 1 * b 2
        - c 1 * a 2 ^ 2 * b 1 * b 2 - 2 * a 0 * a 2 ^ 2 * b 1 * b 2 + 2 * a 1 * a 2 ^ 2 * b 1 * b 2
        + a 2 ^ 3 * b 1 * b 2 + 4 * c 0 * a 1 * a 2 * d 0 ^ 2 + 4 * c 1 * a 1 * a 2 * d 0 ^ 2
      let p4 : R :=
        -4 * a 1 * a 2 ^ 2 * d 0 ^ 2 - 4 * c 0 * a 0 * a 2 * d 0 * d 1
        - 4 * c 0 * a 1 * a 2 * d 0 * d 1 + 4 * c 0 * a 2 ^ 2 * d 0 * d 1
        + 2 * c 0 * a 0 ^ 2 * b 2 * d 2 - 4 * c 0 * a 0 * a 1 * b 2 * d 2
        + 2 * c 0 * a 1 ^ 2 * b 2 * d 2 - 2 * c 0 * a 2 ^ 2 * b 2 * d 2
      p0 + p1 + p2 + p3 + p4 := rfl

/-- Definitional unfolding of `evalX01`. -/
theorem evalX01_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX01 a c b d =
      let p0 : R :=
        -4 * c 0 * a 0 * b 0 * b 1 * d 0 * d 1 + 4 * c 1 * a 0 * b 0 * b 1 * d 0 * d 1
        - 4 * c 0 * a 1 * b 0 * b 1 * d 0 * d 1 + 4 * c 1 * a 1 * b 0 * b 1 * d 0 * d 1
        + 4 * c 0 * a 2 * b 0 * b 1 * d 0 * d 1 - 4 * c 1 * a 2 * b 0 * b 1 * d 0 * d 1
        - 4 * a 0 * a 2 * b 0 * b 1 * d 0 * d 1 - 4 * a 1 * a 2 * b 0 * b 1 * d 0 * d 1
        + 4 * a 2 ^ 2 * b 0 * b 1 * d 0 * d 1 - 2 * c 0 ^ 2 * b 0 * b 1 * b 2 * d 2
        + 4 * c 0 * c 1 * b 0 * b 1 * b 2 * d 2 - 2 * c 1 ^ 2 * b 0 * b 1 * b 2 * d 2
        + 2 * a 0 ^ 2 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * a 1 * b 0 * b 1 * b 2 * d 2
        + 2 * a 1 ^ 2 * b 0 * b 1 * b 2 * d 2 - 4 * c 0 * a 2 * b 0 * b 1 * b 2 * d 2
      let p1 : R :=
        4 * c 1 * a 2 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * a 2 * b 0 * b 1 * b 2 * d 2
        + 4 * a 1 * a 2 * b 0 * b 1 * b 2 * d 2 + 2 * c 0 ^ 2 * b 0 * d 0 ^ 2 * d 2
        - 4 * c 0 * c 1 * b 0 * d 0 ^ 2 * d 2 + 2 * c 1 ^ 2 * b 0 * d 0 ^ 2 * d 2
        + 4 * c 0 * a 1 * b 0 * d 0 ^ 2 * d 2 - 4 * c 1 * a 1 * b 0 * d 0 ^ 2 * d 2
        - 4 * a 1 * a 2 * b 0 * d 0 ^ 2 * d 2 - 2 * a 2 ^ 2 * b 0 * d 0 ^ 2 * d 2
        + 2 * c 0 ^ 2 * b 1 * d 1 ^ 2 * d 2 - 4 * c 0 * c 1 * b 1 * d 1 ^ 2 * d 2
        + 2 * c 1 ^ 2 * b 1 * d 1 ^ 2 * d 2 + 4 * c 0 * a 0 * b 1 * d 1 ^ 2 * d 2
        - 4 * c 1 * a 0 * b 1 * d 1 ^ 2 * d 2 + 4 * a 0 * a 2 * b 1 * d 1 ^ 2 * d 2
      let p2 : R :=
        -2 * a 2 ^ 2 * b 1 * d 1 ^ 2 * d 2 - 4 * c 0 ^ 2 * d 0 * d 1 * d 2 ^ 2
        + 8 * c 0 * c 1 * d 0 * d 1 * d 2 ^ 2 - 4 * c 1 ^ 2 * d 0 * d 1 * d 2 ^ 2
        + 4 * a 0 * a 2 * d 0 * d 1 * d 2 ^ 2 + 4 * a 1 * a 2 * d 0 * d 1 * d 2 ^ 2
        + 2 * c 0 ^ 2 * b 2 * d 2 ^ 3 - 4 * c 0 * c 1 * b 2 * d 2 ^ 3 + 2 * c 1 ^ 2 * b 2 * d 2 ^ 3
        - 2 * a 0 ^ 2 * b 2 * d 2 ^ 3 + 4 * a 0 * a 1 * b 2 * d 2 ^ 3 - 2 * a 1 ^ 2 * b 2 * d 2 ^ 3
        - 4 * c 0 * a 0 * b 0 * b 1 * b 2 - 4 * c 1 * a 0 * b 0 * b 1 * b 2
        + 4 * c 0 * a 1 * b 0 * b 1 * b 2 + 4 * c 1 * a 1 * b 0 * b 1 * b 2
      let p3 : R :=
        4 * c 0 * a 2 * b 0 * b 1 * b 2 + 4 * c 1 * a 2 * b 0 * b 1 * b 2
        + 4 * a 0 * a 2 * b 0 * b 1 * b 2 - 4 * a 1 * a 2 * b 0 * b 1 * b 2
        - 4 * a 2 ^ 2 * b 0 * b 1 * b 2 - 4 * c 0 * a 1 * b 0 * d 0 ^ 2
        - 4 * c 1 * a 1 * b 0 * d 0 ^ 2 - 4 * c 0 * a 2 * b 0 * d 0 ^ 2
        - 4 * c 1 * a 2 * b 0 * d 0 ^ 2 + 4 * a 1 * a 2 * b 0 * d 0 ^ 2
        + 4 * a 2 ^ 2 * b 0 * d 0 ^ 2 + 4 * c 0 * a 0 * b 0 * d 0 * d 1
        + 4 * c 0 * a 1 * b 0 * d 0 * d 1 - 4 * c 0 * a 2 * b 0 * d 0 * d 1
        + 4 * a 0 * a 2 * b 0 * d 0 * d 1 + 4 * a 1 * a 2 * b 0 * d 0 * d 1
      let p4 : R :=
        -4 * a 2 ^ 2 * b 0 * d 0 * d 1 - 4 * c 1 * a 0 * b 1 * d 0 * d 1
        - 4 * c 1 * a 1 * b 1 * d 0 * d 1 + 4 * c 1 * a 2 * b 1 * d 0 * d 1
        + 4 * a 0 * a 2 * b 1 * d 0 * d 1 + 4 * a 1 * a 2 * b 1 * d 0 * d 1
        - 4 * a 2 ^ 2 * b 1 * d 0 * d 1 + 4 * c 0 * a 0 * b 1 * d 1 ^ 2
        + 4 * c 1 * a 0 * b 1 * d 1 ^ 2 - 4 * c 0 * a 2 * b 1 * d 1 ^ 2
        - 4 * c 1 * a 2 * b 1 * d 1 ^ 2 - 4 * a 0 * a 2 * b 1 * d 1 ^ 2
        + 4 * a 2 ^ 2 * b 1 * d 1 ^ 2 + 4 * c 0 * a 0 * b 0 * b 2 * d 2
        - 2 * a 0 ^ 2 * b 0 * b 2 * d 2 - 4 * c 0 * a 1 * b 0 * b 2 * d 2
      let p5 : R :=
        4 * a 0 * a 1 * b 0 * b 2 * d 2 - 2 * a 1 ^ 2 * b 0 * b 2 * d 2
        + 4 * c 0 * a 2 * b 0 * b 2 * d 2 + 2 * a 2 ^ 2 * b 0 * b 2 * d 2
        + 4 * c 1 * a 0 * b 1 * b 2 * d 2 - 2 * a 0 ^ 2 * b 1 * b 2 * d 2
        - 4 * c 1 * a 1 * b 1 * b 2 * d 2 + 4 * a 0 * a 1 * b 1 * b 2 * d 2
        - 2 * a 1 ^ 2 * b 1 * b 2 * d 2 - 4 * c 1 * a 2 * b 1 * b 2 * d 2
        + 2 * a 2 ^ 2 * b 1 * b 2 * d 2 + 8 * c 1 * a 1 * d 0 ^ 2 * d 2
        + 8 * c 0 * a 2 * d 0 * d 1 * d 2 + 8 * c 1 * a 2 * d 0 * d 1 * d 2
        - 8 * a 0 * a 2 * d 0 * d 1 * d 2 - 8 * a 1 * a 2 * d 0 * d 1 * d 2
      let p6 : R :=
        -8 * c 0 * a 0 * d 1 ^ 2 * d 2 + 4 * a 0 ^ 2 * b 2 * d 2 ^ 2 - 8 * a 0 * a 1 * b 2 * d 2 ^ 2
        + 4 * a 1 ^ 2 * b 2 * d 2 ^ 2 - 4 * c 0 * a 2 * b 2 * d 2 ^ 2
        - 4 * c 1 * a 2 * b 2 * d 2 ^ 2
      p0 + p1 + p2 + p3 + p4 + p5 + p6 := rfl

/-- Definitional unfolding of `evalX02`. -/
theorem evalX02_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX02 a c b d =
      let p0 : R :=
        4 * a 0 * b 0 ^ 2 * b 1 * d 0 * d 1 + 4 * a 1 * b 0 ^ 2 * b 1 * d 0 * d 1
        - 4 * a 2 * b 0 ^ 2 * b 1 * d 0 * d 1 + 4 * c 0 * b 0 ^ 2 * b 1 * b 2 * d 2
        - 4 * c 1 * b 0 ^ 2 * b 1 * b 2 * d 2 + 4 * a 0 * b 0 ^ 2 * b 1 * b 2 * d 2
        - 4 * a 1 * b 0 ^ 2 * b 1 * b 2 * d 2 - 4 * c 0 * b 0 ^ 2 * d 0 ^ 2 * d 2
        + 4 * c 1 * b 0 ^ 2 * d 0 ^ 2 * d 2 + 4 * a 2 * b 0 ^ 2 * d 0 ^ 2 * d 2
        - 4 * c 0 * b 0 * b 1 * d 1 ^ 2 * d 2 + 4 * c 1 * b 0 * b 1 * d 1 ^ 2 * d 2
        - 8 * a 0 * b 0 * b 1 * d 1 ^ 2 * d 2 + 4 * a 2 * b 0 * b 1 * d 1 ^ 2 * d 2
        + 8 * c 0 * b 0 * d 0 * d 1 * d 2 ^ 2 - 8 * c 1 * b 0 * d 0 * d 1 * d 2 ^ 2
      let p1 : R :=
        -4 * a 0 * b 0 * d 0 * d 1 * d 2 ^ 2 - 4 * a 1 * b 0 * d 0 * d 1 * d 2 ^ 2
        - 4 * a 2 * b 0 * d 0 * d 1 * d 2 ^ 2 - 4 * c 0 * b 0 * b 2 * d 2 ^ 3
        + 4 * c 1 * b 0 * b 2 * d 2 ^ 3 - 4 * a 0 * b 0 * b 2 * d 2 ^ 3
        + 4 * a 1 * b 0 * b 2 * d 2 ^ 3 + 8 * a 0 * d 1 ^ 2 * d 2 ^ 3
        - 4 * c 0 * b 0 ^ 2 * b 1 * b 2 - 4 * c 1 * b 0 ^ 2 * b 1 * b 2
        + 4 * a 2 * b 0 ^ 2 * b 1 * b 2 + 4 * c 0 * b 0 ^ 2 * d 0 ^ 2 + 4 * c 1 * b 0 ^ 2 * d 0 ^ 2
        - 4 * a 2 * b 0 ^ 2 * d 0 ^ 2 - 4 * a 0 * b 0 ^ 2 * d 0 * d 1
        - 4 * a 1 * b 0 ^ 2 * d 0 * d 1
      let p2 : R :=
        4 * a 2 * b 0 ^ 2 * d 0 * d 1 - 4 * a 0 * b 0 * b 1 * d 0 * d 1
        - 4 * a 1 * b 0 * b 1 * d 0 * d 1 + 4 * a 2 * b 0 * b 1 * d 0 * d 1
        + 4 * c 0 * b 0 * b 1 * d 1 ^ 2 + 4 * c 1 * b 0 * b 1 * d 1 ^ 2
        - 4 * a 2 * b 0 * b 1 * d 1 ^ 2 - 4 * a 0 * b 0 ^ 2 * b 2 * d 2
        + 4 * a 1 * b 0 ^ 2 * b 2 * d 2 - 4 * a 2 * b 0 ^ 2 * b 2 * d 2
        + 8 * c 1 * b 0 * b 1 * b 2 * d 2 - 4 * a 0 * b 0 * b 1 * b 2 * d 2
        + 4 * a 1 * b 0 * b 1 * b 2 * d 2 - 4 * a 2 * b 0 * b 1 * b 2 * d 2
        - 8 * c 1 * b 0 * d 0 ^ 2 * d 2 - 8 * c 0 * b 0 * d 0 * d 1 * d 2
      let p3 : R :=
        -8 * c 1 * b 0 * d 0 * d 1 * d 2 + 8 * a 0 * b 0 * d 0 * d 1 * d 2
        + 8 * a 1 * b 0 * d 0 * d 1 * d 2 + 8 * a 0 * b 0 * d 1 ^ 2 * d 2
        - 8 * c 1 * b 1 * d 1 ^ 2 * d 2 + 8 * a 0 * b 1 * d 1 ^ 2 * d 2
        + 4 * c 0 * b 0 * b 2 * d 2 ^ 2 + 4 * c 1 * b 0 * b 2 * d 2 ^ 2
        + 8 * a 0 * b 0 * b 2 * d 2 ^ 2 - 8 * a 1 * b 0 * b 2 * d 2 ^ 2
        + 4 * a 2 * b 0 * b 2 * d 2 ^ 2 + 16 * c 1 * d 0 * d 1 * d 2 ^ 2
        - 16 * a 0 * d 1 ^ 2 * d 2 ^ 2 - 8 * c 1 * b 2 * d 2 ^ 3
      p0 + p1 + p2 + p3 := rfl

/-- Definitional unfolding of `evalX30`. -/
theorem evalX30_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX30 a c b d =
      let p0 : R :=
        c 0 ^ 2 * c 1 * b 0 * b 1 * b 2 + c 0 * c 1 ^ 2 * b 0 * b 1 * b 2
        - c 0 ^ 2 * c 2 * b 0 * b 1 * b 2 + c 1 ^ 2 * c 2 * b 0 * b 1 * b 2
        - c 0 * c 2 ^ 2 * b 0 * b 1 * b 2 - c 1 * c 2 ^ 2 * b 0 * b 1 * b 2
        + c 0 ^ 2 * a 1 * b 0 * b 1 * b 2 - c 1 ^ 2 * a 1 * b 0 * b 1 * b 2
        + 2 * c 0 * c 2 * a 1 * b 0 * b 1 * b 2 + 2 * c 1 * c 2 * a 1 * b 0 * b 1 * b 2
        - c 0 * a 1 ^ 2 * b 0 * b 1 * b 2 - c 1 * a 1 ^ 2 * b 0 * b 1 * b 2
        - c 0 ^ 2 * a 2 * b 0 * b 1 * b 2 - 2 * c 0 * c 1 * a 2 * b 0 * b 1 * b 2
        - 2 * c 1 * c 2 * a 2 * b 0 * b 1 * b 2 + c 2 ^ 2 * a 2 * b 0 * b 1 * b 2
      let p1 : R :=
        2 * c 1 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * c 2 * a 1 * a 2 * b 0 * b 1 * b 2
        + a 1 ^ 2 * a 2 * b 0 * b 1 * b 2 + c 0 * a 2 ^ 2 * b 0 * b 1 * b 2
        + c 2 * a 2 ^ 2 * b 0 * b 1 * b 2 - a 1 * a 2 ^ 2 * b 0 * b 1 * b 2
        - c 0 ^ 3 * b 0 * b 1 * d 1 - 2 * c 0 ^ 2 * c 1 * b 0 * b 1 * d 1
        - c 0 * c 1 ^ 2 * b 0 * b 1 * d 1 + c 0 ^ 2 * c 2 * b 0 * b 1 * d 1
        + 2 * c 0 * c 1 * c 2 * b 0 * b 1 * d 1 + c 1 ^ 2 * c 2 * b 0 * b 1 * d 1
        + c 0 ^ 2 * a 1 * b 0 * b 1 * d 1 + 2 * c 0 * c 1 * a 1 * b 0 * b 1 * d 1
        + c 1 ^ 2 * a 1 * b 0 * b 1 * d 1 + 2 * c 0 ^ 2 * a 2 * b 0 * b 1 * d 1
      let p2 : R :=
        2 * c 0 * c 1 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 * c 2 * a 2 * b 0 * b 1 * d 1
        - 2 * c 1 * c 2 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 * a 1 * a 2 * b 0 * b 1 * d 1
        - 2 * c 1 * a 1 * a 2 * b 0 * b 1 * d 1 - c 0 * a 2 ^ 2 * b 0 * b 1 * d 1
        + c 2 * a 2 ^ 2 * b 0 * b 1 * d 1 + a 1 * a 2 ^ 2 * b 0 * b 1 * d 1
        + 2 * c 0 ^ 2 * c 2 * b 1 * d 1 ^ 2 - 2 * c 1 ^ 2 * c 2 * b 1 * d 1 ^ 2
        + 4 * c 1 * c 2 * a 2 * b 1 * d 1 ^ 2 - 2 * c 2 * a 2 ^ 2 * b 1 * d 1 ^ 2
        + c 0 ^ 3 * b 0 * b 2 * d 2 - c 0 ^ 2 * c 1 * b 0 * b 2 * d 2
        + 2 * c 0 ^ 2 * c 2 * b 0 * b 2 * d 2 - 2 * c 0 * c 1 * c 2 * b 0 * b 2 * d 2
      let p3 : R :=
        c 0 * c 2 ^ 2 * b 0 * b 2 * d 2 - c 1 * c 2 ^ 2 * b 0 * b 2 * d 2
        - 2 * c 0 ^ 2 * a 1 * b 0 * b 2 * d 2 + 2 * c 0 * c 1 * a 1 * b 0 * b 2 * d 2
        - 2 * c 0 * c 2 * a 1 * b 0 * b 2 * d 2 + 2 * c 1 * c 2 * a 1 * b 0 * b 2 * d 2
        + c 0 * a 1 ^ 2 * b 0 * b 2 * d 2 - c 1 * a 1 ^ 2 * b 0 * b 2 * d 2
        - c 0 ^ 2 * a 2 * b 0 * b 2 * d 2 - 2 * c 0 * c 2 * a 2 * b 0 * b 2 * d 2
        - c 2 ^ 2 * a 2 * b 0 * b 2 * d 2 + 2 * c 0 * a 1 * a 2 * b 0 * b 2 * d 2
        + 2 * c 2 * a 1 * a 2 * b 0 * b 2 * d 2 - a 1 ^ 2 * a 2 * b 0 * b 2 * d 2
        - 4 * c 0 ^ 2 * c 2 * d 1 ^ 2 * d 2 + 4 * c 0 * c 1 * c 2 * d 1 ^ 2 * d 2
      let p4 : R :=
        4 * c 0 * c 2 * a 2 * d 1 ^ 2 * d 2 - 2 * c 0 ^ 2 * c 1 * b 2 * d 2 ^ 2
        + 2 * c 1 * c 2 ^ 2 * b 2 * d 2 ^ 2 - 4 * c 1 * c 2 * a 1 * b 2 * d 2 ^ 2
        + 2 * c 1 * a 1 ^ 2 * b 2 * d 2 ^ 2 + 4 * c 0 ^ 2 * c 1 * d 1 * d 2 ^ 2
        - 4 * c 0 * c 1 * c 2 * d 1 * d 2 ^ 2 - 4 * c 0 * c 1 * a 1 * d 1 * d 2 ^ 2
      p0 + p1 + p2 + p3 + p4 := rfl

/-- Definitional unfolding of `evalX31`. -/
theorem evalX31_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX31 a c b d =
      let p0 : R :=
        -4 * c 0 * c 1 * b 0 * b 1 * b 2 - 2 * c 1 ^ 2 * b 0 * b 1 * b 2
        + 4 * c 0 * c 2 * b 0 * b 1 * b 2 + 2 * c 2 ^ 2 * b 0 * b 1 * b 2
        - 4 * c 0 * a 1 * b 0 * b 1 * b 2 - 4 * c 2 * a 1 * b 0 * b 1 * b 2
        + 2 * a 1 ^ 2 * b 0 * b 1 * b 2 + 4 * c 0 * a 2 * b 0 * b 1 * b 2
        + 4 * c 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 2 ^ 2 * b 0 * b 1 * b 2
        + 4 * c 0 ^ 2 * b 0 * b 1 * d 1 + 4 * c 0 * c 1 * b 0 * b 1 * d 1
        - 4 * c 0 * c 2 * b 0 * b 1 * d 1 - 4 * c 1 * c 2 * b 0 * b 1 * d 1
        - 4 * c 0 * a 1 * b 0 * b 1 * d 1 - 4 * c 1 * a 1 * b 0 * b 1 * d 1
      let p1 : R :=
        -4 * c 0 * a 2 * b 0 * b 1 * d 1 + 4 * c 2 * a 2 * b 0 * b 1 * d 1
        + 4 * a 1 * a 2 * b 0 * b 1 * d 1 - 2 * c 0 ^ 2 * b 1 * d 1 ^ 2
        + 2 * c 1 ^ 2 * b 1 * d 1 ^ 2 - 4 * c 0 * c 2 * b 1 * d 1 ^ 2
        + 4 * c 1 * c 2 * b 1 * d 1 ^ 2 - 4 * c 1 * a 2 * b 1 * d 1 ^ 2
        - 4 * c 2 * a 2 * b 1 * d 1 ^ 2 + 2 * a 2 ^ 2 * b 1 * d 1 ^ 2
        - 4 * c 0 ^ 2 * b 0 * b 2 * d 2 + 4 * c 0 * c 1 * b 0 * b 2 * d 2
        - 4 * c 0 * c 2 * b 0 * b 2 * d 2 + 4 * c 1 * c 2 * b 0 * b 2 * d 2
        + 4 * c 0 * a 1 * b 0 * b 2 * d 2 - 4 * c 1 * a 1 * b 0 * b 2 * d 2
      let p2 : R :=
        4 * c 0 * a 2 * b 0 * b 2 * d 2 + 4 * c 2 * a 2 * b 0 * b 2 * d 2
        - 4 * a 1 * a 2 * b 0 * b 2 * d 2 + 4 * c 0 ^ 2 * d 1 ^ 2 * d 2
        - 4 * c 0 * c 1 * d 1 ^ 2 * d 2 + 4 * c 0 * c 2 * d 1 ^ 2 * d 2
        - 4 * c 1 * c 2 * d 1 ^ 2 * d 2 - 4 * c 0 * a 2 * d 1 ^ 2 * d 2
        - 4 * c 2 * a 2 * d 1 ^ 2 * d 2 + 2 * c 0 ^ 2 * b 2 * d 2 ^ 2
        + 4 * c 0 * c 1 * b 2 * d 2 ^ 2 - 4 * c 1 * c 2 * b 2 * d 2 ^ 2
        - 2 * c 2 ^ 2 * b 2 * d 2 ^ 2 + 4 * c 1 * a 1 * b 2 * d 2 ^ 2
        + 4 * c 2 * a 1 * b 2 * d 2 ^ 2 - 2 * a 1 ^ 2 * b 2 * d 2 ^ 2
      let p3 : R :=
        -4 * c 0 ^ 2 * d 1 * d 2 ^ 2 - 4 * c 0 * c 1 * d 1 * d 2 ^ 2 + 4 * c 0 * c 2 * d 1 * d 2 ^ 2
        + 4 * c 1 * c 2 * d 1 * d 2 ^ 2 + 4 * c 0 * a 1 * d 1 * d 2 ^ 2
        + 4 * c 1 * a 1 * d 1 * d 2 ^ 2 - 2 * c 0 ^ 2 * b 0 * b 1 + 2 * c 1 ^ 2 * b 0 * b 1
        + 4 * c 0 * a 1 * b 0 * b 1 + 4 * c 1 * a 1 * b 0 * b 1 - 4 * c 1 * a 2 * b 0 * b 1
        - 4 * a 1 * a 2 * b 0 * b 1 + 2 * a 2 ^ 2 * b 0 * b 1 + 2 * c 0 ^ 2 * b 0 * b 2
        - 2 * c 2 ^ 2 * b 0 * b 2 + 4 * c 2 * a 1 * b 0 * b 2
      let p4 : R :=
        -2 * a 1 ^ 2 * b 0 * b 2 - 4 * c 0 * a 2 * b 0 * b 2 - 4 * c 2 * a 2 * b 0 * b 2
        + 4 * a 1 * a 2 * b 0 * b 2 + 2 * c 1 ^ 2 * b 1 * b 2 - 2 * c 2 ^ 2 * b 1 * b 2
        + 4 * c 2 * a 1 * b 1 * b 2 - 2 * a 1 ^ 2 * b 1 * b 2 - 4 * c 1 * a 2 * b 1 * b 2
        + 2 * a 2 ^ 2 * b 1 * b 2 - 4 * c 0 ^ 2 * b 0 * d 1 + 4 * c 0 * c 2 * b 0 * d 1
        + 4 * c 0 * a 1 * b 0 * d 1 + 4 * c 0 * a 2 * b 0 * d 1 - 4 * c 2 * a 2 * b 0 * d 1
        - 4 * a 1 * a 2 * b 0 * d 1
      let p5 : R :=
        -4 * c 1 ^ 2 * b 1 * d 1 + 4 * c 0 * c 2 * b 1 * d 1 + 4 * c 0 * a 1 * b 1 * d 1
        + 8 * c 1 * a 2 * b 1 * d 1 - 4 * a 2 ^ 2 * b 1 * d 1 + 8 * c 2 * a 2 * d 1 ^ 2
        + 4 * c 0 ^ 2 * b 0 * d 2 - 4 * c 0 * c 1 * b 0 * d 2 - 4 * c 0 * a 1 * b 0 * d 2
        + 4 * c 1 * a 1 * b 0 * d 2 - 4 * c 0 * a 2 * b 0 * d 2 + 4 * a 1 * a 2 * b 0 * d 2
        - 4 * c 0 * c 1 * b 2 * d 2 + 4 * c 2 ^ 2 * b 2 * d 2 - 8 * c 2 * a 1 * b 2 * d 2
        + 4 * a 1 ^ 2 * b 2 * d 2
      let p6 : R :=
        -4 * c 0 * a 2 * b 2 * d 2 + 8 * c 0 * c 1 * d 1 * d 2 - 8 * c 0 * c 2 * d 1 * d 2
        - 8 * c 0 * a 1 * d 1 * d 2 + 8 * c 0 * a 2 * d 1 * d 2 - 8 * c 1 * a 1 * d 2 ^ 2
      p0 + p1 + p2 + p3 + p4 + p5 + p6 := rfl

/-- Definitional unfolding of `evalX32`. -/
theorem evalX32_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalX32 a c b d =
      let p0 : R :=
        4 * c 1 * b 0 * b 1 * b 2 - 4 * c 2 * b 0 * b 1 * b 2 + 4 * a 1 * b 0 * b 1 * b 2
        - 4 * a 2 * b 0 * b 1 * b 2 - 4 * c 0 * b 0 * b 1 * d 1 + 4 * c 2 * b 0 * b 1 * d 1
        + 4 * a 1 * b 0 * b 1 * d 1 + 4 * c 0 * b 1 * d 1 ^ 2 - 4 * c 1 * b 1 * d 1 ^ 2
        + 4 * a 2 * b 1 * d 1 ^ 2 + 4 * c 0 * b 0 * b 2 * d 2 - 4 * c 1 * b 0 * b 2 * d 2
        - 4 * a 2 * b 0 * b 2 * d 2 - 4 * c 0 * d 1 ^ 2 * d 2 + 4 * c 1 * d 1 ^ 2 * d 2
        + 4 * a 2 * d 1 ^ 2 * d 2
      let p1 : R :=
        -4 * c 0 * b 2 * d 2 ^ 2 + 4 * c 2 * b 2 * d 2 ^ 2 - 4 * a 1 * b 2 * d 2 ^ 2
        + 4 * c 0 * d 1 * d 2 ^ 2 - 4 * c 2 * d 1 * d 2 ^ 2 - 4 * a 1 * d 1 * d 2 ^ 2
        + 4 * c 0 * b 0 * b 1 - 4 * c 1 * b 0 * b 1 - 8 * a 1 * b 0 * b 1 + 4 * a 2 * b 0 * b 1
        - 4 * c 0 * b 0 * b 2 + 4 * c 2 * b 0 * b 2 - 4 * a 1 * b 0 * b 2 + 8 * a 2 * b 0 * b 2
        - 4 * c 1 * b 1 * b 2 + 4 * c 2 * b 1 * b 2
      let p2 : R :=
        -4 * a 1 * b 1 * b 2 + 4 * a 2 * b 1 * b 2 + 4 * c 0 * b 0 * d 1 - 4 * c 2 * b 0 * d 1
        - 4 * a 1 * b 0 * d 1 - 4 * c 0 * b 1 * d 1 + 8 * c 1 * b 1 * d 1 - 4 * c 2 * b 1 * d 1
        - 4 * a 1 * b 1 * d 1 - 8 * a 2 * b 1 * d 1 - 8 * a 2 * d 1 ^ 2 - 4 * c 0 * b 0 * d 2
        + 4 * c 1 * b 0 * d 2 + 4 * a 2 * b 0 * d 2 + 4 * c 0 * b 2 * d 2 + 4 * c 1 * b 2 * d 2
      let p3 : R :=
        -8 * c 2 * b 2 * d 2 + 8 * a 1 * b 2 * d 2 + 4 * a 2 * b 2 * d 2 - 8 * c 1 * d 1 * d 2
        + 8 * c 2 * d 1 * d 2 + 8 * a 1 * d 1 * d 2 - 8 * a 2 * d 1 * d 2 + 8 * a 1 * d 2 ^ 2
        + 8 * a 1 * b 0 - 8 * a 2 * b 0 + 8 * a 1 * b 1 - 8 * a 2 * b 2 + 16 * a 2 * d 1
        - 16 * a 1 * d 2
      p0 + p1 + p2 + p3 := rfl

/-- The 12 coefficient polynomials `X_{i,j} ∈ ℤ[a, c, b, d]` (`i : Fin 4`, `j : Fin 3`) of the
eliminated depth-squared quadratics `Qᵢ`: `i = 0` uses `polyX00`, `polyX01`, `polyX02`;
`i = 1` applies `Equiv.swap 0 1` to `Q₀`; `i = 2` applies `Equiv.swap 0 2` to `Q₀`; and
`i = 3` uses `polyX30`, `polyX31`, `polyX32`. -/
noncomputable def coeffPoly (i : Fin 4) (j : Fin 3) : MvPolynomial CoordVar ℤ :=
  match i.val, j.val with
  | 0, 0 => polyX00 | 0, 1 => polyX01 | 0, 2 => polyX02
  | 1, 0 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX00
  | 1, 1 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX01
  | 1, 2 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX02
  | 2, 0 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX00
  | 2, 1 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX01
  | 2, 2 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX02
  | 3, 0 => polyX30 | 3, 1 => polyX31 | _, _ => polyX32

/-- Definitional unfolding of `coeffPoly`. -/
theorem coeffPoly_def (i : Fin 4) (j : Fin 3) :
    coeffPoly i j =
      match i.val, j.val with
      | 0, 0 => polyX00 | 0, 1 => polyX01 | 0, 2 => polyX02
      | 1, 0 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX00
      | 1, 1 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX01
      | 1, 2 => permCoordAlgEquiv ℤ (Equiv.swap 0 1) polyX02
      | 2, 0 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX00
      | 2, 1 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX01
      | 2, 2 => permCoordAlgEquiv ℤ (Equiv.swap 0 2) polyX02
      | 3, 0 => polyX30 | 3, 1 => polyX31 | _, _ => polyX32 := rfl

/-- Direct evaluation of the 12 coefficients `X_{i,j}` at `(a, c, b, d) : (Fin 3 → R)⁴` over any
commutative ring `R`. -/
def evalCoeff {R : Type*} [CommRing R] (i : Fin 4) (j : Fin 3) (a c b d : Fin 3 → R) : R :=
  match i.val, j.val with
  | 0, 0 => evalX00 a c b d | 0, 1 => evalX01 a c b d | 0, 2 => evalX02 a c b d
  | 1, 0 => evalX00 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
      (d ∘ Equiv.swap 0 1)
  | 1, 1 => evalX01 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
      (d ∘ Equiv.swap 0 1)
  | 1, 2 => evalX02 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
      (d ∘ Equiv.swap 0 1)
  | 2, 0 => evalX00 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
      (d ∘ Equiv.swap 0 2)
  | 2, 1 => evalX01 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
      (d ∘ Equiv.swap 0 2)
  | 2, 2 => evalX02 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
      (d ∘ Equiv.swap 0 2)
  | 3, 0 => evalX30 a c b d | 3, 1 => evalX31 a c b d | _, _ => evalX32 a c b d

/-- Definitional unfolding of `evalCoeff`. -/
theorem evalCoeff_def {R : Type*} [CommRing R] (i : Fin 4) (j : Fin 3) (a c b d : Fin 3 → R) :
    evalCoeff i j a c b d =
      match i.val, j.val with
      | 0, 0 => evalX00 a c b d | 0, 1 => evalX01 a c b d | 0, 2 => evalX02 a c b d
      | 1, 0 => evalX00 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
          (d ∘ Equiv.swap 0 1)
      | 1, 1 => evalX01 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
          (d ∘ Equiv.swap 0 1)
      | 1, 2 => evalX02 (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) (b ∘ Equiv.swap 0 1)
          (d ∘ Equiv.swap 0 1)
      | 2, 0 => evalX00 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
          (d ∘ Equiv.swap 0 2)
      | 2, 1 => evalX01 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
          (d ∘ Equiv.swap 0 2)
      | 2, 2 => evalX02 (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2) (b ∘ Equiv.swap 0 2)
          (d ∘ Equiv.swap 0 2)
      | 3, 0 => evalX30 a c b d | 3, 1 => evalX31 a c b d | _, _ => evalX32 a c b d := rfl

/-! ### Exact evaluation homomorphisms and elimination identities -/

section EvalCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ring homomorphisms commute with `evalX00`. -/
theorem map_evalX00 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX00 a c b d) = evalX00 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX00, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalX01`. -/
theorem map_evalX01 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX01 a c b d) = evalX01 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX01, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalX02`. -/
theorem map_evalX02 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX02 a c b d) = evalX02 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX02, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalX30`. -/
theorem map_evalX30 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX30 a c b d) = evalX30 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX30, map_add, map_sub, map_mul, map_pow, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalX31`. -/
theorem map_evalX31 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX31 a c b d) = evalX31 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX31, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalX32`. -/
theorem map_evalX32 (f : R →+* S) (a c b d : Fin 3 → R) :
    f (evalX32 a c b d) = evalX32 (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  simp only [evalX32, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    Function.comp_apply]

/-- Ring homomorphisms commute with `evalCoeff`. -/
theorem map_evalCoeff (f : R →+* S) (i : Fin 4) (j : Fin 3) (a c b d : Fin 3 → R) :
    f (evalCoeff i j a c b d) = evalCoeff i j (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  fin_cases i <;> fin_cases j <;>
    simp only [evalCoeff,
      map_evalX00, map_evalX01, map_evalX02, map_evalX30, map_evalX31, map_evalX32] <;>
    rfl

end EvalCommRing

/-- Evaluating `coeffPoly i j` at `(a, c, b, d)` via `MvPolynomial.aeval` equals `evalCoeff`. -/
theorem aeval_coeffPoly {R : Type*} [CommRing R] (i : Fin 4) (j : Fin 3)
    (a c b d : Fin 3 → R) :
    MvPolynomial.aeval (coordVal a c b d) (coeffPoly i j) = evalCoeff i j a c b d := by
  let φ : MvPolynomial CoordVar ℤ →+* R := (MvPolynomial.aeval (coordVal a c b d)).toRingHom
  change φ (coeffPoly i j) = evalCoeff i j a c b d
  have ha : ∀ k, φ (X (.a k)) = a k := fun k ↦ by simp [φ, coordVal]
  have hc : ∀ k, φ (X (.c k)) = c k := fun k ↦ by simp [φ, coordVal]
  have hb : ∀ k, φ (X (.b k)) = b k := fun k ↦ by simp [φ, coordVal]
  have hd : ∀ k, φ (X (.d k)) = d k := fun k ↦ by simp [φ, coordVal]
  have hperm : ∀ σ : Equiv.Perm (Fin 3), ∀ p : MvPolynomial CoordVar ℤ,
      φ (permCoordAlgEquiv ℤ σ p) =
        (MvPolynomial.aeval (coordVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ))).toRingHom p := by
    intro σ p
    simp only [φ, permCoordAlgEquiv, MvPolynomial.renameEquiv_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
    have hfun : coordVal a c b d ∘ ⇑(permCoordEquiv σ) =
        coordVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ) := by
      funext v
      exact coordVal_comp_permCoordVar σ a c b d v
    rw [hfun]
  fin_cases i <;> fin_cases j <;>
    simp [coeffPoly, evalCoeff, hperm, polyX00, polyX01, polyX02, polyX30, polyX31, polyX32,
      map_evalX00, map_evalX01, map_evalX02, map_evalX30, map_evalX31, map_evalX32,
      ha, hc, hb, hd, coordVal, Function.comp_def]

@[simp, grind =]
theorem coeffPoly_zero_zero : coeffPoly 0 0 = polyX00 := rfl

@[simp, grind =]
theorem coeffPoly_zero_one : coeffPoly 0 1 = polyX01 := rfl

@[simp, grind =]
theorem coeffPoly_zero_two : coeffPoly 0 2 = polyX02 := rfl

@[simp, grind =]
theorem coeffPoly_one (j : Fin 3) :
    coeffPoly 1 j = permCoordAlgEquiv ℤ (Equiv.swap 0 1) (coeffPoly 0 j) := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem coeffPoly_two (j : Fin 3) :
    coeffPoly 2 j = permCoordAlgEquiv ℤ (Equiv.swap 0 2) (coeffPoly 0 j) := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem coeffPoly_three_zero : coeffPoly 3 0 = polyX30 := rfl

@[simp, grind =]
theorem coeffPoly_three_one : coeffPoly 3 1 = polyX31 := rfl

@[simp, grind =]
theorem coeffPoly_three_two : coeffPoly 3 2 = polyX32 := rfl

section MapPoly

variable {R : Type*} [CommRing R]

/-- Image of `polyX00` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX00 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX00 = evalX00 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX00 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Image of `polyX01` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX01 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX01 = evalX01 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX01 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Image of `polyX02` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX02 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX02 = evalX02 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX02 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Image of `polyX30` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX30 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX30 = evalX30 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX30 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Image of `polyX31` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX31 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX31 = evalX31 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX31 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

/-- Image of `polyX32` under any ring homomorphism `f : MvPolynomial CoordVar ℤ →+* R`. -/
theorem map_polyX32 (f : MvPolynomial CoordVar ℤ →+* R) :
    f polyX32 = evalX32 (fun i ↦ f (X (.a i))) (fun i ↦ f (X (.c i)))
      (fun i ↦ f (X (.b i))) (fun i ↦ f (X (.d i))) :=
  map_evalX32 f (fun i ↦ X (.a i)) (fun i ↦ X (.c i)) (fun i ↦ X (.b i)) (fun i ↦ X (.d i))

end MapPoly

@[simp, grind =]
theorem eval_permCoordAlgEquiv_map {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3))
    (p : MvPolynomial CoordVar ℤ) (a c b d : Fin 3 → R) :
    MvPolynomial.eval (coordVal a c b d)
        (permCoordAlgEquiv R σ (MvPolynomial.map (Int.castRingHom R) p)) =
      MvPolynomial.aeval (coordVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ)) p := by
  simp only [permCoordAlgEquiv_def, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rw [MvPolynomial.eval_map]
  change MvPolynomial.aeval (coordVal a c b d ∘ ⇑(permCoordEquiv σ)) p = _
  have hfun : coordVal a c b d ∘ ⇑(permCoordEquiv σ) =
      coordVal (a ∘ σ) (c ∘ σ) (b ∘ σ) (d ∘ σ) := by
    funext v; simp [coordVal_comp_permCoordVar]
  rw [hfun]

@[simp, grind =]
theorem evalCoeff_zero_zero {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 0 0 a c b d = evalX00 a c b d := rfl

@[simp, grind =]
theorem evalCoeff_zero_one {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 0 1 a c b d = evalX01 a c b d := rfl

@[simp, grind =]
theorem evalCoeff_zero_two {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 0 2 a c b d = evalX02 a c b d := rfl

@[simp, grind =]
theorem evalCoeff_one {R : Type*} [CommRing R] (j : Fin 3) (a c b d : Fin 3 → R) :
    evalCoeff 1 j a c b d =
      evalCoeff 0 j (a ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1)
        (b ∘ Equiv.swap 0 1) (d ∘ Equiv.swap 0 1) := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem evalCoeff_two {R : Type*} [CommRing R] (j : Fin 3) (a c b d : Fin 3 → R) :
    evalCoeff 2 j a c b d =
      evalCoeff 0 j (a ∘ Equiv.swap 0 2) (c ∘ Equiv.swap 0 2)
        (b ∘ Equiv.swap 0 2) (d ∘ Equiv.swap 0 2) := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem evalCoeff_three_zero {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 3 0 a c b d = evalX30 a c b d := rfl

@[simp, grind =]
theorem evalCoeff_three_one {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 3 1 a c b d = evalX31 a c b d := rfl

@[simp, grind =]
theorem evalCoeff_three_two {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    evalCoeff 3 2 a c b d = evalX32 a c b d := rfl

/-- Algebraic resultant identity expressing the two-step elimination determinant `A₂ B₁ - A₁ B₂`
in `z₃` as `-4 b₀ z₃ (X₃₂ z₃⁴ + X₃₁ z₃² + X₃₀)` over any commutative ring `S`. -/
theorem q3_resultant_identity {S : Type*} [CommRing S] (a c b d : Fin 3 → S) (z3 : S) :
    let u1 := a 1 - c 0 - c 2
    let u2 := a 2 - c 0 - c 1
    let K1 := b 2 - 2 * d 1 + d 1 ^ 2
    let K2 := b 1 - 2 * d 2 + d 2 ^ 2
    let A2_1 := 2 * (-b 0 * (b 2 - 1) + K1)
    let A2_2 := 2 * (-b 0 * (b 1 - 1) + K2)
    let A0_1 := b 0 * ((d 1 - b 2) * u1 + 2 * c 2 * d 1) - 2 * c 2 * d 1 ^ 2
    let A0_2 := b 0 * ((d 2 - b 1) * u2 + 2 * c 1 * d 2) - 2 * c 1 * d 2 ^ 2
    let B4_1 := -2 * A2_1
    let B4_2 := -2 * A2_2
    let B2_1 := 4 * (b 0 * ((b 2 - 1) * u1 - c 2) + c 0 * K1 + c 2 * d 1 ^ 2)
    let B2_2 := 4 * (b 0 * ((b 1 - 1) * u2 - c 1) + c 0 * K2 + c 1 * d 2 ^ 2)
    let B0_1 := b 0 * b 2 * u1 ^ 2 - 4 * c 0 * c 2 * d 1 ^ 2
    let B0_2 := b 0 * b 1 * u2 ^ 2 - 4 * c 0 * c 1 * d 2 ^ 2
    let A1 := 4 * z3 * (A2_1 * z3 ^ 2 + A0_1)
    let A2 := 4 * z3 * (A2_2 * z3 ^ 2 + A0_2)
    let B1 := B4_1 * z3 ^ 4 + B2_1 * z3 ^ 2 + B0_1
    let B2 := B4_2 * z3 ^ 4 + B2_2 * z3 ^ 2 + B0_2
    A2 * B1 - A1 * B2 =
      -4 * b 0 * z3 * (evalX32 a c b d * z3 ^ 4 + evalX31 a c b d * z3 ^ 2 + evalX30 a c b d) := by
  intro u1 u2 K1 K2 A2_1 A2_2 A0_1 A0_2 B4_1 B4_2 B2_1 B2_2 B0_1 B0_2 A1 A2 B1 B2
  have h2 : (A2_2 * B2_1 + A0_2 * B4_1) - (A2_1 * B2_2 + A0_1 * B4_2) =
      -b 0 * evalX32 a c b d := by
    simp only [evalX32, u1, u2, K1, K2, A2_1, A2_2, A0_1, A0_2, B4_1, B4_2, B2_1, B2_2]; ring
  have h1 : (A2_2 * B0_1 + A0_2 * B2_1) - (A2_1 * B0_2 + A0_1 * B2_2) =
      -b 0 * evalX31 a c b d := by
    simp only [evalX31, u1, u2, K1, K2, A2_1, A2_2, A0_1, A0_2, B2_1, B2_2, B0_1, B0_2]; ring
  have h0 : A0_2 * B0_1 - A0_1 * B0_2 = -b 0 * evalX30 a c b d := by
    simp only [evalX30, u1, u2, A0_1, A0_2, B0_1, B0_2]; ring
  have h7 : A2_2 * B4_1 - A2_1 * B4_2 = 0 := by simp only [B4_1, B4_2]; ring
  calc
    A2 * B1 - A1 * B2 = 4 * z3 * (
        (A2_2 * B4_1 - A2_1 * B4_2) * z3 ^ 6 +
        ((A2_2 * B2_1 + A0_2 * B4_1) - (A2_1 * B2_2 + A0_1 * B4_2)) * z3 ^ 4 +
        ((A2_2 * B0_1 + A0_2 * B2_1) - (A2_1 * B0_2 + A0_1 * B2_2)) * z3 ^ 2 +
        (A0_2 * B0_1 - A0_1 * B0_2)) := by simp only [A1, A2, B1, B2]; ring
    _ = -4 * b 0 * z3 *
        (evalX32 a c b d * z3 ^ 4 + evalX31 a c b d * z3 ^ 2 + evalX30 a c b d) := by
      rw [h7, h2, h1, h0]; ring

/-- Algebraic resultant identity expressing the two-step elimination determinant `A₂ B₁ - A₁ B₂`
in `z₀` as `4 b₁ z₀ (X₀₂ z₀⁴ + X₀₁ z₀² + X₀₀)` over any commutative ring `S`. -/
theorem q0_resultant_identity {S : Type*} [CommRing S] (a c b d : Fin 3 → S) (z0 : S) :
    let u1 := c 1 - c 0 - a 2
    let u2 := a 0 - a 1 - a 2
    let M1 := b 0 - 1
    let M2 := b 2 * b 0 - d 1 ^ 2
    let K1 := d 2 ^ 2 - 2 * d 2 + b 0
    let K2 := b 2 * d 2 ^ 2 - 2 * d 1 * d 0 * d 2 + b 0 * d 0 ^ 2
    let A2_1 := 2 * d 2 * (-b 1 * M1 + K1)
    let A2_2 := 2 * d 2 * (-b 1 * M2 + K2)
    let A0_1 := b 1 * (-d 2 * u1 + u1 + 2 * c 0) - 2 * d 2 * c 0
    let A0_2 := b 1 * (-b 2 * d 2 * u2 + d 1 * d 0 * u2 + 2 * d 1 * d 0 * a 1) -
      2 * d 2 * a 1 * d 0 ^ 2
    let B4_1 := 4 * b 0 * (b 1 * M1 - K1)
    let B4_2 := 4 * b 0 * (b 1 * M2 - K2)
    let B2_1 := 4 * (b 1 * (M1 * u1 - c 0) + a 2 * K1 + b 0 * c 0)
    let B2_2 := 4 * (b 1 * (M2 * u2 - d 1 ^ 2 * a 1) + a 2 * K2 + b 0 * a 1 * d 0 ^ 2)
    let B0_1 := b 1 * u1 ^ 2 - 4 * a 2 * c 0
    let B0_2 := b 1 * b 2 * u2 ^ 2 - 4 * a 2 * a 1 * d 0 ^ 2
    let A1 := 4 * z0 * (A2_1 * z0 ^ 2 + A0_1)
    let A2 := 4 * z0 * (A2_2 * z0 ^ 2 + A0_2)
    let B1 := B4_1 * z0 ^ 4 + B2_1 * z0 ^ 2 + B0_1
    let B2 := B4_2 * z0 ^ 4 + B2_2 * z0 ^ 2 + B0_2
    A2 * B1 - A1 * B2 =
      4 * b 1 * z0 * (evalX02 a c b d * z0 ^ 4 + evalX01 a c b d * z0 ^ 2 + evalX00 a c b d) := by
  intro u1 u2 M1 M2 K1 K2 A2_1 A2_2 A0_1 A0_2 B4_1 B4_2 B2_1 B2_2 B0_1 B0_2 A1 A2 B1 B2
  have h2 : (A2_2 * B2_1 + A0_2 * B4_1) - (A2_1 * B2_2 + A0_1 * B4_2) =
      b 1 * evalX02 a c b d := by
    simp only [evalX02, u1, u2, M1, M2, K1, K2, A2_1, A2_2, A0_1, A0_2, B4_1, B4_2, B2_1, B2_2]
    ring
  have h1 : (A2_2 * B0_1 + A0_2 * B2_1) - (A2_1 * B0_2 + A0_1 * B2_2) =
      b 1 * evalX01 a c b d := by
    simp only [evalX01, u1, u2, M1, M2, K1, K2, A2_1, A2_2, A0_1, A0_2, B2_1, B2_2, B0_1, B0_2]
    ring
  have h0 : A0_2 * B0_1 - A0_1 * B0_2 = b 1 * evalX00 a c b d := by
    simp only [evalX00, u1, u2, A0_1, A0_2, B0_1, B0_2]; ring
  have h7 : A2_2 * B4_1 - A2_1 * B4_2 = 0 := by simp only [A2_1, A2_2, B4_1, B4_2]; ring
  calc
    A2 * B1 - A1 * B2 = 4 * z0 * (
        (A2_2 * B4_1 - A2_1 * B4_2) * z0 ^ 6 +
        ((A2_2 * B2_1 + A0_2 * B4_1) - (A2_1 * B2_2 + A0_1 * B4_2)) * z0 ^ 4 +
        ((A2_2 * B0_1 + A0_2 * B2_1) - (A2_1 * B0_2 + A0_1 * B2_2)) * z0 ^ 2 +
        (A0_2 * B0_1 - A0_1 * B0_2)) := by simp only [A1, A2, B1, B2]; ring
    _ = 4 * b 1 * z0 *
        (evalX02 a c b d * z0 ^ 4 + evalX01 a c b d * z0 ^ 2 + evalX00 a c b d) := by
      rw [h7, h2, h1, h0]; ring

/-- All quadratic coefficients `X_{i,j}` vanish identically when all 3D squared distances
`a = 0` and `c = 0`. -/
@[simp, grind =]
theorem evalCoeff_zero_ac {R : Type*} [CommRing R] (i : Fin 4) (j : Fin 3) (b d : Fin 3 → R) :
    evalCoeff i j 0 0 b d = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [evalCoeff, evalX00, evalX01, evalX02, evalX30, evalX31, evalX32]

end Papers.arxiv_2501_13058
