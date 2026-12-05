module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Heisenberg-Robertson-Schrodinger Uncertainty Principles", arXiv:2502.05154 (v1),
   https://arxiv.org/abs/2502.05154. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Left Hilbert C*-Modules and Noncommutative Cauchy–Schwarz Inequality

This module formalizes left Hilbert C*-modules over a C*-algebra following Definition 1.3 of
K. Mahesh Krishna, *Noncommutative Heisenberg-Robertson-Schrodinger Uncertainty Principles*
(`arXiv:2502.05154v1`), connects them canonically to Mathlib's `CStarModule` over the opposite
algebra `Aᵐᵒᵖ`, constructs the standard self-module instance on any C*-algebra `A` and the
complex Hilbert space instance on any `InnerProductSpace ℂ H`, and proves the Paschke–Rieffel
noncommutative Cauchy–Schwarz inequality (Theorem 1.4).

## Main declarations

* `Papers.arxiv_2502_05154.LeftCStarModule`: left Hilbert C*-module structure with left
  `A`-linear inner product `⟪a • x, y⟫_A = a * ⟪x, y⟫_A`.
* `Papers.arxiv_2502_05154.LeftCStarModule.toOppositeCStarModule`: canonical bridge inducing
  a Mathlib `CStarModule Aᵐᵒᵖ E` structure from `LeftCStarModule A E`.
* `Papers.arxiv_2502_05154.LeftCStarModule.instSelf`: any C*-algebra `A` as a left Hilbert
  C*-module over itself via `⟪x, y⟫_A = x * star y`.
* `Papers.arxiv_2502_05154.LeftCStarModule.ofInnerProductSpace`: any complex inner product
  space `H` as a left Hilbert C*-module over `ℂ` via `⟪x, y⟫_ℂ = inner ℂ y x`.
* `Papers.arxiv_2502_05154.LeftCStarModule.inner_mul_inner_swap_le`: Paschke–Rieffel
  noncommutative Cauchy–Schwarz inequality `⟪x, y⟫_A * ⟪y, x⟫_A ≤ ‖⟪y, y⟫_A‖ • ⟪x, x⟫_A`.
* `Papers.arxiv_2502_05154.LeftCStarModule.norm_inner_le`: norm Cauchy–Schwarz inequality
  `‖⟪x, y⟫_A‖ ≤ ‖x‖ * ‖y‖`.

## Source correspondence

* `NON_HEISENBERG.tex` (`arXiv:2502.05154v1`):
  - Definition 1.3 (lines 128–137): `LeftCStarModule`.
  - Theorem 1.4 (lines 139–144): `LeftCStarModule.inner_mul_inner_swap_le`,
    `LeftCStarModule.norm_inner_le`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open MulOpposite

namespace Papers.arxiv_2502_05154

/-- A left Hilbert C*-module `E` over a C*-algebra `A` is a complex vector space and left
`A`-module equipped with an `A`-valued inner product `⟪x, y⟫_A` that is `A`-linear and `ℂ`-linear
in the first slot, conjugate-symmetric, positive-definite, and induces the norm
`‖x‖ = √‖⟪x, x⟫_A‖`. -/
class LeftCStarModule (A E : Type*) [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
    [AddCommGroup E] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    extends Inner A E where
  /-- Additivity in the first slot: `⟪x + y, z⟫_A = ⟪x, z⟫_A + ⟪y, z⟫_A`. -/
  inner_add_left {x y z : E} : inner x y + inner z y = inner (x + z) y
  /-- Left `A`-linearity in the first slot: `⟪a • x, y⟫_A = a * ⟪x, y⟫_A`. -/
  inner_op_smul_left {a : A} {x y : E} : inner (a • x) y = a * inner x y
  /-- Complex linearity in the first slot: `⟪z • x, y⟫_A = z • ⟪x, y⟫_A`. -/
  inner_smul_left_complex {z : ℂ} {x y : E} : inner (z • x) y = z • inner x y
  /-- Conjugate symmetry: `star ⟪x, y⟫_A = ⟪y, x⟫_A`. -/
  star_inner (x y : E) : star (inner x y) = inner y x
  /-- Positivity of `⟪x, x⟫_A`: `0 ≤ ⟪x, x⟫_A`. -/
  inner_self_nonneg {x : E} : 0 ≤ inner x x
  /-- Definiteness: `⟪x, x⟫_A = 0 ↔ x = 0`. -/
  inner_self {x : E} : inner x x = 0 ↔ x = 0
  /-- Norm compatibility: `‖x‖ = √‖⟪x, x⟫_A‖`. -/
  norm_eq_sqrt_norm_inner_self (x : E) : ‖x‖ = √‖inner x x‖

attribute [local simp] LeftCStarModule.inner_op_smul_left LeftCStarModule.inner_smul_left_complex
  LeftCStarModule.star_inner

namespace LeftCStarModule

section Basic

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E] [Module ℂ A]
  [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [LeftCStarModule A E]

local notation "⟪" x ", " y "⟫" => inner A x y

/-- Additivity in the first slot. -/
@[simp]
lemma inner_add_left' {x y z : E} : ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ :=
  (LeftCStarModule.inner_add_left).symm

/-- Additivity in the second slot. -/
@[simp]
lemma inner_add_right {x y z : E} : ⟪x, y + z⟫ = ⟪x, y⟫ + ⟪x, z⟫ := by
  rw [← star_inner (y + z) x, inner_add_left', star_add, star_inner, star_inner]

/-- Conjugate `A`-linearity in the second slot: `⟪x, a • y⟫_A = ⟪x, y⟫_A * star a`. -/
@[simp]
lemma inner_op_smul_right {a : A} {x y : E} : ⟪x, a • y⟫ = ⟪x, y⟫ * star a := by
  rw [← star_inner (a • y) x, inner_op_smul_left, star_mul, star_inner]

/-- Real scalar linearity in the first slot. -/
@[simp]
lemma inner_smul_left_real {r : ℝ} {x y : E} : ⟪r • x, y⟫ = r • ⟪x, y⟫ := by
  have hr : r • x = (r : ℂ) • x := by simp
  rw [hr, inner_smul_left_complex]
  simp

section StarModule

variable [StarModule ℂ A]

/-- Conjugate `ℂ`-linearity in the second slot: `⟪x, z • y⟫_A = star z • ⟪x, y⟫_A`. -/
@[simp]
lemma inner_smul_right_complex {z : ℂ} {x y : E} : ⟪x, z • y⟫ = star z • ⟪x, y⟫ := by
  rw [← star_inner (z • y) x, inner_smul_left_complex, star_smul, star_inner]

/-- Real scalar linearity in the second slot. -/
@[simp]
lemma inner_smul_right_real {r : ℝ} {x y : E} : ⟪x, r • y⟫ = r • ⟪x, y⟫ := by
  have hr : r • y = (r : ℂ) • y := by simp
  rw [hr, inner_smul_right_complex]
  simp

/-- The map `(x, y) ↦ ⟪x, y⟫_A` bundled as a sesquilinear map (`ℂ`-linear in `x`,
conjugate-linear in `y`). -/
def innerₛₗ : E →ₗ[ℂ] E →ₗ⋆[ℂ] A where
  toFun x :=
    { toFun := fun y ↦ ⟪x, y⟫
      map_add' := fun _ _ ↦ inner_add_right
      map_smul' := fun _ _ ↦ inner_smul_right_complex }
  map_add' _ _ := by ext; exact inner_add_left'
  map_smul' _ _ := by ext; exact inner_smul_left_complex

lemma innerₛₗ_apply {x y : E} : innerₛₗ x y = ⟪x, y⟫ := rfl

@[simp] lemma inner_zero_left {x : E} : ⟪(0 : E), x⟫ = 0 := by simp [← innerₛₗ_apply]
@[simp] lemma inner_zero_right {x : E} : ⟪x, (0 : E)⟫ = 0 := by simp [← innerₛₗ_apply]
@[simp] lemma inner_neg_left {x y : E} : ⟪-x, y⟫ = -⟪x, y⟫ := by simp [← innerₛₗ_apply]
@[simp] lemma inner_neg_right {x y : E} : ⟪x, -y⟫ = -⟪x, y⟫ := by simp [← innerₛₗ_apply]
@[simp] lemma inner_sub_left {x y z : E} : ⟪x - y, z⟫ = ⟪x, z⟫ - ⟪y, z⟫ :=
  by simp [← innerₛₗ_apply]
@[simp] lemma inner_sub_right {x y z : E} : ⟪x, y - z⟫ = ⟪x, y⟫ - ⟪x, z⟫ :=
  by simp [← innerₛₗ_apply]

end StarModule

/-- The diagonal inner product `⟪x, x⟫_A` is self-adjoint. -/
@[simp]
lemma isSelfAdjoint_inner_self {x : E} : IsSelfAdjoint ⟪x, x⟫ := star_inner x x

end Basic

section Bridge

/-- Type synonym endowing a complex vector space `E` with the conjugate scalar action
`z •_{conj} x := star z • x` when passing between left and right Hilbert C*-modules. -/
def ConjComplexSpace (E : Type*) := E

/-- Unwrap `ConjComplexSpace E` to `E`. -/
def ConjComplexSpace.val {E : Type*} (x : ConjComplexSpace E) : E := x

instance {E : Type*} [AddCommGroup E] : AddCommGroup (ConjComplexSpace E) :=
  inferInstanceAs (AddCommGroup E)

instance {E : Type*} [Norm E] : Norm (ConjComplexSpace E) :=
  inferInstanceAs (Norm E)

/-- Right `Aᵐᵒᵖ`-scalar action `(op a) • x := star a • x` on `ConjComplexSpace E`. -/
@[instance_reducible]
def oppositeSMul {A E : Type*} [Star A] [SMul A E] : SMul Aᵐᵒᵖ (ConjComplexSpace E) where
  smul b x := star (unop b) • x.val

/-- `Aᵐᵒᵖ`-valued inner product `⟪x, y⟫_{Aᵐᵒᵖ} := op ⟪x, y⟫_A` on `ConjComplexSpace E`. -/
@[instance_reducible]
def oppositeInner {A E : Type*} [Inner A E] : Inner Aᵐᵒᵖ (ConjComplexSpace E) where
  inner x y := op (inner A x.val y.val)

/-- A left Hilbert `A`-module `E` induces Mathlib's right `CStarModule Aᵐᵒᵖ (ConjComplexSpace E)`
structure under `(op a) • x := star a • x`, conjugate complex scaling, and
`⟪x, y⟫_{Aᵐᵒᵖ} := op ⟪x, y⟫_A`. -/
@[instance_reducible]
noncomputable def toOppositeCStarModule {A E : Type*} [NonUnitalNormedRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [StarModule ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E]
    [Norm E] [inst : LeftCStarModule A E] :
    @CStarModule Aᵐᵒᵖ (ConjComplexSpace E) _ _ _ _
      (Module.compHom E (starRingEnd ℂ)) _ oppositeSMul _ _ := by
  let _ : SMul Aᵐᵒᵖ (ConjComplexSpace E) := oppositeSMul
  let _ : Inner Aᵐᵒᵖ (ConjComplexSpace E) := oppositeInner
  let _ : Module ℂ (ConjComplexSpace E) := Module.compHom E (starRingEnd ℂ)
  exact
    { inner_add_right := by
        intro x y z
        change op (inner A x.val (y.val + z.val)) =
          op (inner A x.val y.val) + op (inner A x.val z.val)
        rw [inner_add_right, op_add]
      inner_self_nonneg := by
        intro x
        change (0 : Aᵐᵒᵖ) ≤ op (inner A x.val x.val)
        exact @LeftCStarModule.inner_self_nonneg A E _ _ _ _ _ _ _ _ _ inst x.val
      inner_self := by
        intro x
        change op (inner A x.val x.val) = 0 ↔ x.val = 0
        rw [← op_zero, op_inj, @LeftCStarModule.inner_self A E _ _ _ _ _ _ _ _ _ inst]
      inner_op_smul_right := by
        intro b x y
        change op (inner A x.val (star (unop b) • y.val)) = b * op (inner A x.val y.val)
        rw [inner_op_smul_right, star_star, op_mul, op_unop]
      inner_smul_right_complex := by
        intro z x y
        change op (inner A x.val (star z • y.val)) = z • op (inner A x.val y.val)
        rw [inner_smul_right_complex, star_star, op_smul]
      star_inner := by
        intro x y
        change star (op (inner A x.val y.val)) = op (inner A y.val x.val)
        rw [← op_star, star_inner]
      norm_eq_sqrt_norm_inner_self := by
        intro x
        change ‖x.val‖ = √‖op (inner A x.val x.val)‖
        rw [MulOpposite.norm_op,
          @LeftCStarModule.norm_eq_sqrt_norm_inner_self A E _ _ _ _ _ _ _ _ _ inst x.val] }

end Bridge

section Norm

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [LeftCStarModule A E]

local notation "⟪" x ", " y "⟫" => inner A x y

include A

variable (A)

/-- Squared norm identity `‖x‖ ^ 2 = ‖⟪x, x⟫_A‖`. -/
lemma norm_sq_eq {x : E} : ‖x‖ ^ 2 = ‖⟪x, x⟫‖ := by
  simp [norm_eq_sqrt_norm_inner_self (A := A) x]

/-- Nonnegativity of the module norm `0 ≤ ‖x‖`. -/
lemma norm_nonneg {x : E} : 0 ≤ ‖x‖ := by
  simp [norm_eq_sqrt_norm_inner_self (A := A) x]

/-- Strict positivity of `‖x‖` for nonzero `x`. -/
lemma norm_pos {x : E} (hx : x ≠ 0) : 0 < ‖x‖ := by
  simp only [norm_eq_sqrt_norm_inner_self (A := A) x, Real.sqrt_pos, norm_pos_iff]
  intro h
  exact hx (inner_self.mp h)

/-- Norm of zero is zero. -/
lemma norm_zero : ‖(0 : E)‖ = 0 := by
  simp [norm_eq_sqrt_norm_inner_self (A := A) (0 : E)]

/-- Norm vanishes if and only if the vector is zero. -/
lemma norm_zero_iff (x : E) : ‖x‖ = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa [norm_eq_sqrt_norm_inner_self (A := A) x, inner_self] using h,
    fun h ↦ by simp [h, norm_zero A]⟩

end Norm

section CauchySchwarz

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [LeftCStarModule A E]

local notation "⟪" x ", " y "⟫" => inner A x y

/-- **Paschke–Rieffel noncommutative Cauchy–Schwarz inequality**: for all `x, y : E`,
`⟪x, y⟫_A * ⟪y, x⟫_A ≤ ‖⟪y, y⟫_A‖ • ⟪x, x⟫_A`. -/
theorem inner_mul_inner_swap_le {x y : E} :
    ⟪x, y⟫ * ⟪y, x⟫ ≤ ‖⟪y, y⟫‖ • ⟪x, x⟫ := by
  rw [← norm_sq_eq A (x := y)]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [norm_zero A]
  · have hquad : ∀ (a : A),
        (0 : A) ≤ ‖y‖ ^ 2 • (‖y‖ ^ 2 • ⟪x, x⟫) - ‖y‖ ^ 2 • (⟪x, y⟫ * star a)
          - ‖y‖ ^ 2 • (a * ⟪y, x⟫) + ‖y‖ ^ 2 • (a * star a) := fun a ↦ by
      calc (0 : A) ≤ ⟪‖y‖ ^ 2 • x - a • y, ‖y‖ ^ 2 • x - a • y⟫ := inner_self_nonneg
        _ = ‖y‖ ^ 2 • (‖y‖ ^ 2 • ⟪x, x⟫) - ‖y‖ ^ 2 • (⟪x, y⟫ * star a)
              - ‖y‖ ^ 2 • (a * ⟪y, x⟫) + a * ⟪y, y⟫ * star a := by
            simp only [inner_sub_left, inner_sub_right, inner_smul_left_real,
              inner_smul_right_real, inner_op_smul_left, inner_op_smul_right,
              smul_sub, sub_mul, mul_assoc, smul_mul_assoc]
            abel
        _ ≤ ‖y‖ ^ 2 • (‖y‖ ^ 2 • ⟪x, x⟫) - ‖y‖ ^ 2 • (⟪x, y⟫ * star a)
              - ‖y‖ ^ 2 • (a * ⟪y, x⟫) + ‖y‖ ^ 2 • (a * star a) := by
            gcongr
            calc a * ⟪y, y⟫ * star a ≤ ‖⟪y, y⟫‖ • (a * star a) :=
                  CStarAlgebra.star_right_conjugate_le_norm_smul a ⟪y, y⟫
              _ = ‖y‖ ^ 2 • (a * star a) := by rw [norm_sq_eq A]
    specialize hquad ⟪x, y⟫
    simp only [star_inner, sub_add_cancel] at hquad
    have hquad' : 0 ≤ ‖y‖ ^ 2 • (‖y‖ ^ 2 • ⟪x, x⟫) - ‖y‖ ^ 2 • (⟪x, y⟫ * ⟪y, x⟫) := by
      simpa [sub_eq_add_neg, add_assoc] using hquad
    rw [sub_nonneg, smul_le_smul_iff_of_pos_left (pow_pos (norm_pos A hy) 2)] at hquad'
    exact hquad'

/-- Norm Cauchy–Schwarz inequality `‖⟪x, y⟫_A‖ ≤ ‖x‖ * ‖y‖` in a left Hilbert C*-module. -/
theorem norm_inner_le {x y : E} : ‖⟪x, y⟫‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq : ‖⟪x, y⟫‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    calc ‖⟪x, y⟫‖ ^ 2 = ‖⟪x, y⟫ * ⟪y, x⟫‖ := by
          rw [← star_inner x y, CStarRing.norm_self_mul_star, pow_two]
      _ ≤ ‖‖⟪y, y⟫‖ • ⟪x, x⟫‖ := by
          refine CStarAlgebra.norm_le_norm_of_le_of_nonneg inner_mul_inner_swap_le ?_
          rw [← star_inner x y]
          exact mul_star_self_nonneg ⟪x, y⟫
      _ = ‖⟪y, y⟫‖ * ‖⟪x, x⟫‖ := by simp [norm_smul]
      _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by simp [norm_sq_eq A]
      _ = (‖x‖ * ‖y‖) ^ 2 := by ring
  refine (pow_le_pow_iff_left₀ (_root_.norm_nonneg ⟪x, y⟫) ?_ two_ne_zero).mp hsq
  exact mul_nonneg (norm_nonneg A) (norm_nonneg A)

end CauchySchwarz

section CanonicalInstances

/-- Any non-unital C*-algebra `A` is a left Hilbert C*-module over itself with inner product
`⟪x, y⟫_A = x * star y`. -/
instance instSelf {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    LeftCStarModule A A where
  inner x y := x * star y
  inner_add_left := (add_mul _ _ _).symm
  inner_op_smul_left := mul_assoc _ _ _
  inner_smul_left_complex := smul_mul_assoc _ _ _
  star_inner x y := by simp
  inner_self_nonneg := mul_star_self_nonneg _
  inner_self := mul_star_self_eq_zero
  norm_eq_sqrt_norm_inner_self x := by
    rw [← sq_eq_sq₀ (_root_.norm_nonneg x) (Real.sqrt_nonneg _),
      Real.sq_sqrt (_root_.norm_nonneg _), sq, CStarRing.norm_self_mul_star]

@[simp]
lemma inner_self_algebra_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (x y : A) :
    inner A x y = x * star y := rfl

/-- Any complex inner product space `H` carries a canonical left Hilbert C*-module structure
over `ℂ` with inner product `⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ`. -/
@[instance_reducible]
noncomputable def ofInnerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : LeftCStarModule ℂ H where
  inner x y := inner ℂ y x
  inner_add_left := by simp
  inner_op_smul_left := by simp
  inner_smul_left_complex := by simp [smul_eq_mul]
  star_inner _ _ := by simp
  inner_self_nonneg {x} := by
    rw [← inner_self_ofReal_re, RCLike.ofReal_nonneg]
    exact _root_.inner_self_nonneg
  inner_self := by simp
  norm_eq_sqrt_norm_inner_self {x} := by
    simpa only [← inner_self_re_eq_norm] using norm_eq_sqrt_re_inner x

end CanonicalInstances

end LeftCStarModule

end Papers.arxiv_2502_05154
