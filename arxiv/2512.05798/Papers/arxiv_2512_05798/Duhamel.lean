module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05798.Basic
public import Papers.arxiv_2512_05798.DuhamelCore

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Duhamel Banach Algebras, Duhamel Multiplicative Operators, and $\mathcal{B}$ / $\mathcal{B}_0$

This module formalizes the operator-theoretic and Banach-algebraic results on the Duhamel product
$(f \circledast g)(z) = \int_0^z f'(z - t) g(t)\,dt + f(0) g(z)$ under standard Lean axioms:

1. **Duhamel Banach algebras and Duhamel multiplicative operators**:
   * `IsDuhamelBanachAlgebra`: `Prop` mixin characterizing a commutative unital complex Banach
     algebra `X` of analytic functions on `Metric.ball (0 : ℂ) 1` (`IsAnalyticDiskSpace X`) whose
     multiplication evaluates on `Metric.ball (0 : ℂ) 1` as `duhamelProduct` and whose unit `1`
     evaluates to `1` on `Metric.ball (0 : ℂ) 1`.
   * `IsDuhamelMultiplicative`: multiplicativity `∀ f g : X, T (f * g) = T f * T g` of a continuous
     linear operator `T : X →L[ℂ] X` with respect to the Duhamel Banach algebra multiplication.
2. **The Bloch Duhamel Banach algebra $\mathcal{B}$**:
   * `DuhamelBlochAlgebra`: `Complex.DiskBlochSpace` endowed with `blochDuhamelMul` as
     multiplication, constant `1` (`Complex.DiskBlochSpace.monomial 0`) as identity, exact Bloch
     norm (`DuhamelBlochAlgebra.toBlochLinearIsometryEquiv`), `NormedCommRing`, `NormOneClass`,
     `NormedAlgebra ℂ`, `CompleteSpace`, `IsAnalyticDiskSpace`, `IsDuhamelBanachAlgebra`,
     coordinate element `DuhamelBlochAlgebra.coord`, and bounded composition operators
     `DuhamelBlochAlgebra.compOp`.
3. **The little Bloch closed Banach subalgebra $\mathcal{B}_0 \subseteq \mathcal{B}$**:
   * `duhamelLittleBlochSubalgebra` and `isClosed_duhamelLittleBlochSubalgebra`: $\mathcal{B}_0$
     realized directly as a norm-closed `ℂ`-subalgebra of `DuhamelBlochAlgebra`.
   * `DuhamelLittleBlochAlgebra`: `LittleBlochSpace` endowed with `littleBlochDuhamelMul`,
     isometrically and algebraically isomorphic to `duhamelLittleBlochSubalgebra` via
     `DuhamelLittleBlochAlgebra.equivSubalgebraAlgEquiv` and
     `DuhamelLittleBlochAlgebra.equivSubalgebraLinearIsometryEquiv`, together with
     `IsDuhamelBanachAlgebra`, `coord`, and `compOp`.
4. **Characterization of Duhamel multiplicative composition operators**:
   * Necessary origin-fixing condition $\varphi(0) = 0$
     (`apply_zero_eq_zero_of_isDuhamelMultiplicative`).
   * Explicit counterexample $\varphi(z) = z^2$ refuting the converse
     (`not_isDuhamelMultiplicative_sq`, with $C_\varphi(z \circledast z)(z) = z^4 / 2$ and
     $(C_\varphi z \circledast C_\varphi z)(z) = z^4 / 6$, instantiated unconditionally on both
     `DuhamelBlochAlgebra` and `DuhamelLittleBlochAlgebra`).
   * Sufficiency of linear dilations $\varphi(z) = a z$ with $|a| \le 1$
     (`isDuhamelMultiplicative_of_linear`).
   * Complete characterization `isDuhamelMultiplicative_iff_exists_linear` on arbitrary Duhamel
     Banach algebras containing the coordinate function $z$, together with unconditional
     specializations `isDuhamelMultiplicative_blochCompOp_iff` and
     `isDuhamelMultiplicative_littleBlochCompOp_iff` on $\mathcal{B}$ and $\mathcal{B}_0$.

## Main declarations

* `Papers.arxiv_2512_05798.IsDuhamelBanachAlgebra`
* `Papers.arxiv_2512_05798.IsDuhamelMultiplicative`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_def`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_iff`
* `Papers.arxiv_2512_05798.DuhamelBlochAlgebra`,
  `Papers.arxiv_2512_05798.DuhamelBlochAlgebra.toBlochLinearIsometryEquiv`,
  `Papers.arxiv_2512_05798.DuhamelBlochAlgebra.coord`,
  `Papers.arxiv_2512_05798.DuhamelBlochAlgebra.compOp`
* `Papers.arxiv_2512_05798.duhamelLittleBlochSubalgebra`,
  `Papers.arxiv_2512_05798.isClosed_duhamelLittleBlochSubalgebra`,
  `Papers.arxiv_2512_05798.DuhamelLittleBlochAlgebra`,
  `Papers.arxiv_2512_05798.DuhamelLittleBlochAlgebra.equivSubalgebraAlgEquiv`,
  `Papers.arxiv_2512_05798.DuhamelLittleBlochAlgebra.equivSubalgebraLinearIsometryEquiv`,
  `Papers.arxiv_2512_05798.DuhamelLittleBlochAlgebra.coord`,
  `Papers.arxiv_2512_05798.DuhamelLittleBlochAlgebra.compOp`
* `Papers.arxiv_2512_05798.apply_zero_eq_zero_of_isDuhamelMultiplicative`,
  `Papers.arxiv_2512_05798.not_isDuhamelMultiplicative_sq`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_of_linear`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_iff_exists_linear`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_blochCompOp_iff`,
  `Papers.arxiv_2512_05798.isDuhamelMultiplicative_littleBlochCompOp_iff`

## Source correspondence

In `Multiplicative_operators_5-12-2025.tex`, Section 7
(`\label{duhalgsec}`, lines 928–1124):
* Duhamel Banach algebras and Duhamel multiplicative operators (lines 939–943):
  `IsDuhamelBanachAlgebra`, `IsDuhamelMultiplicative`.
* `\label{phi00}` (lines 944–954): `apply_zero_eq_zero_of_isDuhamelMultiplicative`,
  `apply_zero_eq_zero_of_isDuhamelMultiplicative_blochCompOp`,
  `apply_zero_eq_zero_of_isDuhamelMultiplicative_littleBlochCompOp`.
* Counterexample remark for $\varphi(z) = z^2$ (lines 955–959):
  `comp_sq_coord_mul_coord_apply_of_mem`, `comp_sq_coord_mul_comp_sq_coord_apply_of_mem`,
  `not_isDuhamelMultiplicative_sq`, `not_isDuhamelMultiplicative_blochCompOp_sq`,
  `not_isDuhamelMultiplicative_littleBlochCompOp_sq`.
* `\label{phiaz}` (lines 961–973): `isDuhamelMultiplicative_of_linear`,
  `isDuhamelMultiplicative_linear`.
* `\label{phipoly}` (lines 976–1067): `isDuhamelMultiplicative_iff_exists_linear`,
  `isDuhamelMultiplicative_blochCompOp_iff`, `isDuhamelMultiplicative_littleBlochCompOp_iff`.
* Bloch Duhamel Banach algebra theorem (lines 1077–1117): `DuhamelBlochAlgebra` and its
  `NormedCommRing`, `NormOneClass`, `NormedAlgebra ℂ`, `CompleteSpace`, `IsAnalyticDiskSpace`,
  and `IsDuhamelBanachAlgebra` instances.
* `\label{Boduhalg}` (lines 1119–1123): `duhamelLittleBlochSubalgebra`,
  `isClosed_duhamelLittleBlochSubalgebra`, `DuhamelLittleBlochAlgebra`, and its Banach-algebra
  instances and equivalences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05798

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Section 1: Duhamel Banach Algebras and Duhamel Multiplicative Operators -/

section DuhamelAlgebraDefs

private lemma segment_mem_ball_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [uIcc_of_le zero_le_one] at hs
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  constructor
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith [hs.2])]
    exact (mul_le_of_le_one_left (norm_nonneg z) (by linarith [hs.1])).trans_lt hz1
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz1

/-- Local congruence of `duhamelProduct` on `Metric.ball (0 : ℂ) 1`: if `f₁` agrees with `f₂` on
`Metric.ball (0 : ℂ) 1` and `g₁` agrees with `g₂` on `Metric.ball (0 : ℂ) 1`, then
`duhamelProduct f₁ g₁` agrees with `duhamelProduct f₂ g₂` on `Metric.ball (0 : ℂ) 1`. -/
theorem duhamelProduct_congr_ball {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : EqOn f₁ f₂ (ball (0 : ℂ) 1)) (hg : EqOn g₁ g₂ (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct f₁ g₁ z = duhamelProduct f₂ g₂ z := by
  rw [duhamelProduct_def, duhamelProduct_def, hf (mem_ball_self zero_lt_one), hg hz]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hseg := segment_mem_ball_of_mem hz hs
  have hderiv : deriv f₁ (((1 - s : ℝ) : ℂ) * z) = deriv f₂ (((1 - s : ℝ) : ℂ) * z) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hseg.1, hf⟩)
  rw [hderiv, hg hseg.2]

/-- Typeclass characterizing a commutative unital complex Banach algebra `X` of analytic functions
on the open unit disc `Metric.ball (0 : ℂ) 1` whose multiplication evaluates on
`Metric.ball (0 : ℂ) 1` as the Duhamel product `duhamelProduct` and whose multiplicative identity
`1` evaluates to `1` on `Metric.ball (0 : ℂ) 1`. -/
class IsDuhamelBanachAlgebra (X : Type*) [NormedCommRing X] [NormedAlgebra ℂ X]
    [CompleteSpace X] [FunLike X ℂ ℂ] [IsAnalyticDiskSpace X] : Prop where
  /-- Multiplication in `X` evaluates on `Metric.ball (0 : ℂ) 1` as `duhamelProduct`. -/
  mul_apply_of_mem :
    ∀ (f g : X) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → (f * g) z = duhamelProduct f g z
  /-- The multiplicative identity `1 : X` evaluates to `1` on `Metric.ball (0 : ℂ) 1`. -/
  one_apply_of_mem : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → (1 : X) z = 1

namespace IsDuhamelBanachAlgebra

variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
  [FunLike X ℂ ℂ] [IsAnalyticDiskSpace X] [IsDuhamelBanachAlgebra X]

/-- Pointwise evaluation of `algebraMap ℂ X c` on `Metric.ball (0 : ℂ) 1`. -/
theorem algebraMap_apply_of_mem (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (algebraMap ℂ X c) z = c := by
  rw [Algebra.algebraMap_eq_smul_one, IsAnalyticDiskSpace.smul_apply_of_mem c 1 hz,
    one_apply_of_mem hz, mul_one]

/-- Evaluation of `(f * g) 0` at the origin in a Duhamel Banach algebra equals `f 0 * g 0`. -/
theorem mul_zero_apply (f g : X) : (f * g) 0 = f 0 * g 0 := by
  rw [mul_apply_of_mem f g (mem_ball_self zero_lt_one), duhamelProduct_zero_apply]

end IsDuhamelBanachAlgebra

/-- A continuous linear operator `T : X →L[ℂ] X` on a normed `ℂ`-algebra `X` is Duhamel
multiplicative if `T (f * g) = T f * T g` for all `f, g : X`. -/
def IsDuhamelMultiplicative {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X]
    (T : X →L[ℂ] X) : Prop :=
  ∀ f g : X, T (f * g) = T f * T g

/-- Definitional unfolding of `IsDuhamelMultiplicative`. -/
theorem isDuhamelMultiplicative_def {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X]
    (T : X →L[ℂ] X) :
    IsDuhamelMultiplicative T = (∀ f g : X, T (f * g) = T f * T g) :=
  rfl

@[simp, grind =]
theorem isDuhamelMultiplicative_iff {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X]
    {T : X →L[ℂ] X} :
    IsDuhamelMultiplicative T ↔ ∀ f g : X, T (f * g) = T f * T g :=
  Iff.rfl

namespace IsDuhamelMultiplicative

variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X]

/-- The identity continuous linear operator on `X` is Duhamel multiplicative. -/
theorem id : IsDuhamelMultiplicative (ContinuousLinearMap.id ℂ X) :=
  fun _ _ ↦ rfl

/-- The zero continuous linear operator on `X` is Duhamel multiplicative. -/
theorem zero : IsDuhamelMultiplicative (0 : X →L[ℂ] X) :=
  fun _ _ ↦ by simp

/-- Duhamel multiplicative operators are closed under composition. -/
theorem comp {S T : X →L[ℂ] X} (hS : IsDuhamelMultiplicative S)
    (hT : IsDuhamelMultiplicative T) : IsDuhamelMultiplicative (S.comp T) :=
  fun f g ↦ by simp [hT f g, hS (T f) (T g)]

end IsDuhamelMultiplicative

end DuhamelAlgebraDefs

/-! ### Section 2: The Bloch Duhamel Banach Algebra $\mathcal{B}$ -/

section DuhamelBlochAlgebra

/-- The Bloch space `Complex.DiskBlochSpace` ($\mathcal{B}$) equipped with the Duhamel product
`blochDuhamelMul` as its multiplication, forming a commutative unital complex Banach algebra. -/
structure DuhamelBlochAlgebra where
  /-- Underlying function in `Complex.DiskBlochSpace`. -/
  toBloch : DiskBlochSpace

namespace DuhamelBlochAlgebra

/-- Function-like coercion evaluating `f : DuhamelBlochAlgebra` on `ℂ`. -/
instance instFunLike : FunLike DuhamelBlochAlgebra ℂ ℂ where
  coe f := f.toBloch
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toBloch (f : DuhamelBlochAlgebra) : (f.toBloch : ℂ → ℂ) = (f : ℂ → ℂ) :=
  rfl
@[simp, grind =] lemma coe_mk (f : DiskBlochSpace) :
    ((⟨f⟩ : DuhamelBlochAlgebra) : ℂ → ℂ) = (f : ℂ → ℂ) := rfl

/-- Pointwise extensionality on `ℂ` for `DuhamelBlochAlgebra`. -/
@[ext] theorem ext {f g : DuhamelBlochAlgebra} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Extensionality via equality of underlying `Complex.DiskBlochSpace` elements. -/
theorem ext_toBloch {f g : DuhamelBlochAlgebra} (h : f.toBloch = g.toBloch) : f = g := by
  cases f; cases g; simpa using h

/-- Extensionality on `Metric.ball (0 : ℂ) 1` for `DuhamelBlochAlgebra`. -/
theorem ext_on_ball {f g : DuhamelBlochAlgebra}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  ext_toBloch (DiskBlochSpace.ext_on_ball h)

/-- Normalization of `f : DuhamelBlochAlgebra` to `0` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : DuhamelBlochAlgebra) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toBloch.apply_eq_zero_of_notMem hz

/-- Holomorphicity of `f : DuhamelBlochAlgebra` on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn (f : DuhamelBlochAlgebra) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toBloch.differentiableOn

/-- Zero element of `DuhamelBlochAlgebra`. -/
noncomputable instance instZero : Zero DuhamelBlochAlgebra where zero := ⟨0⟩
/-- Multiplicative identity `1` of `DuhamelBlochAlgebra`. -/
noncomputable instance instOne : One DuhamelBlochAlgebra where one := ⟨DiskBlochSpace.monomial 0⟩
/-- Addition on `DuhamelBlochAlgebra`. -/
noncomputable instance instAdd : Add DuhamelBlochAlgebra where add f g := ⟨f.toBloch + g.toBloch⟩
/-- Negation on `DuhamelBlochAlgebra`. -/
noncomputable instance instNeg : Neg DuhamelBlochAlgebra where neg f := ⟨-f.toBloch⟩
/-- Subtraction on `DuhamelBlochAlgebra`. -/
noncomputable instance instSub : Sub DuhamelBlochAlgebra where sub f g := ⟨f.toBloch - g.toBloch⟩
/-- Duhamel multiplication on `DuhamelBlochAlgebra` via `blochDuhamelMul`. -/
noncomputable instance instMul : Mul DuhamelBlochAlgebra where
  mul f g := ⟨blochDuhamelMul f.toBloch g.toBloch⟩
/-- Complex scalar multiplication on `DuhamelBlochAlgebra`. -/
noncomputable instance instSMulComplex : SMul ℂ DuhamelBlochAlgebra where
  smul c f := ⟨c • f.toBloch⟩

@[simp, grind =] lemma toBloch_zero : (0 : DuhamelBlochAlgebra).toBloch = 0 := rfl
@[simp, grind =] lemma toBloch_one :
    (1 : DuhamelBlochAlgebra).toBloch = DiskBlochSpace.monomial 0 := rfl
@[simp, grind =] lemma toBloch_add (f g : DuhamelBlochAlgebra) :
    (f + g).toBloch = f.toBloch + g.toBloch := rfl
@[simp, grind =] lemma toBloch_neg (f : DuhamelBlochAlgebra) : (-f).toBloch = -f.toBloch := rfl
@[simp, grind =] lemma toBloch_sub (f g : DuhamelBlochAlgebra) :
    (f - g).toBloch = f.toBloch - g.toBloch := rfl
@[simp, grind =] lemma toBloch_mul (f g : DuhamelBlochAlgebra) :
    (f * g).toBloch = blochDuhamelMul f.toBloch g.toBloch := rfl
@[simp, grind =] lemma toBloch_smul (c : ℂ) (f : DuhamelBlochAlgebra) :
    (c • f).toBloch = c • f.toBloch := rfl
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : DuhamelBlochAlgebra) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : DuhamelBlochAlgebra) (z : ℂ) : (f + g) z = f z + g z :=
  rfl
@[simp, grind =] lemma neg_apply (f : DuhamelBlochAlgebra) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : DuhamelBlochAlgebra) (z : ℂ) : (f - g) z = f z - g z :=
  rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : DuhamelBlochAlgebra) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] lemma one_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : DuhamelBlochAlgebra) z = 1 := by
  change DiskBlochSpace.monomial 0 z = 1
  simpa using DiskBlochSpace.monomial_apply_of_mem 0 hz

@[simp, grind =] lemma mul_apply_of_mem (f g : DuhamelBlochAlgebra) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (f * g) z = duhamelProduct f g z :=
  blochDuhamelMul_apply_of_mem f.toBloch g.toBloch hz

/-- Commutative normed ring structure on `DuhamelBlochAlgebra` with exact Bloch norm
`‖f‖ = ‖f.toBloch‖` and constant-`1` submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖`. -/
noncomputable instance instNormedCommRing : NormedCommRing DuhamelBlochAlgebra where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := (· - ·); mul := (· * ·)
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  add_assoc f g h := ext_toBloch (add_assoc f.toBloch g.toBloch h.toBloch)
  zero_add f := ext_toBloch (zero_add f.toBloch)
  add_zero f := ext_toBloch (add_zero f.toBloch)
  neg_add_cancel f := ext_toBloch (neg_add_cancel f.toBloch)
  sub_eq_add_neg f g := ext_toBloch (sub_eq_add_neg f.toBloch g.toBloch)
  add_comm f g := ext_toBloch (add_comm f.toBloch g.toBloch)
  mul_assoc f g h := ext_toBloch (blochDuhamelMul_assoc f.toBloch g.toBloch h.toBloch)
  one_mul f := ext_toBloch (blochDuhamelMul_monomial_zero_left f.toBloch)
  mul_one f := ext_toBloch (blochDuhamelMul_monomial_zero_right f.toBloch)
  left_distrib f g h := ext_toBloch (blochDuhamelMul_add_right f.toBloch g.toBloch h.toBloch)
  right_distrib f g h := ext_toBloch (blochDuhamelMul_add_left f.toBloch g.toBloch h.toBloch)
  zero_mul f := ext_toBloch (by
    simpa using blochDuhamelMul_smul_left (0 : ℂ) f.toBloch f.toBloch)
  mul_zero f := ext_toBloch (by
    simpa using blochDuhamelMul_smul_right (0 : ℂ) f.toBloch f.toBloch)
  mul_comm f g := ext_toBloch (blochDuhamelMul_comm f.toBloch g.toBloch)
  norm f := ‖f.toBloch‖; dist f g := dist f.toBloch g.toBloch
  dist_self f := dist_self f.toBloch
  dist_comm f g := dist_comm f.toBloch g.toBloch
  dist_triangle f g h := dist_triangle f.toBloch g.toBloch h.toBloch
  eq_of_dist_eq_zero h := ext_toBloch (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toBloch g.toBloch = ‖-f.toBloch + g.toBloch‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]
  norm_mul_le f g := norm_blochDuhamelMul_le f.toBloch g.toBloch

@[simp, grind =] lemma norm_toBloch (f : DuhamelBlochAlgebra) : ‖f.toBloch‖ = ‖f‖ := rfl

/-- Definitional unfolding of the norm on `DuhamelBlochAlgebra`. -/
lemma norm_def (f : DuhamelBlochAlgebra) : ‖f‖ = ‖f 0‖ + f.toBloch.seminorm := rfl

/-- Exact unit-norm class `‖(1 : DuhamelBlochAlgebra)‖ = 1`. -/
instance instNormOneClass : NormOneClass DuhamelBlochAlgebra where
  norm_one := DiskBlochSpace.norm_monomial_zero

/-- Nontriviality of `DuhamelBlochAlgebra`. -/
instance instNontrivial : Nontrivial DuhamelBlochAlgebra := NormOneClass.nontrivial

/-- Complex normed algebra structure on `DuhamelBlochAlgebra`. -/
noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ DuhamelBlochAlgebra where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨c • DiskBlochSpace.monomial 0⟩
      map_one' := ext_toBloch (one_smul ℂ _)
      map_mul' := fun a b ↦ ext_toBloch (by
        change (a * b) • DiskBlochSpace.monomial 0 =
          blochDuhamelMul (a • DiskBlochSpace.monomial 0) (b • DiskBlochSpace.monomial 0)
        rw [blochDuhamelMul_smul_left, blochDuhamelMul_smul_right,
          blochDuhamelMul_monomial_zero_left, mul_smul])
      map_zero' := ext_toBloch (zero_smul ℂ _)
      map_add' := fun a b ↦ ext_toBloch (add_smul a b _) }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext_toBloch (by
    change c • f.toBloch = blochDuhamelMul (c • DiskBlochSpace.monomial 0) f.toBloch
    rw [blochDuhamelMul_smul_left, blochDuhamelMul_monomial_zero_left])
  norm_smul_le c f := norm_smul_le c f.toBloch

@[simp, grind =] lemma toBloch_algebraMap (c : ℂ) :
    (algebraMap ℂ DuhamelBlochAlgebra c).toBloch = c • DiskBlochSpace.monomial 0 := rfl

/-- Canonical `ℂ`-linear isometric equivalence between `DuhamelBlochAlgebra` and
`Complex.DiskBlochSpace`. -/
noncomputable def toBlochLinearIsometryEquiv : DuhamelBlochAlgebra ≃ₗᵢ[ℂ] DiskBlochSpace where
  toFun := toBloch; invFun f := ⟨f⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp, grind =] lemma toBlochLinearIsometryEquiv_apply (f : DuhamelBlochAlgebra) :
    toBlochLinearIsometryEquiv f = f.toBloch := rfl
@[simp, grind =] lemma toBlochLinearIsometryEquiv_symm_apply (f : DiskBlochSpace) :
    toBlochLinearIsometryEquiv.symm f = ⟨f⟩ := rfl

/-- Completeness of `DuhamelBlochAlgebra` transported isometrically from
`Complex.DiskBlochSpace`. -/
instance instCompleteSpace : CompleteSpace DuhamelBlochAlgebra :=
  (completeSpace_iff_isComplete_range
    toBlochLinearIsometryEquiv.isometry.isUniformEmbedding.isUniformInducing).mpr
    (by rw [toBlochLinearIsometryEquiv.surjective.range_eq]; exact isComplete_univ)

/-- `DuhamelBlochAlgebra` is a normed space of analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpace : IsAnalyticDiskSpace DuhamelBlochAlgebra where
  differentiableOn f := f.differentiableOn; ext_ball := ext_on_ball
  add_apply_of_mem f g _ _ := add_apply f g _; smul_apply_of_mem c f _ _ := smul_apply c f _

/-- The Bloch space `DuhamelBlochAlgebra` is a commutative unital complex Banach algebra under the
Duhamel product. -/
instance instIsDuhamelBanachAlgebra : IsDuhamelBanachAlgebra DuhamelBlochAlgebra where
  mul_apply_of_mem f g _ hz := mul_apply_of_mem f g hz; one_apply_of_mem := one_apply_of_mem

/-- The `n`-th monomial $z \mapsto z^n$ in `DuhamelBlochAlgebra`. -/
noncomputable def monomial (n : ℕ) : DuhamelBlochAlgebra := ⟨DiskBlochSpace.monomial n⟩

/-- Definitional unfolding of `DuhamelBlochAlgebra.monomial`. -/
lemma monomial_def (n : ℕ) : (monomial n).toBloch = DiskBlochSpace.monomial n := rfl
@[simp, grind =] lemma toBloch_monomial (n : ℕ) :
    (monomial n).toBloch = DiskBlochSpace.monomial n := rfl
@[simp, grind =] lemma monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := DiskBlochSpace.monomial_apply_of_mem n hz

/-- Beta-factorial Duhamel multiplication formula for monomials in `DuhamelBlochAlgebra`. -/
theorem monomial_mul_monomial (m n : ℕ) :
    monomial m * monomial n =
      ((m.factorial * n.factorial : ℂ) / (m + n).factorial) • monomial (m + n) :=
  ext_toBloch (blochDuhamelMul_monomial m n)

/-- Embedding of complex polynomials into `DuhamelBlochAlgebra`. -/
noncomputable def ofPolynomial (P : Polynomial ℂ) : DuhamelBlochAlgebra := ⟨ofPolynomialBloch P⟩

@[simp, grind =] lemma toBloch_ofPolynomial (P : Polynomial ℂ) :
    (ofPolynomial P).toBloch = ofPolynomialBloch P := rfl
@[simp, grind =] lemma ofPolynomial_apply_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomial P z = P.eval z :=
  ofPolynomialBloch_apply_of_mem P hz

/-- The coordinate function $z \mapsto z$ in `DuhamelBlochAlgebra`. -/
noncomputable def coord : DuhamelBlochAlgebra := monomial 1

/-- Definitional unfolding of `DuhamelBlochAlgebra.coord`. -/
lemma coord_def : coord = monomial 1 := rfl
@[simp, grind =] lemma toBloch_coord : coord.toBloch = DiskBlochSpace.monomial 1 := rfl
@[simp, grind =] lemma coord_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    coord z = z := by simpa [coord] using monomial_apply_of_mem 1 hz
@[simp] lemma norm_coord : ‖coord‖ = 1 := DiskBlochSpace.norm_monomial_one

/-- Bounded composition operator $C_\varphi : \mathcal{B} \to \mathcal{B}$ on
`DuhamelBlochAlgebra` induced by an analytic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def compOp {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    DuhamelBlochAlgebra →L[ℂ] DuhamelBlochAlgebra :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨diskBlochCompOp hφ.differentiableOn hφ.mapsTo f.toBloch⟩
      map_add' := fun f g ↦ ext_toBloch
        (map_add (diskBlochCompOp hφ.differentiableOn hφ.mapsTo) f.toBloch g.toBloch)
      map_smul' := fun c f ↦ ext_toBloch
        (map_smul (diskBlochCompOp hφ.differentiableOn hφ.mapsTo) c f.toBloch) }
    ‖diskBlochCompOp hφ.differentiableOn hφ.mapsTo‖
    fun f ↦ (diskBlochCompOp hφ.differentiableOn hφ.mapsTo).le_opNorm f.toBloch

/-- Definitional unfolding of `DuhamelBlochAlgebra.compOp` on `toBloch`. -/
lemma compOp_def {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (f : DuhamelBlochAlgebra) :
    (compOp hφ f).toBloch = diskBlochCompOp hφ.differentiableOn hφ.mapsTo f.toBloch := rfl
@[simp, grind =] lemma toBloch_compOp {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : DuhamelBlochAlgebra) :
    (compOp hφ f).toBloch = diskBlochCompOp hφ.differentiableOn hφ.mapsTo f.toBloch := rfl
@[simp, grind =] lemma compOp_apply_of_mem {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : DuhamelBlochAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOp hφ f z = f (φ z) :=
  diskBlochCompOp_apply_of_mem hφ.differentiableOn hφ.mapsTo f.toBloch hz

end DuhamelBlochAlgebra

end DuhamelBlochAlgebra

/-! ### Section 3: The Little Bloch Closed Banach Subalgebra $\mathcal{B}_0$ -/

section DuhamelLittleBlochAlgebra

/-- The little Bloch space $\mathcal{B}_0$ realized as a `ℂ`-subalgebra of the Bloch Duhamel
algebra `DuhamelBlochAlgebra`. -/
noncomputable def duhamelLittleBlochSubalgebra : Subalgebra ℂ DuhamelBlochAlgebra where
  carrier := {f : DuhamelBlochAlgebra | f.toBloch ∈ littleBlochSubmodule}
  mul_mem' {f g} hf hg := satisfiesLittleBloch_duhamelProduct ⟨f.toBloch, hf⟩ ⟨g.toBloch, hg⟩
  one_mem' := by
    change DiskBlochSpace.monomial 0 ∈ littleBlochSubmodule
    rw [← LittleBlochSpace.toBloch_monomial 0]
    exact (LittleBlochSpace.monomial 0).toBloch_mem_submodule
  add_mem' hf hg := littleBlochSubmodule.add_mem hf hg
  zero_mem' := littleBlochSubmodule.zero_mem
  algebraMap_mem' c := by
    change c • DiskBlochSpace.monomial 0 ∈ littleBlochSubmodule
    rw [← LittleBlochSpace.toBloch_monomial 0]
    exact littleBlochSubmodule.smul_mem c (LittleBlochSpace.monomial 0).toBloch_mem_submodule

/-- Definitional unfolding of the carrier of `duhamelLittleBlochSubalgebra`. -/
theorem duhamelLittleBlochSubalgebra_def :
    (duhamelLittleBlochSubalgebra : Set DuhamelBlochAlgebra) =
      {f : DuhamelBlochAlgebra | f.toBloch ∈ littleBlochSubmodule} :=
  rfl

@[simp, grind =]
theorem mem_duhamelLittleBlochSubalgebra_iff {f : DuhamelBlochAlgebra} :
    f ∈ duhamelLittleBlochSubalgebra ↔ f.toBloch ∈ littleBlochSubmodule :=
  Iff.rfl

/-- Characterization of membership in `duhamelLittleBlochSubalgebra` via `SatisfiesLittleBloch`. -/
theorem mem_duhamelLittleBlochSubalgebra_iff_satisfiesLittleBloch {f : DuhamelBlochAlgebra} :
    f ∈ duhamelLittleBlochSubalgebra ↔ SatisfiesLittleBloch f :=
  Iff.rfl

/-- The little Bloch subalgebra `duhamelLittleBlochSubalgebra` is norm-closed in
`DuhamelBlochAlgebra`, making $\mathcal{B}_0$ a Banach subalgebra of the Duhamel algebra
$\mathcal{B}$. -/
theorem isClosed_duhamelLittleBlochSubalgebra :
    IsClosed (duhamelLittleBlochSubalgebra : Set DuhamelBlochAlgebra) :=
  isClosed_littleBlochSubmodule.preimage DuhamelBlochAlgebra.toBlochLinearIsometryEquiv.continuous

/-- Completeness of `duhamelLittleBlochSubalgebra` as a closed subalgebra of the Banach algebra
`DuhamelBlochAlgebra`. -/
instance instCompleteSpaceDuhamelLittleBlochSubalgebra :
    CompleteSpace duhamelLittleBlochSubalgebra :=
  isClosed_duhamelLittleBlochSubalgebra.completeSpace_coe

/-- The little Bloch space `LittleBlochSpace` ($\mathcal{B}_0$) equipped with the Duhamel product
`littleBlochDuhamelMul` as its multiplication, forming a commutative unital complex Banach algebra
isometrically isomorphic to `duhamelLittleBlochSubalgebra`. -/
structure DuhamelLittleBlochAlgebra where
  /-- Underlying function in `LittleBlochSpace`. -/
  toLittleBloch : LittleBlochSpace

namespace DuhamelLittleBlochAlgebra

/-- Function-like coercion evaluating `f : DuhamelLittleBlochAlgebra` on `ℂ`. -/
instance instFunLike : FunLike DuhamelLittleBlochAlgebra ℂ ℂ where
  coe f := f.toLittleBloch
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toLittleBloch (f : DuhamelLittleBlochAlgebra) :
    (f.toLittleBloch : ℂ → ℂ) = (f : ℂ → ℂ) := rfl
@[simp, grind =] lemma coe_mk (f : LittleBlochSpace) :
    ((⟨f⟩ : DuhamelLittleBlochAlgebra) : ℂ → ℂ) = (f : ℂ → ℂ) := rfl

/-- Pointwise extensionality on `ℂ` for `DuhamelLittleBlochAlgebra`. -/
@[ext] theorem ext {f g : DuhamelLittleBlochAlgebra} (h : ∀ z : ℂ, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- Extensionality via equality of underlying `LittleBlochSpace` elements. -/
theorem ext_toLittleBloch {f g : DuhamelLittleBlochAlgebra}
    (h : f.toLittleBloch = g.toLittleBloch) : f = g := by cases f; cases g; simpa using h

/-- Extensionality on `Metric.ball (0 : ℂ) 1` for `DuhamelLittleBlochAlgebra`. -/
theorem ext_on_ball {f g : DuhamelLittleBlochAlgebra}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g :=
  ext_toLittleBloch (LittleBlochSpace.ext_on_ball h)

/-- Normalization of `f : DuhamelLittleBlochAlgebra` to `0` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma apply_eq_zero_of_notMem (f : DuhamelLittleBlochAlgebra) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.toLittleBloch.apply_eq_zero_of_notMem hz

/-- Holomorphicity of `f : DuhamelLittleBlochAlgebra` on `Metric.ball (0 : ℂ) 1`. -/
lemma differentiableOn (f : DuhamelLittleBlochAlgebra) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.toLittleBloch.differentiableOn

/-- Vanishing boundary Bloch property of `f : DuhamelLittleBlochAlgebra`. -/
lemma satisfiesLittleBloch (f : DuhamelLittleBlochAlgebra) : SatisfiesLittleBloch f :=
  f.toLittleBloch.satisfiesLittleBloch

/-- Zero element of `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instZero : Zero DuhamelLittleBlochAlgebra where zero := ⟨0⟩
/-- Multiplicative identity `1` of `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instOne : One DuhamelLittleBlochAlgebra where
  one := ⟨LittleBlochSpace.monomial 0⟩
/-- Addition on `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instAdd : Add DuhamelLittleBlochAlgebra where
  add f g := ⟨f.toLittleBloch + g.toLittleBloch⟩
/-- Negation on `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instNeg : Neg DuhamelLittleBlochAlgebra where neg f := ⟨-f.toLittleBloch⟩
/-- Subtraction on `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instSub : Sub DuhamelLittleBlochAlgebra where
  sub f g := ⟨f.toLittleBloch - g.toLittleBloch⟩
/-- Duhamel multiplication on `DuhamelLittleBlochAlgebra` via `littleBlochDuhamelMul`. -/
noncomputable instance instMul : Mul DuhamelLittleBlochAlgebra where
  mul f g := ⟨littleBlochDuhamelMul f.toLittleBloch g.toLittleBloch⟩
/-- Complex scalar multiplication on `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instSMulComplex : SMul ℂ DuhamelLittleBlochAlgebra where
  smul c f := ⟨c • f.toLittleBloch⟩

@[simp, grind =] lemma toLittleBloch_zero : (0 : DuhamelLittleBlochAlgebra).toLittleBloch = 0 :=
  rfl
@[simp, grind =] lemma toLittleBloch_one :
    (1 : DuhamelLittleBlochAlgebra).toLittleBloch = LittleBlochSpace.monomial 0 := rfl
@[simp, grind =] lemma toLittleBloch_add (f g : DuhamelLittleBlochAlgebra) :
    (f + g).toLittleBloch = f.toLittleBloch + g.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBloch_neg (f : DuhamelLittleBlochAlgebra) :
    (-f).toLittleBloch = -f.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBloch_sub (f g : DuhamelLittleBlochAlgebra) :
    (f - g).toLittleBloch = f.toLittleBloch - g.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBloch_mul (f g : DuhamelLittleBlochAlgebra) :
    (f * g).toLittleBloch = littleBlochDuhamelMul f.toLittleBloch g.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBloch_smul (c : ℂ) (f : DuhamelLittleBlochAlgebra) :
    (c • f).toLittleBloch = c • f.toLittleBloch := rfl
@[simp, grind =] lemma zero_apply (z : ℂ) : (0 : DuhamelLittleBlochAlgebra) z = 0 := rfl
@[simp, grind =] lemma add_apply (f g : DuhamelLittleBlochAlgebra) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] lemma neg_apply (f : DuhamelLittleBlochAlgebra) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] lemma sub_apply (f g : DuhamelLittleBlochAlgebra) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (f : DuhamelLittleBlochAlgebra) (z : ℂ) :
    (c • f) z = c * f z := rfl

@[simp, grind =] lemma one_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : DuhamelLittleBlochAlgebra) z = 1 := by
  change LittleBlochSpace.monomial 0 z = 1
  simpa using LittleBlochSpace.monomial_apply_of_mem 0 hz

@[simp, grind =] lemma mul_apply_of_mem (f g : DuhamelLittleBlochAlgebra) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (f * g) z = duhamelProduct f g z :=
  littleBlochDuhamelMul_apply_of_mem f.toLittleBloch g.toLittleBloch hz

/-- Commutative normed ring structure on `DuhamelLittleBlochAlgebra` with exact Bloch norm
`‖f‖ = ‖f.toLittleBloch‖` and constant-`1` submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖`. -/
noncomputable instance instNormedCommRing : NormedCommRing DuhamelLittleBlochAlgebra where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := (· - ·); mul := (· * ·)
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  add_assoc f g h := ext_toLittleBloch (add_assoc f.toLittleBloch g.toLittleBloch h.toLittleBloch)
  zero_add f := ext_toLittleBloch (zero_add f.toLittleBloch)
  add_zero f := ext_toLittleBloch (add_zero f.toLittleBloch)
  neg_add_cancel f := ext_toLittleBloch (neg_add_cancel f.toLittleBloch)
  sub_eq_add_neg f g := ext_toLittleBloch (sub_eq_add_neg f.toLittleBloch g.toLittleBloch)
  add_comm f g := ext_toLittleBloch (add_comm f.toLittleBloch g.toLittleBloch)
  mul_assoc f g h := ext_toLittleBloch
    (littleBlochDuhamelMul_assoc f.toLittleBloch g.toLittleBloch h.toLittleBloch)
  one_mul f := ext_toLittleBloch (littleBlochDuhamelMul_monomial_zero_left f.toLittleBloch)
  mul_one f := ext_toLittleBloch (littleBlochDuhamelMul_monomial_zero_right f.toLittleBloch)
  left_distrib f g h := ext_toLittleBloch (LittleBlochSpace.ext_toBloch
    (blochDuhamelMul_add_right f.toLittleBloch.toBloch g.toLittleBloch.toBloch
      h.toLittleBloch.toBloch))
  right_distrib f g h := ext_toLittleBloch (LittleBlochSpace.ext_toBloch
    (blochDuhamelMul_add_left f.toLittleBloch.toBloch g.toLittleBloch.toBloch
      h.toLittleBloch.toBloch))
  zero_mul f := ext_toLittleBloch (LittleBlochSpace.ext_toBloch (by
    simpa using blochDuhamelMul_smul_left (0 : ℂ) f.toLittleBloch.toBloch
      f.toLittleBloch.toBloch))
  mul_zero f := ext_toLittleBloch (LittleBlochSpace.ext_toBloch (by
    simpa using blochDuhamelMul_smul_right (0 : ℂ) f.toLittleBloch.toBloch
      f.toLittleBloch.toBloch))
  mul_comm f g := ext_toLittleBloch (littleBlochDuhamelMul_comm f.toLittleBloch g.toLittleBloch)
  norm f := ‖f.toLittleBloch‖; dist f g := dist f.toLittleBloch g.toLittleBloch
  dist_self f := dist_self f.toLittleBloch
  dist_comm f g := dist_comm f.toLittleBloch g.toLittleBloch
  dist_triangle f g h := dist_triangle f.toLittleBloch g.toLittleBloch h.toLittleBloch
  eq_of_dist_eq_zero h := ext_toLittleBloch (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toLittleBloch g.toLittleBloch = ‖-f.toLittleBloch + g.toLittleBloch‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add, add_comm]
  norm_mul_le f g := norm_littleBlochDuhamelMul_le f.toLittleBloch g.toLittleBloch

@[simp, grind =] lemma norm_toLittleBloch (f : DuhamelLittleBlochAlgebra) :
    ‖f.toLittleBloch‖ = ‖f‖ := rfl

/-- Exact unit-norm class `‖(1 : DuhamelLittleBlochAlgebra)‖ = 1`. -/
instance instNormOneClass : NormOneClass DuhamelLittleBlochAlgebra where
  norm_one := by
    change ‖(LittleBlochSpace.monomial 0).toBloch‖ = 1
    rw [LittleBlochSpace.toBloch_monomial, DiskBlochSpace.norm_monomial_zero]

/-- Nontriviality of `DuhamelLittleBlochAlgebra`. -/
instance instNontrivial : Nontrivial DuhamelLittleBlochAlgebra := NormOneClass.nontrivial

/-- Complex normed algebra structure on `DuhamelLittleBlochAlgebra`. -/
noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ DuhamelLittleBlochAlgebra where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ ⟨c • LittleBlochSpace.monomial 0⟩
      map_one' := ext_toLittleBloch (one_smul ℂ _)
      map_mul' := fun a b ↦ ext_toLittleBloch (LittleBlochSpace.ext_toBloch (by
        change (a * b) • (LittleBlochSpace.monomial 0).toBloch =
          blochDuhamelMul (a • (LittleBlochSpace.monomial 0).toBloch)
            (b • (LittleBlochSpace.monomial 0).toBloch)
        rw [LittleBlochSpace.toBloch_monomial, blochDuhamelMul_smul_left,
          blochDuhamelMul_smul_right, blochDuhamelMul_monomial_zero_left, mul_smul]))
      map_zero' := ext_toLittleBloch (zero_smul ℂ _)
      map_add' := fun a b ↦ ext_toLittleBloch (add_smul a b _) }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext_toLittleBloch (LittleBlochSpace.ext_toBloch (by
    change c • f.toLittleBloch.toBloch =
      blochDuhamelMul (c • (LittleBlochSpace.monomial 0).toBloch) f.toLittleBloch.toBloch
    rw [LittleBlochSpace.toBloch_monomial, blochDuhamelMul_smul_left,
      blochDuhamelMul_monomial_zero_left]))
  norm_smul_le c f := norm_smul_le c f.toLittleBloch

@[simp, grind =] lemma toLittleBloch_algebraMap (c : ℂ) :
    (algebraMap ℂ DuhamelLittleBlochAlgebra c).toLittleBloch =
      c • LittleBlochSpace.monomial 0 := rfl

/-- Canonical `ℂ`-linear isometric equivalence between `DuhamelLittleBlochAlgebra` and
`LittleBlochSpace`. -/
noncomputable def toLittleBlochLinearIsometryEquiv :
    DuhamelLittleBlochAlgebra ≃ₗᵢ[ℂ] LittleBlochSpace where
  toFun := toLittleBloch; invFun f := ⟨f⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp, grind =] lemma toLittleBlochLinearIsometryEquiv_apply (f : DuhamelLittleBlochAlgebra) :
    toLittleBlochLinearIsometryEquiv f = f.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBlochLinearIsometryEquiv_symm_apply (f : LittleBlochSpace) :
    toLittleBlochLinearIsometryEquiv.symm f = ⟨f⟩ := rfl

/-- Completeness of `DuhamelLittleBlochAlgebra` transported isometrically from
`LittleBlochSpace`. -/
instance instCompleteSpace : CompleteSpace DuhamelLittleBlochAlgebra :=
  (completeSpace_iff_isComplete_range
    toLittleBlochLinearIsometryEquiv.isometry.isUniformEmbedding.isUniformInducing).mpr
    (by rw [toLittleBlochLinearIsometryEquiv.surjective.range_eq]; exact isComplete_univ)

/-- `DuhamelLittleBlochAlgebra` is a normed space of analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpace : IsAnalyticDiskSpace DuhamelLittleBlochAlgebra where
  differentiableOn f := f.differentiableOn; ext_ball := ext_on_ball
  add_apply_of_mem f g _ _ := add_apply f g _; smul_apply_of_mem c f _ _ := smul_apply c f _

/-- The little Bloch space `DuhamelLittleBlochAlgebra` is a commutative unital complex Banach
algebra under the Duhamel product. -/
instance instIsDuhamelBanachAlgebra : IsDuhamelBanachAlgebra DuhamelLittleBlochAlgebra where
  mul_apply_of_mem f g _ hz := mul_apply_of_mem f g hz; one_apply_of_mem := one_apply_of_mem

/-- Canonical injective `ℂ`-algebra homomorphism embedding `DuhamelLittleBlochAlgebra` into
`DuhamelBlochAlgebra`. -/
noncomputable def toBlochAlgHom : DuhamelLittleBlochAlgebra →ₐ[ℂ] DuhamelBlochAlgebra where
  toFun f := ⟨f.toLittleBloch.toBloch⟩
  map_one' := DuhamelBlochAlgebra.ext_toBloch (LittleBlochSpace.toBloch_monomial 0)
  map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' c := DuhamelBlochAlgebra.ext_toBloch (by simp)

@[simp, grind =] lemma toBlochAlgHom_apply (f : DuhamelLittleBlochAlgebra) :
    (toBlochAlgHom f).toBloch = f.toLittleBloch.toBloch := rfl

/-- Isometric `ℂ`-linear embedding of `DuhamelLittleBlochAlgebra` into `DuhamelBlochAlgebra`. -/
noncomputable def toBlochLinearIsometry :
    DuhamelLittleBlochAlgebra →ₗᵢ[ℂ] DuhamelBlochAlgebra where
  toFun f := ⟨f.toLittleBloch.toBloch⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp, grind =] lemma toBlochLinearIsometry_apply (f : DuhamelLittleBlochAlgebra) :
    toBlochLinearIsometry f = toBlochAlgHom f := rfl

/-- Canonical `ℂ`-algebra isomorphism between `DuhamelLittleBlochAlgebra` and
`duhamelLittleBlochSubalgebra`. -/
noncomputable def equivSubalgebraAlgEquiv :
    DuhamelLittleBlochAlgebra ≃ₐ[ℂ] duhamelLittleBlochSubalgebra where
  toFun f := ⟨⟨f.toLittleBloch.toBloch⟩, f.toLittleBloch.toBloch_mem_submodule⟩
  invFun g := ⟨⟨g.1.toBloch, g.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' c := Subtype.ext (DuhamelBlochAlgebra.ext_toBloch (by simp))

@[simp, grind =] lemma coe_equivSubalgebraAlgEquiv (f : DuhamelLittleBlochAlgebra) :
    (equivSubalgebraAlgEquiv f : DuhamelBlochAlgebra) = toBlochAlgHom f := rfl
@[simp, grind =] lemma equivSubalgebraAlgEquiv_symm_apply (g : duhamelLittleBlochSubalgebra) :
    equivSubalgebraAlgEquiv.symm g = ⟨⟨g.1.toBloch, g.2⟩⟩ := rfl

/-- Canonical `ℂ`-linear isometric equivalence between `DuhamelLittleBlochAlgebra` and
`duhamelLittleBlochSubalgebra`. -/
noncomputable def equivSubalgebraLinearIsometryEquiv :
    DuhamelLittleBlochAlgebra ≃ₗᵢ[ℂ] duhamelLittleBlochSubalgebra where
  toFun := equivSubalgebraAlgEquiv; invFun := equivSubalgebraAlgEquiv.symm
  left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

@[simp, grind =] lemma equivSubalgebraLinearIsometryEquiv_apply (f : DuhamelLittleBlochAlgebra) :
    equivSubalgebraLinearIsometryEquiv f = equivSubalgebraAlgEquiv f := rfl
@[simp, grind =] lemma equivSubalgebraLinearIsometryEquiv_symm_apply
    (g : duhamelLittleBlochSubalgebra) :
    equivSubalgebraLinearIsometryEquiv.symm g = equivSubalgebraAlgEquiv.symm g := rfl

/-- The `n`-th monomial $z \mapsto z^n$ in `DuhamelLittleBlochAlgebra`. -/
noncomputable def monomial (n : ℕ) : DuhamelLittleBlochAlgebra := ⟨LittleBlochSpace.monomial n⟩

/-- Definitional unfolding of `DuhamelLittleBlochAlgebra.monomial`. -/
lemma monomial_def (n : ℕ) : (monomial n).toLittleBloch = LittleBlochSpace.monomial n := rfl
@[simp, grind =] lemma toLittleBloch_monomial (n : ℕ) :
    (monomial n).toLittleBloch = LittleBlochSpace.monomial n := rfl
@[simp, grind =] lemma monomial_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial n z = z ^ n := LittleBlochSpace.monomial_apply_of_mem n hz

/-- Beta-factorial Duhamel multiplication formula for monomials in `DuhamelLittleBlochAlgebra`. -/
theorem monomial_mul_monomial (m n : ℕ) :
    monomial m * monomial n =
      ((m.factorial * n.factorial : ℂ) / (m + n).factorial) • monomial (m + n) :=
  ext_toLittleBloch (littleBlochDuhamelMul_monomial m n)

/-- Embedding of complex polynomials into `DuhamelLittleBlochAlgebra`. -/
noncomputable def ofPolynomial (P : Polynomial ℂ) : DuhamelLittleBlochAlgebra :=
  ⟨LittleBlochSpace.ofPolynomial P⟩

@[simp, grind =] lemma toLittleBloch_ofPolynomial (P : Polynomial ℂ) :
    (ofPolynomial P).toLittleBloch = LittleBlochSpace.ofPolynomial P := rfl
@[simp, grind =] lemma ofPolynomial_apply_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomial P z = P.eval z :=
  LittleBlochSpace.ofPolynomial_apply_of_mem P hz

/-- The coordinate function $z \mapsto z$ in `DuhamelLittleBlochAlgebra`. -/
noncomputable def coord : DuhamelLittleBlochAlgebra := monomial 1

/-- Definitional unfolding of `DuhamelLittleBlochAlgebra.coord`. -/
lemma coord_def : coord = monomial 1 := rfl
@[simp, grind =] lemma toLittleBloch_coord :
    coord.toLittleBloch = LittleBlochSpace.monomial 1 := rfl
@[simp, grind =] lemma coord_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    coord z = z := by simpa [coord] using monomial_apply_of_mem 1 hz
@[simp] lemma norm_coord : ‖coord‖ = 1 := by
  change ‖(LittleBlochSpace.monomial 1).toBloch‖ = 1
  rw [LittleBlochSpace.toBloch_monomial, DiskBlochSpace.norm_monomial_one]

/-- Bounded composition operator $C_\varphi : \mathcal{B}_0 \to \mathcal{B}_0$ on
`DuhamelLittleBlochAlgebra` induced by a self-map `φ : LittleBlochSpace` of
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def compOp (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    DuhamelLittleBlochAlgebra →L[ℂ] DuhamelLittleBlochAlgebra :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨littleBlochCompOp φ hmaps f.toLittleBloch⟩
      map_add' := fun f g ↦ ext_toLittleBloch
        (map_add (littleBlochCompOp φ hmaps) f.toLittleBloch g.toLittleBloch)
      map_smul' := fun c f ↦ ext_toLittleBloch
        (map_smul (littleBlochCompOp φ hmaps) c f.toLittleBloch) }
    ‖littleBlochCompOp φ hmaps‖
    fun f ↦ (littleBlochCompOp φ hmaps).le_opNorm f.toLittleBloch

/-- Definitional unfolding of `DuhamelLittleBlochAlgebra.compOp` on `toLittleBloch`. -/
lemma compOp_def (φ : LittleBlochSpace) (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DuhamelLittleBlochAlgebra) :
    (compOp φ hmaps f).toLittleBloch = littleBlochCompOp φ hmaps f.toLittleBloch := rfl
@[simp, grind =] lemma toLittleBloch_compOp (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : DuhamelLittleBlochAlgebra) :
    (compOp φ hmaps f).toLittleBloch = littleBlochCompOp φ hmaps f.toLittleBloch := rfl
@[simp, grind =] lemma compOp_apply_of_mem (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DuhamelLittleBlochAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOp φ hmaps f z = f (φ z) :=
  littleBlochCompOp_apply_of_mem φ hmaps f.toLittleBloch hz

end DuhamelLittleBlochAlgebra

end DuhamelLittleBlochAlgebra

/-! ### Section 4: Characterization of Duhamel Multiplicative Composition Operators -/

section CompositionCharacterization

section GeneralDuhamelAlgebra

variable {X : Type*} [NormedCommRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
  [FunLike X ℂ ℂ] [IsAnalyticDiskSpace X] [IsDuhamelBanachAlgebra X]

/-- In any Duhamel Banach algebra `X`, the Duhamel square of an element `coord : X` representing
the coordinate function $z \mapsto z$ on `Metric.ball (0 : ℂ) 1` evaluates to $z^2 / 2$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem coord_mul_coord_apply_of_mem {coord : X}
    (hcoord : ∀ z ∈ ball (0 : ℂ) 1, coord z = z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (coord * coord) z = z ^ 2 / 2 := by
  have heq : EqOn (coord : ℂ → ℂ) (· ^ 1) (ball (0 : ℂ) 1) := fun w hw ↦ by simp [hcoord w hw]
  rw [IsDuhamelBanachAlgebra.mul_apply_of_mem coord coord hz,
    duhamelProduct_congr_ball heq heq hz, duhamelProduct_pow 1 1 z]
  dsimp [Nat.factorial]; ring

/-- If `C_φ : X →L[ℂ] X` is a Duhamel multiplicative composition operator induced by an analytic
self-map `φ` of `Metric.ball (0 : ℂ) 1` on a Duhamel Banach algebra `X` containing the coordinate
function $z \mapsto z$, then `φ 0 = 0`. -/
theorem apply_zero_eq_zero_of_isDuhamelMultiplicative {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (φ z))
    (hcoord : ∃ coord : X, ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    (hmul : IsDuhamelMultiplicative C_φ) :
    φ 0 = 0 := by
  rcases hcoord with ⟨coord, hcoord'⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ0 : φ 0 ∈ ball (0 : ℂ) 1 := hφ.apply_mem h0
  have heval : C_φ (coord * coord) 0 = (C_φ coord * C_φ coord) 0 :=
    DFunLike.congr_fun (hmul coord coord) 0
  rw [hC (coord * coord) 0 h0, coord_mul_coord_apply_of_mem hcoord' hφ0,
    IsDuhamelBanachAlgebra.mul_zero_apply, hC coord 0 h0, hcoord' (φ 0) hφ0] at heval
  exact mul_self_eq_zero.mp (by linear_combination -2 * heval)

/-- For the self-map $\varphi(z) = z^2$ and `coord : X` representing $z \mapsto z$ on
`Metric.ball (0 : ℂ) 1`, `C_φ (coord * coord)` evaluates to $z^4 / 2$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem comp_sq_coord_mul_coord_apply_of_mem {coord : X}
    (hcoord : ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (z ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    C_φ (coord * coord) z = z ^ 4 / 2 := by
  have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  rw [hC (coord * coord) z hz, coord_mul_coord_apply_of_mem hcoord hz2]; ring

/-- For the self-map $\varphi(z) = z^2$ and `coord : X` representing $z \mapsto z$ on
`Metric.ball (0 : ℂ) 1`, `C_φ coord * C_φ coord` evaluates to $z^4 / 6$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem comp_sq_coord_mul_comp_sq_coord_apply_of_mem {coord : X}
    (hcoord : ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (z ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (C_φ coord * C_φ coord) z = z ^ 4 / 6 := by
  have heq : EqOn (C_φ coord : ℂ → ℂ) (· ^ 2) (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hw2 : w ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) (by decide)
    rw [hC coord w hw, hcoord (w ^ 2) hw2]
  rw [IsDuhamelBanachAlgebra.mul_apply_of_mem (C_φ coord) (C_φ coord) hz,
    duhamelProduct_congr_ball heq heq hz, duhamelProduct_pow 2 2 z]
  dsimp [Nat.factorial]; ring

/-- Counterexample showing that fixing the origin is insufficient for Duhamel multiplicativity: on
any Duhamel Banach algebra `X` containing the coordinate function $z \mapsto z$, a composition
operator induced by $\varphi(z) = z^2$ satisfies $\varphi(0) = 0$ but is not Duhamel
multiplicative. -/
theorem not_isDuhamelMultiplicative_sq
    (hcoord : ∃ coord : X, ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (z ^ 2)) :
    ¬ IsDuhamelMultiplicative C_φ := by
  intro hmul
  rcases hcoord with ⟨coord, hcoord'⟩
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have heval : C_φ (coord * coord) (1 / 2 : ℂ) = (C_φ coord * C_φ coord) (1 / 2 : ℂ) :=
    DFunLike.congr_fun (hmul coord coord) (1 / 2 : ℂ)
  rw [comp_sq_coord_mul_coord_apply_of_mem hcoord' hC hhalf,
    comp_sq_coord_mul_comp_sq_coord_apply_of_mem hcoord' hC hhalf] at heval
  norm_num at heval

/-- On any Duhamel Banach algebra `X`, if `φ` agrees on `Metric.ball (0 : ℂ) 1` with the linear
dilation `z ↦ a * z` for some `a : ℂ` with `‖a‖ ≤ 1`, then any bounded composition operator
`C_φ : X →L[ℂ] X` induced by `φ` is Duhamel multiplicative. -/
theorem isDuhamelMultiplicative_of_linear {a : ℂ} (ha : ‖a‖ ≤ 1)
    {φ : ℂ → ℂ} (hφ : ∀ z ∈ ball (0 : ℂ) 1, φ z = a * z)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (φ z)) :
    IsDuhamelMultiplicative C_φ := by
  intro f g
  refine IsAnalyticDiskSpace.ext_ball fun z hz ↦ ?_
  have haz : a * z ∈ ball (0 : ℂ) 1 := (IsAnalyticSelfMap.linear ha).apply_mem hz
  have hf_eq : EqOn (C_φ f : ℂ → ℂ) (fun w ↦ f (a * w)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by rw [hC f w hw, hφ w hw]
  have hg_eq : EqOn (C_φ g : ℂ → ℂ) (fun w ↦ g (a * w)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by rw [hC g w hw, hφ w hw]
  rw [hC (f * g) z hz, hφ z hz, IsDuhamelBanachAlgebra.mul_apply_of_mem f g haz,
    IsDuhamelBanachAlgebra.mul_apply_of_mem (C_φ f) (C_φ g) hz,
    duhamelProduct_congr_ball hf_eq hg_eq hz,
    duhamelProduct_comp_mul_left (IsAnalyticDiskSpace.differentiableOn f) ha hz]

/-- Specialization of `isDuhamelMultiplicative_of_linear` to `φ = fun z ↦ a * z`. -/
theorem isDuhamelMultiplicative_linear {a : ℂ} (ha : ‖a‖ ≤ 1)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (a * z)) :
    IsDuhamelMultiplicative C_φ :=
  isDuhamelMultiplicative_of_linear ha (fun _ _ ↦ rfl) hC

private lemma six_le_central_binom {r : ℕ} (hr : 1 ≤ r) :
    6 ≤ (2 * (r + 1)).choose (r + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2 * (n + 1 + 1 + 1) = (2 * (n + 1 + 1) + 1) + 1 := by omega
    have h2 : n + 1 + 1 + 1 = (n + 1 + 1) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, Nat.choose_succ_succ (2 * (n + 1 + 1)) (n + 1)]
    dsimp only [Nat.succ_eq_add_one]; omega

private lemma iteratedDeriv_succ_eq_zero_of_prefix {d : ℕ → ℂ} (hd0 : d 0 = 0)
    (hid : ∀ m : ℕ,
      (1 / 2 : ℂ) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * d i * d (m - i) =
        ∑ i ∈ Finset.range (m + 1), d i * d (m - i))
    {r : ℕ} (hr : 1 ≤ r) (hvan : ∀ j : ℕ, 2 ≤ j → j ≤ r → d j = 0) :
    d (r + 1) = 0 := by
  have hpair : ∀ c : ℕ → ℂ,
      ∑ i ∈ Finset.range (r + 3), c i * d i * d (r + 2 - i) =
        c 1 * d 1 * d (r + 1) + c (r + 1) * d (r + 1) * d 1 := fun c ↦ by
    have hmem1 : 1 ∈ Finset.range (r + 3) := Finset.mem_range.mpr (by omega)
    have hmem2 : r + 1 ∈ (Finset.range (r + 3)).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ i ∈ ((Finset.range (r + 3)).erase 1).erase (r + 1),
        c i * d i * d (r + 2 - i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi1 : i ≠ r + 1 := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi3 : i < r + 3 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hd0]
      · rcases eq_or_ne i (r + 2) with rfl | hir2
        · simp [hd0]
        · simp [hvan i (by omega) (by omega)]
    rw [hrest, add_zero, show r + 2 - 1 = r + 1 by omega, show r + 2 - (r + 1) = 1 by omega]
  have heq1 := hid (r + 2)
  rw [show r + 2 + 1 = r + 3 by omega, hpair (fun i ↦ ((r + 2).choose i : ℂ)),
    show ∑ i ∈ Finset.range (r + 3), d i * d (r + 2 - i) =
      ∑ i ∈ Finset.range (r + 3), (1 : ℂ) * d i * d (r + 2 - i) by simp,
    hpair (fun _ ↦ 1), Nat.choose_one_right, Nat.choose_succ_self_right] at heq1
  push_cast at heq1
  have hprod0 : (r : ℂ) * (d 1 * d (r + 1)) = 0 := by linear_combination heq1
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp (mul_eq_zero.mp hprod0 |>.resolve_left hr_ne) with hd1 | hdr1
  · have hall_le : ∀ j : ℕ, j ≤ r → d j = 0 := fun j hj ↦ by
      rcases eq_or_ne j 0 with rfl | hj0
      · exact hd0
      · rcases eq_or_ne j 1 with rfl | hj1
        · exact hd1
        · exact hvan j (by omega) hj
    have hsingle : ∀ c : ℕ → ℂ,
        ∑ i ∈ Finset.range (2 * (r + 1) + 1), c i * d i * d (2 * (r + 1) - i) =
          c (r + 1) * d (r + 1) * d (r + 1) := fun c ↦ by
      rw [Finset.sum_eq_single (r + 1)]
      · rw [show 2 * (r + 1) - (r + 1) = r + 1 by omega]
      · intro i hi hne
        have hi_lt : i < 2 * (r + 1) + 1 := Finset.mem_range.mp hi
        by_cases hir : i ≤ r
        · simp [hall_le i hir]
        · simp [hall_le (2 * (r + 1) - i) (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have heq2 := hid (2 * (r + 1))
    rw [hsingle (fun i ↦ ((2 * (r + 1)).choose i : ℂ)),
      show ∑ i ∈ Finset.range (2 * (r + 1) + 1), d i * d (2 * (r + 1) - i) =
        ∑ i ∈ Finset.range (2 * (r + 1) + 1), (1 : ℂ) * d i * d (2 * (r + 1) - i) by simp,
      hsingle (fun _ ↦ 1), one_mul] at heq2
    have hsq0 : (((2 * (r + 1)).choose (r + 1) : ℂ) - 2) * (d (r + 1) * d (r + 1)) = 0 := by
      linear_combination 2 * heq2
    have h6 := six_le_central_binom hr
    have hcoeff_ne : (((2 * (r + 1)).choose (r + 1) : ℂ) - 2) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (by omega : (2 * (r + 1)).choose (r + 1) ≠ 2)
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq0).resolve_left hcoeff_ne)
  · exact hdr1

private lemma eq_linear_of_duhamel_sq_eq {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hφ0 : φ 0 = 0)
    (hfeq : ∀ z ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * (φ z * φ z) = duhamelProduct φ φ z) :
    ‖deriv φ 0‖ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = deriv φ 0 * z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hev : (fun z ↦ (1 / 2 : ℂ) * (φ z * φ z)) =ᶠ[𝓝 0] duhamelProduct φ φ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds h0, hfeq⟩
  have hid : ∀ m : ℕ,
      (1 / 2 : ℂ) * ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i φ 0 * iteratedDeriv (m - i) φ 0 =
        ∑ i ∈ Finset.range (m + 1), iteratedDeriv i φ 0 * iteratedDeriv (m - i) φ 0 := fun m ↦ by
    have hc : ContDiffAt ℂ m φ 0 :=
      (hφ.differentiableOn.contDiffOn (n := (⊤ : ℕ∞)) isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds h0) |>.of_le (by exact_mod_cast le_top)
    have hit := hev.iteratedDeriv_eq m
    rw [iteratedDeriv_const_mul_field (1 / 2 : ℂ) (fun z ↦ φ z * φ z),
      show (fun z ↦ φ z * φ z) = φ * φ from rfl, iteratedDeriv_mul hc hc,
      iteratedDeriv_duhamelProduct_zero m hφ.differentiableOn hφ.differentiableOn] at hit
    exact hit
  have hvan_all : ∀ k : ℕ, ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → iteratedDeriv j φ 0 = 0 := by
    intro k; induction k with
    | zero => intro j hj2 hj1; omega
    | succ k ih =>
      intro j hj2 hjk
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · exact ih j hj2 (by omega)
      · exact iteratedDeriv_succ_eq_zero_of_prefix (by simpa using hφ0) hid (by omega) ih
  have hlin : ∀ z ∈ ball (0 : ℂ) 1, φ z = deriv φ 0 * z := fun z hz ↦ by
    rw [← Complex.taylorSeries_eq_on_ball' hz hφ.differentiableOn, tsum_eq_single 1]
    · simp [sub_zero]
    · intro n hn1
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hφ0]
      · simp [hvan_all (n - 1) n (by omega) (by omega)]
  refine ⟨le_of_not_gt fun hgt ↦ ?_, hlin⟩
  set r : ℝ := 2 / (1 + ‖deriv φ 0‖)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
  have himg : φ (r : ℂ) ∈ ball (0 : ℂ) 1 := hφ.apply_mem hr_mem
  rw [hlin (r : ℂ) hr_mem, mem_ball_zero_iff, norm_mul,
    Complex.norm_of_nonneg hr_pos.le] at himg
  have hge : 1 < ‖deriv φ 0‖ * r := by
    dsimp [r]; rw [mul_div_assoc', one_lt_div (by linarith)]; linarith
  linarith

/-- Complete characterization of Duhamel multiplicative composition operators on any Duhamel Banach
algebra `X` containing the coordinate function $z \mapsto z$: for an analytic self-map `φ` of
`Metric.ball (0 : ℂ) 1` inducing a bounded composition operator `C_φ : X →L[ℂ] X`, `C_φ` is Duhamel
multiplicative if and only if `φ` agrees on `Metric.ball (0 : ℂ) 1` with `z ↦ a * z` for some
scalar `a : ℂ` satisfying `‖a‖ ≤ 1`. -/
theorem isDuhamelMultiplicative_iff_exists_linear
    (hcoord : ∃ coord : X, ∀ z ∈ ball (0 : ℂ) 1, coord z = z)
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    {C_φ : X →L[ℂ] X} (hC : ∀ f : X, ∀ z ∈ ball (0 : ℂ) 1, C_φ f z = f (φ z)) :
    IsDuhamelMultiplicative C_φ ↔ ∃ a : ℂ, ‖a‖ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = a * z := by
  refine ⟨fun hmul ↦ ?_, fun ⟨a, ha, hφa⟩ ↦ isDuhamelMultiplicative_of_linear ha hφa hC⟩
  have hφ0 : φ 0 = 0 := apply_zero_eq_zero_of_isDuhamelMultiplicative hφ hC hcoord hmul
  rcases hcoord with ⟨coord, hcoord'⟩
  have hC_coord : EqOn (C_φ coord : ℂ → ℂ) φ (ball (0 : ℂ) 1) :=
    fun w hw ↦ by rw [hC coord w hw, hcoord' (φ w) (hφ.apply_mem hw)]
  have hfeq : ∀ z ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * (φ z * φ z) = duhamelProduct φ φ z :=
    fun z hz ↦ by
      have heval : C_φ (coord * coord) z = (C_φ coord * C_φ coord) z :=
        DFunLike.congr_fun (hmul coord coord) z
      rw [hC (coord * coord) z hz, coord_mul_coord_apply_of_mem hcoord' (hφ.apply_mem hz),
        IsDuhamelBanachAlgebra.mul_apply_of_mem (C_φ coord) (C_φ coord) hz,
        duhamelProduct_congr_ball hC_coord hC_coord hz] at heval
      linear_combination heval
  exact ⟨deriv φ 0, eq_linear_of_duhamel_sq_eq hφ hφ0 hfeq⟩

end GeneralDuhamelAlgebra

/-! ### Section 5: Concrete Instantiations on $\mathcal{B}$ and $\mathcal{B}_0$ -/

section BlochAndLittleBlochInstantiations

/-- The squaring map $z \mapsto z^2$ is an analytic self-map of `Metric.ball (0 : ℂ) 1`. -/
theorem DuhamelBlochAlgebra.isAnalyticSelfMap_sq : IsAnalyticSelfMap (fun z : ℂ ↦ z ^ 2) := by
  refine ⟨(differentiable_pow 2).differentiableOn, fun z hz ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

/-- Self-mapping property of `LittleBlochSpace.monomial 2` ($z \mapsto z^2$) on
`Metric.ball (0 : ℂ) 1`. -/
theorem DuhamelLittleBlochAlgebra.mapsTo_monomial_two :
    MapsTo (LittleBlochSpace.monomial 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [LittleBlochSpace.monomial_apply_of_mem 2 hz]
  exact DuhamelBlochAlgebra.isAnalyticSelfMap_sq.apply_mem hz

/-- If `DuhamelBlochAlgebra.compOp hφ` is Duhamel multiplicative on the Bloch Duhamel algebra
$\mathcal{B}$, then `φ 0 = 0`. -/
theorem apply_zero_eq_zero_of_isDuhamelMultiplicative_blochCompOp
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hmul : IsDuhamelMultiplicative (DuhamelBlochAlgebra.compOp hφ)) :
    φ 0 = 0 :=
  apply_zero_eq_zero_of_isDuhamelMultiplicative hφ
    (fun f _ hz ↦ DuhamelBlochAlgebra.compOp_apply_of_mem hφ f hz)
    ⟨DuhamelBlochAlgebra.coord, fun _ hz ↦ DuhamelBlochAlgebra.coord_apply_of_mem hz⟩
    hmul

/-- If `DuhamelLittleBlochAlgebra.compOp φ hmaps` is Duhamel multiplicative on the little Bloch
Duhamel algebra $\mathcal{B}_0$, then `φ 0 = 0`. -/
theorem apply_zero_eq_zero_of_isDuhamelMultiplicative_littleBlochCompOp
    (φ : LittleBlochSpace) (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmul : IsDuhamelMultiplicative (DuhamelLittleBlochAlgebra.compOp φ hmaps)) :
    φ 0 = 0 :=
  apply_zero_eq_zero_of_isDuhamelMultiplicative ⟨φ.differentiableOn, hmaps⟩
    (fun f _ hz ↦ DuhamelLittleBlochAlgebra.compOp_apply_of_mem φ hmaps f hz)
    ⟨DuhamelLittleBlochAlgebra.coord,
      fun _ hz ↦ DuhamelLittleBlochAlgebra.coord_apply_of_mem hz⟩
    hmul

/-- Concrete non-multiplicativity of the composition operator $C_{z^2}$ on the Bloch Duhamel
algebra `DuhamelBlochAlgebra`. -/
theorem not_isDuhamelMultiplicative_blochCompOp_sq :
    ¬ IsDuhamelMultiplicative
      (DuhamelBlochAlgebra.compOp DuhamelBlochAlgebra.isAnalyticSelfMap_sq) :=
  not_isDuhamelMultiplicative_sq
    ⟨DuhamelBlochAlgebra.coord, fun _ hz ↦ DuhamelBlochAlgebra.coord_apply_of_mem hz⟩
    (fun f _ hz ↦ DuhamelBlochAlgebra.compOp_apply_of_mem
      DuhamelBlochAlgebra.isAnalyticSelfMap_sq f hz)

/-- Concrete non-multiplicativity of the composition operator $C_{z^2}$ on the little Bloch
Duhamel algebra `DuhamelLittleBlochAlgebra`. -/
theorem not_isDuhamelMultiplicative_littleBlochCompOp_sq :
    ¬ IsDuhamelMultiplicative
      (DuhamelLittleBlochAlgebra.compOp (LittleBlochSpace.monomial 2)
        DuhamelLittleBlochAlgebra.mapsTo_monomial_two) :=
  not_isDuhamelMultiplicative_sq
    ⟨DuhamelLittleBlochAlgebra.coord,
      fun _ hz ↦ DuhamelLittleBlochAlgebra.coord_apply_of_mem hz⟩
    (fun f z hz ↦ by
      rw [DuhamelLittleBlochAlgebra.compOp_apply_of_mem _ _ f hz,
        LittleBlochSpace.monomial_apply_of_mem 2 hz])

/-- Complete unconditional characterization of Duhamel multiplicative composition operators on the
Bloch Duhamel algebra `DuhamelBlochAlgebra`: for any analytic self-map `φ` of
`Metric.ball (0 : ℂ) 1`, `DuhamelBlochAlgebra.compOp hφ` is Duhamel multiplicative if and only if
`φ` agrees on `Metric.ball (0 : ℂ) 1` with `z ↦ a * z` for some `a : ℂ` with `‖a‖ ≤ 1`. -/
theorem isDuhamelMultiplicative_blochCompOp_iff {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    IsDuhamelMultiplicative (DuhamelBlochAlgebra.compOp hφ) ↔
      ∃ a : ℂ, ‖a‖ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = a * z :=
  isDuhamelMultiplicative_iff_exists_linear
    ⟨DuhamelBlochAlgebra.coord, fun _ hz ↦ DuhamelBlochAlgebra.coord_apply_of_mem hz⟩
    hφ
    (fun f _ hz ↦ DuhamelBlochAlgebra.compOp_apply_of_mem hφ f hz)

/-- Complete unconditional characterization of Duhamel multiplicative composition operators on the
little Bloch Duhamel algebra `DuhamelLittleBlochAlgebra`: for any self-map `φ : LittleBlochSpace`
of `Metric.ball (0 : ℂ) 1`, `DuhamelLittleBlochAlgebra.compOp φ hmaps` is Duhamel multiplicative
if and only if `φ` agrees on `Metric.ball (0 : ℂ) 1` with `z ↦ a * z` for some `a : ℂ` with
`‖a‖ ≤ 1`. -/
theorem isDuhamelMultiplicative_littleBlochCompOp_iff (φ : LittleBlochSpace)
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsDuhamelMultiplicative (DuhamelLittleBlochAlgebra.compOp φ hmaps) ↔
      ∃ a : ℂ, ‖a‖ ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, φ z = a * z :=
  isDuhamelMultiplicative_iff_exists_linear
    ⟨DuhamelLittleBlochAlgebra.coord,
      fun _ hz ↦ DuhamelLittleBlochAlgebra.coord_apply_of_mem hz⟩
    ⟨φ.differentiableOn, hmaps⟩
    (fun f _ hz ↦ DuhamelLittleBlochAlgebra.compOp_apply_of_mem φ hmaps f hz)

end BlochAndLittleBlochInstantiations

end CompositionCharacterization

end Papers.arxiv_2512_05798
