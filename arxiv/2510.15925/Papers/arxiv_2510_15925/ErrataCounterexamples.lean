module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.LinearAlgebra
public import Papers.arxiv_2510_15925.BanachCalculus
public import Papers.arxiv_2510_15925.TangentFrames
public import Papers.arxiv_2510_15925.LieGroupShifts
public import Papers.arxiv_2510_15925.InvariantVectorFields
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counterexamples for Compiled Source Discrepancies (Chapters 3–6)

Genuine intended-domain counterexamples (under standard Lean axioms) for the 7 Case-1 compiled
source discrepancies in Aleks Kleyn, *Continuous Group of Transformations* (`arXiv:2510.15925v1`),
complementing the sharp repaired theorems proved in `LinearAlgebra`, `BanachCalculus`,
`TangentFrames`, and `InvariantVectorFields`:

1. **Erratum 1 (`Tensor Product of Modules`)**: `ℝ ⊗[ℝ] ℝ` is neither linearly isomorphic to
   `ℝ × ℝ` (`tensorProduct_not_linearEquiv_prod_real`) nor a categorical product of `ℝ` and `ℝ`
   in the category of `ℝ`-modules (`tensorProduct_not_categorical_product_real`). Repaired by
   `prod_universal` and `tensorProduct_universal` in `LinearAlgebra`.
2. **Erratum 2 (`division algebra has unit`)**: `ConjComplex` (`ℂ` with product `x ★ y = x̄ * ȳ`)
   is a 2-dimensional commutative nonassociative real division algebra
   (`conjComplex_isDivisionAlgebra`) having neither a left nor a right multiplicative identity
   (`conjComplex_no_left_unit`, `conjComplex_no_right_unit`). Repaired under associativity by
   `existsUnique_one_of_isDivisionAlgebra` in `LinearAlgebra`.
3. **Erratum 3 (`division D algebra, ring D is the field`)**: `ℚ` is a division `ℤ`-algebra
   (`rat_isDivisionAlgebra_over_int`), yet `ℤ` is not a field (`int_not_isField`,
   `divisionAlgebra_baseRing_need_not_be_field`). Repaired under `[Field D]` by
   `scalarCenterHom_injective` in `LinearAlgebra`.
4. **Erratum 4 (`there exists equivalent norm |*|=1`)**: for the zero bilinear multiplication on
   `ℝ`, `‖0‖ ≠ 1` (`zeroMul_opNorm_ne_one`), `rescaledNorm 0` vanishes identically and fails to be
   a norm (`rescaledNorm_zeroMul_eq_zero`, `rescaledNorm_zeroMul_not_norm`), and no equivalent norm
   can give the zero product operator norm `1` (`no_equivalent_norm_unit_zeroMul`). Repaired under
   `0 < ‖mul‖` by `rescaledNorm_mul_opNorm_eq_one` and `exists_equivalent_unit_mul_norm` in
   `BanachCalculus`.
5. **Erratum 5 (`derivative, representation in algebra`)**: `parabolaIndicator` on `Fin 2 → ℝ`
   has zero Gateaux directional derivative along every line at `0`
   (`parabolaIndicator_directional_tendsto_zero`) yet is discontinuous and not Fréchet
   differentiable at `0` (`parabolaIndicator_not_continuousAt_zero`,
   `parabolaIndicator_not_hasFDerivAt_zero`). Repaired by `hasFDerivAt_iff_uniform_directional` in
   `BanachCalculus`.
6. **Erratum 6 (`anholonomity object of manifold`)**: `anholonomityCounterexFrame` on
   `{p : Fin 2 → ℝ | 0 < 1 + p 1}` has identically vanishing primal frame anholonomity
   (`anholonomityCounterexFrame_anholonomity_eq_zero`), nonzero dual-coframe anholonomity at
   `![0, 1]` (`anholonomityCounterexFrame_coframeAnholonomity_ne_zero`), and is therefore not a
   coordinate frame on any open neighborhood of `![0, 1]`
   (`anholonomityCounterexFrame_not_isCoordinateFrame`). Repaired by
   `coframeAnholonomity_eq_zero_of_isCoordinateFrame` and
   `isCoordinateFrame_of_coframeAnholonomity_zero` in `TangentFrames`.
7. **Erratum 7 (`Lie Diff Eq 01 9`)**: `sinhCoordLieGroup : CoordLieGroup ℝ 1` is a commutative
   coordinate Lie group whose unsymmetrized structure terms `structureTermR` and `structureTermL`
   depend nontrivially on the basepoint `c` (`sinhCoordLieGroup_structureTermR_zero`,
   `sinhCoordLieGroup_structureTermR_one`, `sinhCoordLieGroup_structureTermR_ne`,
   `sinhCoordLieGroup_structureTermL_ne`). Repaired by the antisymmetrized `structureBracketR` and
   `structureBracketL` (`structureBracketR_const`, `structureBracketL_const`) in
   `InvariantVectorFields`.
-/

public section

namespace Papers.arxiv_2510_15925

open Filter Function Metric Set ContinuousLinearMap
open scoped TensorProduct Topology

/-! ### Erratum 1: Tensor Product Is Not the Categorical Product of Modules -/

section Erratum1

/-- `ℝ ⊗[ℝ] ℝ` is not `ℝ`-linearly isomorphic to `ℝ × ℝ`, since their real dimensions are `1`
and `2` respectively (counterexample to `Tensor Product of Modules`; repaired by `prod_universal`
and `tensorProduct_universal`). -/
theorem tensorProduct_not_linearEquiv_prod_real :
    ¬ Nonempty ((ℝ ⊗[ℝ] ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) := by
  rintro ⟨e⟩
  have h1 : Module.finrank ℝ (ℝ ⊗[ℝ] ℝ) = 1 := by
    rw [(TensorProduct.lid ℝ ℝ).finrank_eq, Module.finrank_self]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have heq : Module.finrank ℝ (ℝ ⊗[ℝ] ℝ) = Module.finrank ℝ (ℝ × ℝ) := e.finrank_eq
  omega

/-- `ℝ ⊗[ℝ] ℝ` does not satisfy the categorical product universal property for `ℝ` and `ℝ` in the
category of `ℝ`-modules and `ℝ`-linear maps: any pair of projections would induce an injective
linear map `ℝ × ℝ →ₗ[ℝ] (ℝ ⊗[ℝ] ℝ)`, contradicting `finrank ℝ (ℝ × ℝ) = 2 > 1`. -/
theorem tensorProduct_not_categorical_product_real :
    ¬ ∃ p₁ p₂ : (ℝ ⊗[ℝ] ℝ) →ₗ[ℝ] ℝ,
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (f₁ f₂ : W →ₗ[ℝ] ℝ),
        ∃! u : W →ₗ[ℝ] (ℝ ⊗[ℝ] ℝ), p₁.comp u = f₁ ∧ p₂.comp u = f₂ := by
  rintro ⟨p₁, p₂, hup⟩
  obtain ⟨u, ⟨hu₁, hu₂⟩, _⟩ :=
    hup (ℝ × ℝ) (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
  have hinj : Function.Injective u := by
    intro x y hxy
    ext
    · have h := congrArg p₁ hxy
      simpa [LinearMap.comp_apply] using
        (LinearMap.congr_fun hu₁ x).symm.trans (h.trans (LinearMap.congr_fun hu₁ y))
    · have h := congrArg p₂ hxy
      simpa [LinearMap.comp_apply] using
        (LinearMap.congr_fun hu₂ x).symm.trans (h.trans (LinearMap.congr_fun hu₂ y))
  have : Module.Finite ℝ (ℝ ⊗[ℝ] ℝ) := Module.Finite.equiv (TensorProduct.lid ℝ ℝ).symm
  have hle : Module.finrank ℝ (ℝ × ℝ) ≤ Module.finrank ℝ (ℝ ⊗[ℝ] ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h1 : Module.finrank ℝ (ℝ ⊗[ℝ] ℝ) = 1 := by
    rw [(TensorProduct.lid ℝ ℝ).finrank_eq, Module.finrank_self]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  omega

end Erratum1

/-! ### Erratum 2: Nonassociative Division Algebras Need Not Have a Unit -/

section Erratum2

/-- Two-dimensional real vector space `ℂ` equipped with the conjugated product
`x ★ y = star x * star y`, forming a commutative nonassociative real division algebra without a
multiplicative identity (counterexample to `division algebra has unit`; repaired under
associativity by `existsUnique_one_of_isDivisionAlgebra`). -/
@[ext]
structure ConjComplex where
  /-- Underlying complex number. -/
  val : ℂ

namespace ConjComplex

/-- Zero element of `ConjComplex`. -/
scoped instance instZero : Zero ConjComplex := ⟨⟨0⟩⟩
/-- Addition on `ConjComplex`. -/
scoped instance instAdd : Add ConjComplex := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `ConjComplex`. -/
scoped instance instNeg : Neg ConjComplex := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `ConjComplex`. -/
scoped instance instSub : Sub ConjComplex := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Conjugated multiplication `x ★ y = star x * star y` on `ConjComplex`. -/
scoped instance instMul : Mul ConjComplex := ⟨fun x y ↦ ⟨star x.val * star y.val⟩⟩
/-- Real scalar multiplication on `ConjComplex`. -/
noncomputable scoped instance instSMulReal : SMul ℝ ConjComplex := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem zero_val : (0 : ConjComplex).val = 0 := by rfl
@[simp] theorem add_val (x y : ConjComplex) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : ConjComplex) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : ConjComplex) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem mul_val (x y : ConjComplex) : (x * y).val = star x.val * star y.val := by rfl
@[simp] theorem smul_real_val (r : ℝ) (x : ConjComplex) : (r • x).val = r • x.val := by rfl

/-- Additive abelian group structure on `ConjComplex`. -/
scoped instance instAddCommGroup : AddCommGroup ConjComplex where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Non-unital non-associative ring structure on `ConjComplex`. -/
scoped instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing ConjComplex where
  left_distrib a b c := by ext; simp only [mul_val, add_val, star_add, mul_add]
  right_distrib a b c := by ext; simp only [mul_val, add_val, star_add, add_mul]
  zero_mul a := by ext; simp only [mul_val, zero_val, star_zero, zero_mul]
  mul_zero a := by ext; simp only [mul_val, zero_val, star_zero, mul_zero]

/-- Real vector space structure on `ConjComplex`. -/
noncomputable scoped instance instModuleReal : Module ℝ ConjComplex where
  one_smul a := by ext; exact one_smul ℝ a.val
  mul_smul r s a := by ext; exact mul_smul r s a.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r a b := by ext; exact smul_add r a.val b.val
  add_smul r s a := by ext; exact add_smul r s a.val
  zero_smul a := by ext; exact zero_smul ℝ a.val

scoped instance instIsScalarTowerReal : IsScalarTower ℝ ConjComplex ConjComplex where
  smul_assoc r a b := by
    ext
    simp only [smul_eq_mul, smul_real_val, mul_val, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring

scoped instance instSMulCommClassReal : SMulCommClass ℝ ConjComplex ConjComplex where
  smul_comm r a b := by
    ext
    simp only [smul_eq_mul, smul_real_val, mul_val, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring

scoped instance instNontrivial : Nontrivial ConjComplex :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ConjComplex.val h)⟩⟩

/-- Multiplication in `ConjComplex` is commutative. -/
theorem mul_comm (a b : ConjComplex) : a * b = b * a := by
  ext; exact _root_.mul_comm (star a.val) (star b.val)

/-- Multiplication in `ConjComplex` is not associative. -/
theorem not_associative : ∃ a b c : ConjComplex, (a * b) * c ≠ a * (b * c) := by
  refine ⟨⟨Complex.I⟩, ⟨1⟩, ⟨1⟩, fun h ↦ ?_⟩
  have hv := congrArg ConjComplex.val h
  simp only [mul_val, star_one, mul_one, Complex.star_def, Complex.conj_I, map_neg, neg_neg] at hv
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination hv
  rcases mul_eq_zero.mp h2 with h20 | hI0
  · norm_num at h20
  · exact Complex.I_ne_zero hI0

/-- Real linear equivalence identifying `ConjComplex` with `ℂ` as an `ℝ`-vector space. -/
noncomputable def toComplexLinearEquiv : ConjComplex ≃ₗ[ℝ] ℂ where
  toFun := ConjComplex.val
  invFun := ConjComplex.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ConjComplex` has real dimension `2`. -/
theorem finrank_real : Module.finrank ℝ ConjComplex = 2 := by
  rw [toComplexLinearEquiv.finrank_eq, Complex.finrank_real_complex]

end ConjComplex

open scoped ConjComplex

/-- `ConjComplex` is a real division algebra in the sense of `IsDivisionAlgebra`. -/
theorem conjComplex_isDivisionAlgebra : IsDivisionAlgebra ConjComplex := by
  rw [isDivisionAlgebra_iff]
  refine ⟨inferInstance, fun a ha ↦ ?_⟩
  have hav : a.val ≠ 0 := fun h ↦ ha (ConjComplex.ext h)
  have hstar_ne : star a.val ≠ 0 := star_ne_zero.mpr hav
  have hleft : ∀ b : ConjComplex, ∃! x : ConjComplex, a * x = b := fun b ↦ by
    refine ⟨⟨a.val⁻¹ * star b.val⟩, ?_, fun x hx ↦ ?_⟩
    · ext
      simp only [ConjComplex.mul_val, star_mul', star_inv₀, star_star]
      rw [← mul_assoc, mul_inv_cancel₀ hstar_ne, one_mul]
    · have hxv : star a.val * star x.val = b.val := congrArg ConjComplex.val hx
      have hsx : star x.val = (star a.val)⁻¹ * b.val := by
        calc
          star x.val = (star a.val)⁻¹ * (star a.val * star x.val) := by
            rw [← mul_assoc, inv_mul_cancel₀ hstar_ne, one_mul]
          _ = (star a.val)⁻¹ * b.val := by rw [hxv]
      ext
      calc
        x.val = star (star x.val) := (star_star x.val).symm
        _ = star ((star a.val)⁻¹ * b.val) := by rw [hsx]
        _ = a.val⁻¹ * star b.val := by
          rw [star_mul', star_inv₀, star_star, mul_comm]
  refine ⟨hleft, fun b ↦ ?_⟩
  obtain ⟨y, hy, huniq⟩ := hleft b
  exact ⟨y, (ConjComplex.mul_comm y a).trans hy,
    fun z hz ↦ huniq z ((ConjComplex.mul_comm a z).trans hz)⟩

/-- `ConjComplex` has no left multiplicative identity. -/
theorem conjComplex_no_left_unit : ¬ ∃ e : ConjComplex, ∀ a : ConjComplex, e * a = a := by
  rintro ⟨e, he⟩
  have h1 : star e.val = 1 := by
    have := congrArg ConjComplex.val (he ⟨1⟩)
    simpa only [ConjComplex.mul_val, star_one, mul_one] using this
  have hI : star e.val * star Complex.I = Complex.I := congrArg ConjComplex.val (he ⟨Complex.I⟩)
  rw [h1, one_mul, Complex.star_def, Complex.conj_I] at hI
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
  rcases mul_eq_zero.mp h2 with h20 | hI0
  · norm_num at h20
  · exact Complex.I_ne_zero hI0

/-- `ConjComplex` has no right multiplicative identity. -/
theorem conjComplex_no_right_unit : ¬ ∃ e : ConjComplex, ∀ a : ConjComplex, a * e = a := by
  rintro ⟨e, he⟩
  exact conjComplex_no_left_unit ⟨e, fun a ↦ (ConjComplex.mul_comm e a).trans (he a)⟩

end Erratum2

/-! ### Erratum 3: Base Ring of a Division Algebra Need Not Be a Field -/

section Erratum3

/-- `ℚ` is a division algebra (`IsDivisionAlgebra ℚ`) while carrying a canonical `ℤ`-algebra
structure (`Algebra ℤ ℚ`). -/
theorem rat_isDivisionAlgebra_over_int : IsDivisionAlgebra ℚ := by
  rw [isDivisionAlgebra_iff]
  refine ⟨inferInstance, fun a ha ↦ ⟨fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · refine ⟨a⁻¹ * b, mul_inv_cancel_left₀ ha b, fun x hx ↦ ?_⟩
    rw [← hx, inv_mul_cancel_left₀ ha x]
  · refine ⟨b * a⁻¹, inv_mul_cancel_right₀ ha b, fun y hy ↦ ?_⟩
    rw [← hy, mul_inv_cancel_right₀ ha y]

/-- `ℤ` is not a field (`2 : ℤ` is nonzero and non-invertible). -/
theorem int_not_isField : ¬ IsField ℤ := by
  intro hF
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel (show (2 : ℤ) ≠ 0 by decide)
  have h2 : (2 : ℤ) ∣ 1 := ⟨u, hu.symm⟩
  omega

/-- Combined counterexample to `division D algebra, ring D is the field`: `ℚ` is a division
`ℤ`-algebra (`IsDivisionAlgebra ℚ`, with `Algebra ℤ ℚ`), yet the base ring `ℤ` is not a field.
Repaired under `[CommRing D]` and `IsEffectiveModule D A` by `scalarCenterHom_injective` and
`noZeroDivisors_of_isDivisionAlgebra`. -/
theorem divisionAlgebra_baseRing_need_not_be_field :
    Nonempty (Algebra ℤ ℚ) ∧ IsDivisionAlgebra ℚ ∧ ¬ IsField ℤ :=
  ⟨⟨inferInstance⟩, rat_isDivisionAlgebra_over_int, int_not_isField⟩

/-- Joint standing-hypothesis witness and refutation of `division D algebra, ring D is the field`:
`ℚ` is an associative division `ℤ`-algebra (`Algebra ℤ ℚ`, `IsDivisionAlgebra ℚ`,
`IsEffectiveModule ℤ ℚ`) whose base ring `ℤ` embeds injectively into `AlgCenter ℤ ℚ` via
`scalarCenterHom ℤ ℚ`, yet `¬ IsField ℤ`. -/
theorem rat_over_int_divisionAlgebra_center_witness :
    Nonempty (Algebra ℤ ℚ) ∧ IsDivisionAlgebra ℚ ∧ IsEffectiveModule ℤ ℚ ∧
      Function.Injective (scalarCenterHom ℤ ℚ) ∧ ¬ IsField ℤ := by
  have heff : IsEffectiveModule ℤ ℚ := fun d hd ↦ by simpa using hd 1
  exact ⟨⟨inferInstance⟩, rat_isDivisionAlgebra_over_int, heff,
    scalarCenterHom_injective ℤ ℚ heff, int_not_isField⟩

end Erratum3

/-! ### Erratum 4: Zero Multiplication Prevents Rescaling to Operator Norm `1` -/

section Erratum4

/-- The zero bilinear multiplication `0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ` has operator norm `0 ≠ 1`. -/
theorem zeroMul_opNorm_ne_one : ‖(0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≠ 1 := by
  rw [norm_zero]
  exact zero_ne_one

/-- For the zero bilinear multiplication on `ℝ`, `rescaledNorm 0` vanishes identically. -/
theorem rescaledNorm_zeroMul_eq_zero (x : ℝ) :
    rescaledNorm (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x = 0 :=
  rescaledNorm_zero_eq_zero x

/-- `rescaledNorm 0` fails definiteness at `1 : ℝ` and is therefore not a norm. -/
theorem rescaledNorm_zeroMul_not_norm :
    rescaledNorm (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 = 0 ∧ (1 : ℝ) ≠ 0 :=
  ⟨rescaledNorm_zeroMul_eq_zero 1, one_ne_zero⟩

/-- No function `N : ℝ → ℝ` equivalent to `‖·‖` in Kleyn's sense (`EquivalentNorms`) can give the
zero bilinear multiplication operator norm `1`: `N 0 = 0`, so every product has `N`-value `0` and
the unit-ball supremum equals `0 ≠ 1` (counterexample to `there exists equivalent norm |*|=1`;
repaired under `0 < ‖mul‖` by `rescaledNorm_mul_opNorm_eq_one` and
`exists_equivalent_unit_mul_norm`). -/
theorem no_equivalent_norm_unit_zeroMul (N : ℝ → ℝ)
    (heq : EquivalentNorms (fun x : ℝ ↦ ‖x‖) N) :
    N 0 = 0 ∧
      (∀ x y : ℝ, N ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) = 0) ∧
      sSup {r : ℝ | ∃ x y : ℝ, N x ≤ 1 ∧ N y ≤ 1 ∧
        N ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) = r} ≠ 1 ∧
      ¬ ∃ x y : ℝ, N ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) = N x * N y ∧ N x ≠ 0 ∧ N y ≠ 0 := by
  have hN0 : N 0 = 0 := by
    have h0 : Tendsto (fun _ : ℕ ↦ ‖(0 : ℝ) - 0‖) atTop (𝓝 0) := by simp
    have h1 : Tendsto (fun _ : ℕ ↦ N ((0 : ℝ) - 0)) atTop (𝓝 0) := (heq (fun _ ↦ 0) 0).mp h0
    simp only [sub_self] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hmul0 : ∀ x y : ℝ, N ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) = 0 := fun _ _ ↦ by
    simpa using hN0
  have hS : {r : ℝ | ∃ x y : ℝ, N x ≤ 1 ∧ N y ≤ 1 ∧
      N ((0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) = r} = {0} := by
    ext r
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, y, _, _, rfl⟩
      exact hmul0 x y
    · rintro rfl
      exact ⟨0, 0, by rw [hN0]; norm_num, by rw [hN0]; norm_num, hmul0 0 0⟩
  refine ⟨hN0, hmul0, ?_, ?_⟩
  · rw [hS, csSup_singleton]
    exact zero_ne_one
  · rintro ⟨x, y, hxy, hx, hy⟩
    rw [hmul0] at hxy
    exact mul_ne_zero hx hy hxy.symm

end Erratum4

/-! ### Erratum 5: Pointwise Gateaux Differentiability Does Not Imply Fréchet Differentiability -/

section Erratum5

/-- Indicator function of the punctured parabola `{(x, x²) | x ≠ 0}` in `Fin 2 → ℝ`, serving as a
counterexample to the converse of `tendsto_directional_of_hasFDerivAt` (repaired by
`hasFDerivAt_iff_uniform_directional`). -/
noncomputable def parabolaIndicator (p : Fin 2 → ℝ) : ℝ :=
  if p 1 = (p 0) ^ 2 ∧ p 0 ≠ 0 then 1 else 0

theorem parabolaIndicator_def :
    parabolaIndicator = fun p : Fin 2 → ℝ ↦ if p 1 = (p 0) ^ 2 ∧ p 0 ≠ 0 then 1 else 0 := by rfl

@[simp]
theorem parabolaIndicator_apply (p : Fin 2 → ℝ) :
    parabolaIndicator p = if p 1 = (p 0) ^ 2 ∧ p 0 ≠ 0 then 1 else 0 := by rfl

theorem parabolaIndicator_zero : parabolaIndicator 0 = 0 := by
  simp [parabolaIndicator_apply]

/-- Along every direction `v : Fin 2 → ℝ`, the Gateaux difference quotient of `parabolaIndicator`
at `0` converges to `0 = (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) v`. -/
theorem parabolaIndicator_directional_tendsto_zero (v : Fin 2 → ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (parabolaIndicator (0 + t • v) - parabolaIndicator 0))
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) v)) := by
  simp only [zero_apply, zero_add, parabolaIndicator_zero, sub_zero]
  refine tendsto_const_nhds.congr' ?_
  by_cases hv0 : v 0 = 0
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp [parabolaIndicator_apply, hv0]
  · by_cases hv1 : v 1 = 0
    · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have ht0 : t ≠ 0 := by simpa using ht
      have hne : t * v 1 ≠ (t * v 0) ^ 2 := by
        rw [hv1, mul_zero]
        exact (pow_ne_zero 2 (mul_ne_zero ht0 hv0)).symm
      have hif : parabolaIndicator (t • v) = 0 := by
        rw [parabolaIndicator_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
      rw [hif, smul_zero]
    · have hδ : 0 < |v 1| / (v 0) ^ 2 := div_pos (abs_pos.mpr hv1) (sq_pos_of_ne_zero hv0)
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨|v 1| / (v 0) ^ 2, hδ, fun {t} ht_dist ht_mem ↦ ?_⟩
      have ht0 : t ≠ 0 := by simpa using ht_mem
      have ht_abs : |t| < |v 1| / (v 0) ^ 2 := by
        simpa [Real.dist_eq] using ht_dist
      have hne : t * v 1 ≠ (t * v 0) ^ 2 := by
        intro heq
        have heq' : v 1 = t * (v 0) ^ 2 := by
          have : t * v 1 = t * (t * (v 0) ^ 2) := by linarith [heq]
          exact mul_left_cancel₀ ht0 this
        have habs : |v 1| = |t| * (v 0) ^ 2 := by
          rw [heq', abs_mul, abs_sq]
        have hlt : |t| * (v 0) ^ 2 < |v 1| := (lt_div_iff₀ (sq_pos_of_ne_zero hv0)).mp ht_abs
        linarith
      have hif : parabolaIndicator (t • v) = 0 := by
        rw [parabolaIndicator_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
      rw [hif, smul_zero]

/-- `parabolaIndicator` is not continuous at `0`. -/
theorem parabolaIndicator_not_continuousAt_zero : ¬ ContinuousAt parabolaIndicator 0 := by
  intro hcont
  let seq : ℕ → (Fin 2 → ℝ) := fun n ↦ ![1 / ((n : ℝ) + 1), (1 / ((n : ℝ) + 1)) ^ 2]
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [seq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using h0.pow 2
  have hval : ∀ n : ℕ, parabolaIndicator (seq n) = 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    have hne : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := one_div_ne_zero hpos.ne'
    rw [parabolaIndicator_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hne⟩ h
  have hlim : Tendsto (fun n : ℕ ↦ parabolaIndicator (seq n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, parabolaIndicator_zero] using hcont.tendsto.comp hseq_tendsto
  have hlim1 : Tendsto (fun n : ℕ ↦ parabolaIndicator (seq n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hval] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop))
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

/-- `parabolaIndicator` has no Fréchet derivative at `0`, despite having zero Gateaux directional
derivative in every direction. -/
theorem parabolaIndicator_not_hasFDerivAt_zero :
    ¬ ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt parabolaIndicator L 0 := by
  rintro ⟨L, hL⟩
  exact parabolaIndicator_not_continuousAt_zero hL.continuousAt

end Erratum5

/-! ### Erratum 6: Vanishing Primal Frame Anholonomity Does Not Imply a Coordinate Frame -/

section Erratum6

/-- Open half-plane domain `{p : Fin 2 → ℝ | 0 < 1 + p 1}` for the Erratum 6 counterexample. -/
def anholonomityCounterexDomain : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | 0 < 1 + p 1}

theorem anholonomityCounterexDomain_def :
    anholonomityCounterexDomain = {p : Fin 2 → ℝ | 0 < 1 + p 1} := by rfl

@[simp]
theorem mem_anholonomityCounterexDomain_iff (p : Fin 2 → ℝ) :
    p ∈ anholonomityCounterexDomain ↔ 0 < 1 + p 1 := by rfl

private def anholonomityRawFrameLM (p : Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u := ![(1 + p 1) * u 0 + p 0 * u 1, u 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' r u := by ext i; fin_cases i <;> simp; ring

private noncomputable def anholonomityRawCoframeLM (p : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![(v 0 - p 0 * v 1) / (1 + p 1), v 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' r u := by ext i; fin_cases i <;> simp; ring

private noncomputable def anholonomityRawFrameCLM (p : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (anholonomityRawFrameLM p).toContinuousLinearMap

private noncomputable def anholonomityRawCoframeCLM (p : Fin 2 → ℝ) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (anholonomityRawCoframeLM p).toContinuousLinearMap

private noncomputable def anholonomityFrameCLE (p : Fin 2 → ℝ) :
    (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  if h : 1 + p 1 ≠ 0 then
    { toLinearEquiv :=
        { toLinearMap := anholonomityRawFrameLM p
          invFun := anholonomityRawCoframeLM p
          left_inv u := by
            ext i; fin_cases i
            · change (((1 + p 1) * u 0 + p 0 * u 1) - p 0 * u 1) / (1 + p 1) = u 0
              field_simp [h]
              ring
            · rfl
          right_inv v := by
            ext i; fin_cases i
            · change (1 + p 1) * ((v 0 - p 0 * v 1) / (1 + p 1)) + p 0 * v 1 = v 0
              field_simp [h]
              ring
            · rfl }
      continuous_toFun := (anholonomityRawFrameLM p).continuous_of_finiteDimensional
      continuous_invFun := (anholonomityRawCoframeLM p).continuous_of_finiteDimensional }
  else ContinuousLinearEquiv.refl ℝ (Fin 2 → ℝ)

private theorem anholonomityFrameCLE_toCLM_of_mem {p : Fin 2 → ℝ}
    (hp : p ∈ anholonomityCounterexDomain) :
    (anholonomityFrameCLE p : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) = anholonomityRawFrameCLM p := by
  have hne : 1 + p 1 ≠ 0 := ne_of_gt hp
  ext u i
  simp [anholonomityFrameCLE, hne, anholonomityRawFrameCLM, anholonomityRawFrameLM]

private theorem anholonomityFrameCLE_symm_toCLM_of_mem {p : Fin 2 → ℝ}
    (hp : p ∈ anholonomityCounterexDomain) :
    ((anholonomityFrameCLE p).symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) =
      anholonomityRawCoframeCLM p := by
  have hne : 1 + p 1 ≠ 0 := ne_of_gt hp
  ext v i
  simp only [anholonomityFrameCLE]
  split_ifs
  · rfl
  · contradiction

private theorem contDiffOn_clm_of_entries {U : Set (Fin 2 → ℝ)}
    {F : (Fin 2 → ℝ) → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))}
    (h : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun p ↦ F p (Pi.single j 1) i) U) :
    ContDiffOn ℝ 1 F U := by
  have hsum : F = fun p ↦ ∑ j : Fin 2, ∑ i : Fin 2,
      (F p (Pi.single j 1) i) •
        ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).smulRight (Pi.single i (1 : ℝ))) := by
    ext p u k
    simp only [sum_apply, smul_apply, smulRight_apply, proj_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : Pi.single j (u j) = u j • (Pi.single j (1 : ℝ) : Fin 2 → ℝ) := by
      ext m; simp [Pi.single_apply]
    rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsum]
  exact ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun i _ ↦ (h i j).smul contDiffOn_const

/-- Concrete `C¹` reference frame on `{p : Fin 2 → ℝ | 0 < 1 + p 1}` with
`frame p u = ![(1 + p 1) * u 0 + p 0 * u 1, u 1]` and
`coframe p v = ![(v 0 - p 0 * v 1) / (1 + p 1), v 1]`. -/
noncomputable def anholonomityCounterexFrame :
    ReferenceFrame ℝ 2 {p : Fin 2 → ℝ | 0 < 1 + p 1} where
  open_domain := isOpen_lt continuous_const (continuous_const.add (continuous_apply 1))
  frame := anholonomityFrameCLE
  contDiffOn_frame := by
    refine (contDiffOn_clm_of_entries (F := anholonomityRawFrameCLM) fun i j ↦ ?_).congr
      fun p hp ↦ anholonomityFrameCLE_toCLM_of_mem hp
    fin_cases i <;> fin_cases j
    · simpa [anholonomityRawFrameCLM, anholonomityRawFrameLM] using
        (contDiffOn_const.add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn)
    · simpa [anholonomityRawFrameCLM, anholonomityRawFrameLM] using
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
    · simpa [anholonomityRawFrameCLM, anholonomityRawFrameLM] using
        (contDiffOn_const (c := (0 : ℝ)))
    · simpa [anholonomityRawFrameCLM, anholonomityRawFrameLM] using
        (contDiffOn_const (c := (1 : ℝ)))
  contDiffOn_coframe := by
    refine (contDiffOn_clm_of_entries (F := anholonomityRawCoframeCLM) fun i j ↦ ?_).congr
      fun p hp ↦ anholonomityFrameCLE_symm_toCLM_of_mem hp
    have hden : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ 1 + p 1) {p | 0 < 1 + p 1} :=
      contDiffOn_const.add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
    have hinv : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ (1 + p 1)⁻¹) {p | 0 < 1 + p 1} :=
      (contDiffOn_inv (𝕜 := ℝ)).comp hden fun _ hp ↦ ne_of_gt hp
    fin_cases i <;> fin_cases j
    · simpa [anholonomityRawCoframeCLM, anholonomityRawCoframeLM] using hinv
    · simpa [anholonomityRawCoframeCLM, anholonomityRawCoframeLM, div_eq_mul_inv] using
        ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn.neg).mul hinv
    · simpa [anholonomityRawCoframeCLM, anholonomityRawCoframeLM] using
        (contDiffOn_const (c := (0 : ℝ)))
    · simpa [anholonomityRawCoframeCLM, anholonomityRawCoframeLM] using
        (contDiffOn_const (c := (1 : ℝ)))

@[simp]
theorem anholonomityCounterexFrame_frame_apply {p : Fin 2 → ℝ} (hp : 0 < 1 + p 1)
    (u : Fin 2 → ℝ) :
    anholonomityCounterexFrame.frame p u = ![(1 + p 1) * u 0 + p 0 * u 1, u 1] := by
  have h := DFunLike.congr_fun (anholonomityFrameCLE_toCLM_of_mem hp) u
  simpa [anholonomityCounterexFrame, anholonomityRawFrameCLM, anholonomityRawFrameLM] using h

@[simp]
theorem anholonomityCounterexFrame_coframe_apply {p : Fin 2 → ℝ} (hp : 0 < 1 + p 1)
    (v : Fin 2 → ℝ) :
    (anholonomityCounterexFrame.frame p).symm v = ![(v 0 - p 0 * v 1) / (1 + p 1), v 1] := by
  have h := DFunLike.congr_fun (anholonomityFrameCLE_symm_toCLM_of_mem hp) v
  simpa [anholonomityCounterexFrame, anholonomityRawCoframeCLM, anholonomityRawCoframeLM] using h

private theorem hasFDerivAt_vec2_const_snd {f : (Fin 2 → ℝ) → ℝ} {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {x : Fin 2 → ℝ} (c : ℝ) (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun z ↦ ![f z, c]) (L.smulRight (Pi.single 0 (1 : ℝ))) x := by
  have hfn : (fun z : Fin 2 → ℝ ↦ ![f z, c]) =
      fun z ↦ ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0 (f z) +
        Pi.single 1 c := by
    ext z i; fin_cases i <;> simp
  have hL : (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp L + 0 =
      L.smulRight (Pi.single 0 (1 : ℝ)) := by
    ext w i; fin_cases i <;> simp
  rw [hfn, ← hL]
  exact ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp x hf).add
    (hasFDerivAt_const (Pi.single 1 c : Fin 2 → ℝ) x)

/-- The primal frame anholonomity of `anholonomityCounterexFrame` vanishes identically on
`{p : Fin 2 → ℝ | 0 < 1 + p 1}`. -/
theorem anholonomityCounterexFrame_anholonomity_eq_zero :
    ∀ x ∈ {p : Fin 2 → ℝ | 0 < 1 + p 1}, ∀ u v : Fin 2 → ℝ,
      anholonomityCounterexFrame.anholonomity x u v = 0 := by
  intro x hx u v
  have hdiff := anholonomityCounterexFrame.differentiableAt_frame hx
  have heval : ∀ w₁ w₂ : Fin 2 → ℝ,
      fderiv ℝ (fun z ↦ (anholonomityCounterexFrame.frame z :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) x w₁ w₂ =
      ![w₁ 1 * w₂ 0 + w₁ 0 * w₂ 1, 0] := fun w₁ w₂ ↦ by
    rw [← (fderiv_clm_apply hdiff w₂).2 w₁]
    have hev : (fun z ↦ (anholonomityCounterexFrame.frame z :
          (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) w₂) =ᶠ[𝓝 x]
        fun z ↦ ![(1 + z 1) * w₂ 0 + z 0 * w₂ 1, w₂ 1] :=
      eventuallyEq_of_mem (anholonomityCounterexFrame.open_domain.mem_nhds hx) fun z hz ↦
        anholonomityCounterexFrame_frame_apply hz w₂
    rw [hev.fderiv_eq]
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (1 + z 1) * w₂ 0 + z 0 * w₂ 1)
        (w₂ 0 • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          w₂ 1 • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
      have ha : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (1 + z 1) * w₂ 0)
          (w₂ 0 • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
        simpa [mul_comm] using
          ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.const_add (1 : ℝ)).const_mul
            (w₂ 0)
      have hb : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 * w₂ 1)
          (w₂ 1 • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
        simpa [mul_comm] using
          (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_mul (w₂ 1)
      exact ha.add hb
    rw [(hasFDerivAt_vec2_const_snd (w₂ 1) h0).fderiv]
    ext i
    fin_cases i <;> simp
    ring
  rw [ReferenceFrame.anholonomity_def, heval v u, heval u v]
  ext i
  fin_cases i <;> simp
  ring

/-- The dual-coframe anholonomity of `anholonomityCounterexFrame` is nonzero at `![0, 1]`. -/
theorem anholonomityCounterexFrame_coframeAnholonomity_ne_zero :
    anholonomityCounterexFrame.coframeAnholonomity ![0, 1] (Pi.single 0 1) (Pi.single 1 1) ≠ 0 := by
  let p₀ : Fin 2 → ℝ := ![0, 1]
  have hp₀ : p₀ ∈ {p : Fin 2 → ℝ | 0 < 1 + p 1} := by simp [p₀]
  have hdiff := anholonomityCounterexFrame.differentiableAt_coframe hp₀
  have hd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 + z 1)
      (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p₀ :=
    (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.const_add (1 : ℝ)
  have hden_ne : (1 : ℝ) + p₀ 1 ≠ 0 := by simp [p₀]
  have hinv : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (1 + z 1)⁻¹)
      ((-4⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p₀ := by
    have h := HasDerivAt.comp_hasFDerivAt (h₂ := Inv.inv) (f := fun z : Fin 2 → ℝ ↦ 1 + z 1) p₀
      (hasDerivAt_inv hden_ne) hd
    have hL : (-((1 + p₀ 1) ^ 2)⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 =
        (-4⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
      congr 1; simp [p₀]; norm_num
    rw [← hL]
    exact h
  have h1 : (fderiv ℝ (fun z ↦ ((anholonomityCounterexFrame.frame z).symm :
      (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) p₀ (Pi.single 0 1) (Pi.single 1 1)) 0 = -1 / 2 := by
    rw [← (fderiv_clm_apply hdiff (Pi.single 1 1)).2 (Pi.single 0 1)]
    have hev : (fun z ↦ ((anholonomityCounterexFrame.frame z).symm :
          (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (Pi.single 1 1)) =ᶠ[𝓝 p₀]
        fun z ↦ ![-z 0 * (1 + z 1)⁻¹, 1] :=
      eventuallyEq_of_mem (anholonomityCounterexFrame.open_domain.mem_nhds hp₀) fun z hz ↦ by
        change (anholonomityCounterexFrame.frame z).symm (Pi.single 1 1) = _
        rw [anholonomityCounterexFrame_coframe_apply hz]
        ext i; fin_cases i <;> simp [div_eq_mul_inv]
    rw [hev.fderiv_eq]
    have hcomp : HasFDerivAt (fun z : Fin 2 → ℝ ↦ -z 0 * (1 + z 1)⁻¹)
        ((-2⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p₀ := by
      have hn : HasFDerivAt (fun z : Fin 2 → ℝ ↦ -z 0)
          (-proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p₀ :=
        (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.neg
      have hmul := hn.mul hinv
      have hL : (-p₀ 0) • ((-4⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
          (1 + p₀ 1)⁻¹ • (-proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) =
          (-2⁻¹ : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := by
        ext w; simp [p₀]; norm_num
      rw [← hL]
      exact hmul
    rw [(hasFDerivAt_vec2_const_snd (1 : ℝ) hcomp).fderiv]
    simp
    norm_num
  have h2 : (fderiv ℝ (fun z ↦ ((anholonomityCounterexFrame.frame z).symm :
      (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) p₀ (Pi.single 1 1) (Pi.single 0 1)) 0 = -1 / 4 := by
    rw [← (fderiv_clm_apply hdiff (Pi.single 0 1)).2 (Pi.single 1 1)]
    have hev : (fun z ↦ ((anholonomityCounterexFrame.frame z).symm :
          (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (Pi.single 0 1)) =ᶠ[𝓝 p₀]
        fun z ↦ ![(1 + z 1)⁻¹, 0] :=
      eventuallyEq_of_mem (anholonomityCounterexFrame.open_domain.mem_nhds hp₀) fun z hz ↦ by
        change (anholonomityCounterexFrame.frame z).symm (Pi.single 0 1) = _
        rw [anholonomityCounterexFrame_coframe_apply hz]
        ext i; fin_cases i <;> simp [div_eq_mul_inv]
    rw [hev.fderiv_eq]
    rw [(hasFDerivAt_vec2_const_snd (0 : ℝ) hinv).fderiv]
    simp
    norm_num
  intro hzero
  have h0 : (anholonomityCounterexFrame.coframeAnholonomity p₀ (Pi.single 0 1) (Pi.single 1 1)) 0 =
      0 := congrFun hzero 0
  rw [ReferenceFrame.coframeAnholonomity_def, Pi.sub_apply, h1, h2] at h0
  norm_num at h0

/-- `anholonomityCounterexFrame` is not a coordinate frame on any open neighborhood `V` of
`![0, 1]` inside `{p : Fin 2 → ℝ | 0 < 1 + p 1}`, even though its primal frame anholonomity
vanishes identically (counterexample to `anholonomity object of manifold`; repaired by
`coframeAnholonomity_eq_zero_of_isCoordinateFrame` and
`isCoordinateFrame_of_coframeAnholonomity_zero`). -/
theorem anholonomityCounterexFrame_not_isCoordinateFrame (V : Set (Fin 2 → ℝ))
    (hp₀ : (![0, 1] : Fin 2 → ℝ) ∈ V) :
    ¬ ∃ y : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsCoordinateFrame anholonomityCounterexFrame V y := by
  rintro ⟨y, hy⟩
  exact anholonomityCounterexFrame_coframeAnholonomity_ne_zero
    (coframeAnholonomity_eq_zero_of_isCoordinateFrame hy hp₀ (Pi.single 0 1) (Pi.single 1 1))

end Erratum6

/-! ### Erratum 7: Unsymmetrized Structure Terms `R(c)` Depend on the Basepoint `c` -/

section Erratum7

/-- One-dimensional commutative coordinate Lie group on `Fin 1 → ℝ` obtained by transporting
`(ℝ, +)` through `Real.sinh`: `mul a b = fun _ ↦ Real.arsinh (Real.sinh (a 0) + Real.sinh (b 0))`
and `inv a = -a` (counterexample to `Lie Diff Eq 01 9`; repaired by `structureBracketR_const`
and `structureBracketL_const`). -/
noncomputable def sinhCoordLieGroup : CoordLieGroup ℝ 1 where
  domain := Set.univ
  open_domain := isOpen_univ
  e := 0
  e_mem := trivial
  mul a b := fun _ ↦ Real.arsinh (Real.sinh (a 0) + Real.sinh (b 0))
  inv a := -a
  mul_mem _ _ _ _ := trivial
  inv_mem _ _ := trivial
  mul_assoc a _ b _ c _ := by
    ext i
    simp only [Real.sinh_arsinh, add_assoc]
  one_mul a _ := by
    ext i
    fin_cases i
    simp [Real.sinh_zero, Real.arsinh_sinh]
  mul_one a _ := by
    ext i
    fin_cases i
    simp [Real.sinh_zero, Real.arsinh_sinh]
  inv_mul_cancel a _ := by
    ext i
    simp [Real.sinh_neg, Real.arsinh_zero]
  mul_inv_cancel a _ := by
    ext i
    simp [Real.sinh_neg, Real.arsinh_zero]
  contDiffOn_mul := by
    have h1 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ Real.sinh (p.1 0)) :=
      Real.contDiff_sinh.comp
        ((proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst)
    have h2 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ Real.sinh (p.2 0)) :=
      Real.contDiff_sinh.comp
        ((proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_snd)
    have hall : ContDiff ℝ 2 (Function.uncurry
        (fun a b : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ Real.arsinh (Real.sinh (a 0) + Real.sinh (b 0)))) :=
      contDiff_pi.mpr fun _ ↦ (h1.add h2).arsinh
    exact hall.contDiffOn
  contDiffOn_inv := contDiff_neg.contDiffOn

@[simp]
theorem sinhCoordLieGroup_domain : sinhCoordLieGroup.domain = Set.univ := by rfl

@[simp]
theorem sinhCoordLieGroup_e : sinhCoordLieGroup.e = 0 := by rfl

@[simp]
theorem sinhCoordLieGroup_mul_apply (a b : Fin 1 → ℝ) (i : Fin 1) :
    sinhCoordLieGroup.mul a b i = Real.arsinh (Real.sinh (a 0) + Real.sinh (b 0)) := by rfl

@[simp]
theorem sinhCoordLieGroup_inv (a : Fin 1 → ℝ) : sinhCoordLieGroup.inv a = -a := by rfl

/-- `sinhCoordLieGroup` is commutative. -/
theorem sinhCoordLieGroup_mul_comm (a b : Fin 1 → ℝ) :
    sinhCoordLieGroup.mul a b = sinhCoordLieGroup.mul b a := by
  ext i
  simp only [sinhCoordLieGroup_mul_apply, add_comm]

private theorem sinhCoordLieGroup_coordAR_eq (a b : Fin 1 → ℝ) :
    sinhCoordLieGroup.coordAR a b =
      ((Real.sqrt (1 + (Real.sinh (a 0) + Real.sinh (b 0)) ^ 2))⁻¹ * Real.cosh (a 0)) •
        ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  rw [CoordLieGroup.coordAR_def]
  have h0 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ x 0)
      (proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) a :=
    (proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ Real.sinh (x 0))
      (Real.cosh (a 0) • proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) a :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sinh) (f := fun x : Fin 1 → ℝ ↦ x 0) a
      (Real.hasDerivAt_sinh (a 0)) h0
  have hsinh : HasFDerivAt (fun x : Fin 1 → ℝ ↦ Real.sinh (x 0) + Real.sinh (b 0))
      (Real.cosh (a 0) • proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) a :=
    h1.add_const (Real.sinh (b 0))
  have hscalar : HasFDerivAt
      (fun x : Fin 1 → ℝ ↦ Real.arsinh (Real.sinh (x 0) + Real.sinh (b 0)))
      (((Real.sqrt (1 + (Real.sinh (a 0) + Real.sinh (b 0)) ^ 2))⁻¹ * Real.cosh (a 0)) •
        proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) a := by
    simpa [smul_smul] using hsinh.arsinh
  have hfn : (fun x : Fin 1 → ℝ ↦ sinhCoordLieGroup.mul x b) =
      fun x ↦ ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ ℝ) 0
        (Real.arsinh (Real.sinh (x 0) + Real.sinh (b 0))) := by
    ext x i; fin_cases i; simp [sinhCoordLieGroup_mul_apply]
  have hpi : HasFDerivAt (fun x : Fin 1 → ℝ ↦ sinhCoordLieGroup.mul x b)
      (((Real.sqrt (1 + (Real.sinh (a 0) + Real.sinh (b 0)) ^ 2))⁻¹ * Real.cosh (a 0)) •
        ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) a := by
    have hL : (ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
        (((Real.sqrt (1 + (Real.sinh (a 0) + Real.sinh (b 0)) ^ 2))⁻¹ * Real.cosh (a 0)) •
          proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) =
        ((Real.sqrt (1 + (Real.sinh (a 0) + Real.sinh (b 0)) ^ 2))⁻¹ * Real.cosh (a 0)) •
          ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
      ext v i; fin_cases i; simp
    rw [hfn, ← hL]
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp a hscalar
  exact hpi.fderiv

private theorem sqrt_one_add_sinh_sq (t : ℝ) :
    Real.sqrt (1 + Real.sinh t ^ 2) = Real.cosh t := by
  have hsq : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos t).le]

private theorem sinhCoordLieGroup_coordPsiR_eq (c : Fin 1 → ℝ) :
    sinhCoordLieGroup.coordPsiR c =
      (Real.cosh (c 0))⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  rw [CoordLieGroup.coordPsiR_def, sinhCoordLieGroup_e, sinhCoordLieGroup_coordAR_eq]
  simp [Real.sinh_zero, Real.cosh_zero, sqrt_one_add_sinh_sq]

private theorem sinhCoordLieGroup_coordLambdaR_eq (c : Fin 1 → ℝ) :
    sinhCoordLieGroup.coordLambdaR c =
      Real.cosh (c 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
  rw [CoordLieGroup.coordLambdaR_def, sinhCoordLieGroup_inv, sinhCoordLieGroup_coordAR_eq]
  simp [Real.sinh_neg]

private theorem sinhCoordLieGroup_structureTermR_formula (c v₀ w₀ : Fin 1 → ℝ) :
    structureTermR sinhCoordLieGroup c v₀ w₀ 0 =
      (-Real.sinh (c 0) / (Real.cosh (c 0)) ^ 2) * w₀ 0 * v₀ 0 := by
  rw [structureTermR_def]
  have hfn : sinhCoordLieGroup.coordPsiR =
      fun x : Fin 1 → ℝ ↦ (Real.cosh (x 0))⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
    funext sinhCoordLieGroup_coordPsiR_eq
  have hfd_inv_cosh : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (Real.cosh (x 0))⁻¹)
      ((-Real.sinh (c 0) / (Real.cosh (c 0)) ^ 2) •
        proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) c := by
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹)
        (-Real.sinh (c 0) / (Real.cosh (c 0)) ^ 2) (c 0) :=
      (Real.hasDerivAt_cosh (c 0)).inv (Real.cosh_pos (c 0)).ne'
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ (Real.cosh t)⁻¹)
      (f := fun x : Fin 1 → ℝ ↦ x 0) c hd
      (proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hfd_psi : HasFDerivAt sinhCoordLieGroup.coordPsiR
      (((-Real.sinh (c 0) / (Real.cosh (c 0)) ^ 2) •
        proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).smulRight
          (ContinuousLinearMap.id ℝ (Fin 1 → ℝ))) c := by
    rw [hfn]
    exact hfd_inv_cosh.smul_const (ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
  rw [hfd_psi.fderiv, sinhCoordLieGroup_coordLambdaR_eq, sinhCoordLieGroup_coordPsiR_eq]
  simp only [smulRight_apply, smul_apply, proj_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul]
  have hpos : Real.cosh (c 0) ≠ 0 := (Real.cosh_pos (c 0)).ne'
  field_simp [hpos]

private theorem sinhCoordLieGroup_structureTermL_eq_R :
    structureTermL sinhCoordLieGroup = structureTermR sinhCoordLieGroup := by
  have hAL : ∀ a b, sinhCoordLieGroup.coordAL a b = sinhCoordLieGroup.coordAR b a := fun a b ↦ by
    rw [CoordLieGroup.coordAL_def, CoordLieGroup.coordAR_def]
    congr 1; ext x; exact congrFun (sinhCoordLieGroup_mul_comm a x) _
  have hPsi : sinhCoordLieGroup.coordPsiL = sinhCoordLieGroup.coordPsiR := by
    ext c v i
    rw [CoordLieGroup.coordPsiL_def, CoordLieGroup.coordPsiR_def, hAL]
  have hLam : sinhCoordLieGroup.coordLambdaL = sinhCoordLieGroup.coordLambdaR := by
    ext c v i
    rw [CoordLieGroup.coordLambdaL_def, CoordLieGroup.coordLambdaR_def, hAL]
  ext c v₀ w₀ i
  rw [structureTermL_def, structureTermR_def, hPsi, hLam]

/-- At the identity `0`, the right structure term of `sinhCoordLieGroup` vanishes. -/
theorem sinhCoordLieGroup_structureTermR_zero :
    structureTermR sinhCoordLieGroup 0 (Pi.single 0 1) (Pi.single 0 1) 0 = 0 := by
  rw [sinhCoordLieGroup_structureTermR_formula]
  simp [Real.sinh_zero]

/-- At `fun _ ↦ 1`, the right structure term of `sinhCoordLieGroup` equals
`-Real.sinh 1 / (Real.cosh 1) ^ 2`. -/
theorem sinhCoordLieGroup_structureTermR_one :
    structureTermR sinhCoordLieGroup (fun _ ↦ 1) (Pi.single 0 1) (Pi.single 0 1) 0 =
      -Real.sinh 1 / (Real.cosh 1) ^ 2 := by
  rw [sinhCoordLieGroup_structureTermR_formula]
  simp

/-- The unsymmetrized right structure term `structureTermR` of `sinhCoordLieGroup` depends on the
basepoint `c` (counterexample to `Lie Diff Eq 01 9`; repaired by `structureBracketR_const`). -/
theorem sinhCoordLieGroup_structureTermR_ne :
    structureTermR sinhCoordLieGroup 0 ≠ structureTermR sinhCoordLieGroup (fun _ ↦ 1) := by
  intro h
  have hval := congrFun (congrFun (congrFun h (Pi.single 0 1)) (Pi.single 0 1)) 0
  rw [sinhCoordLieGroup_structureTermR_zero, sinhCoordLieGroup_structureTermR_one] at hval
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hcosh : 0 < Real.cosh 1 ^ 2 := sq_pos_of_pos (Real.cosh_pos 1)
  have hneg : -Real.sinh 1 / Real.cosh 1 ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hsinh) hcosh
  linarith

/-- The unsymmetrized left structure term `structureTermL` of `sinhCoordLieGroup` likewise depends
on the basepoint `c` (repaired by `structureBracketL_const`). -/
theorem sinhCoordLieGroup_structureTermL_ne :
    structureTermL sinhCoordLieGroup 0 ≠ structureTermL sinhCoordLieGroup (fun _ ↦ 1) := by
  rw [sinhCoordLieGroup_structureTermL_eq_R]
  exact sinhCoordLieGroup_structureTermR_ne

end Erratum7

end Papers.arxiv_2510_15925
