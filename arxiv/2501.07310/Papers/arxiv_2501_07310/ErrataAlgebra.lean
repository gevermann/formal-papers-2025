module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Cao, "Modules determined by their
   Newton polytopes", arXiv:2501.07310, https://arxiv.org/abs/2501.07310, DOI:
   https://doi.org/10.1016/j.jpaa.2026.108310. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_07310.Defs
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Semisimple.BasicAlgebra

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Non-Splitting Field Example Part 1: The 5-Dimensional Basic Algebra `TriRealComplex`

Constructs the 5-dimensional basic $\mathbb{R}$-algebra
$A = \bigl(\begin{smallmatrix} \mathbb{R} & \mathbb{C} \\ 0 & \mathbb{C} \end{smallmatrix}\bigr)$
(`TriRealComplex`) and classifies its simple and indecomposable projective right modules
`triRealComplexSimpleFamily` and `triRealComplexProjFamily` inside
`namespace Papers.arxiv_2501_07310`.

## Main declarations

* `Papers.arxiv_2501_07310.TriRealComplex`, `Papers.arxiv_2501_07310.finrank_triRealComplex`,
  `Papers.arxiv_2501_07310.isBasic_triRealComplex`,
  `Papers.arxiv_2501_07310.isBasic_op_triRealComplex`.
* `Papers.arxiv_2501_07310.triRealComplexSimpleOne`,
  `Papers.arxiv_2501_07310.triRealComplexSimpleTwo`,
  `Papers.arxiv_2501_07310.triRealComplexSimpleFamily`,
  `Papers.arxiv_2501_07310.triRealComplexSimpleFamily_exhaustive`,
  `Papers.arxiv_2501_07310.triRealComplexProjOne`,
  `Papers.arxiv_2501_07310.triRealComplexProjTwo`,
  `Papers.arxiv_2501_07310.triRealComplexProjFamily`,
  `Papers.arxiv_2501_07310.isProjectiveCover_triRealComplexProjCover`,
  `Papers.arxiv_2501_07310.triRealComplexProjOne_shortExact`,
  `Papers.arxiv_2501_07310.dimVector_triRealComplexProjOne`.

## Source correspondence

* `main.tex`: Non-splitting field setup for Lemma 3.1 (ii) (lines 380–388), constructing the
  non-splitting algebra `TriRealComplex` over $\mathbb{R}$ used in
  `Papers.arxiv_2501_07310.not_facClass_eq_unweighted_semistable_of_nonSplit`.
-/

@[expose] public section

namespace Papers.arxiv_2501_07310

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti
open MulOpposite (op unop)
open scoped ModuleCat ZeroObject

/-! ### 1. The 5-Dimensional Basic `ℝ`-Algebra `TriRealComplex` -/

section Algebra

/-- The 5-dimensional upper-triangular `ℝ`-algebra `[[r, w], [0, z]]` (`r ∈ ℝ`, `z, w ∈ ℂ`). -/
@[ext] structure TriRealComplex where
  /-- Top-left real entry. -/
  r : ℝ
  /-- Bottom-right complex entry. -/
  z : ℂ
  /-- Strictly upper-right complex entry. -/
  w : ℂ

/-- Ring structure on `TriRealComplex` via `2 × 2` upper-triangular matrix multiplication. -/
instance instRingTriRealComplex : Ring TriRealComplex where
  add x y := ⟨x.r + y.r, x.z + y.z, x.w + y.w⟩; zero := ⟨0, 0, 0⟩; neg x := ⟨-x.r, -x.z, -x.w⟩
  sub x y := ⟨x.r - y.r, x.z - y.z, x.w - y.w⟩; nsmul n x := ⟨n • x.r, n • x.z, n • x.w⟩
  zsmul n x := ⟨n • x.r, n • x.z, n • x.w⟩; one := ⟨1, 1, 0⟩
  mul x y := ⟨x.r * y.r, x.z * y.z, (x.r : ℂ) * y.w + x.w * y.z⟩
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  nsmul_zero _ := (by ext <;> exact zero_nsmul _)
  nsmul_succ _ _ := (by ext <;> exact succ_nsmul _ _)
  sub_eq_add_neg _ _ := (by ext <;> exact sub_eq_add_neg _ _)
  zsmul_zero' _ := (by ext <;> exact zero_zsmul _)
  zsmul_succ' n _ := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := (by ext <;> exact SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)
  mul_assoc x y u := TriRealComplex.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (by
    change ((x.r * y.r : ℝ) : ℂ) * u.w + ((x.r : ℂ) * y.w + x.w * y.z) * u.z =
      (x.r : ℂ) * ((y.r : ℂ) * u.w + y.w * u.z) + x.w * (y.z * u.z); push_cast; ring)
  one_mul x := TriRealComplex.ext (one_mul _) (one_mul _)
    (by change ((1 : ℝ) : ℂ) * x.w + 0 * x.z = x.w; simp)
  mul_one x := TriRealComplex.ext (mul_one _) (mul_one _)
    (by change (x.r : ℂ) * 0 + x.w * 1 = x.w; simp)
  zero_mul _ := TriRealComplex.ext (zero_mul _) (zero_mul _)
    (by change ((0 : ℝ) : ℂ) * _ + 0 * _ = 0; simp)
  mul_zero _ := TriRealComplex.ext (mul_zero _) (mul_zero _)
    (by change _ * (0 : ℂ) + _ * 0 = 0; simp)
  left_distrib x y u := TriRealComplex.ext (mul_add _ _ _) (mul_add _ _ _) (by
    change (x.r : ℂ) * (y.w + u.w) + x.w * (y.z + u.z) =
      ((x.r : ℂ) * y.w + x.w * y.z) + ((x.r : ℂ) * u.w + x.w * u.z); ring)
  right_distrib x y u := TriRealComplex.ext (add_mul _ _ _) (add_mul _ _ _) (by
    change ((x.r + y.r : ℝ) : ℂ) * u.w + (x.w + y.w) * u.z =
      ((x.r : ℂ) * u.w + x.w * u.z) + ((y.r : ℂ) * u.w + y.w * u.z); push_cast; ring)

/-- `ℝ`-algebra structure on `TriRealComplex` via scalar matrices `c ↦ [[c, 0], [0, c]]`. -/
instance instAlgebraTriRealComplex : Algebra ℝ TriRealComplex where
  algebraMap :=
    { toFun := fun c ↦ ⟨c, c, 0⟩
      map_one' := TriRealComplex.ext rfl Complex.ofReal_one rfl
      map_mul' := fun a b ↦ TriRealComplex.ext rfl (Complex.ofReal_mul a b)
        (by change (0 : ℂ) = (a : ℂ) * 0 + 0 * (b : ℂ); simp)
      map_zero' := TriRealComplex.ext rfl Complex.ofReal_zero rfl
      map_add' := fun a b ↦ TriRealComplex.ext rfl (Complex.ofReal_add a b) (zero_add 0).symm }
  smul c x := ⟨c * x.r, (c : ℂ) * x.z, (c : ℂ) * x.w⟩
  commutes' c x := TriRealComplex.ext (mul_comm _ _) (mul_comm _ _)
    (by change (c : ℂ) * x.w + 0 * x.z = (x.r : ℂ) * 0 + x.w * (c : ℂ); ring)
  smul_def' c x := TriRealComplex.ext rfl rfl
    (by change (c : ℂ) * x.w = (c : ℂ) * x.w + 0 * x.z; ring)

@[simp] private lemma tri_add (x y : TriRealComplex) :
    x + y = ⟨x.r + y.r, x.z + y.z, x.w + y.w⟩ := rfl
@[simp] private lemma tri_zero : (0 : TriRealComplex) = ⟨0, 0, 0⟩ := rfl
@[simp] private lemma tri_one : (1 : TriRealComplex) = ⟨1, 1, 0⟩ := rfl
@[simp] private lemma tri_mul (x y : TriRealComplex) :
    x * y = ⟨x.r * y.r, x.z * y.z, (x.r : ℂ) * y.w + x.w * y.z⟩ := rfl
@[simp] private lemma tri_sub (x y : TriRealComplex) :
    x - y = ⟨x.r - y.r, x.z - y.z, x.w - y.w⟩ := rfl
@[simp] private lemma tri_alg (c : ℝ) : algebraMap ℝ TriRealComplex c = ⟨c, c, 0⟩ := rfl

private def triLinearEquiv : TriRealComplex ≃ₗ[ℝ] ℝ × ℂ × ℂ where
  toFun x := (x.r, x.z, x.w); invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' c x := by
    ext
    · rfl
    · change (c : ℂ) * x.z = c • x.z; rw [Complex.real_smul]
    · change (c : ℂ) * x.w = c • x.w; rw [Complex.real_smul]

/-- `TriRealComplex` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriRealComplex : FiniteDimensional ℝ TriRealComplex :=
  triLinearEquiv.symm.finiteDimensional

/-- `TriRealComplexᵐᵒᵖ` is finite-dimensional over `ℝ`. -/
noncomputable instance instFiniteDimensionalTriRealComplexOp :
    FiniteDimensional ℝ TriRealComplexᵐᵒᵖ := (MulOpposite.opLinearEquiv ℝ).finiteDimensional

/-- `TriRealComplex` has `ℝ`-dimension `5`. -/
theorem finrank_triRealComplex : Module.finrank ℝ TriRealComplex = 5 := by
  rw [triLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, Complex.finrank_real_complex]

private def triQuotHom : TriRealComplex →+* ℝ × ℂ where
  toFun x := (x.r, x.z); map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private noncomputable def triQuotJacobsonEquiv :
    (TriRealComplex ⧸ Ring.jacobson TriRealComplex) ≃+* ℝ × ℂ :=
  have hker : Ring.jacobson TriRealComplex = RingHom.ker triQuotHom := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hx
      have hr : x.r = 0 := by_contra fun h ↦ by
        obtain ⟨u, hu⟩ := (hx ⟨-x.r⁻¹, 0, 0⟩).exists_left_inv
        have h0 := congrArg TriRealComplex.r hu; simp [inv_mul_cancel₀ h] at h0
      have hz : x.z = 0 := by_contra fun h ↦ by
        obtain ⟨u, hu⟩ := (hx ⟨0, -x.z⁻¹, 0⟩).exists_left_inv
        have h0 := congrArg TriRealComplex.z hu; simp [inv_mul_cancel₀ h] at h0
      exact Prod.ext hr hz
    · obtain ⟨hr, hz⟩ := show x.r = 0 ∧ x.z = 0 from Prod.ext_iff.mp (RingHom.mem_ker.mp hx)
      refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦
        ⟨⟨1 + y * x, 1 - y * x, TriRealComplex.ext (by simp [hr]) (by simp [hz]) (by simp [hr, hz]),
          TriRealComplex.ext (by simp [hr]) (by simp [hz]) (by simp [hr, hz])⟩, rfl⟩
  (Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (f := triQuotHom) fun p ↦ ⟨⟨p.1, p.2, 0⟩, rfl⟩)

private def RealComplexPair : Fin 2 → Type := Fin.cases ℝ (fun _ ↦ ℂ)
private noncomputable instance instDivisionRingRealComplexPair (i : Fin 2) :
    DivisionRing (RealComplexPair i) :=
  Fin.cases (inferInstanceAs (DivisionRing ℝ)) (fun _ ↦ inferInstanceAs (DivisionRing ℂ)) i
private noncomputable def prodRealComplexEquivPi : ℝ × ℂ ≃+* ∀ i : Fin 2, RealComplexPair i where
  toFun p := Fin.cases p.1 (fun _ ↦ p.2); invFun f := (f 0, f 1); left_inv _ := rfl
  right_inv f := funext (Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl))
  map_mul' _ _ := funext (Fin.cases rfl (fun _ ↦ rfl))
  map_add' _ _ := funext (Fin.cases rfl (fun _ ↦ rfl))

/-- `TriRealComplex` is a basic ring (`A / J(A) ≃+* ℝ × ℂ`). -/
theorem isBasic_triRealComplex : TauCeti.IsBasic TriRealComplex :=
  (TauCeti.isBasic_iff_pi_divisionRing _).mpr
    ⟨2, RealComplexPair, inferInstance, ⟨triQuotJacobsonEquiv.trans prodRealComplexEquivPi⟩⟩

/-- `TriRealComplexᵐᵒᵖ` is a basic ring. -/
theorem isBasic_op_triRealComplex : TauCeti.IsBasic TriRealComplexᵐᵒᵖ := by
  refine (TauCeti.isBasic_iff_pi_divisionRing _).mpr ⟨2, RealComplexPair, inferInstance,
    ⟨(TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv TriRealComplex).trans ?_⟩⟩
  let eOp : (TriRealComplex ⧸ Ring.jacobson TriRealComplex)ᵐᵒᵖ ≃+* ℝ × ℂ :=
    { toFun := fun x ↦ triQuotJacobsonEquiv x.unop
      invFun := fun p ↦ op (triQuotJacobsonEquiv.symm p)
      left_inv := fun x ↦ by induction x using MulOpposite.rec' with | _ y => simp
      right_inv := fun p ↦ by simp
      map_mul' := fun x y ↦ by rw [MulOpposite.unop_mul, map_mul, mul_comm]
      map_add' := fun x y ↦ by rw [MulOpposite.unop_add, map_add] }
  exact eOp.trans prodRealComplexEquivPi

end Algebra

/-! ### 2. Simple and Indecomposable Projective Right Modules -/

section SimplesAndProjectives

/-- Carrier of the simple right `TriRealComplex`-module `S₁ ≅ ℝ`. -/
@[ext] structure TriSimpleOne where
  /-- Underlying real coordinate. -/
  val : ℝ

/-- Additive commutative group structure on `TriSimpleOne`. -/
instance instAddCommGroupTriSimpleOne : AddCommGroup TriSimpleOne where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  nsmul_zero _ := (by ext; exact zero_nsmul _); nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)
  zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' n _ := (by ext; exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := (by ext; exact SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _); add_comm _ _ := (by ext; exact add_comm _ _)

/-- Right `TriRealComplex`-module structure on `TriSimpleOne`. -/
instance instModuleTriSimpleOne : Module TriRealComplexᵐᵒᵖ TriSimpleOne where
  smul r x := ⟨x.val * r.unop.r⟩; one_smul _ := TriSimpleOne.ext (mul_one _)
  mul_smul _ _ _ := TriSimpleOne.ext (by change _ * (_ * _) = (_ * _) * _; ring)
  smul_zero _ := TriSimpleOne.ext (zero_mul _); smul_add _ _ _ := TriSimpleOne.ext (add_mul _ _ _)
  add_smul _ _ _ := TriSimpleOne.ext (mul_add _ _ _); zero_smul _ := TriSimpleOne.ext (mul_zero _)

/-- Carrier of the simple right `TriRealComplex`-module `S₂ ≅ ℂ`. -/
@[ext] structure TriSimpleTwo where
  /-- Underlying complex coordinate. -/
  val : ℂ

/-- Additive commutative group structure on `TriSimpleTwo`. -/
instance instAddCommGroupTriSimpleTwo : AddCommGroup TriSimpleTwo where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := (by ext; exact add_assoc _ _ _)
  zero_add _ := (by ext; exact zero_add _); add_zero _ := (by ext; exact add_zero _)
  nsmul_zero _ := (by ext; exact zero_nsmul _); nsmul_succ _ _ := (by ext; exact succ_nsmul _ _)
  sub_eq_add_neg _ _ := (by ext; exact sub_eq_add_neg _ _)
  zsmul_zero' _ := (by ext; exact zero_zsmul _)
  zsmul_succ' n _ := (by ext; exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := (by ext; exact SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := (by ext; exact neg_add_cancel _); add_comm _ _ := (by ext; exact add_comm _ _)

/-- Right `TriRealComplex`-module structure on `TriSimpleTwo`. -/
instance instModuleTriSimpleTwo : Module TriRealComplexᵐᵒᵖ TriSimpleTwo where
  smul r x := ⟨x.val * r.unop.z⟩; one_smul _ := TriSimpleTwo.ext (mul_one _)
  mul_smul _ _ _ := TriSimpleTwo.ext (by change _ * (_ * _) = (_ * _) * _; ring)
  smul_zero _ := TriSimpleTwo.ext (zero_mul _); smul_add _ _ _ := TriSimpleTwo.ext (add_mul _ _ _)
  add_smul _ _ _ := TriSimpleTwo.ext (mul_add _ _ _); zero_smul _ := TriSimpleTwo.ext (mul_zero _)

/-- The 1-dimensional simple right `TriRealComplex`-module `S₁`. -/
def triRealComplexSimpleOne : ModuleCat.{0} TriRealComplexᵐᵒᵖ := ModuleCat.of _ TriSimpleOne
/-- The 2-dimensional simple right `TriRealComplex`-module `S₂`. -/
def triRealComplexSimpleTwo : ModuleCat.{0} TriRealComplexᵐᵒᵖ := ModuleCat.of _ TriSimpleTwo
/-- The pair `![S₁, S₂]` of simple right `TriRealComplex`-modules. -/
def triRealComplexSimpleFamily : Fin 2 → ModuleCat.{0} TriRealComplexᵐᵒᵖ :=
  Fin.cases triRealComplexSimpleOne (fun _ ↦ triRealComplexSimpleTwo)
private lemma s1_ext {x y : triRealComplexSimpleOne} (h : x.val = y.val) : x = y :=
  TriSimpleOne.ext h
private lemma s2_ext {x y : triRealComplexSimpleTwo} (h : x.val = y.val) : x = y :=
  TriSimpleTwo.ext h
@[simp] private lemma s1_smul (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexSimpleOne) :
    (a • x).val = x.val * a.unop.r := rfl
@[simp] private lemma s2_smul (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexSimpleTwo) :
    (a • x).val = x.val * a.unop.z := rfl

private def simpleOneLinearEquiv : (triRealComplexSimpleOne : Type) ≃ₗ[ℝ] ℝ where
  toFun x := x.val; invFun r := ⟨r⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' c x := by change x.val * c = c * x.val; ring

private def simpleTwoLinearEquiv : (triRealComplexSimpleTwo : Type) ≃ₗ[ℝ] ℂ where
  toFun x := x.val; invFun z := ⟨z⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by change x.val * (c : ℂ) = c • x.val; rw [Complex.real_smul, mul_comm]

/-- `S₁` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriSimpleOne : FiniteDimensional ℝ triRealComplexSimpleOne :=
  simpleOneLinearEquiv.symm.finiteDimensional
/-- `S₂` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriSimpleTwo : FiniteDimensional ℝ triRealComplexSimpleTwo :=
  simpleTwoLinearEquiv.symm.finiteDimensional
/-- `S₁` is finitely generated over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleFiniteTriSimpleOne : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexSimpleOne :=
  Module.Finite.of_restrictScalars_finite ℝ _ triRealComplexSimpleOne
/-- `S₂` is finitely generated over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleFiniteTriSimpleTwo : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo :=
  Module.Finite.of_restrictScalars_finite ℝ _ triRealComplexSimpleTwo
/-- `S₁` is Noetherian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsNoetherianTriSimpleOne : IsNoetherian TriRealComplexᵐᵒᵖ triRealComplexSimpleOne :=
  isNoetherian_of_tower ℝ inferInstance
/-- `S₁` is Artinian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsArtinianTriSimpleOne : IsArtinian TriRealComplexᵐᵒᵖ triRealComplexSimpleOne :=
  isArtinian_of_tower ℝ inferInstance
/-- `S₂` is Noetherian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsNoetherianTriSimpleTwo : IsNoetherian TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo :=
  isNoetherian_of_tower ℝ inferInstance
/-- `S₂` is Artinian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsArtinianTriSimpleTwo : IsArtinian TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo :=
  isArtinian_of_tower ℝ inferInstance

/-- `S₁` is a simple right `TriRealComplex`-module. -/
instance instIsSimpleModuleTriSimpleOne :
    IsSimpleModule TriRealComplexᵐᵒᵖ triRealComplexSimpleOne := by
  have : Nontrivial triRealComplexSimpleOne :=
    ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg TriSimpleOne.val h)⟩⟩
  refine (isSimpleModule_iff _ _).mpr
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun N ↦ (em (N = ⊥)).elim Or.inl fun hN ↦ Or.inr (eq_top_iff.mpr fun y _ ↦
        by obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hN
           have hxv : x.val ≠ 0 := fun h ↦ hx0 (s1_ext h)
           have hs : op (⟨y.val * x.val⁻¹, 0, 0⟩ : TriRealComplex) • x = y := s1_ext <| by
             simp [mul_left_comm, mul_inv_cancel₀ hxv]
           exact hs ▸ N.smul_mem _ hxN) }

/-- `S₂` is a simple right `TriRealComplex`-module. -/
instance instIsSimpleModuleTriSimpleTwo :
    IsSimpleModule TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo := by
  have : Nontrivial triRealComplexSimpleTwo :=
    ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg TriSimpleTwo.val h)⟩⟩
  refine (isSimpleModule_iff _ _).mpr
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun N ↦ (em (N = ⊥)).elim Or.inl fun hN ↦ Or.inr (eq_top_iff.mpr fun y _ ↦
        by obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hN
           have hxv : x.val ≠ 0 := fun h ↦ hx0 (s2_ext h)
           have hs : op (⟨0, y.val * x.val⁻¹, 0⟩ : TriRealComplex) • x = y := s2_ext <| by
             simp [mul_left_comm, mul_inv_cancel₀ hxv]
           exact hs ▸ N.smul_mem _ hxN) }

/-- Each `triRealComplexSimpleFamily i` is simple. -/
lemma isSimpleModule_triRealComplexSimpleFamily (i : Fin 2) :
    IsSimpleModule TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i) := by
  fin_cases i <;> [exact instIsSimpleModuleTriSimpleOne; exact instIsSimpleModuleTriSimpleTwo]

/-- Each `triRealComplexSimpleFamily i` is finite-dimensional over `ℝ`. -/
lemma finiteDimensional_triRealComplexSimpleFamily (i : Fin 2) :
    FiniteDimensional ℝ (triRealComplexSimpleFamily i) := by
  fin_cases i <;> [exact instFiniteDimensionalTriSimpleOne; exact instFiniteDimensionalTriSimpleTwo]

/-- `S₁` and `S₂` are non-isomorphic. -/
theorem triRealComplexSimple_not_iso (i j : Fin 2) (hij : i ≠ j) :
    ¬ Nonempty (triRealComplexSimpleFamily i ≅ triRealComplexSimpleFamily j) := by
  rintro ⟨e⟩
  have h1 : Module.finrank ℝ (triRealComplexSimpleFamily 0) = 1 := by
    rw [show triRealComplexSimpleFamily 0 = triRealComplexSimpleOne from rfl,
      simpleOneLinearEquiv.finrank_eq, Module.finrank_self]
  have h2 : Module.finrank ℝ (triRealComplexSimpleFamily 1) = 2 := by
    rw [show triRealComplexSimpleFamily 1 = triRealComplexSimpleTwo from rfl,
      simpleTwoLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  have heq := (e.toLinearEquiv.restrictScalars ℝ).finrank_eq
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every simple right `TriRealComplex`-module is isomorphic to `S₁` or `S₂`. -/
theorem triRealComplexSimpleFamily_exhaustive
    (T : ModuleCat.{0} TriRealComplexᵐᵒᵖ) [IsSimpleModule TriRealComplexᵐᵒᵖ T] :
    ∃ i : Fin 2, Nonempty (T ≅ triRealComplexSimpleFamily i) := by
  let M₀ : Submodule TriRealComplexᵐᵒᵖ T :=
    { carrier := { t : T | ∀ w : ℂ, op (⟨0, 0, w⟩ : TriRealComplex) • t = 0 }
      zero_mem' := fun _ ↦ smul_zero _
      add_mem' := fun ha hb w ↦ by rw [smul_add, ha w, hb w, add_zero]
      smul_mem' := fun r x hx w ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        change op (⟨0, 0, w⟩ : TriRealComplex) • (op a • x) = 0
        rw [← mul_smul, ← MulOpposite.op_mul,
          show a * ⟨0, 0, w⟩ = (⟨0, 0, (a.r : ℂ) * w⟩ : TriRealComplex) from by ext <;> simp]
        exact hx ((a.r : ℂ) * w) }
  have := IsSimpleModule.nontrivial TriRealComplexᵐᵒᵖ T; obtain ⟨t, ht0⟩ := exists_ne (0 : T)
  have hM₀ : M₀ = ⊤ := (eq_bot_or_eq_top M₀).resolve_left ((Submodule.ne_bot_iff M₀).mpr (by
    by_cases h : ∀ w : ℂ, op (⟨0, 0, w⟩ : TriRealComplex) • t = 0
    · exact ⟨t, h, ht0⟩
    · push Not at h; obtain ⟨w₀, hw₀⟩ := h
      refine ⟨op (⟨0, 0, w₀⟩ : TriRealComplex) • t, fun w ↦ ?_, hw₀⟩
      rw [← mul_smul, ← MulOpposite.op_mul,
        show (⟨0, 0, w₀⟩ * ⟨0, 0, w⟩ : TriRealComplex) = 0 from by ext <;> simp,
        MulOpposite.op_zero, zero_smul]))
  have hall : ∀ (x : T) (w : ℂ), op (⟨0, 0, w⟩ : TriRealComplex) • x = 0 := fun x w ↦
    (hM₀ ▸ Submodule.mem_top : x ∈ M₀) w
  have hsum : op (⟨1, 0, 0⟩ : TriRealComplex) • t + op (⟨0, 1, 0⟩ : TriRealComplex) • t = t := by
    rw [← add_smul, ← MulOpposite.op_add,
      show (⟨1, 0, 0⟩ + ⟨0, 1, 0⟩ : TriRealComplex) = 1 from by ext <;> simp,
      MulOpposite.op_one, one_smul]
  by_cases h1 : op (⟨1, 0, 0⟩ : TriRealComplex) • t ≠ 0
  · let v : T := op (⟨1, 0, 0⟩ : TriRealComplex) • t
    have hv_act : ∀ a : TriRealComplex, op a • v = (algebraMap ℝ TriRealComplexᵐᵒᵖ a.r) • v :=
      fun a ↦ by
        change op a • (op (⟨1, 0, 0⟩ : TriRealComplex) • t) = _
        rw [← mul_smul, ← MulOpposite.op_mul,
          show (⟨1, 0, 0⟩ * a : TriRealComplex) =
            algebraMap ℝ TriRealComplex a.r * ⟨1, 0, 0⟩ + ⟨0, 0, a.w⟩ from by ext <;> simp,
          MulOpposite.op_add, add_smul, hall t a.w, add_zero, Algebra.commutes, MulOpposite.op_mul,
          mul_smul]; rfl
    let φ : triRealComplexSimpleOne →ₗ[TriRealComplexᵐᵒᵖ] T :=
      { toFun := fun x ↦ (algebraMap ℝ TriRealComplexᵐᵒᵖ x.val) • v
        map_add' := fun x y ↦ by
          change (algebraMap ℝ TriRealComplexᵐᵒᵖ (x.val + y.val)) • v = _; rw [map_add, add_smul]
        map_smul' := fun r x ↦ by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          change (algebraMap ℝ TriRealComplexᵐᵒᵖ (x.val * a.r)) • v =
            op a • ((algebraMap ℝ TriRealComplexᵐᵒᵖ x.val) • v)
          calc (algebraMap ℝ TriRealComplexᵐᵒᵖ (x.val * a.r)) • v
              = (algebraMap ℝ TriRealComplexᵐᵒᵖ x.val) •
                  ((algebraMap ℝ TriRealComplexᵐᵒᵖ a.r) • v) := by rw [map_mul, mul_smul]
            _ = (algebraMap ℝ TriRealComplexᵐᵒᵖ x.val) • (op a • v) := by rw [hv_act a]
            _ = op a • ((algebraMap ℝ TriRealComplexᵐᵒᵖ x.val) • v) := by
                  rw [← mul_smul, Algebra.commutes, mul_smul] }
    have hφ0 : φ ≠ 0 := fun h ↦ h1 <| by
      have h' : φ ⟨1⟩ = 0 := by rw [h]; rfl
      change (algebraMap ℝ TriRealComplexᵐᵒᵖ 1) • v = 0 at h'; rwa [map_one, one_smul] at h'
    exact ⟨0, ⟨(LinearEquiv.ofBijective φ
      ((LinearMap.bijective_or_eq_zero φ).resolve_right hφ0)).symm.toModuleIso⟩⟩
  · push Not at h1
    have h2 : op (⟨0, 1, 0⟩ : TriRealComplex) • t ≠ 0 :=
      fun h ↦ ht0 (by rw [← hsum, h1, h, add_zero])
    let v : T := op (⟨0, 1, 0⟩ : TriRealComplex) • t
    let φ : triRealComplexSimpleTwo →ₗ[TriRealComplexᵐᵒᵖ] T :=
      { toFun := fun x ↦ op (⟨0, x.val, 0⟩ : TriRealComplex) • v
        map_add' := fun x y ↦ by
          change op (⟨0, x.val + y.val, 0⟩ : TriRealComplex) • v = _
          rw [show (⟨0, x.val + y.val, 0⟩ : TriRealComplex) = ⟨0, x.val, 0⟩ + ⟨0, y.val, 0⟩ from by
            ext <;> simp, MulOpposite.op_add, add_smul]
        map_smul' := fun r x ↦ by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          change op (⟨0, x.val * a.z, 0⟩ : TriRealComplex) • v =
            op a • (op (⟨0, x.val, 0⟩ : TriRealComplex) • v)
          rw [← mul_smul (op a) (op (⟨0, x.val, 0⟩ : TriRealComplex)) v, ← MulOpposite.op_mul,
            show (⟨0, x.val, 0⟩ * a : TriRealComplex) = ⟨0, x.val * a.z, 0⟩ from by ext <;> simp] }
    have hφ0 : φ ≠ 0 := fun h ↦ h2 <| by
      have hv1 : φ ⟨1⟩ = v := by
        change op (⟨0, 1, 0⟩ : TriRealComplex) • (op (⟨0, 1, 0⟩ : TriRealComplex) • t) = v
        rw [← mul_smul, ← MulOpposite.op_mul,
          show (⟨0, 1, 0⟩ * ⟨0, 1, 0⟩ : TriRealComplex) = ⟨0, 1, 0⟩ from by ext <;> simp]
      have h' : φ ⟨1⟩ = 0 := by rw [h]; rfl
      rw [hv1] at h'; exact h'
    exact ⟨1, ⟨(LinearEquiv.ofBijective φ
      ((LinearMap.bijective_or_eq_zero φ).resolve_right hφ0)).symm.toModuleIso⟩⟩

/-- Carrier of the 3-dimensional indecomposable projective right module `P₁ = e₁ A`. -/
@[ext] structure TriProjOne where
  /-- Component at `e₁`. -/
  r : ℝ
  /-- Component along the radical `e₁ A e₂`. -/
  w : ℂ

/-- Additive commutative group structure on `TriProjOne`. -/
instance instAddCommGroupTriProjOne : AddCommGroup TriProjOne where
  add x y := ⟨x.r + y.r, x.w + y.w⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.r, -x.w⟩
  sub x y := ⟨x.r - y.r, x.w - y.w⟩; nsmul n x := ⟨n • x.r, n • x.w⟩
  zsmul n x := ⟨n • x.r, n • x.w⟩
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  nsmul_zero _ := (by ext <;> exact zero_nsmul _)
  nsmul_succ _ _ := (by ext <;> exact succ_nsmul _ _)
  sub_eq_add_neg _ _ := (by ext <;> exact sub_eq_add_neg _ _)
  zsmul_zero' _ := (by ext <;> exact zero_zsmul _)
  zsmul_succ' n _ := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := (by ext <;> exact SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)

/-- Right `TriRealComplex`-module structure on `TriProjOne`. -/
instance instModuleTriProjOne : Module TriRealComplexᵐᵒᵖ TriProjOne where
  smul a x := ⟨x.r * a.unop.r, (x.r : ℂ) * a.unop.w + x.w * a.unop.z⟩
  one_smul _ := TriProjOne.ext (mul_one _) (by change _ * 0 + _ * 1 = _; simp)
  mul_smul _ _ _ := TriProjOne.ext (by change _ * (_ * _) = (_ * _) * _; ring) (by
    change (_ : ℂ) * (_ * _ + _ * _) + _ * (_ * _) =
      ((_ * _ : ℝ) : ℂ) * _ + (_ * _ + _ * _) * _
    push_cast; ring)
  smul_zero _ := TriProjOne.ext (zero_mul _) (by change ((0 : ℝ) : ℂ) * _ + 0 * _ = 0; simp)
  smul_add _ _ _ := TriProjOne.ext (add_mul _ _ _) (by
    change ((_ + _ : ℝ) : ℂ) * _ + (_ + _) * _ =
      ((_ : ℂ) * _ + _ * _) + ((_ : ℂ) * _ + _ * _)
    push_cast; ring)
  add_smul _ _ _ := TriProjOne.ext (mul_add _ _ _) (by
    change (_ : ℂ) * (_ + _) + _ * (_ + _) = ((_ : ℂ) * _ + _ * _) + ((_ : ℂ) * _ + _ * _); ring)
  zero_smul _ := TriProjOne.ext (mul_zero _) (by change _ * (0 : ℂ) + _ * 0 = 0; simp)

/-- The 3-dimensional indecomposable projective right `TriRealComplex`-module `P₁`. -/
def triRealComplexProjOne : ModuleCat.{0} TriRealComplexᵐᵒᵖ := ModuleCat.of _ TriProjOne
/-- The 2-dimensional indecomposable projective right `TriRealComplex`-module `P₂ = S₂`. -/
abbrev triRealComplexProjTwo : ModuleCat.{0} TriRealComplexᵐᵒᵖ := triRealComplexSimpleTwo
/-- The pair `![P₁, P₂]` of indecomposable projective right `TriRealComplex`-modules. -/
def triRealComplexProjFamily : Fin 2 → ModuleCat.{0} TriRealComplexᵐᵒᵖ :=
  Fin.cases triRealComplexProjOne (fun _ ↦ triRealComplexProjTwo)

private lemma p1_ext {x y : triRealComplexProjOne} (h1 : x.r = y.r) (h2 : x.w = y.w) : x = y :=
  TriProjOne.ext h1 h2
@[simp] private lemma p1_smul_r (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexProjOne) :
    (a • x).r = x.r * a.unop.r := rfl
@[simp] private lemma p1_smul_w (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexProjOne) :
    (a • x).w = (x.r : ℂ) * a.unop.w + x.w * a.unop.z := rfl

private def projOneLinearEquiv : (triRealComplexProjOne : Type) ≃ₗ[ℝ] ℝ × ℂ where
  toFun x := (x.r, x.w); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext
    · change x.r * c = c * x.r; ring
    · change (x.r : ℂ) * 0 + x.w * (c : ℂ) = c • x.w; rw [Complex.real_smul]; ring

/-- `P₁` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriProjOne : FiniteDimensional ℝ triRealComplexProjOne :=
  projOneLinearEquiv.symm.finiteDimensional
/-- `P₁` is finitely generated over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleFiniteTriProjOne : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexProjOne :=
  Module.Finite.of_restrictScalars_finite ℝ _ triRealComplexProjOne
/-- `P₁` is Noetherian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsNoetherianTriProjOne : IsNoetherian TriRealComplexᵐᵒᵖ triRealComplexProjOne :=
  isNoetherian_of_tower ℝ inferInstance
/-- `P₁` is Artinian over `TriRealComplexᵐᵒᵖ`. -/
instance instIsArtinianTriProjOne : IsArtinian TriRealComplexᵐᵒᵖ triRealComplexProjOne :=
  isArtinian_of_tower ℝ inferInstance

/-- `P₁` is projective over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleProjectiveTriProjOne :
    Module.Projective TriRealComplexᵐᵒᵖ triRealComplexProjOne := by
  let ι : triRealComplexProjOne →ₗ[TriRealComplexᵐᵒᵖ] TriRealComplexᵐᵒᵖ :=
    { toFun := fun x ↦ op ⟨x.r, 0, x.w⟩
      map_add' := fun _ _ ↦ congrArg op (TriRealComplex.ext rfl (add_zero 0).symm rfl)
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r; apply MulOpposite.unop_injective
        exact TriRealComplex.ext rfl (zero_mul a.z).symm rfl }
  let ρ : TriRealComplexᵐᵒᵖ →ₗ[TriRealComplexᵐᵒᵖ] triRealComplexProjOne :=
    { toFun := fun a ↦ ⟨a.unop.r, a.unop.w⟩, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r _ ↦ by obtain ⟨b, rfl⟩ := MulOpposite.op_surjective r; rfl }
  exact Module.Projective.of_split ι ρ (LinearMap.ext fun _ ↦ rfl)

/-- `P₂ = S₂` is projective over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleProjectiveTriSimpleTwo :
    Module.Projective TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo := by
  let ι : triRealComplexSimpleTwo →ₗ[TriRealComplexᵐᵒᵖ] TriRealComplexᵐᵒᵖ :=
    { toFun := fun x ↦ op ⟨0, x.val, 0⟩
      map_add' := fun _ _ ↦ congrArg op (TriRealComplex.ext (add_zero 0).symm rfl (add_zero 0).symm)
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r; apply MulOpposite.unop_injective
        exact TriRealComplex.ext (zero_mul a.r).symm rfl (by simp) }
  let ρ : TriRealComplexᵐᵒᵖ →ₗ[TriRealComplexᵐᵒᵖ] triRealComplexSimpleTwo :=
    { toFun := fun a ↦ ⟨a.unop.z⟩, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r _ ↦ by obtain ⟨b, rfl⟩ := MulOpposite.op_surjective r; rfl }
  exact Module.Projective.of_split ι ρ (LinearMap.ext fun _ ↦ rfl)

/-- Each `triRealComplexProjFamily i` is finite-dimensional over `ℝ`. -/
lemma finiteDimensional_triRealComplexProjFamily (i : Fin 2) :
    FiniteDimensional ℝ (triRealComplexProjFamily i) := by
  fin_cases i <;> [exact instFiniteDimensionalTriProjOne; exact instFiniteDimensionalTriSimpleTwo]

/-- Each `triRealComplexProjFamily i` is categorically projective. -/
lemma projective_triRealComplexProjFamily (i : Fin 2) :
    Projective (triRealComplexProjFamily i) := by
  fin_cases i
  · change Projective triRealComplexProjOne
    exact ModuleCat.projective_of_categoryTheory_projective _
  · change Projective triRealComplexSimpleTwo
    exact ModuleCat.projective_of_categoryTheory_projective _

/-- Inclusion `S₂ ⟶ P₁` identifying `rad(P₁)`. -/
def triRealComplexSimpleTwoIncl : triRealComplexSimpleTwo ⟶ triRealComplexProjOne :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨0, x.val⟩, map_add' := fun _ _ ↦ TriProjOne.ext (add_zero 0).symm rfl
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        exact TriProjOne.ext (by change 0 = 0 * a.r; simp)
          (by change x.val * a.z = (0 : ℂ) * a.w + x.val * a.z; simp) }

/-- Projection `P₁ ⟶ S₁`. -/
def triRealComplexProjOneCover : triRealComplexProjOne ⟶ triRealComplexSimpleOne :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.r⟩, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r _ ↦ by obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r; rfl }

/-- Every submodule of `P₁` is `⊥`, `range(S₂ ↪ P₁)`, or `⊤`. -/
theorem triRealComplexProjOne_submodule_cases
    (N : Submodule TriRealComplexᵐᵒᵖ triRealComplexProjOne) :
    N = ⊥ ∨ N = LinearMap.range triRealComplexSimpleTwoIncl.hom ∨ N = ⊤ := by
  by_cases hle : N ≤ LinearMap.range triRealComplexSimpleTwoIncl.hom
  · have hinj : Function.Injective triRealComplexSimpleTwoIncl.hom := fun x y h ↦
      s2_ext (congrArg TriProjOne.w h)
    have : IsSimpleModule TriRealComplexᵐᵒᵖ (LinearMap.range triRealComplexSimpleTwoIncl.hom) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective triRealComplexSimpleTwoIncl.hom hinj).symm
    exact (IsSimpleModule.isAtom.le_iff.mp hle).imp id Or.inl
  · right; right
    have hex : ∃ x ∈ N, x.r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hle fun x hx ↦ ⟨⟨x.w⟩, p1_ext (hall x hx).symm rfl⟩
    obtain ⟨x, hxN, hxr⟩ := hex
    have hgen : (⟨1, 0⟩ : triRealComplexProjOne) ∈ N := by
      have hs : op (⟨x.r⁻¹, 0, 0⟩ : TriRealComplex) • x = ⟨1, 0⟩ :=
        p1_ext (mul_inv_cancel₀ hxr) (by simp)
      exact hs ▸ N.smul_mem _ hxN
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have hy : op (⟨y.r, 0, y.w⟩ : TriRealComplex) • (⟨1, 0⟩ : triRealComplexProjOne) = y :=
      p1_ext (one_mul _) (by change ((1 : ℝ) : ℂ) * y.w + 0 * 0 = y.w; simp)
    exact hy ▸ N.smul_mem _ hgen

/-- Paired projective covers `π i : P i →ₗ[Aᵐᵒᵖ] S i` for `i : Fin 2`. -/
def triRealComplexProjCover (i : Fin 2) :
    (triRealComplexProjFamily i : Type) →ₗ[TriRealComplexᵐᵒᵖ]
      (triRealComplexSimpleFamily i : Type) :=
  Fin.cases triRealComplexProjOneCover.hom (fun _ ↦ LinearMap.id) i

/-- Each `triRealComplexProjCover i` is a projective cover of `triRealComplexSimpleFamily i`. -/
theorem isProjectiveCover_triRealComplexProjCover (i : Fin 2) :
    TauCeti.IsProjectiveCover (triRealComplexProjCover i) := by
  fin_cases i
  · change TauCeti.IsProjectiveCover triRealComplexProjOneCover.hom
    refine { projective := inferInstance, surjective := fun y ↦ ⟨⟨y.val, 0⟩, rfl⟩,
             isSuperfluous_ker := (TauCeti.isSuperfluous_iff).mpr fun K hK ↦ ?_ }
    have hker : LinearMap.ker triRealComplexProjOneCover.hom =
        LinearMap.range triRealComplexSimpleTwoIncl.hom := by
      ext ⟨r, w⟩
      refine ⟨fun hr ↦ ⟨⟨w⟩, p1_ext (congrArg TriSimpleOne.val hr).symm rfl⟩, ?_⟩
      rintro ⟨⟨z⟩, h⟩; exact s1_ext (congrArg TriProjOne.r h).symm
    have hne : LinearMap.ker triRealComplexProjOneCover.hom ≠ ⊤ := fun htop ↦
      one_ne_zero (congrArg TriSimpleOne.val ((LinearMap.ker_eq_top.mp htop) ▸ rfl :
        triRealComplexProjOneCover.hom ⟨1, 0⟩ = 0))
    rcases triRealComplexProjOne_submodule_cases K with rfl | hrange | rfl
    · exact False.elim (hne (by simpa using hK))
    · exact False.elim (hne (by simpa [← hker, hrange] using hK))
    · exact rfl
  · change TauCeti.IsProjectiveCover (LinearMap.id :
      (triRealComplexSimpleTwo : Type) →ₗ[TriRealComplexᵐᵒᵖ] _)
    exact TauCeti.isProjectiveCover_id

/-- Each `triRealComplexProjFamily i` is indecomposable. -/
theorem indecomposable_triRealComplexProjFamily (i : Fin 2) :
    Indecomposable (triRealComplexProjFamily i) := by
  have := isSimpleModule_triRealComplexSimpleFamily i
  exact (TauCeti.indecomposable_iff_isIndecomposableModule _).mpr
    (isProjectiveCover_triRealComplexProjCover i).isIndecomposableModule

/-- `P₁` and `P₂` are non-isomorphic. -/
theorem triRealComplexProj_not_iso (i j : Fin 2) (hij : i ≠ j) :
    ¬ Nonempty (triRealComplexProjFamily i ≅ triRealComplexProjFamily j) := by
  rintro ⟨e⟩
  have h0 : Module.finrank ℝ (triRealComplexProjFamily 0) = 3 := by
    rw [show triRealComplexProjFamily 0 = triRealComplexProjOne from rfl,
      projOneLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex]
  have h1 : Module.finrank ℝ (triRealComplexProjFamily 1) = 2 := by
    rw [show triRealComplexProjFamily 1 = triRealComplexSimpleTwo from rfl,
      simpleTwoLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  have heq := (e.toLinearEquiv.restrictScalars ℝ).finrank_eq
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every indecomposable finite-dimensional projective right `TriRealComplex`-module is isomorphic
to `P₁` or `P₂`. -/
theorem triRealComplexProjFamily_exhaustive (Q : ModuleCat.{0} TriRealComplexᵐᵒᵖ)
    (_hQfin : FiniteDimensional ℝ Q) (hQproj : Projective Q) (hQind : Indecomposable Q) :
    ∃ i : Fin 2, Nonempty (Q ≅ triRealComplexProjFamily i) := by
  have : IsArtinianRing TriRealComplexᵐᵒᵖ := IsArtinianRing.of_finite ℝ _
  have : Module.Finite TriRealComplexᵐᵒᵖ Q :=
    Module.Finite.of_restrictScalars_finite ℝ TriRealComplexᵐᵒᵖ Q
  have : Module.Projective TriRealComplexᵐᵒᵖ Q :=
    (IsProjective.iff_projective (R := TriRealComplexᵐᵒᵖ) Q).mpr hQproj
  have : IsSimpleModule TriRealComplexᵐᵒᵖ
      (Q ⧸ Ring.jacobson TriRealComplexᵐᵒᵖ • (⊤ : Submodule TriRealComplexᵐᵒᵖ Q)) :=
    ((TauCeti.indecomposable_iff_isIndecomposableModule Q).mp hQind)
      |>.isSimpleModule_quotient_jacobson_smul_top (TauCeti.isFiniteLength_of_finite _ Q)
  obtain ⟨i, ⟨eHead⟩⟩ := triRealComplexSimpleFamily_exhaustive
    (ModuleCat.of _ (Q ⧸ Ring.jacobson TriRealComplexᵐᵒᵖ • (⊤ : Submodule TriRealComplexᵐᵒᵖ Q)))
  have := isSimpleModule_triRealComplexSimpleFamily i
  have := IsSimpleModule.nontrivial TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i)
  have hcovQ : TauCeti.IsProjectiveCover (eHead.toLinearEquiv.toLinearMap ∘ₗ
      (Ring.jacobson TriRealComplexᵐᵒᵖ • (⊤ : Submodule TriRealComplexᵐᵒᵖ Q)).mkQ) :=
    TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
      (eHead.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _))
  obtain ⟨eQP, _⟩ := hcovQ.exists_linearEquiv (isProjectiveCover_triRealComplexProjCover i)
  exact ⟨i, ⟨eQP.toModuleIso⟩⟩

/-- Short exact sequence `0 → S₂ → P₁ → S₁ → 0`. -/
theorem triRealComplexProjOne_shortExact :
    (ShortComplex.mk triRealComplexSimpleTwoIncl triRealComplexProjOneCover
      (ModuleCat.hom_ext (LinearMap.ext fun ⟨_⟩ ↦ rfl))).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]; intro x hx
    exact ⟨⟨x.w⟩, p1_ext (congrArg TriSimpleOne.val hx).symm rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr fun x y h ↦ s2_ext (congrArg TriProjOne.w h)
  · exact (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ⟨⟨y.val, 0⟩, rfl⟩

private instance instIsNoetherianSimpleFam (i : Fin 2) :
    IsNoetherian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i) := by
  fin_cases i <;> [exact instIsNoetherianTriSimpleOne; exact instIsNoetherianTriSimpleTwo]
private instance instIsArtinianSimpleFam (i : Fin 2) :
    IsArtinian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i) := by
  fin_cases i <;> [exact instIsArtinianTriSimpleOne; exact instIsArtinianTriSimpleTwo]
private def isoOfLinearEquiv {X Y : ModuleCat.{0} TriRealComplexᵐᵒᵖ}
    (e : (X : Type) ≃ₗ[TriRealComplexᵐᵒᵖ] (Y : Type)) : X ≅ Y :=
  ⟨ModuleCat.ofHom e.toLinearMap, ModuleCat.ofHom e.symm.toLinearMap,
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.left_inv _),
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.right_inv _)⟩

private lemma dimVector_simple_eq (i : Fin 2) :
    dimVector triRealComplexSimpleFamily (triRealComplexSimpleFamily i) =
      fun j ↦ if j = i then 1 else 0 := by
  fin_cases i
  · change dimVector triRealComplexSimpleFamily triRealComplexSimpleOne = _
    funext j; rw [dimVector_apply]; have := isSimpleModule_triRealComplexSimpleFamily j
    fin_cases j
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleOne
          triRealComplexSimpleOne = 1
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
        (LinearEquiv.refl _ _)
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleOne
          triRealComplexSimpleTwo = 0
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e ↦ triRealComplexSimple_not_iso 1 0 (by decide) ⟨isoOfLinearEquiv e.symm⟩⟩
  · change dimVector triRealComplexSimpleFamily triRealComplexSimpleTwo = _
    funext j; rw [dimVector_apply]; have := isSimpleModule_triRealComplexSimpleFamily j
    fin_cases j
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo
          triRealComplexSimpleOne = 0
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e ↦ triRealComplexSimple_not_iso 0 1 (by decide) ⟨isoOfLinearEquiv e.symm⟩⟩
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo
          triRealComplexSimpleTwo = 1
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
        (LinearEquiv.refl _ _)

/-- The dimension vector of `P₁` relative to `![S₁, S₂]` is `(1, 1)`. -/
theorem dimVector_triRealComplexProjOne :
    dimVector triRealComplexSimpleFamily triRealComplexProjOne = ![1, 1] := by
  have hadd := dimVector_add_of_shortExact triRealComplexSimpleFamily
    triRealComplexProjOne_shortExact
  change dimVector triRealComplexSimpleFamily triRealComplexProjOne =
    dimVector triRealComplexSimpleFamily (triRealComplexSimpleFamily 1) +
      dimVector triRealComplexSimpleFamily (triRealComplexSimpleFamily 0) at hadd
  rw [hadd, dimVector_simple_eq 1, dimVector_simple_eq 0]; funext j; fin_cases j <;> simp

end SimplesAndProjectives

end Papers.arxiv_2501_07310
