module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21708.SkewBraces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# Constant, Infinite, and Ring-Ideal Examples and Errata 1 & 6 Counterexamples

This module formalizes the constant and infinite dynamical group examples from Section 2.2 of Bai,
Guo, Sheng, and Wang (`arXiv:2509.21708v1`), the repaired commutative-ring-ideal family replacing
the real-line Examples 2.8, 4.2, and 5.8 (together with the weak dynamical post-group structure
that does hold over `ℝ`), and compiling counterexamples for Errata 1 and 6.

## Main declarations

- `constDynGroupOfGroup`, `constDynGroupOfGroup_isTrivial`: trivial constant dynamical group
  associated to any group (Example 2.14, `group-trivial`).
- `oddPowEquiv`, `exRealOddRootDynGroup`, `exRealOddRootFiberEquiv`,
  `exRealOddRootDynGroup_isTrivial`, `exRealOddRootDynGroup_fibers_distinct`,
  `exRealOddRootDynGroup_fibers_pairwise_distinct`: real odd-root trivial dynamical group with
  pairwise distinct fiber multiplications (Example 2.15).
- `exOrderFourConstDynGroup`, `exOrderFourConstDynGroup_not_isTrivial`: order-4 non-trivial
  constant dynamical group on `Fin 4` combining `ZMod 4` and `ZMod 2 × ZMod 2` (Example 2.16).
- `exOrderEightConstDynGroup`, `exOrderEight_fiber0_mulEquiv` through
  `exOrderEight_fiber4_mulEquiv`, `exOrderEightConstDynGroup_not_isTrivial`,
  `exOrderEight_fibers_pairwise_nonIso`: order-8 non-trivial constant dynamical group on `Fin 8`
  combining all five groups of order 8 (`ZMod 8`, `ZMod 4 × ZMod 2`, `ZMod 2 × ZMod 2 × ZMod 2`,
  `DihedralGroup 4`, and `QuaternionGroup 2`) (Example 2.17).
- `constDynGroupOfSkewLeftBrace`: 2-parameter constant dynamical group associated to any classical
  skew left brace `SkewLeftBrace A` (Example 2.18).
- `ringIdealDynGroup`, `ringIdealDynPostGroup`, `ringIdealDynSkewBrace`,
  `ringIdealDynPostGroup_subAdj_eq`, `ringIdealDynPostGroup_toDynSkewBrace_eq`,
  `exZMod8DynPostGroup`, `exZMod8DynGroup`, `exZMod8DynSkewBrace`,
  `exZMod8DynGroup_not_isConstant`, `exRealWeakDynPostGroup`: repaired ring-ideal family for
  Examples 2.8, 4.2, and 5.8, a genuinely non-constant instantiation over `ZMod 8`, and the weak
  dynamical post-group over `ℝ`.
- `exRealPhi`, `exRealCircMul`, `exRealRhd`, `erratum_ex28_real_no_inv`,
  `erratum_ex28_real_not_dynGroup`, `erratum_ex42_real_rhd_not_bijective`: counterexamples showing
  that Examples 2.8, 4.2, and 5.8 fail inversion and bijectivity over `ℝ` at `λ = 1, a = -1`.
- `UnrepairedDynPostGroup`, `erratumDef41NoPhiOne`, `erratum_def41_lemma44_fails`,
  `erratumDef41NoPhiSubAdj`, `erratumDef41NoPhiSubAdj_phi_one`, `erratum_def41_thm46_fails`:
  counterexamples showing that without `phi_one` and `phi_subAdj` in Definition 4.1
  (`d-skew-brace`), Lemma 4.4 and Theorem 4.6 (`sub-adj-d-group`) fail.

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Example `ex-d-group-R` (lines 565–582), Examples
  2.14–2.18 (lines 679–715), Definition `d-skew-brace` and Example `d-post-group-R` (lines
  1356–1384), and Section 5 real-line example (lines 1925–1928).

## Formalization Notes

- Erratum 1 (Examples 2.8, 4.2, 5.8 over `ℝ`): at `λ = 1` and `a = -1`, `λ * a + 1 = 0`, so `a`
  has no `∘_λ`-inverse and `L^{▷_λ}_a` is the zero map (not bijective). Over `ℝ`, the formulas
  yield a weak dynamical post-group (`exRealWeakDynPostGroup`) and sub-adjacent dynamical monoid,
  while restricting `λ` to a closed subset `S ⊆ R` of a commutative ring where `l * a + 1` is a
  unit produces genuine dynamical groups, post-groups, and skew braces (`ringIdealDynGroup`,
  `ringIdealDynPostGroup`, `ringIdealDynSkewBrace`).
- Erratum 6 (Definition 4.1, `d-skew-brace`): omitting `φ_G(λ, e_G) = λ` allows
  `erratumDef41NoPhiOne` to violate Lemma 4.4 (`e_G ▷_λ a = a`), and omitting
  `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)` allows `erratumDef41NoPhiSubAdj` (which satisfies
  `phi_one`) to violate Theorem 4.6 (`sub-adj-d-group`).
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

universe u w

/-! ### Example 2.14 (`group-trivial`): constant dynamical group from a single group -/

/-- Example 2.14 (`group-trivial`): every group `H` yields a constant dynamical group over any
parameter type `Λ` with every fiber multiplication equal to `(· * ·)`. -/
def constDynGroupOfGroup {Λ : Type w} (H : Type u) [Group H] : ConstDynGroup.{u} Λ where
  carrier := H
  mul _ := (· * ·)
  mul_assoc _ x y z := (mul_assoc x y z).symm
  one := 1
  one_mul _ := one_mul
  mul_one _ := mul_one
  inv _ := (·⁻¹)
  mul_inv _ := mul_inv_cancel
  inv_mul _ := inv_mul_cancel

@[simp]
lemma constDynGroupOfGroup_mul {Λ : Type w} (H : Type u) [Group H] (l : Λ) (x y : H) :
    (constDynGroupOfGroup (Λ := Λ) H).mul l x y = x * y := rfl

@[simp]
lemma constDynGroupOfGroup_one {Λ : Type w} (H : Type u) [Group H] :
    (constDynGroupOfGroup (Λ := Λ) H).one = (1 : H) := rfl

@[simp]
lemma constDynGroupOfGroup_inv {Λ : Type w} (H : Type u) [Group H] (l : Λ) (x : H) :
    (constDynGroupOfGroup (Λ := Λ) H).inv l x = x⁻¹ := rfl

/-- Example 2.14 (`group-trivial`): the constant dynamical group built from a single group `H` is
always trivial, since all fibers share the same group operation. -/
theorem constDynGroupOfGroup_isTrivial {Λ : Type w} (H : Type u) [Group H] :
    (constDynGroupOfGroup (Λ := Λ) H).IsTrivial := fun l₁ l₂ ↦
  ⟨@MulEquiv.mk H H ((constDynGroupOfGroup (Λ := Λ) H).fiberGroup l₁).toMul
    ((constDynGroupOfGroup (Λ := Λ) H).fiberGroup l₂).toMul (Equiv.refl H) (fun _ _ ↦ rfl)⟩

/-! ### Example 2.15: real odd-root trivial dynamical group -/

/-- Raising the signed `(2 * k + 1)`-th real root of `x` to the `(2 * k + 1)`-th power recovers
`x`. -/
theorem oddRoot_pow (k : ℕ) (x : ℝ) :
    (if 0 ≤ x then x ^ ((2 * k + 1 : ℝ)⁻¹) else -((-x) ^ ((2 * k + 1 : ℝ)⁻¹))) ^
      (2 * k + 1) = x := by
  have hpos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hne : (2 * k + 1 : ℝ) ≠ 0 := ne_of_gt hpos
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = (2 * k + 1 : ℝ) := by push_cast; rfl
  have hnonneg : ∀ y : ℝ, 0 ≤ y → (y ^ ((2 * k + 1 : ℝ)⁻¹)) ^ (2 * k + 1) = y := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, hcast, inv_mul_cancel₀ hne, Real.rpow_one]
  split_ifs with hx
  · exact hnonneg x hx
  · have hnx : 0 ≤ -x := by linarith
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hodd.neg_pow, hnonneg (-x) hnx, neg_neg]

/-- Bijection `a ↦ a ^ (2 * k + 1)` on `ℝ` with signed real odd-root inverse (Example 2.15). -/
noncomputable def oddPowEquiv (k : ℕ) : ℝ ≃ ℝ where
  toFun a := a ^ (2 * k + 1)
  invFun x := if 0 ≤ x then x ^ ((2 * k + 1 : ℝ)⁻¹) else -((-x) ^ ((2 * k + 1 : ℝ)⁻¹))
  left_inv a := by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    exact hodd.pow_injective (oddRoot_pow k (a ^ (2 * k + 1)))
  right_inv x := oddRoot_pow k x

@[simp]
lemma oddPowEquiv_apply (k : ℕ) (a : ℝ) : oddPowEquiv k a = a ^ (2 * k + 1) := rfl

lemma oddPowEquiv_zero_apply (a : ℝ) : oddPowEquiv 0 a = a := by
  simp [oddPowEquiv]

@[simp]
lemma oddPowEquiv_symm_zero_apply (x : ℝ) : (oddPowEquiv 0).symm x = x := by
  apply (oddPowEquiv 0).injective
  simp

lemma oddPowEquiv_apply_zero (k : ℕ) : oddPowEquiv k 0 = 0 := by
  simp [oddPowEquiv]

@[simp]
lemma oddPowEquiv_symm_apply_zero (k : ℕ) : (oddPowEquiv k).symm 0 = 0 := by
  apply (oddPowEquiv k).injective
  simp

/-- Example 2.15: the constant dynamical group on `ℝ` indexed by odd exponents `2 * k + 1` with
fiber multiplication `a ·_k b = (a ^ (2 * k + 1) + b ^ (2 * k + 1)) ^ (1 / (2 * k + 1))`, unit `0`,
and inverse `a ↦ -a`. -/
noncomputable def exRealOddRootDynGroup : ConstDynGroup ℕ where
  carrier := ℝ
  mul k a b := (oddPowEquiv k).symm (a ^ (2 * k + 1) + b ^ (2 * k + 1))
  mul_assoc k a b c := by
    change (oddPowEquiv k).symm
        (a ^ (2 * k + 1) +
          oddPowEquiv k ((oddPowEquiv k).symm (b ^ (2 * k + 1) + c ^ (2 * k + 1)))) =
      (oddPowEquiv k).symm
        (oddPowEquiv k ((oddPowEquiv k).symm (a ^ (2 * k + 1) + b ^ (2 * k + 1))) +
          c ^ (2 * k + 1))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_assoc]
  one := 0
  one_mul k a := by
    change (oddPowEquiv k).symm (0 ^ (2 * k + 1) + oddPowEquiv k a) = a
    rw [zero_pow (by omega), zero_add, Equiv.symm_apply_apply]
  mul_one k a := by
    change (oddPowEquiv k).symm (oddPowEquiv k a + 0 ^ (2 * k + 1)) = a
    rw [zero_pow (by omega), add_zero, Equiv.symm_apply_apply]
  inv _ a := -a
  mul_inv k a := by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    change (oddPowEquiv k).symm (a ^ (2 * k + 1) + (-a) ^ (2 * k + 1)) = 0
    rw [hodd.neg_pow, add_neg_cancel, oddPowEquiv_symm_apply_zero]
  inv_mul k a := by
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    change (oddPowEquiv k).symm ((-a) ^ (2 * k + 1) + a ^ (2 * k + 1)) = 0
    rw [hodd.neg_pow, neg_add_cancel, oddPowEquiv_symm_apply_zero]

/-- Explicit group isomorphism `f_k(a) = a ^ (2 * k + 1)` from the `k`-th fiber of
`exRealOddRootDynGroup` to fiber `0` (i.e. `(ℝ, +)`), as in Example 2.15. -/
noncomputable def exRealOddRootFiberEquiv (k : ℕ) :
    @MulEquiv ℝ ℝ (exRealOddRootDynGroup.fiberGroup k).toMul
      (exRealOddRootDynGroup.fiberGroup 0).toMul :=
  @MulEquiv.mk ℝ ℝ (exRealOddRootDynGroup.fiberGroup k).toMul
    (exRealOddRootDynGroup.fiberGroup 0).toMul (oddPowEquiv k) fun a b ↦ by
      change oddPowEquiv k ((oddPowEquiv k).symm (a ^ (2 * k + 1) + b ^ (2 * k + 1))) =
        (oddPowEquiv 0).symm ((oddPowEquiv k a) ^ 1 + (oddPowEquiv k b) ^ 1)
      rw [Equiv.apply_symm_apply, oddPowEquiv_symm_zero_apply, pow_one, pow_one]
      rfl

/-- Example 2.15: `exRealOddRootDynGroup` is a trivial constant dynamical group. -/
theorem exRealOddRootDynGroup_isTrivial : exRealOddRootDynGroup.IsTrivial := fun k₁ k₂ ↦
  ⟨@MulEquiv.trans ℝ ℝ ℝ
    (exRealOddRootDynGroup.fiberGroup k₁).toMul
    (exRealOddRootDynGroup.fiberGroup 0).toMul
    (exRealOddRootDynGroup.fiberGroup k₂).toMul
    (exRealOddRootFiberEquiv k₁)
    (@MulEquiv.symm ℝ ℝ
      (exRealOddRootDynGroup.fiberGroup k₂).toMul
      (exRealOddRootDynGroup.fiberGroup 0).toMul
      (exRealOddRootFiberEquiv k₂))⟩

/-- Example 2.15: for any `k₁ ≠ k₂`, the fiber multiplications at `k₁` and `k₂` differ at `(1, 1)`.
-/
theorem exRealOddRootDynGroup_fibers_pairwise_distinct {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    exRealOddRootDynGroup.mul k₁ (1 : ℝ) (1 : ℝ) ≠
      exRealOddRootDynGroup.mul k₂ (1 : ℝ) (1 : ℝ) := by
  intro heq
  have eval_one : ∀ k : ℕ,
      exRealOddRootDynGroup.mul k (1 : ℝ) (1 : ℝ) = (2 : ℝ) ^ ((2 * k + 1 : ℝ)⁻¹) := by
    intro k
    change (if (0 : ℝ) ≤ (1 : ℝ) ^ (2 * k + 1) + (1 : ℝ) ^ (2 * k + 1)
      then ((1 : ℝ) ^ (2 * k + 1) + (1 : ℝ) ^ (2 * k + 1)) ^ ((2 * k + 1 : ℝ)⁻¹)
      else -((-((1 : ℝ) ^ (2 * k + 1) + (1 : ℝ) ^ (2 * k + 1))) ^ ((2 * k + 1 : ℝ)⁻¹))) =
      (2 : ℝ) ^ ((2 * k + 1 : ℝ)⁻¹)
    rw [one_pow]
    norm_num
  rw [eval_one k₁, eval_one k₂] at heq
  have hinj :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp heq
  have hEq : (2 * k₁ + 1 : ℝ) = (2 * k₂ + 1 : ℝ) := inv_injective hinj
  have hNat : 2 * k₁ + 1 = 2 * k₂ + 1 := by exact_mod_cast hEq
  omega

/-- Example 2.15: fiber `0` (`(ℝ, +)`) and fiber `1` (cube-root product) have distinct
multiplications on `(1, 1)`. -/
theorem exRealOddRootDynGroup_fibers_distinct :
    exRealOddRootDynGroup.mul 0 (1 : ℝ) (1 : ℝ) ≠
      exRealOddRootDynGroup.mul 1 (1 : ℝ) (1 : ℝ) :=
  exRealOddRootDynGroup_fibers_pairwise_distinct (by decide)

/-! ### Transport helpers for finite constant dynamical groups -/

/-- Transport a `Group` structure along a bijection `e : G ≃ X`. -/
@[instance_reducible]
def transportGroup {G : Type u} {X : Type u} [Group G] (e : G ≃ X) : Group X where
  mul x y := e (e.symm x * e.symm y)
  mul_assoc x y z := by
    change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
      e (e.symm x * e.symm (e (e.symm y * e.symm z)))
    simp [mul_assoc]
  one := e 1
  one_mul x := by
    change e (e.symm (e 1) * e.symm x) = x
    simp
  mul_one x := by
    change e (e.symm x * e.symm (e 1)) = x
    simp
  inv x := e (e.symm x)⁻¹
  inv_mul_cancel x := by
    change e (e.symm (e (e.symm x)⁻¹) * e.symm x) = e 1
    simp

/-- Canonical `MulEquiv` from the group structure transported along `e : G ≃ X` back to `G`. -/
def transportGroupMulEquiv {G : Type u} {X : Type u} [Group G] (e : G ≃ X) :
    @MulEquiv X G (transportGroup e).toMul _ :=
  @MulEquiv.mk X G (transportGroup e).toMul _ e.symm fun x y ↦ by
    change e.symm (e (e.symm x * e.symm y)) = e.symm x * e.symm y
    exact e.symm_apply_apply _

/-- Transport an `AddGroup` structure along a bijection `e : A ≃ X`, giving a multiplicative
`Group` structure on `X` with unit `e 0`. -/
@[instance_reducible]
def transportAddGroup {A : Type u} {X : Type u} [AddGroup A] (e : A ≃ X) : Group X where
  mul x y := e (e.symm x + e.symm y)
  mul_assoc x y z := by
    change e (e.symm (e (e.symm x + e.symm y)) + e.symm z) =
      e (e.symm x + e.symm (e (e.symm y + e.symm z)))
    simp [add_assoc]
  one := e 0
  one_mul x := by
    change e (e.symm (e 0) + e.symm x) = x
    simp
  mul_one x := by
    change e (e.symm x + e.symm (e 0)) = x
    simp
  inv x := e (-e.symm x)
  inv_mul_cancel x := by
    change e (e.symm (e (-e.symm x)) + e.symm x) = e 0
    simp

/-- Canonical `MulEquiv` from the additive group transported along `e : A ≃ X` to
`Multiplicative A`. -/
def transportAddGroupMulEquiv {A : Type u} {X : Type u} [AddGroup A] (e : A ≃ X) :
    @MulEquiv X (Multiplicative A) (transportAddGroup e).toMul _ :=
  @MulEquiv.mk X (Multiplicative A) (transportAddGroup e).toMul _
    (e.symm.trans Multiplicative.ofAdd) fun x y ↦ by
      change Multiplicative.ofAdd (e.symm (e (e.symm x + e.symm y))) =
        Multiplicative.ofAdd (e.symm x) * Multiplicative.ofAdd (e.symm y)
      rw [e.symm_apply_apply, ofAdd_add]

/-- Every group isomorphism between two fiber groups of a constant dynamical group fixes the shared
unit element `H.one`. -/
theorem constDynGroup_fiberEquiv_map_one {Λ : Type w} (H : ConstDynGroup.{u} Λ)
    {l₁ l₂ : Λ} (f : H.carrier ≃ H.carrier)
    (hf : ∀ x y : H.carrier, f (H.mul l₁ x y) = H.mul l₂ (f x) (f y)) :
    f H.one = H.one := by
  have h1 : H.mul l₂ (f H.one) (f H.one) = f H.one := by
    have hm : f (H.mul l₁ H.one H.one) = H.mul l₂ (f H.one) (f H.one) := hf H.one H.one
    rw [H.one_mul] at hm
    exact hm.symm
  exact H.left_cancel (h1.trans (H.mul_one l₂ (f H.one)).symm)

/-! ### Example 2.16: order-4 non-trivial constant dynamical group -/

/-- Bijection between `ZMod 4` and `Fin 4` preserving `0`. -/
def equivZMod4Fin4 : ZMod 4 ≃ Fin 4 := Equiv.refl (Fin 4)

/-- Bijection between `ZMod 2 × ZMod 2` and `Fin 4` sending `(0, 0)` to `0`. -/
def equivKlein4Fin4 : ZMod 2 × ZMod 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    omega⟩
  invFun x := (⟨x.val / 2, by change x.val / 2 < 2; omega⟩,
    ⟨x.val % 2, by change x.val % 2 < 2; omega⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- The two fiber group structures on `Fin 4` for Example 2.16 (`false` = `ZMod 4`,
`true` = `ZMod 2 × ZMod 2`). -/
@[instance_reducible]
def exOrderFourFiber : Bool → Group (Fin 4)
  | false => transportAddGroup equivZMod4Fin4
  | true => transportAddGroup equivKlein4Fin4

/-- Example 2.16: constant dynamical group of order 4 on `Fin 4` with fibers `(ZMod 4, +)` at
`false` and `(ZMod 2 × ZMod 2, +)` at `true`, sharing unit `0`. -/
def exOrderFourConstDynGroup : ConstDynGroup Bool where
  carrier := Fin 4
  mul b := (exOrderFourFiber b).mul
  mul_assoc b x y z := ((exOrderFourFiber b).mul_assoc x y z).symm
  one := 0
  one_mul b x := by cases b <;> fin_cases x <;> rfl
  mul_one b x := by cases b <;> fin_cases x <;> rfl
  inv b := (exOrderFourFiber b).inv
  mul_inv b x := by cases b <;> fin_cases x <;> rfl
  inv_mul b x := by cases b <;> fin_cases x <;> rfl

/-- Explicit `MulEquiv` identifying fiber `false` of `exOrderFourConstDynGroup` with
`Multiplicative (ZMod 4)`. -/
def exOrderFour_fiberFalse_mulEquiv :
    @MulEquiv (Fin 4) (Multiplicative (ZMod 4))
      (exOrderFourConstDynGroup.fiberGroup false).toMul _ :=
  transportAddGroupMulEquiv equivZMod4Fin4

/-- Explicit `MulEquiv` identifying fiber `true` of `exOrderFourConstDynGroup` with
`Multiplicative (ZMod 2 × ZMod 2)`. -/
def exOrderFour_fiberTrue_mulEquiv :
    @MulEquiv (Fin 4) (Multiplicative (ZMod 2 × ZMod 2))
      (exOrderFourConstDynGroup.fiberGroup true).toMul _ :=
  transportAddGroupMulEquiv equivKlein4Fin4

/-- Example 2.16: `exOrderFourConstDynGroup` is non-trivial, because every element of fiber `true`
squares to `0` whereas `1 ·_false 1 = 2 ≠ 0`. -/
theorem exOrderFourConstDynGroup_not_isTrivial : ¬ exOrderFourConstDynGroup.IsTrivial := by
  intro h
  obtain ⟨⟨f, hf⟩⟩ := h false true
  have hsq : ∀ y : Fin 4, exOrderFourConstDynGroup.mul true y y = (0 : Fin 4) := by
    dsimp only [exOrderFourConstDynGroup]
    decide
  have hm1 : f (exOrderFourConstDynGroup.mul false (1 : Fin 4) (1 : Fin 4)) =
      exOrderFourConstDynGroup.mul true (f (1 : Fin 4)) (f (1 : Fin 4)) :=
    hf (1 : Fin 4) (1 : Fin 4)
  have hm0 : f (exOrderFourConstDynGroup.mul false (0 : Fin 4) (0 : Fin 4)) =
      exOrderFourConstDynGroup.mul true (f (0 : Fin 4)) (f (0 : Fin 4)) :=
    hf (0 : Fin 4) (0 : Fin 4)
  have h1 : f (exOrderFourConstDynGroup.mul false (1 : Fin 4) (1 : Fin 4)) = (0 : Fin 4) :=
    hm1.trans (hsq (f (1 : Fin 4)))
  have h0 : f (exOrderFourConstDynGroup.mul false (0 : Fin 4) (0 : Fin 4)) = (0 : Fin 4) :=
    hm0.trans (hsq (f (0 : Fin 4)))
  have h20 : exOrderFourConstDynGroup.mul false (1 : Fin 4) (1 : Fin 4) =
      exOrderFourConstDynGroup.mul false (0 : Fin 4) (0 : Fin 4) :=
    f.injective (h1.trans h0.symm)
  dsimp only [exOrderFourConstDynGroup] at h20
  exact absurd h20 (by decide)

/-! ### Example 2.17: order-8 non-trivial constant dynamical group (all five groups of order 8) -/

/-- Bijection between `ZMod 8` and `Fin 8` preserving `0`. -/
def equivZMod8Fin8 : ZMod 8 ≃ Fin 8 := Equiv.refl (Fin 8)

/-- Bijection between `ZMod 4 × ZMod 2` and `Fin 8` sending `(0, 0)` to `0`. -/
def equivZMod4x2Fin8 : ZMod 4 × ZMod 2 ≃ Fin 8 where
  toFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    omega⟩
  invFun x := (⟨x.val / 2, by change x.val / 2 < 4; omega⟩,
    ⟨x.val % 2, by change x.val % 2 < 2; omega⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- Bijection between `ZMod 2 × ZMod 2 × ZMod 2` and `Fin 8` sending `(0, 0, 0)` to `0`. -/
def equivZMod2x2x2Fin8 : ZMod 2 × ZMod 2 × ZMod 2 ≃ Fin 8 where
  toFun p := ⟨4 * p.1.val + 2 * p.2.1.val + p.2.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.1.val_lt
    have h3 := p.2.2.val_lt
    omega⟩
  invFun x := (⟨x.val / 4, by change x.val / 4 < 2; omega⟩,
    ⟨(x.val / 2) % 2, by change (x.val / 2) % 2 < 2; omega⟩,
    ⟨x.val % 2, by change x.val % 2 < 2; omega⟩)
  left_inv p := by
    rcases p with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- Bijection between `DihedralGroup 4` and `Fin 8` sending `DihedralGroup.r 0` to `0`. -/
def equivDihedral4Fin8 : DihedralGroup 4 ≃ Fin 8 where
  toFun
    | DihedralGroup.r i => ⟨i.val, by have hi := i.val_lt; omega⟩
    | DihedralGroup.sr i => ⟨4 + i.val, by have hi := i.val_lt; omega⟩
  invFun x :=
    if h : x.val < 4 then DihedralGroup.r ⟨x.val, h⟩
    else DihedralGroup.sr ⟨x.val - 4, by change x.val - 4 < 4; omega⟩
  left_inv g := by
    rcases g with i | i <;> fin_cases i <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- Bijection between `QuaternionGroup 2` and `Fin 8` sending `QuaternionGroup.a 0` to `0`. -/
def equivQuaternion2Fin8 : QuaternionGroup 2 ≃ Fin 8 where
  toFun
    | QuaternionGroup.a i => ⟨i.val, by have hi := i.val_lt; omega⟩
    | QuaternionGroup.xa i => ⟨4 + i.val, by have hi := i.val_lt; omega⟩
  invFun x :=
    if h : x.val < 4 then QuaternionGroup.a ⟨x.val, h⟩
    else QuaternionGroup.xa ⟨x.val - 4, by change x.val - 4 < 4; omega⟩
  left_inv g := by
    rcases g with i | i <;> fin_cases i <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- The five group structures of order 8 transported onto `Fin 8` with shared identity `0`
(Example 2.17). -/
@[instance_reducible]
def exOrderEightFiber : Fin 5 → Group (Fin 8)
  | ⟨0, _⟩ => transportAddGroup equivZMod8Fin8
  | ⟨1, _⟩ => transportAddGroup equivZMod4x2Fin8
  | ⟨2, _⟩ => transportAddGroup equivZMod2x2x2Fin8
  | ⟨3, _⟩ => transportGroup equivDihedral4Fin8
  | ⟨4, _⟩ => transportGroup equivQuaternion2Fin8

/-- Example 2.17: constant dynamical group of order 8 on `Fin 8` over `Fin 5` whose five fibers are
`ZMod 8`, `ZMod 4 × ZMod 2`, `ZMod 2 × ZMod 2 × ZMod 2`, `DihedralGroup 4`, and
`QuaternionGroup 2`, all sharing identity `0`. -/
def exOrderEightConstDynGroup : ConstDynGroup (Fin 5) where
  carrier := Fin 8
  mul i := (exOrderEightFiber i).mul
  mul_assoc i x y z := ((exOrderEightFiber i).mul_assoc x y z).symm
  one := 0
  one_mul i x := by fin_cases i <;> fin_cases x <;> rfl
  mul_one i x := by fin_cases i <;> fin_cases x <;> rfl
  inv i := (exOrderEightFiber i).inv
  mul_inv i x := by fin_cases i <;> fin_cases x <;> rfl
  inv_mul i x := by fin_cases i <;> fin_cases x <;> rfl

/-- Explicit `MulEquiv` identifying fiber `0` of `exOrderEightConstDynGroup` with
`Multiplicative (ZMod 8)`. -/
def exOrderEight_fiber0_mulEquiv :
    @MulEquiv (Fin 8) (Multiplicative (ZMod 8))
      (exOrderEightConstDynGroup.fiberGroup 0).toMul _ :=
  transportAddGroupMulEquiv equivZMod8Fin8

/-- Explicit `MulEquiv` identifying fiber `1` of `exOrderEightConstDynGroup` with
`Multiplicative (ZMod 4 × ZMod 2)`. -/
def exOrderEight_fiber1_mulEquiv :
    @MulEquiv (Fin 8) (Multiplicative (ZMod 4 × ZMod 2))
      (exOrderEightConstDynGroup.fiberGroup 1).toMul _ :=
  transportAddGroupMulEquiv equivZMod4x2Fin8

/-- Explicit `MulEquiv` identifying fiber `2` of `exOrderEightConstDynGroup` with
`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`. -/
def exOrderEight_fiber2_mulEquiv :
    @MulEquiv (Fin 8) (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))
      (exOrderEightConstDynGroup.fiberGroup 2).toMul _ :=
  transportAddGroupMulEquiv equivZMod2x2x2Fin8

/-- Explicit `MulEquiv` identifying fiber `3` of `exOrderEightConstDynGroup` with
`DihedralGroup 4`. -/
def exOrderEight_fiber3_mulEquiv :
    @MulEquiv (Fin 8) (DihedralGroup 4)
      (exOrderEightConstDynGroup.fiberGroup 3).toMul _ :=
  transportGroupMulEquiv equivDihedral4Fin8

/-- Explicit `MulEquiv` identifying fiber `4` of `exOrderEightConstDynGroup` with
`QuaternionGroup 2`. -/
def exOrderEight_fiber4_mulEquiv :
    @MulEquiv (Fin 8) (QuaternionGroup 2)
      (exOrderEightConstDynGroup.fiberGroup 4).toMul _ :=
  transportGroupMulEquiv equivQuaternion2Fin8

/-- Fiber `0` (`ZMod 8`) of `exOrderEightConstDynGroup` is commutative. -/
theorem exOrderEight_fiber0_comm (x y : Fin 8) :
    exOrderEightConstDynGroup.mul 0 x y = exOrderEightConstDynGroup.mul 0 y x := by
  dsimp only [exOrderEightConstDynGroup]
  revert x y; decide

/-- Fiber `1` (`ZMod 4 × ZMod 2`) of `exOrderEightConstDynGroup` is commutative. -/
theorem exOrderEight_fiber1_comm (x y : Fin 8) :
    exOrderEightConstDynGroup.mul 1 x y = exOrderEightConstDynGroup.mul 1 y x := by
  dsimp only [exOrderEightConstDynGroup]
  revert x y; decide

/-- Fiber `2` (`ZMod 2 × ZMod 2 × ZMod 2`) of `exOrderEightConstDynGroup` is commutative. -/
theorem exOrderEight_fiber2_comm (x y : Fin 8) :
    exOrderEightConstDynGroup.mul 2 x y = exOrderEightConstDynGroup.mul 2 y x := by
  dsimp only [exOrderEightConstDynGroup]
  revert x y; decide

/-- Fiber `3` (`DihedralGroup 4`) of `exOrderEightConstDynGroup` is non-commutative. -/
theorem exOrderEight_fiber3_not_comm :
    ∃ x y : Fin 8, exOrderEightConstDynGroup.mul 3 x y ≠ exOrderEightConstDynGroup.mul 3 y x :=
  ⟨1, 4, by dsimp only [exOrderEightConstDynGroup]; decide⟩

/-- Fiber `4` (`QuaternionGroup 2`) of `exOrderEightConstDynGroup` is non-commutative. -/
theorem exOrderEight_fiber4_not_comm :
    ∃ x y : Fin 8, exOrderEightConstDynGroup.mul 4 x y ≠ exOrderEightConstDynGroup.mul 4 y x :=
  ⟨1, 4, by dsimp only [exOrderEightConstDynGroup]; decide⟩

/-- Example 2.17: `exOrderEightConstDynGroup` is non-trivial (fiber `0` is commutative while
fiber `3` is non-commutative). -/
theorem exOrderEightConstDynGroup_not_isTrivial : ¬ exOrderEightConstDynGroup.IsTrivial := by
  intro h
  obtain ⟨⟨f, hf⟩⟩ := h 3 0
  have hm14 : f (exOrderEightConstDynGroup.mul 3 (1 : Fin 8) (4 : Fin 8)) =
      exOrderEightConstDynGroup.mul 0 (f (1 : Fin 8)) (f (4 : Fin 8)) :=
    hf (1 : Fin 8) (4 : Fin 8)
  have hm41 : f (exOrderEightConstDynGroup.mul 3 (4 : Fin 8) (1 : Fin 8)) =
      exOrderEightConstDynGroup.mul 0 (f (4 : Fin 8)) (f (1 : Fin 8)) :=
    hf (4 : Fin 8) (1 : Fin 8)
  have h14 :
      f (exOrderEightConstDynGroup.mul 3 (1 : Fin 8) (4 : Fin 8)) =
        f (exOrderEightConstDynGroup.mul 3 (4 : Fin 8) (1 : Fin 8)) :=
    hm14.trans ((exOrderEight_fiber0_comm (f (1 : Fin 8)) (f (4 : Fin 8))).trans hm41.symm)
  have hne := f.injective h14
  dsimp only [exOrderEightConstDynGroup] at hne
  exact absurd hne (by decide)

/-- Example 2.17: all five fiber groups of `exOrderEightConstDynGroup` are pairwise non-isomorphic.
-/
theorem exOrderEight_fibers_pairwise_nonIso {i j : Fin 5} (hij : i ≠ j) :
    IsEmpty (@MulEquiv (Fin 8) (Fin 8)
      (exOrderEightConstDynGroup.fiberGroup i).toMul
      (exOrderEightConstDynGroup.fiberGroup j).toMul) := by
  constructor
  intro e
  have hcomm_iff : ∀ {k₁ k₂ : Fin 5},
      (e' : @MulEquiv (Fin 8) (Fin 8) (exOrderEightConstDynGroup.fiberGroup k₁).toMul
        (exOrderEightConstDynGroup.fiberGroup k₂).toMul) →
      (∀ x y : Fin 8, exOrderEightConstDynGroup.mul k₁ x y =
        exOrderEightConstDynGroup.mul k₁ y x) →
      ∀ x y : Fin 8, exOrderEightConstDynGroup.mul k₂ x y =
        exOrderEightConstDynGroup.mul k₂ y x := by
    intro k₁ k₂ e' hk₁ x y
    rcases e' with ⟨f, hf⟩
    have h1 : f (exOrderEightConstDynGroup.mul k₁ (f.symm x) (f.symm y)) =
        exOrderEightConstDynGroup.mul k₂ x y := by
      have hm : f (exOrderEightConstDynGroup.mul k₁ (f.symm x) (f.symm y)) =
          exOrderEightConstDynGroup.mul k₂ (f (f.symm x)) (f (f.symm y)) :=
        hf (f.symm x) (f.symm y)
      simpa only [Equiv.apply_symm_apply] using hm
    have h2 : f (exOrderEightConstDynGroup.mul k₁ (f.symm y) (f.symm x)) =
        exOrderEightConstDynGroup.mul k₂ y x := by
      have hm : f (exOrderEightConstDynGroup.mul k₁ (f.symm y) (f.symm x)) =
          exOrderEightConstDynGroup.mul k₂ (f (f.symm y)) (f (f.symm x)) :=
        hf (f.symm y) (f.symm x)
      simpa only [Equiv.apply_symm_apply] using hm
    rw [← h1, ← h2, hk₁]
  have hmap0 : ∀ {k₁ k₂ : Fin 5} (f : Fin 8 ≃ Fin 8),
      (∀ x y : Fin 8, f (exOrderEightConstDynGroup.mul k₁ x y) =
        exOrderEightConstDynGroup.mul k₂ (f x) (f y)) →
      f (0 : Fin 8) = (0 : Fin 8) := fun f hf ↦
    constDynGroup_fiberEquiv_map_one exOrderEightConstDynGroup f hf
  have hexp2 : ∀ k₁ k₂ : Fin 5,
      (e' : @MulEquiv (Fin 8) (Fin 8) (exOrderEightConstDynGroup.fiberGroup k₁).toMul
        (exOrderEightConstDynGroup.fiberGroup k₂).toMul) →
      (∀ x : Fin 8, exOrderEightConstDynGroup.mul k₂ x x = (0 : Fin 8)) →
      ∀ x : Fin 8, exOrderEightConstDynGroup.mul k₁ x x = (0 : Fin 8) := by
    intro k₁ k₂ e' hk₂ x
    rcases e' with ⟨f, hf⟩
    apply f.injective
    have hm : f (exOrderEightConstDynGroup.mul k₁ x x) =
        exOrderEightConstDynGroup.mul k₂ (f x) (f x) := hf x x
    rw [hm, hk₂ (f x), hmap0 f hf]
  have hexp4 : ∀ k₁ k₂ : Fin 5,
      (e' : @MulEquiv (Fin 8) (Fin 8) (exOrderEightConstDynGroup.fiberGroup k₁).toMul
        (exOrderEightConstDynGroup.fiberGroup k₂).toMul) →
      (∀ x : Fin 8, exOrderEightConstDynGroup.mul k₂
        (exOrderEightConstDynGroup.mul k₂ x x)
        (exOrderEightConstDynGroup.mul k₂ x x) = (0 : Fin 8)) →
      ∀ x : Fin 8, exOrderEightConstDynGroup.mul k₁
        (exOrderEightConstDynGroup.mul k₁ x x)
        (exOrderEightConstDynGroup.mul k₁ x x) = (0 : Fin 8) := by
    intro k₁ k₂ e' hk₂ x
    rcases e' with ⟨f, hf⟩
    apply f.injective
    have hm2 : f (exOrderEightConstDynGroup.mul k₁
        (exOrderEightConstDynGroup.mul k₁ x x) (exOrderEightConstDynGroup.mul k₁ x x)) =
      exOrderEightConstDynGroup.mul k₂
        (f (exOrderEightConstDynGroup.mul k₁ x x))
        (f (exOrderEightConstDynGroup.mul k₁ x x)) :=
      hf (exOrderEightConstDynGroup.mul k₁ x x) (exOrderEightConstDynGroup.mul k₁ x x)
    have hm1 : f (exOrderEightConstDynGroup.mul k₁ x x) =
      exOrderEightConstDynGroup.mul k₂ (f x) (f x) := hf x x
    rw [hm2, hm1, hk₂ (f x), hmap0 f hf]
  have huniq_inv : ∀ k₁ k₂ : Fin 5,
      (e' : @MulEquiv (Fin 8) (Fin 8) (exOrderEightConstDynGroup.fiberGroup k₁).toMul
        (exOrderEightConstDynGroup.fiberGroup k₂).toMul) →
      (∀ x y : Fin 8, x ≠ (0 : Fin 8) → y ≠ (0 : Fin 8) →
        exOrderEightConstDynGroup.mul k₂ x x = (0 : Fin 8) →
        exOrderEightConstDynGroup.mul k₂ y y = (0 : Fin 8) → x = y) →
      ∀ x y : Fin 8, x ≠ (0 : Fin 8) → y ≠ (0 : Fin 8) →
        exOrderEightConstDynGroup.mul k₁ x x = (0 : Fin 8) →
        exOrderEightConstDynGroup.mul k₁ y y = (0 : Fin 8) → x = y := by
    intro k₁ k₂ e' hk₂ x y hx hy hxx hyy
    rcases e' with ⟨f, hf⟩
    have hf0 : f (0 : Fin 8) = (0 : Fin 8) := hmap0 f hf
    have hmx : exOrderEightConstDynGroup.mul k₂ (f x) (f x) = (0 : Fin 8) := by
      have hm : f (exOrderEightConstDynGroup.mul k₁ x x) =
          exOrderEightConstDynGroup.mul k₂ (f x) (f x) := hf x x
      rw [← hm, hxx, hf0]
    have hmy : exOrderEightConstDynGroup.mul k₂ (f y) (f y) = (0 : Fin 8) := by
      have hm : f (exOrderEightConstDynGroup.mul k₁ y y) =
          exOrderEightConstDynGroup.mul k₂ (f y) (f y) := hf y y
      rw [← hm, hyy, hf0]
    apply f.injective
    apply hk₂ (f x) (f y)
    · intro h0; exact hx (f.injective (h0.trans hf0.symm))
    · intro h0; exact hy (f.injective (h0.trans hf0.symm))
    · exact hmx
    · exact hmy
  have h0_not_exp4 : ¬ ∀ x : Fin 8, exOrderEightConstDynGroup.mul 0
      (exOrderEightConstDynGroup.mul 0 x x)
      (exOrderEightConstDynGroup.mul 0 x x) = (0 : Fin 8) := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h1_exp4 : ∀ x : Fin 8, exOrderEightConstDynGroup.mul 1
      (exOrderEightConstDynGroup.mul 1 x x)
      (exOrderEightConstDynGroup.mul 1 x x) = (0 : Fin 8) := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h2_exp4 : ∀ x : Fin 8, exOrderEightConstDynGroup.mul 2
      (exOrderEightConstDynGroup.mul 2 x x)
      (exOrderEightConstDynGroup.mul 2 x x) = (0 : Fin 8) := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h1_not_exp2 : ¬ ∀ x : Fin 8, exOrderEightConstDynGroup.mul 1 x x = (0 : Fin 8) := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h2_exp2 : ∀ x : Fin 8, exOrderEightConstDynGroup.mul 2 x x = (0 : Fin 8) := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h3_not_uniq : ¬ ∀ x y : Fin 8, x ≠ (0 : Fin 8) → y ≠ (0 : Fin 8) →
      exOrderEightConstDynGroup.mul 3 x x = (0 : Fin 8) →
      exOrderEightConstDynGroup.mul 3 y y = (0 : Fin 8) → x = y := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h4_uniq : ∀ x y : Fin 8, x ≠ (0 : Fin 8) → y ≠ (0 : Fin 8) →
      exOrderEightConstDynGroup.mul 4 x x = (0 : Fin 8) →
      exOrderEightConstDynGroup.mul 4 y y = (0 : Fin 8) → x = y := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h3_not_comm : ¬ ∀ x y : Fin 8, exOrderEightConstDynGroup.mul 3 x y =
      exOrderEightConstDynGroup.mul 3 y x := by
    dsimp only [exOrderEightConstDynGroup]; decide
  have h4_not_comm : ¬ ∀ x y : Fin 8, exOrderEightConstDynGroup.mul 4 x y =
      exOrderEightConstDynGroup.mul 4 y x := by
    dsimp only [exOrderEightConstDynGroup]; decide
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h0_not_exp4 (hexp4 0 1 e h1_exp4)
  · exact h0_not_exp4 (hexp4 0 2 e h2_exp4)
  · exact h3_not_comm (hcomm_iff e exOrderEight_fiber0_comm)
  · exact h4_not_comm (hcomm_iff e exOrderEight_fiber0_comm)
  · exact h0_not_exp4 (hexp4 0 1 (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 1).toMul
      (exOrderEightConstDynGroup.fiberGroup 0).toMul e) h1_exp4)
  · exact hij rfl
  · exact h1_not_exp2 (hexp2 1 2 e h2_exp2)
  · exact h3_not_comm (hcomm_iff e exOrderEight_fiber1_comm)
  · exact h4_not_comm (hcomm_iff e exOrderEight_fiber1_comm)
  · exact h0_not_exp4 (hexp4 0 2 (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 2).toMul
      (exOrderEightConstDynGroup.fiberGroup 0).toMul e) h2_exp4)
  · exact h1_not_exp2 (hexp2 1 2 (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 2).toMul
      (exOrderEightConstDynGroup.fiberGroup 1).toMul e) h2_exp2)
  · exact hij rfl
  · exact h3_not_comm (hcomm_iff e exOrderEight_fiber2_comm)
  · exact h4_not_comm (hcomm_iff e exOrderEight_fiber2_comm)
  · exact h3_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 3).toMul
      (exOrderEightConstDynGroup.fiberGroup 0).toMul e) exOrderEight_fiber0_comm)
  · exact h3_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 3).toMul
      (exOrderEightConstDynGroup.fiberGroup 1).toMul e) exOrderEight_fiber1_comm)
  · exact h3_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 3).toMul
      (exOrderEightConstDynGroup.fiberGroup 2).toMul e) exOrderEight_fiber2_comm)
  · exact hij rfl
  · exact h3_not_uniq (huniq_inv 3 4 e h4_uniq)
  · exact h4_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 4).toMul
      (exOrderEightConstDynGroup.fiberGroup 0).toMul e) exOrderEight_fiber0_comm)
  · exact h4_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 4).toMul
      (exOrderEightConstDynGroup.fiberGroup 1).toMul e) exOrderEight_fiber1_comm)
  · exact h4_not_comm (hcomm_iff (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 4).toMul
      (exOrderEightConstDynGroup.fiberGroup 2).toMul e) exOrderEight_fiber2_comm)
  · exact h3_not_uniq (huniq_inv 3 4 (@MulEquiv.symm _ _
      (exOrderEightConstDynGroup.fiberGroup 4).toMul
      (exOrderEightConstDynGroup.fiberGroup 3).toMul e) h4_uniq)
  · exact hij rfl

/-! ### Example 2.18: skew left brace as a 2-parameter constant dynamical group -/

/-- Example 2.18: every classical skew left brace `(A, +, *)` defines a 2-parameter constant
dynamical group over `Bool`, with additive group `(A, +)` at `false` and multiplicative group
`(A, *)` at `true` sharing unit `0 = 1`. -/
def constDynGroupOfSkewLeftBrace (A : Type u) [SkewLeftBrace A] : ConstDynGroup.{u} Bool where
  carrier := A
  mul
    | false, a, b => a + b
    | true, a, b => a * b
  mul_assoc
    | false, a, b, c => (add_assoc a b c).symm
    | true, a, b, c => (mul_assoc a b c).symm
  one := 0
  one_mul
    | false, a => zero_add a
    | true, a => SkewLeftBrace.zero_mul a
  mul_one
    | false, a => add_zero a
    | true, a => SkewLeftBrace.mul_zero a
  inv
    | false, a => -a
    | true, a => a⁻¹
  mul_inv
    | false, a => add_neg_cancel a
    | true, a => by change a * a⁻¹ = 0; rw [mul_inv_cancel, SkewLeftBrace.one_eq_zero]
  inv_mul
    | false, a => neg_add_cancel a
    | true, a => by change a⁻¹ * a = 0; rw [inv_mul_cancel, SkewLeftBrace.one_eq_zero]

@[simp]
lemma constDynGroupOfSkewLeftBrace_mul_false (A : Type u) [SkewLeftBrace A] (a b : A) :
    (constDynGroupOfSkewLeftBrace A).mul false a b = a + b := rfl

@[simp]
lemma constDynGroupOfSkewLeftBrace_mul_true (A : Type u) [SkewLeftBrace A] (a b : A) :
    (constDynGroupOfSkewLeftBrace A).mul true a b = a * b := rfl

@[simp]
lemma constDynGroupOfSkewLeftBrace_one (A : Type u) [SkewLeftBrace A] :
    (constDynGroupOfSkewLeftBrace A).one = (0 : A) := rfl

/-! ### Repaired ring-ideal family for Examples 2.8, 4.2, and 5.8 -/

section RingIdealFamily

variable (R : Type u) [CommRing R] (S : Set R)
  (hclosed : ∀ l ∈ S, ∀ a : R, l * (l * a + 1) ∈ S)
  (hunit : ∀ l ∈ S, ∀ a : R, IsUnit (l * a + 1))

/-- Left-multiplication permutation `b ↦ (l * a + 1) ^ 2 * b` on a commutative ring `R` when
`l * a + 1` is a unit. -/
noncomputable def ringIdealRhdPerm (l : S) (a : R) : Equiv.Perm R where
  toFun b := (l.1 * a + 1) ^ 2 * b
  invFun c := (↑(hunit l.1 l.2 a).unit⁻¹ : R) ^ 2 * c
  left_inv b := by
    have hu : (↑(hunit l.1 l.2 a).unit⁻¹ : R) * (l.1 * a + 1) = 1 := by
      have h := (hunit l.1 l.2 a).unit.inv_mul
      rwa [IsUnit.unit_spec] at h
    calc
      (↑(hunit l.1 l.2 a).unit⁻¹ : R) ^ 2 * ((l.1 * a + 1) ^ 2 * b)
        = ((↑(hunit l.1 l.2 a).unit⁻¹ : R) * (l.1 * a + 1)) ^ 2 * b := by ring
      _ = b := by rw [hu]; ring
  right_inv c := by
    have hu : (l.1 * a + 1) * (↑(hunit l.1 l.2 a).unit⁻¹ : R) = 1 := by
      have h := (hunit l.1 l.2 a).unit.mul_inv
      rwa [IsUnit.unit_spec] at h
    calc
      (l.1 * a + 1) ^ 2 * ((↑(hunit l.1 l.2 a).unit⁻¹ : R) ^ 2 * c)
        = ((l.1 * a + 1) * (↑(hunit l.1 l.2 a).unit⁻¹ : R)) ^ 2 * c := by ring
      _ = c := by rw [hu]; ring

/-- Repaired Example 2.8 (`ex-d-group-R`): dynamical group on a commutative ring `R` over any
closed subset `S ⊆ R` such that `l * a + 1` is a unit for all `l ∈ S`, `a ∈ R`, with
`φ(l, a) = l * (l * a + 1)` and `a ∘_l b = a + (l * a + 1) ^ 2 * b`. -/
noncomputable def ringIdealDynGroup : DynGroup.{u} S where
  carrier := R
  phi l a := ⟨l.1 * (l.1 * a + 1), hclosed l.1 l.2 a⟩
  mul l a b := a + (l.1 * a + 1) ^ 2 * b
  phi_mul l a b := Subtype.ext (by dsimp only; ring)
  mul_assoc l a b c := by dsimp only; ring
  one := 0
  one_mul l a := by ring
  mul_one l a := by ring
  phi_one l := Subtype.ext (by dsimp only; ring)
  inv l a := (↑(hunit l.1 l.2 a).unit⁻¹ : R) ^ 2 * (-a)
  mul_inv l a := by
    have hu : (l.1 * a + 1) * (↑(hunit l.1 l.2 a).unit⁻¹ : R) = 1 := by
      have h := (hunit l.1 l.2 a).unit.mul_inv
      rwa [IsUnit.unit_spec] at h
    calc
      a + (l.1 * a + 1) ^ 2 * ((↑(hunit l.1 l.2 a).unit⁻¹ : R) ^ 2 * (-a))
        = a - ((l.1 * a + 1) * (↑(hunit l.1 l.2 a).unit⁻¹ : R)) ^ 2 * a := by ring
      _ = 0 := by rw [hu]; ring
  inv_mul l a := by
    set uinv : R := (↑(hunit l.1 l.2 a).unit⁻¹ : R)
    have hu : (l.1 * a + 1) * uinv = 1 := by
      have h := (hunit l.1 l.2 a).unit.mul_inv
      rwa [IsUnit.unit_spec] at h
    have hlin : l.1 * (l.1 * a + 1) * (uinv ^ 2 * (-a)) + 1 = uinv := by
      calc
        l.1 * (l.1 * a + 1) * (uinv ^ 2 * (-a)) + 1
          = -(l.1 * a) * ((l.1 * a + 1) * uinv) * uinv + 1 := by ring
        _ = -(l.1 * a) * uinv + (l.1 * a + 1) * uinv := by rw [hu]; ring
        _ = uinv := by ring
    change uinv ^ 2 * (-a) + (l.1 * (l.1 * a + 1) * (uinv ^ 2 * (-a)) + 1) ^ 2 * a = 0
    rw [hlin]
    ring

/-- Repaired Example 4.2 (`d-post-group-R`): dynamical post-group on a commutative ring `R` over
`S ⊆ R` with `·_l = +`, `a ▷_l b = (l * a + 1) ^ 2 * b`, and `φ(l, a) = l * (l * a + 1)`. -/
noncomputable def ringIdealDynPostGroup : DynPostGroup.{u} S where
  carrier := R
  phi l a := ⟨l.1 * (l.1 * a + 1), hclosed l.1 l.2 a⟩
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  rhdPerm := ringIdealRhdPerm R S hunit
  phi_one l := Subtype.ext (by dsimp only; ring)
  phi_subAdj l a b :=
    Subtype.ext (by change l.1 * (l.1 * (a + (l.1 * a + 1) ^ 2 * b) + 1) = _; ring)
  rhd_dotMul l a b c := by
    change (l.1 * a + 1) ^ 2 * (b + c) = (l.1 * a + 1) ^ 2 * b + (l.1 * a + 1) ^ 2 * c
    ring
  subAdj_rhd l a b c := by
    change (l.1 * (a + (l.1 * a + 1) ^ 2 * b) + 1) ^ 2 * c =
      (l.1 * a + 1) ^ 2 * ((l.1 * (l.1 * a + 1) * b + 1) ^ 2 * c)
    ring

/-- Repaired Section 5 real-line example (lines 1925–1928): dynamical skew brace on a commutative
ring `R` over `S ⊆ R` with `·_l = +` and `a ∘_l b = a + (l * a + 1) ^ 2 * b`. -/
noncomputable def ringIdealDynSkewBrace : DynSkewBrace.{u} S where
  carrier := R
  phi l a := ⟨l.1 * (l.1 * a + 1), hclosed l.1 l.2 a⟩
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  circMul l a b := a + (l.1 * a + 1) ^ 2 * b
  phi_circMul := (ringIdealDynGroup R S hclosed hunit).phi_mul
  circMul_assoc := (ringIdealDynGroup R S hclosed hunit).mul_assoc
  one_circMul := (ringIdealDynGroup R S hclosed hunit).one_mul
  circMul_one := (ringIdealDynGroup R S hclosed hunit).mul_one
  phi_one := (ringIdealDynGroup R S hclosed hunit).phi_one
  circInv := (ringIdealDynGroup R S hclosed hunit).inv
  circMul_circInv := (ringIdealDynGroup R S hclosed hunit).mul_inv
  circInv_circMul := (ringIdealDynGroup R S hclosed hunit).inv_mul
  skew_compat l a b c := by ring

/-- The sub-adjacent dynamical group of `ringIdealDynPostGroup` coincides with `ringIdealDynGroup`.
-/
theorem ringIdealDynPostGroup_subAdj_eq :
    (ringIdealDynPostGroup R S hclosed hunit).subAdjDynGroup =
      ringIdealDynGroup R S hclosed hunit := rfl

/-- The dynamical skew brace associated to `ringIdealDynPostGroup` coincides with
`ringIdealDynSkewBrace`. -/
theorem ringIdealDynPostGroup_toDynSkewBrace_eq :
    (ringIdealDynPostGroup R S hclosed hunit).toDynSkewBrace =
      ringIdealDynSkewBrace R S hclosed hunit :=
  DynSkewBrace.ext_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end RingIdealFamily

/-! ### Non-constant finite instantiation over `ZMod 8` and weak post-group over `ℝ` -/

/-- The nilpotent ideal `2ℤ/8ℤ = {0, 2, 4, 6}` inside `ZMod 8`. -/
def exZMod8Param : Set (ZMod 8) := {l : ZMod 8 | l = 0 ∨ l = 2 ∨ l = 4 ∨ l = 6}

/-- Closure of `exZMod8Param` under `l ↦ l * (l * a + 1)`. -/
theorem exZMod8Param_closed :
    ∀ l ∈ exZMod8Param, ∀ a : ZMod 8, l * (l * a + 1) ∈ exZMod8Param := by
  intro l hl a
  simp only [exZMod8Param, Set.mem_ofPred_eq] at hl ⊢
  rcases hl with rfl | rfl | rfl | rfl <;> fin_cases a <;> decide

/-- For every `l ∈ exZMod8Param` and `a : ZMod 8`, `l * a + 1` is a unit in `ZMod 8`. -/
theorem exZMod8Param_isUnit :
    ∀ l ∈ exZMod8Param, ∀ a : ZMod 8, IsUnit (l * a + 1) := by
  intro l hl a
  simp only [exZMod8Param, Set.mem_ofPred_eq] at hl
  have hsq : (l * a + 1) * (l * a + 1) = 1 := by
    rcases hl with rfl | rfl | rfl | rfl <;> fin_cases a <;> decide
  exact ⟨⟨l * a + 1, l * a + 1, hsq, hsq⟩, rfl⟩

/-- Non-constant dynamical post-group instantiation of the ring-ideal family on `ZMod 8` over
`2ℤ/8ℤ`. -/
noncomputable def exZMod8DynPostGroup : DynPostGroup exZMod8Param :=
  ringIdealDynPostGroup (ZMod 8) exZMod8Param exZMod8Param_closed exZMod8Param_isUnit

/-- Non-constant dynamical group instantiation of the ring-ideal family on `ZMod 8` over `2ℤ/8ℤ`. -/
noncomputable def exZMod8DynGroup : DynGroup exZMod8Param :=
  ringIdealDynGroup (ZMod 8) exZMod8Param exZMod8Param_closed exZMod8Param_isUnit

/-- Non-constant dynamical skew brace instantiation of the ring-ideal family on `ZMod 8` over
`2ℤ/8ℤ`. -/
noncomputable def exZMod8DynSkewBrace : DynSkewBrace exZMod8Param :=
  ringIdealDynSkewBrace (ZMod 8) exZMod8Param exZMod8Param_closed exZMod8Param_isUnit

/-- The `ZMod 8` ring-ideal dynamical group is genuinely non-constant: at `l = 2` and `a = 1`,
`φ(2, 1) = 2 * (2 * 1 + 1) = 6 ≠ 2`. -/
theorem exZMod8DynGroup_not_isConstant : ¬ exZMod8DynGroup.IsConstant := by
  intro hconst
  have h2 : (2 : ZMod 8) ∈ exZMod8Param := by simp [exZMod8Param]
  have h := congrArg Subtype.val (hconst ⟨2, h2⟩ (1 : ZMod 8))
  change (2 : ZMod 8) * (2 * 1 + 1) = 2 at h
  exact absurd h (by decide)

/-- Over `(ℝ, Λ = ℝ)`, the formulas of Examples 2.8 and 4.2 satisfy all axioms of a weak dynamical
post-group (associativity, unit, `phi_one`, `phi_subAdj`, `d-post-group1`, and `d-post-group2`),
yielding a sub-adjacent dynamical monoid even though inversion fails at `λ * a + 1 = 0`. -/
def exRealWeakDynPostGroup : WeakDynPostGroup ℝ where
  carrier := ℝ
  phi l a := l * (l * a + 1)
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  rhd l a b := (l * a + 1) ^ 2 * b
  phi_one l := by ring
  phi_subAdj l a b := by ring
  rhd_dotMul l a b c := by ring
  subAdj_rhd l a b c := by ring

/-- Left unit law for the sub-adjacent dynamical semigroup of `exRealWeakDynPostGroup`:
`0 ∘_λ a = a`. -/
theorem exRealWeakDynPostGroup_subAdj_one_mul (l a : ℝ) :
    exRealWeakDynPostGroup.subAdjDynSemigroup.mul l (0 : ℝ) a = a := by
  change 0 + (l * 0 + 1) ^ 2 * a = a
  ring

/-- Right unit law for the sub-adjacent dynamical semigroup of `exRealWeakDynPostGroup`:
`a ∘_λ 0 = a`. -/
theorem exRealWeakDynPostGroup_subAdj_mul_one (l a : ℝ) :
    exRealWeakDynPostGroup.subAdjDynSemigroup.mul l a (0 : ℝ) = a := by
  change a + (l * a + 1) ^ 2 * 0 = a
  ring

/-! ### Erratum 1 counterexamples (Examples 2.8, 4.2, and 5.8 over `ℝ`) -/

/-- Structure map `φ(λ, a) = λ * (λ * a + 1)` from Examples 2.8, 4.2, and 5.8 over `ℝ`. -/
def exRealPhi (l a : ℝ) : ℝ := l * (l * a + 1)

/-- Multiplication `a ∘_λ b = a + (λ * a + 1) ^ 2 * b` from Examples 2.8 and 5.8 over `ℝ`. -/
def exRealCircMul (l a b : ℝ) : ℝ := a + (l * a + 1) ^ 2 * b

/-- Post-group operation `a ▷_λ b = (λ * a + 1) ^ 2 * b` from Example 4.2 over `ℝ`. -/
def exRealRhd (l a b : ℝ) : ℝ := (l * a + 1) ^ 2 * b

/-- Erratum 1 (Example 2.8, `ex-d-group-R`): at `λ = 1` and `a = -1`, `a` admits no right inverse
with respect to `exRealCircMul`, since `(-1) ∘_1 b = -1 ≠ 0` for every `b : ℝ`. -/
theorem erratum_ex28_real_no_inv : ¬ ∃ b : ℝ, exRealCircMul 1 (-1) b = 0 := by
  rintro ⟨b, hb⟩
  norm_num [exRealCircMul] at hb

/-- Erratum 1 (Example 2.8, `ex-d-group-R`): `(ℝ, Λ = ℝ, exRealPhi, exRealCircMul, 0)` does not
satisfy the dynamical group axioms `IsDynGroupOps`. -/
theorem erratum_ex28_real_not_dynGroup : ¬ IsDynGroupOps exRealPhi exRealCircMul 0 := by
  intro h
  obtain ⟨b, hb, _⟩ := h.2.2.2.2.2 1 (-1)
  exact erratum_ex28_real_no_inv ⟨b, hb⟩

/-- Erratum 1 (Example 4.2, `d-post-group-R`): at `λ = 1` and `a = -1`, left multiplication
`L^{▷_1}_{-1} = exRealRhd 1 (-1)` is identically zero and therefore not bijective. -/
theorem erratum_ex42_real_rhd_not_bijective : ¬ Function.Bijective (exRealRhd 1 (-1)) := by
  intro hbij
  have h01 : exRealRhd 1 (-1) 0 = exRealRhd 1 (-1) 1 := by norm_num [exRealRhd]
  have h : (0 : ℝ) = 1 := hbij.1 h01
  norm_num at h

/-! ### Erratum 6 counterexamples (Definition 4.1 missing `phi_one` and `phi_subAdj`) -/

/-- Literal printed Definition 4.1 (`d-skew-brace`, lines 1356–1376): a dynamical set with a
constant dynamical group `(·_λ)` and permutation-valued `L^{▷_λ}_a` satisfying only
`d-post-group1` and `d-post-group2`, without `phi_one` or `phi_subAdj`. -/
@[ext]
structure UnrepairedDynPostGroup (Λ : Type w) : Type (max u w + 1) extends DynSet.{u} Λ where
  /-- The constant dynamical group multiplication `·_λ : G × G → G`. -/
  dotMul : Λ → carrier → carrier → carrier
  /-- Associativity of `·_λ` for each `λ ∈ Λ`. -/
  dotMul_assoc : ∀ (l : Λ) (a b c : carrier),
    dotMul l a (dotMul l b c) = dotMul l (dotMul l a b) c
  /-- The shared unit element `e_G` for `{·_λ}`. -/
  one : carrier
  /-- Left unit law for `·_λ`. -/
  one_dotMul : ∀ (l : Λ) (a : carrier), dotMul l one a = a
  /-- Right unit law for `·_λ`. -/
  dotMul_one : ∀ (l : Λ) (a : carrier), dotMul l a one = a
  /-- The family of inverses `a ↦ a^λ` for `{·_λ}`. -/
  dotInv : Λ → carrier → carrier
  /-- Right inverse law for `·_λ`. -/
  dotMul_dotInv : ∀ (l : Λ) (a : carrier), dotMul l a (dotInv l a) = one
  /-- Left inverse law for `·_λ`. -/
  dotInv_dotMul : ∀ (l : Λ) (a : carrier), dotMul l (dotInv l a) a = one
  /-- The permutation-valued left multiplication `L^{▷_λ}_a ∈ Perm(G)`. -/
  rhdPerm : Λ → carrier → Equiv.Perm carrier
  /-- First post-group compatibility condition (`d-post-group1`). -/
  rhd_dotMul : ∀ (l : Λ) (a b c : carrier),
    rhdPerm l a (dotMul (phi l a) b c) = dotMul l (rhdPerm l a b) (rhdPerm l a c)
  /-- Second post-group compatibility condition (`d-post-group2`). -/
  subAdj_rhd : ∀ (l : Λ) (a b c : carrier),
    rhdPerm l (dotMul l a (rhdPerm l a b)) c = rhdPerm l a (rhdPerm (phi l a) b c)

/-- Erratum 6 counterexample 1: an inhabitant of the literal printed Definition 4.1 on `ZMod 3`
over `Bool` with `φ(_, _) = false`, `L^{▷_false}_a = id`, and `L^{▷_true}_a = neg`, violating
`phi_one` and Lemma 4.4 (`e_G ▷_λ a = a`). -/
def erratumDef41NoPhiOne : UnrepairedDynPostGroup Bool where
  carrier := ZMod 3
  phi _ _ := false
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  rhdPerm
    | false, _ => 1
    | true, _ => Equiv.neg (ZMod 3)
  rhd_dotMul l a b c := by
    cases l
    · rfl
    · exact neg_add b c
  subAdj_rhd l a b c := by
    cases l <;> rfl

/-- Erratum 6 (Lemma 4.4 fails under the literal printed Definition 4.1): in `erratumDef41NoPhiOne`,
`0 ▷_true 1 = -1 ≠ 1`. -/
theorem erratum_def41_lemma44_fails :
    erratumDef41NoPhiOne.rhdPerm true (0 : ZMod 3) (1 : ZMod 3) ≠ (1 : ZMod 3) := by
  dsimp only [erratumDef41NoPhiOne]
  decide

/-- Erratum 6 counterexample 2: an inhabitant of the literal printed Definition 4.1 on `ZMod 2`
over `Bool` with `φ(l, a) = if a = 0 then l else true` and `L^{▷_l}_a = id`, which satisfies
`phi_one` yet violates `phi_subAdj` and Theorem 4.6 (`sub-adj-d-group`). -/
def erratumDef41NoPhiSubAdj : UnrepairedDynPostGroup Bool where
  carrier := ZMod 2
  phi l a := if a = 0 then l else true
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  rhdPerm _ _ := 1
  rhd_dotMul _ _ _ _ := rfl
  subAdj_rhd _ _ _ _ := rfl

/-- `erratumDef41NoPhiSubAdj` satisfies the unit compatibility axiom `phi_one`. -/
theorem erratumDef41NoPhiSubAdj_phi_one :
    ∀ l : Bool, erratumDef41NoPhiSubAdj.phi l (0 : ZMod 2) = l := by
  intro l
  simp [erratumDef41NoPhiSubAdj]

/-- Erratum 6 (Theorem 4.6 `sub-adj-d-group` fails under the literal printed Definition 4.1 even
with `phi_one`): at `l = false`, `a = 1`, `b = 1`, `φ(false, 1 + 1) = false ≠ true = φ(φ(false, 1),
1)`, so the sub-adjacent operation does not form a dynamical group. -/
theorem erratum_def41_thm46_fails :
    ¬ IsDynGroupOps erratumDef41NoPhiSubAdj.phi
      (fun l a b ↦ erratumDef41NoPhiSubAdj.dotMul l a (erratumDef41NoPhiSubAdj.rhdPerm l a b))
      erratumDef41NoPhiSubAdj.one := by
  intro h
  have hm := h.1 false (1 : ZMod 2) (1 : ZMod 2)
  dsimp only [erratumDef41NoPhiSubAdj] at hm
  exact absurd hm (by decide)

end Papers.arxiv_2509_21708
