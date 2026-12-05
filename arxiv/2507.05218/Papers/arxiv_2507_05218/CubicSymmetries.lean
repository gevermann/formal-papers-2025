module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Octahedral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cubic Symmetries and Basic Octahedral Generators

This module formalizes the 3D octahedral symmetry group `O_h`, its isomorphism with `S_4 × ℤ_2`,
its orthogonal volume-preserving spatial action on `ℝ³`, and its generation by the four basic
transformation subgroups `T₁`–`T₄` from Moreno Pintore and Bruno Després, *A 3D Machine Learning
based Volume Of Fluid scheme without explicit interface reconstruction* (`arXiv:2507.05218v1`).
All declarations are verified under standard Lean axioms.

## Main declarations

- `CubeSymmetry`: octahedral symmetry group `O_h` of order `48`, realized as the canonical signed
  permutation group `EuclideanGeometry.SignedPerm 3`, with `card_cubeSymmetry`,
  `card_nontrivial_cubeSymmetry`, `unitsIntMulEquivZMod2`, and isomorphism
  `cubeSymmetryMulEquivPermFourProdZModTwo` (`O_h ≃* S_4 × ℤ_2`).
- Faithful norm-, cube-, and volume-preserving orthogonal action on `Fin 3 → ℝ`
  (`instMulActionCubeSymmetryR3`, `instFaithfulSMulCubeSymmetryR3`, `toLinearEquiv`,
  `toLinearMapHom`, `sum_sq_smul`, `smul_mem_cube_iff`, `smul_cube_eq`, `abs_det_toLinearEquiv`,
  `volume_smul_set`).
- Basic transformations `cyclicPerm3`, `rotCyclicAxes` (`T₁`), `reflX` (`T₂`), `rotXPiHalf`
  (`T₃`), `reflY` (`T₄`), `reflZ`, identity `reflZ_eq_rotXPi_mul_reflY`, element orders
  (`orderOf_rotCyclicAxes`, `orderOf_reflX`, `orderOf_rotXPiHalf`, `orderOf_reflY`), subgroups
  `cyclicAxisSubgroup` (order 3), `reflXSubgroup` (order 2), `rotXSubgroup` (order 4),
  `reflYSubgroup` (order 2), structural decomposition lemmas `perm_fin3_cases` and
  `cubeSymmetry_signs_eq_prod`, and generation theorem `closure_basicCubeTransformations_eq_top`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`, Section 3.1):

- `\label{sec:symms}`: `CubeSymmetry`, `card_cubeSymmetry`, `card_nontrivial_cubeSymmetry`,
  `diagPermHom`, `detSignHom`, `detParityHom`, `cubeSymmetryMulEquivPermFourProdZModTwo`,
  `rotCyclicAxes`, `reflX`, `rotXPiHalf`, `reflY`, `reflZ_eq_rotXPi_mul_reflY`,
  `cyclicAxisSubgroup`, `reflXSubgroup`, `rotXSubgroup`, `reflYSubgroup`,
  `card_cyclicAxisSubgroup`, `card_reflXSubgroup`, `card_rotXSubgroup`, `card_reflYSubgroup`,
  `closure_basicCubeTransformations_eq_top`.
-/

public section

namespace Papers.arxiv_2507_05218

open EuclideanGeometry
open scoped Pointwise

/-! ### The Octahedral Group `O_h` and Isomorphism `O_h ≃* S_4 × ℤ_2` -/

section OctahedralGroup

/-- Elements of the 3D octahedral cubic symmetry group `O_h`, realized as the canonical
signed-permutation group `EuclideanGeometry.SignedPerm 3`. -/
abbrev CubeSymmetry : Type := EuclideanGeometry.SignedPerm 3

/-- The octahedral symmetry group `CubeSymmetry` has order `48`. -/
theorem card_cubeSymmetry : Fintype.card CubeSymmetry = 48 := SignedPerm.card_signedPerm_three

/-- A cube has `47` nontrivial symmetries besides the identity. -/
theorem card_nontrivial_cubeSymmetry : (Finset.univ.erase (1 : CubeSymmetry)).card = 47 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_cubeSymmetry]

private def actBoolVertex (g : CubeSymmetry) (v : Fin 3 → Bool) : Fin 3 → Bool :=
  fun d ↦ Bool.xor (g.signs d) (v (g.perm.symm d))
private def canonDiag (v : Fin 3 → Bool) : Bool × Bool :=
  (Bool.xor (v 0) (v 1), Bool.xor (v 0) (v 2))
private def diagRep (p : Bool × Bool) : Fin 3 → Bool := ![false, p.1, p.2]

private lemma actBoolVertex_not (g : CubeSymmetry) (v : Fin 3 → Bool) :
    actBoolVertex g (fun d ↦ !(v d)) = fun d ↦ !(actBoolVertex g v d) := by
  ext d; dsimp only [actBoolVertex]; cases g.signs d <;> cases v (g.perm.symm d) <;> rfl

private lemma canonDiag_not (v : Fin 3 → Bool) : canonDiag (fun d ↦ !(v d)) = canonDiag v := by
  ext <;> dsimp only [canonDiag] <;> cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

private lemma canonDiag_actBoolVertex_diagRep (g : CubeSymmetry) (v : Fin 3 → Bool) :
    canonDiag (actBoolVertex g (diagRep (canonDiag v))) = canonDiag (actBoolVertex g v) := by
  have hrep : diagRep (canonDiag v) = v ∨ diagRep (canonDiag v) = fun d ↦ !(v d) := by
    cases hv0 : v 0
    · left; ext d; fin_cases d <;> simp [diagRep, canonDiag, hv0]
    · right; ext d; fin_cases d <;> simp [diagRep, canonDiag, hv0]
  rcases hrep with h | h; · rw [h]
  · rw [h, actBoolVertex_not, canonDiag_not]

private def boolProdBoolEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun p := ⟨2 * p.1.toNat + p.2.toNat, by cases p.1 <;> cases p.2 <;> decide⟩
  invFun k := (decide (k.val / 2 = 1), decide (k.val % 2 = 1))
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def actSpaceDiag (g : CubeSymmetry) (k : Fin 4) : Fin 4 :=
  boolProdBoolEquivFin4 (canonDiag (actBoolVertex g (diagRep (boolProdBoolEquivFin4.symm k))))
private lemma actSpaceDiag_one (k : Fin 4) : actSpaceDiag 1 k = k := by
  simp [actSpaceDiag, actBoolVertex, canonDiag, diagRep,
    show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl]

private lemma actSpaceDiag_mul (g₁ g₂ : CubeSymmetry) (k : Fin 4) :
    actSpaceDiag (g₁ * g₂) k = actSpaceDiag g₁ (actSpaceDiag g₂ k) := by
  have hmul : ∀ v : Fin 3 → Bool,
      actBoolVertex (g₁ * g₂) v = actBoolVertex g₁ (actBoolVertex g₂ v) := fun v ↦ by
    ext d
    change Bool.xor (Bool.xor (g₁.signs d) (g₂.signs (g₁.perm.symm d)))
        (v ((g₁.perm * g₂.perm).symm d)) =
      Bool.xor (g₁.signs d) (Bool.xor (g₂.signs (g₁.perm.symm d))
        (v (g₂.perm.symm (g₁.perm.symm d))))
    rw [show (g₁.perm * g₂.perm).symm = g₂.perm.symm * g₁.perm.symm from rfl,
      Equiv.Perm.mul_apply, Bool.xor_assoc]
  simp only [actSpaceDiag, hmul, Equiv.symm_apply_apply]
  exact congrArg boolProdBoolEquivFin4 (canonDiag_actBoolVertex_diagRep g₁ _).symm

/-- Group homomorphism `CubeSymmetry →* Equiv.Perm (Fin 4)` induced by the action of `O_h` on the
4 space diagonals of the cube. -/
def diagPermHom : CubeSymmetry →* Equiv.Perm (Fin 4) where
  toFun g :=
    { toFun := actSpaceDiag g
      invFun := actSpaceDiag g⁻¹
      left_inv k := by rw [← actSpaceDiag_mul, inv_mul_cancel, actSpaceDiag_one]
      right_inv k := by rw [← actSpaceDiag_mul, mul_inv_cancel, actSpaceDiag_one] }
  map_one' := by apply Equiv.ext; intro k; exact actSpaceDiag_one k
  map_mul' g₁ g₂ := by apply Equiv.ext; intro k; exact actSpaceDiag_mul g₁ g₂ k

/-- Sign determinant homomorphism `CubeSymmetry →* ℤˣ` via `SignedPerm.detSign`. -/
def detSignHom : CubeSymmetry →* ℤˣ where
  toFun := SignedPerm.detSign
  map_one' := SignedPerm.detSign_one
  map_mul' := SignedPerm.detSign_mul

@[simp] lemma detSignHom_apply (g : CubeSymmetry) : detSignHom g = g.detSign := by rfl

/-- Canonical multiplicative isomorphism `ℤˣ ≃* Multiplicative (ZMod 2)` (`1 ↦ 0`, `-1 ↦ 1`). -/
def unitsIntMulEquivZMod2 : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  invFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv x := by
    have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      match Multiplicative.toAdd x with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
    rcases hx with hx | hx
    · simp only [hx, ↓reduceIte]; exact Multiplicative.toAdd.injective (by simp [hx])
    · have hne : Multiplicative.toAdd x ≠ 0 := by rw [hx]; decide
      simp only [hne, ↓reduceIte]; exact Multiplicative.toAdd.injective (by simp [hx])
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      try (simp; done)
    apply Multiplicative.toAdd.injective
    change (if (-1 : ℤˣ) * (-1 : ℤˣ) = 1 then (0 : ZMod 2) else 1) = 1 + 1; decide

/-- Parity homomorphism `CubeSymmetry →* Multiplicative (ZMod 2)` tracking improper vs. proper
orthogonal symmetries (`det = -1` vs. `det = +1`). -/
def detParityHom : CubeSymmetry →* Multiplicative (ZMod 2) :=
  unitsIntMulEquivZMod2.toMonoidHom.comp detSignHom

@[simp] lemma detParityHom_apply (g : CubeSymmetry) :
    detParityHom g = unitsIntMulEquivZMod2 g.detSign := by rfl

private lemma perm_fix_of_diag_eq {π : Equiv.Perm (Fin 3)} (j k : Fin 3) (hjk : j ≠ 0)
    (hk0 : k ≠ 0) (hjk' : j ≠ k) (heq : (π.symm 0 = k) ↔ (π.symm j = k)) : π k = k := by
  have hiff : (0 : Fin 3) = π k ↔ j = π k := by simpa [Equiv.symm_apply_eq] using heq
  by_contra hne
  have h3 : ∀ x y z : Fin 3, y ≠ 0 → z ≠ 0 → y ≠ z → x ≠ 0 → x ≠ y → x ≠ z → False := by decide
  exact h3 (π k) j k hjk hk0 hjk' (fun h0 ↦ hjk ((hiff.mp h0.symm).trans h0))
    (fun hj ↦ hjk (hj.symm.trans (hiff.mpr hj.symm).symm)) hne

private lemma eq_one_of_diagPermHom_eq_one_of_detParityHom_eq_one {g : CubeSymmetry}
    (hdiag : diagPermHom g = 1) (hdet : detParityHom g = 1) : g = 1 := by
  have hcanon : ∀ p : Bool × Bool, canonDiag (actBoolVertex g (diagRep p)) = p := fun p ↦ by
    have hk := congrArg (fun π ↦ π (boolProdBoolEquivFin4 p)) hdiag
    change actSpaceDiag g (boolProdBoolEquivFin4 p) = boolProdBoolEquivFin4 p at hk
    simp only [actSpaceDiag, Equiv.symm_apply_apply] at hk
    exact boolProdBoolEquivFin4.injective hk
  have h00 := hcanon (false, false)
  have hrep00 : diagRep (false, false) = fun _ ↦ false := by ext d; fin_cases d <;> rfl
  rw [hrep00] at h00
  simp only [canonDiag, actBoolVertex, Bool.xor_false, Prod.mk.injEq] at h00
  have hf1 : g.signs 1 = g.signs 0 := by cases h0 : g.signs 0 <;> cases h1 : g.signs 1 <;> simp_all
  have hf2 : g.signs 2 = g.signs 0 := by cases h0 : g.signs 0 <;> cases h2 : g.signs 2 <;> simp_all
  have h01 := congrArg Prod.fst (hcanon (false, true))
  simp only [canonDiag, actBoolVertex, hf1] at h01
  have h01_eq : diagRep (false, true) (g.perm.symm 0) = diagRep (false, true) (g.perm.symm 1) := by
    cases h0 : g.signs 0 <;> cases ha : diagRep (false, true) (g.perm.symm 0) <;>
      cases hb : diagRep (false, true) (g.perm.symm 1) <;> rw [h0, ha, hb] at h01 <;>
      exact absurd h01 (by decide)
  have hrep01 : ∀ d : Fin 3, diagRep (false, true) d = true ↔ d = 2 :=
    fun d ↦ by fin_cases d <;> simp [diagRep]
  have hp2 : g.perm 2 = 2 := perm_fix_of_diag_eq 1 2 (by decide) (by decide) (by decide)
    (by rw [← hrep01 (g.perm.symm 0), ← hrep01 (g.perm.symm 1), h01_eq])
  have h10 := congrArg Prod.snd (hcanon (true, false))
  simp only [canonDiag, actBoolVertex, hf2] at h10
  have h10_eq : diagRep (true, false) (g.perm.symm 0) = diagRep (true, false) (g.perm.symm 2) := by
    cases h0 : g.signs 0 <;> cases ha : diagRep (true, false) (g.perm.symm 0) <;>
      cases hb : diagRep (true, false) (g.perm.symm 2) <;> rw [h0, ha, hb] at h10 <;>
      exact absurd h10 (by decide)
  have hrep10 : ∀ d : Fin 3, diagRep (true, false) d = true ↔ d = 1 :=
    fun d ↦ by fin_cases d <;> simp [diagRep]
  have hp1 : g.perm 1 = 1 := perm_fix_of_diag_eq 2 1 (by decide) (by decide) (by decide)
    (by rw [← hrep10 (g.perm.symm 0), ← hrep10 (g.perm.symm 2), h10_eq])
  have hp : g.perm = 1 := by
    apply Equiv.ext; intro d; fin_cases d
    · match hg : g.perm 0 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact absurd (g.perm.injective (hg.trans hp1.symm)) (by decide)
      | ⟨2, _⟩ => exact absurd (g.perm.injective (hg.trans hp2.symm)) (by decide)
    · exact hp1
    · exact hp2
  have hdet1 : g.detSign = 1 :=
    unitsIntMulEquivZMod2.injective (by simpa [detParityHom] using hdet)
  have hf0 : g.signs 0 = false := by
    cases h0 : g.signs 0
    · rfl
    · have hg : g = SignedPerm.coordFlip 0 * SignedPerm.coordFlip 1 * SignedPerm.coordFlip 2 := by
        apply SignedPerm.ext; · simp [hp]
        · funext d; fin_cases d <;>
            simp [hf1, hf2, h0, show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl]
      rw [hg, SignedPerm.detSign_mul, SignedPerm.detSign_mul, SignedPerm.detSign_coordFlip,
        SignedPerm.detSign_coordFlip, SignedPerm.detSign_coordFlip] at hdet1
      exact absurd hdet1 (by decide)
  exact SignedPerm.ext hp (by funext d; fin_cases d <;> simp [hf0, hf1, hf2])

/-- Group isomorphism `CubeSymmetry ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2)` identifying
the octahedral group `O_h` with `S_4 × ℤ_2`. -/
noncomputable def cubeSymmetryMulEquivPermFourProdZModTwo :
    CubeSymmetry ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) :=
  let φ : CubeSymmetry →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) :=
    diagPermHom.prod detParityHom
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro g hg
    exact eq_one_of_diagPermHom_eq_one_of_detParityHom_eq_one
      (congrArg Prod.fst hg) (congrArg Prod.snd hg)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨hinj, ?_⟩
    rw [card_cubeSymmetry, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_eq.mpr ⟨Multiplicative.toAdd⟩, ZMod.card]; norm_num
  MulEquiv.ofBijective φ hbij

@[simp] lemma cubeSymmetryMulEquivPermFourProdZModTwo_apply (g : CubeSymmetry) :
    cubeSymmetryMulEquivPermFourProdZModTwo g = (diagPermHom g, detParityHom g) := by rfl

end OctahedralGroup

/-! ### Orthogonal Action on `ℝ³` and Volume Preservation -/

section SpatialAction

/-- Left group action of `CubeSymmetry` on `Fin 3 → ℝ` by signed coordinate permutations. -/
scoped instance instMulActionCubeSymmetryR3 : MulAction CubeSymmetry (Fin 3 → ℝ) where
  smul g x d := (if g.signs d then (-1 : ℝ) else 1) * x (g.perm⁻¹ d)
  one_smul x := by
    ext d; change (if false then (-1 : ℝ) else 1) * x ((1 : Equiv.Perm (Fin 3))⁻¹ d) = x d
    have h1 : (1 : Equiv.Perm (Fin 3))⁻¹ d = d := by rw [inv_one]; rfl
    rw [h1]; simp
  mul_smul g₁ g₂ x := by
    ext d
    change (if Bool.xor (g₁.signs d) (g₂.signs (g₁.perm.symm d)) then (-1 : ℝ) else 1) *
        x ((g₁.perm * g₂.perm)⁻¹ d) =
      (if g₁.signs d then (-1 : ℝ) else 1) *
        ((if g₂.signs (g₁.perm⁻¹ d) then (-1 : ℝ) else 1) * x (g₂.perm⁻¹ (g₁.perm⁻¹ d)))
    have hp : (g₁.perm * g₂.perm)⁻¹ d = g₂.perm⁻¹ (g₁.perm⁻¹ d) := by rw [mul_inv_rev]; rfl
    have hsymm : g₁.perm.symm d = g₁.perm⁻¹ d := rfl
    rw [hp, hsymm]; cases g₁.signs d <;> cases g₂.signs (g₁.perm⁻¹ d) <;> simp

@[scoped simp] lemma smul_R3_apply (g : CubeSymmetry) (x : Fin 3 → ℝ) (d : Fin 3) :
    (g • x) d = (if g.signs d then (-1 : ℝ) else 1) * x (g.perm⁻¹ d) := by rfl

/-- The action of `CubeSymmetry` on `Fin 3 → ℝ` is faithful. -/
scoped instance instFaithfulSMulCubeSymmetryR3 : FaithfulSMul CubeSymmetry (Fin 3 → ℝ) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    apply SignedPerm.toLinearIsometryEquiv_injective; ext v d; exact congrFun (h v.ofLp) d

/-- Linear equivalence on `Fin 3 → ℝ` associated with `g : CubeSymmetry`. -/
noncomputable def toLinearEquiv (g : CubeSymmetry) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv x := inv_smul_smul g x
  right_inv x := smul_inv_smul g x
  map_add' x y := by ext d; simp [mul_add]
  map_smul' c x := by ext d; simp [mul_left_comm]

@[simp] lemma toLinearEquiv_apply (g : CubeSymmetry) (x : Fin 3 → ℝ) :
    toLinearEquiv g x = g • x := by rfl
@[simp] lemma toLinearEquiv_symm_apply (g : CubeSymmetry) (x : Fin 3 → ℝ) :
    (toLinearEquiv g).symm x = g⁻¹ • x := by rfl

/-- Multiplicative homomorphism `CubeSymmetry →* ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))`. -/
noncomputable def toLinearMapHom : CubeSymmetry →* ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) where
  toFun g := (toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
  map_one' := by apply LinearMap.ext; intro x; funext d; simp
  map_mul' g₁ g₂ := by apply LinearMap.ext; intro x; exact mul_smul g₁ g₂ x

@[simp] lemma toLinearMapHom_apply (g : CubeSymmetry) :
    toLinearMapHom g = (toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by rfl

/-- Every cubic symmetry preserves the squared Euclidean norm on `Fin 3 → ℝ`. -/
theorem sum_sq_smul (g : CubeSymmetry) (x : Fin 3 → ℝ) :
    ∑ d : Fin 3, (g • x) d ^ 2 = ∑ d : Fin 3, x d ^ 2 := by
  have hsq : ∀ d : Fin 3, (g • x) d ^ 2 = x (g.perm⁻¹ d) ^ 2 := fun d ↦ by
    simp only [smul_R3_apply, mul_pow]; cases g.signs d <;> simp
  simp_rw [hsq]; exact Fintype.sum_equiv g.perm.symm _ _ fun _ ↦ rfl

/-- Every cubic symmetry maps the cube `[-R, R]³` onto itself. -/
theorem smul_mem_cube_iff (g : CubeSymmetry) (R : ℝ) (x : Fin 3 → ℝ) :
    (g • x) ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-R) R) ↔
      x ∈ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-R) R) := by
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, smul_R3_apply]
  have habs : ∀ d : Fin 3,
      (-R ≤ (if g.signs d then (-1 : ℝ) else 1) * x (g.perm⁻¹ d) ∧
        (if g.signs d then (-1 : ℝ) else 1) * x (g.perm⁻¹ d) ≤ R) ↔
      (-R ≤ x (g.perm⁻¹ d) ∧ x (g.perm⁻¹ d) ≤ R) := fun d ↦ by
    cases g.signs d; · simp
    · simp only [↓reduceIte, neg_mul, one_mul, neg_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp_rw [habs]; exact ⟨fun h d ↦ by simpa using h (g.perm d), fun h d ↦ h (g.perm⁻¹ d)⟩

/-- Every cubic symmetry preserves the cube `[-R, R]³` as a set. -/
theorem smul_cube_eq (g : CubeSymmetry) (R : ℝ) :
    g • Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-R) R) =
      Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-R) R) := by
  ext y; rw [Set.mem_smul_set_iff_inv_smul_mem]; simpa using smul_mem_cube_iff g⁻¹ R y

/-- The linear transformation associated with any `g : CubeSymmetry` has determinant `± 1`. -/
theorem abs_det_toLinearEquiv (g : CubeSymmetry) :
    |LinearMap.det (toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| = 1 := by
  have hpow48 : g ^ 48 = 1 := by rw [← card_cubeSymmetry]; exact pow_card_eq_one
  have hdet48 : (LinearMap.det (toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) ^ 48 = 1 := by
    change (LinearMap.det (toLinearMapHom g)) ^ 48 = 1
    rw [← map_pow, ← map_pow, hpow48, map_one, map_one]
  have habs48 : |LinearMap.det (toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| ^ 48 = 1 := by
    rw [← abs_pow, hdet48, abs_one]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by decide)).mp habs48

/-- Every cubic symmetry preserves Lebesgue volume on `Fin 3 → ℝ`. -/
theorem volume_smul_set (g : CubeSymmetry) (s : Set (Fin 3 → ℝ)) :
    MeasureTheory.volume (g • s) = MeasureTheory.volume s := by
  change MeasureTheory.volume ((toLinearEquiv g : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) '' s) =
    MeasureTheory.volume s
  rw [MeasureTheory.Measure.addHaar_image_linearMap, abs_det_toLinearEquiv g]; simp

end SpatialAction

/-! ### Basic Transformations `T₁`–`T₄` and Generation of `O_h` -/

section BasicTransformations

/-- Cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` of the three Cartesian coordinate axes. -/
def cyclicPerm3 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] lemma cyclicPerm3_zero : cyclicPerm3 0 = 1 := by rfl
@[simp] lemma cyclicPerm3_one : cyclicPerm3 1 = 2 := by rfl
@[simp] lemma cyclicPerm3_two : cyclicPerm3 2 = 0 := by rfl
@[simp] lemma cyclicPerm3_symm_zero : cyclicPerm3.symm 0 = 2 := by rfl
@[simp] lemma cyclicPerm3_symm_one : cyclicPerm3.symm 1 = 0 := by rfl
@[simp] lemma cyclicPerm3_symm_two : cyclicPerm3.symm 2 = 1 := by rfl

/-- Generator of `T₁`: cyclic axis rotation reordering `(x, y, z) ↦ (z, x, y)`. -/
def rotCyclicAxes : CubeSymmetry := SignedPerm.ofPerm cyclicPerm3
/-- Generator of `T₂`: reflection across the plane `x = 0` orthogonal to the first axis. -/
def reflX : CubeSymmetry := SignedPerm.coordFlip 0
/-- Generator of `T₃`: rotation by `π/2` around the first (`x`) axis, `(x, y, z) ↦ (x, -z, y)`. -/
def rotXPiHalf : CubeSymmetry := ⟨Equiv.swap 1 2, fun i ↦ decide (i = 1)⟩
/-- Generator of `T₄`: reflection across the plane `y = 0` orthogonal to the second axis. -/
def reflY : CubeSymmetry := SignedPerm.coordFlip 1
/-- Reflection across the plane `z = 0` orthogonal to the third axis. -/
def reflZ : CubeSymmetry := SignedPerm.coordFlip 2

lemma rotCyclicAxes_def : rotCyclicAxes = SignedPerm.ofPerm cyclicPerm3 := by rfl
lemma reflX_def : reflX = SignedPerm.coordFlip 0 := by rfl
lemma rotXPiHalf_def : rotXPiHalf = ⟨Equiv.swap 1 2, fun i ↦ decide (i = 1)⟩ := by rfl
lemma reflY_def : reflY = SignedPerm.coordFlip 1 := by rfl
lemma reflZ_def : reflZ = SignedPerm.coordFlip 2 := by rfl

@[simp] lemma rotCyclicAxes_perm : rotCyclicAxes.perm = cyclicPerm3 := by rfl
@[simp] lemma rotCyclicAxes_signs (d : Fin 3) : rotCyclicAxes.signs d = false := by rfl
@[simp] lemma reflX_perm : reflX.perm = 1 := by rfl
@[simp] lemma reflX_signs (d : Fin 3) : reflX.signs d = decide (d = 0) := by rfl
@[simp] lemma rotXPiHalf_perm : rotXPiHalf.perm = Equiv.swap 1 2 := by rfl
@[simp] lemma rotXPiHalf_signs (d : Fin 3) : rotXPiHalf.signs d = decide (d = 1) := by rfl
@[simp] lemma reflY_perm : reflY.perm = 1 := by rfl
@[simp] lemma reflY_signs (d : Fin 3) : reflY.signs d = decide (d = 1) := by rfl
@[simp] lemma reflZ_perm : reflZ.perm = 1 := by rfl
@[simp] lemma reflZ_signs (d : Fin 3) : reflZ.signs d = decide (d = 2) := by rfl

private lemma swap12_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

/-- The quarter-turn `rotXPiHalf` around the first axis fixes coordinate index `0` without sign
flip. -/
lemma rotXPiHalf_perm_zero : rotXPiHalf.perm 0 = 0 := swap12_zero
lemma rotXPiHalf_signs_zero : rotXPiHalf.signs 0 = false := by rfl

/-- The cyclic axis rotation `rotCyclicAxes` has cube equal to `1`. -/
theorem rotCyclicAxes_cubed : rotCyclicAxes ^ 3 = 1 := by
  rw [pow_succ, pow_two]; apply SignedPerm.ext
  · apply Equiv.ext; intro i; fin_cases i <;> simp [Equiv.Perm.mul_def]
  · funext i; simp

/-- The reflection `reflX` is an involution (`reflX ^ 2 = 1`). -/
theorem reflX_sq : reflX ^ 2 = 1 := by rw [sq, reflX_def, SignedPerm.coordFlip_mul_self]

/-- The quarter-turn `rotXPiHalf` around the first axis has fourth power equal to `1`. -/
theorem rotXPiHalf_pow_four : rotXPiHalf ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]; apply SignedPerm.ext
  · apply Equiv.ext; intro i; fin_cases i <;> simp [Equiv.Perm.mul_def]
  · funext i; fin_cases i <;> simp [Equiv.Perm.mul_def, swap12_zero]

/-- The reflection `reflY` is an involution (`reflY ^ 2 = 1`). -/
theorem reflY_sq : reflY ^ 2 = 1 := by rw [sq, reflY_def, SignedPerm.coordFlip_mul_self]

/-- `rotCyclicAxes` has group order `3`. -/
theorem orderOf_rotCyclicAxes : orderOf rotCyclicAxes = 3 :=
  orderOf_eq_prime rotCyclicAxes_cubed fun h ↦ by have h0 := congrArg (·.perm 0) h; simp at h0

/-- `reflX` has group order `2`. -/
theorem orderOf_reflX : orderOf reflX = 2 :=
  orderOf_eq_prime reflX_sq fun h ↦ by have h0 := congrArg (·.signs 0) h; simp at h0

/-- `reflY` has group order `2`. -/
theorem orderOf_reflY : orderOf reflY = 2 :=
  orderOf_eq_prime reflY_sq fun h ↦ by have h1 := congrArg (·.signs 1) h; simp at h1

/-- `rotXPiHalf` has group order `4`. -/
theorem orderOf_rotXPiHalf : orderOf rotXPiHalf = 4 := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one rotXPiHalf_pow_four)
  have hdvd := orderOf_dvd_of_pow_eq_one rotXPiHalf_pow_four
  have hne1 : orderOf rotXPiHalf ≠ 1 := fun h1 ↦ by
    have h12 := congrArg (·.perm 1) (orderOf_eq_one_iff.mp h1); simp at h12
  have hne2 : orderOf rotXPiHalf ≠ 2 := fun h2 ↦ by
    have hf2 := congrArg (·.signs 2) (h2 ▸ pow_orderOf_eq_one rotXPiHalf)
    rw [sq] at hf2; simp at hf2
  have hle : orderOf rotXPiHalf ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf rotXPiHalf := orderOf_pos rotXPiHalf
  interval_cases h : orderOf rotXPiHalf <;> simp_all

/-- Reflection around the third (`z`) axis equals `rotXPiHalf ^ 2 * reflY`. -/
theorem reflZ_eq_rotXPi_mul_reflY : reflZ = rotXPiHalf ^ 2 * reflY := by
  rw [sq]; apply SignedPerm.ext
  · apply Equiv.ext; intro i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp [swap12_zero, show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl]

/-- Basic symmetry subgroup `T₁` of cyclic axis reorderings (order `3`, `1 + 2` elements). -/
def cyclicAxisSubgroup : Subgroup CubeSymmetry := Subgroup.zpowers rotCyclicAxes
/-- Basic symmetry subgroup `T₂` of reflection orthogonal to the first (`x`) axis (order `2`). -/
def reflXSubgroup : Subgroup CubeSymmetry := Subgroup.zpowers reflX
/-- Basic symmetry subgroup `T₃` of `π/2`-multiple rotations around the first (`x`) axis
(order `4`, `1 + 3` elements). -/
def rotXSubgroup : Subgroup CubeSymmetry := Subgroup.zpowers rotXPiHalf
/-- Basic symmetry subgroup `T₄` of reflection orthogonal to the second (`y`) axis (order `2`). -/
def reflYSubgroup : Subgroup CubeSymmetry := Subgroup.zpowers reflY

lemma cyclicAxisSubgroup_def : cyclicAxisSubgroup = Subgroup.zpowers rotCyclicAxes := by rfl
lemma reflXSubgroup_def : reflXSubgroup = Subgroup.zpowers reflX := by rfl
lemma rotXSubgroup_def : rotXSubgroup = Subgroup.zpowers rotXPiHalf := by rfl
lemma reflYSubgroup_def : reflYSubgroup = Subgroup.zpowers reflY := by rfl

@[simp] lemma mem_cyclicAxisSubgroup_iff (g : CubeSymmetry) :
    g ∈ cyclicAxisSubgroup ↔ ∃ k : ℤ, rotCyclicAxes ^ k = g := Subgroup.mem_zpowers_iff
@[simp] lemma mem_reflXSubgroup_iff (g : CubeSymmetry) :
    g ∈ reflXSubgroup ↔ ∃ k : ℤ, reflX ^ k = g := Subgroup.mem_zpowers_iff
@[simp] lemma mem_rotXSubgroup_iff (g : CubeSymmetry) :
    g ∈ rotXSubgroup ↔ ∃ k : ℤ, rotXPiHalf ^ k = g := Subgroup.mem_zpowers_iff
@[simp] lemma mem_reflYSubgroup_iff (g : CubeSymmetry) :
    g ∈ reflYSubgroup ↔ ∃ k : ℤ, reflY ^ k = g := Subgroup.mem_zpowers_iff

/-- `cyclicAxisSubgroup` (`T₁`) has order `3`. -/
theorem card_cyclicAxisSubgroup : Nat.card cyclicAxisSubgroup = 3 := by
  rw [cyclicAxisSubgroup_def, Nat.card_zpowers, orderOf_rotCyclicAxes]
/-- `reflXSubgroup` (`T₂`) has order `2`. -/
theorem card_reflXSubgroup : Nat.card reflXSubgroup = 2 := by
  rw [reflXSubgroup_def, Nat.card_zpowers, orderOf_reflX]
/-- `rotXSubgroup` (`T₃`) has order `4`. -/
theorem card_rotXSubgroup : Nat.card rotXSubgroup = 4 := by
  rw [rotXSubgroup_def, Nat.card_zpowers, orderOf_rotXPiHalf]
/-- `reflYSubgroup` (`T₄`) has order `2`. -/
theorem card_reflYSubgroup : Nat.card reflYSubgroup = 2 := by
  rw [reflYSubgroup_def, Nat.card_zpowers, orderOf_reflY]

/-- Exhaustive decomposition of `Equiv.Perm (Fin 3)` into the six permutations generated by
`cyclicPerm3` and `Equiv.swap 1 2`. -/
theorem perm_fin3_cases (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = cyclicPerm3 ∨ π = cyclicPerm3 ^ 2 ∨ π = Equiv.swap 1 2 ∨
      π = cyclicPerm3 * Equiv.swap 1 2 ∨ π = Equiv.swap 1 2 * cyclicPerm3 := by
  revert π; decide

/-- Any pure sign flip `(⟨1, f⟩ : CubeSymmetry)` belongs to a subgroup `H` containing the three
coordinate reflections `reflX`, `reflY`, and `reflZ`. -/
theorem cubeSymmetry_signs_eq_prod {H : Subgroup CubeSymmetry}
    (hx : reflX ∈ H) (hy : reflY ∈ H) (hz : reflZ ∈ H) (f : Fin 3 → Bool) :
    (⟨1, f⟩ : CubeSymmetry) ∈ H := by
  let a : CubeSymmetry := if f 0 then reflX else 1
  let b : CubeSymmetry := if f 1 then reflY else 1
  let c : CubeSymmetry := if f 2 then reflZ else 1
  have ha : a ∈ H := by dsimp only [a]; cases f 0 <;> simp [H.one_mem, hx]
  have hb : b ∈ H := by dsimp only [b]; cases f 1 <;> simp [H.one_mem, hy]
  have hc : c ∈ H := by dsimp only [c]; cases f 2 <;> simp [H.one_mem, hz]
  have heq : (⟨1, f⟩ : CubeSymmetry) = a * b * c := by
    dsimp only [a, b, c]; apply SignedPerm.ext
    · cases f 0 <;> cases f 1 <;> cases f 2 <;> simp
    · funext d; fin_cases d <;> cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
        simp [hf0, hf1, hf2, show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl]
  rw [heq]; exact H.mul_mem (H.mul_mem ha hb) hc

/-- All `48` symmetries of the cube are generated by `T₁ ∪ T₂ ∪ T₃ ∪ T₄`. -/
theorem closure_basicCubeTransformations_eq_top :
    Subgroup.closure
      ((cyclicAxisSubgroup : Set CubeSymmetry) ∪ reflXSubgroup ∪ rotXSubgroup ∪ reflYSubgroup) =
      ⊤ := by
  rw [eq_top_iff]; intro g _
  set H := Subgroup.closure
    ((cyclicAxisSubgroup : Set CubeSymmetry) ∪ reflXSubgroup ∪ rotXSubgroup ∪ reflYSubgroup)
  have hT1 : rotCyclicAxes ∈ H :=
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inl (Subgroup.mem_zpowers rotCyclicAxes))))
  have hT2 : reflX ∈ H :=
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inr (Subgroup.mem_zpowers reflX))))
  have hT3 : rotXPiHalf ∈ H :=
    Subgroup.subset_closure (Or.inl (Or.inr (Subgroup.mem_zpowers rotXPiHalf)))
  have hT4 : reflY ∈ H := Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers reflY))
  have hreflZ : reflZ ∈ H := reflZ_eq_rotXPi_mul_reflY ▸ H.mul_mem (H.pow_mem hT3 2) hT4
  have hswap12 : SignedPerm.ofPerm (Equiv.swap (1 : Fin 3) 2) ∈ H := by
    have heq : SignedPerm.ofPerm (Equiv.swap (1 : Fin 3) 2) = reflY * rotXPiHalf :=
      SignedPerm.ext (by simp) (by
        funext d; fin_cases d <;> simp [show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl])
    rw [heq]; exact H.mul_mem hT4 hT3
  have hperm_mem : SignedPerm.ofPerm g.perm ∈ H := by
    rcases perm_fin3_cases g.perm with h | h | h | h | h | h
    · rw [h]; exact H.one_mem
    · rw [h, ← rotCyclicAxes_def]; exact hT1
    · have hsq : rotCyclicAxes ^ 2 = SignedPerm.ofPerm (cyclicPerm3 ^ 2) := by
        rw [sq, sq]; exact SignedPerm.ext (by simp) (by funext d; simp)
      rw [h, ← hsq]; exact H.pow_mem hT1 2
    · rw [h]; exact hswap12
    · have hmul1 : SignedPerm.ofPerm (cyclicPerm3 * Equiv.swap 1 2) =
          rotCyclicAxes * SignedPerm.ofPerm (Equiv.swap 1 2) :=
        SignedPerm.ext (by simp) (by funext d; simp)
      rw [h, hmul1]; exact H.mul_mem hT1 hswap12
    · have hmul2 : SignedPerm.ofPerm (Equiv.swap 1 2 * cyclicPerm3) =
          SignedPerm.ofPerm (Equiv.swap 1 2) * rotCyclicAxes :=
        SignedPerm.ext (by simp) (by funext d; simp)
      rw [h, hmul2]; exact H.mul_mem hswap12 hT1
  have hdecomp : g = ⟨1, g.signs⟩ * SignedPerm.ofPerm g.perm :=
    SignedPerm.ext (by simp) (by funext d; simp)
  rw [hdecomp]; exact H.mul_mem (cubeSymmetry_signs_eq_prod hT2 hT4 hreflZ g.signs) hperm_mem

end BasicTransformations

end Papers.arxiv_2507_05218
