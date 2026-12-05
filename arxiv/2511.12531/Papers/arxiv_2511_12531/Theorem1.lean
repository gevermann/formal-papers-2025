module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12531.Extensions
public import PaperLib.Algebra.Lie.OuterAction
public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.RepresentationTheory.Lie.Ado.CharacteristicZero

/-!
# Theorem 1 and Its Sharp Repair (`arXiv:2511.12531`, Sections 1–2)

This module formalizes Theorem 1 of `arXiv:2511.12531` together with the 2-dimensional central-twist
cocentral extension used both for the sharp repair of Theorem 1(2) and for Theorem 2:

1. **Theorem 1(1)** (`thm1_part1`): over a characteristic-zero field `K`, any nontrivial
   finite-dimensional Lie algebra `C` admits a finite-dimensional abelian Lie algebra `A` and an
   extension `0 → A → B → C → 0` that fails to split trivially (`B ≇ A × C`), built from Ado's
   faithful finite-dimensional representation.
2. **Theorem 1(2) — abelian case** (`thm1_part2_abelian`): any nontrivial finite-dimensional
   abelian Lie algebra `A` admits a 1-dimensional extension `0 → A → A ⋊_id K → K → 0` that fails
   to split trivially.
3. **2-dimensional central-twist cocentral extension** (`CentralTwistSpace`,
   `centralTwistExtension`): for any nonzero `z₀ ∈ center R A`, equips `A × (R × R)` with bracket
   `⁅(a₁, u₁, v₁), (a₂, u₂, v₂)⁆ = (⁅a₁, a₂⁆ + (u₁ v₂ - u₂ v₁) • z₀, 0)` yielding a cocentral
   extension `0 → A → B → K² → 0` that cannot split trivially.
4. **Sharp repair of Theorem 1(2)** (`exists_cocentral_nonTrivial_of_not_isComplete`,
   `thm1_part2_repaired_iff`): a finite-dimensional Lie algebra `A` admits a non-trivially
   splitting extension `0 → A → B → C → 0` (with `B ≇ A × C`) if and only if
   `¬ LieAlgebra.IsComplete K A`.

## Main declarations

* `Papers.arxiv_2511_12531.repToAbelianDeriv`,
  `Papers.arxiv_2511_12531.thm1_part1`
* `Papers.arxiv_2511_12531.thm1_part2_abelian`
* `Papers.arxiv_2511_12531.CentralTwistSpace`,
  `Papers.arxiv_2511_12531.centralTwistExtension`,
  `Papers.arxiv_2511_12531.exists_cocentral_nonTrivial_of_not_isComplete`,
  `Papers.arxiv_2511_12531.thm1_part2_repaired_iff`

## Source correspondence

* `ArXiv_Version.tex`: Theorem `thm1` (`thm1-1`, `thm1-2`), lines 110–116 and 317–357.

## Formalization Notes

* Case 2 of Theorem 1(2)'s proof (`ArXiv_Version.tex:346-354`, claiming `A ⋊_ad A ≇ A × A`) and
  Theorem 1(2) for complete `A` are corrected by `thm1_part2_repaired_iff`.
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module

section Helpers

private theorem finrank_center_prod_eq
    {K : Type*} [Field K]
    {L₁ : Type*} [LieRing L₁] [LieAlgebra K L₁] [FiniteDimensional K L₁]
    {L₂ : Type*} [LieRing L₂] [LieAlgebra K L₂] [FiniteDimensional K L₂] :
    finrank K (center K (L₁ × L₂)) = finrank K (center K L₁) + finrank K (center K L₂) := by
  let e : center K (L₁ × L₂) ≃ₗ[K] center K L₁ × center K L₂ :=
    { toFun := fun p ↦
        (⟨p.1.1, (LieModule.mem_maxTrivSubmodule K L₁ L₁ _).mpr fun x ↦ by
            have h := (LieModule.mem_maxTrivSubmodule K (L₁ × L₂) (L₁ × L₂) _).mp p.2 (x, 0)
            exact congrArg Prod.fst h⟩,
         ⟨p.1.2, (LieModule.mem_maxTrivSubmodule K L₂ L₂ _).mpr fun y ↦ by
            have h := (LieModule.mem_maxTrivSubmodule K (L₁ × L₂) (L₁ × L₂) _).mp p.2 (0, y)
            exact congrArg Prod.snd h⟩)
      invFun := fun q ↦
        ⟨(q.1.1, q.2.1), (LieModule.mem_maxTrivSubmodule K (L₁ × L₂) (L₁ × L₂) _).mpr fun z ↦
          Prod.ext ((LieModule.mem_maxTrivSubmodule K L₁ L₁ _).mp q.1.2 z.1)
            ((LieModule.mem_maxTrivSubmodule K L₂ L₂ _).mp q.2.2 z.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, finrank_prod]

private theorem finrank_center_abelian
    (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] :
    finrank K (center K (AbelianLie V)) = finrank K V := by
  let e : center K (AbelianLie V) ≃ₗ[K] V :=
    { toFun := fun p ↦ p.1.val
      invFun := fun v ↦ ⟨⟨v⟩, (LieModule.mem_maxTrivSubmodule K _ _ _).mpr fun _ ↦ rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact LinearEquiv.finrank_eq e

private theorem isEmpty_lieEquiv_of_finrank_center_lt
    {K L₁ L₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂]
    (hlt : finrank K (center K L₁) < finrank K (center K L₂)) :
    IsEmpty (L₁ ≃ₗ⁅K⁆ L₂) := by
  refine ⟨fun e ↦ ?_⟩
  let ec : center K L₁ ≃ₗ[K] center K L₂ :=
    { toFun := fun z ↦ ⟨e z.1, (LieModule.mem_maxTrivSubmodule K L₂ L₂ _).mpr fun y ↦ by
        have h := (LieModule.mem_maxTrivSubmodule K L₁ L₁ _).mp z.2 (e.symm y)
        have h' := congrArg e h
        rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at h'
        exact h'⟩
      invFun := fun w ↦ ⟨e.symm w.1, (LieModule.mem_maxTrivSubmodule K L₁ L₁ _).mpr fun x ↦ by
        have h := (LieModule.mem_maxTrivSubmodule K L₂ L₂ _).mp w.2 (e x)
        have h' := congrArg e.symm h
        rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero] at h'
        exact h'⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
  exact hlt.ne (LinearEquiv.finrank_eq ec)

end Helpers

section AdoPart

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Convert a linear Lie algebra representation `ρ : C →ₗ⁅K⁆ Module.End K V` into a Lie
homomorphism into derivations of `AbelianLie V`. -/
def repToAbelianDeriv {K C V : Type*} [CommRing K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] (ρ : C →ₗ⁅K⁆ Module.End K V) :
    C →ₗ⁅K⁆ LieDerivation K (AbelianLie V) (AbelianLie V) where
  toFun c :=
    { toLinearMap := (AbelianLie.linearEquiv K V).toLinearMap ∘ₗ
        (ρ c) ∘ₗ (AbelianLie.linearEquiv K V).symm.toLinearMap
      leibniz' := fun _ _ ↦ by
        apply AbelianLie.ext
        simp }
  map_add' c₁ c₂ := by
    refine LieDerivation.ext fun x ↦ AbelianLie.ext ?_
    change ρ (c₁ + c₂) x.val = ρ c₁ x.val + ρ c₂ x.val
    rw [map_add, LinearMap.add_apply]
  map_smul' r c := by
    refine LieDerivation.ext fun x ↦ AbelianLie.ext ?_
    change ρ (r • c) x.val = r • ρ c x.val
    rw [map_smul, LinearMap.smul_apply]
  map_lie' {c₁ c₂} := by
    refine LieDerivation.ext fun x ↦ ?_
    rw [LieDerivation.commutator_apply]
    apply AbelianLie.ext
    change ρ ⁅c₁, c₂⁆ x.val = ρ c₁ (ρ c₂ x.val) - ρ c₂ (ρ c₁ x.val)
    rw [LieHom.map_lie]
    rfl

@[simp]
theorem repToAbelianDeriv_apply_val {K C V : Type*} [CommRing K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] (ρ : C →ₗ⁅K⁆ Module.End K V) (c : C) (x : AbelianLie V) :
    (repToAbelianDeriv ρ c x).val = ρ c x.val := by rfl

universe uK uC uA

/-- **Theorem 1(1)** (`arXiv:2511.12531`, Theorem 1.1): for any nontrivial finite-dimensional Lie
algebra `C` over a field `K` of characteristic zero, there exists a finite-dimensional abelian Lie
algebra `A` and an extension `0 → A → B → C → 0` (`E`) that does not split trivially and whose
middle Lie algebra `E.L` is not isomorphic to `A × C`. -/
theorem thm1_part1
    {K : Type uK} [Field K] [CharZero K]
    {C : Type uC} [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] [Nontrivial C] :
    ∃ (A : Type (max uK uC)) (_ : LieRing A) (_ : LieAlgebra K A) (_ : IsLieAbelian A)
      (_ : FiniteDimensional K A)
      (E : LieAlgebra.Extension.{uK, max uK uC, uC, max uK uC} K A C),
      FiniteDimensional K E.L ∧ ¬ SplitsTrivially E ∧ IsEmpty (E.L ≃ₗ⁅K⁆ A × C) := by
  obtain ⟨V, _, _, hVfin, ρ, hρinj⟩ := TauCeti.adoCharZero K C
  have hAbFin : FiniteDimensional K (AbelianLie V) :=
    Module.Finite.equiv (AbelianLie.linearEquiv K V)
  let ψ := repToAbelianDeriv ρ
  let B := AbelianLie V ⋊⁅ψ⁆ C
  let E : LieAlgebra.Extension.{uK, max uK uC, uC, max uK uC} K (AbelianLie V) C :=
    semiDirectSumExtension (R := K) (A := AbelianLie V) (C := C) ψ
  have hBfin : FiniteDimensional K B := inferInstance
  obtain ⟨c₀, hc₀⟩ := exists_ne (0 : C)
  have hρc₀ : ρ c₀ ≠ 0 := fun h ↦ hc₀ (hρinj (h.trans (map_zero ρ).symm))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ρ c₀ v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hρc₀ (LinearMap.ext h)
  have hfin_lt : finrank K (center K B) < finrank K (center K (AbelianLie V × C)) := by
    let p : center K B →ₗ[K] V :=
      { toFun := fun z ↦ z.1.left.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hpinj : Function.Injective p := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      have hleft : z.1.left = 0 := AbelianLie.ext hz
      have hright : z.1.right = 0 := by
        apply hρinj
        rw [map_zero]
        ext v
        have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2
          (SemiDirectSum.inl ψ ⟨v⟩)
        have hval : ⁅(⟨⟨v⟩, 0⟩ : B), z.1⁆.left.val = 0 :=
          congrArg (fun u : B ↦ u.left.val) hbr
        change (⁅(⟨v⟩ : AbelianLie V), z.1.left⁆ + ψ 0 z.1.left - ψ z.1.right ⟨v⟩).val = 0
          at hval
        rw [trivial_lie_zero, map_zero, LieDerivation.zero_apply, zero_add, zero_sub,
          AbelianLie.val_neg, neg_eq_zero] at hval
        change ρ z.1.right v = 0 at hval
        rw [hval, LinearMap.zero_apply]
      exact Subtype.ext (SemiDirectSum.ext hleft hright)
    have hpsurj : ¬ Function.Surjective p := by
      intro hsurj
      obtain ⟨z, hz⟩ := hsurj v₀
      have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2
        (SemiDirectSum.inr ψ c₀)
      have hval : ⁅(⟨0, c₀⟩ : B), z.1⁆.left.val = 0 :=
        congrArg (fun u : B ↦ u.left.val) hbr
      change (⁅(0 : AbelianLie V), z.1.left⁆ + ψ c₀ z.1.left - ψ z.1.right 0).val = 0 at hval
      rw [trivial_lie_zero, map_zero, zero_add, sub_zero] at hval
      change ρ c₀ z.1.left.val = 0 at hval
      have hz0 : z.1.left.val = v₀ := hz
      rw [hz0] at hval
      exact hv₀ hval
    have hle : finrank K (center K B) ≤ finrank K V :=
      LinearMap.finrank_le_finrank_of_injective hpinj
    have hne : finrank K (center K B) ≠ finrank K V := fun heq ↦
      hpsurj ((p.injective_iff_surjective_of_finrank_eq_finrank heq).mp hpinj)
    have hlt : finrank K (center K B) < finrank K V := lt_of_le_of_ne hle hne
    rw [finrank_center_prod_eq, finrank_center_abelian]
    omega
  have hempty : IsEmpty (B ≃ₗ⁅K⁆ AbelianLie V × C) :=
    isEmpty_lieEquiv_of_finrank_center_lt hfin_lt
  have hEfin : FiniteDimensional K E.L := by dsimp only [E]; exact hBfin
  have hnsplit : ¬ SplitsTrivially E :=
    not_splitsTrivially_of_isEmpty_lieEquiv E hempty
  exact ⟨AbelianLie V, inferInstance, inferInstance, inferInstance, hAbFin, E, hEfin,
    hnsplit, hempty⟩

end AdoPart

section CentralTwist

variable {R A : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]

/-- Tagged wrapper carrying `z₀ ∈ center R A` for the 2-dimensional cocentral twist
`A × (R × R)` with bracket `⁅(a₁, u₁, v₁), (a₂, u₂, v₂)⁆ = (⁅a₁, a₂⁆ + (u₁v₂ - u₂v₁) z₀, 0)`. -/
@[ext]
structure CentralTwistSpace (z₀ : A) (hz₀ : z₀ ∈ center R A) where
  /-- Underlying pair in `A × (R × R)`. -/
  val : A × (R × R)

variable {z₀ : A} {hz₀ : z₀ ∈ center R A}

instance : Zero (CentralTwistSpace z₀ hz₀) where
  zero := ⟨0⟩

instance : Add (CentralTwistSpace z₀ hz₀) where
  add x y := ⟨x.val + y.val⟩

instance : Neg (CentralTwistSpace z₀ hz₀) where
  neg x := ⟨-x.val⟩

instance : Sub (CentralTwistSpace z₀ hz₀) where
  sub x y := ⟨x.val - y.val⟩

instance : SMul ℕ (CentralTwistSpace z₀ hz₀) where
  smul n x := ⟨n • x.val⟩

instance : SMul ℤ (CentralTwistSpace z₀ hz₀) where
  smul z x := ⟨z • x.val⟩

instance : SMul R (CentralTwistSpace z₀ hz₀) where
  smul r x := ⟨r • x.val⟩

instance : AddCommGroup (CentralTwistSpace z₀ hz₀) where
  add_assoc _ _ _ := CentralTwistSpace.ext (add_assoc _ _ _)
  zero_add _ := CentralTwistSpace.ext (zero_add _)
  add_zero _ := CentralTwistSpace.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero x := CentralTwistSpace.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := CentralTwistSpace.ext (AddMonoid.nsmul_succ n x.val)
  zsmul z x := z • x
  zsmul_zero' x := CentralTwistSpace.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := CentralTwistSpace.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := CentralTwistSpace.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := CentralTwistSpace.ext (neg_add_cancel _)
  add_comm _ _ := CentralTwistSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := CentralTwistSpace.ext (sub_eq_add_neg _ _)

instance : Module R (CentralTwistSpace z₀ hz₀) where
  one_smul _ := CentralTwistSpace.ext (one_smul R _)
  mul_smul _ _ _ := CentralTwistSpace.ext (mul_smul _ _ _)
  smul_zero _ := CentralTwistSpace.ext (smul_zero _)
  smul_add _ _ _ := CentralTwistSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := CentralTwistSpace.ext (add_smul _ _ _)
  zero_smul _ := CentralTwistSpace.ext (zero_smul R _)

@[simp]
theorem centralTwist_val_zero : (0 : CentralTwistSpace z₀ hz₀).val = 0 := by rfl

@[simp]
theorem centralTwist_val_add (x y : CentralTwistSpace z₀ hz₀) :
    (x + y).val = x.val + y.val := by rfl

@[simp]
theorem centralTwist_val_neg (x : CentralTwistSpace z₀ hz₀) : (-x).val = -x.val := by rfl

@[simp]
theorem centralTwist_val_sub (x y : CentralTwistSpace z₀ hz₀) :
    (x - y).val = x.val - y.val := by rfl

@[simp]
theorem centralTwist_val_smul (r : R) (x : CentralTwistSpace z₀ hz₀) :
    (r • x).val = r • x.val := by rfl

/-- Linear equivalence between `A × (R × R)` and `CentralTwistSpace z₀ hz₀`. -/
def centralTwistLinearEquiv (z₀ : A) (hz₀ : z₀ ∈ center R A) :
    (A × (R × R)) ≃ₗ[R] CentralTwistSpace z₀ hz₀ where
  toFun := CentralTwistSpace.mk
  invFun := CentralTwistSpace.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

instance : Bracket (CentralTwistSpace z₀ hz₀) (CentralTwistSpace z₀ hz₀) where
  bracket x y :=
    ⟨(⁅x.val.1, y.val.1⁆ + (x.val.2.1 * y.val.2.2 - y.val.2.1 * x.val.2.2) • z₀, 0)⟩

@[simp]
theorem centralTwist_bracket_val (x y : CentralTwistSpace z₀ hz₀) :
    ⁅x, y⁆.val = (⁅x.val.1, y.val.1⁆ + (x.val.2.1 * y.val.2.2 - y.val.2.1 * x.val.2.2) • z₀, 0) :=
  by rfl

private lemma centralTwist_lie_right_zero (x : A) (h : z₀ ∈ center R A) : ⁅x, z₀⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R A A z₀).mp h x

private lemma centralTwist_lie_left_zero (y : A) (h : z₀ ∈ center R A) : ⁅z₀, y⁆ = 0 := by
  rw [← lie_skew, centralTwist_lie_right_zero y h, neg_zero]

instance : LieRing (CentralTwistSpace z₀ hz₀) where
  add_lie x y w := by
    apply CentralTwistSpace.ext
    ext <;> simp only [centralTwist_bracket_val, centralTwist_val_add, Prod.fst_add, Prod.snd_add]
    · rw [add_lie]
      have hring : (x.val.2.1 + y.val.2.1) * w.val.2.2 - w.val.2.1 * (x.val.2.2 + y.val.2.2) =
          (x.val.2.1 * w.val.2.2 - w.val.2.1 * x.val.2.2) +
            (y.val.2.1 * w.val.2.2 - w.val.2.1 * y.val.2.2) := by ring
      rw [hring, add_smul]
      abel
    · simp
    · simp
  lie_add x y w := by
    apply CentralTwistSpace.ext
    ext <;> simp only [centralTwist_bracket_val, centralTwist_val_add, Prod.fst_add, Prod.snd_add]
    · rw [lie_add]
      have hring : x.val.2.1 * (y.val.2.2 + w.val.2.2) - (y.val.2.1 + w.val.2.1) * x.val.2.2 =
          (x.val.2.1 * y.val.2.2 - y.val.2.1 * x.val.2.2) +
            (x.val.2.1 * w.val.2.2 - w.val.2.1 * x.val.2.2) := by ring
      rw [hring, add_smul]
      abel
    · simp
    · simp
  lie_self x := by
    apply CentralTwistSpace.ext
    ext <;> simp [sub_self]
  leibniz_lie x y w := by
    apply CentralTwistSpace.ext
    have hzx : ⁅x.val.1, z₀⁆ = 0 := centralTwist_lie_right_zero x.val.1 hz₀
    have hzy : ⁅y.val.1, z₀⁆ = 0 := centralTwist_lie_right_zero y.val.1 hz₀
    have hzw : ⁅z₀, w.val.1⁆ = 0 := centralTwist_lie_left_zero w.val.1 hz₀
    ext
    · simp only [centralTwist_bracket_val, centralTwist_val_add, Prod.fst_add, lie_add, add_lie,
        lie_smul, smul_lie, hzx, hzy, hzw, smul_zero, add_zero, mul_zero, zero_mul, sub_self,
        Prod.fst_zero, Prod.snd_zero, zero_smul]
      exact leibniz_lie x.val.1 y.val.1 w.val.1
    · simp
    · simp

instance : LieAlgebra R (CentralTwistSpace z₀ hz₀) where
  lie_smul r x y := by
    apply CentralTwistSpace.ext
    ext <;> simp only [centralTwist_bracket_val, centralTwist_val_smul, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    · rw [lie_smul, smul_add, smul_smul]
      congr 2
      ring
    · simp
    · simp

/-- The cocentral extension `0 → A → CentralTwistSpace z₀ hz₀ → AbelianLie (R × R) → 0`. -/
def centralTwistExtension (z₀ : A) (hz₀ : z₀ ∈ center R A) :
    LieAlgebra.Extension R A (AbelianLie (R × R)) where
  L := CentralTwistSpace z₀ hz₀
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  incl :=
    { toFun := fun a ↦ ⟨(a, 0)⟩
      map_add' := fun a b ↦ by
        apply CentralTwistSpace.ext
        rw [centralTwist_val_add]
        exact Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r a ↦ by
        apply CentralTwistSpace.ext
        rw [centralTwist_val_smul]
        exact Prod.ext rfl (smul_zero r).symm
      map_lie' := fun {a₁ a₂} ↦ by
        apply CentralTwistSpace.ext
        rw [centralTwist_bracket_val]
        simp }
  proj :=
    { toFun := fun x ↦ ⟨x.val.2⟩
      map_add' := fun _ _ ↦ AbelianLie.ext (by simp)
      map_smul' := fun _ _ ↦ AbelianLie.ext (by simp)
      map_lie' := fun {_ _} ↦ AbelianLie.ext (by simp) }
  IsExtension :=
    { ker_eq_bot := (LieHom.ker_eq_bot _).mpr fun a₁ a₂ h ↦ congrArg (fun u ↦ u.val.1) h
      range_eq_top := (LieHom.range_eq_top _).mpr fun v ↦ ⟨⟨(0, v.val)⟩, rfl⟩
      exact := by
        apply SetLike.ext
        intro x
        change (∃ a : A, (⟨(a, 0)⟩ : CentralTwistSpace z₀ hz₀) = x) ↔
          (⟨x.val.2⟩ : AbelianLie (R × R)) = 0
        constructor
        · rintro ⟨a, rfl⟩
          rfl
        · intro hx
          refine ⟨x.val.1, CentralTwistSpace.ext (Prod.ext rfl ?_)⟩
          exact (congrArg AbelianLie.val hx).symm }

end CentralTwist

section Theorem1Part2

universe uK uA

/-- **Theorem 1(2) — Case 1 (abelian `A`)**: for any nontrivial finite-dimensional abelian Lie
algebra `A`, there exists a 1-dimensional extension `0 → A → A ⋊_id K → K → 0` that does not
split trivially and whose middle Lie algebra is not isomorphic to `A × K`. -/
theorem thm1_part2_abelian
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [IsLieAbelian A] [FiniteDimensional K A]
    [Nontrivial A] :
    ∃ (C : Type uK) (_ : LieRing C) (_ : LieAlgebra K C) (_ : FiniteDimensional K C)
      (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A C),
      FiniteDimensional K E.L ∧ ¬ SplitsTrivially E ∧ IsEmpty (E.L ≃ₗ⁅K⁆ A × C) := by
  let D : LieDerivation K A A :=
    { toLinearMap := LinearMap.id
      leibniz' := fun x y ↦ by simp [trivial_lie_zero] }
  let ψ : AbelianLie K →ₗ⁅K⁆ LieDerivation K A A :=
    { toFun := fun t ↦ t.val • D
      map_add' := fun _ _ ↦ add_smul _ _ D
      map_smul' := fun r t ↦ smul_assoc r t.val D
      map_lie' := fun {t₁ t₂} ↦ by
        simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
        ext a
        rw [LieDerivation.commutator_apply]
        change 0 = t₁.val • (t₂.val • a) - t₂.val • (t₁.val • a)
        rw [smul_comm t₁.val t₂.val a, sub_self] }
  have hψ (t : AbelianLie K) : ψ t = t.val • D := rfl
  let B := A ⋊⁅ψ⁆ AbelianLie K
  let E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A (AbelianLie K) :=
    semiDirectSumExtension (R := K) (A := A) (C := AbelianLie K) ψ
  have hKfin : FiniteDimensional K (AbelianLie K) :=
    Module.Finite.equiv (AbelianLie.linearEquiv K K)
  have hBfin : FiniteDimensional K B := inferInstance
  have hcent : center K B = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have h1 := (LieModule.mem_maxTrivSubmodule K B B _).mp hz
      (SemiDirectSum.inr ψ ⟨1⟩)
    have hleft : z.left = 0 := by
      have h : (⁅(⟨0, ⟨1⟩⟩ : B), z⁆).left = 0 := congrArg SemiDirectSum.left h1
      change ⁅(0 : A), z.left⁆ + ψ ⟨1⟩ z.left - ψ z.right 0 = 0 at h
      rw [zero_lie, map_zero, zero_add, sub_zero, hψ] at h
      simpa [D] using h
    obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    have h2 := (LieModule.mem_maxTrivSubmodule K B B _).mp hz
      (SemiDirectSum.inl ψ a₀)
    have hright : z.right = 0 := by
      have h : (⁅(⟨a₀, 0⟩ : B), z⁆).left = 0 := congrArg SemiDirectSum.left h2
      change ⁅a₀, z.left⁆ + ψ 0 z.left - ψ z.right a₀ = 0 at h
      rw [hleft, lie_zero, map_zero, zero_add, zero_sub, neg_eq_zero, hψ] at h
      have hsm : z.right.val • a₀ = 0 := by simpa [D] using h
      rcases smul_eq_zero.mp hsm with ht | ha
      · exact AbelianLie.ext ht
      · exact absurd ha ha₀
    rw [LieSubmodule.mem_bot]
    exact SemiDirectSum.ext hleft hright
  have hempty : IsEmpty (B ≃ₗ⁅K⁆ A × AbelianLie K) := by
    refine ⟨fun e ↦ ?_⟩
    have hbot : center K (A × AbelianLie K) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have hw' : e.symm w ∈ center K B :=
        (LieModule.mem_maxTrivSubmodule K B B _).mpr fun x ↦ by
          have h := (LieModule.mem_maxTrivSubmodule K _ _ _).mp hw (e x)
          have h' := congrArg e.symm h
          rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero] at h'
          exact h'
      rw [hcent, LieSubmodule.mem_bot] at hw'
      rw [LieSubmodule.mem_bot]
      exact e.symm.injective (hw'.trans (map_zero e.symm).symm)
    have hmem : ((0 : A), (⟨1⟩ : AbelianLie K)) ∈ center K (A × AbelianLie K) :=
      (LieModule.mem_maxTrivSubmodule K _ _ _).mpr fun _ ↦
        Prod.ext (trivial_lie_zero _ _ _ _) (AbelianLie.lie_eq_zero _ _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h1 := congrArg (fun p : A × AbelianLie K ↦ p.2.val) hmem
    exact one_ne_zero h1
  have hEfin : FiniteDimensional K E.L := by dsimp only [E]; exact hBfin
  have hempty_E : IsEmpty (E.L ≃ₗ⁅K⁆ A × AbelianLie K) := by dsimp only [E]; exact hempty
  have hnsplit : ¬ SplitsTrivially E :=
    not_splitsTrivially_of_isEmpty_lieEquiv E hempty_E
  exact ⟨AbelianLie K, inferInstance, inferInstance, hKfin, E, hEfin,
    hnsplit, hempty_E⟩

/-- When `A` is a finite-dimensional non-complete Lie algebra over a field `K`, there exists a
finite-dimensional **abelian** Lie algebra `V` and a cocentral extension `0 → A → E.L → V → 0`
that fails to split trivially and satisfies `IsEmpty (E.L ≃ₗ⁅K⁆ A × V)`. This drives both the
sharp repair of Theorem 1(2) and the reverse direction of Theorem 2 without requiring
solvability. -/
theorem exists_cocentral_nonTrivial_of_not_isComplete
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]
    (hncomp : ¬ LieAlgebra.IsComplete K A) :
    ∃ (V : Type uK) (_ : LieRing V) (_ : LieAlgebra K V) (_ : IsLieAbelian V)
      (_ : FiniteDimensional K V) (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A V),
      FiniteDimensional K E.L ∧ ¬ SplitsTrivially E ∧ IsEmpty (E.L ≃ₗ⁅K⁆ A × V) := by
  rw [isComplete_iff, not_and_or] at hncomp
  rcases hncomp with hcent | hsurj
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : A, z₀ ∈ center K A ∧ z₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hcent
      rw [eq_bot_iff]
      intro z hz
      rw [LieSubmodule.mem_bot]
      exact h z hz
    let B := CentralTwistSpace (R := K) z₀ hz₀.1
    let E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A (AbelianLie (K × K)) :=
      centralTwistExtension (R := K) z₀ hz₀.1
    have hVfin : FiniteDimensional K (AbelianLie (K × K)) :=
      Module.Finite.equiv (AbelianLie.linearEquiv K (K × K))
    have hBfin : FiniteDimensional K B :=
      Module.Finite.equiv (centralTwistLinearEquiv z₀ hz₀.1)
    have hfin_lt :
        finrank K (center K B) < finrank K (center K (A × AbelianLie (K × K))) := by
      let p : center K B →ₗ[K] center K A :=
        { toFun := fun z ↦ ⟨z.1.val.1, (LieModule.mem_maxTrivSubmodule K A A _).mpr fun a ↦ by
            have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2 ⟨(a, 0)⟩
            have h1 := congrArg (fun u : B ↦ u.val.1) hbr
            simpa [B] using h1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hpinj : Function.Injective p := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        rw [LinearMap.mem_ker] at hz
        have ha : z.1.val.1 = 0 := congrArg Subtype.val hz
        have hu : z.1.val.2.1 = 0 := by
          have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2 ⟨(0, (0, 1))⟩
          have h1 := congrArg (fun u : B ↦ u.val.1) hbr
          have hsm : z.1.val.2.1 • z₀ = 0 := by
            simpa [B, ha] using h1
          exact (smul_eq_zero.mp hsm).resolve_right hz₀.2
        have hv : z.1.val.2.2 = 0 := by
          have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2 ⟨(0, (1, 0))⟩
          have h1 := congrArg (fun u : B ↦ u.val.1) hbr
          have hsm : (-z.1.val.2.2) • z₀ = 0 := by
            simpa [B, ha] using h1
          exact neg_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hz₀.2)
        apply Subtype.ext
        apply CentralTwistSpace.ext
        exact Prod.ext ha (Prod.ext hu hv)
      have hle := LinearMap.finrank_le_finrank_of_injective hpinj
      rw [finrank_center_prod_eq, finrank_center_abelian, Module.finrank_prod,
        Module.finrank_self]
      omega
    have hempty : IsEmpty (B ≃ₗ⁅K⁆ A × AbelianLie (K × K)) :=
      isEmpty_lieEquiv_of_finrank_center_lt hfin_lt
    have hEfin : FiniteDimensional K E.L := by dsimp only [E]; exact hBfin
    have hempty_E : IsEmpty (E.L ≃ₗ⁅K⁆ A × AbelianLie (K × K)) := by
      dsimp only [E]; exact hempty
    have hnsplit : ¬ SplitsTrivially E :=
      not_splitsTrivially_of_isEmpty_lieEquiv E hempty_E
    exact ⟨AbelianLie (K × K), inferInstance, inferInstance, inferInstance, hVfin, E, hEfin,
      hnsplit, hempty_E⟩
  · obtain ⟨D, hD⟩ : ∃ D : LieDerivation K A A, D ∉ Set.range (LieDerivation.ad K A) := by
      by_contra h
      push Not at h
      exact hsurj h
    let ψ : AbelianLie K →ₗ⁅K⁆ LieDerivation K A A :=
      { toFun := fun t ↦ t.val • D
        map_add' := fun _ _ ↦ add_smul _ _ D
        map_smul' := fun r t ↦ smul_assoc r t.val D
        map_lie' := fun {t₁ t₂} ↦ by
          simp only [AbelianLie.lie_eq_zero, AbelianLie.val_zero, zero_smul]
          ext a
          rw [LieDerivation.commutator_apply]
          change 0 = t₁.val • D (t₂.val • D a) - t₂.val • D (t₁.val • D a)
          simp [smul_smul, mul_comm] }
    have hψ (t : AbelianLie K) : ψ t = t.val • D := rfl
    let B := A ⋊⁅ψ⁆ AbelianLie K
    let E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A (AbelianLie K) :=
      semiDirectSumExtension (R := K) (A := A) (C := AbelianLie K) ψ
    have hKfin : FiniteDimensional K (AbelianLie K) :=
      Module.Finite.equiv (AbelianLie.linearEquiv K K)
    have hBfin : FiniteDimensional K B := inferInstance
    have hfin_lt : finrank K (center K B) < finrank K (center K (A × AbelianLie K)) := by
      have hz_right : ∀ z ∈ center K B, z.right = 0 := by
        intro z hz
        by_contra hnz
        have ht : z.right.val ≠ 0 := fun h0 ↦ hnz (AbelianLie.ext h0)
        apply hD
        refine ⟨-(z.right.val⁻¹ • z.left), ?_⟩
        ext x
        have hx : (⁅(⟨x, 0⟩ : B), z⁆).left = 0 := congrArg SemiDirectSum.left
          ((LieModule.mem_maxTrivSubmodule K B B _).mp hz (SemiDirectSum.inl ψ x))
        change ⁅x, z.left⁆ + ψ 0 z.left - ψ z.right x = 0 at hx
        rw [map_zero, LieDerivation.zero_apply, add_zero, hψ] at hx
        have hzero : ⁅x, z.left⁆ - z.right.val • D x = 0 := by simpa using hx
        have hDx : z.right.val • D x = ⁅x, z.left⁆ := (sub_eq_zero.mp hzero).symm
        rw [LieDerivation.ad_apply_apply, neg_lie, smul_lie, ← lie_skew z.left x, smul_neg,
          neg_neg, ← hDx, inv_smul_smul₀ ht]
      let p : center K B →ₗ[K] center K A :=
        { toFun := fun z ↦ ⟨z.1.left, (LieModule.mem_maxTrivSubmodule K A A _).mpr fun a ↦ by
            have hbr := (LieModule.mem_maxTrivSubmodule K B B _).mp z.2
              (SemiDirectSum.inl ψ a)
            have hleft := congrArg SemiDirectSum.left hbr
            simpa [B, SemiDirectSum.lie_eq_mk, hz_right z.1 z.2] using hleft⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hpinj : Function.Injective p := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        rw [LinearMap.mem_ker] at hz
        have hleft : z.1.left = 0 := congrArg Subtype.val hz
        have hright : z.1.right = 0 := hz_right z.1 z.2
        exact Subtype.ext (SemiDirectSum.ext hleft hright)
      have hle := LinearMap.finrank_le_finrank_of_injective hpinj
      rw [finrank_center_prod_eq, finrank_center_abelian, Module.finrank_self]
      omega
    have hempty : IsEmpty (B ≃ₗ⁅K⁆ A × AbelianLie K) :=
      isEmpty_lieEquiv_of_finrank_center_lt hfin_lt
    have hEfin : FiniteDimensional K E.L := by dsimp only [E]; exact hBfin
    have hempty_E : IsEmpty (E.L ≃ₗ⁅K⁆ A × AbelianLie K) := by
      dsimp only [E]; exact hempty
    have hnsplit : ¬ SplitsTrivially E :=
      not_splitsTrivially_of_isEmpty_lieEquiv E hempty_E
    exact ⟨AbelianLie K, inferInstance, inferInstance, inferInstance, hKfin, E, hEfin,
      hnsplit, hempty_E⟩

/-- **Sharp repair of Theorem 1(2)** (`arXiv:2511.12531`, Theorem 1.2): a finite-dimensional Lie
algebra `A` over a field `K` admits a finite-dimensional extension `0 → A → B → C → 0` that fails
to split trivially (and has `B ≇ A × C`) if and only if `A` is **not** complete. -/
theorem thm1_part2_repaired_iff
    {K : Type uK} [Field K]
    {A : Type uA} [LieRing A] [LieAlgebra K A] [FiniteDimensional K A] :
    (∃ (C : Type uK) (_ : LieRing C) (_ : LieAlgebra K C) (_ : FiniteDimensional K C)
      (E : LieAlgebra.Extension.{uK, uA, uK, max uK uA} K A C),
      FiniteDimensional K E.L ∧ ¬ SplitsTrivially E ∧ IsEmpty (E.L ≃ₗ⁅K⁆ A × C)) ↔
      ¬ LieAlgebra.IsComplete K A := by
  constructor
  · rintro ⟨C, _, _, _, E, _, hnsplit, _⟩ hcomp
    exact hnsplit (splitsTrivially_of_isComplete E)
  · intro hncomp
    obtain ⟨V, _, _, _, hVfin, E, hEfin, hnsplit, hempty⟩ :=
      exists_cocentral_nonTrivial_of_not_isComplete hncomp
    exact ⟨V, inferInstance, inferInstance, hVfin, E, hEfin, hnsplit, hempty⟩

end Theorem1Part2

end Papers.arxiv_2511_12531
