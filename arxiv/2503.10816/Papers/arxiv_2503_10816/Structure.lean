module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.MKBoolean

/-!
# Semilattice Skeleton, Principal Kernel Congruences, Upsets, and Boolean Fiber Decomposition

This module formalizes §5.2 of `arXiv:2503.10816` (*On the structure and theory of McCarthy
algebras*): term-defined relations and principal unit congruences `unitPairCong`, the semilattice
skeleton `Skeleton A`, order compatibility of multiplication (`AddLE.mul`), kernel congruences
`kerI`, principal upsets `Upset i` with the quotient isomorphism `upsetEquivQuotient`, bounded
intervals `MKInterval a b`, the largest Boolean subalgebra `principalBoolSubalgebra`
(`PrincipalBool A`), and the Boolean fiber decomposition (`Fiber i`, `equivSigmaFiber`).

## Main declarations

- `IsTermDefinedRel`, `equivalence_of_isTermDefinedRel`, `unitPairCong`, `unitPairCong_rel`,
  `unitPairCong_eq_principal_compl_zero`.
- `Skeleton`, `zeroAtSkeleton`, `skeletonSet_eq_range_zeroAt`, `instSemilatticeSupSkeleton`,
  `instOrderBotSkeleton`, `zeroAt_coe_sup`, `oneAt_coe_sup`.
- `MKAlgebra.isPartialOrder_addLE`, `AddLE.mul`, `mul_oneAt_addLE_oneAt_mul`.
- `kerI`, `kerI_eq_principal_zero`, `kerI_rel_mul`, `kerI_rel`, `kerI_mono`, `Upset`,
  `upsetHom`, `upsetHom_surjective`, `ker_upsetHom`, `upsetEquivQuotient`, `kerI_eq_bot_iff`.
- `add_comm_of_addLE`, `MKInterval`, `nonempty_mkInterval_iff`, `MKInterval.boundedOrder`,
  `MKInterval.mul_top`, `principalBoolSubalgebra`, `PrincipalBool`,
  `principalBoolEquivBooleanIUband`, `le_principalBoolSubalgebra_iff_mem_baCloseds`,
  `le_principalBoolSubalgebra_iff_forall_mul_zero`, `fiberSet`, `Fiber`,
  `fiberEquivBooleanIUband`, `fiberEquivPrincipalBoolUpset`, `fiberBotEquivPrincipalBool`,
  `mem_fiberSet_iff`, `mem_fiberSet_iff_zeroAtSkeleton`, `iUnion_fiberSet_eq_univ`,
  `pairwise_disjoint_fiberSet`, `equivSigmaFiber`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:poly1}` (ll. 1542–1562): `IsTermDefinedRel`, `equivalence_of_isTermDefinedRel`,
  `unitPairCong`, `unitPairCong_rel`, `unitPairCong_eq_principal_compl_zero`.
- `\label{t:SL}`, `\label{rem: 0ij=0i+0j}` (ll. 1564–1582): `Skeleton`,
  `zeroAtSkeleton`, `skeletonSet_eq_range_zeroAt`, `instSemilatticeSupSkeleton`,
  `instOrderBotSkeleton`, `zeroAt_coe_sup`, `oneAt_coe_sup`.
- `\label{d:kerI}`, `\label{t:trivKerI}`
  (ll. 1583–1604): `kerI`, `kerI_eq_principal_zero`, `kerI_rel_mul`, `kerI_rel`, `kerI_mono`,
  `Upset`, `upsetHom`, `upsetHom_surjective`, `ker_upsetHom`, `upsetEquivQuotient`,
  `kerI_eq_bot_iff`.
- `\label{t:CompatibleOrder}`, `\label{rem:a1j<1ja}` (ll. 1606–1629):
  `MKAlgebra.isPartialOrder_addLE`, `AddLE.mul`, `mul_oneAt_addLE_oneAt_mul`.
- `\label{t:MKinterval}`, `\label{t:fiberdecomp}`
  (ll. 1630–1697): `add_comm_of_addLE`, `MKInterval`, `nonempty_mkInterval_iff`,
  `MKInterval.boundedOrder`, `MKInterval.mul_top`, `principalBoolSubalgebra`, `PrincipalBool`,
  `principalBoolEquivBooleanIUband`, `le_principalBoolSubalgebra_iff_mem_baCloseds`,
  `le_principalBoolSubalgebra_iff_forall_mul_zero`, `fiberSet`, `Fiber`,
  `fiberEquivBooleanIUband`, `fiberEquivPrincipalBoolUpset`, `fiberBotEquivPrincipalBool`,
  `mem_fiberSet_iff`, `mem_fiberSet_iff_zeroAtSkeleton`, `iUnion_fiberSet_eq_univ`,
  `pairwise_disjoint_fiberSet`, `equivSigmaFiber`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: Term-Defined Relations and Principal Unit Congruences -/

/-- A binary relation `R` on an `L`-structure `A` is *term-defined* if there exists a unary term
`t : L.Term (Fin 1)` such that `R x y ↔ t.realize ![x] = t.realize ![y]` for all `x, y : A`. -/
@[expose] def IsTermDefinedRel {L : Language.{u, v}} {A : Type*} [L.Structure A]
    (R : A → A → Prop) : Prop :=
  ∃ t : L.Term (Fin 1), ∀ x y : A, R x y ↔ t.realize ![x] = t.realize ![y]

theorem isTermDefinedRel_def {L : Language.{u, v}} {A : Type*} [L.Structure A]
    (R : A → A → Prop) :
    IsTermDefinedRel (L := L) R =
      ∃ t : L.Term (Fin 1), ∀ x y : A, R x y ↔ t.realize ![x] = t.realize ![y] := rfl

@[simp, grind =] theorem isTermDefinedRel_iff {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {R : A → A → Prop} :
    IsTermDefinedRel (L := L) R ↔
      ∃ t : L.Term (Fin 1), ∀ x y : A, R x y ↔ t.realize ![x] = t.realize ![y] := Iff.rfl

/-- Every term-defined relation on an `L`-structure is an equivalence relation. -/
theorem equivalence_of_isTermDefinedRel {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {R : A → A → Prop} (hR : IsTermDefinedRel (L := L) R) : Equivalence R := by
  obtain ⟨t, ht⟩ := hR
  exact
    { refl := fun x ↦ (ht x x).mpr rfl
      symm := fun h ↦ (ht _ _).mpr ((ht _ _).mp h).symm
      trans := fun h₁ h₂ ↦ (ht _ _).mpr (((ht _ _).mp h₁).trans ((ht _ _).mp h₂)) }

/-- A term-defined relation on an `L`-structure `A` induces a congruence on `A` iff it is compatible
with all function symbols of `L`. -/
theorem nonempty_congruence_of_isTermDefinedRel_iff {L : Language.{u, v}} {A : Type*}
    [L.Structure A] {R : A → A → Prop} (hR : IsTermDefinedRel (L := L) R) :
    (∃ c : L.Congruence A, ∀ x y, c x y ↔ R x y) ↔
      ∀ {n} (f : L.Functions n) (x y : Fin n → A),
        (∀ i, R (x i) (y i)) → R (Structure.funMap f x) (Structure.funMap f y) :=
  ⟨fun ⟨c, hc⟩ {_} f _ _ h ↦ (hc _ _).mp (c.fun_equiv f fun i ↦ (hc _ _).mpr (h i)),
   fun hf ↦ ⟨{ toSetoid := ⟨R, equivalence_of_isTermDefinedRel hR⟩, fun_equiv' := @hf },
     fun _ _ ↦ Iff.rfl⟩⟩

/-- Principal congruence `Cg_A(a, 1)` generated by `(a, 1)` on an `IUband A`. -/
@[expose] def unitPairCong (A : Type*) [IUband A] (a : A) :
    iUbandLang.Congruence A :=
  Congruence.principal (L := iUbandLang) a 1

theorem unitPairCong_def (A : Type*) [IUband A] (a : A) :
    unitPairCong A a = Congruence.principal (L := iUbandLang) a 1 := rfl

private lemma unitPairRel_equivalence {A : Type*} [IUband A] (a : A) :
    Equivalence (fun x y : A ↦ a * x = a * y) := by
  let t : iUbandLang[[A]].Term (Fin 1) :=
    Term.func (Sum.inl iUbandMulFunc)
      ![Constants.term (L := iUbandLang[[A]]) (iUbandLang.con a), Term.var 0]
  refine equivalence_of_isTermDefinedRel (L := iUbandLang[[A]]) ⟨t, fun x y ↦ ?_⟩
  have hreal : ∀ z : A, t.realize ![z] = a * z := fun z ↦ by
    change Structure.funMap (L := iUbandLang[[A]]) (Sum.inl iUbandMulFunc)
      ![(iUbandLang.con a : A), z] = a * z
    rw [withConstants_funMap_sumInl]; rfl
  rw [hreal x, hreal y]

private def unitPairCongAux {A : Type*} [IUband A] [MKAlgebra A] (a : A) :
    iUbandLang.Congruence A where
  toSetoid := ⟨fun x y ↦ a * x = a * y, unitPairRel_equivalence a⟩
  fun_equiv' := fun {_} f x y h ↦ by
    cases f
    · rfl
    · rfl
    · have hd : aᶜ + (x 0)ᶜ = aᶜ + (y 0)ᶜ := by rw [← IMonoid.compl_mul, ← IMonoid.compl_mul, h 0]
      change a * (x 0)ᶜ = a * (y 0)ᶜ
      rw [IsLeftDivisible.mul_eq_mul_compl_add a (x 0)ᶜ, hd,
        ← IsLeftDivisible.mul_eq_mul_compl_add a (y 0)ᶜ]
    · change a * (x 0 + x 1) = a * (y 0 + y 1)
      rw [IsLeftDistributiveIUband.mul_add, IsLeftDistributiveIUband.mul_add, h 0, h 1]
    · change a * (x 0 * x 1) = a * (y 0 * y 1)
      calc a * (x 0 * x 1) = (a * x 0 * a) * x 1 := by
            rw [IsLeftRegularSemigroup.mul_mul_self, mul_assoc]
        _ = (a * y 0 * a) * x 1 := by rw [h 0]
        _ = a * y 0 * (a * y 1) := by rw [mul_assoc, h 1]
        _ = a * (y 0 * y 1) := by rw [← mul_assoc, IsLeftRegularSemigroup.mul_mul_self, mul_assoc]

/-- Explicit characterization of `unitPairCong A a`: `unitPairCong A a x y ↔ a * x = a * y`. -/
@[simp] theorem unitPairCong_rel {A : Type*} [IUband A] [MKAlgebra A] (a x y : A) :
    unitPairCong A a x y ↔ a * x = a * y := by
  rw [unitPairCong_def]
  refine ⟨fun h ↦ (Congruence.principal_le_iff (c := unitPairCongAux a)).mpr ?_ h, fun h ↦ ?_⟩
  · change a * a = a * 1; rw [IsBand.mul_self, mul_one]
  · have ha1 : Congruence.principal (L := iUbandLang) a 1 a 1 := Congruence.self_principal a 1
    have hmul : ∀ z : A, Congruence.principal (L := iUbandLang) a 1 (a * z) z := fun z ↦ by
      have hf := (Congruence.principal (L := iUbandLang) a 1).fun_equiv iUbandMulFunc
        (x := ![a, z]) (y := ![1, z]) fun i ↦ by
          fin_cases i
          · exact ha1
          · exact (Congruence.principal (L := iUbandLang) a 1).refl z
      simpa [one_mul] using hf
    exact ((Congruence.principal (L := iUbandLang) a 1).symm (hmul x)).trans (h ▸ hmul y)

/-- Explicit relation characterization of `Congruence.principal a 1` under any
`CompatibleIMonoidStructure A`. -/
theorem unitPairCong_rel_of_compatible {A : Type*} [IUband A] [MKAlgebra A]
    [str : iUbandLang.Structure A] [CompatibleIMonoidStructure A] (a x y : A) :
    @Congruence.principal iUbandLang A str a 1 x y ↔ a * x = a * y := by
  have hstr : @instStructureIMonoid A _ = str := iUbandLang_structure_eq_of_compatible _ _
  subst hstr; exact unitPairCong_rel a x y

/-- In any `IUband A`, `Cg_A(a, 1) = Cg_A(aᶜ, 0)`. -/
theorem unitPairCong_eq_principal_compl_zero {A : Type*} [IUband A] (a : A) :
    unitPairCong A a = Congruence.principal (L := iUbandLang) aᶜ 0 := by
  rw [unitPairCong_def]
  refine le_antisymm ?_ ?_
  · rw [Congruence.principal_le_iff]
    have hc := (Congruence.principal (L := iUbandLang) aᶜ 0).fun_equiv iUbandComplFunc
      (x := ![aᶜ]) (y := ![0]) fun i ↦ by fin_cases i; exact Congruence.self_principal aᶜ 0
    simpa [IMonoid.compl_compl, IMonoid.compl_zero] using hc
  · rw [Congruence.principal_le_iff]
    have hc := (Congruence.principal (L := iUbandLang) a 1).fun_equiv iUbandComplFunc
      (x := ![a]) (y := ![1]) fun i ↦ by fin_cases i; exact Congruence.self_principal a 1
    simpa [IMonoid.compl_one] using hc

/-- Compatible-structure version of `unitPairCong_eq_principal_compl_zero`. -/
theorem unitPairCong_eq_principal_compl_zero_of_compatible {A : Type*} [IUband A]
    [str : iUbandLang.Structure A] [CompatibleIMonoidStructure A] (a : A) :
    @Congruence.principal iUbandLang A str a 1 =
      @Congruence.principal iUbandLang A str aᶜ 0 := by
  have hstr : @instStructureIMonoid A _ = str := iUbandLang_structure_eq_of_compatible _ _
  subst hstr; exact unitPairCong_eq_principal_compl_zero a

/-! ### Section 2: Semilattice Skeleton `Skeleton A` -/

/-- The *semilattice skeleton* `SL_A = {i : A // zeroAt i = i}` of an `IUband A`. -/
@[ext] structure Skeleton (A : Type*) [IUband A] : Type _ where
  /-- Underlying element of `A` satisfying `zeroAt val = val`. -/
  val : A
  /-- Fixed-point property `zeroAt val = val`. -/
  eq_zeroAt : zeroAt val = val
  deriving DecidableEq

/-- Canonical coercion from `Skeleton A` to `A`. -/
instance instCoeOutSkeleton (A : Type*) [IUband A] : CoeOut (Skeleton A) A := ⟨Skeleton.val⟩
theorem Skeleton.coe_injective {A : Type*} [IUband A] :
    Function.Injective (fun i : Skeleton A ↦ (i : A)) := fun _ _ h ↦ Skeleton.ext h
@[simp] theorem Skeleton.coe_inj {A : Type*} [IUband A] {i j : Skeleton A} :
    (i : A) = (j : A) ↔ i = j := Skeleton.coe_injective.eq_iff
@[simp] theorem Skeleton.zeroAt_coe {A : Type*} [IUband A] (i : Skeleton A) :
    zeroAt (i : A) = (i : A) := i.eq_zeroAt

/-- Projection `a ↦ zeroAt a` from `A` into the semilattice skeleton `Skeleton A`. -/
@[expose] def zeroAtSkeleton {A : Type*} [IUband A] (a : A) : Skeleton A :=
  ⟨zeroAt a, zeroAt_zeroAt a⟩
@[simp] theorem coe_zeroAtSkeleton {A : Type*} [IUband A] (a : A) :
    (zeroAtSkeleton a : A) = zeroAt a := rfl

/-- The carrier set `{i : A | i = zeroAt i}` equals `Set.range (zeroAt : A → A)`. -/
theorem skeletonSet_eq_range_zeroAt (A : Type*) [IUband A] :
    {i : A | i = zeroAt i} = Set.range (zeroAt : A → A) := by
  ext i
  exact ⟨fun hi ↦ ⟨i, hi.symm⟩, fun ⟨a, ha⟩ ↦ by
    change zeroAt a = i at ha; change i = zeroAt i; rw [← ha, zeroAt_zeroAt]⟩

/-- Join-semilattice structure on `Skeleton A` with `i ≤ j ↔ AddLE i j` and `(i ⊔ j).1 = i + j`.
-/
instance instSemilatticeSupSkeleton (A : Type*) [IUband A] [MKAlgebra A] :
    SemilatticeSup (Skeleton A) where
  le i j := AddLE (i : A) (j : A)
  lt i j := AddLE (i : A) (j : A) ∧ ¬ AddLE (j : A) (i : A)
  sup i j := ⟨(i : A) + (j : A), Eq.symm <| by
    calc (i : A) + (j : A) = zeroAt (i : A) + zeroAt (j : A) := by
          rw [Skeleton.zeroAt_coe, Skeleton.zeroAt_coe]
      _ = zeroAt (oneAt (i : A) * zeroAt (j : A)) := by
          rw [HasLeftCoherence.zeroAt_add_eq_oneAt_mul,
            zeroAt_def (oneAt (i : A) * zeroAt (j : A)), mul_assoc, ← zeroAt_def (zeroAt (j : A)),
            zeroAt_zeroAt, ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul]
      _ = zeroAt ((i : A) + (j : A)) := by
          rw [← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe,
            Skeleton.zeroAt_coe]⟩
  le_refl i := IUband.add_self (i : A)
  le_trans _ _ _ hij hjk := IsTrans.trans _ _ _ hij hjk
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm i j hij hji := Skeleton.ext <|
    @Std.Antisymm.antisymm A AddLE inferInstance (i : A) (j : A) hij hji
  le_sup_left i j := by
    change AddLE (i : A) ((i : A) + (j : A)); rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self]
  le_sup_right i j := by
    change AddLE (j : A) ((i : A) + (j : A))
    have hc : (i : A) + (j : A) = (j : A) + (i : A) := by
      rw [← Skeleton.zeroAt_coe i, ← Skeleton.zeroAt_coe j, zeroAt_add_comm_of_hasLocalUnitComm]
    rw [addLE_iff, hc, ← IMonoid.add_assoc, IUband.add_self]
  sup_le i j k hik hjk := by
    change AddLE ((i : A) + (j : A)) (k : A)
    rw [addLE_iff] at hik hjk ⊢; rw [IMonoid.add_assoc, hjk, hik]

/-- Least element `⊥ = ⟨0, ...⟩` on `Skeleton A`. -/
instance instOrderBotSkeleton (A : Type*) [IUband A] [MKAlgebra A] : OrderBot (Skeleton A) where
  bot := ⟨0, zeroAt_zero⟩
  bot_le i := IMonoid.zero_addLE (i : A)

@[simp] theorem Skeleton.coe_le_coe {A : Type*} [IUband A] [MKAlgebra A] {i j : Skeleton A} :
    i ≤ j ↔ AddLE (i : A) (j : A) := Iff.rfl
@[simp] theorem Skeleton.coe_sup {A : Type*} [IUband A] [MKAlgebra A] (i j : Skeleton A) :
    ((i ⊔ j : Skeleton A) : A) = (i : A) + (j : A) := rfl
@[simp] theorem Skeleton.coe_bot {A : Type*} [IUband A] [MKAlgebra A] :
    ((⊥ : Skeleton A) : A) = 0 := rfl

/-- Local zeros distribute over joins in `Skeleton A`: `zeroAt (i ⊔ j) = zeroAt i + zeroAt j`. -/
theorem zeroAt_coe_sup {A : Type*} [IUband A] [MKAlgebra A] (i j : Skeleton A) :
    zeroAt ((i ⊔ j : Skeleton A) : A) = zeroAt (i : A) + zeroAt (j : A) := by
  rw [Skeleton.zeroAt_coe (i ⊔ j), Skeleton.coe_sup, Skeleton.zeroAt_coe i, Skeleton.zeroAt_coe j]

/-- Local units turn joins in `Skeleton A` into products: `oneAt (i ⊔ j) = oneAt i * oneAt j`. -/
theorem oneAt_coe_sup {A : Type*} [IUband A] [MKAlgebra A] (i j : Skeleton A) :
    oneAt ((i ⊔ j : Skeleton A) : A) = oneAt (i : A) * oneAt (j : A) := by
  rw [HasUnitCoherence.oneAt_eq_compl_zeroAt, HasUnitCoherence.oneAt_eq_compl_zeroAt,
    HasUnitCoherence.oneAt_eq_compl_zeroAt, Skeleton.zeroAt_coe (i ⊔ j), Skeleton.coe_sup,
    IMonoid.compl_add, Skeleton.zeroAt_coe i, Skeleton.zeroAt_coe j]

/-! ### Section 3: Compatibility of Multiplication with `AddLE` -/

/-- `AddLE` is a partial order on any `MKAlgebra A`. -/
theorem MKAlgebra.isPartialOrder_addLE (A : Type*) [IUband A] [MKAlgebra A] :
    IsPartialOrder A AddLE := inferInstance

/-- Multiplication preserves the additive absorption order `AddLE` in any `MKAlgebra A`. -/
theorem AddLE.mul {A : Type*} [IUband A] [MKAlgebra A] {x u y v : A}
    (hx : AddLE x u) (hy : AddLE y v) : AddLE (x * y) (u * v) := by
  rw [addLE_iff] at hx hy ⊢
  calc x * y + u * v = x * y + (x + u) * v := by rw [hx]
    _ = x * y + (x * v + xᶜ * u * v) := by
        rw [IsRightParadistributive.add_mul_eq_mul_add_compl_mul]
    _ = x * (y + v) + xᶜ * u * v := by
        rw [← IMonoid.add_assoc, ← IsLeftDistributiveIUband.mul_add]
    _ = (x + u) * v := by rw [hy, ← IsRightParadistributive.add_mul_eq_mul_add_compl_mul]
    _ = u * v := by rw [hx]

/-- In any `MKAlgebra A`, `x * oneAt y ≤ oneAt y * x`. -/
theorem mul_oneAt_addLE_oneAt_mul {A : Type*} [IUband A] [MKAlgebra A] (x y : A) :
    AddLE (x * oneAt y) (oneAt y * x) := by
  have hx1 : AddLE x (oneAt x) := by
    rw [addLE_iff, oneAt_def, ← IMonoid.add_assoc, IUband.add_self]
  have hle : AddLE (x * (oneAt y * x)) (oneAt x * (oneAt y * x)) :=
    AddLE.mul hx1 (IUband.add_self (oneAt y * x))
  have h1 : x * (oneAt y * x) = x * oneAt y := by
    rw [← mul_assoc, IsLeftRegularSemigroup.mul_mul_self]
  have h2 : oneAt x * (oneAt y * x) = oneAt y * x := by
    rw [← mul_assoc, HasLocalUnitComm.oneAt_mul_comm x y, mul_assoc, HasLocalUnits.oneAt_mul]
  rwa [h1, h2] at hle

/-! ### Section 4: Congruence `kerI`, Principal Upsets `Upset`, and Quotient Isomorphism -/

/-- The kernel congruence `kerI i := Cg_A(oneAt i, 1)` associated to `i : Skeleton A`. -/
@[expose] def kerI {A : Type*} [IUband A] (i : Skeleton A) :
    iUbandLang.Congruence A :=
  Congruence.principal (L := iUbandLang) (oneAt (i : A)) 1

theorem kerI_def {A : Type*} [IUband A] (i : Skeleton A) :
    kerI i = Congruence.principal (L := iUbandLang) (oneAt (i : A)) 1 := rfl

private lemma skeleton_compl_eq_oneAt {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    (i : A)ᶜ = oneAt (i : A) := by
  rw [HasUnitCoherence.oneAt_eq_compl_zeroAt, Skeleton.zeroAt_coe]

theorem compl_oneAt_skeleton {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    (oneAt (i : A))ᶜ = (i : A) := by
  rw [← skeleton_compl_eq_oneAt, IMonoid.compl_compl]

/-- `kerI i` coincides with the principal congruence `Cg_A(i, 0)`. -/
theorem kerI_eq_principal_zero {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    kerI i = Congruence.principal (L := iUbandLang) (i : A) 0 := by
  rw [kerI_def, ← unitPairCong_def, unitPairCong_eq_principal_compl_zero, compl_oneAt_skeleton]

/-- Multiplicative characterization of `kerI i`: `kerI i x y ↔ oneAt i * x = oneAt i * y`. -/
theorem kerI_rel_mul {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) (x y : A) :
    kerI i x y ↔ oneAt (i : A) * x = oneAt (i : A) * y := by
  rw [kerI_def, ← unitPairCong_def, unitPairCong_rel]

/-- Additive characterization of `kerI i`: `kerI i x y ↔ (i : A) + x = (i : A) + y`. -/
@[simp] theorem kerI_rel {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) (x y : A) :
    kerI i x y ↔ (i : A) + x = (i : A) + y := by
  rw [kerI_rel_mul, ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul,
    ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe]

/-- Monotonicity of kernel congruences: `i ≤ j` implies `kerI i ≤ kerI j`. -/
theorem kerI_mono {A : Type*} [IUband A] [MKAlgebra A] {i j : Skeleton A} (hij : i ≤ j) :
    kerI i ≤ kerI j := by
  rw [kerI_eq_principal_zero, Congruence.principal_le_iff, kerI_rel, IMonoid.add_zero]
  rw [Skeleton.coe_le_coe, addLE_iff] at hij
  calc (j : A) + (i : A) = zeroAt (j : A) + zeroAt (i : A) := by
        rw [Skeleton.zeroAt_coe j, Skeleton.zeroAt_coe i]
    _ = zeroAt (i : A) + zeroAt (j : A) := zeroAt_add_comm_of_hasLocalUnitComm (j : A) (i : A)
    _ = (j : A) := by rw [Skeleton.zeroAt_coe j, Skeleton.zeroAt_coe i, hij]

private lemma add_add_self_mk {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    a + b + a = a + b :=
  IMonoid.compl_injective <| by simp only [IMonoid.compl_add, IsLeftRegularSemigroup.mul_mul_self]

theorem addLE_oneAt {A : Type*} [IUband A] (a : A) : AddLE a (oneAt a) := by
  rw [addLE_iff, oneAt_def, ← IMonoid.add_assoc, IUband.add_self]

theorem skeleton_add_compl_mem {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A)
    {x : A} (hx : AddLE (i : A) x) : AddLE (i : A) xᶜ := by
  rw [addLE_iff] at hx ⊢; apply IMonoid.compl_injective
  calc ((i : A) + xᶜ)ᶜ = oneAt (i : A) * x := by
        rw [IMonoid.compl_add, IMonoid.compl_compl, skeleton_compl_eq_oneAt]
    _ = (i : A) + x := by
        rw [← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe]
    _ = xᶜᶜ := by rw [hx, IMonoid.compl_compl]

theorem mul_oneAt_skeleton_eq_of_addLE {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) {x : A} (hx : AddLE (i : A) x) : x * oneAt (i : A) = x := by
  have hxc : (i : A) + xᶜ = xᶜ := addLE_iff.mp (skeleton_add_compl_mem i hx)
  apply IMonoid.compl_injective
  calc (x * oneAt (i : A))ᶜ = ((i : A) + xᶜ) + (i : A) := by
        rw [IMonoid.compl_mul, compl_oneAt_skeleton, hxc]
    _ = xᶜ := by rw [add_add_self_mk, hxc]

theorem mul_skeleton_eq_zeroAt {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) {x : A} (hx : AddLE (i : A) x) : x * (i : A) = zeroAt x := by
  have h1 : AddLE (zeroAt x) (x * (i : A)) := by
    rw [zeroAt_def]; exact AddLE.mul (IUband.add_self x) (IMonoid.zero_addLE (i : A))
  have h2 : AddLE (x * (i : A)) x := by
    rw [addLE_iff]
    calc x * (i : A) + x = x * ((i : A) + x) := by
          rw [IsLeftDistributiveIUband.mul_add, IsBand.mul_self]
      _ = x := by rw [addLE_iff.mp hx, IsBand.mul_self]
  have h3 : AddLE (x * (i : A)) (zeroAt x) := by
    have hm := AddLE.mul h2 (IUband.add_self (0 : A))
    rwa [mul_assoc, ← zeroAt_def (i : A), Skeleton.zeroAt_coe, ← zeroAt_def x] at hm
  exact @Std.Antisymm.antisymm A AddLE inferInstance _ _ h3 h1

/-- Principal upset `↑i = {x : A // AddLE (i : A) x}` in an `MKAlgebra A`. -/
@[ext] structure Upset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) : Type _ where
  /-- Underlying element of `A` lying above `(i : A)`. -/
  val : A
  /-- Order membership `AddLE (i : A) val`. -/
  le_val : AddLE (i : A) val
  deriving DecidableEq

/-- Canonical coercion from `Upset i` to `A`. -/
instance instCoeOutUpset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    CoeOut (Upset i) A := ⟨Upset.val⟩
theorem Upset.coe_injective {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Function.Injective (fun x : Upset i ↦ (x : A)) := fun _ _ h ↦ Upset.ext h
@[simp] theorem Upset.coe_inj {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    {x y : Upset i} : (x : A) = (y : A) ↔ x = y := (Upset.coe_injective i).eq_iff

/-- `IUband` structure on `Upset i` with `0 := i`, `1 := oneAt i`, and restricted `+`, `*`, `ᶜ`.
-/
instance instIUbandUpset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    IUband (Upset i) where
  mul x y := ⟨(x : A) * (y : A), by
    have hm := AddLE.mul x.le_val y.le_val; rwa [IsBand.mul_self] at hm⟩
  one := ⟨oneAt (i : A), addLE_oneAt (i : A)⟩
  add x y := ⟨(x : A) + (y : A), by rw [addLE_iff, ← IMonoid.add_assoc, addLE_iff.mp x.le_val]⟩
  zero := ⟨(i : A), IUband.add_self (i : A)⟩
  compl x := ⟨(x : A)ᶜ, skeleton_add_compl_mem i x.le_val⟩
  mul_assoc x y z := Upset.ext (mul_assoc (x : A) (y : A) (z : A))
  one_mul x := Upset.ext <| by
    calc oneAt (i : A) * (x : A) = zeroAt (i : A) + (x : A) :=
          (HasLeftCoherence.zeroAt_add_eq_oneAt_mul (i : A) (x : A)).symm
      _ = (x : A) := by rw [Skeleton.zeroAt_coe, addLE_iff.mp x.le_val]
  mul_one x := Upset.ext (mul_oneAt_skeleton_eq_of_addLE i x.le_val)
  compl_compl x := Upset.ext (IMonoid.compl_compl (x : A))
  zero_eq_compl_one := Upset.ext (compl_oneAt_skeleton i).symm
  add_eq_compl_mul_compl x y := Upset.ext (IMonoid.add_eq_compl_mul_compl (x : A) (y : A))
  mul_idem x := Upset.ext (IsBand.mul_self (x : A))

section UpsetCoeSimp
variable {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
@[simp] theorem Upset.coe_zero : ((0 : Upset i) : A) = (i : A) := rfl
@[simp] theorem Upset.coe_one : ((1 : Upset i) : A) = oneAt (i : A) := rfl
@[simp] theorem Upset.coe_add (x y : Upset i) : ((x + y : Upset i) : A) = (x : A) + (y : A) := rfl
@[simp] theorem Upset.coe_mul (x y : Upset i) : ((x * y : Upset i) : A) = (x : A) * (y : A) := rfl
@[simp] theorem Upset.coe_compl (x : Upset i) : ((xᶜ : Upset i) : A) = (x : A)ᶜ := rfl
@[simp] theorem Upset.coe_oneAt (x : Upset i) : ((oneAt x : Upset i) : A) = oneAt (x : A) := by
  rw [oneAt_def, Upset.coe_add, Upset.coe_one, oneAt_def, ← IMonoid.add_assoc]
  calc (x : A) + (i : A) + 1 = ((i : A) + (x : A) + (i : A)) + 1 := by rw [addLE_iff.mp x.le_val]
    _ = (x : A) + 1 := by rw [add_add_self_mk, addLE_iff.mp x.le_val]
@[simp] theorem Upset.coe_zeroAt (x : Upset i) : ((zeroAt x : Upset i) : A) = zeroAt (x : A) := by
  rw [zeroAt_def, Upset.coe_mul, Upset.coe_zero]; exact mul_skeleton_eq_zeroAt i x.le_val
theorem Upset.addLE_iff {x y : Upset i} : AddLE x y ↔ AddLE (x : A) (y : A) := by
  rw [_root_.Papers.arxiv_2503_10816.addLE_iff, Upset.ext_iff, Upset.coe_add,
    _root_.Papers.arxiv_2503_10816.addLE_iff]
end UpsetCoeSimp

/-- Surjective `iUbandLang`-homomorphism `x ↦ ⟨(i : A) + x, ...⟩` from `A` onto `Upset i`. -/
@[expose] def upsetHom {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    A →[iUbandLang] Upset i :=
  IMonoid.mkHom (fun x ↦ ⟨(i : A) + x, by rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self]⟩)
    (fun x y ↦ Upset.ext <| by
      change (i : A) + x * y = ((i : A) + x) * ((i : A) + y)
      rw [← Skeleton.zeroAt_coe i, HasLeftCoherence.zeroAt_add_eq_oneAt_mul,
        HasLeftCoherence.zeroAt_add_eq_oneAt_mul, HasLeftCoherence.zeroAt_add_eq_oneAt_mul,
        ← mul_assoc (oneAt (i : A) * x) (oneAt (i : A)) y,
        IsLeftRegularSemigroup.mul_mul_self (oneAt (i : A)) x, mul_assoc])
    (Upset.ext (oneAt_def (i : A)).symm)
    (fun x ↦ Upset.ext <| by
      change (i : A) + xᶜ = ((i : A) + x)ᶜ
      rw [IMonoid.compl_add, skeleton_compl_eq_oneAt,
        ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe])

@[simp] theorem coe_upsetHom_apply {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A)
    (x : A) : (upsetHom i x : A) = (i : A) + x := rfl

/-- `upsetHom i : A →[iUbandLang] Upset i` is surjective. -/
theorem upsetHom_surjective {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Function.Surjective (upsetHom i) := fun y ↦ ⟨(y : A), Upset.ext (addLE_iff.mp y.le_val)⟩

/-- `Upset i` is an `MKAlgebra` as a surjective homomorphic image of `A`. -/
instance instMKAlgebraUpset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    MKAlgebra (Upset i) := MKAlgebra.of_surjective (upsetHom i) (upsetHom_surjective i)

/-- The kernel congruence of `upsetHom i` coincides with `kerI i`. -/
theorem ker_upsetHom {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Congruence.ker (upsetHom i) = kerI i := by
  ext x y; simp only [Congruence.ker_rel, kerI_rel, Upset.ext_iff, coe_upsetHom_apply]

/-- Canonical `iUbandLang`-isomorphism `Upset i ≃[iUbandLang] (kerI i).Quotient`. -/
@[expose] noncomputable def upsetEquivQuotient {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) : Upset i ≃[iUbandLang] (kerI i).Quotient :=
  (Language.Equiv.ofBijective ((kerI i).lift (upsetHom i) (ker_upsetHom i).ge)
    ⟨(Congruence.injective_lift_iff _).mpr (ker_upsetHom i).symm,
     (Congruence.surjective_lift_iff _).mpr (upsetHom_surjective i)⟩).symm

@[simp] theorem upsetEquivQuotient_symm_toQuotient {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) (x : A) :
    (upsetEquivQuotient i).symm ((kerI i).toQuotient x) = upsetHom i x := rfl

@[simp] theorem upsetEquivQuotient_upsetHom {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) (x : A) :
    upsetEquivQuotient i (upsetHom i x) = (kerI i).toQuotient x :=
  (upsetEquivQuotient i).symm.injective (by simp)

/-- `kerI i` is the identity congruence `⊥` if and only if `i = ⊥`. -/
@[simp] theorem kerI_eq_bot_iff {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A} :
    kerI i = ⊥ ↔ i = ⊥ := by
  refine ⟨fun h ↦ Skeleton.ext ?_, fun h ↦ ?_⟩
  · have hi0 : kerI i (i : A) 0 := by rw [kerI_rel, IMonoid.add_zero, IUband.add_self]
    exact Congruence.bot_rel.mp (h ▸ hi0)
  · subst h; rw [kerI_eq_principal_zero, Skeleton.coe_bot, Congruence.principal_self]

/-! ### Section 5: Intervals, Principal Boolean Component, and Boolean Fiber Decomposition -/

/-- Commutativity of addition on elements bounded above by a common element in an `MKAlgebra A`:
if `AddLE x u` and `AddLE y u`, then `x + y = y + x`. -/
theorem add_comm_of_addLE {A : Type*} [IUband A] [MKAlgebra A] {x y u : A}
    (hx : AddLE x u) (hy : AddLE y u) : x + y = y + x := by
  have h1 : ∀ a b : A, AddLE a u → AddLE b u → a + b = zeroAt a + b + a := fun a b ha hb ↦ by
    have hau : a * u = a := mul_eq_left_of_addLE ha
    calc a + b = aᶜ * b + a * u := by rw [add_eq_compl_mul_add_of_isLeftParacommutative, hau]
      _ = aᶜ * b + a * (b + u) := by rw [addLE_iff.mp hb]
      _ = (aᶜ * b + a * b) + a * u := by
          rw [IsLeftDistributiveIUband.mul_add, IMonoid.add_assoc]
      _ = (a * b + aᶜ * b) + a * u := by rw [IsLeftOrthocommutative.mul_add_compl_mul_comm]
      _ = zeroAt a + b + a := by
          rw [← HasLeftDecomposition.oneAt_mul_eq, hau, ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul]
  calc x + y = zeroAt x + y + x := h1 x y hx hy
    _ = zeroAt y + x + y := zeroAt_add_add_comm_of_hasLocalComm x y
    _ = y + x := (h1 y x hy hx).symm

/-- Closed interval `[a, b] = {x : A // AddLE a x ∧ AddLE x b}` in an `IUband A`. -/
@[expose] def MKInterval {A : Type*} [IUband A] (a b : A) : Type _ :=
  {x : A // AddLE a x ∧ AddLE x b}

/-- `MKInterval a b` is nonempty if and only if `AddLE a b`. -/
theorem nonempty_mkInterval_iff {A : Type*} [IUband A] {a b : A} :
    Nonempty (MKInterval a b) ↔ AddLE a b :=
  ⟨fun ⟨x⟩ ↦ IsTrans.trans _ _ _ x.2.1 x.2.2, fun h ↦ ⟨⟨a, IUband.add_self a, h⟩⟩⟩

/-- Join-semilattice structure on any interval `MKInterval a b` of an `MKAlgebra A`. -/
instance instSemilatticeSupMKInterval {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    SemilatticeSup (MKInterval a b) where
  le x y := AddLE x.1 y.1
  lt x y := AddLE x.1 y.1 ∧ ¬ AddLE y.1 x.1
  sup x y := ⟨x.1 + y.1,
    by rw [addLE_iff, ← IMonoid.add_assoc, addLE_iff.mp x.2.1],
    by rw [addLE_iff, IMonoid.add_assoc, addLE_iff.mp y.2.2, addLE_iff.mp x.2.2]⟩
  le_refl x := IUband.add_self x.1
  le_trans _ _ _ hxy hyz := IsTrans.trans _ _ _ hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := Subtype.ext <|
    @Std.Antisymm.antisymm A AddLE inferInstance x.1 y.1 hxy hyx
  le_sup_left x y := by
    change AddLE x.1 (x.1 + y.1); rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self]
  le_sup_right x y := by
    change AddLE y.1 (x.1 + y.1)
    rw [addLE_iff, add_comm_of_addLE x.2.2 y.2.2, ← IMonoid.add_assoc, IUband.add_self]
  sup_le x y z hxz hyz := by
    change AddLE (x.1 + y.1) z.1; rw [addLE_iff] at hxz hyz ⊢; rw [IMonoid.add_assoc, hyz, hxz]

/-- Multiplicative closure of any interval `MKInterval a b` in an `MKAlgebra A`. -/
instance instMulMKInterval {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    Mul (MKInterval a b) where
  mul x y := ⟨x.1 * y.1,
    by have h := AddLE.mul x.2.1 y.2.1; rwa [IsBand.mul_self] at h,
    by have h := AddLE.mul x.2.2 y.2.2; rwa [IsBand.mul_self] at h⟩

@[simp] theorem MKInterval.coe_le_coe {A : Type*} [IUband A] [MKAlgebra A] {a b : A}
    {x y : MKInterval a b} : x ≤ y ↔ AddLE x.1 y.1 := Iff.rfl
@[simp] theorem MKInterval.coe_sup {A : Type*} [IUband A] [MKAlgebra A] {a b : A}
    (x y : MKInterval a b) : (x ⊔ y).1 = x.1 + y.1 := rfl
@[simp] theorem MKInterval.coe_mul {A : Type*} [IUband A] [MKAlgebra A] {a b : A}
    (x y : MKInterval a b) : (x * y).1 = x.1 * y.1 := rfl

/-- When `AddLE a b`, `MKInterval a b` is a `BoundedOrder` with `⊥ = a` and `⊤ = b`. -/
@[instance_reducible] def MKInterval.boundedOrder {A : Type*} [IUband A] [MKAlgebra A] {a b : A}
    (hab : AddLE a b) : BoundedOrder (MKInterval a b) where
  bot := ⟨a, IUband.add_self a, hab⟩; bot_le x := x.2.1
  top := ⟨b, hab, IUband.add_self b⟩; le_top x := x.2.2

/-- The greatest element `⟨b, hab, IUband.add_self b⟩` is a multiplicative right-unit on
`MKInterval a b`. -/
theorem MKInterval.mul_top {A : Type*} [IUband A] [MKAlgebra A] {a b : A} (hab : AddLE a b)
    (x : MKInterval a b) : x * ⟨b, hab, IUband.add_self b⟩ = x :=
  Subtype.ext (mul_eq_left_of_addLE x.2.2)

/-- Every `iUbandLang.Substructure` of an `IUband A` inherits an `IUband` structure. -/
instance instIUbandSubstructure {A : Type*} [IUband A] (S : iUbandLang.Substructure A) :
    IUband S where
  mul x y := ⟨x.1 * y.1, S.fun_mem iUbandMulFunc ![x.1, y.1] fun i ↦ by
    fin_cases i <;> [exact x.2; exact y.2]⟩
  one := ⟨1, S.fun_mem iUbandOneFunc Fin.elim0 fun i ↦ Fin.elim0 i⟩
  add x y := ⟨x.1 + y.1, S.fun_mem iUbandAddFunc ![x.1, y.1] fun i ↦ by
    fin_cases i <;> [exact x.2; exact y.2]⟩
  zero := ⟨0, S.fun_mem iUbandZeroFunc Fin.elim0 fun i ↦ Fin.elim0 i⟩
  compl x := ⟨x.1ᶜ, S.fun_mem iUbandComplFunc ![x.1] fun i ↦ by fin_cases i; exact x.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  compl_compl x := Subtype.ext (IMonoid.compl_compl x.1)
  zero_eq_compl_one := Subtype.ext IMonoid.zero_eq_compl_one
  add_eq_compl_mul_compl x y := Subtype.ext (IMonoid.add_eq_compl_mul_compl x.1 y.1)
  mul_idem x := Subtype.ext (IsBand.mul_self x.1)

/-- `Substructure.inducedStructure` agrees with `CompatibleIMonoidStructure` on every
`iUbandLang.Substructure A`. -/
instance instCompatibleIMonoidStructureSubstructure {A : Type*} [IUband A]
    (S : iUbandLang.Substructure A) : CompatibleIMonoidStructure S :=
  ⟨fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl,
   fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩

/-- Every `iUbandLang.Substructure` of an `MKAlgebra A` is an `MKAlgebra`. -/
instance instMKAlgebraSubstructure {A : Type*} [IUband A] [MKAlgebra A]
    (S : iUbandLang.Substructure A) : MKAlgebra S := MKAlgebra.of_embedding S.subtype

/-- The interval `[0, 1]` as an `iUbandLang.Substructure A` of any `MKAlgebra A`. -/
@[expose] def principalBoolSubalgebra (A : Type*) [IUband A] [MKAlgebra A] :
    iUbandLang.Substructure A where
  carrier := {x : A | AddLE 0 x ∧ AddLE x 1}
  fun_mem := fun {_} f x hx ↦ by
    cases f
    · exact ⟨IUband.add_self 0, IMonoid.zero_addLE 1⟩
    · exact ⟨IMonoid.zero_addLE 1, IUband.add_self 1⟩
    · refine ⟨IMonoid.zero_addLE _, ?_⟩
      change AddLE (x 0)ᶜ 1
      rw [addLE_iff, ← oneAt_def, ← hasUnitCoherence_iff_oneAt_compl.mp inferInstance (x 0),
        oneAt_def, ← addLE_iff]
      exact (hx 0).2
    · refine ⟨IMonoid.zero_addLE _, ?_⟩
      change AddLE (x 0 + x 1) 1
      rw [addLE_iff, IMonoid.add_assoc, addLE_iff.mp (hx 1).2, addLE_iff.mp (hx 0).2]
    · refine ⟨IMonoid.zero_addLE _, ?_⟩
      change AddLE (x 0 * x 1) 1
      have h := AddLE.mul (hx 0).2 (hx 1).2; rwa [mul_one] at h

@[simp] theorem mem_principalBoolSubalgebra_iff {A : Type*} [IUband A] [MKAlgebra A] {x : A} :
    x ∈ principalBoolSubalgebra A ↔ AddLE x 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨IMonoid.zero_addLE x, h⟩⟩
theorem mem_principalBoolSubalgebra_iff_oneAt {A : Type*} [IUband A] [MKAlgebra A] {x : A} :
    x ∈ principalBoolSubalgebra A ↔ oneAt x = 1 := by
  rw [mem_principalBoolSubalgebra_iff, addLE_one_iff]
private theorem mem_principalBoolSubalgebra_iff_mul_zero {A : Type*} [IUband A] [MKAlgebra A]
    {x : A} : x ∈ principalBoolSubalgebra A ↔ x * 0 = 0 := by
  rw [mem_principalBoolSubalgebra_iff_oneAt, ← zeroAt_def]
  exact ⟨fun h ↦ by rw [zeroAt_eq_compl_oneAt_of_hasUnitCoherence, h, IMonoid.compl_one],
    fun h ↦ by rw [HasUnitCoherence.oneAt_eq_compl_zeroAt, h, IMonoid.compl_zero]⟩

/-- The *principal Boolean component* `PrincipalBool A := [0, 1]` of an `MKAlgebra A`. -/
abbrev PrincipalBool (A : Type*) [IUband A] [MKAlgebra A] : Type _ :=
  ↥(principalBoolSubalgebra A)

private lemma rightBounded_mul_comm {M : Type*} [IUband M] [MKAlgebra M]
    [IsRightBoundedIUband M] (x y : M) : x * y = y * x := by
  have hone : ∀ z : M, oneAt z = 1 := fun z ↦ by rw [oneAt_def, add_one_of_isRightBoundedIUband]
  calc x * y = oneAt y * (x * y) := by rw [hone, one_mul]
    _ = oneAt x * (y * x) := HasLocalComm.oneAt_mul_mul_comm x y
    _ = y * x := by rw [hone, one_mul]
private lemma rightBounded_add_comm {M : Type*} [IUband M] [MKAlgebra M]
    [IsRightBoundedIUband M] (x y : M) : x + y = y + x :=
  IMonoid.compl_injective <| by rw [IMonoid.compl_add, IMonoid.compl_add, rightBounded_mul_comm]
private lemma rightBounded_addLE_iff_mul {M : Type*} [IUband M] [MKAlgebra M]
    [IsRightBoundedIUband M] {a b : M} : AddLE a b ↔ a * b = a :=
  ⟨mul_eq_left_of_addLE, fun h ↦ by
    rw [addLE_iff, rightBounded_add_comm, ← h, rightBounded_mul_comm a b,
      add_mul_self_of_hasLeftAbsorption]⟩

/-- Canonical `BooleanAlgebra` structure on any right-bounded `MKAlgebra`, with `⊔ = +`,
`⊓ = *`, `≤ = AddLE`, `⊥ = 0`, `⊤ = 1`, and `ᶜ = ᶜ`. -/
@[instance_reducible] def booleanAlgebraOfRightBounded (M : Type*) [IUband M] [MKAlgebra M]
    [IsRightBoundedIUband M] : BooleanAlgebra M where
  sup := (· + ·); inf := (· * ·); le := AddLE; lt a b := AddLE a b ∧ ¬ AddLE b a
  top := 1; bot := 0; compl := Compl.compl; sdiff x y := x * yᶜ; himp x y := y + xᶜ
  le_refl := IUband.add_self; le_trans _ _ _ := IsTrans.trans _ _ _
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hab hba := @Std.Antisymm.antisymm _ AddLE inferInstance _ _ hab hba
  le_sup_left _ _ := by rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self]
  le_sup_right a b := by
    rw [addLE_iff, rightBounded_add_comm a b, ← IMonoid.add_assoc, IUband.add_self]
  sup_le _ _ _ hac hbc := by rw [addLE_iff] at hac hbc ⊢; rw [IMonoid.add_assoc, hbc, hac]
  inf_le_left _ _ := by rw [addLE_iff, rightBounded_add_comm, add_mul_self_of_hasLeftAbsorption]
  inf_le_right a b := by
    rw [addLE_iff, rightBounded_add_comm, rightBounded_mul_comm a b,
      add_mul_self_of_hasLeftAbsorption]
  le_inf _ _ _ hab hac := by
    rw [rightBounded_addLE_iff_mul] at hab hac ⊢; rw [← mul_assoc, hab, hac]
  le_sup_inf x y z := by
    change AddLE ((x + y) * (x + z)) (x + y * z)
    rw [← add_mul_of_leftDistributive]; exact IUband.add_self _
  inf_compl_le_bot x := by
    change AddLE (x * xᶜ) 0
    have h : x * xᶜ = 0 := by
      rw [← botAt_def, ← zeroAt_eq_botAt_of_isLocallyComplemented, zeroAt_def,
        IsRightBoundedIUband.mul_zero]
    rw [addLE_iff, h, IMonoid.zero_add]
  top_le_sup_compl x := by
    change AddLE 1 (x + xᶜ)
    have h : x + xᶜ = 1 := by
      rw [← topAt_def, ← IsLocallyComplemented.oneAt_eq_topAt, oneAt_def,
        add_one_of_isRightBoundedIUband]
    rw [addLE_iff, h, IUband.add_self]
  le_top a := by rw [addLE_iff, add_one_of_isRightBoundedIUband]
  bot_le := IMonoid.zero_addLE; sdiff_eq _ _ := rfl; himp_eq _ _ := rfl

/-- `PrincipalBool A` is right-bounded (`x * 0 = 0`). -/
instance instIsRightBoundedIUbandPrincipalBool {A : Type*} [IUband A] [MKAlgebra A] :
    IsRightBoundedIUband (PrincipalBool A) :=
  ⟨fun x ↦ Subtype.ext (mem_principalBoolSubalgebra_iff_mul_zero.mp x.2)⟩

/-- `BooleanAlgebra` structure on `PrincipalBool A` with `⊔ = +`, `⊓ = *`, `≤ = AddLE`,
`⊥ = 0`, `⊤ = 1`, and `ᶜ = ᶜ`. -/
@[instance_reducible] instance instBooleanAlgebraPrincipalBool {A : Type*} [IUband A]
    [MKAlgebra A] : BooleanAlgebra (PrincipalBool A) :=
  booleanAlgebraOfRightBounded (PrincipalBool A)

section PrincipalBoolCoeSimp
variable {A : Type*} [IUband A] [MKAlgebra A]
@[simp] theorem PrincipalBool.coe_zero : ((0 : PrincipalBool A) : A) = 0 := rfl
@[simp] theorem PrincipalBool.coe_one : ((1 : PrincipalBool A) : A) = 1 := rfl
@[simp] theorem PrincipalBool.coe_add (x y : PrincipalBool A) :
    ((x + y : PrincipalBool A) : A) = (x : A) + (y : A) := rfl
@[simp] theorem PrincipalBool.coe_mul (x y : PrincipalBool A) :
    ((x * y : PrincipalBool A) : A) = (x : A) * (y : A) := rfl
@[simp] theorem PrincipalBool.coe_compl (x : PrincipalBool A) :
    ((xᶜ : PrincipalBool A) : A) = (x : A)ᶜ := rfl
@[simp] theorem PrincipalBool.coe_oneAt (x : PrincipalBool A) :
    ((oneAt x : PrincipalBool A) : A) = oneAt (x : A) := by
  rw [oneAt_def, PrincipalBool.coe_add, PrincipalBool.coe_one, oneAt_def]
@[simp] theorem PrincipalBool.coe_zeroAt (x : PrincipalBool A) :
    ((zeroAt x : PrincipalBool A) : A) = zeroAt (x : A) := by
  rw [zeroAt_def, PrincipalBool.coe_mul, PrincipalBool.coe_zero, zeroAt_def]
end PrincipalBoolCoeSimp

/-- Canonical `iUbandLang`-isomorphism `PrincipalBool A ≃[iUbandLang] BooleanIUband
(PrincipalBool A)` relative to `Substructure.inducedStructure`. -/
def principalBoolEquivBooleanIUband (A : Type*) [IUband A] [MKAlgebra A] :
    PrincipalBool A ≃[iUbandLang] BooleanIUband (PrincipalBool A) :=
  IMonoid.mkEquiv (BooleanIUband.equivBool (PrincipalBool A)).symm
    (fun _ _ ↦ BooleanIUband.ext rfl) (BooleanIUband.ext rfl) (fun _ ↦ BooleanIUband.ext rfl)

/-- An `iUbandLang`-substructure `S` of `A` is contained in `principalBoolSubalgebra A` if and
only if every `x : S` satisfies `(x : A) * 0 = 0`. -/
theorem le_principalBoolSubalgebra_iff_forall_mul_zero {A : Type*} [IUband A] [MKAlgebra A]
    (S : iUbandLang.Substructure A) :
    S ≤ principalBoolSubalgebra A ↔ ∀ x : S, (x : A) * 0 = 0 :=
  ⟨fun h x ↦ mem_principalBoolSubalgebra_iff_mul_zero.mp (h x.2),
   fun h x hx ↦ mem_principalBoolSubalgebra_iff_mul_zero.mpr (h ⟨x, hx⟩)⟩

/-- Maximality of `principalBoolSubalgebra A`: an `iUbandLang`-substructure `S` of `A` satisfies
`S ≤ principalBoolSubalgebra A` if and only if `S` belongs to the Boolean variety `baCloseds`. -/
theorem le_principalBoolSubalgebra_iff_mem_baCloseds {A : Type u} [IUband A] [MKAlgebra A]
    (S : iUbandLang.Substructure A) :
    S ≤ principalBoolSubalgebra A ↔
      Bundled.of (c := iUbandLang.Structure) S ∈
        (baCloseds.{u} : Set (Bundled.{u} iUbandLang.Structure)) := by
  have hstr : @instStructureIMonoid S _ = Substructure.inducedStructure :=
    iUbandLang_structure_eq_of_compatible _ _
  have hbun : Bundled.of (c := iUbandLang.Structure) S =
      @Bundled.of iUbandLang.Structure S (@instStructureIMonoid S _) :=
    congrArg (fun s ↦ (⟨S, s⟩ : Bundled.{u} iUbandLang.Structure)) hstr.symm
  rw [hbun, le_principalBoolSubalgebra_iff_forall_mul_zero]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hrb : IsRightBoundedIUband S := ⟨fun x ↦ Subtype.ext (h x)⟩
    exact ((MKAlgebra.booleanAlgebra_tfae S).out 6 2).mp hrb
  · have hrb : IsRightBoundedIUband S := ((MKAlgebra.booleanAlgebra_tfae S).out 2 6).mp h
    exact congrArg Subtype.val (@IsRightBoundedIUband.mul_zero S _ hrb x)

/-- Underlying interval set `B_i = [i, oneAt i]` of the fiber over `i : Skeleton A`. -/
@[expose] def fiberSet {A : Type*} [IUband A] (i : Skeleton A) : Set A :=
  {a : A | AddLE (i : A) a ∧ AddLE a (oneAt (i : A))}

/-- The *Boolean fiber* `Fiber i := {a : A // a ∈ fiberSet i}` over `i : Skeleton A`. -/
@[ext] structure Fiber {A : Type*} [IUband A] (i : Skeleton A) : Type _ where
  /-- Underlying element of `A` lying in `fiberSet i`. -/
  val : A
  /-- Fiber membership `(i : A) ≤ val ≤ oneAt (i : A)`. -/
  mem_fiberSet : val ∈ fiberSet i
  deriving DecidableEq

/-- Canonical coercion from `Fiber i` to `A`. -/
instance instCoeOutFiber {A : Type*} [IUband A] (i : Skeleton A) : CoeOut (Fiber i) A :=
  ⟨Fiber.val⟩
theorem Fiber.coe_injective {A : Type*} [IUband A] (i : Skeleton A) :
    Function.Injective (fun x : Fiber i ↦ (x : A)) := fun _ _ h ↦ Fiber.ext h
@[simp] theorem Fiber.coe_inj {A : Type*} [IUband A] {i : Skeleton A} {x y : Fiber i} :
    (x : A) = (y : A) ↔ x = y := (Fiber.coe_injective i).eq_iff

private lemma zeroAt_eq_of_mem_fiberSet {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    {a : A} (ha : a ∈ fiberSet i) : zeroAt a = (i : A) := by
  have h1 : AddLE (i : A) (zeroAt a) := by
    have hm := AddLE.mul ha.1 (IUband.add_self (0 : A))
    rwa [← zeroAt_def (i : A), Skeleton.zeroAt_coe, ← zeroAt_def a] at hm
  have h2 : AddLE (zeroAt a) (i : A) := by
    have hm := AddLE.mul ha.2 (IUband.add_self (0 : A))
    rwa [← zeroAt_def a, ← zeroAt_def (oneAt (i : A)), zeroAt_oneAt, Skeleton.zeroAt_coe] at hm
  exact @Std.Antisymm.antisymm A AddLE inferInstance _ _ h2 h1

/-- Membership in the fiber `fiberSet i` characterizes the local zero `zeroAt a = (i : A)`. -/
@[simp] theorem mem_fiberSet_iff {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A} {a : A} :
    a ∈ fiberSet i ↔ zeroAt a = (i : A) := by
  refine ⟨zeroAt_eq_of_mem_fiberSet, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [← h]; exact zeroAt_add_of_hasLocalUnits a
  · rw [← h, oneAt_zeroAt]; exact addLE_oneAt a

/-- Membership in `fiberSet i` is equivalent to `zeroAtSkeleton a = i`. -/
theorem mem_fiberSet_iff_zeroAtSkeleton {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    {a : A} : a ∈ fiberSet i ↔ zeroAtSkeleton a = i := by
  rw [mem_fiberSet_iff, ← Skeleton.coe_inj, coe_zeroAtSkeleton]

/-- `IUband` structure on `Fiber i` with `0 := i`, `1 := oneAt i`, and restricted `+`, `*`, `ᶜ`.
-/
instance instIUbandFiber {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    IUband (Fiber i) where
  mul x y := ⟨(x : A) * (y : A), ⟨by
    have hm := AddLE.mul x.mem_fiberSet.1 y.mem_fiberSet.1; rwa [IsBand.mul_self] at hm, by
    have hm := AddLE.mul x.mem_fiberSet.2 y.mem_fiberSet.2; rwa [IsBand.mul_self] at hm⟩⟩
  one := ⟨oneAt (i : A), addLE_oneAt (i : A), IUband.add_self (oneAt (i : A))⟩
  add x y := ⟨(x : A) + (y : A), ⟨by
    rw [addLE_iff, ← IMonoid.add_assoc, addLE_iff.mp x.mem_fiberSet.1], by
    rw [addLE_iff, IMonoid.add_assoc, addLE_iff.mp y.mem_fiberSet.2,
      addLE_iff.mp x.mem_fiberSet.2]⟩⟩
  zero := ⟨(i : A), IUband.add_self (i : A), addLE_oneAt (i : A)⟩
  compl x := ⟨(x : A)ᶜ, ⟨skeleton_add_compl_mem i x.mem_fiberSet.1, by
    rw [addLE_iff]; apply IMonoid.compl_injective
    calc ((x : A)ᶜ + oneAt (i : A))ᶜ = (x : A) * (i : A) := by
          rw [IMonoid.compl_add, IMonoid.compl_compl, compl_oneAt_skeleton]
      _ = zeroAt (x : A) := mul_skeleton_eq_zeroAt i x.mem_fiberSet.1
      _ = (i : A) := zeroAt_eq_of_mem_fiberSet x.mem_fiberSet
      _ = (oneAt (i : A))ᶜ := (compl_oneAt_skeleton i).symm⟩⟩
  mul_assoc x y z := Fiber.ext (mul_assoc (x : A) (y : A) (z : A))
  one_mul x := Fiber.ext <| by
    calc oneAt (i : A) * (x : A) = zeroAt (i : A) + (x : A) :=
          (HasLeftCoherence.zeroAt_add_eq_oneAt_mul (i : A) (x : A)).symm
      _ = (x : A) := by rw [Skeleton.zeroAt_coe, addLE_iff.mp x.mem_fiberSet.1]
  mul_one x := Fiber.ext (mul_oneAt_skeleton_eq_of_addLE i x.mem_fiberSet.1)
  compl_compl x := Fiber.ext (IMonoid.compl_compl (x : A))
  zero_eq_compl_one := Fiber.ext (compl_oneAt_skeleton i).symm
  add_eq_compl_mul_compl x y := Fiber.ext (IMonoid.add_eq_compl_mul_compl (x : A) (y : A))
  mul_idem x := Fiber.ext (IsBand.mul_self (x : A))

section FiberCoeSimp
variable {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
@[simp] theorem Fiber.coe_zero : ((0 : Fiber i) : A) = (i : A) := rfl
@[simp] theorem Fiber.coe_one : ((1 : Fiber i) : A) = oneAt (i : A) := rfl
@[simp] theorem Fiber.coe_add (x y : Fiber i) : ((x + y : Fiber i) : A) = (x : A) + (y : A) := rfl
@[simp] theorem Fiber.coe_mul (x y : Fiber i) : ((x * y : Fiber i) : A) = (x : A) * (y : A) := rfl
@[simp] theorem Fiber.coe_compl (x : Fiber i) : ((xᶜ : Fiber i) : A) = (x : A)ᶜ := rfl
@[simp] theorem Fiber.coe_oneAt (x : Fiber i) : ((oneAt x : Fiber i) : A) = oneAt (x : A) := by
  rw [oneAt_def, Fiber.coe_add, Fiber.coe_one, oneAt_def, ← IMonoid.add_assoc]
  calc (x : A) + (i : A) + 1 = ((i : A) + (x : A) + (i : A)) + 1 := by
        rw [addLE_iff.mp x.mem_fiberSet.1]
    _ = (x : A) + 1 := by rw [add_add_self_mk, addLE_iff.mp x.mem_fiberSet.1]
@[simp] theorem Fiber.coe_zeroAt (x : Fiber i) : ((zeroAt x : Fiber i) : A) = zeroAt (x : A) := by
  rw [zeroAt_def, Fiber.coe_mul, Fiber.coe_zero]; exact mul_skeleton_eq_zeroAt i x.mem_fiberSet.1
end FiberCoeSimp

/-- Canonical `iUbandLang`-embedding of `Fiber i` into `Upset i`. -/
def Fiber.embedUpset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Fiber i ↪[iUbandLang] Upset i :=
  IMonoid.mkEmbedding ⟨fun x ↦ ⟨(x : A), x.mem_fiberSet.1⟩, fun _ _ h ↦ Fiber.ext (congrArg
    Upset.val h)⟩ (fun _ _ ↦ Upset.ext rfl) rfl (fun _ ↦ Upset.ext rfl)

/-- Every fiber `Fiber i` is an `MKAlgebra`. -/
instance instMKAlgebraFiber {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    MKAlgebra (Fiber i) := MKAlgebra.of_embedding (Fiber.embedUpset i)

/-- Every fiber `Fiber i` is right-bounded (`x * 0 = 0`). -/
instance instIsRightBoundedIUbandFiber {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    IsRightBoundedIUband (Fiber i) :=
  ⟨fun x ↦ Fiber.ext <| by
    rw [← zeroAt_def x]
    exact (Fiber.coe_zeroAt x).trans (zeroAt_eq_of_mem_fiberSet x.mem_fiberSet)⟩

/-- `BooleanAlgebra` structure on `Fiber i` with `⊔ = +`, `⊓ = *`, `≤ = AddLE`, `⊥ = 0`, `⊤ = 1`,
and `ᶜ = ᶜ`. -/
@[instance_reducible] instance instBooleanAlgebraFiber {A : Type*} [IUband A] [MKAlgebra A]
    (i : Skeleton A) : BooleanAlgebra (Fiber i) := booleanAlgebraOfRightBounded (Fiber i)

/-- Canonical `iUbandLang`-isomorphism `Fiber i ≃[iUbandLang] BooleanIUband (Fiber i)`. -/
def fiberEquivBooleanIUband {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Fiber i ≃[iUbandLang] BooleanIUband (Fiber i) :=
  IMonoid.mkEquiv (BooleanIUband.equivBool (Fiber i)).symm
    (fun _ _ ↦ BooleanIUband.ext rfl) (BooleanIUband.ext rfl) (fun _ ↦ BooleanIUband.ext rfl)

/-- Each fiber `Fiber i` is canonically `iUbandLang`-isomorphic to the principal Boolean component
`PrincipalBool (Upset i)`. -/
def fiberEquivPrincipalBoolUpset {A : Type*} [IUband A] [MKAlgebra A] (i : Skeleton A) :
    Fiber i ≃[iUbandLang] PrincipalBool (Upset i) :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ ⟨⟨(x : A), x.mem_fiberSet.1⟩,
        mem_principalBoolSubalgebra_iff.mpr (Upset.addLE_iff.mpr x.mem_fiberSet.2)⟩
      invFun := fun u ↦ ⟨(u.1 : A), u.1.le_val,
        Upset.addLE_iff.mp (mem_principalBoolSubalgebra_iff.mp u.2)⟩
      left_inv := fun _ ↦ Fiber.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Upset.ext rfl) }
    (fun _ _ ↦ Subtype.ext (Upset.ext rfl)) (Subtype.ext (Upset.ext rfl))
    (fun _ ↦ Subtype.ext (Upset.ext rfl))

/-- The bottom fiber `Fiber (⊥ : Skeleton A)` is canonically `iUbandLang`-isomorphic to
`PrincipalBool A`. -/
def fiberBotEquivPrincipalBool {A : Type*} [IUband A] [MKAlgebra A] :
    Fiber (⊥ : Skeleton A) ≃[iUbandLang] PrincipalBool A :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ ⟨(x : A), mem_principalBoolSubalgebra_iff.mpr <| by
        simpa only [Skeleton.coe_bot, oneAt_zero] using x.mem_fiberSet.2⟩
      invFun := fun x ↦ ⟨(x : A), IMonoid.zero_addLE (x : A), by
        simpa only [Skeleton.coe_bot, oneAt_zero] using mem_principalBoolSubalgebra_iff.mp x.2⟩
      left_inv := fun _ ↦ Fiber.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    (fun _ _ ↦ Subtype.ext rfl) (Subtype.ext (by simp [Skeleton.coe_bot, oneAt_zero]))
    (fun _ ↦ Subtype.ext rfl)

/-- The fibers `fiberSet i` (`i : Skeleton A`) cover `A`. -/
theorem iUnion_fiberSet_eq_univ (A : Type*) [IUband A] [MKAlgebra A] :
    (⋃ i : Skeleton A, fiberSet (A := A) i) = Set.univ := by
  ext a; simp only [Set.mem_iUnion, mem_fiberSet_iff_zeroAtSkeleton, Set.mem_univ, iff_true]
  exact ⟨zeroAtSkeleton a, rfl⟩

/-- Distinct fibers `fiberSet i` and `fiberSet j` (`i ≠ j`) are disjoint. -/
theorem pairwise_disjoint_fiberSet (A : Type*) [IUband A] [MKAlgebra A] :
    Pairwise (Function.onFun Disjoint (fiberSet (A := A))) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro a hai haj
  rw [mem_fiberSet_iff_zeroAtSkeleton] at hai haj; exact hij (hai.symm.trans haj)

/-- Canonical bijection `A ≃ Σ i : Skeleton A, Fiber i` decomposing `A` into its Boolean fibers.
-/
@[expose] def equivSigmaFiber (A : Type*) [IUband A] [MKAlgebra A] :
    A ≃ Σ i : Skeleton A, Fiber i where
  toFun a := ⟨zeroAtSkeleton a, ⟨a, mem_fiberSet_iff_zeroAtSkeleton.mpr rfl⟩⟩
  invFun p := (p.2 : A)
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i, ⟨a, ha⟩⟩
    have hi : zeroAtSkeleton a = i := mem_fiberSet_iff_zeroAtSkeleton.mp ha
    subst hi; rfl

@[simp] theorem equivSigmaFiber_apply {A : Type*} [IUband A] [MKAlgebra A] (a : A) :
    equivSigmaFiber A a = ⟨zeroAtSkeleton a, ⟨a, mem_fiberSet_iff_zeroAtSkeleton.mpr rfl⟩⟩ := rfl
@[simp] theorem equivSigmaFiber_symm_apply {A : Type*} [IUband A] [MKAlgebra A]
    (p : Σ i : Skeleton A, Fiber i) : (equivSigmaFiber A).symm p = (p.2 : A) := rfl

end Papers.arxiv_2503_10816
