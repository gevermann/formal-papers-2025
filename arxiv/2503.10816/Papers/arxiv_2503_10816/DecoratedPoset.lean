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

public import Papers.arxiv_2503_10816.Structure

/-!
# Decorated Poset Characterization of McCarthy Algebras and Open Problem 6.17

Formalization of §6.2 (`ll. 1965–2178`) and Open Problem 6.17 (`ll. 2954–2956`) of
`arXiv:2503.10816` (*On the structure and theory of McCarthy algebras*): `InducedPoset A`,
`InducedPoset.skeletonSet A`, `SLDecoratedIso`, order-theoretic characterizations of skeleton
joins, Boolean fibers, local units, complement, skeleton action `skAct`, and product components,
reconstruction and isomorphism theorems, and `OrderIsoImpliesAlgebraIsoProblem`.

## Main declarations

- `InducedPoset`, `InducedPoset.skeletonSet`, `SLDecoratedIso`.
- `mem_skeletonSet_of_between`, `ordConnected_skeletonSet`, `isLUB_sup_skeleton`,
  `isLUB_add_of_mem_fiberSet`, `isGLB_mul_of_mem_fiberSet`, `isGreatest_zeroAt`,
  `isGreatest_oneAt`, `isGreatest_compl`.
- `skAct`, `coe_skAct`, `mul_mem_fiberSet_skAct`, `skAct_zeroAtSkeleton`,
  `zeroAtSkeleton_le_skAct`, `skAct_le_sup`, `skAct_skAct`, `skAct_sup`, `skAct_mono`,
  `isGreatest_skAct`, `isLUB_compl_add_zeroAt_skAct`, `mul_oneAt_eq_compl_lub`,
  `oneAt_mul_mem_fiberSet_sup`, `isLUB_mul_oneAt_sup_zeroAt`, `oneAt_mul_mul_addLE_oneAt_mul`,
  `isGLB_mul_oneAt_and_oneAt_swap`, `isGLB_mul_oneAt_and_oneAt_mul_self`.
- `PosetZero`, `PosetOne`, `PosetZeroAt`, `PosetOneAt`, `PosetCompl`, `PosetSkAct`,
  `PosetMulOneAt`, `PosetOneAtMul`, `PosetMul`, `PosetAdd`, `mkAlgebra_ops_expressible`,
  `mkAlgebra_ops_eq_of_addLE_iff_and_skeletonSet_eq`,
  `nonempty_equiv_iff_nonempty_slDecoratedIso`, `OrderIsoImpliesAlgebraIsoProblem`.

## Source correspondence & notes

- Specification: `McCarthy_algebras.tex`
  (`ll. 1965–2178, 2954–2956`).
- `\label{t:ab as a meet}` (l. 2070) claims `1_j * (a * b) = 1_i * b` (`i = zeroAt a`,
  `j = zeroAt b`), which fails in `M3` at `a = 0, b = 1` (`not_forall_oneAt_mul_mul_eq_oneAt_mul`);
  `oneAt_mul_mul_addLE_oneAt_mul` gives the sharp `AddLE (oneAt b * (a * b)) (oneAt a * b)`.
- `\label{rem:ab}` step 6 (l. 2088) prints `1_j b ∈ B_{i ∨ j}` instead of `1_i b ∈ B_{i ∨ j}`
  (refuted in `M3` at `a = .eps, b = 0` by `not_forall_oneAt_self_mul_mem_fiberSet_sup`).
-/

public section

namespace Papers.arxiv_2503_10816

universe u v

open FirstOrder FirstOrder.Language

/-! ### Section 1: Induced Poset, Skeleton Decoration, and `sℓ`-Decorated Isomorphisms -/

/-- Induced poset `(A, AddLE)` of `A`, wrapped so `PartialOrder` does not pollute `A`. -/
@[ext] structure InducedPoset (A : Type*) : Type _ where
  ofAlg ::
  /-- Underlying element of the algebra `A`. -/
  toAlg : A
  deriving DecidableEq

namespace InducedPoset

@[simp] theorem toAlg_ofAlg {A : Type*} (a : A) : (ofAlg a).toAlg = a := rfl
@[simp] theorem ofAlg_toAlg {A : Type*} (x : InducedPoset A) : ofAlg x.toAlg = x := rfl
theorem ofAlg_inj {A : Type*} {a b : A} : ofAlg a = ofAlg b ↔ a = b :=
  ⟨fun h ↦ congrArg toAlg h, fun h ↦ congrArg ofAlg h⟩

/-- Canonical bijection `InducedPoset A ≃ A`. -/
@[expose] def equivAlg (A : Type*) : InducedPoset A ≃ A := ⟨toAlg, ofAlg, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem equivAlg_apply {A : Type*} (x : InducedPoset A) : equivAlg A x = x.toAlg := rfl
@[simp] theorem equivAlg_symm_apply {A : Type*} (a : A) : (equivAlg A).symm a = ofAlg a := rfl

instance instNonempty {A : Type*} [h : Nonempty A] : Nonempty (InducedPoset A) := h.map ofAlg
instance instInhabited {A : Type*} [Inhabited A] : Inhabited (InducedPoset A) := ⟨ofAlg default⟩
instance instFintype {A : Type*} [Fintype A] : Fintype (InducedPoset A) :=
  Fintype.ofEquiv A (equivAlg A).symm

/-- Partial order on `InducedPoset A` induced by `AddLE` (`x ≤ y ↔ AddLE x.toAlg y.toAlg`). -/
@[instance_reducible] instance instPartialOrder {A : Type*} [IUband A] [MKAlgebra A] :
    PartialOrder (InducedPoset A) where
  le x y := AddLE x.toAlg y.toAlg
  lt x y := AddLE x.toAlg y.toAlg ∧ ¬ AddLE y.toAlg x.toAlg
  le_refl x := IUband.add_self x.toAlg
  le_trans _ _ _ := IsTrans.trans _ _ _
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := InducedPoset.ext <|
    @Std.Antisymm.antisymm A AddLE inferInstance x.toAlg y.toAlg hxy hyx

@[simp] theorem le_iff {A : Type*} [IUband A] [MKAlgebra A] {x y : InducedPoset A} :
    x ≤ y ↔ AddLE x.toAlg y.toAlg := Iff.rfl
theorem ofAlg_le_ofAlg {A : Type*} [IUband A] [MKAlgebra A] {a b : A} :
    ofAlg a ≤ ofAlg b ↔ AddLE a b := Iff.rfl

/-- `ofAlg 0` is the least element of `InducedPoset A`. -/
theorem isLeast_ofAlg_zero (A : Type*) [IUband A] [MKAlgebra A] :
    IsLeast Set.univ (ofAlg (0 : A)) := ⟨Set.mem_univ _, fun y _ ↦ IMonoid.zero_addLE y.toAlg⟩

/-- The semilattice skeleton subset `{x : InducedPoset A | x.toAlg = zeroAt x.toAlg}`. -/
@[expose] def skeletonSet (A : Type*) [IUband A] : Set (InducedPoset A) :=
  {x | x.toAlg = zeroAt x.toAlg}

theorem skeletonSet_def (A : Type*) [IUband A] :
    skeletonSet A = {x | x.toAlg = zeroAt x.toAlg} := rfl
@[simp, grind =] theorem mem_skeletonSet_iff {A : Type*} [IUband A] {x : InducedPoset A} :
    x ∈ skeletonSet A ↔ x.toAlg = zeroAt x.toAlg := Iff.rfl
theorem ofAlg_mem_skeletonSet_iff {A : Type*} [IUband A] {a : A} :
    ofAlg a ∈ skeletonSet A ↔ a = zeroAt a := Iff.rfl
theorem mem_skeletonSet_iff_exists_skeleton {A : Type*} [IUband A] {x : InducedPoset A} :
    x ∈ skeletonSet A ↔ ∃ i : Skeleton A, x = ofAlg (i : A) :=
  ⟨fun hx ↦ ⟨⟨x.toAlg, hx.symm⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [hi]; exact i.eq_zeroAt.symm⟩
theorem coe_skeleton_mem_skeletonSet {A : Type*} [IUband A] (i : Skeleton A) :
    ofAlg (i : A) ∈ skeletonSet A := i.eq_zeroAt.symm

end InducedPoset

/-- An isomorphism of decorated posets `(P₁, S₁)` and `(P₂, S₂)` is an order isomorphism
`toOrderIso : P₁ ≃o P₂` whose restriction maps `S₁` bijectively onto `S₂`. -/
@[ext] structure SLDecoratedIso (P₁ P₂ : Type*) [PartialOrder P₁] [PartialOrder P₂]
    (S₁ : Set P₁) (S₂ : Set P₂) where
  /-- Underlying order isomorphism `P₁ ≃o P₂`. -/
  toOrderIso : P₁ ≃o P₂
  /-- Membership preservation and reflection `toOrderIso x ∈ S₂ ↔ x ∈ S₁`. -/
  mem_iff (x : P₁) : toOrderIso x ∈ S₂ ↔ x ∈ S₁

namespace SLDecoratedIso

instance instCoeFun {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    {S₁ : Set P₁} {S₂ : Set P₂} :
    CoeFun (SLDecoratedIso P₁ P₂ S₁ S₂) (fun _ ↦ P₁ → P₂) := ⟨fun φ ↦ φ.toOrderIso⟩

/-- Identity decorated-poset isomorphism on `(P, S)`. -/
def refl (P : Type*) [PartialOrder P] (S : Set P) : SLDecoratedIso P P S S :=
  ⟨OrderIso.refl P, fun _ ↦ Iff.rfl⟩

/-- Inverse decorated-poset isomorphism. -/
def symm {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] {S₁ : Set P₁} {S₂ : Set P₂}
    (φ : SLDecoratedIso P₁ P₂ S₁ S₂) : SLDecoratedIso P₂ P₁ S₂ S₁ :=
  ⟨φ.toOrderIso.symm, fun y ↦ by
    simpa only [OrderIso.apply_symm_apply] using (φ.mem_iff (φ.toOrderIso.symm y)).symm⟩

/-- Composition of decorated-poset isomorphisms. -/
def trans {P₁ P₂ P₃ : Type*} [PartialOrder P₁] [PartialOrder P₂] [PartialOrder P₃]
    {S₁ : Set P₁} {S₂ : Set P₂} {S₃ : Set P₃}
    (φ : SLDecoratedIso P₁ P₂ S₁ S₂) (ψ : SLDecoratedIso P₂ P₃ S₂ S₃) :
    SLDecoratedIso P₁ P₃ S₁ S₃ :=
  ⟨φ.toOrderIso.trans ψ.toOrderIso, fun x ↦ (ψ.mem_iff (φ.toOrderIso x)).trans (φ.mem_iff x)⟩

/-- Restriction of a `SLDecoratedIso` to `S₁` is a bijection onto `S₂`. -/
theorem bijOn {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] {S₁ : Set P₁} {S₂ : Set P₂}
    (φ : SLDecoratedIso P₁ P₂ S₁ S₂) : Set.BijOn φ S₁ S₂ :=
  ⟨fun x hx ↦ (φ.mem_iff x).mpr hx, φ.toOrderIso.injective.injOn,
   fun y hy ↦ ⟨φ.toOrderIso.symm y, (φ.mem_iff _).mp (by simpa using hy),
     φ.toOrderIso.apply_symm_apply y⟩⟩

/-- Image of `S₁` under a `SLDecoratedIso` equals `S₂`. -/
theorem image_eq {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] {S₁ : Set P₁} {S₂ : Set P₂}
    (φ : SLDecoratedIso P₁ P₂ S₁ S₂) : φ '' S₁ = S₂ := φ.bijOn.image_eq

/-- Construct a `SLDecoratedIso` from an order isomorphism mapping `S₁` bijectively onto `S₂`. -/
def ofBijOn {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] {S₁ : Set P₁} {S₂ : Set P₂}
    (e : P₁ ≃o P₂) (hb : Set.BijOn e S₁ S₂) : SLDecoratedIso P₁ P₂ S₁ S₂ :=
  ⟨e, fun _ ↦ ⟨fun hx ↦ by obtain ⟨_, hy, hyx⟩ := hb.2.2 hx; rwa [← e.injective hyx],
    fun hx ↦ hb.1 hx⟩⟩

end SLDecoratedIso

section DecoratedPosetTheory

open InducedPoset (ofAlg toAlg_ofAlg ofAlg_inj ofAlg_le_ofAlg skeletonSet mem_skeletonSet_iff
  coe_skeleton_mem_skeletonSet isLeast_ofAlg_zero)

/-! ### Section 2: Skeleton Joins, Boolean Fiber Lattices, and Local Operations -/

private lemma isLUB_pair_iff {P : Type*} [Preorder P] {a b c : P} :
    IsLUB {a, b} c ↔ a ≤ c ∧ b ≤ c ∧ ∀ d : P, a ≤ d → b ≤ d → c ≤ d :=
  ⟨fun ⟨hc, hd⟩ ↦ ⟨hc (Or.inl rfl), hc (Or.inr rfl),
      fun _ _ _ ↦ hd <| by rintro _ (rfl | rfl) <;> assumption⟩,
   fun ⟨_, _, hd⟩ ↦ ⟨by rintro _ (rfl | rfl) <;> assumption,
      fun d h ↦ hd d (h (Or.inl rfl)) (h (Or.inr rfl))⟩⟩

private lemma isGLB_pair_iff {P : Type*} [Preorder P] {a b c : P} :
    IsGLB {a, b} c ↔ c ≤ a ∧ c ≤ b ∧ ∀ d : P, d ≤ a → d ≤ b → d ≤ c :=
  ⟨fun ⟨hc, hd⟩ ↦ ⟨hc (Or.inl rfl), hc (Or.inr rfl),
      fun _ _ _ ↦ hd <| by rintro _ (rfl | rfl) <;> assumption⟩,
   fun ⟨_, _, hd⟩ ↦ ⟨by rintro _ (rfl | rfl) <;> assumption,
      fun d h ↦ hd d (h (Or.inl rfl)) (h (Or.inr rfl))⟩⟩

/-- Downward closure of `InducedPoset.skeletonSet A`. -/
theorem mem_skeletonSet_of_le {A : Type*} [IUband A] [MKAlgebra A] {x y : InducedPoset A}
    (hxy : x ≤ y) (hy : y ∈ skeletonSet A) : x ∈ skeletonSet A := by
  rw [mem_skeletonSet_iff] at hy ⊢; rw [InducedPoset.le_iff, hy] at hxy
  exact eq_zeroAt_of_addLE_zeroAt hxy

/-- Order-convexity of `InducedPoset.skeletonSet A` in `InducedPoset A`. -/
theorem ordConnected_skeletonSet (A : Type*) [IUband A] [MKAlgebra A] :
    (skeletonSet A).OrdConnected := ⟨fun _ _ _ hy _ ⟨_, hzy⟩ ↦ mem_skeletonSet_of_le hzy hy⟩

/-- Every element lying between two skeleton elements belongs to `InducedPoset.skeletonSet A`. -/
theorem mem_skeletonSet_of_between {A : Type*} [IUband A] [MKAlgebra A] {i j : Skeleton A}
    {x : InducedPoset A} (hix : ofAlg (i : A) ≤ x) (hxj : x ≤ ofAlg (j : A)) :
    x ∈ skeletonSet A :=
  (ordConnected_skeletonSet A).out (coe_skeleton_mem_skeletonSet i)
    (coe_skeleton_mem_skeletonSet j) ⟨hix, hxj⟩

/-- Joins in `Skeleton A` coincide with least upper bounds in `InducedPoset A`. -/
theorem isLUB_sup_skeleton {A : Type*} [IUband A] [MKAlgebra A] (i j : Skeleton A) :
    IsLUB {ofAlg (i : A), ofAlg (j : A)} (ofAlg ((i ⊔ j : Skeleton A) : A)) := by
  refine isLUB_pair_iff.mpr ⟨Skeleton.coe_le_coe.mp le_sup_left,
    Skeleton.coe_le_coe.mp le_sup_right, fun d hid hjd ↦ ?_⟩
  rw [InducedPoset.le_iff, Skeleton.coe_sup, addLE_iff]
  rw [InducedPoset.le_iff, addLE_iff] at hid hjd; rw [IMonoid.add_assoc, hjd, hid]

/-- Addition `x + y` is the least upper bound of `x` and `y` when they share an upper bound `u`. -/
theorem isLUB_add_of_addLE {A : Type*} [IUband A] [MKAlgebra A] {x y u : A}
    (hx : AddLE x u) (hy : AddLE y u) : IsLUB {ofAlg x, ofAlg y} (ofAlg (x + y)) := by
  refine isLUB_pair_iff.mpr ⟨?_, ?_, fun d hxd hyd ↦ ?_⟩
  · rw [ofAlg_le_ofAlg, addLE_iff, ← IMonoid.add_assoc, IUband.add_self]
  · rw [ofAlg_le_ofAlg, addLE_iff, add_comm_of_addLE hx hy, ← IMonoid.add_assoc, IUband.add_self]
  · rw [InducedPoset.le_iff, addLE_iff] at hxd hyd ⊢; rw [IMonoid.add_assoc, hyd, hxd]

/-- Joins in a Boolean fiber `Fiber i` coincide with least upper bounds in `InducedPoset A`. -/
theorem isLUB_add_of_mem_fiberSet {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    {x y : A} (hx : x ∈ fiberSet i) (hy : y ∈ fiberSet i) :
    IsLUB {ofAlg x, ofAlg y} (ofAlg (x + y)) := isLUB_add_of_addLE hx.2 hy.2

/-- Left-distributivity makes `c ≤ x ∧ c ≤ y → c ≤ x * y` hold unconditionally in `MKAlgebra A`. -/
theorem addLE_mul_of_addLE {A : Type*} [IUband A] [MKAlgebra A] {c x y : A}
    (hx : AddLE c x) (hy : AddLE c y) : AddLE c (x * y) := by
  rw [addLE_iff] at hx hy ⊢; rw [add_mul_of_leftDistributive, hx, hy]

/-- Meets in a Boolean fiber `Fiber i` coincide with greatest lower bounds in `InducedPoset A`. -/
theorem isGLB_mul_of_mem_fiberSet {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    {x y : A} (hx : x ∈ fiberSet i) (hy : y ∈ fiberSet i) :
    IsGLB {ofAlg x, ofAlg y} (ofAlg (x * y)) := by
  have hx1 : AddLE y (oneAt x) := by rw [← oneAt_zeroAt x, mem_fiberSet_iff.mp hx]; exact hy.2
  have hy1 : AddLE x (oneAt y) := by rw [← oneAt_zeroAt y, mem_fiberSet_iff.mp hy]; exact hx.2
  have h1 := AddLE.mul (IUband.add_self x) hx1; rw [HasLocalUnits.mul_oneAt] at h1
  have h2 := AddLE.mul hy1 (IUband.add_self y); rw [HasLocalUnits.oneAt_mul] at h2
  exact isGLB_pair_iff.mpr ⟨h1, h2, fun _ hdx hdy ↦ addLE_mul_of_addLE hdx hdy⟩

/-- `zeroAt x` is the greatest element of `{k ∈ skeletonSet A | k ≤ x}` in `InducedPoset A`. -/
theorem isGreatest_zeroAt {A : Type*} [IUband A] [MKAlgebra A] (x : InducedPoset A) :
    IsGreatest {k : InducedPoset A | k ∈ skeletonSet A ∧ k ≤ x} (ofAlg (zeroAt x.toAlg)) := by
  refine ⟨⟨(zeroAt_zeroAt x.toAlg).symm, zeroAt_add_of_hasLocalUnits x.toAlg⟩,
    fun k ⟨hk, hkx⟩ ↦ ?_⟩
  rw [mem_skeletonSet_iff] at hk; rw [InducedPoset.le_iff] at hkx ⊢
  simpa only [← zeroAt_def, ← hk, toAlg_ofAlg] using AddLE.mul hkx (IUband.add_self (0 : A))

/-- `oneAt x` is the maximum of `{y : InducedPoset A | zeroAt y.toAlg = zeroAt x.toAlg}`. -/
theorem isGreatest_oneAt {A : Type*} [IUband A] [MKAlgebra A] (x : InducedPoset A) :
    IsGreatest {y : InducedPoset A | zeroAt y.toAlg = zeroAt x.toAlg} (ofAlg (oneAt x.toAlg)) := by
  refine ⟨zeroAt_oneAt x.toAlg, fun y (hy : zeroAt y.toAlg = zeroAt x.toAlg) ↦ ?_⟩
  have hmem := (mem_fiberSet_iff.mpr (by rw [coe_zeroAtSkeleton, hy] :
    zeroAt y.toAlg = (zeroAtSkeleton x.toAlg : A))).2
  rwa [coe_zeroAtSkeleton, oneAt_zeroAt] at hmem

/-- `xᶜ` is the maximum of `{y ∈ [zeroAt x, oneAt x] | x ∧ y = zeroAt x}` in `InducedPoset A`. -/
theorem isGreatest_compl {A : Type*} [IUband A] [MKAlgebra A] (x : InducedPoset A) :
    IsGreatest {y | ofAlg (zeroAt x.toAlg) ≤ y ∧ y ≤ ofAlg (oneAt x.toAlg) ∧
        IsGLB {x, y} (ofAlg (zeroAt x.toAlg))} (ofAlg x.toAlgᶜ) := by
  let i : Skeleton A := zeroAtSkeleton x.toAlg
  have hx : x.toAlg ∈ fiberSet i := mem_fiberSet_iff.mpr rfl
  have hxc : x.toAlgᶜ ∈ fiberSet i :=
    mem_fiberSet_iff.mpr (zeroAt_eq_zeroAt_compl_of_hasUnitCoherence x.toAlg).symm
  have hxc1 : AddLE (zeroAt x.toAlg) x.toAlgᶜ := by rw [← coe_zeroAtSkeleton x.toAlg]; exact hxc.1
  have hxc2 : AddLE x.toAlgᶜ (oneAt x.toAlg) := by
    rw [← oneAt_zeroAt x.toAlg, ← coe_zeroAtSkeleton x.toAlg]; exact hxc.2
  have hbot : x.toAlg * x.toAlgᶜ = zeroAt x.toAlg := by
    rw [← botAt_def, ← zeroAt_eq_botAt_of_isLocallyComplemented]
  refine ⟨⟨hxc1, hxc2, hbot ▸ isGLB_mul_of_mem_fiberSet hx hxc⟩, fun y ⟨hy1, hy2, hyglb⟩ ↦ ?_⟩
  have hy : y.toAlg ∈ fiberSet i :=
    ⟨by rwa [InducedPoset.le_iff, toAlg_ofAlg, ← coe_zeroAtSkeleton] at hy1,
     by rwa [InducedPoset.le_iff, toAlg_ofAlg, ← oneAt_zeroAt, ← coe_zeroAtSkeleton] at hy2⟩
  have hxy := ofAlg_inj.mp ((isGLB_mul_of_mem_fiberSet hx hy).unique hyglb)
  change AddLE y.toAlg x.toAlgᶜ
  rw [addLE_iff, add_comm_of_addLE hy2 hxc2,
    add_eq_add_compl_mul_of_isLeftDivisible x.toAlgᶜ y.toAlg, IMonoid.compl_compl, hxy,
    add_comm_of_addLE hxc2 (IsTrans.trans _ _ _ hxc1 hxc2)]
  exact addLE_iff.mp hxc1

/-! ### Section 3: Skeleton Action `skAct` and Product Expressibility -/

/-- Left action of `A` on its semilattice skeleton `Skeleton A`, given by `a • j := a * j`. -/
@[expose] def skAct {A : Type*} [IUband A] (a : A) (j : Skeleton A) :
    Skeleton A := zeroAtSkeleton (a * (j : A))
theorem skAct_def {A : Type*} [IUband A] (a : A) (j : Skeleton A) :
    skAct a j = zeroAtSkeleton (a * (j : A)) := rfl
@[simp] theorem coe_skAct {A : Type*} [IUband A] (a : A) (j : Skeleton A) :
    (skAct a j : A) = a * (j : A) := by
  rw [skAct_def, coe_zeroAtSkeleton, zeroAt_def, mul_assoc, ← zeroAt_def (j : A),
    Skeleton.zeroAt_coe]
/-- `zeroAtSkeleton (x * y)` equals `skAct x (zeroAtSkeleton y)`. -/
theorem zeroAtSkeleton_mul {A : Type*} [IUband A] (x y : A) :
    zeroAtSkeleton (x * y) = skAct x (zeroAtSkeleton y) := Skeleton.coe_inj.mp <| by
  rw [coe_zeroAtSkeleton, coe_skAct, coe_zeroAtSkeleton, zeroAt_def, zeroAt_def, mul_assoc]
/-- For `x, y : A`, `x * y` lies in the fiber over `skAct x (zeroAtSkeleton y)`. -/
theorem mul_mem_fiberSet_skAct {A : Type*} [IUband A] [MKAlgebra A] (x y : A) :
    x * y ∈ fiberSet (skAct x (zeroAtSkeleton y)) :=
  mem_fiberSet_iff_zeroAtSkeleton.mpr (zeroAtSkeleton_mul x y)
/-- `skAct x (zeroAtSkeleton x) = zeroAtSkeleton x`. -/
@[simp] theorem skAct_zeroAtSkeleton {A : Type*} [IUband A] (x : A) :
    skAct x (zeroAtSkeleton x) = zeroAtSkeleton x := Skeleton.coe_inj.mp <| by
  rw [coe_skAct, coe_zeroAtSkeleton, zeroAt_def, ← mul_assoc, IsBand.mul_self]
/-- `zeroAtSkeleton x ≤ skAct x j`. -/
theorem zeroAtSkeleton_le_skAct {A : Type*} [IUband A] [MKAlgebra A] (x : A) (j : Skeleton A) :
    zeroAtSkeleton x ≤ skAct x j := by
  rw [Skeleton.coe_le_coe, coe_zeroAtSkeleton, coe_skAct, zeroAt_def]
  exact AddLE.mul (IUband.add_self x) (IMonoid.zero_addLE (j : A))
/-- `skAct x j ≤ zeroAtSkeleton x ⊔ j`. -/
theorem skAct_le_sup {A : Type*} [IUband A] [MKAlgebra A] (x : A) (j : Skeleton A) :
    skAct x j ≤ zeroAtSkeleton x ⊔ j := by
  rw [Skeleton.coe_le_coe, coe_skAct, Skeleton.coe_sup, coe_zeroAtSkeleton,
    HasLeftCoherence.zeroAt_add_eq_oneAt_mul]
  exact AddLE.mul (addLE_oneAt x) (IUband.add_self (j : A))
/-- Associativity of the skeleton action: `skAct x (skAct y k) = skAct (x * y) k`. -/
theorem skAct_skAct {A : Type*} [IUband A] (x y : A) (k : Skeleton A) :
    skAct x (skAct y k) = skAct (x * y) k :=
  Skeleton.coe_inj.mp <| by rw [coe_skAct, coe_skAct, coe_skAct, mul_assoc]
/-- Join distributivity of the skeleton action: `skAct x (j ⊔ k) = skAct x j ⊔ skAct x k`. -/
theorem skAct_sup {A : Type*} [IUband A] [MKAlgebra A] (x : A) (j k : Skeleton A) :
    skAct x (j ⊔ k) = skAct x j ⊔ skAct x k := Skeleton.coe_inj.mp <| by
  rw [coe_skAct, Skeleton.coe_sup, Skeleton.coe_sup, coe_skAct, coe_skAct,
    mul_add_of_leftDistributive]
/-- Monotonicity of `skAct x` in its skeleton argument. -/
theorem skAct_mono {A : Type*} [IUband A] [MKAlgebra A] (x : A) {j k : Skeleton A}
    (hjk : j ≤ k) : skAct x j ≤ skAct x k := by
  rw [Skeleton.coe_le_coe, coe_skAct, coe_skAct]
  exact AddLE.mul (IUband.add_self x) (Skeleton.coe_le_coe.mp hjk)
/-- `AddLE xᶜ (oneAt (k : A))` characterizes fixed points `skAct x k = k`. -/
theorem addLE_compl_oneAt_iff_skAct_eq {A : Type*} [IUband A] [MKAlgebra A] (x : A)
    (k : Skeleton A) : AddLE xᶜ (oneAt (k : A)) ↔ skAct x k = k := by
  rw [addLE_iff, ← IMonoid.compl_inj, IMonoid.compl_add, IMonoid.compl_compl,
    compl_oneAt_skeleton, ← coe_skAct x k, Skeleton.coe_inj]

/-- Order-theoretic characterization of `skAct x j` as a maximum in `[zeroAt x, zeroAt x ⊔ j]`. -/
theorem isGreatest_skAct {A : Type*} [IUband A] [MKAlgebra A] (x : A) (j : Skeleton A) :
    IsGreatest {k | ∃ ks : Skeleton A, k = ofAlg (ks : A) ∧ zeroAtSkeleton x ≤ ks ∧
        ks ≤ zeroAtSkeleton x ⊔ j ∧ ofAlg xᶜ ≤ ofAlg (oneAt (ks : A))}
      (ofAlg (skAct x j : A)) := by
  refine ⟨⟨skAct x j, rfl, zeroAtSkeleton_le_skAct x j, skAct_le_sup x j, ?_⟩, ?_⟩
  · rw [ofAlg_le_ofAlg, addLE_compl_oneAt_iff_skAct_eq, skAct_skAct, IsBand.mul_self]
  · rintro k ⟨ks, rfl, _, hks_sup, hks_compl⟩
    rw [ofAlg_le_ofAlg, addLE_compl_oneAt_iff_skAct_eq] at hks_compl
    refine Skeleton.coe_le_coe.mp ?_
    calc ks = skAct x ks := hks_compl.symm
      _ ≤ skAct x (zeroAtSkeleton x ⊔ j) := skAct_mono x hks_sup
      _ = zeroAtSkeleton x ⊔ skAct x j := by rw [skAct_sup, skAct_zeroAtSkeleton]
      _ = skAct x j := sup_eq_right.mpr (zeroAtSkeleton_le_skAct x j)

/-- `x * oneAt y` lies in the fiber over `skAct x (zeroAtSkeleton y)`. -/
theorem mul_oneAt_mem_fiberSet_skAct {A : Type*} [IUband A] [MKAlgebra A] (x y : A) :
    x * oneAt y ∈ fiberSet (skAct x (zeroAtSkeleton y)) := by
  rw [mem_fiberSet_iff, coe_skAct, coe_zeroAtSkeleton, zeroAt_def, mul_assoc, ← zeroAt_def,
    zeroAt_oneAt, zeroAt_def]

/-- `xᶜ + zeroAt y` lies in the fiber over `skAct x (zeroAtSkeleton y)`. -/
theorem compl_add_zeroAt_mem_fiberSet_skAct {A : Type*} [IUband A] [MKAlgebra A] (x y : A) :
    xᶜ + zeroAt y ∈ fiberSet (skAct x (zeroAtSkeleton y)) := by
  have hcompl : (x * oneAt y)ᶜ = xᶜ + zeroAt y := by
    rw [IMonoid.compl_mul, compl_oneAt, ← zeroAt_eq_zeroAt_compl_of_hasUnitCoherence]
  rw [← hcompl]
  exact (⟨x * oneAt y, mul_oneAt_mem_fiberSet_skAct x y⟩ :
    Fiber (skAct x (zeroAtSkeleton y)))ᶜ.mem_fiberSet

/-- `xᶜ + zeroAt y` is the join of `xᶜ` and `skAct x (zeroAtSkeleton y)` in `InducedPoset A`. -/
theorem isLUB_compl_add_zeroAt_skAct {A : Type*} [IUband A] [MKAlgebra A] (x y : A) :
    IsLUB {ofAlg xᶜ, ofAlg (skAct x (zeroAtSkeleton y) : A)} (ofAlg (xᶜ + zeroAt y)) := by
  have heq : xᶜ + (skAct x (zeroAtSkeleton y) : A) = xᶜ + zeroAt y := by
    rw [coe_skAct, coe_zeroAtSkeleton]
    simpa only [IMonoid.compl_compl] using (add_eq_add_compl_mul_of_isLeftDivisible xᶜ _).symm
  have hx_le : AddLE xᶜ (oneAt (skAct x (zeroAtSkeleton y) : A)) :=
    IsTrans.trans _ _ _ (by rw [addLE_iff, ← IMonoid.add_assoc, IUband.add_self])
      (compl_add_zeroAt_mem_fiberSet_skAct x y).2
  rw [← heq]; exact isLUB_add_of_addLE hx_le (addLE_oneAt _)

/-- `x * oneAt y` is the involution of the join of `xᶜ` and `skAct x (zeroAtSkeleton y)`. -/
theorem mul_oneAt_eq_compl_lub {A : Type*} [IUband A] [MKAlgebra A] {x y : A}
    {l : InducedPoset A}
    (hl : IsLUB {ofAlg xᶜ, ofAlg (skAct x (zeroAtSkeleton y) : A)} l) : x * oneAt y = l.toAlgᶜ := by
  rw [hl.unique (isLUB_compl_add_zeroAt_skAct x y), toAlg_ofAlg, IMonoid.compl_add,
    IMonoid.compl_compl, ← HasUnitCoherence.oneAt_eq_compl_zeroAt]

/-- For `x ∈ fiberSet i`, `oneAt (j : A) * x` lies in `fiberSet (i ⊔ j)`. -/
theorem oneAt_mul_mem_fiberSet_sup {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    (j : Skeleton A) {x : A} (hx : x ∈ fiberSet i) : oneAt (j : A) * x ∈ fiberSet (i ⊔ j) := by
  rw [mem_fiberSet_iff, Skeleton.coe_sup, zeroAt_def, mul_assoc, ← zeroAt_def,
    mem_fiberSet_iff.mp hx, ← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe,
    ← Skeleton.zeroAt_coe i, ← Skeleton.zeroAt_coe j]
  exact zeroAt_add_comm_of_hasLocalUnitComm (j : A) (i : A)

/-- For `x ∈ fiberSet i`, `oneAt (j : A) * x` is the join of `x * oneAt (j : A)` and
`((i ⊔ j : Skeleton A) : A)` in `InducedPoset A`. -/
theorem isLUB_mul_oneAt_sup_zeroAt {A : Type*} [IUband A] [MKAlgebra A] {i : Skeleton A}
    (j : Skeleton A) {x : A} (hx : x ∈ fiberSet i) :
    IsLUB {ofAlg (x * oneAt (j : A)), ofAlg ((i ⊔ j : Skeleton A) : A)}
      (ofAlg (oneAt (j : A) * x)) := by
  refine isLUB_pair_iff.mpr ⟨mul_oneAt_addLE_oneAt_mul x (j : A),
    (oneAt_mul_mem_fiberSet_sup j hx).1, fun c hc1 hc2 ↦ ?_⟩
  rw [InducedPoset.le_iff] at hc1 hc2 ⊢
  have hjc := IsTrans.trans _ _ _ (Skeleton.coe_le_coe.mp le_sup_right) hc2
  have h1jx : oneAt (j : A) * x = (j : A) + x * oneAt (j : A) := by
    calc oneAt (j : A) * x = (oneAt (j : A) * x) * oneAt (j : A) :=
          (IsLeftRegularSemigroup.mul_mul_self (oneAt (j : A)) x).symm
      _ = oneAt (j : A) * (x * oneAt (j : A)) := mul_assoc _ _ _
      _ = (j : A) + x * oneAt (j : A) := by
          rw [← HasLeftCoherence.zeroAt_add_eq_oneAt_mul, Skeleton.zeroAt_coe]
  rw [addLE_iff, h1jx, IMonoid.add_assoc, addLE_iff.mp hc1, addLE_iff.mp hjc]

/-- Sharp order inequality repairing `1_j * (a * b) = 1_i * b` on line 2070 of the source. -/
theorem oneAt_mul_mul_addLE_oneAt_mul {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    AddLE (oneAt b * (a * b)) (oneAt a * b) := by
  have hm := AddLE.mul (IUband.add_self (oneAt b)) (AddLE.mul (addLE_oneAt a) (IUband.add_self b))
  have hr : oneAt b * (oneAt a * b) = oneAt a * b := by
    rw [← mul_assoc, HasLocalUnitComm.oneAt_mul_comm b a, mul_assoc, HasLocalUnits.oneAt_mul]
  rwa [hr] at hm

/-- `a * b` is the meet of `a * oneAt b` and `oneAt a * b` in `InducedPoset A`. -/
theorem isGLB_mul_oneAt_and_oneAt_swap {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    IsGLB {ofAlg (a * oneAt b), ofAlg (oneAt a * b)} (ofAlg (a * b)) := by
  refine isGLB_pair_iff.mpr ⟨AddLE.mul (IUband.add_self a) (addLE_oneAt b),
    AddLE.mul (addLE_oneAt a) (IUband.add_self b), fun c hc1 hc2 ↦ ?_⟩
  rw [InducedPoset.le_iff] at hc1 hc2 ⊢
  have hmul : (a * oneAt b) * (oneAt a * b) = a * b := by
    calc (a * oneAt b) * (oneAt a * b) = (a * (oneAt b * oneAt a)) * b := by simp only [mul_assoc]
      _ = (a * oneAt a) * (oneAt b * b) := by
          rw [HasLocalUnitComm.oneAt_mul_comm b a]; simp only [mul_assoc]
      _ = a * b := by rw [HasLocalUnits.mul_oneAt, HasLocalUnits.oneAt_mul]
  exact hmul ▸ addLE_mul_of_addLE hc1 hc2

/-- `a * b` is the meet of `a * oneAt b` and `oneAt b * (a * b)` in `InducedPoset A`. -/
theorem isGLB_mul_oneAt_and_oneAt_mul_self {A : Type*} [IUband A] [MKAlgebra A] (a b : A) :
    IsGLB {ofAlg (a * oneAt b), ofAlg (oneAt b * (a * b))} (ofAlg (a * b)) := by
  have hle2 := mul_oneAt_addLE_oneAt_mul (a * b) b
  rw [mul_assoc, HasLocalUnits.mul_oneAt] at hle2
  refine isGLB_pair_iff.mpr ⟨AddLE.mul (IUband.add_self a) (addLE_oneAt b), hle2,
    fun c hc1 hc2 ↦ ?_⟩
  have hc2' : c ≤ ofAlg (oneAt a * b) := IsTrans.trans _ _ _ hc2 (oneAt_mul_mul_addLE_oneAt_mul a b)
  exact (isGLB_mul_oneAt_and_oneAt_swap a b).2 fun x hx ↦ by rcases hx with rfl | rfl <;> assumption

/-- Counterexample in `M3` (`a = 0, b = 1`) refuting `1_j * (a * b) = 1_i * b` (line 2070). -/
theorem not_forall_oneAt_mul_mul_eq_oneAt_mul :
    ¬ ∀ (A : Type) [IUband A] [MKAlgebra A] (a b : A), oneAt b * (a * b) = oneAt a * b := by
  intro h; have h01 := h M3 0 1; simp only [oneAt_def] at h01; exact absurd h01 (by decide)

/-- Counterexample in `M3` (`a = .eps, b = 0`) refuting Remark 6.14 step 6 (line 2088). -/
theorem not_forall_oneAt_self_mul_mem_fiberSet_sup :
    ¬ ∀ (A : Type) [IUband A] [MKAlgebra A] (a b : A),
      oneAt b * b ∈ fiberSet (zeroAtSkeleton a ⊔ zeroAtSkeleton b) := by
  intro h; have hmem := mem_fiberSet_iff.mp (h M3 .eps 0)
  simp only [HasLocalUnits.oneAt_mul, Skeleton.coe_sup, coe_zeroAtSkeleton, zeroAt_def] at hmem
  exact absurd hmem (by decide)

/-! ### Section 4: Order-Theoretic Expressibility, Reconstruction, Isomorphism, and Problem 6.17
-/

section PosetExpressibility

/-- Least-element predicate expressing `0` in a poset `P`. -/
@[expose] def PosetZero {P : Type*} [PartialOrder P] (z : P) : Prop := IsLeast Set.univ z
/-- Poset-theoretic formula expressing `zeroAt x` relative to `S ⊆ P`. -/
@[expose] def PosetZeroAt {P : Type*} [PartialOrder P] (S : Set P) (x z : P) : Prop :=
  IsGreatest {k | k ∈ S ∧ k ≤ x} z
/-- Poset-theoretic formula expressing `oneAt x` relative to `S ⊆ P`. -/
@[expose] def PosetOneAt {P : Type*} [PartialOrder P] (S : Set P) (x u : P) : Prop :=
  ∃ z, PosetZeroAt S x z ∧ IsGreatest {y | PosetZeroAt S y z} u
/-- Poset-theoretic formula expressing `xᶜ` relative to `S ⊆ P`. -/
@[expose] def PosetCompl {P : Type*} [PartialOrder P] (S : Set P) (x c : P) : Prop :=
  ∃ z u, PosetZeroAt S x z ∧ PosetOneAt S x u ∧
    IsGreatest {y | z ≤ y ∧ y ≤ u ∧ IsGLB {x, y} z} c
/-- Poset-theoretic formula expressing `1` relative to `S ⊆ P`. -/
@[expose] def PosetOne {P : Type*} [PartialOrder P] (S : Set P) (o : P) : Prop :=
  ∃ z, PosetZero z ∧ PosetCompl S z o
/-- Poset-theoretic formula expressing the skeleton action `skAct x j` relative to `S ⊆ P`. -/
@[expose] def PosetSkAct {P : Type*} [PartialOrder P] (S : Set P) (x j k : P) : Prop :=
  ∃ i ij, PosetZeroAt S x i ∧ IsLUB {i, j} ij ∧
    IsGreatest {m | m ∈ S ∧ i ≤ m ∧ m ≤ ij ∧
      ∃ xc uc, PosetCompl S x xc ∧ PosetOneAt S m uc ∧ xc ≤ uc} k
/-- Poset-theoretic formula expressing `a * oneAt b` relative to `S ⊆ P`. -/
@[expose] def PosetMulOneAt {P : Type*} [PartialOrder P] (S : Set P) (a b p : P) : Prop :=
  ∃ ac jb k l, PosetCompl S a ac ∧ PosetZeroAt S b jb ∧ PosetSkAct S a jb k ∧
    IsLUB {ac, k} l ∧ PosetCompl S l p
/-- Poset-theoretic formula expressing `oneAt a * b` relative to `S ⊆ P`. -/
@[expose] def PosetOneAtMul {P : Type*} [PartialOrder P] (S : Set P) (a b p : P) : Prop :=
  ∃ ia jb ij b1i, PosetZeroAt S a ia ∧ PosetZeroAt S b jb ∧ IsLUB {ia, jb} ij ∧
    PosetMulOneAt S b a b1i ∧ IsLUB {b1i, ij} p
/-- Poset-theoretic formula expressing multiplication `a * b` relative to `S ⊆ P`. -/
@[expose] def PosetMul {P : Type*} [PartialOrder P] (S : Set P) (a b p : P) : Prop :=
  ∃ a1b iab, PosetMulOneAt S a b a1b ∧ PosetOneAtMul S a b iab ∧ IsGLB {a1b, iab} p
/-- Poset-theoretic formula expressing addition `a + b` relative to `S ⊆ P`. -/
@[expose] def PosetAdd {P : Type*} [PartialOrder P] (S : Set P) (a b s : P) : Prop :=
  ∃ ac bc p, PosetCompl S a ac ∧ PosetCompl S b bc ∧ PosetMul S ac bc p ∧ PosetCompl S p s

section Transport
variable {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂] {S₁ : Set P₁} {S₂ : Set P₂}
  (φ : SLDecoratedIso P₁ P₂ S₁ S₂)

private lemma orderIso_exists_iff (e : P₁ ≃o P₂) (p : P₂ → Prop) : (∃ y, p y) ↔ ∃ x, p (e x) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩, fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩⟩
private lemma orderIso_forall_iff (e : P₁ ≃o P₂) (p : P₂ → Prop) : (∀ y, p y) ↔ ∀ x, p (e x) :=
  ⟨fun h x ↦ h (e x), fun h y ↦ by simpa using h (e.symm y)⟩
private lemma orderIso_isLUB_pair_iff (e : P₁ ≃o P₂) (a b c : P₁) :
    IsLUB {e a, e b} (e c) ↔ IsLUB {a, b} c := by
  simp only [isLUB_pair_iff, orderIso_forall_iff e, e.le_iff_le]
private lemma orderIso_isGLB_pair_iff (e : P₁ ≃o P₂) (a b c : P₁) :
    IsGLB {e a, e b} (e c) ↔ IsGLB {a, b} c := by
  simp only [isGLB_pair_iff, orderIso_forall_iff e, e.le_iff_le]
private lemma orderIso_isGreatest_iff (e : P₁ ≃o P₂) {q₁ : P₁ → Prop} {q₂ : P₂ → Prop}
    (hq : ∀ x : P₁, q₂ (e x) ↔ q₁ x) (c : P₁) :
    IsGreatest {y | q₂ y} (e c) ↔ IsGreatest {x | q₁ x} c :=
  ⟨fun ⟨hc, hm⟩ ↦ ⟨(hq c).mp hc, fun x hx ↦ e.le_iff_le.mp (hm ((hq x).mpr hx))⟩,
   fun ⟨hc, hm⟩ ↦ ⟨(hq c).mpr hc, fun y hy ↦ by
     simpa using e.le_iff_le.mpr (hm ((hq (e.symm y)).mp (by simpa using hy)))⟩⟩
private lemma posetZero_map_iff (z : P₁) : PosetZero (φ z) ↔ PosetZero z :=
  ⟨fun hz ↦ ⟨Set.mem_univ _, fun _ _ ↦ φ.toOrderIso.le_iff_le.mp (hz.2 (Set.mem_univ _))⟩,
   fun hz ↦ ⟨Set.mem_univ _, fun b _ ↦ by
     simpa using φ.toOrderIso.le_iff_le.mpr (hz.2 (Set.mem_univ (φ.toOrderIso.symm b)))⟩⟩
private lemma posetZeroAt_map_iff (x z : P₁) : PosetZeroAt S₂ (φ x) (φ z) ↔ PosetZeroAt S₁ x z :=
  orderIso_isGreatest_iff φ.toOrderIso (fun k ↦ and_congr (φ.mem_iff k) φ.toOrderIso.le_iff_le) z
private lemma posetOneAt_map_iff (x u : P₁) : PosetOneAt S₂ (φ x) (φ u) ↔ PosetOneAt S₁ x u := by
  simp only [PosetOneAt, orderIso_exists_iff φ.toOrderIso]
  exact exists_congr fun z ↦ and_congr (posetZeroAt_map_iff φ x z)
    (orderIso_isGreatest_iff φ.toOrderIso (fun y ↦ posetZeroAt_map_iff φ y z) u)
private lemma posetCompl_map_iff (x c : P₁) : PosetCompl S₂ (φ x) (φ c) ↔ PosetCompl S₁ x c := by
  simp only [PosetCompl, orderIso_exists_iff φ.toOrderIso]
  refine exists₂_congr fun z u ↦ and_congr (posetZeroAt_map_iff φ x z)
    (and_congr (posetOneAt_map_iff φ x u) (orderIso_isGreatest_iff φ.toOrderIso (fun y ↦ ?_) c))
  simp only [φ.toOrderIso.le_iff_le, orderIso_isGLB_pair_iff]
private lemma posetOne_map_iff (o : P₁) : PosetOne S₂ (φ o) ↔ PosetOne S₁ o := by
  simp only [PosetOne, orderIso_exists_iff φ.toOrderIso, posetZero_map_iff, posetCompl_map_iff]
private lemma posetSkAct_map_iff (x j k : P₁) :
    PosetSkAct S₂ (φ x) (φ j) (φ k) ↔ PosetSkAct S₁ x j k := by
  simp only [PosetSkAct, orderIso_exists_iff φ.toOrderIso]
  refine exists₂_congr fun i ij ↦ and_congr (posetZeroAt_map_iff φ x i)
    (and_congr (orderIso_isLUB_pair_iff φ.toOrderIso i j ij)
      (orderIso_isGreatest_iff φ.toOrderIso (fun m ↦ ?_) k))
  simp only [φ.mem_iff, φ.toOrderIso.le_iff_le, posetCompl_map_iff, posetOneAt_map_iff]
private lemma posetMulOneAt_map_iff (a b p : P₁) :
    PosetMulOneAt S₂ (φ a) (φ b) (φ p) ↔ PosetMulOneAt S₁ a b p := by
  simp only [PosetMulOneAt, orderIso_exists_iff φ.toOrderIso, posetCompl_map_iff,
    posetZeroAt_map_iff, posetSkAct_map_iff, orderIso_isLUB_pair_iff]
private lemma posetOneAtMul_map_iff (a b p : P₁) :
    PosetOneAtMul S₂ (φ a) (φ b) (φ p) ↔ PosetOneAtMul S₁ a b p := by
  simp only [PosetOneAtMul, orderIso_exists_iff φ.toOrderIso, posetZeroAt_map_iff,
    orderIso_isLUB_pair_iff, posetMulOneAt_map_iff]
private lemma posetMul_map_iff (a b p : P₁) :
    PosetMul S₂ (φ a) (φ b) (φ p) ↔ PosetMul S₁ a b p := by
  simp only [PosetMul, orderIso_exists_iff φ.toOrderIso, posetMulOneAt_map_iff,
    posetOneAtMul_map_iff, orderIso_isGLB_pair_iff]
private lemma posetAdd_map_iff (a b s : P₁) :
    PosetAdd S₂ (φ a) (φ b) (φ s) ↔ PosetAdd S₁ a b s := by
  simp only [PosetAdd, orderIso_exists_iff φ.toOrderIso, posetCompl_map_iff, posetMul_map_iff]

end Transport

section AlgebraPosetEquiv
variable {A : Type*} [IUband A] [MKAlgebra A]

theorem posetZero_iff {z : InducedPoset A} : PosetZero z ↔ z = ofAlg (0 : A) :=
  ⟨fun hz ↦ hz.unique (isLeast_ofAlg_zero A), fun hz ↦ hz ▸ isLeast_ofAlg_zero A⟩
theorem posetZeroAt_iff (x z : InducedPoset A) :
    PosetZeroAt (skeletonSet A) x z ↔ z = ofAlg (zeroAt x.toAlg) :=
  ⟨fun hz ↦ hz.unique (isGreatest_zeroAt x), fun hz ↦ hz ▸ isGreatest_zeroAt x⟩
theorem posetOneAt_iff (x u : InducedPoset A) :
    PosetOneAt (skeletonSet A) x u ↔ u = ofAlg (oneAt x.toAlg) := by
  have hset : {y : InducedPoset A | PosetZeroAt (skeletonSet A) y (ofAlg (zeroAt x.toAlg))} =
      {y : InducedPoset A | zeroAt y.toAlg = zeroAt x.toAlg} := by
    ext y; simp only [Set.mem_ofPred_eq, posetZeroAt_iff, ofAlg_inj, eq_comm]
  refine ⟨fun ⟨z, hz, hu⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg (zeroAt x.toAlg), isGreatest_zeroAt x,
    hset ▸ isGreatest_oneAt x⟩⟩
  rw [(posetZeroAt_iff _ _).mp hz, hset] at hu; exact hu.unique (isGreatest_oneAt x)
theorem posetCompl_iff (x c : InducedPoset A) :
    PosetCompl (skeletonSet A) x c ↔ c = ofAlg x.toAlgᶜ := by
  refine ⟨fun ⟨z, u, hz, hu, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg (zeroAt x.toAlg),
    ofAlg (oneAt x.toAlg), isGreatest_zeroAt x, (posetOneAt_iff _ _).mpr rfl, isGreatest_compl x⟩⟩
  rw [(posetZeroAt_iff _ _).mp hz, (posetOneAt_iff _ _).mp hu] at hc
  exact hc.unique (isGreatest_compl x)
theorem posetOne_iff (o : InducedPoset A) : PosetOne (skeletonSet A) o ↔ o = ofAlg (1 : A) := by
  refine ⟨fun ⟨z, hz, ho⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg (0 : A), posetZero_iff.mpr rfl,
    (posetCompl_iff _ _).mpr (by simp only [IMonoid.compl_zero])⟩⟩
  rw [posetZero_iff.mp hz, posetCompl_iff] at ho
  simpa only [toAlg_ofAlg, IMonoid.compl_zero] using ho
theorem posetSkAct_iff (x : A) (j : Skeleton A) (k : InducedPoset A) :
    PosetSkAct (skeletonSet A) (ofAlg x) (ofAlg (j : A)) k ↔ k = ofAlg (skAct x j : A) := by
  have hset : {m | m ∈ skeletonSet A ∧ ofAlg (zeroAt x) ≤ m ∧
      m ≤ ofAlg ((zeroAtSkeleton x ⊔ j : Skeleton A) : A) ∧
      ∃ xc uc, PosetCompl (skeletonSet A) (ofAlg x) xc ∧ PosetOneAt (skeletonSet A) m uc ∧
        xc ≤ uc} =
      {m | ∃ ks : Skeleton A, m = ofAlg (ks : A) ∧ zeroAtSkeleton x ≤ ks ∧
        ks ≤ zeroAtSkeleton x ⊔ j ∧ ofAlg xᶜ ≤ ofAlg (oneAt (ks : A))} := by
    ext m; simp only [Set.mem_ofPred_eq, InducedPoset.mem_skeletonSet_iff_exists_skeleton,
      posetCompl_iff, posetOneAt_iff]
    exact ⟨by rintro ⟨⟨ks, rfl⟩, h1, h2, _, _, rfl, rfl, hle⟩; exact ⟨ks, rfl, h1, h2, hle⟩,
      by rintro ⟨ks, rfl, h1, h2, h3⟩; exact ⟨⟨ks, rfl⟩, h1, h2, _, _, rfl, rfl, h3⟩⟩
  refine ⟨fun ⟨i, ij, hi, hij, hk⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg (zeroAtSkeleton x : A),
    ofAlg ((zeroAtSkeleton x ⊔ j : Skeleton A) : A), (posetZeroAt_iff _ _).mpr rfl,
    isLUB_sup_skeleton (zeroAtSkeleton x) j,
    by rw [coe_zeroAtSkeleton, hset]; exact isGreatest_skAct x j⟩⟩
  rw [(posetZeroAt_iff _ _).mp hi] at hij hk
  rw [hij.unique (isLUB_sup_skeleton (zeroAtSkeleton x) j), hset] at hk
  exact hk.unique (isGreatest_skAct x j)
theorem posetMulOneAt_iff (a b : A) (p : InducedPoset A) :
    PosetMulOneAt (skeletonSet A) (ofAlg a) (ofAlg b) p ↔ p = ofAlg (a * oneAt b) := by
  have hc : (aᶜ + zeroAt b)ᶜ = a * oneAt b := by
    simp only [IMonoid.compl_add, IMonoid.compl_compl, ← HasUnitCoherence.oneAt_eq_compl_zeroAt]
  refine ⟨fun ⟨ac, jb, k, l, hac, hjb, hk, hl, hp⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg aᶜ,
    ofAlg (zeroAtSkeleton b : A), ofAlg (skAct a (zeroAtSkeleton b) : A), ofAlg (aᶜ + zeroAt b),
    (posetCompl_iff _ _).mpr rfl, (posetZeroAt_iff _ _).mpr rfl,
    (posetSkAct_iff a (zeroAtSkeleton b) _).mpr rfl, isLUB_compl_add_zeroAt_skAct a b,
    (posetCompl_iff _ _).mpr (by rw [toAlg_ofAlg, hc])⟩⟩
  rw [(posetCompl_iff _ _).mp hac] at hl; rw [(posetZeroAt_iff _ _).mp hjb] at hk
  rw [(posetSkAct_iff a (zeroAtSkeleton b) k).mp hk] at hl
  rw [hl.unique (isLUB_compl_add_zeroAt_skAct a b), posetCompl_iff, toAlg_ofAlg, hc] at hp
  exact hp
theorem posetOneAtMul_iff (a b : A) (p : InducedPoset A) :
    PosetOneAtMul (skeletonSet A) (ofAlg a) (ofAlg b) p ↔ p = ofAlg (oneAt a * b) := by
  have hlub : IsLUB {ofAlg (b * oneAt a),
      ofAlg ((zeroAtSkeleton a ⊔ zeroAtSkeleton b : Skeleton A) : A)} (ofAlg (oneAt a * b)) := by
    rw [sup_comm, ← oneAt_zeroAt a, ← coe_zeroAtSkeleton a]
    exact isLUB_mul_oneAt_sup_zeroAt (zeroAtSkeleton a) (mem_fiberSet_iff.mpr rfl)
  refine ⟨fun ⟨ia, jb, ij, b1i, hia, hjb, hij, hb1i, hp⟩ ↦ ?_, fun h ↦ h ▸
    ⟨ofAlg (zeroAtSkeleton a : A), ofAlg (zeroAtSkeleton b : A),
      ofAlg ((zeroAtSkeleton a ⊔ zeroAtSkeleton b : Skeleton A) : A), ofAlg (b * oneAt a),
      (posetZeroAt_iff _ _).mpr rfl, (posetZeroAt_iff _ _).mpr rfl,
      isLUB_sup_skeleton (zeroAtSkeleton a) (zeroAtSkeleton b),
      (posetMulOneAt_iff _ _ _).mpr rfl, hlub⟩⟩
  rw [(posetZeroAt_iff _ _).mp hia, (posetZeroAt_iff _ _).mp hjb] at hij
  rw [hij.unique (isLUB_sup_skeleton (zeroAtSkeleton a) (zeroAtSkeleton b)),
    (posetMulOneAt_iff _ _ _).mp hb1i] at hp
  exact hp.unique hlub
theorem posetMul_iff (a b : A) (p : InducedPoset A) :
    PosetMul (skeletonSet A) (ofAlg a) (ofAlg b) p ↔ p = ofAlg (a * b) := by
  refine ⟨fun ⟨a1b, iab, ha1b, hiab, hp⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg (a * oneAt b),
    ofAlg (oneAt a * b), (posetMulOneAt_iff _ _ _).mpr rfl, (posetOneAtMul_iff _ _ _).mpr rfl,
    isGLB_mul_oneAt_and_oneAt_swap a b⟩⟩
  rw [(posetMulOneAt_iff _ _ _).mp ha1b, (posetOneAtMul_iff _ _ _).mp hiab] at hp
  exact hp.unique (isGLB_mul_oneAt_and_oneAt_swap a b)
theorem posetAdd_iff (a b : A) (s : InducedPoset A) :
    PosetAdd (skeletonSet A) (ofAlg a) (ofAlg b) s ↔ s = ofAlg (a + b) := by
  refine ⟨fun ⟨ac, bc, p, hac, hbc, hp, hs⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofAlg aᶜ, ofAlg bᶜ,
    ofAlg (aᶜ * bᶜ), (posetCompl_iff _ _).mpr rfl, (posetCompl_iff _ _).mpr rfl,
    (posetMul_iff _ _ _).mpr rfl, (posetCompl_iff _ _).mpr (by
      rw [toAlg_ofAlg, ← IMonoid.add_eq_compl_mul_compl])⟩⟩
  rw [(posetCompl_iff _ _).mp hac, (posetCompl_iff _ _).mp hbc] at hp
  rw [(posetMul_iff _ _ _).mp hp, posetCompl_iff, toAlg_ofAlg,
    ← IMonoid.add_eq_compl_mul_compl] at hs
  exact hs

end AlgebraPosetEquiv

end PosetExpressibility

/-- Combined expressibility of `(0, 1, ᶜ, *, +)` in `(InducedPoset A, skeletonSet A)`. -/
theorem mkAlgebra_ops_expressible (A : Type*) [IUband A] [MKAlgebra A] (a b : A) :
    (∀ z, PosetZero z ↔ z = ofAlg (0 : A)) ∧
    (∀ o, PosetOne (skeletonSet A) o ↔ o = ofAlg (1 : A)) ∧
    (∀ c, PosetCompl (skeletonSet A) (ofAlg a) c ↔ c = ofAlg aᶜ) ∧
    (∀ p, PosetMul (skeletonSet A) (ofAlg a) (ofAlg b) p ↔ p = ofAlg (a * b)) ∧
    (∀ s, PosetAdd (skeletonSet A) (ofAlg a) (ofAlg b) s ↔ s = ofAlg (a + b)) :=
  ⟨fun _ ↦ posetZero_iff, posetOne_iff, posetCompl_iff _, posetMul_iff a b, posetAdd_iff a b⟩

/-- A McCarthy algebra is uniquely determined by its `sℓ`-decorated poset: if two `MKAlgebra`
structures on `A` induce the same `AddLE` order and the same semilattice skeleton, their
constants and operations `(0, 1, ᶜ, *, +)` coincide. -/
theorem mkAlgebra_ops_eq_of_addLE_iff_and_skeletonSet_eq {A : Type*}
    (inst₁ : IUband A) (hmk₁ : @MKAlgebra A inst₁) (inst₂ : IUband A) (hmk₂ : @MKAlgebra A inst₂)
    (hadd : ∀ x y : A, @AddLE A inst₁.toAdd x y ↔ @AddLE A inst₂.toAdd x y)
    (hskel : {x : A | x = @zeroAt A inst₁.toIMonoid x} =
      {x : A | x = @zeroAt A inst₂.toIMonoid x}) :
    inst₁.zero = inst₂.zero ∧ inst₁.one = inst₂.one ∧
      inst₁.compl = inst₂.compl ∧ inst₁.mul = inst₂.mul ∧ inst₁.add = inst₂.add := by
  let po₁ := @InducedPoset.instPartialOrder A inst₁ hmk₁
  let po₂ := @InducedPoset.instPartialOrder A inst₂ hmk₂
  have hpo : po₁ = po₂ := PartialOrder.ext fun x y ↦ hadd x.toAlg y.toAlg
  let S₁ := @skeletonSet A inst₁; let S₂ := @skeletonSet A inst₂
  have hS : S₁ = S₂ := by
    ext x; change x.toAlg ∈ {x : A | x = @zeroAt A inst₁.toIMonoid x} ↔
      x.toAlg ∈ {x : A | x = @zeroAt A inst₂.toIMonoid x}; rw [hskel]
  have h0 : inst₁.zero = inst₂.zero := by
    have p : @PosetZero _ po₁ (ofAlg inst₁.zero) := (@posetZero_iff A inst₁ hmk₁ _).mpr rfl
    rw [hpo] at p; exact ofAlg_inj.mp ((@posetZero_iff A inst₂ hmk₂ _).mp p)
  have h1 : inst₁.one = inst₂.one := by
    have p : @PosetOne _ po₁ S₁ (ofAlg inst₁.one) := (@posetOne_iff A inst₁ hmk₁ _).mpr rfl
    rw [hpo, hS] at p; exact ofAlg_inj.mp ((@posetOne_iff A inst₂ hmk₂ _).mp p)
  have hc : ∀ x : A, inst₁.compl x = inst₂.compl x := fun x ↦ by
    have p : @PosetCompl _ po₁ S₁ (ofAlg x) (ofAlg (inst₁.compl x)) :=
      (@posetCompl_iff A inst₁ hmk₁ _ _).mpr rfl
    rw [hpo, hS] at p; exact ofAlg_inj.mp ((@posetCompl_iff A inst₂ hmk₂ _ _).mp p)
  have hm : ∀ x y : A, inst₁.mul x y = inst₂.mul x y := fun x y ↦ by
    have p : @PosetMul _ po₁ S₁ (ofAlg x) (ofAlg y) (ofAlg (inst₁.mul x y)) :=
      (@posetMul_iff A inst₁ hmk₁ x y _).mpr rfl
    rw [hpo, hS] at p; exact ofAlg_inj.mp ((@posetMul_iff A inst₂ hmk₂ x y _).mp p)
  have ha : ∀ x y : A, inst₁.add x y = inst₂.add x y := fun x y ↦ by
    have p : @PosetAdd _ po₁ S₁ (ofAlg x) (ofAlg y) (ofAlg (inst₁.add x y)) :=
      (@posetAdd_iff A inst₁ hmk₁ x y _).mpr rfl
    rw [hpo, hS] at p; exact ofAlg_inj.mp ((@posetAdd_iff A inst₂ hmk₂ x y _).mp p)
  exact ⟨h0, h1, funext hc, funext fun x ↦ funext (hm x), funext fun x ↦ funext (ha x)⟩

/-- Build a `SLDecoratedIso` from an `iUbandLang`-isomorphism `e : A ≃[iUbandLang] B`. -/
@[expose] def slDecoratedIsoOfEquiv {A B : Type*} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B]
    (e : A ≃[iUbandLang] B) :
    SLDecoratedIso (InducedPoset A) (InducedPoset B) (skeletonSet A) (skeletonSet B) where
  toOrderIso :=
    { toFun := fun x ↦ ofAlg (e x.toAlg)
      invFun := fun y ↦ ofAlg (e.symm y.toAlg)
      left_inv := fun x ↦ InducedPoset.ext (e.symm_apply_apply x.toAlg)
      right_inv := fun y ↦ InducedPoset.ext (e.apply_symm_apply y.toAlg)
      map_rel_iff' := fun {x y} ↦ by
        simp only [Equiv.coe_fn_mk, InducedPoset.le_iff, addLE_iff, ← IMonoid.map_add,
          e.injective.eq_iff] }
  mem_iff x := by
    change ofAlg (e x.toAlg) ∈ skeletonSet B ↔ x ∈ skeletonSet A
    simp only [mem_skeletonSet_iff, ← IMonoid.map_zeroAt, e.injective.eq_iff]
@[simp] theorem slDecoratedIsoOfEquiv_apply {A B : Type*} [IUband A] [MKAlgebra A] [IUband B]
    [MKAlgebra B] (e : A ≃[iUbandLang] B) (x : InducedPoset A) :
    slDecoratedIsoOfEquiv e x = ofAlg (e x.toAlg) := rfl
@[simp] theorem slDecoratedIsoOfEquiv_symm_apply {A B : Type*} [IUband A] [MKAlgebra A]
    [IUband B] [MKAlgebra B] (e : A ≃[iUbandLang] B) (y : InducedPoset B) :
    (slDecoratedIsoOfEquiv e).toOrderIso.symm y = ofAlg (e.symm y.toAlg) := rfl

/-- Build an `iUbandLang`-isomorphism `A ≃[iUbandLang] B` from a `SLDecoratedIso` between their
`sℓ`-decorated posets. -/
def equivOfSLDecoratedIso {A B : Type*} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B]
    (φ : SLDecoratedIso (InducedPoset A) (InducedPoset B) (skeletonSet A) (skeletonSet B)) :
    A ≃[iUbandLang] B :=
  let e : A ≃ B := (InducedPoset.equivAlg A).symm.trans
    (φ.toOrderIso.toEquiv.trans (InducedPoset.equivAlg B))
  have hmul : ∀ x y : A, e (x * y) = e x * e y := fun x y ↦ by
    have hp := (posetMul_map_iff φ (ofAlg x) (ofAlg y) (ofAlg (x * y))).mpr
      ((posetMul_iff x y _).mpr rfl)
    exact ofAlg_inj.mp ((posetMul_iff (e x) (e y) _).mp hp)
  have hone : e 1 = 1 := by
    have hp := (posetOne_map_iff φ (ofAlg (1 : A))).mpr (posetOne_iff _ |>.mpr rfl)
    exact ofAlg_inj.mp ((posetOne_iff _).mp hp)
  have hcompl : ∀ x : A, e xᶜ = (e x)ᶜ := fun x ↦ by
    have hp := (posetCompl_map_iff φ (ofAlg x) (ofAlg xᶜ)).mpr ((posetCompl_iff _ _).mpr rfl)
    exact ofAlg_inj.mp ((posetCompl_iff _ _).mp hp)
  IMonoid.mkEquiv e hmul hone hcompl
@[simp] theorem equivOfSLDecoratedIso_apply {A B : Type*} [IUband A] [MKAlgebra A] [IUband B]
    [MKAlgebra B] (φ : SLDecoratedIso (InducedPoset A) (InducedPoset B)
      (skeletonSet A) (skeletonSet B)) (x : A) :
    equivOfSLDecoratedIso φ x = (φ (ofAlg x)).toAlg := by unfold equivOfSLDecoratedIso; rfl
@[simp] theorem equivOfSLDecoratedIso_symm_apply {A B : Type*} [IUband A] [MKAlgebra A]
    [IUband B] [MKAlgebra B] (φ : SLDecoratedIso (InducedPoset A) (InducedPoset B)
      (skeletonSet A) (skeletonSet B)) (y : B) :
    (equivOfSLDecoratedIso φ).symm y = (φ.toOrderIso.symm (ofAlg y)).toAlg := by
  unfold equivOfSLDecoratedIso; rfl

/-- Two MK-algebras `A` and `B` are `iUbandLang`-isomorphic if and only if their `sℓ`-decorated
posets are isomorphic. -/
theorem nonempty_equiv_iff_nonempty_slDecoratedIso {A : Type u} {B : Type v}
    [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B] :
    Nonempty (A ≃[iUbandLang] B) ↔
      Nonempty (SLDecoratedIso (InducedPoset A) (InducedPoset B) (skeletonSet A) (skeletonSet B)) :=
  ⟨fun ⟨e⟩ ↦ ⟨slDecoratedIsoOfEquiv e⟩, fun ⟨φ⟩ ↦ ⟨equivOfSLDecoratedIso φ⟩⟩

/-- Open order-isomorphism problem: if two MK-algebras `A` and `B` have order-isomorphic induced
posets `InducedPoset A ≃o InducedPoset B`, are they isomorphic as `iUbandLang`-algebras? -/
@[expose] def OrderIsoImpliesAlgebraIsoProblem : Prop :=
  ∀ {A : Type u} {B : Type v} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B],
    Nonempty (InducedPoset A ≃o InducedPoset B) → Nonempty (A ≃[iUbandLang] B)
theorem orderIsoImpliesAlgebraIsoProblem_def :
    OrderIsoImpliesAlgebraIsoProblem.{u, v} =
      ∀ {A : Type u} {B : Type v} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B],
        Nonempty (InducedPoset A ≃o InducedPoset B) → Nonempty (A ≃[iUbandLang] B) := rfl
@[simp] theorem orderIsoImpliesAlgebraIsoProblem_iff :
    OrderIsoImpliesAlgebraIsoProblem.{u, v} ↔
      ∀ {A : Type u} {B : Type v} [IUband A] [MKAlgebra A] [IUband B] [MKAlgebra B],
        Nonempty (InducedPoset A ≃o InducedPoset B) → Nonempty (A ≃[iUbandLang] B) := Iff.rfl

end DecoratedPosetTheory

end Papers.arxiv_2503_10816
