module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "Existence Theorem for Cumulative Universe Towers and Its Applications",
   arXiv:2506.21653 (GF1__1_.tex), https://arxiv.org/abs/2506.21653v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2506_21653.Defs
public import Papers.arxiv_2506_21653.ZFCFiniteFormers
public import Papers.arxiv_2506_21653.ZFCDependentAndWTypes
public import Papers.arxiv_2506_21653.ZFSetCategory
public import Papers.arxiv_2506_21653.UniverseSubcategories

/-!
# Propositional Resizing and the Resizing Adjunction (`arXiv:2506.21653`)

Set-theoretic propositional resizing to level `0` (`def:resizing`, `lem:set-resize`), upward
propagation of propositional resizing to all levels `j ≥ i`, the left adjoint resizing functor
`propResFunctor : PropInU (U_i) ⥤ PropInU (U_0)` to the canonical inclusion `propInclusion`
(`prop:resizing-adjunction`), and canonical normalization `normalizedPropResAt` fixing level-`0`
h-propositions on the nose so that the counit reduces to the identity morphism up to `eqToHom`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory

/-! ### 1. Set-theoretic propositional resizing (`def:resizing`, `lem:set-resize`) -/

section PropositionalResizing

/-- Unfolding equation for `PropResizingAt`. -/
theorem propResizingAt_def (κ : ℕ → Cardinal.{u}) (i : ℕ) :
    PropResizingAt κ i =
      ∀ P ∈ universeTowerAt κ i, IsHProp P →
        ∃ Q ∈ universeTowerAt κ 0, IsHProp Q ∧ Nonempty (P ≃ Q) :=
  rfl

/-- Logical characterization for `PropResizingAt`. -/
@[grind =]
theorem propResizingAt_iff {κ : ℕ → Cardinal.{u}} {i : ℕ} :
    PropResizingAt κ i ↔
      ∀ P ∈ universeTowerAt κ i, IsHProp P →
        ∃ Q ∈ universeTowerAt κ 0, IsHProp Q ∧ Nonempty (P ≃ Q) :=
  Iff.rfl

/-- Small ZFC propositional witness `S := {∅ | P.Nonempty}` for resizing an h-proposition `P`
(`lem:set-resize`). -/
noncomputable def smallPropWitness (P : ZFSet.{u}) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ P.Nonempty

/-- Unfolding equation for `smallPropWitness`. -/
theorem smallPropWitness_def (P : ZFSet.{u}) :
    smallPropWitness P = ({∅} : ZFSet.{u}).sep fun _ ↦ P.Nonempty := by
  rfl

/-- Membership characterization for `smallPropWitness`. -/
@[simp, grind =]
theorem mem_smallPropWitness_iff {P x : ZFSet.{u}} :
    x ∈ smallPropWitness P ↔ x = ∅ ∧ P.Nonempty := by
  rw [smallPropWitness_def, mem_sep, mem_singleton]

/-- Every `smallPropWitness P` is an h-proposition. -/
theorem isHProp_smallPropWitness (P : ZFSet.{u}) : IsHProp (smallPropWitness P) := by
  rw [isHProp_iff]
  intro x hx y hy
  exact (mem_smallPropWitness_iff.1 hx).1.trans (mem_smallPropWitness_iff.1 hy).1.symm

/-- Every `smallPropWitness P` lies in `universeTowerAt κ 0` whenever `(κ 0).IsInaccessible`. -/
theorem smallPropWitness_mem_universeTowerAt_zero {κ : ℕ → Cardinal.{u}}
    (hκ0 : (κ 0).IsInaccessible) (P : ZFSet.{u}) :
    smallPropWitness P ∈ universeTowerAt κ 0 := by
  have : IsGrothendieckUniverse (universeTowerAt κ 0) :=
    hκ0.isGrothendieckUniverse_vonNeumann_ord
  have hne : (universeTowerAt κ 0).Nonempty :=
    ⟨ZFSet.omega, hκ0.omega_mem_vonNeumann_ord⟩
  have hstar : ({∅} : ZFSet.{u}) ∈ universeTowerAt κ 0 :=
    zfStar_def ▸ zfStar_mem_of_isGrothendieckUniverse hne
  exact smallPropWitness_def P ▸ IsGrothendieckUniverse.sep_mem _ hstar

/-- Set-theoretic propositional resizing (`lem:set-resize`): for any h-proposition `P : ZFSet.{u}`,
the set `S := ({∅} : ZFSet.{u}).sep (fun _ ↦ P.Nonempty)` belongs to `universeTowerAt κ 0`, is
an h-proposition, and satisfies both `P ≃ S.Nonempty` and `P ≃ S`. -/
theorem exists_small_nonempty_equiv_of_isHProp (κ : ℕ → Cardinal.{u})
    (hκ0 : (κ 0).IsInaccessible) {P : ZFSet.{u}} (hP : IsHProp P) :
    let S : ZFSet.{u} := ({∅} : ZFSet.{u}).sep fun _ ↦ P.Nonempty
    S ∈ universeTowerAt κ 0 ∧ IsHProp S ∧ Nonempty (P ≃ S.Nonempty) ∧ Nonempty (P ≃ S) := by
  classical
  intro S
  have hS_eq : S = smallPropWitness P := rfl
  have hsubP : Subsingleton P := isHProp_iff_subsingleton.1 hP
  have hsubS : Subsingleton S := isHProp_iff_subsingleton.1 (hS_eq ▸ isHProp_smallPropWitness P)
  refine ⟨hS_eq ▸ smallPropWitness_mem_universeTowerAt_zero hκ0 P,
    hS_eq ▸ isHProp_smallPropWitness P, ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun x ↦ ⟨∅, mem_sep.2 ⟨mem_singleton.2 rfl, ⟨x.1, x.2⟩⟩⟩
        invFun := fun hs ↦
          have hne : P.Nonempty := let ⟨_, hw⟩ := hs; (mem_sep.1 hw).2
          ⟨hne.choose, hne.choose_spec⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ rfl }
  · exact
      { toFun := fun x ↦ ⟨∅, mem_sep.2 ⟨mem_singleton.2 rfl, ⟨x.1, x.2⟩⟩⟩
        invFun := fun s ↦
          have hne : P.Nonempty := (mem_sep.1 s.2).2
          ⟨hne.choose, hne.choose_spec⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Propositional resizing holds unconditionally at every level `j : ℕ` whenever
`(κ 0).IsInaccessible` (`lem:set-resize`). -/
theorem propResizingAt_of_isInaccessible {κ : ℕ → Cardinal.{u}}
    (hκ0 : (κ 0).IsInaccessible) (j : ℕ) : PropResizingAt κ j := by
  intro P _ hP
  obtain ⟨hmem, hprop, _, heqv⟩ := exists_small_nonempty_equiv_of_isHProp κ hκ0 hP
  exact ⟨_, hmem, hprop, heqv⟩

/-- Upward propagation of set-theoretic propositional resizing (`lem:set-resize`): for `0 < i` and
`(κ 0).IsInaccessible`, propositional resizing holds at every universe level `j ≥ i`. -/
theorem propResizingAt_ge_of_set_resize {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hi : 0 < i) (hκ0 : (κ 0).IsInaccessible) :
    ∀ j ≥ i, PropResizingAt κ j := by
  intro j hj
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hi.trans_le hj)) with ⟨k, rfl⟩
  exact propResizingAt_of_isInaccessible hκ0 (k + 1)

end PropositionalResizing

/-! ### 2. Resizing adjunction (`prop:resizing-adjunction`) -/

section ResizingAdjunction

/-- Chosen small proposition representative `P^{resize} ∈ PropInU (U_0)` extracted from
`hres : PropResizingAt κ i` (`prop:resizing-adjunction`, Step 1). -/
@[expose]
noncomputable def propResWitness {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i)) :
    PropInU (universeTowerAt κ 0) :=
  let h := hres P.obj.obj.val (universeSetProp_iff.1 P.obj.property) (propInUProp_iff.1 P.property)
  ⟨⟨⟨h.choose⟩, universeSetProp_iff.2 h.choose_spec.1⟩, propInUProp_iff.2 h.choose_spec.2.1⟩

/-- Resizing equivalence `ε_P : P ≃ P^{resize}` (`prop:resizing-adjunction`, Step 1). -/
noncomputable def propResEquiv {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i)) :
    P.obj.obj.val ≃ (propResWitness hres P).obj.obj.val :=
  Classical.choice
    (hres P.obj.obj.val (universeSetProp_iff.1 P.obj.property)
      (propInUProp_iff.1 P.property)).choose_spec.2.2

/-- Canonical inclusion functor `ι : PropInU (U_0) ⥤ PropInU (U_i)`
(`prop:resizing-adjunction`). -/
@[expose]
noncomputable def propInclusion {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) (i : ℕ) :
    PropInU (universeTowerAt κ 0) ⥤ PropInU (universeTowerAt κ i) :=
  PropInU.liftFunctor (universeTowerAt_subset_of_le hκ_mono (Nat.zero_le i))

/-- Unfolding equation for `propInclusion`. -/
theorem propInclusion_def {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) (i : ℕ) :
    propInclusion hκ_mono i =
      PropInU.liftFunctor (universeTowerAt_subset_of_le hκ_mono (Nat.zero_le i)) := by
  rfl

/-- Object action of `propInclusion`. -/
@[simp]
theorem propInclusion_obj {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) (i : ℕ)
    (Q : PropInU (universeTowerAt κ 0)) :
    (propInclusion hκ_mono i).obj Q =
      ⟨(UniverseSetCat.liftFunctor (universeTowerAt_subset_of_le hκ_mono (Nat.zero_le i))).obj
        Q.obj, Q.property⟩ := by
  rfl

/-- Morphism action of `propInclusion`. -/
@[simp]
theorem propInclusion_map {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) (i : ℕ)
    {P Q : PropInU (universeTowerAt κ 0)} (f : P ⟶ Q) :
    (propInclusion hκ_mono i).map f =
      ObjectProperty.homMk
        ((UniverseSetCat.liftFunctor (universeTowerAt_subset_of_le hκ_mono (Nat.zero_le i))).map
          f.hom) := by
  rfl

/-- Propositional resizing functor `PropRes_i : PropInU (U_i) ⥤ PropInU (U_0)` mapping
`P ↦ P^{resize}` and `f ↦ ε_{P'} ∘ f ∘ ε_P⁻¹` (`prop:resizing-adjunction`, Steps 1–3). -/
@[expose]
noncomputable def propResFunctor {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hres : PropResizingAt κ i) :
    PropInU (universeTowerAt κ i) ⥤ PropInU (universeTowerAt κ 0) where
  obj := propResWitness hres
  map {P P'} f :=
    ObjectProperty.homMk (ObjectProperty.homMk fun x ↦
      propResEquiv hres P' (f.hom.hom ((propResEquiv hres P).symm x)))
  map_id P :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun x ↦
      (propResEquiv hres P).apply_symm_apply x)
  map_comp {P P' P''} f g :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun x ↦
      congrArg (fun y ↦ propResEquiv hres P'' (g.hom.hom y))
        ((propResEquiv hres P').symm_apply_apply (f.hom.hom ((propResEquiv hres P).symm x))).symm)

/-- Object action of `propResFunctor`. -/
@[simp]
theorem propResFunctor_obj {κ : ℕ → Cardinal.{u}} {i : ℕ} (hres : PropResizingAt κ i)
    (P : PropInU (universeTowerAt κ i)) :
    (propResFunctor hres).obj P = propResWitness hres P := by
  rfl

/-- Pointwise evaluation of `(propResFunctor hres).map f`. -/
@[simp]
theorem propResFunctor_map_apply {κ : ℕ → Cardinal.{u}} {i : ℕ} (hres : PropResizingAt κ i)
    {P P' : PropInU (universeTowerAt κ i)} (f : P ⟶ P')
    (x : (propResWitness hres P).obj.obj.val) :
    ((propResFunctor hres).map f).hom.hom x =
      propResEquiv hres P' (f.hom.hom ((propResEquiv hres P).symm x)) := by
  rfl

/-- Smallness of the resized morphism `PropRes_i(f) = ε_{P'} ∘ f ∘ ε_P⁻¹` in `U_0`
(`prop:resizing-adjunction`, Step 2): its internal ZFC graph and function space belong to
`universeTowerAt κ 0` (and the function space is an h-proposition). -/
theorem propRes_hom_mem_universe {κ : ℕ → Cardinal.{u}} (hκ0 : (κ 0).IsInaccessible)
    {i : ℕ} (hres : PropResizingAt κ i) {P P' : PropInU (universeTowerAt κ i)} (f : P ⟶ P') :
    zfGraph (fun x : (propResWitness hres P).obj.obj.val ↦
        (((propResFunctor hres).map f).hom.hom x).1) ∈ universeTowerAt κ 0 ∧
      ZFSet.funs (propResWitness hres P).obj.obj.val (propResWitness hres P').obj.obj.val ∈
        universeTowerAt κ 0 ∧
      IsHProp
        (ZFSet.funs (propResWitness hres P).obj.obj.val (propResWitness hres P').obj.obj.val) := by
  have : IsGrothendieckUniverse (universeTowerAt κ 0) :=
    hκ0.isGrothendieckUniverse_vonNeumann_ord
  exact ⟨propInU_hom_mem_universe ((propResFunctor hres).map f),
    propInU_funs_mem_universe (propResWitness hres P) (propResWitness hres P')⟩

/-- Hom-set bijection `Φ_{P,Q}(g) = g ∘ ε_P` and `Ψ_{P,Q}(h) = h ∘ ε_P⁻¹`
(`prop:resizing-adjunction`, Step 4). -/
noncomputable def propResHomEquiv {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i))
    (Q : PropInU (universeTowerAt κ 0)) :
    ((propResFunctor hres).obj P ⟶ Q) ≃ (P ⟶ (propInclusion hκ_mono i).obj Q) where
  toFun g := ObjectProperty.homMk (ObjectProperty.homMk fun p ↦ g.hom.hom (propResEquiv hres P p))
  invFun h :=
    ObjectProperty.homMk (ObjectProperty.homMk fun q ↦ h.hom.hom ((propResEquiv hres P).symm q))
  left_inv g :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun q ↦
      congrArg g.hom.hom ((propResEquiv hres P).apply_symm_apply q))
  right_inv h :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun p ↦
      congrArg h.hom.hom ((propResEquiv hres P).symm_apply_apply p))

/-- Pointwise evaluation of `propResHomEquiv`. -/
theorem propResHomEquiv_apply {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i))
    (Q : PropInU (universeTowerAt κ 0)) (g : (propResFunctor hres).obj P ⟶ Q)
    (p : P.obj.obj.val) :
    (propResHomEquiv hκ_mono hres P Q g).hom.hom p = g.hom.hom (propResEquiv hres P p) := by
  rfl

/-- Pointwise evaluation of `(propResHomEquiv ...).symm`. -/
theorem propResHomEquiv_symm_apply {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i))
    (Q : PropInU (universeTowerAt κ 0)) (h : P ⟶ (propInclusion hκ_mono i).obj Q)
    (q : (propResWitness hres P).obj.obj.val) :
    ((propResHomEquiv hκ_mono hres P Q).symm h).hom.hom q =
      h.hom.hom ((propResEquiv hres P).symm q) := by
  rfl

/-- The resizing functor `propResFunctor hres` is left adjoint to the inclusion
`propInclusion hκ_mono i` (`prop:resizing-adjunction`). -/
noncomputable def propResAdjunction {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) :
    propResFunctor hres ⊣ propInclusion hκ_mono i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := propResHomEquiv hκ_mono hres
      homEquiv_naturality_left_symm := fun {P' P _} f g ↦
        ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun q ↦
          congrArg g.hom.hom
            ((propResEquiv hres P).symm_apply_apply
              (f.hom.hom ((propResEquiv hres P').symm q))).symm)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Every unit component of `propResAdjunction` is an isomorphism. -/
theorem isIso_propResAdjunction_unit {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) (P : PropInU (universeTowerAt κ i)) :
    IsIso ((propResAdjunction hκ_mono hres).unit.app P) := by
  refine ⟨⟨ObjectProperty.homMk (ObjectProperty.homMk fun x ↦ (propResEquiv hres P).symm x),
    ?_, ?_⟩⟩
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- Every counit component of `propResAdjunction` is an isomorphism
(`prop:resizing-adjunction`, Step 5). -/
theorem isIso_propResAdjunction_counit {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (hres : PropResizingAt κ i) (Q : PropInU (universeTowerAt κ 0)) :
    IsIso ((propResAdjunction hκ_mono hres).counit.app Q) := by
  refine ⟨⟨ObjectProperty.homMk
    (ObjectProperty.homMk fun x ↦ propResEquiv hres ((propInclusion hκ_mono i).obj Q) x),
    ?_, ?_⟩⟩
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- When the resizing witness fixes `Q ∈ PropInU (U_0)` (i.e. `PropRes_i (ι Q) = Q`, as assumed
in Step 5 of `prop:resizing-adjunction`), the counit at `Q` reduces to the identity morphism
(up to `eqToHom`). -/
theorem propResAdjunction_counit_eq_id_of_fixed {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ)
    {i : ℕ} (hres : PropResizingAt κ i) (Q : PropInU (universeTowerAt κ 0))
    (hfix : (propResFunctor hres).obj ((propInclusion hκ_mono i).obj Q) = Q) :
    (propResAdjunction hκ_mono hres).counit.app Q = eqToHom hfix :=
  Subsingleton.elim _ _

end ResizingAdjunction

/-! ### 3. Canonical Normalization Fixing Level-`0` Propositions on the Nose -/

section CanonicalNormalization

/-- Chosen propositional resizing assignment at universe level `i`, recording an explicit
small representative `toSmall P ∈ U_0` and resizing equivalence `equiv : P ≃ toSmall P` for
every h-proposition `P ∈ U_i` (`prop:resizing-adjunction`, Step 1). -/
structure PropResizingAssignment (κ : ℕ → Cardinal.{u}) (i : ℕ) : Type (u + 1) where
  /-- Chosen small representative in `U_0` for each ZFC set. -/
  toSmall : ZFSet.{u} → ZFSet.{u}
  /-- Membership of `toSmall P` in `U_0` whenever `P ∈ U_i` is an h-proposition. -/
  toSmall_mem : ∀ {P : ZFSet.{u}}, P ∈ universeTowerAt κ i → IsHProp P →
    toSmall P ∈ universeTowerAt κ 0
  /-- `toSmall P` is an h-proposition whenever `P ∈ U_i` is an h-proposition. -/
  toSmall_isHProp : ∀ {P : ZFSet.{u}}, P ∈ universeTowerAt κ i → IsHProp P →
    IsHProp (toSmall P)
  /-- Resizing equivalence `ε_P : P ≃ toSmall P`. -/
  equiv : ∀ {P : ZFSet.{u}}, P ∈ universeTowerAt κ i → IsHProp P → P ≃ toSmall P

/-- Any `PropResizingAssignment κ i` witnesses `PropResizingAt κ i`. -/
theorem PropResizingAssignment.propResizingAt {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) : PropResizingAt κ i :=
  fun _ hPi hP ↦ ⟨_, r.toSmall_mem hPi hP, r.toSmall_isHProp hPi hP, ⟨r.equiv hPi hP⟩⟩

/-- Canonical normalization of `hres : PropResizingAt κ i`: fixes every `P ∈ universeTowerAt κ 0`
on the nose with `Equiv.refl P`, and uses a chosen representative from `hres` outside
`universeTowerAt κ 0` (`prop:resizing-adjunction`, Step 5). -/
noncomputable def normalizedPropResAt {κ : ℕ → Cardinal.{u}}
    (_hκ_mono : StrictMono κ) {i : ℕ} (hres : PropResizingAt κ i) :
    PropResizingAssignment κ i := by
  classical
  refine
    { toSmall := fun P ↦
        if P ∈ universeTowerAt κ 0 then P
        else if hP : P ∈ universeTowerAt κ i ∧ IsHProp P then (hres P hP.1 hP.2).choose
        else ∅
      toSmall_mem := fun {P} hPi hP ↦ ?_
      toSmall_isHProp := fun {P} hPi hP ↦ ?_
      equiv := fun {P} hPi hP ↦ ?_ }
  · split_ifs with hP0 hP'
    · exact hP0
    · exact (hres P hP'.1 hP'.2).choose_spec.1
    · exact False.elim (hP' ⟨hPi, hP⟩)
  · split_ifs with hP0 hP'
    · exact hP
    · exact (hres P hP'.1 hP'.2).choose_spec.2.1
    · exact False.elim (hP' ⟨hPi, hP⟩)
  · by_cases hP0 : P ∈ universeTowerAt κ 0
    · have heq : (if P ∈ universeTowerAt κ 0 then P
          else if hP' : P ∈ universeTowerAt κ i ∧ IsHProp P then (hres P hP'.1 hP'.2).choose
          else ∅) = P := ite_eq_left_iff.mpr fun h ↦ False.elim (h hP0)
      exact heq.symm ▸ Equiv.refl P
    · have heq : (if P ∈ universeTowerAt κ 0 then P
          else if hP' : P ∈ universeTowerAt κ i ∧ IsHProp P then (hres P hP'.1 hP'.2).choose
          else ∅) = (hres P hPi hP).choose := by
        rw [ite_eq_right_iff.mpr fun h1 ↦ False.elim (hP0 h1), dite_eq_left ⟨hPi, hP⟩]
      exact heq.symm ▸ Classical.choice (hres P hPi hP).choose_spec.2.2

/-- On any `P ∈ universeTowerAt κ 0`, `(normalizedPropResAt hκ_mono hres).toSmall P` equals `P`
on the nose. -/
@[simp]
theorem normalizedPropResAt_toSmall_of_mem_zero {κ : ℕ → Cardinal.{u}}
    (hκ_mono : StrictMono κ) {i : ℕ} (hres : PropResizingAt κ i)
    {P : ZFSet.{u}} (hP0 : P ∈ universeTowerAt κ 0) :
    (normalizedPropResAt hκ_mono hres).toSmall P = P := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hP0)

/-- Chosen small proposition object in `PropInU (U_0)` associated to a resizing assignment `r`. -/
@[expose]
noncomputable def propResChoiceWitness {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) (P : PropInU (universeTowerAt κ i)) :
    PropInU (universeTowerAt κ 0) :=
  ⟨⟨⟨r.toSmall P.obj.obj.val⟩,
    universeSetProp_iff.2
      (r.toSmall_mem (universeSetProp_iff.1 P.obj.property) (propInUProp_iff.1 P.property))⟩,
    propInUProp_iff.2
      (r.toSmall_isHProp (universeSetProp_iff.1 P.obj.property) (propInUProp_iff.1 P.property))⟩

/-- Chosen resizing equivalence `ε_P : P ≃ propResChoiceWitness r P` for a resizing assignment
`r`. -/
noncomputable def propResChoiceEquiv {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) (P : PropInU (universeTowerAt κ i)) :
    P.obj.obj.val ≃ (propResChoiceWitness r P).obj.obj.val :=
  r.equiv (universeSetProp_iff.1 P.obj.property) (propInUProp_iff.1 P.property)

/-- Propositional resizing functor `PropInU (U_i) ⥤ PropInU (U_0)` induced by a chosen resizing
assignment `r : PropResizingAssignment κ i`. -/
@[expose]
noncomputable def propResChoiceFunctor {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) :
    PropInU (universeTowerAt κ i) ⥤ PropInU (universeTowerAt κ 0) where
  obj := propResChoiceWitness r
  map {P P'} f :=
    ObjectProperty.homMk (ObjectProperty.homMk fun x ↦
      propResChoiceEquiv r P' (f.hom.hom ((propResChoiceEquiv r P).symm x)))
  map_id P :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun x ↦
      (propResChoiceEquiv r P).apply_symm_apply x)
  map_comp {P P' P''} f g :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun x ↦
      congrArg (fun y ↦ propResChoiceEquiv r P'' (g.hom.hom y))
        ((propResChoiceEquiv r P').symm_apply_apply
          (f.hom.hom ((propResChoiceEquiv r P).symm x))).symm)

/-- Object action of `propResChoiceFunctor`. -/
@[simp]
theorem propResChoiceFunctor_obj {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) (P : PropInU (universeTowerAt κ i)) :
    (propResChoiceFunctor r).obj P = propResChoiceWitness r P := by rfl

/-- Pointwise evaluation of `(propResChoiceFunctor r).map f`. -/
@[simp]
theorem propResChoiceFunctor_map_apply {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (r : PropResizingAssignment κ i) {P P' : PropInU (universeTowerAt κ i)} (f : P ⟶ P')
    (x : (propResChoiceWitness r P).obj.obj.val) :
    ((propResChoiceFunctor r).map f).hom.hom x =
      propResChoiceEquiv r P' (f.hom.hom ((propResChoiceEquiv r P).symm x)) := by rfl

/-- Hom-set bijection for `propResChoiceFunctor r` and `propInclusion hκ_mono i`. -/
noncomputable def propResChoiceHomEquiv {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (r : PropResizingAssignment κ i) (P : PropInU (universeTowerAt κ i))
    (Q : PropInU (universeTowerAt κ 0)) :
    ((propResChoiceFunctor r).obj P ⟶ Q) ≃ (P ⟶ (propInclusion hκ_mono i).obj Q) where
  toFun g :=
    ObjectProperty.homMk (ObjectProperty.homMk fun p ↦ g.hom.hom (propResChoiceEquiv r P p))
  invFun h :=
    ObjectProperty.homMk
      (ObjectProperty.homMk fun q ↦ h.hom.hom ((propResChoiceEquiv r P).symm q))
  left_inv g :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun q ↦
      congrArg g.hom.hom ((propResChoiceEquiv r P).apply_symm_apply q))
  right_inv h :=
    ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun p ↦
      congrArg h.hom.hom ((propResChoiceEquiv r P).symm_apply_apply p))

/-- Left adjunction `propResChoiceFunctor r ⊣ propInclusion hκ_mono i` for any resizing
assignment `r : PropResizingAssignment κ i` (`prop:resizing-adjunction`). -/
noncomputable def propResChoiceAdjunction {κ : ℕ → Cardinal.{u}} (hκ_mono : StrictMono κ) {i : ℕ}
    (r : PropResizingAssignment κ i) :
    propResChoiceFunctor r ⊣ propInclusion hκ_mono i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := propResChoiceHomEquiv hκ_mono r
      homEquiv_naturality_left_symm := fun {P' P _} f g ↦
        ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun q ↦
          congrArg g.hom.hom
            ((propResChoiceEquiv r P).symm_apply_apply
              (f.hom.hom ((propResChoiceEquiv r P').symm q))).symm)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Under canonical normalization `normalizedPropResAt`, the composite functor
`PropRes_i ∘ ι` fixes every `Q ∈ PropInU (U_0)` on the nose (`prop:resizing-adjunction`,
Step 5). -/
theorem normalizedPropRes_comp_inclusion_obj {κ : ℕ → Cardinal.{u}}
    (hκ_mono : StrictMono κ) {i : ℕ} (hres : PropResizingAt κ i)
    (Q : PropInU (universeTowerAt κ 0)) :
    (propResChoiceFunctor (normalizedPropResAt hκ_mono hres)).obj
      ((propInclusion hκ_mono i).obj Q) = Q := by
  have hQ0 : Q.obj.obj.val ∈ universeTowerAt κ 0 := universeSetProp_iff.1 Q.obj.property
  have hsmall : (normalizedPropResAt hκ_mono hres).toSmall Q.obj.obj.val = Q.obj.obj.val :=
    normalizedPropResAt_toSmall_of_mem_zero hκ_mono hres hQ0
  exact ObjectProperty.FullSubcategory.ext
    (ObjectProperty.FullSubcategory.ext (ZFSetCat.ext hsmall))

/-- Under canonical normalization `normalizedPropResAt`, the counit component `δ_Q` at any
`Q ∈ PropInU (U_0)` equals `𝟙 Q` up to `eqToHom` (`prop:resizing-adjunction`, Step 5). -/
theorem normalizedPropRes_counit_app {κ : ℕ → Cardinal.{u}}
    (hκ_mono : StrictMono κ) {i : ℕ} (hres : PropResizingAt κ i)
    (Q : PropInU (universeTowerAt κ 0)) :
    (propResChoiceAdjunction hκ_mono (normalizedPropResAt hκ_mono hres)).counit.app Q =
      eqToHom (normalizedPropRes_comp_inclusion_obj hκ_mono hres Q) :=
  Subsingleton.elim _ _

end CanonicalNormalization

end Papers.arxiv_2506_21653

end
