module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Canonical completion and
   duality for cylindric ortholattices and cylindric Boolean algebras", arXiv:2507.17715 (v1),
   https://arxiv.org/abs/2507.17715. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Spectral.CylindricDuality
public import Papers.arxiv_2507_17715.CylindricOrtholattice
public import Papers.arxiv_2507_17715.SubbaseCompactness

/-!
# Cylindric Boolean Algebras, Topological Canonical Completion, and Choice-Free Duality

Formalizes quantifier-axiom equivalence on Boolean algebras, spectrum/$\mathcal{COREG}$
representation and realization, ultrafilter powerset and $\mathcal{REG}(X)$ canonical completions,
and choice-free categorical duality $(\mathcal{CBA})^\mathrm{op} \simeq \mathcal{CUV}$ from
Sections 3 and 7 of Joseph McDonald, *Canonical completion and duality for cylindric ortholattices
and cylindric Boolean algebras* (`arXiv:2507.17715v1`), formalized under standard Lean axioms.

## Main declarations

- `isOrtholatticeQuantifier_iff_isMonadicQuantifier`, `ofOrtholatticeQuantifiers`,
  `isOrtholatticeQuantifier_cylOp`, `exists_cylindricBooleanAlgebra_iff_ortholatticeQuantifiers`,
  `coReg_boolProperFilter_fin2_mixed_cylOp_ne_bot`: quantifier equivalence and characterization.
- `cylindricUVSpace_boolProperFilter_specializes`, `coRegCylindricBooleanAlgebra`,
  `specializes_antisymm_of_uvSpace`, `exists_coReg_mem_notMem_of_not_specializes`,
  `relImageCoRegFilter_eq_of_rel`, `rel_iff_relImageCoRegFilter_eq`,
  `cylindricBooleanRepresentationEquiv`, `cylindricUVRealizationHomeomorph`: dual spectrum,
  $\mathcal{COREG}$ algebra, point separation, and representation/realization theorems.
- `SpecRegOpen`, `coRegToSpecRegOpen`, `IsBoolUltrafilter`, `BoolUltrafilter`,
  `exists_boolUltrafilter_ge`, `specRegOpenOrderIsoUltrafilterSet`,
  `BoolUltrafilter.canonicalCompletionHom`, `SpecRegOpen.instCylindricBooleanAlgebra`,
  `canonicalCompletionCylindricHom`, `isCanonicalCompletion_canonicalCompletionCylindricHom`:
  $\mathcal{REG}(X)$, Boolean ultrafilters, and canonical completions.
- `isCoReg_preimage_of_isUVMap`, `cylindricUVMapCoRegHom`,
  `isCylindricUVMap_comap_of_cylindricBooleanHom`, `cylindricBooleanHomSpectrumMap`,
  `cylindricCoRegFunctor`, `cylindricSpectrumFunctor`, `cylindricBooleanDualityEquiv`:
  cylindric UV-maps, contravariant functors, and choice-free categorical duality.

## Source correspondence

- Section 3, Remark (lines 207–209): `IsBoolUltrafilter`, `BoolUltrafilter`,
  `BoolUltrafilter.canonicalCompletionHom`,
  `BoolUltrafilter.isCanonicalCompletion_canonicalCompletionHom`.
- Section 7 (lines 590–736): `isOrtholatticeQuantifier_iff_isMonadicQuantifier`,
  `exists_cylindricBooleanAlgebra_iff_ortholatticeQuantifiers`, `\label{functor from ba to uv}`,
  `\label{cylindric uv lemma}`, `\label{representation of ba}`, `\label{completion of ba}`,
  `\label{preimage of reg is reg}`, `\label{ba homo to uv map}`, `\label{duality for ba}`.
-/

@[expose] public section
namespace Papers.arxiv_2507_17715
open CategoryTheory Opposite TopologicalSpace MonadicOrtholattice
open scoped SetRel
universe u v

/-! ### Equivalence of ortholattice and Halmos monadic quantifiers on Boolean algebras -/

/-- On any Boolean algebra `B`, `IsOrtholatticeQuantifier c` is equivalent to Halmos's
`IsMonadicQuantifier c`. -/
theorem isOrtholatticeQuantifier_iff_isMonadicQuantifier {B : Type*} [BooleanAlgebra B]
    {c : B → B} : @IsOrtholatticeQuantifier B BooleanAlgebra.toOrtholattice c ↔
      IsMonadicQuantifier c := by
  refine ⟨fun hc ↦ ?_, fun hm ↦ ?_⟩
  · let _ : MonadicOrtholattice B := hc.monadicOrtholattice
    refine isMonadicQuantifier_iff.mpr ⟨hc.2.1, hc.2.2.2.1, fun a b ↦ le_antisymm
      (le_inf (qExists_mono (A := B) inf_le_left)
        ((qExists_mono (A := B) inf_le_right).trans (hc.2.2.1 b).le)) ?_⟩
    have ha : a = (a ⊓ c b) ⊔ (a ⊓ (c b)ᶜ) := by rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
    have hca : c a = c (a ⊓ c b) ⊔ c (a ⊓ (c b)ᶜ) := by conv_lhs => rw [ha]; exact hc.1 _ _
    have hcompl : c (a ⊓ (c b)ᶜ) ≤ (c b)ᶜ :=
      (qExists_mono (A := B) inf_le_right).trans (hc.2.2.2.2 b).le
    calc
      c a ⊓ c b = (c (a ⊓ c b) ⊓ c b) ⊔ (c (a ⊓ (c b)ᶜ) ⊓ c b) := by rw [hca, inf_sup_right]
      _ ≤ c (a ⊓ c b) ⊔ ((c b)ᶜ ⊓ c b) := sup_le_sup inf_le_left (inf_le_inf_right _ hcompl)
      _ = c (a ⊓ c b) := by rw [compl_inf_eq_bot, sup_bot_eq]
  · let _ : MonadicBooleanAlgebra B := hm.monadicBooleanAlgebra
    exact MonadicOrtholattice.isOrtholatticeQuantifier_qExists

section OfOrtholatticeQuantifiers
variable {I B : Type*} [BooleanAlgebra B] (c : I → B → B) (d : I → I → B)
  (hc : ∀ i : I, IsOrtholatticeQuantifier (c i))
  (hcomm : ∀ (i k : I) (a : B), c i (c k a) = c k (c i a))
  (hsymm : ∀ i k : I, d i k = d k i) (hself : ∀ i : I, d i i = ⊤)
  (htrans : ∀ {i k l : I}, i ≠ k → l ≠ k → c k (d i k ⊓ d k l) = d i l)
  (hdisj : ∀ {i k : I}, i ≠ k → ∀ a : B, c i (d i k ⊓ a) ⊓ c i (d i k ⊓ aᶜ) = ⊥)
/-- Construct an `I`-dimensional `CylindricBooleanAlgebra` on `B` from commuting ortholattice
quantifiers `c` and diagonal constants `d`, sharing `BooleanAlgebra B` definitionally. -/
@[instance_reducible] def ofOrtholatticeQuantifiers : CylindricBooleanAlgebra I B where
  __ := DiagFreeCylindricBooleanAlgebra.ofIsMonadicQuantifier c
    (fun i ↦ isOrtholatticeQuantifier_iff_isMonadicQuantifier.mp (hc i)) hcomm
  diag := d; diag_symm := hsymm; diag_self := hself
  cylOp_diag_inf_diag := htrans; cylOp_diag_inf_inf_cylOp_diag_inf_compl := hdisj
@[simp] lemma cylOp_ofOrtholatticeQuantifiers (i : I) (a : B) :
    @cylOp I B (ofOrtholatticeQuantifiers c d hc hcomm hsymm hself htrans
      hdisj).toDiagFreeCylindricBooleanAlgebra i a = c i a := rfl
@[simp] lemma diag_ofOrtholatticeQuantifiers (i k : I) :
    @diag I B (ofOrtholatticeQuantifiers c d hc hcomm hsymm hself htrans hdisj) i k = d i k := rfl
end OfOrtholatticeQuantifiers

/-- In any `CylindricBooleanAlgebra`, each `cylOp i` satisfies `IsOrtholatticeQuantifier`. -/
theorem isOrtholatticeQuantifier_cylOp {I B : Type*} [CylindricBooleanAlgebra I B] (i : I) :
    IsOrtholatticeQuantifier (cylOp i : B → B) :=
  isOrtholatticeQuantifier_iff_isMonadicQuantifier.mpr
    ⟨cylOp_bot i, le_cylOp i, cylOp_inf_cylOp i⟩
/-- Characterization of `CylindricBooleanAlgebra` structures extending `BooleanAlgebra B` with
`c : I → B → B` and `d : I → I → B` via commuting ortholattice quantifiers and diagonal axioms. -/
theorem exists_cylindricBooleanAlgebra_iff_ortholatticeQuantifiers {I B : Type*}
    [BooleanAlgebra B] (c : I → B → B) (d : I → I → B) :
    (∃ inst : CylindricBooleanAlgebra I B,
      inst.toDiagFreeCylindricBooleanAlgebra.toBooleanAlgebra =
        (inferInstance : BooleanAlgebra B) ∧
        @cylOp I B inst.toDiagFreeCylindricBooleanAlgebra = c ∧ @diag I B inst = d) ↔
      (∀ i : I, IsOrtholatticeQuantifier (c i)) ∧
        (∀ (i k : I) (a : B), c i (c k a) = c k (c i a)) ∧
        (∀ i k : I, d i k = d k i) ∧ (∀ i : I, d i i = ⊤) ∧
        (∀ ⦃i k l : I⦄, i ≠ k → l ≠ k → c k (d i k ⊓ d k l) = d i l) ∧
        (∀ ⦃i k : I⦄, i ≠ k → ∀ a : B, c i (d i k ⊓ a) ⊓ c i (d i k ⊓ aᶜ) = ⊥) := by
  refine ⟨?_, fun ⟨hc, hcomm, hsymm, hself, htrans, hdisj⟩ ↦ ⟨ofOrtholatticeQuantifiers c d hc
    hcomm hsymm hself (fun hik hlk ↦ htrans hik hlk) (fun hik a ↦ hdisj hik a), rfl, rfl, rfl⟩⟩
  rintro ⟨inst, hBA, hcyl, hdiag⟩; cases inst with
  | mk dg hsymm hself htrans hdisj =>
    rename_i toDF; cases toDF with
    | mk cyl hbot hle hinf hcomm =>
      cases hBA; subst hcyl; subst hdiag
      exact ⟨fun i ↦ isOrtholatticeQuantifier_iff_isMonadicQuantifier.mpr ⟨hbot i, hle i, hinf i⟩,
        hcomm, hsymm, hself, @htrans, @hdisj⟩

section MixedSubscriptCounterexample
attribute [local instance] setCylindricBooleanAlgebra
/-- On `X := BoolProperFilter (Set (Fin 2 → Bool))`, `CoReg X` ($\mathcal{G}_0(X)$) admits `U`
with `(0 : Fin 2) ≠ 1` and `cylOp 0 (diag 0 1 ⊓ U) ⊓ cylOp 1 (diag 0 1 ⊓ Uᶜ) ≠ ⊥`. -/
theorem coReg_boolProperFilter_fin2_mixed_cylOp_ne_bot :
    (0 : Fin 2) ≠ 1 ∧ ∃ U : CoReg (BoolProperFilter (Set (Fin 2 → Bool))),
      cylOp (I := Fin 2) 0 (diag (I := Fin 2) 0 1 ⊓ U) ⊓
        cylOp (I := Fin 2) 1 (diag (I := Fin 2) 0 1 ⊓ Uᶜ) ≠ ⊥ := by
  let e := BoolProperFilter.basicOpenCylindricEquiv (I := Fin 2) (B := Set (Fin 2 → Bool))
  let S : Set (Fin 2 → Bool) := setCoordTrue (Fin 2) 0
  refine ⟨by decide, e S, fun hbot ↦ ?_⟩
  have heq : e (cylOp (I := Fin 2) 0 (diag (I := Fin 2) 0 1 ⊓ S) ⊓
      cylOp (I := Fin 2) 1 (diag (I := Fin 2) 0 1 ⊓ Sᶜ)) = e ⊥ := by
    rw [map_inf, e.map_cylOp, e.map_cylOp, map_inf, map_inf, e.map_diag, map_compl', map_bot]
    exact hbot
  have hS : setCylOp (0 : Fin 2) (setDiag 0 1 ∩ S) ∩ setCylOp 1 (setDiag 0 1 ∩ Sᶜ) = ∅ :=
    e.injective heq
  let f : Fin 2 → Bool := fun j ↦ j == 1
  have hf0 : f ∈ setCylOp (0 : Fin 2) (setDiag 0 1 ∩ S) :=
    mem_setCylOp.mpr ⟨fun _ ↦ true, ⟨mem_setDiag.mpr rfl, mem_setCoordTrue.mpr rfl⟩,
      fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; rfl]⟩
  have hf1 : f ∈ setCylOp (1 : Fin 2) (setDiag 0 1 ∩ Sᶜ) :=
    mem_setCylOp.mpr ⟨fun _ ↦ false, ⟨mem_setDiag.mpr rfl, by rw [compl_setCoordTrue]; rfl⟩,
      fun j hj ↦ by fin_cases j <;> [rfl; exact absurd rfl hj]⟩
  exact Set.notMem_empty f (hS ▸ ⟨hf0, hf1⟩)
end MixedSubscriptCounterexample

/-! ### Dual spectrum and $\mathcal{COREG}$ constructions, separation, and representation -/

/-- `BoolProperFilter A` ($\mathcal{F}_0(A)$) is an `I`-dimensional cylindric UV-space with
`rel i = cylFilterRel i`, `diag i k = cylDiag i k`, and specialization `G ⤳ F ↔ F ≤ G`. -/
theorem cylindricUVSpace_boolProperFilter_specializes (I A : Type*)
    [CylindricBooleanAlgebra I A] :
    (∃ inst : CylindricUVSpace I (BoolProperFilter A),
      (∀ i : I, @DiagFreeCylindricUVSpace.rel I (BoolProperFilter A) _
        inst.toDiagFreeCylindricUVSpace i = BoolProperFilter.cylFilterRel i) ∧
      (∀ i k : I, @CylindricUVSpace.diag I (BoolProperFilter A) _ inst i k =
        BoolProperFilter.cylDiag i k)) ∧
    ∀ F G : BoolProperFilter A, G ⤳ F ↔ F ≤ G :=
  ⟨⟨BoolProperFilter.instCylindricUVSpace, BoolProperFilter.diagFreeCylindricUVSpace_rel_eq,
      BoolProperFilter.cylindricUVSpace_diag_eq⟩, fun _ _ ↦ BoolProperFilter.specializes_iff_ge⟩
/-- Dual `I`-dimensional cylindric Boolean algebra $\mathcal{G}_0(X) = \mathcal{COREG}(X)$. -/
@[instance_reducible] def coRegCylindricBooleanAlgebra (I X : Type*) [TopologicalSpace X]
    [CylindricUVSpace I X] : CylindricBooleanAlgebra I (CoReg X) :=
  CoReg.instCylindricBooleanAlgebra
lemma coRegCylindricBooleanAlgebra_def (I X : Type*) [TopologicalSpace X]
    [CylindricUVSpace I X] :
    coRegCylindricBooleanAlgebra I X = CoReg.instCylindricBooleanAlgebra := rfl
/-- In any upper Vietoris space `X`, specialization `⤳` is antisymmetric (a partial order). -/
theorem specializes_antisymm_of_uvSpace {X : Type*} [TopologicalSpace X] [UVSpace X] {x y : X}
    (h₁ : x ⤳ y) (h₂ : y ⤳ x) : x = y := (h₁.antisymm h₂).eq
/-- In any upper Vietoris space `X`, `¬ y ⤳ x` implies `∃ U : CoReg X, x ∈ U ∧ y ∉ U`. -/
theorem exists_coReg_mem_notMem_of_not_specializes {X : Type*} [TopologicalSpace X] [UVSpace X]
    {x y : X} (h : ¬ y ⤳ x) : ∃ U : CoReg X, x ∈ U ∧ y ∉ U := by
  by_contra! hall
  exact h (specializes_iff_coRegFilterAt_le.mpr fun U hxU ↦
    mem_coRegFilterAt_iff.mpr (hall U (mem_coRegFilterAt_iff.mp hxU)))

section CylindricUVAndRepresentation
variable {I X A : Type*} [TopologicalSpace X] [CylindricUVSpace I X] [CylindricBooleanAlgebra I A]
/-- In an `I`-dimensional cylindric UV-space `X`, `x` and `y` are `i`-related if and only if
their relational image $\mathcal{COREG}$ neighborhood filters coincide. -/
theorem rel_iff_relImageCoRegFilter_eq {i : I} {x y : X} :
    x ~[DiagFreeCylindricUVSpace.rel (I := I) i] y ↔
      relImageCoRegFilter (DiagFreeCylindricUVSpace.rel (I := I) i) x =
        relImageCoRegFilter (DiagFreeCylindricUVSpace.rel (I := I) i) y :=
  (DiagFreeCylindricUVSpace.isMonadicUVRel (I := I) (X := X) i).rel_iff_relImageCoRegFilter_eq
/-- In an `I`-dimensional cylindric UV-space `X`, `i`-related points have equal relational image
$\mathcal{COREG}$ neighborhood filters. -/
theorem relImageCoRegFilter_eq_of_rel {i : I} {x y : X}
    (h : x ~[DiagFreeCylindricUVSpace.rel (I := I) i] y) :
    relImageCoRegFilter (DiagFreeCylindricUVSpace.rel (I := I) i) x =
      relImageCoRegFilter (DiagFreeCylindricUVSpace.rel (I := I) i) y :=
  rel_iff_relImageCoRegFilter_eq.mp h
variable (I A) in
/-- Topological representation $\phi : A \xrightarrow{\sim} \mathcal{G}_0(\mathcal{F}_0(A))$. -/
noncomputable def cylindricBooleanRepresentationEquiv :
    CylindricBooleanEquiv I A (CoReg (BoolProperFilter A)) :=
  BoolProperFilter.basicOpenCylindricEquiv
lemma cylindricBooleanRepresentationEquiv_def :
    cylindricBooleanRepresentationEquiv I A = BoolProperFilter.basicOpenCylindricEquiv := rfl
@[simp, grind =] lemma cylindricBooleanRepresentationEquiv_apply (a : A) :
    cylindricBooleanRepresentationEquiv I A a = BoolProperFilter.basicOpenOrderIso a := rfl
variable (I X) in
/-- Algebraic realization $\psi : X \xrightarrow{\sim} \mathcal{F}_0(\mathcal{G}_0(X))$. -/
noncomputable def cylindricUVRealizationHomeomorph :
    CylindricRelHomeomorph I X (BoolProperFilter (CoReg X)) :=
  pointSpectrumCylindricRelHomeomorph I X
lemma cylindricUVRealizationHomeomorph_def :
    cylindricUVRealizationHomeomorph I X = pointSpectrumCylindricRelHomeomorph I X := rfl
@[simp, grind =] lemma cylindricUVRealizationHomeomorph_apply (x : X) :
    cylindricUVRealizationHomeomorph I X x = pointSpectrumMap X x := rfl
end CylindricUVAndRepresentation

/-! ### Specialization-regular open subsets $\mathcal{REG}(X)$ as a complete Boolean algebra -/

section SpecRegularOpenHelpers
variable {X : Type*} [TopologicalSpace X]
/-- Specialization pseudocomplements `specCompl W` are upward closed along `y ⤳ x`. -/
theorem mem_specCompl_of_specializes {W : Set X} {x y : X} (hyx : y ⤳ x)
    (hx : x ∈ specCompl W) : y ∈ specCompl W := fun z hzy ↦ hx z (hzy.trans hyx)
lemma subset_specCompl_specCompl_of_specializes {W : Set X}
    (hW : ∀ ⦃x y : X⦄, y ⤳ x → x ∈ W → y ∈ W) : W ⊆ specCompl (specCompl W) :=
  fun _ hx y hyx hy ↦ hy y specializes_rfl (hW hyx hx)
/-- The double specialization pseudocomplement `specCompl (specCompl W)` of any subset `W ⊆ X` is
specialization-regular open. -/
theorem isSpecRegularOpen_specCompl_specCompl (W : Set X) :
    IsSpecRegularOpen (specCompl (specCompl W)) :=
  isSpecRegularOpen_iff.mpr <| Set.Subset.antisymm
    (specCompl_anti (subset_specCompl_specCompl_of_specializes fun _ _ ↦
      mem_specCompl_of_specializes))
    (subset_specCompl_specCompl_of_specializes fun _ _ ↦ mem_specCompl_of_specializes)
lemma isSpecRegularOpen_specInt_specCl (W : Set X) : IsSpecRegularOpen (specInt (specCl W)) :=
  specCompl_specCompl_eq_specInt_specCl W ▸ isSpecRegularOpen_specCompl_specCompl W
/-- If `U ⊆ X` is specialization-regular open, then `specCompl U` is specialization-regular open.
-/
theorem isSpecRegularOpen_specCompl {U : Set X} (hU : IsSpecRegularOpen U) :
    IsSpecRegularOpen (specCompl U) :=
  (isSpecRegularOpen_iff.mp hU) ▸ isSpecRegularOpen_specCompl_specCompl (specCompl U)
private lemma isSpecRegularOpen_empty : IsSpecRegularOpen (∅ : Set X) := by
  rw [isSpecRegularOpen_iff, specCompl_empty, specCompl_univ]
private lemma isSpecRegularOpen_univ : IsSpecRegularOpen (Set.univ : Set X) := by
  rw [isSpecRegularOpen_iff, specCompl_univ, specCompl_empty]
lemma isSpecRegularOpen_biInter {ι : Type*} {s : Set ι} {f : ι → Set X}
    (hf : ∀ i ∈ s, IsSpecRegularOpen (f i)) : IsSpecRegularOpen (⋂ i ∈ s, f i) :=
  isSpecRegularOpen_iff.mpr <| Set.Subset.antisymm
    (Set.subset_iInter₂ fun i hi ↦ (isSpecRegularOpen_iff.mp (hf i hi)) ▸
      specCompl_anti (specCompl_anti (Set.biInter_subset_of_mem hi)))
    (subset_specCompl_specCompl_of_specializes fun _ _ hyx hx ↦ Set.mem_iInter₂.mpr fun i hi ↦
      (hf i hi).mem_of_specializes hyx (Set.mem_iInter₂.mp hx i hi))
end SpecRegularOpenHelpers

/-- Bundled type $\mathcal{REG}(X) = \{U \subseteq X \mid U^{**} = U\}$ of specialization-regular
open subsets of `X`. -/
def SpecRegOpen (X : Type*) [TopologicalSpace X] : Type _ := {U : Set X // IsSpecRegularOpen U}

namespace SpecRegOpen
variable {X : Type*} [TopologicalSpace X]
/-- `SetLike` instance viewing an element of `SpecRegOpen X` as a subset of `X`. -/
instance instSetLike : SetLike (SpecRegOpen X) X where
  coe U := U.1; coe_injective _ _ h := Subtype.ext h
/-- Construct an element of `SpecRegOpen X` from `U : Set X` and `IsSpecRegularOpen U`. -/
def mk (U : Set X) (hU : IsSpecRegularOpen U) : SpecRegOpen X := ⟨U, hU⟩
lemma mk_def (U : Set X) (hU : IsSpecRegularOpen U) : mk U hU = ⟨U, hU⟩ := rfl
/-- Pointwise extensionality for `SpecRegOpen X`. -/
@[ext] theorem ext {U V : SpecRegOpen X} (h : ∀ x : X, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h
@[simp, grind =] lemma coe_mk (U : Set X) (hU : IsSpecRegularOpen U) :
    (mk U hU : Set X) = U := rfl
@[simp, grind =] lemma mem_mk (U : Set X) (hU : IsSpecRegularOpen U) (x : X) :
    x ∈ mk U hU ↔ x ∈ U := Iff.rfl
/-- Every element of `SpecRegOpen X` satisfies `IsSpecRegularOpen`. -/
theorem isSpecRegularOpen (U : SpecRegOpen X) : IsSpecRegularOpen (U : Set X) := U.2
/-- Inclusion partial order on `SpecRegOpen X`. -/
instance instPartialOrder : PartialOrder (SpecRegOpen X) := PartialOrder.ofSetLike (SpecRegOpen X)
private lemma subset_specCompl_inter_specCompl_iff {U V W : Set X}
    (hU : IsSpecRegularOpen U) (hV : IsSpecRegularOpen V) (hW : IsSpecRegularOpen W) :
    U ∩ V ⊆ W ↔ U ⊆ specCompl (V ∩ specCompl W) := by
  refine ⟨fun h x hx y hyx hyVW ↦
      hyVW.2 y specializes_rfl (h ⟨hU.mem_of_specializes hyx hx, hyVW.1⟩), fun h x hxUV ↦ ?_⟩
  rw [← isSpecRegularOpen_iff.mp hW]
  exact fun y hyx hyW ↦ h hxUV.1 y hyx ⟨hV.mem_of_specializes hyx hxUV.2, hyW⟩
lemma subset_specInt_specCl_union (U V : SpecRegOpen X) :
    (U : Set X) ∪ (V : Set X) ⊆ specInt (specCl ((U : Set X) ∪ (V : Set X))) :=
  specCompl_specCompl_eq_specInt_specCl ((U : Set X) ∪ (V : Set X)) ▸
    subset_specCompl_specCompl_of_specializes fun _ _ hyx h ↦
      h.elim (fun hU ↦ Or.inl (U.isSpecRegularOpen.mem_of_specializes hyx hU))
        (fun hV ↦ Or.inr (V.isSpecRegularOpen.mem_of_specializes hyx hV))
lemma specInt_specCl_union_subset {U V W : Set X} (hW : IsSpecRegularOpen W)
    (hUW : U ⊆ W) (hVW : V ⊆ W) : specInt (specCl (U ∪ V)) ⊆ W := by
  rw [← specCompl_specCompl_eq_specInt_specCl, ← isSpecRegularOpen_iff.mp hW]
  exact specCompl_anti (specCompl_anti (Set.union_subset hUW hVW))
/-- Complete Boolean algebra structure on `SpecRegOpen X` ($\mathcal{REG}(X)$) under inclusion. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (SpecRegOpen X) where
  __ := instPartialOrder
  bot := mk ∅ (by rw [isSpecRegularOpen_iff, specCompl_empty, specCompl_univ])
  bot_le _ := Set.empty_subset _
  top := mk Set.univ (by rw [isSpecRegularOpen_iff, specCompl_univ, specCompl_empty])
  le_top _ _ _ := trivial
  inf U V := mk ((U : Set X) ∩ (V : Set X)) (U.isSpecRegularOpen.inter V.isSpecRegularOpen)
  inf_le_left _ _ _ hx := hx.1; inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup U V := mk (specInt (specCl ((U : Set X) ∪ (V : Set X))))
    (isSpecRegularOpen_specInt_specCl ((U : Set X) ∪ (V : Set X)))
  le_sup_left U V := Set.subset_union_left.trans (subset_specInt_specCl_union U V)
  le_sup_right U V := Set.subset_union_right.trans (subset_specInt_specCl_union U V)
  sup_le _ _ W := specInt_specCl_union_subset W.isSpecRegularOpen
  sInf S := mk (⋂ U ∈ S, (U : Set X)) (isSpecRegularOpen_biInter fun U _ ↦ U.isSpecRegularOpen)
  isGLB_sInf S := ⟨fun _ hU ↦ Set.biInter_subset_of_mem hU, fun _ hW ↦ Set.subset_iInter₂ hW⟩
  sSup S := mk (specCompl (specCompl (⋃ U ∈ S, (U : Set X))))
    (isSpecRegularOpen_specCompl_specCompl _)
  isLUB_sSup S := ⟨fun _ hUS ↦
      (Set.subset_biUnion_of_mem (u := fun V : SpecRegOpen X ↦ (V : Set X)) hUS).trans
        (subset_specCompl_specCompl_of_specializes fun _ _ hyx hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨V, hVS, hxV⟩
          exact Set.mem_iUnion₂.mpr ⟨V, hVS, V.isSpecRegularOpen.mem_of_specializes hyx hxV⟩),
    fun W hW ↦ (specCompl_anti (specCompl_anti (Set.iUnion₂_subset hW))).trans
      (isSpecRegularOpen_iff.mp W.isSpecRegularOpen).subset⟩
  compl U := mk (specCompl (U : Set X)) (isSpecRegularOpen_specCompl U.isSpecRegularOpen)
  sdiff U V := mk ((U : Set X) ∩ specCompl (V : Set X))
    (U.isSpecRegularOpen.inter (isSpecRegularOpen_specCompl V.isSpecRegularOpen))
  sdiff_eq _ _ := rfl
  himp U V := mk (specCompl ((U : Set X) ∩ specCompl (V : Set X))) (isSpecRegularOpen_specCompl
    (U.isSpecRegularOpen.inter (isSpecRegularOpen_specCompl V.isSpecRegularOpen)))
  himp_eq U V := SetLike.ext' <| by
    change specCompl ((U : Set X) ∩ specCompl (V : Set X)) =
      specInt (specCl ((V : Set X) ∪ specCompl (U : Set X)))
    rw [← specCompl_specCompl_eq_specInt_specCl, specCompl_union,
      isSpecRegularOpen_iff.mp U.isSpecRegularOpen, Set.inter_comm]
  inf_compl_le_bot _ x hx := hx.2 x specializes_rfl hx.1
  top_le_sup_compl U _ _ := by
    change _ ∈ specInt (specCl ((U : Set X) ∪ specCompl (U : Set X)))
    rw [← specCompl_specCompl_eq_specInt_specCl, specCompl_union]
    exact fun y _ hy ↦ hy.2 y specializes_rfl hy.1
  le_sup_inf U V W := by
    let VW : SpecRegOpen X := mk ((V : Set X) ∩ (W : Set X))
      (V.isSpecRegularOpen.inter W.isSpecRegularOpen)
    have hZ := isSpecRegularOpen_specInt_specCl ((U : Set X) ∪ (VW : Set X))
    have hUV := isSpecRegularOpen_specInt_specCl ((U : Set X) ∪ (V : Set X))
    have hUW := isSpecRegularOpen_specInt_specCl ((U : Set X) ∪ (W : Set X))
    have hL := Set.subset_union_left.trans (subset_specInt_specCl_union U VW)
    have hR := Set.subset_union_right.trans (subset_specInt_specCl_union U VW)
    let sub := @subset_specCompl_inter_specCompl_iff X _
    refine (sub hUV hUW hZ).mpr (specInt_specCl_union_subset
      (isSpecRegularOpen_specCompl (hUW.inter (isSpecRegularOpen_specCompl hZ)))
      ((sub U.isSpecRegularOpen hUW hZ).mp (Set.inter_subset_left.trans hL)) ?_)
    rw [← sub V.isSpecRegularOpen hUW hZ, Set.inter_comm]
    exact (sub hUW V.isSpecRegularOpen hZ).mpr (specInt_specCl_union_subset
      (isSpecRegularOpen_specCompl (V.isSpecRegularOpen.inter (isSpecRegularOpen_specCompl hZ)))
      ((sub U.isSpecRegularOpen V.isSpecRegularOpen hZ).mp (Set.inter_subset_left.trans hL))
      ((sub W.isSpecRegularOpen V.isSpecRegularOpen hZ).mp
        ((Set.inter_comm (W : Set X) (V : Set X)).subset.trans hR)))
variable (U V : SpecRegOpen X) (S : Set (SpecRegOpen X))
@[simp] lemma coe_bot : ((⊥ : SpecRegOpen X) : Set X) = ∅ := rfl
@[simp] lemma coe_top : ((⊤ : SpecRegOpen X) : Set X) = Set.univ := rfl
@[simp] lemma coe_inf : ((U ⊓ V : SpecRegOpen X) : Set X) = (U : Set X) ∩ (V : Set X) := rfl
@[simp] lemma coe_sup :
    ((U ⊔ V : SpecRegOpen X) : Set X) = specInt (specCl ((U : Set X) ∪ (V : Set X))) := rfl
@[simp] lemma coe_compl : ((Uᶜ : SpecRegOpen X) : Set X) = specCompl (U : Set X) := rfl
@[simp] lemma coe_sdiff :
    ((U \ V : SpecRegOpen X) : Set X) = (U : Set X) ∩ specCompl (V : Set X) := rfl
@[simp] lemma coe_himp :
    ((U ⇨ V : SpecRegOpen X) : Set X) = specCompl ((U : Set X) ∩ specCompl (V : Set X)) := rfl
@[simp] lemma coe_sInf : ((sInf S : SpecRegOpen X) : Set X) = ⋂ W ∈ S, (W : Set X) := rfl
@[simp] lemma coe_sSup :
    ((sSup S : SpecRegOpen X) : Set X) = specCompl (specCompl (⋃ W ∈ S, (W : Set X))) := rfl
@[simp] lemma coe_iInf {ι : Type*} (f : ι → SpecRegOpen X) :
    ((⨅ i, f i : SpecRegOpen X) : Set X) = ⋂ i, (f i : Set X) := Set.biInter_range
@[simp] lemma coe_iSup {ι : Type*} (f : ι → SpecRegOpen X) :
    ((⨆ i, f i : SpecRegOpen X) : Set X) = specCompl (specCompl (⋃ i, (f i : Set X))) :=
  congrArg (fun W ↦ specCompl (specCompl W)) Set.biUnion_range
end SpecRegOpen

section CoRegBridge
variable {X : Type*} [TopologicalSpace X] (U V : CoReg X)
/-- Canonical inclusion $\mathcal{COREG}(X) \hookrightarrow \mathcal{REG}(X)$. -/
def coRegToSpecRegOpen : SpecRegOpen X := SpecRegOpen.mk (U : Set X) U.isSpecRegularOpen
lemma coRegToSpecRegOpen_def :
    coRegToSpecRegOpen U = SpecRegOpen.mk (U : Set X) U.isSpecRegularOpen := rfl
@[simp, grind =] lemma coe_coRegToSpecRegOpen :
    (coRegToSpecRegOpen U : Set X) = (U : Set X) := rfl
@[simp, grind =] lemma mem_coRegToSpecRegOpen {U : CoReg X} {x : X} :
    x ∈ coRegToSpecRegOpen U ↔ x ∈ U := Iff.rfl
/-- The canonical inclusion `coRegToSpecRegOpen : CoReg X → SpecRegOpen X` is injective. -/
theorem coRegToSpecRegOpen_injective : Function.Injective (coRegToSpecRegOpen (X := X)) :=
  fun _ _ h ↦ SetLike.ext' (congrArg (fun W : SpecRegOpen X ↦ (W : Set X)) h)
@[simp] lemma coRegToSpecRegOpen_bot : coRegToSpecRegOpen (⊥ : CoReg X) = ⊥ := rfl
@[simp] lemma coRegToSpecRegOpen_top [UVSpace X] : coRegToSpecRegOpen (⊤ : CoReg X) = ⊤ := rfl
@[simp] lemma coRegToSpecRegOpen_inf [UVSpace X] :
    coRegToSpecRegOpen (U ⊓ V) = coRegToSpecRegOpen U ⊓ coRegToSpecRegOpen V := rfl
@[simp] lemma coRegToSpecRegOpen_sup [UVSpace X] :
    coRegToSpecRegOpen (U ⊔ V) = coRegToSpecRegOpen U ⊔ coRegToSpecRegOpen V := rfl
@[simp] lemma coRegToSpecRegOpen_compl [UVSpace X] :
    coRegToSpecRegOpen (Uᶜ) = (coRegToSpecRegOpen U)ᶜ := rfl
end CoRegBridge

/-! ### Boolean ultrafilters, $\mathcal{REG}(\mathcal{F}_0(A)) \simeq_o \wp(X_A)$ & completion -/

section UltrafilterPredicate
variable {A : Type*} [BooleanAlgebra A]
/-- Ultrafilter predicate on `BoolProperFilter A`: `∀ a : A, a ∈ M ∨ aᶜ ∈ M`. -/
def IsBoolUltrafilter (M : BoolProperFilter A) : Prop := ∀ a : A, a ∈ M ∨ aᶜ ∈ M
lemma isBoolUltrafilter_def (M : BoolProperFilter A) :
    IsBoolUltrafilter M = ∀ a : A, a ∈ M ∨ aᶜ ∈ M := rfl
@[grind =] lemma isBoolUltrafilter_iff {M : BoolProperFilter A} :
    IsBoolUltrafilter M ↔ ∀ a : A, a ∈ M ∨ aᶜ ∈ M := Iff.rfl
/-- For a Boolean ultrafilter `M`, `aᶜ ∈ M` holds if and only if `a ∉ M`. -/
theorem IsBoolUltrafilter.compl_mem_iff_notMem {M : BoolProperFilter A} (hM : IsBoolUltrafilter M)
    {a : A} : aᶜ ∈ M ↔ a ∉ M :=
  ⟨fun hac ha ↦ M.bot_notMem (inf_compl_eq_bot (a := a) ▸ M.inf_mem ha hac), (hM a).resolve_left⟩
/-- Every Boolean ultrafilter `M` is prime: `a ⊔ b ∈ M ↔ a ∈ M ∨ b ∈ M`. -/
theorem IsBoolUltrafilter.sup_mem_iff {M : BoolProperFilter A} (hM : IsBoolUltrafilter M)
    {a b : A} : a ⊔ b ∈ M ↔ a ∈ M ∨ b ∈ M := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (M.mem_of_le le_sup_left) (M.mem_of_le le_sup_right)⟩
  by_contra! hnot
  have hc : (a ⊔ b)ᶜ ∈ M := (compl_sup (a := a) (b := b)) ▸
    M.inf_mem (hM.compl_mem_iff_notMem.mpr hnot.1) (hM.compl_mem_iff_notMem.mpr hnot.2)
  exact M.bot_notMem (inf_compl_eq_bot (a := a ⊔ b) ▸ M.inf_mem hab hc)
/-- Every Boolean ultrafilter is maximal among proper filters on `A`. -/
theorem IsBoolUltrafilter.eq_of_le {M G : BoolProperFilter A} (hM : IsBoolUltrafilter M)
    (hMG : M ≤ G) : M = G :=
  BoolProperFilter.ext fun a ↦ ⟨fun ha ↦ hMG ha, fun haG ↦ by
    by_contra haM; exact G.bot_notMem (inf_compl_eq_bot (a := a) ▸
      G.inf_mem haG (hMG (hM.compl_mem_iff_notMem.mpr haM)))⟩
/-- Every proper filter on a Boolean algebra `A` extends to a Boolean ultrafilter. -/
theorem exists_isBoolUltrafilter_ge (F : BoolProperFilter A) :
    ∃ M : BoolProperFilter A, IsBoolUltrafilter M ∧ F ≤ M := by
  let I : Order.Ideal A := (Order.IsIdeal.mk (I := {a : A | aᶜ ∈ F})
    (fun _ _ hxy hy ↦ F.mem_of_le (compl_le_compl hxy) hy) ⟨⊥, by simp⟩
    (fun a ha b hb ↦ ⟨a ⊔ b, by change (a ⊔ b)ᶜ ∈ F; rw [compl_sup]; exact F.inf_mem ha hb,
      le_sup_left, le_sup_right⟩)).toIdeal
  have hI : I.IsProper := by
    rw [Order.Ideal.isProper_iff]; intro huniv
    have htop : (⊤ : A) ∈ (I : Set A) := huniv ▸ trivial
    change (⊤ : A)ᶜ ∈ F at htop; rw [compl_top] at htop; exact F.bot_notMem htop
  obtain ⟨P, hP, hIP⟩ := exists_isPrime_ideal_ge hI
  let M : BoolProperFilter A := BoolProperFilter.mk hP.compl_filter.toPFilter
    (Order.PFilter.isProper_of_notMem (x := ⊥) fun hb ↦ hb P.bot_mem)
  have hMmem : ∀ a : A, a ∈ M ↔ a ∉ P := fun _ ↦ Iff.rfl
  refine ⟨M, fun a ↦ ?_, fun a haF ↦ (hMmem a).mpr fun haP ↦ ?_⟩
  · rw [hMmem, hMmem]; by_contra! hboth
    exact hP.toIsProper.top_notMem (sup_compl_eq_top (x := a) ▸ P.sup_mem hboth.1 hboth.2)
  · have hacI : aᶜ ∈ I := by change aᶜᶜ ∈ F; simpa only [compl_compl] using haF
    exact hP.toIsProper.top_notMem (sup_compl_eq_top (x := a) ▸ P.sup_mem haP (hIP hacI))
end UltrafilterPredicate

/-- Bundled type of Boolean ultrafilters on a Boolean algebra `A`. -/
def BoolUltrafilter (A : Type*) [BooleanAlgebra A] : Type _ :=
  {M : BoolProperFilter A // IsBoolUltrafilter M}

namespace BoolUltrafilter
variable {A : Type*} [BooleanAlgebra A]
/-- `SetLike` instance viewing a `BoolUltrafilter A` as a subset of `A`. -/
instance instSetLike : SetLike (BoolUltrafilter A) A where
  coe M := (M.1 : Set A); coe_injective _ _ h := Subtype.ext (SetLike.ext' h)
/-- Coercion from `BoolUltrafilter A` to `BoolProperFilter A`. -/
instance instCoeOut : CoeOut (BoolUltrafilter A) (BoolProperFilter A) := ⟨Subtype.val⟩
/-- Construct a `BoolUltrafilter A` from `M : BoolProperFilter A` and `IsBoolUltrafilter M`. -/
def mk (M : BoolProperFilter A) (hM : IsBoolUltrafilter M) : BoolUltrafilter A := ⟨M, hM⟩
lemma mk_def (M : BoolProperFilter A) (hM : IsBoolUltrafilter M) : mk M hM = ⟨M, hM⟩ := rfl
/-- Pointwise extensionality for `BoolUltrafilter A`. -/
@[ext] theorem ext {M N : BoolUltrafilter A} (h : ∀ a : A, a ∈ M ↔ a ∈ N) : M = N := SetLike.ext h
@[simp, grind =] lemma mem_coe_properFilter {M : BoolUltrafilter A} {a : A} :
    a ∈ (M : BoolProperFilter A) ↔ a ∈ M := Iff.rfl
@[simp, grind =] lemma mem_mk (M : BoolProperFilter A) (hM : IsBoolUltrafilter M) (a : A) :
    a ∈ mk M hM ↔ a ∈ M := Iff.rfl
/-- Every `BoolUltrafilter A` satisfies `IsBoolUltrafilter`. -/
theorem isBoolUltrafilter (M : BoolUltrafilter A) : IsBoolUltrafilter (M : BoolProperFilter A) :=
  M.2
/-- Maximality of `BoolUltrafilter A` with respect to proper-filter inclusion. -/
theorem eq_of_properFilter_le {M N : BoolUltrafilter A}
    (h : (M : BoolProperFilter A) ≤ (N : BoolProperFilter A)) : M = N :=
  Subtype.ext (M.isBoolUltrafilter.eq_of_le h)
/-- A Boolean ultrafilter belongs to `specCompl V` if and only if it does not belong to `V`. -/
theorem mem_specCompl_iff {V : Set (BoolProperFilter A)} (M : BoolUltrafilter A) :
    (M : BoolProperFilter A) ∈ specCompl V ↔ (M : BoolProperFilter A) ∉ V :=
  TopologicalSpace.mem_specCompl_iff.trans ⟨fun h ↦ h _ specializes_rfl, fun h _ hGM ↦ by
    rwa [← M.isBoolUltrafilter.eq_of_le (BoolProperFilter.specializes_iff_ge.mp hGM)]⟩
/-- Double specialization pseudocomplementation leaves ultrafilter membership invariant. -/
theorem mem_specCompl_specCompl_iff {V : Set (BoolProperFilter A)} (M : BoolUltrafilter A) :
    (M : BoolProperFilter A) ∈ specCompl (specCompl V) ↔ (M : BoolProperFilter A) ∈ V := by
  rw [M.mem_specCompl_iff, M.mem_specCompl_iff, Classical.not_not]
end BoolUltrafilter

/-- Every proper filter on a Boolean algebra `A` is contained in a bundled `BoolUltrafilter A`. -/
theorem exists_boolUltrafilter_ge {A : Type*} [BooleanAlgebra A] (F : BoolProperFilter A) :
    ∃ M : BoolUltrafilter A, F ≤ (M : BoolProperFilter A) :=
  let ⟨M, hM, hFM⟩ := exists_isBoolUltrafilter_ge F; ⟨BoolUltrafilter.mk M hM, hFM⟩

section SpecRegOpenOrderIso
variable {B : Type*} [BooleanAlgebra B]
/-- Reconstruct `{F : BoolProperFilter B | ∀ M : BoolUltrafilter B, F ≤ ↑M → M ∈ Y}` from `Y`. -/
def setOfUltrafilterMem (Y : Set (BoolUltrafilter B)) : Set (BoolProperFilter B) :=
  {F : BoolProperFilter B | ∀ M : BoolUltrafilter B, F ≤ (M : BoolProperFilter B) → M ∈ Y}
@[simp, grind =] lemma mem_setOfUltrafilterMem_iff {Y : Set (BoolUltrafilter B)}
    {F : BoolProperFilter B} : F ∈ setOfUltrafilterMem Y ↔
      ∀ M : BoolUltrafilter B, F ≤ (M : BoolProperFilter B) → M ∈ Y := Iff.rfl
/-- `specCompl` intertwines `setOfUltrafilterMem` with set complementation on ultrafilters. -/
theorem specCompl_setOfUltrafilterMem (Y : Set (BoolUltrafilter B)) :
    specCompl (setOfUltrafilterMem Y) = setOfUltrafilterMem Yᶜ := by
  ext F; simp only [TopologicalSpace.mem_specCompl_iff, BoolProperFilter.specializes_iff_ge,
    mem_setOfUltrafilterMem_iff, Set.mem_compl_iff]
  refine ⟨fun h M hFM hMY ↦ h (M : BoolProperFilter B) hFM fun N hMN ↦
      BoolUltrafilter.eq_of_properFilter_le hMN ▸ hMY, fun h G hFG hGY ↦ ?_⟩
  obtain ⟨M, hGM⟩ := exists_boolUltrafilter_ge G; exact h M (hFG.trans hGM) (hGY M hGM)
/-- Every subset reconstructed via `setOfUltrafilterMem` is specialization-regular open. -/
theorem isSpecRegularOpen_setOfUltrafilterMem (Y : Set (BoolUltrafilter B)) :
    IsSpecRegularOpen (setOfUltrafilterMem Y) := by
  rw [isSpecRegularOpen_iff, specCompl_setOfUltrafilterMem, specCompl_setOfUltrafilterMem,
    compl_compl]
lemma leftInv_setOfUltrafilterMem (U : SpecRegOpen (BoolProperFilter B)) :
    SpecRegOpen.mk (setOfUltrafilterMem {M : BoolUltrafilter B | (M : BoolProperFilter B) ∈ U})
      (isSpecRegularOpen_setOfUltrafilterMem _) = U :=
  SpecRegOpen.ext fun F ↦ ⟨fun h ↦ by
      rw [← SetLike.mem_coe, ← isSpecRegularOpen_iff.mp U.isSpecRegularOpen,
        TopologicalSpace.mem_specCompl_iff]
      intro G hGF hG; obtain ⟨M, hGM⟩ := exists_boolUltrafilter_ge G
      exact hG (M : BoolProperFilter B) (BoolProperFilter.specializes_iff_ge.mpr hGM)
        (h M ((BoolProperFilter.specializes_iff_ge.mp hGF).trans hGM)),
    fun hFU _ hFM ↦ U.isSpecRegularOpen.mem_of_specializes
      (BoolProperFilter.specializes_iff_ge.mpr hFM) hFU⟩
/-- Canonical order isomorphism $\mathcal{REG}(\mathcal{F}_0(B)) \simeq_o \wp(X_B)$. -/
def specRegOpenOrderIsoUltrafilterSet :
    SpecRegOpen (BoolProperFilter B) ≃o Set (BoolUltrafilter B) where
  toFun U := {M : BoolUltrafilter B | (M : BoolProperFilter B) ∈ U}
  invFun Y := SpecRegOpen.mk (setOfUltrafilterMem Y) (isSpecRegularOpen_setOfUltrafilterMem Y)
  left_inv := leftInv_setOfUltrafilterMem
  right_inv _ := Set.ext fun M ↦
    ⟨fun h ↦ h M le_rfl, fun hMY _ hMN ↦ BoolUltrafilter.eq_of_properFilter_le hMN ▸ hMY⟩
  map_rel_iff' {U V} := ⟨fun h ↦ leftInv_setOfUltrafilterMem U ▸ leftInv_setOfUltrafilterMem V ▸
      fun _ hF M hFM ↦ h (hF M hFM), fun h _ hMU ↦ h hMU⟩
@[simp, grind =] lemma mem_specRegOpenOrderIsoUltrafilterSet_iff
    {U : SpecRegOpen (BoolProperFilter B)} {M : BoolUltrafilter B} :
    M ∈ specRegOpenOrderIsoUltrafilterSet U ↔ (M : BoolProperFilter B) ∈ U := Iff.rfl
@[simp] lemma coe_specRegOpenOrderIsoUltrafilterSet_symm (Y : Set (BoolUltrafilter B)) :
    (specRegOpenOrderIsoUltrafilterSet.symm Y : Set (BoolProperFilter B)) =
      setOfUltrafilterMem Y := rfl
end SpecRegOpenOrderIso

namespace BoolUltrafilter
variable {A : Type*} [BooleanAlgebra A]
variable (A) in
/-- Stone embedding $a \mapsto \{M \in X_A \mid a \in M\}$ into `Set (BoolUltrafilter A)`. -/
def canonicalCompletionHom : BoundedLatticeHom A (Set (BoolUltrafilter A)) where
  toFun a := {M : BoolUltrafilter A | a ∈ M}
  map_sup' _ _ := Set.ext fun M ↦ M.isBoolUltrafilter.sup_mem_iff
  map_inf' _ _ := Set.ext fun M ↦ (M : BoolProperFilter A).inf_mem_iff
  map_top' := Set.eq_univ_of_forall fun M ↦ (M : BoolProperFilter A).top_mem
  map_bot' := Set.eq_empty_iff_forall_notMem.mpr fun M ↦ (M : BoolProperFilter A).bot_notMem
lemma canonicalCompletionHom_def (a : A) :
    canonicalCompletionHom A a = {M : BoolUltrafilter A | a ∈ M} := rfl
@[simp, grind =] lemma mem_canonicalCompletionHom_iff {a : A} {M : BoolUltrafilter A} :
    M ∈ canonicalCompletionHom A a ↔ a ∈ M := Iff.rfl
/-- The Stone ultrafilter powerset embedding `BoolUltrafilter.canonicalCompletionHom A` is
injective. -/
theorem canonicalCompletionHom_injective : Function.Injective (canonicalCompletionHom A) :=
  fun _ _ h ↦ BoolProperFilter.basicOpenOrderIso.injective <| coRegToSpecRegOpen_injective <|
    specRegOpenOrderIsoUltrafilterSet.injective h
/-- Stone ultrafilter powerset embedding is a canonical completion of any Boolean algebra `B`. -/
theorem isCanonicalCompletion_canonicalCompletionHom (B : Type*) [BooleanAlgebra B] :
    IsCanonicalCompletion (canonicalCompletionHom B) := by
  refine isCanonicalCompletion_iff.mpr ⟨canonicalCompletionHom_injective,
    isDenseLatticeEmbedding_iff.mpr ⟨fun Y ↦ ⟨(fun M : BoolUltrafilter B ↦ (M : Set B)) '' Y,
      Set.ext fun N ↦ ?_⟩, fun Y ↦ ⟨(fun M : BoolUltrafilter B ↦ {a : B | a ∉ M}) '' Yᶜ,
      Set.ext fun N ↦ ?_⟩⟩, isCompactLatticeEmbedding_iff.mpr fun S T hST ↦ ?_⟩
  · simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_image, mem_canonicalCompletionHom_iff]
    exact ⟨fun hNY ↦ ⟨(N : Set B), ⟨N, hNY, rfl⟩, fun _ ha ↦ ha⟩,
      fun ⟨_, ⟨M, hMY, rfl⟩, hMN⟩ ↦ eq_of_properFilter_le (fun _ ha ↦ hMN _ ha) ▸ hMY⟩
  · simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_image, mem_canonicalCompletionHom_iff]
    refine ⟨fun hNY T ⟨M, hMY, hTM⟩ ↦ ?_, fun h ↦ by
      by_contra hNY; obtain ⟨a, haN, haN'⟩ := h {a : B | a ∉ N} ⟨N, hNY, rfl⟩; exact haN haN'⟩
    subst hTM; by_contra! hNM
    exact hMY (eq_of_properFilter_le (fun a haN ↦ Classical.not_not.mp (hNM a · haN)) ▸ hNY)
  · by_contra! hno; classical
    have hinf (S' : Finset B) :
        canonicalCompletionHom B (S'.inf id) = ⨅ a ∈ S', canonicalCompletionHom B a := by
      rw [map_finset_inf, Finset.inf_eq_iInf]; rfl
    have hsup (T' : Finset B) :
        canonicalCompletionHom B (T'.sup id) = ⨆ b ∈ T', canonicalCompletionHom B b := by
      rw [map_finset_sup, Finset.sup_eq_iSup]; rfl
    let Fp : Order.PFilter B := (Order.IsPFilter.of_def (F := {x : B | ∃ (S' T' : Finset B),
        (↑S' : Set B) ⊆ S ∧ (↑T' : Set B) ⊆ T ∧ S'.inf id ⊓ (T'.sup id)ᶜ ≤ x})
      ⟨⊤, ∅, ∅, by simp, by simp, le_top⟩
      (fun x₁ ⟨S₁, T₁, hS₁, hT₁, hx₁⟩ x₂ ⟨S₂, T₂, hS₂, hT₂, hx₂⟩ ↦
        ⟨x₁ ⊓ x₂, ⟨S₁ ∪ S₂, T₁ ∪ T₂, Finset.coe_union S₁ S₂ ▸ Set.union_subset hS₁ hS₂,
          Finset.coe_union T₁ T₂ ▸ Set.union_subset hT₁ hT₂, by
            rw [Finset.inf_union, Finset.sup_union, compl_sup]
            exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans hx₁)
              ((inf_le_inf inf_le_right inf_le_right).trans hx₂)⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨S', T', hS', hT', hx⟩ ↦ ⟨S', T', hS', hT', hx.trans hxy⟩)).toPFilter
    obtain ⟨M, hFM⟩ := exists_boolUltrafilter_ge (BoolProperFilter.mk Fp
      (Order.PFilter.isProper_of_notMem (x := ⊥) fun ⟨S', T', hS', hT', hbot⟩ ↦
        hno S' T' hS' hT' (hinf S' ▸ hsup T' ▸ OrderHomClass.mono (canonicalCompletionHom B)
          (disjoint_compl_right_iff.mp (disjoint_iff.mpr (le_bot_iff.mp hbot))))))
    have hMS : M ∈ ⨅ a ∈ S, canonicalCompletionHom B a := by
      simp only [Set.iInf_eq_iInter, Set.mem_iInter, mem_canonicalCompletionHom_iff]
      exact fun a haS ↦ hFM ⟨{a}, ∅, by simpa using haS, by simp, by simp⟩
    obtain ⟨b, hbT, hbM⟩ : ∃ b ∈ T, b ∈ M := by
      simpa only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop,
        mem_canonicalCompletionHom_iff] using hST hMS
    exact (M : BoolProperFilter B).bot_notMem (inf_compl_eq_bot (a := b) ▸
      (M : BoolProperFilter B).inf_mem hbM (hFM ⟨∅, {b}, by simp, by simpa using hbT, by simp⟩))
end BoolUltrafilter

/-! ### Complete cylindric Boolean algebra $\mathcal{REG}(\mathcal{F}_0(A))$ and completion -/

section UltrafilterCylindricLifting
variable {I A : Type*} [DiagFreeCylindricBooleanAlgebra I A]
/-- Upward persistence of `BoolProperFilter.cylFilterRel i` into a Boolean ultrafilter `M`. -/
theorem cylFilterRel_of_le_of_isBoolUltrafilter {i : I} {F N M : BoolProperFilter A}
    (hM : IsBoolUltrafilter M) (hFM : F ~[BoolProperFilter.cylFilterRel (I := I) i] M)
    (hFN : F ≤ N) : N ~[BoolProperFilter.cylFilterRel (I := I) i] M := by
  refine BoolProperFilter.cylFilterRel_iff_forall_cylOp.mpr fun c ↦ ⟨fun hcN ↦ ?_,
    fun hcM ↦ hFN ((BoolProperFilter.cylFilterRel_iff_forall_cylOp.mp hFM c).mpr hcM)⟩
  by_contra hcM
  have hfixed : cylOp i (cylOp i c)ᶜ = (cylOp i c)ᶜ :=
    @existsOp_compl A (DiagFreeCylindricBooleanAlgebra.monadicBooleanAlgebra i) c
  have hcomplM : cylOp i (cylOp i c)ᶜ ∈ M := hfixed.symm ▸ hM.compl_mem_iff_notMem.mpr hcM
  have hcomplF : (cylOp i c)ᶜ ∈ F :=
    hfixed ▸ (BoolProperFilter.cylFilterRel_iff_forall_cylOp.mp hFM (cylOp i c)ᶜ).mpr hcomplM
  exact N.bot_notMem (inf_compl_eq_bot (a := cylOp i c) ▸ N.inf_mem hcN (hFN hcomplF))
/-- Coordinate cylindrification `(S_i[U])^{**}` on `SpecRegOpen (BoolProperFilter A)`. -/
def specRegOpenCylOp (i : I) (U : SpecRegOpen (BoolProperFilter A)) :
    SpecRegOpen (BoolProperFilter A) :=
  SpecRegOpen.mk (specCompl (specCompl
    ((BoolProperFilter.cylFilterRel (I := I) i).image (U : Set (BoolProperFilter A)))))
    (isSpecRegularOpen_specCompl_specCompl _)
@[simp, grind =] lemma coe_specRegOpenCylOp (i : I) (U : SpecRegOpen (BoolProperFilter A)) :
    (specRegOpenCylOp i U : Set (BoolProperFilter A)) = specCompl (specCompl
      ((BoolProperFilter.cylFilterRel (I := I) i).image (U : Set (BoolProperFilter A)))) := rfl
/-- `specRegOpenCylOp i` restricts along `coRegToSpecRegOpen` to `cylOp i` on
`CoReg (BoolProperFilter A)`. -/
@[simp] theorem specRegOpenCylOp_coRegToSpecRegOpen (i : I) (U : CoReg (BoolProperFilter A)) :
    specRegOpenCylOp i (coRegToSpecRegOpen U) = coRegToSpecRegOpen (cylOp i U) :=
  SetLike.ext' <| by
    rw [coe_specRegOpenCylOp, coe_coRegToSpecRegOpen, coe_coRegToSpecRegOpen,
      ← BoolProperFilter.diagFreeCylindricUVSpace_rel_eq, ← CoReg.coe_cylOp,
      isSpecRegularOpen_iff.mp (cylOp i U).isSpecRegularOpen]
end UltrafilterCylindricLifting

namespace BoolUltrafilter
variable {I A : Type*} [DiagFreeCylindricBooleanAlgebra I A]
/-- Coordinate equivalence relation on `BoolUltrafilter A` restricted from `cylFilterRel i`. -/
def cylRel (i : I) : SetRel (BoolUltrafilter A) (BoolUltrafilter A) :=
  {p | (p.1 : BoolProperFilter A) ~[BoolProperFilter.cylFilterRel (I := I) i]
    (p.2 : BoolProperFilter A)}
@[simp, grind =] lemma mem_cylRel_iff {i : I} {M N : BoolUltrafilter A} :
    M ~[cylRel (I := I) i] N ↔
      (M : BoolProperFilter A) ~[BoolProperFilter.cylFilterRel (I := I) i]
        (N : BoolProperFilter A) := Iff.rfl
/-- `BoolUltrafilter.cylRel i` is an equivalence relation on `BoolUltrafilter A`. -/
instance instIsEquivCylRel (i : I) : (cylRel (I := I) (A := A) i).IsEquiv :=
  SetRel.IsEquiv.of_equivalence
    ⟨fun M ↦ (BoolProperFilter.cylFilterRel (I := I) i).refl (M : BoolProperFilter A),
      fun h ↦ (BoolProperFilter.cylFilterRel (I := I) i).symm h,
      fun h₁ h₂ ↦ (BoolProperFilter.cylFilterRel (I := I) i).trans h₁ h₂⟩
/-- Pairwise relational commutation of `BoolUltrafilter.cylRel i` and `BoolUltrafilter.cylRel k`.
-/
theorem cylRel_comm (i k : I) :
    cylRel (I := I) (A := A) i ○ cylRel k = cylRel k ○ cylRel i := by
  suffices hsub : ∀ i' k' : I,
      cylRel (I := I) (A := A) i' ○ cylRel k' ⊆ cylRel k' ○ cylRel i' from
    Set.Subset.antisymm (hsub i k) (hsub k i)
  rintro i' k' ⟨M, Q⟩ ⟨P, hMP, hPQ⟩
  obtain ⟨N, hWN⟩ := exists_boolUltrafilter_ge (BoolProperFilter.cylCommWitnessFilter hMP hPQ)
  exact ⟨N, (BoolProperFilter.cylFilterRel k').symm
      (cylFilterRel_of_le_of_isBoolUltrafilter M.isBoolUltrafilter
        ((BoolProperFilter.cylFilterRel k').symm
          (BoolProperFilter.cylFilterRel_left_cylCommWitnessFilter hMP hPQ)) hWN),
    cylFilterRel_of_le_of_isBoolUltrafilter Q.isBoolUltrafilter
      (BoolProperFilter.cylFilterRel_cylCommWitnessFilter_right hMP hPQ) hWN⟩
/-- `specRegOpenOrderIsoUltrafilterSet` intertwines `specRegOpenCylOp i` with relational image
along `BoolUltrafilter.cylRel i`. -/
theorem specRegOpenOrderIsoUltrafilterSet_specRegOpenCylOp (i : I)
    (U : SpecRegOpen (BoolProperFilter A)) :
    specRegOpenOrderIsoUltrafilterSet (specRegOpenCylOp i U) =
      (cylRel (I := I) i).image (specRegOpenOrderIsoUltrafilterSet U) := by
  ext M; rw [mem_specRegOpenOrderIsoUltrafilterSet_iff, ← SetLike.mem_coe, coe_specRegOpenCylOp,
    M.mem_specCompl_specCompl_iff, SetRel.mem_image, SetRel.mem_image]
  refine ⟨fun ⟨F, hFU, hFM⟩ ↦ ?_, fun ⟨N, hNU, hNM⟩ ↦ ⟨(N : BoolProperFilter A), hNU, hNM⟩⟩
  obtain ⟨N, hFN⟩ := exists_boolUltrafilter_ge F
  exact ⟨N, U.isSpecRegularOpen.mem_of_specializes (BoolProperFilter.specializes_iff_ge.mpr hFN)
    hFU, cylFilterRel_of_le_of_isBoolUltrafilter M.isBoolUltrafilter hFM hFN⟩
end BoolUltrafilter

namespace SpecRegOpen
section DiagFreeCompletion
variable {I A : Type*} [DiagFreeCylindricBooleanAlgebra I A]
/-- Complete `DiagFreeCylindricBooleanAlgebra` on `SpecRegOpen (BoolProperFilter A)`. -/
instance instDiagFreeCylindricBooleanAlgebra :
    DiagFreeCylindricBooleanAlgebra I (SpecRegOpen (BoolProperFilter A)) :=
  let φ := specRegOpenOrderIsoUltrafilterSet (B := A)
  let hφ := BoolUltrafilter.specRegOpenOrderIsoUltrafilterSet_specRegOpenCylOp (I := I) (A := A)
  DiagFreeCylindricBooleanAlgebra.ofIsMonadicQuantifier (specRegOpenCylOp (I := I) (A := A))
    (fun i ↦ isMonadicQuantifier_iff.mpr
      ⟨φ.injective <| by
          rw [hφ, map_bot]
          exact (SetRel.isMonadicQuantifier_image (BoolUltrafilter.cylRel (I := I) (A := A) i)).1,
        fun U ↦ φ.le_iff_le.mp <| by
          rw [hφ]; exact (BoolUltrafilter.cylRel (I := I) (A := A) i).self_subset_image (φ U),
        fun U V ↦ φ.injective <| by
          rw [hφ, map_inf, hφ, SetRel.image_inter_image, map_inf, hφ, hφ]⟩)
    (fun i k U ↦ φ.injective <| by
      rw [hφ, hφ, SetRel.image_comm_of_comp_comm (BoolUltrafilter.cylRel_comm i k), ← hφ, ← hφ])
@[simp, grind =] lemma coe_cylOp (i : I) (U : SpecRegOpen (BoolProperFilter A)) :
    ((cylOp i U : SpecRegOpen (BoolProperFilter A)) : Set (BoolProperFilter A)) = specCompl
      (specCompl ((BoolProperFilter.cylFilterRel (I := I) i).image
        (U : Set (BoolProperFilter A)))) := rfl
end DiagFreeCompletion
end SpecRegOpen

@[simp] lemma coRegToSpecRegOpen_cylOp {I A : Type*} [DiagFreeCylindricBooleanAlgebra I A]
    (i : I) (U : CoReg (BoolProperFilter A)) :
    coRegToSpecRegOpen (cylOp i U) = cylOp i (coRegToSpecRegOpen U) :=
  (specRegOpenCylOp_coRegToSpecRegOpen i U).symm

namespace SpecRegOpen
section CylindricCompletion
variable {I A : Type*} [CylindricBooleanAlgebra I A]
/-- Complete `CylindricBooleanAlgebra` on `SpecRegOpen (BoolProperFilter A)`. -/
instance instCylindricBooleanAlgebra :
    CylindricBooleanAlgebra I (SpecRegOpen (BoolProperFilter A)) where
  __ := instDiagFreeCylindricBooleanAlgebra (I := I) (A := A)
  diag i k := coRegToSpecRegOpen (CylindricUVSpace.diagCoReg (I := I) i k)
  diag_symm i k := SetLike.ext' (CylindricUVSpace.diag_symm i k)
  diag_self i := SetLike.ext' (CylindricUVSpace.diag_self i)
  cylOp_diag_inf_diag {i k l} hik hlk := by
    rw [← coRegToSpecRegOpen_inf, ← coRegToSpecRegOpen_cylOp]
    exact congrArg coRegToSpecRegOpen
      (cylOp_diag_inf_diag (B := CoReg (BoolProperFilter A)) hik hlk)
  cylOp_diag_inf_inf_cylOp_diag_inf_compl {i k} hik U := by
    let φ := specRegOpenOrderIsoUltrafilterSet (B := A)
    let hφ := BoolUltrafilter.specRegOpenOrderIsoUltrafilterSet_specRegOpenCylOp (I := I) (A := A)
    refine φ.injective ?_; rw [map_inf, map_bot]
    change φ (specRegOpenCylOp i (_ ⊓ U)) ∩ φ (specRegOpenCylOp i (_ ⊓ Uᶜ)) = ∅
    rw [hφ, hφ, map_inf, map_inf, map_compl']
    refine Set.eq_empty_iff_forall_notMem.mpr fun Q ⟨⟨M, ⟨hMdiag, hMU⟩, hMQ⟩,
      ⟨N, ⟨hNdiag, hNU⟩, hNQ⟩⟩ ↦ ?_
    have hMNrel : (M : BoolProperFilter A) ~[DiagFreeCylindricUVSpace.rel (I := I) i]
        (N : BoolProperFilter A) := by
      rw [BoolProperFilter.diagFreeCylindricUVSpace_rel_eq]
      exact (BoolProperFilter.cylFilterRel i).trans hMQ
        ((BoolProperFilter.cylFilterRel i).symm hNQ)
    exact hNU
      (Subtype.ext (CylindricUVSpace.eq_of_rel_of_mem_diag hik hMdiag hNdiag hMNrel) ▸ hMU)
@[simp] lemma coe_diag (i k : I) :
    ((diag i k : SpecRegOpen (BoolProperFilter A)) : Set (BoolProperFilter A)) =
      BoolProperFilter.cylDiag (I := I) i k := rfl
end CylindricCompletion
end SpecRegOpen

section TopologicalCanonicalCompletion
variable {I A : Type*} [CylindricBooleanAlgebra I A]
/-- Canonical cylindric Boolean embedding $\phi : A \to \mathcal{REG}(\mathcal{F}_0(A))$. -/
def canonicalCompletionCylindricHom :
    CylindricBooleanHom I A (SpecRegOpen (BoolProperFilter A)) where
  toFun a := SpecRegOpen.mk (BoolProperFilter.basicOpen a)
    (BoolProperFilter.isCoReg_basicOpen a).2.2
  map_sup' a b := by
    let e := BoolProperFilter.basicOpenOrderIso (B := A)
    change coRegToSpecRegOpen (e (a ⊔ b)) = coRegToSpecRegOpen (e a) ⊔ coRegToSpecRegOpen (e b)
    rw [map_sup, coRegToSpecRegOpen_sup]
  map_inf' _ _ := SetLike.ext' (BoolProperFilter.basicOpen_inf _ _)
  map_top' := SetLike.ext' BoolProperFilter.basicOpen_top
  map_bot' := SetLike.ext' BoolProperFilter.basicOpen_bot
  map_cylOp' i a := by
    change coRegToSpecRegOpen (BoolProperFilter.basicOpenCylindricEquiv (I := I) (cylOp i a)) =
      cylOp i (coRegToSpecRegOpen (BoolProperFilter.basicOpenCylindricEquiv (I := I) a))
    rw [CylindricBooleanEquiv.map_cylOp, coRegToSpecRegOpen_cylOp]
  map_diag' _ _ := rfl
lemma canonicalCompletionCylindricHom_eq_coRegToSpecRegOpen (a : A) :
    canonicalCompletionCylindricHom (I := I) a =
      coRegToSpecRegOpen (BoolProperFilter.basicOpenCylindricEquiv (I := I) a) := rfl
@[simp, grind =] lemma coe_canonicalCompletionCylindricHom_apply (a : A) :
    (canonicalCompletionCylindricHom (I := I) a : Set (BoolProperFilter A)) =
      BoolProperFilter.basicOpen a := rfl
@[simp, grind =] lemma mem_canonicalCompletionCylindricHom_iff {a : A} {F : BoolProperFilter A} :
    F ∈ canonicalCompletionCylindricHom (I := I) a ↔ a ∈ F := Iff.rfl
/-- For any `I`-dimensional cylindric Boolean algebra `A`, the evaluation embedding
`canonicalCompletionCylindricHom` into `SpecRegOpen (BoolProperFilter A)` is its canonical
completion. -/
theorem isCanonicalCompletion_canonicalCompletionCylindricHom :
    IsCanonicalCompletion
      (canonicalCompletionCylindricHom (I := I) (A := A)).toBoundedLatticeHom := by
  let i := (specRegOpenOrderIsoUltrafilterSet (B := A)).symm
  have heq : (canonicalCompletionCylindricHom (I := I) (A := A)).toBoundedLatticeHom =
      (i : BoundedLatticeHom _ _).comp (BoolUltrafilter.canonicalCompletionHom A) :=
    BoundedLatticeHom.ext fun _ ↦ i.symm.injective (i.symm_apply_apply _).symm
  exact heq ▸ (BoolUltrafilter.isCanonicalCompletion_canonicalCompletionHom A).of_orderIso i
/-- `canonicalCompletionCylindricHom` is injective. -/
theorem canonicalCompletionCylindricHom_injective :
    Function.Injective (canonicalCompletionCylindricHom (I := I) (A := A)) :=
  (isCanonicalCompletion_canonicalCompletionCylindricHom (I := I) (A := A)).1
end TopologicalCanonicalCompletion

/-! ### Cylindric UV-maps, contravariant functors, and choice-free categorical duality -/

/-- Preimages of compact specialization-regular open subsets along a UV-map are compact
specialization-regular open. -/
theorem isCoReg_preimage_of_isUVMap {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [UVSpace X] [UVSpace X'] {f : X → X'} (hf : IsUVMap f) {U : Set X'} (hU : IsCoReg U) :
    IsCoReg (f ⁻¹' U) := ((UVMap.mk f hf).coRegHom (CoReg.mk U hU)).isCoReg
section CylindricMorphismDuality
variable {I X X' A A' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [CylindricUVSpace I X] [CylindricUVSpace I X']
  [CylindricBooleanAlgebra I A] [CylindricBooleanAlgebra I A']
/-- Contravariant map $\mathcal{G}_1(f) := f^{-1} : \mathcal{G}_0(X') \to \mathcal{G}_0(X)$. -/
def cylindricUVMapCoRegHom (f : CylindricUVMap I X X') :
    CylindricBooleanHom I (CoReg X') (CoReg X) := f.coRegCylindricHom
lemma cylindricUVMapCoRegHom_def (f : CylindricUVMap I X X') :
    cylindricUVMapCoRegHom f = f.coRegCylindricHom := rfl
@[simp] lemma coe_cylindricUVMapCoRegHom_apply (f : CylindricUVMap I X X') (U : CoReg X') :
    (cylindricUVMapCoRegHom f U : Set X) = f ⁻¹' (U : Set X') := rfl
@[simp, grind =] lemma mem_cylindricUVMapCoRegHom_iff (f : CylindricUVMap I X X')
    (U : CoReg X') (x : X) : x ∈ cylindricUVMapCoRegHom f U ↔ f x ∈ U := Iff.rfl
/-- Pulling back proper filters along an `I`-dimensional cylindric Boolean homomorphism yields an
`I`-dimensional cylindric UV-map. -/
theorem isCylindricUVMap_comap_of_cylindricBooleanHom (h : CylindricBooleanHom I A A') :
    IsCylindricUVMap I (BoolProperFilter.comap h.toBoundedLatticeHom) :=
  BoolProperFilter.isCylindricUVMap_comap h
/-- Contravariant UV-map $\mathcal{F}_1(h) := h^{-1} : \mathcal{F}_0(A') \to \mathcal{F}_0(A)$. -/
def cylindricBooleanHomSpectrumMap (h : CylindricBooleanHom I A A') :
    CylindricUVMap I (BoolProperFilter A') (BoolProperFilter A) :=
  BoolProperFilter.spectrumCylindricUVMap h
lemma cylindricBooleanHomSpectrumMap_def (h : CylindricBooleanHom I A A') :
    cylindricBooleanHomSpectrumMap h = BoolProperFilter.spectrumCylindricUVMap h := rfl
@[simp, grind =] lemma cylindricBooleanHomSpectrumMap_apply (h : CylindricBooleanHom I A A')
    (F : BoolProperFilter A') :
    cylindricBooleanHomSpectrumMap h F = BoolProperFilter.comap h.toBoundedLatticeHom F := rfl
end CylindricMorphismDuality
/-- Contravariant functor $\mathcal{G}_F : \mathcal{CUV} \to (\mathcal{CBA})^\mathrm{op}$. -/
def cylindricCoRegFunctor (I : Type v) :
    CylindricUVSpaceCat.{u, v} I ⥤ (CylindricBoolAlgCat.{u, v} I)ᵒᵖ :=
  cylindricUVSpaceToCylindricBoolAlgOp.{u, v} I
lemma cylindricCoRegFunctor_def (I : Type v) :
    cylindricCoRegFunctor.{u, v} I = cylindricUVSpaceToCylindricBoolAlgOp.{u, v} I := rfl
/-- Contravariant functor $\mathcal{F}_F : (\mathcal{CBA})^\mathrm{op} \to \mathcal{CUV}$. -/
def cylindricSpectrumFunctor (I : Type v) :
    (CylindricBoolAlgCat.{u, v} I)ᵒᵖ ⥤ CylindricUVSpaceCat.{u, v} I :=
  cylindricBoolAlgOpToCylindricUVSpace.{u, v} I
lemma cylindricSpectrumFunctor_def (I : Type v) :
    cylindricSpectrumFunctor.{u, v} I = cylindricBoolAlgOpToCylindricUVSpace.{u, v} I := rfl
/-- Categorical dual equivalence $(\mathcal{CBA})^\mathrm{op} \simeq \mathcal{CUV}$. -/
noncomputable def cylindricBooleanDualityEquiv (I : Type v) :
    (CylindricBoolAlgCat.{u, v} I)ᵒᵖ ≌ CylindricUVSpaceCat.{u, v} I :=
  cylindricBoolAlgOpEquivCylindricUVSpace.{u, v} I
lemma cylindricBooleanDualityEquiv_def (I : Type v) :
    cylindricBooleanDualityEquiv.{u, v} I =
      cylindricBoolAlgOpEquivCylindricUVSpace.{u, v} I := rfl
@[simp] lemma cylindricBooleanDualityEquiv_functor (I : Type v) :
    (cylindricBooleanDualityEquiv.{u, v} I).functor = cylindricSpectrumFunctor.{u, v} I := rfl
@[simp] lemma cylindricBooleanDualityEquiv_inverse (I : Type v) :
    (cylindricBooleanDualityEquiv.{u, v} I).inverse = cylindricCoRegFunctor.{u, v} I := rfl
end Papers.arxiv_2507_17715
