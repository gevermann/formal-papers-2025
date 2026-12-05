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

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Papers.arxiv_2503_10816.ThreeElement

/-!
# Subclassical Unital Bands with Involution and Subclassical Varieties

This module formalizes §3.2 of `arXiv:2503.10816` (*On the structure and theory of McCarthy
algebras*): subclassical i-ubands (`IsSubclassicalIUband`), the splitting dichotomy between `1 = 0`
and `Two`-embeddings, the quasi-identity `1 = 0 ⇒ x = y` (`subclassicalQuasiIdentity`), the four
3-element subclassical i-ubands (`WK`, `SK`, `M3`, `M3Op`) and their Hasse diagrams, and
subclassical varieties (`IsSubclassicalVariety`).

## Main declarations

- `IsSubclassicalIUband`, `isSubclassicalIUband_iff_one_ne_zero`, `subclassicalQuasiIdentity`,
  `subclassicalQuasiIdentity_holds_iff`, `WK.toC2Hom`.
- `SubclassicalThreeElemTag`, `isSubclassicalIUband_iff_existsUnique_of_card_eq_three`,
  `not_isSubclassicalIUband_c3s`.
- `WK.fin3OrderIsoAddLE`, `SK.fin3OrderIsoAddLE`, `M3.addLE_iff`, `M3Op.rightAddLE_iff`,
  `m3AddLERelIsoM3OpRightAddLE`, `not_isPartialOrder_m3Op_addLE`.
- `IsSubclassicalVariety`, `isSubclassicalVariety_iff_subclassicalQuasiIdentity`,
  `isSubclassicalVariety_iff_not_slCloseds_le`, `isSubclassicalVariety_kaCloseds`,
  `not_isSubclassicalVariety_ibslCloseds`, `isSubclassicalVariety_mcCloseds`,
  `isSubclassicalVariety_mcOpCloseds`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{sec: subclassical}`, `\label{fig:WK/SK/MKposets}` (ll. 548–641):
  `IsSubclassicalIUband`, `isSubclassicalIUband_iff_one_ne_zero`, `SubclassicalThreeElemTag`,
  `isSubclassicalIUband_iff_existsUnique_of_card_eq_three`, `not_isSubclassicalIUband_c3s`,
  `WK.fin3OrderIsoAddLE`, `SK.fin3OrderIsoAddLE`, `M3.addLE_iff`, `M3Op.rightAddLE_iff`,
  `m3AddLERelIsoM3OpRightAddLE`, `not_isPartialOrder_m3Op_addLE`.
- `\label{def: subclassical variety}` (ll. 654–663): `subclassicalQuasiIdentity`,
  `subclassicalQuasiIdentity_holds_iff`, `WK.toC2Hom`, `IsSubclassicalVariety`,
  `isSubclassicalVariety_iff_subclassicalQuasiIdentity`, `isSubclassicalVariety_kaCloseds`,
  `not_isSubclassicalVariety_ibslCloseds`.

## Source notes

- Figure 5 (`\label{fig:WK/SK/MKposets}`, l. 639) uses identical subscript notation for `M_3`
  and `M_3^{\mathrm{op}}`; because `M_3^{\mathrm{op}}` is right-regular, its partial order is
  `RightAddLE a b := (b + a = b)` (l. 351), whereas `AddLE` on `M3Op` fails antisymmetry
  (`not_isPartialOrder_m3Op_addLE`).
-/

@[expose] public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 4: Subclassical i-Ubands and Subclassical Varieties -/

/-- An `IUband M` is *subclassical* if it contains the two-element Boolean i-uband `Two` as an
embedded subalgebra over `iUbandLang`. -/
def IsSubclassicalIUband (M : Type*) [IUband M] : Prop :=
  Nonempty (@Language.Embedding iUbandLang Two M inferInstance (@instStructureIMonoid M _))
theorem isSubclassicalIUband_def (M : Type*) [IUband M] :
    IsSubclassicalIUband M =
      Nonempty (@Language.Embedding iUbandLang Two M inferInstance (@instStructureIMonoid M _)) :=
  rfl
/-- Compatibility characterization of `IsSubclassicalIUband M` under any
`CompatibleIMonoidStructure M`. -/
theorem isSubclassicalIUband_iff_nonempty_embedding {M : Type*} [IUband M]
    [str : iUbandLang.Structure M] [hcomp : CompatibleIMonoidStructure M] :
    IsSubclassicalIUband M ↔ Nonempty (Two ↪[iUbandLang] M) := by
  have hstr : @instStructureIMonoid M _ = str :=
    iUbandLang_structure_eq_of_compatible (@instStructureIMonoid M _) str
  subst hstr; exact Iff.rfl

/-- An `IUband M` is subclassical if and only if `(1 : M) ≠ 0`. -/
@[simp, grind =] theorem isSubclassicalIUband_iff_one_ne_zero {M : Type*} [IUband M] :
    IsSubclassicalIUband M ↔ (1 : M) ≠ 0 := by
  refine ⟨fun ⟨e⟩ h10 ↦ ?_, fun h ↦ ⟨Two.embedOfOneNeZero h⟩⟩
  have h1 : e 1 = (1 : M) := IMonoid.map_one e
  have h0 : e 0 = (0 : M) := IMonoid.map_zero e
  exact Two.one_ne_zero (e.injective (by rw [h1, h0, h10]))

/-- Splitting-pair disjunction for i-ubands: either `(1 : M) = 0` or `Two` embeds into `M`. -/
theorem one_eq_zero_or_nonempty_two_embedding (M : Type*) [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] : (1 : M) = 0 ∨ Nonempty (Two ↪[iUbandLang] M) := by
  by_cases h10 : (1 : M) = 0
  · exact Or.inl h10
  · exact Or.inr ⟨Two.embedOfOneNeZero h10⟩

/-- Exclusive splitting-pair disjunction between `(1 : M) = 0` and
`Nonempty (Two ↪[iUbandLang] M)`. -/
theorem xor_one_eq_zero_nonempty_two_embedding (M : Type*) [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] : Xor ((1 : M) = 0) (Nonempty (Two ↪[iUbandLang] M)) := by
  rw [← isSubclassicalIUband_iff_nonempty_embedding, isSubclassicalIUband_iff_one_ne_zero]
  by_cases h : (1 : M) = 0
  · exact Or.inl ⟨h, fun hne ↦ hne h⟩
  · exact Or.inr ⟨h, h⟩

/-- Isomorphism invariance of `IsSubclassicalIUband`. -/
theorem isSubclassicalIUband_iff_of_equiv {M N : Type*} [IUband M] [IUband N]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M]
    [iUbandLang.Structure N] [CompatibleIMonoidStructure N] (e : M ≃[iUbandLang] N) :
    IsSubclassicalIUband M ↔ IsSubclassicalIUband N := by
  rw [isSubclassicalIUband_iff_one_ne_zero, isSubclassicalIUband_iff_one_ne_zero, not_iff_not]
  exact ⟨fun h ↦ by rw [← IMonoid.map_one e, h, IMonoid.map_zero],
    fun h ↦ e.injective <| by rw [IMonoid.map_one, IMonoid.map_zero, h]⟩

/-- The quasi-identity `1 ≈ 0 ⇒ x₀ ≈ x₁` over `iUbandLang`. -/
def subclassicalQuasiIdentity : iUbandLang.QuasiIdentity :=
  ⟨2, [(oneTerm, zeroTerm)], .var 0, .var 1⟩
theorem subclassicalQuasiIdentity_def :
    subclassicalQuasiIdentity = ⟨2, [(oneTerm, zeroTerm)], .var 0, .var 1⟩ := rfl

/-- Over any `IUband M`, `subclassicalQuasiIdentity` holds in `M` iff `M` is subclassical or
`Subsingleton M`. -/
theorem subclassicalQuasiIdentity_holds_iff {M : Type*} [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] :
    subclassicalQuasiIdentity.Holds M ↔ IsSubclassicalIUband M ∨ Subsingleton M := by
  rw [isSubclassicalIUband_iff_one_ne_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h10 : (1 : M) = 0
    · right; refine ⟨fun x y ↦ h ![x, y] fun p hp ↦ ?_⟩
      change p ∈ [(oneTerm, zeroTerm)] at hp
      rcases List.mem_singleton.mp hp with rfl
      change Term.realize ![x, y] oneTerm = Term.realize ![x, y] zeroTerm
      rw [realize_oneTerm, realize_zeroTerm, h10]
    · exact Or.inl h10
  · rintro (hne | hsub)
    · intro v hv; exfalso; apply hne
      have hp := hv (oneTerm, zeroTerm) (List.mem_singleton.mpr rfl)
      simpa only [realize_oneTerm, realize_zeroTerm] using hp
    · exact QuasiIdentity.Holds.of_subsingleton _ M

/-- `PUnit` satisfies `subclassicalQuasiIdentity` while not containing `Two`. -/
theorem subclassicalQuasiIdentity_holds_punit_and_not_isSubclassicalIUband :
    subclassicalQuasiIdentity.Holds PUnit ∧ ¬ IsSubclassicalIUband PUnit :=
  ⟨QuasiIdentity.Holds.punit _, by simp⟩

/-- Surjective `iUbandLang`-homomorphism `WK →[iUbandLang] C2` collapsing `{0, 1} ↦ 1`. -/
def WK.toC2Hom : WK →[iUbandLang] C2 :=
  IMonoid.mkHom (fun | .zero => 1 | .one => 1 | .eps => C2.bot)
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)
theorem WK.toC2Hom_def :
    (WK.toC2Hom : WK → C2) = fun | .zero => 1 | .one => 1 | .eps => C2.bot := rfl
@[simp] theorem WK.toC2Hom_zero : WK.toC2Hom 0 = 1 := rfl
@[simp] theorem WK.toC2Hom_one : WK.toC2Hom 1 = 1 := rfl
@[simp] theorem WK.toC2Hom_eps : WK.toC2Hom .eps = C2.bot := rfl
theorem WK.toC2Hom_surjective : Function.Surjective WK.toC2Hom :=
  fun | .bot => ⟨.eps, rfl⟩ | .one => ⟨1, rfl⟩
/-- `IsSubclassicalIUband` is not closed under surjective homomorphic images (`WK → C2`). -/
theorem exists_surjective_hom_not_isSubclassicalIUband :
    IsSubclassicalIUband WK ∧ Function.Surjective WK.toC2Hom ∧ ¬ IsSubclassicalIUband C2 :=
  ⟨by simp, WK.toC2Hom_surjective, by simp⟩

/-! #### Corollary 3.6, Remark 3.7, and Poset Hasse Diagrams (Figure 5) -/

/-- Tag enumerating the four three-element subclassical i-ubands (`WK`, `SK`, `M3`, `M3Op`). -/
inductive SubclassicalThreeElemTag : Type | wk | sk | m3 | m3Op deriving DecidableEq
/-- Inclusion of `SubclassicalThreeElemTag` into `ThreeElemTag`. -/
@[reducible] def SubclassicalThreeElemTag.toThreeElemTag : SubclassicalThreeElemTag → ThreeElemTag
  | .wk => .wk | .sk => .sk | .m3 => .m3 | .m3Op => .m3Op
/-- Canonical carrier type associated to each `SubclassicalThreeElemTag`. -/
@[reducible] def SubclassicalThreeElemIUband (t : SubclassicalThreeElemTag) : Type :=
  ThreeElemIUband t.toThreeElemTag

theorem isSubclassicalIUband_threeElemIUband_iff {t : ThreeElemTag} :
    IsSubclassicalIUband (ThreeElemIUband t) ↔ t = .wk ∨ t = .sk ∨ t = .m3 ∨ t = .m3Op := by
  rw [isSubclassicalIUband_iff_one_ne_zero, one_ne_zero_threeElemIUband_iff]

/-- Every three-element `IUband M` is subclassical if and only if `M` is isomorphic over
`iUbandLang` to a unique `SubclassicalThreeElemIUband t`. -/
theorem isSubclassicalIUband_iff_existsUnique_of_card_eq_three {M : Type*} [IUband M]
    (hcard : Nat.card M = 3) :
    IsSubclassicalIUband M ↔
      ∃! t : SubclassicalThreeElemTag,
        Nonempty (M ≃[iUbandLang] SubclassicalThreeElemIUband t) := by
  obtain ⟨t₀, ⟨e₀⟩, huniq⟩ := existsUnique_threeElemTag_equiv_of_card_eq_three (M := M) hcard
  rw [isSubclassicalIUband_iff_of_equiv e₀, isSubclassicalIUband_threeElemIUband_iff]
  refine ⟨?_, fun ⟨s, ⟨es⟩, _⟩ ↦ ?_⟩
  · have mkU (s : SubclassicalThreeElemTag) (hs : t₀ = s.toThreeElemTag) :
        ∃! t : SubclassicalThreeElemTag,
          Nonempty (M ≃[iUbandLang] SubclassicalThreeElemIUband t) :=
      ⟨s, ⟨by subst hs; exact e₀⟩, fun s' hs' ↦ by
        have ht : s'.toThreeElemTag = s.toThreeElemTag := (huniq s'.toThreeElemTag hs').trans hs
        cases s <;> cases s' <;> cases ht <;> rfl⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact mkU .wk rfl
    · exact mkU .sk rfl
    · exact mkU .m3 rfl
    · exact mkU .m3Op rfl
  · have ht : s.toThreeElemTag = t₀ := huniq s.toThreeElemTag ⟨es⟩; subst ht; cases s <;> simp

/-- Explicit four-way characterization of three-element subclassical i-ubands up to `iUbandLang`
isomorphism. -/
theorem isSubclassicalIUband_iff_equiv_wk_or_sk_or_m3_or_m3Op_of_card_eq_three {M : Type*}
    [IUband M] (hcard : Nat.card M = 3) :
    IsSubclassicalIUband M ↔
      Nonempty (M ≃[iUbandLang] WK) ∨ Nonempty (M ≃[iUbandLang] SK) ∨
        Nonempty (M ≃[iUbandLang] M3) ∨ Nonempty (M ≃[iUbandLang] M3Op) := by
  rw [isSubclassicalIUband_iff_existsUnique_of_card_eq_three hcard]
  refine ⟨fun ⟨t, ht, _⟩ ↦ by cases t <;> simp [ht], ?_⟩
  have mkU (s : SubclassicalThreeElemTag)
      (hs : Nonempty (M ≃[iUbandLang] SubclassicalThreeElemIUband s)) :
      ∃! t : SubclassicalThreeElemTag,
        Nonempty (M ≃[iUbandLang] SubclassicalThreeElemIUband t) :=
    ⟨s, hs, fun s' ⟨es'⟩ ↦ by_contra fun hne ↦ by
      have hne' : s'.toThreeElemTag ≠ s.toThreeElemTag := by
        intro h; apply hne; cases s <;> cases s' <;> cases h <;> rfl
      exact threeElemIUband_not_equiv_of_ne hne' ⟨(Classical.choice hs).comp es'.symm⟩⟩
  rintro (h | h | h | h) <;> [exact mkU .wk h; exact mkU .sk h; exact mkU .m3 h; exact mkU .m3Op h]

/-- Finite-type specialization of `isSubclassicalIUband_iff_existsUnique_of_card_eq_three`. -/
theorem isSubclassicalIUband_iff_existsUnique_of_fintype_card_eq_three {M : Type*} [IUband M]
    [Fintype M] (hcard : Fintype.card M = 3) :
    IsSubclassicalIUband M ↔
      ∃! t : SubclassicalThreeElemTag,
        Nonempty (M ≃[iUbandLang] SubclassicalThreeElemIUband t) :=
  isSubclassicalIUband_iff_existsUnique_of_card_eq_three (by rw [Nat.card_eq_fintype_card, hcard])

/-- The 3-element odd Sugihara i-uband `C3s` is not subclassical (`1 = 0`). -/
theorem not_isSubclassicalIUband_c3s : ¬ IsSubclassicalIUband C3s := by simp

private instance instDecidableAddLE {M : Type*} [Add M] [DecidableEq M] (a b : M) :
    Decidable (AddLE a b) := inferInstanceAs (Decidable (a + b = b))
private instance instDecidableRightAddLE {M : Type*} [Add M] [DecidableEq M] (a b : M) :
    Decidable (RightAddLE a b) := inferInstanceAs (Decidable (b + a = b))

/-- Order isomorphism `Fin 3 ≃r (WK, AddLE)` sending `0 ↦ 0 < 1 ↦ 1 < 2 ↦ eps`. -/
def WK.fin3OrderIsoAddLE : ((· ≤ ·) : Fin 3 → Fin 3 → Prop) ≃r AddLE (M := WK) :=
  { toFun := ![0, 1, .eps], invFun := fun | .zero => 0 | .one => 1 | .eps => 2,
    left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun x ↦ by cases x <;> rfl,
    map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide }
theorem WK.poset_chain_relations :
    AddLE (0 : WK) 1 ∧ ¬ AddLE (1 : WK) 0 ∧ AddLE (1 : WK) .eps ∧ ¬ AddLE WK.eps 1 := by decide

/-- Order isomorphism `Fin 3 ≃r (SK, AddLE)` sending `0 ↦ 0 < 1 ↦ eps < 2 ↦ 1`. -/
def SK.fin3OrderIsoAddLE : ((· ≤ ·) : Fin 3 → Fin 3 → Prop) ≃r AddLE (M := SK) :=
  { toFun := ![0, .eps, 1], invFun := fun | .zero => 0 | .eps => 1 | .one => 2,
    left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun x ↦ by cases x <;> rfl,
    map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide }
theorem SK.poset_chain_relations :
    AddLE (0 : SK) .eps ∧ ¬ AddLE SK.eps 0 ∧ AddLE SK.eps 1 ∧ ¬ AddLE (1 : SK) .eps := by decide

/-- Characterization of `AddLE` on `M3`: `0` is strictly below incomparable `1` and `eps`. -/
theorem M3.addLE_iff {x y : M3} : AddLE x y ↔ x = 0 ∨ x = y := by cases x <;> cases y <;> decide
theorem M3.poset_hasse_relations :
    AddLE (0 : M3) 1 ∧ ¬ AddLE (1 : M3) 0 ∧ AddLE (0 : M3) .eps ∧ ¬ AddLE M3.eps 0 ∧
      ¬ AddLE (1 : M3) .eps ∧ ¬ AddLE M3.eps 1 := by decide
/-- Characterization of the right-absorption partial order `RightAddLE` on `M3Op`. -/
theorem M3Op.rightAddLE_iff {x y : M3Op} : RightAddLE x y ↔ x = 0 ∨ x = y := by
  cases x <;> cases y <;> decide
theorem M3Op.poset_hasse_relations :
    RightAddLE (0 : M3Op) 1 ∧ ¬ RightAddLE (1 : M3Op) 0 ∧ RightAddLE (0 : M3Op) .eps ∧
      ¬ RightAddLE M3Op.eps 0 ∧ ¬ RightAddLE (1 : M3Op) .eps ∧ ¬ RightAddLE M3Op.eps 1 := by
  decide
/-- Canonical poset isomorphism `(M3, AddLE) ≃r (M3Op, RightAddLE)`. -/
def m3AddLERelIsoM3OpRightAddLE : AddLE (M := M3) ≃r RightAddLE (M := M3Op) :=
  { toFun := fun | .zero => .zero | .one => .one | .eps => .eps,
    invFun := fun | .zero => .zero | .one => .one | .eps => .eps,
    left_inv := by rintro ⟨⟩ <;> rfl, right_inv := by rintro ⟨⟩ <;> rfl,
    map_rel_iff' := by intro a b; cases a <;> cases b <;> decide }
/-- Left-absorption `AddLE` on right-regular `M3Op` is not a partial order. -/
theorem not_isPartialOrder_m3Op_addLE : ¬ IsPartialOrder M3Op AddLE := by
  rw [isPartialOrder_addLE_iff_isLeftRegularSemigroup]; exact M3Op.not_isLeftRegularSemigroup

/-! #### Subclassical Varieties (Definition 3.8 & Remark 3.9) -/

/-- A subvariety `V ≤ iUbandCloseds` is a *subclassical variety* if every nontrivial algebra in `V`
is a subclassical i-uband. -/
def IsSubclassicalVariety (V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) : Prop :=
  ∃ hV : V ≤ iUbandCloseds.{w},
    ∀ (B : Bundled.{w} iUbandLang.Structure) (hB : B ∈ (V : Set _)),
      Nontrivial B → @IsSubclassicalIUband B (@IUband.ofStructure B B.str (hV hB))
theorem isSubclassicalVariety_def (V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds) :
    IsSubclassicalVariety.{w} V =
      ∃ hV : V ≤ iUbandCloseds.{w},
        ∀ (B : Bundled.{w} iUbandLang.Structure) (hB : B ∈ (V : Set _)),
          Nontrivial B → @IsSubclassicalIUband B (@IUband.ofStructure B B.str (hV hB)) := rfl

private lemma mkSubclassicalVarietiesHelper
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hV : V ≤ iUbandCloseds.{w})
    {B : Bundled.{w} iUbandLang.Structure} (hB : B ∈ (V : Set _)) :
    subclassicalQuasiIdentity.Holds B ↔
      @IsSubclassicalIUband B (@IUband.ofStructure B B.str (hV hB)) ∨ Subsingleton B := by
  rcases B with ⟨M, str⟩
  let inst : IUband M := @IUband.ofStructure M str (hV hB)
  have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
    (@IUband.instStructure_ofStructure M str (hV hB)) ▸
      @instCompatibleIMonoidStructure M inst.toIMonoid
  exact @subclassicalQuasiIdentity_holds_iff M inst str hcomp

/-- A variety `V` of i-ubands is subclassical iff every member satisfies
`subclassicalQuasiIdentity`. -/
theorem isSubclassicalVariety_iff_subclassicalQuasiIdentity
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} :
    IsSubclassicalVariety.{w} V ↔
      V ≤ iUbandCloseds.{w} ∧
        ∀ B ∈ (V : Set (Bundled.{w} iUbandLang.Structure)), subclassicalQuasiIdentity.Holds B := by
  refine ⟨fun ⟨hV, hsub⟩ ↦ ⟨hV, fun B hB ↦ (mkSubclassicalVarietiesHelper hV hB).mpr ?_⟩,
    fun ⟨hV, hq⟩ ↦ ⟨hV, fun B hB hnt ↦ ?_⟩⟩
  · by_cases hnt : Nontrivial B
    · exact Or.inl (hsub B hB hnt)
    · exact Or.inr (not_nontrivial_iff_subsingleton.mp hnt)
  · rcases (mkSubclassicalVarietiesHelper hV hB).mp (hq B hB) with hs | hss
    · exact hs
    · exact False.elim ((not_subsingleton_iff_nontrivial.mpr hnt) hss)

/-- Splitting characterization of subclassical varieties: `V ≤ iUbandCloseds` is subclassical iff
`slCloseds` (`SL = V(C2)`) is not contained in `V`. -/
theorem isSubclassicalVariety_iff_not_slCloseds_le
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} :
    IsSubclassicalVariety.{w} V ↔ V ≤ iUbandCloseds.{w} ∧ ¬ slCloseds.{w} ≤ V := by
  refine ⟨fun ⟨hV, hsub⟩ ↦ ⟨hV, fun hsl ↦ ?_⟩, fun ⟨hV, hnsl⟩ ↦ ⟨hV, fun B hB hnt ↦ ?_⟩⟩
  · let B0 := Bundled.of (c := iUbandLang.Structure) (ULift.{w} C2)
    have hmem : B0 ∈ (V : Set _) := hsl <| (bundled_mem_iUbandVarGen_iff C2 (ULift.{w} C2)).mpr
      fun _ he ↦ (Language.Equiv.ulift iUbandLang C2).satisfiesEquation_iff.mpr he
    have hnt : Nontrivial B0 := (_root_.Equiv.ulift (α := C2)).symm.injective.nontrivial
    let inst : IUband B0 := @IUband.ofStructure B0 B0.str (hV hmem)
    have hsc := hsub B0 hmem hnt
    rw [@isSubclassicalIUband_iff_one_ne_zero B0 inst] at hsc
    apply hsc
    change Structure.funMap iUbandOneFunc Fin.elim0 = Structure.funMap iUbandZeroFunc Fin.elim0
    exact congrArg ULift.up C2.zero_eq_one.symm
  · rcases B with ⟨M, str⟩
    let inst : IUband M := @IUband.ofStructure M str (hV hB)
    have hcomp : @CompatibleIMonoidStructure M inst.toIMonoid str :=
      (@IUband.instStructure_ofStructure M str (hV hB)) ▸
        @instCompatibleIMonoidStructure M inst.toIMonoid
    rw [@isSubclassicalIUband_iff_one_ne_zero M inst]
    exact fun h10 ↦ hnsl (@slCloseds_le_of_quotient_c2 V M inst str hcomp hnt hB h10)

/-- The variety `KA` (`kaCloseds`) of Kleene algebras is a subclassical variety. -/
theorem isSubclassicalVariety_kaCloseds : IsSubclassicalVariety (kaCloseds.{w}) :=
  isSubclassicalVariety_iff_not_slCloseds_le.mpr
    ⟨iUbandVarGen_le_iUbandCloseds SK,
      not_iUbandVarGen_le_of_not_satisfies (n := 1) (zeroAtTerm (.var 0)) zeroTerm
        (satisfiesEquation_iff.mpr fun _ ↦ by simp [zeroAt_def])
        (fun h ↦ C2.bot_ne_one (by simpa [zeroAt_def] using satisfiesEquation_iff.mp h ![C2.bot]))⟩
/-- The variety `IBSL` (`ibslCloseds`) of involutive bisemilattices is not subclassical. -/
theorem not_isSubclassicalVariety_ibslCloseds : ¬ IsSubclassicalVariety (ibslCloseds.{w}) :=
  fun h ↦ (isSubclassicalVariety_iff_not_slCloseds_le.mp h).2
    (iUbandVarGen_mono_of_surjective WK.toC2Hom WK.toC2Hom_surjective)
/-- The variety `MC` (`mcCloseds`) of McCarthy algebras is a subclassical variety. -/
theorem isSubclassicalVariety_mcCloseds : IsSubclassicalVariety (mcCloseds.{w}) :=
  isSubclassicalVariety_iff_not_slCloseds_le.mpr
    ⟨iUbandVarGen_le_iUbandCloseds M3,
      not_iUbandVarGen_le_of_not_satisfies (n := 1) (mulTerm zeroTerm (.var 0)) zeroTerm
        (satisfiesEquation_iff.mpr fun _ ↦ by simp)
        (fun h ↦ C2.bot_ne_one (by simpa using satisfiesEquation_iff.mp h ![C2.bot]))⟩
/-- The mirror variety `MC^{\mathrm{op}}` (`mcOpCloseds`) is a subclassical variety. -/
theorem isSubclassicalVariety_mcOpCloseds : IsSubclassicalVariety (mcOpCloseds.{w}) :=
  isSubclassicalVariety_iff_not_slCloseds_le.mpr
    ⟨iUbandVarGen_le_iUbandCloseds M3Op,
      not_iUbandVarGen_le_of_not_satisfies (n := 1) (zeroAtTerm (.var 0)) zeroTerm
        (satisfiesEquation_iff.mpr fun _ ↦ by simp [zeroAt_def])
        (fun h ↦ C2.bot_ne_one (by simpa [zeroAt_def] using satisfiesEquation_iff.mp h ![C2.bot]))⟩

end Papers.arxiv_2503_10816
