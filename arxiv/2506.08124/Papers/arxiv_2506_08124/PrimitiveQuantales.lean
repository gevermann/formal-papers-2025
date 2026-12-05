module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Elena Caviglia, Luca
   Mesiti, "Primitive quantales", arXiv:2506.08124, https://arxiv.org/abs/2506.08124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleRing.Primitive
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Papers.arxiv_2506_08124.QuantaleModules

import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Primitive Quantales, Prime Quantales, and Division Quantales

This file formalizes primitive and strongly primitive unital quantales, quantale isomorphism
invariance, the quantale-module structure on `Submodule R M` over `TwoSidedIdeal R`, the
primitive ring to primitive quantale construction with noncommutative and infinite-dimensional
separation witnesses, prime quantales and minimal left ideals, division and field quantales, the
truth-value field quantale, and the commutative collapse of strongly primitive quantales to field
quantales under standard Lean axioms, following Goswami, Caviglia, and Mesiti, *Primitive
quantales* (`arXiv:2506.08124`).

## Main declarations

- `Papers.arxiv_2506_08124.IsPrimitiveQuantale`,
  `Papers.arxiv_2506_08124.IsStronglyPrimitiveQuantale`,
  `Papers.arxiv_2506_08124.IsPrimitiveQuantale.of_module`,
  `Papers.arxiv_2506_08124.IsStronglyPrimitiveQuantale.of_module`,
  `Papers.arxiv_2506_08124.QuantaleEquiv.isPrimitiveQuantale_iff`,
  `Papers.arxiv_2506_08124.QuantaleEquiv.isStronglyPrimitiveQuantale_iff`: primitive and strongly
  primitive quantales, universe-polymorphic constructors, and quantale isomorphism invariance.
- `Papers.arxiv_2506_08124.instMulActionTwoSidedIdealSubmodule` (`scoped`),
  `Papers.arxiv_2506_08124.instIsQuantaleModuleTwoSidedIdealSubmodule`,
  `Papers.arxiv_2506_08124.instIsFaithfulSubmoduleOfFaithfulSMul`,
  `Papers.arxiv_2506_08124.instIsSimpleSubmoduleOfIsSimpleModule`,
  `Papers.arxiv_2506_08124.instIsPrimitiveQuantaleTwoSidedIdeal`: module action of
  `TwoSidedIdeal R` on `Submodule R M`, preservation of faithfulness and simplicity, and primitivity
  of `TwoSidedIdeal R` for any left primitive ring `R`.
- `Papers.arxiv_2506_08124.isStronglyPrimitiveQuantale_twoSidedIdeal_matrix_rat`,
  `Papers.arxiv_2506_08124.not_isStronglyFaithful_submodule_finsupp_rat`: concrete
  noncommutative matrix witness and infinite-dimensional endomorphism separation showing that
  `Submodule (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)` is faithful and simple over
  `TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ))` but not strongly faithful.
- `Papers.arxiv_2506_08124.IsPrimeQuantale`,
  `Papers.arxiv_2506_08124.instIsPrimeOfIsPrimitive`, `Papers.arxiv_2506_08124.LeftIdeal`,
  `Papers.arxiv_2506_08124.isSimpleQuantaleModule_of_isAtom_leftIdeal`,
  `Papers.arxiv_2506_08124.isFaithfulQuantaleModule_of_isPrime_of_isAtom_leftIdeal`,
  `Papers.arxiv_2506_08124.isPrimitiveQuantale_of_isPrime_of_exists_isAtom_leftIdeal`,
  `Papers.arxiv_2506_08124.isPrimeQuantale_and_exists_isAtom_leftIdeal_matrix_rat`: prime
  quantales, primeness of primitive quantales, left ideals, primitivity from a minimal left ideal
  in a prime quantale, and a noncommutative matrix witness.
- `Papers.arxiv_2506_08124.IsDivisionQuantale`, `Papers.arxiv_2506_08124.IsFieldQuantale`,
  `Papers.arxiv_2506_08124.instIsFieldQuantaleTruthQuantale`,
  `Papers.arxiv_2506_08124.instIsFieldOfCommOfIsStronglyPrimitive`: division and field quantales,
  the truth-value field quantale, and the theorem that every commutative strongly primitive
  quantale is a field quantale.

## Source correspondence

Corresponds to `paper.tex`, Section `\label{pqt}` (lines 257--354):
- Lines 261--264: `IsPrimitiveQuantale`, `IsStronglyPrimitiveQuantale`, `isPrimitiveQuantale_iff`,
  `isStronglyPrimitiveQuantale_iff`, `instIsPrimitiveOfIsStronglyPrimitive`,
  `IsPrimitiveQuantale.of_module`, `IsStronglyPrimitiveQuantale.of_module`,
  `QuantaleEquiv.isPrimitiveQuantale_iff`, `QuantaleEquiv.isStronglyPrimitiveQuantale_iff`.
- `\label{theorsubmodules}` (lines 268--283): `instMulActionTwoSidedIdealSubmodule`,
  `twoSidedIdeal_smul_def`, `instIsQuantaleModuleTwoSidedIdealSubmodule`,
  `instIsFaithfulSubmoduleOfFaithfulSMul`, `instIsSimpleSubmoduleOfIsSimpleModule`.
- `\label{corollprimitiverings}` (lines 285--291): `instIsPrimitiveQuantaleTwoSidedIdeal`,
  `isStronglyPrimitiveQuantale_twoSidedIdeal_matrix_rat`,
  `not_isStronglyFaithful_submodule_finsupp_rat`.
- `\label{defprime}` and lines 300--314: `IsPrimeQuantale`, `isPrimeQuantale_iff`,
  `instIsPrimeOfIsPrimitive`, `isPrimeQuantale_of_isPrimitiveQuantale`.
- Lines 316--329: `LeftIdeal`, `leftIdeal_smul_eq_mul`, `isLeftIdeal_iff_sSup_and_mul`,
  `isSimpleQuantaleModule_of_isAtom_leftIdeal`,
  `isFaithfulQuantaleModule_of_isPrime_of_isAtom_leftIdeal`,
  `isPrimitiveQuantale_of_isPrime_of_exists_isAtom_leftIdeal` (witnessed on
  `TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)` by
  `isPrimeQuantale_and_exists_isAtom_leftIdeal_matrix_rat`).
- Lines 331--335: `IsDivisionQuantale`, `isDivisionQuantale_iff`,
  `IsDivisionQuantale.isUnit_of_ne_bot`, `IsFieldQuantale`, `isFieldQuantale_iff`.
- `\label{exatruthvaluesfield}` (lines 337--339): `instIsFieldQuantaleTruthQuantale`.
- Lines 341--353: `instIsFieldOfCommOfIsStronglyPrimitive`,
  `isFieldQuantale_of_isStronglyPrimitiveQuantale`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08124

universe u v

/-! ### Primitive and Strongly Primitive Quantales -/

/-- A unital quantale `Q : Type u` is *primitive* if it admits a faithful simple `Q`-module
(canonically realized in `Type u`, and equivalent to existence in any universe via
`IsPrimitiveQuantale.of_module`). -/
class IsPrimitiveQuantale (Q : Type u) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : Prop where
  /-- Existence of a faithful simple `Q`-module in `Type u`. -/
  exists_simple_faithful :
    ∃ (M : Type u) (instL : CompleteLattice M) (instAct : MulAction Q M)
      (_ : @IsQuantaleModule Q M _ _ _ instL instAct),
      @IsSimpleQuantaleModule Q M _ _ _ instL instAct ‹_› ∧
        @IsFaithfulQuantaleModule Q M _ _ _ instL instAct ‹_›

/-- A unital quantale `Q : Type u` is *strongly primitive* if it admits a strongly faithful simple
`Q`-module (canonically realized in `Type u`, and equivalent to existence in any universe via
`IsStronglyPrimitiveQuantale.of_module`). -/
class IsStronglyPrimitiveQuantale (Q : Type u) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    Prop where
  /-- Existence of a strongly faithful simple `Q`-module in `Type u`. -/
  exists_simple_stronglyFaithful :
    ∃ (M : Type u) (instL : CompleteLattice M) (instAct : MulAction Q M)
      (_ : @IsQuantaleModule Q M _ _ _ instL instAct),
      @IsSimpleQuantaleModule Q M _ _ _ instL instAct ‹_› ∧
        @IsStronglyFaithfulQuantaleModule Q M _ _ _ instL instAct ‹_›

section PrimitiveIff

variable {Q : Type u} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Unfolding characterization of `IsPrimitiveQuantale Q`. -/
theorem isPrimitiveQuantale_iff :
    IsPrimitiveQuantale Q ↔
      ∃ (M : Type u) (instL : CompleteLattice M) (instAct : MulAction Q M)
        (_ : @IsQuantaleModule Q M _ _ _ instL instAct),
        @IsSimpleQuantaleModule Q M _ _ _ instL instAct ‹_› ∧
          @IsFaithfulQuantaleModule Q M _ _ _ instL instAct ‹_› :=
  ⟨fun h ↦ h.exists_simple_faithful, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsStronglyPrimitiveQuantale Q`. -/
theorem isStronglyPrimitiveQuantale_iff :
    IsStronglyPrimitiveQuantale Q ↔
      ∃ (M : Type u) (instL : CompleteLattice M) (instAct : MulAction Q M)
        (_ : @IsQuantaleModule Q M _ _ _ instL instAct),
        @IsSimpleQuantaleModule Q M _ _ _ instL instAct ‹_› ∧
          @IsStronglyFaithfulQuantaleModule Q M _ _ _ instL instAct ‹_› :=
  ⟨fun h ↦ h.exists_simple_stronglyFaithful, fun h ↦ ⟨h⟩⟩

end PrimitiveIff

/-- Every strongly primitive quantale is primitive. -/
instance instIsPrimitiveOfIsStronglyPrimitive (Q : Type u) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsStronglyPrimitiveQuantale Q] : IsPrimitiveQuantale Q := by
  obtain ⟨M, instL, instAct, instQM, hS, hSF⟩ :=
    ‹IsStronglyPrimitiveQuantale Q›.exists_simple_stronglyFaithful
  exact ⟨M, instL, instAct, instQM, hS,
    @instIsFaithfulOfIsStronglyFaithful Q M _ _ _ instL instAct instQM hSF⟩

private noncomputable def quotEquivSimpleModule {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] [IsSimpleQuantaleModule Q M]
    {m₀ : M} (hm₀ : m₀ ≠ ⊥) :
    Quot (fun a b : Q ↦ a • m₀ = b • m₀) ≃ M :=
  Equiv.ofBijective
    (Quot.lift (fun a : Q ↦ a • m₀) fun _ _ h ↦ h)
    ⟨fun x y ↦ Quot.inductionOn x fun _ ↦ Quot.inductionOn y fun _ hab ↦ Quot.sound hab,
     fun n ↦ let ⟨a, ha⟩ := IsSimpleQuantaleModule.exists_smul_eq (Q := Q) hm₀ n
       ⟨Quot.mk _ a, ha⟩⟩

private def equivOrderIso {N M : Type*} [CompleteLattice M] (e : N ≃ M) :
    let _ : CompleteLattice N := e.completeLattice
    N ≃o M :=
  let _ : CompleteLattice N := e.completeLattice
  { toEquiv := e
    map_rel_iff' := Iff.rfl }

private lemma isQuantaleModule_transfer {Q : Type u} {M : Type v} {N : Type u}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (e : N ≃ M) :
    let _ : CompleteLattice N := e.completeLattice
    let _ : MulAction Q N := e.mulAction Q
    IsQuantaleModule Q N := by
  let _ : CompleteLattice N := e.completeLattice
  let _ : MulAction Q N := e.mulAction Q
  let eo : N ≃o M := equivOrderIso e
  have hsSup : ∀ U : Set N, e (sSup U) = ⨆ x ∈ U, e x := fun U ↦ eo.map_sSup U
  have hiSupQ : ∀ (f : Q → N), e (⨆ i, f i) = ⨆ i, e (f i) := fun f ↦ eo.map_iSup f
  have hiSupN : ∀ (f : N → N), e (⨆ i, f i) = ⨆ i, e (f i) := fun f ↦ eo.map_iSup f
  have hiSupProp : ∀ {P : Prop} (f : P → N), e (⨆ h : P, f h) = ⨆ h : P, e (f h) := fun f ↦
    eo.map_iSup f
  refine
    { sSup_smul := fun S n ↦ ?_
      smul_sSup := fun a T ↦ ?_ }
  · apply e.injective
    rw [Equiv.smul_def, e.apply_symm_apply, IsQuantaleModule.sSup_smul, hiSupQ]
    refine iSup_congr fun a ↦ ?_
    change (⨆ (_ : a ∈ S), a • e n) = e (⨆ (_ : a ∈ S), a • n)
    rw [hiSupProp]
    refine iSup_congr fun _ ↦ ?_
    rw [Equiv.smul_def, e.apply_symm_apply]
  · apply e.injective
    rw [Equiv.smul_def, e.apply_symm_apply, hsSup, smul_iSup]
    change (⨆ m, a • (⨆ (_ : m ∈ T), e m)) = e (⨆ m ∈ T, a • m)
    rw [hiSupN]
    refine iSup_congr fun m ↦ ?_
    rw [smul_iSup]
    change (⨆ (_ : m ∈ T), a • e m) = e (⨆ (_ : m ∈ T), a • m)
    rw [hiSupProp]
    refine iSup_congr fun _ ↦ ?_
    rw [Equiv.smul_def, e.apply_symm_apply]

private def quantaleModuleEquivOfEquiv {Q : Type u} {M : Type v} {N : Type u}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (e : N ≃ M) :
    let _ : CompleteLattice N := e.completeLattice
    let _ : MulAction Q N := e.mulAction Q
    let _ : IsQuantaleModule Q N := isQuantaleModule_transfer e
    QuantaleModuleEquiv Q N M :=
  let _ : CompleteLattice N := e.completeLattice
  let _ : MulAction Q N := e.mulAction Q
  let _ : IsQuantaleModule Q N := isQuantaleModule_transfer e
  { toEquiv := e
    map_rel_iff' := Iff.rfl
    map_smul' := fun a x ↦ e.apply_symm_apply (a • e x) }

@[instance_reducible]
private def punitMulAction (Q : Type u) [Monoid Q] : MulAction Q PUnit.{u + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma punit_isQuantaleModule (Q : Type u) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
    IsQuantaleModule Q PUnit.{u + 1} := by
  let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
  exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

private lemma punit_isSimple (Q : Type u) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
    let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
    IsSimpleQuantaleModule Q PUnit.{u + 1} := by
  let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
  let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
  refine ⟨fun P ↦ Or.inl (QuantaleSubmodule.eq_bot_iff.mpr fun _ _ ↦ Subsingleton.elim _ _)⟩

private lemma punit_isStronglyFaithful_of_subsingleton {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [Subsingleton M] [hSF : IsStronglyFaithfulQuantaleModule Q M] :
    let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
    let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
    IsStronglyFaithfulQuantaleModule Q PUnit.{u + 1} := by
  let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
  let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
  exact ⟨fun _ _ _ ↦ hSF.eq_of_forall_smul_eq fun _ ↦ Subsingleton.elim _ _⟩

private lemma punit_isFaithful_of_subsingleton {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [Subsingleton M] [hF : IsFaithfulQuantaleModule Q M] :
    let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
    let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
    IsFaithfulQuantaleModule Q PUnit.{u + 1} := by
  let _ : MulAction Q PUnit.{u + 1} := punitMulAction Q
  let _ : IsQuantaleModule Q PUnit.{u + 1} := punit_isQuantaleModule Q
  exact ⟨fun _ _ ↦ hF.eq_bot_of_forall_smul_eq_bot fun _ ↦ Subsingleton.elim _ _⟩

/-- Any faithful simple `Q`-module `M : Type v` in an arbitrary universe `v` witnesses that `Q`
is primitive. -/
theorem IsPrimitiveQuantale.of_module (Q : Type u) (M : Type v) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [hS : IsSimpleQuantaleModule Q M] [hF : IsFaithfulQuantaleModule Q M] :
    IsPrimitiveQuantale Q := by
  classical
  rcases subsingleton_or_nontrivial M with _ | _
  · refine ⟨PUnit.{u + 1}, inferInstance, punitMulAction Q, punit_isQuantaleModule Q,
      punit_isSimple Q, punit_isFaithful_of_subsingleton (Q := Q) (M := M)⟩
  · obtain ⟨m₀, hm₀⟩ := exists_ne (⊥ : M)
    let N : Type u := Quot (fun a b : Q ↦ a • m₀ = b • m₀)
    let e : N ≃ M := quotEquivSimpleModule (Q := Q) hm₀
    let instL : CompleteLattice N := e.completeLattice
    let instAct : MulAction Q N := e.mulAction Q
    let instQM : IsQuantaleModule Q N := isQuantaleModule_transfer e
    let φ : QuantaleModuleEquiv Q N M := quantaleModuleEquivOfEquiv e
    exact ⟨N, instL, instAct, instQM,
      (φ.isSimpleQuantaleModule_iff).mpr hS, (φ.isFaithfulQuantaleModule_iff).mpr hF⟩

/-- Any strongly faithful simple `Q`-module `M : Type v` in an arbitrary universe `v` witnesses
that `Q` is strongly primitive. -/
theorem IsStronglyPrimitiveQuantale.of_module (Q : Type u) (M : Type v) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [hS : IsSimpleQuantaleModule Q M] [hSF : IsStronglyFaithfulQuantaleModule Q M] :
    IsStronglyPrimitiveQuantale Q := by
  classical
  rcases subsingleton_or_nontrivial M with _ | _
  · refine ⟨PUnit.{u + 1}, inferInstance, punitMulAction Q, punit_isQuantaleModule Q,
      punit_isSimple Q, punit_isStronglyFaithful_of_subsingleton (Q := Q) (M := M)⟩
  · obtain ⟨m₀, hm₀⟩ := exists_ne (⊥ : M)
    let N : Type u := Quot (fun a b : Q ↦ a • m₀ = b • m₀)
    let e : N ≃ M := quotEquivSimpleModule (Q := Q) hm₀
    let instL : CompleteLattice N := e.completeLattice
    let instAct : MulAction Q N := e.mulAction Q
    let instQM : IsQuantaleModule Q N := isQuantaleModule_transfer e
    let φ : QuantaleModuleEquiv Q N M := quantaleModuleEquivOfEquiv e
    exact ⟨N, instL, instAct, instQM,
      (φ.isSimpleQuantaleModule_iff).mpr hS,
      (φ.isStronglyFaithfulQuantaleModule_iff).mpr hSF⟩

private lemma isQuantaleModule_compEquiv {Q : Type u} {Q' : Type v} {M : Type*}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [Monoid Q'] [CompleteLattice Q'] [IsQuantale Q']
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (e : QuantaleEquiv Q Q') :
    let _ : MulAction Q' M := MulAction.compHom M e.symm.toMulEquiv.toMonoidHom
    IsQuantaleModule Q' M := by
  let _ : MulAction Q' M := MulAction.compHom M e.symm.toMulEquiv.toMonoidHom
  refine
    { sSup_smul := fun S m ↦ ?_
      smul_sSup := fun b T ↦ IsQuantaleModule.smul_sSup (e.symm b) T }
  change e.symm (sSup S) • m = ⨆ b ∈ S, e.symm b • m
  rw [map_sSup e.symm, IsQuantaleModule.sSup_smul, iSup_image]

private lemma isPrimitiveQuantale_of_quantaleEquiv {Q : Type u} {Q' : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [Monoid Q'] [CompleteLattice Q'] [IsQuantale Q']
    (e : QuantaleEquiv Q Q') [IsPrimitiveQuantale Q] : IsPrimitiveQuantale Q' := by
  obtain ⟨M, instL, instAct, instQM, hS, hF⟩ := ‹IsPrimitiveQuantale Q›.exists_simple_faithful
  let _ : CompleteLattice M := instL
  let _ : MulAction Q M := instAct
  let _ : IsQuantaleModule Q M := instQM
  let instAct' : MulAction Q' M := MulAction.compHom M e.symm.toMulEquiv.toMonoidHom
  let instQM' : IsQuantaleModule Q' M := isQuantaleModule_compEquiv e
  have hS' : @IsSimpleQuantaleModule Q' M _ _ _ instL instAct' instQM' := by
    rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
    intro m hm
    refine QuantaleSubmodule.eq_top_iff.mpr fun n ↦ ?_
    obtain ⟨a, ha⟩ :=
      @IsSimpleQuantaleModule.exists_smul_eq Q M _ _ _ instL instAct instQM hS m hm n
    exact mem_cyclicSubmodule_iff.mpr ⟨e a, by
      change e.symm (e a) • m = n
      rwa [e.symm_apply_apply]⟩
  have hF' : @IsFaithfulQuantaleModule Q' M _ _ _ instL instAct' instQM' := by
    refine ⟨fun b hb ↦ ?_⟩
    have hbot : e.symm b = ⊥ :=
      @IsFaithfulQuantaleModule.eq_bot_of_forall_smul_eq_bot Q M _ _ _ instL instAct instQM hF
        (e.symm b) hb
    simpa only [e.apply_symm_apply, map_bot] using congrArg e hbot
  exact @IsPrimitiveQuantale.of_module Q' M _ _ _ instL instAct' instQM' hS' hF'

private lemma isStronglyPrimitiveQuantale_of_quantaleEquiv {Q : Type u} {Q' : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [Monoid Q'] [CompleteLattice Q'] [IsQuantale Q']
    (e : QuantaleEquiv Q Q') [IsStronglyPrimitiveQuantale Q] :
    IsStronglyPrimitiveQuantale Q' := by
  obtain ⟨M, instL, instAct, instQM, hS, hSF⟩ :=
    ‹IsStronglyPrimitiveQuantale Q›.exists_simple_stronglyFaithful
  let _ : CompleteLattice M := instL
  let _ : MulAction Q M := instAct
  let _ : IsQuantaleModule Q M := instQM
  let instAct' : MulAction Q' M := MulAction.compHom M e.symm.toMulEquiv.toMonoidHom
  let instQM' : IsQuantaleModule Q' M := isQuantaleModule_compEquiv e
  have hS' : @IsSimpleQuantaleModule Q' M _ _ _ instL instAct' instQM' := by
    rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
    intro m hm
    refine QuantaleSubmodule.eq_top_iff.mpr fun n ↦ ?_
    obtain ⟨a, ha⟩ :=
      @IsSimpleQuantaleModule.exists_smul_eq Q M _ _ _ instL instAct instQM hS m hm n
    exact mem_cyclicSubmodule_iff.mpr ⟨e a, by
      change e.symm (e a) • m = n
      rwa [e.symm_apply_apply]⟩
  have hSF' : @IsStronglyFaithfulQuantaleModule Q' M _ _ _ instL instAct' instQM' := by
    refine ⟨fun b₁ b₂ hb ↦ ?_⟩
    have heq : e.symm b₁ = e.symm b₂ :=
      @IsStronglyFaithfulQuantaleModule.eq_of_forall_smul_eq Q M _ _ _ instL instAct instQM hSF
        (e.symm b₁) (e.symm b₂) hb
    exact e.symm.injective heq
  exact @IsStronglyPrimitiveQuantale.of_module Q' M _ _ _ instL instAct' instQM' hS' hSF'

/-- Quantale isomorphisms preserve and reflect primitivity. -/
theorem QuantaleEquiv.isPrimitiveQuantale_iff {Q : Type u} {Q' : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [Monoid Q'] [CompleteLattice Q'] [IsQuantale Q']
    (e : QuantaleEquiv Q Q') :
    IsPrimitiveQuantale Q ↔ IsPrimitiveQuantale Q' :=
  ⟨fun _ ↦ isPrimitiveQuantale_of_quantaleEquiv e,
   fun _ ↦ isPrimitiveQuantale_of_quantaleEquiv e.symm⟩

/-- Quantale isomorphisms preserve and reflect strong primitivity. -/
theorem QuantaleEquiv.isStronglyPrimitiveQuantale_iff {Q : Type u} {Q' : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [Monoid Q'] [CompleteLattice Q'] [IsQuantale Q']
    (e : QuantaleEquiv Q Q') :
    IsStronglyPrimitiveQuantale Q ↔ IsStronglyPrimitiveQuantale Q' :=
  ⟨fun _ ↦ isStronglyPrimitiveQuantale_of_quantaleEquiv e,
   fun _ ↦ isStronglyPrimitiveQuantale_of_quantaleEquiv e.symm⟩

/-! ### Submodules over the Quantale of Two-Sided Ideals -/

section SubmoduleQuantaleModule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Canonical scalar action of the quantale `TwoSidedIdeal R` on `Submodule R M` given by
`I • N := I.asIdeal • N`. -/
scoped instance instMulActionTwoSidedIdealSubmodule :
    MulAction (TwoSidedIdeal R) (Submodule R M) where
  smul I N := I.asIdeal • N
  one_smul N := by
    change (1 : TwoSidedIdeal R).asIdeal • N = N
    rw [TwoSidedIdeal.one_eq_top, TwoSidedIdeal.top_asIdeal, Submodule.top_smul]
  mul_smul I J N := by
    change (I * J).asIdeal • N = I.asIdeal • (J.asIdeal • N)
    rw [TwoSidedIdeal.asIdeal_mul, Submodule.mul_smul]

/-- Definitional expansion of the `TwoSidedIdeal R`-action on `Submodule R M`. -/
theorem twoSidedIdeal_smul_def (I : TwoSidedIdeal R) (N : Submodule R M) :
    I • N = I.asIdeal • N := rfl

private lemma asIdeal_sSup (S : Set (TwoSidedIdeal R)) :
    (sSup S).asIdeal = ⨆ I ∈ S, I.asIdeal := by
  refine le_antisymm ?_ (iSup₂_le fun I hI ↦ TwoSidedIdeal.asIdeal.monotone (le_sSup hI))
  let L : Ideal R := ⨆ I : S, I.1.asIdeal
  have hL_eq : L = ⨆ I ∈ S, I.asIdeal := iSup_subtype'' S fun I ↦ I.asIdeal
  have hL_ts : L.IsTwoSided := ⟨fun {a} b ha ↦ by
    refine Submodule.iSup_induction (p := fun I : S ↦ I.1.asIdeal)
      (motive := fun x ↦ x * b ∈ L) ha (fun I x hx ↦ ?_) (by simp) fun x y hx hy ↦ ?_
    · exact Submodule.mem_iSup_of_mem I
        (TwoSidedIdeal.mem_asIdeal.mpr (I.1.mul_mem_right x b (TwoSidedIdeal.mem_asIdeal.mp hx)))
    · rw [add_mul]; exact L.add_mem hx hy⟩
  rw [← hL_eq]
  intro x hx
  have hle : sSup S ≤ L.toTwoSided := sSup_le fun I hI y hy ↦
    Ideal.mem_toTwoSided.mpr (Submodule.mem_iSup_of_mem ⟨I, hI⟩ (TwoSidedIdeal.mem_asIdeal.mpr hy))
  exact Ideal.mem_toTwoSided.mp (hle (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- `Submodule R M` forms a module over the quantale `TwoSidedIdeal R`. -/
instance instIsQuantaleModuleTwoSidedIdealSubmodule :
    IsQuantaleModule (TwoSidedIdeal R) (Submodule R M) where
  sSup_smul S N := by
    rw [twoSidedIdeal_smul_def, asIdeal_sSup, Submodule.iSup_smul]
    refine iSup_congr fun I ↦ ?_
    change (⨆ (_ : I ∈ S), I.asIdeal) • N = ⨆ (_ : I ∈ S), I • N
    rw [Submodule.iSup_smul]
    rfl
  smul_sSup I T := by
    rw [twoSidedIdeal_smul_def, sSup_eq_iSup, Submodule.smul_iSup]
    refine iSup_congr fun N ↦ ?_
    change I.asIdeal • (⨆ (_ : N ∈ T), N) = ⨆ (_ : N ∈ T), I • N
    rw [Submodule.smul_iSup]
    rfl

end SubmoduleQuantaleModule

/-- If `M` is a faithful `R`-module, then `Submodule R M` is a faithful `TwoSidedIdeal R`-module.
-/
instance instIsFaithfulSubmoduleOfFaithfulSMul (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [hF : FaithfulSMul R M] :
    IsFaithfulQuantaleModule (TwoSidedIdeal R) (Submodule R M) where
  eq_bot_of_forall_smul_eq_bot I hI := by
    refine le_bot_iff.mp fun a ha ↦ ?_
    rw [TwoSidedIdeal.mem_bot]
    refine hF.eq_of_smul_eq_smul (m₁ := a) (m₂ := 0) fun m ↦ ?_
    rw [zero_smul]
    have hm : a • m ∈ (I • Submodule.span R {m} : Submodule R M) := by
      rw [twoSidedIdeal_smul_def]
      exact Submodule.smul_mem_smul (TwoSidedIdeal.mem_asIdeal.mpr ha)
        (Submodule.subset_span (Set.mem_singleton m))
    rwa [hI (Submodule.span R {m}), Submodule.mem_bot] at hm

/-- If `M` is a simple `R`-module, then `Submodule R M` is a simple `TwoSidedIdeal R`-module. -/
instance instIsSimpleSubmoduleOfIsSimpleModule (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [hS : IsSimpleModule R M] :
    IsSimpleQuantaleModule (TwoSidedIdeal R) (Submodule R M) := by
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
  intro N hN
  have hN_top : N = ⊤ := (hS.eq_bot_or_eq_top N).resolve_left hN
  subst hN_top
  refine QuantaleSubmodule.eq_top_iff.mpr fun P ↦ ?_
  rcases hS.eq_bot_or_eq_top P with rfl | rfl
  · exact mem_cyclicSubmodule_iff.mpr ⟨⊥, by rw [bot_smul]⟩
  · exact mem_cyclicSubmodule_iff.mpr ⟨⊤, by rw [← TwoSidedIdeal.one_eq_top, one_smul]⟩

section PrimitiveRings

/-- For every left primitive ring `R`, the quantale `TwoSidedIdeal R` is primitive. -/
instance instIsPrimitiveQuantaleTwoSidedIdeal (R : Type u) [Ring R] [IsLeftPrimitiveRing R] :
    IsPrimitiveQuantale (TwoSidedIdeal R) := by
  obtain ⟨M, _, _, hSM, hFM⟩ := ‹IsLeftPrimitiveRing R›.exists_faithful_simple'
  exact IsPrimitiveQuantale.of_module (TwoSidedIdeal R) (Submodule R M)

private lemma isSimpleQuantaleModule_twoSidedIdeal_matrix_rat :
    IsSimpleQuantaleModule (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))
      (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) := by
  have hS_ring : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
  intro I hI
  have hItop : I = ⊤ := (hS_ring.simple.eq_bot_or_eq_top I).resolve_left hI
  subst hItop
  exact QuantaleSubmodule.eq_top_iff.mpr fun J ↦ mem_cyclicSubmodule_iff.mpr
    ⟨J, by change J * ⊤ = J; rw [TwoSidedIdeal.mul_top]⟩

/-- Concrete noncommutative finite-dimensional witness: `TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)`
is nontrivial and strongly primitive (in fact, a two-element quantale with `⊥ ≠ ⊤`). -/
theorem isStronglyPrimitiveQuantale_twoSidedIdeal_matrix_rat :
    Nontrivial (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      IsStronglyPrimitiveQuantale (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨inferInstance, ?_⟩
  have _ := isSimpleQuantaleModule_twoSidedIdeal_matrix_rat
  exact IsStronglyPrimitiveQuantale.of_module
    (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))
    (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))

/-- Infinite-dimensional endomorphism separation: for `R := Module.End ℚ (ℕ →₀ ℚ)`,
`TwoSidedIdeal R` is nontrivial and primitive, `Submodule R (ℕ →₀ ℚ)` is a faithful simple
`TwoSidedIdeal R`-module, yet `Submodule R (ℕ →₀ ℚ)` is not strongly faithful because
`Module.End.finiteRankIdeal ℚ (ℕ →₀ ℚ)` and `⊤` are distinct two-sided ideals acting identically on
`Submodule R (ℕ →₀ ℚ)`. -/
theorem not_isStronglyFaithful_submodule_finsupp_rat :
    Nontrivial (TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ))) ∧
      IsPrimitiveQuantale (TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ))) ∧
      IsSimpleQuantaleModule (TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ)))
        (Submodule (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)) ∧
      IsFaithfulQuantaleModule (TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ)))
        (Submodule (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)) ∧
      ¬ IsStronglyFaithfulQuantaleModule (TwoSidedIdeal (Module.End ℚ (ℕ →₀ ℚ)))
        (Submodule (Module.End ℚ (ℕ →₀ ℚ)) (ℕ →₀ ℚ)) := by
  let V := ℕ →₀ ℚ
  let R := Module.End ℚ V
  let F : TwoSidedIdeal R := Module.End.finiteRankIdeal ℚ V
  obtain ⟨_, hprim, _, hF_top, _⟩ :=
    Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat
  have hV_simp : IsSimpleModule R V := inferInstance
  have hV_faith : FaithfulSMul R V := inferInstance
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hSF ↦ ?_⟩
  apply hF_top
  refine hSF.eq_of_forall_smul_eq (a := F) (b := ⊤) fun P ↦ ?_
  rcases hV_simp.eq_bot_or_eq_top P with rfl | rfl
  · rw [smul_bot, smul_bot]
  · rw [← TwoSidedIdeal.one_eq_top, one_smul, twoSidedIdeal_smul_def]
    refine top_unique fun v _ ↦ ?_
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · have hmem : v ∉ (⊥ : Submodule ℚ V) := by simp [hv]
      obtain ⟨lf, _, hlv⟩ := LinearMap.exists_extend_of_notMem
        (0 : (⊥ : Submodule ℚ V) →ₗ[ℚ] ℚ) hmem (1 : ℚ)
      let p : R := (LinearMap.toSpanSingleton ℚ V v).comp lf
      have hp_mem : p ∈ F.asIdeal := by
        rw [TwoSidedIdeal.mem_asIdeal, Module.End.mem_finiteRankIdeal_iff]
        have hle : LinearMap.range p ≤ ℚ ∙ v :=
          (LinearMap.range_comp_le_range lf (LinearMap.toSpanSingleton ℚ V v)).trans
            (by rw [LinearMap.span_singleton_eq_range])
        exact Module.Finite.of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle)
      have hpv : p • v = v := by
        change p v = v
        dsimp [p]
        rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hlv, one_smul]
      exact hpv ▸ Submodule.smul_mem_smul hp_mem trivial

end PrimitiveRings

/-! ### Prime Quantales and Minimal Left Ideals -/

/-- A unital quantale `Q` is *prime* if whenever `a * c * b = ⊥` for all `c : Q`, either `a = ⊥`
or `b = ⊥`. -/
class IsPrimeQuantale (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : Prop where
  /-- Primeness condition in terms of triple products `a * c * b`. -/
  eq_bot_or_eq_bot_of_forall_mul_eq_bot :
    ∀ ⦃a b : Q⦄, (∀ c : Q, a * c * b = ⊥) → a = ⊥ ∨ b = ⊥

section PrimeQuantaleIff

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Unfolding characterization of `IsPrimeQuantale Q`. -/
theorem isPrimeQuantale_iff :
    IsPrimeQuantale Q ↔ ∀ ⦃a b : Q⦄, (∀ c : Q, a * c * b = ⊥) → a = ⊥ ∨ b = ⊥ :=
  ⟨fun h ↦ h.eq_bot_or_eq_bot_of_forall_mul_eq_bot, fun h ↦ ⟨h⟩⟩

end PrimeQuantaleIff

/-- Every primitive quantale is prime. -/
theorem isPrimeQuantale_of_isPrimitiveQuantale (Q : Type u) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsPrimitiveQuantale Q] : IsPrimeQuantale Q := by
  obtain ⟨M, instL, instAct, instQM, hS, hF⟩ := ‹IsPrimitiveQuantale Q›.exists_simple_faithful
  let _ : CompleteLattice M := instL
  let _ : MulAction Q M := instAct
  let _ : IsQuantaleModule Q M := instQM
  refine ⟨fun a b hab ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have hm_ex : ∃ m : M, a • m ≠ ⊥ := by
    by_contra! hm
    exact ha (@IsFaithfulQuantaleModule.eq_bot_of_forall_smul_eq_bot Q M _ _ _ instL instAct instQM
      hF a hm)
  have hn_ex : ∃ n : M, b • n ≠ ⊥ := by
    by_contra! hn
    exact hb (@IsFaithfulQuantaleModule.eq_bot_of_forall_smul_eq_bot Q M _ _ _ instL instAct instQM
      hF b hn)
  obtain ⟨m, hm⟩ := hm_ex
  obtain ⟨n, hn⟩ := hn_ex
  obtain ⟨c, hc⟩ :=
    @IsSimpleQuantaleModule.exists_smul_eq Q M _ _ _ instL instAct instQM hS (b • n) hn m
  have hcontra : (a * c * b) • n ≠ ⊥ := by
    rwa [mul_assoc, mul_smul, mul_smul, hc]
  rw [hab c, bot_smul] at hcontra
  exact hcontra rfl

/-- Every primitive quantale is prime. -/
instance instIsPrimeOfIsPrimitive (Q : Type u) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsPrimitiveQuantale Q] : IsPrimeQuantale Q :=
  isPrimeQuantale_of_isPrimitiveQuantale Q

/-- A *left ideal* of a unital quantale `Q` is a submodule of `Q` viewed as a left `Q`-module. -/
abbrev LeftIdeal (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : Type _ :=
  QuantaleSubmodule Q Q

/-- Scalar multiplication on `Q` as a left `Q`-module coincides with multiplication. -/
lemma leftIdeal_smul_eq_mul {Q : Type*} [Monoid Q] (a x : Q) : (a • x : Q) = a * x := rfl

section LeftIdealTheory

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Characterization of a subset `S ⊆ Q` being a left ideal of `Q`: `S` is closed under
arbitrary joins and left multiplication by elements of `Q`. -/
theorem isLeftIdeal_iff_sSup_and_mul (S : Set Q) :
    (∃ I : LeftIdeal Q, (I : Set Q) = S) ↔
      (∀ T : Set Q, T ⊆ S → sSup T ∈ S) ∧ (∀ a : Q, ∀ x ∈ S, a * x ∈ S) := by
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨fun T hT ↦ ?_, fun a x hx ↦ ?_⟩,
    fun ⟨hSup, hMul⟩ ↦ ⟨⟨S, @hSup, @hMul⟩, rfl⟩⟩
  · rw [← hI] at hT ⊢; exact I.sSup_mem hT
  · rw [← hI] at hx ⊢; exact I.smul_mem a hx

/-- Every minimal (atomic) left ideal of a unital quantale `Q` is a simple `Q`-module. -/
theorem isSimpleQuantaleModule_of_isAtom_leftIdeal {I : LeftIdeal Q} (hI : IsAtom I) :
    IsSimpleQuantaleModule Q I := by
  refine ⟨fun P ↦ ?_⟩
  let P' : LeftIdeal Q :=
    { carrier := Subtype.val '' (P : Set I)
      sSup_mem' := fun {S} hS ↦ by
        let T : Set I := Subtype.val ⁻¹' S
        have hTP : T ⊆ P := fun x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := hS hx
          exact (Subtype.val_injective hyx) ▸ hy
        have himg : Subtype.val '' T = S := Set.image_preimage_eq_iff.mpr fun x hx ↦ by
          obtain ⟨y, _, rfl⟩ := hS hx; exact ⟨y, rfl⟩
        refine ⟨sSup T, P.sSup_mem hTP, ?_⟩
        rw [QuantaleSubmodule.coe_sSup, himg]
      smul_mem' := fun a {x} hx ↦ by
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨a • y, P.smul_mem a hy, rfl⟩ }
  have hP'_le : P' ≤ I := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  rcases hI.le_iff.mp hP'_le with hbot | htop
  · refine Or.inl (QuantaleSubmodule.eq_bot_iff.mpr fun y hy ↦ Subtype.ext ?_)
    have hy0 : (y : Q) ∈ (⊥ : LeftIdeal Q) := hbot ▸ ⟨y, hy, rfl⟩
    exact QuantaleSubmodule.mem_bot.mp hy0
  · refine Or.inr (QuantaleSubmodule.eq_top_iff.mpr fun y ↦ ?_)
    have hy_mem : (y : Q) ∈ P' := htop.symm ▸ y.2
    obtain ⟨z, hz, hzy⟩ := hy_mem
    exact (Subtype.ext hzy) ▸ hz

/-- In a prime quantale `Q`, every minimal (atomic) left ideal is a faithful `Q`-module. -/
theorem isFaithfulQuantaleModule_of_isPrime_of_isAtom_leftIdeal [hP : IsPrimeQuantale Q]
    {I : LeftIdeal Q} (hI : IsAtom I) : IsFaithfulQuantaleModule Q I := by
  refine ⟨fun a ha ↦ ?_⟩
  have hI_ne : I ≠ ⊥ := hI.ne_bot
  obtain ⟨lam, hlam_mem, hlam_ne⟩ : ∃ x ∈ I, x ≠ ⊥ := by
    by_contra! hall
    exact hI_ne (QuantaleSubmodule.eq_bot_iff.mpr hall)
  have hmul : ∀ c : Q, a * c * lam = ⊥ := fun c ↦ by
    have hcl : c * lam ∈ I := I.smul_mem c hlam_mem
    have hact := ha ⟨c * lam, hcl⟩
    rw [← Subtype.val_inj, QuantaleSubmodule.coe_bot] at hact
    simpa only [QuantaleSubmodule.coe_smul, leftIdeal_smul_eq_mul, mul_assoc] using hact
  exact (hP.eq_bot_or_eq_bot_of_forall_mul_eq_bot hmul).resolve_right hlam_ne

end LeftIdealTheory

/-- Every prime quantale admitting a minimal left ideal is primitive. -/
theorem isPrimitiveQuantale_of_isPrime_of_exists_isAtom_leftIdeal (Q : Type u) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsPrimeQuantale Q]
    (h : ∃ I : LeftIdeal Q, IsAtom I) : IsPrimitiveQuantale Q := by
  obtain ⟨I, hI⟩ := h
  have _ : IsSimpleQuantaleModule Q I := isSimpleQuantaleModule_of_isAtom_leftIdeal hI
  have _ : IsFaithfulQuantaleModule Q I :=
    isFaithfulQuantaleModule_of_isPrime_of_isAtom_leftIdeal hI
  exact IsPrimitiveQuantale.of_module Q I

/-- Non-vacuity witness on a noncommutative simple ring:
`TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)` is nontrivial, prime, and admits an atomic left ideal
(`⊤ : LeftIdeal _`), witnessing the hypotheses of
`isPrimitiveQuantale_of_isPrime_of_exists_isAtom_leftIdeal`. -/
theorem isPrimeQuantale_and_exists_isAtom_leftIdeal_matrix_rat :
    Nontrivial (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      IsPrimeQuantale (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      ∃ I : LeftIdeal (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)), IsAtom I := by
  refine ⟨inferInstance, inferInstance, ⊤, ⟨fun hbot ↦ ?_, fun P hP ↦ ?_⟩⟩
  · exact one_ne_bot (Q := TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))
      (QuantaleSubmodule.mem_bot.mp (hbot ▸ QuantaleSubmodule.mem_top (1 : _)))
  · exact (isSimpleQuantaleModule_twoSidedIdeal_matrix_rat.eq_bot_or_eq_top P).resolve_right
      hP.ne

/-! ### Division Quantales, Field Quantales, and Commutative Collapse -/

/-- A unital quantale `Q` is a *division quantale* if every element `a ≠ ⊥` has a two-sided
multiplicative inverse. -/
class IsDivisionQuantale (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : Prop where
  /-- Every nonzero element `a ≠ ⊥` admits a two-sided inverse `b`. -/
  exists_inv_of_ne_bot : ∀ ⦃a : Q⦄, a ≠ ⊥ → ∃ b : Q, a * b = 1 ∧ b * a = 1

/-- A *field quantale* is a commutative division quantale. -/
class IsFieldQuantale (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] : Prop
    extends IsDivisionQuantale Q

section DivisionAndField

/-- Unfolding characterization of `IsDivisionQuantale Q`. -/
theorem isDivisionQuantale_iff (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    IsDivisionQuantale Q ↔ ∀ ⦃a : Q⦄, a ≠ ⊥ → ∃ b : Q, a * b = 1 ∧ b * a = 1 :=
  ⟨fun h ↦ h.exists_inv_of_ne_bot, fun h ↦ ⟨h⟩⟩

/-- In a division quantale, every element `a ≠ ⊥` is a multiplicative unit. -/
theorem IsDivisionQuantale.isUnit_of_ne_bot {Q : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsDivisionQuantale Q] {a : Q} (ha : a ≠ ⊥) : IsUnit a := by
  obtain ⟨b, hab, hba⟩ := IsDivisionQuantale.exists_inv_of_ne_bot ha
  exact ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- Unfolding characterization of `IsFieldQuantale Q`. -/
theorem isFieldQuantale_iff (Q : Type*) [CommMonoid Q] [CompleteLattice Q] [IsQuantale Q] :
    IsFieldQuantale Q ↔ IsDivisionQuantale Q :=
  ⟨fun h ↦ h.toIsDivisionQuantale, fun _ ↦ ⟨⟩⟩

/-- The truth-value quantale `TruthQuantale = {⊥, ⊤}` is a field quantale (hence a division
quantale). -/
instance instIsFieldQuantaleTruthQuantale : IsFieldQuantale TruthQuantale where
  exists_inv_of_ne_bot q hq := by
    rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · exact absurd rfl hq
    · refine ⟨⊤, ?_, ?_⟩
      · rw [← truthQuantale_one_eq_top, mul_one]
      · rw [← truthQuantale_one_eq_top, mul_one]

/-- Every commutative strongly primitive quantale is a field quantale. -/
theorem isFieldQuantale_of_isStronglyPrimitiveQuantale (Q : Type u) [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsStronglyPrimitiveQuantale Q] : IsFieldQuantale Q := by
  by_cases hQ : Nontrivial Q
  · obtain ⟨M, instL, instAct, instQM, hS, hSF⟩ :=
      ‹IsStronglyPrimitiveQuantale Q›.exists_simple_stronglyFaithful
    let _ : CompleteLattice M := instL
    let _ : MulAction Q M := instAct
    let _ : IsQuantaleModule Q M := instQM
    have _ : IsFaithfulQuantaleModule Q M :=
      @instIsFaithfulOfIsStronglyFaithful Q M _ _ _ instL instAct instQM hSF
    have hM : Nontrivial M := @IsFaithfulQuantaleModule.nontrivial Q M _ _ _ instL instAct _ hQ _
    obtain ⟨m, hm⟩ := exists_ne (⊥ : M)
    have hcancel : ∀ ⦃a b : Q⦄, a • m = b • m → a = b := by
      intro a b hab
      refine @IsStronglyFaithfulQuantaleModule.eq_of_forall_smul_eq Q M _ _ _ instL instAct instQM
        hSF a b fun n ↦ ?_
      obtain ⟨c, rfl⟩ :=
        @IsSimpleQuantaleModule.exists_smul_eq Q M _ _ _ instL instAct instQM hS m hm n
      calc a • (c • m)
        _ = (a * c) • m := (mul_smul a c m).symm
        _ = (c * a) • m := by rw [mul_comm]
        _ = c • (a • m) := mul_smul c a m
        _ = c • (b • m) := by rw [hab]
        _ = (c * b) • m := (mul_smul c b m).symm
        _ = (b * c) • m := by rw [mul_comm]
        _ = b • (c • m) := mul_smul b c m
    refine { exists_inv_of_ne_bot := fun a ha ↦ ?_ }
    have ham : a • m ≠ ⊥ := fun h ↦ ha (hcancel (by rw [h, bot_smul]))
    obtain ⟨d, hd⟩ :=
      @IsSimpleQuantaleModule.exists_smul_eq Q M _ _ _ instL instAct instQM hS (a • m) ham m
    have hda : d * a = 1 := hcancel (by rw [mul_smul, hd, one_smul])
    exact ⟨d, by rwa [mul_comm], hda⟩
  · rw [not_nontrivial_iff_subsingleton] at hQ
    exact { exists_inv_of_ne_bot := fun a ha ↦ absurd (Subsingleton.elim a ⊥) ha }

/-- Every commutative strongly primitive quantale is a field quantale. -/
instance instIsFieldOfCommOfIsStronglyPrimitive (Q : Type u) [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsStronglyPrimitiveQuantale Q] : IsFieldQuantale Q :=
  isFieldQuantale_of_isStronglyPrimitiveQuantale Q

end DivisionAndField

end Papers.arxiv_2506_08124
