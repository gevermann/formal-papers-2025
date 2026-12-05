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

public import Papers.arxiv_2503_10816.Subclassical
public import Papers.arxiv_2503_10816.Identities

/-!
# Orthodistributivity of Sugihara Variants and Unital-Band Subvarieties

This module formalizes Proposition 4.4 on the orthodistributivity and one-sided distributivity of
the unit-fixing three-element i-ubands (`C3s`, `L3s`, `R3s`) together with the equational
subvarieties `uBandCloseds`, `lbCloseds`, `rbCloseds`, `regBandCloseds`, `c3sCloseds`, `l3sCloseds`,
and `r3sCloseds`, the join identity `lbCloseds ⊔ rbCloseds = regBandCloseds`, and the single-
generator characterizations `SL = V(C3)`, `LB = V(L3)`, and `RB = V(R3)` from `arXiv:2503.10816`
(*On the structure and theory of McCarthy algebras*).

## Main declarations

- **Orthodistributivity and distributivity on `C3s`, `L3s`, `R3s`**:
  `instIsLeftOrthodistributiveC3s`, `instIsRightOrthodistributiveC3s`, `isOrthodistributive_c3s`,
  `not_isLeftDistributiveIUband_c3s`, `not_isRightDistributiveIUband_c3s`,
  `instIsLeftDistributiveIUbandL3s`, `instIsLeftOrthodistributiveL3s`,
  `instIsRightOrthodistributiveL3s`, `isOrthodistributive_l3s`, `not_isRightDistributiveIUband_l3s`,
  `instIsRightDistributiveIUbandR3s`, `instIsLeftOrthodistributiveR3s`,
  `instIsRightOrthodistributiveR3s`, `isOrthodistributive_r3s`, `not_isLeftDistributiveIUband_r3s`.
- **Unital-band and Sugihara-variant subvarieties**:
  `uBandCloseds`, `lbCloseds`, `rbCloseds`, `regBandCloseds`, `c3sCloseds`, `l3sCloseds`,
  `r3sCloseds`, `forall_mul_typo_regBand_iff_isRightRegularSemigroup`,
  `not_l3_satisfies_typo_regBand`, `lbCloseds_sup_rbCloseds_le_regBandCloseds`,
  `lbCloseds_sup_rbCloseds_eq_regBandCloseds`, `slCloseds_eq_models_slFinEquations`,
  `slCloseds_eq_iUbandVarGen_c3`, `lbCloseds_eq_iUbandVarGen_l3`, `R3.equivMulOppositeL3`,
  `R3s.equivMulOppositeL3s`, `rbCloseds_eq_iUbandVarGen_r3`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:sIDENS}` (ll. 715–718): `isOrthodistributive_c3s`, `isOrthodistributive_l3s`,
  `isOrthodistributive_r3s`, `instIsLeftDistributiveIUbandL3s`, `instIsRightDistributiveIUbandR3s`,
  `not_isLeftDistributiveIUband_c3s`, `not_isRightDistributiveIUband_c3s`,
  `not_isRightDistributiveIUband_l3s`, `not_isLeftDistributiveIUband_r3s`.
- `\label{sec: subvarieties}`, `\label{t:ubands}` (ll. 2960–2974): `uBandCloseds`, `lbCloseds`,
  `rbCloseds`, `regBandCloseds`, `c3sCloseds`, `l3sCloseds`, `r3sCloseds`,
  `lbCloseds_sup_rbCloseds_eq_regBandCloseds`, `slCloseds_eq_iUbandVarGen_c3`,
  `lbCloseds_eq_iUbandVarGen_l3`, `rbCloseds_eq_iUbandVarGen_r3`.

## Source notes

- Line 2964 writes `zxzyz ≈ xzyz` for regular unital bands; on unital bands `zxzyz ≈ xzyz` reduces
  at `y = 1` to right-regularity `zxz ≈ xz` and fails in `L3` (`not_l3_satisfies_typo_regBand`,
  `forall_mul_typo_regBand_iff_isRightRegularSemigroup`), whereas standard regularity
  `zxzyz ≈ zxyz` (`regBandFinEquation`) satisfies `lbCloseds ⊔ rbCloseds = regBandCloseds`.
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: Orthodistributivity and Distributivity of `C3s`, `L3s`, and `R3s` -/

/-- `C3s` is left-orthodistributive (`x * (y + yᶜ) = x * y + x * yᶜ`). -/
instance instIsLeftOrthodistributiveC3s : IsLeftOrthodistributive C3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `C3s` is right-orthodistributive (`(x + xᶜ) * y = x * y + xᶜ * y`). -/
instance instIsRightOrthodistributiveC3s : IsRightOrthodistributive C3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `C3s` is two-sided orthodistributive. -/
theorem isOrthodistributive_c3s : IsOrthodistributive C3s := ⟨inferInstance, inferInstance⟩

/-- `C3s` fails left-distributivity (`a * (e + b) = b ≠ a = a * e + a * b`). -/
theorem not_isLeftDistributiveIUband_c3s : ¬ IsLeftDistributiveIUband C3s :=
  fun h ↦ absurd (@IsLeftDistributiveIUband.mul_add C3s _ h .a .e .b) (by decide)

/-- `C3s` fails right-distributivity (`(e + b) * a = b ≠ a = e * a + b * a`). -/
theorem not_isRightDistributiveIUband_c3s : ¬ IsRightDistributiveIUband C3s :=
  fun h ↦ absurd (@IsRightDistributiveIUband.add_mul C3s _ h .e .b .a) (by decide)

/-- `L3s` is left-distributive (`x * (y + z) = x * y + x * z`). -/
instance instIsLeftDistributiveIUbandL3s : IsLeftDistributiveIUband L3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `L3s` is left-orthodistributive. -/
instance instIsLeftOrthodistributiveL3s : IsLeftOrthodistributive L3s := inferInstance

/-- `L3s` is right-orthodistributive (`(x + xᶜ) * y = x * y + xᶜ * y`). -/
instance instIsRightOrthodistributiveL3s : IsRightOrthodistributive L3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `L3s` is two-sided orthodistributive. -/
theorem isOrthodistributive_l3s : IsOrthodistributive L3s := ⟨inferInstance, inferInstance⟩

/-- `L3s` fails right-distributivity (`(e + b) * a = b ≠ a = e * a + b * a`). -/
theorem not_isRightDistributiveIUband_l3s : ¬ IsRightDistributiveIUband L3s :=
  fun h ↦ absurd (@IsRightDistributiveIUband.add_mul L3s _ h .e .b .a) (by decide)

/-- `R3s` is right-distributive (`(x + y) * z = x * z + y * z`). -/
instance instIsRightDistributiveIUbandR3s : IsRightDistributiveIUband R3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `R3s` is left-orthodistributive (`x * (y + yᶜ) = x * y + x * yᶜ`). -/
instance instIsLeftOrthodistributiveR3s : IsLeftOrthodistributive R3s :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩

/-- `R3s` is right-orthodistributive. -/
instance instIsRightOrthodistributiveR3s : IsRightOrthodistributive R3s := inferInstance

/-- `R3s` is two-sided orthodistributive. -/
theorem isOrthodistributive_r3s : IsOrthodistributive R3s := ⟨inferInstance, inferInstance⟩

/-- `R3s` fails left-distributivity (`a * (b + e) = b ≠ a = a * b + a * e`). -/
theorem not_isLeftDistributiveIUband_r3s : ¬ IsLeftDistributiveIUband R3s :=
  fun h ↦ absurd (@IsLeftDistributiveIUband.mul_add R3s _ h .a .b .e) (by decide)

/-! ### Section 2: Variety-Generation Helpers, Band Equations, and Subvarieties -/

/-- Term realization commutes with any `iUbandLang`-homomorphism. -/
theorem realize_comp_hom {A B : Type*} [iUbandLang.Structure A] [iUbandLang.Structure B]
    (f : A →[iUbandLang] B) {α : Type*} (u : iUbandLang.Term α) (v : α → A) :
    u.realize (f ∘ v) = f (u.realize v) := by
  induction u with
  | var _ => rfl
  | func sym ts ih =>
    simp only [Term.realize_func]
    rw [show (fun i ↦ (ts i).realize (f ∘ v)) = f ∘ fun i ↦ (ts i).realize v from funext ih]
    exact (f.map_fun' sym _).symm

/-- If an algebra `A` embeds into a member `M ∈ V` of an `HSP`-closed variety `V`, then
`iUbandVarGen A ≤ V`. -/
theorem iUbandVarGen_le_of_embedding_mem
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} {A : Type u} [iUbandLang.Structure A]
    {M : Type w} [str : iUbandLang.Structure M]
    (hM : Bundled.mk M str ∈ (V : Set _)) (emb : A ↪[iUbandLang] M) :
    iUbandVarGen.{u, w} A ≤ V := by
  have hV : (V : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEquationalTheory (V : Set _)) := by
    rw [modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, w}]; exact V.2.symm
  intro B hB
  rw [hV, mem_modelsFinEquations_iff]
  intro e he
  have hMe : iUbandLang.SatisfiesEquation M e.2.1 e.2.2 :=
    (mem_finEquationalTheory_iff.mp he) (Bundled.mk M str) hM
  exact hB e (finEqTheory_subset_of_embedding emb hMe)

/-- If an algebra `A` is a surjective homomorphic image of a member `M ∈ V` of an `HSP`-closed
variety `V`, then `iUbandVarGen A ≤ V`. -/
theorem iUbandVarGen_le_of_surjective_mem
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} {A : Type u} [iUbandLang.Structure A]
    {M : Type w} [str : iUbandLang.Structure M]
    (hM : Bundled.mk M str ∈ (V : Set _)) (f : M →[iUbandLang] A) (hf : Function.Surjective f) :
    iUbandVarGen.{u, w} A ≤ V := by
  have hV : (V : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEquationalTheory (V : Set _)) := by
    rw [modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, w}]; exact V.2.symm
  intro B hB
  rw [hV, mem_modelsFinEquations_iff]
  intro e he
  have hMe : iUbandLang.SatisfiesEquation M e.2.1 e.2.2 :=
    (mem_finEquationalTheory_iff.mp he) (Bundled.mk M str) hM
  exact hB e (finEqTheory_subset_of_surjective f hf hMe)

/-- The bundled `ULift.{w} A` (with `instStructureIMonoid`) lies in
`iUbandVarGen.{u, max u w} A`. -/
theorem bundled_ulift_mem_iUbandVarGen (A : Type u) [IUband A] :
    Bundled.of (c := iUbandLang.Structure) (ULift.{w} A) ∈
      (iUbandVarGen.{u, max u w} A : Set _) := by
  rw [bundled_mem_iUbandVarGen_iff]
  intro e he
  exact (Language.Equiv.ulift iUbandLang A).satisfiesEquation_iff.mpr he

/-- Unpack an `IUband M` instance whose `instStructureIMonoid` equals a given `str`. -/
theorem mem_iUbandVariety_mk {M : Type w} {str : iUbandLang.Structure M}
    (h : Bundled.mk M str ∈ iUbandVariety.{w}) :
    ∃ inst : IUband M, @instStructureIMonoid M inst.toIMonoid = str :=
  mem_iUbandVariety_iff.mp h

private lemma fin3_at_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma fin3_at_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma fin3_at_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- Finitary `iUbandLang` equation `x₀ ≈ x₀ᶜ` defining trivial involution (`uBand`). -/
@[expose] def complSelfFinEquation : iUbandLang.FinEquation := ⟨1, .var 0, complTerm (.var 0)⟩
theorem complSelfFinEquation_def : complSelfFinEquation = ⟨1, .var 0, complTerm (.var 0)⟩ := rfl

/-- Finitary `iUbandLang` equation `x₀ * x₁ ≈ x₁ * x₀` for multiplicative commutativity. -/
@[expose] def mulCommFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩
theorem mulCommFinEquation_def :
    mulCommFinEquation = ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ := rfl

/-- Finitary `iUbandLang` equation `(x₀ * x₁) * x₀ ≈ x₀ * x₁` for left-regularity. -/
@[expose] def leftRegFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 0) (.var 1)⟩
theorem leftRegFinEquation_def :
    leftRegFinEquation =
      ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 0) (.var 1)⟩ := rfl

/-- Finitary `iUbandLang` equation `(x₀ * x₁) * x₀ ≈ x₁ * x₀` for right-regularity. -/
@[expose] def rightRegFinEquation : iUbandLang.FinEquation :=
  ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 1) (.var 0)⟩
theorem rightRegFinEquation_def :
    rightRegFinEquation =
      ⟨2, mulTerm (mulTerm (.var 0) (.var 1)) (.var 0), mulTerm (.var 1) (.var 0)⟩ := rfl

/-- Finitary `iUbandLang` equation `(((x₂ * x₀) * x₂) * x₁) * x₂ ≈ ((x₂ * x₀) * x₁) * x₂`
(`z * x * z * y * z ≈ z * x * y * z`) for regular bands. -/
@[expose] def regBandFinEquation : iUbandLang.FinEquation :=
  ⟨3, mulTerm (mulTerm (mulTerm (mulTerm (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 2),
    mulTerm (mulTerm (mulTerm (.var 2) (.var 0)) (.var 1)) (.var 2)⟩
theorem regBandFinEquation_def :
    regBandFinEquation =
      ⟨3, mulTerm (mulTerm (mulTerm (mulTerm (.var 2) (.var 0)) (.var 2)) (.var 1)) (.var 2),
        mulTerm (mulTerm (mulTerm (.var 2) (.var 0)) (.var 1)) (.var 2)⟩ := rfl

section EquationBridges
variable {M : Type*} [IMonoid M] [iUbandLang.Structure M] [CompatibleIMonoidStructure M]

theorem satisfiesEquation_complSelf_iff :
    iUbandLang.SatisfiesEquation M complSelfFinEquation.2.1 complSelfFinEquation.2.2 ↔
      ∀ x : M, x = xᶜ := by
  rw [complSelfFinEquation_def, satisfiesEquation_iff]
  refine ⟨fun h x ↦ ?_, fun h v ↦ by simp only [realize_complTerm, Term.realize_var, ← h (v 0)]⟩
  simpa only [realize_complTerm, Term.realize_var, Matrix.cons_val_zero] using h ![x]

theorem satisfiesEquation_mulComm_iff :
    iUbandLang.SatisfiesEquation M mulCommFinEquation.2.1 mulCommFinEquation.2.2 ↔
      ∀ x y : M, x * y = y * x := by
  rw [mulCommFinEquation_def, satisfiesEquation_iff]
  refine ⟨fun h x y ↦ ?_, fun h v ↦ by simp only [realize_mulTerm, Term.realize_var, h]⟩
  simpa only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using h ![x, y]

theorem satisfiesEquation_leftReg_iff :
    iUbandLang.SatisfiesEquation M leftRegFinEquation.2.1 leftRegFinEquation.2.2 ↔
      IsLeftRegularSemigroup M := by
  rw [leftRegFinEquation_def, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, Term.realize_var, IsLeftRegularSemigroup.mul_mul_self]⟩
  simpa only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using h ![x, y]

theorem satisfiesEquation_rightReg_iff :
    iUbandLang.SatisfiesEquation M rightRegFinEquation.2.1 rightRegFinEquation.2.2 ↔
      IsRightRegularSemigroup M := by
  rw [rightRegFinEquation_def, satisfiesEquation_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ v ↦ by
    simp only [realize_mulTerm, Term.realize_var, IsRightRegularSemigroup.mul_mul_self_right]⟩
  simpa only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] using h ![x, y]

theorem satisfiesEquation_regBand_iff :
    iUbandLang.SatisfiesEquation M regBandFinEquation.2.1 regBandFinEquation.2.2 ↔
      ∀ x y z : M, z * x * z * y * z = z * x * y * z := by
  rw [regBandFinEquation_def, satisfiesEquation_iff]
  refine ⟨fun h x y z ↦ ?_, fun h v ↦ by simp only [realize_mulTerm, Term.realize_var, h]⟩
  simpa only [realize_mulTerm, Term.realize_var, fin3_at_0, fin3_at_1, fin3_at_2] using
    h ![x, y, z]
end EquationBridges

/-- Finite equational basis `iUbandFinEquations ∪ {x ≈ xᶜ}` for unital bands as i-ubands. -/
@[expose] def uBandFinEquations : Set iUbandLang.FinEquation :=
  insert complSelfFinEquation iUbandFinEquations
theorem uBandFinEquations_def :
    uBandFinEquations = insert complSelfFinEquation iUbandFinEquations := rfl

/-- Finite equational basis `uBandFinEquations ∪ {x * y ≈ y * x}` for bounded semilattices. -/
@[expose] def slFinEquations : Set iUbandLang.FinEquation :=
  insert mulCommFinEquation uBandFinEquations
theorem slFinEquations_def : slFinEquations = insert mulCommFinEquation uBandFinEquations := rfl

/-- Finite equational basis `uBandFinEquations ∪ {x * y * x ≈ x * y}` for left-regular unital
bands. -/
@[expose] def lbFinEquations : Set iUbandLang.FinEquation :=
  insert leftRegFinEquation uBandFinEquations
theorem lbFinEquations_def : lbFinEquations = insert leftRegFinEquation uBandFinEquations := rfl

/-- Finite equational basis `uBandFinEquations ∪ {x * y * x ≈ y * x}` for right-regular unital
bands. -/
@[expose] def rbFinEquations : Set iUbandLang.FinEquation :=
  insert rightRegFinEquation uBandFinEquations
theorem rbFinEquations_def : rbFinEquations = insert rightRegFinEquation uBandFinEquations := rfl

/-- Finite equational basis `uBandFinEquations ∪ {z * x * z * y * z ≈ z * x * y * z}` for regular
unital bands. -/
@[expose] def regBandFinEquations : Set iUbandLang.FinEquation :=
  insert regBandFinEquation uBandFinEquations
theorem regBandFinEquations_def :
    regBandFinEquations = insert regBandFinEquation uBandFinEquations := rfl

/-- The subvariety `uBand` of i-ubands satisfying `x ≈ xᶜ` in universe `w`. -/
@[expose] def uBandCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations uBandFinEquations, classHSP_modelsFinEquations uBandFinEquations⟩
theorem uBandCloseds_def :
    (uBandCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations uBandFinEquations := rfl

/-- The subvariety `LB` of left-regular unital bands in universe `w`. -/
@[expose] def lbCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations lbFinEquations, classHSP_modelsFinEquations lbFinEquations⟩
theorem lbCloseds_def :
    (lbCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations lbFinEquations := rfl

/-- The subvariety `RB` of right-regular unital bands in universe `w`. -/
@[expose] def rbCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations rbFinEquations, classHSP_modelsFinEquations rbFinEquations⟩
theorem rbCloseds_def :
    (rbCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations rbFinEquations := rfl

/-- The subvariety of regular unital bands (`z * x * z * y * z ≈ z * x * y * z`) in universe `w`. -/
@[expose] def regBandCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations regBandFinEquations,
    classHSP_modelsFinEquations regBandFinEquations⟩
theorem regBandCloseds_def :
    (regBandCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations regBandFinEquations := rfl

/-- The variety `V(C3s)` generated by the 3-element odd Sugihara i-uband `C3s`. -/
@[expose] def c3sCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen C3s
theorem c3sCloseds_def : c3sCloseds.{w} = iUbandVarGen.{0, w} C3s := rfl

/-- The variety `V(L3s)` generated by the 3-element left-regular i-uband `L3s`. -/
@[expose] def l3sCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen L3s
theorem l3sCloseds_def : l3sCloseds.{w} = iUbandVarGen.{0, w} L3s := rfl

/-- The variety `V(R3s)` generated by the 3-element right-regular i-uband `R3s`. -/
@[expose] def r3sCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen R3s
theorem r3sCloseds_def : r3sCloseds.{w} = iUbandVarGen.{0, w} R3s := rfl

/-- `uBandCloseds` is a subvariety of `iUbandCloseds`. -/
theorem uBandCloseds_le_iUbandCloseds : uBandCloseds.{w} ≤ iUbandCloseds.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- `lbCloseds` is a subvariety of `uBandCloseds`. -/
theorem lbCloseds_le_uBandCloseds : lbCloseds.{w} ≤ uBandCloseds.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- `rbCloseds` is a subvariety of `uBandCloseds`. -/
theorem rbCloseds_le_uBandCloseds : rbCloseds.{w} ≤ uBandCloseds.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- `regBandCloseds` is a subvariety of `uBandCloseds`. -/
theorem regBandCloseds_le_uBandCloseds : regBandCloseds.{w} ≤ uBandCloseds.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- Every `IUband M` with `∀ x : M, x = xᶜ` belongs to `uBandCloseds`. -/
theorem mem_uBandCloseds_of_forall_compl_eq (M : Type w) [IUband M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] (hc : ∀ x : M, x = xᶜ) :
    Bundled.of (c := iUbandLang.Structure) M ∈ (uBandCloseds.{w} : Set _) := by
  rw [uBandCloseds_def, mem_modelsFinEquations_iff, uBandFinEquations_def]
  rintro e (rfl | he)
  · exact (@satisfiesEquation_complSelf_iff M _ _ _).mpr hc
  · exact (mem_modelsFinEquations_iff.mp (bundled_mem_iUbandVariety M)) e he

/-- On any unital band, the unamended equation `z * x * z * y * z = x * z * y * z` is equivalent
to right-regularity `z * x * z = x * z`. -/
theorem forall_mul_typo_regBand_iff_isRightRegularSemigroup {M : Type*} [Monoid M] [IsBand M] :
    (∀ x y z : M, z * x * z * y * z = x * z * y * z) ↔ IsRightRegularSemigroup M := by
  refine ⟨fun h ↦ ⟨fun z x ↦ ?_⟩, fun _ x y z ↦ by
    rw [IsRightRegularSemigroup.mul_mul_self_right z x]⟩
  simpa only [mul_one, mul_assoc, IsBand.mul_self] using h x 1 z

/-- `L3` refutes `z * x * z * y * z = x * z * y * z` (`a * b * a * e * a = a ≠ b`). -/
theorem not_l3_satisfies_typo_regBand :
    ¬ ∀ x y z : L3, z * x * z * y * z = x * z * y * z :=
  fun h ↦ absurd (h .b .e .a) (by decide)

/-- The join `lbCloseds ⊔ rbCloseds` is contained in `regBandCloseds`. -/
theorem lbCloseds_sup_rbCloseds_le_regBandCloseds :
    lbCloseds.{w} ⊔ rbCloseds.{w} ≤ regBandCloseds.{w} := by
  refine sup_le (fun B hB ↦ ?_) (fun B hB ↦ ?_)
  · rcases B with ⟨M, str⟩
    have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := lbCloseds_le_uBandCloseds hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
    let _ : IUband M := inst
    have hlr : IsLeftRegularSemigroup M :=
      satisfiesEquation_leftReg_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
    rw [regBandCloseds_def, mem_modelsFinEquations_iff, regBandFinEquations_def]
    rintro e (rfl | he)
    · exact satisfiesEquation_regBand_iff.mpr fun x y z ↦ by
        rw [IsLeftRegularSemigroup.mul_mul_self z x]
    · exact (mem_modelsFinEquations_iff.mp hu) e he
  · rcases B with ⟨M, str⟩
    have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := rbCloseds_le_uBandCloseds hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
    let _ : IUband M := inst
    have hrr : IsRightRegularSemigroup M :=
      satisfiesEquation_rightReg_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
    rw [regBandCloseds_def, mem_modelsFinEquations_iff, regBandFinEquations_def]
    rintro e (rfl | he)
    · exact satisfiesEquation_regBand_iff.mpr fun x y z ↦ by
        calc z * x * z * y * z = z * x * (z * y * z) := by simp only [mul_assoc]
          _ = z * x * y * z := by
            rw [IsRightRegularSemigroup.mul_mul_self_right z y, ← mul_assoc]
    · exact (mem_modelsFinEquations_iff.mp hu) e he

private def regBandRightCong {M : Type w} [IUband M] (hc : ∀ x : M, x = xᶜ)
    (hreg : ∀ x y z : M, z * x * z * y * z = z * x * y * z) : iUbandLang.Congruence M where
  toSetoid :=
    { r := fun a b ↦ a * b = b ∧ b * a = a
      iseqv := ⟨fun a ↦ ⟨IsBand.mul_self a, IsBand.mul_self a⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
        fun ⟨hab, hba⟩ ⟨hbc, hcb⟩ ↦
          ⟨by rw [← hbc, ← mul_assoc, hab], by rw [← hba, ← mul_assoc, hcb]⟩⟩ }
  fun_equiv' := fun {_} f {x y} hxy ↦ by
    have hadd : ∀ u v : M, u + v = u * v := fun u v ↦ by
      rw [IMonoid.add_eq_compl_mul_compl, ← hc u, ← hc v, ← hc (u * v)]
    have step : ∀ {a₁ b₁ a₂ b₂ : M}, a₁ * b₁ = b₁ → b₁ * a₁ = a₁ → a₂ * b₂ = b₂ →
        (a₁ * a₂) * (b₁ * b₂) = b₁ * b₂ := by
      intro a₁ b₁ a₂ b₂ ha1 hb1 ha2
      have hmid : b₁ * a₂ * b₁ = a₁ * a₂ * b₁ := by
        have H := hreg a₁ a₂ b₁
        rwa [mul_assoc b₁ a₁ b₁, ha1, IsBand.mul_self, hb1] at H
      calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * a₂ * b₁) * (a₂ * b₂) := by
            conv_lhs => rw [← ha2]
            simp only [mul_assoc]
        _ = (b₁ * a₂) * (b₁ * a₂) * b₂ := by rw [← hmid]; simp only [mul_assoc]
        _ = b₁ * b₂ := by rw [IsBand.mul_self (b₁ * a₂), mul_assoc, ha2]
    cases f
    · exact ⟨IsBand.mul_self (0 : M), IsBand.mul_self (0 : M)⟩
    · exact ⟨IsBand.mul_self (1 : M), IsBand.mul_self (1 : M)⟩
    · change (x 0)ᶜ * (y 0)ᶜ = (y 0)ᶜ ∧ (y 0)ᶜ * (x 0)ᶜ = (x 0)ᶜ
      rw [← hc (x 0), ← hc (y 0)]; exact hxy 0
    · change (x 0 + x 1) * (y 0 + y 1) = y 0 + y 1 ∧ (y 0 + y 1) * (x 0 + x 1) = x 0 + x 1
      rw [hadd, hadd]
      exact ⟨step (hxy 0).1 (hxy 0).2 (hxy 1).1, step (hxy 0).2 (hxy 0).1 (hxy 1).2⟩
    · exact ⟨step (hxy 0).1 (hxy 0).2 (hxy 1).1, step (hxy 0).2 (hxy 0).1 (hxy 1).2⟩

private def regBandLeftCong {M : Type w} [IUband M] (hc : ∀ x : M, x = xᶜ)
    (hreg : ∀ x y z : M, z * x * z * y * z = z * x * y * z) : iUbandLang.Congruence M where
  toSetoid :=
    { r := fun a b ↦ a * b = a ∧ b * a = b
      iseqv := ⟨fun a ↦ ⟨IsBand.mul_self a, IsBand.mul_self a⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
        fun ⟨hab, hba⟩ ⟨hbc, hcb⟩ ↦
          ⟨by rw [← hab, mul_assoc, hbc], by rw [← hcb, mul_assoc, hba]⟩⟩ }
  fun_equiv' := fun {_} f {x y} hxy ↦ by
    have hadd : ∀ u v : M, u + v = u * v := fun u v ↦ by
      rw [IMonoid.add_eq_compl_mul_compl, ← hc u, ← hc v, ← hc (u * v)]
    have step : ∀ {a₁ b₁ a₂ b₂ : M}, a₁ * b₁ = a₁ → a₂ * b₂ = a₂ → b₂ * a₂ = b₂ →
        (a₁ * a₂) * (b₁ * b₂) = a₁ * a₂ := by
      intro a₁ b₁ a₂ b₂ ha1 ha2 hb2
      have hmid : a₂ * b₁ * a₂ = a₂ * b₁ * b₂ := by
        have H := hreg b₁ b₂ a₂
        have H1 : a₂ * b₁ * a₂ * b₂ * a₂ = a₂ * b₁ * a₂ := by
          calc a₂ * b₁ * a₂ * b₂ * a₂ = a₂ * b₁ * (a₂ * b₂) * a₂ := by simp only [mul_assoc]
            _ = a₂ * b₁ * (a₂ * a₂) := by rw [ha2]; simp only [mul_assoc]
            _ = a₂ * b₁ * a₂ := by rw [IsBand.mul_self]
        have H2 : a₂ * b₁ * b₂ * a₂ = a₂ * b₁ * b₂ := by
          rw [mul_assoc (a₂ * b₁) b₂ a₂, hb2]
        rwa [H1, H2] at H
      calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₁ * b₂) := by
            conv_lhs => rw [← ha1]
            simp only [mul_assoc]
        _ = a₁ * ((b₁ * a₂) * (b₁ * a₂)) := by rw [← hmid]; simp only [mul_assoc]
        _ = a₁ * a₂ := by rw [IsBand.mul_self (b₁ * a₂), ← mul_assoc, ha1]
    cases f
    · exact ⟨IsBand.mul_self (0 : M), IsBand.mul_self (0 : M)⟩
    · exact ⟨IsBand.mul_self (1 : M), IsBand.mul_self (1 : M)⟩
    · change (x 0)ᶜ * (y 0)ᶜ = (x 0)ᶜ ∧ (y 0)ᶜ * (x 0)ᶜ = (y 0)ᶜ
      rw [← hc (x 0), ← hc (y 0)]; exact hxy 0
    · change (x 0 + x 1) * (y 0 + y 1) = x 0 + x 1 ∧ (y 0 + y 1) * (x 0 + x 1) = y 0 + y 1
      rw [hadd, hadd]
      exact ⟨step (hxy 0).1 (hxy 1).1 (hxy 1).2, step (hxy 0).2 (hxy 1).2 (hxy 1).1⟩
    · exact ⟨step (hxy 0).1 (hxy 1).1 (hxy 1).2, step (hxy 0).2 (hxy 1).2 (hxy 1).1⟩

/-- The join of left-regular and right-regular unital bands equals `regBandCloseds`. -/
theorem lbCloseds_sup_rbCloseds_eq_regBandCloseds :
    lbCloseds.{w} ⊔ rbCloseds.{w} = regBandCloseds.{w} := by
  refine le_antisymm lbCloseds_sup_rbCloseds_le_regBandCloseds fun B hB ↦ ?_
  rcases B with ⟨M, str⟩
  have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := regBandCloseds_le_uBandCloseds hB
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
  let _ : IUband M := inst
  have hc : ∀ x : M, x = xᶜ :=
    satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
  have hreg : ∀ x y z : M, z * x * z * y * z = z * x * y * z :=
    satisfiesEquation_regBand_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
  let cR := regBandRightCong hc hreg
  let cL := regBandLeftCong hc hreg
  let J := lbCloseds.{w} ⊔ rbCloseds.{w}
  obtain ⟨_, hS, hP⟩ := eq_classHSP_iff.mp (J.2 : iUbandLang.classHSP (J : Set _) = _).symm
  have hQR : Bundled.of (c := iUbandLang.Structure) cR.Quotient ∈ (lbCloseds.{w} : Set _) := by
    rw [lbCloseds_def, mem_modelsFinEquations_iff, lbFinEquations_def]
    rintro e (rfl | he)
    · rw [leftRegFinEquation_def, satisfiesEquation_iff]
      intro u
      obtain ⟨x, hx⟩ := cR.quotMk_surjective (u 0)
      obtain ⟨y, hy⟩ := cR.quotMk_surjective (u 1)
      have hu_eq : u = cR.quotMk ∘ ![x, y] := funext fun i ↦ by
        fin_cases i <;> [exact hx.symm; exact hy.symm]
      rw [hu_eq, realize_comp_hom, realize_comp_hom]
      refine (Quotient.eq (r := cR.toSetoid)).mpr ?_
      simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, by rw [← mul_assoc (x * y) (x * y) x, IsBand.mul_self (x * y)]⟩
      calc (x * y * x) * (x * y) = (x * y) * ((x * x) * y) := by simp only [mul_assoc]
        _ = (x * y) * (x * y) := by rw [IsBand.mul_self x]
        _ = x * y := IsBand.mul_self (x * y)
    · exact finEqTheory_subset_of_surjective cR.quotMk cR.quotMk_surjective
        ((mem_modelsFinEquations_iff.mp hu) e he)
  have hQL : Bundled.of (c := iUbandLang.Structure) cL.Quotient ∈ (rbCloseds.{w} : Set _) := by
    rw [rbCloseds_def, mem_modelsFinEquations_iff, rbFinEquations_def]
    rintro e (rfl | he)
    · rw [rightRegFinEquation_def, satisfiesEquation_iff]
      intro u
      obtain ⟨x, hx⟩ := cL.quotMk_surjective (u 0)
      obtain ⟨y, hy⟩ := cL.quotMk_surjective (u 1)
      have hu_eq : u = cL.quotMk ∘ ![x, y] := funext fun i ↦ by
        fin_cases i <;> [exact hx.symm; exact hy.symm]
      rw [hu_eq, realize_comp_hom, realize_comp_hom]
      refine (Quotient.eq (r := cL.toSetoid)).mpr ?_
      simp only [realize_mulTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨?_, ?_⟩
      · calc (x * y * x) * (y * x) = x * (y * x) * (y * x) := by simp only [mul_assoc]
          _ = x * ((y * x) * (y * x)) := mul_assoc x (y * x) (y * x)
          _ = x * y * x := by rw [IsBand.mul_self (y * x), ← mul_assoc]
      · calc (y * x) * (x * y * x) = y * (x * x) * (y * x) := by simp only [mul_assoc]
          _ = (y * x) * (y * x) := by rw [IsBand.mul_self x, ← mul_assoc]
          _ = y * x := IsBand.mul_self (y * x)
    · exact finEqTheory_subset_of_surjective cL.quotMk cL.quotMk_surjective
        ((mem_modelsFinEquations_iff.mp hu) e he)
  let fam : ULift.{w} Bool → Bundled.{w} iUbandLang.Structure :=
    fun b ↦ match b.down with | true => Bundled.of cR.Quotient | false => Bundled.of cL.Quotient
  have hfam : ∀ b, fam b ∈ (J : Set _) := fun ⟨b⟩ ↦ by
    cases b
    · exact (@le_sup_right _ _ lbCloseds.{w} rbCloseds.{w}) hQL
    · exact (@le_sup_left _ _ lbCloseds.{w} rbCloseds.{w}) hQR
  have hProd : Bundled.of (c := iUbandLang.Structure) (∀ b : ULift.{w} Bool, fam b) ∈
      (J : Set _) := hP ⟨ULift.{w} Bool, fam, hfam, ⟨Language.Equiv.refl _ _⟩⟩
  let emb : M ↪[iUbandLang] ∀ b : ULift.{w} Bool, fam b :=
    { toFun := fun m ⟨b⟩ ↦ match b with | true => cR.quotMk m | false => cL.quotMk m
      inj' := fun m₁ m₂ hm ↦ by
        have hR : cR m₁ m₂ := (Quotient.eq (r := cR.toSetoid)).mp (congrFun hm (ULift.up true))
        have hL : cL m₁ m₂ := (Quotient.eq (r := cL.toSetoid)).mp (congrFun hm (ULift.up false))
        exact hL.1.symm.trans hR.1
      map_fun' := fun {_} f x ↦ funext fun ⟨b⟩ ↦ by
        cases b
        · exact cL.quotMk.map_fun' f x
        · exact cR.quotMk.map_fun' f x
      map_rel' := fun r ↦ Empty.elim r }
  exact hS ⟨_, hProd, ⟨emb⟩⟩

/-! ### Section 3: Single-Generator Characterizations of `SL`, `LB`, and `RB` -/

private def termVars {α : Type*} : iUbandLang.Term α → List α
  | .var a => [a]
  | .func .zero _ => []
  | .func .one _ => []
  | .func .compl ts => termVars (ts 0)
  | .func .add ts => termVars (ts 0) ++ termVars (ts 1)
  | .func .mul ts => termVars (ts 0) ++ termVars (ts 1)

private lemma realize_eq_prod_termVars {M : Type*} [IMonoid M] (hc : ∀ x : M, x = xᶜ)
    {α : Type*} (t : iUbandLang.Term α) (v : α → M) :
    t.realize v = ((termVars t).map v).prod := by
  have h01 : (0 : M) = 1 := by rw [IMonoid.zero_eq_compl_one, ← hc 1]
  have hadd : ∀ x y : M, x + y = x * y := fun x y ↦ by
    rw [IMonoid.add_eq_compl_mul_compl, ← hc x, ← hc y, ← hc (x * y)]
  induction t with
  | var a => simp [termVars]
  | func f ts ih =>
    cases f
    · exact h01
    · rfl
    · change ((ts 0).realize v)ᶜ = ((termVars (ts 0)).map v).prod
      rw [← hc, ih 0]
    · change (ts 0).realize v + (ts 1).realize v =
        (((termVars (ts 0) ++ termVars (ts 1)).map v)).prod
      rw [hadd, ih 0, ih 1, List.map_append, List.prod_append]
    · change (ts 0).realize v * (ts 1).realize v =
        (((termVars (ts 0) ++ termVars (ts 1)).map v)).prod
      rw [ih 0, ih 1, List.map_append, List.prod_append]

private lemma c2_prod_eq_bot_iff_mem {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l.map fun z ↦ if z = a then C2.bot else 1).prod = C2.bot ↔ a ∈ l := by
  induction l with
  | nil => simp
  | cons b ls ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, Ne.symm hba, ih]

private lemma commBand_mul_prod_of_mem {M : Type*} [CommMonoid M] [IsBand M] {x : M}
    {ms : List M} (hx : x ∈ ms) : x * ms.prod = ms.prod := by
  induction ms with
  | nil => nomatch hx
  | cons m ms' ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · rw [List.prod_cons, ← mul_assoc, IsBand.mul_self]
    · rw [List.prod_cons, ← mul_assoc, mul_comm x m, mul_assoc, ih hmem]

private lemma commBand_prod_dedup {α : Type*} [DecidableEq α] {M : Type*} [CommMonoid M]
    [IsBand M] (l : List α) (v : α → M) : (l.dedup.map v).prod = (l.map v).prod := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    by_cases ha : a ∈ ls
    · rw [List.dedup_cons_of_mem ha, ih, List.map_cons, List.prod_cons,
        commBand_mul_prod_of_mem (List.mem_map_of_mem ha)]
    · rw [List.dedup_cons_of_notMem ha, List.map_cons, List.prod_cons, ih,
        List.map_cons, List.prod_cons]

/-- The variety `slCloseds` (`SL = V(C2)`) is axiomatized by `slFinEquations`
(`iUbandFinEquations ∪ {x ≈ xᶜ, x * y ≈ y * x}`). -/
theorem slCloseds_eq_models_slFinEquations :
    (slCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations slFinEquations := by
  refine Set.Subset.antisymm ?_ fun B hB ↦ ?_
  · rw [slCloseds_def, iUbandVarGen_def]
    refine modelsFinEquations_anti ?_
    rintro e (rfl | he)
    · exact (@satisfiesEquation_mulComm_iff C2 _ _ _).mpr mul_comm
    · exact (mem_modelsFinEquations_iff.mp
        (mem_uBandCloseds_of_forall_compl_eq C2 fun _ ↦ rfl)) e he
  · rcases B with ⟨M, str⟩
    have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) :=
      modelsFinEquations_anti (Set.subset_insert _ _) hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
    let _ : IUband M := inst
    have hc : ∀ x : M, x = xᶜ :=
      satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
    have hcomm : ∀ x y : M, x * y = y * x :=
      satisfiesEquation_mulComm_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
    let cmon : CommMonoid M := { inst.toMonoid with mul_comm := hcomm }
    rw [slCloseds_def]
    refine (bundled_mem_iUbandVarGen_iff C2 M).mpr fun ⟨n, s, t⟩ hst ↦ satisfiesEquation_iff.mpr
      fun v ↦ ?_
    rw [realize_eq_prod_termVars hc s v, realize_eq_prod_termVars hc t v]
    have hmem : ∀ a : Fin n, a ∈ termVars s ↔ a ∈ termVars t := fun a ↦ by
      rw [← c2_prod_eq_bot_iff_mem (termVars s) a, ← c2_prod_eq_bot_iff_mem (termVars t) a,
        ← realize_eq_prod_termVars (fun _ ↦ rfl) s, ← realize_eq_prod_termVars (fun _ ↦ rfl) t,
        satisfiesEquation_iff.mp hst]
    have hperm : (termVars s).dedup.Perm (termVars t).dedup :=
      (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr fun a ↦ by
        simp only [List.mem_dedup, hmem]
    rw [← @commBand_prod_dedup _ _ M cmon inferInstance (termVars s) v,
      ← @commBand_prod_dedup _ _ M cmon inferInstance (termVars t) v]
    exact @List.Perm.prod_eq M cmon _ _ (hperm.map v)

/-- Canonical `iUbandLang`-embedding `C2 ↪[iUbandLang] C3` sending `1 ↦ e` and `bot ↦ a`. -/
@[expose] def C2.embedC3 : C2 ↪[iUbandLang] C3 :=
  IMonoid.mkEmbedding ⟨fun | .one => .e | .bot => .a, fun x y h ↦ by cases x <;> cases y <;>
      cases h <;> rfl⟩
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

/-- The bounded-semilattice variety `SL` equals `V(C3)` (`slCloseds = iUbandVarGen C3`). -/
theorem slCloseds_eq_iUbandVarGen_c3 : slCloseds.{w} = iUbandVarGen.{0, w} C3 := by
  refine le_antisymm (iUbandVarGen_mono_of_embedding C2.embedC3) fun B hB ↦ ?_
  rw [slCloseds_eq_models_slFinEquations]
  refine modelsFinEquations_anti ?_ hB
  rintro e (rfl | he)
  · exact (@satisfiesEquation_mulComm_iff C3 _ _ _).mpr mul_comm
  · exact (mem_modelsFinEquations_iff.mp
      (mem_uBandCloseds_of_forall_compl_eq C3 fun _ ↦ rfl)) e he

private def firstOccur {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (firstOccur xs).filter (· ≠ x)

private lemma nodup_firstOccur {α : Type*} [DecidableEq α] (l : List α) : (firstOccur l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih => exact List.nodup_cons.mpr ⟨fun h ↦ by simp at h, ih.filter _⟩

private lemma leftReg_mul_prod_filter {α : Type*} [DecidableEq α] {M : Type*} [Monoid M]
    [IsLeftRegularSemigroup M] (v : α → M) (x : α) (ys : List α) :
    v x * (ys.map v).prod = v x * ((ys.filter (· ≠ x)).map v).prod := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    by_cases hyx : y = x
    · subst hyx
      rw [List.filter_cons_of_neg (by simp), List.map_cons, List.prod_cons, ← mul_assoc,
        IsBand.mul_self, ih]
    · rw [List.filter_cons_of_pos (by simp [hyx]), List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons]
      calc v x * (v y * (ys'.map v).prod)
          = (v x * v y * v x) * (ys'.map v).prod := by
            rw [IsLeftRegularSemigroup.mul_mul_self (v x) (v y), mul_assoc]
        _ = (v x * v y) * (v x * ((ys'.filter (· ≠ x)).map v).prod) := by rw [mul_assoc, ih]
        _ = v x * (v y * ((ys'.filter (· ≠ x)).map v).prod) := by
            rw [← mul_assoc, IsLeftRegularSemigroup.mul_mul_self (v x) (v y), mul_assoc]

private lemma leftReg_prod_eq_prod_firstOccur {α : Type*} [DecidableEq α] {M : Type*} [Monoid M]
    [IsLeftRegularSemigroup M] (v : α → M) (l : List α) :
    (l.map v).prod = ((firstOccur l).map v).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, leftReg_mul_prod_filter, firstOccur, List.map_cons,
      List.prod_cons]

private lemma l3_a_mul (z : L3) : L3.a * z = L3.a := rfl
private lemma l3_b_mul (z : L3) : L3.b * z = L3.b := rfl

private lemma nodup_eq_of_forall_l3_prod_eq {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : ∀ v : α → L3, (l₁.map v).prod = (l₂.map v).prod) :
    l₁ = l₂ := by
  classical
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ =>
      have H := h fun _ ↦ L3.a
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, l3_a_mul] at H
      exact absurd H (by decide)
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have H := h fun _ ↦ L3.a
      simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, l3_a_mul] at H
      exact absurd H (by decide)
    | cons y ys =>
      obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp h₁
      obtain ⟨hy_not, hys⟩ := List.nodup_cons.mp h₂
      have hxy : x = y := by
        by_contra hne
        have H := h fun z ↦ if z = x then L3.a else L3.b
        simp only [List.map_cons, List.prod_cons, ↓reduceIte, Ne.symm hne, l3_a_mul, l3_b_mul] at H
        exact absurd H (by decide)
      subst hxy
      congr 1
      refine ih hxs hys fun w ↦ ?_
      have H := h fun z ↦ if z = x then 1 else w z
      have hm1 : xs.map (fun z ↦ if z = x then (1 : L3) else w z) = xs.map w :=
        List.map_congr_left fun z hz ↦ by
          have hzx : z ≠ x := fun hzx ↦ hx_not (hzx ▸ hz)
          simp [hzx]
      have hm2 : ys.map (fun z ↦ if z = x then (1 : L3) else w z) = ys.map w :=
        List.map_congr_left fun z hz ↦ by
          have hzx : z ≠ x := fun hzx ↦ hy_not (hzx ▸ hz)
          simp [hzx]
      simpa only [List.map_cons, List.prod_cons, ↓reduceIte, one_mul, hm1, hm2] using H

/-- The variety `LB` of left-regular unital bands equals `V(L3)`
(`lbCloseds = iUbandVarGen L3`). -/
theorem lbCloseds_eq_iUbandVarGen_l3 : lbCloseds.{w} = iUbandVarGen.{0, w} L3 := by
  ext B
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rcases B with ⟨M, str⟩
    have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := lbCloseds_le_uBandCloseds hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
    let _ : IUband M := inst
    have hc : ∀ x : M, x = xᶜ :=
      satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
    have hlr : IsLeftRegularSemigroup M :=
      satisfiesEquation_leftReg_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
    refine (bundled_mem_iUbandVarGen_iff L3 M).mpr fun ⟨n, s, t⟩ hst ↦ satisfiesEquation_iff.mpr
      fun v ↦ ?_
    have hfo : firstOccur (termVars s) = firstOccur (termVars t) :=
      nodup_eq_of_forall_l3_prod_eq (nodup_firstOccur _) (nodup_firstOccur _) fun w ↦ by
        rw [← leftReg_prod_eq_prod_firstOccur, ← leftReg_prod_eq_prod_firstOccur,
          ← realize_eq_prod_termVars (fun _ ↦ rfl) s, ← realize_eq_prod_termVars (fun _ ↦ rfl) t,
          satisfiesEquation_iff.mp hst]
    rw [realize_eq_prod_termVars hc s v, realize_eq_prod_termVars hc t v,
      leftReg_prod_eq_prod_firstOccur v (termVars s),
      leftReg_prod_eq_prod_firstOccur v (termVars t), hfo]
  · refine modelsFinEquations_anti ?_ hB
    rintro e (rfl | he)
    · exact (@satisfiesEquation_leftReg_iff L3 _ _ _).mpr inferInstance
    · exact (mem_modelsFinEquations_iff.mp
        (mem_uBandCloseds_of_forall_compl_eq L3 fun _ ↦ rfl)) e he

/-- Canonical `iUbandLang`-isomorphism between `R3` and `L3ᵐᵒᵖ`. -/
@[expose] def R3.equivMulOppositeL3 : R3 ≃[iUbandLang] L3ᵐᵒᵖ :=
  IMonoid.mkEquiv
    { toFun := fun | .e => MulOpposite.op .e | .a => MulOpposite.op .a | .b => MulOpposite.op .b
      invFun := fun x ↦ match x.unop with | .e => .e | .a => .a | .b => .b
      left_inv := by rintro ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases hx : x.unop <;> simp [← MulOpposite.unop_inj, hx] }
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

/-- Canonical `iUbandLang`-isomorphism between `R3s` and `L3sᵐᵒᵖ`. -/
@[expose] def R3s.equivMulOppositeL3s : R3s ≃[iUbandLang] L3sᵐᵒᵖ :=
  IMonoid.mkEquiv
    { toFun := fun | .e => MulOpposite.op .e | .a => MulOpposite.op .a | .b => MulOpposite.op .b
      invFun := fun x ↦ match x.unop with | .e => .e | .a => .a | .b => .b
      left_inv := by rintro ⟨⟩ <;> rfl
      right_inv := fun x ↦ by cases hx : x.unop <;> simp [← MulOpposite.unop_inj, hx] }
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

/-- Syntactic mirror operator reversing `+` and `*` arguments in an `iUbandLang.Term`. -/
@[expose] def opTerm {α : Type*} : iUbandLang.Term α → iUbandLang.Term α
  | .var a => .var a
  | .func .zero _ => zeroTerm
  | .func .one _ => oneTerm
  | .func .compl ts => complTerm (opTerm (ts 0))
  | .func .add ts => addTerm (opTerm (ts 1)) (opTerm (ts 0))
  | .func .mul ts => mulTerm (opTerm (ts 1)) (opTerm (ts 0))

/-- Applying `opTerm` twice returns the original `iUbandLang.Term`. -/
theorem opTerm_opTerm {α : Type*} (t : iUbandLang.Term α) : opTerm (opTerm t) = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    · exact congrArg (Term.func iUbandZeroFunc) (Subsingleton.elim _ _)
    · exact congrArg (Term.func iUbandOneFunc) (Subsingleton.elim _ _)
    · exact congrArg (Term.func iUbandComplFunc) (funext fun i ↦ by fin_cases i; exact ih 0)
    · exact congrArg (Term.func iUbandAddFunc)
        (funext fun i ↦ by fin_cases i <;> [exact ih 0; exact ih 1])
    · exact congrArg (Term.func iUbandMulFunc)
        (funext fun i ↦ by fin_cases i <;> [exact ih 0; exact ih 1])

private lemma realize_mulOpposite_unop {M : Type*} [IMonoid M] {α : Type*}
    (t : iUbandLang.Term α) (v : α → M) :
    (t.realize fun a ↦ MulOpposite.op (v a)).unop = (opTerm t).realize v := by
  let vp : α → Mᵐᵒᵖ := fun a ↦ MulOpposite.op (v a)
  change (t.realize vp).unop = (opTerm t).realize v
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    · rfl
    · rfl
    · change ((ts 0).realize vp).unopᶜ = ((opTerm (ts 0)).realize v)ᶜ
      rw [ih 0]
    · change ((ts 1).realize vp).unop + ((ts 0).realize vp).unop =
        (opTerm (ts 1)).realize v + (opTerm (ts 0)).realize v
      rw [ih 0, ih 1]
    · change ((ts 1).realize vp).unop * ((ts 0).realize vp).unop =
        (opTerm (ts 1)).realize v * (opTerm (ts 0)).realize v
      rw [ih 0, ih 1]

/-- Equation satisfaction in `Mᵐᵒᵖ` is equivalent to satisfaction of the `opTerm`-mirrored
equation in `M`. -/
theorem satisfiesEquation_mulOpposite_iff {M : Type*} [IMonoid M] {α : Type*}
    (s t : iUbandLang.Term α) :
    iUbandLang.SatisfiesEquation Mᵐᵒᵖ s t ↔
      iUbandLang.SatisfiesEquation M (opTerm s) (opTerm t) := by
  simp only [satisfiesEquation_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ MulOpposite.unop_injective ?_⟩
  · rw [← realize_mulOpposite_unop, ← realize_mulOpposite_unop, h]
  · have hv : v = fun a ↦ MulOpposite.op (v a).unop := funext fun _ ↦ rfl
    rw [hv, realize_mulOpposite_unop, realize_mulOpposite_unop, h]

/-- The variety `RB` of right-regular unital bands equals `V(R3)`
(`rbCloseds = iUbandVarGen R3`). -/
theorem rbCloseds_eq_iUbandVarGen_r3 : rbCloseds.{w} = iUbandVarGen.{0, w} R3 := by
  ext B
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rcases B with ⟨M, str⟩
    have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := rbCloseds_le_uBandCloseds hB
    obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
    let _ : IUband M := inst
    have hc : ∀ x : M, x = xᶜ :=
      satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
    have hrr : IsRightRegularSemigroup M :=
      satisfiesEquation_rightReg_iff.mp ((mem_modelsFinEquations_iff.mp hB) _ (Set.mem_insert _ _))
    have hMop : Bundled.of (c := iUbandLang.Structure) Mᵐᵒᵖ ∈ (lbCloseds.{w} : Set _) := by
      rw [lbCloseds_def, mem_modelsFinEquations_iff, lbFinEquations_def]
      rintro e (rfl | he)
      · exact (@satisfiesEquation_leftReg_iff Mᵐᵒᵖ _ _ _).mpr inferInstance
      · have hMopU : Bundled.of (c := iUbandLang.Structure) Mᵐᵒᵖ ∈ (uBandCloseds.{w} : Set _) :=
          mem_uBandCloseds_of_forall_compl_eq Mᵐᵒᵖ fun x ↦ MulOpposite.unop_injective (hc x.unop)
        exact (mem_modelsFinEquations_iff.mp hMopU) e he
    rw [lbCloseds_eq_iUbandVarGen_l3] at hMop
    refine (bundled_mem_iUbandVarGen_iff R3 M).mpr fun ⟨n, s, t⟩ hst ↦ ?_
    have hL3 : iUbandLang.SatisfiesEquation L3 (opTerm s) (opTerm t) :=
      (satisfiesEquation_mulOpposite_iff s t).mp
        (R3.equivMulOppositeL3.satisfiesEquation_iff.mp hst)
    have hBop : iUbandLang.SatisfiesEquation Mᵐᵒᵖ (opTerm s) (opTerm t) :=
      (bundled_mem_iUbandVarGen_iff L3 Mᵐᵒᵖ).mp hMop ⟨n, opTerm s, opTerm t⟩ hL3
    have H := (satisfiesEquation_mulOpposite_iff (opTerm s) (opTerm t)).mp hBop
    rwa [opTerm_opTerm, opTerm_opTerm] at H
  · refine modelsFinEquations_anti ?_ hB
    rintro e (rfl | he)
    · exact (@satisfiesEquation_rightReg_iff R3 _ _ _).mpr inferInstance
    · exact (mem_modelsFinEquations_iff.mp
        (mem_uBandCloseds_of_forall_compl_eq R3 fun _ ↦ rfl)) e he

end Papers.arxiv_2503_10816
