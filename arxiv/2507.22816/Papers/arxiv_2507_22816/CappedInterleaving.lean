module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Arya, Justin Curry, "Kan
   Approximations of the Persistent Homology Transform", arXiv:2507.22816,
   https://arxiv.org/abs/2507.22816. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Images

/-!
# Capped Interval Interleavings, Angular Reparameterization, and Pointwise Kan Extensions

This module formalizes under standard Lean axioms the persistence-module, capped-interleaving,
coordinate-reparameterization, and pointwise Kan-extension machinery from Sections 2.2–2.4,
Section 3.3, Appendix A, and Appendix B of Shreya Arya and Justin Curry, *Kan Approximations of
the Persistent Homology Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.PersistenceModule`, `IntervalPersistenceModule`, `realShiftRay`,
  `realInterleavingDist`: persistence modules on `ℝ` and on subintervals `X ⊆ ℝ`, bridged to
  `CategoryTheory.interleavingDist`.
- `Papers.arxiv_2507_22816.IsCappedInterval`, `unitHeightInterval`, `angularInterval`,
  `cappedShiftFunctor`: order-connected intervals `X ⊆ ℝ` bounded above and containing `sSup X`,
  canonical intervals `𝕀 = [-1, 1]` and `Θ = [-π, 0]`, and the capped shift endofunctor
  `T_ε(x) = min(x + ε, sSup X)`.
- `Papers.arxiv_2507_22816.CappedInterleaving`, `cappedInterleavingDist`: `ε`-interleavings
  between functors `U V : ↥X ⥤ C` (`refl`, `ofIso`, `toIso`, `symm`, `mono`, `trans`,
  `whiskerRight`) and the extended pseudometric `cappedInterleavingDist` in `ℝ≥0∞`.
- `Papers.arxiv_2507_22816.cosOrderIso`, `cosFunctor`, `negArccosFunctor`,
  `cos_cappedShift_sub_cos_le`, `CappedInterleaving.reparamToUnitHeight`,
  `CappedInterleaving.reparamToUnitHeightClamped`, `not_reparamToUnitHeight_two_pi`: order
  isomorphism `cos : Θ ≃o 𝕀` with inverse `-arccos`, sharp chord optimization bound
  `cos(T_ε(θ)) - cos(θ) ≤ 2 sin(ε / 2)` for `0 ≤ ε ≤ π` (and clamped bound for all `0 ≤ ε`),
  reparameterization of capped interleavings from `Θ` to `𝕀`, and concrete persistence-module
  counterexamples for `ε > π`.
- `Papers.arxiv_2507_22816.underCommaProj`, `overCommaProj`, `exists_pointwiseLeftKanExtension`,
  `exists_pointwiseRightKanExtension`, `leftToRightKanNatTrans`, `pointwiseCenterKanExtension`,
  `pointwiseLeftKanRestrictionIso`, `pointwiseRightKanRestrictionIso`,
  `pointwiseCenterKanRestrictionIso`, `IsCofinalFunctor`, `isCofinalFunctor_iff_final`,
  `cofinal_colimitIso`: comma projections, pointwise left/right/center Kan extensions along fully
  faithful functors, restriction isomorphisms, and cofinality.

## Source correspondence

* Source file: `arxiv-submission.tex` (`arXiv:2507.22816`):
  - Sections 2.2–2.3 (`\label{def:interleaving-distance}`, lines 274–318): `PersistenceModule`,
    `IntervalPersistenceModule`, `realShiftRay`, `realInterleavingDist`, `IsCappedInterval`,
    `cappedShiftFunctor`, `CappedInterleaving`, `cappedInterleavingDist`.
  - Section 2.4 (`\label{rem: change of coords}`, lines 347–370): `unitHeightInterval`,
    `angularInterval`, `cosOrderIso`, `cosFunctor`, `negArccosFunctor`.
  - Section 3.3 (lines 714–722): `leftToRightKanNatTrans`, `pointwiseCenterKanExtension`,
    `leftToCenterKanNatTrans`, `centerToRightKanNatTrans`, `pointwiseLeftKanRestrictionIso`,
    `pointwiseRightKanRestrictionIso`, `pointwiseCenterKanRestrictionIso`.
  - Appendix A (`\label{app:Kan}`, lines
    961–1048): `underCommaProj`, `overCommaProj`, `exists_pointwiseLeftKanExtension`,
    `exists_pointwiseRightKanExtension`, `IsCofinalFunctor`, `isCofinalFunctor_iff_final`,
    `cofinal_colimitIso`.
  - Appendix B.1, Lemma B.2 (`\label{lem:reparam_interleaving}`, lines 1098–1119):
    `cos_cappedShift_sub_cos_le`, `CappedInterleaving.reparamToUnitHeight`,
    `CappedInterleaving.reparamToUnitHeightClamped`, `not_reparamToUnitHeight_two_pi`,
    `not_reparamToUnitHeight_three_pi_div_two`.

## Formalization Notes

- **Lemma B.2 (`\label{lem:reparam_interleaving}`, `arXiv:2507.22816`, Appendix B.1, lines
  1098–1119)**: The statement claims for arbitrary `ε ≥ 0` that if `U, V : Θ → Vect` (`Θ = [-π, 0]`)
  are `ε`-interleaved, then `U'(t) = U(-arccos t)` and `V'(t) = V(-arccos t)` on `𝕀 = [-1, 1]` are
  `δ`-interleaved with `δ = 2 sin(ε / 2)`. When `ε > π` (note Lemma 4.10 / Appendix B.2 substitutes
  `ε_g = 2 d_g(v, w) ∈ [0, 2π]`), `[-π, -ε]` is empty and `(-ε, 0] ∩ [-π, 0] = [-π, 0]` has
  infimum `-π` rather than `-ε`, giving supremum `1 - cos(-π) = 2 > 2 sin(ε / 2)`. In
  `not_reparamToUnitHeight_two_pi` and `not_reparamToUnitHeight_three_pi_div_two`, concrete
  persistence modules over `Θ` are `ε`-interleaved for all `ε ≥ π` while their reparameterizations
  to `𝕀` admit no `δ`-interleaving for any `0 ≤ δ < 2`. We prove `δ = 2 sin(ε / 2)` for
  `0 ≤ ε ≤ π` (`CappedInterleaving.reparamToUnitHeight`) and `δ = 2 sin(min(ε, π) / 2)` for all
  `0 ≤ ε` (`CappedInterleaving.reparamToUnitHeightClamped`).
-/

@[expose] public section

namespace CategoryTheory
export PaperLib.CategoryTheory (Interleaving interleavingDist
  interleavingDist_le_of_interleaving interleavingDist_eq_zero_of_iso
  interleavingDist_comm interleavingDist_triangle
  interleavingDist_whiskerRight_le interleavingDist_eq_top_iff intervalModule
  intervalModuleObjIso intervalModuleObjIso_inv intervalModule_map_apply_of_mem
  intervalModule_map_symm_apply subsingleton_intervalModule_obj_of_notMem
  isZero_intervalModule_obj_of_notMem)
end CategoryTheory

open CategoryTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2507_22816

universe u v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Section 1: Persistence Modules on `ℝ` and on Subintervals `X ⊆ ℝ` -/

/-- A one-parameter persistence module over a field `𝓀`, modeled as a functor `ℝ ⥤ ModuleCat 𝓀`. -/
abbrev PersistenceModule (𝓀 : Type u) [Field 𝓀] := ℝ ⥤ ModuleCat.{u} 𝓀

/-- An interval-indexed persistence module over `X ⊆ ℝ` and a field `𝓀`. -/
abbrev IntervalPersistenceModule (X : Set ℝ) (𝓀 : Type u) [Field 𝓀] := ↥X ⥤ ModuleCat.{u} 𝓀

/-- Canonical additive shift ray `ℝ≥0 →+ ℝ` sending `ε` to `(ε : ℝ)`. -/
def realShiftRay : ℝ≥0 →+ ℝ where
  toFun ε := (ε : ℝ)
  map_zero' := NNReal.coe_zero
  map_add' := NNReal.coe_add

/-- Definitional unfolding of `realShiftRay`. -/
lemma realShiftRay_def :
    realShiftRay =
      { toFun := fun ε : ℝ≥0 ↦ (ε : ℝ)
        map_zero' := NNReal.coe_zero
        map_add' := NNReal.coe_add } := rfl

/-- Evaluation of `realShiftRay` at `ε : ℝ≥0`. -/
@[simp, grind =] lemma realShiftRay_apply (ε : ℝ≥0) : realShiftRay ε = (ε : ℝ) := rfl

/-- Monotonicity of `realShiftRay : ℝ≥0 →+ ℝ`. -/
lemma monotone_realShiftRay : Monotone realShiftRay := fun _ _ h ↦ NNReal.coe_le_coe.mpr h

/-- Extended interleaving distance in `ℝ≥0∞` between functors `U V : ℝ ⥤ C`. -/
noncomputable def realInterleavingDist {C : Type*} [Category* C] (U V : ℝ ⥤ C) : ℝ≥0∞ :=
  CategoryTheory.interleavingDist realShiftRay monotone_realShiftRay U V

/-- Definitional unfolding of `realInterleavingDist`. -/
lemma realInterleavingDist_def {C : Type*} [Category* C] (U V : ℝ ⥤ C) :
    realInterleavingDist U V =
      CategoryTheory.interleavingDist realShiftRay monotone_realShiftRay U V := rfl

/-- Any `ε`-interleaving (`0 ≤ ε`) on `ℝ` bounds `realInterleavingDist U V` by `ofReal ε`. -/
theorem realInterleavingDist_le_of_interleaving {C : Type*} [Category* C] {U V : ℝ ⥤ C}
    {ε : ℝ} {hε : 0 ≤ ε} (I : CategoryTheory.Interleaving U V hε) :
    realInterleavingDist U V ≤ ENNReal.ofReal ε := by
  rw [ENNReal.ofReal_eq_coe_nnreal hε]
  exact CategoryTheory.interleavingDist_le_of_interleaving
    (hσ := monotone_realShiftRay) (δ := ⟨ε, hε⟩) I

/-- Naturally isomorphic persistence functors on `ℝ` have interleaving distance `0`. -/
theorem realInterleavingDist_eq_zero_of_iso {C : Type*} [Category* C] {U V : ℝ ⥤ C} (e : U ≅ V) :
    realInterleavingDist U V = 0 :=
  CategoryTheory.interleavingDist_eq_zero_of_iso realShiftRay monotone_realShiftRay e

/-- Self-distance under `realInterleavingDist` vanishes. -/
@[simp] theorem realInterleavingDist_self {C : Type*} [Category* C] (U : ℝ ⥤ C) :
    realInterleavingDist U U = 0 :=
  CategoryTheory.interleavingDist_eq_zero_of_iso realShiftRay monotone_realShiftRay (Iso.refl U)

/-- Symmetry of `realInterleavingDist`. -/
theorem realInterleavingDist_comm {C : Type*} [Category* C] (U V : ℝ ⥤ C) :
    realInterleavingDist U V = realInterleavingDist V U :=
  CategoryTheory.interleavingDist_comm realShiftRay monotone_realShiftRay U V

/-- Triangle inequality for `realInterleavingDist`. -/
theorem realInterleavingDist_triangle {C : Type*} [Category* C] (U V W : ℝ ⥤ C) :
    realInterleavingDist U W ≤ realInterleavingDist U V + realInterleavingDist V W :=
  CategoryTheory.interleavingDist_triangle realShiftRay monotone_realShiftRay U V W

/-- Postcomposition with any functor `L : C ⥤ D` is 1-Lipschitz for `realInterleavingDist`. -/
theorem realInterleavingDist_whiskerRight_le {C D : Type*} [Category* C] [Category* D]
    (U V : ℝ ⥤ C) (L : C ⥤ D) :
    realInterleavingDist (U ⋙ L) (V ⋙ L) ≤ realInterleavingDist U V :=
  CategoryTheory.interleavingDist_whiskerRight_le realShiftRay monotone_realShiftRay U V L

/-- `realInterleavingDist U V` equals `⊤` iff no nonnegative `ε`-interleaving exists. -/
theorem realInterleavingDist_eq_top_iff {C : Type*} [Category* C] {U V : ℝ ⥤ C} :
    realInterleavingDist U V = ⊤ ↔
      ∀ (ε : ℝ) (hε : 0 ≤ ε), IsEmpty (CategoryTheory.Interleaving U V hε) := by
  rw [realInterleavingDist_def, CategoryTheory.interleavingDist_eq_top_iff]
  exact ⟨fun h ε hε ↦ h ⟨ε, hε⟩, fun h δ ↦ h (δ : ℝ) δ.2⟩

/-! ### Section 2: Capped Intervals, Standard Intervals `𝕀` and `Θ`, and Capped Shift Functors -/

/-- A subset `X : Set ℝ` is a capped interval if it is order-connected, bounded above, and contains
`sSup X` (guarding against totalized `sSup` values on unbounded sets). -/
def IsCappedInterval (X : Set ℝ) : Prop := X.OrdConnected ∧ BddAbove X ∧ sSup X ∈ X

/-- Definitional unfolding of `IsCappedInterval`. -/
lemma isCappedInterval_def (X : Set ℝ) :
    IsCappedInterval X = (X.OrdConnected ∧ BddAbove X ∧ sSup X ∈ X) := rfl

/-- Logical characterization of `IsCappedInterval`. -/
@[simp, grind =] lemma isCappedInterval_iff {X : Set ℝ} :
    IsCappedInterval X ↔ X.OrdConnected ∧ BddAbove X ∧ sSup X ∈ X := Iff.rfl

/-- Order-connectedness, upper-boundedness, and supremum membership of a capped interval. -/
lemma IsCappedInterval.ordConnected {X : Set ℝ} (hX : IsCappedInterval X) : X.OrdConnected := hX.1
/-- Upper-boundedness of a capped interval. -/
lemma IsCappedInterval.bddAbove {X : Set ℝ} (hX : IsCappedInterval X) : BddAbove X := hX.2.1
/-- Membership of `sSup X` in a capped interval `X`. -/
lemma IsCappedInterval.sSup_mem {X : Set ℝ} (hX : IsCappedInterval X) : sSup X ∈ X := hX.2.2
/-- Every capped interval is nonempty, witnessed by `sSup X`. -/
lemma IsCappedInterval.nonempty {X : Set ℝ} (hX : IsCappedInterval X) : X.Nonempty :=
  ⟨sSup X, hX.sSup_mem⟩
/-- Every element of a capped interval `X` is bounded above by `sSup X`. -/
lemma IsCappedInterval.le_sSup {X : Set ℝ} (hX : IsCappedInterval X) {x : ℝ} (hx : x ∈ X) :
    x ≤ sSup X := le_csSup hX.bddAbove hx
/-- `sSup X` is the greatest element of a capped interval `X`. -/
lemma IsCappedInterval.isGreatest_sSup {X : Set ℝ} (hX : IsCappedInterval X) :
    IsGreatest X (sSup X) := ⟨hX.sSup_mem, fun _ hx ↦ hX.le_sSup hx⟩
/-- The supremum of `Set.Icc a b` (`a ≤ b`) equals `b`. -/
lemma sSup_Icc_of_le {a b : ℝ} (hab : a ≤ b) : sSup (Set.Icc a b) = b := csSup_Icc hab
/-- The infimum of `Set.Icc a b` (`a ≤ b`) equals `a`. -/
lemma sInf_Icc_of_le {a b : ℝ} (hab : a ≤ b) : sInf (Set.Icc a b) = a := csInf_Icc hab

/-- Every nonempty closed interval `Set.Icc a b` (`a ≤ b`) is a capped interval. -/
theorem isCappedInterval_Icc {a b : ℝ} (hab : a ≤ b) : IsCappedInterval (Set.Icc a b) := by
  refine ⟨Set.ordConnected_Icc, bddAbove_Icc, ?_⟩
  rw [sSup_Icc_of_le hab]; exact Set.right_mem_Icc.mpr hab

/-- Canonical Euclidean unit height interval `𝕀 = [-1, 1]`. -/
def unitHeightInterval : Set ℝ := Set.Icc (-1) 1
/-- Definitional unfolding of `unitHeightInterval`. -/
lemma unitHeightInterval_def : unitHeightInterval = Set.Icc (-1) 1 := rfl
/-- Membership characterization for `unitHeightInterval`. -/
@[simp, grind =] lemma mem_unitHeightInterval_iff {t : ℝ} :
    t ∈ unitHeightInterval ↔ -1 ≤ t ∧ t ≤ 1 := Iff.rfl
/-- `unitHeightInterval` (`[-1, 1]`) is a capped interval. -/
theorem isCappedInterval_unitHeightInterval : IsCappedInterval unitHeightInterval :=
  isCappedInterval_Icc (by norm_num)
/-- The supremum of `unitHeightInterval` is `1`. -/
@[simp] theorem sSup_unitHeightInterval : sSup unitHeightInterval = 1 :=
  sSup_Icc_of_le (by norm_num)
/-- The infimum of `unitHeightInterval` is `-1`. -/
@[simp] theorem sInf_unitHeightInterval : sInf unitHeightInterval = -1 :=
  sInf_Icc_of_le (by norm_num)

/-- Canonical angular parameter interval `Θ = [-π, 0]`. -/
noncomputable def angularInterval : Set ℝ := Set.Icc (-Real.pi) 0
/-- Definitional unfolding of `angularInterval`. -/
lemma angularInterval_def : angularInterval = Set.Icc (-Real.pi) 0 := rfl
/-- Membership characterization for `angularInterval`. -/
@[simp, grind =] lemma mem_angularInterval_iff {θ : ℝ} :
    θ ∈ angularInterval ↔ -Real.pi ≤ θ ∧ θ ≤ 0 := Iff.rfl
/-- `angularInterval` (`[-π, 0]`) is a capped interval. -/
theorem isCappedInterval_angularInterval : IsCappedInterval angularInterval :=
  isCappedInterval_Icc (by linarith [Real.pi_pos])
/-- The supremum of `angularInterval` is `0`. -/
@[simp] theorem sSup_angularInterval : sSup angularInterval = 0 :=
  sSup_Icc_of_le (by linarith [Real.pi_pos])
/-- The infimum of `angularInterval` is `-π`. -/
@[simp] theorem sInf_angularInterval : sInf angularInterval = -Real.pi :=
  sInf_Icc_of_le (by linarith [Real.pi_pos])

/-- For `x ∈ X` in a capped interval and `0 ≤ ε`, `min (x + ε) (sSup X) ∈ X`. -/
lemma cappedShift_mem {X : Set ℝ} (hX : IsCappedInterval X) {x : ℝ} (hx : x ∈ X)
    {ε : ℝ} (hε : 0 ≤ ε) : min (x + ε) (sSup X) ∈ X :=
  hX.ordConnected.out hx hX.sSup_mem
    ⟨le_min (le_add_of_nonneg_right hε) (hX.le_sSup hx), min_le_right _ _⟩

/-- Capped shift endofunctor `T_ε : ↥X ⥤ ↥X` sending `x ↦ min(x + ε, sSup X)` (`0 ≤ ε`). -/
noncomputable def cappedShiftFunctor {X : Set ℝ} (hX : IsCappedInterval X)
    (ε : ℝ) (hε : 0 ≤ ε) : ↥X ⥤ ↥X where
  obj x := ⟨min ((x : ℝ) + ε) (sSup X), cappedShift_mem hX x.2 hε⟩
  map h := homOfLE (Subtype.coe_le_coe.mp
    (min_le_min_right (sSup X) (add_le_add_left (Subtype.coe_le_coe.mpr h.le) ε)))

/-- Definitional unfolding of `cappedShiftFunctor`. -/
lemma cappedShiftFunctor_def {X : Set ℝ} (hX : IsCappedInterval X) (ε : ℝ) (hε : 0 ≤ ε) :
    cappedShiftFunctor hX ε hε =
      { obj := fun x ↦ ⟨min ((x : ℝ) + ε) (sSup X), cappedShift_mem hX x.2 hε⟩
        map := fun h ↦ homOfLE (Subtype.coe_le_coe.mp
          (min_le_min_right (sSup X) (add_le_add_left (Subtype.coe_le_coe.mpr h.le) ε))) } := rfl

/-- Underlying real value of `(cappedShiftFunctor hX ε hε).obj x`. -/
@[simp, grind =] lemma cappedShiftFunctor_obj_coe {X : Set ℝ} (hX : IsCappedInterval X)
    (ε : ℝ) (hε : 0 ≤ ε) (x : ↥X) :
    (((cappedShiftFunctor hX ε hε).obj x : ↥X) : ℝ) = min ((x : ℝ) + ε) (sSup X) := rfl

/-- Morphism action of `cappedShiftFunctor`. -/
@[simp] lemma cappedShiftFunctor_map {X : Set ℝ} (hX : IsCappedInterval X)
    (ε : ℝ) (hε : 0 ≤ ε) {x y : ↥X} (h : x ⟶ y) :
    (cappedShiftFunctor hX ε hε).map h =
      homOfLE (Subtype.coe_le_coe.mp
        (min_le_min_right (sSup X) (add_le_add_left (Subtype.coe_le_coe.mpr h.le) ε))) := rfl

/-- Monotonicity of `cappedShiftFunctor` on objects. -/
lemma cappedShiftFunctor_mono {X : Set ℝ} (hX : IsCappedInterval X)
    {ε : ℝ} (hε : 0 ≤ ε) {x y : ↥X} (h : x ≤ y) :
    (cappedShiftFunctor hX ε hε).obj x ≤ (cappedShiftFunctor hX ε hε).obj y :=
  Subtype.coe_le_coe.mp (min_le_min_right (sSup X) (add_le_add_left (Subtype.coe_le_coe.mpr h) ε))

/-- Every `x : ↥X` precedes its nonnegative capped shift `(cappedShiftFunctor hX ε hε).obj x`. -/
lemma le_cappedShiftFunctor_obj {X : Set ℝ} (hX : IsCappedInterval X)
    {ε : ℝ} (hε : 0 ≤ ε) (x : ↥X) : x ≤ (cappedShiftFunctor hX ε hε).obj x :=
  Subtype.coe_le_coe.mp (le_min (le_add_of_nonneg_right hε) (hX.le_sSup x.2))

/-- Monotonicity of `cappedShiftFunctor` in the shift parameter `ε₁ ≤ ε₂`. -/
lemma cappedShiftFunctor_mono_shift {X : Set ℝ} (hX : IsCappedInterval X)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h₁₂ : ε₁ ≤ ε₂) (x : ↥X) :
    (cappedShiftFunctor hX ε₁ hε₁).obj x ≤ (cappedShiftFunctor hX ε₂ hε₂).obj x :=
  Subtype.coe_le_coe.mp (min_le_min_right (sSup X) (add_le_add_right h₁₂ (x : ℝ)))

/-- The top endpoint `⟨sSup X, hX.sSup_mem⟩` is fixed by every nonnegative capped shift. -/
@[simp] lemma cappedShiftFunctor_sSup_obj {X : Set ℝ} (hX : IsCappedInterval X)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (cappedShiftFunctor hX ε hε).obj ⟨sSup X, hX.sSup_mem⟩ = ⟨sSup X, hX.sSup_mem⟩ :=
  Subtype.ext <| min_eq_right (le_add_of_nonneg_right hε)

/-- At shift `0`, `cappedShiftFunctor` fixes every object of `↥X`. -/
@[simp] lemma cappedShiftFunctor_zero_obj {X : Set ℝ} (hX : IsCappedInterval X) (x : ↥X) :
    (cappedShiftFunctor hX 0 le_rfl).obj x = x :=
  Subtype.ext <| by simp [min_eq_left (hX.le_sSup x.2)]

/-- Canonical natural isomorphism `cappedShiftFunctor hX 0 le_rfl ≅ 𝟭 ↥X`. -/
@[simps!] noncomputable def cappedShiftFunctorZeroIso {X : Set ℝ} (hX : IsCappedInterval X) :
    cappedShiftFunctor hX 0 le_rfl ≅ 𝟭 ↥X :=
  NatIso.ofComponents (fun x ↦ eqToIso (cappedShiftFunctor_zero_obj hX x))
    (fun _ ↦ Subsingleton.elim _ _)

/-- Semigroup law on objects for `cappedShiftFunctor`: shifting by `ε₁` and then `ε₂` (`0 ≤ ε₂`)
agrees strictly on objects with shifting by `ε₁ + ε₂`. -/
@[simp] lemma cappedShiftFunctor_comp_obj {X : Set ℝ} (hX : IsCappedInterval X)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (x : ↥X) :
    (cappedShiftFunctor hX ε₂ hε₂).obj ((cappedShiftFunctor hX ε₁ hε₁).obj x) =
      (cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂)).obj x := by
  ext; simp only [cappedShiftFunctor_obj_coe]
  rcases le_total ((x : ℝ) + ε₁) (sSup X) with h | h
  · rw [min_eq_left h, add_assoc]
  · rw [min_eq_right h, min_eq_right (le_add_of_nonneg_right hε₂), min_eq_right (by linarith)]

/-- Twofold application of `cappedShiftFunctor hX ε hε` agrees on objects with shift `2 * ε`. -/
lemma cappedShiftFunctor_two_mul_obj {X : Set ℝ} (hX : IsCappedInterval X)
    {ε : ℝ} (hε : 0 ≤ ε) (x : ↥X) :
    (cappedShiftFunctor hX ε hε).obj ((cappedShiftFunctor hX ε hε).obj x) =
      (cappedShiftFunctor hX (2 * ε) (mul_nonneg zero_le_two hε)).obj x := by
  refine (cappedShiftFunctor_comp_obj hX hε hε x).trans ?_; ext; simp [two_mul]

/-- Canonical natural isomorphism `cappedShiftFunctor ε₁ ⋙ cappedShiftFunctor ε₂ ≅
cappedShiftFunctor (ε₁ + ε₂)`. -/
@[simps!] noncomputable def cappedShiftFunctorAddIso {X : Set ℝ} (hX : IsCappedInterval X)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    cappedShiftFunctor hX ε₁ hε₁ ⋙ cappedShiftFunctor hX ε₂ hε₂ ≅
      cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂) :=
  NatIso.ofComponents (fun x ↦ eqToIso (cappedShiftFunctor_comp_obj hX hε₁ hε₂ x))
    (fun _ ↦ Subsingleton.elim _ _)

/-- Canonical shift natural transformation `σ_ε : 𝟭 ↥X ⟶ cappedShiftFunctor hX ε hε`. -/
@[simps] noncomputable def cappedShiftNatTrans {X : Set ℝ} (hX : IsCappedInterval X)
    {ε : ℝ} (hε : 0 ≤ ε) : 𝟭 ↥X ⟶ cappedShiftFunctor hX ε hε where
  app x := homOfLE (le_cappedShiftFunctor_obj hX hε x)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Canonical transition natural transformation induced by `ε₁ ≤ ε₂`. -/
@[simps] noncomputable def cappedShiftNatTransOfLE {X : Set ℝ} (hX : IsCappedInterval X)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h₁₂ : ε₁ ≤ ε₂) :
    cappedShiftFunctor hX ε₁ hε₁ ⟶ cappedShiftFunctor hX ε₂ hε₂ where
  app x := homOfLE (cappedShiftFunctor_mono_shift hX hε₁ hε₂ h₁₂ x)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Compatibility of `cappedShiftNatTrans` with `cappedShiftNatTransOfLE`. -/
@[reassoc (attr := simp)]
theorem cappedShiftNatTrans_comp_cappedShiftNatTransOfLE {X : Set ℝ} (hX : IsCappedInterval X)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h₁₂ : ε₁ ≤ ε₂) :
    cappedShiftNatTrans hX hε₁ ≫ cappedShiftNatTransOfLE hX hε₁ hε₂ h₁₂ =
      cappedShiftNatTrans hX hε₂ := by
  ext x; exact Subsingleton.elim _ _

/-! ### Section 3: Capped `ε`-Interleavings and Capped Interleaving Distance -/

/-- A capped `ε`-interleaving (`0 ≤ ε`) between functors `U V : ↥X ⥤ C` over a capped interval `X`,
consisting of natural families `φ_x : U(x) ⟶ V(T_ε(x))` and `ψ_x : V(x) ⟶ U(T_ε(x))` satisfying the
two-step persistence triangle identities. -/
@[ext]
structure CappedInterleaving {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U V : ↥X ⥤ C) {ε : ℝ} (hε : 0 ≤ ε) where
  /-- Forward shift morphism family `U(x) ⟶ V(T_ε(x))`. -/
  φ : ∀ x : ↥X, U.obj x ⟶ V.obj ((cappedShiftFunctor hX ε hε).obj x)
  /-- Backward shift morphism family `V(x) ⟶ U(T_ε(x))`. -/
  ψ : ∀ x : ↥X, V.obj x ⟶ U.obj ((cappedShiftFunctor hX ε hε).obj x)
  /-- Naturality of `φ` with respect to `x ≤ y` in `↥X`. -/
  naturality_φ : ∀ {x y : ↥X} (h : x ≤ y),
    U.map (homOfLE h) ≫ φ y = φ x ≫ V.map ((cappedShiftFunctor hX ε hε).map (homOfLE h))
  /-- Naturality of `ψ` with respect to `x ≤ y` in `↥X`. -/
  naturality_ψ : ∀ {x y : ↥X} (h : x ≤ y),
    V.map (homOfLE h) ≫ ψ y = ψ x ≫ U.map ((cappedShiftFunctor hX ε hε).map (homOfLE h))
  /-- Left triangle identity `(ψ T_ε) ∘ φ = U(σ_{2ε})` at `x`. -/
  φ_ψ : ∀ x : ↥X,
    φ x ≫ ψ ((cappedShiftFunctor hX ε hε).obj x) =
      U.map (homOfLE ((le_cappedShiftFunctor_obj hX hε x).trans
        (le_cappedShiftFunctor_obj hX hε ((cappedShiftFunctor hX ε hε).obj x))))
  /-- Right triangle identity `(φ T_ε) ∘ ψ = V(σ_{2ε})` at `x`. -/
  ψ_φ : ∀ x : ↥X,
    ψ x ≫ φ ((cappedShiftFunctor hX ε hε).obj x) =
      V.map (homOfLE ((le_cappedShiftFunctor_obj hX hε x).trans
        (le_cappedShiftFunctor_obj hX hε ((cappedShiftFunctor hX ε hε).obj x))))

attribute [reassoc] CappedInterleaving.naturality_φ CappedInterleaving.naturality_ψ
attribute [reassoc (attr := simp)] CappedInterleaving.φ_ψ CappedInterleaving.ψ_φ

section CappedInterleavingCalculus

variable {X : Set ℝ} {hX : IsCappedInterval X} {C : Type*} [Category* C]

/-- Forward bundled natural transformation `U ⟶ cappedShiftFunctor hX ε hε ⋙ V`. -/
@[simps] noncomputable def CappedInterleaving.φNatTrans {U V : ↥X ⥤ C} {ε : ℝ} {hε : 0 ≤ ε}
    (I : CappedInterleaving hX U V hε) : U ⟶ cappedShiftFunctor hX ε hε ⋙ V where
  app x := I.φ x
  naturality {_ _} f := I.naturality_φ f.le

/-- Backward bundled natural transformation `V ⟶ cappedShiftFunctor hX ε hε ⋙ U`. -/
@[simps] noncomputable def CappedInterleaving.ψNatTrans {U V : ↥X ⥤ C} {ε : ℝ} {hε : 0 ≤ ε}
    (I : CappedInterleaving hX U V hε) : V ⟶ cappedShiftFunctor hX ε hε ⋙ U where
  app x := I.ψ x
  naturality {_ _} f := I.naturality_ψ f.le

/-- Constructs a `CappedInterleaving` from bundled shift natural transformations. -/
@[simps] noncomputable def CappedInterleaving.ofNatTransPair {U V : ↥X ⥤ C} {ε : ℝ} (hε : 0 ≤ ε)
    (φ : U ⟶ cappedShiftFunctor hX ε hε ⋙ V) (ψ : V ⟶ cappedShiftFunctor hX ε hε ⋙ U)
    (hφψ : ∀ x : ↥X, φ.app x ≫ ψ.app ((cappedShiftFunctor hX ε hε).obj x) =
      U.map (homOfLE ((le_cappedShiftFunctor_obj hX hε x).trans
        (le_cappedShiftFunctor_obj hX hε ((cappedShiftFunctor hX ε hε).obj x)))))
    (hψφ : ∀ x : ↥X, ψ.app x ≫ φ.app ((cappedShiftFunctor hX ε hε).obj x) =
      V.map (homOfLE ((le_cappedShiftFunctor_obj hX hε x).trans
        (le_cappedShiftFunctor_obj hX hε ((cappedShiftFunctor hX ε hε).obj x))))) :
    CappedInterleaving hX U V hε where
  φ x := φ.app x
  ψ x := ψ.app x
  naturality_φ h := φ.naturality (homOfLE h)
  naturality_ψ h := ψ.naturality (homOfLE h)
  φ_ψ := hφψ
  ψ_φ := hψφ

/-- Reflexive `0`-interleaving of `U : ↥X ⥤ C` with itself. -/
noncomputable def CappedInterleaving.refl (hX : IsCappedInterval X) (U : ↥X ⥤ C) :
    CappedInterleaving hX U U (le_refl 0) where
  φ x := U.map (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le)
  ψ x := U.map (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le)
  naturality_φ _ := by
    rw [← U.map_comp, ← U.map_comp]; exact congrArg U.map (Subsingleton.elim _ _)
  naturality_ψ _ := by
    rw [← U.map_comp, ← U.map_comp]; exact congrArg U.map (Subsingleton.elim _ _)
  φ_ψ _ := by rw [← U.map_comp]; exact congrArg U.map (Subsingleton.elim _ _)
  ψ_φ _ := by rw [← U.map_comp]; exact congrArg U.map (Subsingleton.elim _ _)

/-- Canonical `0`-interleaving induced by a natural isomorphism `e : U ≅ V`. -/
@[simps] noncomputable def CappedInterleaving.ofIso (hX : IsCappedInterval X) {U V : ↥X ⥤ C}
    (e : U ≅ V) : CappedInterleaving hX U V (le_refl 0) where
  φ x := e.hom.app x ≫ V.map (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le)
  ψ x := e.inv.app x ≫ U.map (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le)
  naturality_φ h := by
    rw [← Category.assoc, e.hom.naturality (homOfLE h), Category.assoc, Category.assoc,
      ← V.map_comp, ← V.map_comp]
    exact congrArg (e.hom.app _ ≫ V.map ·) (Subsingleton.elim _ _)
  naturality_ψ h := by
    rw [← Category.assoc, e.inv.naturality (homOfLE h), Category.assoc, Category.assoc,
      ← U.map_comp, ← U.map_comp]
    exact congrArg (e.inv.app _ ≫ U.map ·) (Subsingleton.elim _ _)
  φ_ψ x := by
    rw [Category.assoc, ← Category.assoc (V.map _),
      e.inv.naturality (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le), Category.assoc,
      ← Category.assoc (e.hom.app x), e.hom_inv_id_app, Category.id_comp, ← U.map_comp]
    exact congrArg U.map (Subsingleton.elim _ _)
  ψ_φ x := by
    rw [Category.assoc, ← Category.assoc (U.map _),
      e.hom.naturality (homOfLE (cappedShiftFunctor_zero_obj hX x).symm.le), Category.assoc,
      ← Category.assoc (e.inv.app x), e.inv_hom_id_app, Category.id_comp, ← V.map_comp]
    exact congrArg V.map (Subsingleton.elim _ _)

/-- Natural isomorphism `U ≅ V` reconstructed from a `0`-interleaving between `U` and `V`. -/
@[simps] noncomputable def CappedInterleaving.toIso {U V : ↥X ⥤ C}
    (I : CappedInterleaving hX U V (le_refl 0)) : U ≅ V where
  hom :=
    { app := fun x ↦ I.φ x ≫ V.map (homOfLE (cappedShiftFunctor_zero_obj hX x).le)
      naturality := fun {_ _} f ↦ by
        simp_rw [Category.assoc]
        rw [← homOfLE_leOfHom f, I.naturality_φ_assoc f.le, ← V.map_comp, ← V.map_comp]
        exact congrArg (I.φ _ ≫ V.map ·) (Subsingleton.elim _ _) }
  inv :=
    { app := fun x ↦ I.ψ x ≫ U.map (homOfLE (cappedShiftFunctor_zero_obj hX x).le)
      naturality := fun {_ _} f ↦ by
        simp_rw [Category.assoc]
        rw [← homOfLE_leOfHom f, I.naturality_ψ_assoc f.le, ← U.map_comp, ← U.map_comp]
        exact congrArg (I.ψ _ ≫ U.map ·) (Subsingleton.elim _ _) }
  hom_inv_id := by
    ext x; simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
    rw [I.naturality_ψ_assoc (cappedShiftFunctor_zero_obj hX x).le, I.φ_ψ_assoc,
      ← U.map_comp, ← U.map_comp, Subsingleton.elim (_ ≫ _ ≫ _) (𝟙 x), U.map_id]
  inv_hom_id := by
    ext x; simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
    rw [I.naturality_φ_assoc (cappedShiftFunctor_zero_obj hX x).le, I.ψ_φ_assoc,
      ← V.map_comp, ← V.map_comp, Subsingleton.elim (_ ≫ _ ≫ _) (𝟙 x), V.map_id]

/-- `toIso` is left-inverse to `ofIso` on natural isomorphisms. -/
@[simp] theorem CappedInterleaving.toIso_ofIso (hX : IsCappedInterval X) {U V : ↥X ⥤ C}
    (e : U ≅ V) : (CappedInterleaving.ofIso hX e).toIso = e := by
  refine Iso.ext <| NatTrans.ext <| funext fun x ↦ ?_
  rw [CappedInterleaving.toIso_hom_app, CappedInterleaving.ofIso_φ, Category.assoc,
    ← V.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 x), V.map_id, Category.comp_id]

/-- `ofIso` is left-inverse to `toIso` on `0`-interleavings. -/
@[simp] theorem CappedInterleaving.ofIso_toIso {U V : ↥X ⥤ C}
    (I : CappedInterleaving hX U V (le_refl 0)) : CappedInterleaving.ofIso hX I.toIso = I := by
  ext x
  · rw [CappedInterleaving.ofIso_φ, CappedInterleaving.toIso_hom_app, Category.assoc,
      ← V.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), V.map_id, Category.comp_id]
  · rw [CappedInterleaving.ofIso_ψ, CappedInterleaving.toIso_inv_app, Category.assoc,
      ← U.map_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), U.map_id, Category.comp_id]

/-- Equivalence between `0`-interleavings on `↥X` and natural isomorphisms `U ≅ V`. -/
noncomputable def CappedInterleaving.zeroEquivIso (hX : IsCappedInterval X) (U V : ↥X ⥤ C) :
    CappedInterleaving hX U V (le_refl 0) ≃ (U ≅ V) where
  toFun := CappedInterleaving.toIso
  invFun := CappedInterleaving.ofIso hX
  left_inv := CappedInterleaving.ofIso_toIso
  right_inv := CappedInterleaving.toIso_ofIso hX

/-- Two functors `U V : ↥X ⥤ C` admit a capped `0`-interleaving iff they are naturally isomorphic.
-/
theorem nonempty_cappedInterleaving_zero_iff_iso (hX : IsCappedInterval X) (U V : ↥X ⥤ C) :
    Nonempty (CappedInterleaving hX U V (le_refl 0)) ↔ Nonempty (U ≅ V) :=
  (CappedInterleaving.zeroEquivIso hX U V).nonempty_congr

/-- Symmetry of capped `ε`-interleavings. -/
@[simps] noncomputable def CappedInterleaving.symm {U V : ↥X ⥤ C} {ε : ℝ} {hε : 0 ≤ ε}
    (I : CappedInterleaving hX U V hε) : CappedInterleaving hX V U hε where
  φ := I.ψ
  ψ := I.φ
  naturality_φ := I.naturality_ψ
  naturality_ψ := I.naturality_φ
  φ_ψ := I.ψ_φ
  ψ_φ := I.φ_ψ

/-- Involution property of `CappedInterleaving.symm`. -/
@[simp] lemma CappedInterleaving.symm_symm {U V : ↥X ⥤ C} {ε : ℝ} {hε : 0 ≤ ε}
    (I : CappedInterleaving hX U V hε) : I.symm.symm = I := rfl

/-- Monotonicity of capped interleavings for `ε₁ ≤ ε₂`. -/
noncomputable def CappedInterleaving.mono {U V : ↥X ⥤ C} {ε₁ ε₂ : ℝ} {hε₁ : 0 ≤ ε₁}
    (h₁₂ : ε₁ ≤ ε₂) (I : CappedInterleaving hX U V hε₁) :
    CappedInterleaving hX U V (hε₁.trans h₁₂) where
  φ x := I.φ x ≫ V.map (homOfLE (cappedShiftFunctor_mono_shift hX hε₁ (hε₁.trans h₁₂) h₁₂ x))
  ψ x := I.ψ x ≫ U.map (homOfLE (cappedShiftFunctor_mono_shift hX hε₁ (hε₁.trans h₁₂) h₁₂ x))
  naturality_φ h := by
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc h, ← V.map_comp, ← V.map_comp]
    exact congrArg (I.φ _ ≫ V.map ·) (Subsingleton.elim _ _)
  naturality_ψ h := by
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc h, ← U.map_comp, ← U.map_comp]
    exact congrArg (I.ψ _ ≫ U.map ·) (Subsingleton.elim _ _)
  φ_ψ x := by
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (cappedShiftFunctor_mono_shift hX hε₁ (hε₁.trans h₁₂) h₁₂ x),
      I.φ_ψ_assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg U.map (Subsingleton.elim _ _)
  ψ_φ x := by
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (cappedShiftFunctor_mono_shift hX hε₁ (hε₁.trans h₁₂) h₁₂ x),
      I.ψ_φ_assoc, ← V.map_comp, ← V.map_comp]
    exact congrArg V.map (Subsingleton.elim _ _)

/-- Triangle composition of capped `ε₁`- and `ε₂`-interleavings to an `(ε₁ + ε₂)`-interleaving. -/
noncomputable def CappedInterleaving.trans {U V W : ↥X ⥤ C} {ε₁ ε₂ : ℝ} {hε₁ : 0 ≤ ε₁}
    {hε₂ : 0 ≤ ε₂} (I₁ : CappedInterleaving hX U V hε₁) (I₂ : CappedInterleaving hX V W hε₂) :
    CappedInterleaving hX U W (add_nonneg hε₁ hε₂) where
  φ x :=
    I₁.φ x ≫ I₂.φ ((cappedShiftFunctor hX ε₁ hε₁).obj x) ≫
      W.map (homOfLE (cappedShiftFunctor_comp_obj hX hε₁ hε₂ x).le)
  ψ x :=
    I₂.ψ x ≫ I₁.ψ ((cappedShiftFunctor hX ε₂ hε₂).obj x) ≫
      U.map (homOfLE <| by
        rw [cappedShiftFunctor_comp_obj hX hε₂ hε₁ x]
        exact (Subtype.ext (by simp [add_comm]) :
          (cappedShiftFunctor hX (ε₂ + ε₁) (add_nonneg hε₂ hε₁)).obj x =
            (cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂)).obj x).le)
  naturality_φ h := by
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc h]
    have h₁ : (cappedShiftFunctor hX ε₁ hε₁).map (homOfLE h) =
        homOfLE (cappedShiftFunctor_mono hX hε₁ h) := Subsingleton.elim _ _
    rw [h₁, I₂.naturality_φ_assoc (cappedShiftFunctor_mono hX hε₁ h), ← W.map_comp, ← W.map_comp]
    exact congrArg (I₁.φ _ ≫ I₂.φ _ ≫ W.map ·) (Subsingleton.elim _ _)
  naturality_ψ h := by
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc h]
    have h₂ : (cappedShiftFunctor hX ε₂ hε₂).map (homOfLE h) =
        homOfLE (cappedShiftFunctor_mono hX hε₂ h) := Subsingleton.elim _ _
    rw [h₂, I₁.naturality_ψ_assoc (cappedShiftFunctor_mono hX hε₂ h), ← U.map_comp, ← U.map_comp]
    exact congrArg (I₂.ψ _ ≫ I₁.ψ _ ≫ U.map ·) (Subsingleton.elim _ _)
  φ_ψ x := by
    have hc : (cappedShiftFunctor hX ε₂ hε₂).obj ((cappedShiftFunctor hX ε₁ hε₁).obj x) ≤
        (cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂)).obj x :=
      (cappedShiftFunctor_comp_obj hX hε₁ hε₂ x).le
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc hc, I₂.φ_ψ_assoc]
    have hm : (cappedShiftFunctor hX ε₂ hε₂).map (homOfLE hc) =
        homOfLE (cappedShiftFunctor_mono hX hε₂ hc) := Subsingleton.elim _ _
    rw [hm, I₁.naturality_ψ_assoc (cappedShiftFunctor_mono hX hε₂ hc),
      I₁.naturality_ψ_assoc ((le_cappedShiftFunctor_obj hX hε₂ _).trans
        (le_cappedShiftFunctor_obj hX hε₂ _)), I₁.φ_ψ_assoc]
    simp only [← U.map_comp]
    exact congrArg U.map (Subsingleton.elim _ _)
  ψ_φ x := by
    have hc : (cappedShiftFunctor hX ε₁ hε₁).obj ((cappedShiftFunctor hX ε₂ hε₂).obj x) ≤
        (cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂)).obj x := by
      rw [cappedShiftFunctor_comp_obj hX hε₂ hε₁ x]
      exact (Subtype.ext (by simp [add_comm]) :
        (cappedShiftFunctor hX (ε₂ + ε₁) (add_nonneg hε₂ hε₁)).obj x =
          (cappedShiftFunctor hX (ε₁ + ε₂) (add_nonneg hε₁ hε₂)).obj x).le
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc hc, I₁.ψ_φ_assoc]
    have hm : (cappedShiftFunctor hX ε₁ hε₁).map (homOfLE hc) =
        homOfLE (cappedShiftFunctor_mono hX hε₁ hc) := Subsingleton.elim _ _
    rw [hm, I₂.naturality_φ_assoc (cappedShiftFunctor_mono hX hε₁ hc),
      I₂.naturality_φ_assoc ((le_cappedShiftFunctor_obj hX hε₁ _).trans
        (le_cappedShiftFunctor_obj hX hε₁ _)), I₂.ψ_φ_assoc]
    simp only [← W.map_comp]
    exact congrArg W.map (Subsingleton.elim _ _)

/-- Right whiskering of a capped `ε`-interleaving along any functor `L : C ⥤ D`. -/
noncomputable def CappedInterleaving.whiskerRight {D : Type*} [Category* D] {U V : ↥X ⥤ C} {ε : ℝ}
    {hε : 0 ≤ ε} (I : CappedInterleaving hX U V hε) (L : C ⥤ D) :
    CappedInterleaving hX (U ⋙ L) (V ⋙ L) hε where
  φ x := L.map (I.φ x)
  ψ x := L.map (I.ψ x)
  naturality_φ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_φ h]
  naturality_ψ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_ψ h]
  φ_ψ x := by simp only [Functor.comp_map, ← L.map_comp, I.φ_ψ x]
  ψ_φ x := by simp only [Functor.comp_map, ← L.map_comp, I.ψ_φ x]

end CappedInterleavingCalculus

section CappedInterleavingDistance

/-- Extended capped interleaving distance in `ℝ≥0∞` between functors `U V : ↥X ⥤ C`, equal to `⊤`
when no capped `ε`-interleaving exists. -/
noncomputable def cappedInterleavingDist {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U V : ↥X ⥤ C) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ (ε : ℝ) (hε : 0 ≤ ε),
    d = ENNReal.ofReal ε ∧ Nonempty (CappedInterleaving hX U V hε)}

/-- Definitional unfolding of `cappedInterleavingDist`. -/
lemma cappedInterleavingDist_def {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U V : ↥X ⥤ C) :
    cappedInterleavingDist hX U V =
      sInf {d : ℝ≥0∞ | ∃ (ε : ℝ) (hε : 0 ≤ ε),
        d = ENNReal.ofReal ε ∧ Nonempty (CappedInterleaving hX U V hε)} := rfl

/-- Any capped `ε`-interleaving bounds `cappedInterleavingDist hX U V` above by `ofReal ε`. -/
theorem cappedInterleavingDist_le_of_interleaving {X : Set ℝ} {hX : IsCappedInterval X}
    {C : Type*} [Category* C] {U V : ↥X ⥤ C} {ε : ℝ} {hε : 0 ≤ ε}
    (I : CappedInterleaving hX U V hε) :
    cappedInterleavingDist hX U V ≤ ENNReal.ofReal ε :=
  sInf_le ⟨ε, hε, rfl, ⟨I⟩⟩

/-- Naturally isomorphic functors on `↥X` have capped interleaving distance `0`. -/
theorem cappedInterleavingDist_eq_zero_of_iso {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] {U V : ↥X ⥤ C} (e : U ≅ V) :
    cappedInterleavingDist hX U V = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa only [ENNReal.ofReal_zero] using
    cappedInterleavingDist_le_of_interleaving (CappedInterleaving.ofIso hX e)

/-- Self-distance under `cappedInterleavingDist` vanishes. -/
@[simp] theorem cappedInterleavingDist_self {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U : ↥X ⥤ C) : cappedInterleavingDist hX U U = 0 :=
  cappedInterleavingDist_eq_zero_of_iso hX (Iso.refl U)

/-- Symmetry of `cappedInterleavingDist`. -/
theorem cappedInterleavingDist_comm {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U V : ↥X ⥤ C) :
    cappedInterleavingDist hX U V = cappedInterleavingDist hX V U := by
  rw [cappedInterleavingDist_def, cappedInterleavingDist_def]
  congr 1; ext d
  exact ⟨fun ⟨ε, hε, hd, ⟨I⟩⟩ ↦ ⟨ε, hε, hd, ⟨I.symm⟩⟩,
    fun ⟨ε, hε, hd, ⟨I⟩⟩ ↦ ⟨ε, hε, hd, ⟨I.symm⟩⟩⟩

private lemma ennreal_le_add_sInf_aux {c a : ℝ≥0∞} {S : Set ℝ≥0∞} (h : ∀ b ∈ S, c ≤ a + b) :
    c ≤ a + sInf S := by
  by_contra! hlt
  generalize hs₀ : sInf S = s₀ at hlt
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hlt.ne_top le_self_add
  have hs : s₀ ≠ ⊤ := ne_top_of_le_ne_top hlt.ne_top le_add_self
  lift a to ℝ≥0 using ha; lift s₀ to ℝ≥0 using hs
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hlt
  have hlt_s : sInf S < ((s₀ + r : ℝ≥0) : ℝ≥0∞) := by
    rw [hs₀, ENNReal.coe_lt_coe]; exact lt_add_of_pos_right s₀ hr0
  obtain ⟨b, hbS, hb⟩ := sInf_lt_iff.mp hlt_s
  have hcb : c ≤ (a : ℝ≥0∞) + (s₀ : ℝ≥0∞) + (r : ℝ≥0∞) := calc
    c ≤ (a : ℝ≥0∞) + b := h b hbS
    _ ≤ (a : ℝ≥0∞) + ((s₀ + r : ℝ≥0) : ℝ≥0∞) := add_le_add_right hb.le (a : ℝ≥0∞)
    _ = (a : ℝ≥0∞) + (s₀ : ℝ≥0∞) + (r : ℝ≥0∞) := by rw [ENNReal.coe_add, ← add_assoc]
  exact not_le_of_gt hr hcb

/-- Triangle inequality for `cappedInterleavingDist`. -/
theorem cappedInterleavingDist_triangle {X : Set ℝ} (hX : IsCappedInterval X)
    {C : Type*} [Category* C] (U V W : ↥X ⥤ C) :
    cappedInterleavingDist hX U W ≤
      cappedInterleavingDist hX U V + cappedInterleavingDist hX V W := by
  rw [cappedInterleavingDist_def hX U V, cappedInterleavingDist_def hX V W, add_comm]
  refine ennreal_le_add_sInf_aux fun x hx ↦ ?_
  rcases hx with ⟨ε₁, hε₁, rfl, ⟨I₁⟩⟩
  rw [add_comm]
  refine ennreal_le_add_sInf_aux fun y hy ↦ ?_
  rcases hy with ⟨ε₂, hε₂, rfl, ⟨I₂⟩⟩
  rw [← ENNReal.ofReal_add hε₁ hε₂]
  exact cappedInterleavingDist_le_of_interleaving (I₁.trans I₂)

/-- Postcomposition with any functor `L : C ⥤ D` is 1-Lipschitz for `cappedInterleavingDist`. -/
theorem cappedInterleavingDist_whiskerRight_le {X : Set ℝ} (hX : IsCappedInterval X)
    {C D : Type*} [Category* C] [Category* D] (U V : ↥X ⥤ C) (L : C ⥤ D) :
    cappedInterleavingDist hX (U ⋙ L) (V ⋙ L) ≤ cappedInterleavingDist hX U V := by
  rw [cappedInterleavingDist_def hX U V, le_sInf_iff]
  rintro _ ⟨ε, hε, rfl, ⟨I⟩⟩
  exact cappedInterleavingDist_le_of_interleaving (I.whiskerRight L)

/-- `cappedInterleavingDist hX U V` equals `⊤` iff no capped `ε`-interleaving exists. -/
theorem cappedInterleavingDist_eq_top_iff {X : Set ℝ} {hX : IsCappedInterval X}
    {C : Type*} [Category* C] {U V : ↥X ⥤ C} :
    cappedInterleavingDist hX U V = ⊤ ↔
      ∀ (ε : ℝ) (hε : 0 ≤ ε), IsEmpty (CappedInterleaving hX U V hε) := by
  rw [cappedInterleavingDist_def, eq_top_iff, le_sInf_iff]
  refine ⟨fun h ε hε ↦ ⟨fun I ↦ ?_⟩, fun h _ ⟨ε, hε, _, ⟨I⟩⟩ ↦ ((h ε hε).false I).elim⟩
  exact (ENNReal.ofReal_lt_top (r := ε)).not_ge (h (ENNReal.ofReal ε) ⟨ε, hε, rfl, ⟨I⟩⟩)

end CappedInterleavingDistance

/-! ### Section 4: Order Isomorphism `Θ ≃o 𝕀` and Reparameterization of Interleavings -/

/-- Order isomorphism `cos : ↥angularInterval ≃o ↥unitHeightInterval` (`[-π, 0] ≃o [-1, 1]`) with
inverse `t ↦ -arccos t`. -/
noncomputable def cosOrderIso : ↥angularInterval ≃o ↥unitHeightInterval where
  toFun θ := ⟨Real.cos (θ : ℝ), Real.cos_mem_Icc (θ : ℝ)⟩
  invFun t := ⟨-Real.arccos (t : ℝ), ⟨by linarith [Real.arccos_le_pi (t : ℝ)],
    by linarith [Real.arccos_nonneg (t : ℝ)]⟩⟩
  left_inv θ := Subtype.ext <| by
    change -Real.arccos (Real.cos (θ : ℝ)) = (θ : ℝ)
    rw [← Real.cos_neg, Real.arccos_cos (by linarith [θ.2.2]) (by linarith [θ.2.1]), neg_neg]
  right_inv t := Subtype.ext <| by
    change Real.cos (-Real.arccos (t : ℝ)) = (t : ℝ)
    rw [Real.cos_neg, Real.cos_arccos t.2.1 t.2.2]
  map_rel_iff' {θ₁ θ₂} := by
    change Real.cos (θ₁ : ℝ) ≤ Real.cos (θ₂ : ℝ) ↔ (θ₁ : ℝ) ≤ (θ₂ : ℝ)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have ha := Real.arccos_le_arccos h
      rw [← Real.cos_neg (θ₁ : ℝ), ← Real.cos_neg (θ₂ : ℝ),
        Real.arccos_cos (by linarith [θ₂.2.2]) (by linarith [θ₂.2.1]),
        Real.arccos_cos (by linarith [θ₁.2.2]) (by linarith [θ₁.2.1])] at ha
      linarith
    · rw [← Real.cos_neg (θ₁ : ℝ), ← Real.cos_neg (θ₂ : ℝ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [θ₂.2.2]) (by linarith [θ₁.2.1])
        (by linarith)

/-- Underlying real evaluation of `cosOrderIso`. -/
@[simp, grind =] lemma cosOrderIso_apply_coe (θ : ↥angularInterval) :
    ((cosOrderIso θ : ↥unitHeightInterval) : ℝ) = Real.cos (θ : ℝ) := rfl

/-- Underlying real evaluation of `cosOrderIso.symm`. -/
@[simp, grind =] lemma cosOrderIso_symm_apply_coe (t : ↥unitHeightInterval) :
    ((cosOrderIso.symm t : ↥angularInterval) : ℝ) = -Real.arccos (t : ℝ) := rfl

/-- Covariant poset functor `↥angularInterval ⥤ ↥unitHeightInterval` sending `θ ↦ cos θ`. -/
noncomputable def cosFunctor : ↥angularInterval ⥤ ↥unitHeightInterval :=
  cosOrderIso.monotone.functor

/-- Object evaluation of `cosFunctor`. -/
@[simp, grind =] lemma cosFunctor_obj (θ : ↥angularInterval) :
    cosFunctor.obj θ = cosOrderIso θ := rfl

/-- Covariant poset functor `↥unitHeightInterval ⥤ ↥angularInterval` sending `t ↦ -arccos t`. -/
noncomputable def negArccosFunctor : ↥unitHeightInterval ⥤ ↥angularInterval :=
  cosOrderIso.symm.monotone.functor

/-- Object evaluation of `negArccosFunctor`. -/
@[simp, grind =] lemma negArccosFunctor_obj (t : ↥unitHeightInterval) :
    negArccosFunctor.obj t = cosOrderIso.symm t := rfl

/-- `cosFunctor` followed by `negArccosFunctor` equals `𝟭 ↥angularInterval`. -/
@[simp] theorem cosFunctor_comp_negArccosFunctor :
    cosFunctor ⋙ negArccosFunctor = 𝟭 ↥angularInterval :=
  CategoryTheory.Functor.ext (fun θ ↦ cosOrderIso.symm_apply_apply θ)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- `negArccosFunctor` followed by `cosFunctor` equals `𝟭 ↥unitHeightInterval`. -/
@[simp] theorem negArccosFunctor_comp_cosFunctor :
    negArccosFunctor ⋙ cosFunctor = 𝟭 ↥unitHeightInterval :=
  CategoryTheory.Functor.ext (fun t ↦ cosOrderIso.apply_symm_apply t)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Nonnegativity of `2 * sin(ε / 2)` for `0 ≤ ε ≤ π`. -/
lemma two_mul_sin_half_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε_pi : ε ≤ Real.pi) :
    0 ≤ 2 * Real.sin (ε / 2) :=
  mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))

/-- Nonnegativity of `2 * sin(min(ε, π) / 2)` for all `0 ≤ ε`. -/
lemma two_mul_sin_min_pi_half_nonneg {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ 2 * Real.sin (min ε Real.pi / 2) :=
  two_mul_sin_half_nonneg (le_min hε Real.pi_pos.le) (min_le_right _ _)

/-- Chord optimization bound on `Θ = [-π, 0]`: for `0 ≤ ε ≤ π` and any `θ ∈ Θ`,
`cos(T_ε(θ)) - cos(θ) ≤ 2 * sin(ε / 2)`. -/
theorem cos_cappedShift_sub_cos_le {ε : ℝ} (hε : 0 ≤ ε) (hε_pi : ε ≤ Real.pi)
    (θ : ↥angularInterval) :
    Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
        ↥angularInterval) : ℝ) -
      Real.cos (θ : ℝ) ≤ 2 * Real.sin (ε / 2) := by
  simp only [cappedShiftFunctor_obj_coe, sSup_angularInterval]
  have hsin_nonneg : 0 ≤ Real.sin (ε / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  rcases le_total ((θ : ℝ) + ε) 0 with hcap | hcap
  · rw [min_eq_left hcap]
    have hadd : Real.cos ((θ : ℝ) + ε) =
        Real.cos ((θ : ℝ) + ε / 2) * Real.cos (ε / 2) -
          Real.sin ((θ : ℝ) + ε / 2) * Real.sin (ε / 2) := by
      have hm₁ : (θ : ℝ) + ε = ((θ : ℝ) + ε / 2) + ε / 2 := by ring
      rw [hm₁, Real.cos_add]
    have hsub : Real.cos (θ : ℝ) =
        Real.cos ((θ : ℝ) + ε / 2) * Real.cos (ε / 2) +
          Real.sin ((θ : ℝ) + ε / 2) * Real.sin (ε / 2) := by
      have hm₂ : (θ : ℝ) = ((θ : ℝ) + ε / 2) - ε / 2 := by ring
      exact (congrArg Real.cos hm₂).trans (Real.cos_sub _ _)
    nlinarith [Real.neg_one_le_sin ((θ : ℝ) + ε / 2)]
  · rw [min_eq_right hcap, Real.cos_zero]
    have hcos_le : Real.cos ε ≤ Real.cos (θ : ℝ) := by
      rw [← Real.cos_neg (θ : ℝ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [θ.2.2]) hε_pi (by linarith)
    have hhalf : 1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
      have hsq := Real.sin_sq_add_cos_sq (ε / 2)
      have hdbl : Real.cos (ε / 2 + ε / 2) =
          Real.cos (ε / 2) * Real.cos (ε / 2) - Real.sin (ε / 2) * Real.sin (ε / 2) :=
        Real.cos_add _ _
      rw [add_halves] at hdbl
      nlinarith
    nlinarith [Real.sin_le_one (ε / 2)]

/-- Sharpness of `cos_cappedShift_sub_cos_le` at the symmetric midpoint `θ = -π / 2 - ε / 2`. -/
theorem cos_cappedShift_sub_cos_eq_at_midpoint {ε : ℝ} (hε : 0 ≤ ε) (hε_pi : ε ≤ Real.pi) :
    let θ : ↥angularInterval :=
      ⟨-Real.pi / 2 - ε / 2, ⟨by linarith, by linarith [Real.pi_pos]⟩⟩
    Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
        ↥angularInterval) : ℝ) -
      Real.cos (θ : ℝ) = 2 * Real.sin (ε / 2) := by
  intro θ; simp only [cappedShiftFunctor_obj_coe, sSup_angularInterval]
  have hcap : (θ : ℝ) + ε ≤ 0 := by change -Real.pi / 2 - ε / 2 + ε ≤ 0; linarith
  rw [min_eq_left hcap]
  change Real.cos (-Real.pi / 2 - ε / 2 + ε) - Real.cos (-Real.pi / 2 - ε / 2) =
    2 * Real.sin (ε / 2)
  have h₁ : -Real.pi / 2 - ε / 2 + ε = -(Real.pi / 2 - ε / 2) := by ring
  have h₂ : -Real.pi / 2 - ε / 2 = -(Real.pi / 2 + ε / 2) := by ring
  rw [h₁, h₂, Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two_sub, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

/-- Clamped chord optimization bound valid for all `0 ≤ ε`:
`cos(T_ε(θ)) - cos(θ) ≤ 2 * sin(min(ε, π) / 2)` for every `θ ∈ Θ`. -/
theorem cos_cappedShift_sub_cos_le_clamped {ε : ℝ} (hε : 0 ≤ ε) (θ : ↥angularInterval) :
    Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
        ↥angularInterval) : ℝ) -
      Real.cos (θ : ℝ) ≤ 2 * Real.sin (min ε Real.pi / 2) := by
  rcases le_total ε Real.pi with hε_pi | hpi_ε
  · rw [min_eq_left hε_pi]; exact cos_cappedShift_sub_cos_le hε hε_pi θ
  · rw [min_eq_right hpi_ε, Real.sin_pi_div_two]
    linarith [Real.cos_le_one (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
      ↥angularInterval) : ℝ), Real.neg_one_le_cos (θ : ℝ)]

/-- General reparameterization constructor transporting a capped `ε`-interleaving on `Θ` to a
capped `δ`-interleaving on `𝕀` whenever `cos(T_ε(θ)) - cos(θ) ≤ δ` on `Θ`. -/
noncomputable def CappedInterleaving.reparamOfBound
    {C : Type*} [Category* C] {U V : ↥angularInterval ⥤ C}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hbound : ∀ θ : ↥angularInterval,
      Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ :
          ↥angularInterval) : ℝ) - Real.cos (θ : ℝ) ≤ δ)
    (I : CappedInterleaving isCappedInterval_angularInterval U V hε) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) hδ := by
  have hstep : ∀ t : ↥unitHeightInterval,
      (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj (negArccosFunctor.obj t) ≤
        negArccosFunctor.obj
          ((cappedShiftFunctor isCappedInterval_unitHeightInterval δ hδ).obj t) := by
    intro t
    rw [negArccosFunctor_obj, negArccosFunctor_obj]
    refine (cosOrderIso.le_symm_apply).mpr (Subtype.coe_le_coe.mp ?_)
    have hb := hbound (cosOrderIso.symm t)
    have hct : Real.cos ((cosOrderIso.symm t : ↥angularInterval) : ℝ) = (t : ℝ) :=
      congrArg Subtype.val (cosOrderIso.apply_symm_apply t)
    change Real.cos (((cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj
      (cosOrderIso.symm t) : ↥angularInterval) : ℝ) ≤ min ((t : ℝ) + δ) (sSup unitHeightInterval)
    rw [sSup_unitHeightInterval]
    exact le_min (by linarith) (Real.cos_le_one _)
  refine
    { φ := fun t ↦ I.φ (negArccosFunctor.obj t) ≫ V.map (homOfLE (hstep t))
      ψ := fun t ↦ I.ψ (negArccosFunctor.obj t) ≫ U.map (homOfLE (hstep t))
      naturality_φ := fun {t₁ t₂} h ↦ ?_
      naturality_ψ := fun {t₁ t₂} h ↦ ?_
      φ_ψ := fun t ↦ ?_
      ψ_φ := fun t ↦ ?_ }
  · have hθ : negArccosFunctor.obj t₁ ≤ negArccosFunctor.obj t₂ :=
      (negArccosFunctor.map (homOfLE h)).le
    simp only [Functor.comp_map]
    rw [← homOfLE_leOfHom (negArccosFunctor.map (homOfLE h)), Category.assoc,
      I.naturality_φ_assoc hθ, ← V.map_comp, ← V.map_comp]
    exact congrArg (I.φ (negArccosFunctor.obj t₁) ≫ V.map ·) (Subsingleton.elim _ _)
  · have hθ : negArccosFunctor.obj t₁ ≤ negArccosFunctor.obj t₂ :=
      (negArccosFunctor.map (homOfLE h)).le
    simp only [Functor.comp_map]
    rw [← homOfLE_leOfHom (negArccosFunctor.map (homOfLE h)), Category.assoc,
      I.naturality_ψ_assoc hθ, ← U.map_comp, ← U.map_comp]
    exact congrArg (I.ψ (negArccosFunctor.obj t₁) ≫ U.map ·) (Subsingleton.elim _ _)
  · simp only [Functor.comp_map, Category.assoc]
    rw [I.naturality_ψ_assoc (hstep t), I.φ_ψ_assoc, ← U.map_comp, ← U.map_comp]
    exact congrArg U.map (Subsingleton.elim _ _)
  · simp only [Functor.comp_map, Category.assoc]
    rw [I.naturality_φ_assoc (hstep t), I.ψ_φ_assoc, ← V.map_comp, ← V.map_comp]
    exact congrArg V.map (Subsingleton.elim _ _)

/-- Reparameterization of capped interleavings from `Θ = [-π, 0]` to `𝕀 = [-1, 1]` for
`0 ≤ ε ≤ π` with shift `δ = 2 * sin(ε / 2)`. -/
noncomputable def CappedInterleaving.reparamToUnitHeight
    {C : Type*} [Category* C] {U V : ↥angularInterval ⥤ C}
    {ε : ℝ} (hε : 0 ≤ ε) (hε_pi : ε ≤ Real.pi)
    (I : CappedInterleaving isCappedInterval_angularInterval U V hε) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) (two_mul_sin_half_nonneg hε hε_pi) :=
  I.reparamOfBound hε (two_mul_sin_half_nonneg hε hε_pi) (cos_cappedShift_sub_cos_le hε hε_pi)

/-- Unconditional clamped reparameterization of capped interleavings for all `0 ≤ ε` with shift
`δ = 2 * sin(min(ε, π) / 2)`. -/
noncomputable def CappedInterleaving.reparamToUnitHeightClamped
    {C : Type*} [Category* C] {U V : ↥angularInterval ⥤ C}
    {ε : ℝ} (hε : 0 ≤ ε)
    (I : CappedInterleaving isCappedInterval_angularInterval U V hε) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) (two_mul_sin_min_pi_half_nonneg hε) :=
  I.reparamOfBound hε (two_mul_sin_min_pi_half_nonneg hε) (cos_cappedShift_sub_cos_le_clamped hε)

/-- Distance bound on `𝕀 = [-1, 1]` induced by a capped `ε`-interleaving (`0 ≤ ε ≤ π`) on `Θ`. -/
theorem cappedInterleavingDist_reparamToUnitHeight_le
    {C : Type*} [Category* C] {U V : ↥angularInterval ⥤ C}
    {ε : ℝ} (hε : 0 ≤ ε) (hε_pi : ε ≤ Real.pi)
    (I : CappedInterleaving isCappedInterval_angularInterval U V hε) :
    cappedInterleavingDist isCappedInterval_unitHeightInterval
        (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) ≤
      ENNReal.ofReal (2 * Real.sin (ε / 2)) :=
  cappedInterleavingDist_le_of_interleaving (I.reparamToUnitHeight hε hε_pi)

/-- Top endpoint `0 ∈ [-π, 0]` of `angularInterval`. -/
def angularTop : ↥angularInterval := ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩

/-- Underlying real value of `angularTop`. -/
@[simp] lemma angularTop_coe : (angularTop : ℝ) = 0 := rfl

/-- Full-interval persistence module on `Θ = [-π, 0]` over a field `𝓀`. -/
noncomputable abbrev reparamCounterexampleFull (𝓀 : Type u) [Field 𝓀] :
    IntervalPersistenceModule angularInterval 𝓀 :=
  CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)

/-- Top-singleton persistence module supported on `{0} ⊆ Θ = [-π, 0]` over a field `𝓀`. -/
noncomputable abbrev reparamCounterexampleTop (𝓀 : Type u) [Field 𝓀] :
    IntervalPersistenceModule angularInterval 𝓀 :=
  CategoryTheory.intervalModule 𝓀 ({angularTop} : Set ↥angularInterval)

/-- Whenever `π ≤ ε`, `reparamCounterexampleFull 𝓀` and `reparamCounterexampleTop 𝓀` are capped
`ε`-interleaved on `Θ = [-π, 0]`. -/
noncomputable def reparamCounterexampleInterleaving (𝓀 : Type u) [Field 𝓀]
    {ε : ℝ} (hpi : Real.pi ≤ ε) :
    CappedInterleaving isCappedInterval_angularInterval
      (reparamCounterexampleFull 𝓀) (reparamCounterexampleTop 𝓀)
      (Real.pi_pos.le.trans hpi) := by
  have hε : 0 ≤ ε := Real.pi_pos.le.trans hpi
  have hT : ∀ θ : ↥angularInterval,
      (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ ∈
        ({angularTop} : Set ↥angularInterval) := fun θ ↦ by
    rw [Set.mem_singleton_iff]; ext
    simp only [cappedShiftFunctor_obj_coe, sSup_angularInterval, angularTop_coe]
    exact min_eq_right (by linarith [θ.2.1])
  let mkConst {S : Set ↥angularInterval} [S.OrdConnected] {q : ↥angularInterval} (c : 𝓀) :
      (CategoryTheory.intervalModule 𝓀 S).obj q := fun _ ↦ c
  refine
    { φ := fun θ ↦ ModuleCat.ofHom
        { toFun := fun g ↦ mkConst (g ⟨Set.mem_univ θ⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      ψ := fun θ ↦
        (reparamCounterexampleTop 𝓀).map (homOfLE (Subtype.coe_le_coe.mp θ.2.2 : θ ≤ angularTop)) ≫
          ModuleCat.ofHom
            { toFun := fun g ↦ mkConst (g ⟨Set.mem_singleton angularTop⟩)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
      naturality_φ := fun {θ₁ θ₂} h ↦ ?_
      naturality_ψ := fun {θ₁ θ₂} h ↦ ?_
      φ_ψ := fun θ ↦ ?_
      ψ_φ := fun θ ↦ ?_ }
  · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
    let fT := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).map (homOfLE h)
    change (CategoryTheory.intervalModule 𝓀 Set.univ).map (homOfLE h) g ⟨Set.mem_univ θ₂⟩ =
      (CategoryTheory.intervalModule 𝓀 {angularTop}).map fT (mkConst (g ⟨Set.mem_univ θ₁⟩)) h₂
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ₁),
      CategoryTheory.intervalModule_map_apply_of_mem _ _ (hT θ₁)]
  · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
    have h₁ : θ₁ ≤ angularTop := Subtype.coe_le_coe.mp θ₁.2.2
    have h₂' : θ₂ ≤ angularTop := Subtype.coe_le_coe.mp θ₂.2.2
    have hcomp : homOfLE h ≫ homOfLE h₂' = homOfLE h₁ := Subsingleton.elim _ _
    let fT := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).map (homOfLE h)
    change ((reparamCounterexampleTop 𝓀).map (homOfLE h) ≫
        (reparamCounterexampleTop 𝓀).map (homOfLE h₂')) g ⟨Set.mem_singleton angularTop⟩ =
      (CategoryTheory.intervalModule 𝓀 Set.univ).map fT
        (mkConst ((reparamCounterexampleTop 𝓀).map (homOfLE h₁) g
          ⟨Set.mem_singleton angularTop⟩)) h₂
    rw [← (reparamCounterexampleTop 𝓀).map_comp, hcomp,
      CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ _)]
  · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
    let θ' := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ
    have hle : θ' ≤ angularTop := Subtype.coe_le_coe.mp θ'.2.2
    let f₂ := homOfLE ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ).trans
      (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ'))
    change (CategoryTheory.intervalModule 𝓀 {angularTop}).map (homOfLE hle)
        (mkConst (g ⟨Set.mem_univ θ⟩)) ⟨Set.mem_singleton angularTop⟩ =
      (CategoryTheory.intervalModule 𝓀 Set.univ).map f₂ g h₂
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (hT θ),
      CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ θ)]
  · by_cases hθ : θ ∈ ({angularTop} : Set ↥angularInterval)
    · refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h₂ ↦ ?_
      let θ' := (cappedShiftFunctor isCappedInterval_angularInterval ε hε).obj θ
      have hle : θ ≤ angularTop := Subtype.coe_le_coe.mp θ.2.2
      let f₂ := homOfLE ((le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ).trans
        (le_cappedShiftFunctor_obj isCappedInterval_angularInterval hε θ'))
      change (CategoryTheory.intervalModule 𝓀 {angularTop}).map (homOfLE hle) g
          ⟨Set.mem_singleton angularTop⟩ =
        (CategoryTheory.intervalModule 𝓀 {angularTop}).map f₂ g h₂
      rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ hθ,
        CategoryTheory.intervalModule_map_apply_of_mem _ _ hθ]
    · have : Subsingleton ((reparamCounterexampleTop 𝓀).obj θ) :=
        CategoryTheory.subsingleton_intervalModule_obj_of_notMem 𝓀 hθ
      refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ ?_
      rw [Subsingleton.elim g 0, map_zero, map_zero]

/-- On `𝕀 = [-1, 1]`, `negArccosFunctor ⋙ reparamCounterexampleFull 𝓀` and
`negArccosFunctor ⋙ reparamCounterexampleTop 𝓀` admit no capped `δ`-interleaving for `0 ≤ δ < 2`.
-/
theorem isEmpty_cappedInterleaving_reparamCounterexample_of_lt_two (𝓀 : Type u) [Field 𝓀]
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ < 2) :
    IsEmpty (CappedInterleaving isCappedInterval_unitHeightInterval
      (negArccosFunctor ⋙ reparamCounterexampleFull 𝓀)
      (negArccosFunctor ⋙ reparamCounterexampleTop 𝓀) hδ) where
  false I := by
    let t₀ : ↥unitHeightInterval := ⟨-1, ⟨le_rfl, by norm_num⟩⟩
    let t₁ : ↥unitHeightInterval :=
      (cappedShiftFunctor isCappedInterval_unitHeightInterval δ hδ).obj t₀
    have ht₁_lt : (t₁ : ℝ) < 1 := by
      simp only [t₁, t₀, cappedShiftFunctor_obj_coe, sSup_unitHeightInterval]
      exact min_lt_iff.mpr (Or.inl (by linarith))
    have hnotMem : negArccosFunctor.obj t₁ ∉ ({angularTop} : Set ↥angularInterval) := by
      rw [Set.mem_singleton_iff]; intro heq
      have hval : ((negArccosFunctor.obj t₁ : ↥angularInterval) : ℝ) = (angularTop : ℝ) :=
        congrArg Subtype.val heq
      rw [negArccosFunctor_obj, cosOrderIso_symm_apply_coe, angularTop_coe] at hval
      linarith [Real.arccos_pos.mpr ht₁_lt]
    have : Subsingleton ((negArccosFunctor ⋙ reparamCounterexampleTop 𝓀).obj t₁) :=
      CategoryTheory.subsingleton_intervalModule_obj_of_notMem 𝓀 hnotMem
    have hφ0 : I.φ t₀ = 0 := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have hcomp := I.φ_ψ t₀
    rw [hφ0, Limits.zero_comp] at hcomp
    let g₁ : (reparamCounterexampleFull 𝓀).obj (negArccosFunctor.obj t₀) := fun _ ↦ (1 : 𝓀)
    have heval :
        (CategoryTheory.intervalModule 𝓀 (Set.univ : Set ↥angularInterval)).map
          (negArccosFunctor.map (homOfLE ((le_cappedShiftFunctor_obj _ hδ t₀).trans
            (le_cappedShiftFunctor_obj _ hδ t₁)))) g₁ ⟨Set.mem_univ _⟩ = 0 :=
      congrFun (congrArg (fun m ↦ m g₁) hcomp.symm) ⟨Set.mem_univ _⟩
    rw [CategoryTheory.intervalModule_map_apply_of_mem _ _ (Set.mem_univ _)] at heval
    exact one_ne_zero heval

/-- Counterexample at `ε = 2π`: `reparamCounterexampleFull 𝓀` and `reparamCounterexampleTop 𝓀` are
`(2π)`-interleaved on `Θ` with `2 * sin((2π) / 2) = 0`, yet their reparameterizations to `𝕀` are
not `0`-interleaved. -/
theorem not_reparamToUnitHeight_two_pi (𝓀 : Type u) [Field 𝓀] :
    ∃ U V : IntervalPersistenceModule angularInterval 𝓀,
      Nonempty (CappedInterleaving isCappedInterval_angularInterval U V Real.two_pi_pos.le) ∧
      2 * Real.sin ((2 * Real.pi) / 2) = 0 ∧
      ¬ Nonempty (CappedInterleaving isCappedInterval_unitHeightInterval
        (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) (le_refl 0)) := by
  refine ⟨reparamCounterexampleFull 𝓀, reparamCounterexampleTop 𝓀,
    ⟨reparamCounterexampleInterleaving 𝓀 (by linarith [Real.pi_pos])⟩, ?_, fun ⟨I⟩ ↦
      (isEmpty_cappedInterleaving_reparamCounterexample_of_lt_two 𝓀 le_rfl zero_lt_two).false I⟩
  rw [mul_div_cancel_left₀ Real.pi two_ne_zero, Real.sin_pi, mul_zero]

/-- Counterexample in `ε ∈ (π, 2π)` at `ε = 3π / 2`: the modules are `(3π / 2)`-interleaved on `Θ`
with `δ = 2 * sin((3π / 2) / 2) = √2`, yet their reparameterizations to `𝕀` are not
`δ`-interleaved. -/
theorem not_reparamToUnitHeight_three_pi_div_two (𝓀 : Type u) [Field 𝓀] :
    let ε : ℝ := 3 * Real.pi / 2
    let δ : ℝ := 2 * Real.sin (ε / 2)
    ∃ (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (U V : IntervalPersistenceModule angularInterval 𝓀),
      Nonempty (CappedInterleaving isCappedInterval_angularInterval U V hε) ∧
      δ = √2 ∧
      ¬ Nonempty (CappedInterleaving isCappedInterval_unitHeightInterval
        (negArccosFunctor ⋙ U) (negArccosFunctor ⋙ V) hδ) := by
  intro ε δ
  have hε : 0 ≤ ε := by positivity
  have hδ_eq : δ = √2 := by
    change 2 * Real.sin ((3 * Real.pi / 2) / 2) = √2
    have hang : (3 * Real.pi / 2) / 2 = Real.pi - Real.pi / 4 := by ring
    rw [hang, Real.sin_pi_sub, Real.sin_pi_div_four]; ring
  have hδ : 0 ≤ δ := hδ_eq ▸ Real.sqrt_nonneg 2
  have hδ2 : δ < 2 := hδ_eq ▸ (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  refine ⟨hε, hδ, reparamCounterexampleFull 𝓀, reparamCounterexampleTop 𝓀,
    ⟨reparamCounterexampleInterleaving 𝓀
      (by change Real.pi ≤ 3 * Real.pi / 2; linarith [Real.pi_pos])⟩,
    hδ_eq, fun ⟨I⟩ ↦
      (isEmpty_cappedInterleaving_reparamCounterexample_of_lt_two 𝓀 hδ hδ2).false I⟩

/-! ### Section 5: Comma Projections, Pointwise Kan Extensions, and Cofinality -/

/-- Projection functor `U_d : G ↓ d ⥤ C` from the under comma category `CostructuredArrow G d`. -/
abbrev underCommaProj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (d : D) : CostructuredArrow G d ⥤ C :=
  CostructuredArrow.proj G d

/-- Projection functor `O_d : d ↓ G ⥤ C` from the over comma category `StructuredArrow d G`. -/
abbrev overCommaProj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (G : C ⥤ D) (d : D) : StructuredArrow d G ⥤ C :=
  StructuredArrow.proj d G

/-- Existence and colimit formula for the pointwise left Kan extension `Lan_G F`. -/
theorem exists_pointwiseLeftKanExtension
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [Limits.HasColimitsOfSize.{v₁, max u₁ v₂} E]
    (G : C ⥤ D) (F : C ⥤ E) :
    G.HasPointwiseLeftKanExtension F ∧
      (G.pointwiseLeftKanExtension F).IsLeftKanExtension (G.pointwiseLeftKanExtensionUnit F) ∧
      ∀ d : D, (G.pointwiseLeftKanExtension F).obj d = Limits.colimit (underCommaProj G d ⋙ F) :=
  ⟨inferInstance, inferInstance, fun _ ↦ rfl⟩

/-- Dual existence and limit formula for the pointwise right Kan extension `Ran_G F`. -/
theorem exists_pointwiseRightKanExtension
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] [Limits.HasLimitsOfSize.{v₁, max u₁ v₂} E]
    (G : C ⥤ D) (F : C ⥤ E) :
    G.HasPointwiseRightKanExtension F ∧
      (G.pointwiseRightKanExtension F).IsRightKanExtension
        (G.pointwiseRightKanExtensionCounit F) ∧
      ∀ d : D, (G.pointwiseRightKanExtension F).obj d = Limits.limit (overCommaProj G d ⋙ F) :=
  ⟨inferInstance, inferInstance, fun _ ↦ rfl⟩

section CenterKanExtension

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  (L : C ⥤ D) [L.Full] [L.Faithful] (F : C ⥤ E)

/-- Along a full and faithful functor `L : C ⥤ D`, `L.pointwiseLeftKanExtensionUnit F` is an
isomorphism. -/
theorem isIso_pointwiseLeftKanExtensionUnit [L.HasPointwiseLeftKanExtension F] :
    IsIso (L.pointwiseLeftKanExtensionUnit F) :=
  (L.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isIso_hom

/-- Along a full and faithful functor `L : C ⥤ D`, `L.pointwiseRightKanExtensionCounit F` is an
isomorphism. -/
theorem isIso_pointwiseRightKanExtensionCounit [L.HasPointwiseRightKanExtension F] :
    IsIso (L.pointwiseRightKanExtensionCounit F) :=
  (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom

/-- Restriction isomorphism `L ⋙ L.pointwiseLeftKanExtension F ≅ F` along full and faithful `L`. -/
noncomputable def pointwiseLeftKanRestrictionIso [L.HasPointwiseLeftKanExtension F] :
    L ⋙ L.pointwiseLeftKanExtension F ≅ F := by
  have := isIso_pointwiseLeftKanExtensionUnit L F
  exact (asIso (L.pointwiseLeftKanExtensionUnit F)).symm

/-- Restriction isomorphism `L ⋙ L.pointwiseRightKanExtension F ≅ F` along full and faithful `L`. -/
noncomputable def pointwiseRightKanRestrictionIso [L.HasPointwiseRightKanExtension F] :
    L ⋙ L.pointwiseRightKanExtension F ≅ F := by
  have := isIso_pointwiseRightKanExtensionCounit L F
  exact asIso (L.pointwiseRightKanExtensionCounit F)

/-- Canonical comparison natural transformation
`L.pointwiseLeftKanExtension F ⟶ L.pointwiseRightKanExtension F` along full and faithful `L`. -/
noncomputable def leftToRightKanNatTrans
    [L.HasPointwiseLeftKanExtension F] [L.HasPointwiseRightKanExtension F] :
    L.pointwiseLeftKanExtension F ⟶ L.pointwiseRightKanExtension F :=
  have := isIso_pointwiseRightKanExtensionCounit L F
  (L.pointwiseLeftKanExtension F).descOfIsLeftKanExtension
    (L.pointwiseLeftKanExtensionUnit F)
    (L.pointwiseRightKanExtension F)
    (inv (L.pointwiseRightKanExtensionCounit F))

/-- Cone-to-cocone characterization of `leftToRightKanNatTrans`: for `d : D`,
`g_- : CostructuredArrow L d`, and `g_+ : StructuredArrow d L`,
`colimit.ι _ g_- ≫ (leftToRightKanNatTrans L F).app d ≫ limit.π _ g_+ =
F.map (L.preimage (g_-.hom ≫ g_+.hom))`. -/
@[reassoc]
theorem colimit_ι_leftToRightKanNatTrans_limit_π
    [L.HasPointwiseLeftKanExtension F] [L.HasPointwiseRightKanExtension F]
    (d : D) (g_minus : CostructuredArrow L d) (g_plus : StructuredArrow d L) :
    Limits.colimit.ι (CostructuredArrow.proj L d ⋙ F) g_minus ≫
      (leftToRightKanNatTrans L F).app d ≫
      Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus =
        F.map (L.preimage (g_minus.hom ≫ g_plus.hom)) := by
  have := isIso_pointwiseRightKanExtensionCounit L F
  have hdesc : (leftToRightKanNatTrans L F).app d =
      Limits.colimit.desc (CostructuredArrow.proj L d ⋙ F)
        (L.costructuredArrowMapCocone F (L.pointwiseRightKanExtension F)
          (inv (L.pointwiseRightKanExtensionCounit F)) d) :=
    Functor.pointwiseLeftKanExtension_desc_app L F
      (L.pointwiseRightKanExtension F) (inv (L.pointwiseRightKanExtensionCounit F)) d
  have hι : Limits.colimit.ι (CostructuredArrow.proj L d ⋙ F) g_minus ≫
      (leftToRightKanNatTrans L F).app d =
        (inv (L.pointwiseRightKanExtensionCounit F)).app g_minus.left ≫
          (L.pointwiseRightKanExtension F).map g_minus.hom := by
    rw [hdesc]
    exact Limits.colimit.ι_desc
      (L.costructuredArrowMapCocone F (L.pointwiseRightKanExtension F)
        (inv (L.pointwiseRightKanExtensionCounit F)) d) g_minus
  have hmap : (L.pointwiseRightKanExtension F).map g_minus.hom ≫
      Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus =
        Limits.limit.π (StructuredArrow.proj (L.obj g_minus.left) L ⋙ F)
          ((StructuredArrow.map g_minus.hom).obj g_plus) := by
    rw [Functor.pointwiseRightKanExtension_map]
    exact Limits.limit.lift_π _ g_plus
  let u : g_minus.left ⟶ g_plus.right := L.preimage (g_minus.hom ≫ g_plus.hom)
  let φ : StructuredArrow.mk (𝟙 (L.obj g_minus.left)) ⟶
      (StructuredArrow.map g_minus.hom).obj g_plus :=
    StructuredArrow.homMk u (by simp [u])
  have hw := Limits.limit.w (StructuredArrow.proj (L.obj g_minus.left) L ⋙ F) φ
  dsimp [φ] at hw
  calc
    Limits.colimit.ι (CostructuredArrow.proj L d ⋙ F) g_minus ≫
        (leftToRightKanNatTrans L F).app d ≫
        Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus
      = (Limits.colimit.ι (CostructuredArrow.proj L d ⋙ F) g_minus ≫
          (leftToRightKanNatTrans L F).app d) ≫
        Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus := (Category.assoc _ _ _).symm
    _ = ((inv (L.pointwiseRightKanExtensionCounit F)).app g_minus.left ≫
          (L.pointwiseRightKanExtension F).map g_minus.hom) ≫
        Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus := by rw [hι]
    _ = (inv (L.pointwiseRightKanExtensionCounit F)).app g_minus.left ≫
        ((L.pointwiseRightKanExtension F).map g_minus.hom ≫
          Limits.limit.π (StructuredArrow.proj d L ⋙ F) g_plus) := Category.assoc _ _ _
    _ = (inv (L.pointwiseRightKanExtensionCounit F)).app g_minus.left ≫
        Limits.limit.π (StructuredArrow.proj (L.obj g_minus.left) L ⋙ F)
          ((StructuredArrow.map g_minus.hom).obj g_plus) := by rw [hmap]
    _ = (inv (L.pointwiseRightKanExtensionCounit F)).app g_minus.left ≫
        (L.pointwiseRightKanExtensionCounit F).app g_minus.left ≫ F.map u := by
      rw [← hw, ← Functor.pointwiseRightKanExtensionCounit_app]; rfl
    _ = F.map u := by
      rw [← Category.assoc, ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app,
        Category.id_comp]

/-- On objects in the image of `L`, `leftToRightKanNatTrans L F` is componentwise an isomorphism. -/
theorem isIso_leftToRightKanNatTrans_app_obj
    [L.HasPointwiseLeftKanExtension F] [L.HasPointwiseRightKanExtension F] (c : C) :
    IsIso ((leftToRightKanNatTrans L F).app (L.obj c)) := by
  have := isIso_pointwiseLeftKanExtensionUnit L F
  have := isIso_pointwiseRightKanExtensionCounit L F
  have hfac : (L.pointwiseLeftKanExtensionUnit F).app c ≫
      (leftToRightKanNatTrans L F).app (L.obj c) =
        (inv (L.pointwiseRightKanExtensionCounit F)).app c :=
    Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ c
  have heq : (leftToRightKanNatTrans L F).app (L.obj c) =
      inv ((L.pointwiseLeftKanExtensionUnit F).app c) ≫
        (inv (L.pointwiseRightKanExtensionCounit F)).app c := by
    rw [← hfac, IsIso.inv_hom_id_assoc]
  rw [heq]; infer_instance

private lemma isIso_image_ι_of_isIso [Limits.HasImages E] {X Y : E} (u : X ⟶ Y) [IsIso u] :
    IsIso (Limits.image.ι u) := by
  rw [← Limits.imageMonoIsoSource_hom_self u]
  infer_instance

private lemma isIso_factorThruImage_of_isIso [Limits.HasImages E] {X Y : E} (u : X ⟶ Y) [IsIso u] :
    IsIso (Limits.factorThruImage u) := by
  have : IsIso (Limits.image.ι u) := isIso_image_ι_of_isIso u
  have hfac : Limits.factorThruImage u = u ≫ inv (Limits.image.ι u) := by
    calc
      Limits.factorThruImage u
        = (Limits.factorThruImage u ≫ Limits.image.ι u) ≫ inv (Limits.image.ι u) := by
            rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = u ≫ inv (Limits.image.ι u) := by rw [Limits.image.fac]
  exact hfac ▸ inferInstance

section WithImages

variable [L.HasPointwiseLeftKanExtension F] [L.HasPointwiseRightKanExtension F]
  [Limits.HasImages E] [Limits.HasImageMaps E]

/-- Arrow diagram `D ⥤ Arrow E` sending `d : D` to `(leftToRightKanNatTrans L F).app d`. -/
noncomputable def leftToRightKanArrowFunctor : D ⥤ Arrow E where
  obj d := Arrow.mk ((leftToRightKanNatTrans L F).app d)
  map f := Arrow.homMk'
    ((L.pointwiseLeftKanExtension F).map f)
    ((L.pointwiseRightKanExtension F).map f)
    ((leftToRightKanNatTrans L F).naturality f)
  map_id d := by
    apply Arrow.hom_ext
    · exact (L.pointwiseLeftKanExtension F).map_id d
    · exact (L.pointwiseRightKanExtension F).map_id d
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (L.pointwiseLeftKanExtension F).map_comp f g
    · exact (L.pointwiseRightKanExtension F).map_comp f g

/-- Pointwise center Kan extension `D ⥤ E` of `F : C ⥤ E` along full and faithful `L : C ⥤ D`,
defined as the functorial image `leftToRightKanArrowFunctor L F ⋙ Limits.im`. -/
noncomputable def pointwiseCenterKanExtension : D ⥤ E :=
  leftToRightKanArrowFunctor L F ⋙ Limits.im

/-- Object evaluation of `pointwiseCenterKanExtension`. -/
@[simp, grind =] lemma pointwiseCenterKanExtension_obj (d : D) :
    (pointwiseCenterKanExtension L F).obj d =
      Limits.image ((leftToRightKanNatTrans L F).app d) := rfl

/-- Morphism action of `pointwiseCenterKanExtension`. -/
@[simp] lemma pointwiseCenterKanExtension_map {d₁ d₂ : D} (f : d₁ ⟶ d₂) :
    (pointwiseCenterKanExtension L F).map f =
      Limits.image.map (Arrow.homMk'
        ((L.pointwiseLeftKanExtension F).map f)
        ((L.pointwiseRightKanExtension F).map f)
        ((leftToRightKanNatTrans L F).naturality f)) := rfl

/-- Canonical natural transformation `Lan_L F ⟶ Center_L F`, given componentwise by
`Limits.factorThruImage`. -/
noncomputable def leftToCenterKanNatTrans :
    L.pointwiseLeftKanExtension F ⟶ pointwiseCenterKanExtension L F where
  app d := Limits.factorThruImage ((leftToRightKanNatTrans L F).app d)
  naturality {_ _} f :=
    (Limits.image.factor_map ((leftToRightKanArrowFunctor L F).map f)).symm

/-- Component at `d` of `leftToCenterKanNatTrans`. -/
@[simp, grind =] lemma leftToCenterKanNatTrans_app (d : D) :
    (leftToCenterKanNatTrans L F).app d =
      Limits.factorThruImage ((leftToRightKanNatTrans L F).app d) := rfl

/-- Canonical natural transformation `Center_L F ⟶ Ran_L F`, given componentwise by the
monomorphism `Limits.image.ι`. -/
noncomputable def centerToRightKanNatTrans :
    pointwiseCenterKanExtension L F ⟶ L.pointwiseRightKanExtension F where
  app d := Limits.image.ι ((leftToRightKanNatTrans L F).app d)
  naturality {_ _} f := Limits.image.map_ι ((leftToRightKanArrowFunctor L F).map f)

/-- Component at `d` of `centerToRightKanNatTrans`. -/
@[simp, grind =] lemma centerToRightKanNatTrans_app (d : D) :
    (centerToRightKanNatTrans L F).app d =
      Limits.image.ι ((leftToRightKanNatTrans L F).app d) := rfl

/-- Image factorization `Lan_L F ⟶ Center_L F ⟶ Ran_L F` of `leftToRightKanNatTrans L F`. -/
@[reassoc (attr := simp)]
theorem leftToCenter_comp_centerToRight :
    leftToCenterKanNatTrans L F ≫ centerToRightKanNatTrans L F =
      leftToRightKanNatTrans L F := by
  ext d
  exact Limits.image.fac ((leftToRightKanArrowFunctor L F).obj d).hom

/-- `centerToRightKanNatTrans L F` is a monomorphism in `D ⥤ E`. -/
theorem mono_centerToRightKanNatTrans : Mono (centerToRightKanNatTrans L F) := by
  have : ∀ d : D, Mono ((centerToRightKanNatTrans L F).app d) := fun d ↦
    inferInstanceAs (Mono (Limits.image.ι ((leftToRightKanArrowFunctor L F).obj d).hom))
  exact NatTrans.mono_of_mono_app (centerToRightKanNatTrans L F)

/-- When `E` has equalizers, `leftToCenterKanNatTrans L F` is an epimorphism in `D ⥤ E`. -/
theorem epi_leftToCenterKanNatTrans [Limits.HasEqualizers E] :
    Epi (leftToCenterKanNatTrans L F) := by
  have : ∀ d : D, Epi ((leftToCenterKanNatTrans L F).app d) := fun d ↦
    inferInstanceAs (Epi (Limits.factorThruImage ((leftToRightKanArrowFunctor L F).obj d).hom))
  exact NatTrans.epi_of_epi_app (leftToCenterKanNatTrans L F)

/-- On `L.obj c`, `centerToRightKanNatTrans L F` is an isomorphism. -/
theorem isIso_centerToRightKanNatTrans_app_obj (c : C) :
    IsIso ((centerToRightKanNatTrans L F).app (L.obj c)) := by
  have : IsIso ((leftToRightKanArrowFunctor L F).obj (L.obj c)).hom :=
    isIso_leftToRightKanNatTrans_app_obj L F c
  exact isIso_image_ι_of_isIso ((leftToRightKanArrowFunctor L F).obj (L.obj c)).hom

/-- On `L.obj c`, `leftToCenterKanNatTrans L F` is an isomorphism. -/
theorem isIso_leftToCenterKanNatTrans_app_obj (c : C) :
    IsIso ((leftToCenterKanNatTrans L F).app (L.obj c)) := by
  have : IsIso ((leftToRightKanArrowFunctor L F).obj (L.obj c)).hom :=
    isIso_leftToRightKanNatTrans_app_obj L F c
  exact isIso_factorThruImage_of_isIso ((leftToRightKanArrowFunctor L F).obj (L.obj c)).hom

/-- Restriction isomorphism `L ⋙ pointwiseCenterKanExtension L F ≅ F` along full and faithful `L`.
-/
noncomputable def pointwiseCenterKanRestrictionIso :
    L ⋙ pointwiseCenterKanExtension L F ≅ F := by
  have : ∀ c : C, IsIso ((Functor.whiskerLeft L (centerToRightKanNatTrans L F)).app c) :=
    fun c ↦ isIso_centerToRightKanNatTrans_app_obj L F c
  have : IsIso (Functor.whiskerLeft L (centerToRightKanNatTrans L F)) :=
    NatIso.isIso_of_isIso_app _
  exact asIso (Functor.whiskerLeft L (centerToRightKanNatTrans L F)) ≪≫
    pointwiseRightKanRestrictionIso L F

end WithImages

/-- Unconditional specialization of all three pointwise Kan extensions and their restriction
isomorphisms to `ModuleCat.{u} 𝓀` over small source and target categories `C, D : Type`. -/
theorem exists_three_kan_extensions_moduleCat
    {C D : Type} [SmallCategory C] [SmallCategory D]
    (L : C ⥤ D) [L.Full] [L.Faithful] (𝓀 : Type u) [Field 𝓀] (F : C ⥤ ModuleCat.{u} 𝓀) :
    Nonempty (L ⋙ L.pointwiseLeftKanExtension F ≅ F) ∧
      Nonempty (L ⋙ pointwiseCenterKanExtension L F ≅ F) ∧
      Nonempty (L ⋙ L.pointwiseRightKanExtension F ≅ F) :=
  ⟨⟨pointwiseLeftKanRestrictionIso L F⟩,
    ⟨pointwiseCenterKanRestrictionIso L F⟩,
    ⟨pointwiseRightKanRestrictionIso L F⟩⟩

end CenterKanExtension

section Cofinality

/-- A functor `H : A ⥤ B` is cofinal if `StructuredArrow b H` is nonempty and connected for all `b`.
-/
def IsCofinalFunctor {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (H : A ⥤ B) : Prop :=
  ∀ b : B, IsConnected (StructuredArrow b H)

/-- Definitional unfolding of `IsCofinalFunctor`. -/
lemma isCofinalFunctor_def {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (H : A ⥤ B) : IsCofinalFunctor H = ∀ b : B, IsConnected (StructuredArrow b H) := rfl

/-- Logical characterization of `IsCofinalFunctor`. -/
@[simp, grind =] lemma isCofinalFunctor_iff {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {H : A ⥤ B} :
    IsCofinalFunctor H ↔ ∀ b : B, IsConnected (StructuredArrow b H) := Iff.rfl

/-- Equivalence between `IsCofinalFunctor H` and `Functor.Final H`. -/
theorem isCofinalFunctor_iff_final {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (H : A ⥤ B) : IsCofinalFunctor H ↔ Functor.Final H :=
  ⟨fun h ↦ ⟨h⟩, fun h b ↦ h.out b⟩

/-- Along a cofinal functor `H : A ⥤ B`, `H ⋙ I` has a colimit iff `I` has a colimit. -/
theorem IsCofinalFunctor.hasColimit_iff {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
    {H : A ⥤ B} (hH : IsCofinalFunctor H) (I : B ⥤ C) :
    Limits.HasColimit (H ⋙ I) ↔ Limits.HasColimit I := by
  have : Functor.Final H := (isCofinalFunctor_iff_final H).mp hH
  exact Functor.Final.hasColimit_comp_iff H

/-- Canonical colimit isomorphism `colimit (H ⋙ I) ≅ colimit I` along a cofinal functor `H`. -/
noncomputable def cofinal_colimitIso {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {C : Type u₃} [Category.{v₃} C]
    {H : A ⥤ B} (hH : IsCofinalFunctor H) (I : B ⥤ C) [Limits.HasColimit I] :
    @Limits.colimit _ _ _ _ (H ⋙ I) ((hH.hasColimit_iff I).mpr inferInstance) ≅
      Limits.colimit I := by
  have : Functor.Final H := (isCofinalFunctor_iff_final H).mp hH
  exact Functor.Final.colimitIso H I

/-- Characterization of cofinality via `IsIso (Limits.colimit.pre I H)`. -/
theorem isCofinalFunctor_iff_isIso_colimit_pre
    {A B : Type v₁} [Category.{v₁} A] [Category.{v₁} B] (H : A ⥤ B) :
    IsCofinalFunctor H ↔
      ∀ (C : Type (v₁ + 1)) [Category.{v₁} C] (I : B ⥤ C)
        [Limits.HasColimit (H ⋙ I)] [Limits.HasColimit I],
        IsIso (Limits.colimit.pre I H) := by
  rw [isCofinalFunctor_iff_final, Functor.final_iff_isIso_colimit_pre]
  refine ⟨fun h C _ I _ _ ↦ ?_, fun h G ↦ h (Type v₁) G⟩
  have : Functor.Final H := (Functor.final_iff_isIso_colimit_pre H).mpr h
  infer_instance

end Cofinality

end Papers.arxiv_2507_22816
