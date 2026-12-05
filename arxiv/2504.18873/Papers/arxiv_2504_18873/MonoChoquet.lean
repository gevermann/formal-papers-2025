module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_18873.SetAlgebraMeasurable
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Order.Monotone

/-!
# Choquet Integrals for Increasing Setfunctions on Set-Algebras

This module develops monotone and submodular setfunctions on a set-algebra `(J, ℬ)`, their
canonical set extensions `upperInf` and `lowerSup` to all subsets of `J`, and the Choquet
integral `monoChoquetNonneg` / `monoChoquet` for increasing setfunctions on `Bd hℬ`.

Because superlevel sets `{x | t ≤ f x}` of a `ℬ`-measurable function need not lie in `ℬ` when
`ℬ` is only a set-algebra, Lovász replaces `φ` by its upper-infimum envelope `upperInf ℬ φ` or
lower-supremum envelope `lowerSup ℬ φ`. When `φ` is monotone increasing and `φ ∅ = 0`, these two
envelopes coincide almost everywhere along the superlevel sets of any `f : Bd hℬ`
(`upperInf_ae_eq_lowerSup`), and `upperInf ℬ φ` preserves submodularity (`isSubmodular_upperInf`)
whereas `lowerSup ℬ φ` does not in general (`not_isSubmodular_lowerSup_fin3PairAlgFun`).

The resulting Choquet functional `monoChoquet hℬ φ` is independent of the nonnegative shift `c`,
coincides with the classical σ-algebra Choquet formula when `ℬ` is the σ-algebra of measurable
sets, extends `φ` on indicators `Bd.indicator`, is linear in `φ`, monotone and positively
homogeneous in `f`, satisfies the duality identity
`monoChoquet hℬ φ (-f) = -monoChoquet hℬ (dualSetFn φ) f`,
and is `φ Set.univ`-Lipschitz in the supremum norm on `Bd hℬ`.

## Main declarations

- `Papers.arxiv_2504_18873.IsMonotoneOn`, `Papers.arxiv_2504_18873.IsSubmodularOn`,
  `Papers.arxiv_2504_18873.dualSetFn`: monotonicity, submodularity on set-algebras, and
  setfunction duality.
- `Papers.arxiv_2504_18873.upperInf`, `Papers.arxiv_2504_18873.lowerSup`,
  `Papers.arxiv_2504_18873.isSubmodular_upperInf`,
  `Papers.arxiv_2504_18873.not_isSubmodular_lowerSup_fin3PairAlgFun`: upper-infimum and
  lower-supremum extensions, submodularity preservation for `upperInf`, and `Fin 3`
  counterexample for `lowerSup`.
- `Papers.arxiv_2504_18873.upperInf_ae_eq_lowerSup`,
  `Papers.arxiv_2504_18873.upperInf_strict_ae_eq_lowerSup`: almost-everywhere agreement of the
  envelopes along superlevel and strict superlevel sets of `f : Bd hℬ`.
- `Papers.arxiv_2504_18873.monoChoquetNonneg`, `Papers.arxiv_2504_18873.monoChoquet`:
  Choquet integral for increasing setfunctions on `Bd hℬ` together with shift, indicator,
  linearity, monotonicity, positive homogeneity, negation duality, and Lipschitz properties.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex` Section 2 ("Choquet
integrals"):
- `EQ:CHOQ-DEF`, `EQ:WH-DEF`: `monoChoquetNonneg`, `monoChoquet`,
  `monoChoquet_eq_sub_of_nonneg`, `monoChoquet_eq_intervalIntegral`,
  `monoChoquet_eq_intervalIntegral_measurable`, `monoChoquet_indicator`.
- Upper-infimum and lower-supremum extensions (`main.tex` lines 403–410): `upperInf`, `lowerSup`,
  `isSubmodular_upperInf`, `fin3PairAlg`, `fin3PairAlgFun`,
  `not_isSubmodular_lowerSup_fin3PairAlgFun`.
- `LEM:SET-ALG-INT`: `upperInf_ae_eq_lowerSup`, `upperInf_strict_ae_eq_lowerSup`.
- Monotone base properties (`main.tex` lines 394–397 and 527–588): `monoChoquet_add_fn`,
  `monoChoquet_smul_fn`, `monoChoquetNonneg_mono_fn`, `monoChoquet_mono`,
  `monoChoquet_smul_fun_nonneg`, `monoChoquet_add_const`, `monoChoquet_neg`,
  `abs_monoChoquet_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Pointwise

namespace Papers.arxiv_2504_18873

section SetfunctionPredicates

/-- A real-valued setfunction `φ : Set J → ℝ` is monotone increasing on a family of sets `ℬ` if
`X ⊆ Y` implies `φ X ≤ φ Y` for all `X, Y ∈ ℬ`. -/
@[expose] def IsMonotoneOn {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  ∀ ⦃X Y : Set J⦄, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ X ≤ φ Y

/-- Definitional characterization of `IsMonotoneOn`. -/
theorem isMonotoneOn_def {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsMonotoneOn ℬ φ ↔ ∀ ⦃X Y : Set J⦄, X ∈ ℬ → Y ∈ ℬ → X ⊆ Y → φ X ≤ φ Y :=
  Iff.rfl

/-- Characterization of `IsMonotoneOn` with explicit subset quantifiers. -/
@[simp, grind =]
theorem isMonotoneOn_iff {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsMonotoneOn ℬ φ ↔ ∀ X ∈ ℬ, ∀ Y ∈ ℬ, X ⊆ Y → φ X ≤ φ Y :=
  ⟨fun h _ hX _ hY hXY ↦ h hX hY hXY, fun h _ _ hX hY hXY ↦ h _ hX _ hY hXY⟩

/-- The sum of two monotone setfunctions on `ℬ` is monotone on `ℬ`. -/
theorem IsMonotoneOn.add {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ}
    (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ) : IsMonotoneOn ℬ (φ + ψ) :=
  fun _ _ hX hY hXY ↦ add_le_add (hφ hX hY hXY) (hψ hX hY hXY)

/-- A nonnegative scalar multiple of a monotone setfunction on `ℬ` is monotone on `ℬ`. -/
theorem IsMonotoneOn.smul_nonneg {J : Type*} {ℬ : Set (Set J)} {c : ℝ} (hc : 0 ≤ c)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) : IsMonotoneOn ℬ (c • φ) :=
  fun _ _ hX hY hXY ↦ mul_le_mul_of_nonneg_left (hφ hX hY hXY) hc

/-- Every member of a set-algebra `ℬ` has value at most `φ Set.univ` under a monotone setfunction
on `ℬ`. -/
theorem IsMonotoneOn.le_univ {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X : Set J} (hX : X ∈ ℬ) :
    φ X ≤ φ Set.univ :=
  hφ hX hℬ.univ_mem (Set.subset_univ X)

/-- Every member of a set-algebra `ℬ` has value at least `φ ∅` under a monotone setfunction on
`ℬ`. -/
theorem IsMonotoneOn.empty_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X : Set J} (hX : X ∈ ℬ) :
    φ ∅ ≤ φ X :=
  hφ hℬ.empty_mem hX (Set.empty_subset X)

/-- The complement-dual `fun X ↦ φ Set.univ - φ (Set.univ \ X)` of a monotone setfunction on a
set-algebra `ℬ` is again monotone on `ℬ`. -/
theorem IsMonotoneOn.dual {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) :
    IsMonotoneOn ℬ (fun X ↦ φ Set.univ - φ (Set.univ \ X)) := by
  intro X Y hX hY hXY
  have hXc : Set.univ \ X ∈ ℬ := Set.compl_eq_univ_sdiff X ▸ hℬ.compl_mem hX
  have hYc : Set.univ \ Y ∈ ℬ := Set.compl_eq_univ_sdiff Y ▸ hℬ.compl_mem hY
  have hsub : Set.univ \ Y ⊆ Set.univ \ X := Set.sdiff_subset_sdiff_right hXY
  exact sub_le_sub_left (hφ hYc hXc hsub) (φ Set.univ)

/-- A real-valued setfunction `φ : Set J → ℝ` is submodular on a family of sets `ℬ` if
`φ (X ∪ Y) + φ (X ∩ Y) ≤ φ X + φ Y` for all `X, Y ∈ ℬ`. -/
@[expose] def IsSubmodularOn {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) : Prop :=
  ∀ ⦃X Y : Set J⦄, X ∈ ℬ → Y ∈ ℬ → φ (X ∪ Y) + φ (X ∩ Y) ≤ φ X + φ Y

/-- Definitional characterization of `IsSubmodularOn`. -/
theorem isSubmodularOn_def {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSubmodularOn ℬ φ ↔
      ∀ ⦃X Y : Set J⦄, X ∈ ℬ → Y ∈ ℬ → φ (X ∪ Y) + φ (X ∩ Y) ≤ φ X + φ Y :=
  Iff.rfl

/-- Characterization of `IsSubmodularOn` with explicit subset quantifiers. -/
@[simp, grind =]
theorem isSubmodularOn_iff {J : Type*} {ℬ : Set (Set J)} {φ : Set J → ℝ} :
    IsSubmodularOn ℬ φ ↔
      ∀ X ∈ ℬ, ∀ Y ∈ ℬ, φ (X ∪ Y) + φ (X ∩ Y) ≤ φ X + φ Y :=
  ⟨fun h _ hX _ hY ↦ h hX hY, fun h _ _ hX hY ↦ h _ hX _ hY⟩

/-- Submodularity on `Set.univ` coincides with `TauCeti.IsSubmodular` on `Set J`. -/
theorem isSubmodularOn_univ_iff {J : Type*} (φ : Set J → ℝ) :
    IsSubmodularOn Set.univ φ ↔ TauCeti.IsSubmodular φ :=
  ⟨fun h ↦ (TauCeti.isSubmodular_def φ).2 fun X Y ↦ h (Set.mem_univ X) (Set.mem_univ Y),
    fun h _ _ _ _ ↦ h.apply _ _⟩

/-- The sum of two submodular setfunctions on `ℬ` is submodular on `ℬ`. -/
theorem IsSubmodularOn.add {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ}
    (hφ : IsSubmodularOn ℬ φ) (hψ : IsSubmodularOn ℬ ψ) : IsSubmodularOn ℬ (φ + ψ) := by
  intro X Y hX hY
  have h1 := hφ hX hY
  have h2 := hψ hX hY
  simp only [Pi.add_apply]
  linarith

/-- A nonnegative scalar multiple of a submodular setfunction on `ℬ` is submodular on `ℬ`. -/
theorem IsSubmodularOn.smul_nonneg {J : Type*} {ℬ : Set (Set J)} {c : ℝ} (hc : 0 ≤ c)
    {φ : Set J → ℝ} (hφ : IsSubmodularOn ℬ φ) : IsSubmodularOn ℬ (c • φ) := by
  intro X Y hX hY
  have h1 := mul_le_mul_of_nonneg_left (hφ hX hY) hc
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Complementing the argument of a submodular setfunction on a set-algebra `ℬ` preserves
submodularity on `ℬ`. -/
theorem IsSubmodularOn.compl {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsSubmodularOn ℬ φ) :
    IsSubmodularOn ℬ (fun X ↦ φ (Set.univ \ X)) := by
  intro X Y hX hY
  have hXc : Set.univ \ X ∈ ℬ := Set.compl_eq_univ_sdiff X ▸ hℬ.compl_mem hX
  have hYc : Set.univ \ Y ∈ ℬ := Set.compl_eq_univ_sdiff Y ▸ hℬ.compl_mem hY
  have h1 := hφ hXc hYc
  have hun : Set.univ \ (X ∩ Y) = (Set.univ \ X) ∪ (Set.univ \ Y) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_inter_iff, Set.mem_union,
      true_and]; tauto
  have hin : Set.univ \ (X ∪ Y) = (Set.univ \ X) ∩ (Set.univ \ Y) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_inter_iff,
      true_and]; tauto
  dsimp only
  rw [hun, hin, add_comm (φ ((Set.univ \ X) ∩ (Set.univ \ Y)))]
  exact h1

/-- The dual setfunction `φ^*(X) = φ(J) - φ(J \ X)`. -/
@[expose] def dualSetFn {J : Type*} (φ : Set J → ℝ) (X : Set J) : ℝ :=
  φ Set.univ - φ (Set.univ \ X)

/-- Pointwise evaluation formula for `dualSetFn`. -/
theorem dualSetFn_apply {J : Type*} (φ : Set J → ℝ) (X : Set J) :
    dualSetFn φ X = φ Set.univ - φ (Set.univ \ X) :=
  rfl

@[simp] theorem dualSetFn_empty {J : Type*} (φ : Set J → ℝ) :
    dualSetFn φ ∅ = 0 := by
  simp [dualSetFn]

/-- Value of `dualSetFn φ` at `Set.univ`. -/
theorem dualSetFn_univ {J : Type*} (φ : Set J → ℝ) :
    dualSetFn φ Set.univ = φ Set.univ - φ ∅ := by
  simp [dualSetFn]

@[simp] theorem dualSetFn_univ_of_empty_eq_zero {J : Type*} {φ : Set J → ℝ}
    (hφ0 : φ ∅ = 0) : dualSetFn φ Set.univ = φ Set.univ := by
  simp [dualSetFn, hφ0]

/-- Pointwise evaluation of the double dual `dualSetFn (dualSetFn φ)`. -/
theorem dualSetFn_dualSetFn_apply {J : Type*} (φ : Set J → ℝ) (X : Set J) :
    dualSetFn (dualSetFn φ) X = φ X - φ ∅ := by
  have h : Set.univ \ (Set.univ \ X) = X := by ext x; simp
  simp only [dualSetFn, Set.sdiff_self, h]
  ring

@[simp] theorem dualSetFn_dualSetFn {J : Type*} {φ : Set J → ℝ} (hφ0 : φ ∅ = 0) :
    dualSetFn (dualSetFn φ) = φ := by
  ext X
  rw [dualSetFn_dualSetFn_apply, hφ0, sub_zero]

/-- `dualSetFn` commutes with pointwise addition of setfunctions. -/
theorem dualSetFn_add {J : Type*} (φ ψ : Set J → ℝ) :
    dualSetFn (φ + ψ) = dualSetFn φ + dualSetFn ψ := by
  ext X
  simp [dualSetFn]
  ring

/-- `dualSetFn` commutes with scalar multiplication of setfunctions. -/
theorem dualSetFn_smul {J : Type*} (c : ℝ) (φ : Set J → ℝ) :
    dualSetFn (c • φ) = c • dualSetFn φ := by
  ext X
  simp [dualSetFn]
  ring

/-- The dual setfunction `dualSetFn φ` of a monotone setfunction on a set-algebra `ℬ` is
monotone on `ℬ`. -/
theorem IsMonotoneOn.dualSetFn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) : IsMonotoneOn ℬ (dualSetFn φ) :=
  hφ.dual hℬ

end SetfunctionPredicates

section UpperInfLowerSup

/-- The upper-infimum extension `φ^\ui(X) = inf { φ(Y) | Y ∈ ℬ, X ⊆ Y }` of a setfunction
`φ` from `ℬ` to all subsets of `J`. -/
@[expose] noncomputable def upperInf {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ)
    (X : Set J) : ℝ :=
  sInf (φ '' {Y ∈ ℬ | X ⊆ Y})

/-- The lower-supremum extension `φ^\ls(X) = sup { φ(Y) | Y ∈ ℬ, Y ⊆ X }` of a setfunction
`φ` from `ℬ` to all subsets of `J`. -/
@[expose] noncomputable def lowerSup {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ)
    (X : Set J) : ℝ :=
  sSup (φ '' {Y ∈ ℬ | Y ⊆ X})

/-- Definitional characterization of `upperInf`. -/
theorem upperInf_def {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (X : Set J) :
    upperInf ℬ φ X = sInf (φ '' {Y ∈ ℬ | X ⊆ Y}) :=
  rfl

/-- Definitional characterization of `lowerSup`. -/
theorem lowerSup_def {J : Type*} (ℬ : Set (Set J)) (φ : Set J → ℝ) (X : Set J) :
    lowerSup ℬ φ X = sSup (φ '' {Y ∈ ℬ | Y ⊆ X}) :=
  rfl

private theorem upperInf_image_nonempty {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (X : Set J) : (φ '' {Y ∈ ℬ | X ⊆ Y}).Nonempty :=
  ⟨φ Set.univ, Set.univ, ⟨hℬ.univ_mem, Set.subset_univ X⟩, rfl⟩

private theorem lowerSup_image_nonempty {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (X : Set J) : (φ '' {Y ∈ ℬ | Y ⊆ X}).Nonempty :=
  ⟨φ ∅, ∅, ⟨hℬ.empty_mem, Set.empty_subset X⟩, rfl⟩

private theorem bddBelow_upperInf_image {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    BddBelow (φ '' {Y ∈ ℬ | X ⊆ Y}) :=
  ⟨φ ∅, by rintro _ ⟨Y, ⟨hY, _⟩, rfl⟩; exact hφ.empty_le hℬ hY⟩

private theorem bddAbove_lowerSup_image {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    BddAbove (φ '' {Y ∈ ℬ | Y ⊆ X}) :=
  ⟨φ Set.univ, by rintro _ ⟨Y, ⟨hY, _⟩, rfl⟩; exact hφ.le_univ hℬ hY⟩

/-- For any `Y ∈ ℬ` containing `X`, `upperInf ℬ φ X ≤ φ Y`. -/
theorem upperInf_le_of_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X Y : Set J} (hY : Y ∈ ℬ) (hXY : X ⊆ Y) :
    upperInf ℬ φ X ≤ φ Y :=
  csInf_le (bddBelow_upperInf_image hℬ hφ X) ⟨Y, ⟨hY, hXY⟩, rfl⟩

/-- For any `Y ∈ ℬ` contained in `X`, `φ Y ≤ lowerSup ℬ φ X`. -/
theorem le_lowerSup_of_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X Y : Set J} (hY : Y ∈ ℬ) (hYX : Y ⊆ X) :
    φ Y ≤ lowerSup ℬ φ X :=
  le_csSup (bddAbove_lowerSup_image hℬ hφ X) ⟨Y, ⟨hY, hYX⟩, rfl⟩

/-- If `c ≤ φ Y` for all `Y ∈ ℬ` with `X ⊆ Y`, then `c ≤ upperInf ℬ φ X`. -/
theorem le_upperInf {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} {X : Set J} {c : ℝ} (hc : ∀ Y ∈ ℬ, X ⊆ Y → c ≤ φ Y) :
    c ≤ upperInf ℬ φ X :=
  le_csInf (upperInf_image_nonempty hℬ φ X) <| by
    rintro _ ⟨Y, ⟨hY, hXY⟩, rfl⟩
    exact hc Y hY hXY

/-- If `φ Y ≤ c` for all `Y ∈ ℬ` with `Y ⊆ X`, then `lowerSup ℬ φ X ≤ c`. -/
theorem lowerSup_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} {X : Set J} {c : ℝ} (hc : ∀ Y ∈ ℬ, Y ⊆ X → φ Y ≤ c) :
    lowerSup ℬ φ X ≤ c :=
  csSup_le (lowerSup_image_nonempty hℬ φ X) <| by
    rintro _ ⟨Y, ⟨hY, hYX⟩, rfl⟩
    exact hc Y hY hYX

/-- For a monotone setfunction on a set-algebra `ℬ`, `lowerSup ℬ φ X ≤ upperInf ℬ φ X` for all
subsets `X`. -/
theorem lowerSup_le_upperInf {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    lowerSup ℬ φ X ≤ upperInf ℬ φ X :=
  lowerSup_le hℬ fun _ hY₁ hY₁X ↦ le_upperInf hℬ fun _ hY₂ hXY₂ ↦
    hφ hY₁ hY₂ (hY₁X.trans hXY₂)

/-- `upperInf ℬ φ` agrees with `φ` on members of `ℬ`. -/
theorem upperInf_eq_of_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X : Set J} (hX : X ∈ ℬ) :
    upperInf ℬ φ X = φ X :=
  le_antisymm (upperInf_le_of_mem hℬ hφ hX Subset.rfl)
    (le_upperInf hℬ fun _ hY hXY ↦ hφ hX hY hXY)

/-- `lowerSup ℬ φ` agrees with `φ` on members of `ℬ`. -/
theorem lowerSup_eq_of_mem {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) {X : Set J} (hX : X ∈ ℬ) :
    lowerSup ℬ φ X = φ X :=
  le_antisymm (lowerSup_le hℬ fun _ hY hYX ↦ hφ hY hX hYX)
    (le_lowerSup_of_mem hℬ hφ hX Subset.rfl)

/-- Every value of `lowerSup ℬ φ` is bounded below by `φ ∅`. -/
theorem empty_le_lowerSup {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    φ ∅ ≤ lowerSup ℬ φ X :=
  le_lowerSup_of_mem hℬ hφ hℬ.empty_mem (Set.empty_subset X)

/-- Every value of `upperInf ℬ φ` is bounded above by `φ Set.univ`. -/
theorem upperInf_le_univ {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    upperInf ℬ φ X ≤ φ Set.univ :=
  upperInf_le_of_mem hℬ hφ hℬ.univ_mem (Set.subset_univ X)

/-- `upperInf ℬ φ` is monotone on all subsets of `J`. -/
theorem monotone_upperInf {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) : Monotone (upperInf ℬ φ) := by
  intro X₁ X₂ hX
  exact le_upperInf hℬ fun Y hY hX₂Y ↦ upperInf_le_of_mem hℬ hφ hY (hX.trans hX₂Y)

/-- `lowerSup ℬ φ` is monotone on all subsets of `J`. -/
theorem monotone_lowerSup {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) : Monotone (lowerSup ℬ φ) := by
  intro X₁ X₂ hX
  exact lowerSup_le hℬ fun Y hY hYX₁ ↦ le_lowerSup_of_mem hℬ hφ hY (hYX₁.trans hX)

/-- `upperInf ℬ` is monotone with respect to pointwise order of setfunctions on `ℬ`. -/
theorem upperInf_mono_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hle : ∀ S ∈ ℬ, φ S ≤ ψ S) (X : Set J) :
    upperInf ℬ φ X ≤ upperInf ℬ ψ X :=
  le_upperInf hℬ fun Y hY hXY ↦ (upperInf_le_of_mem hℬ hφ hY hXY).trans (hle Y hY)

/-- `lowerSup ℬ` is monotone with respect to pointwise order of setfunctions on `ℬ`. -/
theorem lowerSup_mono_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hψ : IsMonotoneOn ℬ ψ) (hle : ∀ S ∈ ℬ, φ S ≤ ψ S) (X : Set J) :
    lowerSup ℬ φ X ≤ lowerSup ℬ ψ X :=
  lowerSup_le hℬ fun Y hY hYX ↦ (hle Y hY).trans (le_lowerSup_of_mem hℬ hψ hY hYX)

/-- `upperInf ℬ` commutes with nonnegative scalar multiplication. -/
theorem upperInf_smul_nonneg {J : Type*} (ℬ : Set (Set J)) {c : ℝ} (hc : 0 ≤ c)
    (φ : Set J → ℝ) (X : Set J) :
    upperInf ℬ (c • φ) X = c * upperInf ℬ φ X := by
  have himg : (c • φ) '' {Y ∈ ℬ | X ⊆ Y} = c • (φ '' {Y ∈ ℬ | X ⊆ Y}) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨Y, hY, hr⟩ ↦ ⟨φ Y, ⟨Y, hY, rfl⟩, hr⟩,
      fun ⟨_, ⟨Y, hY, rfl⟩, hr⟩ ↦ ⟨Y, hY, hr⟩⟩
  rw [upperInf_def, himg, Real.sInf_smul_of_nonneg hc, smul_eq_mul, upperInf_def]

/-- `lowerSup ℬ` commutes with nonnegative scalar multiplication. -/
theorem lowerSup_smul_nonneg {J : Type*} (ℬ : Set (Set J)) {c : ℝ} (hc : 0 ≤ c)
    (φ : Set J → ℝ) (X : Set J) :
    lowerSup ℬ (c • φ) X = c * lowerSup ℬ φ X := by
  have himg : (c • φ) '' {Y ∈ ℬ | Y ⊆ X} = c • (φ '' {Y ∈ ℬ | Y ⊆ X}) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨Y, hY, hr⟩ ↦ ⟨φ Y, ⟨Y, hY, rfl⟩, hr⟩,
      fun ⟨_, ⟨Y, hY, rfl⟩, hr⟩ ↦ ⟨Y, hY, hr⟩⟩
  rw [lowerSup_def, himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul, lowerSup_def]

/-- On a set-algebra `ℬ`, `upperInf ℬ` is additive on monotone setfunctions. -/
theorem upperInf_add {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ) (X : Set J) :
    upperInf ℬ (φ + ψ) X = upperInf ℬ φ X + upperInf ℬ ψ X := by
  refine le_antisymm ?_ ?_
  · have h1 : ∀ Y₂ ∈ ℬ, X ⊆ Y₂ →
        upperInf ℬ (φ + ψ) X - ψ Y₂ ≤ upperInf ℬ φ X := by
      intro Y₂ hY₂ hXY₂
      refine le_upperInf hℬ fun Y₁ hY₁ hXY₁ ↦ ?_
      have hle := upperInf_le_of_mem hℬ (hφ.add hψ) (hℬ.inter_mem hY₁ hY₂)
        (Set.subset_inter hXY₁ hXY₂)
      have hle1 : φ (Y₁ ∩ Y₂) ≤ φ Y₁ := hφ (hℬ.inter_mem hY₁ hY₂) hY₁ Set.inter_subset_left
      have hle2 : ψ (Y₁ ∩ Y₂) ≤ ψ Y₂ := hψ (hℬ.inter_mem hY₁ hY₂) hY₂ Set.inter_subset_right
      simp only [Pi.add_apply] at hle
      linarith
    have h2 : upperInf ℬ (φ + ψ) X - upperInf ℬ φ X ≤ upperInf ℬ ψ X :=
      le_upperInf hℬ fun Y₂ hY₂ hXY₂ ↦ by linarith [h1 Y₂ hY₂ hXY₂]
    linarith
  · refine le_upperInf hℬ fun Y hY hXY ↦ ?_
    exact add_le_add (upperInf_le_of_mem hℬ hφ hY hXY) (upperInf_le_of_mem hℬ hψ hY hXY)

/-- On a set-algebra `ℬ`, `lowerSup ℬ` is additive on monotone setfunctions. -/
theorem lowerSup_add {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ) (X : Set J) :
    lowerSup ℬ (φ + ψ) X = lowerSup ℬ φ X + lowerSup ℬ ψ X := by
  refine le_antisymm ?_ ?_
  · refine lowerSup_le hℬ fun Y hY hYX ↦ ?_
    exact add_le_add (le_lowerSup_of_mem hℬ hφ hY hYX) (le_lowerSup_of_mem hℬ hψ hY hYX)
  · have h1 : ∀ Y₂ ∈ ℬ, Y₂ ⊆ X →
        lowerSup ℬ φ X ≤ lowerSup ℬ (φ + ψ) X - ψ Y₂ := by
      intro Y₂ hY₂ hY₂X
      refine lowerSup_le hℬ fun Y₁ hY₁ hY₁X ↦ ?_
      have hle := le_lowerSup_of_mem hℬ (hφ.add hψ) (hℬ.union_mem hY₁ hY₂)
        (Set.union_subset hY₁X hY₂X)
      have hle1 : φ Y₁ ≤ φ (Y₁ ∪ Y₂) := hφ hY₁ (hℬ.union_mem hY₁ hY₂) Set.subset_union_left
      have hle2 : ψ Y₂ ≤ ψ (Y₁ ∪ Y₂) := hψ hY₂ (hℬ.union_mem hY₁ hY₂) Set.subset_union_right
      simp only [Pi.add_apply] at hle
      linarith
    have h2 : lowerSup ℬ ψ X ≤ lowerSup ℬ (φ + ψ) X - lowerSup ℬ φ X :=
      lowerSup_le hℬ fun Y₂ hY₂ hY₂X ↦ by linarith [h1 Y₂ hY₂ hY₂X]
    linarith

/-- Complementary duality relating `lowerSup` and `upperInf` of `dualSetFn`. -/
theorem lowerSup_compl_eq_dualSetFn_upperInf {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (X : Set J) :
    lowerSup ℬ φ Xᶜ = φ Set.univ - upperInf ℬ (dualSetFn φ) X := by
  refine le_antisymm ?_ ?_
  · refine lowerSup_le hℬ fun Z hZ hZXc ↦ ?_
    have hZc : Zᶜ ∈ ℬ := hℬ.compl_mem hZ
    have hXZc : X ⊆ Zᶜ := Set.subset_compl_comm.1 hZXc
    have hle := upperInf_le_of_mem hℬ (hφ.dualSetFn hℬ) hZc hXZc
    have heq : dualSetFn φ Zᶜ = φ Set.univ - φ Z := by simp [dualSetFn]
    linarith
  · have h1 : φ Set.univ - lowerSup ℬ φ Xᶜ ≤ upperInf ℬ (dualSetFn φ) X := by
      refine le_upperInf hℬ fun Y hY hXY ↦ ?_
      have hYc : Yᶜ ∈ ℬ := hℬ.compl_mem hY
      have hYcXc : Yᶜ ⊆ Xᶜ := Set.compl_subset_compl.2 hXY
      have hle := le_lowerSup_of_mem hℬ hφ hYc hYcXc
      have heq : dualSetFn φ Y = φ Set.univ - φ Yᶜ := by
        simp [dualSetFn, (Set.compl_eq_univ_sdiff Y).symm]
      linarith
    linarith

/-- If `φ` is monotone increasing and submodular on a set-algebra `ℬ`, then `upperInf ℬ φ` is
submodular on all subsets of `J`. -/
theorem isSubmodular_upperInf {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hsub : IsSubmodularOn ℬ φ) :
    TauCeti.IsSubmodular (upperInf ℬ φ) := by
  refine (TauCeti.isSubmodular_def (upperInf ℬ φ)).2 fun A B ↦ ?_
  have h1 : ∀ Y ∈ ℬ, B ⊆ Y →
      upperInf ℬ φ (A ∪ B) + upperInf ℬ φ (A ∩ B) - φ Y ≤ upperInf ℬ φ A := by
    intro Y hY hBY
    refine le_upperInf hℬ fun X hX hAX ↦ ?_
    have hU := upperInf_le_of_mem hℬ hφ (hℬ.union_mem hX hY) (Set.union_subset_union hAX hBY)
    have hI := upperInf_le_of_mem hℬ hφ (hℬ.inter_mem hX hY) (Set.inter_subset_inter hAX hBY)
    have hXY := hsub hX hY
    linarith
  have h2 : upperInf ℬ φ (A ∪ B) + upperInf ℬ φ (A ∩ B) - upperInf ℬ φ A ≤
      upperInf ℬ φ B :=
    le_upperInf hℬ fun Y hY hBY ↦ by linarith [h1 Y hY hBY]
  linarith

/-- A four-element set-algebra on `Fin 3` generated by `{0, 1}` and `{2}`. -/
@[expose] def fin3PairAlg : Set (Set (Fin 3)) :=
  {S | S = ∅ ∨ S = {0, 1} ∨ S = {2} ∨ S = Set.univ}

/-- A modular additive setfunction on `Fin 3` assigning weight `1` to `0` and `2`, and `0` to `1`.
-/
@[expose] noncomputable def fin3PairAlgFun (S : Set (Fin 3)) : ℝ := by
  classical
  exact (if (0 : Fin 3) ∈ S then 1 else 0) + (if (2 : Fin 3) ∈ S then 1 else 0)

private theorem fin3PairAlgFun_eq_indicator (S : Set (Fin 3)) :
    fin3PairAlgFun S = S.indicator (1 : Fin 3 → ℝ) 0 + S.indicator (1 : Fin 3 → ℝ) 2 := by
  classical
  simp only [fin3PairAlgFun, Set.indicator_apply, Pi.one_apply]

/-- `fin3PairAlg` is an algebra of sets on `Fin 3`. -/
theorem isSetAlgebra_fin3PairAlg : IsSetAlgebra fin3PairAlg where
  empty_mem := Or.inl rfl
  compl_mem S hS := by
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp)))
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp))
    · exact Or.inl (by simp)
  union_mem S T hS hT := by
    rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))

/-- `fin3PairAlgFun` is monotone increasing on `fin3PairAlg`. -/
theorem isMonotoneOn_fin3PairAlgFun : IsMonotoneOn fin3PairAlg fin3PairAlgFun := by
  intro X Y _ _ hXY
  have hle : ∀ a : Fin 3,
      X.indicator (1 : Fin 3 → ℝ) a ≤ Y.indicator (1 : Fin 3 → ℝ) a := fun a ↦
    Set.indicator_le_indicator_of_subset hXY (fun _ ↦ zero_le_one) a
  rw [fin3PairAlgFun_eq_indicator X, fin3PairAlgFun_eq_indicator Y]
  exact add_le_add (hle 0) (hle 2)

/-- `fin3PairAlgFun` is submodular on `fin3PairAlg`. -/
theorem isSubmodularOn_fin3PairAlgFun : IsSubmodularOn fin3PairAlg fin3PairAlgFun := by
  intro X Y _ _
  have heq : ∀ a : Fin 3,
      (X ∪ Y).indicator (1 : Fin 3 → ℝ) a + (X ∩ Y).indicator (1 : Fin 3 → ℝ) a =
        X.indicator (1 : Fin 3 → ℝ) a + Y.indicator (1 : Fin 3 → ℝ) a := by
    intro a
    by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;> simp [haX, haY]
  have h0 := heq 0
  have h2 := heq 2
  rw [fin3PairAlgFun_eq_indicator (X ∪ Y), fin3PairAlgFun_eq_indicator (X ∩ Y),
    fin3PairAlgFun_eq_indicator X, fin3PairAlgFun_eq_indicator Y]
  linarith

/-- `fin3PairAlgFun` vanishes on the empty set. -/
@[simp] theorem fin3PairAlgFun_empty : fin3PairAlgFun ∅ = 0 := by
  rw [fin3PairAlgFun_eq_indicator ∅]
  simp

/-- Unlike `upperInf`, the lower-supremum extension `lowerSup` need not preserve submodularity,
witnessed by `fin3PairAlgFun` on `fin3PairAlg` at `{0}` and `{1}`. -/
theorem not_isSubmodular_lowerSup_fin3PairAlgFun :
    ¬ TauCeti.IsSubmodular (lowerSup fin3PairAlg fin3PairAlgFun) := by
  intro hsub
  have hineq := hsub.apply ({0} : Set (Fin 3)) ({1} : Set (Fin 3))
  have hun : ({0} : Set (Fin 3)) ∪ {1} = {0, 1} := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  have hin : ({0} : Set (Fin 3)) ∩ {1} = ∅ := by
    ext x
    fin_cases x <;> simp
  have h01_mem : ({0, 1} : Set (Fin 3)) ∈ fin3PairAlg := Or.inr (Or.inl rfl)
  have hls_un : lowerSup fin3PairAlg fin3PairAlgFun ({0} ∪ {1}) = 1 := by
    rw [hun, lowerSup_eq_of_mem isSetAlgebra_fin3PairAlg isMonotoneOn_fin3PairAlgFun h01_mem,
      fin3PairAlgFun_eq_indicator {0, 1}]
    simp
  have hls_in : lowerSup fin3PairAlg fin3PairAlgFun ({0} ∩ {1}) = 0 := by
    rw [hin, lowerSup_eq_of_mem isSetAlgebra_fin3PairAlg isMonotoneOn_fin3PairAlgFun
      isSetAlgebra_fin3PairAlg.empty_mem, fin3PairAlgFun_empty]
  have hls_0 : lowerSup fin3PairAlg fin3PairAlgFun {0} ≤ 0 := by
    refine lowerSup_le isSetAlgebra_fin3PairAlg fun S hS hS0 ↦ ?_
    rcases hS with rfl | rfl | rfl | rfl
    · simp
    · exact absurd (hS0 (by simp : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)))) (by decide)
    · exact absurd (hS0 (by simp : (2 : Fin 3) ∈ ({2} : Set (Fin 3)))) (by decide)
    · exact absurd (hS0 (Set.mem_univ (1 : Fin 3))) (by decide)
  have hls_1 : lowerSup fin3PairAlg fin3PairAlgFun {1} ≤ 0 := by
    refine lowerSup_le isSetAlgebra_fin3PairAlg fun S hS hS1 ↦ ?_
    rcases hS with rfl | rfl | rfl | rfl
    · simp
    · exact absurd (hS1 (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)))) (by decide)
    · exact absurd (hS1 (by simp : (2 : Fin 3) ∈ ({2} : Set (Fin 3)))) (by decide)
    · exact absurd (hS1 (Set.mem_univ (0 : Fin 3))) (by decide)
  change lowerSup fin3PairAlg fin3PairAlgFun ({0} ∪ {1}) +
      lowerSup fin3PairAlg fin3PairAlgFun ({0} ∩ {1}) ≤
    lowerSup fin3PairAlg fin3PairAlgFun {0} + lowerSup fin3PairAlg fin3PairAlgFun {1} at hineq
  linarith

end UpperInfLowerSup

section SetAlgebraIntegral

private theorem superlevel_eq_univ_of_le {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    (f : Bd hℬ) {t : ℝ} (ht : t ≤ -‖f‖) : {x : J | t ≤ f x} = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
  exact ht.trans (abs_le.1 (f.abs_apply_le_norm x)).1

private theorem superlevel_eq_empty_of_lt {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    (f : Bd hℬ) {t : ℝ} (ht : ‖f‖ < t) : {x : J | t ≤ f x} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  have hle := (abs_le.1 (f.abs_apply_le_norm x)).2
  exact ht.not_ge (hx.trans hle)

/-- `t ↦ upperInf ℬ φ {x | t ≤ f x}` is antitone for any monotone setfunction `φ` on `ℬ`. -/
theorem upperInf_superlevel_antitone {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : J → ℝ) :
    Antitone (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ f x}) :=
  fun _ _ hst ↦ monotone_upperInf hℬ hφ fun _ hx ↦ hst.trans hx

/-- `t ↦ lowerSup ℬ φ {x | t ≤ f x}` is antitone for any monotone setfunction `φ` on `ℬ`. -/
theorem lowerSup_superlevel_antitone {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : J → ℝ) :
    Antitone (fun t : ℝ ↦ lowerSup ℬ φ {x | t ≤ f x}) :=
  fun _ _ hst ↦ monotone_lowerSup hℬ hφ fun _ hx ↦ hst.trans hx

/-- `t ↦ upperInf ℬ φ {x | t ≤ f x}` is interval integrable on any bounded interval. -/
theorem upperInf_superlevel_intervalIntegrable {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : Bd hℬ)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ f x}) volume a b :=
  (upperInf_superlevel_antitone hℬ hφ f).intervalIntegrable

/-- `t ↦ lowerSup ℬ φ {x | t ≤ f x}` is interval integrable on any bounded interval. -/
theorem lowerSup_superlevel_intervalIntegrable {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : Bd hℬ)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ lowerSup ℬ φ {x | t ≤ f x}) volume a b :=
  (lowerSup_superlevel_antitone hℬ hφ f).intervalIntegrable

private theorem upperInf_superlevel_le_lowerSup_sub {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : Bd hℬ)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    upperInf ℬ φ {x | t ≤ f x} ≤ lowerSup ℬ φ {x | t - ε ≤ f x} := by
  obtain ⟨A, hA, htA, hAs⟩ := f.measurable (sub_lt_self t hε)
  exact (upperInf_le_of_mem hℬ hφ hA htA).trans (le_lowerSup_of_mem hℬ hφ hA hAs)

/-- For a monotone setfunction `φ` on a set-algebra `ℬ` with `φ ∅ = 0` and any `f : Bd hℬ`,
`upperInf ℬ φ {x | t ≤ f x}` and `lowerSup ℬ φ {x | t ≤ f x}` agree for Lebesgue-almost every
`t : ℝ`. -/
theorem upperInf_ae_eq_lowerSup {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ f x}) =ᵐ[volume]
      (fun t : ℝ ↦ lowerSup ℬ φ {x | t ≤ f x}) := by
  let u : ℝ → ℝ := fun t ↦ upperInf ℬ φ {x | t ≤ f x}
  let l : ℝ → ℝ := fun t ↦ lowerSup ℬ φ {x | t ≤ f x}
  let C : ℝ := ‖f‖ + 1
  have hC_pos : 0 < C := by positivity
  have hC_le : -C ≤ C := by linarith
  have hu_int : ∀ a b, IntervalIntegrable u volume a b :=
    upperInf_superlevel_intervalIntegrable hℬ hφ f
  have hl_int : ∀ a b, IntervalIntegrable l volume a b :=
    lowerSup_superlevel_intervalIntegrable hℬ hφ f
  have huniv_nonneg : 0 ≤ φ Set.univ := hφ0 ▸ hφ.empty_le hℬ hℬ.univ_mem
  have hint_eps : ∀ ε : ℝ, 0 < ε →
      (∫ t in (-C)..C, u t) ≤ (∫ t in (-C)..C, l t) + ε * φ Set.univ := by
    intro ε hε
    have hl_shift_int : IntervalIntegrable (fun t ↦ l (t - ε)) volume (-C) C :=
      ((lowerSup_superlevel_antitone hℬ hφ f).comp_monotone
        (fun _ _ h ↦ sub_le_sub_right h ε)).intervalIntegrable
    have hmono1 : (∫ t in (-C)..C, u t) ≤ ∫ t in (-C)..C, l (t - ε) :=
      intervalIntegral.integral_mono hC_le (hu_int (-C) C) hl_shift_int
        fun t ↦ upperInf_superlevel_le_lowerSup_sub hℬ hφ f t hε
    have hcomp : (∫ t in (-C)..C, l (t - ε)) = ∫ t in (-C - ε)..(C - ε), l t :=
      intervalIntegral.integral_comp_sub_right l ε
    have hsplit1 : (∫ t in (-C - ε)..(C - ε), l t) =
        (∫ t in (-C - ε)..(-C), l t) + ∫ t in (-C)..(C - ε), l t :=
      (intervalIntegral.integral_add_adjacent_intervals (hl_int (-C - ε) (-C))
        (hl_int (-C) (C - ε))).symm
    have hsplit2 : (∫ t in (-C)..C, l t) =
        (∫ t in (-C)..(C - ε), l t) + ∫ t in (C - ε)..C, l t :=
      (intervalIntegral.integral_add_adjacent_intervals (hl_int (-C) (C - ε))
        (hl_int (C - ε) C)).symm
    have hleft : (∫ t in (-C - ε)..(-C), l t) = ε * φ Set.univ := by
      have hcongr : EqOn l (fun _ ↦ φ Set.univ) [[-C - ε, -C]] := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have h1 : t ≤ -C := ht.2
        have hC_eq : C = ‖f‖ + 1 := rfl
        have ht_le : t ≤ -‖f‖ := by linarith
        simp only [l, superlevel_eq_univ_of_le f ht_le,
          lowerSup_eq_of_mem hℬ hφ hℬ.univ_mem]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hright : 0 ≤ ∫ t in (C - ε)..C, l t :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun t ↦
        hφ0 ▸ empty_le_lowerSup hℬ hφ {x | t ≤ f x}
    linarith
  have hint_le : (∫ t in (-C)..C, u t) ≤ ∫ t in (-C)..C, l t := by
    by_cases hM : φ Set.univ = 0
    · simpa [hM] using hint_eps 1 zero_lt_one
    · have hM_pos : 0 < φ Set.univ := lt_of_le_of_ne huniv_nonneg (Ne.symm hM)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hε : 0 < δ / φ Set.univ := div_pos hδ hM_pos
      have hstep := hint_eps (δ / φ Set.univ) hε
      rwa [div_mul_cancel₀ δ hM] at hstep
  have hint_ge : (∫ t in (-C)..C, l t) ≤ ∫ t in (-C)..C, u t :=
    intervalIntegral.integral_mono hC_le (hl_int (-C) C) (hu_int (-C) C)
      fun t ↦ lowerSup_le_upperInf hℬ hφ {x | t ≤ f x}
  have hzero : (∫ t in (-C)..C, (u t - l t)) = 0 := by
    rw [intervalIntegral.integral_sub (hu_int (-C) C) (hl_int (-C) C)]
    linarith
  have hae_sub : (fun t ↦ u t - l t) =ᵐ[volume.restrict (Set.Ioc (-C) C)] 0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hC_le
      (Eventually.of_forall fun t ↦ sub_nonneg.2 (lowerSup_le_upperInf hℬ hφ _))
      ((hu_int (-C) C).sub (hl_int (-C) C))).1 hzero
  have hae_ioc : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-C) C → u t = l t := by
    filter_upwards [ae_imp_of_ae_restrict hae_sub] with t ht hmem
    exact sub_eq_zero.1 (ht hmem)
  filter_upwards [hae_ioc] with t ht
  by_cases hmem : t ∈ Set.Ioc (-C) C
  · exact ht hmem
  · simp only [Set.mem_Ioc, not_and, not_le] at hmem
    have hC_eq : C = ‖f‖ + 1 := rfl
    rcases le_or_gt t (-C) with hle | hgt
    · have hle' : t ≤ -‖f‖ := by linarith
      change upperInf ℬ φ {x | t ≤ f x} = lowerSup ℬ φ {x | t ≤ f x}
      rw [superlevel_eq_univ_of_le f hle', upperInf_eq_of_mem hℬ hφ hℬ.univ_mem,
        lowerSup_eq_of_mem hℬ hφ hℬ.univ_mem]
    · have h1 : C < t := hmem hgt
      have hlt : ‖f‖ < t := by linarith
      change upperInf ℬ φ {x | t ≤ f x} = lowerSup ℬ φ {x | t ≤ f x}
      rw [superlevel_eq_empty_of_lt f hlt, upperInf_eq_of_mem hℬ hφ hℬ.empty_mem,
        lowerSup_eq_of_mem hℬ hφ hℬ.empty_mem]

/-- For a monotone setfunction `φ` on a set-algebra `ℬ`, `upperInf ℬ φ {x | t < f x}` agrees
with `upperInf ℬ φ {x | t ≤ f x}` for Lebesgue-almost every `t : ℝ`. -/
theorem upperInf_strict_ae_eq {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (f : J → ℝ) :
    (fun t : ℝ ↦ upperInf ℬ φ {x | t < f x}) =ᵐ[volume]
      (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ f x}) := by
  let u : ℝ → ℝ := fun t ↦ upperInf ℬ φ {x | t ≤ f x}
  let uLt : ℝ → ℝ := fun t ↦ upperInf ℬ φ {x | t < f x}
  have hu_anti : Antitone u := upperInf_superlevel_antitone hℬ hφ f
  filter_upwards [hu_anti.countable_not_continuousAt.ae_notMem volume] with t ht
  rw [Classical.not_not] at ht
  have hle : uLt t ≤ u t :=
    monotone_upperInf hℬ hφ (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)
  have hge : u t ≤ uLt t := by
    have hlim : Tendsto u (𝓝[>] t) (𝓝 (u t)) := ht.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact monotone_upperInf hℬ hφ (Set.ofPred_subset_ofPred.2 fun _ hx ↦ hs.trans_le hx)
  exact le_antisymm hle hge

/-- For a monotone setfunction `φ` on a set-algebra `ℬ` with `φ ∅ = 0` and any `f : Bd hℬ`,
`upperInf ℬ φ {x | t < f x}` agrees with `lowerSup ℬ φ {x | t ≤ f x}` for Lebesgue-almost
every `t : ℝ`. -/
theorem upperInf_strict_ae_eq_lowerSup {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    (fun t : ℝ ↦ upperInf ℬ φ {x | t < f x}) =ᵐ[volume]
      (fun t : ℝ ↦ lowerSup ℬ φ {x | t ≤ f x}) :=
  (upperInf_strict_ae_eq hℬ hφ f).trans (upperInf_ae_eq_lowerSup hℬ hφ hφ0 f)

end SetAlgebraIntegral

section MonotoneChoquet

/-- The Choquet integral `∫₀^{‖f‖} φ^\ui({f ≥ t}) dt` of a bounded `ℬ`-measurable function
`f : Bd hℬ` (intended for `f ∈ bdNonneg hℬ`) with respect to an increasing setfunction `φ`. -/
noncomputable def monoChoquetNonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (f : Bd hℬ) : ℝ :=
  ∫ t in (0 : ℝ)..‖f‖, upperInf ℬ φ {x | t ≤ f x}

/-- Definitional characterization of `monoChoquetNonneg`. -/
theorem monoChoquetNonneg_def {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (f : Bd hℬ) :
    monoChoquetNonneg hℬ φ f = ∫ t in (0 : ℝ)..‖f‖, upperInf ℬ φ {x | t ≤ f x} := by
  rfl

/-- `monoChoquetNonneg hℬ φ f` can be computed over `0..C` for any `C ≥ ‖f‖` when `φ` is monotone
and `φ ∅ = 0`. -/
theorem monoChoquetNonneg_eq_intervalIntegral_of_le {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {C : ℝ} (hC : ‖f‖ ≤ C) :
    monoChoquetNonneg hℬ φ f = ∫ t in (0 : ℝ)..C, upperInf ℬ φ {x | t ≤ f x} := by
  let u : ℝ → ℝ := fun t ↦ upperInf ℬ φ {x | t ≤ f x}
  have hint1 := upperInf_superlevel_intervalIntegrable hℬ hφ f 0 ‖f‖
  have hint2 := upperInf_superlevel_intervalIntegrable hℬ hφ f ‖f‖ C
  have htail : (∫ t in ‖f‖..C, u t) = 0 := by
    rw [intervalIntegral.integral_of_le hC]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [u, superlevel_eq_empty_of_lt f ht.1,
      upperInf_eq_of_mem hℬ hφ hℬ.empty_mem, hφ0]
  rw [monoChoquetNonneg_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    htail, add_zero]

/-- `monoChoquetNonneg hℬ φ f` equals the improper Lebesgue integral over `(0, ∞)` when `φ` is
monotone and `φ ∅ = 0`. -/
theorem monoChoquetNonneg_eq_integral_Ioi {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    monoChoquetNonneg hℬ φ f = ∫ t in Set.Ioi (0 : ℝ), upperInf ℬ φ {x | t ≤ f x} := by
  let u : ℝ → ℝ := fun t ↦ upperInf ℬ φ {x | t ≤ f x}
  have hint1 : IntegrableOn u (Set.Ioc 0 ‖f‖) volume :=
    (upperInf_superlevel_intervalIntegrable hℬ hφ f 0 ‖f‖).1
  have htail_zero : Set.EqOn u (0 : ℝ → ℝ) (Set.Ioi ‖f‖) := fun t ht ↦ by
    simp only [u, superlevel_eq_empty_of_lt f ht,
      upperInf_eq_of_mem hℬ hφ hℬ.empty_mem, hφ0, Pi.zero_apply]
  have hint2 : IntegrableOn u (Set.Ioi ‖f‖) volume :=
    (integrableOn_zero.congr_fun htail_zero.symm measurableSet_Ioi)
  have htail : (∫ t in Set.Ioi ‖f‖, u t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ htail_zero ht
  have hunion := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2
  rw [Set.Ioc_union_Ioi_eq_Ioi (norm_nonneg f)] at hunion
  rw [monoChoquetNonneg_def, intervalIntegral.integral_of_le (norm_nonneg f), hunion, htail,
    add_zero]

/-- `monoChoquetNonneg hℬ φ f` can equivalently be defined using `lowerSup`. -/
theorem monoChoquetNonneg_eq_lowerSup {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    monoChoquetNonneg hℬ φ f = ∫ t in (0 : ℝ)..‖f‖, lowerSup ℬ φ {x | t ≤ f x} := by
  rw [monoChoquetNonneg_def]
  exact intervalIntegral.integral_congr_ae
    (ae_imp_of_ae_restrict (upperInf_ae_eq_lowerSup hℬ hφ hφ0 f).restrict)

/-- On a measurable space with `ℬ = {S | MeasurableSet S}`, `monoChoquetNonneg` reduces to the
classical Choquet integral `∫₀^{‖f‖} φ({f ≥ t}) dt`. -/
theorem monoChoquetNonneg_eq_measurable {J : Type*} [MeasurableSpace J]
    {hℬ : IsSetAlgebra {S : Set J | MeasurableSet S}} {φ : Set J → ℝ}
    (hφ : IsMonotoneOn {S : Set J | MeasurableSet S} φ) (f : Bd hℬ) :
    monoChoquetNonneg hℬ φ f = ∫ t in (0 : ℝ)..‖f‖, φ {x | t ≤ f x} := by
  have hm : Measurable (f : J → ℝ) := (isSetAlgebraMeasurable_measurableSet_iff f).1 f.measurable
  rw [monoChoquetNonneg_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact upperInf_eq_of_mem hℬ hφ (measurableSet_Ici.preimage hm)

private theorem monoChoquetNonneg_add_const_nonneg {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    {f : Bd hℬ} (hf : ∀ x, 0 ≤ f x) {d : ℝ} (hd : 0 ≤ d) :
    monoChoquetNonneg hℬ φ (f + Bd.const hℬ d) = monoChoquetNonneg hℬ φ f + d * φ Set.univ := by
  let R : ℝ := ‖f‖ + d
  have hnorm : ‖f + Bd.const hℬ d‖ ≤ R := by
    calc ‖f + Bd.const hℬ d‖ ≤ ‖f‖ + ‖Bd.const hℬ d‖ := norm_add_le f (Bd.const hℬ d)
      _ ≤ ‖f‖ + |d| := add_le_add le_rfl (Bd.norm_const_le hℬ d)
      _ = R := by rw [abs_of_nonneg hd]
  let u : ℝ → ℝ := fun s ↦ upperInf ℬ φ {x | s ≤ f x}
  have heq : (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ (f + Bd.const hℬ d) x}) =
      fun t ↦ u (t - d) := by
    ext t
    have hset : {x | t ≤ (f + Bd.const hℬ d) x} = {x | t - d ≤ f x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Bd.add_apply, Bd.const_apply]
      constructor <;> intro h <;> linarith
    simp only [u, hset]
  rw [monoChoquetNonneg_eq_intervalIntegral_of_le hℬ hφ hφ0 (f + Bd.const hℬ d) hnorm, heq,
    intervalIntegral.integral_comp_sub_right u d]
  have hR_sub : R - d = ‖f‖ := by dsimp [R]; ring
  rw [zero_sub, hR_sub]
  have hint1 := upperInf_superlevel_intervalIntegrable hℬ hφ f (-d) 0
  have hint2 := upperInf_superlevel_intervalIntegrable hℬ hφ f 0 ‖f‖
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : (∫ s in (-d)..0, u s) = d * φ Set.univ := by
    have hcongr : EqOn u (fun _ ↦ φ Set.univ) [[-d, 0]] := by
      intro s hs
      have hs0 : s ≤ 0 := ((Set.uIcc_of_le (neg_nonpos.2 hd)).symm ▸ hs).2
      have huniv : {x | s ≤ f x} = Set.univ :=
        Set.eq_univ_iff_forall.2 fun x ↦ hs0.trans (hf x)
      simp only [u, huniv, upperInf_eq_of_mem hℬ hφ hℬ.univ_mem]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_neg_eq_add, zero_add]
  rw [hneg, add_comm, monoChoquetNonneg_def]

/-- The Choquet extension `wh φ(f) = monoChoquetNonneg (f + ‖f‖) - ‖f‖ * φ(J)` of an increasing
setfunction `φ` to all bounded `ℬ`-measurable functions `f : Bd hℬ`. -/
noncomputable def monoChoquet {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (f : Bd hℬ) : ℝ :=
  monoChoquetNonneg hℬ φ (f + Bd.const hℬ ‖f‖) - ‖f‖ * φ Set.univ

/-- Definitional characterization of `monoChoquet`. -/
theorem monoChoquet_def {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) (f : Bd hℬ) :
    monoChoquet hℬ φ f =
      monoChoquetNonneg hℬ φ (f + Bd.const hℬ ‖f‖) - ‖f‖ * φ Set.univ := by
  rfl

/-- Shift independence of `monoChoquet`: for any `c : ℝ` with `0 ≤ f x + c` everywhere,
`monoChoquet hℬ φ f = monoChoquetNonneg hℬ φ (f + Bd.const hℬ c) - c * φ Set.univ`. -/
theorem monoChoquet_eq_sub_of_nonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ∀ x, 0 ≤ f x + c) :
    monoChoquet hℬ φ f =
      monoChoquetNonneg hℬ φ (f + Bd.const hℬ c) - c * φ Set.univ := by
  rw [monoChoquet_def]
  rcases le_total c ‖f‖ with hcn | hnc
  · have hd : 0 ≤ ‖f‖ - c := sub_nonneg.2 hcn
    have heq : f + Bd.const hℬ ‖f‖ = (f + Bd.const hℬ c) + Bd.const hℬ (‖f‖ - c) := by
      ext x; simp only [Bd.add_apply, Bd.const_apply]; ring
    have hnn : ∀ x, 0 ≤ (f + Bd.const hℬ c) x := fun x ↦ by simpa using hc x
    rw [heq, monoChoquetNonneg_add_const_nonneg hℬ hφ hφ0 hnn hd]
    ring
  · have hd : 0 ≤ c - ‖f‖ := sub_nonneg.2 hnc
    have heq : f + Bd.const hℬ c = (f + Bd.const hℬ ‖f‖) + Bd.const hℬ (c - ‖f‖) := by
      ext x; simp only [Bd.add_apply, Bd.const_apply]; ring
    have hnn : ∀ x, 0 ≤ (f + Bd.const hℬ ‖f‖) x := fun x ↦ by
      simp only [Bd.add_apply, Bd.const_apply]
      linarith [(abs_le.1 (f.abs_apply_le_norm x)).1]
    rw [heq, monoChoquetNonneg_add_const_nonneg hℬ hφ hφ0 hnn hd]
    ring

/-- Interval integral formula `∫_{-c}^c φ^\ui({f ≥ t}) dt - c φ(J)` for any `c ≥ ‖f‖`. -/
theorem monoChoquet_eq_intervalIntegral {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ‖f‖ ≤ c) :
    monoChoquet hℬ φ f =
      (∫ t in (-c)..c, upperInf ℬ φ {x | t ≤ f x}) - c * φ Set.univ := by
  have hc_nn : 0 ≤ c := (norm_nonneg f).trans hc
  have hnonneg : ∀ x, 0 ≤ f x + c := fun x ↦ by
    linarith [(abs_le.1 (f.abs_apply_le_norm x)).1]
  have hnorm : ‖f + Bd.const hℬ c‖ ≤ 2 * c := by
    calc ‖f + Bd.const hℬ c‖ ≤ ‖f‖ + ‖Bd.const hℬ c‖ := norm_add_le f (Bd.const hℬ c)
      _ ≤ c + |c| := add_le_add hc (Bd.norm_const_le hℬ c)
      _ = 2 * c := by rw [abs_of_nonneg hc_nn]; ring
  rw [monoChoquet_eq_sub_of_nonneg hℬ hφ hφ0 f hnonneg,
    monoChoquetNonneg_eq_intervalIntegral_of_le hℬ hφ hφ0 (f + Bd.const hℬ c) hnorm]
  have heq : (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ (f + Bd.const hℬ c) x}) =
      fun t ↦ upperInf ℬ φ {x | t - c ≤ f x} := by
    ext t
    have hset : {x | t ≤ (f + Bd.const hℬ c) x} = {x | t - c ≤ f x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Bd.add_apply, Bd.const_apply]
      constructor <;> intro h <;> linarith
    rw [hset]
  rw [heq, intervalIntegral.integral_comp_sub_right (fun s ↦ upperInf ℬ φ {x | s ≤ f x}) c,
    zero_sub]
  have h2c : 2 * c - c = c := by ring
  rw [h2c]

/-- Interval integral formula for `monoChoquet` using `lowerSup`. -/
theorem monoChoquet_eq_lowerSup_intervalIntegral {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ‖f‖ ≤ c) :
    monoChoquet hℬ φ f =
      (∫ t in (-c)..c, lowerSup ℬ φ {x | t ≤ f x}) - c * φ Set.univ := by
  rw [monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f hc]
  congr 1
  exact intervalIntegral.integral_congr_ae
    (ae_imp_of_ae_restrict (upperInf_ae_eq_lowerSup hℬ hφ hφ0 f).restrict)

/-- On a measurable space with `ℬ = {S | MeasurableSet S}`, `monoChoquet` equals the classical
signed Choquet integral `∫_{-c}^c φ({f ≥ t}) dt - c φ(J)` for any `c ≥ ‖f‖`. -/
theorem monoChoquet_eq_intervalIntegral_measurable {J : Type*} [MeasurableSpace J]
    {hℬ : IsSetAlgebra {S : Set J | MeasurableSet S}} {φ : Set J → ℝ}
    (hφ : IsMonotoneOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) {c : ℝ} (hc : ‖f‖ ≤ c) :
    monoChoquet hℬ φ f = (∫ t in (-c)..c, φ {x | t ≤ f x}) - c * φ Set.univ := by
  have hm : Measurable (f : J → ℝ) := (isSetAlgebraMeasurable_measurableSet_iff f).1 f.measurable
  rw [monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f hc]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact upperInf_eq_of_mem hℬ hφ (measurableSet_Ici.preimage hm)

/-- On nonnegative functions, `monoChoquet` coincides with `monoChoquetNonneg`. -/
theorem monoChoquet_of_nonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    {f : Bd hℬ} (hf : f ∈ bdNonneg hℬ) :
    monoChoquet hℬ φ f = monoChoquetNonneg hℬ φ f := by
  have hc : ∀ x, 0 ≤ f x + 0 := fun x ↦ by simpa using (mem_bdNonneg hℬ f).1 hf x
  rw [monoChoquet_eq_sub_of_nonneg hℬ hφ hφ0 f hc]
  have hadd : f + Bd.const hℬ 0 = f := by ext x; simp
  rw [hadd, zero_mul, sub_zero]

/-- `monoChoquet` vanishes at `0`. -/
@[simp] theorem monoChoquet_zero {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (φ : Set J → ℝ) : monoChoquet hℬ φ 0 = 0 := by
  have heq : (0 : Bd hℬ) + Bd.const hℬ ‖(0 : Bd hℬ)‖ = 0 := by ext x; simp
  rw [monoChoquet_def, monoChoquetNonneg_def, heq]
  simp

/-- Translation of `f` by a constant `a` shifts `monoChoquet hℬ φ` by `a * φ Set.univ`. -/
theorem monoChoquet_add_const {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) (a : ℝ) :
    monoChoquet hℬ φ (f + Bd.const hℬ a) = monoChoquet hℬ φ f + a * φ Set.univ := by
  let c : ℝ := ‖f‖ + |a|
  have hc1 : ∀ x, 0 ≤ (f + Bd.const hℬ a) x + c := fun x ↦ by
    simp only [Bd.add_apply, Bd.const_apply, c]
    linarith [(abs_le.1 (f.abs_apply_le_norm x)).1, (abs_le.1 (le_refl |a|)).1]
  have hc2 : ∀ x, 0 ≤ f x + (a + c) := fun x ↦ by
    simpa [Bd.add_apply, Bd.const_apply, add_assoc] using hc1 x
  have heq : (f + Bd.const hℬ a) + Bd.const hℬ c = f + Bd.const hℬ (a + c) := by
    ext x; simp; ring
  rw [monoChoquet_eq_sub_of_nonneg hℬ hφ hφ0 (f + Bd.const hℬ a) hc1, heq,
    monoChoquet_eq_sub_of_nonneg hℬ hφ hφ0 f hc2]
  ring

/-- `monoChoquet` evaluates a constant function `a` to `a * φ Set.univ`. -/
theorem monoChoquet_const {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (a : ℝ) :
    monoChoquet hℬ φ (Bd.const hℬ a) = a * φ Set.univ := by
  have heq : Bd.const hℬ a = 0 + Bd.const hℬ a := by ext x; simp
  rw [heq, monoChoquet_add_const hℬ hφ hφ0 0 a, monoChoquet_zero, zero_add]

/-- `monoChoquet` extends `φ` from `ℬ` via indicator functions `Bd.indicator hℬ S hS`. -/
theorem monoChoquet_indicator {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) {S : Set J} (hS : S ∈ ℬ) :
    monoChoquet hℬ φ (Bd.indicator hℬ S hS) = φ S := by
  have hf_nn : Bd.indicator hℬ S hS ∈ bdNonneg hℬ :=
    (mem_bdNonneg hℬ _).2 fun x ↦ by
      by_cases hx : x ∈ S <;> simp [Bd.indicator_apply, hx]
  rw [monoChoquet_of_nonneg hℬ hφ hφ0 hf_nn,
    monoChoquetNonneg_eq_intervalIntegral_of_le hℬ hφ hφ0 (Bd.indicator hℬ S hS)
      (Bd.norm_indicator_le_one hℬ S hS),
    intervalIntegral.integral_of_le zero_le_one]
  have hcongr : Set.EqOn (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ Bd.indicator hℬ S hS x})
      (fun _ ↦ φ S) (Set.Ioc 0 1) := by
    intro t ht
    have hset : {x | t ≤ Bd.indicator hℬ S hS x} = S := by
      ext x
      by_cases hx : x ∈ S <;> simp [Bd.indicator_apply, hx, ht.1.not_ge, ht.2]
    dsimp only
    rw [hset, upperInf_eq_of_mem hℬ hφ hS]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  simp

/-- Additivity of `monoChoquet` in the monotone setfunction `φ`. -/
theorem monoChoquet_add_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ)
    (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) (f : Bd hℬ) :
    monoChoquet hℬ (φ + ψ) f = monoChoquet hℬ φ f + monoChoquet hℬ ψ f := by
  have hadd0 : (φ + ψ) ∅ = 0 := by simp [hφ0, hψ0]
  rw [monoChoquet_eq_intervalIntegral hℬ (hφ.add hψ) hadd0 f le_rfl,
    monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f le_rfl,
    monoChoquet_eq_intervalIntegral hℬ hψ hψ0 f le_rfl]
  have hcongr : (fun t : ℝ ↦ upperInf ℬ (φ + ψ) {x | t ≤ f x}) =
      (fun t ↦ upperInf ℬ φ {x | t ≤ f x} + upperInf ℬ ψ {x | t ≤ f x}) := by
    ext t
    exact upperInf_add hℬ hφ hψ {x | t ≤ f x}
  rw [hcongr, intervalIntegral.integral_add
    (upperInf_superlevel_intervalIntegrable hℬ hφ f (-‖f‖) ‖f‖)
    (upperInf_superlevel_intervalIntegrable hℬ hψ f (-‖f‖) ‖f‖)]
  simp only [Pi.add_apply]
  ring

/-- Nonnegative homogeneity of `monoChoquet` in the monotone setfunction `φ`. -/
theorem monoChoquet_smul_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {c : ℝ} (hc : 0 ≤ c) {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    (f : Bd hℬ) :
    monoChoquet hℬ (c • φ) f = c * monoChoquet hℬ φ f := by
  have hsmul0 : (c • φ) ∅ = 0 := by simp [hφ0]
  rw [monoChoquet_eq_intervalIntegral hℬ (hφ.smul_nonneg hc) hsmul0 f le_rfl,
    monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f le_rfl]
  have hcongr : (fun t : ℝ ↦ upperInf ℬ (c • φ) {x | t ≤ f x}) =
      (fun t ↦ c * upperInf ℬ φ {x | t ≤ f x}) := by
    ext t
    exact upperInf_smul_nonneg ℬ hc φ {x | t ≤ f x}
  rw [hcongr, intervalIntegral.integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Monotonicity of `monoChoquetNonneg` with respect to pointwise order of monotone setfunctions
on `ℬ`. -/
theorem monoChoquetNonneg_mono_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ)
    (hle : ∀ S ∈ ℬ, φ S ≤ ψ S) (f : Bd hℬ) :
    monoChoquetNonneg hℬ φ f ≤ monoChoquetNonneg hℬ ψ f := by
  rw [monoChoquetNonneg_def, monoChoquetNonneg_def]
  exact intervalIntegral.integral_mono (norm_nonneg f)
    (upperInf_superlevel_intervalIntegrable hℬ hφ f 0 ‖f‖)
    (upperInf_superlevel_intervalIntegrable hℬ hψ f 0 ‖f‖)
    fun t ↦ upperInf_mono_fn hℬ hφ hle {x | t ≤ f x}

/-- On nonnegative functions `f ∈ bdNonneg hℬ`, `monoChoquet` is monotone with respect to
pointwise order of monotone setfunctions on `ℬ`. -/
theorem monoChoquet_mono_fn {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ ψ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hψ : IsMonotoneOn ℬ ψ)
    (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0) (hle : ∀ S ∈ ℬ, φ S ≤ ψ S)
    {f : Bd hℬ} (hf : f ∈ bdNonneg hℬ) :
    monoChoquet hℬ φ f ≤ monoChoquet hℬ ψ f := by
  rw [monoChoquet_of_nonneg hℬ hφ hφ0 hf, monoChoquet_of_nonneg hℬ hψ hψ0 hf]
  exact monoChoquetNonneg_mono_fn hℬ hφ hψ hle f

/-- Monotonicity of `monoChoquet hℬ φ` in the integrand `f : Bd hℬ`. -/
theorem monoChoquet_mono {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    {f g : Bd hℬ} (hfg : ∀ x, f x ≤ g x) :
    monoChoquet hℬ φ f ≤ monoChoquet hℬ φ g := by
  let c : ℝ := Max.max ‖f‖ ‖g‖
  rw [monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f (le_max_left ‖f‖ ‖g‖),
    monoChoquet_eq_intervalIntegral hℬ hφ hφ0 g (le_max_right ‖f‖ ‖g‖)]
  refine sub_le_sub_right ?_ (c * φ Set.univ)
  have hc_le : -c ≤ c := by
    have : 0 ≤ c := (norm_nonneg f).trans (le_max_left ‖f‖ ‖g‖)
    linarith
  exact intervalIntegral.integral_mono hc_le
    (upperInf_superlevel_intervalIntegrable hℬ hφ f (-c) c)
    (upperInf_superlevel_intervalIntegrable hℬ hφ g (-c) c)
    fun t ↦ monotone_upperInf hℬ hφ fun x hx ↦ hx.trans (hfg x)

/-- Positive homogeneity of `monoChoquet hℬ φ` in the integrand `f : Bd hℬ`. -/
theorem monoChoquet_smul_fun_nonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0)
    {c : ℝ} (hc : 0 ≤ c) (f : Bd hℬ) :
    monoChoquet hℬ φ (c • f) = c * monoChoquet hℬ φ f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hnorm : ‖c • f‖ ≤ c * ‖f‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc]
    rw [monoChoquet_eq_intervalIntegral hℬ hφ hφ0 (c • f) hnorm,
      monoChoquet_eq_intervalIntegral hℬ hφ hφ0 f le_rfl]
    let u : ℝ → ℝ := fun s ↦ upperInf ℬ φ {x | s ≤ f x}
    have heq : (fun t : ℝ ↦ upperInf ℬ φ {x | t ≤ (c • f) x}) = fun t ↦ u (t / c) := by
      ext t
      have hset : {x | t ≤ (c • f) x} = {x | t / c ≤ f x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Bd.smul_apply]
        exact (div_le_iff₀' hc_pos).symm
      rw [hset]
    rw [heq, intervalIntegral.integral_comp_div u hc_pos.ne']
    have ha : -(c * ‖f‖) / c = -‖f‖ := by field_simp [hc_pos.ne']
    have hb : (c * ‖f‖) / c = ‖f‖ := by field_simp [hc_pos.ne']
    rw [ha, hb, smul_eq_mul]
    ring

/-- Negation duality identity `monoChoquet hℬ φ (-f) = -monoChoquet hℬ (dualSetFn φ) f`. -/
theorem monoChoquet_neg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f : Bd hℬ) :
    monoChoquet hℬ φ (-f) = -monoChoquet hℬ (dualSetFn φ) f := by
  have hdual_mono : IsMonotoneOn ℬ (dualSetFn φ) := hφ.dualSetFn hℬ
  have hnorm : ‖-f‖ ≤ ‖f‖ := (norm_neg f).le
  rw [monoChoquet_eq_lowerSup_intervalIntegral hℬ hφ hφ0 (-f) hnorm,
    monoChoquet_eq_intervalIntegral hℬ hdual_mono (dualSetFn_empty φ) f le_rfl,
    dualSetFn_univ_of_empty_eq_zero hφ0]
  have heq : (fun t : ℝ ↦ lowerSup ℬ φ {x | t ≤ (-f) x}) =
      fun t ↦ φ Set.univ - upperInf ℬ (dualSetFn φ) {x | -t < f x} := by
    ext t
    have hset : {x | t ≤ (-f) x} = ({x | -t < f x})ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bd.neg_apply, not_lt]
      exact le_neg
    rw [hset, lowerSup_compl_eq_dualSetFn_upperInf hℬ hφ]
  have hint_strict : IntervalIntegrable
      (fun t : ℝ ↦ upperInf ℬ (dualSetFn φ) {x | -t < f x}) volume (-‖f‖) ‖f‖ := by
    have hmono : Monotone fun t : ℝ ↦ upperInf ℬ (dualSetFn φ) {x | -t < f x} := by
      intro t₁ t₂ ht
      exact monotone_upperInf hℬ hdual_mono fun x hx ↦ (neg_le_neg ht).trans_lt hx
    exact hmono.intervalIntegrable
  rw [heq, intervalIntegral.integral_sub intervalIntegrable_const hint_strict,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_neg (fun u ↦ upperInf ℬ (dualSetFn φ) {x | u < f x}),
    neg_neg]
  have hae : (∫ u in (-‖f‖)..‖f‖, upperInf ℬ (dualSetFn φ) {x | u < f x}) =
      ∫ u in (-‖f‖)..‖f‖, upperInf ℬ (dualSetFn φ) {x | u ≤ f x} :=
    intervalIntegral.integral_congr_ae
      (ae_imp_of_ae_restrict (upperInf_strict_ae_eq hℬ hdual_mono f).restrict)
  rw [hae]
  ring

/-- `monoChoquet hℬ φ` is `φ Set.univ`-Lipschitz with respect to the supremum norm on `Bd hℬ`. -/
theorem abs_monoChoquet_sub_le {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set J → ℝ} (hφ : IsMonotoneOn ℬ φ) (hφ0 : φ ∅ = 0) (f g : Bd hℬ) :
    |monoChoquet hℬ φ f - monoChoquet hℬ φ g| ≤ φ Set.univ * ‖f - g‖ := by
  have hle : ∀ x, f x ≤ (g + Bd.const hℬ ‖f - g‖) x := fun x ↦ by
    have h := (abs_le.1 ((f - g).abs_apply_le_norm x)).2
    simp only [Bd.sub_apply] at h
    simp only [Bd.add_apply, Bd.const_apply]
    linarith
  have hge : ∀ x, (g + Bd.const hℬ (-‖f - g‖)) x ≤ f x := fun x ↦ by
    have h := (abs_le.1 ((f - g).abs_apply_le_norm x)).1
    simp only [Bd.sub_apply] at h
    simp only [Bd.add_apply, Bd.const_apply]
    linarith
  have hub : monoChoquet hℬ φ f ≤ monoChoquet hℬ φ g + ‖f - g‖ * φ Set.univ := by
    calc monoChoquet hℬ φ f ≤ monoChoquet hℬ φ (g + Bd.const hℬ ‖f - g‖) :=
          monoChoquet_mono hℬ hφ hφ0 hle
      _ = monoChoquet hℬ φ g + ‖f - g‖ * φ Set.univ :=
          monoChoquet_add_const hℬ hφ hφ0 g ‖f - g‖
  have hlb : monoChoquet hℬ φ g - ‖f - g‖ * φ Set.univ ≤ monoChoquet hℬ φ f := by
    calc monoChoquet hℬ φ g - ‖f - g‖ * φ Set.univ =
          monoChoquet hℬ φ g + (-‖f - g‖) * φ Set.univ := by ring
      _ = monoChoquet hℬ φ (g + Bd.const hℬ (-‖f - g‖)) :=
          (monoChoquet_add_const hℬ hφ hφ0 g (-‖f - g‖)).symm
      _ ≤ monoChoquet hℬ φ f := monoChoquet_mono hℬ hφ hφ0 hge
  rw [abs_sub_le_iff, mul_comm (φ Set.univ) ‖f - g‖]
  exact ⟨by linarith, by linarith⟩

end MonotoneChoquet

end Papers.arxiv_2504_18873
