module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean
public import Mathlib.Data.Fintype.Card

import PaperLib.Algebra.Order.LatticeGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous Algebras, Continuous Chains, Duals, Examples, Non-Examples, and Dyadic Subalgebra

This module formalizes the foundational algebraic theory of continuous algebras in Lean with
standard axioms:

1. **Continuous algebras (`ContinuousAlgebra`)**: MV-algebras equipped with a unary halving-type
   operator `κ : A → A` satisfying `κ x = x ⊕ ¬κ x` and `(¬κ x ⊕ κ y) ⊕ ¬(¬x ⊕ y) = ¬0`, together
   with instance extensionality and universe lifting (`ULift.instContinuousAlgebra`).
2. **Universal $\ell$-group bridge**: in any `MVAlgebra A`, `u = x ⊕ ¬u` holds if and only if its
   image in `PseudoMVAlgebra.UniversalGroup A` satisfies `ι u + ι u = u_A + ι x`. Hence solutions
   to `u = x ⊕ ¬u` are unique (`c7_unique`), `u = x ⊕ ¬u` automatically implies subadditivity
   (`c8_of_c7`, `ContinuousAlgebra.ofC7`), and every `MVHom` between continuous algebras preserves
   `κ` (`mvHom_map_kappa`).
3. **Equational and order calculus**: basic MV-algebraic properties, the induced partial order
   `MVAlgebra.mvLe`, monotonicity, injectivity, and square identities for `κ`, and continuous
   chains (`IsContinuousChain`).
4. **De Morgan dual continuous algebra (`DualContinuous`)**: equipping `A` with `(⊙, ¬, 1, ¬κ¬)`
   yields a continuous algebra whose operator `dualKappa x = ¬κ(¬x)` is the unique partial half of
   `x` (`dualKappa x ⊥ dualKappa x` and `dualKappa x ⊕ dualKappa x = x`) in `A`.
5. **Canonical unit-interval models and products**: the standard continuous chain on
   `Set.Icc (0 : ℝ) 1` with `κ x = (x + 1) / 2`, its dual `UnitIntervalDual` (`[1, 0]`) with
   `x ⊙ y = max 0 (x + y - 1)` and `κ' x = x / 2` isomorphic via `x ↦ 1 - x`, and binary products
   (`instContinuousAlgebraProd`) witnessing that `[0, 1] × [0, 1]` is not a continuous chain.
6. **Non-examples**: Boolean MV-algebras (`Bool` and general nontrivial Boolean algebras), the
   rational multiplicative interval `[1, 2] ∩ ℚ` (`RatMulInterval`), every finite Łukasiewicz
   chain `LukasiewiczChain n` of length `n + 1` (`n ≥ 1`), and Chang's non-Archimedean MV-chain of
   infinitesimals (`MVAlgebra.ChangChain`, failing both at `0` and at `MVAlgebra.ChangChain.eps`).
7. **Continuous subalgebras and dyadic rationals (`ContinuousSubalgebra`, `dyadicSubalgebra`)**:
   the smallest continuous subalgebra of `Set.Icc (0 : ℝ) 1` containing `{0, 1}` is
   `{a / 2^b | 0 ≤ a ≤ 2^b}`.

## Main declarations

- `Papers.arxiv_2501_13114.ContinuousAlgebra`,
  `Papers.arxiv_2501_13114.ContinuousAlgebra.ext_inst`,
  `Papers.arxiv_2501_13114.ULift.instContinuousAlgebra`.
- `Papers.arxiv_2501_13114.universalUnitIntervalEquiv_val_add_self_of_c7`,
  `Papers.arxiv_2501_13114.c7_iff_universalUnitIntervalEquiv_val_add_self`,
  `Papers.arxiv_2501_13114.c7_unique`, `Papers.arxiv_2501_13114.c8_of_c7`,
  `Papers.arxiv_2501_13114.ContinuousAlgebra.ofC7`,
  `Papers.arxiv_2501_13114.mvHom_map_kappa`.
- `Papers.arxiv_2501_13114.mvAdd_mvNeg_self_eq_mvOne`,
  `Papers.arxiv_2501_13114.eq_mvZero_and_eq_mvZero_of_mvAdd_eq_mvZero`,
  `Papers.arxiv_2501_13114.eq_iff_mvAdd_mvNeg_mvImp_eq_mvZero`,
  `Papers.arxiv_2501_13114.mvAdd_mvNeg_eq_mvOne_iff_exists_mvAdd`,
  `Papers.arxiv_2501_13114.kappa_mvOne`, `Papers.arxiv_2501_13114.mvNeg_kappa_mvZero`,
  `Papers.arxiv_2501_13114.mvLe_kappa`, `Papers.arxiv_2501_13114.kappa_mono`,
  `Papers.arxiv_2501_13114.mvAdd_kappa_self`, `Papers.arxiv_2501_13114.mvMul_kappa_self`,
  `Papers.arxiv_2501_13114.IsContinuousChain`.
- `Papers.arxiv_2501_13114.DualContinuous`, `Papers.arxiv_2501_13114.dualKappa`,
  `Papers.arxiv_2501_13114.instContinuousAlgebraDualContinuous`,
  `Papers.arxiv_2501_13114.isPartialAddDefined_dualKappa_self`,
  `Papers.arxiv_2501_13114.mvAdd_dualKappa_self`.
- `Papers.arxiv_2501_13114.instContinuousAlgebraUnitInterval`,
  `Papers.arxiv_2501_13114.isContinuousChain_unitInterval`,
  `Papers.arxiv_2501_13114.UnitIntervalDual`,
  `Papers.arxiv_2501_13114.unitIntervalDualEquiv`,
  `Papers.arxiv_2501_13114.instContinuousAlgebraProd`,
  `Papers.arxiv_2501_13114.not_isContinuousChain_prod_unitInterval`.
- `Papers.arxiv_2501_13114.not_exists_kappa_bool`,
  `Papers.arxiv_2501_13114.RatMulInterval`,
  `Papers.arxiv_2501_13114.instMVAlgebraRatMulInterval`,
  `Papers.arxiv_2501_13114.not_exists_continuousAlgebra_ratMulInterval`,
  `Papers.arxiv_2501_13114.LukasiewiczChain`,
  `Papers.arxiv_2501_13114.not_exists_kappa_lukasiewiczChain`,
  `Papers.arxiv_2501_13114.not_exists_continuousChain_lukasiewiczChain`,
  `Papers.arxiv_2501_13114.not_exists_kappa_changChain`.
- `Papers.arxiv_2501_13114.ContinuousSubalgebra`,
  `Papers.arxiv_2501_13114.dyadicSubalgebra`,
  `Papers.arxiv_2501_13114.dyadicSubalgebra_subset_of_closed`,
  `Papers.arxiv_2501_13114.dyadicSubalgebra_eq_bot`,
  `Papers.arxiv_2501_13114.dyadicSubalgebra_eq_sInf`.

## Source correspondence

Corresponds to Section 2 (lines 62–232, prior to Subsection 2.1) of
`Continuous_algebra_1.tex`:
- Definition 2.1: `ContinuousAlgebra`.
- Property 1: `mvAdd_mvNeg_self_eq_mvOne`.
- Property 2: `eq_mvZero_and_eq_mvZero_of_mvAdd_eq_mvZero`.
- Property 3: `eq_iff_mvAdd_mvNeg_mvImp_eq_mvZero`.
- Property 4: `mvAdd_mvNeg_eq_mvOne_iff_exists_mvAdd`.
- Definition 2.2: `MVAlgebra.mvLe`, `mvLe_iff_mvAdd_mvNeg_eq_mvOne`.
- Definition 2.3: `IsContinuousChain`.
- Proposition 2.1 and Remark (line 126): `DualContinuous`, `dualKappa`,
  `instContinuousAlgebraDualContinuous`, `isPartialAddDefined_dualKappa_self`,
  `mvAdd_dualKappa_self`, `eq_dualKappa_of_isPartialAddDefined_of_mvAdd_self`.
- Example 2.1 and Remark (`[1, 0]`, lines 127–161): `instContinuousAlgebraUnitInterval`,
  `isContinuousChain_unitInterval`, `UnitIntervalDual`, `unitIntervalDualEquiv`.
- Example 2.2 (lines 163–172): `instContinuousAlgebraProd`, `prodUnitIntervalHalfPair`,
  `prodUnitIntervalFourSixPair`, `not_isContinuousChain_prod_unitInterval`.
- Example 2.3 (lines 174–178): `not_exists_kappa_bool`, `not_exists_continuousAlgebra_bool`.
- Example 2.4 (lines 179–184): `RatMulInterval`, `instMVAlgebraRatMulInterval`,
  `not_exists_kappa_ratMulInterval`, `not_exists_continuousAlgebra_ratMulInterval`.
- Theorem 2.1 (lines 185–212): `LukasiewiczChain`, `instMVAlgebraLukasiewiczChain`,
  `card_lukasiewiczChain`, `isMVChain_lukasiewiczChain`,
  `not_exists_kappa_lukasiewiczChain`, `not_exists_continuousAlgebra_lukasiewiczChain`,
  `not_exists_continuousChain_lukasiewiczChain`.
- Example 2.5 (lines 213–215): `not_exists_c7_changChain_mvZero`, `not_exists_c7_changChain_eps`,
  `not_exists_kappa_changChain`, `not_exists_continuousAlgebra_changChain`.
- Proposition 2.2 (lines 216–232): `ContinuousSubalgebra`, `dyadicSubalgebra`,
  `dyadicSubalgebra_subset_of_closed`, `dyadicSubalgebra_eq_bot`, `dyadicSubalgebra_eq_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

/-! ### Section 1: Continuous Algebras, Extensionality, and Universe Lifting -/

/-- A *continuous algebra* `(A, ⊕, ¬, 0, κ)` is an `MVAlgebra` equipped with a unary halving-type
operator `kappa : A → A` satisfying the fixed-point identity `κ x = x ⊕ ¬κ x` and the
subadditivity-of-difference identity `(¬κ x ⊕ κ y) ⊕ ¬(¬x ⊕ y) = ¬0`. -/
class ContinuousAlgebra (A : Type*) extends MVAlgebra A where
  /-- Unary halving-type operator `κ : A → A`. -/
  kappa : A → A
  /-- Fixed-point identity `κ x = x ⊕ ¬κ x`. -/
  kappa_eq_mvAdd_mvNeg_kappa (x : A) :
    kappa x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (kappa x))
  /-- Subadditivity-of-difference identity `(¬κ x ⊕ κ y) ⊕ ¬(¬x ⊕ y) = ¬0`. -/
  mvAdd_mvImp_kappa_mvSub_eq_mvOne (x y : A) :
    MVAlgebra.mvAdd
      (MVAlgebra.mvAdd (MVAlgebra.mvNeg (kappa x)) (kappa y))
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y)) = MVAlgebra.mvOne

/-- Extensionality for `ContinuousAlgebra` instances on the same carrier `A`. -/
@[ext]
theorem ContinuousAlgebra.ext_inst {A : Type*} {C₁ C₂ : ContinuousAlgebra A}
    (hAdd : ∀ x y : A, @MVAlgebra.mvAdd A C₁.toMVAlgebra x y =
      @MVAlgebra.mvAdd A C₂.toMVAlgebra x y)
    (hNeg : ∀ x : A, @MVAlgebra.mvNeg A C₁.toMVAlgebra x =
      @MVAlgebra.mvNeg A C₂.toMVAlgebra x)
    (hZero : @MVAlgebra.mvZero A C₁.toMVAlgebra = @MVAlgebra.mvZero A C₂.toMVAlgebra)
    (hKappa : ∀ x : A, @ContinuousAlgebra.kappa A C₁ x = @ContinuousAlgebra.kappa A C₂ x) :
    C₁ = C₂ := by
  cases C₁ with | @mk m₁ k₁ _ _ =>
  cases C₂ with | @mk m₂ k₂ _ _ =>
  have hm : m₁ = m₂ := MVAlgebra.ext_inst hAdd hNeg hZero
  subst hm
  have hk : k₁ = k₂ := funext hKappa
  subst hk
  rfl

namespace ULift
universe u v

/-- Lift a `ContinuousAlgebra` structure across `ULift.{u}`. -/
instance instContinuousAlgebra {A : Type v} [ContinuousAlgebra A] :
    ContinuousAlgebra (_root_.ULift.{u} A) where
  toMVAlgebra := _root_.ULift.instMVAlgebra
  kappa x := _root_.ULift.up (ContinuousAlgebra.kappa x.down)
  kappa_eq_mvAdd_mvNeg_kappa x :=
    congrArg _root_.ULift.up (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa x.down)
  mvAdd_mvImp_kappa_mvSub_eq_mvOne x y :=
    congrArg _root_.ULift.up (ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne x.down y.down)

@[simp, grind =]
theorem kappa_up {A : Type v} [ContinuousAlgebra A] (x : A) :
    ContinuousAlgebra.kappa (_root_.ULift.up.{u} x) =
      _root_.ULift.up (ContinuousAlgebra.kappa x) := rfl

@[simp, grind =]
theorem down_kappa {A : Type v} [ContinuousAlgebra A] (x : _root_.ULift.{u} A) :
    (ContinuousAlgebra.kappa x).down = ContinuousAlgebra.kappa x.down := rfl

end ULift

/-! ### Section 2: Universal $\ell$-Group Bridge for the Fixed-Point and Subadditivity Axioms -/

section UniversalGroupBridge

private lemma universalGroup_val_mvAdd_mvNeg {A : Type*} [MVAlgebra A] (a b : A) :
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    (PseudoMVAlgebra.universalUnitIntervalEquiv A (MVAlgebra.mvAdd a (MVAlgebra.mvNeg b))).val =
      ((PseudoMVAlgebra.universalUnitIntervalEquiv A a).val +
        (PseudoMVAlgebra.universalUnit A -
          (PseudoMVAlgebra.universalUnitIntervalEquiv A b).val)) ⊓
        PseudoMVAlgebra.universalUnit A := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  have hneg : ev (PseudoMVAlgebra.pNegL b) = PseudoMVAlgebra.pNegL (ev b) := ev.map_pNegL' b
  change (ev (a + PseudoMVAlgebra.pNegL b)).val = _
  rw [map_add, UnitIntervalPseudoMV.val_add, hneg, UnitIntervalPseudoMV.val_pNegL]

/-- In any `MVAlgebra A`, if `u = x ⊕ ¬u`, then under the canonical embedding into
`PseudoMVAlgebra.UniversalGroup A` we have `ι u + ι u = u_A + ι x`. -/
theorem universalUnitIntervalEquiv_val_add_self_of_c7 {A : Type*} [MVAlgebra A] {x u : A}
    (hu : u = MVAlgebra.mvAdd x (MVAlgebra.mvNeg u)) :
    let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
    (PseudoMVAlgebra.universalUnitIntervalEquiv A u).val +
      (PseudoMVAlgebra.universalUnitIntervalEquiv A u).val =
      PseudoMVAlgebra.universalUnit A +
        (PseudoMVAlgebra.universalUnitIntervalEquiv A x).val := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let _ : AddCommGroup (PseudoMVAlgebra.UniversalGroup A) :=
    PseudoMVAlgebra.UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  let uA := PseudoMVAlgebra.universalUnit A
  have hu_val : (ev u).val = ((ev x).val + (uA - (ev u).val)) ⊓ uA :=
    (congrArg (fun a : A ↦ (ev a).val) hu).trans (universalGroup_val_mvAdd_mvNeg x u)
  let c := uA - (ev u).val
  let d := (ev x).val + c - (ev u).val
  have hc : 0 ≤ c := sub_nonneg.mpr (ev u).val_le_unit
  have hd : 0 ≤ d := sub_nonneg.mpr (hu_val ▸ inf_le_left)
  have hcd : d ⊓ c = 0 := by
    change ((ev x).val + (uA - (ev u).val) - (ev u).val) ⊓ (uA - (ev u).val) = 0
    rw [← inf_sub, ← hu_val, sub_self]
  have hd_le : d ≤ c + c := by
    refine sub_nonneg.mp ?_
    rw [show c + c - d = uA - (ev x).val by dsimp [c, d]; abel]
    exact sub_nonneg.mpr (ev x).val_le_unit
  have hd0 : d = 0 := le_antisymm
    ((inf_eq_right.mpr hd_le).symm.trans_le
      ((inf_add_le_add_inf hc hc hd).trans_eq (by rw [inf_comm c d, hcd, add_zero]))) hd
  have hsum : (ev x).val + (uA - (ev u).val) = (ev u).val := sub_eq_zero.mp hd0
  calc (ev u).val + (ev u).val = ((ev x).val + (uA - (ev u).val)) + (ev u).val := by rw [hsum]
    _ = uA + (ev x).val := by abel

/-- Characterization of `u = x ⊕ ¬u` in an `MVAlgebra A` via the linear equation
`ι u + ι u = u_A + ι x` in `PseudoMVAlgebra.UniversalGroup A`. -/
theorem c7_iff_universalUnitIntervalEquiv_val_add_self {A : Type*} [MVAlgebra A] (x u : A) :
    u = MVAlgebra.mvAdd x (MVAlgebra.mvNeg u) ↔
      let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
      (PseudoMVAlgebra.universalUnitIntervalEquiv A u).val +
        (PseudoMVAlgebra.universalUnitIntervalEquiv A u).val =
        PseudoMVAlgebra.universalUnit A +
          (PseudoMVAlgebra.universalUnitIntervalEquiv A x).val := by
  refine ⟨universalUnitIntervalEquiv_val_add_self_of_c7, fun h ↦ ?_⟩
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  apply EquivLike.injective (PseudoMVAlgebra.universalUnitIntervalEquiv A)
  apply UnitIntervalPseudoMV.ext
  rw [universalGroup_val_mvAdd_mvNeg x u]
  let _ : AddCommGroup (PseudoMVAlgebra.UniversalGroup A) :=
    PseudoMVAlgebra.UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  let uA := PseudoMVAlgebra.universalUnit A
  have h' : (ev u).val + (ev u).val = uA + (ev x).val := h
  have h1 : (ev x).val + (uA - (ev u).val) = (ev u).val := by
    calc (ev x).val + (uA - (ev u).val) = (uA + (ev x).val) - (ev u).val := by abel
      _ = ((ev u).val + (ev u).val) - (ev u).val := by rw [h']
      _ = (ev u).val := by abel
  rw [h1, inf_eq_left.mpr (ev u).val_le_unit]

/-- Uniqueness of solutions to `u = x ⊕ ¬u` in any `MVAlgebra`. -/
theorem c7_unique {A : Type*} [MVAlgebra A] {x u v : A}
    (hu : u = MVAlgebra.mvAdd x (MVAlgebra.mvNeg u))
    (hv : v = MVAlgebra.mvAdd x (MVAlgebra.mvNeg v)) : u = v := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  have h2 : 2 • (ev u).val = 2 • (ev v).val := by
    rw [two_nsmul, two_nsmul]
    exact (universalUnitIntervalEquiv_val_add_self_of_c7 hu).trans
      (universalUnitIntervalEquiv_val_add_self_of_c7 hv).symm
  have hcomm : AddCommute (ev u).val (ev v).val :=
    PseudoMVAlgebra.UniversalGroup.add_comm_of_add_comm MVAlgebra.mvAdd_comm _ _
  exact EquivLike.injective ev
    (UnitIntervalPseudoMV.ext ((hcomm.nsmul_eq_nsmul_iff Nat.zero_lt_two).mp h2))

/-- In any `MVAlgebra`, if `u = x ⊕ ¬u` and `v = y ⊕ ¬v`, then `(¬u ⊕ v) ⊕ ¬(¬x ⊕ y) = 1`. -/
theorem c8_of_c7 {A : Type*} [MVAlgebra A] {x y u v : A}
    (hu : u = MVAlgebra.mvAdd x (MVAlgebra.mvNeg u))
    (hv : v = MVAlgebra.mvAdd y (MVAlgebra.mvNeg v)) :
    MVAlgebra.mvAdd
      (MVAlgebra.mvAdd (MVAlgebra.mvNeg u) v)
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y)) = MVAlgebra.mvOne := by
  have hu' := universalUnitIntervalEquiv_val_add_self_of_c7 hu
  have hv' := universalUnitIntervalEquiv_val_add_self_of_c7 hv
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  let uA := PseudoMVAlgebra.universalUnit A
  let m := ((ev y).val + (uA - (ev x).val)) ⊓ uA
  have hm_le : m ≤ (ev v).val + (uA - (ev u).val) := by
    let _ : AddCommGroup (PseudoMVAlgebra.UniversalGroup A) :=
      PseudoMVAlgebra.UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm
    have hm2 : 2 • m ≤ 2 • ((ev v).val + (uA - (ev u).val)) := by
      rw [two_nsmul, two_nsmul]
      calc m + m ≤ ((ev y).val + (uA - (ev x).val)) + uA := add_le_add inf_le_left inf_le_right
        _ = (uA + uA) - (uA + (ev x).val) + (uA + (ev y).val) := by abel
        _ = (uA + uA) - ((ev u).val + (ev u).val) + ((ev v).val + (ev v).val) := by rw [hu', hv']
        _ = ((ev v).val + (uA - (ev u).val)) + ((ev v).val + (uA - (ev u).val)) := by abel
    exact ((AddCommute.all m _).nsmul_le_nsmul_iff Nat.zero_lt_two).mp hm2
  have hval_le : (ev (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y)).val ≤
      (ev (MVAlgebra.mvAdd (MVAlgebra.mvNeg u) v)).val := by
    rw [MVAlgebra.mvAdd_comm (MVAlgebra.mvNeg x) y, MVAlgebra.mvAdd_comm (MVAlgebra.mvNeg u) v,
      universalGroup_val_mvAdd_mvNeg y x, universalGroup_val_mvAdd_mvNeg v u]
    exact le_inf hm_le inf_le_right
  have hleA : MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y ≤ MVAlgebra.mvAdd (MVAlgebra.mvNeg u) v :=
    ev.toOrderIso.map_rel_iff.mp hval_le
  have h1 : MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
      (MVAlgebra.mvAdd (MVAlgebra.mvNeg u) v) = MVAlgebra.mvOne :=
    (PseudoMVAlgebra.le_iff_pNegL_add_eq_one _ _).mp hleA
  rwa [MVAlgebra.mvAdd_comm] at h1

/-- Construct a `ContinuousAlgebra` on an `MVAlgebra A` solely from an operator `kappa : A → A`
satisfying `kappa x = x ⊕ ¬kappa x` for all `x : A`. -/
@[instance_reducible]
def ContinuousAlgebra.ofC7 {A : Type*} [MVAlgebra A] (kappa : A → A)
    (hc7 : ∀ x : A, kappa x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (kappa x))) :
    ContinuousAlgebra A where
  kappa := kappa
  kappa_eq_mvAdd_mvNeg_kappa := hc7
  mvAdd_mvImp_kappa_mvSub_eq_mvOne x y := c8_of_c7 (hc7 x) (hc7 y)

/-- Evaluation of `ContinuousAlgebra.kappa` on `ContinuousAlgebra.ofC7`. -/
theorem ContinuousAlgebra.kappa_ofC7 {A : Type*} [MVAlgebra A] (kappa : A → A)
    (hc7 : ∀ x : A, kappa x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (kappa x))) (x : A) :
    @ContinuousAlgebra.kappa A (ContinuousAlgebra.ofC7 kappa hc7) x = kappa x := rfl

/-- Any two `ContinuousAlgebra` structures on `A` with the same underlying `MVAlgebra` are equal:
`kappa` is uniquely determined by the MV-operations. -/
theorem ContinuousAlgebra.ext_of_toMVAlgebra_eq {A : Type*} {C₁ C₂ : ContinuousAlgebra A}
    (hMV : C₁.toMVAlgebra = C₂.toMVAlgebra) : C₁ = C₂ := by
  cases C₁ with | @mk m₁ k₁ hc₁ _ =>
  cases C₂ with | @mk m₂ k₂ hc₂ _ =>
  dsimp only at hMV
  subst hMV
  exact ContinuousAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl
    (fun x ↦ @c7_unique A m₁ x (k₁ x) (k₂ x) (hc₁ x) (hc₂ x))

/-- Every MV-algebra homomorphism between continuous algebras automatically preserves `kappa`. -/
@[simp, grind =]
theorem mvHom_map_kappa {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B]
    (f : MVHom A B) (x : A) :
    f (ContinuousAlgebra.kappa x) = ContinuousAlgebra.kappa (f x) := by
  refine c7_unique ?_ (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (f x))
  calc f (ContinuousAlgebra.kappa x)
      = f (MVAlgebra.mvAdd x (MVAlgebra.mvNeg (ContinuousAlgebra.kappa x))) :=
        congrArg f (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa x)
    _ = MVAlgebra.mvAdd (f x) (MVAlgebra.mvNeg (f (ContinuousAlgebra.kappa x))) := by
        rw [f.map_mvAdd, f.map_mvNeg]

end UniversalGroupBridge

/-! ### Section 3: Basic Properties, Induced Order, and `kappa` Calculus -/

section BasicPropertiesAndOrder
open ContinuousAlgebra
variable {A : Type*} [ContinuousAlgebra A]

/-- In any continuous algebra, `x ⊕ ¬x = ¬0` (`1`). -/
theorem mvAdd_mvNeg_self_eq_mvOne (x : A) :
    MVAlgebra.mvAdd x (MVAlgebra.mvNeg x) = MVAlgebra.mvOne :=
  MVAlgebra.mvAdd_mvNeg_self x

/-- In any continuous algebra, `x ⊕ y = 0` implies `x = 0` and `y = 0`. -/
theorem eq_mvZero_and_eq_mvZero_of_mvAdd_eq_mvZero {x y : A}
    (h : MVAlgebra.mvAdd x y = MVAlgebra.mvZero) :
    x = MVAlgebra.mvZero ∧ y = MVAlgebra.mvZero :=
  MVAlgebra.mvAdd_eq_zero_iff.mp h

/-- In any continuous algebra, `x = y` if and only if `¬(¬x ⊕ y) ⊕ ¬(¬y ⊕ x) = 0`. -/
theorem eq_iff_mvAdd_mvNeg_mvImp_eq_mvZero (x y : A) :
    x = y ↔
      MVAlgebra.mvAdd
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x)) = MVAlgebra.mvZero := by
  have hd : MVAlgebra.mvAdd
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x)) = MVAlgebra.mvDist x y := by
    rw [← MVAlgebra.mvImp_def x y, ← MVAlgebra.mvImp_def y x, MVAlgebra.mvNeg_mvImp,
      MVAlgebra.mvNeg_mvImp, ← MVAlgebra.mvDist_def]
  rw [hd, MVAlgebra.mvDist_eq_zero_iff]

/-- In any continuous algebra, `¬x ⊕ y = 1` if and only if `∃ z, x ⊕ z = y`. -/
theorem mvAdd_mvNeg_eq_mvOne_iff_exists_mvAdd (x y : A) :
    MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y = MVAlgebra.mvOne ↔
      ∃ z : A, MVAlgebra.mvAdd x z = y :=
  (MVAlgebra.mvLe_def x y).symm.trans MVAlgebra.mvLe_iff_exists_mvAdd

/-- Definitional characterization of the induced partial order `x ≤ y ↔ ¬x ⊕ y = 1`. -/
theorem mvLe_iff_mvAdd_mvNeg_eq_mvOne (x y : A) :
    MVAlgebra.mvLe x y ↔ MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y = MVAlgebra.mvOne :=
  MVAlgebra.mvLe_def x y

/-- In any continuous algebra, `κ 1 = 1`. -/
@[simp, grind =]
theorem kappa_mvOne : kappa (MVAlgebra.mvOne : A) = MVAlgebra.mvOne :=
  (kappa_eq_mvAdd_mvNeg_kappa MVAlgebra.mvOne).trans (MVAlgebra.mvOne_mvAdd _)

/-- In any continuous algebra, `κ 0` is a fixed point of negation: `¬(κ 0) = κ 0`. -/
theorem mvNeg_kappa_mvZero :
    MVAlgebra.mvNeg (kappa (MVAlgebra.mvZero : A)) = kappa MVAlgebra.mvZero :=
  ((kappa_eq_mvAdd_mvNeg_kappa (MVAlgebra.mvZero : A)).trans (MVAlgebra.zero_mvAdd _)).symm

/-- Every element of a continuous algebra satisfies `x ≤ κ x`. -/
theorem mvLe_kappa (x : A) : MVAlgebra.mvLe x (kappa x) := by
  rw [kappa_eq_mvAdd_mvNeg_kappa x]
  exact MVAlgebra.mvLe_mvAdd_left x (MVAlgebra.mvNeg (kappa x))

/-- Monotonicity of `κ` with respect to the induced order `MVAlgebra.mvLe`. -/
theorem kappa_mono {x y : A} (h : MVAlgebra.mvLe x y) : MVAlgebra.mvLe (kappa x) (kappa y) := by
  have hc8 := mvAdd_mvImp_kappa_mvSub_eq_mvOne x y
  rw [(MVAlgebra.mvLe_def x y).mp h, MVAlgebra.mvNeg_one, MVAlgebra.mvAdd_zero] at hc8
  exact (MVAlgebra.mvLe_def (kappa x) (kappa y)).mpr hc8

/-- In any continuous algebra, `κ x ⊕ κ x = 1`. -/
@[simp, grind =]
theorem mvAdd_kappa_self (x : A) : MVAlgebra.mvAdd (kappa x) (kappa x) = MVAlgebra.mvOne := by
  have h0 : MVAlgebra.mvAdd (kappa (MVAlgebra.mvZero : A)) (kappa MVAlgebra.mvZero) =
      MVAlgebra.mvOne := by
    conv_rhs => rw [← MVAlgebra.mvAdd_mvNeg_self (kappa (MVAlgebra.mvZero : A))]
    rw [mvNeg_kappa_mvZero]
  have hle : MVAlgebra.mvLe (kappa (MVAlgebra.mvZero : A)) (kappa x) :=
    kappa_mono (MVAlgebra.zero_mvLe x)
  exact MVAlgebra.one_mvLe_iff.mp (h0 ▸ MVAlgebra.mvAdd_mono hle hle)

/-- In any continuous algebra, `κ x ⊙ κ x = x`. -/
@[simp, grind =]
theorem mvMul_kappa_self (x : A) : MVAlgebra.mvMul (kappa x) (kappa x) = x := by
  have hp : MVAlgebra.IsPartialAddDefined (MVAlgebra.mvNeg (kappa x)) x :=
    (MVAlgebra.isPartialAddDefined_iff_mvLe_mvNeg.mpr
      (by rw [MVAlgebra.mvNeg_neg]; exact mvLe_kappa x)).symm
  have hsub := hp.mvSub_mvAdd_self
  rwa [MVAlgebra.mvAdd_comm, ← kappa_eq_mvAdd_mvNeg_kappa x, MVAlgebra.mvSub_def,
    MVAlgebra.mvNeg_neg] at hsub

/-- The operator `κ` on any continuous algebra is injective. -/
theorem kappa_injective : Function.Injective (kappa : A → A) := fun x y h ↦ by
  rw [← mvMul_kappa_self x, h, mvMul_kappa_self]

/-- The operator `κ` reflects and preserves the induced order: `κ x ≤ κ y ↔ x ≤ y`. -/
@[simp, grind =]
theorem kappa_mvLe_kappa_iff {x y : A} : MVAlgebra.mvLe (kappa x) (kappa y) ↔ MVAlgebra.mvLe x y :=
  ⟨fun h ↦ by simpa only [mvMul_kappa_self] using MVAlgebra.mvMul_mono h h, kappa_mono⟩

end BasicPropertiesAndOrder

/-! ### Section 4: Continuous Chains -/

/-- A continuous algebra `A` is a *continuous chain* if its induced partial order `MVAlgebra.mvLe`
is total. -/
def IsContinuousChain (A : Type*) [ContinuousAlgebra A] : Prop :=
  ∀ x y : A, MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x

theorem isContinuousChain_def (A : Type*) [ContinuousAlgebra A] :
    IsContinuousChain A = (∀ x y : A, MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x) := rfl

@[simp, grind =]
theorem isContinuousChain_iff {A : Type*} [ContinuousAlgebra A] :
    IsContinuousChain A ↔ ∀ x y : A, MVAlgebra.mvLe x y ∨ MVAlgebra.mvLe y x := Iff.rfl

/-- A continuous algebra is an `MVAlgebra.IsMVChain` iff it is nontrivial and a continuous chain. -/
theorem isMVChain_iff_nontrivial_and_isContinuousChain (A : Type*) [ContinuousAlgebra A] :
    MVAlgebra.IsMVChain A ↔ Nontrivial A ∧ IsContinuousChain A :=
  MVAlgebra.isMVChain_iff

/-! ### Section 5: De Morgan Dual Continuous Algebra and Partial-Halving Operator -/

section DualContinuous

/-- Type synonym equipping an MV-algebra or continuous algebra `A` with its De Morgan dual
operations `(A, ⊙, ¬, 1, ¬κ¬)`. -/
def DualContinuous (A : Type*) : Type _ := A

/-- Canonical equivalence from `A` to `DualContinuous A`. -/
def toDualContinuous {A : Type*} : A ≃ DualContinuous A := Equiv.refl A

/-- Canonical equivalence from `DualContinuous A` to `A`. -/
def ofDualContinuous {A : Type*} : DualContinuous A ≃ A := Equiv.refl A

@[simp] theorem toDualContinuous_symm (A : Type*) :
    (toDualContinuous (A := A)).symm = ofDualContinuous := rfl
@[simp] theorem ofDualContinuous_symm (A : Type*) :
    (ofDualContinuous (A := A)).symm = toDualContinuous := rfl
@[simp, grind =] theorem toDualContinuous_ofDualContinuous {A : Type*} (x : DualContinuous A) :
    toDualContinuous (ofDualContinuous x) = x := rfl
@[simp, grind =] theorem ofDualContinuous_toDualContinuous {A : Type*} (x : A) :
    ofDualContinuous (toDualContinuous x) = x := rfl

/-- Dual halving operator `κ' x := ¬κ(¬x)` on a continuous algebra `A`. -/
def dualKappa {A : Type*} [ContinuousAlgebra A] (x : A) : A :=
  MVAlgebra.mvNeg (ContinuousAlgebra.kappa (MVAlgebra.mvNeg x))

theorem dualKappa_def {A : Type*} [ContinuousAlgebra A] (x : A) :
    dualKappa x = MVAlgebra.mvNeg (ContinuousAlgebra.kappa (MVAlgebra.mvNeg x)) := rfl

/-- In any continuous algebra `A`, `dualKappa x = ¬κ(¬x)` is partially summable with itself in the
underlying MV-algebra (`dualKappa x ⊙ dualKappa x = 0`). -/
theorem isPartialAddDefined_dualKappa_self {A : Type*} [ContinuousAlgebra A] (x : A) :
    MVAlgebra.IsPartialAddDefined (dualKappa x) (dualKappa x) := by
  rw [MVAlgebra.isPartialAddDefined_iff, dualKappa_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg,
    mvAdd_kappa_self, MVAlgebra.mvNeg_one]

/-- In any continuous algebra `A`, `dualKappa x ⊕ dualKappa x = x` in the underlying MV-algebra. -/
@[simp, grind =]
theorem mvAdd_dualKappa_self {A : Type*} [ContinuousAlgebra A] (x : A) :
    MVAlgebra.mvAdd (dualKappa x) (dualKappa x) = x := by
  rw [dualKappa_def, ← MVAlgebra.mvNeg_mvMul, mvMul_kappa_self, MVAlgebra.mvNeg_neg]

/-- `dualKappa x` is the unique partial half of `x` in the underlying MV-algebra of `A`: if
`y ⊥ y` and `y ⊕ y = x`, then `y = dualKappa x`. -/
theorem eq_dualKappa_of_isPartialAddDefined_of_mvAdd_self {A : Type*} [ContinuousAlgebra A]
    {x y : A} (hpart : MVAlgebra.IsPartialAddDefined y y)
    (hadd : MVAlgebra.mvAdd y y = x) : y = dualKappa x := by
  have hy_le : MVAlgebra.mvLe y (MVAlgebra.mvNeg y) :=
    MVAlgebra.isPartialAddDefined_iff_mvLe_mvNeg.mp hpart
  have hc7_negy : MVAlgebra.mvNeg y =
      MVAlgebra.mvAdd (MVAlgebra.mvNeg x) (MVAlgebra.mvNeg (MVAlgebra.mvNeg y)) := by
    rw [MVAlgebra.mvNeg_neg, ← hadd, MVAlgebra.mvNeg_mvAdd, ← MVAlgebra.mvSub_def,
      ← MVAlgebra.mvSup_eq_mvSub_mvAdd, MVAlgebra.mvSup_comm,
      MVAlgebra.mvSup_eq_right_of_mvLe hy_le]
  have heq : MVAlgebra.mvNeg y = ContinuousAlgebra.kappa (MVAlgebra.mvNeg x) :=
    c7_unique hc7_negy (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (MVAlgebra.mvNeg x))
  rw [dualKappa_def, ← heq, MVAlgebra.mvNeg_neg]

/-- De Morgan dual `MVAlgebra` structure `(A, ⊙, ¬, 1)` on `DualContinuous A`. -/
instance instMVAlgebraDualContinuous {A : Type*} [MVAlgebra A] : MVAlgebra (DualContinuous A) where
  mvAdd x y := toDualContinuous (MVAlgebra.mvMul (ofDualContinuous x) (ofDualContinuous y))
  mvNeg x := toDualContinuous (MVAlgebra.mvNeg (ofDualContinuous x))
  mvZero := toDualContinuous MVAlgebra.mvOne
  mvAdd_assoc x y z :=
    MVAlgebra.mvMul_assoc (ofDualContinuous x) (ofDualContinuous y) (ofDualContinuous z)
  mvAdd_comm x y := MVAlgebra.mvMul_comm (ofDualContinuous x) (ofDualContinuous y)
  mvAdd_zero x := MVAlgebra.mvMul_one (ofDualContinuous x)
  mvNeg_neg x := MVAlgebra.mvNeg_neg (ofDualContinuous x)
  mvAdd_neg_zero x := by
    change MVAlgebra.mvMul (ofDualContinuous x) (MVAlgebra.mvNeg MVAlgebra.mvOne) =
      MVAlgebra.mvNeg MVAlgebra.mvOne
    rw [MVAlgebra.mvNeg_one, MVAlgebra.mvMul_zero]
  lukasiewicz x y := by
    let a := ofDualContinuous x; let b := ofDualContinuous y
    change MVAlgebra.mvMul (MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.mvNeg a) b)) b =
      MVAlgebra.mvMul (MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.mvNeg b) a)) a
    have haux (u v : A) :
        MVAlgebra.mvMul (MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.mvNeg u) v)) v =
          MVAlgebra.mvNeg (MVAlgebra.mvAdd
            (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvNeg u))
              (MVAlgebra.mvNeg v))) (MVAlgebra.mvNeg v)) := by
      rw [MVAlgebra.mvNeg_neg, MVAlgebra.mvMul_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg,
        MVAlgebra.mvNeg_neg]
    rw [haux a b, haux b a, MVAlgebra.lukasiewicz (MVAlgebra.mvNeg a) (MVAlgebra.mvNeg b)]

/-- De Morgan dual `ContinuousAlgebra` structure `(A, ⊙, ¬, 1, ¬κ¬)` on `DualContinuous A`. -/
instance instContinuousAlgebraDualContinuous {A : Type*} [ContinuousAlgebra A] :
    ContinuousAlgebra (DualContinuous A) where
  toMVAlgebra := instMVAlgebraDualContinuous
  kappa x := toDualContinuous (dualKappa (ofDualContinuous x))
  kappa_eq_mvAdd_mvNeg_kappa x := by
    let a := ofDualContinuous x
    change dualKappa a = MVAlgebra.mvMul a (MVAlgebra.mvNeg (dualKappa a))
    rw [dualKappa_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvMul_def,
      ← ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (MVAlgebra.mvNeg a)]
  mvAdd_mvImp_kappa_mvSub_eq_mvOne x y := by
    let a := ofDualContinuous x; let b := ofDualContinuous y
    change MVAlgebra.mvMul
      (MVAlgebra.mvMul (MVAlgebra.mvNeg (dualKappa a)) (dualKappa b))
      (MVAlgebra.mvNeg (MVAlgebra.mvMul (MVAlgebra.mvNeg a) b)) =
      MVAlgebra.mvNeg MVAlgebra.mvOne
    rw [dualKappa_def, dualKappa_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvMul_def,
      MVAlgebra.mvNeg_mvMul, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_neg, MVAlgebra.mvMul_def,
      MVAlgebra.mvNeg_neg]
    exact congrArg MVAlgebra.mvNeg <| by
      simpa only [MVAlgebra.mvNeg_neg] using
        ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne (MVAlgebra.mvNeg a) (MVAlgebra.mvNeg b)

@[simp, grind =] theorem ofDualContinuous_mvZero {A : Type*} [MVAlgebra A] :
    ofDualContinuous (MVAlgebra.mvZero : DualContinuous A) = MVAlgebra.mvOne := rfl
@[simp, grind =] theorem ofDualContinuous_mvOne {A : Type*} [MVAlgebra A] :
    ofDualContinuous (MVAlgebra.mvOne : DualContinuous A) = MVAlgebra.mvZero := MVAlgebra.mvNeg_one
@[simp, grind =] theorem ofDualContinuous_mvNeg {A : Type*} [MVAlgebra A] (x : DualContinuous A) :
    ofDualContinuous (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (ofDualContinuous x) := rfl
@[simp, grind =] theorem ofDualContinuous_mvAdd {A : Type*} [MVAlgebra A]
    (x y : DualContinuous A) :
    ofDualContinuous (MVAlgebra.mvAdd x y) =
      MVAlgebra.mvMul (ofDualContinuous x) (ofDualContinuous y) := rfl
@[simp, grind =] theorem ofDualContinuous_kappa {A : Type*} [ContinuousAlgebra A]
    (x : DualContinuous A) :
    ofDualContinuous (ContinuousAlgebra.kappa x) = dualKappa (ofDualContinuous x) := rfl

/-- The induced order on `DualContinuous A` is the reverse of `MVAlgebra.mvLe` on `A`. -/
@[simp, grind =]
theorem mvLe_dualContinuous_iff {A : Type*} [MVAlgebra A] {x y : DualContinuous A} :
    MVAlgebra.mvLe x y ↔ MVAlgebra.mvLe (ofDualContinuous y) (ofDualContinuous x) := by
  rw [MVAlgebra.mvLe_def, MVAlgebra.mvLe_def, ← ofDualContinuous.injective.eq_iff]
  simp only [ofDualContinuous_mvAdd, ofDualContinuous_mvNeg, ofDualContinuous_mvOne]
  rw [MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvAdd_comm]
  exact ⟨fun h ↦ by
      have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_neg, ← MVAlgebra.mvOne_def] at h',
    fun h ↦ by have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_one] at h'⟩

/-- `DualContinuous A` is a continuous chain if and only if `A` is a continuous chain. -/
theorem isContinuousChain_dualContinuous_iff {A : Type*} [ContinuousAlgebra A] :
    IsContinuousChain (DualContinuous A) ↔ IsContinuousChain A :=
  ⟨fun h x y ↦ (h (toDualContinuous y) (toDualContinuous x)).imp
      (fun h1 ↦ mvLe_dualContinuous_iff.mp h1) (fun h2 ↦ mvLe_dualContinuous_iff.mp h2),
   fun h x y ↦ (h (ofDualContinuous y) (ofDualContinuous x)).imp
      (fun h1 ↦ mvLe_dualContinuous_iff.mpr h1) (fun h2 ↦ mvLe_dualContinuous_iff.mpr h2)⟩

/-- Negation `x ↦ ¬x` gives a canonical bijection `A ≃ DualContinuous A` preserving `mvZero`,
`mvAdd`, `mvNeg`, and `kappa`. -/
def dualContinuousNegEquiv (A : Type*) [MVAlgebra A] : A ≃ DualContinuous A where
  toFun x := toDualContinuous (MVAlgebra.mvNeg x)
  invFun y := MVAlgebra.mvNeg (ofDualContinuous y)
  left_inv x := MVAlgebra.mvNeg_neg x
  right_inv y := MVAlgebra.mvNeg_neg (ofDualContinuous y)

@[simp, grind =]
theorem ofDualContinuous_dualContinuousNegEquiv {A : Type*} [MVAlgebra A] (x : A) :
    ofDualContinuous (dualContinuousNegEquiv A x) = MVAlgebra.mvNeg x := rfl

@[simp, grind =]
theorem dualContinuousNegEquiv_mvZero {A : Type*} [MVAlgebra A] :
    dualContinuousNegEquiv A MVAlgebra.mvZero = MVAlgebra.mvZero := rfl

@[simp, grind =]
theorem dualContinuousNegEquiv_mvNeg {A : Type*} [MVAlgebra A] (x : A) :
    dualContinuousNegEquiv A (MVAlgebra.mvNeg x) =
      MVAlgebra.mvNeg (dualContinuousNegEquiv A x) := rfl

@[simp, grind =]
theorem dualContinuousNegEquiv_mvAdd {A : Type*} [MVAlgebra A] (x y : A) :
    dualContinuousNegEquiv A (MVAlgebra.mvAdd x y) =
      MVAlgebra.mvAdd (dualContinuousNegEquiv A x) (dualContinuousNegEquiv A y) :=
  ofDualContinuous.injective (MVAlgebra.mvNeg_mvAdd x y)

@[simp, grind =]
theorem dualContinuousNegEquiv_kappa {A : Type*} [ContinuousAlgebra A] (x : A) :
    dualContinuousNegEquiv A (ContinuousAlgebra.kappa x) =
      ContinuousAlgebra.kappa (dualContinuousNegEquiv A x) :=
  ofDualContinuous.injective <| by
    rw [ofDualContinuous_dualContinuousNegEquiv, ofDualContinuous_kappa,
      ofDualContinuous_dualContinuousNegEquiv, dualKappa_def, MVAlgebra.mvNeg_neg]

end DualContinuous

/-! ### Section 6: Standard Unit Interval `[0, 1]`, Dual `[1, 0]`, and Binary Products -/

section UnitIntervalAndProducts

private lemma unitInterval_c7 (x : Set.Icc (0 : ℝ) 1) :
    (⟨(x.1 + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩ : Set.Icc (0 : ℝ) 1) =
      MVAlgebra.mvAdd x
        (MVAlgebra.mvNeg ⟨(x.1 + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩) :=
  Subtype.ext <| by
    rw [coe_mvAdd_icc, coe_mvNeg_icc]
    change (x.1 + 1) / 2 = min (x.1 + (1 - (x.1 + 1) / 2)) 1
    rw [min_eq_left (by linarith [x.2.2])]; ring

/-- Standard `ContinuousAlgebra` structure on the real unit interval `Set.Icc (0 : ℝ) 1` extending
`MVAlgebra.instMVAlgebraIcc` (`x ⊕ y = min (x + y) 1`, `¬x = 1 - x`, `0`) with
`κ x = (x + 1) / 2`. -/
noncomputable instance instContinuousAlgebraUnitInterval :
    ContinuousAlgebra (Set.Icc (0 : ℝ) 1) where
  kappa x := ⟨(x.1 + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
  kappa_eq_mvAdd_mvNeg_kappa x := by exact unitInterval_c7 x
  mvAdd_mvImp_kappa_mvSub_eq_mvOne x y := by exact c8_of_c7 (unitInterval_c7 x) (unitInterval_c7 y)

@[simp, grind =]
theorem val_kappa_unitInterval (x : Set.Icc (0 : ℝ) 1) :
    ((ContinuousAlgebra.kappa x : Set.Icc (0 : ℝ) 1) : ℝ) = ((x : ℝ) + 1) / 2 := rfl

/-- The standard real unit-interval algebra `Set.Icc (0 : ℝ) 1` is a continuous chain. -/
theorem isContinuousChain_unitInterval : IsContinuousChain (Set.Icc (0 : ℝ) 1) := fun x y ↦ by
  rw [mvLe_icc_iff, mvLe_icc_iff]; exact le_total x y

/-- Dual continuous algebra `[1, 0]` on the real unit interval, obtained as
`DualContinuous (Set.Icc (0 : ℝ) 1)` with `x ⊙ y = max 0 (x + y - 1)`, `¬x = 1 - x`, zero `1`,
and `κ' x = x / 2`. -/
abbrev UnitIntervalDual : Type := DualContinuous (Set.Icc (0 : ℝ) 1)

/-- In `UnitIntervalDual` (`[1, 0]`), `mvZero` has underlying value `1`. -/
theorem val_mvZero_unitIntervalDual :
    (ofDualContinuous (MVAlgebra.mvZero : UnitIntervalDual)).1 = 1 := by
  rw [ofDualContinuous_mvZero, coe_mvOne_icc]

/-- In `UnitIntervalDual` (`[1, 0]`), `mvOne` has underlying value `0`. -/
theorem val_mvOne_unitIntervalDual :
    (ofDualContinuous (MVAlgebra.mvOne : UnitIntervalDual)).1 = 0 := by
  rw [ofDualContinuous_mvOne, coe_mvZero_icc]

/-- In `UnitIntervalDual` (`[1, 0]`), `mvNeg x` has underlying value `1 - x`. -/
theorem val_mvNeg_unitIntervalDual (x : UnitIntervalDual) :
    (ofDualContinuous (MVAlgebra.mvNeg x)).1 = 1 - (ofDualContinuous x).1 := by
  rw [ofDualContinuous_mvNeg, coe_mvNeg_icc]

/-- In `UnitIntervalDual` (`[1, 0]`), `mvAdd x y` has underlying value `max 0 (x + y - 1)`. -/
theorem val_mvAdd_unitIntervalDual (x y : UnitIntervalDual) :
    (ofDualContinuous (MVAlgebra.mvAdd x y)).1 =
      max 0 ((ofDualContinuous x).1 + (ofDualContinuous y).1 - 1) := by
  rw [ofDualContinuous_mvAdd, coe_mvMul_icc]; exact max_comm _ _

/-- In `UnitIntervalDual` (`[1, 0]`), `kappa x` has underlying value `x / 2`. -/
theorem val_kappa_unitIntervalDual (x : UnitIntervalDual) :
    (ofDualContinuous (ContinuousAlgebra.kappa x)).1 = (ofDualContinuous x).1 / 2 := by
  change ((dualKappa (ofDualContinuous x) : Set.Icc (0 : ℝ) 1) : ℝ) =
    ((ofDualContinuous x : Set.Icc (0 : ℝ) 1) : ℝ) / 2
  rw [dualKappa_def, coe_mvNeg_icc, val_kappa_unitInterval, coe_mvNeg_icc]; ring

/-- Canonical bijection `x ↦ 1 - x` from `Set.Icc (0 : ℝ) 1` (`[0, 1]`) onto `UnitIntervalDual`
(`[1, 0]`) preserving `mvZero`, `mvAdd`, `mvNeg`, and `kappa`. -/
noncomputable def unitIntervalDualEquiv : Set.Icc (0 : ℝ) 1 ≃ UnitIntervalDual :=
  dualContinuousNegEquiv (Set.Icc (0 : ℝ) 1)

@[simp, grind =]
theorem val_ofDualContinuous_unitIntervalDualEquiv (x : Set.Icc (0 : ℝ) 1) :
    (ofDualContinuous (unitIntervalDualEquiv x)).1 = 1 - x.1 := rfl

theorem unitIntervalDualEquiv_mvZero :
    unitIntervalDualEquiv MVAlgebra.mvZero = MVAlgebra.mvZero := rfl

theorem unitIntervalDualEquiv_mvNeg (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalDualEquiv (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (unitIntervalDualEquiv x) := rfl

theorem unitIntervalDualEquiv_mvAdd (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalDualEquiv (MVAlgebra.mvAdd x y) =
      MVAlgebra.mvAdd (unitIntervalDualEquiv x) (unitIntervalDualEquiv y) :=
  dualContinuousNegEquiv_mvAdd x y

theorem unitIntervalDualEquiv_kappa (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalDualEquiv (ContinuousAlgebra.kappa x) =
      ContinuousAlgebra.kappa (unitIntervalDualEquiv x) :=
  dualContinuousNegEquiv_kappa x

/-- Coordinatewise `ContinuousAlgebra` structure on the binary product `A × B`. -/
instance instContinuousAlgebraProd {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B] :
    ContinuousAlgebra (A × B) where
  toMVAlgebra := MVAlgebra.instMVAlgebraProd
  kappa p := (ContinuousAlgebra.kappa p.1, ContinuousAlgebra.kappa p.2)
  kappa_eq_mvAdd_mvNeg_kappa p := Prod.ext
    (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa p.1)
    (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa p.2)
  mvAdd_mvImp_kappa_mvSub_eq_mvOne p q := Prod.ext
    (ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne p.1 q.1)
    (ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne p.2 q.2)

@[simp, grind =]
theorem fst_kappa {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B] (p : A × B) :
    (ContinuousAlgebra.kappa p).1 = ContinuousAlgebra.kappa p.1 := rfl

@[simp, grind =]
theorem snd_kappa {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B] (p : A × B) :
    (ContinuousAlgebra.kappa p).2 = ContinuousAlgebra.kappa p.2 := rfl

/-- The point `(0.5, 0.5)` in `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
noncomputable def prodUnitIntervalHalfPair : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (⟨0.5, by norm_num, by norm_num⟩, ⟨0.5, by norm_num, by norm_num⟩)

/-- The point `(0.4, 0.6)` in `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`. -/
noncomputable def prodUnitIntervalFourSixPair : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  (⟨0.4, by norm_num, by norm_num⟩, ⟨0.6, by norm_num, by norm_num⟩)

/-- Explicit incomparability witness in `[0, 1] × [0, 1]`: neither `(0.5, 0.5) ≤ (0.4, 0.6)` nor
`(0.4, 0.6) ≤ (0.5, 0.5)`. -/
theorem incomparable_prodUnitInterval_witness :
    ¬ MVAlgebra.mvLe prodUnitIntervalHalfPair prodUnitIntervalFourSixPair ∧
      ¬ MVAlgebra.mvLe prodUnitIntervalFourSixPair prodUnitIntervalHalfPair := by
  rw [MVAlgebra.mvLe_prod_iff, MVAlgebra.mvLe_prod_iff, mvLe_icc_iff, mvLe_icc_iff, mvLe_icc_iff,
    mvLe_icc_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨_, h2⟩ ↦ ?_⟩
  · change (0.5 : ℝ) ≤ 0.4 at h1; norm_num at h1
  · change (0.6 : ℝ) ≤ 0.5 at h2; norm_num at h2

/-- The binary product `Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1` is a continuous algebra that is not
a continuous chain. -/
theorem not_isContinuousChain_prod_unitInterval :
    ¬ IsContinuousChain (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := fun h ↦
  (h prodUnitIntervalHalfPair prodUnitIntervalFourSixPair).elim
    incomparable_prodUnitInterval_witness.1 incomparable_prodUnitInterval_witness.2

end UnitIntervalAndProducts

/-! ### Section 7: Non-Examples of Continuous Algebras -/

section NonExamples

private lemma not_exists_continuousAlgebra_of_not_exists_kappa {M : Type*} (inst : MVAlgebra M)
    (h : ¬ ∃ κ : M → M, ∀ x : M,
      κ x = @MVAlgebra.mvAdd M inst x (@MVAlgebra.mvNeg M inst (κ x))) :
    ¬ ∃ C : ContinuousAlgebra M, C.toMVAlgebra = inst := by
  rintro ⟨C, hC⟩
  cases C with | @mk m κ hc7 _ =>
  dsimp only at hC
  subst hC
  exact h ⟨κ, hc7⟩

/-- No nontrivial Boolean algebra (viewed as an MV-algebra via `MVAlgebra.ofBooleanAlgebra`) admits
an operator `κ` satisfying `κ x = x ⊕ ¬κ x`. -/
theorem not_exists_kappa_ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    ¬ ∃ κ : B → B, ∀ x : B,
      κ x = @MVAlgebra.mvAdd B (MVAlgebra.ofBooleanAlgebra B) x
        (@MVAlgebra.mvNeg B (MVAlgebra.ofBooleanAlgebra B) (κ x)) := by
  rintro ⟨κ, hκ⟩
  have h0 : κ ⊥ = (κ ⊥)ᶜ := by
    simpa only [MVAlgebra.ofBooleanAlgebra_mvAdd, MVAlgebra.ofBooleanAlgebra_mvNeg, bot_sup_eq]
      using hκ ⊥
  have hbot : (⊥ : B) = κ ⊥ :=
    inf_compl_eq_bot.symm.trans ((congrArg (κ ⊥ ⊓ ·) h0.symm).trans (inf_idem (κ ⊥)))
  have htop : (⊤ : B) = κ ⊥ :=
    sup_compl_eq_top.symm.trans ((congrArg (κ ⊥ ⊔ ·) h0.symm).trans (sup_idem (κ ⊥)))
  exact bot_ne_top (hbot.trans htop.symm)

/-- On the two-element Boolean MV-algebra `Bool`, there is no operator `κ : Bool → Bool` satisfying
`κ x = x ⊕ ¬κ x`. -/
theorem not_exists_kappa_bool :
    ¬ ∃ κ : Bool → Bool, ∀ x : Bool,
      κ x = @MVAlgebra.mvAdd Bool (MVAlgebra.ofBooleanAlgebra Bool) x
        (@MVAlgebra.mvNeg Bool (MVAlgebra.ofBooleanAlgebra Bool) (κ x)) :=
  not_exists_kappa_ofBooleanAlgebra Bool

/-- There is no `ContinuousAlgebra Bool` structure extending `MVAlgebra.ofBooleanAlgebra Bool`. -/
theorem not_exists_continuousAlgebra_bool :
    ¬ ∃ C : ContinuousAlgebra Bool, C.toMVAlgebra = MVAlgebra.ofBooleanAlgebra Bool :=
  not_exists_continuousAlgebra_of_not_exists_kappa _ not_exists_kappa_bool

/-- Rational multiplicative interval `[1, 2] ∩ ℚ`, formalized as `Set.Icc (1 : ℚ) 2`. -/
def RatMulInterval : Type := Set.Icc (1 : ℚ) 2

private lemma ratMulInterval_lukasiewicz_aux (x y : Set.Icc (1 : ℚ) 2) :
    min (2 : ℚ) ((2 / min 2 (2 / x.1 * y.1)) * y.1) = max x.1 y.1 := by
  have hx0 : (0 : ℚ) < x.1 := by linarith [x.2.1]
  have hy0 : (0 : ℚ) < y.1 := by linarith [y.2.1]
  rcases le_or_gt x.1 y.1 with hxy | hxy
  · have hge : (2 : ℚ) ≤ 2 / x.1 * y.1 := by rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; linarith
    rw [min_eq_left hge, div_self two_ne_zero, one_mul, min_eq_right y.2.2, max_eq_right hxy]
  · have hle : 2 / x.1 * y.1 ≤ 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hx0]; linarith
    rw [min_eq_right hle, show 2 / (2 / x.1 * y.1) * y.1 = x.1 by field_simp [hx0.ne', hy0.ne'],
      min_eq_right x.2.2, max_eq_left hxy.le]

/-- Canonical MV-algebra structure on `RatMulInterval` (`[1, 2] ∩ ℚ`) with
`x ⊕ y = min 2 (x * y)`, `¬x = 2 / x`, and `mvZero = 1`. -/
instance instMVAlgebraRatMulInterval : MVAlgebra RatMulInterval where
  mvAdd x y := ⟨min 2 (x.1 * y.1),
    le_min (by norm_num) (one_le_mul_of_one_le_of_one_le x.2.1 y.2.1), min_le_left _ _⟩
  mvNeg x := ⟨2 / x.1,
    by have hpos : (0 : ℚ) < x.1 := by linarith [x.2.1]
       exact (one_le_div hpos).mpr x.2.2,
    by have hpos : (0 : ℚ) < x.1 := by linarith [x.2.1]
       exact (div_le_iff₀ hpos).mpr (by linarith [x.2.1])⟩
  mvZero := ⟨1, le_rfl, by norm_num⟩
  mvAdd_assoc x y z := Subtype.ext <| by
    change min (2 : ℚ) (min 2 (x.1 * y.1) * z.1) = min 2 (x.1 * min 2 (y.1 * z.1))
    rw [min_mul_of_nonneg _ _ (by linarith [z.2.1]), mul_min_of_nonneg _ _ (by linarith [x.2.1]),
      ← min_assoc, ← min_assoc, min_eq_left (by linarith [z.2.1] : (2 : ℚ) ≤ 2 * z.1),
      min_eq_left (by linarith [x.2.1] : (2 : ℚ) ≤ x.1 * 2), mul_assoc]
  mvAdd_comm x y := Subtype.ext <| by change min (2 : ℚ) (x.1 * y.1) = _; rw [mul_comm]
  mvAdd_zero x := Subtype.ext <| by
    change min (2 : ℚ) (x.1 * 1) = x.1; rw [mul_one, min_eq_right x.2.2]
  mvNeg_neg x := Subtype.ext <| by
    change (2 : ℚ) / (2 / x.1) = x.1
    have hx0 : x.1 ≠ 0 := by linarith [x.2.1]
    field_simp [hx0]
  mvAdd_neg_zero x := Subtype.ext <| by
    change min (2 : ℚ) (x.1 * (2 / 1)) = 2 / 1; rw [div_one, min_eq_left (by linarith [x.2.1])]
  lukasiewicz x y := Subtype.ext <| by
    change min (2 : ℚ) ((2 / min 2 (2 / x.1 * y.1)) * y.1) =
      min 2 ((2 / min 2 (2 / y.1 * x.1)) * x.1)
    rw [ratMulInterval_lukasiewicz_aux x y, ratMulInterval_lukasiewicz_aux y x, max_comm]

private lemma not_rat_mul_self_eq_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul : ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) = 2 := by
    rwa [Rat.num_div_den q]
  have hclear : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
    field_simp [hd_ne] at hmul; linarith
  have hint : q.num * q.num = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by exact_mod_cast hclear
  have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 := congrArg Int.natAbs hint
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    simpa using h1
  have hdvd2 : ∀ m : ℕ, 2 ∣ m * m → 2 ∣ m := fun m ⟨r, hr⟩ ↦ by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · exact ⟨k, rfl⟩
    · have hodd : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
      omega
  obtain ⟨k, hk⟩ := hdvd2 q.num.natAbs ⟨q.den * q.den, hnat⟩
  have hd_sq : q.den * q.den = 2 * (k * k) := by
    rw [hk, show (2 * k) * (2 * k) = 2 * (2 * (k * k)) by ring] at hnat; omega
  have hdvd_d : 2 ∣ q.den := hdvd2 q.den ⟨k * k, hd_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_d
  rw [q.reduced] at hdvd_gcd; omega

/-- On `RatMulInterval` (`[1, 2] ∩ ℚ`), there is no operator `κ` satisfying `κ x = x ⊕ ¬κ x`. -/
theorem not_exists_kappa_ratMulInterval :
    ¬ ∃ κ : RatMulInterval → RatMulInterval,
      ∀ x : RatMulInterval, κ x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (κ x)) := by
  rintro ⟨κ, hκ⟩
  have h0 := (hκ MVAlgebra.mvZero).trans (MVAlgebra.zero_mvAdd _)
  have hval : (κ MVAlgebra.mvZero).1 = 2 / (κ MVAlgebra.mvZero).1 := congrArg Subtype.val h0
  have hpos : (0 : ℚ) < (κ MVAlgebra.mvZero).1 := by linarith [(κ MVAlgebra.mvZero).2.1]
  exact not_rat_mul_self_eq_two _ ((eq_div_iff hpos.ne').mp hval)

/-- There is no `ContinuousAlgebra RatMulInterval` structure extending
`instMVAlgebraRatMulInterval`. -/
theorem not_exists_continuousAlgebra_ratMulInterval :
    ¬ ∃ C : ContinuousAlgebra RatMulInterval, C.toMVAlgebra = instMVAlgebraRatMulInterval :=
  not_exists_continuousAlgebra_of_not_exists_kappa _ not_exists_kappa_ratMulInterval

/-- Finite Łukasiewicz chain `Ł_n = {0, 1/n, 2/n, ..., 1}` of length `n + 1` inside
`Set.Icc (0 : ℝ) 1`. -/
def LukasiewiczChain (n : ℕ) : Type :=
  {x : Set.Icc (0 : ℝ) 1 // ∃ k : ℕ, k ≤ n ∧ x.1 = (k : ℝ) / (n : ℝ)}

/-- `Ł_n` as a bundled `MVSubalgebra` of `Set.Icc (0 : ℝ) 1` for `n ≥ 1` (`[NeZero n]`). -/
noncomputable def lukasiewiczChainSubalgebra (n : ℕ) [NeZero n] :
    MVSubalgebra (Set.Icc (0 : ℝ) 1) where
  carrier := {x : Set.Icc (0 : ℝ) 1 | ∃ k : ℕ, k ≤ n ∧ x.1 = (k : ℝ) / (n : ℝ)}
  mvZero_mem' := ⟨0, Nat.zero_le n, by simp⟩
  mvNeg_mem' := by
    rintro x ⟨k, hkn, hxk⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    refine ⟨n - k, Nat.sub_le n k, ?_⟩
    rw [coe_mvNeg_icc, hxk, Nat.cast_sub hkn]; field_simp [hn0]
  mvAdd_mem' := by
    rintro x y ⟨j, _, hxj⟩ ⟨k, _, hyk⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    refine ⟨min (j + k) n, Nat.min_le_right _ _, ?_⟩
    rw [coe_mvAdd_icc, hxj, hyk]
    change min ((j : ℝ) / (n : ℝ) + (k : ℝ) / (n : ℝ)) 1 = ((min (j + k) n : ℕ) : ℝ) / (n : ℝ)
    rw [← add_div, ← div_self hn_pos.ne', Nat.cast_min, Nat.cast_add]
    rcases le_total (j + k) n with hle | hle
    · rw [min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hn_pos.le),
        min_eq_left (by exact_mod_cast hle)]
    · rw [min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hn_pos.le),
        min_eq_right (by exact_mod_cast hle)]

/-- Canonical `MVAlgebra` structure on `LukasiewiczChain n` inherited from `Set.Icc (0 : ℝ) 1`. -/
noncomputable instance instMVAlgebraLukasiewiczChain (n : ℕ) [NeZero n] :
    MVAlgebra (LukasiewiczChain n) :=
  MVSubalgebra.instMVAlgebra (lukasiewiczChainSubalgebra n)

/-- Canonical bijection `Fin (n + 1) ≃ LukasiewiczChain n` sending `k` to `k / n`. -/
noncomputable def lukasiewiczChainEquivFin (n : ℕ) [NeZero n] :
    Fin (n + 1) ≃ LukasiewiczChain n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine Equiv.ofBijective
    (fun k : Fin (n + 1) ↦
      ⟨⟨(k.1 : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k.1) hn_pos.le,
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩,
        ⟨k.1, Nat.le_of_lt_succ k.2, rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    have hmul := congrArg (fun z : LukasiewiczChain n ↦ z.1.1 * (n : ℝ)) hij
    change ((i.1 : ℝ) / (n : ℝ)) * (n : ℝ) = ((j.1 : ℝ) / (n : ℝ)) * (n : ℝ) at hmul
    rw [div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hmul
    exact Fin.ext (Nat.cast_injective hmul)
  · rintro ⟨x, ⟨k, hkn, hxk⟩⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, Subtype.ext (Subtype.ext hxk.symm)⟩

/-- `LukasiewiczChain n` is finite for every `n ≥ 1`. -/
noncomputable instance instFintypeLukasiewiczChain (n : ℕ) [NeZero n] :
    Fintype (LukasiewiczChain n) :=
  Fintype.ofEquiv (Fin (n + 1)) (lukasiewiczChainEquivFin n)

/-- `LukasiewiczChain n` has cardinality `n + 1`. -/
theorem card_lukasiewiczChain (n : ℕ) [NeZero n] :
    Fintype.card (LukasiewiczChain n) = n + 1 :=
  (Fintype.card_congr (lukasiewiczChainEquivFin n).symm).trans (Fintype.card_fin (n + 1))

/-- For every `n ≥ 1`, `LukasiewiczChain n` is a finite `MVAlgebra.IsMVChain`. -/
theorem isMVChain_lukasiewiczChain (n : ℕ) [NeZero n] :
    MVAlgebra.IsMVChain (LukasiewiczChain n) := by
  let ι : MVHom (LukasiewiczChain n) (Set.Icc (0 : ℝ) 1) := (lukasiewiczChainSubalgebra n).subtype
  have hι : Function.Injective ι := (lukasiewiczChainSubalgebra n).subtype_injective
  refine ⟨⟨⟨MVAlgebra.mvZero, MVAlgebra.mvOne, fun h ↦ ?_⟩⟩, fun x y ↦ ?_⟩
  · have hval := congrArg (fun z : LukasiewiczChain n ↦ (ι z).1) h
    rw [ι.map_mvZero, ι.map_mvOne, coe_mvZero_icc, coe_mvOne_icc] at hval
    exact zero_ne_one hval
  · have hle (a b : LukasiewiczChain n) : MVAlgebra.mvLe a b ↔ MVAlgebra.mvLe (ι a) (ι b) := by
      rw [MVAlgebra.mvLe_def, MVAlgebra.mvLe_def, ← hι.eq_iff, ι.map_mvAdd, ι.map_mvNeg,
        ι.map_mvOne]
    rw [hle x y, hle y x]
    exact isContinuousChain_unitInterval (ι x) (ι y)

/-- For every `n ≥ 1`, the finite Łukasiewicz chain `LukasiewiczChain n` admits no operator `κ`
satisfying `κ x = x ⊕ ¬κ x`. -/
theorem not_exists_kappa_lukasiewiczChain (n : ℕ) [NeZero n] :
    ¬ ∃ κ : LukasiewiczChain n → LukasiewiczChain n,
      ∀ x : LukasiewiczChain n, κ x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (κ x)) := by
  rintro ⟨κ, hκ⟩
  have hn_ne : n ≠ 0 := NeZero.ne n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  have h0 := (hκ MVAlgebra.mvZero).trans (MVAlgebra.zero_mvAdd _)
  have h0_val : (κ MVAlgebra.mvZero).1.1 = 1 - (κ MVAlgebra.mvZero).1.1 :=
    congrArg (fun z : LukasiewiczChain n ↦ z.1.1) h0
  obtain ⟨k₀, _, hk₀⟩ := (κ MVAlgebra.mvZero).2
  have hn_even : n = 2 * k₀ := by
    have hmul : (2 * ((k₀ : ℝ) / (n : ℝ))) * (n : ℝ) = 1 * (n : ℝ) :=
      congrArg (· * (n : ℝ)) (by linarith [hk₀])
    rw [mul_assoc, div_mul_cancel₀ _ hn_pos.ne', one_mul] at hmul
    exact (Nat.cast_injective (R := ℝ) (by push_cast; exact hmul)).symm
  let e₁ : LukasiewiczChain n :=
    ⟨⟨(1 : ℝ) / (n : ℝ), div_nonneg zero_le_one hn_pos.le,
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))⟩, ⟨1, by omega, by simp⟩⟩
  have he₁_val : (κ e₁).1.1 = min (1 / (n : ℝ) + (1 - (κ e₁).1.1)) 1 :=
    congrArg (fun z : LukasiewiczChain n ↦ z.1.1) (hκ e₁)
  have hsum_le : 1 / (n : ℝ) + (1 - (κ e₁).1.1) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hk1_eq : (κ e₁).1.1 = 1 := he₁_val.trans (min_eq_right hgt.le)
    rw [hk1_eq, sub_self, add_zero] at hgt
    have : n < 1 := by exact_mod_cast (one_lt_div hn_pos).mp hgt
    omega
  rw [min_eq_left hsum_le] at he₁_val
  obtain ⟨k₁, _, hk₁⟩ := (κ e₁).2
  have hn_odd : 2 * k₁ = n + 1 := by
    have hmul : (2 * ((k₁ : ℝ) / (n : ℝ))) * (n : ℝ) = (1 / (n : ℝ) + 1) * (n : ℝ) :=
      congrArg (· * (n : ℝ)) (by linarith [hk₁])
    rw [mul_assoc, div_mul_cancel₀ _ hn_pos.ne', add_mul, div_mul_cancel₀ _ hn_pos.ne',
      one_mul, add_comm] at hmul
    exact Nat.cast_injective (R := ℝ) (by push_cast; exact hmul)
  omega

/-- For every `n ≥ 1`, there is no `ContinuousAlgebra (LukasiewiczChain n)` structure extending
`instMVAlgebraLukasiewiczChain n`. -/
theorem not_exists_continuousAlgebra_lukasiewiczChain (n : ℕ) [NeZero n] :
    ¬ ∃ C : ContinuousAlgebra (LukasiewiczChain n),
      C.toMVAlgebra = instMVAlgebraLukasiewiczChain n :=
  not_exists_continuousAlgebra_of_not_exists_kappa _ (not_exists_kappa_lukasiewiczChain n)

/-- For every `n ≥ 1`, the finite Łukasiewicz chain of length `n + 1` cannot be equipped with an
operator `κ` making it a continuous chain over its standard MV-algebra structure. -/
theorem not_exists_continuousChain_lukasiewiczChain {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ C : ContinuousAlgebra (LukasiewiczChain n),
      C.toMVAlgebra = @instMVAlgebraLukasiewiczChain n ⟨Nat.ne_of_gt hn⟩ ∧
        @IsContinuousChain (LukasiewiczChain n) C := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rintro ⟨C, hC, _⟩
  exact not_exists_continuousAlgebra_lukasiewiczChain n ⟨C, hC⟩

private lemma changChain_fst_eq_zero_or_one (x : MVAlgebra.ChangChain) :
    (ofLex x.1).1 = 0 ∨ (ofLex x.1).1 = 1 := by
  have h0 : (0 : ℤ) ≤ (ofLex x.1).1 := (Prod.Lex.le_iff.mp x.2.1).elim le_of_lt (fun h ↦ h.1.le)
  have h1 : (ofLex x.1).1 ≤ 1 := (Prod.Lex.le_iff.mp x.2.2).elim le_of_lt (fun h ↦ h.1.le)
  omega

/-- In Chang's MV-algebra of infinitesimals `MVAlgebra.ChangChain`, there is no element `y`
satisfying `y = 0 ⊕ ¬y`. -/
theorem not_exists_c7_changChain_mvZero :
    ¬ ∃ y : MVAlgebra.ChangChain, y = MVAlgebra.mvAdd MVAlgebra.mvZero (MVAlgebra.mvNeg y) := by
  rintro ⟨y, hy⟩
  rw [MVAlgebra.zero_mvAdd] at hy
  have hfst := congrArg (fun z : MVAlgebra.ChangChain ↦ (ofLex z.1).1) hy
  rw [coe_mvNeg_icc] at hfst
  change (ofLex y.1).1 = 1 - (ofLex y.1).1 at hfst
  omega

/-- In Chang's MV-algebra of infinitesimals `MVAlgebra.ChangChain`, there is no element `y`
satisfying `y = ε ⊕ ¬y` at the infinitesimal generator `ε = MVAlgebra.ChangChain.eps`. -/
theorem not_exists_c7_changChain_eps :
    ¬ ∃ y : MVAlgebra.ChangChain,
      y = MVAlgebra.mvAdd MVAlgebra.ChangChain.eps (MVAlgebra.mvNeg y) := by
  rintro ⟨y, hy⟩
  have hfst := congrArg (fun z : MVAlgebra.ChangChain ↦ (ofLex z.1).1) hy
  rw [coe_mvAdd_icc, coe_mvNeg_icc] at hfst
  rcases changChain_fst_eq_zero_or_one y with hy0 | hy1
  · have hsum_fst : (ofLex (MVAlgebra.ChangChain.eps.1 + (MVAlgebra.changUnit - y.1))).1 = 1 := by
      change (0 : ℤ) + (1 - (ofLex y.1).1) = 1; omega
    have hinf_fst :
        (ofLex ((MVAlgebra.ChangChain.eps.1 + (MVAlgebra.changUnit - y.1)) ⊓
          MVAlgebra.changUnit)).1 = 1 := by
      rcases le_total (MVAlgebra.ChangChain.eps.1 + (MVAlgebra.changUnit - y.1))
          MVAlgebra.changUnit with hle | hle
      · rw [inf_eq_left.mpr hle]; exact hsum_fst
      · rw [inf_eq_right.mpr hle]; rfl
    rw [hy0, hinf_fst] at hfst; exact zero_ne_one hfst
  · have hle : MVAlgebra.ChangChain.eps.1 + (MVAlgebra.changUnit - y.1) ≤ MVAlgebra.changUnit :=
      Prod.Lex.le_iff.mpr (Or.inl (by change (0 : ℤ) + (1 - (ofLex y.1).1) < 1; omega))
    rw [inf_eq_left.mpr hle] at hfst
    change (ofLex y.1).1 = 0 + (1 - (ofLex y.1).1) at hfst; omega

/-- Chang's MV-algebra of infinitesimals `MVAlgebra.ChangChain` admits no operator `κ` satisfying
`κ x = x ⊕ ¬κ x`. -/
theorem not_exists_kappa_changChain :
    ¬ ∃ κ : MVAlgebra.ChangChain → MVAlgebra.ChangChain,
      ∀ x : MVAlgebra.ChangChain, κ x = MVAlgebra.mvAdd x (MVAlgebra.mvNeg (κ x)) := by
  rintro ⟨κ, hκ⟩
  exact not_exists_c7_changChain_eps ⟨κ MVAlgebra.ChangChain.eps, hκ MVAlgebra.ChangChain.eps⟩

/-- Chang's MV-algebra of infinitesimals `MVAlgebra.ChangChain` admits no `ContinuousAlgebra`
structure extending its canonical `MVAlgebra` instance. -/
theorem not_exists_continuousAlgebra_changChain :
    ¬ ∃ C : ContinuousAlgebra MVAlgebra.ChangChain,
      C.toMVAlgebra = (inferInstance : MVAlgebra MVAlgebra.ChangChain) :=
  not_exists_continuousAlgebra_of_not_exists_kappa _ not_exists_kappa_changChain

end NonExamples

/-! ### Section 8: Continuous Subalgebras and the Smallest Continuous Subalgebra of `[0, 1]` -/

section ContinuousSubalgebraAndDyadics

/-- Bundled continuous subalgebra of a continuous algebra `A`: an `MVSubalgebra A` additionally
closed under `ContinuousAlgebra.kappa`. -/
structure ContinuousSubalgebra (A : Type*) [ContinuousAlgebra A] extends MVSubalgebra A where
  /-- Closure under `ContinuousAlgebra.kappa`. -/
  kappa_mem' : ∀ {x : A}, x ∈ carrier → ContinuousAlgebra.kappa x ∈ carrier

namespace ContinuousSubalgebra
variable {A : Type*} [ContinuousAlgebra A]

/-- `SetLike` instance for bundled continuous subalgebras. -/
instance instSetLike : SetLike (ContinuousSubalgebra A) A :=
  ⟨fun S ↦ S.carrier, fun S₁ S₂ h ↦ by
    cases S₁ with | mk m₁ _ => cases S₂ with | mk m₂ _ => congr; exact SetLike.coe_injective h⟩

/-- Inclusion partial order on `ContinuousSubalgebra A`. -/
instance instPartialOrder : PartialOrder (ContinuousSubalgebra A) :=
  PartialOrder.ofSetLike (ContinuousSubalgebra A)

/-- Extensionality for `ContinuousSubalgebra A`. -/
@[ext]
theorem ext {S₁ S₂ : ContinuousSubalgebra A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp] theorem mvZero_mem (S : ContinuousSubalgebra A) : MVAlgebra.mvZero ∈ S :=
  S.toMVSubalgebra.mvZero_mem
@[simp] theorem mvOne_mem (S : ContinuousSubalgebra A) : MVAlgebra.mvOne ∈ S :=
  S.toMVSubalgebra.mvOne_mem
theorem mvNeg_mem (S : ContinuousSubalgebra A) {x : A} (hx : x ∈ S) : MVAlgebra.mvNeg x ∈ S :=
  S.toMVSubalgebra.mvNeg_mem hx
theorem mvAdd_mem (S : ContinuousSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvAdd x y ∈ S := S.toMVSubalgebra.mvAdd_mem hx hy
theorem mvMul_mem (S : ContinuousSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    MVAlgebra.mvMul x y ∈ S := S.toMVSubalgebra.mvMul_mem hx hy
theorem kappa_mem (S : ContinuousSubalgebra A) {x : A} (hx : x ∈ S) :
    ContinuousAlgebra.kappa x ∈ S := S.kappa_mem' hx
theorem dualKappa_mem (S : ContinuousSubalgebra A) {x : A} (hx : x ∈ S) :
    dualKappa x ∈ S := S.mvNeg_mem (S.kappa_mem (S.mvNeg_mem hx))

/-- Arbitrary infimum of continuous subalgebras, given by carrier intersection. -/
instance instInfSet : InfSet (ContinuousSubalgebra A) :=
  ⟨fun s ↦
    { carrier := ⋂ S ∈ s, (S : Set A)
      mvZero_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.mvZero_mem
      mvNeg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.mvNeg_mem (Set.mem_iInter₂.mp hx S hS)
      mvAdd_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.mvAdd_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      kappa_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.kappa_mem (Set.mem_iInter₂.mp hx S hS) }⟩

@[simp] theorem mem_sInf {s : Set (ContinuousSubalgebra A)} {x : A} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := Set.mem_iInter₂

/-- Arbitrary supremum of continuous subalgebras. -/
instance instSupSet : SupSet (ContinuousSubalgebra A) :=
  ⟨fun s ↦ sInf {T : ContinuousSubalgebra A | ∀ S ∈ s, S ≤ T}⟩

/-- Complete lattice structure on `ContinuousSubalgebra A` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (ContinuousSubalgebra A) where
  sup S₁ S₂ := sInf {T | S₁ ≤ T ∧ S₂ ≤ T}
  inf S₁ S₂ :=
    { toMVSubalgebra := S₁.toMVSubalgebra ⊓ S₂.toMVSubalgebra
      kappa_mem' := fun hx ↦ ⟨S₁.kappa_mem hx.1, S₂.kappa_mem hx.2⟩ }
  sSup := sSup
  sInf := sInf
  top := { toMVSubalgebra := ⊤, kappa_mem' := fun _ ↦ trivial }
  bot := sInf Set.univ
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hT ↦ hT.2 hx
  sup_le _ _ T h₁ h₂ _ hx := mem_sInf.mp hx T ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le S _ hx := mem_sInf.mp hx S trivial
  isLUB_sSup _ := ⟨fun S hS _ hx ↦ mem_sInf.mpr fun _ hT ↦ hT S hS hx,
    fun T hT _ hx ↦ mem_sInf.mp hx T hT⟩
  isGLB_sInf _ := ⟨fun S hS _ hx ↦ mem_sInf.mp hx S hS,
    fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩

/-- Continuous subalgebra generated by a subset `s : Set A`. -/
def span (s : Set A) : ContinuousSubalgebra A := sInf {S : ContinuousSubalgebra A | s ⊆ S}

theorem span_def (s : Set A) : span s = sInf {S : ContinuousSubalgebra A | s ⊆ S} := rfl
theorem subset_span (s : Set A) : s ⊆ span s := fun _ hx ↦ mem_sInf.mpr fun _ hS ↦ hS hx

@[simp, grind =]
theorem span_le {s : Set A} {S : ContinuousSubalgebra A} : span s ≤ S ↔ s ⊆ S :=
  ⟨fun h _ hx ↦ h (subset_span s hx), fun h _ hx ↦ mem_sInf.mp hx S h⟩

/-- Induced `ContinuousAlgebra` structure on the subtype of a `ContinuousSubalgebra A`. -/
instance instContinuousAlgebra (S : ContinuousSubalgebra A) : ContinuousAlgebra S where
  toMVAlgebra := S.toMVSubalgebra.instMVAlgebra
  kappa x := ⟨ContinuousAlgebra.kappa x.1, S.kappa_mem x.2⟩
  kappa_eq_mvAdd_mvNeg_kappa x :=
    Subtype.ext (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa x.1)
  mvAdd_mvImp_kappa_mvSub_eq_mvOne x y :=
    Subtype.ext (ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne x.1 y.1)

@[simp, norm_cast]
theorem coe_kappa (S : ContinuousSubalgebra A) (x : S) :
    ((ContinuousAlgebra.kappa x : S) : A) = ContinuousAlgebra.kappa (x : A) := rfl

end ContinuousSubalgebra

/-- Dyadic unit-interval continuous subalgebra
`M = {a / 2^b | 0 ≤ a ≤ 2^b, a, b ∈ ℕ} ⊆ Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicSubalgebra : ContinuousSubalgebra (Set.Icc (0 : ℝ) 1) where
  carrier := {x : Set.Icc (0 : ℝ) 1 | ∃ a b : ℕ, a ≤ 2 ^ b ∧ x.1 = (a : ℝ) / (2 : ℝ) ^ b}
  mvZero_mem' := ⟨0, 0, Nat.zero_le _, by simp⟩
  mvNeg_mem' := by
    rintro x ⟨a, b, hab, hxa⟩
    have hpow : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
    refine ⟨2 ^ b - a, b, Nat.sub_le _ _, ?_⟩
    rw [coe_mvNeg_icc, hxa, Nat.cast_sub hab, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hpow]
  mvAdd_mem' := by
    rintro x y ⟨a₁, b₁, _, hx₁⟩ ⟨a₂, b₂, _, hy₂⟩
    have hpow₁ : (2 : ℝ) ^ b₁ ≠ 0 := pow_ne_zero b₁ two_ne_zero
    have hpow₂ : (2 : ℝ) ^ b₂ ≠ 0 := pow_ne_zero b₂ two_ne_zero
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (b₁ + b₂) := pow_pos zero_lt_two (b₁ + b₂)
    refine ⟨min (a₁ * 2 ^ b₂ + a₂ * 2 ^ b₁) (2 ^ (b₁ + b₂)), b₁ + b₂, Nat.min_le_right _ _, ?_⟩
    rw [coe_mvAdd_icc, hx₁, hy₂]
    have hsum : (a₁ : ℝ) / (2 : ℝ) ^ b₁ + (a₂ : ℝ) / (2 : ℝ) ^ b₂ =
        (((a₁ * 2 ^ b₂ + a₂ * 2 ^ b₁ : ℕ) : ℝ)) / (2 : ℝ) ^ (b₁ + b₂) := by
      rw [pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat]; field_simp [hpow₁, hpow₂]
    change min ((a₁ : ℝ) / (2 : ℝ) ^ b₁ + (a₂ : ℝ) / (2 : ℝ) ^ b₂) 1 = _
    rw [hsum, ← div_self hpow_pos.ne', Nat.cast_min]
    have hcast : ((2 ^ (b₁ + b₂) : ℕ) : ℝ) = (2 : ℝ) ^ (b₁ + b₂) := by push_cast; rfl
    rw [hcast]
    rcases le_total (a₁ * 2 ^ b₂ + a₂ * 2 ^ b₁) (2 ^ (b₁ + b₂)) with hle | hle
    · have hle' : ((a₁ * 2 ^ b₂ + a₂ * 2 ^ b₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b₁ + b₂) := by
        rw [← hcast]; exact_mod_cast hle
      rw [min_eq_left (div_le_div_of_nonneg_right hle' hpow_pos.le), min_eq_left hle']
    · have hle' : (2 : ℝ) ^ (b₁ + b₂) ≤ ((a₁ * 2 ^ b₂ + a₂ * 2 ^ b₁ : ℕ) : ℝ) := by
        rw [← hcast]; exact_mod_cast hle
      rw [min_eq_right (div_le_div_of_nonneg_right hle' hpow_pos.le), min_eq_right hle']
  kappa_mem' := by
    rintro x ⟨a, b, hab, hxa⟩
    have hpow : (2 : ℝ) ^ b ≠ 0 := pow_ne_zero b two_ne_zero
    refine ⟨a + 2 ^ b, b + 1, by rw [Nat.pow_succ]; omega, ?_⟩
    rw [val_kappa_unitInterval, hxa, pow_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow]

@[simp, grind =]
theorem mem_dyadicSubalgebra_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ dyadicSubalgebra ↔ ∃ a b : ℕ, a ≤ 2 ^ b ∧ x.1 = (a : ℝ) / (2 : ℝ) ^ b := Iff.rfl

/-- `0 ∈ dyadicSubalgebra`. -/
theorem mvZero_mem_dyadicSubalgebra :
    (MVAlgebra.mvZero : Set.Icc (0 : ℝ) 1) ∈ dyadicSubalgebra := dyadicSubalgebra.mvZero_mem

/-- `1 ∈ dyadicSubalgebra`. -/
theorem mvOne_mem_dyadicSubalgebra :
    (MVAlgebra.mvOne : Set.Icc (0 : ℝ) 1) ∈ dyadicSubalgebra := dyadicSubalgebra.mvOne_mem

/-- Any subset `M'` of `Set.Icc (0 : ℝ) 1` containing `0` and `1` and closed under `MVAlgebra.mvNeg`
and `ContinuousAlgebra.kappa` contains every dyadic rational in `dyadicSubalgebra`. -/
theorem dyadicSubalgebra_subset_of_closed {M' : Set (Set.Icc (0 : ℝ) 1)}
    (h0 : MVAlgebra.mvZero ∈ M') (h1 : MVAlgebra.mvOne ∈ M')
    (hNeg : ∀ x ∈ M', MVAlgebra.mvNeg x ∈ M')
    (hKappa : ∀ x ∈ M', ContinuousAlgebra.kappa x ∈ M') :
    (dyadicSubalgebra : Set (Set.Icc (0 : ℝ) 1)) ⊆ M' := by
  have hind : ∀ (b : ℕ) (x : Set.Icc (0 : ℝ) 1),
      (∃ a : ℕ, a ≤ 2 ^ b ∧ x.1 = (a : ℝ) / (2 : ℝ) ^ b) → x ∈ M' := by
    intro b; induction b with
    | zero =>
      rintro x ⟨a, ha, hxa⟩
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · have hx0 : x = MVAlgebra.mvZero := Subtype.ext (by simpa using hxa)
        exact hx0 ▸ h0
      · have hx1 : x = MVAlgebra.mvOne := Subtype.ext (by simpa [coe_mvOne_icc] using hxa)
        exact hx1 ▸ h1
    | succ k ih =>
      have upper : ∀ (z : Set.Icc (0 : ℝ) 1) (a₀ : ℕ),
          2 ^ k ≤ a₀ → a₀ ≤ 2 ^ (k + 1) → z.1 = (a₀ : ℝ) / (2 : ℝ) ^ (k + 1) → z ∈ M' := by
        intro z a₀ hlo hhi hza
        let a' := a₀ - 2 ^ k
        have ha'_le : a' ≤ 2 ^ k := by rw [Nat.pow_succ] at hhi; omega
        have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
        let y : Set.Icc (0 : ℝ) 1 :=
          ⟨(a' : ℝ) / (2 : ℝ) ^ k, div_nonneg (Nat.cast_nonneg a') hpow.le,
            (div_le_one hpow).mpr (by
              have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
              rw [← hc]; exact_mod_cast ha'_le)⟩
        have hky : ContinuousAlgebra.kappa y = z := Subtype.ext <| by
          rw [val_kappa_unitInterval, hza, pow_succ]
          have hcast : (a' : ℝ) + (2 : ℝ) ^ k = (a₀ : ℝ) := by
            rw [← Nat.sub_add_cancel hlo, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
          change ((a' : ℝ) / (2 : ℝ) ^ k + 1) / 2 = (a₀ : ℝ) / ((2 : ℝ) ^ k * 2)
          field_simp [hpow.ne']; linarith [hcast]
        exact hky ▸ hKappa y (ih y ⟨a', ha'_le, rfl⟩)
      rintro x ⟨a₀, ha₀, hxa₀⟩
      rcases le_or_gt (2 ^ k) a₀ with hge | hlt
      · exact upper x a₀ hge ha₀ hxa₀
      · let a₁ := 2 ^ (k + 1) - a₀
        have ha₁_lo : 2 ^ k ≤ a₁ := by dsimp only [a₁]; rw [Nat.pow_succ]; omega
        have hpow1 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) two_ne_zero
        have hneg_val : (MVAlgebra.mvNeg x).1 = (a₁ : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [coe_mvNeg_icc, hxa₀]; dsimp only [a₁]
          rw [Nat.cast_sub ha₀, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hpow1]
        simpa only [MVAlgebra.mvNeg_neg] using
          hNeg (MVAlgebra.mvNeg x) (upper (MVAlgebra.mvNeg x) a₁ ha₁_lo (Nat.sub_le _ _) hneg_val)
  rintro x ⟨a, b, hab, hxa⟩; exact hind b x ⟨a, hab, hxa⟩

/-- Every continuous subalgebra of `Set.Icc (0 : ℝ) 1` contains `dyadicSubalgebra`. -/
theorem dyadicSubalgebra_le (S : ContinuousSubalgebra (Set.Icc (0 : ℝ) 1)) :
    dyadicSubalgebra ≤ S :=
  dyadicSubalgebra_subset_of_closed S.mvZero_mem S.mvOne_mem
    (fun _ hx ↦ S.mvNeg_mem hx) (fun _ hx ↦ S.kappa_mem hx)

/-- `dyadicSubalgebra` is the least (`⊥`) continuous subalgebra of `Set.Icc (0 : ℝ) 1`. -/
theorem dyadicSubalgebra_eq_bot :
    dyadicSubalgebra = (⊥ : ContinuousSubalgebra (Set.Icc (0 : ℝ) 1)) :=
  le_antisymm (fun _ hx ↦ ContinuousSubalgebra.mem_sInf.mpr fun S _ ↦ dyadicSubalgebra_le S hx)
    bot_le

/-- `dyadicSubalgebra` is the continuous subalgebra of `Set.Icc (0 : ℝ) 1` generated by `{0, 1}`. -/
theorem dyadicSubalgebra_eq_span :
    dyadicSubalgebra =
      ContinuousSubalgebra.span ({MVAlgebra.mvZero, MVAlgebra.mvOne} : Set (Set.Icc (0 : ℝ) 1)) :=
  le_antisymm
    (fun _ hx ↦ ContinuousSubalgebra.mem_sInf.mpr fun S _ ↦ dyadicSubalgebra_le S hx)
    (ContinuousSubalgebra.span_le.mpr fun _ hx ↦
      hx.elim (fun h ↦ h ▸ mvZero_mem_dyadicSubalgebra) (fun h ↦ h ▸ mvOne_mem_dyadicSubalgebra))

/-- `dyadicSubalgebra` is the infimum (`sInf`) of all continuous subalgebras of
`Set.Icc (0 : ℝ) 1` containing `{0, 1}`. -/
theorem dyadicSubalgebra_eq_sInf :
    dyadicSubalgebra =
      sInf {S : ContinuousSubalgebra (Set.Icc (0 : ℝ) 1) |
        ({MVAlgebra.mvZero, MVAlgebra.mvOne} : Set (Set.Icc (0 : ℝ) 1)) ⊆ S} :=
  dyadicSubalgebra_eq_span

end ContinuousSubalgebraAndDyadics

end Papers.arxiv_2501_13114
