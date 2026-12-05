module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Grant, Kyle Hambrook, Alex
   Rusterholtz, "L'Hôpital's Rule is Equivalent to the Least Upper Bound Property",
   arXiv:2505.23092 (v1), https://arxiv.org/abs/2505.23092v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23092.Incompleteness
public import Papers.arxiv_2505_23092.Remarks

import Mathlib.Tactic.TFAE

/-!
# Main Equivalence Theorem, Real Benchmarks, and Separation Witnesses

This module integrates the forward calculus implications from `Remarks` with the Archimedean and
non-Archimedean incompleteness constructions from `Incompleteness` to prove the main equivalence
theorem of `arXiv:2505.23092v1` under standard Lean axioms: over an arbitrary ordered field `F`
equipped with its order topology, the Least Upper Bound Property, L'Hôpital's Rule, Taylor's Theorem
with Peano Remainder, and the Limit of Derivatives Property are mutually equivalent.

In addition, we unite this four-way equivalence with the classical completeness characterizations
from the introduction and remarks into a ten-way equivalence, verify that every property defined in
the paper holds on `ℝ`, establish separation and counterexample witnesses on `ℚ` and the formal
Laurent series field `Lex (LaurentSeries ℝ)`, and verify joint hypothesis non-vacuity of
`LHopitalRule ℝ`, `TaylorPeanoProperty ℝ`, and `LimitOfDerivativesProperty ℝ` on concrete
non-constant polynomial examples.

## Main declarations

* Cross-implications, pairwise equivalences, and multi-way equivalences:
  `lHopitalRule_imp_leastUpperBoundProperty`,
  `leastUpperBoundProperty_imp_taylorPeanoProperty`,
  `leastUpperBoundProperty_imp_limitOfDerivativesProperty`,
  `taylorPeanoProperty_imp_lHopitalRule`,
  `taylorPeanoProperty_imp_limitOfDerivativesProperty`,
  `limitOfDerivativesProperty_imp_lHopitalRule`,
  `limitOfDerivativesProperty_imp_taylorPeanoProperty`,
  `leastUpperBoundProperty_iff_lHopitalRule`,
  `leastUpperBoundProperty_iff_taylorPeanoProperty`,
  `leastUpperBoundProperty_iff_limitOfDerivativesProperty`,
  `lHopitalRule_iff_taylorPeanoProperty`,
  `lHopitalRule_iff_limitOfDerivativesProperty`,
  `taylorPeanoProperty_iff_limitOfDerivativesProperty`,
  `leastUpperBoundProperty_tfae`,
  `leastUpperBoundProperty_of_lHopitalRule_and_countableCofinality`,
  `lHopitalRule_and_countableCofinality_iff_leastUpperBoundProperty`,
  `leastUpperBoundProperty_tfae_extended`.
* Verification of all ordered-field properties on `ℝ`:
  `archimedeanProperty_real`, `countableCofinality_real`, `meanValueProperty_real`,
  `taylorLagrangeProperty_real`, `taylorPeanoProperty_real`, `lHopitalRule_real`,
  `lHopitalRuleVerbatim_real`, `limitOfDerivativesProperty_real`,
  `monotoneConvergenceProperty_real`, `intermediateValueProperty_real`,
  `extremeValueProperty_real`, `cauchyCompleteProperty_real`.
* Separation and errata witnesses on `ℚ` and `Lex (LaurentSeries ℝ)`:
  `rat_not_lHopitalRule`, `rat_not_taylorPeanoProperty`,
  `rat_not_limitOfDerivativesProperty`, `rat_not_meanValueProperty`,
  `rat_not_taylorLagrangeProperty`, `rat_lHopitalRuleVerbatim_counterexample`,
  `rat_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim`,
  `laurentSeries_not_lHopitalRule_of_orderTopology`,
  `laurentSeries_not_taylorPeanoProperty_of_orderTopology`,
  `laurentSeries_not_limitOfDerivativesProperty_of_orderTopology`,
  `laurentSeries_not_lHopitalRule`, `laurentSeries_not_taylorPeanoProperty`,
  `laurentSeries_not_limitOfDerivativesProperty`,
  `laurentSeries_lHopitalRuleVerbatim_counterexample`,
  `laurentSeries_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim`.
* Concrete non-degenerate polynomial benchmarks on `ℝ`:
  `real_lHopitalRule_cubic_over_sq_example`,
  `real_taylorPeano_cubic_at_one_example`,
  `real_limitOfDerivatives_sq_at_one_example`.

## Source correspondence

* `L_Hopital_2025_05_27.tex`, Section 1 (lines 83–91 of `arXiv:2505.23092v1`):
  `leastUpperBoundProperty_of_lHopitalRule_and_countableCofinality`,
  `lHopitalRule_and_countableCofinality_iff_leastUpperBoundProperty`,
  `lHopitalRule_imp_leastUpperBoundProperty`,
  `leastUpperBoundProperty_tfae_extended`.
* `L_Hopital_2025_05_27.tex`, Section 2 (line 106 of `arXiv:2505.23092v1`):
  `archimedeanProperty_real`, `countableCofinality_real`, `meanValueProperty_real`,
  `taylorLagrangeProperty_real`, `taylorPeanoProperty_real`, `lHopitalRule_real`,
  `limitOfDerivativesProperty_real`, `monotoneConvergenceProperty_real`,
  `intermediateValueProperty_real`, `extremeValueProperty_real`, `cauchyCompleteProperty_real`.
* `L_Hopital_2025_05_27.tex`, Section 3 (lines 186–325 of `arXiv:2505.23092v1`):
  `taylorPeanoProperty_imp_lHopitalRule`, `taylorPeanoProperty_imp_limitOfDerivativesProperty`,
  `limitOfDerivativesProperty_imp_lHopitalRule`,
  `limitOfDerivativesProperty_imp_taylorPeanoProperty`,
  `leastUpperBoundProperty_iff_lHopitalRule`,
  `leastUpperBoundProperty_iff_taylorPeanoProperty`,
  `leastUpperBoundProperty_iff_limitOfDerivativesProperty`,
  `lHopitalRule_iff_taylorPeanoProperty`,
  `lHopitalRule_iff_limitOfDerivativesProperty`,
  `taylorPeanoProperty_iff_limitOfDerivativesProperty`,
  `leastUpperBoundProperty_tfae`.

## Formalization Notes

Section 2 (`L_Hopital_2025_05_27.tex`, lines 138–140 of `arXiv:2505.23092v1`) states L'Hôpital's
Rule under single-point differentiability at `a` with `g'(a) ≠ 0` and `f(a) = f'(a) = g(a) = 0`
(`LHopitalRuleVerbatim`), for which the `n = 1` Taylor–Peano argument of lines 205–210 applies in
every ordered field (`lHopitalRuleVerbatim_holds`). Consequently `LHopitalRuleVerbatim` holds on
both `ℚ` and `Lex (LaurentSeries ℝ)` despite the failure of `LeastUpperBoundProperty`,
`LHopitalRule`, `TaylorPeanoProperty`, and `LimitOfDerivativesProperty`
(`rat_lHopitalRuleVerbatim_counterexample`,
`rat_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim`,
`laurentSeries_lHopitalRuleVerbatim_counterexample`,
`laurentSeries_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim`). Under the standard
punctured-neighborhood formulation `LHopitalRule` used in lines 201–203 and 212–216, the
implication `TaylorPeanoProperty F → LHopitalRule F` (`taylorPeanoProperty_imp_lHopitalRule`) holds
via the `n = 2` incompleteness construction (`taylorPeanoProperty_imp_leastUpperBoundProperty`) and
`leastUpperBoundProperty_imp_lHopitalRule`, establishing the full four-way equivalence
(`leastUpperBoundProperty_tfae`).
-/

public section

namespace Papers.arxiv_2505_23092

/-! ### 1. Main equivalence theorem and extended completeness characterizations -/

section MainEquivalence

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- In any ordered field `F` equipped with its order topology, `LHopitalRule F` implies
`LeastUpperBoundProperty F` without any cofinality hypothesis. -/
theorem lHopitalRule_imp_leastUpperBoundProperty (h : LHopitalRule F) :
    LeastUpperBoundProperty F :=
  limitOfDerivativesProperty_imp_leastUpperBoundProperty
    (lHopitalRule_imp_limitOfDerivativesProperty h)

/-- In any ordered field `F` equipped with its order topology, `LeastUpperBoundProperty F` implies
`TaylorPeanoProperty F`. -/
theorem leastUpperBoundProperty_imp_taylorPeanoProperty (h : LeastUpperBoundProperty F) :
    TaylorPeanoProperty F :=
  lHopitalRule_imp_taylorPeanoProperty (leastUpperBoundProperty_imp_lHopitalRule h)

/-- In any ordered field `F` equipped with its order topology, `LeastUpperBoundProperty F` implies
`LimitOfDerivativesProperty F`. -/
theorem leastUpperBoundProperty_imp_limitOfDerivativesProperty (h : LeastUpperBoundProperty F) :
    LimitOfDerivativesProperty F :=
  lHopitalRule_imp_limitOfDerivativesProperty (leastUpperBoundProperty_imp_lHopitalRule h)

/-- In any ordered field `F` equipped with its order topology, `TaylorPeanoProperty F` implies
`LHopitalRule F`. -/
theorem taylorPeanoProperty_imp_lHopitalRule (h : TaylorPeanoProperty F) : LHopitalRule F :=
  leastUpperBoundProperty_imp_lHopitalRule (taylorPeanoProperty_imp_leastUpperBoundProperty h)

/-- In any ordered field `F` equipped with its order topology, `TaylorPeanoProperty F` implies
`LimitOfDerivativesProperty F`. -/
theorem taylorPeanoProperty_imp_limitOfDerivativesProperty (h : TaylorPeanoProperty F) :
    LimitOfDerivativesProperty F :=
  lHopitalRule_imp_limitOfDerivativesProperty (taylorPeanoProperty_imp_lHopitalRule h)

/-- In any ordered field `F` equipped with its order topology, `LimitOfDerivativesProperty F`
implies `LHopitalRule F`. -/
theorem limitOfDerivativesProperty_imp_lHopitalRule (h : LimitOfDerivativesProperty F) :
    LHopitalRule F :=
  leastUpperBoundProperty_imp_lHopitalRule
    (limitOfDerivativesProperty_imp_leastUpperBoundProperty h)

/-- In any ordered field `F` equipped with its order topology, `LimitOfDerivativesProperty F`
implies `TaylorPeanoProperty F`. -/
theorem limitOfDerivativesProperty_imp_taylorPeanoProperty (h : LimitOfDerivativesProperty F) :
    TaylorPeanoProperty F :=
  lHopitalRule_imp_taylorPeanoProperty (limitOfDerivativesProperty_imp_lHopitalRule h)

/-- `LeastUpperBoundProperty F` holds if and only if `LHopitalRule F` holds. -/
theorem leastUpperBoundProperty_iff_lHopitalRule :
    LeastUpperBoundProperty F ↔ LHopitalRule F :=
  ⟨leastUpperBoundProperty_imp_lHopitalRule, lHopitalRule_imp_leastUpperBoundProperty⟩

/-- `LeastUpperBoundProperty F` holds if and only if `TaylorPeanoProperty F` holds. -/
theorem leastUpperBoundProperty_iff_taylorPeanoProperty :
    LeastUpperBoundProperty F ↔ TaylorPeanoProperty F :=
  ⟨leastUpperBoundProperty_imp_taylorPeanoProperty, taylorPeanoProperty_imp_leastUpperBoundProperty⟩

/-- `LeastUpperBoundProperty F` holds if and only if `LimitOfDerivativesProperty F` holds. -/
theorem leastUpperBoundProperty_iff_limitOfDerivativesProperty :
    LeastUpperBoundProperty F ↔ LimitOfDerivativesProperty F :=
  ⟨leastUpperBoundProperty_imp_limitOfDerivativesProperty,
    limitOfDerivativesProperty_imp_leastUpperBoundProperty⟩

/-- `LHopitalRule F` holds if and only if `TaylorPeanoProperty F` holds. -/
theorem lHopitalRule_iff_taylorPeanoProperty :
    LHopitalRule F ↔ TaylorPeanoProperty F :=
  ⟨lHopitalRule_imp_taylorPeanoProperty, taylorPeanoProperty_imp_lHopitalRule⟩

/-- `LHopitalRule F` holds if and only if `LimitOfDerivativesProperty F` holds. -/
theorem lHopitalRule_iff_limitOfDerivativesProperty :
    LHopitalRule F ↔ LimitOfDerivativesProperty F :=
  ⟨lHopitalRule_imp_limitOfDerivativesProperty, limitOfDerivativesProperty_imp_lHopitalRule⟩

/-- `TaylorPeanoProperty F` holds if and only if `LimitOfDerivativesProperty F` holds. -/
theorem taylorPeanoProperty_iff_limitOfDerivativesProperty :
    TaylorPeanoProperty F ↔ LimitOfDerivativesProperty F :=
  ⟨taylorPeanoProperty_imp_limitOfDerivativesProperty,
    limitOfDerivativesProperty_imp_taylorPeanoProperty⟩

/-- In an arbitrary ordered field `F` equipped with its order topology, the Least Upper Bound
Property, L'Hôpital's Rule, Taylor's Theorem with Peano Remainder, and the Limit of Derivatives
Property are all equivalent. -/
theorem leastUpperBoundProperty_tfae :
    List.TFAE
      [LeastUpperBoundProperty F,
       LHopitalRule F,
       TaylorPeanoProperty F,
       LimitOfDerivativesProperty F] := by
  tfae_have 1 → 2 := leastUpperBoundProperty_imp_lHopitalRule
  tfae_have 2 → 3 := lHopitalRule_imp_taylorPeanoProperty
  tfae_have 3 → 2 := taylorPeanoProperty_imp_lHopitalRule
  tfae_have 2 → 4 := lHopitalRule_imp_limitOfDerivativesProperty
  tfae_have 4 → 1 := limitOfDerivativesProperty_imp_leastUpperBoundProperty
  tfae_finish

/-- Deveau–Teismann implication: `LHopitalRule F` together with `CountableCofinality F` implies
`LeastUpperBoundProperty F` as an immediate consequence of
`leastUpperBoundProperty_iff_lHopitalRule` (with `CountableCofinality F` superfluous). -/
theorem leastUpperBoundProperty_of_lHopitalRule_and_countableCofinality :
    LHopitalRule F ∧ CountableCofinality F → LeastUpperBoundProperty F :=
  fun h ↦ leastUpperBoundProperty_iff_lHopitalRule.mpr h.1

/-- Conjoining `CountableCofinality F` with `LHopitalRule F` remains equivalent to
`LeastUpperBoundProperty F`, since `LeastUpperBoundProperty F` implies `ArchimedeanProperty F` and
hence `CountableCofinality F`. -/
theorem lHopitalRule_and_countableCofinality_iff_leastUpperBoundProperty :
    LHopitalRule F ∧ CountableCofinality F ↔ LeastUpperBoundProperty F :=
  ⟨leastUpperBoundProperty_of_lHopitalRule_and_countableCofinality, fun h ↦
    ⟨leastUpperBoundProperty_imp_lHopitalRule h,
      archimedeanProperty_imp_countableCofinality
        (archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty.mpr h).1⟩⟩

/-- Extended ten-way equivalence over an ordered field `F` equipped with its order topology,
uniting `LeastUpperBoundProperty`, `LHopitalRule`, `TaylorPeanoProperty`,
`LimitOfDerivativesProperty`, `MeanValueProperty`, `TaylorLagrangeProperty`,
`MonotoneConvergenceProperty`, `IntermediateValueProperty`, `ExtremeValueProperty`, and
`ArchimedeanProperty F ∧ CauchyCompleteProperty F`. -/
theorem leastUpperBoundProperty_tfae_extended :
    List.TFAE
      [LeastUpperBoundProperty F,
       LHopitalRule F,
       TaylorPeanoProperty F,
       LimitOfDerivativesProperty F,
       MeanValueProperty F,
       TaylorLagrangeProperty F,
       MonotoneConvergenceProperty F,
       IntermediateValueProperty F,
       ExtremeValueProperty F,
       ArchimedeanProperty F ∧ CauchyCompleteProperty F] := by
  tfae_have 1 ↔ 2 := leastUpperBoundProperty_iff_lHopitalRule
  tfae_have 1 ↔ 3 := leastUpperBoundProperty_iff_taylorPeanoProperty
  tfae_have 1 ↔ 4 := leastUpperBoundProperty_iff_limitOfDerivativesProperty
  tfae_have 1 ↔ 5 := leastUpperBoundProperty_iff_meanValueProperty
  tfae_have 1 ↔ 6 := leastUpperBoundProperty_iff_taylorLagrangeProperty
  tfae_have 7 ↔ 1 := monotoneConvergenceProperty_iff_leastUpperBoundProperty
  tfae_have 8 ↔ 1 := intermediateValueProperty_iff_leastUpperBoundProperty
  tfae_have 9 ↔ 1 := extremeValueProperty_iff_leastUpperBoundProperty
  tfae_have 10 ↔ 1 := archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty
  tfae_finish

end MainEquivalence

/-! ### 2. Verification of all completeness, cofinality, and calculus properties on `ℝ` -/

/-- The field `ℝ` of real numbers satisfies `ArchimedeanProperty`. -/
theorem archimedeanProperty_real : ArchimedeanProperty ℝ :=
  (archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty.mpr
    leastUpperBoundProperty_real).1

/-- The field `ℝ` of real numbers satisfies `CountableCofinality`. -/
theorem countableCofinality_real : CountableCofinality ℝ :=
  archimedeanProperty_imp_countableCofinality archimedeanProperty_real

/-- The field `ℝ` of real numbers satisfies `MeanValueProperty`. -/
theorem meanValueProperty_real : MeanValueProperty ℝ :=
  leastUpperBoundProperty_imp_meanValueProperty leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `TaylorLagrangeProperty`. -/
theorem taylorLagrangeProperty_real : TaylorLagrangeProperty ℝ :=
  leastUpperBoundProperty_iff_taylorLagrangeProperty.mp leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `TaylorPeanoProperty`. -/
theorem taylorPeanoProperty_real : TaylorPeanoProperty ℝ :=
  leastUpperBoundProperty_imp_taylorPeanoProperty leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `LHopitalRule`. -/
theorem lHopitalRule_real : LHopitalRule ℝ :=
  leastUpperBoundProperty_imp_lHopitalRule leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `LHopitalRuleVerbatim`. -/
theorem lHopitalRuleVerbatim_real : LHopitalRuleVerbatim ℝ :=
  lHopitalRuleVerbatim_holds

/-- The field `ℝ` of real numbers satisfies `LimitOfDerivativesProperty`. -/
theorem limitOfDerivativesProperty_real : LimitOfDerivativesProperty ℝ :=
  leastUpperBoundProperty_imp_limitOfDerivativesProperty leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `MonotoneConvergenceProperty`. -/
theorem monotoneConvergenceProperty_real : MonotoneConvergenceProperty ℝ :=
  monotoneConvergenceProperty_iff_leastUpperBoundProperty.mpr leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `IntermediateValueProperty`. -/
theorem intermediateValueProperty_real : IntermediateValueProperty ℝ :=
  intermediateValueProperty_iff_leastUpperBoundProperty.mpr leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `ExtremeValueProperty`. -/
theorem extremeValueProperty_real : ExtremeValueProperty ℝ :=
  extremeValueProperty_iff_leastUpperBoundProperty.mpr leastUpperBoundProperty_real

/-- The field `ℝ` of real numbers satisfies `CauchyCompleteProperty`. -/
theorem cauchyCompleteProperty_real : CauchyCompleteProperty ℝ :=
  (archimedeanProperty_and_cauchyCompleteProperty_iff_leastUpperBoundProperty.mpr
    leastUpperBoundProperty_real).2

/-! ### 3. Separation and errata witnesses on `ℚ` and `Lex (LaurentSeries ℝ)` -/

/-- The rational field `ℚ` fails `LHopitalRule`. -/
theorem rat_not_lHopitalRule : ¬ LHopitalRule ℚ :=
  mt lHopitalRule_imp_leastUpperBoundProperty
    rat_archimedeanProperty_and_not_leastUpperBoundProperty.2

/-- The rational field `ℚ` fails `TaylorPeanoProperty`. -/
theorem rat_not_taylorPeanoProperty : ¬ TaylorPeanoProperty ℚ :=
  mt taylorPeanoProperty_imp_leastUpperBoundProperty
    rat_archimedeanProperty_and_not_leastUpperBoundProperty.2

/-- The rational field `ℚ` fails `LimitOfDerivativesProperty`. -/
theorem rat_not_limitOfDerivativesProperty : ¬ LimitOfDerivativesProperty ℚ :=
  mt limitOfDerivativesProperty_imp_leastUpperBoundProperty
    rat_archimedeanProperty_and_not_leastUpperBoundProperty.2

/-- The rational field `ℚ` fails `MeanValueProperty`. -/
theorem rat_not_meanValueProperty : ¬ MeanValueProperty ℚ :=
  mt meanValueProperty_imp_leastUpperBoundProperty
    rat_archimedeanProperty_and_not_leastUpperBoundProperty.2

/-- The rational field `ℚ` fails `TaylorLagrangeProperty`. -/
theorem rat_not_taylorLagrangeProperty : ¬ TaylorLagrangeProperty ℚ :=
  mt taylorLagrangeProperty_imp_meanValueProperty rat_not_meanValueProperty

/-- On `ℚ`, the single-point formulation `LHopitalRuleVerbatim ℚ` holds while
`LeastUpperBoundProperty ℚ`, `LHopitalRule ℚ`, `TaylorPeanoProperty ℚ`, and
`LimitOfDerivativesProperty ℚ` all fail. -/
theorem rat_lHopitalRuleVerbatim_counterexample :
    LHopitalRuleVerbatim ℚ ∧
      ¬ LeastUpperBoundProperty ℚ ∧
      ¬ LHopitalRule ℚ ∧
      ¬ TaylorPeanoProperty ℚ ∧
      ¬ LimitOfDerivativesProperty ℚ :=
  ⟨lHopitalRuleVerbatim_holds,
    rat_archimedeanProperty_and_not_leastUpperBoundProperty.2,
    rat_not_lHopitalRule,
    rat_not_taylorPeanoProperty,
    rat_not_limitOfDerivativesProperty⟩

/-- On `ℚ`, `LeastUpperBoundProperty ℚ` is not equivalent to the single-point formulation
`LHopitalRuleVerbatim ℚ`. -/
theorem rat_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim :
    ¬ (LeastUpperBoundProperty ℚ ↔ LHopitalRuleVerbatim ℚ) :=
  fun h ↦ rat_archimedeanProperty_and_not_leastUpperBoundProperty.2
    (h.mpr lHopitalRuleVerbatim_holds)

/-- Equipped with its order topology, the formal Laurent series field `Lex (LaurentSeries R)` over
any ordered field `R` fails `LHopitalRule`. -/
theorem laurentSeries_not_lHopitalRule_of_orderTopology
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace (Lex (LaurentSeries R))] [OrderTopology (Lex (LaurentSeries R))] :
    ¬ LHopitalRule (Lex (LaurentSeries R)) :=
  mt lHopitalRule_imp_leastUpperBoundProperty
    laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty.2

/-- Equipped with its order topology, the formal Laurent series field `Lex (LaurentSeries R)` over
any ordered field `R` fails `TaylorPeanoProperty`. -/
theorem laurentSeries_not_taylorPeanoProperty_of_orderTopology
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace (Lex (LaurentSeries R))] [OrderTopology (Lex (LaurentSeries R))] :
    ¬ TaylorPeanoProperty (Lex (LaurentSeries R)) :=
  mt taylorPeanoProperty_imp_leastUpperBoundProperty
    laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty.2

/-- Equipped with its order topology, the formal Laurent series field `Lex (LaurentSeries R)` over
any ordered field `R` fails `LimitOfDerivativesProperty`. -/
theorem laurentSeries_not_limitOfDerivativesProperty_of_orderTopology
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace (Lex (LaurentSeries R))] [OrderTopology (Lex (LaurentSeries R))] :
    ¬ LimitOfDerivativesProperty (Lex (LaurentSeries R)) :=
  mt limitOfDerivativesProperty_imp_leastUpperBoundProperty
    laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty.2

/-- Equipped with its order topology `Preorder.topology (Lex (LaurentSeries ℝ))`, the formal
Laurent series field `Lex (LaurentSeries ℝ)` fails `LHopitalRule`. -/
theorem laurentSeries_not_lHopitalRule :
    ¬ @LHopitalRule (Lex (LaurentSeries ℝ)) _ (Preorder.topology (Lex (LaurentSeries ℝ))) := by
  let τ : TopologicalSpace (Lex (LaurentSeries ℝ)) := Preorder.topology (Lex (LaurentSeries ℝ))
  let hτ : @OrderTopology (Lex (LaurentSeries ℝ)) τ _ := @OrderTopology.mk _ τ _ rfl
  exact @laurentSeries_not_lHopitalRule_of_orderTopology ℝ _ _ _ τ hτ

/-- Equipped with its order topology `Preorder.topology (Lex (LaurentSeries ℝ))`, the formal
Laurent series field `Lex (LaurentSeries ℝ)` fails `TaylorPeanoProperty`. -/
theorem laurentSeries_not_taylorPeanoProperty :
    ¬ @TaylorPeanoProperty (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) := by
  let τ : TopologicalSpace (Lex (LaurentSeries ℝ)) := Preorder.topology (Lex (LaurentSeries ℝ))
  let hτ : @OrderTopology (Lex (LaurentSeries ℝ)) τ _ := @OrderTopology.mk _ τ _ rfl
  exact @laurentSeries_not_taylorPeanoProperty_of_orderTopology ℝ _ _ _ τ hτ

/-- Equipped with its order topology `Preorder.topology (Lex (LaurentSeries ℝ))`, the formal
Laurent series field `Lex (LaurentSeries ℝ)` fails `LimitOfDerivativesProperty`. -/
theorem laurentSeries_not_limitOfDerivativesProperty :
    ¬ @LimitOfDerivativesProperty (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) := by
  let τ : TopologicalSpace (Lex (LaurentSeries ℝ)) := Preorder.topology (Lex (LaurentSeries ℝ))
  let hτ : @OrderTopology (Lex (LaurentSeries ℝ)) τ _ := @OrderTopology.mk _ τ _ rfl
  exact @laurentSeries_not_limitOfDerivativesProperty_of_orderTopology ℝ _ _ _ τ hτ

/-- Equipped with its order topology `Preorder.topology (Lex (LaurentSeries ℝ))`, the formal
Laurent series field `Lex (LaurentSeries ℝ)` satisfies `OrderTopology`, `LHopitalRuleVerbatim`,
`CountableCofinality`, and `CauchyCompleteProperty`, yet fails `ArchimedeanProperty`,
`LeastUpperBoundProperty`, `LHopitalRule`, `TaylorPeanoProperty`, and
`LimitOfDerivativesProperty`. -/
theorem laurentSeries_lHopitalRuleVerbatim_counterexample :
    @OrderTopology (Lex (LaurentSeries ℝ))
        (Preorder.topology (Lex (LaurentSeries ℝ))) _ ∧
      @LHopitalRuleVerbatim (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) ∧
      CountableCofinality (Lex (LaurentSeries ℝ)) ∧
      @CauchyCompleteProperty (Lex (LaurentSeries ℝ)) _ _
        (Preorder.topology (Lex (LaurentSeries ℝ))) ∧
      ¬ ArchimedeanProperty (Lex (LaurentSeries ℝ)) ∧
      ¬ LeastUpperBoundProperty (Lex (LaurentSeries ℝ)) ∧
      ¬ @LHopitalRule (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) ∧
      ¬ @TaylorPeanoProperty (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) ∧
      ¬ @LimitOfDerivativesProperty (Lex (LaurentSeries ℝ)) _
        (Preorder.topology (Lex (LaurentSeries ℝ))) := by
  let τ : TopologicalSpace (Lex (LaurentSeries ℝ)) := Preorder.topology (Lex (LaurentSeries ℝ))
  let hτ : @OrderTopology (Lex (LaurentSeries ℝ)) τ _ := @OrderTopology.mk _ τ _ rfl
  have hcauchy := @laurentSeries_cauchyCompleteProperty_and_not_leastUpperBoundProperty ℝ _ _ _ τ hτ
  exact ⟨hτ, @lHopitalRuleVerbatim_holds (Lex (LaurentSeries ℝ)) _ _ _ τ hτ,
    laurentSeries_countableCofinality, hcauchy.1, laurentSeries_not_archimedeanProperty,
    hcauchy.2, laurentSeries_not_lHopitalRule, laurentSeries_not_taylorPeanoProperty,
    laurentSeries_not_limitOfDerivativesProperty⟩

/-- Equipped with `Preorder.topology (Lex (LaurentSeries ℝ))`,
`LeastUpperBoundProperty (Lex (LaurentSeries ℝ))` is not equivalent to `LHopitalRuleVerbatim`. -/
theorem laurentSeries_not_leastUpperBoundProperty_iff_lHopitalRuleVerbatim :
    ¬ (LeastUpperBoundProperty (Lex (LaurentSeries ℝ)) ↔
        @LHopitalRuleVerbatim (Lex (LaurentSeries ℝ)) _
          (Preorder.topology (Lex (LaurentSeries ℝ)))) := by
  intro h
  have hce := laurentSeries_lHopitalRuleVerbatim_counterexample
  exact hce.2.2.2.2.2.1 (h.mpr hce.2.1)

/-! ### 4. Concrete non-degenerate polynomial benchmarks on `ℝ` -/

/-- Concrete benchmark for `LHopitalRule ℝ` on `f(x) = x^3 + 3 x^2` and `g(x) = x^2` at `a = 0`
with limit `L = 3`: here `orderedDeriv g 0 = 0` so single-point `LHopitalRuleVerbatim` does not
apply, whereas all hypotheses of `LHopitalRule ℝ` hold and `lHopitalRule_real` yields
`Filter.Tendsto (fun x : ℝ ↦ (x ^ 3 + 3 * x ^ 2) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 3)`. -/
theorem real_lHopitalRule_cubic_over_sq_example :
    orderedDeriv (fun x : ℝ ↦ x ^ 2) 0 = 0 ∧
      Filter.Tendsto (fun x : ℝ ↦ x ^ 3 + 3 * x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) ∧
      (∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ,
        OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2) x ∧
          OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 2) x ∧
          orderedDeriv (fun t : ℝ ↦ t ^ 2) x ≠ 0) ∧
      Filter.Tendsto
        (fun x : ℝ ↦
          orderedDeriv (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2) x / orderedDeriv (fun t : ℝ ↦ t ^ 2) x)
        (nhdsWithin 0 {0}ᶜ) (nhds 3) ∧
      Filter.Tendsto (fun x : ℝ ↦ (x ^ 3 + 3 * x ^ 2) / x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 3) := by
  have hf_deriv : ∀ x : ℝ, HasOrderedDerivAt (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2)
      (3 * x ^ 2 + 6 * x) x := by
    intro x
    convert ((hasOrderedDerivAt_id x).pow 3).add (((hasOrderedDerivAt_id x).pow 2).const_mul 3)
      using 1
    ring
  have hg_deriv : ∀ x : ℝ, HasOrderedDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    intro x
    convert (hasOrderedDerivAt_id x).pow 2 using 1
    ring
  have hg0 : orderedDeriv (fun x : ℝ ↦ x ^ 2) 0 = 0 := by
    simpa using (hg_deriv 0).orderedDeriv
  have hf_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ 3 + 3 * x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using continuousAt_iff_tendsto_nhdsWithin_neq.mp (hf_deriv 0).continuousAt
  have hg_lim : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using continuousAt_iff_tendsto_nhdsWithin_neq.mp (hg_deriv 0).continuousAt
  have hev_diff : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ,
      OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2) x ∧
        OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 2) x ∧
        orderedDeriv (fun t : ℝ ↦ t ^ 2) x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    refine ⟨(hf_deriv x).orderedDifferentiableAt, (hg_deriv x).orderedDifferentiableAt, ?_⟩
    rw [(hg_deriv x).orderedDeriv]
    exact mul_ne_zero two_ne_zero hx
  have hquot_lim : Filter.Tendsto
      (fun x : ℝ ↦
        orderedDeriv (fun t : ℝ ↦ t ^ 3 + 3 * t ^ 2) x / orderedDeriv (fun t : ℝ ↦ t ^ 2) x)
      (nhdsWithin 0 {0}ᶜ) (nhds 3) := by
    have hlin : Filter.Tendsto (fun x : ℝ ↦ (3 / 2 : ℝ) * x + 3) (nhdsWithin 0 {0}ᶜ) (nhds 3) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x + 3) 0 :=
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
      simpa using continuousAt_iff_tendsto_nhdsWithin_neq.mp hc
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [(hf_deriv x).orderedDeriv, (hg_deriv x).orderedDeriv]
    field_simp [hx]
    ring
  have hLH := lHopitalRule_real
  rw [lHopitalRule_def] at hLH
  exact ⟨hg0, hf_lim, hg_lim, hev_diff, hquot_lim,
    hLH _ _ 0 3 hf_lim hg_lim hev_diff hquot_lim⟩

/-- Concrete benchmark for `TaylorPeanoProperty ℝ` at order `n = 2` on `f(x) = x^3` at `a = 1`,
verifying `OrderedDifferentiableAtN 2 (fun x : ℝ ↦ x ^ 3) 1` and applying `taylorPeanoProperty_real`
to evaluate the second-order Peano remainder limit around `1`. -/
theorem real_taylorPeano_cubic_at_one_example :
    OrderedDifferentiableAtN 2 (fun x : ℝ ↦ x ^ 3) 1 ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (1 / (x - 1) ^ 2) *
          (x ^ 3 - ∑ k ∈ Finset.range (2 + 1),
            (iteratedOrderedDeriv k (fun t : ℝ ↦ t ^ 3) 1 / (k.factorial : ℝ)) * (x - 1) ^ k))
        (nhdsWithin 1 {1}ᶜ) (nhds 0) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (1 / (x - 1) ^ 2) * (x ^ 3 - (1 + 3 * (x - 1) + 3 * (x - 1) ^ 2)))
        (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
  have hfun : (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ (x - 0) ^ 3 := by
    ext x; simp
  have hf2 : OrderedDifferentiableAtN 2 (fun x : ℝ ↦ x ^ 3) 1 := by
    rw [hfun]
    exact orderedDifferentiableAtN_sub_const_pow 2 3 0 1
  have hTP := taylorPeanoProperty_real
  rw [taylorPeanoProperty_def] at hTP
  have hpeano := hTP 2 (by decide) (fun t : ℝ ↦ t ^ 3) 1 hf2
  have hd0 : iteratedOrderedDeriv 0 (fun t : ℝ ↦ t ^ 3) 1 = 1 := by simp
  have hd1 : iteratedOrderedDeriv 1 (fun t : ℝ ↦ t ^ 3) 1 = 3 := by
    rw [hfun, iteratedOrderedDeriv_sub_const_pow]
    norm_num
  have hd2 : iteratedOrderedDeriv 2 (fun t : ℝ ↦ t ^ 3) 1 = 6 := by
    rw [hfun, iteratedOrderedDeriv_sub_const_pow]
    norm_num
  refine ⟨hf2, hpeano, hpeano.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hd0, hd1, hd2]
  norm_num

/-- Concrete benchmark for `LimitOfDerivativesProperty ℝ` on `f(x) = x^2` at `a = 1` with `L = 2`,
verifying continuity at `1`, differentiability on `nhdsWithin 1 {1}ᶜ`, and convergence of
`orderedDeriv (fun x : ℝ ↦ x ^ 2)` to `2`, and applying `limitOfDerivativesProperty_real` to
conclude `OrderedDifferentiableAt (fun x : ℝ ↦ x ^ 2) 1 ∧ orderedDeriv (fun x : ℝ ↦ x ^ 2) 1 = 2`.
-/
theorem real_limitOfDerivatives_sq_at_one_example :
    ContinuousAt (fun x : ℝ ↦ x ^ 2) 1 ∧
      (∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 2) x) ∧
      Filter.Tendsto (orderedDeriv (fun t : ℝ ↦ t ^ 2)) (nhdsWithin 1 {1}ᶜ) (nhds 2) ∧
      OrderedDifferentiableAt (fun x : ℝ ↦ x ^ 2) 1 ∧
      orderedDeriv (fun x : ℝ ↦ x ^ 2) 1 = 2 := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 1 := (continuous_id.pow 2).continuousAt
  have hdiff : ∀ᶠ x in nhdsWithin (1 : ℝ) {1}ᶜ, OrderedDifferentiableAt (fun t : ℝ ↦ t ^ 2) x :=
    Filter.Eventually.of_forall fun x ↦ (orderedDifferentiableAt_id x).pow 2
  have hlim : Filter.Tendsto (orderedDeriv (fun t : ℝ ↦ t ^ 2)) (nhdsWithin 1 {1}ᶜ) (nhds 2) := by
    have hlin : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) * x) (nhdsWithin 1 {1}ᶜ) (nhds 2) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (2 : ℝ) * x) 1 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using continuousAt_iff_tendsto_nhdsWithin_neq.mp hc
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [orderedDeriv_pow (orderedDifferentiableAt_id x) 2, orderedDeriv_id]
    ring
  have hLD := limitOfDerivativesProperty_real
  rw [limitOfDerivativesProperty_def] at hLD
  obtain ⟨hd1, heq1⟩ := hLD (fun x : ℝ ↦ x ^ 2) 1 2 hcont hdiff hlim
  exact ⟨hcont, hdiff, hlim, hd1, heq1⟩

end Papers.arxiv_2505_23092
