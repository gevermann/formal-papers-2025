module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "A note on
   the structural stability of almost one-to-one maps", arXiv:2509.23015 (v1),
   https://arxiv.org/abs/2509.23015v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23015.Counterexamples
public import Papers.arxiv_2509_23015.MeasureOpenMaps
public import Papers.arxiv_2509_23015.ProductsAndComposition

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Main Theorems, Open Questions, and Non-Vacuity Witnesses

This module assembles the headline theorems, open questions, metrizable affirmative resolutions,
and concrete interval witnesses from María Isabel Cortez and Till Hauser, *"A note on the structural
stability of almost one-to-one maps"* (`arXiv:2509.23015v1`), formalized in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2509_23015.literature_hyperspace_stability` and
  `Papers.arxiv_2509_23015.literature_hyperspace_and_measure_stability`: Theorem 1.1 collecting
  the stability equivalences and implications under $\mathcal{M}$ and $\mathcal{H}$ for openness,
  semi-openness, irreducibility, and metrizable almost one-to-one maps.
* `Papers.arxiv_2509_23015.irreducible_and_almostOneToOne_stability`: Theorem 1.2 collecting
  ($\mathcal{M}_i$), ($\mathcal{M}_a^\Leftarrow$), ($\mathcal{H}_a^\Leftarrow$), and
  ($\mathcal{M}_a^m$).
* `Papers.arxiv_2509_23015.QuestionSemiOpenMeasureMap`,
  `Papers.arxiv_2509_23015.QuestionAlmostOneToOneMeasureMap`, and
  `Papers.arxiv_2509_23015.QuestionAlmostOneToOneHyperspaceMap`: the three open questions in
  Question 1.3 for general compact Hausdorff spaces, together with their affirmative proofs in the
  compact metrizable domain case.
* `Papers.arxiv_2509_23015.semiOpenMap_descent_properties`: Proposition 3.1 combining the
  alternative proofs of ($\mathcal{M}_s^\Rightarrow$) and ($\mathcal{H}_s^\Rightarrow$).
* `Papers.arxiv_2509_23015.product_stability_properties`: Proposition 4.1 combining product
  stability for almost one-to-one, irreducible, open, and semi-open continuous surjections.
* `Papers.arxiv_2509_23015.QuestionAlmostOneToOneComp` and
  `Papers.arxiv_2509_23015.isAlmostOneToOne_comp_of_metrizable`: Remark 4.4 on composition of
  almost one-to-one maps between compact Hausdorff vs. compact metrizable spaces.
* `Papers.arxiv_2509_23015.example_measureMap_id_unitInterval`,
  `Papers.arxiv_2509_23015.example_measureMap_clampZero`, and
  `Papers.arxiv_2509_23015.functoriality_hyperspace_and_measureMap`: concrete non-vacuity,
  non-tautology, and functoriality witnesses on `[0, 1]` and `[-1, 1]`.

## Source correspondence

* Section 1, Theorem 1.1 (`main.tex`, lines 102–122): `literature_hyperspace_stability`,
  `literature_hyperspace_and_measure_stability`.
* Section 1, Theorem 1.2 (`\label{thm:mainResults}`, `main.tex`, lines 126–138):
  `irreducible_and_almostOneToOne_stability`.
* Section 1, Question 1.3 (`main.tex`, lines 141–153): `QuestionSemiOpenMeasureMap`,
  `QuestionAlmostOneToOneMeasureMap`, `QuestionAlmostOneToOneHyperspaceMap`, and their metrizable
  affirmative theorems.
* Section 3, Proposition 3.1 (`main.tex`, lines 252–269): `semiOpenMap_descent_properties`.
* Section 4, Proposition 4.1 (`main.tex`, lines 278–281): `product_stability_properties`.
* Section 4, Proposition 4.2 (`main.tex`, lines 300–308):
  `composition_decomposition_properties` (in `ProductsAndComposition.lean`).
* Section 4, Remark 4.4 (`main.tex`, lines 329–331): `QuestionAlmostOneToOneComp`,
  `isAlmostOneToOne_comp_of_metrizable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23015

open scoped Topology

/-! ### Theorem 1.1: Literature Stability Under Hyperspace and Measure Pushforwards -/

section Theorem11

/-- The Vietoris hyperspace part of Theorem 1.1 for a continuous surjection `π : X → Y` between
compact Hausdorff spaces:
* ($\mathcal{H}_o$) `NonemptyCompacts.map π hπ_cont` is open iff `π` is open;
* ($\mathcal{H}_s$) `NonemptyCompacts.map π hπ_cont` is semi-open iff `π` is semi-open;
* ($\mathcal{H}_i$) `NonemptyCompacts.map π hπ_cont` is irreducible iff `π` is irreducible;
* ($\mathcal{H}_a^m$) when `X` is metrizable, `NonemptyCompacts.map π hπ_cont` is almost
  one-to-one iff `π` is almost one-to-one. -/
theorem literature_hyperspace_stability {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π) (_hπ_surj : Function.Surjective π) :
    (IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsOpenMap π) ∧
      (IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsSemiOpenMap π) ∧
      (TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
          TopologicalSpace.IsIrreducibleMap π) ∧
      (∀ [TopologicalSpace.MetrizableSpace X],
        IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
          IsAlmostOneToOne π) :=
  ⟨isOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isSemiOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isIrreducibleMap_nonemptyCompacts_map_iff hπ_cont,
    fun [TopologicalSpace.MetrizableSpace X] ↦
      isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable hπ_cont⟩

/-- Theorem 1.1: for a continuous surjection `π : X → Y` between compact Hausdorff Borel spaces,
combining the literature stability laws for $\mathcal{M}(\pi)$ ($\mathcal{M}_o$,
$\mathcal{M}_s^\Rightarrow$, $\mathcal{M}_s^m$) and $\mathcal{H}(\pi)$ ($\mathcal{H}_o$,
$\mathcal{H}_s$, $\mathcal{H}_i$, $\mathcal{H}_a^m$). -/
theorem literature_hyperspace_and_measure_stability {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    (IsOpenMap (measureMap π hπ_cont) ↔ IsOpenMap π) ∧
      (IsOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsOpenMap π) ∧
      (IsSemiOpenMap (measureMap π hπ_cont) → IsSemiOpenMap π) ∧
      (∀ [TopologicalSpace.MetrizableSpace X],
        IsSemiOpenMap (measureMap π hπ_cont) ↔ IsSemiOpenMap π) ∧
      (IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔ IsSemiOpenMap π) ∧
      (TopologicalSpace.IsIrreducibleMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
          TopologicalSpace.IsIrreducibleMap π) ∧
      (∀ [TopologicalSpace.MetrizableSpace X],
        IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) ↔
          IsAlmostOneToOne π) :=
  ⟨isOpenMap_measureMap_iff hπ_cont hπ_surj,
    isOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isSemiOpenMap_of_measureMap hπ_cont,
    fun [TopologicalSpace.MetrizableSpace X] ↦
      isSemiOpenMap_measureMap_iff_of_metrizable hπ_cont hπ_surj,
    isSemiOpenMap_nonemptyCompacts_map_iff hπ_cont,
    isIrreducibleMap_nonemptyCompacts_map_iff hπ_cont,
    fun [TopologicalSpace.MetrizableSpace X] ↦
      isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable hπ_cont⟩

end Theorem11

/-! ### Theorem 1.2: Irreducibility and Almost One-to-One Stability -/

section Theorem12

/-- Theorem 1.2 (`thm:mainResults`): for a continuous surjection `π : X → Y` between compact
Hausdorff Borel spaces:
* ($\mathcal{M}_i$) `measureMap π hπ_cont` is irreducible iff `π` is irreducible;
* ($\mathcal{M}_a^\Leftarrow$) if `π` is almost one-to-one, then `measureMap π hπ_cont` is almost
  one-to-one;
* ($\mathcal{H}_a^\Leftarrow$) if `π` is almost one-to-one, then
  `NonemptyCompacts.map π hπ_cont` is almost one-to-one;
* ($\mathcal{M}_a^m$) when `X` is metrizable, `measureMap π hπ_cont` is almost one-to-one iff `π`
  is almost one-to-one. -/
theorem irreducible_and_almostOneToOne_stability {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (_hπ_surj : Function.Surjective π) :
    (TopologicalSpace.IsIrreducibleMap (measureMap π hπ_cont) ↔
        TopologicalSpace.IsIrreducibleMap π) ∧
      (IsAlmostOneToOne π → IsAlmostOneToOne (measureMap π hπ_cont)) ∧
      (IsAlmostOneToOne π →
        IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) ∧
      (∀ [TopologicalSpace.MetrizableSpace X],
        IsAlmostOneToOne (measureMap π hπ_cont) ↔ IsAlmostOneToOne π) :=
  ⟨isIrreducibleMap_measureMap_iff hπ_cont,
    isAlmostOneToOne_measureMap hπ_cont,
    isAlmostOneToOne_nonemptyCompacts_map hπ_cont,
    fun [TopologicalSpace.MetrizableSpace X] ↦
      isAlmostOneToOne_measureMap_iff_of_metrizable hπ_cont⟩

end Theorem12

/-! ### Question 1.3: Open Questions and Metrizable Affirmative Cases -/

section Question13

universe u v

/-- Open Question 1.3 ($\mathcal{M}_s^\Leftarrow$): for every continuous surjection `π : X → Y`
between compact Hausdorff Borel spaces, if `π` is semi-open, is `measureMap π hπ_cont`
semi-open? -/
def QuestionSemiOpenMeasureMap : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (hπ_cont : Continuous π),
      Function.Surjective π → IsSemiOpenMap π → IsSemiOpenMap (measureMap π hπ_cont)

/-- Definitional unfolding of `QuestionSemiOpenMeasureMap`. -/
theorem questionSemiOpenMeasureMap_def :
    QuestionSemiOpenMeasureMap.{u, v} =
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π → IsSemiOpenMap π → IsSemiOpenMap (measureMap π hπ_cont) :=
  rfl

/-- Logical equivalence unfolding `QuestionSemiOpenMeasureMap`. -/
theorem questionSemiOpenMeasureMap_iff :
    QuestionSemiOpenMeasureMap.{u, v} ↔
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π → IsSemiOpenMap π → IsSemiOpenMap (measureMap π hπ_cont) :=
  Iff.rfl

/-- Open Question 1.3 ($\mathcal{M}_a^\Rightarrow$): for every continuous surjection `π : X → Y`
between compact Hausdorff Borel spaces, if `measureMap π hπ_cont` is almost one-to-one, is `π`
almost one-to-one? -/
def QuestionAlmostOneToOneMeasureMap : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (π : X → Y) (hπ_cont : Continuous π),
      Function.Surjective π → IsAlmostOneToOne (measureMap π hπ_cont) → IsAlmostOneToOne π

/-- Definitional unfolding of `QuestionAlmostOneToOneMeasureMap`. -/
theorem questionAlmostOneToOneMeasureMap_def :
    QuestionAlmostOneToOneMeasureMap.{u, v} =
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π → IsAlmostOneToOne (measureMap π hπ_cont) → IsAlmostOneToOne π :=
  rfl

/-- Logical equivalence unfolding `QuestionAlmostOneToOneMeasureMap`. -/
theorem questionAlmostOneToOneMeasureMap_iff :
    QuestionAlmostOneToOneMeasureMap.{u, v} ↔
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π → IsAlmostOneToOne (measureMap π hπ_cont) → IsAlmostOneToOne π :=
  Iff.rfl

/-- Open Question 1.3 ($\mathcal{H}_a^\Rightarrow$): for every continuous surjection `π : X → Y`
between compact Hausdorff spaces, if `NonemptyCompacts.map π hπ_cont` is almost one-to-one, is `π`
almost one-to-one? -/
def QuestionAlmostOneToOneHyperspaceMap : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (π : X → Y) (hπ_cont : Continuous π),
      Function.Surjective π →
        IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) → IsAlmostOneToOne π

/-- Definitional unfolding of `QuestionAlmostOneToOneHyperspaceMap`. -/
theorem questionAlmostOneToOneHyperspaceMap_def :
    QuestionAlmostOneToOneHyperspaceMap.{u, v} =
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π →
            IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) →
              IsAlmostOneToOne π :=
  rfl

/-- Logical equivalence unfolding `QuestionAlmostOneToOneHyperspaceMap`. -/
theorem questionAlmostOneToOneHyperspaceMap_iff :
    QuestionAlmostOneToOneHyperspaceMap.{u, v} ↔
      ∀ {X : Type u} {Y : Type v}
        [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        (π : X → Y) (hπ_cont : Continuous π),
          Function.Surjective π →
            IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont) →
              IsAlmostOneToOne π :=
  Iff.rfl

/-- Affirmative answer to Question 1.3 ($\mathcal{M}_s^\Leftarrow$) when `X` is metrizable: if
`π` is semi-open, then `measureMap π hπ_cont` is semi-open. -/
theorem isSemiOpenMap_measureMap_of_isSemiOpenMap_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_semi : IsSemiOpenMap π) : IsSemiOpenMap (measureMap π hπ_cont) :=
  (isSemiOpenMap_measureMap_iff_of_metrizable hπ_cont hπ_surj).mpr hπ_semi

/-- Affirmative answer to Question 1.3 ($\mathcal{M}_a^\Rightarrow$) when `X` is metrizable: if
`measureMap π hπ_cont` is almost one-to-one, then `π` is almost one-to-one. -/
theorem isAlmostOneToOne_of_measureMap_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : IsAlmostOneToOne (measureMap π hπ_cont)) : IsAlmostOneToOne π :=
  (isAlmostOneToOne_measureMap_iff_of_metrizable hπ_cont).mp h

/-- Affirmative answer to Question 1.3 ($\mathcal{H}_a^\Rightarrow$) when `X` is metrizable: if
`NonemptyCompacts.map π hπ_cont` is almost one-to-one, then `π` is almost one-to-one. -/
theorem isAlmostOneToOne_of_nonemptyCompacts_map_of_metrizable {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {π : X → Y} (hπ_cont : Continuous π)
    (h : IsAlmostOneToOne (TopologicalSpace.NonemptyCompacts.map π hπ_cont)) :
    IsAlmostOneToOne π :=
  (isAlmostOneToOne_nonemptyCompacts_map_iff_of_metrizable hπ_cont).mp h

end Question13

/-! ### Sections 3–4: Semi-Open Descent, Products, and Remark 4.4 -/

section SectionsThreeAndFour

universe u v w

/-- Proposition 3.1: for a continuous surjection `π : X → Y` between compact Hausdorff Borel
spaces, semi-openness descends from both $\mathcal{M}(\pi)$ and $\mathcal{H}(\pi)$ to `π`. -/
theorem semiOpenMap_descent_properties {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : X → Y} (hπ_cont : Continuous π) (_hπ_surj : Function.Surjective π) :
    (IsSemiOpenMap (measureMap π hπ_cont) → IsSemiOpenMap π) ∧
      (IsSemiOpenMap (TopologicalSpace.NonemptyCompacts.map π hπ_cont) → IsSemiOpenMap π) :=
  ⟨isSemiOpenMap_of_measureMap hπ_cont, isSemiOpenMap_of_nonemptyCompacts_map hπ_cont⟩

/-- Proposition 4.1: for a family `(π i : X i → Y i)` of continuous surjections on nonempty
topological spaces, the product map `Pi.map π` is almost one-to-one, irreducible, open, or
semi-open if and only if every factor `π i` has the corresponding property. -/
theorem product_stability_properties {I : Type*} {X Y : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] [∀ i, Nonempty (X i)]
    {π : ∀ i, X i → Y i} (_hcont : ∀ i, Continuous (π i))
    (hsurj : ∀ i, Function.Surjective (π i)) :
    (IsAlmostOneToOne (Pi.map π) ↔ ∀ i, IsAlmostOneToOne (π i)) ∧
      (TopologicalSpace.IsIrreducibleMap (Pi.map π) ↔
          ∀ i, TopologicalSpace.IsIrreducibleMap (π i)) ∧
      (IsOpenMap (Pi.map π) ↔ ∀ i, IsOpenMap (π i)) ∧
      (IsSemiOpenMap (Pi.map π) ↔ ∀ i, IsSemiOpenMap (π i)) :=
  ⟨isAlmostOneToOne_pi_map_iff,
    isIrreducibleMap_pi_map_iff,
    isOpenMap_pi_map_iff hsurj,
    isSemiOpenMap_pi_map_iff hsurj⟩

/-- Open question from Remark 4.4: is the composition `ψ ∘ ϕ` of two almost one-to-one maps
between compact Hausdorff spaces always almost one-to-one? -/
def QuestionAlmostOneToOneComp : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ϕ : X → Y} {ψ : Y → Z},
      IsAlmostOneToOne ϕ → IsAlmostOneToOne ψ → IsAlmostOneToOne (ψ ∘ ϕ)

/-- Definitional unfolding of `QuestionAlmostOneToOneComp`. -/
theorem questionAlmostOneToOneComp_def :
    QuestionAlmostOneToOneComp.{u, v, w} =
      ∀ {X : Type u} {Y : Type v} {Z : Type w}
        [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
        {ϕ : X → Y} {ψ : Y → Z},
          IsAlmostOneToOne ϕ → IsAlmostOneToOne ψ → IsAlmostOneToOne (ψ ∘ ϕ) :=
  rfl

/-- Logical equivalence unfolding `QuestionAlmostOneToOneComp`. -/
theorem questionAlmostOneToOneComp_iff :
    QuestionAlmostOneToOneComp.{u, v, w} ↔
      ∀ {X : Type u} {Y : Type v} {Z : Type w}
        [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
        {ϕ : X → Y} {ψ : Y → Z},
          IsAlmostOneToOne ϕ → IsAlmostOneToOne ψ → IsAlmostOneToOne (ψ ∘ ϕ) :=
  Iff.rfl

/-- Affirmative case of Remark 4.4 for compact metrizable spaces: the composition of two almost
one-to-one maps `ϕ : X → Y` and `ψ : Y → Z` with `X` compact metrizable and `Y`, `Z` Hausdorff
is almost one-to-one. -/
theorem isAlmostOneToOne_comp_of_metrizable {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {ϕ : X → Y} {ψ : Y → Z} (hϕ : IsAlmostOneToOne ϕ) (hψ : IsAlmostOneToOne ψ) :
    IsAlmostOneToOne (ψ ∘ ϕ) :=
  (isAlmostOneToOne_comp_iff_of_metrizable hϕ.continuous hϕ.surjective
    hψ.continuous hψ.surjective).mpr ⟨hϕ, hψ⟩

end SectionsThreeAndFour

/-! ### Non-Vacuity, Non-Tautology, and Functoriality Witnesses -/

section MeasureAndFunctorialityWitnesses

/-- Non-vacuity witness on the nontrivial compact Hausdorff interval `[0, 1]`: the measure
pushforward along `id : [0, 1] → [0, 1]` is open, semi-open, irreducible, and almost
one-to-one. -/
theorem example_measureMap_id_unitInterval :
    let π : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    Nontrivial (RegularProbabilityMeasure (Set.Icc (0 : ℝ) 1)) ∧
      IsOpenMap (measureMap π continuous_id) ∧
      IsSemiOpenMap (measureMap π continuous_id) ∧
      TopologicalSpace.IsIrreducibleMap (measureMap π continuous_id) ∧
      IsAlmostOneToOne (measureMap π continuous_id) := by
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congr_arg Subtype.val h)⟩
  refine ⟨instNontrivialRegularProbabilityMeasure, ?_, ?_, ?_, ?_⟩
  · exact (isOpenMap_measureMap_iff continuous_id Function.surjective_id).mpr IsOpenMap.id
  · exact (isSemiOpenMap_measureMap_iff_of_metrizable continuous_id Function.surjective_id).mpr
      IsSemiOpenMap.id
  · exact (isIrreducibleMap_measureMap_iff continuous_id).mpr TopologicalSpace.isIrreducibleMap_id
  · exact isAlmostOneToOne_measureMap continuous_id IsAlmostOneToOne.id

/-- Non-tautology witness via `clampZero : [-1, 1] → [0, 1]`: its induced measure pushforward is
a continuous surjection between nontrivial compact metrizable probability-measure spaces that is
neither open, semi-open, irreducible, nor almost one-to-one. -/
theorem example_measureMap_clampZero :
    Continuous (measureMap clampZero continuous_clampZero) ∧
      Function.Surjective (measureMap clampZero continuous_clampZero) ∧
      ¬ IsOpenMap (measureMap clampZero continuous_clampZero) ∧
      ¬ IsSemiOpenMap (measureMap clampZero continuous_clampZero) ∧
      ¬ TopologicalSpace.IsIrreducibleMap (measureMap clampZero continuous_clampZero) ∧
      ¬ IsAlmostOneToOne (measureMap clampZero continuous_clampZero) :=
  ⟨continuous_measureMap continuous_clampZero,
    surjective_measureMap continuous_clampZero surjective_clampZero,
    fun h ↦ not_isOpenMap_clampZero
      ((isOpenMap_measureMap_iff continuous_clampZero surjective_clampZero).mp h),
    fun h ↦ not_isSemiOpenMap_clampZero (isSemiOpenMap_of_measureMap continuous_clampZero h),
    fun h ↦ not_isIrreducibleMap_clampZero
      ((isIrreducibleMap_measureMap_iff continuous_clampZero).mp h),
    fun h ↦ not_isAlmostOneToOne_clampZero
      ((isAlmostOneToOne_measureMap_iff_of_metrizable continuous_clampZero).mp h)⟩

/-- Functoriality check for `TopologicalSpace.NonemptyCompacts.map` and `measureMap` on the
identity and on the composition `collapseToZero ∘ clampZero : [-1, 1] → {0}`. -/
theorem functoriality_hyperspace_and_measureMap :
    (∀ K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1),
      TopologicalSpace.NonemptyCompacts.map id continuous_id K = K) ∧
      (∀ K : TopologicalSpace.NonemptyCompacts (Set.Icc (-1 : ℝ) 1),
        TopologicalSpace.NonemptyCompacts.map (collapseToZero ∘ clampZero)
            (continuous_collapseToZero.comp continuous_clampZero) K =
          TopologicalSpace.NonemptyCompacts.map collapseToZero continuous_collapseToZero
            (TopologicalSpace.NonemptyCompacts.map clampZero continuous_clampZero K)) ∧
      (∀ μ : RegularProbabilityMeasure (Set.Icc (0 : ℝ) 1),
        measureMap id continuous_id μ = μ) ∧
      (∀ μ : RegularProbabilityMeasure (Set.Icc (-1 : ℝ) 1),
        measureMap (collapseToZero ∘ clampZero)
            (continuous_collapseToZero.comp continuous_clampZero) μ =
          measureMap collapseToZero continuous_collapseToZero
            (measureMap clampZero continuous_clampZero μ)) :=
  ⟨TopologicalSpace.NonemptyCompacts.map_id,
    fun K ↦ TopologicalSpace.NonemptyCompacts.map_comp
      collapseToZero clampZero continuous_collapseToZero continuous_clampZero K,
    measureMap_id,
    fun μ ↦ measureMap_comp continuous_clampZero continuous_collapseToZero μ⟩

end MeasureAndFunctorialityWitnesses

end Papers.arxiv_2509_23015
