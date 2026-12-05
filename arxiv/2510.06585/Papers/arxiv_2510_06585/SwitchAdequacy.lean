module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Aubert, Jean Krivine, "Reversible
   Computations are Computations", arXiv:2510.06585, https://arxiv.org/abs/2510.06585, DOI:
   https://doi.org/10.46298/entics.16677 (ENTICS, Vol. 5, Proc. MFPS XLI, 2025). Original paper
   copyright (c) 2025-2026 C. Aubert, J. Krivine, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2510_06585.PrimePreservation

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Adequacy of the Switch and Polarized Switch Operations

Adequacy of the unpolarized and polarized switch operations on prime event structures with respect
to symmetric residuation on configuration structures and pointed configuration structures from
Clément Aubert and Jean Krivine, *Reversible Computations are Computations*, arXiv:2510.06585
(ENTICS, Vol. 5, Proc. MFPS XLI, 2025), under standard Lean axioms.

## Main declarations

* `esOfConf_orthogonalEvents_iff`, `isEventStructureIso_resMapEquiv`,
  `esOfConf_symmResiduation_isomorphic`,
  `ConfigurationStructure.IsStable.isPrimeEventStructure_switch_esOfConf`: adequacy of the switch
  operation on prime event structures and closure of prime event structures under switching along
  prime decompositions.
* `isPolarizedIso_resMapEquiv`, `polarizedIsomorphic_polarizedSwitch`,
  `ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_esOfConf`: adequacy of
  the polarized switch operation on pointed configuration structures and closure of polarized event
  structures under polarized switching.
* `boolChainConf`, `literalPolarizedSwitch`,
  `not_isPrimeEventStructure_literalSwitch_esOfConf_bool`,
  `not_eventStructureIsomorphic_literalSwitch_bool`,
  `not_isPolarizedEventStructure_literalPolarizedSwitch_bool`,
  `not_polarizedIsomorphic_literalPolarizedSwitch_bool`, `unitConf`,
  `unitLiteralPolarizedES`, `not_polarizedIsomorphic_unitLiteralPolarizedES`: theorem-level
  discrepancy witnesses for unsymmetrized boundary conflict and literal complete primality.
* `IsEventStructureIso.switch`, `figEvent1EquivRecPrimes`,
  `isEventStructureIso_figEvent1EquivRecPrimes`, `image_figEvent1EquivRecPrimes_b_bc`,
  `isEventStructureIso_figSumExample`: four-event commutative residuation-and-switch diagram.
* `infPipelineES`, `infPipelineConf`, `infPipelinePointed`, `infPipelineStep`,
  `infPipelinePrime`, `infPipeline_joint_adequacy`: countably infinite reversible concurrent system
  on `Fin 3 × ℕ` simultaneously inhabiting all six causal-transformation cases of symmetric
  residuation together with unpolarized and polarized switch adequacy.

## Source correspondence

* `\label{sec:switch}`, and its corollary:
  `isEventStructureIso_resMapEquiv`, `esOfConf_symmResiduation_isomorphic`,
  `ConfigurationStructure.IsStable.isEventStructureIso_resMapEquiv`,
  `ConfigurationStructure.IsStable.esOfConf_symmResiduation_isomorphic`,
  `ConfigurationStructure.IsStable.isPrimeEventStructure_switch_esOfConf`.
* `\label{fig:sum-example}` (`figures/sum-example_bis.tex`), connecting `\label{ex:rec1}` and
  `\label{ex:rec2}`: `IsEventStructureIso.switch`, `figEvent1EquivRecPrimes`,
  `isEventStructureIso_figEvent1EquivRecPrimes`, `image_figEvent1EquivRecPrimes_b_bc`,
  `isEventStructureIso_figSumExample`.
* `\label{sec:pointedes}`, and its corollary:
  `isPolarizedIso_resMapEquiv`, `polarizedIsomorphic_polarizedSwitch`,
  `ConfigurationStructure.IsStable.isPolarizedIso_resMapEquiv`,
  `ConfigurationStructure.IsStable.polarizedIsomorphic_polarizedSwitch`,
  `ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_esOfConf`,
  `ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_of_isPointed`.

## Formalization Notes

Self-contained theorem-level discrepancy witnesses in `arXiv:2510.06585` (see
`README.md#formalization-notes`):
1. `\label{def:switch}`, and their corollaries:
   under the unsymmetrized boundary conflict clause (`literalSwitch`, `literalPolarizedSwitch`),
   switching `esOfConf boolChainConf` at `{false}` fails conflict symmetry, refuting both literal
   adequacy theorems and both corollaries (`not_isPrimeEventStructure_literalSwitch_esOfConf_bool`,
   `not_eventStructureIsomorphic_literalSwitch_bool`,
   `not_isPolarizedEventStructure_literalPolarizedSwitch_bool`,
   `not_polarizedIsomorphic_literalPolarizedSwitch_bool`).
2. `\label{def:prime}`, and `\label{thm:pol-switch}`: under
   `IsLiteralCompletePrime` on `unitConf = {∅, {()}}` (`|E| = 1`), `∅` is vacuously prime with no
   immediate predecessor (`isLiteralCompletePrime_empty_unitConf`), and switching at `x = ∅` on
   `P = ⟨unitConf, ∅⟩` flips `∅`'s sign so both elements become `+1`, whereas `∅ ⊙ P = P` retains
   one `-1` and one `+1` (`not_polarizedIsomorphic_unitLiteralPolarizedES`).
-/

@[expose] public section

open scoped symmDiff

namespace Papers.arxiv_2510_06585

/-! ### Adequacy of the switch operation on prime event structures -/

section UnpolarizedSwitchAdequacy

variable {E : Type*}

/-- In `esOfConf C`, event-structure orthogonality of complete primes coincides with configuration
orthogonality in `C`. -/
@[grind =]
theorem esOfConf_orthogonalEvents_iff {C : ConfigurationStructure E}
    (p q : CompletePrimes C.configs) :
    (esOfConf C).OrthogonalEvents p q ↔ C.Orthogonal p.1.1 q.1.1 := by
  rw [EventStructure.orthogonalEvents_iff, esOfConf_causes_iff, esOfConf_causes_iff,
    esOfConf_conflicts_iff, Classical.not_not, ConfigurationStructure.orthogonal_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩⟩

/-- In any bounded-union-closed configuration structure `C`, the prime decomposition `primeBelow`
of any configuration `x ∈ C` is an admissible configuration of `esOfConf C`. -/
theorem primeBelow_mem_esOfConf_configs {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) {x : Set E} (hx : x ∈ C) :
    primeBelow (⟨x, hx⟩ : C.configs) ∈ (esOfConf C).configs := by
  rw [EventStructure.mem_configs_iff]
  refine ⟨fun p hp q hq hc => (esOfConf_conflicts_iff p q).mp hc <|
    ConfigurationStructure.compatible_of_union_mem <|
      (ConfigurationStructure.isBoundedUnionClosed_iff.mp hbdd) p.1.1 p.1.2 q.1.1 q.1.2 x hx
        (Set.union_subset (mem_primeBelow_iff.mp hp) (mem_primeBelow_iff.mp hq)),
    fun p q hq hpq => mem_primeBelow_iff.mpr
      (((esOfConf_causes_iff p q).mp hpq).trans (mem_primeBelow_iff.mp hq))⟩

/-- Corollary on prime-event-structure preservation under switching: for any stable configuration
structure `C` and any configuration `x ∈ C`, switching `esOfConf C` along `primeBelow ⟨x, hx⟩`
yields a prime event structure. -/
theorem ConfigurationStructure.IsStable.isPrimeEventStructure_switch_esOfConf
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C) :
    (switch (primeBelow ⟨x, hx⟩) (esOfConf C)).IsPrimeEventStructure :=
  isPrimeEventStructure_switch hC.isPrimeEventStructure_esOfConf
    (primeBelow_mem_esOfConf_configs hC.isBoundedUnionClosed hx)

/-- Between any two prime event structures `S` and `S'`, a bijection preserving orthogonality,
causality, and conflict in the forward direction automatically reflects causality and conflict, and
is therefore an isomorphism of event structures. -/
private theorem isEventStructureIso_of_forward {E₁ E₂ : Type*} (φ : E₁ ≃ E₂)
    {S : EventStructure E₁} {S' : EventStructure E₂}
    (hS : S.IsPrimeEventStructure) (hS' : S'.IsPrimeEventStructure)
    (hort : ∀ a b, S.OrthogonalEvents a b → S'.OrthogonalEvents (φ a) (φ b))
    (hcauses : ∀ a b, S.Causes a b → S'.Causes (φ a) (φ b))
    (hconf : ∀ a b, S.Conflicts a b → S'.Conflicts (φ a) (φ b)) :
    IsEventStructureIso φ S S' := by
  rw [isEventStructureIso_def]
  refine ⟨fun a b => ⟨hcauses a b, fun hc' => ?_⟩, fun a b => ⟨hconf a b, fun hf' => ?_⟩⟩
  · by_contra hnc
    have hne : a ≠ b := fun heq => hnc (heq ▸ hS.causes_refl a)
    by_cases hba : S.Causes b a
    · exact hne (φ.injective (hS'.causes_antisymm hc' (hcauses b a hba)))
    · by_cases hf : S.Conflicts a b
      · exact hS'.not_causes_of_conflicts (hconf a b hf) hc'
      · exact ((S'.orthogonalEvents_iff _ _).mp
          (hort a b ((S.orthogonalEvents_iff a b).mpr ⟨hnc, hba, hf⟩))).1 hc'
  · by_contra hnf
    by_cases hab : S.Causes a b
    · exact hS'.not_causes_of_conflicts hf' (hcauses a b hab)
    · by_cases hba : S.Causes b a
      · exact hS'.not_causes_of_conflicts (hS'.conflicts_symm hf') (hcauses b a hba)
      · exact ((S'.orthogonalEvents_iff _ _).mp
          (hort a b ((S.orthogonalEvents_iff a b).mpr ⟨hab, hba, hnf⟩))).2.2 hf'

/-- The symmetric residuation bijection `resMapEquiv` is an explicit isomorphism of event
structures from `switch (primeBelow ⟨x, hx⟩) (esOfConf C)` to `esOfConf (symmResiduation x C)`. -/
theorem isEventStructureIso_resMapEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) :
    IsEventStructureIso (resMapEquiv hC hx hxfin)
      (switch (primeBelow ⟨x, hx⟩) (esOfConf C))
      (esOfConf (symmResiduation x C)) := by
  have hX : primeBelow (⟨x, hx⟩ : C.configs) ∈ (esOfConf C).configs :=
    primeBelow_mem_esOfConf_configs hC.isStable.isBoundedUnionClosed hx
  refine isEventStructureIso_of_forward (resMapEquiv hC hx hxfin)
    (hC.isStable.isPrimeEventStructure_switch_esOfConf hx)
    (hC.isStable.symmResiduation hx hxfin).isPrimeEventStructure_esOfConf
    (fun p q hort => ?_) (fun p q hc => ?_) (fun p q hf => ?_)
  · rw [orthogonalEvents_switch_iff hC.isStable.isPrimeEventStructure_esOfConf hX,
      esOfConf_orthogonalEvents_iff] at hort
    exact (esOfConf_orthogonalEvents_iff _ _).mpr (orthogonal_resMapEquiv hC hx hxfin hort)
  · rw [switch_causes_iff, esOfConf_causes_iff, esOfConf_causes_iff, esOfConf_conflicts_iff,
      mem_primeBelow_iff, mem_primeBelow_iff] at hc
    rw [esOfConf_causes_iff]
    rcases hc with ⟨hpq, hnp, hnq⟩ | ⟨hqp, hpx, _⟩ | ⟨hnc, hpx⟩
    · exact subset_resMapEquiv_of_subset_not_subset hC hx hxfin hpq hnp hnq
    · exact subset_resMapEquiv_of_subset_subset hC hx hxfin hqp hpx
    · exact subset_resMapEquiv_of_not_compatible_subset hC hx hxfin hnc hpx
  · rw [switch_conflicts_iff, esOfConf_conflicts_iff, esOfConf_causes_iff, esOfConf_causes_iff,
      mem_primeBelow_iff, mem_primeBelow_iff] at hf
    rw [esOfConf_conflicts_iff]
    rcases hf with ⟨hnc, hnp, hnq⟩ | ⟨hpq, hpx, hnq⟩ | ⟨hqp, hqx, hnp⟩
    · exact not_compatible_resMapEquiv_of_not_compatible_not_subset hC hx hxfin hnc hnp hnq
    · exact not_compatible_resMapEquiv_of_subset_not_subset hC hx hxfin hpq hpx hnq
    · exact fun hcomp =>
        not_compatible_resMapEquiv_of_subset_not_subset hC hx hxfin hqp hqx hnp hcomp.symm

/-- Adequacy of the switch operation: for every domain-stable configuration structure `C` and
every finite configuration `x ∈ C`, `esOfConf (symmResiduation x C)` is isomorphic as an event
structure to `switch (primeBelow ⟨x, hx⟩) (esOfConf C)`. -/
theorem esOfConf_symmResiduation_isomorphic {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) :
    EventStructureIsomorphic (esOfConf (symmResiduation x C))
      (switch (primeBelow ⟨x, hx⟩) (esOfConf C)) :=
  (eventStructureIsomorphic_def _ _).mpr
    ⟨(resMapEquiv hC hx hxfin).symm, (isEventStructureIso_resMapEquiv hC hx hxfin).symm⟩

/-- Over a finite event alphabet `E`, `resMapEquiv` is an event-structure isomorphism under literal
stability `C.IsStable`. -/
theorem ConfigurationStructure.IsStable.isEventStructureIso_resMapEquiv [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C) :
    IsEventStructureIso (resMapEquiv hC.isDomainStable hx (Set.toFinite x))
      (switch (primeBelow ⟨x, hx⟩) (esOfConf C))
      (esOfConf (Papers.arxiv_2510_06585.symmResiduation x C)) :=
  Papers.arxiv_2510_06585.isEventStructureIso_resMapEquiv hC.isDomainStable hx (Set.toFinite x)

/-- Over a finite event alphabet `E`, `esOfConf (symmResiduation x C)` is isomorphic to
`switch (primeBelow ⟨x, hx⟩) (esOfConf C)` under literal stability `C.IsStable`. -/
theorem ConfigurationStructure.IsStable.esOfConf_symmResiduation_isomorphic [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C) :
    EventStructureIsomorphic (esOfConf (Papers.arxiv_2510_06585.symmResiduation x C))
      (switch (primeBelow ⟨x, hx⟩) (esOfConf C)) :=
  Papers.arxiv_2510_06585.esOfConf_symmResiduation_isomorphic
    hC.isDomainStable hx (Set.toFinite x)

end UnpolarizedSwitchAdequacy

/-! ### Adequacy of the polarized switch operation -/

section PolarizedSwitchAdequacy

variable {E : Type*}

/-- The symmetric residuation bijection `resMapEquiv` is an explicit isomorphism of polarized event
structures from `polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P)` to
`polarizedESOfPointed (pointedSymmResiduation x P)`. -/
theorem isPolarizedIso_resMapEquiv {P : PointedConfigurationStructure E}
    (hC : P.base.IsDomainStable) (href : P.ref ∈ P.base) {x : Set E} (hx : x ∈ P.base)
    (hxfin : x.Finite) :
    IsPolarizedIso (resMapEquiv hC hx hxfin)
      (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P))
      (polarizedESOfPointed (pointedSymmResiduation x P)) := by
  refine (isPolarizedIso_def _ _ _).mpr ⟨?_, fun p => ?_⟩
  · rw [polarizedSwitch_events, polarizedESOfPointed_events, polarizedESOfPointed_events]
    exact isEventStructureIso_resMapEquiv hC hx hxfin
  · let a : E := primeDeriv hC p
    let q : CompletePrimes (pointedSymmResiduation x P).base.configs := resMapEquiv hC hx hxfin p
    have hpx : p ∈ primeBelow (⟨x, hx⟩ : P.base.configs) ↔ a ∈ x :=
      mem_primeBelow_iff.trans (prime_subset_iff_primeDeriv_mem hC p hx)
    have hpref : p.1.1 ⊆ P.ref ↔ a ∈ P.ref := prime_subset_iff_primeDeriv_mem hC p href
    have hres_mem : x ∆ P.ref ∈ symmResiduation x P.base :=
      mem_symmResiduation_iff.mpr
        ((symmDiff_comm x P.ref ▸ symmDiff_symmDiff_cancel_right x P.ref).symm ▸ href)
    have hσref : q.1.1 ⊆ (pointedSymmResiduation x P).ref ↔ a ∈ x ∆ P.ref := by
      rw [pointedSymmResiduation_ref]
      exact resMapEquiv_subset_iff_primeDeriv_mem hC hx hxfin p hres_mem
    change (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P)).polarity p =
      (polarizedESOfPointed (pointedSymmResiduation x P)).polarity q
    by_cases hax : a ∈ x <;> by_cases haref : a ∈ P.ref
    · rw [polarizedSwitch_polarity_of_mem _ (hpx.mpr hax),
        polarizedESOfPointed_polarity_of_subset (hpref.mpr haref),
        polarizedESOfPointed_polarity_of_not_subset (P := pointedSymmResiduation x P) (p := q)
          (fun h => (hσref.mp h).elim (fun h1 => h1.2 haref) (fun h2 => h2.2 hax))]
      rfl
    · rw [polarizedSwitch_polarity_of_mem _ (hpx.mpr hax),
        polarizedESOfPointed_polarity_of_not_subset (fun h => haref (hpref.mp h)),
        polarizedESOfPointed_polarity_of_subset (P := pointedSymmResiduation x P) (p := q)
          (hσref.mpr (Or.inl ⟨hax, haref⟩))]
    · rw [polarizedSwitch_polarity_of_notMem _ (fun h => hax (hpx.mp h)),
        polarizedESOfPointed_polarity_of_subset (hpref.mpr haref),
        polarizedESOfPointed_polarity_of_subset (P := pointedSymmResiduation x P) (p := q)
          (hσref.mpr (Or.inr ⟨haref, hax⟩))]
    · rw [polarizedSwitch_polarity_of_notMem _ (fun h => hax (hpx.mp h)),
        polarizedESOfPointed_polarity_of_not_subset (fun h => haref (hpref.mp h)),
        polarizedESOfPointed_polarity_of_not_subset (P := pointedSymmResiduation x P) (p := q)
          (fun h => (hσref.mp h).elim (fun h1 => hax h1.1) (fun h2 => haref h2.1))]

/-- Adequacy of the polarized switch operation: for every domain-stable pointed configuration
structure `P` (`P.IsPointed`) and every finite configuration `x ∈ P.base`,
`polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P)` is isomorphic as a polarized event
structure to `polarizedESOfPointed (pointedSymmResiduation x P)`. -/
theorem polarizedIsomorphic_polarizedSwitch {P : PointedConfigurationStructure E}
    (hC : P.base.IsDomainStable) (hP : P.IsPointed) {x : Set E} (hx : x ∈ P.base)
    (hxfin : x.Finite) :
    PolarizedIsomorphic
      (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P))
      (polarizedESOfPointed (pointedSymmResiduation x P)) :=
  (polarizedIsomorphic_def _ _).mpr
    ⟨resMapEquiv hC hx hxfin,
      isPolarizedIso_resMapEquiv hC ((PointedConfigurationStructure.isPointed_iff.mp hP).2.1)
        hx hxfin⟩

/-- Over a finite event alphabet `E`, `resMapEquiv` is a polarized isomorphism under literal
stability `P.base.IsStable`. -/
theorem ConfigurationStructure.IsStable.isPolarizedIso_resMapEquiv [Finite E]
    {P : PointedConfigurationStructure E} (hC : P.base.IsStable) (href : P.ref ∈ P.base)
    {x : Set E} (hx : x ∈ P.base) :
    IsPolarizedIso (resMapEquiv hC.isDomainStable hx (Set.toFinite x))
      (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P))
      (polarizedESOfPointed (pointedSymmResiduation x P)) :=
  Papers.arxiv_2510_06585.isPolarizedIso_resMapEquiv hC.isDomainStable href hx (Set.toFinite x)

/-- Over a finite event alphabet `E`, `polarizedSwitch` and `pointedSymmResiduation` commute up to
`PolarizedIsomorphic` under literal stability `P.base.IsStable`. -/
theorem ConfigurationStructure.IsStable.polarizedIsomorphic_polarizedSwitch [Finite E]
    {P : PointedConfigurationStructure E} (hC : P.base.IsStable) (hP : P.IsPointed)
    {x : Set E} (hx : x ∈ P.base) :
    PolarizedIsomorphic
      (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P))
      (polarizedESOfPointed (pointedSymmResiduation x P)) :=
  Papers.arxiv_2510_06585.polarizedIsomorphic_polarizedSwitch
    hC.isDomainStable hP hx (Set.toFinite x)

/-- Corollary on polarized-event-structure preservation under switching: for any stable
configuration structure `C` and any configurations `yRef, x ∈ C`, polarized switching of
`polarizedESOfPointed ⟨C, yRef⟩` along `primeBelow ⟨x, hx⟩` produces a polarized event
structure. -/
theorem ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_esOfConf
    {C : ConfigurationStructure E} (hC : C.IsStable) {yRef x : Set E} (hy : yRef ∈ C)
    (hx : x ∈ C) :
    (polarizedSwitch (primeBelow ⟨x, hx⟩)
      (polarizedESOfPointed ⟨C, yRef⟩)).IsPolarizedEventStructure :=
  isPolarizedEventStructure_polarizedSwitch
    (isPolarizedEventStructure_polarizedESOfPointed hC hy)
    (by
      rw [polarizedESOfPointed_events]
      exact primeBelow_mem_esOfConf_configs hC.isBoundedUnionClosed hx)

/-- Wrapper for polarized-event-structure preservation on pointed structures satisfying
`P.IsPointed`. -/
theorem ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_of_isPointed
    {P : PointedConfigurationStructure E} (hC : P.base.IsStable) (hP : P.IsPointed)
    {x : Set E} (hx : x ∈ P.base) :
    (polarizedSwitch (primeBelow ⟨x, hx⟩) (polarizedESOfPointed P)).IsPolarizedEventStructure :=
  hC.isPolarizedEventStructure_polarizedSwitch_esOfConf
    ((PointedConfigurationStructure.isPointed_iff.mp hP).2.1) hx

end PolarizedSwitchAdequacy

/-! ### Theorem-level discrepancy witnesses -/

section DiscrepancyWitnesses

/-- Configuration structure generated by the two-element causal chain `boolChainES` on `Bool`. -/
def boolChainConf : ConfigurationStructure Bool := configOfES boolChainES

theorem boolChainConf_def : boolChainConf = configOfES boolChainES := rfl

@[simp, grind =]
theorem mem_boolChainConf_iff {x : Set Bool} : x ∈ boolChainConf ↔ x ∈ boolChainES.configs :=
  Iff.rfl

/-- `boolChainConf` is domain-stable (and hence stable) over `Bool`. -/
theorem isDomainStable_boolChainConf : boolChainConf.IsDomainStable :=
  isDomainStable_configOfES_of_finite isPrimeEventStructure_boolChainES

theorem isStable_boolChainConf : boolChainConf.IsStable := isDomainStable_boolChainConf.isStable

/-- `{false}` is an admissible configuration of `boolChainConf`. -/
theorem singleton_false_mem_boolChainConf : ({false} : Set Bool) ∈ boolChainConf :=
  mem_boolChainConf_iff.mpr singleton_false_mem_configs_boolChainES

private def boolPrime (b : Bool) : CompletePrimes boolChainConf.configs :=
  ⟨⟨boolChainES.causalDownSet b, isPrimeEventStructure_boolChainES.causalDownSet_mem_configs b⟩,
    isCompletePrime_causalDownSet isPrimeEventStructure_boolChainES b⟩

private theorem boolPrime_false_coe : (boolPrime false).1.1 = {false} := by
  ext u; change u ∈ boolChainES.causalDownSet false ↔ u ∈ ({false} : Set Bool)
  rw [EventStructure.mem_causalDownSet_iff, boolChainES_causes_iff]; cases u <;> decide

private theorem boolPrime_true_coe : (boolPrime true).1.1 = Set.univ := by
  ext u; change u ∈ boolChainES.causalDownSet true ↔ u ∈ (Set.univ : Set Bool)
  rw [EventStructure.mem_causalDownSet_iff, boolChainES_causes_iff]; cases u <;> decide

/-- Under the unsymmetrized `literalSwitch`, switching `esOfConf boolChainConf` along
`primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩` fails conflict symmetry and is not a
prime event structure. -/
theorem not_isPrimeEventStructure_literalSwitch_esOfConf_bool :
    ¬ (literalSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)
        (esOfConf boolChainConf)).IsPrimeEventStructure := by
  intro hpes
  have hX_f : boolPrime false ∈ primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩ := by
    rw [mem_primeBelow_iff]; change (boolPrime false).1.1 ⊆ {false}; rw [boolPrime_false_coe]
  have hX_nt : boolPrime true ∉ primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩ := by
    rw [mem_primeBelow_iff]; change ¬ (boolPrime true).1.1 ⊆ {false}; rw [boolPrime_true_coe]
    intro h; exact absurd (Set.mem_singleton_iff.mp (h (Set.mem_univ true))) (by decide)
  have hft : (literalSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)
      (esOfConf boolChainConf)).Conflicts (boolPrime false) (boolPrime true) := by
    rw [literalSwitch_conflicts_iff, esOfConf_causes_iff, boolPrime_false_coe, boolPrime_true_coe]
    exact Or.inr ⟨Set.subset_univ _, hX_f, hX_nt⟩
  have htf := hpes.conflicts_symm hft
  rw [literalSwitch_conflicts_iff, esOfConf_conflicts_iff, esOfConf_causes_iff,
    boolPrime_true_coe, boolPrime_false_coe] at htf
  rcases htf with ⟨hnc, _⟩ | ⟨hsub, _⟩
  · exact hnc (ConfigurationStructure.compatible_of_union_mem (by
      rw [Set.univ_union, ← boolPrime_true_coe]; exact (boolPrime true).1.2))
  · exact absurd (Set.mem_singleton_iff.mp (hsub (Set.mem_univ true))) (by decide)

/-- `esOfConf (symmResiduation {false} boolChainConf)` is not event-structure isomorphic to
`literalSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)` on
`esOfConf boolChainConf`. -/
theorem not_eventStructureIsomorphic_literalSwitch_bool :
    ¬ EventStructureIsomorphic (esOfConf (symmResiduation {false} boolChainConf))
        (literalSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)
          (esOfConf boolChainConf)) := by
  intro hiso
  rcases (eventStructureIsomorphic_def _ _).mp hiso with ⟨_, hφ⟩
  exact not_isPrimeEventStructure_literalSwitch_esOfConf_bool <|
    hφ.isPrimeEventStructure
      (isStable_boolChainConf.symmResiduation singleton_false_mem_boolChainConf
        (Set.toFinite _)).isPrimeEventStructure_esOfConf

/-- Polarized switch built with the unsymmetrized `literalSwitch` on the underlying event
structure. -/
noncomputable def literalPolarizedSwitch {E : Type*} (X : Set E) (P : PolarizedStructure E) :
    PolarizedStructure E where
  events := literalSwitch X P.events
  polarity e := @ite _ (e ∈ X) (Classical.propDecidable (e ∈ X)) (-P.polarity e) (P.polarity e)

theorem literalPolarizedSwitch_def {E : Type*} (X : Set E) (P : PolarizedStructure E) :
    literalPolarizedSwitch X P =
      ⟨literalSwitch X P.events,
        fun e => @ite _ (e ∈ X) (Classical.propDecidable (e ∈ X)) (-P.polarity e) (P.polarity e)⟩ :=
  rfl

@[simp, grind =]
theorem literalPolarizedSwitch_events {E : Type*} (X : Set E) (P : PolarizedStructure E) :
    (literalPolarizedSwitch X P).events = literalSwitch X P.events := rfl

/-- Initial pointed configuration structure `⟨boolChainConf, ∅⟩` on `Bool`. -/
def boolChainPointed : PointedConfigurationStructure Bool := ⟨boolChainConf, ∅⟩

theorem boolChainPointed_def : boolChainPointed = ⟨boolChainConf, ∅⟩ := rfl

theorem isPointed_boolChainPointed : boolChainPointed.IsPointed :=
  ⟨isStable_boolChainConf.isRooted, isStable_boolChainConf.isRooted, Set.finite_empty⟩

/-- On `boolChainPointed` and `{false}`, `literalPolarizedSwitch` does not produce a polarized
event structure. -/
theorem not_isPolarizedEventStructure_literalPolarizedSwitch_bool :
    ¬ (literalPolarizedSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)
        (polarizedESOfPointed boolChainPointed)).IsPolarizedEventStructure := by
  intro hpol
  have hpes := ((PolarizedStructure.isPolarizedEventStructure_def _).mp hpol).1
  rw [literalPolarizedSwitch_events, polarizedESOfPointed_events] at hpes
  exact not_isPrimeEventStructure_literalSwitch_esOfConf_bool hpes

/-- On `boolChainPointed` and `{false}`, `literalPolarizedSwitch` is not polarized-isomorphic to
`polarizedESOfPointed (pointedSymmResiduation {false} boolChainPointed)`. -/
theorem not_polarizedIsomorphic_literalPolarizedSwitch_bool :
    ¬ PolarizedIsomorphic
        (literalPolarizedSwitch (primeBelow ⟨{false}, singleton_false_mem_boolChainConf⟩)
          (polarizedESOfPointed boolChainPointed))
        (polarizedESOfPointed (pointedSymmResiduation {false} boolChainPointed)) := by
  intro hiso
  rcases (polarizedIsomorphic_def _ _).mp hiso with ⟨_, hφ⟩
  exact not_isPolarizedEventStructure_literalPolarizedSwitch_bool <|
    hφ.symm.isPolarizedEventStructure <|
      isPolarizedEventStructure_polarizedESOfPointed_of_isPointed
        (isStable_boolChainConf.symmResiduation singleton_false_mem_boolChainConf (Set.toFinite _))
        (isPointed_pointedSymmResiduation isPointed_boolChainPointed
          singleton_false_mem_boolChainConf (Set.toFinite _))

/-- Two-configuration structure `{∅, {()}}` on the singleton event alphabet `Unit`. -/
def unitConf : ConfigurationStructure Unit := ⟨{∅, {()}}⟩

theorem unitConf_def : unitConf = ⟨{∅, {()}}⟩ := rfl

@[simp, grind =]
theorem mem_unitConf_iff {x : Set Unit} :
    x ∈ unitConf ↔ x ∈ ({∅, {()}} : Set (Set Unit)) := Iff.rfl

theorem empty_mem_unitConf : (∅ : Set Unit) ∈ unitConf := Or.inl rfl

theorem singleton_mem_unitConf : ({()} : Set Unit) ∈ unitConf := Or.inr rfl

private theorem eq_empty_or_singleton_unit (s : Set Unit) : s = ∅ ∨ s = {()} := by
  by_cases h : () ∈ s
  · exact Or.inr (Set.ext fun u => by cases u; simp [h])
  · exact Or.inl (Set.ext fun u => by cases u; simp [h])

theorem mem_unitConf_all (s : Set Unit) : s ∈ unitConf := by
  rcases eq_empty_or_singleton_unit s with rfl | rfl
  exacts [empty_mem_unitConf, singleton_mem_unitConf]

/-- `unitConf` is domain-stable over the countable singleton alphabet `Unit`. -/
theorem isDomainStable_unitConf : unitConf.IsDomainStable := by
  refine (ConfigurationStructure.IsStable.isDomainStable ?_)
  rw [ConfigurationStructure.isStable_iff]
  refine ⟨ConfigurationStructure.isRooted_iff.mpr empty_mem_unitConf,
    ConfigurationStructure.isConnected_iff.mpr fun x _ hxne => ?_,
    ConfigurationStructure.isBoundedUnionClosed_iff.mpr fun x _ y _ _ _ _ =>
      mem_unitConf_all (x ∪ y),
    ConfigurationStructure.isInterClosed_iff.mpr fun x _ y _ => mem_unitConf_all (x ∩ y),
    ConfigurationStructure.isTernaryCoherent_iff.mpr fun x _ y _ z _ _ _ _ =>
      mem_unitConf_all (x ∪ y ∪ z)⟩
  rcases eq_empty_or_singleton_unit x with rfl | rfl
  · exact absurd rfl hxne
  · exact ⟨(), Set.mem_singleton (), mem_unitConf_all _⟩

private instance instOrderBotUnitConfConfigs : OrderBot unitConf.configs where
  bot := ⟨∅, empty_mem_unitConf⟩
  bot_le x := Set.empty_subset x.1

/-- Under `IsLiteralCompletePrime`, the empty configuration `⟨∅, empty_mem_unitConf⟩` of the
domain-stable structure `unitConf` is vacuously classified as a complete prime yet has empty
`immPreds` (no immediate predecessor and no derivative). -/
theorem isLiteralCompletePrime_empty_unitConf :
    IsLiteralCompletePrime (⟨∅, empty_mem_unitConf⟩ : unitConf.configs) ∧
      immPreds (⟨∅, empty_mem_unitConf⟩ : unitConf.configs) = ∅ ∧
      ¬ ∃ y : unitConf.configs, immPreds (⟨∅, empty_mem_unitConf⟩ : unitConf.configs) = {y} :=
  ⟨isLiteralCompletePrime_bot (P := unitConf.configs),
    immPreds_bot_eq_empty (P := unitConf.configs),
    fun ⟨y, hy⟩ => by
      have : y ∈ (∅ : Set unitConf.configs) := by
        rw [← immPreds_bot_eq_empty (P := unitConf.configs)]; exact hy ▸ Set.mem_singleton y
      exact this⟩

/-- `{()}` is a genuine complete prime of `unitConf` and hence also satisfies
`IsLiteralCompletePrime`. -/
theorem isLiteralCompletePrime_singleton_unitConf :
    IsLiteralCompletePrime (⟨{()}, singleton_mem_unitConf⟩ : unitConf.configs) := by
  refine IsCompletePrime.isLiteralCompletePrime
    (mkCompletePrimeOfLeast isDomainStable_unitConf {()} singleton_mem_unitConf ()
      (Set.mem_singleton ()) fun z _ hz u hu => ?_).2
  rw [Set.mem_singleton_iff.mp hu]; exact hz

/-- Polarized structure built over `{p : P.base.configs // IsLiteralCompletePrime p}` using the
literal Winskel polarity `p.1.1 ⊆ P.ref`. -/
noncomputable def unitLiteralPolarizedES (P : PointedConfigurationStructure Unit) :
    PolarizedStructure {p : P.base.configs // IsLiteralCompletePrime p} where
  events := ⟨{pq | pq.1.1.1 ⊆ pq.2.1.1}, {pq | ¬ P.base.Compatible pq.1.1.1 pq.2.1.1}⟩
  polarity p := @ite _ (p.1.1 ⊆ P.ref) (Classical.propDecidable (p.1.1 ⊆ P.ref)) (-1) 1

theorem unitLiteralPolarizedES_def (P : PointedConfigurationStructure Unit) :
    unitLiteralPolarizedES P =
      ⟨⟨{pq | pq.1.1.1 ⊆ pq.2.1.1}, {pq | ¬ P.base.Compatible pq.1.1.1 pq.2.1.1}⟩,
        fun p => @ite _ (p.1.1 ⊆ P.ref) (Classical.propDecidable (p.1.1 ⊆ P.ref)) (-1) 1⟩ := rfl

/-- Equipping `{p : unitConf.configs // IsLiteralCompletePrime p}` with literal polarity at
`P = ⟨unitConf, ∅⟩` and `x = ∅` flips the sign of `⟨∅, _⟩` under `{p | p.1.1 ⊆ ∅}` so every
element becomes `+1`, whereas `∅ ⊙ P = P` retains `-1` on `⟨∅, _⟩`; hence no bijection can
preserve polarity. -/
theorem not_polarizedIsomorphic_unitLiteralPolarizedES :
    let P₀ : PointedConfigurationStructure Unit := ⟨unitConf, ∅⟩
    let X₀ : Set {p : P₀.base.configs // IsLiteralCompletePrime p} := {p | p.1.1 ⊆ (∅ : Set Unit)}
    (∀ p, (polarizedSwitch X₀ (unitLiteralPolarizedES P₀)).polarity p = 1) ∧
    (∃ q₀, (unitLiteralPolarizedES (pointedSymmResiduation ∅ P₀)).polarity q₀ = -1) ∧
    ¬ PolarizedIsomorphic
        (polarizedSwitch X₀ (unitLiteralPolarizedES P₀))
        (unitLiteralPolarizedES (pointedSymmResiduation ∅ P₀)) := by
  classical
  dsimp only
  let P₀ : PointedConfigurationStructure Unit := ⟨unitConf, ∅⟩
  let X₀ : Set {p : P₀.base.configs // IsLiteralCompletePrime p} := {p | p.1.1 ⊆ (∅ : Set Unit)}
  have hall_pos : ∀ p : {p : P₀.base.configs // IsLiteralCompletePrime p},
      (polarizedSwitch X₀ (unitLiteralPolarizedES P₀)).polarity p = 1 := fun p => by
    rcases eq_empty_or_singleton_unit p.1.1 with hp0 | hp1
    · have hpX : p ∈ X₀ := Set.subset_empty_iff.mpr hp0
      refine (polarizedSwitch_polarity_of_mem (unitLiteralPolarizedES P₀) hpX).trans ?_
      exact (congrArg Neg.neg (ite_eq_left_iff.mpr fun h => absurd hpX h)).trans rfl
    · have hpX : p ∉ X₀ := fun h => by have := h (hp1 ▸ Set.mem_singleton ()); exact this
      refine (polarizedSwitch_polarity_of_notMem (unitLiteralPolarizedES P₀) hpX).trans ?_
      exact ite_eq_right_iff.mpr fun h => absurd h hpX
  let b₀ : (symmResiduation ∅ unitConf).configs := ⟨∅, by simp⟩
  let inst₀ : OrderBot (symmResiduation ∅ unitConf).configs :=
    { bot := b₀, bot_le := fun x => Set.empty_subset x.1 }
  let q₀ : {p : (pointedSymmResiduation ∅ P₀).base.configs // IsLiteralCompletePrime p} :=
    ⟨b₀, @isLiteralCompletePrime_bot _ _ inst₀⟩
  have hq₀_neg : (unitLiteralPolarizedES (pointedSymmResiduation ∅ P₀)).polarity q₀ = -1 :=
    ite_eq_left_iff.mpr fun h => absurd (Set.empty_subset (pointedSymmResiduation ∅ P₀).ref) h
  refine ⟨hall_pos, ⟨q₀, hq₀_neg⟩, fun hiso => ?_⟩
  rcases (polarizedIsomorphic_def _ _).mp hiso with ⟨φ, hφ⟩
  have hpol := ((isPolarizedIso_def _ _ _).mp hφ).2 (φ.symm q₀)
  rw [hall_pos (φ.symm q₀), φ.apply_symm_apply q₀, hq₀_neg] at hpol
  exact absurd hpol (by decide)

end DiscrepancyWitnesses

/-! ### Four-event commutative diagram showcase (`figures/sum-example_bis.tex`) -/

section SumExampleShowcase

/-- Event-structure isomorphisms commute naturally with the symmetric `switch` operation along
direct images. -/
theorem IsEventStructureIso.switch {E₁ E₂ : Type*} {φ : E₁ ≃ E₂}
    {S : EventStructure E₁} {S' : EventStructure E₂}
    (hφ : IsEventStructureIso φ S S') (X : Set E₁) :
    IsEventStructureIso φ (Papers.arxiv_2510_06585.switch X S)
      (Papers.arxiv_2510_06585.switch (φ '' X) S') := by
  rcases (isEventStructureIso_def φ S S').mp hφ with ⟨hcauses, hconf⟩
  refine (isEventStructureIso_def _ _ _).mpr ⟨fun u v => ?_, fun u v => ?_⟩
  · rw [switch_causes_iff, switch_causes_iff, ← hcauses u v, ← hcauses v u, ← hconf u v,
      φ.injective.mem_set_image, φ.injective.mem_set_image]
  · rw [switch_conflicts_iff, switch_conflicts_iff, ← hconf u v, ← hcauses u v, ← hcauses v u,
      φ.injective.mem_set_image, φ.injective.mem_set_image]

private theorem primeDeriv_recPrimeA : primeDeriv isDomainStable_recConf recPrimeA = .a := by
  refine primeDeriv_of_forall_mem_imp_subset isDomainStable_recConf recPrimeA
    (by rw [recPrimeA_coe]; simp) fun z hz ha => ?_
  rw [recPrimeA_coe]
  rcases mem_recConf_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro e he <;> (cases e <;> simp_all)

private theorem primeDeriv_recPrimeB : primeDeriv isDomainStable_recConf recPrimeB = .b := by
  refine primeDeriv_of_forall_mem_imp_subset isDomainStable_recConf recPrimeB
    (by rw [recPrimeB_coe]; simp) fun z hz hb => ?_
  rw [recPrimeB_coe]
  rcases mem_recConf_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro e he <;> (cases e <;> simp_all)

private theorem primeDeriv_recPrimeBC : primeDeriv isDomainStable_recConf recPrimeBC = .c := by
  refine primeDeriv_of_forall_mem_imp_subset isDomainStable_recConf recPrimeBC
    (by rw [recPrimeBC_coe]; simp) fun z hz hc => ?_
  rw [recPrimeBC_coe]
  rcases mem_recConf_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro e he <;> (cases e <;> simp_all)

private theorem primeDeriv_recPrimeBCD : primeDeriv isDomainStable_recConf recPrimeBCD = .d := by
  refine primeDeriv_of_forall_mem_imp_subset isDomainStable_recConf recPrimeBCD
    (by rw [recPrimeBCD_coe]; simp) fun z hz hd => ?_
  rw [recPrimeBCD_coe]
  rcases mem_recConf_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro e he <;> (cases e <;> simp_all)

/-- Explicit bijection matching the four nodes of `figES1` with the four complete prime
configurations of `recConf`. -/
noncomputable def figEvent1EquivRecPrimes : FigEvent1 ≃ CompletePrimes recConf.configs where
  toFun
    | .a => recPrimeA
    | .b => recPrimeB
    | .bc => recPrimeBC
    | .bcd => recPrimeBCD
  invFun p :=
    match primeDeriv isDomainStable_recConf p with
    | .a => .a
    | .b => .b
    | .c => .bc
    | .d => .bcd
  left_inv u := by
    cases u <;> simp [primeDeriv_recPrimeA, primeDeriv_recPrimeB, primeDeriv_recPrimeBC,
      primeDeriv_recPrimeBCD]
  right_inv p := by
    cases h : primeDeriv isDomainStable_recConf p <;> simp only [h]
    · exact primeDeriv_injective isDomainStable_recConf (primeDeriv_recPrimeA.trans h.symm)
    · exact primeDeriv_injective isDomainStable_recConf (primeDeriv_recPrimeB.trans h.symm)
    · exact primeDeriv_injective isDomainStable_recConf (primeDeriv_recPrimeBC.trans h.symm)
    · exact primeDeriv_injective isDomainStable_recConf (primeDeriv_recPrimeBCD.trans h.symm)

@[simp, grind =]
theorem figEvent1EquivRecPrimes_a : figEvent1EquivRecPrimes .a = recPrimeA := rfl

@[simp, grind =]
theorem figEvent1EquivRecPrimes_b : figEvent1EquivRecPrimes .b = recPrimeB := rfl

@[simp, grind =]
theorem figEvent1EquivRecPrimes_bc : figEvent1EquivRecPrimes .bc = recPrimeBC := rfl

@[simp, grind =]
theorem figEvent1EquivRecPrimes_bcd : figEvent1EquivRecPrimes .bcd = recPrimeBCD := rfl

private theorem mem_fourEvent_ext {s t : Set FourEvent} :
    s = t ↔ (.a ∈ s ↔ .a ∈ t) ∧ (.b ∈ s ↔ .b ∈ t) ∧
      (.c ∈ s ↔ .c ∈ t) ∧ (.d ∈ s ↔ .d ∈ t) := by
  refine ⟨by rintro rfl; simp, fun ⟨ha, hb, hc, hd⟩ => ?_⟩
  ext e; cases e; exacts [ha, hb, hc, hd]

/-- `figEvent1EquivRecPrimes` is an explicit isomorphism of event structures from `figES1` to
`esOfConf recConf`. -/
theorem isEventStructureIso_figEvent1EquivRecPrimes :
    IsEventStructureIso figEvent1EquivRecPrimes figES1 (esOfConf recConf) := by
  refine (isEventStructureIso_def _ _ _).mpr ⟨fun u v => ?_, fun u v => ?_⟩
  · rw [figES1_causes_iff, esOfConf_causes_iff]
    cases u <;> cases v <;>
      simp [Set.subset_def, recPrimeA_coe, recPrimeB_coe, recPrimeBC_coe, recPrimeBCD_coe]
  · rw [figES1_conflicts_iff, esOfConf_conflicts_iff,
      isStable_recConf.isBoundedUnionClosed.compatible_iff_union_mem
        (figEvent1EquivRecPrimes u).1.2 (figEvent1EquivRecPrimes v).1.2]
    cases u <;> cases v <;>
      simp [mem_recConf_iff, mem_fourEvent_ext,
        recPrimeA_coe, recPrimeB_coe, recPrimeBC_coe, recPrimeBCD_coe]

/-- Under `figEvent1EquivRecPrimes`, the switched subset `{.b, .bc}` maps onto
`primeBelow ⟨{.b, .c}, bc_mem_recConf⟩`. -/
theorem image_figEvent1EquivRecPrimes_b_bc :
    figEvent1EquivRecPrimes '' ({.b, .bc} : Set FigEvent1) =
      primeBelow ⟨{.b, .c}, bc_mem_recConf⟩ := by
  ext p
  rw [← figEvent1EquivRecPrimes.apply_symm_apply p]
  generalize figEvent1EquivRecPrimes.symm p = u
  simp only [Set.mem_image, figEvent1EquivRecPrimes.injective.eq_iff, exists_eq_right,
    mem_primeBelow_iff]
  cases u <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self,
    true_or, or_true, false_iff, true_iff, figEvent1EquivRecPrimes_a, figEvent1EquivRecPrimes_b,
    figEvent1EquivRecPrimes_bc, figEvent1EquivRecPrimes_bcd]
  · change ¬ recPrimeA.1.1 ⊆ {.b, .c}; rw [recPrimeA_coe]
    intro h; have := h (Set.mem_singleton FourEvent.a); simp at this
  · change recPrimeB.1.1 ⊆ {.b, .c}; rw [recPrimeB_coe]
    intro e he; rw [Set.mem_singleton_iff.mp he]; simp
  · change recPrimeBC.1.1 ⊆ {.b, .c}; rw [recPrimeBC_coe]
  · change ¬ recPrimeBCD.1.1 ⊆ {.b, .c}; rw [recPrimeBCD_coe]
    intro h; have := h (Or.inr (Or.inr rfl) : FourEvent.d ∈ _); simp at this

/-- Commutative residuation-and-switch diagram on `recConf` (`figures/sum-example_bis.tex`):
composing `figEvent1EquivRecPrimes` with `resMapEquiv` at `{.b, .c}` yields an explicit isomorphism
of event structures from `switch {.b, .bc} figES1` to
`esOfConf (symmResiduation {.b, .c} recConf)`. -/
theorem isEventStructureIso_figSumExample :
    IsEventStructureIso
      (figEvent1EquivRecPrimes.trans
        (resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _)))
      (switch {.b, .bc} figES1)
      (esOfConf (symmResiduation {.b, .c} recConf)) := by
  refine IsEventStructureIso.trans ?_
    (isEventStructureIso_resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _))
  simpa only [image_figEvent1EquivRecPrimes_b_bc] using
    isEventStructureIso_figEvent1EquivRecPrimes.switch ({.b, .bc} : Set FigEvent1)

end SumExampleShowcase

/-! ### Countably infinite reversible concurrent system (`Fin 3 × ℕ`) -/

section InfinitePipelineShowcase

/-- Countably infinite three-pipeline prime event structure on `Fin 3 × ℕ`:
within each pipeline `i : Fin 3`, `(i, 0) < (i, 1) < (i, 2) < (i, n)` for every `n ≥ 3`;
distinct pipelines `i ≠ j` are concurrent at depth `0` (`(0, 0), (1, 0), (2, 0)` pairwise
orthogonal) and conflict from depth `1` onwards, while distinct payload choices `m ≠ n` at depth
`≥ 3` in the same pipeline conflict. -/
def infPipelineES : EventStructure (Fin 3 × ℕ) where
  causality := {pq | pq.1.1 = pq.2.1 ∧ (pq.1.2 = pq.2.2 ∨ (pq.1.2 ≤ 2 ∧ pq.1.2 ≤ pq.2.2))}
  conflict := {pq | (pq.1.1 ≠ pq.2.1 ∧ 1 ≤ pq.1.2 ∧ 1 ≤ pq.2.2) ∨
    (pq.1.1 = pq.2.1 ∧ 3 ≤ pq.1.2 ∧ 3 ≤ pq.2.2 ∧ pq.1.2 ≠ pq.2.2)}

theorem infPipelineES_def :
    infPipelineES =
      ⟨{pq | pq.1.1 = pq.2.1 ∧ (pq.1.2 = pq.2.2 ∨ (pq.1.2 ≤ 2 ∧ pq.1.2 ≤ pq.2.2))},
       {pq | (pq.1.1 ≠ pq.2.1 ∧ 1 ≤ pq.1.2 ∧ 1 ≤ pq.2.2) ∨
         (pq.1.1 = pq.2.1 ∧ 3 ≤ pq.1.2 ∧ 3 ≤ pq.2.2 ∧ pq.1.2 ≠ pq.2.2)}⟩ := rfl

@[simp, grind =]
theorem mem_infPipelineES_causality_iff (u v : Fin 3 × ℕ) :
    (u, v) ∈ infPipelineES.causality ↔ u.1 = v.1 ∧ (u.2 = v.2 ∨ (u.2 ≤ 2 ∧ u.2 ≤ v.2)) := Iff.rfl

@[simp, grind =]
theorem mem_infPipelineES_conflict_iff (u v : Fin 3 × ℕ) :
    (u, v) ∈ infPipelineES.conflict ↔
      (u.1 ≠ v.1 ∧ 1 ≤ u.2 ∧ 1 ≤ v.2) ∨ (u.1 = v.1 ∧ 3 ≤ u.2 ∧ 3 ≤ v.2 ∧ u.2 ≠ v.2) := Iff.rfl

@[grind =]
theorem infPipelineES_causes_iff (u v : Fin 3 × ℕ) :
    infPipelineES.Causes u v ↔ u.1 = v.1 ∧ (u.2 = v.2 ∨ (u.2 ≤ 2 ∧ u.2 ≤ v.2)) := by
  rw [EventStructure.causes_iff]; rfl

@[grind =]
theorem infPipelineES_conflicts_iff (u v : Fin 3 × ℕ) :
    infPipelineES.Conflicts u v ↔
      (u.1 ≠ v.1 ∧ 1 ≤ u.2 ∧ 1 ≤ v.2) ∨ (u.1 = v.1 ∧ 3 ≤ u.2 ∧ 3 ≤ v.2 ∧ u.2 ≠ v.2) := by
  rw [EventStructure.conflicts_iff]; rfl

/-- `infPipelineES` is a prime event structure on the countably infinite carrier `Fin 3 × ℕ`. -/
theorem isPrimeEventStructure_infPipelineES : infPipelineES.IsPrimeEventStructure := by
  rw [EventStructure.isPrimeEventStructure_def]
  refine ⟨fun e => (infPipelineES_causes_iff e e).mpr ⟨rfl, Or.inl rfl⟩,
    fun e₁ e₂ h₁₂ h₂₁ => ?_, fun e₁ e₂ e₃ h₁₂ h₂₃ => ?_,
    fun e hc => ?_, fun e₁ e₂ hc => ?_, fun e₁ e₂ e₃ hc hle => ?_⟩
  · rcases (infPipelineES_causes_iff e₁ e₂).mp h₁₂ with ⟨hi, hm₁⟩
    rcases (infPipelineES_causes_iff e₂ e₁).mp h₂₁ with ⟨_, hm₂⟩
    exact Prod.ext hi (by omega)
  · rcases (infPipelineES_causes_iff e₁ e₂).mp h₁₂ with ⟨hi₁, hm₁⟩
    rcases (infPipelineES_causes_iff e₂ e₃).mp h₂₃ with ⟨hi₂, hm₂⟩
    exact (infPipelineES_causes_iff e₁ e₃).mpr ⟨hi₁.trans hi₂, by omega⟩
  · rcases (infPipelineES_conflicts_iff e e).mp hc with ⟨hne, _⟩ | ⟨_, _, _, hne⟩ <;> exact hne rfl
  · rcases (infPipelineES_conflicts_iff e₁ e₂).mp hc with ⟨hne, h1, h2⟩ | ⟨heq, h1, h2, hne⟩
    · exact (infPipelineES_conflicts_iff e₂ e₁).mpr (Or.inl ⟨hne.symm, h2, h1⟩)
    · exact (infPipelineES_conflicts_iff e₂ e₁).mpr (Or.inr ⟨heq.symm, h2, h1, hne.symm⟩)
  · rcases (infPipelineES_conflicts_iff e₁ e₂).mp hc with ⟨hne, h1, h2⟩ | ⟨heq, h1, h2, hne⟩ <;>
      rcases (infPipelineES_causes_iff e₂ e₃).mp hle with ⟨hi, hm⟩
    · exact (infPipelineES_conflicts_iff e₁ e₃).mpr (Or.inl ⟨hi ▸ hne, h1, by omega⟩)
    · exact (infPipelineES_conflicts_iff e₁ e₃).mpr (Or.inr ⟨heq.trans hi, h1, by omega, by omega⟩)

/-- Every admissible configuration of `infPipelineES` is automatically finite (bounded at depth
`< 3` by `Fin 3 × {0, 1, 2}` and containing at most one payload event at depth `≥ 3` per
pipeline). -/
private theorem finite_of_mem_infPipelineES_configs {z : Set (Fin 3 × ℕ)}
    (hz : z ∈ infPipelineES.configs) : z.Finite := by
  have hcf := ((infPipelineES.mem_configs_iff z).mp hz).1
  let low : Set (Fin 3 × ℕ) := (Set.univ : Set (Fin 3)) ×ˢ {n : ℕ | n < 3}
  have hlow_fin : low.Finite := Set.Finite.prod (Set.toFinite _) (Set.finite_lt_nat 3)
  let high (i : Fin 3) : Set (Fin 3 × ℕ) := {e ∈ z | e.1 = i ∧ 3 ≤ e.2}
  have hhigh_fin : ∀ i : Fin 3, (high i).Finite := fun i => by
    refine Set.Subsingleton.finite fun u ⟨huz, hui, hu3⟩ v ⟨hvz, hvi, hv3⟩ => ?_
    have hij : u.1 = v.1 := hui.trans hvi.symm
    by_contra hne
    have hn : u.2 ≠ v.2 := fun h => hne (Prod.ext hij h)
    exact hcf u huz v hvz ((infPipelineES_conflicts_iff u v).mpr (Or.inr ⟨hij, hu3, hv3, hn⟩))
  refine (hlow_fin.union (Set.finite_iUnion hhigh_fin)).subset fun e hez => ?_
  by_cases he3 : e.2 < 3
  · exact Or.inl ⟨trivial, he3⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨e.1, hez, rfl, Nat.le_of_not_lt he3⟩)

/-- Configuration structure of all finite admissible configurations of `infPipelineES`. -/
def infPipelineConf : ConfigurationStructure (Fin 3 × ℕ) := finConfigOfES infPipelineES

theorem infPipelineConf_def : infPipelineConf = finConfigOfES infPipelineES := rfl

@[simp, grind =]
theorem mem_infPipelineConf_iff {x : Set (Fin 3 × ℕ)} :
    x ∈ infPipelineConf ↔ x ∈ infPipelineES.configs ∧ x.Finite := Iff.rfl

/-- Because every admissible configuration of `infPipelineES` is finite, `infPipelineConf`
coincides with the full configuration structure `configOfES infPipelineES`. -/
theorem infPipelineConf_eq_configOfES : infPipelineConf = configOfES infPipelineES := by
  rw [ConfigurationStructure.ext_iff_mem]
  intro x
  rw [mem_infPipelineConf_iff, mem_configOfES_iff]
  exact ⟨And.left, fun hx => ⟨hx, finite_of_mem_infPipelineES_configs hx⟩⟩

/-- Every event `e : Fin 3 × ℕ` has a finite causal downset in `infPipelineES`. -/
theorem finite_causalDownSet_infPipelineES (e : Fin 3 × ℕ) :
    (infPipelineES.causalDownSet e).Finite :=
  finite_of_mem_infPipelineES_configs
    (isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs e)

/-- `infPipelineConf` is domain-stable (and hence stable) over the countably infinite carrier
`Fin 3 × ℕ`. -/
theorem isDomainStable_infPipelineConf : infPipelineConf.IsDomainStable := by
  rw [ConfigurationStructure.isDomainStable_iff]
  refine ⟨isStable_finConfigOfES isPrimeEventStructure_infPipelineES, ?_, ?_⟩
  · rw [infPipelineConf_eq_configOfES]
    exact isFinitaryConfig_configOfES isPrimeEventStructure_infPipelineES
      finite_causalDownSet_infPipelineES
  · rw [infPipelineConf_eq_configOfES]
    exact isPairwiseUnionClosed_configOfES infPipelineES

theorem isStable_infPipelineConf : infPipelineConf.IsStable :=
  isDomainStable_infPipelineConf.isStable

/-- Every event in the countably infinite type `Fin 3 × ℕ` is active in `infPipelineConf`. -/
theorem sUnion_infPipelineConf : ⋃₀ infPipelineConf.configs = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ⟨infPipelineES.causalDownSet e, ?_, ?_⟩
  · rw [ConfigurationStructure.mem_configs_iff, mem_infPipelineConf_iff]
    exact ⟨isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs e,
      finite_causalDownSet_infPipelineES e⟩
  · exact (infPipelineES.mem_causalDownSet_iff e e).mpr
      (isPrimeEventStructure_infPipelineES.causes_refl e)

/-- Complete prime configuration of `infPipelineConf` introducing event `e : Fin 3 × ℕ`. -/
def infPipelinePrime (e : Fin 3 × ℕ) : CompletePrimes infPipelineConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_infPipelineConf
    (infPipelineES.causalDownSet e)
    (mem_infPipelineConf_iff.mpr
      ⟨isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs e,
        finite_causalDownSet_infPipelineES e⟩)
    e
    ((infPipelineES.mem_causalDownSet_iff e e).mpr
      (isPrimeEventStructure_infPipelineES.causes_refl e))
    fun z hz hez a hae =>
      ((infPipelineES.mem_configs_iff z).mp (mem_infPipelineConf_iff.mp hz).1).2
        a e hez ((infPipelineES.mem_causalDownSet_iff a e).mp hae)

theorem infPipelinePrime_def (e : Fin 3 × ℕ) :
    infPipelinePrime e =
      mkCompletePrimeOfLeast isDomainStable_infPipelineConf
        (infPipelineES.causalDownSet e)
        (mem_infPipelineConf_iff.mpr
          ⟨isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs e,
            finite_causalDownSet_infPipelineES e⟩)
        e
        ((infPipelineES.mem_causalDownSet_iff e e).mpr
          (isPrimeEventStructure_infPipelineES.causes_refl e))
        (fun z hz hez a hae =>
          ((infPipelineES.mem_configs_iff z).mp (mem_infPipelineConf_iff.mp hz).1).2
            a e hez ((infPipelineES.mem_causalDownSet_iff a e).mp hae)) := rfl

@[simp, grind =]
theorem infPipelinePrime_coe (e : Fin 3 × ℕ) :
    (infPipelinePrime e).1.1 = infPipelineES.causalDownSet e := rfl

@[simp, grind =]
theorem primeDeriv_infPipelinePrime (e : Fin 3 × ℕ) :
    primeDeriv isDomainStable_infPipelineConf (infPipelinePrime e) = e :=
  primeDeriv_mkCompletePrimeOfLeast _ _ _ _ _ _

/-- Inclusion between `infPipelinePrime` elements reflects `infPipelineES.Causes`. -/
private theorem infPipelinePrime_subset_iff (u v : Fin 3 × ℕ) :
    (infPipelinePrime u).1.1 ⊆ (infPipelinePrime v).1.1 ↔ infPipelineES.Causes u v := by
  rw [prime_subset_iff_primeDeriv_mem isDomainStable_infPipelineConf
      (infPipelinePrime u) (infPipelinePrime v).1.2,
    primeDeriv_infPipelinePrime, infPipelinePrime_coe, EventStructure.mem_causalDownSet_iff]

/-- Compatibility between `infPipelinePrime` elements is equivalent to non-conflict in
`infPipelineES`. -/
private theorem compatible_infPipelinePrime_iff (u v : Fin 3 × ℕ) :
    infPipelineConf.Compatible (infPipelinePrime u).1.1 (infPipelinePrime v).1.1 ↔
      ¬ infPipelineES.Conflicts u v := by
  constructor
  · intro hcomp hc
    rcases hcomp.exists_mem_superset with ⟨z, hz, huz, hvz⟩
    have hu : u ∈ z := huz (by rw [infPipelinePrime_coe, EventStructure.mem_causalDownSet_iff]
                               exact isPrimeEventStructure_infPipelineES.causes_refl u)
    have hv : v ∈ z := hvz (by rw [infPipelinePrime_coe, EventStructure.mem_causalDownSet_iff]
                               exact isPrimeEventStructure_infPipelineES.causes_refl v)
    exact ((infPipelineES.mem_configs_iff z).mp (mem_infPipelineConf_iff.mp hz).1).1 u hu v hv hc
  · intro hnc
    refine ConfigurationStructure.compatible_of_union_mem ?_
    rw [mem_infPipelineConf_iff, infPipelinePrime_coe, infPipelinePrime_coe]
    refine ⟨?_, (finite_causalDownSet_infPipelineES u).union (finite_causalDownSet_infPipelineES v)⟩
    rw [EventStructure.mem_configs_iff]
    have hdu := (infPipelineES.mem_configs_iff _).mp
      (isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs u)
    have hdv := (infPipelineES.mem_configs_iff _).mp
      (isPrimeEventStructure_infPipelineES.causalDownSet_mem_configs v)
    refine ⟨fun a ha b hb hab => ?_, fun a b hb hab => ?_⟩
    · rcases ha with hau | hav <;> rcases hb with hbu | hbv
      · exact hdu.1 a hau b hbu hab
      · exact hnc (isPrimeEventStructure_infPipelineES.conflicts_heredity_left
          ((infPipelineES.mem_causalDownSet_iff a u).mp hau)
          (isPrimeEventStructure_infPipelineES.conflicts_heredity hab
            ((infPipelineES.mem_causalDownSet_iff b v).mp hbv)))
      · exact hnc (isPrimeEventStructure_infPipelineES.conflicts_symm
          (isPrimeEventStructure_infPipelineES.conflicts_heredity_left
            ((infPipelineES.mem_causalDownSet_iff a v).mp hav)
            (isPrimeEventStructure_infPipelineES.conflicts_heredity hab
              ((infPipelineES.mem_causalDownSet_iff b u).mp hbu))))
      · exact hdv.1 a hav b hbv hab
    · exact hb.elim
        (fun hbu => Or.inl ((infPipelineES.mem_causalDownSet_iff a u).mpr
          (isPrimeEventStructure_infPipelineES.causes_trans hab
            ((infPipelineES.mem_causalDownSet_iff b u).mp hbu))))
        (fun hbv => Or.inr ((infPipelineES.mem_causalDownSet_iff a v).mpr
          (isPrimeEventStructure_infPipelineES.causes_trans hab
            ((infPipelineES.mem_causalDownSet_iff b v).mp hbv))))

/-- Pointed infinite concurrent system with nonempty finite referential `{(0, 0), (1, 0)}`. -/
def infPipelinePointed : PointedConfigurationStructure (Fin 3 × ℕ) where
  base := infPipelineConf
  ref := {(0, 0), (1, 0)}

theorem infPipelinePointed_def :
    infPipelinePointed = ⟨infPipelineConf, {(0, 0), (1, 0)}⟩ := rfl

@[simp, grind =]
theorem infPipelinePointed_base : infPipelinePointed.base = infPipelineConf := rfl

@[simp, grind =]
theorem infPipelinePointed_ref :
    infPipelinePointed.ref = ({(0, 0), (1, 0)} : Set (Fin 3 × ℕ)) := rfl

/-- `infPipelinePointed` is a valid pointed configuration structure (`IsPointed`). -/
theorem isPointed_infPipelinePointed : infPipelinePointed.IsPointed := by
  have hfin : ({((0 : Fin 3), (0 : ℕ)), (1, 0)} : Set (Fin 3 × ℕ)).Finite :=
    (Set.finite_singleton ((1 : Fin 3), (0 : ℕ))).insert (0, 0)
  rw [PointedConfigurationStructure.isPointed_iff, infPipelinePointed_base, infPipelinePointed_ref]
  refine ⟨isStable_infPipelineConf.isRooted, ?_, hfin⟩
  rw [mem_infPipelineConf_iff, EventStructure.mem_configs_iff]
  refine ⟨⟨fun a ha b hb hc => ?_, fun a b hb hab => ?_⟩, hfin⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hc
  · rcases hb with rfl | rfl
    · rcases (infPipelineES_causes_iff a (0, 0)).mp hab with ⟨hi, hm⟩
      exact Or.inl (Prod.ext hi (by omega))
    · rcases (infPipelineES_causes_iff a (1, 0)).mp hab with ⟨hi, hm⟩
      exact Or.inr (Prod.ext hi (by omega))

/-- Overlapping finite transition configuration `x = {(0, 0), (0, 1)}` on `infPipelineConf`, which
backtracks on `(0, 0) ∈ ref`, advances `(0, 1) ∉ ref`, and leaves `(1, 0) ∈ ref` untouched. -/
def infPipelineStep : Set (Fin 3 × ℕ) := {(0, 0), (0, 1)}

theorem infPipelineStep_def : infPipelineStep = ({(0, 0), (0, 1)} : Set (Fin 3 × ℕ)) := rfl

theorem finite_infPipelineStep : infPipelineStep.Finite :=
  (Set.finite_singleton ((0 : Fin 3), (1 : ℕ))).insert (0, 0)

theorem infPipelineStep_mem : infPipelineStep ∈ infPipelineConf := by
  rw [infPipelineStep_def, mem_infPipelineConf_iff, EventStructure.mem_configs_iff]
  refine ⟨⟨fun a ha b hb hc => ?_, fun a b hb hab => ?_⟩, finite_infPipelineStep⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hc
  · rcases hb with rfl | rfl
    · rcases (infPipelineES_causes_iff a (0, 0)).mp hab with ⟨hi, hm⟩
      exact Or.inl (Prod.ext hi (by omega))
    · rcases (infPipelineES_causes_iff a (0, 1)).mp hab with ⟨hi, hm⟩
      have h01 : a.2 = 0 ∨ a.2 = 1 := by omega
      rcases h01 with h0 | h1
      · exact Or.inl (Prod.ext hi h0)
      · exact Or.inr (Prod.ext hi h1)

/-- Comprehensive joint intended-domain adequacy theorem on `(infPipelinePointed, infPipelineStep)`:
simultaneously establishes on a single countably infinite domain-stable pointed system and a single
overlapping transition that
(1) the symmetric residual remains domain-stable with infinite active event support,
(2) all six causal-transformation premises and conclusions of symmetric residuation are inhabited
    by explicit distinct complete primes,
(3) `esOfConf` of the symmetric residual is isomorphic to `switch` of `esOfConf`, and
(4) `polarizedSwitch` is polarized-isomorphic to `polarizedESOfPointed` of
    `pointedSymmResiduation`, exhibiting both negative-to-positive backtracking on `(0, 0)` and
    positive-to-negative forward execution on `(0, 1)`. -/
theorem infPipeline_joint_adequacy :
    (Countable (Fin 3 × ℕ) ∧ ⋃₀ infPipelinePointed.base.configs = Set.univ) ∧
    (symmResiduation infPipelineStep infPipelinePointed.base).IsDomainStable ∧
    (infPipelineConf.Orthogonal (infPipelinePrime (0, 0)).1.1 (infPipelinePrime (1, 0)).1.1 ∧
      ((infPipelinePrime (0, 0)).1.1 ⊆ (infPipelinePrime (0, 1)).1.1 ∧
        (infPipelinePrime (0, 1)).1.1 ⊆ infPipelineStep ∧
        infPipelinePrime (0, 0) ≠ infPipelinePrime (0, 1)) ∧
      ((infPipelinePrime (0, 2)).1.1 ⊆ (infPipelinePrime (0, 3)).1.1 ∧
        ¬ (infPipelinePrime (0, 2)).1.1 ⊆ infPipelineStep ∧
        ¬ (infPipelinePrime (0, 3)).1.1 ⊆ infPipelineStep ∧
        infPipelinePrime (0, 2) ≠ infPipelinePrime (0, 3)) ∧
      ((infPipelinePrime (0, 1)).1.1 ⊆ (infPipelinePrime (0, 2)).1.1 ∧
        (infPipelinePrime (0, 1)).1.1 ⊆ infPipelineStep ∧
        ¬ (infPipelinePrime (0, 2)).1.1 ⊆ infPipelineStep ∧
        infPipelinePrime (0, 1) ≠ infPipelinePrime (0, 2)) ∧
      (¬ infPipelineConf.Compatible (infPipelinePrime (0, 1)).1.1 (infPipelinePrime (1, 1)).1.1 ∧
        (infPipelinePrime (0, 1)).1.1 ⊆ infPipelineStep) ∧
      (¬ infPipelineConf.Compatible (infPipelinePrime (1, 1)).1.1 (infPipelinePrime (2, 1)).1.1 ∧
        ¬ (infPipelinePrime (1, 1)).1.1 ⊆ infPipelineStep ∧
        ¬ (infPipelinePrime (2, 1)).1.1 ⊆ infPipelineStep)) ∧
    EventStructureIsomorphic
      (esOfConf (symmResiduation infPipelineStep infPipelinePointed.base))
      (switch (primeBelow ⟨infPipelineStep, infPipelineStep_mem⟩)
        (esOfConf infPipelinePointed.base)) ∧
    PolarizedIsomorphic
      (polarizedSwitch (primeBelow ⟨infPipelineStep, infPipelineStep_mem⟩)
        (polarizedESOfPointed infPipelinePointed))
      (polarizedESOfPointed (pointedSymmResiduation infPipelineStep infPipelinePointed)) ∧
    ((polarizedESOfPointed infPipelinePointed).polarity (infPipelinePrime (0, 0)) = -1 ∧
      (polarizedESOfPointed (pointedSymmResiduation infPipelineStep infPipelinePointed)).polarity
        (resMapEquiv isDomainStable_infPipelineConf infPipelineStep_mem finite_infPipelineStep
          (infPipelinePrime (0, 0))) = 1 ∧
      (polarizedESOfPointed infPipelinePointed).polarity (infPipelinePrime (0, 1)) = 1 ∧
      (polarizedESOfPointed (pointedSymmResiduation infPipelineStep infPipelinePointed)).polarity
        (resMapEquiv isDomainStable_infPipelineConf infPipelineStep_mem finite_infPipelineStep
          (infPipelinePrime (0, 1))) = -1) := by
  have hsub_step : ∀ e : Fin 3 × ℕ,
      (infPipelinePrime e).1.1 ⊆ infPipelineStep ↔ e ∈ infPipelineStep := fun e =>
    (prime_subset_iff_primeDeriv_mem isDomainStable_infPipelineConf
      (infPipelinePrime e) infPipelineStep_mem).trans (by rw [primeDeriv_infPipelinePrime])
  have hsub_ref : ∀ e : Fin 3 × ℕ,
      (infPipelinePrime e).1.1 ⊆ infPipelinePointed.ref ↔ e ∈ infPipelinePointed.ref := fun e =>
    (prime_subset_iff_primeDeriv_mem isDomainStable_infPipelineConf
      (infPipelinePrime e) isPointed_infPipelinePointed.2.1).trans
      (by rw [primeDeriv_infPipelinePrime])
  have hne_prime : ∀ u v : Fin 3 × ℕ, u ≠ v → infPipelinePrime u ≠ infPipelinePrime v :=
    fun u v huv heq => huv (by
      have := congrArg (primeDeriv isDomainStable_infPipelineConf) heq
      rwa [primeDeriv_infPipelinePrime, primeDeriv_infPipelinePrime] at this)
  refine ⟨⟨inferInstance, sUnion_infPipelineConf⟩,
    isDomainStable_infPipelineConf.symmResiduation infPipelineStep_mem finite_infPipelineStep,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    esOfConf_symmResiduation_isomorphic isDomainStable_infPipelineConf
      infPipelineStep_mem finite_infPipelineStep,
    polarizedIsomorphic_polarizedSwitch isDomainStable_infPipelineConf
      isPointed_infPipelinePointed infPipelineStep_mem finite_infPipelineStep,
    ?_⟩
  · rw [ConfigurationStructure.orthogonal_iff, compatible_infPipelinePrime_iff,
      infPipelinePrime_subset_iff, infPipelinePrime_subset_iff]
    simp
  · rw [infPipelinePrime_subset_iff, hsub_step]
    exact ⟨by simp, by simp [infPipelineStep_def], hne_prime _ _ (by decide)⟩
  · rw [infPipelinePrime_subset_iff, hsub_step, hsub_step]
    exact ⟨by simp, by simp [infPipelineStep_def],
      by simp [infPipelineStep_def], hne_prime _ _ (by decide)⟩
  · rw [infPipelinePrime_subset_iff, hsub_step, hsub_step]
    exact ⟨by simp, by simp [infPipelineStep_def],
      by simp [infPipelineStep_def], hne_prime _ _ (by decide)⟩
  · rw [compatible_infPipelinePrime_iff, hsub_step]
    exact ⟨by simp, by simp [infPipelineStep_def]⟩
  · rw [compatible_infPipelinePrime_iff, hsub_step, hsub_step]
    exact ⟨by simp, by simp [infPipelineStep_def], by simp [infPipelineStep_def]⟩
  · have hpol := ((isPolarizedIso_def _ _ _).mp
      (isPolarizedIso_resMapEquiv isDomainStable_infPipelineConf
        isPointed_infPipelinePointed.2.1 infPipelineStep_mem finite_infPipelineStep)).2
    have hp00_ref : (infPipelinePrime (0, 0)).1.1 ⊆ infPipelinePointed.ref := by
      rw [hsub_ref, infPipelinePointed_ref]; simp
    have hp01_nref : ¬ (infPipelinePrime (0, 1)).1.1 ⊆ infPipelinePointed.ref := by
      rw [hsub_ref, infPipelinePointed_ref]; simp
    have hp00_X : infPipelinePrime (0, 0) ∈
        primeBelow (⟨infPipelineStep, infPipelineStep_mem⟩ : infPipelineConf.configs) := by
      rw [mem_primeBelow_iff]; change (infPipelinePrime (0, 0)).1.1 ⊆ infPipelineStep
      rw [hsub_step, infPipelineStep_def]; simp
    have hp01_X : infPipelinePrime (0, 1) ∈
        primeBelow (⟨infPipelineStep, infPipelineStep_mem⟩ : infPipelineConf.configs) := by
      rw [mem_primeBelow_iff]; change (infPipelinePrime (0, 1)).1.1 ⊆ infPipelineStep
      rw [hsub_step, infPipelineStep_def]; simp
    refine ⟨polarizedESOfPointed_polarity_of_subset hp00_ref, ?_,
      polarizedESOfPointed_polarity_of_not_subset hp01_nref, ?_⟩
    · exact (hpol (infPipelinePrime (0, 0))).symm.trans
        ((polarizedSwitch_polarity_of_mem
          (polarizedESOfPointed infPipelinePointed) hp00_X).trans
          ((congrArg Neg.neg (polarizedESOfPointed_polarity_of_subset
            (P := infPipelinePointed) (p := infPipelinePrime (0, 0)) hp00_ref)).trans rfl))
    · exact (hpol (infPipelinePrime (0, 1))).symm.trans
        ((polarizedSwitch_polarity_of_mem
          (polarizedESOfPointed infPipelinePointed) hp01_X).trans
          (congrArg Neg.neg (polarizedESOfPointed_polarity_of_not_subset
            (P := infPipelinePointed) (p := infPipelinePrime (0, 1)) hp01_nref)))

end InfinitePipelineShowcase

end Papers.arxiv_2510_06585
