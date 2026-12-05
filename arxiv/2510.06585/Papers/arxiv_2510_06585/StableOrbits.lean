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

public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2510_06585.ConfigurationStructures
public import Papers.arxiv_2510_06585.EventStructures

import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset

/-!
# Stable Orbits, Winskel Equivalence, and Polarized Event Structures

Stable and domain-stable configuration structures, Winskel's equivalence between prime event
structures, prime algebraic domains, and stable configuration structures, preservation of stability
under symmetric residuation along finite configurations, and the polarized Winskel construction from
Clément Aubert and Jean Krivine, *Reversible Computations are Computations*, arXiv:2510.06585
(ENTICS, Vol. 5, Proc. MFPS XLI, 2025), under standard Lean axioms.

## Main declarations

* `ConfigurationStructure.IsStable`, `ConfigurationStructure.IsDomainStable`,
  `ConfigurationStructure.sUnion_mem_of_finite_pairwise_compatible`: stability and domain-stability
  axioms and finite pairwise-compatible union closure.
* `configOfES`, `finConfigOfES`, `isConnected_configOfES_iff`, `isStable_finConfigOfES`, `figEsCs`:
  configuration structures of prime event structures and worked three-event benchmark.
* `esOfConf`, `ConfigurationStructure.IsDomainStable.isPrimeAlgebraicDomain`,
  `esOfConf_configOfES_isomorphic`, `esOfConfConfigsOrderIso`: Winskel's domain theorem and
  bidirectional Winskel equivalence.
* `ConfigurationStructure.IsStable.symmResiduation`,
  `ConfigurationStructure.IsDomainStable.symmResiduation`, `polarizedESOfPointed`,
  `isPolarizedEventStructure_polarizedESOfPointed`: stable orbits and polarized Winskel functor.

## Source correspondence

* `\label{sec:stable-orbit}`, `\label{def:stable}`: `ConfigurationStructure.IsStable`,
  `ConfigurationStructure.IsDomainStable`, `not_isTernaryCoherent_exConf0`,
  `not_isInterClosed_exConf1`, `not_isBoundedUnionClosed_exConf2`,
  `isPrimeAlgebraicPoset_exConf0_and_not_coherent`, `not_isPrimeAlgebraicPoset_exConf1`,
  `not_isPrimeAlgebraicPoset_exConf2`, `not_isPrimeAlgebraicPoset_exConf3`.
* `\label{thm:ConfOfES}`, `\label{fig:es-cs}` (`figures/es-cs.tex`): `configOfES`, `finConfigOfES`,
  `isConnected_configOfES_iff`, `isStable_finConfigOfES`, `figEsCs`, `configOfES_figEsCs`.
* Winskel's domain theorem and `\label{thm:ESofConf}`:
  `ConfigurationStructure.IsDomainStable.isPrimeAlgebraicDomain`, `esOfConf`,
  `esOfConf_configOfES_isomorphic`, `esOfConfConfigsOrderIso`.
* `\label{thm:stable}`, `\label{prop:polarized-winksel}`:
  `ConfigurationStructure.IsStable.symmResiduation`,
  `ConfigurationStructure.IsDomainStable.symmResiduation`, `polarizedESOfPointed`,
  `isPolarizedEventStructure_polarizedESOfPointed`.

## Formalization Notes

Self-contained countable discrepancy witnesses in `arXiv:2510.06585` (see
`README.md#formalization-notes`):
1. `\label{thm:ConfOfES}`: `natChainES`, `not_isConnected_configOfES_natChainES`.
2. Winskel's domain theorem for `\label{def:stable}`: `natFinChainsConf`,
   `not_isCoherentPoset_natFinChainsConf`, `natTailsConf`, `not_isFinitaryPoset_natTailsConf`.
-/

@[expose] public section

open scoped symmDiff

namespace Papers.arxiv_2510_06585

/-! ### Stability and domain-stability predicates on configuration structures -/

namespace ConfigurationStructure

variable {E : Type*}

/-- Connectedness: every nonempty configuration in `C` remains in `C` after removing one event. -/
def IsConnected (C : ConfigurationStructure E) : Prop := ∀ x ∈ C, x ≠ ∅ → ∃ a ∈ x, x \ {a} ∈ C
theorem isConnected_def {C : ConfigurationStructure E} :
    C.IsConnected = ∀ x ∈ C, x ≠ ∅ → ∃ a ∈ x, x \ {a} ∈ C := rfl
@[simp, grind =] theorem isConnected_iff {C : ConfigurationStructure E} :
    C.IsConnected ↔ ∀ x ∈ C, x ≠ ∅ → ∃ a ∈ x, x \ {a} ∈ C := Iff.rfl

/-- Bounded binary union closure: `x ∪ y ∈ C` whenever `x, y, z ∈ C` satisfy `x ∪ y ⊆ z`. -/
def IsBoundedUnionClosed (C : ConfigurationStructure E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ∪ y ⊆ z → x ∪ y ∈ C
theorem isBoundedUnionClosed_def {C : ConfigurationStructure E} :
    C.IsBoundedUnionClosed = ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ∪ y ⊆ z → x ∪ y ∈ C := rfl
@[simp, grind =] theorem isBoundedUnionClosed_iff {C : ConfigurationStructure E} :
    C.IsBoundedUnionClosed ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ∪ y ⊆ z → x ∪ y ∈ C := Iff.rfl

/-- Under bounded union closure, compatible configurations in `C` have their union in `C`. -/
theorem IsBoundedUnionClosed.union_mem_of_compatible {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) {x y : Set E} (hx : x ∈ C) (hy : y ∈ C)
    (hcomp : C.Compatible x y) : x ∪ y ∈ C :=
  let ⟨z, hzC, hxz, hyz⟩ := hcomp.exists_mem_superset
  hbdd x hx y hy z hzC (Set.union_subset hxz hyz)

theorem IsBoundedUnionClosed.compatible_iff_union_mem {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) {x y : Set E} (hx : x ∈ C) (hy : y ∈ C) :
    C.Compatible x y ↔ x ∪ y ∈ C :=
  ⟨hbdd.union_mem_of_compatible hx hy, compatible_of_union_mem⟩

/-- Binary intersection closure: `x ∩ y ∈ C` for all `x, y ∈ C`. -/
def IsInterClosed (C : ConfigurationStructure E) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ∩ y ∈ C
theorem isInterClosed_def {C : ConfigurationStructure E} :
    C.IsInterClosed = ∀ x ∈ C, ∀ y ∈ C, x ∩ y ∈ C := rfl
@[simp, grind =] theorem isInterClosed_iff {C : ConfigurationStructure E} :
    C.IsInterClosed ↔ ∀ x ∈ C, ∀ y ∈ C, x ∩ y ∈ C := Iff.rfl

/-- Ternary coherence: any three configurations in `C` whose pairwise unions are bounded in `C`
have their ternary union in `C`. -/
def IsTernaryCoherent (C : ConfigurationStructure E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
    (∃ z' ∈ C, x ∪ y ⊆ z') → (∃ z'' ∈ C, y ∪ z ⊆ z'') → (∃ z''' ∈ C, x ∪ z ⊆ z''') →
      x ∪ y ∪ z ∈ C
theorem isTernaryCoherent_def {C : ConfigurationStructure E} :
    C.IsTernaryCoherent = ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      (∃ z' ∈ C, x ∪ y ⊆ z') → (∃ z'' ∈ C, y ∪ z ⊆ z'') → (∃ z''' ∈ C, x ∪ z ⊆ z''') →
        x ∪ y ∪ z ∈ C := rfl
@[simp, grind =] theorem isTernaryCoherent_iff {C : ConfigurationStructure E} :
    C.IsTernaryCoherent ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
      (∃ z' ∈ C, x ∪ y ⊆ z') → (∃ z'' ∈ C, y ∪ z ⊆ z'') → (∃ z''' ∈ C, x ∪ z ⊆ z''') →
        x ∪ y ∪ z ∈ C := Iff.rfl

/-- Rootedness together with ternary coherence implies bounded binary union closure. -/
theorem IsTernaryCoherent.isBoundedUnionClosed {C : ConfigurationStructure E}
    (hroot : C.IsRooted) (hcoh : C.IsTernaryCoherent) : C.IsBoundedUnionClosed :=
  fun x hx y hy z hz hxyz => by
    simpa using hcoh x hx y hy ∅ hroot ⟨z, hz, hxyz⟩ ⟨y, hy, by simp⟩ ⟨x, hx, by simp⟩

/-- Stability of a configuration structure: rooted, connected, closed under bounded binary unions,
closed under binary intersections, and ternary coherent. -/
def IsStable (C : ConfigurationStructure E) : Prop :=
  C.IsRooted ∧ C.IsConnected ∧ C.IsBoundedUnionClosed ∧ C.IsInterClosed ∧ C.IsTernaryCoherent
theorem isStable_def {C : ConfigurationStructure E} :
    C.IsStable = (C.IsRooted ∧ C.IsConnected ∧ C.IsBoundedUnionClosed ∧
      C.IsInterClosed ∧ C.IsTernaryCoherent) := rfl
theorem isStable_iff {C : ConfigurationStructure E} :
    C.IsStable ↔ C.IsRooted ∧ C.IsConnected ∧ C.IsBoundedUnionClosed ∧
      C.IsInterClosed ∧ C.IsTernaryCoherent := Iff.rfl

theorem IsStable.isRooted {C : ConfigurationStructure E} (h : C.IsStable) : C.IsRooted := h.1
theorem IsStable.isConnected {C : ConfigurationStructure E} (h : C.IsStable) :
    C.IsConnected := h.2.1
theorem IsStable.isBoundedUnionClosed {C : ConfigurationStructure E} (h : C.IsStable) :
    C.IsBoundedUnionClosed := h.2.2.1
theorem IsStable.isInterClosed {C : ConfigurationStructure E} (h : C.IsStable) :
    C.IsInterClosed := h.2.2.2.1
theorem IsStable.isTernaryCoherent {C : ConfigurationStructure E} (h : C.IsStable) :
    C.IsTernaryCoherent := h.2.2.2.2

/-- Finitary event support: every event in any configuration belongs to a finite subconfiguration
in `C`. -/
def IsFinitaryConfig (C : ConfigurationStructure E) : Prop :=
  ∀ x ∈ C, ∀ a ∈ x, ∃ y ∈ C, y.Finite ∧ a ∈ y ∧ y ⊆ x
theorem isFinitaryConfig_def {C : ConfigurationStructure E} :
    C.IsFinitaryConfig = ∀ x ∈ C, ∀ a ∈ x, ∃ y ∈ C, y.Finite ∧ a ∈ y ∧ y ⊆ x := rfl
theorem isFinitaryConfig_iff {C : ConfigurationStructure E} :
    C.IsFinitaryConfig ↔ ∀ x ∈ C, ∀ a ∈ x, ∃ y ∈ C, y.Finite ∧ a ∈ y ∧ y ⊆ x := Iff.rfl

/-- Closure under unions of arbitrary pairwise-compatible configuration families. -/
def IsPairwiseUnionClosed (C : ConfigurationStructure E) : Prop :=
  ∀ Y : Set (Set E), Y ⊆ C.configs → (∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) → ⋃₀ Y ∈ C
theorem isPairwiseUnionClosed_def {C : ConfigurationStructure E} :
    C.IsPairwiseUnionClosed =
      ∀ Y : Set (Set E), Y ⊆ C.configs → (∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) → ⋃₀ Y ∈ C := rfl
theorem isPairwiseUnionClosed_iff {C : ConfigurationStructure E} :
    C.IsPairwiseUnionClosed ↔
      ∀ Y : Set (Set E), Y ⊆ C.configs → (∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) → ⋃₀ Y ∈ C := Iff.rfl

/-- Domain stability combines literal stability with finitary event support and closure under
arbitrary pairwise-compatible unions. -/
def IsDomainStable (C : ConfigurationStructure E) : Prop :=
  C.IsStable ∧ C.IsFinitaryConfig ∧ C.IsPairwiseUnionClosed
theorem isDomainStable_def {C : ConfigurationStructure E} :
    C.IsDomainStable = (C.IsStable ∧ C.IsFinitaryConfig ∧ C.IsPairwiseUnionClosed) := rfl
theorem isDomainStable_iff {C : ConfigurationStructure E} :
    C.IsDomainStable ↔ C.IsStable ∧ C.IsFinitaryConfig ∧ C.IsPairwiseUnionClosed := Iff.rfl

theorem IsDomainStable.isStable {C : ConfigurationStructure E} (h : C.IsDomainStable) :
    C.IsStable := h.1
theorem IsDomainStable.isFinitaryConfig {C : ConfigurationStructure E} (h : C.IsDomainStable) :
    C.IsFinitaryConfig := h.2.1
theorem IsDomainStable.isPairwiseUnionClosed {C : ConfigurationStructure E} (h : C.IsDomainStable) :
    C.IsPairwiseUnionClosed := h.2.2

/-- In any rooted, ternary-coherent configuration structure, every finite family of pairwise
compatible configurations has its union in `C`. -/
theorem sUnion_mem_of_finite_pairwise_compatible {C : ConfigurationStructure E}
    (hroot : C.IsRooted) (hcoh : C.IsTernaryCoherent) {Y : Set (Set E)} (hYfin : Y.Finite)
    (hYC : Y ⊆ C.configs) (hcomp : ∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) : ⋃₀ Y ∈ C := by
  suffices h : ∀ n : ℕ, ∀ Y : Set (Set E), Y.Finite → Y.ncard = n → Y ⊆ C.configs →
      (∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) → ⋃₀ Y ∈ C from h Y.ncard Y hYfin rfl hYC hcomp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hYfin hn hYC hcomp
    rcases Y.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa using hroot
    · by_cases hsing : ∀ b ∈ Y, b = a
      · have hYeq : Y = {a} := Set.ext fun b =>
          ⟨fun hb => Set.mem_singleton_iff.mpr (hsing b hb),
           fun hb => Set.mem_singleton_iff.mp hb ▸ ha⟩
        rw [hYeq, Set.sUnion_singleton]; exact hYC ha
      · push Not at hsing; rcases hsing with ⟨b, hb, hba⟩
        have sub_ih : ∀ S : Set (Set E), S ⊆ Y → (∃ w ∈ Y, w ∉ S) → ⋃₀ S ∈ C :=
          fun S hS ⟨w, hw, hnS⟩ =>
            ih _ (hn ▸ Set.ncard_lt_ncard ⟨hS, fun h => hnS (h hw)⟩ hYfin) S (hYfin.subset hS) rfl
              (hS.trans hYC) fun x hx y hy => hcomp x (hS hx) y (hS hy)
        have hzC := sub_ih (Y \ {a, b}) Set.sdiff_subset ⟨a, ha, fun h => h.2 (by simp)⟩
        have hz''C := sub_ih (Y \ {a}) Set.sdiff_subset ⟨a, ha, fun h => h.2 rfl⟩
        have hz'''C := sub_ih (Y \ {b}) Set.sdiff_subset ⟨b, hb, fun h => h.2 rfl⟩
        rcases (hcomp a ha b hb).exists_mem_superset with ⟨z', hz'C, haz', hbz'⟩
        have hb_sub : b ∪ ⋃₀ (Y \ {a, b}) ⊆ ⋃₀ (Y \ {a}) :=
          Set.union_subset (Set.subset_sUnion_of_mem ⟨hb, hba⟩)
            (Set.sUnion_mono fun _ hw => ⟨hw.1, fun h => hw.2 (Or.inl h)⟩)
        have ha_sub : a ∪ ⋃₀ (Y \ {a, b}) ⊆ ⋃₀ (Y \ {b}) :=
          Set.union_subset (Set.subset_sUnion_of_mem ⟨ha, Ne.symm hba⟩) (Set.sUnion_mono fun _ hw =>
            ⟨hw.1, fun h => hw.2 (Or.inr (Set.mem_singleton_iff.mpr h))⟩)
        have hunion : a ∪ b ∪ ⋃₀ (Y \ {a, b}) = ⋃₀ Y := by
          ext e; simp only [Set.mem_union, Set.mem_sUnion, Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          refine ⟨?_, fun ⟨w, hwY, hew⟩ => ?_⟩
          · rintro ((hea | heb) | ⟨w, ⟨hwY, _⟩, hew⟩)
            exacts [⟨a, ha, hea⟩, ⟨b, hb, heb⟩, ⟨w, hwY, hew⟩]
          · by_cases hwa : w = a
            · exact Or.inl (Or.inl (hwa ▸ hew))
            · by_cases hwb : w = b
              · exact Or.inl (Or.inr (hwb ▸ hew))
              · exact Or.inr ⟨w, ⟨hwY, by simp [hwa, hwb]⟩, hew⟩
        rw [← hunion]
        exact hcoh a (hYC ha) b (hYC hb) _ hzC
          ⟨z', hz'C, Set.union_subset haz' hbz'⟩ ⟨_, hz''C, hb_sub⟩ ⟨_, hz'''C, ha_sub⟩

theorem IsStable.sUnion_mem_of_finite_pairwise_compatible {C : ConfigurationStructure E}
    (hC : C.IsStable) {Y : Set (Set E)} (hYfin : Y.Finite) (hYC : Y ⊆ C.configs)
    (hcomp : ∀ x ∈ Y, ∀ y ∈ Y, C.Compatible x y) : ⋃₀ Y ∈ C :=
  ConfigurationStructure.sUnion_mem_of_finite_pairwise_compatible
    hC.isRooted hC.isTernaryCoherent hYfin hYC hcomp

/-- Over a finite event alphabet `E`, every configuration structure is automatically finitary. -/
theorem isFinitaryConfig_of_finite [Finite E] (C : ConfigurationStructure E) :
    C.IsFinitaryConfig := fun x hx a ha => ⟨x, hx, Set.toFinite x, (ha : a ∈ x), Set.Subset.rfl⟩

/-- Over a finite event alphabet `E`, literal stability implies full domain stability. -/
theorem IsStable.isDomainStable [Finite E] {C : ConfigurationStructure E} (hC : C.IsStable) :
    C.IsDomainStable :=
  ⟨hC, isFinitaryConfig_of_finite C,
    fun Y hYC hcomp => hC.sUnion_mem_of_finite_pairwise_compatible (Set.toFinite Y) hYC hcomp⟩

/-- Over a finite event alphabet `E`, domain stability and literal stability coincide. -/
@[simp] theorem isDomainStable_iff_isStable [Finite E] {C : ConfigurationStructure E} :
    C.IsDomainStable ↔ C.IsStable := ⟨IsDomainStable.isStable, IsStable.isDomainStable⟩

end ConfigurationStructure

/-! ### Negative stability and prime-algebraicity benchmarks on `exConf0`–`exConf3` -/

private theorem mem_threeEvent_ext {s t : Set ThreeEvent} :
    s = t ↔ (.a ∈ s ↔ .a ∈ t) ∧ (.b ∈ s ↔ .b ∈ t) ∧ (.c ∈ s ↔ .c ∈ t) := by
  refine ⟨by rintro rfl; simp, fun ⟨ha, hb, hc⟩ => ?_⟩
  ext e; cases e; exacts [ha, hb, hc]

private theorem mem_exConf0_iff {s : Set ThreeEvent} :
    s ∈ exConf0.configs ↔
      s ∈ ({∅, {.a}, {.b}, {.c}, {.a, .b}, {.b, .c}, {.a, .c}} : Set (Set ThreeEvent)) := Iff.rfl

private theorem mem_exConf1_iff {s : Set ThreeEvent} :
    s ∈ exConf1.configs ↔
      s ∈ ({∅, {.a}, {.b}, {.a, .b}, {.a, .c}, {.b, .c}, {.a, .b, .c}} : Set (Set ThreeEvent)) :=
  Iff.rfl

private theorem mem_exConf2_iff {s : Set ThreeEvent} :
    s ∈ exConf2.configs ↔
      s ∈ ({∅, {.a}, {.b}, {.c}, {.a, .c}, {.b, .c}, {.a, .b, .c}} : Set (Set ThreeEvent)) :=
  Iff.rfl

private theorem mem_exConf3_iff {s : Set ThreeEvent} :
    s ∈ exConf3.configs ↔
      s ∈ ({∅, {.a}, {.b}, {.c}, {.a, .b}, {.b, .c}, {.a, .b, .c}} : Set (Set ThreeEvent)) :=
  Iff.rfl

private theorem isPairwiseConsistent_pair_of_isLUB {P : Type*} [PartialOrder P] {u v s : P}
    (hs : IsLUB ({u, v} : Set P) s) : IsPairwiseConsistent ({u, v} : Set P) := by
  rw [isPairwiseConsistent_def]
  intro x hx y hy
  have hpair : ∀ a : P, ({a, a} : Set P) = {a} := Set.pair_eq_singleton
  rcases Set.mem_insert_iff.mp hx with hxu | hxv <;>
    rcases Set.mem_insert_iff.mp hy with hyu | hyv
  · rw [hxu, hyu, hpair]; exact isConsistentSet_singleton u
  · rw [hxu, Set.mem_singleton_iff.mp hyv, isConsistentSet_def]; exact ⟨s, hs⟩
  · rw [Set.mem_singleton_iff.mp hxv, hyu]
    exact (isConsistentSet_pair_comm u v).mp ((isConsistentSet_def _).mpr ⟨s, hs⟩)
  · rw [Set.mem_singleton_iff.mp hxv, Set.mem_singleton_iff.mp hyv, hpair]
    exact isConsistentSet_singleton v

/-- `exConf0` fails ternary coherence because `{a}`, `{b}`, and `{c}` are pairwise bounded in
`exConf0`, yet `{a, b, c} ∉ exConf0`. -/
theorem not_isTernaryCoherent_exConf0 : ¬ exConf0.IsTernaryCoherent := by
  intro hcoh
  have habc := hcoh {.a} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp)
    {.b} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp)
    {.c} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp)
    ⟨{.a, .b}, by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp,
      by intro e he; rcases he with rfl | rfl <;> simp⟩
    ⟨{.b, .c}, by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp,
      by intro e he; rcases he with rfl | rfl <;> simp⟩
    ⟨{.a, .c}, by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff]; simp,
      by intro e he; rcases he with rfl | rfl <;> simp⟩
  rw [← ConfigurationStructure.mem_configs_iff, mem_exConf0_iff] at habc
  simp [mem_threeEvent_ext] at habc

theorem not_isStable_exConf0 : ¬ exConf0.IsStable :=
  fun h => not_isTernaryCoherent_exConf0 h.isTernaryCoherent

/-- `exConf1` fails binary intersection closure because `{a, c} ∩ {b, c} = {c} ∉ exConf1`. -/
theorem not_isInterClosed_exConf1 : ¬ exConf1.IsInterClosed := by
  intro hinter
  have hc := hinter {.a, .c}
    (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf1_iff]; simp)
    {.b, .c} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf1_iff]; simp)
  have heq : ({.a, .c} ∩ {.b, .c} : Set ThreeEvent) = {.c} := by ext e; cases e <;> simp
  rw [heq, ← ConfigurationStructure.mem_configs_iff, mem_exConf1_iff] at hc
  simp [mem_threeEvent_ext] at hc

theorem not_isStable_exConf1 : ¬ exConf1.IsStable :=
  fun h => not_isInterClosed_exConf1 h.isInterClosed

/-- `exConf2` fails bounded binary union closure because `{a} ∪ {b} ⊆ {a, b, c}` yet
`{a, b} ∉ exConf2`. -/
theorem not_isBoundedUnionClosed_exConf2 : ¬ exConf2.IsBoundedUnionClosed := by
  intro hbdd
  have hab := hbdd {.a} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf2_iff]; simp)
    {.b} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf2_iff]; simp)
    {.a, .b, .c} (by rw [← ConfigurationStructure.mem_configs_iff, mem_exConf2_iff]; simp)
    (by intro e he; rcases he with rfl | rfl <;> simp)
  rw [← ConfigurationStructure.mem_configs_iff, mem_exConf2_iff] at hab
  simp [mem_threeEvent_ext] at hab

theorem not_isStable_exConf2 : ¬ exConf2.IsStable :=
  fun h => not_isBoundedUnionClosed_exConf2 h.isBoundedUnionClosed

private theorem sdiff_singleton_mem_exConf0 {x : Set ThreeEvent} (hx : x ∈ exConf0.configs)
    (e : ThreeEvent) : x \ {e} ∈ exConf0.configs := by
  rw [mem_exConf0_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases e <;> simp [mem_threeEvent_ext]

private theorem singleton_mem_exConf0 (e : ThreeEvent) : ({e} : Set ThreeEvent) ∈ exConf0.configs :=
  by cases e <;> (rw [mem_exConf0_iff]; simp)

private theorem isCompletePrime_singleton_exConf0 (e : ThreeEvent) :
    IsCompletePrime (⟨{e}, singleton_mem_exConf0 e⟩ : exConf0.configs) := by
  rw [isCompletePrime_def]
  intro Y _ s hs hes
  have hes' : e ∈ s.1 := hes (Set.mem_singleton e)
  by_contra hnone; push Not at hnone
  have hub : ⟨s.1 \ {e}, sdiff_singleton_mem_exConf0 s.2 e⟩ ∈ upperBounds Y := fun y hy z hzy =>
    ⟨hs.1 hy hzy, fun hze => hnone y hy fun _ hw => Set.mem_singleton_iff.mp hw ▸ hze ▸ hzy⟩
  exact (hs.2 hub hes').2 (Set.mem_singleton e)

/-- In the orbit of `exConf0`, `exConf0.configs` is prime algebraic yet fails coherence. -/
theorem isPrimeAlgebraicPoset_exConf0_and_not_coherent :
    IsPrimeAlgebraicPoset exConf0.configs ∧ ¬ IsCoherentPoset exConf0.configs := by
  rw [isPrimeAlgebraicPoset_def, isCoherentPoset_def]
  refine ⟨fun x => ⟨fun _ hp => (mem_primeDecompSet_iff.mp hp).1, fun u hu e hex =>
    hu (mem_primeDecompSet_iff (p := ⟨{e}, singleton_mem_exConf0 e⟩).mpr
      ⟨fun _ hw => Set.mem_singleton_iff.mp hw ▸ hex, isCompletePrime_singleton_exConf0 e⟩)
      (Set.mem_singleton e)⟩, fun hcoh => ?_⟩
  let pa : exConf0.configs := ⟨{.a}, singleton_mem_exConf0 .a⟩
  let pb : exConf0.configs := ⟨{.b}, singleton_mem_exConf0 .b⟩
  let pc : exConf0.configs := ⟨{.c}, singleton_mem_exConf0 .c⟩
  have hpc : IsPairwiseConsistent ({pa, pb, pc} : Set exConf0.configs) := by
    rw [isPairwiseConsistent_def]
    have hpair : ∀ a : exConf0.configs, ({a, a} : Set exConf0.configs) = {a} :=
      Set.pair_eq_singleton
    have helper : ∀ u v : exConf0.configs, exConf0.Compatible u.1 v.1 →
        IsConsistentSet ({u, v} : Set exConf0.configs) := fun u v ⟨z, hz⟩ =>
      (isConsistentSet_def _).mpr ⟨⟨z, hz.1⟩,
        (ConfigurationStructure.isConfigLUB_image_val_iff (Y' := {u, v}) (x := ⟨z, hz.1⟩)).mp
          (by simpa [Set.image_pair] using hz)⟩
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl)
    exacts [(hpair pa).symm ▸ isConsistentSet_singleton pa, helper pa pb compatible_ab_exConf0,
      helper pa pc compatible_ac_exConf0, helper pb pa compatible_ab_exConf0.symm,
      (hpair pb).symm ▸ isConsistentSet_singleton pb, helper pb pc compatible_bc_exConf0,
      helper pc pa compatible_ac_exConf0.symm, helper pc pb compatible_bc_exConf0.symm,
      (hpair pc).symm ▸ isConsistentSet_singleton pc]
  rcases (isConsistentSet_def _).mp (hcoh {pa, pb, pc} hpc) with ⟨s, hs⟩
  have h1 := (ConfigurationStructure.isConfigLUB_image_val_iff (Y' := {pa, pb, pc}) (x := s)).mpr hs
  have himg : Subtype.val '' ({pa, pb, pc} : Set exConf0.configs) = {{.a}, {.b}, {.c}} := by
    ext w; simp [pa, pb, pc]
  exact not_exists_isConfigLUB_abc_exConf0 ⟨s.1, himg ▸ h1⟩

private theorem not_isPrimeAlgebraic_of_nonprime_bound {C : ConfigurationStructure ThreeEvent}
    (x target u v s : C.configs) (hlub : IsLUB ({u, v} : Set C.configs) s)
    (hxs : x ≤ s) (hxu : ¬ x ≤ u) (hxv : ¬ x ≤ v)
    (hstrict : ∀ p : C.configs, p ≤ x → p ≠ x → IsCompletePrime p → p ≤ target)
    (hxnot : ¬ x ≤ target) : ¬ IsPrimeAlgebraicPoset C.configs := by
  intro hpa
  have hnotp : ¬ IsCompletePrime x := fun hp => by
    rcases (isCompletePrime_def x).mp hp {u, v} (isPairwiseConsistent_pair_of_isLUB hlub) s hlub hxs
      with ⟨y, hy, hxy⟩
    exact (Set.mem_insert_iff.mp hy).elim (fun h => hxu (h ▸ hxy))
      fun h => hxv (Set.mem_singleton_iff.mp h ▸ hxy)
  refine hxnot (hpa.le_iff_primeDecompSet_subset.mpr fun p hp => ?_)
  rcases mem_primeDecompSet_iff.mp hp with ⟨hpx, hpr⟩
  exact mem_primeDecompSet_iff.mpr ⟨hstrict p hpx (fun heq => hnotp (heq ▸ hpr)) hpr, hpr⟩

/-- `exConf1.configs` is not prime algebraic because `{a, c}` is not a complete prime and every
strictly smaller configuration in `exConf1` lies below `{a}`. -/
theorem not_isPrimeAlgebraicPoset_exConf1 : ¬ IsPrimeAlgebraicPoset exConf1.configs := by
  refine not_isPrimeAlgebraic_of_nonprime_bound
    ⟨{.a, .c}, by rw [mem_exConf1_iff]; simp⟩ ⟨{.a}, by rw [mem_exConf1_iff]; simp⟩
    ⟨{.a}, by rw [mem_exConf1_iff]; simp⟩ ⟨{.b, .c}, by rw [mem_exConf1_iff]; simp⟩
    ⟨{.a, .b, .c}, by rw [mem_exConf1_iff]; simp⟩ ⟨?_, fun u hu e _ => ?_⟩
    (by intro e _; cases e <;> simp) (fun h => by have := h (Or.inr rfl); simp at this)
    (fun h => by have := h (Or.inl rfl); simp at this) (fun p hpx hne _ => ?_)
    (fun h => by have := h (Or.inr rfl); simp at this)
  · rintro y (rfl | rfl) e he <;> simp at he ⊢ <;> tauto
  · cases e with
    | a => exact hu (Set.mem_insert _ _) (Set.mem_singleton ThreeEvent.a)
    | b => exact hu (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Or.inl rfl)
    | c => exact hu (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Or.inr rfl)
  · have hnb : ThreeEvent.b ∉ p.1 := fun hb => by
      have : ThreeEvent.b ∈ ({.a, .c} : Set ThreeEvent) := hpx hb; simp at this
    rcases (mem_exConf1_iff).mp p.2 with h | h | h | h | h | h | h
    · intro e he; rw [h] at he; cases he
    · intro e he; rwa [h] at he
    · exact absurd (h ▸ rfl) hnb
    · exact absurd (h ▸ Or.inr rfl) hnb
    · exact absurd (Subtype.ext h) hne
    · exact absurd (h ▸ Or.inl rfl) hnb
    · exact absurd (h ▸ Or.inr (Or.inl rfl)) hnb

private theorem singleton_nonprime_empty_bound {C : ConfigurationStructure ThreeEvent}
    {c₀ : ThreeEvent} {hpc_mem : ({c₀} : Set ThreeEvent) ∈ C.configs}
    (h0_mem : (∅ : Set ThreeEvent) ∈ C.configs) (p : C.configs)
    (hpc : p.1 ⊆ {c₀}) (hne : p ≠ ⟨{c₀}, hpc_mem⟩)
    (hp : IsCompletePrime p) : p ≤ ⟨∅, h0_mem⟩ := by
  have hp0 : p = ⟨∅, h0_mem⟩ := Subtype.ext <| Set.eq_empty_iff_forall_notMem.mpr fun e hep =>
    hne <| Subtype.ext <| Set.Subset.antisymm hpc fun _ hd =>
      Set.mem_singleton_iff.mp hd ▸ (Set.mem_singleton_iff.mp (hpc hep) ▸ hep)
  exact absurd (hp0 ▸ hp) (not_isCompletePrime_of_forall_le (b := (⟨∅, h0_mem⟩ : C.configs))
    fun y => Set.empty_subset y.1)

/-- `exConf2.configs` is not prime algebraic because `{c}` lies below the least upper bound
`{a, b, c}` of `{a}` and `{b}` without lying below either. -/
theorem not_isPrimeAlgebraicPoset_exConf2 : ¬ IsPrimeAlgebraicPoset exConf2.configs := by
  have h0_mem : (∅ : Set ThreeEvent) ∈ exConf2.configs := by rw [mem_exConf2_iff]; simp
  refine not_isPrimeAlgebraic_of_nonprime_bound
    ⟨{.c}, by rw [mem_exConf2_iff]; simp⟩ ⟨∅, h0_mem⟩
    ⟨{.a}, by rw [mem_exConf2_iff]; simp⟩ ⟨{.b}, by rw [mem_exConf2_iff]; simp⟩
    ⟨{.a, .b, .c}, by rw [mem_exConf2_iff]; simp⟩ ⟨?_, fun u hu => ?_⟩
    (by intro e _; cases e <;> simp) (fun h => by have := h rfl; simp at this)
    (fun h => by have := h rfl; simp at this)
    (fun p hpc hne hp => singleton_nonprime_empty_bound h0_mem p hpc hne hp)
    (fun h => h (Set.mem_singleton ThreeEvent.c))
  · rintro y (rfl | rfl) e he <;> simp at he ⊢ <;> tauto
  · have hau : ThreeEvent.a ∈ u.1 := hu (Set.mem_insert _ _) rfl
    have hbu : ThreeEvent.b ∈ u.1 := hu (Set.mem_insert_of_mem _ (Set.mem_singleton _)) rfl
    rcases (mem_exConf2_iff).mp u.2 with h | h | h | h | h | h | h <;>
      [(rw [h] at hau; cases hau); (rw [h] at hbu; simp at hbu); (rw [h] at hau; simp at hau);
       (rw [h] at hau; simp at hau); (rw [h] at hbu; simp at hbu); (rw [h] at hau; simp at hau);
       (intro e he; rwa [h])]

/-- `exConf3.configs` is not prime algebraic because `{b}` lies below the least upper bound
`{a, b, c}` of `{a}` and `{c}` without lying below either. -/
theorem not_isPrimeAlgebraicPoset_exConf3 : ¬ IsPrimeAlgebraicPoset exConf3.configs := by
  have h0_mem : (∅ : Set ThreeEvent) ∈ exConf3.configs := by rw [mem_exConf3_iff]; simp
  refine not_isPrimeAlgebraic_of_nonprime_bound
    ⟨{.b}, by rw [mem_exConf3_iff]; simp⟩ ⟨∅, h0_mem⟩
    ⟨{.a}, by rw [mem_exConf3_iff]; simp⟩ ⟨{.c}, by rw [mem_exConf3_iff]; simp⟩
    ⟨{.a, .b, .c}, by rw [mem_exConf3_iff]; simp⟩ ⟨?_, fun u hu => ?_⟩
    (by intro e _; cases e <;> simp) (fun h => by have := h rfl; simp at this)
    (fun h => by have := h rfl; simp at this)
    (fun p hpb hne hp => singleton_nonprime_empty_bound h0_mem p hpb hne hp)
    (fun h => h (Set.mem_singleton ThreeEvent.b))
  · rintro y (rfl | rfl) e he <;> simp at he ⊢ <;> tauto
  · have hau : ThreeEvent.a ∈ u.1 := hu (Set.mem_insert _ _) rfl
    have hcu : ThreeEvent.c ∈ u.1 := hu (Set.mem_insert_of_mem _ (Set.mem_singleton _)) rfl
    rcases (mem_exConf3_iff).mp u.2 with h | h | h | h | h | h | h <;>
      [(rw [h] at hau; cases hau); (rw [h] at hcu; simp at hcu); (rw [h] at hau; simp at hau);
       (rw [h] at hau; simp at hau); (rw [h] at hcu; simp at hcu); (rw [h] at hau; simp at hau);
       (intro e he; rwa [h])]

/-! ### Configuration structures generated by event structures -/

/-- The configuration structure $\mathsf{C}(S) = (E, \mathrm{Conf}(S))$ of all admissible
configurations of an event structure `S`. -/
def configOfES {E : Type*} (S : EventStructure E) : ConfigurationStructure E := ⟨S.configs⟩
theorem configOfES_def {E : Type*} (S : EventStructure E) : configOfES S = ⟨S.configs⟩ := rfl
@[simp, grind =] theorem configOfES_configs {E : Type*} (S : EventStructure E) :
    (configOfES S).configs = S.configs := rfl
@[simp, grind =] theorem mem_configOfES_iff {E : Type*} {S : EventStructure E} {x : Set E} :
    x ∈ configOfES S ↔ x ∈ S.configs := Iff.rfl

/-- The configuration structure of finite admissible configurations of an event structure `S`. -/
def finConfigOfES {E : Type*} (S : EventStructure E) : ConfigurationStructure E :=
  ⟨{x ∈ S.configs | x.Finite}⟩
theorem finConfigOfES_def {E : Type*} (S : EventStructure E) :
    finConfigOfES S = ⟨{x ∈ S.configs | x.Finite}⟩ := rfl
@[simp, grind =] theorem mem_finConfigOfES_iff {E : Type*} {S : EventStructure E} {x : Set E} :
    x ∈ finConfigOfES S ↔ x ∈ S.configs ∧ x.Finite := Iff.rfl

theorem isRooted_configOfES {E : Type*} (S : EventStructure E) : (configOfES S).IsRooted :=
  S.empty_mem_configs

theorem isBoundedUnionClosed_configOfES {E : Type*} (S : EventStructure E) :
    (configOfES S).IsBoundedUnionClosed := fun x hx y hy z hz hxyz => by
  rw [mem_configOfES_iff, EventStructure.mem_configs_iff] at hx hy hz ⊢
  exact ⟨fun a ha b hb => hz.1 a (hxyz ha) b (hxyz hb),
    fun a b hb hab => hb.elim (fun h => Or.inl (hx.2 a b h hab)) (fun h => Or.inr (hy.2 a b h hab))⟩

theorem isInterClosed_configOfES {E : Type*} (S : EventStructure E) :
    (configOfES S).IsInterClosed := fun x hx y hy => by
  rw [mem_configOfES_iff, EventStructure.mem_configs_iff] at hx hy ⊢
  exact ⟨fun a ha b hb => hx.1 a ha.1 b hb.1,
    fun a b hb hab => ⟨hx.2 a b hb.1 hab, hy.2 a b hb.2 hab⟩⟩

theorem isPairwiseUnionClosed_configOfES {E : Type*} (S : EventStructure E) :
    (configOfES S).IsPairwiseUnionClosed := fun Y hYS hcomp => by
  rw [mem_configOfES_iff, EventStructure.mem_configs_iff]
  refine ⟨fun a ⟨x, hxY, hax⟩ b ⟨y, hyY, hby⟩ => ?_,
    fun a b ⟨x, hxY, hbx⟩ hab => ⟨x, hxY, ((S.mem_configs_iff x).mp (hYS hxY)).2 a b hbx hab⟩⟩
  rcases (hcomp x hxY y hyY).exists_mem_superset with ⟨z, hzC, hxz, hyz⟩
  exact ((S.mem_configs_iff z).mp hzC).1 a (hxz hax) b (hyz hby)

theorem isTernaryCoherent_configOfES {E : Type*} (S : EventStructure E) :
    (configOfES S).IsTernaryCoherent := by
  intro x hx y hy z hz ⟨z', hz'C, hxy⟩ ⟨z'', hz''C, hyz⟩ ⟨z''', hz'''C, hxz⟩
  have hbdd := isBoundedUnionClosed_configOfES S
  have hxyc := ConfigurationStructure.compatible_of_union_mem (hbdd x hx y hy z' hz'C hxy)
  have hyzc := ConfigurationStructure.compatible_of_union_mem (hbdd y hy z hz z'' hz''C hyz)
  have hxzc := ConfigurationStructure.compatible_of_union_mem (hbdd x hx z hz z''' hz'''C hxz)
  have hcomp : ∀ u ∈ ({x, y, z} : Set (Set E)), ∀ v ∈ ({x, y, z} : Set (Set E)),
      (configOfES S).Compatible u v := by
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl)
    exacts [ConfigurationStructure.compatible_refl hx, hxyc, hxzc, hxyc.symm,
      ConfigurationStructure.compatible_refl hy, hyzc, hxzc.symm, hyzc.symm,
      ConfigurationStructure.compatible_refl hz]
  have hmem := isPairwiseUnionClosed_configOfES S {x, y, z}
    (by rintro u (rfl | rfl | rfl) <;> assumption) hcomp
  rwa [show ⋃₀ ({x, y, z} : Set (Set E)) = x ∪ y ∪ z by ext; simp [or_assoc]] at hmem

/-- When every event of a prime event structure has a finite causal downset, `configOfES S`
satisfies `IsFinitaryConfig`. -/
theorem isFinitaryConfig_configOfES {E : Type*} {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) (hfin : ∀ e : E, (S.causalDownSet e).Finite) :
    (configOfES S).IsFinitaryConfig := fun x hx a hax =>
  ⟨S.causalDownSet a, hS.causalDownSet_mem_configs a, hfin a,
    (S.mem_causalDownSet_iff a a).mpr (hS.causes_refl a),
    fun b hba => ((S.mem_configs_iff x).mp hx).2 b a hax ((S.mem_causalDownSet_iff b a).mp hba)⟩

private theorem exists_causes_maximal_of_finite {E : Type*} {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) {s : Set E} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, S.Causes a b → b = a := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : Set E, s.Finite → s.ncard = n → s.Nonempty →
      ∃ a ∈ s, ∀ b ∈ s, S.Causes a b → b = a from h s.ncard s hs rfl hne
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hn ⟨e, hes⟩
    let t : Set E := {b ∈ s | S.Causes e b ∧ b ≠ e}
    rcases t.eq_empty_or_nonempty with htemp | htne
    · refine ⟨e, hes, fun b hbs heb => ?_⟩
      by_contra hbe; have hbt : b ∈ t := ⟨hbs, heb, hbe⟩; rw [htemp] at hbt; exact hbt
    · have htss : t ⊂ s := ⟨fun _ hb => hb.1, fun hsub => (hsub hes).2.2 rfl⟩
      rcases ih _ (hn ▸ Set.ncard_lt_ncard htss hs) t (hs.subset htss.1) rfl htne with ⟨a, hat, hm⟩
      exact ⟨a, hat.1, fun b hbs hab => if hbe : b = e then
        absurd (hS.causes_antisymm hat.2.1 (hbe ▸ hab)).symm hat.2.2
        else hm b ⟨hbs, hS.causes_trans hat.2.1 hab, hbe⟩ hab⟩

/-- Sharp connectedness criterion for `configOfES S`: `configOfES S` is connected if and only if
every nonempty configuration of `S` admits a causally maximal element. -/
theorem isConnected_configOfES_iff {E : Type*} {S : EventStructure E} :
    (configOfES S).IsConnected ↔
      ∀ x ∈ S.configs, x.Nonempty → ∃ a ∈ x, ∀ b ∈ x, S.Causes a b → b = a := by
  constructor
  · intro hconn x hx hxne
    rcases hconn x hx (Set.nonempty_iff_ne_empty.mp hxne) with ⟨a, hax, hrem⟩
    exact ⟨a, hax, fun b hbx hab => by
      by_contra hba
      exact (((S.mem_configs_iff _).mp hrem).2 a b ⟨hbx, hba⟩ hab).2 (Set.mem_singleton a)⟩
  · intro hmax x hx hxne
    rcases hmax x hx (Set.nonempty_iff_ne_empty.mpr hxne) with ⟨a, hax, hamax⟩
    have hxC := (S.mem_configs_iff x).mp hx
    exact ⟨a, hax, (S.mem_configs_iff _).mpr ⟨fun u hu v hv => hxC.1 u hu.1 v hv.1,
      fun c b hb hcb => ⟨hxC.2 c b hb.1 hcb, fun hca => hb.2 (Set.mem_singleton_iff.mpr
        (hamax b hb.1 (Set.mem_singleton_iff.mp hca ▸ hcb)))⟩⟩⟩

/-- For every prime event structure `S`, `finConfigOfES S` is unconditionally stable. -/
theorem isStable_finConfigOfES {E : Type*} {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) : (finConfigOfES S).IsStable := by
  refine ⟨⟨S.empty_mem_configs, Set.finite_empty⟩, ?_,
    fun x hx y hy z hz h => ⟨isBoundedUnionClosed_configOfES S x hx.1 y hy.1 z hz.1 h,
      hx.2.union hy.2⟩,
    fun x hx y hy => ⟨isInterClosed_configOfES S x hx.1 y hy.1, hx.2.subset Set.inter_subset_left⟩,
    fun x hx y hy z hz ⟨z', hz', h1⟩ ⟨z'', hz'', h2⟩ ⟨z''', hz''', h3⟩ =>
      ⟨isTernaryCoherent_configOfES S x hx.1 y hy.1 z hz.1 ⟨z', hz'.1, h1⟩ ⟨z'', hz''.1, h2⟩
        ⟨z''', hz'''.1, h3⟩, (hx.2.union hy.2).union hz.2⟩⟩
  intro x ⟨hx, hxfin⟩ hxne
  rcases exists_causes_maximal_of_finite hS hxfin (Set.nonempty_iff_ne_empty.mpr hxne) with
    ⟨a, hax, hamax⟩
  have hxC := (S.mem_configs_iff x).mp hx
  exact ⟨a, hax, (S.mem_configs_iff _).mpr ⟨fun u hu v hv => hxC.1 u hu.1 v hv.1,
    fun c b hb hcb => ⟨hxC.2 c b hb.1 hcb, fun hca => hb.2 (Set.mem_singleton_iff.mpr
      (hamax b hb.1 (Set.mem_singleton_iff.mp hca ▸ hcb)))⟩⟩, hxfin.sdiff⟩

/-- Sharp characterization of when the full configuration structure `configOfES S` is stable. -/
theorem isStable_configOfES_of_forall_maximal {E : Type*} {S : EventStructure E}
    (hmax : ∀ x ∈ S.configs, x.Nonempty → ∃ a ∈ x, ∀ b ∈ x, S.Causes a b → b = a) :
    (configOfES S).IsStable :=
  ⟨isRooted_configOfES S, isConnected_configOfES_iff.mpr hmax,
    isBoundedUnionClosed_configOfES S, isInterClosed_configOfES S,
    isTernaryCoherent_configOfES S⟩

/-- Over a finite event alphabet, `configOfES S` of any prime event structure is domain-stable. -/
theorem isDomainStable_configOfES_of_finite {E : Type*} [Finite E] {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) : (configOfES S).IsDomainStable :=
  (isStable_configOfES_of_forall_maximal fun x _ hxne =>
    exists_causes_maximal_of_finite hS (Set.toFinite x) hxne).isDomainStable

theorem isStable_configOfES_of_finite {E : Type*} [Finite E] {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) : (configOfES S).IsStable :=
  (isDomainStable_configOfES_of_finite hS).isStable

/-! ### Infinite-chain discrepancy witness and worked three-event benchmark -/

/-- Countable infinite causal chain on `ℕ` with empty conflict, witnessing that `configOfES` of a
prime event structure with finite causal downsets need not satisfy `IsConnected`. -/
def natChainES : EventStructure ℕ := ⟨{p : ℕ × ℕ | p.1 ≤ p.2}, ∅⟩

theorem isPrimeEventStructure_natChainES : natChainES.IsPrimeEventStructure :=
  (natChainES.isPrimeEventStructure_def).mpr
    ⟨fun e => (natChainES.causes_iff e e).mpr (Nat.le_refl e),
     fun ⦃e₁ e₂⦄ h₁ h₂ => Nat.le_antisymm ((natChainES.causes_iff e₁ e₂).mp h₁)
       ((natChainES.causes_iff e₂ e₁).mp h₂),
     fun ⦃e₁ e₂ e₃⦄ h₁ h₂ => (natChainES.causes_iff e₁ e₃).mpr <| Nat.le_trans
       ((natChainES.causes_iff e₁ e₂).mp h₁) ((natChainES.causes_iff e₂ e₃).mp h₂),
     fun e h => False.elim ((natChainES.conflicts_iff e e).mp h),
     fun ⦃e₁ e₂⦄ h => False.elim ((natChainES.conflicts_iff e₁ e₂).mp h),
     fun ⦃e₁ e₂ _⦄ h _ => False.elim ((natChainES.conflicts_iff e₁ e₂).mp h)⟩

theorem finite_causalDownSet_natChainES (n : ℕ) : (natChainES.causalDownSet n).Finite :=
  (Set.finite_le_nat n).subset fun _ hk => by
    rwa [EventStructure.mem_causalDownSet_iff, EventStructure.causes_iff] at hk

theorem not_isConnected_configOfES_natChainES : ¬ (configOfES natChainES).IsConnected := by
  rw [isConnected_configOfES_iff]; intro hmax
  have huniv : (Set.univ : Set ℕ) ∈ natChainES.configs := (natChainES.mem_configs_iff _).mpr
    ⟨fun _ _ _ _ h => by rw [EventStructure.conflicts_iff] at h; exact h, fun _ _ _ _ => trivial⟩
  rcases hmax Set.univ huniv ⟨0, trivial⟩ with ⟨a, _, hamax⟩
  have := hamax (a + 1) trivial ((natChainES.causes_iff a (a + 1)).mpr (Nat.le_succ a)); omega

theorem not_isStable_configOfES_natChainES : ¬ (configOfES natChainES).IsStable :=
  fun h => not_isConnected_configOfES_natChainES h.isConnected

/-- Worked three-event prime event structure (`b ≤ c`, `a # c`) whose admissible configurations
are `{∅, {a}, {b}, {a, b}, {b, c}}`. -/
def figEsCs : EventStructure ThreeEvent where
  causality := {p | p.1 = p.2 ∨ (p.1 = .b ∧ p.2 = .c)}
  conflict := {p | (p.1 = .a ∧ p.2 = .c) ∨ (p.1 = .c ∧ p.2 = .a)}

theorem isPrimeEventStructure_figEsCs : figEsCs.IsPrimeEventStructure := by
  rw [EventStructure.isPrimeEventStructure_def]
  refine ⟨fun e => (figEsCs.causes_iff e e).mpr (Or.inl rfl),
    fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_, fun e => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_⟩
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.causes_iff, figEsCs]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;> simp [EventStructure.causes_iff, figEsCs]
  · cases e <;> simp [EventStructure.conflicts_iff, figEsCs]
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.conflicts_iff, figEsCs]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;>
      simp [EventStructure.conflicts_iff, EventStructure.causes_iff, figEsCs]

theorem configOfES_figEsCs :
    configOfES figEsCs = ⟨{∅, {.a}, {.b}, {.a, .b}, {.b, .c}}⟩ := by
  rw [ConfigurationStructure.ext_iff_mem]; intro s
  have hcfg : s ∈ figEsCs.configs ↔ ¬ (.a ∈ s ∧ .c ∈ s) ∧ (.c ∈ s → .b ∈ s) := by
    rw [EventStructure.mem_configs_iff]
    refine ⟨fun ⟨hcf, hdc⟩ => ⟨fun ⟨ha, hc⟩ =>
        hcf .a ha .c hc ((figEsCs.conflicts_iff .a .c).mpr (Or.inl ⟨rfl, rfl⟩)),
        fun hc => hdc .b .c hc ((figEsCs.causes_iff .b .c).mpr (Or.inr ⟨rfl, rfl⟩))⟩,
      fun ⟨hnoac, hcb⟩ => ⟨fun x hx y hy hcf => ?_, fun x y hy hxy => ?_⟩⟩
    · rw [EventStructure.conflicts_iff] at hcf
      change (x = .a ∧ y = .c) ∨ (x = .c ∧ y = .a) at hcf
      rcases hcf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnoac ⟨‹_›, ‹_›⟩
    · rw [EventStructure.causes_iff] at hxy
      change x = y ∨ (x = .b ∧ y = .c) at hxy
      rcases hxy with rfl | ⟨rfl, rfl⟩; exacts [hy, hcb hy]
  rw [mem_configOfES_iff, hcfg, ConfigurationStructure.mem_mk]
  by_cases ha : ThreeEvent.a ∈ s <;> by_cases hb : ThreeEvent.b ∈ s <;>
    by_cases hc : ThreeEvent.c ∈ s <;> simp [mem_threeEvent_ext, ha, hb, hc]

theorem isStable_configOfES_figEsCs : (configOfES figEsCs).IsStable :=
  isStable_configOfES_of_finite isPrimeEventStructure_figEsCs

/-! ### Countable counterexamples separating `IsStable` from `IsPrimeAlgebraicDomain` -/

/-- Finite initial segments `{k : ℕ | k < n}` on `ℕ`: satisfies `IsStable`, yet fails coherence. -/
def natFinChainsConf : ConfigurationStructure ℕ := ⟨{s | ∃ n : ℕ, s = {k : ℕ | k < n}}⟩

private theorem finChain_union (m n : ℕ) :
    {k : ℕ | k < m} ∪ {k : ℕ | k < n} = {k : ℕ | k < max m n} := by ext k; simp [lt_max_iff]

private theorem finChain_inter (m n : ℕ) :
    {k : ℕ | k < m} ∩ {k : ℕ | k < n} = {k : ℕ | k < min m n} := by ext k; simp [lt_min_iff]

theorem isStable_natFinChainsConf : natFinChainsConf.IsStable := by
  refine ⟨⟨0, by ext k; simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨n, rfl⟩ hsne
    cases n with
    | zero => exact absurd (by ext k; simp) hsne
    | succ m =>
      refine ⟨m, Nat.lt_succ_self m, m, ?_⟩
      ext k; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ _ _; exact ⟨max m n, finChain_union m n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨min m n, finChain_inter m n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ ⟨p, rfl⟩ _ _ _
    exact ⟨max (max m n) p, by rw [finChain_union, finChain_union]⟩

theorem not_isCoherentPoset_natFinChainsConf : ¬ IsCoherentPoset natFinChainsConf.configs := by
  rw [isCoherentPoset_def]; intro hcoh
  have hpc : IsPairwiseConsistent (Set.univ : Set natFinChainsConf.configs) := by
    rw [isPairwiseConsistent_def]; rintro ⟨_, m, rfl⟩ _ ⟨_, n, rfl⟩ _; rw [isConsistentSet_def]
    refine ⟨⟨{k : ℕ | k < max m n}, max m n, rfl⟩, ?_, fun u hu k hk => ?_⟩
    · rintro y (rfl | rfl) k hk <;> simp only [Set.mem_ofPred_eq] at hk ⊢ <;> omega
    · change k < max m n at hk
      exact (lt_max_iff.mp hk).elim (hu (Set.mem_insert _ _) ·)
        (hu (Set.mem_insert_of_mem _ (Set.mem_singleton _)) ·)
  rcases (isConsistentSet_def _).mp (hcoh Set.univ hpc) with ⟨⟨_, n, rfl⟩, hs⟩
  exact Nat.lt_irrefl n
    (hs.1 (Set.mem_univ (⟨{k : ℕ | k < n + 1}, n + 1, rfl⟩ : natFinChainsConf.configs))
      (Nat.lt_succ_self n))

/-- Empty set plus cofinite upward tails `{m : ℕ | k ≤ m}` on `ℕ`: satisfies `IsStable`,
`IsCoherentPoset`, and `IsPrimeAlgebraicPoset`, yet fails `IsFinitaryPoset`. -/
def natTailsConf : ConfigurationStructure ℕ := ⟨{∅} ∪ {s | ∃ k : ℕ, s = {m : ℕ | k ≤ m}}⟩

private theorem empty_mem_natTailsConf : (∅ : Set ℕ) ∈ natTailsConf := Or.inl rfl
private theorem tail_mem_natTailsConf (k : ℕ) : {m : ℕ | k ≤ m} ∈ natTailsConf := Or.inr ⟨k, rfl⟩

private theorem union_mem_natTailsConf {x y : Set ℕ} (hx : x ∈ natTailsConf)
    (hy : y ∈ natTailsConf) : x ∪ y ∈ natTailsConf := by
  rcases hx with hx0 | ⟨j, rfl⟩ <;> rcases hy with hy0 | ⟨k, rfl⟩
  · rw [Set.mem_singleton_iff.mp hx0, Set.mem_singleton_iff.mp hy0, Set.empty_union]
    exact empty_mem_natTailsConf
  · rw [Set.mem_singleton_iff.mp hx0, Set.empty_union]; exact tail_mem_natTailsConf k
  · rw [Set.mem_singleton_iff.mp hy0, Set.union_empty]; exact tail_mem_natTailsConf j
  · rw [show {m : ℕ | j ≤ m} ∪ {m : ℕ | k ≤ m} = {m : ℕ | min j k ≤ m} by ext; simp [min_le_iff]]
    exact tail_mem_natTailsConf (min j k)

theorem isStable_natTailsConf : natTailsConf.IsStable := by
  refine ⟨empty_mem_natTailsConf, ?_, fun _ hx _ hy _ _ _ => union_mem_natTailsConf hx hy, ?_,
    fun _ hx _ hy _ hz _ _ _ => union_mem_natTailsConf (union_mem_natTailsConf hx hy) hz⟩
  · rintro s (hs0 | ⟨k, rfl⟩) hsne
    · exact absurd (Set.mem_singleton_iff.mp hs0) hsne
    · refine ⟨k, Nat.le_refl k, ?_⟩
      rw [show {m : ℕ | k ≤ m} \ {k} = {m : ℕ | k + 1 ≤ m} by
        ext m; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega]
      exact tail_mem_natTailsConf (k + 1)
  · rintro x (hx0 | ⟨j, rfl⟩) y (hy0 | ⟨k, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx0, Set.empty_inter]; exact empty_mem_natTailsConf
    · rw [Set.mem_singleton_iff.mp hx0, Set.empty_inter]; exact empty_mem_natTailsConf
    · rw [Set.mem_singleton_iff.mp hy0, Set.inter_empty]; exact empty_mem_natTailsConf
    · rw [show {m : ℕ | j ≤ m} ∩ {m : ℕ | k ≤ m} = {m : ℕ | max j k ≤ m} by ext; simp [max_le_iff]]
      exact tail_mem_natTailsConf (max j k)

private theorem exists_max_or_all_empty_natTailsConf (Y : Set natTailsConf.configs) :
    (∀ y ∈ Y, y.1 = ∅) ∨ ∃ y₀ ∈ Y, y₀.1 ≠ ∅ ∧ ∀ y ∈ Y, y ≤ y₀ := by
  classical
  by_cases hne : ∃ k : ℕ, ∃ y ∈ Y, y.1 = {m : ℕ | k ≤ m}
  · rcases Nat.find_spec hne with ⟨y₀, hy₀Y, hy₀eq⟩
    refine Or.inr ⟨y₀, hy₀Y, fun h0 => ?_, fun y hyY => ?_⟩
    · have hk₀ : Nat.find hne ∈ y₀.1 := by rw [hy₀eq]; exact Nat.le_refl _
      rw [h0] at hk₀; exact hk₀
    · rcases y.2 with hy0 | ⟨k, hyk⟩
      · change y.1 ⊆ y₀.1; rw [Set.mem_singleton_iff.mp hy0]; exact Set.empty_subset _
      · intro m hm; rw [hy₀eq]; rw [hyk] at hm; exact (Nat.find_min' hne ⟨y, hyY, hyk⟩).trans hm
  · push Not at hne; exact Or.inl fun y hyY =>
      y.2.elim Set.mem_singleton_iff.mp fun ⟨k, hyk⟩ => absurd hyk (hne k y hyY)

theorem isCoherentPoset_natTailsConf : IsCoherentPoset natTailsConf.configs := by
  rw [isCoherentPoset_def]; intro Y _; rw [isConsistentSet_def]
  rcases exists_max_or_all_empty_natTailsConf Y with hall | ⟨y₀, hy₀Y, _, hmax⟩
  · refine ⟨⟨∅, empty_mem_natTailsConf⟩, fun y hy => ?_, fun _ _ => Set.empty_subset _⟩
    change y.1 ⊆ ∅; rw [hall y hy]
  · exact ⟨y₀, hmax, fun u hu => hu hy₀Y⟩

private theorem mem_lub_tail_natTailsConf (k : ℕ) {Y : Set natTailsConf.configs}
    {s : natTailsConf.configs} (hs : IsLUB Y s)
    (hks : (⟨{m : ℕ | k ≤ m}, tail_mem_natTailsConf k⟩ : natTailsConf.configs) ≤ s) :
    ∃ y ∈ Y, (⟨{m : ℕ | k ≤ m}, tail_mem_natTailsConf k⟩ : natTailsConf.configs) ≤ y := by
  rcases exists_max_or_all_empty_natTailsConf Y with hall | ⟨y₀, hy₀Y, _, hmax⟩
  · have hs0 : s ≤ ⟨∅, empty_mem_natTailsConf⟩ := hs.2 fun y hy => by change y.1 ⊆ ∅; rw [hall y hy]
    exact False.elim (hs0 (hks (Nat.le_refl k)))
  · exact ⟨y₀, hy₀Y, hs.unique ⟨hmax, fun u hu => hu hy₀Y⟩ ▸ hks⟩

private theorem isCompletePrime_tail_natTailsConf (k : ℕ) :
    IsCompletePrime (⟨{m : ℕ | k ≤ m}, tail_mem_natTailsConf k⟩ : natTailsConf.configs) :=
  (isCompletePrime_def _).mpr fun _ _ _ hs hks => mem_lub_tail_natTailsConf k hs hks

theorem isPrimeAlgebraicPoset_natTailsConf : IsPrimeAlgebraicPoset natTailsConf.configs := by
  rw [isPrimeAlgebraicPoset_def]; intro x; rcases x.2 with hx0 | ⟨k, hxk⟩
  · refine ⟨fun _ hp => (mem_primeDecompSet_iff.mp hp).1, fun _ _ => ?_⟩
    change x.1 ⊆ _; rw [Set.mem_singleton_iff.mp hx0]; exact Set.empty_subset _
  · rw [show x = ⟨{m : ℕ | k ≤ m}, tail_mem_natTailsConf k⟩ from Subtype.ext hxk]
    exact ⟨fun _ hp => (mem_primeDecompSet_iff.mp hp).1,
      fun u hu => hu (mem_primeDecompSet_iff.mpr ⟨le_rfl, isCompletePrime_tail_natTailsConf k⟩)⟩

theorem not_isFinitaryPoset_natTailsConf : ¬ IsFinitaryPoset natTailsConf.configs := by
  rw [isFinitaryPoset_def]; intro hfin
  let topTail : natTailsConf.configs := ⟨{m : ℕ | 0 ≤ m}, tail_mem_natTailsConf 0⟩
  have hcomp : IsCompactElement topTail :=
    isCompactElement_iff_forall_isDirectedSubset.mpr fun _ _ _ hs hks =>
      mem_lub_tail_natTailsConf 0 hs hks
  let embed (k : ℕ) : natTailsConf.configs := ⟨{m : ℕ | k ≤ m}, tail_mem_natTailsConf k⟩
  have hinj : Function.Injective embed := fun j k hjk => by
    have heq : {m : ℕ | j ≤ m} = {m : ℕ | k ≤ m} := congrArg Subtype.val hjk
    have hjk1 : k ≤ j := by change j ∈ {m : ℕ | k ≤ m}; rw [← heq]; exact Nat.le_refl j
    have hjk2 : j ≤ k := by change k ∈ {m : ℕ | j ≤ m}; rw [heq]; exact Nat.le_refl k
    exact Nat.le_antisymm hjk2 hjk1
  exact Set.infinite_range_of_injective hinj
    ((hfin topTail hcomp).subset (by rintro _ ⟨_, rfl⟩ _ _; exact Nat.zero_le _))

/-! ### Winskel's domain theorem, `esOfConf`, and bidirectional Winskel equivalence -/

namespace ConfigurationStructure

variable {E : Type*}

/-- Consistency of a pair in `C.configs` is equivalent to compatibility in `C`. -/
theorem isConsistentSet_pair_configs_iff {C : ConfigurationStructure E} (x y : C.configs) :
    IsConsistentSet ({x, y} : Set C.configs) ↔ C.Compatible x.1 y.1 := by
  rw [isConsistentSet_def]
  exact ⟨fun ⟨z, hz⟩ => ⟨z.1, by simpa [Set.image_pair] using
      (isConfigLUB_image_val_iff (Y' := {x, y}) (x := z)).mpr hz⟩,
    fun ⟨w, hw⟩ => ⟨⟨w, hw.1⟩, (isConfigLUB_image_val_iff (Y' := {x, y}) (x := ⟨w, hw.1⟩)).mp
      (by simpa [Set.image_pair] using hw)⟩⟩

/-- Pairwise consistency in `C.configs` is equivalent to pairwise compatibility in `C`. -/
theorem isPairwiseConsistent_configs_iff {C : ConfigurationStructure E} (Y' : Set C.configs) :
    IsPairwiseConsistent Y' ↔
      ∀ x ∈ Subtype.val '' Y', ∀ y ∈ Subtype.val '' Y', C.Compatible x y := by
  rw [isPairwiseConsistent_def]
  constructor
  · rintro hpc _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (isConsistentSet_pair_configs_iff x y).mp (hpc x hx y hy)
  · intro hcomp x hx y hy
    exact (isConsistentSet_pair_configs_iff x y).mpr
      (hcomp x.1 (Set.mem_image_of_mem Subtype.val hx) y.1 (Set.mem_image_of_mem Subtype.val hy))

/-- Under bounded union closure and pairwise-compatible union closure, least upper bounds in
`C.configs` coincide with set-theoretic unions. -/
theorem isLUB_configs_iff_eq_sUnion {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) (hpuc : C.IsPairwiseUnionClosed)
    {Y' : Set C.configs} {s : C.configs} :
    IsLUB Y' s ↔ s.1 = ⋃₀ (Subtype.val '' Y') := by
  constructor
  · intro hlub
    have hcomp : ∀ x ∈ Subtype.val '' Y', ∀ y ∈ Subtype.val '' Y', C.Compatible x y := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact compatible_of_union_mem
        (hbdd x.1 x.2 y.1 y.2 s.1 s.2 (Set.union_subset (hlub.1 hx) (hlub.1 hy)))
    have huC : ⋃₀ (Subtype.val '' Y') ∈ C := hpuc _ (by rintro _ ⟨y, _, rfl⟩; exact y.2) hcomp
    have hub : ∀ y ∈ Y', y ≤ (⟨⋃₀ (Subtype.val '' Y'), huC⟩ : C.configs) :=
      fun y hy => Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hy)
    refine Set.Subset.antisymm (hlub.2 hub) ?_
    rintro e ⟨_, ⟨y, hy, rfl⟩, hey⟩; exact hlub.1 hy hey
  · intro hseq
    refine ⟨fun y hy e hey => ?_, fun u hu => ?_⟩
    · rw [hseq]; exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hy) hey
    · change s.1 ⊆ u.1; rw [hseq]; rintro e ⟨_, ⟨y, hy, rfl⟩, hey⟩; exact hu hy hey

/-- Pairwise-compatible union closure implies coherence of `C.configs`. -/
theorem IsPairwiseUnionClosed.isCoherentPoset_configs {C : ConfigurationStructure E}
    (hpuc : C.IsPairwiseUnionClosed) : IsCoherentPoset C.configs := by
  rw [isCoherentPoset_def]; intro Y' hpc; rw [isConsistentSet_def]
  have huC : ⋃₀ (Subtype.val '' Y') ∈ C :=
    hpuc _ (by rintro _ ⟨y, _, rfl⟩; exact y.2) ((isPairwiseConsistent_configs_iff Y').mp hpc)
  refine ⟨⟨⋃₀ (Subtype.val '' Y'), huC⟩,
    fun y hy => Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hy), fun u hu => ?_⟩
  rintro e ⟨_, ⟨y, hy, rfl⟩, hey⟩; exact hu hy hey

theorem IsDomainStable.isCoherentPoset_configs {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : IsCoherentPoset C.configs :=
  hC.isPairwiseUnionClosed.isCoherentPoset_configs

private theorem exists_mem_directed_of_finite_subset {C : ConfigurationStructure E}
    {Y' : Set C.configs} (hdir : IsDirectedSubset Y') {F : Set E} (hFfin : F.Finite)
    (hFsub : F ⊆ ⋃₀ (Subtype.val '' Y')) : ∃ y ∈ Y', F ⊆ y.1 := by
  rw [isDirectedSubset_def] at hdir
  induction F, hFfin using Set.Finite.induction_on with
  | empty => rcases hdir.1 with ⟨y₀, hy₀⟩; exact ⟨y₀, hy₀, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    rcases hFsub (Set.mem_insert a s) with ⟨_, ⟨y₁, hy₁, rfl⟩, hay₁⟩
    rcases ih ((Set.subset_insert a s).trans hFsub) with ⟨y₂, hy₂, hsy₂⟩
    rcases hdir.2 y₁ hy₁ y₂ hy₂ with ⟨y, hy, hy₁y, hy₂y⟩
    exact ⟨y, hy, Set.insert_subset (hy₁y hay₁) (hsy₂.trans hy₂y)⟩

/-- In a domain-stable configuration structure, an element of `C.configs` is compact iff finite. -/
theorem isCompactElement_configs_iff_finite {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (x : C.configs) : IsCompactElement x ↔ x.1.Finite := by
  rw [isCompactElement_iff_forall_isDirectedSubset]
  constructor
  · intro hcomp
    let Y' : Set C.configs := {y : C.configs | y ≤ x ∧ y.1.Finite}
    have hdir : IsDirectedSubset Y' := (isDirectedSubset_def Y').mpr
      ⟨⟨⟨∅, hC.isStable.isRooted⟩, Set.empty_subset _, Set.finite_empty⟩,
       fun y₁ ⟨hy₁x, hy₁f⟩ y₂ ⟨hy₂x, hy₂f⟩ =>
        ⟨⟨y₁.1 ∪ y₂.1, hC.isStable.isBoundedUnionClosed y₁.1 y₁.2 y₂.1 y₂.2 x.1 x.2
          (Set.union_subset hy₁x hy₂x)⟩, ⟨Set.union_subset hy₁x hy₂x, hy₁f.union hy₂f⟩,
          Set.subset_union_left, Set.subset_union_right⟩⟩
    have hlub : IsLUB Y' x := by
      rw [isLUB_configs_iff_eq_sUnion hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed]
      refine Set.Subset.antisymm (fun a hax => ?_) fun e ⟨_, ⟨y, ⟨hyx, _⟩, rfl⟩, hey⟩ => hyx hey
      rcases hC.isFinitaryConfig x.1 x.2 a hax with ⟨y₀, hy₀C, hy₀f, hay₀, hy₀x⟩
      exact ⟨y₀, ⟨⟨y₀, hy₀C⟩, ⟨hy₀x, hy₀f⟩, rfl⟩, hay₀⟩
    rcases hcomp Y' hdir x hlub le_rfl with ⟨y, ⟨hyx, hyf⟩, hxy⟩
    exact Set.Subset.antisymm hxy hyx ▸ hyf
  · intro hxfin Y' hdir s hs hxs
    have hseq :=
      (isLUB_configs_iff_eq_sUnion hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed).mp hs
    exact exists_mem_directed_of_finite_subset hdir hxfin (hseq ▸ hxs)

/-- In a domain-stable configuration structure, `C.configs` is a finitary partial order. -/
theorem IsDomainStable.isFinitaryPoset_configs {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : IsFinitaryPoset C.configs :=
  (isFinitaryPoset_def C.configs).mpr fun x hx =>
    ((isCompactElement_configs_iff_finite hC x).mp hx).finite_subsets.preimage
      Subtype.coe_injective.injOn

/-- Any least configuration in `C` containing some event `a` is a complete prime of `C.configs`. -/
theorem isCompletePrime_of_forall_mem_iff_subset {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) (hpuc : C.IsPairwiseUnionClosed)
    {p : Set E} (hpC : p ∈ C) {a : E} (hap : a ∈ p)
    (hmin : ∀ z ∈ C, a ∈ z ↔ p ⊆ z) : IsCompletePrime (⟨p, hpC⟩ : C.configs) := by
  rw [isCompletePrime_def]; intro Y' _ s hs hps
  rcases (isLUB_configs_iff_eq_sUnion hbdd hpuc).mp hs ▸ hps hap with ⟨_, ⟨y, hy, rfl⟩, hay⟩
  exact ⟨y, hy, (hmin y.1 y.2).mp hay⟩

/-- In a domain-stable configuration structure, every event `a` occurring in `x ∈ C` admits a
finite least configuration `p ∈ C` containing `a`. -/
theorem exists_least_config_of_mem {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) {a : E} (ha : a ∈ x) :
    ∃ p ∈ C, p.Finite ∧ a ∈ p ∧ ∀ z ∈ C, a ∈ z ↔ p ⊆ z := by
  rcases hC.isFinitaryConfig x hx a ha with ⟨y₀, hy₀C, hy₀fin, hay₀, _⟩
  suffices h : ∀ n : ℕ, ∀ w ∈ C, w.Finite → w.ncard = n → a ∈ w →
      ∃ p ∈ C, p.Finite ∧ a ∈ p ∧ ∀ z ∈ C, a ∈ z ↔ p ⊆ z from h y₀.ncard y₀ hy₀C hy₀fin rfl hay₀
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwC hwfin hn haw
    by_cases hmin : ∀ z ∈ C, a ∈ z → w ⊆ z
    · exact ⟨w, hwC, hwfin, haw, fun z hzC => ⟨hmin z hzC, fun hwz => hwz haw⟩⟩
    · push Not at hmin; rcases hmin with ⟨z, hzC, haz, hnwz⟩
      have hinter_ss : w ∩ z ⊂ w :=
        ⟨Set.inter_subset_left, fun hsub => hnwz (hsub.trans Set.inter_subset_right)⟩
      exact ih _ (hn ▸ Set.ncard_lt_ncard hinter_ss hwfin) (w ∩ z)
        (hC.isStable.isInterClosed w hwC z hzC) (hwfin.subset Set.inter_subset_left) rfl ⟨haw, haz⟩

/-- In a domain-stable configuration structure, `C.configs` is prime algebraic. -/
theorem IsDomainStable.isPrimeAlgebraicPoset_configs {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : IsPrimeAlgebraicPoset C.configs := by
  rw [isPrimeAlgebraicPoset_def]
  intro x; refine ⟨fun _ hp => (mem_primeDecompSet_iff.mp hp).1, fun u hu a hax => ?_⟩
  rcases exists_least_config_of_mem hC x.2 hax with ⟨p, hpC, _, hap, hmin⟩
  exact hu (mem_primeDecompSet_iff.mpr ⟨(hmin x.1 x.2).mp hax,
    isCompletePrime_of_forall_mem_iff_subset
      hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed hpC hap hmin⟩) hap

/-- Winskel's domain theorem: for every domain-stable configuration structure `C`, `C.configs` is a
prime algebraic domain. -/
theorem IsDomainStable.isPrimeAlgebraicDomain {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : IsPrimeAlgebraicDomain C.configs :=
  (isPrimeAlgebraicDomain_def C.configs).mpr
    ⟨hC.isFinitaryPoset_configs, hC.isCoherentPoset_configs, hC.isPrimeAlgebraicPoset_configs⟩

/-- Over a finite event alphabet `E`, literal stability suffices for `C.configs` to form a prime
algebraic domain. -/
theorem IsStable.isPrimeAlgebraicDomain [Finite E] {C : ConfigurationStructure E}
    (hC : C.IsStable) : IsPrimeAlgebraicDomain C.configs :=
  hC.isDomainStable.isPrimeAlgebraicDomain

end ConfigurationStructure

/-- The event structure $\mathsf{E}(\mathbb{C})$ on complete prime configurations of `C`, ordered
by inclusion with incompatibility as conflict. -/
def esOfConf {E : Type*} (C : ConfigurationStructure E) :
    EventStructure (CompletePrimes C.configs) where
  causality := {pq | pq.1.1.1 ⊆ pq.2.1.1}
  conflict := {pq | ¬ C.Compatible pq.1.1.1 pq.2.1.1}
theorem esOfConf_def {E : Type*} (C : ConfigurationStructure E) :
    esOfConf C = ⟨{pq | pq.1.1.1 ⊆ pq.2.1.1}, {pq | ¬ C.Compatible pq.1.1.1 pq.2.1.1}⟩ := rfl
@[simp, grind =] theorem mem_esOfConf_causality_iff {E : Type*} {C : ConfigurationStructure E}
    (p q : CompletePrimes C.configs) : (p, q) ∈ (esOfConf C).causality ↔ p.1.1 ⊆ q.1.1 := Iff.rfl
@[simp, grind =] theorem mem_esOfConf_conflict_iff {E : Type*} {C : ConfigurationStructure E}
    (p q : CompletePrimes C.configs) :
    (p, q) ∈ (esOfConf C).conflict ↔ ¬ C.Compatible p.1.1 q.1.1 := Iff.rfl
@[grind =] theorem esOfConf_causes_iff {E : Type*} {C : ConfigurationStructure E}
    (p q : CompletePrimes C.configs) : (esOfConf C).Causes p q ↔ p.1.1 ⊆ q.1.1 := by
  rw [EventStructure.causes_iff]; rfl
@[grind =] theorem esOfConf_conflicts_iff {E : Type*} {C : ConfigurationStructure E}
    (p q : CompletePrimes C.configs) :
    (esOfConf C).Conflicts p q ↔ ¬ C.Compatible p.1.1 q.1.1 := by
  rw [EventStructure.conflicts_iff]; rfl

/-- Bounded binary union closure on `C` suffices for `esOfConf C` to be a prime event structure. -/
theorem ConfigurationStructure.IsBoundedUnionClosed.isPrimeEventStructure_esOfConf {E : Type*}
    {C : ConfigurationStructure E} (hbdd : C.IsBoundedUnionClosed) :
    (esOfConf C).IsPrimeEventStructure := by
  rw [EventStructure.isPrimeEventStructure_def]
  refine ⟨fun p => (esOfConf_causes_iff p p).mpr Set.Subset.rfl,
    fun p q h₁ h₂ => Subtype.ext (Subtype.ext (Set.Subset.antisymm
      ((esOfConf_causes_iff p q).mp h₁) ((esOfConf_causes_iff q p).mp h₂))),
    fun p q r h₁ h₂ => (esOfConf_causes_iff p r).mpr
      (((esOfConf_causes_iff p q).mp h₁).trans ((esOfConf_causes_iff q r).mp h₂)),
    fun p hc => (esOfConf_conflicts_iff p p).mp hc (ConfigurationStructure.compatible_refl p.1.2),
    fun p q hc => (esOfConf_conflicts_iff q p).mpr fun hcomp =>
      (esOfConf_conflicts_iff p q).mp hc hcomp.symm,
    fun p q r hc hqr => (esOfConf_conflicts_iff p r).mpr fun hcomp => ?_⟩
  rcases hcomp.exists_mem_superset with ⟨z, hzC, hpz, hrz⟩
  exact (esOfConf_conflicts_iff p q).mp hc <| ConfigurationStructure.compatible_of_union_mem <|
    hbdd p.1.1 p.1.2 q.1.1 q.1.2 z hzC
      (Set.union_subset hpz (((esOfConf_causes_iff q r).mp hqr).trans hrz))

/-- For every stable configuration structure `C`, `esOfConf C` is a prime event structure. -/
theorem ConfigurationStructure.IsStable.isPrimeEventStructure_esOfConf {E : Type*}
    {C : ConfigurationStructure E} (hC : C.IsStable) : (esOfConf C).IsPrimeEventStructure :=
  hC.isBoundedUnionClosed.isPrimeEventStructure_esOfConf

/-- In any prime event structure `S`, every event's causal downset is a complete prime of
`(configOfES S).configs`. -/
theorem isCompletePrime_causalDownSet {E : Type*} {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) (e : E) :
    IsCompletePrime (⟨S.causalDownSet e, hS.causalDownSet_mem_configs e⟩ :
      (configOfES S).configs) :=
  ConfigurationStructure.isCompletePrime_of_forall_mem_iff_subset
    (isBoundedUnionClosed_configOfES S) (isPairwiseUnionClosed_configOfES S)
    (hS.causalDownSet_mem_configs e) ((S.mem_causalDownSet_iff e e).mpr (hS.causes_refl e))
    fun z hz => by
      rw [mem_configOfES_iff, EventStructure.mem_configs_iff] at hz
      exact ⟨fun hez a hae => hz.2 a e hez ((S.mem_causalDownSet_iff a e).mp hae),
        fun hsub => hsub ((S.mem_causalDownSet_iff e e).mpr (hS.causes_refl e))⟩

/-- For every prime event structure `S`, `esOfConf (configOfES S)` is canonically isomorphic to
`S` via causal downsets. -/
theorem esOfConf_configOfES_isomorphic {E : Type*} {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) : EventStructureIsomorphic (esOfConf (configOfES S)) S := by
  classical
  let toPrime (e : E) : CompletePrimes (configOfES S).configs :=
    ⟨⟨S.causalDownSet e, hS.causalDownSet_mem_configs e⟩, isCompletePrime_causalDownSet hS e⟩
  have hsurj : Function.Surjective toPrime := fun p => by
    have hpC := (S.mem_configs_iff p.1.1).mp p.1.2
    let Y' : Set (configOfES S).configs :=
      {y | ∃ e ∈ p.1.1, y = ⟨S.causalDownSet e, hS.causalDownSet_mem_configs e⟩}
    have hpc : IsPairwiseConsistent Y' := by
      rw [ConfigurationStructure.isPairwiseConsistent_configs_iff]
      rintro _ ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩ _ ⟨_, ⟨e₂, he₂, rfl⟩, rfl⟩
      exact ConfigurationStructure.compatible_of_union_mem
        (isBoundedUnionClosed_configOfES S _ (hS.causalDownSet_mem_configs e₁)
          _ (hS.causalDownSet_mem_configs e₂) p.1.1 p.1.2 (Set.union_subset
            (fun a ha => hpC.2 a e₁ he₁ ((S.mem_causalDownSet_iff a e₁).mp ha))
            (fun a ha => hpC.2 a e₂ he₂ ((S.mem_causalDownSet_iff a e₂).mp ha))))
    have hlub : IsLUB Y' p.1 := by
      rw [ConfigurationStructure.isLUB_configs_iff_eq_sUnion
        (isBoundedUnionClosed_configOfES S) (isPairwiseUnionClosed_configOfES S)]
      refine Set.Subset.antisymm (fun e hep => ⟨S.causalDownSet e, ⟨_, ⟨e, hep, rfl⟩, rfl⟩,
        (S.mem_causalDownSet_iff e e).mpr (hS.causes_refl e)⟩) ?_
      rintro a ⟨_, ⟨_, ⟨e, hep, rfl⟩, rfl⟩, hae⟩
      exact hpC.2 a e hep ((S.mem_causalDownSet_iff a e).mp hae)
    rcases (isCompletePrime_def p.1).mp p.2 Y' hpc p.1 hlub le_rfl with ⟨_, ⟨e, hep, rfl⟩, hpe⟩
    exact ⟨e, Subtype.ext (Subtype.ext (Set.Subset.antisymm
      (fun a hae => hpC.2 a e hep ((S.mem_causalDownSet_iff a e).mp hae)) hpe))⟩
  have hinj : Function.Injective toPrime := fun e₁ e₂ heq => by
    have hd : S.causalDownSet e₁ = S.causalDownSet e₂ :=
      congrArg (fun p : CompletePrimes (configOfES S).configs => p.1.1) heq
    have h₁₂ := (S.mem_causalDownSet_iff e₁ e₂).mp
      (hd ▸ (S.mem_causalDownSet_iff e₁ e₁).mpr (hS.causes_refl e₁))
    have h₂₁ := (S.mem_causalDownSet_iff e₂ e₁).mp
      (hd.symm ▸ (S.mem_causalDownSet_iff e₂ e₂).mpr (hS.causes_refl e₂))
    exact hS.causes_antisymm h₁₂ h₂₁
  let φ : E ≃ CompletePrimes (configOfES S).configs := Equiv.ofBijective toPrime ⟨hinj, hsurj⟩
  have hiso : IsEventStructureIso φ S (esOfConf (configOfES S)) := by
    rw [isEventStructureIso_def]
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [esOfConf_causes_iff]; change S.Causes a b ↔ S.causalDownSet a ⊆ S.causalDownSet b
      exact ⟨fun hab c hca => (S.mem_causalDownSet_iff c b).mpr
          (hS.causes_trans ((S.mem_causalDownSet_iff c a).mp hca) hab),
        fun hsub => (S.mem_causalDownSet_iff a b).mp
          (hsub ((S.mem_causalDownSet_iff a a).mpr (hS.causes_refl a)))⟩
    · rw [esOfConf_conflicts_iff]
      change S.Conflicts a b ↔ ¬ (configOfES S).Compatible (S.causalDownSet a) (S.causalDownSet b)
      refine ⟨fun hc hcomp => ?_, fun hnotc => ?_⟩
      · rcases hcomp.exists_mem_superset with ⟨z, hzC, haz, hbz⟩
        rw [mem_configOfES_iff, EventStructure.mem_configs_iff] at hzC
        exact hzC.1 a (haz ((S.mem_causalDownSet_iff a a).mpr (hS.causes_refl a)))
          b (hbz ((S.mem_causalDownSet_iff b b).mpr (hS.causes_refl b))) hc
      · by_contra hnc; apply hnotc; refine ConfigurationStructure.compatible_of_union_mem ?_
        rw [mem_configOfES_iff, EventStructure.mem_configs_iff]
        have hda := (S.mem_configs_iff _).mp (hS.causalDownSet_mem_configs a)
        have hdb := (S.mem_configs_iff _).mp (hS.causalDownSet_mem_configs b)
        refine ⟨fun x hx y hy hxy => ?_, fun u v hv huv => ?_⟩
        · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
          · exact hda.1 x hxa y hya hxy
          · exact hnc (hS.conflicts_heredity_left ((S.mem_causalDownSet_iff x a).mp hxa)
              (hS.conflicts_heredity hxy ((S.mem_causalDownSet_iff y b).mp hyb)))
          · exact hnc (hS.conflicts_symm (hS.conflicts_heredity_left
              ((S.mem_causalDownSet_iff x b).mp hxb)
              (hS.conflicts_heredity hxy ((S.mem_causalDownSet_iff y a).mp hya))))
          · exact hdb.1 x hxb y hyb hxy
        · exact hv.elim
            (fun hva => Or.inl ((S.mem_causalDownSet_iff u a).mpr
              (hS.causes_trans huv ((S.mem_causalDownSet_iff v a).mp hva))))
            (fun hvb => Or.inr ((S.mem_causalDownSet_iff u b).mpr
              (hS.causes_trans huv ((S.mem_causalDownSet_iff v b).mp hvb))))
  exact (eventStructureIsomorphic_def _ _).mpr ⟨φ.symm, hiso.symm⟩

private theorem mem_esOfConf_configs_of_subset_sUnion {E : Type*} {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (X : (esOfConf C).configs) (p : CompletePrimes C.configs)
    (hsub : p.1.1 ⊆ ⋃₀ ((fun q : CompletePrimes C.configs => q.1.1) '' X.1)) : p ∈ X.1 := by
  have hX := ((esOfConf C).mem_configs_iff X.1).mp X.2
  let Y' : Set C.configs := Subtype.val '' X.1
  have himg : Subtype.val '' Y' = (fun q : CompletePrimes C.configs => q.1.1) '' X.1 := by
    ext w; simp [Y']
  have hpc : IsPairwiseConsistent Y' := by
    rw [ConfigurationStructure.isPairwiseConsistent_configs_iff, himg]
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    exact Classical.not_not.mp fun hnc =>
      hX.1 q₁ hq₁ q₂ hq₂ ((esOfConf_conflicts_iff q₁ q₂).mpr hnc)
  have huC : ⋃₀ (Subtype.val '' Y') ∈ C :=
    hC.isPairwiseUnionClosed _ (by rintro _ ⟨q, _, rfl⟩; exact q.2)
      ((ConfigurationStructure.isPairwiseConsistent_configs_iff Y').mp hpc)
  have hlub : IsLUB Y' ⟨⋃₀ (Subtype.val '' Y'), huC⟩ :=
    (ConfigurationStructure.isLUB_configs_iff_eq_sUnion
      hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed).mpr rfl
  have hp_le : p.1 ≤ ⟨⋃₀ (Subtype.val '' Y'), huC⟩ := by
    change p.1.1 ⊆ ⋃₀ (Subtype.val '' Y'); rwa [himg]
  rcases (isCompletePrime_def p.1).mp p.2 Y' hpc _ hlub hp_le with ⟨_, ⟨q, hqX, rfl⟩, hpq⟩
  exact hX.2 p q hqX ((esOfConf_causes_iff p q).mpr hpq)

/-- Order isomorphism $\mathrm{Conf}(\mathsf{E}(\mathbb{C})) \simeq \mathbb{C}$ between
configurations of `esOfConf C` and configurations of any domain-stable configuration structure
`C`. -/
def esOfConfConfigsOrderIso {E : Type*} {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : (esOfConf C).configs ≃o C.configs where
  toFun X :=
    ⟨⋃₀ ((fun p : CompletePrimes C.configs => p.1.1) '' X.1),
      hC.isPairwiseUnionClosed _ (by rintro _ ⟨p, _, rfl⟩; exact p.1.2) (by
        have hX := ((esOfConf C).mem_configs_iff X.1).mp X.2
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        exact Classical.not_not.mp fun hnc =>
          hX.1 p hp q hq ((esOfConf_conflicts_iff p q).mpr hnc))⟩
  invFun x :=
    ⟨primeBelow x, ((esOfConf C).mem_configs_iff (primeBelow x)).mpr
      ⟨fun p hp q hq hc => (esOfConf_conflicts_iff p q).mp hc <|
        ConfigurationStructure.compatible_of_union_mem <|
          hC.isStable.isBoundedUnionClosed p.1.1 p.1.2 q.1.1 q.1.2 x.1 x.2
            (Set.union_subset (mem_primeBelow_iff.mp hp) (mem_primeBelow_iff.mp hq)),
       fun p q hq hpq => mem_primeBelow_iff.mpr
        (((esOfConf_causes_iff p q).mp hpq).trans (mem_primeBelow_iff.mp hq))⟩⟩
  left_inv X := by
    ext p; simp only [mem_primeBelow_iff]
    exact ⟨mem_esOfConf_configs_of_subset_sUnion hC X p,
      fun hpX e hep => ⟨p.1.1, ⟨p, hpX, rfl⟩, hep⟩⟩
  right_inv x := by
    apply Subtype.ext
    refine Set.Subset.antisymm ?_ (fun a hax => ?_)
    · rintro e ⟨_, ⟨p, hpx, rfl⟩, hep⟩; exact mem_primeBelow_iff.mp hpx hep
    · rcases ConfigurationStructure.exists_least_config_of_mem hC x.2 hax with
        ⟨p, hpC, _, hap, hmin⟩
      let p' : CompletePrimes C.configs := ⟨⟨p, hpC⟩,
        ConfigurationStructure.isCompletePrime_of_forall_mem_iff_subset
          hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed hpC hap hmin⟩
      exact ⟨p, ⟨p', mem_primeBelow_iff.mpr ((hmin x.1 x.2).mp hax), rfl⟩, hap⟩
  map_rel_iff' {X₁ X₂} := by
    refine ⟨fun hle p hp₁ => mem_esOfConf_configs_of_subset_sUnion hC X₂ p fun e hep =>
      hle ⟨p.1.1, ⟨p, hp₁, rfl⟩, hep⟩, ?_⟩
    rintro h₁₂ e ⟨_, ⟨p, hp₁, rfl⟩, hew⟩
    exact ⟨p.1.1, ⟨p, h₁₂ hp₁, rfl⟩, hew⟩

/-! ### Connected single-event step lemmas and the stable orbits theorem -/

namespace ConfigurationStructure

variable {E : Type*}

/-- Upward single-event step inside a finite configuration: in any stable `C`, if `y ∈ C` is
strictly contained in a finite configuration `x ∈ C`, some `a ∈ x \ y` satisfies
`insert a y ∈ C`. -/
theorem exists_insert_mem_of_ssubset_finite {C : ConfigurationStructure E} (hC : C.IsStable)
    {y x : Set E} (hy : y ∈ C) (hx : x ∈ C) (hxfin : x.Finite) (hyx : y ⊂ x) :
    ∃ a ∈ x \ y, insert a y ∈ C := by
  classical
  suffices h : ∀ n : ℕ, ∀ w ∈ C, w.Finite → w.ncard = n → w ⊆ x → ¬ w ⊆ y →
      ∃ a ∈ x \ y, insert a y ∈ C from h x.ncard x hx hxfin rfl Set.Subset.rfl hyx.2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwC hwfin hn hwx hnwy
    rcases hC.isConnected w hwC (fun h0 => hnwy (h0 ▸ Set.empty_subset _)) with ⟨a, haw, hwrem⟩
    by_cases hsub : w \ {a} ⊆ y
    · have hay : a ∉ y := fun hay => hnwy fun e hew =>
        if hea : e = a then hea ▸ hay else hsub ⟨hew, hea⟩
      have huC := hC.isBoundedUnionClosed y hy w hwC x hx (Set.union_subset hyx.1 hwx)
      have heq : y ∪ w = insert a y := by
        ext e; simp only [Set.mem_union, Set.mem_insert_iff]
        exact ⟨fun h => h.elim Or.inr fun hew =>
            if hea : e = a then Or.inl hea else Or.inr (hsub ⟨hew, hea⟩),
          fun h => h.elim (fun h => Or.inr (h ▸ haw)) Or.inl⟩
      exact ⟨a, ⟨hwx haw, hay⟩, heq ▸ huC⟩
    · exact ih _ (hn ▸ Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h haw).2 rfl⟩ hwfin)
        (w \ {a}) hwrem hwfin.sdiff rfl (Set.sdiff_subset.trans hwx) hsub

/-- Downward single-event step avoiding a finite configuration `F ∈ C`: in any stable `C`, if
`y ∈ C` is not contained in `F`, some `b ∈ y \ F` satisfies `y \ {b} ∈ C`. -/
theorem exists_sdiff_singleton_mem_of_not_subset_finite {C : ConfigurationStructure E}
    (hC : C.IsStable) {y F : Set E} (hy : y ∈ C) (hF : F ∈ C) (hFfin : F.Finite)
    (hnot : ¬ y ⊆ F) : ∃ b ∈ y \ F, y \ {b} ∈ C := by
  classical
  suffices h : ∀ n : ℕ, ∀ w ∈ C, (F ∩ w).Finite → (F ∩ w).ncard = n → y \ F ⊆ w → w ⊆ y →
      ∃ b ∈ y \ F, y \ {b} ∈ C from
    h (F ∩ y).ncard y hy (hFfin.subset Set.inter_subset_left) rfl Set.sdiff_subset Set.Subset.rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwC hFwfin hn hyFw hwy
    have hwne : w ≠ ∅ := fun h0 => hnot fun e hey => by
      by_contra heF; have hew : e ∈ w := hyFw ⟨hey, heF⟩; rw [h0] at hew; exact hew
    rcases hC.isConnected w hwC hwne with ⟨b, hbw, hwrem⟩
    by_cases hbF : b ∈ F
    · have hss : F ∩ (w \ {b}) ⊂ F ∩ w :=
        ⟨Set.inter_subset_inter_right F Set.sdiff_subset, fun hsub => (hsub ⟨hbF, hbw⟩).2.2 rfl⟩
      exact ih _ (hn ▸ Set.ncard_lt_ncard hss hFwfin) (w \ {b}) hwrem
        (hFfin.subset Set.inter_subset_left) rfl
        (fun e he => ⟨hyFw he, fun heb => he.2 (heb ▸ hbF)⟩) (Set.sdiff_subset.trans hwy)
    · have huC := hC.isBoundedUnionClosed (w \ {b}) hwrem (F ∩ y) (hC.isInterClosed F hF y hy)
        y hy (Set.union_subset (Set.sdiff_subset.trans hwy) Set.inter_subset_right)
      have heq : (w \ {b}) ∪ (F ∩ y) = y \ {b} := by
        ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
        refine ⟨?_, fun ⟨hey, heb⟩ =>
          if heF : e ∈ F then Or.inr ⟨heF, hey⟩ else Or.inl ⟨hyFw ⟨hey, heF⟩, heb⟩⟩
        rintro (⟨hew, heb⟩ | ⟨heF, hey⟩)
        exacts [⟨hwy hew, heb⟩, ⟨hey, fun heb => hbF (heb ▸ heF)⟩]
      exact ⟨b, ⟨hwy hbw, hbF⟩, heq ▸ huC⟩

private theorem median_mem {C : ConfigurationStructure E} (hC : C.IsStable) {a b c : Set E}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) : (a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c) ∈ C :=
  hC.isTernaryCoherent _ (hC.isInterClosed a ha b hb) _ (hC.isInterClosed a ha c hc)
    _ (hC.isInterClosed b hb c hc)
    ⟨a, ha, Set.union_subset Set.inter_subset_left Set.inter_subset_left⟩
    ⟨c, hc, Set.union_subset Set.inter_subset_right Set.inter_subset_right⟩
    ⟨b, hb, Set.union_subset Set.inter_subset_right Set.inter_subset_left⟩

/-- Stable orbits theorem (literal stability): symmetric residuation of a stable configuration
structure `C` along any finite configuration `x ∈ C` preserves `IsStable`. -/
theorem IsStable.symmResiduation {C : ConfigurationStructure E} (hC : C.IsStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) :
    (Papers.arxiv_2510_06585.symmResiduation x C).IsStable := by
  have hconn' : (Papers.arxiv_2510_06585.symmResiduation x C).IsConnected := by
    intro z hz hzne
    have hyC : z ∆ x ∈ C := mem_symmResiduation_iff.mp hz
    have hyne : z ∆ x ≠ x := fun heq => hzne <| by
      have h1 := congrArg (· ∆ x) heq; rwa [symmDiff_symmDiff_cancel_right, symmDiff_self] at h1
    by_cases hyx : z ∆ x ⊆ x
    · rcases exists_insert_mem_of_ssubset_finite hC hyC hx hxfin (lt_of_le_of_ne hyx hyne) with
        ⟨a, ⟨hax, hany⟩, hinsC⟩
      have haz : a ∈ z := by by_contra hanz; exact hany (Or.inr ⟨hax, hanz⟩)
      have hrem : (z \ {a}) ∆ x = insert a (z ∆ x) := by
        ext e
        simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        by_cases hea : e = a <;> by_cases hex : e ∈ x <;> by_cases hez : e ∈ z <;> simp_all
      exact ⟨a, haz, mem_symmResiduation_iff.mpr (hrem ▸ hinsC)⟩
    · rcases exists_sdiff_singleton_mem_of_not_subset_finite hC hyC hx hxfin hyx with
        ⟨b, ⟨hby, hbnx⟩, hremC⟩
      have hrem : (z \ {b}) ∆ x = (z ∆ x) \ {b} := by
        ext e; simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases heb : e = b <;> by_cases hex : e ∈ x <;> by_cases hez : e ∈ z <;> simp_all
      exact ⟨b, hby.elim And.left fun h => absurd h.1 hbnx,
        mem_symmResiduation_iff.mpr (hrem ▸ hremC)⟩
  have hinter' : (Papers.arxiv_2510_06585.symmResiduation x C).IsInterClosed := by
    intro y hy y' hy'
    have hmem := median_mem hC hx (mem_symmResiduation_iff.mp hy) (mem_symmResiduation_iff.mp hy')
    have heq : (x ∩ (y ∆ x)) ∪ (x ∩ (y' ∆ x)) ∪ ((y ∆ x) ∩ (y' ∆ x)) = (y ∩ y') ∆ x := by
      ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff]
      by_cases hex : e ∈ x <;> by_cases hey : e ∈ y <;> by_cases hey' : e ∈ y' <;>
        simp [hex, hey, hey']
    exact mem_symmResiduation_iff.mpr (heq ▸ hmem)
  have hbdd' : (Papers.arxiv_2510_06585.symmResiduation x C).IsBoundedUnionClosed := by
    intro y hy y' hy' z hz hyy'z
    have hmem := median_mem hC (mem_symmResiduation_iff.mp hy) (mem_symmResiduation_iff.mp hy')
      (mem_symmResiduation_iff.mp hz)
    have heq : ((y ∆ x) ∩ (y' ∆ x)) ∪ ((y ∆ x) ∩ (z ∆ x)) ∪ ((y' ∆ x) ∩ (z ∆ x)) =
        (y ∪ y') ∆ x := by
      ext e; have hyz : e ∈ y → e ∈ z := fun h => hyy'z (Or.inl h)
      have hy'z : e ∈ y' → e ∈ z := fun h => hyy'z (Or.inr h)
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff]
      by_cases hex : e ∈ x <;> by_cases hey : e ∈ y <;> by_cases hey' : e ∈ y' <;> simp_all
    exact mem_symmResiduation_iff.mpr (heq ▸ hmem)
  refine ⟨isRooted_symmResiduation_iff.mpr hx, hconn', hbdd', hinter', ?_⟩
  intro y₀ hy₀ y₁ hy₁ y₂ hy₂ ⟨z', hz', h01⟩ ⟨z'', hz'', h12⟩ ⟨z''', hz''', h02⟩
  have hmem := median_mem hC (mem_symmResiduation_iff.mp (hbdd' y₀ hy₀ y₁ hy₁ z' hz' h01))
    (mem_symmResiduation_iff.mp (hbdd' y₀ hy₀ y₂ hy₂ z''' hz''' h02))
    (mem_symmResiduation_iff.mp (hbdd' y₁ hy₁ y₂ hy₂ z'' hz'' h12))
  have heq : (((y₀ ∪ y₁) ∆ x) ∩ ((y₀ ∪ y₂) ∆ x)) ∪ (((y₀ ∪ y₁) ∆ x) ∩ ((y₁ ∪ y₂) ∆ x)) ∪
      (((y₀ ∪ y₂) ∆ x) ∩ ((y₁ ∪ y₂) ∆ x)) = (y₀ ∪ y₁ ∪ y₂) ∆ x := by
    ext e; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff]
    by_cases hex : e ∈ x <;> by_cases h0 : e ∈ y₀ <;> by_cases h1 : e ∈ y₁ <;>
      by_cases h2 : e ∈ y₂ <;> simp [hex, h0, h1, h2]
  exact mem_symmResiduation_iff.mpr (heq ▸ hmem)

/-- Stable orbits theorem (domain stability): symmetric residuation of a domain-stable
configuration structure `C` along any finite configuration `x ∈ C` preserves `IsDomainStable`. -/
theorem IsDomainStable.symmResiduation {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) :
    (Papers.arxiv_2510_06585.symmResiduation x C).IsDomainStable := by
  have hstab' := hC.isStable.symmResiduation hx hxfin
  refine ⟨hstab', fun z hz a haz => ?_, fun Y hYC hcomp => ?_⟩
  · have hyC : z ∆ x ∈ C := mem_symmResiduation_iff.mp hz
    have hzy : z = (z ∆ x) ∆ x := (symmDiff_symmDiff_cancel_right x z).symm
    by_cases hax : a ∈ x
    · have hany : a ∉ z ∆ x := fun hay => by
        rw [hzy] at haz; exact haz.elim (fun h => h.2 hax) (fun h => h.2 hay)
      have hxyC := hC.isStable.isInterClosed x hx _ hyC
      refine ⟨(x ∩ (z ∆ x)) ∆ x, mem_symmResiduation_iff.mpr (by simpa [symmDiff_assoc] using hxyC),
        ((hxfin.subset Set.inter_subset_left).union hxfin).subset Set.symmDiff_subset_union,
        Or.inr ⟨hax, fun hxy => hany hxy.2⟩, fun e he => ?_⟩
      rw [hzy]
      exact he.elim (fun h => absurd h.1.1 h.2) fun h => Or.inr ⟨h.1, fun hey => h.2 ⟨h.1, hey⟩⟩
    · have hay : a ∈ z ∆ x := by rw [hzy] at haz; exact haz.elim And.left fun h => absurd h.1 hax
      rcases hC.isFinitaryConfig _ hyC a hay with ⟨w₀, hw₀C, hw₀fin, haw₀, hw₀y⟩
      have hw'C := hC.isStable.isBoundedUnionClosed w₀ hw₀C _ (hC.isStable.isInterClosed x hx _ hyC)
        _ hyC (Set.union_subset hw₀y Set.inter_subset_right)
      refine ⟨(w₀ ∪ (x ∩ (z ∆ x))) ∆ x,
        mem_symmResiduation_iff.mpr (by simpa [symmDiff_assoc] using hw'C),
        ((hw₀fin.union (hxfin.subset Set.inter_subset_left)).union hxfin).subset
          Set.symmDiff_subset_union, Or.inl ⟨Or.inl haw₀, hax⟩, fun e he => ?_⟩
      rw [hzy]; exact he.elim
        (fun h => Or.inl ⟨(Set.union_subset hw₀y Set.inter_subset_right) h.1, h.2⟩)
        fun h => Or.inr ⟨h.1, fun hey => h.2 (Or.inr ⟨h.1, hey⟩)⟩
  · classical
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y_base, hy_base⟩
    · simpa using hstab'.isRooted
    · let pick (e : E) : Set E := if h : ∃ y ∈ Y, e ∈ y then Classical.choose h else y_base
      have hpick_mem : ∀ e : E, pick e ∈ Y := fun e => by
        dsimp only [pick]
        by_cases hex : ∃ y ∈ Y, e ∈ y
        · rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (Classical.choose_spec hex).1
        · rw [dite_eq_right_of_eq_false (eq_false hex)]; exact hy_base
      let Y₀ : Set (Set E) := insert y_base (pick '' (x ∩ ⋃₀ Y))
      have hY₀fin : Y₀.Finite :=
        Set.Finite.insert y_base ((hxfin.subset Set.inter_subset_left).image pick)
      have hY₀sub : Y₀ ⊆ Y := by rintro w (rfl | ⟨e, _, rfl⟩); exacts [hy_base, hpick_mem e]
      let s₀ : Set E := ⋃₀ Y₀
      have hs₀_sub : s₀ ⊆ ⋃₀ Y := Set.sUnion_mono hY₀sub
      have hx_s₀ : ∀ e ∈ x, e ∈ ⋃₀ Y → e ∈ s₀ := fun e hex ⟨y, hyY, hey⟩ => by
        have hexists : ∃ w ∈ Y, e ∈ w := ⟨y, hyY, hey⟩
        refine ⟨pick e, Or.inr ⟨e, ⟨hex, hexists⟩, rfl⟩, ?_⟩
        dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hexists)]
        exact (Classical.choose_spec hexists).2
      have htriple : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, (y₁ ∪ y₂ ∪ s₀) ∆ x ∈ C := fun y₁ hy₁ y₂ hy₂ => by
        let Z : Set (Set E) := insert y₁ (insert y₂ Y₀)
        have hZsub : Z ⊆ Y := by rintro w (rfl | rfl | hw₀); exacts [hy₁, hy₂, hY₀sub hw₀]
        have hZmem := hstab'.sUnion_mem_of_finite_pairwise_compatible
          (Set.Finite.insert y₁ (Set.Finite.insert y₂ hY₀fin)) (hZsub.trans hYC)
          fun u hu v hv => hcomp u (hZsub hu) v (hZsub hv)
        exact mem_symmResiduation_iff.mp
          ((show ⋃₀ Z = y₁ ∪ y₂ ∪ s₀ by ext; simp [Z, s₀, Set.sUnion_insert, Set.union_assoc]) ▸
            hZmem)
      let V : Set (Set E) := (fun y => (y ∪ s₀) ∆ x) '' Y
      have hVC : V ⊆ C.configs := by
        rintro _ ⟨y, hyY, rfl⟩; simpa [Set.union_self] using htriple y hyY y hyY
      have hVcomp : ∀ u ∈ V, ∀ v ∈ V, C.Compatible u v := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        refine compatible_of_union_mem (hC.isStable.isBoundedUnionClosed _
          (by simpa [Set.union_self] using htriple y₁ hy₁ y₁ hy₁) _
          (by simpa [Set.union_self] using htriple y₂ hy₂ y₂ hy₂)
          ((y₁ ∪ y₂ ∪ s₀) ∆ x) (htriple y₁ hy₁ y₂ hy₂) fun e he => ?_)
        rcases he with (⟨he1, henx⟩ | ⟨hex, hen1⟩) | (⟨he2, henx⟩ | ⟨hex, hen2⟩)
        · exact Or.inl ⟨he1.elim (Or.inl ∘ Or.inl) Or.inr, henx⟩
        · exact Or.inr ⟨hex, fun h => h.elim (fun h1 => h1.elim (hen1 ∘ Or.inl)
            fun hy₂' => hen1 (Or.inr (hx_s₀ e hex ⟨y₂, hy₂, hy₂'⟩))) (hen1 ∘ Or.inr)⟩
        · exact Or.inl ⟨he2.elim (Or.inl ∘ Or.inr) Or.inr, henx⟩
        · exact Or.inr ⟨hex, fun h => h.elim (fun h1 =>
            h1.elim (fun hy₁' => hen2 (Or.inr (hx_s₀ e hex ⟨y₁, hy₁, hy₁'⟩))) (hen2 ∘ Or.inl))
            (hen2 ∘ Or.inr)⟩
      have hVeq : ⋃₀ V = (⋃₀ Y) ∆ x := by
        ext e
        simp only [V, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, Set.mem_symmDiff]
        refine ⟨fun ⟨y, hyY, h⟩ => h.elim
          (fun ⟨hs, hnx⟩ => Or.inl ⟨hs.elim (fun hy => ⟨y, hyY, hy⟩) (hs₀_sub ·), hnx⟩)
          fun ⟨hx', hny⟩ => Or.inr ⟨hx', fun heU => hny (Or.inr (hx_s₀ e hx' heU))⟩, ?_⟩
        rintro (⟨⟨y, hyY, hey⟩, henx⟩ | ⟨hex, henU⟩)
        · exact ⟨y, hyY, Or.inl ⟨Or.inl hey, henx⟩⟩
        · exact ⟨y_base, hy_base, Or.inr ⟨hex, fun h =>
            h.elim (fun heyb => henU ⟨y_base, hy_base, heyb⟩) (fun hs => henU (hs₀_sub hs))⟩⟩
      exact mem_symmResiduation_iff.mpr (hVeq ▸ hC.isPairwiseUnionClosed V hVC hVcomp)

/-- Every structure in the symmetric-residuation orbit of a stable configuration structure is
stable. -/
theorem IsStable.of_mem_orbit {C C' : ConfigurationStructure E} (hC : C.IsStable)
    (hmem : C' ∈ orbit C) : C'.IsStable :=
  let ⟨_, hx, hxfin, heq⟩ := mem_orbit_iff.mp hmem; heq ▸ hC.symmResiduation hx hxfin
theorem IsStable.of_orbitEquiv {C C' : ConfigurationStructure E} (hC : C.IsStable)
    (heq : OrbitEquiv C C') : C'.IsStable := hC.of_mem_orbit heq

/-- Every structure in the symmetric-residuation orbit of a domain-stable configuration structure is
domain-stable. -/
theorem IsDomainStable.of_mem_orbit {C C' : ConfigurationStructure E} (hC : C.IsDomainStable)
    (hmem : C' ∈ orbit C) : C'.IsDomainStable :=
  let ⟨_, hx, hxfin, heq⟩ := mem_orbit_iff.mp hmem; heq ▸ hC.symmResiduation hx hxfin
theorem IsDomainStable.of_orbitEquiv {C C' : ConfigurationStructure E} (hC : C.IsDomainStable)
    (heq : OrbitEquiv C C') : C'.IsDomainStable := hC.of_mem_orbit heq

end ConfigurationStructure

/-! ### Polarized Winskel construction on pointed configuration structures -/

/-- Polarized Winskel construction $\mathsf{E}(\mathbb{C}[x^\dagger]) =
\mathsf{E}(\mathbb{C})[\pi_{x^\dagger}]$, assigning polarity `-1` to complete primes contained in
`P.ref` and `1` otherwise. -/
noncomputable def polarizedESOfPointed {E : Type*} (P : PointedConfigurationStructure E) :
    PolarizedStructure (CompletePrimes P.base.configs) where
  events := esOfConf P.base
  polarity p := @ite _ (p.1.1 ⊆ P.ref) (Classical.propDecidable (p.1.1 ⊆ P.ref)) (-1) 1
theorem polarizedESOfPointed_def {E : Type*} (P : PointedConfigurationStructure E) :
    polarizedESOfPointed P = ⟨esOfConf P.base, fun p =>
      @ite _ (p.1.1 ⊆ P.ref) (Classical.propDecidable (p.1.1 ⊆ P.ref)) (-1) 1⟩ := rfl
@[simp, grind =] theorem polarizedESOfPointed_events {E : Type*}
    (P : PointedConfigurationStructure E) : (polarizedESOfPointed P).events = esOfConf P.base := rfl
@[simp] theorem polarizedESOfPointed_polarity_of_subset {E : Type*}
    {P : PointedConfigurationStructure E} {p : CompletePrimes P.base.configs}
    (hp : p.1.1 ⊆ P.ref) : (polarizedESOfPointed P).polarity p = -1 := by
  classical simp [polarizedESOfPointed, hp]
@[simp] theorem polarizedESOfPointed_polarity_of_not_subset {E : Type*}
    {P : PointedConfigurationStructure E} {p : CompletePrimes P.base.configs}
    (hp : ¬ p.1.1 ⊆ P.ref) : (polarizedESOfPointed P).polarity p = 1 := by
  classical simp [polarizedESOfPointed, hp]

/-- Negative events of `polarizedESOfPointed P` are the complete primes of `P.base` in `P.ref`. -/
@[simp, grind =] theorem negEvents_polarizedESOfPointed {E : Type*}
    (P : PointedConfigurationStructure E) :
    (polarizedESOfPointed P).negEvents = {p : CompletePrimes P.base.configs | p.1.1 ⊆ P.ref} := by
  ext p; rw [PolarizedStructure.mem_negEvents_iff_eq_neg_one, Set.mem_ofPred_eq]
  by_cases hp : p.1.1 ⊆ P.ref
  · rw [polarizedESOfPointed_polarity_of_subset hp]; simp [hp]
  · rw [polarizedESOfPointed_polarity_of_not_subset hp]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩

theorem negEvents_polarizedESOfPointed_eq_primeBelow {E : Type*}
    {P : PointedConfigurationStructure E} (href : P.ref ∈ P.base) :
    (polarizedESOfPointed P).negEvents = primeBelow (⟨P.ref, href⟩ : P.base.configs) := by
  ext p; rw [negEvents_polarizedESOfPointed, mem_primeBelow_iff, Set.mem_ofPred_eq]; rfl

/-- Whenever `P.base` is stable and `P.ref ∈ P.base`, `polarizedESOfPointed P` is a polarized event
structure. -/
theorem isPolarizedEventStructure_polarizedESOfPointed {E : Type*}
    {P : PointedConfigurationStructure E} (hC : P.base.IsStable) (href : P.ref ∈ P.base) :
    (polarizedESOfPointed P).IsPolarizedEventStructure := by
  rw [PolarizedStructure.isPolarizedEventStructure_def]
  refine ⟨hC.isPrimeEventStructure_esOfConf, ?_⟩
  rw [polarizedESOfPointed_events, negEvents_polarizedESOfPointed, EventStructure.mem_configs_iff]
  exact ⟨fun p hp q hq hc => (esOfConf_conflicts_iff p q).mp hc <|
    ConfigurationStructure.compatible_of_union_mem <|
      hC.isBoundedUnionClosed p.1.1 p.1.2 q.1.1 q.1.2 P.ref href (Set.union_subset hp hq),
    fun p q hq hpq => ((esOfConf_causes_iff p q).mp hpq).trans hq⟩

/-- Specialization of `isPolarizedEventStructure_polarizedESOfPointed` to `P.IsPointed`. -/
theorem isPolarizedEventStructure_polarizedESOfPointed_of_isPointed {E : Type*}
    {P : PointedConfigurationStructure E} (hC : P.base.IsStable) (hP : P.IsPointed) :
    (polarizedESOfPointed P).IsPolarizedEventStructure :=
  isPolarizedEventStructure_polarizedESOfPointed hC hP.2.1

end Papers.arxiv_2510_06585
