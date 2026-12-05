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

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompactlyGenerated.Basic

import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Preorder.Finite

/-!
# Prime Algebraic Domains, Event Structures, and the Switch Operation

This module formalizes prime algebraic domains, the unique immediate predecessor characterization of
complete primes, prime event structures, polarized event structures, and the switch operations on
unpolarized and polarized event structures from Clément Aubert and Jean Krivine, *Reversible
Computations are Computations*, arXiv:2510.06585 (ENTICS, Vol. 5, Proc. MFPS XLI, 2025), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_06585.IsConsistentSet`, `IsPairwiseConsistent`, `IsDirectedSubset`,
  `isCompactElement_iff_forall_isDirectedSubset`, `IsCompletePrime`, `CompletePrimes`,
  `primeDecompSet`, `primeBelow`: poset element properties (connecting to Mathlib's
  `IsCompactElement`) and complete prime decompositions.
* `Papers.arxiv_2510_06585.IsFinitaryPoset`, `IsCoherentPoset`, `IsPrimeAlgebraicPoset`,
  `IsPrimeAlgebraicDomain`, `immPreds`, `mem_immPreds_iff_covBy`,
  `isCompletePrime_iff_exists_immPreds_singleton`: prime algebraic domains and the sharp unique
  immediate predecessor characterization of complete primes.
* `Papers.arxiv_2510_06585.EventStructure`, `switch`, `isPrimeEventStructure_switch`,
  `mem_configs_switch_self`, `mem_configs_switch_iff`, `switch_switch`,
  `orthogonalEvents_switch_iff`: prime event structures and the involutive switch operation.
* `Papers.arxiv_2510_06585.PolarizedStructure`, `polarizedSwitch`, `negEvents_polarizedSwitch`,
  `isPolarizedEventStructure_polarizedSwitch`, `polarizedSwitch_polarizedSwitch`: polarized event
  structures and the polarized switch operation.

## Source correspondence

* `\label{def:PES}`, `\label{eq:pch}` — `EventStructure`, `EventStructure.IsPrimeEventStructure`,
  `EventStructure.configs`, `IsEventStructureIso`, `EventStructureIsomorphic`
* `\label{def:prime}`, `\label{def:prime-alg}` — `IsConsistentSet`, `IsPairwiseConsistent`,
  `IsDirectedSubset`, `isCompactElement_iff_forall_isDirectedSubset` (`IsCompactElement`),
  `IsCompletePrime`, `CompletePrimes`, `primeDecompSet`, `primeBelow`, `IsFinitaryPoset`,
  `IsCoherentPoset`, `IsPrimeAlgebraicPoset`, `IsPrimeAlgebraicDomain`
* `\label{def:polarized-event-structure}` — `PolarizedStructure`, `PolarizedStructure.negEvents`,
  `PolarizedStructure.IsPolarizedEventStructure`, `IsPolarizedIso`, `PolarizedIsomorphic`
* `\label{prop:Bal_etal17}` / `\label{prop:prime-complete-pred}` — `immPreds`,
  `mem_immPreds_iff_covBy`, `isCompletePrime_iff_exists_immPreds_singleton`,
  `isCompletePrime_iff_of_isCompactElement`, `isCompletePrime_iff_of_finite`
* `\label{def:switch}`, `\label{ex:rec2}` (`figures/event-structure1.tex`) — `switch`,
  `isPrimeEventStructure_switch`, `mem_configs_switch_self`, `switch_switch`,
  `orthogonalEvents_switch_iff`, `FigEvent1`, `figES1`, `figES1_switch_relations`
* `\label{def:switch-polarized}` — `polarizedSwitch`, `negEvents_polarizedSwitch`,
  `isPolarizedEventStructure_polarizedSwitch`, `polarizedSwitch_polarizedSwitch`

## Formalization Notes

Self-contained discrepancy witnesses in `arXiv:2510.06585` (see `README.md#formalization-notes`):
1. `\label{def:prime}`: requiring $Y \neq \emptyset$ in pairwise consistency makes $\bot$ vacuously
   prime (`isLiteralCompletePrime_bot`, `immPreds_false_eq_empty`), and requiring
   $\bigsqcup^{\mathbb{P}} Y \in Y$ in directedness makes every element compact
   (`isLiteralCompact_every`).
2. `\label{prop:Bal_etal17}`: forward direction requires bounded binary joins (`BowTieBot`,
   `isPrimeAlgebraicDomain_bowTieBot`, `not_exists_immPreds_bowTieBot_p_singleton`) and coherence /
   existence of $\bigsqcup \emptyset$ (`DiscreteTwo`, `immPreds_discreteTwo_a`); converse requires
   finite principal downset even in finitary coherent prime algebraic domains with bounded binary
   joins (`ADomain`, `immPreds_aDomain_topElem`, `not_isCompletePrime_aDomain_topElem`).
3. `\label{def:switch}`: the literal conflict clause $a < b \wedge a \in X \wedge b \notin X$ is
   asymmetric (`literalSwitch`, `not_isPrimeEventStructure_literalSwitch_bool`).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2510_06585

/-! ### Partial Order Elements, Complete Primes, and Prime Algebraic Domains -/

section PosetElementProperties

variable {P : Type*} [PartialOrder P]

/-- A subset $Y \subseteq P$ is consistent when it admits a least upper bound in $P$. -/
def IsConsistentSet (Y : Set P) : Prop := ∃ x : P, IsLUB Y x

theorem isConsistentSet_def (Y : Set P) : IsConsistentSet Y ↔ ∃ x : P, IsLUB Y x := Iff.rfl

@[simp]
theorem isConsistentSet_singleton (x : P) : IsConsistentSet ({x} : Set P) := ⟨x, isLUB_singleton⟩

theorem isConsistentSet_pair_comm (x y : P) :
    IsConsistentSet ({x, y} : Set P) ↔ IsConsistentSet ({y, x} : Set P) := by rw [Set.pair_comm]

/-- A subset $Y \subseteq P$ is pairwise consistent when every pair of elements in $Y$ forms a
consistent set (allowing $Y = \emptyset$, following Winskel's standard convention). -/
def IsPairwiseConsistent (Y : Set P) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, IsConsistentSet ({x, y} : Set P)

theorem isPairwiseConsistent_def (Y : Set P) :
    IsPairwiseConsistent Y ↔ ∀ x ∈ Y, ∀ y ∈ Y, IsConsistentSet ({x, y} : Set P) := Iff.rfl

@[simp]
theorem isPairwiseConsistent_empty : IsPairwiseConsistent (∅ : Set P) := fun _ hx ↦ False.elim hx

@[simp]
theorem isPairwiseConsistent_singleton (x : P) : IsPairwiseConsistent ({x} : Set P) := by
  intro a ha b hb
  rcases Set.mem_singleton_iff.mp ha with rfl; rcases Set.mem_singleton_iff.mp hb with rfl; simp

theorem IsConsistentSet.isPairwiseConsistent_of_bdd_pair {Y : Set P}
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hY : IsConsistentSet Y) : IsPairwiseConsistent Y :=
  let ⟨z, hz⟩ := hY; fun a ha b hb ↦ hbdd a b z (hz.1 ha) (hz.1 hb)

/-- A subset $Y \subseteq P$ is directed when it is nonempty and every pair of elements in $Y$ has
an upper bound inside $Y$. -/
def IsDirectedSubset (Y : Set P) : Prop := Y.Nonempty ∧ DirectedOn (· ≤ ·) Y

theorem isDirectedSubset_def (Y : Set P) :
    IsDirectedSubset Y ↔ Y.Nonempty ∧ DirectedOn (· ≤ ·) Y := Iff.rfl

@[simp]
theorem isDirectedSubset_singleton (x : P) : IsDirectedSubset ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, directedOn_singleton x⟩

theorem IsDirectedSubset.isPairwiseConsistent_of_bdd_pair {Y : Set P}
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hY : IsDirectedSubset Y) : IsPairwiseConsistent Y :=
  fun a ha b hb ↦ let ⟨z, _, haz, hbz⟩ := hY.2 a ha b hb; hbdd a b z haz hbz

/-- Equivalence between Mathlib's canonical `IsCompactElement` and the directed-subset
characterization of compact elements. -/
theorem isCompactElement_iff_forall_isDirectedSubset {x : P} :
    IsCompactElement x ↔
      ∀ Y : Set P, IsDirectedSubset Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y :=
  ⟨fun h Y ⟨hne, hdir⟩ s hs hxs ↦ h Y s hne hdir hs hxs,
   fun h Y s hne hdir hs hxs ↦ h Y ⟨hne, hdir⟩ s hs hxs⟩

/-- An element $x \in P$ is a complete prime when whenever $x$ lies below the least upper bound of a
pairwise consistent subset $Y$, $x$ already lies below some member of $Y$. -/
def IsCompletePrime (x : P) : Prop :=
  ∀ Y : Set P, IsPairwiseConsistent Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y

theorem isCompletePrime_def (x : P) :
    IsCompletePrime x ↔
      ∀ Y : Set P, IsPairwiseConsistent Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y := Iff.rfl

/-- Every complete prime element is compact (`IsCompactElement`) in any partial order where bounded
pairs admit least upper bounds. -/
theorem IsCompletePrime.isCompactElement_of_bdd_pair {x : P}
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hx : IsCompletePrime x) : IsCompactElement x :=
  isCompactElement_iff_forall_isDirectedSubset.mpr
    fun Y hY s hs hxs ↦ hx Y (hY.isPairwiseConsistent_of_bdd_pair hbdd) s hs hxs

/-- A least element $\bot$ is never a complete prime, because $\bot = \bigsqcup \emptyset$ while
$\emptyset$ has no elements. -/
theorem IsCompletePrime.not_bot [OrderBot P] (h : IsCompletePrime (⊥ : P)) : False := by
  obtain ⟨_, hy, _⟩ := h ∅ isPairwiseConsistent_empty ⊥ isLUB_empty le_rfl; exact hy

/-- If $b$ is a least element of $P$, then $b$ is not a complete prime. -/
theorem not_isCompletePrime_of_forall_le {b : P} (hb : ∀ x : P, b ≤ x) : ¬ IsCompletePrime b := by
  intro hprime
  obtain ⟨_, hy, _⟩ := hprime ∅ isPairwiseConsistent_empty b ⟨by simp, fun x _ ↦ hb x⟩ le_rfl
  exact hy

/-- The prime decomposition set $\lfloor x \rfloor_P = {\downarrow}_P \{x\} \cap \mathsf{Pr}(P)$ of
complete prime elements below $x$ in $P$. -/
def primeDecompSet (x : P) : Set P := {p : P | p ≤ x ∧ IsCompletePrime p}

@[simp, grind =]
theorem mem_primeDecompSet_iff {p x : P} :
    p ∈ primeDecompSet x ↔ p ≤ x ∧ IsCompletePrime p := Iff.rfl

theorem primeDecompSet_mono {x y : P} (hxy : x ≤ y) : primeDecompSet x ⊆ primeDecompSet y :=
  fun _ hp ↦ ⟨hp.1.trans hxy, hp.2⟩

end PosetElementProperties

/-- The subtype $\mathsf{Pr}(P)$ of complete prime elements of a partial order $P$. -/
abbrev CompletePrimes (P : Type*) [PartialOrder P] : Type _ := {p : P // IsCompletePrime p}

/-- A partial order $P$ is finitary when every compact element (`IsCompactElement`) has a finite
principal downset. -/
def IsFinitaryPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ x : P, IsCompactElement x → {y : P | y ≤ x}.Finite

theorem isFinitaryPoset_def (P : Type*) [PartialOrder P] :
    IsFinitaryPoset P ↔ ∀ x : P, IsCompactElement x → {y : P | y ≤ x}.Finite := Iff.rfl

/-- A partial order $P$ is coherent when every pairwise consistent subset admits a least upper
bound. -/
def IsCoherentPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ Y : Set P, IsPairwiseConsistent Y → IsConsistentSet Y

theorem isCoherentPoset_def (P : Type*) [PartialOrder P] :
    IsCoherentPoset P ↔ ∀ Y : Set P, IsPairwiseConsistent Y → IsConsistentSet Y := Iff.rfl

/-- A partial order $P$ is prime algebraic when every element is the least upper bound of the
complete prime elements below it. -/
def IsPrimeAlgebraicPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ x : P, IsLUB (primeDecompSet x) x

theorem isPrimeAlgebraicPoset_def (P : Type*) [PartialOrder P] :
    IsPrimeAlgebraicPoset P ↔ ∀ x : P, IsLUB (primeDecompSet x) x := Iff.rfl

/-- A prime algebraic domain is a partial order that is finitary, coherent, and prime algebraic. -/
def IsPrimeAlgebraicDomain (P : Type*) [PartialOrder P] : Prop :=
  IsFinitaryPoset P ∧ IsCoherentPoset P ∧ IsPrimeAlgebraicPoset P

theorem isPrimeAlgebraicDomain_def (P : Type*) [PartialOrder P] :
    IsPrimeAlgebraicDomain P ↔
      IsFinitaryPoset P ∧ IsCoherentPoset P ∧ IsPrimeAlgebraicPoset P := Iff.rfl

section PosetDomainLemmas

variable {P : Type*} [PartialOrder P]

/-- The set of complete primes (as elements of `CompletePrimes P`) lying below $x$. -/
def primeBelow (x : P) : Set (CompletePrimes P) := {p : CompletePrimes P | (p : P) ≤ x}

@[simp, grind =]
theorem mem_primeBelow_iff {p : CompletePrimes P} {x : P} : p ∈ primeBelow x ↔ (p : P) ≤ x :=
  Iff.rfl

@[simp]
theorem image_val_primeBelow (x : P) : Subtype.val '' primeBelow x = primeDecompSet x := by
  ext p; exact ⟨fun ⟨⟨_, hq⟩, hqx, hqp⟩ ↦ hqp ▸ ⟨hqx, hq⟩, fun ⟨hpx, hp⟩ ↦ ⟨⟨p, hp⟩, hpx, rfl⟩⟩

/-- Every coherent partial order possesses a least element, obtained as the least upper bound of the
empty pairwise consistent subset. -/
theorem IsCoherentPoset.exists_least (hcoh : IsCoherentPoset P) : ∃ b : P, ∀ x : P, b ≤ x := by
  obtain ⟨b, hb⟩ := hcoh ∅ isPairwiseConsistent_empty; exact ⟨b, fun x ↦ hb.2 (by simp)⟩

/-- In a prime algebraic partial order, $x \le y$ holds if and only if every complete prime below
$x$ also lies below $y$. -/
theorem IsPrimeAlgebraicPoset.le_iff_primeDecompSet_subset (hpa : IsPrimeAlgebraicPoset P)
    {x y : P} : x ≤ y ↔ primeDecompSet x ⊆ primeDecompSet y :=
  ⟨primeDecompSet_mono, fun hsub ↦ (hpa x).2 fun _ hp ↦ (hsub hp).1⟩

/-! ### Literal Source Formulations and Discrepancy Witnesses for `def:prime` -/

/-- Literal pairwise consistency requiring nonemptiness alongside pairwise consistency. -/
def IsLiteralPairwiseConsistent (Y : Set P) : Prop := Y.Nonempty ∧ IsPairwiseConsistent Y

theorem isLiteralPairwiseConsistent_def (Y : Set P) :
    IsLiteralPairwiseConsistent Y ↔ Y.Nonempty ∧ IsPairwiseConsistent Y := Iff.rfl

/-- Literal complete primality quantified only over nonempty pairwise consistent subsets. -/
def IsLiteralCompletePrime (x : P) : Prop :=
  ∀ Y : Set P, IsLiteralPairwiseConsistent Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y

theorem isLiteralCompletePrime_def (x : P) :
    IsLiteralCompletePrime x ↔
      ∀ Y : Set P, IsLiteralPairwiseConsistent Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y :=
  Iff.rfl

/-- Every genuine complete prime satisfies `IsLiteralCompletePrime`. -/
theorem IsCompletePrime.isLiteralCompletePrime {x : P} (hx : IsCompletePrime x) :
    IsLiteralCompletePrime x :=
  fun Y hY s hs hxs ↦ hx Y hY.2 s hs hxs

/-- Literal directedness requiring the least upper bound of $Y$ to belong to $Y$ itself. -/
def IsLiteralDirected (Y : Set P) : Prop := Y.Nonempty ∧ ∃ s ∈ Y, IsLUB Y s

/-- Literal compactness quantified over subsets that already contain their own least upper bound. -/
def IsLiteralCompact (x : P) : Prop :=
  ∀ Y : Set P, IsLiteralDirected Y → ∀ s : P, IsLUB Y s → x ≤ s → ∃ y ∈ Y, x ≤ y

/-- Under the literal nonempty pairwise-consistency condition, the bottom element of any bounded
partial order is vacuously a complete prime. -/
theorem isLiteralCompletePrime_bot [OrderBot P] : IsLiteralCompletePrime (⊥ : P) :=
  fun _ ⟨⟨y, hy⟩, _⟩ _ _ _ ↦ ⟨y, hy, bot_le⟩

/-- Under the literal $\bigsqcup Y \in Y$ directedness condition, every element of every partial
order is trivially compact. -/
theorem isLiteralCompact_every (x : P) : IsLiteralCompact x :=
  fun _ ⟨_, s₀, hs₀Y, hs₀⟩ _ hs hxs ↦ ⟨s₀, hs₀Y, hs.unique hs₀ ▸ hxs⟩

/-! ### Immediate Predecessors and Unique-Predecessor Characterization -/

/-- The set $\mathrm{pred}_P(x) = \max_P({\downarrow}_P \{x\} \setminus \{x\})$ of immediate
predecessors of $x$ in $P$, i.e., maximal elements strictly below $x$. -/
def immPreds (x : P) : Set P := {y : P | y < x ∧ ∀ z : P, y ≤ z → z < x → z = y}

@[simp, grind =]
theorem mem_immPreds_iff {x y : P} :
    y ∈ immPreds x ↔ y < x ∧ ∀ z : P, y ≤ z → z < x → z = y := Iff.rfl

/-- Membership in `immPreds x` coincides with Mathlib's covering relation `y ⋖ x` (`CovBy`). -/
theorem mem_immPreds_iff_covBy {x y : P} : y ∈ immPreds x ↔ y ⋖ x :=
  ⟨fun ⟨hyx, hmax⟩ ↦ ⟨hyx, fun _ hcy hcx ↦ ne_of_gt hcy (hmax _ (le_of_lt hcy) hcx)⟩,
   fun ⟨hyx, hcov⟩ ↦ ⟨hyx, fun _ hyz hzx ↦
     (eq_or_lt_of_le hyz).elim Eq.symm fun hyz' ↦ False.elim (hcov hyz' hzx)⟩⟩

@[simp]
theorem immPreds_bot_eq_empty [OrderBot P] : immPreds (⊥ : P) = ∅ := by ext y; simp [not_lt_bot]

/-- On `Bool`, `false` satisfies `IsLiteralCompletePrime` yet has empty `immPreds`. -/
theorem immPreds_false_eq_empty :
    IsLiteralCompletePrime false ∧ immPreds false = (∅ : Set Bool) :=
  ⟨isLiteralCompletePrime_bot, immPreds_bot_eq_empty⟩

/-- If the principal downset of $x$ is finite, every element strictly below $x$ lies below an
immediate predecessor of $x$. -/
theorem exists_le_mem_immPreds_of_lt {x y : P} (hfin : {z : P | z ≤ x}.Finite) (hyx : y < x) :
    ∃ m ∈ immPreds x, y ≤ m := by
  have hfinStrict : {z : P | z < x}.Finite := hfin.subset fun _ hz ↦ le_of_lt hz
  obtain ⟨m, hym, hmax⟩ := hfinStrict.exists_le_maximal hyx
  exact ⟨m, ⟨hmax.1, fun z hmz hzx ↦ le_antisymm (hmax.2 hzx hmz) hmz⟩, hym⟩

/-- Forward direction of the unique-predecessor characterization: in a coherent partial order where
bounded pairs are consistent, every complete prime $x$ with finite principal downset admits a unique
immediate predecessor. -/
theorem IsCompletePrime.exists_immPreds_singleton {x : P} (hcoh : IsCoherentPoset P)
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hfin : {z : P | z ≤ x}.Finite) (hx : IsCompletePrime x) : ∃ y : P, immPreds x = {y} := by
  obtain ⟨b, hb⟩ := hcoh.exists_least
  obtain ⟨y, hy, _⟩ := exists_le_mem_immPreds_of_lt hfin
    (lt_of_le_of_ne (hb x) fun hbeq ↦ not_isCompletePrime_of_forall_le hb (hbeq ▸ hx))
  refine ⟨y, Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun y' hy' ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨s, hs⟩ := hbdd y y' x (le_of_lt hy.1) (le_of_lt hy'.1)
  have hsx : s ≤ x := hs.2 fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hzy'
    · exact le_of_lt hy.1
    · exact Set.mem_singleton_iff.mp hzy' ▸ le_of_lt hy'.1
  have hs_eq_x : s = x := (lt_or_eq_of_le hsx).elim (fun hslt ↦ absurd
    ((hy'.2 s (hs.1 (Set.mem_insert_of_mem y (Set.mem_singleton y'))) hslt).symm.trans
      (hy.2 s (hs.1 (Set.mem_insert y {y'})) hslt)) hne) id
  have hpc := IsConsistentSet.isPairwiseConsistent_of_bdd_pair hbdd ⟨s, hs⟩
  obtain ⟨w, hw, hxw⟩ := hx {y, y'} hpc s hs (hs_eq_x ▸ le_rfl)
  rcases Set.mem_insert_iff.mp hw with rfl | hwy'
  · exact not_lt_of_ge hxw hy.1
  · exact not_lt_of_ge (Set.mem_singleton_iff.mp hwy' ▸ hxw) hy'.1

/-- Converse direction of the unique-predecessor characterization: in a prime algebraic partial
order, every element $x$ with finite principal downset and a unique immediate predecessor is a
complete prime. -/
theorem isCompletePrime_of_immPreds_singleton {x y : P}
    (hpa : IsPrimeAlgebraicPoset P) (hfin : {z : P | z ≤ x}.Finite)
    (himm : immPreds x = {y}) : IsCompletePrime x := by
  have hyx : y < x := (himm ▸ Set.mem_singleton y : y ∈ immPreds x).1
  by_contra hnotp
  refine not_lt_of_ge (hpa.le_iff_primeDecompSet_subset.mpr fun p ⟨hpx, hp⟩ ↦ ?_) hyx
  obtain ⟨m, hm, hpm⟩ := exists_le_mem_immPreds_of_lt hfin
    (lt_of_le_of_ne hpx fun hpeq ↦ hnotp (hpeq ▸ hp))
  exact ⟨Set.mem_singleton_iff.mp (himm ▸ hm) ▸ hpm, hp⟩

/-- Sharp unique-predecessor characterization of complete primes: in a coherent prime algebraic
partial order where bounded pairs admit least upper bounds, an element $x$ with finite principal
downset is a complete prime if and only if its set of immediate predecessors is a singleton. -/
theorem isCompletePrime_iff_exists_immPreds_singleton {x : P}
    (hcoh : IsCoherentPoset P) (hpa : IsPrimeAlgebraicPoset P)
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hfin : {z : P | z ≤ x}.Finite) : IsCompletePrime x ↔ ∃ y : P, immPreds x = {y} :=
  ⟨fun hx ↦ hx.exists_immPreds_singleton hcoh hbdd hfin,
   fun ⟨_, hy⟩ ↦ isCompletePrime_of_immPreds_singleton hpa hfin hy⟩

/-- Specialization of the unique-predecessor characterization to compact elements
(`IsCompactElement`) of a prime algebraic domain in which bounded pairs are consistent. -/
theorem isCompletePrime_iff_of_isCompactElement {x : P} (hdom : IsPrimeAlgebraicDomain P)
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P))
    (hx : IsCompactElement x) : IsCompletePrime x ↔ ∃ y : P, immPreds x = {y} :=
  isCompletePrime_iff_exists_immPreds_singleton hdom.2.1 hdom.2.2 hbdd (hdom.1 x hx)

/-- Specialization of the unique-predecessor characterization to arbitrary elements of a finite
coherent prime algebraic partial order in which bounded pairs are consistent. -/
theorem isCompletePrime_iff_of_finite [Finite P]
    (hcoh : IsCoherentPoset P) (hpa : IsPrimeAlgebraicPoset P)
    (hbdd : ∀ a b z : P, a ≤ z → b ≤ z → IsConsistentSet ({a, b} : Set P)) (x : P) :
    IsCompletePrime x ↔ ∃ y : P, immPreds x = {y} :=
  isCompletePrime_iff_exists_immPreds_singleton hcoh hpa hbdd (Set.toFinite _)

end PosetDomainLemmas

/-! ### Counterexamples Showing Necessity of Bounded Joins, Coherence, and Finite Downsets -/

section PosetCounterexamples

/-- Five-element bowtie partial order with bottom: $\bot < y_1, y_2 < p, q$, witnessing that even
in a finite finitary, coherent, prime algebraic domain (`IsPrimeAlgebraicDomain`), if bounded pairs
need not admit least upper bounds (`{y_1, y_2}` is bounded by both `p` and `q` yet has no least
upper bound), a complete prime can have two distinct immediate predecessors. -/
inductive BowTieBot : Type
  | bot | y1 | y2 | p | q
  deriving DecidableEq

/-- Finite enumeration of `BowTieBot`. -/
instance instFintypeBowTieBot : Fintype BowTieBot where
  elems := {.bot, .y1, .y2, .p, .q}
  complete x := by cases x <;> decide

/-- Boolean order test on `BowTieBot`: $\bot$ is least, $y_1, y_2$ lie strictly below $p, q$, with
$y_1, y_2$ incomparable and $p, q$ maximal. -/
def bowTieLe : BowTieBot → BowTieBot → Bool
  | .bot, _ => true
  | x, .p => x == .bot || x == .y1 || x == .y2 || x == .p
  | x, .q => x == .bot || x == .y1 || x == .y2 || x == .q
  | .y1, .y1 => true
  | .y2, .y2 => true
  | _, _ => false

/-- Partial order structure on `BowTieBot` induced by `bowTieLe`. -/
instance instPartialOrderBowTieBot : PartialOrder BowTieBot where
  le a b := bowTieLe a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

/-- Decidable `≤` relation on `BowTieBot`. -/
instance instDecidableLEBowTieBot : DecidableRel (· ≤ · : BowTieBot → BowTieBot → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (bowTieLe a b = true))

/-- Decidable `<` relation on `BowTieBot`. -/
instance instDecidableLTBowTieBot : DecidableRel (· < · : BowTieBot → BowTieBot → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

private theorem bowTieBot_not_consistent_y1_y2 :
    ¬ IsConsistentSet ({BowTieBot.y1, BowTieBot.y2} : Set BowTieBot) := by
  rintro ⟨u, hu⟩
  have hy1u : BowTieBot.y1 ≤ u := hu.1 (Set.mem_insert _ _)
  have hy2u : BowTieBot.y2 ≤ u := hu.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hup : u ≤ BowTieBot.p := hu.2 fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · decide
    · rw [Set.mem_singleton_iff.mp h]; decide
  have huq : u ≤ BowTieBot.q := hu.2 fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · decide
    · rw [Set.mem_singleton_iff.mp h]; decide
  cases u <;> revert hy1u hy2u hup huq <;> decide

private theorem bowTieBot_not_consistent_p_q :
    ¬ IsConsistentSet ({BowTieBot.p, BowTieBot.q} : Set BowTieBot) := by
  rintro ⟨u, hu⟩
  have hpu : BowTieBot.p ≤ u := hu.1 (Set.mem_insert _ _)
  have hqu : BowTieBot.q ≤ u := hu.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  cases u <;> revert hpu hqu <;> decide

private theorem bowTieBot_lub_mem {Y : Set BowTieBot} {s : BowTieBot}
    (hpc : IsPairwiseConsistent Y) (hs : IsLUB Y s) (hs_ne : s ≠ .bot) : s ∈ Y := by
  by_contra hsY
  have top_case : ∀ (hsp : s = .p ∨ s = .q), False := fun hsp ↦ by
    by_cases hy1 : BowTieBot.y1 ∈ Y
    · have hy2 : BowTieBot.y2 ∉ Y := fun hy2 ↦
        bowTieBot_not_consistent_y1_y2 (hpc .y1 hy1 .y2 hy2)
      have hub : ∀ z ∈ Y, z ≤ BowTieBot.y1 := fun z hz ↦ by
        have hzs := hs.1 hz
        rcases hsp with rfl | rfl <;>
          (cases z <;> first | exact absurd hz hsY | exact absurd hz hy2 | revert hzs; decide)
      have hsy1 := hs.2 hub; rcases hsp with rfl | rfl <;> revert hsy1 <;> decide
    · have hub : ∀ z ∈ Y, z ≤ BowTieBot.y2 := fun z hz ↦ by
        have hzs := hs.1 hz
        rcases hsp with rfl | rfl <;>
          (cases z <;> first | exact absurd hz hsY | exact absurd hz hy1 | revert hzs; decide)
      have hsy2 := hs.2 hub; rcases hsp with rfl | rfl <;> revert hsy2 <;> decide
  cases s with
  | bot => exact hs_ne rfl
  | y1 =>
    have h : BowTieBot.y1 ≤ .bot := hs.2 fun z hz ↦ by
      have hzy := hs.1 hz; cases z <;> first | exact absurd hz hsY | revert hzy; decide
    revert h; decide
  | y2 =>
    have h : BowTieBot.y2 ≤ .bot := hs.2 fun z hz ↦ by
      have hzy := hs.1 hz; cases z <;> first | exact absurd hz hsY | revert hzy; decide
    revert h; decide
  | p => exact top_case (Or.inl rfl)
  | q => exact top_case (Or.inr rfl)

private theorem isCompletePrime_bowTieBot_of_ne_bot {e : BowTieBot} (he : e ≠ .bot) :
    IsCompletePrime e := fun _ hpc s hs hes ↦
  ⟨s, bowTieBot_lub_mem hpc hs
    (by rintro rfl; cases e <;> first | exact he rfl | revert hes; decide), hes⟩

/-- `BowTieBot.p` is a complete prime in `BowTieBot`. -/
theorem isCompletePrime_bowTieBot_p : IsCompletePrime BowTieBot.p :=
  isCompletePrime_bowTieBot_of_ne_bot (by decide)

/-- `BowTieBot` is coherent: because `{y1, y2}` and `{p, q}` are not consistent, every pairwise
consistent subset is a chain and admits a least upper bound. -/
theorem isCoherentPoset_bowTieBot : IsCoherentPoset BowTieBot := by
  intro Y hpc
  by_cases hp : BowTieBot.p ∈ Y
  · have hnq : BowTieBot.q ∉ Y := fun hq ↦ bowTieBot_not_consistent_p_q (hpc .p hp .q hq)
    exact ⟨.p, ⟨fun z hz ↦ by cases z <;> first | exact absurd hz hnq | decide,
      fun _ hu ↦ hu hp⟩⟩
  · by_cases hq : BowTieBot.q ∈ Y
    · exact ⟨.q, ⟨fun z hz ↦ by cases z <;> first | exact absurd hz hp | decide,
        fun _ hu ↦ hu hq⟩⟩
    · by_cases hy1 : BowTieBot.y1 ∈ Y
      · have hny2 : BowTieBot.y2 ∉ Y := fun hy2 ↦
          bowTieBot_not_consistent_y1_y2 (hpc .y1 hy1 .y2 hy2)
        exact ⟨.y1, ⟨fun z hz ↦ by
          cases z <;> first | exact absurd hz hp | exact absurd hz hq | exact absurd hz hny2 |
            decide, fun _ hu ↦ hu hy1⟩⟩
      · by_cases hy2 : BowTieBot.y2 ∈ Y
        · exact ⟨.y2, ⟨fun z hz ↦ by
            cases z <;> first | exact absurd hz hp | exact absurd hz hq | exact absurd hz hy1 |
              decide, fun _ hu ↦ hu hy2⟩⟩
        · exact ⟨.bot, ⟨fun z hz ↦ by
            cases z <;> first | exact absurd hz hp | exact absurd hz hq | exact absurd hz hy1 |
              exact absurd hz hy2 | decide, fun z _ ↦ by cases z <;> decide⟩⟩

/-- `BowTieBot` is a prime algebraic partial order: every non-bottom element is itself a complete
prime, while `bot` is the least upper bound of the empty prime decomposition set. -/
theorem isPrimeAlgebraicPoset_bowTieBot : IsPrimeAlgebraicPoset BowTieBot := by
  intro x; cases x with
  | bot => exact ⟨fun _ hz ↦ hz.1, fun z _ ↦ by cases z <;> decide⟩
  | y1 => exact ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz ⟨le_rfl,
      isCompletePrime_bowTieBot_of_ne_bot (by decide)⟩⟩
  | y2 => exact ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz ⟨le_rfl,
      isCompletePrime_bowTieBot_of_ne_bot (by decide)⟩⟩
  | p => exact ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz ⟨le_rfl, isCompletePrime_bowTieBot_p⟩⟩
  | q => exact ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz ⟨le_rfl,
      isCompletePrime_bowTieBot_of_ne_bot (by decide)⟩⟩

/-- `BowTieBot` satisfies all three axioms of `IsPrimeAlgebraicDomain` (finitary, coherent, and
prime algebraic), yet lacks consistency of bounded pairs (`y1, y2 ≤ p` without a join). -/
theorem isPrimeAlgebraicDomain_bowTieBot : IsPrimeAlgebraicDomain BowTieBot :=
  ⟨fun _ _ ↦ Set.toFinite _, isCoherentPoset_bowTieBot, isPrimeAlgebraicPoset_bowTieBot⟩

/-- In `BowTieBot`, the immediate predecessors of `p` are both `y1` and `y2`. -/
theorem immPreds_bowTieBot_p : immPreds BowTieBot.p = ({.y1, .y2} : Set BowTieBot) := by
  ext z; simp only [mem_immPreds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzlt, hmax⟩
    cases z with
    | bot => cases hmax .y1 (by decide) (by decide)
    | y1 => exact Or.inl rfl
    | y2 => exact Or.inr rfl
    | p => exact absurd rfl (ne_of_lt hzlt)
    | q => revert hzlt; decide
  · rintro (rfl | rfl)
    · refine ⟨by decide, fun w hwy1 hwp ↦ ?_⟩; cases w <;> revert hwy1 hwp <;> decide
    · refine ⟨by decide, fun w hwy2 hwp ↦ ?_⟩; cases w <;> revert hwy2 hwp <;> decide

/-- Counterexample to the unguarded forward direction of unique immediate predecessors:
`BowTieBot` is a prime algebraic domain and `BowTieBot.p` is a complete prime, yet
`immPreds BowTieBot.p` is not a singleton. -/
theorem not_exists_immPreds_bowTieBot_p_singleton :
    ¬ ∃ y : BowTieBot, immPreds BowTieBot.p = {y} := by
  rintro ⟨y, hy⟩
  have hmem1 : BowTieBot.y1 ∈ ({y} : Set BowTieBot) := by rw [← hy, immPreds_bowTieBot_p]; simp
  have hmem2 : BowTieBot.y2 ∈ ({y} : Set BowTieBot) := by rw [← hy, immPreds_bowTieBot_p]; simp
  cases (Set.mem_singleton_iff.mp hmem1).trans (Set.mem_singleton_iff.mp hmem2).symm

/-- Two-element discrete partial order `{a, b}` (`x ≤ y ↔ x = y`), witnessing that without
`IsCoherentPoset` (existence of $\bigsqcup \emptyset = \bot$), a finitary prime algebraic poset in
which bounded pairs are consistent can have complete primes with empty `immPreds`. -/
inductive DiscreteTwo : Type | a | b deriving DecidableEq

/-- Finite enumeration of `DiscreteTwo`. -/
instance instFintypeDiscreteTwo : Fintype DiscreteTwo where
  elems := {.a, .b}
  complete x := by cases x <;> decide

/-- Discrete partial order on `DiscreteTwo` (`x ≤ y ↔ x = y`). -/
instance instPartialOrderDiscreteTwo : PartialOrder DiscreteTwo where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private theorem isCompletePrime_discreteTwo (x : DiscreteTwo) : IsCompletePrime x := by
  intro Y _ s hs hxs; subst hxs
  by_contra hnone; push Not at hnone
  have hxY : x ∉ Y := fun hxY ↦ hnone x hxY rfl
  cases x with
  | a =>
    have hub : DiscreteTwo.b ∈ upperBounds Y := fun y hy ↦ by
      cases y; exacts [absurd hy hxY, rfl]
    cases hs.2 hub
  | b =>
    have hub : DiscreteTwo.a ∈ upperBounds Y := fun y hy ↦ by
      cases y; exacts [rfl, absurd hy hxY]
    cases hs.2 hub

/-- `DiscreteTwo` is finitary, prime algebraic, and has consistent bounded pairs, yet fails
`IsCoherentPoset` at `∅` and has `immPreds .a = ∅` despite `IsCompletePrime DiscreteTwo.a`. -/
theorem immPreds_discreteTwo_a :
    IsFinitaryPoset DiscreteTwo ∧ IsPrimeAlgebraicPoset DiscreteTwo ∧
    (∀ u v z : DiscreteTwo, u ≤ z → v ≤ z → IsConsistentSet ({u, v} : Set DiscreteTwo)) ∧
    ¬ IsCoherentPoset DiscreteTwo ∧
    IsCompletePrime DiscreteTwo.a ∧ immPreds DiscreteTwo.a = ∅ := by
  refine ⟨fun _ _ ↦ Set.toFinite _,
    fun x ↦ ⟨fun _ hz ↦ hz.1, fun _ hz ↦ hz ⟨le_rfl, isCompletePrime_discreteTwo x⟩⟩,
    fun u v z huz hvz ↦ ?_, fun hcoh ↦ ?_, isCompletePrime_discreteTwo .a, ?_⟩
  · change u = z at huz; change v = z at hvz; subst huz; subst hvz; simp
  · obtain ⟨bot₀, hbot⟩ := hcoh.exists_least
    cases bot₀; exacts [DiscreteTwo.noConfusion (hbot .b), DiscreteTwo.noConfusion (hbot .a)]
  · ext y; simp only [mem_immPreds_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlt, _⟩; exact ne_of_lt hlt hlt.1

/-- Downward-closed subsets of `Option ℕ` under `some m ≤ some n` (for `m ≤ n`) with `none`
incomparable to all `some n`: a finitary, coherent, prime algebraic domain in which the top element
has a unique immediate predecessor yet is not a complete prime. -/
abbrev ADomain : Type :=
  {S : Set (Option ℕ) // ∀ m n : ℕ, m ≤ n → some n ∈ S → some m ∈ S}

private def aDomainSUnion (Y : Set ADomain) : ADomain :=
  ⟨⋃ S ∈ Y, S.1, fun m n hmn hn ↦ by
    rcases Set.mem_iUnion₂.mp hn with ⟨S, hSY, hnS⟩
    exact Set.mem_iUnion₂.mpr ⟨S, hSY, S.2 m n hmn hnS⟩⟩

private theorem isLUB_aDomainSUnion (Y : Set ADomain) : IsLUB Y (aDomainSUnion Y) := by
  refine ⟨fun S hSY x hx ↦ Set.mem_iUnion₂.mpr ⟨S, hSY, hx⟩, fun T hT x hx ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hx with ⟨S, hSY, hxS⟩; exact hT hSY hxS

/-- Every subset of `ADomain` is consistent (in particular, `ADomain` is coherent). -/
theorem isConsistentSet_aDomain (Y : Set ADomain) : IsConsistentSet Y :=
  ⟨aDomainSUnion Y, isLUB_aDomainSUnion Y⟩

theorem isCoherentPoset_aDomain : IsCoherentPoset ADomain :=
  fun Y _ ↦ isConsistentSet_aDomain Y

/-- The singleton `{none}` in `ADomain`, introducing the standalone event `none`. -/
def aDomainAtomNone : ADomain := ⟨{none}, fun _ _ _ h ↦ by cases Set.mem_singleton_iff.mp h⟩

/-- The finite chain `{some k | k ≤ n}` in `ADomain`, introducing `some n`. -/
def aDomainChain (n : ℕ) : ADomain :=
  ⟨{x : Option ℕ | ∃ k ≤ n, x = some k}, fun m _ hmk ⟨_, hjn, hkj⟩ ↦ by
    cases hkj; exact ⟨m, hmk.trans hjn, rfl⟩⟩

private theorem isCompletePrime_aDomain_of_mem {p : ADomain} {e : Option ℕ}
    (hep : e ∈ p.1) (hmin : ∀ S : ADomain, e ∈ S.1 → p ≤ S) : IsCompletePrime p := by
  intro Y _ s hs hps
  rcases Set.mem_iUnion₂.mp (hs.unique (isLUB_aDomainSUnion Y) ▸ hps hep) with ⟨y, hyY, hey⟩
  exact ⟨y, hyY, hmin y hey⟩

private theorem isCompletePrime_aDomainAtomNone : IsCompletePrime aDomainAtomNone :=
  isCompletePrime_aDomain_of_mem (Set.mem_singleton none) fun _ hnone _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ hnone

private theorem isCompletePrime_aDomainChain (n : ℕ) : IsCompletePrime (aDomainChain n) :=
  isCompletePrime_aDomain_of_mem ⟨n, le_rfl, rfl⟩ fun S hsn _ ⟨k, hkn, hxk⟩ ↦
    hxk ▸ S.2 k n hkn hsn

/-- `ADomain` is prime algebraic: every element is the union of `aDomainAtomNone` (when `none ∈ S`)
and `aDomainChain n` (for `some n ∈ S`). -/
theorem isPrimeAlgebraicPoset_aDomain : IsPrimeAlgebraicPoset ADomain := by
  intro S; refine ⟨fun _ hp ↦ hp.1, fun T hT x hxS ↦ ?_⟩
  cases x with
  | none =>
    have hle : aDomainAtomNone ≤ S := fun _ hy ↦ Set.mem_singleton_iff.mp hy ▸ hxS
    exact hT ⟨hle, isCompletePrime_aDomainAtomNone⟩ (Set.mem_singleton none)
  | some n =>
    have hle : aDomainChain n ≤ S := fun _ ⟨k, hkn, hxk⟩ ↦ hxk ▸ S.2 k n hkn hxS
    exact hT ⟨hle, isCompletePrime_aDomainChain n⟩ ⟨n, le_rfl, rfl⟩

/-- Compact elements of `ADomain` are finite subsets of `Option ℕ`, hence have finite downsets. -/
theorem isFinitaryPoset_aDomain : IsFinitaryPoset ADomain := by
  intro S hcomp
  let finTrunc (N : ℕ) : ADomain :=
    ⟨{x : Option ℕ | x ∈ S.1 ∧ ∀ k : ℕ, x = some k → k ≤ N}, fun m n hmn ⟨hsn, hbd⟩ ↦
      ⟨S.2 m n hmn hsn, fun k hmk ↦ by cases hmk; exact hmn.trans (hbd n rfl)⟩⟩
  have hdir : IsDirectedSubset (Set.range finTrunc) := by
    refine ⟨⟨finTrunc 0, 0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨finTrunc (max i j), ⟨max i j, rfl⟩,
      fun _ ⟨hxS, hxi⟩ ↦ ⟨hxS, fun k hxk ↦ (hxi k hxk).trans (le_max_left i j)⟩,
      fun _ ⟨hxS, hxj⟩ ↦ ⟨hxS, fun k hxk ↦ (hxj k hxk).trans (le_max_right i j)⟩⟩
  have hlub : IsLUB (Set.range finTrunc) S := by
    refine ⟨fun _ ⟨_, hN⟩ _ hx ↦ (hN ▸ hx).1, fun T hT x hxS ↦ ?_⟩
    cases x with
    | none => exact hT ⟨0, rfl⟩ ⟨hxS, fun _ hk ↦ by cases hk⟩
    | some k => exact hT ⟨k, rfl⟩ ⟨hxS, fun _ hm ↦ by cases hm; exact le_rfl⟩
  obtain ⟨_, ⟨N, rfl⟩, hSy⟩ := hcomp (Set.range finTrunc) S hdir.1 hdir.2 hlub le_rfl
  have hSfin : S.1.Finite := by
    refine (Set.Finite.insert none ((Set.finite_le_nat N).image fun k ↦ some k)).subset
      fun x hxS ↦ ?_
    cases x with
    | none => exact Set.mem_insert none _
    | some k => exact Set.mem_insert_of_mem none ⟨k, (hSy hxS).2 k rfl, rfl⟩
  exact hSfin.finite_subsets.preimage Subtype.coe_injective.injOn

/-- `ADomain` is a full prime algebraic domain (finitary, coherent, and prime algebraic). -/
theorem isPrimeAlgebraicDomain_aDomain : IsPrimeAlgebraicDomain ADomain :=
  ⟨isFinitaryPoset_aDomain, isCoherentPoset_aDomain, isPrimeAlgebraicPoset_aDomain⟩

/-- The top element `Set.univ` of `ADomain`. -/
def aDomainTopElem : ADomain := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩

/-- The coatom `{some n | n : ℕ}` of `ADomain` omitting only `none`. -/
def aDomainOmitNone : ADomain := ⟨{x : Option ℕ | x ≠ none}, fun _ _ _ _ h ↦ by cases h⟩

/-- In the prime algebraic domain `ADomain`, the non-compact top element `aDomainTopElem` has a
unique immediate predecessor `aDomainOmitNone`. -/
theorem immPreds_aDomain_topElem : immPreds aDomainTopElem = {aDomainOmitNone} := by
  ext S; simp only [mem_immPreds_iff, Set.mem_singleton_iff]
  have homit_lt : aDomainOmitNone < aDomainTopElem :=
    lt_of_le_of_ne (fun _ _ ↦ trivial) fun heq ↦
      (by rw [heq]; trivial : (none : Option ℕ) ∈ aDomainOmitNone.1) rfl
  constructor
  · rintro ⟨hSlt, hmax⟩
    by_cases hnone : none ∈ S.1
    · obtain ⟨x, hx_not⟩ : ∃ x : Option ℕ, x ∉ S.1 := by
        by_contra hall; push Not at hall
        exact ne_of_lt hSlt (Subtype.ext (Set.eq_univ_of_forall hall))
      cases x with
      | none => exact absurd hnone hx_not
      | some n =>
        let T : ADomain := aDomainSUnion {S, aDomainChain n}
        have hST : S ≤ T := (isLUB_aDomainSUnion {S, aDomainChain n}).1 (Set.mem_insert S _)
        have hTlt : T < aDomainTopElem := by
          refine lt_of_le_of_ne (fun _ _ ↦ trivial) fun hTeq ↦ ?_
          rcases Set.mem_iUnion₂.mp (by rw [hTeq]; trivial : (some (n + 1) : Option ℕ) ∈ T.1) with
            ⟨U, hU, hsn1⟩
          rcases Set.mem_insert_iff.mp hU with rfl | hUchain
          · exact hx_not (U.2 n (n + 1) (Nat.le_succ n) hsn1)
          · rcases (Set.mem_singleton_iff.mp hUchain ▸ hsn1) with ⟨_, hkn, hkeq⟩; cases hkeq; omega
        have hsnT : (some n : Option ℕ) ∈ T.1 := Set.mem_iUnion₂.mpr
          ⟨aDomainChain n, Set.mem_insert_of_mem S (Set.mem_singleton _), ⟨n, le_rfl, rfl⟩⟩
        rw [hmax T hST hTlt] at hsnT; exact absurd hsnT hx_not
    · exact (hmax aDomainOmitNone (fun _ hx hxn ↦ hnone (hxn ▸ hx)) homit_lt).symm
  · rintro rfl
    refine ⟨homit_lt, fun Z hZle hZlt ↦ le_antisymm (fun x hxZ hxn ↦ ?_) hZle⟩
    subst hxn
    refine absurd (Subtype.ext (Set.eq_univ_of_forall fun y ↦ ?_)) (ne_of_lt hZlt)
    cases y with
    | none => exact hxZ
    | some _ => exact hZle fun h ↦ by cases h

/-- `aDomainTopElem` is not a complete prime in `ADomain`, refuting the unguarded converse of the
unique-predecessor characterization on infinite-downset elements of prime algebraic domains. -/
theorem not_isCompletePrime_aDomain_topElem : ¬ IsCompletePrime aDomainTopElem := by
  intro hprime
  let Y : Set ADomain := {aDomainAtomNone, aDomainOmitNone}
  have hpc : IsPairwiseConsistent Y := fun a _ b _ ↦ isConsistentSet_aDomain {a, b}
  have hlub : IsLUB Y aDomainTopElem := by
    refine ⟨fun _ _ _ _ ↦ trivial, fun T hT x _ ↦ ?_⟩
    cases x with
    | none => exact hT (Set.mem_insert _ _) (Set.mem_singleton none)
    | some _ => exact hT (Set.mem_insert_of_mem _ (Set.mem_singleton _)) fun h ↦ by cases h
  obtain ⟨y, hyY, htop_le⟩ := hprime Y hpc aDomainTopElem hlub le_rfl
  rcases Set.mem_insert_iff.mp hyY with rfl | hyomit
  · cases Set.mem_singleton_iff.mp (htop_le (trivial : (some 0 : Option ℕ) ∈ Set.univ) :
      (some 0 : Option ℕ) ∈ ({none} : Set (Option ℕ)))
  · rw [Set.mem_singleton_iff.mp hyomit] at htop_le
    exact htop_le (trivial : (none : Option ℕ) ∈ Set.univ) rfl

end PosetCounterexamples

/-! ### Prime Event Structures and Configurations -/

/-- An event structure over an event carrier `E`, equipped with binary causality and conflict
relations represented purely as sets of event pairs. -/
@[ext]
structure EventStructure (E : Type*) where
  /-- The causality relation `${\le} \subseteq E \times E$. -/
  causality : Set (E × E)
  /-- The conflict relation `${\#} \subseteq E \times E$. -/
  conflict : Set (E × E)

namespace EventStructure

variable {E : Type*}

/-- Event `a` causally precedes (or equals) event `b` in `S`. -/
def Causes (S : EventStructure E) (a b : E) : Prop := (a, b) ∈ S.causality

@[simp, grind =]
theorem causes_iff (S : EventStructure E) (a b : E) :
    S.Causes a b ↔ (a, b) ∈ S.causality := Iff.rfl

/-- Events `a` and `b` are in conflict in `S`. -/
def Conflicts (S : EventStructure E) (a b : E) : Prop := (a, b) ∈ S.conflict

@[simp, grind =]
theorem conflicts_iff (S : EventStructure E) (a b : E) :
    S.Conflicts a b ↔ (a, b) ∈ S.conflict := Iff.rfl

/-- Two events `a` and `b` are orthogonal (concurrent) in `S` when neither causally precedes the
other and they are not in conflict. -/
def OrthogonalEvents (S : EventStructure E) (a b : E) : Prop :=
  ¬ S.Causes a b ∧ ¬ S.Causes b a ∧ ¬ S.Conflicts a b

@[simp, grind =]
theorem orthogonalEvents_iff (S : EventStructure E) (a b : E) :
    S.OrthogonalEvents a b ↔ ¬ S.Causes a b ∧ ¬ S.Causes b a ∧ ¬ S.Conflicts a b := Iff.rfl

/-- `S` is a prime event structure when causality is a partial order (reflexive, antisymmetric, and
transitive) and conflict is irreflexive, symmetric, and hereditary along causality. -/
def IsPrimeEventStructure (S : EventStructure E) : Prop :=
  (∀ e : E, S.Causes e e) ∧
  (∀ ⦃e₁ e₂ : E⦄, S.Causes e₁ e₂ → S.Causes e₂ e₁ → e₁ = e₂) ∧
  (∀ ⦃e₁ e₂ e₃ : E⦄, S.Causes e₁ e₂ → S.Causes e₂ e₃ → S.Causes e₁ e₃) ∧
  (∀ e : E, ¬ S.Conflicts e e) ∧
  (∀ ⦃e₁ e₂ : E⦄, S.Conflicts e₁ e₂ → S.Conflicts e₂ e₁) ∧
  (∀ ⦃e₁ e₂ e₃ : E⦄, S.Conflicts e₁ e₂ → S.Causes e₂ e₃ → S.Conflicts e₁ e₃)

theorem isPrimeEventStructure_def (S : EventStructure E) :
    S.IsPrimeEventStructure ↔
      (∀ e : E, S.Causes e e) ∧
      (∀ ⦃e₁ e₂ : E⦄, S.Causes e₁ e₂ → S.Causes e₂ e₁ → e₁ = e₂) ∧
      (∀ ⦃e₁ e₂ e₃ : E⦄, S.Causes e₁ e₂ → S.Causes e₂ e₃ → S.Causes e₁ e₃) ∧
      (∀ e : E, ¬ S.Conflicts e e) ∧
      (∀ ⦃e₁ e₂ : E⦄, S.Conflicts e₁ e₂ → S.Conflicts e₂ e₁) ∧
      (∀ ⦃e₁ e₂ e₃ : E⦄, S.Conflicts e₁ e₂ → S.Causes e₂ e₃ → S.Conflicts e₁ e₃) := Iff.rfl

theorem IsPrimeEventStructure.causes_refl {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) (e : E) : S.Causes e e := hS.1 e

theorem IsPrimeEventStructure.causes_antisymm {S : EventStructure E} (hS : S.IsPrimeEventStructure)
    {e₁ e₂ : E} (h₁₂ : S.Causes e₁ e₂) (h₂₁ : S.Causes e₂ e₁) : e₁ = e₂ := hS.2.1 h₁₂ h₂₁

theorem IsPrimeEventStructure.causes_trans {S : EventStructure E} (hS : S.IsPrimeEventStructure)
    {e₁ e₂ e₃ : E} (h₁₂ : S.Causes e₁ e₂) (h₂₃ : S.Causes e₂ e₃) : S.Causes e₁ e₃ :=
  hS.2.2.1 h₁₂ h₂₃

theorem IsPrimeEventStructure.conflicts_irrefl {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) (e : E) : ¬ S.Conflicts e e := hS.2.2.2.1 e

theorem IsPrimeEventStructure.conflicts_symm {S : EventStructure E} (hS : S.IsPrimeEventStructure)
    {e₁ e₂ : E} (h : S.Conflicts e₁ e₂) : S.Conflicts e₂ e₁ := hS.2.2.2.2.1 h

theorem IsPrimeEventStructure.conflicts_heredity {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) {e₁ e₂ e₃ : E} (hc : S.Conflicts e₁ e₂) (hle : S.Causes e₂ e₃) :
    S.Conflicts e₁ e₃ := hS.2.2.2.2.2 hc hle

theorem IsPrimeEventStructure.conflicts_heredity_left {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) {e₁ e₂ e₃ : E} (hle : S.Causes e₁ e₂) (hc : S.Conflicts e₁ e₃) :
    S.Conflicts e₂ e₃ := hS.conflicts_symm (hS.conflicts_heredity (hS.conflicts_symm hc) hle)

theorem IsPrimeEventStructure.not_causes_of_conflicts {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) {e₁ e₂ : E} (hc : S.Conflicts e₁ e₂) : ¬ S.Causes e₁ e₂ :=
  fun hle ↦ hS.conflicts_irrefl e₂ (hS.conflicts_heredity (hS.conflicts_symm hc) hle)

theorem IsPrimeEventStructure.orthogonalEvents_symm {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) {a b : E} (h : S.OrthogonalEvents a b) :
    S.OrthogonalEvents b a := ⟨h.2.1, h.1, fun hc ↦ h.2.2 (hS.conflicts_symm hc)⟩

/-- The set $\mathrm{Conf}(S)$ of admissible configurations of `S`: conflict-free subsets of `E`
that are downward closed under causality. -/
def configs (S : EventStructure E) : Set (Set E) :=
  {X : Set E | (∀ a ∈ X, ∀ b ∈ X, ¬ S.Conflicts a b) ∧
    (∀ a b : E, b ∈ X → S.Causes a b → a ∈ X)}

@[simp, grind =]
theorem mem_configs_iff (S : EventStructure E) (X : Set E) :
    X ∈ S.configs ↔ (∀ a ∈ X, ∀ b ∈ X, ¬ S.Conflicts a b) ∧
      (∀ a b : E, b ∈ X → S.Causes a b → a ∈ X) := Iff.rfl

theorem empty_mem_configs (S : EventStructure E) : (∅ : Set E) ∈ S.configs := ⟨by simp, by simp⟩

/-- The causal downset $\{a \in E \mid a \le e\}$ of a single event `e` in `S`. -/
def causalDownSet (S : EventStructure E) (e : E) : Set E := {a : E | S.Causes a e}

@[simp, grind =]
theorem mem_causalDownSet_iff (S : EventStructure E) (a e : E) :
    a ∈ S.causalDownSet e ↔ S.Causes a e := Iff.rfl

/-- In any prime event structure, every event's causal downset is an admissible configuration. -/
theorem IsPrimeEventStructure.causalDownSet_mem_configs {S : EventStructure E}
    (hS : S.IsPrimeEventStructure) (e : E) : S.causalDownSet e ∈ S.configs :=
  ⟨fun _ ha _ hb hconf ↦ hS.conflicts_irrefl e
    (hS.conflicts_heredity (hS.conflicts_symm (hS.conflicts_heredity hconf hb)) ha),
   fun _ _ hb hab ↦ hS.causes_trans hab hb⟩

end EventStructure

/-! ### Isomorphisms of Event Structures -/

section EventStructureIso

variable {E E' E'' : Type*}

/-- A bijection $\varphi : E \simeq E'$ is an isomorphism of event structures from `S` to `S'` when
it preserves and reflects both causality and conflict. -/
def IsEventStructureIso (φ : E ≃ E') (S : EventStructure E) (S' : EventStructure E') : Prop :=
  (∀ a b : E, S.Causes a b ↔ S'.Causes (φ a) (φ b)) ∧
  (∀ a b : E, S.Conflicts a b ↔ S'.Conflicts (φ a) (φ b))

theorem isEventStructureIso_def (φ : E ≃ E') (S : EventStructure E) (S' : EventStructure E') :
    IsEventStructureIso φ S S' ↔
      (∀ a b : E, S.Causes a b ↔ S'.Causes (φ a) (φ b)) ∧
      (∀ a b : E, S.Conflicts a b ↔ S'.Conflicts (φ a) (φ b)) := Iff.rfl

/-- Two event structures are isomorphic when some bijection between their event sets preserves and
reflects causality and conflict. -/
def EventStructureIsomorphic (S : EventStructure E) (S' : EventStructure E') : Prop :=
  ∃ φ : E ≃ E', IsEventStructureIso φ S S'

theorem eventStructureIsomorphic_def (S : EventStructure E) (S' : EventStructure E') :
    EventStructureIsomorphic S S' ↔ ∃ φ : E ≃ E', IsEventStructureIso φ S S' := Iff.rfl

theorem IsEventStructureIso.refl (S : EventStructure E) :
    IsEventStructureIso (Equiv.refl E) S S := ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

theorem IsEventStructureIso.symm {φ : E ≃ E'} {S : EventStructure E} {S' : EventStructure E'}
    (h : IsEventStructureIso φ S S') : IsEventStructureIso φ.symm S' S :=
  ⟨fun a b ↦ by simpa using (h.1 (φ.symm a) (φ.symm b)).symm,
   fun a b ↦ by simpa using (h.2 (φ.symm a) (φ.symm b)).symm⟩

theorem IsEventStructureIso.trans {φ : E ≃ E'} {ψ : E' ≃ E''}
    {S : EventStructure E} {S' : EventStructure E'} {S'' : EventStructure E''}
    (h₁ : IsEventStructureIso φ S S') (h₂ : IsEventStructureIso ψ S' S'') :
    IsEventStructureIso (φ.trans ψ) S S'' :=
  ⟨fun a b ↦ (h₁.1 a b).trans (h₂.1 (φ a) (φ b)),
   fun a b ↦ (h₁.2 a b).trans (h₂.2 (φ a) (φ b))⟩

theorem EventStructureIsomorphic.refl (S : EventStructure E) : EventStructureIsomorphic S S :=
  ⟨Equiv.refl E, IsEventStructureIso.refl S⟩

theorem EventStructureIsomorphic.symm {S : EventStructure E} {S' : EventStructure E'}
    (h : EventStructureIsomorphic S S') : EventStructureIsomorphic S' S :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

theorem EventStructureIsomorphic.trans {S : EventStructure E} {S' : EventStructure E'}
    {S'' : EventStructure E''} (h₁ : EventStructureIsomorphic S S')
    (h₂ : EventStructureIsomorphic S' S'') : EventStructureIsomorphic S S'' :=
  let ⟨φ, hφ⟩ := h₁; let ⟨ψ, hψ⟩ := h₂; ⟨φ.trans ψ, hφ.trans hψ⟩

/-- Event structure isomorphisms preserve prime event structures. -/
theorem IsEventStructureIso.isPrimeEventStructure {φ : E ≃ E'}
    {S : EventStructure E} {S' : EventStructure E'}
    (hφ : IsEventStructureIso φ S S') (hS : S.IsPrimeEventStructure) :
    S'.IsPrimeEventStructure := by
  have pc : ∀ {a b : E'}, S'.Causes a b → S.Causes (φ.symm a) (φ.symm b) := fun {a b} h ↦
    (hφ.1 (φ.symm a) (φ.symm b)).mpr (by rwa [φ.apply_symm_apply, φ.apply_symm_apply])
  have pf : ∀ {a b : E'}, S'.Conflicts a b → S.Conflicts (φ.symm a) (φ.symm b) := fun {a b} h ↦
    (hφ.2 (φ.symm a) (φ.symm b)).mpr (by rwa [φ.apply_symm_apply, φ.apply_symm_apply])
  refine ⟨fun e ↦ ?_, fun _ _ h₁₂ h₂₁ ↦ φ.symm.injective (hS.causes_antisymm (pc h₁₂) (pc h₂₁)),
    fun e₁ _ e₃ h₁₂ h₂₃ ↦ ?_, fun e hc ↦ hS.conflicts_irrefl (φ.symm e) (pf hc),
    fun e₁ e₂ hc ↦ ?_, fun e₁ _ e₃ hc hle ↦ ?_⟩
  · simpa using (hφ.1 (φ.symm e) (φ.symm e)).mp (hS.causes_refl (φ.symm e))
  · simpa using (hφ.1 (φ.symm e₁) (φ.symm e₃)).mp (hS.causes_trans (pc h₁₂) (pc h₂₃))
  · simpa using (hφ.2 (φ.symm e₂) (φ.symm e₁)).mp (hS.conflicts_symm (pf hc))
  · simpa using (hφ.2 (φ.symm e₁) (φ.symm e₃)).mp (hS.conflicts_heredity (pf hc) (pc hle))

/-- Event structure isomorphisms transport configurations via direct image. -/
theorem IsEventStructureIso.image_mem_configs_iff {φ : E ≃ E'}
    {S : EventStructure E} {S' : EventStructure E'}
    (hφ : IsEventStructureIso φ S S') (X : Set E) : (φ '' X) ∈ S'.configs ↔ X ∈ S.configs := by
  constructor
  · intro hX'
    refine ⟨fun a ha b hb hc ↦ hX'.1 (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩ ((hφ.2 a b).mp hc),
      fun a b hb hab ↦ ?_⟩
    obtain ⟨c, hcX, hce⟩ := hX'.2 (φ a) (φ b) ⟨b, hb, rfl⟩ ((hφ.1 a b).mp hab)
    rwa [φ.injective hce] at hcX
  · intro hX
    refine ⟨fun _ ⟨a, ha, ha'⟩ _ ⟨b, hb, hb'⟩ hc' ↦
      hX.1 a ha b hb ((hφ.2 a b).mpr (ha' ▸ hb' ▸ hc')), ?_⟩
    rintro a' _ ⟨b, hb, rfl⟩ hab'
    exact ⟨φ.symm a', hX.2 (φ.symm a') b hb
      ((hφ.1 (φ.symm a') b).mpr (by rwa [φ.apply_symm_apply])), φ.apply_symm_apply a'⟩

end EventStructureIso

/-! ### The Switch Operation on Prime Event Structures -/

section SwitchOperation

variable {E : Type*}

/-- Literal switch operation with the unsymmetrized boundary conflict clause
$a \le b \wedge a \in X \wedge b \notin X$, exhibiting why conflict symmetry requires symmetrizing
the boundary clause. -/
def literalSwitch (X : Set E) (S : EventStructure E) : EventStructure E where
  causality := {p : E × E |
    (S.Causes p.1 p.2 ∧ Disjoint ({p.1, p.2} : Set E) X) ∨
    (S.Causes p.2 p.1 ∧ ({p.1, p.2} : Set E) ⊆ X) ∨
    (S.Conflicts p.1 p.2 ∧ p.1 ∈ X)}
  conflict := {p : E × E |
    (S.Conflicts p.1 p.2 ∧ Disjoint ({p.1, p.2} : Set E) X) ∨
    (S.Causes p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X)}

theorem literalSwitch_causes_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (literalSwitch X S).Causes a b ↔
      (S.Causes a b ∧ Disjoint ({a, b} : Set E) X) ∨
      (S.Causes b a ∧ ({a, b} : Set E) ⊆ X) ∨
      (S.Conflicts a b ∧ a ∈ X) := Iff.rfl

theorem literalSwitch_conflicts_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (literalSwitch X S).Conflicts a b ↔
      (S.Conflicts a b ∧ Disjoint ({a, b} : Set E) X) ∨
      (S.Causes a b ∧ a ∈ X ∧ b ∉ X) := Iff.rfl

/-- Two-event prime event structure on `Bool` (`false ≤ true`, empty conflict). -/
def boolChainES : EventStructure Bool where
  causality := {p : Bool × Bool | p.1 ≤ p.2}
  conflict := ∅

theorem boolChainES_causes_iff (a b : Bool) : boolChainES.Causes a b ↔ a ≤ b := Iff.rfl

theorem boolChainES_conflicts_iff (a b : Bool) : boolChainES.Conflicts a b ↔ False := Iff.rfl

theorem isPrimeEventStructure_boolChainES : boolChainES.IsPrimeEventStructure :=
  ⟨fun e ↦ le_refl e, fun _ _ h₁ h₂ ↦ le_antisymm h₁ h₂, fun _ _ _ h₁ h₂ ↦ Bool.le_trans h₁ h₂,
   fun _ h ↦ h, fun _ _ h ↦ h, fun _ _ _ h _ ↦ h⟩

theorem singleton_false_mem_configs_boolChainES :
    ({false} : Set Bool) ∈ boolChainES.configs :=
  ⟨fun _ _ _ _ h ↦ h, fun a _ hb hab ↦
    Set.mem_singleton_iff.mpr (le_antisymm (Set.mem_singleton_iff.mp hb ▸ hab) (Bool.false_le a))⟩

/-- `literalSwitch` on `boolChainES` at the finite configuration `{false}` produces an asymmetric
conflict relation (`(false, true)` is in conflict while `(true, false)` is not), so the result is
not a prime event structure. -/
theorem not_isPrimeEventStructure_literalSwitch_bool :
    ¬ (literalSwitch ({false} : Set Bool) boolChainES).IsPrimeEventStructure := by
  intro hpes
  have hft : (literalSwitch ({false} : Set Bool) boolChainES).Conflicts false true :=
    Or.inr ⟨Bool.false_le true, Set.mem_singleton false, by decide⟩
  rcases hpes.conflicts_symm hft with ⟨hc, _⟩ | ⟨hle, _, _⟩
  · exact hc
  · exact not_lt_of_ge hle Bool.false_lt_true

/-- The symmetric switch $X \odot S$ of an event structure `S` along a subset `X` of events:
causality is preserved outside `X`, reversed inside `X`, and created from `X` to conflicting events,
while conflict is preserved outside `X` and created symmetrically across the causal boundary of
`X`. -/
def switch (X : Set E) (S : EventStructure E) : EventStructure E where
  causality := {p : E × E |
    (S.Causes p.1 p.2 ∧ Disjoint ({p.1, p.2} : Set E) X) ∨
    (S.Causes p.2 p.1 ∧ ({p.1, p.2} : Set E) ⊆ X) ∨
    (S.Conflicts p.1 p.2 ∧ p.1 ∈ X)}
  conflict := {p : E × E |
    (S.Conflicts p.1 p.2 ∧ Disjoint ({p.1, p.2} : Set E) X) ∨
    (S.Causes p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∉ X) ∨
    (S.Causes p.2 p.1 ∧ p.2 ∈ X ∧ p.1 ∉ X)}

private theorem disjoint_pair_iff {X : Set E} {a b : E} :
    Disjoint ({a, b} : Set E) X ↔ a ∉ X ∧ b ∉ X := by simp [Set.disjoint_iff, Set.subset_def]

private theorem pair_subset_iff {X : Set E} {a b : E} : ({a, b} : Set E) ⊆ X ↔ a ∈ X ∧ b ∈ X :=
  Set.insert_subset_iff.trans (and_congr_right fun _ ↦ Set.singleton_subset_iff)

@[simp, grind =]
theorem mem_switch_causality_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (a, b) ∈ (switch X S).causality ↔
      ((a, b) ∈ S.causality ∧ a ∉ X ∧ b ∉ X) ∨
      ((b, a) ∈ S.causality ∧ a ∈ X ∧ b ∈ X) ∨
      ((a, b) ∈ S.conflict ∧ a ∈ X) := by
  simp only [switch, EventStructure.causes_iff, EventStructure.conflicts_iff, Set.mem_ofPred_eq,
    disjoint_pair_iff, pair_subset_iff]

@[simp, grind =]
theorem mem_switch_conflict_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (a, b) ∈ (switch X S).conflict ↔
      ((a, b) ∈ S.conflict ∧ a ∉ X ∧ b ∉ X) ∨
      ((a, b) ∈ S.causality ∧ a ∈ X ∧ b ∉ X) ∨
      ((b, a) ∈ S.causality ∧ b ∈ X ∧ a ∉ X) := by
  simp only [switch, EventStructure.causes_iff, EventStructure.conflicts_iff, Set.mem_ofPred_eq,
    disjoint_pair_iff]

@[grind =]
theorem switch_causes_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (switch X S).Causes a b ↔
      (S.Causes a b ∧ a ∉ X ∧ b ∉ X) ∨
      (S.Causes b a ∧ a ∈ X ∧ b ∈ X) ∨
      (S.Conflicts a b ∧ a ∈ X) := by
  simp only [EventStructure.causes_iff, EventStructure.conflicts_iff, mem_switch_causality_iff]

@[grind =]
theorem switch_conflicts_iff (X : Set E) (S : EventStructure E) (a b : E) :
    (switch X S).Conflicts a b ↔
      (S.Conflicts a b ∧ a ∉ X ∧ b ∉ X) ∨
      (S.Causes a b ∧ a ∈ X ∧ b ∉ X) ∨
      (S.Causes b a ∧ b ∈ X ∧ a ∉ X) := by
  simp only [EventStructure.causes_iff, EventStructure.conflicts_iff, mem_switch_conflict_iff]

@[simp]
theorem switch_empty (S : EventStructure E) : switch (∅ : Set E) S = S := by
  ext ⟨a, b⟩ <;> simp

/-- Switching a prime event structure along any configuration produces a prime event structure. -/
theorem isPrimeEventStructure_switch {S : EventStructure E} {X : Set E}
    (hS : S.IsPrimeEventStructure) (hX : X ∈ S.configs) : (switch X S).IsPrimeEventStructure := by
  rcases hS with ⟨hrefl, hanti, htrans, hirrefl, hsymm, hhered⟩
  rcases hX with ⟨hXcf, _⟩
  refine ⟨fun e ↦ ?_, fun a b hab hba ↦ ?_, fun a b c hab hbc ↦ ?_,
    fun e hc ↦ ?_, fun a b hc ↦ ?_, fun a b c hconf hle ↦ ?_⟩ <;> grind

/-- Every subset `X` of events is an admissible configuration of `switch X S`: no pair inside `X`
can satisfy the boundary or exterior conflict clauses, and causal predecessors in `switch X S` of an
element of `X` must belong to `X`. -/
theorem mem_configs_switch_self (S : EventStructure E) (X : Set E) : X ∈ (switch X S).configs := by
  rw [EventStructure.mem_configs_iff]; grind

/-- Symmetric residuation on configurations corresponds to symmetric difference: for any prime event
structure `S` and configuration `X ∈ S.configs`, `Y ∈ (switch X S).configs` if and only if
`X ∆ Y ∈ S.configs`. -/
theorem mem_configs_switch_iff {S : EventStructure E} {X Y : Set E}
    (hS : S.IsPrimeEventStructure) (hX : X ∈ S.configs) :
    Y ∈ (switch X S).configs ↔ (X ∆ Y) ∈ S.configs := by
  have hsymm := hS.2.2.2.2.1
  rcases hX with ⟨hXcf, hXdc⟩
  constructor
  · rintro ⟨hYcf, hYdc⟩
    refine ⟨fun a ha b hb hc ↦ ?_, fun a b hb hab ↦ ?_⟩
    · have h1 := hYdc a b; have h2 := hYdc b a; grind
    · have h1 := hYdc a b; have h2 := hYdc b a; grind
  · rintro ⟨hXYcf, hXYdc⟩
    exact ⟨fun a ha b hb hc ↦ by grind, fun a b hb hab ↦ by grind⟩

/-- Switching twice along the same configuration of a prime event structure is the identity. -/
theorem switch_switch {S : EventStructure E} {X : Set E}
    (hS : S.IsPrimeEventStructure) (hX : X ∈ S.configs) : switch X (switch X S) = S := by
  have hsymm := hS.2.2.2.2.1
  rcases hX with ⟨hXcf, hXdc⟩
  ext ⟨a, b⟩
  · simp only [← EventStructure.causes_iff]; grind
  · simp only [← EventStructure.conflicts_iff]; grind

/-- Event orthogonality is invariant under switching along any configuration of a prime event
structure. -/
theorem orthogonalEvents_switch_iff {S : EventStructure E} {X : Set E}
    (hS : S.IsPrimeEventStructure) (hX : X ∈ S.configs) (a b : E) :
    (switch X S).OrthogonalEvents a b ↔ S.OrthogonalEvents a b := by
  have hsymm := hS.2.2.2.2.1
  rcases hX with ⟨hXcf, hXdc⟩
  simp only [EventStructure.orthogonalEvents_iff]
  grind

/-! ### Worked Diagram Benchmark (`figures/event-structure1.tex`) -/

/-- The four prime events depicted in the worked switch figure (`{a}`, `{b}`, `{b, c}`,
`{b, c, d}`). -/
inductive FigEvent1 : Type
  | a | b | bc | bcd
  deriving DecidableEq

/-- Finite enumeration of `FigEvent1`. -/
instance instFintypeFigEvent1 : Fintype FigEvent1 where
  elems := {.a, .b, .bc, .bcd}
  complete x := by cases x <;> decide

/-- The prime event structure from `figures/event-structure1.tex`: `{b} ≤ {b, c} ≤ {b, c, d}` and
`{a}` conflicts with `{b, c}` (and by conflict heredity also with `{b, c, d}`). -/
def figES1 : EventStructure FigEvent1 where
  causality := {p | p.1 = p.2 ∨ (p.1 = .b ∧ p.2 = .bc) ∨ (p.1 = .b ∧ p.2 = .bcd) ∨
    (p.1 = .bc ∧ p.2 = .bcd)}
  conflict := {p | (p.1 = .a ∧ (p.2 = .bc ∨ p.2 = .bcd)) ∨
    ((p.1 = .bc ∨ p.1 = .bcd) ∧ p.2 = .a)}

theorem figES1_causes_iff (e₁ e₂ : FigEvent1) :
    figES1.Causes e₁ e₂ ↔
      e₁ = e₂ ∨ (e₁ = .b ∧ e₂ = .bc) ∨ (e₁ = .b ∧ e₂ = .bcd) ∨ (e₁ = .bc ∧ e₂ = .bcd) := Iff.rfl

theorem figES1_conflicts_iff (e₁ e₂ : FigEvent1) :
    figES1.Conflicts e₁ e₂ ↔
      (e₁ = .a ∧ (e₂ = .bc ∨ e₂ = .bcd)) ∨ ((e₁ = .bc ∨ e₁ = .bcd) ∧ e₂ = .a) := Iff.rfl

theorem isPrimeEventStructure_figES1 : figES1.IsPrimeEventStructure := by
  refine ⟨fun _ ↦ Or.inl rfl, fun e₁ e₂ ↦ ?_, fun e₁ e₂ e₃ ↦ ?_, fun e ↦ ?_,
    fun e₁ e₂ ↦ ?_, fun e₁ e₂ e₃ ↦ ?_⟩
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.Causes, figES1]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;> simp [EventStructure.Causes, figES1]
  · cases e <;> simp [EventStructure.Conflicts, figES1]
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.Conflicts, figES1]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;>
      simp [EventStructure.Conflicts, EventStructure.Causes, figES1]

/-- Switching `figES1` along `X = {.b, .bc}` matches the right-hand diagram of
`figures/event-structure1.tex`: `.bc` causally precedes both `.b` and `.a`, while `.bc` and `.bcd`
become conflicting. -/
theorem figES1_switch_relations :
    ({FigEvent1.b, FigEvent1.bc} : Set FigEvent1) ∈ figES1.configs ∧
    (switch ({FigEvent1.b, FigEvent1.bc} : Set FigEvent1) figES1).Causes .bc .b ∧
    (switch ({FigEvent1.b, FigEvent1.bc} : Set FigEvent1) figES1).Causes .bc .a ∧
    (switch ({FigEvent1.b, FigEvent1.bc} : Set FigEvent1) figES1).Conflicts .bc .bcd := by
  refine ⟨⟨fun x hx y hy ↦ ?_, fun x y hy ↦ ?_⟩, ?_, ?_, ?_⟩
  · cases x <;> cases y <;> simp [EventStructure.Conflicts, figES1] at hx hy ⊢
  · cases x <;> cases y <;> simp [EventStructure.Causes, figES1] at hy ⊢
  · rw [switch_causes_iff]; simp [figES1]
  · rw [switch_causes_iff]; simp [figES1]
  · rw [switch_conflicts_iff]; simp [figES1]

end SwitchOperation

/-! ### Polarized Event Structures and Polarized Switch -/

/-- An event structure equipped with a polarity map $\pi : E \to \mathbb{Z}^\times$ assigning a sign
$\pm 1$ to every event. -/
@[ext]
structure PolarizedStructure (E : Type*) where
  /-- The underlying event structure. -/
  events : EventStructure E
  /-- The polarity sign map $\pi : E \to \{-1, 1\}$ encoded via integer units. -/
  polarity : E → ℤˣ

namespace PolarizedStructure

variable {E : Type*}

/-- The set $\mathrm{Neg}(\mathbb{E}[\pi]) = \{e \in E \mid \pi(e) < 0\}$ of negative (past) events
of a polarized structure. -/
def negEvents (P : PolarizedStructure E) : Set E := {e : E | (P.polarity e : ℤ) < 0}

@[simp, grind =]
theorem mem_negEvents_iff (P : PolarizedStructure E) (e : E) :
    e ∈ P.negEvents ↔ (P.polarity e : ℤ) < 0 := Iff.rfl

theorem mem_negEvents_iff_eq_neg_one (P : PolarizedStructure E) (e : E) :
    e ∈ P.negEvents ↔ P.polarity e = -1 := by
  rw [mem_negEvents_iff]; rcases Int.units_eq_one_or (P.polarity e) with h | h <;> rw [h] <;> decide

theorem notMem_negEvents_iff_eq_one (P : PolarizedStructure E) (e : E) :
    e ∉ P.negEvents ↔ P.polarity e = 1 := by
  rw [mem_negEvents_iff_eq_neg_one]
  rcases Int.units_eq_one_or (P.polarity e) with h | h <;> rw [h] <;> decide

/-- `P` is a polarized event structure when its underlying event structure is a prime event
structure and its set of negative events is an admissible configuration. -/
def IsPolarizedEventStructure (P : PolarizedStructure E) : Prop :=
  P.events.IsPrimeEventStructure ∧ P.negEvents ∈ P.events.configs

theorem isPolarizedEventStructure_def (P : PolarizedStructure E) :
    P.IsPolarizedEventStructure ↔
      P.events.IsPrimeEventStructure ∧ P.negEvents ∈ P.events.configs := Iff.rfl

end PolarizedStructure

section PolarizedIsoAndSwitch

variable {E E' E'' : Type*}

/-- A bijection $\varphi : E \simeq E'$ is an isomorphism of polarized event structures when it is
an isomorphism of the underlying event structures and commutes with polarity. -/
def IsPolarizedIso (φ : E ≃ E') (P : PolarizedStructure E) (P' : PolarizedStructure E') : Prop :=
  IsEventStructureIso φ P.events P'.events ∧ ∀ e : E, P.polarity e = P'.polarity (φ e)

theorem isPolarizedIso_def (φ : E ≃ E') (P : PolarizedStructure E) (P' : PolarizedStructure E') :
    IsPolarizedIso φ P P' ↔
      IsEventStructureIso φ P.events P'.events ∧ ∀ e : E, P.polarity e = P'.polarity (φ e) :=
  Iff.rfl

/-- Two polarized event structures are isomorphic when some bijection between their event sets is a
polarity-preserving event structure isomorphism. -/
def PolarizedIsomorphic (P : PolarizedStructure E) (P' : PolarizedStructure E') : Prop :=
  ∃ φ : E ≃ E', IsPolarizedIso φ P P'

theorem polarizedIsomorphic_def (P : PolarizedStructure E) (P' : PolarizedStructure E') :
    PolarizedIsomorphic P P' ↔ ∃ φ : E ≃ E', IsPolarizedIso φ P P' := Iff.rfl

theorem IsPolarizedIso.refl (P : PolarizedStructure E) : IsPolarizedIso (Equiv.refl E) P P :=
  ⟨IsEventStructureIso.refl P.events, fun _ ↦ rfl⟩

theorem IsPolarizedIso.symm {φ : E ≃ E'}
    {P : PolarizedStructure E} {P' : PolarizedStructure E'}
    (h : IsPolarizedIso φ P P') : IsPolarizedIso φ.symm P' P :=
  ⟨h.1.symm, fun e ↦ by simpa using (h.2 (φ.symm e)).symm⟩

theorem IsPolarizedIso.trans {φ : E ≃ E'} {ψ : E' ≃ E''}
    {P : PolarizedStructure E} {P' : PolarizedStructure E'} {P'' : PolarizedStructure E''}
    (h₁ : IsPolarizedIso φ P P') (h₂ : IsPolarizedIso ψ P' P'') :
    IsPolarizedIso (φ.trans ψ) P P'' :=
  ⟨h₁.1.trans h₂.1, fun e ↦ (h₁.2 e).trans (h₂.2 (φ e))⟩

theorem PolarizedIsomorphic.refl (P : PolarizedStructure E) : PolarizedIsomorphic P P :=
  ⟨Equiv.refl E, IsPolarizedIso.refl P⟩

theorem PolarizedIsomorphic.symm {P : PolarizedStructure E} {P' : PolarizedStructure E'}
    (h : PolarizedIsomorphic P P') : PolarizedIsomorphic P' P :=
  let ⟨φ, hφ⟩ := h; ⟨φ.symm, hφ.symm⟩

theorem PolarizedIsomorphic.trans {P : PolarizedStructure E} {P' : PolarizedStructure E'}
    {P'' : PolarizedStructure E''}
    (h₁ : PolarizedIsomorphic P P') (h₂ : PolarizedIsomorphic P' P'') : PolarizedIsomorphic P P'' :=
  let ⟨φ, hφ⟩ := h₁; let ⟨ψ, hψ⟩ := h₂; ⟨φ.trans ψ, hφ.trans hψ⟩

theorem IsPolarizedIso.image_negEvents {φ : E ≃ E'}
    {P : PolarizedStructure E} {P' : PolarizedStructure E'}
    (hφ : IsPolarizedIso φ P P') : φ '' P.negEvents = P'.negEvents := by
  ext e'
  constructor
  · rintro ⟨e, he, rfl⟩; simp only [PolarizedStructure.mem_negEvents_iff] at he ⊢; rwa [← hφ.2 e]
  · intro he'; refine ⟨φ.symm e', ?_, φ.apply_symm_apply e'⟩
    simp only [PolarizedStructure.mem_negEvents_iff] at he' ⊢
    rwa [hφ.2 (φ.symm e'), φ.apply_symm_apply]

/-- Polarized isomorphisms preserve `IsPolarizedEventStructure`. -/
theorem IsPolarizedIso.isPolarizedEventStructure {φ : E ≃ E'}
    {P : PolarizedStructure E} {P' : PolarizedStructure E'}
    (hφ : IsPolarizedIso φ P P') (hP : P.IsPolarizedEventStructure) :
    P'.IsPolarizedEventStructure :=
  ⟨hφ.1.isPrimeEventStructure hP.1,
   hφ.image_negEvents ▸ (hφ.1.image_mem_configs_iff P.negEvents).mpr hP.2⟩

/-- The polarized switch $X \odot \mathbb{E}[\pi] = (X \odot \mathbb{E})[\pi']$, flipping the
polarity sign on events belonging to `X` and leaving polarities outside `X` unchanged. -/
noncomputable def polarizedSwitch (X : Set E) (P : PolarizedStructure E) :
    PolarizedStructure E where
  events := switch X P.events
  polarity e := @ite _ (e ∈ X) (Classical.propDecidable (e ∈ X)) (-P.polarity e) (P.polarity e)

@[simp, grind =]
theorem polarizedSwitch_events (X : Set E) (P : PolarizedStructure E) :
    (polarizedSwitch X P).events = switch X P.events := by rfl

theorem polarizedSwitch_polarity_of_mem {X : Set E} (P : PolarizedStructure E)
    {e : E} (he : e ∈ X) : (polarizedSwitch X P).polarity e = -P.polarity e := by
  classical simp [polarizedSwitch, he]

theorem polarizedSwitch_polarity_of_notMem {X : Set E} (P : PolarizedStructure E)
    {e : E} (he : e ∉ X) : (polarizedSwitch X P).polarity e = P.polarity e := by
  classical simp [polarizedSwitch, he]

/-- Switching a polarized structure along `X` transforms its set of negative events by symmetric
difference with `X`:
$\mathrm{Neg}(X \odot \mathbb{E}[\pi]) = X \mathbin{\Delta} \mathrm{Neg}(\mathbb{E}[\pi])$. -/
@[simp]
theorem negEvents_polarizedSwitch (X : Set E) (P : PolarizedStructure E) :
    (polarizedSwitch X P).negEvents = X ∆ P.negEvents := by
  ext e
  rw [PolarizedStructure.mem_negEvents_iff_eq_neg_one, Set.mem_symmDiff,
    PolarizedStructure.mem_negEvents_iff_eq_neg_one]
  by_cases heX : e ∈ X
  · rw [polarizedSwitch_polarity_of_mem P heX]
    rcases Int.units_eq_one_or (P.polarity e) with h | h <;> rw [h]
    · exact ⟨fun _ ↦ Or.inl ⟨heX, by decide⟩, fun _ ↦ rfl⟩
    · exact ⟨fun hneg ↦ absurd hneg (by decide),
        fun hmem ↦ hmem.elim (fun h1 ↦ absurd rfl h1.2) (fun h2 ↦ absurd heX h2.2)⟩
  · rw [polarizedSwitch_polarity_of_notMem P heX]; simp [heX]

@[simp]
theorem polarizedSwitch_empty (P : PolarizedStructure E) : polarizedSwitch (∅ : Set E) P = P := by
  apply PolarizedStructure.ext
  · simp
  · funext e; exact polarizedSwitch_polarity_of_notMem P (Set.notMem_empty e)

/-- Switching a polarized event structure along any configuration `X` yields a polarized event
structure. -/
theorem isPolarizedEventStructure_polarizedSwitch {P : PolarizedStructure E} {X : Set E}
    (hP : P.IsPolarizedEventStructure) (hX : X ∈ P.events.configs) :
    (polarizedSwitch X P).IsPolarizedEventStructure := by
  refine ⟨isPrimeEventStructure_switch hP.1 hX, ?_⟩
  rw [polarizedSwitch_events, negEvents_polarizedSwitch, mem_configs_switch_iff hP.1 hX,
    symmDiff_symmDiff_cancel_left]
  exact hP.2

/-- Switching a polarized event structure twice along the same configuration is the identity. -/
theorem polarizedSwitch_polarizedSwitch {P : PolarizedStructure E} {X : Set E}
    (hP : P.IsPolarizedEventStructure) (hX : X ∈ P.events.configs) :
    polarizedSwitch X (polarizedSwitch X P) = P := by
  apply PolarizedStructure.ext
  · exact switch_switch hP.1 hX
  · funext e; by_cases he : e ∈ X
    · rw [polarizedSwitch_polarity_of_mem _ he, polarizedSwitch_polarity_of_mem _ he, neg_neg]
    · rw [polarizedSwitch_polarity_of_notMem _ he, polarizedSwitch_polarity_of_notMem _ he]

end PolarizedIsoAndSwitch

end Papers.arxiv_2510_06585
