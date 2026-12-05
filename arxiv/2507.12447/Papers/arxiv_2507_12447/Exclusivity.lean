module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2507_12447.Setup

/-!
# Exclusivity Regions, Compatibility Components, Invariances, and Coarsening

Sections 2, 4.1, 4.2, and 4.4 (`\label{sec:setup}`, `\label{subsec:components}`,
`\label{subsec:invariance}`, `\label{subsec:coarsening}`) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): compatibility (`IsCompatible`), exclusivity regions, classes,
partitions and realizability (`IsExclusivityRegion`, `IsExclusivityClassFor`,
`IsMaximalExclusivityClassFor`, `IsExclusivityPartition`, `IsTotalExclusivityPartition`,
`IsRealizableExclusivityPartition`, `IsExclusivityPartition.disjoint_opt`), invariant-fibre
characterizations (`isTotalExclusivityPartition_preimage_iff`,
`isRealizableExclusivityPartition_preimage_iff`, `preimage_eq_fibre_of_completeInvariant`),
compatibility graph components (`compatibilityGraph`, `componentSet`,
`isExclusivityRegion_iff_eq_biUnion_components`,
`compatibilityComponents_isTotalExclusivityPartition`,
`compatibilityComponents_refines_totalExclusivityPartition`, `not_realizable_componentSet_iff`,
`isCompatible_iff_eq_of_singleton`, `equivalence_isCompatible_of_singleton`,
`compatibilityComponents_eq_fibres_of_singleton`), scale and shift invariances (`IsScaleInvariant`,
minimax shift counterexample, finite-risk addition and convex cones, `IsLossCone`, `raySaturation`,
`prop_cone_completion_along_rays`), operator coarsening (`OpLe`, `readoutOp`), and the non-vacuity
witness `exists_exclusivity_structure_witness`.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Compatibility, exclusivity regions, classes, and partitions (`\label{def:optimality}`,
`\label{def:exclusivity}`, `\label{cor:nfl}`, `\label{lem:invariant}`) -/

section ExclusivityRegions

variable {LType DType : Type*}

/-- Two losses $L, L'$ are $\mathcal{O}$-compatible if $\mathcal{O}(L) \cap \mathcal{O}(L') \neq
\emptyset$ (`\label{def:optimality}`). -/
def IsCompatible (O : OptimalityOperator LType DType) (L L' : LType) : Prop :=
  (O L ∩ O L').Nonempty

theorem isCompatible_def (O : OptimalityOperator LType DType) (L L' : LType) :
    IsCompatible O L L' ↔ (O L ∩ O L').Nonempty := by
  unfold IsCompatible; rfl

@[simp]
theorem isCompatible_iff {O : OptimalityOperator LType DType} {L L' : LType} :
    IsCompatible O L L' ↔ (O L ∩ O L').Nonempty := by
  unfold IsCompatible; rfl

/-- Compatibility is symmetric (`\label{def:optimality}`). -/
theorem IsCompatible.symm {O : OptimalityOperator LType DType} {L L' : LType}
    (h : IsCompatible O L L') : IsCompatible O L' L := by
  rwa [isCompatible_iff, Set.inter_comm, ← isCompatible_iff]

/-- Compatibility is reflexive on losses with nonempty $\mathcal{O}(L)$
(`\label{def:optimality}`). -/
theorem IsCompatible.refl_of_nonempty {O : OptimalityOperator LType DType} {L : LType}
    (h : (O L).Nonempty) : IsCompatible O L L := by
  rwa [isCompatible_iff, Set.inter_self]

/-- A subset $\mathcal{C} \subseteq \mathscr{M}$ is an exclusivity region within $\mathscr{M}$
under $\mathcal{O}$ if no estimator is simultaneously $\mathcal{O}$-optimal for a loss $L \in
\mathcal{C}$ and a loss $L' \in \mathscr{M} \setminus \mathcal{C}$ (`\label{def:exclusivity}`). -/
def IsExclusivityRegion (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (C : Set LType) : Prop :=
  C ⊆ LSpace ∧ ∀ δ : DType, ∀ L ∈ C, δ ∈ O L → ∀ L' ∈ LSpace \ C, δ ∉ O L'

theorem isExclusivityRegion_def (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (C : Set LType) :
    IsExclusivityRegion O LSpace C ↔
      C ⊆ LSpace ∧ ∀ δ : DType, ∀ L ∈ C, δ ∈ O L → ∀ L' ∈ LSpace \ C, δ ∉ O L' := by
  unfold IsExclusivityRegion; rfl

theorem isExclusivityRegion_iff {O : OptimalityOperator LType DType} {LSpace : Set LType}
    {C : Set LType} :
    IsExclusivityRegion O LSpace C ↔
      C ⊆ LSpace ∧ ∀ δ : DType, ∀ L ∈ C, δ ∈ O L → ∀ L' ∈ LSpace \ C, δ ∉ O L' := by
  unfold IsExclusivityRegion; rfl

/-- Characterization of exclusivity regions in terms of incompatibility across the boundary
(`\label{def:exclusivity}`). -/
theorem isExclusivityRegion_iff_not_isCompatible {O : OptimalityOperator LType DType}
    {LSpace C : Set LType} :
    IsExclusivityRegion O LSpace C ↔
      C ⊆ LSpace ∧ ∀ L ∈ C, ∀ L' ∈ LSpace \ C, ¬ IsCompatible O L L' := by
  rw [isExclusivityRegion_iff]
  refine and_congr_right fun _ ↦ ⟨fun h L hL L' hL' ⟨δ, hδ, hδ'⟩ ↦ h δ L hL hδ L' hL' hδ',
    fun h δ L hL hδ L' hL' hδ' ↦ h L hL L' hL' ⟨δ, hδ, hδ'⟩⟩

/-- Restricting the ambient loss space preserves exclusivity regions contained in the smaller
space. -/
theorem IsExclusivityRegion.mono_space {O : OptimalityOperator LType DType}
    {LSpace LSpace' C : Set LType} (hC : IsExclusivityRegion O LSpace C)
    (hsub : LSpace' ⊆ LSpace) (hC' : C ⊆ LSpace') :
    IsExclusivityRegion O LSpace' C :=
  ⟨hC', fun δ L hL hδ L' hL' ↦ hC.2 δ L hL hδ L' ⟨hsub hL'.1, hL'.2⟩⟩

/-- An exclusivity class for an estimator $\delta^*$ under $\mathcal{O}$ is an exclusivity region
$\mathcal{C}$ containing at least one loss $L$ for which $\delta^* \in \mathcal{O}(L)$. -/
def IsExclusivityClassFor (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (δStar : DType) (C : Set LType) : Prop :=
  IsExclusivityRegion O LSpace C ∧ ∃ L ∈ C, δStar ∈ O L

theorem isExclusivityClassFor_def (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (δStar : DType) (C : Set LType) :
    IsExclusivityClassFor O LSpace δStar C ↔
      IsExclusivityRegion O LSpace C ∧ ∃ L ∈ C, δStar ∈ O L := by
  unfold IsExclusivityClassFor; rfl

theorem isExclusivityClassFor_iff {O : OptimalityOperator LType DType} {LSpace : Set LType}
    {δStar : DType} {C : Set LType} :
    IsExclusivityClassFor O LSpace δStar C ↔
      IsExclusivityRegion O LSpace C ∧ ∃ L ∈ C, δStar ∈ O L := by
  unfold IsExclusivityClassFor; rfl

/-- Any exclusivity class for $\delta^*$ contains every loss in $\mathscr{M}$ for which
$\delta^*$ is $\mathcal{O}$-optimal. -/
theorem IsExclusivityClassFor.mem_of_mem_opt {O : OptimalityOperator LType DType}
    {LSpace C : Set LType} {δStar : DType} (hC : IsExclusivityClassFor O LSpace δStar C)
    {L' : LType} (hL' : L' ∈ LSpace) (hopt' : δStar ∈ O L') : L' ∈ C := by
  by_contra hnot
  obtain ⟨L, hL, hopt⟩ := hC.2
  exact hC.1.2 δStar L hL hopt L' ⟨hL', hnot⟩ hopt'

/-- The entire ambient loss space $\mathscr{M}$ is trivially an exclusivity region. -/
theorem isExclusivityRegion_self (O : OptimalityOperator LType DType) (LSpace : Set LType) :
    IsExclusivityRegion O LSpace LSpace :=
  ⟨Subset.rfl, fun _ _ _ _ _ hL' ↦ by simp at hL'⟩

/-- The empty set $\emptyset$ is vacuously an exclusivity region. -/
theorem isExclusivityRegion_empty (O : OptimalityOperator LType DType) (LSpace : Set LType) :
    IsExclusivityRegion O LSpace ∅ :=
  ⟨empty_subset LSpace, fun _ _ hL ↦ by simp at hL⟩

/-- Whenever $\delta^*$ is $\mathcal{O}$-optimal for some loss in $\mathscr{M}$, the entire space
$\mathscr{M}$ is a degenerate exclusivity class for $\delta^*$. -/
theorem isExclusivityClassFor_self {O : OptimalityOperator LType DType} {LSpace : Set LType}
    {δStar : DType} (h : ∃ L ∈ LSpace, δStar ∈ O L) :
    IsExclusivityClassFor O LSpace δStar LSpace :=
  ⟨isExclusivityRegion_self O LSpace, h⟩

/-- Every estimator that is $\mathcal{O}$-optimal for at least one loss in $\mathscr{M}$ admits
at least one exclusivity class. -/
theorem exists_isExclusivityClassFor {O : OptimalityOperator LType DType} {LSpace : Set LType}
    {δStar : DType} (h : ∃ L ∈ LSpace, δStar ∈ O L) :
    ∃ C : Set LType, IsExclusivityClassFor O LSpace δStar C :=
  ⟨LSpace, isExclusivityClassFor_self h⟩

/-- A binary union of exclusivity regions is an exclusivity region. -/
theorem isExclusivityRegion_union {O : OptimalityOperator LType DType}
    {LSpace C₁ C₂ : Set LType} (h₁ : IsExclusivityRegion O LSpace C₁)
    (h₂ : IsExclusivityRegion O LSpace C₂) :
    IsExclusivityRegion O LSpace (C₁ ∪ C₂) := by
  refine ⟨union_subset h₁.1 h₂.1, fun δ L hL hδ L' hL' ↦ ?_⟩
  rcases hL with hL₁ | hL₂
  · exact h₁.2 δ L hL₁ hδ L' ⟨hL'.1, fun hmem ↦ hL'.2 (Or.inl hmem)⟩
  · exact h₂.2 δ L hL₂ hδ L' ⟨hL'.1, fun hmem ↦ hL'.2 (Or.inr hmem)⟩

/-- An arbitrary indexed union of exclusivity regions is an exclusivity region. -/
theorem isExclusivityRegion_iUnion {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {C : ι → Set LType}
    (hC : ∀ i : ι, IsExclusivityRegion O LSpace (C i)) :
    IsExclusivityRegion O LSpace (⋃ i : ι, C i) := by
  refine ⟨iUnion_subset fun i ↦ (hC i).1, fun δ L hL hδ L' hL' ↦ ?_⟩
  obtain ⟨i, hLi⟩ := mem_iUnion.mp hL
  exact (hC i).2 δ L hLi hδ L' ⟨hL'.1, fun hmem ↦ hL'.2 (mem_iUnion.mpr ⟨i, hmem⟩)⟩

/-- An exclusivity class $\mathcal{C}$ for $\delta^*$ is maximal if it is not properly contained
in any larger exclusivity class for $\delta^*$. -/
def IsMaximalExclusivityClassFor (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (δStar : DType) (C : Set LType) : Prop :=
  IsExclusivityClassFor O LSpace δStar C ∧
    ∀ C' : Set LType, IsExclusivityClassFor O LSpace δStar C' → C ⊆ C' → C' = C

theorem isMaximalExclusivityClassFor_def (O : OptimalityOperator LType DType) (LSpace : Set LType)
    (δStar : DType) (C : Set LType) :
    IsMaximalExclusivityClassFor O LSpace δStar C ↔
      IsExclusivityClassFor O LSpace δStar C ∧
        ∀ C' : Set LType, IsExclusivityClassFor O LSpace δStar C' → C ⊆ C' → C' = C := by
  unfold IsMaximalExclusivityClassFor; rfl

theorem isMaximalExclusivityClassFor_iff {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {δStar : DType} {C : Set LType} :
    IsMaximalExclusivityClassFor O LSpace δStar C ↔
      IsExclusivityClassFor O LSpace δStar C ∧
        ∀ C' : Set LType, IsExclusivityClassFor O LSpace δStar C' → C ⊆ C' → C' = C := by
  unfold IsMaximalExclusivityClassFor; rfl

/-- When $\delta^*$ is $\mathcal{O}$-optimal for some loss in $\mathscr{M}$, the whole ambient
space $\mathscr{M}$ is a maximal exclusivity class for $\delta^*$. -/
theorem isMaximalExclusivityClassFor_self {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {δStar : DType} (h : ∃ L ∈ LSpace, δStar ∈ O L) :
    IsMaximalExclusivityClassFor O LSpace δStar LSpace :=
  ⟨isExclusivityClassFor_self h, fun _ hC' hsub ↦ Subset.antisymm hC'.1.1 hsub⟩

/-- Any maximal exclusivity class on $\mathscr{M}$ coincides with $\mathscr{M}$. -/
theorem IsMaximalExclusivityClassFor.eq_self {O : OptimalityOperator LType DType}
    {LSpace C : Set LType} {δStar : DType}
    (hC : IsMaximalExclusivityClassFor O LSpace δStar C) : C = LSpace := by
  obtain ⟨L, hL, hopt⟩ := hC.1.2
  exact (hC.2 LSpace (isExclusivityClassFor_self ⟨L, hC.1.1.1 hL, hopt⟩) hC.1.1.1).symm

/-- A family $\{\mathcal{C}_i\}_{i \in I}$ of pairwise disjoint exclusivity regions within
$\mathscr{M}$ under $\mathcal{O}$ is an exclusivity partition (`\label{def:exclusivity}`). -/
def IsExclusivityPartition {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) : Prop :=
  (∀ i : ι, IsExclusivityRegion O LSpace (C i)) ∧ Pairwise (Disjoint on C)

theorem isExclusivityPartition_def {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) :
    IsExclusivityPartition O LSpace C ↔
      (∀ i : ι, IsExclusivityRegion O LSpace (C i)) ∧ Pairwise (Disjoint on C) := by
  unfold IsExclusivityPartition; rfl

theorem isExclusivityPartition_iff {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {C : ι → Set LType} :
    IsExclusivityPartition O LSpace C ↔
      (∀ i : ι, IsExclusivityRegion O LSpace (C i)) ∧ Pairwise (Disjoint on C) := by
  unfold IsExclusivityPartition; rfl

theorem IsExclusivityPartition.iUnion_subset {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {C : ι → Set LType} (hC : IsExclusivityPartition O LSpace C) :
    (⋃ i : ι, C i) ⊆ LSpace :=
  Set.iUnion_subset fun i ↦ (hC.1 i).1

theorem IsExclusivityPartition.mono_space {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace LSpace' : Set LType} {C : ι → Set LType} (hC : IsExclusivityPartition O LSpace C)
    (hsub : LSpace' ⊆ LSpace) (hC' : ∀ i : ι, C i ⊆ LSpace') :
    IsExclusivityPartition O LSpace' C :=
  ⟨fun i ↦ (hC.1 i).mono_space hsub (hC' i), hC.2⟩

/-- An exclusivity partition $\{\mathcal{C}_i\}_{i \in I}$ is total if
$\bigcup_{i \in I} \mathcal{C}_i = \mathscr{M}$ (`\label{def:exclusivity}`). -/
def IsTotalExclusivityPartition {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) : Prop :=
  IsExclusivityPartition O LSpace C ∧ (⋃ i : ι, C i) = LSpace

theorem isTotalExclusivityPartition_def {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) :
    IsTotalExclusivityPartition O LSpace C ↔
      IsExclusivityPartition O LSpace C ∧ (⋃ i : ι, C i) = LSpace := by
  unfold IsTotalExclusivityPartition; rfl

theorem isTotalExclusivityPartition_iff {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {C : ι → Set LType} :
    IsTotalExclusivityPartition O LSpace C ↔
      IsExclusivityPartition O LSpace C ∧ (⋃ i : ι, C i) = LSpace := by
  unfold IsTotalExclusivityPartition; rfl

/-- Any exclusivity partition on $\mathscr{M}$ is a total exclusivity partition on the union
$\bigcup_{i \in I} \mathcal{C}_i$. -/
theorem IsExclusivityPartition.isTotalOn_iUnion {ι : Type*}
    {O : OptimalityOperator LType DType} {LSpace : Set LType} {C : ι → Set LType}
    (hC : IsExclusivityPartition O LSpace C) :
    IsTotalExclusivityPartition O (⋃ i : ι, C i) C :=
  ⟨hC.mono_space hC.iUnion_subset fun i ↦ subset_iUnion C i, rfl⟩

/-- An exclusivity partition $\{\mathcal{C}_i\}_{i \in I}$ is realizable if every class
$\mathcal{C}_i$ contains at least one loss $L$ with $\mathcal{O}(L) \neq \emptyset$
(`\label{def:exclusivity}`). -/
def IsRealizableExclusivityPartition {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) : Prop :=
  IsExclusivityPartition O LSpace C ∧ ∀ i : ι, ∃ L ∈ C i, ∃ δ : DType, δ ∈ O L

theorem isRealizableExclusivityPartition_def {ι : Type*} (O : OptimalityOperator LType DType)
    (LSpace : Set LType) (C : ι → Set LType) :
    IsRealizableExclusivityPartition O LSpace C ↔
      IsExclusivityPartition O LSpace C ∧ ∀ i : ι, ∃ L ∈ C i, ∃ δ : DType, δ ∈ O L := by
  unfold IsRealizableExclusivityPartition; rfl

theorem isRealizableExclusivityPartition_iff {ι : Type*} {O : OptimalityOperator LType DType}
    {LSpace : Set LType} {C : ι → Set LType} :
    IsRealizableExclusivityPartition O LSpace C ↔
      IsExclusivityPartition O LSpace C ∧ ∀ i : ι, ∃ L ∈ C i, ∃ δ : DType, δ ∈ O L := by
  unfold IsRealizableExclusivityPartition; rfl

/-- The single-class partition $\{\mathscr{M}\}$ is realizable whenever at least one loss in
$\mathscr{M}$ admits an $\mathcal{O}$-optimal rule (`\label{sec:setup}`). -/
theorem isRealizableExclusivityPartition_single {O : OptimalityOperator LType DType}
    {LSpace : Set LType} (h : ∃ L ∈ LSpace, ∃ δ : DType, δ ∈ O L) :
    IsRealizableExclusivityPartition O LSpace (fun _ : Unit ↦ LSpace) :=
  ⟨⟨fun _ ↦ isExclusivityRegion_self O LSpace, fun _ _ hne ↦ (hne rfl).elim⟩, fun _ ↦ h⟩

/-- The single-class partition $\{\mathscr{M}\}$ is always a total exclusivity partition
(`\label{sec:setup}`). -/
theorem isTotalExclusivityPartition_single (O : OptimalityOperator LType DType)
    (LSpace : Set LType) :
    IsTotalExclusivityPartition O LSpace (fun _ : Unit ↦ LSpace) :=
  ⟨⟨fun _ ↦ isExclusivityRegion_self O LSpace, fun _ _ hne ↦ (hne rfl).elim⟩, iUnion_const LSpace⟩

/-- The estimator-indexed loss class $\{L \in \mathscr{M} : \delta \in \mathcal{O}(L)\}$
associated to a fixed rule $\delta$. -/
def estimatorClass (O : OptimalityOperator LType DType) (LSpace : Set LType) (δ : DType) :
    Set LType :=
  {L ∈ LSpace | δ ∈ O L}

@[simp]
theorem mem_estimatorClass_iff {O : OptimalityOperator LType DType} {LSpace : Set LType}
    {δ : DType} {L : LType} :
    L ∈ estimatorClass O LSpace δ ↔ L ∈ LSpace ∧ δ ∈ O L := by
  unfold estimatorClass; rfl

/-- When optimal rules are unique on $\mathscr{M}$, each estimator-indexed class is an
exclusivity region. -/
theorem isExclusivityRegion_estimatorClass {O : OptimalityOperator LType DType}
    {LSpace : Set LType} (huniq : ∀ L ∈ LSpace, (O L).Subsingleton) (δ : DType) :
    IsExclusivityRegion O LSpace (estimatorClass O LSpace δ) := by
  refine ⟨fun _ h ↦ h.1, fun δ' L hL hδ' L' hL' hopt' ↦ ?_⟩
  have heq : δ' = δ := huniq L hL.1 hδ' hL.2
  exact hL'.2 ⟨hL'.1, heq ▸ hopt'⟩

/-- For an injective family of rules $\{\delta_i\}_{i \in I}$ under unique optimal rules on
$\mathscr{M}$, the estimator-indexed classes form an exclusivity partition. -/
theorem isExclusivityPartition_estimatorClass {ι : Type*}
    {O : OptimalityOperator LType DType} {LSpace : Set LType}
    (huniq : ∀ L ∈ LSpace, (O L).Subsingleton) {δ : ι → DType} (hinj : Function.Injective δ) :
    IsExclusivityPartition O LSpace (fun i ↦ estimatorClass O LSpace (δ i)) := by
  refine ⟨fun i ↦ isExclusivityRegion_estimatorClass huniq (δ i), fun i j hij ↦ ?_⟩
  refine Set.disjoint_left.mpr fun L hLi hLj ↦ hij ?_
  exact hinj (huniq L hLi.1 hLi.2 hLj.2)

/-- When each $\delta_i$ in an injective family is optimal for at least one loss in $\mathscr{M}$
and optimal rules are unique on $\mathscr{M}$, the estimator-indexed classes form a realizable
exclusivity partition. -/
theorem isRealizableExclusivityPartition_estimatorClass {ι : Type*}
    {O : OptimalityOperator LType DType} {LSpace : Set LType}
    (huniq : ∀ L ∈ LSpace, (O L).Subsingleton) {δ : ι → DType} (hinj : Function.Injective δ)
    (hreal : ∀ i : ι, ∃ L ∈ LSpace, δ i ∈ O L) :
    IsRealizableExclusivityPartition O LSpace (fun i ↦ estimatorClass O LSpace (δ i)) := by
  refine ⟨isExclusivityPartition_estimatorClass huniq hinj, fun i ↦ ?_⟩
  obtain ⟨L, hL, hopt⟩ := hreal i
  exact ⟨L, ⟨hL, hopt⟩, δ i, hopt⟩

/-- Arbitrary pairwise disjoint decompositions of subsets containing no losses admitting
$\mathcal{O}$-optimal rules vacuously form a (nonrealizable) exclusivity partition. -/
theorem isExclusivityPartition_of_eq_empty {ι : Type*}
    {O : OptimalityOperator LType DType} {LSpace : Set LType} {C : ι → Set LType}
    (hsub : ∀ i : ι, C i ⊆ LSpace) (hdisj : Pairwise (Disjoint on C))
    (hempty : ∀ i : ι, ∀ L ∈ C i, O L = ∅) :
    IsExclusivityPartition O LSpace C := by
  refine ⟨fun i ↦ ⟨hsub i, fun δ L hL hδ _ _ _ ↦ ?_⟩, hdisj⟩
  rw [hempty i L hL] at hδ
  exact hδ

/-- No rule serves two regions (`\label{cor:nfl}`): if $\{\mathcal{C}_i\}$ is an exclusivity
partition of $\mathscr{M}$, $L \in \mathcal{C}_i$, and $L' \in \mathcal{C}_j$ with $i \neq j$,
then $\mathcal{O}(L) \cap \mathcal{O}(L') = \emptyset$. -/
theorem IsExclusivityPartition.disjoint_opt {ι : Type*}
    {O : OptimalityOperator LType DType} {LSpace : Set LType} {C : ι → Set LType}
    (hC : IsExclusivityPartition O LSpace C) {i j : ι} (hij : i ≠ j)
    {L L' : LType} (hL : L ∈ C i) (hL' : L' ∈ C j) :
    Disjoint (O L) (O L') := by
  refine Set.disjoint_left.mpr fun δ hδ hδ' ↦ ?_
  have hL'_not : L' ∉ C i := fun hmem ↦ Set.disjoint_left.mp (hC.2 hij) hmem hL'
  exact (hC.1 i).2 δ L hL hδ L' ⟨(hC.1 j).1 hL', hL'_not⟩ hδ'

/-- Invariants and exclusivity (`\label{lem:invariant}`, part (i)): the level sets of $I$ on
$\mathscr{M}$ form a total exclusivity partition iff distinct $I$-values yield disjoint optimal
sets. -/
theorem isTotalExclusivityPartition_preimage_iff {Λ : Type*}
    (O : OptimalityOperator LType DType) (M : Set LType) (I : LType → Λ) :
    IsTotalExclusivityPartition O M (fun lam : I '' M ↦ {L ∈ M | I L = lam.1}) ↔
      ∀ L ∈ M, ∀ L' ∈ M, I L ≠ I L' → Disjoint (O L) (O L') := by
  constructor
  · intro hPart L hL L' hL' hne
    let lam : I '' M := ⟨I L, L, hL, rfl⟩
    let lam' : I '' M := ⟨I L', L', hL', rfl⟩
    have hlam : lam ≠ lam' := fun heq ↦ hne (congr_arg Subtype.val heq)
    exact hPart.1.disjoint_opt hlam ⟨hL, rfl⟩ ⟨hL', rfl⟩
  · intro hS
    refine ⟨⟨fun lam ↦ ⟨fun _ h ↦ h.1, fun δ L hL hδ L' hL' hδ' ↦ ?_⟩, ?_⟩, ?_⟩
    · have hne : I L ≠ I L' := fun heq ↦ hL'.2 ⟨hL'.1, heq.symm.trans hL.2⟩
      exact Set.disjoint_left.mp (hS L hL.1 L' hL'.1 hne) hδ hδ'
    · intro lam₁ lam₂ hne
      refine Set.disjoint_left.mpr fun L hL₁ hL₂ ↦ hne ?_
      exact Subtype.ext (hL₁.2.symm.trans hL₂.2)
    · refine Subset.antisymm (iUnion_subset fun lam _ h ↦ h.1) fun L hL ↦ ?_
      exact mem_iUnion.mpr ⟨⟨I L, L, hL, rfl⟩, hL, rfl⟩

/-- Invariants and exclusivity (`\label{lem:invariant}`, part (i), realizability): the level sets
of $I$ on $\mathscr{M}$ form a realizable exclusivity partition iff separation holds and every
level set contains a loss with $\mathcal{O}(L) \neq \emptyset$. -/
theorem isRealizableExclusivityPartition_preimage_iff {Λ : Type*}
    (O : OptimalityOperator LType DType) (M : Set LType) (I : LType → Λ) :
    IsRealizableExclusivityPartition O M (fun lam : I '' M ↦ {L ∈ M | I L = lam.1}) ↔
      (∀ L ∈ M, ∀ L' ∈ M, I L ≠ I L' → Disjoint (O L) (O L')) ∧
        ∀ lam ∈ I '' M, ∃ L ∈ M, I L = lam ∧ (O L).Nonempty := by
  constructor
  · rintro ⟨hPart, hReal⟩
    have hTot : IsTotalExclusivityPartition O M (fun lam : I '' M ↦ {L ∈ M | I L = lam.1}) := by
      refine ⟨hPart, Subset.antisymm (iUnion_subset fun _ _ h ↦ h.1) fun L hL ↦ ?_⟩
      exact mem_iUnion.mpr ⟨⟨I L, L, hL, rfl⟩, hL, rfl⟩
    refine ⟨(isTotalExclusivityPartition_preimage_iff O M I).mp hTot, fun lam hlam ↦ ?_⟩
    obtain ⟨L, hL, δ, hδ⟩ := hReal ⟨lam, hlam⟩
    exact ⟨L, hL.1, hL.2, δ, hδ⟩
  · rintro ⟨hS, hReal⟩
    have hTot := (isTotalExclusivityPartition_preimage_iff O M I).mpr hS
    refine ⟨hTot.1, fun lam ↦ ?_⟩
    obtain ⟨L, hL, hIL, δ, hδ⟩ := hReal lam.1 lam.2
    exact ⟨L, ⟨hL, hIL⟩, δ, hδ⟩

/-- Invariants and exclusivity (`\label{lem:invariant}`, part (ii), set-valued form): if
separation holds and $\mathcal{O}$ is nonempty and constant on each level set, then level sets
equal the fibres of $L \mapsto \mathcal{O}(L)$ on $\mathscr{M}$. -/
theorem preimage_eq_fibre_of_invariant {Λ : Type*}
    {O : OptimalityOperator LType DType} {M : Set LType} {I : LType → Λ}
    (hS : ∀ L ∈ M, ∀ L' ∈ M, I L ≠ I L' → Disjoint (O L) (O L'))
    (hconst : ∀ L ∈ M, ∀ L' ∈ M, I L = I L' → O L = O L')
    (hne : ∀ L ∈ M, (O L).Nonempty)
    {L₀ : LType} (hL₀ : L₀ ∈ M) :
    {L ∈ M | I L = I L₀} = {L ∈ M | O L = O L₀} := by
  ext L
  refine ⟨fun ⟨hL, hI⟩ ↦ ⟨hL, hconst L hL L₀ hL₀ hI⟩, fun ⟨hL, hO⟩ ↦ ⟨hL, ?_⟩⟩
  by_contra hneI
  have hdisj := hS L hL L₀ hL₀ hneI
  rw [hO] at hdisj
  obtain ⟨δ, hδ⟩ := hne L₀ hL₀
  exact Set.disjoint_left.mp hdisj hδ hδ

/-- Complete invariant characterization (`\label{lem:invariant}`, part (ii)): when separation holds
and $\mathcal{O}(L) = \{f(I(L))\}$ on $\mathscr{M}$, the $I$-level sets equal the
$\mathcal{O}$-fibres on $\mathscr{M}$. -/
theorem preimage_eq_fibre_of_completeInvariant {Λ : Type*}
    {O : OptimalityOperator LType DType} {M : Set LType} {I : LType → Λ}
    (hS : ∀ L ∈ M, ∀ L' ∈ M, I L ≠ I L' → Disjoint (O L) (O L'))
    (hconst : ∃ f : Λ → DType, ∀ L ∈ M, O L = {f (I L)})
    {L₀ : LType} (hL₀ : L₀ ∈ M) :
    {L ∈ M | I L = I L₀} = {L ∈ M | O L = O L₀} := by
  obtain ⟨f, hf⟩ := hconst
  exact preimage_eq_fibre_of_invariant hS
    (fun L hL L' hL' hI ↦ by rw [hf L hL, hf L' hL', hI])
    (fun L hL ↦ by rw [hf L hL]; exact Set.singleton_nonempty _) hL₀

end ExclusivityRegions

/-! ### Compatibility components (`\label{subsec:components}`, `\label{prop:components}`) -/

section CompatibilityComponents

variable {LType DType : Type*}

/-- The compatibility graph $G_{\mathcal{O}}(\mathscr{M})$ on $\mathscr{M}$ whose edges join
distinct $\mathcal{O}$-compatible losses (`\label{subsec:components}`). -/
def compatibilityGraph (O : OptimalityOperator LType DType) (M : Set LType) :
    SimpleGraph ↥M where
  Adj u v := u ≠ v ∧ (O u.1 ∩ O v.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem compatibilityGraph_adj {O : OptimalityOperator LType DType} {M : Set LType}
    {u v : ↥M} :
    (compatibilityGraph O M).Adj u v ↔ u ≠ v ∧ (O u.1 ∩ O v.1).Nonempty := by
  unfold compatibilityGraph; rfl

/-- The subset of $LType$ corresponding to a connected component of $G_{\mathcal{O}}(\mathscr{M})$
(`\label{subsec:components}`). -/
def componentSet (O : OptimalityOperator LType DType) (M : Set LType)
    (c : (compatibilityGraph O M).ConnectedComponent) : Set LType :=
  {L | ∃ h : L ∈ M, (compatibilityGraph O M).connectedComponentMk ⟨L, h⟩ = c}

@[simp]
theorem mem_componentSet_iff {O : OptimalityOperator LType DType} {M : Set LType}
    {c : (compatibilityGraph O M).ConnectedComponent} {L : LType} :
    L ∈ componentSet O M c ↔
      ∃ h : L ∈ M, (compatibilityGraph O M).connectedComponentMk ⟨L, h⟩ = c := by
  unfold componentSet; rfl

theorem componentSet_subset {O : OptimalityOperator LType DType} {M : Set LType}
    (c : (compatibilityGraph O M).ConnectedComponent) : componentSet O M c ⊆ M :=
  fun _ ⟨h, _⟩ ↦ h

theorem componentSet_nonempty {O : OptimalityOperator LType DType} {M : Set LType}
    (c : (compatibilityGraph O M).ConnectedComponent) : (componentSet O M c).Nonempty := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u => exact ⟨u.1, u.2, rfl⟩

private theorem mem_exclusivityRegion_of_reachable {O : OptimalityOperator LType DType}
    {M C : Set LType} (hC : IsExclusivityRegion O M C) {u v : ↥M}
    (hreach : (compatibilityGraph O M).Reachable u v) (hu : u.1 ∈ C) : v.1 ∈ C := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hu
  | @cons a b d hadj _ ih =>
    apply ih
    by_contra hb
    rw [compatibilityGraph_adj] at hadj
    obtain ⟨δ, hδa, hδb⟩ := hadj.2
    exact hC.2 δ a.1 hu hδa b.1 ⟨b.2, hb⟩ hδb

/-- Exclusivity and components (`\label{prop:components}`, part (i)): $\mathcal{C} \subseteq
\mathscr{M}$ is an exclusivity region within $\mathscr{M}$ iff it is a union of compatibility
components. -/
theorem isExclusivityRegion_iff_eq_biUnion_components {O : OptimalityOperator LType DType}
    {M C : Set LType} :
    IsExclusivityRegion O M C ↔
      ∃ S : Set (compatibilityGraph O M).ConnectedComponent,
        C = ⋃ c ∈ S, componentSet O M c := by
  constructor
  · intro hC
    refine ⟨{c | ∃ u : ↥M, u.1 ∈ C ∧ (compatibilityGraph O M).connectedComponentMk u = c}, ?_⟩
    ext L
    constructor
    · intro hL
      have hM : L ∈ M := hC.1 hL
      refine mem_iUnion₂.mpr ⟨(compatibilityGraph O M).connectedComponentMk ⟨L, hM⟩,
        ⟨⟨L, hM⟩, hL, rfl⟩, hM, rfl⟩
    · intro hL
      obtain ⟨c, ⟨u, huC, huc⟩, hM, hLc⟩ := mem_iUnion₂.mp hL
      have hreach : (compatibilityGraph O M).Reachable u ⟨L, hM⟩ :=
        SimpleGraph.ConnectedComponent.exact (huc.trans hLc.symm)
      exact mem_exclusivityRegion_of_reachable hC hreach huC
  · rintro ⟨S, rfl⟩
    refine ⟨iUnion₂_subset fun c _ ↦ componentSet_subset c, fun δ L hL hδ L' hL' hδ' ↦ ?_⟩
    obtain ⟨c, hcS, hLM, hLc⟩ := mem_iUnion₂.mp hL
    have hne : (⟨L, hLM⟩ : ↥M) ≠ ⟨L', hL'.1⟩ := fun heq ↦ by
      have hLL' : L = L' := congr_arg Subtype.val heq
      subst hLL'
      exact hL'.2 (mem_iUnion₂.mpr ⟨c, hcS, hLM, hLc⟩)
    have hadj : (compatibilityGraph O M).Adj ⟨L, hLM⟩ ⟨L', hL'.1⟩ :=
      compatibilityGraph_adj.mpr ⟨hne, δ, hδ, hδ'⟩
    have heq' : (compatibilityGraph O M).connectedComponentMk ⟨L', hL'.1⟩ = c :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hLc
    exact hL'.2 (mem_iUnion₂.mpr ⟨c, hcS, hL'.1, heq'⟩)

/-- Exclusivity and components (`\label{prop:components}`, part (ii)): the compatibility
components form a total exclusivity partition of $\mathscr{M}$. -/
theorem compatibilityComponents_isTotalExclusivityPartition
    (O : OptimalityOperator LType DType) (M : Set LType) :
    IsTotalExclusivityPartition O M (componentSet O M) := by
  refine ⟨⟨fun c ↦ ?_, fun c₁ c₂ hne ↦ ?_⟩, ?_⟩
  · exact isExclusivityRegion_iff_eq_biUnion_components.mpr
      ⟨{c}, by ext L; simp⟩
  · refine Set.disjoint_left.mpr fun L ⟨hL, hc₁⟩ ⟨_, hc₂⟩ ↦ hne (hc₁.symm.trans hc₂)
  · refine Subset.antisymm (iUnion_subset fun c ↦ componentSet_subset c) fun L hL ↦ ?_
    exact mem_iUnion.mpr ⟨(compatibilityGraph O M).connectedComponentMk ⟨L, hL⟩, hL, rfl⟩

/-- Exclusivity and components (`\label{prop:components}`, part (ii)): the compatibility
components refine every total exclusivity partition of $\mathscr{M}$. -/
theorem compatibilityComponents_refines_totalExclusivityPartition {ι : Type*}
    {O : OptimalityOperator LType DType} {M : Set LType} {B : ι → Set LType}
    (hB : IsTotalExclusivityPartition O M B)
    (c : (compatibilityGraph O M).ConnectedComponent) :
    ∃ j : ι, componentSet O M c ⊆ B j := by
  obtain ⟨L₀, hL₀, hc₀⟩ := componentSet_nonempty c
  have hmem : L₀ ∈ ⋃ j : ι, B j := hB.2.symm ▸ hL₀
  obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
  refine ⟨j, fun L ⟨hL, hc⟩ ↦ ?_⟩
  have hreach : (compatibilityGraph O M).Reachable ⟨L₀, hL₀⟩ ⟨L, hL⟩ :=
    SimpleGraph.ConnectedComponent.exact (hc₀.trans hc.symm)
  exact mem_exclusivityRegion_of_reachable (hB.1.1 j) hreach hj

/-- Exclusivity and components (`\label{prop:components}`, part (ii), realizability): a
compatibility component fails to be realizable iff it is a singleton $\{L_0\}$ with
$\mathcal{O}(L_0) = \emptyset$. -/
theorem not_realizable_componentSet_iff {O : OptimalityOperator LType DType} {M : Set LType}
    {c : (compatibilityGraph O M).ConnectedComponent} :
    (¬ ∃ L ∈ componentSet O M c, (O L).Nonempty) ↔
      ∃ L₀ ∈ M, componentSet O M c = {L₀} ∧ O L₀ = ∅ := by
  constructor
  · intro hnot
    obtain ⟨L₀, hL₀, hc₀⟩ := componentSet_nonempty c
    have hO₀ : O L₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hnot ⟨L₀, ⟨hL₀, hc₀⟩, hne⟩
    refine ⟨L₀, hL₀, ?_, hO₀⟩
    ext L
    refine ⟨fun ⟨hL, hc⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · have hreach : (compatibilityGraph O M).Reachable ⟨L₀, hL₀⟩ ⟨L, hL⟩ :=
        SimpleGraph.ConnectedComponent.exact (hc₀.trans hc.symm)
      obtain ⟨p⟩ := hreach
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        exfalso
        rw [compatibilityGraph_adj] at hadj
        obtain ⟨δ, hδ, _⟩ := hadj.2
        rw [hO₀] at hδ
        exact hδ
    · rw [Set.mem_singleton_iff.mp hEq]
      exact ⟨hL₀, hc₀⟩
  · rintro ⟨L₀, _, hEq, hO₀⟩ ⟨L, hL, hne⟩
    rw [hEq, Set.mem_singleton_iff] at hL
    rw [hL, hO₀] at hne
    exact Set.not_nonempty_empty hne

/-- Exclusivity and components (`\label{prop:components}`, part (iii)): when $\mathcal{O}$ is
singleton-valued on $\mathscr{M}$, two losses in $\mathscr{M}$ are compatible iff their
$\mathcal{O}$-sets coincide. -/
theorem isCompatible_iff_eq_of_singleton {O : OptimalityOperator LType DType}
    {M : Set LType} (hsing : ∀ L ∈ M, ∃ d : DType, O L = {d})
    {L L' : LType} (hL : L ∈ M) (hL' : L' ∈ M) :
    IsCompatible O L L' ↔ O L = O L' := by
  obtain ⟨d, hd⟩ := hsing L hL
  obtain ⟨d', hd'⟩ := hsing L' hL'
  rw [isCompatible_iff, hd, hd']
  constructor
  · rintro ⟨x, hx, hx'⟩
    rw [Set.mem_singleton_iff] at hx hx'
    rw [← hx, ← hx']
  · intro hEq
    exact ⟨d, Set.mem_singleton d, by rw [← hEq]; exact Set.mem_singleton d⟩

/-- Exclusivity and components (`\label{prop:components}`, part (iii)): when $\mathcal{O}$ is
singleton-valued on $\mathscr{M}$, compatibility itself is an equivalence relation on
$\mathscr{M}$. -/
theorem equivalence_isCompatible_of_singleton {O : OptimalityOperator LType DType}
    {M : Set LType} (hsing : ∀ L ∈ M, ∃ d : DType, O L = {d}) :
    Equivalence (fun u v : ↥M ↦ IsCompatible O u.1 v.1) :=
  ⟨fun u ↦ (isCompatible_iff_eq_of_singleton hsing u.2 u.2).mpr rfl,
   fun {_ _} huv ↦ huv.symm,
   fun {u v w} huv hvw ↦ (isCompatible_iff_eq_of_singleton hsing u.2 w.2).mpr
     (((isCompatible_iff_eq_of_singleton hsing u.2 v.2).mp huv).trans
       ((isCompatible_iff_eq_of_singleton hsing v.2 w.2).mp hvw))⟩

/-- Exclusivity and components (`\label{prop:components}`, part (iii)): when $\mathcal{O}$ is
singleton-valued on $\mathscr{M}$, reachability equals equality of $\mathcal{O}$-values and
the components are the fibres of $L \mapsto \mathcal{O}(L)$ (together with
`isCompatible_iff_eq_of_singleton` and `equivalence_isCompatible_of_singleton`). -/
theorem compatibilityComponents_eq_fibres_of_singleton {O : OptimalityOperator LType DType}
    {M : Set LType} (hsing : ∀ L ∈ M, ∃ d : DType, O L = {d}) :
    (∀ u v : ↥M, (compatibilityGraph O M).Reachable u v ↔ O u.1 = O v.1) ∧
      ∀ c L₀, L₀ ∈ componentSet O M c → componentSet O M c = {L ∈ M | O L = O L₀} := by
  have hreach : ∀ u v : ↥M, (compatibilityGraph O M).Reachable u v ↔ O u.1 = O v.1 := by
    intro u v
    constructor
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons a b d hadj _ ih =>
        rw [compatibilityGraph_adj] at hadj
        obtain ⟨da, hda⟩ := hsing a.1 a.2
        obtain ⟨db, hdb⟩ := hsing b.1 b.2
        obtain ⟨x, hxa, hxb⟩ := hadj.2
        rw [hda, Set.mem_singleton_iff] at hxa
        rw [hdb, Set.mem_singleton_iff] at hxb
        have hab : O a.1 = O b.1 := by rw [hda, hdb, ← hxa, ← hxb]
        exact hab.trans ih
    · intro hEq
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · obtain ⟨d, hd⟩ := hsing u.1 u.2
        refine SimpleGraph.Adj.reachable (compatibilityGraph_adj.mpr ⟨huv, d, ?_, ?_⟩)
        · rw [hd]; exact Set.mem_singleton d
        · rw [← hEq, hd]; exact Set.mem_singleton d
  refine ⟨hreach, fun c L₀ ⟨hL₀, hc₀⟩ ↦ ?_⟩
  ext L
  refine ⟨fun ⟨hL, hc⟩ ↦ ⟨hL, (hreach ⟨L, hL⟩ ⟨L₀, hL₀⟩).mp
      (SimpleGraph.ConnectedComponent.exact (hc.trans hc₀.symm))⟩,
    fun ⟨hL, hEq⟩ ↦ ⟨hL, (SimpleGraph.ConnectedComponent.sound
      ((hreach ⟨L, hL⟩ ⟨L₀, hL₀⟩).mpr hEq)).trans hc₀⟩⟩

end CompatibilityComponents

/-! ### Invariances, minimax counterexample, addition, and conic structure
(`\label{subsec:invariance}`, `\label{prop:invariance}`, `\label{prop:cone}`) -/

section InvarianceAndCones

variable {Θ 𝓐 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓐] [TopologicalSpace 𝓐]

/-- An optimality operator $\mathcal{O}$ on `Loss Θ 𝓐` is invariant under positive scaling if
$\mathcal{O}(c L) = \mathcal{O}(L)$ for every $L$ and $c > 0$ (`\label{prop:invariance}`). -/
def IsScaleInvariant {DType : Type*} (O : OptimalityOperator (Loss Θ 𝓐) DType) : Prop :=
  ∀ (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c), O (L.smulPos c hc) = O L

theorem isScaleInvariant_def {DType : Type*} (O : OptimalityOperator (Loss Θ 𝓐) DType) :
    IsScaleInvariant O ↔
      ∀ (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c), O (L.smulPos c hc) = O L := by
  unfold IsScaleInvariant; rfl

theorem isScaleInvariant_iff {DType : Type*} {O : OptimalityOperator (Loss Θ 𝓐) DType} :
    IsScaleInvariant O ↔
      ∀ (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c), O (L.smulPos c hc) = O L := by
  unfold IsScaleInvariant; rfl

private theorem posteriorRisk_smulPos_addShift {𝒳 : Type*} (π_post : 𝒳 → Measure Θ)
    (c : ℝ) (hc : 0 < c) (L : Loss Θ 𝓐) (h : Θ → ℝ) (hm : Measurable h)
    (hnn : ∀ θ, 0 ≤ h θ) (x : 𝒳) (a : 𝓐) :
    posteriorRisk π_post ((L.smulPos c hc).addShift h hm hnn) x a =
      ENNReal.ofReal c * posteriorRisk π_post L x a + ∫⁻ θ, ENNReal.ofReal (h θ) ∂(π_post x) := by
  rw [posteriorRisk_addShift, posteriorRisk_smulPos]

/-- Positive scaling and a.s. finite parameter-only shifts preserve posterior Bayes optimality
(`\label{prop:invariance}`, part (i)). -/
theorem posteriorBayesOptimality_smulPos_addShift {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) (D : Set (DecisionRuleAE P_X 𝓐))
    (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c) (h : Θ → ℝ) (hm : Measurable h)
    (hnn : ∀ θ, 0 ≤ h θ) (hfin : ∀ᵐ x ∂P_X, (∫⁻ θ, ENNReal.ofReal (h θ) ∂(π_post x)) < ⊤) :
    posteriorBayesOptimality P_X π_post D ((L.smulPos c hc).addShift h hm hnn) =
      posteriorBayesOptimality P_X π_post D L := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  ext d
  induction d using DecisionRuleAE.inductionOn with
  | _ δ =>
    simp only [toAE_mem_posteriorBayesOptimality_iff]
    refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
    · filter_upwards [hfin, hmin] with x hfx hx a
      have hx' := hx a
      rw [posteriorRisk_smulPos_addShift, posteriorRisk_smulPos_addShift,
        ENNReal.add_le_add_iff_right hfx.ne,
        ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top] at hx'
      exact hx'
    · filter_upwards [hfin, hmin] with x hfx hx a
      rw [posteriorRisk_smulPos_addShift, posteriorRisk_smulPos_addShift,
        ENNReal.add_le_add_iff_right hfx.ne,
        ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]
      exact hx a

/-- Posterior Bayes optimality is invariant under positive scaling of the loss
(`\label{prop:invariance}`). -/
theorem isScaleInvariant_posteriorBayesOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) (D : Set (DecisionRuleAE P_X 𝓐)) :
    IsScaleInvariant (posteriorBayesOptimality P_X π_post D) := by
  intro L c hc
  have hEq : L.smulPos c hc = (L.smulPos c hc).addShift (fun _ ↦ 0) measurable_const
      (fun _ ↦ le_rfl) := by
    ext θ a; simp only [Loss.addShift_apply, add_zero]
  rw [hEq]
  refine posteriorBayesOptimality_smulPos_addShift P_X π_post D L c hc (fun _ ↦ 0)
    measurable_const (fun _ ↦ le_rfl) (Eventually.of_forall fun x ↦ ?_)
  simp

/-- Positive scaling and integrable parameter-only shifts preserve fixed-law Bayes optimality
(`\label{prop:invariance}`, part (i)). -/
theorem fixedLawBayesOptimality_smulPos_addShift (Q : Measure Θ) (S : Set 𝓐)
    (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c) (h : Θ → ℝ) (hm : Measurable h)
    (hnn : ∀ θ, 0 ≤ h θ) (hfin : (∫⁻ θ, ENNReal.ofReal (h θ) ∂Q) < ⊤) :
    fixedLawBayesOptimality Q S ((L.smulPos c hc).addShift h hm hnn) =
      fixedLawBayesOptimality Q S L := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hval : ∀ a : 𝓐,
      (∫⁻ θ, ENNReal.ofReal (((L.smulPos c hc).addShift h hm hnn) θ a) ∂Q) =
        ENNReal.ofReal c * (∫⁻ θ, ENNReal.ofReal (L θ a) ∂Q) +
          ∫⁻ θ, ENNReal.ofReal (h θ) ∂Q := fun a ↦ by
    simpa only [posteriorRisk_def] using
      posteriorRisk_smulPos_addShift (fun _ : Unit ↦ Q) c hc L h hm hnn () a
  ext a
  simp only [mem_fixedLawBayesOptimality_iff, hval, ENNReal.add_le_add_iff_right hfin.ne,
    ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]

/-- Fixed-law Bayes optimality is invariant under positive scaling of the loss
(`\label{prop:invariance}`). -/
theorem isScaleInvariant_fixedLawBayesOptimality (Q : Measure Θ) (S : Set 𝓐) :
    IsScaleInvariant (fixedLawBayesOptimality Q S) := by
  intro L c hc
  have hEq : L.smulPos c hc = (L.smulPos c hc).addShift (fun _ ↦ 0) measurable_const
      (fun _ ↦ le_rfl) := by
    ext θ a; simp only [Loss.addShift_apply, add_zero]
  rw [hEq]
  exact fixedLawBayesOptimality_smulPos_addShift Q S L c hc (fun _ ↦ 0)
    measurable_const (fun _ ↦ le_rfl) (by simp)

/-- Positive scaling and parameter-only shifts preserve oracle optimality over any class
$\mathscr{D}_0$ (`\label{prop:invariance}`, part (i)). -/
theorem oracleOptimality_smulPos_addShift {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Θ → Measure 𝒳) (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (D₀ : Set (DecisionRule 𝒳 𝓐)) (L : Loss Θ 𝓐) (c : ℝ) (hc : 0 < c)
    (h : Θ → ℝ) (hm : Measurable h) (hnn : ∀ θ, 0 ≤ h θ) :
    oracleOptimality P D₀ ((L.smulPos c hc).addShift h hm hnn) = oracleOptimality P D₀ L := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  ext δ
  simp only [mem_oracleOptimality_iff, risk_addShift P hP, risk_smulPos,
    ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top,
    ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]

/-- Oracle optimality over any subclass is invariant under positive scaling of the loss
(`\label{prop:invariance}`). -/
theorem isScaleInvariant_oracleOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Θ → Measure 𝒳) (D₀ : Set (DecisionRule 𝒳 𝓐)) :
    IsScaleInvariant (oracleOptimality P D₀) := by
  intro L c hc
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  ext δ
  simp only [mem_oracleOptimality_iff, risk_smulPos,
    ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]

/-- Minimax optimality is invariant under positive scaling of the loss
(`\label{prop:invariance}`, part (ii)). -/
theorem isScaleInvariant_minimaxOptimality {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Θ → Measure 𝒳) (D₀ : Set (DecisionRule 𝒳 𝓐)) :
    IsScaleInvariant (minimaxOptimality P D₀) := by
  intro L c hc
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  ext δ
  simp only [mem_minimaxOptimality_iff, worstCaseRisk_smulPos,
    ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top]

/-- Minimax optimality is in general not invariant under parameter-dependent shifts $L + h(\theta)$
(`\label{prop:invariance}`, part (ii)). -/
theorem minimaxOptimality_not_shiftInvariant :
    ∃ (P : Bool → Measure Unit) (_ : ∀ θ, IsProbabilityMeasure (P θ))
      (L : Loss Bool ℝ) (h : Bool → ℝ) (hm : Measurable h) (hnn : ∀ θ, 0 ≤ h θ),
      DecisionRule.const Unit (1 / 2 : ℝ) ∈ minimaxOptimality P Set.univ L ∧
      DecisionRule.const Unit (1 / 2 : ℝ) ∉
        minimaxOptimality P Set.univ (L.addShift h hm hnn) ∧
      DecisionRule.const Unit (1 : ℝ) ∈
        minimaxOptimality P Set.univ (L.addShift h hm hnn) ∧
      minimaxOptimality P Set.univ (L.addShift h hm hnn) ≠ minimaxOptimality P Set.univ L := by
  let P : Bool → Measure Unit := fun _ ↦ Measure.dirac ()
  have hP : ∀ θ, IsProbabilityMeasure (P θ) := fun _ ↦ Measure.dirac.isProbabilityMeasure
  let shift : Bool → ℝ := fun θ ↦ if θ then 1 else 0
  have hm : Measurable shift := Measurable.of_discrete
  have hnn : ∀ θ, 0 ≤ shift θ := fun θ ↦ by cases θ <;> norm_num [shift]
  let L : Loss Bool ℝ :=
    { toFun := fun θ a ↦ (a - if θ then 1 else 0) ^ 2
      measurable_toFun := ((measurable_snd.sub (hm.comp measurable_fst)).pow_const 2)
      nonneg := fun _ _ ↦ sq_nonneg _
      continuous_snd := fun _ ↦ (continuous_id.sub continuous_const).pow 2 }
  let L' := L.addShift shift hm hnn
  have hrisk : ∀ (M : Loss Bool ℝ) (δ : DecisionRule Unit ℝ) (θ : Bool),
      risk P M δ θ = ENNReal.ofReal (M θ (δ ())) := fun M δ θ ↦ by
    rw [risk_def]
    exact lintegral_dirac' () (((M.measurable_eval θ).comp δ.measurable_toFun).ennreal_ofReal)
  have hwc_le : ∀ (M : Loss Bool ℝ) (δ : DecisionRule Unit ℝ) (r : ℝ),
      (∀ θ : Bool, M θ (δ ()) ≤ r) → worstCaseRisk P M δ ≤ ENNReal.ofReal r := fun M δ r hr ↦ by
    rw [worstCaseRisk_def]
    exact iSup_le fun θ ↦ by rw [hrisk]; exact ENNReal.ofReal_le_ofReal (hr θ)
  have hle_wc : ∀ (M : Loss Bool ℝ) (δ : DecisionRule Unit ℝ) (θ : Bool),
      ENNReal.ofReal (M θ (δ ())) ≤ worstCaseRisk P M δ := fun M δ θ ↦ by
    rw [worstCaseRisk_def, ← hrisk M δ θ]
    exact le_iSup (fun t ↦ risk P M δ t) θ
  let δHalf : DecisionRule Unit ℝ := DecisionRule.const Unit (1 / 2 : ℝ)
  let δOne : DecisionRule Unit ℝ := DecisionRule.const Unit (1 : ℝ)
  have hHalf : δHalf ∈ minimaxOptimality P Set.univ L := by
    refine mem_minimaxOptimality_iff.mpr ⟨Set.mem_univ _, fun δ' _ ↦ ?_⟩
    have hwcHalf : worstCaseRisk P L δHalf ≤ ENNReal.ofReal (1 / 4) := by
      refine hwc_le L δHalf (1 / 4) fun θ ↦ ?_
      cases θ <;> simp [δHalf, L] <;> norm_num
    refine hwcHalf.trans ?_
    by_cases ha : δ' () ≤ 1 / 2
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hle_wc L δ' true)
      have hsq : (1 / 2 : ℝ) ≤ 1 - δ' () := by linarith
      have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      nlinarith [show L true (δ' ()) = (δ' () - 1) ^ 2 from by simp [L]]
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hle_wc L δ' false)
      have hsq : (1 / 2 : ℝ) < δ' () := not_le.mp ha
      nlinarith [show L false (δ' ()) = (δ' ()) ^ 2 from by simp [L]]
  have hOne : δOne ∈ minimaxOptimality P Set.univ L' := by
    refine mem_minimaxOptimality_iff.mpr ⟨Set.mem_univ _, fun δ' _ ↦ ?_⟩
    have hwcOne : worstCaseRisk P L' δOne ≤ ENNReal.ofReal 1 := by
      refine hwc_le L' δOne 1 fun θ ↦ ?_
      cases θ <;> simp [L', L, shift, δOne]
    refine hwcOne.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) (hle_wc L' δ' true))
    simp only [L', Loss.addShift_apply, L, shift, ↓reduceIte]
    linarith [sq_nonneg (δ' () - 1)]
  have hNotHalf : δHalf ∉ minimaxOptimality P Set.univ L' := by
    intro hmem
    have hle := (mem_minimaxOptimality_iff.mp hmem).2 δOne (Set.mem_univ _)
    have hwcOne : worstCaseRisk P L' δOne ≤ ENNReal.ofReal 1 := by
      refine hwc_le L' δOne 1 fun θ ↦ ?_
      cases θ <;> simp [L', L, shift, δOne]
    have hge : ENNReal.ofReal (5 / 4) ≤ worstCaseRisk P L' δHalf := by
      have hval : L' true (δHalf ()) = 5 / 4 := by
        simp [L', L, shift, δHalf]; norm_num
      exact hval ▸ hle_wc L' δHalf true
    have hlt : ENNReal.ofReal 1 < ENNReal.ofReal (5 / 4) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_lt_of_ge (hle.trans hwcOne) (hlt.trans_le hge)
  have hne : minimaxOptimality P Set.univ L' ≠ minimaxOptimality P Set.univ L := fun heq ↦
    hNotHalf (heq ▸ hHalf)
  exact ⟨P, hP, L, shift, hm, hnn, hHalf, hNotHalf, hOne, hne⟩

/-- Positive linear combinations of $\mathcal{O}_\Pi$-compatible finite-risk losses have optimal
set equal to the intersection of the individual optimal sets
(`\label{prop:invariance}`, part (iii)). -/
theorem posteriorBayesOptimality_addLoss_eq_inter {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) (D : Set (DecisionRuleAE P_X 𝓐))
    {L L' : Loss Θ 𝓐} (hcomp : IsCompatible (posteriorBayesOptimality P_X π_post D) L L')
    (hfin : ∀ᵐ x ∂P_X, ∀ a : 𝓐,
      posteriorRisk π_post L x a < ⊤ ∧ posteriorRisk π_post L' x a < ⊤)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    posteriorBayesOptimality P_X π_post D ((L.smulPos c hc).addLoss (L'.smulPos c' hc')) =
      posteriorBayesOptimality P_X π_post D L ∩ posteriorBayesOptimality P_X π_post D L' := by
  have hrisk_comb : ∀ (x : 𝒳) (a : 𝓐),
      posteriorRisk π_post ((L.smulPos c hc).addLoss (L'.smulPos c' hc')) x a =
        ENNReal.ofReal c * posteriorRisk π_post L x a +
          ENNReal.ofReal c' * posteriorRisk π_post L' x a := fun x a ↦ by
    simp only [posteriorRisk_addLoss, posteriorRisk_smulPos]
  obtain ⟨d₀, hd₀L, hd₀L'⟩ := hcomp
  induction d₀ using DecisionRuleAE.inductionOn with
  | _ δ₀ =>
    have hmin₀L := (toAE_mem_posteriorBayesOptimality_iff.mp hd₀L).2
    have hmin₀L' := (toAE_mem_posteriorBayesOptimality_iff.mp hd₀L').2
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hc'0 : ENNReal.ofReal c' ≠ 0 := (ENNReal.ofReal_pos.mpr hc').ne'
    ext d
    induction d using DecisionRuleAE.inductionOn with
    | _ δ =>
      simp only [Set.mem_inter_iff, toAE_mem_posteriorBayesOptimality_iff]
      constructor
      · rintro ⟨hD, hmin⟩
        have hboth : ∀ᵐ x ∂P_X,
            (∀ a : 𝓐, posteriorRisk π_post L x (δ x) ≤ posteriorRisk π_post L x a) ∧
            (∀ a : 𝓐, posteriorRisk π_post L' x (δ x) ≤ posteriorRisk π_post L' x a) := by
          filter_upwards [hfin, hmin₀L, hmin₀L', hmin] with x hxfin hx₀ hx₀' hxcomb
          have h1 : ENNReal.ofReal c * posteriorRisk π_post L x (δ₀ x) ≤
              ENNReal.ofReal c * posteriorRisk π_post L x (δ x) :=
            mul_le_mul_of_nonneg_left (hx₀ (δ x)) zero_le
          have h2 : ENNReal.ofReal c' * posteriorRisk π_post L' x (δ₀ x) ≤
              ENNReal.ofReal c' * posteriorRisk π_post L' x (δ x) :=
            mul_le_mul_of_nonneg_left (hx₀' (δ x)) zero_le
          have hsum : ENNReal.ofReal c * posteriorRisk π_post L x (δ x) +
                ENNReal.ofReal c' * posteriorRisk π_post L' x (δ x) ≤
              ENNReal.ofReal c * posteriorRisk π_post L x (δ₀ x) +
                ENNReal.ofReal c' * posteriorRisk π_post L' x (δ₀ x) := by
            have hx0 := hxcomb (δ₀ x)
            rwa [hrisk_comb, hrisk_comb] at hx0
          have hf1 : (ENNReal.ofReal c * posteriorRisk π_post L x (δ₀ x)) ≠ ⊤ :=
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hxfin (δ₀ x)).1).ne
          have hf2 : (ENNReal.ofReal c' * posteriorRisk π_post L' x (δ₀ x)) ≠ ⊤ :=
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hxfin (δ₀ x)).2).ne
          have hle2 : ENNReal.ofReal c' * posteriorRisk π_post L' x (δ x) ≤
              ENNReal.ofReal c' * posteriorRisk π_post L' x (δ₀ x) :=
            (ENNReal.add_le_add_iff_left hf1).mp ((add_le_add h1 le_rfl).trans hsum)
          have hle1 : ENNReal.ofReal c * posteriorRisk π_post L x (δ x) ≤
              ENNReal.ofReal c * posteriorRisk π_post L x (δ₀ x) :=
            (ENNReal.add_le_add_iff_right hf2).mp ((add_le_add le_rfl h2).trans hsum)
          have hL_le : posteriorRisk π_post L x (δ x) ≤ posteriorRisk π_post L x (δ₀ x) :=
            (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp hle1
          have hL'_le : posteriorRisk π_post L' x (δ x) ≤ posteriorRisk π_post L' x (δ₀ x) :=
            (ENNReal.mul_le_mul_iff_right hc'0 ENNReal.ofReal_ne_top).mp hle2
          exact ⟨fun a ↦ hL_le.trans (hx₀ a), fun a ↦ hL'_le.trans (hx₀' a)⟩
        exact ⟨⟨hD, hboth.mono fun _ h ↦ h.1⟩, ⟨hD, hboth.mono fun _ h ↦ h.2⟩⟩
      · rintro ⟨⟨hD, hmin₁⟩, ⟨_, hmin₂⟩⟩
        refine ⟨hD, ?_⟩
        filter_upwards [hmin₁, hmin₂] with x hx₁ hx₂ a
        rw [hrisk_comb, hrisk_comb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx₁ a) zero_le)
          (mul_le_mul_of_nonneg_left (hx₂ a) zero_le)

/-- Singleton fibres of $\mathcal{O}_\Pi$ restricted to finite posterior risk losses are closed
under positive scaling and addition (`\label{prop:invariance}`, part (iii)). -/
theorem fibre_posteriorBayesOptimality_isConvexCone {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) (D : Set (DecisionRuleAE P_X 𝓐))
    (d₀ : DecisionRuleAE P_X 𝓐) :
    let F : Set (Loss Θ 𝓐) :=
      {L | posteriorBayesOptimality P_X π_post D L = {d₀} ∧
        ∀ᵐ x ∂P_X, ∀ a : 𝓐, posteriorRisk π_post L x a < ⊤}
    (∀ L ∈ F, ∀ (c : ℝ) (hc : 0 < c), L.smulPos c hc ∈ F) ∧
      (∀ L ∈ F, ∀ L' ∈ F, L.addLoss L' ∈ F) := by
  intro F
  refine ⟨fun L ⟨hO, hfin⟩ c hc ↦ ⟨?_, ?_⟩, fun L ⟨hO, hfin⟩ L' ⟨hO', hfin'⟩ ↦ ⟨?_, ?_⟩⟩
  · rwa [isScaleInvariant_posteriorBayesOptimality]
  · filter_upwards [hfin] with x hx a
    rw [posteriorRisk_smulPos]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx a)
  · have hcomp : IsCompatible (posteriorBayesOptimality P_X π_post D) L L' :=
      ⟨d₀, hO ▸ Set.mem_singleton d₀, hO' ▸ Set.mem_singleton d₀⟩
    have hfin₂ : ∀ᵐ x ∂P_X, ∀ a : 𝓐,
        posteriorRisk π_post L x a < ⊤ ∧ posteriorRisk π_post L' x a < ⊤ := by
      filter_upwards [hfin, hfin'] with x hx hx' a; exact ⟨hx a, hx' a⟩
    have hEq : L.addLoss L' = (L.smulPos 1 zero_lt_one).addLoss (L'.smulPos 1 zero_lt_one) := by
      ext θ a; simp only [Loss.addLoss_apply, Loss.smulPos_apply, one_mul]
    rw [hEq, posteriorBayesOptimality_addLoss_eq_inter P_X π_post D hcomp hfin₂, hO, hO',
      Set.inter_self]
  · filter_upwards [hfin, hfin'] with x hx hx' a
    rw [posteriorRisk_addLoss]
    exact ENNReal.add_lt_top.mpr ⟨hx a, hx' a⟩

/-- A nonempty subset $K \subseteq \mathscr{L}$ closed under positive scalar multiplication
$L \mapsto c L$ ($c > 0$) is a loss cone (`\label{prop:cone}`). -/
def IsLossCone (K : Set (Loss Θ 𝓐)) : Prop :=
  K.Nonempty ∧ ∀ L ∈ K, ∀ (c : ℝ) (hc : 0 < c), L.smulPos c hc ∈ K

theorem isLossCone_def (K : Set (Loss Θ 𝓐)) :
    IsLossCone K ↔ K.Nonempty ∧ ∀ L ∈ K, ∀ (c : ℝ) (hc : 0 < c), L.smulPos c hc ∈ K := by
  unfold IsLossCone; rfl

theorem isLossCone_iff {K : Set (Loss Θ 𝓐)} :
    IsLossCone K ↔ K.Nonempty ∧ ∀ L ∈ K, ∀ (c : ℝ) (hc : 0 < c), L.smulPos c hc ∈ K := by
  unfold IsLossCone; rfl

/-- The ray saturation $\{c L : c > 0, L \in \mathcal{C}\}$ of $\mathcal{C}$
(`\label{prop:cone}`). -/
def raySaturation (C : Set (Loss Θ 𝓐)) : Set (Loss Θ 𝓐) :=
  {L | ∃ (c : ℝ) (hc : 0 < c), ∃ L₀ ∈ C, L = L₀.smulPos c hc}

@[simp]
theorem mem_raySaturation_iff {C : Set (Loss Θ 𝓐)} {L : Loss Θ 𝓐} :
    L ∈ raySaturation C ↔ ∃ (c : ℝ) (hc : 0 < c), ∃ L₀ ∈ C, L = L₀.smulPos c hc := by
  unfold raySaturation; rfl

/-- Any subset $\mathcal{C}$ is contained in its ray saturation. -/
theorem subset_raySaturation (C : Set (Loss Θ 𝓐)) :
    C ⊆ raySaturation C := by
  intro L hL
  refine ⟨1, zero_lt_one, L, hL, ?_⟩
  ext θ a; simp

/-- The ray saturation of any subset of a cone $K$ stays inside $K$. -/
theorem raySaturation_subset_of_isLossCone {K C : Set (Loss Θ 𝓐)}
    (hK : IsLossCone K) (hCK : C ⊆ K) :
    raySaturation C ⊆ K := by
  rintro L ⟨c, hc, L₀, hL₀, rfl⟩
  exact hK.2 L₀ (hCK hL₀) c hc

/-- Under a scale-invariant operator, any exclusivity region $\mathcal{C}$ is closed under
positive scalar multiplication at every realized loss $L \in \mathcal{C}$. -/
theorem ray_closed_of_isExclusivityRegion {DType : Type*}
    {O : OptimalityOperator (Loss Θ 𝓐) DType} (hO : IsScaleInvariant O)
    {LSpace C : Set (Loss Θ 𝓐)} (hC : IsExclusivityRegion O LSpace C)
    {L : Loss Θ 𝓐} (hL : L ∈ C) (hopt : ∃ δ : DType, δ ∈ O L)
    {c : ℝ} (hc : 0 < c) (hsmul : L.smulPos c hc ∈ LSpace) :
    L.smulPos c hc ∈ C := by
  by_contra hnot
  obtain ⟨δ, hδ⟩ := hopt
  have hδ' : δ ∈ O (L.smulPos c hc) := by rwa [hO L c hc]
  exact hC.2 δ L hL hδ (L.smulPos c hc) ⟨hsmul, hnot⟩ hδ'

/-- Ray saturation of an exclusivity region within a cone $K \subseteq \mathscr{L}$ under a
scale-invariant operator remains an exclusivity region within $\mathscr{L}$. -/
theorem isExclusivityRegion_raySaturation {DType : Type*}
    {O : OptimalityOperator (Loss Θ 𝓐) DType} (hO : IsScaleInvariant O)
    {LSpace K C : Set (Loss Θ 𝓐)} (hK : IsLossCone K) (hKL : K ⊆ LSpace)
    (hC : IsExclusivityRegion O LSpace C) (hCK : C ⊆ K) :
    IsExclusivityRegion O LSpace (raySaturation C) := by
  refine ⟨(raySaturation_subset_of_isLossCone hK hCK).trans hKL, fun δ L hL hδ L' hL' hopt' ↦ ?_⟩
  obtain ⟨c, hc, L₀, hL₀, rfl⟩ := hL
  have hδ₀ : δ ∈ O L₀ := by rwa [hO L₀ c hc] at hδ
  have hnot₀ : L' ∉ C := fun hmem ↦ hL'.2 (subset_raySaturation C hmem)
  exact hC.2 δ L₀ hL₀ hδ₀ L' ⟨hL'.1, hnot₀⟩ hopt'

/-- Completion along rays (`\label{prop:cone}`): given a cone $K$, a scale-invariant operator
$\mathcal{O}$, and pairwise disjoint realizable exclusivity regions $\{\mathcal{C}_i\}_{i \in I}$
within $K$ with no cross-homotheties, their ray saturations form a realizable total exclusivity
partition of $\bigcup_{i \in I} \widetilde{\mathcal{C}}_i$. -/
theorem prop_cone_completion_along_rays {ι DType : Type*}
    {K : Set (Loss Θ 𝓐)} (hK : IsLossCone K)
    {O : OptimalityOperator (Loss Θ 𝓐) DType} (hO : IsScaleInvariant O)
    {C : ι → Set (Loss Θ 𝓐)} (hCK : ∀ i : ι, C i ⊆ K)
    (hpart : IsExclusivityPartition O K C)
    (hreal : ∀ i : ι, ∃ L ∈ C i, (O L).Nonempty)
    (hnonhom : ∀ {i j : ι}, i ≠ j → ∀ L ∈ C i, ∀ L' ∈ C j,
      ∀ (c : ℝ) (hc : 0 < c), L ≠ L'.smulPos c hc) :
    IsTotalExclusivityPartition O (⋃ i : ι, raySaturation (C i))
        (fun i ↦ raySaturation (C i)) ∧
      IsRealizableExclusivityPartition O (⋃ i : ι, raySaturation (C i))
        (fun i ↦ raySaturation (C i)) := by
  have hpart_sat : IsExclusivityPartition O K (fun i ↦ raySaturation (C i)) := by
    refine ⟨fun i ↦ isExclusivityRegion_raySaturation hO hK Subset.rfl (hpart.1 i) (hCK i), ?_⟩
    intro i j hij
    refine Set.disjoint_left.mpr fun L hLi hLj ↦ ?_
    obtain ⟨c₁, hc₁, L₁, hL₁, rfl⟩ := hLi
    obtain ⟨c₂, hc₂, L₂, hL₂, heq⟩ := hLj
    refine hnonhom hij L₁ hL₁ L₂ hL₂ (c₂ / c₁) (div_pos hc₂ hc₁) ?_
    ext θ a
    have hpt := congr_arg (fun f : Loss Θ 𝓐 ↦ f θ a) heq
    simp only [Loss.smulPos_apply] at hpt ⊢
    field_simp [hc₁.ne'] at hpt ⊢
    linarith
  have htot : IsTotalExclusivityPartition O (⋃ i : ι, raySaturation (C i))
      (fun i ↦ raySaturation (C i)) :=
    hpart_sat.isTotalOn_iUnion
  refine ⟨htot, htot.1, fun i ↦ ?_⟩
  obtain ⟨L, hL, δ, hδ⟩ := hreal i
  exact ⟨L, subset_raySaturation (C i) hL, δ, hδ⟩

private noncomputable def witnessPriorQ : Measure ℝ :=
  ENNReal.ofReal (2 / 3) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 3) • Measure.dirac (3 : ℝ)

private def witnessAbsLoss : Loss ℝ ℝ where
  toFun θ a := |θ - a|
  measurable_toFun := (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  nonneg _ _ := abs_nonneg _
  continuous_snd _ := continuous_abs.comp (continuous_const.sub continuous_id)

private def witnessSqLoss : Loss ℝ ℝ where
  toFun θ a := (θ - a) ^ 2
  measurable_toFun := ((continuous_fst.sub continuous_snd).pow 2).measurable
  nonneg _ _ := sq_nonneg _
  continuous_snd _ := (continuous_const.sub continuous_id).pow 2

private theorem witness_lintegral_Q (L : Loss ℝ ℝ) (a : ℝ) :
    (∫⁻ θ, ENNReal.ofReal (L θ a) ∂witnessPriorQ) =
      ENNReal.ofReal ((2 / 3) * L 0 a + (1 / 3) * L 3 a) := by
  have hm : Measurable (fun θ : ℝ ↦ ENNReal.ofReal (L θ a)) :=
    (L.measurable_fst_eval a).ennreal_ofReal
  unfold witnessPriorQ
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (L.nonneg 0 a))
      (mul_nonneg (by norm_num) (L.nonneg 3 a))]

private theorem witnessAbsLoss_opt :
    fixedLawBayesOptimality witnessPriorQ Set.univ witnessAbsLoss = {0} := by
  ext a
  simp only [mem_fixedLawBayesOptimality_iff, Set.mem_univ, true_and, Set.mem_singleton_iff,
    witness_lintegral_Q]
  have hval : ∀ x : ℝ, (2 / 3 : ℝ) * witnessAbsLoss 0 x + (1 / 3) * witnessAbsLoss 3 x =
      (2 / 3) * |x| + (1 / 3) * |3 - x| := fun x ↦ by
    simp only [witnessAbsLoss, zero_sub, abs_neg]
  constructor
  · intro h
    have hle := h 0 (Set.mem_univ 0)
    rw [ENNReal.ofReal_le_ofReal_iff (by simp only [hval]; positivity), hval, hval] at hle
    have htri : (3 : ℝ) ≤ |a| + |3 - a| := by
      linarith [le_abs_self a, le_abs_self (3 - a)]
    have h0 : |a| = 0 := by
      have : (1 / 3 : ℝ) * |a| ≤ 0 := by
        have h1 : (2 / 3 : ℝ) * |0| + (1 / 3) * |3 - (0 : ℝ)| = 1 := by norm_num
        linarith
      linarith [abs_nonneg a]
    exact abs_eq_zero.mp h0
  · rintro rfl a' _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hval, hval]
    have htri : (3 : ℝ) ≤ |a'| + |3 - a'| := by
      linarith [le_abs_self a', le_abs_self (3 - a')]
    have h1 : (2 / 3 : ℝ) * |0| + (1 / 3) * |3 - (0 : ℝ)| = 1 := by norm_num
    linarith [abs_nonneg a']

private theorem witnessSqLoss_opt :
    fixedLawBayesOptimality witnessPriorQ Set.univ witnessSqLoss = {1} := by
  ext a
  simp only [mem_fixedLawBayesOptimality_iff, Set.mem_univ, true_and, Set.mem_singleton_iff,
    witness_lintegral_Q]
  have hval : ∀ x : ℝ, (2 / 3 : ℝ) * witnessSqLoss 0 x + (1 / 3) * witnessSqLoss 3 x =
      (x - 1) ^ 2 + 2 := fun x ↦ by
    simp only [witnessSqLoss]; ring
  constructor
  · intro h
    have hle := h 1 (Set.mem_univ 1)
    rw [ENNReal.ofReal_le_ofReal_iff (by rw [hval]; positivity), hval, hval] at hle
    have hsq : (a - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 1)]
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl a' _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hval, hval]
    nlinarith [sq_nonneg (a' - 1)]

/-- Unconditional non-vacuity witness exercising compatibility components, scale invariance,
and `prop_cone_completion_along_rays` on two disjoint positive loss rays under fixed-law Bayes
optimality. -/
theorem exists_exclusivity_structure_witness :
    ∃ (K : Set (Loss ℝ ℝ)) (O : OptimalityOperator (Loss ℝ ℝ) ℝ) (C : Bool → Set (Loss ℝ ℝ)),
      IsLossCone K ∧ IsScaleInvariant O ∧ (∀ b : Bool, C b ⊆ K) ∧
      IsExclusivityPartition O K C ∧
      Nontrivial (compatibilityGraph O K).ConnectedComponent ∧
      IsTotalExclusivityPartition O K (componentSet O K) ∧
      IsTotalExclusivityPartition O (⋃ b : Bool, raySaturation (C b))
        (fun b ↦ raySaturation (C b)) ∧
      IsRealizableExclusivityPartition O (⋃ b : Bool, raySaturation (C b))
        (fun b ↦ raySaturation (C b)) := by
  let O : OptimalityOperator (Loss ℝ ℝ) ℝ := fixedLawBayesOptimality witnessPriorQ Set.univ
  have hO : IsScaleInvariant O := isScaleInvariant_fixedLawBayesOptimality witnessPriorQ Set.univ
  let C : Bool → Set (Loss ℝ ℝ) := fun b ↦
    if b then {L | ∃ (c : ℝ) (hc : 0 < c), L = witnessSqLoss.smulPos c hc}
    else {L | ∃ (c : ℝ) (hc : 0 < c), L = witnessAbsLoss.smulPos c hc}
  let K : Set (Loss ℝ ℝ) := C false ∪ C true
  have hsmul_one : ∀ L : Loss ℝ ℝ, L = L.smulPos 1 zero_lt_one := fun L ↦ by
    ext θ a; simp
  have hsmul_mul : ∀ (L : Loss ℝ ℝ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c),
      (L.smulPos c hc).smulPos k hk = L.smulPos (k * c) (mul_pos hk hc) := fun L k c hk hc ↦ by
    ext θ a; simp [mul_assoc]
  have hK : IsLossCone K := by
    refine ⟨⟨witnessAbsLoss, Or.inl ⟨1, zero_lt_one, hsmul_one witnessAbsLoss⟩⟩, ?_⟩
    rintro L (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) k hk
    · exact Or.inl ⟨k * c, mul_pos hk hc, hsmul_mul witnessAbsLoss hk hc⟩
    · exact Or.inr ⟨k * c, mul_pos hk hc, hsmul_mul witnessSqLoss hk hc⟩
  have hCK : ∀ b : Bool, C b ⊆ K := fun b ↦ by cases b <;> [exact subset_union_left;
    exact subset_union_right]
  have hOptFalse : ∀ {L : Loss ℝ ℝ}, L ∈ C false → O L = {0} := fun {L} hL ↦ by
    rcases hL with ⟨c, hc, rfl⟩
    rw [hO witnessAbsLoss c hc]
    exact witnessAbsLoss_opt
  have hOptTrue : ∀ {L : Loss ℝ ℝ}, L ∈ C true → O L = {1} := fun {L} hL ↦ by
    rcases hL with ⟨c, hc, rfl⟩
    rw [hO witnessSqLoss c hc]
    exact witnessSqLoss_opt
  have hNonhom : ∀ {i j : Bool}, i ≠ j → ∀ L ∈ C i, ∀ L' ∈ C j,
      ∀ (c : ℝ) (hc : 0 < c), L ≠ L'.smulPos c hc := by
    intro i j hij L hL L' hL' c hc heq
    have hdisj : O L ≠ O L' := by
      cases i <;> cases j
      · exact absurd rfl hij
      · rw [hOptFalse hL, hOptTrue hL']; simp
      · rw [hOptTrue hL, hOptFalse hL']; simp
      · exact absurd rfl hij
    have heqO : O L = O L' := by rw [heq, hO L' c hc]
    exact hdisj heqO
  have hdisj_ft : Disjoint (C false) (C true) := by
    refine Set.disjoint_left.mpr fun L hLf hLt ↦ ?_
    exact hNonhom Bool.false_ne_true L hLf L hLt 1 zero_lt_one (hsmul_one L)
  have hpart : IsExclusivityPartition O K C := by
    refine ⟨fun b ↦ ⟨hCK b, fun δ L hL hδ L' hL' hδ' ↦ ?_⟩, fun b₁ b₂ hne ↦ ?_⟩
    · cases b
      · have hLt : L' ∈ C true := hL'.1.resolve_left hL'.2
        rw [hOptFalse hL, Set.mem_singleton_iff] at hδ
        rw [hOptTrue hLt, Set.mem_singleton_iff] at hδ'
        linarith
      · have hLf : L' ∈ C false := hL'.1.resolve_right hL'.2
        rw [hOptTrue hL, Set.mem_singleton_iff] at hδ
        rw [hOptFalse hLf, Set.mem_singleton_iff] at hδ'
        linarith
    · cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact hdisj_ft
      · exact hdisj_ft.symm
      · exact absurd rfl hne
  have hreal : ∀ b : Bool, ∃ L ∈ C b, (O L).Nonempty := fun b ↦ by
    cases b
    · have hmem : witnessAbsLoss ∈ C false := ⟨1, zero_lt_one, hsmul_one witnessAbsLoss⟩
      exact ⟨witnessAbsLoss, hmem, 0, by rw [hOptFalse hmem]; exact Set.mem_singleton 0⟩
    · have hmem : witnessSqLoss ∈ C true := ⟨1, zero_lt_one, hsmul_one witnessSqLoss⟩
      exact ⟨witnessSqLoss, hmem, 1, by rw [hOptTrue hmem]; exact Set.mem_singleton 1⟩
  have hcone := prop_cone_completion_along_rays hK hO hCK hpart hreal @hNonhom
  have hsing : ∀ L ∈ K, ∃ d : ℝ, O L = {d} := by
    rintro L (hLf | hLt)
    · exact ⟨0, hOptFalse hLf⟩
    · exact ⟨1, hOptTrue hLt⟩
  have hreach := (compatibilityComponents_eq_fibres_of_singleton hsing).1
  have hnt : Nontrivial (compatibilityGraph O K).ConnectedComponent := by
    let u : ↥K := ⟨witnessAbsLoss, Or.inl ⟨1, zero_lt_one, hsmul_one witnessAbsLoss⟩⟩
    let v : ↥K := ⟨witnessSqLoss, Or.inr ⟨1, zero_lt_one, hsmul_one witnessSqLoss⟩⟩
    refine ⟨⟨(compatibilityGraph O K).connectedComponentMk u,
      (compatibilityGraph O K).connectedComponentMk v, fun heq ↦ ?_⟩⟩
    have hOeq : O u.1 = O v.1 := (hreach u v).mp (SimpleGraph.ConnectedComponent.exact heq)
    dsimp only [O, u, v] at hOeq
    rw [witnessAbsLoss_opt, witnessSqLoss_opt] at hOeq
    have h01 : (0 : ℝ) ∈ ({1} : Set ℝ) := hOeq ▸ Set.mem_singleton 0
    norm_num at h01
  exact ⟨K, O, C, hK, hO, hCK, hpart, hnt,
    compatibilityComponents_isTotalExclusivityPartition O K, hcone.1, hcone.2⟩

end InvarianceAndCones

/-! ### Coarsening the optimality operator (`\label{subsec:coarsening}`,
`\label{prop:coarsening}`) -/

section Coarsening

variable {LType DType DType' : Type*}

/-- Ordering $\mathcal{O}_1 \preceq \mathcal{O}_2$ on optimality operators defined pointwise by
$\mathcal{O}_1(L) \subseteq \mathcal{O}_2(L)$ (`\label{subsec:coarsening}`). -/
def OpLe (O₁ O₂ : OptimalityOperator LType DType) : Prop :=
  ∀ L : LType, O₁ L ⊆ O₂ L

theorem opLe_def (O₁ O₂ : OptimalityOperator LType DType) :
    OpLe O₁ O₂ ↔ ∀ L : LType, O₁ L ⊆ O₂ L := by
  unfold OpLe; rfl

@[simp]
theorem opLe_iff {O₁ O₂ : OptimalityOperator LType DType} :
    OpLe O₁ O₂ ↔ ∀ L : LType, O₁ L ⊆ O₂ L := by
  unfold OpLe; rfl

theorem OpLe.refl (O : OptimalityOperator LType DType) : OpLe O O :=
  fun _ ↦ Subset.rfl

theorem OpLe.trans {O₁ O₂ O₃ : OptimalityOperator LType DType}
    (h₁₂ : OpLe O₁ O₂) (h₂₃ : OpLe O₂ O₃) : OpLe O₁ O₃ :=
  fun L ↦ (h₁₂ L).trans (h₂₃ L)

/-- The readout operator $(\pi \circ \mathcal{O})(L) := \pi(\mathcal{O}(L))$ induced by a fixed
map $\pi : \mathscr{D} \to \mathscr{D}'$ (`\label{subsec:coarsening}`). -/
def readoutOp (π : DType → DType') (O : OptimalityOperator LType DType) :
    OptimalityOperator LType DType' :=
  fun L ↦ π '' O L

theorem readoutOp_def (π : DType → DType') (O : OptimalityOperator LType DType) :
    readoutOp π O = fun L ↦ π '' O L := by
  unfold readoutOp; rfl

@[simp]
theorem readoutOp_apply (π : DType → DType') (O : OptimalityOperator LType DType) (L : LType) :
    readoutOp π O L = π '' O L := by
  unfold readoutOp; rfl

/-- Coarsening preserves compatibility (`\label{prop:coarsening}`, part (i)). -/
theorem isCompatible_of_opLe {O₁ O₂ : OptimalityOperator LType DType} (hle : OpLe O₁ O₂)
    {L L' : LType} (hcomp : IsCompatible O₁ L L') : IsCompatible O₂ L L' := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := hcomp
  exact ⟨δ, hle L hδ₁, hle L' hδ₂⟩

/-- Every $\mathcal{O}_1$-component lies in an $\mathcal{O}_2$-component when
$\mathcal{O}_1 \preceq \mathcal{O}_2$ (`\label{prop:coarsening}`, part (i)). -/
theorem componentSet_subset_of_opLe {O₁ O₂ : OptimalityOperator LType DType}
    (hle : OpLe O₁ O₂) (M : Set LType)
    (c₁ : (compatibilityGraph O₁ M).ConnectedComponent) :
    ∃ c₂ : (compatibilityGraph O₂ M).ConnectedComponent,
      componentSet O₁ M c₁ ⊆ componentSet O₂ M c₂ := by
  let φ : compatibilityGraph O₁ M →g compatibilityGraph O₂ M :=
    { toFun := id
      map_rel' := fun hadj ↦ by
        rw [compatibilityGraph_adj] at hadj ⊢
        exact ⟨hadj.1, isCompatible_of_opLe hle hadj.2⟩ }
  refine ⟨c₁.map φ, fun L ⟨hL, hc⟩ ↦ ⟨hL, ?_⟩⟩
  rw [← hc, SimpleGraph.ConnectedComponent.map_mk]
  rfl

/-- Every exclusivity region under $\mathcal{O}_2$ is an exclusivity region under
$\mathcal{O}_1$ when $\mathcal{O}_1 \preceq \mathcal{O}_2$ (`\label{prop:coarsening}`,
part (i)). -/
theorem isExclusivityRegion_of_opLe {O₁ O₂ : OptimalityOperator LType DType}
    (hle : OpLe O₁ O₂) {M C : Set LType} (hC : IsExclusivityRegion O₂ M C) :
    IsExclusivityRegion O₁ M C :=
  ⟨hC.1, fun δ L hL hδ L' hL' hδ' ↦ hC.2 δ L hL (hle L hδ) L' hL' (hle L' hδ')⟩

/-- Passing to a readout preserves compatibility (`\label{prop:coarsening}`, part (ii)). -/
theorem isCompatible_readout {π : DType → DType'} {O : OptimalityOperator LType DType}
    {L L' : LType} (hcomp : IsCompatible O L L') :
    IsCompatible (readoutOp π O) L L' := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := hcomp
  exact ⟨π δ, ⟨δ, hδ₁, rfl⟩, ⟨δ, hδ₂, rfl⟩⟩

/-- Every $\mathcal{O}$-component lies in a $(\pi \circ \mathcal{O})$-component for any readout
$\pi$ (`\label{prop:coarsening}`, part (ii)). -/
theorem componentSet_subset_readout (π : DType → DType')
    (O : OptimalityOperator LType DType) (M : Set LType)
    (c₁ : (compatibilityGraph O M).ConnectedComponent) :
    ∃ c₂ : (compatibilityGraph (readoutOp π O) M).ConnectedComponent,
      componentSet O M c₁ ⊆ componentSet (readoutOp π O) M c₂ := by
  let φ : compatibilityGraph O M →g compatibilityGraph (readoutOp π O) M :=
    { toFun := id
      map_rel' := fun hadj ↦ by
        rw [compatibilityGraph_adj] at hadj ⊢
        exact ⟨hadj.1, isCompatible_readout hadj.2⟩ }
  refine ⟨c₁.map φ, fun L ⟨hL, hc⟩ ↦ ⟨hL, ?_⟩⟩
  rw [← hc, SimpleGraph.ConnectedComponent.map_mk]
  rfl

/-- Every exclusivity region under $\pi \circ \mathcal{O}$ is an exclusivity region under
$\mathcal{O}$ (`\label{prop:coarsening}`, part (ii)). -/
theorem isExclusivityRegion_readout {π : DType → DType'}
    {O : OptimalityOperator LType DType} {M C : Set LType}
    (hC : IsExclusivityRegion (readoutOp π O) M C) : IsExclusivityRegion O M C :=
  ⟨hC.1, fun δ L hL hδ L' hL' hδ' ↦
    hC.2 (π δ) L hL (by rw [readoutOp_apply]; exact ⟨δ, hδ, rfl⟩)
      L' hL' (by rw [readoutOp_apply]; exact ⟨δ, hδ', rfl⟩)⟩

end Coarsening

end Papers.arxiv_2507_12447
