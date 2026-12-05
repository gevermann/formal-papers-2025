module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.Defs
public import Mathlib.Data.Fintype.Prod

/-!
# Partition-Based Decision Problems and Question-Sensitive Intention

Formalizes Section 3 (`\label{sec:partitions}`, Definitions 1–5 and finite indexed subject-matter
primitives) of Daniil Khaitovich and Aybüke Özgün, *"Hyperintensional Intention"*
(`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64):
* `\label{def:questions_as_partitions}`: `DecisionPartition.*` basic partition API.
* `\label{def:solutions_resolutions}`: `IsCompleteSolution`, `IsPartialSolution`, and Boolean
  and arbitrary-union closure.
* `\label{def:subject_matters}`: `propSubjectMatter`, `parts_top_decisionPartition`, and
  `coe_inf_decisionPartition`.
* `\label{def:parthood_on_sm}`: `ExtensionalParthood` and `ExtensionalEquiv`, identified with
  Mathlib's reverse partition refinement order (`P₂ ≤ P₁`) and partition equality (`P₁ = P₂`).
* `\label{def:definability_revised}`: `PartitionProposalOneIntends`, `QuestionSensitiveIntends`,
  consistency, agglomeration, failure of unrestricted entailment, and atomic congruence.
-/

public section

namespace Papers.arxiv_2511_22371

open Function

universe u

/-! ### Decision problems as partitions -/

namespace DecisionPartition

variable {W : Type*}

/-- The empty set is never a cell of a decision partition. -/
lemma empty_notMem (P : DecisionPartition W) : (∅ : Set W) ∉ P :=
  Partition.empty_notMem

/-- The union of all cells of a decision partition is the entire space of possible worlds. -/
lemma sUnion_eq_univ (P : DecisionPartition W) : ⋃₀ (P : Set (Set W)) = Set.univ :=
  P.sUnion_eq

/-- Distinct cells of a decision partition are disjoint. -/
lemma disjoint_of_ne (P : DecisionPartition W) {X Y : Set W}
    (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y) : Disjoint X Y :=
  P.disjoint hX hY hXY

/-- Distinct cells of a decision partition have empty intersection. -/
lemma inter_eq_empty_of_ne (P : DecisionPartition W) {X Y : Set W}
    (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y) : X ∩ Y = ∅ :=
  (P.disjoint_of_ne hX hY hXY).inter_eq

/-- Every decision partition on a nonempty set of possible worlds has at least one cell. -/
lemma parts_nonempty [Nonempty W] (P : DecisionPartition W) : (P : Set (Set W)).Nonempty :=
  Partition.parts_nonempty P Set.univ_nonempty.ne_empty

end DecisionPartition

/-! ### Complete and partial solutions -/

section Solutions

variable {W : Type*}

/-- A set of possible worlds `X` is a complete solution to a decision partition `P` if `X` is a
cell of `P`. -/
@[expose] def IsCompleteSolution (P : DecisionPartition W) (X : Set W) : Prop :=
  X ∈ P

lemma isCompleteSolution_def {P : DecisionPartition W} {X : Set W} :
    IsCompleteSolution P X ↔ X ∈ P :=
  Iff.rfl

@[simp, grind =]
lemma isCompleteSolution_iff {P : DecisionPartition W} {X : Set W} :
    IsCompleteSolution P X ↔ X ∈ P :=
  Iff.rfl

/-- A set of possible worlds `A` is a partial solution to a decision partition `P` if `A` is the
union of some family of cells of `P`. -/
@[expose] def IsPartialSolution (P : DecisionPartition W) (A : Set W) : Prop :=
  ∃ S ⊆ (P : Set (Set W)), A = ⋃₀ S

lemma isPartialSolution_def {P : DecisionPartition W} {A : Set W} :
    IsPartialSolution P A ↔ ∃ S ⊆ (P : Set (Set W)), A = ⋃₀ S :=
  Iff.rfl

lemma isPartialSolution_iff {P : DecisionPartition W} {A : Set W} :
    IsPartialSolution P A ↔ ∃ S ⊆ (P : Set (Set W)), A = ⋃₀ S :=
  Iff.rfl

/-- A set `A` is a partial solution to `P` if and only if it is the union of an indexed family of
cells of `P`. -/
lemma isPartialSolution_iff_iUnion {W : Type u} {P : DecisionPartition W} {A : Set W} :
    IsPartialSolution P A ↔ ∃ (I : Type u) (X : I → Set W), (∀ i, X i ∈ P) ∧ A = ⋃ i, X i := by
  rw [isPartialSolution_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, Subtype.val, fun i ↦ hS i.2, by ext w; simp⟩
  · rintro ⟨I, X, hX, rfl⟩
    exact ⟨Set.range X, Set.range_subset_iff.mpr hX, by simp [Set.sUnion_range]⟩

/-- A set `A` is a partial solution to `P` if and only if every cell of `P` meeting `A` is
contained in `A`. -/
lemma isPartialSolution_iff_forall_mem {P : DecisionPartition W} {A : Set W} :
    IsPartialSolution P A ↔ ∀ X ∈ P, (X ∩ A).Nonempty → X ⊆ A := by
  rw [isPartialSolution_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨S, hS, rfl⟩ X hX ⟨w, hwX, Y, hYS, hwY⟩
    exact (P.eq_of_mem_of_mem hX (hS hYS) hwX hwY) ▸ Set.subset_sUnion_of_mem hYS
  · refine ⟨{X ∈ (P : Set (Set W)) | X ⊆ A}, fun _ hX ↦ hX.1, ?_⟩
    ext w
    refine ⟨fun hwA ↦ ?_, fun ⟨X, ⟨_, hXA⟩, hwX⟩ ↦ hXA hwX⟩
    obtain ⟨X, hX, hwX⟩ := P.mem_iff_exists.mp (Set.mem_univ w)
    exact ⟨X, ⟨hX, h X hX ⟨w, hwX, hwA⟩⟩, hwX⟩

/-- Every complete solution to `P` is a partial solution to `P`. -/
theorem IsCompleteSolution.isPartialSolution {P : DecisionPartition W} {X : Set W}
    (hX : IsCompleteSolution P X) : IsPartialSolution P X :=
  ⟨{X}, Set.singleton_subset_iff.mpr hX, (Set.sUnion_singleton X).symm⟩

@[simp]
lemma isPartialSolution_empty (P : DecisionPartition W) : IsPartialSolution P ∅ :=
  ⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩

@[simp]
lemma isPartialSolution_univ (P : DecisionPartition W) : IsPartialSolution P Set.univ :=
  ⟨(P : Set (Set W)), subset_rfl, P.sUnion_eq.symm⟩

/-- Partial solutions to a decision partition are closed under complementation. -/
theorem IsPartialSolution.compl {P : DecisionPartition W} {A : Set W}
    (hA : IsPartialSolution P A) : IsPartialSolution P Aᶜ := by
  obtain ⟨S, hS, rfl⟩ := hA
  refine ⟨(P : Set (Set W)) \ S, Set.sdiff_subset, ?_⟩
  ext w
  refine ⟨fun hw ↦ ?_, fun ⟨X, ⟨hX, hXS⟩, hwX⟩ ⟨Y, hYS, hwY⟩ ↦ ?_⟩
  · obtain ⟨X, hX, hwX⟩ := P.mem_iff_exists.mp (Set.mem_univ w)
    exact ⟨X, ⟨hX, fun hXS ↦ hw ⟨X, hXS, hwX⟩⟩, hwX⟩
  · exact hXS (P.eq_of_mem_of_mem hX (hS hYS) hwX hwY ▸ hYS)

@[simp]
lemma isPartialSolution_compl_iff {P : DecisionPartition W} {A : Set W} :
    IsPartialSolution P Aᶜ ↔ IsPartialSolution P A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsPartialSolution.compl⟩

/-- Partial solutions to a decision partition are closed under binary union. -/
theorem IsPartialSolution.union {P : DecisionPartition W} {A B : Set W}
    (hA : IsPartialSolution P A) (hB : IsPartialSolution P B) :
    IsPartialSolution P (A ∪ B) := by
  obtain ⟨S₁, hS₁, rfl⟩ := hA
  obtain ⟨S₂, hS₂, rfl⟩ := hB
  exact ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, (Set.sUnion_union S₁ S₂).symm⟩

/-- Partial solutions to a decision partition are closed under arbitrary unions. -/
theorem IsPartialSolution.sUnion {P : DecisionPartition W} {𝒜 : Set (Set W)}
    (h𝒜 : ∀ A ∈ 𝒜, IsPartialSolution P A) : IsPartialSolution P (⋃₀ 𝒜) := by
  rw [isPartialSolution_iff_forall_mem]
  intro X hX ⟨w, hwX, A, hA𝒜, hwA⟩
  exact ((isPartialSolution_iff_forall_mem.mp (h𝒜 A hA𝒜)) X hX ⟨w, hwX, hwA⟩).trans
    (Set.subset_sUnion_of_mem hA𝒜)

/-- Partial solutions to a decision partition are closed under arbitrary indexed unions. -/
theorem IsPartialSolution.iUnion {ι : Type*} {P : DecisionPartition W} {f : ι → Set W}
    (hf : ∀ i, IsPartialSolution P (f i)) : IsPartialSolution P (⋃ i, f i) := by
  rw [← Set.sUnion_range]
  exact IsPartialSolution.sUnion (Set.forall_mem_range.mpr hf)

/-- Partial solutions to a decision partition are closed under binary intersection. -/
theorem IsPartialSolution.inter {P : DecisionPartition W} {A B : Set W}
    (hA : IsPartialSolution P A) (hB : IsPartialSolution P B) :
    IsPartialSolution P (A ∩ B) := by
  obtain ⟨S₁, hS₁, rfl⟩ := hA
  obtain ⟨S₂, hS₂, rfl⟩ := hB
  refine ⟨S₁ ∩ S₂, Set.inter_subset_left.trans hS₁, ?_⟩
  ext w
  refine ⟨?_, fun ⟨X, ⟨hX₁, hX₂⟩, hwX⟩ ↦ ⟨⟨X, hX₁, hwX⟩, ⟨X, hX₂, hwX⟩⟩⟩
  rintro ⟨⟨X, hX₁, hwX⟩, ⟨Y, hY₂, hwY⟩⟩
  exact ⟨X, ⟨hX₁, (P.eq_of_mem_of_mem (hS₁ hX₁) (hS₂ hY₂) hwX hwY) ▸ hY₂⟩, hwX⟩

end Solutions

/-! ### Partition subject-matter primitives -/

section SubjectMatterPrimitives

variable {W : Type*}

/-- On a nonempty world space, the top decision partition has `{Set.univ}` as its unique cell. -/
lemma parts_top_decisionPartition [Nonempty W] :
    ((⊤ : DecisionPartition W) : Set (Set W)) = {Set.univ} :=
  Partition.parts_top Set.univ_nonempty.ne_empty

/-- The binary subject-matter partition of a proposition `A : Set W`, obtained by removing `∅`
from `{A, Aᶜ}`. -/
@[expose] def propSubjectMatter (A : Set W) : DecisionPartition W :=
  Partition.removeBot ({A, Aᶜ} : Set (Set W))
    (by
      rw [sSupIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact (hXY rfl).elim)
    (by rw [sSup_pair]; exact Set.union_compl_self A)

/-- The cells of `propSubjectMatter A` are `{A, Aᶜ} \ {∅}`. -/
lemma coe_propSubjectMatter (A : Set W) :
    ((propSubjectMatter A : DecisionPartition W) : Set (Set W)) = {A, Aᶜ} \ {∅} :=
  rfl

@[simp, grind =]
lemma mem_propSubjectMatter_iff {A X : Set W} :
    X ∈ propSubjectMatter A ↔ (X = A ∨ X = Aᶜ) ∧ X ≠ ∅ := by
  simp [propSubjectMatter]

@[simp]
lemma propSubjectMatter_compl (A : Set W) : propSubjectMatter Aᶜ = propSubjectMatter A := by
  ext X
  simp [or_comm]

@[simp]
lemma propSubjectMatter_univ : propSubjectMatter (Set.univ : Set W) = ⊤ := by
  ext X
  simp only [mem_propSubjectMatter_iff, Set.compl_univ, Partition.mem_top_iff, Set.bot_eq_empty]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩
  rintro ⟨rfl | rfl, hne⟩
  · exact ⟨rfl, hne⟩
  · exact (hne rfl).elim

@[simp]
lemma propSubjectMatter_empty : propSubjectMatter (∅ : Set W) = ⊤ := by
  rw [← propSubjectMatter_compl, Set.compl_empty, propSubjectMatter_univ]

/-- Every proposition `A` is a partial solution to its own subject-matter partition. -/
theorem isPartialSolution_self_propSubjectMatter (A : Set W) :
    IsPartialSolution (propSubjectMatter A) A := by
  by_cases hA : A = ∅
  · subst hA; exact isPartialSolution_empty _
  · exact IsCompleteSolution.isPartialSolution
      (isCompleteSolution_iff.mpr (mem_propSubjectMatter_iff.mpr ⟨Or.inl rfl, hA⟩))

/-- The complement of `A` is a partial solution to the subject-matter partition of `A`. -/
theorem isPartialSolution_compl_propSubjectMatter (A : Set W) :
    IsPartialSolution (propSubjectMatter A) Aᶜ :=
  (isPartialSolution_self_propSubjectMatter A).compl

/-- The cells of the meet `P₁ ⊓ P₂` of two decision partitions are all nonempty pairwise
intersections of cells from `P₁` and `P₂`. -/
lemma coe_inf_decisionPartition (P₁ P₂ : DecisionPartition W) :
    ((P₁ ⊓ P₂ : DecisionPartition W) : Set (Set W)) =
      {Z : Set W | ∃ X ∈ P₁, ∃ Y ∈ P₂, Z = X ∩ Y} \ {∅} := by
  ext Z
  simp [Partition.mem_inf_iff, and_comm]

end SubjectMatterPrimitives

/-! ### Extensional parthood and equivalence -/

section ExtensionalParthood

variable {W : Type*}

/-- A decision partition `P₁` is an extensional part of `P₂` if every cell of `P₁` is a union of
some family of cells of `P₂`. -/
@[expose] def ExtensionalParthood (P₁ P₂ : DecisionPartition W) : Prop :=
  ∀ X ∈ P₁, ∃ S ⊆ (P₂ : Set (Set W)), X = ⋃₀ S

lemma extensionalParthood_def {P₁ P₂ : DecisionPartition W} :
    ExtensionalParthood P₁ P₂ ↔ ∀ X ∈ P₁, ∃ S ⊆ (P₂ : Set (Set W)), X = ⋃₀ S :=
  Iff.rfl

lemma extensionalParthood_iff {P₁ P₂ : DecisionPartition W} :
    ExtensionalParthood P₁ P₂ ↔ ∀ X ∈ P₁, IsPartialSolution P₂ X :=
  Iff.rfl

/-- Two decision partitions are extensionally equivalent if each is an extensional part of the
other. -/
@[expose] def ExtensionalEquiv (P₁ P₂ : DecisionPartition W) : Prop :=
  ExtensionalParthood P₁ P₂ ∧ ExtensionalParthood P₂ P₁

lemma extensionalEquiv_def {P₁ P₂ : DecisionPartition W} :
    ExtensionalEquiv P₁ P₂ ↔ ExtensionalParthood P₁ P₂ ∧ ExtensionalParthood P₂ P₁ :=
  Iff.rfl

@[simp, grind =]
lemma extensionalEquiv_iff {P₁ P₂ : DecisionPartition W} :
    ExtensionalEquiv P₁ P₂ ↔ ExtensionalParthood P₁ P₂ ∧ ExtensionalParthood P₂ P₁ :=
  Iff.rfl

/-- Extensional parthood `ExtensionalParthood P₁ P₂` coincides with Mathlib's reverse partition
refinement order `P₂ ≤ P₁`. -/
theorem extensionalParthood_iff_le {P₁ P₂ : DecisionPartition W} :
    ExtensionalParthood P₁ P₂ ↔ P₂ ≤ P₁ := by
  rw [extensionalParthood_def]
  refine ⟨fun h Y hY ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨w, hwY⟩ := P₂.nonempty_of_mem hY
    obtain ⟨X, hX, hwX⟩ := P₁.mem_iff_exists.mp (Set.mem_univ w)
    obtain ⟨S, hS, rfl⟩ := h X hX
    obtain ⟨Y', hY'S, hwY'⟩ := hwX
    exact ⟨⋃₀ S, hX, (P₂.eq_of_mem_of_mem hY (hS hY'S) hwY hwY') ▸ Set.subset_sUnion_of_mem hY'S⟩
  · refine ⟨{Y ∈ (P₂ : Set (Set W)) | Y ⊆ X}, fun _ hY ↦ hY.1, ?_⟩
    ext w
    refine ⟨fun hwX ↦ ?_, fun ⟨Y, ⟨_, hYX⟩, hwY⟩ ↦ hYX hwY⟩
    obtain ⟨Y, hY, hwY⟩ := P₂.mem_iff_exists.mp (Set.mem_univ w)
    obtain ⟨X', hX', hYX'⟩ := h hY
    exact ⟨Y, ⟨hY, (P₁.eq_of_mem_of_mem hX' hX (hYX' hwY) hwX) ▸ hYX'⟩, hwY⟩

/-- Extensional parthood is reflexive. -/
theorem ExtensionalParthood.refl (P : DecisionPartition W) : ExtensionalParthood P P :=
  extensionalParthood_iff_le.mpr le_rfl

/-- Extensional parthood is transitive. -/
theorem ExtensionalParthood.trans {P₁ P₂ P₃ : DecisionPartition W}
    (h₁ : ExtensionalParthood P₁ P₂) (h₂ : ExtensionalParthood P₂ P₃) :
    ExtensionalParthood P₁ P₃ :=
  extensionalParthood_iff_le.mpr
    ((extensionalParthood_iff_le.mp h₂).trans (extensionalParthood_iff_le.mp h₁))

/-- Extensional parthood is antisymmetric. -/
theorem ExtensionalParthood.antisymm {P₁ P₂ : DecisionPartition W}
    (h₁ : ExtensionalParthood P₁ P₂) (h₂ : ExtensionalParthood P₂ P₁) : P₁ = P₂ :=
  le_antisymm (extensionalParthood_iff_le.mp h₂) (extensionalParthood_iff_le.mp h₁)

/-- Two decision partitions are extensionally equivalent if and only if they are equal. -/
theorem extensionalEquiv_iff_eq {P₁ P₂ : DecisionPartition W} :
    ExtensionalEquiv P₁ P₂ ↔ P₁ = P₂ :=
  ⟨fun h ↦ h.1.antisymm h.2, fun h ↦ h ▸ ⟨.refl _, .refl _⟩⟩

/-- `P₁` is an extensional part of `P₂` if and only if every partial solution to `P₁` is a
partial solution to `P₂`. -/
theorem extensionalParthood_iff_forall_isPartialSolution {P₁ P₂ : DecisionPartition W} :
    ExtensionalParthood P₁ P₂ ↔ ∀ A, IsPartialSolution P₁ A → IsPartialSolution P₂ A := by
  rw [extensionalParthood_iff]
  refine ⟨fun h A ⟨S, hS, hA⟩ ↦ ?_, fun h X hX ↦ h X (IsCompleteSolution.isPartialSolution hX)⟩
  rw [hA]
  exact IsPartialSolution.sUnion fun X hXS ↦ h X (hS hXS)

@[simp]
lemma extensionalParthood_top (P : DecisionPartition W) : ExtensionalParthood ⊤ P :=
  extensionalParthood_iff_le.mpr le_top

lemma extensionalParthood_inf_left (P₁ P₂ : DecisionPartition W) :
    ExtensionalParthood P₁ (P₁ ⊓ P₂) :=
  extensionalParthood_iff_le.mpr inf_le_left

lemma extensionalParthood_inf_right (P₁ P₂ : DecisionPartition W) :
    ExtensionalParthood P₂ (P₁ ⊓ P₂) :=
  extensionalParthood_iff_le.mpr inf_le_right

/-- A binary intersection partition `P₁ ⊓ P₂` is an extensional part of `P` if and only if both
`P₁` and `P₂` are extensional parts of `P`. -/
theorem extensionalParthood_inf_iff {P₁ P₂ P : DecisionPartition W} :
    ExtensionalParthood (P₁ ⊓ P₂) P ↔ ExtensionalParthood P₁ P ∧ ExtensionalParthood P₂ P := by
  simp only [extensionalParthood_iff_le, le_inf_iff]

/-- The subject-matter partition of `A` is an extensional part of `P` if and only if `A` is a
partial solution to `P`. -/
theorem extensionalParthood_propSubjectMatter_iff {A : Set W} {P : DecisionPartition W} :
    ExtensionalParthood (propSubjectMatter A) P ↔ IsPartialSolution P A := by
  refine ⟨fun h ↦ (extensionalParthood_iff_forall_isPartialSolution.mp h) A
    (isPartialSolution_self_propSubjectMatter A), fun hA X hX ↦ ?_⟩
  rcases (mem_propSubjectMatter_iff.mp hX).1 with rfl | rfl
  · exact hA
  · exact hA.compl

/-- Every partial solution to `P₁` is a partial solution to `P₁ ⊓ P₂`. -/
theorem IsPartialSolution.inf_left {P₁ P₂ : DecisionPartition W} {A : Set W}
    (hA : IsPartialSolution P₁ A) : IsPartialSolution (P₁ ⊓ P₂) A :=
  (extensionalParthood_iff_forall_isPartialSolution.mp (extensionalParthood_inf_left P₁ P₂)) A hA

/-- Every partial solution to `P₂` is a partial solution to `P₁ ⊓ P₂`. -/
theorem IsPartialSolution.inf_right {P₁ P₂ : DecisionPartition W} {B : Set W}
    (hB : IsPartialSolution P₂ B) : IsPartialSolution (P₁ ⊓ P₂) B :=
  (extensionalParthood_iff_forall_isPartialSolution.mp (extensionalParthood_inf_right P₁ P₂)) B hB

/-- The union of a partial solution to `P₁` and a partial solution to `P₂` is a partial solution
to `P₁ ⊓ P₂`. -/
theorem IsPartialSolution.union_inf {P₁ P₂ : DecisionPartition W} {A B : Set W}
    (hA : IsPartialSolution P₁ A) (hB : IsPartialSolution P₂ B) :
    IsPartialSolution (P₁ ⊓ P₂) (A ∪ B) :=
  hA.inf_left.union hB.inf_right

/-- The intersection of a partial solution to `P₁` and a partial solution to `P₂` is a partial
solution to `P₁ ⊓ P₂`. -/
theorem IsPartialSolution.inter_inf {P₁ P₂ : DecisionPartition W} {A B : Set W}
    (hA : IsPartialSolution P₁ A) (hB : IsPartialSolution P₂ B) :
    IsPartialSolution (P₁ ⊓ P₂) (A ∩ B) :=
  hA.inf_left.inter hB.inf_right

end ExtensionalParthood

/-! ### Question-sensitive intention -/

section QuestionSensitiveIntention

variable {W : Type*}

/-- Beddor–Goldstein first proposal for question-sensitive intention: `Con ⊆ A` and `A` is a
partial solution to the agent's decision partition `P`. -/
@[expose] def PartitionProposalOneIntends (Con : Set W) (P : DecisionPartition W) (A : Set W) :
    Prop :=
  Con ⊆ A ∧ IsPartialSolution P A

lemma partitionProposalOneIntends_def {Con A : Set W} {P : DecisionPartition W} :
    PartitionProposalOneIntends Con P A ↔ Con ⊆ A ∧ IsPartialSolution P A :=
  Iff.rfl

@[simp, grind =]
lemma partitionProposalOneIntends_iff {Con A : Set W} {P : DecisionPartition W} :
    PartitionProposalOneIntends Con P A ↔ Con ⊆ A ∧ IsPartialSolution P A :=
  Iff.rfl

/-- First-proposal intention is closed under agglomeration (conjunction). -/
theorem PartitionProposalOneIntends.inter {Con A B : Set W} {P : DecisionPartition W}
    (hA : PartitionProposalOneIntends Con P A) (hB : PartitionProposalOneIntends Con P B) :
    PartitionProposalOneIntends Con P (A ∩ B) :=
  ⟨Set.subset_inter hA.1 hB.1, hA.2.inter hB.2⟩

/-- First-proposal intention is consistent whenever the set of conative alternatives `Con` is
nonempty. -/
theorem PartitionProposalOneIntends.not_compl {Con A : Set W} {P : DecisionPartition W}
    (hCon : Con.Nonempty) (hA : PartitionProposalOneIntends Con P A) :
    ¬ PartitionProposalOneIntends Con P Aᶜ := by
  intro hAc
  obtain ⟨w, hw⟩ := hCon
  exact hAc.1 hw (hA.1 hw)

/-- First-proposal intention is closed under full extensional equivalence of propositions. -/
theorem partitionProposalOneIntends_congr_set {Con A B : Set W} {P : DecisionPartition W}
    (hAB : A = B) :
    PartitionProposalOneIntends Con P A ↔ PartitionProposalOneIntends Con P B := by
  subst hAB
  rfl

/-- Subject-matter question-sensitive intention: `Con ⊆ A` and the subject-matter partition `sm`
is an extensional part of the agent's decision partition `P`. -/
@[expose] def QuestionSensitiveIntends (Con : Set W) (P : DecisionPartition W) (A : Set W)
    (sm : DecisionPartition W) : Prop :=
  Con ⊆ A ∧ ExtensionalParthood sm P

lemma questionSensitiveIntends_def {Con A : Set W} {P sm : DecisionPartition W} :
    QuestionSensitiveIntends Con P A sm ↔ Con ⊆ A ∧ ExtensionalParthood sm P :=
  Iff.rfl

@[simp, grind =]
lemma questionSensitiveIntends_iff {Con A : Set W} {P sm : DecisionPartition W} :
    QuestionSensitiveIntends Con P A sm ↔ Con ⊆ A ∧ ExtensionalParthood sm P :=
  Iff.rfl

/-- For an atomic proposition `A` with subject matter `propSubjectMatter A`, subject-matter
question-sensitive intention coincides with first-proposal intention. -/
theorem questionSensitiveIntends_propSubjectMatter_iff {Con A : Set W} {P : DecisionPartition W} :
    QuestionSensitiveIntends Con P A (propSubjectMatter A) ↔
      PartitionProposalOneIntends Con P A := by
  simp only [questionSensitiveIntends_iff, partitionProposalOneIntends_iff,
    extensionalParthood_propSubjectMatter_iff]

/-- Question-sensitive intention is consistent whenever `Con` is nonempty. -/
theorem QuestionSensitiveIntends.not_compl {Con A : Set W} {P sm : DecisionPartition W}
    (hCon : Con.Nonempty) (hA : QuestionSensitiveIntends Con P A sm) :
    ¬ QuestionSensitiveIntends Con P Aᶜ sm := by
  intro hAc
  obtain ⟨w, hw⟩ := hCon
  exact hAc.1 hw (hA.1 hw)

/-- Question-sensitive intention validates agglomeration: intending `A` (with subject matter
`sm₁`) and `B` (with subject matter `sm₂`) entails intending `A ∩ B` (with subject matter
`sm₁ ⊓ sm₂`). -/
theorem QuestionSensitiveIntends.inter {Con A B : Set W} {P sm₁ sm₂ : DecisionPartition W}
    (hA : QuestionSensitiveIntends Con P A sm₁) (hB : QuestionSensitiveIntends Con P B sm₂) :
    QuestionSensitiveIntends Con P (A ∩ B) (sm₁ ⊓ sm₂) :=
  ⟨Set.subset_inter hA.1 hB.1, extensionalParthood_inf_iff.mpr ⟨hA.2, hB.2⟩⟩

/-- Question-sensitive intention fails unrestricted closure under entailment: there is a finite
model with nonempty `Con`, `Con ⊆ A ⊆ B`, where `A` is intended with respect to
`propSubjectMatter A`, yet `B` is not intended with respect to `propSubjectMatter B`. -/
theorem exists_questionSensitiveIntends_not_closed_under_entailment :
    ∃ (Con A B : Set (Fin 3)) (P : DecisionPartition (Fin 3)),
      Con.Nonempty ∧ Con ⊆ A ∧ A ⊆ B ∧
      QuestionSensitiveIntends Con P A (propSubjectMatter A) ∧
      ¬ QuestionSensitiveIntends Con P B (propSubjectMatter B) := by
  refine ⟨{(0 : Fin 3)}, {(0 : Fin 3)}, {(0 : Fin 3), (1 : Fin 3)},
    propSubjectMatter {(0 : Fin 3)}, ⟨0, Set.mem_singleton 0⟩, subset_rfl,
    Set.singleton_subset_iff.mpr (by simp), ⟨subset_rfl, ExtensionalParthood.refl _⟩, fun hB ↦ ?_⟩
  have hps : IsPartialSolution (propSubjectMatter {(0 : Fin 3)}) {(0 : Fin 3), (1 : Fin 3)} :=
    extensionalParthood_propSubjectMatter_iff.mp hB.2
  have hcell : ({(0 : Fin 3)} : Set (Fin 3))ᶜ ∈ propSubjectMatter {(0 : Fin 3)} := by
    rw [mem_propSubjectMatter_iff]
    refine ⟨Or.inr rfl, fun hempty ↦ ?_⟩
    have h1 : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := by decide
    rw [hempty] at h1
    exact h1
  have hsub := (isPartialSolution_iff_forall_mem.mp hps) _ hcell ⟨1, by decide, by simp⟩
  have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) := hsub (by decide)
  simp at h2

/-- Extensionally identical atomic propositions have the same subject-matter partition. -/
theorem propSubjectMatter_eq_of_eq {A B : Set W} (hAB : A = B) :
    propSubjectMatter A = propSubjectMatter B :=
  congrArg propSubjectMatter hAB

/-- Under question-sensitive intention, extensionally identical atomic propositions are intended
in exactly the same contexts. -/
theorem questionSensitiveIntends_propSubjectMatter_congr {Con A B : Set W}
    {P : DecisionPartition W} (hAB : A = B) :
    QuestionSensitiveIntends Con P A (propSubjectMatter A) ↔
      QuestionSensitiveIntends Con P B (propSubjectMatter B) := by
  subst hAB
  rfl

end QuestionSensitiveIntention

/-! ### Finite indexed subject matters -/

section FinsetSubjectMatter

variable {W : Type*}

/-- The finite meet of an indexed family of decision partitions over a `Finset`, modeling the
subject matter of a finite Boolean combination of propositions. -/
@[expose] def finsetSubjectMatter {α : Type*} (s : Finset α) (f : α → DecisionPartition W) :
    DecisionPartition W :=
  s.inf f

lemma finsetSubjectMatter_def {α : Type*} (s : Finset α) (f : α → DecisionPartition W) :
    finsetSubjectMatter s f = s.inf f :=
  rfl

@[simp]
lemma finsetSubjectMatter_empty {α : Type*} (f : α → DecisionPartition W) :
    finsetSubjectMatter ∅ f = ⊤ :=
  Finset.inf_empty

@[simp]
lemma finsetSubjectMatter_singleton {α : Type*} (a : α) (f : α → DecisionPartition W) :
    finsetSubjectMatter {a} f = f a :=
  Finset.inf_singleton

@[simp]
lemma finsetSubjectMatter_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → DecisionPartition W) :
    finsetSubjectMatter (insert a s) f = f a ⊓ finsetSubjectMatter s f :=
  Finset.inf_insert

/-- A finite meet of decision partitions is an extensional part of `P` if and only if every member
partition in the index set is an extensional part of `P`. -/
theorem extensionalParthood_finsetSubjectMatter_iff {α : Type*} {s : Finset α}
    {f : α → DecisionPartition W} {P : DecisionPartition W} :
    ExtensionalParthood (finsetSubjectMatter s f) P ↔
      ∀ a ∈ s, ExtensionalParthood (f a) P := by
  simp only [finsetSubjectMatter_def, extensionalParthood_iff_le, Finset.le_inf_iff]

/-- Every member partition indexed by `a ∈ s` is an extensional part of `finsetSubjectMatter s f`.
-/
lemma extensionalParthood_finsetSubjectMatter_of_mem {α : Type*} {s : Finset α}
    (f : α → DecisionPartition W) {a : α} (ha : a ∈ s) :
    ExtensionalParthood (f a) (finsetSubjectMatter s f) :=
  extensionalParthood_finsetSubjectMatter_iff.mp (ExtensionalParthood.refl _) a ha

/-- For a finite pairwise disjoint family of propositions `E : α → Set W`, the finite meet of
their subject-matter partitions has cells `(Set.range E ∪ {(⋃ a, E a)ᶜ}) \ {∅}`. -/
theorem coe_finsetSubjectMatter_propSubjectMatter_of_pairwiseDisjoint {α : Type*} [Fintype α]
    {E : α → Set W} (hE : Pairwise (Disjoint on E)) :
    ((finsetSubjectMatter (Finset.univ : Finset α) (fun a ↦ propSubjectMatter (E a)) :
        DecisionPartition W) : Set (Set W)) =
      (Set.range E ∪ {(⋃ a, E a)ᶜ}) \ {∅} := by
  let P₀ : DecisionPartition W := Partition.removeBot (Set.range E ∪ {(⋃ a, E a)ᶜ})
    (by
      rw [sSupIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      rcases hX with ⟨a, rfl⟩ | hX
      · rcases hY with ⟨b, rfl⟩ | hY
        · exact hE (fun hab ↦ hXY (congrArg E hab))
        · rw [Set.mem_singleton_iff] at hY; subst hY
          exact disjoint_compl_right.mono_left (Set.subset_iUnion E a)
      · rw [Set.mem_singleton_iff] at hX; subst hX
        rcases hY with ⟨b, rfl⟩ | hY
        · exact disjoint_compl_left.mono_right (Set.subset_iUnion E b)
        · rw [Set.mem_singleton_iff] at hY; subst hY
          exact (hXY rfl).elim)
    (by
      rw [sSup_union, sSup_singleton, Set.sSup_eq_sUnion, Set.sUnion_range]
      exact Set.union_compl_self _)
  have hEq :
      finsetSubjectMatter (Finset.univ : Finset α) (fun a ↦ propSubjectMatter (E a)) = P₀ := by
    apply ExtensionalParthood.antisymm
    · rw [extensionalParthood_finsetSubjectMatter_iff]
      intro a _
      rw [extensionalParthood_propSubjectMatter_iff]
      by_cases hEa : E a = ∅
      · rw [hEa]; exact isPartialSolution_empty _
      · exact IsCompleteSolution.isPartialSolution
          (isCompleteSolution_iff.mpr ⟨Or.inl ⟨a, rfl⟩, hEa⟩)
    · intro X hX
      have hmem (a : α) : IsPartialSolution
          (finsetSubjectMatter (Finset.univ : Finset α) (fun b ↦ propSubjectMatter (E b)))
          (E a) :=
        (extensionalParthood_iff_forall_isPartialSolution.mp
          (extensionalParthood_finsetSubjectMatter_of_mem (fun b ↦ propSubjectMatter (E b))
            (Finset.mem_univ a))) (E a) (isPartialSolution_self_propSubjectMatter (E a))
      rcases hX.1 with ⟨a, rfl⟩ | hXc
      · exact hmem a
      · rw [Set.mem_singleton_iff] at hXc; subst hXc
        exact (IsPartialSolution.iUnion hmem).compl
  rw [hEq]
  rfl

end FinsetSubjectMatter

end Papers.arxiv_2511_22371
