module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C.
   Sharma, "SC*-Normal spaces and some functions", arXiv:2505.06562v1,
   https://arxiv.org/abs/2505.06562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import Mathlib.Topology.WithTopology

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Preliminaries and Generalized $SC^*$-Closed Sets

This module formalizes Section 1 ("Preliminaries and Notations") of Tomar, Zulfeqarr, and Sharma
("SC*-Normal spaces and some functions", arXiv:2505.06562v1), reusing regular open and regular
closed sets (`TopologicalSpace.IsRegularOpen`, `TopologicalSpace.IsRegularClosed`) from
`PaperLib.Topology.GeneralizedOpen.DeltaOpen`:

1. **Semi-open, semi-closed, and $c^*$-open / $c^*$-closed sets**: `IsSemiOpen`, `IsSemiClosed`,
   `semiClosure`, `semiInterior`, `IsCStarOpen`, `IsCStarClosed`, `cStarClosure`, and
   `cStarInterior`, together with complement dualities, monotonicity, and the characterizations
   `isSemiClosed_iff_interior_closure_subset` and `isCStarOpen_iff_isSemiClosed_and_isSemiOpen`.
2. **$SC^*$-closed and $SC^*$-open sets**: `IsSCStarClosed`, `IsSCStarOpen`, `scStarClosure`, and
   `scStarInterior`, together with the structural theorem `isSCStarClosed_all` showing that every
   subset of every topological space is $SC^*$-closed (because every $c^*$-open subset satisfies
   $\mathrm{int}(\overline{U}) \subseteq U$ and is therefore semi-closed), so every subset is
   also $SC^*$-open and satisfies $SC^*\text{-}\mathrm{cl}(A) = A = SC^*\text{-}\mathrm{int}(A)$.
3. **Generalized closed variants and hierarchy**: `IsGClosed`, `IsGOpen`, `IsGSCStarClosed`,
   `IsGSCStarOpen`, `IsSCStarGClosed`, `IsSCStarGOpen`, the implications in Remark 1.4 among
   closed, $SC^*$-closed, $SC^*g$-closed, $gSC^*$-closed, and $g$-closed sets (`closed` implies
   both $SC^*$-closed and $g$-closed, and $SC^*$-closed, $SC^*g$-closed, and $gSC^*$-closed
   coincide), and counterexamples confirming that $SC^*\text{-closed} \implies g\text{-closed}$
   fails on Euclidean $\mathbb{R}$ and on the first four-point finite topology.
4. **Finite four-point examples**: `ex15Topology` and `ex16Topology` on `Fin 4` (with `0 = q`,
   `1 = r`, `2 = s`, `3 = t`), certifying the closed, $g$-closed, $SC^*$-closed, $gSC^*$-closed,
   and $SC^*g$-closed subsets.

## Main declarations

- `Papers.arxiv_2505_06562.IsSemiOpen`, `Papers.arxiv_2505_06562.IsSemiClosed`,
  `Papers.arxiv_2505_06562.semiClosure`, `Papers.arxiv_2505_06562.semiInterior`:
  semi-open/semi-closed sets and semi-closure/semi-interior operators.
- `Papers.arxiv_2505_06562.IsCStarOpen`, `Papers.arxiv_2505_06562.IsCStarClosed`,
  `Papers.arxiv_2505_06562.cStarClosure`, `Papers.arxiv_2505_06562.cStarInterior`:
  $c^*$-open/$c^*$-closed sets and $c^*$-closure/$c^*$-interior operators.
- `Papers.arxiv_2505_06562.IsSCStarClosed`, `Papers.arxiv_2505_06562.IsSCStarOpen`,
  `Papers.arxiv_2505_06562.scStarClosure`, `Papers.arxiv_2505_06562.scStarInterior`,
  `Papers.arxiv_2505_06562.isSCStarClosed_all`, `Papers.arxiv_2505_06562.scStarClosure_eq_self`,
  `Papers.arxiv_2505_06562.scStarInterior_eq_self`: $SC^*$-closed/$SC^*$-open sets and collapse
  of $SC^*$-closure and $SC^*$-interior to the identity.
- `Papers.arxiv_2505_06562.IsGClosed`, `Papers.arxiv_2505_06562.IsGOpen`,
  `Papers.arxiv_2505_06562.IsGSCStarClosed`, `Papers.arxiv_2505_06562.IsGSCStarOpen`,
  `Papers.arxiv_2505_06562.IsSCStarGClosed`, `Papers.arxiv_2505_06562.IsSCStarGOpen`:
  $g$-closed, $gSC^*$-closed, $SC^*g$-closed sets and their open duals.
- `Papers.arxiv_2505_06562.IsClosed.isSCStarClosed`,
  `Papers.arxiv_2505_06562.IsClosed.isGClosed`,
  `Papers.arxiv_2505_06562.isSCStarClosed_iff_isSCStarGClosed`,
  `Papers.arxiv_2505_06562.isSCStarGClosed_iff_isGSCStarClosed`,
  `Papers.arxiv_2505_06562.not_isGClosed_Ioo_zero_one_real`,
  `Papers.arxiv_2505_06562.not_isGClosed_singleton_one_ex15`:
  closure hierarchy implications and separating counterexamples.
- `Papers.arxiv_2505_06562.ex15Topology`, `Papers.arxiv_2505_06562.ex16Topology`:
  explicit four-point finite topological spaces verifying the Section 1 examples.

## Source correspondence

- Definition 1.1: `TopologicalSpace.IsRegularOpen`, `TopologicalSpace.IsRegularClosed`,
  `IsSemiOpen`, `IsSemiClosed`, `semiClosure`, `semiInterior`, `IsCStarOpen`, `IsCStarClosed`,
  `cStarClosure`, `cStarInterior`.
- Definition 1.2: `IsSCStarClosed`, `IsSCStarOpen`, `scStarClosure`, `scStarInterior`.
- Definition 1.3: `IsGClosed`, `IsGOpen`, `IsGSCStarClosed`, `IsGSCStarOpen`, `IsSCStarGClosed`,
  `IsSCStarGOpen`.
- Remark 1.4: `IsClosed.isSCStarClosed`, `isSCStarClosed_iff_isSCStarGClosed`,
  `isSCStarGClosed_iff_isGSCStarClosed`, `IsClosed.isGClosed`, `isSCStarClosed_Ioo_zero_one_real`,
  `not_isGClosed_Ioo_zero_one_real`, `isSCStarClosed_singleton_one_ex15`,
  `not_isGClosed_singleton_one_ex15`.
- Example 1.5: `ex15Topology`, `isClosed_ex15Topology_iff`, `isGClosed_ex15Topology_iff`,
  `forall_isSCStarClosed_ex15`, `forall_isGSCStarClosed_ex15`, `forall_isSCStarGClosed_ex15`.
- Example 1.6: `ex16Topology`, `isClosed_ex16Topology_iff`, `isGClosed_ex16Topology_iff`,
  `forall_isSCStarClosed_ex16`, `forall_isGSCStarClosed_ex16`, `forall_isSCStarGClosed_ex16`.

## Formalization Notes

1. Example 1.5(2) omits the whole space $X$ from the list of $g$-closed subsets of $(X, \tau)$,
   although $X$ is closed and hence $g$-closed (`isGClosed_univ_ex15`,
   `isGClosed_ex15Topology_iff`).
-/

public section

namespace Papers.arxiv_2505_06562

open Set
open TopologicalSpace (IsRegularOpen IsRegularClosed isRegularOpen_empty isRegularOpen_univ
  isRegularClosed_empty isRegularClosed_univ isRegularOpen_compl_iff_isRegularClosed)

private lemma compl_sUnion_pred {X : Type*} {P Q : Set X → Prop}
    (hPQ : ∀ F : Set X, Q F ↔ P Fᶜ) (A : Set X) :
    (⋃₀ {U : Set X | P U ∧ U ⊆ A})ᶜ = ⋂₀ {F : Set X | Q F ∧ Aᶜ ⊆ F} := by
  rw [compl_sUnion]
  congr 1
  ext F
  constructor
  · rintro ⟨U, ⟨hU, hUA⟩, rfl⟩
    exact ⟨(hPQ Uᶜ).mpr (by simpa only [compl_compl] using hU), compl_subset_compl.mpr hUA⟩
  · rintro ⟨hF, hAF⟩
    refine ⟨Fᶜ, ⟨(hPQ F).mp hF, ?_⟩, compl_compl F⟩
    simpa only [compl_compl] using compl_subset_compl.mpr hAF

section SemiOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ of a topological space is **semi-open** if
$A \subseteq \overline{\mathrm{int}(A)}$. -/
@[expose, nolint defsWithUnderscore]
def IsSemiOpen (A : Set X) : Prop :=
  A ⊆ closure (interior A)

/-- Explicit equational unfolding of `IsSemiOpen`. -/
lemma isSemiOpen_def (A : Set X) : IsSemiOpen A = (A ⊆ closure (interior A)) :=
  rfl

/-- Unfolding characterization of `IsSemiOpen`. -/
@[simp, grind =]
lemma isSemiOpen_iff {A : Set X} : IsSemiOpen A ↔ A ⊆ closure (interior A) :=
  Iff.rfl

/-- Every open subset of a topological space is semi-open. -/
theorem IsOpen.isSemiOpen {A : Set X} (hA : IsOpen A) : IsSemiOpen A := by
  rw [isSemiOpen_iff, hA.interior_eq]
  exact subset_closure

/-- Every regular open subset of a topological space is semi-open. -/
theorem isSemiOpen_of_isRegularOpen {A : Set X} (hA : IsRegularOpen A) : IsSemiOpen A :=
  IsOpen.isSemiOpen hA.isOpen

/-- The empty subset of a topological space is semi-open. -/
theorem isSemiOpen_empty : IsSemiOpen (∅ : Set X) :=
  IsOpen.isSemiOpen isOpen_empty

/-- The whole space `Set.univ` is semi-open. -/
theorem isSemiOpen_univ : IsSemiOpen (Set.univ : Set X) :=
  IsOpen.isSemiOpen isOpen_univ

/-- An arbitrary union of semi-open subsets is semi-open. -/
theorem IsSemiOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsSemiOpen s) :
    IsSemiOpen (⋃₀ S) :=
  isSemiOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isSemiOpen_iff.mp (hS s hs)).trans
      (closure_mono (interior_mono (subset_sUnion_of_mem hs)))

/-- An indexed union of semi-open subsets is semi-open. -/
theorem IsSemiOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsSemiOpen (s i)) :
    IsSemiOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsSemiOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two semi-open subsets is semi-open. -/
theorem IsSemiOpen.union {A B : Set X} (hA : IsSemiOpen A) (hB : IsSemiOpen B) :
    IsSemiOpen (A ∪ B) := by
  rw [union_eq_iUnion]
  exact IsSemiOpen.iUnion (Bool.forall_bool.2 ⟨hB, hA⟩)

/-- A subset $A \subseteq X$ of a topological space is **semi-closed** if its complement $A^c$ is
semi-open. -/
@[expose, nolint defsWithUnderscore]
def IsSemiClosed (A : Set X) : Prop :=
  IsSemiOpen Aᶜ

/-- Explicit equational unfolding of `IsSemiClosed`. -/
lemma isSemiClosed_def (A : Set X) : IsSemiClosed A = IsSemiOpen Aᶜ :=
  rfl

/-- Unfolding characterization of `IsSemiClosed`. -/
@[simp, grind =]
lemma isSemiClosed_iff {A : Set X} : IsSemiClosed A ↔ IsSemiOpen Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is semi-open if and only if $A$ is semi-closed. -/
theorem isSemiOpen_compl_iff {A : Set X} : IsSemiOpen Aᶜ ↔ IsSemiClosed A :=
  Iff.rfl

/-- A complement $A^c$ is semi-closed if and only if $A$ is semi-open. -/
theorem isSemiClosed_compl_iff {A : Set X} : IsSemiClosed Aᶜ ↔ IsSemiOpen A := by
  rw [isSemiClosed_iff, compl_compl]

/-- A subset $A \subseteq X$ is semi-closed if and only if
$\mathrm{int}(\overline{A}) \subseteq A$. -/
theorem isSemiClosed_iff_interior_closure_subset {A : Set X} :
    IsSemiClosed A ↔ interior (closure A) ⊆ A := by
  rw [isSemiClosed_iff, isSemiOpen_iff, interior_compl, closure_compl, compl_subset_compl]

/-- Every closed subset of a topological space is semi-closed. -/
theorem IsClosed.isSemiClosed {A : Set X} (hA : IsClosed A) : IsSemiClosed A :=
  isSemiClosed_iff.mpr (IsOpen.isSemiOpen hA.isOpen_compl)

/-- Every regular closed subset of a topological space is semi-closed. -/
theorem isSemiClosed_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) :
    IsSemiClosed A :=
  IsClosed.isSemiClosed hA.isClosed

/-- The empty subset of a topological space is semi-closed. -/
theorem isSemiClosed_empty : IsSemiClosed (∅ : Set X) :=
  IsClosed.isSemiClosed isClosed_empty

/-- The whole space `Set.univ` is semi-closed. -/
theorem isSemiClosed_univ : IsSemiClosed (Set.univ : Set X) :=
  IsClosed.isSemiClosed isClosed_univ

/-- An arbitrary intersection of semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsSemiClosed s) :
    IsSemiClosed (⋂₀ S) := by
  rw [isSemiClosed_iff, compl_sInter]
  exact IsSemiOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isSemiClosed_iff.mp (hS s hsS)

/-- An indexed intersection of semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsSemiClosed (s i)) :
    IsSemiClosed (⋂ i, s i) := by
  rw [isSemiClosed_iff, compl_iInter]
  exact IsSemiOpen.iUnion fun i ↦ isSemiClosed_iff.mp (hs i)

/-- The intersection of two semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.inter {A B : Set X} (hA : IsSemiClosed A) (hB : IsSemiClosed B) :
    IsSemiClosed (A ∩ B) := by
  rw [isSemiClosed_iff, compl_inter]
  exact (isSemiClosed_iff.mp hA).union (isSemiClosed_iff.mp hB)

/-- The **semi-closure** $\mathrm{scl}(A)$ of a subset $A \subseteq X$ is the intersection of all
semi-closed subsets of $X$ containing $A$. -/
@[expose, nolint defsWithUnderscore]
def semiClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsSemiClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `semiClosure`. -/
lemma semiClosure_def (A : Set X) :
    semiClosure A = ⋂₀ {F : Set X | IsSemiClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its semi-closure. -/
theorem subset_semiClosure {A : Set X} : A ⊆ semiClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The semi-closure of $A$ is contained in the topological closure $\overline{A}$. -/
theorem semiClosure_subset_closure {A : Set X} : semiClosure A ⊆ closure A :=
  sInter_subset_of_mem ⟨IsClosed.isSemiClosed isClosed_closure, subset_closure⟩

/-- Monotonicity of `semiClosure` with respect to set inclusion. -/
@[mono, gcongr]
theorem semiClosure_mono {A B : Set X} (h : A ⊆ B) : semiClosure A ⊆ semiClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, $\mathrm{scl}(A)$ is semi-closed. -/
theorem isSemiClosed_semiClosure {A : Set X} : IsSemiClosed (semiClosure A) :=
  IsSemiClosed.sInter fun _ hF ↦ hF.1

/-- If $A \subseteq X$ is semi-closed, then $\mathrm{scl}(A) = A$. -/
theorem IsSemiClosed.semiClosure_eq {A : Set X} (hA : IsSemiClosed A) : semiClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_semiClosure

/-- A subset $A \subseteq X$ equals $\mathrm{scl}(A)$ if and only if $A$ is semi-closed. -/
theorem semiClosure_eq_self_iff {A : Set X} : semiClosure A = A ↔ IsSemiClosed A :=
  ⟨fun h ↦ h ▸ isSemiClosed_semiClosure, IsSemiClosed.semiClosure_eq⟩

/-- Idempotence of `semiClosure`. -/
theorem semiClosure_idem {A : Set X} : semiClosure (semiClosure A) = semiClosure A :=
  isSemiClosed_semiClosure.semiClosure_eq

/-- $\mathrm{scl}(A)$ is the smallest semi-closed subset containing $A$. -/
theorem semiClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsSemiClosed F) :
    semiClosure A ⊆ F :=
  (semiClosure_mono hAF).trans hF.semiClosure_eq.subset

/-- The semi-closure of the empty set is empty. -/
@[simp, grind =]
theorem semiClosure_empty : semiClosure (∅ : Set X) = ∅ :=
  isSemiClosed_empty.semiClosure_eq

/-- The semi-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem semiClosure_univ : semiClosure (Set.univ : Set X) = Set.univ :=
  isSemiClosed_univ.semiClosure_eq

/-- The **semi-interior** $s\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the union of
all semi-open subsets of $X$ contained in $A$. -/
@[expose, nolint defsWithUnderscore]
def semiInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsSemiOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `semiInterior`. -/
lemma semiInterior_def (A : Set X) :
    semiInterior A = ⋃₀ {U : Set X | IsSemiOpen U ∧ U ⊆ A} :=
  rfl

/-- The semi-interior $s\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem semiInterior_subset {A : Set X} : semiInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The topological interior $\mathrm{int}(A)$ is contained in $s\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_semiInterior {A : Set X} : interior A ⊆ semiInterior A :=
  subset_sUnion_of_mem ⟨IsOpen.isSemiOpen isOpen_interior, interior_subset⟩

/-- Monotonicity of `semiInterior` with respect to set inclusion. -/
@[mono, gcongr]
theorem semiInterior_mono {A B : Set X} (h : A ⊆ B) : semiInterior A ⊆ semiInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, $s\text{-}\mathrm{int}(A)$ is semi-open. -/
theorem isSemiOpen_semiInterior {A : Set X} : IsSemiOpen (semiInterior A) :=
  IsSemiOpen.sUnion fun _ hU ↦ hU.1

/-- If $A \subseteq X$ is semi-open, then $s\text{-}\mathrm{int}(A) = A$. -/
theorem IsSemiOpen.semiInterior_eq {A : Set X} (hA : IsSemiOpen A) : semiInterior A = A :=
  Subset.antisymm semiInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- A subset $A \subseteq X$ equals $s\text{-}\mathrm{int}(A)$ if and only if $A$ is semi-open. -/
theorem semiInterior_eq_self_iff {A : Set X} : semiInterior A = A ↔ IsSemiOpen A :=
  ⟨fun h ↦ h ▸ isSemiOpen_semiInterior, IsSemiOpen.semiInterior_eq⟩

/-- Idempotence of `semiInterior`. -/
theorem semiInterior_idem {A : Set X} : semiInterior (semiInterior A) = semiInterior A :=
  isSemiOpen_semiInterior.semiInterior_eq

/-- $s\text{-}\mathrm{int}(A)$ is the largest semi-open subset contained in $A$. -/
theorem semiInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsSemiOpen U) :
    U ⊆ semiInterior A :=
  hU.semiInterior_eq ▸ semiInterior_mono hUA

/-- Complement duality: $(s\text{-}\mathrm{int}(A))^c = \mathrm{scl}(A^c)$. -/
theorem compl_semiInterior {A : Set X} : (semiInterior A)ᶜ = semiClosure Aᶜ := by
  rw [semiInterior_def, semiClosure_def]
  exact compl_sUnion_pred (fun _ ↦ isSemiClosed_iff) A

/-- Complement duality: $(\mathrm{scl}(A))^c = s\text{-}\mathrm{int}(A^c)$. -/
theorem compl_semiClosure {A : Set X} : (semiClosure A)ᶜ = semiInterior Aᶜ := by
  have h := congrArg compl (compl_semiInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $s\text{-}\mathrm{int}(A^c) = (\mathrm{scl}(A))^c$. -/
theorem semiInterior_compl {A : Set X} : semiInterior Aᶜ = (semiClosure A)ᶜ :=
  compl_semiClosure.symm

/-- Complement duality: $\mathrm{scl}(A^c) = (s\text{-}\mathrm{int}(A))^c$. -/
theorem semiClosure_compl {A : Set X} : semiClosure Aᶜ = (semiInterior A)ᶜ :=
  compl_semiInterior.symm

/-- The semi-interior of the empty set is empty. -/
@[simp, grind =]
theorem semiInterior_empty : semiInterior (∅ : Set X) = ∅ :=
  isSemiOpen_empty.semiInterior_eq

/-- The semi-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem semiInterior_univ : semiInterior (Set.univ : Set X) = Set.univ :=
  isSemiOpen_univ.semiInterior_eq

end SemiOpen

section CStarOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ of a topological space is **$c^*$-open** if
$\mathrm{int}(\overline{A}) \subseteq A \subseteq \overline{\mathrm{int}(A)}$. -/
@[expose, nolint defsWithUnderscore]
def IsCStarOpen (A : Set X) : Prop :=
  interior (closure A) ⊆ A ∧ A ⊆ closure (interior A)

/-- Explicit equational unfolding of `IsCStarOpen`. -/
lemma isCStarOpen_def (A : Set X) :
    IsCStarOpen A = (interior (closure A) ⊆ A ∧ A ⊆ closure (interior A)) :=
  rfl

/-- Unfolding characterization of `IsCStarOpen`. -/
@[simp, grind =]
lemma isCStarOpen_iff {A : Set X} :
    IsCStarOpen A ↔ interior (closure A) ⊆ A ∧ A ⊆ closure (interior A) :=
  Iff.rfl

/-- A subset $A \subseteq X$ is $c^*$-open if and only if it is both semi-closed and
semi-open. -/
theorem isCStarOpen_iff_isSemiClosed_and_isSemiOpen {A : Set X} :
    IsCStarOpen A ↔ IsSemiClosed A ∧ IsSemiOpen A := by
  rw [isCStarOpen_iff, isSemiClosed_iff_interior_closure_subset, isSemiOpen_iff]

/-- Every $c^*$-open subset of a topological space is semi-closed. -/
theorem IsCStarOpen.isSemiClosed {A : Set X} (hA : IsCStarOpen A) : IsSemiClosed A :=
  (isCStarOpen_iff_isSemiClosed_and_isSemiOpen.mp hA).1

/-- Every $c^*$-open subset of a topological space is semi-open. -/
theorem IsCStarOpen.isSemiOpen {A : Set X} (hA : IsCStarOpen A) : IsSemiOpen A :=
  (isCStarOpen_iff_isSemiClosed_and_isSemiOpen.mp hA).2

/-- Every regular open subset of a topological space is $c^*$-open. -/
theorem isCStarOpen_of_isRegularOpen {A : Set X} (hA : IsRegularOpen A) : IsCStarOpen A :=
  isCStarOpen_iff_isSemiClosed_and_isSemiOpen.mpr
    ⟨isSemiClosed_iff_interior_closure_subset.mpr hA.interior_closure.subset,
      isSemiOpen_of_isRegularOpen hA⟩

/-- Every clopen subset of a topological space is $c^*$-open. -/
theorem isCStarOpen_of_isClopen {A : Set X} (hA : IsClopen A) : IsCStarOpen A :=
  isCStarOpen_of_isRegularOpen hA.isRegularOpen

/-- The empty subset of a topological space is $c^*$-open. -/
theorem isCStarOpen_empty : IsCStarOpen (∅ : Set X) :=
  isCStarOpen_of_isRegularOpen isRegularOpen_empty

/-- The whole space `Set.univ` is $c^*$-open. -/
theorem isCStarOpen_univ : IsCStarOpen (Set.univ : Set X) :=
  isCStarOpen_of_isRegularOpen isRegularOpen_univ

/-- A subset $A \subseteq X$ of a topological space is **$c^*$-closed** if its complement $A^c$ is
$c^*$-open. -/
@[expose, nolint defsWithUnderscore]
def IsCStarClosed (A : Set X) : Prop :=
  IsCStarOpen Aᶜ

/-- Explicit equational unfolding of `IsCStarClosed`. -/
lemma isCStarClosed_def (A : Set X) : IsCStarClosed A = IsCStarOpen Aᶜ :=
  rfl

/-- Unfolding characterization of `IsCStarClosed`. -/
@[simp, grind =]
lemma isCStarClosed_iff {A : Set X} : IsCStarClosed A ↔ IsCStarOpen Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is $c^*$-open if and only if $A$ is $c^*$-closed. -/
theorem isCStarOpen_compl_iff {A : Set X} : IsCStarOpen Aᶜ ↔ IsCStarClosed A :=
  Iff.rfl

/-- A complement $A^c$ is $c^*$-closed if and only if $A$ is $c^*$-open. -/
theorem isCStarClosed_compl_iff {A : Set X} : IsCStarClosed Aᶜ ↔ IsCStarOpen A := by
  rw [isCStarClosed_iff, compl_compl]

/-- A subset $A \subseteq X$ is $c^*$-closed if and only if it is $c^*$-open. -/
theorem isCStarClosed_iff_isCStarOpen {A : Set X} : IsCStarClosed A ↔ IsCStarOpen A := by
  rw [isCStarClosed_iff, isCStarOpen_iff_isSemiClosed_and_isSemiOpen,
    isCStarOpen_iff_isSemiClosed_and_isSemiOpen, isSemiClosed_compl_iff,
    isSemiOpen_compl_iff, and_comm]

/-- Every $c^*$-closed subset of a topological space is semi-closed. -/
theorem IsCStarClosed.isSemiClosed {A : Set X} (hA : IsCStarClosed A) : IsSemiClosed A :=
  (isCStarClosed_iff_isCStarOpen.mp hA).isSemiClosed

/-- Every $c^*$-closed subset of a topological space is semi-open. -/
theorem IsCStarClosed.isSemiOpen {A : Set X} (hA : IsCStarClosed A) : IsSemiOpen A :=
  (isCStarClosed_iff_isCStarOpen.mp hA).isSemiOpen

/-- Every regular closed subset of a topological space is $c^*$-closed. -/
theorem isCStarClosed_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) :
    IsCStarClosed A :=
  isCStarClosed_iff.mpr
    (isCStarOpen_of_isRegularOpen (isRegularOpen_compl_iff_isRegularClosed.mpr hA))

/-- The empty subset of a topological space is $c^*$-closed. -/
theorem isCStarClosed_empty : IsCStarClosed (∅ : Set X) :=
  isCStarClosed_of_isRegularClosed isRegularClosed_empty

/-- The whole space `Set.univ` is $c^*$-closed. -/
theorem isCStarClosed_univ : IsCStarClosed (Set.univ : Set X) :=
  isCStarClosed_of_isRegularClosed isRegularClosed_univ

/-- The **$c^*$-closure** $c^*\text{-}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all $c^*$-closed subsets of $X$ containing $A$. -/
@[expose, nolint defsWithUnderscore]
def cStarClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsCStarClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `cStarClosure`. -/
lemma cStarClosure_def (A : Set X) :
    cStarClosure A = ⋂₀ {F : Set X | IsCStarClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $c^*$-closure. -/
theorem subset_cStarClosure {A : Set X} : A ⊆ cStarClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The semi-closure of $A$ is contained in its $c^*$-closure. -/
theorem semiClosure_subset_cStarClosure {A : Set X} : semiClosure A ⊆ cStarClosure A :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isSemiClosed, hF.2⟩

/-- Monotonicity of `cStarClosure` with respect to set inclusion. -/
@[mono, gcongr]
theorem cStarClosure_mono {A B : Set X} (h : A ⊆ B) : cStarClosure A ⊆ cStarClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- If $A \subseteq X$ is $c^*$-closed, then $c^*\text{-}\mathrm{cl}(A) = A$. -/
theorem IsCStarClosed.cStarClosure_eq {A : Set X} (hA : IsCStarClosed A) : cStarClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_cStarClosure

/-- If $F$ is $c^*$-closed and $A \subseteq F$, then $c^*\text{-}\mathrm{cl}(A) \subseteq F$. -/
theorem cStarClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsCStarClosed F) :
    cStarClosure A ⊆ F :=
  (cStarClosure_mono hAF).trans hF.cStarClosure_eq.subset

/-- The $c^*$-closure of the empty set is empty. -/
@[simp, grind =]
theorem cStarClosure_empty : cStarClosure (∅ : Set X) = ∅ :=
  isCStarClosed_empty.cStarClosure_eq

/-- The $c^*$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem cStarClosure_univ : cStarClosure (Set.univ : Set X) = Set.univ :=
  isCStarClosed_univ.cStarClosure_eq

/-- The **$c^*$-interior** $c^*\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the union
of all $c^*$-open subsets of $X$ contained in $A$. -/
@[expose, nolint defsWithUnderscore]
def cStarInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsCStarOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `cStarInterior`. -/
lemma cStarInterior_def (A : Set X) :
    cStarInterior A = ⋃₀ {U : Set X | IsCStarOpen U ∧ U ⊆ A} :=
  rfl

/-- The $c^*$-interior $c^*\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem cStarInterior_subset {A : Set X} : cStarInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The $c^*$-interior of $A$ is contained in its semi-interior. -/
theorem cStarInterior_subset_semiInterior {A : Set X} : cStarInterior A ⊆ semiInterior A :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isSemiOpen, hU.2⟩

/-- Monotonicity of `cStarInterior` with respect to set inclusion. -/
@[mono, gcongr]
theorem cStarInterior_mono {A B : Set X} (h : A ⊆ B) : cStarInterior A ⊆ cStarInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- If $A \subseteq X$ is $c^*$-open, then $c^*\text{-}\mathrm{int}(A) = A$. -/
theorem IsCStarOpen.cStarInterior_eq {A : Set X} (hA : IsCStarOpen A) : cStarInterior A = A :=
  Subset.antisymm cStarInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- If $U$ is $c^*$-open and $U \subseteq A$, then $U \subseteq c^*\text{-}\mathrm{int}(A)$. -/
theorem cStarInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsCStarOpen U) :
    U ⊆ cStarInterior A :=
  hU.cStarInterior_eq ▸ cStarInterior_mono hUA

/-- Complement duality: $(c^*\text{-}\mathrm{int}(A))^c = c^*\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_cStarInterior {A : Set X} : (cStarInterior A)ᶜ = cStarClosure Aᶜ := by
  rw [cStarInterior_def, cStarClosure_def]
  exact compl_sUnion_pred (fun _ ↦ isCStarClosed_iff) A

/-- Complement duality: $(c^*\text{-}\mathrm{cl}(A))^c = c^*\text{-}\mathrm{int}(A^c)$. -/
theorem compl_cStarClosure {A : Set X} : (cStarClosure A)ᶜ = cStarInterior Aᶜ := by
  have h := congrArg compl (compl_cStarInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $c^*\text{-}\mathrm{int}(A^c) = (c^*\text{-}\mathrm{cl}(A))^c$. -/
theorem cStarInterior_compl {A : Set X} : cStarInterior Aᶜ = (cStarClosure A)ᶜ :=
  compl_cStarClosure.symm

/-- Complement duality: $c^*\text{-}\mathrm{cl}(A^c) = (c^*\text{-}\mathrm{int}(A))^c$. -/
theorem cStarClosure_compl {A : Set X} : cStarClosure Aᶜ = (cStarInterior A)ᶜ :=
  compl_cStarInterior.symm

/-- The $c^*$-interior of the empty set is empty. -/
@[simp, grind =]
theorem cStarInterior_empty : cStarInterior (∅ : Set X) = ∅ :=
  isCStarOpen_empty.cStarInterior_eq

/-- The $c^*$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem cStarInterior_univ : cStarInterior (Set.univ : Set X) = Set.univ :=
  isCStarOpen_univ.cStarInterior_eq

end CStarOpen

section SCStar

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ of a topological space is **$SC^*$-closed** if
$\mathrm{scl}(A) \subseteq U$ whenever $A \subseteq U$ and $U$ is $c^*$-open in $X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsCStarOpen U → A ⊆ U → semiClosure A ⊆ U

/-- Explicit equational unfolding of `IsSCStarClosed`. -/
lemma isSCStarClosed_def (A : Set X) :
    IsSCStarClosed A = (∀ U : Set X, IsCStarOpen U → A ⊆ U → semiClosure A ⊆ U) :=
  rfl

/-- Unfolding characterization of `IsSCStarClosed`. -/
@[simp, grind =]
lemma isSCStarClosed_iff {A : Set X} :
    IsSCStarClosed A ↔ ∀ U : Set X, IsCStarOpen U → A ⊆ U → semiClosure A ⊆ U :=
  Iff.rfl

/-- Every subset of every topological space is $SC^*$-closed, because every $c^*$-open superset
$U \supseteq A$ is semi-closed and hence contains $\mathrm{scl}(A)$. -/
theorem isSCStarClosed_all (A : Set X) : IsSCStarClosed A :=
  fun _ hU hAU ↦ semiClosure_minimal hAU hU.isSemiClosed

/-- A subset $A \subseteq X$ of a topological space is **$SC^*$-open** if its complement $A^c$ is
$SC^*$-closed. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarOpen (A : Set X) : Prop :=
  IsSCStarClosed Aᶜ

/-- Explicit equational unfolding of `IsSCStarOpen`. -/
lemma isSCStarOpen_def (A : Set X) : IsSCStarOpen A = IsSCStarClosed Aᶜ :=
  rfl

/-- Unfolding characterization of `IsSCStarOpen`. -/
@[simp, grind =]
lemma isSCStarOpen_iff {A : Set X} : IsSCStarOpen A ↔ IsSCStarClosed Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is $SC^*$-closed if and only if $A$ is $SC^*$-open. -/
theorem isSCStarClosed_compl_iff {A : Set X} : IsSCStarClosed Aᶜ ↔ IsSCStarOpen A :=
  Iff.rfl

/-- A complement $A^c$ is $SC^*$-open if and only if $A$ is $SC^*$-closed. -/
theorem isSCStarOpen_compl_iff {A : Set X} : IsSCStarOpen Aᶜ ↔ IsSCStarClosed A := by
  rw [isSCStarOpen_iff, compl_compl]

/-- Every subset of every topological space is $SC^*$-open. -/
theorem isSCStarOpen_all (A : Set X) : IsSCStarOpen A :=
  isSCStarClosed_all Aᶜ

/-- The **$SC^*$-closure** $SC^*\text{-}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all $SC^*$-closed subsets of $X$ containing $A$. -/
@[expose, nolint defsWithUnderscore]
def scStarClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsSCStarClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `scStarClosure`. -/
lemma scStarClosure_def (A : Set X) :
    scStarClosure A = ⋂₀ {F : Set X | IsSCStarClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $SC^*$-closure. -/
theorem subset_scStarClosure {A : Set X} : A ⊆ scStarClosure A :=
  subset_sInter fun _ ↦ And.right

/-- Monotonicity of `scStarClosure` with respect to set inclusion. -/
@[mono, gcongr]
theorem scStarClosure_mono {A B : Set X} (h : A ⊆ B) : scStarClosure A ⊆ scStarClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- If $A \subseteq X$ is $SC^*$-closed, then $SC^*\text{-}\mathrm{cl}(A) = A$. -/
theorem IsSCStarClosed.scStarClosure_eq {A : Set X} (hA : IsSCStarClosed A) :
    scStarClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_scStarClosure

/-- In every topological space, $SC^*\text{-}\mathrm{cl}(A) = A$ for every subset
$A \subseteq X$. -/
theorem scStarClosure_eq_self (A : Set X) : scStarClosure A = A :=
  (isSCStarClosed_all A).scStarClosure_eq

/-- For every subset $A \subseteq X$, $SC^*\text{-}\mathrm{cl}(A)$ is $SC^*$-closed. -/
theorem isSCStarClosed_scStarClosure {A : Set X} : IsSCStarClosed (scStarClosure A) :=
  isSCStarClosed_all _

/-- A subset $A \subseteq X$ equals $SC^*\text{-}\mathrm{cl}(A)$ if and only if $A$ is
$SC^*$-closed. -/
theorem scStarClosure_eq_self_iff {A : Set X} : scStarClosure A = A ↔ IsSCStarClosed A :=
  ⟨fun h ↦ h ▸ isSCStarClosed_scStarClosure, IsSCStarClosed.scStarClosure_eq⟩

/-- Idempotence of `scStarClosure`. -/
theorem scStarClosure_idem {A : Set X} : scStarClosure (scStarClosure A) = scStarClosure A :=
  isSCStarClosed_scStarClosure.scStarClosure_eq

/-- $SC^*\text{-}\mathrm{cl}(A)$ is the smallest $SC^*$-closed subset containing $A$. -/
theorem scStarClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsSCStarClosed F) :
    scStarClosure A ⊆ F :=
  (scStarClosure_mono hAF).trans hF.scStarClosure_eq.subset

/-- The $SC^*$-closure of $A$ is contained in its topological closure $\overline{A}$. -/
theorem scStarClosure_subset_closure {A : Set X} : scStarClosure A ⊆ closure A :=
  (scStarClosure_eq_self A).subset.trans subset_closure

/-- The $SC^*$-closure of the empty set is empty. -/
@[simp, grind =]
theorem scStarClosure_empty : scStarClosure (∅ : Set X) = ∅ :=
  scStarClosure_eq_self ∅

/-- The $SC^*$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem scStarClosure_univ : scStarClosure (Set.univ : Set X) = Set.univ :=
  scStarClosure_eq_self Set.univ

/-- The **$SC^*$-interior** $SC^*\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the
union of all $SC^*$-open subsets of $X$ contained in $A$. -/
@[expose, nolint defsWithUnderscore]
def scStarInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsSCStarOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `scStarInterior`. -/
lemma scStarInterior_def (A : Set X) :
    scStarInterior A = ⋃₀ {U : Set X | IsSCStarOpen U ∧ U ⊆ A} :=
  rfl

/-- The $SC^*$-interior $SC^*\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem scStarInterior_subset {A : Set X} : scStarInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- Monotonicity of `scStarInterior` with respect to set inclusion. -/
@[mono, gcongr]
theorem scStarInterior_mono {A B : Set X} (h : A ⊆ B) : scStarInterior A ⊆ scStarInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- If $A \subseteq X$ is $SC^*$-open, then $SC^*\text{-}\mathrm{int}(A) = A$. -/
theorem IsSCStarOpen.scStarInterior_eq {A : Set X} (hA : IsSCStarOpen A) : scStarInterior A = A :=
  Subset.antisymm scStarInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- In every topological space, $SC^*\text{-}\mathrm{int}(A) = A$ for every subset
$A \subseteq X$. -/
theorem scStarInterior_eq_self (A : Set X) : scStarInterior A = A :=
  (isSCStarOpen_all A).scStarInterior_eq

/-- For every subset $A \subseteq X$, $SC^*\text{-}\mathrm{int}(A)$ is $SC^*$-open. -/
theorem isSCStarOpen_scStarInterior {A : Set X} : IsSCStarOpen (scStarInterior A) :=
  isSCStarOpen_all _

/-- A subset $A \subseteq X$ equals $SC^*\text{-}\mathrm{int}(A)$ if and only if $A$ is
$SC^*$-open. -/
theorem scStarInterior_eq_self_iff {A : Set X} : scStarInterior A = A ↔ IsSCStarOpen A :=
  ⟨fun h ↦ h ▸ isSCStarOpen_scStarInterior, IsSCStarOpen.scStarInterior_eq⟩

/-- Idempotence of `scStarInterior`. -/
theorem scStarInterior_idem {A : Set X} :
    scStarInterior (scStarInterior A) = scStarInterior A :=
  isSCStarOpen_scStarInterior.scStarInterior_eq

/-- $SC^*\text{-}\mathrm{int}(A)$ is the largest $SC^*$-open subset contained in $A$. -/
theorem scStarInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsSCStarOpen U) :
    U ⊆ scStarInterior A :=
  hU.scStarInterior_eq ▸ scStarInterior_mono hUA

/-- The topological interior $\mathrm{int}(A)$ is contained in $SC^*\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_scStarInterior {A : Set X} : interior A ⊆ scStarInterior A :=
  interior_subset.trans (scStarInterior_eq_self A).symm.subset

/-- Complement duality: $(SC^*\text{-}\mathrm{int}(A))^c = SC^*\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_scStarInterior {A : Set X} : (scStarInterior A)ᶜ = scStarClosure Aᶜ := by
  rw [scStarInterior_def, scStarClosure_def]
  exact compl_sUnion_pred (fun _ ↦ isSCStarOpen_compl_iff.symm) A

/-- Complement duality: $(SC^*\text{-}\mathrm{cl}(A))^c = SC^*\text{-}\mathrm{int}(A^c)$. -/
theorem compl_scStarClosure {A : Set X} : (scStarClosure A)ᶜ = scStarInterior Aᶜ := by
  have h := congrArg compl (compl_scStarInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $SC^*\text{-}\mathrm{int}(A^c) = (SC^*\text{-}\mathrm{cl}(A))^c$. -/
theorem scStarInterior_compl {A : Set X} : scStarInterior Aᶜ = (scStarClosure A)ᶜ :=
  compl_scStarClosure.symm

/-- Complement duality: $SC^*\text{-}\mathrm{cl}(A^c) = (SC^*\text{-}\mathrm{int}(A))^c$. -/
theorem scStarClosure_compl {A : Set X} : scStarClosure Aᶜ = (scStarInterior A)ᶜ :=
  compl_scStarInterior.symm

/-- The $SC^*$-interior of the empty set is empty. -/
@[simp, grind =]
theorem scStarInterior_empty : scStarInterior (∅ : Set X) = ∅ :=
  scStarInterior_eq_self ∅

/-- The $SC^*$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem scStarInterior_univ : scStarInterior (Set.univ : Set X) = Set.univ :=
  scStarInterior_eq_self Set.univ

end SCStar

section GeneralizedClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ of a topological space is **$g$-closed** if
$\overline{A} \subseteq U$ whenever $A \subseteq U$ and $U$ is open in $X$. -/
@[expose, nolint defsWithUnderscore]
def IsGClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → closure A ⊆ U

/-- Explicit equational unfolding of `IsGClosed`. -/
lemma isGClosed_def (A : Set X) :
    IsGClosed A = (∀ U : Set X, IsOpen U → A ⊆ U → closure A ⊆ U) :=
  rfl

/-- Unfolding characterization of `IsGClosed`. -/
@[simp, grind =]
lemma isGClosed_iff {A : Set X} :
    IsGClosed A ↔ ∀ U : Set X, IsOpen U → A ⊆ U → closure A ⊆ U :=
  Iff.rfl

/-- A subset $A \subseteq X$ of a topological space is **$g$-open** if its complement $A^c$ is
$g$-closed. -/
@[expose, nolint defsWithUnderscore]
def IsGOpen (A : Set X) : Prop :=
  IsGClosed Aᶜ

/-- Explicit equational unfolding of `IsGOpen`. -/
lemma isGOpen_def (A : Set X) : IsGOpen A = IsGClosed Aᶜ :=
  rfl

/-- Unfolding characterization of `IsGOpen`. -/
@[simp, grind =]
lemma isGOpen_iff {A : Set X} : IsGOpen A ↔ IsGClosed Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is $g$-closed if and only if $A$ is $g$-open. -/
theorem isGClosed_compl_iff {A : Set X} : IsGClosed Aᶜ ↔ IsGOpen A :=
  Iff.rfl

/-- A complement $A^c$ is $g$-open if and only if $A$ is $g$-closed. -/
theorem isGOpen_compl_iff {A : Set X} : IsGOpen Aᶜ ↔ IsGClosed A := by
  rw [isGOpen_iff, compl_compl]

/-- A subset $A \subseteq X$ is $g$-open if and only if $F \subseteq \mathrm{int}(A)$ for every
closed subset $F \subseteq A$. -/
theorem isGOpen_iff_subset_interior {A : Set X} :
    IsGOpen A ↔ ∀ F : Set X, IsClosed F → F ⊆ A → F ⊆ interior A := by
  rw [isGOpen_iff, isGClosed_iff]
  refine ⟨fun h F hF hFA ↦ ?_, fun h U hU hAU ↦ ?_⟩
  · have hcl : closure Aᶜ ⊆ Fᶜ := h Fᶜ hF.isOpen_compl (compl_subset_compl.mpr hFA)
    simpa only [closure_compl, compl_subset_compl] using hcl
  · have hint : Uᶜ ⊆ interior A := h Uᶜ hU.isClosed_compl (compl_subset_comm.mp hAU)
    rw [← compl_subset_compl, ← closure_compl] at hint
    simpa only [compl_compl] using hint

/-- A subset $A \subseteq X$ of a topological space is **$gSC^*$-closed** if
$SC^*\text{-}\mathrm{cl}(A) \subseteq U$ whenever $A \subseteq U$ and $U$ is open in $X$. -/
@[expose, nolint defsWithUnderscore]
def IsGSCStarClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → A ⊆ U → scStarClosure A ⊆ U

/-- Explicit equational unfolding of `IsGSCStarClosed`. -/
lemma isGSCStarClosed_def (A : Set X) :
    IsGSCStarClosed A = (∀ U : Set X, IsOpen U → A ⊆ U → scStarClosure A ⊆ U) :=
  rfl

/-- Unfolding characterization of `IsGSCStarClosed`. -/
@[simp, grind =]
lemma isGSCStarClosed_iff {A : Set X} :
    IsGSCStarClosed A ↔ ∀ U : Set X, IsOpen U → A ⊆ U → scStarClosure A ⊆ U :=
  Iff.rfl

/-- A subset $A \subseteq X$ of a topological space is **$gSC^*$-open** if its complement $A^c$ is
$gSC^*$-closed. -/
@[expose, nolint defsWithUnderscore]
def IsGSCStarOpen (A : Set X) : Prop :=
  IsGSCStarClosed Aᶜ

/-- Explicit equational unfolding of `IsGSCStarOpen`. -/
lemma isGSCStarOpen_def (A : Set X) : IsGSCStarOpen A = IsGSCStarClosed Aᶜ :=
  rfl

/-- Unfolding characterization of `IsGSCStarOpen`. -/
@[simp, grind =]
lemma isGSCStarOpen_iff {A : Set X} : IsGSCStarOpen A ↔ IsGSCStarClosed Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is $gSC^*$-closed if and only if $A$ is $gSC^*$-open. -/
theorem isGSCStarClosed_compl_iff {A : Set X} : IsGSCStarClosed Aᶜ ↔ IsGSCStarOpen A :=
  Iff.rfl

/-- A complement $A^c$ is $gSC^*$-open if and only if $A$ is $gSC^*$-closed. -/
theorem isGSCStarOpen_compl_iff {A : Set X} : IsGSCStarOpen Aᶜ ↔ IsGSCStarClosed A := by
  rw [isGSCStarOpen_iff, compl_compl]

/-- A subset $A \subseteq X$ is $gSC^*$-open if and only if
$F \subseteq SC^*\text{-}\mathrm{int}(A)$ for every closed subset $F \subseteq A$. -/
theorem isGSCStarOpen_iff_subset_scStarInterior {A : Set X} :
    IsGSCStarOpen A ↔ ∀ F : Set X, IsClosed F → F ⊆ A → F ⊆ scStarInterior A := by
  rw [isGSCStarOpen_iff, isGSCStarClosed_iff]
  refine ⟨fun h F hF hFA ↦ ?_, fun h U hU hAU ↦ ?_⟩
  · have hcl : scStarClosure Aᶜ ⊆ Fᶜ := h Fᶜ hF.isOpen_compl (compl_subset_compl.mpr hFA)
    simpa only [scStarClosure_compl, compl_subset_compl] using hcl
  · have hint : Uᶜ ⊆ scStarInterior A := h Uᶜ hU.isClosed_compl (compl_subset_comm.mp hAU)
    rw [← compl_subset_compl, ← scStarClosure_compl] at hint
    simpa only [compl_compl] using hint

/-- Every subset of every topological space is $gSC^*$-closed. -/
theorem isGSCStarClosed_all (A : Set X) : IsGSCStarClosed A :=
  fun _ _ hAU ↦ (scStarClosure_eq_self A).subset.trans hAU

/-- Every subset of every topological space is $gSC^*$-open. -/
theorem isGSCStarOpen_all (A : Set X) : IsGSCStarOpen A :=
  isGSCStarClosed_all Aᶜ

/-- A subset $A \subseteq X$ of a topological space is **$SC^*g$-closed** if
$SC^*\text{-}\mathrm{cl}(A) \subseteq U$ whenever $A \subseteq U$ and $U$ is $SC^*$-open in
$X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarGClosed (A : Set X) : Prop :=
  ∀ U : Set X, IsSCStarOpen U → A ⊆ U → scStarClosure A ⊆ U

/-- Explicit equational unfolding of `IsSCStarGClosed`. -/
lemma isSCStarGClosed_def (A : Set X) :
    IsSCStarGClosed A = (∀ U : Set X, IsSCStarOpen U → A ⊆ U → scStarClosure A ⊆ U) :=
  rfl

/-- Unfolding characterization of `IsSCStarGClosed`. -/
@[simp, grind =]
lemma isSCStarGClosed_iff {A : Set X} :
    IsSCStarGClosed A ↔ ∀ U : Set X, IsSCStarOpen U → A ⊆ U → scStarClosure A ⊆ U :=
  Iff.rfl

/-- A subset $A \subseteq X$ of a topological space is **$SC^*g$-open** if its complement $A^c$ is
$SC^*g$-closed. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarGOpen (A : Set X) : Prop :=
  IsSCStarGClosed Aᶜ

/-- Explicit equational unfolding of `IsSCStarGOpen`. -/
lemma isSCStarGOpen_def (A : Set X) : IsSCStarGOpen A = IsSCStarGClosed Aᶜ :=
  rfl

/-- Unfolding characterization of `IsSCStarGOpen`. -/
@[simp, grind =]
lemma isSCStarGOpen_iff {A : Set X} : IsSCStarGOpen A ↔ IsSCStarGClosed Aᶜ :=
  Iff.rfl

/-- A complement $A^c$ is $SC^*g$-closed if and only if $A$ is $SC^*g$-open. -/
theorem isSCStarGClosed_compl_iff {A : Set X} : IsSCStarGClosed Aᶜ ↔ IsSCStarGOpen A :=
  Iff.rfl

/-- A complement $A^c$ is $SC^*g$-open if and only if $A$ is $SC^*g$-closed. -/
theorem isSCStarGOpen_compl_iff {A : Set X} : IsSCStarGOpen Aᶜ ↔ IsSCStarGClosed A := by
  rw [isSCStarGOpen_iff, compl_compl]

/-- Every subset of every topological space is $SC^*g$-closed. -/
theorem isSCStarGClosed_all (A : Set X) : IsSCStarGClosed A :=
  fun _ _ hAU ↦ (scStarClosure_eq_self A).subset.trans hAU

/-- Every subset of every topological space is $SC^*g$-open. -/
theorem isSCStarGOpen_all (A : Set X) : IsSCStarGOpen A :=
  isSCStarGClosed_all Aᶜ

end GeneralizedClosed

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every closed subset of a topological space is $SC^*$-closed. -/
theorem IsClosed.isSCStarClosed {A : Set X} (hA : IsClosed A) : IsSCStarClosed A :=
  fun _ _ hAU ↦ (IsClosed.isSemiClosed hA).semiClosure_eq.subset.trans hAU

/-- Every open subset of a topological space is $SC^*$-open. -/
theorem IsOpen.isSCStarOpen {A : Set X} (hA : IsOpen A) : IsSCStarOpen A :=
  IsClosed.isSCStarClosed hA.isClosed_compl

/-- Every closed subset of a topological space is $g$-closed. -/
theorem IsClosed.isGClosed {A : Set X} (hA : IsClosed A) : IsGClosed A :=
  fun _ _ hAU ↦ hA.closure_eq.subset.trans hAU

/-- Every open subset of a topological space is $g$-open. -/
theorem IsOpen.isGOpen {A : Set X} (hA : IsOpen A) : IsGOpen A :=
  IsClosed.isGClosed hA.isClosed_compl

/-- The empty set is $g$-closed. -/
theorem isGClosed_empty : IsGClosed (∅ : Set X) :=
  IsClosed.isGClosed isClosed_empty

/-- The whole space `Set.univ` is $g$-closed. -/
theorem isGClosed_univ : IsGClosed (Set.univ : Set X) :=
  IsClosed.isGClosed isClosed_univ

/-- Every $SC^*$-closed subset is $SC^*g$-closed. -/
theorem IsSCStarClosed.isSCStarGClosed {A : Set X} (hA : IsSCStarClosed A) :
    IsSCStarGClosed A :=
  fun _ _ hAU ↦ hA.scStarClosure_eq.subset.trans hAU

/-- A subset $A \subseteq X$ is $SC^*$-closed if and only if it is $SC^*g$-closed. -/
theorem isSCStarClosed_iff_isSCStarGClosed {A : Set X} :
    IsSCStarClosed A ↔ IsSCStarGClosed A :=
  ⟨fun h ↦ h.isSCStarGClosed, fun _ ↦ isSCStarClosed_all A⟩

/-- A subset $A \subseteq X$ is $SC^*g$-closed if and only if it is $gSC^*$-closed. -/
theorem isSCStarGClosed_iff_isGSCStarClosed {A : Set X} :
    IsSCStarGClosed A ↔ IsGSCStarClosed A :=
  ⟨fun h _ hU ↦ h _ (IsOpen.isSCStarOpen hU), fun _ ↦ isSCStarGClosed_all A⟩

/-- On Euclidean $\mathbb{R}$, the open unit interval $(0, 1)$ is $SC^*$-closed. -/
theorem isSCStarClosed_Ioo_zero_one_real : IsSCStarClosed (Set.Ioo (0 : ℝ) 1) :=
  isSCStarClosed_all _

/-- On Euclidean $\mathbb{R}$, the open unit interval $(0, 1)$ is not $g$-closed, refuting the
general implication $SC^*\text{-closed} \implies g\text{-closed}$. -/
theorem not_isGClosed_Ioo_zero_one_real : ¬ IsGClosed (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have hsub : closure (Set.Ioo (0 : ℝ) 1) ⊆ Set.Ioo (0 : ℝ) 1 :=
    h (Set.Ioo 0 1) isOpen_Ioo Subset.rfl
  rw [closure_Ioo zero_ne_one] at hsub
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) h0.1

/-- There exists a subset of $\mathbb{R}$ that is $SC^*$-closed without being $g$-closed. -/
theorem exists_isSCStarClosed_not_isGClosed_real :
    ∃ A : Set ℝ, IsSCStarClosed A ∧ ¬ IsGClosed A :=
  ⟨Set.Ioo 0 1, isSCStarClosed_Ioo_zero_one_real, not_isGClosed_Ioo_zero_one_real⟩

end Hierarchy

section Examples

private lemma fin4_preimage_eq_iff {t : TopologicalSpace (Fin 4)}
    {U V : Set (WithTopology (Fin 4) t)} :
    U = V ↔ WithTopology.toTopology t ⁻¹' U = WithTopology.toTopology t ⁻¹' V :=
  (WithTopology.toTopology_surjective t).preimage_injective.eq_iff.symm

private lemma set_compl_eq_iff {α : Type*} {A B : Set α} : Aᶜ = B ↔ A = Bᶜ := by
  rw [← compl_inj_iff, compl_compl]

private lemma preimage_toTopology_singleton {t : TopologicalSpace (Fin 4)} (a : Fin 4) :
    WithTopology.toTopology t ⁻¹' ({WithTopology.toTopology t a} : Set _) = {a} := by
  ext i; simp

private lemma preimage_toTopology_pair {t : TopologicalSpace (Fin 4)} (a b : Fin 4) :
    WithTopology.toTopology t ⁻¹'
      ({WithTopology.toTopology t a, WithTopology.toTopology t b} : Set _) = {a, b} := by
  ext i; simp

private lemma preimage_toTopology_triple {t : TopologicalSpace (Fin 4)} (a b c : Fin 4) :
    WithTopology.toTopology t ⁻¹'
      ({WithTopology.toTopology t a, WithTopology.toTopology t b,
        WithTopology.toTopology t c} : Set _) = {a, b, c} := by
  ext i; simp

private lemma fin4_toTopology_ext {t : TopologicalSpace (Fin 4)}
    {A B : Set (WithTopology (Fin 4) t)}
    (h : ∀ i : Fin 4, WithTopology.toTopology t i ∈ A ↔ WithTopology.toTopology t i ∈ B) :
    A = B := by
  ext x
  obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective t x
  exact h i

private lemma ex15_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {1, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ) ↔
      ((0 : Fin 4) ∈ U → (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U) ∧
      ((1 : Fin 4) ∈ U → (3 : Fin 4) ∈ U) ∧
      ((2 : Fin 4) ∈ U → (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U) ∧
      ((3 : Fin 4) ∈ U → (1 : Fin 4) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h0, h1, h2, h3⟩
    by_cases hp1 : (1 : Fin 4) ∈ U
    · have hp3 : (3 : Fin 4) ∈ U := h1 hp1
      by_cases hp0 : (0 : Fin 4) ∈ U <;> by_cases hp2 : (2 : Fin 4) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]
      · refine Or.inr (Or.inr (Or.inl ?_))
        ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]
      · refine Or.inr (Or.inl ?_)
        ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]
    · have hp3 : (3 : Fin 4) ∉ U := fun h ↦ hp1 (h3 h)
      have hp0 : (0 : Fin 4) ∉ U := fun h ↦ hp1 (h0 h).1
      have hp2 : (2 : Fin 4) ∉ U := fun h ↦ hp1 (h2 h).1
      refine Or.inl ?_
      ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]

/-- First four-point topological space on `Fin 4` (with `0 = q`, `1 = r`, `2 = s`, `3 = t`),
whose open subsets are `∅`, `{1, 3}`, `{0, 1, 3}`, `{1, 2, 3}`, and `Set.univ`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def ex15Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {1, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [ex15_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨⟨(hU.1 h.1).1, (hV.1 h.2).1⟩, ⟨(hU.1 h.1).2, (hV.1 h.2).2⟩⟩,
      fun h ↦ ⟨hU.2.1 h.1, hV.2.1 h.2⟩,
      fun h ↦ ⟨⟨(hU.2.2.1 h.1).1, (hV.2.2.1 h.2).1⟩, ⟨(hU.2.2.1 h.1).2, (hV.2.2.1 h.2).2⟩⟩,
      fun h ↦ ⟨hU.2.2.2 h.1, hV.2.2.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [ex15_mem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨U, hUS, h0U⟩
      have h := (ex15_mem_iff.mp (hS U hUS)).1 h0U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2⟩⟩
    · rintro ⟨U, hUS, h1U⟩
      exact ⟨U, hUS, (ex15_mem_iff.mp (hS U hUS)).2.1 h1U⟩
    · rintro ⟨U, hUS, h2U⟩
      have h := (ex15_mem_iff.mp (hS U hUS)).2.2.1 h2U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2⟩⟩
    · rintro ⟨U, hUS, h3U⟩
      exact ⟨U, hUS, (ex15_mem_iff.mp (hS U hUS)).2.2.2 h3U⟩

/-- Explicit equational unfolding of `IsOpen` for `ex15Topology`. -/
lemma ex15Topology_def (U : Set (Fin 4)) :
    ex15Topology.IsOpen U =
      (U = ∅ ∨ U = {1, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open subsets in `ex15Topology`. -/
@[grind =]
lemma isOpen_ex15Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) ex15Topology U ↔
      U = ∅ ∨ U = {1, 3} ∨ U = {0, 1, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ :=
  Iff.rfl

private lemma ex15_isClosed_fin4_iff {F : Set (Fin 4)} :
    @IsClosed (Fin 4) ex15Topology F ↔
      F = ∅ ∨ F = {0} ∨ F = {2} ∨ F = {0, 2} ∨ F = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := ex15Topology
  rw [← isOpen_compl_iff, isOpen_ex15Topology_iff]
  have h13 : ({1, 3} : Set (Fin 4))ᶜ = {0, 2} := by ext i; fin_cases i <;> simp
  have h013 : ({0, 1, 3} : Set (Fin 4))ᶜ = {2} := by ext i; fin_cases i <;> simp
  have h123 : ({1, 2, 3} : Set (Fin 4))ᶜ = {0} := by ext i; fin_cases i <;> simp
  simp only [set_compl_eq_iff, compl_empty, compl_univ, h13, h013, h123]
  tauto

/-- Characterization of open subsets of `WithTopology (Fin 4) ex15Topology`. -/
theorem isOpen_withTopology_ex15_iff {U : Set (WithTopology (Fin 4) ex15Topology)} :
    IsOpen U ↔
      U = ∅ ∨
      U = {WithTopology.toTopology ex15Topology 1, WithTopology.toTopology ex15Topology 3} ∨
      U = {WithTopology.toTopology ex15Topology 0, WithTopology.toTopology ex15Topology 1,
        WithTopology.toTopology ex15Topology 3} ∨
      U = {WithTopology.toTopology ex15Topology 1, WithTopology.toTopology ex15Topology 2,
        WithTopology.toTopology ex15Topology 3} ∨
      U = Set.univ := by
  rw [WithTopology.isOpen_iff, isOpen_ex15Topology_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_toTopology_pair, preimage_toTopology_triple]

/-- Characterization of closed subsets of `WithTopology (Fin 4) ex15Topology`:
the five closed sets are `∅`, `{0}`, `{2}`, `{0, 2}`, and `Set.univ`. -/
theorem isClosed_ex15Topology_iff {F : Set (WithTopology (Fin 4) ex15Topology)} :
    IsClosed F ↔
      F = ∅ ∨
      F = {WithTopology.toTopology ex15Topology 0} ∨
      F = {WithTopology.toTopology ex15Topology 2} ∨
      F = {WithTopology.toTopology ex15Topology 0, WithTopology.toTopology ex15Topology 2} ∨
      F = Set.univ := by
  rw [WithTopology.isClosed_iff, ex15_isClosed_fin4_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_toTopology_singleton, preimage_toTopology_pair]

private lemma ex15_closure_eq_univ {F : Set (WithTopology (Fin 4) ex15Topology)}
    (h13 : WithTopology.toTopology ex15Topology 1 ∈ F ∨
      WithTopology.toTopology ex15Topology 3 ∈ F) :
    closure F = Set.univ := by
  have h13c : WithTopology.toTopology ex15Topology 1 ∈ closure F ∨
      WithTopology.toTopology ex15Topology 3 ∈ closure F :=
    h13.imp (subset_closure ·) (subset_closure ·)
  rcases isClosed_ex15Topology_iff.mp (isClosed_closure (s := F)) with h | h | h | h | h
  · rw [h] at h13c; simp at h13c
  · rw [h] at h13c; simp at h13c
  · rw [h] at h13c; simp at h13c
  · rw [h] at h13c; simp at h13c
  · exact h

private lemma isGClosed_of_mem_zero_two_ex15 {F : Set (WithTopology (Fin 4) ex15Topology)}
    (h0 : WithTopology.toTopology ex15Topology 0 ∈ F)
    (h2 : WithTopology.toTopology ex15Topology 2 ∈ F) : IsGClosed F := by
  let e := WithTopology.toTopology ex15Topology
  intro U hU hsub
  rcases isOpen_withTopology_ex15_iff.mp hU with h | h | h | h | rfl
  · have hm : e 0 ∈ (∅ : Set _) := h ▸ hsub h0
    exact False.elim hm
  · have hm : e 0 ∈ ({e 1, e 3} : Set _) := h ▸ hsub h0
    simp [e] at hm
  · have hm : e 2 ∈ ({e 0, e 1, e 3} : Set _) := h ▸ hsub h2
    simp [e] at hm
  · have hm : e 0 ∈ ({e 1, e 2, e 3} : Set _) := h ▸ hsub h0
    simp [e] at hm
  · exact subset_univ _

private lemma ex15_isGClosed_struct_iff {F : Set (WithTopology (Fin 4) ex15Topology)} :
    IsGClosed F ↔
      ((WithTopology.toTopology ex15Topology 1 ∈ F ∨
        WithTopology.toTopology ex15Topology 3 ∈ F) →
        WithTopology.toTopology ex15Topology 0 ∈ F ∧
        WithTopology.toTopology ex15Topology 2 ∈ F) := by
  let e := WithTopology.toTopology ex15Topology
  constructor
  · intro hF h13
    have hcl := ex15_closure_eq_univ h13
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hopen : IsOpen ({e 1, e 2, e 3} : Set _) :=
        isOpen_withTopology_ex15_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have hsub : F ⊆ {e 1, e 2, e 3} := fun x hx ↦ by
        obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective ex15Topology x
        fin_cases i <;> simp_all [e]
      have hcu : e 0 ∈ ({e 1, e 2, e 3} : Set _) := hF _ hopen hsub (hcl ▸ Set.mem_univ _)
      simp [e] at hcu
    · by_contra h2
      have hopen : IsOpen ({e 0, e 1, e 3} : Set _) :=
        isOpen_withTopology_ex15_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hsub : F ⊆ {e 0, e 1, e 3} := fun x hx ↦ by
        obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective ex15Topology x
        fin_cases i <;> simp_all [e]
      have hcu : e 2 ∈ ({e 0, e 1, e 3} : Set _) := hF _ hopen hsub (hcl ▸ Set.mem_univ _)
      simp [e] at hcu
  · intro h
    by_cases h13 : e 1 ∈ F ∨ e 3 ∈ F
    · exact isGClosed_of_mem_zero_two_ex15 (h h13).1 (h h13).2
    · push Not at h13
      have hcl : IsClosed F := by
        rw [isClosed_ex15Topology_iff]
        by_cases h0 : e 0 ∈ F <;> by_cases h2 : e 2 ∈ F
        · exact Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
            dsimp only [e] at *; fin_cases i <;> simp_all))))
        · exact Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
            dsimp only [e] at *; fin_cases i <;> simp_all))
        · exact Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
            dsimp only [e] at *; fin_cases i <;> simp_all)))
        · exact Or.inl (fin4_toTopology_ext fun i ↦ by
            dsimp only [e] at *; fin_cases i <;> simp_all)
      exact IsClosed.isGClosed hcl

/-- Complete characterization of $g$-closed subsets of `WithTopology (Fin 4) ex15Topology`:
the $g$-closed sets are `∅`, `{0}`, `{2}`, `{0, 2}`, `{0, 1, 2}`, `{0, 2, 3}`, and
`Set.univ`. -/
theorem isGClosed_ex15Topology_iff {F : Set (WithTopology (Fin 4) ex15Topology)} :
    IsGClosed F ↔
      F = ∅ ∨ F = {WithTopology.toTopology ex15Topology 0} ∨
      F = {WithTopology.toTopology ex15Topology 2} ∨
      F = {WithTopology.toTopology ex15Topology 0, WithTopology.toTopology ex15Topology 2} ∨
      F = {WithTopology.toTopology ex15Topology 0, WithTopology.toTopology ex15Topology 1,
        WithTopology.toTopology ex15Topology 2} ∨
      F = {WithTopology.toTopology ex15Topology 0, WithTopology.toTopology ex15Topology 2,
        WithTopology.toTopology ex15Topology 3} ∨
      F = Set.univ := by
  let e := WithTopology.toTopology ex15Topology
  rw [ex15_isGClosed_struct_iff]
  constructor
  · intro h
    by_cases h13 : e 1 ∈ F ∨ e 3 ∈ F
    · obtain ⟨h0, h2⟩ := h h13
      by_cases h1 : e 1 ∈ F <;> by_cases h3 : e 3 ∈ F
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))))))
      · exfalso; rcases h13 with h1' | h3' <;> [exact h1 h1'; exact h3 h3']
    · push Not at h13
      by_cases h0 : e 0 ∈ F <;> by_cases h2 : e 2 ∈ F
      · exact Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))))
      · exact Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)))
      · exact Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- In `WithTopology (Fin 4) ex15Topology`, `Set.univ` is $g$-closed. -/
theorem isGClosed_univ_ex15 : IsGClosed (Set.univ : Set (WithTopology (Fin 4) ex15Topology)) :=
  isGClosed_univ

/-- In `WithTopology (Fin 4) ex15Topology`, the singleton `{1}` is $SC^*$-closed. -/
theorem isSCStarClosed_singleton_one_ex15 :
    IsSCStarClosed ({WithTopology.toTopology ex15Topology 1} :
      Set (WithTopology (Fin 4) ex15Topology)) :=
  isSCStarClosed_all _

/-- In `WithTopology (Fin 4) ex15Topology`, the singleton `{1}` is not $g$-closed, providing a
finite counterexample to $SC^*\text{-closed} \implies g\text{-closed}$. -/
theorem not_isGClosed_singleton_one_ex15 :
    ¬ IsGClosed ({WithTopology.toTopology ex15Topology 1} :
      Set (WithTopology (Fin 4) ex15Topology)) := by
  intro h
  have h02 := ex15_isGClosed_struct_iff.mp h (Or.inl rfl)
  simp at h02

/-- Every subset of `WithTopology (Fin 4) ex15Topology` is $SC^*$-closed. -/
theorem forall_isSCStarClosed_ex15 (A : Set (WithTopology (Fin 4) ex15Topology)) :
    IsSCStarClosed A := isSCStarClosed_all A

/-- Every subset of `WithTopology (Fin 4) ex15Topology` is $gSC^*$-closed. -/
theorem forall_isGSCStarClosed_ex15 (A : Set (WithTopology (Fin 4) ex15Topology)) :
    IsGSCStarClosed A := isGSCStarClosed_all A

/-- Every subset of `WithTopology (Fin 4) ex15Topology` is $SC^*g$-closed. -/
theorem forall_isSCStarGClosed_ex15 (A : Set (WithTopology (Fin 4) ex15Topology)) :
    IsSCStarGClosed A := isSCStarGClosed_all A

private lemma ex16_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {0, 1, 2} ∨ U = Set.univ) ↔
      ((2 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧
      ((3 : Fin 4) ∈ U → (0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U ∧ (2 : Fin 4) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h2, h3⟩
    by_cases hp3 : (3 : Fin 4) ∈ U
    · obtain ⟨hp0, hp1, hp2⟩ := h3 hp3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]))))))
    · by_cases hp2 : (2 : Fin 4) ∈ U
      · have hp0 := h2 hp2
        by_cases hp1 : (1 : Fin 4) ∈ U
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3])))))
      · by_cases hp0 : (0 : Fin 4) ∈ U <;> by_cases hp1 : (1 : Fin 4) ∈ U
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]))))
        · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3]))
        · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3])))
        · exact Or.inl (by ext x; fin_cases x <;> simp [hp0, hp1, hp2, hp3])

/-- Second four-point topological space on `Fin 4` (with `0 = q`, `1 = r`, `2 = s`, `3 = t`),
whose open subsets are `∅`, `{0}`, `{1}`, `{0, 1}`, `{0, 2}`, `{0, 1, 2}`, and `Set.univ`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def ex16Topology : TopologicalSpace (Fin 4) where
  IsOpen U :=
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {0, 1, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  isOpen_inter U V hU hV := by
    rw [ex16_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨hU.1 h.1, hV.1 h.2⟩, fun h ↦ ⟨⟨(hU.2 h.1).1, (hV.2 h.2).1⟩,
      ⟨(hU.2 h.1).2.1, (hV.2 h.2).2.1⟩, ⟨(hU.2 h.1).2.2, (hV.2 h.2).2.2⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [ex16_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hUS, h2U⟩; exact ⟨U, hUS, (ex16_mem_iff.mp (hS U hUS)).1 h2U⟩
    · rintro ⟨U, hUS, h3U⟩; have h := (ex16_mem_iff.mp (hS U hUS)).2 h3U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2.1⟩, ⟨U, hUS, h.2.2⟩⟩

/-- Explicit equational unfolding of `IsOpen` for `ex16Topology`. -/
lemma ex16Topology_def (U : Set (Fin 4)) :
    ex16Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {0, 1, 2} ∨ U = Set.univ) :=
  rfl

/-- Characterization of open subsets in `ex16Topology`. -/
@[grind =]
lemma isOpen_ex16Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) ex16Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {0, 1, 2} ∨ U = Set.univ :=
  Iff.rfl

private lemma ex16_isClosed_fin4_iff {F : Set (Fin 4)} :
    @IsClosed (Fin 4) ex16Topology F ↔
      F = ∅ ∨ F = {3} ∨ F = {1, 3} ∨ F = {2, 3} ∨
      F = {0, 2, 3} ∨ F = {1, 2, 3} ∨ F = Set.univ := by
  let _ : TopologicalSpace (Fin 4) := ex16Topology
  rw [← isOpen_compl_iff, isOpen_ex16Topology_iff]
  have h0 : ({0} : Set (Fin 4))ᶜ = {1, 2, 3} := by ext i; fin_cases i <;> simp
  have h1 : ({1} : Set (Fin 4))ᶜ = {0, 2, 3} := by ext i; fin_cases i <;> simp
  have h01 : ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by ext i; fin_cases i <;> simp
  have h02 : ({0, 2} : Set (Fin 4))ᶜ = {1, 3} := by ext i; fin_cases i <;> simp
  have h012 : ({0, 1, 2} : Set (Fin 4))ᶜ = {3} := by ext i; fin_cases i <;> simp
  simp only [set_compl_eq_iff, compl_empty, compl_univ, h0, h1, h01, h02, h012]
  tauto

/-- Characterization of open subsets of `WithTopology (Fin 4) ex16Topology`. -/
theorem isOpen_withTopology_ex16_iff {U : Set (WithTopology (Fin 4) ex16Topology)} :
    IsOpen U ↔
      U = ∅ ∨
      U = {WithTopology.toTopology ex16Topology 0} ∨
      U = {WithTopology.toTopology ex16Topology 1} ∨
      U = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 1} ∨
      U = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 2} ∨
      U = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 1,
        WithTopology.toTopology ex16Topology 2} ∨
      U = Set.univ := by
  rw [WithTopology.isOpen_iff, isOpen_ex16Topology_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_toTopology_singleton, preimage_toTopology_pair, preimage_toTopology_triple]

/-- Characterization of closed subsets of `WithTopology (Fin 4) ex16Topology`:
the seven closed sets are `∅`, `{3}`, `{1, 3}`, `{2, 3}`, `{0, 2, 3}`, `{1, 2, 3}`, and
`Set.univ`. -/
theorem isClosed_ex16Topology_iff {F : Set (WithTopology (Fin 4) ex16Topology)} :
    IsClosed F ↔
      F = ∅ ∨
      F = {WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 1, WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 2, WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 2,
        WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 1, WithTopology.toTopology ex16Topology 2,
        WithTopology.toTopology ex16Topology 3} ∨
      F = Set.univ := by
  rw [WithTopology.isClosed_iff, ex16_isClosed_fin4_iff]
  simp only [fin4_preimage_eq_iff, preimage_empty, preimage_univ,
    preimage_toTopology_singleton, preimage_toTopology_pair, preimage_toTopology_triple]

/-- Structural characterization of $g$-closed subsets of `WithTopology (Fin 4) ex16Topology`: a
subset is $g$-closed if and only if it is empty or contains `3`. -/
theorem isGClosed_ex16Topology_iff {F : Set (WithTopology (Fin 4) ex16Topology)} :
    IsGClosed F ↔ F = ∅ ∨ WithTopology.toTopology ex16Topology 3 ∈ F := by
  let e := WithTopology.toTopology ex16Topology
  constructor
  · intro hF
    by_cases hne : F = ∅
    · exact Or.inl hne
    · obtain ⟨x, hxF⟩ := Set.nonempty_iff_ne_empty.mpr hne
      refine Or.inr ?_
      by_contra h3
      have hopen : IsOpen ({e 0, e 1, e 2} : Set _) :=
        isOpen_withTopology_ex16_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hsub : F ⊆ {e 0, e 1, e 2} := fun y hy ↦ by
        obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective ex16Topology y
        fin_cases i <;> simp_all [e]
      have hcl_mem : e 3 ∈ closure F := by
        rcases isClosed_ex16Topology_iff.mp (isClosed_closure (s := F)) with
          h | h | h | h | h | h | h
        · exact absurd (subset_closure hxF) (by simp [h])
        · exact h ▸ rfl
        · exact h ▸ Or.inr rfl
        · exact h ▸ Or.inr rfl
        · exact h ▸ Or.inr (Or.inr rfl)
        · exact h ▸ Or.inr (Or.inr rfl)
        · exact h ▸ Set.mem_univ _
      have hm : e 3 ∈ ({e 0, e 1, e 2} : Set _) := hF _ hopen hsub hcl_mem
      simp [e] at hm
  · rintro (rfl | h3)
    · exact isGClosed_empty
    · intro U hU hsub
      rcases isOpen_withTopology_ex16_iff.mp hU with h | h | h | h | h | h | rfl
      · exact absurd (hsub h3) (by simp [h])
      · have hm : e 3 ∈ ({e 0} : Set _) := h ▸ hsub h3; simp [e] at hm
      · have hm : e 3 ∈ ({e 1} : Set _) := h ▸ hsub h3; simp [e] at hm
      · have hm : e 3 ∈ ({e 0, e 1} : Set _) := h ▸ hsub h3; simp [e] at hm
      · have hm : e 3 ∈ ({e 0, e 2} : Set _) := h ▸ hsub h3; simp [e] at hm
      · have hm : e 3 ∈ ({e 0, e 1, e 2} : Set _) := h ▸ hsub h3; simp [e] at hm
      · exact subset_univ _

/-- Complete enumeration of all nine $g$-closed subsets of `WithTopology (Fin 4) ex16Topology`:
`∅`, `Set.univ`, `{3}`, `{0, 3}`, `{1, 3}`, `{2, 3}`, `{0, 1, 3}`, `{0, 2, 3}`, and
`{1, 2, 3}`. -/
theorem isGClosed_ex16Topology_enum_iff {F : Set (WithTopology (Fin 4) ex16Topology)} :
    IsGClosed F ↔
      F = ∅ ∨ F = Set.univ ∨ F = {WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 1, WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 2, WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 1,
        WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 0, WithTopology.toTopology ex16Topology 2,
        WithTopology.toTopology ex16Topology 3} ∨
      F = {WithTopology.toTopology ex16Topology 1, WithTopology.toTopology ex16Topology 2,
        WithTopology.toTopology ex16Topology 3} := by
  let e := WithTopology.toTopology ex16Topology
  rw [isGClosed_ex16Topology_iff]
  constructor
  · rintro (rfl | h3)
    · exact Or.inl rfl
    · by_cases h0 : e 0 ∈ F <;> by_cases h1 : e 1 ∈ F <;> by_cases h2 : e 2 ∈ F
      · exact Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (fin4_toTopology_ext fun i ↦ by dsimp only [e] at *; fin_cases i <;> simp_all))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (fin4_toTopology_ext fun i ↦ by dsimp only [e] at *; fin_cases i <;> simp_all))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all))))))
      · exact Or.inr (Or.inr (Or.inl (fin4_toTopology_ext fun i ↦ by
          dsimp only [e] at *; fin_cases i <;> simp_all)))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- In `WithTopology (Fin 4) ex16Topology`, the singleton `{0}` is not $g$-closed. -/
theorem not_isGClosed_singleton_zero_ex16 :
    ¬ IsGClosed ({WithTopology.toTopology ex16Topology 0} :
      Set (WithTopology (Fin 4) ex16Topology)) := by
  rw [isGClosed_ex16Topology_iff]
  rintro (h | h)
  · simp at h
  · simp at h

/-- Every subset of `WithTopology (Fin 4) ex16Topology` is $SC^*$-closed. -/
theorem forall_isSCStarClosed_ex16 (A : Set (WithTopology (Fin 4) ex16Topology)) :
    IsSCStarClosed A := isSCStarClosed_all A

/-- Every subset of `WithTopology (Fin 4) ex16Topology` is $gSC^*$-closed. -/
theorem forall_isGSCStarClosed_ex16 (A : Set (WithTopology (Fin 4) ex16Topology)) :
    IsGSCStarClosed A := isGSCStarClosed_all A

/-- Every subset of `WithTopology (Fin 4) ex16Topology` is $SC^*g$-closed. -/
theorem forall_isSCStarGClosed_ex16 (A : Set (WithTopology (Fin 4) ex16Topology)) :
    IsSCStarGClosed A := isSCStarGClosed_all A

end Examples

end Papers.arxiv_2505_06562
