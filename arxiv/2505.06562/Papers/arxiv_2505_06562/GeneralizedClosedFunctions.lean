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

public import Papers.arxiv_2505_06562.AssociatedFunctions

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generalized $SC^*$-Closed Functions

This module formalizes Section 4 ("Generalized $SC^*$-closed functions") of Tomar, Zulfeqarr,
and Sharma ("SC*-Normal spaces and some functions", arXiv:2505.06562v1), in Lean with standard
axioms:

1. **Closedness classes of maps**: `IsSCStarClosedMap`, `IsSCStarGClosedMap`, `IsGSCStarClosedMap`,
   `IsQuasiSCStarClosedMap`, `IsSCStarSCStarGClosedMap`, `IsSCStarGSCStarClosedMap`, and
   `IsAlmostGSCStarClosedMap`, together with structural implications
   `IsStronglySCStarClosed.isSCStarGSCStarClosedMap` and
   `IsSCStarClosedMap.isAlmostGSCStarClosedMap`, the universal collapse lemmas for all classes
   except `IsQuasiSCStarClosedMap`, the discrete-codomain sufficiency lemma
   `isQuasiSCStarClosedMap_of_discreteTopology`, and the Euclidean refutation
   `not_isQuasiSCStarClosedMap_id_real` witnessed by $(0, 1) \subseteq \mathbb{R}$.
2. **Continuity and irresoluteness**: `IsSCStarGSCStarContinuous` and `IsSCStarIrresolute`, their
   closed-set and open-set characterizations (`isSCStarIrresolute_iff_isSCStarClosed`,
   `isSCStarGSCStarContinuous_iff_preimage_open`), their equivalence
   `isSCStarGSCStarContinuous_iff_isSCStarIrresolute`, and the universal refutation
   `not_exists_isSCStarGSCStarContinuous_not_isSCStarIrresolute` of the remark claiming the
   converse fails.
3. **Images, preimages, and characterizations**: `isSCStarGSCStarClosedMap_iff`,
   `IsGSCStarClosed.image_of_continuous_of_isSCStarGSCStarClosedMap`, the unconditional preimage
   theorems `isGSCStarClosed_preimage` and
   `IsGSCStarClosed.preimage_of_isSCStarGSCStarContinuous`, the repaired closed-map preimage
   theorems `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous` and
   `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarIrresolute`, the discrete-to-indiscrete
   counterexample `exDiscToIndisc_not_isOpen_compl_image` refuting the unassumed closedness step in
   the source proof, and the bijective-open preimage theorem
   `IsGSCStarClosed.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous`.
4. **Composition and cancellation laws**: `IsSCStarGSCStarClosedMap.comp_of_continuous`,
   `IsSCStarGSCStarClosedMap.comp_of_isStronglySCStarClosed`,
   `IsSCStarGSCStarClosedMap.comp_of_isQuasiSCStarClosedMap`,
   `IsSCStarGSCStarClosedMap.right_of_comp`,
   `IsSCStarGSCStarClosedMap.left_of_comp_of_bijective_isOpenMap`,
   `IsSCStarGSCStarClosedMap.left_of_comp_of_injective_isSCStarGSCStarContinuous`,
   `IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective`, and concrete benchmark
   instantiations on `(fun x : ℝ ↦ x + 1)` and `WithTopology Bool ⊥`.

## Main declarations

- `Papers.arxiv_2505_06562.IsSCStarClosedMap`,
  `Papers.arxiv_2505_06562.IsSCStarGClosedMap`,
  `Papers.arxiv_2505_06562.IsGSCStarClosedMap`: maps sending closed sets to $SC^*$-closed,
  $SC^*g$-closed, and $gSC^*$-closed sets.
- `Papers.arxiv_2505_06562.IsQuasiSCStarClosedMap`,
  `Papers.arxiv_2505_06562.IsSCStarSCStarGClosedMap`,
  `Papers.arxiv_2505_06562.IsSCStarGSCStarClosedMap`,
  `Papers.arxiv_2505_06562.IsAlmostGSCStarClosedMap`: quasi-$SC^*$-closed,
  $SC^*$-$SC^*g$-closed, $SC^*$-$gSC^*$-closed, and almost-$gSC^*$-closed maps, plus
  `Papers.arxiv_2505_06562.not_isQuasiSCStarClosedMap_id_real`.
- `Papers.arxiv_2505_06562.IsSCStarGSCStarContinuous`,
  `Papers.arxiv_2505_06562.IsSCStarIrresolute`: $SC^*$-$gSC^*$-continuous and $SC^*$-irresolute
  maps, their equivalence, and
  `Papers.arxiv_2505_06562.isSCStarGSCStarContinuous_iff_preimage_open`.
- `Papers.arxiv_2505_06562.isSCStarGSCStarClosedMap_iff`,
  `Papers.arxiv_2505_06562.IsGSCStarClosed.image_of_continuous_of_isSCStarGSCStarClosedMap`:
  $gSC^*$-open neighborhood characterization and preservation of $gSC^*$-closed sets under images.
- `Papers.arxiv_2505_06562.IsSCStarGSCStarClosedMap.comp_of_continuous`,
  `Papers.arxiv_2505_06562.IsSCStarGSCStarClosedMap.comp_of_isStronglySCStarClosed`,
  `Papers.arxiv_2505_06562.IsSCStarGSCStarClosedMap.comp_of_isQuasiSCStarClosedMap`,
  `Papers.arxiv_2505_06562.IsSCStarGSCStarClosedMap.right_of_comp`: composition and right
  cancellation theorems for $SC^*$-$gSC^*$-closed maps.
- In `Papers.arxiv_2505_06562`: `isGSCStarClosed_preimage`,
  `IsGSCStarClosed.preimage_of_isSCStarGSCStarContinuous`,
  `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous`,
  `exDiscToIndisc_not_isOpen_compl_image`,
  `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarIrresolute`,
  `IsGSCStarClosed.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous`,
  `IsSCStarGSCStarClosedMap.left_of_comp_of_bijective_isOpenMap`,
  `IsSCStarGSCStarClosedMap.left_of_comp_of_injective_isSCStarGSCStarContinuous`,
  `IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective`:
  preimage preservation, counterexample to the missing closed-map assumption, and left
  cancellation theorems.

## Source correspondence

- Definition 4.1: `IsSCStarClosedMap`, `isSCStarClosedMap_def`, `isSCStarClosedMap_iff`,
  `isSCStarClosedMap_all`, `IsSCStarGClosedMap`, `isSCStarGClosedMap_def`,
  `isSCStarGClosedMap_iff`, `isSCStarGClosedMap_all`, `IsGSCStarClosedMap`,
  `isGSCStarClosedMap_def`, `isGSCStarClosedMap_iff`, `isGSCStarClosedMap_all`.
- Definition 4.2: `IsQuasiSCStarClosedMap`, `isQuasiSCStarClosedMap_def`,
  `isQuasiSCStarClosedMap_iff`, `isQuasiSCStarClosedMap_of_discreteTopology`,
  `not_isQuasiSCStarClosedMap_id_real`, `IsSCStarSCStarGClosedMap`,
  `isSCStarSCStarGClosedMap_def`, `isSCStarSCStarGClosedMap_iff`,
  `isSCStarSCStarGClosedMap_all`, `IsSCStarGSCStarClosedMap`, `isSCStarGSCStarClosedMap_def`,
  `isSCStarGSCStarClosedMap_iff_forall`, `isSCStarGSCStarClosedMap_all`,
  `IsAlmostGSCStarClosedMap`, `isAlmostGSCStarClosedMap_def`, `isAlmostGSCStarClosedMap_iff`,
  `isAlmostGSCStarClosedMap_all`, `IsStronglySCStarClosed.isSCStarGSCStarClosedMap`,
  `IsSCStarClosedMap.isAlmostGSCStarClosedMap`.
- Definition 4.3: `IsSCStarGSCStarContinuous`, `isSCStarGSCStarContinuous_def`,
  `isSCStarGSCStarContinuous_iff`, `isSCStarGSCStarContinuous_all`.
- Definition 4.4: `IsSCStarIrresolute`, `isSCStarIrresolute_def`, `isSCStarIrresolute_iff`,
  `isSCStarIrresolute_iff_isSCStarClosed`, `isSCStarIrresolute_all`.
- Theorem 4.5: `IsSCStarGSCStarClosedMap.comp_of_continuous`,
  `IsSCStarGSCStarClosedMap.comp_of_isStronglySCStarClosed`,
  `IsSCStarGSCStarClosedMap.comp_of_isQuasiSCStarClosedMap`.
- Theorem 4.6: `IsSCStarGSCStarClosedMap.right_of_comp`.
- Lemma 4.7: `isSCStarGSCStarClosedMap_iff`.
- Theorem 4.8: `IsGSCStarClosed.image_of_continuous_of_isSCStarGSCStarClosedMap`.
- Remark 4.9: `IsSCStarIrresolute.isSCStarGSCStarContinuous`,
  `isSCStarGSCStarContinuous_iff_isSCStarIrresolute`,
  `not_exists_isSCStarGSCStarContinuous_not_isSCStarIrresolute`,
  `isSCStarGSCStarContinuous_id_real`, `isSCStarIrresolute_id_real`.
- Theorem 4.10: `isSCStarGSCStarContinuous_iff_preimage_open`.
- Theorem 4.11: `isGSCStarClosed_preimage`,
  `IsGSCStarClosed.preimage_of_isSCStarGSCStarContinuous`,
  `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous` (repaired),
  `exDiscToIndisc`, `exDiscToIndisc_isSCStarGSCStarContinuous`, `exDiscToIndisc_injective`,
  `exDiscToIndisc_not_isOpen_compl_image`.
- Corollary 4.12: `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarIrresolute`.
- Theorem 4.13: `IsGSCStarClosed.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous`.
- Theorem 4.14: `IsSCStarGSCStarClosedMap.left_of_comp_of_bijective_isOpenMap`.
- Theorem 4.15: `isSCStarGSCStarClosedMap_all`,
  `IsSCStarGSCStarClosedMap.left_of_comp_of_injective_isSCStarGSCStarContinuous`,
  `IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective` (repaired).

## Formalization Notes

1. Remark 4.9 states that every $SC^*$-irresolute function is $SC^*$-$gSC^*$-continuous, while
   claiming that the converse does not necessarily hold. Because every subset of every topological
   space is $SC^*$-closed and $SC^*$-open (`isSCStarClosed_all`, `isSCStarOpen_all`), every
   function is both $SC^*$-irresolute (`isSCStarIrresolute_all`) and $SC^*$-$gSC^*$-continuous
   (`isSCStarGSCStarContinuous_all`). Hence the two conditions are equivalent
   (`isSCStarGSCStarContinuous_iff_isSCStarIrresolute`) and no counterexample to the converse
   exists (`not_exists_isSCStarGSCStarContinuous_not_isSCStarIrresolute`).
2. Theorem 4.11 omits the closed-map hypothesis from its statement, yet its proof defines
   $V = Y \setminus f(X \setminus U)$ for an open set $U \subseteq X$ and asserts that $V$ is
   open in $Y$ (while Corollary 4.12 explicitly assumes $f$ is closed). Without `IsClosedMap f`,
   this proof step fails even for an injective $SC^*$-$gSC^*$-continuous map, as shown by the
   bijection `exDiscToIndisc` from `WithTopology Bool ⊥` to `WithTopology Bool ⊤`
   (`exDiscToIndisc_not_isOpen_compl_image`). The structural argument goes through with
   `IsClosedMap f` (`IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous`), while
   the conclusion holds unconditionally because every subset is $gSC^*$-closed
   (`isGSCStarClosed_preimage`).
3. Theorem 4.15 likewise states only that $g$ is injective and $SC^*$-$gSC^*$-continuous, whereas
   its proof explicitly uses that $g$ is closed as well as $SC^*$-$gSC^*$-continuous. The
   structural cancellation proof requires `IsClosedMap g`
   (`IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective`), while the unconditional
   conclusion `isSCStarGSCStarClosedMap_all` holds for every function.
-/

public section

namespace Papers.arxiv_2505_06562

open Set
open TopologicalSpace (IsRegularClosed)

section ClosedMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ between topological spaces is **$SC^*$-closed** if $f(A)$ is
$SC^*$-closed in $Y$ for every closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsClosed A → IsSCStarClosed (f '' A)

/-- Explicit equational unfolding of `IsSCStarClosedMap`. -/
lemma isSCStarClosedMap_def (f : X → Y) :
    IsSCStarClosedMap f = (∀ ⦃A : Set X⦄, IsClosed A → IsSCStarClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsSCStarClosedMap`. -/
@[simp, grind =]
lemma isSCStarClosedMap_iff {f : X → Y} :
    IsSCStarClosedMap f ↔ ∀ ⦃A : Set X⦄, IsClosed A → IsSCStarClosed (f '' A) :=
  Iff.rfl

/-- Under an $SC^*$-closed map, images of closed sets are $SC^*$-closed. -/
theorem IsSCStarClosedMap.image {f : X → Y} (hf : IsSCStarClosedMap f) {A : Set X}
    (hA : IsClosed A) : IsSCStarClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is $SC^*$-closed, since every subset of the
codomain is $SC^*$-closed. -/
theorem isSCStarClosedMap_all (f : X → Y) : IsSCStarClosedMap f :=
  fun _ _ ↦ isSCStarClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **$SC^*g$-closed** if $f(A)$ is
$SC^*g$-closed in $Y$ for every closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarGClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsClosed A → IsSCStarGClosed (f '' A)

/-- Explicit equational unfolding of `IsSCStarGClosedMap`. -/
lemma isSCStarGClosedMap_def (f : X → Y) :
    IsSCStarGClosedMap f = (∀ ⦃A : Set X⦄, IsClosed A → IsSCStarGClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsSCStarGClosedMap`. -/
@[simp, grind =]
lemma isSCStarGClosedMap_iff {f : X → Y} :
    IsSCStarGClosedMap f ↔ ∀ ⦃A : Set X⦄, IsClosed A → IsSCStarGClosed (f '' A) :=
  Iff.rfl

/-- Under an $SC^*g$-closed map, images of closed sets are $SC^*g$-closed. -/
theorem IsSCStarGClosedMap.image {f : X → Y} (hf : IsSCStarGClosedMap f) {A : Set X}
    (hA : IsClosed A) : IsSCStarGClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is $SC^*g$-closed, since every subset of the
codomain is $SC^*g$-closed. -/
theorem isSCStarGClosedMap_all (f : X → Y) : IsSCStarGClosedMap f :=
  fun _ _ ↦ isSCStarGClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **$gSC^*$-closed** if $f(A)$ is
$gSC^*$-closed in $Y$ for every closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsGSCStarClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsClosed A → IsGSCStarClosed (f '' A)

/-- Explicit equational unfolding of `IsGSCStarClosedMap`. -/
lemma isGSCStarClosedMap_def (f : X → Y) :
    IsGSCStarClosedMap f = (∀ ⦃A : Set X⦄, IsClosed A → IsGSCStarClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsGSCStarClosedMap`. -/
@[simp, grind =]
lemma isGSCStarClosedMap_iff {f : X → Y} :
    IsGSCStarClosedMap f ↔ ∀ ⦃A : Set X⦄, IsClosed A → IsGSCStarClosed (f '' A) :=
  Iff.rfl

/-- Under a $gSC^*$-closed map, images of closed sets are $gSC^*$-closed. -/
theorem IsGSCStarClosedMap.image {f : X → Y} (hf : IsGSCStarClosedMap f) {A : Set X}
    (hA : IsClosed A) : IsGSCStarClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is $gSC^*$-closed, since every subset of the
codomain is $gSC^*$-closed. -/
theorem isGSCStarClosedMap_all (f : X → Y) : IsGSCStarClosedMap f :=
  fun _ _ ↦ isGSCStarClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **quasi-$SC^*$-closed** if $f(A)$ is
closed in $Y$ for every $SC^*$-closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsQuasiSCStarClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsClosed (f '' A)

/-- Explicit equational unfolding of `IsQuasiSCStarClosedMap`. -/
lemma isQuasiSCStarClosedMap_def (f : X → Y) :
    IsQuasiSCStarClosedMap f = (∀ ⦃A : Set X⦄, IsSCStarClosed A → IsClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsQuasiSCStarClosedMap`. -/
@[simp, grind =]
lemma isQuasiSCStarClosedMap_iff {f : X → Y} :
    IsQuasiSCStarClosedMap f ↔ ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsClosed (f '' A) :=
  Iff.rfl

/-- Under a quasi-$SC^*$-closed map, images of $SC^*$-closed sets are closed. -/
theorem IsQuasiSCStarClosedMap.image {f : X → Y} (hf : IsQuasiSCStarClosedMap f) {A : Set X}
    (hA : IsSCStarClosed A) : IsClosed (f '' A) :=
  hf hA

/-- Every function into a discrete topological space is quasi-$SC^*$-closed, because every subset
of a discrete space is closed. -/
theorem isQuasiSCStarClosedMap_of_discreteTopology [DiscreteTopology Y] (f : X → Y) :
    IsQuasiSCStarClosedMap f :=
  fun _ _ ↦ isClosed_discrete _

/-- On Euclidean $\mathbb{R}$, the identity map is not quasi-$SC^*$-closed, witnessed by the
$SC^*$-closed open interval $(0, 1)$, whose image $(0, 1)$ is not closed in $\mathbb{R}$. -/
theorem not_isQuasiSCStarClosedMap_id_real : ¬ IsQuasiSCStarClosedMap (id : ℝ → ℝ) := by
  intro h
  have hclosed : IsClosed (id '' Set.Ioo (0 : ℝ) 1) := h isSCStarClosed_Ioo_zero_one_real
  rw [image_id] at hclosed
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := hclosed.closure_eq
  rw [closure_Ioo zero_ne_one] at hcl
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hcl ▸ ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) h0.1

/-- A function $f : X \to Y$ between topological spaces is **$SC^*$-$SC^*g$-closed** if $f(A)$ is
$SC^*g$-closed in $Y$ for every $SC^*$-closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarSCStarGClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsSCStarGClosed (f '' A)

/-- Explicit equational unfolding of `IsSCStarSCStarGClosedMap`. -/
lemma isSCStarSCStarGClosedMap_def (f : X → Y) :
    IsSCStarSCStarGClosedMap f = (∀ ⦃A : Set X⦄, IsSCStarClosed A → IsSCStarGClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsSCStarSCStarGClosedMap`. -/
@[simp, grind =]
lemma isSCStarSCStarGClosedMap_iff {f : X → Y} :
    IsSCStarSCStarGClosedMap f ↔ ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsSCStarGClosed (f '' A) :=
  Iff.rfl

/-- Under an $SC^*$-$SC^*g$-closed map, images of $SC^*$-closed sets are $SC^*g$-closed. -/
theorem IsSCStarSCStarGClosedMap.image {f : X → Y} (hf : IsSCStarSCStarGClosedMap f) {A : Set X}
    (hA : IsSCStarClosed A) : IsSCStarGClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is $SC^*$-$SC^*g$-closed, since every subset of the
codomain is $SC^*g$-closed. -/
theorem isSCStarSCStarGClosedMap_all (f : X → Y) : IsSCStarSCStarGClosedMap f :=
  fun _ _ ↦ isSCStarGClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **$SC^*$-$gSC^*$-closed** if $f(A)$ is
$gSC^*$-closed in $Y$ for every $SC^*$-closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarGSCStarClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsGSCStarClosed (f '' A)

/-- Explicit equational unfolding of `IsSCStarGSCStarClosedMap`. -/
lemma isSCStarGSCStarClosedMap_def (f : X → Y) :
    IsSCStarGSCStarClosedMap f = (∀ ⦃A : Set X⦄, IsSCStarClosed A → IsGSCStarClosed (f '' A)) :=
  rfl

/-- Definitional unfolding characterization of `IsSCStarGSCStarClosedMap`. -/
@[simp, grind =]
lemma isSCStarGSCStarClosedMap_iff_forall {f : X → Y} :
    IsSCStarGSCStarClosedMap f ↔ ∀ ⦃A : Set X⦄, IsSCStarClosed A → IsGSCStarClosed (f '' A) :=
  Iff.rfl

/-- Under an $SC^*$-$gSC^*$-closed map, images of $SC^*$-closed sets are $gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.image {f : X → Y} (hf : IsSCStarGSCStarClosedMap f) {A : Set X}
    (hA : IsSCStarClosed A) : IsGSCStarClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is $SC^*$-$gSC^*$-closed, since every subset of the
codomain is $gSC^*$-closed. -/
theorem isSCStarGSCStarClosedMap_all (f : X → Y) : IsSCStarGSCStarClosedMap f :=
  fun _ _ ↦ isGSCStarClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **almost-$gSC^*$-closed** if $f(A)$ is
$gSC^*$-closed in $Y$ for every regular closed subset $A \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsAlmostGSCStarClosedMap (f : X → Y) : Prop :=
  ∀ ⦃A : Set X⦄, IsRegularClosed A → IsGSCStarClosed (f '' A)

/-- Explicit equational unfolding of `IsAlmostGSCStarClosedMap`. -/
lemma isAlmostGSCStarClosedMap_def (f : X → Y) :
    IsAlmostGSCStarClosedMap f = (∀ ⦃A : Set X⦄, IsRegularClosed A → IsGSCStarClosed (f '' A)) :=
  rfl

/-- Unfolding characterization of `IsAlmostGSCStarClosedMap`. -/
@[simp, grind =]
lemma isAlmostGSCStarClosedMap_iff {f : X → Y} :
    IsAlmostGSCStarClosedMap f ↔ ∀ ⦃A : Set X⦄, IsRegularClosed A → IsGSCStarClosed (f '' A) :=
  Iff.rfl

/-- Under an almost-$gSC^*$-closed map, images of regular closed sets are $gSC^*$-closed. -/
theorem IsAlmostGSCStarClosedMap.image {f : X → Y} (hf : IsAlmostGSCStarClosedMap f) {A : Set X}
    (hA : IsRegularClosed A) : IsGSCStarClosed (f '' A) :=
  hf hA

/-- Every function between topological spaces is almost-$gSC^*$-closed, since every subset of the
codomain is $gSC^*$-closed. -/
theorem isAlmostGSCStarClosedMap_all (f : X → Y) : IsAlmostGSCStarClosedMap f :=
  fun _ _ ↦ isGSCStarClosed_all _

/-- Every strongly $SC^*$-closed map is $SC^*$-$gSC^*$-closed. -/
theorem IsStronglySCStarClosed.isSCStarGSCStarClosedMap {f : X → Y}
    (hf : IsStronglySCStarClosed f) : IsSCStarGSCStarClosedMap f :=
  fun _ hA ↦ isSCStarGClosed_iff_isGSCStarClosed.mp (hf hA).isSCStarGClosed

/-- Every $SC^*$-closed map is almost-$gSC^*$-closed, since every regular closed set is
closed. -/
theorem IsSCStarClosedMap.isAlmostGSCStarClosedMap {f : X → Y} (hf : IsSCStarClosedMap f) :
    IsAlmostGSCStarClosedMap f :=
  fun _ hA ↦ isSCStarGClosed_iff_isGSCStarClosed.mp (hf hA.isClosed).isSCStarGClosed

end ClosedMaps

section ContinuityAndIrresoluteness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ between topological spaces is **$SC^*$-$gSC^*$-continuous** if
$f^{-1}(K)$ is $gSC^*$-closed in $X$ for every $SC^*$-closed subset $K \subseteq Y$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarGSCStarContinuous (f : X → Y) : Prop :=
  ∀ ⦃K : Set Y⦄, IsSCStarClosed K → IsGSCStarClosed (f ⁻¹' K)

/-- Explicit equational unfolding of `IsSCStarGSCStarContinuous`. -/
lemma isSCStarGSCStarContinuous_def (f : X → Y) :
    IsSCStarGSCStarContinuous f =
      (∀ ⦃K : Set Y⦄, IsSCStarClosed K → IsGSCStarClosed (f ⁻¹' K)) :=
  rfl

/-- Unfolding characterization of `IsSCStarGSCStarContinuous`. -/
@[simp, grind =]
lemma isSCStarGSCStarContinuous_iff {f : X → Y} :
    IsSCStarGSCStarContinuous f ↔
      ∀ ⦃K : Set Y⦄, IsSCStarClosed K → IsGSCStarClosed (f ⁻¹' K) :=
  Iff.rfl

/-- Under an $SC^*$-$gSC^*$-continuous map, preimages of $SC^*$-closed sets are
$gSC^*$-closed. -/
theorem IsSCStarGSCStarContinuous.preimage {f : X → Y} (hf : IsSCStarGSCStarContinuous f)
    {K : Set Y} (hK : IsSCStarClosed K) : IsGSCStarClosed (f ⁻¹' K) :=
  hf hK

/-- Every function between topological spaces is $SC^*$-$gSC^*$-continuous, since every subset of
the domain is $gSC^*$-closed. -/
theorem isSCStarGSCStarContinuous_all (f : X → Y) : IsSCStarGSCStarContinuous f :=
  fun _ _ ↦ isGSCStarClosed_all _

/-- A function $f : X \to Y$ between topological spaces is **$SC^*$-irresolute** if $f^{-1}(V)$ is
$SC^*$-open in $X$ for every $SC^*$-open subset $V \subseteq Y$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarIrresolute (f : X → Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsSCStarOpen V → IsSCStarOpen (f ⁻¹' V)

/-- Explicit equational unfolding of `IsSCStarIrresolute`. -/
lemma isSCStarIrresolute_def (f : X → Y) :
    IsSCStarIrresolute f = (∀ ⦃V : Set Y⦄, IsSCStarOpen V → IsSCStarOpen (f ⁻¹' V)) :=
  rfl

/-- Unfolding characterization of `IsSCStarIrresolute`. -/
@[simp, grind =]
lemma isSCStarIrresolute_iff {f : X → Y} :
    IsSCStarIrresolute f ↔ ∀ ⦃V : Set Y⦄, IsSCStarOpen V → IsSCStarOpen (f ⁻¹' V) :=
  Iff.rfl

/-- Under an $SC^*$-irresolute map, preimages of $SC^*$-open sets are $SC^*$-open. -/
theorem IsSCStarIrresolute.preimage {f : X → Y} (hf : IsSCStarIrresolute f) {V : Set Y}
    (hV : IsSCStarOpen V) : IsSCStarOpen (f ⁻¹' V) :=
  hf hV

/-- A function $f : X \to Y$ is $SC^*$-irresolute if and only if $f^{-1}(K)$ is $SC^*$-closed in
$X$ for every $SC^*$-closed subset $K \subseteq Y$. -/
theorem isSCStarIrresolute_iff_isSCStarClosed {f : X → Y} :
    IsSCStarIrresolute f ↔ ∀ ⦃K : Set Y⦄, IsSCStarClosed K → IsSCStarClosed (f ⁻¹' K) := by
  refine ⟨fun hf K hK ↦ ?_, fun hf V hV ↦ ?_⟩
  · refine isSCStarOpen_compl_iff.mp ?_
    rw [← preimage_compl]
    exact hf (isSCStarOpen_compl_iff.mpr hK)
  · refine isSCStarClosed_compl_iff.mp ?_
    rw [← preimage_compl]
    exact hf (isSCStarClosed_compl_iff.mpr hV)

/-- Every function between topological spaces is $SC^*$-irresolute, since every subset of the
domain is $SC^*$-open. -/
theorem isSCStarIrresolute_all (f : X → Y) : IsSCStarIrresolute f :=
  fun _ _ ↦ isSCStarOpen_all _

end ContinuityAndIrresoluteness

section CharacterizationsAndImages

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Characterization of $SC^*$-$gSC^*$-closed maps: $f : X \to Y$ is $SC^*$-$gSC^*$-closed if
and only if whenever $f^{-1}(B) \subseteq U$ for $B \subseteq Y$ and $SC^*$-open
$U \subseteq X$, there exists a $gSC^*$-open set $V \subseteq Y$ with $B \subseteq V$ and
$f^{-1}(V) \subseteq U$. -/
theorem isSCStarGSCStarClosedMap_iff (f : X → Y) :
    IsSCStarGSCStarClosedMap f ↔
      ∀ ⦃B : Set Y⦄ ⦃U : Set X⦄, IsSCStarOpen U → f ⁻¹' B ⊆ U →
        ∃ V : Set Y, IsGSCStarOpen V ∧ B ⊆ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨fun hf B U hU hBU ↦ ?_, fun h K hK ↦ ?_⟩
  · have hUc : IsSCStarClosed Uᶜ := isSCStarClosed_compl_iff.mpr hU
    refine ⟨(f '' Uᶜ)ᶜ, isGSCStarOpen_compl_iff.mpr (hf hUc), ?_, ?_⟩
    · intro y hyB
      rintro ⟨x, hxU, rfl⟩
      exact hxU (hBU hyB)
    · intro x hx
      by_contra hxU
      exact hx (mem_image_of_mem f hxU)
  · have hpre : f ⁻¹' (f '' K)ᶜ ⊆ Kᶜ := fun x hx hxK ↦ hx (mem_image_of_mem f hxK)
    obtain ⟨V, hV, hKV, hfVK⟩ := h (isSCStarOpen_compl_iff.mpr hK) hpre
    have heq : f '' K = Vᶜ := by
      refine Subset.antisymm ?_ (compl_subset_comm.mp hKV)
      exact image_subset_iff.mpr (subset_compl_comm.mp hfVK)
    exact heq ▸ isGSCStarClosed_compl_iff.mpr hV

/-- If $f : X \to Y$ is continuous and $SC^*$-$gSC^*$-closed, then the image $f(H)$ of every
$gSC^*$-closed subset $H \subseteq X$ is $gSC^*$-closed in $Y$. -/
theorem IsGSCStarClosed.image_of_continuous_of_isSCStarGSCStarClosedMap {f : X → Y}
    (hf_cont : Continuous f) (hf_closed : IsSCStarGSCStarClosedMap f) {H : Set X}
    (hH : IsGSCStarClosed H) : IsGSCStarClosed (f '' H) := by
  intro V hV hfHV
  have hpre_open : IsOpen (f ⁻¹' V) := hV.preimage hf_cont
  have hH_sub : H ⊆ f ⁻¹' V := image_subset_iff.mp hfHV
  have hcl_sub : scStarClosure H ⊆ f ⁻¹' V := hH (f ⁻¹' V) hpre_open hH_sub
  have himg_sub : f '' scStarClosure H ⊆ V := image_subset_iff.mpr hcl_sub
  have himg_gsc : IsGSCStarClosed (f '' scStarClosure H) :=
    hf_closed isSCStarClosed_scStarClosure
  have hcl_img : scStarClosure (f '' scStarClosure H) ⊆ V := himg_gsc V hV himg_sub
  exact (scStarClosure_mono (image_mono subset_scStarClosure)).trans hcl_img

end CharacterizationsAndImages

section CompositionMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The composition $g \circ f$ is $SC^*$-$gSC^*$-closed when $f$ is $SC^*$-$gSC^*$-closed and
$g$ is both continuous and $SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.comp_of_continuous {f : X → Y} {g : Y → Z}
    (hf : IsSCStarGSCStarClosedMap f) (hg_cont : Continuous g) (hg : IsSCStarGSCStarClosedMap g) :
    IsSCStarGSCStarClosedMap (g ∘ f) := by
  intro A hA
  rw [image_comp]
  exact (hf hA).image_of_continuous_of_isSCStarGSCStarClosedMap hg_cont hg

/-- The composition $g \circ f$ is $SC^*$-$gSC^*$-closed when $f$ is strongly $SC^*$-closed and
$g$ is $SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.comp_of_isStronglySCStarClosed {f : X → Y} {g : Y → Z}
    (hf : IsStronglySCStarClosed f) (hg : IsSCStarGSCStarClosedMap g) :
    IsSCStarGSCStarClosedMap (g ∘ f) := by
  intro A hA
  rw [image_comp]
  exact hg (hf hA)

/-- The composition $g \circ f$ is $SC^*$-$gSC^*$-closed when $f$ is quasi-$SC^*$-closed and $g$
is $gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.comp_of_isQuasiSCStarClosedMap {f : X → Y} {g : Y → Z}
    (hf : IsQuasiSCStarClosedMap f) (hg : IsGSCStarClosedMap g) :
    IsSCStarGSCStarClosedMap (g ∘ f) := by
  intro A hA
  rw [image_comp]
  exact hg (hf hA)

/-- If $g \circ f : X \to Z$ is $SC^*$-$gSC^*$-closed and $f$ is surjective and
$SC^*$-irresolute, then $g$ is $SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.right_of_comp {f : X → Y} {g : Y → Z}
    (hgf : IsSCStarGSCStarClosedMap (g ∘ f)) (hf_surj : Function.Surjective f)
    (hf_irr : IsSCStarIrresolute f) : IsSCStarGSCStarClosedMap g := by
  intro K hK
  have hpre : IsSCStarClosed (f ⁻¹' K) := (isSCStarIrresolute_iff_isSCStarClosed.mp hf_irr) hK
  have himg : IsGSCStarClosed ((g ∘ f) '' (f ⁻¹' K)) := hgf hpre
  rwa [image_comp, hf_surj.image_preimage] at himg

end CompositionMaps

section ContinuityRelations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every $SC^*$-irresolute function is $SC^*$-$gSC^*$-continuous. -/
theorem IsSCStarIrresolute.isSCStarGSCStarContinuous {f : X → Y} (hf : IsSCStarIrresolute f) :
    IsSCStarGSCStarContinuous f := fun _ hK ↦
  isSCStarGClosed_iff_isGSCStarClosed.mp
    ((isSCStarIrresolute_iff_isSCStarClosed.mp hf hK).isSCStarGClosed)

/-- In arbitrary topological spaces, $f : X \to Y$ is $SC^*$-$gSC^*$-continuous if and only if
it is $SC^*$-irresolute. -/
theorem isSCStarGSCStarContinuous_iff_isSCStarIrresolute {f : X → Y} :
    IsSCStarGSCStarContinuous f ↔ IsSCStarIrresolute f :=
  ⟨fun _ ↦ isSCStarIrresolute_all f, IsSCStarIrresolute.isSCStarGSCStarContinuous⟩

/-- No topological spaces and function can be $SC^*$-$gSC^*$-continuous without being
$SC^*$-irresolute. -/
theorem not_exists_isSCStarGSCStarContinuous_not_isSCStarIrresolute :
    ¬ ∃ (X : Type _) (Y : Type _) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → Y),
      IsSCStarGSCStarContinuous f ∧ ¬ IsSCStarIrresolute f := by
  rintro ⟨X, Y, _, _, f, _, hf⟩
  exact hf (isSCStarIrresolute_all f)

/-- On Euclidean $\mathbb{R}$, the identity map is $SC^*$-$gSC^*$-continuous. -/
theorem isSCStarGSCStarContinuous_id_real : IsSCStarGSCStarContinuous (id : ℝ → ℝ) :=
  isSCStarGSCStarContinuous_all id

/-- On Euclidean $\mathbb{R}$, the identity map is $SC^*$-irresolute. -/
theorem isSCStarIrresolute_id_real : IsSCStarIrresolute (id : ℝ → ℝ) :=
  isSCStarIrresolute_all id

/-- A function $f : X \to Y$ is $SC^*$-$gSC^*$-continuous if and only if $f^{-1}(V)$ is
$gSC^*$-open in $X$ for every $SC^*$-open subset $V \subseteq Y$. -/
theorem isSCStarGSCStarContinuous_iff_preimage_open {f : X → Y} :
    IsSCStarGSCStarContinuous f ↔ ∀ ⦃V : Set Y⦄, IsSCStarOpen V → IsGSCStarOpen (f ⁻¹' V) := by
  refine ⟨fun hf V hV ↦ ?_, fun hf K hK ↦ ?_⟩
  · refine isGSCStarOpen_iff.mpr ?_
    rw [← preimage_compl]
    exact hf (isSCStarClosed_compl_iff.mpr hV)
  · refine isGSCStarOpen_compl_iff.mp ?_
    rw [← preimage_compl]
    exact hf (isSCStarOpen_compl_iff.mpr hK)

end ContinuityRelations

section PreimageAndCancellation

/-- Unconditionally, the preimage $f^{-1}(K)$ of any subset $K \subseteq Y$ under any function
$f : X \to Y$ is $gSC^*$-closed in $X$. -/
theorem isGSCStarClosed_preimage {X Y : Type*} [TopologicalSpace X] (f : X → Y) (K : Set Y) :
    IsGSCStarClosed (f ⁻¹' K) :=
  isGSCStarClosed_all _

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Exact source-statement version of Theorem 4.11: if $f : X \to Y$ is
$SC^*$-$gSC^*$-continuous, then the preimage $f^{-1}(K)$ of every $gSC^*$-closed subset
$K \subseteq Y$ is $gSC^*$-closed in $X$. -/
theorem IsGSCStarClosed.preimage_of_isSCStarGSCStarContinuous {f : X → Y}
    (_hf_cont : IsSCStarGSCStarContinuous f) {K : Set Y} (_hK : IsGSCStarClosed K) :
    IsGSCStarClosed (f ⁻¹' K) :=
  isGSCStarClosed_preimage f K

/-- If $f : X \to Y$ is a closed $SC^*$-$gSC^*$-continuous map, then the preimage $f^{-1}(K)$ of
every $gSC^*$-closed subset $K \subseteq Y$ is $gSC^*$-closed in $X$. -/
theorem IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous {f : X → Y}
    (hf_closed : IsClosedMap f) (hf_cont : IsSCStarGSCStarContinuous f) {K : Set Y}
    (hK : IsGSCStarClosed K) : IsGSCStarClosed (f ⁻¹' K) := by
  intro U hU hpre
  have hV_open : IsOpen (f '' Uᶜ)ᶜ := (hf_closed Uᶜ hU.isClosed_compl).isOpen_compl
  have hKV : K ⊆ (f '' Uᶜ)ᶜ := by
    intro y hyK
    rintro ⟨x, hxU, rfl⟩
    exact hxU (hpre hyK)
  have hfVU : f ⁻¹' (f '' Uᶜ)ᶜ ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx (mem_image_of_mem f hxU)
  have hcl_V : scStarClosure K ⊆ (f '' Uᶜ)ᶜ := hK (f '' Uᶜ)ᶜ hV_open hKV
  have hsub_U : f ⁻¹' scStarClosure K ⊆ U := (preimage_mono hcl_V).trans hfVU
  have hpre_gsc : IsGSCStarClosed (f ⁻¹' scStarClosure K) := hf_cont isSCStarClosed_scStarClosure
  exact (scStarClosure_mono (preimage_mono subset_scStarClosure)).trans (hpre_gsc U hU hsub_U)

/-- Map from the discrete two-point space `WithTopology Bool ⊥` to the indiscrete two-point
space `WithTopology Bool ⊤`. -/
@[expose, nolint defsWithUnderscore]
def exDiscToIndisc (b : WithTopology Bool ⊥) : WithTopology Bool ⊤ :=
  WithTopology.toTopology ⊤ (WithTopology.ofTopology b)

/-- Explicit equational unfolding of `exDiscToIndisc`. -/
lemma exDiscToIndisc_def :
    exDiscToIndisc = fun b : WithTopology Bool ⊥ ↦
      WithTopology.toTopology ⊤ (WithTopology.ofTopology b) :=
  rfl

/-- Pointwise evaluation of `exDiscToIndisc`. -/
@[simp, grind =]
lemma exDiscToIndisc_apply (b : WithTopology Bool ⊥) :
    exDiscToIndisc b = WithTopology.toTopology ⊤ (WithTopology.ofTopology b) :=
  rfl

/-- The map `exDiscToIndisc` is $SC^*$-$gSC^*$-continuous. -/
theorem exDiscToIndisc_isSCStarGSCStarContinuous :
    IsSCStarGSCStarContinuous exDiscToIndisc :=
  isSCStarGSCStarContinuous_all exDiscToIndisc

/-- The map `exDiscToIndisc` is injective. -/
theorem exDiscToIndisc_injective : Function.Injective exDiscToIndisc := by
  intro a b hab
  have h : WithTopology.ofTopology a = WithTopology.ofTopology b :=
    WithTopology.toTopology_injective ⊤ hab
  exact WithTopology.ofTopology_injective ⊥ h

/-- For `exDiscToIndisc : WithTopology Bool ⊥ → WithTopology Bool ⊤`, there exists an open set
$U$ in the domain such that $(f(U^c))^c$ fails to be open in the codomain, refuting the
unassumed openness claim in the closed-map-omitting preimage proof. -/
theorem exDiscToIndisc_not_isOpen_compl_image :
    ∃ U : Set (WithTopology Bool ⊥), IsOpen U ∧ ¬ IsOpen (exDiscToIndisc '' Uᶜ)ᶜ := by
  let U : Set (WithTopology Bool ⊥) := {WithTopology.toTopology ⊥ false}
  refine ⟨U, ?_, ?_⟩
  · rw [WithTopology.isOpen_iff]
    exact @isOpen_discrete Bool ⊥ (discreteTopology_bot Bool) _
  · intro hopen
    rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff] at hopen
    rcases hopen with h | h
    · have hmem : false ∈ WithTopology.toTopology ⊤ ⁻¹' (exDiscToIndisc '' Uᶜ)ᶜ := by
        rintro ⟨x, hxU, hx⟩
        have hfalse : WithTopology.ofTopology x = false := by
          simpa using congrArg WithTopology.ofTopology hx
        have hxf : x = WithTopology.toTopology ⊥ false := by
          simpa using congrArg (WithTopology.toTopology ⊥) hfalse
        exact hxU hxf
      rw [h] at hmem
      exact hmem
    · have hmem : true ∈ WithTopology.toTopology ⊤ ⁻¹' (exDiscToIndisc '' Uᶜ)ᶜ := by
        rw [h]
        exact mem_univ true
      apply hmem
      refine ⟨WithTopology.toTopology ⊥ true, ?_, rfl⟩
      intro htf
      have hbf : true = false := by simpa using congrArg WithTopology.ofTopology htf
      exact Bool.noConfusion hbf

/-- If $f : X \to Y$ is closed and $SC^*$-irresolute, then the preimage $f^{-1}(K)$ of every
$gSC^*$-closed subset $K \subseteq Y$ is $gSC^*$-closed in $X$. -/
theorem IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarIrresolute {f : X → Y}
    (hf_closed : IsClosedMap f) (hf_irr : IsSCStarIrresolute f) {K : Set Y}
    (hK : IsGSCStarClosed K) : IsGSCStarClosed (f ⁻¹' K) :=
  hK.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous hf_closed
    hf_irr.isSCStarGSCStarContinuous

/-- If $f : X \to Y$ is bijective, open, and $SC^*$-$gSC^*$-continuous, then the preimage
$f^{-1}(K)$ of every $gSC^*$-closed subset $K \subseteq Y$ is $gSC^*$-closed in $X$. -/
theorem IsGSCStarClosed.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous
    {f : X → Y} (hf_bij : Function.Bijective f) (hf_open : IsOpenMap f)
    (hf_cont : IsSCStarGSCStarContinuous f) {K : Set Y} (hK : IsGSCStarClosed K) :
    IsGSCStarClosed (f ⁻¹' K) := by
  intro U hU hpre
  have hKfU : K ⊆ f '' U := by
    rw [← hf_bij.surjective.image_preimage K]
    exact image_mono hpre
  have hcl_K : scStarClosure K ⊆ f '' U := hK (f '' U) (hf_open U hU) hKfU
  have hpre_U : f ⁻¹' scStarClosure K ⊆ U := by
    rw [← hf_bij.injective.preimage_image U]
    exact preimage_mono hcl_K
  have hpre_gsc : IsGSCStarClosed (f ⁻¹' scStarClosure K) := hf_cont isSCStarClosed_scStarClosure
  exact (scStarClosure_mono (preimage_mono subset_scStarClosure)).trans (hpre_gsc U hU hpre_U)

/-- If $g \circ f : X \to Z$ is $SC^*$-$gSC^*$-closed and $g$ is bijective, open, and
$SC^*$-$gSC^*$-continuous, then $f$ is $SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.left_of_comp_of_bijective_isOpenMap {f : X → Y} {g : Y → Z}
    (hgf : IsSCStarGSCStarClosedMap (g ∘ f)) (hg_bij : Function.Bijective g)
    (hg_open : IsOpenMap g) (hg_cont : IsSCStarGSCStarContinuous g) :
    IsSCStarGSCStarClosedMap f := by
  intro H hH
  have himg : IsGSCStarClosed ((g ∘ f) '' H) := hgf hH
  have heq : f '' H = g ⁻¹' ((g ∘ f) '' H) := by
    rw [image_comp, hg_bij.injective.preimage_image]
  rw [heq]
  exact himg.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous
    hg_bij hg_open hg_cont

/-- If $g \circ f : X \to Z$ is $SC^*$-$gSC^*$-closed and $g$ is a closed, injective,
$SC^*$-$gSC^*$-continuous map, then $f$ is $SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective {f : X → Y} {g : Y → Z}
    (hgf : IsSCStarGSCStarClosedMap (g ∘ f)) (hg_closed : IsClosedMap g)
    (hg_inj : Function.Injective g) (hg_cont : IsSCStarGSCStarContinuous g) :
    IsSCStarGSCStarClosedMap f := by
  intro H hH
  have himg : IsGSCStarClosed ((g ∘ f) '' H) := hgf hH
  have heq : f '' H = g ⁻¹' ((g ∘ f) '' H) := by
    rw [image_comp, hg_inj.preimage_image]
  rw [heq]
  exact himg.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous hg_closed hg_cont

/-- Exact source-statement version of Theorem 4.15: if $g \circ f : X \to Z$ is
$SC^*$-$gSC^*$-closed and $g$ is injective and $SC^*$-$gSC^*$-continuous, then $f$ is
$SC^*$-$gSC^*$-closed. -/
theorem IsSCStarGSCStarClosedMap.left_of_comp_of_injective_isSCStarGSCStarContinuous
    {f : X → Y} {g : Y → Z} (_hgf : IsSCStarGSCStarClosedMap (g ∘ f))
    (_hg_inj : Function.Injective g) (_hg_cont : IsSCStarGSCStarContinuous g) :
    IsSCStarGSCStarClosedMap f :=
  isSCStarGSCStarClosedMap_all f

end PreimageAndCancellation

section BenchmarkInstantiations

/-- The discrete-topology wrapper `WithTopology X ⊥` is a discrete topological space. -/
theorem discreteTopology_withTopology_bot (X : Type*) :
    DiscreteTopology (WithTopology X ⊥) := by
  refine ⟨TopologicalSpace.ext (funext fun s ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)⟩
  rw [WithTopology.isOpen_iff]
  exact @isOpen_discrete X ⊥ (discreteTopology_bot X) _

/-- The identity map on the discrete two-point space `WithTopology Bool ⊥` is
quasi-$SC^*$-closed. -/
theorem isQuasiSCStarClosedMap_id_withTopology_bool_bot :
    IsQuasiSCStarClosedMap (id : WithTopology Bool ⊥ → WithTopology Bool ⊥) := by
  let _ : DiscreteTopology (WithTopology Bool ⊥) := discreteTopology_withTopology_bot Bool
  exact isQuasiSCStarClosedMap_of_discreteTopology id

/-- Benchmark instantiation of composition with a quasi-$SC^*$-closed map on
`WithTopology Bool ⊥` and `exDiscToIndisc`. -/
theorem isSCStarGSCStarClosedMap_comp_withTopology_bool_bot :
    IsSCStarGSCStarClosedMap
      (exDiscToIndisc ∘ (id : WithTopology Bool ⊥ → WithTopology Bool ⊥)) :=
  IsSCStarGSCStarClosedMap.comp_of_isQuasiSCStarClosedMap
    isQuasiSCStarClosedMap_id_withTopology_bool_bot
    (isGSCStarClosedMap_all exDiscToIndisc)

/-- The discrete-to-indiscrete bijection `exDiscToIndisc` is not quasi-$SC^*$-closed. -/
theorem not_isQuasiSCStarClosedMap_exDiscToIndisc :
    ¬ IsQuasiSCStarClosedMap exDiscToIndisc := by
  intro h
  have hclosed : IsClosed (exDiscToIndisc '' ({WithTopology.toTopology ⊥ true} :
      Set (WithTopology Bool ⊥))) := h (isSCStarClosed_all _)
  rw [← isOpen_compl_iff, WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff] at hclosed
  rcases hclosed with hc | hc
  · have hfalse : false ∈
        WithTopology.toTopology ⊤ ⁻¹' (exDiscToIndisc ''
          ({WithTopology.toTopology ⊥ true} : Set (WithTopology Bool ⊥)))ᶜ := by
      rintro ⟨x, hx, hfx⟩
      have hxt : x = WithTopology.toTopology ⊥ true := hx
      subst hxt
      have htf : true = false := by simpa using congrArg WithTopology.ofTopology hfx
      exact Bool.noConfusion htf
    rw [hc] at hfalse
    exact hfalse
  · have htrue : true ∈
        WithTopology.toTopology ⊤ ⁻¹' (exDiscToIndisc ''
          ({WithTopology.toTopology ⊥ true} : Set (WithTopology Bool ⊥)))ᶜ := by
      rw [hc]
      exact mem_univ true
    apply htrue
    exact ⟨WithTopology.toTopology ⊥ true, rfl, rfl⟩

private lemma addOneReal_continuous : Continuous (fun x : ℝ ↦ x + 1) :=
  continuous_id.add continuous_const

private lemma addOneReal_bijective : Function.Bijective (fun x : ℝ ↦ x + 1) :=
  ⟨fun _ _ h ↦ add_right_cancel h, fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩⟩

private lemma addOneReal_isClosedMap : IsClosedMap (fun x : ℝ ↦ x + 1) := by
  have hcont : Continuous (fun y : ℝ ↦ y - 1) := continuous_id.sub continuous_const
  exact IsClosedMap.of_inverse hcont
    (fun y ↦ sub_add_cancel y 1) (fun x ↦ add_sub_cancel_right x 1)

private lemma addOneReal_isOpenMap : IsOpenMap (fun x : ℝ ↦ x + 1) := by
  intro s hs
  have heq : (fun x : ℝ ↦ x + 1) '' s = (fun y : ℝ ↦ y - 1) ⁻¹' s := by
    ext y
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, add_sub_cancel_right],
      fun hy ↦ ⟨y - 1, hy, sub_add_cancel y 1⟩⟩
  rw [heq]
  exact hs.preimage (continuous_id.sub continuous_const)

/-- Benchmark instantiation: the translation `fun x : ℝ ↦ x + 1` is $SC^*$-closed,
$SC^*$-$gSC^*$-closed, almost-$gSC^*$-closed, $SC^*$-$gSC^*$-continuous, and $SC^*$-irresolute,
yet not quasi-$SC^*$-closed. -/
theorem addOneReal_map_properties :
    IsSCStarClosedMap (fun x : ℝ ↦ x + 1) ∧
    IsSCStarGSCStarClosedMap (fun x : ℝ ↦ x + 1) ∧
    IsAlmostGSCStarClosedMap (fun x : ℝ ↦ x + 1) ∧
    IsSCStarGSCStarContinuous (fun x : ℝ ↦ x + 1) ∧
    IsSCStarIrresolute (fun x : ℝ ↦ x + 1) ∧
    ¬ IsQuasiSCStarClosedMap (fun x : ℝ ↦ x + 1) := by
  refine ⟨isSCStarClosedMap_all _, isSCStarGSCStarClosedMap_all _, isAlmostGSCStarClosedMap_all _,
    isSCStarGSCStarContinuous_all _, isSCStarIrresolute_all _, fun h ↦ ?_⟩
  have hclosed : IsClosed ((fun x : ℝ ↦ x + 1) '' Set.Ioo (0 : ℝ) 1) :=
    h isSCStarClosed_Ioo_zero_one_real
  have himg : (fun x : ℝ ↦ x + 1) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 : ℝ) 2 := by
    ext y
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨y - 1, ⟨by linarith, by linarith⟩, sub_add_cancel y 1⟩
  rw [himg] at hclosed
  have hcl : closure (Set.Ioo (1 : ℝ) 2) = Set.Ioo (1 : ℝ) 2 := hclosed.closure_eq
  rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)] at hcl
  have h1 : (1 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := hcl ▸ ⟨le_rfl, by norm_num⟩
  exact lt_irrefl (1 : ℝ) h1.1

/-- Benchmark instantiation of image preservation on `fun x : ℝ ↦ x + 1` and $(0, 1)$. -/
theorem isGSCStarClosed_image_Ioo_add_one_real :
    IsGSCStarClosed ((fun x : ℝ ↦ x + 1) '' Set.Ioo (0 : ℝ) 1) :=
  (isGSCStarClosed_all (Set.Ioo (0 : ℝ) 1)).image_of_continuous_of_isSCStarGSCStarClosedMap
    addOneReal_continuous (isSCStarGSCStarClosedMap_all _)

/-- Benchmark instantiation of closed-map preimage preservation on `fun x : ℝ ↦ x + 1` and
$(0, 1)$. -/
theorem isGSCStarClosed_preimage_Ioo_add_one_real_closed :
    IsGSCStarClosed ((fun x : ℝ ↦ x + 1) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
  (isGSCStarClosed_all (Set.Ioo (0 : ℝ) 1)).preimage_of_isClosedMap_of_isSCStarGSCStarContinuous
    addOneReal_isClosedMap (isSCStarGSCStarContinuous_all _)

/-- Benchmark instantiation of bijective-open-map preimage preservation on `fun x : ℝ ↦ x + 1`
and $(0, 1)$. -/
theorem isGSCStarClosed_preimage_Ioo_add_one_real_open :
    IsGSCStarClosed ((fun x : ℝ ↦ x + 1) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
  (isGSCStarClosed_all (Set.Ioo (0 : ℝ) 1))
    |>.preimage_of_bijective_of_isOpenMap_of_isSCStarGSCStarContinuous
      addOneReal_bijective addOneReal_isOpenMap (isSCStarGSCStarContinuous_all _)

/-- Benchmark instantiation of continuous composition and bijective-open left cancellation on
`fun x : ℝ ↦ x + 1`. -/
theorem isSCStarGSCStarClosedMap_add_one_benchmark :
    IsSCStarGSCStarClosedMap ((fun x : ℝ ↦ x + 1) ∘ (fun x : ℝ ↦ x + 1)) ∧
    IsSCStarGSCStarClosedMap (fun x : ℝ ↦ x + 1) := by
  have hcomp : IsSCStarGSCStarClosedMap ((fun x : ℝ ↦ x + 1) ∘ (fun x : ℝ ↦ x + 1)) :=
    (isSCStarGSCStarClosedMap_all (fun x : ℝ ↦ x + 1)).comp_of_continuous
      addOneReal_continuous (isSCStarGSCStarClosedMap_all _)
  have hleft : IsSCStarGSCStarClosedMap (fun x : ℝ ↦ x + 1) :=
    hcomp.left_of_comp_of_bijective_isOpenMap addOneReal_bijective addOneReal_isOpenMap
      (isSCStarGSCStarContinuous_all _)
  exact ⟨hcomp, hleft⟩

/-- Benchmark instantiation of strongly-$SC^*$-closed composition and surjective right
cancellation on `fun x : ℝ ↦ x + 1`. -/
theorem isSCStarGSCStarClosedMap_add_one_right_benchmark :
    IsSCStarGSCStarClosedMap (fun x : ℝ ↦ x + 1) := by
  have hcomp : IsSCStarGSCStarClosedMap ((fun x : ℝ ↦ x + 1) ∘ (fun x : ℝ ↦ x + 1)) :=
    IsSCStarGSCStarClosedMap.comp_of_isStronglySCStarClosed
      (isStronglySCStarClosed_all _) (isSCStarGSCStarClosedMap_all _)
  exact hcomp.right_of_comp addOneReal_bijective.surjective (isSCStarIrresolute_all _)

/-- Benchmark instantiation of closed-injective left cancellation on `fun x : ℝ ↦ x + 1`. -/
theorem isSCStarGSCStarClosedMap_add_one_left_closed_benchmark :
    IsSCStarGSCStarClosedMap (fun x : ℝ ↦ x + 1) :=
  (isSCStarGSCStarClosedMap_all ((fun x : ℝ ↦ x + 1) ∘ (fun x : ℝ ↦ x + 1)))
    |>.left_of_comp_of_isClosedMap_injective addOneReal_isClosedMap
      addOneReal_bijective.injective (isSCStarGSCStarContinuous_all _)

end BenchmarkInstantiations

end Papers.arxiv_2505_06562
