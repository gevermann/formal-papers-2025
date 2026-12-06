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

public import Papers.arxiv_2505_06562.SCStarNormal

/-!
# Functions Associated with $SC^*$-Normal Spaces

This module formalizes Section 3 ("Functions Associated with $SC^*$-Normal Spaces") of Tomar,
Zulfeqarr, and Sharma ("SC*-Normal spaces and some functions", arXiv:2505.06562v1), in Lean with
standard axioms:

1. **Regular and completely continuous mappings**: `IsRMap`, `IsCompletelyContinuous`, and
   `IsRCContinuous`, together with the implications `IsCompletelyContinuous.isRMap` and
   `IsCompletelyContinuous.continuous`, the equivalence `isRMap_iff_isRCContinuous`, and Euclidean
   $\mathbb{R}$ witnesses showing that `id : ℝ → ℝ` is an $R$-map and $rc$-continuous without
   being completely continuous (using the open non-regular-open set $(0, 1) \cup (1, 2)$).
2. **Strongly $SC^*$-open, strongly $SC^*$-closed, and almost $SC^*$-irresolute mappings**:
   `IsStronglySCStarOpen`, `IsStronglySCStarClosed`, `IsSCStarNhds`, and
   `IsAlmostSCStarIrresolute`, the neighborhood characterization
   `isSCStarNhds_iff_mem_scStarInterior`, and the unconditional collapse theorems
   `isStronglySCStarOpen_all`, `isStronglySCStarClosed_all`, and `isAlmostSCStarIrresolute_all`.
3. **Structural characterizations and statement repair**: `isStronglySCStarClosed_iff`,
   `isAlmostSCStarIrresolute_iff_preimage_subset`, and the repaired closure-image characterization
   `isAlmostSCStarIrresolute_iff_image_scStarClosure`, together with the counterexample
   `not_scStarClosure_subset_scStarClosure_image_const_real` refuting the literal source formula.
4. **Preservation of $SC^*$-normality**:
   `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_almostSCStarIrresolute_surjective`
   (matching the exact source hypotheses),
   `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective` (strictly generalizing the
   source statement by omitting `IsAlmostSCStarIrresolute`),
   `isSCStarNormalSpace_of_stronglySCStarClosed_continuous_surjective`, and concrete benchmark
   instantiations on the translation $x \mapsto x + 1$ on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2505_06562.IsRMap`, `Papers.arxiv_2505_06562.IsCompletelyContinuous`,
  `Papers.arxiv_2505_06562.IsRCContinuous`: regular-open preimage, open-to-regular-open, and
  regular-closed preimage continuity properties, with `IsCompletelyContinuous.isRMap`,
  `IsCompletelyContinuous.continuous`, `isRMap_iff_isRCContinuous`, and Euclidean witnesses.
- `Papers.arxiv_2505_06562.IsStronglySCStarOpen`,
  `Papers.arxiv_2505_06562.IsStronglySCStarClosed`,
  `Papers.arxiv_2505_06562.IsSCStarNhds`,
  `Papers.arxiv_2505_06562.IsAlmostSCStarIrresolute`: strongly $SC^*$-open/closed maps,
  $SC^*$-neighborhoods, almost $SC^*$-irresolute maps, `isSCStarNhds_iff_mem_scStarInterior`, and
  universal collapse lemmas.
- `Papers.arxiv_2505_06562.isStronglySCStarClosed_iff`: characterization of strongly
  $SC^*$-closed maps via $SC^*$-open supersets of preimages.
- `Papers.arxiv_2505_06562.isAlmostSCStarIrresolute_iff_preimage_subset`,
  `Papers.arxiv_2505_06562.isAlmostSCStarIrresolute_iff_image_scStarClosure`: structural
  characterizations of almost $SC^*$-irresolute maps, together with
  `Papers.arxiv_2505_06562.not_scStarClosure_subset_scStarClosure_image_const_real`.
- In `Papers.arxiv_2505_06562`:
  `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_almostSCStarIrresolute_surjective`,
  `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective`,
  `isSCStarNormalSpace_of_stronglySCStarClosed_continuous_surjective`:
  preservation of $SC^*$-normality under surjective continuous strongly $SC^*$-open and strongly
  $SC^*$-closed maps, with benchmark instantiations on `fun x : ℝ ↦ x + 1`.

## Source correspondence

- Definition 3.1: `IsRMap`, `isRMap_def`, `isRMap_iff`, `IsCompletelyContinuous`,
  `isCompletelyContinuous_def`, `isCompletelyContinuous_iff`, `IsRCContinuous`,
  `isRCContinuous_def`, `isRCContinuous_iff`, `IsCompletelyContinuous.isRMap`,
  `IsCompletelyContinuous.continuous`, `isRMap_iff_isRCContinuous`,
  `not_isCompletelyContinuous_id_real`.
- Definition 3.2: `IsStronglySCStarOpen`, `isStronglySCStarOpen_def`,
  `isStronglySCStarOpen_iff`, `IsStronglySCStarClosed`, `isStronglySCStarClosed_def`,
  `isStronglySCStarClosed_iff_forall`, `IsSCStarNhds`, `isSCStarNhds_def`, `isSCStarNhds_iff`,
  `isSCStarNhds_iff_mem_scStarInterior`, `IsAlmostSCStarIrresolute`,
  `isAlmostSCStarIrresolute_def`, `isAlmostSCStarIrresolute_iff`, `isStronglySCStarOpen_all`,
  `isStronglySCStarClosed_all`, `isAlmostSCStarIrresolute_all`.
- Theorem 3.3: `isStronglySCStarClosed_iff`.
- Lemma 3.4: `isAlmostSCStarIrresolute_iff_preimage_subset`.
- Theorem 3.5: `isAlmostSCStarIrresolute_iff_image_scStarClosure` (repaired),
  `not_scStarClosure_subset_scStarClosure_image_const_real`,
  `exists_isAlmostSCStarIrresolute_not_scStarClosure_subset_real`.
- Theorem 3.6:
  `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_almostSCStarIrresolute_surjective`
  (exact source hypotheses), `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective`
  (strictly generalized by omitting `IsAlmostSCStarIrresolute`),
  `isSCStarNormalSpace_real_via_stronglySCStarOpen_add_one`.
- Theorem 3.7: `isSCStarNormalSpace_of_stronglySCStarClosed_continuous_surjective`,
  `isSCStarNormalSpace_real_via_stronglySCStarClosed_add_one`.

## Formalization Notes

1. Theorem 3.5 omits the image map $f$ on the left-hand side of its literal inclusion
   $SC^*\text{-}\mathrm{cl}(U) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$, which is ill-typed for
   $X \neq Y$ and false on $\mathbb{R}$ (`not_scStarClosure_subset_scStarClosure_image_const_real`).
   The repaired characterization `isAlmostSCStarIrresolute_iff_image_scStarClosure` restores $f$ on
   the left-hand side ($f(SC^*\text{-}\mathrm{cl}(U)) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$).
2. Theorem 3.6 assumes `IsAlmostSCStarIrresolute f` in its statement, which is redundant
   (`isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective`). Both the 1:1 literal
   statement and the stronger generalization are formalized.
-/

public section

namespace Papers.arxiv_2505_06562

open Set
open TopologicalSpace (IsRegularOpen IsRegularClosed
  isRegularOpen_compl_iff_isRegularClosed isRegularClosed_compl_iff_isRegularOpen
  not_isRegularOpen_Ioo_union_Ioo)

section RegularMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ between topological spaces is an **$R$-map** if the preimage
$f^{-1}(V)$ is regular open in $X$ for every regular open subset $V \subseteq Y$. -/
@[expose, nolint defsWithUnderscore]
def IsRMap (f : X → Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsRegularOpen V → IsRegularOpen (f ⁻¹' V)

/-- Explicit equational unfolding of `IsRMap`. -/
lemma isRMap_def (f : X → Y) :
    IsRMap f = (∀ ⦃V : Set Y⦄, IsRegularOpen V → IsRegularOpen (f ⁻¹' V)) :=
  rfl

/-- Unfolding characterization of `IsRMap`. -/
@[simp, grind =]
lemma isRMap_iff {f : X → Y} :
    IsRMap f ↔ ∀ ⦃V : Set Y⦄, IsRegularOpen V → IsRegularOpen (f ⁻¹' V) :=
  Iff.rfl

/-- Under an $R$-map, preimages of regular open sets are regular open. -/
theorem IsRMap.preimage {f : X → Y} (hf : IsRMap f) {V : Set Y} (hV : IsRegularOpen V) :
    IsRegularOpen (f ⁻¹' V) :=
  hf hV

/-- A function $f : X \to Y$ between topological spaces is **completely continuous** if the
preimage $f^{-1}(V)$ is regular open in $X$ for every open subset $V \subseteq Y$. -/
@[expose, nolint defsWithUnderscore]
def IsCompletelyContinuous (f : X → Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → IsRegularOpen (f ⁻¹' V)

/-- Explicit equational unfolding of `IsCompletelyContinuous`. -/
lemma isCompletelyContinuous_def (f : X → Y) :
    IsCompletelyContinuous f = (∀ ⦃V : Set Y⦄, IsOpen V → IsRegularOpen (f ⁻¹' V)) :=
  rfl

/-- Unfolding characterization of `IsCompletelyContinuous`. -/
@[simp, grind =]
lemma isCompletelyContinuous_iff {f : X → Y} :
    IsCompletelyContinuous f ↔ ∀ ⦃V : Set Y⦄, IsOpen V → IsRegularOpen (f ⁻¹' V) :=
  Iff.rfl

/-- Under a completely continuous function, preimages of open sets are regular open. -/
theorem IsCompletelyContinuous.preimage {f : X → Y} (hf : IsCompletelyContinuous f) {V : Set Y}
    (hV : IsOpen V) : IsRegularOpen (f ⁻¹' V) :=
  hf hV

/-- A function $f : X \to Y$ between topological spaces is **$rc$-continuous** if the preimage
$f^{-1}(F)$ is regular closed in $X$ for every regular closed subset $F \subseteq Y$. -/
@[expose, nolint defsWithUnderscore]
def IsRCContinuous (f : X → Y) : Prop :=
  ∀ ⦃F : Set Y⦄, IsRegularClosed F → IsRegularClosed (f ⁻¹' F)

/-- Explicit equational unfolding of `IsRCContinuous`. -/
lemma isRCContinuous_def (f : X → Y) :
    IsRCContinuous f = (∀ ⦃F : Set Y⦄, IsRegularClosed F → IsRegularClosed (f ⁻¹' F)) :=
  rfl

/-- Unfolding characterization of `IsRCContinuous`. -/
@[simp, grind =]
lemma isRCContinuous_iff {f : X → Y} :
    IsRCContinuous f ↔ ∀ ⦃F : Set Y⦄, IsRegularClosed F → IsRegularClosed (f ⁻¹' F) :=
  Iff.rfl

/-- Under an $rc$-continuous function, preimages of regular closed sets are regular closed. -/
theorem IsRCContinuous.preimage {f : X → Y} (hf : IsRCContinuous f) {F : Set Y}
    (hF : IsRegularClosed F) : IsRegularClosed (f ⁻¹' F) :=
  hf hF

/-- Every completely continuous function is an $R$-map, since every regular open set is open. -/
theorem IsCompletelyContinuous.isRMap {f : X → Y} (hf : IsCompletelyContinuous f) : IsRMap f :=
  fun _ hV ↦ hf hV.isOpen

/-- Every completely continuous function is continuous, since every regular open set is open. -/
theorem IsCompletelyContinuous.continuous {f : X → Y} (hf : IsCompletelyContinuous f) :
    Continuous f :=
  continuous_def.mpr fun _ hV ↦ (hf hV).isOpen

/-- A function $f : X \to Y$ is an $R$-map if and only if it is $rc$-continuous. -/
theorem isRMap_iff_isRCContinuous {f : X → Y} : IsRMap f ↔ IsRCContinuous f := by
  refine ⟨fun hf F hF ↦ ?_, fun hf V hV ↦ ?_⟩
  · have hFc : IsRegularOpen Fᶜ := isRegularOpen_compl_iff_isRegularClosed.mpr hF
    exact isRegularOpen_compl_iff_isRegularClosed.mp (hf hFc)
  · have hVc : IsRegularClosed Vᶜ := isRegularClosed_compl_iff_isRegularOpen.mpr hV
    exact isRegularClosed_compl_iff_isRegularOpen.mp (hf hVc)

/-- Every completely continuous function is $rc$-continuous. -/
theorem IsCompletelyContinuous.isRCContinuous {f : X → Y} (hf : IsCompletelyContinuous f) :
    IsRCContinuous f :=
  isRMap_iff_isRCContinuous.mp hf.isRMap

end RegularMaps

section RegularMapWitnesses

/-- Every constant function between topological spaces is completely continuous. -/
theorem isCompletelyContinuous_const (X : Type*) {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (y : Y) : IsCompletelyContinuous (fun _ : X ↦ y) := by
  intro V _
  by_cases hy : y ∈ V
  · simp [preimage_const_of_mem hy]
  · simp [preimage_const_of_notMem hy]

/-- The identity map on any topological space is an $R$-map. -/
theorem isRMap_id (X : Type*) [TopologicalSpace X] : IsRMap (id : X → X) :=
  fun _ hV ↦ hV

/-- The identity map on any topological space is $rc$-continuous. -/
theorem isRCContinuous_id (X : Type*) [TopologicalSpace X] : IsRCContinuous (id : X → X) :=
  fun _ hF ↦ hF

/-- On Euclidean $\mathbb{R}$, the identity map is an $R$-map. -/
theorem isRMap_id_real : IsRMap (id : ℝ → ℝ) :=
  isRMap_id ℝ

/-- On Euclidean $\mathbb{R}$, the identity map is $rc$-continuous. -/
theorem isRCContinuous_id_real : IsRCContinuous (id : ℝ → ℝ) :=
  isRCContinuous_id ℝ

/-- On Euclidean $\mathbb{R}$, the identity map is not completely continuous, because the open set
$(0, 1) \cup (1, 2)$ is not regular open. -/
theorem not_isCompletelyContinuous_id_real : ¬ IsCompletelyContinuous (id : ℝ → ℝ) := by
  intro h
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) := isOpen_Ioo.union isOpen_Ioo
  exact not_isRegularOpen_Ioo_union_Ioo (h hopen)

/-- There exists a function $\mathbb{R} \to \mathbb{R}$ that is an $R$-map and $rc$-continuous
without being completely continuous. -/
theorem exists_isRMap_and_isRCContinuous_not_isCompletelyContinuous_real :
    ∃ f : ℝ → ℝ, IsRMap f ∧ IsRCContinuous f ∧ ¬ IsCompletelyContinuous f :=
  ⟨id, isRMap_id_real, isRCContinuous_id_real, not_isCompletelyContinuous_id_real⟩

end RegularMapWitnesses

section SCStarMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A function $f : X \to Y$ between topological spaces is **strongly $SC^*$-open** if $f(U)$ is
$SC^*$-open in $Y$ for every $SC^*$-open subset $U \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsStronglySCStarOpen (f : X → Y) : Prop :=
  ∀ ⦃U : Set X⦄, IsSCStarOpen U → IsSCStarOpen (f '' U)

/-- Explicit equational unfolding of `IsStronglySCStarOpen`. -/
lemma isStronglySCStarOpen_def (f : X → Y) :
    IsStronglySCStarOpen f = (∀ ⦃U : Set X⦄, IsSCStarOpen U → IsSCStarOpen (f '' U)) :=
  rfl

/-- Unfolding characterization of `IsStronglySCStarOpen`. -/
@[simp, grind =]
lemma isStronglySCStarOpen_iff {f : X → Y} :
    IsStronglySCStarOpen f ↔ ∀ ⦃U : Set X⦄, IsSCStarOpen U → IsSCStarOpen (f '' U) :=
  Iff.rfl

/-- Under a strongly $SC^*$-open map, images of $SC^*$-open sets are $SC^*$-open. -/
theorem IsStronglySCStarOpen.image {f : X → Y} (hf : IsStronglySCStarOpen f) {U : Set X}
    (hU : IsSCStarOpen U) : IsSCStarOpen (f '' U) :=
  hf hU

/-- Every function between topological spaces is strongly $SC^*$-open, since every subset is
$SC^*$-open. -/
theorem isStronglySCStarOpen_all (f : X → Y) : IsStronglySCStarOpen f :=
  fun _ _ ↦ isSCStarOpen_all _

/-- A function $f : X \to Y$ between topological spaces is **strongly $SC^*$-closed** if $f(F)$
is $SC^*$-closed in $Y$ for every $SC^*$-closed subset $F \subseteq X$. -/
@[expose, nolint defsWithUnderscore]
def IsStronglySCStarClosed (f : X → Y) : Prop :=
  ∀ ⦃F : Set X⦄, IsSCStarClosed F → IsSCStarClosed (f '' F)

/-- Explicit equational unfolding of `IsStronglySCStarClosed`. -/
lemma isStronglySCStarClosed_def (f : X → Y) :
    IsStronglySCStarClosed f = (∀ ⦃F : Set X⦄, IsSCStarClosed F → IsSCStarClosed (f '' F)) :=
  rfl

/-- Definitional unfolding characterization of `IsStronglySCStarClosed`. -/
@[simp, grind =]
lemma isStronglySCStarClosed_iff_forall {f : X → Y} :
    IsStronglySCStarClosed f ↔ ∀ ⦃F : Set X⦄, IsSCStarClosed F → IsSCStarClosed (f '' F) :=
  Iff.rfl

/-- Under a strongly $SC^*$-closed map, images of $SC^*$-closed sets are $SC^*$-closed. -/
theorem IsStronglySCStarClosed.image {f : X → Y} (hf : IsStronglySCStarClosed f) {F : Set X}
    (hF : IsSCStarClosed F) : IsSCStarClosed (f '' F) :=
  hf hF

/-- Every function between topological spaces is strongly $SC^*$-closed, since every subset is
$SC^*$-closed. -/
theorem isStronglySCStarClosed_all (f : X → Y) : IsStronglySCStarClosed f :=
  fun _ _ ↦ isSCStarClosed_all _

/-- A subset $N \subseteq X$ is an **$SC^*$-neighborhood** of $x \in X$ if there exists an
$SC^*$-open subset $U \subseteq X$ such that $x \in U \subseteq N$. -/
@[expose, nolint defsWithUnderscore]
def IsSCStarNhds (N : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsSCStarOpen U ∧ x ∈ U ∧ U ⊆ N

/-- Explicit equational unfolding of `IsSCStarNhds`. -/
lemma isSCStarNhds_def (N : Set X) (x : X) :
    IsSCStarNhds N x = (∃ U : Set X, IsSCStarOpen U ∧ x ∈ U ∧ U ⊆ N) :=
  rfl

/-- Unfolding characterization of `IsSCStarNhds`. -/
@[simp, grind =]
lemma isSCStarNhds_iff {N : Set X} {x : X} :
    IsSCStarNhds N x ↔ ∃ U : Set X, IsSCStarOpen U ∧ x ∈ U ∧ U ⊆ N :=
  Iff.rfl

/-- Every $SC^*$-open set containing $x$ is an $SC^*$-neighborhood of $x$. -/
theorem IsSCStarOpen.isSCStarNhds {U : Set X} (hU : IsSCStarOpen U) {x : X} (hx : x ∈ U) :
    IsSCStarNhds U x :=
  ⟨U, hU, hx, Subset.rfl⟩

/-- An $SC^*$-neighborhood of $x$ remains an $SC^*$-neighborhood upon enlarging the set. -/
theorem IsSCStarNhds.mono {M N : Set X} {x : X} (hM : IsSCStarNhds M x) (hMN : M ⊆ N) :
    IsSCStarNhds N x := by
  obtain ⟨U, hU, hxU, hUM⟩ := hM
  exact ⟨U, hU, hxU, hUM.trans hMN⟩

/-- A subset $N \subseteq X$ is an $SC^*$-neighborhood of $x \in X$ if and only if
$x \in SC^*\text{-}\mathrm{int}(N)$. -/
theorem isSCStarNhds_iff_mem_scStarInterior {N : Set X} {x : X} :
    IsSCStarNhds N x ↔ x ∈ scStarInterior N := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hxU, hUN⟩
    exact scStarInterior_maximal hUN hU hxU
  · intro hx
    rw [scStarInterior_def, mem_sUnion] at hx
    obtain ⟨U, ⟨hU, hUN⟩, hxU⟩ := hx
    exact ⟨U, hU, hxU, hUN⟩

/-- A function $f : X \to Y$ between topological spaces is **almost $SC^*$-irresolute** if for
every $x \in X$ and every $SC^*$-neighborhood $V$ of $f(x)$, $SC^*\text{-}\mathrm{cl}(f^{-1}(V))$
is an $SC^*$-neighborhood of $x$. -/
@[expose, nolint defsWithUnderscore]
def IsAlmostSCStarIrresolute (f : X → Y) : Prop :=
  ∀ (x : X) ⦃V : Set Y⦄, IsSCStarNhds V (f x) → IsSCStarNhds (scStarClosure (f ⁻¹' V)) x

/-- Explicit equational unfolding of `IsAlmostSCStarIrresolute`. -/
lemma isAlmostSCStarIrresolute_def (f : X → Y) :
    IsAlmostSCStarIrresolute f =
      (∀ (x : X) ⦃V : Set Y⦄, IsSCStarNhds V (f x) → IsSCStarNhds (scStarClosure (f ⁻¹' V)) x) :=
  rfl

/-- Unfolding characterization of `IsAlmostSCStarIrresolute`. -/
@[simp, grind =]
lemma isAlmostSCStarIrresolute_iff {f : X → Y} :
    IsAlmostSCStarIrresolute f ↔
      ∀ (x : X) ⦃V : Set Y⦄, IsSCStarNhds V (f x) → IsSCStarNhds (scStarClosure (f ⁻¹' V)) x :=
  Iff.rfl

/-- Under an almost $SC^*$-irresolute function, the $SC^*$-closure of the preimage of any
$SC^*$-neighborhood of $f(x)$ is an $SC^*$-neighborhood of $x$. -/
theorem IsAlmostSCStarIrresolute.scStarNhds {f : X → Y} (hf : IsAlmostSCStarIrresolute f)
    (x : X) {V : Set Y} (hV : IsSCStarNhds V (f x)) :
    IsSCStarNhds (scStarClosure (f ⁻¹' V)) x :=
  hf x hV

/-- Every function between topological spaces is almost $SC^*$-irresolute, since every subset is
$SC^*$-open. -/
theorem isAlmostSCStarIrresolute_all (f : X → Y) : IsAlmostSCStarIrresolute f := by
  intro x V hV
  obtain ⟨W, _, hxW, hWV⟩ := hV
  exact ⟨f ⁻¹' V, isSCStarOpen_all _, hWV hxW, subset_scStarClosure⟩

/-- Characterization of strongly $SC^*$-closed functions: $f : X \to Y$ is strongly $SC^*$-closed
if and only if whenever $f^{-1}(A) \subseteq U$ for $A \subseteq Y$ and $SC^*$-open
$U \subseteq X$, there exists an $SC^*$-open set $V \subseteq Y$ with $A \subseteq V$ and
$f^{-1}(V) \subseteq U$. -/
theorem isStronglySCStarClosed_iff (f : X → Y) :
    IsStronglySCStarClosed f ↔
      ∀ ⦃A : Set Y⦄ ⦃U : Set X⦄, IsSCStarOpen U → f ⁻¹' A ⊆ U →
        ∃ V : Set Y, IsSCStarOpen V ∧ A ⊆ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨fun hf A U hU hAU ↦ ?_, fun h F hF ↦ ?_⟩
  · have hUc : IsSCStarClosed Uᶜ := isSCStarClosed_compl_iff.mpr hU
    refine ⟨(f '' Uᶜ)ᶜ, isSCStarOpen_compl_iff.mpr (hf hUc), ?_, ?_⟩
    · intro y hyA
      rintro ⟨x, hxU, rfl⟩
      exact hxU (hAU hyA)
    · intro x hx
      by_contra hxU
      exact hx (mem_image_of_mem f hxU)
  · have hpre : f ⁻¹' (f '' F)ᶜ ⊆ Fᶜ := fun x hx hxF ↦ hx (mem_image_of_mem f hxF)
    obtain ⟨V, hV, hFV, hfVU⟩ := h (isSCStarOpen_compl_iff.mpr hF) hpre
    have heq : f '' F = Vᶜ := by
      refine Subset.antisymm ?_ (compl_subset_comm.mp hFV)
      exact image_subset_iff.mpr (subset_compl_comm.mp hfVU)
    exact heq ▸ isSCStarClosed_compl_iff.mpr hV

/-- A function $f : X \to Y$ is almost $SC^*$-irresolute if and only if
$f^{-1}(V) \subseteq SC^*\text{-}\mathrm{int}(SC^*\text{-}\mathrm{cl}(f^{-1}(V)))$ for every
$SC^*$-open subset $V \subseteq Y$. -/
theorem isAlmostSCStarIrresolute_iff_preimage_subset (f : X → Y) :
    IsAlmostSCStarIrresolute f ↔
      ∀ ⦃V : Set Y⦄, IsSCStarOpen V → f ⁻¹' V ⊆ scStarInterior (scStarClosure (f ⁻¹' V)) := by
  refine ⟨fun hf V hV x hx ↦ ?_, fun h x V hV ↦ ?_⟩
  · exact isSCStarNhds_iff_mem_scStarInterior.mp (hf x (hV.isSCStarNhds hx))
  · obtain ⟨W, hW, hxW, hWV⟩ := hV
    have hxint : x ∈ scStarInterior (scStarClosure (f ⁻¹' W)) := h hW hxW
    exact isSCStarNhds_iff_mem_scStarInterior.mpr
      (scStarInterior_mono (scStarClosure_mono (preimage_mono hWV)) hxint)

/-- A function $f : X \to Y$ is almost $SC^*$-irresolute if and only if
$f(SC^*\text{-}\mathrm{cl}(U)) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$ for every $SC^*$-open
subset $U \subseteq X$. -/
theorem isAlmostSCStarIrresolute_iff_image_scStarClosure (f : X → Y) :
    IsAlmostSCStarIrresolute f ↔
      ∀ ⦃U : Set X⦄, IsSCStarOpen U → f '' scStarClosure U ⊆ scStarClosure (f '' U) := by
  rw [isAlmostSCStarIrresolute_iff_preimage_subset]
  refine ⟨fun hf U hU ↦ ?_, fun h V hV ↦ ?_⟩
  · rw [scStarClosure_def]
    refine subset_sInter ?_
    rintro F ⟨hF, hUF⟩
    have hV : IsSCStarOpen Fᶜ := isSCStarOpen_compl_iff.mpr hF
    have hpre : f ⁻¹' Fᶜ ⊆ Uᶜ := fun x hx hxU ↦ hx (hUF (mem_image_of_mem f hxU))
    have hcl : scStarClosure (f ⁻¹' Fᶜ) ⊆ Uᶜ :=
      scStarClosure_minimal hpre (isSCStarClosed_compl_iff.mpr hU)
    have hWsub : U ⊆ (scStarInterior (scStarClosure (f ⁻¹' Fᶜ)))ᶜ :=
      subset_compl_comm.mp (scStarInterior_subset.trans hcl)
    have hWclosed : IsSCStarClosed (scStarInterior (scStarClosure (f ⁻¹' Fᶜ)))ᶜ := by
      rw [compl_scStarInterior]
      exact isSCStarClosed_scStarClosure
    have hclU : scStarClosure U ⊆ (scStarInterior (scStarClosure (f ⁻¹' Fᶜ)))ᶜ :=
      scStarClosure_minimal hWsub hWclosed
    have hpreF : (scStarInterior (scStarClosure (f ⁻¹' Fᶜ)))ᶜ ⊆ f ⁻¹' F := by
      simpa [preimage_compl] using compl_subset_compl.mpr (hf hV)
    exact image_subset_iff.mpr (hclU.trans hpreF)
  · let M : Set X := (scStarClosure (f ⁻¹' V))ᶜ
    have hM : IsSCStarOpen M := isSCStarOpen_compl_iff.mpr isSCStarClosed_scStarClosure
    have hsub : f '' M ⊆ Vᶜ := by
      rintro y ⟨x, hxM, rfl⟩ hxV
      exact hxM (subset_scStarClosure hxV)
    have hcl : scStarClosure (f '' M) ⊆ Vᶜ :=
      scStarClosure_minimal hsub (isSCStarClosed_compl_iff.mpr hV)
    have hpre : scStarClosure M ⊆ (f ⁻¹' V)ᶜ :=
      image_subset_iff.mp ((h hM).trans hcl)
    rw [scStarClosure_compl] at hpre
    exact compl_subset_compl.mp hpre

/-- On $\mathbb{R}$, the literal un-mapped inclusion
$SC^*\text{-}\mathrm{cl}(U) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$ fails for the constant map
$f(x) = 0$ and the $SC^*$-open singleton $U = \{1\}$. -/
theorem not_scStarClosure_subset_scStarClosure_image_const_real :
    ¬ (scStarClosure ({1} : Set ℝ) ⊆
      scStarClosure ((fun _ : ℝ ↦ (0 : ℝ)) '' ({1} : Set ℝ))) := by
  intro h
  have h1 : (1 : ℝ) ∈ scStarClosure ({1} : Set ℝ) := subset_scStarClosure rfl
  have h0 : (1 : ℝ) ∈ scStarClosure ((fun _ : ℝ ↦ (0 : ℝ)) '' ({1} : Set ℝ)) := h h1
  rw [scStarClosure_eq_self] at h0
  rcases h0 with ⟨x, _, hx⟩
  exact one_ne_zero hx.symm

/-- On $\mathbb{R}$, there exist an almost $SC^*$-irresolute map $f : \mathbb{R} \to \mathbb{R}$
and an $SC^*$-open set $U \subseteq \mathbb{R}$ violating
$SC^*\text{-}\mathrm{cl}(U) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$. -/
theorem exists_isAlmostSCStarIrresolute_not_scStarClosure_subset_real :
    ∃ (f : ℝ → ℝ) (U : Set ℝ), IsAlmostSCStarIrresolute f ∧ IsSCStarOpen U ∧
      ¬ (scStarClosure U ⊆ scStarClosure (f '' U)) :=
  ⟨fun _ ↦ 0, {1}, isAlmostSCStarIrresolute_all _, isSCStarOpen_all _,
    not_scStarClosure_subset_scStarClosure_image_const_real⟩

end SCStarMaps

section Preservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every strongly $SC^*$-open, continuous, surjective image of an $SC^*$-normal space is
$SC^*$-normal. -/
theorem isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective {f : X → Y}
    (hf_open : IsStronglySCStarOpen f) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hX : IsSCStarNormalSpace X) :
    IsSCStarNormalSpace Y := by
  rw [isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset]
  intro A B hA hB hAB
  obtain ⟨U, hU, hAU, hUB⟩ :=
    (isSCStarNormalSpace_iff_exists_scStarOpen_scStarClosure_subset.mp hX)
      (hA.preimage hf_cont) (hB.preimage hf_cont) (preimage_mono hAB)
  refine ⟨f '' U, hf_open hU, ?_, ?_⟩
  · calc
      A = f '' (f ⁻¹' A) := (hf_surj.image_preimage A).symm
      _ ⊆ f '' U := image_mono hAU
  · rw [scStarClosure_eq_self]
    exact image_subset_iff.mpr (subset_scStarClosure.trans hUB)

/-- Exact source-statement version of Theorem 3.6: every strongly $SC^*$-open, continuous,
almost-$SC^*$-irresolute, surjective image of an $SC^*$-normal space is $SC^*$-normal. -/
theorem isSCStarNormalSpace_of_stronglySCStarOpen_continuous_almostSCStarIrresolute_surjective
    {f : X → Y} (hf_open : IsStronglySCStarOpen f) (hf_cont : Continuous f)
    (_hf_alm : IsAlmostSCStarIrresolute f) (hf_surj : Function.Surjective f)
    (hX : IsSCStarNormalSpace X) : IsSCStarNormalSpace Y :=
  isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective hf_open hf_cont hf_surj hX

/-- Every strongly $SC^*$-closed, continuous, surjective image of an $SC^*$-normal space is
$SC^*$-normal. -/
theorem isSCStarNormalSpace_of_stronglySCStarClosed_continuous_surjective {f : X → Y}
    (hf_closed : IsStronglySCStarClosed f) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hX : IsSCStarNormalSpace X) :
    IsSCStarNormalSpace Y := by
  refine ⟨fun M₁ M₂ hM₁ hM₂ hM₁₂ ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hM₁U, hM₂V, hUV⟩ :=
    hX.scStar_normal (hM₁.preimage hf_cont) (hM₂.preimage hf_cont) (hM₁₂.preimage f)
  have hchar := (isStronglySCStarClosed_iff f).mp hf_closed
  obtain ⟨A, hA, hM₁A, hAU⟩ := hchar hU hM₁U
  obtain ⟨B, hB, hM₂B, hBV⟩ := hchar hV hM₂V
  refine ⟨A, B, hA, hB, hM₁A, hM₂B, disjoint_left.mpr fun y hyA hyB ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf_surj y
  exact disjoint_left.mp hUV (hAU hyA) (hBV hyB)

/-- Benchmark instantiation of preservation under strongly $SC^*$-open continuous surjections on
the non-identity continuous surjection $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_stronglySCStarOpen_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective
    (isStronglySCStarOpen_all (fun x : ℝ ↦ x + 1))
    (continuous_id.add continuous_const)
    (fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩)
    isSCStarNormalSpace_real

/-- Benchmark instantiation of preservation under strongly $SC^*$-closed continuous surjections on
the non-identity continuous surjection $x \mapsto x + 1$ on $\mathbb{R}$. -/
theorem isSCStarNormalSpace_real_via_stronglySCStarClosed_add_one :
    IsSCStarNormalSpace ℝ :=
  isSCStarNormalSpace_of_stronglySCStarClosed_continuous_surjective
    (isStronglySCStarClosed_all (fun x : ℝ ↦ x + 1))
    (continuous_id.add continuous_const)
    (fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩)
    isSCStarNormalSpace_real

end Preservation

end Papers.arxiv_2505_06562
