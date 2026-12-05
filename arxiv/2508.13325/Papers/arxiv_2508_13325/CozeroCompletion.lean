module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "An Infinite Library",
   arXiv:2508.13325, https://arxiv.org/abs/2508.13325v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.CozeroCompletion

/-!
# The Cozero Sublattice and Dedekind–MacNeille Completion of Open Sets

This module recalls the lattice-theoretic theory of cozero open sets and Dedekind–MacNeille
completions from `PaperLib.Topology.Compactification.CozeroCompletion` into
`Papers.arxiv_2508_13325`, corresponding to the concluding remark of Section 3 in Klaas Pieter
Hart, *An Infinite Library* (`arXiv:2508.13325v1`, attributed to Guram Bezhanishvili), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_13325.opens_coe_sInf`,
  `Papers.arxiv_2508_13325.opens_coe_sSup_and_sInf`: explicit set-level formulas for arbitrary
  suprema and infima in `TopologicalSpace.Opens X`.
- `Papers.arxiv_2508_13325.CozeroOpens`,
  `Papers.arxiv_2508_13325.cozeroOpensToOpens`: the bounded distributive sublattice
  $\mathrm{Coz}(X)$ of cozero opens and its canonical order embedding into
  `TopologicalSpace.Opens X`.
- `Papers.arxiv_2508_13325.IsCanonicalDMCompletionOfCozero`,
  `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_iff_exists_orderIso`: equivalence
  between join- and meet-density of $\mathrm{Coz}(X)$ in $\mathrm{O}(X)$ and existence of a
  principal-cut-preserving order isomorphism
  `DedekindCut (CozeroOpens X) ≃o TopologicalSpace.Opens X`.
- `Papers.arxiv_2508_13325.cozeroOpens_supDense_iff_completelyRegularSpace`,
  `Papers.arxiv_2508_13325.cozeroOpens_infDense_of_singleton_mem_zeroSets`,
  `Papers.arxiv_2508_13325.singleton_mem_zeroSets_of_cozeroOpens_infDense`,
  `Papers.arxiv_2508_13325.cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets`: separate
  topological characterizations of join-density and meet-density of $\mathrm{Coz}(X)$.
- `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets`,
  `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_iff`,
  `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_iff_t35Space`,
  `Papers.arxiv_2508_13325.exists_orderIso_dedekindCut_cozeroOpens_iff`,
  `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_of_metricSpace`,
  `Papers.arxiv_2508_13325.isCanonicalDMCompletionOfCozero_real`, and
  `exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets`:
  Bezhanishvili's characterization, positive witnesses, and boundary counterexample.

## Source correspondence

- `library.tex`, lines 435–441 (complete lattice $\mathrm{O}(X)$
  and cozero sublattice $\mathrm{Coz}(X)$): `opens_coe_sInf`, `opens_coe_sSup_and_sInf`,
  `CozeroOpens`, `cozeroOpensToOpens`.
- `library.tex`, lines 442–444 (Dedekind–MacNeille completion
  characterization of $\mathrm{O}(X)$ over $\mathrm{Coz}(X)$):
  `IsCanonicalDMCompletionOfCozero`, `isCanonicalDMCompletionOfCozero_iff_exists_orderIso`,
  `cozeroOpens_supDense_iff_completelyRegularSpace`,
  `cozeroOpens_infDense_of_singleton_mem_zeroSets`,
  `t1Space_of_singleton_mem_zeroSets`,
  `singleton_mem_zeroSets_of_cozeroOpens_infDense`,
  `cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets`,
  `isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets`,
  `isCanonicalDMCompletionOfCozero_iff`,
  `isCanonicalDMCompletionOfCozero_iff_t35Space`,
  `exists_orderIso_dedekindCut_cozeroOpens_iff`,
  `isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets`,
  `isCanonicalDMCompletionOfCozero_of_metricSpace`, `isCanonicalDMCompletionOfCozero_real`,
  `exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_13325

open Set TopologicalSpace

/-! ### 1. Complete lattice operations in $\mathrm{O}(X)$ and the cozero sublattice -/

section CozeroOpens

variable {X : Type*} [TopologicalSpace X]

/-- In `TopologicalSpace.Opens X`, the underlying set of the infimum `sInf S` of a family of open
sets `S` is the interior of their intersection. -/
theorem opens_coe_sInf (S : Set (Opens X)) :
    ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) :=
  TopologicalSpace.opens_coe_sInf S

/-- In the complete lattice `TopologicalSpace.Opens X`, the supremum of a family `S` has carrier
equal to the union $\bigcup_{U \in S} U$, and the infimum has carrier equal to the interior of the
intersection $\mathrm{int}(\bigcap_{U \in S} U)$. -/
theorem opens_coe_sSup_and_sInf (S : Set (Opens X)) :
    ((sSup S : Opens X) : Set X) = (⋃ U ∈ S, (U : Set X)) ∧
      ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) :=
  TopologicalSpace.opens_coe_sSup_and_sInf S

variable (X) in
/-- The sublattice $\mathrm{Coz}(X)$ of cozero open sets of a topological space $X$, bundled as
the subtype of `TopologicalSpace.Opens X` whose underlying carrier lies in
`TopologicalSpace.cozeroSets X`. -/
public abbrev CozeroOpens : Type _ :=
  TopologicalSpace.CozeroOpens X

variable (X) in
/-- Definitional unfolding of `CozeroOpens X`. -/
theorem cozeroOpens_def :
    CozeroOpens X = {U : Opens X // (U : Set X) ∈ cozeroSets X} :=
  rfl

/-- Extensionality for `CozeroOpens X`: two cozero opens coincide when their underlying open sets
are equal. -/
theorem CozeroOpens.ext {C D : CozeroOpens X} (h : C.1 = D.1) : C = D :=
  TopologicalSpace.CozeroOpens.ext h

theorem CozeroOpens.val_le_val {C D : CozeroOpens X} : C.1 ≤ D.1 ↔ C ≤ D :=
  TopologicalSpace.CozeroOpens.val_le_val

theorem CozeroOpens.val_lt_val {C D : CozeroOpens X} : C.1 < D.1 ↔ C < D :=
  TopologicalSpace.CozeroOpens.val_lt_val

theorem CozeroOpens.val_sup (C D : CozeroOpens X) : (C ⊔ D).1 = C.1 ⊔ D.1 :=
  TopologicalSpace.CozeroOpens.val_sup C D

theorem CozeroOpens.val_inf (C D : CozeroOpens X) : (C ⊓ D).1 = C.1 ⊓ D.1 :=
  TopologicalSpace.CozeroOpens.val_inf C D

theorem CozeroOpens.val_bot : (⊥ : CozeroOpens X).1 = ⊥ :=
  TopologicalSpace.CozeroOpens.val_bot

theorem CozeroOpens.val_top : (⊤ : CozeroOpens X).1 = ⊤ :=
  TopologicalSpace.CozeroOpens.val_top

variable (X) in
/-- Canonical order embedding $\mathrm{Coz}(X) \hookrightarrow \mathrm{O}(X)$ sending each bundled
cozero open set to its underlying open set. -/
public abbrev cozeroOpensToOpens : CozeroOpens X ↪o Opens X :=
  TopologicalSpace.cozeroOpensToOpens

variable (X) in
/-- Definitional unfolding of `cozeroOpensToOpens`. -/
theorem cozeroOpensToOpens_def (C : CozeroOpens X) :
    cozeroOpensToOpens X C = C.1 :=
  rfl

theorem cozeroOpensToOpens_apply (C : CozeroOpens X) :
    cozeroOpensToOpens X C = C.1 :=
  TopologicalSpace.cozeroOpensToOpens_apply C

theorem cozeroOpensToOpens_sup (C D : CozeroOpens X) :
    cozeroOpensToOpens X (C ⊔ D) = cozeroOpensToOpens X C ⊔ cozeroOpensToOpens X D :=
  TopologicalSpace.cozeroOpensToOpens_sup C D

theorem cozeroOpensToOpens_inf (C D : CozeroOpens X) :
    cozeroOpensToOpens X (C ⊓ D) = cozeroOpensToOpens X C ⊓ cozeroOpensToOpens X D :=
  TopologicalSpace.cozeroOpensToOpens_inf C D

theorem cozeroOpensToOpens_bot :
    cozeroOpensToOpens X ⊥ = ⊥ :=
  TopologicalSpace.cozeroOpensToOpens_bot

theorem cozeroOpensToOpens_top :
    cozeroOpensToOpens X ⊤ = ⊤ :=
  TopologicalSpace.cozeroOpensToOpens_top

end CozeroOpens

/-! ### 2. Dedekind–MacNeille completion predicate and `DedekindCut` isomorphism -/

section DedekindMacNeilleCompletion

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Predicate asserting that `TopologicalSpace.Opens X` is canonically the Dedekind–MacNeille
completion of `CozeroOpens X`, meaning that `CozeroOpens X` is both join-dense and meet-dense in
`TopologicalSpace.Opens X`. -/
public abbrev IsCanonicalDMCompletionOfCozero : Prop :=
  TopologicalSpace.IsCanonicalDMCompletionOfCozero X

variable (X) in
/-- Definitional unfolding of `IsCanonicalDMCompletionOfCozero`. -/
theorem isCanonicalDMCompletionOfCozero_def :
    IsCanonicalDMCompletionOfCozero X =
      ((∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ V ≤ U} = U) ∧
        (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ U ≤ V} = U)) :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_def X

/-- Equivalence characterization of `IsCanonicalDMCompletionOfCozero X` via join-density and
meet-density of `CozeroOpens X` in `TopologicalSpace.Opens X`. -/
theorem isCanonicalDMCompletionOfCozero_iff_supDense_infDense :
    IsCanonicalDMCompletionOfCozero X ↔
      (∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ V ≤ U} = U) ∧
        (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ U ≤ V} = U) :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_supDense_infDense

/-- `TopologicalSpace.Opens X` is join-dense and meet-dense over `CozeroOpens X` if and only if
there exists an order isomorphism `DedekindCut (CozeroOpens X) ≃o TopologicalSpace.Opens X`
sending each principal cut `DedekindCut.principal C` to `C.1`. -/
theorem isCanonicalDMCompletionOfCozero_iff_exists_orderIso :
    IsCanonicalDMCompletionOfCozero X ↔
      ∃ e : DedekindCut (CozeroOpens X) ≃o Opens X,
        ∀ C : CozeroOpens X, e (DedekindCut.principal C) = C.1 :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_exists_orderIso

end DedekindMacNeilleCompletion

/-! ### 3. Bezhanishvili's topological characterization -/

section TopologicalCharacterization

/-- Join-density of `CozeroOpens X` in `TopologicalSpace.Opens X` holds if and only if $X$ is
completely regular. -/
theorem cozeroOpens_supDense_iff_completelyRegularSpace {X : Type*} [TopologicalSpace X] :
    (∀ U : Opens X, sSup {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ V ≤ U} = U) ↔
      CompletelyRegularSpace X :=
  TopologicalSpace.cozeroOpens_supDense_iff_completelyRegularSpace

/-- If every singleton subset of $X$ is a zero-set, then `CozeroOpens X` is meet-dense in
`TopologicalSpace.Opens X`. -/
theorem cozeroOpens_infDense_of_singleton_mem_zeroSets {X : Type*} [TopologicalSpace X]
    (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) (U : Opens X) :
    sInf {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ U ≤ V} = U :=
  TopologicalSpace.cozeroOpens_infDense_of_singleton_mem_zeroSets hSing U

/-- Any topological space in which every singleton subset is a zero-set is a $T_1$ space. -/
theorem t1Space_of_singleton_mem_zeroSets {X : Type*} [TopologicalSpace X]
    (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) : T1Space X :=
  TopologicalSpace.t1Space_of_singleton_mem_zeroSets hSing

/-- In a $T_1$ space $X$, if `CozeroOpens X` is meet-dense in `TopologicalSpace.Opens X`, then
every singleton subset of $X$ is a zero-set. -/
theorem singleton_mem_zeroSets_of_cozeroOpens_infDense {X : Type*} [TopologicalSpace X]
    [T1Space X]
    (hInf : ∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ U ≤ V} = U)
    (x : X) : ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.singleton_mem_zeroSets_of_cozeroOpens_infDense hInf x

/-- In a $T_1$ space $X$, `CozeroOpens X` is meet-dense in `TopologicalSpace.Opens X` if and only
if every singleton subset of $X$ is a zero-set. -/
theorem cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets {X : Type*} [TopologicalSpace X]
    [T1Space X] :
    (∀ U : Opens X, sInf {V : Opens X | ∃ C : CozeroOpens X, C.1 = V ∧ U ≤ V} = U) ↔
      ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.cozeroOpens_infDense_iff_forall_singleton_mem_zeroSets

/-- General characterization valid for every topological space $X$ (without assuming $T_0$):
`TopologicalSpace.Opens X` is canonically the Dedekind–MacNeille completion of `CozeroOpens X` if
and only if $X$ is completely regular and the closure of every singleton is a zero-set. -/
theorem isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets
    {X : Type*} [TopologicalSpace X] :
    IsCanonicalDMCompletionOfCozero X ↔
      CompletelyRegularSpace X ∧ ∀ x : X, closure ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_closure_singleton_zeroSets

/-- On any completely regular topological space $X$ in which every singleton subset is a zero-set,
`TopologicalSpace.Opens X` is canonically the Dedekind–MacNeille completion of `CozeroOpens X`
(without any prior separation assumption, as singleton zero-sets imply $T_1$). -/
theorem isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets
    {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    (hSing : ∀ x : X, ({x} : Set X) ∈ zeroSets X) :
    IsCanonicalDMCompletionOfCozero X :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_of_completelyRegularSpace_of_singleton_zeroSets
    hSing

/-- Bezhanishvili's characterization: for any $T_0$ topological space $X$, `TopologicalSpace.Opens`
is canonically the Dedekind–MacNeille completion of `CozeroOpens X` if and only if $X$ is
completely regular and every singleton subset of $X$ is a zero-set. -/
theorem isCanonicalDMCompletionOfCozero_iff {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsCanonicalDMCompletionOfCozero X ↔
      CompletelyRegularSpace X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_iff

/-- Variant of Bezhanishvili's characterization in terms of `T35Space X`. -/
theorem isCanonicalDMCompletionOfCozero_iff_t35Space {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsCanonicalDMCompletionOfCozero X ↔
      T35Space X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_iff_t35Space

/-- Order-isomorphism form of Bezhanishvili's characterization: for any $T_0$ space $X$, there
exists an order isomorphism `DedekindCut (CozeroOpens X) ≃o TopologicalSpace.Opens X` extending
`DedekindCut.principal` if and only if $X$ is completely regular and every singleton subset of $X$
is a zero-set. -/
theorem exists_orderIso_dedekindCut_cozeroOpens_iff {X : Type*} [TopologicalSpace X] [T0Space X] :
    (∃ e : DedekindCut (CozeroOpens X) ≃o Opens X,
        ∀ C : CozeroOpens X, e (DedekindCut.principal C) = C.1) ↔
      CompletelyRegularSpace X ∧ ∀ x : X, ({x} : Set X) ∈ zeroSets X :=
  TopologicalSpace.exists_orderIso_dedekindCut_cozeroOpens_iff

/-- On every metric space $M$, `TopologicalSpace.Opens M` is canonically the Dedekind–MacNeille
completion of `CozeroOpens M`. -/
theorem isCanonicalDMCompletionOfCozero_of_metricSpace {M : Type*} [MetricSpace M] :
    IsCanonicalDMCompletionOfCozero M :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_of_metricSpace

/-- Positive benchmark witness: on $\mathbb{R}$, `TopologicalSpace.Opens ℝ` is canonically the
Dedekind–MacNeille completion of `CozeroOpens ℝ`. -/
theorem isCanonicalDMCompletionOfCozero_real : IsCanonicalDMCompletionOfCozero ℝ :=
  TopologicalSpace.isCanonicalDMCompletionOfCozero_real

/-- Without `[T0Space X]`, `IsCanonicalDMCompletionOfCozero X` does not imply that singletons are
zero-sets: the two-point indiscrete space `WithTopology Bool ⊤` is a boundary witness. -/
theorem exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsCanonicalDMCompletionOfCozero X ∧
        CompletelyRegularSpace X ∧
        ¬ T0Space X ∧
        ¬ (∀ x : X, ({x} : Set X) ∈ zeroSets X) :=
  TopologicalSpace.exists_not_t0Space_isCanonicalDMCompletionOfCozero_not_singleton_zeroSets

end TopologicalCharacterization

end Papers.arxiv_2508_13325
