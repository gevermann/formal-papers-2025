module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.MartinQSet
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Separation.SeparatedNhds

import PaperLib.SetTheory.Descriptive.BorelHierarchy
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Rat

/-!
# Special Subsets of $\mathbb{R}$, Pseudonormality, and $n$-Entangled Sets

This module develops the descriptive set-theoretic and combinatorial definitions on subsets of
$\mathbb{R}$ and topological spaces used in `arXiv:2511.12327v2`, proved under standard Lean axioms:

- `IsRelativelyGδ`, `IsRelativelyFσ`, `HasEverySubsetRelativelyGδ`, and `IsQSet`: relative
  $G_\delta$ and $F_\sigma$ subsets, bridge to `Descriptive.IsQSet X`, uncountability-requiring
  $Q$-sets (`IsQSet`), Cantor's cardinality obstruction under `Cardinal.ContinuumHypothesis`, and
  existence under `Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`.
- `IsLambdaSet`, `IsConcentratedOn`, `IsConcentratedOnRationals`, and `IsPseudonormalSpace`:
  $\lambda$-sets (with the Baire category obstruction on $\mathbb{R}$), concentration on countable
  subsets, and pseudonormal topological spaces.
- `HasTupleOrderType`, `IsDisjointIncTupleFamily`, `IsDisjointInjTupleFamily`, `IsNEntangled`,
  and `IsEntangled`: $n$-entangled sets over pairwise disjoint strictly increasing tuples `(L)^n`,
  permutation-sorting equivalence with injective tuple families, and monotone-map consequences.

## Main declarations

- `IsRelativelyGδ`, `isRelativelyGδ_def`, `IsRelativelyFσ`, `isRelativelyFσ_def`,
  `HasEverySubsetRelativelyGδ`, `hasEverySubsetRelativelyGδ_def`,
  `hasEverySubsetRelativelyGδ_iff_descriptive_isQSet`, `IsQSet`,
  `not_isQSet_of_continuumHypothesis`, `exists_isQSet_of_martinsAxiom_aleph_one`
- `IsLambdaSet`, `not_isLambdaSet_univ`, `IsConcentratedOn`, `IsConcentratedOnRationals`,
  `IsPseudonormalSpace`
- `HasTupleOrderType`, `IsDisjointIncTupleFamily`, `IsDisjointInjTupleFamily`,
  `IsNEntangled`, `IsEntangled`, `isNEntangled_iff_isDisjointInjTupleFamily`,
  `isNEntangled_iff_uncountable_inj`, `IsNEntangled.countable_of_strictAnti`,
  `IsNEntangled.countable_nonfixed_of_strictMono`, `exists_uncountable_strictMono_self`

## Source correspondence

- Section 1 (`main.tex`, lines 247, 255): $Q$-sets (`main.tex:247`,
  `IsQSet`), $\lambda$-sets (`main.tex:255`, `IsLambdaSet`), and pseudonormal spaces
  (`main.tex:255`, `IsPseudonormalSpace`).
- Section 2 (`main.tex`, lines 384, 420–423, 462, 477):
  $n$-entangled and entangled sets over $(L)^n = \{x_0 < \dots < x_{n-1}\}$ (`main.tex:384`),
  concentration on $\mathbb{Q}$ (`main.tex:420-423`), and monotone-map consequences.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter Set Topology
open PaperLib
open scoped Cardinal

/-! ### Relative $G_\delta$/$F_\sigma$ Sets and $Q$-Sets -/

/-- A subset $A \subseteq \mathbb{R}$ is **relatively $G_\delta$ in $X$** if $A \cap X$ (viewed as
a subset of the Euclidean subspace $X$) is a $G_\delta$ set. -/
def IsRelativelyGδ (X A : Set ℝ) : Prop := IsGδ ({x : X | (x : ℝ) ∈ A} : Set X)

lemma isRelativelyGδ_def (X A : Set ℝ) :
    IsRelativelyGδ X A = IsGδ ({x : X | (x : ℝ) ∈ A} : Set X) := by rfl

@[simp, grind =] lemma isRelativelyGδ_iff {X A : Set ℝ} :
    IsRelativelyGδ X A ↔ IsGδ ({x : X | (x : ℝ) ∈ A} : Set X) := by rfl

/-- A subset $A \subseteq \mathbb{R}$ is **relatively $F_\sigma$ in $X$** if $A \cap X$ (viewed as
a subset of the Euclidean subspace $X$) is a countable union of closed subsets of $X$. -/
def IsRelativelyFσ (X A : Set ℝ) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ {x : X | (x : ℝ) ∈ A} = ⋃ n, F n

lemma isRelativelyFσ_def (X A : Set ℝ) :
    IsRelativelyFσ X A =
      (∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ {x : X | (x : ℝ) ∈ A} = ⋃ n, F n) := by rfl

@[simp, grind =] lemma isRelativelyFσ_iff {X A : Set ℝ} :
    IsRelativelyFσ X A ↔
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ {x : X | (x : ℝ) ∈ A} = ⋃ n, F n := by rfl

private lemma isRelativelyFσ_sdiff_of_isRelativelyGδ {X B : Set ℝ} (h : IsRelativelyGδ X B) :
    IsRelativelyFσ X (X \ B) := by
  rw [isRelativelyGδ_iff, isGδ_iff_eq_iInter_nat] at h
  rcases h with ⟨U, hUopen, hUeq⟩
  rw [isRelativelyFσ_iff]
  refine ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hUopen n).isClosed_compl, ?_⟩
  have hcompl : ({x : X | (x : ℝ) ∈ X \ B} : Set X) = ({x : X | (x : ℝ) ∈ B} : Set X)ᶜ := by
    ext x; simp
  rw [hcompl, hUeq, Set.compl_iInter]

private lemma isRelativelyGδ_sdiff_of_isRelativelyFσ {X B : Set ℝ} (h : IsRelativelyFσ X B) :
    IsRelativelyGδ X (X \ B) := by
  rw [isRelativelyFσ_iff] at h
  rcases h with ⟨F, hFclosed, hFeq⟩
  rw [isRelativelyGδ_iff, isGδ_iff_eq_iInter_nat]
  refine ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hFclosed n).isOpen_compl, ?_⟩
  have hcompl : ({x : X | (x : ℝ) ∈ X \ B} : Set X) = ({x : X | (x : ℝ) ∈ B} : Set X)ᶜ := by
    ext x; simp
  rw [hcompl, hFeq, Set.compl_iUnion]

/-- Duality between `IsRelativelyGδ` and `IsRelativelyFσ` under complementation in $X$. -/
theorem isRelativelyGδ_iff_isRelativelyFσ_sdiff {X A : Set ℝ} (hAX : A ⊆ X) :
    IsRelativelyGδ X A ↔ IsRelativelyFσ X (X \ A) := by
  refine ⟨isRelativelyFσ_sdiff_of_isRelativelyGδ, fun h ↦ ?_⟩
  rw [← Set.sdiff_sdiff_cancel_left hAX]
  exact isRelativelyGδ_sdiff_of_isRelativelyFσ h

/-- Symmetric complement duality between `IsRelativelyFσ` and `IsRelativelyGδ` in $X$. -/
theorem isRelativelyFσ_iff_isRelativelyGδ_sdiff {X A : Set ℝ} (hAX : A ⊆ X) :
    IsRelativelyFσ X A ↔ IsRelativelyGδ X (X \ A) := by
  refine ⟨isRelativelyGδ_sdiff_of_isRelativelyFσ, fun h ↦ ?_⟩
  rw [← Set.sdiff_sdiff_cancel_left hAX]
  exact isRelativelyFσ_sdiff_of_isRelativelyGδ h

/-- A subset $X \subseteq \mathbb{R}$ satisfies `HasEverySubsetRelativelyGδ X` if every subset
$A \subseteq X$ is relatively $G_\delta$ in $X$ (without requiring $X$ to be uncountable). -/
def HasEverySubsetRelativelyGδ (X : Set ℝ) : Prop := ∀ A ⊆ X, IsRelativelyGδ X A

lemma hasEverySubsetRelativelyGδ_def (X : Set ℝ) :
    HasEverySubsetRelativelyGδ X = (∀ A ⊆ X, IsRelativelyGδ X A) := by rfl

@[simp, grind =] lemma hasEverySubsetRelativelyGδ_iff {X : Set ℝ} :
    HasEverySubsetRelativelyGδ X ↔ ∀ A ⊆ X, IsRelativelyGδ X A := by rfl

/-- Every subset $A \subseteq X$ is relatively $G_\delta$ in $X$ if and only if every subset
$A \subseteq X$ is relatively $F_\sigma$ in $X$. -/
theorem hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ {X : Set ℝ} :
    HasEverySubsetRelativelyGδ X ↔ ∀ A ⊆ X, IsRelativelyFσ X A := by
  rw [hasEverySubsetRelativelyGδ_iff]
  refine ⟨fun hGδ A hAX ↦ (isRelativelyFσ_iff_isRelativelyGδ_sdiff hAX).mpr
    (hGδ (X \ A) Set.sdiff_subset), fun hF A hAX ↦ ?_⟩
  exact (isRelativelyGδ_iff_isRelativelyFσ_sdiff hAX).mpr (hF (X \ A) Set.sdiff_subset)

/-- `HasEverySubsetRelativelyGδ X` is equivalent to `Descriptive.IsQSet X` on the Euclidean
subspace $X$. -/
theorem hasEverySubsetRelativelyGδ_iff_descriptive_isQSet {X : Set ℝ} :
    HasEverySubsetRelativelyGδ X ↔ Descriptive.IsQSet X := by
  rw [hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ, Descriptive.isQSet_iff]
  constructor
  · intro hF Y
    have hrel := hF (Subtype.val '' Y) (Subtype.coe_image_subset X Y)
    rw [isRelativelyFσ_iff] at hrel
    rcases hrel with ⟨F, hFclosed, hFeq⟩
    have hY : ({x : X | (x : ℝ) ∈ Subtype.val '' Y} : Set X) = Y := by
      ext x
      simp
    rw [hY] at hFeq
    exact Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨F, hFclosed, hFeq⟩
  · intro hQ A _
    rw [isRelativelyFσ_iff]
    exact Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (hQ {x : X | (x : ℝ) ∈ A})

/-- Every countable subset $X \subseteq \mathbb{R}$ satisfies `HasEverySubsetRelativelyGδ X`. -/
theorem hasEverySubsetRelativelyGδ_of_countable {X : Set ℝ} (hX : X.Countable) :
    HasEverySubsetRelativelyGδ X := by
  rw [hasEverySubsetRelativelyGδ_iff]
  intro A _
  rw [isRelativelyGδ_iff]
  have : Countable X := hX.to_subtype
  have hcompl :
      ({x : X | (x : ℝ) ∈ A} : Set X) = ⋂ y : {x : X // (x : ℝ) ∉ A}, ({y.1}ᶜ : Set X) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun hxA y hxy ↦ y.2 (hxy ▸ hxA), fun h ↦ by_contra fun hxA ↦ h ⟨x, hxA⟩ rfl⟩
  rw [hcompl]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl

/-- A subset $X \subseteq \mathbb{R}$ is a **$Q$-set** if $X$ is uncountable and every subset
$A \subseteq X$ is relatively $G_\delta$ in $X$. -/
def IsQSet (X : Set ℝ) : Prop := ¬ X.Countable ∧ ∀ A ⊆ X, IsRelativelyGδ X A

lemma isQSet_def (X : Set ℝ) :
    IsQSet X = (¬ X.Countable ∧ ∀ A ⊆ X, IsRelativelyGδ X A) := by rfl

@[simp, grind =] lemma isQSet_iff {X : Set ℝ} :
    IsQSet X ↔ ¬ X.Countable ∧ ∀ A ⊆ X, IsRelativelyGδ X A := by rfl

/-- Characterization of `IsQSet X` in terms of uncountability and `HasEverySubsetRelativelyGδ X`. -/
theorem isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ {X : Set ℝ} :
    IsQSet X ↔ ¬ X.Countable ∧ HasEverySubsetRelativelyGδ X := by rfl

/-- $X \subseteq \mathbb{R}$ is a $Q$-set if and only if $X$ is uncountable and every subset
$A \subseteq X$ is relatively $F_\sigma$ in $X$. -/
theorem isQSet_iff_forall_isRelativelyFσ {X : Set ℝ} :
    IsQSet X ↔ ¬ X.Countable ∧ ∀ A ⊆ X, IsRelativelyFσ X A := by
  rw [isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ,
    hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ]

/-- Every $Q$-set is uncountable. -/
theorem IsQSet.not_countable {X : Set ℝ} (hX : IsQSet X) : ¬ X.Countable :=
  (isQSet_iff.mp hX).1

/-- Every subset of a $Q$-set is relatively $G_\delta$. -/
theorem IsQSet.hasEverySubsetRelativelyGδ {X : Set ℝ} (hX : IsQSet X) :
    HasEverySubsetRelativelyGδ X :=
  (isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ.mp hX).2

/-- No countable subset $X \subseteq \mathbb{R}$ is a $Q$-set. -/
theorem not_isQSet_of_countable {X : Set ℝ} (hX : X.Countable) : ¬ IsQSet X :=
  fun hQ ↦ hQ.not_countable hX

/-- Cantor's cardinality bound on subsets whose subsets are all relatively $G_\delta$: if
`HasEverySubsetRelativelyGδ X`, then $2^{|X|} \le \mathfrak{c}$ because $X$ is second-countable
and therefore admits at most $\mathfrak{c}^{\aleph_0} = \mathfrak{c}$ relative $G_\delta$
subsets. -/
theorem two_pow_mk_le_continuum_of_hasEverySubsetRelativelyGδ {X : Set ℝ}
    (hGδ : HasEverySubsetRelativelyGδ X) :
    (2 : Cardinal.{0}) ^ Cardinal.mk X ≤ Cardinal.continuum := by
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  have hopen_le : Cardinal.mk {V : Set X // IsOpen V} ≤ Cardinal.continuum := by
    let φ : {V : Set X // IsOpen V} → Set B := fun V ↦ {b : B | b.1 ⊆ V.1}
    have hφ_inj : Function.Injective φ := by
      intro V₁ V₂ hφeq
      ext x
      rw [hB_basis.open_eq_sUnion' V₁.2, hB_basis.open_eq_sUnion' V₂.2]
      simp only [Set.mem_sUnion]
      refine exists_congr fun b ↦ and_congr ?_ Iff.rfl
      exact ⟨fun ⟨hbB, hbV₁⟩ ↦ ⟨hbB, (Set.ext_iff.mp hφeq ⟨b, hbB⟩).mp hbV₁⟩,
        fun ⟨hbB, hbV₂⟩ ↦ ⟨hbB, (Set.ext_iff.mp hφeq ⟨b, hbB⟩).mpr hbV₂⟩⟩
    calc
      Cardinal.mk {V : Set X // IsOpen V} ≤ Cardinal.mk (Set B) :=
        Cardinal.mk_le_of_injective hφ_inj
      _ = (2 : Cardinal.{0}) ^ Cardinal.mk B := Cardinal.mk_set
      _ ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (by norm_num) (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)
      _ = Cardinal.continuum := rfl
  have hgδ : ∀ S : Set X, ∃ U : ℕ → {V : Set X // IsOpen V}, S = ⋂ n, (U n).1 := fun S ↦ by
    have hrel := hGδ (Subtype.val '' S) (Subtype.coe_image_subset X S)
    have hS : ({x : X | (x : ℝ) ∈ Subtype.val '' S} : Set X) = S := by ext x; simp
    rw [isRelativelyGδ_iff, hS, isGδ_iff_eq_iInter_nat] at hrel
    rcases hrel with ⟨U, hUopen, hUeq⟩
    exact ⟨fun n ↦ ⟨U n, hUopen n⟩, hUeq⟩
  choose seq hseq using hgδ
  have hseq_inj : Function.Injective seq := fun S₁ S₂ h ↦ by rw [hseq S₁, hseq S₂, h]
  calc
    (2 : Cardinal.{0}) ^ Cardinal.mk X = Cardinal.mk (Set X) := Cardinal.mk_set.symm
    _ ≤ Cardinal.mk (ℕ → {V : Set X // IsOpen V}) := Cardinal.mk_le_of_injective hseq_inj
    _ = Cardinal.mk {V : Set X // IsOpen V} ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hopen_le
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-- Cantor's cardinality bound on $Q$-sets: $2^{|X|} \le \mathfrak{c}$. -/
theorem two_pow_mk_le_continuum_of_isQSet {X : Set ℝ} (hQ : IsQSet X) :
    (2 : Cardinal.{0}) ^ Cardinal.mk X ≤ Cardinal.continuum :=
  two_pow_mk_le_continuum_of_hasEverySubsetRelativelyGδ hQ.hasEverySubsetRelativelyGδ

/-- No subset $X \subseteq \mathbb{R}$ of cardinality $\mathfrak{c}$ is a $Q$-set. -/
theorem not_isQSet_of_mk_eq_continuum {X : Set ℝ} (hX : Cardinal.mk X = Cardinal.continuum) :
    ¬ IsQSet X := fun hQ ↦
  not_lt_of_ge (hX ▸ two_pow_mk_le_continuum_of_isQSet hQ) (Cardinal.cantor Cardinal.continuum)

/-- Under `Cardinal.ContinuumHypothesis`, no uncountable subset $X \subseteq \mathbb{R}$ has
every subset relatively $G_\delta$. -/
theorem not_hasEverySubsetRelativelyGδ_of_continuumHypothesis_of_not_countable
    (hCH : Cardinal.ContinuumHypothesis) {X : Set ℝ} (hX : ¬ X.Countable) :
    ¬ HasEverySubsetRelativelyGδ X := by
  intro hGδ
  have hmk : Cardinal.mk X = Cardinal.continuum := by
    refine le_antisymm (Cardinal.mk_real ▸ Cardinal.mk_set_le X) ?_
    rw [Cardinal.continuumHypothesis_iff.mp hCH, Cardinal.aleph_one_le_iff, not_le.symm]
    rwa [Cardinal.le_aleph0_iff_set_countable]
  exact not_lt_of_ge (hmk ▸ two_pow_mk_le_continuum_of_hasEverySubsetRelativelyGδ hGδ)
    (Cardinal.cantor Cardinal.continuum)

/-- Under `Cardinal.ContinuumHypothesis`, no subset $X \subseteq \mathbb{R}$ is a $Q$-set. -/
theorem not_isQSet_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) (X : Set ℝ) :
    ¬ IsQSet X := fun hQ ↦
  not_hasEverySubsetRelativelyGδ_of_continuumHypothesis_of_not_countable hCH hQ.not_countable
    hQ.hasEverySubsetRelativelyGδ

/-- The entire real line $\mathbb{R}$ (`Set.univ`) is not a $Q$-set. -/
theorem not_isQSet_univ : ¬ IsQSet Set.univ :=
  not_isQSet_of_mk_eq_continuum Cardinal.mk_univ_real

/-- Under `Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)`, there exists a $Q$-set
$X \subseteq \mathbb{R}$. -/
theorem exists_isQSet_of_martinsAxiom_aleph_one
    (hma1 : Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1)) :
    ∃ X : Set ℝ, IsQSet X := by
  rcases Descriptive.exists_uncountable_qSet_real_of_martinsAxiom_aleph_one hma1 with
    ⟨X, hXunc, hXQ⟩
  exact ⟨X, isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ.mpr
    ⟨hXunc, hasEverySubsetRelativelyGδ_iff_descriptive_isQSet.mpr hXQ⟩⟩

/-! ### $\lambda$-Sets, Concentration, and Pseudonormal Spaces -/

/-- A subset $X \subseteq \mathbb{R}$ is a **$\lambda$-set** if every countable subset
$A \subseteq X$ is relatively $G_\delta$ in $X$. -/
def IsLambdaSet (X : Set ℝ) : Prop := ∀ A ⊆ X, A.Countable → IsRelativelyGδ X A

lemma isLambdaSet_def (X : Set ℝ) :
    IsLambdaSet X = (∀ A ⊆ X, A.Countable → IsRelativelyGδ X A) := by rfl

@[simp, grind =] lemma isLambdaSet_iff {X : Set ℝ} :
    IsLambdaSet X ↔ ∀ A ⊆ X, A.Countable → IsRelativelyGδ X A := by rfl

/-- Every $Q$-set is a $\lambda$-set. -/
theorem IsQSet.isLambdaSet {X : Set ℝ} (hX : IsQSet X) : IsLambdaSet X := by
  rw [isLambdaSet_iff]
  intro A hAX _
  exact hX.hasEverySubsetRelativelyGδ A hAX

/-- Every countable subset $X \subseteq \mathbb{R}$ is a $\lambda$-set. -/
theorem Set.Countable.isLambdaSet {X : Set ℝ} (hX : X.Countable) : IsLambdaSet X := by
  rw [isLambdaSet_iff]
  intro A hAX _
  exact hasEverySubsetRelativelyGδ_of_countable hX A hAX

/-- The entire real line $\mathbb{R}$ (`Set.univ`) is not a $\lambda$-set, because $\mathbb{Q}$ is
countable and dense in the Baire space $\mathbb{R}$ with dense complement and therefore is not
$G_\delta$. -/
theorem not_isLambdaSet_univ : ¬ IsLambdaSet Set.univ := by
  intro hlam
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQrel : IsRelativelyGδ Set.univ Q :=
    (isLambdaSet_iff.mp hlam) Q (Set.subset_univ Q) (Set.countable_range _)
  rw [isRelativelyGδ_iff, isGδ_iff_eq_iInter_nat] at hQrel
  rcases hQrel with ⟨V, hVopen, hVeq⟩
  have hU : ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ Subtype.val ⁻¹' U = V n := fun n ↦
    isOpen_induced_iff.mp (hVopen n)
  choose U hUopen hUpre using hU
  have hQ_gδ : IsGδ Q := by
    rw [isGδ_iff_eq_iInter_nat]
    refine ⟨U, hUopen, ?_⟩
    ext x
    rw [Set.mem_iInter]
    have hx := Set.ext_iff.mp hVeq ⟨x, trivial⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← hUpre, Set.mem_preimage] at hx
    exact hx
  have hQc_eq : Qᶜ = ⋂ q : ℚ, ({(q : ℝ)}ᶜ : Set ℝ) := by ext x; simp [Q, eq_comm]
  have hQc_gδ : IsGδ Qᶜ :=
    hQc_eq ▸ IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl
  have hQc_dense : Dense Qᶜ :=
    hQc_eq ▸ dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl)
      fun q ↦ dense_compl_singleton (q : ℝ)
  have hempty_dense : Dense (∅ : Set ℝ) := by
    have hinter : (⋂ b : Bool, cond b Q Qᶜ) = (∅ : Set ℝ) := by ext x; simp
    rw [← hinter]
    exact dense_iInter_of_Gδ (Bool.forall_bool.mpr ⟨hQc_gδ, hQ_gδ⟩)
      (Bool.forall_bool.mpr ⟨hQc_dense, Rat.denseRange_cast⟩)
  exact Set.not_nonempty_empty hempty_dense.nonempty

/-- A subset $X \subseteq \mathbb{R}$ is **concentrated on $D$** if $X \setminus U$ is countable
for every Euclidean open set $U \subseteq \mathbb{R}$ containing $D$. -/
def IsConcentratedOn (X D : Set ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → D ⊆ U → (X \ U).Countable

lemma isConcentratedOn_def (X D : Set ℝ) :
    IsConcentratedOn X D = (∀ U : Set ℝ, IsOpen U → D ⊆ U → (X \ U).Countable) := by rfl

@[simp, grind =] lemma isConcentratedOn_iff {X D : Set ℝ} :
    IsConcentratedOn X D ↔ ∀ U : Set ℝ, IsOpen U → D ⊆ U → (X \ U).Countable := by rfl

/-- A subset $X \subseteq \mathbb{R}$ is **concentrated on the rationals** if it is concentrated
on the image of $\mathbb{Q}$ in $\mathbb{R}$. -/
def IsConcentratedOnRationals (X : Set ℝ) : Prop :=
  IsConcentratedOn X (Set.range ((↑) : ℚ → ℝ))

lemma isConcentratedOnRationals_def (X : Set ℝ) :
    IsConcentratedOnRationals X = IsConcentratedOn X (Set.range ((↑) : ℚ → ℝ)) := by rfl

@[simp, grind =] lemma isConcentratedOnRationals_iff {X : Set ℝ} :
    IsConcentratedOnRationals X ↔ IsConcentratedOn X (Set.range ((↑) : ℚ → ℝ)) := by rfl

/-- If an uncountable set $X \subseteq \mathbb{R}$ is concentrated on a countable subset
$D \subseteq X$, then $D$ is not relatively $G_\delta$ in $X$. -/
theorem not_isRelativelyGδ_of_isConcentratedOn {X D : Set ℝ} (hDX : D ⊆ X) (hD : D.Countable)
    (hconc : IsConcentratedOn X D) (hX : ¬ X.Countable) : ¬ IsRelativelyGδ X D := by
  intro hgδ
  rw [isRelativelyGδ_iff, isGδ_iff_eq_iInter_nat] at hgδ
  rcases hgδ with ⟨V, hVopen, hVeq⟩
  have hU : ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ Subtype.val ⁻¹' U = V n := fun n ↦
    isOpen_induced_iff.mp (hVopen n)
  choose U hUopen hUpre using hU
  have hDU : ∀ n : ℕ, D ⊆ U n := fun n d hd ↦ by
    have hmem : (⟨d, hDX hd⟩ : X) ∈ V n := Set.mem_iInter.mp (hVeq ▸ hd) n
    rwa [← hUpre n] at hmem
  have hsdiff : X \ D = ⋃ n, (X \ U n) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion]
    refine ⟨fun ⟨hxX, hxD⟩ ↦ ?_, fun ⟨n, hxX, hxUn⟩ ↦ ⟨hxX, fun hxD ↦ hxUn (hDU n hxD)⟩⟩
    have hnot : (⟨x, hxX⟩ : X) ∉ ⋂ n, V n := hVeq ▸ hxD
    rw [Set.mem_iInter, not_forall] at hnot
    rcases hnot with ⟨n, hxn⟩
    rw [← hUpre n] at hxn
    exact ⟨n, hxX, hxn⟩
  apply hX
  rw [(Set.sdiff_union_of_subset hDX).symm, hsdiff]
  exact (Set.countable_iUnion fun n ↦ (isConcentratedOn_iff.mp hconc) (U n) (hUopen n)
    (hDU n)).union hD

/-- If an uncountable set $X \subseteq \mathbb{R}$ is concentrated on a countable subset
$D \subseteq X$, then $X$ is not a $\lambda$-set. -/
theorem not_isLambdaSet_of_isConcentratedOn {X D : Set ℝ} (hDX : D ⊆ X) (hD : D.Countable)
    (hconc : IsConcentratedOn X D) (hX : ¬ X.Countable) : ¬ IsLambdaSet X :=
  fun hlam ↦ not_isRelativelyGδ_of_isConcentratedOn hDX hD hconc hX
    ((isLambdaSet_iff.mp hlam) D hDX hD)

/-- If an uncountable set $X \subseteq \mathbb{R}$ is concentrated on a countable subset
$D \subseteq X$, then $X$ is not a $Q$-set. -/
theorem not_isQSet_of_isConcentratedOn {X D : Set ℝ} (hDX : D ⊆ X) (hD : D.Countable)
    (hconc : IsConcentratedOn X D) (hX : ¬ X.Countable) : ¬ IsQSet X :=
  fun hQ ↦ not_isLambdaSet_of_isConcentratedOn hDX hD hconc hX hQ.isLambdaSet

/-- A topological space $Y$ is **pseudonormal** if every pair of disjoint closed subsets $A, B$ of
$Y$, at least one of which is countable, admits separated neighborhoods (`SeparatedNhds A B`). -/
def IsPseudonormalSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ ⦃A B : Set Y⦄, IsClosed A → IsClosed B → Disjoint A B →
    (A.Countable ∨ B.Countable) → SeparatedNhds A B

lemma isPseudonormalSpace_def (Y : Type*) [TopologicalSpace Y] :
    IsPseudonormalSpace Y =
      (∀ ⦃A B : Set Y⦄, IsClosed A → IsClosed B → Disjoint A B →
        (A.Countable ∨ B.Countable) → SeparatedNhds A B) := by rfl

@[simp, grind =] lemma isPseudonormalSpace_iff {Y : Type*} [TopologicalSpace Y] :
    IsPseudonormalSpace Y ↔
      ∀ ⦃A B : Set Y⦄, IsClosed A → IsClosed B → Disjoint A B →
        (A.Countable ∨ B.Countable) → SeparatedNhds A B := by rfl

/-- One-sided characterization of `IsPseudonormalSpace`: by symmetry of `Disjoint` and
`SeparatedNhds`, it suffices to separate disjoint closed sets $A, B$ when $B$ is countable. -/
theorem isPseudonormalSpace_iff_countable_right {Y : Type*} [TopologicalSpace Y] :
    IsPseudonormalSpace Y ↔
      ∀ ⦃A B : Set Y⦄, IsClosed A → IsClosed B → Disjoint A B →
        B.Countable → SeparatedNhds A B := by
  rw [isPseudonormalSpace_iff]
  refine ⟨fun h A B hA hB hdisj hBc ↦ h hA hB hdisj (Or.inr hBc), ?_⟩
  rintro h A B hA hB hdisj (hAc | hBc)
  · exact (h hB hA hdisj.symm hAc).symm
  · exact h hA hB hdisj hBc

/-- Every normal topological space is pseudonormal. -/
theorem IsPseudonormalSpace.of_normalSpace (Y : Type*) [TopologicalSpace Y] [NormalSpace Y] :
    IsPseudonormalSpace Y := by
  rw [isPseudonormalSpace_iff]
  exact fun _ _ hA hB hdisj _ ↦ normal_separation hA hB hdisj

/-! ### $n$-Entangled Sets and Monotone Maps -/

/-- Two $n$-tuples $x, y : \mathrm{Fin}\, n \to \mathbb{R}$ realize the Boolean order type
$s : \mathrm{Fin}\, n \to \mathrm{Bool}$ if $x_i < y_i \iff s_i = \mathrm{false}$ for every $i$. -/
def HasTupleOrderType {n : ℕ} (s : Fin n → Bool) (x y : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (x i < y i ↔ s i = false)

lemma hasTupleOrderType_def {n : ℕ} (s : Fin n → Bool) (x y : Fin n → ℝ) :
    HasTupleOrderType s x y = (∀ i : Fin n, (x i < y i ↔ s i = false)) := by rfl

@[simp, grind =] lemma hasTupleOrderType_iff {n : ℕ} {s : Fin n → Bool} {x y : Fin n → ℝ} :
    HasTupleOrderType s x y ↔ ∀ i : Fin n, (x i < y i ↔ s i = false) := by rfl

/-- A family $A \subseteq L^n$ is a **family of pairwise disjoint injective $n$-tuples in $L$** if
each tuple in $A$ has coordinates in $L$ that are pairwise distinct (`Function.Injective x`), and
any two distinct tuples in $A$ have disjoint coordinate ranges. -/
def IsDisjointInjTupleFamily (n : ℕ) (L : Set ℝ) (A : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ A, (∀ i, x i ∈ L) ∧ Function.Injective x) ∧
    A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y)

lemma isDisjointInjTupleFamily_def (n : ℕ) (L : Set ℝ) (A : Set (Fin n → ℝ)) :
    IsDisjointInjTupleFamily n L A =
      ((∀ x ∈ A, (∀ i, x i ∈ L) ∧ Function.Injective x) ∧
        A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y)) := by rfl

@[simp, grind =] lemma isDisjointInjTupleFamily_iff {n : ℕ} {L : Set ℝ} {A : Set (Fin n → ℝ)} :
    IsDisjointInjTupleFamily n L A ↔
      (∀ x ∈ A, (∀ i, x i ∈ L) ∧ Function.Injective x) ∧
        A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y) := by rfl

/-- Downward monotonicity of `IsDisjointInjTupleFamily` in $A$ and upward monotonicity in $L$. -/
theorem IsDisjointInjTupleFamily.mono {n : ℕ} {L₁ L₂ : Set ℝ} {A₁ A₂ : Set (Fin n → ℝ)}
    (h : IsDisjointInjTupleFamily n L₁ A₂) (hL : L₁ ⊆ L₂) (hA : A₁ ⊆ A₂) :
    IsDisjointInjTupleFamily n L₂ A₁ :=
  ⟨fun x hx ↦ ⟨fun i ↦ hL ((h.1 x (hA hx)).1 i), (h.1 x (hA hx)).2⟩, h.2.mono hA⟩

/-- Distinct tuples in an `IsDisjointInjTupleFamily` disagree at every pair of coordinates. -/
theorem IsDisjointInjTupleFamily.ne_of_ne {n : ℕ} {L : Set ℝ} {A : Set (Fin n → ℝ)}
    (h : IsDisjointInjTupleFamily n L A) {x y : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (i j : Fin n) : x i ≠ y j :=
  fun heq ↦ Set.disjoint_left.mp (h.2 hx hy hne) ⟨i, rfl⟩ ⟨j, heq.symm⟩

/-- A family $A \subseteq (L)^n$ is a **family of pairwise disjoint strictly increasing $n$-tuples
in $L$** if each tuple in $A$ has coordinates in $L$ in strictly increasing order
($x_0 < x_1 < \dots < x_{n-1}$, `StrictMono x`), and any two distinct tuples in $A$ have disjoint
coordinate ranges. -/
def IsDisjointIncTupleFamily (n : ℕ) (L : Set ℝ) (A : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ A, (∀ i, x i ∈ L) ∧ StrictMono x) ∧
    A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y)

lemma isDisjointIncTupleFamily_def (n : ℕ) (L : Set ℝ) (A : Set (Fin n → ℝ)) :
    IsDisjointIncTupleFamily n L A =
      ((∀ x ∈ A, (∀ i, x i ∈ L) ∧ StrictMono x) ∧
        A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y)) := by rfl

@[simp, grind =] lemma isDisjointIncTupleFamily_iff {n : ℕ} {L : Set ℝ} {A : Set (Fin n → ℝ)} :
    IsDisjointIncTupleFamily n L A ↔
      (∀ x ∈ A, (∀ i, x i ∈ L) ∧ StrictMono x) ∧
        A.Pairwise fun x y ↦ Disjoint (Set.range x) (Set.range y) := by rfl

/-- Downward monotonicity of `IsDisjointIncTupleFamily` in $A$ and upward monotonicity in $L$. -/
theorem IsDisjointIncTupleFamily.mono {n : ℕ} {L₁ L₂ : Set ℝ} {A₁ A₂ : Set (Fin n → ℝ)}
    (h : IsDisjointIncTupleFamily n L₁ A₂) (hL : L₁ ⊆ L₂) (hA : A₁ ⊆ A₂) :
    IsDisjointIncTupleFamily n L₂ A₁ :=
  ⟨fun x hx ↦ ⟨fun i ↦ hL ((h.1 x (hA hx)).1 i), (h.1 x (hA hx)).2⟩, h.2.mono hA⟩

/-- Distinct tuples in an `IsDisjointIncTupleFamily` disagree at every pair of coordinates. -/
theorem IsDisjointIncTupleFamily.ne_of_ne {n : ℕ} {L : Set ℝ} {A : Set (Fin n → ℝ)}
    (h : IsDisjointIncTupleFamily n L A) {x y : Fin n → ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (i j : Fin n) : x i ≠ y j :=
  fun heq ↦ Set.disjoint_left.mp (h.2 hx hy hne) ⟨i, rfl⟩ ⟨j, heq.symm⟩

/-- Every `IsDisjointIncTupleFamily` is an `IsDisjointInjTupleFamily`. -/
theorem IsDisjointIncTupleFamily.isDisjointInjTupleFamily {n : ℕ} {L : Set ℝ}
    {A : Set (Fin n → ℝ)} (h : IsDisjointIncTupleFamily n L A) :
    IsDisjointInjTupleFamily n L A :=
  ⟨fun x hx ↦ ⟨(h.1 x hx).1, (h.1 x hx).2.injective⟩, h.2⟩

/-- A subset $L \subseteq \mathbb{R}$ is **$n$-entangled** if every pairwise disjoint family
$A \subseteq (L)^n$ of strictly increasing $n$-tuples of cardinality $\aleph_1$ realizes every
Boolean order type $s \in 2^n$ on a pair of distinct tuples $x, y \in A$. -/
def IsNEntangled (n : ℕ) (L : Set ℝ) : Prop :=
  ∀ A : Set (Fin n → ℝ), IsDisjointIncTupleFamily n L A →
    Cardinal.mk A = Cardinal.aleph 1 →
      ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y

lemma isNEntangled_def (n : ℕ) (L : Set ℝ) :
    IsNEntangled n L =
      (∀ A : Set (Fin n → ℝ), IsDisjointIncTupleFamily n L A →
        Cardinal.mk A = Cardinal.aleph 1 →
          ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y) := by rfl

@[simp, grind =] lemma isNEntangled_iff {n : ℕ} {L : Set ℝ} :
    IsNEntangled n L ↔
      ∀ A : Set (Fin n → ℝ), IsDisjointIncTupleFamily n L A →
        Cardinal.mk A = Cardinal.aleph 1 →
          ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y := by rfl

/-- Equivalent characterization of `IsNEntangled n L` quantifying over arbitrary uncountable
disjoint strictly increasing tuple families $A \subseteq (L)^n$. -/
theorem isNEntangled_iff_uncountable {n : ℕ} {L : Set ℝ} :
    IsNEntangled n L ↔
      ∀ A : Set (Fin n → ℝ), IsDisjointIncTupleFamily n L A → ¬ A.Countable →
        ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y := by
  constructor
  · intro hent A hfam hAunc s
    have hle : Cardinal.aleph 1 ≤ Cardinal.mk A := by
      rw [Cardinal.aleph_one_le_iff, not_le.symm, Cardinal.le_aleph0_iff_set_countable]
      exact hAunc
    rcases Cardinal.le_mk_iff_exists_subset.mp hle with ⟨A', hA'sub, hA'mk⟩
    rcases hent A' (hfam.mono Subset.rfl hA'sub) hA'mk s with ⟨x, hx, y, hy, hne, htype⟩
    exact ⟨x, hA'sub hx, y, hA'sub hy, hne, htype⟩
  · intro hent A hfam hAmk s
    apply hent A hfam _ s
    rw [← Cardinal.le_aleph0_iff_set_countable, hAmk, not_le]
    exact Cardinal.aleph0_lt_aleph_one

private lemma exists_perm_subfamily_strictMono {n : ℕ} {L : Set ℝ} {A : Set (Fin n → ℝ)}
    (hfam : IsDisjointInjTupleFamily n L A) (hAunc : ¬ A.Countable) :
    ∃ (σ : Equiv.Perm (Fin n)) (A' : Set (Fin n → ℝ)),
      A' ⊆ A ∧ Cardinal.mk A' = Cardinal.aleph 1 ∧ (∀ x ∈ A', StrictMono (x ∘ σ)) := by
  let P : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ ↦ {x ∈ A | StrictMono (x ∘ σ)}
  have hcov : A = ⋃ σ : Equiv.Perm (Fin n), P σ := by
    ext x
    simp only [P, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨Tuple.sort x, hx, ?_⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective
      ((hfam.1 x hx).2.comp (Tuple.sort x).injective)
  have hex : ∃ σ : Equiv.Perm (Fin n), ¬ (P σ).Countable := by
    by_contra hall
    push Not at hall
    exact hAunc (hcov ▸ Set.countable_iUnion hall)
  rcases hex with ⟨σ, hPunc⟩
  have hle : Cardinal.aleph 1 ≤ Cardinal.mk (P σ) := by
    rw [Cardinal.aleph_one_le_iff, not_le.symm, Cardinal.le_aleph0_iff_set_countable]
    exact hPunc
  rcases Cardinal.le_mk_iff_exists_subset.mp hle with ⟨A', hA'sub, hA'mk⟩
  exact ⟨σ, A', hA'sub.trans (fun _ hx ↦ hx.1), hA'mk, fun x hx ↦ (hA'sub hx).2⟩

/-- Equivalent characterization of `IsNEntangled n L` over pairwise disjoint injective tuple
families of size $\aleph_1$ (via pigeonhole over `Equiv.Perm (Fin n)`). -/
theorem isNEntangled_iff_isDisjointInjTupleFamily {n : ℕ} {L : Set ℝ} :
    IsNEntangled n L ↔
      ∀ A : Set (Fin n → ℝ), IsDisjointInjTupleFamily n L A →
        Cardinal.mk A = Cardinal.aleph 1 →
          ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y := by
  constructor
  · intro hent A hfam hAmk s
    have hAunc : ¬ A.Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, hAmk, not_le]
      exact Cardinal.aleph0_lt_aleph_one
    rcases exists_perm_subfamily_strictMono hfam hAunc with ⟨σ, A', hA'sub, hA'mk, hA'mono⟩
    let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ x ∘ σ
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      ext i; simpa [φ] using congrFun hxy (σ.symm i)
    let B : Set (Fin n → ℝ) := φ '' A'
    have hBmk : Cardinal.mk B = Cardinal.aleph 1 := (Cardinal.mk_image_eq hφ_inj).trans hA'mk
    have hBfam : IsDisjointIncTupleFamily n L B := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hxA', rfl⟩
        exact ⟨fun i ↦ (hfam.1 x (hA'sub hxA')).1 (σ i), hA'mono x hxA'⟩
      · rintro _ ⟨x, hxA', rfl⟩ _ ⟨y, hyA', rfl⟩ hne
        have hdisj := hfam.2 (hA'sub hxA') (hA'sub hyA') (fun h ↦ hne (congrArg φ h))
        simpa [φ, σ.surjective.range_comp] using hdisj
    rcases hent B hBfam hBmk (s ∘ σ) with ⟨_, ⟨x, hxA', rfl⟩, _, ⟨y, hyA', rfl⟩, hne, htype⟩
    refine ⟨x, hA'sub hxA', y, hA'sub hyA', fun h ↦ hne (congrArg φ h), fun i ↦ ?_⟩
    simpa [φ] using htype (σ.symm i)
  · intro hent A hfam hAmk s
    exact hent A hfam.isDisjointInjTupleFamily hAmk s

/-- Equivalent characterization of `IsNEntangled n L` over arbitrary uncountable pairwise disjoint
injective tuple families in $L^n$. -/
theorem isNEntangled_iff_uncountable_inj {n : ℕ} {L : Set ℝ} :
    IsNEntangled n L ↔
      ∀ A : Set (Fin n → ℝ), IsDisjointInjTupleFamily n L A → ¬ A.Countable →
        ∀ s : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ HasTupleOrderType s x y := by
  rw [isNEntangled_iff_isDisjointInjTupleFamily]
  constructor
  · intro hent A hfam hAunc s
    have hle : Cardinal.aleph 1 ≤ Cardinal.mk A := by
      rw [Cardinal.aleph_one_le_iff, not_le.symm, Cardinal.le_aleph0_iff_set_countable]
      exact hAunc
    rcases Cardinal.le_mk_iff_exists_subset.mp hle with ⟨A', hA'sub, hA'mk⟩
    rcases hent A' (hfam.mono Subset.rfl hA'sub) hA'mk s with ⟨x, hx, y, hy, hne, htype⟩
    exact ⟨x, hA'sub hx, y, hA'sub hy, hne, htype⟩
  · intro hent A hfam hAmk s
    apply hent A hfam _ s
    rw [← Cardinal.le_aleph0_iff_set_countable, hAmk, not_le]
    exact Cardinal.aleph0_lt_aleph_one

/-- A subset $L \subseteq \mathbb{R}$ is **entangled** if it is $n$-entangled for all
$n \in \mathbb{N}$. -/
def IsEntangled (L : Set ℝ) : Prop := ∀ n : ℕ, IsNEntangled n L

lemma isEntangled_def (L : Set ℝ) : IsEntangled L = (∀ n : ℕ, IsNEntangled n L) := by rfl

@[simp, grind =] lemma isEntangled_iff {L : Set ℝ} :
    IsEntangled L ↔ ∀ n : ℕ, IsNEntangled n L := by rfl

private lemma one_lt_aleph_one : (1 : Cardinal.{0}) < Cardinal.aleph 1 :=
  (Cardinal.natCast_lt_aleph0 (n := 1)).trans Cardinal.aleph0_lt_aleph_one

/-- Every subset $L \subseteq \mathbb{R}$ is vacuously $0$-entangled, because
$\mathrm{Fin}\, 0 \to \mathbb{R}$ is a singleton. -/
theorem isNEntangled_zero (L : Set ℝ) : IsNEntangled 0 L := by
  intro A _ hAmk
  exfalso
  have hle : Cardinal.mk A ≤ 1 :=
    Cardinal.mk_le_one_iff_set_subsingleton.mpr Set.subsingleton_of_subsingleton
  exact not_lt_of_ge (hAmk ▸ hle) one_lt_aleph_one

/-- Every subset $L \subseteq \mathbb{R}$ is $1$-entangled. -/
theorem isNEntangled_one (L : Set ℝ) : IsNEntangled 1 L := by
  intro A hfam hAmk s
  have hnt : A.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    exact not_lt_of_ge (hAmk ▸ Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub) one_lt_aleph_one
  rcases hnt with ⟨x, hxA, y, hyA, hxy⟩
  have hxy0 : x 0 ≠ y 0 := hfam.ne_of_ne hxA hyA hxy 0 0
  cases hs0 : s 0 with
  | false =>
    rcases lt_or_gt_of_ne hxy0 with hlt | hgt
    · exact ⟨x, hxA, y, hyA, hxy, Fin.forall_fin_one.mpr (by simp [hs0, hlt])⟩
    · exact ⟨y, hyA, x, hxA, hxy.symm, Fin.forall_fin_one.mpr (by simp [hs0, hgt])⟩
  | true =>
    rcases lt_or_gt_of_ne hxy0 with hlt | hgt
    · exact ⟨y, hyA, x, hxA, hxy.symm, Fin.forall_fin_one.mpr (by simp [hs0, not_lt.mpr hlt.le])⟩
    · exact ⟨x, hxA, y, hyA, hxy, Fin.forall_fin_one.mpr (by simp [hs0, not_lt.mpr hgt.le])⟩

/-- Every countable subset $L \subseteq \mathbb{R}$ is vacuously entangled. -/
theorem Set.Countable.isEntangled {L : Set ℝ} (hL : L.Countable) : IsEntangled L := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isNEntangled_zero L
  · rw [isNEntangled_iff_uncountable]
    intro A hfam hAunc
    exfalso
    let i₀ : Fin n := ⟨0, hn⟩
    let φ : A → L := fun x ↦ ⟨x.1 i₀, (hfam.1 x.1 x.2).1 i₀⟩
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
      by_contra hne
      exact hfam.ne_of_ne x.2 y.2 (fun h ↦ hne (Subtype.ext h)) i₀ i₀ (congrArg Subtype.val hxy)
    have : Countable L := hL.to_subtype
    have : Countable A := hφ_inj.countable
    exact hAunc (Set.to_countable A)

/-- The entire real line $\mathbb{R}$ (`Set.univ`) is not $2$-entangled: the translation family
$\{(t, t + 1) \mid t \in D\}$ on an $\aleph_1$-subset $D \subseteq (-1, 0)$ consists of pairwise
disjoint strictly increasing pairs and omits the order type $(\mathrm{false}, \mathrm{true})$. -/
theorem not_isNEntangled_two_univ : ¬ IsNEntangled 2 Set.univ := by
  intro hent
  have hIoo_mk : Cardinal.mk (Set.Ioo (-1 : ℝ) 0) = Cardinal.continuum :=
    Cardinal.mk_Ioo_real (by norm_num)
  have hle : Cardinal.aleph 1 ≤ Cardinal.mk (Set.Ioo (-1 : ℝ) 0) :=
    hIoo_mk ▸ Cardinal.aleph_one_le_continuum
  rcases Cardinal.le_mk_iff_exists_subset.mp hle with ⟨D, hDsub, hDmk⟩
  let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, t + 1]
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ congrFun h 0
  let A : Set (Fin 2 → ℝ) := φ '' D
  have hAmk : Cardinal.mk A = Cardinal.aleph 1 := (Cardinal.mk_image_eq hφ_inj).trans hDmk
  have hfam : IsDisjointIncTupleFamily 2 Set.univ A := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, _, rfl⟩
      refine ⟨fun _ ↦ trivial, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp [φ] at hij ⊢ <;>
        first | exact absurd rfl hij.ne | exact absurd hij (by omega) | linarith
    · rintro _ ⟨t₁, ht₁D, rfl⟩ _ ⟨t₂, ht₂D, rfl⟩ hne
      have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg φ h)
      have ht₁ := hDsub ht₁D
      have ht₂ := hDsub ht₂D
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
      fin_cases i <;> fin_cases j <;> dsimp [φ] at hij <;>
        first | exact htne hij.symm | exact htne (by linarith) | linarith [ht₁.1, ht₁.2, ht₂.1,
          ht₂.2]
  rcases hent A hfam hAmk ![false, true] with ⟨_, ⟨t₁, _, rfl⟩, _, ⟨t₂, _, rfl⟩, _, htype⟩
  have h0 : t₁ < t₂ := by simpa [φ] using (htype 0).mpr rfl
  have h1 : ¬ (t₁ + 1 < t₂ + 1) := by simpa [φ] using (htype 1).mp
  linarith

/-- The entire real line $\mathbb{R}$ (`Set.univ`) is not entangled. -/
theorem not_isEntangled_univ : ¬ IsEntangled Set.univ :=
  fun h ↦ not_isNEntangled_two_univ (h 2)

private lemma exists_uncountable_disjointPairFamily_of_injective {L D : Set ℝ} (hDL : D ⊆ L)
    {g : D → ℝ} (hgL : ∀ x : D, g x ∈ L) (hginj : Function.Injective g)
    (hunc : ¬ {x : D | g x ≠ x.1}.Countable) :
    ∃ S : Set D, ¬ S.Countable ∧
      IsDisjointInjTupleFamily 2 L ((fun x : D ↦ ![x.1, g x]) '' S) ∧
      ¬ ((fun x : D ↦ ![x.1, g x]) '' S).Countable := by
  let Slt : ℚ → Set D := fun q ↦ {x : D | x.1 < (q : ℝ) ∧ (q : ℝ) < g x}
  let Sgt : ℚ → Set D := fun q ↦ {x : D | g x < (q : ℝ) ∧ (q : ℝ) < x.1}
  have hcov : {x : D | g x ≠ x.1} = (⋃ q : ℚ, Slt q) ∪ (⋃ q : ℚ, Sgt q) := by
    ext x
    simp only [Slt, Sgt, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    refine ⟨fun hne ↦ ?_, fun h ↦ by rcases h with ⟨q, h₁, h₂⟩ | ⟨q, h₁, h₂⟩ <;> linarith⟩
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · rcases exists_rat_btwn hlt with ⟨q, hq₁, hq₂⟩
      exact Or.inl ⟨q, hq₁, hq₂⟩
    · rcases exists_rat_btwn hgt with ⟨q, hq₁, hq₂⟩
      exact Or.inr ⟨q, hq₁, hq₂⟩
  have hex_S : ∃ S : Set D, ¬ S.Countable ∧
      ((∃ q : ℚ, S = Slt q) ∨ (∃ q : ℚ, S = Sgt q)) := by
    by_contra hall
    apply hunc
    rw [hcov]
    refine (Set.countable_iUnion fun q ↦ ?_).union (Set.countable_iUnion fun q ↦ ?_)
    · exact by_contra fun hc ↦ hall ⟨Slt q, hc, Or.inl ⟨q, rfl⟩⟩
    · exact by_contra fun hc ↦ hall ⟨Sgt q, hc, Or.inr ⟨q, rfl⟩⟩
  rcases hex_S with ⟨S, hSunc, hSq⟩
  let ψ : D → (Fin 2 → ℝ) := fun x ↦ ![x.1, g x]
  have hψ_inj : Function.Injective ψ := fun x y h ↦ Subtype.ext (congrFun h 0)
  have himg_unc : ¬ (ψ '' S).Countable := fun hc ↦ by
    have hpre := hc.preimage hψ_inj
    rw [Set.preimage_image_eq S hψ_inj] at hpre
    exact hSunc hpre
  refine ⟨S, hSunc, ⟨?_, ?_⟩, himg_unc⟩
  · rintro _ ⟨x, hxS, rfl⟩
    refine ⟨Fin.forall_fin_two.mpr ⟨hDL x.2, hgL x⟩, fun i j hij ↦ ?_⟩
    have hxne : x.1 ≠ g x := by rcases hSq with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> linarith [hxS.1, hxS.2]
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxne
    · exact absurd hij hxne.symm
    · rfl
  · rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg ψ h)
    have hxne_y : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hgx_ne_gy : g x ≠ g y := fun h ↦ hxy (hginj h)
    have hx_ne_gy : x.1 ≠ g y ∧ g x ≠ y.1 := by
      rcases hSq with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨by linarith [hxS.1, hyS.2], by linarith [hxS.2, hyS.1]⟩
      · exact ⟨by linarith [hxS.2, hyS.1], by linarith [hxS.1, hyS.2]⟩
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hij⟩
    fin_cases i <;> fin_cases j <;> dsimp [ψ] at hij
    · exact hxne_y hij.symm
    · exact hx_ne_gy.1 hij.symm
    · exact hx_ne_gy.2 hij.symm
    · exact hgx_ne_gy hij.symm

/-- On any $2$-entangled subset $L \subseteq \mathbb{R}$, every subset $D \subseteq L$ admitting a
strictly decreasing map $g : D \to \mathbb{R}$ with $g(D) \subseteq L$ is countable. -/
theorem IsNEntangled.countable_of_strictAnti {L D : Set ℝ} (hL : IsNEntangled 2 L)
    (hDL : D ⊆ L) (g : D → ℝ) (hgL : ∀ x : D, g x ∈ L) (hg : StrictAnti g) :
    D.Countable := by
  by_contra hDunc
  have hfix_sub : ({x : D | g x = x.1} : Set D).Subsingleton := fun x hx y hy ↦ by
    dsimp at hx hy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exfalso; have := hg hlt; have : x.1 < y.1 := hlt; linarith
    · exact heq
    · exfalso; have := hg hgt; have : y.1 < x.1 := hgt; linarith
  have hunc_nonfix : ¬ ({x : D | g x ≠ x.1} : Set D).Countable := fun hc ↦ by
    have huniv : (Set.univ : Set D) = {x : D | g x ≠ x.1} ∪ {x : D | g x = x.1} := by
      ext x; exact ⟨fun _ ↦ ne_or_eq (g x) x.1, fun _ ↦ trivial⟩
    have : Countable D := Set.countable_univ_iff.mp (huniv ▸ hc.union hfix_sub.countable)
    exact hDunc (Set.to_countable D)
  rcases exists_uncountable_disjointPairFamily_of_injective hDL hgL hg.injective hunc_nonfix with
    ⟨_, -, hfam, hAunc⟩
  rcases isNEntangled_iff_uncountable_inj.mp hL _ hfam hAunc ![false, false] with
    ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, _, htype⟩
  rw [hasTupleOrderType_iff] at htype
  have h0 : x < y := Subtype.mk_lt_mk.mpr (by simpa using (htype 0).mpr rfl)
  have h1 : g x < g y := by simpa using (htype 1).mpr rfl
  exact lt_irrefl (g x) (h1.trans (hg h0))

/-- On any $2$-entangled subset $L \subseteq \mathbb{R}$, for every $D \subseteq L$ and every
strictly increasing map $g : D \to \mathbb{R}$ with $g(D) \subseteq L$, the non-fixed locus
$\{x \in D \mid g(x) \neq x\}$ is countable. -/
theorem IsNEntangled.countable_nonfixed_of_strictMono {L D : Set ℝ} (hL : IsNEntangled 2 L)
    (hDL : D ⊆ L) (g : D → ℝ) (hgL : ∀ x : D, g x ∈ L) (hg : StrictMono g) :
    {x : D | g x ≠ x.1}.Countable := by
  by_contra hunc
  rcases exists_uncountable_disjointPairFamily_of_injective hDL hgL hg.injective hunc with
    ⟨_, -, hfam, hAunc⟩
  rcases isNEntangled_iff_uncountable_inj.mp hL _ hfam hAunc ![false, true] with
    ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, _, htype⟩
  rw [hasTupleOrderType_iff] at htype
  have h0 : x < y := Subtype.mk_lt_mk.mpr (by simpa using (htype 0).mpr rfl)
  have h1 : ¬ (g x < g y) := by simpa using (htype 1).mp
  exact h1 (hg h0)

/-- Every uncountable subset $E \subseteq \mathbb{R}$ admits an uncountable subset $D \subseteq E$
and a strictly increasing map $g : D \to E$ (witnessed by $D = E$ and $g = \mathrm{id}$). -/
theorem exists_uncountable_strictMono_self {E : Set ℝ} (hE : ¬ E.Countable) :
    ∃ (D : Set ℝ) (g : D → E), D ⊆ E ∧ ¬ D.Countable ∧ StrictMono g :=
  ⟨E, id, Subset.rfl, hE, strictMono_id⟩

end Papers.arxiv_2511_12327
