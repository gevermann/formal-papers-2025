module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12078.Interaction

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Grand Partition Functions, Correlations, and Effective Activities

This module formalizes Sections 2.1, 3.2, and 3.3 of Jan Philipp Neumann, *A Multi-Body
Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): pinned and unpinned grand partition
functions $Z(X, \Lambda \mid B)$, $Z(\Lambda \mid B)$, and $Z(\Lambda)$, correlations
$R(X, \Lambda \mid B)$, effective activities $\widehat{z}(x, \Lambda \mid B)$, pinned-to-boundary
conversion, fundamental identities, and the relation
$R(x, \{x\} \cup \Lambda \mid B) = \widehat{z}(x, \Lambda \mid B) /
(1 + \widehat{z}(x, \Lambda \mid B))$.

## Main declarations

- `pinnedPartitionFunction`, `condPartitionFunction`, `partitionFunction`: grand partition
  functions $Z(X, \Lambda \mid B)$, $Z(\Lambda \mid B)$, and $Z(\Lambda)$.
- `correlation`, `effectiveActivity`: correlations $R(X, \Lambda \mid B)$ and effective
  activities $\widehat{z}(x, \Lambda \mid B)$.
- `pinnedPartitionFunction_sdiff_union`, `pinnedPartitionFunction_eq_mul_condPartitionFunction`:
  excision of $X \cup B$ and conversion of pinned subconfigurations to boundary conditions.
- `condPartitionFunction_union_of_disjoint`, `condPartitionFunction_union`,
  `fundamental_identity_general_counterexample`: generalized fundamental identity over disjoint
  volumes, general `Λ₂ \ Λ₁` identity, and a `Fin 1` counterexample for overlapping volumes.
- `partitionFunction_insert`, `partitionFunction_insert_eq_mul_one_add`,
  `condPartitionFunction_insert`, `condPartitionFunction_insert_eq_mul_one_add`,
  `correlation_singleton_insert`: single-site fundamental identities and the effective-activity
  representation of single-site correlations.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 2.1 (`sec:results`, lines 101–123): `partitionFunction`, `pinnedPartitionFunction`,
    `effectiveActivity`, `partitionFunction_insert`,
    `partitionFunction_insert_eq_mul_one_add`.
  - Section 3.2 (`sec:preliminaries`, lines 239–256): `pinnedPartitionFunction_sdiff_union`,
    `pinnedPartitionFunction_eq_mul_condPartitionFunction`,
    `condPartitionFunction_union_of_disjoint`.
  - Section 3.3 (`sec:preliminaries`, lines 261–276): `correlation`, `effectiveActivity`,
    `correlation_singleton_insert`.

## Formalization Notes

- `\label{eq:fundamental-identity-general}` (Section 3.2, lines 251–255, `arXiv:2508.12078v1`):
  the identity $Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subset \Lambda_1} Z(X, \Lambda_2
  \mid B)$ is stated with disjointness described as preferred rather than required, whereas
  overlapping volumes overcount configurations intersecting $\Lambda_1 \cap \Lambda_2$ (see
  `fundamental_identity_general_counterexample` on `Fin 1`). The repaired identities hold under
  `Disjoint Λ₁ Λ₂` (`condPartitionFunction_union_of_disjoint`) or with `Λ₂ \ Λ₁` on the right
  (`condPartitionFunction_union`).
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

section PartitionFunctions

variable {𝕏 : Type*}

/-- Pinned conditional grand partition function
$Z(X, \Lambda \mid B) := \sum_{Y \subseteq \Lambda \setminus X} z^{X \cup Y}
\kappa(X \cup Y \mid B)$. -/
noncomputable def pinnedPartitionFunction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (X Λ B : Finset 𝕏) : ℂ := by
  classical
  exact ∑ Y ∈ (Λ \ X).powerset, monomialWeight z (X ∪ Y) * condBoltzmannFactor W B (X ∪ Y)

/-- Definitional unfolding of `pinnedPartitionFunction`. -/
lemma pinnedPartitionFunction_def [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (X Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W X Λ B =
      ∑ Y ∈ (Λ \ X).powerset, monomialWeight z (X ∪ Y) * condBoltzmannFactor W B (X ∪ Y) := by
  unfold pinnedPartitionFunction
  convert rfl

/-- Unpinned conditional grand partition function
$Z(\Lambda \mid B) := Z(\varnothing, \Lambda \mid B)$. -/
noncomputable def condPartitionFunction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ B : Finset 𝕏) : ℂ :=
  pinnedPartitionFunction z W ∅ Λ B

/-- Definitional unfolding of `condPartitionFunction`. -/
lemma condPartitionFunction_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ B : Finset 𝕏) :
    condPartitionFunction z W Λ B =
      ∑ Y ∈ Λ.powerset, monomialWeight z Y * condBoltzmannFactor W B Y := by
  classical
  rw [condPartitionFunction, pinnedPartitionFunction_def]
  simp

/-- Unconditional grand partition function $Z(\Lambda) := \sum_{X \subseteq \Lambda} z^X \kappa(X)$.
-/
noncomputable def partitionFunction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏) : ℂ :=
  condPartitionFunction z W Λ ∅

/-- Definitional unfolding of `partitionFunction`. -/
lemma partitionFunction_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏) :
    partitionFunction z W Λ = ∑ X ∈ Λ.powerset, monomialWeight z X * boltzmannFactor W X := by
  rw [partitionFunction, condPartitionFunction_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [condBoltzmannFactor_empty_boundary]

/-- `pinnedPartitionFunction` at `X = ∅` equals `condPartitionFunction`. -/
@[simp]
theorem pinnedPartitionFunction_empty_left (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W ∅ Λ B = condPartitionFunction z W Λ B := by
  rfl

/-- `condPartitionFunction` at `B = ∅` equals `partitionFunction`. -/
@[simp]
theorem condPartitionFunction_empty_boundary (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏) :
    condPartitionFunction z W Λ ∅ = partitionFunction z W Λ := by
  rfl

/-- Normalization $Z(\varnothing \mid B) = 1$. -/
@[simp]
theorem condPartitionFunction_empty (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (B : Finset 𝕏) :
    condPartitionFunction z W ∅ B = 1 := by
  rw [condPartitionFunction_def]
  simp

/-- Normalization $Z(\varnothing) = 1$. -/
@[simp]
theorem partitionFunction_empty (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) :
    partitionFunction z W ∅ = 1 := by
  rw [← condPartitionFunction_empty_boundary, condPartitionFunction_empty]

/-- Pinned partition function with boundary condition `B` equals the unconditional pinned partition
function for the conditioned interaction $W(\cdot \mid B)$. -/
theorem pinnedPartitionFunction_eq_condInteraction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (X Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W X Λ B =
      pinnedPartitionFunction z (condInteraction W B) X Λ ∅ := by
  classical
  rw [pinnedPartitionFunction_def, pinnedPartitionFunction_def]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [condBoltzmannFactor_empty_boundary, condBoltzmannFactor_eq_boltzmannFactor_condInteraction]

/-- Conditional partition function $Z(\Lambda \mid B)$ equals the unconditional partition function
for the conditioned interaction $W(\cdot \mid B)$. -/
theorem condPartitionFunction_eq_partitionFunction_condInteraction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ B : Finset 𝕏) :
    condPartitionFunction z W Λ B = partitionFunction z (condInteraction W B) Λ := by
  rw [condPartitionFunction, pinnedPartitionFunction_eq_condInteraction,
    pinnedPartitionFunction_empty_left, condPartitionFunction_empty_boundary]

/-- **Pinned-to-boundary excision identity**: $Z(X, \Lambda \mid B) =
Z(X, \Lambda \setminus (X \cup B) \mid B)$. -/
theorem pinnedPartitionFunction_sdiff_union [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (X Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W X Λ B = pinnedPartitionFunction z W X (Λ \ (X ∪ B)) B := by
  rw [pinnedPartitionFunction_def, pinnedPartitionFunction_def]
  have hsub : ((Λ \ (X ∪ B)) \ X).powerset ⊆ (Λ \ X).powerset := by
    refine Finset.powerset_mono.mpr fun y hy ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  symm
  refine Finset.sum_subset hsub fun Y hY hYnot ↦ ?_
  have hYsub : Y ⊆ Λ \ X := Finset.mem_powerset.mp hY
  have hnd : ¬ Disjoint (X ∪ Y) B := by
    intro hdisj
    apply hYnot
    rw [Finset.mem_powerset]
    intro y hy
    have hyLX := Finset.mem_sdiff.mp (hYsub hy)
    have hyB : y ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_union_right X hy)
    simp [hyLX.1, hyLX.2, hyB]
  rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd, mul_zero]

/-- **Pinned-to-boundary conversion**: $Z(X, \Lambda \mid B) = z^X \kappa(X \mid B)\,
Z(\Lambda \mid X \cup B)$. -/
theorem pinnedPartitionFunction_eq_mul_condPartitionFunction [DecidableEq 𝕏] (z : 𝕏 → ℂ)
    (W : Finset 𝕏 → ℂ) (X Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W X Λ B =
      monomialWeight z X * condBoltzmannFactor W B X * condPartitionFunction z W Λ (X ∪ B) := by
  rw [pinnedPartitionFunction_sdiff_union, pinnedPartitionFunction_def, condPartitionFunction_def]
  have hdom : (Λ \ (X ∪ B)) \ X = Λ \ (X ∪ B) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    tauto
  rw [hdom, Finset.mul_sum]
  have hsub : (Λ \ (X ∪ B)).powerset ⊆ Λ.powerset := Finset.powerset_mono.mpr Finset.sdiff_subset
  have hcongr :
      ∑ Y ∈ (Λ \ (X ∪ B)).powerset, monomialWeight z (X ∪ Y) * condBoltzmannFactor W B (X ∪ Y) =
        ∑ Y ∈ (Λ \ (X ∪ B)).powerset,
          monomialWeight z X * condBoltzmannFactor W B X *
            (monomialWeight z Y * condBoltzmannFactor W (X ∪ B) Y) := by
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    have hYsub : Y ⊆ Λ \ (X ∪ B) := Finset.mem_powerset.mp hY
    have hdisj : Disjoint Y (X ∪ B) :=
      Finset.disjoint_of_subset_left hYsub Finset.sdiff_disjoint
    have hXY : Disjoint X Y := (Finset.disjoint_union_right.mp hdisj).1.symm
    rw [monomialWeight_union z hXY, Finset.union_comm X Y,
      condBoltzmannFactor_union W B hXY.symm]
    ring
  rw [hcongr]
  refine Finset.sum_subset hsub fun Y hY hYnot ↦ ?_
  have hYsub : Y ⊆ Λ := Finset.mem_powerset.mp hY
  have hnd : ¬ Disjoint Y (X ∪ B) := by
    intro hdisj
    apply hYnot
    rw [Finset.mem_powerset]
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨hYsub hy, Finset.disjoint_left.mp hdisj hy⟩
  rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd, mul_zero, mul_zero]

/-- Boundary excision for unpinned conditional partition functions:
$Z(\Lambda \mid B) = Z(\Lambda \setminus B \mid B)$. -/
theorem condPartitionFunction_sdiff_boundary [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ B : Finset 𝕏) :
    condPartitionFunction z W Λ B = condPartitionFunction z W (Λ \ B) B := by
  simpa using pinnedPartitionFunction_sdiff_union z W ∅ Λ B

/-- Pinned partition function for a singleton site `x`:
$Z(\{x\}, \Lambda \mid B) = z(x) W(\{x\} \mid B) Z(\Lambda \mid \{x\} \cup B)$. -/
theorem pinnedPartitionFunction_singleton [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (x : 𝕏) (Λ B : Finset 𝕏) :
    pinnedPartitionFunction z W {x} Λ B =
      z x * condInteraction W B {x} * condPartitionFunction z W Λ (insert x B) := by
  rw [pinnedPartitionFunction_eq_mul_condPartitionFunction, monomialWeight_singleton,
    condBoltzmannFactor_singleton, Finset.singleton_union]

/-- **Generalized fundamental identity (disjoint volumes)**: for disjoint finite reference volumes
$\Lambda_1, \Lambda_2 \Subset \mathbb{X}$ and any boundary condition $B \Subset \mathbb{X}$,
$Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subseteq \Lambda_1} Z(X, \Lambda_2 \mid B)$. -/
theorem condPartitionFunction_union_of_disjoint [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {Λ₁ Λ₂ : Finset 𝕏} (B : Finset 𝕏) (hdisj : Disjoint Λ₁ Λ₂) :
    condPartitionFunction z W (Λ₁ ∪ Λ₂) B =
      ∑ X ∈ Λ₁.powerset, pinnedPartitionFunction z W X Λ₂ B := by
  rw [condPartitionFunction_def]
  have hRHS :
      ∑ X ∈ Λ₁.powerset, pinnedPartitionFunction z W X Λ₂ B =
        ∑ X ∈ Λ₁.powerset, ∑ Y ∈ Λ₂.powerset,
          monomialWeight z (X ∪ Y) * condBoltzmannFactor W B (X ∪ Y) := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [pinnedPartitionFunction_def]
    have hXΛ₂ : Disjoint X Λ₂ := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hX) hdisj
    rw [Finset.sdiff_eq_self_of_disjoint hXΛ₂.symm]
  rw [hRHS, ← Finset.sum_product']
  refine Finset.sum_bij (fun S _ ↦ (S ∩ Λ₁, S ∩ Λ₂)) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Prod.mk.injEq] at hEq
    calc S₁ = S₁ ∩ (Λ₁ ∪ Λ₂) := (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS₁)).symm
      _ = (S₁ ∩ Λ₁) ∪ (S₁ ∩ Λ₂) := Finset.inter_union_distrib_left S₁ Λ₁ Λ₂
      _ = (S₂ ∩ Λ₁) ∪ (S₂ ∩ Λ₂) := by rw [hEq.1, hEq.2]
      _ = S₂ ∩ (Λ₁ ∪ Λ₂) := (Finset.inter_union_distrib_left S₂ Λ₁ Λ₂).symm
      _ = S₂ := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS₂)
  · rintro ⟨X, Y⟩ hXY
    simp only [Finset.mem_product, Finset.mem_powerset] at hXY
    refine ⟨X ∪ Y, Finset.mem_powerset.mpr (Finset.union_subset_union hXY.1 hXY.2), ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hXY.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hXY.2 hdisj.symm),
        Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hXY.2,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hXY.1 hdisj),
        Finset.empty_union]
  · intro S hS
    have hEq : S = (S ∩ Λ₁) ∪ (S ∩ Λ₂) := by
      calc S = S ∩ (Λ₁ ∪ Λ₂) := (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)).symm
        _ = (S ∩ Λ₁) ∪ (S ∩ Λ₂) := Finset.inter_union_distrib_left S Λ₁ Λ₂
    conv_lhs => rw [hEq]

/-- **Generalized fundamental identity (arbitrary volumes)**: for arbitrary finite volumes
$\Lambda_1, \Lambda_2 \Subset \mathbb{X}$ and boundary condition $B \Subset \mathbb{X}$,
$Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subseteq \Lambda_1}
Z(X, \Lambda_2 \setminus \Lambda_1 \mid B)$. -/
theorem condPartitionFunction_union [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ₁ Λ₂ B : Finset 𝕏) :
    condPartitionFunction z W (Λ₁ ∪ Λ₂) B =
      ∑ X ∈ Λ₁.powerset, pinnedPartitionFunction z W X (Λ₂ \ Λ₁) B := by
  rw [← Finset.union_sdiff_self_eq_union,
    condPartitionFunction_union_of_disjoint z W B Finset.disjoint_sdiff]

/-- Counterexample on `Fin 1` showing that without `Disjoint Λ₁ Λ₂`,
$Z(\Lambda_1 \cup \Lambda_2 \mid B) = \sum_{X \subseteq \Lambda_1} Z(X, \Lambda_2 \mid B)$ fails
for $\Lambda_1 = \Lambda_2 = \{0\}$, $B = \varnothing$, $z \equiv 1$, and $W \equiv 1$: the left
side equals $2$ while the right side equals $3$. -/
theorem fundamental_identity_general_counterexample :
    ∃ (z : Fin 1 → ℂ) (W : Finset (Fin 1) → ℂ) (Λ₁ Λ₂ B : Finset (Fin 1)),
      condPartitionFunction z W (Λ₁ ∪ Λ₂) B ≠
        ∑ X ∈ Λ₁.powerset, pinnedPartitionFunction z W X Λ₂ B := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, {0}, {0}, ∅, ?_⟩
  have hp : ({(0 : Fin 1)} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  have hLHS : condPartitionFunction (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) ({0} ∪ {0}) ∅ = 2 := by
    rw [Finset.union_idempotent, condPartitionFunction_empty_boundary, partitionFunction_def, hp,
      Finset.sum_pair (Finset.singleton_ne_empty (0 : Fin 1)).symm]
    norm_num [boltzmannFactor_def]
  have hRHS :
      ∑ X ∈ ({(0 : Fin 1)} : Finset (Fin 1)).powerset,
          pinnedPartitionFunction (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) X {0} ∅ = 3 := by
    rw [hp, Finset.sum_pair (Finset.singleton_ne_empty (0 : Fin 1)).symm,
      pinnedPartitionFunction_empty_left, condPartitionFunction_empty_boundary,
      partitionFunction_def, hp, Finset.sum_pair (Finset.singleton_ne_empty (0 : Fin 1)).symm,
      pinnedPartitionFunction_def, Finset.sdiff_self, Finset.powerset_empty, Finset.sum_singleton]
    norm_num [boltzmannFactor_def, condBoltzmannFactor_def]
  rw [hLHS, hRHS]
  norm_num

/-- **Fundamental identity (conditional)**: for $x \notin \Lambda$,
$Z(\{x\} \cup \Lambda \mid B) = Z(\Lambda \mid B) + Z(\{x\}, \Lambda \mid B)$. -/
theorem condPartitionFunction_insert [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {Λ : Finset 𝕏} (B : Finset 𝕏) (hx : x ∉ Λ) :
    condPartitionFunction z W (insert x Λ) B =
      condPartitionFunction z W Λ B + pinnedPartitionFunction z W {x} Λ B := by
  rw [← Finset.singleton_union,
    condPartitionFunction_union_of_disjoint z W B (Finset.disjoint_singleton_left.mpr hx)]
  have hp : ({x} : Finset 𝕏).powerset = {∅, {x}} := by
    ext S
    simp [Finset.subset_singleton_iff]
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty x).symm, pinnedPartitionFunction_empty_left]

/-- **Fundamental identity (unconditional)**: for $x \notin \Lambda$,
$Z(\{x\} \cup \Lambda) = Z(\Lambda) + Z(\{x\}, \Lambda)$. -/
theorem partitionFunction_insert [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {Λ : Finset 𝕏} (hx : x ∉ Λ) :
    partitionFunction z W (insert x Λ) =
      partitionFunction z W Λ + pinnedPartitionFunction z W {x} Λ ∅ := by
  simpa using condPartitionFunction_insert z W ∅ hx

/-- Correlation $R(X, \Lambda \mid B) := Z(X, \Lambda \mid B) / Z(\Lambda \mid B)$. -/
noncomputable def correlation (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (X Λ B : Finset 𝕏) : ℂ :=
  pinnedPartitionFunction z W X Λ B / condPartitionFunction z W Λ B

/-- Definitional unfolding of `correlation`. -/
lemma correlation_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (X Λ B : Finset 𝕏) :
    correlation z W X Λ B =
      pinnedPartitionFunction z W X Λ B / condPartitionFunction z W Λ B := by
  rfl

/-- When $Z(\Lambda \mid B) \neq 0$, $R(\varnothing, \Lambda \mid B) = 1$. -/
theorem correlation_empty (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) {Λ B : Finset 𝕏}
    (hZ : condPartitionFunction z W Λ B ≠ 0) :
    correlation z W ∅ Λ B = 1 := by
  rw [correlation_def, pinnedPartitionFunction_empty_left, div_self hZ]

/-- Correlation relative to boundary condition `B` equals the unconditional correlation for
$W(\cdot \mid B)$. -/
theorem correlation_eq_condInteraction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (X Λ B : Finset 𝕏) :
    correlation z W X Λ B = correlation z (condInteraction W B) X Λ ∅ := by
  rw [correlation_def, correlation_def, pinnedPartitionFunction_eq_condInteraction,
    condPartitionFunction_eq_partitionFunction_condInteraction,
    condPartitionFunction_empty_boundary]

/-- Ratio representation of correlations:
$R(X, \Lambda \mid B) = z^X \kappa(X \mid B)\, \frac{Z(\Lambda \mid X \cup B)}{Z(\Lambda \mid B)}$.
-/
theorem correlation_eq_mul_div [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (X Λ B : Finset 𝕏) :
    correlation z W X Λ B =
      monomialWeight z X * condBoltzmannFactor W B X *
        (condPartitionFunction z W Λ (X ∪ B) / condPartitionFunction z W Λ B) := by
  rw [correlation_def, pinnedPartitionFunction_eq_mul_condPartitionFunction, mul_div_assoc]

/-- Effective activity $\widehat{z}(x, \Lambda \mid B) := R(\{x\}, \Lambda \mid B)$ of a site
$x$ relative to volume $\Lambda$ and boundary condition $B$. -/
noncomputable def effectiveActivity (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (x : 𝕏) (Λ B : Finset 𝕏) : ℂ :=
  correlation z W {x} Λ B

/-- Definitional unfolding of `effectiveActivity`. -/
lemma effectiveActivity_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (x : 𝕏) (Λ B : Finset 𝕏) :
    effectiveActivity z W x Λ B = correlation z W {x} Λ B := by
  rfl

/-- Explicit ratio formula for `effectiveActivity`. -/
theorem effectiveActivity_eq_div (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (x : 𝕏) (Λ B : Finset 𝕏) :
    effectiveActivity z W x Λ B =
      pinnedPartitionFunction z W {x} Λ B / condPartitionFunction z W Λ B := by
  rfl

/-- Effective activity over the empty volume: $\widehat{z}(x, \varnothing \mid B) =
z(x)\,W(\{x\} \mid B)$. -/
@[simp]
theorem effectiveActivity_empty (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (x : 𝕏) (B : Finset 𝕏) :
    effectiveActivity z W x ∅ B = z x * condInteraction W B {x} := by
  classical
  rw [effectiveActivity_eq_div, pinnedPartitionFunction_singleton, condPartitionFunction_empty,
    condPartitionFunction_empty, mul_one, div_one]

/-- Effective activity relative to `B` equals the unconditional effective activity for
$W(\cdot \mid B)$. -/
theorem effectiveActivity_eq_condInteraction (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (Λ B : Finset 𝕏) :
    effectiveActivity z W x Λ B = effectiveActivity z (condInteraction W B) x Λ ∅ := by
  rw [effectiveActivity_def, effectiveActivity_def, correlation_eq_condInteraction]

/-- Boundary excision for effective activities:
$\widehat{z}(x, \Lambda \mid B) = \widehat{z}(x, \Lambda \setminus B \mid B)$. -/
theorem effectiveActivity_sdiff_boundary [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (x : 𝕏) (Λ B : Finset 𝕏) :
    effectiveActivity z W x Λ B = effectiveActivity z W x (Λ \ B) B := by
  rw [effectiveActivity_eq_div, effectiveActivity_eq_div,
    condPartitionFunction_sdiff_boundary z W Λ B,
    pinnedPartitionFunction_sdiff_union z W {x} Λ B,
    pinnedPartitionFunction_sdiff_union z W {x} (Λ \ B) B]
  congr 2
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto

/-- Factored form of the conditional fundamental identity: for $x \notin \Lambda$ with
$Z(\Lambda \mid B) \neq 0$,
$Z(\{x\} \cup \Lambda \mid B) = Z(\Lambda \mid B)\,(1 + \widehat{z}(x, \Lambda \mid B))$. -/
theorem condPartitionFunction_insert_eq_mul_one_add [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {Λ : Finset 𝕏} (B : Finset 𝕏) (hx : x ∉ Λ)
    (hZ : condPartitionFunction z W Λ B ≠ 0) :
    condPartitionFunction z W (insert x Λ) B =
      condPartitionFunction z W Λ B * (1 + effectiveActivity z W x Λ B) := by
  rw [condPartitionFunction_insert z W B hx, effectiveActivity_eq_div, mul_add, mul_one,
    mul_div_cancel₀ _ hZ]

/-- Factored form of the unconditional fundamental identity: for $x \notin \Lambda$ with
$Z(\Lambda) \neq 0$,
$Z(\{x\} \cup \Lambda) = Z(\Lambda)\,(1 + \widehat{z}(x, \Lambda))$. -/
theorem partitionFunction_insert_eq_mul_one_add [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {Λ : Finset 𝕏} (hx : x ∉ Λ) (hZ : partitionFunction z W Λ ≠ 0) :
    partitionFunction z W (insert x Λ) =
      partitionFunction z W Λ * (1 + effectiveActivity z W x Λ ∅) := by
  simpa using condPartitionFunction_insert_eq_mul_one_add z W ∅ hx hZ

/-- Single-site correlation in terms of effective activity: for $x \notin \Lambda$ with
$Z(\Lambda \mid B) \neq 0$ and $\widehat{z}(x, \Lambda \mid B) \neq -1$,
$R(\{x\}, \{x\} \cup \Lambda \mid B) = \frac{\widehat{z}(x, \Lambda \mid B)}{1 +
\widehat{z}(x, \Lambda \mid B)}$. -/
theorem correlation_singleton_insert [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {Λ : Finset 𝕏} (B : Finset 𝕏) (hx : x ∉ Λ)
    (hZ : condPartitionFunction z W Λ B ≠ 0)
    (hzhat : effectiveActivity z W x Λ B ≠ -1) :
    correlation z W {x} (insert x Λ) B =
      effectiveActivity z W x Λ B / (1 + effectiveActivity z W x Λ B) := by
  have h1 : 1 + effectiveActivity z W x Λ B ≠ 0 := by
    intro h0
    apply hzhat
    exact eq_neg_of_add_eq_zero_right h0
  rw [correlation_def, condPartitionFunction_insert_eq_mul_one_add z W B hx hZ]
  have hnum : pinnedPartitionFunction z W {x} (insert x Λ) B =
      pinnedPartitionFunction z W {x} Λ B := by
    rw [pinnedPartitionFunction_def, pinnedPartitionFunction_def]
    have hs : insert x Λ \ {x} = Λ \ {x} := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hs]
  rw [hnum, effectiveActivity_eq_div]
  field_simp [hZ, h1]

/-- Effective activity expressed via the ratio of conditional partition functions:
$\widehat{z}(x, \Lambda \mid B) = z(x) W(\{x\} \mid B) \frac{Z(\Lambda \mid \{x\} \cup B)}
{Z(\Lambda \mid B)}$. -/
theorem effectiveActivity_eq_mul_div [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (x : 𝕏) (Λ B : Finset 𝕏) :
    effectiveActivity z W x Λ B =
      z x * condInteraction W B {x} *
        (condPartitionFunction z W Λ (insert x B) / condPartitionFunction z W Λ B) := by
  rw [effectiveActivity_eq_div, pinnedPartitionFunction_singleton, mul_div_assoc]

end PartitionFunctions

end Papers.arxiv_2508_12078
