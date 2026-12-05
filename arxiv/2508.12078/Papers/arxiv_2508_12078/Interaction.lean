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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Monomial Weights, Conditional Interactions, and Boltzmann Factors

This module formalizes the foundational configuration weights, multi-body interactions,
conditioning operations, and Boltzmann factors from Sections 2 and 3.1 of Jan Philipp Neumann,
*A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`).

## Main declarations

- `monomialWeight`: multiplicative configuration weight $f^X := \prod_{x \in X} f(x)$.
- `condInteraction`: conditional interaction $W(X \mid B)$ given a boundary configuration $B$.
- `boltzmannFactor`, `condBoltzmannFactor`: unconditional Boltzmann factor $\kappa(X)$ and
  conditional Boltzmann factor $\kappa(X \mid B)$.
- `condBoltzmannFactor_union`: conditional multiplicativity
  $\kappa(X \cup Y \mid B) = \kappa(X \mid Y \cup B)\,\kappa(Y \mid B)$ for disjoint $X, Y$.
- `condBoltzmannFactor_condInteraction`: iterated conditioning
  $\kappa_{W(\cdot \mid B_1)}(X \mid B_2) = \kappa(X \mid B_1 \cup B_2)$ for disjoint $B_1, B_2$.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 2 (`sec:results`, lines 75–95): `monomialWeight`, `boltzmannFactor`.
  - Section 3.1 (`sec:preliminaries`, lines 215–238): `condInteraction`, `condBoltzmannFactor`,
    `condBoltzmannFactor_union`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Monomial weights -/

section MonomialWeight

variable {𝕏 : Type*} {R : Type*} [CommMonoid R]

/-- Multiplicative configuration weight $f^X := \prod_{x \in X} f(x)$ on finite subsets
$X \Subset \mathbb{X}$. -/
def monomialWeight (f : 𝕏 → R) (X : Finset 𝕏) : R :=
  ∏ x ∈ X, f x

/-- Definitional unfolding of `monomialWeight`. -/
lemma monomialWeight_def (f : 𝕏 → R) (X : Finset 𝕏) :
    monomialWeight f X = ∏ x ∈ X, f x := by
  rfl

/-- The monomial weight of the empty configuration is `1`. -/
@[simp]
theorem monomialWeight_empty (f : 𝕏 → R) : monomialWeight f ∅ = 1 := by
  simp [monomialWeight_def]

/-- The monomial weight of a singleton configuration `{x}` is `f x`. -/
@[simp]
theorem monomialWeight_singleton (f : 𝕏 → R) (x : 𝕏) : monomialWeight f {x} = f x := by
  simp [monomialWeight_def]

/-- Monomial weight on `insert x X` when `x ∉ X`. -/
theorem monomialWeight_insert [DecidableEq 𝕏] (f : 𝕏 → R) {x : 𝕏} {X : Finset 𝕏} (hx : x ∉ X) :
    monomialWeight f (insert x X) = f x * monomialWeight f X := by
  simp [monomialWeight_def, Finset.prod_insert hx]

/-- Monomial weights are multiplicative on disjoint configurations. -/
theorem monomialWeight_union [DecidableEq 𝕏] (f : 𝕏 → R) {X Y : Finset 𝕏} (hXY : Disjoint X Y) :
    monomialWeight f (X ∪ Y) = monomialWeight f X * monomialWeight f Y := by
  simp [monomialWeight_def, Finset.prod_union hXY]

/-- Monomial weight of a constant function equals `c ^ #X`. -/
@[simp]
theorem monomialWeight_const (c : R) (X : Finset 𝕏) : monomialWeight (fun _ ↦ c) X = c ^ #X := by
  simp [monomialWeight_def]

/-- Monomial weights commute with pointwise multiplication of weight functions. -/
theorem monomialWeight_mul (f g : 𝕏 → R) (X : Finset 𝕏) :
    monomialWeight (fun x ↦ f x * g x) X = monomialWeight f X * monomialWeight g X := by
  simp [monomialWeight_def, Finset.prod_mul_distrib]

/-- Monomial weight of `1` is `1`. -/
theorem monomialWeight_one (X : Finset 𝕏) : monomialWeight (fun _ : 𝕏 ↦ (1 : R)) X = 1 := by
  simp [monomialWeight_def]

/-- Monomial weight respects pointwise equality on `X`. -/
theorem monomialWeight_congr {f g : 𝕏 → R} {X : Finset 𝕏} (h : ∀ x ∈ X, f x = g x) :
    monomialWeight f X = monomialWeight g X :=
  Finset.prod_congr rfl h

/-- Norm of a complex monomial weight equals the monomial weight of the pointwise norms. -/
theorem norm_monomialWeight (z : 𝕏 → ℂ) (X : Finset 𝕏) :
    ‖monomialWeight z X‖ = monomialWeight (fun x ↦ ‖z x‖) X := by
  simp [monomialWeight_def]

/-- Nonnegativity of a real monomial weight when the site weights are nonnegative on `X`. -/
theorem monomialWeight_nonneg {r : 𝕏 → ℝ} {X : Finset 𝕏} (hr : ∀ x ∈ X, 0 ≤ r x) :
    0 ≤ monomialWeight r X :=
  Finset.prod_nonneg hr

/-- Positivity of a real monomial weight when the site weights are positive on `X`. -/
theorem monomialWeight_pos {r : 𝕏 → ℝ} {X : Finset 𝕏} (hr : ∀ x ∈ X, 0 < r x) :
    0 < monomialWeight r X :=
  Finset.prod_pos hr

/-- Monotonicity of real monomial weights for pointwise ordered nonnegative site weights. -/
theorem monomialWeight_le_monomialWeight {r₁ r₂ : 𝕏 → ℝ} {X : Finset 𝕏}
    (hr₁ : ∀ x ∈ X, 0 ≤ r₁ x) (hle : ∀ x ∈ X, r₁ x ≤ r₂ x) :
    monomialWeight r₁ X ≤ monomialWeight r₂ X := by
  classical
  rw [monomialWeight_def, monomialWeight_def]
  induction X using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ r₁ a := hr₁ a (Finset.mem_insert_self a s)
    have ha_le : r₁ a ≤ r₂ a := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, r₁ x :=
      Finset.prod_nonneg fun x hx ↦ hr₁ x (Finset.mem_insert_of_mem hx)
    have hs_le : ∏ x ∈ s, r₁ x ≤ ∏ x ∈ s, r₂ x :=
      ih (fun x hx ↦ hr₁ x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hle x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul ha_le hs_le hs0 (ha0.trans ha_le)

/-- Expansion $(1 + r)^\Lambda = \sum_{X \subseteq \Lambda} r^X$ for any real weight function. -/
theorem sum_powerset_monomialWeight (r : 𝕏 → ℝ) (Λ : Finset 𝕏) :
    ∑ X ∈ Λ.powerset, monomialWeight r X = monomialWeight (fun x ↦ 1 + r x) Λ := by
  simp [monomialWeight_def, Finset.prod_one_add]

end MonomialWeight

/-! ### Conditional interactions and Boltzmann factors -/

section Conditioning

variable {𝕏 : Type*}

/-- Conditional multi-body interaction $W(X \mid B)$ given a prior boundary configuration $B$:
equals $\prod_{C \subseteq B} W(X \cup C)$ if $X \cap B = \varnothing$, equals $0$ if $X = \{x\}$
with $x \in B$, and equals $1$ otherwise. -/
noncomputable def condInteraction (W : Finset 𝕏 → ℂ) (B X : Finset 𝕏) : ℂ := by
  classical
  exact if Disjoint X B then ∏ C ∈ B.powerset, W (X ∪ C)
    else if #X = 1 then 0 else 1

/-- Definitional unfolding of `condInteraction`. -/
lemma condInteraction_def [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (B X : Finset 𝕏) :
    condInteraction W B X =
      if Disjoint X B then ∏ C ∈ B.powerset, W (X ∪ C)
      else if #X = 1 then 0 else 1 := by
  unfold condInteraction
  convert rfl

/-- On configurations disjoint from `B`, $W(X \mid B) = \prod_{C \subseteq B} W(X \cup C)$. -/
theorem condInteraction_of_disjoint [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {B X : Finset 𝕏}
    (h : Disjoint X B) :
    condInteraction W B X = ∏ C ∈ B.powerset, W (X ∪ C) := by
  simp [condInteraction_def, h]

/-- On a singleton `{x}` with `x ∈ B`, $W(\{x\} \mid B) = 0$. -/
@[simp]
theorem condInteraction_singleton_of_mem (W : Finset 𝕏 → ℂ) {B : Finset 𝕏} {x : 𝕏} (hx : x ∈ B) :
    condInteraction W B {x} = 0 := by
  classical
  simp [condInteraction_def, hx]

/-- On a singleton `{x}` with `x ∉ B`, $W(\{x\} \mid B) = \prod_{C \subseteq B} W(\{x\} \cup C)$. -/
theorem condInteraction_singleton_of_notMem [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {B : Finset 𝕏}
    {x : 𝕏} (hx : x ∉ B) :
    condInteraction W B {x} = ∏ C ∈ B.powerset, W (insert x C) := by
  rw [condInteraction_of_disjoint W (Finset.disjoint_singleton_left.mpr hx)]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [Finset.singleton_union]

/-- On a non-singleton configuration intersecting `B`, $W(X \mid B) = 1$. -/
theorem condInteraction_of_not_disjoint_of_card_ne_one (W : Finset 𝕏 → ℂ) {B X : Finset 𝕏}
    (hnd : ¬ Disjoint X B) (hcard : #X ≠ 1) :
    condInteraction W B X = 1 := by
  classical
  simp [condInteraction_def, hnd, hcard]

/-- Conditioning on the empty boundary condition recovers the interaction $W$. -/
@[simp]
theorem condInteraction_empty (W : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    condInteraction W ∅ X = W X := by
  classical
  rw [condInteraction_of_disjoint W (Finset.disjoint_empty_right X)]
  simp

/-- Conditioning on a singleton `{x}` when `x ∉ Y` multiplies $W(Y)$ by $W(\{x\} \cup Y)$. -/
theorem condInteraction_singleton_boundary [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    {Y : Finset 𝕏} (hx : x ∉ Y) :
    condInteraction W {x} Y = W Y * W (insert x Y) := by
  rw [condInteraction_of_disjoint W (Finset.disjoint_singleton_right.mpr hx)]
  have hp : ({x} : Finset 𝕏).powerset = {∅, {x}} := by
    ext C
    simp [Finset.subset_singleton_iff]
  rw [hp, Finset.prod_pair (Finset.singleton_ne_empty x).symm, Finset.union_empty,
    Finset.union_singleton]

/-- Unconditional Boltzmann factor $\kappa(X) := \prod_{\varnothing \neq S \subseteq X} W(S)$. -/
noncomputable def boltzmannFactor (W : Finset 𝕏 → ℂ) (X : Finset 𝕏) : ℂ := by
  classical
  exact ∏ S ∈ X.powerset with S.Nonempty, W S

/-- Definitional unfolding of `boltzmannFactor`. -/
lemma boltzmannFactor_def (W : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    boltzmannFactor W X = ∏ S ∈ X.powerset with S.Nonempty, W S := by
  unfold boltzmannFactor
  convert rfl

/-- Conditional Boltzmann factor
$\kappa(X \mid B) := \prod_{\varnothing \neq S \subseteq X} W(S \mid B)$. -/
noncomputable def condBoltzmannFactor (W : Finset 𝕏 → ℂ) (B X : Finset 𝕏) : ℂ :=
  boltzmannFactor (condInteraction W B) X

/-- Definitional unfolding of `condBoltzmannFactor`. -/
lemma condBoltzmannFactor_def (W : Finset 𝕏 → ℂ) (B X : Finset 𝕏) :
    condBoltzmannFactor W B X = ∏ S ∈ X.powerset with S.Nonempty, condInteraction W B S := by
  rw [condBoltzmannFactor, boltzmannFactor_def]

/-- `condBoltzmannFactor W B` equals `boltzmannFactor (condInteraction W B)`. -/
theorem condBoltzmannFactor_eq_boltzmannFactor_condInteraction (W : Finset 𝕏 → ℂ)
    (B X : Finset 𝕏) :
    condBoltzmannFactor W B X = boltzmannFactor (condInteraction W B) X := by
  rfl

/-- Conditioning the Boltzmann factor on `∅` recovers `boltzmannFactor`. -/
@[simp]
theorem condBoltzmannFactor_empty_boundary (W : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    condBoltzmannFactor W ∅ X = boltzmannFactor W X := by
  rw [condBoltzmannFactor_def, boltzmannFactor_def]
  exact Finset.prod_congr rfl fun S _ ↦ condInteraction_empty W S

/-- Normalization $\kappa(\varnothing) = 1$. -/
@[simp]
theorem boltzmannFactor_empty (W : Finset 𝕏 → ℂ) : boltzmannFactor W ∅ = 1 := by
  rw [boltzmannFactor_def]
  simp [Finset.prod_filter]

/-- Normalization $\kappa(\varnothing \mid B) = 1$. -/
@[simp]
theorem condBoltzmannFactor_empty (W : Finset 𝕏 → ℂ) (B : Finset 𝕏) :
    condBoltzmannFactor W B ∅ = 1 := by
  rw [condBoltzmannFactor_eq_boltzmannFactor_condInteraction, boltzmannFactor_empty]

/-- On a singleton `{x}`, $\kappa(\{x\}) = W(\{x\})$. -/
@[simp]
theorem boltzmannFactor_singleton (W : Finset 𝕏 → ℂ) (x : 𝕏) :
    boltzmannFactor W {x} = W {x} := by
  classical
  rw [boltzmannFactor_def]
  have hfilt : ({x} : Finset 𝕏).powerset.filter Finset.Nonempty = {{x}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
      Finset.subset_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · simp at hne
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, Finset.singleton_nonempty x⟩
  rw [hfilt, Finset.prod_singleton]

/-- On a singleton `{x}`, $\kappa(\{x\} \mid B) = W(\{x\} \mid B)$. -/
@[simp]
theorem condBoltzmannFactor_singleton (W : Finset 𝕏 → ℂ) (B : Finset 𝕏) (x : 𝕏) :
    condBoltzmannFactor W B {x} = condInteraction W B {x} := by
  rw [condBoltzmannFactor_eq_boltzmannFactor_condInteraction, boltzmannFactor_singleton]

/-- Boltzmann factors agree when the underlying interactions agree on all nonempty subsets. -/
theorem boltzmannFactor_congr {W₁ W₂ : Finset 𝕏 → ℂ} {X : Finset 𝕏}
    (h : ∀ S ⊆ X, S.Nonempty → W₁ S = W₂ S) :
    boltzmannFactor W₁ X = boltzmannFactor W₂ X := by
  rw [boltzmannFactor_def, boltzmannFactor_def]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hmem := Finset.mem_filter.mp hS
  exact h S (Finset.mem_powerset.mp hmem.1) hmem.2

/-- The conditional Boltzmann factor vanishes whenever $X$ and $B$ are not disjoint. -/
theorem condBoltzmannFactor_eq_zero_of_not_disjoint (W : Finset 𝕏 → ℂ) {B X : Finset 𝕏}
    (h : ¬ Disjoint X B) :
    condBoltzmannFactor W B X = 0 := by
  classical
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨x, hxX, hxB⟩ := h
  rw [condBoltzmannFactor_def]
  refine Finset.prod_eq_zero (i := {x}) ?_ (condInteraction_singleton_of_mem W hxB)
  simp [Finset.singleton_subset_iff.mpr hxX]

/-- On disjoint arguments, $\kappa(X \mid B) = \prod_{\varnothing \neq S \subseteq X}
\prod_{C \subseteq B} W(S \cup C)$. -/
theorem condBoltzmannFactor_of_disjoint [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {B X : Finset 𝕏}
    (h : Disjoint X B) :
    condBoltzmannFactor W B X =
      ∏ S ∈ X.powerset with S.Nonempty, ∏ C ∈ B.powerset, W (S ∪ C) := by
  rw [condBoltzmannFactor_def]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  exact condInteraction_of_disjoint W (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp
    (Finset.mem_filter.mp hS).1) h)

/-- Helper bijection decomposing subsets of a disjoint union `A ∪ B` into pairs `(S₁, S₂)` from
`A.powerset × B.powerset`. -/
private lemma prod_powerset_union [DecidableEq 𝕏] {A B : Finset 𝕏} (hAB : Disjoint A B)
    (f : Finset 𝕏 → ℂ) :
    ∏ S ∈ (A ∪ B).powerset, f S =
      ∏ S₁ ∈ A.powerset, ∏ S₂ ∈ B.powerset, f (S₁ ∪ S₂) := by
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun S _ ↦ (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Prod.mk.injEq] at hEq
    have h₁ := Finset.mem_powerset.mp hS₁
    have h₂ := Finset.mem_powerset.mp hS₂
    calc S₁ = S₁ ∩ (A ∪ B) := (Finset.inter_eq_left.mpr h₁).symm
      _ = (S₁ ∩ A) ∪ (S₁ ∩ B) := Finset.inter_union_distrib_left S₁ A B
      _ = (S₂ ∩ A) ∪ (S₂ ∩ B) := by rw [hEq.1, hEq.2]
      _ = S₂ ∩ (A ∪ B) := (Finset.inter_union_distrib_left S₂ A B).symm
      _ = S₂ := Finset.inter_eq_left.mpr h₂
  · rintro ⟨T₁, T₂⟩ hT
    simp only [Finset.mem_product, Finset.mem_powerset] at hT
    refine ⟨T₁ ∪ T₂, Finset.mem_powerset.mpr (Finset.union_subset_union hT.1 hT.2), ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT.1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hT.2 hAB.symm),
        Finset.union_empty]
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hT.2,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hT.1 hAB),
        Finset.empty_union]
  · intro S hS
    have hsub := Finset.mem_powerset.mp hS
    congr 1
    calc S = S ∩ (A ∪ B) := (Finset.inter_eq_left.mpr hsub).symm
      _ = (S ∩ A) ∪ (S ∩ B) := Finset.inter_union_distrib_left S A B

/-- **Conditional multiplicativity of the Boltzmann factor**: for all disjoint finite
configurations $X, Y \Subset \mathbb{X}$ and any boundary condition $B \Subset \mathbb{X}$,
$\kappa(X \cup Y \mid B) = \kappa(X \mid Y \cup B)\,\kappa(Y \mid B)$. -/
theorem condBoltzmannFactor_union [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {X Y : Finset 𝕏}
    (B : Finset 𝕏) (hXY : Disjoint X Y) :
    condBoltzmannFactor W B (X ∪ Y) =
      condBoltzmannFactor W (Y ∪ B) X * condBoltzmannFactor W B Y := by
  by_cases hXB : Disjoint X B
  · by_cases hYB : Disjoint Y B
    · have hXYB : Disjoint (X ∪ Y) B := Finset.disjoint_union_left.mpr ⟨hXB, hYB⟩
      have hX_YB : Disjoint X (Y ∪ B) := Finset.disjoint_union_right.mpr ⟨hXY, hXB⟩
      rw [condBoltzmannFactor_of_disjoint W hXYB, condBoltzmannFactor_of_disjoint W hX_YB,
        condBoltzmannFactor_of_disjoint W hYB]
      let f : Finset 𝕏 → ℂ := fun S ↦ if S.Nonempty then ∏ C ∈ B.powerset, W (S ∪ C) else 1
      have hLHS :
          ∏ S ∈ (X ∪ Y).powerset with S.Nonempty, ∏ C ∈ B.powerset, W (S ∪ C) =
            ∏ S ∈ (X ∪ Y).powerset, f S := by
        rw [Finset.prod_filter]
      rw [hLHS, prod_powerset_union hXY f]
      have hsplitX :
          ∏ S₁ ∈ X.powerset, ∏ S₂ ∈ Y.powerset, f (S₁ ∪ S₂) =
            (∏ S₁ ∈ X.powerset with S₁.Nonempty, ∏ S₂ ∈ Y.powerset, f (S₁ ∪ S₂)) *
              (∏ S₁ ∈ X.powerset with ¬ S₁.Nonempty, ∏ S₂ ∈ Y.powerset, f (S₁ ∪ S₂)) :=
        (Finset.prod_filter_mul_prod_filter_not X.powerset Finset.Nonempty _).symm
      rw [hsplitX]
      congr 1
      · refine Finset.prod_congr rfl fun S₁ hS₁ ↦ ?_
        have hS₁ne : S₁.Nonempty := (Finset.mem_filter.mp hS₁).2
        rw [prod_powerset_union hYB (fun E ↦ W (S₁ ∪ E))]
        refine Finset.prod_congr rfl fun S₂ _ ↦ ?_
        have hne : (S₁ ∪ S₂).Nonempty := hS₁ne.mono Finset.subset_union_left
        simp only [f, hne, ↓reduceIte, Finset.union_assoc]
      · have hemp : X.powerset.filter (fun S₁ ↦ ¬ S₁.Nonempty) = {∅} := by
          ext S₁
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset X, h⟩⟩
        rw [hemp, Finset.prod_singleton]
        simp only [Finset.empty_union, f, Finset.prod_filter]
    · have hnd : ¬ Disjoint (X ∪ Y) B := fun h ↦ hYB (Finset.disjoint_union_left.mp h).2
      rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd,
        condBoltzmannFactor_eq_zero_of_not_disjoint W hYB, mul_zero]
  · have hnd₁ : ¬ Disjoint (X ∪ Y) B := fun h ↦ hXB (Finset.disjoint_union_left.mp h).1
    have hnd₂ : ¬ Disjoint X (Y ∪ B) := fun h ↦ hXB (Finset.disjoint_union_right.mp h).2
    rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd₁,
      condBoltzmannFactor_eq_zero_of_not_disjoint W hnd₂, zero_mul]

/-- Unconditional form of conditional multiplicativity: for disjoint $X, Y$,
$\kappa(X \cup Y) = \kappa(X \mid Y)\,\kappa(Y)$. -/
theorem boltzmannFactor_union [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {X Y : Finset 𝕏}
    (hXY : Disjoint X Y) :
    boltzmannFactor W (X ∪ Y) = condBoltzmannFactor W Y X * boltzmannFactor W Y := by
  simpa using condBoltzmannFactor_union W ∅ hXY

/-- Iterated conditioning of a Boltzmann factor on disjoint boundary configurations:
$\kappa_{W(\cdot \mid B_1)}(X \mid B_2) = \kappa(X \mid B_1 \cup B_2)$. -/
theorem condBoltzmannFactor_condInteraction [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ)
    {B₁ B₂ : Finset 𝕏} (hB : Disjoint B₁ B₂) (X : Finset 𝕏) :
    condBoltzmannFactor (condInteraction W B₁) B₂ X = condBoltzmannFactor W (B₁ ∪ B₂) X := by
  by_cases hX₁ : Disjoint X B₁
  · by_cases hX₂ : Disjoint X B₂
    · have hX₁₂ : Disjoint X (B₁ ∪ B₂) := Finset.disjoint_union_right.mpr ⟨hX₁, hX₂⟩
      rw [condBoltzmannFactor_of_disjoint (condInteraction W B₁) hX₂,
        condBoltzmannFactor_of_disjoint W hX₁₂]
      refine Finset.prod_congr rfl fun S hS ↦ ?_
      have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      rw [prod_powerset_union hB (fun E ↦ W (S ∪ E)), Finset.prod_comm]
      refine Finset.prod_congr rfl fun C₂ hC₂ ↦ ?_
      have hSC₂ : Disjoint (S ∪ C₂) B₁ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left hSX hX₁,
          Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hC₂) hB.symm⟩
      rw [condInteraction_of_disjoint W hSC₂]
      refine Finset.prod_congr rfl fun C₁ _ ↦ ?_
      rw [Finset.union_assoc, Finset.union_comm C₂ C₁]
    · have hnd : ¬ Disjoint X (B₁ ∪ B₂) := fun h ↦ hX₂ (Finset.disjoint_union_right.mp h).2
      rw [condBoltzmannFactor_eq_zero_of_not_disjoint (condInteraction W B₁) hX₂,
        condBoltzmannFactor_eq_zero_of_not_disjoint W hnd]
  · have hnd : ¬ Disjoint X (B₁ ∪ B₂) := fun h ↦ hX₁ (Finset.disjoint_union_right.mp h).1
    rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd]
    rw [Finset.not_disjoint_iff] at hX₁
    obtain ⟨x, hxX, hxB₁⟩ := hX₁
    rw [condBoltzmannFactor_def]
    refine Finset.prod_eq_zero (i := {x}) ?_ ?_
    · simp [Finset.singleton_subset_iff.mpr hxX]
    · by_cases hxB₂ : x ∈ B₂
      · exact condInteraction_singleton_of_mem (condInteraction W B₁) hxB₂
      · rw [condInteraction_singleton_of_notMem (condInteraction W B₁) hxB₂]
        refine Finset.prod_eq_zero (i := ∅) (Finset.empty_mem_powerset B₂) ?_
        simpa using condInteraction_singleton_of_mem W hxB₁

end Conditioning

end Papers.arxiv_2508_12078
