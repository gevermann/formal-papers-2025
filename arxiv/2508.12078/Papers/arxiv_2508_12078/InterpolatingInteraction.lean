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

public import Papers.arxiv_2508_12078.PartitionFunction

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Interpolating Interactions, Telescoping Expansion, and Root Removal

This module formalizes Sections 4.1 and 4.2 of Jan Philipp Neumann, *A Multi-Body
Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): the interpolating interactions
$W_X$, the bond families $\mathbf{E}(x, \Lambda) \subseteq \{X \in \mathbf{F}(x) \mid
X' \subseteq \Lambda\}$, the Step 1 telescoping interpolation expansion of $\widehat{z}(x,
\Lambda)$, and the Step 2 root-removal identities.

## Main declarations

- `interpInteraction`: interpolating interaction $W_X$ for a root site $x$, a total order `ord`
  on $\mathbf{F}(x) = \{S \Subset \mathbb{X} \mid x \in S\}$, and a bond $X \in \mathbf{F}(x)$.
- `volumeBonds`, `relevantBonds`: $\{X \in \mathbf{F}(x) \mid X' \subseteq \Lambda\}$ and
  $\mathbf{E}(x, \Lambda) = \{X \in \mathbf{F}(x) \mid W(X) \neq 1, X' \subseteq \Lambda\}$.
- `condPartitionFunction_div_eq_prod_interp`, `effectiveActivity_eq_mul_prod_interp`,
  `effectiveActivity_eq_prod_interp_of_one`, `effectiveActivity_eq_mul_tprod_interp`: Step 1
  interpolation identities.
- `condPartitionFunction_interp_div_eq`, `effectiveActivity_interp_eq`: Step 2 root-removal
  identities.
- `effectiveActivity_eq_mul_prod_step2`, `effectiveActivity_eq_prod_step2`: product form after
  root removal.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 4.1 (`subsec:step-1-interpolation`, lines 285–353): `interpInteraction`,
    `relevantBonds`, `interpInteraction_singleton_self`,
    `effectiveActivity_eq_mul_prod_interp` and `effectiveActivity_eq_prod_interp_of_one`.
  - Section 4.2 (lines 355–423): `condPartitionFunction_interp_div_eq` and
    `effectiveActivity_interp_eq`, `effectiveActivity_eq_mul_prod_step2` and
    `effectiveActivity_eq_prod_step2`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

section InterpolatingInteraction

variable {𝕏 : Type*}

/-- Interpolating multi-body interaction $W_X$ associated with a root site $x$, a total order
`ord` on $\mathbf{F}(x) = \{S \Subset \mathbb{X} \mid x \in S\}$, and a bond $X \in \mathbf{F}(x)$:
transfers every bond $S \prec X$ containing $x$ to $S \setminus \{x\}$, sets every bond containing
$x$ other than $X$ to $1$, and leaves all other values of $W$ unchanged. -/
noncomputable def interpInteraction (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    (Y : Finset 𝕏) : ℂ := by
  classical
  exact if x ∈ Y then
      if Y = X.1 then W Y else 1
    else if ord.lt ⟨insert x Y, Finset.mem_insert_self x Y⟩ X then
      W Y * W (insert x Y)
    else
      W Y

/-- Definitional unfolding of `interpInteraction`. -/
lemma interpInteraction_def [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    (Y : Finset 𝕏) :
    interpInteraction W x ord X Y =
      if x ∈ Y then
        if Y = X.1 then W Y else 1
      else if ord.lt ⟨insert x Y, Finset.mem_insert_self x Y⟩ X then
        W Y * W (insert x Y)
      else
        W Y := by
  unfold interpInteraction
  convert rfl

/-- Evaluation of $W_X$ on a configuration containing $x$: equals $W(X)$ if $Y = X$ and $1$
otherwise. -/
theorem interpInteraction_of_mem (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {Y : Finset 𝕏} (hxY : x ∈ Y) :
    interpInteraction W x ord X Y = by classical exact if Y = X.1 then W Y else 1 := by
  classical
  simp [interpInteraction_def, hxY]

/-- Evaluation of $W_X$ on the singleton $\{x\}$: $\kappa_X(\{x\}) = W_X(\{x\})$ equals $W(\{x\})$
if $X = \{x\}$ and $1$ otherwise. -/
theorem interpInteraction_singleton_self (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S}) :
    interpInteraction W x ord X {x} = by classical exact if X.1 = {x} then W {x} else 1 := by
  classical
  rw [interpInteraction_def]
  simp [eq_comm]

/-- Evaluation of $W_X$ on a configuration not containing $x$ whose union with $\{x\}$ precedes $X$:
$W_X(Y) = W(Y \mid \{x\}) = W(Y)\,W(\{x\} \cup Y)$. -/
theorem interpInteraction_of_notMem_lt [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {Y : Finset 𝕏} (hxY : x ∉ Y) (hlt : ord.lt ⟨insert x Y, Finset.mem_insert_self x Y⟩ X) :
    interpInteraction W x ord X Y = W Y * W (insert x Y) := by
  simp [interpInteraction_def, hxY, hlt]

/-- Evaluation of $W_X$ on a configuration not containing $x$ whose union with $\{x\}$ does not
precede $X$: $W_X(Y) = W(Y)$. -/
theorem interpInteraction_of_notMem_ge [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {Y : Finset 𝕏} (hxY : x ∉ Y) (hge : ¬ ord.lt ⟨insert x Y, Finset.mem_insert_self x Y⟩ X) :
    interpInteraction W x ord X Y = W Y := by
  simp [interpInteraction_def, hxY, hge]

/-- The finite family $\{X \in \mathbf{F}(x) \mid X \setminus \{x\} \subseteq \Lambda\}$ of bonds
containing $x$ whose remaining sites lie in $\Lambda$. -/
noncomputable def volumeBonds (x : 𝕏) (Λ : Finset 𝕏) : Finset {S : Finset 𝕏 // x ∈ S} := by
  classical
  exact Λ.powerset.image fun S ↦ ⟨insert x S, Finset.mem_insert_self x S⟩

/-- Membership characterization for `volumeBonds`. -/
theorem mem_volumeBonds [DecidableEq 𝕏] {x : 𝕏} {Λ : Finset 𝕏}
    {X : {S : Finset 𝕏 // x ∈ S}} :
    X ∈ volumeBonds x Λ ↔ X.1.erase x ⊆ Λ := by
  classical
  unfold volumeBonds
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨S, hS, rfl⟩
    convert Finset.Subset.trans (Finset.erase_insert_subset x S) hS
  · intro hsub
    refine ⟨X.1.erase x, hsub, Subtype.ext ?_⟩
    convert Finset.insert_erase X.2

/-- The singleton bond `⟨{x}, _⟩` always belongs to `volumeBonds x Λ`. -/
theorem singleton_mem_volumeBonds (x : 𝕏) (Λ : Finset 𝕏) :
    (⟨{x}, Finset.mem_singleton_self x⟩ : {S : Finset 𝕏 // x ∈ S}) ∈ volumeBonds x Λ := by
  classical
  rw [mem_volumeBonds]
  simp

/-- The finite family of relevant bonds
$\mathbf{E}(x, \Lambda) := \{X \in \mathbf{F}(x) \mid W(X) \neq 1,\, X \setminus \{x\} \subseteq
\Lambda\}$. -/
noncomputable def relevantBonds (W : Finset 𝕏 → ℂ) (x : 𝕏) (Λ : Finset 𝕏) :
    Finset {S : Finset 𝕏 // x ∈ S} := by
  classical
  exact (volumeBonds x Λ).filter fun X ↦ W X.1 ≠ 1

/-- Membership characterization for `relevantBonds`. -/
theorem mem_relevantBonds [DecidableEq 𝕏] {W : Finset 𝕏 → ℂ} {x : 𝕏} {Λ : Finset 𝕏}
    {X : {S : Finset 𝕏 // x ∈ S}} :
    X ∈ relevantBonds W x Λ ↔ W X.1 ≠ 1 ∧ X.1.erase x ⊆ Λ := by
  classical
  unfold relevantBonds
  rw [Finset.mem_filter, mem_volumeBonds, and_comm]

/-- `relevantBonds W x Λ` is a subset of `volumeBonds x Λ`. -/
theorem relevantBonds_subset_volumeBonds (W : Finset 𝕏 → ℂ) (x : 𝕏) (Λ : Finset 𝕏) :
    relevantBonds W x Λ ⊆ volumeBonds x Λ := by
  classical
  unfold relevantBonds
  exact Finset.filter_subset _ _

/-! ### Boltzmann factors of interpolating interactions -/

/-- For any configuration $Y$ not containing $x$, the Boltzmann factor $\kappa_X(Y)$ equals
$\kappa(Y)$ multiplied by $\prod_{\varnothing \neq S \subseteq Y,\, \{x\} \cup S \prec X}
W(\{x\} \cup S)$. -/
theorem boltzmannFactor_interp [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {Y : Finset 𝕏} (hxY : x ∉ Y) :
    boltzmannFactor (interpInteraction W x ord X) Y =
      boltzmannFactor W Y *
        ∏ S ∈ Y.powerset with S.Nonempty,
          if ord.lt ⟨insert x S, Finset.mem_insert_self x S⟩ X then W (insert x S) else 1 := by
  rw [boltzmannFactor_def, boltzmannFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hxS : x ∉ S := fun h ↦ hxY (hSY h)
  by_cases hlt : ord.lt ⟨insert x S, Finset.mem_insert_self x S⟩ X
  · simp [interpInteraction_of_notMem_lt W ord X hxS hlt, hlt]
  · simp [interpInteraction_of_notMem_ge W ord X hxS hlt, hlt]

/-- For any configuration $Y$ not containing $x$, the conditional Boltzmann factor
$\kappa_X(Y \mid \{x\})$ equals $\kappa(Y)$ multiplied by
$\prod_{\varnothing \neq S \subseteq Y,\, \{x\} \cup S \preceq X} W(\{x\} \cup S)$. -/
theorem condBoltzmannFactor_interp_singleton [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {Y : Finset 𝕏} (hxY : x ∉ Y) :
    condBoltzmannFactor (interpInteraction W x ord X) {x} Y =
      boltzmannFactor W Y *
        ∏ S ∈ Y.powerset with S.Nonempty,
          if ord.le ⟨insert x S, Finset.mem_insert_self x S⟩ X then W (insert x S) else 1 := by
  rw [condBoltzmannFactor_def, boltzmannFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hxS : x ∉ S := fun h ↦ hxY (hSY h)
  rw [condInteraction_singleton_boundary _ hxS]
  have hmem : x ∈ insert x S := Finset.mem_insert_self x S
  rw [interpInteraction_of_mem W ord X hmem]
  let T : {U : Finset 𝕏 // x ∈ U} := ⟨insert x S, hmem⟩
  by_cases hlt : ord.lt T X
  · have hne : insert x S ≠ X.1 := by
      intro hEq
      have hTX : T = X := Subtype.ext hEq
      exact ((ord.lt_iff_le_not_ge T X).mp hlt).2 (hTX ▸ ord.le_refl X)
    have hle : ord.le ⟨insert x S, hmem⟩ X := ((ord.lt_iff_le_not_ge T X).mp hlt).1
    simp [interpInteraction_of_notMem_lt W ord X hxS hlt, hne, hle]
  · rw [interpInteraction_of_notMem_ge W ord X hxS hlt]
    by_cases hEq : insert x S = X.1
    · have hle : ord.le ⟨insert x S, hmem⟩ X :=
        (Subtype.ext hEq : T = X) ▸ ord.le_refl X
      simp [hEq]
    · have hnle : ¬ ord.le ⟨insert x S, hmem⟩ X := by
        intro hle
        apply hlt
        rw [ord.lt_iff_le_not_ge]
        refine ⟨hle, fun hge ↦ hEq ?_⟩
        exact congrArg Subtype.val (ord.le_antisymm T X hle hge)
      simp [hEq, hnle]

/-- For any configuration $Y$ not containing $x$,
$\kappa(Y \mid \{x\}) = \kappa(Y) \prod_{\varnothing \neq S \subseteq Y} W(\{x\} \cup S)$. -/
theorem condBoltzmannFactor_singleton_eq [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    {Y : Finset 𝕏} (hxY : x ∉ Y) :
    condBoltzmannFactor W {x} Y =
      boltzmannFactor W Y * ∏ S ∈ Y.powerset with S.Nonempty, W (insert x S) := by
  rw [condBoltzmannFactor_def, boltzmannFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  exact condInteraction_singleton_boundary W fun h ↦ hxY (hSY h)

/-- For any non-singleton bond $X \neq \{x\}$ and any configuration $Y$ not containing $x$,
$\kappa_X(Y \mid \{x\}) = \kappa_X(Y) \cdot (W(X) \text{ if } X' \subseteq Y \text{ else } 1)$. -/
theorem condBoltzmannFactor_interp_eq_mul [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {X : {S : Finset 𝕏 // x ∈ S}}
    (hXne : X.1 ≠ {x}) {Y : Finset 𝕏} (hxY : x ∉ Y) :
    condBoltzmannFactor (interpInteraction W x ord X) {x} Y =
      boltzmannFactor (interpInteraction W x ord X) Y *
        if X.1.erase x ⊆ Y then W X.1 else 1 := by
  let _ := ord
  rw [condBoltzmannFactor_def, boltzmannFactor_def]
  have hfac :
      ∏ S ∈ Y.powerset with S.Nonempty,
          condInteraction (interpInteraction W x ord X) {x} S =
        (∏ S ∈ Y.powerset with S.Nonempty, interpInteraction W x ord X S) *
          ∏ S ∈ Y.powerset with S.Nonempty,
            if insert x S = X.1 then W X.1 else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun S hS ↦ ?_
    have hSY : S ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hxS : x ∉ S := fun h ↦ hxY (hSY h)
    rw [condInteraction_singleton_boundary _ hxS,
      interpInteraction_of_mem W ord X (Finset.mem_insert_self x S)]
    split_ifs with hEq
    · rw [hEq]
    · rfl
  rw [hfac]
  congr 1
  have hX'ne : (X.1.erase x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hXne
    have := Finset.insert_erase X.2
    rw [hemp] at this
    exact this.symm
  have huniq : ∀ S ∈ Y.powerset.filter Finset.Nonempty,
      insert x S = X.1 ↔ S = X.1.erase x := by
    intro S hS
    have hxS : x ∉ S := fun h ↦ hxY (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 h)
    constructor
    · intro hEq
      rw [← hEq, Finset.erase_insert hxS]
    · intro hEq
      rw [hEq, Finset.insert_erase X.2]
  by_cases hsub : X.1.erase x ⊆ Y
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim]
    have hmem : X.1.erase x ∈ Y.powerset.filter Finset.Nonempty :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hX'ne⟩
    rw [Finset.prod_eq_single (X.1.erase x)]
    · rw [(huniq _ hmem).mpr rfl]
      simp
    · intro S hS hSne
      have hnot : insert x S ≠ X.1 := fun hEq ↦ hSne ((huniq S hS).mp hEq)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim]
    refine Finset.prod_eq_one fun S hS ↦ ?_
    have hnot : insert x S ≠ X.1 := by
      intro hEq
      have hSX : S = X.1.erase x := (huniq S hS).mp hEq
      exact hsub (hSX ▸ Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    simp [hnot]

/-- For the singleton bond $X = \{x\}$ and any configuration $Y$ not containing $x$,
$\kappa_{\{x\}}(Y \mid \{x\}) = \kappa_{\{x\}}(Y)$. -/
theorem condBoltzmannFactor_interp_singleton_bond (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Y : Finset 𝕏} (hxY : x ∉ Y) :
    condBoltzmannFactor (interpInteraction W x ord ⟨{x}, Finset.mem_singleton_self x⟩) {x} Y =
      boltzmannFactor (interpInteraction W x ord ⟨{x}, Finset.mem_singleton_self x⟩) Y := by
  classical
  rw [condBoltzmannFactor_def, boltzmannFactor_def]
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hmem := Finset.mem_filter.mp hS
  have hxS : x ∉ S := fun h ↦ hxY (Finset.mem_powerset.mp hmem.1 h)
  rw [condInteraction_singleton_boundary _ hxS,
    interpInteraction_of_mem W ord _ (Finset.mem_insert_self x S)]
  have hne : insert x S ≠ {x} := by
    obtain ⟨y, hyS⟩ := hmem.2
    intro hEq
    have hyx : y ∈ ({x} : Finset 𝕏) := hEq ▸ Finset.mem_insert_of_mem hyS
    rw [Finset.mem_singleton] at hyx
    exact hxS (hyx ▸ hyS)
  simp [hne]

/-- For the singleton bond $X = \{x\}$ and $x \notin \Lambda$,
$Z_{\{x\}}(\Lambda \mid \{x\}) = Z_{\{x\}}(\Lambda)$. -/
theorem condPartitionFunction_interp_singleton_bond (z : 𝕏 → ℂ)
    (W : Finset 𝕏 → ℂ) {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏}
    (hx : x ∉ Λ) :
    condPartitionFunction z (interpInteraction W x ord ⟨{x}, Finset.mem_singleton_self x⟩)
        Λ {x} =
      partitionFunction z (interpInteraction W x ord ⟨{x}, Finset.mem_singleton_self x⟩) Λ := by
  rw [condPartitionFunction_def, partitionFunction_def]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hxY : x ∉ Y := fun h ↦ hx (Finset.mem_powerset.mp hY h)
  rw [condBoltzmannFactor_interp_singleton_bond W ord hxY]

/-- For any bond $X \notin \mathbf{E}(x, \Lambda)$ and $x \notin \Lambda$,
$Z_X(\Lambda \mid \{x\}) = Z_X(\Lambda)$. -/
theorem condPartitionFunction_interp_of_notMem_relevantBonds (z : 𝕏 → ℂ)
    (W : Finset 𝕏 → ℂ) {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏}
    (hx : x ∉ Λ) {X : {S : Finset 𝕏 // x ∈ S}} (hX : X ∉ relevantBonds W x Λ) :
    condPartitionFunction z (interpInteraction W x ord X) Λ {x} =
      partitionFunction z (interpInteraction W x ord X) Λ := by
  classical
  by_cases hXeq : X.1 = {x}
  · have hEq : X = ⟨{x}, Finset.mem_singleton_self x⟩ := Subtype.ext hXeq
    rw [hEq]
    exact condPartitionFunction_interp_singleton_bond z W ord hx
  · rw [condPartitionFunction_def, partitionFunction_def]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
    have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
    rw [condBoltzmannFactor_interp_eq_mul W ord hXeq hxY]
    by_cases hsub : X.1.erase x ⊆ Y
    · have hW1 : W X.1 = 1 := by
        by_contra hne
        exact hX (mem_relevantBonds.mpr ⟨hne, hsub.trans hYΛ⟩)
      simp [hsub, hW1]
    · simp [hsub]

/-! ### Step 1: Telescoping interpolation -/

/-- Helper lemma: if no non-singleton relevant bond lies in the symmetric difference of `P` and
`Q`, then the corresponding Boltzmann products over nonempty subsets of `Y ⊆ Λ` agree. -/
private lemma prod_insert_congr_of_no_relevant [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    {Λ Y : Finset 𝕏} (hx : x ∉ Λ) (hY : Y ⊆ Λ) {P Q : {S : Finset 𝕏 // x ∈ S} → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hdiff : ∀ X ∈ (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩, P X ↔ Q X) :
    (∏ S ∈ Y.powerset with S.Nonempty,
        if P ⟨insert x S, Finset.mem_insert_self x S⟩ then W (insert x S) else 1) =
      ∏ S ∈ Y.powerset with S.Nonempty,
        if Q ⟨insert x S, Finset.mem_insert_self x S⟩ then W (insert x S) else 1 := by
  refine Finset.prod_congr rfl fun S hS ↦ ?_
  have hSY : S ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hxS : x ∉ S := fun h ↦ hx (hY (hSY h))
  by_cases hW : W (insert x S) = 1
  · simp [hW]
  · let X : {T : Finset 𝕏 // x ∈ T} := ⟨insert x S, Finset.mem_insert_self x S⟩
    have hXne : X ≠ ⟨{x}, Finset.mem_singleton_self x⟩ := by
      intro hEq
      have hval : insert x S = {x} := congrArg Subtype.val hEq
      obtain ⟨y, hyS⟩ := hSne
      have hy : y ∈ ({x} : Finset 𝕏) := hval ▸ Finset.mem_insert_of_mem hyS
      rw [Finset.mem_singleton] at hy
      exact hxS (hy ▸ hyS)
    have hXrel : X ∈ (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩ := by
      rw [Finset.mem_erase, mem_relevantBonds]
      exact ⟨hXne, hW, by rw [Finset.erase_insert hxS]; exact hSY.trans hY⟩
    have hPQ : P X ↔ Q X := hdiff X hXrel
    simp only [X] at hPQ
    simp [hPQ]

/-- Core telescoping ratio identity: for any finite bond family `E` containing all non-singleton
relevant bonds in `relevantBonds W x Λ`, provided $Z(\Lambda) \neq 0$ and $Z_X(\Lambda) \neq 0$ for
all $X \in E$, we have
$Z(\Lambda \mid \{x\}) / Z(\Lambda) = \prod_{X \in E} Z_X(\Lambda \mid \{x\}) / Z_X(\Lambda)$. -/
theorem condPartitionFunction_div_eq_prod_interp [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {E : Finset {S : Finset 𝕏 // x ∈ S}}
    (hE : (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩ ⊆ E)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : ∀ X ∈ E, partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    condPartitionFunction z W Λ {x} / partitionFunction z W Λ =
      ∏ X ∈ E,
        (condPartitionFunction z (interpInteraction W x ord X) Λ {x} /
          partitionFunction z (interpInteraction W x ord X) Λ) := by
  have : IsTrans _ ord.le := ⟨fun _ _ _ ↦ ord.le_trans _ _ _⟩
  have : Std.Antisymm ord.le := ⟨fun _ _ ↦ ord.le_antisymm _ _⟩
  have : Std.Total ord.le := ⟨fun _ _ ↦ ord.le_total _ _⟩
  have hlt_of_le_ne : ∀ a b, ord.le a b → a ≠ b → ord.lt a b := fun a b hle hne ↦
    (ord.lt_iff_le_not_ge a b).mpr ⟨hle, fun hge ↦ hne (ord.le_antisymm a b hle hge)⟩
  have hle_of_lt : ∀ a b, ord.lt a b → ord.le a b := fun a b hlt ↦
    ((ord.lt_iff_le_not_ge a b).mp hlt).1
  have hnot_lt_of_ge : ∀ a b, ord.le b a → ¬ ord.lt a b := fun a b hge hlt ↦
    ((ord.lt_iff_le_not_ge a b).mp hlt).2 hge
  have hlt_of_le_lt : ∀ a b c, ord.le a b → ord.lt b c → ord.lt a c := fun a b c hab hbc ↦ by
    rw [ord.lt_iff_le_not_ge] at hbc ⊢
    exact ⟨ord.le_trans a b c hab hbc.1, fun hca ↦ hbc.2 (ord.le_trans c a b hca hab)⟩
  have hlt_of_not_ge : ∀ a b, ¬ ord.le a b → ord.lt b a := fun a b hnle ↦
    (ord.lt_iff_le_not_ge b a).mpr ⟨(ord.le_total a b).resolve_left hnle, hnle⟩
  let L : List {S : Finset 𝕏 // x ∈ S} := E.sort ord.le
  have hmemL : ∀ X, X ∈ L ↔ X ∈ E := fun X ↦ Finset.mem_sort ord.le
  have hnd : L.Nodup := E.sort_nodup ord.le
  have hpw : L.Pairwise (fun a b ↦ ord.lt a b) := by
    have hle := Finset.pairwise_sort E ord.le
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have hne : L[i] ≠ L[j] := fun hEq ↦ Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp hEq)
    exact hlt_of_le_ne _ _ (hle i j hi hj hij) hne
  let stage : ℕ → ℂ := fun k ↦
    if hk : k < L.length then
      partitionFunction z (interpInteraction W x ord L[k]) Λ
    else
      condPartitionFunction z W Λ {x}
  have hstage0 : stage 0 = partitionFunction z W Λ := by
    by_cases h0 : 0 < L.length
    · simp only [stage, h0, ↓reduceDIte]
      rw [partitionFunction_def, partitionFunction_def]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
      have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
      rw [boltzmannFactor_interp W ord L[0] hxY]
      have hprod := prod_insert_congr_of_no_relevant W hx hYΛ
        (P := fun X ↦ ord.lt X L[0]) (Q := fun _ ↦ False) fun X hX ↦ by
        have hXL : X ∈ L := (hmemL X).mpr (hE hX)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hXL
        have hge : ord.le L[0] L[j] := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact ord.le_refl _
          · exact hle_of_lt _ _ ((List.pairwise_iff_getElem.mp hpw) 0 j h0 hj hpos)
        simp [hnot_lt_of_ge _ _ hge]
      rw [hprod]
      simp
    · simp only [stage, h0, ↓reduceDIte]
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
      rw [condPartitionFunction_def, partitionFunction_def]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
      have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
      rw [condBoltzmannFactor_singleton_eq W hxY]
      have hprod := prod_insert_congr_of_no_relevant W hx hYΛ
        (P := fun _ ↦ True) (Q := fun _ ↦ False) fun X hX ↦ by
        have hXL : X ∈ L := (hmemL X).mpr (hE hX)
        rw [hLnil] at hXL
        simp at hXL
      simp only [↓reduceIte, Finset.prod_const_one] at hprod
      rw [hprod, mul_one]
  have hstep : ∀ (k : ℕ) (hk : k < L.length),
      condPartitionFunction z (interpInteraction W x ord L[k]) Λ {x} = stage (k + 1) := by
    intro k hk
    by_cases hk1 : k + 1 < L.length
    · simp only [stage, hk1, ↓reduceDIte]
      rw [condPartitionFunction_def, partitionFunction_def]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
      have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
      rw [condBoltzmannFactor_interp_singleton W ord L[k] hxY,
        boltzmannFactor_interp W ord L[k + 1] hxY]
      congr 2
      refine prod_insert_congr_of_no_relevant W hx hYΛ
        (P := fun X ↦ ord.le X L[k]) (Q := fun X ↦ ord.lt X L[k + 1]) fun X hX ↦ ?_
      have hXL : X ∈ L := (hmemL X).mpr (hE hX)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hXL
      constructor
      · intro hle
        exact hlt_of_le_lt _ _ _ hle
          ((List.pairwise_iff_getElem.mp hpw) k (k + 1) hk hk1 (Nat.lt_succ_self k))
      · intro hlt
        by_contra hnle
        have hgt : ord.lt L[k] L[j] := hlt_of_not_ge _ _ hnle
        have hjk : k < j := by
          by_contra hle'
          rcases lt_or_eq_of_le (Nat.le_of_not_lt hle') with hlt' | rfl
          · exact hnot_lt_of_ge _ _ (hle_of_lt _ _
              ((List.pairwise_iff_getElem.mp hpw) j k hj hk hlt')) hgt
          · exact hnot_lt_of_ge _ _ (ord.le_refl _) hgt
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with hlt' | rfl
        · exact hnot_lt_of_ge _ _ (hle_of_lt _ _
            ((List.pairwise_iff_getElem.mp hpw) (k + 1) j hk1 hj hlt')) hlt
        · exact hnot_lt_of_ge _ _ (ord.le_refl _) hlt
    · simp only [stage, hk1, ↓reduceDIte]
      rw [condPartitionFunction_def, condPartitionFunction_def]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
      have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
      rw [condBoltzmannFactor_interp_singleton W ord L[k] hxY,
        condBoltzmannFactor_singleton_eq W hxY]
      congr 2
      have hprod := prod_insert_congr_of_no_relevant W hx hYΛ
        (P := fun X ↦ ord.le X L[k]) (Q := fun _ ↦ True) fun X hX ↦ by
        have hXL : X ∈ L := (hmemL X).mpr (hE hX)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hXL
        have hjk : j ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hj (Nat.le_of_not_lt hk1))
        have hle : ord.le L[j] L[k] := by
          rcases lt_or_eq_of_le hjk with hlt | rfl
          · exact hle_of_lt _ _ ((List.pairwise_iff_getElem.mp hpw) j k hj hk hlt)
          · exact ord.le_refl _
        simp [hle]
      simpa using hprod
  let ratio : {S : Finset 𝕏 // x ∈ S} → ℂ := fun X ↦
    condPartitionFunction z (interpInteraction W x ord X) Λ {x} /
      partitionFunction z (interpInteraction W x ord X) Λ
  have htelescope : ∀ k ≤ L.length,
      stage k / partitionFunction z W Λ = ((L.take k).map ratio).prod := by
    intro k hk
    induction k with
    | zero =>
      simp [hstage0, div_self hZ]
    | succ k ih =>
      have hklt : k < L.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, ← ih (Nat.le_of_lt hklt)]
      have hne : partitionFunction z (interpInteraction W x ord L[k]) Λ ≠ 0 :=
        hZX L[k] ((hmemL L[k]).mp (List.getElem_mem hklt))
      have hsk : stage k = partitionFunction z (interpInteraction W x ord L[k]) Λ := by
        simp [stage, hklt]
      rw [← hstep k hklt, hsk]
      dsimp only [ratio]
      field_simp [hZ, hne]
  have hfull := htelescope L.length le_rfl
  simp only [stage, lt_irrefl, ↓reduceDIte, List.take_length] at hfull
  rw [hfull]
  change (L.map ratio).prod = ∏ X ∈ E, ratio X
  rw [← Finset.prod_map_toList]
  have hperm : L.Perm E.toList := by
    refine (List.perm_ext_iff_of_nodup hnd E.nodup_toList).mpr fun X ↦ ?_
    rw [hmemL, Finset.mem_toList]
  exact (hperm.map ratio).prod_eq

/-- **Step 1 interpolation lemma** (finite bond set form): if $x \notin \Lambda$,
$\mathbf{E}(x, \Lambda) \subseteq \mathbf{E}$, $Z(\Lambda) \neq 0$, and whenever
$z(x)\,W(\{x\}) \neq 0$ we also have $Z_X(\Lambda) \neq 0$ for all $X \in \mathbf{E}$, then
$\widehat{z}(x, \Lambda) = z(x)\,W(\{x\}) \prod_{X \in \mathbf{E}}
\frac{Z_X(\Lambda \mid \{x\})}{Z_X(\Lambda)}$. -/
theorem effectiveActivity_eq_mul_prod_interp (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {E : Finset {S : Finset 𝕏 // x ∈ S}} (hE : relevantBonds W x Λ ⊆ E)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : z x * W {x} ≠ 0 → ∀ X ∈ E, partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z W x Λ ∅ =
      z x * W {x} *
        ∏ X ∈ E,
          (condPartitionFunction z (interpInteraction W x ord X) Λ {x} /
            partitionFunction z (interpInteraction W x ord X) Λ) := by
  classical
  rw [effectiveActivity_eq_mul_div, condInteraction_empty, condPartitionFunction_empty_boundary]
  have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
  rw [hsing]
  by_cases h0 : z x * W {x} = 0
  · simp [h0]
  · rw [condPartitionFunction_div_eq_prod_interp z W ord hx
      ((Finset.erase_subset _ _).trans hE) hZ (hZX h0)]

/-- **Step 1 interpolation lemma** (unit-activity product form): under the hypotheses of
`effectiveActivity_eq_mul_prod_interp`, if $z(x) = 1$ then
$\widehat{z}(x, \Lambda) = \prod_{X \in \mathbf{E}} \widehat{z}_X(x, \Lambda)$. -/
theorem effectiveActivity_eq_prod_interp_of_one (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {E : Finset {S : Finset 𝕏 // x ∈ S}} (hE : relevantBonds W x Λ ⊆ E)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : z x * W {x} ≠ 0 → ∀ X ∈ E, partitionFunction z (interpInteraction W x ord X) Λ ≠ 0)
    (hzx : z x = 1) :
    effectiveActivity z W x Λ ∅ =
      ∏ X ∈ E, effectiveActivity z (interpInteraction W x ord X) x Λ ∅ := by
  classical
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
  have hRHS :
      ∏ X ∈ E, effectiveActivity z (interpInteraction W x ord X) x Λ ∅ =
        (∏ X ∈ E, interpInteraction W x ord X {x}) *
          ∏ X ∈ E,
            (condPartitionFunction z (interpInteraction W x ord X) Λ {x} /
              partitionFunction z (interpInteraction W x ord X) Λ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun X _ ↦ ?_
    rw [effectiveActivity_eq_mul_div, condInteraction_empty, condPartitionFunction_empty_boundary,
      hsing, hzx, one_mul]
  have hWprod : ∏ X ∈ E, interpInteraction W x ord X {x} = W {x} := by
    by_cases hmem : x0 ∈ E
    · rw [Finset.prod_eq_single x0]
      · simp [interpInteraction_singleton_self, x0]
      · intro X _ hXne
        have hne : X.1 ≠ {x} := fun hEq ↦ hXne (Subtype.ext hEq)
        simp [interpInteraction_singleton_self, hne]
      · intro hnot
        exact (hnot hmem).elim
    · have hW1 : W {x} = 1 := by
        by_contra hne
        have hrel : x0 ∈ relevantBonds W x Λ := by
          rw [mem_relevantBonds]
          exact ⟨hne, by simp [x0]⟩
        exact hmem (hE hrel)
      rw [hW1]
      refine Finset.prod_eq_one fun X hXE ↦ ?_
      have hne : X.1 ≠ {x} := fun hEq ↦ hmem ((Subtype.ext hEq : X = x0) ▸ hXE)
      simp [interpInteraction_singleton_self, hne]
  rw [effectiveActivity_eq_mul_prod_interp z W ord hx hE hZ hZX, hzx, one_mul, hRHS, hWprod]

/-- **Step 1 interpolation lemma** (arbitrary bond subset form): for any (possibly infinite) set
$\mathbf{E} \subseteq \mathbf{F}(x)$ containing $\mathbf{E}(x, \Lambda)$, under the hypotheses of
`effectiveActivity_eq_mul_prod_interp`,
$\widehat{z}(x, \Lambda) = z(x)\,W(\{x\}) \prod'_{X \in \mathbf{E}}
\frac{Z_X(\Lambda \mid \{x\})}{Z_X(\Lambda)}$. -/
theorem effectiveActivity_eq_mul_tprod_interp (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {E : Set {S : Finset 𝕏 // x ∈ S}} (hE : ∀ X ∈ relevantBonds W x Λ, X ∈ E)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : z x * W {x} ≠ 0 → ∀ X ∈ E, partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z W x Λ ∅ =
      z x * W {x} *
        ∏' X : E,
          (condPartitionFunction z (interpInteraction W x ord X.1) Λ {x} /
            partitionFunction z (interpInteraction W x ord X.1) Λ) := by
  classical
  by_cases h0 : z x * W {x} = 0
  · rw [effectiveActivity_eq_mul_div, condInteraction_empty, h0, zero_mul, zero_mul]
  · rw [effectiveActivity_eq_mul_prod_interp z W ord hx Finset.Subset.rfl hZ
      (fun h X hX ↦ hZX h X (hE X hX))]
    congr 1
    let emb : {X // X ∈ relevantBonds W x Λ} ↪ E :=
      ⟨fun X ↦ ⟨X.1, hE X.1 X.2⟩, fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    let s : Finset E := (relevantBonds W x Λ).attach.map emb
    have hsupp : ∀ X : E, X ∉ s →
        condPartitionFunction z (interpInteraction W x ord X.1) Λ {x} /
          partitionFunction z (interpInteraction W x ord X.1) Λ = 1 := by
      intro X hXs
      have hnot : X.1 ∉ relevantBonds W x Λ := by
        intro hrel
        apply hXs
        exact Finset.mem_map.mpr ⟨⟨X.1, hrel⟩, Finset.mem_attach _ _, rfl⟩
      rw [condPartitionFunction_interp_of_notMem_relevantBonds z W ord hx hnot,
        div_self (hZX h0 X.1 X.2)]
    rw [tprod_eq_prod hsupp]
    simp only [s, emb, Finset.prod_map]
    exact (Finset.prod_attach (relevantBonds W x Λ) _).symm

/-! ### Step 2: Root removal -/

/-- Auxiliary partition-function identity for root removal: for $x \notin \Lambda$ and a
non-singleton bond $X \in \mathbf{F}(x)$ ($X \neq \{x\}$),
$Z_X(\Lambda \mid \{x\}) = Z_X(\Lambda) + (W(X) - 1)\,Z_X(X', \Lambda)\,\mathbf{1}_{X' \subseteq
\Lambda}$. -/
theorem condPartitionFunction_interp_eq_add [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {X : {S : Finset 𝕏 // x ∈ S}} (hXne : X.1 ≠ {x}) :
    condPartitionFunction z (interpInteraction W x ord X) Λ {x} =
      partitionFunction z (interpInteraction W x ord X) Λ +
        if X.1.erase x ⊆ Λ then
          (W X.1 - 1) * pinnedPartitionFunction z (interpInteraction W x ord X) (X.1.erase x) Λ ∅
        else 0 := by
  let Wx := interpInteraction W x ord X
  let X' := X.1.erase x
  rw [condPartitionFunction_def, partitionFunction_def]
  have hsplit :
      ∑ Y ∈ Λ.powerset, monomialWeight z Y * condBoltzmannFactor Wx {x} Y =
        ∑ Y ∈ Λ.powerset,
          (monomialWeight z Y * boltzmannFactor Wx Y +
            if X' ⊆ Y then (W X.1 - 1) * (monomialWeight z Y * boltzmannFactor Wx Y) else 0) := by
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    have hxY : x ∉ Y := fun h ↦ hx (Finset.mem_powerset.mp hY h)
    rw [condBoltzmannFactor_interp_eq_mul W ord hXne hxY]
    split_ifs <;> ring
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  by_cases hsub : X' ⊆ Λ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, pinnedPartitionFunction_def]
    rw [← Finset.sum_filter (p := fun Y ↦ X' ⊆ Y), ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun Y _ ↦ Y \ X') ?_ ?_ ?_ ?_
    · intro Y hY
      rw [Finset.mem_powerset]
      have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
      exact Finset.sdiff_subset_sdiff hYΛ Finset.Subset.rfl
    · intro Y₁ hY₁ Y₂ hY₂ hEq
      have h₁ : X' ⊆ Y₁ := (Finset.mem_filter.mp hY₁).2
      have h₂ : X' ⊆ Y₂ := (Finset.mem_filter.mp hY₂).2
      rw [← Finset.union_sdiff_of_subset h₁, hEq, Finset.union_sdiff_of_subset h₂]
    · intro U hU
      have hUsub : U ⊆ Λ \ X' := Finset.mem_powerset.mp hU
      refine ⟨X' ∪ U, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hsub (hUsub.trans Finset.sdiff_subset)),
          Finset.subset_union_left⟩, ?_⟩
      have hdisj : Disjoint U X' := Finset.disjoint_of_subset_left hUsub Finset.sdiff_disjoint
      rw [Finset.union_sdiff_cancel_left hdisj.symm]
    · intro Y hY
      have h₁ : X' ⊆ Y := (Finset.mem_filter.mp hY).2
      rw [Finset.union_sdiff_of_subset h₁, condBoltzmannFactor_empty_boundary]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim]
    refine Finset.sum_eq_zero fun Y hY ↦ ?_
    have hnot : ¬ X' ⊆ Y := fun h ↦ hsub (h.trans (Finset.mem_powerset.mp hY))
    simp [hnot]

/-- **Step 2 root-removal lemma (ratio form)**: for $x \notin \Lambda$ and $X \in \mathbf{F}(x)$
with $X \neq \{x\}$ and $Z_X(\Lambda) \neq 0$,
$\frac{Z_X(\Lambda \mid \{x\})}{Z_X(\Lambda)} = 1 + (W(X) - 1)\,R_X(X', \Lambda)\,
\mathbf{1}_{X' \subseteq \Lambda}$. -/
theorem condPartitionFunction_interp_div_eq [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    {X : {S : Finset 𝕏 // x ∈ S}} (hXne : X.1 ≠ {x})
    (hZX : partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    condPartitionFunction z (interpInteraction W x ord X) Λ {x} /
        partitionFunction z (interpInteraction W x ord X) Λ =
      1 + if X.1.erase x ⊆ Λ then
        (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅
      else 0 := by
  rw [condPartitionFunction_interp_eq_add z W ord hx hXne, add_div, div_self hZX]
  congr 1
  split_ifs
  · rw [correlation_def, condPartitionFunction_empty_boundary, mul_div_assoc]
  · exact zero_div _

/-- **Step 2 root-removal lemma (effective-activity form)**: for all $x \notin \Lambda$ and
$X \in \mathbf{F}(x)$ (including $X = \{x\}$) with $Z_X(\Lambda) \neq 0$,
$\widehat{z}_X(x, \Lambda) = z(x)\,(1 + (W(X) - 1)\,R_X(X', \Lambda)\,\mathbf{1}_{X' \subseteq
\Lambda})$. -/
theorem effectiveActivity_interp_eq [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (X : {S : Finset 𝕏 // x ∈ S})
    (hZX : partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z (interpInteraction W x ord X) x Λ ∅ =
      z x * (1 + if X.1.erase x ⊆ Λ then
        (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅
      else 0) := by
  have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
  rw [effectiveActivity_eq_mul_div, condInteraction_empty, condPartitionFunction_empty_boundary,
    hsing, interpInteraction_singleton_self]
  by_cases hXeq : X.1 = {x}
  · have hEq : X = ⟨{x}, Finset.mem_singleton_self x⟩ := Subtype.ext hXeq
    subst hEq
    have hZ' : condPartitionFunction z
        (interpInteraction W x ord ⟨{x}, Finset.mem_singleton_self x⟩) Λ ∅ ≠ 0 := by
      rw [condPartitionFunction_empty_boundary]
      exact hZX
    rw [condPartitionFunction_interp_singleton_bond z W ord hx, div_self hZX, mul_one]
    simp [correlation_empty _ _ hZ']
  · simp only [hXeq, ↓reduceIte, mul_one]
    rw [condPartitionFunction_interp_div_eq z W ord hx hXeq hZX]

/-- **Corollary of Step 2 (factored form)**: under the hypotheses of Step 1,
$\widehat{z}(x, \Lambda) = z(x)\,W(\{x\}) \prod_{X \in \mathbf{F}(x),\, \varnothing \neq X'
\subseteq \Lambda} (1 + (W(X) - 1)\,R_X(X', \Lambda))$. -/
theorem effectiveActivity_eq_mul_prod_step2 [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : z x * W {x} ≠ 0 →
      ∀ X ∈ (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩,
        partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z W x Λ ∅ =
      z x * W {x} *
        ∏ X ∈ (volumeBonds x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩,
          (1 + (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅) := by
  have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
  by_cases h0 : z x * W {x} = 0
  · rw [effectiveActivity_eq_mul_div, condInteraction_empty, h0, zero_mul, zero_mul]
  · rw [effectiveActivity_eq_mul_div, condInteraction_empty, condPartitionFunction_empty_boundary,
      hsing, condPartitionFunction_div_eq_prod_interp z W ord hx Finset.Subset.rfl hZ (hZX h0)]
    congr 1
    have hsub : (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩ ⊆
        (volumeBonds x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩ :=
      Finset.erase_subset_erase _ (relevantBonds_subset_volumeBonds W x Λ)
    have hR :
        ∏ X ∈ (relevantBonds W x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩,
            (1 + (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅) =
          ∏ X ∈ (volumeBonds x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩,
            (1 + (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅) := by
      refine Finset.prod_subset hsub fun X hXv hXr ↦ ?_
      have hmem := Finset.mem_erase.mp hXv
      have hXΛ : X.1.erase x ⊆ Λ := mem_volumeBonds.mp hmem.2
      have hW1 : W X.1 = 1 := by
        by_contra hne
        exact hXr (Finset.mem_erase.mpr ⟨hmem.1, mem_relevantBonds.mpr ⟨hne, hXΛ⟩⟩)
      simp [hW1]
    rw [← hR]
    refine Finset.prod_congr rfl fun X hX ↦ ?_
    have hmem := Finset.mem_erase.mp hX
    have hXne : X.1 ≠ {x} := fun hEq ↦ hmem.1 (Subtype.ext hEq)
    have hXΛ : X.1.erase x ⊆ Λ := (mem_relevantBonds.mp hmem.2).2
    rw [condPartitionFunction_interp_div_eq z W ord hx hXne (hZX h0 X hX)]
    simp [hXΛ]

/-- **Corollary of Step 2 (full product over $X' \subseteq \Lambda$)**: under the hypotheses of
Step 1,
$$\widehat{z}(x, \Lambda) = z(x) \prod_{X \in \mathbf{F}(x) : X' \subseteq \Lambda}
\bigl(1 + (W(X) - 1)\,R_X(X', \Lambda)\bigr).$$ -/
theorem effectiveActivity_eq_prod_step2 [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hZX : z x * W {x} ≠ 0 →
      ∀ X ∈ relevantBonds W x Λ, partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z W x Λ ∅ =
      z x *
        ∏ X ∈ volumeBonds x Λ,
          (1 + (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅) := by
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  rw [effectiveActivity_eq_mul_prod_step2 z W ord hx hZ
    (fun h X hX ↦ hZX h X (Finset.mem_of_mem_erase hX))]
  rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ (singleton_mem_volumeBonds x Λ), mul_assoc]
  by_cases hzx : z x = 0
  · simp [hzx]
  · congr 1
    by_cases hW1 : W {x} = 1
    · simp [hW1]
    · by_cases hZ0 : partitionFunction z (interpInteraction W x ord x0) Λ ≠ 0
      · have hZ0' : condPartitionFunction z (interpInteraction W x ord x0) Λ ∅ ≠ 0 := by
          rwa [condPartitionFunction_empty_boundary]
        have hR : correlation z (interpInteraction W x ord x0) (x0.1.erase x) Λ ∅ = 1 := by
          have hemp : x0.1.erase x = ∅ := by simp [x0]
          rw [hemp]
          exact correlation_empty _ _ hZ0'
        rw [hR]
        have hW0 : W x0.1 = W {x} := rfl
        rw [hW0]
        ring
      · push Not at hZ0
        have hmul0 : z x * W {x} = 0 := by
          by_contra hne
          exact hZX hne x0 (mem_relevantBonds.mpr ⟨hW1, by simp [x0]⟩) hZ0
        have hW0 : W {x} = 0 := (mul_eq_zero.mp hmul0).resolve_left hzx
        rw [hW0, zero_mul]
        symm
        refine mul_eq_zero_of_right _ ?_
        have : IsTrans _ ord.le := ⟨fun _ _ _ ↦ ord.le_trans _ _ _⟩
        have : Std.Antisymm ord.le := ⟨fun _ _ ↦ ord.le_antisymm _ _⟩
        have : Std.Total ord.le := ⟨fun _ _ ↦ ord.le_total _ _⟩
        have hlt_of_le_ne : ∀ a b, ord.le a b → a ≠ b → ord.lt a b := fun a b hle hne ↦
          (ord.lt_iff_le_not_ge a b).mpr ⟨hle, fun hge ↦ hne (ord.le_antisymm a b hle hge)⟩
        have hle_of_lt : ∀ a b, ord.lt a b → ord.le a b := fun a b hlt ↦
          ((ord.lt_iff_le_not_ge a b).mp hlt).1
        have hnot_lt_of_ge : ∀ a b, ord.le b a → ¬ ord.lt a b := fun a b hge hlt ↦
          ((ord.lt_iff_le_not_ge a b).mp hlt).2 hge
        have hlt_of_le_lt : ∀ a b c, ord.le a b → ord.lt b c → ord.lt a c := fun a b c hab hbc ↦ by
          rw [ord.lt_iff_le_not_ge] at hbc ⊢
          exact ⟨ord.le_trans a b c hab hbc.1, fun hca ↦ hbc.2 (ord.le_trans c a b hca hab)⟩
        have hlt_of_not_ge : ∀ a b, ¬ ord.le a b → ord.lt b a := fun a b hnle ↦
          (ord.lt_iff_le_not_ge b a).mpr ⟨(ord.le_total a b).resolve_left hnle, hnle⟩
        let P : Finset {S : Finset 𝕏 // x ∈ S} :=
          ((relevantBonds W x Λ).erase x0).filter fun X ↦ ord.lt X x0
        let L : List {S : Finset 𝕏 // x ∈ S} := P.sort ord.le
        have hmemL : ∀ X, X ∈ L ↔ X ∈ P := fun X ↦ Finset.mem_sort ord.le
        have hnd : L.Nodup := P.sort_nodup ord.le
        have hpw : L.Pairwise (fun a b ↦ ord.lt a b) := by
          have hle := Finset.pairwise_sort P ord.le
          rw [List.pairwise_iff_getElem] at hle ⊢
          intro i j hi hj hij
          have hne : L[i] ≠ L[j] := fun hEq ↦
            Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp hEq)
          exact hlt_of_le_ne _ _ (hle i j hi hj hij) hne
        let stage : ℕ → ℂ := fun k ↦
          if hk : k < L.length then
            partitionFunction z (interpInteraction W x ord L[k]) Λ
          else
            partitionFunction z (interpInteraction W x ord x0) Λ
        have hstage0 : stage 0 = partitionFunction z W Λ := by
          by_cases h0 : 0 < L.length
          · simp only [stage, h0, ↓reduceDIte]
            rw [partitionFunction_def, partitionFunction_def]
            refine Finset.sum_congr rfl fun Y hY ↦ ?_
            have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
            have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
            rw [boltzmannFactor_interp W ord L[0] hxY]
            have hL0lt : ord.lt L[0] x0 :=
              (Finset.mem_filter.mp ((hmemL L[0]).mp (List.getElem_mem h0))).2
            have hprod := prod_insert_congr_of_no_relevant W hx hYΛ
              (P := fun X ↦ ord.lt X L[0]) (Q := fun _ ↦ False) fun X hX ↦ by
              simp only [iff_false]
              intro hlt
              have hXP : X ∈ P :=
                Finset.mem_filter.mpr ⟨hX, hlt_of_le_lt _ _ _ (hle_of_lt _ _ hlt) hL0lt⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmemL X).mpr hXP)
              have hge : ord.le L[0] L[j] := by
                rcases Nat.eq_zero_or_pos j with rfl | hpos
                · exact ord.le_refl _
                · exact hle_of_lt _ _ ((List.pairwise_iff_getElem.mp hpw) 0 j h0 hj hpos)
              exact hnot_lt_of_ge _ _ hge hlt
            rw [hprod]
            simp
          · simp only [stage, h0, ↓reduceDIte]
            have hLnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
            rw [partitionFunction_def, partitionFunction_def]
            refine Finset.sum_congr rfl fun Y hY ↦ ?_
            have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
            have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
            rw [boltzmannFactor_interp W ord x0 hxY]
            have hprod := prod_insert_congr_of_no_relevant W hx hYΛ
              (P := fun X ↦ ord.lt X x0) (Q := fun _ ↦ False) fun X hX ↦ by
              simp only [iff_false]
              intro hlt
              have hXL : X ∈ L := (hmemL X).mpr (Finset.mem_filter.mpr ⟨hX, hlt⟩)
              rw [hLnil] at hXL
              simp at hXL
            rw [hprod]
            simp
        have hstep : ∀ (k : ℕ) (hk : k < L.length),
            condPartitionFunction z (interpInteraction W x ord L[k]) Λ {x} = stage (k + 1) := by
          intro k hk
          have hLklt : ord.lt L[k] x0 :=
            (Finset.mem_filter.mp ((hmemL L[k]).mp (List.getElem_mem hk))).2
          by_cases hk1 : k + 1 < L.length
          · simp only [stage, hk1, ↓reduceDIte]
            rw [condPartitionFunction_def, partitionFunction_def]
            refine Finset.sum_congr rfl fun Y hY ↦ ?_
            have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
            have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
            rw [condBoltzmannFactor_interp_singleton W ord L[k] hxY,
              boltzmannFactor_interp W ord L[k + 1] hxY]
            congr 2
            have hLk1lt : ord.lt L[k + 1] x0 :=
              (Finset.mem_filter.mp ((hmemL L[k + 1]).mp (List.getElem_mem hk1))).2
            refine prod_insert_congr_of_no_relevant W hx hYΛ
              (P := fun X ↦ ord.le X L[k]) (Q := fun X ↦ ord.lt X L[k + 1]) fun X hX ↦ ?_
            constructor
            · intro hle
              exact hlt_of_le_lt _ _ _ hle
                ((List.pairwise_iff_getElem.mp hpw) k (k + 1) hk hk1 (Nat.lt_succ_self k))
            · intro hlt
              have hXP : X ∈ P :=
                Finset.mem_filter.mpr ⟨hX, hlt_of_le_lt _ _ _ (hle_of_lt _ _ hlt) hLk1lt⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hmemL X).mpr hXP)
              by_contra hnle
              have hgt : ord.lt L[k] L[j] := hlt_of_not_ge _ _ hnle
              have hjk : k < j := by
                by_contra hle'
                rcases lt_or_eq_of_le (Nat.le_of_not_lt hle') with hlt' | rfl
                · exact hnot_lt_of_ge _ _ (hle_of_lt _ _
                    ((List.pairwise_iff_getElem.mp hpw) j k hj hk hlt')) hgt
                · exact hnot_lt_of_ge _ _ (ord.le_refl _) hgt
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjk) with hlt' | rfl
              · exact hnot_lt_of_ge _ _ (hle_of_lt _ _
                  ((List.pairwise_iff_getElem.mp hpw) (k + 1) j hk1 hj hlt')) hlt
              · exact hnot_lt_of_ge _ _ (ord.le_refl _) hlt
          · simp only [stage, hk1, ↓reduceDIte]
            rw [condPartitionFunction_def, partitionFunction_def]
            refine Finset.sum_congr rfl fun Y hY ↦ ?_
            have hYΛ : Y ⊆ Λ := Finset.mem_powerset.mp hY
            have hxY : x ∉ Y := fun h ↦ hx (hYΛ h)
            rw [condBoltzmannFactor_interp_singleton W ord L[k] hxY,
              boltzmannFactor_interp W ord x0 hxY]
            congr 2
            refine prod_insert_congr_of_no_relevant W hx hYΛ
              (P := fun X ↦ ord.le X L[k]) (Q := fun X ↦ ord.lt X x0) fun X hX ↦ ?_
            constructor
            · intro hle
              exact hlt_of_le_lt _ _ _ hle hLklt
            · intro hlt
              have hXL : X ∈ L := (hmemL X).mpr (Finset.mem_filter.mpr ⟨hX, hlt⟩)
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hXL
              have hjk : j ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hj (Nat.le_of_not_lt hk1))
              rcases lt_or_eq_of_le hjk with hlt' | rfl
              · exact hle_of_lt _ _ ((List.pairwise_iff_getElem.mp hpw) j k hj hk hlt')
              · exact ord.le_refl _
        have hex_drop : ∀ m : ℕ, stage 0 ≠ 0 → stage m = 0 →
            ∃ k < m, stage k ≠ 0 ∧ stage (k + 1) = 0 := by
          intro m hne0 hm0
          induction m with
          | zero => exact (hne0 hm0).elim
          | succ m ih =>
            by_cases hm : stage m = 0
            · obtain ⟨k, hkm, hsk, hsk1⟩ := ih hm
              exact ⟨k, Nat.lt_succ_of_lt hkm, hsk, hsk1⟩
            · exact ⟨m, Nat.lt_succ_self m, hm, hm0⟩
        have hstage_end : stage L.length = 0 := by simp [stage, hZ0]
        obtain ⟨k, hk, hsk, hsk1⟩ := hex_drop L.length (hstage0 ▸ hZ) hstage_end
        have hLkP : L[k] ∈ P := (hmemL L[k]).mp (List.getElem_mem hk)
        have hLkRel : L[k] ∈ (relevantBonds W x Λ).erase x0 := (Finset.mem_filter.mp hLkP).1
        have hLkVol : L[k] ∈ (volumeBonds x Λ).erase x0 :=
          Finset.erase_subset_erase x0 (relevantBonds_subset_volumeBonds W x Λ) hLkRel
        have hLkne : L[k].1 ≠ {x} := fun hEq ↦ (Finset.mem_erase.mp hLkRel).1 (Subtype.ext hEq)
        have hLkΛ : L[k].1.erase x ⊆ Λ := (mem_relevantBonds.mp (Finset.mem_erase.mp hLkRel).2).2
        have hZLk : partitionFunction z (interpInteraction W x ord L[k]) Λ ≠ 0 := by
          simpa [stage, hk] using hsk
        have hcond0 : condPartitionFunction z (interpInteraction W x ord L[k]) Λ {x} = 0 := by
          rw [hstep k hk, hsk1]
        refine Finset.prod_eq_zero hLkVol ?_
        have hdiv := condPartitionFunction_interp_div_eq z W ord hx hLkne hZLk
        simp only [hLkΛ, ↓reduceIte] at hdiv
        rw [← hdiv, hcond0, zero_div]

end InterpolatingInteraction

end Papers.arxiv_2508_12078
