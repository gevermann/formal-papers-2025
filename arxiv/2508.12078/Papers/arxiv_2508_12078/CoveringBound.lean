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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2508_12078.DobrushinCriterion
public import Papers.arxiv_2508_12078.KirkwoodSalsburg

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real

/-!
# Covering-Sum Kernel Bounds and Kirkwood--Salsburg Proof of Zero-Freeness

This module formalizes Sections 6.4 and 6.5 of Jan Philipp Neumann, *A Multi-Body
Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): the alternative covering-sum
characterizations of the Kirkwood--Salsburg kernel $\gamma(x, N \mid B)$ and $\widehat{\gamma}
(x, N \mid B)$, the partition-scheme covering bound, its summed
volume bound together with the Gallavotti--Miracle-Solé
exponential bound, and the independent Kirkwood--Salsburg proof of
`\label{thm:dobrushin-Z-non-zero-finite}` via monotone domination and Picard convergence.

## Main declarations

- `ksKernel_erase_eq`: sign/boundary reduction
  $\gamma(x, N \mid B) = \mathbf{1}_{x \notin B} (-1)^{\mathbf{1}_N(x)}
  \gamma(x, N \setminus \{x\} \mid B)$.
- `ksKernelHat`, `ksKernel_eq_cover_sum`, `ksKernel_eq_mul_ksKernelHat`: covering-sum
  representations of $\gamma(x, N \mid B)$ and $\widehat{\gamma}(x, N \mid B)$.
- `ksKernel_interpInteraction_eq`, `effectiveActivity_interp_via_ks`: evaluation of the KS kernel
  for an interpolating interaction $W_X$, recovering `\label{lem:step-2-removal}` from the KS
  hierarchy.
- `ksKernel_norm_mul_alpha_le`: partition-scheme covering bound on $|\gamma(x, N)|\,\alpha^N$.
- `volumeBonds_erase_self`, `sum_ksKernel_norm_mul_alpha_eq`,
  `sum_ksKernel_erase_norm_mul_alpha_le`: summed weighted KS kernel identity and finite-product
  upper bound.
- `sum_ksKernelHat_erase_norm_mul_alpha_le`, `sum_ksKernelHat_erase_norm_le_exp`: weighted bound
  for $\widehat{\gamma}$ and Gallavotti--Miracle-Solé exponential potential bound.
- `ks_ansatz_domination_of_dobrushin`, `ks_picard_convergence_of_dobrushin`,
  `partitionFunction_ne_zero_via_ks`, `effectiveActivity_norm_le_via_ks`,
  `partitionFunction_bounds_via_ks`: independent Kirkwood--Salsburg proof of
  `\label{thm:dobrushin-Z-non-zero-finite}` without importing `DobrushinZeroFreeness`.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 6.4 (lines 985–1078): `ksKernel_erase_eq`,
    `ksKernel_eq_cover_sum`, `ksKernelHat` and
    `ksKernel_eq_mul_ksKernelHat`,
    `ksKernel_interpInteraction_eq` and `effectiveActivity_interp_via_ks` (Remark, lines
    1011–1017), `ksKernel_norm_mul_alpha_le`,
    `sum_ksKernel_norm_mul_alpha_eq` and `sum_ksKernel_erase_norm_mul_alpha_le`,
    `sum_ksKernelHat_erase_norm_le_exp` (line 1077).
  - Section 6.5 (lines 1079–1104): `ks_ansatz_domination_of_dobrushin`,
    `ks_picard_convergence_of_dobrushin`, `partitionFunction_ne_zero_via_ks`,
    `effectiveActivity_norm_le_via_ks`, `partitionFunction_bounds_via_ks`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Section 6.4: Covering-sum characterizations of the KS kernel -/

section KSKernelCover

variable {𝕏 : Type*}

/-- Uniqueness of Möbius inversion on the powerset lattice of a finite set `N`. -/
private lemma powerset_mobius_unique {f g : Finset 𝕏 → ℂ} {N : Finset 𝕏}
    (h : ∀ M ⊆ N, ∑ K ∈ M.powerset, f K = ∑ K ∈ M.powerset, g K) :
    f N = g N := by
  classical
  induction N using Finset.strongInduction with
  | H N ih =>
    have hN := h N Subset.rfl
    have hmem : N ∈ N.powerset := Finset.mem_powerset.mpr Subset.rfl
    rw [← Finset.add_sum_erase N.powerset f hmem, ← Finset.add_sum_erase N.powerset g hmem] at hN
    have hrest : ∑ K ∈ N.powerset.erase N, f K = ∑ K ∈ N.powerset.erase N, g K := by
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hKlt : K ⊂ N :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hK), Finset.ne_of_mem_erase hK⟩
      exact ih K hKlt fun M hMK ↦ h M (hMK.trans hKlt.subset)
    rw [hrest] at hN
    exact add_right_cancel hN

/-- Product representation of $\kappa(\{x\} \mid B \cup M)$ for $M \Subset \mathbb{X} \setminus
(\{x\} \cup B)$: $\kappa(\{x\} \mid B \cup M) = \prod_{L \subseteq M} W(\{x\} \cup L \mid B)$. -/
private lemma condBoltzmannFactor_singleton_union_eq_prod [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ)
    {x : 𝕏} {M B : Finset 𝕏} (hxM : x ∉ M) (hMB : Disjoint M B) :
    condBoltzmannFactor W (B ∪ M) {x} =
      ∏ L ∈ M.powerset, condInteraction W B (insert x L) := by
  by_cases hxB : x ∈ B
  · have hnd : ¬ Disjoint ({x} : Finset 𝕏) (B ∪ M) := by
      rw [Finset.not_disjoint_iff]
      exact ⟨x, Finset.mem_singleton_self x, Finset.mem_union_left M hxB⟩
    rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd]
    symm
    refine Finset.prod_eq_zero (i := ∅) (Finset.empty_mem_powerset M) ?_
    simpa using condInteraction_singleton_of_mem W hxB
  · rw [← condBoltzmannFactor_condInteraction W hMB.symm {x}, condBoltzmannFactor_singleton,
      condInteraction_singleton_of_notMem (condInteraction W B) hxM]

/-- **Sign and boundary reduction for the KS kernel**:
for all $x \in \mathbb{X}$ and $N, B \Subset \mathbb{X}$,
$$\gamma(x, N \mid B) = \mathbf{1}_{x \notin B}\,(-1)^{\mathbf{1}_N(x)}\,
\gamma(x, N \setminus \{x\} \mid B).$$ -/
theorem ksKernel_erase_eq [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏) (N B : Finset 𝕏) :
    ksKernel W x N B =
      (if x ∉ B then (1 : ℂ) else 0) * (if x ∈ N then (-1 : ℂ) else 1) *
        ksKernel W x (N.erase x) B := by
  by_cases hxB : x ∈ B
  · simp only [hxB, not_true_eq_false, ↓reduceIte, zero_mul]
    rw [ksKernel_def]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    have hnd : ¬ Disjoint ({x} : Finset 𝕏) (B ∪ M) := by
      rw [Finset.not_disjoint_iff]
      exact ⟨x, Finset.mem_singleton_self x, Finset.mem_union_left M hxB⟩
    rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd, mul_zero]
  · by_cases hxN : x ∈ N
    · simp only [hxB, not_false_eq_true, ↓reduceIte, hxN, one_mul, neg_one_mul]
      rw [ksKernel_def, ksKernel_def, ← Finset.sum_neg_distrib]
      have hsub : (N.erase x).powerset ⊆ N.powerset :=
        Finset.powerset_mono.mpr (Finset.erase_subset x N)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun M hM ↦ ?_
        have hMsub : M ⊆ N.erase x := Finset.mem_powerset.mp hM
        have hxM : x ∉ M := fun hx ↦ Finset.notMem_erase x N (hMsub hx)
        have hxNM : x ∈ N \ M := Finset.mem_sdiff.mpr ⟨hxN, hxM⟩
        have herase : (N \ M).erase x = N.erase x \ M := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_sdiff]
          tauto
        have hcard : #(N \ M) = #(N.erase x \ M) + 1 := by
          rw [← herase, Finset.card_erase_add_one hxNM]
        rw [hcard, pow_succ, mul_neg_one, neg_mul]
      · intro M hM hMnot
        have hMsub : M ⊆ N := Finset.mem_powerset.mp hM
        have hxM : x ∈ M := by
          by_contra hxnot
          apply hMnot
          rw [Finset.mem_powerset]
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun hEq ↦ hxnot (hEq ▸ hy), hMsub hy⟩
        have hnd : ¬ Disjoint ({x} : Finset 𝕏) (B ∪ M) := by
          rw [Finset.not_disjoint_iff]
          exact ⟨x, Finset.mem_singleton_self x, Finset.mem_union_right B hxM⟩
        rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd, mul_zero]
    · simp [hxB, hxN]

/-- Reduced Kirkwood--Salsburg covering kernel (Section 6.4, lines 1006–1008):
$$\widehat{\gamma}(x, N \mid B) := \sum_{\substack{\mathcal{C} \subseteq \{L \subseteq N \mid
L \neq \varnothing\} \\ \bigcup \mathcal{C} = N}} \prod_{L \in \mathcal{C}}
\bigl(W(\{x\} \cup L \mid B) - 1\bigr).$$ -/
noncomputable def ksKernelHat [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (N B : Finset 𝕏) : ℂ :=
  ∑ C ∈ (N.powerset.erase ∅).powerset with C.biUnion id = N,
    ∏ L ∈ C, (condInteraction W B (insert x L) - 1)

/-- Definitional unfolding of `ksKernelHat`. -/
lemma ksKernelHat_def [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏) (N B : Finset 𝕏) :
    ksKernelHat W x N B =
      ∑ C ∈ (N.powerset.erase ∅).powerset with C.biUnion id = N,
        ∏ L ∈ C, (condInteraction W B (insert x L) - 1) := by
  rfl

/-- At `N = ∅`, $\widehat{\gamma}(x, \varnothing \mid B) = 1$. -/
@[simp]
theorem ksKernelHat_empty [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏) (B : Finset 𝕏) :
    ksKernelHat W x ∅ B = 1 := by
  rw [ksKernelHat_def]
  simp [Finset.sum_filter]

/-- Conditioning invariance of `ksKernelHat`:
$\widehat{\gamma}_W(x, N \mid B) = \widehat{\gamma}_{W(\cdot \mid B)}(x, N \mid \varnothing)$. -/
theorem ksKernelHat_eq_condInteraction [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (x : 𝕏)
    (N B : Finset 𝕏) :
    ksKernelHat W x N B = ksKernelHat (condInteraction W B) x N ∅ := by
  rw [ksKernelHat_def, ksKernelHat_def]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.prod_congr rfl fun L _ ↦ ?_
  rw [condInteraction_empty]

/-- **Covering-sum representation of the KS kernel**: for all
$x \in \mathbb{X}$ and $N, B \Subset \mathbb{X}$ with $x \notin N$ and $N \cap B = \varnothing$,
$$\gamma(x, N \mid B) = \sum_{\substack{\mathcal{C} \subseteq \{L \subseteq N\} \\
\bigcup \mathcal{C} = N}} \prod_{L \in \mathcal{C}} \bigl(W(\{x\} \cup L \mid B) - 1\bigr).$$ -/
theorem ksKernel_eq_cover_sum [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏} {N B : Finset 𝕏}
    (hxN : x ∉ N) (hNB : Disjoint N B) :
    ksKernel W x N B =
      ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
        ∏ L ∈ C, (condInteraction W B (insert x L) - 1) := by
  let coverSum : Finset 𝕏 → ℂ := fun K ↦
    ∑ C ∈ K.powerset.powerset with C.biUnion id = K,
      ∏ L ∈ C, (condInteraction W B (insert x L) - 1)
  change ksKernel W x N B = coverSum N
  refine powerset_mobius_unique (f := fun K ↦ ksKernel W x K B) (g := coverSum) fun M hMN ↦ ?_
  have hxM : x ∉ M := fun hx ↦ hxN (hMN hx)
  have hMB : Disjoint M B := Finset.disjoint_of_subset_left hMN hNB
  rw [← condBoltzmannFactor_singleton_eq_sum_ksKernel,
    condBoltzmannFactor_singleton_union_eq_prod W hxM hMB]
  have hprod :
      ∏ L ∈ M.powerset, condInteraction W B (insert x L) =
        ∏ L ∈ M.powerset, (1 + (condInteraction W B (insert x L) - 1)) := by
    refine Finset.prod_congr rfl fun L _ ↦ ?_
    ring
  rw [hprod, Finset.prod_one_add]
  have hmaps : ∀ C ∈ M.powerset.powerset, C.biUnion id ∈ M.powerset := by
    intro C hC
    rw [Finset.mem_powerset]
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨L, hLC, hyL⟩
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp hC hLC) hyL
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKM : K ⊆ M := Finset.mem_powerset.mp hK
  dsimp only [coverSum]
  congr 1
  ext C
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hU⟩
    refine ⟨fun L hLC ↦ Finset.mem_powerset.mpr ?_, hU⟩
    intro y hy
    rw [← hU]
    exact Finset.mem_biUnion.mpr ⟨L, hLC, hy⟩
  · rintro ⟨hCK, hU⟩
    exact ⟨fun L hLC ↦ Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp (hCK hLC)).trans hKM), hU⟩

/-- **Factorization of the KS kernel**: for all
$x \in \mathbb{X}$ and $N, B \Subset \mathbb{X}$ with $x \notin N$ and $N \cap B = \varnothing$,
$$\gamma(x, N \mid B) = \kappa(\{x\} \mid B)\,\widehat{\gamma}(x, N \mid B).$$ -/
theorem ksKernel_eq_mul_ksKernelHat [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏} {N B : Finset 𝕏}
    (hxN : x ∉ N) (hNB : Disjoint N B) :
    ksKernel W x N B = condBoltzmannFactor W B {x} * ksKernelHat W x N B := by
  rw [ksKernel_eq_cover_sum W hxN hNB, ksKernelHat_def, condBoltzmannFactor_singleton]
  let S := N.powerset.powerset.filter fun C ↦ C.biUnion id = N
  let T := (N.powerset.erase ∅).powerset.filter fun C ↦ C.biUnion id = N
  change ∑ C ∈ S, ∏ L ∈ C, (condInteraction W B (insert x L) - 1) =
    condInteraction W B {x} * ∑ C ∈ T, ∏ L ∈ C, (condInteraction W B (insert x L) - 1)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun C ↦ ∅ ∈ C)]
  have hnot : S.filter (fun C ↦ ∅ ∉ C) = T := by
    ext C
    simp only [S, T, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hC, hU⟩, hemp⟩
      refine ⟨fun L hLC ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hemp (hEq ▸ hLC), hC hLC⟩, hU⟩
    · rintro ⟨hC, hU⟩
      exact ⟨⟨fun L hLC ↦ Finset.mem_of_mem_erase (hC hLC), hU⟩,
        fun hemp ↦ (Finset.mem_erase.mp (hC hemp)).1 rfl⟩
  have hmem_sum :
      ∑ C ∈ S with ∅ ∈ C, ∏ L ∈ C, (condInteraction W B (insert x L) - 1) =
        (condInteraction W B {x} - 1) *
          ∑ C ∈ T, ∏ L ∈ C, (condInteraction W B (insert x L) - 1) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun C _ ↦ insert ∅ C) ?_ ?_ ?_ ?_
    · intro C hC
      simp only [T, S, Finset.mem_filter, Finset.mem_powerset] at hC ⊢
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self ∅ C⟩
      · intro L hL
        rcases Finset.mem_insert.mp hL with rfl | hLC
        · exact Finset.empty_mem_powerset N
        · exact Finset.mem_of_mem_erase (hC.1 hLC)
      · rw [Finset.biUnion_insert, id_eq, Finset.empty_union, hC.2]
    · intro C₁ hC₁ C₂ hC₂ hEq
      have h1 : ∅ ∉ C₁ := fun hemp ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC₁).1 hemp)).1 rfl
      have h2 : ∅ ∉ C₂ := fun hemp ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC₂).1 hemp)).1 rfl
      have := congrArg (fun D ↦ D.erase ∅) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro D hD
      simp only [S, Finset.mem_filter, Finset.mem_powerset] at hD
      refine ⟨D.erase ∅, ?_, Finset.insert_erase hD.2⟩
      simp only [T, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun L hL ↦ Finset.mem_erase.mpr
        ⟨Finset.ne_of_mem_erase hL, hD.1.1 (Finset.mem_of_mem_erase hL)⟩, ?_⟩
      have hU := hD.1.2
      rw [← Finset.insert_erase hD.2, Finset.biUnion_insert, id_eq, Finset.empty_union] at hU
      exact hU
    · intro C hC
      have hnot_emp : ∅ ∉ C := fun hemp ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hemp)).1 rfl
      rw [Finset.prod_insert hnot_emp]
      rfl
  rw [hnot, hmem_sum]
  ring

/-- **KS kernel for an interpolating interaction** (Section 6.4, Remark, lines 1011–1017):
for $X \in \mathbf{F}(x)$ and $N \Subset \mathbb{X} \setminus \{x\}$,
$$\gamma_{W_X}(x, N \mid \varnothing) = \mathbf{1}_{N = \varnothing} +
\mathbf{1}_{N = X \setminus \{x\}}\,(W(X) - 1).$$ -/
theorem ksKernel_interpInteraction_eq [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    {N : Finset 𝕏} (hxN : x ∉ N) :
    ksKernel (interpInteraction W x ord X) x N ∅ =
      (if N = ∅ then (1 : ℂ) else 0) + (if N = X.1.erase x then W X.1 - 1 else 0) := by
  rw [ksKernel_eq_cover_sum (interpInteraction W x ord X) hxN (Finset.disjoint_empty_right N)]
  have hfac : ∀ L ∈ N.powerset,
      condInteraction (interpInteraction W x ord X) ∅ (insert x L) - 1 =
        if L = X.1.erase x then W X.1 - 1 else 0 := by
    intro L hL
    have hxL : x ∉ L := fun hx ↦ hxN (Finset.mem_powerset.mp hL hx)
    rw [condInteraction_empty, interpInteraction_of_mem W ord X (Finset.mem_insert_self x L)]
    have hiff : insert x L = X.1 ↔ L = X.1.erase x := by
      constructor
      · intro hEq
        rw [← hEq, Finset.erase_insert hxL]
      · intro hEq
        rw [hEq, Finset.insert_erase X.2]
    by_cases hEq : L = X.1.erase x
    · have h1 : insert x L = X.1 := hiff.mpr hEq
      rw [h1]
      simp [hEq]
    · have h1 : insert x L ≠ X.1 := fun h ↦ hEq (hiff.mp h)
      simp [h1, hEq]
  have hsum_eq :
      ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
          ∏ L ∈ C, (condInteraction (interpInteraction W x ord X) ∅ (insert x L) - 1) =
        ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
          ∏ L ∈ C, (if L = X.1.erase x then W X.1 - 1 else 0) := by
    refine Finset.sum_congr rfl fun C hC ↦ Finset.prod_congr rfl fun L hLC ↦ ?_
    exact hfac L (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hLC)
  rw [hsum_eq]
  have hterm_zero : ∀ C ∈ N.powerset.powerset.filter fun C ↦ C.biUnion id = N,
      C ≠ ∅ → C ≠ {X.1.erase x} →
        ∏ L ∈ C, (if L = X.1.erase x then W X.1 - 1 else 0) = 0 := by
    intro C _ hCne0 hCne1
    have hex : ∃ L ∈ C, L ≠ X.1.erase x := by
      by_contra hall
      push Not at hall
      obtain ⟨L₀, hL₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCne0
      apply hCne1
      ext L
      simp only [Finset.mem_singleton]
      exact ⟨hall L, fun hEq ↦ hEq ▸ (hall L₀ hL₀) ▸ hL₀⟩
    obtain ⟨L, hLC, hLne⟩ := hex
    exact Finset.prod_eq_zero hLC (by simp [hLne])
  by_cases hN0 : N = ∅
  · subst hN0
    by_cases hX0 : ∅ = X.1.erase x
    · have hpow : (∅ : Finset 𝕏).powerset.powerset.filter (fun C ↦ C.biUnion id = ∅) =
          {∅, {∅}} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.powerset_empty,
          Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro (rfl | rfl) <;> simp
      rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty (∅ : Finset 𝕏)).symm]
      simp [← hX0]
    · have hpow : (∅ : Finset 𝕏).powerset.powerset.filter (fun C ↦ C.biUnion id = ∅) =
          {∅, {∅}} := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.powerset_empty,
          Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h ↦ h.1
        · rintro (rfl | rfl) <;> simp
      rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty (∅ : Finset 𝕏)).symm]
      simp [hX0]
  · by_cases hNX : N = X.1.erase x
    · have hmem : ({X.1.erase x} : Finset (Finset 𝕏)) ∈
          N.powerset.powerset.filter fun C ↦ C.biUnion id = N := by
        simp [hNX]
      have hXne : X.1.erase x ≠ ∅ := hNX ▸ hN0
      rw [Finset.sum_eq_single {X.1.erase x}]
      · simp [hNX, hXne]
      · intro C hC hCne1
        have hCne0 : C ≠ ∅ := by
          intro hemp
          have hU := (Finset.mem_filter.mp hC).2
          rw [hemp, Finset.biUnion_empty] at hU
          exact hN0 hU.symm
        exact hterm_zero C hC hCne0 hCne1
      · intro hnot
        exact (hnot hmem).elim
    · simp only [hN0, ↓reduceIte, hNX, add_zero]
      refine Finset.sum_eq_zero fun C hC ↦ ?_
      have hU := (Finset.mem_filter.mp hC).2
      have hCne0 : C ≠ ∅ := by
        intro hemp
        rw [hemp, Finset.biUnion_empty] at hU
        exact hN0 hU.symm
      have hCne1 : C ≠ {X.1.erase x} := by
        intro hEq
        rw [hEq, Finset.singleton_biUnion, id_eq] at hU
        exact hNX hU.symm
      exact hterm_zero C hC hCne0 hCne1

/-- Recovery of Step 2 root removal directly from the
Kirkwood--Salsburg hierarchy (`correlation_ks_hierarchy`) and `ksKernel_interpInteraction_eq`
(Section 6.4, Remark, lines 1011–1017). -/
theorem effectiveActivity_interp_via_ks [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (X : {S : Finset 𝕏 // x ∈ S})
    (hZX : partitionFunction z (interpInteraction W x ord X) Λ ≠ 0) :
    effectiveActivity z (interpInteraction W x ord X) x Λ ∅ =
      z x * (1 + if X.1.erase x ⊆ Λ then
        (W X.1 - 1) * correlation z (interpInteraction W x ord X) (X.1.erase x) Λ ∅
      else 0) := by
  let Wx := interpInteraction W x ord X
  have hks := correlation_ks_hierarchy z Wx hZX (s := x) (T := ∅) (Finset.notMem_empty x)
  rw [Finset.sdiff_empty] at hks
  have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
  rw [hsing] at hks
  have hcorr0 : correlation z Wx ∅ Λ ∅ = 1 :=
    correlation_empty z Wx (by simpa [condPartitionFunction_empty_boundary] using hZX)
  rw [effectiveActivity_def, hks]
  have hsum :
      ∑ N ∈ Λ.powerset, z x * ksKernel Wx x N ∅ * correlation z Wx (∅ ∪ N) Λ ∅ =
        z x * (∑ N ∈ Λ.powerset,
            (if N = ∅ then (1 : ℂ) else 0) * correlation z Wx N Λ ∅ +
          ∑ N ∈ Λ.powerset,
            (if N = X.1.erase x then W X.1 - 1 else 0) * correlation z Wx N Λ ∅) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hxN : x ∉ N := fun h ↦ hx (Finset.mem_powerset.mp hN h)
    rw [Finset.empty_union, ksKernel_interpInteraction_eq W ord X hxN]
    ring
  rw [hsum]
  congr 1
  have h1 :
      ∑ N ∈ Λ.powerset, (if N = ∅ then (1 : ℂ) else 0) * correlation z Wx N Λ ∅ = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simp [hcorr0]
    · intro N _ hNne
      simp [hNne]
    · intro hnot
      exact (hnot (Finset.empty_mem_powerset Λ)).elim
  have h2 :
      ∑ N ∈ Λ.powerset,
          (if N = X.1.erase x then W X.1 - 1 else 0) * correlation z Wx N Λ ∅ =
        if X.1.erase x ⊆ Λ then
          (W X.1 - 1) * correlation z Wx (X.1.erase x) Λ ∅
        else 0 := by
    by_cases hsub : X.1.erase x ⊆ Λ
    · rw [ite_eq_left hsub, Finset.sum_eq_single (X.1.erase x)]
      · simp
      · intro N _ hNne
        simp [hNne]
      · intro hnot
        exact (hnot (Finset.mem_powerset.mpr hsub)).elim
    · rw [ite_eq_right hsub]
      refine Finset.sum_eq_zero fun N hN ↦ ?_
      have hne : N ≠ X.1.erase x := fun hEq ↦ hsub (hEq ▸ Finset.mem_powerset.mp hN)
      simp [hne]
  rw [h1, h2]

end KSKernelCover

/-! ### Section 6.4: Partition scheme and covering bounds -/

section PartitionScheme

variable {𝕏 : Type*}

/-- Every nonempty finite set admits a minimum element with respect to an explicit `LinearOrder`. -/
private lemma exists_ord_min {α : Type*} (ord : LinearOrder α) {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ a ∈ s, ord.le m a := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s _ ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hse
      rcases ord.le_total a m with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact ord.le_refl b
        · exact ord.le_trans a m b ham (hmin b hbs)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hma
        · exact hmin b hbs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      exact ⟨a, Finset.mem_singleton_self a, fun b hb ↦
        (Finset.mem_singleton.mp hb) ▸ ord.le_refl a⟩

/-- Strict-order union $\underline{\{L' \in \mathcal{C} \mid L' \prec L\}}$ of subsets preceding
`L` in a collection `C`. -/
private noncomputable def prevUnion [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) (L : Finset 𝕏) : Finset 𝕏 := by
  classical
  exact (C.filter fun L' ↦ ord.lt L' L).biUnion id

/-- Membership characterization for `prevUnion`. -/
private lemma mem_prevUnion [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) (L : Finset 𝕏) (y : 𝕏) :
    y ∈ prevUnion ord C L ↔ ∃ L' ∈ C, ord.lt L' L ∧ y ∈ L' := by
  classical
  unfold prevUnion
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨L', ⟨hL'C, hlt⟩, hy⟩
    exact ⟨L', hL'C, hlt, hy⟩
  · rintro ⟨L', hL'C, hlt, hy⟩
    exact ⟨L', ⟨hL'C, hlt⟩, hy⟩

/-- Minimal subcover $\mathcal{C}^* := \{L \in \mathcal{C} \mid L \not\subseteq
\underline{\{L' \in \mathcal{C} \mid L' \prec L\}}\}$. -/
private noncomputable def minSubcover [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) : Finset (Finset 𝕏) := by
  classical
  exact C.filter fun L ↦ ¬ L ⊆ prevUnion ord C L

/-- Membership characterization for `minSubcover`. -/
private lemma mem_minSubcover [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) (L : Finset 𝕏) :
    L ∈ minSubcover ord C ↔ L ∈ C ∧ ¬ L ⊆ prevUnion ord C L := by
  classical
  unfold minSubcover
  simp only [Finset.mem_filter]

/-- Shadow family $\{L \subseteq N \mid L \subseteq \underline{\{L' \in \mathcal{K} \mid
L' \prec L\}}\}$ redundant relative to `K`. -/
private noncomputable def shadowSet [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (N K : Finset (Finset 𝕏)) : Finset (Finset 𝕏) := by
  classical
  exact N.filter fun L ↦ L ⊆ prevUnion ord K L

/-- Membership characterization for `shadowSet`. -/
private lemma mem_shadowSet [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (P K : Finset (Finset 𝕏)) (L : Finset 𝕏) :
    L ∈ shadowSet ord P K ↔ L ∈ P ∧ L ⊆ prevUnion ord K L := by
  classical
  unfold shadowSet
  simp only [Finset.mem_filter]

/-- Newly covered sites $L \setminus \underline{\{L' \in \mathcal{K} \mid L' \prec L\}}$. -/
private noncomputable def newSites [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (K : Finset (Finset 𝕏)) (L : Finset 𝕏) : Finset 𝕏 :=
  L \ prevUnion ord K L

/-- Strict-order unions are preserved when passing to the minimal subcover $\mathcal{C}^*$. -/
private lemma prevUnion_minSubcover_eq [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) (L : Finset 𝕏) :
    prevUnion ord (minSubcover ord C) L = prevUnion ord C L := by
  ext y
  rw [mem_prevUnion, mem_prevUnion]
  constructor
  · rintro ⟨L', hL', hlt, hy⟩
    exact ⟨L', (mem_minSubcover ord C L').mp hL' |>.1, hlt, hy⟩
  · rintro ⟨L₁, hL₁C, hL₁lt, hy₁⟩
    let S := C.filter fun M ↦ y ∈ M
    have hSne : S.Nonempty := ⟨L₁, Finset.mem_filter.mpr ⟨hL₁C, hy₁⟩⟩
    obtain ⟨L₀, hL₀S, hL₀min⟩ := exists_ord_min ord hSne
    have hL₀C : L₀ ∈ C := (Finset.mem_filter.mp hL₀S).1
    have hy₀ : y ∈ L₀ := (Finset.mem_filter.mp hL₀S).2
    have hL₀le : ord.le L₀ L₁ := hL₀min L₁ (Finset.mem_filter.mpr ⟨hL₁C, hy₁⟩)
    have hL₀lt : ord.lt L₀ L := @lt_of_le_of_lt _ ord.toPreorder _ _ _ hL₀le hL₁lt
    refine ⟨L₀, (mem_minSubcover ord C L₀).mpr ⟨hL₀C, fun hsub ↦ ?_⟩, hL₀lt, hy₀⟩
    obtain ⟨L₂, hL₂C, hL₂lt, hy₂⟩ := (mem_prevUnion ord C L₀ y).mp (hsub hy₀)
    have hle : ord.le L₀ L₂ := hL₀min L₂ (Finset.mem_filter.mpr ⟨hL₂C, hy₂⟩)
    exact (ord.lt_iff_le_not_ge L₂ L₀).mp hL₂lt |>.2 hle

/-- The minimal subcover $\mathcal{C}^*$ covers the exact same union as $\mathcal{C}$. -/
private lemma biUnion_minSubcover_eq [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) :
    (minSubcover ord C).biUnion id = C.biUnion id := by
  ext y
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨L, hL, hy⟩
    exact ⟨L, (mem_minSubcover ord C L).mp hL |>.1, hy⟩
  · rintro ⟨L₁, hL₁C, hy₁⟩
    let S := C.filter fun M ↦ y ∈ M
    have hSne : S.Nonempty := ⟨L₁, Finset.mem_filter.mpr ⟨hL₁C, hy₁⟩⟩
    obtain ⟨L₀, hL₀S, hL₀min⟩ := exists_ord_min ord hSne
    have hL₀C : L₀ ∈ C := (Finset.mem_filter.mp hL₀S).1
    have hy₀ : y ∈ L₀ := (Finset.mem_filter.mp hL₀S).2
    refine ⟨L₀, (mem_minSubcover ord C L₀).mpr ⟨hL₀C, fun hsub ↦ ?_⟩, hy₀⟩
    obtain ⟨L₂, hL₂C, hL₂lt, hy₂⟩ := (mem_prevUnion ord C L₀ y).mp (hsub hy₀)
    have hle : ord.le L₀ L₂ := hL₀min L₂ (Finset.mem_filter.mpr ⟨hL₂C, hy₂⟩)
    exact (ord.lt_iff_le_not_ge L₂ L₀).mp hL₂lt |>.2 hle

/-- Idempotence $(\mathcal{C}^*)^* = \mathcal{C}^*$. -/
private lemma minSubcover_idempotent [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (C : Finset (Finset 𝕏)) :
    minSubcover ord (minSubcover ord C) = minSubcover ord C := by
  ext L
  rw [mem_minSubcover, mem_minSubcover, prevUnion_minSubcover_eq]
  tauto

/-- Disjointness of a minimal subcover $\mathcal{K} = \mathcal{K}^*$ and its shadow set. -/
private lemma disjoint_minSubcover_shadowSet [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (P : Finset (Finset 𝕏)) {K : Finset (Finset 𝕏)} (hK : minSubcover ord K = K) :
    Disjoint K (shadowSet ord P K) := by
  rw [Finset.disjoint_left]
  intro L hLK hLsh
  have hnot := ((mem_minSubcover ord K L).mp (hK.symm ▸ hLK)).2
  exact hnot ((mem_shadowSet ord P K L).mp hLsh).2

/-- Adding shadow elements to `K` leaves every strict-order union `prevUnion ord K L` unchanged. -/
private lemma prevUnion_eq_of_subset_shadowSet [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (P : Finset (Finset 𝕏)) {K C'' : Finset (Finset 𝕏)} (hC'' : C'' ⊆ shadowSet ord P K)
    (L : Finset 𝕏) :
    prevUnion ord (K ∪ C'') L = prevUnion ord K L := by
  ext y
  rw [mem_prevUnion, mem_prevUnion]
  constructor
  · rintro ⟨L₁, hL₁, hL₁lt, hy₁⟩
    let S := (K ∪ C'').filter fun M ↦ y ∈ M
    have hSne : S.Nonempty := ⟨L₁, Finset.mem_filter.mpr ⟨hL₁, hy₁⟩⟩
    obtain ⟨L₀, hL₀S, hL₀min⟩ := exists_ord_min ord hSne
    have hL₀mem : L₀ ∈ K ∪ C'' := (Finset.mem_filter.mp hL₀S).1
    have hy₀ : y ∈ L₀ := (Finset.mem_filter.mp hL₀S).2
    have hL₀le : ord.le L₀ L₁ := hL₀min L₁ (Finset.mem_filter.mpr ⟨hL₁, hy₁⟩)
    have hL₀lt : ord.lt L₀ L := @lt_of_le_of_lt _ ord.toPreorder _ _ _ hL₀le hL₁lt
    rcases Finset.mem_union.mp hL₀mem with hL₀K | hL₀sh
    · exact ⟨L₀, hL₀K, hL₀lt, hy₀⟩
    · have hsub : L₀ ⊆ prevUnion ord K L₀ := ((mem_shadowSet ord P K L₀).mp (hC'' hL₀sh)).2
      obtain ⟨L₂, hL₂K, hL₂lt, hy₂⟩ := (mem_prevUnion ord K L₀ y).mp (hsub hy₀)
      have hL₂S : L₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_union_left C'' hL₂K, hy₂⟩
      have hle : ord.le L₀ L₂ := hL₀min L₂ hL₂S
      exact ((ord.lt_iff_le_not_ge L₂ L₀).mp hL₂lt |>.2 hle).elim
  · rintro ⟨L', hL'K, hlt, hy⟩
    exact ⟨L', Finset.mem_union_left C'' hL'K, hlt, hy⟩

/-- Fiber identity: for a minimal subcover $\mathcal{K} = \mathcal{K}^*$ and any shadow subset
$\mathcal{C}''$, $(\mathcal{K} \cup \mathcal{C}'')^* = \mathcal{K}$. -/
private lemma minSubcover_union_shadowSet [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (P : Finset (Finset 𝕏)) {K C'' : Finset (Finset 𝕏)} (hK : minSubcover ord K = K)
    (hC'' : C'' ⊆ shadowSet ord P K) :
    minSubcover ord (K ∪ C'') = K := by
  ext L
  rw [mem_minSubcover, prevUnion_eq_of_subset_shadowSet ord P hC'']
  constructor
  · rintro ⟨hmem, hnot⟩
    rcases Finset.mem_union.mp hmem with hLK | hLC''
    · exact hLK
    · exact (hnot ((mem_shadowSet ord P K L).mp (hC'' hLC'')).2).elim
  · intro hLK
    exact ⟨Finset.mem_union_left C'' hLK, ((mem_minSubcover ord K L).mp (hK.symm ▸ hLK)).2⟩

/-- General partition-scheme identity over any commutative ring `R`:
grouping covers $\mathcal{C}$ of `N` by their minimal subcover $\mathcal{K} = \mathcal{C}^*$
factors the redundant shadow choices into $\prod_{L \in \mathrm{shadow}(\mathcal{K})} (1 + f(L))$.
-/
private lemma sum_covers_eq_sum_minSubcover [DecidableEq 𝕏] {R : Type*} [CommRing R]
    (ord : LinearOrder (Finset 𝕏)) (N : Finset 𝕏) (f : Finset 𝕏 → R) :
    ∑ C ∈ N.powerset.powerset with C.biUnion id = N, ∏ L ∈ C, f L =
      ∑ K ∈ N.powerset.powerset with K.biUnion id = N ∧ minSubcover ord K = K,
        (∏ L ∈ K, f L) * ∏ L ∈ shadowSet ord N.powerset K, (1 + f L) := by
  let Covers := N.powerset.powerset.filter fun C ↦ C.biUnion id = N
  let MinCovers := N.powerset.powerset.filter fun K ↦ K.biUnion id = N ∧ minSubcover ord K = K
  change ∑ C ∈ Covers, ∏ L ∈ C, f L =
    ∑ K ∈ MinCovers, (∏ L ∈ K, f L) * ∏ L ∈ shadowSet ord N.powerset K, (1 + f L)
  have hmaps : ∀ C ∈ Covers, minSubcover ord C ∈ MinCovers := by
    intro C hC
    have hCsub : C ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have hCU : C.biUnion id = N := (Finset.mem_filter.mp hC).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, minSubcover_idempotent ord C⟩
    · intro L hL
      exact hCsub ((mem_minSubcover ord C L).mp hL).1
    · rw [biUnion_minSubcover_eq, hCU]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKsub : K ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have hKU : K.biUnion id = N := (Finset.mem_filter.mp hK).2.1
  have hKmin : minSubcover ord K = K := (Finset.mem_filter.mp hK).2.2
  have hdisj : Disjoint K (shadowSet ord N.powerset K) :=
    disjoint_minSubcover_shadowSet ord N.powerset hKmin
  rw [Finset.prod_one_add, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun C'' _ ↦ K ∪ C'') ?_ ?_ ?_ ?_
  · intro C'' hC''
    have hC''sub : C'' ⊆ shadowSet ord N.powerset K := Finset.mem_powerset.mp hC''
    have hC''N : C'' ⊆ N.powerset := fun L hL ↦
      ((mem_shadowSet ord N.powerset K L).mp (hC''sub hL)).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hKsub hC''N), ?_⟩,
      minSubcover_union_shadowSet ord N.powerset hKmin hC''sub⟩
    refine Finset.Subset.antisymm ?_ ?_
    · intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨L, hL, hyL⟩
      exact Finset.mem_powerset.mp (Finset.union_subset hKsub hC''N hL) hyL
    · rw [← hKU]
      exact Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_left
  · intro C₁ hC₁ C₂ hC₂ hEq
    have hd₁ : Disjoint K C₁ :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hC₁) hdisj
    have hd₂ : Disjoint K C₂ :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hC₂) hdisj
    have := congrArg (fun D ↦ D \ K) hEq
    simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using this
  · intro C hC
    have hCmem := Finset.mem_filter.mp hC
    have hCsub : C ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem.1).1
    have hCmin : minSubcover ord C = K := hCmem.2
    have hKC : K ⊆ C := fun L hLK ↦ ((mem_minSubcover ord C L).mp (hCmin.symm ▸ hLK)).1
    refine ⟨C \ K, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hKC⟩
    intro L hL
    have hLC : L ∈ C := (Finset.mem_sdiff.mp hL).1
    have hLnotK : L ∉ K := (Finset.mem_sdiff.mp hL).2
    refine (mem_shadowSet ord N.powerset K L).mpr ⟨hCsub hLC, ?_⟩
    have hsub : L ⊆ prevUnion ord C L := by
      by_contra hnot
      exact hLnotK (hCmin ▸ (mem_minSubcover ord C L).mpr ⟨hLC, hnot⟩)
    rwa [← prevUnion_minSubcover_eq ord C L, hCmin] at hsub
  · intro C'' hC''
    have hd : Disjoint K C'' :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hC'') hdisj
    rw [Finset.prod_union hd]

/-- Partition of `N = ⋃ K` into the pairwise disjoint newly covered sets `newSites ord K L`,
yielding `monomialWeight α N = ∏ L ∈ K, monomialWeight α (newSites ord K L)`. -/
private lemma monomialWeight_eq_prod_newSites [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    (α : 𝕏 → ℝ) {Kset : Finset (Finset 𝕏)} {T : Finset 𝕏}
    (hKU : Kset.biUnion id = T) :
    monomialWeight α T = ∏ L ∈ Kset, monomialWeight α (newSites ord Kset L) := by
  have hpart : Kset.biUnion (newSites ord Kset) = T := by
    rw [← hKU]
    ext y
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨L, hLK, hy⟩
      exact ⟨L, hLK, Finset.sdiff_subset hy⟩
    · rintro ⟨L₁, hL₁K, hy₁⟩
      let S := Kset.filter fun M ↦ y ∈ M
      have hSne : S.Nonempty := ⟨L₁, Finset.mem_filter.mpr ⟨hL₁K, hy₁⟩⟩
      obtain ⟨L₀, hL₀S, hL₀min⟩ := exists_ord_min ord hSne
      have hL₀K : L₀ ∈ Kset := (Finset.mem_filter.mp hL₀S).1
      have hy₀ : y ∈ L₀ := (Finset.mem_filter.mp hL₀S).2
      refine ⟨L₀, hL₀K, Finset.mem_sdiff.mpr ⟨hy₀, fun hprev ↦ ?_⟩⟩
      obtain ⟨L₂, hL₂K, hL₂lt, hy₂⟩ := (mem_prevUnion ord Kset L₀ y).mp hprev
      have hle : ord.le L₀ L₂ := hL₀min L₂ (Finset.mem_filter.mpr ⟨hL₂K, hy₂⟩)
      exact (ord.lt_iff_le_not_ge L₂ L₀).mp hL₂lt |>.2 hle
  have hdisj : Set.PairwiseDisjoint (Kset : Set (Finset 𝕏)) (newSites ord Kset) := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    have hmem₁ := Finset.mem_sdiff.mp hy₁
    have hmem₂ := Finset.mem_sdiff.mp hy₂
    have hltgt : ord.lt L₁ L₂ ∨ ord.lt L₂ L₁ := by
      let _ := ord
      exact lt_or_gt_of_ne hne
    rcases hltgt with hlt | hgt
    · exact hmem₂.2 ((mem_prevUnion ord Kset L₂ y).mpr ⟨L₁, hL₁, hlt, hmem₁.1⟩)
    · exact hmem₁.2 ((mem_prevUnion ord Kset L₁ y).mpr ⟨L₂, hL₂, hgt, hmem₂.1⟩)
  rw [← hpart, monomialWeight_def, Finset.prod_biUnion hdisj]
  simp only [monomialWeight_def]

/-- Every element `L` of a minimal subcover `K = minSubcover ord K` contributes at least one new
site: `(newSites ord K L).Nonempty`. -/
private lemma newSites_nonempty_of_mem_minSubcover [DecidableEq 𝕏] (ord : LinearOrder (Finset 𝕏))
    {K : Finset (Finset 𝕏)} (hK : minSubcover ord K = K) {L : Finset 𝕏} (hLK : L ∈ K) :
    (newSites ord K L).Nonempty := by
  exact Finset.sdiff_nonempty.mpr ((mem_minSubcover ord K L).mp (hK.symm ▸ hLK)).2

/-- **Partition-scheme covering bound for the KS kernel**:
for any $\alpha : \mathbb{X} \to \mathbb{R}_{\ge 0}$, $x \in \mathbb{X}$, and
$N \Subset \mathbb{X} \setminus \{x\}$,
$$|\gamma(x, N)|\,\alpha^N \le \sum_{\substack{\mathcal{X} \subseteq \mathbf{F}(x) \\
(\bigcup \mathcal{X}) \setminus \{x\} = N}} \prod_{X \in \mathcal{X}}
\bigl(\mathrm{dobrushinFactor}(W, \alpha, x, X) - 1\bigr).$$ -/
theorem ksKernel_norm_mul_alpha_le [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) {x : 𝕏} {N : Finset 𝕏} (hxN : x ∉ N) :
    ‖ksKernel W x N ∅‖ * monomialWeight α N ≤
      ∑ 𝒳 ∈ (volumeBonds x N).powerset with (𝒳.biUnion Subtype.val).erase x = N,
        ∏ X ∈ 𝒳, (dobrushinFactor W α x X.1 - 1) := by
  let ord : LinearOrder (Finset 𝕏) := by
    classical
    have : IsWellOrder (Finset 𝕏) WellOrderingRel := WellOrderingRel.isWellOrder
    exact linearOrderOfSTO WellOrderingRel
  let MinCovers := N.powerset.powerset.filter fun K ↦ K.biUnion id = N ∧ minSubcover ord K = K
  have hcover :
      ksKernel W x N ∅ =
        ∑ K ∈ MinCovers,
          (∏ L ∈ K, (W (insert x L) - 1)) * ∏ L ∈ shadowSet ord N.powerset K, W (insert x L) := by
    rw [ksKernel_eq_cover_sum W hxN (Finset.disjoint_empty_right N)]
    have h1 :
        ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
            ∏ L ∈ C, (condInteraction W ∅ (insert x L) - 1) =
          ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
            ∏ L ∈ C, (W (insert x L) - 1) := by
      refine Finset.sum_congr rfl fun C _ ↦ Finset.prod_congr rfl fun L _ ↦ ?_
      rw [condInteraction_empty]
    rw [h1, sum_covers_eq_sum_minSubcover ord N (fun L ↦ W (insert x L) - 1)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun L _ ↦ ?_
    ring
  have hαN : 0 ≤ monomialWeight α N := monomialWeight_nonneg fun y _ ↦ hα y
  have hstep1 :
      ‖ksKernel W x N ∅‖ * monomialWeight α N ≤
        ∑ K ∈ MinCovers,
          (∏ L ∈ K, (‖W (insert x L) - 1‖ * monomialWeight α (newSites ord K L))) *
            ∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖ := by
    rw [hcover]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hαN).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKU : K.biUnion id = N := (Finset.mem_filter.mp hK).2.1
    rw [norm_mul, norm_prod, norm_prod, monomialWeight_eq_prod_newSites ord α hKU]
    have hmul :
        (∏ L ∈ K, ‖W (insert x L) - 1‖) * (∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖) *
            ∏ L ∈ K, monomialWeight α (newSites ord K L) =
          ((∏ L ∈ K, ‖W (insert x L) - 1‖) * ∏ L ∈ K, monomialWeight α (newSites ord K L)) *
            ∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖ := by ring
    rw [hmul, Finset.prod_mul_distrib]
  have hstep2 :
      ∑ K ∈ MinCovers,
          (∏ L ∈ K, (‖W (insert x L) - 1‖ * monomialWeight α (newSites ord K L))) *
            ∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖ ≤
        ∑ K ∈ MinCovers,
          (∏ L ∈ K, (dobrushinFactor W α x (insert x L) - 1)) *
            ∏ L ∈ shadowSet ord N.powerset K, dobrushinFactor W α x (insert x L) := by
    refine Finset.sum_le_sum fun K hK ↦ ?_
    have hKsub : K ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hKmin : minSubcover ord K = K := (Finset.mem_filter.mp hK).2.2
    have hprod1 :
        ∏ L ∈ K, (‖W (insert x L) - 1‖ * monomialWeight α (newSites ord K L)) ≤
          ∏ L ∈ K, (dobrushinFactor W α x (insert x L) - 1) := by
      refine Finset.prod_le_prod₀ (fun L _ ↦ mul_nonneg (norm_nonneg _)
        (monomialWeight_nonneg fun y _ ↦ hα y)) fun L hLK ↦ ?_
      have hLN : L ⊆ N := Finset.mem_powerset.mp (hKsub hLK)
      have hxL : x ∉ L := fun hx ↦ hxN (hLN hx)
      have hne : (newSites ord K L).Nonempty :=
        newSites_nonempty_of_mem_minSubcover ord hKmin hLK
      have hsub : newSites ord K L ⊆ @Finset.erase 𝕏 (Classical.decEq 𝕏) (insert x L) x := by
        intro y hy
        have hyL : y ∈ L := Finset.sdiff_subset hy
        have hyne : y ≠ x := fun hEq ↦ hxL (hEq ▸ hyL)
        exact (@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) y x (insert x L)).mpr
          ⟨hyne, Finset.mem_insert_of_mem hyL⟩
      have hle := one_add_norm_sub_one_mul_le_dobrushinFactorOn W α (insert x L)
        (@Finset.erase 𝕏 (Classical.decEq 𝕏) (insert x L) x) hsub hne
      rw [← dobrushinFactor_def] at hle
      linarith
    have hprod2 :
        ∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖ ≤
          ∏ L ∈ shadowSet ord N.powerset K, dobrushinFactor W α x (insert x L) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun L _ ↦ ?_
      rw [dobrushinFactor_def]
      exact norm_le_dobrushinFactorOn W α (insert x L) _
    have hnonneg1 :
        0 ≤ ∏ L ∈ K, (dobrushinFactor W α x (insert x L) - 1) := by
      refine (Finset.prod_nonneg fun L _ ↦ mul_nonneg (norm_nonneg _)
        (monomialWeight_nonneg fun y _ ↦ hα y)).trans hprod1
    have hnonneg2 :
        0 ≤ ∏ L ∈ shadowSet ord N.powerset K, ‖W (insert x L)‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    exact mul_le_mul hprod1 hprod2 hnonneg2 hnonneg1
  have hstep3 :
      ∑ K ∈ MinCovers,
          (∏ L ∈ K, (dobrushinFactor W α x (insert x L) - 1)) *
            ∏ L ∈ shadowSet ord N.powerset K, dobrushinFactor W α x (insert x L) =
        ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
          ∏ L ∈ C, (dobrushinFactor W α x (insert x L) - 1) := by
    symm
    rw [sum_covers_eq_sum_minSubcover ord N (fun L ↦ dobrushinFactor W α x (insert x L) - 1)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun L _ ↦ ?_
    ring
  have hstep4 :
      ∑ C ∈ N.powerset.powerset with C.biUnion id = N,
          ∏ L ∈ C, (dobrushinFactor W α x (insert x L) - 1) =
        ∑ 𝒳 ∈ (volumeBonds x N).powerset with (𝒳.biUnion Subtype.val).erase x = N,
          ∏ X ∈ 𝒳, (dobrushinFactor W α x X.1 - 1) := by
    let φ : Finset 𝕏 → {S : Finset 𝕏 // x ∈ S} := fun L ↦ ⟨insert x L, Finset.mem_insert_self x L⟩
    have hφ_inj : ∀ {L₁ L₂ : Finset 𝕏}, L₁ ⊆ N → L₂ ⊆ N → φ L₁ = φ L₂ → L₁ = L₂ := by
      intro L₁ L₂ h₁ h₂ hEq
      have hx₁ : x ∉ L₁ := fun hx ↦ hxN (h₁ hx)
      have hx₂ : x ∉ L₂ := fun hx ↦ hxN (h₂ hx)
      have hval : insert x L₁ = insert x L₂ := congrArg Subtype.val hEq
      have := congrArg (fun S ↦ S.erase x) hval
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    refine Finset.sum_bij (fun C _ ↦ C.image φ) ?_ ?_ ?_ ?_
    · intro C hC
      have hCsub : C ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      have hCU : C.biUnion id = N := (Finset.mem_filter.mp hC).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro X hX
        rcases Finset.mem_image.mp hX with ⟨L, hLC, rfl⟩
        rw [mem_volumeBonds]
        have hLN : L ⊆ N := Finset.mem_powerset.mp (hCsub hLC)
        have hxL : x ∉ L := fun hx ↦ hxN (hLN hx)
        simpa [φ, Finset.erase_insert hxL] using hLN
      · ext y
        simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hyne, X, ⟨L, hLC, rfl⟩, hyX⟩
          have hyL : y ∈ L := (Finset.mem_insert.mp hyX).resolve_left hyne
          rw [← hCU]
          exact Finset.mem_biUnion.mpr ⟨L, hLC, hyL⟩
        · intro hyN
          have hyne : y ≠ x := fun hEq ↦ hxN (hEq ▸ hyN)
          rw [← hCU] at hyN
          rcases Finset.mem_biUnion.mp hyN with ⟨L, hLC, hyL⟩
          exact ⟨hyne, φ L, ⟨L, hLC, rfl⟩, Finset.mem_insert_of_mem hyL⟩
    · intro C₁ hC₁ C₂ hC₂ hEq
      have h₁ : C₁ ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₁).1
      have h₂ : C₂ ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₂).1
      ext L
      constructor
      · intro hL₁
        have hmem : φ L ∈ C₂.image φ := hEq ▸ Finset.mem_image_of_mem φ hL₁
        rcases Finset.mem_image.mp hmem with ⟨L', hL'₂, hφeq⟩
        rwa [← hφ_inj (Finset.mem_powerset.mp (h₂ hL'₂)) (Finset.mem_powerset.mp (h₁ hL₁)) hφeq]
      · intro hL₂
        have hmem : φ L ∈ C₁.image φ := hEq.symm ▸ Finset.mem_image_of_mem φ hL₂
        rcases Finset.mem_image.mp hmem with ⟨L', hL'₁, hφeq⟩
        rwa [← hφ_inj (Finset.mem_powerset.mp (h₁ hL'₁)) (Finset.mem_powerset.mp (h₂ hL₂)) hφeq]
    · intro 𝒳 h𝒳
      have h𝒳sub : 𝒳 ⊆ volumeBonds x N := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒳).1
      have h𝒳U : (𝒳.biUnion Subtype.val).erase x = N := (Finset.mem_filter.mp h𝒳).2
      refine ⟨𝒳.image fun X ↦ X.1.erase x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro L hL
          rcases Finset.mem_image.mp hL with ⟨X, hX, rfl⟩
          exact Finset.mem_powerset.mpr (mem_volumeBonds.mp (h𝒳sub hX))
        · ext y
          simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
          rw [← h𝒳U, Finset.mem_erase, Finset.mem_biUnion]
          constructor
          · rintro ⟨L, ⟨X, hX, rfl⟩, hy⟩
            exact ⟨(Finset.mem_erase.mp hy).1, X, hX, (Finset.mem_erase.mp hy).2⟩
          · rintro ⟨hyne, X, hX, hyX⟩
            exact ⟨X.1.erase x, ⟨X, hX, rfl⟩, Finset.mem_erase.mpr ⟨hyne, hyX⟩⟩
      · ext X
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨L, ⟨Y, hY, rfl⟩, rfl⟩
          have hYX : φ (Y.1.erase x) = Y := Subtype.ext (Finset.insert_erase Y.2)
          rwa [hYX]
        · intro hX
          refine ⟨X.1.erase x, ⟨X, hX, rfl⟩, Subtype.ext (Finset.insert_erase X.2)⟩
    · intro C hC
      have hCsub : C ⊆ N.powerset := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      rw [Finset.prod_image]
      intro L₁ hL₁ L₂ hL₂ hEq
      exact hφ_inj (Finset.mem_powerset.mp (hCsub hL₁)) (Finset.mem_powerset.mp (hCsub hL₂)) hEq
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4).le)

/-- Erasing `x` from the reference volume does not change `volumeBonds x Λ`. -/
theorem volumeBonds_erase_self [DecidableEq 𝕏] (x : 𝕏) (Λ : Finset 𝕏) :
    volumeBonds x (Λ.erase x) = volumeBonds x Λ := by
  ext X
  rw [mem_volumeBonds, mem_volumeBonds]
  constructor
  · exact fun h ↦ h.trans (Finset.erase_subset x Λ)
  · intro h y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, h hy⟩

/-- **Weighted KS kernel sum reduction** (`\label{cor:sum-gamma-alpha-bound}`, first identity):
$$\sum_{N \subseteq \Lambda} |\gamma(x, N)|\,\alpha^N =
(1 + \alpha(x)\,\mathbf{1}_\Lambda(x)) \sum_{N \subseteq \Lambda \setminus \{x\}}
|\gamma(x, N)|\,\alpha^N.$$ -/
theorem sum_ksKernel_norm_mul_alpha_eq [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ)
    (x : 𝕏) (Λ : Finset 𝕏) :
    ∑ N ∈ Λ.powerset, ‖ksKernel W x N ∅‖ * monomialWeight α N =
      (1 + if x ∈ Λ then α x else 0) *
        ∑ N ∈ (Λ.erase x).powerset, ‖ksKernel W x N ∅‖ * monomialWeight α N := by
  by_cases hxΛ : x ∈ Λ
  · simp only [hxΛ, ↓reduceIte]
    have hsplit : Λ = insert x (Λ.erase x) := (Finset.insert_erase hxΛ).symm
    conv_lhs => rw [hsplit, Finset.powerset_insert]
    rw [Finset.sum_union]
    · have himg :
          ∑ N ∈ (Λ.erase x).powerset.image (insert x),
              ‖ksKernel W x N ∅‖ * monomialWeight α N =
            α x * ∑ N ∈ (Λ.erase x).powerset, ‖ksKernel W x N ∅‖ * monomialWeight α N := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun N hN ↦ ?_
          have hxN : x ∉ N := fun hx ↦ Finset.notMem_erase x Λ (Finset.mem_powerset.mp hN hx)
          have hker : ‖ksKernel W x (insert x N) ∅‖ = ‖ksKernel W x N ∅‖ := by
            rw [ksKernel_erase_eq W x (insert x N) ∅, Finset.erase_insert hxN]
            simp
          rw [hker, monomialWeight_insert α hxN]
          ring
        · intro N₁ hN₁ N₂ hN₂ hEq
          have hx₁ : x ∉ N₁ := fun hx ↦ Finset.notMem_erase x Λ (Finset.mem_powerset.mp hN₁ hx)
          have hx₂ : x ∉ N₂ := fun hx ↦ Finset.notMem_erase x Λ (Finset.mem_powerset.mp hN₂ hx)
          have := congrArg (fun S ↦ S.erase x) hEq
          simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨N, _, rfl⟩
      exact Finset.notMem_erase x Λ (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self x N))
  · simp [hxΛ]

/-- **Weighted KS kernel product bound** (`\label{cor:sum-gamma-alpha-bound}`, second display):
for $\alpha : \mathbb{X} \to \mathbb{R}_{\ge 0}$, $x \in \mathbb{X}$, and $\Lambda \Subset
\mathbb{X}$,
$$\sum_{N \subseteq \Lambda \setminus \{x\}} |\gamma(x, N)|\,\alpha^N \le
\prod_{X \in \mathbf{F}(x) : X \setminus \{x\} \subseteq \Lambda}
\mathrm{dobrushinFactor}(W, \alpha, x, X).$$ -/
theorem sum_ksKernel_erase_norm_mul_alpha_le [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : 𝕏) (Λ : Finset 𝕏) :
    ∑ N ∈ (Λ.erase x).powerset, ‖ksKernel W x N ∅‖ * monomialWeight α N ≤
      ∏ X ∈ volumeBonds x Λ, dobrushinFactor W α x X.1 := by
  have hle :
      ∑ N ∈ (Λ.erase x).powerset, ‖ksKernel W x N ∅‖ * monomialWeight α N ≤
        ∑ N ∈ (Λ.erase x).powerset,
          ∑ 𝒳 ∈ (volumeBonds x N).powerset with (𝒳.biUnion Subtype.val).erase x = N,
            ∏ X ∈ 𝒳, (dobrushinFactor W α x X.1 - 1) := by
    refine Finset.sum_le_sum fun N hN ↦ ?_
    have hxN : x ∉ N := fun hx ↦ Finset.notMem_erase x Λ (Finset.mem_powerset.mp hN hx)
    exact ksKernel_norm_mul_alpha_le W hα hxN
  refine hle.trans_eq ?_
  have hmaps : ∀ 𝒳 ∈ (volumeBonds x Λ).powerset,
      (𝒳.biUnion Subtype.val).erase x ∈ (Λ.erase x).powerset := by
    intro 𝒳 h𝒳
    rw [Finset.mem_powerset]
    intro y hy
    have hmem := Finset.mem_erase.mp hy
    rcases Finset.mem_biUnion.mp hmem.2 with ⟨X, hX, hyX⟩
    have hXΛ : X.1.erase x ⊆ Λ := mem_volumeBonds.mp (Finset.mem_powerset.mp h𝒳 hX)
    exact Finset.mem_erase.mpr ⟨hmem.1, hXΛ (Finset.mem_erase.mpr ⟨hmem.1, hyX⟩)⟩
  have hfib :
      ∑ N ∈ (Λ.erase x).powerset,
          ∑ 𝒳 ∈ (volumeBonds x N).powerset with (𝒳.biUnion Subtype.val).erase x = N,
            ∏ X ∈ 𝒳, (dobrushinFactor W α x X.1 - 1) =
        ∑ N ∈ (Λ.erase x).powerset,
          ∑ 𝒳 ∈ (volumeBonds x Λ).powerset with (𝒳.biUnion Subtype.val).erase x = N,
            ∏ X ∈ 𝒳, (dobrushinFactor W α x X.1 - 1) := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hNΛ : N ⊆ Λ := (Finset.mem_powerset.mp hN).trans (Finset.erase_subset x Λ)
    congr 1
    ext 𝒳
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h𝒳N, hU⟩
      refine ⟨fun X hX ↦ mem_volumeBonds.mpr ((mem_volumeBonds.mp (h𝒳N hX)).trans hNΛ), hU⟩
    · rintro ⟨_, hU⟩
      refine ⟨fun X hX ↦ mem_volumeBonds.mpr ?_, hU⟩
      intro y hy
      rw [← hU]
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hy).1, Finset.mem_biUnion.mpr ⟨X, hX, (Finset.mem_erase.mp hy).2⟩⟩
  rw [hfib, Finset.sum_fiberwise_of_maps_to hmaps]
  have hprod :
      ∏ X ∈ volumeBonds x Λ, dobrushinFactor W α x X.1 =
        ∏ X ∈ volumeBonds x Λ, (1 + (dobrushinFactor W α x X.1 - 1)) := by
    refine Finset.prod_congr rfl fun X _ ↦ ?_
    ring
  rw [hprod, Finset.prod_one_add]

/-- Weighted sum bound for the reduced kernel $\widehat{\gamma}(x, N \mid \varnothing)$ over
$N \subseteq \Lambda \setminus \{x\}$:
$$\sum_{N \subseteq \Lambda \setminus \{x\}} |\widehat{\gamma}(x, N)|\,\alpha^N \le
\prod_{\substack{X \in \mathbf{F}(x) \setminus \{\{x\}\} \\ X \setminus \{x\} \subseteq \Lambda}}
\mathrm{dobrushinFactor}(W, \alpha, x, X).$$ -/
theorem sum_ksKernelHat_erase_norm_mul_alpha_le [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : 𝕏) (Λ : Finset 𝕏) :
    ∑ N ∈ (Λ.erase x).powerset, ‖ksKernelHat W x N ∅‖ * monomialWeight α N ≤
      ∏ X ∈ (volumeBonds x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩,
        dobrushinFactor W α x X.1 := by
  let W' : Finset 𝕏 → ℂ := fun S ↦ if S = {x} then 1 else W S
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hhat : ∀ N ∈ (Λ.erase x).powerset, ksKernelHat W x N ∅ = ksKernel W' x N ∅ := by
    intro N hN
    have hxN : x ∉ N := fun hx ↦ Finset.notMem_erase x Λ (Finset.mem_powerset.mp hN hx)
    rw [ksKernel_eq_mul_ksKernelHat W' hxN (Finset.disjoint_empty_right N),
      condBoltzmannFactor_singleton, condInteraction_empty]
    have hW'x : W' {x} = 1 := by simp [W']
    rw [hW'x, one_mul, ksKernelHat_def, ksKernelHat_def]
    refine Finset.sum_congr rfl fun C hC ↦ Finset.prod_congr rfl fun L hLC ↦ ?_
    have hLmem := Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hLC)
    have hne : insert x L ≠ {x} := by
      intro hEq
      apply hLmem.1
      have hxL : x ∉ L := fun hx ↦ hxN (Finset.mem_powerset.mp hLmem.2 hx)
      have := congrArg (fun S ↦ S.erase x) hEq
      simpa [Finset.erase_insert hxL] using this
    simp [W', hne]
  have hLHS :
      ∑ N ∈ (Λ.erase x).powerset, ‖ksKernelHat W x N ∅‖ * monomialWeight α N =
        ∑ N ∈ (Λ.erase x).powerset, ‖ksKernel W' x N ∅‖ * monomialWeight α N := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [hhat N hN]
  rw [hLHS]
  refine (sum_ksKernel_erase_norm_mul_alpha_le W' hα x Λ).trans_eq ?_
  rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ (singleton_mem_volumeBonds x Λ)]
  have hx0_fac : dobrushinFactor W' α x x0.1 = 1 := by
    simp [x0, W', dobrushinFactor_singleton]
  rw [hx0_fac, one_mul]
  refine Finset.prod_congr rfl fun X hX ↦ ?_
  have hXne : X.1 ≠ {x} := fun hEq ↦ Finset.ne_of_mem_erase hX (Subtype.ext hEq)
  have hW'X : W' X.1 = W X.1 := by simp [W', hXne]
  refine le_antisymm ?_ ?_
  · rw [dobrushinFactor_le_iff]
    rw [dobrushinFactor_def]
    refine ⟨by simpa [hW'X] using norm_le_dobrushinFactorOn W α X.1 _, fun S hS hSne ↦ ?_⟩
    simpa [hW'X] using one_add_norm_sub_one_mul_le_dobrushinFactorOn W α X.1 _ hS hSne
  · rw [dobrushinFactor_le_iff]
    rw [dobrushinFactor_def]
    refine ⟨by simpa [hW'X] using norm_le_dobrushinFactorOn W' α X.1 _, fun S hS hSne ↦ ?_⟩
    simpa [hW'X] using one_add_norm_sub_one_mul_le_dobrushinFactorOn W' α X.1 _ hS hSne

/-- **Gallavotti--Miracle-Solé exponential bound** (Section 6.4, line 1077):
for $W(X) = \exp(-V(X))$ and $\alpha \equiv 1$,
$$\sum_{N \subseteq \Lambda \setminus \{x\}} |\widehat{\gamma}(x, N)| \le
\exp\!\left(\sum_{\substack{X \in \mathbf{F}(x) \setminus \{\{x\}\} \\
X \setminus \{x\} \subseteq \Lambda}} |V(X)|\right).$$ -/
theorem sum_ksKernelHat_erase_norm_le_exp [DecidableEq 𝕏] (V : Finset 𝕏 → ℂ) (x : 𝕏)
    (Λ : Finset 𝕏) :
    ∑ N ∈ (Λ.erase x).powerset, ‖ksKernelHat (fun S ↦ Complex.exp (-V S)) x N ∅‖ ≤
      Real.exp (∑ X ∈ (volumeBonds x Λ).erase ⟨{x}, Finset.mem_singleton_self x⟩, ‖V X.1‖) := by
  let W : Finset 𝕏 → ℂ := fun S ↦ Complex.exp (-V S)
  have h1 :
      ∑ N ∈ (Λ.erase x).powerset, ‖ksKernelHat W x N ∅‖ =
        ∑ N ∈ (Λ.erase x).powerset, ‖ksKernelHat W x N ∅‖ * monomialWeight (fun _ ↦ (1 : ℝ)) N := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    simp
  rw [h1]
  refine (sum_ksKernelHat_erase_norm_mul_alpha_le W (fun _ ↦ zero_le_one) x Λ).trans ?_
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun X _ ↦ dobrushinFactor_nonneg W _ x X.1) fun X _ ↦ ?_
  rw [dobrushinFactor_le_iff]
  refine ⟨?_, fun S _ _ ↦ ?_⟩
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-V X.1).re ≤ |(-V X.1).re| := le_abs_self _
    have habs : |(-V X.1).re| ≤ ‖-V X.1‖ := Complex.abs_re_le_norm (-V X.1)
    simpa [norm_neg] using hre.trans habs
  · rw [monomialWeight_one, mul_one]
    have hexp := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-V X.1) 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      norm_neg] at hexp
    dsimp only [W]
    linarith

end PartitionScheme

/-! ### Section 6.5: Alternative Kirkwood--Salsburg proof of `thm:dobrushin-Z-non-zero-finite` -/

section AlternativeProof

variable {𝕏 : Type*}

/-- **Monotone domination of the multiplicative ansatz under the Dobrushin--Sokal criterion**
(Section 6.5, lines 1085–1090): under `DobrushinSokalCriterion z W r`, the ansatz
$\xi = \mathrm{ksAnsatz}(r, \Lambda)$ satisfies $\widetilde{K}_\Lambda \xi \le \xi$ for every
selector $s$. -/
theorem ks_ansatz_domination_of_dobrushin [DecidableEq 𝕏] {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    {r : 𝕏 → ℝ} (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏)
    {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X) (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel (ksAnsatz r Λ) X ≤ ksAnsatz r Λ X := by
  obtain ⟨hr, hbound⟩ := (dobrushinSokalCriterion_def z W r).mp hcrit
  let α : 𝕏 → ℝ := alphaOfRadius r
  have hα : ∀ y, 0 ≤ α y := fun y ↦ alphaOfRadius_nonneg (hr y).1 (hr y).2
  refine ksMajorantOperator_ksAnsatz_le z W r Λ hsel hr (fun x X' hxX' ↦ ?_) X
  let W' : Finset 𝕏 → ℂ := condInteraction W X'
  have hker :
      ∑ N ∈ (Λ \ X').powerset, ‖ksKernel W x N X'‖ * monomialWeight α N =
        ∑ N ∈ (Λ \ X').powerset, ‖ksKernel W' x N ∅‖ * monomialWeight α N := by
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have hNX' : Disjoint N X' :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hN) Finset.sdiff_disjoint
    rw [ksKernel_eq_condInteraction W x hNX']
  rw [hker, sum_ksKernel_norm_mul_alpha_eq W' α x (Λ \ X')]
  have hmem_iff : x ∈ Λ \ X' ↔ x ∈ Λ := by
    simp [hxX']
  rw [if_congr hmem_iff rfl rfl]
  have hcoef_nonneg : 0 ≤ 1 + if x ∈ Λ then α x else 0 := by
    split_ifs
    · linarith [hα x]
    · norm_num
  have hprod_bound :
      ‖z x‖ * ∏ Y ∈ volumeBonds x (Λ \ X'), dobrushinFactor W' α x Y.1 ≤ r x := by
    have hprod_nonneg : 0 ≤ ∏ Y ∈ volumeBonds x (Λ \ X'), dobrushinFactor W' α x Y.1 :=
      Finset.prod_nonneg fun Y _ ↦ dobrushinFactor_nonneg W' α x Y.1
    refine (ENNReal.ofReal_le_ofReal_iff (hr x).1).mp ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg fun Y _ ↦ dobrushinFactor_nonneg W' α x Y.1]
    let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
    have hf1 : ∀ Y ≠ x0, 1 ≤ ENNReal.ofReal (dobrushinFactor W' α x Y.1) := fun Y hY ↦ by
      have hne : Y.1 ≠ {x} := fun hEq ↦ hY (Subtype.ext hEq)
      simpa using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton W' hα hne)
    have hfin_le :
        ∏ Y ∈ volumeBonds x (Λ \ X'), ENNReal.ofReal (dobrushinFactor W' α x Y.1) ≤
          dobrushinProd W' α x := by
      rw [dobrushinProd_def]
      exact ennreal_finset_prod_le_tprod_of_mem x0 hf1 (singleton_mem_volumeBonds x (Λ \ X'))
    have hcond_le : dobrushinProd W' α x ≤ dobrushinProd W α x := by
      simpa [W', hxX'] using dobrushinProd_cond_le W hα x X'
    calc ENNReal.ofReal ‖z x‖ *
          ∏ Y ∈ volumeBonds x (Λ \ X'), ENNReal.ofReal (dobrushinFactor W' α x Y.1)
        ≤ ENNReal.ofReal ‖z x‖ * dobrushinProd W' α x := mul_le_mul_right hfin_le _
      _ ≤ ENNReal.ofReal ‖z x‖ * dobrushinProd W α x := mul_le_mul_right hcond_le _
      _ ≤ ENNReal.ofReal (r x) := hbound x
  calc ‖z x‖ * ((1 + if x ∈ Λ then α x else 0) *
          ∑ N ∈ ((Λ \ X').erase x).powerset, ‖ksKernel W' x N ∅‖ * monomialWeight α N)
      ≤ ‖z x‖ * ((1 + if x ∈ Λ then α x else 0) *
          ∏ Y ∈ volumeBonds x (Λ \ X'), dobrushinFactor W' α x Y.1) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (sum_ksKernel_erase_norm_mul_alpha_le W' hα x (Λ \ X')) hcoef_nonneg)
          (norm_nonneg _)
    _ = (‖z x‖ * ∏ Y ∈ volumeBonds x (Λ \ X'), dobrushinFactor W' α x Y.1) *
          (1 + if x ∈ Λ then α x else 0) := by ring
    _ ≤ r x * (1 + if x ∈ Λ then α x else 0) :=
        mul_le_mul_of_nonneg_right hprod_bound hcoef_nonneg

/-- **Kirkwood--Salsburg Picard convergence under the Dobrushin--Sokal criterion**
(Section 6.5, lines 1091–1096): under `DobrushinSokalCriterion z W r`, for every finite volume
$\Lambda$ and selector $s$, the KS Picard iterates converge pointwise to the true correlation
function $X \mapsto R(X, \Lambda)$, $Z(\Lambda) \neq 0$, and
$|R(X, \Lambda)| \le \mathrm{ksAnsatz}(r, \Lambda)(X)$ for all $X \Subset \mathbb{X}$. -/
theorem ks_picard_convergence_of_dobrushin [DecidableEq 𝕏] {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    {r : 𝕏 → ℝ} (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏)
    {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X) :
    (∀ X : Finset 𝕏,
      Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n X) Filter.atTop
        (nhds (correlation z W X Λ ∅))) ∧
    IsKSSolution z W Λ (fun X ↦ correlation z W X Λ ∅) ∧
    partitionFunction z W Λ ≠ 0 ∧
    (∀ X : Finset 𝕏, ‖correlation z W X Λ ∅‖ ≤ ksAnsatz r Λ X) := by
  have hr : ∀ x, 0 ≤ r x ∧ r x < 1 := ((dobrushinSokalCriterion_def z W r).mp hcrit).1
  obtain ⟨ρ, htend, hKS, _, hZ, hcorr, hbound⟩ :=
    ks_solution_of_jansen_kolesnikov_domination z W Λ hsel
      (ksAnsatz_nonneg hr Λ) (ksAnsatz_empty r Λ)
      (ks_ansatz_domination_of_dobrushin hcrit Λ hsel)
  have hfun : (fun X ↦ correlation z W X Λ ∅) = ρ := funext hcorr
  refine ⟨fun X ↦ ?_, hfun.symm ▸ hKS, hZ, hbound⟩
  rw [hcorr X]
  exact htend X

/-- **Alternative KS proof of partition-function zero-freeness**
(`\label{thm:dobrushin-Z-non-zero-finite}`, Section 6.5, line 1096):
under `DobrushinSokalCriterion z W r`, $Z(\Lambda) \neq 0$ for every $\Lambda \Subset \mathbb{X}$.
-/
theorem partitionFunction_ne_zero_via_ks {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    partitionFunction z W Λ ≠ 0 := by
  classical
  exact (ks_picard_convergence_of_dobrushin hcrit Λ (fun _ hX ↦ hX.choose_spec)).2.2.1

/-- **Alternative KS proof of the uniform effective-activity bound**
(`\label{thm:dobrushin-Z-non-zero-finite}`, Section 6.5, lines 1096–1098):
under `DobrushinSokalCriterion z W r`, $|\widehat{z}(x, \Lambda)| \le r(x)$ for every
$x \notin \Lambda$. -/
theorem effectiveActivity_norm_le_via_ks {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) {x : 𝕏} {Λ : Finset 𝕏} (hx : x ∉ Λ) :
    ‖effectiveActivity z W x Λ ∅‖ ≤ r x := by
  classical
  have hbound :=
    (ks_picard_convergence_of_dobrushin hcrit Λ (fun _ hX ↦ hX.choose_spec)).2.2.2 {x}
  rw [effectiveActivity_def]
  simpa [ksAnsatz_singleton_of_notMem r hx] using hbound

/-- **Alternative KS proof of two-sided partition-function bounds**
(`\label{thm:dobrushin-Z-non-zero-finite}`, Section 6.5, lines 1099–1103):
under `DobrushinSokalCriterion z W r`, for every finite volume $\Lambda \Subset \mathbb{X}$,
$$0 < (1 - r)^\Lambda \le |Z(\Lambda)| \le (1 + r)^\Lambda.$$ -/
theorem partitionFunction_bounds_via_ks {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    0 < monomialWeight (fun x ↦ 1 - r x) Λ ∧
      monomialWeight (fun x ↦ 1 - r x) Λ ≤ ‖partitionFunction z W Λ‖ ∧
      ‖partitionFunction z W Λ‖ ≤ monomialWeight (fun x ↦ 1 + r x) Λ := by
  classical
  have hr : ∀ x, 0 ≤ r x ∧ r x < 1 := ((dobrushinSokalCriterion_def z W r).mp hcrit).1
  induction Λ using Finset.induction with
  | empty => simp
  | @insert x Λ hx ih =>
    obtain ⟨hpos, hlow, hup⟩ := ih
    have hZ : partitionFunction z W Λ ≠ 0 := partitionFunction_ne_zero_via_ks hcrit Λ
    have hzhat : ‖effectiveActivity z W x Λ ∅‖ ≤ r x := effectiveActivity_norm_le_via_ks hcrit hx
    have hrx0 : 0 ≤ r x := (hr x).1
    have hrx1 : r x < 1 := (hr x).2
    have h1_sub_pos : 0 < 1 - r x := sub_pos.mpr hrx1
    have h1_sub_le : 1 - r x ≤ ‖1 + effectiveActivity z W x Λ ∅‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-effectiveActivity z W x Λ ∅)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
      linarith
    have h1_add_le : ‖1 + effectiveActivity z W x Λ ∅‖ ≤ 1 + r x := by
      have htri := norm_add_le (1 : ℂ) (effectiveActivity z W x Λ ∅)
      rw [norm_one] at htri
      linarith
    rw [partitionFunction_insert_eq_mul_one_add z W hx hZ, norm_mul,
      monomialWeight_insert _ hx, monomialWeight_insert _ hx]
    refine ⟨mul_pos h1_sub_pos hpos, ?_, ?_⟩
    · rw [mul_comm (1 - r x)]
      exact mul_le_mul hlow h1_sub_le h1_sub_pos.le (norm_nonneg _)
    · rw [mul_comm (1 + r x)]
      exact mul_le_mul hup h1_add_le (norm_nonneg _)
        (monomialWeight_nonneg fun y _ ↦ by linarith [(hr y).1])

end AlternativeProof

end Papers.arxiv_2508_12078
