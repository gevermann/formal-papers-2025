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

public import Papers.arxiv_2508_12078.DobrushinFactor

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite-Volume Kirkwood--Salsburg Equations, Picard Iteration, and Monotone Domination

This module formalizes Sections 6.1–6.3 of Jan Philipp Neumann, *A Multi-Body Dobrushin--Sokal
Criterion -- Part I* (`arXiv:2508.12078v1`): the Kirkwood--Salsburg (KS) kernel
$\gamma(s, N \mid B)$, Möbius inversion and the finite-volume KS hierarchy for pinned partition
functions and correlations, uniqueness of KS solutions, the
selector-dependent KS operator $K_\Lambda$ and selector-independence of its Picard iteration,
the Jansen--Kolesnikov monotone domination
convergence theorem, and the multiplicative ansatz
function $\xi(X) = (\alpha \mathbf{1}_\Lambda + r \mathbf{1}_{\mathbb{X} \setminus \Lambda})^X$.

## Main declarations

- `ksKernel`, `condBoltzmannFactor_singleton_eq_sum_ksKernel`: KS kernel $\gamma(s, N \mid B)$ and
  Möbius inversion $\kappa(s \mid B \cup M) = \sum_{N \subseteq M} \gamma(s, N \mid B)$.
- `pinnedPartitionFunction_insert_ks`, `correlation_ks_hierarchy`: finite-volume KS identities for
  pinned partition functions and correlations.
- `IsKSSolution`, `ks_uniqueness`, `ks_uniqueness_of_ne_zero`: characterization and uniqueness of
  solutions to the finite-volume KS hierarchy.
- `ksOperator`, `ksPicard`, `ksPicardCoeff`, `ksPicard_eq_sum_coeff`,
  `ksPicard_selector_independent`, `isKSSolution_of_tendsto_ksPicard`: the KS fixed-point operator,
  Picard iteration, explicit selector-independent representation, and passage to the full KS
  hierarchy upon pointwise convergence.
- `ksMajorantOperator`, `jansen_kolesnikov_domination`,
  `ks_solution_of_jansen_kolesnikov_domination`: majorant operator $\widetilde{K}_\Lambda$ and
  convergence under monotone domination.
- `ksAnsatz`, `ksMajorantOperator_ksAnsatz_le`: multiplicative ansatz function and reduction of
  $\widetilde{K}_\Lambda \xi \le \xi$ to a single-site
  weighted kernel bound.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 6.1 (lines 820–880): `ksKernel`, `condBoltzmannFactor_singleton_eq_sum_ksKernel`,
    `pinnedPartitionFunction_insert_ks`,
    `correlation_ks_hierarchy`, `IsKSSolution`, `ks_uniqueness`,
    `ks_uniqueness_of_ne_zero`.
  - Section 6.2 (lines 881–928): `ksOperator`, `ksPicard`, `ksPicardCoeff`,
    `ksPicard_eq_sum_coeff`, `ksPicard_selector_independent`, `isKSSolution_of_tendsto_ksPicard`.
  - Section 6.3 (lines 929–984): `ksMajorantOperator`, `jansen_kolesnikov_domination`,
    `ks_solution_of_jansen_kolesnikov_domination`,
    `ksAnsatz`, `ksMajorantOperator_ksAnsatz_le`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Combinatorial powerset-sum helpers -/

section CombinatorialHelpers

variable {𝕏 : Type*}

/-- Alternating sum $\sum_{S \subseteq A} (-1)^{|S|} = \mathbf{1}_{A = \varnothing}$ over the
powerset of a finite set `A`. -/
private lemma sum_powerset_neg_one_pow [DecidableEq 𝕏] (A : Finset 𝕏) :
    ∑ S ∈ A.powerset, (-1 : ℂ) ^ #S = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ S ∈ s.powerset.image (insert a), (-1 : ℂ) ^ #S =
            -∑ S ∈ s.powerset, (-1 : ℂ) ^ #S := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem haS, pow_succ, mul_neg_one]
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T ↦ T.erase a) hEq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [himg, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      rcases Finset.mem_image.mp hT₂ with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a S))

/-- Complementary alternating sum $\sum_{S \subseteq A} (-1)^{|A \setminus S|} =
\mathbf{1}_{A = \varnothing}$. -/
private lemma sum_powerset_neg_one_pow_sdiff [DecidableEq 𝕏] (A : Finset 𝕏) :
    ∑ S ∈ A.powerset, (-1 : ℂ) ^ #(A \ S) = if A = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow A]
  refine Finset.sum_bij (fun S _ ↦ A \ S) ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h₁ := Finset.mem_powerset.mp hS₁
    have h₂ := Finset.mem_powerset.mp hS₂
    calc S₁ = A \ (A \ S₁) := (Finset.sdiff_sdiff_eq_self h₁).symm
      _ = A \ (A \ S₂) := by rw [hEq]
      _ = S₂ := Finset.sdiff_sdiff_eq_self h₂
  · intro T hT
    refine ⟨A \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro _ _
    rfl

/-- Bijection for nested powerset sums: summing `g N K` over `K ⊆ N ⊆ A` equals summing
`g (K ∪ L) K` over `K ⊆ A` and `L ⊆ A \ K`. -/
private lemma sum_powerset_sum_powerset [DecidableEq 𝕏] (A : Finset 𝕏)
    (g : Finset 𝕏 → Finset 𝕏 → ℂ) :
    ∑ N ∈ A.powerset, ∑ K ∈ N.powerset, g N K =
      ∑ K ∈ A.powerset, ∑ L ∈ (A \ K).powerset, g (K ∪ L) K := by
  rw [Finset.sum_sigma' (s := A.powerset) (t := fun N ↦ N.powerset) (f := g),
    Finset.sum_sigma' (s := A.powerset) (t := fun K ↦ (A \ K).powerset)
      (f := fun K L ↦ g (K ∪ L) K)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨N, K⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩
  · rintro ⟨N₁, K₁⟩ hp₁ ⟨N₂, K₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at hEq
    obtain ⟨hK, hdiff⟩ := hEq
    subst hK
    have hN : N₁ = N₂ := by
      calc N₁ = K₁ ∪ (N₁ \ K₁) := (Finset.union_sdiff_of_subset hp₁.2).symm
        _ = K₁ ∪ (N₂ \ K₁) := by rw [hdiff]
        _ = N₂ := Finset.union_sdiff_of_subset hp₂.2
    subst hN
    rfl
  · rintro ⟨K, L⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    have hLsub : L ⊆ A := hq.2.trans Finset.sdiff_subset
    have hdisj : Disjoint K L :=
      (Finset.disjoint_of_subset_left hq.2 Finset.sdiff_disjoint).symm
    refine ⟨⟨K ∪ L, K⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 hLsub, Finset.subset_union_left⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Finset.union_sdiff_cancel_left hdisj
  · rintro ⟨N, K⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    rw [Finset.union_sdiff_of_subset hp.2]

/-- Pointwise convergence of a finite sum of complex-valued sequences. -/
private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end CombinatorialHelpers

/-! ### Section 6.1: The Kirkwood--Salsburg hierarchy -/

section KSHierarchy

variable {𝕏 : Type*}

/-- Kirkwood--Salsburg kernel
$$\gamma(s, N \mid B) := \sum_{M \subseteq N} (-1)^{|N \setminus M|}\,
\kappa(\{s\} \mid B \cup M).$$ -/
noncomputable def ksKernel [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (s : 𝕏) (N B : Finset 𝕏) : ℂ :=
  ∑ M ∈ N.powerset, (-1 : ℂ) ^ #(N \ M) * condBoltzmannFactor W (B ∪ M) {s}

/-- Definitional unfolding of `ksKernel`. -/
lemma ksKernel_def [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (s : 𝕏) (N B : Finset 𝕏) :
    ksKernel W s N B =
      ∑ M ∈ N.powerset, (-1 : ℂ) ^ #(N \ M) * condBoltzmannFactor W (B ∪ M) {s} := by
  rfl

/-- At `N = ∅`, $\gamma(s, \varnothing \mid B) = \kappa(\{s\} \mid B)$. -/
@[simp]
theorem ksKernel_empty [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (s : 𝕏) (B : Finset 𝕏) :
    ksKernel W s ∅ B = condBoltzmannFactor W B {s} := by
  simp [ksKernel_def]

/-- Boundary conditioning of the KS kernel: when `N` and `B` are disjoint,
$\gamma_W(s, N \mid B) = \gamma_{W(\cdot \mid B)}(s, N \mid \varnothing)$. -/
theorem ksKernel_eq_condInteraction [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) (s : 𝕏)
    {N B : Finset 𝕏} (hNB : Disjoint N B) :
    ksKernel W s N B = ksKernel (condInteraction W B) s N ∅ := by
  rw [ksKernel_def, ksKernel_def]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hBM : Disjoint B M :=
    (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hM) hNB).symm
  rw [Finset.empty_union, condBoltzmannFactor_condInteraction W hBM]

/-- **Möbius inversion for the KS kernel**: for all
$s \in \mathbb{X}$ and $M, B \Subset \mathbb{X}$,
$$\kappa(\{s\} \mid B \cup M) = \sum_{N \subseteq M} \gamma(s, N \mid B).$$ -/
theorem condBoltzmannFactor_singleton_eq_sum_ksKernel [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ)
    (s : 𝕏) (M B : Finset 𝕏) :
    condBoltzmannFactor W (B ∪ M) {s} = ∑ N ∈ M.powerset, ksKernel W s N B := by
  symm
  calc ∑ N ∈ M.powerset, ksKernel W s N B
      = ∑ N ∈ M.powerset, ∑ K ∈ N.powerset,
          (-1 : ℂ) ^ #(N \ K) * condBoltzmannFactor W (B ∪ K) {s} := by
            refine Finset.sum_congr rfl fun N _ ↦ ksKernel_def W s N B
    _ = ∑ K ∈ M.powerset, ∑ L ∈ (M \ K).powerset,
          (-1 : ℂ) ^ #((K ∪ L) \ K) * condBoltzmannFactor W (B ∪ K) {s} :=
            sum_powerset_sum_powerset M fun N K ↦
              (-1 : ℂ) ^ #(N \ K) * condBoltzmannFactor W (B ∪ K) {s}
    _ = ∑ K ∈ M.powerset,
          (∑ L ∈ (M \ K).powerset, (-1 : ℂ) ^ #L) * condBoltzmannFactor W (B ∪ K) {s} := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            have hdisj : Disjoint K L :=
              (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hL)
                Finset.sdiff_disjoint).symm
            rw [Finset.union_sdiff_cancel_left hdisj]
    _ = ∑ K ∈ M.powerset,
          (if K = M then (1 : ℂ) else 0) * condBoltzmannFactor W (B ∪ K) {s} := by
            refine Finset.sum_congr rfl fun K hK ↦ ?_
            rw [sum_powerset_neg_one_pow]
            have hKM : K ⊆ M := Finset.mem_powerset.mp hK
            have hiff : M \ K = ∅ ↔ K = M := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              exact ⟨fun h ↦ Finset.Subset.antisymm hKM h, fun h ↦ h ▸ subset_rfl⟩
            simp [hiff]
    _ = condBoltzmannFactor W (B ∪ M) {s} := by
            simp

/-- Core double-sum identity applying the KS kernel sum to any powerset-sum representation
$f \mapsto \sum_{L \subseteq \Lambda \setminus (\cdot)} f(\cdot \cup L)$. -/
private lemma sum_ksKernel_mul_powerset_sum [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (s : 𝕏) (T : Finset 𝕏) (f : Finset 𝕏 → ℂ) :
    ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T *
        (∑ L ∈ (Λ \ (T ∪ N)).powerset, f (T ∪ N ∪ L)) =
      ∑ Y ∈ (Λ \ insert s T).powerset,
        z s * condBoltzmannFactor W (T ∪ Y) {s} * f (T ∪ Y) := by
  have h1 :
      ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T *
          (∑ L ∈ (Λ \ (T ∪ N)).powerset, f (T ∪ N ∪ L)) =
        ∑ N ∈ (Λ \ T).powerset, ∑ L ∈ ((Λ \ T) \ N).powerset,
          z s * ksKernel W s N T * f (T ∪ (N ∪ L)) := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    have hsdiff : Λ \ (T ∪ N) = (Λ \ T) \ N := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      tauto
    rw [hsdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.union_assoc]
  rw [h1, ← sum_powerset_sum_powerset (Λ \ T) (fun M N ↦ z s * ksKernel W s N T * f (T ∪ M))]
  have h2 :
      ∑ M ∈ (Λ \ T).powerset, ∑ N ∈ M.powerset, z s * ksKernel W s N T * f (T ∪ M) =
        ∑ M ∈ (Λ \ T).powerset, z s * condBoltzmannFactor W (T ∪ M) {s} * f (T ∪ M) := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [condBoltzmannFactor_singleton_eq_sum_ksKernel, Finset.mul_sum, Finset.sum_mul]
  rw [h2]
  symm
  have hsub : (Λ \ insert s T).powerset ⊆ (Λ \ T).powerset := by
    refine Finset.powerset_mono.mpr ?_
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  refine Finset.sum_subset hsub fun M hM hMnot ↦ ?_
  have hMsub : M ⊆ Λ \ T := Finset.mem_powerset.mp hM
  have hsM : s ∈ M := by
    by_contra hsnot
    apply hMnot
    rw [Finset.mem_powerset]
    intro x hx
    have hxLT := Finset.mem_sdiff.mp (hMsub hx)
    refine Finset.mem_sdiff.mpr ⟨hxLT.1, ?_⟩
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hEq ↦ hsnot (hEq ▸ hx), hxLT.2⟩
  have hnd : ¬ Disjoint ({s} : Finset 𝕏) (T ∪ M) := by
    rw [Finset.not_disjoint_iff]
    exact ⟨s, Finset.mem_singleton_self s, Finset.mem_union_right T hsM⟩
  rw [condBoltzmannFactor_eq_zero_of_not_disjoint W hnd, mul_zero, zero_mul]

/-- **Kirkwood--Salsburg identity for pinned partition functions**: for every finite volume
$\Lambda \Subset \mathbb{X}$, site $s \in \mathbb{X}$, and $T \Subset \mathbb{X} \setminus \{s\}$,
$$Z(\{s\} \cup T, \Lambda) = \sum_{N \subseteq \Lambda \setminus T}
z(s)\,\gamma(s, N \mid T)\,Z(T \cup N, \Lambda).$$ -/
theorem pinnedPartitionFunction_insert_ks [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {s : 𝕏} {T : Finset 𝕏} (hsT : s ∉ T) :
    pinnedPartitionFunction z W (insert s T) Λ ∅ =
      ∑ N ∈ (Λ \ T).powerset,
        z s * ksKernel W s N T * pinnedPartitionFunction z W (T ∪ N) Λ ∅ := by
  symm
  have hRHS :
      ∑ N ∈ (Λ \ T).powerset,
          z s * ksKernel W s N T * pinnedPartitionFunction z W (T ∪ N) Λ ∅ =
        ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T *
          ∑ L ∈ (Λ \ (T ∪ N)).powerset,
            monomialWeight z (T ∪ N ∪ L) * boltzmannFactor W (T ∪ N ∪ L) := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [pinnedPartitionFunction_def]
    congr 1
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [condBoltzmannFactor_empty_boundary]
  rw [hRHS,
    sum_ksKernel_mul_powerset_sum z W Λ s T
      (fun A ↦ monomialWeight z A * boltzmannFactor W A),
    pinnedPartitionFunction_def]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hYsub : Y ⊆ Λ \ insert s T := Finset.mem_powerset.mp hY
  have hsY : s ∉ Y := fun hs ↦ (Finset.mem_sdiff.mp (hYsub hs)).2 (Finset.mem_insert_self s T)
  have hsTY : s ∉ T ∪ Y := by
    simp [hsT, hsY]
  have hdisj : Disjoint ({s} : Finset 𝕏) (T ∪ Y) := Finset.disjoint_singleton_left.mpr hsTY
  rw [condBoltzmannFactor_empty_boundary, Finset.insert_union, monomialWeight_insert z hsTY,
    ← Finset.singleton_union, boltzmannFactor_union W hdisj]
  ring

/-- **Finite-volume Kirkwood--Salsburg hierarchy for correlations**: when $Z(\Lambda) \neq 0$,
for every $s \in \mathbb{X}$ and
$T \Subset \mathbb{X} \setminus \{s\}$,
$$R(\{s\} \cup T, \Lambda) = \sum_{N \subseteq \Lambda \setminus T}
z(s)\,\gamma(s, N \mid T)\,R(T \cup N, \Lambda).$$ -/
theorem correlation_ks_hierarchy [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {Λ : Finset 𝕏} (hZ : partitionFunction z W Λ ≠ 0) {s : 𝕏} {T : Finset 𝕏} (hsT : s ∉ T) :
    correlation z W (insert s T) Λ ∅ =
      ∑ N ∈ (Λ \ T).powerset,
        z s * ksKernel W s N T * correlation z W (T ∪ N) Λ ∅ := by
  rw [correlation_def, condPartitionFunction_empty_boundary, div_eq_iff hZ,
    pinnedPartitionFunction_insert_ks z W Λ hsT, Finset.sum_mul]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [correlation_def, condPartitionFunction_empty_boundary, mul_assoc (z s * ksKernel W s N T),
    div_mul_cancel₀ _ hZ]

/-- Predicate expressing that $\rho : \mathbf{F} \to \mathbb{C}$ solves the full finite-volume
Kirkwood--Salsburg hierarchy over $\Lambda$. -/
def IsKSSolution [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (ρ : Finset 𝕏 → ℂ) : Prop :=
  ∀ (s : 𝕏) (T : Finset 𝕏), s ∉ T →
    ρ (insert s T) = ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ρ (T ∪ N)

/-- Definitional characterization of `IsKSSolution`. -/
lemma isKSSolution_def [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (ρ : Finset 𝕏 → ℂ) :
    IsKSSolution z W Λ ρ ↔
      ∀ (s : 𝕏) (T : Finset 𝕏), s ∉ T →
        ρ (insert s T) = ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ρ (T ∪ N) := by
  rfl

/-- Whenever $Z(\Lambda) \neq 0$, the correlation function $X \mapsto R(X, \Lambda)$ solves the
Kirkwood--Salsburg hierarchy. -/
theorem correlation_isKSSolution [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {Λ : Finset 𝕏} (hZ : partitionFunction z W Λ ≠ 0) :
    IsKSSolution z W Λ (fun X ↦ correlation z W X Λ ∅) :=
  fun _ _ hsT ↦ correlation_ks_hierarchy z W hZ hsT

/-- **Uniqueness of finite-volume KS solutions** (`\label{prop:KS-uniqueness}`, first part):
every solution $\rho$ of the full finite-volume KS hierarchy over $\Lambda$ is a scalar multiple
of the pinned partition function $X \mapsto Z(X, \Lambda)$, with scalar factor
$\mu(\varnothing) = \sum_{Y \subseteq \Lambda} (-1)^{|Y|} \rho(Y)$. -/
theorem ks_uniqueness [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    {ρ : Finset 𝕏 → ℂ} (hρ : IsKSSolution z W Λ ρ) :
    ∃ c : ℂ, ∀ X : Finset 𝕏, ρ X = pinnedPartitionFunction z W X Λ ∅ * c := by
  let μ : Finset 𝕏 → ℂ := fun X ↦ ∑ Y ∈ (Λ \ X).powerset, (-1 : ℂ) ^ #Y * ρ (X ∪ Y)
  have hIE : ∀ X : Finset 𝕏, ∑ Y ∈ (Λ \ X).powerset, μ (X ∪ Y) = ρ X := by
    intro X
    have h1 :
        ∑ Y ∈ (Λ \ X).powerset, μ (X ∪ Y) =
          ∑ Y ∈ (Λ \ X).powerset, ∑ Z ∈ ((Λ \ X) \ Y).powerset,
            (-1 : ℂ) ^ #((Y ∪ Z) \ Y) * ρ (X ∪ (Y ∪ Z)) := by
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hsdiff : Λ \ (X ∪ Y) = (Λ \ X) \ Y := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      dsimp only [μ]
      rw [hsdiff]
      refine Finset.sum_congr rfl fun Z hZ ↦ ?_
      have hdisj : Disjoint Y Z :=
        (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hZ) Finset.sdiff_disjoint).symm
      rw [Finset.union_sdiff_cancel_left hdisj, Finset.union_assoc]
    rw [h1, ← sum_powerset_sum_powerset (Λ \ X) (fun M Y ↦ (-1 : ℂ) ^ #(M \ Y) * ρ (X ∪ M))]
    have h2 :
        ∑ M ∈ (Λ \ X).powerset, ∑ Y ∈ M.powerset, (-1 : ℂ) ^ #(M \ Y) * ρ (X ∪ M) =
          ∑ M ∈ (Λ \ X).powerset, (if M = ∅ then (1 : ℂ) else 0) * ρ (X ∪ M) := by
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_mul, sum_powerset_neg_one_pow_sdiff]
    rw [h2]
    simp
  have hgnz_sum : ∀ (s : 𝕏) (T : Finset 𝕏), s ∉ T →
      ∑ Y ∈ (Λ \ insert s T).powerset, μ (insert s (T ∪ Y)) =
        ∑ Y ∈ (Λ \ insert s T).powerset, z s * condBoltzmannFactor W (T ∪ Y) {s} * μ (T ∪ Y) := by
    intro s T hsT
    have hL :
        ∑ Y ∈ (Λ \ insert s T).powerset, μ (insert s (T ∪ Y)) = ρ (insert s T) := by
      rw [← hIE (insert s T)]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      rw [Finset.insert_union]
    rw [hL, hρ s T hsT]
    have hR :
        ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ρ (T ∪ N) =
          ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T *
            ∑ L ∈ (Λ \ (T ∪ N)).powerset, μ (T ∪ N ∪ L) := by
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [← hIE (T ∪ N)]
    rw [hR, sum_ksKernel_mul_powerset_sum]
  have hgnz : ∀ (s : 𝕏) (T : Finset 𝕏), s ∉ T →
      μ (insert s T) = z s * condBoltzmannFactor W T {s} * μ T := by
    intro s
    suffices h : ∀ (n : ℕ) (T : Finset 𝕏), s ∉ T → #(Λ \ insert s T) = n →
        μ (insert s T) = z s * condBoltzmannFactor W T {s} * μ T from
      fun T hsT ↦ h #(Λ \ insert s T) T hsT rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hsT hcard
      have hsum := hgnz_sum s T hsT
      have h0mem : (∅ : Finset 𝕏) ∈ (Λ \ insert s T).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem] at hsum
      have herase :
          ∑ Y ∈ (Λ \ insert s T).powerset.erase ∅, μ (insert s (T ∪ Y)) =
            ∑ Y ∈ (Λ \ insert s T).powerset.erase ∅,
              z s * condBoltzmannFactor W (T ∪ Y) {s} * μ (T ∪ Y) := by
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        have hYne : Y ≠ ∅ := Finset.ne_of_mem_erase hY
        have hYsub : Y ⊆ Λ \ insert s T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hY)
        have hsY : s ∉ Y := fun hs ↦
          (Finset.mem_sdiff.mp (hYsub hs)).2 (Finset.mem_insert_self s T)
        have hsTY : s ∉ T ∪ Y := by simp [hsT, hsY]
        have hlt : #(Λ \ insert s (T ∪ Y)) < n := by
          rw [← hcard]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or] at hx ⊢
            exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
          · intro hEq
            obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hYne
            have hy1 : y ∈ Λ \ insert s T := hYsub hy
            rw [← hEq] at hy1
            exact (Finset.mem_sdiff.mp hy1).2
              (Finset.mem_insert_of_mem (Finset.mem_union_right T hy))
        exact ih #(Λ \ insert s (T ∪ Y)) hlt (T ∪ Y) hsTY rfl
      rw [herase] at hsum
      have h0 := add_right_cancel hsum
      simpa using h0
  have hμ : ∀ X : Finset 𝕏, μ X = monomialWeight z X * boltzmannFactor W X * μ ∅ := by
    intro X
    induction X using Finset.induction with
    | empty => simp
    | @insert s T hsT ih =>
      rw [hgnz s T hsT, ih, monomialWeight_insert z hsT, ← Finset.singleton_union,
        boltzmannFactor_union W (Finset.disjoint_singleton_left.mpr hsT)]
      ring
  refine ⟨μ ∅, fun X ↦ ?_⟩
  rw [← hIE X, pinnedPartitionFunction_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [condBoltzmannFactor_empty_boundary, hμ (X ∪ Y)]

/-- **Uniqueness of normalized finite-volume KS solutions** (`\label{prop:KS-uniqueness}`, second
part): if $\rho$ solves the full finite-volume KS hierarchy over $\Lambda$ and $\rho(\varnothing)
\neq 0$, then $Z(\Lambda) \neq 0$ and $R(X, \Lambda) = \rho(X) / \rho(\varnothing)$ for every
$X \Subset \mathbb{X}$. -/
theorem ks_uniqueness_of_ne_zero [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    {ρ : Finset 𝕏 → ℂ} (hρ : IsKSSolution z W Λ ρ) (hρ0 : ρ ∅ ≠ 0) :
    partitionFunction z W Λ ≠ 0 ∧ ∀ X : Finset 𝕏, correlation z W X Λ ∅ = ρ X / ρ ∅ := by
  obtain ⟨c, hc⟩ := ks_uniqueness z W Λ hρ
  have h0 : ρ ∅ = partitionFunction z W Λ * c := by
    simpa using hc ∅
  have hZ : partitionFunction z W Λ ≠ 0 := by
    intro hZ0
    apply hρ0
    rw [h0, hZ0, zero_mul]
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hρ0
    rw [h0, hc0, mul_zero]
  refine ⟨hZ, fun X ↦ ?_⟩
  rw [correlation_def, condPartitionFunction_empty_boundary, hc X, h0, mul_div_mul_right _ _ hc0]

end KSHierarchy

/-! ### Section 6.2: Fixed point problem and Picard iteration -/

section KSPicard

variable {𝕏 : Type*}

/-- Finite-volume Kirkwood--Salsburg operator $K_\Lambda$ associated with a selector `sel`:
fixes the value at $\varnothing$ and applies the KS kernel step at `s = sel X hX` on nonempty
configurations $X$. -/
noncomputable def ksOperator [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ : Finset 𝕏 → ℂ) (X : Finset 𝕏) : ℂ :=
  if hX : X.Nonempty then
    let s := sel X hX
    let X' := X.erase s
    ∑ N ∈ (Λ \ X').powerset, z s * ksKernel W s N X' * ρ (X' ∪ N)
  else
    ρ ∅

/-- Definitional unfolding of `ksOperator`. -/
lemma ksOperator_def [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    ksOperator z W Λ sel ρ X =
      if hX : X.Nonempty then
        let s := sel X hX
        let X' := X.erase s
        ∑ N ∈ (Λ \ X').powerset, z s * ksKernel W s N X' * ρ (X' ∪ N)
      else
        ρ ∅ := by
  rfl

/-- Evaluation of `ksOperator` on the empty configuration: $(K_\Lambda \rho)(\varnothing) =
\rho(\varnothing)$. -/
@[simp]
theorem ksOperator_empty [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ : Finset 𝕏 → ℂ) :
    ksOperator z W Λ sel ρ ∅ = ρ ∅ := by
  simp [ksOperator_def]

/-- Evaluation of `ksOperator` on a nonempty configuration `X`. -/
theorem ksOperator_of_nonempty [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ : Finset 𝕏 → ℂ) {X : Finset 𝕏} (hX : X.Nonempty) :
    ksOperator z W Λ sel ρ X =
      ∑ N ∈ (Λ \ X.erase (sel X hX)).powerset,
        z (sel X hX) * ksKernel W (sel X hX) N (X.erase (sel X hX)) *
          ρ (X.erase (sel X hX) ∪ N) := by
  simp [ksOperator_def, hX]

/-- Additivity of `ksOperator` in its functional argument. -/
theorem ksOperator_add [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ₁ ρ₂ : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    ksOperator z W Λ sel (fun Y ↦ ρ₁ Y + ρ₂ Y) X =
      ksOperator z W Λ sel ρ₁ X + ksOperator z W Λ sel ρ₂ X := by
  by_cases hX : X.Nonempty
  · simp only [ksOperator_of_nonempty _ _ _ _ _ hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- `ksOperator` preserves pointwise differences. -/
theorem ksOperator_sub [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ρ₁ ρ₂ : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    ksOperator z W Λ sel (fun Y ↦ ρ₁ Y - ρ₂ Y) X =
      ksOperator z W Λ sel ρ₁ X - ksOperator z W Λ sel ρ₂ X := by
  by_cases hX : X.Nonempty
  · simp only [ksOperator_of_nonempty _ _ _ _ _ hX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- Every solution of the full KS hierarchy is a fixed point of `ksOperator` for every selector. -/
theorem ksOperator_eq_of_isKSSolution [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X)
    {ρ : Finset 𝕏 → ℂ} (hρ : IsKSSolution z W Λ ρ) (X : Finset 𝕏) :
    ksOperator z W Λ sel ρ X = ρ X := by
  by_cases hX : X.Nonempty
  · rw [ksOperator_of_nonempty _ _ _ _ _ hX]
    have hEq := hρ (sel X hX) (X.erase (sel X hX)) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase (hsel X hX)] at hEq
    exact hEq.symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- Picard iteration for the Kirkwood--Salsburg operator starting at
$\rho_0 = \mathbf{1}_{\{\varnothing\}}$, with $\rho_{n+1} = K_\Lambda \rho_n$. -/
noncomputable def ksPicard [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) : ℕ → Finset 𝕏 → ℂ
  | 0, X => if X = ∅ then 1 else 0
  | n + 1, X => ksOperator z W Λ sel (ksPicard z W Λ sel n) X

/-- Initial Picard iterate $\rho_0 = \mathbf{1}_{\{\varnothing\}}$. -/
@[simp]
theorem ksPicard_zero [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (X : Finset 𝕏) :
    ksPicard z W Λ sel 0 X = if X = ∅ then 1 else 0 := by
  rfl

/-- Step recurrence $\rho_{n+1} = K_\Lambda \rho_n$ for the Picard iteration. -/
@[simp]
theorem ksPicard_succ [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (n : ℕ) (X : Finset 𝕏) :
    ksPicard z W Λ sel (n + 1) X = ksOperator z W Λ sel (ksPicard z W Λ sel n) X := by
  rfl

/-- Every Picard iterate satisfies $\rho_n(\varnothing) = 1$. -/
@[simp]
theorem ksPicard_empty [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (n : ℕ) :
    ksPicard z W Λ sel n ∅ = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Selector-independent coefficient sequence $m_n : \mathbb{N}_0 \to \mathbb{C}$ representing the
Picard iterates in the proof of `\label{lem:picard-existence-independence-finite}`. -/
noncomputable def ksPicardCoeff [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 =>
    1 - ∑ X ∈ Λ.powerset.erase ∅,
      ksPicardCoeff z W Λ n (#X - 1) * (monomialWeight z X * boltzmannFactor W X)
  | n + 1, k + 1 => ksPicardCoeff z W Λ n k

/-- Vanishing of `ksPicardCoeff` above the iteration index: $m_n(k) = 0$ for all $k > n$. -/
theorem ksPicardCoeff_eq_zero_of_lt [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {n k : ℕ} (h : n < k) :
    ksPicardCoeff z W Λ n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact (Nat.lt_irrefl 0 h).elim
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ k => exact ih (Nat.lt_of_succ_lt_succ h)

/-- Explicit selector-independent powerset-sum representation of the Picard iterates:
$$\rho_n(X) = \sum_{Y \subseteq \Lambda \setminus X} m_n(|X \cup Y|)\,z^{X \cup Y}\,
\kappa(X \cup Y).$$ -/
theorem ksPicard_eq_sum_coeff [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X) (n : ℕ) (X : Finset 𝕏) :
    ksPicard z W Λ sel n X =
      ∑ Y ∈ (Λ \ X).powerset,
        ksPicardCoeff z W Λ n #(X ∪ Y) *
          (monomialWeight z (X ∪ Y) * boltzmannFactor W (X ∪ Y)) := by
  induction n generalizing X with
  | zero =>
    by_cases hX : X = ∅
    · subst hX
      simp only [ksPicard_zero, ↓reduceIte, Finset.sdiff_empty, Finset.empty_union]
      have h0mem : (∅ : Finset 𝕏) ∈ Λ.powerset := Finset.empty_mem_powerset Λ
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hrest :
          ∑ Y ∈ Λ.powerset.erase ∅,
              ksPicardCoeff z W Λ 0 #Y * (monomialWeight z Y * boltzmannFactor W Y) = 0 := by
        refine Finset.sum_eq_zero fun Y hY ↦ ?_
        have hpos : 0 < #Y := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hY))
        rw [ksPicardCoeff_eq_zero_of_lt z W Λ hpos, zero_mul]
      rw [hrest, add_zero]
      simp [ksPicardCoeff]
    · simp only [ksPicard_zero, hX, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      have hpos : 0 < #(X ∪ Y) :=
        Finset.card_pos.mpr
          ((Finset.nonempty_iff_ne_empty.mpr hX).mono Finset.subset_union_left)
      rw [ksPicardCoeff_eq_zero_of_lt z W Λ hpos, zero_mul]
  | succ n ih =>
    by_cases hX : X.Nonempty
    · let s := sel X hX
      let X' := X.erase s
      have hsX : s ∈ X := hsel X hX
      have hsX' : s ∉ X' := Finset.notMem_erase s X
      have hinsert : insert s X' = X := Finset.insert_erase hsX
      rw [ksPicard_succ, ksOperator_of_nonempty _ _ _ _ _ hX]
      have h1 :
          ∑ N ∈ (Λ \ X').powerset, z s * ksKernel W s N X' * ksPicard z W Λ sel n (X' ∪ N) =
            ∑ N ∈ (Λ \ X').powerset, z s * ksKernel W s N X' *
              ∑ L ∈ (Λ \ (X' ∪ N)).powerset,
                ksPicardCoeff z W Λ n #(X' ∪ N ∪ L) *
                  (monomialWeight z (X' ∪ N ∪ L) * boltzmannFactor W (X' ∪ N ∪ L)) := by
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        rw [ih (X' ∪ N)]
      rw [h1,
        sum_ksKernel_mul_powerset_sum z W Λ s X'
          (fun A ↦ ksPicardCoeff z W Λ n #A * (monomialWeight z A * boltzmannFactor W A)),
        hinsert]
      refine Finset.sum_congr rfl fun Y hY ↦ ?_
      have hYsub : Y ⊆ Λ \ X := Finset.mem_powerset.mp hY
      have hsY : s ∉ Y := fun hs ↦ (Finset.mem_sdiff.mp (hYsub hs)).2 hsX
      have hsX'Y : s ∉ X' ∪ Y := by simp [hsX', hsY]
      have hXY : insert s (X' ∪ Y) = X ∪ Y := by
        rw [← Finset.insert_union, hinsert]
      have hcard : #(X ∪ Y) = #(X' ∪ Y) + 1 := by
        rw [← hXY, Finset.card_insert_of_notMem hsX'Y]
      have hcoeff : ksPicardCoeff z W Λ (n + 1) #(X ∪ Y) = ksPicardCoeff z W Λ n #(X' ∪ Y) := by
        rw [hcard]
        rfl
      have hdisj : Disjoint ({s} : Finset 𝕏) (X' ∪ Y) := Finset.disjoint_singleton_left.mpr hsX'Y
      rw [hcoeff, ← hXY, monomialWeight_insert z hsX'Y, ← Finset.singleton_union,
        boltzmannFactor_union W hdisj]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
      rw [ksPicard_empty]
      simp only [Finset.sdiff_empty, Finset.empty_union]
      have h0mem : (∅ : Finset 𝕏) ∈ Λ.powerset := Finset.empty_mem_powerset Λ
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hsum :
          ∑ Y ∈ Λ.powerset.erase ∅,
              ksPicardCoeff z W Λ (n + 1) #Y * (monomialWeight z Y * boltzmannFactor W Y) =
            ∑ Y ∈ Λ.powerset.erase ∅,
              ksPicardCoeff z W Λ n (#Y - 1) * (monomialWeight z Y * boltzmannFactor W Y) := by
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        have hpos : 0 < #Y := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hY))
        have hcard : #Y = (#Y - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_lhs => rw [hcard]
        rfl
      rw [hsum]
      simp [ksPicardCoeff]

/-- Support bound on Picard iterates: $\rho_n(X) = 0$ whenever $|X| > n$. -/
theorem ksPicard_eq_zero_of_lt_card [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X)
    {n : ℕ} {X : Finset 𝕏} (h : n < #X) :
    ksPicard z W Λ sel n X = 0 := by
  rw [ksPicard_eq_sum_coeff z W Λ hsel n X]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  have hlt : n < #(X ∪ Y) := h.trans_le (Finset.card_le_card Finset.subset_union_left)
  rw [ksPicardCoeff_eq_zero_of_lt z W Λ hlt, zero_mul]

/-- **Selector independence of the Picard iteration**: the Picard sequence
$(\rho_n)_{n \in \mathbb{N}_0}$ does not depend on the choice of selector `sel`. -/
theorem ksPicard_selector_independent [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel₁ sel₂ : ∀ X : Finset 𝕏, X.Nonempty → 𝕏}
    (hsel₁ : ∀ X hX, sel₁ X hX ∈ X) (hsel₂ : ∀ X hX, sel₂ X hX ∈ X)
    (n : ℕ) (X : Finset 𝕏) :
    ksPicard z W Λ sel₁ n X = ksPicard z W Λ sel₂ n X := by
  rw [ksPicard_eq_sum_coeff z W Λ hsel₁ n X, ksPicard_eq_sum_coeff z W Λ hsel₂ n X]

/-- Applying any selector's KS operator to the $n$-th Picard iterate produces the $(n + 1)$-st
Picard iterate. -/
theorem ksPicard_eq_ksOperator_of_any_selector [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel₁ sel₂ : ∀ X : Finset 𝕏, X.Nonempty → 𝕏}
    (hsel₁ : ∀ X hX, sel₁ X hX ∈ X) (hsel₂ : ∀ X hX, sel₂ X hX ∈ X)
    (n : ℕ) (X : Finset 𝕏) :
    ksPicard z W Λ sel₁ (n + 1) X = ksOperator z W Λ sel₂ (ksPicard z W Λ sel₁ n) X := by
  rw [ksPicard_selector_independent z W Λ hsel₁ hsel₂ (n + 1) X, ksPicard_succ]
  congr 1
  funext Y
  exact ksPicard_selector_independent z W Λ hsel₂ hsel₁ n Y

/-- Pointwise convergence of the Picard iteration implies that the limit solves the full
Kirkwood--Salsburg hierarchy with $\rho(\varnothing) = 1$, hence $Z(\Lambda) \neq 0$ and
$\rho(X) = R(X, \Lambda)$ for every $X \Subset \mathbb{X}$. -/
theorem isKSSolution_of_tendsto_ksPicard [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X)
    {ρ : Finset 𝕏 → ℂ}
    (htend : ∀ X : Finset 𝕏,
      Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n X) Filter.atTop (nhds (ρ X))) :
    IsKSSolution z W Λ ρ ∧ ρ ∅ = 1 ∧ partitionFunction z W Λ ≠ 0 ∧
      ∀ X : Finset 𝕏, ρ X = correlation z W X Λ ∅ := by
  have hKS : IsKSSolution z W Λ ρ := by
    intro s T hsT
    let sel' : ∀ X : Finset 𝕏, X.Nonempty → 𝕏 :=
      fun X hX ↦ if X = insert s T then s else sel X hX
    have hsel' : ∀ X hX, sel' X hX ∈ X := by
      intro X hX
      dsimp only [sel']
      split_ifs with hEq
      · rw [hEq]
        exact Finset.mem_insert_self s T
      · exact hsel X hX
    have hstep : ∀ n : ℕ,
        ksPicard z W Λ sel (n + 1) (insert s T) =
          ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ksPicard z W Λ sel n (T ∪ N) := by
      intro n
      rw [ksPicard_eq_ksOperator_of_any_selector z W Λ hsel hsel' n (insert s T),
        ksOperator_of_nonempty _ _ _ _ _ (Finset.insert_nonempty s T)]
      have hsel_eq : sel' (insert s T) (Finset.insert_nonempty s T) = s := by
        simp [sel']
      simp only [hsel_eq, Finset.erase_insert hsT]
    have hL :
        Filter.Tendsto (fun n ↦ ksPicard z W Λ sel (n + 1) (insert s T))
          Filter.atTop (nhds (ρ (insert s T))) :=
      (htend (insert s T)).comp (Filter.tendsto_add_atTop_nat 1)
    have hR :
        Filter.Tendsto
          (fun n ↦ ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ksPicard z W Λ sel n (T ∪ N))
          Filter.atTop
          (nhds (∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ρ (T ∪ N))) :=
      tendsto_finset_sum_complex _ fun N _ ↦ (htend (T ∪ N)).const_mul (z s * ksKernel W s N T)
    have hL' :
        Filter.Tendsto
          (fun n ↦ ∑ N ∈ (Λ \ T).powerset, z s * ksKernel W s N T * ksPicard z W Λ sel n (T ∪ N))
          Filter.atTop (nhds (ρ (insert s T))) :=
      hL.congr hstep
    exact tendsto_nhds_unique hL' hR
  have hρ0 : ρ ∅ = 1 := by
    have hconst : Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n ∅) Filter.atTop (nhds (1 : ℂ)) := by
      simp
    exact tendsto_nhds_unique (htend ∅) hconst
  have huniq := ks_uniqueness_of_ne_zero z W Λ hKS (by rw [hρ0]; exact one_ne_zero)
  refine ⟨hKS, hρ0, huniq.1, fun X ↦ ?_⟩
  rw [huniq.2 X, hρ0, div_one]

end KSPicard

/-! ### Section 6.3: Monotone domination ansatz -/

section MonotoneDomination

variable {𝕏 : Type*}

/-- Non-negative majorant operator $\widetilde{K}_\Lambda$ associated with `ksOperator`:
$$(\widetilde{K}_\Lambda \xi)(X) = \sum_{N \subseteq \Lambda \setminus X_s'}
|z(s_X)|\,|\gamma(s_X, N \mid X_s')|\,\xi(X_s' \cup N)$$
for nonempty $X$, and $(\widetilde{K}_\Lambda \xi)(\varnothing) = \xi(\varnothing)$. -/
noncomputable def ksMajorantOperator [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏)
    (ξ : Finset 𝕏 → ℝ) (X : Finset 𝕏) : ℝ :=
  if hX : X.Nonempty then
    let s := sel X hX
    let X' := X.erase s
    ∑ N ∈ (Λ \ X').powerset, ‖z s‖ * ‖ksKernel W s N X'‖ * ξ (X' ∪ N)
  else
    ξ ∅

/-- Definitional unfolding of `ksMajorantOperator`. -/
lemma ksMajorantOperator_def [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ξ : Finset 𝕏 → ℝ) (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel ξ X =
      if hX : X.Nonempty then
        let s := sel X hX
        let X' := X.erase s
        ∑ N ∈ (Λ \ X').powerset, ‖z s‖ * ‖ksKernel W s N X'‖ * ξ (X' ∪ N)
      else
        ξ ∅ := by
  rfl

/-- Evaluation of `ksMajorantOperator` on the empty configuration. -/
@[simp]
theorem ksMajorantOperator_empty [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ξ : Finset 𝕏 → ℝ) :
    ksMajorantOperator z W Λ sel ξ ∅ = ξ ∅ := by
  simp [ksMajorantOperator_def]

/-- Evaluation of `ksMajorantOperator` on a nonempty configuration `X`. -/
theorem ksMajorantOperator_of_nonempty [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ξ : Finset 𝕏 → ℝ)
    {X : Finset 𝕏} (hX : X.Nonempty) :
    ksMajorantOperator z W Λ sel ξ X =
      ∑ N ∈ (Λ \ X.erase (sel X hX)).powerset,
        ‖z (sel X hX)‖ * ‖ksKernel W (sel X hX) N (X.erase (sel X hX))‖ *
          ξ (X.erase (sel X hX) ∪ N) := by
  simp [ksMajorantOperator_def, hX]

/-- Additivity of `ksMajorantOperator`. -/
theorem ksMajorantOperator_add [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (ξ₁ ξ₂ : Finset 𝕏 → ℝ) (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel (fun Y ↦ ξ₁ Y + ξ₂ Y) X =
      ksMajorantOperator z W Λ sel ξ₁ X + ksMajorantOperator z W Λ sel ξ₂ X := by
  by_cases hX : X.Nonempty
  · simp only [ksMajorantOperator_of_nonempty _ _ _ _ _ hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- `ksMajorantOperator` commutes with finite sums. -/
theorem ksMajorantOperator_sum [DecidableEq 𝕏] {ι : Type*} (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (I : Finset ι)
    (f : ι → Finset 𝕏 → ℝ) (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel (fun Y ↦ ∑ i ∈ I, f i Y) X =
      ∑ i ∈ I, ksMajorantOperator z W Λ sel (f i) X := by
  by_cases hX : X.Nonempty
  · simp only [ksMajorantOperator_of_nonempty _ _ _ _ _ hX]
    trans ∑ N ∈ (Λ \ X.erase (sel X hX)).powerset,
        ∑ i ∈ I, ‖z (sel X hX)‖ * ‖ksKernel W (sel X hX) N (X.erase (sel X hX))‖ *
          f i (X.erase (sel X hX) ∪ N)
    · refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [Finset.mul_sum]
    · exact Finset.sum_comm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- Monotonicity of `ksMajorantOperator` under pointwise order. -/
theorem ksMajorantOperator_mono [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (Λ : Finset 𝕏)
    (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) {ξ₁ ξ₂ : Finset 𝕏 → ℝ}
    (hle : ∀ Y : Finset 𝕏, ξ₁ Y ≤ ξ₂ Y) (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel ξ₁ X ≤ ksMajorantOperator z W Λ sel ξ₂ X := by
  by_cases hX : X.Nonempty
  · simp only [ksMajorantOperator_of_nonempty _ _ _ _ _ hX]
    refine Finset.sum_le_sum fun N _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hle _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simpa using hle ∅

/-- Pointwise triangle-inequality bound
$|(K_\Lambda \chi)(X)| \le (\widetilde{K}_\Lambda |\chi|)(X)$. -/
theorem norm_ksOperator_le_ksMajorantOperator [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) (χ : Finset 𝕏 → ℂ) (X : Finset 𝕏) :
    ‖ksOperator z W Λ sel χ X‖ ≤ ksMajorantOperator z W Λ sel (fun Y ↦ ‖χ Y‖) X := by
  by_cases hX : X.Nonempty
  · simp only [ksOperator_of_nonempty _ _ _ _ _ hX, ksMajorantOperator_of_nonempty _ _ _ _ _ hX]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [norm_mul, norm_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp

/-- **Monotone domination convergence theorem**:
if $\xi : \mathbf{F} \to \mathbb{R}_{\ge 0}$ satisfies $\xi(\varnothing) = 1$ and
$\widetilde{K}_\Lambda \xi \le \xi$, then the Picard iterates converge pointwise to a fixed point
$\rho = K_\Lambda \rho$ satisfying $\rho(\varnothing) = 1$ and $|\rho(X)| \le \xi(X)$ for all
$X \Subset \mathbb{X}$. -/
theorem jansen_kolesnikov_domination [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) (sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏) {ξ : Finset 𝕏 → ℝ}
    (hξ0 : ∀ X : Finset 𝕏, 0 ≤ ξ X) (hξ_emp : ξ ∅ = 1)
    (hdom : ∀ X : Finset 𝕏, ksMajorantOperator z W Λ sel ξ X ≤ ξ X) :
    ∃ ρ : Finset 𝕏 → ℂ,
      (∀ X : Finset 𝕏,
        Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n X) Filter.atTop (nhds (ρ X))) ∧
      (∀ X : Finset 𝕏, ksOperator z W Λ sel ρ X = ρ X) ∧
      ρ ∅ = 1 ∧
      (∀ X : Finset 𝕏, ‖ρ X‖ ≤ ξ X) := by
  let δ : ℕ → Finset 𝕏 → ℂ := fun k X ↦
    ksPicard z W Λ sel (k + 1) X - ksPicard z W Λ sel k X
  let ρTilde : ℕ → Finset 𝕏 → ℝ := fun n X ↦
    (if X = ∅ then (1 : ℝ) else 0) + ∑ k ∈ Finset.range n, ‖δ k X‖
  have htelescope : ∀ (n : ℕ) (X : Finset 𝕏),
      ksPicard z W Λ sel n X = ksPicard z W Λ sel 0 X + ∑ k ∈ Finset.range n, δ k X := by
    intro n X
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [δ]
      ring
  have hnorm_le : ∀ (n : ℕ) (X : Finset 𝕏), ‖ksPicard z W Λ sel n X‖ ≤ ρTilde n X := by
    intro n X
    rw [htelescope n X]
    refine (norm_add_le _ _).trans ?_
    have h0 : ‖ksPicard z W Λ sel 0 X‖ = if X = ∅ then (1 : ℝ) else 0 := by
      by_cases hX : X = ∅ <;> simp [hX]
    rw [h0]
    exact add_le_add_right (norm_sum_le _ _) _
  have hρTilde_empty : ∀ n : ℕ, ρTilde n ∅ = 1 := by
    intro n
    dsimp only [ρTilde, δ]
    simp
  have hρTilde_step : ∀ (n : ℕ) (X : Finset 𝕏),
      ρTilde (n + 1) X ≤ ksMajorantOperator z W Λ sel (ρTilde n) X := by
    intro n X
    by_cases hX : X.Nonempty
    · have hXne : X ≠ ∅ := hX.ne_empty
      have hLHS : ρTilde (n + 1) X = ‖δ 0 X‖ + ∑ k ∈ Finset.range n, ‖δ (k + 1) X‖ := by
        dsimp only [ρTilde]
        simp only [hXne, ↓reduceIte, zero_add, Finset.sum_range_succ', add_comm]
      rw [hLHS]
      have h0 : ‖δ 0 X‖ ≤
          ksMajorantOperator z W Λ sel (fun Y ↦ if Y = ∅ then (1 : ℝ) else 0) X := by
        have hδ0 : δ 0 X = ksOperator z W Λ sel (ksPicard z W Λ sel 0) X := by
          dsimp only [δ]
          simp [hXne]
        rw [hδ0]
        refine (norm_ksOperator_le_ksMajorantOperator z W Λ sel _ X).trans_eq ?_
        congr 1
        funext Y
        by_cases hY : Y = ∅ <;> simp [hY]
      have hrest :
          ∑ k ∈ Finset.range n, ‖δ (k + 1) X‖ ≤
            ∑ k ∈ Finset.range n, ksMajorantOperator z W Λ sel (fun Y ↦ ‖δ k Y‖) X := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hδk : δ (k + 1) X = ksOperator z W Λ sel (δ k) X := by
          dsimp only [δ]
          rw [ksPicard_succ, ksPicard_succ, ksOperator_sub]
        rw [hδk]
        exact norm_ksOperator_le_ksMajorantOperator z W Λ sel (δ k) X
      refine (add_le_add h0 hrest).trans_eq ?_
      rw [← ksMajorantOperator_sum, ← ksMajorantOperator_add]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hX, ksMajorantOperator_empty, hρTilde_empty,
        hρTilde_empty]
  have hρTilde_le : ∀ (n : ℕ) (X : Finset 𝕏), ρTilde n X ≤ ξ X := by
    intro n
    induction n with
    | zero =>
      intro X
      dsimp only [ρTilde]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      split_ifs with hX
      · rw [hX, hξ_emp]
      · exact hξ0 X
    | succ n ih =>
      intro X
      exact (hρTilde_step n X).trans ((ksMajorantOperator_mono z W Λ sel ih X).trans (hdom X))
  have hsum : ∀ X : Finset 𝕏, Summable (fun k ↦ δ k X) := by
    intro X
    refine Summable.of_norm ?_
    refine summable_of_sum_range_le (c := ξ X) (fun k ↦ norm_nonneg _) fun n ↦ ?_
    have hnonneg : (0 : ℝ) ≤ if X = ∅ then 1 else 0 := by
      split_ifs <;> norm_num
    exact (le_add_of_nonneg_left hnonneg).trans (hρTilde_le n X)
  let ρ : Finset 𝕏 → ℂ := fun X ↦ ksPicard z W Λ sel 0 X + ∑' k, δ k X
  have htend : ∀ X : Finset 𝕏,
      Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n X) Filter.atTop (nhds (ρ X)) := by
    intro X
    have h1 := ((hsum X).hasSum.tendsto_sum_nat).const_add (ksPicard z W Λ sel 0 X)
    exact h1.congr fun n ↦ (htelescope n X).symm
  have hfix : ∀ X : Finset 𝕏, ksOperator z W Λ sel ρ X = ρ X := by
    intro X
    have hL :
        Filter.Tendsto (fun n ↦ ksOperator z W Λ sel (ksPicard z W Λ sel n) X)
          Filter.atTop (nhds (ksOperator z W Λ sel ρ X)) := by
      by_cases hX : X.Nonempty
      · simp only [ksOperator_of_nonempty _ _ _ _ _ hX]
        exact tendsto_finset_sum_complex _ fun N _ ↦ (htend _).const_mul _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
        simpa using htend ∅
    have hR :
        Filter.Tendsto (fun n ↦ ksOperator z W Λ sel (ksPicard z W Λ sel n) X)
          Filter.atTop (nhds (ρ X)) :=
      (htend X).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hL hR
  have hρ_empty : ρ ∅ = 1 := by
    have hconst : Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n ∅) Filter.atTop (nhds (1 : ℂ)) := by
      simp
    exact tendsto_nhds_unique (htend ∅) hconst
  have hbound : ∀ X : Finset 𝕏, ‖ρ X‖ ≤ ξ X := by
    intro X
    refine le_of_tendsto (htend X).norm ?_
    exact Filter.Eventually.of_forall fun n ↦ (hnorm_le n X).trans (hρTilde_le n X)
  exact ⟨ρ, htend, hfix, hρ_empty, hbound⟩

/-- Combining `jansen_kolesnikov_domination` with `isKSSolution_of_tendsto_ksPicard`: under a
monotone majorant $\xi$ with $\xi(\varnothing) = 1$ and $\widetilde{K}_\Lambda \xi \le \xi$, the
Picard limit $\rho$ solves the full KS hierarchy, $Z(\Lambda) \neq 0$, $R(X, \Lambda) = \rho(X)$,
and $|R(X, \Lambda)| \le \xi(X)$ for every $X \Subset \mathbb{X}$. -/
theorem ks_solution_of_jansen_kolesnikov_domination [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Λ : Finset 𝕏) {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏} (hsel : ∀ X hX, sel X hX ∈ X)
    {ξ : Finset 𝕏 → ℝ} (hξ0 : ∀ X : Finset 𝕏, 0 ≤ ξ X) (hξ_emp : ξ ∅ = 1)
    (hdom : ∀ X : Finset 𝕏, ksMajorantOperator z W Λ sel ξ X ≤ ξ X) :
    ∃ ρ : Finset 𝕏 → ℂ,
      (∀ X : Finset 𝕏,
        Filter.Tendsto (fun n ↦ ksPicard z W Λ sel n X) Filter.atTop (nhds (ρ X))) ∧
      IsKSSolution z W Λ ρ ∧
      ρ ∅ = 1 ∧
      partitionFunction z W Λ ≠ 0 ∧
      (∀ X : Finset 𝕏, correlation z W X Λ ∅ = ρ X) ∧
      (∀ X : Finset 𝕏, ‖correlation z W X Λ ∅‖ ≤ ξ X) := by
  obtain ⟨ρ, htend, _, hρ0, hbound⟩ :=
    jansen_kolesnikov_domination z W Λ sel hξ0 hξ_emp hdom
  obtain ⟨hKS, _, hZ, hcorr⟩ := isKSSolution_of_tendsto_ksPicard z W Λ hsel htend
  refine ⟨ρ, htend, hKS, hρ0, hZ, fun X ↦ (hcorr X).symm, fun X ↦ ?_⟩
  rw [← hcorr X]
  exact hbound X

/-! ### Multiplicative ansatz function -/

/-- Multiplicative ansatz function:
$$\xi(X) := (\alpha \mathbf{1}_\Lambda + r \mathbf{1}_{\mathbb{X} \setminus \Lambda})^X =
\prod_{x \in X \cap \Lambda} \alpha(x) \prod_{x \in X \setminus \Lambda} r(x).$$ -/
noncomputable def ksAnsatz [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ X : Finset 𝕏) : ℝ :=
  monomialWeight (fun x ↦ if x ∈ Λ then alphaOfRadius r x else r x) X

/-- Definitional unfolding of `ksAnsatz`. -/
lemma ksAnsatz_def [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ X : Finset 𝕏) :
    ksAnsatz r Λ X = monomialWeight (fun x ↦ if x ∈ Λ then alphaOfRadius r x else r x) X := by
  rfl

/-- Normalization $\xi(\varnothing) = 1$. -/
@[simp]
theorem ksAnsatz_empty [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ : Finset 𝕏) :
    ksAnsatz r Λ ∅ = 1 := by
  simp [ksAnsatz_def]

/-- Singleton evaluation outside $\Lambda$: $\xi(\{x\}) = r(x)$ for $x \notin \Lambda$. -/
theorem ksAnsatz_singleton_of_notMem [DecidableEq 𝕏] (r : 𝕏 → ℝ) {Λ : Finset 𝕏} {x : 𝕏}
    (hx : x ∉ Λ) :
    ksAnsatz r Λ {x} = r x := by
  simp [ksAnsatz_def, hx]

/-- Singleton evaluation inside $\Lambda$: $\xi(\{x\}) = \alpha(x)$ for $x \in \Lambda$. -/
theorem ksAnsatz_singleton_of_mem [DecidableEq 𝕏] (r : 𝕏 → ℝ) {Λ : Finset 𝕏} {x : 𝕏}
    (hx : x ∈ Λ) :
    ksAnsatz r Λ {x} = alphaOfRadius r x := by
  simp [ksAnsatz_def, hx]

/-- Insertion formula for `ksAnsatz`. -/
theorem ksAnsatz_insert [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ : Finset 𝕏) {x : 𝕏} {X : Finset 𝕏}
    (hx : x ∉ X) :
    ksAnsatz r Λ (insert x X) =
      (if x ∈ Λ then alphaOfRadius r x else r x) * ksAnsatz r Λ X := by
  rw [ksAnsatz_def, ksAnsatz_def, monomialWeight_insert _ hx]

/-- Nonnegativity of `ksAnsatz` when $0 \le r(x) < 1$ for all $x \in \mathbb{X}$. -/
theorem ksAnsatz_nonneg [DecidableEq 𝕏] {r : 𝕏 → ℝ} (hr : ∀ x, 0 ≤ r x ∧ r x < 1)
    (Λ X : Finset 𝕏) :
    0 ≤ ksAnsatz r Λ X := by
  rw [ksAnsatz_def]
  refine monomialWeight_nonneg fun x _ ↦ ?_
  split_ifs
  · exact alphaOfRadius_nonneg (hr x).1 (hr x).2
  · exact (hr x).1

/-- Product decomposition
$\xi(X) = \alpha^{X \cap \Lambda} \, r^{X \setminus \Lambda}$. -/
theorem ksAnsatz_eq_mul_inter_sdiff [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ X : Finset 𝕏) :
    ksAnsatz r Λ X = monomialWeight (alphaOfRadius r) (X ∩ Λ) * monomialWeight r (X \ Λ) := by
  have hsplit : (X ∩ Λ) ∪ (X \ Λ) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (X ∩ Λ) (X \ Λ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  rw [ksAnsatz_def]
  conv_lhs => rw [← hsplit]
  rw [monomialWeight_union _ hdisj]
  congr 1
  · refine monomialWeight_congr fun x hx ↦ ?_
    simp [(Finset.mem_inter.mp hx).2]
  · refine monomialWeight_congr fun x hx ↦ ?_
    simp [(Finset.mem_sdiff.mp hx).2]

/-- Factorization of `ksAnsatz` on $X' \cup N$ when $N \subseteq \Lambda \setminus X'$:
$\xi(X' \cup N) = \xi(X')\,\alpha^N$. -/
theorem ksAnsatz_union_of_subset_sdiff [DecidableEq 𝕏] (r : 𝕏 → ℝ) (Λ : Finset 𝕏)
    {X' N : Finset 𝕏} (hN : N ⊆ Λ \ X') :
    ksAnsatz r Λ (X' ∪ N) = ksAnsatz r Λ X' * monomialWeight (alphaOfRadius r) N := by
  have hdisj : Disjoint X' N :=
    (Finset.disjoint_of_subset_left hN Finset.sdiff_disjoint).symm
  rw [ksAnsatz_def, ksAnsatz_def, monomialWeight_union _ hdisj]
  congr 1
  refine monomialWeight_congr fun x hx ↦ ?_
  simp [(Finset.mem_sdiff.mp (hN hx)).1]

/-- Site-weight identity
$\alpha(x) \mathbf{1}_\Lambda(x) + r(x) \mathbf{1}_{\mathbb{X} \setminus \Lambda}(x) =
r(x)\,(1 + \alpha(x) \mathbf{1}_\Lambda(x))$ for $r(x) < 1$. -/
theorem ksAnsatz_site_eq_mul [DecidableEq 𝕏] {r : 𝕏 → ℝ} (Λ : Finset 𝕏) {x : 𝕏}
    (hr1 : r x < 1) :
    (if x ∈ Λ then alphaOfRadius r x else r x) =
      r x * (1 + if x ∈ Λ then alphaOfRadius r x else 0) := by
  by_cases hx : x ∈ Λ
  · simp only [hx, ↓reduceIte, alphaOfRadius_def]
    have hne : 1 - r x ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hne]
    ring
  · simp [hx]

/-- Reduction of the monotone domination inequality $\widetilde{K}_\Lambda \xi \le \xi$ for the
multiplicative ansatz `ksAnsatz r Λ` to the weighted kernel bound on each site $x$ and boundary
$X' \Subset \mathbb{X} \setminus \{x\}$. -/
theorem ksMajorantOperator_ksAnsatz_le [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (r : 𝕏 → ℝ) (Λ : Finset 𝕏) {sel : ∀ X : Finset 𝕏, X.Nonempty → 𝕏}
    (hsel : ∀ X hX, sel X hX ∈ X) (hr : ∀ x, 0 ≤ r x ∧ r x < 1)
    (hbound : ∀ (x : 𝕏) (X' : Finset 𝕏), x ∉ X' →
      ‖z x‖ * ∑ N ∈ (Λ \ X').powerset,
          ‖ksKernel W x N X'‖ * monomialWeight (alphaOfRadius r) N ≤
        r x * (1 + if x ∈ Λ then alphaOfRadius r x else 0))
    (X : Finset 𝕏) :
    ksMajorantOperator z W Λ sel (ksAnsatz r Λ) X ≤ ksAnsatz r Λ X := by
  by_cases hX : X.Nonempty
  · let s := sel X hX
    let X' := X.erase s
    have hsX : s ∈ X := hsel X hX
    have hsX' : s ∉ X' := Finset.notMem_erase s X
    have hinsert : insert s X' = X := Finset.insert_erase hsX
    rw [ksMajorantOperator_of_nonempty _ _ _ _ _ hX]
    have hLHS :
        ∑ N ∈ (Λ \ X').powerset, ‖z s‖ * ‖ksKernel W s N X'‖ * ksAnsatz r Λ (X' ∪ N) =
          (‖z s‖ * ∑ N ∈ (Λ \ X').powerset,
              ‖ksKernel W s N X'‖ * monomialWeight (alphaOfRadius r) N) *
            ksAnsatz r Λ X' := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [ksAnsatz_union_of_subset_sdiff r Λ (Finset.mem_powerset.mp hN)]
      ring
    rw [hLHS]
    have h1 := mul_le_mul_of_nonneg_right (hbound s X' hsX') (ksAnsatz_nonneg hr Λ X')
    refine h1.trans_eq ?_
    rw [← ksAnsatz_site_eq_mul Λ (hr s).2, ← ksAnsatz_insert r Λ hsX', hinsert]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, ksMajorantOperator_empty]

end MonotoneDomination

end Papers.arxiv_2508_12078
