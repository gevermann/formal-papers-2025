module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import PaperLib.Order.Partition.Crosscut
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2512_15501.IndependentModel
public import Papers.arxiv_2512_15501.PerronRecurrence

import PaperLib.Probability.Moments.CumulantPartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Formula for Cumulants and Eventual Linearity for Perron Recurrences

This module formalizes Sections 5.2 and 6 (together with Theorem C) of Aistleitner, Kabluchko,
and Prochno (`arXiv:2512.15501v1`):

1. **Signed tuples, zero-sum partitions, and multiplicity (Section 5.2)**:
   - `signedTuples` ($\mathcal{T}_m(n)$) and `signedTuplesInt` (with explicit equivalence
     `signedTuplesEquiv` between Boolean signs and integer signs in $\{-1, 1\}$);
   - `signedBlockSum` ($\Sigma(B; T)$), `zeroSumPartitions` ($\mathcal{U}_T$, shown to be an
     upper set in $\Pi_m$ containing $\hat{1}$ iff $T$ is a zero-sum tuple and excluding $\hat{0}$
     when all $a_{i_r} > 0$), and `tupleMult` ($\mathrm{mult}(T) = \sum_{\pi \in \mathcal{U}_T}
     \mu(\pi, \hat{1})$);
   - Concrete multiplicity evaluations (Examples 5.2, 5.3, and 5.5): vanishing for non-zero-sum
     tuples, $\mathrm{mult}(T) = 1$ for connected zero-sum tuples, and $\mathrm{mult}(T) = -1$ for
     $(1, -1, 1, -1)$;
   - Crosscut formula for `tupleMult` (`tupleMult_eq_sum_minElems`).
2. **Combinatorial formula for cumulants of lacunary sums (`cumulant_lacunarySum_eq`)**:
   for every sequence `a : ℕ → ℕ`, order $m \ge 1$, and $n \in \mathbb{N}$,
   $\kappa_m(S_n) = 2^{-m} \sum_{T \in \mathcal{T}_m(n)} \mathrm{mult}(T)$.
3. **Eventual linearity for dominant-root recursive sequences (Section 6 / Theorem C)**:
   if `a` admits a dominant-root Binet representation `HasDominantRootRepr a d hd P lam c η`, then
   for every $m \ge 1$ there exist $w_m, b_m \in \mathbb{Z}$ and $n_1 \in \mathbb{N}$ such that
   $\kappa_m(S_n) = 2^{-m}(w_m n + b_m)$ for all $n > n_1$. Specialized directly to Fibonacci
   (`Nat.fib`), Lucas (`lucas`), and geometric (`c * b ^ k`) sequences.

## Main declarations

- `Papers.arxiv_2512_15501.signedTuples`,
  `Papers.arxiv_2512_15501.signedTuplesInt`,
  `Papers.arxiv_2512_15501.signedTuplesEquiv`,
  `Papers.arxiv_2512_15501.signedBlockSum`,
  `Papers.arxiv_2512_15501.zeroSumPartitions`,
  `Papers.arxiv_2512_15501.tupleMult`
- `Papers.arxiv_2512_15501.isUpperSet_zeroSumPartitions`,
  `Papers.arxiv_2512_15501.nonempty_zeroSumPartitions_iff`,
  `Papers.arxiv_2512_15501.bot_notMem_zeroSumPartitions`,
  `Papers.arxiv_2512_15501.tupleMult_eq_zero_of_sum_ne_zero`,
  `Papers.arxiv_2512_15501.tupleMult_eq_one_of_connected`,
  `Papers.arxiv_2512_15501.tupleMult_alternating_four`,
  `Papers.arxiv_2512_15501.tupleMult_eq_sum_minElems`
- `Papers.arxiv_2512_15501.cumulant_lacunarySum_eq`
- `Papers.arxiv_2512_15501.exists_eventually_linear_cumulant_of_hasDominantRootRepr`,
  `Papers.arxiv_2512_15501.exists_eventually_linear_cumulant_div`,
  `Papers.arxiv_2512_15501.exists_eventually_linear_cumulant_fib`,
  `Papers.arxiv_2512_15501.exists_eventually_linear_cumulant_lucas`,
  `Papers.arxiv_2512_15501.exists_eventually_linear_cumulant_geom`

## Source correspondence

- `Cumulants.tex` (`arXiv:2512.15501v1`):
  - Section 5.2: `signedTuples`, `signedBlockSum`,
    `zeroSumPartitions`, `tupleMult`, `tupleMult_eq_sum_minElems`, `cumulant_lacunarySum_eq`.
  - Theorem C and Section 6:
    `exists_eventually_linear_cumulant_of_hasDominantRootRepr`,
    `exists_eventually_linear_cumulant_div`,
    `exists_eventually_linear_cumulant_fib`, `exists_eventually_linear_cumulant_lucas`,
    `exists_eventually_linear_cumulant_geom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Finpartition Nat Polynomial ProbabilityTheory

/-! ### 1. Signed tuples, partial sums, zero-sum partitions, and multiplicity -/

section TuplesAndPartitions

/-- The finite set $\mathcal{T}_m(n)$ of signed index tuples
$(i_1, \dots, i_m; \varepsilon_1, \dots, \varepsilon_m) \in \{1, \dots, n\}^m \times \{\pm 1\}^m$,
with Boolean signs `true ↦ +1`, `false ↦ -1`. -/
def signedTuples (m n : ℕ) : Finset ((Fin m → ℕ) × (Fin m → Bool)) :=
  Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ Finset.univ

/-- Definitional unfolding of `signedTuples`. -/
lemma signedTuples_def (m n : ℕ) :
    signedTuples m n = Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ Finset.univ := rfl

/-- Membership characterization for `signedTuples m n`. -/
@[simp, grind =]
theorem mem_signedTuples_iff {m n : ℕ} {T : (Fin m → ℕ) × (Fin m → Bool)} :
    T ∈ signedTuples m n ↔ ∀ r : Fin m, 1 ≤ T.1 r ∧ T.1 r ≤ n := by simp [signedTuples_def]

/-- For positive `m`, there are no tuples in `signedTuples m 0`. -/
@[simp]
theorem signedTuples_zero_right {m : ℕ} (hm : 1 ≤ m) : signedTuples m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T hT; have h0 := (mem_signedTuples_iff.mp hT) ⟨0, hm⟩; omega

/-- The finite set of signed index tuples with integer signs in `{-1, 1}`. -/
def signedTuplesInt (m n : ℕ) : Finset ((Fin m → ℕ) × (Fin m → ℤ)) :=
  Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
    Fintype.piFinset (fun _ : Fin m ↦ ({-1, 1} : Finset ℤ))

/-- Definitional unfolding of `signedTuplesInt`. -/
lemma signedTuplesInt_def (m n : ℕ) :
    signedTuplesInt m n = Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n) ×ˢ
      Fintype.piFinset (fun _ : Fin m ↦ ({-1, 1} : Finset ℤ)) := rfl

/-- Membership characterization for `signedTuplesInt m n`. -/
@[simp, grind =]
theorem mem_signedTuplesInt_iff {m n : ℕ} {T : (Fin m → ℕ) × (Fin m → ℤ)} :
    T ∈ signedTuplesInt m n ↔
      (∀ r : Fin m, 1 ≤ T.1 r ∧ T.1 r ≤ n) ∧ (∀ r : Fin m, T.2 r = -1 ∨ T.2 r = 1) := by
  simp [signedTuplesInt_def]

/-- Bijection between Boolean-signed tuples in `signedTuples m n` and integer-signed tuples in
`signedTuplesInt m n`. -/
def signedTuplesEquiv (m n : ℕ) :
    {T // T ∈ signedTuples m n} ≃ {T // T ∈ signedTuplesInt m n} where
  toFun T := ⟨(T.1.1, fun r ↦ if T.1.2 r then 1 else -1),
    mem_signedTuplesInt_iff.mpr ⟨mem_signedTuples_iff.mp T.2, fun r ↦ by cases T.1.2 r <;> simp⟩⟩
  invFun T := ⟨(T.1.1, fun r ↦ decide (T.1.2 r = 1)),
    mem_signedTuples_iff.mpr (mem_signedTuplesInt_iff.mp T.2).1⟩
  left_inv T := Subtype.ext (Prod.ext rfl (funext fun r ↦ by cases h : T.1.2 r <;> simp [h]))
  right_inv T := Subtype.ext (Prod.ext rfl (funext fun r ↦ by
    rcases (mem_signedTuplesInt_iff.mp T.2).2 r with hr | hr <;> simp [hr]))

/-- Forward evaluation of `signedTuplesEquiv`. -/
@[simp]
theorem signedTuplesEquiv_apply (m n : ℕ) (T : {T // T ∈ signedTuples m n}) :
    (signedTuplesEquiv m n T).1 = (T.1.1, fun r ↦ if T.1.2 r then 1 else -1) := rfl

/-- Inverse evaluation of `signedTuplesEquiv`. -/
@[simp]
theorem signedTuplesEquiv_symm_apply (m n : ℕ) (T : {T // T ∈ signedTuplesInt m n}) :
    ((signedTuplesEquiv m n).symm T).1 = (T.1.1, fun r ↦ decide (T.1.2 r = 1)) := rfl

/-- Signed partial sum $\Sigma(B; T) = \sum_{r \in B} \varepsilon_r a_{i_r}$ over a subset
$B \subseteq [m]$ for a signed tuple $T = (\mathrm{idx}, \varepsilon)$. -/
def signedBlockSum (a : ℕ → ℕ) {m : ℕ} (B : Finset (Fin m)) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) : ℤ :=
  ∑ r ∈ B, (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ)

/-- Definitional unfolding of `signedBlockSum`. -/
lemma signedBlockSum_def (a : ℕ → ℕ) {m : ℕ} (B : Finset (Fin m)) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) :
    signedBlockSum a B idx ε = ∑ r ∈ B, (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ) := rfl

/-- The signed partial sum over the empty set is `0`. -/
@[simp]
theorem signedBlockSum_empty (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    signedBlockSum a ∅ idx ε = 0 := by simp [signedBlockSum_def]

/-- The signed partial sum over a singleton `{r}` equals `ε_r * a_{idx r}`. -/
@[simp]
theorem signedBlockSum_singleton (a : ℕ → ℕ) {m : ℕ} (r : Fin m) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) :
    signedBlockSum a {r} idx ε = (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ) := by
  simp [signedBlockSum_def]

/-- Additivity of `signedBlockSum` on disjoint subsets. -/
theorem signedBlockSum_union_disjoint (a : ℕ → ℕ) {m : ℕ} {B₁ B₂ : Finset (Fin m)}
    (hdisj : Disjoint B₁ B₂) (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    signedBlockSum a (B₁ ∪ B₂) idx ε =
      signedBlockSum a B₁ idx ε + signedBlockSum a B₂ idx ε := by
  simp only [signedBlockSum_def]; exact Finset.sum_union hdisj

/-- Additivity of `signedBlockSum` over a pairwise-disjoint family of subsets. -/
theorem signedBlockSum_biUnion_disjoint (a : ℕ → ℕ) {m : ℕ} {S : Finset (Finset (Fin m))}
    (hdisj : (S : Set (Finset (Fin m))).PairwiseDisjoint id) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) :
    signedBlockSum a (S.biUnion id) idx ε = ∑ B ∈ S, signedBlockSum a B idx ε := by
  simp only [signedBlockSum_def]; exact Finset.sum_biUnion hdisj

/-- Rewriting `signedBlockSum` in terms of integer signs in `{-1, 1}`. -/
theorem signedBlockSum_eq_sum_int (a : ℕ → ℕ) {m : ℕ} (B : Finset (Fin m)) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) {ε' : Fin m → ℤ} (hε : ∀ r ∈ B, (if ε r then (1 : ℤ) else -1) = ε' r) :
    signedBlockSum a B idx ε = ∑ r ∈ B, ε' r * (a (idx r) : ℤ) := by
  rw [signedBlockSum_def]; exact Finset.sum_congr rfl fun r hr ↦ by rw [hε r hr]

/-- The family $\mathcal{U}_T$ of $T$-zero-sum partitions of $[m]$, consisting of all partitions
$\pi \in \Pi_m$ every block $B \in \pi$ of which satisfies $\Sigma(B; T) = 0$. -/
def zeroSumPartitions (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  Finset.univ.filter (fun P ↦ ∀ B ∈ P.parts, signedBlockSum a B idx ε = 0)

/-- Definitional unfolding of `zeroSumPartitions`. -/
lemma zeroSumPartitions_def (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    zeroSumPartitions a idx ε =
      Finset.univ.filter (fun P ↦ ∀ B ∈ P.parts, signedBlockSum a B idx ε = 0) := rfl

/-- Membership characterization for `zeroSumPartitions a idx ε`. -/
@[simp, grind =]
theorem mem_zeroSumPartitions_iff (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool)
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ zeroSumPartitions a idx ε ↔ ∀ B ∈ P.parts, signedBlockSum a B idx ε = 0 := by
  simp [zeroSumPartitions_def]

/-- The family `zeroSumPartitions a idx ε` is an upper set in `Finpartition Finset.univ`. -/
theorem isUpperSet_zeroSumPartitions (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    ∀ P ∈ zeroSumPartitions a idx ε,
      ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
        P ≤ Q → Q ∈ zeroSumPartitions a idx ε := by
  intro P hP Q hPQ; rw [mem_zeroSumPartitions_iff] at hP ⊢; intro B hB
  rw [← Finpartition.biUnion_subparts_of_le hPQ hB,
    signedBlockSum_biUnion_disjoint a
      (P.supIndep.subset (P.subparts_subset_parts B)).pairwiseDisjoint]
  exact Finset.sum_eq_zero fun C hC ↦ hP C (P.subparts_subset_parts B hC)

/-- The indiscrete partition `⊤` is a $T$-zero-sum partition iff `T` is a zero-sum tuple. -/
theorem top_mem_zeroSumPartitions_iff (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin m))) ∈ zeroSumPartitions a idx ε ↔
      signedBlockSum a Finset.univ idx ε = 0 := by
  rw [mem_zeroSumPartitions_iff]
  by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
  · rw [Finpartition.parts_top hm.ne_empty]; simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hm
    simp [hm, Finpartition.parts_eq_empty_iff.mpr hm]

/-- $\mathcal{U}_T$ is nonempty if and only if $T$ is a zero-sum tuple. -/
theorem nonempty_zeroSumPartitions_iff (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    (zeroSumPartitions a idx ε).Nonempty ↔ signedBlockSum a Finset.univ idx ε = 0 :=
  ⟨fun ⟨P, hP⟩ ↦ (top_mem_zeroSumPartitions_iff a idx ε).mp
      (isUpperSet_zeroSumPartitions a idx ε P hP ⊤ le_top),
    fun hsum ↦ ⟨⊤, (top_mem_zeroSumPartitions_iff a idx ε).mpr hsum⟩⟩

/-- When $T$ is not a zero-sum tuple, $\mathcal{U}_T$ is empty. -/
theorem zeroSumPartitions_eq_empty_of_sum_ne_zero (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ)
    (ε : Fin m → Bool) (hne : signedBlockSum a Finset.univ idx ε ≠ 0) :
    zeroSumPartitions a idx ε = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp (mt (nonempty_zeroSumPartitions_iff a idx ε).mp hne)

/-- For $m \ge 1$, the discrete partition `⊥` is not a $T$-zero-sum partition whenever every entry
$a_{i_r}$ is positive. -/
theorem bot_notMem_zeroSumPartitions (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) (hpos : ∀ r : Fin m, 0 < a (idx r)) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∉ zeroSumPartitions a idx ε := by
  intro hbot
  rw [mem_zeroSumPartitions_iff] at hbot
  have hmem : ({⟨0, hm⟩} : Finset (Fin m)) ∈
      (⊥ : Finpartition (Finset.univ : Finset (Fin m))).parts :=
    Finpartition.mem_bot_iff.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
  have hsum := hbot {⟨0, hm⟩} hmem
  rw [signedBlockSum_singleton] at hsum
  have habs : |(if ε ⟨0, hm⟩ then (1 : ℤ) else -1) * (a (idx ⟨0, hm⟩) : ℤ)| = a (idx ⟨0, hm⟩) := by
    cases ε ⟨0, hm⟩ <;> simp
  rw [hsum, abs_zero] at habs
  exact (hpos ⟨0, hm⟩).ne' (by omega)

/-- Corollary of `bot_notMem_zeroSumPartitions` when all indices are at least $1$ and $a_k > 0$
for all $k \ge 1$. -/
theorem bot_notMem_zeroSumPartitions_of_pos (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) (hidx : ∀ r, 1 ≤ idx r) (ha : ∀ k, 1 ≤ k → 0 < a k) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∉ zeroSumPartitions a idx ε :=
  bot_notMem_zeroSumPartitions a hm idx ε fun r ↦ ha (idx r) (hidx r)

/-- Multiplicity $\mathrm{mult}(T) = \sum_{\pi \in \mathcal{U}_T} \mu(\pi, \hat{1})$ of a signed
index tuple $T$. -/
def tupleMult (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) : ℤ :=
  ∑ P ∈ zeroSumPartitions a idx ε, IncidenceAlgebra.mu ℤ P ⊤

/-- Definitional unfolding of `tupleMult`. -/
lemma tupleMult_def (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    tupleMult a idx ε = ∑ P ∈ zeroSumPartitions a idx ε, IncidenceAlgebra.mu ℤ P ⊤ := rfl

/-- Explicit factorial expression for `tupleMult` when $m \ge 1$:
$\mathrm{mult}(T) = \sum_{\pi \in \mathcal{U}_T} (-1)^{|\pi|-1} (|\pi|-1)!$. -/
theorem tupleMult_eq_sum_factorial (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) :
    tupleMult a idx ε =
      ∑ P ∈ zeroSumPartitions a idx ε,
        (-1 : ℤ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℤ) := by
  rw [tupleMult_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  exact IncidenceAlgebra.mu_top_finpartition (𝕜 := ℤ)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) P

/-- If a signed tuple $T$ is not a zero-sum tuple, then $\mathrm{mult}(T) = 0$. -/
theorem tupleMult_eq_zero_of_sum_ne_zero (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool)
    (hne : signedBlockSum a Finset.univ idx ε ≠ 0) :
    tupleMult a idx ε = 0 := by
  rw [tupleMult_def, zeroSumPartitions_eq_empty_of_sum_ne_zero a idx ε hne, Finset.sum_empty]

/-- A connected zero-sum tuple of length $m \ge 1$ has zero-sum partition set
$\mathcal{U}_T = \{\hat{1}\}$. -/
theorem zeroSumPartitions_eq_singleton_top_of_connected (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (idx : Fin m → ℕ) (ε : Fin m → Bool) (hzero : signedBlockSum a Finset.univ idx ε = 0)
    (hconn : ∀ B : Finset (Fin m), B.Nonempty → B ≠ Finset.univ → signedBlockSum a B idx ε ≠ 0) :
    zeroSumPartitions a idx ε = {⊤} := by
  ext P
  rw [mem_zeroSumPartitions_iff, Finset.mem_singleton]
  constructor
  · intro hP
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨B, hB⟩ := P.parts_nonempty huniv_ne.ne_empty
    have hBeq : B = Finset.univ := by
      by_contra hne
      exact hconn B (P.nonempty_of_mem_parts hB) hne (hP B hB)
    exact Finpartition.eq_top_of_mem_parts (hBeq ▸ hB)
  · rintro rfl B hB
    rw [Finpartition.parts_top (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).ne_empty,
      Finset.mem_singleton] at hB
    exact hB ▸ hzero

/-- A connected zero-sum tuple of length $m \ge 1$ has multiplicity $\mathrm{mult}(T) = 1$. -/
theorem tupleMult_eq_one_of_connected (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) (hzero : signedBlockSum a Finset.univ idx ε = 0)
    (hconn : ∀ B : Finset (Fin m), B.Nonempty → B ≠ Finset.univ → signedBlockSum a B idx ε ≠ 0) :
    tupleMult a idx ε = 1 := by
  rw [tupleMult_def]
  exact IncidenceAlgebra.sum_mu_top_eq_one_of_eq_singleton_top
    (zeroSumPartitions_eq_singleton_top_of_connected a hm idx ε hzero hconn)

private lemma alternating_four_blocks (B : Finset (Fin 4)) (hB : B.Nonempty)
    (hsum : ∑ r ∈ B, (![1, -1, 1, -1] r : ℤ) = 0) :
    B = {0, 1} ∨ B = {2, 3} ∨ B = {0, 3} ∨ B = {1, 2} ∨ B = Finset.univ := by
  have hsum_eq : ∑ r ∈ B, (![1, -1, 1, -1] r : ℤ) =
      (if (0 : Fin 4) ∈ B then (1 : ℤ) else 0) + (if (1 : Fin 4) ∈ B then -1 else 0) +
      (if (2 : Fin 4) ∈ B then 1 else 0) + (if (3 : Fin 4) ∈ B then -1 else 0) := by
    have h1 : ∑ r ∈ B, (![1, -1, 1, -1] r : ℤ) =
        ∑ r : Fin 4, if r ∈ B then (![1, -1, 1, -1] r : ℤ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_four]
    simp [add_assoc]
  rw [hsum_eq] at hsum
  by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B <;>
    by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B <;>
    simp [h0, h1, h2, h3] at hsum
  all_goals
    first
    | (exfalso; apply hB.ne_empty; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx;
        fin_cases x <;> exact absurd hx (by assumption))
    | (left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]; done)
    | (right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]; done)
    | (right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; left; ext x; fin_cases x <;> simp [h0, h1, h2, h3]; done)
    | (right; right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2, h3])

private lemma finpartition_parts_eq_pair_of_union {A B : Finset (Fin 4)}
    {P : Finpartition (Finset.univ : Finset (Fin 4))} (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (hcov : ∀ x : Fin 4, x ∈ A ∨ x ∈ B) : P.parts = {A, B} := by
  ext C
  rw [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC.elim (· ▸ hA) (· ▸ hB)⟩
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
  rcases hcov x with hxA | hxB
  · left; exact P.eq_of_mem_parts hC hA hx hxA
  · right; exact P.eq_of_mem_parts hC hB hx hxB

/-- For $m = 4$ with signed values $(\varepsilon_r a_{i_r})_{r=0}^3 = (1, -1, 1, -1)$, the
multiplicity equals $-1$. -/
theorem tupleMult_alternating_four {a : ℕ → ℕ} {idx : Fin 4 → ℕ} {ε : Fin 4 → Bool}
    (hval : ∀ r : Fin 4, (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ) = ![1, -1, 1, -1] r) :
    tupleMult a idx ε = -1 := by
  let s : Finset (Fin 4) := Finset.univ
  let π₁ : Finpartition s :=
    Finpartition.splitPartition s {0, 1} ⟨0, by simp⟩ (Finset.subset_univ _)
  let π₂ : Finpartition s :=
    Finpartition.splitPartition s {0, 3} ⟨0, by simp⟩ (Finset.subset_univ _)
  have hcomp₁ : s \ {0, 1} = ({2, 3} : Finset (Fin 4)) := by decide
  have hcomp₂ : s \ {0, 3} = ({1, 2} : Finset (Fin 4)) := by decide
  have hπ₁_parts : π₁.parts = {{0, 1}, {2, 3}} := by
    simpa [π₁, hcomp₁] using Finpartition.parts_splitPartition (s := s) (C := {0, 1})
      (hC := ⟨0, by simp⟩) (hCs := Finset.subset_univ _) ⟨2, by rw [hcomp₁]; simp⟩
  have hπ₂_parts : π₂.parts = {{0, 3}, {1, 2}} := by
    simpa [π₂, hcomp₂] using Finpartition.parts_splitPartition (s := s) (C := {0, 3})
      (hC := ⟨0, by simp⟩) (hCs := Finset.subset_univ _) ⟨1, by rw [hcomp₂]; simp⟩
  have hsum_eq : ∀ B : Finset (Fin 4),
      signedBlockSum a B idx ε = ∑ r ∈ B, (![1, -1, 1, -1] r : ℤ) := fun B ↦ by
    rw [signedBlockSum_def]
    exact Finset.sum_congr rfl fun r _ ↦ hval r
  have hU_eq : zeroSumPartitions a idx ε = {π₁, π₂, ⊤} := by
    ext P
    simp only [mem_zeroSumPartitions_iff, hsum_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hP
      have h0mem : P.part 0 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 0)
      have h0in : (0 : Fin 4) ∈ P.part 0 := P.mem_part (Finset.mem_univ 0)
      rcases alternating_four_blocks (P.part 0) ⟨0, h0in⟩ (hP (P.part 0) h0mem) with
          h01 | h23 | h03 | h12 | hs
      · left
        have h2mem : P.part 2 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 2)
        have h2in : (2 : Fin 4) ∈ P.part 2 := P.mem_part (Finset.mem_univ 2)
        have hdisj : Disjoint (P.part 0) (P.part 2) :=
          P.disjoint h0mem h2mem fun heq ↦ (by rw [h01]; decide : (2 : Fin 4) ∉ P.part 0)
            (heq ▸ h2in)
        have h23_eq : P.part 2 = {2, 3} := by
          rcases alternating_four_blocks (P.part 2) ⟨2, h2in⟩ (hP (P.part 2) h2mem) with
              h | h | h | h | h
          · exact absurd (h ▸ h2in) (by decide)
          · exact h
          · exact absurd (h ▸ by simp : (0 : Fin 4) ∈ P.part 2)
              (Finset.disjoint_left.mp hdisj (by rw [h01]; simp))
          · exact absurd (h ▸ by simp : (1 : Fin 4) ∈ P.part 2)
              (Finset.disjoint_left.mp hdisj (by rw [h01]; simp))
          · exact absurd (h ▸ Finset.mem_univ 0)
              (Finset.disjoint_left.mp hdisj (by rw [h01]; simp))
        exact Finpartition.ext (Eq.trans (finpartition_parts_eq_pair_of_union
          (by rw [← h01]; exact h0mem) (by rw [← h23_eq]; exact h2mem) fun x ↦ by
            fin_cases x <;> simp) hπ₁_parts.symm)
      · exact absurd (h23 ▸ h0in) (by decide)
      · right; left
        have h1mem : P.part 1 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 1)
        have h1in : (1 : Fin 4) ∈ P.part 1 := P.mem_part (Finset.mem_univ 1)
        have hdisj : Disjoint (P.part 0) (P.part 1) :=
          P.disjoint h0mem h1mem fun heq ↦ (by rw [h03]; decide : (1 : Fin 4) ∉ P.part 0)
            (heq ▸ h1in)
        have h12_eq : P.part 1 = {1, 2} := by
          rcases alternating_four_blocks (P.part 1) ⟨1, h1in⟩ (hP (P.part 1) h1mem) with
              h | h | h | h | h
          · exact absurd (h ▸ by simp : (0 : Fin 4) ∈ P.part 1)
              (Finset.disjoint_left.mp hdisj (by rw [h03]; simp))
          · exact absurd (h ▸ h1in) (by decide)
          · exact absurd (h ▸ h1in) (by decide)
          · exact h
          · exact absurd (h ▸ Finset.mem_univ 0)
              (Finset.disjoint_left.mp hdisj (by rw [h03]; simp))
        exact Finpartition.ext (Eq.trans (finpartition_parts_eq_pair_of_union
          (by rw [← h03]; exact h0mem) (by rw [← h12_eq]; exact h1mem) fun x ↦ by
            fin_cases x <;> simp) hπ₂_parts.symm)
      · exact absurd (h12 ▸ h0in) (by decide)
      · right; right; rw [hs] at h0mem; exact Finpartition.eq_top_of_mem_parts h0mem
    · rintro (rfl | rfl | rfl) B hB
      · rw [hπ₁_parts, Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl <;> decide
      · rw [hπ₂_parts, Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl <;> decide
      · rw [Finpartition.parts_top Finset.univ_nonempty.ne_empty, Finset.mem_singleton] at hB
        subst hB; decide
  have hπ₁_ne_π₂ : π₁ ≠ π₂ := fun h ↦ by
    have hp := congrArg Finpartition.parts h
    rw [hπ₁_parts, hπ₂_parts] at hp
    exact absurd hp (by decide)
  have hπ₁_card : #π₁.parts = 2 := by rw [hπ₁_parts]; decide
  have hπ₂_card : #π₂.parts = 2 := by rw [hπ₂_parts]; decide
  have hπ₁_ne_top : π₁ ≠ ⊤ := (Finpartition.lt_top_of_two_le_card_parts π₁ (by omega)).ne
  have hπ₂_ne_top : π₂ ≠ ⊤ := (Finpartition.lt_top_of_two_le_card_parts π₂ (by omega)).ne
  have hp10 : π₁.part 0 = {0, 1} := Finpartition.part_eq_of_mem _ (hπ₁_parts ▸ by simp) (by simp)
  have hp20 : π₂.part 0 = {0, 3} := Finpartition.part_eq_of_mem _ (hπ₂_parts ▸ by simp) (by simp)
  have hnot₁₂ : ¬ π₁ ≤ π₂ := fun h ↦ by
    have h0 := Finpartition.part_mono h 0; rw [hp10, hp20] at h0
    exact absurd (h0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))) (by decide)
  have hnot₂₁ : ¬ π₂ ≤ π₁ := fun h ↦ by
    have h0 := Finpartition.part_mono h 0; rw [hp10, hp20] at h0
    exact absurd (h0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3))) (by decide)
  have hsup : π₁ ⊔ π₂ = ⊤ := by
    rcases lt_or_eq_of_le (le_sup_left (a := π₁) (b := π₂)) with hlt | heq
    · have hlt_card : #(π₁ ⊔ π₂).parts < 2 := hπ₁_card ▸ Finpartition.card_parts_lt_of_lt hlt
      have hpos : 0 < #(π₁ ⊔ π₂).parts :=
        ((π₁ ⊔ π₂).parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
      exact (Finpartition.card_parts_eq_one_iff Finset.univ_nonempty.ne_empty).mp (by omega)
    · exact absurd (heq ▸ le_sup_right (a := π₁) (b := π₂)) hnot₂₁
  have hmin : IncidenceAlgebra.minElems (zeroSumPartitions a idx ε) = {π₁, π₂} := by
    ext P; rw [IncidenceAlgebra.mem_minElems_iff, hU_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmin⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hmin π₁ (Or.inl rfl) le_top) hπ₁_ne_top
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, ?_⟩; rintro Q (rfl | rfl | rfl) hQ
        · rfl
        · exact (hnot₂₁ hQ).elim
        · exact absurd (top_le_iff.mp hQ) hπ₁_ne_top
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩; rintro Q (rfl | rfl | rfl) hQ
        · exact (hnot₁₂ hQ).elim
        · rfl
        · exact absurd (top_le_iff.mp hQ) hπ₂_ne_top
  rw [tupleMult_def]
  exact IncidenceAlgebra.sum_mu_top_eq_neg_one_of_minElems_pair
    (isUpperSet_zeroSumPartitions a idx ε) hmin hπ₁_ne_π₂ hπ₁_ne_top hπ₂_ne_top hsup

/-- **Crosscut multiplicity formula**: the multiplicity of a signed tuple $T$ equals the
alternating sum
$\sum_{\varnothing \neq J \subseteq \min(\mathcal{U}_T),\, \bigvee J = \hat{1}} (-1)^{|J|+1}$. -/
theorem tupleMult_eq_sum_minElems (a : ℕ → ℕ) {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool) :
    tupleMult a idx ε =
      ∑ J ∈ (IncidenceAlgebra.minElems (zeroSumPartitions a idx ε)).powerset.filter
        (fun J ↦ J.Nonempty ∧ J.sup id = ⊤), (-1 : ℤ) ^ (#J + 1) := by
  rw [tupleMult_def]
  exact IncidenceAlgebra.sum_mu_top_of_isUpperSet (isUpperSet_zeroSumPartitions a idx ε)

end TuplesAndPartitions

/-! ### 2. Combinatorial formula for cumulants of lacunary sums (Lemma 5.6) -/

section CumulantFormula

open PaperLib.ProbabilityTheory

private lemma ofReal_cos_two_pi_mul_eq (a : ℕ) (ω : ℝ) :
    ((Real.cos (2 * Real.pi * (a : ℝ) * ω) : ℝ) : ℂ) =
      ∑ ε : Bool, (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((if ε then (1 : ℤ) else -1) * (a : ℤ) : ℤ) : ℂ) * (ω : ℂ)) := by
  rw [Complex.ofReal_cos, Complex.cos, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Int.cast_natCast, Int.cast_neg]
  push_cast
  have h1 : (2 : ℂ) * Real.pi * (a : ℂ) * (ω : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (a : ℂ) * (ω : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (ω : ℂ)) =
      2 * Real.pi * Complex.I * -(a : ℂ) * (ω : ℂ) := by ring
  rw [h1, h2]
  ring

private lemma prod_cexp_block_eq {a : ℕ → ℕ} {m : ℕ} (B : Finset (Fin m)) (idx : Fin m → ℕ)
    (ε : Fin m → Bool) (ω : ℝ) :
    (∏ r ∈ B, (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ) : ℤ) : ℂ) * (ω : ℂ))) =
      (1 / 2 : ℂ) ^ #B *
        Complex.exp (2 * Real.pi * Complex.I * ((signedBlockSum a B idx ε : ℤ) : ℂ) * (ω : ℂ)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
  congr 2
  rw [signedBlockSum_def]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_piFinset_prod_eq_sum_signedTuples (m n : ℕ) (F : (Fin m → ℕ × Bool) → ℂ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 n ×ˢ (Finset.univ : Finset Bool)), F k =
      ∑ T ∈ signedTuples m n, F (fun r ↦ (T.1 r, T.2 r)) := by
  refine (Finset.sum_bij (fun (T : (Fin m → ℕ) × (Fin m → Bool)) _ r ↦ (T.1 r, T.2 r))
    ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro T hT; rw [Fintype.mem_piFinset]; intro r
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (mem_signedTuples_iff.mp hT r),
      Finset.mem_univ _⟩
  · intro T₁ _ T₂ _ h; ext r
    · exact congrArg Prod.fst (congrFun h r)
    · exact congrArg Prod.snd (congrFun h r)
  · intro k hk; rw [Fintype.mem_piFinset] at hk
    refine ⟨(fun r ↦ (k r).1, fun r ↦ (k r).2), mem_signedTuples_iff.mpr fun r ↦ ?_, rfl⟩
    exact Finset.mem_Icc.mp (Finset.mem_product.mp (hk r)).1

private lemma jointCumulantC_cexp_signedBlock (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m)
    (g : ℕ × Bool → ℝ → ℂ)
    (hg : ∀ B (T : (Fin m → ℕ) × (Fin m → Bool)),
      (∫ ω, ∏ r ∈ B, g (T.1 r, T.2 r) ω ∂(uniformMeasure 0 1)) =
        (1 / 2 : ℂ) ^ #B * if signedBlockSum a B T.1 T.2 = 0 then (1 : ℂ) else 0)
    (T : (Fin m → ℕ) × (Fin m → Bool)) :
    jointCumulantC (Finset.univ : Finset (Fin m)) (fun r ↦ g (T.1 r, T.2 r))
        (uniformMeasure 0 1) =
      (1 / 2 : ℂ) ^ m * (tupleMult a T.1 T.2 : ℂ) := by
  rw [jointCumulantC_def]
  have hpart (P : Finpartition (Finset.univ : Finset (Fin m))) :
      (∏ B ∈ P.parts, ∫ ω, ∏ r ∈ B, g (T.1 r, T.2 r) ω ∂(uniformMeasure 0 1)) =
        (1 / 2 : ℂ) ^ m * if P ∈ zeroSumPartitions a T.1 T.2 then (1 : ℂ) else 0 := by
    rw [Finset.prod_congr rfl fun B _ ↦ hg B T, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Finset.prod_boole]; simp only [← mem_zeroSumPartitions_iff]
  simp_rw [hpart]
  have hswap :
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
          (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ) *
            ((1 / 2 : ℂ) ^ m * if P ∈ zeroSumPartitions a T.1 T.2 then (1 : ℂ) else 0) =
        (1 / 2 : ℂ) ^ m *
          ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
            if P ∈ zeroSumPartitions a T.1 T.2 then
              (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ)
            else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_; split_ifs <;> ring
  rw [hswap, ← Finset.sum_filter, Finset.filter_univ_mem, tupleMult_eq_sum_factorial a hm]
  push_cast; rfl

/-- **Combinatorial formula for lacunary cumulants**: for any sequence `a : ℕ → ℕ`, order $m \ge 1$,
and $n \in \mathbb{N}$, $\kappa_m(S_n) = 2^{-m} \sum_{T \in \mathcal{T}_m(n)} \mathrm{mult}(T)$. -/
theorem cumulant_lacunarySum_eq (a : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ProbabilityTheory.cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
      (1 / (2 : ℝ) ^ m) * ∑ T ∈ signedTuples m n, (tupleMult a T.1 T.2 : ℝ) := by
  apply Complex.ofReal_injective
  let s : Finset (ℕ × Bool) := Finset.Icc 1 n ×ˢ (Finset.univ : Finset Bool)
  let g : ℕ × Bool → ℝ → ℂ := fun p ω ↦ (1 / 2 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((if p.2 then (1 : ℤ) else -1) * (a p.1 : ℤ) : ℤ) : ℂ) * (ω : ℂ))
  have hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) (uniformMeasure 0 1) := fun j _ ↦
    (by dsimp [g]; fun_prop : Continuous (g j)).aestronglyMeasurable
  have hg_bdd : ∃ M : ℝ, ∀ j ∈ s, ∀ᵐ ω ∂(uniformMeasure 0 1), ‖g j ω‖ ≤ M := by
    refine ⟨1 / 2, fun j _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
    dsimp [g]; rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I *
        (((if j.2 then (1 : ℤ) else -1) * (a j.1 : ℤ) : ℤ) : ℂ) * (ω : ℂ)).re = 0 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          (((if j.2 then (1 : ℤ) else -1) * (a j.1 : ℤ) : ℤ) : ℂ) * (ω : ℂ) =
          (((2 * Real.pi * (((if j.2 then (1 : ℤ) else -1) * (a j.1 : ℤ) : ℤ) : ℝ) * ω : ℝ) : ℂ) *
            Complex.I) := by cases j.2 <;> simp <;> ring
      rw [harg, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero, mul_one]; norm_num
  have hsum : ∀ᵐ ω ∂(uniformMeasure 0 1), ((lacunarySum a n ω : ℝ) : ℂ) = ∑ j ∈ s, g j ω :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [lacunarySum_def, lacunarySumRange_def, Complex.ofReal_sum]
      simp_rw [ofReal_cos_two_pi_mul_eq]; dsimp only [s, g]; rw [Finset.sum_product]
  rw [cumulant_eq_sum_jointCumulantC (zero_mem_interior_integrableExpSet_lacunarySum a n)
    hg_meas hg_bdd hsum hm]
  rw [sum_piFinset_prod_eq_sum_signedTuples m n
    (fun k ↦ jointCumulantC (Finset.univ : Finset (Fin m)) (fun r ↦ g (k r)) (uniformMeasure 0 1))]
  have hgB (B : Finset (Fin m)) (T : (Fin m → ℕ) × (Fin m → Bool)) :
      (∫ ω, ∏ r ∈ B, g (T.1 r, T.2 r) ω ∂(uniformMeasure 0 1)) =
        (1 / 2 : ℂ) ^ #B * if signedBlockSum a B T.1 T.2 = 0 then (1 : ℂ) else 0 := by
    have hint : ∀ ω, (∏ r ∈ B, g (T.1 r, T.2 r) ω) =
        (1 / 2 : ℂ) ^ #B * Complex.exp (2 * Real.pi * Complex.I *
          ((signedBlockSum a B T.1 T.2 : ℤ) : ℂ) * (ω : ℂ)) :=
      fun ω ↦ prod_cexp_block_eq B T.1 T.2 ω
    simp_rw [hint, integral_const_mul, integral_cexp_two_pi_I_mul_uniformMeasure]
  simp_rw [jointCumulantC_cexp_signedBlock a hm g hgB, ← Finset.mul_sum]
  push_cast; rw [one_div_pow]

end CumulantFormula

/-! ### 3. Eventual linearity for dominant-root recursive sequences (Section 6 / Theorem C) -/

section TheoremC

private lemma tupleGap_le_of_add_const_aux {m : ℕ} (f g : Fin m → ℕ)
    (hiff : ∀ r₁ r₂, f r₁ + tupleGap g < f r₂ → g r₁ + tupleGap g < g r₂) :
    tupleGap f ≤ tupleGap g := by
  by_contra hgt
  obtain ⟨J₁, J₂, h1, h2, hdisj, huniv, hsep⟩ :=
    exists_partition_of_lt_tupleGap f (lt_of_not_ge hgt)
  exact lt_irrefl _ (lt_tupleGap_of_partition g (ℓ := tupleGap g) h1 h2 hdisj huniv
    fun r₁ hr₁ r₂ hr₂ ↦ hiff r₁ r₂ (hsep r₁ hr₁ r₂ hr₂))

private lemma tupleGap_add_const {m : ℕ} (s : ℕ) (Δ : Fin m → ℕ) :
    tupleGap (fun r ↦ s + Δ r) = tupleGap Δ :=
  le_antisymm (tupleGap_le_of_add_const_aux _ _ fun _ _ h ↦ by omega)
    (tupleGap_le_of_add_const_aux _ _ fun _ _ h ↦ by omega)

private lemma inf'_eq_sortedTuple_zero_aux {m : ℕ} (hm : 0 < m) (idx : Fin m → ℕ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) idx = sortedTuple idx ⟨0, hm⟩ := by
  refine le_antisymm (Finset.inf'_le idx (Finset.mem_univ (Tuple.sort idx ⟨0, hm⟩))) ?_
  rw [Finset.le_inf'_iff]
  intro r _
  have hle : (⟨0, hm⟩ : Fin m) ≤ (Tuple.sort idx).symm r := Fin.mk_le_mk.mpr (Nat.zero_le _)
  simpa [sortedTuple_def] using monotone_sortedTuple idx hle

private lemma entry_le_min_add_mul_tupleGap {m : ℕ} (hm : 1 ≤ m) (idx : Fin m → ℕ) {ℓ : ℕ}
    (hgap : tupleGap idx ≤ ℓ) (r : Fin m) :
    idx r ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) idx + m * ℓ := by
  have hgap' : tupleGap (sortedTuple idx) ≤ ℓ := by
    rw [sortedTuple_def, tupleGap_comp_perm]; exact hgap
  let k : Fin m := (Tuple.sort idx).symm r
  have hbound := monotone_sub_le_mul_tupleGap (monotone_sortedTuple idx) hgap' k
  have hk_val : sortedTuple idx k = idx r := by rw [sortedTuple_def, Function.comp_apply]; simp [k]
  have h0_val : sortedTuple idx ⟨0, Nat.pos_of_ne_zero (Fin.pos k).ne'⟩ =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) idx :=
    (inf'_eq_sortedTuple_zero_aux hm idx).symm
  rw [hk_val, h0_val] at hbound
  have hmul : k.1 * ℓ ≤ m * ℓ := Nat.mul_le_mul_right ℓ k.2.le
  omega

private lemma inf'_add_const {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (Δ : Fin m → ℕ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun r ↦ s + Δ r) =
      s + Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) Δ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) Δ
    rw [hr₀]; exact Finset.inf'_le (fun r ↦ s + Δ r) (Finset.mem_univ r₀)
  · rw [Finset.le_inf'_iff]; intro r _
    exact Nat.add_le_add_left (Finset.inf'_le Δ (Finset.mem_univ r)) s

private lemma sum_orderEmb_fun {m : ℕ} (B : Finset (Fin m)) {G : Type*} [AddCommMonoid G]
    (f : Fin m → G) :
    ∑ r ∈ B, f r = ∑ t : Fin B.card, f (B.orderEmbOfFin rfl t) := by
  rw [← Finset.sum_image (f := f) (g := B.orderEmbOfFin rfl)
    (fun x _ y _ hxy ↦ (B.orderEmbOfFin rfl).injective hxy)]
  congr 1; ext x; simp

private lemma tupleMult_eq_zero_of_lt_tupleGap {a : ℕ → ℕ} {L₄ : ℕ → ℕ} (hL₄_mono : Monotone L₄)
    (hsplit : ∀ (m : ℕ) (ε : Fin m → ℤ) (idx : Fin m → ℕ),
      (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, 1 ≤ idx r) →
      ∀ (J₁ J₂ : Finset (Fin m)), Disjoint J₁ J₂ → J₁ ∪ J₂ = Finset.univ →
        (∀ r₁ ∈ J₁, ∀ r₂ ∈ J₂, idx r₁ + L₄ m < idx r₂) →
        ∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 →
        (∑ r ∈ J₁, ε r * (a (idx r) : ℤ) = 0 ∧ ∑ r ∈ J₂, ε r * (a (idx r) : ℤ) = 0))
    {m : ℕ} (idx : Fin m → ℕ) (ε : Fin m → Bool)
    (hidx : ∀ r, 1 ≤ idx r) (hgap : L₄ m < tupleGap idx) :
    tupleMult a idx ε = 0 := by
  classical
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hdisj, huniv, hsep⟩ := exists_partition_of_lt_tupleGap idx hgap
  have hsplit_block : ∀ B : Finset (Fin m), signedBlockSum a B idx ε = 0 →
      signedBlockSum a (B ∩ J₁) idx ε = 0 ∧ signedBlockSum a (B ∩ J₂) idx ε = 0 := by
    intro B hB0
    let e : Fin B.card ↪o Fin m := B.orderEmbOfFin rfl
    let ε_B : Fin B.card → ℤ := fun t ↦ if ε (e t) then 1 else -1
    let idx_B : Fin B.card → ℕ := fun t ↦ idx (e t)
    let J₁_B : Finset (Fin B.card) := Finset.univ.filter (fun t ↦ e t ∈ J₁)
    let J₂_B : Finset (Fin B.card) := Finset.univ.filter (fun t ↦ e t ∈ J₂)
    have himg : Finset.univ.image e = B := by ext x; simp [e]
    have hsum_all : ∑ t : Fin B.card, ε_B t * (a (idx_B t) : ℤ) = 0 := by
      rw [← hB0, signedBlockSum_def]
      exact (sum_orderEmb_fun B fun r ↦ (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ)).symm
    have hdisj_B : Disjoint J₁_B J₂_B := Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      simp only [J₁_B, J₂_B, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact Finset.disjoint_left.mp hdisj ht₁ ht₂
    have huniv_B : J₁_B ∪ J₂_B = Finset.univ := by
      ext t; simp only [J₁_B, J₂_B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact Finset.mem_union.mp (huniv ▸ Finset.mem_univ (e t))
    have hsep_B : ∀ t₁ ∈ J₁_B, ∀ t₂ ∈ J₂_B, idx_B t₁ + L₄ B.card < idx_B t₂ := by
      intro t₁ ht₁ t₂ ht₂
      simp only [J₁_B, J₂_B, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have hL := hL₄_mono (le_trans (Finset.card_le_univ B) (Fintype.card_fin m).le)
      have hst := hsep (e t₁) ht₁ (e t₂) ht₂
      dsimp [idx_B]; omega
    obtain ⟨h1, h2⟩ := hsplit B.card ε_B idx_B (fun t ↦ by cases ε (e t) <;> simp [ε_B])
      (fun t ↦ hidx (e t)) J₁_B J₂_B hdisj_B huniv_B hsep_B hsum_all
    have hsub_eq (J : Finset (Fin m)) :
        signedBlockSum a (B ∩ J) idx ε =
          ∑ t ∈ Finset.univ.filter (fun t ↦ e t ∈ J), ε_B t * (a (idx_B t) : ℤ) := by
      have himg_J : (Finset.univ.filter (fun t : Fin B.card ↦ e t ∈ J)).image e = B ∩ J := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        refine ⟨?_, fun ⟨hxB, hxJ⟩ ↦ ?_⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem B rfl t, ht⟩
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxB); exact ⟨t, hxJ, rfl⟩
      rw [signedBlockSum_def, ← himg_J,
        Finset.sum_image (f := fun r ↦ (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ))
          (fun x _ y _ hxy ↦ e.injective hxy)]
    exact ⟨(hsub_eq J₁).trans h1, (hsub_eq J₂).trans h2⟩
  let Q : Finpartition (Finset.univ : Finset (Fin m)) :=
    Finpartition.splitPartition Finset.univ J₁ hJ₁ (Finset.subset_univ _)
  have hcompl : (Finset.univ : Finset (Fin m)) \ J₁ = J₂ := by
    ext r; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hr ↦ (Finset.mem_union.mp (huniv ▸ Finset.mem_univ r)).resolve_left hr,
      fun hr ↦ Finset.disjoint_right.mp hdisj hr⟩
  have hQ_parts : Q.parts = {J₁, J₂} := by
    simpa [Q, hcompl] using Finpartition.parts_splitPartition (s := Finset.univ) (C := J₁)
      (hC := hJ₁) (hCs := Finset.subset_univ _) (hcompl ▸ hJ₂)
  have hJ₁_ne_J₂ : J₁ ≠ J₂ := fun heq ↦ by
    obtain ⟨r, hr⟩ := hJ₁; exact Finset.disjoint_left.mp hdisj hr (heq ▸ hr)
  have hQ_ne_top : Q ≠ ⊤ := (Finpartition.lt_top_of_two_le_card_parts Q (by
    rw [hQ_parts, Finset.card_pair hJ₁_ne_J₂])).ne
  have hmin_le : ∀ P₀ ∈ IncidenceAlgebra.minElems (zeroSumPartitions a idx ε), P₀ ≤ Q := by
    intro P₀ hP₀
    obtain ⟨hP₀U, hP₀min⟩ := IncidenceAlgebra.mem_minElems_iff.mp hP₀
    rw [mem_zeroSumPartitions_iff] at hP₀U
    intro B hB
    by_contra hnot
    push Not at hnot
    obtain ⟨r₂, hr₂B, hr₂not⟩ := Finset.not_subset.mp fun h ↦ hnot J₁ (hQ_parts ▸ by simp) h
    have hr₂J₂ : r₂ ∈ J₂ := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ r₂)).resolve_left hr₂not
    obtain ⟨r₁, hr₁B, hr₁not⟩ := Finset.not_subset.mp fun h ↦ hnot J₂ (hQ_parts ▸ by simp) h
    have hr₁J₁ : r₁ ∈ J₁ := (Finset.mem_union.mp (huniv ▸ Finset.mem_univ r₁)).resolve_right hr₁not
    have hBJ₁_ne : (B ∩ J₁).Nonempty := ⟨r₁, Finset.mem_inter.mpr ⟨hr₁B, hr₁J₁⟩⟩
    have hBJ₂_ne : (B ∩ J₂).Nonempty := ⟨r₂, Finset.mem_inter.mpr ⟨hr₂B, hr₂J₂⟩⟩
    have hdisj_B : Disjoint (B ∩ J₁) (B ∩ J₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion_B : (B ∩ J₁) ∪ (B ∩ J₂) = B := by
      rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hnotMem₁ : B ∩ J₁ ∉ P₀.parts := fun hmem ↦ by
      have heq := P₀.eq_of_mem_parts hmem hB (Finset.mem_inter.mpr ⟨hr₁B, hr₁J₁⟩) hr₁B
      rw [← heq] at hr₂B; exact hr₂not (Finset.mem_inter.mp hr₂B).2
    have hdisj_erase : Disjoint B ((P₀.parts.erase B).sup id) :=
      P₀.supIndep (Finset.erase_subset B P₀.parts) hB (Finset.notMem_erase B P₀.parts)
    let σ : Finpartition (Finset.univ : Finset (Fin m)) :=
      { parts := insert (B ∩ J₁) (insert (B ∩ J₂) (P₀.parts.erase B))
        supIndep := by
          refine ((P₀.supIndep.subset (Finset.erase_subset B P₀.parts)).insert ?_).insert ?_
          · exact hdisj_erase.mono_left Finset.inter_subset_left
          · rw [Finset.sup_insert, id_eq]
            exact disjoint_sup_right.mpr ⟨hdisj_B, hdisj_erase.mono_left Finset.inter_subset_left⟩
        sup_parts := by
          have hins :
              (insert B (P₀.parts.erase B)).biUnion id = B ∪ (P₀.parts.erase B).biUnion id :=
            Finset.biUnion_insert
          rw [Finset.sup_eq_biUnion, Finset.biUnion_insert, Finset.biUnion_insert, id_eq, id_eq,
            ← Finset.union_assoc, hunion_B, ← hins, Finset.insert_erase hB,
            ← Finset.sup_eq_biUnion, P₀.sup_parts]
        bot_notMem := by
          simp only [Finset.mem_insert, Finset.mem_erase, Finset.bot_eq_empty, not_or]
          exact ⟨hBJ₁_ne.ne_empty.symm, hBJ₂_ne.ne_empty.symm, fun h ↦ P₀.bot_notMem h.2⟩ }
    have hσ_mem : σ ∈ zeroSumPartitions a idx ε := by
      rw [mem_zeroSumPartitions_iff]
      intro C hC; simp only [σ, Finset.mem_insert, Finset.mem_erase] at hC
      rcases hC with rfl | rfl | ⟨_, hCP⟩
      · exact (hsplit_block B (hP₀U B hB)).1
      · exact (hsplit_block B (hP₀U B hB)).2
      · exact hP₀U C hCP
    have hσ_le : σ ≤ P₀ := by
      intro C hC; simp only [σ, Finset.mem_insert, Finset.mem_erase] at hC
      rcases hC with rfl | rfl | ⟨_, hCP⟩
      · exact ⟨B, hB, Finset.inter_subset_left⟩
      · exact ⟨B, hB, Finset.inter_subset_left⟩
      · exact ⟨C, hCP, Finset.Subset.rfl⟩
    exact hnotMem₁ (hP₀min σ hσ_mem hσ_le ▸ Finset.mem_insert_self _ _)
  rw [tupleMult_def]
  exact IncidenceAlgebra.sum_mu_top_eq_zero_of_forall_minElems_le
    (isUpperSet_zeroSumPartitions a idx ε) hQ_ne_top hmin_le

private lemma exists_threshold_signedBlockSum_iff_pow_eta {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d}
    {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ} (h : HasDominantRootRepr a d hd P lam c η)
    (m ℓ : ℕ) :
    ∃ K : ℕ, ∀ (idx : Fin m → ℕ) (ε : Fin m → Bool) (B : Finset (Fin m)),
      (∀ r, K < idx r) → tupleGap idx ≤ ℓ →
      (signedBlockSum a B idx ε = 0 ↔
        ∑ r ∈ B, (if ε r then (1 : ℝ) else -1) * η ^ idx r = 0) := by
  classical
  have hK : ∀ (k : ℕ), 1 ≤ k → k ≤ m → ∃ K₂ : ℕ, ∀ (ε' : Fin k → ℤ) (idx' : Fin k → ℕ),
      (∀ r, ε' r = 1 ∨ ε' r = -1) → (∀ r, 1 ≤ idx' r) → (∀ r, K₂ ≤ idx' r) →
      tupleGap idx' ≤ m * ℓ →
      (∑ r : Fin k, ε' r * (a (idx' r) : ℤ) = 0 → ∑ r : Fin k, (ε' r : ℝ) * η ^ idx' r = 0) :=
    fun k hk _ ↦ let ⟨_, K₂, hK₂⟩ := h.exists_bounded_gap_dichotomy hk (m * ℓ)
      ⟨K₂, fun ε' idx' hε' hidx1 hidxK hgap ↦ (hK₂ ε' idx' hε' hidx1 hidxK hgap).1⟩
  let K : ℕ := (Finset.Icc 1 m).attach.sup fun k ↦
    (hK k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2).choose
  refine ⟨K, fun idx ε B hidx hgap ↦ ?_⟩
  by_cases hB : B.Nonempty
  · let e : Fin B.card ↪o Fin m := B.orderEmbOfFin rfl
    let ε_B : Fin B.card → ℤ := fun t ↦ if ε (e t) then 1 else -1
    let idx_B : Fin B.card → ℕ := fun t ↦ idx (e t)
    have hcard1 : 1 ≤ B.card := hB.card_pos
    have hcardm : B.card ≤ m := le_trans (Finset.card_le_univ B) (by simp)
    have hidx1 : ∀ t, 1 ≤ idx_B t := fun t ↦ by have := hidx (e t); dsimp [idx_B]; omega
    have hidxK : ∀ t, (hK B.card hcard1 hcardm).choose ≤ idx_B t := fun t ↦ by
      have hle := Finset.le_sup (f := fun k : Finset.Icc 1 m ↦
        (hK k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2).choose)
        (Finset.mem_attach _ ⟨B.card, Finset.mem_Icc.mpr ⟨hcard1, hcardm⟩⟩)
      have := hidx (e t); dsimp [idx_B, K] at hle ⊢; omega
    have hgapB : tupleGap idx_B ≤ m * ℓ :=
      le_trans (tupleGap_subtype_le idx B) (Nat.mul_le_mul_left m hgap)
    have hsumZ : signedBlockSum a B idx ε = ∑ t : Fin B.card, ε_B t * (a (idx_B t) : ℤ) := by
      rw [signedBlockSum_def]
      exact sum_orderEmb_fun B fun r ↦ (if ε r then (1 : ℤ) else -1) * (a (idx r) : ℤ)
    have hsumR : (∑ r ∈ B, (if ε r then (1 : ℝ) else -1) * η ^ idx r) =
        ∑ t : Fin B.card, (ε_B t : ℝ) * η ^ idx_B t := by
      rw [sum_orderEmb_fun B fun r ↦ (if ε r then (1 : ℝ) else -1) * η ^ idx r]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [e, ε_B, idx_B]; cases ε (B.orderEmbOfFin rfl t) <;> simp
    rw [hsumZ, hsumR]
    exact ⟨(hK B.card hcard1 hcardm).choose_spec ε_B idx_B
        (fun t ↦ by cases ε (e t) <;> simp [ε_B]) hidx1 hidxK hgapB,
      fun hη0 ↦ h.sum_eq_zero_of_pow_sum_eq_zero ε_B idx_B hidx1 hη0⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB; simp

private lemma tupleMult_add_const_eq (a : ℕ → ℕ) {η : ℝ} (hη_pos : 0 < η) {m ℓ K : ℕ}
    (hK : ∀ (idx : Fin m → ℕ) (ε : Fin m → Bool) (B : Finset (Fin m)),
      (∀ r, K < idx r) → tupleGap idx ≤ ℓ →
      (signedBlockSum a B idx ε = 0 ↔
        ∑ r ∈ B, (if ε r then (1 : ℝ) else -1) * η ^ idx r = 0))
    (Δ : Fin m → ℕ) (hgap : tupleGap Δ ≤ ℓ) (ε : Fin m → Bool) {s : ℕ} (hs : K < s) :
    tupleMult a (fun r ↦ s + Δ r) ε = tupleMult a (fun r ↦ (K + 1) + Δ r) ε := by
  have heq_parts :
      zeroSumPartitions a (fun r ↦ s + Δ r) ε =
        zeroSumPartitions a (fun r ↦ (K + 1) + Δ r) ε := by
    ext Q; simp only [mem_zeroSumPartitions_iff]; refine forall₂_congr fun B _ ↦ ?_
    rw [hK _ ε B (fun r ↦ by omega) (by rw [tupleGap_add_const]; exact hgap),
      hK _ ε B (fun r ↦ by omega) (by rw [tupleGap_add_const]; exact hgap)]
    have hfac (t : ℕ) : (∑ r ∈ B, (if ε r then (1 : ℝ) else -1) * η ^ (t + Δ r)) =
        η ^ t * ∑ r ∈ B, (if ε r then (1 : ℝ) else -1) * η ^ Δ r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
    rw [hfac s, hfac (K + 1), mul_eq_zero, mul_eq_zero,
      or_iff_right (pow_ne_zero s hη_pos.ne'), or_iff_right (pow_ne_zero (K + 1) hη_pos.ne')]
  rw [tupleMult_def, tupleMult_def, heq_parts]

private lemma sum_signedTuples_eq_eventually_linear {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d} {P : ℤ[X]}
    {lam c : Fin d → ℂ} {η : ℝ} (h : HasDominantRootRepr a d hd P lam c η)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ w b : ℤ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∑ T ∈ signedTuples m n, tupleMult a T.1 T.2 = w * (n : ℤ) + b := by
  classical
  obtain ⟨L₄, hL₄_mono, hsplit⟩ := h.exists_large_gap_split_partition
  obtain ⟨K, hK⟩ := exists_threshold_signedBlockSum_iff_pow_eta h m (L₄ m)
  let minIdx : (Fin m → ℕ) → ℕ :=
    fun idx ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) idx
  let maxIdx : (Fin m → ℕ) → ℕ := fun idx ↦ Finset.univ.sup idx
  let n₀ : ℕ := K + m * L₄ m
  let B' : ℤ :=
    ∑ T ∈ (signedTuples m n₀).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ minIdx T.1 ≤ K),
      tupleMult a T.1 T.2
  let D_m : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (m * L₄ m + 1)).filter
      (fun Δ ↦ minIdx Δ = 0 ∧ tupleGap Δ ≤ L₄ m)
  let P_m : Finset ((Fin m → ℕ) × (Fin m → Bool)) := D_m ×ˢ Finset.univ
  let w : ℤ := ∑ p ∈ P_m, tupleMult a (fun r ↦ (K + 1) + p.1 r) p.2
  let B'' : ℤ :=
    ∑ p ∈ P_m, -(((K + maxIdx p.1 : ℕ) : ℤ) * tupleMult a (fun r ↦ (K + 1) + p.1 r) p.2)
  refine ⟨w, B' + B'', n₀, fun n hn ↦ ?_⟩
  have hstep1 :
      ∑ T ∈ signedTuples m n, tupleMult a T.1 T.2 =
        ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m), tupleMult a T.1 T.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (signedTuples m n) (fun T ↦ tupleGap T.1 ≤ L₄ m)]
    have hzero :
        ∑ T ∈ (signedTuples m n).filter (fun T ↦ ¬ tupleGap T.1 ≤ L₄ m), tupleMult a T.1 T.2 =
          0 := Finset.sum_eq_zero fun T hT ↦ by
      obtain ⟨hTm, hgap⟩ := Finset.mem_filter.mp hT
      exact tupleMult_eq_zero_of_lt_tupleGap hL₄_mono hsplit T.1 T.2
        (fun r ↦ (mem_signedTuples_iff.mp hTm r).1) (Nat.lt_of_not_ge hgap)
    rw [hzero, add_zero]
  have hsplit_K :
      ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m), tupleMult a T.1 T.2 =
        ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ minIdx T.1 ≤ K),
          tupleMult a T.1 T.2 +
        ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ K < minIdx T.1),
          tupleMult a T.1 T.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
        ((signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m)) (fun T ↦ minIdx T.1 ≤ K),
      Finset.filter_filter, Finset.filter_filter]
    congr 2; ext T; simp only [Finset.mem_filter, not_le]
  have hsmall :
      ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ minIdx T.1 ≤ K),
          tupleMult a T.1 T.2 = B' := by
    refine Finset.sum_congr (Finset.ext fun T ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, mem_signedTuples_iff]
    exact ⟨fun ⟨hTn, hgap, hmin⟩ ↦ ⟨fun r ↦ ⟨(hTn r).1, le_trans
        (entry_le_min_add_mul_tupleGap hm T.1 hgap r) (Nat.add_le_add_right hmin _)⟩, hgap, hmin⟩,
      fun ⟨hTn₀, hgap, hmin⟩ ↦ ⟨fun r ↦ ⟨(hTn₀ r).1, le_trans (hTn₀ r).2 hn⟩, hgap, hmin⟩⟩
  have hlarge :
      ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ K < minIdx T.1),
          tupleMult a T.1 T.2 = w * (n : ℤ) + B'' := by
    let S_n : Finset ((p : (Fin m → ℕ) × (Fin m → Bool)) × ℕ) :=
      P_m.sigma fun p ↦ Finset.Ioc K (n - maxIdx p.1)
    have hbij :
        ∑ x ∈ S_n, tupleMult a (fun r ↦ x.2 + x.1.1 r) x.1.2 =
          ∑ T ∈ (signedTuples m n).filter (fun T ↦ tupleGap T.1 ≤ L₄ m ∧ K < minIdx T.1),
            tupleMult a T.1 T.2 := by
      refine Finset.sum_bij (fun x _ ↦ (fun r ↦ x.2 + x.1.1 r, x.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hp, hs⟩
        obtain ⟨hΔ_range, hΔ_min, hΔ_gap⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
        obtain ⟨hs_gt, hs_le⟩ := Finset.mem_Ioc.mp hs
        have hΔ_le : ∀ r, x.1.1 r ≤ maxIdx x.1.1 := fun r ↦ Finset.le_sup (Finset.mem_univ r)
        have hmax_le : maxIdx x.1.1 ≤ m * L₄ m := Finset.sup_le fun r _ ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hΔ_range r))
        have hmax_n : maxIdx x.1.1 ≤ n := le_trans hmax_le (le_trans (Nat.le_add_left _ K) hn)
        have h1 : ∀ r, 1 ≤ x.2 + x.1.1 r := fun r ↦ by omega
        have hle_n : x.2 + maxIdx x.1.1 ≤ n := by omega
        refine Finset.mem_filter.mpr ⟨mem_signedTuples_iff.mpr fun r ↦
          ⟨h1 r, le_trans (Nat.add_le_add_left (hΔ_le r) x.2) hle_n⟩, ?_, ?_⟩
        · dsimp only; rw [tupleGap_add_const]; exact hΔ_gap
        · dsimp only [minIdx] at hΔ_min ⊢; rw [inf'_add_const hm x.2 x.1.1, hΔ_min, add_zero]
          exact hs_gt
      · intro x₁ hx₁ x₂ hx₂ heq
        have hmin₁ : minIdx x₁.1.1 = 0 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₁).1).1).2.1
        have hmin₂ : minIdx x₂.1.1 = 0 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₂).1).1).2.1
        obtain ⟨hidx_eq, hε_eq⟩ := Prod.mk.inj heq
        have hs_eq : x₁.2 = x₂.2 := by
          have := congrArg minIdx hidx_eq
          dsimp only [minIdx] at this hmin₁ hmin₂
          rw [inf'_add_const hm, inf'_add_const hm, hmin₁, hmin₂, add_zero, add_zero] at this
          exact this
        have hΔ_eq : x₁.1.1 = x₂.1.1 := funext fun r ↦ by have := congrFun hidx_eq r; omega
        exact Sigma.ext (Prod.ext hΔ_eq hε_eq) (heq_of_eq hs_eq)
      · intro T hT
        obtain ⟨hTm, hgap, hmin⟩ := Finset.mem_filter.mp hT
        let s := minIdx T.1
        let Δ : Fin m → ℕ := fun r ↦ T.1 r - s
        have hle_T : ∀ r, s ≤ T.1 r := fun r ↦ Finset.inf'_le T.1 (Finset.mem_univ r)
        have hadd_T : (fun r ↦ s + Δ r) = T.1 := funext fun r ↦ Nat.add_sub_of_le (hle_T r)
        have hΔ_min : minIdx Δ = 0 := by
          have h1 : s + minIdx Δ = minIdx (fun r ↦ s + Δ r) := (inf'_add_const hm s Δ).symm
          rw [hadd_T] at h1; change s + minIdx Δ = s at h1; omega
        have hΔ_gap : tupleGap Δ ≤ L₄ m := by
          have := tupleGap_add_const s Δ; rw [hadd_T] at this; exact this ▸ hgap
        have hΔ_mem : Δ ∈ D_m := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_range.mpr ?_,
            hΔ_min, hΔ_gap⟩
          have hbound := entry_le_min_add_mul_tupleGap hm Δ hΔ_gap r
          change Δ r ≤ minIdx Δ + m * L₄ m at hbound; rw [hΔ_min, zero_add] at hbound; omega
        have hmax_le : s + maxIdx Δ ≤ n := by
          obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup Finset.univ
            (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) Δ
          have hle_n : T.1 r₀ ≤ n := (mem_signedTuples_iff.mp hTm r₀).2
          have hsup_eq : maxIdx Δ = Δ r₀ := hr₀
          rw [hsup_eq]; dsimp [Δ]; have := hle_T r₀; omega
        have hs_le' : s ≤ n - maxIdx Δ := by omega
        refine ⟨⟨(Δ, T.2), s⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hΔ_mem, Finset.mem_univ _⟩,
            Finset.mem_Ioc.mpr ⟨hmin, hs_le'⟩⟩,
          Prod.ext hadd_T rfl⟩
    rw [← hbij, Finset.sum_sigma]
    have hinner : ∀ p ∈ P_m,
        ∑ s ∈ Finset.Ioc K (n - maxIdx p.1), tupleMult a (fun r ↦ s + p.1 r) p.2 =
          tupleMult a (fun r ↦ (K + 1) + p.1 r) p.2 * (n : ℤ) +
            -(((K + maxIdx p.1 : ℕ) : ℤ) * tupleMult a (fun r ↦ (K + 1) + p.1 r) p.2) := by
      intro p hp
      obtain ⟨hΔ_range, _, hΔ_gap⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
      have hmax_le : maxIdx p.1 ≤ m * L₄ m := Finset.sup_le fun r _ ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hΔ_range r))
      have hconst : ∀ s ∈ Finset.Ioc K (n - maxIdx p.1),
          tupleMult a (fun r ↦ s + p.1 r) p.2 = tupleMult a (fun r ↦ (K + 1) + p.1 r) p.2 :=
        fun s hs ↦ tupleMult_add_const_eq a h.eta_pos hK p.1 hΔ_gap p.2 (Finset.mem_Ioc.mp hs).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have hsub_cast : (((n - maxIdx p.1) - K : ℕ) : ℤ) = (n : ℤ) - ((K + maxIdx p.1 : ℕ) : ℤ) := by
        have hle_n : K + maxIdx p.1 ≤ n := le_trans (Nat.add_le_add_left hmax_le K) hn
        omega
      rw [hsub_cast]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hstep1, hsplit_K, hsmall, hlarge]; ring

/-- **Eventual linearity of cumulants for dominant-root recursive sequences**: for any positive
integer sequence `a : ℕ → ℕ` admitting a dominant-root Binet representation
`HasDominantRootRepr a d hd P lam c η` and any order $m \ge 1$, the cumulants $\kappa_m(S_n)$
become eventually linear in $n$: there exist integers $w_m, b_m \in \mathbb{Z}$ and
$n_1 \in \mathbb{N}$ such that $\kappa_m(S_n) = 2^{-m}(w_m n + b_m)$ for all $n > n_1$. -/
theorem exists_eventually_linear_cumulant_of_hasDominantRootRepr {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d}
    {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ} (h : HasDominantRootRepr a d hd P lam c η)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) := by
  obtain ⟨w, b, n₀, hlin⟩ := sum_signedTuples_eq_eventually_linear h hm
  refine ⟨w, b, n₀, fun n hn ↦ ?_⟩
  rw [cumulant_lacunarySum_eq a hm n]
  have hsum : (∑ T ∈ signedTuples m n, (tupleMult a T.1 T.2 : ℝ)) =
      (w : ℝ) * (n : ℝ) + (b : ℝ) := by
    have hcast : (∑ T ∈ signedTuples m n, (tupleMult a T.1 T.2 : ℝ)) =
        ((∑ T ∈ signedTuples m n, tupleMult a T.1 T.2 : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, hlin n hn.le]
    push_cast
    ring
  rw [hsum, zpow_neg, zpow_natCast, one_div]

/-- Division form of eventual cumulant linearity for dominant-root recursive sequences:
$\kappa_m(S_n) = (w_m n + b_m) / 2^m$ for all $n > n_1$. -/
theorem exists_eventually_linear_cumulant_div {a : ℕ → ℕ} {d : ℕ}
    {hd : 0 < d} {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ}
    (h : HasDominantRootRepr a d hd P lam c η) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
        ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) / (2 : ℝ) ^ m := by
  obtain ⟨w_m, b_m, n₁, hlin⟩ := exists_eventually_linear_cumulant_of_hasDominantRootRepr h hm
  refine ⟨w_m, b_m, n₁, fun n hn ↦ ?_⟩
  rw [hlin n hn, zpow_neg, zpow_natCast, inv_mul_eq_div]

/-- Eventual linearity of cumulants $\kappa_m(S_n)$ for the Fibonacci sequence `Nat.fib`. -/
theorem exists_eventually_linear_cumulant_fib {m : ℕ} (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum Nat.fib n) m (uniformMeasure 0 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) :=
  exists_eventually_linear_cumulant_of_hasDominantRootRepr hasDominantRootRepr_fib hm

/-- Eventual linearity of cumulants $\kappa_m(S_n)$ for the Lucas sequence `lucas`. -/
theorem exists_eventually_linear_cumulant_lucas {m : ℕ} (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum lucas n) m (uniformMeasure 0 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) :=
  exists_eventually_linear_cumulant_of_hasDominantRootRepr hasDominantRootRepr_lucas hm

/-- Eventual linearity of cumulants $\kappa_m(S_n)$ for geometric sequences $a_k = c \cdot b^k$
with $c \ge 1$ and $b \ge 2$. -/
theorem exists_eventually_linear_cumulant_geom {c b : ℕ} (hc : 1 ≤ c) (hb : 2 ≤ b) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum (fun k ↦ c * b ^ k) n) m (uniformMeasure 0 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) :=
  exists_eventually_linear_cumulant_of_hasDominantRootRepr (hasDominantRootRepr_geom hc hb) hm

/-- **Eventual cumulant linearity under irreducibility over $\mathbb{Q}$**: variant for an
arbitrary (not necessarily primitive) integer-coefficient polynomial `P : ℤ[X]` whose image in
`ℚ[X]` is irreducible. -/
theorem exists_eventually_linear_cumulant_of_irreducible_rat {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d}
    {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ}
    (hpos : ∀ k ≥ 1, 0 < a k) (hIrrQ : Irreducible (P.map (Int.castRingHom ℚ)))
    (hdeg : P.natDegree = d) (hroots : ∀ j : Fin d, Polynomial.aeval (lam j) P = 0)
    (hrepr : ∀ k ≥ 1, (a k : ℂ) = ∑ j : Fin d, c j * lam j ^ k)
    (hη1 : 1 < η) (hlam0 : lam ⟨0, hd⟩ = (η : ℂ)) (hdom : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → ‖lam j‖ < η)
    (hc0 : c ⟨0, hd⟩ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w_m b_m : ℤ, ∃ n₁ : ℕ, ∀ n : ℕ, n₁ < n →
      ProbabilityTheory.cumulant (lacunarySum a n) m (uniformMeasure 0 1) =
        (2 : ℝ) ^ (-(m : ℤ)) * ((w_m : ℝ) * (n : ℝ) + (b_m : ℝ)) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hcont0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP0
  have hprim : P.primPart.IsPrimitive := Polynomial.isPrimitive_primPart P
  have hmul : P = Polynomial.C P.content * P.primPart := P.eq_C_content_mul_primPart
  have hmap_mul : P.map (Int.castRingHom ℚ) =
      (Polynomial.C (P.content : ℚ)) * (P.primPart.map (Int.castRingHom ℚ)) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hmul
    simpa [Polynomial.map_mul, Polynomial.map_C] using h
  have hunit : IsUnit (Polynomial.C (P.content : ℚ)) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (Int.cast_ne_zero.mpr hcont0))
  have hIrrPrimQ : Irreducible (P.primPart.map (Int.castRingHom ℚ)) := by
    rw [hmap_mul] at hIrrQ
    exact (associated_unit_mul_left _ _ hunit).irreducible hIrrQ
  have hIrrPrim : Irreducible P.primPart :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr hIrrPrimQ
  have hdegPrim : P.primPart.natDegree = d := by
    rw [← hdeg]; exact Polynomial.natDegree_primPart P
  have hrootsPrim : ∀ j : Fin d, Polynomial.aeval (lam j) P.primPart = 0 := fun j ↦ by
    have h := congrArg (Polynomial.aeval (lam j)) hmul
    rw [map_mul, Polynomial.aeval_C, eq_intCast, hroots j] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Int.cast_ne_zero.mpr hcont0)
  exact exists_eventually_linear_cumulant_of_hasDominantRootRepr
    ⟨hpos, hIrrPrim, hdegPrim, hrootsPrim, hrepr, hη1, hlam0, hdom, hc0⟩ hm

end TheoremC

end Papers.arxiv_2512_15501
