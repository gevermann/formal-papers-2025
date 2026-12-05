module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Infinite topological
   entropy, positive mean dimension, and factors of subshifts", arXiv:2504.11040v1,
   https://arxiv.org/abs/2504.11040v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.FullShiftFactor

/-!
# Definitions and Phase Structure of Subshifts of Block Type (`arXiv:2504.11040`, §1–§2)

This module formalizes the definitions and basic phase-decomposition structure from Section 1 and
Section 2 of Lei Jin and Yixiao Qiao, *"Infinite topological entropy, positive mean dimension, and
factors of subshifts"* (`arXiv:2504.11040v1`):

1. **Block extraction and phase sets (`main.tex:34, 62`)**:
   - `extractBlock q r x k`: the $q$-tuple $(x_{kq + j - r})_{0 \le j < q} \in K^q$.
   - `blockPhaseSet q B r`: the phase-$r$ closed subset
     $X_r = \{x \in K^\mathbb{Z} : (x_{kq + j - r})_{0 \le j < q} \in B,\;\forall k\}$.
   - `blockBaseSet q B`: the base set $X_0 = \mathrm{blockPhaseSet}\,q\,B\,0$.
   - `blockSubshiftSet q B`: the subshift of block type
     $X = \{p \in K^\mathbb{Z} : \exists t \in \mathbb{Z},\;\sigma^t(p) \in X_0\}
     = \bigcup_{r=0}^{q-1} X_r$.
2. **Restricted shift dynamics and phase homeomorphism (`main.tex:34, 74–78`)**:
   - `blockSubshift q B` and `blockSubshiftHomeomorph q B`: restriction of the two-sided full shift
     $\sigma$ to $X$.
   - `blockPhaseIterateMap q B r`: restriction of $\sigma^q$ to $X_r$.
   - `blockPhaseHomeomorph hq B r` and `isTopologicallyConjugate_blockPhaseIterateMap`: topological
     conjugacy between $(X_r, \sigma^q)$ and the full shift $(B^\mathbb{Z}, \sigma_B)$ over the
     block alphabet $B$.
   - `hasCompletelyPositiveMeanDim_blockPhaseIterateMap` and
     `hasCompletelyInfiniteEntropy_blockPhaseIterateMap`: deduction via Li's theorem (`[Li13,
     Theorem 7.5]`, `Dynamics.hasCompletelyPositiveMeanDim_twoSidedShift`) that $(X_r, \sigma^q)$
     has completely positive mean dimension and completely infinite topological entropy whenever $B$
     is a path-connected closed nonempty subset of $K^q$.
-/

public section

open Dynamics Filter Function Set Topology
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2504_11040

universe u

variable {K : Type u}

/-! ### Block extraction and phase sets -/

/-- The $k$-th $q$-block of a bi-infinite sequence $x \in K^\mathbb{Z}$ at phase offset
$r \in \mathbb{Z}$, given by $j \mapsto x_{kq + j - r}$ for $j \in \mathrm{Fin}\,q$. -/
def extractBlock (q : ℕ) (r : ℤ) (x : ℤ → K) (k : ℤ) : Fin q → K :=
  fun j ↦ x (k * (q : ℤ) + (j.1 : ℤ) - r)

/-- Definitional formula for `extractBlock`. -/
theorem extractBlock_def (q : ℕ) (r : ℤ) (x : ℤ → K) (k : ℤ) :
    extractBlock q r x k = fun j : Fin q ↦ x (k * (q : ℤ) + (j.1 : ℤ) - r) := by rfl

/-- Evaluation of `extractBlock` at coordinate $j \in \mathrm{Fin}\,q$. -/
@[simp, grind =]
theorem extractBlock_apply (q : ℕ) (r : ℤ) (x : ℤ → K) (k : ℤ) (j : Fin q) :
    extractBlock q r x k j = x (k * (q : ℤ) + (j.1 : ℤ) - r) := by rfl

/-- Continuity of `extractBlock q r · k : (ℤ → K) → (Fin q → K)`. -/
theorem continuous_extractBlock [TopologicalSpace K] (q : ℕ) (r k : ℤ) :
    Continuous (fun x : ℤ → K ↦ extractBlock q r x k) :=
  continuous_pi fun j ↦ continuous_apply (k * (q : ℤ) + (j.1 : ℤ) - r)

/-- Action of $\sigma^t$ (`(twoSidedShift K ^ t)`) on `extractBlock`. -/
theorem extractBlock_twoSidedShift_zpow [TopologicalSpace K] (q : ℕ) (r t : ℤ)
    (x : ℤ → K) (k : ℤ) :
    extractBlock q r ((twoSidedShift K ^ t) x) k = extractBlock q (r - t) x k := by
  ext j
  simp only [extractBlock_apply, twoSidedShift_zpow_apply]
  congr 1
  ring

/-- Action of a single shift $\sigma$ (`twoSidedShift K`) on `extractBlock`. -/
theorem extractBlock_twoSidedShift [TopologicalSpace K] (q : ℕ) (r : ℤ)
    (x : ℤ → K) (k : ℤ) :
    extractBlock q r (twoSidedShift K x) k = extractBlock q (r - 1) x k := by
  ext j
  simp only [extractBlock_apply, twoSidedShift_apply]
  congr 1
  ring

/-- Action of $\sigma^n$ (`(⇑(twoSidedShift K))^[n]`) on `extractBlock`. -/
theorem extractBlock_twoSidedShift_iterate [TopologicalSpace K] (q : ℕ) (r : ℤ) (n : ℕ)
    (x : ℤ → K) (k : ℤ) :
    extractBlock q r ((⇑(twoSidedShift K))^[n] x) k = extractBlock q (r - (n : ℤ)) x k := by
  ext j
  simp only [extractBlock_apply, twoSidedShift_iterate_apply]
  congr 1
  ring

/-- Shifting phase offset $r$ by $m q$ reindexes the block index $k$ to $k - m$. -/
theorem extractBlock_add_mul_natCast (q : ℕ) (r m : ℤ) (x : ℤ → K) (k : ℤ) :
    extractBlock q (r + m * (q : ℤ)) x k = extractBlock q r x (k - m) := by
  ext j
  simp only [extractBlock_apply]
  congr 1
  ring

/-- Applying $\sigma^q$ shifts the block index $k$ of `extractBlock q r` to $k + 1$. -/
theorem extractBlock_twoSidedShift_iterate_blockLen [TopologicalSpace K] (q : ℕ) (r : ℤ)
    (x : ℤ → K) (k : ℤ) :
    extractBlock q r ((⇑(twoSidedShift K))^[q] x) k = extractBlock q r x (k + 1) := by
  ext j
  simp only [extractBlock_apply, twoSidedShift_iterate_apply]
  congr 1
  ring

/-- The phase-$r$ block subset $X_r \subseteq K^\mathbb{Z}$ associated with $(q, B)$, consisting of
all sequences $x \in K^\mathbb{Z}$ whose $q$-blocks at phase offset $r$ all belong to $B$. -/
def blockPhaseSet (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) : Set (ℤ → K) :=
  {x : ℤ → K | ∀ k : ℤ, extractBlock q r x k ∈ B}

/-- Definitional formula for `blockPhaseSet`. -/
theorem blockPhaseSet_def (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseSet q B r = {x : ℤ → K | ∀ k : ℤ, extractBlock q r x k ∈ B} := by rfl

/-- Membership characterization for `blockPhaseSet`. -/
@[simp, grind =]
theorem mem_blockPhaseSet_iff {q : ℕ} {B : Set (Fin q → K)} {r : ℤ} {x : ℤ → K} :
    x ∈ blockPhaseSet q B r ↔ ∀ k : ℤ, extractBlock q r x k ∈ B := by rfl

/-- The base block subset $X_0 \subseteq K^\mathbb{Z}$ associated with $(q, B)$ (`main.tex:34`):
$$X_0 = \{(x_i)_{i \in \mathbb{Z}} \in K^\mathbb{Z} :
  (x_i)_{kq \le i \le kq + q - 1} \in B,\;\forall k \in \mathbb{Z}\}.$$ -/
def blockBaseSet (q : ℕ) (B : Set (Fin q → K)) : Set (ℤ → K) :=
  blockPhaseSet q B 0

/-- Definitional formula for `blockBaseSet`. -/
theorem blockBaseSet_def (q : ℕ) (B : Set (Fin q → K)) :
    blockBaseSet q B = blockPhaseSet q B 0 := by rfl

/-- Membership characterization for `blockBaseSet`. -/
@[simp, grind =]
theorem mem_blockBaseSet_iff {q : ℕ} {B : Set (Fin q → K)} {x : ℤ → K} :
    x ∈ blockBaseSet q B ↔ ∀ k : ℤ, extractBlock q 0 x k ∈ B := by rfl

/-- Explicit coordinate formula for membership in $X_0$ (`main.tex:34`). -/
theorem mem_blockBaseSet_coord_iff {q : ℕ} {B : Set (Fin q → K)} {x : ℤ → K} :
    x ∈ blockBaseSet q B ↔
      ∀ k : ℤ, (fun j : Fin q ↦ x (k * (q : ℤ) + (j.1 : ℤ))) ∈ B := by
  simp [mem_blockBaseSet_iff, extractBlock_def]

/-- Explicit coordinate formula for membership in $X_1$ when $q = 2$ (`main.tex:62`). -/
theorem mem_blockPhaseSet_two_one_coord_iff {B : Set (Fin 2 → K)} {x : ℤ → K} :
    x ∈ blockPhaseSet 2 B 1 ↔
      ∀ k : ℤ, (fun j : Fin 2 ↦ x (2 * k - 1 + (j.1 : ℤ))) ∈ B := by
  simp only [mem_blockPhaseSet_iff]
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · convert h k using 1; ext j; simp only [extractBlock_apply]; congr 1; ring
  · convert h k using 1; ext j; simp only [extractBlock_apply]; congr 1; ring

/-- The subshift of block type $X \subseteq K^\mathbb{Z}$ of $(K^\mathbb{Z}, \sigma)$ associated
with $(q, B)$ (`main.tex:34`):
$$X = \{p \in K^\mathbb{Z} : \exists t \in \mathbb{Z},\;\sigma^t(p) \in X_0\}.$$ -/
def blockSubshiftSet [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) : Set (ℤ → K) :=
  {p : ℤ → K | ∃ t : ℤ, (twoSidedShift K ^ t) p ∈ blockBaseSet q B}

/-- Definitional formula for `blockSubshiftSet`. -/
theorem blockSubshiftSet_def [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    blockSubshiftSet q B =
      {p : ℤ → K | ∃ t : ℤ, (twoSidedShift K ^ t) p ∈ blockBaseSet q B} := by rfl

/-- Membership characterization for `blockSubshiftSet`. -/
@[simp, grind =]
theorem mem_blockSubshiftSet_iff [TopologicalSpace K] {q : ℕ} {B : Set (Fin q → K)} {p : ℤ → K} :
    p ∈ blockSubshiftSet q B ↔ ∃ t : ℤ, (twoSidedShift K ^ t) p ∈ blockBaseSet q B := by rfl

/-! ### Phase periodicity, union decomposition, closedness, and invariance -/

/-- A sequence $x$ lies in $X_r$ if and only if $\sigma^{-r}(x) \in X_0$. -/
theorem mem_blockPhaseSet_iff_zpow_mem_blockBaseSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) (x : ℤ → K) :
    x ∈ blockPhaseSet q B r ↔ (twoSidedShift K ^ (-r)) x ∈ blockBaseSet q B := by
  simp only [mem_blockPhaseSet_iff, mem_blockBaseSet_iff,
    extractBlock_twoSidedShift_zpow, sub_neg_eq_add, zero_add]

/-- A sequence $x$ satisfies $\sigma^t(x) \in X_0$ if and only if $x \in X_{-t}$. -/
theorem zpow_mem_blockBaseSet_iff_mem_blockPhaseSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (t : ℤ) (x : ℤ → K) :
    (twoSidedShift K ^ t) x ∈ blockBaseSet q B ↔ x ∈ blockPhaseSet q B (-t) := by
  rw [mem_blockPhaseSet_iff_zpow_mem_blockBaseSet, neg_neg]

/-- The phase sets $X_r$ are periodic in $r$ with period $q$. -/
theorem blockPhaseSet_add_mul (q : ℕ) (B : Set (Fin q → K)) (r m : ℤ) :
    blockPhaseSet q B (r + m * (q : ℤ)) = blockPhaseSet q B r := by
  ext x
  simp only [mem_blockPhaseSet_iff, extractBlock_add_mul_natCast]
  exact ⟨fun h k ↦ by simpa using h (k + m), fun h k ↦ h (k - m)⟩

/-- Modulo-$q$ reduction of the phase index of `blockPhaseSet`. -/
theorem blockPhaseSet_emod (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseSet q B (r % (q : ℤ)) = blockPhaseSet q B r := by
  conv_rhs => rw [← Int.emod_add_mul_ediv r (q : ℤ), mul_comm (q : ℤ) (r / (q : ℤ))]
  exact (blockPhaseSet_add_mul q B (r % (q : ℤ)) (r / (q : ℤ))).symm

/-- Shifting by $\sigma$ maps $X_r$ onto $X_{r + 1}$: $\sigma(x) \in X_r \iff x \in X_{r - 1}$. -/
theorem twoSidedShift_mem_blockPhaseSet_iff [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) (x : ℤ → K) :
    twoSidedShift K x ∈ blockPhaseSet q B r ↔ x ∈ blockPhaseSet q B (r - 1) := by
  simp only [mem_blockPhaseSet_iff, extractBlock_twoSidedShift]

/-- Applying $\sigma^n$ maps $X_r$ to $X_{r + n}$: $\sigma^n(x) \in X_r \iff x \in X_{r - n}$. -/
theorem twoSidedShift_iterate_mem_blockPhaseSet_iff [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) (n : ℕ) (x : ℤ → K) :
    (⇑(twoSidedShift K))^[n] x ∈ blockPhaseSet q B r ↔
      x ∈ blockPhaseSet q B (r - (n : ℤ)) := by
  simp only [mem_blockPhaseSet_iff, extractBlock_twoSidedShift_iterate]

/-- For $q = 2$, $\sigma(x) \in X_0 \iff x \in X_1$ (`main.tex:69`). -/
theorem twoSidedShift_mem_blockBaseSet_two_iff [TopologicalSpace K]
    (B : Set (Fin 2 → K)) (x : ℤ → K) :
    twoSidedShift K x ∈ blockBaseSet 2 B ↔ x ∈ blockPhaseSet 2 B 1 := by
  rw [blockBaseSet_def, twoSidedShift_mem_blockPhaseSet_iff]
  have h1 : blockPhaseSet 2 B (0 - 1) = blockPhaseSet 2 B 1 := by
    have := blockPhaseSet_add_mul 2 B (-1) 1
    simpa using this.symm
  rw [h1]

/-- For $q = 2$, $\sigma(x) \in X_1 \iff x \in X_0$ (`main.tex:69`). -/
theorem twoSidedShift_mem_blockPhaseSet_two_one_iff [TopologicalSpace K]
    (B : Set (Fin 2 → K)) (x : ℤ → K) :
    twoSidedShift K x ∈ blockPhaseSet 2 B 1 ↔ x ∈ blockBaseSet 2 B := by
  rw [twoSidedShift_mem_blockPhaseSet_iff, sub_self, blockBaseSet_def]

/-- Union decomposition of `blockSubshiftSet` over all integer phases $r \in \mathbb{Z}$. -/
theorem blockSubshiftSet_eq_iUnion_int [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    blockSubshiftSet q B = ⋃ r : ℤ, blockPhaseSet q B r := by
  ext x
  simp only [mem_blockSubshiftSet_iff, zpow_mem_blockBaseSet_iff_mem_blockPhaseSet, mem_iUnion]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨r, hr⟩ ↦ ⟨-r, by simpa using hr⟩⟩

/-- Finite union decomposition of `blockSubshiftSet` into the $q$ phases $X_0, \dots, X_{q-1}$
for $q > 0$ (`main.tex:34, 62, 104`). -/
theorem blockSubshiftSet_eq_iUnion_fin [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    (B : Set (Fin q → K)) :
    blockSubshiftSet q B = ⋃ r : Fin q, blockPhaseSet q B (r.1 : ℤ) := by
  rw [blockSubshiftSet_eq_iUnion_int]
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨(r.1 : ℤ), hr⟩⟩
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  let rem : ℕ := (r % (q : ℤ)).toNat
  have hrem_eq : (rem : ℤ) = r % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r hqZ.ne')
  have hrem_lt : rem < q := by
    have hlt : (rem : ℤ) < (q : ℤ) := hrem_eq.trans_lt (Int.emod_lt_of_pos r hqZ)
    exact Nat.cast_lt.mp hlt
  refine ⟨⟨rem, hrem_lt⟩, ?_⟩
  rw [hrem_eq, blockPhaseSet_emod]
  exact hr

/-- Two-phase decomposition $X = X_0 \cup X_1$ for $q = 2$ (`main.tex:62`). -/
theorem blockSubshiftSet_two_eq_union [TopologicalSpace K] (B : Set (Fin 2 → K)) :
    blockSubshiftSet 2 B = blockBaseSet 2 B ∪ blockPhaseSet 2 B 1 := by
  rw [blockSubshiftSet_eq_iUnion_fin (by decide : 0 < 2) B]
  ext x
  simp only [mem_iUnion, mem_union, Fin.exists_fin_two, Fin.val_zero, Nat.cast_zero,
    Fin.val_one, Nat.cast_one, blockBaseSet_def]

/-- Three-phase decomposition $X = X_0 \cup X_1 \cup X_2$ for $q = 3$ (`main.tex:104`). -/
theorem blockSubshiftSet_three_eq_union [TopologicalSpace K] (B : Set (Fin 3 → K)) :
    blockSubshiftSet 3 B =
      blockBaseSet 3 B ∪ blockPhaseSet 3 B 1 ∪ blockPhaseSet 3 B 2 := by
  rw [blockSubshiftSet_eq_iUnion_fin (by decide : 0 < 3) B]
  ext x
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.val_zero, Nat.cast_zero,
    Fin.val_succ, IsEmpty.exists_iff, or_false, blockBaseSet_def]
  tauto

/-- Every phase set $X_r$ is contained in $X$. -/
theorem blockPhaseSet_subset_blockSubshiftSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseSet q B r ⊆ blockSubshiftSet q B := by
  rw [blockSubshiftSet_eq_iUnion_int]
  exact subset_iUnion (blockPhaseSet q B) r

/-- The base set $X_0$ is contained in $X$. -/
theorem blockBaseSet_subset_blockSubshiftSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) :
    blockBaseSet q B ⊆ blockSubshiftSet q B :=
  blockPhaseSet_subset_blockSubshiftSet q B 0

/-- Each phase set $X_r$ is closed in $K^\mathbb{Z}$ whenever $B \subseteq K^q$ is closed
(`main.tex:34, 62`). -/
theorem isClosed_blockPhaseSet [TopologicalSpace K] {q : ℕ} {B : Set (Fin q → K)}
    (hB : IsClosed B) (r : ℤ) :
    IsClosed (blockPhaseSet q B r) := by
  have heq : blockPhaseSet q B r = ⋂ k : ℤ, (fun x : ℤ → K ↦ extractBlock q r x k) ⁻¹' B := by
    ext x; simp [mem_blockPhaseSet_iff]
  rw [heq]
  exact isClosed_iInter fun k ↦ hB.preimage (continuous_extractBlock q r k)

/-- The base set $X_0$ is closed in $K^\mathbb{Z}$ whenever $B \subseteq K^q$ is closed
(`main.tex:34`). -/
theorem isClosed_blockBaseSet [TopologicalSpace K] {q : ℕ} {B : Set (Fin q → K)}
    (hB : IsClosed B) :
    IsClosed (blockBaseSet q B) :=
  isClosed_blockPhaseSet hB 0

/-- The subshift of block type $X$ is closed in $K^\mathbb{Z}$ whenever $q > 0$ and
$B \subseteq K^q$ is closed (`main.tex:34`). -/
theorem isClosed_blockSubshiftSet [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    {B : Set (Fin q → K)} (hB : IsClosed B) :
    IsClosed (blockSubshiftSet q B) := by
  rw [blockSubshiftSet_eq_iUnion_fin hq B]
  exact isClosed_iUnion_of_finite fun r ↦ isClosed_blockPhaseSet hB (r.1 : ℤ)

/-- The subshift of block type $X$ is $\sigma$-invariant (`main.tex:34`). -/
theorem mapsTo_twoSidedShift_blockSubshiftSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) :
    MapsTo ⇑(twoSidedShift K) (blockSubshiftSet q B) (blockSubshiftSet q B) := by
  intro x hx
  rw [blockSubshiftSet_eq_iUnion_int, mem_iUnion] at hx ⊢
  rcases hx with ⟨r, hr⟩
  exact ⟨r + 1, (twoSidedShift_mem_blockPhaseSet_iff q B (r + 1) x).mpr (by simpa using hr)⟩

/-- The subshift of block type $X$ is also invariant under $\sigma^{-1}$. -/
theorem mapsTo_twoSidedShift_symm_blockSubshiftSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) :
    MapsTo ⇑(twoSidedShift K).symm (blockSubshiftSet q B) (blockSubshiftSet q B) := by
  intro x hx
  rw [blockSubshiftSet_eq_iUnion_int, mem_iUnion] at hx ⊢
  rcases hx with ⟨r, hr⟩
  refine ⟨r - 1, ?_⟩
  rw [← twoSidedShift_mem_blockPhaseSet_iff q B r ((twoSidedShift K).symm x),
    Homeomorph.apply_symm_apply]
  exact hr

/-- `blockSubshiftSet q B` is a closed $\sigma$-invariant subset of $K^\mathbb{Z}$ (`main.tex:34`).
-/
theorem isClosedInvariant_blockSubshiftSet [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    {B : Set (Fin q → K)} (hB : IsClosed B) :
    IsClosedInvariant ⇑(twoSidedShift K) (blockSubshiftSet q B) :=
  ⟨isClosed_blockSubshiftSet hq hB, mapsTo_twoSidedShift_blockSubshiftSet q B⟩

/-- Each phase set $X_r$ is invariant under $\sigma^q$ (`main.tex:74`). -/
theorem mapsTo_twoSidedShift_iterate_blockPhaseSet [TopologicalSpace K]
    (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    MapsTo ((⇑(twoSidedShift K))^[q]) (blockPhaseSet q B r) (blockPhaseSet q B r) := by
  intro x hx
  rw [twoSidedShift_iterate_mem_blockPhaseSet_iff]
  have heq : blockPhaseSet q B (r - (q : ℤ)) = blockPhaseSet q B r := by
    simpa [sub_eq_add_neg] using blockPhaseSet_add_mul q B r (-1)
  rwa [heq]

/-- Each phase set $X_r$ is a closed $\sigma^q$-invariant subset of $K^\mathbb{Z}$
(`main.tex:74`). -/
theorem isClosedInvariant_iterate_blockPhaseSet [TopologicalSpace K] {q : ℕ}
    {B : Set (Fin q → K)} (hB : IsClosed B) (r : ℤ) :
    IsClosedInvariant ((⇑(twoSidedShift K))^[q]) (blockPhaseSet q B r) :=
  ⟨isClosed_blockPhaseSet hB r, mapsTo_twoSidedShift_iterate_blockPhaseSet q B r⟩

/-! ### Restricted subshift map and phase homeomorphisms -/

/-- The restricted shift map $\sigma|_X : X \to X$ on the subshift of block type
$X = \mathrm{blockSubshiftSet}\,q\,B$ (`main.tex:34`). -/
def blockSubshift [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    blockSubshiftSet q B → blockSubshiftSet q B :=
  (mapsTo_twoSidedShift_blockSubshiftSet q B).restrict ⇑(twoSidedShift K) _ _

/-- Definitional formula for `blockSubshift`. -/
theorem blockSubshift_def [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    blockSubshift q B =
      (mapsTo_twoSidedShift_blockSubshiftSet q B).restrict ⇑(twoSidedShift K) _ _ := by rfl

/-- Coercion to $K^\mathbb{Z}$ commutes with `blockSubshift`. -/
@[simp, grind =]
theorem blockSubshift_coe [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (x : blockSubshiftSet q B) :
    (blockSubshift q B x : ℤ → K) = twoSidedShift K x.1 := by rfl

/-- Coercion of iterates of `blockSubshift` to $K^\mathbb{Z}$. -/
@[simp, grind =]
theorem blockSubshift_iterate_coe [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (n : ℕ) (x : blockSubshiftSet q B) :
    ((blockSubshift q B)^[n] x : ℤ → K) = (⇑(twoSidedShift K))^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih, blockSubshift_coe]

/-- Continuity of `blockSubshift q B`. -/
theorem continuous_blockSubshift [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    Continuous (blockSubshift q B) :=
  ((twoSidedShift K).continuous.comp continuous_subtype_val).subtype_mk _

/-- The restricted shift on $X$ as a self-homeomorphism $X \simeq_t X$ (`main.tex:34`). -/
def blockSubshiftHomeomorph [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    blockSubshiftSet q B ≃ₜ blockSubshiftSet q B where
  toFun := blockSubshift q B
  invFun := (mapsTo_twoSidedShift_symm_blockSubshiftSet q B).restrict
    ⇑(twoSidedShift K).symm _ _
  left_inv x := Subtype.ext ((twoSidedShift K).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((twoSidedShift K).apply_symm_apply x.1)
  continuous_toFun := continuous_blockSubshift q B
  continuous_invFun :=
    ((twoSidedShift K).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coercion of `blockSubshiftHomeomorph` agrees with `blockSubshift`. -/
@[simp, grind =]
theorem coe_blockSubshiftHomeomorph [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) :
    ⇑(blockSubshiftHomeomorph q B) = blockSubshift q B := by rfl

/-- The restricted $q$-step shift $\sigma^q|_{X_r} : X_r \to X_r$ on the $r$-th phase set $X_r$
(`main.tex:74`). -/
def blockPhaseIterateMap [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseSet q B r → blockPhaseSet q B r :=
  (mapsTo_twoSidedShift_iterate_blockPhaseSet q B r).restrict ((⇑(twoSidedShift K))^[q]) _ _

/-- Definitional formula for `blockPhaseIterateMap`. -/
theorem blockPhaseIterateMap_def [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseIterateMap q B r =
      (mapsTo_twoSidedShift_iterate_blockPhaseSet q B r).restrict
        ((⇑(twoSidedShift K))^[q]) _ _ := by rfl

/-- Coercion to $K^\mathbb{Z}$ commutes with `blockPhaseIterateMap`. -/
@[simp, grind =]
theorem blockPhaseIterateMap_coe [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) (x : blockPhaseSet q B r) :
    (blockPhaseIterateMap q B r x : ℤ → K) = (⇑(twoSidedShift K))^[q] x.1 := by rfl

/-- Continuity of `blockPhaseIterateMap q B r`. -/
theorem continuous_blockPhaseIterateMap [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) :
    Continuous (blockPhaseIterateMap q B r) :=
  (((twoSidedShift K).continuous.iterate q).comp continuous_subtype_val).subtype_mk _

/-- Inclusion of $X_r$ into $X$. -/
def blockPhaseInclusion [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K)) (r : ℤ)
    (x : blockPhaseSet q B r) : blockSubshiftSet q B :=
  ⟨x.1, blockPhaseSet_subset_blockSubshiftSet q B r x.2⟩

/-- Coercion of `blockPhaseInclusion`. -/
@[simp, grind =]
theorem blockPhaseInclusion_coe [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) (x : blockPhaseSet q B r) :
    (blockPhaseInclusion q B r x : ℤ → K) = x.1 := by rfl

/-- Continuity of `blockPhaseInclusion`. -/
theorem continuous_blockPhaseInclusion [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) :
    Continuous (blockPhaseInclusion q B r) :=
  continuous_subtype_val.subtype_mk _

/-- `blockPhaseInclusion` intertwines `blockPhaseIterateMap` with `(blockSubshift q B)^[q]`. -/
theorem semiconj_blockPhaseInclusion [TopologicalSpace K] (q : ℕ) (B : Set (Fin q → K))
    (r : ℤ) :
    Semiconj (blockPhaseInclusion q B r) (blockPhaseIterateMap q B r)
      ((blockSubshift q B)^[q]) := by
  intro x
  ext
  simp

private def unflattenBlockSeq {q : ℕ} (hq : 0 < q) (r : ℤ) (y : ℤ → (Fin q → K)) (i : ℤ) : K :=
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  let rem : ℕ := ((i + r) % (q : ℤ)).toNat
  have hrem_eq : (rem : ℤ) = (i + r) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (i + r) hqZ.ne')
  have hrem_lt : rem < q :=
    Nat.cast_lt.mp (hrem_eq.trans_lt (Int.emod_lt_of_pos (i + r) hqZ))
  y ((i + r) / (q : ℤ)) ⟨rem, hrem_lt⟩

private lemma extractBlock_unflattenBlockSeq {q : ℕ} (hq : 0 < q) (r : ℤ)
    (y : ℤ → (Fin q → K)) (k : ℤ) :
    extractBlock q r (unflattenBlockSeq hq r y) k = y k := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  ext j
  simp only [extractBlock_apply, unflattenBlockSeq]
  have hj_nonneg : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg j.1
  have hj_lt : (j.1 : ℤ) < (q : ℤ) := Nat.cast_lt.mpr j.2
  have hsum : k * (q : ℤ) + (j.1 : ℤ) - r + r = (j.1 : ℤ) + (q : ℤ) * k := by ring
  have hdiv : (k * (q : ℤ) + (j.1 : ℤ) - r + r) / (q : ℤ) = k := by
    rw [hsum, Int.add_mul_ediv_left _ _ hqZ.ne',
      Int.ediv_eq_zero_of_lt hj_nonneg hj_lt, zero_add]
  have hmod : ((k * (q : ℤ) + (j.1 : ℤ) - r + r) % (q : ℤ)).toNat = j.1 := by
    rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj_nonneg hj_lt,
      Int.toNat_natCast]
  have hfin :
      (⟨((k * (q : ℤ) + (j.1 : ℤ) - r + r) % (q : ℤ)).toNat,
        Nat.cast_lt.mp ((Int.toNat_of_nonneg
          (Int.emod_nonneg _ hqZ.ne')).trans_lt (Int.emod_lt_of_pos _ hqZ))⟩ : Fin q) = j :=
    Fin.ext hmod
  rw [hfin, hdiv]

private lemma unflattenBlockSeq_extractBlock {q : ℕ} (hq : 0 < q) (r : ℤ) (x : ℤ → K) :
    unflattenBlockSeq hq r (extractBlock q r x) = x := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  ext i
  simp only [unflattenBlockSeq, extractBlock_apply]
  have hrem :
      (((i + r) % (q : ℤ)).toNat : ℤ) = (i + r) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (i + r) hqZ.ne')
  rw [hrem]
  congr 1
  have hdiv := Int.emod_add_mul_ediv (i + r) (q : ℤ)
  linarith

/-- Homeomorphism between the $r$-th phase set $X_r$ (`blockPhaseSet q B r`) and the two-sided full
shift space $B^\mathbb{Z}$ (`ℤ → B`) over the block alphabet $B$ (`main.tex:76`). -/
def blockPhaseHomeomorph [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    (B : Set (Fin q → K)) (r : ℤ) :
    blockPhaseSet q B r ≃ₜ (ℤ → B) where
  toFun x k := ⟨extractBlock q r x.1 k, x.2 k⟩
  invFun y := ⟨unflattenBlockSeq hq r (fun k ↦ (y k).1), fun k ↦ by
    rw [extractBlock_unflattenBlockSeq hq r (fun k ↦ (y k).1) k]
    exact (y k).2⟩
  left_inv x := Subtype.ext (unflattenBlockSeq_extractBlock hq r x.1)
  right_inv y := by
    ext k j
    exact congr_fun (extractBlock_unflattenBlockSeq hq r (fun k ↦ (y k).1) k) j
  continuous_toFun := continuous_pi fun k ↦
    ((continuous_extractBlock q r k).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    dsimp only [unflattenBlockSeq]
    exact (continuous_apply _).comp (continuous_subtype_val.comp (continuous_apply _))

/-- Evaluation of `blockPhaseHomeomorph` at block index $k$ and coordinate $j$. -/
@[simp, grind =]
theorem blockPhaseHomeomorph_apply_coe [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    (B : Set (Fin q → K)) (r : ℤ) (x : blockPhaseSet q B r) (k : ℤ) (j : Fin q) :
    ((blockPhaseHomeomorph hq B r x k : B) : Fin q → K) j =
      x.1 (k * (q : ℤ) + (j.1 : ℤ) - r) := by rfl

/-- `blockPhaseHomeomorph hq B r` intertwines $\sigma^q|_{X_r}$ (`blockPhaseIterateMap q B r`) with
the two-sided full shift $\sigma_B$ (`twoSidedShift B`) on $B^\mathbb{Z}$ (`main.tex:76`). -/
theorem semiconj_blockPhaseHomeomorph [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    (B : Set (Fin q → K)) (r : ℤ) :
    Semiconj (blockPhaseHomeomorph hq B r) (blockPhaseIterateMap q B r)
      ⇑(twoSidedShift B) := by
  intro x
  ext k j
  simp only [blockPhaseHomeomorph_apply_coe, blockPhaseIterateMap_coe,
    twoSidedShift_apply]
  exact congr_fun (extractBlock_twoSidedShift_iterate_blockLen q r x.1 k) j

/-- The subsystem $(X_r, \sigma^q)$ is topologically conjugate to the full shift $(B^\mathbb{Z},
\sigma_B)$ (`main.tex:76`). -/
theorem isTopologicallyConjugate_blockPhaseIterateMap [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    (B : Set (Fin q → K)) (r : ℤ) :
    IsTopologicallyConjugate (blockPhaseIterateMap q B r) ⇑(twoSidedShift B) :=
  isTopologicallyConjugate_iff.mpr
    ⟨blockPhaseHomeomorph hq B r, semiconj_blockPhaseHomeomorph hq B r⟩

/-- For any compact metrizable alphabet $K$, positive integer $q > 0$, and path-connected closed
subset $B \subseteq K^q$, the phase subsystem $(X_r, \sigma^q)$ has completely positive mean
dimension (`main.tex:76`). -/
theorem hasCompletelyPositiveMeanDim_blockPhaseIterateMap
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) (r : ℤ) :
    HasCompletelyPositiveMeanDim (blockPhaseIterateMap q B r) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp hB_path
  rw [(isTopologicallyConjugate_blockPhaseIterateMap hq B r).hasCompletelyPositiveMeanDim_iff]
  exact hasCompletelyPositiveMeanDim_twoSidedShift B

/-- For any compact metrizable alphabet $K$, positive integer $q > 0$, and path-connected closed
subset $B \subseteq K^q$, the phase subsystem $(X_r, \sigma^q)$ has completely infinite topological
entropy (`main.tex:76`). -/
theorem hasCompletelyInfiniteEntropy_blockPhaseIterateMap
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace.MetrizableSpace K]
    {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB_closed : IsClosed B) (hB_path : IsPathConnected B) (r : ℤ) :
    HasCompletelyInfiniteEntropy (blockPhaseIterateMap q B r) := by
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_closed.isCompact
  have : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp hB_path
  rw [(isTopologicallyConjugate_blockPhaseIterateMap hq B r).hasCompletelyInfiniteEntropy_iff]
  exact hasCompletelyInfiniteEntropy_twoSidedShift B

/-! ### Constant sequences and diagonal blocks -/

/-- The constant bi-infinite sequence $(a)_{i \in \mathbb{Z}} \in K^\mathbb{Z}$ (`main.tex:72`). -/
def constSeq (a : K) : ℤ → K :=
  fun _ ↦ a

/-- Evaluation of `constSeq`. -/
@[simp, grind =]
theorem constSeq_apply (a : K) (i : ℤ) : constSeq a i = a := by rfl

/-- Every block of `constSeq a` is the constant $q$-tuple $(a, \dots, a)$. -/
@[simp, grind =]
theorem extractBlock_constSeq (q : ℕ) (r : ℤ) (a : K) (k : ℤ) :
    extractBlock q r (constSeq a) k = fun _ ↦ a := by rfl

/-- A constant sequence $(a)_{i \in \mathbb{Z}}$ belongs to $X_r$ if and only if the constant tuple
$(a, \dots, a)$ belongs to $B$ (`main.tex:72`). -/
theorem constSeq_mem_blockPhaseSet_iff {q : ℕ} {B : Set (Fin q → K)} {r : ℤ} {a : K} :
    constSeq a ∈ blockPhaseSet q B r ↔ (fun _ : Fin q ↦ a) ∈ B := by
  simp [mem_blockPhaseSet_iff]

/-- The diagonal of $K^q$, consisting of all constant $q$-tuples $(a, \dots, a)$ for $a \in K$
(`main.tex:41, 65, 104`). -/
def blockDiagonal (K : Type u) (q : ℕ) : Set (Fin q → K) :=
  {v : Fin q → K | ∃ a : K, v = fun _ ↦ a}

/-- Definitional formula for `blockDiagonal`. -/
theorem blockDiagonal_def (K : Type u) (q : ℕ) :
    blockDiagonal K q = {v : Fin q → K | ∃ a : K, v = fun _ ↦ a} := by rfl

/-- Membership characterization for `blockDiagonal`. -/
@[simp, grind =]
theorem mem_blockDiagonal_iff {q : ℕ} {v : Fin q → K} :
    v ∈ blockDiagonal K q ↔ ∃ a : K, v = fun _ ↦ a := by rfl

/-- For $q = 2$, $v \in \mathrm{blockDiagonal}\,K\,2$ if and only if $v(0) = v(1)$
(`main.tex:41, 65`). -/
theorem mem_blockDiagonal_two_iff {v : Fin 2 → K} :
    v ∈ blockDiagonal K 2 ↔ v 0 = v 1 := by
  rw [mem_blockDiagonal_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ by simp [ha], fun h ↦ ⟨v 0, ?_⟩⟩
  ext j
  fin_cases j
  · rfl
  · exact h.symm

/-- If $B \cap \mathrm{blockDiagonal}\,K\,q \ne \emptyset$, then the intersection
$\bigcap_{r \in \mathbb{Z}} X_r$ is nonempty (and in particular $X_0 \cap X_1 \ne \emptyset$ when
$q = 2$, `main.tex:72`). -/
theorem nonempty_iInter_blockPhaseSet_of_inter_blockDiagonal {q : ℕ} {B : Set (Fin q → K)}
    (hdiag : (B ∩ blockDiagonal K q).Nonempty) :
    (⋂ r : ℤ, blockPhaseSet q B r).Nonempty := by
  rcases hdiag with ⟨v, hvB, a, rfl⟩
  exact ⟨constSeq a, mem_iInter.mpr fun r ↦ constSeq_mem_blockPhaseSet_iff.mpr hvB⟩

/-- In particular, for $q = 2$, if $B$ intersects the diagonal of $K^2$, then
$X_0 \cap X_1 \ne \emptyset$ (`main.tex:72`). -/
theorem nonempty_inter_blockBaseSet_blockPhaseSet_one_of_inter_blockDiagonal
    {B : Set (Fin 2 → K)} (hdiag : (B ∩ blockDiagonal K 2).Nonempty) :
    (blockBaseSet 2 B ∩ blockPhaseSet 2 B 1).Nonempty := by
  rcases hdiag with ⟨v, hvB, a, rfl⟩
  exact ⟨constSeq a, constSeq_mem_blockPhaseSet_iff.mpr hvB,
    constSeq_mem_blockPhaseSet_iff.mpr hvB⟩

/-- Nonemptiness of `blockPhaseSet q B r` when $q > 0$ and $B$ is nonempty. -/
theorem nonempty_blockPhaseSet {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)}
    (hB : B.Nonempty) (r : ℤ) :
    (blockPhaseSet q B r).Nonempty := by
  rcases hB with ⟨v, hv⟩
  refine ⟨unflattenBlockSeq hq r (fun _ ↦ v), fun k ↦ ?_⟩
  rw [extractBlock_unflattenBlockSeq hq r (fun _ ↦ v) k]
  exact hv

/-- Nonemptiness of `blockBaseSet q B` whenever $q > 0$ and $B \subseteq K^q$ is nonempty
(`main.tex:34`). -/
theorem nonempty_blockBaseSet {q : ℕ} (hq : 0 < q) {B : Set (Fin q → K)} (hB : B.Nonempty) :
    (blockBaseSet q B).Nonempty :=
  nonempty_blockPhaseSet hq hB 0

/-- Nonemptiness of `blockSubshiftSet q B` when $q > 0$ and $B$ is nonempty (`main.tex:34`). -/
theorem nonempty_blockSubshiftSet [TopologicalSpace K] {q : ℕ} (hq : 0 < q)
    {B : Set (Fin q → K)} (hB : B.Nonempty) :
    (blockSubshiftSet q B).Nonempty :=
  (nonempty_blockBaseSet hq hB).mono (blockBaseSet_subset_blockSubshiftSet q B)

end Papers.arxiv_2504_11040
