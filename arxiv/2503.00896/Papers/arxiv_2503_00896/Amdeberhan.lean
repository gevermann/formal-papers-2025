module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.DoubledPartition
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Amdeberhan's Conjecture on Distinct-Part $(t, t+1)$-Core Partitions (`arXiv:2503.00896`)

This module formalizes `Theorem \ref{conj:amd_conjecture}` (Parts (1)–(4)) and `\eqref{egen1*}`
from `main.tex` (lines 141–162) on integer partitions with distinct
parts that are simultaneously $t$-core and $(t+1)$-core ($t \ge 1$):

1. **$\beta$-set characterization and Fibonacci enumeration (Part (1) and `\eqref{egen1*}`)**:
   `Nat.Partition.mem_distincts_iff_isStrictPartition` identifies distinct-part partitions with
   strict Young diagrams, and `YoungDiagram.isPairCore_succ_and_isStrictPartition_iff_betaSet`
   shows that for $t \ge 1$, strict $(t, t+1)$-core Young diagrams are precisely those whose
   first-column $\beta$-set lies in $\{1, \dots, t - 1\}$ with no two consecutive integers
   (`YoungDiagram.distinctPairCoreIndepSets`). Constructing the finite sets
   `YoungDiagram.distinctPairCoreSet` and `Nat.Partition.distinctPairCoreSet`, we prove
   `Nat.Partition.card_distinctPairCoreSet` ($= F_{t+1}$), the recurrence
   `Nat.Partition.card_distinctPairCoreSet_recurrence` ($t \ge 3$), and the formal/topological
   generating-function identities `PowerSeries.mul_mk_fib_succ`,
   `PowerSeries.mk_fib_succ_eq_invOfUnit`, `PowerSeries.mk_fib_succ_eq_inv`, and
   `PowerSeries.hasSum_monomial_fib_succ` for $\sum_{t \ge 0} F_{t+1} X^t = (1 - X - X^2)^{-1}$.
2. **Total length, total size, generating series, and average size (Part (2))**:
   `YoungDiagram.distinctPairCoreLenSum` ($L_n$) and `YoungDiagram.distinctPairCoreSizeSum`
   ($S_n$) satisfy the coupled recurrences `YoungDiagram.distinctPairCoreLenSum_recurrence`,
   `YoungDiagram.distinctPairCoreLenSum_add_two_add`, and
   `YoungDiagram.distinctPairCoreSizeSum_recurrence`, yielding
   `PowerSeries.mul_mk_distinctPairCoreLenSum`, `PowerSeries.mul_mk_distinctPairCoreSizeSum`,
   `PowerSeries.mk_distinctPairCoreSizeSum_eq` ($S = X A^3$ in $\mathbb{Z}\llbracket X \rrbracket$),
   and hence the exact convolution sum `Nat.Partition.sum_card_distinctPairCoreSet` and rational
   average size `Nat.Partition.avg_card_distinctPairCoreSet` (together with its `Finset.filter`
   form `Nat.Partition.avg_card_distinctPairCoreSet_filter`).
3. **Largest size (Part (3))**:
   For $t \ge 1$, every distinct-part $(t, t+1)$-core partition has size at most
   $\lfloor \binom{t+1}{2} / 3 \rfloor$ (`Nat.Partition.le_largestSize_distinctPairCoreSet`), this
   bound is attained (`Nat.Partition.exists_largestSize_distinctPairCoreSet`), and
   `Nat.Partition.floor_one_third_choose_two` reconciles `Int.floor ((1 / 3 : ℚ) * _)` with integer
   division.
4. **Count of largest-size partitions, $t = 1$ erratum repair, and concrete witnesses (Part (4))**:
   We prove the sharp count for $t \ge 2$
   (`Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le`), the complete $t \ge 1$ count
   (`Nat.Partition.card_largestSize_distinctPairCoreSet`), the $t = 1$ counterexample and refutation
   (`Nat.Partition.amdeberhan_largest_count_one_counterexample`,
   `Nat.Partition.not_amdeberhan_largest_count_literal`), and explicit witnesses for
   $t \in \{1, 2, 4, 5, 6\}$.

## Main declarations

- `Nat.Partition.mem_distincts_iff_isStrictPartition`,
  `YoungDiagram.isStrictPartition_iff_betaSet`,
  `YoungDiagram.isPairCore_succ_and_isStrictPartition_iff_betaSet`: $\beta$-set characterization of
  strict $(t, t+1)$-core Young diagrams and distinct-part partitions.
- `YoungDiagram.distinctPairCoreIndepSets`, `YoungDiagram.distinctPairCoreSet`,
  `Nat.Partition.distinctPairCoreSet`, `Nat.Partition.mem_distinctPairCoreSet_iff`: explicit
  finite sets of distinct-part $(t, t+1)$-core diagrams and partitions.
- `Nat.Partition.card_distinctPairCoreSet`, `Nat.Partition.card_distinctPairCoreSet_recurrence`,
  `PowerSeries.mul_mk_fib_succ`, `PowerSeries.mk_fib_succ_eq_invOfUnit`,
  `PowerSeries.mk_fib_succ_eq_inv`, `PowerSeries.hasSum_monomial_fib_succ`: Part (1) and
  `\eqref{egen1*}`.
- `YoungDiagram.distinctPairCoreLenSum`, `YoungDiagram.distinctPairCoreSizeSum`,
  `YoungDiagram.distinctPairCoreLenSum_recurrence`,
  `YoungDiagram.distinctPairCoreLenSum_add_two_add`,
  `YoungDiagram.distinctPairCoreSizeSum_recurrence`, `PowerSeries.mul_mk_distinctPairCoreLenSum`,
  `PowerSeries.mul_mk_distinctPairCoreSizeSum`, `PowerSeries.mk_distinctPairCoreSizeSum_eq`,
  `Nat.Partition.sum_card_distinctPairCoreSet`, `Nat.Partition.sum_card_distinctPairCoreSet_filter`,
  `Nat.Partition.avg_card_distinctPairCoreSet`, `Nat.Partition.avg_card_distinctPairCoreSet_filter`:
  Part (2).
- `Nat.Partition.le_largestSize_distinctPairCoreSet`,
  `Nat.Partition.exists_largestSize_distinctPairCoreSet`,
  `Nat.Partition.floor_one_third_choose_two`: Part (3).
- `Nat.Partition.amdeberhan_largest_count_one_counterexample`,
  `Nat.Partition.not_amdeberhan_largest_count_literal`,
  `Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le`,
  `Nat.Partition.card_largestSize_distinctPairCoreSet`, and `t = 1, 2, 4, 5, 6` witnesses:
  Part (4).

## Source correspondence

Source file: `main.tex` (lines 141–162)

- `Theorem \ref{conj:amd_conjecture}`, Part (1): `Nat.Partition.card_distinctPairCoreSet`,
  `Nat.Partition.card_distinctPairCoreSet_recurrence`.
- `\eqref{egen1*}`: `PowerSeries.mul_mk_fib_succ`, `PowerSeries.mk_fib_succ_eq_invOfUnit`,
  `PowerSeries.mk_fib_succ_eq_inv`, `PowerSeries.hasSum_monomial_fib_succ`.
- `Theorem \ref{conj:amd_conjecture}`, Part (2): `Nat.Partition.sum_card_distinctPairCoreSet`,
  `Nat.Partition.avg_card_distinctPairCoreSet`, `Nat.Partition.avg_card_distinctPairCoreSet_filter`.
- `Theorem \ref{conj:amd_conjecture}`, Part (3): `Nat.Partition.le_largestSize_distinctPairCoreSet`,
  `Nat.Partition.exists_largestSize_distinctPairCoreSet`,
  `Nat.Partition.floor_one_third_choose_two`.
- `Theorem \ref{conj:amd_conjecture}`, Part (4) (repaired at $t = 1$):
  `Nat.Partition.amdeberhan_largest_count_one_counterexample`,
  `Nat.Partition.not_amdeberhan_largest_count_literal`,
  `Nat.Partition.card_largestSize_distinctPairCoreSet_of_two_le`,
  `Nat.Partition.card_largestSize_distinctPairCoreSet` (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2503_00896

/-! ### Part 0: Distinct-part $(t, t+1)$-cores and $\beta$-set independent sets -/

namespace Nat.Partition
open _root_.Nat.Partition

/-- A partition $p \vdash n$ belongs to `Nat.Partition.distincts n` if and only if its Young
diagram `YoungDiagram.ofPartition p` is a strict partition. -/
theorem mem_distincts_iff_isStrictPartition {n : ℕ} {p : n.Partition} :
    p ∈ _root_.Nat.Partition.distincts n ↔ (YoungDiagram.ofPartition p).IsStrictPartition := by
  set μ := YoungDiagram.ofPartition p
  have hnodup : p ∈ _root_.Nat.Partition.distincts n ↔ μ.rowLens.Nodup := by
    rw [_root_.Nat.Partition.distincts, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      ← Multiset.coe_nodup, ← Multiset.sort_eq p.parts (· ≥ ·),
      ← _root_.YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  rw [hnodup, YoungDiagram.isStrictPartition_iff_strictAntiOn]
  constructor
  · intro hl i hi j hj hij
    rw [Set.mem_Iio] at hi hj
    have hle : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j hij.le
    have hi' : i < μ.rowLens.length := by rwa [YoungDiagram.length_rowLens]
    have hj' : j < μ.rowLens.length := by rwa [YoungDiagram.length_rowLens]
    have hne : μ.rowLen i ≠ μ.rowLen j := fun heq ↦ by
      have hget : μ.rowLens[i] = μ.rowLens[j] := by
        simpa only [YoungDiagram.get_rowLens] using heq
      exact hij.ne (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hl) (by
        change μ.rowLens[(⟨i, hi'⟩ : Fin μ.rowLens.length)] =
          μ.rowLens[(⟨j, hj'⟩ : Fin μ.rowLens.length)]
        exact hget)))
    omega
  · intro hanti
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : (i : ℕ) < μ.colLen 0 := by rw [← YoungDiagram.length_rowLens]; exact i.isLt
    have hj : (j : ℕ) < μ.colLen 0 := by rw [← YoungDiagram.length_rowLens]; exact j.isLt
    have h1 := μ.get_rowLens (i := i.1) (h := i.isLt)
    have h2 := μ.get_rowLens (i := j.1) (h := j.isLt)
    change μ.rowLens[i.1] = μ.rowLens[j.1] at hij
    exact Fin.ext (hanti.injOn hi hj (by omega))

end Nat.Partition

namespace YoungDiagram
open _root_.YoungDiagram

/-- A Young diagram `μ` is a strict partition if and only if its $\beta$-set contains no two
consecutive integers. -/
theorem isStrictPartition_iff_betaSet {μ : YoungDiagram} :
    μ.IsStrictPartition ↔ ∀ x ∈ μ.betaSet, x + 1 ∉ μ.betaSet := by
  constructor
  · intro hstrict x hx hx1
    rcases mem_betaSet_iff.mp hx with ⟨j, hj, rfl⟩
    rcases mem_betaSet_iff.mp hx1 with ⟨i, hi, hEq⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi_pos : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
      have hrow_succ := isStrictPartition_iff_rowLen_succ_lt.mp hstrict i hi_pos
      have hrow_le := μ.rowLen_anti (i + 1) j hij
      have hi1 := firstColHook_eq_rowLen_add hi
      have hj1 := firstColHook_eq_rowLen_add hj
      omega
    · omega
    · have hlt := firstColHook_lt_firstColHook hji hi
      omega
  · intro hno
    rw [isStrictPartition_iff_rowLen_succ_lt]
    intro i hi_pos
    have hi : i < μ.colLen 0 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi_pos)
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
    · have hle : μ.rowLen (i + 1) ≤ μ.rowLen i := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      by_contra! hge
      have heq_hook : μ.firstColHook i = μ.firstColHook (i + 1) + 1 := by
        rw [firstColHook_eq_rowLen_add hi, firstColHook_eq_rowLen_add hi1, le_antisymm hle hge]
        omega
      exact hno (μ.firstColHook (i + 1)) (firstColHook_mem_betaSet hi1)
        (heq_hook ▸ firstColHook_mem_betaSet hi)
    · rw [rowLen_eq_zero_of_colLen_le hi1.symm.le]
      exact hi_pos

/-- For $1 \le t$, a Young diagram `μ` is a strict $(t, t+1)$-core if and only if its $\beta$-set
is a subset of $\{1, \dots, t - 1\}$ containing no two consecutive integers. -/
theorem isPairCore_succ_and_isStrictPartition_iff_betaSet {t : ℕ} (ht : 1 ≤ t)
    {μ : YoungDiagram} :
    (μ.IsPairCore t (t + 1) ∧ μ.IsStrictPartition) ↔
      μ.betaSet ⊆ Finset.Icc 1 (t - 1) ∧ ∀ x ∈ μ.betaSet, x + 1 ∉ μ.betaSet := by
  rw [isPairCore_iff, isStrictPartition_iff_betaSet]
  constructor
  · rintro ⟨⟨ht_core, ht1_core⟩, hno⟩
    refine ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨pos_of_mem_betaSet hx, ?_⟩, hno⟩
    by_contra! hgt
    have hc1 := (isCore_iff_betaSet ht).mp ht_core
    have hc2 := (isCore_iff_betaSet (Nat.succ_pos t)).mp ht1_core
    have hlt1 : t < x :=
      lt_of_le_of_ne (by omega) (fun (h : t = x) ↦ hc1.1 x hx (h ▸ dvd_rfl))
    have hlt2 : t + 1 < x :=
      lt_of_le_of_ne hlt1 (fun (h : t + 1 = x) ↦ hc2.1 x hx (h ▸ dvd_rfl))
    have hsucc : x - (t + 1) + 1 = x - t := by omega
    exact hno (x - (t + 1)) (hc2.2 x hx hlt2) (hsucc ▸ hc1.2 x hx hlt1)
  · rintro ⟨hsub, hno⟩
    refine ⟨⟨(isCore_iff_betaSet ht).mpr ⟨?_, ?_⟩,
      (isCore_iff_betaSet (Nat.succ_pos t)).mpr ⟨?_, ?_⟩⟩, hno⟩
    · intro h hh hdvd; have hmem := Finset.mem_Icc.mp (hsub hh)
      have := Nat.le_of_dvd hmem.1 hdvd; omega
    · intro h hh hlt; have hmem := Finset.mem_Icc.mp (hsub hh); omega
    · intro h hh hdvd; have hmem := Finset.mem_Icc.mp (hsub hh)
      have := Nat.le_of_dvd hmem.1 hdvd; omega
    · intro h hh hlt; have hmem := Finset.mem_Icc.mp (hsub hh); omega

/-- The finite set of subsets $B \subseteq \{1, \dots, n\}$ containing no two consecutive
integers. -/
def distinctPairCoreIndepSets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun B ↦ ∀ x ∈ B, x + 1 ∉ B

/-- Definitional formula for `YoungDiagram.distinctPairCoreIndepSets`. -/
theorem distinctPairCoreIndepSets_def (n : ℕ) :
    distinctPairCoreIndepSets n =
      (Finset.Icc 1 n).powerset.filter fun B ↦ ∀ x ∈ B, x + 1 ∉ B :=
  rfl

/-- Membership characterization for `YoungDiagram.distinctPairCoreIndepSets`. -/
@[simp, grind =]
theorem mem_distinctPairCoreIndepSets_iff {n : ℕ} {B : Finset ℕ} :
    B ∈ distinctPairCoreIndepSets n ↔ B ⊆ Finset.Icc 1 n ∧ ∀ x ∈ B, x + 1 ∉ B := by
  simp [distinctPairCoreIndepSets]

/-- Every element of a set in `YoungDiagram.distinctPairCoreIndepSets n` is strictly positive. -/
theorem pos_of_mem_distinctPairCoreIndepSets {n : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPairCoreIndepSets n) {x : ℕ} (hx : x ∈ B) : 0 < x :=
  (Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB).1 hx)).1

/-- At $n = 0$, `YoungDiagram.distinctPairCoreIndepSets 0 = {∅}`. -/
@[simp, grind =]
theorem distinctPairCoreIndepSets_zero : distinctPairCoreIndepSets 0 = {∅} := by
  ext B
  simp only [mem_distinctPairCoreIndepSets_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hsub, _⟩ ↦ Finset.subset_empty.mp fun x hx ↦ ?_, fun h ↦ by subst h; simp⟩
  have := Finset.mem_Icc.mp (hsub hx); omega

/-- At $n = 1$, `YoungDiagram.distinctPairCoreIndepSets 1 = {∅, {1}}`. -/
@[simp, grind =]
theorem distinctPairCoreIndepSets_one : distinctPairCoreIndepSets 1 = {∅, {1}} := by
  ext B
  simp only [mem_distinctPairCoreIndepSets_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, _⟩
    exact Finset.subset_singleton_iff.mp fun x hx ↦
      Finset.mem_singleton.mpr (by have := Finset.mem_Icc.mp (hsub hx); omega)
  · rintro (rfl | rfl) <;> simp

/-- Disjointness of the non-containing and containing branches in
`YoungDiagram.distinctPairCoreIndepSets (n + 2)`. -/
theorem disjoint_distinctPairCoreIndepSets_add_two (n : ℕ) :
    Disjoint (distinctPairCoreIndepSets (n + 1))
      ((distinctPairCoreIndepSets n).image (insert (n + 2))) := by
  rw [Finset.disjoint_left]
  intro B hB1 hB2
  rcases Finset.mem_image.mp hB2 with ⟨B', _, rfl⟩
  have := Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB1).1
    (Finset.mem_insert_self (n + 2) B'))
  omega

/-- Injectivity of `insert (n + 2)` on `YoungDiagram.distinctPairCoreIndepSets n`. -/
theorem injOn_insert_distinctPairCoreIndepSets (n : ℕ) :
    Set.InjOn (insert (n + 2)) (distinctPairCoreIndepSets n : Set (Finset ℕ)) := by
  intro B₁ hB₁ B₂ hB₂ hEq
  rw [Finset.mem_coe] at hB₁ hB₂
  have hn1 : n + 2 ∉ B₁ := fun h ↦ by
    have := Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB₁).1 h); omega
  have hn2 : n + 2 ∉ B₂ := fun h ↦ by
    have := Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB₂).1 h); omega
  simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using
    congrArg (fun S : Finset ℕ ↦ S.erase (n + 2)) hEq

/-- Recursive decomposition of `YoungDiagram.distinctPairCoreIndepSets (n + 2)`. -/
theorem distinctPairCoreIndepSets_add_two (n : ℕ) :
    distinctPairCoreIndepSets (n + 2) =
      distinctPairCoreIndepSets (n + 1) ∪
        (distinctPairCoreIndepSets n).image (insert (n + 2)) := by
  ext B
  simp only [mem_distinctPairCoreIndepSets_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hno⟩
    by_cases hn : n + 2 ∈ B
    · refine Or.inr ⟨B.erase (n + 2), ⟨fun x hx ↦ ?_, fun x hx hsucc ↦ ?_⟩,
        Finset.insert_erase hn⟩
      · have hxB := Finset.erase_subset _ _ hx
        have hmem := Finset.mem_Icc.mp (hsub hxB)
        have hne2 : x ≠ n + 2 := (Finset.mem_erase.mp hx).1
        have hne1 : x ≠ n + 1 := fun h ↦ hno x hxB (by simpa [h] using hn)
        exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
      · exact hno x (Finset.erase_subset _ _ hx) (Finset.erase_subset _ _ hsucc)
    · refine Or.inl ⟨fun x hx ↦ ?_, hno⟩
      have hmem := Finset.mem_Icc.mp (hsub hx)
      have hne2 : x ≠ n + 2 := fun h ↦ hn (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
  · rintro (⟨hsub, hno⟩ | ⟨B', ⟨hsub, hno⟩, rfl⟩)
    · exact ⟨fun x hx ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (hsub hx)).1, by have := (Finset.mem_Icc.mp (hsub hx)).2; omega⟩, hno⟩
    · refine ⟨fun x hx ↦ ?_, fun x hx hsucc ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hmem := Finset.mem_Icc.mp (hsub hx')
          exact Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hsucc with h1 | h2
        · omega
        · have := Finset.mem_Icc.mp (hsub h2); omega
        · have := Finset.mem_Icc.mp (hsub hx'); omega
        · exact hno x hx' h2

private theorem sum_distinctPairCoreIndepSets_add_two {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Finset ℕ → M) :
    ∑ B ∈ distinctPairCoreIndepSets (n + 2), f B =
      (∑ B ∈ distinctPairCoreIndepSets (n + 1), f B) +
        ∑ B ∈ distinctPairCoreIndepSets n, f (insert (n + 2) B) := by
  rw [distinctPairCoreIndepSets_add_two,
    Finset.sum_union (disjoint_distinctPairCoreIndepSets_add_two n),
    Finset.sum_image (injOn_insert_distinctPairCoreIndepSets n)]

/-- The number of subsets in `YoungDiagram.distinctPairCoreIndepSets n` equals $F_{n + 2}$. -/
@[simp]
theorem card_distinctPairCoreIndepSets (n : ℕ) :
    (distinctPairCoreIndepSets n).card = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more n ih0 ih1 =>
    rw [distinctPairCoreIndepSets_add_two,
      Finset.card_union_of_disjoint (disjoint_distinctPairCoreIndepSets_add_two n),
      Finset.card_image_of_injOn (injOn_insert_distinctPairCoreIndepSets n), ih1, ih0,
      show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two (n := n + 2),
      show n + 2 + 1 = n + 1 + 2 from by omega]
    omega

/-- The finite set of strict $(t, t+1)$-core Young diagrams, defined as the image of
`YoungDiagram.distinctPairCoreIndepSets (t - 1)` under `YoungDiagram.ofBetaSet`. -/
def distinctPairCoreSet (t : ℕ) : Finset YoungDiagram :=
  (distinctPairCoreIndepSets (t - 1)).image YoungDiagram.ofBetaSet

/-- Definitional formula for `YoungDiagram.distinctPairCoreSet`. -/
theorem distinctPairCoreSet_def (t : ℕ) :
    distinctPairCoreSet t = (distinctPairCoreIndepSets (t - 1)).image YoungDiagram.ofBetaSet :=
  rfl

/-- Membership characterization for `YoungDiagram.distinctPairCoreSet` in terms of $\beta$-sets. -/
theorem mem_distinctPairCoreSet_iff_betaSet {t : ℕ} {μ : YoungDiagram} :
    μ ∈ distinctPairCoreSet t ↔ μ.betaSet ∈ distinctPairCoreIndepSets (t - 1) := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨B, hB, rfl⟩
    rwa [betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_distinctPairCoreIndepSets hB hx)]
  · intro h
    exact Finset.mem_image.mpr ⟨μ.betaSet, h, ofBetaSet_betaSet μ⟩

/-- For $1 \le t$, `YoungDiagram.distinctPairCoreSet t` consists precisely of the strict
$(t, t+1)$-core Young diagrams. -/
theorem mem_distinctPairCoreSet_iff {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} :
    μ ∈ distinctPairCoreSet t ↔ μ.IsPairCore t (t + 1) ∧ μ.IsStrictPartition := by
  rw [mem_distinctPairCoreSet_iff_betaSet, mem_distinctPairCoreIndepSets_iff,
    isPairCore_succ_and_isStrictPartition_iff_betaSet ht]

/-- Injectivity of `YoungDiagram.ofBetaSet` on `YoungDiagram.distinctPairCoreIndepSets n`. -/
theorem injOn_ofBetaSet_distinctPairCoreIndepSets (n : ℕ) :
    Set.InjOn YoungDiagram.ofBetaSet (distinctPairCoreIndepSets n) := by
  intro B₁ hB₁ B₂ hB₂ hEq
  rw [Finset.mem_coe] at hB₁ hB₂
  have h1 := betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_distinctPairCoreIndepSets hB₁ hx)
  have h2 := betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_distinctPairCoreIndepSets hB₂ hx)
  rw [← h1, ← h2, hEq]

/-- The cardinality of `YoungDiagram.distinctPairCoreSet t` equals
`(YoungDiagram.distinctPairCoreIndepSets (t - 1)).card`. -/
theorem card_distinctPairCoreSet_eq (t : ℕ) :
    (distinctPairCoreSet t).card = (distinctPairCoreIndepSets (t - 1)).card :=
  Finset.card_image_of_injOn (injOn_ofBetaSet_distinctPairCoreIndepSets (t - 1))

/-- For $1 \le t$, the number of strict $(t, t+1)$-core Young diagrams equals $F_{t + 1}$. -/
theorem card_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    (distinctPairCoreSet t).card = Nat.fib (t + 1) := by
  rw [card_distinctPairCoreSet_eq, card_distinctPairCoreIndepSets]
  congr 1; omega

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- The finite set of all distinct-part $(t, t+1)$-core integer partitions (packaged as pairs
`⟨n, p⟩` with `p : n.Partition`), obtained from `YoungDiagram.distinctPairCoreSet t` via
`TauCeti.shapePartition`. -/
def distinctPairCoreSet (t : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (YoungDiagram.distinctPairCoreSet t).image fun μ ↦ ⟨μ.card, TauCeti.shapePartition μ⟩

/-- Definitional formula for `Nat.Partition.distinctPairCoreSet`. -/
theorem distinctPairCoreSet_def (t : ℕ) :
    distinctPairCoreSet t =
      (YoungDiagram.distinctPairCoreSet t).image fun μ ↦ ⟨μ.card, TauCeti.shapePartition μ⟩ :=
  rfl

private theorem sigma_partition_ext {m n : ℕ} {q : m.Partition} {p : n.Partition}
    (h : m = n) (hp : q.parts = p.parts) :
    (⟨m, q⟩ : Σ k : ℕ, k.Partition) = ⟨n, p⟩ := by
  subst h
  exact congrArg (Sigma.mk m) (Nat.Partition.ext hp)

private theorem sigma_shapePartition_ofPartition {n : ℕ} (p : n.Partition) :
    (⟨(YoungDiagram.ofPartition p).card,
        TauCeti.shapePartition (YoungDiagram.ofPartition p)⟩ : Σ k : ℕ, k.Partition) =
      ⟨n, p⟩ := by
  refine sigma_partition_ext (YoungDiagram.card_ofPartition p) ?_
  rw [TauCeti.shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.sort_eq]

private theorem sigma_shapePartition_injective :
    Function.Injective (fun μ : YoungDiagram ↦
      (⟨μ.card, TauCeti.shapePartition μ⟩ : Σ k : ℕ, k.Partition)) := by
  intro μ₁ μ₂ hEq
  have hof := congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) hEq
  simpa only [TauCeti.ofPartition_shapePartition] using hof

/-- For $1 \le t$, a pair `x : Σ n : ℕ, n.Partition` belongs to
`Nat.Partition.distinctPairCoreSet t` if and only if `x.2` has distinct parts and is a
$(t, t+1)$-core partition. -/
theorem mem_distinctPairCoreSet_iff {t : ℕ} (ht : 1 ≤ t) {x : Σ n : ℕ, n.Partition} :
    x ∈ distinctPairCoreSet t ↔ x.2 ∈ Nat.Partition.distincts x.1 ∧ x.2.IsPairCore t (t + 1) := by
  rcases x with ⟨n, p⟩
  dsimp only
  rw [mem_distincts_iff_isStrictPartition, isPairCore_iff, and_comm,
    ← YoungDiagram.mem_distinctPairCoreSet_iff ht]
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨μ, hμ, hEq⟩
    have hof := congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) hEq
    rw [TauCeti.ofPartition_shapePartition] at hof
    exact hof ▸ hμ
  · intro h
    exact Finset.mem_image.mpr
      ⟨YoungDiagram.ofPartition p, h, sigma_shapePartition_ofPartition p⟩

/-- **Part (1) of Amdeberhan's conjecture**: for $1 \le t$, the number of distinct-part
$(t, t+1)$-core partitions equals $F_{t + 1}$. -/
theorem card_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    (distinctPairCoreSet t).card = Nat.fib (t + 1) := by
  rw [distinctPairCoreSet, Finset.card_image_of_injective _ sigma_shapePartition_injective,
    YoungDiagram.card_distinctPairCoreSet ht]

/-- **Fibonacci recurrence for distinct-part $(t, t+1)$-core partitions**: for $3 \le t$,
$|(t, t+1)\text{-cores}| = |(t-1, t)\text{-cores}| + |(t-2, t-1)\text{-cores}|$. -/
theorem card_distinctPairCoreSet_recurrence {t : ℕ} (ht : 3 ≤ t) :
    (distinctPairCoreSet t).card =
      (distinctPairCoreSet (t - 1)).card + (distinctPairCoreSet (t - 2)).card := by
  rw [card_distinctPairCoreSet (by omega), card_distinctPairCoreSet (by omega),
    card_distinctPairCoreSet (by omega)]
  rw [show t + 1 = (t - 2 + 1) + 2 by omega, show t - 1 + 1 = (t - 2 + 1) + 1 by omega,
    Nat.fib_add_two, add_comm]

end Nat.Partition

/-! ### Part 1 continued: Ordinary generating function (`\eqref{egen1*}`) -/

namespace PowerSeries
open _root_.PowerSeries

/-- Over any commutative ring $R$, multiplying $1 - X - X^2$ by $\sum_{t=0}^\infty F_{t+1} X^t$
yields $1$ in $R\llbracket X \rrbracket$. -/
theorem mul_mk_fib_succ (R : Type*) [CommRing R] :
    (1 - X - X ^ 2 : R⟦X⟧) * mk (fun t : ℕ ↦ (Nat.fib (t + 1) : R)) = 1 := by
  set A : R⟦X⟧ := mk fun t : ℕ ↦ (Nat.fib (t + 1) : R)
  ext n
  have hmul : (1 - X - X ^ 2 : R⟦X⟧) * A = A - X * A - X * (X * A) := by ring
  rw [hmul, coeff_one]
  rcases n with _ | _ | n
  · simp [A]
  · simp [A]
  · simp only [map_sub, coeff_succ_X_mul, coeff_mk, A]
    rw [Nat.fib_add_two]; push_cast; ring

/-- Over any commutative ring $R$, $\sum_{t=0}^\infty F_{t+1} X^t$ equals the formal unit inverse
`(1 - X - X ^ 2).invOfUnit 1` in $R\llbracket X \rrbracket$. -/
theorem mk_fib_succ_eq_invOfUnit (R : Type*) [CommRing R] :
    mk (fun t : ℕ ↦ (Nat.fib (t + 1) : R)) = (1 - X - X ^ 2 : R⟦X⟧).invOfUnit 1 := by
  have hconst : constantCoeff (1 - X - X ^ 2 : R⟦X⟧) = ((1 : Rˣ) : R) := by
    simp [map_sub, map_pow]
  have h := congrArg ((1 - X - X ^ 2 : R⟦X⟧).invOfUnit 1 * ·) (mul_mk_fib_succ R)
  rwa [mul_one, ← mul_assoc, invOfUnit_mul _ 1 hconst, one_mul] at h

/-- Over any field $K$, $\sum_{t=0}^\infty F_{t+1} X^t = (1 - X - X^2)^{-1}$ in
$K\llbracket X \rrbracket$. -/
theorem mk_fib_succ_eq_inv (K : Type*) [Field K] :
    mk (fun t : ℕ ↦ (Nat.fib (t + 1) : K)) = (1 - X - X ^ 2 : K⟦X⟧)⁻¹ := by
  have hconst : constantCoeff (1 - X - X ^ 2 : K⟦X⟧) ≠ 0 := by simp [map_sub, map_pow]
  rw [eq_inv_iff_mul_eq_one hconst, mul_comm]
  exact mul_mk_fib_succ K

section Topological

open scoped _root_.PowerSeries.WithPiTopology

/-- Over any topological field $K$, the series $\sum_{t=0}^\infty F_{t+1} X^t$ converges in the
product topology on $K\llbracket X \rrbracket$ to $(1 - X - X^2)^{-1}$. -/
theorem hasSum_monomial_fib_succ (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun t : ℕ ↦ monomial t (Nat.fib (t + 1) : K)) (1 - X - X ^ 2 : K⟦X⟧)⁻¹ := by
  rw [← mk_fib_succ_eq_inv K]
  simpa using hasSum_of_monomials_self (mk fun t : ℕ ↦ (Nat.fib (t + 1) : K))

end Topological

end PowerSeries

/-! ### Part 2: Total length, total size, generating series, and average size -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- Total number of parts (equivalently $\beta$-set cardinalities) across all elements of
`YoungDiagram.distinctPairCoreIndepSets n`. -/
def distinctPairCoreLenSum (n : ℕ) : ℕ :=
  ∑ B ∈ distinctPairCoreIndepSets n, B.card

/-- Definitional formula for `YoungDiagram.distinctPairCoreLenSum`. -/
theorem distinctPairCoreLenSum_def (n : ℕ) :
    distinctPairCoreLenSum n = ∑ B ∈ distinctPairCoreIndepSets n, B.card :=
  rfl

/-- At $n = 0$, `YoungDiagram.distinctPairCoreLenSum 0 = 0`. -/
@[simp]
theorem distinctPairCoreLenSum_zero : distinctPairCoreLenSum 0 = 0 := by
  simp [distinctPairCoreLenSum]

/-- At $n = 1$, `YoungDiagram.distinctPairCoreLenSum 1 = 1`. -/
@[simp]
theorem distinctPairCoreLenSum_one : distinctPairCoreLenSum 1 = 1 := by
  simp [distinctPairCoreLenSum]

/-- Coupled Fibonacci recurrence for `YoungDiagram.distinctPairCoreLenSum`:
$L_{n + 2} = L_{n + 1} + L_n + F_{n + 2}$. -/
theorem distinctPairCoreLenSum_recurrence (n : ℕ) :
    distinctPairCoreLenSum (n + 2) =
      distinctPairCoreLenSum (n + 1) + distinctPairCoreLenSum n + Nat.fib (n + 2) := by
  rw [distinctPairCoreLenSum_def, sum_distinctPairCoreIndepSets_add_two]
  have hinsert : ∑ B ∈ distinctPairCoreIndepSets n, (insert (n + 2) B).card =
      ∑ B ∈ distinctPairCoreIndepSets n, (B.card + 1) :=
    Finset.sum_congr rfl fun B hB ↦ Finset.card_insert_of_notMem fun h ↦ by
      have := Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB).1 h); omega
  rw [hinsert, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    card_distinctPairCoreIndepSets]
  simp only [distinctPairCoreLenSum_def]
  omega

/-- Complementary sum identity for `YoungDiagram.distinctPairCoreLenSum`:
$L_{n + 2} + L_n = (n + 2) F_{n + 2}$. -/
theorem distinctPairCoreLenSum_add_two_add (n : ℕ) :
    distinctPairCoreLenSum (n + 2) + distinctPairCoreLenSum n = (n + 2) * Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h2 : distinctPairCoreLenSum 2 = 2 := by rw [distinctPairCoreLenSum_recurrence 0]; simp
    simp [h2]
  | one =>
    have h2 : distinctPairCoreLenSum 2 = 2 := by rw [distinctPairCoreLenSum_recurrence 0]; simp
    have h3 : distinctPairCoreLenSum 3 = 5 := by
      have hr := distinctPairCoreLenSum_recurrence 1
      have hf : Nat.fib 3 = 2 := by decide
      rw [show (1 : ℕ) + 2 = 3 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
        distinctPairCoreLenSum_one, h2, hf] at hr
      omega
    have hf : Nat.fib 3 = 2 := by decide
    simp [h3, hf]
  | more n ih0 ih1 =>
    have hr2 := distinctPairCoreLenSum_recurrence (n + 2)
    have hr0 := distinctPairCoreLenSum_recurrence n
    rw [show n + 2 + 2 = n + 4 from rfl, show n + 2 + 1 = n + 3 from rfl] at hr2
    have ih1' : distinctPairCoreLenSum (n + 3) + distinctPairCoreLenSum (n + 1) =
        (n + 3) * Nat.fib (n + 3) := by
      rw [show n + 1 + 2 = n + 3 from rfl] at ih1
      exact ih1
    have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have hadd :
        distinctPairCoreLenSum (n + 4) + distinctPairCoreLenSum (n + 2) =
          (distinctPairCoreLenSum (n + 3) + distinctPairCoreLenSum (n + 1)) +
            (distinctPairCoreLenSum (n + 2) + distinctPairCoreLenSum n) +
            Nat.fib (n + 4) + Nat.fib (n + 2) := by
      omega
    rw [show n + 2 + 2 = n + 4 from rfl, hadd, ih1', ih0]
    nlinarith [hfib]

/-- Total cell size across all Young diagrams reconstructed from
`YoungDiagram.distinctPairCoreIndepSets n`. -/
def distinctPairCoreSizeSum (n : ℕ) : ℕ :=
  ∑ B ∈ distinctPairCoreIndepSets n, (ofBetaSet B).card

/-- Definitional formula for `YoungDiagram.distinctPairCoreSizeSum`. -/
theorem distinctPairCoreSizeSum_def (n : ℕ) :
    distinctPairCoreSizeSum n = ∑ B ∈ distinctPairCoreIndepSets n, (ofBetaSet B).card :=
  rfl

/-- At $n = 0$, `YoungDiagram.distinctPairCoreSizeSum 0 = 0`. -/
@[simp]
theorem distinctPairCoreSizeSum_zero : distinctPairCoreSizeSum 0 = 0 := by
  simp [distinctPairCoreSizeSum]

/-- At $n = 1$, `YoungDiagram.distinctPairCoreSizeSum 1 = 1`. -/
@[simp]
theorem distinctPairCoreSizeSum_one : distinctPairCoreSizeSum 1 = 1 := by
  simp only [distinctPairCoreSizeSum, distinctPairCoreIndepSets_one]
  rw [Finset.sum_pair (Finset.empty_ne_singleton 1)]
  have h1 : (ofBetaSet {1}).card = 1 := by rw [card_ofBetaSet (by simp)]; simp
  simp [h1]

private theorem card_ofBetaSet_insert_of_forall_lt {B : Finset ℕ} {m : ℕ} (hm_pos : 0 < m)
    (hpos : ∀ x ∈ B, 0 < x) (hlt : ∀ x ∈ B, x < m) (hle : B.card ≤ m) :
    (ofBetaSet (insert m B)).card + B.card = (ofBetaSet B).card + m := by
  have hm : m ∉ B := fun h ↦ (hlt m h).false
  have hpos_ins : ∀ x ∈ insert m B, 0 < x := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hm_pos) (hpos x)
  have hcs : (B.card + 1).choose 2 = B.card.choose 2 + B.card := by
    rw [show B.card + 1 = B.card.succ from rfl, Nat.choose_succ_succ' B.card 1,
      show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_one_right]
    ring
  rw [card_ofBetaSet hpos_ins, card_ofBetaSet hpos, Finset.sum_insert hm,
    Finset.card_insert_of_notMem hm, hcs]
  have hchoose_le : B.card.choose 2 ≤ ∑ h ∈ B, h := Finset.choose_two_card_le_sum B
  omega

/-- Coupled recurrence for `YoungDiagram.distinctPairCoreSizeSum`:
$S_{n + 2} = S_{n + 1} + S_n + L_{n + 2}$. -/
theorem distinctPairCoreSizeSum_recurrence (n : ℕ) :
    distinctPairCoreSizeSum (n + 2) =
      distinctPairCoreSizeSum (n + 1) + distinctPairCoreSizeSum n +
        distinctPairCoreLenSum (n + 2) := by
  have hsum := sum_distinctPairCoreIndepSets_add_two n (fun B ↦ (ofBetaSet B).card)
  change distinctPairCoreSizeSum (n + 2) =
      distinctPairCoreSizeSum (n + 1) +
        ∑ B ∈ distinctPairCoreIndepSets n, (ofBetaSet (insert (n + 2) B)).card at hsum
  have hadd_len :
      (∑ B ∈ distinctPairCoreIndepSets n, (ofBetaSet (insert (n + 2) B)).card) +
          distinctPairCoreLenSum n =
        distinctPairCoreSizeSum n + (n + 2) * Nat.fib (n + 2) := by
    rw [distinctPairCoreLenSum_def, ← Finset.sum_add_distrib]
    have hcongr :
        ∑ B ∈ distinctPairCoreIndepSets n, ((ofBetaSet (insert (n + 2) B)).card + B.card) =
          ∑ B ∈ distinctPairCoreIndepSets n, ((ofBetaSet B).card + (n + 2)) := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hsub := (mem_distinctPairCoreIndepSets_iff.mp hB).1
      have hcard_le : B.card ≤ n + 2 := by
        have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
      exact card_ofBetaSet_insert_of_forall_lt (by omega)
        (fun x hx ↦ pos_of_mem_distinctPairCoreIndepSets hB hx)
        (fun x hx ↦ by have := Finset.mem_Icc.mp (hsub hx); omega) hcard_le
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      card_distinctPairCoreIndepSets, mul_comm (Nat.fib (n + 2)) (n + 2)]
    rfl
  have hcomp := distinctPairCoreLenSum_add_two_add n
  omega

/-- The sum of partition sizes in `Nat.Partition.distinctPairCoreSet t` equals
`YoungDiagram.distinctPairCoreSizeSum (t - 1)`. -/
theorem sum_card_distinctPairCoreSet_eq_sizeSum (t : ℕ) :
    ∑ x ∈ Nat.Partition.distinctPairCoreSet t, x.1 = distinctPairCoreSizeSum (t - 1) := by
  rw [Nat.Partition.distinctPairCoreSet_def,
    Finset.sum_image (fun μ₁ _ μ₂ _ h ↦ by
      have := congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) h
      simpa only [TauCeti.ofPartition_shapePartition] using this)]
  dsimp only
  rw [distinctPairCoreSet_def, Finset.sum_image (injOn_ofBetaSet_distinctPairCoreIndepSets (t - 1))]
  rfl

end YoungDiagram

namespace PowerSeries
open _root_.PowerSeries

/-- Generating-series equation $(1 - X - X^2) L(X) = X A(X)$ in $\mathbb{Z}\llbracket X \rrbracket$
for $L(X) = \sum_{n=0}^\infty L_n X^n$. -/
theorem mul_mk_distinctPairCoreLenSum :
    (1 - X - X ^ 2 : ℤ⟦X⟧) * mk (fun n : ℕ ↦ (YoungDiagram.distinctPairCoreLenSum n : ℤ)) =
      X * mk (fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ)) := by
  set L : ℤ⟦X⟧ := mk fun n : ℕ ↦ (YoungDiagram.distinctPairCoreLenSum n : ℤ)
  set A : ℤ⟦X⟧ := mk fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ)
  ext n
  have hmul : (1 - X - X ^ 2 : ℤ⟦X⟧) * L = L - X * L - X * (X * L) := by ring
  rw [hmul]
  rcases n with _ | _ | n
  · simp [L]
  · simp [L, A]
  · simp only [map_sub, coeff_succ_X_mul, coeff_mk, L, A]
    rw [YoungDiagram.distinctPairCoreLenSum_recurrence n]; push_cast; ring

/-- Generating-series equation $(1 - X - X^2) S(X) = L(X)$ in $\mathbb{Z}\llbracket X \rrbracket$
for $S(X) = \sum_{n=0}^\infty S_n X^n$. -/
theorem mul_mk_distinctPairCoreSizeSum :
    (1 - X - X ^ 2 : ℤ⟦X⟧) * mk (fun n : ℕ ↦ (YoungDiagram.distinctPairCoreSizeSum n : ℤ)) =
      mk (fun n : ℕ ↦ (YoungDiagram.distinctPairCoreLenSum n : ℤ)) := by
  set S : ℤ⟦X⟧ := mk fun n : ℕ ↦ (YoungDiagram.distinctPairCoreSizeSum n : ℤ)
  set L : ℤ⟦X⟧ := mk fun n : ℕ ↦ (YoungDiagram.distinctPairCoreLenSum n : ℤ)
  ext n
  have hmul : (1 - X - X ^ 2 : ℤ⟦X⟧) * S = S - X * S - X * (X * S) := by ring
  rw [hmul]
  rcases n with _ | _ | n
  · simp [S, L]
  · simp [S, L]
  · simp only [map_sub, coeff_succ_X_mul, coeff_mk, S, L]
    rw [YoungDiagram.distinctPairCoreSizeSum_recurrence n]; push_cast; ring

/-- Closed form $S(X) = X A(X)^3$ in $\mathbb{Z}\llbracket X \rrbracket$ for the total-size
generating series of distinct-part $(t, t+1)$-core partitions. -/
theorem mk_distinctPairCoreSizeSum_eq :
    mk (fun n : ℕ ↦ (YoungDiagram.distinctPairCoreSizeSum n : ℤ)) =
      X * (mk (fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ))) ^ 3 := by
  set A : ℤ⟦X⟧ := mk fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ)
  set L : ℤ⟦X⟧ := mk fun n : ℕ ↦ (YoungDiagram.distinctPairCoreLenSum n : ℤ)
  set S : ℤ⟦X⟧ := mk fun n : ℕ ↦ (YoungDiagram.distinctPairCoreSizeSum n : ℤ)
  have hinv : A * (1 - X - X ^ 2 : ℤ⟦X⟧) = 1 := by rw [mul_comm]; exact mul_mk_fib_succ ℤ
  have hL : L = X * A ^ 2 := by
    calc L = (A * (1 - X - X ^ 2)) * L := by rw [hinv, one_mul]
      _ = A * ((1 - X - X ^ 2) * L) := by ring
      _ = A * (X * A) := by rw [mul_mk_distinctPairCoreLenSum]
      _ = X * A ^ 2 := by ring
  calc S = (A * (1 - X - X ^ 2)) * S := by rw [hinv, one_mul]
    _ = A * ((1 - X - X ^ 2) * S) := by ring
    _ = A * L := by rw [mul_mk_distinctPairCoreSizeSum]
    _ = A * (X * A ^ 2) := by rw [hL]
    _ = X * A ^ 3 := by ring

end PowerSeries

namespace Nat.Partition
open _root_.Nat.Partition

private theorem sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc 1 N, f x = ∑ x ∈ Finset.range N, f (x + 1) := by
  refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
  · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega)
  · intro x₁ hx₁ x₂ hx₂ h
    have := Finset.mem_Icc.mp hx₁; have := Finset.mem_Icc.mp hx₂; omega
  · intro y hy; rw [Finset.mem_range] at hy
    exact ⟨y + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro x hx; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hx).1]

private theorem coeff_fib_cube (m : ℕ) :
    ((PowerSeries.mk fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ)) ^ 3).coeff m =
      ∑ i ∈ Finset.Icc 1 (m + 3), ∑ j ∈ Finset.Icc 1 (m + 3),
        ∑ k ∈ Finset.Icc 1 (m + 3),
          if i + j + k = m + 3 then (Nat.fib i * Nat.fib j * Nat.fib k : ℤ) else 0 := by
  set A : ℤ⟦X⟧ := PowerSeries.mk fun t : ℕ ↦ (Nat.fib (t + 1) : ℤ)
  have hsq : ∀ n : ℕ, (A * A).coeff n =
      ∑ j ∈ Finset.range (n + 1), (Nat.fib (j + 1) * Nat.fib (n - j + 1) : ℤ) := by
    intro n
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * A.coeff j) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [A]
  have hcube : (A ^ 3).coeff m =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        (Nat.fib (i + 1) * Nat.fib (j + 1) * Nat.fib (m - i - j + 1) : ℤ) := by
    rw [show A ^ 3 = A * (A * A) by ring, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ A.coeff i * (A * A).coeff j) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PowerSeries.coeff_mk, A]; ring
  rw [hcube]
  symm
  simp_rw [sum_Icc_one_eq_sum_range]
  have hinner : ∀ a b : ℕ,
      (∑ c ∈ Finset.range (m + 3),
        if a + 1 + (b + 1) + (c + 1) = m + 3 then
          (Nat.fib (a + 1) * Nat.fib (b + 1) * Nat.fib (c + 1) : ℤ)
        else 0) =
      if a + b ≤ m then
        (Nat.fib (a + 1) * Nat.fib (b + 1) * Nat.fib (m - a - b + 1) : ℤ)
      else 0 := by
    intro a b
    by_cases hab : a + b ≤ m
    · rw [ite_eq_left hab, Finset.sum_eq_single (m - a - b)]
      · rw [ite_eq_left (by omega)]
      · intro c _ hne; exact ite_eq_right (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hab]; exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right (by omega)
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 1 ≤ m + 3))]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m - a + 1 ≤ m + 3))]
    · exact Finset.sum_congr rfl fun b hb ↦
        ite_eq_left (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega)
    · intro b _ hnb; rw [Finset.mem_range] at hnb; exact ite_eq_right (by omega)
  · intro a _ hna; rw [Finset.mem_range] at hna
    exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by omega)

/-- **Part (2) of Amdeberhan's conjecture (total size)**: for $1 \le t$, the sum of sizes of all
distinct-part $(t, t+1)$-core partitions equals
$\sum_{\substack{i+j+k=t+1 \\ i,j,k \ge 1}} F_i F_j F_k$. -/
theorem sum_card_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    ∑ x ∈ distinctPairCoreSet t, x.1 =
      ∑ i ∈ Finset.Icc 1 (t + 1), ∑ j ∈ Finset.Icc 1 (t + 1),
        ∑ k ∈ Finset.Icc 1 (t + 1),
          if i + j + k = t + 1 then Nat.fib i * Nat.fib j * Nat.fib k else 0 := by
  rw [YoungDiagram.sum_card_distinctPairCoreSet_eq_sizeSum t]
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · rw [Nat.sub_self, YoungDiagram.distinctPairCoreSizeSum_zero]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
      Finset.sum_eq_zero fun k hk ↦ ?_
    have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Icc.mp hj).1
    have := (Finset.mem_Icc.mp hk).1; exact ite_eq_right (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    have hcoeff := congrArg (PowerSeries.coeff (m + 1)) PowerSeries.mk_distinctPairCoreSizeSum_eq
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, coeff_fib_cube m] at hcoeff
    rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 + 1 = m + 3 from rfl]
    exact Int.ofNat.inj (by simpa [Nat.cast_sum, apply_ite Nat.cast] using hcoeff)

/-- Filtered triple-sum form of `Nat.Partition.sum_card_distinctPairCoreSet`. -/
theorem sum_card_distinctPairCoreSet_filter {t : ℕ} (ht : 1 ≤ t) :
    ∑ x ∈ distinctPairCoreSet t, x.1 =
      ∑ ijk ∈ (Finset.Icc 1 (t + 1) ×ˢ Finset.Icc 1 (t + 1) ×ˢ
        Finset.Icc 1 (t + 1)).filter (fun x ↦ x.1 + x.2.1 + x.2.2 = t + 1),
          Nat.fib ijk.1 * Nat.fib ijk.2.1 * Nat.fib ijk.2.2 := by
  rw [sum_card_distinctPairCoreSet ht, Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]

/-- **Part (2) of Amdeberhan's conjecture (average size)**: for $1 \le t$, the average size of a
distinct-part $(t, t+1)$-core partition equals
$\sum_{\substack{i+j+k=t+1 \\ i,j,k \ge 1}} \frac{F_i F_j F_k}{F_{t+1}}$. -/
theorem avg_card_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    (∑ x ∈ distinctPairCoreSet t, (x.1 : ℚ)) / ((distinctPairCoreSet t).card : ℚ) =
      ∑ i ∈ Finset.Icc 1 (t + 1), ∑ j ∈ Finset.Icc 1 (t + 1),
        ∑ k ∈ Finset.Icc 1 (t + 1),
          if i + j + k = t + 1 then
            (Nat.fib i * Nat.fib j * Nat.fib k : ℚ) / (Nat.fib (t + 1) : ℚ)
          else 0 := by
  rw [card_distinctPairCoreSet ht]
  have hsum : (∑ x ∈ distinctPairCoreSet t, (x.1 : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (t + 1), ∑ j ∈ Finset.Icc 1 (t + 1),
        ∑ k ∈ Finset.Icc 1 (t + 1),
          if i + j + k = t + 1 then (Nat.fib i * Nat.fib j * Nat.fib k : ℚ) else 0 := by
    have hnat := congrArg (Nat.cast (R := ℚ)) (sum_card_distinctPairCoreSet ht)
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_mul, Nat.cast_zero] using hnat
  rw [hsum, div_eq_mul_inv]
  simp_rw [Finset.sum_mul, ← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

/-- Filtered triple-sum form of `Nat.Partition.avg_card_distinctPairCoreSet`. -/
theorem avg_card_distinctPairCoreSet_filter {t : ℕ} (ht : 1 ≤ t) :
    (∑ x ∈ distinctPairCoreSet t, (x.1 : ℚ)) / ((distinctPairCoreSet t).card : ℚ) =
      ∑ ijk ∈ (Finset.Icc 1 (t + 1) ×ˢ Finset.Icc 1 (t + 1) ×ˢ
        Finset.Icc 1 (t + 1)).filter (fun x ↦ x.1 + x.2.1 + x.2.2 = t + 1),
          (Nat.fib ijk.1 * Nat.fib ijk.2.1 * Nat.fib ijk.2.2 : ℚ) /
            (Nat.fib (t + 1) : ℚ) := by
  rw [avg_card_distinctPairCoreSet ht, Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]

end Nat.Partition

/-! ### Parts 3 & 4: Largest size, count of largest-size partitions, and $t = 1$ erratum -/

namespace YoungDiagram
open _root_.YoungDiagram

private theorem betaDescElem_add_two_mul_le {n : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPairCoreIndepSets n) (r : Fin B.card) :
    betaDescElem B r + 2 * (r : ℕ) ≤ n := by
  obtain ⟨rval, hr⟩ := r
  dsimp only
  induction rval with
  | zero =>
    exact (Finset.mem_Icc.mp ((mem_distinctPairCoreIndepSets_iff.mp hB).1
      (betaDescElem_mem B ⟨0, hr⟩))).2
  | succ k ih =>
    have hk : k < B.card := by omega
    have hih := ih hk
    have hlt : betaDescElem B ⟨k + 1, hr⟩ < betaDescElem B ⟨k, hk⟩ :=
      strictAnti_betaDescElem B (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hnot : betaDescElem B ⟨k + 1, hr⟩ + 1 ∉ B :=
      (mem_distinctPairCoreIndepSets_iff.mp hB).2 _ (betaDescElem_mem B ⟨k + 1, hr⟩)
    have hne : betaDescElem B ⟨k + 1, hr⟩ + 1 ≠ betaDescElem B ⟨k, hk⟩ :=
      fun h ↦ hnot (h ▸ betaDescElem_mem B ⟨k, hk⟩)
    change betaDescElem B ⟨k + 1, hr⟩ + 2 * (k + 1) ≤ n
    omega

private theorem image_betaDescElem (B : Finset ℕ) :
    Finset.univ.image (betaDescElem B) = B :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact betaDescElem_mem B r)
    (by rw [Finset.card_image_of_injective _ (strictAnti_betaDescElem B).injective,
      Finset.card_fin])

private theorem sum_betaDescElem (B : Finset ℕ) :
    ∑ r : Fin B.card, betaDescElem B r = ∑ b ∈ B, b := by
  conv_rhs => rw [← image_betaDescElem B]
  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ (strictAnti_betaDescElem B).injective h)]

private theorem two_mul_choose_two_int (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hcast := congrArg (Nat.cast (R := ℤ)) hnat; push_cast [hk] at hcast; exact hcast

private theorem sum_fin_val_eq_choose_two (k : ℕ) :
    ∑ r : Fin k, (r : ℤ) = (k.choose 2 : ℤ) := by
  have hnat : ∑ r : Fin k, (r : ℕ) = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) k, Finset.sum_range_id, Nat.choose_two_right]
  simpa using congrArg (Nat.cast (R := ℤ)) hnat

private theorem six_mul_card_ofBetaSet_add_slack {t : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPairCoreIndepSets (t - 1)) :
    6 * ((ofBetaSet B).card : ℤ) +
        6 * ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) =
      (t : ℤ) * ((t : ℤ) + 1) -
        ((t : ℤ) - 3 * (B.card : ℤ)) * ((t : ℤ) + 1 - 3 * (B.card : ℤ)) := by
  have hpos : ∀ x ∈ B, 0 < x := fun x hx ↦ pos_of_mem_distinctPairCoreIndepSets hB hx
  have hcard : ((ofBetaSet B).card : ℤ) =
      (∑ b ∈ B, (b : ℤ)) - ((B.card.choose 2 : ℕ) : ℤ) := by
    rw [card_ofBetaSet hpos, Nat.cast_sub (Finset.choose_two_card_le_sum B), Nat.cast_sum]
  have hsum : ∑ r : Fin B.card, (betaDescElem B r : ℤ) = ∑ b ∈ B, (b : ℤ) := by
    rw [← Nat.cast_sum, sum_betaDescElem, Nat.cast_sum]
  have hslack :
      ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) =
        (B.card : ℤ) * ((t : ℤ) - 1) - 2 * ((B.card.choose 2 : ℕ) : ℤ) -
          ∑ b ∈ B, (b : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_fin_val_eq_choose_two, hsum]
  rw [hcard, hslack]
  have h2 := two_mul_choose_two_int B.card
  linarith

private theorem slack_nonneg {t : ℕ} (ht : 1 ≤ t) {B : Finset ℕ}
    (hB : B ∈ distinctPairCoreIndepSets (t - 1)) :
    0 ≤ ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) := by
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have hle := betaDescElem_add_two_mul_le hB r
  omega

private theorem prod_consecutive_nonneg (m : ℤ) : 0 ≤ m * (m + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · exact mul_nonneg hm (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos hm.le (by omega)

private theorem prod_consecutive_eq_zero_iff (m : ℤ) :
    m * (m + 1) = 0 ↔ m = 0 ∨ m = -1 := by
  rw [mul_eq_zero]
  exact ⟨fun h ↦ h.imp id (fun h' ↦ by omega), fun h ↦ h.imp id (fun h' ↦ by omega)⟩

private theorem prod_consecutive_eq_two_iff (m : ℤ) :
    m * (m + 1) = 2 ↔ m = 1 ∨ m = -2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  have hfac : (m - 1) * (m + 2) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).imp (fun hm ↦ by omega) (fun hm ↦ by omega)

private def maxPairCoreBetaSet (t k : ℕ) : Finset ℕ :=
  (Finset.range k).image fun r ↦ t - 1 - 2 * r

private theorem mem_maxPairCoreBetaSet_iff {t k x : ℕ} :
    x ∈ maxPairCoreBetaSet t k ↔ ∃ r < k, t - 1 - 2 * r = x := by
  simp [maxPairCoreBetaSet]

private theorem maxPairCoreBetaSet_mem_indepSets {t k : ℕ} (hk : 2 * k ≤ t) :
    maxPairCoreBetaSet t k ∈ distinctPairCoreIndepSets (t - 1) := by
  rw [mem_distinctPairCoreIndepSets_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx hsucc ↦ ?_⟩
  · rcases mem_maxPairCoreBetaSet_iff.mp hx with ⟨r, hr, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rcases mem_maxPairCoreBetaSet_iff.mp hx with ⟨r₁, hr₁, rfl⟩
    rcases mem_maxPairCoreBetaSet_iff.mp hsucc with ⟨r₂, hr₂, heq⟩
    omega

private theorem card_maxPairCoreBetaSet {t k : ℕ} (hk : 2 * k ≤ t) :
    (maxPairCoreBetaSet t k).card = k := by
  rw [maxPairCoreBetaSet, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  dsimp only at heq
  omega

private theorem betaDescElem_maxPairCoreBetaSet {t k : ℕ} (hk : 2 * k ≤ t)
    (r : Fin (maxPairCoreBetaSet t k).card) :
    betaDescElem (maxPairCoreBetaSet t k) r = t - 1 - 2 * (r : ℕ) := by
  have hc : (maxPairCoreBetaSet t k).card = k := card_maxPairCoreBetaSet hk
  have hfun :
      (fun j : Fin (maxPairCoreBetaSet t k).card ↦ t - 1 - 2 * (Fin.rev j : ℕ)) =
        ⇑((maxPairCoreBetaSet t k).orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun j ↦ ?_) (fun j₁ j₂ hlt ↦ ?_)
    · exact mem_maxPairCoreBetaSet_iff.mpr ⟨(Fin.rev j : ℕ), by omega, rfl⟩
    · have hj₁ : (Fin.rev j₁ : ℕ) < k := by omega
      have hj₂ : (Fin.rev j₂ : ℕ) < k := by omega
      have hrev : (Fin.rev j₂ : ℕ) < (Fin.rev j₁ : ℕ) := Fin.rev_lt_rev.mpr hlt
      omega
  have hcongr := congrFun hfun (Fin.rev r)
  rw [Fin.rev_rev] at hcongr
  rw [betaDescElem_apply]
  exact hcongr.symm

private theorem six_mul_card_ofBetaSet_maxPairCoreBetaSet {t k : ℕ} (hk : 2 * k ≤ t) :
    6 * ((ofBetaSet (maxPairCoreBetaSet t k)).card : ℤ) =
      (t : ℤ) * ((t : ℤ) + 1) -
        ((t : ℤ) - 3 * (k : ℤ)) * ((t : ℤ) + 1 - 3 * (k : ℤ)) := by
  have h6 := six_mul_card_ofBetaSet_add_slack (maxPairCoreBetaSet_mem_indepSets hk)
  have hslack :
      ∑ r : Fin (maxPairCoreBetaSet t k).card,
        (((t : ℤ) - 1 - 2 * (r : ℤ)) -
          (betaDescElem (maxPairCoreBetaSet t k) r : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [betaDescElem_maxPairCoreBetaSet hk r]
    have hc := card_maxPairCoreBetaSet hk
    have hr : (r : ℕ) < k := by omega
    omega
  rw [hslack, mul_zero, add_zero, card_maxPairCoreBetaSet hk] at h6
  exact h6

private theorem eq_maxPairCoreBetaSet_of_slack_zero {t : ℕ} (ht : 1 ≤ t) {B : Finset ℕ}
    (hB : B ∈ distinctPairCoreIndepSets (t - 1))
    (hzero : ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) = 0) :
    B = maxPairCoreBetaSet t B.card := by
  have hall : ∀ r : Fin B.card, betaDescElem B r = t - 1 - 2 * (r : ℕ) := by
    have hnn : ∀ r ∈ (Finset.univ : Finset (Fin B.card)),
        0 ≤ (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) := fun r _ ↦ by
      have hle := betaDescElem_add_two_mul_le hB r; omega
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    intro r
    have h0 := hterm r (Finset.mem_univ r)
    have hle := betaDescElem_add_two_mul_le hB r
    omega
  ext x
  conv_lhs => rw [← image_betaDescElem B]
  rw [Finset.mem_image, maxPairCoreBetaSet, Finset.mem_image]
  constructor
  · rintro ⟨r, _, rfl⟩
    exact ⟨r.1, Finset.mem_range.mpr r.isLt, (hall r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, hall ⟨r, hr⟩⟩

private theorem two_mul_choose_two_succ (t : ℕ) :
    2 * (t + 1).choose 2 = t * (t + 1) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (t + 1) t]
  exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (t + 1)).two_dvd)

private theorem six_mul_choose_two_div_three_of_mod_ne_one {t : ℕ} (hmod : t % 3 ≠ 1) :
    6 * (((t + 1).choose 2 / 3 : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) + 1) := by
  have h3dvd : 3 ∣ t * (t + 1) := by
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 2) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) (t + 1)
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) t
  have h3N : 3 ∣ (t + 1).choose 2 :=
    (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (by rwa [two_mul_choose_two_succ])
  have hnat : 6 * ((t + 1).choose 2 / 3) = t * (t + 1) := by
    rw [show 6 = 2 * 3 from rfl, mul_assoc, Nat.mul_div_cancel' h3N, two_mul_choose_two_succ]
  simpa using congrArg (Nat.cast (R := ℤ)) hnat

private theorem filter_largestSize_indepSets_of_mod_ne_one {t : ℕ} (ht : 1 ≤ t)
    (hmod : t % 3 ≠ 1) :
    ((distinctPairCoreIndepSets (t - 1)).filter
      fun B ↦ (ofBetaSet B).card = (t + 1).choose 2 / 3) =
      {maxPairCoreBetaSet t (if t % 3 = 0 then t / 3 else (t + 1) / 3)} := by
  set k0 := if t % 3 = 0 then t / 3 else (t + 1) / 3
  have hk_bound : 2 * k0 ≤ t := by dsimp only [k0]; split_ifs <;> omega
  have h6eq := six_mul_choose_two_div_three_of_mod_ne_one hmod
  ext B
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hB, hcard⟩
    have h6 := six_mul_card_ofBetaSet_add_slack hB
    rw [hcard, h6eq] at h6
    have hslack_nn := slack_nonneg ht hB
    have hprod_nn := prod_consecutive_nonneg ((t : ℤ) - 3 * (B.card : ℤ))
    have hslack_zero :
        ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) = 0 := by
      linarith
    have hprod_zero :
        ((t : ℤ) - 3 * (B.card : ℤ)) * ((t : ℤ) - 3 * (B.card : ℤ) + 1) = 0 := by
      linarith
    have hm := (prod_consecutive_eq_zero_iff ((t : ℤ) - 3 * (B.card : ℤ))).mp hprod_zero
    have hk_eq : B.card = k0 := by dsimp only [k0]; split_ifs <;> omega
    rw [eq_maxPairCoreBetaSet_of_slack_zero ht hB hslack_zero, hk_eq]
  · rintro rfl
    refine ⟨maxPairCoreBetaSet_mem_indepSets hk_bound, ?_⟩
    have h6 := six_mul_card_ofBetaSet_maxPairCoreBetaSet hk_bound
    have hzero :
        ((t : ℤ) - 3 * (k0 : ℤ)) * ((t : ℤ) + 1 - 3 * (k0 : ℤ)) = 0 := by
      dsimp only [k0]
      split_ifs with h0
      · rw [show (t : ℤ) - 3 * ((t / 3 : ℕ) : ℤ) = 0 from by omega, zero_mul]
      · rw [show (t : ℤ) + 1 - 3 * (((t + 1) / 3 : ℕ) : ℤ) = 0 from by omega, mul_zero]
    rw [hzero, sub_zero, ← h6eq] at h6
    omega

private theorem filter_largestSize_indepSets_eq_one_mod_one :
    ((distinctPairCoreIndepSets 0).filter
      fun B ↦ (ofBetaSet B).card = (1 + 1).choose 2 / 3) = {∅} := by
  ext B
  simp only [distinctPairCoreIndepSets_zero, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨rfl, _⟩ ↦ rfl, fun h ↦ by subst h; simp⟩

private theorem filter_largestSize_indepSets_eq_one_mod_ge_two {t : ℕ} (ht : 2 ≤ t)
    (hmod : t % 3 = 1) :
    ((distinctPairCoreIndepSets (t - 1)).filter
      fun B ↦ (ofBetaSet B).card = (t + 1).choose 2 / 3) =
      {maxPairCoreBetaSet t (t / 3), maxPairCoreBetaSet t (t / 3 + 1)} := by
  have ht1 : 1 ≤ t := by omega
  have hNmod : (t + 1).choose 2 % 3 = 1 := by
    have h2N := two_mul_choose_two_succ t
    obtain ⟨q, rfl⟩ : ∃ q, t = 3 * q + 1 := ⟨t / 3, by omega⟩
    have hprod : (3 * q + 1) * (3 * q + 1 + 1) = 3 * (3 * q * q + 3 * q) + 2 := by ring
    omega
  have h6eq : 6 * (((t + 1).choose 2 / 3 : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) + 1) - 2 := by
    have h3 : 3 * ((t + 1).choose 2 / 3) + 1 = (t + 1).choose 2 := by
      have := Nat.div_add_mod ((t + 1).choose 2) 3; omega
    have hnat : 6 * ((t + 1).choose 2 / 3) + 2 = t * (t + 1) := by
      rw [← two_mul_choose_two_succ t, ← h3]; omega
    have hcast := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hcast
    omega
  have hk1 : 2 * (t / 3) ≤ t := by omega
  have hk2 : 2 * (t / 3 + 1) ≤ t := by omega
  ext B
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hB, hcard⟩
    have h6 := six_mul_card_ofBetaSet_add_slack hB
    rw [hcard, h6eq] at h6
    have hslack_nn := slack_nonneg ht1 hB
    have hprod_nn := prod_consecutive_nonneg ((t : ℤ) - 3 * (B.card : ℤ))
    have hslack_zero :
        ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) = 0 := by
      have : 6 * ∑ r : Fin B.card, (((t : ℤ) - 1 - 2 * (r : ℤ)) - (betaDescElem B r : ℤ)) ≤ 2 := by
        linarith
      omega
    have hprod_two :
        ((t : ℤ) - 3 * (B.card : ℤ)) * ((t : ℤ) - 3 * (B.card : ℤ) + 1) = 2 := by
      linarith
    have hm := (prod_consecutive_eq_two_iff ((t : ℤ) - 3 * (B.card : ℤ))).mp hprod_two
    rcases (by omega : B.card = t / 3 ∨ B.card = t / 3 + 1) with hk | hk
    · exact Or.inl (by rw [eq_maxPairCoreBetaSet_of_slack_zero ht1 hB hslack_zero, hk])
    · exact Or.inr (by rw [eq_maxPairCoreBetaSet_of_slack_zero ht1 hB hslack_zero, hk])
  · rintro (rfl | rfl)
    · refine ⟨maxPairCoreBetaSet_mem_indepSets hk1, ?_⟩
      have h6 := six_mul_card_ofBetaSet_maxPairCoreBetaSet hk1
      rw [show (t : ℤ) - 3 * ((t / 3 : ℕ) : ℤ) = 1 from by omega,
        show (t : ℤ) + 1 - 3 * ((t / 3 : ℕ) : ℤ) = 2 from by omega] at h6
      have h6z : 6 * ((ofBetaSet (maxPairCoreBetaSet t (t / 3))).card : ℤ) =
          6 * (((t + 1).choose 2 / 3 : ℕ) : ℤ) := by linarith
      omega
    · refine ⟨maxPairCoreBetaSet_mem_indepSets hk2, ?_⟩
      have h6 := six_mul_card_ofBetaSet_maxPairCoreBetaSet hk2
      rw [show (t : ℤ) - 3 * (((t / 3 + 1 : ℕ) : ℤ)) = -2 from by omega,
        show (t : ℤ) + 1 - 3 * (((t / 3 + 1 : ℕ) : ℤ)) = -1 from by omega] at h6
      have h6z : 6 * ((ofBetaSet (maxPairCoreBetaSet t (t / 3 + 1))).card : ℤ) =
          6 * (((t + 1).choose 2 / 3 : ℕ) : ℤ) := by linarith
      omega

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- **Part (3) of Amdeberhan's conjecture (upper bound)**: for $1 \le t$, every distinct-part
$(t, t+1)$-core partition has size at most $\lfloor \binom{t+1}{2} / 3 \rfloor$. -/
theorem le_largestSize_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ distinctPairCoreSet t) :
    x.1 ≤ (t + 1).choose 2 / 3 := by
  rw [distinctPairCoreSet_def, Finset.mem_image] at hx
  rcases hx with ⟨μ, hμ, rfl⟩
  dsimp only
  rw [YoungDiagram.distinctPairCoreSet_def, Finset.mem_image] at hμ
  rcases hμ with ⟨B, hB, rfl⟩
  have h6 := YoungDiagram.six_mul_card_ofBetaSet_add_slack hB
  have hslack := YoungDiagram.slack_nonneg ht hB
  have hprod := YoungDiagram.prod_consecutive_nonneg ((t : ℤ) - 3 * (B.card : ℤ))
  have h2z := congrArg (Nat.cast (R := ℤ)) (YoungDiagram.two_mul_choose_two_succ t)
  push_cast at h2z
  have hbound : 6 * ((YoungDiagram.ofBetaSet B).card : ℤ) ≤ 2 * ((t + 1).choose 2 : ℤ) := by
    linarith
  omega

/-- Bridge between rational floor $\lfloor \frac{1}{3} \binom{t+1}{2} \rfloor$ and integer
division in `ℤ`. -/
theorem floor_one_third_choose_two (t : ℕ) :
    Int.floor ((1 / 3 : ℚ) * ((t + 1).choose 2 : ℚ)) = ((t + 1).choose 2 / 3 : ℤ) := by
  have hz : ((t + 1).choose 2 / 3 : ℤ) = (((t + 1).choose 2 / 3 : ℕ) : ℤ) := by omega
  rw [hz, Int.floor_eq_iff]
  have hmod := Nat.div_add_mod ((t + 1).choose 2) 3
  have hlt := Nat.mod_lt ((t + 1).choose 2) (by decide : 0 < 3)
  have hq : ((t + 1).choose 2 : ℚ) =
      3 * (((t + 1).choose 2 / 3 : ℕ) : ℚ) + (((t + 1).choose 2 % 3 : ℕ) : ℚ) := by
    exact_mod_cast hmod.symm
  have hdiv : (1 / 3 : ℚ) *
      (3 * (((t + 1).choose 2 / 3 : ℕ) : ℚ) + (((t + 1).choose 2 % 3 : ℕ) : ℚ)) =
      (((t + 1).choose 2 / 3 : ℕ) : ℚ) + (((t + 1).choose 2 % 3 : ℕ) : ℚ) / 3 := by ring
  have hltq : (((t + 1).choose 2 % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hlt
  have hnnq : (0 : ℚ) ≤ (((t + 1).choose 2 % 3 : ℕ) : ℚ) := Nat.cast_nonneg _
  rw [hq, hdiv, Int.cast_natCast]
  constructor <;> linarith

private theorem card_filter_largestSize_eq_card_indepSets (t : ℕ) :
    ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card =
      ((YoungDiagram.distinctPairCoreIndepSets (t - 1)).filter
        fun B ↦ (YoungDiagram.ofBetaSet B).card = (t + 1).choose 2 / 3).card := by
  let f : Finset ℕ → Σ n : ℕ, n.Partition :=
    fun B ↦ ⟨(YoungDiagram.ofBetaSet B).card,
      TauCeti.shapePartition (YoungDiagram.ofBetaSet B)⟩
  have hf_inj : Set.InjOn f
      ((YoungDiagram.distinctPairCoreIndepSets (t - 1)).filter
        fun B ↦ (YoungDiagram.ofBetaSet B).card = (t + 1).choose 2 / 3) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
    have hof := congrArg (fun z : Σ k : ℕ, k.Partition ↦ YoungDiagram.ofPartition z.2) hEq
    simp only [f, TauCeti.ofPartition_shapePartition] at hof
    exact YoungDiagram.injOn_ofBetaSet_distinctPairCoreIndepSets (t - 1) hB₁.1 hB₂.1 hof
  rw [← Finset.card_image_of_injOn hf_inj]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, hcard⟩
    rw [distinctPairCoreSet_def, Finset.mem_image] at hx
    rcases hx with ⟨μ, hμ, rfl⟩
    rw [YoungDiagram.distinctPairCoreSet_def, Finset.mem_image] at hμ
    rcases hμ with ⟨B, hB, rfl⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, hcard⟩, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    rw [Finset.mem_filter] at hB
    exact ⟨Finset.mem_image.mpr
      ⟨YoungDiagram.ofBetaSet B, Finset.mem_image.mpr ⟨B, hB.1, rfl⟩, rfl⟩, hB.2⟩

/-- **Source erratum counterexample at $t = 1$**: $1 \equiv 1 \pmod 3$, yet there is only $1$
distinct-part $(1, 2)$-core partition of largest size $\lfloor \binom{2}{2} / 3 \rfloor = 0$
(contradicting the literal $t \ge 1$ claim in Part (4)). -/
theorem amdeberhan_largest_count_one_counterexample :
    ((distinctPairCoreSet 1).filter fun x ↦ x.1 = (1 + 1).choose 2 / 3).card = 1 ∧ 1 % 3 = 1 := by
  refine ⟨?_, rfl⟩
  rw [card_filter_largestSize_eq_card_indepSets, show (1 : ℕ) - 1 = 0 from rfl,
    YoungDiagram.filter_largestSize_indepSets_eq_one_mod_one, Finset.card_singleton]

/-- Refutation of the unguarded $t \ge 1$ literal claim of Part (4). -/
theorem not_amdeberhan_largest_count_literal :
    ¬ (∀ t : ℕ, 1 ≤ t →
      ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card =
        if t % 3 = 1 then 2 else 1) := by
  intro h
  have h1 := h 1 le_rfl
  obtain ⟨hcard, hmod⟩ := amdeberhan_largest_count_one_counterexample
  rw [hcard, hmod, ite_eq_left rfl] at h1
  omega

/-- **Part (4) of Amdeberhan's conjecture (repaired domain $2 \le t$)**: for $2 \le t$, the number
of distinct-part $(t, t+1)$-core partitions of the largest size is $2$ if $t \equiv 1 \pmod 3$ and
$1$ otherwise. -/
theorem card_largestSize_distinctPairCoreSet_of_two_le {t : ℕ} (ht : 2 ≤ t) :
    ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card =
      if t % 3 = 1 then 2 else 1 := by
  have ht1 : 1 ≤ t := by omega
  rw [card_filter_largestSize_eq_card_indepSets]
  by_cases h1 : t % 3 = 1
  · rw [ite_eq_left h1, YoungDiagram.filter_largestSize_indepSets_eq_one_mod_ge_two ht h1]
    have hne : YoungDiagram.maxPairCoreBetaSet t (t / 3) ≠
        YoungDiagram.maxPairCoreBetaSet t (t / 3 + 1) := fun heq ↦ by
      have hc := congrArg Finset.card heq
      rw [YoungDiagram.card_maxPairCoreBetaSet (by omega),
        YoungDiagram.card_maxPairCoreBetaSet (by omega)] at hc
      omega
    exact Finset.card_pair hne
  · rw [ite_eq_right h1, YoungDiagram.filter_largestSize_indepSets_of_mod_ne_one ht1 h1,
      Finset.card_singleton]

/-- **Part (4) of Amdeberhan's conjecture (exact formula for all $1 \le t$)**: the number of
largest-size distinct-part $(t, t+1)$-core partitions is $1$ at $t = 1$, $2$ when $t \ge 2$ and
$t \equiv 1 \pmod 3$, and $1$ otherwise. -/
theorem card_largestSize_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card =
      if t = 1 then 1 else if t % 3 = 1 then 2 else 1 := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · rw [ite_eq_left rfl]; exact amdeberhan_largest_count_one_counterexample.1
  · rw [ite_eq_right (by omega)]; exact card_largestSize_distinctPairCoreSet_of_two_le ht2

/-- **Part (3) of Amdeberhan's conjecture (attained maximum)**: for $1 \le t$, there exists a
distinct-part $(t, t+1)$-core partition of size $\lfloor \binom{t+1}{2} / 3 \rfloor$. -/
theorem exists_largestSize_distinctPairCoreSet {t : ℕ} (ht : 1 ≤ t) :
    ∃ x ∈ distinctPairCoreSet t, x.1 = (t + 1).choose 2 / 3 := by
  have hpos : 0 < ((distinctPairCoreSet t).filter fun x ↦ x.1 = (t + 1).choose 2 / 3).card := by
    rw [card_largestSize_distinctPairCoreSet ht]; split_ifs <;> omega
  simpa only [Finset.Nonempty, Finset.mem_filter] using Finset.card_pos.mp hpos

/-! ### Concrete witnesses for $t \in \{1, 2, 4, 5, 6\}$ -/

private theorem betaDescElem_singleton (a : ℕ) (r : Fin ({a} : Finset ℕ).card) :
    YoungDiagram.betaDescElem {a} r = a :=
  Finset.mem_singleton.mp (YoungDiagram.betaDescElem_mem {a} r)

private theorem betaDescElem_pair_zero {a b : ℕ} (hab : a < b)
    (r : Fin ({a, b} : Finset ℕ).card) (hr : (r : ℕ) = 0) :
    YoungDiagram.betaDescElem {a, b} r = b := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  let r1 : Fin ({a, b} : Finset ℕ).card := ⟨1, by omega⟩
  have hlt : YoungDiagram.betaDescElem {a, b} r1 < YoungDiagram.betaDescElem {a, b} r :=
    YoungDiagram.strictAnti_betaDescElem {a, b} (by change (r : ℕ) < 1; omega)
  have hm0 := Finset.mem_insert.mp (YoungDiagram.betaDescElem_mem {a, b} r)
  have hm1 := Finset.mem_insert.mp (YoungDiagram.betaDescElem_mem {a, b} r1)
  simp only [Finset.mem_singleton] at hm0 hm1
  omega

private theorem betaDescElem_pair_one {a b : ℕ} (hab : a < b)
    (r : Fin ({a, b} : Finset ℕ).card) (hr : (r : ℕ) = 1) :
    YoungDiagram.betaDescElem {a, b} r = a := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  let r0 : Fin ({a, b} : Finset ℕ).card := ⟨0, by omega⟩
  have hlt : YoungDiagram.betaDescElem {a, b} r < YoungDiagram.betaDescElem {a, b} r0 :=
    YoungDiagram.strictAnti_betaDescElem {a, b} (by change 0 < (r : ℕ); omega)
  have hm0 := Finset.mem_insert.mp (YoungDiagram.betaDescElem_mem {a, b} r0)
  have hm1 := Finset.mem_insert.mp (YoungDiagram.betaDescElem_mem {a, b} r)
  simp only [Finset.mem_singleton] at hm0 hm1
  omega

private theorem witness_ofBetaSet_singleton {t a : ℕ} (ha1 : 1 ≤ a) (hat : a ≤ t - 1) :
    (⟨a, Nat.Partition.indiscrete a⟩ : Σ n : ℕ, n.Partition) ∈ distinctPairCoreSet t := by
  have hB : ({a} : Finset ℕ) ∈ YoungDiagram.distinctPairCoreIndepSets (t - 1) := by
    rw [YoungDiagram.mem_distinctPairCoreIndepSets_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx hsucc ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨ha1, hat⟩
    · rw [Finset.mem_singleton] at hx hsucc; omega
  have hpos : ∀ x ∈ ({a} : Finset ℕ), 0 < x := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx]; exact ha1
  have hcard : (YoungDiagram.ofBetaSet {a}).card = a := by
    rw [YoungDiagram.card_ofBetaSet hpos]; simp
  have hpart : (TauCeti.shapePartition (YoungDiagram.ofBetaSet {a})).parts =
      (Nat.Partition.indiscrete a).parts := by
    have hcol : (YoungDiagram.ofBetaSet {a}).colLen 0 = 1 := by
      rw [YoungDiagram.colLen_zero_ofBetaSet hpos, Finset.card_singleton]
    have hcard_s : ({a} : Finset ℕ).card = 1 := Finset.card_singleton a
    have hrow0 : (YoungDiagram.ofBetaSet {a}).rowLen 0 = a := by
      rw [YoungDiagram.rowLen_ofBetaSet_lt {a} (by omega),
        betaDescElem_singleton a ⟨0, by omega⟩]
      omega
    have hrl : (YoungDiagram.ofBetaSet {a}).rowLens = [a] := by
      refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol]; rfl) fun i hi _ ↦ ?_
      have hi0 : i = 0 := by rw [YoungDiagram.length_rowLens, hcol] at hi; omega
      subst hi0; rw [YoungDiagram.get_rowLens, hrow0]; rfl
    rw [TauCeti.shapePartition_parts, hrl, Nat.Partition.indiscrete_parts (by omega)]; rfl
  rw [← sigma_partition_ext hcard hpart]
  exact Finset.mem_image.mpr
    ⟨YoungDiagram.ofBetaSet {a}, Finset.mem_image.mpr ⟨{a}, hB, rfl⟩, rfl⟩

private theorem witness_ofBetaSet_pair {t a b : ℕ} (hab : a < b) (ha1 : 1 ≤ a)
    (hbt : b ≤ t - 1) (hno : a + 1 ≠ b) :
    (⟨a + b - 1, Nat.Partition.ofSums (a + b - 1) {b - 1, a}
      (by simp [Multiset.insert_eq_cons]; omega)⟩ : Σ n : ℕ, n.Partition) ∈
        distinctPairCoreSet t := by
  have hB : ({a, b} : Finset ℕ) ∈ YoungDiagram.distinctPairCoreIndepSets (t - 1) := by
    rw [YoungDiagram.mem_distinctPairCoreIndepSets_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx hsucc ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_Icc.mpr ⟨ha1, by omega⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_Icc.mpr ⟨by omega, hbt⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hsucc
      rcases hx with rfl | rfl <;> rcases hsucc with h1 | h2 <;> omega
  have hpos : ∀ x ∈ ({a, b} : Finset ℕ), 0 < x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha1
    · rw [Finset.mem_singleton.mp hx']; omega
  have hcard_s : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  have hcard : (YoungDiagram.ofBetaSet {a, b}).card = a + b - 1 := by
    rw [YoungDiagram.card_ofBetaSet hpos, Finset.sum_pair hab.ne, hcard_s,
      show (2 : ℕ).choose 2 = 1 by decide]
  have hpart : (TauCeti.shapePartition (YoungDiagram.ofBetaSet {a, b})).parts =
      (Nat.Partition.ofSums (a + b - 1) {b - 1, a}
        (by simp [Multiset.insert_eq_cons]; omega)).parts := by
    have hcol : (YoungDiagram.ofBetaSet {a, b}).colLen 0 = 2 := by
      rw [YoungDiagram.colLen_zero_ofBetaSet hpos, hcard_s]
    have hrow0 : (YoungDiagram.ofBetaSet {a, b}).rowLen 0 = b - 1 := by
      rw [YoungDiagram.rowLen_ofBetaSet_lt {a, b} (by omega),
        betaDescElem_pair_zero hab ⟨0, by omega⟩ rfl]; omega
    have hrow1 : (YoungDiagram.ofBetaSet {a, b}).rowLen 1 = a := by
      rw [YoungDiagram.rowLen_ofBetaSet_lt {a, b} (by omega),
        betaDescElem_pair_one hab ⟨1, by omega⟩ rfl]; omega
    have hrl : (YoungDiagram.ofBetaSet {a, b}).rowLens = [b - 1, a] := by
      refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol]; rfl) fun i hi _ ↦ ?_
      rw [YoungDiagram.length_rowLens, hcol] at hi
      rcases i with _ | _ | i
      · rw [YoungDiagram.get_rowLens, hrow0]; rfl
      · rw [YoungDiagram.get_rowLens, hrow1]; rfl
      · omega
    have hflt : ({b - 1, a} : Multiset ℕ).filter (· ≠ 0) = {b - 1, a} := by
      rw [Multiset.filter_eq_self]
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · omega
      · rw [Multiset.mem_singleton.mp hy']; omega
    rw [TauCeti.shapePartition_parts, hrl, Nat.Partition.ofSums_parts, hflt]
    simp only [Multiset.insert_eq_cons]; rfl
  rw [← sigma_partition_ext hcard hpart]
  exact Finset.mem_image.mpr
    ⟨YoungDiagram.ofBetaSet {a, b}, Finset.mem_image.mpr ⟨{a, b}, hB, rfl⟩, rfl⟩

/-- Concrete witness at $t = 1$: the empty partition $0 \vdash 0$ is the unique distinct-part
$(1, 2)$-core partition (total count $1 = F_2$, largest size $0 = \lfloor \binom{2}{2}/3 \rfloor$,
largest-size count $1$). -/
theorem witness_distinctPairCoreSet_one :
    (⟨0, Nat.Partition.indiscrete 0⟩ : Σ n : ℕ, n.Partition) ∈ distinctPairCoreSet 1 ∧
      (distinctPairCoreSet 1).card = 1 ∧
      ((distinctPairCoreSet 1).filter fun x ↦ x.1 = (1 + 1).choose 2 / 3).card = 1 := by
  refine ⟨?_, ?_, amdeberhan_largest_count_one_counterexample.1⟩
  · refine Finset.mem_image.mpr ⟨⊥, Finset.mem_image.mpr ⟨∅, by simp, ?_⟩, ?_⟩
    · exact YoungDiagram.ofBetaSet_empty
    · refine sigma_partition_ext (by simp) ?_
      have hnil := (List.eq_nil_iff_length_eq_zero (l := (⊥ : YoungDiagram).rowLens)).mpr
        (by rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_bot])
      rw [TauCeti.shapePartition_parts, hnil]
      simp
  · rw [card_distinctPairCoreSet (t := 1) le_rfl]; decide

/-- Concrete witness at $t = 2$: $(1) \vdash 1$ is the unique largest-size distinct-part
$(2, 3)$-core partition (total count $2 = F_3$, largest size $1 = \lfloor \binom{3}{2}/3 \rfloor$,
largest-size count $1$). -/
theorem witness_distinctPairCoreSet_two :
    (⟨1, Nat.Partition.indiscrete 1⟩ : Σ n : ℕ, n.Partition) ∈ distinctPairCoreSet 2 ∧
      (1 : ℕ) = (2 + 1).choose 2 / 3 ∧
      (distinctPairCoreSet 2).card = 2 ∧
      ((distinctPairCoreSet 2).filter fun x ↦ x.1 = (2 + 1).choose 2 / 3).card = 1 := by
  refine ⟨witness_ofBetaSet_singleton le_rfl le_rfl, by decide, ?_, ?_⟩
  · rw [card_distinctPairCoreSet (t := 2) (by decide)]; decide
  · simpa using card_largestSize_distinctPairCoreSet_of_two_le (t := 2) (by decide)

/-- Concrete witness at $t = 4$ ($4 \equiv 1 \pmod 3$): $(3) \vdash 3$ and $(2, 1) \vdash 3$ are
two distinct maximizing distinct-part $(4, 5)$-core partitions (total count $5 = F_5$, largest size
$3 = \lfloor \binom{5}{2}/3 \rfloor$, largest-size count $2$). -/
theorem witness_distinctPairCoreSet_four :
    let x₁ : Σ n : ℕ, n.Partition := ⟨3, Nat.Partition.indiscrete 3⟩
    let x₂ : Σ n : ℕ, n.Partition := ⟨3, Nat.Partition.ofSums 3 {2, 1} (by decide)⟩
    x₁ ∈ distinctPairCoreSet 4 ∧ x₂ ∈ distinctPairCoreSet 4 ∧ x₁ ≠ x₂ ∧
      (3 : ℕ) = (4 + 1).choose 2 / 3 ∧
      (distinctPairCoreSet 4).card = 5 ∧
      ((distinctPairCoreSet 4).filter fun x ↦ x.1 = (4 + 1).choose 2 / 3).card = 2 := by
  refine ⟨witness_ofBetaSet_singleton (by decide) (by decide),
    witness_ofBetaSet_pair (a := 1) (b := 3) (by decide) le_rfl (by decide) (by decide),
    fun h ↦ ?_, by decide, ?_, ?_⟩
  · have hparts := congrArg (fun z : Σ n : ℕ, n.Partition ↦ z.2.parts.card) h
    simp [Nat.Partition.ofSums_parts] at hparts
  · rw [card_distinctPairCoreSet (t := 4) (by decide)]; decide
  · simpa using card_largestSize_distinctPairCoreSet_of_two_le (t := 4) (by decide)

/-- Concrete witness at $t = 5$ ($5 \equiv 2 \pmod 3$): $(3, 2) \vdash 5$ is the unique
largest-size distinct-part $(5, 6)$-core partition (total count $8 = F_6$, largest size
$5 = \lfloor \binom{6}{2}/3 \rfloor$, largest-size count $1$). -/
theorem witness_distinctPairCoreSet_five :
    (⟨5, Nat.Partition.ofSums 5 {3, 2} (by decide)⟩ : Σ n : ℕ, n.Partition) ∈
        distinctPairCoreSet 5 ∧
      (5 : ℕ) = (5 + 1).choose 2 / 3 ∧
      (distinctPairCoreSet 5).card = 8 ∧
      ((distinctPairCoreSet 5).filter fun x ↦ x.1 = (5 + 1).choose 2 / 3).card = 1 := by
  refine ⟨witness_ofBetaSet_pair (a := 2) (b := 4) (by decide) (by decide) (by decide) (by decide),
    by decide, ?_, ?_⟩
  · rw [card_distinctPairCoreSet (t := 5) (by decide)]; decide
  · simpa using card_largestSize_distinctPairCoreSet_of_two_le (t := 5) (by decide)

/-- Concrete witness at $t = 6$ ($6 \equiv 0 \pmod 3$): $(4, 3) \vdash 7$ is the unique
largest-size distinct-part $(6, 7)$-core partition (total count $13 = F_7$, largest size
$7 = \lfloor \binom{7}{2}/3 \rfloor$, largest-size count $1$). -/
theorem witness_distinctPairCoreSet_six :
    (⟨7, Nat.Partition.ofSums 7 {4, 3} (by decide)⟩ : Σ n : ℕ, n.Partition) ∈
        distinctPairCoreSet 6 ∧
      (7 : ℕ) = (6 + 1).choose 2 / 3 ∧
      (distinctPairCoreSet 6).card = 13 ∧
      ((distinctPairCoreSet 6).filter fun x ↦ x.1 = (6 + 1).choose 2 / 3).card = 1 := by
  refine ⟨witness_ofBetaSet_pair (a := 3) (b := 5) (by decide) (by decide) (by decide) (by decide),
    by decide, ?_, ?_⟩
  · rw [card_distinctPairCoreSet (t := 6) (by decide)]; decide
  · simpa using card_largestSize_distinctPairCoreSet_of_two_le (t := 6) (by decide)

end Nat.Partition

end Papers.arxiv_2503_00896

end
