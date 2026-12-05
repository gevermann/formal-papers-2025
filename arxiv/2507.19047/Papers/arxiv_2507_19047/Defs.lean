module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Durfee Triangles and Step-Bounded Compositions

This module defines the Durfee triangle size of Young diagrams and integer partitions, the counts
$R_k(n)$, $f_k(n)$, and $a_d(n)$, their univariate generating series $\mathcal{F}_k(q)$, $F_k(q)$,
and $A_d(q)$, and the bivariate generating series $\mathbf{F}(q, z)$ and $\mathbf{A}(q, z)$ from
Guru Sharan and Straub (`arXiv:2507.19047`).

## Main declarations

- `triangularNumber`: the $k^{\mathrm{th}}$ triangular number $T_k = k(k + 1)/2$.
- `durfeeTriangleYD`, `durfeeTriangle`: the Durfee triangle size of a Young diagram and of an
  integer partition `Nat.Partition n`.
- `durfeeTriangleCount`, `normDurfeeTriangleCount`: the counts $R_k(n)$ of partitions of $n$
  with Durfee triangle of size $k$, and shifted counts $f_k(n) = R_k(n + T_k)$.
- `durfeeTriangleSeries`, `normDurfeeTriangleSeries`: the formal generating series
  $\mathcal{F}_k(q)$ and $F_k(q) = q^{-T_k} \mathcal{F}_k(q)$.
- `IsStepTuple`, `stepTuples`, `stepCount`, `stepSeries`: weak compositions $(k_1, \dots, k_d)$
  with $k_{j+1} \le k_j + 1$, their counts $a_d(n)$, and generating series $A_d(q)$.
- `bivariateStepSeries`, `bivariateDurfeeSeries`, `bivariateStepSeriesShift`: bivariate
  generating series $\mathbf{A}(q, z)$, $\mathbf{F}(q, z)$, and $\mathbf{A}(q, q z)$.

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`
(`arXiv:2507.19047`):

- Section 1 (`sec:intro`): `durfeeTriangle`, `durfeeTriangleCount`, `durfeeTriangleSeries`.
- Section 2 (`sec:Fk:convolution`), `\label{eq:Aq:def}`: `triangularNumber`, `IsStepTuple`,
  `stepTuples`, `stepCount`, `stepSeries`.
- Section 4 (`sec:Fk`), line 668: `normDurfeeTriangleCount`, `normDurfeeTriangleSeries`,
  `durfeeTriangleSeries_eq_X_pow_mul_norm`.
- Section 6, lines 1249–1260: `bivariateStepSeries`, `bivariateDurfeeSeries`,
  `bivariateStepSeriesShift`.
-/

public section

namespace Papers.arxiv_2507_19047

open Finset

/-! ### Triangular numbers -/

/-- The $k^{\mathrm{th}}$ triangular number $T_k = k(k + 1)/2$. -/
def triangularNumber (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Definitional unfolding of `triangularNumber`. -/
theorem triangularNumber_def (k : ℕ) : triangularNumber k = k * (k + 1) / 2 := by
  unfold triangularNumber
  rfl

/-- Twice the $k^{\mathrm{th}}$ triangular number equals $k(k + 1)$. -/
@[simp, grind =]
theorem two_mul_triangularNumber (k : ℕ) : 2 * triangularNumber k = k * (k + 1) := by
  unfold triangularNumber
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  omega

/-- $T_0 = 0$. -/
@[simp, grind =]
theorem triangularNumber_zero : triangularNumber 0 = 0 := by
  unfold triangularNumber
  rfl

/-- $T_1 = 1$. -/
@[grind =]
theorem triangularNumber_one : triangularNumber 1 = 1 := by
  unfold triangularNumber
  rfl

/-- Recurrence $T_{k+1} = T_k + (k + 1)$ for triangular numbers. -/
@[simp, grind =]
theorem triangularNumber_succ (k : ℕ) :
    triangularNumber (k + 1) = triangularNumber k + (k + 1) := by
  have h1 := two_mul_triangularNumber (k + 1)
  have h2 := two_mul_triangularNumber k
  linarith

/-- Lower bound $k \le T_k$. -/
theorem le_triangularNumber (k : ℕ) : k ≤ triangularNumber k := by
  have h := two_mul_triangularNumber k
  nlinarith

/-- Summation identity $T_k = \sum_{j=0}^{k-1} (k - j)$. -/
theorem triangularNumber_eq_sum_sub (k : ℕ) :
    triangularNumber k = ∑ j ∈ range k, (k - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [triangularNumber_succ, ih, sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

/-! ### Durfee triangle size of Young diagrams and partitions -/

/-- The Durfee triangle size of a Young diagram `μ`, defined as the largest $k \in \mathbb{N}$
such that the $j^{\mathrm{th}}$ row of `μ` (0-indexed) has length at least $k - j$ for all
$j < k$. -/
def durfeeTriangleYD (μ : YoungDiagram) : ℕ :=
  ((range (μ.card + 1)).filter fun k ↦ ∀ j < k, k - j ≤ μ.rowLen j).max'
    ⟨0, by simp⟩

/-- Unfolding definition of `durfeeTriangleYD`. -/
theorem durfeeTriangleYD_def (μ : YoungDiagram) :
    durfeeTriangleYD μ =
      ((range (μ.card + 1)).filter fun k ↦ ∀ j < k, k - j ≤ μ.rowLen j).max'
        ⟨0, by simp⟩ := by
  unfold durfeeTriangleYD
  rfl

/-- A Young diagram with row lengths $\ge k - j$ for $j < k$ has at least $T_k$ cells. -/
theorem triangularNumber_le_card_of_rowLen {μ : YoungDiagram} {k : ℕ}
    (hk : ∀ j < k, k - j ≤ μ.rowLen j) :
    triangularNumber k ≤ μ.card := by
  let tri : Finset (ℕ × ℕ) := (range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k
  have hsub : tri ⊆ μ.cells := by
    intro p hp
    dsimp only [tri] at hp
    simp only [mem_filter, mem_product, mem_range] at hp
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    have hrow := hk p.1 hp.1.1
    omega
  have hcard : tri.card = triangularNumber k := by
    rw [triangularNumber_eq_sum_sub]
    have hfib : tri.card = ∑ j ∈ range k, (tri.filter fun p ↦ p.1 = j).card :=
      card_eq_sum_card_fiberwise fun p hp ↦ by
        have hp' : p ∈ ((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k) := hp
        simp only [mem_filter, mem_product, mem_range] at hp'
        exact mem_range.mpr hp'.1.1
    rw [hfib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := mem_range.mp hj
    have heq : (tri.filter fun p ↦ p.1 = j) = {j} ×ˢ range (k - j) := by
      ext p
      dsimp only [tri]
      simp only [mem_filter, mem_product, mem_range, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hsum⟩, rfl⟩
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hp2⟩
        exact ⟨⟨⟨hjlt, by omega⟩, by omega⟩, rfl⟩
    rw [heq, card_product, card_singleton, one_mul, card_range]
  calc
    triangularNumber k = tri.card := hcard.symm
    _ ≤ μ.cells.card := card_le_card hsub
    _ = μ.card := rfl

/-- A Young diagram `μ` has Durfee triangle size at least `k` if and only if every row $j < k$
has length at least $k - j$. -/
@[simp, grind =]
theorem le_durfeeTriangleYD_iff {μ : YoungDiagram} {k : ℕ} :
    k ≤ durfeeTriangleYD μ ↔ ∀ j < k, k - j ≤ μ.rowLen j := by
  constructor
  · intro hk j hj
    have hmem : durfeeTriangleYD μ ∈
        (range (μ.card + 1)).filter fun m ↦ ∀ i < m, m - i ≤ μ.rowLen i :=
      max'_mem _ _
    simp only [mem_filter] at hmem
    have hle := hmem.2 j (lt_of_lt_of_le hj hk)
    omega
  · intro hk
    have htri : triangularNumber k ≤ μ.card := triangularNumber_le_card_of_rowLen hk
    have hklt : k < μ.card + 1 := Nat.lt_succ_of_le ((le_triangularNumber k).trans htri)
    exact le_max' _ k (mem_filter.mpr ⟨mem_range.mpr hklt, hk⟩)

/-- A Young diagram `μ` has Durfee triangle size at least `k` if and only if it contains every
cell $(i, j)$ with $i + j < k$. -/
theorem le_durfeeTriangleYD_iff_cells {μ : YoungDiagram} {k : ℕ} :
    k ≤ durfeeTriangleYD μ ↔ ∀ i j : ℕ, i + j < k → (i, j) ∈ μ := by
  rw [le_durfeeTriangleYD_iff]
  constructor
  · intro hk i j hij
    rw [YoungDiagram.mem_iff_lt_rowLen]
    have h := hk i (by omega)
    omega
  · intro hcells j hj
    by_cases hkj : k - j = 0
    · omega
    · have hmem : (j, k - j - 1) ∈ μ := hcells j (k - j - 1) (by omega)
      rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
      omega

/-- Exact characterization of `durfeeTriangleYD μ = k`. -/
theorem durfeeTriangleYD_eq_iff {μ : YoungDiagram} {k : ℕ} :
    durfeeTriangleYD μ = k ↔
      (∀ j < k, k - j ≤ μ.rowLen j) ∧ ¬ (∀ j < k + 1, k + 1 - j ≤ μ.rowLen j) := by
  rw [le_antisymm_iff, and_comm, le_durfeeTriangleYD_iff, ← not_lt, Nat.lt_iff_add_one_le,
    le_durfeeTriangleYD_iff]

/-- The empty Young diagram has Durfee triangle size `0`. -/
@[simp, grind =]
theorem durfeeTriangleYD_bot : durfeeTriangleYD ⊥ = 0 := by
  rw [durfeeTriangleYD_eq_iff]
  simp

/-- Transposing a Young diagram preserves its Durfee triangle size. -/
@[simp, grind =]
theorem durfeeTriangleYD_transpose (μ : YoungDiagram) :
    durfeeTriangleYD μ.transpose = durfeeTriangleYD μ := by
  apply le_antisymm
  · rw [le_durfeeTriangleYD_iff_cells]
    intro i j hij
    have h : (j, i) ∈ μ.transpose :=
      (le_durfeeTriangleYD_iff_cells.mp le_rfl) j i (by omega)
    simpa [YoungDiagram.mem_transpose] using h
  · rw [le_durfeeTriangleYD_iff_cells]
    intro i j hij
    have h : (j, i) ∈ μ :=
      (le_durfeeTriangleYD_iff_cells.mp le_rfl) j i (by omega)
    simpa [YoungDiagram.mem_transpose] using h

/-- Lower bound $T_{\mathrm{durfeeTriangleYD}(\mu)} \le |\mu|$. -/
theorem triangularNumber_durfeeTriangleYD_le (μ : YoungDiagram) :
    triangularNumber (durfeeTriangleYD μ) ≤ μ.card :=
  triangularNumber_le_card_of_rowLen (le_durfeeTriangleYD_iff.mp le_rfl)

/-- The Durfee triangle size of an integer partition `p : Nat.Partition n`. -/
def durfeeTriangle {n : ℕ} (p : n.Partition) : ℕ :=
  durfeeTriangleYD (YoungDiagram.ofPartition p)

/-- Definitional unfolding of `durfeeTriangle`. -/
theorem durfeeTriangle_def {n : ℕ} (p : n.Partition) :
    durfeeTriangle p = durfeeTriangleYD (YoungDiagram.ofPartition p) := by
  unfold durfeeTriangle
  rfl

/-- Lower-bound characterization for `durfeeTriangle p`. -/
@[simp, grind =]
theorem le_durfeeTriangle_iff {n k : ℕ} {p : n.Partition} :
    k ≤ durfeeTriangle p ↔ ∀ j < k, k - j ≤ (YoungDiagram.ofPartition p).rowLen j := by
  rw [durfeeTriangle_def, le_durfeeTriangleYD_iff]

/-- Exact characterization of `durfeeTriangle p = k`. -/
theorem durfeeTriangle_eq_iff {n k : ℕ} {p : n.Partition} :
    durfeeTriangle p = k ↔
      (∀ j < k, k - j ≤ (YoungDiagram.ofPartition p).rowLen j) ∧
        ¬ (∀ j < k + 1, k + 1 - j ≤ (YoungDiagram.ofPartition p).rowLen j) := by
  rw [durfeeTriangle_def, durfeeTriangleYD_eq_iff]

/-- Lower bound $T_{\mathrm{durfeeTriangle}(p)} \le n$ for any partition `p` of `n`. -/
theorem triangularNumber_durfeeTriangle_le {n : ℕ} (p : n.Partition) :
    triangularNumber (durfeeTriangle p) ≤ n := by
  calc
    triangularNumber (durfeeTriangle p) ≤ (YoungDiagram.ofPartition p).card :=
      triangularNumber_durfeeTriangleYD_le _
    _ = n := YoungDiagram.card_ofPartition p

/-- Conjugate partitions have the same Durfee triangle size. -/
@[simp, grind =]
theorem durfeeTriangle_conjugate {n : ℕ} (p : n.Partition) :
    durfeeTriangle p.conjugate = durfeeTriangle p := by
  simp [durfeeTriangle_def, YoungDiagram.ofPartition_conjugate]

/-- A partition `p` of `n` has Durfee triangle size `0` if and only if `n = 0`. -/
@[simp, grind =]
theorem durfeeTriangle_eq_zero_iff {n : ℕ} (p : n.Partition) :
    durfeeTriangle p = 0 ↔ n = 0 := by
  constructor
  · intro h0
    by_contra hn
    have hne : p.parts ≠ 0 := by
      intro hempty
      have hsum := p.parts_sum
      rw [hempty, Multiset.sum_zero] at hsum
      exact hn hsum.symm
    have hcard : 0 < p.parts.card := Multiset.card_pos.mpr hne
    have hrow0 : 1 ≤ (YoungDiagram.ofPartition p).rowLen 0 := by
      rw [YoungDiagram.rowLen_ofPartition]
      have hlen : 0 < (p.parts.sort (· ≥ ·)).length := by simpa using hcard
      rw [List.getD_eq_getElem _ _ hlen]
      exact p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hlen))
    have hle1 : 1 ≤ durfeeTriangle p :=
      le_durfeeTriangle_iff.mpr fun j hj ↦ by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
        simpa using hrow0
    omega
  · rintro rfl
    have hempty : YoungDiagram.ofPartition p = ⊥ := by
      ext c
      have hcard := YoungDiagram.card_ofPartition p
      rw [Finset.card_eq_zero] at hcard
      simp [hcard]
    simp [durfeeTriangle_def, hempty]

/-! ### Counting functions $R_k(n)$, $f_k(n)$, and $a_d(n)$ and generating series -/

/-- $R_k(n)$, the number of partitions of `n` whose Durfee triangle has size `k`. -/
def durfeeTriangleCount (k n : ℕ) : ℕ :=
  #{p : n.Partition | durfeeTriangle p = k}

/-- Unfolding of `durfeeTriangleCount`. -/
theorem durfeeTriangleCount_def (k n : ℕ) :
    durfeeTriangleCount k n = #{p : n.Partition | durfeeTriangle p = k} := by
  unfold durfeeTriangleCount
  rfl

/-- $R_k(n) = 0$ whenever $n < T_k$. -/
theorem durfeeTriangleCount_eq_zero_of_lt {k n : ℕ} (hn : n < triangularNumber k) :
    durfeeTriangleCount k n = 0 := by
  rw [durfeeTriangleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := triangularNumber_durfeeTriangle_le p
  rw [hp] at hle
  omega

/-- $R_0(0) = 1$ and $R_0(n) = 0$ for $n \ge 1$. -/
@[simp, grind =]
theorem durfeeTriangleCount_zero_left (n : ℕ) :
    durfeeTriangleCount 0 n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    rw [durfeeTriangleCount_def]
    have huniv :
        (Finset.univ.filter fun p : (0 : ℕ).Partition ↦ durfeeTriangle p = 0) = Finset.univ := by
      ext p
      simp
    rw [huniv, Finset.card_univ, Fintype.card_unique]
  · rw [durfeeTriangleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact hn ((durfeeTriangle_eq_zero_iff p).mp hp)

/-- The shifted count $f_k(n) = R_k(n + T_k)$ in $F_k(q) = q^{-T_k} \mathcal{F}_k(q)$. -/
def normDurfeeTriangleCount (k n : ℕ) : ℕ :=
  durfeeTriangleCount k (n + triangularNumber k)

/-- Unfolding of `normDurfeeTriangleCount`. -/
theorem normDurfeeTriangleCount_def (k n : ℕ) :
    normDurfeeTriangleCount k n = durfeeTriangleCount k (n + triangularNumber k) := by
  unfold normDurfeeTriangleCount
  rfl

/-- The generating series $\mathcal{F}_k(q) = \sum_{n=0}^{\infty} R_k(n) q^n$ over a semiring
`R`. -/
noncomputable def durfeeTriangleSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (durfeeTriangleCount k n : R)

/-- Coefficient extraction for `durfeeTriangleSeries`. -/
@[simp, grind =]
theorem coeff_durfeeTriangleSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (durfeeTriangleSeries R k) = (durfeeTriangleCount k n : R) := by
  unfold durfeeTriangleSeries
  exact PowerSeries.coeff_mk n _

/-- The normalized generating series $F_k(q) = \sum_{n=0}^{\infty} f_k(n) q^n$ over a semiring
`R`. -/
noncomputable def normDurfeeTriangleSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (normDurfeeTriangleCount k n : R)

/-- Coefficient extraction for `normDurfeeTriangleSeries`. -/
@[simp, grind =]
theorem coeff_normDurfeeTriangleSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (normDurfeeTriangleSeries R k) = (normDurfeeTriangleCount k n : R) := by
  unfold normDurfeeTriangleSeries
  exact PowerSeries.coeff_mk n _

/-- Relationship $\mathcal{F}_k(q) = q^{T_k} F_k(q)$ between the unnormalized and normalized
generating series. -/
theorem durfeeTriangleSeries_eq_X_pow_mul_norm (R : Type*) [Semiring R] (k : ℕ) :
    durfeeTriangleSeries R k =
      PowerSeries.X ^ triangularNumber k * normDurfeeTriangleSeries R k := by
  ext n
  rw [coeff_durfeeTriangleSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_normDurfeeTriangleSeries, normDurfeeTriangleCount_def, Nat.sub_add_cancel hle]
  · rw [durfeeTriangleCount_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero]

/-- A tuple $u = (u_0, \dots, u_{d-1}) \in \mathbb{N}^d$ satisfies the step condition
$u_{i+1} \le u_i + 1$ for all $i < d - 1$. -/
def IsStepTuple {d : ℕ} (u : Fin d → ℕ) : Prop :=
  ∀ i : Fin (d - 1), u ⟨i.1 + 1, by omega⟩ ≤ u ⟨i.1, by omega⟩ + 1

/-- Unfolding of `IsStepTuple`. -/
theorem isStepTuple_def {d : ℕ} (u : Fin d → ℕ) :
    IsStepTuple u ↔ ∀ i : Fin (d - 1), u ⟨i.1 + 1, by omega⟩ ≤ u ⟨i.1, by omega⟩ + 1 :=
  Iff.rfl

instance instDecidablePredIsStepTuple (d : ℕ) : DecidablePred (@IsStepTuple d) :=
  fun u ↦ decidable_of_iff
    (∀ i : Fin (d - 1), u ⟨i.1 + 1, by omega⟩ ≤ u ⟨i.1, by omega⟩ + 1)
    (isStepTuple_def u).symm

/-- Every 0-tuple satisfies `IsStepTuple`. -/
@[simp]
theorem isStepTuple_zero (u : Fin 0 → ℕ) : IsStepTuple u :=
  (isStepTuple_def u).mpr fun i ↦ Fin.elim0 i

/-- Every 1-tuple satisfies `IsStepTuple`. -/
@[simp]
theorem isStepTuple_one (u : Fin 1 → ℕ) : IsStepTuple u :=
  (isStepTuple_def u).mpr fun i ↦ Fin.elim0 i

/-- Monotonicity bound $u_j \le u_i + (j - i)$ for `i ≤ j` along a step tuple. -/
theorem IsStepTuple.le_add_sub {d : ℕ} {u : Fin d → ℕ} (hu : IsStepTuple u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    u ⟨j, hj⟩ ≤ u ⟨i, lt_of_le_of_lt hij hj⟩ + (j - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : i + m < d := by omega
    have hstep := (isStepTuple_def u).mp hu ⟨i + m, by omega⟩
    have hprev := ih (Nat.le_add_right i m) hm
    have h1 : (⟨i + (m + 1), hj⟩ : Fin d) = ⟨(⟨i + m, by omega⟩ : Fin (d - 1)).1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨i + m, hm⟩ : Fin d) = ⟨(⟨i + m, by omega⟩ : Fin (d - 1)).1, by omega⟩ :=
      Fin.ext rfl
    rw [h1, ← h2] at *
    omega

/-- The finite set of step-bounded weak compositions of `n` into `d` parts. -/
def stepTuples (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).filter fun u ↦
    IsStepTuple u ∧ ∑ i : Fin d, u i = n

/-- Unfolding of `stepTuples`. -/
theorem stepTuples_def (d n : ℕ) :
    stepTuples d n =
      (Fintype.piFinset fun _ : Fin d ↦ range (n + 1)).filter fun u ↦
        IsStepTuple u ∧ ∑ i : Fin d, u i = n := by
  unfold stepTuples
  rfl

/-- Membership characterization for `stepTuples d n`. -/
@[simp]
theorem mem_stepTuples {d n : ℕ} {u : Fin d → ℕ} :
    u ∈ stepTuples d n ↔ IsStepTuple u ∧ ∑ i : Fin d, u i = n := by
  simp only [stepTuples_def, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨hu, hsum⟩ ↦ ⟨fun i ↦ ?_, hu, hsum⟩⟩
  have hle : u i ≤ ∑ j : Fin d, u j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- $a_d(n)$, the number of weak compositions $(k_1, \dots, k_d) \in \mathbb{N}^d$ of $n$ with
$k_{j+1} \le k_j + 1$. For $d = 0$, $a_0(0) = 1$ and $a_0(n) = 0$ for $n \ge 1$. -/
def stepCount (d n : ℕ) : ℕ :=
  (stepTuples d n).card

/-- Unfolding of `stepCount`. -/
theorem stepCount_def (d n : ℕ) : stepCount d n = (stepTuples d n).card := by
  unfold stepCount
  rfl

/-- $a_0(n) = [n = 0]$. -/
@[simp, grind =]
theorem stepCount_zero_left (n : ℕ) : stepCount 0 n = if n = 0 then 1 else 0 := by
  rw [stepCount_def]
  split_ifs with hn
  · subst hn
    have huniv : stepTuples 0 0 = Finset.univ := by
      ext u
      simp only [mem_stepTuples, isStepTuple_zero, Fin.sum_univ_zero, mem_univ, and_self]
    rw [huniv, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u h
    simp only [mem_stepTuples, isStepTuple_zero, Fin.sum_univ_zero, true_and] at h
    exact hn h.symm

/-- $a_1(n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem stepCount_one_left (n : ℕ) : stepCount 1 n = 1 := by
  rw [stepCount_def]
  have heq : stepTuples 1 n = {fun _ : Fin 1 ↦ n} := by
    ext u
    simp only [mem_stepTuples, isStepTuple_one, true_and, Fin.sum_univ_one, mem_singleton]
    constructor
    · intro h
      ext i
      fin_cases i
      exact h
    · rintro rfl
      rfl
  rw [heq, card_singleton]

/-- $a_d(0) = 1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem stepCount_zero_right (d : ℕ) : stepCount d 0 = 1 := by
  rw [stepCount_def]
  have heq : stepTuples d 0 = {fun _ : Fin d ↦ 0} := by
    ext u
    simp only [mem_stepTuples, sum_eq_zero_iff, mem_univ, true_implies, mem_singleton]
    constructor
    · rintro ⟨_, h0⟩
      exact funext h0
    · rintro rfl
      refine ⟨(isStepTuple_def _).mpr fun i ↦ by simp, fun _ ↦ rfl⟩
  rw [heq, card_singleton]

/-- The generating series $A_d(q) = \sum_{n=0}^{\infty} a_d(n) q^n$ over a semiring `R`. -/
noncomputable def stepSeries (R : Type*) [Semiring R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (stepCount d n : R)

/-- Coefficient extraction for `stepSeries`. -/
@[simp, grind =]
theorem coeff_stepSeries (R : Type*) [Semiring R] (d n : ℕ) :
    PowerSeries.coeff n (stepSeries R d) = (stepCount d n : R) := by
  unfold stepSeries
  exact PowerSeries.coeff_mk n _

/-- $A_0(q) = 1$. -/
@[simp, grind =]
theorem stepSeries_zero (R : Type*) [Semiring R] : stepSeries R 0 = 1 := by
  ext n
  rw [coeff_stepSeries, stepCount_zero_left, PowerSeries.coeff_one]
  split_ifs <;> simp

/-! ### Bivariate generating series (Section 6) -/

/-- Bivariate generating series $\mathbf{A}(q, z) = \sum_{d=0}^{\infty} \sum_{n=0}^{\infty}
a_d(n) q^n z^d$ in `MvPowerSeries (Fin 2) R` (with $q = X_0$, $z = X_1$). -/
def bivariateStepSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ (stepCount (e 1) (e 0) : R)

/-- Coefficient extraction for `bivariateStepSeries`. -/
@[simp, grind =]
theorem coeff_bivariateStepSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateStepSeries R) = (stepCount (e 1) (e 0) : R) := by
  unfold bivariateStepSeries
  rfl

/-- Bivariate generating series $\mathbf{F}(q, z) = \sum_{k=0}^{\infty} \sum_{n=0}^{\infty}
f_k(n) q^n z^k$ in `MvPowerSeries (Fin 2) R` (with $q = X_0$, $z = X_1$). -/
def bivariateDurfeeSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ (normDurfeeTriangleCount (e 1) (e 0) : R)

/-- Coefficient extraction for `bivariateDurfeeSeries`. -/
@[simp, grind =]
theorem coeff_bivariateDurfeeSeries (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateDurfeeSeries R) =
      (normDurfeeTriangleCount (e 1) (e 0) : R) := by
  unfold bivariateDurfeeSeries
  rfl

/-- Rescaled bivariate series $\mathbf{A}(q, q z) = \sum_{d=0}^{\infty} \sum_{n=0}^{\infty}
a_d(n) q^{n+d} z^d$ in `MvPowerSeries (Fin 2) R`. -/
def bivariateStepSeriesShift (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun e ↦ if e 1 ≤ e 0 then (stepCount (e 1) (e 0 - e 1) : R) else 0

/-- Coefficient extraction for `bivariateStepSeriesShift`. -/
@[simp, grind =]
theorem coeff_bivariateStepSeriesShift (R : Type*) [Semiring R] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateStepSeriesShift R) =
      if e 1 ≤ e 0 then (stepCount (e 1) (e 0 - e 1) : R) else 0 := by
  unfold bivariateStepSeriesShift
  rfl

end Papers.arxiv_2507_19047
