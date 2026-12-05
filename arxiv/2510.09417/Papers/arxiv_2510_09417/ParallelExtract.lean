module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Jordy Aaldering, Bernard
   van Gastel, Sven-Bodo Scholz, "VQhull: a Fast Planar Quickhull", arXiv:2510.09417,
   https://arxiv.org/abs/2510.09417. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2510_09417.SubsetExtract

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Parallel Block-Cyclic Extraction and DNF Cleanup (`arXiv:2510.09417`, Section 3.2)

This module formalizes the parallel subset extraction algorithm of Section 3.2
(`main.tex:348-448`, Figure 4 `\label{fig:blockcycl}`) and cacheline-disjointness analysis of
Section 4 (`main.tex:474-475`) from Koopman, Aaldering, van Gastel, and Scholz,
*VQhull: a Fast Planar Quickhull* (`arXiv:2510.09417`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09417.blockCyclicThread`,
  `Papers.arxiv_2510_09417.blockCyclicIndices`: block-cyclic distribution of `[0, n)` over
  `T` threads with block size `b` (`main.tex:362-366`).
* `Papers.arxiv_2510_09417.ThreadExtractionSpec`: postcondition of the parallel per-thread
  extraction step (`main.tex:367-369, 446-447`).
* `Papers.arxiv_2510_09417.wlMin`, `Papers.arxiv_2510_09417.wlMax`,
  `Papers.arxiv_2510_09417.wrMin`, `Papers.arxiv_2510_09417.wrMax`: global pointer extrema
  across threads (`main.tex:426-430`).
* `Papers.arxiv_2510_09417.dnfRange`, `Papers.arxiv_2510_09417.parallelCleanup`:
  in-place Dutch National Flag 3-way partition over the active dirty window(s)
  `[w_l^{\min}, w_l^{\max}) ∪ [w_r^{\min}, w_r^{\max})` (`main.tex:436-448`).
* `Papers.arxiv_2510_09417.parallelStepWithSubsetExtract`: concrete instantiation running
  Algorithm 2 (`subsetExtract`) independently on each thread's block-cyclic slice.

## Main results

* `Papers.arxiv_2510_09417.mem_blockCyclicIndices_iff`: equivalence with the paper's
  `(T * k + t) * b + j` formula (`main.tex:365`).
* `Papers.arxiv_2510_09417.biUnion_blockCyclicIndices`,
  `Papers.arxiv_2510_09417.blockCyclicIndices_disjoint`: exact partition of `Fin n`.
* `Papers.arxiv_2510_09417.blockCyclic_cacheline_disjoint`: choosing `b` a multiple of the
  cacheline size `c` ensures distinct threads never share a cacheline (`main.tex:474-475`).
* `Papers.arxiv_2510_09417.parallel_key_observation`: the Key Observation of `main.tex:426-435`
  (`P[0, w_l^{\min}) ⊆ S₁`, `P[w_r^{\max}, n) ⊆ S₂`, `P[w_l^{\max}, w_r^{\min})` undefined, and
  all remaining `S₁`/`S₂` elements lie in `[w_l^{\min}, w_l^{\max}) ∪ [w_r^{\min}, w_r^{\max})`).
* `Papers.arxiv_2510_09417.counterexample_source_wrMax_interval`: concrete witness for the
  typographical slip `$P[0, w_r^{\max}) \subseteq S_2$` in `main.tex:431`.
* `Papers.arxiv_2510_09417.parallelCleanup_correct`: end-to-end correctness of the DNF cleanup
  step touching only `[w_l^{\min}, w_l^{\max}) ∪ [w_r^{\min}, w_r^{\max})`.
* `Papers.arxiv_2510_09417.parallelStepWithSubsetExtract_spec`: Algorithm 2 executed per thread
  satisfies `ThreadExtractionSpec`, yielding end-to-end correctness of full parallel VQhull
  extraction (`parallelExtract_end_to_end`).
-/

public section

namespace Papers.arxiv_2510_09417

/-! ### Block-Cyclic Distribution (`main.tex:362-366, 474-475`) -/

/-- Thread index owning global position `i` under a block-cyclic distribution over `T` threads
with block size `b` (`main.tex:362-366`). -/
def blockCyclicThread (T b i : ℕ) : ℕ :=
  (i / b) % T

/-- The set `I^(t)` of global array indices owned by thread `t` (`main.tex:365`). -/
def blockCyclicIndices (n T b t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ blockCyclicThread T b i.val = t

/-- Equivalence with the paper's explicit arithmetic form `{(T * k + t) * b + j | j < b}`
(`main.tex:365`, correcting the paper's variable-name typo `(pk + s)b + j`). -/
theorem mem_blockCyclicIndices_iff {n T b t : ℕ} (hb : 0 < b) (ht : t < T) (i : Fin n) :
    i ∈ blockCyclicIndices n T b t ↔
      ∃ k j : ℕ, j < b ∧ (T * k + t) * b + j = i.val := by
  unfold blockCyclicIndices blockCyclicThread
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨(i.val / b) / T, i.val % b, Nat.mod_lt _ hb, ?_⟩
    have h1 : T * ((i.val / b) / T) + (i.val / b) % T = i.val / b := Nat.div_add_mod _ _
    rw [h] at h1
    rw [h1, Nat.mul_comm, Nat.div_add_mod]
  · rintro ⟨k, j, hj, heq⟩
    have hdiv : i.val / b = T * k + t := by
      rw [← heq, Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, add_zero]
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- Distinct threads own disjoint index sets (`main.tex:363`). -/
theorem blockCyclicIndices_disjoint {n T b t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (blockCyclicIndices n T b t₁) (blockCyclicIndices n T b t₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  unfold blockCyclicIndices at h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (h1.symm.trans h2)

/-- The block-cyclic index sets `{I^(t) | t < T}` cover `Fin n` completely (`main.tex:363`). -/
theorem biUnion_blockCyclicIndices {n T b : ℕ} (hT : 0 < T) :
    (Finset.univ : Finset (Fin T)).biUnion (fun t ↦ blockCyclicIndices n T b t.val) =
      Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  refine ⟨⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩, ?_⟩
  unfold blockCyclicIndices
  simp

/-- Cacheline disjointness (`main.tex:474-475`): if the block size `b` is a multiple of the
cacheline size `c`, then indices owned by distinct threads lie in distinct cachelines. -/
theorem blockCyclic_cacheline_disjoint {n T b c t₁ t₂ : ℕ} (hdvd : c ∣ b)
    (hne : t₁ ≠ t₂) {i j : Fin n}
    (hi : i ∈ blockCyclicIndices n T b t₁) (hj : j ∈ blockCyclicIndices n T b t₂) :
    i.val / c ≠ j.val / c := by
  intro heq
  rcases hdvd with ⟨m, rfl⟩
  have h1 : i.val / (c * m) = (i.val / c) / m := (Nat.div_div_eq_div_mul i.val c m).symm
  have h2 : j.val / (c * m) = (j.val / c) / m := (Nat.div_div_eq_div_mul j.val c m).symm
  have hdiv : i.val / (c * m) = j.val / (c * m) := by rw [h1, h2, heq]
  unfold blockCyclicIndices blockCyclicThread at hi hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact hne (by rw [← hi, ← hj, hdiv])

/-! ### Parallel Extraction Specification and Key Observation (`main.tex:426-435`) -/

/-- Sorted list of global indices owned by thread `t`. -/
def threadIndexList (n T b t : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ blockCyclicThread T b i.val == t

private theorem mem_threadIndexList_iff {n T b t : ℕ} {i : Fin n} :
    i ∈ threadIndexList n T b t ↔ i ∈ blockCyclicIndices n T b t := by
  unfold threadIndexList blockCyclicIndices
  simp

private theorem filter_mem_blockCyclicIndices_eq_threadIndexList (n T b t : ℕ) :
    (List.finRange n).filter (fun i ↦ decide (i ∈ blockCyclicIndices n T b t)) =
      threadIndexList n T b t := by
  unfold threadIndexList
  congr 1
  funext i
  by_cases h : blockCyclicThread T b i.val = t
  · have hmem : i ∈ blockCyclicIndices n T b t := by unfold blockCyclicIndices; simp [h]
    simp [hmem, h]
  · have hmem : i ∉ blockCyclicIndices n T b t := by unfold blockCyclicIndices; simp [h]
    simp [hmem, h]

/-- Multiset of all `some x` entries in `A` whose indices lie in a finset `I` and satisfy `p`. -/
def optionSliceMultiset {α : Type*} {n : ℕ} (A : Fin n → Option α) (I : Finset (Fin n))
    (p : α → Bool) : Multiset α :=
  (((List.finRange n).filter fun i ↦ decide (i ∈ I)).filterMap fun i ↦
    match A i with
    | some x => if p x then some x else none
    | none => none : List α)

/-- Specification of the array `A : Fin n → Option α` and per-thread write pointers
`wl, wr : Fin T → ℕ` produced by the parallel step (`main.tex:367-369, 426-447`), where
`Option.none` models the `NaN` sentinel for undefined slots (`main.tex:447`). -/
structure ThreadExtractionSpec {α : Type*} {n T b : ℕ} (inS₁ inS₂ : α → Bool)
    (P₀ : Fin n → α) (A : Fin n → Option α) (wl wr : Fin T → ℕ) : Prop where
  /-- Pointer ordering per thread: `w_l^t ≤ w_r^t ≤ n`. -/
  wl_le_wr : ∀ t : Fin T, wl t ≤ wr t
  /-- Pointer upper bound per thread: `w_r^t ≤ n`. -/
  wr_le_n : ∀ t : Fin T, wr t ≤ n
  /-- Thread `t`'s left region `[0, w_l^t) ∩ I^(t)` lies in `S₁`. -/
  left_mem : ∀ t : Fin T, ∀ i ∈ blockCyclicIndices n T b t.val,
    i.val < wl t → ∃ x, A i = some x ∧ inS₁ x = true
  /-- Thread `t`'s middle region `[w_l^t, w_r^t) ∩ I^(t)` is undefined (`none` / `NaN`). -/
  mid_none : ∀ t : Fin T, ∀ i ∈ blockCyclicIndices n T b t.val,
    wl t ≤ i.val → i.val < wr t → A i = none
  /-- Thread `t`'s right region `[w_r^t, n) ∩ I^(t)` lies in `S₂`. -/
  right_mem : ∀ t : Fin T, ∀ i ∈ blockCyclicIndices n T b t.val,
    wr t ≤ i.val → ∃ x, A i = some x ∧ inS₂ x = true
  /-- Exact `S₁` multiset preservation on thread `t`'s owned indices `I^(t)`. -/
  multiset_S₁ : ∀ t : Fin T,
    optionSliceMultiset A (blockCyclicIndices n T b t.val) inS₁ =
      (((threadIndexList n T b t.val).map P₀).filter inS₁ : Multiset α)
  /-- Exact `S₂` multiset preservation on thread `t`'s owned indices `I^(t)`. -/
  multiset_S₂ : ∀ t : Fin T,
    optionSliceMultiset A (blockCyclicIndices n T b t.val) inS₂ =
      (((threadIndexList n T b t.val).map P₀).filter inS₂ : Multiset α)

/-- Minimum left write pointer `w_l^{\min} := \min_t w_l^t` (`main.tex:427`). -/
def wlMin {T : ℕ} (wl : Fin T → ℕ) (hT : 0 < T) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) wl

/-- Maximum left write pointer `w_l^{\max} := \max_t w_l^t` (`main.tex:428`). -/
def wlMax {T : ℕ} (wl : Fin T → ℕ) (hT : 0 < T) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) wl

/-- Minimum right write pointer `w_r^{\min} := \min_t w_r^t` (`main.tex:429`). -/
def wrMin {T : ℕ} (wr : Fin T → ℕ) (hT : 0 < T) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) wr

/-- Maximum right write pointer `w_r^{\max} := \max_t w_r^t` (`main.tex:430`). -/
def wrMax {T : ℕ} (wr : Fin T → ℕ) (hT : 0 < T) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩) wr

/-- Basic ordering bounds on `wlMin`, `wlMax`, `wrMin`, `wrMax`. -/
theorem pointer_extrema_bounds {T : ℕ} (wl wr : Fin T → ℕ) (hT : 0 < T) {n : ℕ}
    (hle : ∀ t : Fin T, wl t ≤ wr t) (hn : ∀ t : Fin T, wr t ≤ n) :
    wlMin wl hT ≤ wlMax wl hT ∧
    wlMin wl hT ≤ wrMin wr hT ∧
    wlMax wl hT ≤ wrMax wr hT ∧
    wrMin wr hT ≤ wrMax wr hT ∧
    wrMax wr hT ≤ n := by
  let t₀ : Fin T := ⟨0, hT⟩
  have h1 : wlMin wl hT ≤ wlMax wl hT :=
    (Finset.inf'_le wl (Finset.mem_univ t₀)).trans (Finset.le_sup' wl (Finset.mem_univ t₀))
  have h2 : wlMin wl hT ≤ wrMin wr hT := by
    unfold wrMin
    rw [Finset.le_inf'_iff]
    intro t _
    exact (Finset.inf'_le wl (Finset.mem_univ t)).trans (hle t)
  have h3 : wlMax wl hT ≤ wrMax wr hT := by
    unfold wlMax
    rw [Finset.sup'_le_iff]
    intro t _
    exact (hle t).trans (Finset.le_sup' wr (Finset.mem_univ t))
  have h4 : wrMin wr hT ≤ wrMax wr hT :=
    (Finset.inf'_le wr (Finset.mem_univ t₀)).trans (Finset.le_sup' wr (Finset.mem_univ t₀))
  have h5 : wrMax wr hT ≤ n := by
    unfold wrMax
    rw [Finset.sup'_le_iff]
    intro t _
    exact hn t
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Key Observation of Section 3.2 (`main.tex:426-435`):
1. Every slot in `[0, w_l^{\min})` holds an element of `S₁`.
2. Every slot in `[w_r^{\max}, n)` holds an element of `S₂` (repairing the source text's
   typographical slip `$P[0, w_r^{\max})$` in `main.tex:431`).
3. Every slot in `[w_l^{\max}, w_r^{\min})` is undefined (`none`).
4. Every remaining `S₁` slot outside `[0, w_l^{\min})` lies in `[w_l^{\min}, w_l^{\max})`, and
   every remaining `S₂` slot outside `[w_r^{\max}, n)` lies in `[w_r^{\min}, w_r^{\max})`. -/
theorem parallel_key_observation {α : Type*} {n T b : ℕ} (hT : 0 < T)
    {inS₁ inS₂ : α → Bool} (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    {P₀ : Fin n → α} {A : Fin n → Option α} {wl wr : Fin T → ℕ}
    (hspec : ThreadExtractionSpec (b := b) inS₁ inS₂ P₀ A wl wr) :
    (∀ i : Fin n, i.val < wlMin wl hT → ∃ x, A i = some x ∧ inS₁ x = true) ∧
    (∀ i : Fin n, wrMax wr hT ≤ i.val → ∃ x, A i = some x ∧ inS₂ x = true) ∧
    (∀ i : Fin n, wlMax wl hT ≤ i.val → i.val < wrMin wr hT → A i = none) ∧
    (∀ i : Fin n, ∀ x, A i = some x → inS₁ x = true →
      i.val < wlMin wl hT ∨ (wlMin wl hT ≤ i.val ∧ i.val < wlMax wl hT)) ∧
    (∀ i : Fin n, ∀ x, A i = some x → inS₂ x = true →
      wrMax wr hT ≤ i.val ∨ (wrMin wr hT ≤ i.val ∧ i.val < wrMax wr hT)) := by
  have hown : ∀ i : Fin n, ∃ t : Fin T, i ∈ blockCyclicIndices n T b t.val := fun i ↦
    ⟨⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩, by unfold blockCyclicIndices; simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases hown i with ⟨t, ht⟩
    have hlt : i.val < wl t := lt_of_lt_of_le hi (Finset.inf'_le wl (Finset.mem_univ t))
    exact hspec.left_mem t i ht hlt
  · intro i hi
    rcases hown i with ⟨t, ht⟩
    have hge : wr t ≤ i.val := (Finset.le_sup' wr (Finset.mem_univ t)).trans hi
    exact hspec.right_mem t i ht hge
  · intro i hlo hhi
    rcases hown i with ⟨t, ht⟩
    have h1 : wl t ≤ i.val := (Finset.le_sup' wl (Finset.mem_univ t)).trans hlo
    have h2 : i.val < wr t := lt_of_lt_of_le hhi (Finset.inf'_le wr (Finset.mem_univ t))
    exact hspec.mid_none t i ht h1 h2
  · intro i x hAi h1
    rcases hown i with ⟨t, ht⟩
    by_cases hlt : i.val < wlMin wl hT
    · exact Or.inl hlt
    · right
      refine ⟨Nat.le_of_not_lt hlt, ?_⟩
      have hi_lt_wlt : i.val < wl t := by
        by_contra hge
        have hge' : wl t ≤ i.val := Nat.le_of_not_lt hge
        by_cases hlt2 : i.val < wr t
        · have hnone := hspec.mid_none t i ht hge' hlt2
          rw [hAi] at hnone
          cases hnone
        · rcases hspec.right_mem t i ht (Nat.le_of_not_lt hlt2) with ⟨y, hAy, h2⟩
          rw [hAi] at hAy
          cases Option.some.inj hAy
          exact hdisj x ⟨h1, h2⟩
      exact lt_of_lt_of_le hi_lt_wlt (Finset.le_sup' wl (Finset.mem_univ t))
  · intro i x hAi h2
    rcases hown i with ⟨t, ht⟩
    by_cases hge : wrMax wr hT ≤ i.val
    · exact Or.inl hge
    · right
      refine ⟨?_, Nat.lt_of_not_le hge⟩
      have hi_ge_wrt : wr t ≤ i.val := by
        by_contra hlt
        have hlt' : i.val < wr t := Nat.lt_of_not_le hlt
        by_cases hlt1 : i.val < wl t
        · rcases hspec.left_mem t i ht hlt1 with ⟨y, hAy, h1⟩
          rw [hAi] at hAy
          cases Option.some.inj hAy
          exact hdisj x ⟨h1, h2⟩
        · have hnone := hspec.mid_none t i ht (Nat.le_of_not_lt hlt1) hlt'
          rw [hAi] at hnone
          cases hnone
      exact (Finset.inf'_le wr (Finset.mem_univ t)).trans hi_ge_wrt

/-- Counterexample to the typographical slip in `main.tex:431` ("all points in `P[0, w_r^{\max})`
are in `S₂`"): on a valid 2-thread block-cyclic extraction of 4 elements where index 0 belongs to
`S₁`, `0 < w_r^{\max}` yet `A 0` belongs to `S₁` (not `S₂`). -/
theorem counterexample_source_wrMax_interval :
    ∃ (P₀ : Fin 4 → Fin 3) (A : Fin 4 → Option (Fin 3)) (wl wr : Fin 2 → ℕ),
      let inS₁ : Fin 3 → Bool := fun x ↦ x == 1
      let inS₂ : Fin 3 → Bool := fun x ↦ x == 2
      ThreadExtractionSpec (b := 1) inS₁ inS₂ P₀ A wl wr ∧
      0 < wrMax wr (by decide) ∧
      (∀ x, A ⟨0, by decide⟩ = some x → inS₂ x = false) := by
  let P₀ : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  let A : Fin 4 → Option (Fin 3) := ![some 1, some 1, some 2, some 2]
  let wl : Fin 2 → ℕ := ![2, 2]
  let wr : Fin 2 → ℕ := ![2, 2]
  refine ⟨P₀, A, wl, wr, ?_, by decide, by decide⟩
  refine
    { wl_le_wr := by decide
      wr_le_n := by decide
      left_mem := ?_
      mid_none := ?_
      right_mem := ?_
      multiset_S₁ := ?_
      multiset_S₂ := ?_ }
  · intro t i hi hlt
    fin_cases t <;> fin_cases i <;> simp_all [blockCyclicIndices, blockCyclicThread, wl, A]
  · intro t i hi hlo hhi
    fin_cases t <;> fin_cases i <;> simp_all [blockCyclicIndices, blockCyclicThread, wl, wr]
  · intro t i hi hge
    fin_cases t <;> fin_cases i <;> simp_all [blockCyclicIndices, blockCyclicThread, wr, A]
  · intro t
    fin_cases t <;> decide
  · intro t
    fin_cases t <;> decide

/-! ### In-Place Dutch National Flag 3-Way Cleanup (`main.tex:436-448`) -/

/-- Swap two entries `a, b : Fin n` in an array `A : Fin n → β`. -/
def swapAt {β : Type*} {n : ℕ} (A : Fin n → β) (a b : Fin n) : Fin n → β :=
  fun i ↦ if i = a then A b else if i = b then A a else A i

private theorem swapAt_self {β : Type*} {n : ℕ} (A : Fin n → β) (a : Fin n) :
    swapAt A a a = A := by
  funext i
  unfold swapAt
  split_ifs with h <;> simp [h]

private theorem sliceList_swapAt_perm {β : Type*} {n : ℕ} (A : Fin n → β)
    {lo hi : ℕ} (hhi : hi ≤ n) {a b : Fin n}
    (ha : lo ≤ a.val ∧ a.val < hi) (hb : lo ≤ b.val ∧ b.val < hi) :
    (sliceList (swapAt A a b) lo hi).Perm (sliceList A lo hi) := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hcount : ∀ (B : Fin n → β),
      (sliceList B lo hi).count x =
        ((Finset.univ.filter fun i : Fin n ↦ lo ≤ i.val ∧ i.val < hi ∧ B i = x).card) := by
    intro B
    rw [List.count_eq_length_filter]
    have hmap : sliceList B lo hi =
        (List.finRange (hi - lo)).map (fun k ↦ B ⟨lo + k.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [sliceList_length B hhi]
      · intro i h1 h2
        rw [sliceList_getElem B hhi i h1]
        simp
    rw [hmap, List.filter_map, List.length_map]
    simp only [Function.comp_def]
    have hfin : ((List.finRange (hi - lo)).filter (fun k ↦ B ⟨lo + k.val, by omega⟩ == x)).length =
        ((Finset.univ : Finset (Fin (hi - lo))).filter
          fun k ↦ B ⟨lo + k.val, by omega⟩ = x).card := by
      have hnodup : ((List.finRange (hi - lo)).filter
          (fun k ↦ B ⟨lo + k.val, by omega⟩ == x)).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext k
      simp
    rw [hfin]
    refine Finset.card_bij (fun k _ ↦ ⟨lo + k.val, by omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨by omega, by omega, hk⟩
    · intro k₁ _ k₂ _ heq
      have := congrArg Fin.val heq
      dsimp at this
      exact Fin.ext (by omega)
    · intro i hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      refine ⟨⟨i.val - lo, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨lo + (i.val - lo), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [this]
        exact hi'.2.2
      · exact Fin.ext (by dsimp; omega)
  rw [hcount (swapAt A a b), hcount A]
  refine Finset.card_bij (fun i _ ↦ Equiv.swap a b i) ?_ ?_ ?_
  · intro i hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    by_cases hia : i = a
    · subst hia
      simp only [Equiv.swap_apply_left]
      exact ⟨hb.1, hb.2, by simpa [swapAt] using hi'.2.2⟩
    · by_cases hib : i = b
      · subst hib
        simp only [Equiv.swap_apply_right]
        exact ⟨ha.1, ha.2, by simpa [swapAt, hia] using hi'.2.2⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
        exact ⟨hi'.1, hi'.2.1, by simpa [swapAt, hia, hib] using hi'.2.2⟩
  · intro i₁ _ i₂ _ heq
    exact (Equiv.swap a b).injective heq
  · intro j hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    refine ⟨Equiv.swap a b j, ?_, Equiv.swap_apply_self a b j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hja : j = a
    · subst hja
      simp only [Equiv.swap_apply_left]
      refine ⟨hb.1, hb.2, ?_⟩
      unfold swapAt
      by_cases hab' : b = j
      · subst hab'; simp [hj'.2.2]
      · simp [hab', hj'.2.2]
    · by_cases hjb : j = b
      · subst hjb
        simp only [Equiv.swap_apply_right]
        exact ⟨ha.1, ha.2, by simp [swapAt, hj'.2.2]⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        exact ⟨hj'.1, hj'.2.1, by simp [swapAt, hja, hjb, hj'.2.2]⟩

/-- One step of the in-place 3-way Dutch National Flag partition on `A[lo, hi)`
(`main.tex:441-447`):
- `some x` with `inS₁ x` swaps to `l` and increments `l, m`,
- `some x` with `inS₂ x` swaps to `r - 1` and decrements `r`,
- `none` (undefined / `NaN`) stays in the middle and increments `m`. -/
def dnfStep {α : Type*} {n : ℕ} (inS₁ inS₂ : α → Bool)
    (st : (Fin n → Option α) × ℕ × ℕ × ℕ) : (Fin n → Option α) × ℕ × ℕ × ℕ :=
  let A := st.1
  let l := st.2.1
  let m := st.2.2.1
  let r := st.2.2.2
  if h : m < r ∧ l ≤ m ∧ r ≤ n then
    match A ⟨m, by omega⟩ with
    | some x =>
      if inS₁ x then
        (swapAt A ⟨l, by omega⟩ ⟨m, by omega⟩, l + 1, m + 1, r)
      else if inS₂ x then
        (swapAt A ⟨m, by omega⟩ ⟨r - 1, by omega⟩, l, m, r - 1)
      else
        (A, l, m + 1, r)
    | none => (A, l, m + 1, r)
  else
    st

/-- Iterate `dnfStep` a fixed number `fuel` of times. -/
def dnfLoopFuel {α : Type*} {n : ℕ} (inS₁ inS₂ : α → Bool) :
    ℕ → (Fin n → Option α) × ℕ × ℕ × ℕ → (Fin n → Option α) × ℕ × ℕ × ℕ
  | 0, st => st
  | k + 1, st => dnfLoopFuel inS₁ inS₂ k (dnfStep inS₁ inS₂ st)

/-- In-place Dutch National Flag 3-way partition of the subarray `A[lo, hi)` into
`[lo, l) ⊆ S₁`, `[l, r) = none`, `[r, hi) ⊆ S₂` (`main.tex:441-447`). -/
def dnfRange {α : Type*} {n : ℕ} (inS₁ inS₂ : α → Bool)
    (A : Fin n → Option α) (lo hi : ℕ) : (Fin n → Option α) × ℕ × ℕ :=
  let res := dnfLoopFuel inS₁ inS₂ (hi - lo) (A, lo, lo, hi)
  (res.1, res.2.1, res.2.2.2)

private structure DnfInv {α : Type*} {n : ℕ} (inS₁ inS₂ : α → Bool)
    (A₀ : Fin n → Option α) (lo hi : ℕ) (st : (Fin n → Option α) × ℕ × ℕ × ℕ) : Prop where
  lo_le_l : lo ≤ st.2.1
  l_le_m : st.2.1 ≤ st.2.2.1
  m_le_r : st.2.2.1 ≤ st.2.2.2
  r_le_hi : st.2.2.2 ≤ hi
  outside_eq : ∀ i : Fin n, i.val < lo ∨ hi ≤ i.val → st.1 i = A₀ i
  perm_range : (sliceList st.1 lo hi).Perm (sliceList A₀ lo hi)
  valid_vals : ∀ i : Fin n, lo ≤ i.val → i.val < hi →
    ∀ x, st.1 i = some x → inS₁ x = true ∨ inS₂ x = true
  left_ok : ∀ i : Fin n, lo ≤ i.val → i.val < st.2.1 →
    ∃ x, st.1 i = some x ∧ inS₁ x = true
  mid_ok : ∀ i : Fin n, st.2.1 ≤ i.val → i.val < st.2.2.1 → st.1 i = none
  right_ok : ∀ i : Fin n, st.2.2.2 ≤ i.val → i.val < hi →
    ∃ x, st.1 i = some x ∧ inS₂ x = true

private theorem dnfStep_inv {α : Type*} {n : ℕ} {inS₁ inS₂ : α → Bool}
    {A₀ : Fin n → Option α} {lo hi : ℕ} (hhi : hi ≤ n)
    {st : (Fin n → Option α) × ℕ × ℕ × ℕ}
    (hinv : DnfInv inS₁ inS₂ A₀ lo hi st) (hlt : st.2.2.1 < st.2.2.2) :
    DnfInv inS₁ inS₂ A₀ lo hi (dnfStep inS₁ inS₂ st) ∧
    (dnfStep inS₁ inS₂ st).2.2.2 - (dnfStep inS₁ inS₂ st).2.2.1 =
      st.2.2.2 - st.2.2.1 - 1 := by
  rcases st with ⟨A, l, m, r⟩
  have hlo_l := hinv.lo_le_l
  have hl_m := hinv.l_le_m
  have hm_r := hinv.m_le_r
  have hr_hi := hinv.r_le_hi
  dsimp only at hlt hlo_l hl_m hm_r hr_hi
  have hr_n : r ≤ n := hr_hi.trans hhi
  unfold dnfStep
  simp only [hlt, hl_m, hr_n, and_self, ↓reduceDIte]
  cases hAm : A ⟨m, by omega⟩ with
  | none =>
    dsimp only
    refine ⟨?_, by omega⟩
    refine
      { lo_le_l := hlo_l
        l_le_m := by dsimp only; omega
        m_le_r := by dsimp only; omega
        r_le_hi := hr_hi
        outside_eq := hinv.outside_eq
        perm_range := hinv.perm_range
        valid_vals := hinv.valid_vals
        left_ok := hinv.left_ok
        mid_ok := fun i h1 h2 ↦ by
          dsimp only at h1 h2
          by_cases him : i.val = m
          · have : i = ⟨m, by omega⟩ := Fin.ext him
            exact this ▸ hAm
          · exact hinv.mid_ok i h1 (by change i.val < m; omega)
        right_ok := hinv.right_ok }
  | some x =>
    dsimp only
    have hvalid := hinv.valid_vals ⟨m, by omega⟩ (by dsimp; omega) (by dsimp; omega) x hAm
    by_cases h1 : inS₁ x = true
    · simp only [h1, ↓reduceIte]
      set il : Fin n := ⟨l, by omega⟩
      set im : Fin n := ⟨m, by omega⟩
      have hperm : (sliceList (swapAt A il im) lo hi).Perm (sliceList A₀ lo hi) :=
        (sliceList_swapAt_perm A hhi ⟨by dsimp [il]; omega, by dsimp [il]; omega⟩
          ⟨by dsimp [im]; omega, by dsimp [im]; omega⟩).trans hinv.perm_range
      refine ⟨?_, by omega⟩
      refine
        { lo_le_l := by dsimp only; omega
          l_le_m := by dsimp only; omega
          m_le_r := by dsimp only; omega
          r_le_hi := hr_hi
          outside_eq := fun i hout ↦ by
            have hne1 : i ≠ il := fun h ↦ by subst h; dsimp [il] at hout; omega
            have hne2 : i ≠ im := fun h ↦ by subst h; dsimp [im] at hout; omega
            simp only [swapAt, hne1, hne2, ↓reduceIte]
            exact hinv.outside_eq i hout
          perm_range := hperm
          valid_vals := fun i hlo hlt' y hy ↦ by
            dsimp only at hy
            unfold swapAt at hy
            split_ifs at hy
            · exact hinv.valid_vals im (by dsimp [im]; omega) (by dsimp [im]; omega) y hy
            · exact hinv.valid_vals il (by dsimp [il]; omega) (by dsimp [il]; omega) y hy
            · exact hinv.valid_vals i hlo hlt' y hy
          left_ok := fun i hlo hlt' ↦ by
            dsimp only at hlt'
            by_cases hil : i = il
            · subst hil
              exact ⟨x, by simp [swapAt, hAm], h1⟩
            · have hilt : i.val < l := by
                have : i.val ≠ l := fun h ↦ hil (Fin.ext h)
                omega
              have him : i ≠ im := fun h ↦ by subst h; dsimp [im] at hilt; omega
              simpa [swapAt, hil, him] using hinv.left_ok i hlo hilt
          mid_ok := fun i hlo hlt' ↦ by
            dsimp only at hlo hlt'
            by_cases him : i = im
            · subst him
              by_cases hlm : l = m
              · dsimp [im] at hlo; omega
              · have hil' : im ≠ il := fun h ↦ hlm (congrArg Fin.val h).symm
                simp only [swapAt, hil', ↓reduceIte]
                exact hinv.mid_ok il le_rfl (by dsimp [il]; omega)
            · have hil : i ≠ il := fun h ↦ by subst h; dsimp [il] at hlo; omega
              simp only [swapAt, hil, him, ↓reduceIte]
              exact hinv.mid_ok i (by change l ≤ i.val; omega) (by
                have : i.val ≠ m := fun h ↦ him (Fin.ext h)
                change i.val < m; omega)
          right_ok := fun i hlo hlt' ↦ by
            dsimp only at hlo
            have hil : i ≠ il := fun h ↦ by subst h; dsimp [il] at hlo; omega
            have him : i ≠ im := fun h ↦ by subst h; dsimp [im] at hlo; omega
            simpa [swapAt, hil, him] using hinv.right_ok i hlo hlt' }
    · have h2 : inS₂ x = true := hvalid.resolve_left h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      set im : Fin n := ⟨m, by omega⟩
      set ir : Fin n := ⟨r - 1, by omega⟩
      have hperm : (sliceList (swapAt A im ir) lo hi).Perm (sliceList A₀ lo hi) :=
        (sliceList_swapAt_perm A hhi ⟨by dsimp [im]; omega, by dsimp [im]; omega⟩
          ⟨by dsimp [ir]; omega, by dsimp [ir]; omega⟩).trans hinv.perm_range
      refine ⟨?_, by omega⟩
      refine
        { lo_le_l := hlo_l
          l_le_m := hl_m
          m_le_r := by dsimp only; omega
          r_le_hi := by dsimp only; omega
          outside_eq := fun i hout ↦ by
            have hne1 : i ≠ im := fun h ↦ by subst h; dsimp [im] at hout; omega
            have hne2 : i ≠ ir := fun h ↦ by subst h; dsimp [ir] at hout; omega
            simp only [swapAt, hne1, hne2, ↓reduceIte]
            exact hinv.outside_eq i hout
          perm_range := hperm
          valid_vals := fun i hlo hlt' y hy ↦ by
            dsimp only at hy
            unfold swapAt at hy
            split_ifs at hy
            · exact hinv.valid_vals ir (by dsimp [ir]; omega) (by dsimp [ir]; omega) y hy
            · exact hinv.valid_vals im (by dsimp [im]; omega) (by dsimp [im]; omega) y hy
            · exact hinv.valid_vals i hlo hlt' y hy
          left_ok := fun i hlo hlt' ↦ by
            dsimp only at hlt'
            have him : i ≠ im := fun h ↦ by subst h; dsimp [im] at hlt'; omega
            have hir : i ≠ ir := fun h ↦ by subst h; dsimp [ir] at hlt'; omega
            simpa [swapAt, him, hir] using hinv.left_ok i hlo hlt'
          mid_ok := fun i hlo hlt' ↦ by
            dsimp only at hlo hlt'
            have him : i ≠ im := fun h ↦ by subst h; dsimp [im] at hlt'; omega
            have hir : i ≠ ir := fun h ↦ by subst h; dsimp [ir] at hlt'; omega
            simpa [swapAt, him, hir] using hinv.mid_ok i hlo hlt'
          right_ok := fun i hlo hlt' ↦ by
            dsimp only at hlo
            by_cases hir : i = ir
            · subst hir
              by_cases hmr : m = r - 1
              · have : ir = im := Fin.ext (by dsimp [ir, im]; omega)
                rw [this, swapAt_self]
                exact ⟨x, hAm, h2⟩
              · have hne : ir ≠ im := fun h ↦ hmr (congrArg Fin.val h).symm
                exact ⟨x, by simp [swapAt, hne, hAm], h2⟩
            · have hge : r ≤ i.val := by
                have : i.val ≠ r - 1 := fun h ↦ hir (Fin.ext h)
                omega
              have him : i ≠ im := fun h ↦ by subst h; dsimp [im] at hge; omega
              simpa [swapAt, him, hir] using hinv.right_ok i hge hlt' }

private theorem dnfLoopFuel_inv {α : Type*} {n : ℕ} {inS₁ inS₂ : α → Bool}
    {A₀ : Fin n → Option α} {lo hi : ℕ} (hhi : hi ≤ n) :
    ∀ (k : ℕ) (st : (Fin n → Option α) × ℕ × ℕ × ℕ),
      DnfInv inS₁ inS₂ A₀ lo hi st →
      st.2.2.2 - st.2.2.1 = k →
      let st' := dnfLoopFuel inS₁ inS₂ k st
      DnfInv inS₁ inS₂ A₀ lo hi st' ∧ st'.2.2.1 = st'.2.2.2
  | 0, st, hinv, hspan => by
    refine ⟨hinv, ?_⟩
    change st.2.2.1 = st.2.2.2
    have := hinv.m_le_r
    omega
  | k + 1, st, hinv, hspan => by
    have hlt : st.2.2.1 < st.2.2.2 := by omega
    have ⟨hstep, hsp⟩ := dnfStep_inv hhi hinv hlt
    exact dnfLoopFuel_inv hhi k (dnfStep inS₁ inS₂ st) hstep (by omega)

/-- Correctness of in-place 3-way Dutch National Flag partition `dnfRange` on `[lo, hi)`. -/
theorem dnfRange_correct {α : Type*} {n : ℕ} {inS₁ inS₂ : α → Bool}
    (A₀ : Fin n → Option α) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hvalid : ∀ i : Fin n, lo ≤ i.val → i.val < hi →
      ∀ x, A₀ i = some x → inS₁ x = true ∨ inS₂ x = true) :
    let res := dnfRange inS₁ inS₂ A₀ lo hi
    lo ≤ res.2.1 ∧
    res.2.1 ≤ res.2.2 ∧
    res.2.2 ≤ hi ∧
    (∀ i : Fin n, i.val < lo ∨ hi ≤ i.val → res.1 i = A₀ i) ∧
    (sliceList res.1 lo hi).Perm (sliceList A₀ lo hi) ∧
    (∀ i : Fin n, lo ≤ i.val → i.val < res.2.1 → ∃ x, res.1 i = some x ∧ inS₁ x = true) ∧
    (∀ i : Fin n, res.2.1 ≤ i.val → i.val < res.2.2 → res.1 i = none) ∧
    (∀ i : Fin n, res.2.2 ≤ i.val → i.val < hi → ∃ x, res.1 i = some x ∧ inS₂ x = true) := by
  have hinit : DnfInv inS₁ inS₂ A₀ lo hi (A₀, lo, lo, hi) :=
    { lo_le_l := le_rfl
      l_le_m := le_rfl
      m_le_r := hlo
      r_le_hi := le_rfl
      outside_eq := fun _ _ ↦ rfl
      perm_range := List.Perm.refl _
      valid_vals := hvalid
      left_ok := fun i h1 h2 ↦ by dsimp at h2; omega
      mid_ok := fun i h1 h2 ↦ by dsimp at h1 h2; omega
      right_ok := fun i h1 h2 ↦ by dsimp at h1; omega }
  have ⟨hfin, hm_eq⟩ := dnfLoopFuel_inv hhi (hi - lo) (A₀, lo, lo, hi) hinit rfl
  refine ⟨hfin.lo_le_l, hm_eq ▸ hfin.l_le_m, hfin.r_le_hi, hfin.outside_eq, hfin.perm_range,
    hfin.left_ok, ?_, hfin.right_ok⟩
  intro i h1 h2
  exact hfin.mid_ok i h1 (hm_eq.symm ▸ h2)

/-- Parallel cleanup step (`main.tex:436-448`): touches ONLY the dirty window(s)
`[w_l^{\min}, w_l^{\max}) ∪ [w_r^{\min}, w_r^{\max})`. When `w_l^{\max} ≤ w_r^{\min}`, the two
windows are cleaned independently without touching `[w_l^{\max}, w_r^{\min})`; otherwise they
merge into the single interval `[w_l^{\min}, w_r^{\max})`. -/
def parallelCleanup {α : Type*} {n T : ℕ} (inS₁ inS₂ : α → Bool)
    (A : Fin n → Option α) (wl wr : Fin T → ℕ) (hT : 0 < T) :
    (Fin n → Option α) × ℕ × ℕ :=
  let a := wlMin wl hT
  let b := wlMax wl hT
  let c := wrMin wr hT
  let d := wrMax wr hT
  if b ≤ c then
    let resL := dnfRange inS₁ inS₂ A a b
    let resR := dnfRange inS₁ inS₂ resL.1 c d
    (resR.1, resL.2.1, resR.2.2)
  else
    dnfRange inS₁ inS₂ A a d

private theorem perm_full_of_perm_range {β : Type*} {n : ℕ} {A₁ A₂ : Fin n → β}
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (hout : ∀ i : Fin n, i.val < lo ∨ hi ≤ i.val → A₁ i = A₂ i)
    (hperm : (sliceList A₁ lo hi).Perm (sliceList A₂ lo hi)) :
    (List.ofFn A₁).Perm (List.ofFn A₂) := by
  have h1 : List.ofFn A₁ = sliceList A₁ 0 lo ++ sliceList A₁ lo hi ++ sliceList A₁ hi n := by
    rw [sliceList_append A₁ 0 lo hi (Nat.zero_le _) hlo hhi,
      sliceList_append A₁ 0 hi n (Nat.zero_le _) hhi le_rfl, sliceList_full]
  have h2 : List.ofFn A₂ = sliceList A₂ 0 lo ++ sliceList A₂ lo hi ++ sliceList A₂ hi n := by
    rw [sliceList_append A₂ 0 lo hi (Nat.zero_le _) hlo hhi,
      sliceList_append A₂ 0 hi n (Nat.zero_le _) hhi le_rfl, sliceList_full]
  have hpre : sliceList A₁ 0 lo = sliceList A₂ 0 lo :=
    sliceList_congr (hlo.trans hhi) fun i _ hlt ↦ hout i (Or.inl hlt)
  have hsuf : sliceList A₁ hi n = sliceList A₂ hi n :=
    sliceList_congr le_rfl fun i hge _ ↦ hout i (Or.inr hge)
  rw [h1, h2, hpre, hsuf]
  exact ((List.Perm.refl _).append hperm).append (List.Perm.refl _)

private theorem perm_finRange_blockCyclic (n T b : ℕ) (hT : 0 < T) :
    (List.finRange n).Perm
      ((List.finRange T).flatMap fun t ↦ threadIndexList n T b t.val) := by
  have hnodup_rhs :
      ((List.finRange T).flatMap fun t ↦ threadIndexList n T b t.val).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ ↦ (List.nodup_finRange n).filter _, ?_⟩
    exact (List.nodup_finRange T).imp_of_mem fun {t₁ t₂} _ _ hne ↦ by
      intro x hx1 hx2
      rw [mem_threadIndexList_iff] at hx1 hx2
      exact Finset.disjoint_left.mp
        (blockCyclicIndices_disjoint (by intro h; exact hne (Fin.ext h))) hx1 hx2
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange n) hnodup_rhs]
  intro i
  simp only [List.mem_finRange, List.mem_flatMap, mem_threadIndexList_iff, true_and, true_iff]
  refine ⟨⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩, ?_⟩
  unfold blockCyclicIndices
  simp

private theorem filterMap_flatMap_multiset_congr {α γ : Type*}
    (l : List γ) (f g : γ → List α)
    (h : ∀ x ∈ l, (f x : Multiset α) = (g x : Multiset α)) :
    ((l.flatMap f : List α) : Multiset α) = ((l.flatMap g : List α) : Multiset α) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [h a (List.mem_cons_self), ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]

private theorem list_ofFn_eq_map {β : Type*} {n : ℕ} (g : Fin n → β) :
    List.ofFn g = (List.finRange n).map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem multiset_option_eq_global {α : Type*} {n T b : ℕ} (hT : 0 < T)
    {inS₁ inS₂ : α → Bool} {P₀ : Fin n → α} {A : Fin n → Option α} {wl wr : Fin T → ℕ}
    (hspec : ThreadExtractionSpec (b := b) inS₁ inS₂ P₀ A wl wr) :
    ((List.ofFn A).filterMap (fun o ↦ match o with
      | some x => if inS₁ x then some x else none | none => none) : Multiset α) =
      ((List.ofFn P₀).filter inS₁ : Multiset α) ∧
    ((List.ofFn A).filterMap (fun o ↦ match o with
      | some x => if inS₂ x then some x else none | none => none) : Multiset α) =
      ((List.ofFn P₀).filter inS₂ : Multiset α) := by
  have hperm := perm_finRange_blockCyclic n T b hT
  have haux : ∀ (p : α → Bool),
      (∀ t : Fin T,
        optionSliceMultiset A (blockCyclicIndices n T b t.val) p =
          (((threadIndexList n T b t.val).map P₀).filter p : Multiset α)) →
      ((List.ofFn A).filterMap (fun o ↦ match o with
        | some x => if p x then some x else none | none => none) : Multiset α) =
        ((List.ofFn P₀).filter p : Multiset α) := by
    intro p hp
    rw [list_ofFn_eq_map A, list_ofFn_eq_map P₀, List.filterMap_map]
    simp only [Function.comp_def]
    have h1 : (((List.finRange n).filterMap (fun i ↦ match A i with
          | some x => if p x then some x else none | none => none)) : Multiset α) =
        ((((List.finRange T).flatMap fun t ↦ threadIndexList n T b t.val).filterMap
          (fun i ↦ match A i with
            | some x => if p x then some x else none | none => none)) : Multiset α) :=
      Quot.sound (hperm.filterMap _)
    have h2 : (((List.finRange n).map P₀).filter p : Multiset α) =
        (((((List.finRange T).flatMap fun t ↦ threadIndexList n T b t.val).map
          P₀).filter p) : Multiset α) :=
      Quot.sound ((hperm.map P₀).filter p)
    rw [h1, h2, List.filterMap_flatMap, List.map_flatMap, List.filter_flatMap]
    refine filterMap_flatMap_multiset_congr (List.finRange T) _ _ fun t _ ↦ ?_
    have hpt := hp t
    unfold optionSliceMultiset at hpt
    rw [filter_mem_blockCyclicIndices_eq_threadIndexList] at hpt
    exact hpt
  exact ⟨haux inS₁ hspec.multiset_S₁, haux inS₂ hspec.multiset_S₂⟩

private theorem sliceList_filterMap_of_all_some {α : Type*} {n : ℕ} (A : Fin n → Option α)
    {lo hi : ℕ} (hhi : hi ≤ n) {p : α → Bool}
    (hall : ∀ i : Fin n, lo ≤ i.val → i.val < hi → ∃ x, A i = some x ∧ p x = true) :
    (sliceList A lo hi).filterMap (fun o ↦ match o with
      | some x => if p x then some x else none | none => none) =
      (sliceList A lo hi).filterMap id := by
  have hmem : ∀ o ∈ sliceList A lo hi, ∃ x, o = some x ∧ p x = true := by
    intro o ho
    rcases (mem_sliceList_iff hhi).mp ho with ⟨i, h1, h2, rfl⟩
    exact hall i h1 h2
  generalize sliceList A lo hi = l at hmem ⊢
  induction l with
  | nil => rfl
  | cons a as ih =>
    rcases hmem a List.mem_cons_self with ⟨x, rfl, hx⟩
    simp [hx, ih (fun o ho ↦ hmem o (List.mem_cons_of_mem _ ho))]

private theorem sliceList_filterMap_eq_nil_of_none {α : Type*} {n : ℕ} (A : Fin n → Option α)
    {lo hi : ℕ} (hhi : hi ≤ n) {p : α → Bool}
    (hnone : ∀ i : Fin n, lo ≤ i.val → i.val < hi → A i = none) :
    (sliceList A lo hi).filterMap (fun o ↦ match o with
      | some x => if p x then some x else none | none => none) = [] := by
  have hmem : ∀ o ∈ sliceList A lo hi, o = none := by
    intro o ho
    rcases (mem_sliceList_iff hhi).mp ho with ⟨i, h1, h2, rfl⟩
    exact hnone i h1 h2
  generalize sliceList A lo hi = l at hmem ⊢
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [hmem a List.mem_cons_self]
    simp [ih (fun o ho ↦ hmem o (List.mem_cons_of_mem _ ho))]

private theorem sliceList_filterMap_eq_nil_of_disj {α : Type*} {n : ℕ} (A : Fin n → Option α)
    {lo hi : ℕ} (hhi : hi ≤ n) {p q : α → Bool}
    (hdisj : ∀ x, ¬ (p x = true ∧ q x = true))
    (hall : ∀ i : Fin n, lo ≤ i.val → i.val < hi → ∃ x, A i = some x ∧ q x = true) :
    (sliceList A lo hi).filterMap (fun o ↦ match o with
      | some x => if p x then some x else none | none => none) = [] := by
  have hmem : ∀ o ∈ sliceList A lo hi, ∃ x, o = some x ∧ q x = true := by
    intro o ho
    rcases (mem_sliceList_iff hhi).mp ho with ⟨i, h1, h2, rfl⟩
    exact hall i h1 h2
  generalize sliceList A lo hi = l at hmem ⊢
  induction l with
  | nil => rfl
  | cons a as ih =>
    rcases hmem a List.mem_cons_self with ⟨x, rfl, hqx⟩
    have hpx : p x = false := by
      cases hp : p x
      · rfl
      · exfalso; exact hdisj x ⟨hp, hqx⟩
    simp [hpx, ih (fun o ho ↦ hmem o (List.mem_cons_of_mem _ ho))]

/-- End-to-end correctness of the parallel cleanup step (`main.tex:436-448`): given any parallel
step satisfying `ThreadExtractionSpec`, `parallelCleanup` touches ONLY indices inside
`[w_l^{\min}, w_l^{\max}) ∪ [w_r^{\min}, w_r^{\max})` and produces `(A', W_l, W_r)` such that:
1. `W_l ≤ W_r ≤ n`,
2. `A'[0, W_l)` consists entirely of `some x` with `inS₁ x = true`,
3. `A'[W_l, W_r)` consists entirely of `none` (undefined / `NaN`),
4. `A'[W_r, n)` consists entirely of `some x` with `inS₂ x = true`,
5. the multiset of `A'[0, W_l)` equals `S₁ = filter inS₁ P₀`, and
6. the multiset of `A'[W_r, n)` equals `S₂ = filter inS₂ P₀`. -/
theorem parallelCleanup_correct {α : Type*} {n T b : ℕ} (hT : 0 < T)
    {inS₁ inS₂ : α → Bool} (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    {P₀ : Fin n → α} {A : Fin n → Option α} {wl wr : Fin T → ℕ}
    (hspec : ThreadExtractionSpec (b := b) inS₁ inS₂ P₀ A wl wr) :
    let res := parallelCleanup inS₁ inS₂ A wl wr hT
    res.2.1 ≤ res.2.2 ∧
    res.2.2 ≤ n ∧
    (∀ i : Fin n,
      ¬ ((wlMin wl hT ≤ i.val ∧ i.val < wlMax wl hT) ∨
        (wrMin wr hT ≤ i.val ∧ i.val < wrMax wr hT)) → res.1 i = A i) ∧
    (∀ i : Fin n, i.val < res.2.1 → ∃ x, res.1 i = some x ∧ inS₁ x = true) ∧
    (∀ i : Fin n, res.2.1 ≤ i.val → i.val < res.2.2 → res.1 i = none) ∧
    (∀ i : Fin n, res.2.2 ≤ i.val → ∃ x, res.1 i = some x ∧ inS₂ x = true) ∧
    ((sliceList res.1 0 res.2.1).filterMap id : Multiset α) =
      ((List.ofFn P₀).filter inS₁ : Multiset α) ∧
    ((sliceList res.1 res.2.2 n).filterMap id : Multiset α) =
      ((List.ofFn P₀).filter inS₂ : Multiset α) := by
  have ⟨hab, hac, hbd, hcd, hdn⟩ := pointer_extrema_bounds wl wr hT hspec.wl_le_wr hspec.wr_le_n
  have ⟨hpre, hsuf, hmid_none, hS₁_loc, hS₂_loc⟩ := parallel_key_observation hT hdisj hspec
  have hvalid_all : ∀ i : Fin n, ∀ x, A i = some x → inS₁ x = true ∨ inS₂ x = true := by
    intro i x hAi
    let t : Fin T := ⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩
    have ht : i ∈ blockCyclicIndices n T b t.val := by unfold blockCyclicIndices; simp [t]
    by_cases h1 : i.val < wl t
    · rcases hspec.left_mem t i ht h1 with ⟨y, hAy, hy1⟩
      rw [hAi] at hAy; cases Option.some.inj hAy; exact Or.inl hy1
    · by_cases h2 : i.val < wr t
      · have := hspec.mid_none t i ht (Nat.le_of_not_lt h1) h2
        rw [hAi] at this; cases this
      · rcases hspec.right_mem t i ht (Nat.le_of_not_lt h2) with ⟨y, hAy, hy2⟩
        rw [hAi] at hAy; cases Option.some.inj hAy; exact Or.inr hy2
  have hglobal := multiset_option_eq_global hT hspec
  have hfinish : ∀ (A' : Fin n → Option α) (Wl Wr : ℕ),
      Wl ≤ Wr → Wr ≤ n →
      (List.ofFn A').Perm (List.ofFn A) →
      (∀ i : Fin n, i.val < Wl → ∃ x, A' i = some x ∧ inS₁ x = true) →
      (∀ i : Fin n, Wl ≤ i.val → i.val < Wr → A' i = none) →
      (∀ i : Fin n, Wr ≤ i.val → ∃ x, A' i = some x ∧ inS₂ x = true) →
      ((sliceList A' 0 Wl).filterMap id : Multiset α) =
        ((List.ofFn P₀).filter inS₁ : Multiset α) ∧
      ((sliceList A' Wr n).filterMap id : Multiset α) =
        ((List.ofFn P₀).filter inS₂ : Multiset α) := by
    intro A' Wl Wr hlr hrn hperm hL hM hR
    have hsplit : List.ofFn A' =
        sliceList A' 0 Wl ++ sliceList A' Wl Wr ++ sliceList A' Wr n := by
      rw [sliceList_append A' 0 Wl Wr (Nat.zero_le _) hlr hrn,
        sliceList_append A' 0 Wr n (Nat.zero_le _) hrn le_rfl, sliceList_full]
    constructor
    · have h1 : ((List.ofFn A').filterMap (fun o ↦ match o with
          | some x => if inS₁ x then some x else none | none => none) : Multiset α) =
          ((List.ofFn P₀).filter inS₁ : Multiset α) :=
        (Quot.sound (hperm.filterMap _)).trans hglobal.1
      rw [← h1, hsplit, List.filterMap_append, List.filterMap_append,
        sliceList_filterMap_of_all_some A' (hlr.trans hrn) (fun i _ hlt ↦ hL i hlt),
        sliceList_filterMap_eq_nil_of_none A' hrn hM,
        sliceList_filterMap_eq_nil_of_disj A' le_rfl hdisj (fun i hge _ ↦ hR i hge),
        List.append_nil, List.append_nil]
    · have h2 : ((List.ofFn A').filterMap (fun o ↦ match o with
          | some x => if inS₂ x then some x else none | none => none) : Multiset α) =
          ((List.ofFn P₀).filter inS₂ : Multiset α) :=
        (Quot.sound (hperm.filterMap _)).trans hglobal.2
      rw [← h2, hsplit, List.filterMap_append, List.filterMap_append,
        sliceList_filterMap_eq_nil_of_disj A' (hlr.trans hrn) (fun x ⟨h2, h1⟩ ↦ hdisj x ⟨h1, h2⟩)
          (fun i _ hlt ↦ hL i hlt),
        sliceList_filterMap_eq_nil_of_none A' hrn hM,
        sliceList_filterMap_of_all_some A' le_rfl (fun i hge _ ↦ hR i hge),
        List.nil_append, List.nil_append]
  unfold parallelCleanup
  set a := wlMin wl hT
  set b' := wlMax wl hT
  set c := wrMin wr hT
  set d := wrMax wr hT
  by_cases hbc : b' ≤ c
  · simp only [hbc, ↓reduceIte]
    have hL := dnfRange_correct (inS₁ := inS₁) (inS₂ := inS₂) A hab (hbd.trans hdn)
      (fun i _ _ x hx ↦ hvalid_all i x hx)
    rcases hL with ⟨ha_l1, hl1_r1, hr1_b, houtL, hpermL, hL_left, hL_mid, hL_right⟩
    set resL := dnfRange inS₁ inS₂ A a b'
    have hL_no_S₂ : resL.2.2 = b' := by
      by_contra hne
      have hlt : resL.2.2 < b' := lt_of_le_of_ne hr1_b hne
      have hmem : resL.1 ⟨resL.2.2, by omega⟩ ∈ sliceList resL.1 a b' :=
        (mem_sliceList_iff (hbd.trans hdn)).mpr ⟨⟨resL.2.2, by omega⟩, by dsimp; omega, hlt, rfl⟩
      rcases hL_right ⟨resL.2.2, by omega⟩ le_rfl hlt with ⟨x, hx, hx2⟩
      rw [hx] at hmem
      have hmemA : some x ∈ sliceList A a b' := hpermL.mem_iff.mp hmem
      rcases (mem_sliceList_iff (hbd.trans hdn)).mp hmemA with ⟨j, _, hjb, hjx⟩
      rcases hS₂_loc j x hjx hx2 with hge | ⟨hge, _⟩ <;> omega
    have hR := dnfRange_correct (inS₁ := inS₁) (inS₂ := inS₂) resL.1 hcd hdn
      (fun i hlo hhi x hx ↦ by
        rw [houtL i (Or.inr (by omega))] at hx
        exact hvalid_all i x hx)
    rcases hR with ⟨hc_l2, hl2_r2, hr2_d, houtR, hpermR, hR_left, hR_mid, hR_right⟩
    set resR := dnfRange inS₁ inS₂ resL.1 c d
    have hR_no_S₁ : resR.2.1 = c := by
      by_contra hne
      have hlt : c < resR.2.1 := lt_of_le_of_ne hc_l2 (Ne.symm hne)
      have hmem : resR.1 ⟨c, by omega⟩ ∈ sliceList resR.1 c d :=
        (mem_sliceList_iff hdn).mpr ⟨⟨c, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
      rcases hR_left ⟨c, by omega⟩ le_rfl hlt with ⟨x, hx, hx1⟩
      rw [hx] at hmem
      have hmemL : some x ∈ sliceList resL.1 c d := hpermR.mem_iff.mp hmem
      rcases (mem_sliceList_iff hdn).mp hmemL with ⟨j, hjc, _, hjx⟩
      rw [houtL j (Or.inr (by omega))] at hjx
      rcases hS₁_loc j x hjx hx1 with hlt' | ⟨_, hlt'⟩ <;> omega
    have hWl_le_Wr : resL.2.1 ≤ resR.2.2 := by omega
    have hWr_le_n : resR.2.2 ≤ n := hr2_d.trans hdn
    have hout : ∀ i : Fin n,
        ¬ ((a ≤ i.val ∧ i.val < b') ∨ (c ≤ i.val ∧ i.val < d)) → resR.1 i = A i := by
      intro i hnot
      have hnotL : i.val < a ∨ b' ≤ i.val := by omega
      have hnotR : i.val < c ∨ d ≤ i.val := by omega
      rw [houtR i hnotR, houtL i hnotL]
    have hLeft : ∀ i : Fin n, i.val < resL.2.1 → ∃ x, resR.1 i = some x ∧ inS₁ x = true := by
      intro i hi
      rw [houtR i (Or.inl (by omega))]
      by_cases hia : i.val < a
      · rw [houtL i (Or.inl hia)]; exact hpre i hia
      · exact hL_left i (Nat.le_of_not_lt hia) hi
    have hMid : ∀ i : Fin n, resL.2.1 ≤ i.val → i.val < resR.2.2 → resR.1 i = none := by
      intro i hlo hhi
      by_cases hib : i.val < b'
      · rw [houtR i (Or.inl (by omega))]
        exact hL_mid i hlo (hL_no_S₂.symm ▸ hib)
      · by_cases hic : i.val < c
        · rw [houtR i (Or.inl hic), houtL i (Or.inr (Nat.le_of_not_lt hib))]
          exact hmid_none i (Nat.le_of_not_lt hib) hic
        · exact hR_mid i (hR_no_S₁.symm ▸ Nat.le_of_not_lt hic) hhi
    have hRight : ∀ i : Fin n, resR.2.2 ≤ i.val → ∃ x, resR.1 i = some x ∧ inS₂ x = true := by
      intro i hi
      by_cases hid : i.val < d
      · exact hR_right i hi hid
      · rw [houtR i (Or.inr (Nat.le_of_not_lt hid)), houtL i (Or.inr (by omega))]
        exact hsuf i (Nat.le_of_not_lt hid)
    have hperm_full : (List.ofFn resR.1).Perm (List.ofFn A) :=
      (perm_full_of_perm_range hcd hdn houtR hpermR).trans
        (perm_full_of_perm_range hab (hbd.trans hdn) houtL hpermL)
    have ⟨hms1, hms2⟩ := hfinish resR.1 resL.2.1 resR.2.2 hWl_le_Wr hWr_le_n hperm_full
      hLeft hMid hRight
    exact ⟨hWl_le_Wr, hWr_le_n, hout, hLeft, hMid, hRight, hms1, hms2⟩
  · simp only [hbc, ↓reduceIte]
    have had : a ≤ d := hab.trans hbd
    have hD := dnfRange_correct (inS₁ := inS₁) (inS₂ := inS₂) A had hdn
      (fun i _ _ x hx ↦ hvalid_all i x hx)
    rcases hD with ⟨ha_l, hl_r, hr_d, houtD, hpermD, hD_left, hD_mid, hD_right⟩
    set res := dnfRange inS₁ inS₂ A a d
    have hWl_le_Wr : res.2.1 ≤ res.2.2 := hl_r
    have hWr_le_n : res.2.2 ≤ n := hr_d.trans hdn
    have hout : ∀ i : Fin n,
        ¬ ((a ≤ i.val ∧ i.val < b') ∨ (c ≤ i.val ∧ i.val < d)) → res.1 i = A i := by
      intro i hnot
      exact houtD i (by omega)
    have hLeft : ∀ i : Fin n, i.val < res.2.1 → ∃ x, res.1 i = some x ∧ inS₁ x = true := by
      intro i hi
      by_cases hia : i.val < a
      · rw [houtD i (Or.inl hia)]; exact hpre i hia
      · exact hD_left i (Nat.le_of_not_lt hia) hi
    have hRight : ∀ i : Fin n, res.2.2 ≤ i.val → ∃ x, res.1 i = some x ∧ inS₂ x = true := by
      intro i hi
      by_cases hid : i.val < d
      · exact hD_right i hi hid
      · rw [houtD i (Or.inr (Nat.le_of_not_lt hid))]; exact hsuf i (Nat.le_of_not_lt hid)
    have hperm_full : (List.ofFn res.1).Perm (List.ofFn A) :=
      perm_full_of_perm_range had hdn houtD hpermD
    have ⟨hms1, hms2⟩ := hfinish res.1 res.2.1 res.2.2 hWl_le_Wr hWr_le_n hperm_full
      hLeft hD_mid hRight
    exact ⟨hWl_le_Wr, hWr_le_n, hout, hLeft, hD_mid, hRight, hms1, hms2⟩

/-! ### Instantiating the Parallel Step with Algorithm 2 (`subsetExtract`) -/

/-- Gather the local subarray `P^(t)` owned by thread `t`. -/
def gatherThread {α : Type*} {n T b : ℕ} (P₀ : Fin n → α) (t : Fin T) :
    Fin (threadIndexList n T b t.val).length → α :=
  fun k ↦ P₀ (threadIndexList n T b t.val)[k.val]

/-- Concrete parallel extraction step executing Algorithm 2 (`subsetExtract`) independently on each
thread's block-cyclic slice `P^(t)` and marking discarded middle slots as `none` (`NaN`,
`main.tex:367-369, 446-447`). -/
def parallelStepWithSubsetExtract {α : Type*} {n T b d : ℕ} (hT : 0 < T)
    (inS₁ inS₂ : α → Bool) (P₀ : Fin n → α)
    (hsize : ∀ t : Fin T, 2 * d ≤ (threadIndexList n T b t.val).length) :
    (Fin n → Option α) × (Fin T → ℕ) × (Fin T → ℕ) :=
  let perThread : ∀ t : Fin T, (Fin (threadIndexList n T b t.val).length → α) × ℕ × ℕ :=
    fun t ↦ subsetExtract inS₁ inS₂ (gatherThread (T := T) (b := b) P₀ t) d (hsize t)
  let wl : Fin T → ℕ := fun t ↦
    let lwl := (perThread t).2.1
    if h : lwl < (threadIndexList n T b t.val).length then
      ((threadIndexList n T b t.val)[lwl]'h).val
    else n
  let wr : Fin T → ℕ := fun t ↦
    let lwr := (perThread t).2.2
    if h : lwr < (threadIndexList n T b t.val).length then
      ((threadIndexList n T b t.val)[lwr]'h).val
    else n
  let A : Fin n → Option α := fun i ↦
    let t : Fin T := ⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩
    let L := threadIndexList n T b t.val
    let k := L.idxOf i
    if hk : k < L.length then
      let res := perThread t
      if k < res.2.1 ∨ res.2.2 ≤ k then some (res.1 ⟨k, hk⟩) else none
    else none
  (A, wl, wr)

private theorem threadIndexList_strictMono (n T b t : ℕ) {k₁ k₂ : ℕ}
    (h1 : k₁ < (threadIndexList n T b t).length)
    (h2 : k₂ < (threadIndexList n T b t).length) (hlt : k₁ < k₂) :
    ((threadIndexList n T b t)[k₁]'h1).val < ((threadIndexList n T b t)[k₂]'h2).val := by
  have hp_fin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [Fin.lt_def] using hij
  have hp : (threadIndexList n T b t).Pairwise (· < ·) := by
    unfold threadIndexList
    exact hp_fin.filter _
  exact List.pairwise_iff_getElem.mp hp k₁ k₂ h1 h2 hlt

/-- Running Algorithm 2 (`subsetExtract`) independently on each thread's block-cyclic slice
satisfies `ThreadExtractionSpec` (`main.tex:367-369`). -/
theorem parallelStepWithSubsetExtract_spec {α : Type*} {n T b d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {inS₁ inS₂ : α → Bool} (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (P₀ : Fin n → α)
    (hsize : ∀ t : Fin T, 2 * d ≤ (threadIndexList n T b t.val).length)
    (hdvd : ∀ t : Fin T, d ∣ (threadIndexList n T b t.val).length) :
    let res := parallelStepWithSubsetExtract (b := b) (d := d) hT inS₁ inS₂ P₀ hsize
    ThreadExtractionSpec (b := b) inS₁ inS₂ P₀ res.1 res.2.1 res.2.2 := by
  set res := parallelStepWithSubsetExtract (b := b) (d := d) hT inS₁ inS₂ P₀ hsize
  set perThread : ∀ t : Fin T, (Fin (threadIndexList n T b t.val).length → α) × ℕ × ℕ :=
    fun t ↦ subsetExtract inS₁ inS₂ (gatherThread (T := T) (b := b) P₀ t) d (hsize t)
  have hsub_ok : ∀ t : Fin T,
      let r := perThread t
      let m := (threadIndexList n T b t.val).length
      r.2.1 ≤ r.2.2 ∧ r.2.2 ≤ m ∧
      (∀ k : Fin m, k.val < r.2.1 → inS₁ (r.1 k) = true) ∧
      (∀ k : Fin m, r.2.2 ≤ k.val → inS₂ (r.1 k) = true) ∧
      (sliceList r.1 0 r.2.1 : Multiset α) =
        ((List.ofFn (gatherThread (T := T) (b := b) P₀ t)).filter inS₁ : Multiset α) ∧
      (sliceList r.1 r.2.2 m : Multiset α) =
        ((List.ofFn (gatherThread (T := T) (b := b) P₀ t)).filter inS₂ : Multiset α) :=
    fun t ↦ subsetExtract_correct hdisj (gatherThread (T := T) (b := b) P₀ t) d hd
      (hsize t) (hdvd t)
  have hown_t : ∀ (t : Fin T) (i : Fin n), i ∈ blockCyclicIndices n T b t.val →
      (⟨blockCyclicThread T b i.val, Nat.mod_lt _ hT⟩ : Fin T) = t := by
    intro t i hi
    unfold blockCyclicIndices at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Fin.ext hi
  have hidx_get : ∀ (t : Fin T) (k : ℕ) (hk : k < (threadIndexList n T b t.val).length),
      let L := threadIndexList n T b t.val
      let i := L[k]'hk
      i ∈ blockCyclicIndices n T b t.val ∧ L.idxOf i = k := by
    intro t k hk
    have hnd : (threadIndexList n T b t.val).Nodup := (List.nodup_finRange n).filter _
    have hmem : (threadIndexList n T b t.val)[k]'hk ∈ blockCyclicIndices n T b t.val :=
      mem_threadIndexList_iff.mp (List.getElem_mem hk)
    exact ⟨hmem, List.Nodup.idxOf_getElem hnd k hk⟩
  have hA_at : ∀ (t : Fin T) (k : ℕ) (hk : k < (threadIndexList n T b t.val).length),
      res.1 ((threadIndexList n T b t.val)[k]'hk) =
        if k < (perThread t).2.1 ∨ (perThread t).2.2 ≤ k then
          some ((perThread t).1 ⟨k, hk⟩)
        else none := by
    intro t k hk
    have ⟨hmem, hidx⟩ := hidx_get t k hk
    have ht_eq := hown_t t _ hmem
    have haux : ∀ (t' : Fin T), t' = t →
        (let L := threadIndexList n T b t'.val
         let idx := L.idxOf ((threadIndexList n T b t.val)[k]'hk)
         if h : idx < L.length then
           if idx < (perThread t').2.1 ∨ (perThread t').2.2 ≤ idx then
             some ((perThread t').1 ⟨idx, h⟩)
           else none
         else none) =
        if k < (perThread t).2.1 ∨ (perThread t).2.2 ≤ k then
          some ((perThread t).1 ⟨k, hk⟩)
        else none := by
      rintro t' rfl
      simp only [hidx, hk, ↓reduceDIte]
    exact haux ⟨blockCyclicThread T b ((threadIndexList n T b t.val)[k]'hk).val,
      Nat.mod_lt _ hT⟩ ht_eq
  have hlt_wl_iff : ∀ (t : Fin T) (k : ℕ) (hk : k < (threadIndexList n T b t.val).length),
      ((threadIndexList n T b t.val)[k]'hk).val < res.2.1 t ↔ k < (perThread t).2.1 := by
    intro t k hk
    change ((threadIndexList n T b t.val)[k]'hk).val <
      (if h : (perThread t).2.1 < (threadIndexList n T b t.val).length then
        ((threadIndexList n T b t.val)[(perThread t).2.1]'h).val else n) ↔ _
    split_ifs with hlt
    · constructor
      · intro h
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
        · exact lt_irrefl _ h
        · exact lt_asymm h (threadIndexList_strictMono n T b t.val hlt hk hgt)
      · intro h
        exact threadIndexList_strictMono n T b t.val hk hlt h
    · have : (perThread t).2.1 = (threadIndexList n T b t.val).length := by
        have ⟨h1, h2, _⟩ := hsub_ok t; omega
      simp [this, hk]
  have hge_wr_iff : ∀ (t : Fin T) (k : ℕ) (hk : k < (threadIndexList n T b t.val).length),
      res.2.2 t ≤ ((threadIndexList n T b t.val)[k]'hk).val ↔ (perThread t).2.2 ≤ k := by
    intro t k hk
    change (if h : (perThread t).2.2 < (threadIndexList n T b t.val).length then
        ((threadIndexList n T b t.val)[(perThread t).2.2]'h).val else n) ≤
      ((threadIndexList n T b t.val)[k]'hk).val ↔ _
    split_ifs with hlt
    · constructor
      · intro h
        by_contra hlt'
        have := threadIndexList_strictMono n T b t.val hk hlt (Nat.lt_of_not_le hlt')
        omega
      · intro h
        rcases eq_or_lt_of_le h with rfl | hgt
        · exact le_rfl
        · exact (threadIndexList_strictMono n T b t.val hlt hk hgt).le
    · have : (perThread t).2.2 = (threadIndexList n T b t.val).length := by
        have ⟨_, h2, _⟩ := hsub_ok t; omega
      have hfin := ((threadIndexList n T b t.val)[k]'hk).isLt
      constructor <;> intro h <;> omega
  have hgather_list : ∀ t : Fin T,
      List.ofFn (gatherThread (T := T) (b := b) P₀ t) =
        (threadIndexList n T b t.val).map P₀ := by
    intro t
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [gatherThread]
  have hB_slice : ∀ (t : Fin T),
      let L := threadIndexList n T b t.val
      let r := perThread t
      let B : Fin L.length → Option α := fun k ↦ res.1 (L[k.val])
      (sliceList B 0 r.2.1).filterMap id = sliceList r.1 0 r.2.1 ∧
      (sliceList B r.2.2 L.length).filterMap id = sliceList r.1 r.2.2 L.length := by
    intro t
    set L := threadIndexList n T b t.val
    set r := perThread t
    set B : Fin L.length → Option α := fun k ↦ res.1 (L[k.val])
    have ⟨hlr, hrm, _⟩ := hsub_ok t
    have hL_eq : sliceList B 0 r.2.1 = (sliceList r.1 0 r.2.1).map some := by
      apply List.ext_getElem
      · rw [sliceList_length B (hlr.trans hrm), List.length_map,
          sliceList_length r.1 (hlr.trans hrm)]
      · intro i h1 h2
        have h1' : i < r.2.1 - 0 := by rwa [sliceList_length B (hlr.trans hrm)] at h1
        have hlt : i < (perThread t).2.1 := by omega
        have hiL : i < L.length := lt_of_lt_of_le hlt (hlr.trans hrm)
        rw [sliceList_getElem B (hlr.trans hrm) i h1, List.getElem_map,
          sliceList_getElem r.1 (hlr.trans hrm) i (by rw [List.length_map] at h2; exact h2)]
        change res.1 (L[0 + i]'(by omega)) = some (r.1 ⟨0 + i, by omega⟩)
        simp only [Nat.zero_add]
        rw [hA_at t i hiL]
        simp only [hlt, true_or, ↓reduceIte]
        rfl
    have hR_eq : sliceList B r.2.2 L.length = (sliceList r.1 r.2.2 L.length).map some := by
      apply List.ext_getElem
      · rw [sliceList_length B le_rfl, List.length_map, sliceList_length r.1 le_rfl]
      · intro i h1 h2
        have h1' : i < L.length - r.2.2 := by rwa [sliceList_length B le_rfl] at h1
        have hiL : r.2.2 + i < L.length := by omega
        rw [sliceList_getElem B le_rfl i h1, List.getElem_map,
          sliceList_getElem r.1 le_rfl i (by rw [List.length_map] at h2; exact h2)]
        change res.1 (L[r.2.2 + i]'hiL) = some (r.1 ⟨r.2.2 + i, hiL⟩)
        rw [hA_at t (r.2.2 + i) hiL]
        have hge : (perThread t).2.2 ≤ r.2.2 + i := Nat.le_add_right _ _
        simp only [hge, or_true, ↓reduceIte]
        rfl
    constructor
    · rw [hL_eq, List.filterMap_map]; simp
    · rw [hR_eq, List.filterMap_map]; simp [L]
  have hmem_idx : ∀ (t : Fin T) (i : Fin n), i ∈ blockCyclicIndices n T b t.val →
      ∃ (k : ℕ) (hk : k < (threadIndexList n T b t.val).length),
        (threadIndexList n T b t.val)[k]'hk = i := by
    intro t i hi
    exact List.mem_iff_getElem.mp (mem_threadIndexList_iff.mpr hi)
  refine
    { wl_le_wr := fun t ↦ ?_
      wr_le_n := fun t ↦ ?_
      left_mem := fun t i hi hlt ↦ ?_
      mid_none := fun t i hi hlo hhi ↦ ?_
      right_mem := fun t i hi hge ↦ ?_
      multiset_S₁ := fun t ↦ ?_
      multiset_S₂ := fun t ↦ ?_ }
  · have ⟨hlr, hrm, _⟩ := hsub_ok t
    change (if h : (perThread t).2.1 < (threadIndexList n T b t.val).length then
        ((threadIndexList n T b t.val)[(perThread t).2.1]'h).val else n) ≤
      (if h : (perThread t).2.2 < (threadIndexList n T b t.val).length then
        ((threadIndexList n T b t.val)[(perThread t).2.2]'h).val else n)
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le hlr with heq | hlt'
      · simp [heq]
      · exact (threadIndexList_strictMono n T b t.val h1 h2 hlt').le
    · exact ((threadIndexList n T b t.val)[(perThread t).2.1]'h1).isLt.le
    · omega
    · exact le_rfl
  · change (if h : (perThread t).2.2 < (threadIndexList n T b t.val).length then
        ((threadIndexList n T b t.val)[(perThread t).2.2]'h).val else n) ≤ n
    split_ifs with h2
    · exact ((threadIndexList n T b t.val)[(perThread t).2.2]'h2).isLt.le
    · exact le_rfl
  · rcases hmem_idx t i hi with ⟨k, hk, rfl⟩
    have hk_lt : k < (perThread t).2.1 := (hlt_wl_iff t k hk).mp hlt
    have ⟨_, _, hL_ok, _⟩ := hsub_ok t
    refine ⟨(perThread t).1 ⟨k, hk⟩, ?_, hL_ok ⟨k, hk⟩ hk_lt⟩
    rw [hA_at t k hk]
    simp only [hk_lt, true_or, ↓reduceIte]
  · rcases hmem_idx t i hi with ⟨k, hk, rfl⟩
    have hk_ge : (perThread t).2.1 ≤ k := Nat.le_of_not_lt fun h ↦
      Nat.not_lt.mpr hlo ((hlt_wl_iff t k hk).mpr h)
    have hk_lt : k < (perThread t).2.2 := Nat.lt_of_not_le fun h ↦
      Nat.not_le.mpr hhi ((hge_wr_iff t k hk).mpr h)
    rw [hA_at t k hk]
    have hnot : ¬ (k < (perThread t).2.1 ∨ (perThread t).2.2 ≤ k) := by omega
    simp [hnot]
  · rcases hmem_idx t i hi with ⟨k, hk, rfl⟩
    have hk_ge : (perThread t).2.2 ≤ k := (hge_wr_iff t k hk).mp hge
    have ⟨_, _, _, hR_ok, _⟩ := hsub_ok t
    refine ⟨(perThread t).1 ⟨k, hk⟩, ?_, hR_ok ⟨k, hk⟩ hk_ge⟩
    rw [hA_at t k hk]
    simp only [hk_ge, or_true, ↓reduceIte]
  · set L := threadIndexList n T b t.val
    set r := perThread t
    set B : Fin L.length → Option α := fun k ↦ res.1 (L[k.val])
    have ⟨hlr, hrm, hL_ok, hR_ok, hms₁, _⟩ := hsub_ok t
    have hB_list : L.map res.1 = List.ofFn B := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [B]
    have hsplit : List.ofFn B =
        sliceList B 0 r.2.1 ++ sliceList B r.2.1 r.2.2 ++ sliceList B r.2.2 L.length := by
      rw [sliceList_append B 0 r.2.1 r.2.2 (Nat.zero_le _) hlr hrm,
        sliceList_append B 0 r.2.2 L.length (Nat.zero_le _) hrm le_rfl, sliceList_full]
    unfold optionSliceMultiset
    rw [filter_mem_blockCyclicIndices_eq_threadIndexList]
    have hfm : L.filterMap (fun i ↦ match res.1 i with
          | some x => if inS₁ x then some x else none | none => none) =
        (L.map res.1).filterMap (fun o ↦ match o with
          | some x => if inS₁ x then some x else none | none => none) := by
      rw [List.filterMap_map]; rfl
    change (L.filterMap (fun i ↦ match res.1 i with
      | some x => if inS₁ x then some x else none | none => none) : Multiset α) = _
    rw [hfm, hB_list, hsplit, List.filterMap_append, List.filterMap_append]
    rw [sliceList_filterMap_of_all_some B (hlr.trans hrm) (fun k _ hklt ↦ by
        refine ⟨r.1 k, ?_, hL_ok k hklt⟩
        change res.1 (L[k.val]) = _
        rw [hA_at t k.val k.isLt]
        have hklt' : k.val < (perThread t).2.1 := hklt
        simp only [hklt', true_or, ↓reduceIte]
        rfl),
      sliceList_filterMap_eq_nil_of_none B hrm (fun k hlo hhi ↦ by
        change res.1 (L[k.val]) = none
        rw [hA_at t k.val k.isLt]
        have hlo' : (perThread t).2.1 ≤ k.val := hlo
        have hhi' : k.val < (perThread t).2.2 := hhi
        have hnot : ¬ (k.val < (perThread t).2.1 ∨ (perThread t).2.2 ≤ k.val) := by omega
        simp only [hnot, ↓reduceIte]),
      sliceList_filterMap_eq_nil_of_disj B le_rfl hdisj (fun k hkge _ ↦ by
        refine ⟨r.1 k, ?_, hR_ok k hkge⟩
        change res.1 (L[k.val]) = _
        rw [hA_at t k.val k.isLt]
        have hkge' : (perThread t).2.2 ≤ k.val := hkge
        simp only [hkge', or_true, ↓reduceIte]
        rfl),
      List.append_nil, List.append_nil, (hB_slice t).1, hms₁, hgather_list t]
  · set L := threadIndexList n T b t.val
    set r := perThread t
    set B : Fin L.length → Option α := fun k ↦ res.1 (L[k.val])
    have ⟨hlr, hrm, hL_ok, hR_ok, _, hms₂⟩ := hsub_ok t
    have hB_list : L.map res.1 = List.ofFn B := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [B]
    have hsplit : List.ofFn B =
        sliceList B 0 r.2.1 ++ sliceList B r.2.1 r.2.2 ++ sliceList B r.2.2 L.length := by
      rw [sliceList_append B 0 r.2.1 r.2.2 (Nat.zero_le _) hlr hrm,
        sliceList_append B 0 r.2.2 L.length (Nat.zero_le _) hrm le_rfl, sliceList_full]
    unfold optionSliceMultiset
    rw [filter_mem_blockCyclicIndices_eq_threadIndexList]
    have hfm : L.filterMap (fun i ↦ match res.1 i with
          | some x => if inS₂ x then some x else none | none => none) =
        (L.map res.1).filterMap (fun o ↦ match o with
          | some x => if inS₂ x then some x else none | none => none) := by
      rw [List.filterMap_map]; rfl
    change (L.filterMap (fun i ↦ match res.1 i with
      | some x => if inS₂ x then some x else none | none => none) : Multiset α) = _
    rw [hfm, hB_list, hsplit, List.filterMap_append, List.filterMap_append]
    rw [sliceList_filterMap_eq_nil_of_disj B (hlr.trans hrm)
        (fun x ⟨h2, h1⟩ ↦ hdisj x ⟨h1, h2⟩) (fun k _ hklt ↦ by
        refine ⟨r.1 k, ?_, hL_ok k hklt⟩
        change res.1 (L[k.val]) = _
        rw [hA_at t k.val k.isLt]
        have hklt' : k.val < (perThread t).2.1 := hklt
        simp only [hklt', true_or, ↓reduceIte]
        rfl),
      sliceList_filterMap_eq_nil_of_none B hrm (fun k hlo hhi ↦ by
        change res.1 (L[k.val]) = none
        rw [hA_at t k.val k.isLt]
        have hlo' : (perThread t).2.1 ≤ k.val := hlo
        have hhi' : k.val < (perThread t).2.2 := hhi
        have hnot : ¬ (k.val < (perThread t).2.1 ∨ (perThread t).2.2 ≤ k.val) := by omega
        simp only [hnot, ↓reduceIte]),
      sliceList_filterMap_of_all_some B le_rfl (fun k hkge _ ↦ by
        refine ⟨r.1 k, ?_, hR_ok k hkge⟩
        change res.1 (L[k.val]) = _
        rw [hA_at t k.val k.isLt]
        have hkge' : (perThread t).2.2 ≤ k.val := hkge
        simp only [hkge', or_true, ↓reduceIte]
        rfl),
      List.nil_append, List.nil_append, (hB_slice t).2, hms₂, hgather_list t]

/-- Full parallel extraction pipeline combining per-thread Algorithm 2 (`subsetExtract`) on a
block-cyclic distribution with the Dutch National Flag cleanup step (`main.tex:348-448`). -/
def parallelExtract {α : Type*} {n T b d : ℕ} (hT : 0 < T)
    (inS₁ inS₂ : α → Bool) (P₀ : Fin n → α)
    (hsize : ∀ t : Fin T, 2 * d ≤ (threadIndexList n T b t.val).length) :
    (Fin n → Option α) × ℕ × ℕ :=
  let step := parallelStepWithSubsetExtract (b := b) (d := d) hT inS₁ inS₂ P₀ hsize
  parallelCleanup inS₁ inS₂ step.1 step.2.1 step.2.2 hT

/-- End-to-end correctness of full parallel VQhull subset extraction (`Section 3.2`,
`main.tex:348-448`): composing block-cyclic per-thread Algorithm 2 with DNF cleanup yields a
globally partitioned array with exact `S₁` and `S₂` multisets. -/
theorem parallelExtract_end_to_end {α : Type*} {n T b d : ℕ} (hT : 0 < T) (hd : 0 < d)
    {inS₁ inS₂ : α → Bool} (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (P₀ : Fin n → α)
    (hsize : ∀ t : Fin T, 2 * d ≤ (threadIndexList n T b t.val).length)
    (hdvd : ∀ t : Fin T, d ∣ (threadIndexList n T b t.val).length) :
    let res := parallelExtract (b := b) (d := d) hT inS₁ inS₂ P₀ hsize
    res.2.1 ≤ res.2.2 ∧
    res.2.2 ≤ n ∧
    (∀ i : Fin n, i.val < res.2.1 → ∃ x, res.1 i = some x ∧ inS₁ x = true) ∧
    (∀ i : Fin n, res.2.1 ≤ i.val → i.val < res.2.2 → res.1 i = none) ∧
    (∀ i : Fin n, res.2.2 ≤ i.val → ∃ x, res.1 i = some x ∧ inS₂ x = true) ∧
    ((sliceList res.1 0 res.2.1).filterMap id : Multiset α) =
      ((List.ofFn P₀).filter inS₁ : Multiset α) ∧
    ((sliceList res.1 res.2.2 n).filterMap id : Multiset α) =
      ((List.ofFn P₀).filter inS₂ : Multiset α) := by
  have hspec := parallelStepWithSubsetExtract_spec (b := b) (d := d) hT hd hdisj P₀ hsize hdvd
  have hc := parallelCleanup_correct hT hdisj hspec
  exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2⟩

private theorem list_eq_replicate_of_multiset_eq {α : Type*} {l : List α} {a : α} {k : ℕ}
    (h : (l : Multiset α) = (List.replicate k a : Multiset α)) :
    l = List.replicate k a := by
  have hlen : l.length = k := by
    have := congrArg Multiset.card h
    simpa using this
  have hmem : ∀ x ∈ l, x = a := by
    intro x hx
    have : x ∈ (List.replicate k a : Multiset α) := h ▸ (Multiset.mem_coe.mpr hx)
    exact List.eq_of_mem_replicate (Multiset.mem_coe.mp this)
  exact List.eq_replicate_iff.mpr ⟨hlen, hmem⟩

private theorem filterMap_id_length_of_all_some {α : Type*} {n : ℕ} {A : Fin n → Option α}
    {lo hi : ℕ} (hhi : hi ≤ n)
    (hall : ∀ i : Fin n, lo ≤ i.val → i.val < hi → ∃ x, A i = some x) :
    ((sliceList A lo hi).filterMap id).length = hi - lo := by
  have hmem : ∀ o ∈ sliceList A lo hi, ∃ x, o = some x := by
    intro o ho
    rcases (mem_sliceList_iff hhi).mp ho with ⟨i, h1, h2, rfl⟩
    exact hall i h1 h2
  have hlen : ∀ (l : List (Option α)), (∀ o ∈ l, ∃ x, o = some x) →
      (l.filterMap id).length = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      rcases h a List.mem_cons_self with ⟨x, rfl⟩
      simp only [List.filterMap_cons, List.length_cons]
      exact congrArg (· + 1) (ih (fun o ho ↦ h o (List.mem_cons_of_mem _ ho)))
  rw [hlen _ hmem, sliceList_length A hhi]

/-- Non-degenerate multi-thread witness of `parallelExtract_end_to_end` with `T = 2` threads,
block size `b = 2`, vector width `d = 2`, and `n = 8` elements spanning `S₁`, `S₂`, and
discarded entries. -/
theorem parallelExtract_nonvacuity_witness :
    let P₀ : Fin 8 → Fin 3 := ![1, 0, 2, 1, 0, 2, 1, 2]
    let inS₁ : Fin 3 → Bool := fun x ↦ x == 1
    let inS₂ : Fin 3 → Bool := fun x ↦ x == 2
    let hsize : ∀ t : Fin 2, 2 * 2 ≤ (threadIndexList 8 2 2 t.val).length := by decide
    let res := parallelExtract (T := 2) (b := 2) (d := 2) (by decide) inS₁ inS₂ P₀ hsize
    res.2.1 = 3 ∧ res.2.2 = 5 ∧
    (sliceList res.1 0 res.2.1).filterMap id = [1, 1, 1] ∧
    (sliceList res.1 res.2.2 8).filterMap id = [2, 2, 2] := by
  intro P₀ inS₁ inS₂ hsize res
  have hdisj : ∀ x : Fin 3, ¬ (inS₁ x = true ∧ inS₂ x = true) := by decide
  have hdvd : ∀ t : Fin 2, 2 ∣ (threadIndexList 8 2 2 t.val).length := by decide
  have hend := parallelExtract_end_to_end (T := 2) (b := 2) (d := 2) (by decide) (by decide)
    hdisj P₀ hsize hdvd
  rcases hend with ⟨hlr, hrn, hL, _, hR, hms₁, hms₂⟩
  have hf₁ : (List.ofFn P₀).filter inS₁ = List.replicate 3 (1 : Fin 3) := by decide
  have hf₂ : (List.ofFn P₀).filter inS₂ = List.replicate 3 (2 : Fin 3) := by decide
  rw [hf₁] at hms₁
  rw [hf₂] at hms₂
  have hlist₁ : (sliceList res.1 0 res.2.1).filterMap id = [1, 1, 1] :=
    list_eq_replicate_of_multiset_eq hms₁
  have hlist₂ : (sliceList res.1 res.2.2 8).filterMap id = [2, 2, 2] :=
    list_eq_replicate_of_multiset_eq hms₂
  have hlen₁ : ((sliceList res.1 0 res.2.1).filterMap id).length = res.2.1 - 0 :=
    filterMap_id_length_of_all_some (hlr.trans hrn) fun i _ hlt ↦
      let ⟨x, hx, _⟩ := hL i hlt; ⟨x, hx⟩
  have hlen₂ : ((sliceList res.1 res.2.2 8).filterMap id).length = 8 - res.2.2 :=
    filterMap_id_length_of_all_some le_rfl fun i hge _ ↦
      let ⟨x, hx, _⟩ := hR i hge; ⟨x, hx⟩
  rw [hlist₁] at hlen₁
  rw [hlist₂] at hlen₂
  exact ⟨by dsimp at hlen₁; omega, by dsimp at hlen₂; omega, hlist₁, hlist₂⟩

end Papers.arxiv_2510_09417

