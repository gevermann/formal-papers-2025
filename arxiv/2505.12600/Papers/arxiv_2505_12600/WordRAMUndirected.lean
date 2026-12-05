module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Luan Nguyen, Hoa T. Vu, "Fast and
   Simple Densest Subgraph with Predictions", arXiv:2505.12600,
   https://arxiv.org/abs/2505.12600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2505_12600.CliqueDensity
public import Papers.arxiv_2505_12600.Undirected
public import Papers.arxiv_2505_12600.WordRAMTopK

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Algorithm 1: Undirected and Clique-Notion Densest Subgraph

This module constructs and verifies a deterministic `O(m + n)` `Cslib.WordRAM` program for
Algorithm 1 (`alg:1`, `main.tex:250-259`) of Thai Bui, Luan Nguyen, and Hoa T. Vu,
*"Fast and Simple Densest Subgraph with Predictions"* (`arXiv:2505.12600`), establishing
end-to-end Word-RAM runtime and approximation guarantees for both Theorem 1 (`(1 - 3ε)`
undirected density) and Theorem 3 (`(1 - 3 √ε)` clique-notion density).

## Main definitions

* `Papers.«arxiv-2505.12600».flatPairs`: pair-list word encoding shared with `WordRAMDirected`.
* `Papers.«arxiv-2505.12600».UndirectedWordRAMInput`: simple-graph, predicted-set, and budget
  input record with word-list encoding `encode`.
* `Papers.«arxiv-2505.12600».undirectedCode`, `Papers.«arxiv-2505.12600».undirectedProgram`:
  structured and compiled deterministic `O(m + n)` Word-RAM program for Algorithm 1.

## Main results

* `Papers.«arxiv-2505.12600».undirectedProgram_computesListInTime`: Algorithm 1 computes the
  augmented vertex-set indicator list in at most `19 * m + 46 * n + 65` Word-RAM instructions at
  every fitting word width `w ≥ logWidth 3 (m + n + 2)`.
* `Papers.«arxiv-2505.12600».theorem1_wordRAM_end_to_end`,
  `Papers.«arxiv-2505.12600».theorem1_wordRAM_time_O_m`: end-to-end runtime (`O(m + n)`, and
  `O(m)` without isolated vertices) and `(1 - 3ε)` approximation for Theorem 1.
* `Papers.«arxiv-2505.12600».theorem3_wordRAM_end_to_end`,
  `Papers.«arxiv-2505.12600».theorem3_wordRAM_time_O_m`: end-to-end runtime and `(1 - 3 √ε)`
  clique-density approximation for Theorem 3.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset
open Cslib.WordRAM
open Reg

section SharedHelpers

/-- Flatten a list of vertex pairs into a word list `[u₀, v₀, u₁, v₁, …]`. -/
def flatPairs {n : ℕ} (pairs : List (Fin n × Fin n)) : List ℕ :=
  pairs.flatMap fun e ↦ [e.1.val, e.2.val]

/-- The flattened pair list has length `2 * pairs.length`. -/
@[simp]
theorem length_flatPairs {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (flatPairs pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [flatPairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Even entries of `flatPairs` hold the first coordinate of each pair. -/
theorem getElem_flatPairs_even {n : ℕ} (pairs : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < pairs.length) :
    (flatPairs pairs)[2 * i]'(by rw [length_flatPairs]; omega) = pairs[i].1.val := by
  induction pairs generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      simpa [flatPairs, Nat.mul_succ, Nat.add_assoc] using ih hi'

/-- Odd entries of `flatPairs` hold the second coordinate of each pair. -/
theorem getElem_flatPairs_odd {n : ℕ} (pairs : List (Fin n × Fin n)) {i : ℕ}
    (hi : i < pairs.length) :
    (flatPairs pairs)[2 * i + 1]'(by rw [length_flatPairs]; omega) = pairs[i].2.val := by
  induction pairs generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      simpa [flatPairs, Nat.mul_succ, Nat.add_assoc] using ih hi'

/-- Every word in `flatPairs pairs` is strictly less than `n`. -/
theorem mem_flatPairs_lt {n : ℕ} {pairs : List (Fin n × Fin n)} {v : ℕ}
    (hv : v ∈ flatPairs pairs) : v < n := by
  simp only [flatPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨e, _, rfl | rfl⟩
  · exact e.1.isLt
  · exact e.2.isLt

/-- Length of flattening a list of pairs into `[e.1, e.2]` is `2 * l.length`. -/
theorem length_flatMap_pair {α : Type*} (l : List (α × α)) :
    (l.flatMap fun e ↦ [e.1, e.2]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Any value `B ≤ 2 * m + 14 * n + 14` fits in `w ≥ logWidth 3 (m + n + 2)` bits. -/
theorem fits_of_lt_cube {m n B w : ℕ} (hB : B ≤ 2 * m + 14 * n + 14)
    (hw : logWidth 3 (m + n + 2) ≤ w) : Fits w B := by
  have hcube : (m + n + 2 + 1) ^ 3 =
      (m + n) ^ 3 + 9 * (m + n) ^ 2 + 27 * (m + n) + 27 := by ring
  have hlt : B < (m + n + 2 + 1) ^ 3 := by
    rw [hcube]
    have h1 : 0 ≤ (m + n) ^ 3 := Nat.zero_le _
    have h2 : 0 ≤ 9 * (m + n) ^ 2 := Nat.zero_le _
    omega
  exact (fits_of_lt_pow hlt).mono hw

/-- Clamping the budget `k` to `min n k` produces a genuine top-`k` subset of `Finset.univ \ S`. -/
theorem isTopKSubset_of_min_n {n k : ℕ} (inS : Fin n → Bool) (score : Fin n → ℕ) :
    IsTopKSubset score (Finset.univ \ Finset.univ.filter (fun v : Fin n ↦ inS v = true)) k
      (countingTopK n inS score (min n k)) := by
  have h := countingTopK_isTopKSubset n inS score (min n k)
  refine ⟨h.subset, ?_, h.score_le⟩
  rw [h.card_eq]
  have hle : #(Finset.univ \ Finset.univ.filter (fun v : Fin n ↦ inS v = true)) ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

end SharedHelpers

section UndirectedWordRAM

/-- Input to the linear-time Word-RAM implementation of Algorithm 1: a simple graph on `Fin n`
represented by an undirected edge list `edges` (no self-loops, each undirected edge listed once),
a predicted vertex-set indicator `inS : Fin n → Bool`, and an augmentation budget `k : ℕ`. -/
structure UndirectedWordRAMInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Undirected edge list of length `m = edges.length`. -/
  edges : List (Fin n × Fin n)
  /-- No self-loops. -/
  edges_ne : ∀ e ∈ edges, e.1 ≠ e.2
  /-- No duplicate undirected edges. -/
  edges_nodup : (edges.map fun e ↦ s(e.1, e.2)).Nodup
  /-- Predicted vertex-set indicator `S = {v | inS v = true}`. -/
  inS : Fin n → Bool
  /-- Augmentation budget `k`. -/
  k : ℕ

/-- Simple graph on `Fin inp.n` determined by `inp.edges`. -/
def UndirectedWordRAMInput.graph (inp : UndirectedWordRAMInput) : SimpleGraph (Fin inp.n) where
  Adj u v := (u, v) ∈ inp.edges ∨ (v, u) ∈ inp.edges
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with h | h <;> exact inp.edges_ne (v, v) h rfl⟩

/-- Decidability of adjacency in `inp.graph`. -/
instance (inp : UndirectedWordRAMInput) : DecidableRel inp.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ inp.edges ∨ (v, u) ∈ inp.edges))

/-- Predicted vertex subset `S ⊆ Fin inp.n`. -/
def UndirectedWordRAMInput.predictedSet (inp : UndirectedWordRAMInput) : Finset (Fin inp.n) :=
  Finset.univ.filter fun v ↦ inp.inS v = true

/-- Output vertex subset `S ∪ U` produced by Algorithm 1 using deterministic counting sort. -/
def UndirectedWordRAMInput.outputSet (inp : UndirectedWordRAMInput) : Finset (Fin inp.n) :=
  inp.predictedSet ∪ countingTopK inp.n inp.inS (undirectedScore inp.graph inp.predictedSet) inp.k

/-- Word-list encoding `[n, m, k] ++ inS[0..n-1] ++ flatPairs edges` (length `3 + n + 2 * m`). -/
def UndirectedWordRAMInput.encode (inp : UndirectedWordRAMInput) : List ℕ :=
  [inp.n, inp.edges.length, inp.k] ++
    ((List.finRange inp.n).map fun v ↦ if inp.inS v then 1 else 0) ++
    flatPairs inp.edges

/-- Expected output word list encoding `inp.outputSet` as a `0`/`1` indicator list of length `n`. -/
def UndirectedWordRAMInput.expectedWords (inp : UndirectedWordRAMInput) : List ℕ :=
  countingAugmentWords inp.n inp.inS (undirectedScore inp.graph inp.predictedSet) inp.k

/-- Length of `inp.encode` is `3 + inp.n + 2 * inp.edges.length`. -/
@[simp]
theorem UndirectedWordRAMInput.length_encode (inp : UndirectedWordRAMInput) :
    inp.encode.length = 3 + inp.n + 2 * inp.edges.length := by
  simp [UndirectedWordRAMInput.encode]
  omega

/-- Number of edges in `inp.graph` equals `inp.edges.length`. -/
theorem UndirectedWordRAMInput.card_edgeFinset_eq_length (inp : UndirectedWordRAMInput) :
    #inp.graph.edgeFinset = inp.edges.length := by
  let L : List (Sym2 (Fin inp.n)) := inp.edges.map fun e ↦ s(e.1, e.2)
  have heq : inp.graph.edgeFinset = L.toFinset := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset]
    simp only [L, List.mem_map, Sym2.eq_iff, UndirectedWordRAMInput.graph]
    constructor
    · rintro (h | h)
      · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl hmem
      · exact Or.inr hmem
  rw [heq, List.toFinset_card_of_nodup inp.edges_nodup, List.length_map]

/-- If `inp.graph` has no isolated vertices, then `n ≤ 2 * m`. -/
theorem UndirectedWordRAMInput.card_le_two_mul_edges_of_no_isolated (inp : UndirectedWordRAMInput)
    (hnoiso : ∀ v : Fin inp.n, ∃ u : Fin inp.n, inp.graph.Adj v u) :
    inp.n ≤ 2 * inp.edges.length := by
  let verts : List (Fin inp.n) := inp.edges.flatMap fun e ↦ [e.1, e.2]
  have hsub : (Finset.univ : Finset (Fin inp.n)) ⊆ verts.toFinset := by
    intro v _
    obtain ⟨u, huv⟩ := hnoiso v
    simp only [List.mem_toFinset, verts, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases huv with h | h
    · exact ⟨(v, u), h, Or.inl rfl⟩
    · exact ⟨(u, v), h, Or.inr rfl⟩
  have hcard : inp.n ≤ #verts.toFinset := by
    simpa [Fintype.card_fin] using card_le_card hsub
  exact hcard.trans ((List.toFinset_card_le verts).trans_eq (length_flatMap_pair inp.edges))

/-- Automatic `InputFits` certificate whenever `k ≤ n` and `w ≥ logWidth 3 (m + n + 2)`. -/
theorem UndirectedWordRAMInput.inputFits_of_k_le (inp : UndirectedWordRAMInput)
    (hk : inp.k ≤ inp.n) {w : ℕ} (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :
    InputFits w inp.encode := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [inp.length_encode]
    exact fits_of_lt_cube (by omega) hw
  · simp only [UndirectedWordRAMInput.encode, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ((rfl | rfl | rfl) | ⟨u, rfl⟩) | hv
    · exact fits_of_lt_cube (by omega) hw
    · exact fits_of_lt_cube (by omega) hw
    · exact fits_of_lt_cube (by omega) hw
    · split_ifs <;> exact fits_of_lt_cube (by omega) hw
    · have hlt := mem_flatPairs_lt hv
      exact fits_of_lt_cube (by omega) hw

private theorem undirected_score_le_n (inp : UndirectedWordRAMInput) (v : Fin inp.n) :
    undirectedScore inp.graph inp.predictedSet v ≤ inp.n := by
  by_cases hv : v ∈ inp.predictedSet
  · rw [undirectedScore_of_mem _ hv]; exact Nat.zero_le _
  · rw [undirectedScore_of_not_mem _ hv]
    exact (card_le_univ _).trans_eq (Fintype.card_fin inp.n)

private def undirectedPartialScore (n : ℕ) (edges : List (Fin n × Fin n)) (inS : Fin n → Bool)
    (i : ℕ) (v : Fin n) : ℕ :=
  ((edges.take i).filter fun e ↦
    (e.1 = v ∧ inS v = false ∧ inS e.2 = true) ∨
    (e.2 = v ∧ inS v = false ∧ inS e.1 = true)).length

private theorem undirectedPartialScore_full (inp : UndirectedWordRAMInput) (v : Fin inp.n) :
    undirectedPartialScore inp.n inp.edges inp.inS inp.edges.length v =
      undirectedScore inp.graph inp.predictedSet v := by
  unfold undirectedPartialScore
  rw [List.take_length]
  by_cases hv : inp.inS v = true
  · have hmem : v ∈ inp.predictedSet := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [undirectedScore_of_mem _ hmem]
    have hempty : (inp.edges.filter fun e ↦
        (e.1 = v ∧ inp.inS v = false ∧ inp.inS e.2 = true) ∨
        (e.2 = v ∧ inp.inS v = false ∧ inp.inS e.1 = true)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e _
      simp [hv]
    rw [hempty, List.length_nil]
  · have hfalse : inp.inS v = false := Bool.eq_false_iff.mpr hv
    have hnotmem : v ∉ inp.predictedSet := fun h ↦ hv (mem_filter.mp h).2
    rw [undirectedScore_of_not_mem _ hnotmem]
    let P : Fin inp.n × Fin inp.n → Bool := fun e ↦
      decide ((e.1 = v ∧ inp.inS v = false ∧ inp.inS e.2 = true) ∨
        (e.2 = v ∧ inp.inS v = false ∧ inp.inS e.1 = true))
    let other : Fin inp.n × Fin inp.n → Fin inp.n := fun e ↦ if e.1 = v then e.2 else e.1
    let L : List (Fin inp.n) := (inp.edges.filter P).map other
    have hmap_sym2 : L.map (fun u ↦ s(v, u)) = (inp.edges.filter P).map (fun e ↦ s(e.1, e.2)) := by
      simp only [L, List.map_map]
      refine List.map_congr_left fun e he ↦ ?_
      have hPe : (e.1 = v ∧ inp.inS v = false ∧ inp.inS e.2 = true) ∨
          (e.2 = v ∧ inp.inS v = false ∧ inp.inS e.1 = true) := by
        simpa only [P, decide_eq_true_eq] using (List.mem_filter.mp he).2
      have hne : e.1 ≠ e.2 := inp.edges_ne e (List.mem_filter.mp he).1
      rcases hPe with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · simp [other]
      · simp [other, hne, Sym2.eq_swap]
    have hnodup_sym2 : ((inp.edges.filter P).map fun e ↦ s(e.1, e.2)).Nodup :=
      inp.edges_nodup.sublist (List.filter_sublist.map _)
    have hnodup_L : L.Nodup := List.Nodup.of_map (fun u ↦ s(v, u)) (hmap_sym2 ▸ hnodup_sym2)
    have htoFinset : L.toFinset = inp.predictedSet.filter (inp.graph.Adj v) := by
      ext u
      rw [List.mem_toFinset, Finset.mem_filter, UndirectedWordRAMInput.predictedSet,
        Finset.mem_filter]
      simp only [L, List.mem_map, List.mem_filter, P, decide_eq_true_eq, Finset.mem_univ, true_and,
        UndirectedWordRAMInput.graph]
      constructor
      · rintro ⟨e, ⟨he, hPe⟩, rfl⟩
        have hne : e.1 ≠ e.2 := inp.edges_ne e he
        rcases hPe with ⟨rfl, _, hu⟩ | ⟨rfl, _, hu⟩
        · simpa [other] using ⟨hu, Or.inl he⟩
        · simpa [other, hne] using ⟨hu, Or.inr he⟩
      · rintro ⟨hu, hvu | huv⟩
        · refine ⟨(v, u), ⟨hvu, Or.inl ⟨rfl, hfalse, hu⟩⟩, by simp [other]⟩
        · have hne : u ≠ v := inp.edges_ne (u, v) huv
          refine ⟨(u, v), ⟨huv, Or.inr ⟨rfl, hfalse, hu⟩⟩, by simp [other, hne]⟩
    have hcard := List.toFinset_card_of_nodup hnodup_L
    rw [htoFinset] at hcard
    simpa [L, P] using hcard.symm

private theorem undirectedPartialScore_le_n (inp : UndirectedWordRAMInput) (i : ℕ) (v : Fin inp.n) :
    undirectedPartialScore inp.n inp.edges inp.inS i v ≤ inp.n := by
  have hsub : (inp.edges.take i).Sublist inp.edges := List.take_sublist i inp.edges
  have hle : undirectedPartialScore inp.n inp.edges inp.inS i v ≤
      undirectedPartialScore inp.n inp.edges inp.inS inp.edges.length v := by
    unfold undirectedPartialScore
    rw [List.take_length]
    exact (List.Sublist.filter _ hsub).length_le
  rw [undirectedPartialScore_full] at hle
  exact hle.trans (undirected_score_le_n inp v)

private theorem undirectedPartialScore_succ {n : ℕ} (edges : List (Fin n × Fin n))
    (inS : Fin n → Bool) {i : ℕ} (hi : i < edges.length) (v : Fin n) :
    undirectedPartialScore n edges inS (i + 1) v =
      undirectedPartialScore n edges inS i v +
        if (edges[i].1 = v ∧ inS v = false ∧ inS edges[i].2 = true) ∨
           (edges[i].2 = v ∧ inS v = false ∧ inS edges[i].1 = true)
        then 1 else 0 := by
  unfold undirectedPartialScore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  by_cases h : (edges[i].1 = v ∧ inS v = false ∧ inS edges[i].2 = true) ∨
      (edges[i].2 = v ∧ inS v = false ∧ inS edges[i].1 = true) <;> simp [h]

private def undirectedInit : Code .standard 24 := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rOne;
  rAddr ← #2;
  rM ← *rAddr;
  rAddr ← #3;
  rK ← *rAddr;
  rInS ← #4;
  rEdges ← rInS + rN;
  rScore ← *rZero;
  rScore ← rScore + rOne;
  rOutHdr ← rScore + rN;
  *rOutHdr ← rN;
  rOut ← rOutHdr + rOne;
  rWork ← rOut + rN ]

private def undirectedScoreLoad : Code .standard 24 := ram[
  rAddr ← rIdx + rIdx;
  rAddr ← rAddr + rEdges;
  rVal ← *rAddr;
  rAddr ← rAddr + rOne;
  rKey ← *rAddr;
  rAddr ← rInS + rVal;
  rAcc ← *rAddr;
  rAddr ← rInS + rKey;
  rTmp ← *rAddr ]

private def undirectedScoreUpdate : Code .standard 24 := ram[
  if rAcc = rZero then [
    if rTmp = rZero then [
      rAddr ← rZero
    ] else [
      rAddr ← rScore + rVal;
      rTmp ← *rAddr;
      rTmp ← rTmp + rOne;
      *rAddr ← rTmp
    ]
  ] else [
    if rTmp = rZero then [
      rAddr ← rScore + rKey;
      rTmp ← *rAddr;
      rTmp ← rTmp + rOne;
      *rAddr ← rTmp
    ] else [
      rAddr ← rZero
    ]
  ] ]

private def undirectedScoreBody : Code .standard 24 :=
  undirectedScoreLoad.seq <| undirectedScoreUpdate.seq (ram[ rIdx ← rIdx + rOne ])

private def undirectedScoreLoop : Code .standard 24 :=
  .seq (ram[ rIdx ← #0 ]) (.loop (.lt rIdx rM) undirectedScoreBody)

/-- Complete structured deterministic `O(m + n)` Word-RAM code for Algorithm 1. -/
def undirectedCode : Code .standard 24 :=
  undirectedInit.seq <| undirectedScoreLoop.seq topKAugmentCode

/-- Compiled deterministic `O(m + n)` Word-RAM program for Algorithm 1, halting with `rOutHdr`. -/
def undirectedProgram : Program .standard 24 :=
  undirectedCode.program rOutHdr

/-- `undirectedCode` does not read the machine word width. -/
theorem not_readsWidth_undirectedCode : ¬undirectedCode.ReadsWidth := by
  simp only [undirectedCode, Code.ReadsWidth, not_or]
  exact ⟨by decide, by decide, not_readsWidth_topKAugmentCode⟩

/-- `undirectedProgram` does not read the machine word width. -/
theorem not_readsWidth_undirectedProgram : ¬undirectedProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_undirectedCode rOutHdr

/-- `undirectedCode` is deterministic (`rand`-free). -/
theorem isRandFree_undirectedCode : undirectedCode.IsRandFree := by
  simp only [undirectedCode, Code.IsRandFree]
  exact ⟨by decide, by decide, isRandFree_topKAugmentCode⟩

/-- `undirectedProgram` is deterministic (`rand`-free). -/
theorem isRandFree_undirectedProgram : undirectedProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_undirectedCode

private theorem undirectedScoreUpdate_spec {w n scoreB i : ℕ}
    (inp : UndirectedWordRAMInput) (hn_eq : inp.n = n)
    (hi : i < inp.edges.length)
    (hfitSc : Fits w (scoreB + n))
    {y : Data 24}
    (hr0 : y.regs rZero = 0) (hr1 : y.regs rOne = 1) (hrSc : y.regs rScore = scoreB)
    (hrVal : y.regs rVal = inp.edges[i].1.val) (hrKey : y.regs rKey = inp.edges[i].2.val)
    (hrAcc : y.regs rAcc = if inp.inS inp.edges[i].1 then 1 else 0)
    (hrTmp : y.regs rTmp = if inp.inS inp.edges[i].2 then 1 else 0)
    (hmemSc : ∀ v : Fin inp.n, y.mem (scoreB + v.val) =
      undirectedPartialScore inp.n inp.edges inp.inS i v) :
    ∃ z, ExecWithin w undirectedScoreUpdate y z 7 ∧
      (∀ r : Fin 24, r.val ≤ 12 ∨ 18 ≤ r.val → z.regs r = y.regs r) ∧
      (∀ v : Fin inp.n, z.mem (scoreB + v.val) =
        undirectedPartialScore inp.n inp.edges inp.inS (i + 1) v) ∧
      (∀ a, ¬(scoreB ≤ a ∧ a < scoreB + n) → z.mem a = y.mem a) := by
  set u := inp.edges[i].1
  set v := inp.edges[i].2
  have hu_lt : u.val < n := hn_eq ▸ u.isLt
  have hv_lt : v.val < n := hn_eq ▸ v.isLt
  cases hcu : inp.inS u <;> cases hcv : inp.inS v
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    apply WP.exists_execWithin
    unfold undirectedScoreUpdate
    wram_exec [hr0, hrAcc, hrTmp]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun a _ ↦ by wram_simp⟩
    · have hne : r ≠ rAddr := by rintro rfl; exact absurd hr (by decide)
      wram_simp [hne]
    · wram_simp [hmemSc q, undirectedPartialScore_succ _ _ hi q]
      have hfalse : ¬((inp.edges[i].1 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].2 = true) ∨
          (inp.edges[i].2 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].1 = true)) := by
        rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> simp [u, v, hcu, hcv] at h
      simp [hfalse]
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    have hread : y.mem (scoreB + u.val) = undirectedPartialScore inp.n inp.edges inp.inS i u :=
      hmemSc u
    have hsucc_u : undirectedPartialScore inp.n inp.edges inp.inS i u + 1 ≤ n := by
      have h1 := undirectedPartialScore_succ inp.edges inp.inS hi u
      have h2 := undirectedPartialScore_le_n inp (i + 1) u
      have ht : (inp.edges[i].1 = u ∧ inp.inS u = false ∧ inp.inS inp.edges[i].2 = true) ∨
          (inp.edges[i].2 = u ∧ inp.inS u = false ∧ inp.inS inp.edges[i].1 = true) :=
        Or.inl ⟨rfl, hcu, hcv⟩
      simp only [ht, ↓reduceIte] at h1
      omega
    apply WP.exists_execWithin
    unfold undirectedScoreUpdate
    wram_exec [hr0, hr1, hrSc, hrVal, hrAcc, hrTmp, hread]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun a ha ↦ ?_⟩
    · have hne : r ≠ rAddr ∧ r ≠ rTmp := ⟨by rintro rfl; exact absurd hr (by decide),
        by rintro rfl; exact absurd hr (by decide)⟩
      wram_simp [hne.1, hne.2]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [undirectedPartialScore_succ _ _ hi q]
      by_cases hqu : q = u
      · subst hqu
        rw [Function.update_self]
        have ht : (inp.edges[i].1 = u ∧ inp.inS u = false ∧ inp.inS inp.edges[i].2 = true) ∨
            (inp.edges[i].2 = u ∧ inp.inS u = false ∧ inp.inS inp.edges[i].1 = true) :=
          Or.inl ⟨rfl, hcu, hcv⟩
        simp only [ht, ↓reduceIte]
      · rw [Function.update_of_ne (fun h ↦ hqu (Fin.ext (by omega))), hmemSc q]
        have hf : ¬((inp.edges[i].1 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].2 = true) ∨
            (inp.edges[i].2 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].1 = true)) := by
          rintro (⟨h1, _, _⟩ | ⟨_, _, h2⟩)
          · exact hqu h1.symm
          · exact Bool.false_ne_true (hcu.symm.trans h2)
        simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    have hread : y.mem (scoreB + v.val) = undirectedPartialScore inp.n inp.edges inp.inS i v :=
      hmemSc v
    have hsucc_v : undirectedPartialScore inp.n inp.edges inp.inS i v + 1 ≤ n := by
      have h1 := undirectedPartialScore_succ inp.edges inp.inS hi v
      have h2 := undirectedPartialScore_le_n inp (i + 1) v
      have ht : (inp.edges[i].1 = v ∧ inp.inS v = false ∧ inp.inS inp.edges[i].2 = true) ∨
          (inp.edges[i].2 = v ∧ inp.inS v = false ∧ inp.inS inp.edges[i].1 = true) :=
        Or.inr ⟨rfl, hcv, hcu⟩
      simp only [ht, ↓reduceIte] at h1
      omega
    apply WP.exists_execWithin
    unfold undirectedScoreUpdate
    wram_exec [hr0, hr1, hrSc, hrKey, hrAcc, hrTmp, hread]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun a ha ↦ ?_⟩
    · have hne : r ≠ rAddr ∧ r ≠ rTmp := ⟨by rintro rfl; exact absurd hr (by decide),
        by rintro rfl; exact absurd hr (by decide)⟩
      wram_simp [hne.1, hne.2]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [undirectedPartialScore_succ _ _ hi q]
      by_cases hqv : q = v
      · subst hqv
        rw [Function.update_self]
        have ht : (inp.edges[i].1 = v ∧ inp.inS v = false ∧ inp.inS inp.edges[i].2 = true) ∨
            (inp.edges[i].2 = v ∧ inp.inS v = false ∧ inp.inS inp.edges[i].1 = true) :=
          Or.inr ⟨rfl, hcv, hcu⟩
        simp only [ht, ↓reduceIte]
      · rw [Function.update_of_ne (fun h ↦ hqv (Fin.ext (by omega))), hmemSc q]
        have hf : ¬((inp.edges[i].1 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].2 = true) ∨
            (inp.edges[i].2 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].1 = true)) := by
          rintro (⟨_, _, h2⟩ | ⟨h1, _, _⟩)
          · exact Bool.false_ne_true (hcv.symm.trans h2)
          · exact hqv h1.symm
        simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [↓reduceIte] at hrAcc hrTmp
    apply WP.exists_execWithin
    unfold undirectedScoreUpdate
    wram_exec [hr0, hrAcc, hrTmp]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun a _ ↦ by wram_simp⟩
    · have hne : r ≠ rAddr := by rintro rfl; exact absurd hr (by decide)
      wram_simp [hne]
    · wram_simp [hmemSc q, undirectedPartialScore_succ _ _ hi q]
      have hfalse : ¬((inp.edges[i].1 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].2 = true) ∨
          (inp.edges[i].2 = q ∧ inp.inS q = false ∧ inp.inS inp.edges[i].1 = true)) := by
        rintro (⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩)
        · exact Bool.false_ne_true (h1.symm.trans hcu)
        · exact Bool.false_ne_true (h1.symm.trans hcv)
      simp [hfalse]

private theorem undirectedScoreLoop_spec {w : ℕ} (inp : UndirectedWordRAMInput)
    (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w)
    {x : Data 24}
    (hr0 : x.regs rZero = 0) (hr1 : x.regs rOne = 1)
    (hrM : x.regs rM = inp.edges.length)
    (hrInS : x.regs rInS = 4) (hrEdges : x.regs rEdges = 4 + inp.n)
    (hrSc : x.regs rScore = 4 + inp.n + 2 * inp.edges.length)
    (hmemInS : ∀ v : Fin inp.n, x.mem (4 + v.val) = if inp.inS v then 1 else 0)
    (hmemE1 : ∀ i (hi : i < inp.edges.length), x.mem (4 + inp.n + 2 * i) = inp.edges[i].1.val)
    (hmemE2 : ∀ i (hi : i < inp.edges.length), x.mem (4 + inp.n + 2 * i + 1) = inp.edges[i].2.val)
    (hmemSc0 : ∀ v : Fin inp.n, x.mem (4 + inp.n + 2 * inp.edges.length + v.val) = 0) :
    ∃ y, ExecWithin w undirectedScoreLoop x y (inp.edges.length * 19 + 3) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ v : Fin inp.n, y.mem (4 + inp.n + 2 * inp.edges.length + v.val) =
        undirectedScore inp.graph inp.predictedSet v) ∧
      (∀ a, ¬(4 + inp.n + 2 * inp.edges.length ≤ a ∧ a < 4 + 2 * inp.n + 2 * inp.edges.length) →
        y.mem a = x.mem a) := by
  set n := inp.n
  set m := inp.edges.length
  set wb := 4 + n + 2 * m
  have hfitMax : Fits w (wb + n) := fits_of_lt_cube (by omega) hw
  let P (i : ℕ) (y : Data 24) : Prop :=
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    (∀ v : Fin inp.n, y.mem (wb + v.val) = undirectedPartialScore inp.n inp.edges inp.inS i v) ∧
    (∀ a, ¬(wb ≤ a ∧ a < wb + n) → y.mem a = x.mem a)
  have hbody (y : Data 24) (hy : P (y.regs rIdx) y) (hi : y.regs rIdx < m) :
      ∃ z, ExecWithin w undirectedScoreBody y z 17 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hreg, hsc, hfr⟩ := hy
    generalize hidx : y.regs rIdx = i at hi hsc ⊢
    have hy0 : y.regs rZero = 0 := (hreg rZero (by decide)).trans hr0
    have hy1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans hr1
    have hyInS : y.regs rInS = 4 := (hreg rInS (by decide)).trans hrInS
    have hyEdges : y.regs rEdges = 4 + n := (hreg rEdges (by decide)).trans hrEdges
    have hySc : y.regs rScore = wb := (hreg rScore (by decide)).trans hrSc
    have hread1 : y.mem (i + i + (4 + n)) = inp.edges[i].1.val := by
      have : i + i + (4 + n) = 4 + n + 2 * i := by omega
      rw [this, hfr _ (by omega)]; exact hmemE1 i hi
    have hread2 : y.mem (i + i + (4 + n) + 1) = inp.edges[i].2.val := by
      have : i + i + (4 + n) + 1 = 4 + n + 2 * i + 1 := by omega
      rw [this, hfr _ (by omega)]; exact hmemE2 i hi
    have hreadInU : y.mem (4 + inp.edges[i].1.val) = if inp.inS inp.edges[i].1 then 1 else 0 := by
      rw [hfr _ (by have := inp.edges[i].1.isLt; omega)]; exact hmemInS _
    have hreadInV : y.mem (4 + inp.edges[i].2.val) = if inp.inS inp.edges[i].2 then 1 else 0 := by
      rw [hfr _ (by have := inp.edges[i].2.isLt; omega)]; exact hmemInS _
    have hu_lt : inp.edges[i].1.val < n := inp.edges[i].1.isLt
    have hv_lt : inp.edges[i].2.val < n := inp.edges[i].2.isLt
    have hload : ∃ s₁, ExecWithin w undirectedScoreLoad y s₁ 9 ∧
        (∀ r : Fin 24, r.val ≤ 12 ∨ 18 ≤ r.val → s₁.regs r = y.regs r) ∧
        s₁.regs rVal = inp.edges[i].1.val ∧ s₁.regs rKey = inp.edges[i].2.val ∧
        s₁.regs rAcc = (if inp.inS inp.edges[i].1 then 1 else 0) ∧
        s₁.regs rTmp = (if inp.inS inp.edges[i].2 then 1 else 0) ∧ s₁.mem = y.mem := by
      apply WP.exists_execWithin
      unfold undirectedScoreLoad
      wram_exec [hidx, hy1, hyInS, hyEdges, hread1, hread2, hreadInU, hreadInV]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
      have hne : r ≠ rAddr ∧ r ≠ rVal ∧ r ≠ rKey ∧ r ≠ rAcc ∧ r ≠ rTmp := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
      wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    obtain ⟨s₁, hs₁_ex, hs₁_reg, hs₁_val, hs₁_key, hs₁_acc, hs₁_tmp, hs₁_mem⟩ := hload
    obtain ⟨s₂, hs₂_ex, hs₂_reg, hs₂_sc, hs₂_fr⟩ :=
      undirectedScoreUpdate_spec inp rfl hi hfitMax
        ((hs₁_reg rZero (by decide)).trans hy0) ((hs₁_reg rOne (by decide)).trans hy1)
        ((hs₁_reg rScore (by decide)).trans hySc) hs₁_val hs₁_key hs₁_acc hs₁_tmp
        (fun q ↦ hs₁_mem ▸ hsc q)
    have hinc : ∃ z, ExecWithin w (ram[ rIdx ← rIdx + rOne ]) s₂ z 1 ∧
        (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → z.regs r = x.regs r) ∧
        z.regs rIdx = i + 1 ∧ z.mem = s₂.mem := by
      have hs₂_idx : s₂.regs rIdx = i :=
        (hs₂_reg rIdx (by decide)).trans ((hs₁_reg rIdx (by decide)).trans hidx)
      have hs₂_one : s₂.regs rOne = 1 :=
        (hs₂_reg rOne (by decide)).trans ((hs₁_reg rOne (by decide)).trans hy1)
      apply WP.exists_execWithin
      wram_exec [hs₂_idx, hs₂_one]
      refine ⟨fun r hr ↦ ?_, by wram_simp, rfl⟩
      have hne : r ≠ rIdx := by rintro rfl; exact absurd hr (by decide)
      wram_simp [hne]
      exact (hs₂_reg r (by omega)).trans ((hs₁_reg r (by omega)).trans (hreg r hr))
    obtain ⟨z, hz_ex, hz_reg, hz_idx, hz_mem⟩ := hinc
    refine ⟨z, ?_, ⟨hz_reg, fun q ↦ hz_mem ▸ hs₂_sc q, fun a ha ↦ ?_⟩, hz_idx⟩
    · unfold undirectedScoreBody
      exact (hs₁_ex.seq (hs₂_ex.seq hz_ex)).mono (by omega)
    · exact hz_mem ▸ (hs₂_fr a ha).trans (hs₁_mem ▸ hfr a ha)
  let x₀ := x.set rIdx 0
  have hx₀ : P (x₀.regs rIdx) x₀ := by
    refine ⟨fun r hr ↦ ?_, fun v ↦ ?_, fun _ _ ↦ rfl⟩
    · have hne : r ≠ rIdx := by rintro rfl; exact absurd hr (by decide)
      simp [x₀, hne]
    · simpa [x₀, undirectedPartialScore] using hmemSc0 v
  have hinit : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x x₀ 1 := by wram_exec
  obtain ⟨y, hy_ex, ⟨hreg, hsc, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ (hy.1 rM (by decide)).trans hrM) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy_ex).mono (by simp [x₀]; omega), hreg, fun v ↦ ?_,
    fun a ha ↦ hfr a (by omega)⟩
  rw [hsc v, undirectedPartialScore_full]

/-- **Linear-time Word-RAM correctness of Algorithm 1** (`alg:1`, `main.tex:250-259`):
`undirectedProgram` computes `inp.expectedWords` in at most `19 * m + 46 * n + 65` instructions
at every fitting word width `w ≥ logWidth 3 (m + n + 2)`. -/
theorem undirectedProgram_computesListInTime :
    undirectedProgram.ComputesListInTime (fun _ ↦ UndirectedWordRAMInput.encode)
      (fun inp _ ↦ 19 * inp.edges.length + 46 * inp.n + 65)
      (fun inp w ↦ logWidth 3 (inp.edges.length + inp.n + 2) ≤ w)
      UndirectedWordRAMInput.expectedWords := by
  refine (Code.computesListInTime_program
    (time := fun inp _ ↦ 19 * inp.edges.length + 46 * inp.n + 64)
    undirectedCode rOutHdr fun inp w hw _ ↦ ?_).mono
    (fun _ _ ↦ by omega) (fun _ _ h ↦ h)
  set n := inp.n
  set m := inp.edges.length
  set wb := 4 + n + 2 * m
  set outB := wb + n + 1
  set workB := wb + 2 * n + 1
  have hfitWork : Fits w (workB + 4 * n + 4) := fits_of_lt_cube (by omega) hw
  have hfitInS : Fits w (4 + n) := hfitWork.of_le (by omega)
  have hfitSc : Fits w (wb + n) := hfitWork.of_le (by omega)
  have hfitOut : Fits w (outB + n) := hfitWork.of_le (by omega)
  let x₀ : Data 24 := Data.init inp.encode
  have hlen : x₀.mem 0 = 3 + n + 2 * m := by simp [x₀, inp.length_encode, n, m]
  have hm1 : x₀.mem 1 = n := by
    simp [x₀, UndirectedWordRAMInput.encode, List.getD_eq_getElem?_getD, n]
  have hm2 : x₀.mem 2 = m := by
    simp [x₀, UndirectedWordRAMInput.encode, List.getD_eq_getElem?_getD, m]
  have hm3 : x₀.mem 3 = inp.k := by
    simp [x₀, UndirectedWordRAMInput.encode, List.getD_eq_getElem?_getD]
  have hmInS : ∀ v : Fin inp.n, x₀.mem (4 + v.val) = if inp.inS v then 1 else 0 := by
    intro v
    have hidx : 4 + v.val = (3 + v.val) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt : 3 + v.val < ([inp.n, inp.edges.length, inp.k] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS u then 1 else 0)).length := by
      simp; omega
    simp only [UndirectedWordRAMInput.encode, List.getElem?_append_left hlt]
    rw [List.getElem?_append_right (by simp)]
    simp [v.isLt]
  have hmE1 : ∀ i (hi : i < m), x₀.mem (4 + n + 2 * i) = inp.edges[i].1.val := by
    intro i hi
    have hidx : 4 + n + 2 * i = (3 + n + 2 * i) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hge : ([inp.n, inp.edges.length, inp.k] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS u then 1 else 0)).length ≤
        3 + n + 2 * i := by simp; omega
    simp only [UndirectedWordRAMInput.encode, List.getElem?_append_right hge]
    have hsub : 3 + n + 2 * i - ([inp.n, inp.edges.length, inp.k] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS u then 1 else 0)).length = 2 * i := by
      simp; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [length_flatPairs]; omega)]
    exact congrArg (Option.getD · 0) (congrArg some (getElem_flatPairs_even inp.edges hi))
  have hmE2 : ∀ i (hi : i < m), x₀.mem (4 + n + 2 * i + 1) = inp.edges[i].2.val := by
    intro i hi
    have hidx : 4 + n + 2 * i + 1 = (3 + n + 2 * i + 1) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hge : ([inp.n, inp.edges.length, inp.k] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS u then 1 else 0)).length ≤
        3 + n + 2 * i + 1 := by simp; omega
    simp only [UndirectedWordRAMInput.encode, List.getElem?_append_right hge]
    have hsub : 3 + n + 2 * i + 1 - ([inp.n, inp.edges.length, inp.k] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS u then 1 else 0)).length = 2 * i + 1 := by
      simp; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [length_flatPairs]; omega)]
    exact congrArg (Option.getD · 0) (congrArg some (getElem_flatPairs_odd inp.edges hi))
  have hmZero : ∀ a, wb ≤ a → x₀.mem a = 0 := by
    intro a ha
    have ha' : a = (a - 1) + 1 := by omega
    rw [ha', Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [inp.length_encode]; omega)]
    rfl
  -- Step 1: Initialization.
  have hinit : ∃ s₁, ExecWithin w undirectedInit x₀ s₁ 15 ∧
      s₁.regs rZero = 0 ∧ s₁.regs rOne = 1 ∧ s₁.regs rN = n ∧ s₁.regs rM = m ∧
      s₁.regs rK = inp.k ∧ s₁.regs rInS = 4 ∧ s₁.regs rEdges = 4 + n ∧
      s₁.regs rScore = wb ∧ s₁.regs rOutHdr = wb + n ∧ s₁.regs rOut = outB ∧
      s₁.regs rWork = workB ∧ s₁.mem (wb + n) = n ∧
      (∀ a, a ≠ wb + n → s₁.mem a = x₀.mem a) := by
    apply WP.exists_execWithin
    unfold undirectedInit
    wram_exec [hlen, hm1, hm2, hm3]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [wb]; omega, by wram_simp [wb]; omega,
      by wram_simp [outB, wb]; omega, by wram_simp [workB, outB, wb]; omega,
      by wram_simp [Data.set_mem, Data.write_mem, wb];
         have : 3 + n + 2 * m + 1 + n = 4 + n + 2 * m + n := by omega
         rw [this, Function.update_self],
      fun a ha ↦ by wram_simp [Data.set_mem, Data.write_mem];
                    exact Function.update_of_ne (by omega) _ _⟩
  obtain ⟨s₁, hs₁_ex, hs₁_0, hs₁_1, hs₁_n, hs₁_m, hs₁_k, hs₁_inS, hs₁_ed, hs₁_sc, hs₁_hdr,
    hs₁_out, hs₁_wk, hs₁_mhdr, hs₁_mfr⟩ := hinit
  -- Step 2: Score computation loop.
  obtain ⟨s₂, hs₂_ex, hs₂_reg, hs₂_sc, hs₂_fr⟩ :=
    undirectedScoreLoop_spec inp hw hs₁_0 hs₁_1 hs₁_m hs₁_inS hs₁_ed hs₁_sc
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS v))
      (fun i hi ↦ (hs₁_mfr _ (by omega)).trans (hmE1 i hi))
      (fun i hi ↦ (hs₁_mfr _ (by omega)).trans (hmE2 i hi))
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmZero _ (by omega)))
  -- Step 3: Counting-sort top-k augmentation.
  obtain ⟨s₃, hs₃_ex, hs₃_reg, hs₃_out, hs₃_fr⟩ :=
    topKAugmentCode_spec inp.inS (undirectedScore inp.graph inp.predictedSet)
      (undirected_score_le_n inp)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      hfitInS hfitSc hfitOut hfitWork
      ((hs₂_reg rOne (by decide)).trans hs₁_1)
      ((hs₂_reg rN (by decide)).trans hs₁_n)
      ((hs₂_reg rK (by decide)).trans hs₁_k)
      ((hs₂_reg rInS (by decide)).trans hs₁_inS)
      ((hs₂_reg rScore (by decide)).trans hs₁_sc)
      ((hs₂_reg rOut (by decide)).trans hs₁_out)
      ((hs₂_reg rWork (by decide)).trans hs₁_wk)
      (fun v ↦ (hs₂_fr _ (by have := v.isLt; omega)).trans
        ((hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS v)))
      hs₂_sc
      (fun b hb ↦ (hs₂_fr _ (by omega)).trans
        ((hs₁_mfr _ (by omega)).trans (hmZero _ (by omega))))
  have hs₃_hdr_reg : s₃.regs rOutHdr = wb + n :=
    (hs₃_reg rOutHdr (by decide)).trans ((hs₂_reg rOutHdr (by decide)).trans hs₁_hdr)
  have hs₃_hdr_mem : s₃.mem (wb + n) = n :=
    (hs₃_fr _ (by omega) (by omega)).trans ((hs₂_fr _ (by omega)).trans hs₁_mhdr)
  refine ⟨s₃, ?_, ?_, ?_⟩
  · unfold undirectedCode
    exact (hs₁_ex.seq (hs₂_ex.seq hs₃_ex)).mono (by omega)
  · rw [hs₃_hdr_reg, outputList_eq_iff]
    refine ⟨by simp [UndirectedWordRAMInput.expectedWords, hs₃_hdr_mem, n], fun i ↦ ?_⟩
    have hi : i.val < n := by
      simpa [UndirectedWordRAMInput.expectedWords, n] using i.isLt
    have hidx : wb + n + 1 + i.val = outB + i.val := by omega
    change s₃.mem (wb + n + 1 + i.val) = inp.expectedWords[i.val]
    rw [hidx, hs₃_out ⟨i.val, hi⟩]
    simpa [UndirectedWordRAMInput.expectedWords] using
      (getElem_countingAugmentWords inp.n inp.inS
        (undirectedScore inp.graph inp.predictedSet) inp.k ⟨i.val, hi⟩).symm
  · rw [hs₃_hdr_reg]
    simp only [UndirectedWordRAMInput.expectedWords, length_countingAugmentWords]
    exact hfitOut.of_le (by omega)

/-- Every undirected input admits a fitting word width above the `logWidth 3 (m + n + 2)`
threshold. -/
theorem inputAdmissible_undirected :
    InputAdmissible (fun _ ↦ UndirectedWordRAMInput.encode)
      (fun inp w ↦ logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :=
  inputAdmissible_of_widthIndependent _ _

/-- **End-to-end Word-RAM formalization of Theorem 1**
(`theorem:greedy-alg-for-simple-variant-of-dsp`, `alg:1`, `main.tex:201-208,250-259,330-359`):
at every word width `w ≥ logWidth 3 (m + n + 2)`, `undirectedProgram` halts in
`≤ 19 * m + 46 * n + 65` instructions returning the indicator list of `inp.outputSet`, which is
nonempty and achieves `(1 - 3ε)`-approximate undirected density. -/
theorem theorem1_wordRAM_end_to_end (inp : UndirectedWordRAMInput)
    {H_opt : Finset (Fin inp.n)} {ε : ℝ} {w : ℕ}
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph inp.graph H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(inp.predictedSet ∩ H_opt) : ℝ))
    (hprec : (#(inp.predictedSet \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hk : inp.k = min inp.n (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ))))
    (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w undirectedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 19 * inp.edges.length + 46 * inp.n + 65) ∧
      inp.outputSet.Nonempty ∧
      (1 - 3 * ε) * subgraphDensity inp.graph H_opt ≤
        subgraphDensity inp.graph inp.outputSet := by
  have hfit : InputFits w inp.encode := inp.inputFits_of_k_le (hk ▸ min_le_left _ _) hw
  have hrun := undirectedProgram_computesListInTime inp w hw hfit
  have hU : IsTopKSubset (undirectedScore inp.graph inp.predictedSet)
      (Finset.univ \ inp.predictedSet)
      (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ)))
      (countingTopK inp.n inp.inS (undirectedScore inp.graph inp.predictedSet) inp.k) := by
    rw [hk]
    exact isTopKSubset_of_min_n inp.inS (undirectedScore inp.graph inp.predictedSet)
  exact ⟨hrun, algorithm1_density_lower inp.graph hε1 hopt hrecall hprec hU⟩

/-- Pure `O(m)` runtime corollary of `theorem1_wordRAM_end_to_end` when `inp.graph` has no
isolated vertices (`n ≤ 2 m`, so `t ≤ 111 * m + 65`). -/
theorem theorem1_wordRAM_time_O_m (inp : UndirectedWordRAMInput)
    {H_opt : Finset (Fin inp.n)} {ε : ℝ} {w : ℕ}
    (hnoiso : ∀ v : Fin inp.n, ∃ u : Fin inp.n, inp.graph.Adj v u)
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph inp.graph H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(inp.predictedSet ∩ H_opt) : ℝ))
    (hprec : (#(inp.predictedSet \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hk : inp.k = min inp.n (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ))))
    (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w undirectedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 111 * inp.edges.length + 65) ∧
      inp.outputSet.Nonempty ∧
      (1 - 3 * ε) * subgraphDensity inp.graph H_opt ≤
        subgraphDensity inp.graph inp.outputSet := by
  obtain ⟨⟨t, hex, ht⟩, hne, hdens⟩ :=
    theorem1_wordRAM_end_to_end inp hε1 hopt hrecall hprec hk hw
  have hnle : inp.n ≤ 2 * inp.edges.length := inp.card_le_two_mul_edges_of_no_isolated hnoiso
  exact ⟨⟨t, hex, by omega⟩, hne, hdens⟩

/-- **End-to-end Word-RAM formalization of Theorem 3** (Main result 2,
`theorem:greedy-alg-for-simple-variant-of-dsp-different-density`, `main.tex:232-239,452-500`):
the exact same deterministic `O(m + n)` program `undirectedProgram` achieves
`(1 - 3 √ε)`-approximate clique density `|E(S)|^2 / |S|`. -/
theorem theorem3_wordRAM_end_to_end (inp : UndirectedWordRAMInput)
    {H_opt : Finset (Fin inp.n)} {ε : ℝ} {w : ℕ}
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph inp.graph H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(inp.predictedSet ∩ H_opt) : ℝ))
    (hprec : (#(inp.predictedSet \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hk : inp.k = min inp.n (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ))))
    (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w undirectedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 19 * inp.edges.length + 46 * inp.n + 65) ∧
      inp.outputSet.Nonempty ∧
      (1 - 3 * Real.sqrt ε) * cliqueDensity inp.graph H_opt ≤
        cliqueDensity inp.graph inp.outputSet := by
  have hfit : InputFits w inp.encode := inp.inputFits_of_k_le (hk ▸ min_le_left _ _) hw
  have hrun := undirectedProgram_computesListInTime inp w hw hfit
  have hU : IsTopKSubset (undirectedScore inp.graph inp.predictedSet)
      (Finset.univ \ inp.predictedSet)
      (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ)))
      (countingTopK inp.n inp.inS (undirectedScore inp.graph inp.predictedSet) inp.k) := by
    rw [hk]
    exact isTopKSubset_of_min_n inp.inS (undirectedScore inp.graph inp.predictedSet)
  exact ⟨hrun, algorithm1_clique_density_lower inp.graph hε1 hopt hrecall hprec hU⟩

/-- Pure `O(m)` runtime corollary of `theorem3_wordRAM_end_to_end` when `inp.graph` has no
isolated vertices (`n ≤ 2 m`, so `t ≤ 111 * m + 65`). -/
theorem theorem3_wordRAM_time_O_m (inp : UndirectedWordRAMInput)
    {H_opt : Finset (Fin inp.n)} {ε : ℝ} {w : ℕ}
    (hnoiso : ∀ v : Fin inp.n, ∃ u : Fin inp.n, inp.graph.Adj v u)
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph inp.graph H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(inp.predictedSet ∩ H_opt) : ℝ))
    (hprec : (#(inp.predictedSet \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hk : inp.k = min inp.n (Nat.floor (ε / (1 - ε) * (#inp.predictedSet : ℝ))))
    (hw : logWidth 3 (inp.edges.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w undirectedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 111 * inp.edges.length + 65) ∧
      inp.outputSet.Nonempty ∧
      (1 - 3 * Real.sqrt ε) * cliqueDensity inp.graph H_opt ≤
        cliqueDensity inp.graph inp.outputSet := by
  obtain ⟨⟨t, hex, ht⟩, hne, hdens⟩ :=
    theorem3_wordRAM_end_to_end inp hε1 hopt hrecall hprec hk hw
  have hnle : inp.n ≤ 2 * inp.edges.length := inp.card_le_two_mul_edges_of_no_isolated hnoiso
  exact ⟨⟨t, hex, by omega⟩, hne, hdens⟩

end UndirectedWordRAM

end Papers.arxiv_2505_12600
