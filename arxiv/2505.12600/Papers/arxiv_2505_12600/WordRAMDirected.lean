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
public import Papers.arxiv_2505_12600.Directed
public import Papers.arxiv_2505_12600.WordRAMTopK
public import Papers.arxiv_2505_12600.WordRAMUndirected

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Linear-Time Word-RAM Algorithm 2: Directed Densest Subgraph (`arXiv:2505.12600`)

This module constructs and verifies a deterministic `O(m + n)` `Cslib.WordRAM` program for
Algorithm 2 (`alg:dds`, `main.tex:403-411`) of Thai Bui, Luan Nguyen, and Hoa T. Vu,
*"Fast and Simple Densest Subgraph with Predictions"* (`arXiv:2505.12600`), establishing an
end-to-end linear-time Word-RAM runtime bound (strictly improving the paper's `O(m + n log n)`
proof sketch via integer counting sort) together with the explicit `(1 - 3 · max ε₁ ε₂)`
approximation guarantee for Theorem 2.

## Main definitions

* `Papers.«arxiv-2505.12600».DirectedWordRAMInput`: directed-graph, predicted-pair, and budget
  input record with word-list encoding `encode`.
* `Papers.«arxiv-2505.12600».directedCode`, `Papers.«arxiv-2505.12600».directedProgram`:
  structured and compiled deterministic `O(m + n)` Word-RAM program for Algorithm 2.

## Main results

* `Papers.«arxiv-2505.12600».directedProgram_computesListInTime`: Algorithm 2 computes the
  concatenated augmented indicator list in at most `19 * m + 92 * n + 125` Word-RAM instructions
  at every fitting word width `w ≥ logWidth 3 (m + n + 2)`.
* `Papers.«arxiv-2505.12600».theorem2_wordRAM_end_to_end`,
  `Papers.«arxiv-2505.12600».theorem2_wordRAM_time_O_m`: end-to-end runtime (`O(m + n)`, and
  `O(m)` without isolated vertices) and `(1 - 3 · max ε₁ ε₂)` approximation for Theorem 2.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset
open Cslib.WordRAM
open Reg

section DirectedWordRAM

/-- Input to the linear-time Word-RAM implementation of Algorithm 2: a directed graph on `Fin n`
given by an arc list `arcs` without duplicate arcs, predicted subsets `S₁, S₂` given by indicators
`inS₁, inS₂ : Fin n → Bool`, and augmentation budgets `k₁, k₂ : ℕ`. -/
structure DirectedWordRAMInput where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Directed arc list of length `m = arcs.length`. -/
  arcs : List (Fin n × Fin n)
  /-- No duplicate directed arcs. -/
  arcs_nodup : arcs.Nodup
  /-- Predicted source-side indicator `S₁ = {v | inS₁ v = true}`. -/
  inS₁ : Fin n → Bool
  /-- Predicted target-side indicator `S₂ = {v | inS₂ v = true}`. -/
  inS₂ : Fin n → Bool
  /-- Source-side augmentation budget `k₁`. -/
  k₁ : ℕ
  /-- Target-side augmentation budget `k₂`. -/
  k₂ : ℕ

/-- Directed graph on `Fin inp.n` determined by `inp.arcs`. -/
def DirectedWordRAMInput.digraph (inp : DirectedWordRAMInput) : Digraph (Fin inp.n) where
  Adj u v := (u, v) ∈ inp.arcs

/-- Decidability of adjacency in `inp.digraph`. -/
instance (inp : DirectedWordRAMInput) : DecidableRel inp.digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ inp.arcs))

/-- Predicted source-side vertex set `S₁`. -/
def DirectedWordRAMInput.predictedSet₁ (inp : DirectedWordRAMInput) : Finset (Fin inp.n) :=
  Finset.univ.filter fun v ↦ inp.inS₁ v = true

/-- Predicted target-side vertex set `S₂`. -/
def DirectedWordRAMInput.predictedSet₂ (inp : DirectedWordRAMInput) : Finset (Fin inp.n) :=
  Finset.univ.filter fun v ↦ inp.inS₂ v = true

/-- Output source-side vertex set `S₁ ∪ U₁` produced by Algorithm 2. -/
def DirectedWordRAMInput.outputSet₁ (inp : DirectedWordRAMInput) : Finset (Fin inp.n) :=
  inp.predictedSet₁ ∪
    countingTopK inp.n inp.inS₁
      (directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₁

/-- Output target-side vertex set `S₂ ∪ U₂` produced by Algorithm 2. -/
def DirectedWordRAMInput.outputSet₂ (inp : DirectedWordRAMInput) : Finset (Fin inp.n) :=
  inp.predictedSet₂ ∪
    countingTopK inp.n inp.inS₂
      (directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₂

/-- Word-list encoding `[n, m, k₁, k₂] ++ inS₁[0..n-1] ++ inS₂[0..n-1] ++ flatPairs arcs`
(length `4 + 2 * n + 2 * m`). -/
def DirectedWordRAMInput.encode (inp : DirectedWordRAMInput) : List ℕ :=
  [inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
    ((List.finRange inp.n).map fun v ↦ if inp.inS₁ v then 1 else 0) ++
    ((List.finRange inp.n).map fun v ↦ if inp.inS₂ v then 1 else 0) ++
    flatPairs inp.arcs

/-- Expected output word list: concatenated `0`/`1` indicator arrays of `outputSet₁` and
`outputSet₂` (total length `2 * n`). -/
def DirectedWordRAMInput.expectedWords (inp : DirectedWordRAMInput) : List ℕ :=
  countingAugmentWords inp.n inp.inS₁
      (directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₁ ++
    countingAugmentWords inp.n inp.inS₂
      (directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₂

/-- Length of `inp.encode` is `4 + 2 * inp.n + 2 * inp.arcs.length`. -/
@[simp]
theorem DirectedWordRAMInput.length_encode (inp : DirectedWordRAMInput) :
    inp.encode.length = 4 + 2 * inp.n + 2 * inp.arcs.length := by
  simp [DirectedWordRAMInput.encode]
  omega

/-- Length of `inp.expectedWords` is `2 * inp.n`. -/
@[simp]
theorem DirectedWordRAMInput.length_expectedWords (inp : DirectedWordRAMInput) :
    inp.expectedWords.length = 2 * inp.n := by
  simp [DirectedWordRAMInput.expectedWords]
  omega

/-- If every vertex in `inp.digraph` is incident to at least one arc, then `n ≤ 2 * m`. -/
theorem DirectedWordRAMInput.card_le_two_mul_arcs_of_no_isolated (inp : DirectedWordRAMInput)
    (hnoiso : ∀ v : Fin inp.n, ∃ u : Fin inp.n, inp.digraph.Adj v u ∨ inp.digraph.Adj u v) :
    inp.n ≤ 2 * inp.arcs.length := by
  let verts : List (Fin inp.n) := inp.arcs.flatMap fun e ↦ [e.1, e.2]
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
  exact hcard.trans ((List.toFinset_card_le verts).trans_eq (length_flatMap_pair inp.arcs))

/-- Automatic `InputFits` certificate whenever `k₁, k₂ ≤ n` and `w ≥ logWidth 3 (m + n + 2)`. -/
theorem DirectedWordRAMInput.inputFits_of_k_le (inp : DirectedWordRAMInput)
    (hk₁ : inp.k₁ ≤ inp.n) (hk₂ : inp.k₂ ≤ inp.n) {w : ℕ}
    (hw : logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w) :
    InputFits w inp.encode := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [inp.length_encode]
    exact fits_of_lt_cube (by omega) hw
  · simp only [DirectedWordRAMInput.encode, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with (((rfl | rfl | rfl | rfl) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | hv
    · exact fits_of_lt_cube (by omega) hw
    · exact fits_of_lt_cube (by omega) hw
    · exact fits_of_lt_cube (by omega) hw
    · exact fits_of_lt_cube (by omega) hw
    · split_ifs <;> exact fits_of_lt_cube (by omega) hw
    · split_ifs <;> exact fits_of_lt_cube (by omega) hw
    · have hlt := mem_flatPairs_lt hv
      exact fits_of_lt_cube (by omega) hw

private theorem directedOutScore_le_n (inp : DirectedWordRAMInput) (v : Fin inp.n) :
    directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v ≤ inp.n := by
  by_cases hv : v ∈ inp.predictedSet₁
  · rw [directedOutScore_of_mem _ hv]; exact Nat.zero_le _
  · rw [directedOutScore_of_not_mem _ hv]
    exact (card_le_univ _).trans_eq (Fintype.card_fin inp.n)

private theorem directedInScore_le_n (inp : DirectedWordRAMInput) (v : Fin inp.n) :
    directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v ≤ inp.n := by
  by_cases hv : v ∈ inp.predictedSet₂
  · rw [directedInScore_of_mem _ hv]; exact Nat.zero_le _
  · rw [directedInScore_of_not_mem _ hv]
    exact (card_le_univ _).trans_eq (Fintype.card_fin inp.n)

private def directedPartialOutScore (n : ℕ) (arcs : List (Fin n × Fin n))
    (inS₁ inS₂ : Fin n → Bool) (i : ℕ) (v : Fin n) : ℕ :=
  ((arcs.take i).filter fun e ↦ e.1 = v ∧ inS₁ v = false ∧ inS₂ e.2 = true).length

private def directedPartialInScore (n : ℕ) (arcs : List (Fin n × Fin n))
    (inS₁ inS₂ : Fin n → Bool) (i : ℕ) (v : Fin n) : ℕ :=
  ((arcs.take i).filter fun e ↦ e.2 = v ∧ inS₂ v = false ∧ inS₁ e.1 = true).length

private theorem directedPartialOutScore_full (inp : DirectedWordRAMInput) (v : Fin inp.n) :
    directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ inp.arcs.length v =
      directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v := by
  unfold directedPartialOutScore
  rw [List.take_length]
  by_cases hv : inp.inS₁ v = true
  · have hmem : v ∈ inp.predictedSet₁ := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [directedOutScore_of_mem _ hmem]
    have hempty : (inp.arcs.filter fun e ↦
        e.1 = v ∧ inp.inS₁ v = false ∧ inp.inS₂ e.2 = true) = [] := by
      rw [List.filter_eq_nil_iff]; intro e _; simp [hv]
    rw [hempty, List.length_nil]
  · have hfalse : inp.inS₁ v = false := Bool.eq_false_iff.mpr hv
    have hnotmem : v ∉ inp.predictedSet₁ := fun h ↦ hv (mem_filter.mp h).2
    rw [directedOutScore_of_not_mem _ hnotmem]
    let P : Fin inp.n × Fin inp.n → Bool := fun e ↦
      decide (e.1 = v ∧ inp.inS₁ v = false ∧ inp.inS₂ e.2 = true)
    let L : List (Fin inp.n) := (inp.arcs.filter P).map Prod.snd
    have hmap_id : L.map (fun u ↦ (v, u)) = inp.arcs.filter P := by
      simp only [L, List.map_map]
      conv_rhs => rw [← List.map_id (inp.arcs.filter P)]
      refine List.map_congr_left fun e he ↦ ?_
      have hPe : e.1 = v ∧ inp.inS₁ v = false ∧ inp.inS₂ e.2 = true := by
        simpa only [P, decide_eq_true_eq] using (List.mem_filter.mp he).2
      exact Prod.ext hPe.1.symm rfl
    have hnodup_L : L.Nodup :=
      List.Nodup.of_map (fun u ↦ (v, u)) (hmap_id ▸ inp.arcs_nodup.sublist List.filter_sublist)
    have htoFinset : L.toFinset = inp.predictedSet₂.filter (inp.digraph.Adj v) := by
      ext u
      rw [List.mem_toFinset, Finset.mem_filter, DirectedWordRAMInput.predictedSet₂,
        Finset.mem_filter]
      simp only [L, List.mem_map, List.mem_filter, P, decide_eq_true_eq, Finset.mem_univ, true_and,
        DirectedWordRAMInput.digraph]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨he, rfl, _, hb⟩, rfl⟩; exact ⟨hb, he⟩
      · rintro ⟨hu, hvu⟩; exact ⟨(v, u), ⟨hvu, rfl, hfalse, hu⟩, rfl⟩
    have hcard := List.toFinset_card_of_nodup hnodup_L
    rw [htoFinset] at hcard
    simpa [L, P] using hcard.symm

private theorem directedPartialInScore_full (inp : DirectedWordRAMInput) (v : Fin inp.n) :
    directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ inp.arcs.length v =
      directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v := by
  unfold directedPartialInScore
  rw [List.take_length]
  by_cases hv : inp.inS₂ v = true
  · have hmem : v ∈ inp.predictedSet₂ := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [directedInScore_of_mem _ hmem]
    have hempty : (inp.arcs.filter fun e ↦
        e.2 = v ∧ inp.inS₂ v = false ∧ inp.inS₁ e.1 = true) = [] := by
      rw [List.filter_eq_nil_iff]; intro e _; simp [hv]
    rw [hempty, List.length_nil]
  · have hfalse : inp.inS₂ v = false := Bool.eq_false_iff.mpr hv
    have hnotmem : v ∉ inp.predictedSet₂ := fun h ↦ hv (mem_filter.mp h).2
    rw [directedInScore_of_not_mem _ hnotmem]
    let P : Fin inp.n × Fin inp.n → Bool := fun e ↦
      decide (e.2 = v ∧ inp.inS₂ v = false ∧ inp.inS₁ e.1 = true)
    let L : List (Fin inp.n) := (inp.arcs.filter P).map Prod.fst
    have hmap_id : L.map (fun u ↦ (u, v)) = inp.arcs.filter P := by
      simp only [L, List.map_map]
      conv_rhs => rw [← List.map_id (inp.arcs.filter P)]
      refine List.map_congr_left fun e he ↦ ?_
      have hPe : e.2 = v ∧ inp.inS₂ v = false ∧ inp.inS₁ e.1 = true := by
        simpa only [P, decide_eq_true_eq] using (List.mem_filter.mp he).2
      exact Prod.ext rfl hPe.1.symm
    have hnodup_L : L.Nodup :=
      List.Nodup.of_map (fun u ↦ (u, v)) (hmap_id ▸ inp.arcs_nodup.sublist List.filter_sublist)
    have htoFinset : L.toFinset = inp.predictedSet₁.filter (fun u ↦ inp.digraph.Adj u v) := by
      ext u
      rw [List.mem_toFinset, Finset.mem_filter, DirectedWordRAMInput.predictedSet₁,
        Finset.mem_filter]
      simp only [L, List.mem_map, List.mem_filter, P, decide_eq_true_eq, Finset.mem_univ, true_and,
        DirectedWordRAMInput.digraph]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨he, rfl, _, ha⟩, rfl⟩; exact ⟨ha, he⟩
      · rintro ⟨hu, huv⟩; exact ⟨(u, v), ⟨huv, rfl, hfalse, hu⟩, rfl⟩
    have hcard := List.toFinset_card_of_nodup hnodup_L
    rw [htoFinset] at hcard
    simpa [L, P] using hcard.symm

private theorem directedPartialOutScore_le_n (inp : DirectedWordRAMInput) (i : ℕ) (v : Fin inp.n) :
    directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v ≤ inp.n := by
  have hle : directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v ≤
      directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ inp.arcs.length v := by
    unfold directedPartialOutScore
    rw [List.take_length]
    exact (List.Sublist.filter _ (List.take_sublist i inp.arcs)).length_le
  rw [directedPartialOutScore_full] at hle
  exact hle.trans (directedOutScore_le_n inp v)

private theorem directedPartialInScore_le_n (inp : DirectedWordRAMInput) (i : ℕ) (v : Fin inp.n) :
    directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v ≤ inp.n := by
  have hle : directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v ≤
      directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ inp.arcs.length v := by
    unfold directedPartialInScore
    rw [List.take_length]
    exact (List.Sublist.filter _ (List.take_sublist i inp.arcs)).length_le
  rw [directedPartialInScore_full] at hle
  exact hle.trans (directedInScore_le_n inp v)

private theorem directedPartialOutScore_succ {n : ℕ} (arcs : List (Fin n × Fin n))
    (inS₁ inS₂ : Fin n → Bool) {i : ℕ} (hi : i < arcs.length) (v : Fin n) :
    directedPartialOutScore n arcs inS₁ inS₂ (i + 1) v =
      directedPartialOutScore n arcs inS₁ inS₂ i v +
        if arcs[i].1 = v ∧ inS₁ v = false ∧ inS₂ arcs[i].2 = true then 1 else 0 := by
  unfold directedPartialOutScore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  by_cases h : arcs[i].1 = v ∧ inS₁ v = false ∧ inS₂ arcs[i].2 = true <;> simp [h]

private theorem directedPartialInScore_succ {n : ℕ} (arcs : List (Fin n × Fin n))
    (inS₁ inS₂ : Fin n → Bool) {i : ℕ} (hi : i < arcs.length) (v : Fin n) :
    directedPartialInScore n arcs inS₁ inS₂ (i + 1) v =
      directedPartialInScore n arcs inS₁ inS₂ i v +
        if arcs[i].2 = v ∧ inS₂ v = false ∧ inS₁ arcs[i].1 = true then 1 else 0 := by
  unfold directedPartialInScore
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  by_cases h : arcs[i].2 = v ∧ inS₂ v = false ∧ inS₁ arcs[i].1 = true <;> simp [h]

private def directedInit : Code .standard 24 := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rOne;
  rAddr ← #2;
  rM ← *rAddr;
  rAddr ← #3;
  rK ← *rAddr;
  rAddr ← #4;
  rK2 ← *rAddr;
  rInS ← #5;
  rInS2 ← rInS + rN;
  rEdges ← rInS2 + rN;
  rScore ← *rZero;
  rScore ← rScore + rOne;
  rScore2 ← rScore + rN;
  rOutHdr ← rScore2 + rN;
  rTmp ← rN + rN;
  *rOutHdr ← rTmp;
  rOut ← rOutHdr + rOne;
  rWork ← rOut + rTmp ]

private def directedScoreLoad : Code .standard 24 := ram[
  rAddr ← rIdx + rIdx;
  rAddr ← rAddr + rEdges;
  rVal ← *rAddr;
  rAddr ← rAddr + rOne;
  rKey ← *rAddr;
  rAddr ← rInS + rVal;
  rAcc ← *rAddr;
  rAddr ← rInS2 + rKey;
  rTmp ← *rAddr ]

private def directedScoreUpdate : Code .standard 24 := ram[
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
      rAddr ← rScore2 + rKey;
      rTmp ← *rAddr;
      rTmp ← rTmp + rOne;
      *rAddr ← rTmp
    ] else [
      rAddr ← rZero
    ]
  ] ]

private def directedScoreBody : Code .standard 24 :=
  directedScoreLoad.seq <| directedScoreUpdate.seq (ram[ rIdx ← rIdx + rOne ])

private def directedScoreLoop : Code .standard 24 :=
  .seq (ram[ rIdx ← #0 ]) (.loop (.lt rIdx rM) directedScoreBody)

private def directedSwitch : Code .standard 24 := ram[
  rK ← rK2;
  rInS ← rInS2;
  rScore ← rScore2;
  rOut ← rOut + rN;
  rTmp ← rN + rN;
  rTmp ← rTmp + rTmp;
  rWork ← rWork + rTmp;
  rTmp ← #4;
  rWork ← rWork + rTmp ]

/-- Complete structured deterministic `O(m + n)` Word-RAM code for Algorithm 2. -/
def directedCode : Code .standard 24 :=
  directedInit.seq <| directedScoreLoop.seq <|
    topKAugmentCode.seq <| directedSwitch.seq topKAugmentCode

/-- Compiled deterministic `O(m + n)` Word-RAM program for Algorithm 2, halting with `rOutHdr`. -/
def directedProgram : Program .standard 24 :=
  directedCode.program rOutHdr

/-- `directedCode` does not read the machine word width. -/
theorem not_readsWidth_directedCode : ¬directedCode.ReadsWidth := by
  simp only [directedCode, Code.ReadsWidth, not_or]
  exact ⟨by decide, by decide, not_readsWidth_topKAugmentCode, by decide,
    not_readsWidth_topKAugmentCode⟩

/-- `directedProgram` does not read the machine word width. -/
theorem not_readsWidth_directedProgram : ¬directedProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_directedCode rOutHdr

/-- `directedCode` is deterministic (`rand`-free). -/
theorem isRandFree_directedCode : directedCode.IsRandFree := by
  simp only [directedCode, Code.IsRandFree]
  exact ⟨by decide, by decide, isRandFree_topKAugmentCode, by decide,
    isRandFree_topKAugmentCode⟩

/-- `directedProgram` is deterministic (`rand`-free). -/
theorem isRandFree_directedProgram : directedProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_directedCode

private theorem directedScoreUpdate_spec {w n scoreB i : ℕ}
    (inp : DirectedWordRAMInput) (hn_eq : inp.n = n)
    (hi : i < inp.arcs.length)
    (hfitSc : Fits w (scoreB + 2 * n))
    {y : Data 24}
    (hr0 : y.regs rZero = 0) (hr1 : y.regs rOne = 1)
    (hrSc1 : y.regs rScore = scoreB) (hrSc2 : y.regs rScore2 = scoreB + n)
    (hrVal : y.regs rVal = inp.arcs[i].1.val) (hrKey : y.regs rKey = inp.arcs[i].2.val)
    (hrAcc : y.regs rAcc = if inp.inS₁ inp.arcs[i].1 then 1 else 0)
    (hrTmp : y.regs rTmp = if inp.inS₂ inp.arcs[i].2 then 1 else 0)
    (hmemSc1 : ∀ v : Fin inp.n, y.mem (scoreB + v.val) =
      directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v)
    (hmemSc2 : ∀ v : Fin inp.n, y.mem (scoreB + n + v.val) =
      directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v) :
    ∃ z, ExecWithin w directedScoreUpdate y z 7 ∧
      (∀ r : Fin 24, r.val ≤ 12 ∨ 18 ≤ r.val → z.regs r = y.regs r) ∧
      (∀ v : Fin inp.n, z.mem (scoreB + v.val) =
        directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ (i + 1) v) ∧
      (∀ v : Fin inp.n, z.mem (scoreB + n + v.val) =
        directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ (i + 1) v) ∧
      (∀ a, ¬(scoreB ≤ a ∧ a < scoreB + 2 * n) → z.mem a = y.mem a) := by
  set u := inp.arcs[i].1
  set v := inp.arcs[i].2
  have hu_lt : u.val < n := hn_eq ▸ u.isLt
  have hv_lt : v.val < n := hn_eq ▸ v.isLt
  cases hcu : inp.inS₁ u <;> cases hcv : inp.inS₂ v
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    apply WP.exists_execWithin
    unfold directedScoreUpdate
    wram_exec [hr0, hrAcc, hrTmp]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun a _ ↦ by wram_simp⟩
    · have hne : r ≠ rAddr := by rintro rfl; exact absurd hr (by decide)
      wram_simp [hne]
    · wram_simp [hmemSc1 q, directedPartialOutScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].1 = q ∧ inp.inS₁ q = false ∧ inp.inS₂ inp.arcs[i].2 = true) :=
        fun h ↦ Bool.false_ne_true (hcv.symm.trans h.2.2)
      simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [hmemSc2 q, directedPartialInScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].2 = q ∧ inp.inS₂ q = false ∧ inp.inS₁ inp.arcs[i].1 = true) :=
        fun h ↦ Bool.false_ne_true (hcu.symm.trans h.2.2)
      simp only [hf, ↓reduceIte, Nat.add_zero]
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    have hread : y.mem (scoreB + u.val) =
        directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i u := hmemSc1 u
    have hsucc_u : directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i u + 1 ≤ n := by
      have h1 := directedPartialOutScore_succ inp.arcs inp.inS₁ inp.inS₂ hi u
      have h2 := directedPartialOutScore_le_n inp (i + 1) u
      have ht : inp.arcs[i].1 = u ∧ inp.inS₁ u = false ∧ inp.inS₂ inp.arcs[i].2 = true :=
        ⟨rfl, hcu, hcv⟩
      simp only [ht, and_self, ↓reduceIte] at h1
      omega
    apply WP.exists_execWithin
    unfold directedScoreUpdate
    wram_exec [hr0, hr1, hrSc1, hrVal, hrAcc, hrTmp, hread]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun a ha ↦ ?_⟩
    · have hne : r ≠ rAddr ∧ r ≠ rTmp := ⟨by rintro rfl; exact absurd hr (by decide),
        by rintro rfl; exact absurd hr (by decide)⟩
      wram_simp [hne.1, hne.2]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [directedPartialOutScore_succ _ _ _ hi q]
      by_cases hqu : q = u
      · subst hqu
        rw [Function.update_self]
        have ht : inp.arcs[i].1 = u ∧ inp.inS₁ u = false ∧ inp.inS₂ inp.arcs[i].2 = true :=
          ⟨rfl, hcu, hcv⟩
        simp only [ht, and_self, ↓reduceIte]
      · rw [Function.update_of_ne (fun h ↦ hqu (Fin.ext (by omega))), hmemSc1 q]
        have hf : ¬(inp.arcs[i].1 = q ∧ inp.inS₁ q = false ∧ inp.inS₂ inp.arcs[i].2 = true) :=
          fun h ↦ hqu h.1.symm
        simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hmemSc2 q, directedPartialInScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].2 = q ∧ inp.inS₂ q = false ∧ inp.inS₁ inp.arcs[i].1 = true) :=
        fun h ↦ Bool.false_ne_true (hcu.symm.trans h.2.2)
      simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [Bool.false_eq_true, ↓reduceIte] at hrAcc hrTmp
    have hread : y.mem (scoreB + n + v.val) =
        directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v := hmemSc2 v
    have hsucc_v : directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v + 1 ≤ n := by
      have h1 := directedPartialInScore_succ inp.arcs inp.inS₁ inp.inS₂ hi v
      have h2 := directedPartialInScore_le_n inp (i + 1) v
      have ht : inp.arcs[i].2 = v ∧ inp.inS₂ v = false ∧ inp.inS₁ inp.arcs[i].1 = true :=
        ⟨rfl, hcv, hcu⟩
      simp only [ht, and_self, ↓reduceIte] at h1
      omega
    apply WP.exists_execWithin
    unfold directedScoreUpdate
    wram_exec [hr0, hr1, hrSc2, hrKey, hrAcc, hrTmp, hread]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun a ha ↦ ?_⟩
    · have hne : r ≠ rAddr ∧ r ≠ rTmp := ⟨by rintro rfl; exact absurd hr (by decide),
        by rintro rfl; exact absurd hr (by decide)⟩
      wram_simp [hne.1, hne.2]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by have := q.isLt; omega), hmemSc1 q,
        directedPartialOutScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].1 = q ∧ inp.inS₁ q = false ∧ inp.inS₂ inp.arcs[i].2 = true) :=
        fun h ↦ Bool.false_ne_true (hcv.symm.trans h.2.2)
      simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      rw [directedPartialInScore_succ _ _ _ hi q]
      by_cases hqv : q = v
      · subst hqv
        rw [Function.update_self]
        have ht : inp.arcs[i].2 = v ∧ inp.inS₂ v = false ∧ inp.inS₁ inp.arcs[i].1 = true :=
          ⟨rfl, hcv, hcu⟩
        simp only [ht, and_self, ↓reduceIte]
      · rw [Function.update_of_ne (fun h ↦ hqv (Fin.ext (by omega))), hmemSc2 q]
        have hf : ¬(inp.arcs[i].2 = q ∧ inp.inS₂ q = false ∧ inp.inS₁ inp.arcs[i].1 = true) :=
          fun h ↦ hqv h.1.symm
        simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [Data.set_mem, Data.write_mem]
      exact Function.update_of_ne (by omega) _ _
  · rw [hcu] at hrAcc; rw [hcv] at hrTmp
    simp only [↓reduceIte] at hrAcc hrTmp
    apply WP.exists_execWithin
    unfold directedScoreUpdate
    wram_exec [hr0, hrAcc, hrTmp]
    refine ⟨fun r hr ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun a _ ↦ by wram_simp⟩
    · have hne : r ≠ rAddr := by rintro rfl; exact absurd hr (by decide)
      wram_simp [hne]
    · wram_simp [hmemSc1 q, directedPartialOutScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].1 = q ∧ inp.inS₁ q = false ∧ inp.inS₂ inp.arcs[i].2 = true) := by
        rintro ⟨rfl, h1, _⟩; exact Bool.false_ne_true (h1.symm.trans hcu)
      simp only [hf, ↓reduceIte, Nat.add_zero]
    · wram_simp [hmemSc2 q, directedPartialInScore_succ _ _ _ hi q]
      have hf : ¬(inp.arcs[i].2 = q ∧ inp.inS₂ q = false ∧ inp.inS₁ inp.arcs[i].1 = true) := by
        rintro ⟨rfl, h1, _⟩; exact Bool.false_ne_true (h1.symm.trans hcv)
      simp only [hf, ↓reduceIte, Nat.add_zero]

private theorem directedScoreLoop_spec {w : ℕ} (inp : DirectedWordRAMInput)
    (hw : logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w)
    {x : Data 24}
    (hr0 : x.regs rZero = 0) (hr1 : x.regs rOne = 1)
    (hrM : x.regs rM = inp.arcs.length)
    (hrInS1 : x.regs rInS = 5) (hrInS2 : x.regs rInS2 = 5 + inp.n)
    (hrEdges : x.regs rEdges = 5 + 2 * inp.n)
    (hrSc1 : x.regs rScore = 5 + 2 * inp.n + 2 * inp.arcs.length)
    (hrSc2 : x.regs rScore2 = 5 + 3 * inp.n + 2 * inp.arcs.length)
    (hmemInS1 : ∀ v : Fin inp.n, x.mem (5 + v.val) = if inp.inS₁ v then 1 else 0)
    (hmemInS2 : ∀ v : Fin inp.n, x.mem (5 + inp.n + v.val) = if inp.inS₂ v then 1 else 0)
    (hmemE1 : ∀ i (hi : i < inp.arcs.length),
      x.mem (5 + 2 * inp.n + 2 * i) = inp.arcs[i].1.val)
    (hmemE2 : ∀ i (hi : i < inp.arcs.length),
      x.mem (5 + 2 * inp.n + 2 * i + 1) = inp.arcs[i].2.val)
    (hmemSc10 : ∀ v : Fin inp.n, x.mem (5 + 2 * inp.n + 2 * inp.arcs.length + v.val) = 0)
    (hmemSc20 : ∀ v : Fin inp.n, x.mem (5 + 3 * inp.n + 2 * inp.arcs.length + v.val) = 0) :
    ∃ y, ExecWithin w directedScoreLoop x y (inp.arcs.length * 19 + 3) ∧
      (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
      (∀ v : Fin inp.n, y.mem (5 + 2 * inp.n + 2 * inp.arcs.length + v.val) =
        directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v) ∧
      (∀ v : Fin inp.n, y.mem (5 + 3 * inp.n + 2 * inp.arcs.length + v.val) =
        directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂ v) ∧
      (∀ a, ¬(5 + 2 * inp.n + 2 * inp.arcs.length ≤ a ∧
          a < 5 + 4 * inp.n + 2 * inp.arcs.length) → y.mem a = x.mem a) := by
  set n := inp.n
  set m := inp.arcs.length
  set wb := 5 + 2 * n + 2 * m
  have hfitMax : Fits w (wb + 2 * n) := fits_of_lt_cube (by omega) hw
  let P (i : ℕ) (y : Data 24) : Prop :=
    (∀ r : Fin 24, r.val ≤ 11 ∨ 18 ≤ r.val → y.regs r = x.regs r) ∧
    (∀ v : Fin inp.n, y.mem (wb + v.val) =
      directedPartialOutScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v) ∧
    (∀ v : Fin inp.n, y.mem (wb + n + v.val) =
      directedPartialInScore inp.n inp.arcs inp.inS₁ inp.inS₂ i v) ∧
    (∀ a, ¬(wb ≤ a ∧ a < wb + 2 * n) → y.mem a = x.mem a)
  have hbody (y : Data 24) (hy : P (y.regs rIdx) y) (hi : y.regs rIdx < m) :
      ∃ z, ExecWithin w directedScoreBody y z 17 ∧ P (y.regs rIdx + 1) z ∧
        z.regs rIdx = y.regs rIdx + 1 := by
    obtain ⟨hreg, hsc1, hsc2, hfr⟩ := hy
    generalize hidx : y.regs rIdx = i at hi hsc1 hsc2 ⊢
    have hy0 : y.regs rZero = 0 := (hreg rZero (by decide)).trans hr0
    have hy1 : y.regs rOne = 1 := (hreg rOne (by decide)).trans hr1
    have hyInS1 : y.regs rInS = 5 := (hreg rInS (by decide)).trans hrInS1
    have hyInS2 : y.regs rInS2 = 5 + n := (hreg rInS2 (by decide)).trans hrInS2
    have hyEdges : y.regs rEdges = 5 + 2 * n := (hreg rEdges (by decide)).trans hrEdges
    have hySc1 : y.regs rScore = wb := (hreg rScore (by decide)).trans hrSc1
    have hySc2 : y.regs rScore2 = wb + n := by
      have := (hreg rScore2 (by decide)).trans hrSc2; omega
    have hread1 : y.mem (i + i + (5 + 2 * n)) = inp.arcs[i].1.val := by
      have : i + i + (5 + 2 * n) = 5 + 2 * n + 2 * i := by omega
      rw [this, hfr _ (by omega)]; exact hmemE1 i hi
    have hread2 : y.mem (i + i + (5 + 2 * n) + 1) = inp.arcs[i].2.val := by
      have : i + i + (5 + 2 * n) + 1 = 5 + 2 * n + 2 * i + 1 := by omega
      rw [this, hfr _ (by omega)]; exact hmemE2 i hi
    have hreadInU : y.mem (5 + inp.arcs[i].1.val) = if inp.inS₁ inp.arcs[i].1 then 1 else 0 := by
      rw [hfr _ (by have := inp.arcs[i].1.isLt; omega)]; exact hmemInS1 _
    have hreadInV : y.mem (5 + n + inp.arcs[i].2.val) =
        if inp.inS₂ inp.arcs[i].2 then 1 else 0 := by
      rw [hfr _ (by have := inp.arcs[i].2.isLt; omega)]; exact hmemInS2 _
    have hu_lt : inp.arcs[i].1.val < n := inp.arcs[i].1.isLt
    have hv_lt : inp.arcs[i].2.val < n := inp.arcs[i].2.isLt
    have hload : ∃ s₁, ExecWithin w directedScoreLoad y s₁ 9 ∧
        (∀ r : Fin 24, r.val ≤ 12 ∨ 18 ≤ r.val → s₁.regs r = y.regs r) ∧
        s₁.regs rVal = inp.arcs[i].1.val ∧ s₁.regs rKey = inp.arcs[i].2.val ∧
        s₁.regs rAcc = (if inp.inS₁ inp.arcs[i].1 then 1 else 0) ∧
        s₁.regs rTmp = (if inp.inS₂ inp.arcs[i].2 then 1 else 0) ∧ s₁.mem = y.mem := by
      apply WP.exists_execWithin
      unfold directedScoreLoad
      wram_exec [hidx, hy1, hyInS1, hyInS2, hyEdges, hread1, hread2, hreadInU, hreadInV]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
      have hne : r ≠ rAddr ∧ r ≠ rVal ∧ r ≠ rKey ∧ r ≠ rAcc ∧ r ≠ rTmp := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hr (by decide)
      wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    obtain ⟨s₁, hs₁_ex, hs₁_reg, hs₁_val, hs₁_key, hs₁_acc, hs₁_tmp, hs₁_mem⟩ := hload
    obtain ⟨s₂, hs₂_ex, hs₂_reg, hs₂_sc1, hs₂_sc2, hs₂_fr⟩ :=
      directedScoreUpdate_spec inp rfl hi hfitMax
        ((hs₁_reg rZero (by decide)).trans hy0) ((hs₁_reg rOne (by decide)).trans hy1)
        ((hs₁_reg rScore (by decide)).trans hySc1) ((hs₁_reg rScore2 (by decide)).trans hySc2)
        hs₁_val hs₁_key hs₁_acc hs₁_tmp (fun q ↦ hs₁_mem ▸ hsc1 q) (fun q ↦ hs₁_mem ▸ hsc2 q)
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
    refine ⟨z, ?_, ⟨hz_reg, fun q ↦ hz_mem ▸ hs₂_sc1 q, fun q ↦ hz_mem ▸ hs₂_sc2 q,
      fun a ha ↦ ?_⟩, hz_idx⟩
    · unfold directedScoreBody
      exact (hs₁_ex.seq (hs₂_ex.seq hz_ex)).mono (by omega)
    · exact hz_mem ▸ (hs₂_fr a ha).trans (hs₁_mem ▸ hfr a ha)
  let x₀ := x.set rIdx 0
  have hx₀ : P (x₀.regs rIdx) x₀ := by
    refine ⟨fun r hr ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun _ _ ↦ rfl⟩
    · have hne : r ≠ rIdx := by rintro rfl; exact absurd hr (by decide)
      simp [x₀, hne]
    · simpa [x₀, directedPartialOutScore] using hmemSc10 v
    · have haddr : wb + n + v.val = 5 + 3 * n + 2 * m + v.val := by omega
      simpa [x₀, haddr, directedPartialInScore] using hmemSc20 v
  have hinit : ExecWithin (B := .standard) w (ram[ rIdx ← #0 ]) x x₀ 1 := by wram_exec
  obtain ⟨y, hy_ex, ⟨hreg, hsc1, hsc2, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy ↦ (hy.1 rM (by decide)).trans hrM) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy_ex).mono (by simp [x₀]; omega), hreg, fun v ↦ ?_, fun v ↦ ?_,
    fun a ha ↦ hfr a (by omega)⟩
  · rw [hsc1 v, directedPartialOutScore_full]
  · have haddr : 5 + 3 * n + 2 * m + v.val = wb + n + v.val := by omega
    rw [haddr, hsc2 v, directedPartialInScore_full]

/-- **Linear-time Word-RAM correctness of Algorithm 2** (`alg:dds`, `main.tex:403-411`):
`directedProgram` computes `inp.expectedWords` in at most `19 * m + 92 * n + 125` instructions
at every fitting word width `w ≥ logWidth 3 (m + n + 2)`. -/
theorem directedProgram_computesListInTime :
    directedProgram.ComputesListInTime (fun _ ↦ DirectedWordRAMInput.encode)
      (fun inp _ ↦ 19 * inp.arcs.length + 92 * inp.n + 125)
      (fun inp w ↦ logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w)
      DirectedWordRAMInput.expectedWords := by
  refine (Code.computesListInTime_program
    (time := fun inp _ ↦ 19 * inp.arcs.length + 92 * inp.n + 124)
    directedCode rOutHdr fun inp w hw _ ↦ ?_).mono
    (fun _ _ ↦ by omega) (fun _ _ h ↦ h)
  set n := inp.n
  set m := inp.arcs.length
  set wb := 5 + 2 * n + 2 * m
  set out1B := wb + 2 * n + 1
  set out2B := wb + 3 * n + 1
  set work1B := wb + 4 * n + 1
  set work2B := wb + 8 * n + 5
  have hfitWork2 : Fits w (work2B + 4 * n + 4) := fits_of_lt_cube (by omega) hw
  have hfitWork1 : Fits w (work1B + 4 * n + 4) := hfitWork2.of_le (by omega)
  have hfitInS1 : Fits w (5 + n) := hfitWork2.of_le (by omega)
  have hfitInS2 : Fits w (5 + n + n) := hfitWork2.of_le (by omega)
  have hfitSc1 : Fits w (wb + n) := hfitWork2.of_le (by omega)
  have hfitSc2 : Fits w (wb + n + n) := hfitWork2.of_le (by omega)
  have hfitOut1 : Fits w (out1B + n) := hfitWork2.of_le (by omega)
  have hfitOut2 : Fits w (out2B + n) := hfitWork2.of_le (by omega)
  let x₀ : Data 24 := Data.init inp.encode
  have hlen : x₀.mem 0 = 4 + 2 * n + 2 * m := by simp [x₀, inp.length_encode, n, m]
  have hm1 : x₀.mem 1 = n := by
    simp [x₀, DirectedWordRAMInput.encode, List.getD_eq_getElem?_getD, n]
  have hm2 : x₀.mem 2 = m := by
    simp [x₀, DirectedWordRAMInput.encode, List.getD_eq_getElem?_getD, m]
  have hm3 : x₀.mem 3 = inp.k₁ := by
    simp [x₀, DirectedWordRAMInput.encode, List.getD_eq_getElem?_getD]
  have hm4 : x₀.mem 4 = inp.k₂ := by
    simp [x₀, DirectedWordRAMInput.encode, List.getD_eq_getElem?_getD]
  have hmInS1 : ∀ v : Fin inp.n, x₀.mem (5 + v.val) = if inp.inS₁ v then 1 else 0 := by
    intro v
    have hidx : 5 + v.val = (4 + v.val) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt1 : 4 + v.val < ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length := by
      simp; omega
    have hlt2 : 4 + v.val < ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0)).length := by
      simp; omega
    simp only [DirectedWordRAMInput.encode, List.getElem?_append_left hlt1,
      List.getElem?_append_left hlt2]
    rw [List.getElem?_append_right (by simp)]
    simp [v.isLt]
  have hmInS2 : ∀ v : Fin inp.n, x₀.mem (5 + n + v.val) = if inp.inS₂ v then 1 else 0 := by
    intro v
    have hidx : 5 + n + v.val = (4 + n + v.val) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt1 : 4 + n + v.val < ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length := by
      simp; omega
    have hge2 : ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0)).length ≤
        4 + n + v.val := by simp; omega
    simp only [DirectedWordRAMInput.encode, List.getElem?_append_left hlt1,
      List.getElem?_append_right hge2]
    have hsub : 4 + n + v.val - ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0)).length = v.val := by
      simp; omega
    rw [hsub]
    simp [v.isLt]
  have hmE1 : ∀ i (hi : i < m), x₀.mem (5 + 2 * n + 2 * i) = inp.arcs[i].1.val := by
    intro i hi
    have hidx : 5 + 2 * n + 2 * i = (4 + 2 * n + 2 * i) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hge : ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length ≤
        4 + 2 * n + 2 * i := by simp; omega
    simp only [DirectedWordRAMInput.encode, List.getElem?_append_right hge]
    have hsub : 4 + 2 * n + 2 * i - ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length = 2 * i := by
      simp; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [length_flatPairs]; omega)]
    exact congrArg (Option.getD · 0) (congrArg some (getElem_flatPairs_even inp.arcs hi))
  have hmE2 : ∀ i (hi : i < m), x₀.mem (5 + 2 * n + 2 * i + 1) = inp.arcs[i].2.val := by
    intro i hi
    have hidx : 5 + 2 * n + 2 * i + 1 = (4 + 2 * n + 2 * i + 1) + 1 := by omega
    rw [hidx, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hge : ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length ≤
        4 + 2 * n + 2 * i + 1 := by simp; omega
    simp only [DirectedWordRAMInput.encode, List.getElem?_append_right hge]
    have hsub : 4 + 2 * n + 2 * i + 1 - ([inp.n, inp.arcs.length, inp.k₁, inp.k₂] ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₁ u then 1 else 0) ++
        ((List.finRange inp.n).map fun u ↦ if inp.inS₂ u then 1 else 0)).length = 2 * i + 1 := by
      simp; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [length_flatPairs]; omega)]
    exact congrArg (Option.getD · 0) (congrArg some (getElem_flatPairs_odd inp.arcs hi))
  have hmZero : ∀ a, wb ≤ a → x₀.mem a = 0 := by
    intro a ha
    have ha' : a = (a - 1) + 1 := by omega
    rw [ha', Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [inp.length_encode]; omega)]
    rfl
  -- Step 1: Initialization.
  have hinit : ∃ s₁, ExecWithin w directedInit x₀ s₁ 20 ∧
      s₁.regs rZero = 0 ∧ s₁.regs rOne = 1 ∧ s₁.regs rN = n ∧ s₁.regs rM = m ∧
      s₁.regs rK = inp.k₁ ∧ s₁.regs rK2 = inp.k₂ ∧ s₁.regs rInS = 5 ∧
      s₁.regs rInS2 = 5 + n ∧ s₁.regs rEdges = 5 + 2 * n ∧
      s₁.regs rScore = wb ∧ s₁.regs rScore2 = wb + n ∧ s₁.regs rOutHdr = wb + 2 * n ∧
      s₁.regs rOut = out1B ∧ s₁.regs rWork = work1B ∧ s₁.mem (wb + 2 * n) = 2 * n ∧
      (∀ a, a ≠ wb + 2 * n → s₁.mem a = x₀.mem a) := by
    apply WP.exists_execWithin
    unfold directedInit
    wram_exec [hlen, hm1, hm2, hm3, hm4]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp [wb]; omega,
      by wram_simp [wb]; omega, by wram_simp [wb]; omega, by wram_simp [out1B, wb]; omega,
      by wram_simp [work1B, out1B, wb]; omega,
      by wram_simp [Data.set_mem, Data.write_mem, wb];
         have : 4 + 2 * n + 2 * m + 1 + n + n = 5 + 2 * n + 2 * m + 2 * n := by omega
         rw [this, Function.update_self]; omega,
      fun a ha ↦ by wram_simp [Data.set_mem, Data.write_mem];
                    exact Function.update_of_ne (by omega) _ _⟩
  obtain ⟨s₁, hs₁_ex, hs₁_0, hs₁_1, hs₁_n, hs₁_m, hs₁_k1, hs₁_k2, hs₁_inS1, hs₁_inS2, hs₁_ed,
    hs₁_sc1, hs₁_sc2, hs₁_hdr, hs₁_out1, hs₁_wk1, hs₁_mhdr, hs₁_mfr⟩ := hinit
  -- Step 2: Single-pass score computation loop for both `w₁` and `w₂`.
  obtain ⟨s₂, hs₂_ex, hs₂_reg, hs₂_sc1, hs₂_sc2, hs₂_fr⟩ :=
    directedScoreLoop_spec inp hw hs₁_0 hs₁_1 hs₁_m hs₁_inS1 hs₁_inS2 hs₁_ed hs₁_sc1
      (by omega)
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS1 v))
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS2 v))
      (fun i hi ↦ (hs₁_mfr _ (by omega)).trans (hmE1 i hi))
      (fun i hi ↦ (hs₁_mfr _ (by omega)).trans (hmE2 i hi))
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmZero _ (by omega)))
      (fun v ↦ (hs₁_mfr _ (by have := v.isLt; omega)).trans (hmZero _ (by omega)))
  -- Step 3: First counting-sort top-k augmentation (`S₁ ∪ U₁` into `out1B`).
  obtain ⟨s₃, hs₃_ex, hs₃_reg, hs₃_out1, hs₃_fr⟩ :=
    topKAugmentCode_spec inp.inS₁
      (directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂)
      (directedOutScore_le_n inp)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      hfitInS1 hfitSc1 hfitOut1 hfitWork1
      ((hs₂_reg rOne (by decide)).trans hs₁_1)
      ((hs₂_reg rN (by decide)).trans hs₁_n)
      ((hs₂_reg rK (by decide)).trans hs₁_k1)
      ((hs₂_reg rInS (by decide)).trans hs₁_inS1)
      ((hs₂_reg rScore (by decide)).trans hs₁_sc1)
      ((hs₂_reg rOut (by decide)).trans hs₁_out1)
      ((hs₂_reg rWork (by decide)).trans hs₁_wk1)
      (fun v ↦ (hs₂_fr _ (by have := v.isLt; omega)).trans
        ((hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS1 v)))
      hs₂_sc1
      (fun b hb ↦ (hs₂_fr _ (by omega)).trans
        ((hs₁_mfr _ (by omega)).trans (hmZero _ (by omega))))
  -- Step 4: Switch pointers to `inS₂, score₂, out2B, work2B, k₂`.
  have hs₃_1 : s₃.regs rOne = 1 :=
    (hs₃_reg rOne (by decide)).trans ((hs₂_reg rOne (by decide)).trans hs₁_1)
  have hs₃_n : s₃.regs rN = n :=
    (hs₃_reg rN (by decide)).trans ((hs₂_reg rN (by decide)).trans hs₁_n)
  have hs₃_k2 : s₃.regs rK2 = inp.k₂ :=
    (hs₃_reg rK2 (by decide)).trans ((hs₂_reg rK2 (by decide)).trans hs₁_k2)
  have hs₃_inS2 : s₃.regs rInS2 = 5 + n :=
    (hs₃_reg rInS2 (by decide)).trans ((hs₂_reg rInS2 (by decide)).trans hs₁_inS2)
  have hs₃_sc2 : s₃.regs rScore2 = wb + n :=
    (hs₃_reg rScore2 (by decide)).trans ((hs₂_reg rScore2 (by decide)).trans hs₁_sc2)
  have hs₃_hdr : s₃.regs rOutHdr = wb + 2 * n :=
    (hs₃_reg rOutHdr (by decide)).trans ((hs₂_reg rOutHdr (by decide)).trans hs₁_hdr)
  have hs₃_out1_reg : s₃.regs rOut = out1B :=
    (hs₃_reg rOut (by decide)).trans ((hs₂_reg rOut (by decide)).trans hs₁_out1)
  have hs₃_wk1_reg : s₃.regs rWork = work1B :=
    (hs₃_reg rWork (by decide)).trans ((hs₂_reg rWork (by decide)).trans hs₁_wk1)
  have hswitch : ∃ s₄, ExecWithin w directedSwitch s₃ s₄ 9 ∧
      s₄.regs rOne = 1 ∧ s₄.regs rN = n ∧ s₄.regs rK = inp.k₂ ∧
      s₄.regs rInS = 5 + n ∧ s₄.regs rScore = wb + n ∧
      s₄.regs rOut = out2B ∧ s₄.regs rWork = work2B ∧
      s₄.regs rOutHdr = wb + 2 * n ∧ s₄.mem = s₃.mem := by
    apply WP.exists_execWithin
    unfold directedSwitch
    wram_exec [hs₃_1, hs₃_n, hs₃_k2, hs₃_inS2, hs₃_sc2, hs₃_hdr, hs₃_out1_reg, hs₃_wk1_reg]
    refine ⟨by wram_simp [hs₃_1], by wram_simp [hs₃_n], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [out2B, out1B]; omega, by wram_simp [work2B, work1B]; omega,
      by wram_simp [hs₃_hdr], rfl⟩
  obtain ⟨s₄, hs₄_ex, hs₄_1, hs₄_n, hs₄_k2, hs₄_inS2, hs₄_sc2, hs₄_out2, hs₄_wk2, hs₄_hdr,
    hs₄_mem⟩ := hswitch
  -- Step 5: Second counting-sort top-k augmentation (`S₂ ∪ U₂` into `out2B`).
  obtain ⟨s₅, hs₅_ex, hs₅_reg, hs₅_out2, hs₅_fr⟩ :=
    topKAugmentCode_spec inp.inS₂
      (directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂)
      (directedInScore_le_n inp)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      hfitInS2 hfitSc2 hfitOut2 hfitWork2
      hs₄_1 hs₄_n hs₄_k2 hs₄_inS2 hs₄_sc2 hs₄_out2 hs₄_wk2
      (fun v ↦ hs₄_mem ▸ (hs₃_fr _ (by have := v.isLt; omega) (by have := v.isLt; omega)).trans
        ((hs₂_fr _ (by have := v.isLt; omega)).trans
          ((hs₁_mfr _ (by have := v.isLt; omega)).trans (hmInS2 v))))
      (fun v ↦ by
        have haddr : wb + n + v.val = 5 + 3 * n + 2 * m + v.val := by omega
        rw [hs₄_mem, hs₃_fr _ (by have := v.isLt; omega) (by have := v.isLt; omega), haddr]
        exact hs₂_sc2 v)
      (fun b hb ↦ hs₄_mem ▸ (hs₃_fr _ (by omega) (by omega)).trans
        ((hs₂_fr _ (by omega)).trans ((hs₁_mfr _ (by omega)).trans (hmZero _ (by omega)))))
  have hs₅_hdr_reg : s₅.regs rOutHdr = wb + 2 * n :=
    (hs₅_reg rOutHdr (by decide)).trans hs₄_hdr
  have hs₅_hdr_mem : s₅.mem (wb + 2 * n) = 2 * n :=
    (hs₅_fr _ (by omega) (by omega)).trans (hs₄_mem ▸
      (hs₃_fr _ (by omega) (by omega)).trans ((hs₂_fr _ (by omega)).trans hs₁_mhdr))
  refine ⟨s₅, ?_, ?_, ?_⟩
  · unfold directedCode
    exact (hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq hs₅_ex)))).mono (by omega)
  · rw [hs₅_hdr_reg, outputList_eq_iff]
    refine ⟨by simp [inp.length_expectedWords, hs₅_hdr_mem, n], fun i ↦ ?_⟩
    have hi : i.val < 2 * n := by simpa [inp.length_expectedWords, n] using i.isLt
    change s₅.mem (wb + 2 * n + 1 + i.val) = inp.expectedWords[i.val]
    by_cases hlt : i.val < n
    · have hmem1 : s₅.mem (wb + 2 * n + 1 + i.val) = s₃.mem (out1B + i.val) := by
        have h1 : wb + 2 * n + 1 + i.val = out1B + i.val := by omega
        rw [h1, hs₅_fr _ (by omega) (by omega), hs₄_mem]
      rw [hmem1, hs₃_out1 ⟨i.val, hlt⟩]
      unfold DirectedWordRAMInput.expectedWords
      rw [List.getElem_append_left (by simp only [length_countingAugmentWords]; exact hlt)]
      exact (getElem_countingAugmentWords inp.n inp.inS₁ _ inp.k₁ ⟨i.val, hlt⟩).symm
    · have hj : i.val - n < n := by omega
      have hidx : wb + 2 * n + 1 + i.val = out2B + (i.val - n) := by omega
      rw [hidx, hs₅_out2 ⟨i.val - n, hj⟩]
      unfold DirectedWordRAMInput.expectedWords
      rw [List.getElem_append_right (by simp only [length_countingAugmentWords]; omega)]
      simp only [length_countingAugmentWords]
      exact (getElem_countingAugmentWords inp.n inp.inS₂ _ inp.k₂ ⟨i.val - n, hj⟩).symm
  · rw [hs₅_hdr_reg, inp.length_expectedWords]
    exact hfitWork2.of_le (by omega)

/-- Every directed input admits a fitting word width above the `logWidth 3 (m + n + 2)`
threshold. -/
theorem inputAdmissible_directed :
    InputAdmissible (fun _ ↦ DirectedWordRAMInput.encode)
      (fun inp w ↦ logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w) :=
  inputAdmissible_of_widthIndependent _ _

/-- **End-to-end Word-RAM formalization of Theorem 2**
(`theorem:greedy-alg-for-directed-variant-of-dsp`, `alg:dds`, `main.tex:216-224,383-446`):
at every word width `w ≥ logWidth 3 (m + n + 2)`, `directedProgram` halts in
`≤ 19 * m + 92 * n + 125` deterministic Word-RAM instructions (strictly improving the paper's
`O(m + n log n)` proof sketch via counting sort) returning the concatenated indicator list of
`(inp.outputSet₁, inp.outputSet₂)`, which achieves `(1 - 3 · max ε₁ ε₂)`-approximate directed
density. -/
theorem theorem2_wordRAM_end_to_end (inp : DirectedWordRAMInput)
    {S₁_opt S₂_opt : Finset (Fin inp.n)} {ε₁ ε₂ : ℝ} {w : ℕ}
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph inp.digraph S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(inp.predictedSet₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(inp.predictedSet₂ ∩ S₂_opt) : ℝ))
    (hprec₁ : (#(inp.predictedSet₁ \ S₁_opt) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ))
    (hprec₂ : (#(inp.predictedSet₂ \ S₂_opt) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ))
    (hk₁ : inp.k₁ = min inp.n (Nat.floor (ε₁ / (1 - ε₁) * (#inp.predictedSet₁ : ℝ))))
    (hk₂ : inp.k₂ = min inp.n (Nat.floor (ε₂ / (1 - ε₂) * (#inp.predictedSet₂ : ℝ))))
    (hw : logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w directedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 19 * inp.arcs.length + 92 * inp.n + 125) ∧
      inp.outputSet₁.Nonempty ∧ inp.outputSet₂.Nonempty ∧
      (1 - 3 * max ε₁ ε₂) * directedDensity inp.digraph S₁_opt S₂_opt ≤
        directedDensity inp.digraph inp.outputSet₁ inp.outputSet₂ := by
  have hfit : InputFits w inp.encode :=
    inp.inputFits_of_k_le (hk₁ ▸ min_le_left _ _) (hk₂ ▸ min_le_left _ _) hw
  have hrun := directedProgram_computesListInTime inp w hw hfit
  have hU₁ : IsTopKSubset (directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂)
      (Finset.univ \ inp.predictedSet₁)
      (Nat.floor (ε₁ / (1 - ε₁) * (#inp.predictedSet₁ : ℝ)))
      (countingTopK inp.n inp.inS₁
        (directedOutScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₁) := by
    rw [hk₁]
    exact isTopKSubset_of_min_n inp.inS₁ _
  have hU₂ : IsTopKSubset (directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂)
      (Finset.univ \ inp.predictedSet₂)
      (Nat.floor (ε₂ / (1 - ε₂) * (#inp.predictedSet₂ : ℝ)))
      (countingTopK inp.n inp.inS₂
        (directedInScore inp.digraph inp.predictedSet₁ inp.predictedSet₂) inp.k₂) := by
    rw [hk₂]
    exact isTopKSubset_of_min_n inp.inS₂ _
  exact ⟨hrun, algorithm2_density_lower inp.digraph hε₁1 hε₂1 hopt hrecall₁ hrecall₂
    hprec₁ hprec₂ hU₁ hU₂⟩

/-- Pure `O(m)` runtime corollary of `theorem2_wordRAM_end_to_end` when every vertex is incident
to at least one arc (`n ≤ 2 m`, so `t ≤ 203 * m + 125`). -/
theorem theorem2_wordRAM_time_O_m (inp : DirectedWordRAMInput)
    {S₁_opt S₂_opt : Finset (Fin inp.n)} {ε₁ ε₂ : ℝ} {w : ℕ}
    (hnoiso : ∀ v : Fin inp.n, ∃ u : Fin inp.n, inp.digraph.Adj v u ∨ inp.digraph.Adj u v)
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph inp.digraph S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(inp.predictedSet₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(inp.predictedSet₂ ∩ S₂_opt) : ℝ))
    (hprec₁ : (#(inp.predictedSet₁ \ S₁_opt) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ))
    (hprec₂ : (#(inp.predictedSet₂ \ S₂_opt) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ))
    (hk₁ : inp.k₁ = min inp.n (Nat.floor (ε₁ / (1 - ε₁) * (#inp.predictedSet₁ : ℝ))))
    (hk₂ : inp.k₂ = min inp.n (Nat.floor (ε₂ / (1 - ε₂) * (#inp.predictedSet₂ : ℝ))))
    (hw : logWidth 3 (inp.arcs.length + inp.n + 2) ≤ w) :
    (∃ t, ExecutesList w directedProgram (.init inp.encode) inp.expectedWords t ∧
        t ≤ 203 * inp.arcs.length + 125) ∧
      inp.outputSet₁.Nonempty ∧ inp.outputSet₂.Nonempty ∧
      (1 - 3 * max ε₁ ε₂) * directedDensity inp.digraph S₁_opt S₂_opt ≤
        directedDensity inp.digraph inp.outputSet₁ inp.outputSet₂ := by
  obtain ⟨⟨t, hex, ht⟩, hne₁, hne₂, hdens⟩ :=
    theorem2_wordRAM_end_to_end inp hε₁1 hε₂1 hopt hrecall₁ hrecall₂ hprec₁ hprec₂ hk₁ hk₂ hw
  have hnle : inp.n ≤ 2 * inp.arcs.length := inp.card_le_two_mul_arcs_of_no_isolated hnoiso
  exact ⟨⟨t, hex, by omega⟩, hne₁, hne₂, hdens⟩

end DirectedWordRAM

end Papers.arxiv_2505_12600
