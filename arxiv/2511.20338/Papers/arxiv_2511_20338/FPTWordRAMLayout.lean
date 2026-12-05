module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.Range
public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2511_20338.FPTAlgorithm
import CslibFrontier.Tactic.Realize
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSR Input Encodings, Workspace Layouts, and `pow2Prog` on the Word-RAM

Provides the compressed-sparse-row (CSR) Word-RAM input encodings (`encodeStaticCSR`,
`encodeTemporalCSR`), memory layouts (`staticWorkspace`, `temporalWorkspace`), CSR invariants
(`CSRAt`, `csrAt_static_init`, `csrAt_temporal_init`), and exact `2 ^ c` doubling subroutine
(`pow2Prog`) shared by the Section 5 Word-RAM algorithms (`FPTWordRAMBFS` and `FPTWordRAM`).

## Main definitions

* `Papers.arxiv_2511_20338.adjList`, `Papers.arxiv_2511_20338.csrOffset`,
  `Papers.arxiv_2511_20338.csrArcs`
* `Papers.arxiv_2511_20338.encodeStaticCSR`, `Papers.arxiv_2511_20338.encodeTemporalCSR`
* `Papers.arxiv_2511_20338.CSRAt`
* `Papers.arxiv_2511_20338.staticWorkspace`, `Papers.arxiv_2511_20338.temporalWorkspace`
* `Papers.arxiv_2511_20338.pow2Prog`

## Main results

* `Papers.arxiv_2511_20338.csrAt_static_init`, `Papers.arxiv_2511_20338.csrAt_temporal_init`
* `Papers.arxiv_2511_20338.totalArcs_le_underlying`
* `Papers.arxiv_2511_20338.inputFits_encodeStaticCSR`,
  `Papers.arxiv_2511_20338.inputFits_encodeTemporalCSR`
* `Papers.arxiv_2511_20338.pow2Prog_realizes`, `Papers.arxiv_2511_20338.pow2Prog_spec`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### CSR Input Encodings for Static and Temporal Graphs -/

/-- Sorted list of neighbors of `u` in `G : SimpleGraph (Fin n)`. -/
@[expose] def adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    List ℕ :=
  (List.finRange n).filterMap fun v => if G.Adj u v then some v.1 else none

theorem mem_adjList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    (v : ℕ) : v ∈ adjList G u ↔ ∃ hv : v < n, G.Adj u ⟨v, hv⟩ := by
  simp only [adjList, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨w, hw⟩
    split_ifs at hw with hadj
    · cases hw; exact ⟨w.isLt, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨⟨v, hv⟩, by simp [hadj]⟩

theorem nodup_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (adjList G u).Nodup := by
  unfold adjList
  refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
  intro a b c ha hb
  split_ifs at ha hb <;> simp_all [Fin.ext_iff]

theorem length_adjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (adjList G u).length = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (nodup_adjList G u)]
  refine Finset.card_bij (fun v hv => ⟨v, ((mem_adjList_iff G u v).mp (List.mem_toFinset.mp hv)).1⟩)
    ?_ ?_ ?_
  · intro v hv
    exact (G.mem_neighborFinset u _).mpr ((mem_adjList_iff G u v).mp (List.mem_toFinset.mp hv)).2
  · intro _ _ _ _ h
    exact congrArg Fin.val h
  · intro v hv
    exact ⟨v.1, List.mem_toFinset.mpr ((mem_adjList_iff G u v.1).mpr
      ⟨v.isLt, (G.mem_neighborFinset u v).mp hv⟩), Fin.ext rfl⟩

/-- CSR prefix offset `csrOffset G i = ∑_{u < i} deg_G(u)`. -/
@[expose] def csrOffset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  ∑ u : Fin n, if u.1 < i then (adjList G u).length else 0

theorem csrOffset_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    csrOffset G 0 = 0 := by
  simp [csrOffset]

theorem csrOffset_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    csrOffset G (u.1 + 1) = csrOffset G u.1 + (adjList G u).length := by
  simp only [csrOffset]
  have hsum : ∀ v : Fin n,
      (if v.1 < u.1 + 1 then (adjList G v).length else 0) =
      (if v.1 < u.1 then (adjList G v).length else 0) +
      (if v = u then (adjList G u).length else 0) := by
    intro v
    by_cases hv : v = u
    · subst hv; simp
    · have hne : v.1 ≠ u.1 := fun h => hv (Fin.ext h)
      by_cases hlt : v.1 < u.1
      · have hlt' : v.1 < u.1 + 1 := by omega
        simp [hv, hlt, hlt']
      · have hnot' : ¬ v.1 < u.1 + 1 := by omega
        simp [hv, hlt, hnot']
  simp_rw [hsum, Finset.sum_add_distrib]
  simp

theorem csrOffset_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {i j : ℕ}
    (hij : i ≤ j) : csrOffset G i ≤ csrOffset G j := by
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs <;> omega

theorem csrOffset_top {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    csrOffset G n = 2 * G.edgeFinset.card := by
  have h : csrOffset G n = ∑ u : Fin n, G.degree u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [u.isLt, length_adjList]
  rw [h, G.sum_degrees_eq_twice_card_edges]

/-- Flattened CSR directed-arc array of `G : SimpleGraph (Fin n)`. -/
@[expose] def csrArcs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (List.finRange n).flatMap (adjList G)

private theorem length_flatMap_finRange_take {n : ℕ} (f : Fin n → List ℕ) :
    ∀ (k : ℕ), ((List.finRange n).take k |>.flatMap f).length =
      ∑ u : Fin n, if u.1 < k then (f u).length else 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk])]
        congr 2
        exact Fin.ext (by simp)
      rw [htake, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
      have hsum : ∀ v : Fin n,
          (if v.1 < k + 1 then (f v).length else 0) =
          (if v.1 < k then (f v).length else 0) +
          (if v = ⟨k, hk⟩ then (f ⟨k, hk⟩).length else 0) := by
        intro v
        by_cases hv : v = ⟨k, hk⟩
        · subst hv; simp
        · have hne : v.1 ≠ k := fun h => hv (Fin.ext h)
          by_cases hlt : v.1 < k
          · have hlt' : v.1 < k + 1 := by omega
            simp [hv, hlt, hlt']
          · have hnot' : ¬ v.1 < k + 1 := by omega
            simp [hv, hlt, hnot']
      simp_rw [hsum, Finset.sum_add_distrib]
      simp
    · rw [List.take_of_length_le (by simp; omega)] at ih
      rw [List.take_of_length_le (by simp; omega), ih]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : u.1 < k := by omega
      have h2 : u.1 < k + 1 := by omega
      simp [h1, h2]

theorem length_csrArcs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (csrArcs G).length = 2 * G.edgeFinset.card := by
  have h := length_flatMap_finRange_take (adjList G) n
  rw [List.take_of_length_le (by simp)] at h
  exact h.trans (csrOffset_top G)

private theorem finRange_split {n : ℕ} (u : Fin n) :
    List.finRange n =
      (List.finRange n).take u.1 ++ [u] ++ (List.finRange n).drop (u.1 + 1) := by
  have h2 : (List.finRange n).drop u.1 = u :: (List.finRange n).drop (u.1 + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [u.isLt])]
    congr 1
    exact Fin.ext (by simp)
  rw [List.append_assoc, List.singleton_append, ← h2, List.take_append_drop]

theorem getElem_csrArcs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n)
    (j : ℕ) (hj : j < (adjList G u).length) :
    (csrArcs G)[csrOffset G u.1 + j]'(by
      rw [length_csrArcs, ← csrOffset_top G]
      have h1 := csrOffset_succ G u
      have h2 := csrOffset_mono G (show u.1 + 1 ≤ n by omega)
      omega) = (adjList G u)[j] := by
  have hpre_len : (((List.finRange n).take u.1).flatMap (adjList G)).length = csrOffset G u.1 :=
    length_flatMap_finRange_take (adjList G) u.1
  have hflat : csrArcs G =
      (((List.finRange n).take u.1).flatMap (adjList G) ++ adjList G u) ++
        ((List.finRange n).drop (u.1 + 1)).flatMap (adjList G) := by
    unfold csrArcs
    conv_lhs => rw [finRange_split u]
    simp [List.flatMap_append]
  have hidx_left : csrOffset G u.1 + j <
      (((List.finRange n).take u.1).flatMap (adjList G) ++ adjList G u).length := by
    rw [List.length_append, hpre_len]; omega
  simp_rw [hflat]
  rw [List.getElem_append_left hidx_left, List.getElem_append_right (by omega)]
  congr 1; omega

/-- Static CSR Word-RAM input word list for `G : SimpleGraph (Fin n)`:
`[n, 2|E|, off_0, …, off_n] ++ arcs`. -/
@[expose] def encodeStaticCSR {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  [n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (csrOffset G) ++ csrArcs G

theorem length_encodeStaticCSR {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeStaticCSR G).length = n + 3 + 2 * G.edgeFinset.card := by
  simp only [encodeStaticCSR, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, length_csrArcs]
  omega

/-- Cumulative arc count before snapshot `t` in `𝒢 : TemporalGraph (Fin n) T`. -/
@[expose] def snapArcBase {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (t : ℕ) : ℕ :=
  ∑ s : Fin T, if s.1 < t then 2 * (𝒢.snapshot s).edgeFinset.card else 0

theorem snapArcBase_succ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (t : Fin T) :
    snapArcBase 𝒢 (t.1 + 1) = snapArcBase 𝒢 t.1 + 2 * (𝒢.snapshot t).edgeFinset.card := by
  simp only [snapArcBase]
  have hsum : ∀ s : Fin T,
      (if s.1 < t.1 + 1 then 2 * (𝒢.snapshot s).edgeFinset.card else 0) =
      (if s.1 < t.1 then 2 * (𝒢.snapshot s).edgeFinset.card else 0) +
      (if s = t then 2 * (𝒢.snapshot t).edgeFinset.card else 0) := by
    intro s
    by_cases hs : s = t
    · subst hs; simp
    · have hne : s.1 ≠ t.1 := fun h => hs (Fin.ext h)
      by_cases hlt : s.1 < t.1
      · have hlt' : s.1 < t.1 + 1 := by omega
        simp [hs, hlt, hlt']
      · have hnot' : ¬ s.1 < t.1 + 1 := by omega
        simp [hs, hlt, hnot']
  simp_rw [hsum, Finset.sum_add_distrib]
  simp

theorem snapArcBase_mono {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] {i j : ℕ} (hij : i ≤ j) :
    snapArcBase 𝒢 i ≤ snapArcBase 𝒢 j := by
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> omega

/-- Total directed arcs across all snapshots of `𝒢`: `∑_t 2 |E_t|`. -/
@[expose] def totalArcs {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] : ℕ :=
  snapArcBase 𝒢 T

/-- `totalArcs 𝒢 ≤ 2 * T * |E(G_↓)|`. -/
theorem totalArcs_le_underlying {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] [DecidableRel 𝒢.underlyingGraph.Adj] :
    totalArcs 𝒢 ≤ 2 * T * 𝒢.underlyingGraph.edgeFinset.card := by
  have hsub : ∀ t : Fin T, (𝒢.snapshot t).edgeFinset.card ≤ 𝒢.underlyingGraph.edgeFinset.card := by
    intro t
    refine Finset.card_le_card fun e he => ?_
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    refine e.inductionOn (fun u v h => ?_) he
    change (𝒢.snapshot t).Adj u v at h
    exact (TemporalGraph.underlyingGraph_adj (𝒢 := 𝒢)).mpr ⟨t, h⟩
  have htot : totalArcs 𝒢 = ∑ s : Fin T, 2 * (𝒢.snapshot s).edgeFinset.card := by
    unfold totalArcs snapArcBase
    refine Finset.sum_congr rfl fun s _ => by simp [s.isLt]
  calc totalArcs 𝒢
      = ∑ s : Fin T, 2 * (𝒢.snapshot s).edgeFinset.card := htot
    _ ≤ ∑ _s : Fin T, 2 * 𝒢.underlyingGraph.edgeFinset.card :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left 2 (hsub s)
    _ = 2 * T * 𝒢.underlyingGraph.edgeFinset.card := by simp; ring

/-- Temporal CSR Word-RAM input word list for `𝒢 : TemporalGraph (Fin n) T` with component bound
`k`: `[n, T, k, M_tot] ++ (all shifted per-snapshot offset tables) ++ (all concatenated arcs)`. -/
@[expose] def encodeTemporalCSR {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (k : ℕ) : List ℕ :=
  [n, T, k, totalArcs 𝒢] ++
    ((List.finRange T).flatMap fun t =>
      (List.range (n + 1)).map fun i => snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) i) ++
    ((List.finRange T).flatMap fun t => csrArcs (𝒢.snapshot t))

theorem length_encodeTemporalCSR {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (k : ℕ) :
    (encodeTemporalCSR 𝒢 k).length = 4 + T * (n + 1) + totalArcs 𝒢 := by
  have h1 : ((List.finRange T).flatMap fun t =>
      (List.range (n + 1)).map fun i => snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) i).length =
      T * (n + 1) := by
    have h := length_flatMap_finRange_take (n := T)
      (fun t => (List.range (n + 1)).map fun i =>
        snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) i) T
    rw [List.take_of_length_le (by simp)] at h
    rw [h]
    simp [Finset.sum_const]
  have h2 : ((List.finRange T).flatMap fun t => csrArcs (𝒢.snapshot t)).length = totalArcs 𝒢 := by
    have h := length_flatMap_finRange_take (n := T) (fun t => csrArcs (𝒢.snapshot t)) T
    rw [List.take_of_length_le (by simp)] at h
    rw [h]
    unfold totalArcs snapArcBase
    refine Finset.sum_congr rfl fun s _ => by simp [s.isLt, length_csrArcs]
  simp only [encodeTemporalCSR, List.length_append, List.length_cons, List.length_nil, h1, h2]

/-- Memory predicate stating that `G : SimpleGraph (Fin n)` is stored in CSR form with offset
table at `offBase .. offBase + n` (shifted by `baseOff`) and arc array at `arcBase + baseOff`. -/
@[expose] def CSRAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (offBase arcBase baseOff : ℕ) (s : Memory.State) : Prop :=
  (∀ i ≤ n, s.mem (offBase + i) = baseOff + csrOffset G i) ∧
  (∀ (u : Fin n) (j : ℕ) (hj : j < (adjList G u).length),
    s.mem (arcBase + baseOff + csrOffset G u.1 + j) = (adjList G u)[j]'hj)

private theorem init_mem_succ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) :
    (Memory.State.init L).mem (idx + 1) = L[idx]'hidx := by
  change (if idx + 1 = 0 then L.length else L.getD (idx + 1 - 1) 0) = L[idx]'hidx
  simp [List.getElem?_eq_getElem hidx]

theorem csrAt_static_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    CSRAt G 3 (4 + n) 0 (Memory.State.init (encodeStaticCSR G)) := by
  constructor
  · intro i hi
    have hlt : 2 + i < (encodeStaticCSR G).length := by rw [length_encodeStaticCSR]; omega
    have haddr : 3 + i = 2 + i + 1 := by omega
    rw [haddr, init_mem_succ (encodeStaticCSR G) (2 + i) hlt]
    have hpre : 2 + i < ([n, 2 * G.edgeFinset.card] ++
        (List.range (n + 1)).map (csrOffset G)).length := by simp; omega
    have hstep : (encodeStaticCSR G)[2 + i]'hlt =
        ([n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (csrOffset G))[2 + i]'hpre := by
      simpa only [encodeStaticCSR] using List.getElem_append_left hpre
    rw [hstep, List.getElem_append_right (by simp)]
    simp
  · intro u j hj
    have htot : csrOffset G u.1 + j < 2 * G.edgeFinset.card := by
      have h1 := csrOffset_succ G u
      have h2 := csrOffset_mono G (show u.1 + 1 ≤ n by omega)
      have h3 := csrOffset_top G
      omega
    have hlt : n + 3 + (csrOffset G u.1 + j) < (encodeStaticCSR G).length := by
      rw [length_encodeStaticCSR]; omega
    have haddr : 4 + n + 0 + csrOffset G u.1 + j = n + 3 + (csrOffset G u.1 + j) + 1 := by omega
    rw [haddr, init_mem_succ (encodeStaticCSR G) (n + 3 + (csrOffset G u.1 + j)) hlt]
    have hge : ([n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (csrOffset G)).length ≤
        n + 3 + (csrOffset G u.1 + j) := by simp
    have hstep : (encodeStaticCSR G)[n + 3 + (csrOffset G u.1 + j)]'hlt =
        (csrArcs G)[n + 3 + (csrOffset G u.1 + j) -
          ([n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (csrOffset G)).length]'(by
          rw [length_csrArcs]; simp; omega) := by
      simpa only [encodeStaticCSR] using List.getElem_append_right hge
    rw [hstep]
    have hsub : n + 3 + (csrOffset G u.1 + j) -
        ([n, 2 * G.edgeFinset.card] ++ (List.range (n + 1)).map (csrOffset G)).length =
        csrOffset G u.1 + j := by simp
    simp_rw [hsub]
    exact getElem_csrArcs G u j hj

theorem csrAt_temporal_init {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (k : ℕ) (t : Fin T) :
    CSRAt (𝒢.snapshot t) (5 + t.1 * (n + 1)) (5 + T * (n + 1)) (snapArcBase 𝒢 t.1)
      (Memory.State.init (encodeTemporalCSR 𝒢 k)) := by
  let offPart := (List.finRange T).flatMap fun s =>
    (List.range (n + 1)).map fun i => snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) i
  let arcPart := (List.finRange T).flatMap fun s => csrArcs (𝒢.snapshot s)
  have hoff_len : offPart.length = T * (n + 1) := by
    have h := length_flatMap_finRange_take (n := T)
      (fun s => (List.range (n + 1)).map fun i =>
        snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) i) T
    rw [List.take_of_length_le (by simp)] at h
    rw [h]; simp [Finset.sum_const]
  have harc_len : arcPart.length = totalArcs 𝒢 := by
    have h := length_flatMap_finRange_take (n := T) (fun s => csrArcs (𝒢.snapshot s)) T
    rw [List.take_of_length_le (by simp)] at h
    rw [h]; unfold totalArcs snapArcBase
    refine Finset.sum_congr rfl fun s _ => by simp [s.isLt, length_csrArcs]
  constructor
  · intro i hi
    have hoff_idx : t.1 * (n + 1) + i < T * (n + 1) := by nlinarith [t.isLt]
    have hlt : 4 + (t.1 * (n + 1) + i) < (encodeTemporalCSR 𝒢 k).length := by
      rw [length_encodeTemporalCSR]; omega
    have haddr : 5 + t.1 * (n + 1) + i = 4 + (t.1 * (n + 1) + i) + 1 := by omega
    rw [haddr, init_mem_succ (encodeTemporalCSR 𝒢 k) _ hlt]
    have hpre : 4 + (t.1 * (n + 1) + i) < ([n, T, k, totalArcs 𝒢] ++ offPart).length := by
      simp [hoff_len]; omega
    have hstep1 : (encodeTemporalCSR 𝒢 k)[4 + (t.1 * (n + 1) + i)]'hlt =
        ([n, T, k, totalArcs 𝒢] ++ offPart)[4 + (t.1 * (n + 1) + i)]'hpre := by
      simpa only [encodeTemporalCSR] using List.getElem_append_left hpre
    rw [hstep1, List.getElem_append_right (by simp)]
    have hsub : 4 + (t.1 * (n + 1) + i) - [n, T, k, totalArcs 𝒢].length = t.1 * (n + 1) + i := by
      simp
    simp_rw [hsub]
    have hpre_len : (((List.finRange T).take t.1).flatMap fun s =>
        (List.range (n + 1)).map fun r => snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) r).length =
        t.1 * (n + 1) := by
      have h := length_flatMap_finRange_take (n := T)
        (fun s => (List.range (n + 1)).map fun r =>
          snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) r) t.1
      rw [h]
      have hcnt : (Finset.univ.filter fun s : Fin T => s < t).card = t.1 := by
        rw [← Fintype.card_fin t.1]
        exact Finset.card_bij (fun s hs => (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin t.1))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := t.1)) h))
          (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
      simp [Finset.sum_ite, hcnt]
    have hoff_eq : offPart =
        ((((List.finRange T).take t.1).flatMap fun s =>
          (List.range (n + 1)).map fun r => snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) r) ++
          (List.range (n + 1)).map fun r => snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) r) ++
        (((List.finRange T).drop (t.1 + 1)).flatMap fun s =>
          (List.range (n + 1)).map fun r => snapArcBase 𝒢 s.1 + csrOffset (𝒢.snapshot s) r) := by
      dsimp only [offPart]
      conv_lhs => rw [finRange_split t]
      simp [List.flatMap_append]
    simp_rw [hoff_eq]
    rw [List.getElem_append_left (by rw [List.length_append, hpre_len]; simp; omega)]
    rw [List.getElem_append_right (by omega)]
    simp [hpre_len]
  · intro u j hj
    have hcur_lt : csrOffset (𝒢.snapshot t) u.1 + j < 2 * (𝒢.snapshot t).edgeFinset.card := by
      have h1 := csrOffset_succ (𝒢.snapshot t) u
      have h2 := csrOffset_mono (𝒢.snapshot t) (show u.1 + 1 ≤ n by omega)
      have h3 := csrOffset_top (𝒢.snapshot t)
      omega
    have harc_lt : snapArcBase 𝒢 t.1 + (csrOffset (𝒢.snapshot t) u.1 + j) < totalArcs 𝒢 := by
      have h1 := snapArcBase_succ 𝒢 t
      have h2 := snapArcBase_mono 𝒢 (show t.1 + 1 ≤ T by omega)
      dsimp only [totalArcs]
      omega
    let idx := 4 + T * (n + 1) + (snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) u.1 + j)
    have hlt : idx < (encodeTemporalCSR 𝒢 k).length := by
      rw [length_encodeTemporalCSR]; dsimp only [idx]; omega
    have haddr : 5 + T * (n + 1) + snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) u.1 + j =
        idx + 1 := by dsimp only [idx]; omega
    rw [haddr, init_mem_succ (encodeTemporalCSR 𝒢 k) idx hlt]
    have hge : ([n, T, k, totalArcs 𝒢] ++ offPart).length ≤ idx := by
      dsimp only [idx]; simp [hoff_len]; omega
    have hstep1 : (encodeTemporalCSR 𝒢 k)[idx]'hlt =
        arcPart[idx - ([n, T, k, totalArcs 𝒢] ++ offPart).length]'(by
          rw [harc_len]; dsimp only [idx]; simp [hoff_len]; omega) := by
      simpa only [encodeTemporalCSR] using List.getElem_append_right hge
    rw [hstep1]
    have hsub : idx - ([n, T, k, totalArcs 𝒢] ++ offPart).length =
        snapArcBase 𝒢 t.1 + (csrOffset (𝒢.snapshot t) u.1 + j) := by
      dsimp only [idx]; simp [hoff_len]; omega
    simp_rw [hsub]
    have hpre_len : (((List.finRange T).take t.1).flatMap fun s =>
        csrArcs (𝒢.snapshot s)).length = snapArcBase 𝒢 t.1 := by
      have h := length_flatMap_finRange_take (n := T) (fun s => csrArcs (𝒢.snapshot s)) t.1
      rw [h]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [length_csrArcs]
    have harc_eq : arcPart =
        ((((List.finRange T).take t.1).flatMap fun s => csrArcs (𝒢.snapshot s)) ++
          csrArcs (𝒢.snapshot t)) ++
        (((List.finRange T).drop (t.1 + 1)).flatMap fun s => csrArcs (𝒢.snapshot s)) := by
      dsimp only [arcPart]
      conv_lhs => rw [finRange_split t]
      simp [List.flatMap_append]
    simp_rw [harc_eq]
    rw [List.getElem_append_left (by rw [List.length_append, hpre_len, length_csrArcs]; omega)]
    rw [List.getElem_append_right (by omega)]
    have hsub2 : snapArcBase 𝒢 t.1 + (csrOffset (𝒢.snapshot t) u.1 + j) -
        (((List.finRange T).take t.1).flatMap fun s => csrArcs (𝒢.snapshot s)).length =
        csrOffset (𝒢.snapshot t) u.1 + j := by
      rw [hpre_len]; omega
    simp_rw [hsub2]
    exact getElem_csrArcs (𝒢.snapshot t) u j hj

/-! ### Workspace Layouts -/

/-- Static Observation 2 base address of the BFS component-index array. -/
@[expose] def stCompBase (n M : ℕ) : ℕ := 4 + n + M

/-- Static Observation 2 base address of the BFS base-colour array. -/
@[expose] def stColBase (n M : ℕ) : ℕ := 4 + 2 * n + M

/-- Static Observation 2 base address of the BFS queue array. -/
@[expose] def stQueueBase (n M : ℕ) : ℕ := 4 + 3 * n + M

/-- Static Observation 2 base address of the component flip-bit array. -/
@[expose] def stBitsBase (n M : ℕ) : ℕ := 4 + 4 * n + M

/-- Static Observation 2 base address of the enumerated proper `2`-colourings table. -/
@[expose] def stOutBase (n M : ℕ) : ℕ := 4 + 5 * n + M

/-- Total Word-RAM address workspace required by `staticEnumProg` for Observation 2. -/
@[expose] def staticWorkspace (n M k : ℕ) : ℕ := 4 + 5 * n + M + n * 2 ^ k

/-- Base address of the Section 5 temporal workspace past `encodeTemporalCSR 𝒢 k`. -/
@[expose] def tmpWorkBase (n T M : ℕ) : ℕ := 5 + T * (n + 1) + M

/-- Temporal FPT base address of the per-snapshot BFS component-index scratch array. -/
@[expose] def tmpCompBase (n T M : ℕ) : ℕ := tmpWorkBase n T M

/-- Temporal FPT base address of the per-snapshot BFS base-colour scratch array. -/
@[expose] def tmpColBase (n T M : ℕ) : ℕ := tmpWorkBase n T M + n

/-- Temporal FPT base address of the per-snapshot BFS queue scratch array. -/
@[expose] def tmpQueueBase (n T M : ℕ) : ℕ := tmpWorkBase n T M + 2 * n

/-- Temporal FPT base address of the per-snapshot component flip-bit scratch array. -/
@[expose] def tmpBitsBase (n T M : ℕ) : ℕ := tmpWorkBase n T M + 3 * n

/-- Temporal FPT base address of the per-snapshot colouring-count array. -/
@[expose] def tmpNumColsBase (n T M : ℕ) : ℕ := tmpWorkBase n T M + 4 * n

/-- Temporal FPT base address of the flattened enumerated snapshot colourings table. -/
@[expose] def tmpAllColsBase (n T M : ℕ) : ℕ := tmpWorkBase n T M + 4 * n + T

/-- Temporal FPT base address of the dynamic-programming cost table `B[m, t]`. -/
@[expose] def tmpDpBBase (n T M S : ℕ) : ℕ := tmpWorkBase n T M + 4 * n + T + T * S * n

/-- Temporal FPT base address of the dynamic-programming predecessor table for Algorithm 2. -/
@[expose] def tmpDpPredBase (n T M S : ℕ) : ℕ :=
  tmpWorkBase n T M + 4 * n + T + T * S * n + T * S

/-- Temporal FPT base address of the reconstructed optimal temporal `2`-colouring output array. -/
@[expose] def tmpOptOutBase (n T M S : ℕ) : ℕ :=
  tmpWorkBase n T M + 4 * n + T + T * S * n + 2 * T * S

/-- Total Word-RAM address workspace required by `fptTemporalProg` for Theorem 3 & Prop. 2. -/
@[expose] def temporalWorkspace (n T k M : ℕ) : ℕ :=
  tmpOptOutBase n T M (2 ^ k) + T * n

/-- Explicit formula for `stOutBase`. -/
theorem stOutBase_eq_add (n M : ℕ) : stOutBase n M = 4 + 5 * n + M := rfl

/-- Explicit formula for `staticWorkspace`. -/
theorem staticWorkspace_eq_add (n M k : ℕ) :
    staticWorkspace n M k = 4 + 5 * n + M + n * 2 ^ k := rfl

/-- Explicit formula for `tmpWorkBase`. -/
theorem tmpWorkBase_eq_add (n T M : ℕ) : tmpWorkBase n T M = 5 + T * (n + 1) + M := rfl

/-- `tmpCompBase` coincides with `tmpWorkBase`. -/
theorem tmpCompBase_eq_workBase (n T M : ℕ) : tmpCompBase n T M = tmpWorkBase n T M := rfl

/-- Offset of `tmpColBase` from `tmpWorkBase`. -/
theorem tmpColBase_eq_workBase_add (n T M : ℕ) : tmpColBase n T M = tmpWorkBase n T M + n := rfl

/-- Offset of `tmpQueueBase` from `tmpWorkBase`. -/
theorem tmpQueueBase_eq_workBase_add (n T M : ℕ) :
    tmpQueueBase n T M = tmpWorkBase n T M + 2 * n := rfl

/-- Offset of `tmpBitsBase` from `tmpWorkBase`. -/
theorem tmpBitsBase_eq_workBase_add (n T M : ℕ) :
    tmpBitsBase n T M = tmpWorkBase n T M + 3 * n := rfl

/-- Offset of `tmpNumColsBase` from `tmpWorkBase`. -/
theorem tmpNumColsBase_eq_workBase_add (n T M : ℕ) :
    tmpNumColsBase n T M = tmpWorkBase n T M + 4 * n := rfl

/-- Offset of `tmpAllColsBase` from `tmpWorkBase`. -/
theorem tmpAllColsBase_eq_workBase_add (n T M : ℕ) :
    tmpAllColsBase n T M = tmpWorkBase n T M + 4 * n + T := rfl

/-- Offset of `tmpDpBBase` from `tmpWorkBase`. -/
theorem tmpDpBBase_eq_workBase_add (n T M S : ℕ) :
    tmpDpBBase n T M S = tmpWorkBase n T M + 4 * n + T + T * S * n := rfl

/-- Offset of `tmpDpPredBase` from `tmpWorkBase`. -/
theorem tmpDpPredBase_eq_workBase_add (n T M S : ℕ) :
    tmpDpPredBase n T M S = tmpWorkBase n T M + 4 * n + T + T * S * n + T * S := rfl

/-- Offset of `tmpOptOutBase` from `tmpWorkBase`. -/
theorem tmpOptOutBase_eq_workBase_add (n T M S : ℕ) :
    tmpOptOutBase n T M S = tmpWorkBase n T M + 4 * n + T + T * S * n + 2 * T * S := rfl

/-- Offset of `tmpOptOutBase` past `tmpDpPredBase`. -/
theorem tmpOptOutBase_eq_dpPredBase_add (n T M S : ℕ) :
    tmpOptOutBase n T M S = tmpDpPredBase n T M S + T * S := by
  dsimp only [tmpOptOutBase, tmpDpPredBase]; ring

/-- Expansion of `temporalWorkspace` in terms of `tmpOptOutBase`. -/
theorem temporalWorkspace_eq_optOutBase_add (n T k M : ℕ) :
    temporalWorkspace n T k M = tmpOptOutBase n T M (2 ^ k) + T * n := rfl

/-- Fully expanded additive formula for `temporalWorkspace`. -/
theorem temporalWorkspace_eq_workBase_add (n T k M : ℕ) :
    temporalWorkspace n T k M =
      5 + T * (n + 1) + M + (4 * n + T + T * 2 ^ k * n + 2 * (T * 2 ^ k) + T * n) := by
  dsimp only [temporalWorkspace, tmpOptOutBase, tmpWorkBase]; ring

/-- `totalArcs 𝒢` is `snapArcBase 𝒢 T`. -/
theorem totalArcs_eq_snapArcBase {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] :
    totalArcs 𝒢 = snapArcBase 𝒢 T := rfl

/-- `totalArcs 𝒢` equals the sum of twice the edge count over all snapshots. -/
theorem totalArcs_eq_sum {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] :
    totalArcs 𝒢 = ∑ t : Fin T, 2 * (𝒢.snapshot t).edgeFinset.card := by
  dsimp only [totalArcs, snapArcBase]
  exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]

theorem inputFits_encodeStaticCSR {n w k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hw : Fits w (staticWorkspace n (2 * G.edgeFinset.card) k)) :
    InputFits w (encodeStaticCSR G) := by
  refine ⟨hw.of_le (by rw [length_encodeStaticCSR]; dsimp only [staticWorkspace]; omega),
    fun x hx => ?_⟩
  simp only [encodeStaticCSR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hx
  rcases hx with ((rfl | rfl) | ⟨i, hi, rfl⟩) | hx
  · exact hw.of_le (by dsimp only [staticWorkspace]; omega)
  · exact hw.of_le (by dsimp only [staticWorkspace]; omega)
  · have hle := csrOffset_mono G (show i ≤ n by omega)
    rw [csrOffset_top] at hle
    exact hw.of_le (by dsimp only [staticWorkspace]; omega)
  · simp only [csrArcs, List.mem_flatMap, List.mem_finRange, true_and] at hx
    rcases hx with ⟨u, hu⟩
    have hv := ((mem_adjList_iff G u x).mp hu).1
    exact hw.of_le (by dsimp only [staticWorkspace]; omega)

theorem inputFits_encodeTemporalCSR {n T w k : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hT : 1 ≤ T)
    (hw : Fits w (temporalWorkspace n T k (totalArcs 𝒢) + k)) :
    InputFits w (encodeTemporalCSR 𝒢 k) := by
  have hbase : 5 + T * (n + 1) + totalArcs 𝒢 ≤ temporalWorkspace n T k (totalArcs 𝒢) := by
    dsimp only [temporalWorkspace, tmpOptOutBase, tmpWorkBase]; omega
  refine ⟨hw.of_le (by rw [length_encodeTemporalCSR]; omega), fun x hx => ?_⟩
  simp only [encodeTemporalCSR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_range] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | ⟨t, i, hi, rfl⟩) | ⟨t, hx⟩
  · exact hw.of_le (by nlinarith)
  · exact hw.of_le (by nlinarith)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · have h1 := csrOffset_mono (𝒢.snapshot t) (show i ≤ n by omega)
    rw [csrOffset_top] at h1
    have h2 := snapArcBase_succ 𝒢 t
    have h3 := snapArcBase_mono 𝒢 (show t.1 + 1 ≤ T by omega)
    have htot : snapArcBase 𝒢 t.1 + csrOffset (𝒢.snapshot t) i ≤ totalArcs 𝒢 := by
      dsimp only [totalArcs]; omega
    exact hw.of_le (by omega)
  · simp only [csrArcs, List.mem_flatMap, List.mem_finRange, true_and] at hx
    rcases hx with ⟨u, hu⟩
    have hv := ((mem_adjList_iff (𝒢.snapshot t) u x).mp hu).1
    exact hw.of_le (by nlinarith)

/-! ### `pow2Prog`: Exact Power of Two in `c` Steps -/

/-- One doubling step of `pow2Prog` with a dummy read at `0` so local work is absorbed. -/
@[expose] def pow2Step : Unit × ℕ → Memory.Prog ℕ
  | ((), acc) => do
    let _ ← Memory.read 0
    pure (acc + acc)

/-- Compute `2 ^ c` via `c` doublings in `c` memory-query steps. -/
@[expose] def pow2Prog (c : ℕ) : Memory.Prog ℕ :=
  iterate pow2Step () c 1

private theorem pow2Step_realizes :
    Realizes .exact pow2Step (WordEncoding.encode (α := Unit × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.2 + d.2)) (fun _ _ => 0) := by
  unfold pow2Step
  realize
  exact h

theorem pow2Prog_realizes :
    Realizes .exact pow2Prog (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => Fits w (2 ^ c)) (fun _ _ => 0) := by
  unfold pow2Prog
  realize [pow2Step_realizes]
  · exact h.of_le (Nat.one_le_pow d 2 (by decide))
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem acc _ => acc * 2 ^ rem ≤ 2 ^ d ∧ Fits w (2 ^ d)) ?_ ⟨by rw [one_mul], h⟩
    intro rem acc t ⟨hle, hfit⟩
    dsimp only [pow2Step]
    simp only [client_simps]
    have h1 : acc + acc ≤ 2 ^ d := by
      have hp : 1 ≤ 2 ^ rem := Nat.one_le_pow rem 2 (by decide)
      calc acc + acc = acc * 2 := by ring
        _ ≤ acc * (2 * 2 ^ rem) := Nat.mul_le_mul_left acc (by omega)
        _ = acc * 2 ^ (rem + 1) := by rw [pow_succ']
        _ ≤ 2 ^ d := hle
    refine ⟨hfit.of_le h1, ?_, hfit⟩
    calc (acc + acc) * 2 ^ rem = acc * 2 ^ (rem + 1) := by rw [pow_succ']; ring
      _ ≤ 2 ^ d := hle

theorem pow2Prog_spec (c : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (pow2Prog c) = 2 ^ c ∧
    (Memory.spec 0).clientState s (pow2Prog c) = s ∧
    memoryCost (pow2Prog c) s ≤ c := by
  have hinv : ∀ m acc t,
      (Memory.spec 0).clientResult t (iterate pow2Step () m acc) = acc * 2 ^ m ∧
      (Memory.spec 0).clientState t (iterate pow2Step () m acc) = t ∧
      memoryCost (iterate pow2Step () m acc) t ≤ m := by
    intro m
    induction m with
    | zero =>
      intro acc t
      exact ⟨by simp [iterate, clientResult_pure], clientState_pure t acc, by simp [iterate]⟩
    | succ m ih =>
      intro acc t
      dsimp only [iterate]
      rw [clientResult_bind, clientState_bind, memoryCost_bind']
      have hr : (Memory.spec 0).clientResult t (pow2Step ((), acc)) = acc + acc := rfl
      have hs : (Memory.spec 0).clientState t (pow2Step ((), acc)) = t := rfl
      have hc : memoryCost (pow2Step ((), acc)) t = 1 := rfl
      rw [hr, hs, hc]
      obtain ⟨h1, h2, h3⟩ := ih (acc + acc) t
      refine ⟨?_, h2, by omega⟩
      rw [h1, pow_succ']; ring
  simpa [pow2Prog] using hinv c 1 s

theorem validHistory_pow2Prog {w c : ℕ} {s : Memory.State} (hpos : 0 < s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (pow2Prog c)) := by
  have hinv : ∀ m acc t, 0 < t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate pow2Step () m acc)) := by
    intro m
    induction m with
    | zero => intro acc t _; exact validHistory_pure w t acc
    | succ m ih =>
      intro acc t ht
      dsimp only [iterate]
      exact validHistory_bind_step
        (validHistory_read_bind ht (validHistory_pure w t _)) (ih _ t ht)
  exact hinv c 1 s hpos

/-! ### Shared `Memory.Prog` Loop and `fillRange` Helpers -/

theorem whileSafe_of_rank {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → (δ × σ) → Memory.State → Prop) (w : ℕ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → ℕ)
    (hzero : ∀ a s, I a s → rank a = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      safe w (d, a) s ∧
        I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        rank ((Memory.spec 0).clientResult s (body (d, a))) < rank a) :
    ∀ {m : ℕ} {a : σ} {s : Memory.State}, I a s → rank a ≤ m →
      whileSafe guard body safe w d m a s := by
  intro m
  induction m with
  | zero =>
    intro a s hi hr
    exact hzero a s hi (by omega)
  | succ m ih =>
    intro a s hi hr
    by_cases hg : guard d a
    · obtain ⟨hs, hi', hr'⟩ := hstep a s hi hg
      simpa only [whileSafe, hg, ↓reduceIte] using ⟨hs, ih hi' (by omega)⟩
    · simp only [whileSafe, hg, ↓reduceIte]

theorem memoryCost_boundedWhile_le_potential {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (Φ : σ → Memory.State → ℕ)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        memoryCost (body (d, a)) s +
          Φ ((Memory.spec 0).clientResult s (body (d, a)))
            ((Memory.spec 0).clientState s (body (d, a))) ≤ Φ a s) :
    ∀ (m : ℕ) (a : σ) (s : Memory.State), I a s →
      memoryCost (boundedWhile guard body d m a) s +
        Φ ((Memory.spec 0).clientResult s (boundedWhile guard body d m a))
          ((Memory.spec 0).clientState s (boundedWhile guard body d m a)) ≤ Φ a s := by
  intro m
  induction m with
  | zero =>
    intro a s _
    simp only [boundedWhile, memoryCost_pure, client_simps, Nat.zero_add, le_refl]
  | succ m ih =>
    intro a s hi
    by_cases hg : guard d a
    · obtain ⟨hi', hcost⟩ := hstep a s hi hg
      have hrest := ih _ _ hi'
      simp only [boundedWhile, hg, ↓reduceIte, memoryCost_bind', client_simps]
      omega
    · rw [boundedWhile_of_not guard body d (m + 1) a hg]
      simp only [memoryCost_pure, client_simps, Nat.zero_add, le_refl]

theorem boundedWhile_stops_of_rank {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (I : σ → Memory.State → Prop) (rank : σ → ℕ)
    (hzero : ∀ a s, I a s → rank a = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      I ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
        rank ((Memory.spec 0).clientResult s (body (d, a))) < rank a) :
    ∀ {m : ℕ} {a : σ} {s : Memory.State}, I a s → rank a ≤ m →
      ¬guard d ((Memory.spec 0).clientResult s (boundedWhile guard body d m a)) := by
  intro m
  induction m with
  | zero =>
    intro a s hi hr
    simpa only [boundedWhile, client_simps] using hzero a s hi (by omega)
  | succ m ih =>
    intro a s hi hr
    by_cases hg : guard d a
    · obtain ⟨hi', hr'⟩ := hstep a s hi hg
      simpa only [boundedWhile, hg, ↓reduceIte, client_simps] using ih hi' (by omega)
    · rw [boundedWhile_of_not guard body d (m + 1) a hg]
      simpa only [client_simps] using hg

theorem preservesAt_boundedWhile {a : ℕ} {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d x, Decidable (guard d x)]
    (body : δ × σ → Memory.Prog σ) (d : δ)
    (hbody : ∀ x, PreservesAt a (body (d, x))) :
    ∀ (m : ℕ) (x : σ), PreservesAt a (boundedWhile guard body d m x) := by
  intro m
  induction m with
  | zero => intro x; exact preservesAt_pure a x
  | succ m ih =>
    intro x
    unfold boundedWhile
    exact preservesAt_ite _ (preservesAt_bind (hbody x) fun x' => ih x') (preservesAt_pure a x)

theorem validHistory_fillRange_general {w base val len : ℕ} {s : Memory.State}
    (hfr : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (Cslib.Algorithms.WordRAM.OddCycleTransversal.fillRange ((base, val), len))) := by
  unfold Cslib.Algorithms.WordRAM.OddCycleTransversal.fillRange
  refine validHistory_bind_step ?_ (validHistory_pure w _ ())
  have hinv : ∀ rem idx (t : Memory.State), idx + rem = len → base + len ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate (fun ((b, v), i) => do Memory.write (b + i) v; pure (i + 1))
            (base, val) rem idx)) := by
    intro rem
    induction rem with
    | zero => intro idx t _ _; exact validHistory_pure w t idx
    | succ rem ih =>
      intro idx t hsum ht
      dsimp only [iterate]
      refine validHistory_bind_step ?_ ?_
      · exact validHistory_write_bind (by omega) hval (validHistory_pure w _ _)
      · simp only [client_simps]
        exact ih (idx + 1) _ (by omega) ht
  exact hinv len 0 s (Nat.zero_add len) hfr

theorem frontier_fillRange (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s
      (Cslib.Algorithms.WordRAM.OddCycleTransversal.fillRange d)).frontier = s.frontier := by
  rcases d with ⟨⟨base, val⟩, len⟩
  unfold Cslib.Algorithms.WordRAM.OddCycleTransversal.fillRange
  simp only [client_simps]
  exact iterate_invariant_of _ _ (fun _ _ t => t.frontier = s.frontier)
    (fun _ idx t ht => by simp only [client_simps]; exact ht) rfl

theorem validHistory_copyRange_general {w src dst len : ℕ} {s : Memory.State}
    (hsrc : src + len ≤ s.frontier) (hdst : dst + len ≤ s.frontier)
    (hwf : Memory.WellFormed w s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange ((src, dst), len))) := by
  unfold Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange
  refine validHistory_bind_step ?_ (validHistory_pure w _ ())
  have hinv : ∀ rem idx (t : Memory.State), idx + rem = len →
      src + len ≤ t.frontier → dst + len ≤ t.frontier → Memory.WellFormed w t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate (fun ((sb, db), i) => do
              let v ← Memory.read (sb + i)
              Memory.write (db + i) v
              pure (i + 1))
            (src, dst) rem idx)) := by
    intro rem
    induction rem with
    | zero => intro idx t _ _ _ _; exact validHistory_pure w t idx
    | succ rem ih =>
      intro idx t hsum hs hd hwf'
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (do
            let v ← Memory.read (src + idx)
            Memory.write (dst + idx) v
            pure (idx + 1))) :=
        validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hwf'.mem_fits _) (validHistory_pure w _ _))
      refine validHistory_bind_step hstep ?_
      have hwf'' := wellFormed_clientState hwf' hstep
      simp only [client_simps] at hwf'' ⊢
      exact ih (idx + 1) _ (by omega) hs hd hwf''
  exact hinv len 0 s (Nat.zero_add len) hsrc hdst hwf

theorem frontier_copyRange (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s
      (Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange d)).frontier = s.frontier := by
  rcases d with ⟨⟨src, dst⟩, len⟩
  unfold Cslib.Algorithms.WordRAM.OddCycleTransversal.copyRange
  simp only [client_simps]
  exact iterate_invariant_of _ _ (fun _ _ t => t.frontier = s.frontier)
    (fun _ idx t ht => by simp only [client_simps]; exact ht) rfl

end Papers.arxiv_2511_20338
