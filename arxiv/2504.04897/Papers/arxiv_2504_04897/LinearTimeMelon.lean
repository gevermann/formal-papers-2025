module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2504_04897.EternalVertexCover
public import Papers.arxiv_2504_04897.MelonCover
public import Papers.arxiv_2504_04897.MelonGraph
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2504_04897.MelonMixedBoth
import Papers.arxiv_2504_04897.MelonOddEven
import Papers.arxiv_2504_04897.MelonSingleEven
import Papers.arxiv_2504_04897.MelonSingleOdd
import Papers.arxiv_2504_04897.MelonSmall

/-!
# Linear-Time Algorithm for Minimum Eternal Vertex Cover on Melon Graphs

This module formalizes **Theorem `thm:melons`** of Calamoneri–Corò–Paesani (arXiv:2504.04897):
the minimum eternal vertex cover problem on melon graphs is solvable in linear time `O(|V| + |E|)`.

## Main Definitions and Results

1. **Unified closed-form formula (`melonEvcFormula`, `melonGraph_evc_eq_formula`,
   `IsKMelonGraph.evc_eq_formula`)**: combines all seven structural theorems (`oneMelon_evc_eq`,
   `twoMelon_evc_eq_vc`, `oddMelon_evc_eq_vc`, `evenMelon_evc_eq_vc_add_one`,
   `mixedMelon_both_evc_eq_vc_add_one`, `mixedMelon_singleOdd_evc_eq_vc_add_one`, and
   `mixedMelon_singleEven_evc_eq_vc`) into a single exact formula for `evc(G)` on every simple
   `k`-melon graph (`k ≥ 1`).
2. **Word-RAM linear-time decision algorithm (`MelonCSRInput`, `melonEvcDecisionSet`,
   `melonEvcDecider`, `melonEvc_decidesInTime`, `melonEvc_uniformLinearTime`,
   `melonEvc_linearTime`)**: a concrete read-only 26-register standard-basis Word-RAM program
   taking a melon graph in standard compressed sparse row (CSR) form and a budget `B : ℕ` (with
   no auxiliary hints or precomputed decomposition) and deciding `evc(G) ≤ B` in `O(|V| + |E|)`
   instructions.
-/

public section

namespace Papers.arxiv_2504_04897

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS

/-! ### Part 1: Unified Closed-Form Formula for All Simple Melon Graphs -/

/-- Closed-form formula for the minimum eternal vertex cover number `evc(melonGraph len)` of a
simple `k`-melon graph (`k ≥ 1`). -/
@[expose] def melonEvcFormula {k : ℕ} (len : Fin k → ℕ) : ℕ :=
  if hk1 : k = 1 then
    len ⟨0, by omega⟩
  else if hk2 : k = 2 then
    (len ⟨0, by omega⟩ + len ⟨1, by omega⟩ + 1) / 2
  else
    if (evenPathSet len).card = 0 then 1 + melonInnerBase len
    else if (evenPathSet len).card = 1 then 2 + melonInnerBase len
    else 3 + melonInnerBase len

/-- Unified structural theorem: for every `k ≥ 1` and every simple `k`-melon length vector `len`,
`eternalVertexCoverNum (melonGraph len) = melonEvcFormula len`. -/
theorem melonGraph_evc_eq_formula {k : ℕ} (hk : 1 ≤ k) {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) :
    eternalVertexCoverNum (melonGraph len) = (melonEvcFormula len : ℕ∞) := by
  unfold melonEvcFormula
  split_ifs with hk1 hk2 he0 he1
  · subst hk1
    exact oneMelon_evc_eq (hsimple.1 ⟨0, by omega⟩)
  · subst hk2
    have h := twoMelon_evc_eq_vc hsimple
    exact h.1.trans h.2
  · have hk3 : 3 ≤ k := by omega
    have hodd : IsOddMelonLengths len := fun i ↦ by
      by_contra hne
      have hev : Even (len i) := Nat.not_odd_iff_even.mp hne
      have hmem : i ∈ evenPathSet len := mem_evenPathSet.mpr hev
      exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    have h := oddMelon_evc_eq_vc (by omega : 2 ≤ k) hodd
    rw [h.1, h.2.1]
    congr 1
    have hcard : Nat.card (MelonVert len) = 2 + ∑ i : Fin k, (len i - 1) := by
      rw [Nat.card_eq_fintype_card, card_melonVert]
    have hsum : ∑ i : Fin k, (len i - 1) = 2 * melonInnerBase len := by
      rw [melonInnerBase_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := hodd i
      omega
    rw [hcard, hsum]
    omega
  · have hk3 : 3 ≤ k := by omega
    have h := mixedMelon_singleEven_evc_eq_vc hk3 hsimple he1
    exact h.1.trans h.2.1
  · have hk3 : 3 ≤ k := by omega
    have he2 : 2 ≤ (evenPathSet len).card := by omega
    have hvc := (melonGraph_vc_of_two_le_even hk3 hsimple.1 he2).1
    have hsum := card_evenPathSet_add_oddPathSet len
    by_cases ho0 : (oddPathSet len).card = 0
    · have heven : IsEvenMelonLengths len := fun i ↦ by
        by_contra hne
        have hodd : Odd (len i) := Nat.not_even_iff_odd.mp hne
        have hmem : i ∈ oddPathSet len := mem_oddPathSet.mpr hodd
        exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
      have h := (evenMelon_evc_eq_vc_add_one hk3 hsimple.1 heven).1
      rw [h, hvc]
      norm_cast
      omega
    · by_cases ho1 : (oddPathSet len).card = 1
      · have h := (mixedMelon_singleOdd_evc_eq_vc_add_one hk3 hsimple ho1).1
        rw [h, hvc]
        norm_cast
        omega
      · have ho2 : 2 ≤ (oddPathSet len).card := by omega
        have hk4 : 4 ≤ k := by omega
        have h := (mixedMelon_both_evc_eq_vc_add_one hk4 hsimple he2 ho2).1
        rw [h, hvc]
        norm_cast
        omega

/-- Formula transfer for any graph isomorphic to a simple `k`-melon graph (`IsKMelonGraph`). -/
theorem IsKMelonGraph.evc_eq_formula {V : Type*} {G : SimpleGraph V} {s t : V} {k : ℕ}
    (hG : IsKMelonGraph G s t k) :
    ∃ len : Fin k → ℕ, IsSimpleMelonLengths len ∧
      eternalVertexCoverNum G = (melonEvcFormula len : ℕ∞) := by
  obtain ⟨hk, len, hsimple, e, -, -⟩ := hG
  refine ⟨len, hsimple, ?_⟩
  rw [eternalVertexCoverNum_congr e.symm]
  exact melonGraph_evc_eq_formula hk hsimple

/-! ### Part 2: CSR Graph Input and Degree / Path Structure of Melon Graphs -/

/-- A concrete CSR-encoded instance of the Minimum Eternal Vertex Cover decision problem on
simple melon graphs: an undirected graph on `Fin n` with duplicate-free adjacency lists `adj`,
a budget `budget : ℕ`, and the promise that `graph` is a simple `k`-melon graph (`k ≥ 1`). -/
structure MelonCSRInput where
  /-- Number of vertices `|V|`. -/
  n : ℕ
  /-- Underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list is duplicate-free. -/
  adj_nodup : ∀ u, (adj u).Nodup
  /-- Adjacency lists represent `graph.Adj` faithfully. -/
  adj_mem_iff : ∀ u v, v ∈ adj u ↔ graph.Adj u v
  /-- Decision budget `B` (query: is `evc(graph) ≤ B`?). -/
  budget : ℕ
  /-- Promise that `graph` is a simple `k`-melon graph for some `k ≥ 1`. -/
  isMelon : ∃ (k : ℕ) (len : Fin k → ℕ),
    1 ≤ k ∧ IsSimpleMelonLengths len ∧ Nonempty (graph ≃g melonGraph len)

/-- Total number of directed arcs `2 |E|` stored in the CSR adjacency array. -/
@[expose] def MelonCSRInput.numArcs (I : MelonCSRInput) : ℕ :=
  csrOffset I.adj I.n

/-- Linear graph input size `|V| + 2 |E|`. -/
@[expose] def MelonCSRInput.size (I : MelonCSRInput) : ℕ :=
  I.n + I.numArcs

/-- Standard zero-hint CSR input word list: `[budget, n, off[0], ..., off[n], edges...]`.
In `Data.init I.encode`:
- `mem 0 = I.size + 3` (total word length),
- `mem 1 = I.budget`,
- `mem 2 = I.n`,
- `mem (3 + u) = csrOffset I.adj u` for `0 ≤ u ≤ I.n`,
- `mem (4 + I.n + csrOffset I.adj u + j) = (I.adj u)[j]` for `u : Fin I.n`, `j < (I.adj u).length`.
-/
@[expose] def MelonCSRInput.encode (I : MelonCSRInput) : List ℕ :=
  I.budget :: I.n ::
    ((List.range (I.n + 1)).map (csrOffset I.adj) ++
      (List.finRange I.n).flatMap fun u ↦ (I.adj u).map Fin.val)

/-- Decision problem: simple melon graphs whose eternal vertex cover number is at most `budget`. -/
@[expose] def melonEvcDecisionSet : Set MelonCSRInput :=
  {I | eternalVertexCoverNum I.graph ≤ (I.budget : ℕ∞)}

private theorem length_flatMap_take_melon {N : ℕ} (adj : Fin N → List (Fin N)) (u : ℕ) :
    (((List.finRange N).take u).flatMap fun v ↦ (adj v).map Fin.val).length =
      csrOffset adj u := by
  simp [csrOffset, List.length_flatMap]

private theorem getElem?_arcs_melon {N : ℕ} (adj : Fin N → List (Fin N)) (u : Fin N) (k : ℕ)
    (hk : k < (adj u).length) :
    ((List.finRange N).flatMap fun v ↦ (adj v).map Fin.val)[csrOffset adj u.val + k]? =
      some ((adj u)[k]).val := by
  have hsplit : List.finRange N =
      (List.finRange N).take u.val ++ u :: (List.finRange N).drop (u.val + 1) := by
    conv_lhs => rw [← List.take_append_drop u.val (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [length_flatMap_take_melon]; omega),
    length_flatMap_take_melon, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hk)]
  simp [hk]

/-- `Data.init I.encode` stores `I.adj` in CSR form at offsets base `3` and edge base `4 + I.n`. -/
theorem MelonCSRInput.csrAt_init (I : MelonCSRInput) {r : ℕ} :
    CSRAt I.adj 3 (4 + I.n) (Data.init I.encode : Data r).mem := by
  have hoffs : ((List.range (I.n + 1)).map (csrOffset I.adj)).length = I.n + 1 := by simp
  refine ⟨fun u hu ↦ ?_, fun u k hk ↦ ?_⟩
  · rw [show 3 + u = (u + 2) + 1 by omega, Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [MelonCSRInput.encode, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [hoffs]; omega)]
    simp [Nat.lt_succ_of_le hu]
  · rw [show 4 + I.n + csrOffset I.adj u.val + k =
        ((I.n + 1) + (csrOffset I.adj u.val + k) + 2) + 1 by omega,
      Data.init_mem_succ, List.getD_eq_getElem?_getD]
    simp only [MelonCSRInput.encode, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hoffs]; omega), hoffs, Nat.add_sub_cancel_left,
      getElem?_arcs_melon I.adj u k hk]
    rfl

private theorem MelonCSRInput.init_mem_budget (I : MelonCSRInput) {r : ℕ} :
    (Data.init I.encode : Data r).mem 1 = I.budget := by
  rw [show (1 : ℕ) = 0 + 1 by omega, Data.init_mem_succ]
  rfl

private theorem MelonCSRInput.init_mem_n (I : MelonCSRInput) {r : ℕ} :
    (Data.init I.encode : Data r).mem 2 = I.n := by
  rw [show (2 : ℕ) = 1 + 1 by omega, Data.init_mem_succ]
  rfl

private theorem fits_size_add_five {s w : ℕ} (hw : logWidth 3 s ≤ w) : Fits w (s + 5) := by
  refine Fits.mono ?_ hw
  set P := 2 ^ (Nat.log 2 s + 1)
  have hs : s < P := Nat.lt_pow_succ_log_self Nat.one_lt_two s
  have hP : 2 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hpow : 2 ^ (3 * (Nat.log 2 s + 1)) = P * (P * P) := by
    rw [Nat.mul_comm, pow_mul]; ring
  rw [fits_iff, logWidth, hpow]
  nlinarith

/-! ### Part 3: Degree and Neighbor Structure of Simple Melon Graphs -/

/-- The neighbor of `.sink` on path `i` in `melonGraph len`: `.source` if `len i = 1`, else
`.inner i ⟨0, _⟩`. -/
private def sinkNeighbor {k : ℕ} (len : Fin k → ℕ) (hpos : ∀ i, 1 ≤ len i) (i : Fin k) :
    MelonVert len :=
  if h : len i = 1 then .source else .inner i ⟨0, by have := hpos i; omega⟩

private theorem sinkNeighbor_eq_pathVert {k : ℕ} (len : Fin k → ℕ) (hpos : ∀ i, 1 ≤ len i)
    (i : Fin k) :
    sinkNeighbor len hpos i = pathVert len i 1 (hpos i) := by
  unfold sinkNeighbor
  by_cases h1 : len i = 1
  · simp only [h1, ↓reduceDIte]
    have heq : pathVert len i 1 (hpos i) = pathVert len i (len i) le_rfl := by
      congr 1; exact h1.symm
    rw [heq, pathVert_last len i (hpos i)]
  · simp only [h1, ↓reduceDIte]
    have hlt : 1 < len i := by have := hpos i; omega
    rw [pathVert_inner len i Nat.zero_lt_one hlt]

private theorem sinkNeighbor_adj {k : ℕ} (len : Fin k → ℕ) (hpos : ∀ i, 1 ≤ len i) (i : Fin k) :
    (melonGraph len).Adj .sink (sinkNeighbor len hpos i) := by
  rw [sinkNeighbor_eq_pathVert, ← pathVert_zero len i]
  exact melonGraph_adj_pathVert len i 0 (hpos i)

private theorem sinkNeighbor_injective {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) :
    Function.Injective (sinkNeighbor len hsimple.1) := by
  intro i₁ i₂ h
  unfold sinkNeighbor at h
  by_cases h1 : len i₁ = 1 <;> by_cases h2 : len i₂ = 1 <;> simp only [h1, h2, ↓reduceDIte] at h
  · exact hsimple.2 i₁ i₂ h1 h2
  · cases h
  · cases h
  · exact (MelonVert.inner.inj h).1

private theorem melonGraph_adj_sink_iff {k : ℕ} {len : Fin k → ℕ} (hpos : ∀ i, 1 ≤ len i)
    (v : MelonVert len) :
    (melonGraph len).Adj .sink v ↔ ∃ i : Fin k, v = sinkNeighbor len hpos i := by
  constructor
  · intro hadj
    cases v with
    | source =>
      obtain ⟨i, hi⟩ := (melonGraph_adj_sink_source len).mp hadj
      exact ⟨i, by unfold sinkNeighbor; simp [hi]⟩
    | sink => exact absurd hadj ((melonGraph len).loopless.irrefl .sink)
    | inner i j =>
      have hj0 : j.1 = 0 := (melonGraph_adj_sink_inner len i j).mp hadj
      have hne : len i ≠ 1 := by have := j.isLt; omega
      refine ⟨i, ?_⟩
      unfold sinkNeighbor
      simp only [hne, ↓reduceDIte]
      exact congrArg (MelonVert.inner i) (Fin.ext hj0)
  · rintro ⟨i, rfl⟩
    exact sinkNeighbor_adj len hpos i

private theorem adj_length_eq_card_neighbors (I : MelonCSRInput) (u : Fin I.n)
    [DecidableRel I.graph.Adj] :
    (I.adj u).length = (Finset.univ.filter fun v : Fin I.n ↦ I.graph.Adj u v).card := by
  rw [← List.toFinset_card_of_nodup (I.adj_nodup u)]
  congr 1
  ext v
  simp [I.adj_mem_iff]

private theorem card_neighbors_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) :
    (Finset.univ.filter fun v : V ↦ G.Adj u v).card =
      (Finset.univ.filter fun w : W ↦ H.Adj (e u) w).card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact e.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ h; exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact hw

private theorem melonGraph_deg_sink {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) [DecidableRel (melonGraph len).Adj] :
    (Finset.univ.filter fun w : MelonVert len ↦ (melonGraph len).Adj .sink w).card = k := by
  have h : Finset.univ.filter (fun w : MelonVert len ↦ (melonGraph len).Adj .sink w) =
      Finset.univ.image (sinkNeighbor len hsimple.1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      melonGraph_adj_sink_iff hsimple.1]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [h, Finset.card_image_of_injective _ (sinkNeighbor_injective hsimple), Finset.card_univ,
    Fintype.card_fin]

private theorem melonGraph_deg_source {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) [DecidableRel (melonGraph len).Adj] :
    (Finset.univ.filter fun w : MelonVert len ↦ (melonGraph len).Adj .source w).card = k := by
  have h := card_neighbors_congr (melonRevIso len) .source
  simp only [melonRevIso_source] at h
  exact h.trans (melonGraph_deg_sink hsimple)

private theorem melonGraph_inner_neighbors {k : ℕ} {len : Fin k → ℕ} (hpos : ∀ i, 1 ≤ len i)
    (i : Fin k) (j : Fin (len i - 1)) :
    ∀ w : MelonVert len,
      (melonGraph len).Adj (.inner i j) w ↔
        w = pathVert len i j.1 (by have := j.isLt; omega) ∨
        w = pathVert len i (j.1 + 2) (by have := j.isLt; omega) := by
  have hjlt := j.isLt
  have hself : pathVert len i (j.1 + 1) (by omega) = .inner i j :=
    pathVert_inner len i (by omega) (by omega)
  intro w
  constructor
  · intro hadj
    cases w with
    | source =>
      right
      have hlast : j.1 + 2 = len i := (melonGraph_adj_source_inner len i j).mp hadj.symm
      have heq : pathVert len i (j.1 + 2) (by omega) = pathVert len i (len i) le_rfl := by
        congr 1
      rw [heq, pathVert_last len i (hpos i)]
    | sink =>
      left
      have hj0 : j.1 = 0 := (melonGraph_adj_sink_inner len i j).mp hadj.symm
      have heq : pathVert len i j.1 (by omega) = pathVert len i 0 (Nat.zero_le _) := by congr 1
      rw [heq, pathVert_zero]
    | inner i' j' =>
      obtain ⟨rfl, hstep⟩ := (melonGraph_adj_inner_inner len i i' j j').mp hadj
      rcases hstep with h1 | h2
      · right
        have hlt : j.1 + 2 < len i := by have := j'.isLt; omega
        rw [pathVert_inner len i (by omega) hlt]
        exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
      · left
        have hjpos : 0 < j.1 := by omega
        rw [pathVert_inner len i hjpos (by omega)]
        exact congrArg (MelonVert.inner i) (Fin.ext (by dsimp; omega))
  · rintro (rfl | rfl)
    · rw [← hself]
      exact (melonGraph_adj_pathVert len i j.1 (by omega)).symm
    · rw [← hself]
      exact melonGraph_adj_pathVert len i (j.1 + 1) (by omega)

private theorem pathVert_prev_ne_next {k : ℕ} {len : Fin k → ℕ} (hpos : ∀ i, 1 ≤ len i)
    (i : Fin k) (j : Fin (len i - 1)) :
    pathVert len i j.1 (by have := j.isLt; omega) ≠
      pathVert len i (j.1 + 2) (by have := j.isLt; omega) := by
  have hjlt := j.isLt
  by_cases hj0 : j.1 = 0
  · have h1 : pathVert len i j.1 (by omega) = .sink := by
      have : pathVert len i j.1 (by omega) = pathVert len i 0 (Nat.zero_le _) := by congr 1
      rw [this, pathVert_zero]
    rw [h1]
    by_cases hlast : j.1 + 2 = len i
    · have h2 : pathVert len i (j.1 + 2) (by omega) = .source := by
        have : pathVert len i (j.1 + 2) (by omega) = pathVert len i (len i) le_rfl := by congr 1
        rw [this, pathVert_last len i (hpos i)]
      rw [h2]; intro h; cases h
    · rw [pathVert_inner len i (by omega) (by omega)]; intro h; cases h
  · rw [pathVert_inner len i (by omega) (by omega)]
    by_cases hlast : j.1 + 2 = len i
    · have h2 : pathVert len i (j.1 + 2) (by omega) = .source := by
        have : pathVert len i (j.1 + 2) (by omega) = pathVert len i (len i) le_rfl := by congr 1
        rw [this, pathVert_last len i (hpos i)]
      rw [h2]; intro h; cases h
    · rw [pathVert_inner len i (by omega) (by omega)]
      intro h
      have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj h).2)
      dsimp at this; omega

private theorem melonGraph_deg_inner {k : ℕ} {len : Fin k → ℕ} (hpos : ∀ i, 1 ≤ len i)
    (i : Fin k) (j : Fin (len i - 1)) [DecidableRel (melonGraph len).Adj] :
    (Finset.univ.filter fun w : MelonVert len ↦ (melonGraph len).Adj (.inner i j) w).card = 2 := by
  have h : Finset.univ.filter (fun w : MelonVert len ↦ (melonGraph len).Adj (.inner i j) w) =
      {pathVert len i j.1 (by have := j.isLt; omega),
       pathVert len i (j.1 + 2) (by have := j.isLt; omega)} := by
    ext w
    simp [melonGraph_inner_neighbors hpos i j w]
  rw [h, Finset.card_pair (pathVert_prev_ne_next hpos i j)]

private theorem melonCSR_adj_len (I : MelonCSRInput) {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (e : I.graph ≃g melonGraph len) (u : Fin I.n) :
    (I.adj u).length = match e u with
      | .source => k
      | .sink => k
      | .inner _ _ => 2 := by
  classical
  rw [adj_length_eq_card_neighbors, card_neighbors_congr e u]
  cases h : e u with
  | source => exact melonGraph_deg_source hsimple
  | sink => exact melonGraph_deg_sink hsimple
  | inner i j => exact melonGraph_deg_inner hsimple.1 i j

private theorem melonCSR_card_n (I : MelonCSRInput) {k : ℕ} {len : Fin k → ℕ}
    (e : I.graph ≃g melonGraph len) :
    I.n = 2 + ∑ i : Fin k, (len i - 1) := by
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, card_melonVert] at h
  exact h

/-! ### Part 4: Read-Only 26-Register Word-RAM Linear-Time Algorithm -/

/-! Register allocation for the read-only Word-RAM linear-time eternal vertex cover decider on
melon graphs (`26` registers, zero memory writes). -/
namespace MelonReg

/-- Constant `0` (initial register value). -/
abbrev rZero : Fin 26 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 26 := 1
/-- Constant `2`. -/
abbrev rTwo : Fin 26 := 2
/-- Constant `3` (also the CSR offset-array base address). -/
abbrev rThree : Fin 26 := 3
/-- Constant `4`. -/
abbrev rFour : Fin 26 := 4
/-- Input budget `B`. -/
abbrev rBudget : Fin 26 := 5
/-- Vertex count `n = |V|`. -/
abbrev rN : Fin 26 := 6
/-- CSR edge-array base address `4 + n`. -/
abbrev rEdgeBase : Fin 26 := 7
/-- Phase 1 vertex scan counter `u`. -/
abbrev rU : Fin 26 := 8
/-- Phase 1 flag: `1` iff some vertex of degree `1` has been observed (`k = 1`). -/
abbrev rHasDeg1 : Fin 26 := 9
/-- Phase 1 flag: `1` iff some vertex of degree `> 2` has been observed (`k ≥ 3`). -/
abbrev rHasTerm : Fin 26 := 10
/-- A terminal vertex of degree `> 2` found in Phase 1 (when `k ≥ 3`). -/
abbrev rTerm : Fin 26 := 11
/-- Outer loop cursor into the CSR edge list of `rTerm`. -/
abbrev rIdx : Fin 26 := 12
/-- Outer loop end offset `off[rTerm + 1]`. -/
abbrev rIdxEnd : Fin 26 := 13
/-- Previous vertex along the current internal path walk. -/
abbrev rPrev : Fin 26 := 14
/-- Current vertex along the current internal path walk. -/
abbrev rCur : Fin 26 := 15
/-- CSR offset `off[rCur]` of the current vertex. -/
abbrev rCurOff : Fin 26 := 16
/-- Degree of the current vertex (`rU` in Phase 1, `rCur` in Phase 2). -/
abbrev rDeg : Fin 26 := 17
/-- Second neighbor of `rCur` during the degree-2 path walk. -/
abbrev rNext : Fin 26 := 18
/-- Edge length `L` of the current path being walked. -/
abbrev rLen : Fin 26 := 19
/-- Running sum `B = ∑ (L_i - 1) / 2`. -/
abbrev rBase : Fin 26 := 20
/-- Running count `e = |P_e|` of even-length paths. -/
abbrev rEvenCnt : Fin 26 := 21
/-- Computed eternal vertex cover number `evc(G)`. -/
abbrev rEvc : Fin 26 := 22
/-- Scratch register 1. -/
abbrev rTmp1 : Fin 26 := 23
/-- Scratch register 2. -/
abbrev rTmp2 : Fin 26 := 24
/-- Output answer register (`1` iff `evc(G) ≤ B`). -/
abbrev rAns : Fin 26 := 25

end MelonReg

open MelonReg

/-- Setup routine: initialize constants `1..4`, load `budget = mem[1]`, `n = mem[2]`, and set
`rEdgeBase = 4 + n`. Takes `7` instructions. -/
@[expose] def melonSetupCode : Code .standard 26 := ram[
  rOne ← #1;
  rTwo ← #2;
  rThree ← #3;
  rFour ← #4;
  rBudget ← *rOne;
  rN ← *rTwo;
  rEdgeBase ← rFour + rN ]

/-- Phase 1 loop body: compute `deg(rU) = off[rU + 1] - off[rU]`, update `rHasDeg1` and
`rHasTerm` / `rTerm`, and increment `rU`. Takes at most `11` instructions. -/
@[expose] def melonPhase1Body : Code .standard 26 := ram[
  rTmp1 ← rThree + rU;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rDeg ← *rTmp1;
  rDeg ← rDeg - rTmp2;
  if rDeg = rOne then [
    rHasDeg1 ← rOne
  ] else [
    rTmp1 ← rZero
  ];
  if rTwo < rDeg then [
    rHasTerm ← rOne;
    rTerm ← rU
  ] else [
    rTmp1 ← rZero
  ];
  rU ← rU + rOne ]

/-- Subroutine: load `rCurOff = off[rCur]` and `rDeg = deg(rCur)`. Takes `5` instructions. -/
@[expose] def melonLoadCurDeg : Code .standard 26 := ram[
  rTmp1 ← rThree + rCur;
  rCurOff ← *rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rDeg ← *rTmp1;
  rDeg ← rDeg - rCurOff ]

/-- First half of inner path-walk body: step to the unique neighbor of `rCur` other than `rPrev`
and increment `rLen`. Takes at most `8` instructions. -/
@[expose] def melonInnerStep : Code .standard 26 := ram[
  rTmp1 ← rEdgeBase + rCurOff;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rNext ← *rTmp1;
  if rTmp2 = rPrev then [
    rPrev ← rCur;
    rCur ← rNext
  ] else [
    rPrev ← rCur;
    rCur ← rTmp2
  ];
  rLen ← rLen + rOne ]

/-- Inner path-walk body (executed while `deg(rCur) = 2`): step to the unique neighbor of `rCur`
other than `rPrev`, increment `rLen`, and reload `rCurOff`/`rDeg`. Takes at most `13`
instructions. -/
@[expose] def melonInnerBody : Code .standard 26 := ram[
  ⟪melonInnerStep⟫;
  ⟪melonLoadCurDeg⟫ ]

/-- Outer loop preamble: load the next neighbor of `rTerm`, initialize `rPrev = rTerm`, `rLen = 1`,
and load `rCurOff`/`rDeg`. Takes `9` instructions. -/
@[expose] def melonOuterPre : Code .standard 26 := ram[
  rTmp1 ← rEdgeBase + rIdx;
  rCur ← *rTmp1;
  rPrev ← rTerm;
  rLen ← rOne;
  ⟪melonLoadCurDeg⟫ ]

/-- Outer loop postamble: accumulate `(rLen - 1) / 2` into `rBase`, increment `rEvenCnt` when
`rLen` is even, and advance `rIdx`. Takes at most `7` instructions. -/
@[expose] def melonOuterPost : Code .standard 26 := ram[
  rTmp1 ← rLen - rOne;
  rTmp1 ← rTmp1 / rTwo;
  rBase ← rBase + rTmp1;
  rTmp2 ← rLen % rTwo;
  if rTmp2 = rZero then [
    rEvenCnt ← rEvenCnt + rOne
  ] else [
    rTmp1 ← rZero
  ];
  rIdx ← rIdx + rOne ]

/-- Outer path-enumeration body (for `rIdx < rIdxEnd`): walk one path from `rTerm` to the
opposite terminal, accumulate `(L - 1) / 2` into `rBase` and `[L % 2 = 0]` into `rEvenCnt`,
and advance `rIdx`. -/
@[expose] def melonOuterBody : Code .standard 26 := ram[
  ⟪melonOuterPre⟫;
  while rDeg = rTwo do [ ⟪melonInnerBody⟫ ];
  ⟪melonOuterPost⟫ ]

/-- Phase 2 (`k ≥ 3`) initialization: load `rIdx = off[rTerm]` and `rIdxEnd = off[rTerm + 1]`.
Takes `4` instructions. -/
@[expose] def melonPhase2Init : Code .standard 26 := ram[
  rTmp1 ← rThree + rTerm;
  rIdx ← *rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rIdxEnd ← *rTmp1 ]

/-- Phase 2 (`k ≥ 3`) final dispatch: set `rEvc = (1 or 2 or 3) + rBase` from `rEvenCnt`.
Takes at most `3` instructions. -/
@[expose] def melonPhase2Dispatch : Code .standard 26 := ram[
  if rEvenCnt = rZero then [
    rEvc ← rOne + rBase
  ] else [
    if rEvenCnt = rOne then [
      rEvc ← rTwo + rBase
    ] else [
      rEvc ← rThree + rBase
    ]
  ] ]

/-- Phase 2: compute `rEvc = evc(G)` from the Phase 1 flags (`k = 1` or `k = 2` in `O(1)`, or
`k ≥ 3` by walking the `k` paths from `rTerm` in `O(|V| + |E|)`). -/
@[expose] def melonPhase2Code : Code .standard 26 := ram[
  if rHasTerm = rZero then [
    if rHasDeg1 = rOne then [
      rEvc ← rN - rOne
    ] else [
      rTmp1 ← rN + rOne;
      rEvc ← rTmp1 / rTwo
    ]
  ] else [
    ⟪melonPhase2Init⟫;
    while rIdx < rIdxEnd do [ ⟪melonOuterBody⟫ ];
    ⟪melonPhase2Dispatch⟫
  ] ]

/-- Phase 3: compare `rBudget < rEvc` and write `rAns = 0` or `rAns = 1`. Takes `2` instructions. -/
@[expose] def melonPhase3Code : Code .standard 26 := ram[
  if rBudget < rEvc then [
    rAns ← #0
  ] else [
    rAns ← #1
  ] ]

/-- Complete read-only 26-register Word-RAM decision procedure for Minimum Eternal Vertex Cover
on melon graphs. Leaves the decision bit in register `rAns`. -/
@[expose] def melonEvcDecider : Code .standard 26 := ram[
  ⟪melonSetupCode⟫;
  while rU < rN do [ ⟪melonPhase1Body⟫ ];
  ⟪melonPhase2Code⟫;
  ⟪melonPhase3Code⟫ ]

/-! ### Part 5: Execution Correctness and Linear Time Bound -/

/-- Base read-only invariant preserved throughout the entire execution of `melonEvcDecider`. -/
private structure BaseInv (I : MelonCSRInput) (y : Data 26) : Prop where
  mem_eq : y.mem = (Data.init I.encode : Data 26).mem
  rZero_eq : y.regs rZero = 0
  rOne_eq : y.regs rOne = 1
  rTwo_eq : y.regs rTwo = 2
  rThree_eq : y.regs rThree = 3
  rFour_eq : y.regs rFour = 4
  rBudget_eq : y.regs rBudget = I.budget
  rN_eq : y.regs rN = I.n
  rEdgeBase_eq : y.regs rEdgeBase = 4 + I.n

/-- Phase 1 invariant after scanning vertices `0 .. u - 1`. -/
private structure Phase1Inv (I : MelonCSRInput) (y : Data 26) : Prop where
  base : BaseInv I y
  u_le : y.regs rU ≤ I.n
  hasDeg1_iff :
    y.regs rHasDeg1 = if ∃ v : Fin I.n, v.1 < y.regs rU ∧ (I.adj v).length = 1 then 1 else 0
  hasTerm_iff :
    y.regs rHasTerm = if ∃ v : Fin I.n, v.1 < y.regs rU ∧ 2 < (I.adj v).length then 1 else 0
  term_spec : y.regs rHasTerm = 1 →
    ∃ ht : y.regs rTerm < I.n, 2 < (I.adj ⟨y.regs rTerm, ht⟩).length
  rBase_zero : y.regs rBase = 0
  rEvenCnt_zero : y.regs rEvenCnt = 0

private theorem melonSetupCode_spec (I : MelonCSRInput) {w : ℕ}
    (hw : Fits w (I.size + 5)) :
    ∃ y, ExecWithin w melonSetupCode (.init I.encode) y 7 ∧
      Phase1Inv I y ∧ y.regs rU = 0 := by
  have hmem1 : (Data.init I.encode : Data 26).mem 1 = I.budget := I.init_mem_budget
  have hmem2 : (Data.init I.encode : Data 26).mem 2 = I.n := I.init_mem_n
  have hfit : ∀ v ≤ I.size + 5, Fits w v := fun _ hv ↦ hw.of_le hv
  have hN_le : I.n ≤ I.size := Nat.le_add_right _ _
  refine WP.exists_execWithin ?_
  unfold melonSetupCode
  wram_exec [Data.init_regs, hmem1, hmem2, hfit]
  refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals wram_simp [Data.init_regs]
  all_goals try omega
  · simp
  · simp
  · simp

private theorem melonPhase1Body_spec (I : MelonCSRInput) {w : ℕ}
    (hw : Fits w (I.size + 5)) {y : Data 26}
    (hI : Phase1Inv I y) (hc : (Cond.lt rU rN).Holds y) :
    ∃ y', ExecWithin w melonPhase1Body y y' 12 ∧
      Phase1Inv I y' ∧ I.n - y'.regs rU < I.n - y.regs rU := by
  have hb := hI.base
  have hcsr : CSRAt I.adj 3 (4 + I.n) y.mem := hb.mem_eq ▸ I.csrAt_init
  have hu_lt : y.regs rU < I.n := by
    simp only [Cond.holds_lt] at hc; rw [hb.rN_eq] at hc; exact hc
  let uFin : Fin I.n := ⟨y.regs rU, hu_lt⟩
  have hoff0 : y.mem (3 + y.regs rU) = csrOffset I.adj (y.regs rU) := hcsr.1 _ (by omega)
  have hoff1 : y.mem (3 + y.regs rU + 1) = csrOffset I.adj (y.regs rU + 1) := by
    rw [Nat.add_assoc]; exact hcsr.1 _ (by omega)
  have hsucc : csrOffset I.adj (y.regs rU + 1) =
      csrOffset I.adj (y.regs rU) + (I.adj uFin).length :=
    csrOffset_succ I.adj hu_lt
  have hoff1_le : csrOffset I.adj (y.regs rU + 1) ≤ I.numArcs :=
    csrOffset_mono I.adj (by omega)
  have hN_le : I.n ≤ I.size := Nat.le_add_right _ _
  have hA_le : I.numArcs ≤ I.size := Nat.le_add_left _ _
  have hfit : ∀ v ≤ I.size + 5, Fits w v := fun _ hv ↦ hw.of_le hv
  have hsub : csrOffset I.adj (y.regs rU + 1) - csrOffset I.adj (y.regs rU) =
      (I.adj uFin).length := by omega
  refine WP.exists_execWithin ?_
  unfold melonPhase1Body
  wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq, hb.rBudget_eq,
    hb.rN_eq, hb.rEdgeBase_eq, hoff0, hoff1, hsub, hfit]
  · refine ⟨⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
      hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rBase_zero, hI.rEvenCnt_zero]
    all_goals try omega
    · have hex : ∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ (I.adj v).length = 1 :=
        ⟨uFin, by dsimp [uFin]; omega, by assumption⟩
      simp [hex]
    · rw [hI.hasTerm_iff]
      have hiff : (∃ v : Fin I.n, v.1 < y.regs rU ∧ 2 < (I.adj v).length) ↔
          (∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ 2 < (I.adj v).length) := by
        constructor
        · rintro ⟨v, hv, hd⟩; exact ⟨v, by omega, hd⟩
        · rintro ⟨v, hv, hd⟩
          by_cases hveq : v.1 = y.regs rU
          · have : v = uFin := Fin.ext hveq; subst this; omega
          · exact ⟨v, by omega, hd⟩
      simp [hiff]
    · exact hI.term_spec
  · refine ⟨⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
      hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rBase_zero, hI.rEvenCnt_zero]
    all_goals try omega
    · rw [hI.hasDeg1_iff]
      have hiff : (∃ v : Fin I.n, v.1 < y.regs rU ∧ (I.adj v).length = 1) ↔
          (∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ (I.adj v).length = 1) := by
        constructor
        · rintro ⟨v, hv, hd⟩; exact ⟨v, by omega, hd⟩
        · rintro ⟨v, hv, hd⟩
          by_cases hveq : v.1 = y.regs rU
          · have : v = uFin := Fin.ext hveq; subst this; omega
          · exact ⟨v, by omega, hd⟩
      simp [hiff]
    · have hex : ∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ 2 < (I.adj v).length :=
        ⟨uFin, by dsimp [uFin]; omega, by assumption⟩
      simp [hex]
    · intro _; exact ⟨hu_lt, by assumption⟩
  · refine ⟨⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
      hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rBase_zero, hI.rEvenCnt_zero]
    all_goals try omega
    · rw [hI.hasDeg1_iff]
      have hiff : (∃ v : Fin I.n, v.1 < y.regs rU ∧ (I.adj v).length = 1) ↔
          (∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ (I.adj v).length = 1) := by
        constructor
        · rintro ⟨v, hv, hd⟩; exact ⟨v, by omega, hd⟩
        · rintro ⟨v, hv, hd⟩
          by_cases hveq : v.1 = y.regs rU
          · have : v = uFin := Fin.ext hveq; subst this; omega
          · exact ⟨v, by omega, hd⟩
      simp [hiff]
    · rw [hI.hasTerm_iff]
      have hiff : (∃ v : Fin I.n, v.1 < y.regs rU ∧ 2 < (I.adj v).length) ↔
          (∃ v : Fin I.n, v.1 ≤ y.regs rU ∧ 2 < (I.adj v).length) := by
        constructor
        · rintro ⟨v, hv, hd⟩; exact ⟨v, by omega, hd⟩
        · rintro ⟨v, hv, hd⟩
          by_cases hveq : v.1 = y.regs rU
          · have : v = uFin := Fin.ext hveq; subst this; omega
          · exact ⟨v, by omega, hd⟩
      simp [hiff]
    · exact hI.term_spec

/-- Helper: when a vertex `u : Fin I.n` has `e u = .inner i j`, its 2-element adjacency list
contains the two neighbors `e.symm (pathVert len i j.1)` and `e.symm (pathVert len i (j.1 + 2))`
in one of the two orders; picking the element different from `prev = e.symm (pathVert len i j.1)`
always yields `e.symm (pathVert len i (j.1 + 2))`. -/
private theorem inner_next_neighbor (I : MelonCSRInput) {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (e : I.graph ≃g melonGraph len)
    (u prev : Fin I.n) (i : Fin k) (j : Fin (len i - 1))
    (hu : e u = .inner i j)
    (hprev : e prev = pathVert len i j.1 (by have := j.isLt; omega))
    (hlen2 : (I.adj u).length = 2) :
    (if ((I.adj u)[0]'(by omega)).1 = prev.1 then
        ((I.adj u)[1]'(by omega)).1
      else ((I.adj u)[0]'(by omega)).1) =
      (e.symm (pathVert len i (j.1 + 2) (by have := j.isLt; omega))).1 := by
  have hjlt := j.isLt
  let a : Fin I.n := (I.adj u)[0]'(by omega)
  let b : Fin I.n := (I.adj u)[1]'(by omega)
  have hne : a ≠ b := by
    have hnd := I.adj_nodup u
    intro hab
    have := hnd.getElem_inj_iff.mp hab
    omega
  have ha_adj : (melonGraph len).Adj (.inner i j) (e a) := by
    rw [← hu, e.map_rel_iff, ← I.adj_mem_iff]
    exact List.getElem_mem (by omega)
  have hb_adj : (melonGraph len).Adj (.inner i j) (e b) := by
    rw [← hu, e.map_rel_iff, ← I.adj_mem_iff]
    exact List.getElem_mem (by omega)
  have ha_or := (melonGraph_inner_neighbors hsimple.1 i j (e a)).mp ha_adj
  have hb_or := (melonGraph_inner_neighbors hsimple.1 i j (e b)).mp hb_adj
  have ha_eq : a = prev ∨ a = e.symm (pathVert len i (j.1 + 2) (by omega)) := by
    rcases ha_or with h | h
    · left; exact e.injective (h.trans hprev.symm)
    · right; exact e.injective (h.trans (e.apply_symm_apply _).symm)
  have hb_eq : b = prev ∨ b = e.symm (pathVert len i (j.1 + 2) (by omega)) := by
    rcases hb_or with h | h
    · left; exact e.injective (h.trans hprev.symm)
    · right; exact e.injective (h.trans (e.apply_symm_apply _).symm)
  change (if a.1 = prev.1 then b.1 else a.1) = _
  split_ifs with h1
  · have hap : a = prev := Fin.ext h1
    rcases hb_eq with hbp | hbn
    · exact absurd (hap.trans hbp.symm) hne
    · exact congrArg Fin.val hbn
  · rcases ha_eq with hap | han
    · exact absurd (congrArg Fin.val hap) h1
    · exact congrArg Fin.val han

/-- Inner path-walk invariant at step `step` (`1 ≤ step ≤ len i`) along path `i`. -/
private structure InnerInv (I : MelonCSRInput) {k : ℕ} {len : Fin k → ℕ}
    (e : I.graph ≃g melonGraph len) (i : Fin k) (y : Data 26)
    (termVal idxVal idxEndVal baseVal evenVal : ℕ) : Prop where
  base : BaseInv I y
  rTerm_eq : y.regs rTerm = termVal
  rIdx_eq : y.regs rIdx = idxVal
  rIdxEnd_eq : y.regs rIdxEnd = idxEndVal
  rBase_eq : y.regs rBase = baseVal
  rEvenCnt_eq : y.regs rEvenCnt = evenVal
  len_pos : 1 ≤ y.regs rLen
  len_le : y.regs rLen ≤ len i
  prev_lt : y.regs rPrev < I.n
  cur_lt : y.regs rCur < I.n
  prev_eq : e ⟨y.regs rPrev, prev_lt⟩ = pathVert len i (y.regs rLen - 1) (by omega)
  cur_eq : e ⟨y.regs rCur, cur_lt⟩ = pathVert len i (y.regs rLen) len_le
  curOff_eq : y.regs rCurOff = csrOffset I.adj (y.regs rCur)
  deg_eq : y.regs rDeg = (I.adj ⟨y.regs rCur, cur_lt⟩).length

private theorem melonInnerBody_spec (I : MelonCSRInput) {k : ℕ} (hk3 : 3 ≤ k)
    {len : Fin k → ℕ} (hsimple : IsSimpleMelonLengths len)
    (e : I.graph ≃g melonGraph len) (i : Fin k) {w : ℕ} (hw : Fits w (I.size + 5))
    {termVal idxVal idxEndVal baseVal evenVal : ℕ} {y : Data 26}
    (hI : InnerInv I e i y termVal idxVal idxEndVal baseVal evenVal)
    (hc : (Cond.eq rDeg rTwo).Holds y) :
    ∃ y', ExecWithin w melonInnerBody y y' 14 ∧
      InnerInv I e i y' termVal idxVal idxEndVal baseVal evenVal ∧
      len i - y'.regs rLen < len i - y.regs rLen := by
  have hb := hI.base
  have hcsr : CSRAt I.adj 3 (4 + I.n) y.mem := hb.mem_eq ▸ I.csrAt_init
  have hlen_pos := hI.len_pos
  have hlen_le := hI.len_le
  have hdeg2 : (I.adj ⟨y.regs rCur, hI.cur_lt⟩).length = 2 := by
    simp only [Cond.holds_eq] at hc; rw [hI.deg_eq, hb.rTwo_eq] at hc; exact hc
  have hcur_ne_last : y.regs rLen < len i := by
    by_contra hge
    have heq : y.regs rLen = len i := by omega
    have hsrc : e ⟨y.regs rCur, hI.cur_lt⟩ = .source := by
      rw [hI.cur_eq]
      have : pathVert len i (y.regs rLen) hI.len_le = pathVert len i (len i) le_rfl := by
        congr 1
      rw [this, pathVert_last len i (hsimple.1 i)]
    have hdk := melonCSR_adj_len I hsimple e ⟨y.regs rCur, hI.cur_lt⟩
    rw [hsrc] at hdk; dsimp only at hdk; omega
  let jFin : Fin (len i - 1) := ⟨y.regs rLen - 1, by omega⟩
  have hcur_inner : e ⟨y.regs rCur, hI.cur_lt⟩ = .inner i jFin := by
    rw [hI.cur_eq, pathVert_inner len i (by omega) hcur_ne_last]
  let uFin : Fin I.n := ⟨y.regs rCur, hI.cur_lt⟩
  let prevFin : Fin I.n := ⟨y.regs rPrev, hI.prev_lt⟩
  have hdeg2' : (I.adj uFin).length = 2 := hdeg2
  have hnext_val := inner_next_neighbor I hsimple e uFin prevFin i jFin hcur_inner
    hI.prev_eq hdeg2'
  let nextFin : Fin I.n := e.symm (pathVert len i (jFin.1 + 2) (by omega))
  have hnext_eq : e nextFin = pathVert len i (y.regs rLen + 1) (by omega) := by
    dsimp [nextFin]; rw [e.apply_symm_apply]; congr 1; dsimp [jFin]; omega
  have ha0 : y.mem (4 + I.n + csrOffset I.adj (y.regs rCur)) = ((I.adj uFin)[0]'(by omega)).1 := by
    have := hcsr.2 uFin 0 (by omega); simpa using this
  have ha1 : y.mem (4 + I.n + csrOffset I.adj (y.regs rCur) + 1) =
      ((I.adj uFin)[1]'(by omega)).1 := hcsr.2 uFin 1 (by omega)
  have hoff_next0 : y.mem (3 + nextFin.1) = csrOffset I.adj nextFin.1 := hcsr.1 _ (by omega)
  have hoff_next1 : y.mem (3 + nextFin.1 + 1) = csrOffset I.adj (nextFin.1 + 1) := by
    rw [Nat.add_assoc]; exact hcsr.1 _ (by omega)
  have hsucc_next : csrOffset I.adj (nextFin.1 + 1) =
      csrOffset I.adj nextFin.1 + (I.adj nextFin).length := by
    have := csrOffset_succ I.adj nextFin.isLt; simpa only [Fin.eta] using this
  have hsub_next : csrOffset I.adj (nextFin.1 + 1) - csrOffset I.adj nextFin.1 =
      (I.adj nextFin).length := by omega
  have hcur_lt := hI.cur_lt
  have hcur_off_bound : csrOffset I.adj (y.regs rCur) + 2 ≤ I.numArcs := by
    have h1 := csrOffset_succ I.adj hcur_lt
    have h2 := csrOffset_mono I.adj (by omega : y.regs rCur + 1 ≤ I.n)
    unfold MelonCSRInput.numArcs; omega
  have hnext_off_bound : csrOffset I.adj (nextFin.1 + 1) ≤ I.numArcs :=
    csrOffset_mono I.adj (by omega)
  have hlen_bound : y.regs rLen + 1 ≤ I.n := by
    have hcard := melonCSR_card_n I e
    have hle_sum : len i - 1 ≤ ∑ t : Fin k, (len t - 1) :=
      Finset.single_le_sum (f := fun t : Fin k ↦ len t - 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hsize_eq : I.size = I.n + I.numArcs := rfl
  have hfit : ∀ v ≤ I.size + 5, Fits w v := fun _ hv ↦ hw.of_le hv
  -- Step 1: Execute `melonInnerStep` (≤ 9 instructions), advancing `rPrev`, `rCur`, `rLen`.
  have hstep : ∃ y1, ExecWithin w melonInnerStep y y1 9 ∧
      BaseInv I y1 ∧ y1.regs rTerm = termVal ∧ y1.regs rIdx = idxVal ∧
      y1.regs rIdxEnd = idxEndVal ∧ y1.regs rBase = baseVal ∧ y1.regs rEvenCnt = evenVal ∧
      y1.regs rPrev = y.regs rCur ∧ y1.regs rCur = nextFin.1 ∧ y1.regs rLen = y.regs rLen + 1 := by
    refine WP.exists_execWithin ?_
    unfold melonInnerStep
    wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq, hb.rBudget_eq,
      hb.rN_eq, hb.rEdgeBase_eq, hI.rTerm_eq, hI.rIdx_eq, hI.rIdxEnd_eq, hI.rBase_eq,
      hI.rEvenCnt_eq, hI.curOff_eq, ha0, ha1, hfit]
    · have hc0 : ((I.adj uFin)[0]'(by omega)).1 = prevFin.1 := by assumption
      have hnb : ((I.adj uFin)[1]'(by omega)).1 = nextFin.1 := by
        simp only [hc0, ↓reduceIte] at hnext_val; exact hnext_val
      refine ⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
        hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rTerm_eq, hI.rIdx_eq, hI.rIdxEnd_eq,
        hI.rBase_eq, hI.rEvenCnt_eq, hnb]
    · have hc0 : ((I.adj uFin)[0]'(by omega)).1 ≠ prevFin.1 := by assumption
      have hna : ((I.adj uFin)[0]'(by omega)).1 = nextFin.1 := by
        simp only [hc0, ↓reduceIte] at hnext_val; exact hnext_val
      refine ⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
        hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rTerm_eq, hI.rIdx_eq, hI.rIdxEnd_eq,
        hI.rBase_eq, hI.rEvenCnt_eq, hna]
  obtain ⟨y1, hy1, hb1, ht1, hi1, hie1, hba1, hev1, hp1, hc1, hl1⟩ := hstep
  -- Step 2: Execute `melonLoadCurDeg` (5 instructions) on `y1`.
  have hmem_eq1 : y1.mem = y.mem := hb1.mem_eq.trans hb.mem_eq.symm
  have hoff_next0' : y1.mem (3 + nextFin.1) = csrOffset I.adj nextFin.1 := hmem_eq1 ▸ hoff_next0
  have hoff_next1' : y1.mem (3 + nextFin.1 + 1) = csrOffset I.adj (nextFin.1 + 1) :=
    hmem_eq1 ▸ hoff_next1
  have hload : ∃ y2, ExecWithin w melonLoadCurDeg y1 y2 5 ∧
      InnerInv I e i y2 termVal idxVal idxEndVal baseVal evenVal ∧
      len i - y2.regs rLen < len i - y.regs rLen := by
    refine WP.exists_execWithin ?_
    unfold melonLoadCurDeg
    wram_exec [hb1.rThree_eq, hb1.rOne_eq, hc1, hoff_next0', hoff_next1', hsub_next, hfit]
    refine ⟨⟨⟨hb1.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [hb1.rZero_eq, hb1.rOne_eq, hb1.rTwo_eq, hb1.rThree_eq, hb1.rFour_eq,
      hb1.rBudget_eq, hb1.rN_eq, hb1.rEdgeBase_eq, ht1, hi1, hie1, hba1, hev1, hp1, hc1, hl1]
    all_goals try omega
    · simpa [Nat.add_sub_cancel] using hI.cur_eq
  obtain ⟨y2, hy2, hI2, hdec⟩ := hload
  exact ⟨y2, (hy1.seq hy2).mono (by omega), hI2, hdec⟩

/-- Bijection between the positions `Fin k` in `I.adj term` (when `e term = .sink`) and the
path indices `Fin k`, sending `j` to the unique path `σ j` whose first vertex from `.sink` is
`e ((I.adj term)[j])`. -/
private theorem exists_pathOrder_equiv (I : MelonCSRInput) {k : ℕ} {len : Fin k → ℕ}
    (hsimple : IsSimpleMelonLengths len) (e : I.graph ≃g melonGraph len)
    (term : Fin I.n) (hterm : e term = .sink) (hlen : (I.adj term).length = k) :
    ∃ σ : Fin k ≃ Fin k, ∀ j : Fin k,
      e ((I.adj term)[j.1]'(by omega)) = sinkNeighbor len hsimple.1 (σ j) := by
  have hex : ∀ j : Fin k, ∃ i : Fin k,
      e ((I.adj term)[j.1]'(by omega)) = sinkNeighbor len hsimple.1 i := by
    intro j
    have hadj : (melonGraph len).Adj .sink (e ((I.adj term)[j.1]'(by omega))) := by
      rw [← hterm, e.map_rel_iff, ← I.adj_mem_iff]
      exact List.getElem_mem (by omega)
    exact (melonGraph_adj_sink_iff hsimple.1 _).mp hadj
  let f : Fin k → Fin k := fun j ↦ Classical.choose (hex j)
  have hf_spec : ∀ j : Fin k,
      e ((I.adj term)[j.1]'(by omega)) = sinkNeighbor len hsimple.1 (f j) :=
    fun j ↦ Classical.choose_spec (hex j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have h1 : e ((I.adj term)[j₁.1]'(by omega)) = e ((I.adj term)[j₂.1]'(by omega)) := by
      rw [hf_spec j₁, hf_spec j₂, h]
    have h2 := e.injective h1
    have hnd := I.adj_nodup term
    exact Fin.ext (hnd.getElem_inj_iff.mp h2)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩

/-- Outer loop invariant after processing `m` paths (`0 ≤ m ≤ k`), parametrized by remaining
iterations `rem = k - m` and current index `m : ℕ` (for `ExecWithin.loop_invariant_state_charged`).
-/
private structure OuterInv (I : MelonCSRInput) {k : ℕ} (len : Fin k → ℕ)
    (term : Fin I.n) (σ : Fin k ≃ Fin k) (rem m : ℕ) (y : Data 26) : Prop where
  base : BaseInv I y
  rem_add_m : rem + m = k
  rTerm_eq : y.regs rTerm = term.1
  rIdx_eq : y.regs rIdx = csrOffset I.adj term.1 + m
  rIdxEnd_eq : y.regs rIdxEnd = csrOffset I.adj term.1 + k
  rBase_eq : y.regs rBase =
    ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), (len (σ j) - 1) / 2
  rEvenCnt_eq : y.regs rEvenCnt =
    (Finset.univ.filter fun j : Fin k ↦ j.1 < m ∧ Even (len (σ j))).card

private theorem melonOuterBody_spec (I : MelonCSRInput) {k : ℕ} (hk3 : 3 ≤ k)
    {len : Fin k → ℕ} (hsimple : IsSimpleMelonLengths len)
    (e : I.graph ≃g melonGraph len) (term : Fin I.n) (hterm : e term = .sink)
    (hlen : (I.adj term).length = k) (σ : Fin k ≃ Fin k)
    (hσ : ∀ j : Fin k, e ((I.adj term)[j.1]'(by omega)) = sinkNeighbor len hsimple.1 (σ j))
    {w : ℕ} (hw : Fits w (I.size + 5)) :
    ∀ rem m (y : Data 26), OuterInv I len term σ (rem + 1) m y →
      (Cond.lt rIdx rIdxEnd).Holds y ∧
      ∃ y', ExecWithin w melonOuterBody y y'
          (16 * ((if hm : m < k then len (σ ⟨m, hm⟩) - 1 else 0) + 1) + 19) ∧
        OuterInv I len term σ rem (m + 1) y' := by
  intro rem m y hI
  have hb := hI.base
  have hcsr : CSRAt I.adj 3 (4 + I.n) y.mem := hb.mem_eq ▸ I.csrAt_init
  have hm_lt : m < k := by have := hI.rem_add_m; omega
  have hcond : (Cond.lt rIdx rIdxEnd).Holds y := by
    simp only [Cond.holds_lt, hI.rIdx_eq, hI.rIdxEnd_eq]; omega
  refine ⟨hcond, ?_⟩
  let jFin : Fin k := ⟨m, hm_lt⟩
  let i : Fin k := σ jFin
  let cur0 : Fin I.n := (I.adj term)[m]'(by omega)
  have hcur0_eq : e cur0 = pathVert len i 1 (hsimple.1 i) := by
    rw [← sinkNeighbor_eq_pathVert]; exact hσ jFin
  have hmem_cur0 : y.mem (4 + I.n + (csrOffset I.adj term.1 + m)) = cur0.1 := by
    rw [← Nat.add_assoc]; exact hcsr.2 term m (by omega)
  have hoff_c0 : y.mem (3 + cur0.1) = csrOffset I.adj cur0.1 := hcsr.1 _ (by omega)
  have hoff_c1 : y.mem (3 + cur0.1 + 1) = csrOffset I.adj (cur0.1 + 1) := by
    rw [Nat.add_assoc]; exact hcsr.1 _ (by omega)
  have hsucc_c0 : csrOffset I.adj (cur0.1 + 1) =
      csrOffset I.adj cur0.1 + (I.adj cur0).length := by
    have := csrOffset_succ I.adj cur0.isLt; simpa only [Fin.eta] using this
  have hsub_c0 : csrOffset I.adj (cur0.1 + 1) - csrOffset I.adj cur0.1 =
      (I.adj cur0).length := by omega
  have hoff_t_bound : csrOffset I.adj term.1 + k ≤ I.numArcs := by
    have h1 := csrOffset_succ I.adj term.isLt
    simp only [Fin.eta] at h1
    have h2 := csrOffset_mono I.adj (by omega : term.1 + 1 ≤ I.n)
    unfold MelonCSRInput.numArcs; omega
  have hoff_c_bound : csrOffset I.adj (cur0.1 + 1) ≤ I.numArcs :=
    csrOffset_mono I.adj (by omega)
  have hsize_eq : I.size = I.n + I.numArcs := rfl
  have hfit : ∀ v ≤ I.size + 5, Fits w v := fun _ hv ↦ hw.of_le hv
  -- Step 1: Execute preamble before inner while loop (9 instructions).
  have hpre : ∃ y1, ExecWithin w melonOuterPre y y1 9 ∧
      InnerInv I e i y1 term.1 (csrOffset I.adj term.1 + m) (csrOffset I.adj term.1 + k)
        (y.regs rBase) (y.regs rEvenCnt) ∧ y1.regs rLen = 1 := by
    refine WP.exists_execWithin ?_
    unfold melonOuterPre melonLoadCurDeg
    wram_exec [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq, hb.rBudget_eq,
      hb.rN_eq, hb.rEdgeBase_eq, hI.rTerm_eq, hI.rIdx_eq, hI.rIdxEnd_eq, hmem_cur0,
      hoff_c0, hoff_c1, hsub_c0, hfit]
    refine ⟨⟨⟨hb.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals wram_simp [hb.rZero_eq, hb.rOne_eq, hb.rTwo_eq, hb.rThree_eq, hb.rFour_eq,
      hb.rBudget_eq, hb.rN_eq, hb.rEdgeBase_eq, hI.rTerm_eq, hI.rIdx_eq, hI.rIdxEnd_eq]
    all_goals try omega
    · exact hsimple.1 i
    · simpa [pathVert_zero] using hterm
  obtain ⟨y1, hy1, hI1, hlen1⟩ := hpre
  -- Step 2: Execute inner while loop (`len i - 1` iterations, each ≤ 14 steps).
  obtain ⟨y2, hy2, hI2, hc2⟩ := ExecWithin.loop_invariant (cond := .eq rDeg rTwo)
    (body := melonInnerBody)
    (InnerInv I e i · term.1 (csrOffset I.adj term.1 + m) (csrOffset I.adj term.1 + k)
      (y.regs rBase) (y.regs rEvenCnt))
    (fun z ↦ len i - z.regs rLen) (T := 14)
    (fun z hz hcz ↦ melonInnerBody_spec I hk3 hsimple e i hw hz hcz) hI1
  have hy2_len : y2.regs rLen = len i := by
    by_contra hne
    have hlt : y2.regs rLen < len i := by have := hI2.len_le; omega
    have hpos2 : 1 ≤ y2.regs rLen := hI2.len_pos
    have hinner : e ⟨y2.regs rCur, hI2.cur_lt⟩ = .inner i ⟨y2.regs rLen - 1, by omega⟩ := by
      rw [hI2.cur_eq, pathVert_inner len i (by omega) hlt]
    have hd2 : (I.adj ⟨y2.regs rCur, hI2.cur_lt⟩).length = 2 := by
      rw [melonCSR_adj_len I hsimple e, hinner]
    apply hc2
    simp only [Cond.holds_eq, hI2.deg_eq, hI2.base.rTwo_eq, hd2]
  -- Step 3: Execute post-loop accumulator update (≤ 8 instructions).
  have hcard_n := melonCSR_card_n I e
  have hlen_le_n : len i ≤ I.n := by
    have hle := Finset.single_le_sum (f := fun t : Fin k ↦ len t - 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hbase_le : y.regs rBase + (len i - 1) / 2 ≤ I.n := by
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1),
        (len (σ j) - 1) / 2 ≤ ∑ j : Fin k, (len (σ j) - 1) := by
      refine (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)).trans ?_
      exact Finset.sum_le_sum fun _ _ ↦ Nat.div_le_self _ _
    have hbij : ∑ j : Fin k, (len (σ j) - 1) = ∑ t : Fin k, (len t - 1) :=
      Equiv.sum_comp σ (fun t ↦ len t - 1)
    have hstep : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1), (len (σ j) - 1) / 2 =
        y.regs rBase + (len i - 1) / 2 := by
      rw [hI.rBase_eq]
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
          insert jFin (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jFin]; omega
      rw [hfilt, Finset.sum_insert (by simp [jFin]), Nat.add_comm]
    omega
  have heven_le : y.regs rEvenCnt + 1 ≤ I.numArcs := by
    have hc_le : (Finset.univ.filter fun j : Fin k ↦ j.1 < m ∧ Even (len (σ j))).card ≤ m := by
      calc (Finset.univ.filter fun j : Fin k ↦ j.1 < m ∧ Even (len (σ j))).card
          ≤ (Finset.univ.filter fun j : Fin k ↦ j.1 < m).card :=
            Finset.card_le_card fun _ h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.1
        _ ≤ m := by
            have hsub : (Finset.univ.filter fun j : Fin k ↦ j.1 < m).image Fin.val ⊆
                Finset.range m := by
              intro a ha
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
            exact h1
    rw [hI.rEvenCnt_eq]; omega
  have hpost : ∃ y3, ExecWithin w melonOuterPost y2 y3 8 ∧
      OuterInv I len term σ rem (m + 1) y3 := by
    have hb2 := hI2.base
    refine WP.exists_execWithin ?_
    unfold melonOuterPost
    wram_exec [hb2.rZero_eq, hb2.rOne_eq, hb2.rTwo_eq, hb2.rThree_eq, hb2.rFour_eq,
      hb2.rBudget_eq, hb2.rN_eq, hb2.rEdgeBase_eq, hI2.rTerm_eq, hI2.rIdx_eq, hI2.rIdxEnd_eq,
      hI2.rBase_eq, hI2.rEvenCnt_eq, hy2_len, hfit]
    all_goals
      refine ⟨⟨hb2.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try wram_simp [hb2.rZero_eq, hb2.rOne_eq, hb2.rTwo_eq, hb2.rThree_eq, hb2.rFour_eq,
        hb2.rBudget_eq, hb2.rN_eq, hb2.rEdgeBase_eq, hI2.rTerm_eq, hI2.rIdx_eq, hI2.rIdxEnd_eq,
        hI2.rBase_eq, hI2.rEvenCnt_eq]
      all_goals try omega
    · have := hI.rem_add_m; omega
    · rw [hI.rBase_eq]
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
          insert jFin (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jFin]; omega
      rw [hfilt, Finset.sum_insert (by simp [jFin]), Nat.add_comm]
    · have hev0 : len i % 2 = 0 := by assumption
      have hev : Even (len (σ jFin)) := Nat.even_iff.mpr hev0
      rw [hI.rEvenCnt_eq]
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1 ∧ Even (len (σ j))) =
          insert jFin (Finset.univ.filter (fun j : Fin k ↦ j.1 < m ∧ Even (len (σ j)))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jFin]
        constructor
        · rintro ⟨hlt, hj⟩
          by_cases hjm : j.1 = m
          · left; exact hjm
          · right; exact ⟨by omega, hj⟩
        · rintro (hjm | ⟨hlt, hj⟩)
          · have : j = jFin := Fin.ext hjm; subst this; exact ⟨by omega, hev⟩
          · exact ⟨by omega, hj⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [jFin]), Nat.add_comm]
    · have := hI.rem_add_m; omega
    · rw [hI.rBase_eq]
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
          insert jFin (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jFin]; omega
      rw [hfilt, Finset.sum_insert (by simp [jFin]), Nat.add_comm]
    · have hnev0 : ¬ len i % 2 = 0 := by assumption
      have hnev : ¬ Even (len (σ jFin)) := fun h ↦ hnev0 (Nat.even_iff.mp h)
      rw [hI.rEvenCnt_eq]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hj⟩; exact ⟨by omega, hj⟩
      · rintro ⟨hlt, hj⟩
        by_cases hjm : j.1 = m
        · have : j = jFin := Fin.ext hjm; subst this; exact absurd hj hnev
        · exact ⟨by omega, hj⟩
  obtain ⟨y3, hy3, hI3⟩ := hpost
  refine ⟨y3, ?_, hI3⟩
  unfold melonOuterBody
  refine (hy1.seq (hy2.seq hy3)).mono ?_
  rw [hlen1]
  simp only [hm_lt, ↓reduceDIte]
  dsimp [i, jFin]
  omega

/-- Helper: `iterationSum (· + 1) f k 0 = ∑ j : Fin k, f j.1`. -/
private theorem iterationSum_succ_eq_sum (f : ℕ → ℕ) :
    ∀ (k a : ℕ), iterationSum (· + 1) f k a = ∑ j : Fin k, f (a + j.1)
  | 0, _ => by simp [iterationSum]
  | k + 1, a => by
    rw [iterationSum, iterationSum_succ_eq_sum f k (a + 1), Fin.sum_univ_succ]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- Correctness and linear instruction bound for `melonEvcDecider` on every valid `MelonCSRInput`.
-/
theorem melonEvcDecider_answers (I : MelonCSRInput) {w : ℕ}
    (hw : Fits w (I.size + 5)) :
    melonEvcDecider.Answers rAns w I.encode (I ∈ melonEvcDecisionSet) (60 * (I.size + 1)) := by
  obtain ⟨k, len, hk, hsimple, ⟨e0⟩⟩ := I.isMelon
  have hcard_n := melonCSR_card_n I e0
  have hN_le : I.n ≤ I.size := Nat.le_add_right _ _
  have hA_le : I.numArcs ≤ I.size := Nat.le_add_left _ _
  have hfit : ∀ v ≤ I.size + 5, Fits w v := fun _ hv ↦ hw.of_le hv
  -- Phase 0: Setup (7 instructions).
  obtain ⟨y0, hy0, hI0, hu0⟩ := melonSetupCode_spec I hw
  -- Phase 1: Degree scan over all `n` vertices (`≤ 14 * n + 2` instructions).
  obtain ⟨y1, hy1, hI1, hc1⟩ := ExecWithin.loop_invariant (cond := .lt rU rN)
    (body := melonPhase1Body) (Phase1Inv I) (fun y ↦ I.n - y.regs rU) (T := 12)
    (fun y hy hcy ↦ melonPhase1Body_spec I hw hy hcy) hI0
  have hu1 : y1.regs rU = I.n := by
    have := hI1.u_le; have := hI1.base.rN_eq; simp only [Cond.holds_lt] at hc1; omega
  have hb1 := hI1.base
  -- Phase 2: Compute `rEvc = melonEvcFormula len` in `≤ 37 * (I.size + 1) + 15` instructions.
  have hphase2 : ∃ y2, ExecWithin w melonPhase2Code y1 y2 (37 * (I.size + 1) + 15) ∧
      y2.regs rBudget = I.budget ∧ y2.regs rEvc = melonEvcFormula len := by
    by_cases hk1 : k = 1
    · subst hk1
      have hnoTerm : y1.regs rHasTerm = 0 := by
        rw [hI1.hasTerm_iff]
        have : ¬ ∃ v : Fin I.n, v.1 < y1.regs rU ∧ 2 < (I.adj v).length := by
          rintro ⟨v, _, hd⟩
          have h := melonCSR_adj_len I hsimple e0 v
          cases hv : e0 v <;> rw [hv] at h <;> dsimp only at h <;> omega
        simp [this]
      have hhasDeg1 : y1.regs rHasDeg1 = 1 := by
        rw [hI1.hasDeg1_iff]
        have hex : ∃ v : Fin I.n, v.1 < y1.regs rU ∧ (I.adj v).length = 1 := by
          refine ⟨e0.symm .sink, by rw [hu1]; exact (e0.symm .sink).isLt, ?_⟩
          rw [melonCSR_adj_len I hsimple e0, e0.apply_symm_apply]
        simp [hex]
      have hn_eq : I.n - 1 = melonEvcFormula len := by
        unfold melonEvcFormula
        simp only [↓reduceDIte]
        rw [hcard_n, Fin.sum_univ_one]
        have h0 := hsimple.1 0
        change 2 + (len 0 - 1) - 1 = len 0
        omega
      refine WP.exists_execWithin ?_
      unfold melonPhase2Code
      wram_exec [hb1.rZero_eq, hb1.rOne_eq, hb1.rN_eq, hb1.rBudget_eq, hnoTerm, hhasDeg1, hfit]
      refine ⟨?_, ?_⟩ <;> wram_simp [hb1.rBudget_eq, hb1.rN_eq, hn_eq]
    · by_cases hk2 : k = 2
      · subst hk2
        have hnoTerm : y1.regs rHasTerm = 0 := by
          rw [hI1.hasTerm_iff]
          have : ¬ ∃ v : Fin I.n, v.1 < y1.regs rU ∧ 2 < (I.adj v).length := by
            rintro ⟨v, _, hd⟩
            have h := melonCSR_adj_len I hsimple e0 v
            cases hv : e0 v <;> rw [hv] at h <;> dsimp only at h <;> omega
          simp [this]
        have hnoDeg1 : y1.regs rHasDeg1 = 0 := by
          rw [hI1.hasDeg1_iff]
          have : ¬ ∃ v : Fin I.n, v.1 < y1.regs rU ∧ (I.adj v).length = 1 := by
            rintro ⟨v, _, hd⟩
            have h := melonCSR_adj_len I hsimple e0 v
            cases hv : e0 v <;> rw [hv] at h <;> dsimp only at h <;> omega
          simp [this]
        have hn_eq : (I.n + 1) / 2 = melonEvcFormula len := by
          unfold melonEvcFormula
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
          rw [hcard_n, Fin.sum_univ_two]
          have h0 := hsimple.1 0; have h1 := hsimple.1 1
          change (2 + ((len 0 - 1) + (len 1 - 1)) + 1) / 2 = (len 0 + len 1 + 1) / 2
          congr 1; omega
        refine WP.exists_execWithin ?_
        unfold melonPhase2Code
        wram_exec [hb1.rZero_eq, hb1.rOne_eq, hb1.rTwo_eq, hb1.rN_eq, hb1.rBudget_eq,
          hnoTerm, hnoDeg1, hfit]
        refine ⟨?_, ?_⟩ <;> wram_simp [hb1.rBudget_eq, hb1.rN_eq, hn_eq]
      · have hk3 : 3 ≤ k := by omega
        have hhasTerm : y1.regs rHasTerm = 1 := by
          rw [hI1.hasTerm_iff]
          have hex : ∃ v : Fin I.n, v.1 < y1.regs rU ∧ 2 < (I.adj v).length := by
            refine ⟨e0.symm .sink, by rw [hu1]; exact (e0.symm .sink).isLt, ?_⟩
            have h := melonCSR_adj_len I hsimple e0 (e0.symm .sink)
            rw [e0.apply_symm_apply] at h; dsimp only at h; omega
          simp [hex]
        obtain ⟨hterm_lt, hterm_deg⟩ := hI1.term_spec hhasTerm
        let term : Fin I.n := ⟨y1.regs rTerm, hterm_lt⟩
        -- Orient `e : I.graph ≃g melonGraph len` so that `e term = .sink`!
        obtain ⟨e, hterm_sink⟩ : ∃ e : I.graph ≃g melonGraph len, e term = .sink := by
          cases h : e0 term with
          | sink => exact ⟨e0, h⟩
          | source =>
            refine ⟨e0.trans (melonRevIso len), ?_⟩
            change melonRevIso len (e0 term) = .sink
            rw [h, melonRevIso_source]
          | inner i j =>
            have hd := melonCSR_adj_len I hsimple e0 term
            have htd : 2 < (I.adj term).length := hterm_deg
            rw [h] at hd; dsimp only at hd; omega
        have hterm_len : (I.adj term).length = k := by
          rw [melonCSR_adj_len I hsimple e term, hterm_sink]
        obtain ⟨σ, hσ⟩ := exists_pathOrder_equiv I hsimple e term hterm_sink hterm_len
        have hcsr : CSRAt I.adj 3 (4 + I.n) y1.mem := hb1.mem_eq ▸ I.csrAt_init
        have hoff_t0 : y1.mem (3 + term.1) = csrOffset I.adj term.1 := hcsr.1 _ (by omega)
        have hoff_t1 : y1.mem (3 + term.1 + 1) = csrOffset I.adj (term.1 + 1) := by
          rw [Nat.add_assoc]; exact hcsr.1 _ (by omega)
        have hsucc_t : csrOffset I.adj (term.1 + 1) = csrOffset I.adj term.1 + k := by
          have h1 := csrOffset_succ I.adj term.isLt
          simp only [Fin.eta] at h1
          rw [hterm_len] at h1
          exact h1
        have hoff_t_bound : csrOffset I.adj term.1 + k ≤ I.numArcs := by
          have := csrOffset_mono I.adj (by omega : term.1 + 1 ≤ I.n)
          unfold MelonCSRInput.numArcs; omega
        have hterm_val : y1.regs rTerm = term.1 := rfl
        -- Execute setup of outer loop (`4` instructions).
        have hsetup_out : ∃ y1b, ExecWithin w melonPhase2Init y1 y1b 4 ∧
            OuterInv I len term σ k 0 y1b := by
          refine WP.exists_execWithin ?_
          unfold melonPhase2Init
          wram_exec [hb1.rZero_eq, hb1.rOne_eq, hb1.rTwo_eq, hb1.rThree_eq, hb1.rFour_eq,
            hb1.rBudget_eq, hb1.rN_eq, hb1.rEdgeBase_eq, hterm_val, hoff_t0, hoff_t1, hsucc_t,
            hfit]
          refine ⟨⟨hb1.mem_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals wram_simp [hb1.rZero_eq, hb1.rOne_eq, hb1.rTwo_eq, hb1.rThree_eq,
            hb1.rFour_eq, hb1.rBudget_eq, hb1.rN_eq, hb1.rEdgeBase_eq, hterm_val, hI1.rBase_zero,
            hI1.rEvenCnt_zero]
          all_goals try omega
          · simp
          · simp
        obtain ⟨y1b, hy1b, hI1b⟩ := hsetup_out
        -- Execute outer loop via `ExecWithin.loop_invariant_state_charged`!
        let charge : ℕ → ℕ := fun m ↦ if hm : m < k then len (σ ⟨m, hm⟩) - 1 else 0
        obtain ⟨y1c, hy1c, hI1c⟩ := ExecWithin.loop_invariant_state_charged
          (cond := .lt rIdx rIdxEnd) (code := melonOuterBody)
          (C := 16) (D := 19) (OuterInv I len term σ) (· + 1) charge
          (fun m z hz ↦ by
            simp only [Cond.holds_lt, hz.rIdx_eq, hz.rIdxEnd_eq]
            have := hz.rem_add_m; omega)
          (melonOuterBody_spec I hk3 hsimple e term hterm_sink hterm_len σ hσ hw)
          hI1b
        have hiter_sum : iterationSum (· + 1) charge k 0 = I.n - 2 := by
          rw [iterationSum_succ_eq_sum]
          have hpt : ∀ j : Fin k, charge (0 + j.1) = len (σ j) - 1 := fun j ↦ by
            dsimp [charge]; simp [j.isLt]
          simp_rw [hpt]
          rw [Equiv.sum_comp σ (fun t ↦ len t - 1)]
          omega
        have hk_le_arcs : k ≤ I.numArcs := by omega
        have hfin_m : ((· + 1)^[k]) 0 = k := by
          clear * -; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih]
        rw [hfin_m] at hI1c
        have hbase_fin : y1c.regs rBase = melonInnerBase len := by
          rw [hI1c.rBase_eq]
          have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
            ext j; simp
          rw [hfilt]
          exact Equiv.sum_comp σ (fun t ↦ (len t - 1) / 2)
        have heven_fin : y1c.regs rEvenCnt = (evenPathSet len).card := by
          rw [hI1c.rEvenCnt_eq]
          refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact mem_evenPathSet.mpr hj.2
          · intro j₁ _ j₂ _ h; exact σ.injective h
          · intro i hi
            refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, (σ.symm i).isLt,
              σ.apply_symm_apply]
            exact mem_evenPathSet.mp hi
        have hbase_le_n : melonInnerBase len ≤ I.n := by
          rw [melonInnerBase_eq]
          have h1 : ∑ i : Fin k, (len i - 1) / 2 ≤ ∑ i : Fin k, (len i - 1) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.div_le_self _ _
          omega
        -- Execute final `rEvc` dispatch (`≤ 5` instructions).
        have hfin_evc : ∃ y2, ExecWithin w melonPhase2Dispatch y1c y2 5 ∧
            y2.regs rBudget = I.budget ∧ y2.regs rEvc = melonEvcFormula len := by
          have hbc := hI1c.base
          refine WP.exists_execWithin ?_
          unfold melonPhase2Dispatch
          wram_exec [hbc.rZero_eq, hbc.rOne_eq, hbc.rTwo_eq, hbc.rThree_eq, hbc.rBudget_eq,
            hbase_fin, heven_fin, hfit]
          · refine ⟨by wram_simp; exact hbc.rBudget_eq, ?_⟩
            wram_simp [hbase_fin]; unfold melonEvcFormula; simp [*]
          · refine ⟨by wram_simp; exact hbc.rBudget_eq, ?_⟩
            wram_simp [hbase_fin]; unfold melonEvcFormula; simp [*]
          · refine ⟨by wram_simp; exact hbc.rBudget_eq, ?_⟩
            wram_simp [hbase_fin]; unfold melonEvcFormula; simp [*]
        obtain ⟨y2, hy2, hbud2, hevc2⟩ := hfin_evc
        have hnot_zero : ¬ (Cond.eq rHasTerm rZero).Holds y1 := by
          simp only [Cond.holds_eq, hhasTerm, hb1.rZero_eq]; omega
        have htot : ExecWithin w melonPhase2Code y1 y2 (37 * (I.size + 1) + 15) := by
          unfold melonPhase2Code
          refine (ExecWithin.branch_neg hnot_zero (hy1b.seq (hy1c.seq hy2))).mono ?_
          rw [hiter_sum]
          unfold MelonCSRInput.size
          omega
        exact ⟨y2, htot, hbud2, hevc2⟩
  obtain ⟨y2, hy2, hbud2, hevc2⟩ := hphase2
  -- Phase 3: Final comparison (`≤ 4` instructions).
  have hphase3 : ∃ y3, ExecWithin w melonPhase3Code y2 y3 4 ∧
      y3.regs rAns ≤ 1 ∧ (y3.regs rAns = 1 ↔ I ∈ melonEvcDecisionSet) := by
    have hmem_iff : I ∈ melonEvcDecisionSet ↔ melonEvcFormula len ≤ I.budget := by
      unfold melonEvcDecisionSet
      simp only [Set.mem_ofPred_eq]
      rw [eternalVertexCoverNum_congr e0, melonGraph_evc_eq_formula hk hsimple]
      norm_cast
    refine WP.exists_execWithin ?_
    unfold melonPhase3Code
    wram_exec [hbud2, hevc2, hfit]
    · refine ⟨by wram_simp, ?_⟩
      wram_simp
      rw [hmem_iff]
      exact ⟨False.elim, fun h ↦ by omega⟩
    · refine ⟨by wram_simp, ?_⟩
      wram_simp
      rw [hmem_iff]
      exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
  obtain ⟨y3, hy3, hans_le, hans_iff⟩ := hphase3
  -- Assemble all four sequential phases!
  refine ⟨y3, ?_, hans_le, hans_iff⟩
  unfold melonEvcDecider
  refine (hy0.seq (hy1.seq (hy2.seq hy3))).mono ?_
  rw [hu0]
  omega

/-- **Theorem `thm:melons` (Explicit linear-time Word-RAM decision bound)**: the compiled
26-register program `melonEvcDecider.program rAns` decides `evc(G) ≤ B` on every CSR-encoded
simple melon graph in at most `61 * (|V| + 2|E| + 1)` instructions at every logarithmic word
size `w ≥ 3 (⌊log₂ (|V| + 2|E|)⌋ + 1)`. -/
theorem melonEvc_decidesInTime :
    (melonEvcDecider.program rAns).DecidesInTime (fun _ (I : MelonCSRInput) ↦ I.encode)
      melonEvcDecisionSet
      (fun I _ ↦ 61 * (I.size + 1))
      (fun I w ↦ logWidth 3 I.size ≤ w) :=
  (melonEvcDecider.decidesInTime_program
    (encode := fun _ (I : MelonCSRInput) ↦ I.encode)
    (allowed := fun I w ↦ logWidth 3 I.size ≤ w)
    (time := fun (I : MelonCSRInput) _ ↦ 60 * (I.size + 1))
    (A := melonEvcDecisionSet) rAns fun I _ hw _ ↦
      melonEvcDecider_answers I (fits_size_add_five hw)).mono
    (fun I _ ↦ by omega) fun _ _ h ↦ h

/-- **Theorem `thm:melons` (Uniform linear time on the standard Word-RAM)**: Minimum Eternal
Vertex Cover on melon graphs is uniformly decidable in linear time `O(|V| + |E|)`. -/
theorem melonEvc_uniformLinearTime :
    UniformLinearTime .standard melonEvcDecisionSet
      (fun _ I ↦ I.encode) MelonCSRInput.size :=
  ⟨61, 3, by decide, _, _, melonEvc_decidesInTime, inputAdmissible_of_widthIndependent _ _⟩

/-- **Theorem `thm:melons` (Nonuniform linear time on the standard Word-RAM)**: corollary of
`melonEvc_uniformLinearTime`. -/
theorem melonEvc_linearTime :
    LinearTime .standard melonEvcDecisionSet
      (fun _ I ↦ I.encode) MelonCSRInput.size :=
  melonEvc_uniformLinearTime.linearTime

end Papers.arxiv_2504_04897

end
