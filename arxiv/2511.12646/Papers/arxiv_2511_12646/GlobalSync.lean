module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import Papers.arxiv_2511_12646.LojasiewiczFlow
public import Papers.arxiv_2511_12646.ThresholdSync

import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Everywhere Global Synchronization for Threshold Graphs, Windmills, and Extremes

This module combines the second-order synchronization proofs (`ThresholdSync`, `SyncPrimitives`)
with the Łojasiewicz gradient-flow and strict-saddle center-stable avoidance bridge
(`LojasiewiczFlow`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Main Theorem (`\label{main}`, `01_introduction.tex:209-211`)**:
   - `isGloballySynchronizing_of_isThresholdGraph_of_connected` and `thresholdGraph_sync_pair`:
     every finite connected threshold graph is both second-order globally synchronizing and
     globally synchronizing.
   - Equivalent formulations: creation sequences (`isGloballySynchronizing_creationThresholdGraph`),
     block-run normal forms (`isGloballySynchronizing_blockBinaryString`), inductive
     constructibility (`isGloballySynchronizing_of_isThresholdConstructible_of_connected`),
     `{P₄, C₄, 2K₂}`-free graphs (`isGloballySynchronizing_of_isEmpty_forbidden_of_connected`,
     matching Remark `02_threshold_graphs.tex:41-43`), nonstrict threshold weights, and nested
     neighborhoods.
2. **Windmill Graphs (`05_local_sync_primitives.tex:160-162`) and Prototype `01010101`**:
   - `isGloballySynchronizing_windmillGraph` and `windmillGraph_sync_pair`.
   - `isGloballySynchronizing_prototype01010101`.
3. **Full-Spectrum Edge Densities, Minimum Degrees, and Sparse/Dense Extremes**:
   - `exists_isGloballySynchronizing_card_edges` (`01_introduction.tex:245-249`,
     `02_threshold_graphs.tex:112-116`).
   - `exists_isGloballySynchronizing_minDegree` (`01_introduction.tex:248-250`,
     `02_threshold_graphs.tex:155-158`).
   - `completeGraph_isThresholdGraph_and_globallySynchronizing`,
     `starGraph_isThresholdGraph_and_globallySynchronizing`, and `starGraph_center_leaves_cut_ratio`
     (`01_introduction.tex:216-220`, `266-280`), plus concrete joint instantiations on
     `prototype01010101Graph` and `windmillGraph 6 6`.

## Main declarations

- `Papers.arxiv_2511_12646.isGloballySynchronizing_of_isThresholdGraph_of_connected`,
  `Papers.arxiv_2511_12646.thresholdGraph_sync_pair`,
  `Papers.arxiv_2511_12646.isGloballySynchronizing_of_isEmpty_forbidden_of_connected`.
- `Papers.arxiv_2511_12646.isGloballySynchronizing_windmillGraph`,
  `Papers.arxiv_2511_12646.windmillGraph_sync_pair`,
  `Papers.arxiv_2511_12646.isGloballySynchronizing_prototype01010101`.
- `Papers.arxiv_2511_12646.exists_isGloballySynchronizing_card_edges`,
  `Papers.arxiv_2511_12646.exists_isGloballySynchronizing_minDegree`.
- `Papers.arxiv_2511_12646.completeGraph_isThresholdGraph_and_globallySynchronizing`,
  `Papers.arxiv_2511_12646.starGraph_isThresholdGraph_and_globallySynchronizing`,
  `Papers.arxiv_2511_12646.starGraph_center_leaves_cut_ratio`.

## Source correspondence

- `01_introduction.tex`: Theorem `\label{main}` (`01_introduction.tex:209-211`), sparse-to-dense
  realizability and star-graph expander contrast (`01_introduction.tex:216-280`).
- `02_threshold_graphs.tex`: Remark (`02_threshold_graphs.tex:41-43`), density lemma and
  minimum-degree theorem.
- `05_local_sync_primitives.tex`: Windmill theorem (`05_local_sync_primitives.tex:160-162`, global
  synchronization completion) and Figure `W_{6,6}` (`05_local_sync_primitives.tex:154-158`).
- `06_main_proof.tex`: Prototype `01010101` (`06_main_proof.tex:348`) and Theorem `\label{main}`
  conclusion (`06_main_proof.tex:398-399`).

## Formalization Notes

None in this module (see `KuramotoStability` and `README.md#formalization-notes` for Proposition
`\label{second-order1}`).
-/

public section

namespace Papers.arxiv_2511_12646

/-! ### Global Synchronization for Threshold Graphs -/

section ThresholdGlobalSync

/-- Every nonempty connected creation threshold graph is globally synchronizing. -/
theorem isGloballySynchronizing_creationThresholdGraph {b : List Bool} (hb : 0 < b.length)
    (hconn : (SimpleGraph.creationThresholdGraph b).Connected) :
    IsGloballySynchronizing (SimpleGraph.creationThresholdGraph b) :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing _
    (isSecondOrderGloballySynchronizing_creationThresholdGraph hb hconn)

/-- Block-run normal form of Theorem `\label{main}`: for `k ≥ 1` and `s i, t i ≥ 1`,
`creationThresholdGraph (blockBinaryString s t)` is globally synchronizing. -/
theorem isGloballySynchronizing_blockBinaryString {k : ℕ} (hk : 1 ≤ k) {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    IsGloballySynchronizing
      (SimpleGraph.creationThresholdGraph (SimpleGraph.blockBinaryString s t)) :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing _
    (isSecondOrderGloballySynchronizing_blockBinaryString hk hs ht)

/-- **Main Theorem (`\label{main}`, global synchronization)**: every finite connected threshold
graph is globally synchronizing (`01_introduction.tex:209-211`). -/
theorem isGloballySynchronizing_of_isThresholdGraph_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    IsGloballySynchronizing G :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing G
    (isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hG hconn)

/-- Combined statement of Theorem `\label{main}` (`01_introduction.tex:209-211`): every finite
connected threshold graph is both second-order globally synchronizing and globally synchronizing. -/
theorem thresholdGraph_sync_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) :
    IsSecondOrderGloballySynchronizing G ∧ IsGloballySynchronizing G :=
  ⟨isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hG hconn,
    isGloballySynchronizing_of_isThresholdGraph_of_connected hG hconn⟩

/-- Every finite connected inductively constructible threshold graph is globally synchronizing. -/
theorem isGloballySynchronizing_of_isThresholdConstructible_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsThresholdConstructible G) (hconn : G.Connected) :
    IsGloballySynchronizing G :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing G
    (isSecondOrderGloballySynchronizing_of_isThresholdConstructible_of_connected hG hconn)

/-- Forbidden-subgraph form of Theorem `\label{main}` (`02_threshold_graphs.tex:41-43`): every
finite connected `{P₄, C₄, 2K₂}`-free graph is globally synchronizing. -/
theorem isGloballySynchronizing_of_isEmpty_forbidden_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V}
    (hforb : IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G))
    (hconn : G.Connected) :
    IsGloballySynchronizing G :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing G
    (isSecondOrderGloballySynchronizing_of_isEmpty_forbidden_of_connected hforb hconn)

/-- Nonstrict threshold-weight form of Theorem `\label{main}`. -/
theorem isGloballySynchronizing_of_hasNonstrictThresholdWeights_of_connected {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : HasNonstrictThresholdWeights G)
    (hconn : G.Connected) :
    IsGloballySynchronizing G :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing G
    (isSecondOrderGloballySynchronizing_of_hasNonstrictThresholdWeights_of_connected hG hconn)

/-- Nested-neighborhood form of Theorem `\label{main}`. -/
theorem isGloballySynchronizing_of_hasNestedNeighborhoods_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : HasNestedNeighborhoods G) (hconn : G.Connected) :
    IsGloballySynchronizing G :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing G
    (isSecondOrderGloballySynchronizing_of_hasNestedNeighborhoods_of_connected hG hconn)

end ThresholdGlobalSync

/-! ### Windmill Graphs and Prototype `01010101` -/

section WindmillAndPrototype

/-- **Windmill Global Synchronization Theorem (`05_local_sync_primitives.tex:160-162`)**:
every windmill graph `windmillGraph p m` is globally synchronizing. -/
theorem isGloballySynchronizing_windmillGraph (p m : ℕ) :
    IsGloballySynchronizing (windmillGraph p m) :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing (windmillGraph p m)
    (isSecondOrderGloballySynchronizing_windmillGraph p m)

/-- Combined statement of the windmill synchronization theorem: `windmillGraph p m` is both
second-order globally synchronizing and globally synchronizing. -/
theorem windmillGraph_sync_pair (p m : ℕ) :
    IsSecondOrderGloballySynchronizing (windmillGraph p m) ∧
      IsGloballySynchronizing (windmillGraph p m) :=
  ⟨isSecondOrderGloballySynchronizing_windmillGraph p m,
    isGloballySynchronizing_windmillGraph p m⟩

/-- Prototype threshold graph `01010101` (`06_main_proof.tex:348`) is globally synchronizing. -/
theorem isGloballySynchronizing_prototype01010101 :
    IsGloballySynchronizing prototype01010101Graph :=
  isGloballySynchronizing_of_isSecondOrderGloballySynchronizing prototype01010101Graph
    isSecondOrderGloballySynchronizing_prototype01010101

end WindmillAndPrototype

/-! ### Realizing All Admissible Edge Densities, Minimum Degrees, and Extremes -/

section SpectrumAndWitnesses

/-- Realizing all connected edge densities (`01_introduction.tex:245-249`,
`02_threshold_graphs.tex:112-116`): for every `n > 0` and `n - 1 ≤ m ≤ n.choose 2`, there exists a
connected threshold graph on `Fin n` with `m` edges that is both second-order globally
synchronizing and globally synchronizing. -/
theorem exists_isGloballySynchronizing_card_edges {n : ℕ} (hn : 0 < n) {m : ℕ} (hm₁ : n - 1 ≤ m)
    (hm₂ : m ≤ n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsThresholdGraph ∧ G.Connected ∧ G.edgeFinset.card = m ∧
        IsSecondOrderGloballySynchronizing G ∧ IsGloballySynchronizing G := by
  obtain ⟨G, hdec, hthresh, hcard, hconn⟩ := exists_thresholdGraph_card_edges hn hm₂
  have hGconn : G.Connected := hconn hm₁
  exact ⟨G, hdec, hthresh, hGconn, hcard,
    isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hGconn,
    isGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hGconn⟩

/-- Realizing all minimum degrees (`01_introduction.tex:248-250`,
`02_threshold_graphs.tex:155-158`): for every `n ≥ 2` and `1 ≤ k ≤ n - 1`, there exists a
connected threshold graph on `Fin n` with minimum degree `k` that is both second-order globally
synchronizing and globally synchronizing. -/
theorem exists_isGloballySynchronizing_minDegree {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsThresholdGraph ∧ G.Connected ∧ G.minDegree = k ∧
        IsSecondOrderGloballySynchronizing G ∧ IsGloballySynchronizing G := by
  obtain ⟨G, hdec, hthresh, hconn, hmin⟩ :=
    exists_thresholdGraph_connected_minDegree hn hk₁ hk₂
  exact ⟨G, hdec, hthresh, hconn, hmin,
    isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn,
    isGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn⟩

/-- Dense extreme (`01_introduction.tex:216-220`): every nonempty finite complete graph `⊤` is a
connected threshold graph, second-order globally synchronizing, and globally synchronizing. -/
theorem completeGraph_isThresholdGraph_and_globallySynchronizing {V : Type*} [Fintype V]
    [Nonempty V] :
    (⊤ : SimpleGraph V).IsThresholdGraph ∧ (⊤ : SimpleGraph V).Connected ∧
      IsSecondOrderGloballySynchronizing (⊤ : SimpleGraph V) ∧
        IsGloballySynchronizing (⊤ : SimpleGraph V) := by
  have hthresh : (⊤ : SimpleGraph V).IsThresholdGraph := SimpleGraph.isThresholdGraph_top
  have hconn : (⊤ : SimpleGraph V).Connected := ⟨fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Walk.nil.reachable
    · exact (SimpleGraph.Adj.toWalk huv).reachable⟩
  exact ⟨hthresh, hconn,
    isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn,
    isGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn⟩

/-- Sparse extreme (`01_introduction.tex:216-220`): every star graph on `Fin n` (`n ≥ 1`) is a
connected threshold graph, second-order globally synchronizing, and globally synchronizing. -/
theorem starGraph_isThresholdGraph_and_globallySynchronizing {n : ℕ} (hn : 1 ≤ n) :
    let r : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    (SimpleGraph.starGraph r).IsThresholdGraph ∧ (SimpleGraph.starGraph r).Connected ∧
      IsSecondOrderGloballySynchronizing (SimpleGraph.starGraph r) ∧
        IsGloballySynchronizing (SimpleGraph.starGraph r) := by
  intro r
  let iso := SimpleGraph.creationThresholdGraphStarIso hn
  have hthresh : (SimpleGraph.starGraph r).IsThresholdGraph :=
    iso.isThresholdGraph_iff.mp (SimpleGraph.isThresholdGraph_creationThresholdGraph _)
  have hconn : (SimpleGraph.starGraph r).Connected := SimpleGraph.connected_starGraph r
  exact ⟨hthresh, hconn,
    isSecondOrderGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn,
    isGloballySynchronizing_of_isThresholdGraph_of_connected hthresh hconn⟩

/-- Star-graph expander-mixing contrast (`01_introduction.tex:266-280`): on the `n`-vertex star
graph (`n ≥ 2`) with center `S = {r}` and leaf set `T = {v ≠ r}`, the cut contains `n - 1` edges
while the average-degree prediction `(dbar / n) * |S| * |T|` equals `2 * (n - 1)^2 / n^2 < 2`,
and the graph is globally synchronizing despite poor expansion. -/
theorem starGraph_center_leaves_cut_ratio {n : ℕ} (hn : 2 ≤ n) :
    let r : Fin n := ⟨n - 1, by omega⟩
    let G := SimpleGraph.starGraph r
    let S : Finset (Fin n) := {r}
    let T : Finset (Fin n) := Finset.univ.erase r
    let dbar : ℝ := (2 * (n - 1 : ℝ)) / (n : ℝ)
    S.card = 1 ∧ T.card = n - 1 ∧
      (∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then (1 : ℕ) else 0) = n - 1 ∧
      (dbar / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
        2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 ∧
      (dbar / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) < 2 ∧
      IsGloballySynchronizing G := by
  intro r G S T dbar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS : S.card = 1 := Finset.card_singleton r
  have hT : T.card = n - 1 := by
    simp [T, Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hcut : (∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then (1 : ℕ) else 0) = n - 1 := by
    rw [Finset.sum_singleton]
    have hones : ∑ v ∈ T, (if G.Adj r v then (1 : ℕ) else 0) = ∑ _v ∈ T, 1 :=
      Finset.sum_congr rfl fun v hv ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (SimpleGraph.starGraph_center_adj (Finset.ne_of_mem_erase hv).symm) h
    rw [hones, Finset.sum_const, smul_eq_mul, mul_one, hT]
  have hT_cast : (T.card : ℝ) = (n : ℝ) - 1 := by
    rw [hT, Nat.cast_sub (by omega), Nat.cast_one]
  have hpred : (dbar / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) =
      2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [hS, hT_cast]
    dsimp only [dbar]
    field_simp [hn_pos.ne']
    ring
  have hlt2 : 2 * ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 < 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith
  exact ⟨hS, hT, hcut, hpred, hpred ▸ hlt2,
    (starGraph_isThresholdGraph_and_globallySynchronizing (by omega)).2.2.2⟩

/-- Joint non-vacuity witness on the `9`-vertex prototype threshold graph `01010101` (`Fin 9`) and
the `31`-vertex windmill graph `W_{6,6}` (`Option (Fin 6 × Fin 5)`). -/
theorem witness_joint_threshold_and_windmill :
    prototype01010101Graph.IsThresholdGraph ∧ prototype01010101Graph.Connected ∧
      IsSecondOrderGloballySynchronizing prototype01010101Graph ∧
      IsGloballySynchronizing prototype01010101Graph ∧
      (windmillGraph 6 6).Connected ∧
      IsSecondOrderGloballySynchronizing (windmillGraph 6 6) ∧
      IsGloballySynchronizing (windmillGraph 6 6) :=
  ⟨prototype01010101Graph_isThresholdGraph, prototype01010101Graph_connected,
    isSecondOrderGloballySynchronizing_prototype01010101,
    isGloballySynchronizing_prototype01010101,
    windmillGraph_connected 6 6,
    isSecondOrderGloballySynchronizing_windmillGraph 6 6,
    isGloballySynchronizing_windmillGraph 6 6⟩

end SpectrumAndWitnesses

end Papers.arxiv_2511_12646
