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

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import Papers.arxiv_2511_20338.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Non-Bipartite Temporal Sequence Colouring Hardness

Formalizes Section 2.1 (`main.tex:183–208`) of *Maintaining Bipartite Colourings on Temporal
Graphs on a Budget* (`arXiv:2511.20338`):

* **Observation 1** (`main.tex:186–188`): `TRec` and `C-TRec` are `NP`-hard for every `C ≥ 3`.
* **Proposition 1** (`prop:deg_plus_one`, `main.tex:192–205`): for every `C ≥ 3`, deciding whether
  the minimum cost of a temporal sequence `C`-colouring is `0` is `NP`-hard, even when every
  vertex has degree at most `1` in every snapshot.

Both results reduce in polynomial time from `Cslib.Complexity.KColoring C`
(`Cslib.Complexity.KColoring_npHard`).

## Main definitions

* `Papers.arxiv_2511_20338.singleSnapshot`: embeds a static graph as a lifetime-`1` temporal
  graph.
* `Papers.arxiv_2511_20338.toEdgeSnapshots`: splits a static graph's edges into one-edge
  snapshots so every vertex has degree at most `1` in every snapshot.

## Main results

* `Papers.arxiv_2511_20338.observation_1_CTRec_npHard`: `C-TRec` is `NP`-hard for every `C ≥ 3`.
* `Papers.arxiv_2511_20338.observation_1_TRec_npHard`: `TRec` is `NP`-hard.
* `Papers.arxiv_2511_20338.maxSnapshotDegree_toEdgeSnapshots_le_one`: every vertex has degree
  at most `1` in every snapshot of `toEdgeSnapshots G`.
* `Papers.arxiv_2511_20338.proposition_1_zeroCost_degOne_npHard`: Proposition 1
  (`prop:deg_plus_one`).
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Observation 1 (`main.tex:186–188`) -/

/-- Embeds a static graph `G` as a temporal graph with a single snapshot (`T = 1`). -/
@[expose] def singleSnapshot (G : Cslib.Complexity.Graph) : EncodedTemporalGraph :=
  ⟨G.vertices, [G.edges]⟩

/-- `singleSnapshot` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_singleSnapshot :
    ComputableInPolyTime singleSnapshot encGraph encTemporalGraph := by
  unfold singleSnapshot
  fun_prop

/-- A static graph `G` is `C`-colourable iff `(singleSnapshot G, 0) ∈ CTRec C`. -/
theorem singleSnapshot_mem_CTRec_iff (C : ℕ) (G : Cslib.Complexity.Graph) :
    (singleSnapshot G, 0) ∈ CTRec C ↔ G ∈ KColoring C := by
  rw [mem_CTRec_iff]
  simp only [KColoring, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Ψ, -⟩
    exact ⟨Ψ.color ⟨0, by simp [singleSnapshot]⟩⟩
  · rintro ⟨c⟩
    refine ⟨⟨fun t => ?_⟩, ?_⟩
    · have ht : t = ⟨0, by simp [singleSnapshot]⟩ := Fin.ext (Nat.lt_one_iff.mp t.isLt)
      subst ht
      exact c
    · refine Nat.le_of_eq ((TemporalColoring.cost_eq_zero_iff _).mpr fun t₁ t₂ _ => ?_)
      have h₁ : t₁ = t₂ := Fin.ext (by
        have ha := t₁.isLt
        have hb := t₂.isLt
        simp only [singleSnapshot, List.length_singleton] at ha hb
        omega)
      subst h₁
      rfl

/-- Polynomial-time reduction from `KColoring C` to `CTRec C`. -/
theorem polyTimeReducible_KColoring_CTRec (C : ℕ) :
    PolyTimeReducible encGraph encCTRec (KColoring C) (CTRec C) :=
  ⟨fun G => (singleSnapshot G, 0),
    computableInPolyTime_singleSnapshot.prod (const 0),
    fun G => (singleSnapshot_mem_CTRec_iff C G).symm⟩

/-- **Observation 1 (`main.tex:186–188`)**: `C-TRec` is `NP`-hard for every `C ≥ 3`. -/
theorem observation_1_CTRec_npHard {C : ℕ} (hC : 3 ≤ C) :
    NPHard encCTRec (CTRec C) :=
  (KColoring_npHard hC).trans (polyTimeReducible_KColoring_CTRec C)

/-- **Observation 1 (`main.tex:186–188`, general palette)**: `TRec` is `NP`-hard. -/
theorem observation_1_TRec_npHard : NPHard encTRec TRec := by
  refine ThreeColoring_npHard.trans ⟨fun G => (singleSnapshot G, 3, 0), ?_, fun G => ?_⟩
  · exact computableInPolyTime_singleSnapshot.prod ((const 3).prod (const 0))
  · rw [mem_TRec_iff]
    have h := (singleSnapshot_mem_CTRec_iff 3 G).symm
    rwa [mem_CTRec_iff] at h

/-! ### Proposition 1 (`prop:deg_plus_one`, `main.tex:192–205`) -/

/-- Splits a static graph `G = (V, E)` into a temporal graph whose snapshots each contain at most
one edge of `G` (using one empty snapshot when `E` is empty so `T ≥ 1`, `main.tex:199–200`). -/
@[expose] def toEdgeSnapshots (G : Cslib.Complexity.Graph) : EncodedTemporalGraph :=
  ⟨G.vertices, if G.edges.isEmpty then [[]] else G.edges.map fun e => [e]⟩

/-- `toEdgeSnapshots` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toEdgeSnapshots :
    ComputableInPolyTime toEdgeSnapshots encGraph encTemporalGraph := by
  have hmap : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.edges.map fun e => [e])
      encGraph (encList (encList (encPair encNat encNat))) :=
    ComputableInPolyTime.mapWithInput (by fun_prop)
      ((ComputableInPolyTime.snd encGraph (encPair encNat encNat)).cons' (const []))
  have hempty : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.edges.isEmpty)
      encGraph encBool :=
    (ComputableInPolyTime.listIsEmpty' (encPair encNat encNat)).comp (by fun_prop)
  have hsnaps : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        if G.edges.isEmpty then [[]] else G.edges.map fun e => [e])
      encGraph (encList (encList (encPair encNat encNat))) :=
    hempty.ite (const [[]]) hmap
  exact computableInPolyTime_encodedTemporalGraph_mk (by fun_prop) hsnaps

/-- `toEdgeSnapshots G` always has positive lifetime `T ≥ 1`. -/
theorem snapshots_length_pos_toEdgeSnapshots (G : Cslib.Complexity.Graph) :
    0 < (toEdgeSnapshots G).snapshots.length := by
  unfold toEdgeSnapshots
  cases h : G.edges with
  | nil => simp
  | cons e es => simp

private theorem mem_toEdgeSnapshots_snapshot_iff (G : Cslib.Complexity.Graph)
    (t : Fin (toEdgeSnapshots G).snapshots.length) (p : ℕ × ℕ) :
    p ∈ (toEdgeSnapshots G).snapshots[t] ↔
      ∃ (ht : t.1 < G.edges.length), p = G.edges[t.1] := by
  rw [Fin.getElem_fin]
  cases he : G.edges with
  | nil =>
    have ht0 : t.1 = 0 := Nat.lt_one_iff.mp (by simpa [toEdgeSnapshots, he] using t.isLt)
    simp [toEdgeSnapshots, he, ht0]
  | cons e₀ es =>
    have hlt : t.1 < (e₀ :: es).length := by simpa [toEdgeSnapshots, he] using t.isLt
    simp only [toEdgeSnapshots, he, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem_map, List.mem_singleton]
    exact ⟨fun h => ⟨hlt, h⟩, fun ⟨_, h⟩ => h⟩

/-- Every vertex has degree at most `1` in every snapshot of `toEdgeSnapshots G`
(`main.tex:201`). -/
theorem maxSnapshotDegree_toEdgeSnapshots_le_one (G : Cslib.Complexity.Graph) :
    (toEdgeSnapshots G).toTemporalGraph.MaxSnapshotDegree 1 := by
  rw [TemporalGraph.maxSnapshotDegree_iff]
  intro t w
  have hsub :
      Set.Subsingleton (((toEdgeSnapshots G).toTemporalGraph.snapshot t).neighborSet w) := by
    intro u₁ hu₁ u₂ hu₂
    rw [SimpleGraph.mem_neighborSet, EncodedTemporalGraph.toTemporalGraph_snapshot_adj] at hu₁ hu₂
    rcases hu₁ with ⟨hne₁, h₁ | h₁⟩ <;> rcases hu₂ with ⟨hne₂, h₂ | h₂⟩
    · obtain ⟨ht, he₁⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₁
      obtain ⟨_, he₂⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₂
      exact Subtype.ext (Prod.mk.inj (he₁.trans he₂.symm)).2
    · obtain ⟨ht, he₁⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₁
      obtain ⟨_, he₂⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₂
      exact (hne₂ (Prod.mk.inj (he₁.trans he₂.symm)).1).elim
    · obtain ⟨ht, he₁⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₁
      obtain ⟨_, he₂⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₂
      exact (hne₁ (Prod.mk.inj (he₁.trans he₂.symm)).1.symm).elim
    · obtain ⟨ht, he₁⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₁
      obtain ⟨_, he₂⟩ := (mem_toEdgeSnapshots_snapshot_iff G t _).mp h₂
      exact Subtype.ext (Prod.mk.inj (he₁.trans he₂.symm)).1
  exact Set.encard_le_one_iff_subsingleton.mpr hsub

/-- The underlying graph of `toEdgeSnapshots G` is exactly `G.induced`. -/
theorem underlyingGraph_toEdgeSnapshots (G : Cslib.Complexity.Graph) :
    (toEdgeSnapshots G).toTemporalGraph.underlyingGraph = G.induced := by
  ext u v
  rw [TemporalGraph.underlyingGraph_adj]
  change (∃ t, ((toEdgeSnapshots G).toTemporalGraph.snapshot t).Adj u v) ↔
    G.toSimpleGraph.Adj u.1 v.1
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [EncodedTemporalGraph.toTemporalGraph_snapshot_adj,
    mem_toEdgeSnapshots_snapshot_iff]
  constructor
  · rintro ⟨t, hne, ⟨ht, he⟩ | ⟨ht, he⟩⟩
    · exact ⟨hne, Or.inl (he ▸ List.getElem_mem ht)⟩
    · exact ⟨hne, Or.inr (he ▸ List.getElem_mem ht)⟩
  · rintro ⟨hne, h | h⟩
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
      have hi_len : i < (toEdgeSnapshots G).snapshots.length := by
        cases he : G.edges with
        | nil => simp [he] at hi
        | cons e₀ es => simpa [toEdgeSnapshots, he] using hi
      exact ⟨⟨i, hi_len⟩, hne, Or.inl ⟨hi, hi_eq.symm⟩⟩
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp h
      have hi_len : i < (toEdgeSnapshots G).snapshots.length := by
        cases he : G.edges with
        | nil => simp [he] at hi
        | cons e₀ es => simpa [toEdgeSnapshots, he] using hi
      exact ⟨⟨i, hi_len⟩, hne, Or.inr ⟨hi, hi_eq.symm⟩⟩

/-- `toEdgeSnapshots G` admits a zero-cost temporal sequence `C`-colouring iff `G ∈ KColoring C`
(`main.tex:202`). -/
theorem toEdgeSnapshots_mem_zeroCostDegOneTRec_iff (C : ℕ) (G : Cslib.Complexity.Graph) :
    toEdgeSnapshots G ∈ ZeroCostDegOneTRec C ↔ G ∈ KColoring C := by
  rw [mem_zeroCostDegOneTRec_iff,
    (toEdgeSnapshots G).toTemporalGraph.exists_temporalColoring_cost_zero_iff
      (snapshots_length_pos_toEdgeSnapshots G),
    underlyingGraph_toEdgeSnapshots]
  constructor
  · rintro ⟨-, -, ⟨c⟩⟩
    exact ⟨c⟩
  · rintro ⟨c⟩
    exact ⟨snapshots_length_pos_toEdgeSnapshots G, maxSnapshotDegree_toEdgeSnapshots_le_one G, ⟨c⟩⟩

/-- Polynomial-time reduction from `KColoring C` to `ZeroCostDegOneTRec C`. -/
theorem polyTimeReducible_KColoring_zeroCostDegOneTRec (C : ℕ) :
    PolyTimeReducible encGraph encTemporalGraph (KColoring C) (ZeroCostDegOneTRec C) :=
  ⟨toEdgeSnapshots, computableInPolyTime_toEdgeSnapshots,
    fun G => (toEdgeSnapshots_mem_zeroCostDegOneTRec_iff C G).symm⟩

/-- **Proposition 1 (`prop:deg_plus_one`, `main.tex:192–205`)**: for every `C ≥ 3`, deciding
whether the minimum cost of a temporal sequence `C`-colouring is zero is `NP`-hard, even when
every vertex has degree at most `1` in every snapshot. -/
theorem proposition_1_zeroCost_degOne_npHard {C : ℕ} (hC : 3 ≤ C) :
    NPHard encTemporalGraph (ZeroCostDegOneTRec C) :=
  (KColoring_npHard hC).trans (polyTimeReducible_KColoring_zeroCostDegOneTRec C)

end Papers.arxiv_2511_20338
