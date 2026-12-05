module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.Turing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Theorem 9(2) and Figure 1: Vertex-Cover Reduction and Separation Examples

This module formalizes:

* **Theorem 9(2) (`thm:maxgr2p`, `main.tex:730, 742–752`)**:
  - `vcGame`: the vertex-cover singleton-target game with exact value equal to the minimum vertex
    cover size (`evWinsMaxGenReach_vcGame_iff`).
  - `main_tex_line_747_counterexample`: unconditional `0`-sorry counterexample showing that the
    inequality direction stated at `main.tex:747` is reversed on `K₂`.
  - `maxGenReachSingleton_coNPHard` (Karp reduction from `VertexCoverᶜ`) and
    `maxGenReachSingleton_npTuringHard` (Cook/Turing `NP`-hardness via `coNPHard.npTuringHard`).
* **Figure 1 (`fig:maxproblem`, `main.tex:201–250`)**: `fig1Game` and `fig1AdamGame`, separating
  `GenReach`, `MaxGenReach`, and `MaxGenReachPromise` in both two-player and Adam-only games.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 9(2): Vertex Cover Game, `main.tex:747` Disproof, and `coNP`/`NP`-Turing Hardness -/

/-- Non-loop declared edges of an undirected `Graph` `G`. -/
@[expose]
def vcEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e =>
    decide (e.1 ≠ e.2) && decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices)

theorem mem_vcEdges_iff {G : Graph} {e : ℕ × ℕ} :
    e ∈ vcEdges G ↔ e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp only [vcEdges, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Graph.mem_distinctVertices, and_assoc]

/-- Fallback 1-vertex singleton-target game used when `vcEdges G` is empty. -/
@[expose]
def vcFallbackGame : GenReachGame where
  numVerts := 1
  adj _ _ := true
  deadlockFree _ := ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  isEve _ := true
  start := ⟨0, Nat.zero_lt_one⟩
  numTargets := 1
  targets _ _ := true

/-- Core vertex-cover game constructed from a graph `G` with at least one non-loop declared edge. -/
@[expose]
def vcGameCore (G : Graph) (hE : 0 < (vcEdges G).length) : GenReachGame where
  numVerts := G.distinctVertices.length + (vcEdges G).length
  adj u v :=
    if u.val < G.distinctVertices.length then decide (G.distinctVertices.length ≤ v.val)
    else
      if hv : v.val < G.distinctVertices.length then
        let e := (vcEdges G)[u.val - G.distinctVertices.length]'(by omega)
        let w := G.distinctVertices[v.val]'hv
        decide (w = e.1) || decide (w = e.2)
      else false
  deadlockFree u := by
    by_cases hu : u.val < G.distinctVertices.length
    · refine ⟨⟨G.distinctVertices.length, by omega⟩, ?_⟩
      simp [hu]
    · have he_mem : (vcEdges G)[u.val - G.distinctVertices.length]'(by omega) ∈ vcEdges G :=
        List.getElem_mem (by omega)
      have h1_mem : ((vcEdges G)[u.val - G.distinctVertices.length]'(by omega)).1 ∈
          G.distinctVertices :=
        Graph.mem_distinctVertices.mpr (mem_vcEdges_iff.mp he_mem).2.2.1
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h1_mem
      refine ⟨⟨j, by omega⟩, ?_⟩
      simp [hu, hj, hj_eq]
  isEve u := decide (u.val < G.distinctVertices.length)
  start := ⟨G.distinctVertices.length, by omega⟩
  numTargets := G.distinctVertices.length
  targets i v := decide (v.val = i.val)

/-- The two-player singleton-target game `vcGame G` constructed from `G` in the proof of
Theorem 9(2) (`main.tex:743–746`):
* `V_Eve` = distinct declared vertices of `G` (`0 .. n - 1`),
* `V_Adam` = non-loop declared edges of `G` (`n .. n + m - 1`),
* edges `v → e` for all `v ∈ V_Eve, e ∈ V_Adam`, and `e = (a, b) → a, b` for `e ∈ V_Adam`,
* start vertex = first edge in `V_Adam`, targets = `{{v} | v ∈ V_Eve}`.
(Falls back to `vcFallbackGame` when `G` has no non-loop declared edges.) -/
@[expose]
def vcGame (G : Graph) : GenReachGame :=
  if hE : 0 < (vcEdges G).length then vcGameCore G hE else vcFallbackGame

theorem vcGame_eq_core (G : Graph) (hE : 0 < (vcEdges G).length) :
    vcGame G = vcGameCore G hE := by
  simp [vcGame, hE]

theorem vcGame_eq_fallback (G : Graph) (hE : ¬ 0 < (vcEdges G).length) :
    vcGame G = vcFallbackGame := by
  simp [vcGame, hE]

private theorem vcFallbackGame_allTargetsSingleton : vcFallbackGame.AllTargetsSingleton := by
  intro F hF
  obtain ⟨i, rfl⟩ := vcFallbackGame.mem_targetFamily.mp hF
  have hset : vcFallbackGame.targetSet i = {vcFallbackGame.start} := by
    ext v
    have hv0 : v.val = 0 := by have := v.isLt; exact Nat.lt_one_iff.mp this
    rw [vcFallbackGame.mem_targetSet, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun _ => hv0, fun _ => rfl⟩
  rw [hset, Finset.card_singleton]

theorem vcGame_allTargetsSingleton (G : Graph) : (vcGame G).AllTargetsSingleton := by
  by_cases hE : 0 < (vcEdges G).length
  · rw [vcGame_eq_core G hE]
    intro F hF
    obtain ⟨i, rfl⟩ := (vcGameCore G hE).mem_targetFamily.mp hF
    have hset : (vcGameCore G hE).targetSet i =
        {⟨i.val, by have := i.isLt; dsimp [vcGameCore] at this ⊢; omega⟩} := by
      ext v
      rw [(vcGameCore G hE).mem_targetSet, Finset.mem_singleton, Fin.ext_iff]
      simp [vcGameCore]
    rw [hset, Finset.card_singleton]
  · rw [vcGame_eq_fallback G hE]
    exact vcFallbackGame_allTargetsSingleton

/-- **Exact Value Theorem for `vcGame G`** (correcting the inequality direction at `main.tex:747`):
when `G` has at least one non-loop declared edge, Eve can force visiting at least `k` singleton
targets in `vcGame G` if and only if EVERY vertex cover of `G` has size at least `k`
(i.e. `k ≤ τ(G)`). -/
theorem evWinsMaxGenReach_vcGame_iff (G : Graph) (hE : 0 < (vcEdges G).length) (k : ℕ) :
    (vcGame G).EvWinsMaxGenReach k ↔
      ∀ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) →
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) →
        k ≤ S.card := by
  classical
  rw [vcGame_eq_core G hE]
  set V := G.distinctVertices
  set E := vcEdges G
  let H : GenReachGame := vcGameCore G hE
  have hN : H.numVerts = V.length + E.length := rfl
  have hT : H.numTargets = V.length := rfl
  have hstart : H.start.val = V.length := rfl
  have hisEve : ∀ u : Fin H.numVerts, H.isEve u = decide (u.val < V.length) := fun _ => rfl
  have hadj_eve : ∀ u v : Fin H.numVerts, u.val < V.length →
      H.adj u v = decide (V.length ≤ v.val) := by
    intro u v hu
    have hu' : u.val < G.distinctVertices.length := hu
    change (if u.val < G.distinctVertices.length then decide (G.distinctVertices.length ≤ v.val)
      else _) = decide (G.distinctVertices.length ≤ v.val)
    simp only [hu', ↓reduceIte]
  have hadj_adam : ∀ (u v : Fin H.numVerts) (hu : V.length ≤ u.val),
      H.adj u v = true ↔
        ∃ hv : v.val < V.length,
          V[v.val]'hv = (E[u.val - V.length]'(by omega)).1 ∨
          V[v.val]'hv = (E[u.val - V.length]'(by omega)).2 := by
    intro u v hu
    have hu_lt : u.val < G.distinctVertices.length + (vcEdges G).length := u.isLt
    have hnot : ¬ u.val < G.distinctVertices.length := by
      have : V.length = G.distinctVertices.length := rfl; omega
    have hu_sub : u.val - G.distinctVertices.length < (vcEdges G).length := by omega
    change (if u.val < G.distinctVertices.length then _
      else if hv : v.val < G.distinctVertices.length then
        decide (G.distinctVertices[v.val]'hv =
          ((vcEdges G)[u.val - G.distinctVertices.length]'hu_sub).1) ||
        decide (G.distinctVertices[v.val]'hv =
          ((vcEdges G)[u.val - G.distinctVertices.length]'hu_sub).2)
      else false) = true ↔ _
    simp only [hnot, ↓reduceIte]
    split_ifs with hv
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
    · exact ⟨False.elim, fun ⟨hlt, _⟩ => absurd hlt hv⟩
  have htgt : ∀ (i : Fin H.numTargets) (v : Fin H.numVerts),
      v ∈ H.targetSet i ↔ v.val = i.val := by
    intro i v
    rw [H.mem_targetSet]
    simp [H, vcGameCore]
  constructor
  · rintro ⟨σ, hσ⟩ S hSV hScov
    have hpick : ∀ (u : Fin H.numVerts), H.isEve u = false →
        ∃ v : Fin H.numVerts, H.adj u v = true ∧ ∃ hv : v.val < V.length, V[v.val]'hv ∈ S := by
      intro u hu
      rw [hisEve, decide_eq_false_iff_not] at hu
      have hu_ge : V.length ≤ u.val := by omega
      have hj_lt : u.val - V.length < E.length := by omega
      have he_mem : E[u.val - V.length]'hj_lt ∈ E := List.getElem_mem hj_lt
      obtain ⟨he_in, hne, h1v, h2v⟩ := mem_vcEdges_iff.mp he_mem
      have hadjG : G.toSimpleGraph.Adj (E[u.val - V.length]'hj_lt).1
          (E[u.val - V.length]'hj_lt).2 :=
        Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl he_in⟩
      rcases hScov _ h1v _ h2v hadjG with h1S | h2S
      · have h1V : (E[u.val - V.length]'hj_lt).1 ∈ V := Graph.mem_distinctVertices.mpr h1v
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h1V
        refine ⟨⟨j, by omega⟩, (hadj_adam u ⟨j, by omega⟩ hu_ge).mpr ⟨hj, Or.inl hj_eq⟩,
          hj, by rwa [hj_eq]⟩
      · have h2V : (E[u.val - V.length]'hj_lt).2 ∈ V := Graph.mem_distinctVertices.mpr h2v
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem h2V
        refine ⟨⟨j, by omega⟩, (hadj_adam u ⟨j, by omega⟩ hu_ge).mpr ⟨hj, Or.inr hj_eq⟩,
          hj, by rwa [hj_eq]⟩
    let τ : H.AdamStrategy :=
      { move := fun _ u =>
          if hu : H.isEve u = false then (hpick u hu).choose else (H.deadlockFree u).choose
        valid := fun _ u hu => by simp only [hu, ↓reduceDIte]; exact (hpick u hu).choose_spec.1 }
    have hplay_in_S : ∀ step, ∀ hlt : (H.play σ τ H.start step).val < V.length,
        V[(H.play σ τ H.start step).val]'hlt ∈ S := by
      intro step
      cases step with
      | zero =>
        intro hlt
        rw [H.play_zero, hstart] at hlt
        omega
      | succ step =>
        intro hlt
        have hadj_step : H.adj (H.play σ τ H.start step) (H.play σ τ H.start (step + 1)) = true :=
          H.play_adj σ τ H.start step
        by_cases hev : (H.play σ τ H.start step).val < V.length
        · rw [hadj_eve _ _ hev, decide_eq_true_eq] at hadj_step
          omega
        · have had : H.isEve (H.play σ τ H.start step) = false := by
            rw [hisEve, decide_eq_false_iff_not]; exact hev
          have hmv : H.play σ τ H.start (step + 1) = (hpick _ had).choose := by
            rw [H.play_succ, had]
            simp only [Bool.false_eq_true, ↓reduceIte, τ, had, ↓reduceDIte]
          obtain ⟨_, hv_S⟩ := (hpick _ had).choose_spec.2
          have hval : (H.play σ τ H.start (step + 1)).val = ((hpick _ had).choose).val :=
            congrArg Fin.val hmv
          simpa [hval] using hv_S
    have hcard_le : (H.visitedTargets (H.play σ τ H.start)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn
        (fun F => if h : ∃ i : Fin H.numTargets, H.targetSet i = F then
          V[h.choose.val]'(by have := h.choose.isLt; omega) else 0)
        (fun F hF => ?_) (fun F₁ hF₁ F₂ hF₂ heq => ?_)
      · obtain ⟨hFm, ⟨step, hstep⟩⟩ := H.mem_visitedTargets.mp hF
        have hex : ∃ i : Fin H.numTargets, H.targetSet i = F := H.mem_targetFamily.mp hFm
        simp only [hex, ↓reduceDIte]
        have hF_eq : H.targetSet hex.choose = F := hex.choose_spec
        rw [← hF_eq, htgt] at hstep
        have hlt : (H.play σ τ H.start step).val < V.length := by
          have := hex.choose.isLt; omega
        have hS := hplay_in_S step hlt
        simpa [hstep] using hS
      · have hex1 : ∃ i : Fin H.numTargets, H.targetSet i = F₁ :=
          H.mem_targetFamily.mp (H.mem_visitedTargets.mp hF₁).1
        have hex2 : ∃ i : Fin H.numTargets, H.targetSet i = F₂ :=
          H.mem_targetFamily.mp (H.mem_visitedTargets.mp hF₂).1
        simp only [hex1, hex2, ↓reduceDIte] at heq
        have hind := (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp heq
        have hfin : hex1.choose = hex2.choose := Fin.ext hind
        rw [← hex1.choose_spec, ← hex2.choose_spec, hfin]
    exact (hσ τ).trans hcard_le
  · intro hAll
    let σ : H.EveStrategy :=
      { move := fun hist _ => ⟨V.length + ((hist.length / 2 + 1) % E.length), by
          have : (hist.length / 2 + 1) % E.length < E.length := Nat.mod_lt _ hE
          omega⟩
        valid := fun hist u hu => by
          rw [hisEve, decide_eq_true_eq] at hu
          rw [hadj_eve _ _ hu, decide_eq_true_eq]
          dsimp only; omega }
    refine ⟨σ, fun τ => ?_⟩
    have hrr : ∀ t : ℕ,
        (H.play σ τ H.start (2 * t)).val = V.length + (t % E.length) ∧
        (H.play σ τ H.start (2 * t + 1)).val < V.length := by
      intro t
      induction t with
      | zero =>
        have h0 : (H.play σ τ H.start 0).val = V.length + (0 % E.length) := by
          rw [H.play_zero, hstart, Nat.zero_mod, Nat.add_zero]
        have hadj0 := H.play_adj σ τ H.start 0
        have h1 : (H.play σ τ H.start 1).val < V.length :=
          ((hadj_adam _ _ (by omega)).mp hadj0).1
        exact ⟨h0, h1⟩
      | succ t ih =>
        have h2t1_eve : H.isEve (H.play σ τ H.start (2 * t + 1)) = true := by
          rw [hisEve, decide_eq_true_eq]; exact ih.2
        have h2t2 : (H.play σ τ H.start (2 * (t + 1))).val =
            V.length + ((t + 1) % E.length) := by
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, H.play_succ, h2t1_eve]
          simp only [↓reduceIte, σ, H.playPrefix_fst_length]
          congr 2
          omega
        have hadj2 := H.play_adj σ τ H.start (2 * (t + 1))
        have h2t3 : (H.play σ τ H.start (2 * (t + 1) + 1)).val < V.length :=
          ((hadj_adam _ _ (by omega)).mp hadj2).1
        exact ⟨h2t2, h2t3⟩
    let visIdx : Finset (Fin V.length) := Finset.univ.filter fun j =>
      ∃ step, (H.play σ τ H.start step).val = j.val
    let S : Finset ℕ := visIdx.image fun j => V[j.val]'j.isLt
    have hSV : ∀ v ∈ S, v ∈ G.vertices := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem j.isLt)
    have hScov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
        G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
      intro u hu v hv hadjG
      obtain ⟨hne, hor⟩ := Graph.toSimpleGraph_adj.mp hadjG
      have hex_e : ∃ e ∈ E, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
        rcases hor with h1 | h2
        · exact ⟨(u, v), mem_vcEdges_iff.mpr ⟨h1, hne, hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v, u), mem_vcEdges_iff.mpr ⟨h2, Ne.symm hne, hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨e, he_mem, he_end⟩ := hex_e
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem he_mem
      have hpos := (hrr idx).1
      rw [Nat.mod_eq_of_lt hidx] at hpos
      have hadj_step := H.play_adj σ τ H.start (2 * idx)
      obtain ⟨hv_lt, hv_end⟩ := (hadj_adam _ _ (by omega)).mp hadj_step
      have hidx_sub : (H.play σ τ H.start (2 * idx)).val - V.length = idx := by omega
      have he_eq : E[(H.play σ τ H.start (2 * idx)).val - V.length]'(by omega) = e := by
        simpa [hidx_sub] using hidx_eq
      rw [he_eq] at hv_end
      let wIdx : Fin V.length := ⟨(H.play σ τ H.start (2 * idx + 1)).val, hv_lt⟩
      have hw_mem : V[wIdx.val]'wIdx.isLt ∈ S :=
        Finset.mem_image.mpr ⟨wIdx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨2 * idx + 1, rfl⟩⟩,
          rfl⟩
      rcases he_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv_end with h | h
      · left; rwa [← h]
      · right; rwa [← h]
      · right; rwa [← h]
      · left; rwa [← h]
    have hk_le_S : k ≤ S.card := hAll S hSV hScov
    have hS_le_vis : S.card ≤ (H.visitedTargets (H.play σ τ H.start)).card := by
      have hS_eq : S.card = visIdx.card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h =>
          Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).mp h)
      rw [hS_eq]
      refine Finset.card_le_card_of_injOn
        (fun j => H.targetSet ⟨j.val, by omega⟩)
        (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
      · obtain ⟨step, hstep⟩ := (Finset.mem_filter.mp hj).2
        refine H.mem_visitedTargets.mpr ⟨H.mem_targetFamily.mpr ⟨⟨j.val, by omega⟩, rfl⟩,
          ⟨step, (htgt ⟨j.val, by omega⟩ _).mpr hstep⟩⟩
      · dsimp only at heq
        have h1 : (⟨j₁.val, by omega⟩ : Fin H.numVerts) ∈ H.targetSet ⟨j₁.val, by omega⟩ :=
          (htgt _ _).mpr rfl
        rw [heq, htgt] at h1
        exact Fin.ext h1
    exact hk_le_S.trans hS_le_vis

/-- **Public `0`-sorry counterexample to the reversed inequality at `main.tex:747`
(`arXiv:2509.14091`)**: on `K₂ = ({0, 1}, {(0, 1)})`:
1. `K₂` has a vertex cover of size `2 ≤ 2` (`⟨K₂, 2⟩ ∈ VertexCover`), yet Eve CANNOT force visiting
   `2` targets in `vcGame K₂`, since Adam can always play the vertex cover `{0}` of size `1`.
2. `K₂` has NO vertex cover of size `≤ 0` (`⟨K₂, 0⟩ ∉ VertexCover`), yet Eve trivially reaches `≥ 0`
   targets (`(vcGame K₂).EvWinsMaxGenReach 0`).

Both directions of *"G has a vertex cover of size at most ℓ iff Eve can reach at least ℓ targets"*
(`main.tex:747`) fail; the exact characterization is `k ≤ τ(G)` (`evWinsMaxGenReach_vcGame_iff`). -/
theorem main_tex_line_747_counterexample :
    let K2 : Graph := ⟨[0, 1], [(0, 1)]⟩
    (⟨K2, 2⟩ : VertexCoverInstance) ∈ VertexCover ∧
      ¬ (vcGame K2).EvWinsMaxGenReach 2 ∧
    (⟨K2, 0⟩ : VertexCoverInstance) ∉ VertexCover ∧
      (vcGame K2).EvWinsMaxGenReach 0 := by
  intro K2
  have hE : 0 < (vcEdges K2).length := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_VertexCover_iff_mk]
    refine ⟨{0, 1}, fun v hv => by
        simp only [K2, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
          List.not_mem_nil, or_false] at hv ⊢
        exact hv,
      fun u hu _ _ _ => Or.inl (by
        simp only [K2, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
          List.not_mem_nil, or_false] at hu ⊢
        exact hu), by decide⟩
  · rw [evWinsMaxGenReach_vcGame_iff K2 hE 2]
    intro h
    have hle := h {0} (fun v hv => by
        simp only [K2, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        exact Or.inl hv)
      (fun u _ v _ hadj => by
        obtain ⟨_, h1 | h2⟩ := Graph.toSimpleGraph_adj.mp hadj
        · simp only [K2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          exact Or.inl (Finset.mem_singleton.mpr h1.1)
        · simp only [K2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
          exact Or.inr (Finset.mem_singleton.mpr h2.1))
    simp at hle
  · rw [mem_VertexCover_iff_mk]
    rintro ⟨S, _, hcov, hcard⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    have hadj : K2.toSimpleGraph.Adj 0 1 :=
      Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl (by simp [K2])⟩
    have h01 := hcov 0 (by simp [K2]) 1 (by simp [K2]) hadj
    simp [hS0] at h01
  · exact ⟨(vcGame K2).defaultEveStrategy, fun _ => Nat.zero_le _⟩

/-- Fallback YES singleton instance `(1 vertex, 1 singleton target, threshold = 1)`. -/
@[expose]
def vcYesSingInst : MaxGenReachInstance := ⟨vcFallbackGame, 1⟩

/-- Fallback NO singleton instance `(1 vertex, 1 singleton target, threshold = 2)`. -/
@[expose]
def vcNoSingInst : MaxGenReachInstance := ⟨vcFallbackGame, 2⟩

private theorem vcYesSingInst_mem : vcYesSingInst ∈ MaxGenReachSingleton := by
  refine ⟨vcFallbackGame_allTargetsSingleton, ⟨vcFallbackGame.defaultEveStrategy, fun τ => ?_⟩⟩
  have hmem : vcFallbackGame.targetSet ⟨0, Nat.zero_lt_one⟩ ∈
      vcFallbackGame.visitedTargets (vcFallbackGame.play vcFallbackGame.defaultEveStrategy τ
        vcFallbackGame.start) :=
    vcFallbackGame.mem_visitedTargets.mpr
      ⟨vcFallbackGame.mem_targetFamily.mpr ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩,
        ⟨0, vcFallbackGame.mem_targetSet.mpr rfl⟩⟩
  exact Finset.one_le_card.mpr ⟨_, hmem⟩

private theorem vcNoSingInst_notMem : vcNoSingInst ∉ MaxGenReachSingleton := by
  rintro ⟨_, ⟨σ, hσ⟩⟩
  have hle : 2 ≤ (vcFallbackGame.visitedTargets
      (vcFallbackGame.play σ vcFallbackGame.defaultAdamStrategy vcFallbackGame.start)).card :=
    hσ vcFallbackGame.defaultAdamStrategy
  have hcard : (vcFallbackGame.visitedTargets
      (vcFallbackGame.play σ vcFallbackGame.defaultAdamStrategy vcFallbackGame.start)).card ≤
      vcFallbackGame.targetFamily.card :=
    Finset.card_le_card fun F hF => (vcFallbackGame.mem_visitedTargets.mp hF).1
  have htf : vcFallbackGame.targetFamily.card ≤ 1 := vcFallbackGame.targetFamily_card_le
  omega

/-- Karp reduction from `VertexCoverᶜ` to `MaxGenReachSingleton`. -/
@[expose]
def vcToMaxGenReach (x : VertexCoverInstance) : MaxGenReachInstance :=
  if x.graph.distinctVertices.length < x.k then vcYesSingInst
  else if (vcEdges x.graph).length = 0 then vcNoSingInst
  else ⟨vcGame x.graph, x.k + 1⟩

theorem vcToMaxGenReach_mem_iff (x : VertexCoverInstance) :
    vcToMaxGenReach x ∈ MaxGenReachSingleton ↔ x ∈ VertexCoverᶜ := by
  classical
  rw [Set.mem_compl_iff, mem_VertexCover_iff_exists_card_le, ← Graph.length_distinctVertices]
  unfold vcToMaxGenReach
  split_ifs with hlt hE0
  · simp only [vcYesSingInst_mem, true_iff, not_and]
    intro hle; omega
  · simp only [vcNoSingInst_notMem, false_iff, Classical.not_not]
    refine ⟨by omega, ∅, fun _ h => absurd h (Finset.notMem_empty _), ?_, Nat.zero_le _⟩
    intro u hu v hv hadj
    obtain ⟨hne, h1 | h2⟩ := Graph.toSimpleGraph_adj.mp hadj
    · have hm : (u, v) ∈ vcEdges x.graph := mem_vcEdges_iff.mpr ⟨h1, hne, hu, hv⟩
      have hpos := List.length_pos_of_mem hm
      omega
    · have hm : (v, u) ∈ vcEdges x.graph := mem_vcEdges_iff.mpr ⟨h2, Ne.symm hne, hv, hu⟩
      have hpos := List.length_pos_of_mem hm
      omega
  · have hE : 0 < (vcEdges x.graph).length := Nat.pos_of_ne_zero hE0
    simp only [mem_MaxGenReachSingleton_iff, vcGame_allTargetsSingleton, true_and,
      evWinsMaxGenReach_vcGame_iff x.graph hE (x.k + 1)]
    have hk_le : x.k ≤ x.graph.distinctVertices.length := by omega
    simp only [hk_le, true_and, not_exists, not_and, not_le]
    refine forall_congr' fun S => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    omega

private theorem computableInPolyTime_vcEdges :
    ComputableInPolyTime vcEdges encGraph (encList (encPair encNat encNat)) := by
  refine filterWithInput (encGraph_edges_polyTime (id' (encIn := encGraph))) ?_
  have hG := fst encGraph (encPair encNat encNat)
  have he := snd encGraph (encPair encNat encNat)
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have he1 := (fst encNat encNat).comp he
  have he2 := (snd encNat encNat).comp he
  exact bool_and.comp
    ((bool_and.comp
      ((decide_not (decide_eq' (encB := encNat) he1 he2)).prod (decide_mem hV he1))).prod
      (decide_mem hV he2))

private theorem computableInPolyTime_vcGame :
    ComputableInPolyTime vcGame encGraph encGame := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hE := computableInPolyTime_vcEdges
  have hn := (length_list encNat).comp hV
  have hm := (length_list (encPair encNat encNat)).comp hE
  have hN := unary_add.comp (hn.prod hm)
  have hcond := unary_lt' (const 0) hm
  have hN' := ite hcond hN (const 1)
  have hs' := ite hcond hn (const 0)
  have hr' := ite hcond hn (const 1)
  have hadj_main : ComputableInPolyTime
      (fun G : Graph =>
        (List.range ((G.distinctVertices.length + (vcEdges G).length) *
          (G.distinctVertices.length + (vcEdges G).length))).map fun idx =>
          let N := G.distinctVertices.length + (vcEdges G).length
          let u := idx / N
          let v := idx % N
          if decide (u < G.distinctVertices.length) then
            decide (G.distinctVertices.length ≤ v)
          else if decide (v < G.distinctVertices.length) then
            let e := (vcEdges G).getD (u - G.distinctVertices.length) (0, 0)
            let w := G.distinctVertices.getD v 0
            decide (w = e.1) || decide (w = e.2)
          else false)
      encGraph encBits := by
    refine mapToBitsWithInput (range.comp (unary_mul.comp (hN.prod hN))) ?_
    have hG1 := fst encGraph encUnary
    have hidx := snd encGraph encUnary
    have hn1 := hn.comp hG1
    have hN1 := hN.comp hG1
    have hu := unary_div' hidx hN1
    have hv := unary_mod' hidx hN1
    have he := listGetDWithInput (hE.comp hG1) (unary_sub.comp (hu.prod hn1)) (0, 0)
    have hw := listGetDWithInput (hV.comp hG1) hv 0
    have hmatch := bool_or.comp
      ((decide_eq' (encB := encNat) hw ((fst encNat encNat).comp he)).prod
        (decide_eq' (encB := encNat) hw ((snd encNat encNat).comp he)))
    exact ite (unary_lt' hu hn1) (unary_le' hn1 hv) (ite (unary_lt' hv hn1) hmatch (const false))
  have heve_main : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (G.distinctVertices.length + (vcEdges G).length)).map fun u =>
          decide (u < G.distinctVertices.length))
      encGraph encBits := by
    refine mapToBitsWithInput (range.comp hN) ?_
    exact unary_lt' (snd encGraph encUnary) (hn.comp (fst encGraph encUnary))
  have htgt_main : ComputableInPolyTime
      (fun G : Graph =>
        (List.range (G.distinctVertices.length *
          (G.distinctVertices.length + (vcEdges G).length))).map fun idx =>
          let N := G.distinctVertices.length + (vcEdges G).length
          decide (idx % N = idx / N))
      encGraph encBits := by
    refine mapToBitsWithInput (range.comp (unary_mul.comp (hn.prod hN))) ?_
    have hG1 := fst encGraph encUnary
    have hidx := snd encGraph encUnary
    have hN1 := hN.comp hG1
    exact unary_eq' (unary_mod' hidx hN1) (unary_div' hidx hN1)
  have hnumVerts : ComputableInPolyTime (fun G : Graph => (vcGame G).numVerts) encGraph encUnary :=
    hN'.of_enc_eq fun G => by
      refine congrArg encUnary ?_
      dsimp only [Function.comp_apply]
      by_cases hEpos : 0 < (vcEdges G).length
      · rw [vcGame_eq_core G hEpos]; simp [hEpos, vcGameCore]
      · rw [vcGame_eq_fallback G hEpos]; simp [hEpos, vcFallbackGame]
  have hstart : ComputableInPolyTime (fun G : Graph => (vcGame G).start.val) encGraph encUnary :=
    hs'.of_enc_eq fun G => by
      refine congrArg encUnary ?_
      dsimp only [Function.comp_apply]
      by_cases hEpos : 0 < (vcEdges G).length
      · rw [vcGame_eq_core G hEpos]; simp [hEpos, vcGameCore]
      · rw [vcGame_eq_fallback G hEpos]; simp [hEpos, vcFallbackGame]
  have hnumTgt : ComputableInPolyTime (fun G : Graph => (vcGame G).numTargets) encGraph encUnary :=
    hr'.of_enc_eq fun G => by
      refine congrArg encUnary ?_
      dsimp only [Function.comp_apply]
      by_cases hEpos : 0 < (vcEdges G).length
      · rw [vcGame_eq_core G hEpos]; simp [hEpos, vcGameCore]
      · rw [vcGame_eq_fallback G hEpos]; simp [hEpos, vcFallbackGame]
  have hadj : ComputableInPolyTime (fun G : Graph => (vcGame G).adjBits) encGraph encBits := by
    refine (ite hcond hadj_main (const [true])).of_enc_eq fun G => congrArg encBits ?_
    dsimp only [Function.comp_apply]
    by_cases hEpos : 0 < (vcEdges G).length
    · rw [vcGame_eq_core G hEpos]
      simp only [decide_eq_true hEpos, ↓reduceIte]
      set H := vcGameCore G hEpos
      have hN_eq : H.numVerts = G.distinctVertices.length + (vcEdges G).length := rfl
      have hNpos : 0 < H.numVerts := H.numVerts_pos
      refine List.ext_getElem (by rw [H.length_adjBits]; simp [hN_eq]) fun idx h1 h2 => ?_
      rw [H.length_adjBits] at h1
      have hu_lt : idx / H.numVerts < H.numVerts :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
      have hv_lt : idx % H.numVerts < H.numVerts := Nat.mod_lt _ hNpos
      have hget := H.getD_adjBits ⟨idx / H.numVerts, hu_lt⟩ ⟨idx % H.numVerts, hv_lt⟩
      have hdm : idx / H.numVerts * H.numVerts + idx % H.numVerts = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx H.numVerts
      rw [hdm, List.getD_eq_getElem _ _ (by rw [H.length_adjBits]; exact h1)] at hget
      rw [hget]
      simp only [List.getElem_map, List.getElem_range]
      dsimp only [H, vcGameCore]
      by_cases hu : idx / (G.distinctVertices.length + (vcEdges G).length) <
          G.distinctVertices.length
      · simp [hu]
      · by_cases hv : idx % (G.distinctVertices.length + (vcEdges G).length) <
            G.distinctVertices.length
        · have hsub_lt : idx / (G.distinctVertices.length + (vcEdges G).length) -
              G.distinctVertices.length < (vcEdges G).length := by
            rw [hN_eq] at hu_lt; omega
          rw [List.getD_eq_getElem _ _ hsub_lt, List.getD_eq_getElem _ _ hv]
          simp [hu, hv]
        · simp [hu, hv]
    · rw [vcGame_eq_fallback G hEpos]
      simp only [decide_eq_false hEpos, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hisEve : ComputableInPolyTime (fun G : Graph => (vcGame G).isEveBits) encGraph encBits := by
    refine (ite hcond heve_main (const [true])).of_enc_eq fun G => congrArg encBits ?_
    dsimp only [Function.comp_apply]
    by_cases hEpos : 0 < (vcEdges G).length
    · rw [vcGame_eq_core G hEpos]
      simp only [decide_eq_true hEpos, ↓reduceIte]
      set H := vcGameCore G hEpos
      have hN_eq : H.numVerts = G.distinctVertices.length + (vcEdges G).length := rfl
      refine List.ext_getElem (by rw [H.length_isEveBits]; simp [hN_eq]) fun idx h1 h2 => ?_
      rw [H.length_isEveBits] at h1
      have hget := H.getD_isEveBits ⟨idx, h1⟩
      rw [List.getD_eq_getElem _ _ (by rw [H.length_isEveBits]; exact h1)] at hget
      rw [hget]
      simp only [List.getElem_map, List.getElem_range, H, vcGameCore]
    · rw [vcGame_eq_fallback G hEpos]
      simp only [decide_eq_false hEpos, Bool.false_eq_true, ↓reduceIte]
      rfl
  have htgt : ComputableInPolyTime (fun G : Graph => (vcGame G).targetBits) encGraph encBits := by
    refine (ite hcond htgt_main (const [true])).of_enc_eq fun G => congrArg encBits ?_
    dsimp only [Function.comp_apply]
    by_cases hEpos : 0 < (vcEdges G).length
    · rw [vcGame_eq_core G hEpos]
      simp only [decide_eq_true hEpos, ↓reduceIte]
      set H := vcGameCore G hEpos
      have hN_eq : H.numVerts = G.distinctVertices.length + (vcEdges G).length := rfl
      have hT_eq : H.numTargets = G.distinctVertices.length := rfl
      have hNpos : 0 < H.numVerts := H.numVerts_pos
      refine List.ext_getElem (by rw [H.length_targetBits]; simp [hN_eq, hT_eq])
        fun idx h1 h2 => ?_
      rw [H.length_targetBits] at h1
      have hi_lt : idx / H.numVerts < H.numTargets :=
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm _ _))
      have hv_lt : idx % H.numVerts < H.numVerts := Nat.mod_lt _ hNpos
      have hget := H.getD_targetBits ⟨idx / H.numVerts, hi_lt⟩ ⟨idx % H.numVerts, hv_lt⟩
      have hdm : idx / H.numVerts * H.numVerts + idx % H.numVerts = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx H.numVerts
      rw [hdm, List.getD_eq_getElem _ _ (by rw [H.length_targetBits]; exact h1)] at hget
      rw [hget]
      simp only [List.getElem_map, List.getElem_range]
      rfl
    · rw [vcGame_eq_fallback G hEpos]
      simp only [decide_eq_false hEpos, Bool.false_eq_true, ↓reduceIte]
      rfl
  exact computableInPolyTime_toGame hnumVerts hstart hnumTgt hadj hisEve htgt

/-- **Theorem 9(2) (`thm:maxgr2p`, `main.tex:730`, sharp Karp form)**:
`MaxGenReachSingleton` is `coNP`-hard under polynomial-time many-one reductions (from
`VertexCoverᶜ`). -/
theorem maxGenReachSingleton_coNPHard : coNPHard encMaxGenReach MaxGenReachSingleton := by
  refine VertexCover_npHard.compl.trans ⟨vcToMaxGenReach, ?_, fun x =>
    (vcToMaxGenReach_mem_iff x).symm⟩
  have hG := encVertexCoverInstance_graph_polyTime (id' (encIn := encVertexCoverInstance))
  have hk := encVertexCoverInstance_k_polyTime (id' (encIn := encVertexCoverInstance))
  have hn := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hm := (length_list (encPair encNat encNat)).comp (computableInPolyTime_vcEdges.comp hG)
  have hcond1 := binary_lt' (unary_to_binary.comp hn) hk
  have hcond2 := unary_eq' hm (const 0)
  have hmain := computableInPolyTime_maxGenReach_mk (computableInPolyTime_vcGame.comp hG)
    (binary_add' hk (const 1))
  refine (ite hcond1 (const (encOut := encMaxGenReach) vcYesSingInst)
    (ite hcond2 (const (encOut := encMaxGenReach) vcNoSingInst) hmain)).of_enc_eq fun x => ?_
  refine congrArg encMaxGenReach ?_
  dsimp only [Function.comp_apply, vcToMaxGenReach]
  by_cases h1 : x.graph.distinctVertices.length < x.k
  · simp [h1]
  · by_cases h2 : (vcEdges x.graph).length = 0 <;> simp [h1, h2]

/-- **Theorem 9(2) (`thm:maxgr2p`, `main.tex:730`, Turing form)**:
`MaxGenReachSingleton` is `NP`-hard under polynomial-time Turing reductions (since every
`coNP`-hard problem is `NP`-Turing-hard). -/
theorem maxGenReachSingleton_npTuringHard : NPTuringHard encMaxGenReach MaxGenReachSingleton :=
  maxGenReachSingleton_coNPHard.npTuringHard

/-! ### Figure 1 (`fig:maxproblem`, `main.tex:201–250`): Separating `GenReach`, `MaxGenReach`,
and `MaxGenReachPromise` -/

/-- Adjacency predicate of the 7-vertex game of Figure 1 (`fig:maxproblem`, `main.tex:201–231`). -/
@[expose]
def fig1Adj (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 6 | 1, 2 | 1, 4 | 2, 3 | 3, 2 | 4, 5 | 5, 4 | 6, 6 => true
  | _, _ => false

private theorem fig1Adj_iff (u v : Fin 7) :
    fig1Adj u v = true ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 6)) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 4)) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
      (u.val = 6 ∧ v.val = 6) := by
  fin_cases u <;> fin_cases v <;> decide

/-- The 7-vertex singleton-target game of Figure 1 (`fig:maxproblem`, `main.tex:201–231`).
Vertices: `0 = s` (Eve), `1 = u` (Adam), `2 = u₁`, `3 = u₂`, `4 = u₃`, `5 = u₄`, `6 = v` (Eve).
Targets: `{u₁}, {u₂}, {u₃}, {u₄}, {v}`. -/
@[expose]
def fig1Game : GenReachGame where
  numVerts := 7
  adj := fig1Adj
  deadlockFree u := by
    fin_cases u
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl⟩
    · exact ⟨⟨4, by decide⟩, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl⟩
  isEve u := decide (u.val ≠ 1)
  start := ⟨0, by decide⟩
  numTargets := 5
  targets i v := decide (v.val = i.val + 2)

/-- The Adam-only modification of Figure 1 (`main.tex:246–250`), where Adam controls all 7
vertices. -/
@[expose]
def fig1AdamGame : GenReachGame where
  numVerts := 7
  adj := fig1Adj
  deadlockFree := fig1Game.deadlockFree
  isEve _ := false
  start := ⟨0, by decide⟩
  numTargets := 5
  targets i v := decide (v.val = i.val + 2)

private theorem fig1Game_mem_targetSet (i : Fin fig1Game.numTargets)
    (v : Fin fig1Game.numVerts) : v ∈ fig1Game.targetSet i ↔ v.val = i.val + 2 := by
  rw [fig1Game.mem_targetSet]
  change decide (v.val = i.val + 2) = true ↔ v.val = i.val + 2
  exact decide_eq_true_iff

private theorem fig1AdamGame_mem_targetSet (i : Fin fig1AdamGame.numTargets)
    (v : Fin fig1AdamGame.numVerts) : v ∈ fig1AdamGame.targetSet i ↔ v.val = i.val + 2 := by
  rw [fig1AdamGame.mem_targetSet]
  change decide (v.val = i.val + 2) = true ↔ v.val = i.val + 2
  exact decide_eq_true_iff

private theorem fig1Game_adj_iff (u v : Fin fig1Game.numVerts) :
    fig1Game.adj u v = true ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 6)) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 4)) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
      (u.val = 6 ∧ v.val = 6) :=
  fig1Adj_iff u v

private theorem fig1AdamGame_adj_iff (u v : Fin fig1AdamGame.numVerts) :
    fig1AdamGame.adj u v = true ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 6)) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 4)) ∨
      (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4) ∨
      (u.val = 6 ∧ v.val = 6) :=
  fig1Adj_iff u v

theorem fig1Game_allTargetsSingleton : fig1Game.AllTargetsSingleton := by
  intro F hF
  obtain ⟨i, rfl⟩ := fig1Game.mem_targetFamily.mp hF
  have hi : i.val < 5 := i.isLt
  have hset : fig1Game.targetSet i = {⟨i.val + 2, by dsimp [fig1Game]; omega⟩} := by
    ext v
    rw [fig1Game_mem_targetSet, Finset.mem_singleton, Fin.ext_iff]
  rw [hset, Finset.card_singleton]

theorem fig1Game_evWinsMaxGenReach_two : fig1Game.EvWinsMaxGenReach 2 := by
  let σ : fig1Game.EveStrategy :=
    { move := fun _ u =>
        match u.val with
        | 0 => ⟨1, by decide⟩
        | 2 => ⟨3, by decide⟩
        | 3 => ⟨2, by decide⟩
        | 4 => ⟨5, by decide⟩
        | 5 => ⟨4, by decide⟩
        | _ => ⟨6, by decide⟩
      valid := fun _ u hu => by fin_cases u <;> simp_all [fig1Game, fig1Adj] }
  refine ⟨σ, fun τ => ?_⟩
  have h1 : fig1Game.play σ τ fig1Game.start 1 = ⟨1, by decide⟩ := rfl
  have hadj1 : fig1Game.adj ⟨1, by decide⟩ (fig1Game.play σ τ fig1Game.start 2) = true := by
    have := fig1Game.play_adj σ τ fig1Game.start 1
    rwa [h1] at this
  have h2_cases : (fig1Game.play σ τ fig1Game.start 2).val = 2 ∨
      (fig1Game.play σ τ fig1Game.start 2).val = 4 := by
    have h := (fig1Game_adj_iff _ _).mp hadj1
    dsimp only at h; omega
  rcases h2_cases with h2 | h2
  · have h2f : fig1Game.play σ τ fig1Game.start 2 = ⟨2, by decide⟩ := Fin.ext h2
    have h3 : fig1Game.play σ τ fig1Game.start 3 = ⟨3, by decide⟩ := by
      rw [fig1Game.play_succ, h2f]; rfl
    have hm0 : fig1Game.targetSet ⟨0, by decide⟩ ∈
        fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) :=
      fig1Game.mem_visitedTargets.mpr
        ⟨fig1Game.mem_targetFamily.mpr ⟨⟨0, by decide⟩, rfl⟩,
          ⟨2, (fig1Game_mem_targetSet _ _).mpr h2⟩⟩
    have hm1 : fig1Game.targetSet ⟨1, by decide⟩ ∈
        fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) :=
      fig1Game.mem_visitedTargets.mpr
        ⟨fig1Game.mem_targetFamily.mpr ⟨⟨1, by decide⟩, rfl⟩,
          ⟨3, (fig1Game_mem_targetSet _ _).mpr (by rw [h3])⟩⟩
    have hne : fig1Game.targetSet ⟨0, by decide⟩ ≠ fig1Game.targetSet ⟨1, by decide⟩ := by
      intro heq
      have h : (⟨2, by decide⟩ : Fin fig1Game.numVerts) ∈ fig1Game.targetSet ⟨0, by decide⟩ :=
        (fig1Game_mem_targetSet _ _).mpr rfl
      rw [heq, fig1Game_mem_targetSet] at h
      simp at h
    have hsub : ({fig1Game.targetSet ⟨0, by decide⟩, fig1Game.targetSet ⟨1, by decide⟩} :
        Finset _) ⊆ fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) := by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> assumption
    calc 2 = ({fig1Game.targetSet ⟨0, by decide⟩, fig1Game.targetSet ⟨1, by decide⟩} :
          Finset _).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  · have h2f : fig1Game.play σ τ fig1Game.start 2 = ⟨4, by decide⟩ := Fin.ext h2
    have h3 : fig1Game.play σ τ fig1Game.start 3 = ⟨5, by decide⟩ := by
      rw [fig1Game.play_succ, h2f]; rfl
    have hm2 : fig1Game.targetSet ⟨2, by decide⟩ ∈
        fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) :=
      fig1Game.mem_visitedTargets.mpr
        ⟨fig1Game.mem_targetFamily.mpr ⟨⟨2, by decide⟩, rfl⟩,
          ⟨2, (fig1Game_mem_targetSet _ _).mpr h2⟩⟩
    have hm3 : fig1Game.targetSet ⟨3, by decide⟩ ∈
        fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) :=
      fig1Game.mem_visitedTargets.mpr
        ⟨fig1Game.mem_targetFamily.mpr ⟨⟨3, by decide⟩, rfl⟩,
          ⟨3, (fig1Game_mem_targetSet _ _).mpr (by rw [h3])⟩⟩
    have hne : fig1Game.targetSet ⟨2, by decide⟩ ≠ fig1Game.targetSet ⟨3, by decide⟩ := by
      intro heq
      have h : (⟨4, by decide⟩ : Fin fig1Game.numVerts) ∈ fig1Game.targetSet ⟨2, by decide⟩ :=
        (fig1Game_mem_targetSet _ _).mpr rfl
      rw [heq, fig1Game_mem_targetSet] at h
      simp at h
    have hsub : ({fig1Game.targetSet ⟨2, by decide⟩, fig1Game.targetSet ⟨3, by decide⟩} :
        Finset _) ⊆ fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) := by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> assumption
    calc 2 = ({fig1Game.targetSet ⟨2, by decide⟩, fig1Game.targetSet ⟨3, by decide⟩} :
          Finset _).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub

/-- Adam positional strategy always playing `u → target` (`u = 1 → 2` or `u = 1 → 4`). -/
private def fig1AdamTrap (target : Fin 7) (hvalid : fig1Adj ⟨1, by decide⟩ target = true) :
    fig1Game.AdamStrategy where
  move _ _ := target
  valid _ u hu := by
    have hu1 : u = ⟨1, by decide⟩ := by
      have : u.val = 1 := by
        have := decide_eq_false_iff_not.mp hu
        exact Classical.not_not.mp this
      exact Fin.ext this
    subst hu1; exact hvalid

private theorem fig1Game_play_trap_left (σ : fig1Game.EveStrategy) :
    let τ := fig1AdamTrap ⟨2, by decide⟩ rfl
    (∀ n, (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 1, 2, 3} : Finset ℕ)) ∨
    (∀ n, (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 6} : Finset ℕ)) := by
  intro τ
  have hadj0 : fig1Game.adj fig1Game.start (fig1Game.play σ τ fig1Game.start 1) = true := by
    have := fig1Game.play_adj σ τ fig1Game.start 0; rwa [fig1Game.play_zero] at this
  have h1 : (fig1Game.play σ τ fig1Game.start 1).val = 1 ∨
      (fig1Game.play σ τ fig1Game.start 1).val = 6 := by
    have h := (fig1Game_adj_iff _ _).mp hadj0
    have hs : fig1Game.start.val = 0 := rfl
    rw [hs] at h; omega
  rcases h1 with h1 | h1
  · left
    have hge1 : ∀ n, 1 ≤ n →
        (fig1Game.play σ τ fig1Game.start n).val ∈ ({1, 2, 3} : Finset ℕ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp [h1]
        | succ m =>
          have hm := ih (by omega)
          have hadj := (fig1Game_adj_iff _ _).mp (fig1Game.play_adj σ τ fig1Game.start (m + 1))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h
          · have hcur : fig1Game.play σ τ fig1Game.start (m + 1) = ⟨1, by decide⟩ := Fin.ext h
            have hnxt : fig1Game.play σ τ fig1Game.start (m + 2) = ⟨2, by decide⟩ := by
              rw [fig1Game.play_succ, hcur]; rfl
            rw [hnxt]; simp
          · omega
          · omega
    intro n
    cases n with
    | zero => rw [fig1Game.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n =>
      have hm := hge1 (n + 1) (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; exact Or.inr hm
  · right
    have hge1 : ∀ n, 1 ≤ n → (fig1Game.play σ τ fig1Game.start n).val = 6 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => exact h1
        | succ m =>
          have hcur := ih (by omega)
          have hadj := (fig1Game_adj_iff _ _).mp (fig1Game.play_adj σ τ fig1Game.start (m + 1))
          omega
    intro n
    cases n with
    | zero => rw [fig1Game.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n => simp [hge1 (n + 1) (by omega)]

private theorem fig1Game_play_trap_right (σ : fig1Game.EveStrategy) :
    let τ := fig1AdamTrap ⟨4, by decide⟩ rfl
    (∀ n, (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 1, 4, 5} : Finset ℕ)) ∨
    (∀ n, (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 6} : Finset ℕ)) := by
  intro τ
  have hadj0 : fig1Game.adj fig1Game.start (fig1Game.play σ τ fig1Game.start 1) = true := by
    have := fig1Game.play_adj σ τ fig1Game.start 0; rwa [fig1Game.play_zero] at this
  have h1 : (fig1Game.play σ τ fig1Game.start 1).val = 1 ∨
      (fig1Game.play σ τ fig1Game.start 1).val = 6 := by
    have h := (fig1Game_adj_iff _ _).mp hadj0
    have hs : fig1Game.start.val = 0 := rfl
    rw [hs] at h; omega
  rcases h1 with h1 | h1
  · left
    have hge1 : ∀ n, 1 ≤ n →
        (fig1Game.play σ τ fig1Game.start n).val ∈ ({1, 4, 5} : Finset ℕ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp [h1]
        | succ m =>
          have hm := ih (by omega)
          have hadj := (fig1Game_adj_iff _ _).mp (fig1Game.play_adj σ τ fig1Game.start (m + 1))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h
          · have hcur : fig1Game.play σ τ fig1Game.start (m + 1) = ⟨1, by decide⟩ := Fin.ext h
            have hnxt : fig1Game.play σ τ fig1Game.start (m + 2) = ⟨4, by decide⟩ := by
              rw [fig1Game.play_succ, hcur]; rfl
            rw [hnxt]; simp
          · omega
          · omega
    intro n
    cases n with
    | zero => rw [fig1Game.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n =>
      have hm := hge1 (n + 1) (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; exact Or.inr hm
  · right
    have hge1 : ∀ n, 1 ≤ n → (fig1Game.play σ τ fig1Game.start n).val = 6 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => exact h1
        | succ m =>
          have hcur := ih (by omega)
          have hadj := (fig1Game_adj_iff _ _).mp (fig1Game.play_adj σ τ fig1Game.start (m + 1))
          omega
    intro n
    cases n with
    | zero => rw [fig1Game.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n => simp [hge1 (n + 1) (by omega)]

theorem fig1Game_not_evWinsMaxGenReach_three : ¬ fig1Game.EvWinsMaxGenReach 3 := by
  rintro ⟨σ, hσ⟩
  let τ := fig1AdamTrap ⟨2, by decide⟩ rfl
  have hge := hσ τ
  rcases fig1Game_play_trap_left σ with htrap | htrap
  · have hsub : fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) ⊆
        {fig1Game.targetSet ⟨0, by decide⟩, fig1Game.targetSet ⟨1, by decide⟩} := by
      intro F hF
      obtain ⟨hFm, ⟨n, hn⟩⟩ := fig1Game.mem_visitedTargets.mp hF
      obtain ⟨i, rfl⟩ := fig1Game.mem_targetFamily.mp hFm
      rw [fig1Game_mem_targetSet] at hn
      have hv : (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 1, 2, 3} : Finset ℕ) := htrap n
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · dsimp only at hn; omega
      · dsimp only at hn; omega
      · dsimp only at hn; omega
    have hle : (fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · have hsub : fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start) ⊆
        {fig1Game.targetSet ⟨4, by decide⟩} := by
      intro F hF
      obtain ⟨hFm, ⟨n, hn⟩⟩ := fig1Game.mem_visitedTargets.mp hF
      obtain ⟨i, rfl⟩ := fig1Game.mem_targetFamily.mp hFm
      rw [fig1Game_mem_targetSet] at hn
      have hv : (fig1Game.play σ τ fig1Game.start n).val ∈ ({0, 6} : Finset ℕ) := htrap n
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      fin_cases i
      · dsimp only at hn; omega
      · dsimp only at hn; omega
      · dsimp only at hn; omega
      · dsimp only at hn; omega
      · rfl
    have hle : (fig1Game.visitedTargets (fig1Game.play σ τ fig1Game.start)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega

theorem fig1Game_not_evWinsGenReach : ¬ fig1Game.EvWinsGenReach := by
  intro hwin
  have h3 : fig1Game.EvWinsMaxGenReach 3 := by
    rw [fig1Game.evWinsGenReach_iff_maxGenReach_card] at hwin
    obtain ⟨σ, hσ⟩ := hwin
    have hcard : 3 ≤ fig1Game.targetFamily.card := by
      have hinj : Function.Injective fig1Game.targetSet := by
        intro i j heq
        have hi : i.val < 5 := i.isLt
        have h : (⟨i.val + 2, by dsimp [fig1Game]; omega⟩ : Fin fig1Game.numVerts) ∈
            fig1Game.targetSet i := (fig1Game_mem_targetSet _ _).mpr rfl
        rw [heq, fig1Game_mem_targetSet] at h
        dsimp only at h
        exact Fin.ext (by omega)
      rw [GenReachGame.targetFamily_eq_image, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
      decide
    exact ⟨σ, fun τ => hcard.trans (hσ τ)⟩
  exact fig1Game_not_evWinsMaxGenReach_three h3

theorem fig1Game_evWinsMaxGenReachPromise_one : fig1Game.EvWinsMaxGenReachPromise 1 := by
  let σ : fig1Game.EveStrategy :=
    { move := fun _ u =>
        match u.val with
        | 0 => ⟨6, by decide⟩
        | 2 => ⟨3, by decide⟩
        | 3 => ⟨2, by decide⟩
        | 4 => ⟨5, by decide⟩
        | 5 => ⟨4, by decide⟩
        | _ => ⟨6, by decide⟩
      valid := fun _ u hu => by fin_cases u <;> simp_all [fig1Game, fig1Adj] }
  refine ⟨{fig1Game.targetSet ⟨4, by decide⟩},
    Finset.singleton_subset_iff.mpr (fig1Game.mem_targetFamily.mpr ⟨⟨4, by decide⟩, rfl⟩),
    by simp, ⟨σ, fun τ F hF => ?_⟩⟩
  rw [Finset.mem_singleton.mp hF]
  refine ⟨1, (fig1Game_mem_targetSet _ _).mpr ?_⟩
  have h1 : fig1Game.play σ τ fig1Game.start 1 = ⟨6, by decide⟩ := rfl
  rw [h1]

theorem fig1Game_not_evWinsMaxGenReachPromise_two : ¬ fig1Game.EvWinsMaxGenReachPromise 2 := by
  rintro ⟨F', hsub, hcard, ⟨σ, hσ⟩⟩
  let τL := fig1AdamTrap ⟨2, by decide⟩ rfl
  let τR := fig1AdamTrap ⟨4, by decide⟩ rfl
  have hL := fig1Game_play_trap_left σ
  have hR := fig1Game_play_trap_right σ
  have hF'_sub : F' ⊆ {fig1Game.targetSet ⟨4, by decide⟩} := by
    intro F hF
    obtain ⟨i, rfl⟩ := fig1Game.mem_targetFamily.mp (hsub hF)
    obtain ⟨nL, hnL⟩ := hσ τL _ hF
    obtain ⟨nR, hnR⟩ := hσ τR _ hF
    rw [fig1Game_mem_targetSet] at hnL hnR
    rcases hL with hL1 | hL2 <;> rcases hR with hR1 | hR2
    · have vL : (fig1Game.play σ τL fig1Game.start nL).val ∈ ({0, 1, 2, 3} : Finset ℕ) := hL1 nL
      have vR : (fig1Game.play σ τR fig1Game.start nR).val ∈ ({0, 1, 4, 5} : Finset ℕ) := hR1 nR
      simp only [Finset.mem_insert, Finset.mem_singleton] at vL vR
      fin_cases i <;> dsimp only at hnL hnR <;> omega
    · have vL : (fig1Game.play σ τL fig1Game.start nL).val ∈ ({0, 1, 2, 3} : Finset ℕ) := hL1 nL
      have vR : (fig1Game.play σ τR fig1Game.start nR).val ∈ ({0, 6} : Finset ℕ) := hR2 nR
      simp only [Finset.mem_insert, Finset.mem_singleton] at vL vR
      fin_cases i <;> dsimp only at hnL hnR <;> omega
    · have vL : (fig1Game.play σ τL fig1Game.start nL).val ∈ ({0, 6} : Finset ℕ) := hL2 nL
      have vR : (fig1Game.play σ τR fig1Game.start nR).val ∈ ({0, 1, 4, 5} : Finset ℕ) := hR1 nR
      simp only [Finset.mem_insert, Finset.mem_singleton] at vL vR
      fin_cases i <;> dsimp only at hnL hnR <;> omega
    · have vL : (fig1Game.play σ τL fig1Game.start nL).val ∈ ({0, 6} : Finset ℕ) := hL2 nL
      have vR : (fig1Game.play σ τR fig1Game.start nR).val ∈ ({0, 6} : Finset ℕ) := hR2 nR
      simp only [Finset.mem_insert, Finset.mem_singleton] at vL vR
      fin_cases i
      · dsimp only at hnL hnR; omega
      · dsimp only at hnL hnR; omega
      · dsimp only at hnL hnR; omega
      · dsimp only at hnL hnR; omega
      · exact Finset.mem_singleton_self _
  have hle : F'.card ≤ 1 := (Finset.card_le_card hF'_sub).trans (by simp)
  omega

theorem fig1AdamGame_evWinsMaxGenReach_one : fig1AdamGame.EvWinsMaxGenReach 1 := by
  refine ⟨fig1AdamGame.defaultEveStrategy, fun τ => ?_⟩
  have hadj0 : fig1AdamGame.adj fig1AdamGame.start
      (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 1) = true := by
    have := fig1AdamGame.play_adj fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 0
    rwa [fig1AdamGame.play_zero] at this
  have h1 : (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 1).val = 1 ∨
      (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 1).val = 6 := by
    have h := (fig1AdamGame_adj_iff _ _).mp hadj0
    have hs : fig1AdamGame.start.val = 0 := rfl
    rw [hs] at h; omega
  rcases h1 with h1 | h1
  · have h1f : fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 1 =
        ⟨1, by decide⟩ := Fin.ext h1
    have hadj1 : fig1AdamGame.adj ⟨1, by decide⟩
        (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 2) = true := by
      have := fig1AdamGame.play_adj fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 1
      rwa [h1f] at this
    have h2 : (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 2).val = 2 ∨
        (fig1AdamGame.play fig1AdamGame.defaultEveStrategy τ fig1AdamGame.start 2).val = 4 := by
      have h := (fig1AdamGame_adj_iff _ _).mp hadj1
      dsimp only at h; omega
    rcases h2 with h2 | h2
    · exact Finset.one_le_card.mpr ⟨fig1AdamGame.targetSet ⟨0, by decide⟩,
        fig1AdamGame.mem_visitedTargets.mpr
          ⟨fig1AdamGame.mem_targetFamily.mpr ⟨⟨0, by decide⟩, rfl⟩,
            ⟨2, (fig1AdamGame_mem_targetSet _ _).mpr h2⟩⟩⟩
    · exact Finset.one_le_card.mpr ⟨fig1AdamGame.targetSet ⟨2, by decide⟩,
        fig1AdamGame.mem_visitedTargets.mpr
          ⟨fig1AdamGame.mem_targetFamily.mpr ⟨⟨2, by decide⟩, rfl⟩,
            ⟨2, (fig1AdamGame_mem_targetSet _ _).mpr h2⟩⟩⟩
  · exact Finset.one_le_card.mpr ⟨fig1AdamGame.targetSet ⟨4, by decide⟩,
      fig1AdamGame.mem_visitedTargets.mpr
        ⟨fig1AdamGame.mem_targetFamily.mpr ⟨⟨4, by decide⟩, rfl⟩,
          ⟨1, (fig1AdamGame_mem_targetSet _ _).mpr h1⟩⟩⟩

theorem fig1AdamGame_not_evWinsMaxGenReachPromise_one :
    ¬ fig1AdamGame.EvWinsMaxGenReachPromise 1 := by
  rintro ⟨F', hsub, hcard, ⟨σ, hσ⟩⟩
  obtain ⟨F, hFF'⟩ := Finset.card_pos.mp (by omega : 0 < F'.card)
  obtain ⟨i, rfl⟩ := fig1AdamGame.mem_targetFamily.mp (hsub hFF')
  let τV : fig1AdamGame.AdamStrategy :=
    { move := fun _ u =>
        match u.val with
        | 0 => ⟨6, by decide⟩
        | 1 => ⟨2, by decide⟩
        | 2 => ⟨3, by decide⟩
        | 3 => ⟨2, by decide⟩
        | 4 => ⟨5, by decide⟩
        | 5 => ⟨4, by decide⟩
        | _ => ⟨6, by decide⟩
      valid := fun _ u _ => by fin_cases u <;> rfl }
  let τU : fig1AdamGame.AdamStrategy :=
    { move := fun _ u =>
        match u.val with
        | 0 => ⟨1, by decide⟩
        | 1 => ⟨2, by decide⟩
        | 2 => ⟨3, by decide⟩
        | 3 => ⟨2, by decide⟩
        | 4 => ⟨5, by decide⟩
        | 5 => ⟨4, by decide⟩
        | _ => ⟨6, by decide⟩
      valid := fun _ u _ => by fin_cases u <;> rfl }
  have hV_stay : ∀ n, (fig1AdamGame.play σ τV fig1AdamGame.start n).val ∈ ({0, 6} : Finset ℕ) := by
    intro n
    induction n with
    | zero => rw [fig1AdamGame.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n ih =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with h | h
      · have hcur : fig1AdamGame.play σ τV fig1AdamGame.start n = ⟨0, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τV fig1AdamGame.start (n + 1) = ⟨6, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; exact Or.inr rfl
      · have hcur : fig1AdamGame.play σ τV fig1AdamGame.start n = ⟨6, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τV fig1AdamGame.start (n + 1) = ⟨6, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; exact Or.inr rfl
  have hU_stay : ∀ n,
      (fig1AdamGame.play σ τU fig1AdamGame.start n).val ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro n
    induction n with
    | zero => rw [fig1AdamGame.play_zero]; exact Finset.mem_insert_self 0 _
    | succ n ih =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with h | h | h | h
      · have hcur : fig1AdamGame.play σ τU fig1AdamGame.start n = ⟨0, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τU fig1AdamGame.start (n + 1) = ⟨1, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; simp
      · have hcur : fig1AdamGame.play σ τU fig1AdamGame.start n = ⟨1, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τU fig1AdamGame.start (n + 1) = ⟨2, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; simp
      · have hcur : fig1AdamGame.play σ τU fig1AdamGame.start n = ⟨2, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τU fig1AdamGame.start (n + 1) = ⟨3, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; simp
      · have hcur : fig1AdamGame.play σ τU fig1AdamGame.start n = ⟨3, by decide⟩ := Fin.ext h
        have hnxt : fig1AdamGame.play σ τU fig1AdamGame.start (n + 1) = ⟨2, by decide⟩ := by
          rw [fig1AdamGame.play_succ, hcur]; rfl
        rw [hnxt]; simp
  obtain ⟨nV, hnV⟩ := hσ τV _ hFF'
  obtain ⟨nU, hnU⟩ := hσ τU _ hFF'
  rw [fig1AdamGame_mem_targetSet] at hnV hnU
  have vV := hV_stay nV
  have vU := hU_stay nU
  simp only [Finset.mem_insert, Finset.mem_singleton] at vV vU
  fin_cases i <;> dsimp only at hnV hnU <;> omega

end Papers.arxiv_2509_14091
