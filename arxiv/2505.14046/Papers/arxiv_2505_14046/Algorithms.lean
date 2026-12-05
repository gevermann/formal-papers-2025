module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Algorithms.WordRAM.Kruskal
public import Papers.arxiv_2505_14046.Defs
public import Papers.arxiv_2505_14046.TreeWalk

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency, Spanning Tree, Tree-Walk, and Temporal Exploration Algorithms

This module formalizes the algorithms and time-complexity bounds in Section 3
(`sec:main_results`) of Duncan Adamson, *"Exploring Temporal Graphs with Frequent and Regular
Edges"* (`arXiv:2505.14046`):

- **Algorithm 1 (`alg:calculating_frequency`) & Lemma `lem:getting_frequency`**:
  `computeEdgeFrequencyM` computes the exact frequency `f_e` of an edge `e ∈ U(G)` in `T` steps
  (`O(T)` time) in `Cslib.Algorithms.Lean.TimeM`.
- **Corollary `col:finding_the_total_frequency`**: `computeAllFrequenciesM` computes the
  frequency array over `E = E(U(G))` in `|E| * T` steps (`O(|E| · T)` time).
- **Lemma `lem:computing_spanning_tree` (Kruskal 1956)**: `computing_spanning_tree_isMST` and
  `computing_spanning_tree_wordram`, backed directly by
  `Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST` and the Word-RAM implementation
  `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_graphEdges_spec`, establishing an
  `O(|E| log |V|)` step bound.
- **Lemma `lem:explorling_trees` (`O(n)` constructive DFS)**: `treeExploreWalkM` computes an
  exploring walk on a finite tree of length at most `2 * n - 3` in at most `4 * (n - 1)` steps
  (`O(n)` time).
- **Algorithm 2 (`alg:exploring_frequent`)**: `liftWalkFromM` greedily lifts a static walk in
  `U(G)` to a strict-time temporal walk of length at most `∑ f_{e_i}` in at most `T` steps
  (`O(T)` time), with directed counterpart `liftDirWalkFromM`.
-/

public section

namespace Papers.arxiv_2505_14046

open Cslib.Algorithms.Lean

/-! ### Algorithm 1 (`alg:calculating_frequency`) and Lemma `lem:getting_frequency` -/

/-- Recursive prefix scan implementing the `for`-loop of Algorithm 1 (`alg:calculating_frequency`)
over timesteps `0, 1, ..., k - 1`, returning `(ℓ, C)` where `ℓ` is the longest inactive run in
`[0, k)` and `C` is the length of the trailing inactive suffix, charging `1` tick per timestep. -/
def computeScheduleFrequencyAux {T : ℕ} (P : Fin T → Bool) :
    (k : ℕ) → k ≤ T → TimeM ℕ (ℕ × ℕ)
  | 0, _ => pure (0, 0)
  | k + 1, hk => do
    let (ℓ, c) ← computeScheduleFrequencyAux P k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    if P ⟨k, hk⟩ then
      pure (ℓ, 0)
    else
      let c' := c + 1
      pure (max ℓ c', c')

/-- Algorithm 1 (`alg:calculating_frequency`): computes the frequency `ℓ + 1` of a Boolean
schedule `P : Fin T → Bool` in `T` ticks (`O(T)` time). -/
def computeScheduleFrequencyM {T : ℕ} (P : Fin T → Bool) : TimeM ℕ ℕ := do
  let (ℓ, _) ← computeScheduleFrequencyAux P T (le_refl T)
  pure (ℓ + 1)

/-- Time complexity of `computeScheduleFrequencyAux`: exact `k` ticks. -/
theorem computeScheduleFrequencyAux_time {T : ℕ} (P : Fin T → Bool) (k : ℕ) (hk : k ≤ T) :
    (computeScheduleFrequencyAux P k hk).time = k := by
  induction k with
  | zero => simp [computeScheduleFrequencyAux]
  | succ k ih =>
    simp only [computeScheduleFrequencyAux, TimeM.time_bind, TimeM.time_tick, ih]
    split_ifs <;> simp

/-- Time complexity of Algorithm 1: exact `T` ticks (`O(T)`). -/
theorem computeScheduleFrequencyM_time {T : ℕ} (P : Fin T → Bool) :
    (computeScheduleFrequencyM P).time = T := by
  simp [computeScheduleFrequencyM, computeScheduleFrequencyAux_time]

/-- Loop invariant for Algorithm 1 (`computeScheduleFrequencyAux`): after `k` timesteps, `c` is
the exact length of the trailing inactive suffix and `ℓ` is the exact length of the longest
inactive run inside `[0, k)`. -/
private theorem computeScheduleFrequencyAux_inv {T : ℕ} (P : Fin T → Bool) (k : ℕ) (hk : k ≤ T) :
    let res := (computeScheduleFrequencyAux P k hk).ret
    let ℓ := res.1
    let c := res.2
    c ≤ k ∧
    c ≤ ℓ ∧
    (∀ j : ℕ, (hj : j < k) → k - c ≤ j → P ⟨j, lt_of_lt_of_le hj hk⟩ = false) ∧
    (∀ hc : c < k, P ⟨k - c - 1, by omega⟩ = true) ∧
    (∀ t : ℕ, t + (ℓ + 1) ≤ k →
      ∃ j : ℕ, ∃ hj : j < k, t ≤ j ∧ j < t + (ℓ + 1) ∧ P ⟨j, lt_of_lt_of_le hj hk⟩ = true) ∧
    (∃ t : ℕ, t + ℓ ≤ k ∧
      ∀ j : ℕ, (hj : j < k) → t ≤ j → j < t + ℓ → P ⟨j, lt_of_lt_of_le hj hk⟩ = false) := by
  induction k with
  | zero =>
    refine ⟨le_refl 0, le_refl 0, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun h => absurd h (Nat.not_lt_zero _), fun _ ht => absurd ht (by omega),
      ⟨0, le_refl 0, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    dsimp only at hprev ⊢
    rcases hprev with ⟨hc_le, hc_ℓ, htail, hbefore, hcov, ⟨t₀, ht₀_le, hrun₀⟩⟩
    set res := (computeScheduleFrequencyAux P k (Nat.le_of_succ_le hk)).ret
    set ℓ := res.1
    set c := res.2
    have hstep : (computeScheduleFrequencyAux P (k + 1) hk).ret =
        if P ⟨k, hk⟩ then (ℓ, 0) else (max ℓ (c + 1), c + 1) := by
      simp only [computeScheduleFrequencyAux, TimeM.ret_bind]
      split_ifs <;> rfl
    simp only [hstep]
    by_cases hPk : P ⟨k, hk⟩ = true
    · simp only [hPk, ↓reduceIte]
      refine ⟨Nat.zero_le _, Nat.zero_le _, fun j hj hge => by omega,
        fun _ => by simpa [Nat.sub_zero] using hPk, ?_, ?_⟩
      · intro t ht
        by_cases htk : t + (ℓ + 1) ≤ k
        · obtain ⟨j, hj, htj, hjt, hPj⟩ := hcov t htk
          exact ⟨j, Nat.lt_succ_of_lt hj, htj, hjt, hPj⟩
        · exact ⟨k, Nat.lt_succ_self k, by omega, by omega, hPk⟩
      · exact ⟨t₀, by omega, fun j hj htj hjt =>
          hrun₀ j (by omega) htj hjt⟩
    · have hPk_f : P ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hPk
      simp only [hPk_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, le_max_right ℓ (c + 1), ?_, ?_, ?_, ?_⟩
      · intro j hj hge
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjk
        · exact hPk_f
        · exact htail j hjk (by omega)
      · intro hlt
        have hlt' : c < k := by omega
        have heq : k + 1 - (c + 1) - 1 = k - c - 1 := by omega
        simpa only [heq] using hbefore hlt'
      · intro t ht
        by_cases htk : t + (max ℓ (c + 1) + 1) ≤ k
        · obtain ⟨j, hj, htj, hjt, hPj⟩ := hcov t (by omega)
          exact ⟨j, Nat.lt_succ_of_lt hj, htj, by omega, hPj⟩
        · have hle_c : c < k := by
            by_contra hck
            have : c = k := by omega
            have : c + 1 ≤ max ℓ (c + 1) := le_max_right _ _
            omega
          refine ⟨k - c - 1, by omega, ?_, ?_, hbefore hle_c⟩
          · have : c + 1 ≤ max ℓ (c + 1) := le_max_right _ _
            omega
          · omega
      · by_cases hmax : ℓ ≤ c + 1
        · rw [max_eq_right hmax]
          refine ⟨k - c, by omega, fun j hj htj hjt => ?_⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hjk
          · exact hPk_f
          · exact htail j hjk (by omega)
        · rw [max_eq_left (by omega)]
          exact ⟨t₀, by omega, fun j hj htj hjt => hrun₀ j (by omega) htj hjt⟩

/-- Correctness of Algorithm 1: for any Boolean schedule `P : Fin T → Bool` that is true at least
once, `(computeScheduleFrequencyM P).ret = scheduleFrequency (fun i => P i = true)`. -/
theorem computeScheduleFrequencyM_ret {T : ℕ} (P : Fin T → Bool) (hne : ∃ i : Fin T, P i = true) :
    (computeScheduleFrequencyM P).ret = scheduleFrequency (fun i => P i = true) := by
  have hinv := computeScheduleFrequencyAux_inv P T (le_refl T)
  dsimp only at hinv
  rcases hinv with ⟨_, _, _, _, hcov, ⟨t₀, ht₀_le, hrun₀⟩⟩
  set ℓ := (computeScheduleFrequencyAux P T (le_refl T)).ret.1
  have hret : (computeScheduleFrequencyM P).ret = ℓ + 1 := by
    simp [computeScheduleFrequencyM, ℓ]
  rw [hret]
  have hfreq : IsScheduleFrequent (fun i => P i = true) (ℓ + 1) := by
    refine ⟨Nat.succ_pos _, fun t ht => ?_⟩
    obtain ⟨j, hj, htj, hjt, hPj⟩ := hcov t ht
    exact ⟨⟨j, hj⟩, htj, hjt, hPj⟩
  have hrun : HasInactiveRun (fun i => P i = true) ℓ := by
    refine ⟨t₀, ht₀_le, fun i hti hit hPi => ?_⟩
    have hf := hrun₀ i.val i.isLt hti hit
    rw [hPi] at hf
    exact Bool.noConfusion hf
  have hle := scheduleFrequency_le_of_isScheduleFrequent hne hfreq
  have hge := add_one_le_scheduleFrequency_of_hasInactiveRun hne hrun
  omega

/-- Algorithm 1 (`alg:calculating_frequency`) specialized to an undirected edge `e` in `G`. -/
def computeEdgeFrequencyM {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (e : Sym2 V) : TimeM ℕ ℕ :=
  computeScheduleFrequencyM (fun t : Fin G.lifetime => decide (e ∈ (G.snapshot t).edgeSet))

/-- **Lemma `lem:getting_frequency`** (correctness): for `e ∈ U(G)`, Algorithm 1 returns the exact
frequency `G.edgeFrequency e`. -/
theorem computeEdgeFrequencyM_ret {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] {e : Sym2 V} (he : e ∈ G.underlyingGraph.edgeSet) :
    (computeEdgeFrequencyM G e).ret = G.edgeFrequency e := by
  unfold computeEdgeFrequencyM
  rw [G.edgeFrequency_eq_scheduleFrequency e]
  have hne : ∃ t : Fin G.lifetime, decide (e ∈ (G.snapshot t).edgeSet) = true := by
    obtain ⟨t, ht⟩ := (G.mem_underlyingGraph_edgeSet_iff e).mp he
    exact ⟨t, decide_eq_true ht⟩
  rw [computeScheduleFrequencyM_ret _ hne]
  congr 1
  funext t
  exact decide_eq_true_eq

/-- **Lemma `lem:getting_frequency`** (complexity): Algorithm 1 runs in exactly `T` (`O(T)`)
steps. -/
theorem computeEdgeFrequencyM_time {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (e : Sym2 V) :
    (computeEdgeFrequencyM G e).time = G.lifetime :=
  computeScheduleFrequencyM_time _

/-- Algorithm 1 specialized to a directed arc `(u, v)` in `DirTemporalGraph V`. -/
def computeArcFrequencyM {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (u v : V) : TimeM ℕ ℕ :=
  computeScheduleFrequencyM (fun t : Fin G.lifetime => decide ((G.snapshot t).Adj u v))

/-- Correctness of Algorithm 1 for directed arcs. -/
theorem computeArcFrequencyM_ret {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] {u v : V} (huv : G.underlyingGraph.Adj u v) :
    (computeArcFrequencyM G u v).ret = G.arcFrequency u v := by
  unfold computeArcFrequencyM
  rw [G.arcFrequency_eq_scheduleFrequency u v]
  have hne : ∃ t : Fin G.lifetime, decide ((G.snapshot t).Adj u v) = true := by
    obtain ⟨t, ht⟩ := (G.underlyingGraph_adj_iff u v).mp huv
    exact ⟨t, decide_eq_true ht⟩
  rw [computeScheduleFrequencyM_ret _ hne]
  congr 1
  funext t
  exact decide_eq_true_eq

/-- Time complexity of Algorithm 1 for directed arcs: exact `T` steps. -/
theorem computeArcFrequencyM_time {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (u v : V) :
    (computeArcFrequencyM G u v).time = G.lifetime :=
  computeScheduleFrequencyM_time _

/-! ### Corollary `col:finding_the_total_frequency` -/

/-- Computes the frequency table `[(e, f_e)]` for a list of edges by running Algorithm 1 on each
edge (written directly in `TimeM` to stay universe-polymorphic in `V`). -/
def computeAllFrequenciesM {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] : List (Sym2 V) → TimeM ℕ (List (Sym2 V × ℕ))
  | [] => ⟨[], 0⟩
  | e :: es =>
    let f := computeEdgeFrequencyM G e
    let rest := computeAllFrequenciesM G es
    ⟨(e, f.ret) :: rest.ret, f.time + rest.time⟩

/-- **Corollary `col:finding_the_total_frequency`** (correctness): the computed array equals
`edges.map (fun e => (e, G.edgeFrequency e))` whenever every edge belongs to `U(G)`. -/
theorem computeAllFrequenciesM_ret {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (edges : List (Sym2 V))
    (hsub : ∀ e ∈ edges, e ∈ G.underlyingGraph.edgeSet) :
    (computeAllFrequenciesM G edges).ret = edges.map (fun e => (e, G.edgeFrequency e)) := by
  induction edges with
  | nil => simp [computeAllFrequenciesM]
  | cons e es ih =>
    simp only [computeAllFrequenciesM, List.map_cons]
    rw [computeEdgeFrequencyM_ret G (hsub e (List.mem_cons_self ..)),
      ih (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))]

/-- **Corollary `col:finding_the_total_frequency`** (complexity): computing all edge frequencies
takes exactly `edges.length * T` steps (`O(|E| · T)` time). -/
theorem computeAllFrequenciesM_time {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (edges : List (Sym2 V)) :
    (computeAllFrequenciesM G edges).time = edges.length * G.lifetime := by
  induction edges with
  | nil => simp [computeAllFrequenciesM]
  | cons e es ih =>
    simp only [computeAllFrequenciesM, computeEdgeFrequencyM_time, ih, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Specialization of Corollary `col:finding_the_total_frequency` to the full edge set
`E = U(G).edgeFinset`. -/
theorem finding_the_total_frequency {V : Type*} [Fintype V]
    (G : TemporalGraph V) [∀ t, DecidableRel (G.snapshot t).Adj]
    [DecidableRel G.underlyingGraph.Adj] :
    ∃ edges : List (Sym2 V),
      edges.Nodup ∧
      (∀ e, e ∈ edges ↔ e ∈ G.underlyingGraph.edgeSet) ∧
      (computeAllFrequenciesM G edges).ret = edges.map (fun e => (e, G.edgeFrequency e)) ∧
      (computeAllFrequenciesM G edges).time =
        G.underlyingGraph.edgeFinset.card * G.lifetime := by
  classical
  let edges := G.underlyingGraph.edgeFinset.toList
  refine ⟨edges, Finset.nodup_toList _, fun e => ?_, ?_, ?_⟩
  · simp [edges, SimpleGraph.mem_edgeFinset]
  · exact computeAllFrequenciesM_ret G edges (fun e he => by
      simpa [edges, SimpleGraph.mem_edgeFinset] using he)
  · rw [computeAllFrequenciesM_time, Finset.length_toList]

/-! ### Lemma `lem:computing_spanning_tree` (Kruskal 1956) via `CslibFrontier` -/

/-- **Lemma `lem:computing_spanning_tree` (pure MST correctness, Kruskal 1956)**:
`Cslib.Algorithms.Lean.Kruskal.kruskalGraph G wt` constructs a minimum-weight spanning tree of
any connected weighted `SimpleGraph (Fin n)`. -/
theorem computing_spanning_tree_isMST {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (wt : Sym2 (Fin n) → ℕ) :
    G.IsMST wt (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G wt)) :=
  Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn wt

/-- Helper: on a connected simple graph on `Fin n`, `n - 1 ≤ |E| ≤ n * n`. -/
theorem card_edgeFinset_bounds_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    n - 1 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ n * n := by
  classical
  constructor
  · obtain ⟨T, hTmst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (0 : ℕ))
    have hTle : T.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hTmst.1.1 he
    have hTcard : T.edgeFinset.card + 1 = n := by
      have hnc := hTmst.1.2.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset] at hnc
      exact hnc
    have hle := Finset.card_le_card hTle
    omega
  · have hle_univ : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
    have hsym2 : Fintype.card (Sym2 (Fin n)) ≤ n * n := by
      rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 : (k + 1 + 1) * (k + 1) ≤ 2 * ((k + 1) * (k + 1)) := by nlinarith
        omega
    exact le_trans hle_univ hsym2

/-- **Lemma `lem:computing_spanning_tree` (Word-RAM `O(|E| log |V|)` bound, Kruskal 1956)**:
on any connected weighted graph `G : SimpleGraph (Fin n)` (`2 ≤ n`) at word width `w` fitting the
input, `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram` outputs the encoded minimum spanning tree
`kruskalGraph G wt` within `120 * |E| * Nat.clog 2 n + 83 * |E| + 34` (`O(|E| log |V|)`)
Word-RAM instructions. -/
theorem computing_spanning_tree_wordram {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ n) (wt : Sym2 (Fin n) → ℕ)
    (hfit : Cslib.WordRAM.Fits w (9 * G.edgeFinset.card + 2 * n + 4)) :
    ∃ steps : ℕ,
      Cslib.WordRAM.ExecutesList w Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram
        (.init (Cslib.Algorithms.WordRAM.Kruskal.encode
          (Cslib.Algorithms.Lean.Kruskal.graphEdges G wt)))
        (Cslib.Algorithms.WordRAM.Kruskal.encodeEdges
          (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G wt))
        steps ∧
      steps ≤ 120 * G.edgeFinset.card * Nat.clog 2 n + 83 * G.edgeFinset.card + 34 ∧
      G.IsMST wt (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G wt)) := by
  obtain ⟨steps, hex, hsteps, hmst⟩ :=
    Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_graphEdges_spec G wt hfit
  obtain ⟨hE_lo, hE_hi⟩ := card_edgeFinset_bounds_of_connected hconn
  have hclog_le : Nat.clog 2 G.edgeFinset.card ≤ 2 * Nat.clog 2 n := by
    have h1 : Nat.clog 2 G.edgeFinset.card ≤ Nat.clog 2 (n * n) := Nat.clog_mono_right 2 hE_hi
    have h2 : Nat.clog 2 (n * n) ≤ Nat.clog 2 (2 ^ (2 * Nat.clog 2 n)) := by
      apply Nat.clog_mono_right 2
      have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      calc n * n ≤ 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n := Nat.mul_le_mul hpow hpow
        _ = 2 ^ (Nat.clog 2 n + Nat.clog 2 n) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * Nat.clog 2 n) := by rw [Nat.two_mul]
    rw [Nat.clog_pow _ _ (by decide)] at h2
    exact le_trans h1 h2
  have hlog_le : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have hn_le_2E : n ≤ 2 * G.edgeFinset.card := by omega
  refine ⟨steps, hex, ?_, hmst hconn⟩
  calc steps
      ≤ 52 * G.edgeFinset.card * Nat.clog 2 G.edgeFinset.card +
          16 * G.edgeFinset.card * Nat.log 2 n + 69 * G.edgeFinset.card + 7 * n + 34 := hsteps
    _ ≤ 52 * G.edgeFinset.card * (2 * Nat.clog 2 n) +
          16 * G.edgeFinset.card * Nat.clog 2 n + 69 * G.edgeFinset.card +
          7 * (2 * G.edgeFinset.card) + 34 := by
        gcongr
    _ = 120 * G.edgeFinset.card * Nat.clog 2 n + 83 * G.edgeFinset.card + 34 := by ring

/-! ### Constructive `O(n)` Tree-Exploration DFS (Lemma `lem:explorling_trees`) -/

/-- Recursive DFS Euler tour on a rooted tree given by a children function `children : V → List V`,
charging `1` tick per downward edge traversal and `1` tick per upward return edge. -/
def dfsTourAux {V : Type*} (children : V → List V) : ℕ → V → TimeM ℕ (List (V × V))
  | 0, _ => ⟨[], 0⟩
  | fuel + 1, u =>
    (children u).foldr
      (fun c acc =>
        let sub := dfsTourAux children fuel c
        ⟨(u, c) :: (sub.ret ++ (c, u) :: acc.ret), 1 + sub.time + 1 + acc.time⟩)
      ⟨[], 0⟩

/-- Dropping the final step of a list in `TimeM`, charging `1` tick per element scanned. -/
def dropLastM {α : Type*} : List α → TimeM ℕ (List α)
  | [] => ⟨[], 0⟩
  | [_] => ⟨[], 1⟩
  | a :: b :: xs =>
    let rest := dropLastM (b :: xs)
    ⟨a :: rest.ret, 1 + rest.time⟩

/-- `dropLastM` returns `xs.dropLast` and costs `xs.length` ticks. -/
theorem dropLastM_spec {α : Type*} (xs : List α) :
    (dropLastM xs).ret = xs.dropLast ∧ (dropLastM xs).time = xs.length := by
  induction xs with
  | nil => simp [dropLastM]
  | cons a tl ih =>
    cases tl with
    | nil => simp [dropLastM]
    | cons b ys =>
      simp only [dropLastM, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b ys), List.length_cons]
      have h1 := ih.1
      have h2 := ih.2
      simp only [List.length_cons] at h2
      exact ⟨congrArg (a :: ·) h1, by omega⟩

/-- Exact correspondence between `.time` and `.ret.length` in `dfsTourAux`. -/
theorem dfsTourAux_time_eq_length {V : Type*} (children : V → List V) (fuel : ℕ) (u : V) :
    (dfsTourAux children fuel u).time = (dfsTourAux children fuel u).ret.length := by
  induction fuel generalizing u with
  | zero => rfl
  | succ fuel ih =>
    have hfold : ∀ cs : List V,
        (cs.foldr
          (fun c acc =>
            let sub := dfsTourAux children fuel c
            ⟨(u, c) :: (sub.ret ++ (c, u) :: acc.ret), 1 + sub.time + 1 + acc.time⟩)
          (⟨[], 0⟩ : TimeM ℕ (List (V × V)))).time =
        (cs.foldr
          (fun c acc =>
            let sub := dfsTourAux children fuel c
            ⟨(u, c) :: (sub.ret ++ (c, u) :: acc.ret), 1 + sub.time + 1 + acc.time⟩)
          (⟨[], 0⟩ : TimeM ℕ (List (V × V)))).ret.length := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ihcs =>
        simp only [List.foldr_cons, List.length_cons, List.length_append]
        rw [ih c, ihcs]
        dsimp only
        omega
    exact hfold (children u)

/-- Converts a `SimpleGraph.Walk` to its list of directed vertex pairs `(u, v)`. -/
@[expose] def walkToPairs {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := x) _ q => (u, x) :: walkToPairs q

/-- Length of `walkToPairs` equals `p.length`. -/
@[simp]
theorem length_walkToPairs {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkToPairs p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [walkToPairs, ih]

/-- Every pair `(a, b)` in `walkToPairs p` is an edge of `G`. -/
theorem adj_of_mem_walkToPairs {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {a b : V}, (a, b) ∈ walkToPairs p → G.Adj a b
  | _, _, .nil, _, _, h => by simp [walkToPairs] at h
  | _, _, .cons hadj q, _, _, h => by
    simp only [walkToPairs, List.mem_cons] at h
    rcases h with hEq | hmem
    · cases hEq; exact hadj
    · exact adj_of_mem_walkToPairs q hmem

/-- Pairs in `walkToPairs p` correspond bijectively to `p.darts`. -/
theorem walkToPairs_eq_darts_map {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), walkToPairs p = p.darts.map (fun d => (d.fst, d.snd))
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [walkToPairs, walkToPairs_eq_darts_map q]

/-- Subtree of `u` in a tree `T` rooted at `r`: all vertices `x` whose unique path from `r`
passes through `u` (equivalently `T.dist r u + T.dist u x = T.dist r x`). -/
private noncomputable def treeSubtree {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun x => T.dist r u + T.dist u x = T.dist r x)

/-- Children list of `u` in a tree `T` rooted at `r`: neighbors `c` of `u` with
`T.dist r c = T.dist r u + 1`. -/
noncomputable def treeChildren {V : Type*} [Fintype V] (T : SimpleGraph V) (r u : V) : List V := by
  classical
  exact (T.neighborFinset u |>.filter (fun c => T.dist r c = T.dist r u + 1)).toList

/-- Unique shortest path in a tree `T` has length equal to `T.dist`. -/
private theorem isTree_path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {a b : V} (p : T.Walk a b) (hp : p.IsPath) : p.length = T.dist a b := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a b
  have hsub : Subsingleton (T.Path a b) := hT.isAcyclic.subsingleton_path a b
  have huniq : (⟨p, hp⟩ : T.Path a b) = ⟨q.bypass, q.bypass_isPath⟩ := Subsingleton.elim _ _
  have hpeq : p = q.bypass := congrArg Subtype.val huniq
  have hle1 : T.dist a b ≤ p.length := T.dist_le p
  have hle2 : p.length ≤ q.length := hpeq ▸ SimpleGraph.Walk.length_bypass_le_length q
  omega

/-- Membership in `treeSubtree T r u` is equivalent to `u` lying on the unique path from `r` to
`x`. -/
private theorem mem_treeSubtree_iff_mem_path {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u x : V) {p : T.Walk r x} (hp : p.IsPath) :
    x ∈ treeSubtree T r u ↔ u ∈ p.support := by
  classical
  unfold treeSubtree
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hdist
    obtain ⟨p₁, hp₁⟩ := (hT.connected r u).exists_isPath
    obtain ⟨p₂, hp₂⟩ := (hT.connected u x).exists_isPath
    have hlen1 : p₁.length = T.dist r u := isTree_path_length_eq_dist hT p₁ hp₁
    have hlen2 : p₂.length = T.dist u x := isTree_path_length_eq_dist hT p₂ hp₂
    -- `p₁.append p₂` is itself a path: any shared vertex between `p₁.support` and `p₂.support.tail`
    -- would yield a strictly shorter walk from `r` to `x`, contradicting `T.dist_le`.
    have hdisj : ∀ y ∈ p₁.support, y ∉ p₂.support.tail := by
      intro y hy₁ hy₂
      have hy₂_full : y ∈ p₂.support := List.mem_of_mem_tail hy₂
      have hy_ne_u : y ≠ u := by
        intro hyu
        have hnd := hp₂.support_nodup
        rw [show p₂.support = u :: p₂.support.tail from by cases p₂ <;> rfl,
          List.nodup_cons] at hnd
        exact hnd.1 (hyu ▸ hy₂)
      let q₁ := p₁.takeUntil y hy₁
      let q₂ := p₂.dropUntil y hy₂_full
      have hq₁_le : q₁.length ≤ p₁.length := by
        have h : q₁.length + (p₁.dropUntil y hy₁).length = p₁.length := by
          simpa only [q₁, SimpleGraph.Walk.length_append] using
            congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p₁ hy₁)
        omega
      have hq₂_lt : q₂.length < p₂.length := by
        have h : (p₂.takeUntil y hy₂_full).length + q₂.length = p₂.length := by
          simpa only [q₂, SimpleGraph.Walk.length_append] using
            congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p₂ hy₂_full)
        have htake_ne0 : (p₂.takeUntil y hy₂_full).length ≠ 0 := fun h0 =>
          hy_ne_u (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
        omega
      have hshort : T.dist r x ≤ (q₁.append q₂).length := T.dist_le (q₁.append q₂)
      rw [SimpleGraph.Walk.length_append] at hshort
      omega
    have hpath_cat : (p₁.append p₂).IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_append, List.nodup_append]
      exact ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun a ha b hb hEq => hdisj a ha (hEq ▸ hb)⟩
    have hsub : Subsingleton (T.Path r x) := hT.isAcyclic.subsingleton_path r x
    have hpeq : p₁.append p₂ = p :=
      congrArg Subtype.val (Subsingleton.elim (⟨p₁.append p₂, hpath_cat⟩ : T.Path r x) ⟨p, hp⟩)
    rw [← hpeq]
    exact SimpleGraph.Walk.support_subset_support_append_left p₁ p₂ p₁.end_mem_support
  · intro hu
    let p₁ := p.takeUntil u hu
    let p₂ := p.dropUntil u hu
    have hsplit : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hu
    have hp₁ : p₁.IsPath := hp.takeUntil hu
    have hp₂ : p₂.IsPath := hp.dropUntil hu
    rw [← isTree_path_length_eq_dist hT p₁ hp₁, ← isTree_path_length_eq_dist hT p₂ hp₂,
      ← isTree_path_length_eq_dist hT p hp, ← SimpleGraph.Walk.length_append, hsplit]

/-- In a tree `T` rooted at `r`, `treeSubtree T r u` partitions into `{u}` and the pairwise
disjoint subtrees `treeSubtree T r c` for `c ∈ treeChildren T r u`. -/
private theorem treeSubtree_partition {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u : V) :
    (treeChildren T r u).Nodup ∧
    (∀ c ∈ treeChildren T r u, T.Adj u c ∧
      treeSubtree T r c ⊆ treeSubtree T r u ∧ u ∉ treeSubtree T r c) ∧
    (∀ c₁ ∈ treeChildren T r u, ∀ c₂ ∈ treeChildren T r u, c₁ ≠ c₂ →
      Disjoint (treeSubtree T r c₁) (treeSubtree T r c₂)) ∧
    (∀ x ∈ treeSubtree T r u, x = u ∨ ∃ c ∈ treeChildren T r u, x ∈ treeSubtree T r c) := by
  classical
  have hmem_ch : ∀ c, c ∈ treeChildren T r u ↔ T.Adj u c ∧ T.dist r c = T.dist r u + 1 := by
    intro c
    unfold treeChildren
    simp [SimpleGraph.mem_neighborFinset]
  refine ⟨by unfold treeChildren; exact Finset.nodup_toList _, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨hadj, hdc⟩ := (hmem_ch c).mp hc
    refine ⟨hadj, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, hp⟩ := (hT.connected r x).exists_isPath
      have hc_mem : c ∈ p.support := (mem_treeSubtree_iff_mem_path hT r c x hp).mp hx
      have hu_mem_take : u ∈ (p.takeUntil c hc_mem).support := by
        by_contra hnu
        have hcat : ((p.takeUntil c hc_mem).concat hadj.symm).IsPath :=
          (hp.takeUntil hc_mem).concat hnu hadj.symm
        have hlen := isTree_path_length_eq_dist hT _ hcat
        rw [SimpleGraph.Walk.length_concat,
          isTree_path_length_eq_dist hT _ (hp.takeUntil hc_mem)] at hlen
        omega
      exact (mem_treeSubtree_iff_mem_path hT r u x hp).mpr
        (SimpleGraph.Walk.support_takeUntil_subset_support p hc_mem hu_mem_take)
    · intro hu_in
      unfold treeSubtree at hu_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
      omega
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, hd₁⟩ := (hmem_ch c₁).mp hc₁
    obtain ⟨_, hd₂⟩ := (hmem_ch c₂).mp hc₂
    obtain ⟨p, hp⟩ := (hT.connected r x).exists_isPath
    have hm₁ : c₁ ∈ p.support := (mem_treeSubtree_iff_mem_path hT r c₁ x hp).mp hx₁
    have hm₂ : c₂ ∈ p.support := (mem_treeSubtree_iff_mem_path hT r c₂ x hp).mp hx₂
    have hidx₁ : (p.takeUntil c₁ hm₁).length = T.dist r u + 1 := by
      rw [isTree_path_length_eq_dist hT _ (hp.takeUntil hm₁), hd₁]
    have hidx₂ : (p.takeUntil c₂ hm₂).length = T.dist r u + 1 := by
      rw [isTree_path_length_eq_dist hT _ (hp.takeUntil hm₂), hd₂]
    have hv₁ : p.getVert (T.dist r u + 1) = c₁ := by
      have h1 := SimpleGraph.Walk.getVert_append (p.takeUntil c₁ hm₁) (p.dropUntil c₁ hm₁)
        (T.dist r u + 1)
      rw [SimpleGraph.Walk.take_spec p hm₁, hidx₁, ite_eq_right_iff.mpr (by omega),
        Nat.sub_self, SimpleGraph.Walk.getVert_zero] at h1
      exact h1
    have hv₂ : p.getVert (T.dist r u + 1) = c₂ := by
      have h2 := SimpleGraph.Walk.getVert_append (p.takeUntil c₂ hm₂) (p.dropUntil c₂ hm₂)
        (T.dist r u + 1)
      rw [SimpleGraph.Walk.take_spec p hm₂, hidx₂, ite_eq_right_iff.mpr (by omega),
        Nat.sub_self, SimpleGraph.Walk.getVert_zero] at h2
      exact h2
    exact hne (hv₁.symm.trans hv₂)
  · intro x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      obtain ⟨p, hp⟩ := (hT.connected r x).exists_isPath
      have hu_mem : u ∈ p.support := (mem_treeSubtree_iff_mem_path hT r u x hp).mp hx
      let q := p.dropUntil u hu_mem
      cases hq : q with
      | nil => exact absurd rfl hxu
      | @cons _ c _ hadj q' =>
        have hc_in_p : c ∈ p.support := by
          rw [← SimpleGraph.Walk.take_spec p hu_mem, SimpleGraph.Walk.support_append,
            List.mem_append]
          right
          change c ∈ q.support.tail
          rw [hq, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact q'.start_mem_support
        have htake_c : (p.takeUntil u hu_mem).concat hadj = p.takeUntil c hc_in_p := by
          have hcat : ((p.takeUntil u hu_mem).concat hadj).IsPath := by
            refine (hp.takeUntil hu_mem).concat ?_ hadj
            intro hc_in_take
            have hnd := hp.support_nodup
            rw [← SimpleGraph.Walk.take_spec p hu_mem, SimpleGraph.Walk.support_append] at hnd
            have hc_tail : c ∈ q.support.tail := by
              rw [hq, SimpleGraph.Walk.support_cons, List.tail_cons]
              exact q'.start_mem_support
            exact (List.nodup_append.mp hnd).2.2 c hc_in_take c hc_tail rfl
          have hsub : Subsingleton (T.Path r c) := hT.isAcyclic.subsingleton_path r c
          exact congrArg Subtype.val
            (Subsingleton.elim (⟨_, hcat⟩ : T.Path r c) ⟨_, hp.takeUntil hc_in_p⟩)
        have hdc : T.dist r c = T.dist r u + 1 := by
          rw [← isTree_path_length_eq_dist hT _ (hp.takeUntil hc_in_p), ← htake_c,
            SimpleGraph.Walk.length_concat,
            isTree_path_length_eq_dist hT _ (hp.takeUntil hu_mem)]
        exact ⟨c, (hmem_ch c).mpr ⟨hadj, hdc⟩,
          (mem_treeSubtree_iff_mem_path hT r c x hp).mpr hc_in_p⟩

/-- Validity predicate for a list of directed edges forming a walk in `G` from `start` to `stop`. -/
@[expose] def IsEdgeListWalk {V : Type*} (G : SimpleGraph V) (start stop : V) : List (V × V) → Prop
  | [] => start = stop
  | (a, b) :: rest => a = start ∧ G.Adj a b ∧ IsEdgeListWalk G b stop rest

private theorem isEdgeListWalk_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    {xs ys : List (V × V)} (hx : IsEdgeListWalk G u v xs) (hy : IsEdgeListWalk G v w ys) :
    IsEdgeListWalk G u w (xs ++ ys) := by
  induction xs generalizing u with
  | nil => exact hx ▸ hy
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hx with ⟨rfl, hadj, hrest⟩
    exact ⟨rfl, hadj, ih hrest⟩

private theorem isEdgeListWalk_dropLast {V : Type*} {G : SimpleGraph V} {u v : V}
    {xs : List (V × V)} (hx : IsEdgeListWalk G u v xs) :
    ∃ w : V, IsEdgeListWalk G u w xs.dropLast := by
  induction xs generalizing u with
  | nil => exact ⟨u, rfl⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hx with ⟨rfl, hadj, hrest⟩
    cases rest with
    | nil => exact ⟨a, rfl⟩
    | cons cd tl =>
      obtain ⟨w, hw⟩ := ih hrest
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil cd tl)]
      exact ⟨w, rfl, hadj, hw⟩

/-- Inductive invariant for `dfsTourAux` on a finite tree `T` rooted at `r`. -/
private theorem dfsTourAux_tree_spec {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : ∀ (fuel : ℕ) (u : V), (treeSubtree T r u).card ≤ fuel →
      let tour := (dfsTourAux (treeChildren T r) fuel u).ret
      IsEdgeListWalk T u u tour ∧
      tour.length = 2 * ((treeSubtree T r u).card - 1) ∧
      tour.Nodup ∧
      (∀ x ∈ treeSubtree T r u, x = u ∨ ∃ e ∈ tour, e.1 = x ∨ e.2 = x) ∧
      (∀ e ∈ tour, e.1 ∈ treeSubtree T r u ∧ e.2 ∈ treeSubtree T r u) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro u hle
    have hu_in : u ∈ treeSubtree T r u := by
      unfold treeSubtree
      simp
    have hpos : 0 < (treeSubtree T r u).card := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  | succ fuel ih =>
    intro u hle
    obtain ⟨hnd_ch, hch_sub, hch_disj, hch_cov⟩ := treeSubtree_partition hT r u
    have hu_in : u ∈ treeSubtree T r u := by unfold treeSubtree; simp
    let stepFn : V → TimeM ℕ (List (V × V)) → TimeM ℕ (List (V × V)) :=
      fun c acc =>
        let sub := dfsTourAux (treeChildren T r) fuel c
        ⟨(u, c) :: (sub.ret ++ (c, u) :: acc.ret), 1 + sub.time + 1 + acc.time⟩
    have hgo : ∀ (cs : List V), cs.Nodup → (∀ c ∈ cs, c ∈ treeChildren T r u) →
        let tour := (cs.foldr stepFn ⟨[], 0⟩).ret
        let covered : Finset V := cs.foldr (fun c acc => treeSubtree T r c ∪ acc) ∅
        IsEdgeListWalk T u u tour ∧
        tour.length = 2 * covered.card ∧
        tour.Nodup ∧
        (∀ x ∈ covered, ∃ e ∈ tour, e.1 = x ∨ e.2 = x) ∧
        (∀ e ∈ tour, (e.1 = u ∨ e.1 ∈ covered) ∧ (e.2 = u ∨ e.2 ∈ covered)) := by
      intro cs
      induction cs with
      | nil =>
        intro _ _
        simp [IsEdgeListWalk]
      | cons c cs ihcs =>
        intro hnd_c hsub_c
        rw [List.nodup_cons] at hnd_c
        have hc_ch : c ∈ treeChildren T r u := hsub_c c (List.mem_cons_self ..)
        obtain ⟨hadj_uc, hsub_cu, hu_not_c⟩ := hch_sub c hc_ch
        have hc_lt : (treeSubtree T r c).card < (treeSubtree T r u).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_cu, fun heq =>
            hu_not_c (heq ▸ hu_in)⟩)
        have hsub_ih := ih c (by omega)
        have hrest_ih := ihcs hnd_c.2 (fun c' hc' => hsub_c c' (List.mem_cons_of_mem c hc'))
        set sub := (dfsTourAux (treeChildren T r) fuel c).ret
        set rest := (cs.foldr stepFn ⟨[], 0⟩).ret
        set cov_rest : Finset V := cs.foldr (fun c' acc => treeSubtree T r c' ∪ acc) ∅
        have hdisj_c : Disjoint (treeSubtree T r c) cov_rest := by
          rw [Finset.disjoint_left]
          intro x hxc hxrest
          have hmem_fold : ∀ (l : List V), x ∈ l.foldr (fun c' acc => treeSubtree T r c' ∪ acc) ∅ →
              ∃ c' ∈ l, x ∈ treeSubtree T r c' := by
            intro l
            induction l with
            | nil => simp
            | cons a t ihl =>
              simp only [List.foldr_cons, Finset.mem_union]
              rintro (hxa | hxt)
              · exact ⟨a, List.mem_cons_self .., hxa⟩
              · obtain ⟨c', hc', hxc'⟩ := ihl hxt
                exact ⟨c', List.mem_cons_of_mem a hc', hxc'⟩
          obtain ⟨c', hc'_cs, hxc'⟩ := hmem_fold cs hxrest
          have hne : c ≠ c' := fun h => hnd_c.1 (h ▸ hc'_cs)
          exact Finset.disjoint_left.mp
            (hch_disj c hc_ch c' (hsub_c c' (List.mem_cons_of_mem c hc'_cs)) hne) hxc hxc'
        have hc_in_c : c ∈ treeSubtree T r c := by unfold treeSubtree; simp
        have hcard_c_pos : 1 ≤ (treeSubtree T r c).card := Finset.card_pos.mpr ⟨c, hc_in_c⟩
        have hret_eq : ((c :: cs).foldr stepFn ⟨[], 0⟩).ret =
            (u, c) :: (sub ++ (c, u) :: rest) := rfl
        have hcov_cons : (c :: cs).foldr (fun c' acc => treeSubtree T r c' ∪ acc) ∅ =
            treeSubtree T r c ∪ cov_rest := rfl
        dsimp only
        rw [hret_eq, hcov_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨rfl, hadj_uc, isEdgeListWalk_append hsub_ih.1 ⟨rfl, hadj_uc.symm, hrest_ih.1⟩⟩
        · rw [Finset.card_union_of_disjoint hdisj_c]
          simp only [List.length_cons, List.length_append]
          rw [hsub_ih.2.1, hrest_ih.2.1]
          omega
        · have huc_ne : (u, c) ≠ (c, u) := fun h => hadj_uc.ne (congrArg Prod.fst h)
          have huc_not_sub : (u, c) ∉ sub := fun hm => hu_not_c (hsub_ih.2.2.2.2 _ hm).1
          have hcu_not_sub : (c, u) ∉ sub := fun hm => hu_not_c (hsub_ih.2.2.2.2 _ hm).2
          have huc_not_rest : (u, c) ∉ rest := by
            intro hm
            rcases (hrest_ih.2.2.2.2 _ hm).2 with hcu | hcr
            · exact hadj_uc.ne hcu.symm
            · exact Finset.disjoint_left.mp hdisj_c hc_in_c hcr
          have hcu_not_rest : (c, u) ∉ rest := by
            intro hm
            rcases (hrest_ih.2.2.2.2 _ hm).1 with hcu | hcr
            · exact hadj_uc.ne hcu.symm
            · exact Finset.disjoint_left.mp hdisj_c hc_in_c hcr
          have hsub_disj_rest : ∀ e ∈ sub, e ∉ rest := by
            intro e hes her
            have he1 : e.1 ∈ treeSubtree T r c := (hsub_ih.2.2.2.2 e hes).1
            rcases (hrest_ih.2.2.2.2 e her).1 with heu | her1
            · exact hu_not_c (heu ▸ he1)
            · exact Finset.disjoint_left.mp hdisj_c he1 her1
          rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons, not_or]
            exact ⟨huc_not_sub, huc_ne, huc_not_rest⟩
          · rw [List.nodup_append]
            refine ⟨hsub_ih.2.2.1, List.nodup_cons.mpr ⟨hcu_not_rest, hrest_ih.2.2.1⟩, ?_⟩
            intro e hes e' he' hEq
            subst hEq
            simp only [List.mem_cons] at he'
            rcases he' with rfl | her
            · exact hcu_not_sub hes
            · exact hsub_disj_rest e hes her
        · intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with hxc | hxrest
          · rcases hsub_ih.2.2.2.1 x hxc with rfl | ⟨e, he, hxe⟩
            · exact ⟨(u, x), List.mem_cons_self .., Or.inr rfl⟩
            · exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_left _ he), hxe⟩
          · obtain ⟨e, he, hxe⟩ := hrest_ih.2.2.2.1 x hxrest
            exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ he)),
              hxe⟩
        · intro e he
          simp only [List.mem_cons, List.mem_append, Finset.mem_union] at he ⊢
          rcases he with rfl | hsub_e | rfl | hrest_e
          · exact ⟨Or.inl rfl, Or.inr (Or.inl hc_in_c)⟩
          · have h1 := hsub_ih.2.2.2.2 e hsub_e
            exact ⟨Or.inr (Or.inl h1.1), Or.inr (Or.inl h1.2)⟩
          · exact ⟨Or.inr (Or.inl hc_in_c), Or.inl rfl⟩
          · have h2 := hrest_ih.2.2.2.2 e hrest_e
            exact ⟨h2.1.imp_right Or.inr, h2.2.imp_right Or.inr⟩
    have hmain := hgo (treeChildren T r u) hnd_ch (fun _ hc => hc)
    set cov := (treeChildren T r u).foldr (fun c acc => treeSubtree T r c ∪ acc) ∅
    have hcov_eq : cov = (treeSubtree T r u).erase u := by
      ext x
      simp only [Finset.mem_erase]
      constructor
      · intro hx
        have hmem_fold : ∀ (l : List V), x ∈ l.foldr (fun c' acc => treeSubtree T r c' ∪ acc) ∅ →
            ∃ c' ∈ l, x ∈ treeSubtree T r c' := by
          intro l
          induction l with
          | nil => simp
          | cons a t ihl =>
            simp only [List.foldr_cons, Finset.mem_union]
            rintro (hxa | hxt)
            · exact ⟨a, List.mem_cons_self .., hxa⟩
            · obtain ⟨c', hc', hxc'⟩ := ihl hxt
              exact ⟨c', List.mem_cons_of_mem a hc', hxc'⟩
        obtain ⟨c, hc, hxc⟩ := hmem_fold _ hx
        obtain ⟨_, hsub, hu_not⟩ := hch_sub c hc
        exact ⟨fun hxu => hu_not (hxu ▸ hxc), hsub hxc⟩
      · rintro ⟨hxu, hxu_in⟩
        rcases hch_cov x hxu_in with rfl | ⟨c, hc, hxc⟩
        · exact absurd rfl hxu
        · have hmem_fold : ∀ (l : List V), c ∈ l → x ∈ treeSubtree T r c →
              x ∈ l.foldr (fun c' acc => treeSubtree T r c' ∪ acc) ∅ := by
            intro l
            induction l with
            | nil => simp
            | cons a t ihl =>
              simp only [List.mem_cons, List.foldr_cons, Finset.mem_union]
              rintro (rfl | hct) hxc'
              · exact Or.inl hxc'
              · exact Or.inr (ihl hct hxc')
          exact hmem_fold _ hc hxc
    have hcard_cov : cov.card = (treeSubtree T r u).card - 1 := by
      rw [hcov_eq, Finset.card_erase_of_mem hu_in]
    have htour_eq : (dfsTourAux (treeChildren T r) (fuel + 1) u).ret =
        ((treeChildren T r u).foldr stepFn ⟨[], 0⟩).ret := rfl
    dsimp only
    rw [htour_eq]
    refine ⟨hmain.1, by simpa only [hcard_cov] using hmain.2.1, hmain.2.2.1, ?_, ?_⟩
    · intro x hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hxcov : x ∈ cov := by rw [hcov_eq]; exact Finset.mem_erase.mpr ⟨hxu, hx⟩
        exact hmain.2.2.2.1 x hxcov
    · intro e he
      have h12 := hmain.2.2.2.2 e he
      constructor
      · rcases h12.1 with h1 | h1
        · exact h1 ▸ hu_in
        · rw [hcov_eq] at h1; exact Finset.mem_of_mem_erase h1
      · rcases h12.2 with h2 | h2
        · exact h2 ▸ hu_in
        · rw [hcov_eq] at h2; exact Finset.mem_of_mem_erase h2

/-- Constructive `O(n)` tree-exploring walk algorithm (Lemma `lem:explorling_trees`): computes a
DFS Euler tour from root `v` and drops the final return edge, producing an exploring walk of
length at most `2 * n - 3` in at most `4 * (n - 1)` ticks (`O(n)` time). -/
noncomputable def treeExploreWalkM {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    TimeM ℕ (List (V × V)) :=
  let tour := dfsTourAux (treeChildren T v) (Fintype.card V) v
  let dropped := dropLastM tour.ret
  ⟨dropped.ret, tour.time + dropped.time⟩

/-- **Lemma `lem:explorling_trees` (`O(n)` algorithmic specification)**: on a finite tree `T` with
`n` vertices and any starting vertex `v : V`, `treeExploreWalkM T v` outputs a valid walk in `T`
starting at `v`, visiting every vertex of `V`, with `Nodup` directed edges, of length at most
`2 * n - 3`, in at most `4 * (n - 1)` (`O(n)`) ticks. -/
theorem treeExploreWalkM_spec {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) :
    let res := treeExploreWalkM T v
    (∃ w : V, IsEdgeListWalk T v w res.ret) ∧
    (∀ x : V, x = v ∨ ∃ e ∈ res.ret, e.1 = x ∨ e.2 = x) ∧
    res.ret.Nodup ∧
    res.ret.length ≤ 2 * Fintype.card V - 3 ∧
    res.time ≤ 4 * (Fintype.card V - 1) := by
  classical
  have hsub_univ : treeSubtree T v v = Finset.univ := by
    ext x
    unfold treeSubtree
    simp
  have hcard_sub : (treeSubtree T v v).card = Fintype.card V := by
    rw [hsub_univ, Finset.card_univ]
  have htour := dfsTourAux_tree_spec hT v (Fintype.card V) v (le_of_eq hcard_sub)
  set tour := (dfsTourAux (treeChildren T v) (Fintype.card V) v).ret
  have hdrop := dropLastM_spec tour
  have hret_eq : (treeExploreWalkM T v).ret = tour.dropLast := hdrop.1
  have htime_eq : (treeExploreWalkM T v).time = 2 * tour.length := by
    change (dfsTourAux (treeChildren T v) (Fintype.card V) v).time + (dropLastM tour).time = _
    rw [dfsTourAux_time_eq_length, hdrop.2]
    change tour.length + tour.length = 2 * tour.length
    omega
  dsimp only
  rw [hret_eq, htime_eq]
  have hlen_tour : tour.length = 2 * (Fintype.card V - 1) := by
    rw [htour.2.1, hcard_sub]
  refine ⟨isEdgeListWalk_dropLast htour.1, ?_, htour.2.2.1.sublist (List.dropLast_sublist tour),
    ?_, by omega⟩
  · intro x
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hxin : x ∈ treeSubtree T v v := by rw [hsub_univ]; exact Finset.mem_univ x
      rcases htour.2.2.2.1 x hxin with rfl | ⟨e, he, hxe⟩
      · exact absurd rfl hxv
      · have hne : tour ≠ [] := List.ne_nil_of_mem he
        have hcat := List.dropLast_append_getLast hne
        rw [← hcat, List.mem_append, List.mem_singleton] at he
        rcases he with he_dl | rfl
        · exact ⟨e, he_dl, hxe⟩
        · have hlast_snd : ∀ {u w : V} (l : List (V × V)) (hl : l ≠ []),
              IsEdgeListWalk T u w l → (l.getLast hl).2 = w := by
            intro u w l
            induction l generalizing u with
            | nil => intro hl; exact absurd rfl hl
            | cons ab tl ihl =>
              rcases ab with ⟨a, b⟩
              intro _ hw
              cases tl with
              | nil =>
                rcases hw with ⟨_, _, rfl⟩
                rfl
              | cons cd tl' =>
                simpa [List.getLast_cons (List.cons_ne_nil cd tl')] using
                  ihl (List.cons_ne_nil cd tl') hw.2.2
          have hsnd_v : (tour.getLast hne).2 = v := hlast_snd tour hne htour.1
          have hfst_x : (tour.getLast hne).1 = x := by
            rcases hxe with h1 | h2
            · exact h1
            · exact absurd (h2.symm.trans hsnd_v) hxv
          have hdl_ne : tour.dropLast ≠ [] := by
            intro h0
            have h1 : tour.length = 1 := by
              have := congrArg List.length hcat
              simp only [h0, List.nil_append, List.length_singleton] at this
              exact this.symm
            omega
          have hconn_end : ∀ {u w : V} (l₁ : List (V × V)) (e₀ : V × V) (hl₁ : l₁ ≠ []),
              IsEdgeListWalk T u w (l₁ ++ [e₀]) → (l₁.getLast hl₁).2 = e₀.1 := by
            intro u w l₁ e₀
            induction l₁ generalizing u with
            | nil => intro hl₁; exact absurd rfl hl₁
            | cons ab tl ihl =>
              rcases ab with ⟨a, b⟩
              intro _ hw
              cases tl with
              | nil =>
                rcases hw with ⟨_, _, h2⟩
                exact h2.1.symm
              | cons cd tl' =>
                simpa [List.getLast_cons (List.cons_ne_nil cd tl')] using
                  ihl (List.cons_ne_nil cd tl') hw.2.2
          have hlast_dl := hconn_end tour.dropLast (tour.getLast hne) hdl_ne (hcat.symm ▸ htour.1)
          exact ⟨tour.dropLast.getLast hdl_ne, List.getLast_mem hdl_ne,
            Or.inr (hlast_dl.trans hfst_x)⟩
  · rw [List.length_dropLast, hlen_tour]
    omega

/-! ### Algorithm 2 (`alg:exploring_frequent`): Greedy Walk Lifting -/

/-- Scans forward from timestep `t` for the first timestep `i ≥ t` at which `P i = true`,
charging `1` tick per timestep checked (the `while` loop of Algorithm 2). -/
def findNextActiveAux {T : ℕ} (P : Fin T → Bool) :
    (t : ℕ) → TimeM ℕ (Option (Fin T)) := fun t =>
  if h : t < T then
    if P ⟨t, h⟩ then
      ⟨some ⟨t, h⟩, 1⟩
    else
      let rest := findNextActiveAux P (t + 1)
      ⟨rest.ret, 1 + rest.time⟩
  else
    ⟨none, 0⟩
termination_by t => T - t

/-- Whenever `findNextActiveAux P t` returns `some i`, we have `t ≤ i.val`, `P i = true`, and
exact cost `i.val - t + 1` ticks. -/
theorem findNextActiveAux_of_some {T : ℕ} (P : Fin T → Bool) {t : ℕ} {i : Fin T}
    (hret : (findNextActiveAux P t).ret = some i) :
    t ≤ i.val ∧ P i = true ∧ (findNextActiveAux P t).time = i.val - t + 1 := by
  induction hrem : T - t generalizing t with
  | zero =>
    unfold findNextActiveAux at hret
    rw [dite_eq_right_of_eq_false (eq_false (by omega))] at hret
    simp at hret
  | succ d ih =>
    have htT : t < T := by omega
    unfold findNextActiveAux at hret ⊢
    rw [dite_eq_left_of_eq_true (eq_true htT)] at hret ⊢
    by_cases hPt : P ⟨t, htT⟩ = true
    · simp only [hPt, ↓reduceIte] at hret ⊢
      have hi : i = ⟨t, htT⟩ := (Option.some.inj hret).symm
      subst hi
      dsimp only
      exact ⟨le_refl t, hPt, by omega⟩
    · have hPt_f : P ⟨t, htT⟩ = false := Bool.eq_false_iff.mpr hPt
      simp only [hPt_f, Bool.false_eq_true, ↓reduceIte] at hret ⊢
      obtain ⟨hge, hPi, htime⟩ := ih (t := t + 1) hret (by omega)
      exact ⟨by omega, hPi, by omega⟩

/-- Exact specification of `findNextActiveAux` when an active timestep exists in `[t, t + f)`. -/
theorem findNextActiveAux_spec {T : ℕ} (P : Fin T → Bool) {t f : ℕ}
    (hex : ∃ i : Fin T, t ≤ i.val ∧ i.val < t + f ∧ P i = true) :
    ∃ i : Fin T,
      (findNextActiveAux P t).ret = some i ∧
      t ≤ i.val ∧
      i.val < t + f ∧
      P i = true ∧
      (∀ j : Fin T, t ≤ j.val → j.val < i.val → P j = false) ∧
      (findNextActiveAux P t).time = i.val - t + 1 := by
  induction hrem : T - t generalizing t f with
  | zero =>
    obtain ⟨i, hti, _, _⟩ := hex
    omega
  | succ d ih =>
    have htT : t < T := by omega
    unfold findNextActiveAux
    rw [dite_eq_left_of_eq_true (eq_true htT)]
    by_cases hPt : P ⟨t, htT⟩ = true
    · simp only [hPt, ↓reduceIte]
      refine ⟨⟨t, htT⟩, rfl, le_refl t, ?_, hPt,
        fun j h1 h2 => absurd h1 (not_le_of_gt h2), by dsimp only; omega⟩
      obtain ⟨i, hti, hit, _⟩ := hex
      dsimp only
      omega
    · have hPt_f : P ⟨t, htT⟩ = false := Bool.eq_false_iff.mpr hPt
      simp only [hPt_f, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ i : Fin T, t + 1 ≤ i.val ∧ i.val < (t + 1) + (f - 1) ∧ P i = true := by
        obtain ⟨i, hti, hit, hPi⟩ := hex
        have hne : i.val ≠ t := by
          intro heq
          have hi : i = ⟨t, htT⟩ := Fin.ext heq
          rw [hi, hPt_f] at hPi
          exact Bool.false_ne_true hPi
        exact ⟨i, by omega, by omega, hPi⟩
      obtain ⟨i, hret, hge, hlt, hPi, hmin, htime⟩ := ih (t := t + 1) (f := f - 1) hex' (by omega)
      refine ⟨i, hret, by omega, by omega, hPi, fun j h1 h2 => ?_, by omega⟩
      rcases eq_or_lt_of_le h1 with heq | hgt
      · have hj : j = ⟨t, htT⟩ := Fin.ext heq.symm
        rw [hj]
        exact hPt_f
      · exact hmin j (Nat.succ_le_of_lt hgt) h2

/-- Unconditional time bound: `findNextActiveAux P t` takes at most `T - t` ticks. -/
theorem findNextActiveAux_time_le {T : ℕ} (P : Fin T → Bool) (t : ℕ) :
    (findNextActiveAux P t).time ≤ T - t := by
  induction hrem : T - t generalizing t with
  | zero =>
    unfold findNextActiveAux
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  | succ d ih =>
    have htT : t < T := by omega
    unfold findNextActiveAux
    rw [dite_eq_left_of_eq_true (eq_true htT)]
    by_cases hPt : P ⟨t, htT⟩ = true
    · simp only [hPt, ↓reduceIte]; omega
    · simp only [Bool.eq_false_iff.mpr hPt, Bool.false_eq_true, ↓reduceIte]
      have := ih (t + 1) (by omega)
      omega

/-- Algorithm 2 (`alg:exploring_frequent`) loop: given a list of static edges `edges : List (V × V)`
and starting timestep `t`, greedily assigns strictly increasing active timesteps in `G`. -/
def liftWalkFromM {V : Type*} (G : TemporalGraph V) [∀ t, DecidableRel (G.snapshot t).Adj] :
    List (V × V) → ℕ → TimeM ℕ (Option (List (TemporalStep V G.lifetime)))
  | [], _ => ⟨some [], 0⟩
  | (u, v) :: es, t =>
    let res := findNextActiveAux (fun i : Fin G.lifetime => decide ((G.snapshot i).Adj u v)) t
    match res.ret with
    | none => ⟨none, res.time⟩
    | some i =>
      let tail := liftWalkFromM G es (i.val + 1)
      match tail.ret with
      | none => ⟨none, res.time + tail.time⟩
      | some steps => ⟨some (⟨u, v, i⟩ :: steps), res.time + tail.time⟩

/-- Directed version of Algorithm 2 (`liftDirWalkFromM`) for `DirTemporalGraph V`. -/
def liftDirWalkFromM {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] :
    List (V × V) → ℕ → TimeM ℕ (Option (List (TemporalStep V G.lifetime)))
  | [], _ => ⟨some [], 0⟩
  | (u, v) :: es, t =>
    let res := findNextActiveAux (fun i : Fin G.lifetime => decide ((G.snapshot i).Adj u v)) t
    match res.ret with
    | none => ⟨none, res.time⟩
    | some i =>
      let tail := liftDirWalkFromM G es (i.val + 1)
      match tail.ret with
      | none => ⟨none, res.time + tail.time⟩
      | some steps => ⟨some (⟨u, v, i⟩ :: steps), res.time + tail.time⟩

/-- Telescoping time bound for Algorithm 2 (`liftWalkFromM`): at most `G.lifetime - t` ticks
total (`O(T)` time). -/
theorem liftWalkFromM_time_le {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (edges : List (V × V)) (t : ℕ) :
    (liftWalkFromM G edges t).time ≤ G.lifetime - t := by
  induction edges generalizing t with
  | nil => exact Nat.zero_le _
  | cons uv es ih =>
    rcases uv with ⟨u, v⟩
    simp only [liftWalkFromM]
    set m := findNextActiveAux (fun i : Fin G.lifetime => decide ((G.snapshot i).Adj u v)) t
    cases hret : m.ret with
    | none => exact findNextActiveAux_time_le _ t
    | some i =>
      obtain ⟨hti, _, hmtime⟩ := findNextActiveAux_of_some _ hret
      change m.time = i.val - t + 1 at hmtime
      have htail := ih (i.val + 1)
      have hi_lt : i.val < G.lifetime := i.isLt
      cases htr : (liftWalkFromM G es (i.val + 1)).ret <;> simp only [htr] <;> omega

/-- Telescoping time bound for directed Algorithm 2 (`liftDirWalkFromM`): at most `G.lifetime - t`
ticks total (`O(T)` time). -/
theorem liftDirWalkFromM_time_le {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] (edges : List (V × V)) (t : ℕ) :
    (liftDirWalkFromM G edges t).time ≤ G.lifetime - t := by
  induction edges generalizing t with
  | nil => exact Nat.zero_le _
  | cons uv es ih =>
    rcases uv with ⟨u, v⟩
    simp only [liftDirWalkFromM]
    set m := findNextActiveAux (fun i : Fin G.lifetime => decide ((G.snapshot i).Adj u v)) t
    cases hret : m.ret with
    | none => exact findNextActiveAux_time_le _ t
    | some i =>
      obtain ⟨hti, _, hmtime⟩ := findNextActiveAux_of_some _ hret
      change m.time = i.val - t + 1 at hmtime
      have htail := ih (i.val + 1)
      have hi_lt : i.val < G.lifetime := i.isLt
      cases htr : (liftDirWalkFromM G es (i.val + 1)).ret <;> simp only [htr] <;> omega

/-- Correctness of Algorithm 2 (`liftWalkFromM`): lifting any valid static edge-list walk
`edges` in `U(G)` whose frequency sum satisfies `t + ∑ f_e ≤ G.lifetime` succeeds and produces
a valid list of temporal steps matching `edges` with final 1-indexed timestamp at most
`t + ∑ f_e`. -/
theorem liftWalkFromM_spec {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] :
    ∀ (edges : List (V × V)) (start stop : V) (t : ℕ),
      IsEdgeListWalk G.underlyingGraph start stop edges →
      t + (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤ G.lifetime →
      ∃ steps : List (TemporalStep V G.lifetime),
        (liftWalkFromM G edges t).ret = some steps ∧
        steps.map (fun s => (s.src, s.dst)) = edges ∧
        steps.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time) ∧
        (∀ s ∈ steps.head?, s.src = start ∧ t ≤ s.time.val) ∧
        (∀ s ∈ steps, (G.snapshot s.time).Adj s.src s.dst) ∧
        (match steps.getLast? with | none => t | some s => s.time.val + 1) ≤
          t + (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum
  | [], _, _, _, _, _ =>
    ⟨[], rfl, rfl, List.isChain_nil, by simp, by simp, by simp⟩
  | (u, v) :: es, start, stop, t, hwalk, hsum => by
    rcases hwalk with ⟨rfl, hadj, hrest⟩
    have he_mem : s(u, v) ∈ G.underlyingGraph.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hadj
    have hfreq := G.isEdgeFrequent_edgeFrequency he_mem
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hex : ∃ i : Fin G.lifetime, t ≤ i.val ∧ i.val < t + G.edgeFrequency s(u, v) ∧
        decide ((G.snapshot i).Adj u v) = true := by
      obtain ⟨i, hti, hit, hmem⟩ := hfreq.2 t (by omega)
      exact ⟨i, hti, hit, decide_eq_true ((SimpleGraph.mem_edgeSet _).mp hmem)⟩
    obtain ⟨i, hret_i, hti, hit, hact_b, _, _⟩ := findNextActiveAux_spec _ hex
    have hact : (G.snapshot i).Adj u v := of_decide_eq_true hact_b
    obtain ⟨steps, hret_tl, hmap_tl, hchain_tl, hhead_tl, hact_tl, hlast_tl⟩ :=
      liftWalkFromM_spec G es v stop (i.val + 1) hrest (by omega)
    refine ⟨⟨u, v, i⟩ :: steps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [liftWalkFromM, hret_i, hret_tl]
    · simp [hmap_tl]
    · cases steps with
      | nil => exact List.isChain_singleton _
      | cons s₂ tl =>
        rw [List.isChain_cons_cons]
        have hs₂ := hhead_tl s₂ (by simp)
        exact ⟨⟨hs₂.1.symm, Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hs₂.2)⟩, hchain_tl⟩
    · intro s hs
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, hti⟩
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hmem
      · exact hact
      · exact hact_tl s hmem
    · cases steps with
      | nil =>
        simp only [List.getLast?_singleton]
        omega
      | cons s₂ tl =>
        simp only [List.getLast?_cons_cons] at hlast_tl ⊢
        rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil s₂ tl)] at hlast_tl ⊢
        dsimp only at hlast_tl ⊢
        omega

/-- Directed counterpart of `liftWalkFromM_spec` for `DirTemporalGraph V`. -/
theorem liftDirWalkFromM_spec {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] :
    ∀ (edges : List (V × V)) (start : V) (t : ℕ),
      (∀ e ∈ edges, G.underlyingGraph.Adj e.1 e.2) →
      (∀ e ∈ edges.head?, e.1 = start) →
      edges.IsChain (fun e₁ e₂ => e₁.2 = e₂.1) →
      t + (edges.map (fun e => G.arcFrequency e.1 e.2)).sum ≤ G.lifetime →
      ∃ steps : List (TemporalStep V G.lifetime),
        (liftDirWalkFromM G edges t).ret = some steps ∧
        steps.map (fun s => (s.src, s.dst)) = edges ∧
        steps.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time) ∧
        (∀ s ∈ steps.head?, s.src = start ∧ t ≤ s.time.val) ∧
        (∀ s ∈ steps, (G.snapshot s.time).Adj s.src s.dst) ∧
        (match steps.getLast? with | none => t | some s => s.time.val + 1) ≤
          t + (edges.map (fun e => G.arcFrequency e.1 e.2)).sum
  | [], _, _, _, _, _, _ =>
    ⟨[], rfl, rfl, List.isChain_nil, by simp, by simp, by simp⟩
  | (u, v) :: es, start, t, hadj_all, hstart, hchain, hsum => by
    have hu_eq : u = start := hstart (u, v) (by simp)
    subst hu_eq
    have huv : G.underlyingGraph.Adj u v := hadj_all (u, v) (List.mem_cons_self ..)
    have hfreq := G.isArcFrequent_arcFrequency huv
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hex : ∃ i : Fin G.lifetime, t ≤ i.val ∧ i.val < t + G.arcFrequency u v ∧
        decide ((G.snapshot i).Adj u v) = true := by
      obtain ⟨i, hti, hit, hact⟩ := hfreq.2 t (by omega)
      exact ⟨i, hti, hit, decide_eq_true hact⟩
    obtain ⟨i, hret_i, hti, hit, hact_b, _, _⟩ := findNextActiveAux_spec _ hex
    have hact : (G.snapshot i).Adj u v := of_decide_eq_true hact_b
    have hstart_es : ∀ e ∈ es.head?, e.1 = v := by
      intro e he
      cases es with
      | nil => simp at he
      | cons e₂ tl =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        exact ((List.isChain_cons_cons.mp hchain).1).symm
    have hchain_es : es.IsChain (fun e₁ e₂ => e₁.2 = e₂.1) := by
      cases es with
      | nil => exact List.isChain_nil
      | cons e₂ tl => exact (List.isChain_cons_cons.mp hchain).2
    obtain ⟨steps, hret_tl, hmap_tl, hchain_tl, hhead_tl, hact_tl, hlast_tl⟩ :=
      liftDirWalkFromM_spec G es v (i.val + 1)
        (fun e he => hadj_all e (List.mem_cons_of_mem _ he)) hstart_es hchain_es (by omega)
    refine ⟨⟨u, v, i⟩ :: steps, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [liftDirWalkFromM, hret_i, hret_tl]
    · simp [hmap_tl]
    · cases steps with
      | nil => exact List.isChain_singleton _
      | cons s₂ tl =>
        rw [List.isChain_cons_cons]
        have hs₂ := hhead_tl s₂ (by simp)
        exact ⟨⟨hs₂.1.symm, Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hs₂.2)⟩, hchain_tl⟩
    · intro s hs
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, hti⟩
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hmem
      · exact hact
      · exact hact_tl s hmem
    · cases steps with
      | nil =>
        simp only [List.getLast?_singleton]
        omega
      | cons s₂ tl =>
        simp only [List.getLast?_cons_cons] at hlast_tl ⊢
        rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil s₂ tl)] at hlast_tl ⊢
        dsimp only at hlast_tl ⊢
        omega

end Papers.arxiv_2505_14046
