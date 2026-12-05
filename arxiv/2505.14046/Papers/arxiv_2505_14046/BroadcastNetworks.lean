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

public import Papers.arxiv_2505_14046.Defs
public import Papers.arxiv_2505_14046.TreeWalk
public import Papers.arxiv_2505_14046.FrequentRegular
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Broadcast Networks and Always-Connected Broadcast Networks

This module formalizes Section 4.3 of Duncan Adamson, *"Exploring Temporal Graphs with Frequent
and Regular Edges"* (`arXiv:2505.14046`):

## Main definitions

- `IsBroadcastNetwork`: Directed temporal graphs with loopless symmetric underlying graph satisfying
  the all-or-nothing broadcast rule and neighbor-acknowledgement synchronization (`main.tex:562`).
- `broadcastActive`: Whether vertex `v` broadcasts at timestep `t` (`v ∈ A_t`).
- `IsAlwaysConnectedBroadcastNetwork`: Broadcast networks whose snapshots are all weakly connected
  (`main.tex:589`).
- `activationCount`: Cumulative activation count `Φ(v, t)` of vertex `v` strictly before `t`.

## Main results

- `broadcast_arcFrequency_le_diam_mul_card`: **Section 4.3 Lemma (`main.tex:570`)** — every arc
  `(u, v)` of a connected broadcast network with nonempty snapshots has frequency at most `d * n`.
- `broadcast_exploration`: **Corollary `col:broadcast_exploration` (`main.tex:582`)** — every
  connected broadcast network can be explored in `d * n * (2 * n - 3)` timesteps.
- `always_connected_broadcast_arcFrequency_le_degree_add_one`: Valid local frequency bound
  `f_{(v, u)} ≤ Δ(v) + 1` in always-connected broadcast networks.
- `degree_and_frequency_broadcast_refuted`: **Case-2 Refutation of Lemma
  `lem:degree_and_frequency_broadcast` (`main.tex:593`)** — an explicit 4-vertex always-connected
  broadcast network (`pawBroadcastGraph`, lifetime `11`) with `δ = 1` and an interior gap of length
  `2`, giving `f_{(3, 1)} ≥ 3 > 2 = δ + 1`.
- `always_connected_broadcast_exploration`: **Theorem `thm:always_connected_broadcasts`
  (`main.tex:603`)** — direct unconditional proof via the monotone activation potential `Φ(v, t)`
  that every always-connected broadcast network is explorable from every starting vertex in
  `(δ + 1) * (2 * n - 3)` timesteps, bypassing the refuted intermediate Lemma
  `lem:degree_and_frequency_broadcast`.
-/

namespace Papers.arxiv_2505_14046

public section

/-! ### Core Definitions -/

/-- A directed temporal graph `G` is a **broadcast network** (Section 4.3, `main.tex:562`) if its
underlying graph is symmetric and loopless, at every timestep `t` each vertex broadcasts either to
all of its neighbors in `U(G)` or to none, and whenever an arc `(v, u)` is active at timesteps
`t₁ < t₂`, the reverse arc `(u, v)` is active at some timestep `s ∈ [t₁, t₂ - 1]`. -/
@[expose] def IsBroadcastNetwork {V : Type*} (G : DirTemporalGraph V) : Prop :=
  G.IsSymmetric ∧ G.IsLoopless ∧
  (∀ (t : Fin G.lifetime) (v : V),
    (∀ u, G.underlyingSimpleGraph.Adj v u → (G.snapshot t).Adj v u) ∨
    (∀ u, G.underlyingSimpleGraph.Adj v u → ¬ (G.snapshot t).Adj v u)) ∧
  (∀ (t₁ t₂ : Fin G.lifetime), t₁ < t₂ → ∀ u v : V,
    (G.snapshot t₁).Adj v u → (G.snapshot t₂).Adj v u →
    ∃ s : Fin G.lifetime, t₁.val ≤ s.val ∧ s.val < t₂.val ∧ (G.snapshot s).Adj u v)

/-- Vertex `v` is active (broadcasting) at timestep `t`: it has at least one active outgoing arc.
Whenever `v` has a neighbor in `U(G)`, this coincides with `∀ u ∈ N(v), (v, u) ∈ E_t` (i.e.,
`v ∈ A_t` in Section 4.3). -/
@[expose] def broadcastActive {V : Type*} (G : DirTemporalGraph V)
    (t : Fin G.lifetime) (v : V) : Prop :=
  ∃ u : V, (G.snapshot t).Adj v u

/-- An **always-connected broadcast network** (Section 4.3, `main.tex:589`): a broadcast network
whose snapshots are all weakly connected. -/
@[expose] def IsAlwaysConnectedBroadcastNetwork {V : Type*} (G : DirTemporalGraph V) : Prop :=
  IsBroadcastNetwork G ∧ G.IsAlwaysWeaklyConnected

/-- Number of timesteps `i < t` in which vertex `v` is active (`Φ(v, t)`). -/
noncomputable def activationCount {V : Type*} (G : DirTemporalGraph V) (v : V) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin G.lifetime => i.val < t ∧ broadcastActive G i v)).card

/-! ### Basic Broadcast Properties and Monotone Potential Lemmas -/

/-- Number of timesteps `i ∈ [a, b)` in which vertex `v` is active. -/
private noncomputable def countIn {V : Type*} (G : DirTemporalGraph V) (v : V) (a b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin G.lifetime =>
    a ≤ i.val ∧ i.val < b ∧ broadcastActive G i v)).card

private theorem activationCount_eq_countIn {V : Type*} (G : DirTemporalGraph V) (v : V) (t : ℕ) :
    activationCount G v t = countIn G v 0 t := by
  classical
  unfold activationCount countIn
  simp

/-- In a broadcast network, for any adjacent pair `u, v` in `U(G)`, arc `(v, u)` is active at `t`
iff vertex `v` is active at `t`. -/
theorem IsBroadcastNetwork.adj_iff_broadcastActive {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {t : Fin G.lifetime} {v u : V}
    (hvu : G.underlyingSimpleGraph.Adj v u) :
    (G.snapshot t).Adj v u ↔ broadcastActive G t v := by
  constructor
  · exact fun h => ⟨u, h⟩
  · rintro ⟨w, hvw⟩
    have hvw_u : G.underlyingSimpleGraph.Adj v w :=
      (G.underlyingSimpleGraph_adj_iff hb.1 hb.2.1 v w).mpr ⟨t, hvw⟩
    rcases hb.2.2.1 t v with hall | hnone
    · exact hall u hvu
    · exact absurd hvw (hnone w hvw_u)

/-- Vertex-level synchronization: if `U.Adj v u` and `v` is active at `t₁ < t₂`, then `u` is active
at some `s ∈ [t₁, t₂)`. -/
theorem IsBroadcastNetwork.sync_active {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {v u : V} (hvu : G.underlyingSimpleGraph.Adj v u)
    {t₁ t₂ : Fin G.lifetime} (hlt : t₁ < t₂)
    (h1 : broadcastActive G t₁ v) (h2 : broadcastActive G t₂ v) :
    ∃ s : Fin G.lifetime, t₁.val ≤ s.val ∧ s.val < t₂.val ∧ broadcastActive G s u := by
  have ha1 := (hb.adj_iff_broadcastActive hvu).mpr h1
  have ha2 := (hb.adj_iff_broadcastActive hvu).mpr h2
  obtain ⟨s, hs1, hs2, hsu⟩ := hb.2.2.2 t₁ t₂ hlt u v ha1 ha2
  exact ⟨s, hs1, hs2, v, hsu⟩

private theorem activationCount_zero {V : Type*} (G : DirTemporalGraph V) (v : V) :
    activationCount G v 0 = 0 := by
  classical
  unfold activationCount
  simp

private theorem activationCount_succ_active {V : Type*} (G : DirTemporalGraph V) (v : V)
    {t : ℕ} (ht : t < G.lifetime) (hact : broadcastActive G ⟨t, ht⟩ v) :
    activationCount G v (t + 1) = activationCount G v t + 1 := by
  classical
  unfold activationCount
  let S := Finset.univ.filter (fun i : Fin G.lifetime => i.val < t ∧ broadcastActive G i v)
  have hmem : (⟨t, ht⟩ : Fin G.lifetime) ∉ S := by
    simp [S]
  have heq : Finset.univ.filter (fun i : Fin G.lifetime =>
      i.val < t + 1 ∧ broadcastActive G i v) = insert ⟨t, ht⟩ S := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_val
      · exact Or.inr ⟨hlt', hi⟩
      · exact Or.inl (Fin.ext heq_val)
    · rintro (rfl | ⟨hlt', hi⟩)
      · exact ⟨Nat.lt_succ_self t, hact⟩
      · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
  rw [heq, Finset.card_insert_of_notMem hmem]

private theorem activationCount_succ_inactive {V : Type*} (G : DirTemporalGraph V) (v : V)
    {t : ℕ} (ht : t < G.lifetime) (hinact : ¬ broadcastActive G ⟨t, ht⟩ v) :
    activationCount G v (t + 1) = activationCount G v t := by
  classical
  unfold activationCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_val
    · exact ⟨hlt', hi⟩
    · have hi_eq : i = ⟨t, ht⟩ := Fin.ext heq_val
      exact absurd (hi_eq ▸ hi) hinact
  · rintro ⟨hlt', hi⟩
    exact ⟨Nat.lt_succ_of_lt hlt', hi⟩

private theorem activationCount_eq_of_inactive_range {V : Type*} (G : DirTemporalGraph V) (v : V)
    {a b : ℕ} (hab : a ≤ b)
    (hinact : ∀ i : Fin G.lifetime, a ≤ i.val → i.val < b → ¬ broadcastActive G i v) :
    activationCount G v b = activationCount G v a := by
  classical
  unfold activationCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hi⟩
    refine ⟨?_, hi⟩
    by_contra hge
    exact hinact i (by omega) hlt hi
  · rintro ⟨hlt, hi⟩
    exact ⟨by omega, hi⟩

/-- Adjacent vertices in a broadcast network differ in activation count on any interval `[a, b)` by
at most `1`. -/
private theorem countIn_le_add_one_of_adj {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {x y : V} (hxy : G.underlyingSimpleGraph.Adj x y) (a b : ℕ) :
    countIn G y a b ≤ countIn G x a b + 1 := by
  classical
  let Sy := Finset.univ.filter (fun i : Fin G.lifetime =>
    a ≤ i.val ∧ i.val < b ∧ broadcastActive G i y)
  let Sx := Finset.univ.filter (fun i : Fin G.lifetime =>
    a ≤ i.val ∧ i.val < b ∧ broadcastActive G i x)
  change Sy.card ≤ Sx.card + 1
  set k := Sy.card
  by_cases hk0 : k = 0
  · omega
  · let e : Fin k ↪o Fin G.lifetime := Sy.orderEmbOfFin rfl
    have he_mem : ∀ j : Fin k, e j ∈ Sy := fun j => Finset.orderEmbOfFin_mem Sy rfl j
    have hex : ∀ j : Fin (k - 1),
        ∃ s : Fin G.lifetime,
          (e ⟨j.val, by omega⟩).val ≤ s.val ∧
          s.val < (e ⟨j.val + 1, by omega⟩).val ∧
          broadcastActive G s x := by
      intro j
      have h1 := (Finset.mem_filter.mp (he_mem ⟨j.val, by omega⟩)).2.2.2
      have h2 := (Finset.mem_filter.mp (he_mem ⟨j.val + 1, by omega⟩)).2.2.2
      have hlt : e ⟨j.val, by omega⟩ < e ⟨j.val + 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact hb.sync_active hxy.symm hlt h1 h2
    let f : Fin (k - 1) → Fin G.lifetime := fun j => (hex j).choose
    have hf_mem : ∀ j : Fin (k - 1), f j ∈ Sx := by
      intro j
      obtain ⟨hge, hlt, hact⟩ := (hex j).choose_spec
      have h1 := (Finset.mem_filter.mp (he_mem ⟨j.val, by omega⟩)).2
      have h2 := (Finset.mem_filter.mp (he_mem ⟨j.val + 1, by omega⟩)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f]; omega,
        by dsimp only [f]; omega, hact⟩
    have hf_strict : StrictMono f := by
      intro j₁ j₂ hlt
      have h1 := (hex j₁).choose_spec.2.1
      have h2 := (hex j₂).choose_spec.1
      have hle : e ⟨j₁.val + 1, by omega⟩ ≤ e ⟨j₂.val, by omega⟩ :=
        e.monotone (Fin.mk_le_mk.mpr (by omega))
      exact Fin.lt_def.mpr (by dsimp only [f]; have := Fin.le_def.mp hle; omega)
    have hcard : k - 1 ≤ Sx.card := by
      have h1 := Finset.card_le_card
        ((Finset.image_subset_iff (s := (Finset.univ : Finset (Fin (k - 1))))).mpr
          fun j _ => hf_mem j)
      rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
        Fintype.card_fin] at h1
      exact h1
    omega

/-- **Monotone Potential (active-at-end form)**: if `U.Adj x y` and `x` is active at the final
timestep `t - 1` of `[0, t)`, then `Φ(y, t) ≤ Φ(x, t)` (with no `+ 1` slack). -/
private theorem activationCount_le_of_active_last {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {x y : V} (hxy : G.underlyingSimpleGraph.Adj x y)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ G.lifetime)
    (hact : broadcastActive G ⟨t - 1, by omega⟩ x) :
    activationCount G y t ≤ activationCount G x t := by
  classical
  let Sy := Finset.univ.filter (fun i : Fin G.lifetime => i.val < t ∧ broadcastActive G i y)
  let Sx := Finset.univ.filter (fun i : Fin G.lifetime => i.val < t ∧ broadcastActive G i x)
  change Sy.card ≤ Sx.card
  set k := Sy.card
  let e : Fin k ↪o Fin G.lifetime := Sy.orderEmbOfFin rfl
  have he_mem : ∀ j : Fin k, e j ∈ Sy := fun j => Finset.orderEmbOfFin_mem Sy rfl j
  have hex : ∀ (j : Fin k) (hj : j.val + 1 < k),
      ∃ s : Fin G.lifetime,
        (e j).val ≤ s.val ∧ s.val < (e ⟨j.val + 1, hj⟩).val ∧
        broadcastActive G s x := by
    intro j hj
    have h1 := (Finset.mem_filter.mp (he_mem j)).2.2
    have h2 := (Finset.mem_filter.mp (he_mem ⟨j.val + 1, hj⟩)).2.2
    have hlt : e j < e ⟨j.val + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    exact hb.sync_active hxy.symm hlt h1 h2
  let f : Fin k → Fin G.lifetime := fun j =>
    if hj : j.val + 1 < k then (hex j hj).choose else ⟨t - 1, by omega⟩
  have hf_mem : ∀ j : Fin k, f j ∈ Sx := by
    intro j
    dsimp only [f]
    split_ifs with hj
    · obtain ⟨_, hlt, hact_s⟩ := (hex j hj).choose_spec
      have h2 := (Finset.mem_filter.mp (he_mem ⟨j.val + 1, hj⟩)).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hact_s⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hact⟩
  have hf_ge : ∀ j : Fin k, (e j).val ≤ (f j).val := by
    intro j
    dsimp only [f]
    split_ifs with hj
    · exact (hex j hj).choose_spec.1
    · have h1 := (Finset.mem_filter.mp (he_mem j)).2.1
      dsimp only
      omega
  have hf_strict : StrictMono f := by
    intro j₁ j₂ hlt
    have hj1 : j₁.val + 1 < k := by have := j₂.isLt; omega
    have hf1_eq : f j₁ = (hex j₁ hj1).choose := by
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hj1)]
    have h1 : (f j₁).val < (e ⟨j₁.val + 1, hj1⟩).val := by
      rw [hf1_eq]; exact (hex j₁ hj1).choose_spec.2.1
    have hle : (e ⟨j₁.val + 1, hj1⟩).val ≤ (e j₂).val :=
      Fin.le_def.mp (e.monotone (Fin.mk_le_mk.mpr (by omega)))
    have h2 : (e j₂).val ≤ (f j₂).val := hf_ge j₂
    exact Fin.lt_def.mpr (by omega)
  have hcard := Finset.card_le_card
    ((Finset.image_subset_iff (s := (Finset.univ : Finset (Fin k)))).mpr fun j _ => hf_mem j)
  rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- Along any walk `p` in `U(G)`, `countIn` increases by at most `p.length`. -/
private theorem countIn_le_add_walk_length {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) (a b : ℕ) :
    ∀ {u v : V} (p : G.underlyingSimpleGraph.Walk u v),
      countIn G v a b ≤ countIn G u a b + p.length
  | _, _, .nil => by simp
  | _, _, .cons h q => by
    have ih := countIn_le_add_walk_length hb a b q
    have h1 := countIn_le_add_one_of_adj hb h a b
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- In a connected broadcast network, `countIn G v a b ≤ countIn G u a b + U.dist u v`. -/
private theorem countIn_le_add_dist {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) (hconn : G.underlyingSimpleGraph.Connected) (a b : ℕ) (u v : V) :
    countIn G v a b ≤ countIn G u a b + G.underlyingSimpleGraph.dist u v := by
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← hp]
  exact countIn_le_add_walk_length hb a b p

/-- In any connected spanning subgraph `T ≤ U(G)`, `Φ(v, t) ≤ Φ(u, t) + T.dist u v`. -/
private theorem activationCount_le_add_dist_subgraph {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {T : SimpleGraph V} (hT_le : T ≤ G.underlyingSimpleGraph)
    (hT_conn : T.Connected) (t : ℕ) (u v : V) :
    activationCount G v t ≤ activationCount G u t + T.dist u v := by
  obtain ⟨p, hp⟩ := (hT_conn u v).exists_walk_length_eq_dist
  rw [activationCount_eq_countIn, activationCount_eq_countIn, ← hp]
  have hlen : (p.map (SimpleGraph.Hom.ofLE hT_le)).length = p.length :=
    SimpleGraph.Walk.length_map _ _
  rw [← hlen]
  exact countIn_le_add_walk_length hb 0 t (p.map (SimpleGraph.Hom.ofLE hT_le))

/-! ### Section 4.3 Lemma (`main.tex:570`) and Corollary `col:broadcast_exploration` -/

/-- **Section 4.3 Lemma (`main.tex:570`)**: In a connected broadcast network `G` with nonempty
snapshots on `n` vertices and diameter `d = U(G).diam`, every arc `(u, v)` of `U(G)` has frequency
at most `d * n`. -/
theorem broadcast_arcFrequency_le_diam_mul_card {V : Type*} [Fintype V] (G : DirTemporalGraph V)
    (hb : IsBroadcastNetwork G) (hne : G.HasNonemptySnapshots)
    (hconn : G.underlyingSimpleGraph.Connected) {u v : V} (huv : G.underlyingGraph.Adj u v) :
    G.arcFrequency u v ≤ G.underlyingSimpleGraph.diam * Fintype.card V := by
  classical
  have huv_s : G.underlyingSimpleGraph.Adj u v :=
    (G.underlyingSimpleGraph_adj_iff hb.1 hb.2.1 u v).mpr huv
  have : Nonempty V := ⟨u⟩
  have hediam : G.underlyingSimpleGraph.ediam ≠ ⊤ :=
    G.underlyingSimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hdist1 : G.underlyingSimpleGraph.dist u v = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr huv_s
  have hd_pos : 1 ≤ G.underlyingSimpleGraph.diam := by
    have := G.underlyingSimpleGraph.dist_le_diam hediam (u := u) (v := v)
    omega
  have hn2 : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨u, v, huv_s.ne⟩⟩
    exact Fintype.one_lt_card
  set d := G.underlyingSimpleGraph.diam
  set n := Fintype.card V
  apply G.arcFrequency_le_of_isArcFrequent huv
  rw [G.isArcFrequent_iff_not_hasInactiveRun]
  refine ⟨by have := Nat.mul_le_mul hd_pos hn2; omega, ?_⟩
  rintro ⟨a, ha_le, hinact⟩
  have hcu0 : countIn G u a (a + d * n) = 0 := by
    unfold countIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨h1, h2, hact⟩
    exact hinact i h1 h2 ((hb.adj_iff_broadcastActive huv_s).mpr hact)
  let I : Finset (Fin G.lifetime) :=
    Finset.univ.filter (fun i : Fin G.lifetime => a ≤ i.val ∧ i.val < a + d * n)
  have hI_card : I.card = d * n := by
    rw [← Finset.card_range (d * n)]
    refine Finset.card_bij (fun (i : Fin G.lifetime) _ => i.val - a) ?_ ?_ ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro k hk
      have hk_lt : k < d * n := Finset.mem_range.mp hk
      exact ⟨⟨a + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
  have hcover : I ⊆ (Finset.univ.erase u).biUnion (fun x =>
      Finset.univ.filter (fun i : Fin G.lifetime =>
        a ≤ i.val ∧ i.val < a + d * n ∧ broadcastActive G i x)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨x, y, hxy⟩ := hne i
    have hact_x : broadcastActive G i x := ⟨y, hxy⟩
    have hxu : x ≠ u := by
      intro hEq
      subst hEq
      exact hinact i h1 h2 ((hb.adj_iff_broadcastActive huv_s).mpr hact_x)
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hact_x⟩⟩
  have hle_sum : I.card ≤ ∑ x ∈ Finset.univ.erase u, countIn G x a (a + d * n) := by
    calc I.card
        ≤ ((Finset.univ.erase u).biUnion (fun x =>
            Finset.univ.filter (fun i : Fin G.lifetime =>
              a ≤ i.val ∧ i.val < a + d * n ∧ broadcastActive G i x))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ x ∈ Finset.univ.erase u, countIn G x a (a + d * n) :=
          Finset.card_biUnion_le
  have hsum_le : ∑ x ∈ Finset.univ.erase u, countIn G x a (a + d * n) ≤ (n - 1) * d := by
    calc ∑ x ∈ Finset.univ.erase u, countIn G x a (a + d * n)
        ≤ ∑ _x ∈ Finset.univ.erase u, d := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hcx := countIn_le_add_dist hb hconn a (a + d * n) u x
          have hdx := G.underlyingSimpleGraph.dist_le_diam hediam (u := u) (v := x)
          omega
      _ = (Finset.univ.erase u).card * d := by simp
      _ = (n - 1) * d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hstrict : (n - 1) * d < d * n := by
    have : (n - 1) * d + d = d * n := by
      calc (n - 1) * d + d = (n - 1 + 1) * d := by ring
        _ = n * d := by rw [Nat.sub_add_cancel (by omega)]
        _ = d * n := Nat.mul_comm n d
    omega
  omega

/-- **Corollary `col:broadcast_exploration` (`main.tex:582`)**: Every connected broadcast network
`G` with nonempty snapshots, diameter `d`, and lifetime `d * n * (2 * n - 3) ≤ G.lifetime` can be
explored from any starting vertex in at most `d * n * (2 * n - 3)` timesteps. -/
theorem broadcast_exploration {V : Type*} [Fintype V] (G : DirTemporalGraph V)
    (hb : IsBroadcastNetwork G) (hne : G.HasNonemptySnapshots)
    (hconn : G.underlyingSimpleGraph.Connected)
    (hlife :
      G.underlyingSimpleGraph.diam * Fintype.card V * (2 * Fintype.card V - 3) ≤ G.lifetime)
    (v : V) :
    DirHasExplorationWithin G v
      (G.underlyingSimpleGraph.diam * Fintype.card V * (2 * Fintype.card V - 3)) := by
  have hfreq : G.IsFrequent (G.underlyingSimpleGraph.diam * Fintype.card V) :=
    fun _ _ huv => broadcast_arcFrequency_le_diam_mul_card G hb hne hconn huv
  exact weakly_f_symmetric_directed_exploration G hb.1 hconn hfreq hlife v

/-! ### Always-Connected Broadcast Networks: Local Bound and Lemma 593 Refutation -/

/-- In an always-connected broadcast network with at least two vertices, no vertex `v` can remain
inactive for `Δ(v) + 1` consecutive timesteps. -/
theorem always_connected_broadcast_not_inactive_run_succ_degree {V : Type*} [Fintype V]
    (G : DirTemporalGraph V) [DecidableRel G.underlyingSimpleGraph.Adj]
    (hacb : IsAlwaysConnectedBroadcastNetwork G) (hn : 2 ≤ Fintype.card V) (v : V) :
    ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i v)
        (G.underlyingSimpleGraph.degree v + 1) := by
  classical
  rintro ⟨a, ha_le, hinact⟩
  have hb := hacb.1
  have hwc := hacb.2
  set d := G.underlyingSimpleGraph.degree v
  have hcv0 : countIn G v a (a + (d + 1)) = 0 := by
    unfold countIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨h1, h2, hact⟩
    exact hinact i h1 h2 hact
  let I : Finset (Fin G.lifetime) :=
    Finset.univ.filter (fun i : Fin G.lifetime => a ≤ i.val ∧ i.val < a + (d + 1))
  have hI_card : I.card = d + 1 := by
    rw [← Finset.card_range (d + 1)]
    refine Finset.card_bij (fun (i : Fin G.lifetime) _ => i.val - a) ?_ ?_ ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro k hk
      have hk_lt : k < d + 1 := Finset.mem_range.mp hk
      exact ⟨⟨a + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
  have hcover : I ⊆ (G.underlyingSimpleGraph.neighborFinset v).biUnion (fun x =>
      Finset.univ.filter (fun i : Fin G.lifetime =>
        a ≤ i.val ∧ i.val < a + (d + 1) ∧ broadcastActive G i x)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hvw_ne⟩ := exists_ne v
    obtain ⟨p⟩ := hwc i v w
    cases p with
    | nil => exact absurd rfl hvw_ne
    | cons hadj _tail =>
      rename_i x
      have hx_nb : G.underlyingSimpleGraph.Adj v x :=
        G.weakSnapshot_le_underlyingSimpleGraph hb.1 i hadj
      have hact_x : broadcastActive G i x := by
        rcases hadj.2 with hdir | hrev
        · exact absurd ⟨x, hdir⟩ (hinact i h1 h2)
        · exact ⟨v, hrev⟩
      exact Finset.mem_biUnion.mpr ⟨x, (G.underlyingSimpleGraph.mem_neighborFinset v x).mpr hx_nb,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hact_x⟩⟩
  have hle_sum : I.card ≤
      ∑ x ∈ G.underlyingSimpleGraph.neighborFinset v, countIn G x a (a + (d + 1)) := by
    calc I.card
        ≤ ((G.underlyingSimpleGraph.neighborFinset v).biUnion (fun x =>
            Finset.univ.filter (fun i : Fin G.lifetime =>
              a ≤ i.val ∧ i.val < a + (d + 1) ∧ broadcastActive G i x))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ x ∈ G.underlyingSimpleGraph.neighborFinset v, countIn G x a (a + (d + 1)) :=
          Finset.card_biUnion_le
  have hsum_le :
      ∑ x ∈ G.underlyingSimpleGraph.neighborFinset v, countIn G x a (a + (d + 1)) ≤ d := by
    calc ∑ x ∈ G.underlyingSimpleGraph.neighborFinset v, countIn G x a (a + (d + 1))
        ≤ ∑ _x ∈ G.underlyingSimpleGraph.neighborFinset v, 1 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hvx := (G.underlyingSimpleGraph.mem_neighborFinset v x).mp hx
          have hcx := countIn_le_add_one_of_adj hb hvx a (a + (d + 1))
          omega
      _ = (G.underlyingSimpleGraph.neighborFinset v).card := by simp
      _ = d := G.underlyingSimpleGraph.card_neighborFinset_eq_degree (v := v)
  omega

/-- Valid local frequency bound for always-connected broadcast networks: every arc `(v, u)` of
`U(G)` has frequency at most `Δ(v) + 1`. -/
theorem always_connected_broadcast_arcFrequency_le_degree_add_one {V : Type*} [Fintype V]
    (G : DirTemporalGraph V) [DecidableRel G.underlyingSimpleGraph.Adj]
    (hacb : IsAlwaysConnectedBroadcastNetwork G) {v u : V} (hvu : G.underlyingGraph.Adj v u) :
    G.arcFrequency v u ≤ G.underlyingSimpleGraph.degree v + 1 := by
  have hb := hacb.1
  have hvu_s : G.underlyingSimpleGraph.Adj v u :=
    (G.underlyingSimpleGraph_adj_iff hb.1 hb.2.1 v u).mpr hvu
  have hn : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨v, u, hvu_s.ne⟩⟩
    exact Fintype.one_lt_card
  apply G.arcFrequency_le_of_isArcFrequent hvu
  rw [G.isArcFrequent_iff_not_hasInactiveRun]
  refine ⟨by omega, ?_⟩
  intro hrun
  apply always_connected_broadcast_not_inactive_run_succ_degree G hacb hn v
  rcases hrun with ⟨a, ha_le, hinact⟩
  exact ⟨a, ha_le, fun i h1 h2 hact => hinact i h1 h2 ((hb.adj_iff_broadcastActive hvu_s).mpr hact)⟩

/-! ### Case-2 Refutation of Lemma `lem:degree_and_frequency_broadcast` (`main.tex:593`) -/

private def pawAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

/-- The 4-vertex paw graph (`0 - 1`, triangle `1 - 2 - 3 - 1`), with `minDegree = 1`. -/
private def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := pawAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private def pawActive (t : Fin 11) (v : Fin 4) : Bool :=
  if t.val < 9 then
    if t.val % 2 = 0 then (v == 0 || v == 2) else (v == 1 || v == 3)
  else if t.val = 9 then
    (v == 1)
  else
    (v == 0 || v == 3)

/-- Explicit 4-vertex always-connected broadcast network of lifetime `11` refuting Lemma
`lem:degree_and_frequency_broadcast` (`main.tex:593`): vertex `0` has degree `δ = 1`, while vertex
`3` is active at `t = 7` and `t = 10` and inactive at `t = 8, 9`, giving
`f_{(3, 1)} ≥ 3 > δ + 1`. -/
private def pawBroadcastGraph : DirTemporalGraph (Fin 4) where
  lifetime := 11
  snapshot t := { Adj := fun u v => pawActive t u = true ∧ pawGraph.Adj u v }

private theorem pawBroadcastGraph_underlyingSimpleGraph :
    pawBroadcastGraph.underlyingSimpleGraph = pawGraph := by
  ext u v
  change (u ≠ v ∧
    (∃ t : Fin 11, pawActive t u = true ∧ pawAdj u v = true) ∧
    (∃ t : Fin 11, pawActive t v = true ∧ pawAdj v u = true)) ↔ pawAdj u v = true
  revert u v
  decide

private theorem pawBroadcastGraph_isAlwaysConnectedBroadcastNetwork :
    IsAlwaysConnectedBroadcastNetwork pawBroadcastGraph := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    change (∃ t : Fin 11, pawActive t u = true ∧ pawAdj u v = true) ↔
      (∃ t : Fin 11, pawActive t v = true ∧ pawAdj v u = true)
    revert u v
    decide
  · change ∀ (t : Fin 11) (v : Fin 4), ¬ (pawActive t v = true ∧ pawAdj v v = true)
    decide
  · intro t v
    rw [pawBroadcastGraph_underlyingSimpleGraph]
    revert t v
    change ∀ (t : Fin 11) (v : Fin 4),
      (∀ u : Fin 4, pawAdj v u = true → pawActive t v = true ∧ pawAdj v u = true) ∨
      (∀ u : Fin 4, pawAdj v u = true → ¬ (pawActive t v = true ∧ pawAdj v u = true))
    decide
  · change ∀ (t₁ t₂ : Fin 11), t₁ < t₂ → ∀ u v : Fin 4,
      pawActive t₁ v = true ∧ pawAdj v u = true →
      pawActive t₂ v = true ∧ pawAdj v u = true →
      ∃ s : Fin 11, t₁.val ≤ s.val ∧ s.val < t₂.val ∧
        pawActive s u = true ∧ pawAdj u v = true
    decide
  · intro t
    have h2 : ∀ (t' : Fin 11) (v : Fin 4), v = 1 ∨
        (1 ≠ v ∧ ((pawActive t' 1 = true ∧ pawAdj 1 v = true) ∨
          (pawActive t' v = true ∧ pawAdj v 1 = true))) ∨
        ∃ x : Fin 4,
          (1 ≠ x ∧ ((pawActive t' 1 = true ∧ pawAdj 1 x = true) ∨
            (pawActive t' x = true ∧ pawAdj x 1 = true))) ∧
          (x ≠ v ∧ ((pawActive t' x = true ∧ pawAdj x v = true) ∨
            (pawActive t' v = true ∧ pawAdj v x = true))) := by
      decide
    have hreach1 : ∀ v : Fin 4, (pawBroadcastGraph.weakSnapshot t).Reachable 1 v := by
      intro v
      rcases h2 t v with rfl | h1v | ⟨x, h1x, hxv⟩
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h1v
      · exact (SimpleGraph.Adj.reachable h1x).trans (SimpleGraph.Adj.reachable hxv)
    exact ⟨fun u v => (hreach1 u).symm.trans (hreach1 v)⟩

private theorem pawBroadcastGraph_hasNonemptySnapshots :
    pawBroadcastGraph.HasNonemptySnapshots := by
  change ∀ (t : Fin 11), ∃ u v : Fin 4, pawActive t u = true ∧ pawAdj u v = true
  decide

private theorem pawBroadcastGraph_adj_31 :
    pawBroadcastGraph.underlyingGraph.Adj 3 1 :=
  ⟨⟨7, by decide⟩, by change pawActive ⟨7, by decide⟩ 3 = true ∧ pawAdj 3 1 = true; decide⟩

private theorem pawBroadcastGraph_inact_31 :
    HasInactiveRun
      (fun t : Fin pawBroadcastGraph.lifetime => (pawBroadcastGraph.snapshot t).Adj 3 1) 2 := by
  refine ⟨8, by decide, fun i h1 h2 hact => ?_⟩
  change pawActive i 3 = true ∧ pawAdj 3 1 = true at hact
  have hi : i = ⟨8, by decide⟩ ∨ i = ⟨9, by decide⟩ := by
    have := i.isLt
    rcases (by omega : i.val = 8 ∨ i.val = 9) with h8 | h9
    · exact Or.inl (Fin.ext h8)
    · exact Or.inr (Fin.ext h9)
  rcases hi with rfl | rfl <;> exact absurd hact (by decide)

private theorem pawGraph_adj0_iff (v : Fin 4) : pawGraph.Adj 0 v ↔ v = 1 := by
  change pawAdj 0 v = true ↔ v = 1
  revert v
  decide

/-- **Case-2 Refutation of Lemma `lem:degree_and_frequency_broadcast` (`main.tex:593`)**:
There exists a finite, connected, always-connected broadcast network `G` with nonempty snapshots
and lifetime `(δ + 1) * (2 * n - 3) ≤ G.lifetime` containing an arc `(u, v)` of `U(G)` whose
frequency strictly exceeds `δ + 1` (even between two consecutive activations of `u`). -/
theorem degree_and_frequency_broadcast_refuted :
    ∃ G : DirTemporalGraph (Fin 4),
      G.HasNonemptySnapshots ∧
      IsAlwaysConnectedBroadcastNetwork G ∧
      G.underlyingSimpleGraph.Connected ∧
      ∀ [DecidableRel G.underlyingSimpleGraph.Adj],
        (G.underlyingSimpleGraph.minDegree + 1) * (2 * Fintype.card (Fin 4) - 3) ≤ G.lifetime ∧
        ∃ u v : Fin 4, G.underlyingGraph.Adj u v ∧
          G.underlyingSimpleGraph.minDegree + 1 < G.arcFrequency u v := by
  have hacb := pawBroadcastGraph_isAlwaysConnectedBroadcastNetwork
  have hconn : pawBroadcastGraph.underlyingSimpleGraph.Connected := by
    have h0 := hacb.2 ⟨0, by decide⟩
    exact ⟨fun u v => (h0 u v).mono (pawBroadcastGraph.weakSnapshot_le_underlyingSimpleGraph
      hacb.1.1 ⟨0, by decide⟩)⟩
  have hfreq_ge : 3 ≤ pawBroadcastGraph.arcFrequency 3 1 := by
    rw [DirTemporalGraph.arcFrequency_eq_scheduleFrequency]
    exact add_one_le_scheduleFrequency_of_hasInactiveRun pawBroadcastGraph_adj_31
      pawBroadcastGraph_inact_31
  refine ⟨pawBroadcastGraph, pawBroadcastGraph_hasNonemptySnapshots, hacb, hconn, ?_⟩
  intro _
  have hdeg0 : pawBroadcastGraph.underlyingSimpleGraph.degree 0 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : pawBroadcastGraph.underlyingSimpleGraph.neighborFinset 0 = {1} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
        pawBroadcastGraph_underlyingSimpleGraph]
      exact pawGraph_adj0_iff v
    rw [hnb, Finset.card_singleton]
  have hmin_le : pawBroadcastGraph.underlyingSimpleGraph.minDegree ≤ 1 := by
    rw [← hdeg0]
    exact SimpleGraph.minDegree_le_degree _ _
  refine ⟨?_, 3, 1, pawBroadcastGraph_adj_31, by omega⟩
  rw [Fintype.card_fin]
  change (pawBroadcastGraph.underlyingSimpleGraph.minDegree + 1) * 5 ≤ 11
  omega

/-! ### Direct Proof of Theorem `thm:always_connected_broadcasts` (`main.tex:603`) -/

/-- **Counting Lemma**: If vertex `u` has no inactive run of length `d + 1`, then for every
`t ≤ G.lifetime`:
1. `t ≤ Φ(u, t) * (d + 1) + d`, and
2. if `1 ≤ t` and `u` is active at `t - 1`, then `t ≤ Φ(u, t) * (d + 1)`. -/
private theorem time_le_of_not_inactive_run {V : Type*} (G : DirTemporalGraph V) (u : V) {d : ℕ}
    (hgap : ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i u) (d + 1)) :
    ∀ t ≤ G.lifetime,
      t ≤ activationCount G u t * (d + 1) + d ∧
      (∀ (ht1 : 1 ≤ t) (ht : t ≤ G.lifetime),
        broadcastActive G ⟨t - 1, by omega⟩ u → t ≤ activationCount G u t * (d + 1)) := by
  have hmain : ∀ (t : ℕ) (ht : t ≤ G.lifetime),
      ∃ r : ℕ, r ≤ d ∧ r ≤ t ∧
        t ≤ activationCount G u t * (d + 1) + r ∧
        (∀ (j : ℕ), t - r ≤ j → ∀ (hj : j < t), ¬ broadcastActive G ⟨j, by omega⟩ u) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨0, Nat.zero_le _, le_refl _, by simp [activationCount_zero], fun j _ hlt => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨r, hrd, hrt, hle, htr⟩ := ih (by omega)
      by_cases hact : broadcastActive G ⟨t, by omega⟩ u
      · refine ⟨0, Nat.zero_le _, Nat.zero_le _, ?_, fun j h1 h2 => by omega⟩
        rw [activationCount_succ_active G u (by omega) hact]
        nlinarith
      · have hr_lt : r < d := by
          by_contra hge
          have hrd_eq : r = d := by omega
          apply hgap
          refine ⟨t - d, by omega, fun i h1 h2 hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i.val < t + 1) with hlt | heq
          · have hi_eq : i = ⟨i.val, by omega⟩ := rfl
            exact htr i.val (by omega) hlt (hi_eq ▸ hi)
          · have hi_eq : i = ⟨t, by omega⟩ := Fin.ext heq
            exact hact (hi_eq ▸ hi)
        refine ⟨r + 1, by omega, by omega, ?_, fun j h1 h2 hj => ?_⟩
        · rw [activationCount_succ_inactive G u (by omega) hact]
          omega
        · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
          · exact htr j (by omega) hlt hj
          · exact hact hj
  intro t ht
  obtain ⟨r, hrd, _, hle, htr⟩ := hmain t ht
  refine ⟨by omega, fun ht1 _ hact => ?_⟩
  have hr0 : r = 0 := by
    by_contra hne
    exact htr (t - 1) (by omega) (by omega) hact
  omega

/-- Helper: if `u` has max inactive gap `≤ d_u`, `T` is a connected spanning subgraph of `U(G)`,
`Φ(x, t) ≤ k`, and `(k + T.dist x u) * (d_u + 1) + d_u < G.lifetime`, then `x` must be active at
some timestep `i ≥ t`. -/
private theorem exists_active_of_potential_lt {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {T : SimpleGraph V} (hT_le : T ≤ G.underlyingSimpleGraph)
    (hT_conn : T.Connected) {u : V} {du : ℕ}
    (hgap : ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i u) (du + 1))
    {x : V} {k t : ℕ} (ht : t ≤ G.lifetime) (hΦ : activationCount G x t ≤ k)
    (hbound : (k + T.dist x u) * (du + 1) + du < G.lifetime) :
    ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i x := by
  by_contra hnone
  push Not at hnone
  have hΦ_all : activationCount G x G.lifetime = activationCount G x t :=
    activationCount_eq_of_inactive_range G x ht (fun i h1 _ => hnone i h1)
  have hΦ_u : activationCount G u G.lifetime ≤ k + T.dist x u := by
    have h1 := activationCount_le_add_dist_subgraph hb hT_le hT_conn G.lifetime x u
    omega
  have hcnt := (time_le_of_not_inactive_run G u hgap G.lifetime (le_refl _)).1
  have hmul : activationCount G u G.lifetime * (du + 1) ≤ (k + T.dist x u) * (du + 1) :=
    Nat.mul_le_mul_right (du + 1) hΦ_u
  omega

/-- **Greedy Walk Lifting with Monotone Potential Invariant**: Given a static walk `p : T.Walk v₀ w`
in a spanning subgraph `T ≤ U(G)` of a broadcast network `G`, if whenever `k < p.length` and
`Φ(p.getVert k, t) ≤ k` there exists an active timestep `i ≥ t` for `p.getVert k`, then `p` lifts
greedily to a `DirTemporalWalk G v₀` ending at some time `t ≤ G.lifetime` with `Φ(w, t) ≤ p.length`,
and when `0 < p.length`, `1 ≤ t`, `p.getVert (p.length - 1)` is active at `t - 1`, and
`Φ(p.getVert (p.length - 1), t) ≤ p.length`. -/
private theorem greedy_lift_walk_potential {V : Type*} {G : DirTemporalGraph V}
    (hb : IsBroadcastNetwork G) {T : SimpleGraph V} (hT_le : T ≤ G.underlyingSimpleGraph)
    {v₀ stop : V} (p : T.Walk v₀ stop)
    (hstep_ex : ∀ (k : ℕ), k < p.length → ∀ (t : ℕ), t ≤ G.lifetime →
      activationCount G (p.getVert k) t ≤ k →
      ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i (p.getVert k)) :
    ∃ (w : DirTemporalWalk G v₀) (t : ℕ),
      t ≤ G.lifetime ∧
      w.length ≤ t ∧
      (∀ x ∈ p.support, w.Visited x) ∧
      activationCount G stop t ≤ p.length ∧
      (0 < p.length →
        1 ≤ t ∧
        ∃ ht : t - 1 < G.lifetime,
          broadcastActive G ⟨t - 1, ht⟩ (p.getVert (p.length - 1)) ∧
          activationCount G (p.getVert (p.length - 1)) t ≤ p.length) := by
  classical
  have hprefix : ∀ k ≤ p.length,
      ∃ (steps : List (TemporalStep V G.lifetime)) (t : ℕ),
        t ≤ G.lifetime ∧
        steps.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time) ∧
        (∀ s ∈ steps.head?, s.src = v₀) ∧
        (∀ s ∈ steps, (G.snapshot s.time).Adj s.src s.dst) ∧
        (∀ s ∈ steps, s.time.val < t) ∧
        (∀ j ≤ k, p.getVert j = v₀ ∨ ∃ s ∈ steps, s.src = p.getVert j ∨ s.dst = p.getVert j) ∧
        activationCount G (p.getVert k) t ≤ k ∧
        (k = 0 → steps = []) ∧
        (0 < k → 1 ≤ t ∧
          ∃ s_last ∈ steps.getLast?,
            s_last.src = p.getVert (k - 1) ∧
            s_last.dst = p.getVert k ∧
            s_last.time.val + 1 = t ∧
            broadcastActive G s_last.time (p.getVert (k - 1)) ∧
            activationCount G (p.getVert (k - 1)) t ≤ k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], 0, Nat.zero_le _, List.isChain_nil, by simp, by simp, by simp, ?_, ?_,
        fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact Or.inl p.getVert_zero
      · simp [activationCount_zero]
    | succ k ih =>
      intro hk_le
      obtain ⟨steps, t, ht_le, hchain, hhead, hact, hlt_t, hvis, hΦk, hnil0, hlast⟩ :=
        ih (by omega)
      have hk_lt : k < p.length := by omega
      obtain ⟨i₀, hi0_ge, hi0_act⟩ := hstep_ex k hk_lt t ht_le hΦk
      have hex_nat : ∃ j : ℕ, t ≤ j ∧ ∃ hj : j < G.lifetime,
          broadcastActive G ⟨j, hj⟩ (p.getVert k) :=
        ⟨i₀.val, hi0_ge, i₀.isLt, hi0_act⟩
      set j := Nat.find hex_nat
      obtain ⟨hj_ge, hj_lt, hj_act⟩ := Nat.find_spec hex_nat
      change t ≤ j at hj_ge
      let idx : Fin G.lifetime := ⟨j, hj_lt⟩
      have hj_act' : broadcastActive G idx (p.getVert k) := hj_act
      have hno_between : ∀ i : Fin G.lifetime, t ≤ i.val → i.val < j →
          ¬ broadcastActive G i (p.getVert k) := by
        intro i hi1 hi2 hi_act
        exact Nat.find_min hex_nat hi2 ⟨hi1, i.isLt, hi_act⟩
      have hΦk_j : activationCount G (p.getVert k) j = activationCount G (p.getVert k) t :=
        activationCount_eq_of_inactive_range G (p.getVert k) hj_ge hno_between
      have hΦk_succ : activationCount G (p.getVert k) (j + 1) ≤ k + 1 := by
        rw [activationCount_succ_active G (p.getVert k) hj_lt hj_act', hΦk_j]
        omega
      have hadj_T : T.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
      have hadj_U : G.underlyingSimpleGraph.Adj (p.getVert k) (p.getVert (k + 1)) :=
        hT_le hadj_T
      have hΦk1_succ : activationCount G (p.getVert (k + 1)) (j + 1) ≤ k + 1 := by
        have hpot := activationCount_le_of_active_last hb hadj_U (t := j + 1) (by omega)
          (by omega) (by simpa using hj_act')
        omega
      let s_new : TemporalStep V G.lifetime := ⟨p.getVert k, p.getVert (k + 1), idx⟩
      have hs_new_act : (G.snapshot s_new.time).Adj s_new.src s_new.dst :=
        (hb.adj_iff_broadcastActive hadj_U).mpr hj_act'
      have hchain' : (steps ++ [s_new]).IsChain
          (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time) := by
        cases k with
        | zero =>
          rw [hnil0 rfl, List.nil_append]
          exact List.isChain_singleton s_new
        | succ k' =>
          obtain ⟨_, s_last, hsl_mem, _, hsl_dst, hsl_t, _, _⟩ := hlast (Nat.succ_pos k')
          rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton s_new, fun a ha b hb_hd => ?_⟩
          have ha_eq : a = s_last := Option.some.inj (ha.symm.trans hsl_mem)
          have hb_eq : b = s_new := (by simpa using hb_hd : s_new = b).symm
          subst ha_eq; subst hb_eq
          refine ⟨hsl_dst, Fin.lt_def.mpr (by dsimp only [s_new, idx]; omega)⟩
      have hhead' : ∀ s ∈ (steps ++ [s_new]).head?, s.src = v₀ := by
        cases k with
        | zero =>
          rw [hnil0 rfl, List.nil_append]
          intro s hs
          have hs_eq : s = s_new := (by simpa using hs : s_new = s).symm
          subst hs_eq
          exact p.getVert_zero
        | succ k' =>
          obtain ⟨_, s_last, hsl_mem, _⟩ := hlast (Nat.succ_pos k')
          have hne : steps ≠ [] := fun h => by simp [h] at hsl_mem
          rw [List.head?_append_of_ne_nil _ hne]
          exact hhead
      have hact' : ∀ s ∈ steps ++ [s_new], (G.snapshot s.time).Adj s.src s.dst := by
        intro s hs
        rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact hact s hs
        · exact hs_new_act
      have hlt_t' : ∀ s ∈ steps ++ [s_new], s.time.val < j + 1 := by
        intro s hs
        rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · have := hlt_t s hs; omega
        · dsimp only [s_new, idx]; omega
      have hvis' : ∀ r ≤ k + 1, p.getVert r = v₀ ∨
          ∃ s ∈ steps ++ [s_new], s.src = p.getVert r ∨ s.dst = p.getVert r := by
        intro r hr
        rcases Nat.le_succ_iff.mp hr with hr_le | rfl
        · rcases hvis r hr_le with h0 | ⟨s, hs, hsd⟩
          · exact Or.inl h0
          · exact Or.inr ⟨s, List.mem_append_left _ hs, hsd⟩
        · exact Or.inr ⟨s_new, List.mem_append_right _ (List.mem_singleton_self _), Or.inr rfl⟩
      refine ⟨steps ++ [s_new], j + 1, by omega, hchain', hhead', hact', hlt_t', hvis',
        hΦk1_succ, fun h => by omega, fun _ => ⟨by omega, s_new, by simp, rfl, rfl, rfl,
          hj_act', hΦk_succ⟩⟩
  obtain ⟨steps, t, ht_le, hchain, hhead, hact, hlt_t, hvis, hΦ_end, _, hlast⟩ :=
    hprefix p.length (le_refl _)
  let w : DirTemporalWalk G v₀ := {
    steps := steps
    chain := hchain
    start_eq := hhead
    active := hact
  }
  have hw_len : w.length ≤ t := w.length_le_of_forall_time_lt hlt_t
  have hw_vis : ∀ x ∈ p.support, w.Visited x := by
    intro x hx
    obtain ⟨j, rfl, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact hvis j hj_le
  have hΦ_stop : activationCount G stop t ≤ p.length := by
    simpa only [SimpleGraph.Walk.getVert_length] using hΦ_end
  refine ⟨w, t, ht_le, hw_len, hw_vis, hΦ_stop, fun hpos => ?_⟩
  obtain ⟨ht1, s_last, _, _, _, hsl_t, hsl_act, hsl_Φ⟩ := hlast hpos
  have ht_sub_lt : t - 1 < G.lifetime := by omega
  have htime_eq : s_last.time = ⟨t - 1, ht_sub_lt⟩ := Fin.ext (by dsimp only; omega)
  exact ⟨ht1, ht_sub_lt, htime_eq ▸ hsl_act, hsl_Φ⟩

/-- **Theorem `thm:always_connected_broadcasts` (`main.tex:603`)**:
Every always-connected broadcast network `G` on `n` vertices with lifetime
`(δ + 1) * (2 * n - 3) ≤ G.lifetime` (where `δ = U(G).minDegree`) can be explored from every
starting vertex `v₀` in at most `(δ + 1) * (2 * n - 3)` timesteps.

Proved directly and unconditionally via the monotone activation potential `Φ(v, t)`, bypassing the
refuted intermediate Lemma `lem:degree_and_frequency_broadcast`. -/
theorem always_connected_broadcast_exploration {V : Type*} [Fintype V] (G : DirTemporalGraph V)
    [DecidableRel G.underlyingSimpleGraph.Adj]
    (hacb : IsAlwaysConnectedBroadcastNetwork G)
    (hlife : (G.underlyingSimpleGraph.minDegree + 1) * (2 * Fintype.card V - 3) ≤ G.lifetime)
    (v₀ : V) :
    DirHasExplorationWithin G v₀
      ((G.underlyingSimpleGraph.minDegree + 1) * (2 * Fintype.card V - 3)) := by
  let U := G.underlyingSimpleGraph
  set n := Fintype.card V
  set δ := G.underlyingSimpleGraph.minDegree
  have hlife' : (δ + 1) * (2 * n - 3) ≤ G.lifetime := hlife
  change DirHasExplorationWithin G v₀ ((δ + 1) * (2 * n - 3))
  by_cases hn1 : n ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    refine ⟨DirTemporalWalk.nil G v₀, ?_, Nat.zero_le _⟩
    intro x
    exact Or.inl (Subsingleton.elim x v₀)
  · have hn2 : 2 ≤ n := by omega
    have hlife_pos : 1 ≤ G.lifetime := by
      have h1 : 1 ≤ δ + 1 := by omega
      have h2 : 1 ≤ 2 * n - 3 := by omega
      have h3 := Nat.mul_le_mul h1 h2
      omega
    have hb := hacb.1
    have : Nonempty V := ⟨v₀⟩
    have hconn : U.Connected := by
      have h0 := hacb.2 ⟨0, by omega⟩
      exact ⟨fun a b => (h0 a b).mono (G.weakSnapshot_le_underlyingSimpleGraph hb.1 ⟨0, by omega⟩)⟩
    obtain ⟨vstar, hvstar_deg⟩ := U.exists_minimal_degree_vertex
    have hδ_eq : δ = U.degree vstar := hvstar_deg
    have hvstar_gap :
        ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i vstar) (δ + 1) := by
      have h := always_connected_broadcast_not_inactive_run_succ_degree G hacb hn2 vstar
      rwa [← hδ_eq] at h
    have hδ_pos : 1 ≤ δ := by
      rw [hδ_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hne_w⟩ := exists_ne vstar
      obtain ⟨p⟩ := hconn vstar w
      cases p with
      | nil => exact absurd rfl hne_w
      | cons hadj _tail =>
        rename_i x
        exact Finset.card_pos.mpr ⟨x, (U.mem_neighborFinset vstar x).mpr hadj⟩
    classical
    by_cases hv0_eq : v₀ = vstar
    · -- Case A: starting at a minimum-degree vertex `v₀ = vstar`.
      subst hv0_eq
      obtain ⟨T, hT_mst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (0 : ℕ))
      have hT_le : T ≤ U := hT_mst.1.1
      have hT_tree : T.IsTree := hT_mst.1.2
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := hT_tree.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ w : V, v₀ ≠ w ∧ IsLeaf T w := by
        by_cases h1 : v₀ = a
        · exact ⟨b, h1 ▸ hab, (isLeaf_iff_degree_eq_one (G := T) b).mpr hb_deg⟩
        · exact ⟨a, h1, (isLeaf_iff_degree_eq_one (G := T) a).mpr ha_deg⟩
      obtain ⟨w, hvw, hleaf_w⟩ := hex_leaf
      obtain ⟨p, hsupp, _, hplen, hno_early_fn⟩ := exists_tree_exploring_walk_to hT_tree v₀ w
      have hno_early : ∀ i < p.length, p.getVert i ≠ w := hno_early_fn hvw hleaf_w
      have hstep_ex : ∀ k < p.length, ∀ t ≤ G.lifetime,
          activationCount G (p.getVert k) t ≤ k →
          ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i (p.getVert k) := by
        intro k hk t ht hΦ
        have hbd := tree_dist_leaf_bound hT_tree hvw hleaf_w hplen hno_early hk
        rw [SimpleGraph.dist_comm] at hbd
        have hlt_life : (k + T.dist (p.getVert k) v₀) * (δ + 1) + δ < G.lifetime := by
          have h1 : (k + T.dist (p.getVert k) v₀) * (δ + 1) ≤ (2 * n - 4) * (δ + 1) :=
            Nat.mul_le_mul_right (δ + 1) hbd
          have h2 : (2 * n - 4) * (δ + 1) + (δ + 1) = (δ + 1) * (2 * n - 3) := by
            have heq : 2 * n - 4 + 1 = 2 * n - 3 := by omega
            calc (2 * n - 4) * (δ + 1) + (δ + 1)
                = (2 * n - 4 + 1) * (δ + 1) := by ring
              _ = (2 * n - 3) * (δ + 1) := by rw [heq]
              _ = (δ + 1) * (2 * n - 3) := Nat.mul_comm _ _
          omega
        exact exists_active_of_potential_lt hb hT_le hT_tree.connected hvstar_gap ht hΦ hlt_life
      obtain ⟨walk, t, ht_le, hw_len, hw_vis, _, hpos_fn⟩ :=
        greedy_lift_walk_potential hb hT_le p hstep_ex
      have hdist_pos : 1 ≤ T.dist v₀ w := by
        have hne0 : T.dist v₀ w ≠ 0 := by
          intro h0
          rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
          · exact hvw rfl
          · exact hnr (hT_tree.connected v₀ w)
        omega
      have hp_pos : 0 < p.length := by
        have : T.dist v₀ w ≤ p.length := T.dist_le p
        omega
      obtain ⟨ht1, ht_sub, hact_z, hΦ_z⟩ := hpos_fn hp_pos
      set z := p.getVert (p.length - 1)
      have hzw_adj : T.Adj z w := by
        have h1 := p.adj_getVert_succ (i := p.length - 1) (by omega)
        have heq : p.length - 1 + 1 = p.length := by omega
        rwa [heq, p.getVert_length] at h1
      obtain ⟨z', hz'w, hz'_uniq⟩ := hleaf_w
      have hzz' : z = z' := hz'_uniq z hzw_adj.symm
      have hdist_vw : T.dist v₀ w = T.dist v₀ z + 1 :=
        hzz' ▸ dist_leaf_eq_add_one hT_tree.connected hvw hz'_uniq hz'w
      have ht_bound : t ≤ (δ + 1) * (2 * n - 3) := by
        by_cases hd1 : T.dist v₀ w = 1
        · have hdz0 : T.dist v₀ z = 0 := by omega
          have hz_eq : z = v₀ := by
            rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hdz0 with hEq | hnr
            · exact hEq.symm
            · exact absurd (hT_tree.connected v₀ z) hnr
          have hcnt2 := (time_le_of_not_inactive_run G v₀ hvstar_gap t ht_le).2 ht1 ht_le
            (hz_eq ▸ hact_z)
          have hΦ_v0 : activationCount G v₀ t ≤ 2 * n - 3 := by
            rw [← hz_eq]
            omega
          calc t
              ≤ activationCount G v₀ t * (δ + 1) := hcnt2
            _ ≤ (2 * n - 3) * (δ + 1) := Nat.mul_le_mul_right (δ + 1) hΦ_v0
            _ = (δ + 1) * (2 * n - 3) := Nat.mul_comm _ _
        · have hdz_pos : 1 ≤ T.dist v₀ z := by omega
          have hex_u₁ : ∃ u₁ : V, T.Adj z u₁ ∧ T.dist u₁ v₀ ≤ T.dist v₀ w - 2 := by
            obtain ⟨q, hq_len⟩ := (hT_tree.connected z v₀).exists_walk_length_eq_dist
            have hq_pos : 1 ≤ q.length := by rw [hq_len, SimpleGraph.dist_comm]; omega
            have hstep : ∀ {a b : V} (r : T.Walk a b), 1 ≤ r.length →
                ∃ u₁ : V, T.Adj a u₁ ∧ T.dist u₁ b + 1 ≤ r.length := by
              intro a b r hr
              cases r with
              | nil => simp at hr
              | cons h r' =>
                rename_i u₁
                exact ⟨u₁, h, by
                  have := T.dist_le r'; simp only [SimpleGraph.Walk.length_cons]; omega⟩
            obtain ⟨u₁, hzu₁, hdu₁⟩ := hstep q hq_pos
            rw [hq_len, SimpleGraph.dist_comm (u := z) (v := v₀)] at hdu₁
            exact ⟨u₁, hzu₁, by omega⟩
          obtain ⟨u₁, hzu₁, hdu₁_le⟩ := hex_u₁
          have hΦ_u₁ : activationCount G u₁ t ≤ p.length := by
            have hpot := activationCount_le_of_active_last hb (hT_le hzu₁) ht1 ht_le hact_z
            omega
          have hΦ_v0 : activationCount G v₀ t ≤ 2 * n - 4 := by
            have htri := activationCount_le_add_dist_subgraph hb hT_le hT_tree.connected t u₁ v₀
            omega
          have hcnt1 := (time_le_of_not_inactive_run G v₀ hvstar_gap t ht_le).1
          have h1 : activationCount G v₀ t * (δ + 1) ≤ (2 * n - 4) * (δ + 1) :=
            Nat.mul_le_mul_right (δ + 1) hΦ_v0
          have h2 : (2 * n - 4) * (δ + 1) + (δ + 1) = (δ + 1) * (2 * n - 3) := by
            have heq : 2 * n - 4 + 1 = 2 * n - 3 := by omega
            calc (2 * n - 4) * (δ + 1) + (δ + 1)
                = (2 * n - 4 + 1) * (δ + 1) := by ring
              _ = (2 * n - 3) * (δ + 1) := by rw [heq]
              _ = (δ + 1) * (2 * n - 3) := Nat.mul_comm _ _
          omega
      exact ⟨walk, fun x => hw_vis x (hsupp x), le_trans hw_len ht_bound⟩
    · -- Case B: `v₀ ≠ vstar` — apply Bridge-or-Spanning-Tree Dichotomy.
      rcases exists_spanningTree_dist_ge_two_or_bridge hconn hv0_eq with
        ⟨T, ⟨hT_le, hT_tree⟩, hdist2⟩ | ⟨hadj_br, hbr⟩
      · -- Subcase B1: there exists a spanning tree `T` with `2 ≤ T.dist v₀ vstar`.
        obtain ⟨p, hsupp, _, hplen, _⟩ := exists_tree_exploring_walk_to hT_tree v₀ vstar
        have hplen_le : p.length ≤ 2 * n - 4 := by omega
        have hstep_ex : ∀ k < p.length, ∀ t ≤ G.lifetime,
            activationCount G (p.getVert k) t ≤ k →
            ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i (p.getVert k) := by
          intro k hk t ht hΦ
          have hbd := walk_index_add_dist_target_le p (le_of_lt hk)
          have hlt_life : (k + T.dist (p.getVert k) vstar) * (δ + 1) + δ < G.lifetime := by
            have h1 : (k + T.dist (p.getVert k) vstar) * (δ + 1) ≤ (2 * n - 4) * (δ + 1) :=
              Nat.mul_le_mul_right (δ + 1) (by omega)
            have h2 : (2 * n - 4) * (δ + 1) + (δ + 1) = (δ + 1) * (2 * n - 3) := by
              have heq : 2 * n - 4 + 1 = 2 * n - 3 := by omega
              calc (2 * n - 4) * (δ + 1) + (δ + 1)
                  = (2 * n - 4 + 1) * (δ + 1) := by ring
                _ = (2 * n - 3) * (δ + 1) := by rw [heq]
                _ = (δ + 1) * (2 * n - 3) := Nat.mul_comm _ _
            omega
          exact exists_active_of_potential_lt hb hT_le hT_tree.connected hvstar_gap ht hΦ hlt_life
        obtain ⟨walk, t, ht_le, hw_len, hw_vis, hΦ_stop, _⟩ :=
          greedy_lift_walk_potential hb hT_le p hstep_ex
        have hcnt1 := (time_le_of_not_inactive_run G vstar hvstar_gap t ht_le).1
        have h1 : activationCount G vstar t * (δ + 1) ≤ (2 * n - 4) * (δ + 1) :=
          Nat.mul_le_mul_right (δ + 1) (by omega)
        have h2 : (2 * n - 4) * (δ + 1) + (δ + 1) = (δ + 1) * (2 * n - 3) := by
          have heq : 2 * n - 4 + 1 = 2 * n - 3 := by omega
          calc (2 * n - 4) * (δ + 1) + (δ + 1)
              = (2 * n - 4 + 1) * (δ + 1) := by ring
            _ = (2 * n - 3) * (δ + 1) := by rw [heq]
            _ = (δ + 1) * (2 * n - 3) := Nat.mul_comm _ _
        exact ⟨walk, fun x => hw_vis x (hsupp x), by omega⟩
      · -- Subcase B2: `s(v₀, vstar)` is a bridge of `U`.
        have hbr_not_reach : ¬ (U.deleteEdges {s(v₀, vstar)}).Reachable v₀ vstar :=
          SimpleGraph.isBridge_iff.mp hbr
        -- Every connected spanning subgraph `H ≤ U` must contain the bridge `{v₀, vstar}`.
        have hsub_bridge : ∀ H : SimpleGraph V, H ≤ U → H.Connected → H.Adj v₀ vstar := by
          intro H hH_le hH_conn
          by_contra hnot
          have hH_del : H ≤ U.deleteEdges {s(v₀, vstar)} := by
            intro x y hxy
            refine ⟨hH_le hxy, ?_⟩
            rintro ⟨hmem, _⟩
            change s(x, y) ∈ ({s(v₀, vstar)} : Set (Sym2 V)) at hmem
            rw [Set.mem_singleton_iff] at hmem
            rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot hxy
            · exact hnot hxy.symm
          exact hbr_not_reach ((hH_conn v₀ vstar).mono hH_del)
        -- Hence at every timestep `i`, either `v₀` or `vstar` is active.
        have hact_or : ∀ i : Fin G.lifetime,
            broadcastActive G i v₀ ∨ broadcastActive G i vstar := by
          intro i
          have hwi := hsub_bridge (G.weakSnapshot i)
            (G.weakSnapshot_le_underlyingSimpleGraph hb.1 i) (hacb.2 i)
          rcases hwi.2 with h1 | h2
          · exact Or.inl ⟨vstar, h1⟩
          · exact Or.inr ⟨v₀, h2⟩
        -- Therefore BOTH `v₀` and `vstar` have max inactive gap at most `1`.
        have hgap_v0 : ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i v₀) 2 := by
          rintro ⟨a, ha_le, hinact⟩
          have hn0 : ¬ broadcastActive G ⟨a, by omega⟩ v₀ :=
            hinact ⟨a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hn1 : ¬ broadcastActive G ⟨a + 1, by omega⟩ v₀ :=
            hinact ⟨a + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have ha0 : broadcastActive G ⟨a, by omega⟩ vstar :=
            (hact_or ⟨a, by omega⟩).resolve_left hn0
          have ha1 : broadcastActive G ⟨a + 1, by omega⟩ vstar :=
            (hact_or ⟨a + 1, by omega⟩).resolve_left hn1
          obtain ⟨s, hs1, hs2, hs_act⟩ := hb.sync_active hadj_br.symm
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)) ha0 ha1
          dsimp only at hs1 hs2
          have hs_eq : s = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hn0 (hs_eq ▸ hs_act)
        have hgap_vs :
            ¬ HasInactiveRun (fun i : Fin G.lifetime => broadcastActive G i vstar) 2 := by
          rintro ⟨a, ha_le, hinact⟩
          have hn0 : ¬ broadcastActive G ⟨a, by omega⟩ vstar :=
            hinact ⟨a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hn1 : ¬ broadcastActive G ⟨a + 1, by omega⟩ vstar :=
            hinact ⟨a + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have ha0 : broadcastActive G ⟨a, by omega⟩ v₀ :=
            (hact_or ⟨a, by omega⟩).resolve_right hn0
          have ha1 : broadcastActive G ⟨a + 1, by omega⟩ v₀ :=
            (hact_or ⟨a + 1, by omega⟩).resolve_right hn1
          obtain ⟨s, hs1, hs2, hs_act⟩ := hb.sync_active hadj_br
            (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a)) ha0 ha1
          dsimp only at hs1 hs2
          have hs_eq : s = ⟨a, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hn0 (hs_eq ▸ hs_act)
        obtain ⟨T, hT_mst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (0 : ℕ))
        have hT_le : T ≤ U := hT_mst.1.1
        have hT_tree : T.IsTree := hT_mst.1.2
        have hT_adj : T.Adj v₀ vstar := hsub_bridge T hT_le hT_tree.connected
        have hT_dist1 : T.dist v₀ vstar = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hT_adj
        obtain ⟨p, hsupp, _, hplen, hno_early_fn⟩ := exists_tree_exploring_walk_to hT_tree v₀ vstar
        have hplen_eq : p.length = 2 * n - 3 := by omega
        by_cases hδ1 : δ = 1
        · -- Subcase B2a: `δ = 1`, so `vstar` is a leaf of `T` with unique neighbor `v₀`.
          have hvs_uniq : ∀ x : V, T.Adj x vstar → x = v₀ := by
            intro x hxv
            have hx_mem : x ∈ U.neighborFinset vstar :=
              (U.mem_neighborFinset vstar x).mpr (hT_le hxv.symm)
            have hv0_mem : v₀ ∈ U.neighborFinset vstar :=
              (U.mem_neighborFinset vstar v₀).mpr hadj_br.symm
            have hcard1 : (U.neighborFinset vstar).card = 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, ← hδ_eq, hδ1]
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
            rw [hy, Finset.mem_singleton] at hx_mem hv0_mem
            exact hx_mem.trans hv0_mem.symm
          have hleaf_vs : IsLeaf T vstar := ⟨v₀, hT_adj.symm, fun y hy => hvs_uniq y hy.symm⟩
          have hno_early : ∀ i < p.length, p.getVert i ≠ vstar := hno_early_fn hv0_eq hleaf_vs
          have hstep_ex : ∀ k < p.length, ∀ t ≤ G.lifetime,
              activationCount G (p.getVert k) t ≤ k →
              ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i (p.getVert k) := by
            intro k hk t ht hΦ
            have hd_eq : T.dist (p.getVert k) vstar = T.dist (p.getVert k) v₀ + 1 :=
              dist_leaf_eq_add_one hT_tree.connected (hno_early k hk)
                (fun y hy => hvs_uniq y hy.symm) hT_adj.symm
            have hsuf := walk_index_add_dist_target_le p (le_of_lt hk)
            have hbd : k + T.dist (p.getVert k) v₀ ≤ 2 * n - 4 := by omega
            have hlt_life : (k + T.dist (p.getVert k) v₀) * 2 + 1 < G.lifetime := by
              rw [hδ1] at hlife'; omega
            exact exists_active_of_potential_lt hb hT_le hT_tree.connected hgap_v0 ht hΦ hlt_life
          obtain ⟨walk, t, ht_le, hw_len, hw_vis, _, hpos_fn⟩ :=
            greedy_lift_walk_potential hb hT_le p hstep_ex
          obtain ⟨ht1, _, hact_prev, hΦ_prev⟩ := hpos_fn (by omega)
          have hprev_eq : p.getVert (p.length - 1) = v₀ := by
            have hadj_last := p.adj_getVert_succ (i := p.length - 1) (by omega)
            have heq : p.length - 1 + 1 = p.length := by omega
            rw [heq, p.getVert_length] at hadj_last
            exact hvs_uniq _ hadj_last
          rw [hprev_eq] at hact_prev hΦ_prev
          have hcnt2 := (time_le_of_not_inactive_run G v₀ hgap_v0 t ht_le).2 ht1 ht_le hact_prev
          exact ⟨walk, fun x => hw_vis x (hsupp x), by rw [hδ1]; omega⟩
        · -- Subcase B2b: `δ ≥ 2`, so `n ≥ 3` and `(2n - 3) * 2 + 1 < (δ + 1) * (2n - 3)`.
          have hδ2 : 2 ≤ δ := by omega
          have hn3 : 3 ≤ n := by
            have hle_n : U.degree vstar < n := U.degree_lt_card_verts vstar
            omega
          have h2n3 : 3 ≤ 2 * n - 3 := by omega
          have hstep_ex : ∀ k < p.length, ∀ t ≤ G.lifetime,
              activationCount G (p.getVert k) t ≤ k →
              ∃ i : Fin G.lifetime, t ≤ i.val ∧ broadcastActive G i (p.getVert k) := by
            intro k hk t ht hΦ
            have hsuf := walk_index_add_dist_target_le p (le_of_lt hk)
            have hlt_life : (k + T.dist (p.getVert k) vstar) * 2 + 1 < G.lifetime := by
              have h3 : 3 * (2 * n - 3) ≤ (δ + 1) * (2 * n - 3) :=
                Nat.mul_le_mul_right (2 * n - 3) (by omega)
              omega
            exact exists_active_of_potential_lt hb hT_le hT_tree.connected hgap_vs ht hΦ hlt_life
          obtain ⟨walk, t, ht_le, hw_len, hw_vis, hΦ_stop, _⟩ :=
            greedy_lift_walk_potential hb hT_le p hstep_ex
          have hcnt1 := (time_le_of_not_inactive_run G vstar hgap_vs t ht_le).1
          have h3 : 3 * (2 * n - 3) ≤ (δ + 1) * (2 * n - 3) :=
            Nat.mul_le_mul_right (2 * n - 3) (by omega)
          exact ⟨walk, fun x => hw_vis x (hsupp x), by omega⟩

/-! ### Joint Non-Vacuity Witness for Section 4.3 Theorems -/

private def pawAltActive (t : Fin 40) (v : Fin 4) : Bool :=
  if t.val % 2 = 0 then (v == 0 || v == 2) else (v == 1 || v == 3)

private def pawAltBroadcastGraph : DirTemporalGraph (Fin 4) where
  lifetime := 40
  snapshot t := { Adj := fun u v => pawAltActive t u = true ∧ pawGraph.Adj u v }

private theorem pawAlt_even_odd_disjoint (v : Fin 4) :
    ¬ ((v == 0 || v == 2) = true ∧ (v == 1 || v == 3) = true) := by
  revert v; decide

private theorem pawAlt_even_or_odd (v : Fin 4) :
    (v == 0 || v == 2) = true ∨ (v == 1 || v == 3) = true := by
  revert v; decide

private theorem pawGraph_adj_01 : pawGraph.Adj 0 1 := by change pawAdj 0 1 = true; decide
private theorem pawGraph_adj_10 : pawGraph.Adj 1 0 := by change pawAdj 1 0 = true; decide
private theorem pawGraph_adj_21 : pawGraph.Adj 2 1 := by change pawAdj 2 1 = true; decide
private theorem pawGraph_adj_23 : pawGraph.Adj 2 3 := by change pawAdj 2 3 = true; decide
private theorem pawGraph_adj_1_all (v : Fin 4) : v = 1 ∨ pawGraph.Adj 1 v := by
  change v = 1 ∨ pawAdj 1 v = true; revert v; decide

/-- Joint non-vacuity witness on the 4-vertex paw graph (lifetime `40`, alternating `{0, 2}` and
`{1, 3}`) satisfying simultaneously all hypotheses of `broadcast_arcFrequency_le_diam_mul_card`,
`broadcast_exploration`, `always_connected_broadcast_arcFrequency_le_degree_add_one`, and
`always_connected_broadcast_exploration`. -/
theorem broadcast_hypotheses_nonvacuous :
    ∃ G : DirTemporalGraph (Fin 4),
      G.HasNonemptySnapshots ∧
      IsAlwaysConnectedBroadcastNetwork G ∧
      G.underlyingSimpleGraph.Connected ∧
      ∀ [DecidableRel G.underlyingSimpleGraph.Adj],
        G.underlyingSimpleGraph.diam * Fintype.card (Fin 4) * (2 * Fintype.card (Fin 4) - 3) ≤
          G.lifetime ∧
        (G.underlyingSimpleGraph.minDegree + 1) * (2 * Fintype.card (Fin 4) - 3) ≤ G.lifetime := by
  have hU : pawAltBroadcastGraph.underlyingSimpleGraph = pawGraph := by
    ext u v
    constructor
    · rintro ⟨_, ⟨_, _, hadj⟩, _⟩; exact hadj
    · intro hadj
      refine ⟨pawGraph.ne_of_adj hadj, ?_, ?_⟩
      · rcases pawAlt_even_or_odd u with hu | hu
        · exact ⟨⟨0, by decide⟩, by simpa [pawAltActive] using hu, hadj⟩
        · exact ⟨⟨1, by decide⟩, by simpa [pawAltActive] using hu, hadj⟩
      · rcases pawAlt_even_or_odd v with hv | hv
        · exact ⟨⟨0, by decide⟩, by simpa [pawAltActive] using hv, hadj.symm⟩
        · exact ⟨⟨1, by decide⟩, by simpa [pawAltActive] using hv, hadj.symm⟩
  have hne : pawAltBroadcastGraph.HasNonemptySnapshots := by
    intro t
    by_cases hp : t.val % 2 = 0
    · exact ⟨0, 1, by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [hp], pawGraph_adj_01⟩
    · exact ⟨1, 0, by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [hp], pawGraph_adj_10⟩
  have hsymm : pawAltBroadcastGraph.IsSymmetric := by
    intro u v
    constructor
    · rintro ⟨_, _, hadj⟩
      have h1 : pawAltBroadcastGraph.underlyingSimpleGraph.Adj u v := by rw [hU]; exact hadj
      exact h1.2.2
    · rintro ⟨_, _, hadj⟩
      have h1 : pawAltBroadcastGraph.underlyingSimpleGraph.Adj v u := by rw [hU]; exact hadj
      exact h1.2.2
  have hloop : pawAltBroadcastGraph.IsLoopless := fun _ v ⟨_, h⟩ => pawGraph.loopless.irrefl v h
  have hb : IsBroadcastNetwork pawAltBroadcastGraph := by
    refine ⟨hsymm, hloop, ?_, ?_⟩
    · intro t v
      rw [hU]
      by_cases hact : pawAltActive t v = true
      · exact Or.inl fun _ hadj => ⟨hact, hadj⟩
      · exact Or.inr fun _ _ h => hact h.1
    · intro t₁ t₂ hlt u v ⟨h1, hadj⟩ ⟨h2, _⟩
      have ht1_lt : t₁.val < t₂.val := Fin.lt_def.mp hlt
      have ht2_lt : t₂.val < 40 := t₂.isLt
      by_cases hpar : t₁.val % 2 = t₂.val % 2
      · have hstep_lt : t₁.val + 1 < t₂.val := by omega
        by_cases hpar_u : pawAltActive t₁ u = true
        · exact ⟨t₁, le_refl _, ht1_lt, hpar_u, hadj.symm⟩
        · refine ⟨⟨t₁.val + 1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_,
            hadj.symm⟩
          dsimp only [pawAltActive] at hpar_u ⊢
          rcases pawAlt_even_or_odd u with hu | hu
          · by_cases he : t₁.val % 2 = 0
            · simp [he, hu] at hpar_u
            · have he' : (t₁.val + 1) % 2 = 0 := by omega
              simp [he', hu]
          · by_cases he : t₁.val % 2 = 0
            · have ho : (t₁.val + 1) % 2 ≠ 0 := by omega
              simp [ho, hu]
            · simp [he, hu] at hpar_u
      · exfalso
        dsimp only [pawAltActive] at h1 h2
        by_cases he : t₁.val % 2 = 0
        · have ho : t₂.val % 2 ≠ 0 := by omega
          simp only [he, ↓reduceIte] at h1
          simp only [ho, ↓reduceIte] at h2
          exact pawAlt_even_odd_disjoint v ⟨h1, h2⟩
        · have he2 : t₂.val % 2 = 0 := by omega
          simp only [he, ↓reduceIte] at h1
          simp only [he2, ↓reduceIte] at h2
          exact pawAlt_even_odd_disjoint v ⟨h2, h1⟩
  have hwc : pawAltBroadcastGraph.IsAlwaysWeaklyConnected := by
    intro t
    have hreach1 : ∀ v : Fin 4, (pawAltBroadcastGraph.weakSnapshot t).Reachable 1 v := by
      intro v
      by_cases he : t.val % 2 = 0
      · have h01 : (pawAltBroadcastGraph.weakSnapshot t).Adj 1 0 :=
          ⟨by decide, Or.inr ⟨by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [he],
            pawGraph_adj_01⟩⟩
        have h12 : (pawAltBroadcastGraph.weakSnapshot t).Adj 1 2 :=
          ⟨by decide, Or.inr ⟨by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [he],
            pawGraph_adj_21⟩⟩
        have h23 : (pawAltBroadcastGraph.weakSnapshot t).Adj 2 3 :=
          ⟨by decide, Or.inl ⟨by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [he],
            pawGraph_adj_23⟩⟩
        fin_cases v
        · exact SimpleGraph.Adj.reachable h01
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable h12
        · exact (SimpleGraph.Adj.reachable h12).trans (SimpleGraph.Adj.reachable h23)
      · rcases pawGraph_adj_1_all v with rfl | h1v
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            ⟨pawGraph.ne_of_adj h1v,
              Or.inl ⟨by dsimp [pawAltBroadcastGraph, pawAltActive]; simp [he], h1v⟩⟩
    exact ⟨fun u v => (hreach1 u).symm.trans (hreach1 v)⟩
  have hconn : pawAltBroadcastGraph.underlyingSimpleGraph.Connected := by
    have h0 := hwc ⟨0, by decide⟩
    exact ⟨fun u v => (h0 u v).mono (pawAltBroadcastGraph.weakSnapshot_le_underlyingSimpleGraph
      hsymm ⟨0, by decide⟩)⟩
  have hdiam_le : pawAltBroadcastGraph.underlyingSimpleGraph.diam ≤ 2 := by
    rw [hU]
    have hed : pawGraph.ediam ≤ (2 : ℕ) := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      have hdist_le : ∀ x : Fin 4, pawGraph.edist 1 x ≤ 1 := by
        intro x
        rcases pawGraph_adj_1_all x with rfl | hadj
        · simp
        · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
      calc pawGraph.edist u v
          ≤ pawGraph.edist u 1 + pawGraph.edist 1 v := pawGraph.edist_triangle
        _ = pawGraph.edist 1 u + pawGraph.edist 1 v := by rw [SimpleGraph.edist_comm]
        _ ≤ 1 + 1 := add_le_add (hdist_le u) (hdist_le v)
        _ = (2 : ℕ) := rfl
    exact ENat.toNat_le_of_le_natCast hed
  refine ⟨pawAltBroadcastGraph, hne, ⟨hb, hwc⟩, hconn, ?_⟩
  intro _
  have hmin_le : pawAltBroadcastGraph.underlyingSimpleGraph.minDegree ≤ 1 := by
    have hdeg0 : pawAltBroadcastGraph.underlyingSimpleGraph.degree 0 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : pawAltBroadcastGraph.underlyingSimpleGraph.neighborFinset 0 = {1} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hU]
        exact pawGraph_adj0_iff v
      rw [hnb, Finset.card_singleton]
    rw [← hdeg0]
    exact SimpleGraph.minDegree_le_degree _ _
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_fin]
    change pawAltBroadcastGraph.underlyingSimpleGraph.diam * 4 * 5 ≤ 40
    omega
  · rw [Fintype.card_fin]
    change (pawAltBroadcastGraph.underlyingSimpleGraph.minDegree + 1) * 5 ≤ 40
    omega

end

end Papers.arxiv_2505_14046
