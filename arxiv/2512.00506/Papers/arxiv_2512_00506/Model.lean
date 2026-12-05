module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Expected Cost of Greedy Online Facility Assignment on Regular Polygons
   (v3)", arXiv:2512.00506, https://arxiv.org/abs/2512.00506. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# Regular Polygon Model, Edge-Walk Distance, and Greedy Assignment Rule

This module formalizes Section 3 (`sec:model_arrivals`, `sec:model_distance`, `sec:model_rule`),
Section 4.1 (`sec:value_function`), and Section 4.3 (`sec:special_cases`) of
Riad, Rahat, and Hasan, *Expected Cost of Greedy Online Facility Assignment on Regular Polygons*
(`arXiv:2512.00506`).

## Main definitions

- `edgeStart`, `edgeEnd`: the endpoints `(i, (i + 1) mod n)` of edge `e` on the regular `n`-gon.
- `cycleDist`: the shortest-path cycle distance `δ(u, v) = min(|u - v|, n - |u - v|)`.
- `edgeWalkDist`: the shortest edge-walk distance `dist(e, t, v)` (`eq:dist_def`).
- `immediateCost`: the greedy immediate assignment cost `C_{S,e}(t)`.
- `argminVertices`: the set of free vertices minimizing `edgeWalkDist e t`.
- `assignProb`: the uniform tie-breaking assignment probability `P_{v | S, e}(t)`.

## Main results

- `cycleDist_eq_simpleGraph_dist`: `cycleDist u v` agrees with
  `(SimpleGraph.cycleGraph n).dist u v` for `3 ≤ n`.
- `sum_assignProb_compl`: `∑ v ∈ Sᶜ, assignProb S e t v = 1` whenever `S.card < n`.
- `immediateCost_startFree`, `assignProb_startFree_of_lt_one`, `immediateCost_endFree`,
  `assignProb_endFree_of_pos`: orientation-sensitive one-free-endpoint formulas
  (`sec:special_cases`).
- `assignProb_startFree_at_one_counterexample`, `assignProb_endFree_at_zero_counterexample`:
  explicit boundary-tie counterexamples at `t = 1` and `t = 0` showing that `P_{i | S, e}(t) = 1`
  requires `t < 1` (resp. `0 < t`).
-/

public section

namespace Papers.arxiv_2512_00506

open Finset

/-! ### Vertices, edges, and cycle distance -/

/-- The start endpoint `i` of the oriented polygon edge `e = (i, (i + 1) mod n)`. -/
def edgeStart {n : ℕ} (e : Fin n) : Fin n := e

/-- The end endpoint `(i + 1) mod n` of the oriented polygon edge `e = (i, (i + 1) mod n)`. -/
def edgeEnd {n : ℕ} (e : Fin n) : Fin n :=
  ⟨(e.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt e.isLt)⟩

/-- The start endpoint of edge `e` is `e`. -/
@[simp]
theorem edgeStart_eq {n : ℕ} (e : Fin n) : edgeStart e = e := by
  unfold edgeStart; rfl

/-- Value formula for `edgeEnd e`. -/
@[simp]
theorem val_edgeEnd {n : ℕ} (e : Fin n) : (edgeEnd e).val = (e.val + 1) % n := by
  unfold edgeEnd; rfl

/-- `edgeEnd` is a bijection on `Fin n`. -/
theorem edgeEnd_bijective (n : ℕ) : Function.Bijective (@edgeEnd n) := by
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · have hv : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val h
    ext
    have ha := a.isLt
    have hb := b.isLt
    by_cases ha' : a.val + 1 = n <;> by_cases hb' : b.val + 1 = n
    · omega
    · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hb := b.isLt
    by_cases h0 : b.val = 0
    · refine ⟨⟨n - 1, by omega⟩, ?_⟩
      ext
      simp only [val_edgeEnd]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self, h0]
    · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
      ext
      simp only [val_edgeEnd]
      have : b.val - 1 + 1 = b.val := by omega
      rw [this, Nat.mod_eq_of_lt hb]

/-- The cycle edge-count distance `δ(u, v) = min(|u - v|, n - |u - v|)` on `Fin n`. -/
def cycleDist {n : ℕ} (u v : Fin n) : ℕ :=
  min (Nat.dist u.val v.val) (n - Nat.dist u.val v.val)

/-- Formula for `cycleDist` as the minimum of clockwise and counterclockwise vertex differences. -/
theorem cycleDist_eq_min {n : ℕ} (u v : Fin n) :
    cycleDist u v = min (Nat.dist u.val v.val) (n - Nat.dist u.val v.val) := by
  unfold cycleDist; rfl

/-- `cycleDist` is symmetric. -/
theorem cycleDist_comm {n : ℕ} (u v : Fin n) : cycleDist u v = cycleDist v u := by
  simp only [cycleDist, Nat.dist_comm]

/-- The cycle distance from a vertex to itself is `0`. -/
@[simp]
theorem cycleDist_self {n : ℕ} (v : Fin n) : cycleDist v v = 0 := by
  simp [cycleDist]

/-- `cycleDist u v = 0` iff `u = v`. -/
theorem cycleDist_eq_zero_iff {n : ℕ} (u v : Fin n) : cycleDist u v = 0 ↔ u = v := by
  have hd : Nat.dist u.val v.val < n := by
    have hu := u.isLt; have hv := v.isLt
    rw [Nat.dist_eq_max_sub_min]; omega
  constructor
  · intro h
    simp only [cycleDist, min_eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [Nat.dist_eq_max_sub_min] at h1
      exact Fin.ext (by omega)
    · omega
  · rintro rfl; exact cycleDist_self u

/-- Distinct vertices have positive cycle distance. -/
theorem cycleDist_pos_of_ne {n : ℕ} {u v : Fin n} (h : u ≠ v) : 0 < cycleDist u v :=
  Nat.pos_of_ne_zero (fun h0 ↦ h ((cycleDist_eq_zero_iff u v).mp h0))

/-- Upper bound `cycleDist u v ≤ n / 2`. -/
theorem cycleDist_le_half {n : ℕ} (u v : Fin n) : cycleDist u v ≤ n / 2 := by
  have hd : Nat.dist u.val v.val < n := by
    have hu := u.isLt; have hv := v.isLt
    rw [Nat.dist_eq_max_sub_min]; omega
  simp only [cycleDist]
  omega

/-- Adjacent endpoints of an edge have cycle distance `1` when `2 ≤ n`. -/
theorem cycleDist_edgeStart_edgeEnd {n : ℕ} (hn : 2 ≤ n) (e : Fin n) :
    cycleDist (edgeStart e) (edgeEnd e) = 1 := by
  simp only [cycleDist, edgeStart_eq, val_edgeEnd]
  have he := e.isLt
  by_cases hlast : e.val + 1 = n
  · rw [hlast, Nat.mod_self, Nat.dist_zero_right]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    have hdist : Nat.dist e.val (e.val + 1) = 1 := by
      rw [Nat.dist_eq_max_sub_min]; omega
    rw [hdist]
    omega

/-- Cycle distance equals `1` iff the two vertices are adjacent in `SimpleGraph.cycleGraph n`
for `3 ≤ n`. -/
theorem cycleDist_eq_one_iff_adj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    cycleDist u v = 1 ↔ (SimpleGraph.cycleGraph n).Adj u v := by
  have hlt : Nat.dist u.val v.val < n := by
    have hu := u.isLt; have hv := v.isLt
    rw [Nat.dist_eq_max_sub_min]; omega
  have h1 : cycleDist u v = 1 ↔ Nat.dist u.val v.val = 1 ∨ Nat.dist u.val v.val = n - 1 := by
    simp only [cycleDist]
    omega
  rw [h1, SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (a - b).val = if b.val ≤ a.val then a.val - b.val
      else a.val + n - b.val := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [Fin.val_sub]
    split_ifs with hba
    · have : n - b.val + a.val = n + (a.val - b.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub u v, hsub v u, Nat.dist_eq_max_sub_min]
  have hu := u.isLt; have hv := v.isLt
  split_ifs <;> omega

/-- Triangle-inequality step: adjacent vertices differ in `cycleDist` by at most `1`. -/
theorem cycleDist_le_add_one_of_adj {n : ℕ} (hn : 3 ≤ n) {u v w : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj v w) : cycleDist u w ≤ cycleDist u v + 1 := by
  have hvw := (cycleDist_eq_one_iff_adj hn v w).mpr hadj
  have hvw' : Nat.dist v.val w.val = 1 ∨ Nat.dist v.val w.val = n - 1 := by
    have hv := v.isLt; have hw := w.isLt
    simp only [cycleDist, Nat.dist_eq_max_sub_min] at hvw ⊢
    omega
  have hu := u.isLt; have hv := v.isLt; have hw := w.isLt
  simp only [cycleDist, Nat.dist_eq_max_sub_min] at hvw' ⊢
  omega

private lemma cycleDist_le_walk_length {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (p : (SimpleGraph.cycleGraph n).Walk u v) : cycleDist u v ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hstep := cycleDist_le_add_one_of_adj hn (u := c) (SimpleGraph.adj_symm _ hadj)
    rw [cycleDist_comm] at hstep
    rw [cycleDist_comm c b] at hstep
    exact le_trans hstep (by simp only [SimpleGraph.Walk.length_cons]; omega)

private lemma exists_walk_cycleGraph_step {n : ℕ} (hn : 3 ≤ n) (u : Fin n) (k : ℕ) :
    ∃ p : (SimpleGraph.cycleGraph n).Walk u ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩,
      p.length = k := by
  induction k with
  | zero =>
    have hEq : (⟨(u.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := by
      ext; simp [Nat.mod_eq_of_lt u.isLt]
    exact ⟨SimpleGraph.Walk.nil.copy rfl hEq.symm, by simp⟩
  | succ k ih =>
    rcases ih with ⟨p, hp⟩
    have hw' : (⟨(u.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        edgeEnd ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext
      simp only [val_edgeEnd]
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    have hadj : (SimpleGraph.cycleGraph n).Adj
        ⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(u.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
      rw [← cycleDist_eq_one_iff_adj hn, hw']
      exact cycleDist_edgeStart_edgeEnd (by omega) _
    refine ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
    simp [hp]

private lemma dist_cycleGraph_le_of_step {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} {k : ℕ}
    (hk : (u.val + k) % n = v.val) : (SimpleGraph.cycleGraph n).dist u v ≤ k := by
  obtain ⟨p, hp⟩ := exists_walk_cycleGraph_step hn u k
  have hEq : (⟨(u.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v := Fin.ext hk
  let p' : (SimpleGraph.cycleGraph n).Walk u v := p.copy rfl hEq
  calc
    (SimpleGraph.cycleGraph n).dist u v ≤ p'.length := SimpleGraph.dist_le p'
    _ = p.length := SimpleGraph.Walk.length_copy p rfl hEq
    _ = k := hp

/-- For `3 ≤ n`, the cycle distance `cycleDist u v` coincides with the graph distance
`(SimpleGraph.cycleGraph n).dist u v`. -/
theorem cycleDist_eq_simpleGraph_dist {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    cycleDist u v = (SimpleGraph.cycleGraph n).dist u v := by
  apply le_antisymm
  · have hconn : (SimpleGraph.cycleGraph n).Reachable u v := by
      obtain ⟨p, _⟩ := exists_walk_cycleGraph_step hn u ((v.val + n - u.val) % n)
      have hEq : (⟨(u.val + (v.val + n - u.val) % n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          v := by
        apply Fin.ext
        have hu := u.isLt; have hv := v.isLt
        change (u.val + (v.val + n - u.val) % n) % n = v.val
        rw [Nat.add_mod_mod]
        have hsum : u.val + (v.val + n - u.val) = v.val + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      exact ⟨p.copy rfl hEq⟩
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist
    rw [← hp]
    exact cycleDist_le_walk_length hn p
  · have hu := u.isLt; have hv := v.isLt
    by_cases huv : u.val ≤ v.val
    · have hd : Nat.dist u.val v.val = v.val - u.val := by
        rw [Nat.dist_eq_max_sub_min]; omega
      simp only [cycleDist, hd, le_min_iff]
      constructor
      · refine dist_cycleGraph_le_of_step hn ?_
        have : u.val + (v.val - u.val) = v.val := by omega
        rw [this, Nat.mod_eq_of_lt hv]
      · rw [SimpleGraph.dist_comm]
        refine dist_cycleGraph_le_of_step hn ?_
        have : v.val + (n - (v.val - u.val)) = u.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have hd : Nat.dist u.val v.val = u.val - v.val := by
        rw [Nat.dist_eq_max_sub_min]; omega
      simp only [cycleDist, hd, le_min_iff]
      constructor
      · rw [SimpleGraph.dist_comm]
        refine dist_cycleGraph_le_of_step hn ?_
        have : v.val + (u.val - v.val) = u.val := by omega
        rw [this, Nat.mod_eq_of_lt hu]
      · refine dist_cycleGraph_le_of_step hn ?_
        have : u.val + (n - (u.val - v.val)) = v.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-! ### Edge-walk distance (`eq:dist_def`) -/

/-- Shortest edge-walk distance `dist(e, t, v) = min(t + δ(i, v), (1 - t) + δ(j, v))` from position
`t` on edge `e = (i, j)` to vertex `v` (`eq:dist_def`). -/
def edgeWalkDist {n : ℕ} (e : Fin n) (t : ℝ) (v : Fin n) : ℝ :=
  min (t + (cycleDist (edgeStart e) v : ℝ)) ((1 - t) + (cycleDist (edgeEnd e) v : ℝ))

/-- Equation (`eq:dist_def`) expressing `edgeWalkDist` via the two endpoint routes. -/
theorem edgeWalkDist_eq_min {n : ℕ} (e : Fin n) (t : ℝ) (v : Fin n) :
    edgeWalkDist e t v =
      min (t + (cycleDist (edgeStart e) v : ℝ)) ((1 - t) + (cycleDist (edgeEnd e) v : ℝ)) := by
  unfold edgeWalkDist; rfl

/-- Continuity of `t ↦ edgeWalkDist e t v`. -/
@[fun_prop]
theorem continuous_edgeWalkDist {n : ℕ} (e : Fin n) (v : Fin n) :
    Continuous (fun t : ℝ ↦ edgeWalkDist e t v) := by
  unfold edgeWalkDist
  fun_prop

/-- Nonnegativity of `edgeWalkDist e t v` for `t ∈ [0, 1]`. -/
theorem edgeWalkDist_nonneg {n : ℕ} (e : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : Fin n) :
    0 ≤ edgeWalkDist e t v := by
  unfold edgeWalkDist
  refine le_min ?_ ?_ <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleDist (edgeStart e) v),
    Nat.cast_nonneg (α := ℝ) (cycleDist (edgeEnd e) v)]

/-- Upper bound `edgeWalkDist e t v ≤ 1 + n` for `t ∈ [0, 1]`. -/
theorem edgeWalkDist_le_add_one {n : ℕ} (e : Fin n) {t : ℝ} (ht1 : t ≤ 1) (v : Fin n) :
    edgeWalkDist e t v ≤ 1 + (n : ℝ) := by
  unfold edgeWalkDist
  refine le_trans (min_le_left _ _) ?_
  have hle : cycleDist (edgeStart e) v ≤ n := le_trans (cycleDist_le_half _ _) (Nat.div_le_self _ _)
  have hcast : (cycleDist (edgeStart e) v : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  linarith

/-- Distance from `(e, t)` to the start endpoint `edgeStart e` equals `t` for `t ≤ 1`
(assuming `2 ≤ n`). -/
theorem edgeWalkDist_edgeStart {n : ℕ} (hn : 2 ≤ n) (e : Fin n) {t : ℝ} (ht1 : t ≤ 1) :
    edgeWalkDist e t (edgeStart e) = t := by
  unfold edgeWalkDist
  rw [cycleDist_self, cycleDist_comm, cycleDist_edgeStart_edgeEnd hn e]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  exact min_eq_left (by linarith)

/-- Distance from `(e, t)` to the end endpoint `edgeEnd e` equals `1 - t` for `0 ≤ t`
(assuming `2 ≤ n`). -/
theorem edgeWalkDist_edgeEnd {n : ℕ} (hn : 2 ≤ n) (e : Fin n) {t : ℝ} (ht0 : 0 ≤ t) :
    edgeWalkDist e t (edgeEnd e) = 1 - t := by
  unfold edgeWalkDist
  rw [cycleDist_edgeStart_edgeEnd hn e, cycleDist_self]
  simp only [Nat.cast_one, Nat.cast_zero, add_zero]
  exact min_eq_right (by linarith)

/-- Figure 1 illustration (`fig:dist_example`): on the regular pentagon (`n = 5`), for edge
`e = (2, 3)` and vertex `0`, `δ(2, 0) = δ(3, 0) = 2` and `dist(e, t, 0) = 2 + min(t, 1 - t)`. -/
theorem pentagon_figure_example (t : ℝ) :
    cycleDist (2 : Fin 5) 0 = 2 ∧
    cycleDist (3 : Fin 5) 0 = 2 ∧
    edgeWalkDist (2 : Fin 5) t 0 = 2 + min t (1 - t) := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 : cycleDist (edgeStart (2 : Fin 5)) 0 = 2 := by decide
  have h2 : cycleDist (edgeEnd (2 : Fin 5)) 0 = 2 := by decide
  unfold edgeWalkDist
  rw [h1, h2]
  simp only [Nat.cast_ofNat]
  rw [min_add_add_right, add_comm]

/-! ### Immediate assignment cost, minimizer set, and tie-breaking probability -/

/-- The immediate assignment cost `C_{S,e}(t) = min_{v ∈ V \ S} dist(e, t, v)` (returning `0`
when all facilities are occupied). -/
noncomputable def immediateCost {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) : ℝ :=
  if h : Sᶜ.Nonempty then (Sᶜ.image (edgeWalkDist e t)).min' (h.image _) else 0

/-- When all facilities are occupied (`S = Finset.univ`), `immediateCost Finset.univ e t = 0`. -/
@[simp]
theorem immediateCost_univ {n : ℕ} (e : Fin n) (t : ℝ) :
    immediateCost (Finset.univ : Finset (Fin n)) e t = 0 := by
  unfold immediateCost
  simp

/-- `immediateCost S e t` is at most `edgeWalkDist e t v` for every free vertex `v ∈ Sᶜ`. -/
theorem immediateCost_le {n : ℕ} {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ Sᶜ)
    (e : Fin n) (t : ℝ) : immediateCost S e t ≤ edgeWalkDist e t v := by
  have hne : Sᶜ.Nonempty := ⟨v, hv⟩
  unfold immediateCost
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

/-- Whenever `S.card < n`, some free vertex achieves `immediateCost S e t`. -/
theorem exists_mem_compl_edgeWalkDist_eq {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    (e : Fin n) (t : ℝ) : ∃ v ∈ Sᶜ, edgeWalkDist e t v = immediateCost S e t := by
  have hne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : Sᶜ.card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [hemp, Finset.card_empty] at hcard
    omega
  unfold immediateCost
  simp only [hne, ↓reduceDIte]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hne.image _))

/-- Lower-bound characterization of `immediateCost S e t` when `S.card < n`. -/
theorem le_immediateCost_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    (e : Fin n) (t c : ℝ) :
    c ≤ immediateCost S e t ↔ ∀ v ∈ Sᶜ, c ≤ edgeWalkDist e t v := by
  constructor
  · intro hc v hv
    exact le_trans hc (immediateCost_le hv e t)
  · intro h
    obtain ⟨v, hv, hveq⟩ := exists_mem_compl_edgeWalkDist_eq hS e t
    rw [← hveq]
    exact h v hv

/-- Nonnegativity of `immediateCost S e t` for `t ∈ [0, 1]`. -/
theorem immediateCost_nonneg {n : ℕ} (S : Finset (Fin n)) (e : Fin n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ immediateCost S e t := by
  by_cases hS : S.card < n
  · exact (le_immediateCost_iff hS e t 0).mpr fun v _ ↦ edgeWalkDist_nonneg e ht0 ht1 v
  · have hemp : Sᶜ = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin]
      omega
    unfold immediateCost
    simp [hemp]

/-- Upper bound `immediateCost S e t ≤ 1 + n` for `t ∈ [0, 1]`. -/
theorem immediateCost_le_add_one {n : ℕ} (S : Finset (Fin n)) (e : Fin n) {t : ℝ}
    (ht1 : t ≤ 1) : immediateCost S e t ≤ 1 + (n : ℝ) := by
  by_cases hS : S.card < n
  · obtain ⟨v, hv, _⟩ := exists_mem_compl_edgeWalkDist_eq hS e t
    exact le_trans (immediateCost_le hv e t) (edgeWalkDist_le_add_one e ht1 v)
  · have hemp : Sᶜ = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_compl, Fintype.card_fin]
      omega
    unfold immediateCost
    simp only [hemp, Finset.not_nonempty_empty, ↓reduceDIte]
    positivity

private lemma continuous_finset_inf' {n : ℕ} (e : Fin n) (A : Finset (Fin n))
    (hA : A.Nonempty) : Continuous (fun t : ℝ ↦ A.inf' hA (fun v ↦ edgeWalkDist e t v)) := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hinf : (fun t ↦ (insert a s).inf' (insert_nonempty a s) (fun v ↦ edgeWalkDist e t v)) =
          fun t ↦ min (edgeWalkDist e t a) (s.inf' hs (fun v ↦ edgeWalkDist e t v)) := by
        ext t; exact Finset.inf'_insert hs _
      rw [hinf]
      exact (continuous_edgeWalkDist e a).min (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using continuous_edgeWalkDist e a

/-- Continuity of `t ↦ immediateCost S e t`. -/
@[fun_prop]
theorem continuous_immediateCost {n : ℕ} (S : Finset (Fin n)) (e : Fin n) :
    Continuous (fun t : ℝ ↦ immediateCost S e t) := by
  by_cases hne : Sᶜ.Nonempty
  · have hEq : (fun t ↦ immediateCost S e t) =
        fun t ↦ Sᶜ.inf' hne (fun v ↦ edgeWalkDist e t v) := by
      ext t
      unfold immediateCost
      simp only [hne, ↓reduceDIte]
      apply le_antisymm
      · refine Finset.le_inf' hne _ fun v hv ↦ ?_
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem (edgeWalkDist e t) hv)
      · obtain ⟨v, hv, hveq⟩ :=
          Finset.mem_image.mp (Finset.min'_mem _ (hne.image (edgeWalkDist e t)))
        rw [← hveq]
        exact Finset.inf'_le _ hv
    rw [hEq]
    exact continuous_finset_inf' e Sᶜ hne
  · have hEq : (fun t ↦ immediateCost S e t) = fun _ ↦ (0 : ℝ) := by
      ext t; unfold immediateCost; simp only [hne, ↓reduceDIte]
    rw [hEq]
    exact continuous_const

/-- The set of free vertices minimizing `edgeWalkDist e t`. -/
noncomputable def argminVertices {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) :
    Finset (Fin n) := by
  classical
  exact Sᶜ.filter fun v ↦ edgeWalkDist e t v = immediateCost S e t

/-- Membership characterization for `argminVertices`. -/
theorem mem_argminVertices_iff {n : ℕ} {S : Finset (Fin n)} {e : Fin n} {t : ℝ} {v : Fin n} :
    v ∈ argminVertices S e t ↔ v ∈ Sᶜ ∧ edgeWalkDist e t v = immediateCost S e t := by
  classical
  simp [argminVertices]

/-- Optimality characterization for `argminVertices`. -/
theorem mem_argminVertices_iff_le {n : ℕ} {S : Finset (Fin n)} {e : Fin n} {t : ℝ} {v : Fin n} :
    v ∈ argminVertices S e t ↔ v ∈ Sᶜ ∧ ∀ u ∈ Sᶜ, edgeWalkDist e t v ≤ edgeWalkDist e t u := by
  rw [mem_argminVertices_iff]
  constructor
  · rintro ⟨hv, hveq⟩
    exact ⟨hv, fun u hu ↦ hveq.symm ▸ immediateCost_le hu e t⟩
  · rintro ⟨hv, hmin⟩
    have hS : S.card < n := by
      have hne : Sᶜ.Nonempty := ⟨v, hv⟩
      have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hpos : 0 < Sᶜ.card := Finset.Nonempty.card_pos hne
      omega
    exact ⟨hv, le_antisymm ((le_immediateCost_iff hS e t _).mpr hmin) (immediateCost_le hv e t)⟩

/-- `argminVertices S e t` is a subset of `Sᶜ`. -/
theorem argminVertices_subset_compl {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) :
    argminVertices S e t ⊆ Sᶜ := fun _ hv ↦ (mem_argminVertices_iff.mp hv).1

/-- Whenever `S.card < n`, `argminVertices S e t` is nonempty. -/
theorem argminVertices_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    (e : Fin n) (t : ℝ) : (argminVertices S e t).Nonempty := by
  obtain ⟨v, hv, hveq⟩ := exists_mem_compl_edgeWalkDist_eq hS e t
  exact ⟨v, mem_argminVertices_iff.mpr ⟨hv, hveq⟩⟩

/-- Uniform tie-breaking probability `P_{v | S, e}(t)` of assigning an arrival at `(e, t)` to
vertex `v` from state `S`. -/
noncomputable def assignProb {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ argminVertices S e t then ((argminVertices S e t).card : ℝ)⁻¹ else 0

/-- Every minimizer `v ∈ argminVertices S e t` receives uniform probability
`(|argminVertices S e t|)⁻¹`. -/
theorem assignProb_of_mem_argmin {n : ℕ} {S : Finset (Fin n)} {e : Fin n} {t : ℝ} {v : Fin n}
    (hv : v ∈ argminVertices S e t) :
    assignProb S e t v = ((argminVertices S e t).card : ℝ)⁻¹ := by
  classical
  unfold assignProb
  simp [hv]

/-- Any non-minimizer `v ∉ argminVertices S e t` receives assignment probability `0`. -/
theorem assignProb_of_not_mem_argmin {n : ℕ} {S : Finset (Fin n)} {e : Fin n} {t : ℝ} {v : Fin n}
    (hv : v ∉ argminVertices S e t) : assignProb S e t v = 0 := by
  classical
  unfold assignProb
  simp [hv]

/-- Occupied vertices receive assignment probability `0`. -/
theorem assignProb_eq_zero_of_mem {n : ℕ} {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S)
    (e : Fin n) (t : ℝ) : assignProb S e t v = 0 := by
  classical
  have hnot : v ∉ argminVertices S e t := fun hmem ↦
    (Finset.mem_compl.mp (argminVertices_subset_compl S e t hmem)) hv
  unfold assignProb
  simp [hnot]

/-- `assignProb` is nonnegative. -/
theorem assignProb_nonneg {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) (v : Fin n) :
    0 ≤ assignProb S e t v := by
  classical
  unfold assignProb
  split_ifs <;> positivity

/-- `assignProb` is at most `1`. -/
theorem assignProb_le_one {n : ℕ} (S : Finset (Fin n)) (e : Fin n) (t : ℝ) (v : Fin n) :
    assignProb S e t v ≤ 1 := by
  classical
  unfold assignProb
  split_ifs with hv
  · have hpos : (1 : ℝ) ≤ ((argminVertices S e t).card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos ⟨v, hv⟩
    exact inv_le_one_of_one_le₀ hpos
  · exact zero_le_one

/-- When `v` is the unique minimizer, `assignProb S e t v = 1` and `assignProb S e t w = 0` for
`w ≠ v`. -/
theorem assignProb_of_argminVertices_eq_singleton {n : ℕ} {S : Finset (Fin n)} {e : Fin n}
    {t : ℝ} {v : Fin n} (huniq : argminVertices S e t = {v}) (w : Fin n) :
    assignProb S e t w = if w = v then 1 else 0 := by
  classical
  unfold assignProb
  rw [huniq]
  simp

/-- The assignment probabilities over all free vertices sum to `1` whenever `S.card < n`
(`sec:value_function`). -/
theorem sum_assignProb_compl {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n)
    (e : Fin n) (t : ℝ) : ∑ v ∈ Sᶜ, assignProb S e t v = 1 := by
  classical
  have hne : (argminVertices S e t).Nonempty := argminVertices_nonempty hS e t
  have hpos : ((argminVertices S e t).card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  have hflt : Sᶜ.filter (fun v ↦ v ∈ argminVertices S e t) = argminVertices S e t := by
    ext v
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hv ↦ argminVertices_subset_compl S e t hv
  calc
    ∑ v ∈ Sᶜ, assignProb S e t v
      = ∑ v ∈ Sᶜ, if v ∈ argminVertices S e t then ((argminVertices S e t).card : ℝ)⁻¹ else 0 := by
          simp only [assignProb]
    _ = ∑ v ∈ Sᶜ.filter (fun v ↦ v ∈ argminVertices S e t),
          ((argminVertices S e t).card : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
    _ = ∑ _v ∈ argminVertices S e t, ((argminVertices S e t).card : ℝ)⁻¹ := by
          rw [hflt]
    _ = ((argminVertices S e t).card : ℝ) * ((argminVertices S e t).card : ℝ)⁻¹ := by
          simp
    _ = 1 := mul_inv_cancel₀ hpos

/-! ### Orientation-sensitive special cases (`sec:special_cases`) -/

/-- When both endpoints of `e` are free, `C_{S,e}(t) = min(t, 1 - t)` for all `t ∈ [0, 1]`. -/
theorem immediateCost_bothFree {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {e : Fin n}
    (hi : edgeStart e ∉ S) (hj : edgeEnd e ∉ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    immediateCost S e t = min t (1 - t) := by
  have hS : S.card < n := by
    have hne : Sᶜ.Nonempty := ⟨edgeStart e, Finset.mem_compl.mpr hi⟩
    have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hpos : 0 < Sᶜ.card := hne.card_pos
    omega
  apply le_antisymm
  · refine le_min ?_ ?_
    · calc
        immediateCost S e t ≤ edgeWalkDist e t (edgeStart e) :=
          immediateCost_le (Finset.mem_compl.mpr hi) e t
        _ = t := edgeWalkDist_edgeStart hn e ht1
    · calc
        immediateCost S e t ≤ edgeWalkDist e t (edgeEnd e) :=
          immediateCost_le (Finset.mem_compl.mpr hj) e t
        _ = 1 - t := edgeWalkDist_edgeEnd hn e ht0
  · rw [le_immediateCost_iff hS]
    intro v _
    unfold edgeWalkDist
    refine le_min ?_ ?_
    · linarith [min_le_left t (1 - t), Nat.cast_nonneg (α := ℝ) (cycleDist (edgeStart e) v)]
    · linarith [min_le_right t (1 - t), Nat.cast_nonneg (α := ℝ) (cycleDist (edgeEnd e) v)]

/-- When only the start endpoint `i` of `e = (i, j)` is free (`i ∉ S`, `j ∈ S`),
`C_{S,e}(t) = dist(e, t, i) = t` for all `t ∈ [0, 1]` (`sec:special_cases`). -/
theorem immediateCost_startFree {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {e : Fin n}
    (hi : edgeStart e ∉ S) (hj : edgeEnd e ∈ S) {t : ℝ} (ht1 : t ≤ 1) :
    immediateCost S e t = t := by
  have hS : S.card < n := by
    have hne : Sᶜ.Nonempty := ⟨edgeStart e, Finset.mem_compl.mpr hi⟩
    have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hpos : 0 < Sᶜ.card := hne.card_pos
    omega
  apply le_antisymm
  · calc
      immediateCost S e t ≤ edgeWalkDist e t (edgeStart e) :=
        immediateCost_le (Finset.mem_compl.mpr hi) e t
      _ = t := edgeWalkDist_edgeStart hn e ht1
  · rw [le_immediateCost_iff hS]
    intro v hv
    by_cases hvi : v = edgeStart e
    · rw [hvi, edgeWalkDist_edgeStart hn e ht1]
    · have hvj : v ≠ edgeEnd e := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hj)
      have h1 : (1 : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvi)
      have h2 : (1 : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvj)
      unfold edgeWalkDist
      exact le_min (by linarith) (by linarith)

/-- Sharp tie-breaking formula for the start-endpoint-free case (`sec:special_cases`):
for `i ∉ S`, `j ∈ S`, and `t < 1`, `i` is the unique minimizer and `P_{i | S, e}(t) = 1`. -/
theorem assignProb_startFree_of_lt_one {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {e : Fin n}
    (hi : edgeStart e ∉ S) (hj : edgeEnd e ∈ S) {t : ℝ} (ht1 : t < 1) :
    argminVertices S e t = {edgeStart e} ∧ assignProb S e t (edgeStart e) = 1 := by
  have huniq : argminVertices S e t = {edgeStart e} := by
    ext v
    rw [mem_argminVertices_iff, Finset.mem_singleton, immediateCost_startFree hn hi hj ht1.le]
    constructor
    · rintro ⟨hv, hveq⟩
      by_contra hvi
      have hvj : v ≠ edgeEnd e := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hj)
      have h1 : (1 : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvi)
      have h2 : (1 : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvj)
      have hgt : t < edgeWalkDist e t v := by
        unfold edgeWalkDist
        exact lt_min (by linarith) (by linarith)
      linarith
    · intro hv
      rw [hv]
      exact ⟨Finset.mem_compl.mpr hi, edgeWalkDist_edgeStart hn e ht1.le⟩
  refine ⟨huniq, ?_⟩
  simpa using assignProb_of_argminVertices_eq_singleton huniq (edgeStart e)

/-- When only the end endpoint `j` of `e = (i, j)` is free (`i ∈ S`, `j ∉ S`),
`C_{S,e}(t) = dist(e, t, j) = 1 - t` for all `t ∈ [0, 1]` (`sec:special_cases`). -/
theorem immediateCost_endFree {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {e : Fin n}
    (hi : edgeStart e ∈ S) (hj : edgeEnd e ∉ S) {t : ℝ} (ht0 : 0 ≤ t) :
    immediateCost S e t = 1 - t := by
  have hS : S.card < n := by
    have hne : Sᶜ.Nonempty := ⟨edgeEnd e, Finset.mem_compl.mpr hj⟩
    have hcard : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hpos : 0 < Sᶜ.card := hne.card_pos
    omega
  apply le_antisymm
  · calc
      immediateCost S e t ≤ edgeWalkDist e t (edgeEnd e) :=
        immediateCost_le (Finset.mem_compl.mpr hj) e t
      _ = 1 - t := edgeWalkDist_edgeEnd hn e ht0
  · rw [le_immediateCost_iff hS]
    intro v hv
    by_cases hvj : v = edgeEnd e
    · rw [hvj, edgeWalkDist_edgeEnd hn e ht0]
    · have hvi : v ≠ edgeStart e := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hi)
      have h1 : (1 : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvi)
      have h2 : (1 : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvj)
      unfold edgeWalkDist
      exact le_min (by linarith) (by linarith)

/-- Sharp tie-breaking formula for the end-endpoint-free case (`sec:special_cases`):
for `i ∈ S`, `j ∉ S`, and `0 < t`, `j` is the unique minimizer and `P_{j | S, e}(t) = 1`. -/
theorem assignProb_endFree_of_pos {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)} {e : Fin n}
    (hi : edgeStart e ∈ S) (hj : edgeEnd e ∉ S) {t : ℝ} (ht0 : 0 < t) :
    argminVertices S e t = {edgeEnd e} ∧ assignProb S e t (edgeEnd e) = 1 := by
  have huniq : argminVertices S e t = {edgeEnd e} := by
    ext v
    rw [mem_argminVertices_iff, Finset.mem_singleton, immediateCost_endFree hn hi hj ht0.le]
    constructor
    · rintro ⟨hv, hveq⟩
      by_contra hvj
      have hvi : v ≠ edgeStart e := fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hi)
      have h1 : (1 : ℝ) ≤ (cycleDist (edgeStart e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvi)
      have h2 : (1 : ℝ) ≤ (cycleDist (edgeEnd e) v : ℝ) := by
        exact_mod_cast cycleDist_pos_of_ne (Ne.symm hvj)
      have hgt : 1 - t < edgeWalkDist e t v := by
        unfold edgeWalkDist
        exact lt_min (by linarith) (by linarith)
      linarith
    · rintro rfl
      exact ⟨Finset.mem_compl.mpr hj, edgeWalkDist_edgeEnd hn e ht0.le⟩
  refine ⟨huniq, ?_⟩
  simpa using assignProb_of_argminVertices_eq_singleton huniq (edgeEnd e)

/-- Boundary-tie counterexample for Section 4.3 (`main.tex:349-353`): on the square (`n = 4`) with
`S = {1}`, `e = (0, 1)`, and `t = 1 ∈ [0, 1]`, we have `0 ∉ S` and `1 ∈ S`, yet both `0` and `2`
lie at distance `1`, so `P_{0 | {1}, (0, 1)}(1) = 1 / 2 ≠ 1`. -/
theorem assignProb_startFree_at_one_counterexample :
    let S : Finset (Fin 4) := {1}
    let e : Fin 4 := 0
    edgeStart e ∉ S ∧ edgeEnd e ∈ S ∧
    argminVertices S e 1 = {0, 2} ∧
    assignProb S e 1 (edgeStart e) = 1 / 2 := by
  intro S e
  have hi : edgeStart e ∉ S := by decide
  have hj : edgeEnd e ∈ S := by decide
  have hcost : immediateCost S e 1 = 1 := immediateCost_startFree (by omega) hi hj le_rfl
  have harg : argminVertices S e 1 = {0, 2} := by
    ext v
    rw [mem_argminVertices_iff, hcost]
    fin_cases v
    · simp only [Fin.zero_eta, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h0 : edgeWalkDist e 1 0 = 1 := edgeWalkDist_edgeStart (by omega) e le_rfl
      simp [S, h0]
    · simp [S]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h20 : cycleDist (edgeStart e) 2 = 2 := by decide
      have h21 : cycleDist (edgeEnd e) 2 = 1 := by decide
      have hd : edgeWalkDist e 1 2 = 1 := by
        unfold edgeWalkDist
        rw [h20, h21]
        norm_num
      simp [S, hd]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h30 : cycleDist (edgeStart e) 3 = 1 := by decide
      have h31 : cycleDist (edgeEnd e) 3 = 2 := by decide
      have hd : edgeWalkDist e 1 3 = 2 := by
        unfold edgeWalkDist
        rw [h30, h31]
        norm_num
      simp [S, hd]
  refine ⟨hi, hj, harg, ?_⟩
  classical
  unfold assignProb
  rw [harg]
  have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have hmem : edgeStart e ∈ ({0, 2} : Finset (Fin 4)) := by decide
  simp only [hmem, ↓reduceIte, hcard]
  norm_num

/-- Boundary-tie counterexample for Section 4.3 (`main.tex:355-358`): on the square (`n = 4`) with
`S = {0}`, `e = (0, 1)`, and `t = 0 ∈ [0, 1]`, we have `0 ∈ S` and `1 ∉ S`, yet both `1` and `3`
lie at distance `1`, so `P_{1 | {0}, (0, 1)}(0) = 1 / 2 ≠ 1`. -/
theorem assignProb_endFree_at_zero_counterexample :
    let S : Finset (Fin 4) := {0}
    let e : Fin 4 := 0
    edgeStart e ∈ S ∧ edgeEnd e ∉ S ∧
    argminVertices S e 0 = {1, 3} ∧
    assignProb S e 0 (edgeEnd e) = 1 / 2 := by
  intro S e
  have hi : edgeStart e ∈ S := by decide
  have hj : edgeEnd e ∉ S := by decide
  have hcost : immediateCost S e 0 = 1 := by
    simpa using immediateCost_endFree (by omega) hi hj le_rfl
  have harg : argminVertices S e 0 = {1, 3} := by
    ext v
    rw [mem_argminVertices_iff, hcost]
    fin_cases v
    · simp [S]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h1e : edgeEnd e = 1 := by decide
      have h1 : edgeWalkDist e 0 1 = 1 := by
        rw [← h1e]
        simpa using edgeWalkDist_edgeEnd (by omega) e le_rfl
      simp [S, h1]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h20 : cycleDist (edgeStart e) 2 = 2 := by decide
      have h21 : cycleDist (edgeEnd e) 2 = 1 := by decide
      have hd : edgeWalkDist e 0 2 = 2 := by
        unfold edgeWalkDist
        rw [h20, h21]
        norm_num
      simp [S, hd]
    · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      have h30 : cycleDist (edgeStart e) 3 = 1 := by decide
      have h31 : cycleDist (edgeEnd e) 3 = 2 := by decide
      have hd : edgeWalkDist e 0 3 = 1 := by
        unfold edgeWalkDist
        rw [h30, h31]
        norm_num
      simp [S, hd]
  refine ⟨hi, hj, harg, ?_⟩
  classical
  unfold assignProb
  rw [harg]
  have hcard : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
  have hmem : edgeEnd e ∈ ({1, 3} : Finset (Fin 4)) := by decide
  simp only [hmem, ↓reduceIte, hcard]
  norm_num

end Papers.arxiv_2512_00506
