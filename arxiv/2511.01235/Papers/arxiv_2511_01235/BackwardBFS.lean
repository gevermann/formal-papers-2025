module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi Kannappan, Ashwina Kumar, Rupesh
   Nasre, "Scalable Maxflow Processing for Dynamic Graphs", arXiv:2511.01235,
   https://arxiv.org/abs/2511.01235. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01235.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Backward BFS, Distance–Height Bounds, Invalid-Edge Removal, and Flow Reconstruction

Formalizes the core static and dynamic invariants of Shruthi Kannappan, Ashwina Kumar, and
Rupesh Nasre, *Scalable Maxflow Processing for Dynamic Graphs* (`arXiv:2511.01235`):

* **Theorem (`main.tex:327`)** — valid edge-flow reconstruction from a residual-capacity state
  satisfying `c_f(u, v) + c_f(v, u) = c(u, v) + c(v, u)` (`ResidualState.reconstructFlow_resCap`,
  `ResidualState.reconstructFlow_cases`).
* **Algorithm 3 (`invalid_edges_kernel`, `main.tex:270-284`)** — `ResidualState.removeInvalidEdges`
  restoring `h(u) ≤ h(v) + 1` on `E_f` while preserving residual-capacity conservation and
  non-negative excesses under the steep-outflow bound.
* **Lemma `distheight` (`main.tex:315`) & Lemma `distheight2` (`main.tex:486`)** — `h(v) ≤ d(v)`
  for shortest unweighted residual distance to `{t}` (static) and to `{t} ∪ {w | e(w) < 0}`
  (dynamic), plus distance monotonicity when deficient vertices become non-deficient.
* **Algorithm 4 (`backward_bfs`, `main.tex:286-310`) & Algorithm 6 (`backward_bfs_dyn`,
  `main.tex:433-460`)** — executable level-by-level backward BFS kernels proved to compute the
  exact capped shortest residual distances `resDistTo`.
* **Theorem `heightinc` (`main.tex:321`)** — monotonicity of truncated heights `min (h v) |V|`
  under uncapped relabeling and Backward BFS, and monotonicity of raw heights `h v` under
  `|V|`-capped relabeling (paired with the counterexample for uncapped relabel + `|V|`-capped BFS
  in `WitnessesAndNotes.lean`).
-/

public section

namespace Papers.arxiv_2511_01235

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network

/-! ### Theorem (`main.tex:327`): Valid Edge-Flow Construction from Residual Graph -/

section FlowReconstruction

variable {V : Type*} {N : Network V}

namespace ResidualState

/-- Exact three-case characterization of `reconstructFlow` (`main.tex:330-334`). -/
theorem reconstructFlow_cases (R : ResidualState N) (u v : V) :
    (R.resCap u v < N.cap u v ∧ R.reconstructFlow u v = N.cap u v - R.resCap u v ∧
      R.reconstructFlow v u = 0) ∨
    (N.cap u v < R.resCap u v ∧ R.reconstructFlow v u = N.cap v u - R.resCap v u ∧
      R.reconstructFlow u v = 0) ∨
    (R.resCap u v = N.cap u v ∧ R.reconstructFlow u v = 0 ∧ R.reconstructFlow v u = 0) := by
  have hsum := R.sum_eq u v
  rcases lt_trichotomy (R.resCap u v) (N.cap u v) with hlt | heq | hgt
  · exact .inl ⟨hlt, R.reconstructFlow_apply_of_lt hlt,
      R.reconstructFlow_apply_of_le (by omega)⟩
  · exact .inr (.inr ⟨heq, R.reconstructFlow_apply_of_le (by omega),
      R.reconstructFlow_apply_of_le (by omega)⟩)
  · exact .inr (.inl ⟨hgt, R.reconstructFlow_apply_of_lt (by omega),
      R.reconstructFlow_apply_of_le (by omega)⟩)

/-- **Theorem (`main.tex:327`)**: From any non-negative residual-capacity matrix satisfying
`c_f(u, v) + c_f(v, u) = c(u, v) + c(v, u)`, the reconstructed edge flow `f = R.reconstructFlow`
satisfies `0 ≤ f(u, v) ≤ c(u, v)` and recovers the exact residual capacities `f.resCap = R.resCap`.
-/
theorem reconstructFlow_resCap (R : ResidualState N) (u v : V) :
    R.reconstructFlow.resCap u v = R.resCap u v := by
  have hsum := R.sum_eq u v
  rw [Pseudoflow.resCap_eq]
  rcases R.reconstructFlow_cases u v with ⟨hlt, h1, h2⟩ | ⟨hgt, h1, h2⟩ | ⟨heq, h1, h2⟩ <;>
    rw [h1, h2] <;> omega

/-- Antisymmetric net flow of `R.reconstructFlow` equals `c(u, v) - c_f(u, v)`. -/
theorem reconstructFlow_sub_swap (R : ResidualState N) (u v : V) :
    (R.reconstructFlow u v : ℤ) - (R.reconstructFlow v u : ℤ) =
      (N.cap u v : ℤ) - (R.resCap u v : ℤ) := by
  have hcoe := R.reconstructFlow.resCap_coe u v
  rw [R.reconstructFlow_resCap u v] at hcoe
  omega

/-- Reconstructing from `ofPseudoflow f` preserves exact residual capacities. -/
theorem reconstructFlow_ofPseudoflow_resCap (f : Pseudoflow N) (u v : V) :
    (ofPseudoflow f).reconstructFlow.resCap u v = f.resCap u v :=
  (ofPseudoflow f).reconstructFlow_resCap u v

/-- Reconstructing from `ofPseudoflow f` preserves exact vertex excesses (`main.tex:327-335`). -/
theorem excess_reconstructFlow_ofPseudoflow [Fintype V] (f : Pseudoflow N) (v : V) :
    (ofPseudoflow f).reconstructFlow.excess v = f.excess v := by
  rw [Pseudoflow.excess_eq_sum_sub, Pseudoflow.excess_eq_sum_sub]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := (ofPseudoflow f).reconstructFlow_sub_swap u v
  have h2 := f.resCap_coe u v
  rw [ofPseudoflow_resCap] at h1
  omega

/-! ### Algorithm 3 (`invalid_edges_kernel`, `main.tex:270-284`) -/

/-- **Algorithm 3 (`invalid_edges_kernel`, `main.tex:270-284`)**: saturates every steep downward
residual arc `(u, v)` with `u ∈ V \ {s, t}` and `h(u) > h(v) + 1`, transferring `c_f(u, v)` to
the reverse residual arc `(v, u)`. Because `h(u) > h(v) + 1` and `h(v) > h(u) + 1` are mutually
exclusive, all invalid arcs are updated simultaneously without conflict. -/
@[expose] def removeInvalidEdges [DecidableEq V] (R : ResidualState N) (h : V → ℕ) :
    ResidualState N where
  resCap u v :=
    if u ≠ N.s ∧ u ≠ N.t ∧ h v + 1 < h u then 0
    else if v ≠ N.s ∧ v ≠ N.t ∧ h u + 1 < h v then R.resCap u v + R.resCap v u
    else R.resCap u v
  sum_eq u v := by
    have hsum := R.sum_eq u v
    split_ifs <;> omega

/-- Algorithm 3 (`removeInvalidEdges`) restores the valid-labeling edge condition
`∀ u v, 0 < c_f'(u, v) → h(u) ≤ h(v) + 1` whenever `s` has no non-loop outgoing residual edges and
`h(t) = 0` (`main.tex:317, 488`). -/
theorem removeInvalidEdges_le_add_one [DecidableEq V] (R : ResidualState N) {h : V → ℕ}
    (hsat : ∀ v, v ≠ N.s → R.resCap N.s v = 0) (ht : h N.t = 0) {u v : V}
    (hpos : 0 < (R.removeInvalidEdges h).resCap u v) : h u ≤ h v + 1 := by
  unfold removeInvalidEdges at hpos
  dsimp only at hpos
  by_contra hsteep
  have hgt : h v + 1 < h u := Nat.lt_of_not_le hsteep
  by_cases hus : u = N.s
  · subst hus
    by_cases hvs : v = N.s
    · subst hvs; omega
    · have hnot : ¬ (v ≠ N.s ∧ v ≠ N.t ∧ h N.s + 1 < h v) := by omega
      have h0 : R.resCap N.s v = 0 := hsat v hvs
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hnot] at hpos
      omega
  · by_cases hut : u = N.t
    · subst hut
      omega
    · simp only [hus, hut, hgt, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hpos
      omega

/-- Algorithm 3 (`removeInvalidEdges`) preserves source saturation when `h(s) = |V|` and
`∀ v, h(v) ≤ |V| + 1`. -/
theorem removeInvalidEdges_sourceSaturated [DecidableEq V] (R : ResidualState N) {h : V → ℕ}
    (hsat : ∀ v, v ≠ N.s → R.resCap N.s v = 0) (hbound : ∀ v, h v ≤ h N.s + 1) :
    ∀ v, v ≠ N.s → (R.removeInvalidEdges h).resCap N.s v = 0 := by
  intro v hv
  unfold removeInvalidEdges
  dsimp only
  have hnot : ¬ (v ≠ N.s ∧ v ≠ N.t ∧ h N.s + 1 < h v) := by
    have := hbound v
    omega
  rw [ite_eq_right fun h' => h'.1 rfl, ite_eq_right hnot, hsat v hv]

/-- Steep outgoing residual capacity from vertex `u`: `∑_{v : h(u) > h(v) + 1} c_f(u, v)`. -/
@[expose] def steepOutCap [Fintype V] (R : ResidualState N) (h : V → ℕ) (u : V) : ℕ :=
  ∑ v ∈ Finset.univ.filter fun v => h v + 1 < h u, R.resCap u v

/-- Exact excess change under Algorithm 3 (`removeInvalidEdges`, `main.tex:277-278`): each vertex
`u ∈ V \ {s, t}` loses `steepOutCap R h u` and gains `c_f(v, u)` from every `v ∈ V \ {s, t}` with
`h(v) > h(u) + 1`. -/
theorem excess_removeInvalidEdges [Fintype V] [DecidableEq V] (R : ResidualState N) (h : V → ℕ)
    (u : V) :
    (R.removeInvalidEdges h).reconstructFlow.excess u =
      R.reconstructFlow.excess u -
        (if u ≠ N.s ∧ u ≠ N.t then (R.steepOutCap h u : ℤ) else 0) +
        ∑ v ∈ Finset.univ.filter fun v => v ≠ N.s ∧ v ≠ N.t ∧ h u + 1 < h v,
          (R.resCap v u : ℤ) := by
  have hdiff : ∀ x : V,
      ((R.removeInvalidEdges h).reconstructFlow x u : ℤ) -
        ((R.removeInvalidEdges h).reconstructFlow u x : ℤ) =
      ((R.reconstructFlow x u : ℤ) - (R.reconstructFlow u x : ℤ)) -
        (if u ≠ N.s ∧ u ≠ N.t ∧ h x + 1 < h u then (R.resCap u x : ℤ) else 0) +
        (if x ≠ N.s ∧ x ≠ N.t ∧ h u + 1 < h x then (R.resCap x u : ℤ) else 0) := by
    intro x
    rw [reconstructFlow_sub_swap, reconstructFlow_sub_swap]
    have hsum := R.sum_eq x u
    unfold removeInvalidEdges
    dsimp only
    split_ifs <;> omega
  have hL : (R.removeInvalidEdges h).reconstructFlow.excess u =
      ∑ x, (((R.removeInvalidEdges h).reconstructFlow x u : ℤ) -
        ((R.removeInvalidEdges h).reconstructFlow u x : ℤ)) :=
    (R.removeInvalidEdges h).reconstructFlow.excess_eq_sum_sub u
  have hR : R.reconstructFlow.excess u =
      ∑ x, ((R.reconstructFlow x u : ℤ) - (R.reconstructFlow u x : ℤ)) :=
    R.reconstructFlow.excess_eq_sum_sub u
  rw [hL, hR]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_filter]
  congr 1
  congr 1
  unfold steepOutCap
  by_cases hu : u ≠ N.s ∧ u ≠ N.t
  · rw [ite_eq_left hu, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hu.1, hu.2]
  · rw [ite_eq_right hu]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => hu ⟨hx.1, hx.2.1⟩

/-- If `e(u) ≥ steepOutCap R h u` for every `u ∈ V \ {s, t}` (and `e(t) ≥ 0`), then Algorithm 3
preserves the preflow invariant `e'(u) ≥ 0` for all `u ≠ s`. -/
theorem removeInvalidEdges_isPreflow [Fintype V] [DecidableEq V] (R : ResidualState N) (h : V → ℕ)
    (ht : 0 ≤ R.reconstructFlow.excess N.t)
    (hsteep : ∀ u, u ≠ N.s → u ≠ N.t → (R.steepOutCap h u : ℤ) ≤ R.reconstructFlow.excess u) :
    (R.removeInvalidEdges h).reconstructFlow.IsPreflow := by
  intro u hu
  rw [excess_removeInvalidEdges]
  have hgain : 0 ≤ ∑ v ∈ Finset.univ.filter fun v => v ≠ N.s ∧ v ≠ N.t ∧ h u + 1 < h v,
      (R.resCap v u : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  by_cases hut : u = N.t
  · subst hut
    rw [ite_eq_right (fun h' => h'.2 rfl), sub_zero]
    omega
  · rw [ite_eq_left ⟨hu, hut⟩]
    have := hsteep u hu hut
    omega

end ResidualState

end FlowReconstruction

/-! ### Lemmas `distheight` (`main.tex:315`) & `distheight2` (`main.tex:486`) -/

section DistanceBounds

variable {V : Type*} {N : Network V}

/-- General distance–height inequality: if `h(w) = 0` on all targets `T` and `h(u) ≤ h(v) + 1` on
every residual arc `(u, v) ∈ E_f`, then `h(v) ≤ k` for every residual walk of length `k` from `v`
to `T`. -/
theorem height_le_of_hasResWalkTo {f : Pseudoflow N} {T : V → Prop} {h : V → ℕ}
    (hT : ∀ w, T w → h w = 0) (hle : ∀ u v, 0 < f.resCap u v → h u ≤ h v + 1)
    {v : V} {k : ℕ} (hwalk : f.HasResWalkTo T v k) : h v ≤ k := by
  induction hwalk with
  | base hw => rw [hT _ hw]
  | step huv _ ih => exact (hle _ _ huv).trans (Nat.add_le_add_right ih 1)

/-- General distance–height inequality in `ℕ∞`: `(h v : ℕ∞) ≤ f.resDistToENat T v`. -/
theorem height_le_resDistToENat {f : Pseudoflow N} {T : V → Prop} {h : V → ℕ}
    (hT : ∀ w, T w → h w = 0) (hle : ∀ u v, 0 < f.resCap u v → h u ≤ h v + 1) (v : V) :
    (h v : ℕ∞) ≤ f.resDistToENat T v := by
  by_cases hex : ∃ k, f.HasResWalkTo T v k
  · obtain ⟨k, hwalk, hEq⟩ := f.exists_hasResWalkTo_eq_resDistToENat hex
    rw [hEq]
    exact_mod_cast height_le_of_hasResWalkTo hT hle hwalk
  · rw [f.resDistToENat_eq_top hex]
    exact le_top

/-- General capped distance–height inequality: `min (h v) |V| ≤ f.resDistTo T v`. -/
theorem min_height_le_resDistTo [Fintype V] {f : Pseudoflow N} {T : V → Prop} {h : V → ℕ}
    (hT : ∀ w, T w → h w = 0) (hle : ∀ u v, 0 < f.resCap u v → h u ≤ h v + 1) (v : V) :
    min (h v) (Fintype.card V) ≤ f.resDistTo T v := by
  have h1 := height_le_resDistToENat hT hle v
  have hmin : ((min (h v) (Fintype.card V) : ℕ) : ℕ∞) ≤ (f.resDistTo T v : ℕ∞) := by
    rw [f.coe_resDistTo_eq_min T v]
    refine le_min ?_ ?_
    · exact le_trans (by exact_mod_cast min_le_left (h v) (Fintype.card V)) h1
    · exact_mod_cast min_le_right (h v) (Fintype.card V)
  exact_mod_cast hmin

/-- **Lemma `distheight` (`main.tex:315`)**: Under any valid GPU labeling (after
`removeInvalidEdges`), `h(v) ≤ d(v)` in `ℕ∞`, where `d(v)` is the shortest unweighted residual
distance from `v` to the sink `t`. -/
theorem lemma_distheight [Fintype V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (v : V) :
    (h v : ℕ∞) ≤ f.resDistToENat (· = N.t) v :=
  height_le_resDistToENat (fun _ hw => hw ▸ hh.sink) hh.le_add_one v

/-- **Lemma `distheight` (capped form, `main.tex:315`)**: `min (h v) |V| ≤ d_cap(v)` for shortest
distance to `t` capped at `|V|`. -/
theorem lemma_distheight_capped [Fintype V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (v : V) :
    min (h v) (Fintype.card V) ≤ f.resDistTo (· = N.t) v :=
  min_height_le_resDistTo (fun _ hw => hw ▸ hh.sink) hh.le_add_one v

/-- **Lemma `distheight2` (`main.tex:486`)**: Under any valid GPU labeling in Dynamic Maxflow,
`h(v) ≤ d(v)` in `ℕ∞`, where `d(v)` is the shortest unweighted residual distance from `v` to the
sink `t` or any deficient vertex (`e(w) < 0`). -/
theorem lemma_distheight2 [Fintype V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (v : V) :
    (h v : ℕ∞) ≤ f.resDistToENat f.IsDynamicTarget v :=
  height_le_resDistToENat (fun _ hw => hh.target_zero hw) hh.le_add_one v

/-- **Lemma `distheight2` (capped form, `main.tex:486`)**: `min (h v) |V| ≤ d_cap(v)` for shortest
distance to `{t} ∪ {w | e(w) < 0}` capped at `|V|`. -/
theorem lemma_distheight2_capped [Fintype V] {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (v : V) :
    min (h v) (Fintype.card V) ≤ f.resDistTo f.IsDynamicTarget v :=
  min_height_le_resDistTo (fun _ hw => hh.target_zero hw) hh.le_add_one v

/-- Converting a deficient vertex to non-deficient during a GPU push shrinks the dynamic target set
(`IsDynamicTarget (f.push u v) ⊆ IsDynamicTarget f`), matching `main.tex:490`. -/
theorem isDynamicTarget_push_subset [Fintype V] [DecidableEq V] {f : Pseudoflow N} {h : V → ℕ}
    {u v : V} (hp : f.CanGPUPush h u v) {x : V} (hx : (f.push u v).IsDynamicTarget x) :
    f.IsDynamicTarget x := by
  rcases hx with rfl | ⟨hxs, hxt, hlt⟩
  · exact Or.inl rfl
  · right
    refine ⟨hxs, hxt, ?_⟩
    rw [f.excess_push u v x] at hlt
    have hact := hp.active.2.2.1
    by_cases hxu : x = u
    · subst hxu
      have hle := f.pushAmount_le_excess v hact.le
      split_ifs at hlt <;> omega
    · split_ifs at hlt <;> omega

end DistanceBounds

/-! ### Algorithms 4 & 6: Executable Backward BFS (`main.tex:286-310, 433-460`) -/

section BackwardBFSAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V] {N : Network V}

/-- One level-relaxation step of Backward BFS (Algorithms 4 lines 297–306 and 6 lines 447–454):
every unvisited vertex (`h(v) = |V|`) with a residual arc `(v, u)` into the current frontier
(`h(u) = lvl`) is assigned height `lvl + 1`. -/
@[expose] def backwardBFSStep (f : Pseudoflow N) (lvl : ℕ) (h : V → ℕ) : V → ℕ :=
  fun v =>
    if h v = Fintype.card V ∧ ∃ u : V, h u = lvl ∧ 0 < f.resCap v u then lvl + 1 else h v

/-- Iterate `backwardBFSStep` for levels `0, 1, ..., k - 1`. -/
@[expose] def backwardBFSIter (f : Pseudoflow N) (init : V → ℕ) : ℕ → V → ℕ
  | 0 => init
  | k + 1 => backwardBFSStep f k (backwardBFSIter f init k)

/-- **Algorithm 4 (`backward_bfs`, `main.tex:286-310`)**: Backward BFS from the sink `t` assigning
every vertex its shortest unweighted residual distance to `t` (or `|V|` if unreachable). -/
@[expose] def backwardBFS (f : Pseudoflow N) : V → ℕ :=
  backwardBFSIter f (fun v => if v = N.t then 0 else Fintype.card V) (Fintype.card V)

/-- **Algorithm 6 (`backward_bfs_dyn`, `main.tex:433-460`)**: Backward BFS for Dynamic Maxflow
starting simultaneously from `t` and every deficient vertex `u ∈ V \ {s, t}` with `e(u) < 0`. -/
@[expose] def backwardBFSDyn (f : Pseudoflow N) : V → ℕ :=
  backwardBFSIter f (fun v => if f.IsDynamicTarget v then 0 else Fintype.card V) (Fintype.card V)

omit [DecidableEq V] in
/-- Inductive loop invariant of `backwardBFSIter`: after `k ≤ |V|` frontier expansions from target
predicate `T`, every vertex at distance `≤ k` has its exact distance and all others remain at
`|V|`. -/
theorem backwardBFSIter_spec (f : Pseudoflow N) (T : V → Prop) [DecidablePred T] :
    ∀ k, k ≤ Fintype.card V → ∀ v,
      backwardBFSIter f (fun x => if T x then 0 else Fintype.card V) k v =
        if f.resDistTo T v ≤ k then f.resDistTo T v else Fintype.card V
  | 0, _, v => by
    simp only [backwardBFSIter, Nat.le_zero]
    by_cases hT : T v
    · have h0 := f.resDistTo_eq_zero_of_target hT
      simp [hT, h0]
    · have hne : f.resDistTo T v ≠ 0 := fun h0 => hT (f.target_of_resDistTo_eq_zero h0)
      simp [hT, hne]
  | k + 1, hk, v => by
    have ih := backwardBFSIter_spec f T k (Nat.le_of_succ_le hk)
    simp only [backwardBFSIter, backwardBFSStep, ih]
    by_cases hle : f.resDistTo T v ≤ k
    · have hle' : f.resDistTo T v ≤ k + 1 := Nat.le_succ_of_le hle
      have hne : f.resDistTo T v ≠ Fintype.card V := by omega
      simp [hle, hle', hne]
    · by_cases heq : f.resDistTo T v = k + 1
      · have hle' : f.resDistTo T v ≤ k + 1 := heq.le
        simp only [hle, hle', ↓reduceIte, true_and]
        by_cases hcard : k + 1 < Fintype.card V
        · obtain ⟨u, huv, hu⟩ := f.exists_succ_of_resDistTo_eq_succ hcard heq
          have hex : ∃ u : V,
              (if f.resDistTo T u ≤ k then f.resDistTo T u else Fintype.card V) = k ∧
              0 < f.resCap v u := ⟨u, by simp [hu], huv⟩
          simp [hex, heq]
        · have : k + 1 = Fintype.card V := by omega
          simp [heq, this]
      · have hgt : ¬ f.resDistTo T v ≤ k + 1 := by omega
        simp only [hle, hgt, ↓reduceIte, true_and]
        have hno : ¬ ∃ u : V,
            (if f.resDistTo T u ≤ k then f.resDistTo T u else Fintype.card V) = k ∧
            0 < f.resCap v u := by
          rintro ⟨u, hu, huv⟩
          have htri := f.resDistTo_le_add_one T huv
          by_cases huk : f.resDistTo T u ≤ k
          · rw [ite_eq_left huk] at hu
            omega
          · rw [ite_eq_right huk] at hu
            omega
        simp [hno]

/-- **Correctness of Algorithm 4 (`backward_bfs`, `main.tex:286-310`)**: `backwardBFS f` computes
the exact capped shortest unweighted residual distance to the sink `t`. -/
theorem backwardBFS_eq_resDistTo (f : Pseudoflow N) (v : V) :
    backwardBFS f v = f.resDistTo (· = N.t) v := by
  have h := backwardBFSIter_spec f (· = N.t) (Fintype.card V) le_rfl v
  simp only [backwardBFS, f.resDistTo_le_card (· = N.t) v, ↓reduceIte] at h ⊢
  exact h

/-- **Correctness of Algorithm 6 (`backward_bfs_dyn`, `main.tex:433-460`)**: `backwardBFSDyn f`
computes the exact capped shortest unweighted residual distance to `{t} ∪ {w | e(w) < 0}`. -/
theorem backwardBFSDyn_eq_resDistTo (f : Pseudoflow N) (v : V) :
    backwardBFSDyn f v = f.resDistTo f.IsDynamicTarget v := by
  have h := backwardBFSIter_spec f f.IsDynamicTarget (Fintype.card V) le_rfl v
  simp only [backwardBFSDyn, f.resDistTo_le_card f.IsDynamicTarget v, ↓reduceIte] at h ⊢
  exact h

/-- On a preflow, Algorithms 4 and 6 agree pointwise. -/
theorem backwardBFSDyn_eq_backwardBFS_of_isPreflow {f : Pseudoflow N} (hp : f.IsPreflow) (v : V) :
    backwardBFSDyn f v = backwardBFS f v := by
  rw [backwardBFSDyn_eq_resDistTo, backwardBFS_eq_resDistTo]
  have heq : f.IsDynamicTarget = (· = N.t) := funext fun x =>
    propext (f.isDynamicTarget_iff_eq_sink_of_isPreflow hp x)
  rw [heq]

/-- `backwardBFSDyn f` is bounded above by `|V|`. -/
theorem backwardBFSDyn_le_card (f : Pseudoflow N) (v : V) :
    backwardBFSDyn f v ≤ Fintype.card V := by
  rw [backwardBFSDyn_eq_resDistTo]
  exact f.resDistTo_le_card _ v

/-- `backwardBFS f` is bounded above by `|V|`. -/
theorem backwardBFS_le_card (f : Pseudoflow N) (v : V) :
    backwardBFS f v ≤ Fintype.card V := by
  rw [backwardBFS_eq_resDistTo]
  exact f.resDistTo_le_card _ v

/-- Algorithm 6 (`backwardBFSDyn`) produces a valid GPU labeling whenever `s ≠ t` and `s` is
saturated. -/
theorem isGPUValidLabeling_backwardBFSDyn {f : Pseudoflow N} (hst : N.s ≠ N.t)
    (hsat : f.SourceSaturated) : f.IsGPUValidLabeling (backwardBFSDyn f) where
  source := by
    rw [backwardBFSDyn_eq_resDistTo]
    refine f.resDistTo_source_of_sourceSaturated hsat ?_
    rintro (h | ⟨h, _, _⟩)
    · exact hst h
    · exact h rfl
  sink := by
    rw [backwardBFSDyn_eq_resDistTo]
    exact f.resDistTo_eq_zero_of_target (Or.inl rfl)
  deficient_zero v hv := by
    rw [backwardBFSDyn_eq_resDistTo]
    exact f.resDistTo_eq_zero_of_target (Or.inr hv)
  le_add_one u v huv := by
    rw [backwardBFSDyn_eq_resDistTo, backwardBFSDyn_eq_resDistTo]
    exact f.resDistTo_le_add_one f.IsDynamicTarget huv

/-- Algorithm 4 (`backwardBFS`) produces a valid GPU labeling on any source-saturated preflow with
`s ≠ t`. -/
theorem isGPUValidLabeling_backwardBFS {f : Pseudoflow N} (hst : N.s ≠ N.t)
    (hp : f.IsPreflow) (hsat : f.SourceSaturated) :
    f.IsGPUValidLabeling (backwardBFS f) := by
  have heq : backwardBFS f = backwardBFSDyn f :=
    funext fun v => (backwardBFSDyn_eq_backwardBFS_of_isPreflow hp v).symm
  rw [heq]
  exact isGPUValidLabeling_backwardBFSDyn hst hsat

/-! ### Theorem `heightinc` (`main.tex:321`): Height Monotonicity (Truncated and Capped) -/

/-- Local relabeling (uncapped, Algorithm 2 line 260) never decreases `h(x)` for any vertex `x`. -/
theorem height_le_relabel_uncapped {f : Pseudoflow N} {h : V → ℕ} {u : V}
    (hr : f.CanGPURelabel h u) (x : V) :
    h x ≤ Function.update h u (f.relabelHeight h u) x := by
  rcases eq_or_ne x u with rfl | hx
  · rw [Function.update_self]
    exact hr.lt_relabelHeight.le
  · rw [Function.update_of_ne hx]

/-- Local relabeling (capped at `|V|`) never decreases `h(x)` for any vertex `x`. -/
theorem height_le_relabel_capped {f : Pseudoflow N} {h : V → ℕ} {u : V}
    (hr : f.CanGPURelabel h u) (x : V) :
    h x ≤ Function.update h u (f.relabelHeightCapped h u) x := by
  rcases eq_or_ne x u with rfl | hx
  · rw [Function.update_self]
    exact hr.lt_relabelHeightCapped.le
  · rw [Function.update_of_ne hx]

/-- **Theorem `heightinc` (repaired truncated form, `main.tex:321`)**: Across any local relabel
(uncapped or capped) and across both static (`backwardBFS`) and dynamic (`backwardBFSDyn`)
Backward BFS, the truncated height `min (h x) |V|` is non-decreasing for every vertex `x`. -/
theorem min_height_le_backwardBFSDyn {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (x : V) :
    min (h x) (Fintype.card V) ≤ backwardBFSDyn f x := by
  rw [backwardBFSDyn_eq_resDistTo]
  exact lemma_distheight2_capped hh x

/-- **Theorem `heightinc` (static Backward BFS form, `main.tex:321`)**: Across static
`backwardBFS`, `min (h x) |V| ≤ backwardBFS f x` for every vertex `x`. -/
theorem min_height_le_backwardBFS {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (x : V) :
    min (h x) (Fintype.card V) ≤ backwardBFS f x := by
  rw [backwardBFS_eq_resDistTo]
  exact lemma_distheight_capped hh x

/-- **Theorem `heightinc` (raw-height form under `h ≤ |V|`, `main.tex:321`)**: Whenever heights
remain bounded by `|V|` (as preserved by `relabelHeightCapped`), raw height `h(x)` is
non-decreasing under both static `backwardBFS` and dynamic `backwardBFSDyn`. -/
theorem height_le_backwardBFSDyn_of_le_card {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hcap : ∀ v, h v ≤ Fintype.card V) (x : V) :
    h x ≤ backwardBFSDyn f x := by
  simpa [min_eq_left (hcap x)] using min_height_le_backwardBFSDyn hh x

/-- Static `backwardBFS` specialization of raw-height monotonicity under `h ≤ |V|`. -/
theorem height_le_backwardBFS_of_le_card {f : Pseudoflow N} {h : V → ℕ}
    (hh : f.IsGPUValidLabeling h) (hcap : ∀ v, h v ≤ Fintype.card V) (x : V) :
    h x ≤ backwardBFS f x := by
  simpa [min_eq_left (hcap x)] using min_height_le_backwardBFS hh x

end BackwardBFSAlgorithms

end Papers.arxiv_2511_01235
