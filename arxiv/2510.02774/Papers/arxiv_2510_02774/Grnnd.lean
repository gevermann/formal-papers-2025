module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Qiong Chang, Yun Li, Jun
   Miyazaki, "GRNND: A GPU-Parallel Relative NN-Descent Algorithm for Efficient Approximate
   Nearest Neighbor Graph Construction", arXiv:2510.02774, https://arxiv.org/abs/2510.02774.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2510_02774.Defs
public import Papers.arxiv_2510_02774.RnnDescent
public import Papers.arxiv_2510_02774.WarpDistance
public import Papers.arxiv_2510_02774.WarpInsert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GPU-Parallel GRNND Algorithm (`GRNND` and `UPDATE_NEIGHBORS_PARALLEL`, Algorithms 3–4)

This module formalizes Section 3 (Algorithms 3 and 4, Equations (2), Sections 3.1–3.6) of
Xiang Li, Qiong Chang, Yun Li, and Jun Miyazaki, *"GRNND: A GPU-Parallel Relative NN-Descent
Algorithm for Efficient Approximate Nearest Neighbor Graph Construction"* (`arXiv:2510.02774`,
`main.tex:276-525`):

## Main definitions

- `DisorderedVertexOutcome`, `evalVertexPairs`, `survivingNeighbors`, `vertexWriteOps`:
  per-vertex disordered pair evaluation and surviving-neighbor collection in Algorithm 4
  (`main.tex:380-395`).
- `applyWriteOps`, `allRoundOps`, `updateNeighborsParallelWithOps`, `updateNeighborsParallel`:
  double-buffered parallel neighbor update (`\label{alg:update_neighbors_parallel}`,
  `main.tex:374-400`) parameterized by arbitrary parallel warp interleavings.
- `sampleCount`, `reverseEdgeOps`, `reverseEdgeSampling`: reverse-edge sampling with ratio
  `ρ ∈ (0, 1)` (Section 3.6, `main.tex:519-525`).
- `grnnd`, `grnndDigraph`: full Algorithm 3 (`\label{alg:grnnd}`, `main.tex:322-344`).

## Main results

- `evalVertexPairs_redirect_strict_descent`, `survivingNeighbors_closest_survives`,
  `survivingNeighbors_weak_rng_of_exhaustive`: strict edge shortening, preservation of the
  lexicographically closest neighbor, and exhaustive-pair weak RNG property.
- `updateNeighborsParallel_read_write_disjoint`: read/write buffer isolation across vertices.
- `updateNeighborsParallel_preserves_invariants`: preservation of `IsCompacted`, `IsDedup`,
  `size ≤ R`, `IsLoopFree`, and clean write-buffer reset.
- `updateNeighborsParallel_interleaving_distMultiset_eq`,
  `updateNeighborsParallel_interleaving_entryFinset_eq`: GPU interleaving-invariance (confluence)
  for double-buffered parallel updates (`main.tex:509, 517`).
- `updateNeighborsParallel_nearest_neighbor_monotone`, `grnnd_nearest_neighbor_monotone`:
  nearest-neighbor distance never increases across rounds or full GRNND execution.
- `sampleCount_le`, `sampleCount_lt_of_lt_one`, `reverseEdgeSampling_preserves_invariants`:
  strict reduction in reverse-edge insertions and invariant preservation.
- `grnnd_preserves_invariants`: end-to-end invariant preservation for Algorithm 3.
- `equilateral_tie_discrepancy_counterexample`, `self_pair_eviction_witness`,
  `parallel_sorted_symmetric_reinsertion_trap`, `disordered_breaks_central_hub_concentration`,
  `grnnd_intended_domain_nonvacuity`: formalization notes and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2510_02774

/-! ### Per-Vertex Disordered Pair Evaluation (`Algorithm 4` lines 4–15, `main.tex:381-394`) -/

section DisorderedEval

variable {V X : Type*} [PseudoMetricSpace X]

/-- Single-vertex disordered evaluation outcome in Algorithm 4 lines 4–10 (`main.tex:381-388`):
redirected insertions `(n_close, n_far)` and candidates marked `⊥`. -/
@[ext]
structure DisorderedVertexOutcome (V : Type*) where
  /-- Redirected insertions `(n_close, n_far)` into `pool_2[n_close]`. -/
  redirects : List (V × V)
  /-- Neighbors in `pool_1[v]` marked `⊥`. -/
  marked : List V

/-- Evaluate a list of sampled candidate pairs `(n_i, n_j)` around vertex `v` according to
Equation (2) and Algorithm 4 lines 4–10 (`main.tex:363-370, 381-388`). -/
noncomputable def evalVertexPairs [LinearOrder V] (pos : V → X) (v : V)
    (pairs : List (V × V)) : DisorderedVertexOutcome V :=
  pairs.foldl
    (fun acc p ↦
      if dist (pos p.1) (pos p.2) < max (dist (pos v) (pos p.1)) (dist (pos v) (pos p.2)) then
        let nClose := closerPair pos v p.1 p.2
        let nFar := fartherPair pos v p.1 p.2
        ⟨acc.redirects ++ [(nClose, nFar)], acc.marked ++ [nFar]⟩
      else
        acc)
    ⟨[], []⟩

/-- Surviving (unmarked) neighbors of `v` copied from `pool_1[v]` into `pool_2[v]` in Algorithm 4
lines 12–15 (`main.tex:390-394`). -/
noncomputable def survivingNeighbors [LinearOrder V] (pos : V → X) {R : ℕ}
    (v : V) (pool₁ : FixedPool V R) (pairs : List (V × V)) : List V :=
  let out := evalVertexPairs pos v pairs
  pool₁.entryList.filter fun n ↦ decide (n ∉ out.marked)

/-- All write operations `(targetVertex, candidate)` emitted by vertex `v` during one round of
Algorithm 4 (`main.tex:381-394`). -/
noncomputable def vertexWriteOps [LinearOrder V] (pos : V → X) {R : ℕ}
    (v : V) (pool₁ : FixedPool V R) (pairs : List (V × V)) : List (V × V) :=
  (evalVertexPairs pos v pairs).redirects ++
    (survivingNeighbors pos v pool₁ pairs).map (fun n ↦ (v, n))

private theorem evalVertexPairs_foldl_mem [LinearOrder V] (pos : V → X) (v : V)
    (pairs : List (V × V)) (acc : DisorderedVertexOutcome V) :
    let out := pairs.foldl
      (fun a p ↦
        if dist (pos p.1) (pos p.2) < max (dist (pos v) (pos p.1)) (dist (pos v) (pos p.2)) then
          ⟨a.redirects ++ [(closerPair pos v p.1 p.2, fartherPair pos v p.1 p.2)],
           a.marked ++ [fartherPair pos v p.1 p.2]⟩
        else a) acc
    (∀ q, q ∈ out.redirects ↔
      q ∈ acc.redirects ∨
        ∃ p ∈ pairs, disorderedRedirectCond (pos v) (pos p.1) (pos p.2) ∧
          q = (closerPair pos v p.1 p.2, fartherPair pos v p.1 p.2)) ∧
    (∀ n, n ∈ out.marked ↔
      n ∈ acc.marked ∨
        ∃ p ∈ pairs, disorderedRedirectCond (pos v) (pos p.1) (pos p.2) ∧
          n = fartherPair pos v p.1 p.2) := by
  classical
  induction pairs generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons]
    by_cases hcond :
        dist (pos p.1) (pos p.2) < max (dist (pos v) (pos p.1)) (dist (pos v) (pos p.2))
    · have hcond' : disorderedRedirectCond (pos v) (pos p.1) (pos p.2) :=
        (disorderedRedirectCond_iff _ _ _).mpr hcond
      simp only [hcond, ↓reduceIte]
      have hrec := ih ⟨acc.redirects ++ [(closerPair pos v p.1 p.2, fartherPair pos v p.1 p.2)],
        acc.marked ++ [fartherPair pos v p.1 p.2]⟩
      constructor
      · intro q
        rw [hrec.1]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((hq | rfl) | ⟨r, hr, hc, rfl⟩)
          · exact Or.inl hq
          · exact Or.inr ⟨p, Or.inl rfl, hcond', rfl⟩
          · exact Or.inr ⟨r, Or.inr hr, hc, rfl⟩
        · rintro (hq | ⟨r, rfl | hr, hc, rfl⟩)
          · exact Or.inl (Or.inl hq)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨r, hr, hc, rfl⟩
      · intro n
        rw [hrec.2]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((hn | rfl) | ⟨r, hr, hc, rfl⟩)
          · exact Or.inl hn
          · exact Or.inr ⟨p, Or.inl rfl, hcond', rfl⟩
          · exact Or.inr ⟨r, Or.inr hr, hc, rfl⟩
        · rintro (hn | ⟨r, rfl | hr, hc, rfl⟩)
          · exact Or.inl (Or.inl hn)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨r, hr, hc, rfl⟩
    · have hcond' : ¬ disorderedRedirectCond (pos v) (pos p.1) (pos p.2) := by
        rwa [disorderedRedirectCond_iff]
      simp only [hcond, ↓reduceIte]
      have hrec := ih acc
      constructor
      · intro q
        rw [hrec.1]
        simp only [List.mem_cons]
        constructor
        · rintro (hq | ⟨r, hr, hc, rfl⟩)
          · exact Or.inl hq
          · exact Or.inr ⟨r, Or.inr hr, hc, rfl⟩
        · rintro (hq | ⟨r, rfl | hr, hc, rfl⟩)
          · exact Or.inl hq
          · exact (hcond' hc).elim
          · exact Or.inr ⟨r, hr, hc, rfl⟩
      · intro n
        rw [hrec.2]
        simp only [List.mem_cons]
        constructor
        · rintro (hn | ⟨r, hr, hc, rfl⟩)
          · exact Or.inl hn
          · exact Or.inr ⟨r, Or.inr hr, hc, rfl⟩
        · rintro (hn | ⟨r, rfl | hr, hc, rfl⟩)
          · exact Or.inl hn
          · exact (hcond' hc).elim
          · exact Or.inr ⟨r, hr, hc, rfl⟩

/-- Exact membership characterization of redirected pairs emitted by `evalVertexPairs`. -/
theorem mem_evalVertexPairs_redirects_iff [LinearOrder V] (pos : V → X) (v : V)
    (pairs : List (V × V)) (q : V × V) :
    q ∈ (evalVertexPairs pos v pairs).redirects ↔
      ∃ p ∈ pairs, disorderedRedirectCond (pos v) (pos p.1) (pos p.2) ∧
        q = (closerPair pos v p.1 p.2, fartherPair pos v p.1 p.2) := by
  have h := (evalVertexPairs_foldl_mem pos v pairs ⟨[], []⟩).1 q
  simpa [evalVertexPairs] using h

/-- Exact membership characterization of candidates marked `⊥` by `evalVertexPairs`. -/
theorem mem_evalVertexPairs_marked_iff [LinearOrder V] (pos : V → X) (v : V)
    (pairs : List (V × V)) (n : V) :
    n ∈ (evalVertexPairs pos v pairs).marked ↔
      ∃ p ∈ pairs, disorderedRedirectCond (pos v) (pos p.1) (pos p.2) ∧
        n = fartherPair pos v p.1 p.2 := by
  have h := (evalVertexPairs_foldl_mem pos v pairs ⟨[], []⟩).2 n
  simpa [evalVertexPairs] using h

/-- Strict edge-length descent for every redirection emitted in Algorithm 4 (`main.tex:366, 383`):
`d(n_close, n_far) < d(v, n_far)`. -/
theorem evalVertexPairs_redirect_strict_descent [LinearOrder V] (pos : V → X) (v : V)
    (pairs : List (V × V)) {c f : V} (h : (c, f) ∈ (evalVertexPairs pos v pairs).redirects) :
    dist (pos c) (pos f) < dist (pos v) (pos f) := by
  obtain ⟨p, _, hcond, hq⟩ := (mem_evalVertexPairs_redirects_iff pos v pairs (c, f)).mp h
  have hc : c = closerPair pos v p.1 p.2 := (Prod.mk.inj hq).1
  have hf : f = fartherPair pos v p.1 p.2 := (Prod.mk.inj hq).2
  rw [hc, hf]
  exact (disorderedRedirect_strict_descent pos hcond).1

/-- Distinctness of candidate pairs guarantees no self-loop redirections in Algorithm 4. -/
theorem evalVertexPairs_no_self_redirect [LinearOrder V] (pos : V → X) (v : V)
    {pairs : List (V × V)} (hdist : ∀ p ∈ pairs, p.1 ≠ p.2) {c f : V}
    (h : (c, f) ∈ (evalVertexPairs pos v pairs).redirects) : c ≠ f := by
  obtain ⟨p, hp, _, hq⟩ := (mem_evalVertexPairs_redirects_iff pos v pairs (c, f)).mp h
  have hc : c = closerPair pos v p.1 p.2 := (Prod.mk.inj hq).1
  have hf : f = fartherPair pos v p.1 p.2 := (Prod.mk.inj hq).2
  rw [hc, hf]
  exact closerPair_ne_fartherPair pos v (hdist p hp)

/-- Validity predicate for a vertex's sampled pair schedule in Algorithm 4 (`main.tex:381`):
every sampled pair `(n_i, n_j)` consists of two distinct neighbors currently in `pool₁`. -/
def ValidPairSchedule {R : ℕ} (pool₁ : FixedPool V R) (pairs : List (V × V)) : Prop :=
  ∀ p ∈ pairs, p.1 ≠ p.2 ∧ pool₁.Mem p.1 ∧ pool₁.Mem p.2

/-- If `pool₁` is nonempty (`0 < pool₁.size`) and `pairs` is a valid distinct-pair schedule from
`pool₁`, then there exists a closest neighbor `nStar ∈ pool₁` minimizing `d(v, ·)` that survives
unmarked into `survivingNeighbors`. -/
theorem survivingNeighbors_closest_survives [LinearOrder V] (pos : V → X) {R : ℕ}
    (v : V) {pool₁ : FixedPool V R} (hpos : 0 < pool₁.size)
    {pairs : List (V × V)} (hvalid : ValidPairSchedule pool₁ pairs) :
    ∃ nStar ∈ survivingNeighbors pos v pool₁ pairs,
      pool₁.Mem nStar ∧
      ∀ n, pool₁.Mem n → dist (pos v) (pos nStar) ≤ dist (pos v) (pos n) := by
  classical
  have hne : pool₁.entryList ≠ [] := by
    intro hnil
    have hlen := pool₁.length_entryList
    rw [hnil] at hlen
    simp at hlen
    omega
  have hlex_min : ∀ l : List V, l ≠ [] →
      ∃ m ∈ l, ∀ x ∈ l,
        dist (pos v) (pos m) < dist (pos v) (pos x) ∨
        (dist (pos v) (pos m) = dist (pos v) (pos x) ∧ m ≤ x) := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun x hx ↦ by
          rcases List.mem_singleton.mp hx with rfl
          exact Or.inr ⟨rfl, le_rfl⟩⟩
      | cons b bs =>
        obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil b bs)
        by_cases ha : dist (pos v) (pos a) < dist (pos v) (pos m) ∨
            (dist (pos v) (pos a) = dist (pos v) (pos m) ∧ a ≤ m)
        · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact Or.inr ⟨rfl, le_rfl⟩
          · rcases ha with ha1 | ⟨haeq, hale⟩ <;>
            rcases hmin x hxt with hm1 | ⟨hmeq, hmle⟩
            · exact Or.inl (ha1.trans hm1)
            · exact Or.inl (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨haeq.trans hmeq, hale.trans hmle⟩
        · push Not at ha
          refine ⟨m, List.mem_cons_of_mem a hm, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxt
          · by_cases hlt : dist (pos v) (pos m) < dist (pos v) (pos x)
            · exact Or.inl hlt
            · have heq : dist (pos v) (pos m) = dist (pos v) (pos x) :=
                le_antisymm ha.1 (not_lt.mp hlt)
              exact Or.inr ⟨heq, le_of_lt (ha.2 heq.symm)⟩
          · exact hmin x hxt
  obtain ⟨nStar, hnStar_list, hnStar_lex⟩ := hlex_min pool₁.entryList hne
  have hnStar_mem : pool₁.Mem nStar := (FixedPool.mem_entryList_iff pool₁ nStar).mp hnStar_list
  have hnot_marked : nStar ∉ (evalVertexPairs pos v pairs).marked := by
    rw [mem_evalVertexPairs_marked_iff]
    rintro ⟨p, hp, _, hfar⟩
    obtain ⟨hp_ne, hp1, hp2⟩ := hvalid p hp
    have hmem_pair : nStar = p.1 ∨ nStar = p.2 := by
      rw [hfar]
      exact fartherPair_mem pos v p.1 p.2
    rcases hmem_pair with rfl | rfl
    · have hp2_list : p.2 ∈ pool₁.entryList := (FixedPool.mem_entryList_iff pool₁ p.2).mpr hp2
      have hlex : dist (pos v) (pos p.1) < dist (pos v) (pos p.2) ∨
          (dist (pos v) (pos p.1) = dist (pos v) (pos p.2) ∧ p.1 < p.2) := by
        rcases hnStar_lex p.2 hp2_list with hlt | ⟨heq, hle⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, lt_of_le_of_ne hle hp_ne⟩
      exact (fartherPair_ne_of_lex_lt pos hlex).1 hfar.symm
    · have hp1_list : p.1 ∈ pool₁.entryList := (FixedPool.mem_entryList_iff pool₁ p.1).mpr hp1
      have hlex : dist (pos v) (pos p.2) < dist (pos v) (pos p.1) ∨
          (dist (pos v) (pos p.2) = dist (pos v) (pos p.1) ∧ p.2 < p.1) := by
        rcases hnStar_lex p.1 hp1_list with hlt | ⟨heq, hle⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, lt_of_le_of_ne hle hp_ne.symm⟩
      exact (fartherPair_ne_of_lex_lt pos hlex).2 hfar.symm
  refine ⟨nStar, ?_, hnStar_mem, fun n hn ↦ ?_⟩
  · unfold survivingNeighbors
    rw [List.mem_filter]
    exact ⟨hnStar_list, decide_eq_true hnot_marked⟩
  · have hn_list : n ∈ pool₁.entryList := (FixedPool.mem_entryList_iff pool₁ n).mpr hn
    rcases hnStar_lex n hn_list with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- **Exhaustive-pairs weak RNG property for Algorithm 4**: if `pairs` evaluates every distinct
pair `(n₁, n₂)` from `pool₁`, then every two distinct surviving neighbors satisfy the weak RNG
inequality `d(v, n₁) ≤ d(n₁, n₂) ∧ d(v, n₂) ≤ d(n₁, n₂)` (and strict Equation (1) whenever
`d(n₁, n₂) ≠ max(d(v, n₁), d(v, n₂))`). -/
theorem survivingNeighbors_weak_rng_of_exhaustive [LinearOrder V] (pos : V → X) {R : ℕ}
    (v : V) (pool₁ : FixedPool V R) {pairs : List (V × V)}
    (hexh : ∀ n₁ n₂, pool₁.Mem n₁ → pool₁.Mem n₂ → n₁ ≠ n₂ →
      (n₁, n₂) ∈ pairs ∨ (n₂, n₁) ∈ pairs)
    {n₁ n₂ : V} (h₁ : n₁ ∈ survivingNeighbors pos v pool₁ pairs)
    (h₂ : n₂ ∈ survivingNeighbors pos v pool₁ pairs) (hne : n₁ ≠ n₂) :
    dist (pos v) (pos n₁) ≤ dist (pos n₁) (pos n₂) ∧
    dist (pos v) (pos n₂) ≤ dist (pos n₁) (pos n₂) := by
  unfold survivingNeighbors at h₁ h₂
  rw [List.mem_filter] at h₁ h₂
  have hm₁ : pool₁.Mem n₁ := (FixedPool.mem_entryList_iff pool₁ n₁).mp h₁.1
  have hm₂ : pool₁.Mem n₂ := (FixedPool.mem_entryList_iff pool₁ n₂).mp h₂.1
  have hnm₁ : n₁ ∉ (evalVertexPairs pos v pairs).marked := of_decide_eq_true h₁.2
  have hnm₂ : n₂ ∉ (evalVertexPairs pos v pairs).marked := of_decide_eq_true h₂.2
  have hnot_cond : ¬ disorderedRedirectCond (pos v) (pos n₁) (pos n₂) := by
    intro hcond
    rcases hexh n₁ n₂ hm₁ hm₂ hne with hp | hp
    · rcases fartherPair_mem pos v n₁ n₂ with hfar | hfar
      · exact hnm₁ ((mem_evalVertexPairs_marked_iff pos v pairs n₁).mpr
          ⟨(n₁, n₂), hp, hcond, hfar.symm⟩)
      · exact hnm₂ ((mem_evalVertexPairs_marked_iff pos v pairs n₂).mpr
          ⟨(n₁, n₂), hp, hcond, hfar.symm⟩)
    · have hcond' : disorderedRedirectCond (pos v) (pos n₂) (pos n₁) :=
        disorderedRedirectCond_symm hcond
      rcases fartherPair_mem pos v n₂ n₁ with hfar | hfar
      · exact hnm₂ ((mem_evalVertexPairs_marked_iff pos v pairs n₂).mpr
          ⟨(n₂, n₁), hp, hcond', hfar.symm⟩)
      · exact hnm₁ ((mem_evalVertexPairs_marked_iff pos v pairs n₁).mpr
          ⟨(n₂, n₁), hp, hcond', hfar.symm⟩)
  rw [disorderedRedirectCond_iff, not_lt, max_le_iff] at hnot_cond
  exact hnot_cond

end DisorderedEval

/-! ### Algorithm 4: `UPDATE_NEIGHBORS_PARALLEL` & Interleaving Invariance (`main.tex:374-400`) -/

section UpdateNeighborsParallel

variable {V X : Type*} [PseudoMetricSpace X]

/-- Apply a linearized sequence `ops` of `(targetVertex, candidate)` insertions to a write buffer
map `writeBuf` via `warpInsert` (modeling any parallel warp interleaving). -/
noncomputable def applyWriteOps [DecidableEq V] {R : ℕ} (pos : V → X)
    (writeBuf : V → FixedPool V R) (ops : List (V × V)) : V → FixedPool V R :=
  ops.foldl
    (fun wb op ↦ Function.update wb op.1 (warpInsert pos op.1 (wb op.1) op.2))
    writeBuf

/-- Per-vertex decomposition of `applyWriteOps`: the final buffer at vertex `w` depends solely on
the subsequence of write operations targeting `w`. -/
theorem applyWriteOps_apply [DecidableEq V] {R : ℕ} (pos : V → X)
    (writeBuf : V → FixedPool V R) (ops : List (V × V)) (w : V) :
    applyWriteOps pos writeBuf ops w =
      warpInsertList pos w (writeBuf w)
        ((ops.filter fun op ↦ decide (op.1 = w)).map Prod.snd) := by
  unfold applyWriteOps
  induction ops generalizing writeBuf with
  | nil => simp
  | cons op rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hw : op.1 = w
    · subst hw
      have hrec := ih (Function.update writeBuf op.1 (warpInsert pos op.1 (writeBuf op.1) op.2))
      simpa using hrec
    · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (Function.update writeBuf op.1 (warpInsert pos op.1 (writeBuf op.1) op.2))
      simpa [Function.update_of_ne (Ne.symm hw)] using hrec

/-- All write operations emitted across all vertices `vertices` in one round of Algorithm 4. -/
noncomputable def allRoundOps [LinearOrder V] {R : ℕ} (pos : V → X)
    (buf : DoubleBuffer V R) (vertices : List V) (pairSched : V → List (V × V)) :
    List (V × V) :=
  vertices.flatMap fun v ↦ vertexWriteOps pos v (buf.readBuf v) (pairSched v)

/-- Algorithm 4 (`UPDATE_NEIGHBORS_PARALLEL`, `main.tex:374-400`) parameterized by an explicit
write-operation interleaving `ops`, followed by `clearAndSwap` (lines 17–18). -/
noncomputable def updateNeighborsParallelWithOps [DecidableEq V] {R : ℕ} (pos : V → X)
    (buf : DoubleBuffer V R) (ops : List (V × V)) : DoubleBuffer V R :=
  (⟨buf.readBuf, applyWriteOps pos buf.writeBuf ops⟩ : DoubleBuffer V R).clearAndSwap

/-- Canonical Algorithm 4 round (`main.tex:374-400`) using `allRoundOps`. -/
noncomputable def updateNeighborsParallel [LinearOrder V] {R : ℕ} (pos : V → X)
    (buf : DoubleBuffer V R) (vertices : List V) (pairSched : V → List (V × V)) :
    DoubleBuffer V R :=
  updateNeighborsParallelWithOps pos buf (allRoundOps pos buf vertices pairSched)

/-- **Read/write buffer isolation (Section 3.5, `main.tex:515-517`)**: vertex `v`'s write operations
in Algorithm 4 depend exclusively on `buf.readBuf v`, remaining invariant under changes to
`buf.readBuf u` (`u ≠ v`) and `buf.writeBuf`. -/
theorem updateNeighborsParallel_read_write_disjoint [LinearOrder V]
    {R : ℕ} (pos : V → X) (buf₁ buf₂ : DoubleBuffer V R) (v : V)
    (hread : buf₁.readBuf v = buf₂.readBuf v) (pairs : List (V × V)) :
    vertexWriteOps pos v (buf₁.readBuf v) pairs =
      vertexWriteOps pos v (buf₂.readBuf v) pairs := by
  rw [hread]

/-- Every write operation in `allRoundOps` is loop-free (`op.1 ≠ op.2`) whenever `buf.IsLoopFree`
and every vertex's pair schedule consists of distinct pairs. -/
theorem allRoundOps_no_self_loop [LinearOrder V] {R : ℕ} (pos : V → X)
    {buf : DoubleBuffer V R} (hlf : buf.IsLoopFree) (vertices : List V)
    {pairSched : V → List (V × V)}
    (hdist : ∀ v ∈ vertices, ∀ p ∈ pairSched v, p.1 ≠ p.2) :
    ∀ op ∈ allRoundOps pos buf vertices pairSched, op.1 ≠ op.2 := by
  intro op hop
  unfold allRoundOps at hop
  rw [List.mem_flatMap] at hop
  rcases hop with ⟨v, hv, hvo⟩
  unfold vertexWriteOps at hvo
  rcases List.mem_append.mp hvo with hred | hsurv
  · exact evalVertexPairs_no_self_redirect pos v (hdist v hv) hred
  · rw [List.mem_map] at hsurv
    rcases hsurv with ⟨n, hn, rfl⟩
    unfold survivingNeighbors at hn
    have hmem : (buf.readBuf v).Mem n :=
      (FixedPool.mem_entryList_iff _ n).mp (List.mem_filter.mp hn).1
    intro heq
    dsimp only at heq
    subst heq
    exact (DoubleBuffer.isLoopFree_iff buf).mp hlf v hmem

/-- **Invariant preservation for Algorithm 4 (`UPDATE_NEIGHBORS_PARALLEL`, `main.tex:374-400,
511-518`)**: starting from an empty write buffer and any loop-free write stream `ops`, the swapped
`DoubleBuffer` is compacted, deduplicated, bounded by capacity `R`, loop-free, and has an empty
next-round write buffer at every vertex. -/
theorem updateNeighborsParallelWithOps_preserves_invariants [DecidableEq V] {R : ℕ} (pos : V → X)
    {buf : DoubleBuffer V R} (hempty : ∀ v, buf.writeBuf v = FixedPool.empty V R)
    {ops : List (V × V)} (hnoSelf : ∀ op ∈ ops, op.1 ≠ op.2) :
    let buf' := updateNeighborsParallelWithOps pos buf ops
    (∀ v, (buf'.readBuf v).IsCompacted) ∧
    (∀ v, (buf'.readBuf v).IsDedup) ∧
    (∀ v, (buf'.readBuf v).size ≤ R) ∧
    buf'.IsLoopFree ∧
    (∀ v, buf'.writeBuf v = FixedPool.empty V R) := by
  intro buf'
  have hread : ∀ v, buf'.readBuf v =
      warpInsertList pos v (FixedPool.empty V R)
        ((ops.filter fun op ↦ decide (op.1 = v)).map Prod.snd) := by
    intro v
    dsimp only [buf']
    unfold updateNeighborsParallelWithOps
    rw [DoubleBuffer.clearAndSwap_readBuf]
    dsimp only
    rw [applyWriteOps_apply, hempty v]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hread v]
    exact (warpInsertList_preserves_invariants pos v FixedPool.isCompacted_empty
      FixedPool.isDedup_empty _).1
  · intro v
    rw [hread v]
    exact (warpInsertList_preserves_invariants pos v FixedPool.isCompacted_empty
      FixedPool.isDedup_empty _).2.1
  · intro v
    exact (buf'.readBuf v).size_le
  · rw [DoubleBuffer.isLoopFree_iff]
    intro v hmem
    rw [hread v] at hmem
    rcases mem_warpInsertList_subset pos v (FixedPool.empty V R) _ v hmem with hin | hemp
    · rw [List.mem_map] at hin
      rcases hin with ⟨op, hop, h2⟩
      rw [List.mem_filter] at hop
      have h1 : op.1 = v := of_decide_eq_true hop.2
      exact hnoSelf op hop.1 (h1.trans h2.symm)
    · exact FixedPool.not_mem_empty v hemp
  · intro v
    exact DoubleBuffer.clearAndSwap_writeBuf _ v

/-- **Main Interleaving-Invariance (Distance-Multiset Confluence) Theorem for Algorithm 4
(`main.tex:509, 517`)**: starting from an empty write buffer, any two GPU parallel interleavings
`ops₁`, `ops₂` satisfying `List.Perm ops₁ ops₂` produce the exact same `distMultiset` at every
vertex `w : V`. -/
theorem updateNeighborsParallel_interleaving_distMultiset_eq [DecidableEq V] {R : ℕ}
    (pos : V → X) {buf : DoubleBuffer V R} (hempty : ∀ v, buf.writeBuf v = FixedPool.empty V R)
    {ops₁ ops₂ : List (V × V)} (hperm : List.Perm ops₁ ops₂) (w : V) :
    ((updateNeighborsParallelWithOps pos buf ops₁).readBuf w).distMultiset pos w =
      ((updateNeighborsParallelWithOps pos buf ops₂).readBuf w).distMultiset pos w := by
  unfold updateNeighborsParallelWithOps
  rw [DoubleBuffer.clearAndSwap_readBuf, DoubleBuffer.clearAndSwap_readBuf]
  dsimp only
  rw [applyWriteOps_apply, applyWriteOps_apply, hempty w]
  apply warpInsertList_distMultiset_eq_of_toFinset_eq
  have hpf : List.Perm ((ops₁.filter fun op ↦ decide (op.1 = w)).map Prod.snd)
      ((ops₂.filter fun op ↦ decide (op.1 = w)).map Prod.snd) :=
    (hperm.filter _).map Prod.snd
  ext x
  simp only [List.mem_toFinset]
  exact hpf.mem_iff

/-- **Main Interleaving-Invariance (Exact Neighbor-Set Confluence) Theorem for Algorithm 4
(`main.tex:509, 517`)**: if vertex `w` receives at most `R` distinct candidates or its distances to
offered candidates are injective, any two parallel interleavings `ops₁`, `ops₂` with
`List.Perm ops₁ ops₂` produce the exact same neighbor set `entryFinset` at `w`. -/
theorem updateNeighborsParallel_interleaving_entryFinset_eq [DecidableEq V] {R : ℕ}
    (pos : V → X) {buf : DoubleBuffer V R} (hempty : ∀ v, buf.writeBuf v = FixedPool.empty V R)
    {ops₁ ops₂ : List (V × V)} (hperm : List.Perm ops₁ ops₂) (w : V)
    (hdet :
      ((ops₁.filter fun op ↦ decide (op.1 = w)).map Prod.snd).toFinset.card ≤ R ∨
      Set.InjOn (fun u ↦ dist (pos w) (pos u))
        (((ops₁.filter fun op ↦ decide (op.1 = w)).map Prod.snd).toFinset : Set V)) :
    ((updateNeighborsParallelWithOps pos buf ops₁).readBuf w).entryFinset =
      ((updateNeighborsParallelWithOps pos buf ops₂).readBuf w).entryFinset := by
  unfold updateNeighborsParallelWithOps
  rw [DoubleBuffer.clearAndSwap_readBuf, DoubleBuffer.clearAndSwap_readBuf]
  dsimp only
  rw [applyWriteOps_apply, applyWriteOps_apply, hempty w]
  apply warpInsertList_entryFinset_eq_of_toFinset_eq _ _ _ hdet
  have hpf : List.Perm ((ops₁.filter fun op ↦ decide (op.1 = w)).map Prod.snd)
      ((ops₂.filter fun op ↦ decide (op.1 = w)).map Prod.snd) :=
    (hperm.filter _).map Prod.snd
  ext x
  simp only [List.mem_toFinset]
  exact hpf.mem_iff

/-- **Nearest-neighbor distance monotonicity for Algorithm 4**: when `0 < R`, `buf.writeBuf` is
empty, `v ∈ vertices`, and `pairSched v` is a valid distinct-pair schedule from `buf.readBuf v`,
the minimum neighbor distance of `v` cannot increase after `updateNeighborsParallel`. -/
theorem updateNeighborsParallel_nearest_neighbor_monotone [LinearOrder V] {R : ℕ} (hR : 0 < R)
    (pos : V → X) {buf : DoubleBuffer V R} (hempty : ∀ u, buf.writeBuf u = FixedPool.empty V R)
    {vertices : List V} {v : V} (hv : v ∈ vertices) {pairSched : V → List (V × V)}
    (hvalid : ValidPairSchedule (buf.readBuf v) (pairSched v)) :
    ((updateNeighborsParallel pos buf vertices pairSched).readBuf v).minDist pos v ≤
      (buf.readBuf v).minDist pos v := by
  by_cases hsz : (buf.readBuf v).size = 0
  · have htop : (buf.readBuf v).minDist pos v = ⊤ :=
      (FixedPool.minDist_eq_top_iff pos v _).mpr ((FixedPool.size_eq_zero_iff _).mp hsz)
    rw [htop]
    exact le_top
  · have hpos : 0 < (buf.readBuf v).size := Nat.pos_of_ne_zero hsz
    obtain ⟨nStar, hsurv, _, hmin⟩ := survivingNeighbors_closest_survives pos v hpos hvalid
    have hop_mem : (v, nStar) ∈ allRoundOps pos buf vertices pairSched := by
      unfold allRoundOps
      rw [List.mem_flatMap]
      refine ⟨v, hv, ?_⟩
      unfold vertexWriteOps
      exact List.mem_append_right _ (List.mem_map.mpr ⟨nStar, hsurv, rfl⟩)
    have hcand_mem :
        nStar ∈ ((allRoundOps pos buf vertices pairSched).filter
          fun op ↦ decide (op.1 = v)).map Prod.snd := by
      rw [List.mem_map]
      exact ⟨(v, nStar), List.mem_filter.mpr ⟨hop_mem, decide_eq_true rfl⟩, rfl⟩
    have hle_star :
        ((updateNeighborsParallel pos buf vertices pairSched).readBuf v).minDist pos v ≤
          (dist (pos v) (pos nStar) : WithTop ℝ) := by
      unfold updateNeighborsParallel updateNeighborsParallelWithOps
      rw [DoubleBuffer.clearAndSwap_readBuf]
      dsimp only
      rw [applyWriteOps_apply, hempty v]
      exact warpInsertList_minDist_le_of_mem hR pos v FixedPool.isCompacted_empty hcand_mem
    have hstar_le : (dist (pos v) (pos nStar) : WithTop ℝ) ≤ (buf.readBuf v).minDist pos v := by
      rw [FixedPool.le_minDist_iff]
      intro i m hm
      exact WithTop.coe_le_coe.mpr (hmin m ((FixedPool.mem_iff _ m).mpr ⟨i, hm⟩))
    exact hle_star.trans hstar_le

end UpdateNeighborsParallel

/-! ### Reverse Edge Sampling (`Section 3.6`, `main.tex:519-525`) & Algorithm 3 (`GRNND`) -/

section ReverseEdgeAndGrnnd

variable {V X : Type*} [PseudoMetricSpace X]

/-- Number of reverse edges sampled for a vertex with `k` neighbors under sampling ratio `ρ`
(`⌊ρ · k⌋`, Section 3.6 `main.tex:522`). -/
noncomputable def sampleCount (ρ : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (ρ * (k : ℝ))

/-- For `ρ ≤ 1`, reverse-edge sampling emits at most `k` reverse edges. -/
theorem sampleCount_le {ρ : ℝ} (hρ : ρ ≤ 1) (k : ℕ) : sampleCount ρ k ≤ k := by
  unfold sampleCount
  refine Nat.floor_le_of_le ?_
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- For `ρ < 1` and `0 < k`, reverse-edge sampling emits strictly fewer than `k` reverse edges
(`main.tex:522-524`). -/
theorem sampleCount_lt_of_lt_one {ρ : ℝ} (hρ : ρ < 1) {k : ℕ} (hk : 0 < k) :
    sampleCount ρ k < k := by
  unfold sampleCount
  rw [Nat.floor_lt']
  · have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    nlinarith
  · omega

/-- Reverse-edge write operations emitted by vertices `vertices` under sampling ratio `ρ`: each
vertex `v` emits `(n, v)` for the first `sampleCount ρ (buf.readBuf v).size` neighbors `n` of
`v` (`main.tex:522`). -/
noncomputable def reverseEdgeOps {R : ℕ} (buf : DoubleBuffer V R) (vertices : List V) (ρ : ℝ) :
    List (V × V) :=
  vertices.flatMap fun v ↦
    ((buf.readBuf v).entryList.take (sampleCount ρ (buf.readBuf v).size)).map fun n ↦ (n, v)

/-- Reverse-edge sampling step (`REVERSE_EDGE_SAMPLING(v, N_v, ρ)`, Algorithm 3 line 14,
`main.tex:339, 519-525`): inserts the sampled reverse edges into `buf.readBuf` via `warpInsert`
while keeping `buf.writeBuf` untouched. -/
noncomputable def reverseEdgeSampling [DecidableEq V] {R : ℕ} (pos : V → X)
    (buf : DoubleBuffer V R) (vertices : List V) (ρ : ℝ) : DoubleBuffer V R :=
  ⟨applyWriteOps pos buf.readBuf (reverseEdgeOps buf vertices ρ), buf.writeBuf⟩

/-- `reverseEdgeSampling` preserves `IsCompacted`, `IsDedup`, capacity `≤ R`, `IsLoopFree`,
empty `writeBuf`, and never increases `minDist` at any vertex. -/
theorem reverseEdgeSampling_preserves_invariants [DecidableEq V] {R : ℕ} (pos : V → X)
    {buf : DoubleBuffer V R}
    (hc : ∀ v, (buf.readBuf v).IsCompacted)
    (hd : ∀ v, (buf.readBuf v).IsDedup)
    (hlf : buf.IsLoopFree)
    (hempty : ∀ v, buf.writeBuf v = FixedPool.empty V R)
    (vertices : List V) (ρ : ℝ) :
    let buf' := reverseEdgeSampling pos buf vertices ρ
    (∀ v, (buf'.readBuf v).IsCompacted) ∧
    (∀ v, (buf'.readBuf v).IsDedup) ∧
    (∀ v, (buf'.readBuf v).size ≤ R) ∧
    buf'.IsLoopFree ∧
    (∀ v, buf'.writeBuf v = FixedPool.empty V R) ∧
    (∀ v, (buf'.readBuf v).minDist pos v ≤ (buf.readBuf v).minDist pos v) := by
  intro buf'
  have hnoSelf : ∀ op ∈ reverseEdgeOps buf vertices ρ, op.1 ≠ op.2 := by
    intro op hop
    unfold reverseEdgeOps at hop
    rw [List.mem_flatMap] at hop
    rcases hop with ⟨v, _, hvo⟩
    rw [List.mem_map] at hvo
    rcases hvo with ⟨n, hn, rfl⟩
    have hmem : (buf.readBuf v).Mem n :=
      (FixedPool.mem_entryList_iff _ n).mp (List.mem_of_mem_take hn)
    intro heq
    dsimp only at heq
    subst heq
    exact (DoubleBuffer.isLoopFree_iff buf).mp hlf n hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    change (applyWriteOps pos buf.readBuf _ v).IsCompacted
    rw [applyWriteOps_apply]
    exact (warpInsertList_preserves_invariants pos v (hc v) (hd v) _).1
  · intro v
    change (applyWriteOps pos buf.readBuf _ v).IsDedup
    rw [applyWriteOps_apply]
    exact (warpInsertList_preserves_invariants pos v (hc v) (hd v) _).2.1
  · intro v
    exact (buf'.readBuf v).size_le
  · rw [DoubleBuffer.isLoopFree_iff]
    intro v hmem
    change (applyWriteOps pos buf.readBuf _ v).Mem v at hmem
    rw [applyWriteOps_apply] at hmem
    rcases mem_warpInsertList_subset pos v (buf.readBuf v) _ v hmem with hin | hprev
    · rw [List.mem_map] at hin
      rcases hin with ⟨op, hop, h2⟩
      rw [List.mem_filter] at hop
      have h1 : op.1 = v := of_decide_eq_true hop.2
      exact hnoSelf op hop.1 (h1.trans h2.symm)
    · exact (DoubleBuffer.isLoopFree_iff buf).mp hlf v hprev
  · intro v
    exact hempty v
  · intro v
    change (applyWriteOps pos buf.readBuf _ v).minDist pos v ≤ _
    rw [applyWriteOps_apply]
    exact (warpInsertList_preserves_invariants pos v (hc v) (hd v) _).2.2

/-- Inner `T₂`-round loop of Algorithm 3 (`main.tex:332-336`) driven by a state-dependent pair
schedule `sched : ℕ → DoubleBuffer V R → V → List (V × V)` (modeling randomized pair sampling from
each vertex's current `pool_1[v]`). -/
noncomputable def grnndInnerLoop [LinearOrder V] {R : ℕ} (pos : V → X)
    (vertices : List V) (sched : ℕ → DoubleBuffer V R → V → List (V × V)) :
    ℕ → DoubleBuffer V R → DoubleBuffer V R
  | 0, buf => buf
  | k + 1, buf =>
    let cur := grnndInnerLoop pos vertices sched k buf
    updateNeighborsParallel pos cur vertices (sched k cur)

/-- Exhaustive list of all ordered distinct candidate pairs `(a, b)` in a fixed-capacity pool. -/
def allDistinctPairs {V : Type*} [DecidableEq V] {R : ℕ} (pool : FixedPool V R) :
    List (V × V) :=
  pool.entryList.flatMap fun a ↦
    (pool.entryList.filter fun b ↦ decide (a ≠ b)).map fun b ↦ (a, b)

/-- `allDistinctPairs pool` always forms a `ValidPairSchedule` for `pool`. -/
theorem validPairSchedule_allDistinctPairs {V : Type*} [DecidableEq V] {R : ℕ}
    (pool : FixedPool V R) : ValidPairSchedule pool (allDistinctPairs pool) := by
  intro p hp
  unfold allDistinctPairs at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨a, ha, hmap⟩
  rw [List.mem_map] at hmap
  rcases hmap with ⟨b, hb, rfl⟩
  rw [List.mem_filter] at hb
  exact ⟨of_decide_eq_true hb.2, (FixedPool.mem_entryList_iff pool a).mp ha,
    (FixedPool.mem_entryList_iff pool b).mp hb.1⟩

/-- For a deduplicated fixed-capacity pool `pool`, `allDistinctPairs pool` has exact length
`pool.size * (pool.size - 1)`. -/
theorem length_allDistinctPairs_of_isDedup {V : Type*} [DecidableEq V] {R : ℕ}
    {pool : FixedPool V R} (hd : pool.IsDedup) :
    (allDistinctPairs pool).length = pool.size * (pool.size - 1) := by
  have hnd : pool.entryList.Nodup := (FixedPool.isDedup_iff_entryList_nodup pool).mp hd
  have hfilt : ∀ a ∈ pool.entryList,
      (pool.entryList.filter fun b ↦ decide (a ≠ b)).length = pool.entryList.length - 1 := by
    intro a ha
    have hcnt : ∀ l : List V, l.Nodup → a ∈ l →
        (l.filter fun b ↦ decide (a ≠ b)).length + 1 = l.length := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro hnx hx
        rw [List.nodup_cons] at hnx
        rcases List.mem_cons.mp hx with rfl | hxs
        · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons]
          have hkeep : xs.filter (fun b ↦ decide (a ≠ b)) = xs := by
            rw [List.filter_eq_self]
            intro b hb
            exact decide_eq_true fun heq ↦ hnx.1 (heq ▸ hb)
          rw [hkeep]
        · have hne : a ≠ x := fun heq ↦ hnx.1 (heq ▸ hxs)
          simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
          have := ih hnx.2 hxs
          omega
    have := hcnt pool.entryList hnd ha
    omega
  unfold allDistinctPairs
  rw [List.length_flatMap]
  have hmap :
      (pool.entryList.map fun a ↦ ((pool.entryList.filter fun b ↦ decide (a ≠ b)).map
        fun b ↦ (a, b)).length) =
      pool.entryList.map (fun _ ↦ pool.size - 1) := by
    refine List.map_congr_left fun a ha ↦ ?_
    rw [List.length_map, hfilt a ha, FixedPool.length_entryList]
  have hsum_const : ∀ (l : List V) (c : ℕ), (l.map fun _ ↦ c).sum = l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons _ t iht => simp only [List.map_cons, List.sum_cons, List.length_cons, iht]; ring
  rw [hmap, hsum_const, FixedPool.length_entryList]

/-- Full Algorithm 3 (`GRNND`, `main.tex:322-344`): executes `T₁` outer iterations, each running
`T₂` parallel `UPDATE_NEIGHBORS_PARALLEL` rounds followed by `REVERSE_EDGE_SAMPLING` with ratio `ρ`
whenever `t₁ ≠ T₁`. -/
noncomputable def grnnd [LinearOrder V] {R : ℕ} (pos : V → X)
    (T₁ T₂ : ℕ) (ρ : ℝ) (vertices : List V)
    (outerSched : ℕ → ℕ → DoubleBuffer V R → V → List (V × V)) (init : DoubleBuffer V R) :
    DoubleBuffer V R :=
  match T₁ with
  | 0 => init
  | t₁ + 1 =>
    let afterInner := grnndInnerLoop pos vertices (outerSched t₁) T₂ init
    match t₁ with
    | 0 => afterInner
    | k + 1 =>
      grnnd pos (k + 1) T₂ ρ vertices outerSched
        (reverseEdgeSampling pos afterInner vertices ρ)

/-- Directed graph `Digraph V` output by Algorithm 3 (`Graph(V, E)`, `main.tex:327`). -/
noncomputable def grnndDigraph [LinearOrder V] {R : ℕ} (pos : V → X)
    (T₁ T₂ : ℕ) (ρ : ℝ) (vertices : List V)
    (outerSched : ℕ → ℕ → DoubleBuffer V R → V → List (V × V)) (init : DoubleBuffer V R) :
    Digraph V :=
  (grnnd pos T₁ T₂ ρ vertices outerSched init).toDigraph

/-- Validity predicate for a state-dependent pair schedule: at every step and buffer `b`, every
vertex `v ∈ vertices` samples only distinct pairs from `b.readBuf v`. -/
def ValidStateSchedule {R : ℕ} (vertices : List V)
    (sched : ℕ → DoubleBuffer V R → V → List (V × V)) : Prop :=
  ∀ (k : ℕ) (b : DoubleBuffer V R), ∀ v ∈ vertices,
    ValidPairSchedule (b.readBuf v) (sched k b v)

private theorem grnndInnerLoop_preserves [LinearOrder V] {R : ℕ} (hR : 0 < R) (pos : V → X)
    (vertices : List V) (sched : ℕ → DoubleBuffer V R → V → List (V × V)) (T₂ : ℕ)
    {buf : DoubleBuffer V R}
    (hc : ∀ v, (buf.readBuf v).IsCompacted)
    (hd : ∀ v, (buf.readBuf v).IsDedup)
    (hlf : buf.IsLoopFree)
    (hempty : ∀ v, buf.writeBuf v = FixedPool.empty V R)
    (hvalid : ValidStateSchedule vertices sched) :
    let out := grnndInnerLoop pos vertices sched T₂ buf
    (∀ v, (out.readBuf v).IsCompacted) ∧
    (∀ v, (out.readBuf v).IsDedup) ∧
    (∀ v, (out.readBuf v).size ≤ R) ∧
    out.IsLoopFree ∧
    (∀ v, out.writeBuf v = FixedPool.empty V R) ∧
    (∀ v ∈ vertices, (out.readBuf v).minDist pos v ≤ (buf.readBuf v).minDist pos v) := by
  induction T₂ with
  | zero =>
    exact ⟨hc, hd, fun v ↦ (buf.readBuf v).size_le, hlf, hempty, fun _ _ ↦ le_rfl⟩
  | succ k ih =>
    obtain ⟨hck, hdk, _, hlfk, hempk, hmink⟩ := ih
    let cur := grnndInnerLoop pos vertices sched k buf
    have hstep_valid : ∀ v ∈ vertices, ValidPairSchedule (cur.readBuf v) (sched k cur v) :=
      hvalid k cur
    have hnoSelf : ∀ op ∈ allRoundOps pos cur vertices (sched k cur), op.1 ≠ op.2 :=
      allRoundOps_no_self_loop pos hlfk vertices fun v hv p hp ↦ (hstep_valid v hv p hp).1
    have hinv := updateNeighborsParallelWithOps_preserves_invariants pos hempk hnoSelf
    refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2, fun v hv ↦ ?_⟩
    have hmon := updateNeighborsParallel_nearest_neighbor_monotone hR pos hempk hv
      (hstep_valid v hv)
    exact hmon.trans (hmink v hv)

/-- **End-to-end invariant and monotonicity theorem for Algorithm 3 (`GRNND`,
`main.tex:322-344, 505-525`)**: assuming `0 < R`, a compacted, deduplicated, loop-free initial
`DoubleBuffer` with empty `writeBuf`, and valid distinct-pair schedules at every round, the final
GRNND output is compacted, deduplicated, loop-free, satisfies fixed out-degree `≤ R` at every
vertex, and never increases the nearest-neighbor distance of any vertex in `vertices`. -/
theorem grnnd_preserves_invariants [LinearOrder V] {R : ℕ} (hR : 0 < R) (pos : V → X)
    (T₁ T₂ : ℕ) (ρ : ℝ) (vertices : List V)
    (outerSched : ℕ → ℕ → DoubleBuffer V R → V → List (V × V)) {init : DoubleBuffer V R}
    (hc : ∀ v, (init.readBuf v).IsCompacted)
    (hd : ∀ v, (init.readBuf v).IsDedup)
    (hlf : init.IsLoopFree)
    (hempty : ∀ v, init.writeBuf v = FixedPool.empty V R)
    (hsched : ∀ t₁, ValidStateSchedule vertices (outerSched t₁)) :
    let out := grnnd pos T₁ T₂ ρ vertices outerSched init
    (∀ v, (out.readBuf v).IsCompacted) ∧
    (∀ v, (out.readBuf v).IsDedup) ∧
    (∀ v, (out.readBuf v).size ≤ R) ∧
    out.IsLoopFree ∧
    (∀ v, out.writeBuf v = FixedPool.empty V R) ∧
    (∀ v ∈ vertices, (out.readBuf v).minDist pos v ≤ (init.readBuf v).minDist pos v) := by
  induction T₁ generalizing init with
  | zero =>
    exact ⟨hc, hd, fun v ↦ (init.readBuf v).size_le, hlf, hempty, fun _ _ ↦ le_rfl⟩
  | succ t₁ ih =>
    have hinner := grnndInnerLoop_preserves hR pos vertices (outerSched t₁) T₂ hc hd hlf hempty
      (hsched t₁)
    cases t₁ with
    | zero =>
      exact hinner
    | succ k =>
      have hrev := reverseEdgeSampling_preserves_invariants pos hinner.1 hinner.2.1
        hinner.2.2.2.1 hinner.2.2.2.2.1 vertices ρ
      have hrest := ih hrev.1 hrev.2.1 hrev.2.2.2.1 hrev.2.2.2.2.1
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, fun v hv ↦ ?_⟩
      exact (hrest.2.2.2.2.2 v hv).trans ((hrev.2.2.2.2.2 v).trans (hinner.2.2.2.2.2 v hv))

end ReverseEdgeAndGrnnd

/-! ### Formalization Notes, Algorithmic Phenomena, and Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def pt1D (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

private theorem dist_pt1D (a b : ℝ) : dist (pt1D a) (pt1D b) = |a - b| := by
  rw [EuclideanSpace.dist_eq]
  simp [pt1D, Real.dist_eq, Real.sqrt_sq_eq_abs]

private noncomputable def pt2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y)

private theorem dist_pt2D (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2D x₁ y₁) (pt2D x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pt2D, Real.dist_eq, sq_abs]

/-- **Formalization Note (Equidistant-tie discrepancy between Algorithm 2 `≤` and Equation (2)
`<`, `main.tex:254, 366, 383`)**: on an equilateral triangle in `EuclideanSpace ℝ (Fin 2)` with side
length `1`, Algorithm 2 rejects the second neighbor (since `d(n₁, n₂) = 1 ≤ 1 = d(v, n₂)`),
whereas Equation (2) / Algorithm 4 does not trigger redirection (since `1 < max 1 1` is false). -/
theorem equilateral_tie_discrepancy_counterexample :
    ∃ (v n₁ n₂ : EuclideanSpace ℝ (Fin 2)),
      dist v n₁ = 1 ∧ dist v n₂ = 1 ∧ dist n₁ n₂ = 1 ∧
      dist n₂ n₁ ≤ dist v n₂ ∧
      ¬ rngRetain v n₁ n₂ ∧
      ¬ disorderedRedirectCond v n₁ n₂ := by
  let v := pt2D 0 0
  let n₁ := pt2D 1 0
  let n₂ := pt2D (1 / 2) (Real.sqrt 3 / 2)
  have hd01 : dist v n₁ = 1 := by
    rw [dist_pt2D]; norm_num
  have hd02 : dist v n₂ = 1 := by
    rw [dist_pt2D]
    have hsq : (0 - (1 : ℝ) / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq, Real.sqrt_one]
  have hd12 : dist n₁ n₂ = 1 := by
    rw [dist_pt2D]
    have hsq : (1 - (1 : ℝ) / 2) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq, Real.sqrt_one]
  refine ⟨v, n₁, n₂, hd01, hd02, hd12, ?_, ?_, ?_⟩
  · rw [dist_comm, hd12, hd02]
  · rw [rngRetain_iff_max_lt, hd01, hd02, hd12]
    norm_num
  · rw [disorderedRedirectCond_iff, hd01, hd02, hd12]
    norm_num

/-- **Formalization Note (Distinct-pair requirement in Algorithm 4 line 4, `main.tex:381`)**:
if a self-pair `(n, n)` with `n ≠ v` is evaluated in `evalVertexPairs`, Equation (2) triggers
because `d(n, n) = 0 < d(v, n)`, falsely marking `n ← ⊥` and emitting a self-loop `(n, n)`. -/
theorem self_pair_eviction_witness :
    ∃ (pos : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      pos 0 ≠ pos 1 ∧
      (1, 1) ∈ (evalVertexPairs pos 0 [(1, 1)]).redirects ∧
      (1 : Fin 2) ∈ (evalVertexPairs pos 0 [(1, 1)]).marked := by
  let pos : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ match v with | ⟨0, _⟩ => pt1D 0 | ⟨1, _⟩ => pt1D 1
  have hd01 : dist (pos 0) (pos 1) = 1 := by simp only [pos, dist_pt1D]; norm_num
  have hcond : disorderedRedirectCond (pos 0) (pos 1) (pos 1) := by
    rw [disorderedRedirectCond_iff, dist_self, max_self, hd01]
    norm_num
  have hclose : closerPair pos 0 1 1 = 1 := by
    rcases closerPair_mem pos 0 1 1 with h | h <;> exact h
  have hfar : fartherPair pos 0 1 1 = 1 := by
    rcases fartherPair_mem pos 0 1 1 with h | h <;> exact h
  refine ⟨pos, ?_, ?_, ?_⟩
  · intro heq
    have : dist (pos 0) (pos 1) = 0 := by rw [heq, dist_self]
    linarith
  · rw [mem_evalVertexPairs_redirects_iff]
    exact ⟨(1, 1), List.mem_cons_self, hcond, by simp [hclose, hfar]⟩
  · rw [mem_evalVertexPairs_marked_iff]
    exact ⟨(1, 1), List.mem_cons_self, hcond, hfar.symm⟩

/-- **Synchronous parallel sorted convergence trap (`Section 3.1`, `main.tex:347-349`)**: on an
isosceles triangle `a = (0, 0), b = (1, 0), c = (1/2, 2)` in `EuclideanSpace ℝ (Fin 2)` with initial
lists `N_a = [b, c]` and `N_b = [a, c]`, simultaneous sorted `UPDATE_NEIGHBORS` prunes `c` at `a`
while redirecting `c → N_b` and concurrently prunes `c` at `b` while redirecting `c → N_a`, causing
mutual reinsertion that leaves both neighbor sets unchanged. -/
theorem parallel_sorted_symmetric_reinsertion_trap :
    ∃ (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (updateNeighbors pos 0 2 [1, 2]).refined = [1] ∧
      (1, 2) ∈ (updateNeighbors pos 0 2 [1, 2]).redirects ∧
      (updateNeighbors pos 1 2 [0, 2]).refined = [0] ∧
      (0, 2) ∈ (updateNeighbors pos 1 2 [0, 2]).redirects := by
  let pos : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt2D 0 0
      | ⟨1, _⟩ => pt2D 1 0
      | ⟨2, _⟩ => pt2D (1 / 2) 2
  have hd01 : dist (pos 0) (pos 1) = 1 := by
    change dist (pt2D 0 0) (pt2D 1 0) = 1
    rw [dist_pt2D]; norm_num
  have hd10 : dist (pos 1) (pos 0) = 1 := by rw [dist_comm, hd01]
  have hd02 : dist (pos 0) (pos 2) = Real.sqrt (17 / 4) := by
    change dist (pt2D 0 0) (pt2D (1 / 2) 2) = _
    rw [dist_pt2D]; norm_num
  have hd12 : dist (pos 1) (pos 2) = Real.sqrt (17 / 4) := by
    change dist (pt2D 1 0) (pt2D (1 / 2) 2) = _
    rw [dist_pt2D]; norm_num
  have hlt1 : (1 : ℝ) < Real.sqrt (17 / 4) := by
    have h1 : Real.sqrt 1 < Real.sqrt (17 / 4) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using h1
  have hout0 : updateNeighbors pos 0 2 [1, 2] = ⟨[1], [(1, 2)]⟩ :=
    updateNeighbors_pair_redirect pos (by decide) (by rw [hd01, hd02]; exact hlt1)
      (by rw [dist_comm, hd12, hd02])
  have hout1 : updateNeighbors pos 1 2 [0, 2] = ⟨[0], [(0, 2)]⟩ :=
    updateNeighbors_pair_redirect pos (by decide) (by rw [hd10, hd12]; exact hlt1)
      (by rw [dist_comm, hd02, hd12])
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · rw [hout0]
  · rw [hout0]; simp
  · rw [hout1]
  · rw [hout1]; simp

/-- **Disordered exploration breaks central-hub concentration (`Section 3.1, 3.3`,
`main.tex:319, 349, 413`)**: on the 4-point line `v₁ = 0, v₂ = 1, v₄ = 3, v₅ = 4` in
`EuclideanSpace ℝ (Fin 1)` with candidate pool `{v₂, v₄, v₅}` at `v₁`:
- ascending sorted `UPDATE_NEIGHBORS` redirects BOTH `v₄` and `v₅` solely onto the central hub `v₂`
  (never connecting `v₄` to `v₅`),
- disordered evaluation of `(v₄, v₅)` before `v₂` redirects `v₅` directly to `v₄` along the
  strictly shorter edge of length `1 < 3`. -/
theorem disordered_breaks_central_hub_concentration :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 1)),
      (updateNeighbors pos 0 3 [1, 2, 3]).redirects = [(1, 2), (1, 3)] ∧
      (2, 3) ∈ (evalVertexPairs pos 0 [(2, 3)]).redirects ∧
      dist (pos 2) (pos 3) < dist (pos 1) (pos 3) := by
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt1D 0
      | ⟨1, _⟩ => pt1D 1
      | ⟨2, _⟩ => pt1D 3
      | ⟨3, _⟩ => pt1D 4
  have hd01 : dist (pos 0) (pos 1) = 1 := by simp only [pos, dist_pt1D]; norm_num
  have hd02 : dist (pos 0) (pos 2) = 3 := by simp only [pos, dist_pt1D]; norm_num
  have hd03 : dist (pos 0) (pos 3) = 4 := by simp only [pos, dist_pt1D]; norm_num
  have hd21 : dist (pos 2) (pos 1) = 2 := by simp only [pos, dist_pt1D]; norm_num
  have hd31 : dist (pos 3) (pos 1) = 3 := by simp only [pos, dist_pt1D]; norm_num
  have hd23 : dist (pos 2) (pos 3) = 1 := by simp only [pos, dist_pt1D]; norm_num
  have hd13 : dist (pos 1) (pos 3) = 3 := by rw [dist_comm, hd31]
  have hout : updateNeighbors pos 0 3 [1, 2, 3] = ⟨[1], [(1, 2), (1, 3)]⟩ :=
    updateNeighbors_triple_redirect pos (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hcond : disorderedRedirectCond (pos 0) (pos 2) (pos 3) := by
    rw [disorderedRedirectCond_iff, hd02, hd03, hd23]
    norm_num
  have hpair := closerPair_fartherPair_of_lt pos (v := (0 : Fin 4)) (n₁ := 2) (n₂ := 3)
    (by linarith)
  refine ⟨pos, ?_, ?_, ?_⟩
  · rw [hout]
  · rw [mem_evalVertexPairs_redirects_iff]
    exact ⟨(2, 3), List.mem_cons_self, hcond, by simp [hpair.1, hpair.2]⟩
  · linarith

/-- **Joint non-vacuity witness on a non-degenerate intended-domain Euclidean dataset**:
4 distinct points in `EuclideanSpace ℝ (Fin 2)` with capacity `R = 2`, `T₁ = 2`, `T₂ = 2`,
sampling ratio `ρ = 1 / 2`, and the non-empty exhaustive distinct-pair schedule `allDistinctPairs`,
simultaneously inhabiting all standing hypotheses of `grnnd_preserves_invariants`,
`warpDistance_eq_dist`, and `sampleCount_lt_of_lt_one`. -/
theorem grnnd_intended_domain_nonvacuity :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)) (init : DoubleBuffer (Fin 4) 2)
      (outerSched : ℕ → ℕ → DoubleBuffer (Fin 4) 2 → Fin 4 → List (Fin 4 × Fin 4)),
      Function.Injective pos ∧
      (∀ v, (init.readBuf v).IsCompacted) ∧
      (∀ v, (init.readBuf v).IsDedup) ∧
      (∀ v, (init.readBuf v).size = 2) ∧
      init.IsLoopFree ∧
      (∀ v, init.writeBuf v = FixedPool.empty (Fin 4) 2) ∧
      (∀ v, (outerSched 0 0 init v).length = 2) ∧
      (∀ v, ((grnnd pos 2 2 (1 / 2) (List.finRange 4) outerSched init).readBuf v).IsCompacted) ∧
      (∀ v, ((grnnd pos 2 2 (1 / 2) (List.finRange 4) outerSched init).readBuf v).IsDedup) ∧
      (grnnd pos 2 2 (1 / 2) (List.finRange 4) outerSched init).IsLoopFree ∧
      (∀ v, ((grnnd pos 2 2 (1 / 2) (List.finRange 4) outerSched init).readBuf v).minDist pos v ≤
        (init.readBuf v).minDist pos v) ∧
      sampleCount (1 / 2) 2 < 2 := by
  let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => pt2D 0 0
      | ⟨1, _⟩ => pt2D 1 0
      | ⟨2, _⟩ => pt2D 0 2
      | ⟨3, _⟩ => pt2D 3 4
  let initRead : Fin 4 → FixedPool (Fin 4) 2 :=
    fun v ↦ match v with
      | ⟨0, _⟩ => ⟨fun i ↦ match i with | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 2⟩
      | ⟨1, _⟩ => ⟨fun i ↦ match i with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 3⟩
      | ⟨2, _⟩ => ⟨fun i ↦ match i with | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 3⟩
      | ⟨3, _⟩ => ⟨fun i ↦ match i with | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 2⟩
  let init : DoubleBuffer (Fin 4) 2 := DoubleBuffer.ofRead initRead
  let outerSched : ℕ → ℕ → DoubleBuffer (Fin 4) 2 → Fin 4 → List (Fin 4 × Fin 4) :=
    fun _ _ b v ↦ allDistinctPairs (b.readBuf v)
  have hinj : Function.Injective pos := by
    intro a b hab
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hab
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [pos, pt2D] at h0 h1
  have hsz : ∀ v : Fin 4, (init.readBuf v).size = 2 := by
    intro v
    rw [DoubleBuffer.ofRead_readBuf, FixedPool.size_eq_cap_iff]
    intro i
    fin_cases v <;> fin_cases i <;> rfl
  have hc : ∀ v : Fin 4, (init.readBuf v).IsCompacted := by
    intro v
    rw [FixedPool.isCompacted_iff]
    intro i
    rw [hsz v, DoubleBuffer.ofRead_readBuf]
    fin_cases v <;> fin_cases i <;> decide
  have hd : ∀ v : Fin 4, (init.readBuf v).IsDedup := by
    intro v
    rw [FixedPool.isDedup_iff, DoubleBuffer.ofRead_readBuf]
    intro i j w hi hj
    fin_cases v <;> fin_cases i <;> fin_cases j <;> first
      | rfl
      | (have h1 := Option.some.inj hi.symm; have h2 := Option.some.inj hj.symm;
         have heq := h1.symm.trans h2; exact (by decide : _ ≠ _) heq |>.elim)
  have hlf : init.IsLoopFree := by
    rw [DoubleBuffer.isLoopFree_iff]
    intro v hmem
    rw [DoubleBuffer.ofRead_readBuf, FixedPool.mem_iff] at hmem
    rcases hmem with ⟨i, hi⟩
    fin_cases v <;> fin_cases i <;> exact (by decide : (some _ : Option (Fin 4)) ≠ some _) hi
  have hemp : ∀ v : Fin 4, init.writeBuf v = FixedPool.empty (Fin 4) 2 :=
    DoubleBuffer.ofRead_writeBuf initRead
  have hsched : ∀ t₁, ValidStateSchedule (List.finRange 4) (outerSched t₁) :=
    fun _ _ b v _ ↦ validPairSchedule_allDistinctPairs (b.readBuf v)
  have hpairLen : ∀ v : Fin 4, (outerSched 0 0 init v).length = 2 := by
    intro v
    change (allDistinctPairs (init.readBuf v)).length = 2
    rw [length_allDistinctPairs_of_isDedup (hd v), hsz v]
  have hmain := grnnd_preserves_invariants (by omega) pos 2 2 (1 / 2) (List.finRange 4)
    outerSched hc hd hlf hemp hsched
  refine ⟨pos, init, outerSched, hinj, hc, hd, hsz, hlf, hemp, hpairLen,
    hmain.1, hmain.2.1, hmain.2.2.2.1,
    fun v ↦ hmain.2.2.2.2.2 v (List.mem_finRange v),
    sampleCount_lt_of_lt_one (by norm_num) (by omega)⟩

end Witnesses

end Papers.arxiv_2510_02774

end
