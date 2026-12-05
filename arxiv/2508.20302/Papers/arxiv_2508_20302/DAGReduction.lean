module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import «Papers».arxiv_2508_20302.Distances

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing Clustered DAGs to Shallow Graphs (Section 3.1)

Formalizes Section 3.1 (Lemma 3.4, `lem:hopsetreductionDAG`) of Haeupler–Jiang–Saranurak,
*Reducing Shortcut and Hopset Constructions to Shallow Graphs* (`arXiv:2508.20302`), together
with compiling counterexamples to literal `λ`-block grouping and the literal `2 log_λ n`
iteration count.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.groupFactor`: sharp grouping factor
  `k = ⌊(λ * h + 1) / (h + 1)⌋` satisfying `k * h + (k - 1) ≤ λ * h`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.mergeBlocks`: merges consecutive topological blocks
  into chunks of size `k`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.dagReduction`: recursive algorithm `A_DAG`
  reducing a `λ * h`-clustered DAG to shallow-graph oracle calls.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.dagReduction_spec`: Lemma 3.4
  (`lem:hopsetreductionDAG`) with exact hopset quality, general-`a` and small-`a` size bounds,
  oracle-call count, and maximum queried graph size.
- `Papers.«arxiv-2508.20302».WeightedDigraph.literal_lambda_grouping_exceeds_hopbound`:
  compiling counterexample showing literal `λ`-block grouping yields minimum hoplength
  `λ * h + (λ - 1) > λ * h`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.literal_two_log_bound_exceeded`: compiling
  counterexample showing `dagIters 9 10 = 3 > 2 * log_9 10`.
-/

public section

namespace Papers.arxiv_2508_20302

open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Grouping factor and iteration bounds -/

/-- Sharp consecutive-block grouping factor `k = ⌊(λ * h + 1) / (h + 1)⌋`, chosen so that
a walk crossing `k` blocks of hopbound `h` separated by `k - 1` inter-block edges uses at
most `k * h + (k - 1) ≤ λ * h` hops. -/
@[expose]
def groupFactor (lam h : ℕ) : ℕ :=
  (lam * h + 1) / (h + 1)

/-- `groupFactor lam h * h + (groupFactor lam h - 1) ≤ lam * h`. -/
theorem groupFactor_hop_bound (lam h : ℕ) :
    groupFactor lam h * h + (groupFactor lam h - 1) ≤ lam * h := by
  have hmul : groupFactor lam h * (h + 1) ≤ lam * h + 1 := by
    rw [mul_comm]
    exact Nat.mul_div_le (lam * h + 1) (h + 1)
  rcases Nat.eq_zero_or_pos (groupFactor lam h) with h0 | hpos
  · simp [h0]
  · have : groupFactor lam h * (h + 1) = groupFactor lam h * h + groupFactor lam h := by ring
    omega

/-- For `lam ≥ 9` and `h ≥ 9`, `8 ≤ groupFactor lam h`. -/
theorem eight_le_groupFactor {lam h : ℕ} (hlam : 9 ≤ lam) (hh : 9 ≤ h) :
    8 ≤ groupFactor lam h := by
  unfold groupFactor
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h2 : 9 * h ≤ lam * h := Nat.mul_le_mul_right h hlam
  omega

/-- For `lam ≥ 9` and `h ≥ 9`, `lam ≤ (groupFactor lam h) ^ 2`. -/
theorem le_groupFactor_sq {lam h : ℕ} (hlam : 9 ≤ lam) (hh : 9 ≤ h) :
    lam ≤ (groupFactor lam h) ^ 2 := by
  have hk8 : 8 ≤ groupFactor lam h := eight_le_groupFactor hlam hh
  by_cases hsmall : lam ≤ 64
  · calc lam ≤ 64 := hsmall
      _ = 8 ^ 2 := by norm_num
      _ ≤ (groupFactor lam h) ^ 2 := Nat.pow_le_pow_left hk8 2
  · have hlam65 : 65 ≤ lam := by omega
    have hk_lower : (8 * lam) / 10 ≤ groupFactor lam h := by
      unfold groupFactor
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hdiv : 10 * ((8 * lam) / 10) ≤ 8 * lam := Nat.mul_div_le (8 * lam) 10
      have h10 : 10 * ((8 * lam) / 10 * (h + 1)) ≤ 10 * (lam * h + 1) := by
        have hstep : 10 * ((8 * lam) / 10 * (h + 1)) = (10 * ((8 * lam) / 10)) * (h + 1) := by ring
        rw [hstep]
        have hprod1 : (10 * ((8 * lam) / 10)) * (h + 1) ≤ (8 * lam) * (h + 1) :=
          Nat.mul_le_mul_right (h + 1) hdiv
        nlinarith
      omega
    have hmod : (8 * lam) % 10 < 10 := Nat.mod_lt _ (by omega)
    have hdm : 10 * ((8 * lam) / 10) + (8 * lam) % 10 = 8 * lam := Nat.div_add_mod (8 * lam) 10
    have hq : 8 * lam ≤ 10 * groupFactor lam h + 9 := by omega
    nlinarith

/-- Number of iterations `dagIters k z` needed to reduce `z` blocks to `≤ 1` by repeated
ceiling division `z ↦ ⌈z / k⌉` (for `k ≥ 2`), including the final single-block call. -/
@[expose]
def dagIters (k : ℕ) (z : ℕ) : ℕ :=
  if hk : k ≤ 1 then z
  else if hz : z ≤ 1 then z
  else 1 + dagIters k ((z + k - 1) / k)
termination_by z
decreasing_by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hprod : z + k ≤ z * k := by nlinarith
  omega

/-- `dagIters k 0 = 0`. -/
@[simp]
theorem dagIters_zero (k : ℕ) : dagIters k 0 = 0 := by
  rw [dagIters]
  split_ifs <;> first | rfl | omega

/-- `dagIters k 1 = 1`. -/
@[simp]
theorem dagIters_one (k : ℕ) : dagIters k 1 = 1 := by
  rw [dagIters]
  split_ifs <;> first | rfl | omega

/-- Unfolding equation for `dagIters k z` when `2 ≤ k` and `2 ≤ z`. -/
theorem dagIters_eq_succ {k z : ℕ} (hk : 2 ≤ k) (hz : 2 ≤ z) :
    dagIters k z = 1 + dagIters k ((z + k - 1) / k) := by
  conv_lhs => rw [dagIters]
  have h1 : ¬k ≤ 1 := by omega
  have h2 : ¬z ≤ 1 := by omega
  simp [h1, h2]

/-- For `2 ≤ k` and `2 ≤ z`, `k ^ (dagIters k z - 2) < z`. -/
theorem dagIters_pow_lt {k z : ℕ} (hk : 2 ≤ k) (hz : 2 ≤ z) :
    k ^ (dagIters k z - 2) < z := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    rw [dagIters_eq_succ hk hz]
    set z' := (z + k - 1) / k
    have hz'_pos : 1 ≤ z' := Nat.div_pos (by omega) (by omega)
    have hz'_lt : z' < z := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : z + k ≤ z * k := by nlinarith
      omega
    by_cases hz'1 : z' ≤ 1
    · have hz'eq : z' = 1 := by omega
      rw [hz'eq, dagIters_one]
      simp; omega
    · have hz'2 : 2 ≤ z' := by omega
      have hrec := ih z' hz'_lt hz'2
      have hge2 : 2 ≤ dagIters k z' := by
        rw [dagIters_eq_succ hk hz'2]
        have : 1 ≤ dagIters k ((z' + k - 1) / k) := by
          have hpos : 1 ≤ (z' + k - 1) / k := Nat.div_pos (by omega) (by omega)
          rcases eq_or_lt_of_le hpos with h1 | hgt
          · rw [← h1, dagIters_one]
          · rw [dagIters_eq_succ hk (by omega)]; omega
        omega
      have hexp : 1 + dagIters k z' - 2 = (dagIters k z' - 2) + 1 := by omega
      rw [hexp, pow_succ]
      have hdiv_le : k * (z' - 1) < z := by
        have hmul : k * z' ≤ z + k - 1 := Nat.mul_div_le (z + k - 1) k
        have hsub : k * (z' - 1) + k = k * z' := by
          have : z' = (z' - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        omega
      calc k ^ (dagIters k z' - 2) * k ≤ (z' - 1) * k := Nat.mul_le_mul_right k (by omega)
        _ = k * (z' - 1) := mul_comm _ _
        _ < z := hdiv_le

/-- Logarithmic upper bound on `dagIters (groupFactor lam h) z`:
for `lam ≥ 9`, `h ≥ 9`, and `z ≤ n`,
`dagIters (groupFactor lam h) z ≤ 4 * max 1 (log n / log λ)`. -/
theorem dagIters_groupFactor_le {lam h n z : ℕ} (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (hz : z ≤ n) :
    (dagIters (groupFactor lam h) z : ℝ) ≤
      4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) := by
  set k := groupFactor lam h
  have hk8 : 8 ≤ k := eight_le_groupFactor hlam hh
  have hk2 : 2 ≤ k := by omega
  have hmax1 : (1 : ℝ) ≤ max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) := le_max_left _ _
  by_cases hz2 : z ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz2 with rfl | rfl
    · simp only [dagIters_zero, Nat.cast_zero]; linarith
    · simp only [dagIters_one, Nat.cast_one]; linarith
  · have hz_ge2 : 2 ≤ z := by omega
    have hpow : k ^ (dagIters k z - 2) < z := dagIters_pow_lt hk2 hz_ge2
    have hpow_n : ((k ^ (dagIters k z - 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans hpow.le hz
    have hk_pos : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlam_pos : (1 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 1 < lam)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_pos
    have hloglam_pos : 0 < Real.log (lam : ℝ) := Real.log_pos hlam_pos
    have hsq : (lam : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast le_groupFactor_sq hlam hh
    have hlog_cmp : Real.log (lam : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hsq
      rwa [Real.log_pow] at h1
    have hpow_log : ((dagIters k z - 2 : ℕ) : ℝ) * Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_n
      rwa [Nat.cast_pow, Real.log_pow] at h1
    have hsub_le : ((dagIters k z - 2 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) := by
      have h1 : ((dagIters k z - 2 : ℕ) : ℝ) * Real.log (lam : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        calc ((dagIters k z - 2 : ℕ) : ℝ) * Real.log (lam : ℝ)
            ≤ ((dagIters k z - 2 : ℕ) : ℝ) * (2 * Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_cmp (Nat.cast_nonneg _)
          _ = 2 * (((dagIters k z - 2 : ℕ) : ℝ) * Real.log (k : ℝ)) := by ring
          _ ≤ 2 * Real.log (n : ℝ) := by linarith
      rw [mul_div_assoc', le_div_iff₀ hloglam_pos]
      linarith
    have hge2 : 2 ≤ dagIters k z := by
      rw [dagIters_eq_succ hk2 hz_ge2]
      have hpos : 1 ≤ (z + k - 1) / k := Nat.div_pos (by omega) (by omega)
      rcases eq_or_lt_of_le hpos with h1 | hgt
      · rw [← h1, dagIters_one]
      · rw [dagIters_eq_succ hk2 (by omega)]; omega
    have hcast : (dagIters k z : ℝ) = ((dagIters k z - 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (Nat.sub_add_cancel hge2).symm
    have hmax_log : Real.log (n : ℝ) / Real.log (lam : ℝ) ≤
        max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) := le_max_right _ _
    linarith

/-! ### Block-restricted graphs and topological invariants -/

/-- Block-diagonal subgraph `G̃ = ⋃_{C ∈ blocks} G[C]`, retaining edges whose endpoints belong
to a common block `C ∈ blocks`. -/
@[expose]
def blockGraph [DecidableEq V] (G : WeightedDigraph V) (blocks : List (Finset V)) :
    WeightedDigraph V where
  weight u v := if ∃ C ∈ blocks, u ∈ C ∧ v ∈ C then G.weight u v else none

/-- Adjacency in `blockGraph G blocks`. -/
theorem adj_blockGraph_iff [DecidableEq V] (G : WeightedDigraph V) (blocks : List (Finset V))
    (u v : V) :
    (blockGraph G blocks).Adj u v ↔ (∃ C ∈ blocks, u ∈ C ∧ v ∈ C) ∧ G.Adj u v := by
  simp only [Adj, blockGraph]
  split_ifs with h <;> simp [h]

/-- Edge length in `blockGraph G blocks` equals edge length in `G`. -/
theorem edgeLen_blockGraph [DecidableEq V] (G : WeightedDigraph V) (blocks : List (Finset V))
    {u v : V} (h : (blockGraph G blocks).Adj u v) :
    (blockGraph G blocks).edgeLen h = G.edgeLen ((adj_blockGraph_iff G blocks u v).mp h).2 := by
  have hB := ((adj_blockGraph_iff G blocks u v).mp h).1
  simp [edgeLen, blockGraph, hB]

/-- `blockGraph` has no more edges than `G`. -/
theorem edgeCount_blockGraph_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (blocks : List (Finset V)) : (blockGraph G blocks).edgeCount ≤ G.edgeCount := by
  refine Finset.card_le_card fun e he ↦ ?_
  exact (mem_edgeSet G e).mpr ((adj_blockGraph_iff G blocks e.1 e.2).mp ((mem_edgeSet _ e).mp he)).2

/-- When `blocks` has length `1` and covers `V`, `blockGraph G blocks = G`. -/
theorem blockGraph_singleton_eq [DecidableEq V] {G : WeightedDigraph V}
    {C : Finset V} (hcov : ∀ v : V, v ∈ C) :
    blockGraph G [C] = G := by
  ext u v
  simp [blockGraph, hcov u, hcov v]

/-- In a pairwise disjoint list of blocks, a vertex belongs to at most one index. -/
theorem unique_block_index {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint)
    {i j : Fin blocks.length} {v : V} (hi : v ∈ blocks[i]) (hj : v ∈ blocks[j]) : i = j := by
  by_contra hne
  have hlt_or_gt : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
  rcases hlt_or_gt with hlt | hgt
  · have hd : Disjoint blocks[i.1] blocks[j.1] :=
      List.pairwise_iff_getElem.mp hdisj i.1 j.1 i.2 j.2 hlt
    exact Finset.disjoint_left.mp hd hi hj
  · have hd : Disjoint blocks[j.1] blocks[i.1] :=
      List.pairwise_iff_getElem.mp hdisj j.1 i.1 j.2 i.2 hgt
    exact Finset.disjoint_left.mp hd hj hi

/-- Any topological block order on `V` has at most `Fintype.card V` blocks. -/
theorem length_le_card_of_topo [Fintype V] {G : WeightedDigraph V} {blocks : List (Finset V)}
    (htopo : IsTopologicalBlockOrder G blocks) : blocks.length ≤ Fintype.card V := by
  classical
  let pick : Fin blocks.length → V := fun i ↦ (htopo.nonempty blocks[i] (List.getElem_mem _)).choose
  have hpick_mem : ∀ i : Fin blocks.length, pick i ∈ blocks[i] :=
    fun i ↦ (htopo.nonempty blocks[i] (List.getElem_mem _)).choose_spec
  have hinj : Function.Injective pick := by
    intro i j hij
    exact unique_block_index htopo.pairwise_disjoint (hpick_mem i) (hij ▸ hpick_mem j)
  simpa using Fintype.card_le_of_injective pick hinj

/-- Any walk in `blockGraph G blocks` stays within the starting block `C`. -/
theorem walk_blockGraph_mem_block [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint) {C : Finset V}
    (hC : C ∈ blocks) {u v : V} (p : Walk (blockGraph G blocks) u v) (hu : u ∈ C) :
    v ∈ C ∧ ∀ x ∈ p.vertices, x ∈ C := by
  induction p with
  | nil =>
    refine ⟨hu, fun x hx ↦ ?_⟩
    simp only [Walk.vertices, List.mem_singleton] at hx
    rwa [hx]
  | @cons a b c h p ih =>
    obtain ⟨⟨C', hC', ha', hb'⟩, _⟩ := (adj_blockGraph_iff G blocks a b).mp h
    obtain ⟨i, hi, hCi⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨j, hj, hCj⟩ := List.mem_iff_getElem.mp hC'
    have hui : a ∈ blocks[Fin.mk i hi] := by simpa [hCi] using hu
    have haj : a ∈ blocks[Fin.mk j hj] := by simpa [hCj] using ha'
    have hij : Fin.mk i hi = Fin.mk j hj := unique_block_index hdisj hui haj
    have hCC' : C = C' := by
      rw [← hCi, ← hCj]
      exact congrArg (fun idx : Fin blocks.length ↦ blocks[idx]) hij
    subst hCC'
    obtain ⟨hc, hv⟩ := ih hb'
    exact ⟨hc, fun x hx ↦ by
      simp only [Walk.vertices, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact hu
      · exact hv x hmem⟩

/-- In a topological block order, every walk in `G` has non-decreasing block indices. -/
theorem walk_topo_index_le [Fintype V] {G : WeightedDigraph V} {blocks : List (Finset V)}
    (htopo : IsTopologicalBlockOrder G blocks) {u v : V} (p : Walk G u v)
    {i j : Fin blocks.length} (hu : u ∈ blocks[i]) (hv : v ∈ blocks[j]) : i.1 ≤ j.1 := by
  induction p generalizing i with
  | nil =>
    have hij := unique_block_index htopo.pairwise_disjoint hu hv
    simp [hij]
  | @cons a b c h p ih =>
    obtain ⟨C, hC, hbC⟩ := htopo.covers b
    obtain ⟨k, hk, hCk⟩ := List.mem_iff_getElem.mp hC
    let fk : Fin blocks.length := ⟨k, hk⟩
    have hb : b ∈ blocks[fk] := by simpa [fk, hCk] using hbC
    exact le_trans (htopo.topo i fk hu hb h) (ih hb hv)

/-- In a topological block order, every walk in `G` starting and ending in the same block
`blocks[i]` stays completely inside `blocks[i]`. -/
theorem walk_stays_in_block_of_topo [Fintype V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (htopo : IsTopologicalBlockOrder G blocks)
    {i : Fin blocks.length} {u v : V} (p : Walk G u v)
    (hu : u ∈ blocks[i]) (hv : v ∈ blocks[i]) :
    ∀ x ∈ p.vertices, x ∈ blocks[i] := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.vertices, List.mem_singleton] at hx
    rwa [hx]
  | @cons a b c h p ih =>
    obtain ⟨C, hC, hbC⟩ := htopo.covers b
    obtain ⟨k, hk, hCk⟩ := List.mem_iff_getElem.mp hC
    let fk : Fin blocks.length := ⟨k, hk⟩
    have hb : b ∈ blocks[fk] := by simpa [fk, hCk] using hbC
    have h1 : i.1 ≤ fk.1 := htopo.topo i fk hu hb h
    have h2 : fk.1 ≤ i.1 := walk_topo_index_le htopo p hb hv
    have hik : fk = i := Fin.ext (le_antisymm h2 h1)
    have hbi : b ∈ blocks[i] := hik ▸ hb
    intro x hx
    simp only [Walk.vertices, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hu
    · exact ih hbi hv x hmem

/-- Lift a walk in `G` whose vertices all lie in `S` into `G.restrict S` preserving hoplength
and weight. -/
def walkToRestrict [DecidableEq V] {G : WeightedDigraph V} {S : Finset V} {u v : V}
    (p : Walk G u v) (hmem : ∀ x ∈ p.vertices, x ∈ S) : Walk (G.restrict S) u v :=
  match p with
  | .nil => .nil
  | .cons h q =>
    .cons
      ((adj_restrict_iff G S _ _).mpr
        ⟨hmem _ (Walk.start_mem_vertices (.cons h q)),
         hmem _ (List.mem_cons_of_mem _ q.start_mem_vertices), h⟩)
      (walkToRestrict q (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)))

/-- `walkToRestrict` preserves `hopLength`. -/
@[simp]
theorem walkToRestrict_hopLength [DecidableEq V] {G : WeightedDigraph V} {S : Finset V}
    {u v : V} (p : Walk G u v) (hmem : ∀ x ∈ p.vertices, x ∈ S) :
    (walkToRestrict p hmem).hopLength = p.hopLength := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkToRestrict, ih]

/-- `walkToRestrict` preserves `weight`. -/
@[simp]
theorem walkToRestrict_weight [DecidableEq V] {G : WeightedDigraph V} {S : Finset V}
    {u v : V} (p : Walk G u v) (hmem : ∀ x ∈ p.vertices, x ∈ S) :
    (walkToRestrict p hmem).weight = p.weight := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkToRestrict, edgeLen_restrict, ih]

/-- Embed a walk from `G.restrict S` into `G.restrict T` whenever `S ⊆ T`. -/
def walkRestrictMono [DecidableEq V] {G : WeightedDigraph V} {S T : Finset V} (hST : S ⊆ T)
    {u v : V} (p : Walk (G.restrict S) u v) : Walk (G.restrict T) u v :=
  p.map (fun h ↦
    have hx := (adj_restrict_iff G S _ _).mp h
    (adj_restrict_iff G T _ _).mpr ⟨hST hx.1, hST hx.2.1, hx.2.2⟩)

@[simp]
theorem walkRestrictMono_hopLength [DecidableEq V] {G : WeightedDigraph V} {S T : Finset V}
    (hST : S ⊆ T) {u v : V} (p : Walk (G.restrict S) u v) :
    (walkRestrictMono hST p).hopLength = p.hopLength :=
  p.hopLength_map (fun h ↦
    have hx := (adj_restrict_iff G S _ _).mp h
    (adj_restrict_iff G T _ _).mpr ⟨hST hx.1, hST hx.2.1, hx.2.2⟩)

@[simp]
theorem walkRestrictMono_weight [DecidableEq V] {G : WeightedDigraph V} {S T : Finset V}
    (hST : S ⊆ T) {u v : V} (p : Walk (G.restrict S) u v) :
    (walkRestrictMono hST p).weight = p.weight :=
  p.weight_map_eq
    (fun h ↦
      have hx := (adj_restrict_iff G S _ _).mp h
      (adj_restrict_iff G T _ _).mpr ⟨hST hx.1, hST hx.2.1, hx.2.2⟩)
    (fun h ↦ by simp [edgeLen_restrict])

/-- For vertices in the same block `C` of a pairwise disjoint family, distances in
`blockGraph G blocks` coincide with distances in `G.restrict C`. -/
theorem dist_blockGraph_eq_restrict [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint) {C : Finset V}
    (hC : C ∈ blocks) {u v : V} (hu : u ∈ C) :
    (blockGraph G blocks).dist u v = (G.restrict C).dist u v := by
  apply le_antisymm
  · refine dist_le_of_map ?_ ?_ u v
    · intro x y h
      have hx := (adj_restrict_iff G C x y).mp h
      exact (adj_blockGraph_iff G blocks x y).mpr ⟨⟨C, hC, hx.1, hx.2.1⟩, hx.2.2⟩
    · intro x y h
      simp [edgeLen_blockGraph, edgeLen_restrict]
  · refine le_dist_of_forall_walk fun p ↦ ?_
    have hv := walk_blockGraph_mem_block hdisj hC p hu
    have hveq : (p.map (fun h ↦ ((adj_blockGraph_iff G blocks _ _).mp h).2)).vertices =
        p.vertices := by
      clear hv hu
      induction p with
      | nil => rfl
      | cons _ _ ih => simp [Walk.map, Walk.vertices, ih]
    let q := walkToRestrict (p.map (fun h ↦ ((adj_blockGraph_iff G blocks _ _).mp h).2))
      (by rw [hveq]; exact hv.2)
    have hwt : q.weight = p.weight := by
      simp only [q, walkToRestrict_weight]
      exact p.weight_map_eq _ (fun h ↦ by simp [edgeLen_blockGraph])
    rw [← hwt]
    exact dist_le_walk_weight q

/-- Same equality for `hopDist` inside a block `C` of a pairwise disjoint family. -/
theorem hopDist_blockGraph_eq_restrict [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint) {C : Finset V}
    (hC : C ∈ blocks) (h : ℕ) {u v : V} (hu : u ∈ C) :
    (blockGraph G blocks).hopDist h u v = (G.restrict C).hopDist h u v := by
  apply le_antisymm
  · refine hopDist_le_of_map ?_ ?_ h u v
    · intro x y hadj
      have hx := (adj_restrict_iff G C x y).mp hadj
      exact (adj_blockGraph_iff G blocks x y).mpr ⟨⟨C, hC, hx.1, hx.2.1⟩, hx.2.2⟩
    · intro x y hadj
      simp [edgeLen_blockGraph, edgeLen_restrict]
  · refine le_hopDist_of_forall_walk fun p hp ↦ ?_
    have hv := walk_blockGraph_mem_block hdisj hC p hu
    have hveq : (p.map (fun h ↦ ((adj_blockGraph_iff G blocks _ _).mp h).2)).vertices =
        p.vertices := by
      clear hv hu hp
      induction p with
      | nil => rfl
      | cons _ _ ih => simp [Walk.map, Walk.vertices, ih]
    let q := walkToRestrict (p.map (fun h ↦ ((adj_blockGraph_iff G blocks _ _).mp h).2))
      (by rw [hveq]; exact hv.2)
    have hlen : q.hopLength ≤ h := by simpa [q] using hp
    have hwt : q.weight = p.weight := by
      simp only [q, walkToRestrict_weight]
      exact p.weight_map_eq _ (fun h ↦ by simp [edgeLen_blockGraph])
    rw [← hwt]
    exact hopDist_le_walk_weight q hlen

/-- If every block `C ∈ blocks` has `α`-approx hopbound `H` in `G.restrict C` (and blocks are
pairwise disjoint and cover `V`), then `blockGraph G blocks` has `α`-approx hopbound `H`. -/
theorem blockGraph_hasApproxHopbound [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint)
    (hcov : ∀ v : V, ∃ C ∈ blocks, v ∈ C) {α : ℝ} {H : ℕ}
    (hblk : ∀ C ∈ blocks, (G.restrict C).HasApproxHopbound α H) :
    (blockGraph G blocks).HasApproxHopbound α H := by
  rw [hasApproxHopbound_iff]
  intro u v
  obtain ⟨C, hC, hu⟩ := hcov u
  rw [hopDist_blockGraph_eq_restrict hdisj hC H hu, dist_blockGraph_eq_restrict hdisj hC hu]
  exact (hasApproxHopbound_iff.mp (hblk C hC)) u v

/-- Adding a hopset `E` of `blockGraph G blocks` to `G` (with `0 < α'`) preserves
`IsTopologicalBlockOrder`, does not decrease distances in `G`, and gives each block
`(G.union E).restrict C` the new approximate hopbound `(α', h)`. -/
theorem union_blockHopset_preserves [Fintype V] [DecidableEq V] {G E : WeightedDigraph V}
    {blocks : List (Finset V)} (htopo : IsTopologicalBlockOrder G blocks)
    {α' : ℝ} (hα' : 0 < α') {h : ℕ} (hE : IsHopset (blockGraph G blocks) E α' h) :
    IsTopologicalBlockOrder (G.union E) blocks ∧
    (∀ u v : V, G.dist u v ≤ (G.union E).dist u v) ∧
    (∀ C ∈ blocks, ((G.union E).restrict C).HasApproxHopbound α' h) := by
  have hE_same : ∀ {x y} (_ : E.Adj x y), ∃ C ∈ blocks, x ∈ C ∧ y ∈ C := by
    intro x y hxy
    have hle := dist_le_edgeLen_of_dist_le_union hE.dist_le hxy
    have hlt : (blockGraph G blocks).dist x y < ⊤ :=
      lt_of_le_of_lt hle (WithTop.coe_lt_top _)
    obtain ⟨p⟩ := ((dist_lt_top_iff _ x y).mp hlt).exists_walk
    obtain ⟨C, hC, hx⟩ := htopo.covers x
    exact ⟨C, hC, hx, (walk_blockGraph_mem_block htopo.pairwise_disjoint hC p hx).1⟩
  have htopo' : IsTopologicalBlockOrder (G.union E) blocks :=
    { nonempty := htopo.nonempty
      pairwise_disjoint := htopo.pairwise_disjoint
      covers := htopo.covers
      topo := fun i j {u v} hu hv hadj ↦ by
        rcases (adj_union_iff G E u v).mp hadj with hG | hEadj
        · exact htopo.topo i j hu hv hG
        · obtain ⟨C, hC, huC, hvC⟩ := hE_same hEadj
          obtain ⟨k, hk, hCk⟩ := List.mem_iff_getElem.mp hC
          let fk : Fin blocks.length := ⟨k, hk⟩
          have hu_fk : u ∈ blocks[fk] := by simpa [fk, hCk] using huC
          have hv_fk : v ∈ blocks[fk] := by simpa [fk, hCk] using hvC
          have hi : i = fk := unique_block_index htopo.pairwise_disjoint hu hu_fk
          have hj : j = fk := unique_block_index htopo.pairwise_disjoint hv hv_fk
          simp [hi, hj] }
  have hdist : ∀ u v : V, G.dist u v ≤ (G.union E).dist u v := by
    refine dist_le_dist_union_of_edgeLen fun {x y} hxy ↦ ?_
    have h1 := dist_le_edgeLen_of_dist_le_union hE.dist_le hxy
    have h2 : G.dist x y ≤ (blockGraph G blocks).dist x y :=
      dist_le_of_map (fun h ↦ ((adj_blockGraph_iff G blocks _ _).mp h).2)
        (fun h ↦ by simp [edgeLen_blockGraph]) x y
    exact le_trans h2 h1
  have hblk : ∀ C ∈ blocks, ((G.union E).restrict C).HasApproxHopbound α' h := by
    intro C hC
    rw [hasApproxHopbound_iff]
    intro u v
    have hsub_eq : (blockGraph G blocks).union E = blockGraph (G.union E) blocks := by
      ext x y
      by_cases hsame : ∃ D ∈ blocks, x ∈ D ∧ y ∈ D
      · simp [blockGraph, union, hsame]
      · have hEnone : E.weight x y = none := by
          cases hw : E.weight x y with
          | none => rfl
          | some c => exact False.elim (hsame (hE_same (by simp [Adj, hw])))
        simp [blockGraph, union, hsame, hEnone]
    by_cases hu : u ∈ C
    · rw [← hopDist_blockGraph_eq_restrict htopo'.pairwise_disjoint hC h hu,
        ← dist_blockGraph_eq_restrict htopo'.pairwise_disjoint hC hu, ← hsub_eq]
      exact (hasApproxHopbound_iff.mp hE.hasApproxHopbound) u v
    · by_cases huv : u = v
      · subst huv
        simp
      · have hnr : ¬((G.union E).restrict C).Reachable u v := by
          intro hr
          obtain ⟨p⟩ := hr.exists_walk
          cases p with
          | nil => exact huv rfl
          | cons hadj _ => exact hu ((adj_restrict_iff _ C _ _).mp hadj).1
        have htop : ((G.union E).restrict C).dist u v = ⊤ := (dist_eq_top_iff _ u v).mpr hnr
        have htop_h : ((G.union E).restrict C).hopDist h u v = ⊤ :=
          top_unique (htop ▸ dist_le_hopDist _ h u v)
        rw [htop, htop_h]
        have hα0 : ENNReal.ofReal α' ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact hα'
        simp [ENNReal.mul_top hα0]
  exact ⟨htopo', hdist, hblk⟩

/-! ### Merging consecutive topological blocks -/

/-- Merge consecutive chunks of size `k` in a list of blocks (`k ≥ 1`). -/
@[expose]
def mergeBlocks [DecidableEq V] (k : ℕ) (blocks : List (Finset V)) : List (Finset V) :=
  if k = 0 then blocks
  else
    match blocks with
    | [] => []
    | c :: cs =>
      ((c :: cs).take k).foldl (· ∪ ·) ∅ :: mergeBlocks k ((c :: cs).drop k)
termination_by blocks.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Membership in a `foldl` union of finsets. -/
private theorem mem_foldl_union_iff [DecidableEq V] (ls : List (Finset V)) (init : Finset V)
    (v : V) : v ∈ ls.foldl (· ∪ ·) init ↔ v ∈ init ∨ ∃ C ∈ ls, v ∈ C := by
  induction ls generalizing init with
  | nil => simp
  | cons C ls ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

/-- Length of `mergeBlocks k blocks` is exact ceiling division `⌈blocks.length / k⌉`. -/
theorem length_mergeBlocks [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) (blocks : List (Finset V)) :
    (mergeBlocks k blocks).length = (blocks.length + k - 1) / k := by
  suffices ∀ n (ls : List (Finset V)), ls.length = n →
      (mergeBlocks k ls).length = (ls.length + k - 1) / k from this blocks.length blocks rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ls hlen
    conv_lhs => rw [mergeBlocks.eq_def]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    cases ls with
    | nil =>
      simp only [List.length_nil, zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    | cons C rest =>
      simp only [List.length_cons]
      have hdrop_lt : (List.drop k (C :: rest)).length < n := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢
        omega
      rw [ih _ hdrop_lt _ rfl, List.length_drop, List.length_cons]
      by_cases hle : rest.length + 1 ≤ k
      · have hsub : rest.length + 1 - k = 0 := by omega
        rw [hsub, zero_add, Nat.div_eq_of_lt (by omega)]
        have hdiv1 : (rest.length + 1 + k - 1) / k = 1 := by
          apply le_antisymm
          · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            omega
          · exact Nat.div_pos (by omega) (by omega)
        omega
      · have hgt : k < rest.length + 1 := by omega
        have heq : rest.length + 1 + k - 1 = (rest.length + 1 - k + k - 1) + k := by omega
        rw [heq, Nat.add_div_right _ (by omega)]

/-- Exact element characterization of `mergeBlocks k blocks`: vertex `v` lies in merged block
`r` iff it lies in some original block `blocks[j]` with `j / k = r`. -/
theorem mem_getElem_mergeBlocks_iff [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    (blocks : List (Finset V)) :
    ∀ {r : ℕ} (hr : r < (mergeBlocks k blocks).length) (v : V),
      v ∈ (mergeBlocks k blocks)[r] ↔ ∃ (j : Fin blocks.length), j.1 / k = r ∧ v ∈ blocks[j] := by
  suffices ∀ n (ls : List (Finset V)), ls.length = n →
      ∀ (r : ℕ) (hr : r < (mergeBlocks k ls).length) (v : V),
        v ∈ (mergeBlocks k ls)[r] ↔ ∃ (j : Fin ls.length), j.1 / k = r ∧ v ∈ ls[j] by
    intro r hr v
    exact this blocks.length blocks rfl r hr v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ls hlen r hr v
    have hk0 : k ≠ 0 := by omega
    cases ls with
    | nil =>
      have hlen0 : (mergeBlocks k ([] : List (Finset V))).length = 0 := by
        rw [length_mergeBlocks hk]
        simp only [List.length_nil, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      omega
    | cons C rest =>
      have hunfold : mergeBlocks k (C :: rest) =
          ((C :: rest).take k).foldl (· ∪ ·) ∅ :: mergeBlocks k ((C :: rest).drop k) := by
        conv_lhs => rw [mergeBlocks.eq_def]
        simp [hk0]
      cases r with
      | zero =>
        simp only [hunfold, List.getElem_cons_zero, mem_foldl_union_iff, Finset.notMem_empty,
          false_or]
        constructor
        · rintro ⟨D, hD, hvD⟩
          obtain ⟨j, hj, hDj⟩ := List.mem_iff_getElem.mp hD
          have htake_len : ((C :: rest).take k).length = min k (C :: rest).length :=
            List.length_take
          have hj_lt : j < (C :: rest).length := by omega
          have hj_k : j < k := by omega
          refine ⟨⟨j, hj_lt⟩, Nat.div_eq_of_lt hj_k, ?_⟩
          have hget : ((C :: rest).take k)[j] = (C :: rest)[j] := List.getElem_take
          change v ∈ (C :: rest)[j]
          rw [← hget, hDj]
          exact hvD
        · rintro ⟨j, hj0, hvj⟩
          have hj_k : j.1 < k := by
            by_contra hge
            have : 1 ≤ j.1 / k := Nat.div_pos (by omega) (by omega)
            omega
          have hj_take : j.1 < ((C :: rest).take k).length := by
            rw [List.length_take]; exact lt_min hj_k j.2
          refine ⟨((C :: rest).take k)[j.1], List.getElem_mem _, ?_⟩
          simpa [List.getElem_take] using hvj
      | succ r' =>
        have hdrop_lt : ((C :: rest).drop k).length < n := by
          simp only [List.length_drop, List.length_cons] at hlen ⊢
          omega
        have hr' : r' < (mergeBlocks k ((C :: rest).drop k)).length := by
          rw [hunfold, List.length_cons] at hr; omega
        have hstep : (mergeBlocks k (C :: rest))[r' + 1] =
            (mergeBlocks k ((C :: rest).drop k))[r'] := by
          simp [hunfold]
        rw [hstep, ih _ hdrop_lt _ rfl r' hr' v]
        constructor
        · rintro ⟨j, hjr', hvj⟩
          have hj_len : k + j.1 < (C :: rest).length := by
            have := j.2; simp only [List.length_drop] at this; omega
          refine ⟨⟨k + j.1, hj_len⟩, ?_, ?_⟩
          · rw [Nat.add_div_left _ (by omega)]; omega
          · simpa [List.getElem_drop] using hvj
        · rintro ⟨j, hjr', hvj⟩
          have hjk : k ≤ j.1 := by
            by_contra hlt
            have : j.1 / k = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hj_drop : j.1 - k < ((C :: rest).drop k).length := by
            rw [List.length_drop]; omega
          refine ⟨⟨j.1 - k, hj_drop⟩, ?_, ?_⟩
          · have hsub : j.1 = k + (j.1 - k) := by omega
            have hdiv : j.1 / k = (j.1 - k) / k + 1 := by
              conv_lhs => rw [hsub]
              rw [Nat.add_div_left _ (by omega)]
            change (j.1 - k) / k = r'
            omega
          · have hkadd : k + (j.1 - k) = j.1 := Nat.add_sub_cancel' hjk
            change v ∈ ((C :: rest).drop k)[j.1 - k]
            rw [List.getElem_drop]
            simpa [hkadd] using hvj

/-- `mergeBlocks k` preserves `IsTopologicalBlockOrder`. -/
theorem mergeBlocks_isTopologicalBlockOrder [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (htopo : IsTopologicalBlockOrder G blocks) {k : ℕ} (hk : 1 ≤ k) :
    IsTopologicalBlockOrder G (mergeBlocks k blocks) where
  nonempty := by
    intro M hM
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hM
    have hr_len : r < (blocks.length + k - 1) / k := by rwa [length_mergeBlocks hk] at hr
    have hrk_lt : r * k < blocks.length := by
      by_contra hge
      have hcomm : k * r = r * k := mul_comm k r
      have hdiv : (blocks.length + k - 1) / k ≤ r := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        omega
      omega
    obtain ⟨v, hv⟩ := htopo.nonempty blocks[r * k] (List.getElem_mem _)
    refine ⟨v, (mem_getElem_mergeBlocks_iff hk blocks hr v).mpr ⟨⟨r * k, hrk_lt⟩, ?_, hv⟩⟩
    exact Nat.mul_div_left r (by omega)
  pairwise_disjoint := by
    rw [List.pairwise_iff_getElem]
    intro r₁ r₂ hr₁ hr₂ hlt
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨j₁, hj₁, hvj₁⟩ := (mem_getElem_mergeBlocks_iff hk blocks hr₁ v).mp hv₁
    obtain ⟨j₂, hj₂, hvj₂⟩ := (mem_getElem_mergeBlocks_iff hk blocks hr₂ v).mp hv₂
    have heq := unique_block_index htopo.pairwise_disjoint hvj₁ hvj₂
    have : r₁ = r₂ := by rw [← hj₁, ← hj₂, heq]
    omega
  covers := by
    intro v
    obtain ⟨C, hC, hvC⟩ := htopo.covers v
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
    have hr : j / k < (mergeBlocks k blocks).length := by
      rw [length_mergeBlocks hk]
      have hdirect : j / k + 1 ≤ (blocks.length + k - 1) / k := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have h1 : (j / k) * k ≤ j := Nat.div_mul_le_self j k
        have h2 : (j / k + 1) * k = (j / k) * k + k := by ring
        omega
      omega
    exact ⟨(mergeBlocks k blocks)[j / k], List.getElem_mem _,
      (mem_getElem_mergeBlocks_iff hk blocks hr v).mpr ⟨⟨j, hj⟩, rfl, hvC⟩⟩
  topo := by
    intro r₁ r₂ u v hu hv hadj
    obtain ⟨j₁, hj₁, huj₁⟩ := (mem_getElem_mergeBlocks_iff hk blocks r₁.2 u).mp hu
    obtain ⟨j₂, hj₂, hvj₂⟩ := (mem_getElem_mergeBlocks_iff hk blocks r₂.2 v).mp hv
    have hle : j₁.1 ≤ j₂.1 := htopo.topo j₁ j₂ huj₁ hvj₂ hadj
    rw [← hj₁, ← hj₂]
    exact Nat.div_le_div_right hle

/-- First-exit decomposition of a walk leaving block `C`: if `u ∈ C` and `v ∉ C`, any walk
`p : Walk G u v` splits into a prefix inside `G.restrict C`, a single exiting edge `(x, y)`
with `x ∈ C` and `y ∉ C`, and a suffix from `y` to `v`. -/
private theorem walk_split_first_exit [DecidableEq V] {G : WeightedDigraph V} {C : Finset V}
    {u v : V} (p : Walk G u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ (x y : V) (p₁ : Walk (G.restrict C) u x) (he : G.Adj x y) (p₂ : Walk G y v),
      x ∈ C ∧ y ∉ C ∧ p₁.weight + (G.edgeLen he : ℕ) + p₂.weight = p.weight := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons a b c h q ih =>
    by_cases hb : b ∈ C
    · obtain ⟨x, y, p₁, he, p₂, hx, hy, hw⟩ := ih hb hv
      have hres : (G.restrict C).Adj a b := (adj_restrict_iff G C a b).mpr ⟨hu, hb, h⟩
      refine ⟨x, y, Walk.cons hres p₁, he, p₂, hx, hy, ?_⟩
      simp only [Walk.weight_cons, edgeLen_restrict]
      omega
    · exact ⟨a, b, Walk.nil, h, q, hu, hb, by simp [Walk.weight_cons]⟩

/-- Core hopbound-merging theorem (Section 3.1, L431 with repaired grouping factor `k`):
if `blocks` is a topological block order for `G`, every block `C ∈ blocks` has `α`-approx
hopbound `h` (`1 ≤ α`), and `k * h + (k - 1) ≤ H`, then every merged block
`M ∈ mergeBlocks k blocks` has `α`-approx hopbound `H`. -/
theorem mergeBlocks_hasApproxHopbound [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {blocks : List (Finset V)} (htopo : IsTopologicalBlockOrder G blocks)
    {α : ℝ} (hα : 1 ≤ α) {k h H : ℕ} (hk : 1 ≤ k) (hH : k * h + (k - 1) ≤ H)
    (hblk : ∀ C ∈ blocks, (G.restrict C).HasApproxHopbound α h) :
    ∀ M ∈ mergeBlocks k blocks, (G.restrict M).HasApproxHopbound α H := by
  have hα_pos : 0 < α := by linarith
  intro M hM
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hM
  set Mr := (mergeBlocks k blocks)[r]
  have hsub_block : ∀ (j : Fin blocks.length), j.1 / k = r → blocks[j] ⊆ Mr := by
    intro j hj x hx
    exact (mem_getElem_mergeBlocks_iff hk blocks hr x).mpr ⟨j, hj, hx⟩
  have hwalk_bound : ∀ (t : ℕ) (j₁ j₂ : Fin blocks.length),
      j₁.1 / k = r → j₂.1 / k = r → j₂.1 - j₁.1 = t →
      ∀ (u v : V), u ∈ blocks[j₁] → v ∈ blocks[j₂] →
      ∀ (p : Walk (G.restrict Mr) u v),
        ∃ q : Walk (G.restrict Mr) u v,
          q.hopLength ≤ (t + 1) * h + t ∧ (q.weight : ℝ) ≤ α * (p.weight : ℝ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j₁ j₂ hj₁ hj₂ hgap u v hu hv p
      let hGwalk : Walk G u v := p.map (fun h ↦ ((adj_restrict_iff G Mr _ _).mp h).2.2)
      have hGwt : hGwalk.weight = p.weight :=
        p.weight_map_eq _ (fun h ↦ by simp [edgeLen_restrict])
      have hle_idx : j₁.1 ≤ j₂.1 := walk_topo_index_le htopo hGwalk hu hv
      by_cases heq : j₁ = j₂
      · subst heq
        have hstay : ∀ x ∈ hGwalk.vertices, x ∈ blocks[j₁] :=
          walk_stays_in_block_of_topo htopo hGwalk hu hv
        let pC : Walk (G.restrict blocks[j₁]) u v := walkToRestrict hGwalk hstay
        have hreach : (G.restrict blocks[j₁]).Reachable u v := Reachable.of_walk pC
        have hspec := (hasApproxHopbound_iff_walks hα_pos).mp
          (hblk blocks[j₁] (List.getElem_mem _)) u v hreach
        obtain ⟨qC, hqlen, hqwt⟩ := hspec
        have hdist_le : ((G.restrict blocks[j₁]).dist u v).toNat ≤ p.weight := by
          have h1 : (G.restrict blocks[j₁]).dist u v ≤ (pC.weight : ℕ∞) := dist_le_walk_weight pC
          have h2 : pC.weight = p.weight := by simp [pC, hGwt]
          rw [h2] at h1
          exact ENat.toNat_le_of_le_natCast h1
        refine ⟨walkRestrictMono (hsub_block j₁ hj₁) qC, ?_, ?_⟩
        · simp only [walkRestrictMono_hopLength]
          have : t = 0 := by omega
          subst this; simpa using hqlen
        · simp only [walkRestrictMono_weight]
          calc (qC.weight : ℝ) ≤ α * (((G.restrict blocks[j₁]).dist u v).toNat : ℝ) := hqwt
            _ ≤ α * (p.weight : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdist_le) hα_pos.le
      · have hlt_idx : j₁.1 < j₂.1 := lt_of_le_of_ne hle_idx (fun h ↦ heq (Fin.ext h))
        have hv_not : v ∉ blocks[j₁] := fun hv1 ↦
          heq (unique_block_index htopo.pairwise_disjoint hv1 hv)
        obtain ⟨x, y, p₁, he, p₂, hx, hy_not, hsplit_wt⟩ := walk_split_first_exit p hu hv_not
        have hsub1 : blocks[j₁] ⊆ Mr := hsub_block j₁ hj₁
        let p₁' : Walk (G.restrict blocks[j₁]) u x :=
          p₁.map (fun hadj ↦
            have h1 := (adj_restrict_iff (G.restrict Mr) blocks[j₁] _ _).mp hadj
            have h2 := (adj_restrict_iff G Mr _ _).mp h1.2.2
            (adj_restrict_iff G blocks[j₁] _ _).mpr ⟨h1.1, h1.2.1, h2.2.2⟩)
        have hp₁'_wt : p₁'.weight = p₁.weight :=
          p₁.weight_map_eq _ (fun hadj ↦ by simp [edgeLen_restrict])
        obtain ⟨q₁C, hq₁len, hq₁wt⟩ := (hasApproxHopbound_iff_walks hα_pos).mp
          (hblk blocks[j₁] (List.getElem_mem _)) u x (Reachable.of_walk p₁')
        have hdist1_le : ((G.restrict blocks[j₁]).dist u x).toNat ≤ p₁.weight := by
          have h1 : (G.restrict blocks[j₁]).dist u x ≤ (p₁'.weight : ℕ∞) := dist_le_walk_weight p₁'
          rw [hp₁'_wt] at h1
          exact ENat.toNat_le_of_le_natCast h1
        have hy_Mr : y ∈ Mr := ((adj_restrict_iff G Mr x y).mp he).2.1
        obtain ⟨j', hj', hyj'⟩ := (mem_getElem_mergeBlocks_iff hk blocks hr y).mp hy_Mr
        have hGedge : G.Adj x y := ((adj_restrict_iff G Mr x y).mp he).2.2
        have hj1_le_j' : j₁.1 ≤ j'.1 := htopo.topo j₁ j' hx hyj' hGedge
        have hj1_lt_j' : j₁.1 < j'.1 := lt_of_le_of_ne hj1_le_j' (fun h ↦ by
          have : j₁ = j' := Fin.ext h
          exact hy_not (this ▸ hyj'))
        have hj'_le_j2 : j'.1 ≤ j₂.1 :=
          walk_topo_index_le htopo (p₂.map (fun h ↦ ((adj_restrict_iff G Mr _ _).mp h).2.2)) hyj' hv
        have ht'_lt : j₂.1 - j'.1 < t := by omega
        obtain ⟨q₂, hq₂len, hq₂wt⟩ := ih (j₂.1 - j'.1) ht'_lt j' j₂ hj' hj₂ rfl y v hyj' hv p₂
        let q : Walk (G.restrict Mr) u v :=
          (walkRestrictMono hsub1 q₁C).append (Walk.cons he q₂)
        refine ⟨q, ?_, ?_⟩
        · simp only [q, Walk.hopLength_append, walkRestrictMono_hopLength, Walk.hopLength_cons]
          have hmul_le : (j₂.1 - j'.1 + 1) * h + h ≤ (t + 1) * h := by
            have h1 : j₂.1 - j'.1 + 2 ≤ t + 1 := by omega
            calc (j₂.1 - j'.1 + 1) * h + h = (j₂.1 - j'.1 + 2) * h := by ring
              _ ≤ (t + 1) * h := Nat.mul_le_mul_right h h1
          omega
        · simp only [q, Walk.weight_append, walkRestrictMono_weight, Walk.weight_cons, Nat.cast_add]
          have h1 : (q₁C.weight : ℝ) ≤ α * (p₁.weight : ℝ) :=
            le_trans hq₁wt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdist1_le) hα_pos.le)
          have h2 : (((G.restrict Mr).edgeLen he : ℕ) : ℝ) ≤
              α * (((G.restrict Mr).edgeLen he : ℕ) : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) ((G.restrict Mr).edgeLen he : ℕ)]
          have hsum_cast : (p₁.weight : ℝ) + (((G.restrict Mr).edgeLen he : ℕ) : ℝ) +
              (p₂.weight : ℝ) = (p.weight : ℝ) := by
            exact_mod_cast hsplit_wt
          calc (q₁C.weight : ℝ) + ((((G.restrict Mr).edgeLen he : ℕ) : ℝ) + (q₂.weight : ℝ))
              ≤ α * (p₁.weight : ℝ) +
                (α * (((G.restrict Mr).edgeLen he : ℕ) : ℝ) + α * (p₂.weight : ℝ)) := by linarith
            _ = α * ((p₁.weight : ℝ) + (((G.restrict Mr).edgeLen he : ℕ) : ℝ) + (p₂.weight : ℝ)) :=
              by ring
            _ = α * (p.weight : ℝ) := by rw [hsum_cast]
  rw [hasApproxHopbound_iff_walks hα_pos]
  intro u v hreach
  obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hreach
  by_cases huv : u = v
  · subst huv
    refine ⟨Walk.nil, Nat.zero_le H, ?_⟩
    simp
  · have huMr : u ∈ Mr := by
      cases p with
      | nil => exact False.elim (huv rfl)
      | cons hadj _ => exact ((adj_restrict_iff G Mr _ _).mp hadj).1
    have hvMr : v ∈ Mr := by
      have hend : ∀ {a b : V} (w : Walk (G.restrict Mr) a b), a ≠ b → b ∈ Mr := by
        intro a b w hab
        induction w with
        | nil => exact False.elim (hab rfl)
        | @cons x y z hxy rest ihw =>
          cases rest with
          | nil => exact ((adj_restrict_iff G Mr _ _).mp hxy).2.1
          | cons h2 rest' =>
            by_cases hyz : y = z
            · subst hyz; exact ((adj_restrict_iff G Mr _ _).mp hxy).2.1
            · exact ihw hyz
      exact hend p huv
    obtain ⟨j₁, hj₁, huj₁⟩ := (mem_getElem_mergeBlocks_iff hk blocks hr u).mp huMr
    obtain ⟨j₂, hj₂, hvj₂⟩ := (mem_getElem_mergeBlocks_iff hk blocks hr v).mp hvMr
    obtain ⟨q, hqlen, hqwt⟩ := hwalk_bound (j₂.1 - j₁.1) j₁ j₂ hj₁ hj₂ rfl u v huj₁ hvj₂ p
    have hgap_lt : j₂.1 - j₁.1 ≤ k - 1 := by
      have h1 : r * k ≤ j₁.1 := by rw [← hj₁]; exact Nat.div_mul_le_self j₁.1 k
      have h2 : j₂.1 < r * k + k := by
        have hdiv := Nat.lt_div_mul_add (a := j₂.1) (b := k) (by omega)
        rw [hj₂] at hdiv
        exact hdiv
      omega
    have hqH : q.hopLength ≤ H := by
      have hmul : (j₂.1 - j₁.1 + 1) * h ≤ k * h :=
        Nat.mul_le_mul_right h (by omega)
      omega
    have htoNat : ((G.restrict Mr).dist u v).toNat = p.weight := by rw [← hp]; simp
    rw [htoNat]
    exact ⟨q, hqH, hqwt⟩

/-! ### Recursive Clustered-DAG Reduction Algorithm (`A_DAG`, Lemma 3.4) -/

/-- Recursive loop of Algorithm `A_DAG` (Section 3.1, `main.tex:412-425`). -/
def dagReductionAux [Fintype V] [DecidableEq V] {lam h : ℕ} {eps a b : ℝ}
    (oracle : HopsetOracle V lam h eps a b)
    (G acc : WeightedDigraph V) (α : ℝ) (blocks : List (Finset V)) (cost : ParCost) :
    WeightedDigraph V × ParCost :=
  let k := groupFactor lam h
  if hk : k ≤ 1 then (acc, cost)
  else if hlen : blocks.length = 0 then (acc, cost)
  else if h1 : blocks.length = 1 then
    let Gtilde := blockGraph G blocks
    let E := oracle.run α Gtilde
    (acc.union E, ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount))
  else
    let Gtilde := blockGraph G blocks
    let E := oracle.run α Gtilde
    let G' := G.union E
    let acc' := acc.union E
    let cost' := ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)
    dagReductionAux oracle G' acc' (α * (1 + eps)) (mergeBlocks k blocks) cost'
termination_by blocks.length
decreasing_by
  have hz2 : 2 ≤ blocks.length := by omega
  rw [length_mergeBlocks (by omega)]
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hprod : blocks.length + groupFactor lam h ≤ blocks.length * groupFactor lam h := by
    nlinarith
  omega

/-- Algorithm `A_DAG` (Lemma 3.4, `lem:hopsetreductionDAG`, `main.tex:406-438`). -/
def dagReduction [Fintype V] [DecidableEq V] {lam h : ℕ} {eps a b : ℝ}
    (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (blocks : List (Finset V)) :
    WeightedDigraph V × ParCost :=
  dagReductionAux oracle G (empty V) 1 blocks ParCost.zero

/-- Algebraic recurrence step for hopset size across iterations. -/
theorem size_recurrence_step {a b m s₀ s₁ : ℝ} {T : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : s₁ ≤ s₀ + (a * (m + s₀) + b))
    (hbound : s₀ ≤ ((1 + a) ^ T - 1) * m + (T : ℝ) * (1 + a) ^ T * b) :
    s₁ ≤ ((1 + a) ^ (T + 1) - 1) * m + ((T + 1 : ℕ) : ℝ) * (1 + a) ^ (T + 1) * b := by
  have h1a : 1 ≤ 1 + a := by linarith
  have hpow_ge : 1 ≤ (1 + a) ^ T := one_le_pow₀ h1a
  have hpow_le : (1 + a) ^ T ≤ (1 + a) ^ (T + 1) := by rw [pow_succ]; nlinarith
  have hstep' : s₁ ≤ (1 + a) * s₀ + a * m + b := by linarith
  calc s₁ ≤ (1 + a) * (((1 + a) ^ T - 1) * m + (T : ℝ) * (1 + a) ^ T * b) + a * m + b := by
        nlinarith
    _ = ((1 + a) ^ (T + 1) - 1) * m + (T : ℝ) * (1 + a) ^ (T + 1) * b + b := by
        rw [pow_succ]; ring
    _ ≤ ((1 + a) ^ (T + 1) - 1) * m + (T : ℝ) * (1 + a) ^ (T + 1) * b +
          1 * (1 + a) ^ (T + 1) * b := by
        nlinarith [le_trans hpow_ge hpow_le]
    _ = ((1 + a) ^ (T + 1) - 1) * m + ((T + 1 : ℕ) : ℝ) * (1 + a) ^ (T + 1) * b := by
        push_cast; ring

/-- Elementary small-`a` bound: for `0 ≤ a` and `a * T ≤ 1`,
`(1 + a) ^ T ≤ 3` and `(1 + a) ^ T - 1 ≤ 3 * T * a`. -/
theorem one_add_pow_le_three_of_mul_le_one {a : ℝ} {T : ℕ} (ha : 0 ≤ a)
    (haT : a * (T : ℝ) ≤ 1) :
    (1 + a) ^ T ≤ 3 ∧ (1 + a) ^ T - 1 ≤ 3 * (T : ℝ) * a := by
  have h1a_le : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hpow_exp : (1 + a) ^ T ≤ Real.exp ((T : ℝ) * a) := by
    calc (1 + a) ^ T ≤ (Real.exp a) ^ T := pow_le_pow_left₀ (by linarith) h1a_le T
      _ = Real.exp ((T : ℝ) * a) := (Real.exp_nat_mul a T).symm
  have hexp3 : Real.exp ((T : ℝ) * a) ≤ 3 := by
    calc Real.exp ((T : ℝ) * a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hle3 : (1 + a) ^ T ≤ 3 := le_trans hpow_exp hexp3
  have hdiff : (1 + a) ^ T - 1 ≤ (T : ℝ) * a * (1 + a) ^ T := by
    clear h1a_le hpow_exp hexp3 hle3 haT
    induction T with
    | zero => simp
    | succ t ih =>
      have h1a : 1 ≤ 1 + a := by linarith
      have hpow_ge : 1 ≤ (1 + a) ^ t := one_le_pow₀ h1a
      have hpow_le : (1 + a) ^ t ≤ (1 + a) ^ (t + 1) := by rw [pow_succ]; nlinarith
      calc (1 + a) ^ (t + 1) - 1 = (1 + a) * ((1 + a) ^ t - 1) + a := by rw [pow_succ]; ring
        _ ≤ (1 + a) * ((t : ℝ) * a * (1 + a) ^ t) + a := by nlinarith
        _ = (t : ℝ) * a * (1 + a) ^ (t + 1) + a := by rw [pow_succ]; ring
        _ ≤ (t : ℝ) * a * (1 + a) ^ (t + 1) + 1 * a * (1 + a) ^ (t + 1) := by
            nlinarith [le_trans hpow_ge hpow_le]
        _ = ((t + 1 : ℕ) : ℝ) * a * (1 + a) ^ (t + 1) := by push_cast; ring
  refine ⟨hle3, ?_⟩
  calc (1 + a) ^ T - 1 ≤ (T : ℝ) * a * (1 + a) ^ T := hdiff
    _ ≤ (T : ℝ) * a * 3 := mul_le_mul_of_nonneg_left hle3 (by positivity)
    _ = 3 * (T : ℝ) * a := by ring

/-- Inductive invariant for `dagReductionAux`. -/
private theorem dagReductionAux_spec [Fintype V] [DecidableEq V] {lam h : ℕ} {eps a b : ℝ}
    (hlam : 9 ≤ lam) (hh : 9 ≤ h) (heps : 0 ≤ eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (oracle : HopsetOracle V lam h eps a b)
    (G₀ : WeightedDigraph V) :
    ∀ (blocks : List (Finset V)) (acc : WeightedDigraph V) (α : ℝ) (cost : ParCost),
      1 ≤ α →
      blocks.length ≥ 1 →
      IsTopologicalBlockOrder (G₀.union acc) blocks →
      (∀ u v : V, G₀.dist u v ≤ (G₀.union acc).dist u v) →
      (∀ C ∈ blocks, ((G₀.union acc).restrict C).HasApproxHopbound α (lam * h)) →
      cost.maxOracleEdges ≤ acc.edgeCount + G₀.edgeCount →
      ∀ (t0 : ℕ),
        (acc.edgeCount : ℝ) ≤
          ((1 + a) ^ t0 - 1) * (G₀.edgeCount : ℝ) + (t0 : ℝ) * (1 + a) ^ t0 * b →
        let res := dagReductionAux oracle (G₀.union acc) acc α blocks cost
        let T := dagIters (groupFactor lam h) blocks.length
        IsHopset G₀ res.1 (α * (1 + eps) ^ T) h ∧
        res.2.seqOracleCalls = cost.seqOracleCalls + T ∧
        res.2.addWork = cost.addWork ∧
        res.2.addDepth = cost.addDepth ∧
        res.2.maxOracleEdges ≤ res.1.edgeCount + G₀.edgeCount ∧
        (res.1.edgeCount : ℝ) ≤
          ((1 + a) ^ (t0 + T) - 1) * (G₀.edgeCount : ℝ) +
            ((t0 + T : ℕ) : ℝ) * (1 + a) ^ (t0 + T) * b := by
  set k := groupFactor lam h
  have hk8 : 8 ≤ k := eight_le_groupFactor hlam hh
  have hk2 : 2 ≤ k := by omega
  have hk_not_le1 : ¬k ≤ 1 := by omega
  have hhop_k : k * h + (k - 1) ≤ lam * h := groupFactor_hop_bound lam h
  intro blocks
  suffices ∀ n (bs : List (Finset V)), bs.length = n →
      ∀ (acc : WeightedDigraph V) (α : ℝ) (cost : ParCost),
      1 ≤ α →
      bs.length ≥ 1 →
      IsTopologicalBlockOrder (G₀.union acc) bs →
      (∀ u v : V, G₀.dist u v ≤ (G₀.union acc).dist u v) →
      (∀ C ∈ bs, ((G₀.union acc).restrict C).HasApproxHopbound α (lam * h)) →
      cost.maxOracleEdges ≤ acc.edgeCount + G₀.edgeCount →
      ∀ (t0 : ℕ),
        (acc.edgeCount : ℝ) ≤
          ((1 + a) ^ t0 - 1) * (G₀.edgeCount : ℝ) + (t0 : ℝ) * (1 + a) ^ t0 * b →
        let res := dagReductionAux oracle (G₀.union acc) acc α bs cost
        let T := dagIters (groupFactor lam h) bs.length
        IsHopset G₀ res.1 (α * (1 + eps) ^ T) h ∧
        res.2.seqOracleCalls = cost.seqOracleCalls + T ∧
        res.2.addWork = cost.addWork ∧
        res.2.addDepth = cost.addDepth ∧
        res.2.maxOracleEdges ≤ res.1.edgeCount + G₀.edgeCount ∧
        (res.1.edgeCount : ℝ) ≤
          ((1 + a) ^ (t0 + T) - 1) * (G₀.edgeCount : ℝ) +
            ((t0 + T : ℕ) : ℝ) * (1 + a) ^ (t0 + T) * b from
    this blocks.length blocks rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro bs hlen_eq acc α cost hα hlen htopo hdist0 hblk hcost_max t0 hacc_sz
    have hα'_ge1 : 1 ≤ α * (1 + eps) := by nlinarith
    have hα'_pos : 0 < α * (1 + eps) := by linarith
    set G := G₀.union acc
    set Gtilde := blockGraph G bs
    have hGtilde_hop : Gtilde.HasApproxHopbound α (lam * h) :=
      blockGraph_hasApproxHopbound htopo.pairwise_disjoint htopo.covers hblk
    set E := oracle.run α Gtilde
    have hE_hop : IsHopset Gtilde E (α * (1 + eps)) h :=
      oracle.is_hopset α Gtilde hα hGtilde_hop
    have hE_sz : (E.edgeCount : ℝ) ≤ a * (Gtilde.edgeCount : ℝ) + b :=
      oracle.size_le α Gtilde hα hGtilde_hop
    have hGtilde_edges : Gtilde.edgeCount ≤ acc.edgeCount + G₀.edgeCount := by
      calc Gtilde.edgeCount ≤ G.edgeCount := edgeCount_blockGraph_le G bs
        _ ≤ G₀.edgeCount + acc.edgeCount := edgeCount_union_le G₀ acc
        _ = acc.edgeCount + G₀.edgeCount := add_comm _ _
    have hacc'_edges : ((acc.union E).edgeCount : ℝ) ≤
        (acc.edgeCount : ℝ) + (a * ((G₀.edgeCount : ℝ) + (acc.edgeCount : ℝ)) + b) := by
      have h1 : ((acc.union E).edgeCount : ℝ) ≤ (acc.edgeCount : ℝ) + (E.edgeCount : ℝ) := by
        exact_mod_cast edgeCount_union_le acc E
      have h2 : (Gtilde.edgeCount : ℝ) ≤ (G₀.edgeCount : ℝ) + (acc.edgeCount : ℝ) := by
        exact_mod_cast (by omega : Gtilde.edgeCount ≤ G₀.edgeCount + acc.edgeCount)
      nlinarith
    have hacc'_bound := size_recurrence_step ha hb hacc'_edges hacc_sz
    have hpres := union_blockHopset_preserves htopo hα'_pos hE_hop
    have hG_union_eq : G.union E = G₀.union (acc.union E) := union_assoc G₀ acc E
    have hdist' : ∀ u v : V, G₀.dist u v ≤ (G₀.union (acc.union E)).dist u v := fun u v ↦
      le_trans (hdist0 u v) (hG_union_eq ▸ hpres.2.1 u v)
    have hmax_step : max cost.maxOracleEdges Gtilde.edgeCount ≤
        (acc.union E).edgeCount + G₀.edgeCount := by
      have hacc_le : acc.edgeCount ≤ (acc.union E).edgeCount := edgeCount_le_union_left acc E
      exact max_le (by omega) (by omega)
    by_cases h1 : bs.length = 1
    · have hlen0 : bs.length ≠ 0 := by omega
      have hT1 : dagIters (groupFactor lam h) bs.length = 1 := by rw [h1, dagIters_one]
      have hres_eq : dagReductionAux oracle G acc α bs cost =
          (acc.union E, ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)) := by
        conv_lhs => rw [dagReductionAux.eq_def]
        dsimp only
        rw [dite_eq_right hk_not_le1, dite_eq_right hlen0, dite_eq_left h1]
      rw [hres_eq]
      cases bs with
      | nil => simp at h1
      | cons C rest =>
        have hrest : rest = [] := by simpa using h1
        subst hrest
        have hcovC : ∀ v : V, v ∈ C := by
          intro v
          obtain ⟨D, hD, hvD⟩ := htopo.covers v
          simp only [List.mem_singleton] at hD
          rwa [← hD]
        have hGtilde_eq : Gtilde = G := blockGraph_singleton_eq hcovC
        have hhop_final : IsHopset G₀ (acc.union E)
            (α * (1 + eps) ^ dagIters (groupFactor lam h) [C].length) h := by
          rw [hT1, pow_one]
          refine ⟨hdist', fun u v ↦ ?_⟩
          have hdist_eq : G.dist u v = G₀.dist u v :=
            le_antisymm (dist_union_le_left G₀ acc u v) (hdist0 u v)
          rw [← hG_union_eq, ← hdist_eq, ← hGtilde_eq]
          exact hE_hop.hopDist_le u v
        refine ⟨hhop_final, ?_, ?_, ?_, ?_, ?_⟩
        · simp [ParCost.seq, ParCost.oracleCall]
        · simp [ParCost.seq, ParCost.oracleCall]
        · simp [ParCost.seq, ParCost.oracleCall]
        · simpa [ParCost.seq, ParCost.oracleCall] using hmax_step
        · simpa [hT1] using hacc'_bound
    · have hlen0 : bs.length ≠ 0 := by omega
      have hlen2 : 2 ≤ bs.length := by omega
      have hmerged_len : (mergeBlocks k bs).length = (bs.length + k - 1) / k :=
        length_mergeBlocks (by omega) bs
      have hmerged_lt : (mergeBlocks k bs).length < bs.length := by
        rw [hmerged_len, Nat.div_lt_iff_lt_mul (by omega)]
        have : bs.length + k ≤ bs.length * k := by nlinarith
        omega
      have hmerged_ge1 : (mergeBlocks k bs).length ≥ 1 := by
        rw [hmerged_len]; exact Nat.div_pos (by omega) (by omega)
      have hres_eq : dagReductionAux oracle G acc α bs cost =
          dagReductionAux oracle (G₀.union (acc.union E)) (acc.union E) (α * (1 + eps))
            (mergeBlocks k bs) (ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)) := by
        conv_lhs => rw [dagReductionAux.eq_def]
        dsimp only
        rw [dite_eq_right hk_not_le1, dite_eq_right hlen0, dite_eq_right h1, hG_union_eq]
      rw [hres_eq]
      have htopo_merged : IsTopologicalBlockOrder (G₀.union (acc.union E)) (mergeBlocks k bs) :=
        mergeBlocks_isTopologicalBlockOrder (hG_union_eq ▸ hpres.1) (by omega)
      have hblk_merged : ∀ M ∈ mergeBlocks k bs,
          ((G₀.union (acc.union E)).restrict M).HasApproxHopbound (α * (1 + eps)) (lam * h) :=
        mergeBlocks_hasApproxHopbound (hG_union_eq ▸ hpres.1) hα'_ge1 (by omega) hhop_k
          (hG_union_eq ▸ hpres.2.2)
      have hrec := ih (mergeBlocks k bs).length (hlen_eq ▸ hmerged_lt) (mergeBlocks k bs) rfl
        (acc.union E) (α * (1 + eps))
        (ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount))
        hα'_ge1 hmerged_ge1 htopo_merged hdist' hblk_merged
        (by simpa [ParCost.seq, ParCost.oracleCall] using hmax_step)
        (t0 + 1) hacc'_bound
      have hT_eq : dagIters (groupFactor lam h) bs.length =
          1 + dagIters (groupFactor lam h) (mergeBlocks k bs).length := by
        rw [hmerged_len]
        exact dagIters_eq_succ hk2 hlen2
      have hα_pow : α * (1 + eps) *
          (1 + eps) ^ dagIters (groupFactor lam h) (mergeBlocks k bs).length =
          α * (1 + eps) ^ dagIters (groupFactor lam h) bs.length := by
        rw [hT_eq, pow_add, pow_one]; ring
      have ht0_eq : t0 + 1 + dagIters (groupFactor lam h) (mergeBlocks k bs).length =
          t0 + dagIters (groupFactor lam h) bs.length := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hα_pow] using hrec.1
      · rw [hrec.2.1, hT_eq]
        simp only [ParCost.seq, ParCost.oracleCall]
        omega
      · simpa [ParCost.seq, ParCost.oracleCall] using hrec.2.2.1
      · simpa [ParCost.seq, ParCost.oracleCall] using hrec.2.2.2.1
      · exact hrec.2.2.2.2.1
      · rw [← ht0_eq]
        exact hrec.2.2.2.2.2

/-- **Lemma 3.4 (`lem:hopsetreductionDAG`, `main.tex:406-438`)**:
Given a `λ * h`-clustered DAG `G` on `n = |V|` vertices (`λ, h ≥ 9`, `ε, a, b ≥ 0`) together
with a topological block order `blocks` whose blocks have strong diameter `≤ λ * h`,
`dagReduction oracle G blocks` returns a `((1 + ε)^T, h)`-hopset `E` with
`T = dagIters (groupFactor λ h) blocks.length ≤ 4 * max 1 (log_λ n)` using `T` sequential
calls to `oracle` on graphs with at most `|E| + |E(G)|` edges, satisfying:
1. General size bound: `|E| ≤ (1 + a)^T * (|E(G)| + T * b)`,
2. Small-`a` size bound: if `a * T ≤ 1`, then `|E| ≤ 3 * T * (a * |E(G)| + b)`. -/
theorem dagReduction_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ}
    (hlam : 9 ≤ lam) (hh : 9 ≤ h) (heps : 0 ≤ eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (blocks : List (Finset V))
    (htopo : IsTopologicalBlockOrder G blocks)
    (hdiam : ∀ C ∈ blocks, G.HasStrongDiameter C (lam * h)) :
    let res := dagReduction oracle G blocks
    let T := dagIters (groupFactor lam h) blocks.length
    (T : ℝ) ≤ 4 * max 1 (Real.log (Fintype.card V : ℝ) / Real.log (lam : ℝ)) ∧
    IsHopset G res.1 ((1 + eps) ^ T) h ∧
    res.2.seqOracleCalls = T ∧
    res.2.addWork = 0 ∧
    res.2.addDepth = 0 ∧
    res.2.maxOracleEdges ≤ res.1.edgeCount + G.edgeCount ∧
    (res.1.edgeCount : ℝ) ≤ (1 + a) ^ T * ((G.edgeCount : ℝ) + (T : ℝ) * b) ∧
    (a * (T : ℝ) ≤ 1 →
      (res.1.edgeCount : ℝ) ≤ 3 * (T : ℝ) * (a * (G.edgeCount : ℝ) + b)) := by
  have hlen_ge1 : blocks.length ≥ 1 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨C, hC, _⟩ := htopo.covers v
    exact List.length_pos_of_mem hC
  have hT_le := dagIters_groupFactor_le hlam hh (length_le_card_of_topo htopo)
  have hblk_hop : ∀ C ∈ blocks, ((G.union (empty V)).restrict C).HasApproxHopbound 1 (lam * h) := by
    intro C hC
    rw [hasApproxHopbound_iff, union_empty]
    intro u v
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · rw [hopDist_eq_dist_of_dist_le ((hasStrongDiameter_iff.mp (hdiam C hC)) u hu v hv),
          ENNReal.ofReal_one, one_mul]
      · have hnr : ¬(G.restrict C).Reachable u v := by
          intro hr
          obtain ⟨p⟩ := hr.exists_walk
          cases p with
          | nil => exact hv hu
          | @cons _ b _ hadj r =>
            have hlast : ∀ {x y : V} (q : Walk (G.restrict C) x y), x ∈ C → y ∈ C := by
              intro x y q hx
              induction q with
              | nil => exact hx
              | cons h2 _ ih2 => exact ih2 ((adj_restrict_iff G C _ _).mp h2).2.1
            exact hv (hlast r ((adj_restrict_iff G C _ _).mp hadj).2.1)
        rw [(dist_eq_top_iff _ u v).mpr hnr, ENNReal.ofReal_one, one_mul]
        exact le_top
    · by_cases huv : u = v
      · subst huv; simp
      · have hnr : ¬(G.restrict C).Reachable u v := by
          intro hr
          obtain ⟨p⟩ := hr.exists_walk
          cases p with
          | nil => exact huv rfl
          | cons hadj _ => exact hu ((adj_restrict_iff G C _ _).mp hadj).1
        rw [(dist_eq_top_iff _ u v).mpr hnr, ENNReal.ofReal_one, one_mul]
        exact le_top
  have hmain := dagReductionAux_spec hlam hh heps ha hb oracle G blocks (empty V) 1 ParCost.zero
    le_rfl hlen_ge1 (by simpa using htopo) (by simp) hblk_hop (by simp [ParCost.zero]) 0
    (by simp)
  dsimp only [dagReduction] at hmain ⊢
  simp only [one_mul, zero_add, union_empty, ParCost.zero] at hmain
  set T := dagIters (groupFactor lam h) blocks.length
  set E := (dagReductionAux oracle G (empty V) 1 blocks ParCost.zero).1
  have hEsz : (E.edgeCount : ℝ) ≤
      ((1 + a) ^ T - 1) * (G.edgeCount : ℝ) + (T : ℝ) * (1 + a) ^ T * b := hmain.2.2.2.2.2
  refine ⟨hT_le, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, ?_, ?_⟩
  · have hm_nn : (0 : ℝ) ≤ (G.edgeCount : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro haT
    have ⟨hle3, hdiff3⟩ := one_add_pow_le_three_of_mul_le_one ha haT
    have hm_nn : (0 : ℝ) ≤ (G.edgeCount : ℝ) := Nat.cast_nonneg _
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
    have h1 : ((1 + a) ^ T - 1) * (G.edgeCount : ℝ) ≤ 3 * (T : ℝ) * a * (G.edgeCount : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff3 hm_nn
    have h2 : (T : ℝ) * (1 + a) ^ T * b ≤ (T : ℝ) * 3 * b := by
      have : (T : ℝ) * (1 + a) ^ T ≤ (T : ℝ) * 3 := mul_le_mul_of_nonneg_left hle3 hT_nn
      exact mul_le_mul_of_nonneg_right this hb
    linarith

/-- Corollary for a `λ * h`-clustered DAG given its topological SCC order (exact statement
interface of Lemma 3.4, `lem:hopsetreductionDAG`). -/
theorem dagReduction_of_clusteredDAG [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {eps a b : ℝ}
    (hlam : 9 ≤ lam) (hh : 9 ≤ h) (heps : 0 ≤ eps) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (oracle : HopsetOracle V lam h eps a b)
    (G : WeightedDigraph V) (hclust : G.IsClusteredDAG (lam * h))
    (comps : List (Finset V)) (hscc : IsTopologicalSCCOrder G comps) :
    let res := dagReduction oracle G comps
    let T := dagIters (groupFactor lam h) comps.length
    (T : ℝ) ≤ 4 * max 1 (Real.log (Fintype.card V : ℝ) / Real.log (lam : ℝ)) ∧
    IsHopset G res.1 ((1 + eps) ^ T) h ∧
    res.2.seqOracleCalls = T ∧
    res.2.maxOracleEdges ≤ res.1.edgeCount + G.edgeCount ∧
    (res.1.edgeCount : ℝ) ≤ (1 + a) ^ T * ((G.edgeCount : ℝ) + (T : ℝ) * b) ∧
    (a * (T : ℝ) ≤ 1 → (res.1.edgeCount : ℝ) ≤ 3 * (T : ℝ) * (a * (G.edgeCount : ℝ) + b)) := by
  have hdiam : ∀ C ∈ comps, G.HasStrongDiameter C (lam * h) := by
    intro C hC
    obtain ⟨u, hu⟩ := hscc.nonempty C hC
    exact (isClusteredDAG_iff.mp hclust) C ⟨u, hu, hscc.is_scc C hC u hu⟩
  have h := dagReduction_spec hlam hh heps ha hb oracle G comps hscc.toIsTopologicalBlockOrder hdiam
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### Formalization Note Witnesses (Section 3.1) -/

/-- Compiling counterexample to literal `λ`-block grouping (`main.tex:423,431`):
a chain of `λ` blocks (each a directed `(h + 1)`-cycle of strong diameter `h`, hence already
having `1`-approx hopbound `h`) linked forward by `λ - 1` inter-block edges is a
`λ * h`-clustered DAG whose union of `λ` consecutive blocks does NOT have `α`-approx hopbound
`λ * h` for any `α > 0`, because reaching the last vertex from vertex `0` requires
`λ * h + (λ - 1) > λ * h` hops. -/
theorem literal_lambda_grouping_exceeds_hopbound (lam h : ℕ) (hlam : 2 ≤ lam) (hh : 1 ≤ h) :
    let N := lam * (h + 1)
    let G : WeightedDigraph (Fin N) :=
      { weight := fun u v ↦
          if v.1 = u.1 + 1 then some 1
          else if u.1 % (h + 1) = h ∧ v.1 + h = u.1 then some 1
          else none }
    (∀ (k : Fin lam),
      let C : Finset (Fin N) := Finset.univ.filter (fun x ↦ x.1 / (h + 1) = k.1)
      G.HasStrongDiameter C h) ∧
    (∀ (α : ℝ), 0 < α → ¬G.HasApproxHopbound α (lam * h)) := by
  intro N G
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have hstep_adj : ∀ (u v : Fin N), v.1 = u.1 + 1 → G.Adj u v := by
    intro u v huv; simp [G, Adj, huv]
  have h_le_succ : ∀ (u v : Fin N), G.Adj u v → v.1 ≤ u.1 + 1 := by
    intro u v hadj
    simp only [G, Adj] at hadj
    split_ifs at hadj with h1 h2
    · omega
    · omega
    · simp at hadj
  have hwalk_progress : ∀ {u v : Fin N} (p : Walk G u v), v.1 ≤ u.1 + p.hopLength := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      have h1 := h_le_succ a b hab
      simp only [Walk.hopLength_cons]; omega
  have hfwd_dist : ∀ (d a : ℕ) (hb : a + d < N) (k : Fin lam),
      a / (h + 1) = k.1 → (a + d) / (h + 1) = k.1 →
      (G.restrict (Finset.univ.filter (fun x : Fin N ↦ x.1 / (h + 1) = k.1))).dist
        ⟨a, by omega⟩ ⟨a + d, hb⟩ ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a hb k _ _
      simp
    | succ d' ih =>
      intro a hb k ha hlast
      have hmid : (a + 1) / (h + 1) = k.1 := by
        have h1 : a / (h + 1) ≤ (a + 1) / (h + 1) := Nat.div_le_div_right (by omega)
        have h2 : (a + 1) / (h + 1) ≤ (a + (d' + 1)) / (h + 1) := Nat.div_le_div_right (by omega)
        omega
      have hadj : (G.restrict (Finset.univ.filter (fun x : Fin N ↦ x.1 / (h + 1) = k.1))).Adj
          ⟨a, by omega⟩ ⟨a + 1, by omega⟩ := by
        rw [adj_restrict_iff]
        exact ⟨by simp [ha], by simp [hmid], hstep_adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ rfl⟩
      have he1 : ((G.restrict _).edgeLen hadj : ℕ) = 1 := by
        rw [edgeLen_restrict]; simp [G, edgeLen]
      have h1 : (G.restrict (Finset.univ.filter (fun x : Fin N ↦ x.1 / (h + 1) = k.1))).dist
          ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ≤ (1 : ℕ) := by
        simpa [he1] using dist_le_edgeLen hadj
      have h2 := ih (a + 1) (by omega) k hmid (by
        have : a + 1 + d' = a + (d' + 1) := by omega
        simpa [this] using hlast)
      have heqv : (⟨a + 1 + d', by omega⟩ : Fin N) = ⟨a + (d' + 1), hb⟩ := Fin.ext (by simp; omega)
      rw [heqv] at h2
      calc (G.restrict (Finset.univ.filter (fun x : Fin N ↦ x.1 / (h + 1) = k.1))).dist
            ⟨a, by omega⟩ ⟨a + (d' + 1), hb⟩
          ≤ (G.restrict _).dist ⟨a, by omega⟩ ⟨a + 1, by omega⟩ +
              (G.restrict _).dist ⟨a + 1, by omega⟩ ⟨a + (d' + 1), hb⟩ :=
            dist_triangle _ _ _ _
        _ ≤ (1 : ℕ) + (d' : ℕ) := add_le_add h1 h2
        _ = ((d' + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  constructor
  · intro k C
    rw [hasStrongDiameter_iff]
    intro u hu v hv
    have huk : u.1 / (h + 1) = k.1 := by simpa [C] using hu
    have hvk : v.1 / (h + 1) = k.1 := by simpa [C] using hv
    have hbase : k.1 * (h + 1) ≤ u.1 ∧ u.1 ≤ k.1 * (h + 1) + h := by
      have h1 := Nat.div_add_mod u.1 (h + 1)
      have h2 := Nat.mod_lt u.1 (by omega : 0 < h + 1)
      rw [huk] at h1
      have : (h + 1) * k.1 = k.1 * (h + 1) := mul_comm _ _
      omega
    have hbasev : k.1 * (h + 1) ≤ v.1 ∧ v.1 ≤ k.1 * (h + 1) + h := by
      have h1 := Nat.div_add_mod v.1 (h + 1)
      have h2 := Nat.mod_lt v.1 (by omega : 0 < h + 1)
      rw [hvk] at h1
      have : (h + 1) * k.1 = k.1 * (h + 1) := mul_comm _ _
      omega
    by_cases huv : u.1 ≤ v.1
    · have hfd := hfwd_dist (v.1 - u.1) u.1 (by omega) k huk (by
        have : u.1 + (v.1 - u.1) = v.1 := by omega
        simpa [this] using hvk)
      have heqv : (⟨u.1 + (v.1 - u.1), by omega⟩ : Fin N) = v := Fin.ext (by simp; omega)
      have hequ : (⟨u.1, by omega⟩ : Fin N) = u := Fin.ext rfl
      rw [hequ, heqv] at hfd
      exact le_trans hfd (Nat.cast_le.mpr (by omega))
    · have htop_lt : k.1 * (h + 1) + h < N := by
        have h1 : (k.1 + 1) * (h + 1) ≤ lam * (h + 1) := Nat.mul_le_mul_right (h + 1) k.2
        have h2 : (k.1 + 1) * (h + 1) = k.1 * (h + 1) + h + 1 := by ring
        omega
      have htop_div : (k.1 * (h + 1) + h) / (h + 1) = k.1 := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
      have hbot_div : (k.1 * (h + 1)) / (h + 1) = k.1 := Nat.mul_div_left k.1 (by omega)
      have h1 : (G.restrict C).dist u ⟨k.1 * (h + 1) + h, htop_lt⟩ ≤
          (k.1 * (h + 1) + h - u.1 : ℕ) := by
        have hfd := hfwd_dist (k.1 * (h + 1) + h - u.1) u.1 (by omega) k huk (by
          have : u.1 + (k.1 * (h + 1) + h - u.1) = k.1 * (h + 1) + h := by omega
          simpa [this] using htop_div)
        have heq1 : (⟨u.1 + (k.1 * (h + 1) + h - u.1), by omega⟩ : Fin N) =
            ⟨k.1 * (h + 1) + h, htop_lt⟩ := Fin.ext (by simp; omega)
        simpa [C, heq1] using hfd
      have hback : (G.restrict C).Adj ⟨k.1 * (h + 1) + h, htop_lt⟩ ⟨k.1 * (h + 1), by omega⟩ := by
        rw [adj_restrict_iff]
        refine ⟨by simp [C, htop_div], by simp [C, hbot_div], ?_⟩
        have hmod : (k.1 * (h + 1) + h) % (h + 1) = h := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        simp [G, Adj, hmod]
      have hback_len : ((G.restrict C).edgeLen hback : ℕ) = 1 := by
        rw [edgeLen_restrict]
        have hmod : (k.1 * (h + 1) + h) % (h + 1) = h := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        have hne : k.1 * (h + 1) ≠ k.1 * (h + 1) + h + 1 := by omega
        simp [G, edgeLen, hne, hmod]
      have h2 : (G.restrict C).dist ⟨k.1 * (h + 1) + h, htop_lt⟩ ⟨k.1 * (h + 1), by omega⟩ ≤
          (1 : ℕ) := by
        simpa [hback_len] using dist_le_edgeLen hback
      have h3 : (G.restrict C).dist ⟨k.1 * (h + 1), by omega⟩ v ≤ (v.1 - k.1 * (h + 1) : ℕ) := by
        have hfd := hfwd_dist (v.1 - k.1 * (h + 1)) (k.1 * (h + 1)) (by omega) k hbot_div (by
          have : k.1 * (h + 1) + (v.1 - k.1 * (h + 1)) = v.1 := by omega
          simpa [this] using hvk)
        have heq2 : (⟨k.1 * (h + 1) + (v.1 - k.1 * (h + 1)), by omega⟩ : Fin N) = v :=
          Fin.ext (by simp; omega)
        simpa [C, heq2] using hfd
      calc (G.restrict C).dist u v
          ≤ (G.restrict C).dist u ⟨k.1 * (h + 1) + h, htop_lt⟩ +
              (G.restrict C).dist ⟨k.1 * (h + 1) + h, htop_lt⟩ v := dist_triangle _ _ _ _
        _ ≤ (G.restrict C).dist u ⟨k.1 * (h + 1) + h, htop_lt⟩ +
              ((G.restrict C).dist ⟨k.1 * (h + 1) + h, htop_lt⟩ ⟨k.1 * (h + 1), by omega⟩ +
                (G.restrict C).dist ⟨k.1 * (h + 1), by omega⟩ v) :=
            add_le_add le_rfl (dist_triangle _ _ _ _)
        _ ≤ ((k.1 * (h + 1) + h - u.1 : ℕ) : ℕ∞) + ((1 : ℕ) + ((v.1 - k.1 * (h + 1) : ℕ) : ℕ∞)) :=
            add_le_add h1 (add_le_add h2 h3)
        _ ≤ (h : ℕ∞) := by norm_cast; omega
  · intro α hα hhop
    have hreach : ∀ (d : ℕ) (hd : d < N), G.Reachable ⟨0, hN_pos⟩ ⟨d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; exact reachable_refl G _
      | succ d' ih =>
        intro hd
        exact reachable_trans (ih (by omega))
          (Reachable.of_walk (Walk.single (hstep_adj ⟨d', by omega⟩ ⟨d' + 1, hd⟩ rfl)))
    obtain ⟨q, hqlen, _⟩ := (hasApproxHopbound_iff_walks hα).mp hhop
      ⟨0, hN_pos⟩ ⟨N - 1, by omega⟩ (hreach (N - 1) (by omega))
    have hprog : N - 1 ≤ 0 + q.hopLength := hwalk_progress q
    have hN_eq : N = lam * h + lam := by simp [N]; ring
    omega

/-- Compiling counterexample to literal `2 * log_λ n` iteration bound (`main.tex:407,433`):
even with exact `λ`-division (`k = λ = 9`, `n = 10`), `dagIters 9 10 = 3 > 2 * log_9 10`. -/
theorem literal_two_log_bound_exceeded :
    (dagIters 9 10 : ℝ) > 2 * (Real.log 10 / Real.log 9) := by
  have hiters : dagIters 9 10 = 3 := by
    rw [dagIters_eq_succ (by omega) (by omega)]
    have h1 : (10 + 9 - 1) / 9 = 2 := by norm_num
    rw [h1, dagIters_eq_succ (by omega) (by omega)]
    have h2 : (2 + 9 - 1) / 9 = 1 := by norm_num
    rw [h2, dagIters_one]
  rw [hiters, gt_iff_lt]
  have hlog9_pos : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  rw [mul_div_assoc', div_lt_iff₀ hlog9_pos]
  have hpow : (10 : ℝ) ^ 2 < (9 : ℝ) ^ 3 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog ⊢
  linarith

end WeightedDigraph

end Papers.arxiv_2508_20302
