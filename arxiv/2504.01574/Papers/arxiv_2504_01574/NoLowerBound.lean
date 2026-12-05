module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, Benoît Groz, "Cutwidth
   Bounds via Vertex Partitions", arXiv:2504.01574, https://arxiv.org/abs/2504.01574. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2504_01574.Defs
public import Papers.arxiv_2504_01574.Subdivision
public import Papers.arxiv_2504_01574.UpperBound
public import Papers.arxiv_2504_01574.LowerBound

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Unbounded Condensation Cutwidth with Constant Graph Cutwidth

This module formalizes Proposition 4.3 (`prp:nolow`, `main.tex:1078-1165`) of Antoine Amarilli
and Benoît Groz, *Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`), showing that the
cutwidth `x` of the SCC condensation multigraph is not a lower bound on the cutwidth of a
directed graph: for every `n ≥ 3`, the graph `G_n` consisting of two directed `n`-cycles joined by
`n` matching arcs has condensation cutwidth `n`, maximum SCC cutwidth `2`, and overall cutwidth at
most `5`. It also records concrete unconditional non-degenerate witnesses for the paper's main
theorems.

## Main definitions

* `undirectedCycle`: the undirected `n`-cycle on `Fin n` (`n ≥ 3`).
* `twoCycleLadderGraph`: the simple oriented directed graph `G_n` on `Bool × Fin n` (`n ≥ 3`,
  Figure 4, `fig:nolow`, `main.tex:1150-1155`).

## Main results

* `cutwidth_undirectedCycle`: every undirected `n`-cycle (`n ≥ 3`) has cutwidth `2`.
* `cutwidth_condensation_twoCycleLadderGraph`: `G_n`'s condensation multigraph has cutwidth `n`.
* `maxSccCutwidth_twoCycleLadderGraph`: every SCC of `G_n` has cutwidth `2`.
* `cutwidth_twoCycleLadderGraph_le_five`: `G_n` has cutwidth at most `5`.
* `exists_digraph_condensation_cutwidth_unbounded` (`prp:nolow`, `main.tex:1078-1083`):
  uniform constant bound (`B = 5`) for all `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2504_01574

open UndirectedMultigraph

/-! ### Undirected `n`-cycles (`n ≥ 3`) have cutwidth `2` -/

section CycleCutwidth

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n` for `n ≥ 3`. -/
def nextMod {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `i ↦ (i + n - 1) mod n` on `Fin n` for `n ≥ 3`. -/
def prevMod {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩

private theorem nextMod_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextMod hn i ≠ i := by
  intro h
  have hval : (i.val + 1) % n = i.val := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

private theorem nextMod_nextMod_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextMod hn (nextMod hn i) ≠ i := by
  intro h
  have hval : ((i.val + 1) % n + 1) % n = i.val := congrArg Fin.val h
  by_cases hi1 : i.val + 2 < n
  · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt hi1] at hval
    omega
  · by_cases hi2 : i.val + 1 < n
    · have heq : i.val + 2 = n := by omega
      have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hi2
      rw [h1, heq, Nat.mod_self] at hval
      omega
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
      omega

private theorem nextMod_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (nextMod hn) := by
  intro i j h
  have hval : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val h
  ext
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    omega
  · have hjeq : j.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi, hjeq, Nat.mod_self] at hval
    omega
  · have hieq : i.val + 1 = n := by omega
    rw [hieq, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval
    omega
  · omega

private theorem nextMod_prevMod {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextMod hn (prevMod hn i) = i := by
  ext
  simp only [nextMod, prevMod]
  by_cases hi : i.val = 0
  · have h1 : (i.val + n - 1) % n = n - 1 := by
      rw [hi, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self, hi]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

private theorem prevMod_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevMod hn i ≠ i := by
  intro h
  have := congrArg (nextMod hn) h
  rw [nextMod_prevMod] at this
  exact nextMod_ne_self hn i this.symm

private theorem iterate_nextMod_val {n : ℕ} (hn : 3 ≤ n) (d : ℕ) (i : Fin n) :
    ((nextMod hn)^[d] i).val = (i.val + d) % n := by
  induction d generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [nextMod, Nat.mod_add_mod]
    congr 1
    omega

/-- The undirected `n`-cycle on `Fin n` (`n ≥ 3`). -/
def undirectedCycle {n : ℕ} (hn : 3 ≤ n) : UndirectedMultigraph (Fin n) where
  edges := Finset.univ.val.map fun i : Fin n ↦ s(i, nextMod hn i)
  loopless e he := by
    rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact (nextMod_ne_self hn i).symm

private theorem cutSize_undirectedCycle_initial_le_two {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    (undirectedCycle hn).cutSize {i : Fin n | i.val < t} ≤ 2 := by
  classical
  rw [cutSize_eq_card_filter]
  simp only [undirectedCycle, Multiset.filter_map, Multiset.card_map]
  have hcard :
      (Finset.univ.val.filter (edgeCrosses {i : Fin n | i.val < t} ∘
        fun i : Fin n ↦ s(i, nextMod hn i))).card =
      (Finset.univ.filter fun i : Fin n ↦
        edgeCrosses {j : Fin n | j.val < t} s(i, nextMod hn i)).card := rfl
  rw [hcard]
  by_cases ht0 : t = 0
  · subst ht0
    have hempty : (Finset.univ.filter fun i : Fin n ↦
        edgeCrosses {j : Fin n | j.val < 0} s(i, nextMod hn i)) = ∅ := by
      ext i
      simp [edgeCrosses_mk_iff]
    rw [hempty]
    simp
  · by_cases htn : n ≤ t
    · have hempty : (Finset.univ.filter fun i : Fin n ↦
          edgeCrosses {j : Fin n | j.val < t} s(i, nextMod hn i)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [edgeCrosses_mk_iff]
        have h1 : i.val < t := lt_of_lt_of_le i.isLt htn
        have h2 : (nextMod hn i).val < t := lt_of_lt_of_le (nextMod hn i).isLt htn
        simp [h1, h2]
      rw [hempty]
      simp
    · let a : Fin n := ⟨t - 1, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hsub :
          (Finset.univ.filter fun i : Fin n ↦
            edgeCrosses {j : Fin n | j.val < t} s(i, nextMod hn i)) ⊆ {a, b} := by
        intro i hi
        have hcross := (Finset.mem_filter.mp hi).2
        rw [edgeCrosses_mk_iff] at hcross
        simp only [Set.mem_ofPred_eq, not_lt] at hcross
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hlast : i.val + 1 < n
        · have hnext : (nextMod hn i).val = i.val + 1 := Nat.mod_eq_of_lt hlast
          rw [hnext] at hcross
          left
          ext
          simp only [a]
          omega
        · right
          ext
          simp only [b]
          omega
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

/-- Every undirected `n`-cycle (`n ≥ 3`) has cutwidth `2` (`main.tex:1154-1155`). -/
theorem cutwidth_undirectedCycle {n : ℕ} (hn : 3 ≤ n) :
    (undirectedCycle hn).cutwidth = 2 := by
  classical
  apply le_antisymm
  · refine le_trans ((undirectedCycle hn).cutwidth_le_orderCutwidth
      (LinearOrder.lift' (Equiv.refl (Fin n)) (Equiv.refl (Fin n)).injective)) ?_
    rw [orderCutwidth_lift_fin_le_iff]
    intro t _
    exact cutSize_undirectedCycle_initial_le_two hn t
  · rw [le_cutwidth_iff]
    intro r
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let m : Fin n := @Finset.min' (Fin n) r Finset.univ hne
    let S : Set (Fin n) := {v | r.le v m}
    have hS : IsCutRespecting r S := isCutRespecting_Iic r m
    have hm_in : m ∈ S := r.le_refl m
    have hnot_in : ∀ v : Fin n, v ≠ m → v ∉ S := by
      intro v hne_v hvS
      have hmin : r.le m v := @Finset.min'_le (Fin n) r Finset.univ v (Finset.mem_univ v)
      exact hne_v (@le_antisymm (Fin n) r.toPartialOrder v m hvS hmin)
    have hcut : 2 ≤ (undirectedCycle hn).cutSize S := by
      rw [cutSize_eq_card_filter]
      simp only [undirectedCycle, Multiset.filter_map, Multiset.card_map]
      change 2 ≤ (Finset.univ.filter fun i : Fin n ↦
        edgeCrosses S s(i, nextMod hn i)).card
      have hm_mem : m ∈ Finset.univ.filter (fun i : Fin n ↦ edgeCrosses S s(i, nextMod hn i)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, (edgeCrosses_mk_iff S m _).mpr ?_⟩
        exact Or.inl ⟨hm_in, hnot_in (nextMod hn m) (nextMod_ne_self hn m)⟩
      have hp_mem : prevMod hn m ∈
          Finset.univ.filter (fun i : Fin n ↦ edgeCrosses S s(i, nextMod hn i)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [nextMod_prevMod, edgeCrosses_mk_iff]
        exact Or.inr ⟨hm_in, hnot_in (prevMod hn m) (prevMod_ne_self hn m)⟩
      have hpair : ({m, prevMod hn m} : Finset (Fin n)) ⊆
          Finset.univ.filter fun i : Fin n ↦ edgeCrosses S s(i, nextMod hn i) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hm_mem
        · exact hp_mem
      have hcard2 : ({m, prevMod hn m} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (prevMod_ne_self hn m).symm
      rw [← hcard2]
      exact Finset.card_le_card hpair
    exact le_trans hcut ((undirectedCycle hn).cutSize_le_orderCutwidth hS)

end CycleCutwidth

/-! ### Proposition 4.3: The two-cycle ladder graph `G_n` -/

section PropositionNoLow

/-- The directed graph `G_n` on `Bool × Fin n` (`n ≥ 3`, Figure 4, `fig:nolow`,
`main.tex:1150-1155`): two directed `n`-cycles on `{false} × Fin n` and `{true} × Fin n` joined
by the `n` arcs `((false, i), (true, i))`. -/
def twoCycleLadderGraph {n : ℕ} (hn : 3 ≤ n) : DirectedMultigraph (Bool × Fin n) where
  edges :=
    (Finset.univ.val.map fun i : Fin n ↦ ((false, i), (false, nextMod hn i))) +
    (Finset.univ.val.map fun i : Fin n ↦ ((true, i), (true, nextMod hn i))) +
    (Finset.univ.val.map fun i : Fin n ↦ ((false, i), (true, i)))
  loopless e he := by
    rcases Multiset.mem_add.mp he with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · rcases Multiset.mem_map.mp h1a with ⟨i, _, rfl⟩
        intro h
        exact nextMod_ne_self hn i (congrArg Prod.snd h).symm
      · rcases Multiset.mem_map.mp h1b with ⟨i, _, rfl⟩
        intro h
        exact nextMod_ne_self hn i (congrArg Prod.snd h).symm
    · rcases Multiset.mem_map.mp h2 with ⟨i, _, rfl⟩
      intro h
      exact Bool.false_ne_true (congrArg Prod.fst h)

/-- `twoCycleLadderGraph hn` is a simple oriented directed graph (no parallel or antiparallel
arcs). -/
theorem twoCycleLadderGraph_isOriented {n : ℕ} (hn : 3 ≤ n) :
    (twoCycleLadderGraph hn).IsOriented := by
  rw [DirectedMultigraph.isOriented_iff]
  constructor
  · simp only [twoCycleLadderGraph]
    rw [Multiset.nodup_add, Multiset.nodup_add]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine Multiset.Nodup.map ?_ Finset.univ.nodup
      intro i j hij
      exact congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.2) hij
    · refine Multiset.Nodup.map ?_ Finset.univ.nodup
      intro i j hij
      exact congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.2) hij
    · rw [Multiset.disjoint_left]
      intro e he₁ he₂
      rcases Multiset.mem_map.mp he₁ with ⟨i, _, rfl⟩
      rcases Multiset.mem_map.mp he₂ with ⟨j, _, hij⟩
      exact Bool.false_ne_true (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.1) hij).symm
    · refine Multiset.Nodup.map ?_ Finset.univ.nodup
      intro i j hij
      exact congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.2) hij
    · rw [Multiset.disjoint_left]
      intro e he₁ he₂
      rcases Multiset.mem_map.mp he₂ with ⟨j, _, rfl⟩
      rcases Multiset.mem_add.mp he₁ with h1a | h1b
      · rcases Multiset.mem_map.mp h1a with ⟨i, _, hij⟩
        exact Bool.false_ne_true
          (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.2.1) hij)
      · rcases Multiset.mem_map.mp h1b with ⟨i, _, hij⟩
        exact Bool.false_ne_true
          (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.1) hij).symm
  · intro u v huv hvu
    have hchar : ∀ a b : Bool × Fin n, (a, b) ∈ (twoCycleLadderGraph hn).edges →
        (a.1 = false ∧ b.1 = false ∧ b.2 = nextMod hn a.2) ∨
        (a.1 = true ∧ b.1 = true ∧ b.2 = nextMod hn a.2) ∨
        (a.1 = false ∧ b.1 = true ∧ b.2 = a.2) := by
      intro a b hab
      simp only [twoCycleLadderGraph, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
        Finset.mem_univ, true_and] at hab
      rcases hab with (⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    rcases hchar u v huv with ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, _⟩ <;>
      rcases hchar v u hvu with ⟨hv1', hu1', hu2⟩ | ⟨hv1', hu1', hu2⟩ | ⟨hv1', hu1', _⟩
    · exact nextMod_nextMod_ne_self hn u.2 (by rw [← hv2, ← hu2])
    · exact Bool.false_ne_true (hu1.symm.trans hu1')
    · exact Bool.false_ne_true (hu1.symm.trans hu1')
    · exact Bool.false_ne_true (hu1'.symm.trans hu1)
    · exact nextMod_nextMod_ne_self hn u.2 (by rw [← hv2, ← hu2])
    · exact Bool.false_ne_true (hv1'.symm.trans hv1)
    · exact Bool.false_ne_true (hv1'.symm.trans hv1)
    · exact Bool.false_ne_true (hu1.symm.trans hu1')
    · exact Bool.false_ne_true (hv1'.symm.trans hv1)

/-- `twoCycleLadderGraph hn` is a simple directed graph. -/
theorem twoCycleLadderGraph_isSimple {n : ℕ} (hn : 3 ≤ n) :
    (twoCycleLadderGraph hn).IsSimple :=
  (twoCycleLadderGraph_isOriented hn).isSimple

private theorem reachable_within_layer {n : ℕ} (hn : 3 ≤ n) (b : Bool) (i j : Fin n) :
    (twoCycleLadderGraph hn).Reachable (b, i) (b, j) := by
  have hstep : ∀ k : Fin n, ((b, k), (b, nextMod hn k)) ∈ (twoCycleLadderGraph hn).edges := by
    intro k
    cases b
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩))))
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩))))
  have hiter : ∀ d : ℕ, (twoCycleLadderGraph hn).Reachable (b, i) (b, (nextMod hn)^[d] i) := by
    intro d
    induction d with
    | zero => exact DirectedMultigraph.reachable_refl _ _
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (DirectedMultigraph.reachable_of_mem_edges (hstep _))
  let d : ℕ := (j.val + n - i.val) % n
  have htarget : (nextMod hn)^[d] i = j := by
    ext
    rw [iterate_nextMod_val hn d i]
    have hd : (i.val + (j.val + n - i.val) % n) % n = (i.val + (j.val + n - i.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hd]
    have hsum : i.val + (j.val + n - i.val) = j.val + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [← htarget]
  exact hiter d

private theorem fst_eq_true_of_reachable {n : ℕ} (hn : 3 ≤ n) {u v : Bool × Fin n}
    (h : (twoCycleLadderGraph hn).Reachable u v) (hu : u.1 = true) : v.1 = true := by
  rw [DirectedMultigraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | @tail a b _ hab ih =>
    simp only [twoCycleLadderGraph, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and] at hab
    rcases hab with (⟨i, heq⟩ | ⟨i, heq⟩) | ⟨i, heq⟩
    · have ha : a.1 = false := (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.1.1) heq).symm
      exact False.elim (Bool.false_ne_true (ha.symm.trans ih))
    · exact (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.2.1) heq).symm
    · exact (congrArg (fun p : (Bool × Fin n) × (Bool × Fin n) ↦ p.2.1) heq).symm

/-- Exact classification of the two SCCs of `G_n`: `{false} × Fin n` and `{true} × Fin n`
(`main.tex:1154-1155`). -/
private theorem sccPart_twoCycleLadderGraph {n : ℕ} (hn : 3 ≤ n) (p : Bool × Fin n) :
    (twoCycleLadderGraph hn).sccPartition.part p =
      Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = p.1 := by
  ext q
  rw [DirectedMultigraph.mem_sccPartition_part_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    cases hp : p.1 <;> cases hq : q.1
    · rfl
    · exact False.elim (Bool.false_ne_true (hp.symm.trans (fst_eq_true_of_reachable hn h2 hq)))
    · exact False.elim (Bool.false_ne_true (hq.symm.trans (fst_eq_true_of_reachable hn h1 hp)))
    · rfl
  · intro heq
    rcases p with ⟨bp, ip⟩
    rcases q with ⟨bq, iq⟩
    simp only at heq
    subst heq
    exact ⟨reachable_within_layer hn bq ip iq, reachable_within_layer hn bq iq ip⟩

/-- Each SCC of `G_n` induces an undirected `n`-cycle and therefore has cutwidth `2`
(`main.tex:1154-1155`). -/
theorem maxSccCutwidth_twoCycleLadderGraph {n : ℕ} (hn : 3 ≤ n) :
    (twoCycleLadderGraph hn).maxSccCutwidth = 2 := by
  have _ : Nonempty (Bool × Fin n) := ⟨(false, ⟨0, by omega⟩)⟩
  have hlayer : ∀ b : Bool,
      ((twoCycleLadderGraph hn).induce
        ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = b : Finset (Bool × Fin n)) :
          Set (Bool × Fin n))).cutwidth = 2 := by
    intro b
    let emb : Fin n ↪ Bool × Fin n :=
      { toFun := fun i ↦ (b, i)
        inj' := fun _ _ h ↦ congrArg Prod.snd h }
    have hmap : (undirectedCycle hn).map emb =
        ((twoCycleLadderGraph hn).induce
          ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = b : Finset (Bool × Fin n)) :
            Set (Bool × Fin n))).underlying := by
      classical
      apply UndirectedMultigraph.ext
      rw [map_edges, DirectedMultigraph.underlying_induce, induce_edges]
      simp only [undirectedCycle, DirectedMultigraph.underlying_edges,
        twoCycleLadderGraph, Multiset.map_add, Multiset.filter_add, Multiset.map_map]
      have hkill : ∀ g : Fin n → Sym2 (Bool × Fin n),
          (∀ i, ¬ ∀ v ∈ g i, v.1 = b) →
          (Finset.univ.val.map g).filter
            (fun e ↦ ∀ v ∈ e,
              v ∈ ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = b : Finset (Bool × Fin n)) :
                Set (Bool × Fin n))) = 0 := by
        intro g hg
        refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
        rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
        simpa using hg i
      have hkeep : ∀ g : Fin n → Sym2 (Bool × Fin n),
          (∀ i, ∀ v ∈ g i, v.1 = b) →
          (Finset.univ.val.map g).filter
            (fun e ↦ ∀ v ∈ e,
              v ∈ ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = b : Finset (Bool × Fin n)) :
                Set (Bool × Fin n))) = Finset.univ.val.map g := by
        intro g hg
        refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
        rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
        simpa using hg i
      cases b
      · rw [hkeep _ (fun _ ↦ by simp), hkill _ (fun _ ↦ by simp), hkill _ (fun _ ↦ by simp)]
        simp only [add_zero]
        rfl
      · rw [hkill _ (fun _ ↦ by simp), hkeep _ (fun _ ↦ by simp), hkill _ (fun _ ↦ by simp)]
        simp only [zero_add, add_zero]
        rfl
    rw [DirectedMultigraph.cutwidth_eq_underlying, ← hmap, cutwidth_map_eq,
      cutwidth_undirectedCycle hn]
  rw [DirectedMultigraph.maxSccCutwidth_eq_iff]
  constructor
  · intro C hC
    rw [DirectedMultigraph.mem_sccPartition_parts_iff] at hC
    rcases hC with ⟨p, rfl⟩
    rw [sccPart_twoCycleLadderGraph hn p, hlayer p.1]
  · refine ⟨(twoCycleLadderGraph hn).sccPartition.part (false, ⟨0, by omega⟩),
      (twoCycleLadderGraph hn).sccPartition.part_mem.mpr (Finset.mem_univ _), ?_⟩
    rw [sccPart_twoCycleLadderGraph hn (false, ⟨0, by omega⟩), hlayer false]

/-- The condensation multigraph of `G_n` consists of two vertices connected by `n` parallel edges,
hence has cutwidth `n` (`main.tex:1157-1161`). -/
theorem cutwidth_condensation_twoCycleLadderGraph {n : ℕ} (hn : 3 ≤ n) :
    (twoCycleLadderGraph hn).condensation.cutwidth = n := by
  classical
  let P := (twoCycleLadderGraph hn).sccPartition
  let cF : P.parts := partOf P (false, ⟨0, by omega⟩)
  let cT : P.parts := partOf P (true, ⟨0, by omega⟩)
  have hpart : ∀ p : Bool × Fin n, partOf P p = if p.1 then cT else cF := by
    intro p
    apply Subtype.ext
    rw [partOf_val]
    cases hp : p.1
    · simp only [Bool.false_eq_true, ↓reduceIte, cF, partOf_val]
      rw [sccPart_twoCycleLadderGraph hn p, sccPart_twoCycleLadderGraph hn, hp]
    · simp only [↓reduceIte, cT, partOf_val]
      rw [sccPart_twoCycleLadderGraph hn p, sccPart_twoCycleLadderGraph hn, hp]
  have hne : cF ≠ cT := by
    intro heq
    have hval : P.part (false, ⟨0, by omega⟩) = P.part (true, ⟨0, by omega⟩) := by
      simpa [cF, cT, partOf_val] using congrArg Subtype.val heq
    have hmem : (false, (⟨0, by omega⟩ : Fin n)) ∈ P.part (true, ⟨0, by omega⟩) := by
      rw [← hval]
      exact P.mem_part_self.mpr (Finset.mem_univ _)
    rw [sccPart_twoCycleLadderGraph hn] at hmem
    simp at hmem
  let twoVertGraph : UndirectedMultigraph (Fin 2) :=
    { edges := Multiset.replicate n s(0, 1)
      loopless := fun e he ↦ by
        rw [Multiset.eq_of_mem_replicate he, Sym2.mk_isDiag_iff]
        decide }
  let emb : Fin 2 ↪ P.parts :=
    { toFun := fun i ↦ match i with | 0 => cF | 1 => cT
      inj' := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (hne hab)
        · exact False.elim (hne hab.symm)
        · rfl }
  have hmap : twoVertGraph.map emb = (twoCycleLadderGraph hn).condensation.underlying := by
    apply UndirectedMultigraph.ext
    rw [map_edges, DirectedMultigraph.condensation_eq_quotient,
      DirectedMultigraph.underlying_quotient, quotient_edges]
    have hedge : (twoCycleLadderGraph hn).underlying.edges =
        (Finset.univ.val.map fun i : Fin n ↦ s((false, i), (false, nextMod hn i))) +
        (Finset.univ.val.map fun i : Fin n ↦ s((true, i), (true, nextMod hn i))) +
        (Finset.univ.val.map fun i : Fin n ↦ s((false, i), (true, i))) := by
      rw [DirectedMultigraph.underlying_edges]
      simp only [twoCycleLadderGraph, Multiset.map_add, Multiset.map_map]
      rfl
    rw [hedge]
    simp only [twoVertGraph, Multiset.filter_add, Multiset.map_add, Multiset.map_replicate]
    change Multiset.replicate n s(cF, cT) = _
    have hkill_f : ∀ {instD : DecidablePred (fun e : Sym2 (Bool × Fin n) ↦
          ¬ (e.map (partOf (twoCycleLadderGraph hn).sccPartition)).IsDiag)},
        @Multiset.filter _ _ instD
          (Finset.univ.val.map fun i : Fin n ↦ s((false, i), (false, nextMod hn i))) = 0 := by
      intro instD
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
      simp [Sym2.mk_isDiag_iff, P, hpart]
    have hkill_t : ∀ {instD : DecidablePred (fun e : Sym2 (Bool × Fin n) ↦
          ¬ (e.map (partOf (twoCycleLadderGraph hn).sccPartition)).IsDiag)},
        @Multiset.filter _ _ instD
          (Finset.univ.val.map fun i : Fin n ↦ s((true, i), (true, nextMod hn i))) = 0 := by
      intro instD
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
      simp [Sym2.mk_isDiag_iff, P, hpart]
    have hkeep_c : ∀ {instD : DecidablePred (fun e : Sym2 (Bool × Fin n) ↦
          ¬ (e.map (partOf (twoCycleLadderGraph hn).sccPartition)).IsDiag)},
        @Multiset.filter _ _ instD
          (Finset.univ.val.map fun i : Fin n ↦ s((false, i), (true, i))) =
        Finset.univ.val.map fun i : Fin n ↦ s((false, i), (true, i)) := by
      intro instD
      refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
      simpa [Sym2.mk_isDiag_iff, P, hpart] using hne
    rw [hkill_f, hkill_t, hkeep_c]
    simp only [Multiset.map_zero, zero_add, Multiset.map_map]
    have hconst : (Sym2.map (partOf (twoCycleLadderGraph hn).sccPartition) ∘
        fun i : Fin n ↦ s((false, i), (true, i))) = fun _ ↦ s(cF, cT) := by
      funext i
      change s(partOf P (false, i), partOf P (true, i)) = s(cF, cT)
      simp [hpart]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_fin]
  rw [DirectedMultigraph.cutwidth_eq_underlying, ← hmap, cutwidth_map_eq]
  apply le_antisymm
  · refine le_trans (twoVertGraph.cutwidth_le_orderCutwidth
      (LinearOrder.lift' (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)).injective)) ?_
    rw [orderCutwidth_le_iff]
    intro S _
    exact le_trans (twoVertGraph.cutSize_le_card_edges S) (by simp [twoVertGraph])
  · rw [le_cutwidth_iff]
    intro r
    have hmul : n ≤ twoVertGraph.edgeMultiplicity 0 1 := by
      rw [← replicate_le_edges_iff_le_edgeMultiplicity]
    rcases @lt_trichotomy (Fin 2) r 0 1 with hlt | heq | hgt
    · have hS := isCutRespecting_Iio r 1
      exact le_trans (le_trans hmul (twoVertGraph.edgeMultiplicity_le_cutSize_of_mem_of_notMem
        (u := 0) (v := 1) hlt (@lt_irrefl (Fin 2) r.toPreorder 1)))
        (twoVertGraph.cutSize_le_orderCutwidth hS)
    · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) heq)
    · have hS := isCutRespecting_Iio r 0
      have hmul' : n ≤ twoVertGraph.edgeMultiplicity 1 0 := by rwa [edgeMultiplicity_comm]
      exact le_trans (le_trans hmul' (twoVertGraph.edgeMultiplicity_le_cutSize_of_mem_of_notMem
        (u := 1) (v := 0) hgt (@lt_irrefl (Fin 2) r.toPreorder 0)))
        (twoVertGraph.cutSize_le_orderCutwidth hS)

/-- The interleaved ordering `u_1 < v_1 < ⋯ < u_n < v_n` witnesses that `G_n` has cutwidth at most
`5` (`main.tex:1161-1164`). -/
theorem cutwidth_twoCycleLadderGraph_le_five {n : ℕ} (hn : 3 ≤ n) :
    (twoCycleLadderGraph hn).cutwidth ≤ 5 := by
  classical
  let e : (Bool × Fin n) ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.2.val + (if p.1 then 1 else 0), by
        split_ifs <;> omega⟩
      invFun := fun k ↦ (decide (k.val % 2 = 1), ⟨k.val / 2, by omega⟩)
      left_inv := by
        rintro ⟨b, i⟩
        cases b
        · ext
          · simp
          · simp
        · ext
          · simp
          · simp; omega
      right_inv := by
        intro k
        ext
        by_cases h : k.val % 2 = 1 <;> simp [h] <;> omega }
  rw [DirectedMultigraph.cutwidth_eq_underlying]
  refine le_trans ((twoCycleLadderGraph hn).underlying.cutwidth_le_orderCutwidth
    (LinearOrder.lift' e e.injective)) ?_
  rw [orderCutwidth_lift_fin_le_iff]
  intro t _
  let S : Set (Bool × Fin n) := {p | (e p).val < t}
  rw [cutSize_eq_card_filter]
  simp only [DirectedMultigraph.underlying_edges, twoCycleLadderGraph, Multiset.map_add,
    Multiset.filter_add, Multiset.card_add, Multiset.map_map]
  -- Summand 1: upper cycle `{false} × Fin n`, at most `2` crossing edges.
  have h1 :
      (((Finset.univ.val.map fun i : Fin n ↦ s((false, i), (false, nextMod hn i)))).filter
        (edgeCrosses S)).card ≤ 2 := by
    let embF : Fin n ↪ Bool × Fin n := ⟨fun i ↦ (false, i), fun _ _ h ↦ congrArg Prod.snd h⟩
    have hpre : embF ⁻¹' S = {i : Fin n | i.val < (t + 1) / 2} := by
      ext i
      change (e (false, i)).val < t ↔ i.val < (t + 1) / 2
      simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    have hle := cutSize_undirectedCycle_initial_le_two hn ((t + 1) / 2)
    rw [← hpre, ← cutSize_map (undirectedCycle hn) embF S, cutSize_eq_card_filter,
      map_edges] at hle
    have hf : (Sym2.map embF ∘ fun i : Fin n ↦ s(i, nextMod hn i)) =
        fun i : Fin n ↦ s((false, i), (false, nextMod hn i)) :=
      funext fun _ ↦ rfl
    simp only [undirectedCycle, Multiset.map_map, hf] at hle
    exact hle
  -- Summand 2: lower cycle `{true} × Fin n`, at most `2` crossing edges.
  have h2 :
      (((Finset.univ.val.map fun i : Fin n ↦ s((true, i), (true, nextMod hn i)))).filter
        (edgeCrosses S)).card ≤ 2 := by
    let embT : Fin n ↪ Bool × Fin n := ⟨fun i ↦ (true, i), fun _ _ h ↦ congrArg Prod.snd h⟩
    have hpre : embT ⁻¹' S = {i : Fin n | i.val < t / 2} := by
      ext i
      change (e (true, i)).val < t ↔ i.val < t / 2
      simp only [e, Equiv.coe_fn_mk, ↓reduceIte]
      omega
    have hle := cutSize_undirectedCycle_initial_le_two hn (t / 2)
    rw [← hpre, ← cutSize_map (undirectedCycle hn) embT S, cutSize_eq_card_filter,
      map_edges] at hle
    have hf : (Sym2.map embT ∘ fun i : Fin n ↦ s(i, nextMod hn i)) =
        fun i : Fin n ↦ s((true, i), (true, nextMod hn i)) :=
      funext fun _ ↦ rfl
    simp only [undirectedCycle, Multiset.map_map, hf] at hle
    exact hle
  -- Summand 3: cross edges `((false, i), (true, i))`, at most `1` crossing edge.
  have h3 :
      (((Finset.univ.val.map fun i : Fin n ↦ s((false, i), (true, i)))).filter
        (edgeCrosses S)).card ≤ 1 := by
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter fun i : Fin n ↦ edgeCrosses S s((false, i), (true, i))).card ≤ 1
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rw [edgeCrosses_mk_iff] at hi' hj'
    simp only [Set.mem_ofPred_eq, S, e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
      add_zero, not_lt] at hi' hj'
    ext
    omega
  change (((Finset.univ.val.map fun i : Fin n ↦ s((false, i), (false, nextMod hn i))).filter
      (edgeCrosses S)).card +
    ((Finset.univ.val.map fun i : Fin n ↦ s((true, i), (true, nextMod hn i))).filter
      (edgeCrosses S)).card) +
    ((Finset.univ.val.map fun i : Fin n ↦ s((false, i), (true, i))).filter
      (edgeCrosses S)).card ≤ 5
  omega

/-- **Proposition 4.3 (`prp:nolow`, `main.tex:1078-1083`)**: there is a universal constant (`5`)
such that for every `n ≥ 3`, there exists a finite simple oriented directed graph `G_n` whose
SCC condensation multigraph has cutwidth `n`, whose maximum SCC cutwidth is `2`, and whose own
cutwidth is at most that constant. -/
theorem exists_digraph_condensation_cutwidth_unbounded :
    ∃ B : ℕ, ∀ n : ℕ, 3 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : DirectedMultigraph V),
        G.IsSimple ∧
        G.IsOriented ∧
        G.condensation.cutwidth = n ∧
        G.maxSccCutwidth = 2 ∧
        (∀ C ∈ G.sccPartition.parts, (G.induce (C : Set V)).cutwidth = 2) ∧
        G.cutwidth ≤ B := by
  refine ⟨5, fun n hn ↦ ⟨Bool × Fin n, inferInstance, inferInstance, twoCycleLadderGraph hn,
    twoCycleLadderGraph_isSimple hn, twoCycleLadderGraph_isOriented hn,
    cutwidth_condensation_twoCycleLadderGraph hn, maxSccCutwidth_twoCycleLadderGraph hn, ?_,
    cutwidth_twoCycleLadderGraph_le_five hn⟩⟩
  intro C hC
  have hle := (DirectedMultigraph.maxSccCutwidth_le_iff _).mp
    (maxSccCutwidth_twoCycleLadderGraph hn).le C hC
  rw [DirectedMultigraph.mem_sccPartition_parts_iff] at hC
  rcases hC with ⟨p, rfl⟩
  rw [sccPart_twoCycleLadderGraph hn p]
  have hge : 2 ≤ ((twoCycleLadderGraph hn).induce
      ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = p.1 : Finset (Bool × Fin n)) :
        Set (Bool × Fin n))).cutwidth := by
    let emb : Fin n ↪ Bool × Fin n :=
      { toFun := fun i ↦ (p.1, i)
        inj' := fun _ _ h ↦ congrArg Prod.snd h }
    have hsub : ((undirectedCycle hn).map emb).edges ≤
        ((twoCycleLadderGraph hn).induce
          ((Finset.univ.filter fun q : Bool × Fin n ↦ q.1 = p.1 : Finset (Bool × Fin n)) :
            Set (Bool × Fin n))).underlying.edges := by
      classical
      rw [map_edges, DirectedMultigraph.underlying_induce, induce_edges]
      simp only [undirectedCycle, DirectedMultigraph.underlying_edges,
        twoCycleLadderGraph, Multiset.map_add, Multiset.filter_add, Multiset.map_map]
      cases hp : p.1
      · refine le_trans (le_trans ?_ (Multiset.le_add_right _ _)) (Multiset.le_add_right _ _)
        rw [Multiset.filter_eq_self.mpr]
        · have heq : (Sym2.map emb ∘ fun i : Fin n ↦ s(i, nextMod hn i)) =
              ((fun e : (Bool × Fin n) × (Bool × Fin n) ↦ s(e.1, e.2)) ∘
                fun i : Fin n ↦ ((false, i), (false, nextMod hn i))) := by
            funext i
            simp [emb, hp]
          rw [heq]
        · intro e he
          rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
          simp
      · refine le_trans (le_trans ?_ (Multiset.le_add_left _ _)) (Multiset.le_add_right _ _)
        rw [Multiset.filter_eq_self.mpr]
        · have heq : (Sym2.map emb ∘ fun i : Fin n ↦ s(i, nextMod hn i)) =
              ((fun e : (Bool × Fin n) × (Bool × Fin n) ↦ s(e.1, e.2)) ∘
                fun i : Fin n ↦ ((true, i), (true, nextMod hn i))) := by
            funext i
            simp [emb, hp]
          rw [heq]
        · intro e he
          rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
          simp
    have hcw := cutwidth_mono hsub
    rw [cutwidth_map_eq, cutwidth_undirectedCycle hn, ← DirectedMultigraph.cutwidth_eq_underlying]
      at hcw
    exact hcw
  rw [sccPart_twoCycleLadderGraph hn p] at hle
  exact le_antisymm hle hge

end PropositionNoLow

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section Witnesses

/-- Non-degenerate joint-hypothesis witness for Theorem 3.1 (`thm:upper`) and Claim 4.2
(`clm:cwlow`): on the 5-vertex multigraph `lowerMultigraph 1 3` with partition `lowerPartition`,
the quotient cutwidth is `2`, every class has cutwidth at most `3`, and `G` has cutwidth `6`,
attaining the `1.5x + y` upper bound tightly. -/
theorem witness_upper_bound_tight :
    ((lowerMultigraph 1 3).quotient lowerPartition).cutwidth = 2 ∧
    (∀ C ∈ lowerPartition.parts, ((lowerMultigraph 1 3).induce (C : Set (Fin 5))).cutwidth ≤ 3) ∧
    (lowerMultigraph 1 3).cutwidth = 6 ∧
    ((lowerMultigraph 1 3).cutwidth : ℚ) ≤ (3 / 2 : ℚ) * 2 + 3 := by
  have hq : ((lowerMultigraph 1 3).quotient lowerPartition).cutwidth = 2 :=
    cutwidth_quotient_lowerMultigraph 1 3
  have hy : ∀ C ∈ lowerPartition.parts,
      ((lowerMultigraph 1 3).induce (C : Set (Fin 5))).cutwidth ≤ 3 := by
    intro C hC
    have hcases : C = {0} ∨ C = {4} ∨ C = {1, 2, 3} :=
      mem_lowerPartition_parts_iff.mp hC
    rcases hcases with rfl | rfl | rfl
    · have hempty : (lowerMultigraph 1 3).induce (({0} : Finset (Fin 5)) : Set (Fin 5)) =
          UndirectedMultigraph.empty (Fin 5) := by
        apply UndirectedMultigraph.ext
        rw [empty_edges]
        apply Multiset.eq_zero_of_forall_notMem
        intro e he
        rw [mem_induce_edges_iff] at he
        rcases he with ⟨heG, hall⟩
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a = 0 := by simpa using hall a (Sym2.mem_mk_left a b)
          have hb : b = 0 := by simpa using hall b (Sym2.mem_mk_right a b)
          subst ha; subst hb
          exact (lowerMultigraph 1 3).loopless s(0, 0) heG (Sym2.mk_isDiag_iff.mpr rfl)
      rw [hempty, cutwidth_empty]
      omega
    · have hempty : (lowerMultigraph 1 3).induce (({4} : Finset (Fin 5)) : Set (Fin 5)) =
          UndirectedMultigraph.empty (Fin 5) := by
        apply UndirectedMultigraph.ext
        rw [empty_edges]
        apply Multiset.eq_zero_of_forall_notMem
        intro e he
        rw [mem_induce_edges_iff] at he
        rcases he with ⟨heG, hall⟩
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a = 4 := by simpa using hall a (Sym2.mem_mk_left a b)
          have hb : b = 4 := by simpa using hall b (Sym2.mem_mk_right a b)
          subst ha; subst hb
          exact (lowerMultigraph 1 3).loopless s(4, 4) heG (Sym2.mk_isDiag_iff.mpr rfl)
      rw [hempty, cutwidth_empty]
      omega
    · have hset : (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) = ({1, 2, 3} : Set (Fin 5)) := by
        simp
      rw [hset, cutwidth_induce_mid_lowerMultigraph 1 3]
  refine ⟨hq, hy, ?_, cutwidth_le_of_partition (lowerMultigraph 1 3) lowerPartition hq.le hy⟩
  rw [cutwidth_lowerMultigraph]
  decide

/-- Non-degenerate witness for Proposition 2.1 (`prp:subdiv`): subdividing `2` of the `3` parallel
edges `{0, 1}` of `threeVertexPath 3` preserves cutwidth `3`. -/
theorem witness_multiedge_subdivision :
    ∃ hm : 2 ≤ (threeVertexPath 3).edgeMultiplicity 0 1,
      ((threeVertexPath 3).subdivide 0 1 2 hm).cutwidth = 3 := by
  have hm : 2 ≤ (threeVertexPath 3).edgeMultiplicity 0 1 := by
    rw [← replicate_le_edges_iff_le_edgeMultiplicity, threeVertexPath_edges]
    have h23 : Multiset.replicate 2 s((0 : Fin 3), 1) ≤ Multiset.replicate 3 s(0, 1) :=
      (Multiset.replicate_le_replicate s(0, 1)).mpr (by omega)
    exact le_trans h23 (Multiset.le_add_right _ _)
  exact ⟨hm, by rw [cutwidth_subdivide_eq, cutwidth_threeVertexPath]⟩

/-- Non-degenerate witness for the SCC condensation Corollary (`main.tex:474-478`) and
Proposition 4.3 (`prp:nolow`) at `n = 3`: `G_3` is simple, oriented, acyclic after condensation,
has condensation cutwidth `3`, maximum SCC cutwidth `2`, and cutwidth at most `5`. -/
theorem witness_condensation_corollary :
    (twoCycleLadderGraph (by omega : 3 ≤ 3)).condensation.IsAcyclic ∧
    (twoCycleLadderGraph (by omega : 3 ≤ 3)).condensation.cutwidth = 3 ∧
    (twoCycleLadderGraph (by omega : 3 ≤ 3)).maxSccCutwidth = 2 ∧
    (twoCycleLadderGraph (by omega : 3 ≤ 3)).cutwidth ≤ 5 ∧
    ((twoCycleLadderGraph (by omega : 3 ≤ 3)).cutwidth : ℚ) ≤ (3 / 2 : ℚ) * 3 + 2 := by
  have hcond := cutwidth_condensation_twoCycleLadderGraph (by omega : 3 ≤ 3)
  have hscc := maxSccCutwidth_twoCycleLadderGraph (by omega : 3 ≤ 3)
  refine ⟨DirectedMultigraph.condensation_isAcyclic _, hcond, hscc,
    cutwidth_twoCycleLadderGraph_le_five (by omega : 3 ≤ 3),
    cutwidth_le_of_condensation _ hcond.le
      ((DirectedMultigraph.maxSccCutwidth_le_iff _).mp hscc.le)⟩

end Witnesses

end Papers.arxiv_2504_01574
