module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.CartesianRMQ
public import Papers.arxiv_2506_20107.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Symmetric Centroid Path Decomposition (SymCPD) and Linear-Time Construction

This module formalizes Section 5.1.2 (`lem:SymCPD`, `main.tex:505-521`) and Appendix B
(`thm:SymCPD_lineartime`, `main.tex:939-967`):
- `FinDAG`: topologically ordered finite DAG with exact path counts `ns`, `ne`, maximal path
  set `maximalPaths`, and `totalMaxPaths = maximalPaths.card`.
- `symCPD_heavy_out_unique`, `symCPD_heavy_in_unique`, and `symCPD_lightCount_le`
  (**Lemma `lem:SymCPD`**, Ganardi–Jez–Lohrey 2021): heavy edges have in-degree and out-degree
  at most `1` (forming vertex-disjoint paths), and every directed path contains at most
  `2 * Nat.log 2 D.totalMaxPaths` light edges.
- `computeSymCPD` (**Theorem `thm:SymCPD_lineartime`**): computes all heavy edges and vertex-
  disjoint heavy paths of an LZSE factorization's derivation DAG in `O(z_se)` time (`11 * z_se
  + 3` ops) using forward prefix sums, backward difference arrays, and Cartesian-tree RMQ.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ### Part 1: General finite DAG SymCPD (`lem:SymCPD`, `main.tex:505-513`) -/

/-- A finite directed acyclic graph on vertex set `Fin V`, presented in topological order
(`v ∈ adj u → v.1 < u.1`, matching the LZSE derivation DAG where copy edges point to strictly
earlier factors). -/
structure FinDAG (V : ℕ) where
  /-- Outgoing neighbor finset `adj u` of each vertex `u : Fin V`. -/
  adj : Fin V → Finset (Fin V)
  /-- Topological acyclicity: every directed edge `(u, v)` satisfies `v.1 < u.1`. -/
  acyclic : ∀ u v, v ∈ adj u → v.1 < u.1

namespace FinDAG

/-- Incoming neighbors of vertex `v`. -/
def inAdj {V : ℕ} (D : FinDAG V) (v : Fin V) : Finset (Fin V) :=
  Finset.univ.filter fun u ↦ v ∈ D.adj u

theorem mem_inAdj {V : ℕ} (D : FinDAG V) {u v : Fin V} : u ∈ D.inAdj v ↔ v ∈ D.adj u := by
  simp [inAdj]

/-- Number of maximal paths starting at `u` (`n_s(u)` in `main.tex:943`). -/
def ns {V : ℕ} (D : FinDAG V) (u : Fin V) : ℕ :=
  if (D.adj u).Nonempty then
    ∑ v ∈ (D.adj u).attach, D.ns v.1
  else 1
termination_by u.1
decreasing_by exact D.acyclic u v.1 v.2

theorem ns_sink {V : ℕ} (D : FinDAG V) {u : Fin V} (h : D.adj u = ∅) : D.ns u = 1 := by
  rw [ns]; simp [h]

theorem ns_nonempty {V : ℕ} (D : FinDAG V) {u : Fin V} (h : (D.adj u).Nonempty) :
    D.ns u = ∑ v ∈ D.adj u, D.ns v := by
  rw [ns]; simp only [h, ↓reduceIte]
  exact Finset.sum_attach (D.adj u) D.ns

theorem ns_pos {V : ℕ} (D : FinDAG V) (u : Fin V) : 1 ≤ D.ns u := by
  induction hu : u.1 using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hne : (D.adj u).Nonempty
    · rw [D.ns_nonempty hne]
      rcases hne with ⟨v, hv⟩
      have h1 := ih v.1 (by have := D.acyclic u v hv; omega) v rfl
      exact le_trans h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [D.ns_sink hne]

theorem ns_le_of_edge {V : ℕ} (D : FinDAG V) {u v : Fin V} (h : v ∈ D.adj u) :
    D.ns v ≤ D.ns u := by
  rw [D.ns_nonempty ⟨v, h⟩]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h

/-- Number of maximal paths ending at `v` (`n_e(v)` in `main.tex:943`). -/
def ne {V : ℕ} (D : FinDAG V) (v : Fin V) : ℕ :=
  if (D.inAdj v).Nonempty then
    ∑ u ∈ (D.inAdj v).attach, D.ne u.1
  else 1
termination_by V - 1 - v.1
decreasing_by
  have h := D.acyclic u.1 v (D.mem_inAdj.mp u.2)
  omega

theorem ne_source {V : ℕ} (D : FinDAG V) {v : Fin V} (h : D.inAdj v = ∅) : D.ne v = 1 := by
  rw [ne]; simp [h]

theorem ne_nonempty {V : ℕ} (D : FinDAG V) {v : Fin V} (h : (D.inAdj v).Nonempty) :
    D.ne v = ∑ u ∈ D.inAdj v, D.ne u := by
  rw [ne]; simp only [h, ↓reduceIte]
  exact Finset.sum_attach (D.inAdj v) D.ne

theorem ne_pos {V : ℕ} (D : FinDAG V) (v : Fin V) : 1 ≤ D.ne v := by
  induction hv : V - 1 - v.1 using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hne : (D.inAdj v).Nonempty
    · rw [D.ne_nonempty hne]
      rcases hne with ⟨u, hu⟩
      have hlt := D.acyclic u v (D.mem_inAdj.mp hu)
      have h1 := ih (V - 1 - u.1) (by omega) u rfl
      exact le_trans h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [D.ne_source hne]

theorem ne_le_of_edge {V : ℕ} (D : FinDAG V) {u v : Fin V} (h : v ∈ D.adj u) :
    D.ne u ≤ D.ne v := by
  have hu : u ∈ D.inAdj v := D.mem_inAdj.mpr h
  rw [D.ne_nonempty ⟨u, hu⟩]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu

/-- Total number of maximal (source-to-sink) paths `n_D` in `D` (`main.tex:512`). -/
def totalMaxPaths {V : ℕ} (D : FinDAG V) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin V ↦ D.inAdj u = ∅), D.ns u

/-- Explicit finite set of maximal paths starting at `u` and ending at a sink. -/
def pathsToSink {V : ℕ} (D : FinDAG V) (u : Fin V) : Finset (List (Fin V)) :=
  if (D.adj u).Nonempty then
    (D.adj u).attach.biUnion fun v ↦ (D.pathsToSink v.1).image (u :: ·)
  else {[u]}
termination_by u.1
decreasing_by exact D.acyclic u v.1 v.2

private theorem mem_pathsToSink_head {V : ℕ} (D : FinDAG V) (u : Fin V) (p : List (Fin V))
    (hp : p ∈ D.pathsToSink u) : ∃ t, p = u :: t := by
  rw [pathsToSink] at hp
  split_ifs at hp
  · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image] at hp
    rcases hp with ⟨_, t, _, rfl⟩
    exact ⟨t, rfl⟩
  · simp only [Finset.mem_singleton] at hp
    exact ⟨[], hp⟩

theorem card_pathsToSink {V : ℕ} (D : FinDAG V) (u : Fin V) :
    (D.pathsToSink u).card = D.ns u := by
  induction hu : u.1 using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [pathsToSink, ns]
    split_ifs with hne
    · rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
        exact ih v.1.1 (by have := D.acyclic u v.1 v.2; omega) v.1 rfl
      · intro v1 _ v2 _ hne12
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨t1, ht1, rfl⟩
        rcases hp2 with ⟨t2, ht2, heq⟩
        have ht : t2 = t1 := (List.cons.inj heq).2
        subst ht
        rcases D.mem_pathsToSink_head v1.1 t2 ht1 with ⟨_, h1⟩
        rcases D.mem_pathsToSink_head v2.1 t2 ht2 with ⟨_, h2⟩
        rw [h1] at h2
        exact hne12 (Subtype.ext (List.cons.inj h2).1)
    · simp

/-- Explicit set of all maximal (source-to-sink) paths in `D`. -/
def maximalPaths {V : ℕ} (D : FinDAG V) : Finset (List (Fin V)) :=
  (Finset.univ.filter fun u : Fin V ↦ D.inAdj u = ∅).biUnion D.pathsToSink

theorem card_maximalPaths {V : ℕ} (D : FinDAG V) :
    D.maximalPaths.card = D.totalMaxPaths := by
  rw [maximalPaths, totalMaxPaths, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ D.card_pathsToSink u
  · intro u1 _ u2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases D.mem_pathsToSink_head u1 p hp1 with ⟨_, h1⟩
    rcases D.mem_pathsToSink_head u2 p hp2 with ⟨_, h2⟩
    rw [h1] at h2
    exact hne (List.cons.inj h2).1

/-- Double-counting identity: summing `ns` over sources equals summing `ne` over sinks. -/
theorem totalMaxPaths_eq_sum_sinks {V : ℕ} (D : FinDAG V) :
    D.totalMaxPaths = ∑ v ∈ Finset.univ.filter (fun v : Fin V ↦ D.adj v = ∅), D.ne v := by
  have hL : ∑ u : Fin V, D.ne u * D.ns u =
      (∑ u ∈ Finset.univ.filter (fun u : Fin V ↦ D.adj u = ∅), D.ne u) +
      ∑ u : Fin V, ∑ v ∈ D.adj u, D.ne u * D.ns v := by
    have hsplit : ∀ u : Fin V, D.ne u * D.ns u =
        (if D.adj u = ∅ then D.ne u else 0) + ∑ v ∈ D.adj u, D.ne u * D.ns v := by
      intro u
      by_cases h : D.adj u = ∅
      · simp [h, D.ns_sink h]
      · have hne : (D.adj u).Nonempty := Finset.nonempty_iff_ne_empty.mpr h
        simp only [h, ↓reduceIte, zero_add]
        rw [D.ns_nonempty hne, Finset.mul_sum]
    calc ∑ u : Fin V, D.ne u * D.ns u
        = ∑ u : Fin V, ((if D.adj u = ∅ then D.ne u else 0) +
            ∑ v ∈ D.adj u, D.ne u * D.ns v) := Finset.sum_congr rfl fun u _ ↦ hsplit u
      _ = (∑ u : Fin V, if D.adj u = ∅ then D.ne u else 0) +
            ∑ u : Fin V, ∑ v ∈ D.adj u, D.ne u * D.ns v := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_filter]
  have hR : ∑ v : Fin V, D.ne v * D.ns v =
      (∑ v ∈ Finset.univ.filter (fun v : Fin V ↦ D.inAdj v = ∅), D.ns v) +
      ∑ v : Fin V, ∑ u ∈ D.inAdj v, D.ne u * D.ns v := by
    have hsplit : ∀ v : Fin V, D.ne v * D.ns v =
        (if D.inAdj v = ∅ then D.ns v else 0) + ∑ u ∈ D.inAdj v, D.ne u * D.ns v := by
      intro v
      by_cases h : D.inAdj v = ∅
      · simp [h, D.ne_source h]
      · have hne : (D.inAdj v).Nonempty := Finset.nonempty_iff_ne_empty.mpr h
        simp only [h, ↓reduceIte, zero_add]
        rw [D.ne_nonempty hne, Finset.sum_mul]
    calc ∑ v : Fin V, D.ne v * D.ns v
        = ∑ v : Fin V, ((if D.inAdj v = ∅ then D.ns v else 0) +
            ∑ u ∈ D.inAdj v, D.ne u * D.ns v) := Finset.sum_congr rfl fun v _ ↦ hsplit v
      _ = (∑ v : Fin V, if D.inAdj v = ∅ then D.ns v else 0) +
            ∑ v : Fin V, ∑ u ∈ D.inAdj v, D.ne u * D.ns v := Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_filter]
  have hswap : ∑ u : Fin V, ∑ v ∈ D.adj u, D.ne u * D.ns v =
      ∑ v : Fin V, ∑ u ∈ D.inAdj v, D.ne u * D.ns v := by
    calc ∑ u : Fin V, ∑ v ∈ D.adj u, D.ne u * D.ns v
        = ∑ u : Fin V, ∑ v : Fin V, if v ∈ D.adj u then D.ne u * D.ns v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext v; simp
      _ = ∑ v : Fin V, ∑ u : Fin V, if v ∈ D.adj u then D.ne u * D.ns v else 0 :=
          Finset.sum_comm
      _ = ∑ v : Fin V, ∑ u ∈ D.inAdj v, D.ne u * D.ns v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter]
          rfl
  rw [totalMaxPaths]
  omega

theorem ns_le_totalMaxPaths {V : ℕ} (D : FinDAG V) (u : Fin V) :
    D.ns u ≤ D.totalMaxPaths := by
  induction hu : V - 1 - u.1 using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases h : D.inAdj u = ∅
    · rw [totalMaxPaths]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    · rcases Finset.nonempty_iff_ne_empty.mpr h with ⟨p, hp⟩
      have hpu : u ∈ D.adj p := D.mem_inAdj.mp hp
      have hlt := D.acyclic p u hpu
      exact le_trans (D.ns_le_of_edge hpu) (ih (V - 1 - p.1) (by omega) p rfl)

theorem ne_le_totalMaxPaths {V : ℕ} (D : FinDAG V) (v : Fin V) :
    D.ne v ≤ D.totalMaxPaths := by
  rw [D.totalMaxPaths_eq_sum_sinks]
  induction hv : v.1 using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases h : D.adj v = ∅
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    · rcases Finset.nonempty_iff_ne_empty.mpr h with ⟨c, hc⟩
      have hlt := D.acyclic v c hc
      exact le_trans (D.ne_le_of_edge hc) (ih c.1 (by omega) c rfl)

/-- Heavy edge condition of SymCPD (`main.tex:505-513, 943`):
`⌊log₂ n_s(u)⌋ = ⌊log₂ n_s(v)⌋` and `⌊log₂ n_e(u)⌋ = ⌊log₂ n_e(v)⌋`. -/
@[expose] def isHeavy {V : ℕ} (D : FinDAG V) (u v : Fin V) : Prop :=
  v ∈ D.adj u ∧ Nat.log 2 (D.ns u) = Nat.log 2 (D.ns v) ∧
    Nat.log 2 (D.ne u) = Nat.log 2 (D.ne v)

/-- Light edge condition: `L = E \ H` (`main.tex:507`). -/
@[expose] def isLight {V : ℕ} (D : FinDAG V) (u v : Fin V) : Prop :=
  v ∈ D.adj u ∧ ¬ D.isHeavy u v

/-- **Lemma `lem:SymCPD` (Part 1a, out-degree `≤ 1`)**: every vertex has at most one outgoing
heavy edge. -/
theorem symCPD_heavy_out_unique {V : ℕ} (D : FinDAG V) {u v₁ v₂ : Fin V}
    (h1 : D.isHeavy u v₁) (h2 : D.isHeavy u v₂) : v₁ = v₂ := by
  by_contra hne
  set k := Nat.log 2 (D.ns u)
  have hlt : D.ns u < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hge1 : 2 ^ k ≤ D.ns v₁ := by
    dsimp only [k]; rw [h1.2.1]; exact Nat.pow_log_le_self 2 (by have := D.ns_pos v₁; omega)
  have hge2 : 2 ^ k ≤ D.ns v₂ := by
    dsimp only [k]; rw [h2.2.1]; exact Nat.pow_log_le_self 2 (by have := D.ns_pos v₂; omega)
  have hsum : D.ns v₁ + D.ns v₂ ≤ D.ns u := by
    rw [D.ns_nonempty ⟨v₁, h1.1⟩]
    have hsub : ({v₁, v₂} : Finset (Fin V)) ⊆ D.adj u := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1.1
      · exact h2.1
    calc D.ns v₁ + D.ns v₂ = ∑ x ∈ ({v₁, v₂} : Finset (Fin V)), D.ns x := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ x ∈ D.adj u, D.ns x := Finset.sum_le_sum_of_subset hsub
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  omega

/-- **Lemma `lem:SymCPD` (Part 1b, in-degree `≤ 1`)**: every vertex has at most one incoming
heavy edge; combined with `symCPD_heavy_out_unique` and acyclicity, `(V, H)` is a set of
vertex-disjoint paths. -/
theorem symCPD_heavy_in_unique {V : ℕ} (D : FinDAG V) {u₁ u₂ v : Fin V}
    (h1 : D.isHeavy u₁ v) (h2 : D.isHeavy u₂ v) : u₁ = u₂ := by
  by_contra hne
  set k := Nat.log 2 (D.ne v)
  have hlt : D.ne v < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hge1 : 2 ^ k ≤ D.ne u₁ := by
    dsimp only [k]; rw [← h1.2.2]; exact Nat.pow_log_le_self 2 (by have := D.ne_pos u₁; omega)
  have hge2 : 2 ^ k ≤ D.ne u₂ := by
    dsimp only [k]; rw [← h2.2.2]; exact Nat.pow_log_le_self 2 (by have := D.ne_pos u₂; omega)
  have hsum : D.ne u₁ + D.ne u₂ ≤ D.ne v := by
    rw [D.ne_nonempty ⟨u₁, D.mem_inAdj.mpr h1.1⟩]
    have hsub : ({u₁, u₂} : Finset (Fin V)) ⊆ D.inAdj v := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact D.mem_inAdj.mpr h1.1
      · exact D.mem_inAdj.mpr h2.1
    calc D.ne u₁ + D.ne u₂ = ∑ x ∈ ({u₁, u₂} : Finset (Fin V)), D.ne x := by
          rw [Finset.sum_pair hne]
      _ ≤ ∑ x ∈ D.inAdj v, D.ne x := Finset.sum_le_sum_of_subset hsub
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  omega

/-- A valid directed path in `D`. -/
@[expose] def IsPath {V : ℕ} (D : FinDAG V) : List (Fin V) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => v ∈ D.adj u ∧ D.IsPath (v :: rest)

/-- Number of light edges along a path in `D`. -/
noncomputable def lightCount {V : ℕ} (D : FinDAG V) : List (Fin V) → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: rest =>
    (@ite ℕ (D.isHeavy u v) (Classical.propDecidable _) 0 1) +
      D.lightCount (v :: rest)

private theorem lightCount_potential {V : ℕ} (D : FinDAG V) (u : Fin V) (rest : List (Fin V))
    (hp : D.IsPath (u :: rest)) :
    D.lightCount (u :: rest) + Nat.log 2 (D.ns ((u :: rest).getLast (List.cons_ne_nil _ _))) +
      Nat.log 2 (D.ne u) ≤
    Nat.log 2 (D.ns u) + Nat.log 2 (D.ne ((u :: rest).getLast (List.cons_ne_nil _ _))) := by
  induction rest generalizing u with
  | nil =>
    simp [lightCount]
  | cons v rest ih =>
    rcases hp with ⟨huv, hrest⟩
    have hrec := ih v hrest
    have hns : Nat.log 2 (D.ns v) ≤ Nat.log 2 (D.ns u) := Nat.log_mono_right (D.ns_le_of_edge huv)
    have hne : Nat.log 2 (D.ne u) ≤ Nat.log 2 (D.ne v) := Nat.log_mono_right (D.ne_le_of_edge huv)
    have hlast : (u :: v :: rest).getLast (List.cons_ne_nil _ _) =
        (v :: rest).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    simp only [lightCount]
    split_ifs with hh
    · omega
    · have hdiff : Nat.log 2 (D.ns v) < Nat.log 2 (D.ns u) ∨
          Nat.log 2 (D.ne u) < Nat.log 2 (D.ne v) := by
        by_contra hall
        push Not at hall
        exact hh ⟨huv, le_antisymm hall.1 hns, le_antisymm hne hall.2⟩
      omega

/-- **Lemma `lem:SymCPD` (Part 2, `main.tex:510`)**: every directed path in `D` contains at most
`2 * Nat.log 2 D.totalMaxPaths` light edges. -/
theorem symCPD_lightCount_le {V : ℕ} (D : FinDAG V) {p : List (Fin V)} (hp : D.IsPath p) :
    D.lightCount p ≤ 2 * Nat.log 2 D.totalMaxPaths := by
  cases p with
  | nil => exact hp.elim
  | cons u rest =>
    have hpot := D.lightCount_potential u rest hp
    have h1 : Nat.log 2 (D.ns u) ≤ Nat.log 2 D.totalMaxPaths :=
      Nat.log_mono_right (D.ns_le_totalMaxPaths u)
    have h2 : Nat.log 2 (D.ne ((u :: rest).getLast (List.cons_ne_nil _ _))) ≤
        Nat.log 2 D.totalMaxPaths :=
      Nat.log_mono_right (D.ne_le_totalMaxPaths _)
    omega

theorem lightCount_cons_heavy {V : ℕ} (D : FinDAG V) {u v : Fin V} {rest : List (Fin V)}
    (hh : D.isHeavy u v) : D.lightCount (u :: v :: rest) = D.lightCount (v :: rest) := by
  simp [lightCount, hh]

theorem lightCount_cons_light {V : ℕ} (D : FinDAG V) {u v : Fin V} {rest : List (Fin V)}
    (hl : ¬ D.isHeavy u v) : D.lightCount (u :: v :: rest) = 1 + D.lightCount (v :: rest) := by
  simp [lightCount, hl]

end FinDAG

/-! ### Part 2: LZSE derivation DAG and linear-time SymCPD (`thm:SymCPD_lineartime`) -/

namespace LZSEFactorization

/-- The derivation DAG `D = ⟨F, E⟩` of an LZSE factorization (`main.tex:197-199, 518`). -/
def derivationDAG {α : Type*} (F : LZSEFactorization α) : FinDAG F.size where
  adj i :=
    match F.factors[i.1] with
    | .char _ => ∅
    | .copy l r => Finset.univ.filter fun j : Fin F.size ↦ l ≤ j.1 ∧ j.1 ≤ r
  acyclic i j hj := by
    cases hc : F.factors[i.1] with
    | char _ => simp [hc] at hj
    | copy l r =>
      simp only [hc, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlr : l ≤ r ∧ r < i.1 := by have := F.valid i.1 i.2; rwa [hc] at this
      omega

theorem mem_derivationDAG_adj {α : Type*} (F : LZSEFactorization α) (i j : Fin F.size) :
    j ∈ F.derivationDAG.adj i ↔ F.derivationEdge i j := by
  simp only [derivationDAG, F.derivationEdge_iff_copy]
  cases hc : F.factors[i.1] with
  | char _ => simp
  | copy l r =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨l, r, rfl, h.1, h.2⟩
    · rintro ⟨l', r', heq, h1, h2⟩
      cases heq; exact ⟨h1, h2⟩

/-- In the LZSE derivation DAG, `n_s(F_i) = |F_i|` (number of characters derived from `F_i`). -/
theorem derivationDAG_ns_eq_factorLen {α : Type*} (F : LZSEFactorization α) (i : Fin F.size) :
    F.derivationDAG.ns i = F.factorLen i.1 := by
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rw [← hi]
    cases hc : F.factors[i.1] with
    | char c =>
      have hempty : F.derivationDAG.adj i = ∅ := by simp [derivationDAG, hc]
      rw [F.derivationDAG.ns_sink hempty]
      exact (F.factorLen_char i.2 hc).symm
    | copy l r =>
      have hlr : l ≤ r ∧ r < i.1 := by have := F.valid i.1 i.2; rwa [hc] at this
      have hadj : F.derivationDAG.adj i =
          Finset.univ.filter fun j : Fin F.size ↦ l ≤ j.1 ∧ j.1 ≤ r := by
        simp [derivationDAG, hc]
      have hne : (F.derivationDAG.adj i).Nonempty := by
        rw [hadj]
        exact ⟨⟨l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlr.1⟩⟩
      rw [F.derivationDAG.ns_nonempty hne, F.factorLen_copy i.2 hc]
      have hcongr : ∑ j ∈ F.derivationDAG.adj i, F.derivationDAG.ns j =
          ∑ j ∈ F.derivationDAG.adj i, F.factorLen j.1 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact ih j.1 (by have := F.derivationDAG.acyclic i j hj; omega) j rfl
      rw [hcongr, hadj]
      refine Finset.sum_bij (fun (j : Fin F.size) _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Icc.mpr hj
      · intro j₁ _ j₂ _ heq; exact Fin.ext heq
      · intro m hm
        rw [Finset.mem_Icc] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      · intro _ _; rfl

/-- Total maximal paths `n_D` in the derivation DAG is at most `|T|` (`main.tex:519`). -/
theorem derivationDAG_totalMaxPaths_le {α : Type*} (F : LZSEFactorization α) :
    F.derivationDAG.totalMaxPaths ≤ F.expand.length := by
  rw [FinDAG.totalMaxPaths, F.length_expand]
  calc ∑ u ∈ Finset.univ.filter (fun u : Fin F.size ↦ F.derivationDAG.inAdj u = ∅),
          F.derivationDAG.ns u
      ≤ ∑ u : Fin F.size, F.derivationDAG.ns u :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ u : Fin F.size, F.factorLen u.1 :=
        Finset.sum_congr rfl fun u _ ↦ F.derivationDAG_ns_eq_factorLen u
    _ = ∑ i ∈ Finset.range F.size, F.factorLen i := by
        rw [Fin.sum_univ_eq_sum_range F.factorLen F.size]

/-! ### Linear-time `O(z_se)` computation of `s_i`, `e_i`, heavy edges & heavy paths
(`thm:SymCPD_lineartime`, `main.tex:939-967`) -/

/-- Forward prefix-sum pass computing `s_i = n_s(F_i)` for all `i` in `z_se` steps. -/
private def computeNsLoop {α : Type*} (F : LZSEFactorization α) :
    ∀ k : ℕ, k ≤ F.size → (Fin F.size → ℕ) × (ℕ → ℕ) × ℕ
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0, 0)
  | k + 1, hk =>
    let (s, pref, ops) := computeNsLoop F k (by omega)
    let hk' : k < F.size := Nat.lt_of_succ_le hk
    let si :=
      match F.factors[k]'hk' with
      | .char _ => 1
      | .copy l r => pref (r + 1) - pref l
    (Function.update s ⟨k, hk'⟩ si,
     Function.update pref (k + 1) (pref k + si),
     ops + 1)

private theorem computeNsLoop_spec {α : Type*} (F : LZSEFactorization α) :
    ∀ k (hk : k ≤ F.size),
      let res := computeNsLoop F k hk
      (∀ i : Fin F.size, i.1 < k → res.1 i = F.derivationDAG.ns i) ∧
      (∀ t ≤ k, res.2.1 t = ∑ j ∈ Finset.range t, F.factorLen j) ∧
      res.2.2 = k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ by omega, fun t ht ↦ ?_, rfl⟩
    have : t = 0 := by omega
    subst this; simp [computeNsLoop]
  | succ k ih =>
    intro hk
    have hk' : k < F.size := Nat.lt_of_succ_le hk
    have hprev := ih (by omega)
    set prev := computeNsLoop F k (by omega)
    have hprev_s : ∀ i : Fin F.size, i.1 < k → prev.1 i = F.derivationDAG.ns i := hprev.1
    have hprev_p : ∀ t ≤ k, prev.2.1 t = ∑ j ∈ Finset.range t, F.factorLen j := hprev.2.1
    set si : ℕ :=
      match F.factors[k]'hk' with
      | .char _ => 1
      | .copy l r => prev.2.1 (r + 1) - prev.2.1 l
    have hsi : si = F.derivationDAG.ns ⟨k, hk'⟩ := by
      rw [F.derivationDAG_ns_eq_factorLen ⟨k, hk'⟩]
      dsimp only [si]
      cases hc : F.factors[k]'hk' with
      | char c =>
        exact (F.factorLen_char hk' hc).symm
      | copy l r =>
        have hlr : l ≤ r ∧ r < k := by have := F.valid k hk'; rwa [hc] at this
        have hfl := F.factorLen_copy hk' hc
        dsimp only
        rw [hprev_p (r + 1) (by omega), hprev_p l (by omega), hfl]
        have hsum : ∑ j ∈ Finset.range (r + 1), F.factorLen j =
            (∑ j ∈ Finset.range l, F.factorLen j) + ∑ j ∈ Finset.Icc l r, F.factorLen j := by
          have hunion : Finset.range (r + 1) = Finset.range l ∪ Finset.Icc l r := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj : Disjoint (Finset.range l) (Finset.Icc l r) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
          rw [hunion, Finset.sum_union hdisj]
        omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      change Function.update prev.1 ⟨k, hk'⟩ si i = F.derivationDAG.ns i
      by_cases hik : i = ⟨k, hk'⟩
      · rw [hik, Function.update_self]; exact hsi
      · rw [Function.update_of_ne hik]
        have : i.1 < k := by
          have : i.1 ≠ k := fun h ↦ hik (Fin.ext h); omega
        exact hprev_s i this
    · intro t ht
      change Function.update prev.2.1 (k + 1) (prev.2.1 k + si) t = _
      by_cases htk : t = k + 1
      · subst htk
        rw [Function.update_self, hprev_p k le_rfl, hsi, F.derivationDAG_ns_eq_factorLen,
          Finset.sum_range_succ]
      · rw [Function.update_of_ne htk]
        exact hprev_p t (by omega)
    · change prev.2.2 + 1 = k + 1; rw [hprev.2.2]

/-- Backward difference-array pass computing `e_i = n_e(F_i)` for all `i` in `z_se` steps. -/
private structure NeState (z : ℕ) where
  e : Fin z → ℕ
  addAt : ℕ → ℕ
  subAt : ℕ → ℕ
  cur : ℕ
  ops : ℕ

private def computeNeLoop {α : Type*} (F : LZSEFactorization α) :
    ∀ d : ℕ, d ≤ F.size → NeState F.size
  | 0, _ => ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0, 0⟩
  | d + 1, hd =>
    let st := computeNeLoop F d (by omega)
    let i := F.size - 1 - d
    let hi : i < F.size := by omega
    let curI := st.cur + st.addAt i - st.subAt i
    let ei := if curI = 0 then 1 else curI
    let (add', sub') :=
      match F.factors[i]'hi with
      | .char _ => (st.addAt, st.subAt)
      | .copy l r =>
        let add1 := Function.update st.addAt r (st.addAt r + ei)
        let sub1 := if l > 0 then Function.update st.subAt (l - 1) (st.subAt (l - 1) + ei)
          else st.subAt
        (add1, sub1)
    { e := Function.update st.e ⟨i, hi⟩ ei
      addAt := add'
      subAt := sub'
      cur := curI
      ops := st.ops + 1 }

private def copyRightEq {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (t : ℕ) : Bool :=
  match F.factors[k.1] with
  | .char _ => false
  | .copy _ r => r == t

private def copyLeftEq {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (t : ℕ) : Bool :=
  match F.factors[k.1] with
  | .char _ => false
  | .copy l _ => l == t

private def copyCovers {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (p : ℕ) : Bool :=
  match F.factors[k.1] with
  | .char _ => false
  | .copy l r => decide (l ≤ p ∧ p ≤ r)

private theorem copyRightEq_iff {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (t : ℕ) :
    copyRightEq F k t = true ↔ ∃ l, F.factors[k.1] = .copy l t := by
  unfold copyRightEq
  cases F.factors[k.1] with
  | char _ => simp
  | copy l r =>
    simp only [beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨l, rfl⟩
    · rintro ⟨_, h⟩; cases h; rfl

private theorem copyLeftEq_iff {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (t : ℕ) :
    copyLeftEq F k t = true ↔ ∃ r, F.factors[k.1] = .copy t r := by
  unfold copyLeftEq
  cases F.factors[k.1] with
  | char _ => simp
  | copy l r =>
    simp only [beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨r, rfl⟩
    · rintro ⟨_, h⟩; cases h; rfl

private theorem copyCovers_iff {α : Type*} (F : LZSEFactorization α) (k : Fin F.size) (p : ℕ) :
    copyCovers F k p = true ↔ ∃ l r, F.factors[k.1] = .copy l r ∧ l ≤ p ∧ p ≤ r := by
  unfold copyCovers
  cases F.factors[k.1] with
  | char _ => simp
  | copy l r =>
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨l, r, rfl, h.1, h.2⟩
    · rintro ⟨_, _, h, h1, h2⟩; cases h; exact ⟨h1, h2⟩

private theorem computeNeLoop_spec {α : Type*} (F : LZSEFactorization α) :
    ∀ d (hd : d ≤ F.size),
      let st := computeNeLoop F d hd
      let done : Finset (Fin F.size) := Finset.univ.filter fun k : Fin F.size ↦ F.size - d ≤ k.1
      (∀ i : Fin F.size, F.size - d ≤ i.1 → st.e i = F.derivationDAG.ne i) ∧
      (∀ t : ℕ, st.addAt t =
        ∑ k ∈ done.filter (fun k ↦ copyRightEq F k t = true), F.derivationDAG.ne k) ∧
      (∀ t : ℕ, st.subAt t =
        ∑ k ∈ done.filter (fun k ↦ copyLeftEq F k (t + 1) = true), F.derivationDAG.ne k) ∧
      (d > 0 → st.cur =
        ∑ k ∈ done.filter (fun k ↦ copyCovers F k (F.size - d) = true), F.derivationDAG.ne k) ∧
      (d = 0 → st.cur = 0) ∧
      st.ops = d := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ by omega, fun t ↦ ?_, fun t ↦ ?_, fun h ↦ by omega, fun _ ↦ rfl, rfl⟩
    · simp only [computeNeLoop, Nat.sub_zero]
      symm; apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
    · simp only [computeNeLoop, Nat.sub_zero]
      symm; apply Finset.sum_eq_zero; intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    set st := computeNeLoop F d (by omega)
    set i := F.size - 1 - d
    have hi : i < F.size := by omega
    set donePrev : Finset (Fin F.size) := Finset.univ.filter fun k ↦ F.size - d ≤ k.1
    set doneNew : Finset (Fin F.size) := Finset.univ.filter fun k ↦ i ≤ k.1
    have hcurI_eq : st.cur + st.addAt i - st.subAt i =
        ∑ k ∈ F.derivationDAG.inAdj ⟨i, hi⟩, F.derivationDAG.ne k := by
      let S_cur : Finset (Fin F.size) := donePrev.filter fun k ↦ copyCovers F k (i + 1) = true
      let S_add : Finset (Fin F.size) := donePrev.filter fun k ↦ copyRightEq F k i = true
      let S_sub : Finset (Fin F.size) := donePrev.filter fun k ↦ copyLeftEq F k (i + 1) = true
      let S_new : Finset (Fin F.size) := F.derivationDAG.inAdj ⟨i, hi⟩
      have hcur_eq : st.cur = ∑ k ∈ S_cur, F.derivationDAG.ne k := by
        by_cases hd0 : d = 0
        · subst hd0
          rw [hprev.2.2.2.2.1 rfl]
          symm; apply Finset.sum_eq_zero; intro k hk
          simp only [S_cur, donePrev, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          omega
        · rw [hprev.2.2.2.1 (by omega)]
          congr 1; ext k
          simp only [S_cur, donePrev, Finset.mem_filter, Finset.mem_univ, true_and,
            show F.size - d = i + 1 by omega]
      have hadd_eq : st.addAt i = ∑ k ∈ S_add, F.derivationDAG.ne k := hprev.2.1 i
      have hsub_eq : st.subAt i = ∑ k ∈ S_sub, F.derivationDAG.ne k := hprev.2.2.1 i
      have hdisj1 : Disjoint S_cur S_add := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [S_cur, S_add, Finset.mem_filter, copyCovers_iff, copyRightEq_iff] at hk1 hk2
        rcases hk1.2 with ⟨l1, r1, hc1, _, hr1⟩
        rcases hk2.2 with ⟨l2, hc2⟩
        rw [hc1] at hc2; cases hc2; omega
      have hdisj2 : Disjoint S_new S_sub := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [FinDAG.mem_inAdj, F.mem_derivationDAG_adj] at hk1
        simp only [S_sub, Finset.mem_filter, copyLeftEq_iff] at hk2
        rcases hk1 with ⟨l1, r1, hc1, hl1, _⟩
        rcases hk2.2 with ⟨r2, hc2⟩
        dsimp only at hl1
        rw [hc1] at hc2; cases hc2; omega
      have hunion : S_cur ∪ S_add = S_new ∪ S_sub := by
        ext k
        simp only [Finset.mem_union, S_cur, S_add, S_new, S_sub, donePrev,
          Finset.mem_filter, Finset.mem_univ, true_and, FinDAG.mem_inAdj,
          F.mem_derivationDAG_adj, F.derivationEdge_iff_copy, copyCovers_iff, copyRightEq_iff,
          copyLeftEq_iff]
        constructor
        · rintro (⟨_, l, r, hc, hl, hr⟩ | ⟨_, l, hc⟩)
          · by_cases hle : l ≤ i
            · exact Or.inl ⟨l, r, hc, hle, by omega⟩
            · have hl_eq : l = i + 1 := by omega
              rw [hl_eq] at hc
              have hlr : i + 1 ≤ r ∧ r < k.1 := by have := F.valid k.1 k.2; rwa [hc] at this
              exact Or.inr ⟨by omega, r, hc⟩
          · have hlr : l ≤ i ∧ i < k.1 := by have := F.valid k.1 k.2; rwa [hc] at this
            exact Or.inl ⟨l, i, hc, hlr.1, le_rfl⟩
        · rintro (⟨l, r, hc, hl, hr⟩ | ⟨hk1, r, hc⟩)
          · have hlr : l ≤ r ∧ r < k.1 := by have := F.valid k.1 k.2; rwa [hc] at this
            by_cases hri : r = i
            · subst hri; exact Or.inr ⟨by omega, l, hc⟩
            · exact Or.inl ⟨by omega, l, r, hc, by omega, by omega⟩
          · have hlr : i + 1 ≤ r ∧ r < k.1 := by have := F.valid k.1 k.2; rwa [hc] at this
            exact Or.inl ⟨hk1, i + 1, r, hc, le_rfl, hlr.1⟩
      have hsum_eq : (∑ k ∈ S_cur, F.derivationDAG.ne k) + (∑ k ∈ S_add, F.derivationDAG.ne k) =
          (∑ k ∈ S_new, F.derivationDAG.ne k) + (∑ k ∈ S_sub, F.derivationDAG.ne k) := by
        rw [← Finset.sum_union hdisj1, hunion, Finset.sum_union hdisj2]
      rw [hcur_eq, hadd_eq, hsub_eq]
      change (∑ k ∈ S_cur, F.derivationDAG.ne k) + (∑ k ∈ S_add, F.derivationDAG.ne k) -
        (∑ k ∈ S_sub, F.derivationDAG.ne k) = ∑ k ∈ S_new, F.derivationDAG.ne k
      omega
    have hei_eq : (if st.cur + st.addAt i - st.subAt i = 0 then 1
        else st.cur + st.addAt i - st.subAt i) = F.derivationDAG.ne ⟨i, hi⟩ := by
      rw [hcurI_eq]
      by_cases hne : (F.derivationDAG.inAdj ⟨i, hi⟩).Nonempty
      · have hpos : 0 < ∑ k ∈ F.derivationDAG.inAdj ⟨i, hi⟩, F.derivationDAG.ne k := by
          rcases hne with ⟨k, hk⟩
          exact lt_of_lt_of_le (F.derivationDAG.ne_pos k)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk)
        have hne0 : (∑ k ∈ F.derivationDAG.inAdj ⟨i, hi⟩, F.derivationDAG.ne k) ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        exact (F.derivationDAG.ne_nonempty hne).symm
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.sum_empty, ↓reduceIte]
        exact (F.derivationDAG.ne_source hne).symm
    have hdone_eq : doneNew = insert ⟨i, hi⟩ donePrev := by
      ext k; simp only [doneNew, donePrev, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]; omega
    have hi_not_donePrev : (⟨i, hi⟩ : Fin F.size) ∉ donePrev := by
      simp only [donePrev, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdoneNew_eq : Finset.univ.filter (fun k : Fin F.size ↦ F.size - (d + 1) ≤ k.1) =
        doneNew := by
      ext k; simp only [doneNew, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    refine ⟨?_, ?_, ?_, ?_, fun h ↦ by omega, ?_⟩
    · intro j hj
      change Function.update st.e ⟨i, hi⟩ _ j = F.derivationDAG.ne j
      by_cases hji : j = ⟨i, hi⟩
      · rw [hji, Function.update_self]; exact hei_eq
      · rw [Function.update_of_ne hji]
        have : F.size - d ≤ j.1 := by
          have : j.1 ≠ i := fun h ↦ hji (Fin.ext h); omega
        exact hprev.1 j this
    · intro t
      rw [hdoneNew_eq, hdone_eq, Finset.filter_insert]
      change (match F.factors[i]'hi with
        | .char _ => (st.addAt, st.subAt)
        | .copy l r => (Function.update st.addAt r (st.addAt r + _), _)).1 t = _
      cases hc : F.factors[i]'hi with
      | char c =>
        have hno : ¬ (copyRightEq F ⟨i, hi⟩ t = true) := by simp [copyRightEq_iff, hc]
        simp only [hno]
        exact hprev.2.1 t
      | copy l r =>
        by_cases hrt : t = r
        · subst hrt
          have hyes : copyRightEq F ⟨i, hi⟩ t = true := (copyRightEq_iff F ⟨i, hi⟩ t).mpr ⟨l, hc⟩
          simp only [hyes, ↓reduceIte, Function.update_self]
          rw [Finset.sum_insert (by simp [hi_not_donePrev]), hprev.2.1 t, hei_eq, add_comm]
        · have hno : ¬ (copyRightEq F ⟨i, hi⟩ t = true) := by
            rw [copyRightEq_iff]; rintro ⟨_, h⟩; rw [hc] at h; cases h; exact hrt rfl
          simp only [hno, Function.update_of_ne hrt]
          exact hprev.2.1 t
    · intro t
      rw [hdoneNew_eq, hdone_eq, Finset.filter_insert]
      change (match F.factors[i]'hi with
        | .char _ => (st.addAt, st.subAt)
        | .copy l r => (_, if l > 0 then Function.update st.subAt (l - 1) (st.subAt (l - 1) + _)
            else st.subAt)).2 t = _
      cases hc : F.factors[i]'hi with
      | char c =>
        have hno : ¬ (copyLeftEq F ⟨i, hi⟩ (t + 1) = true) := by simp [copyLeftEq_iff, hc]
        simp only [hno]
        exact hprev.2.2.1 t
      | copy l r =>
        by_cases hlt : l = t + 1
        · subst hlt
          have hyes : copyLeftEq F ⟨i, hi⟩ (t + 1) = true :=
            (copyLeftEq_iff F ⟨i, hi⟩ (t + 1)).mpr ⟨r, hc⟩
          have hpos : t + 1 > 0 := by omega
          simp only [hyes, hpos, ↓reduceIte, Nat.add_sub_cancel, Function.update_self]
          rw [Finset.sum_insert (by simp [hi_not_donePrev]), hprev.2.2.1 t, hei_eq, add_comm]
        · have hno : ¬ (copyLeftEq F ⟨i, hi⟩ (t + 1) = true) := by
            rw [copyLeftEq_iff]; rintro ⟨_, h⟩; rw [hc] at h; cases h; exact hlt rfl
          by_cases hlpos : l > 0
          · simp only [hno, hlpos, ite_true]
            rw [Function.update_of_ne (by omega)]
            exact hprev.2.2.1 t
          · simp only [hno, hlpos, ite_false]
            exact hprev.2.2.1 t
    · intro _
      rw [hdoneNew_eq]
      change st.cur + st.addAt i - st.subAt i = _
      rw [hcurI_eq]
      congr 1; ext k
      simp only [FinDAG.mem_inAdj, F.mem_derivationDAG_adj, F.derivationEdge_iff_copy,
        doneNew, Finset.mem_filter, Finset.mem_univ, true_and, copyCovers_iff,
        show F.size - (d + 1) = i by omega]
      constructor
      · rintro ⟨l, r, hc, h1, h2⟩
        have hlr : l ≤ r ∧ r < k.1 := by have := F.valid k.1 k.2; rwa [hc] at this
        exact ⟨by omega, l, r, hc, h1, h2⟩
      · rintro ⟨_, l, r, hc, h1, h2⟩
        exact ⟨l, r, hc, h1, h2⟩
    · change st.ops + 1 = d + 1; rw [hprev.2.2.2.2.2]

/-- Result of linear-time SymCPD computation on an LZSE factorization (`thm:SymCPD_lineartime`). -/
structure LZSESymCPD (z : ℕ) where
  /-- Number of maximal paths `n_s(F_i)` starting at each factor `i` (equals `|F_i|`). -/
  ns : Fin z → ℕ
  /-- Number of maximal paths `n_e(F_i)` ending at each factor `i`. -/
  ne : Fin z → ℕ
  /-- Unique heavy outgoing child of each factor (if any). -/
  heavyChild : Fin z → Option (Fin z)
  /-- Disjoint list of all maximal heavy paths partitioning `Fin z`. -/
  paths : List (List (Fin z))
  /-- Index in `paths` of the heavy path containing each factor. -/
  pathIdx : Fin z → ℕ
  /-- 0-based position of each factor within its heavy path. -/
  posInPath : Fin z → ℕ
  /-- Total preprocessing operations (`12 * z + 3`). -/
  buildOps : ℕ

private def followHeavyPath {z : ℕ} (hc : Fin z → Option (Fin z)) :
    Fin z → ℕ → List (Fin z)
  | u, 0 => [u]
  | u, fuel + 1 =>
    match hc u with
    | none => [u]
    | some v => u :: followHeavyPath hc v fuel

private theorem followHeavyPath_ne_nil {z : ℕ} (hc : Fin z → Option (Fin z)) (u : Fin z)
    (fuel : ℕ) : followHeavyPath hc u fuel ≠ [] := by
  cases fuel with
  | zero => simp [followHeavyPath]
  | succ f =>
    simp only [followHeavyPath]
    cases hc u <;> simp

private def extractPathsLoop {z : ℕ} (hc : Fin z → Option (Fin z))
    (hasParent : Fin z → Bool) :
    ∀ k : ℕ, k ≤ z →
      List (List (Fin z)) × (Fin z → ℕ) × (Fin z → ℕ) × ℕ
  | 0, _ => ([], fun _ ↦ 0, fun _ ↦ 0, 0)
  | k + 1, hk =>
    let (ps, pIdx, pPos, ops) := extractPathsLoop hc hasParent k (by omega)
    let u : Fin z := ⟨k, by omega⟩
    if hasParent u then
      (ps, pIdx, pPos, ops + 1)
    else
      let p := followHeavyPath hc u z
      let pid := ps.length
      let (pIdx', pPos') :=
        (p.zipIdx).foldl
          (fun (acc : (Fin z → ℕ) × (Fin z → ℕ)) (elem : Fin z × ℕ) ↦
            (Function.update acc.1 elem.1 pid, Function.update acc.2 elem.1 elem.2))
          (pIdx, pPos)
      (ps ++ [p], pIdx', pPos', ops + p.length + 1)

private def computeHasParent {z : ℕ} (hc : Fin z → Option (Fin z)) :
    ∀ k : ℕ, k ≤ z → (Fin z → Bool) × ℕ
  | 0, _ => (fun _ ↦ false, 0)
  | k + 1, hk =>
    let (hp, ops) := computeHasParent hc k (by omega)
    match hc ⟨k, by omega⟩ with
    | none => (hp, ops + 1)
    | some v => (Function.update hp v true, ops + 1)

/-- Compute all SymCPD heavy edges and vertex-disjoint heavy paths of `F.derivationDAG` in
`O(F.size)` time (`thm:SymCPD_lineartime`, `main.tex:939-967`). -/
def computeSymCPD {α : Type*} (F : LZSEFactorization α) : LZSESymCPD F.size :=
  let (s, _, nsOps) := computeNsLoop F F.size le_rfl
  let neSt := computeNeLoop F F.size le_rfl
  let rmq := RMQIndex.build s
  let hc : Fin F.size → Option (Fin F.size) := fun i ↦
    match h : F.factors[i.1] with
    | .char _ => none
    | .copy l r =>
      have hlr : l ≤ r ∧ r < i.1 := by have := F.valid i.1 i.2; rwa [h] at this
      let j := rmq.query ⟨l, by omega⟩ ⟨r, by omega⟩
      if Nat.log 2 (s i) = Nat.log 2 (s j) ∧ Nat.log 2 (neSt.e i) = Nat.log 2 (neSt.e j) then
        some j
      else none
  let (hasPar, parOps) := computeHasParent hc F.size le_rfl
  let (ps, pIdx, pPos, extOps) := extractPathsLoop hc hasPar F.size le_rfl
  { ns := s
    ne := neSt.e
    heavyChild := hc
    paths := ps
    pathIdx := pIdx
    posInPath := pPos
    buildOps := nsOps + neSt.ops + rmq.buildOps + F.size + parOps + extOps }

private theorem computeHasParent_spec {z : ℕ} (hc : Fin z → Option (Fin z)) :
    ∀ k (hk : k ≤ z),
      let res := computeHasParent hc k hk
      (∀ v : Fin z, res.1 v = true ↔ ∃ u : Fin z, u.1 < k ∧ hc u = some v) ∧
      res.2 = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun v ↦ by simp [computeHasParent], rfl⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set prev := computeHasParent hc k (by omega)
    have hprev1 : ∀ v : Fin z, prev.1 v = true ↔ ∃ u : Fin z, u.1 < k ∧ hc u = some v := hprev.1
    have hprev2 : prev.2 = k := hprev.2
    simp only [computeHasParent]
    cases hck : hc ⟨k, by omega⟩ with
    | none =>
      refine ⟨fun v ↦ ?_, by change prev.2 + 1 = k + 1; omega⟩
      change prev.1 v = true ↔ _
      rw [hprev1 v]
      constructor
      · rintro ⟨u, hu, hcu⟩; exact ⟨u, by omega, hcu⟩
      · rintro ⟨u, hu, hcu⟩
        by_cases huk : u.1 = k
        · have hu_eq : u = ⟨k, by omega⟩ := Fin.ext huk
          rw [hu_eq, hck] at hcu; simp at hcu
        · exact ⟨u, by omega, hcu⟩
    | some w =>
      refine ⟨fun v ↦ ?_, by change prev.2 + 1 = k + 1; omega⟩
      change Function.update prev.1 w true v = true ↔ _
      by_cases hvw : v = w
      · subst hvw
        simp only [Function.update_self, true_iff]
        exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hck⟩
      · rw [Function.update_of_ne hvw, hprev1 v]
        constructor
        · rintro ⟨u, hu, hcu⟩; exact ⟨u, by omega, hcu⟩
        · rintro ⟨u, hu, hcu⟩
          by_cases huk : u.1 = k
          · have hu_eq : u = ⟨k, by omega⟩ := Fin.ext huk
            rw [hu_eq, hck] at hcu; cases hcu; exact (hvw rfl).elim
          · exact ⟨u, by omega, hcu⟩

private theorem followHeavyPath_spec {z : ℕ} (hc : Fin z → Option (Fin z))
    (hlt : ∀ u v, hc u = some v → v.1 < u.1) :
    ∀ fuel (u : Fin z), u.1 < fuel →
      let p := followHeavyPath hc u fuel
      p.head? = some u ∧
      (∀ idx (h : idx + 1 < p.length), hc p[idx] = some p[idx + 1]) ∧
      hc (p.getLast (followHeavyPath_ne_nil hc u fuel)) = none ∧
      (∀ v ∈ p, v.1 ≤ u.1) ∧
      p.Nodup := by
  intro fuel
  induction fuel with
  | zero => intro u hu; omega
  | succ fuel ih =>
    intro u hu
    have hne_all : followHeavyPath hc u (fuel + 1) ≠ [] := followHeavyPath_ne_nil hc u (fuel + 1)
    change (followHeavyPath hc u (fuel + 1)).head? = some u ∧
      (∀ idx (h : idx + 1 < (followHeavyPath hc u (fuel + 1)).length),
        hc ((followHeavyPath hc u (fuel + 1))[idx]) =
          some ((followHeavyPath hc u (fuel + 1))[idx + 1])) ∧
      hc ((followHeavyPath hc u (fuel + 1)).getLast hne_all) = none ∧
      (∀ v ∈ followHeavyPath hc u (fuel + 1), v.1 ≤ u.1) ∧
      (followHeavyPath hc u (fuel + 1)).Nodup
    cases hcu : hc u with
    | none =>
      have hfp_eq : followHeavyPath hc u (fuel + 1) = [u] := by
        simp only [followHeavyPath, hcu]
      refine ⟨by simp [hfp_eq], fun _ h ↦ by simp [hfp_eq] at h, ?_,
        fun v hv ↦ by rw [hfp_eq, List.mem_singleton] at hv; subst hv; exact le_rfl,
        by rw [hfp_eq]; exact List.nodup_singleton u⟩
      have hlast : (followHeavyPath hc u (fuel + 1)).getLast hne_all = u := by
        simp only [hfp_eq, List.getLast_singleton]
      rw [hlast]; exact hcu
    | some v =>
      have hfp_eq : followHeavyPath hc u (fuel + 1) = u :: followHeavyPath hc v fuel := by
        simp only [followHeavyPath, hcu]
      have hvlt : v.1 < u.1 := hlt u v hcu
      have hrec := ih v (by omega)
      set tail := followHeavyPath hc v fuel
      have htail_ne : tail ≠ [] := followHeavyPath_ne_nil hc v fuel
      refine ⟨by simp [hfp_eq], ?_, ?_, ?_, ?_⟩
      · intro idx hidx
        simp only [hfp_eq] at hidx ⊢
        cases idx with
        | zero =>
          have htail0 : 0 < tail.length := List.length_pos_of_ne_nil htail_ne
          have haux : ∀ l : List (Fin z), l.head? = some v → (h0 : 0 < l.length) → l[0]'h0 = v := by
            intro l hl _
            cases l with
            | nil => simp at hl
            | cons v' _ => exact Option.some.inj hl
          have hv_eq : tail[0]'htail0 = v := haux tail hrec.1 htail0
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hv_eq] using hcu
        | succ idx =>
          exact hrec.2.1 idx (by simpa using hidx)
      · have hlast : (followHeavyPath hc u (fuel + 1)).getLast hne_all = tail.getLast htail_ne := by
          simp only [hfp_eq, List.getLast_cons htail_ne]
        rw [hlast]
        exact hrec.2.2.1
      · intro w hw
        rw [hfp_eq] at hw
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact le_rfl
        · exact le_of_lt (lt_of_le_of_lt (hrec.2.2.2.1 w hwt) hvlt)
      · rw [hfp_eq, List.nodup_cons]
        exact ⟨fun hu_in ↦ by have := hrec.2.2.2.1 u hu_in; omega, hrec.2.2.2.2⟩

/-- **Theorem `thm:SymCPD_lineartime` (Heavy-edge exactness)**: `computeSymCPD` finds the exact
SymCPD heavy edges (`computeSymCPD F).heavyChild i = some j ↔ F.derivationDAG.isHeavy i j`. -/
theorem computeSymCPD_heavyChild_iff {α : Type*} (F : LZSEFactorization α) (i j : Fin F.size) :
    (computeSymCPD F).heavyChild i = some j ↔ F.derivationDAG.isHeavy i j := by
  have hns := (computeNsLoop_spec F F.size le_rfl).1
  have hne := (computeNeLoop_spec F F.size le_rfl).1
  have hs_eq : (computeNsLoop F F.size le_rfl).1 = F.derivationDAG.ns :=
    funext fun x ↦ hns x x.2
  have he_eq : (computeNeLoop F F.size le_rfl).e = F.derivationDAG.ne :=
    funext fun x ↦ hne x (by omega)
  simp only [computeSymCPD, hs_eq, he_eq]
  split
  · next c hc =>
    simp only [reduceCtorEq, false_iff]
    intro hh
    have hmem := hh.1
    simp [derivationDAG, hc] at hmem
  · next l r hc =>
    have hlr : l ≤ r ∧ r < i.1 := by have := F.valid i.1 i.2; rwa [hc] at this
    set w := (RMQIndex.build F.derivationDAG.ns).query ⟨l, by omega⟩ ⟨r, by omega⟩
    have hw := RMQIndex.query_spec F.derivationDAG.ns (l := ⟨l, by omega⟩) (r := ⟨r, by omega⟩)
      hlr.1
    have hw_adj : w ∈ F.derivationDAG.adj i := by
      rw [F.mem_derivationDAG_adj]; exact ⟨l, r, hc, hw.1, hw.2.1⟩
    split_ifs with hcond
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hw_adj, hcond.1, hcond.2⟩
      · intro hj
        exact F.derivationDAG.symCPD_heavy_out_unique ⟨hw_adj, hcond.1, hcond.2⟩ hj
    · simp only [false_iff]
      intro hj
      rcases (F.mem_derivationDAG_adj i j).mp hj.1 with ⟨l', r', hc', hlj, hjr⟩
      rw [hc] at hc'; cases hc'
      have hj_le_w : F.derivationDAG.ns j ≤ F.derivationDAG.ns w := hw.2.2 j hlj hjr
      have hw_le_i : F.derivationDAG.ns w ≤ F.derivationDAG.ns i :=
        F.derivationDAG.ns_le_of_edge hw_adj
      have hlog_w : Nat.log 2 (F.derivationDAG.ns i) = Nat.log 2 (F.derivationDAG.ns w) :=
        le_antisymm (hj.2.1 ▸ Nat.log_mono_right hj_le_w) (Nat.log_mono_right hw_le_i)
      have hwj : w = j := by
        by_contra hne_wj
        set k := Nat.log 2 (F.derivationDAG.ns i)
        have hlt : F.derivationDAG.ns i < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
        have hge_w : 2 ^ k ≤ F.derivationDAG.ns w := by
          rw [hlog_w]
          exact Nat.pow_log_le_self 2 (by have := F.derivationDAG.ns_pos w; omega)
        have hge_j : 2 ^ k ≤ F.derivationDAG.ns j := by
          change 2 ^ Nat.log 2 (F.derivationDAG.ns i) ≤ F.derivationDAG.ns j
          rw [hj.2.1]
          exact Nat.pow_log_le_self 2 (by have := F.derivationDAG.ns_pos j; omega)
        have hsum : F.derivationDAG.ns w + F.derivationDAG.ns j ≤ F.derivationDAG.ns i := by
          rw [F.derivationDAG.ns_nonempty ⟨w, hw_adj⟩]
          have hsub : ({w, j} : Finset (Fin F.size)) ⊆ F.derivationDAG.adj i := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hw_adj
            · exact hj.1
          calc F.derivationDAG.ns w + F.derivationDAG.ns j
              = ∑ x ∈ ({w, j} : Finset (Fin F.size)), F.derivationDAG.ns x := by
                rw [Finset.sum_pair hne_wj]
            _ ≤ ∑ x ∈ F.derivationDAG.adj i, F.derivationDAG.ns x :=
                Finset.sum_le_sum_of_subset hsub
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
        omega
      subst hwj
      exact hcond ⟨hj.2.1, hj.2.2⟩

private theorem foldl_zipIdx_update {z : ℕ} (pid : ℕ) (p : List (Fin z)) (hp : p.Nodup) :
    ∀ (off : ℕ) (pIdx pPos : Fin z → ℕ),
      let res := (p.zipIdx off).foldl
        (fun (acc : (Fin z → ℕ) × (Fin z → ℕ)) (elem : Fin z × ℕ) ↦
          (Function.update acc.1 elem.1 pid, Function.update acc.2 elem.1 elem.2))
        (pIdx, pPos)
      (∀ u, u ∉ p → res.1 u = pIdx u ∧ res.2 u = pPos u) ∧
      (∀ k (hk : k < p.length), res.1 p[k] = pid ∧ res.2 p[k] = off + k) := by
  induction p with
  | nil =>
    intro off pIdx pPos
    exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ hk ↦ by simp at hk⟩
  | cons a rest ih =>
    intro off pIdx pPos
    rw [List.nodup_cons] at hp
    have hrec := ih hp.2 (off + 1) (Function.update pIdx a pid) (Function.update pPos a off)
    simp only [List.zipIdx_cons, List.foldl_cons]
    refine ⟨?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, not_or] at hu
      have h1 := hrec.1 u hu.2
      rw [h1.1, h1.2, Function.update_of_ne hu.1, Function.update_of_ne hu.1]
      exact ⟨rfl, rfl⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        have h1 := hrec.1 a hp.1
        rw [h1.1, h1.2, Function.update_self, Function.update_self]
        exact ⟨rfl, by omega⟩
      | succ k =>
        simp only [List.getElem_cons_succ]
        have h1 := hrec.2 k (by simpa using hk)
        exact ⟨h1.1, by omega⟩

private theorem getElem_zero_of_head?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) (h0 : 0 < l.length) : l[0]'h0 = a := by
  cases l with
  | nil => simp at h
  | cons x rest => exact Option.some.inj h

private theorem extractPathsLoop_spec {z : ℕ} (hc : Fin z → Option (Fin z))
    (hlt : ∀ u v, hc u = some v → v.1 < u.1)
    (hinj : ∀ u₁ u₂ v, hc u₁ = some v → hc u₂ = some v → u₁ = u₂)
    (hasPar : Fin z → Bool)
    (hpar : ∀ v, hasPar v = true ↔ ∃ u, hc u = some v) :
    ∀ k (hk : k ≤ z),
      let res := extractPathsLoop hc hasPar k hk
      (∀ p ∈ res.1, p ≠ [] ∧
        (∀ idx (h : idx + 1 < p.length), hc p[idx] = some p[idx + 1]) ∧
        (∀ hne : p ≠ [], hc (p.getLast hne) = none) ∧
        p.Nodup) ∧
      (res.1.flatten).Nodup ∧
      (∀ u : Fin z, u ∈ res.1.flatten ↔
        ∃ h : Fin z, h.1 < k ∧ hasPar h = false ∧ u ∈ followHeavyPath hc h z) ∧
      (∀ pid (hpid : pid < res.1.length) (pos : ℕ) (hpos : pos < res.1[pid].length),
        res.2.1 (res.1[pid][pos]) = pid ∧ res.2.2.1 (res.1[pid][pos]) = pos) ∧
      res.2.2.2 = (res.1.flatten).length + k := by
  have hdisj_heads : ∀ h₁ h₂ : Fin z, h₁ ≠ h₂ → hasPar h₁ = false → hasPar h₂ = false →
      ∀ u, u ∈ followHeavyPath hc h₁ z → u ∉ followHeavyPath hc h₂ z := by
    intro h₁ h₂ hne hp1 hp2 u hu1 hu2
    rcases List.getElem_of_mem hu1 with ⟨idx1, hidx1, heq1⟩
    rcases List.getElem_of_mem hu2 with ⟨idx2, hidx2, heq2⟩
    have hf1 := followHeavyPath_spec hc hlt z h₁ h₁.2
    have hf2 := followHeavyPath_spec hc hlt z h₂ h₂.2
    have hwalk : ∀ d, d ≤ idx1 → d ≤ idx2 →
        (followHeavyPath hc h₁ z)[idx1 - d]'(by omega) =
        (followHeavyPath hc h₂ z)[idx2 - d]'(by omega) := by
      intro d
      induction d with
      | zero => intro _ _; simpa using heq1.trans heq2.symm
      | succ d ih =>
        intro h1 h2
        have heq_prev := ih (by omega) (by omega)
        have hc1 := hf1.2.1 (idx1 - (d + 1)) (by omega)
        have hc2 := hf2.2.1 (idx2 - (d + 1)) (by omega)
        have hstep1 : idx1 - (d + 1) + 1 = idx1 - d := by omega
        have hstep2 : idx2 - (d + 1) + 1 = idx2 - d := by omega
        simp only [hstep1] at hc1
        simp only [hstep2] at hc2
        rw [heq_prev] at hc1
        exact hinj _ _ _ hc1 hc2
    have hhead1 : (followHeavyPath hc h₁ z)[0]'(by omega) = h₁ :=
      getElem_zero_of_head?_eq_some hf1.1 (by omega)
    have hhead2 : (followHeavyPath hc h₂ z)[0]'(by omega) = h₂ :=
      getElem_zero_of_head?_eq_some hf2.1 (by omega)
    by_cases hle : idx1 ≤ idx2
    · have h0 := hwalk idx1 le_rfl hle
      simp only [Nat.sub_self] at h0
      rw [hhead1] at h0
      by_cases heq_idx : idx2 = idx1
      · simp only [heq_idx, Nat.sub_self] at h0
        rw [hhead2] at h0
        exact hne h0
      · have hparent := hf2.2.1 (idx2 - idx1 - 1) (by omega)
        have hidx_eq : idx2 - idx1 - 1 + 1 = idx2 - idx1 := by omega
        simp only [hidx_eq] at hparent
        rw [← h0] at hparent
        have htrue := (hpar h₁).mpr ⟨_, hparent⟩
        rw [hp1] at htrue; exact Bool.noConfusion htrue
    · have h0 := hwalk idx2 (by omega) le_rfl
      simp only [Nat.sub_self] at h0
      rw [hhead2] at h0
      have hparent := hf1.2.1 (idx1 - idx2 - 1) (by omega)
      have hidx_eq : idx1 - idx2 - 1 + 1 = idx1 - idx2 := by omega
      simp only [hidx_eq] at hparent
      rw [h0] at hparent
      have htrue := (hpar h₂).mpr ⟨_, hparent⟩
      rw [hp2] at htrue; exact Bool.noConfusion htrue
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ h ↦ by simp [extractPathsLoop] at h, by simp [extractPathsLoop],
      fun u ↦ by simp [extractPathsLoop], fun _ h ↦ by simp [extractPathsLoop] at h,
      by simp [extractPathsLoop]⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set prev := extractPathsLoop hc hasPar k (by omega)
    set u : Fin z := ⟨k, by omega⟩
    simp only [extractPathsLoop]
    split_ifs with hpu
    · refine ⟨hprev.1, hprev.2.1, fun w ↦ ?_, hprev.2.2.2.1, ?_⟩
      · rw [hprev.2.2.1 w]
        constructor
        · rintro ⟨h, hh, hhp, hmem⟩; exact ⟨h, by omega, hhp, hmem⟩
        · rintro ⟨h, hh, hhp, hmem⟩
          by_cases hhk : h.1 = k
          · have : h = u := Fin.ext hhk; subst this; rw [hpu] at hhp; exact Bool.noConfusion hhp
          · exact ⟨h, by omega, hhp, hmem⟩
      · change prev.2.2.2 + 1 = prev.1.flatten.length + (k + 1)
        have := hprev.2.2.2.2; omega
    · have hpu_f : hasPar u = false := Bool.eq_false_iff.mpr hpu
      set p := followHeavyPath hc u z
      have hfp := followHeavyPath_spec hc hlt z u u.2
      have hp_ne : p ≠ [] := followHeavyPath_ne_nil hc u z
      have hdisj_p : ∀ w ∈ prev.1.flatten, w ∉ p := by
        intro w hw
        rcases (hprev.2.2.1 w).mp hw with ⟨h, hh, hhp, hmem⟩
        have hne_hu : h ≠ u := fun heq ↦ by
          have hv : h.1 = k := congrArg Fin.val heq; omega
        exact hdisj_heads h u hne_hu hhp hpu_f w hmem
      have hfold := foldl_zipIdx_update prev.1.length p hfp.2.2.2.2 0 prev.2.1 prev.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hprev.1 q hq
        · exact ⟨hp_ne, hfp.2.1, fun _ ↦ hfp.2.2.1, hfp.2.2.2.2⟩
      · rw [List.flatten_append, List.flatten_singleton, List.nodup_append]
        exact ⟨hprev.2.1, hfp.2.2.2.2, fun a ha b hb hab ↦ hdisj_p a ha (hab ▸ hb)⟩
      · intro w
        rw [List.flatten_append, List.flatten_singleton, List.mem_append, hprev.2.2.1 w]
        constructor
        · rintro (⟨h, hh, hhp, hmem⟩ | hwp)
          · exact ⟨h, by omega, hhp, hmem⟩
          · exact ⟨u, Nat.lt_succ_self k, hpu_f, hwp⟩
        · rintro ⟨h, hh, hhp, hmem⟩
          by_cases hhk : h.1 = k
          · have : h = u := Fin.ext hhk; subst this; exact Or.inr hmem
          · exact Or.inl ⟨h, by omega, hhp, hmem⟩
      · intro pid hpid pos hpos
        change pid < (prev.1 ++ [p]).length at hpid
        rw [List.length_append, List.length_singleton] at hpid
        by_cases hlt_pid : pid < prev.1.length
        · have hget : (prev.1 ++ [p])[pid]'(by simp; omega) = prev.1[pid]'hlt_pid :=
            List.getElem_append_left hlt_pid
          have hpos' : pos < (prev.1[pid]'hlt_pid).length := by
            change pos < ((prev.1 ++ [p])[pid]'_).length at hpos
            rwa [hget] at hpos
          have hmem_flat : (prev.1[pid]'hlt_pid)[pos]'hpos' ∈ prev.1.flatten := by
            rw [List.mem_flatten]
            exact ⟨prev.1[pid]'hlt_pid, List.getElem_mem hlt_pid, List.getElem_mem hpos'⟩
          have hnotp := hdisj_p _ hmem_flat
          have hpres := hfold.1 _ hnotp
          have hold := hprev.2.2.2.1 pid hlt_pid pos hpos'
          change (List.foldl (fun acc elem ↦
                (Function.update acc.1 elem.1 prev.1.length, Function.update acc.2 elem.1 elem.2))
                (prev.2.1, prev.2.2.1) p.zipIdx).1 (((prev.1 ++ [p])[pid]'_)[pos]'_) = pid ∧
            (List.foldl (fun acc elem ↦
                (Function.update acc.1 elem.1 prev.1.length, Function.update acc.2 elem.1 elem.2))
                (prev.2.1, prev.2.2.1) p.zipIdx).2 (((prev.1 ++ [p])[pid]'_)[pos]'_) = pos
          simp only [hget, hpres.1, hpres.2, hold, and_self]
        · have heq : pid = prev.1.length := by omega
          subst heq
          have hget : (prev.1 ++ [p])[prev.1.length]'(by simp) = p := by
            simp [List.getElem_append_right le_rfl]
          have hpos' : pos < p.length := by
            change pos < ((prev.1 ++ [p])[prev.1.length]'_).length at hpos
            rwa [hget] at hpos
          have hres := hfold.2 pos hpos'
          change (List.foldl _ (prev.2.1, prev.2.2.1) p.zipIdx).1
              (((prev.1 ++ [p])[prev.1.length]'_)[pos]'_) = prev.1.length ∧
            (List.foldl _ (prev.2.1, prev.2.2.1) p.zipIdx).2
              (((prev.1 ++ [p])[prev.1.length]'_)[pos]'_) = pos
          simpa only [hget, Nat.zero_add] using hres
      · change prev.2.2.2 + p.length + 1 = (prev.1 ++ [p]).flatten.length + (k + 1)
        rw [List.flatten_append, List.flatten_singleton, List.length_append]
        have := hprev.2.2.2.2; omega

/-- **Theorem `thm:SymCPD_lineartime` (`main.tex:939-967`)**:
`computeSymCPD F` computes all vertex-disjoint SymCPD heavy paths partitioning `Fin F.size` in
`O(F.size)` time (`12 * F.size + 3` ops), with exact path/offset lookup tables. -/
theorem computeSymCPD_spec {α : Type*} (F : LZSEFactorization α) :
    let cpd := computeSymCPD F
    (∀ i, cpd.ns i = F.derivationDAG.ns i) ∧
    (∀ i, cpd.ne i = F.derivationDAG.ne i) ∧
    (∀ i j, cpd.heavyChild i = some j ↔ F.derivationDAG.isHeavy i j) ∧
    (∀ p ∈ cpd.paths, p ≠ [] ∧
      (∀ idx (h : idx + 1 < p.length), F.derivationDAG.isHeavy p[idx] p[idx + 1]) ∧
      (∀ (hne : p ≠ []) (v : Fin F.size), ¬ F.derivationDAG.isHeavy (p.getLast hne) v) ∧
      p.Nodup) ∧
    (∀ i : Fin F.size, ∃ (hpid : cpd.pathIdx i < cpd.paths.length)
      (hpos : cpd.posInPath i < (cpd.paths[cpd.pathIdx i]'hpid).length),
      (cpd.paths[cpd.pathIdx i]'hpid)[cpd.posInPath i]'hpos = i) ∧
    cpd.paths.flatten.length = F.size ∧
    cpd.buildOps = 12 * F.size + 3 := by
  set cpd := computeSymCPD F
  have hns : ∀ i, cpd.ns i = F.derivationDAG.ns i := fun i ↦
    (computeNsLoop_spec F F.size le_rfl).1 i i.2
  have hne : ∀ i, cpd.ne i = F.derivationDAG.ne i := fun i ↦
    (computeNeLoop_spec F F.size le_rfl).1 i (by omega)
  have hhc : ∀ i j, cpd.heavyChild i = some j ↔ F.derivationDAG.isHeavy i j :=
    computeSymCPD_heavyChild_iff F
  have hlt : ∀ u v, cpd.heavyChild u = some v → v.1 < u.1 := fun u v h ↦
    F.derivationDAG.acyclic u v ((hhc u v).mp h).1
  have hinj : ∀ u₁ u₂ v, cpd.heavyChild u₁ = some v → cpd.heavyChild u₂ = some v → u₁ = u₂ :=
    fun u₁ u₂ v h1 h2 ↦
      F.derivationDAG.symCPD_heavy_in_unique ((hhc u₁ v).mp h1) ((hhc u₂ v).mp h2)
  have hpar := computeHasParent_spec cpd.heavyChild F.size le_rfl
  have hpar' : ∀ v, (computeHasParent cpd.heavyChild F.size le_rfl).1 v = true ↔
      ∃ u, cpd.heavyChild u = some v := fun v ↦
    (hpar.1 v).trans ⟨fun ⟨u, _, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨u, u.2, h⟩⟩
  have hext := extractPathsLoop_spec cpd.heavyChild hlt hinj
    (computeHasParent cpd.heavyChild F.size le_rfl).1 hpar' F.size le_rfl
  have hall_mem : ∀ u : Fin F.size, u ∈ cpd.paths.flatten := by
    intro u
    induction hu : F.size - 1 - u.1 using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      change u ∈ (extractPathsLoop cpd.heavyChild
        (computeHasParent cpd.heavyChild F.size le_rfl).1 F.size le_rfl).1.flatten
      rw [hext.2.2.1 u]
      by_cases hp : (computeHasParent cpd.heavyChild F.size le_rfl).1 u = true
      · rcases (hpar' u).mp hp with ⟨p, hpu⟩
        have hplt : u.1 < p.1 := hlt p u hpu
        have hpmem : p ∈ cpd.paths.flatten := ih (F.size - 1 - p.1) (by omega) p rfl
        rcases (hext.2.2.1 p).mp hpmem with ⟨h, hh, hhp, hpin⟩
        refine ⟨h, hh, hhp, ?_⟩
        rcases List.getElem_of_mem hpin with ⟨idx, hidx, hpeq⟩
        have hfp := followHeavyPath_spec cpd.heavyChild hlt F.size h h.2
        have hnext : idx + 1 < (followHeavyPath cpd.heavyChild h F.size).length := by
          by_contra hge
          have hlast_eq : (followHeavyPath cpd.heavyChild h F.size).getLast
              (followHeavyPath_ne_nil cpd.heavyChild h F.size) = p := by
            rw [List.getLast_eq_getElem]
            convert hpeq using 2; omega
          have hnone := hfp.2.2.1
          rw [hlast_eq, hpu] at hnone
          simp at hnone
        have hstep := hfp.2.1 idx hnext
        rw [hpeq, hpu] at hstep
        have hu_eq : (followHeavyPath cpd.heavyChild h F.size)[idx + 1]'hnext = u :=
          (Option.some.inj hstep).symm
        rw [← hu_eq]
        exact List.getElem_mem hnext
      · have hpf : (computeHasParent cpd.heavyChild F.size le_rfl).1 u = false :=
          Bool.eq_false_iff.mpr hp
        have hfp := followHeavyPath_spec cpd.heavyChild hlt F.size u u.2
        refine ⟨u, u.2, hpf, ?_⟩
        have h0 : 0 < (followHeavyPath cpd.heavyChild u F.size).length :=
          List.length_pos_of_ne_nil (followHeavyPath_ne_nil cpd.heavyChild u F.size)
        have heq0 := getElem_zero_of_head?_eq_some hfp.1 h0
        have hmem0 := List.getElem_mem h0
        rwa [heq0] at hmem0
  have hflat_len : cpd.paths.flatten.length = F.size := by
    have hnd_flat : cpd.paths.flatten.Nodup := hext.2.1
    have hperm : cpd.paths.flatten.Perm (List.finRange F.size) := by
      rw [List.perm_ext_iff_of_nodup hnd_flat (List.nodup_finRange F.size)]
      intro x; simp [hall_mem x]
    rw [hperm.length_eq, List.length_finRange]
  refine ⟨hns, hne, hhc, ?_, ?_, hflat_len, ?_⟩
  · intro p hp
    rcases hext.1 p hp with ⟨hne_p, hsteps, hlast, hnd⟩
    refine ⟨hne_p, fun idx hidx ↦ (hhc _ _).mp (hsteps idx hidx), ?_, hnd⟩
    intro hne_p' v hv
    have h1 := (hhc _ v).mpr hv
    rw [hlast hne_p'] at h1; simp at h1
  · intro i
    have him := hall_mem i
    rw [List.mem_flatten] at him
    rcases him with ⟨p, hp, hip⟩
    rcases List.getElem_of_mem hp with ⟨pid, hpid, rfl⟩
    rcases List.getElem_of_mem hip with ⟨pos, hpos, rfl⟩
    have hlook := hext.2.2.2.1 pid hpid pos hpos
    have hp_eq : cpd.pathIdx ((cpd.paths[pid]'hpid)[pos]'hpos) = pid := hlook.1
    have hpos_eq : cpd.posInPath ((cpd.paths[pid]'hpid)[pos]'hpos) = pos := hlook.2
    refine ⟨by rw [hp_eq]; exact hpid, ?_, ?_⟩
    · simp only [hp_eq, hpos_eq]; exact hpos
    · simp only [hp_eq, hpos_eq]
  · have h1 : (computeNsLoop F F.size le_rfl).2.2 = F.size :=
      (computeNsLoop_spec F F.size le_rfl).2.2
    have h2 : (computeNeLoop F F.size le_rfl).ops = F.size :=
      (computeNeLoop_spec F F.size le_rfl).2.2.2.2.2
    have h3 : (RMQIndex.build (computeNsLoop F F.size le_rfl).1).buildOps = 6 * F.size + 3 :=
      RMQIndex.build_ops_eq (computeNsLoop F F.size le_rfl).1
    have h4 : (computeHasParent cpd.heavyChild F.size le_rfl).2 = F.size := hpar.2
    have h5 : (extractPathsLoop cpd.heavyChild
        (computeHasParent cpd.heavyChild F.size le_rfl).1 F.size le_rfl).2.2.2 =
        cpd.paths.flatten.length + F.size := hext.2.2.2.2
    change (computeNsLoop F F.size le_rfl).2.2 + (computeNeLoop F F.size le_rfl).ops +
      (RMQIndex.build (computeNsLoop F F.size le_rfl).1).buildOps + F.size +
      (computeHasParent cpd.heavyChild F.size le_rfl).2 +
      (extractPathsLoop cpd.heavyChild (computeHasParent cpd.heavyChild F.size le_rfl).1
        F.size le_rfl).2.2.2 = 12 * F.size + 3
    omega

end LZSEFactorization

end

end Papers.arxiv_2506_20107
