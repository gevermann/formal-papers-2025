module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series-Parallel Composition Traces, Tree Path Algebra, and Emek–Peleg Expectation Bound

This module provides the foundational definitions and structural lemmas for Section 2
(`def:spGraphs`, `def:comptrace`, `def:depth`, `main.tex:269-296`) and Section 5
(`main.tex:675-760`) of Mallek and Simonov, *Optimal Approximations for the Requirement Cut
Problem on Sparse Graph Classes* (`arXiv:2505.21433`):

- **Emek–Peleg Algebraic Bound** (`emekPelegExpectation`,
  `emekPelegExpectation_le_two_mul_add_two`, `main.tex:721-757`): unconditional proof of the
  `2 m + 2` upper bound on the Emek–Peleg Lemma 4.1 expectation formula via the inductive
  invariants `p_k · b_k ≤ 1` and `p_k · c_k ≤ 1` (repairing the reversed intermediate step in
  `main.tex:734-737`).
- **Tree Path Symmetric-Difference Algebra** (`isTree_of_connected_of_card_edgeFinset`,
  `treePathEdgeSet`, `card_treePathEdgeSet_eq_dist`, `mem_treePathEdgeSet_iff_not_reachable`,
  `treePathEdgeSet_symmDiff`): clean `Finset (Sym2 V)` bridge-XOR characterization of unique paths
  in a finite tree.
- **Series-Parallel Composition Traces** (`SPTrace`, `SPTrace.depth`, `SPTrace.IsAlternating`,
  `SPTrace.spDist`, `SPVertex`, `src`, `dst`, `Leaf`, `endpoints`, `baseGraph`, `keptGraph`):
  canonical multi-arity composition-trace representation with concrete depth 0, 1, and 2 examples
  (`main.tex:296`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section EmekPelegAlgebra

/-- Prefix product `∏_{j < k} b_j / (a_j + b_j)` appearing in Emek and Peleg's Lemma 4.1 formula
(`main.tex:721-724`). -/
noncomputable def emekPelegPrefixProd (m : ℕ) (a b : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), b j / (a j + b j)

/-- The exact Emek–Peleg Lemma 4.1 expectation formula (`main.tex:721-724`) for a depth-`m`
(`m ≥ 1`) sequence of parameters `a, b, c : Fin m → ℝ` and `d_m : ℝ`. -/
noncomputable def emekPelegExpectation (m : ℕ) (hm : 0 < m) (a b c : Fin m → ℝ) (d_m : ℝ) : ℝ :=
  (∑ i : Fin m, (a i / (a i + b i)) * emekPelegPrefixProd m a b i.1 * (b i + c i)) +
    emekPelegPrefixProd m a b m *
      (a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ + c ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ + d_m)

/-- Explicit formula for `emekPelegExpectation`. -/
theorem emekPelegExpectation_eq (m : ℕ) (hm : 0 < m) (a b c : Fin m → ℝ) (d_m : ℝ) :
    emekPelegExpectation m hm a b c d_m =
      (∑ i : Fin m, (a i / (a i + b i)) * emekPelegPrefixProd m a b i.1 * (b i + c i)) +
        emekPelegPrefixProd m a b m *
          (a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
            c ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ + d_m) := by
  rfl

/-- Base value of `emekPelegPrefixProd` at `k = 0`. -/
theorem emekPelegPrefixProd_zero (m : ℕ) (a b : Fin m → ℝ) :
    emekPelegPrefixProd m a b 0 = 1 := by
  unfold emekPelegPrefixProd
  have hemp : (Finset.univ.filter fun j : Fin m ↦ j.1 < 0) = ∅ := by
    ext j; simp
  rw [hemp, Finset.prod_empty]

/-- Step recurrence for `emekPelegPrefixProd` at `k + 1`. -/
theorem emekPelegPrefixProd_succ {m : ℕ} (a b : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    emekPelegPrefixProd m a b (k + 1) =
      emekPelegPrefixProd m a b k * (b ⟨k, hk⟩ / (a ⟨k, hk⟩ + b ⟨k, hk⟩)) := by
  unfold emekPelegPrefixProd
  have hins : (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1) =
      insert (⟨k, hk⟩ : Fin m) (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin m) ∉ (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
    simp
  rw [hins, Finset.prod_insert hnotmem, mul_comm]

/-- **Section 5 Algebraic Expectation Bound** (`main.tex:721-757`): Under the Emek–Peleg parameter
constraints (`b₀ = 1`, `b_{i+1} ≤ a_i + b_i`, `c_i = ∑_{j < i} a_j`, `d_m ≤ a_{m-1} + b_{m-1}`,
`0 ≤ a_i`, `0 < b_i`, `0 ≤ d_m`), the Emek–Peleg expectation formula is at most `2 m + 2`.

This proof establishes the two inductive invariants `p_k · b_k ≤ 1` and `p_k · c_k ≤ 1`,
avoiding the reversed intermediate inequality in `main.tex:734-737`. -/
theorem emekPelegExpectation_le_two_mul_add_two {m : ℕ} (hm : 0 < m)
    {a b c : Fin m → ℝ} {d_m : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hd0 : 0 ≤ d_m)
    (hb0 : b ⟨0, hm⟩ = 1)
    (hb_step : ∀ (k : ℕ) (hk : k + 1 < m),
      b ⟨k + 1, hk⟩ ≤ a ⟨k, by omega⟩ + b ⟨k, by omega⟩)
    (hc_def : ∀ i : Fin m, c i = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), a j)
    (hd_le : d_m ≤ a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
      b ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) :
    emekPelegExpectation m hm a b c d_m ≤ 2 * (m : ℝ) + 2 := by
  have hp_nonneg : ∀ k : ℕ, 0 ≤ emekPelegPrefixProd m a b k := by
    intro k
    unfold emekPelegPrefixProd
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hbj := hb j
    have haj := ha j
    positivity
  have hinv_b : ∀ (k : ℕ) (hk : k < m), emekPelegPrefixProd m a b k * b ⟨k, hk⟩ ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [emekPelegPrefixProd_zero, one_mul, hb0]
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      rw [emekPelegPrefixProd_succ a b hk']
      have hden : 0 < a ⟨k, hk'⟩ + b ⟨k, hk'⟩ := by linarith [ha ⟨k, hk'⟩, hb ⟨k, hk'⟩]
      have hfrac : b ⟨k + 1, hk⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) ≤ 1 :=
        (div_le_one hden).mpr (hb_step k hk)
      have hrearr :
          emekPelegPrefixProd m a b k * (b ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩)) *
              b ⟨k + 1, hk⟩ =
            (emekPelegPrefixProd m a b k * b ⟨k, hk'⟩) *
              (b ⟨k + 1, hk⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩)) := by
        ring
      rw [hrearr]
      have h1 := ih hk'
      have hnn1 : 0 ≤ emekPelegPrefixProd m a b k * b ⟨k, hk'⟩ :=
        mul_nonneg (hp_nonneg k) (hb ⟨k, hk'⟩).le
      have hnn2 : 0 ≤ b ⟨k + 1, hk⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) := by
        have := hb ⟨k + 1, hk⟩; positivity
      nlinarith
  have hc_step : ∀ (k : ℕ) (hk : k + 1 < m),
      c ⟨k + 1, hk⟩ = c ⟨k, by omega⟩ + a ⟨k, by omega⟩ := by
    intro k hk
    rw [hc_def ⟨k + 1, hk⟩, hc_def ⟨k, by omega⟩]
    have hins : (Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1) =
        insert (⟨k, by omega⟩ : Fin m) (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, by omega⟩ : Fin m) ∉ (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
      simp
    rw [hins, Finset.sum_insert hnotmem, add_comm]
  have hinv_c : ∀ (k : ℕ) (hk : k < m), emekPelegPrefixProd m a b k * c ⟨k, hk⟩ ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [hc_def ⟨0, hk⟩]
      have hemp : (Finset.univ.filter fun j : Fin m ↦ j.1 < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, mul_zero]
      exact zero_le_one
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      rw [emekPelegPrefixProd_succ a b hk', hc_step k hk]
      have hden : 0 < a ⟨k, hk'⟩ + b ⟨k, hk'⟩ := by linarith [ha ⟨k, hk'⟩, hb ⟨k, hk'⟩]
      have hrearr :
          emekPelegPrefixProd m a b k * (b ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩)) *
              (c ⟨k, hk'⟩ + a ⟨k, hk'⟩) =
            (b ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩)) *
              (emekPelegPrefixProd m a b k * c ⟨k, hk'⟩) +
            (a ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩)) *
              (emekPelegPrefixProd m a b k * b ⟨k, hk'⟩) := by
        ring
      rw [hrearr]
      have h1 := ih hk'
      have h2 := hinv_b k hk'
      have hfa : 0 ≤ a ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) := by
        have := ha ⟨k, hk'⟩; positivity
      have hfb : 0 ≤ b ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) := by
        have := hb ⟨k, hk'⟩; positivity
      have hsum1 : b ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) +
          a ⟨k, hk'⟩ / (a ⟨k, hk'⟩ + b ⟨k, hk'⟩) = 1 := by
        rw [← add_div, add_comm, div_self hden.ne']
      nlinarith
  have hsum_le :
      (∑ i : Fin m, (a i / (a i + b i)) * emekPelegPrefixProd m a b i.1 * (b i + c i)) ≤
        2 * (m : ℝ) := by
    calc (∑ i : Fin m, (a i / (a i + b i)) * emekPelegPrefixProd m a b i.1 * (b i + c i))
        ≤ ∑ _i : Fin m, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hden : 0 < a i + b i := by linarith [ha i, hb i]
          have hfrac_nonneg : 0 ≤ a i / (a i + b i) := by have := ha i; positivity
          have hfrac_le1 : a i / (a i + b i) ≤ 1 :=
            (div_le_one hden).mpr (by linarith [hb i])
          have hbi := hinv_b i.1 i.2
          have hci := hinv_c i.1 i.2
          have hbc_nonneg : 0 ≤ emekPelegPrefixProd m a b i.1 * (b i + c i) := by
            have hcnn : 0 ≤ c i := by
              rw [hc_def i]
              exact Finset.sum_nonneg fun j _ ↦ ha j
            exact mul_nonneg (hp_nonneg i.1) (by linarith [hb i])
          have hsum_bc : emekPelegPrefixProd m a b i.1 * (b i + c i) ≤ 2 := by
            have heq : emekPelegPrefixProd m a b i.1 * (b i + c i) =
                emekPelegPrefixProd m a b i.1 * b i + emekPelegPrefixProd m a b i.1 * c i := by
              ring
            linarith
          have hrearr :
              (a i / (a i + b i)) * emekPelegPrefixProd m a b i.1 * (b i + c i) =
                (a i / (a i + b i)) * (emekPelegPrefixProd m a b i.1 * (b i + c i)) := by
            ring
          rw [hrearr]
          nlinarith
      _ = 2 * (m : ℝ) := by simp [mul_comm]
  have htail_le :
      emekPelegPrefixProd m a b m *
        (a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
          c ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ + d_m) ≤ 2 := by
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpm : emekPelegPrefixProd m a b m =
        emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) := by
      have h1 := emekPelegPrefixProd_succ a b last.2
      rwa [← hm_eq] at h1
    rw [hpm]
    have hden : 0 < a last + b last := by linarith [ha last, hb last]
    have hinv_bl := hinv_b (m - 1) last.2
    have hinv_cl := hinv_c (m - 1) last.2
    have hpart1 :
        emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * (a last + c last) ≤
          1 := by
      have hrearr :
          emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * (a last + c last) =
            (a last / (a last + b last)) * (emekPelegPrefixProd m a b (m - 1) * b last) +
            (b last / (a last + b last)) * (emekPelegPrefixProd m a b (m - 1) * c last) := by
        ring
      rw [hrearr]
      have hfa : 0 ≤ a last / (a last + b last) := by have := ha last; positivity
      have hfb : 0 ≤ b last / (a last + b last) := by have := hb last; positivity
      have hsum1 : a last / (a last + b last) + b last / (a last + b last) = 1 := by
        rw [← add_div, div_self hden.ne']
      nlinarith
    have hpart2 :
        emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * d_m ≤ 1 := by
      have hrearr :
          emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * d_m =
            (emekPelegPrefixProd m a b (m - 1) * b last) * (d_m / (a last + b last)) := by
        ring
      rw [hrearr]
      have hfrac : d_m / (a last + b last) ≤ 1 := (div_le_one hden).mpr hd_le
      have hnn1 : 0 ≤ emekPelegPrefixProd m a b (m - 1) * b last :=
        mul_nonneg (hp_nonneg (m - 1)) (hb last).le
      have hnn2 : 0 ≤ d_m / (a last + b last) := by positivity
      nlinarith
    have hsplit :
        emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) *
            (a last + c last + d_m) =
          emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * (a last + c last) +
          emekPelegPrefixProd m a b (m - 1) * (b last / (a last + b last)) * d_m := by
      ring
    linarith
  unfold emekPelegExpectation
  linarith

end EmekPelegAlgebra

section TreePathAlgebra

variable {V : Type*}

/-- A finite connected graph with `|E(G)| + 1 = |V|` is a tree. -/
theorem isTree_of_connected_of_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : G.edgeFinset.card + 1 = Fintype.card V) : G.IsTree := by
  classical
  obtain ⟨T, _, hTG, hTtree⟩ :=
    hconn.exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le SimpleGraph.isAcyclic_bot
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have hTcard := hTtree.card_edgeFinset
  have heq_fin : T.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have heq : T = G := SimpleGraph.edgeSet_inj.mp (by
    rw [← T.coe_edgeFinset, ← G.coe_edgeFinset, heq_fin])
  rwa [← heq]

/-- The unique simple path from `u` to `v` in a tree `H`. -/
noncomputable def treeUniquePath [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree) (u v : V) :
    H.Path u v :=
  (hH.connected u v).some.toPath

/-- The finite edge set of the unique simple path from `u` to `v` in a tree `H`. -/
noncomputable def treePathEdgeSet [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    (u v : V) : Finset (Sym2 V) :=
  (treeUniquePath hH u v).1.edges.toFinset

/-- Formula for `treePathEdgeSet` as the edge set of `treeUniquePath`. -/
theorem treePathEdgeSet_eq_edges_toFinset [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    (u v : V) : treePathEdgeSet hH u v = (treeUniquePath hH u v).1.edges.toFinset := by
  rfl

/-- For any simple path `q : H.Walk u v` in a tree `H`, `treePathEdgeSet H hH u v` equals
`q.edges.toFinset`. -/
theorem treePathEdgeSet_eq_of_isPath [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} {q : H.Walk u v} (hq : q.IsPath) :
    treePathEdgeSet hH u v = q.edges.toFinset := by
  unfold treePathEdgeSet
  have huniq : treeUniquePath hH u v = ⟨q, hq⟩ :=
    (hH.isAcyclic.subsingleton_path u v).elim _ _
  rw [huniq]

/-- Every edge of `treePathEdgeSet hH u v` belongs to `H.edgeSet`. -/
theorem treePathEdgeSet_subset_edgeSet [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    (u v : V) : (treePathEdgeSet hH u v : Set (Sym2 V)) ⊆ H.edgeSet := by
  intro e he
  rw [Finset.mem_coe, treePathEdgeSet, List.mem_toFinset] at he
  exact SimpleGraph.Walk.edges_subset_edgeSet _ he

/-- The cardinality of `treePathEdgeSet hH u v` equals the graph distance `H.dist u v`. -/
theorem card_treePathEdgeSet_eq_dist [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    (u v : V) : (treePathEdgeSet hH u v).card = H.dist u v := by
  let p := treeUniquePath hH u v
  have hcard : (treePathEdgeSet hH u v).card = p.1.length := by
    unfold treePathEdgeSet
    rw [List.toFinset_card_of_nodup p.2.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  rw [hcard]
  apply le_antisymm
  · obtain ⟨q, hq⟩ := hH.connected.exists_walk_length_eq_dist u v
    have huniq : p = q.toPath := (hH.isAcyclic.subsingleton_path u v).elim _ _
    rw [huniq, ← hq]
    exact SimpleGraph.Walk.length_bypass_le_length q
  · exact SimpleGraph.dist_le p.1

/-- `treePathEdgeSet` is symmetric in `u` and `v`. -/
theorem treePathEdgeSet_symm [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree) (u v : V) :
    treePathEdgeSet hH u v = treePathEdgeSet hH v u := by
  let p := treeUniquePath hH v u
  have hrev : p.1.reverse.IsPath := p.2.reverse
  rw [treePathEdgeSet_eq_of_isPath hH hrev]
  unfold treePathEdgeSet
  ext e
  simp only [List.mem_toFinset, SimpleGraph.Walk.edges_reverse, List.mem_reverse, p]

/-- **Bridge Characterization in a Tree**: An edge `e` lies on the unique `(u, v)`-path of a tree
`H` if and only if `u` and `v` are disconnected in `H.deleteEdges {e}`. -/
theorem mem_treePathEdgeSet_iff_not_reachable [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} (e : Sym2 V) :
    e ∈ treePathEdgeSet hH u v ↔ ¬(H.deleteEdges {e}).Reachable u v := by
  constructor
  · intro hmem hreach
    obtain ⟨q⟩ := hreach
    let qp := q.toPath
    let qH : H.Walk u v := qp.1.map (SimpleGraph.Hom.ofLE (H.deleteEdges_le {e}))
    have hqH_path : qH.IsPath := qp.2.map Function.injective_id
    have hnot : e ∉ qH.edges := by
      intro hmemq
      rw [SimpleGraph.Walk.edges_map] at hmemq
      obtain ⟨e', he'q, he'eq⟩ := List.mem_map.mp hmemq
      have hsub : e' ∈ (H.deleteEdges {e}).edgeSet :=
        SimpleGraph.Walk.edges_subset_edgeSet qp.1 he'q
      rw [SimpleGraph.edgeSet_deleteEdges] at hsub
      have hsym_id : Sym2.map (SimpleGraph.Hom.ofLE (H.deleteEdges_le {e})) e' = e' := by
        induction e' using Sym2.ind with
        | _ a b => rfl
      rw [hsym_id] at he'eq
      exact hsub.2 (he'eq.symm ▸ Set.mem_singleton e)
    rw [treePathEdgeSet_eq_of_isPath hH hqH_path, List.mem_toFinset] at hmem
    exact hnot hmem
  · intro hnot
    by_contra hnotmem
    let p := treeUniquePath hH u v
    rw [treePathEdgeSet, List.mem_toFinset] at hnotmem
    have htransfer : ∀ e' ∈ p.1.edges, e' ∈ (H.deleteEdges {e}).edgeSet := by
      intro e' he'
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨SimpleGraph.Walk.edges_subset_edgeSet p.1 he', ?_⟩
      intro hEq
      rw [Set.mem_singleton_iff] at hEq
      exact hnotmem (hEq ▸ he')
    exact hnot ⟨p.1.transfer (H.deleteEdges {e}) htransfer⟩

/-- Deleting a single edge `s(a, b)` from a tree `H` leaves every vertex reachable from `a` or
`b`. -/
theorem reachable_endpoint_of_deleteEdges_singleton {H : SimpleGraph V} (hH : H.IsTree)
    {a b : V} (hab : H.Adj a b) (x : V) :
    (H.deleteEdges {s(a, b)}).Reachable x a ∨ (H.deleteEdges {s(a, b)}).Reachable x b := by
  suffices ∀ {x y : V}, H.Walk x y → y = a →
      (H.deleteEdges {s(a, b)}).Reachable x a ∨ (H.deleteEdges {s(a, b)}).Reachable x b from
    this (hH.connected x a).some rfl
  intro x y p hy
  induction p with
  | nil =>
    rw [hy]
    exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u v _ huv _ ih =>
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (SimpleGraph.Reachable.refl _)
      · exact Or.inr (SimpleGraph.Reachable.refl _)
    · have hadj : (H.deleteEdges {s(a, b)}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv, he⟩
      exact (ih hy).imp hadj.reachable.trans hadj.reachable.trans

/-- In a tree `H`, removing an edge `s(a, b)` disconnects `a` from `b`. -/
theorem not_reachable_endpoints_of_deleteEdges_singleton {H : SimpleGraph V} (hH : H.IsTree)
    {a b : V} (hab : H.Adj a b) : ¬(H.deleteEdges {s(a, b)}).Reachable a b := by
  classical
  have hpath : (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne]
  have hmem : s(a, b) ∈ treePathEdgeSet hH a b := by
    rw [treePathEdgeSet_eq_of_isPath hH hpath]
    simp
  exact (mem_treePathEdgeSet_iff_not_reachable hH s(a, b)).mp hmem

/-- **Tree Path Symmetric-Difference Law**: In any tree `H`, for all vertices `u, v, w`,
`treePathEdgeSet hH u w = symmDiff (treePathEdgeSet hH u v) (treePathEdgeSet hH v w)`. -/
theorem treePathEdgeSet_symmDiff [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree)
    (u v w : V) :
    treePathEdgeSet hH u w = symmDiff (treePathEdgeSet hH u v) (treePathEdgeSet hH v w) := by
  ext e
  rw [Finset.mem_symmDiff]
  by_cases he : e ∈ H.edgeSet
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have hdisj : ¬(H.deleteEdges {s(a, b)}).Reachable a b :=
        not_reachable_endpoints_of_deleteEdges_singleton hH hab
      rw [mem_treePathEdgeSet_iff_not_reachable hH s(a, b),
        mem_treePathEdgeSet_iff_not_reachable hH s(a, b),
        mem_treePathEdgeSet_iff_not_reachable hH s(a, b)]
      rcases reachable_endpoint_of_deleteEdges_singleton hH hab u with hua | hub <;>
        rcases reachable_endpoint_of_deleteEdges_singleton hH hab v with hva | hvb <;>
        rcases reachable_endpoint_of_deleteEdges_singleton hH hab w with hwa | hwb
      · constructor
        · intro h; exact absurd (hua.trans hwa.symm) h
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd (hua.trans hva.symm) h
          · exact absurd (hva.trans hwa.symm) h
      · constructor
        · intro _
          right
          refine ⟨fun h ↦ hdisj (hva.symm.trans (h.trans hwb)),
            fun h ↦ h (hua.trans hva.symm)⟩
        · intro _ h
          exact hdisj (hua.symm.trans (h.trans hwb))
      · constructor
        · intro h; exact absurd (hua.trans hwa.symm) h
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact absurd (fun hv ↦ hdisj (hwa.symm.trans (hv.symm.trans hvb))) h
          · exact absurd (fun hv ↦ hdisj (hua.symm.trans (hv.trans hvb))) h
      · constructor
        · intro _
          left
          refine ⟨fun h ↦ hdisj (hua.symm.trans (h.trans hvb)),
            fun h ↦ h (hvb.trans hwb.symm)⟩
        · intro _ h
          exact hdisj (hua.symm.trans (h.trans hwb))
      · constructor
        · intro _
          left
          refine ⟨fun h ↦ hdisj (hva.symm.trans (h.symm.trans hub)),
            fun h ↦ h (hva.trans hwa.symm)⟩
        · intro _ h
          exact hdisj (hwa.symm.trans (h.symm.trans hub))
      · constructor
        · intro h; exact absurd (hub.trans hwb.symm) h
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact absurd (fun hv ↦ hdisj (hva.symm.trans (hv.trans hwb))) h
          · exact absurd (fun hv ↦ hdisj (hva.symm.trans (hv.symm.trans hub))) h
      · constructor
        · intro _
          right
          refine ⟨fun h ↦ hdisj (hwa.symm.trans (h.symm.trans hvb)),
            fun h ↦ h (hub.trans hvb.symm)⟩
        · intro _ h
          exact hdisj (hwa.symm.trans (h.symm.trans hub))
      · constructor
        · intro h; exact absurd (hub.trans hwb.symm) h
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd (hub.trans hvb.symm) h
          · exact absurd (hvb.trans hwb.symm) h
  · have h1 : e ∉ treePathEdgeSet hH u w :=
      fun h ↦ he (treePathEdgeSet_subset_edgeSet hH u w h)
    have h2 : e ∉ treePathEdgeSet hH u v :=
      fun h ↦ he (treePathEdgeSet_subset_edgeSet hH u v h)
    have h3 : e ∉ treePathEdgeSet hH v w :=
      fun h ↦ he (treePathEdgeSet_subset_edgeSet hH v w h)
    simp [h1, h2, h3]

end TreePathAlgebra

section SeriesParallelTrace

/-- **Composition Trace of a Series-Parallel Graph** (`def:spGraphs`, `def:comptrace`,
`main.tex:269-289`): a rooted multi-arity tree whose leaves represent single edges `K₂` and whose
internal nodes combine `k ≥ 2` children either in series or in parallel. -/
inductive SPTrace : Type where
  | edge : SPTrace
  | series : (k : ℕ) → 2 ≤ k → (Fin k → SPTrace) → SPTrace
  | parallel : (k : ℕ) → 2 ≤ k → (Fin k → SPTrace) → SPTrace

/-- Predicate checking whether the root of `T` is a series node. -/
def SPTrace.isSeries : SPTrace → Bool
  | .series _ _ _ => true
  | _ => false

/-- Predicate checking whether the root of `T` is a parallel node. -/
def SPTrace.isParallel : SPTrace → Bool
  | .parallel _ _ _ => true
  | _ => false

/-- An **alternating composition trace** (`main.tex:288`): consecutive series or parallel
compositions are grouped so that every root-to-leaf path alternates between series and parallel
nodes. -/
def SPTrace.IsAlternating : SPTrace → Prop
  | .edge => True
  | .series _ _ cs => ∀ i, (cs i).IsAlternating ∧ (cs i).isSeries = false
  | .parallel _ _ cs => ∀ i, (cs i).IsAlternating ∧ (cs i).isParallel = false

/-- **Depth of a Series-Parallel Composition Trace** (`def:depth`, `main.tex:291-296`): length of
the longest leaf-to-root path minus `1` (a single edge has depth `0`, a path or parallel bundle of
edges has depth `1`, and a composition of parallel paths has depth `2`). -/
def SPTrace.depth : SPTrace → ℕ
  | .edge => 0
  | .series _ _ cs => 1 + Finset.univ.sup (fun i ↦ (cs i).depth)
  | .parallel _ _ cs => 1 + Finset.univ.sup (fun i ↦ (cs i).depth)

/-- Exact `(src, dst)` shortest-path distance of the series-parallel graph represented by `T`. -/
def SPTrace.spDist : SPTrace → ℕ
  | .edge => 1
  | .series _ _ cs => ∑ i, (cs i).spDist
  | .parallel k hk cs =>
      (Finset.univ : Finset (Fin k)).inf'
        (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty)
        (fun i ↦ (cs i).spDist)

/-- `T.spDist ≥ 1` for every composition trace `T`. -/
theorem SPTrace.spDist_pos : ∀ T : SPTrace, 1 ≤ T.spDist
  | .edge => le_rfl
  | .series k hk cs => by
      change 1 ≤ ∑ i : Fin k, (cs i).spDist
      have h0 : 1 ≤ (cs ⟨0, by omega⟩).spDist := (cs ⟨0, by omega⟩).spDist_pos
      have hle : (cs ⟨0, by omega⟩).spDist ≤ ∑ i : Fin k, (cs i).spDist :=
        Finset.single_le_sum (f := fun i : Fin k ↦ (cs i).spDist) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      omega
  | .parallel k hk cs => by
      unfold SPTrace.spDist
      exact Finset.le_inf' _ _ fun i _ ↦ (cs i).spDist_pos

/-- Concrete depth-0 example (`main.tex:296`): a single edge. -/
def singleEdgeTrace : SPTrace := .edge

/-- Concrete depth-1 example (`main.tex:296`): a path of `k ≥ 2` edges. -/
def pathTrace (k : ℕ) (hk : 2 ≤ k) : SPTrace := .series k hk (fun _ ↦ .edge)

/-- Concrete depth-1 example (`main.tex:296`): `k ≥ 2` parallel edges. -/
def parallelEdgesTrace (k : ℕ) (hk : 2 ≤ k) : SPTrace := .parallel k hk (fun _ ↦ .edge)

/-- Concrete depth-2 example (`main.tex:296`): `k ≥ 2` parallel paths of lengths `len i ≥ 2`. -/
def parallelPathsTrace (k : ℕ) (hk : 2 ≤ k) (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) :
    SPTrace :=
  .parallel k hk (fun i ↦ pathTrace (len i) (hlen i))

/-- Depth and alternation witnesses matching the concrete examples of `main.tex:296`. -/
theorem concrete_spTrace_depths (k : ℕ) (hk : 2 ≤ k) (len : Fin k → ℕ) (hlen : ∀ i, 2 ≤ len i) :
    singleEdgeTrace.depth = 0 ∧
    (pathTrace k hk).depth = 1 ∧
    (parallelEdgesTrace k hk).depth = 1 ∧
    (parallelPathsTrace k hk len hlen).depth = 2 ∧
    (parallelPathsTrace k hk len hlen).IsAlternating := by
  have hsup0 : Finset.univ.sup (fun _ : Fin k ↦ (0 : ℕ)) = 0 := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ ↦ le_rfl
    · exact Nat.zero_le _
  have hsup1 : Finset.univ.sup (fun i : Fin k ↦ (pathTrace (len i) (hlen i)).depth) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      change 1 + Finset.univ.sup (fun _ : Fin (len i) ↦ (0 : ℕ)) ≤ 1
      have : Finset.univ.sup (fun _ : Fin (len i) ↦ (0 : ℕ)) = 0 :=
        le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)
      omega
    · have h0 : (pathTrace (len ⟨0, by omega⟩) (hlen ⟨0, by omega⟩)).depth ≤
          Finset.univ.sup (fun i : Fin k ↦ (pathTrace (len i) (hlen i)).depth) :=
        Finset.le_sup (f := fun i : Fin k ↦ (pathTrace (len i) (hlen i)).depth)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      have heq : (pathTrace (len ⟨0, by omega⟩) (hlen ⟨0, by omega⟩)).depth = 1 := by
        change 1 + Finset.univ.sup (fun _ : Fin (len ⟨0, by omega⟩) ↦ (0 : ℕ)) = 1
        have : Finset.univ.sup (fun _ : Fin (len ⟨0, by omega⟩) ↦ (0 : ℕ)) = 0 :=
          le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)
        omega
      omega
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change 1 + Finset.univ.sup (fun _ : Fin k ↦ (0 : ℕ)) = 1
    omega
  · change 1 + Finset.univ.sup (fun _ : Fin k ↦ (0 : ℕ)) = 1
    omega
  · change 1 + Finset.univ.sup (fun i : Fin k ↦ (pathTrace (len i) (hlen i)).depth) = 2
    omega
  · intro i
    refine ⟨fun _ ↦ ⟨trivial, rfl⟩, rfl⟩

/-- Internal (non-terminal) vertices of the series-parallel graph represented by `T`. -/
@[expose, reducible]
def IntVertex : SPTrace → Type
  | .edge => Empty
  | .series k _ cs => Fin (k - 1) ⊕ Σ i : Fin k, IntVertex (cs i)
  | .parallel k _ cs => Σ i : Fin k, IntVertex (cs i)

/-- Vertex type `SPVertex T = Bool ⊕ IntVertex T` of a series-parallel composition trace `T`,
with distinguished terminals `src T = Sum.inl false` and `dst T = Sum.inl true`. -/
abbrev SPVertex (T : SPTrace) : Type := Bool ⊕ IntVertex T

/-- Source terminal `x` of `T`. -/
@[expose]
def src (T : SPTrace) : SPVertex T := Sum.inl false

/-- Sink terminal `y` of `T`. -/
@[expose]
def dst (T : SPTrace) : SPVertex T := Sum.inl true

/-- Source and sink terminals are always distinct. -/
theorem src_ne_dst (T : SPTrace) : src T ≠ dst T := by
  intro h
  cases h

/-- Leaf-edge index type of a composition trace `T`. -/
@[expose, reducible]
def Leaf : SPTrace → Type
  | .edge => Unit
  | .series k _ cs => Σ i : Fin k, Leaf (cs i)
  | .parallel k _ cs => Σ i : Fin k, Leaf (cs i)

/-- Decidable equality on `IntVertex T`. -/
instance instDecEqIntVertex : ∀ T : SPTrace, DecidableEq (IntVertex T)
  | .edge => inferInstanceAs (DecidableEq Empty)
  | .series _ _ cs =>
      let _ : ∀ i, DecidableEq (IntVertex (cs i)) := fun i ↦ instDecEqIntVertex (cs i)
      inferInstanceAs (DecidableEq (Fin _ ⊕ Σ i, IntVertex (cs i)))
  | .parallel _ _ cs =>
      let _ : ∀ i, DecidableEq (IntVertex (cs i)) := fun i ↦ instDecEqIntVertex (cs i)
      inferInstanceAs (DecidableEq (Σ i, IntVertex (cs i)))

/-- Decidable equality on `SPVertex T`. -/
instance instDecidableEqSPVertex (T : SPTrace) : DecidableEq (SPVertex T) :=
  inferInstanceAs (DecidableEq (Bool ⊕ IntVertex T))

/-- Fintype instance on `IntVertex T`. -/
instance instFintypeIntVertex : ∀ T : SPTrace, Fintype (IntVertex T)
  | .edge => inferInstanceAs (Fintype Empty)
  | .series _ _ cs =>
      let _ : ∀ i, Fintype (IntVertex (cs i)) := fun i ↦ instFintypeIntVertex (cs i)
      inferInstanceAs (Fintype (Fin _ ⊕ Σ i, IntVertex (cs i)))
  | .parallel _ _ cs =>
      let _ : ∀ i, Fintype (IntVertex (cs i)) := fun i ↦ instFintypeIntVertex (cs i)
      inferInstanceAs (Fintype (Σ i, IntVertex (cs i)))

/-- Fintype instance on `SPVertex T`. -/
instance instFintypeSPVertex (T : SPTrace) : Fintype (SPVertex T) :=
  inferInstanceAs (Fintype (Bool ⊕ IntVertex T))

/-- Decidable equality on `Leaf T`. -/
instance instDecidableEqLeaf : ∀ T : SPTrace, DecidableEq (Leaf T)
  | .edge => inferInstanceAs (DecidableEq Unit)
  | .series _ _ cs =>
      let _ : ∀ i, DecidableEq (Leaf (cs i)) := fun i ↦ instDecidableEqLeaf (cs i)
      inferInstanceAs (DecidableEq (Σ i, Leaf (cs i)))
  | .parallel _ _ cs =>
      let _ : ∀ i, DecidableEq (Leaf (cs i)) := fun i ↦ instDecidableEqLeaf (cs i)
      inferInstanceAs (DecidableEq (Σ i, Leaf (cs i)))

/-- Fintype instance on `Leaf T`. -/
instance instFintypeLeaf : ∀ T : SPTrace, Fintype (Leaf T)
  | .edge => inferInstanceAs (Fintype Unit)
  | .series _ _ cs =>
      let _ : ∀ i, Fintype (Leaf (cs i)) := fun i ↦ instFintypeLeaf (cs i)
      inferInstanceAs (Fintype (Σ i, Leaf (cs i)))
  | .parallel _ _ cs =>
      let _ : ∀ i, Fintype (Leaf (cs i)) := fun i ↦ instFintypeLeaf (cs i)
      inferInstanceAs (Fintype (Σ i, Leaf (cs i)))

/-- Embedding of child `i`'s vertices into a series composition node. -/
def seriesEmbed (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    SPVertex (cs i) → SPVertex (.series k hk cs)
  | Sum.inl false =>
      if h : i.1 = 0 then Sum.inl false else Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩)
  | Sum.inl true =>
      if h : i.1 + 1 = k then Sum.inl true else Sum.inr (Sum.inl ⟨i.1, by omega⟩)
  | Sum.inr x => Sum.inr (Sum.inr ⟨i, x⟩)

/-- `seriesEmbed` is injective for every child `i`. -/
theorem seriesEmbed_injective (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    Function.Injective (seriesEmbed k hk cs i) := by
  intro u v h
  cases u with
  | inl bu =>
    cases v with
    | inl bv =>
      cases bu <;> cases bv
      · rfl
      · exfalso
        by_cases h1 : i.1 = 0
        · have h2 : (1 : ℕ) ≠ k := by omega
          simp [seriesEmbed, h1, h2] at h
        · by_cases h2 : i.1 + 1 = k
          · simp [seriesEmbed, h1, h2] at h
          · simp only [seriesEmbed, h1, h2, ↓reduceDIte] at h
            injection h with h'
            injection h' with h''
            have hv := congrArg Fin.val h''
            dsimp at hv
            omega
      · exfalso
        by_cases h1 : i.1 = 0
        · have h2 : (1 : ℕ) ≠ k := by omega
          simp [seriesEmbed, h1, h2] at h
        · by_cases h2 : i.1 + 1 = k
          · simp [seriesEmbed, h1, h2] at h
          · simp only [seriesEmbed, h1, h2, ↓reduceDIte] at h
            injection h with h'
            injection h' with h''
            have hv := congrArg Fin.val h''
            dsimp at hv
            omega
      · rfl
    | inr y =>
      exfalso
      cases bu <;> dsimp only [seriesEmbed] at h <;> split_ifs at h <;> cases h
  | inr x =>
    cases v with
    | inl bv =>
      exfalso
      cases bv <;> dsimp only [seriesEmbed] at h <;> split_ifs at h <;> cases h
    | inr y =>
      dsimp only [seriesEmbed] at h
      injection h with h1
      injection h1 with h2
      have hxy := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      exact congrArg Sum.inr hxy

/-- Embedding of child `i`'s vertices into a parallel composition node. -/
def parallelEmbed (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    SPVertex (cs i) → SPVertex (.parallel k hk cs)
  | Sum.inl b => Sum.inl b
  | Sum.inr x => Sum.inr ⟨i, x⟩

/-- `parallelEmbed` is injective for every child `i`. -/
theorem parallelEmbed_injective (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    Function.Injective (parallelEmbed k hk cs i) := by
  intro u v h
  cases u <;> cases v <;> dsimp only [parallelEmbed] at h
  · injection h with hb; exact congrArg Sum.inl hb
  · cases h
  · cases h
  · injection h with hs
    exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)

/-- Ordered endpoints `(u_e, v_e)` of each leaf edge `e : Leaf T`. -/
def endpoints : (T : SPTrace) → Leaf T → SPVertex T × SPVertex T
  | .edge, () => (src .edge, dst .edge)
  | .series k hk cs, ⟨i, e⟩ =>
      let p := endpoints (cs i) e
      (seriesEmbed k hk cs i p.1, seriesEmbed k hk cs i p.2)
  | .parallel k hk cs, ⟨i, e⟩ =>
      let p := endpoints (cs i) e
      (parallelEmbed k hk cs i p.1, parallelEmbed k hk cs i p.2)

/-- Every leaf edge has distinct endpoints. -/
theorem endpoints_ne : ∀ (T : SPTrace) (e : Leaf T), (endpoints T e).1 ≠ (endpoints T e).2
  | .edge, () => src_ne_dst .edge
  | .series k hk cs, ⟨i, e⟩ => fun h ↦
      endpoints_ne (cs i) e (seriesEmbed_injective k hk cs i h)
  | .parallel k hk cs, ⟨i, e⟩ => fun h ↦
      endpoints_ne (cs i) e (parallelEmbed_injective k hk cs i h)

/-- Undirected edge `s(u_e, v_e)` associated with a leaf `e : Leaf T`. -/
def leafEdge (T : SPTrace) (e : Leaf T) : Sym2 (SPVertex T) :=
  s((endpoints T e).1, (endpoints T e).2)

/-- Underlying simple graph of a composition trace `T`. -/
def baseGraph (T : SPTrace) : SimpleGraph (SPVertex T) where
  Adj u v := ∃ e : Leaf T, leafEdge T e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, he⟩ ↦ by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact endpoints_ne T e (h1.trans h2.symm)
    · exact endpoints_ne T e (h1.trans h2.symm)⟩

/-- Subgraph of `baseGraph T` retaining exactly the leaf edges selected by `F : Leaf T → Bool`. -/
def keptGraph (T : SPTrace) (F : Leaf T → Bool) : SimpleGraph (SPVertex T) where
  Adj u v := ∃ e : Leaf T, F e = true ∧ leafEdge T e = s(u, v)
  symm := ⟨fun _ _ ⟨e, hF, he⟩ ↦ ⟨e, hF, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, _, he⟩ ↦ by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact endpoints_ne T e (h1.trans h2.symm)
    · exact endpoints_ne T e (h1.trans h2.symm)⟩

/-- Every `keptGraph T F` is a spanning subgraph of `baseGraph T`. -/
theorem keptGraph_le_baseGraph (T : SPTrace) (F : Leaf T → Bool) :
    keptGraph T F ≤ baseGraph T :=
  fun _ _ ⟨e, _, he⟩ ↦ ⟨e, he⟩

/-- Vertex-count recurrence for `series` nodes. -/
theorem card_spVertex_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    Fintype.card (SPVertex (.series k hk cs)) =
      1 + ∑ i : Fin k, (Fintype.card (SPVertex (cs i)) - 1) := by
  have h1 : Fintype.card (SPVertex (.series k hk cs)) =
      2 + (k - 1) + ∑ i : Fin k, Fintype.card (IntVertex (cs i)) := by
    change Fintype.card (Bool ⊕ (Fin (k - 1) ⊕ Σ i : Fin k, IntVertex (cs i))) = _
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega
  have h2 : ∀ i : Fin k,
      Fintype.card (SPVertex (cs i)) - 1 = 1 + Fintype.card (IntVertex (cs i)) := by
    intro i
    change Fintype.card (Bool ⊕ IntVertex (cs i)) - 1 = _
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  simp_rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

/-- Vertex-count recurrence for `parallel` nodes. -/
theorem card_spVertex_parallel (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    Fintype.card (SPVertex (.parallel k hk cs)) =
      2 + ∑ i : Fin k, (Fintype.card (SPVertex (cs i)) - 2) := by
  have h1 : Fintype.card (SPVertex (.parallel k hk cs)) =
      2 + ∑ i : Fin k, Fintype.card (IntVertex (cs i)) := by
    change Fintype.card (Bool ⊕ Σ i : Fin k, IntVertex (cs i)) = _
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma]
  have h2 : ∀ i : Fin k,
      Fintype.card (SPVertex (cs i)) - 2 = Fintype.card (IntVertex (cs i)) := by
    intro i
    change Fintype.card (Bool ⊕ IntVertex (cs i)) - 2 = _
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  simp_rw [h2]
  exact h1

/-- Depth equation for `.edge`. -/
theorem SPTrace.depth_edge : SPTrace.edge.depth = 0 := by rfl

/-- Depth equation for `.series`. -/
theorem SPTrace.depth_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    (SPTrace.series k hk cs).depth = 1 + Finset.univ.sup (fun i ↦ (cs i).depth) := by rfl

/-- Depth equation for `.parallel`. -/
theorem SPTrace.depth_parallel (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    (SPTrace.parallel k hk cs).depth = 1 + Finset.univ.sup (fun i ↦ (cs i).depth) := by rfl

/-- Depth bound for a child of a `.series` node. -/
theorem SPTrace.depth_le_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    (cs i).depth + 1 ≤ (SPTrace.series k hk cs).depth := by
  change (cs i).depth + 1 ≤ 1 + Finset.univ.sup (fun j ↦ (cs j).depth)
  have := Finset.le_sup (f := fun j : Fin k ↦ (cs j).depth) (Finset.mem_univ i)
  omega

/-- Depth bound for a child of a `.parallel` node. -/
theorem SPTrace.depth_le_parallel (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    (cs i).depth + 1 ≤ (SPTrace.parallel k hk cs).depth := by
  change (cs i).depth + 1 ≤ 1 + Finset.univ.sup (fun j ↦ (cs j).depth)
  have := Finset.le_sup (f := fun j : Fin k ↦ (cs j).depth) (Finset.mem_univ i)
  omega

/-- Shortest `(src, dst)` distance equation for `.edge`. -/
theorem SPTrace.spDist_edge : SPTrace.edge.spDist = 1 := by rfl

/-- Shortest `(src, dst)` distance equation for `.series`. -/
theorem SPTrace.spDist_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    (SPTrace.series k hk cs).spDist = ∑ i : Fin k, (cs i).spDist := by rfl

/-- Shortest `(src, dst)` distance lower bound for children of `.parallel`. -/
theorem SPTrace.spDist_parallel_le (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    (SPTrace.parallel k hk cs).spDist ≤ (cs i).spDist :=
  Finset.inf'_le (fun j : Fin k ↦ (cs j).spDist) (Finset.mem_univ i)

/-- Every `.parallel` node has a child attaining `spDist`. -/
theorem SPTrace.exists_spDist_parallel_eq (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    ∃ i : Fin k, (cs i).spDist = (SPTrace.parallel k hk cs).spDist := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin k ↦ (cs j).spDist)
  exact ⟨i, hi.symm⟩

/-- `k ≥ 2` parallel paths of equal length `L ≥ 2` have `(src, dst)` shortest-path distance `L`. -/
theorem parallelPathsTrace_spDist_const (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) :
    (parallelPathsTrace k hk (fun _ ↦ L) (fun _ ↦ hL)).spDist = L := by
  have hchild : ∀ i : Fin k, (pathTrace L hL).spDist = L := fun _ ↦ by
    change ∑ _ : Fin L, (1 : ℕ) = L
    simp
  obtain ⟨i, hi⟩ := SPTrace.exists_spDist_parallel_eq k hk (fun _ ↦ pathTrace L hL)
  exact hi.symm.trans (hchild i)

/-- `seriesEmbed` sends the first child's `src` to the parent `src`. -/
theorem seriesEmbed_src_zero (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    seriesEmbed k hk cs ⟨0, by omega⟩ (src (cs ⟨0, by omega⟩)) = src (.series k hk cs) := by
  simp [seriesEmbed, src]

/-- `seriesEmbed` sends the last child's `dst` to the parent `dst`. -/
theorem seriesEmbed_dst_last (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    seriesEmbed k hk cs ⟨k - 1, by omega⟩ (dst (cs ⟨k - 1, by omega⟩)) =
      dst (.series k hk cs) := by
  have hlast : k - 1 + 1 = k := by omega
  simp [seriesEmbed, dst, hlast]

/-- `seriesEmbed` glues child `i`'s `dst` to child `i + 1`'s `src`. -/
theorem seriesEmbed_dst_eq_src_succ (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (i : ℕ) (hi : i + 1 < k) :
    seriesEmbed k hk cs ⟨i, by omega⟩ (dst (cs ⟨i, by omega⟩)) =
      seriesEmbed k hk cs ⟨i + 1, hi⟩ (src (cs ⟨i + 1, hi⟩)) := by
  have h1 : i + 1 ≠ k := by omega
  simp [seriesEmbed, dst, src, h1]

/-- Every vertex of a `.series` node lies in the image of `seriesEmbed i` for some child `i`. -/
theorem seriesEmbed_surj_exists (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (v : SPVertex (.series k hk cs)) :
    ∃ (i : Fin k) (u : SPVertex (cs i)), seriesEmbed k hk cs i u = v := by
  rcases v with b | (j | ⟨i, x⟩)
  · cases b
    · exact ⟨⟨0, by omega⟩, src _, seriesEmbed_src_zero k hk cs⟩
    · exact ⟨⟨k - 1, by omega⟩, dst _, seriesEmbed_dst_last k hk cs⟩
  · refine ⟨⟨j.1, by omega⟩, dst _, ?_⟩
    have hlt : j.1 + 1 ≠ k := by omega
    simp [seriesEmbed, dst, hlt]
  · exact ⟨i, Sum.inr x, rfl⟩

/-- Distinct children of a `.series` node share at most one vertex; hence no two distinct edges
from distinct children can coincide. -/
theorem seriesEmbed_pair_ne {k : ℕ} {hk : 2 ≤ k} {cs : Fin k → SPTrace}
    {i j : Fin k} (hij : i ≠ j) {u₁ v₁ : SPVertex (cs i)} {u₂ v₂ : SPVertex (cs j)}
    (h1 : u₁ ≠ v₁) :
    s(seriesEmbed k hk cs i u₁, seriesEmbed k hk cs i v₁) ≠
      s(seriesEmbed k hk cs j u₂, seriesEmbed k hk cs j v₂) := by
  have hshare : ∀ (a₁ : SPVertex (cs i)) (a₂ : SPVertex (cs j)),
      seriesEmbed k hk cs i a₁ = seriesEmbed k hk cs j a₂ →
        (i.1 + 1 = j.1 ∧ a₁ = dst (cs i) ∧ a₂ = src (cs j)) ∨
        (j.1 + 1 = i.1 ∧ a₁ = src (cs i) ∧ a₂ = dst (cs j)) := by
    intro a₁ a₂ h
    rcases a₁ with b₁ | x₁ <;> rcases a₂ with b₂ | x₂
    · cases b₁ <;> cases b₂
      · exfalso
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
          simp only [seriesEmbed, hi, hj, ↓reduceDIte] at h
        · exact hij (Fin.ext (by omega))
        · cases h
        · cases h
        · injection h with h'; injection h' with h''
          have hv := congrArg Fin.val h''; dsimp at hv
          exact hij (Fin.ext (by omega))
      · right
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 + 1 = k <;>
          simp only [seriesEmbed, hi, hj, ↓reduceDIte] at h
        · cases h
        · cases h
        · cases h
        · injection h with h'; injection h' with h''
          have hv := congrArg Fin.val h''; dsimp at hv
          exact ⟨by omega, rfl, rfl⟩
      · left
        by_cases hi : i.1 + 1 = k <;> by_cases hj : j.1 = 0 <;>
          simp only [seriesEmbed, hi, hj, ↓reduceDIte] at h
        · cases h
        · cases h
        · cases h
        · injection h with h'; injection h' with h''
          have hv := congrArg Fin.val h''; dsimp at hv
          exact ⟨by omega, rfl, rfl⟩
      · exfalso
        by_cases hi : i.1 + 1 = k <;> by_cases hj : j.1 + 1 = k <;>
          simp only [seriesEmbed, hi, hj, ↓reduceDIte] at h
        · exact hij (Fin.ext (by omega))
        · cases h
        · cases h
        · injection h with h'; injection h' with h''
          have hv := congrArg Fin.val h''; dsimp at hv
          exact hij (Fin.ext (by omega))
    · exfalso; cases b₁ <;> dsimp [seriesEmbed] at h <;> split_ifs at h <;> cases h
    · exfalso; cases b₂ <;> dsimp [seriesEmbed] at h <;> split_ifs at h <;> cases h
    · exfalso
      dsimp [seriesEmbed] at h
      injection h with h1'; injection h1' with h2'
      exact hij (Sigma.mk.inj_iff.mp h2').1
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases hshare u₁ u₂ ha with ⟨h1', hu, _⟩ | ⟨h1', hu, _⟩ <;>
      rcases hshare v₁ v₂ hb with ⟨h2', hv, _⟩ | ⟨h2', hv, _⟩
    · exact h1 (hu.trans hv.symm)
    · omega
    · omega
    · exact h1 (hu.trans hv.symm)
  · rcases hshare u₁ v₂ ha with ⟨h1', hu, _⟩ | ⟨h1', hu, _⟩ <;>
      rcases hshare v₁ u₂ hb with ⟨h2', hv, _⟩ | ⟨h2', hv, _⟩
    · exact h1 (hu.trans hv.symm)
    · omega
    · omega
    · exact h1 (hu.trans hv.symm)

/-- `parallelEmbed` sends child `src` to parent `src`. -/
theorem parallelEmbed_src (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    parallelEmbed k hk cs i (src (cs i)) = src (.parallel k hk cs) := by rfl

/-- `parallelEmbed` sends child `dst` to parent `dst`. -/
theorem parallelEmbed_dst (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k) :
    parallelEmbed k hk cs i (dst (cs i)) = dst (.parallel k hk cs) := by rfl

/-- Every vertex of a `.parallel` node lies in the image of `parallelEmbed i` for some child `i`. -/
theorem parallelEmbed_surj_exists (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (v : SPVertex (.parallel k hk cs)) :
    ∃ (i : Fin k) (u : SPVertex (cs i)), parallelEmbed k hk cs i u = v := by
  rcases v with b | ⟨i, x⟩
  · exact ⟨⟨0, by omega⟩, Sum.inl b, rfl⟩
  · exact ⟨i, Sum.inr x, rfl⟩

/-- Two distinct children of a `.parallel` node can share an edge only if it is `s(src, dst)`. -/
theorem parallelEmbed_pair_eq_imp_src_dst {k : ℕ} {hk : 2 ≤ k} {cs : Fin k → SPTrace}
    {i j : Fin k} (hij : i ≠ j) {u₁ v₁ : SPVertex (cs i)} {u₂ v₂ : SPVertex (cs j)}
    (h1 : u₁ ≠ v₁)
    (heq : s(parallelEmbed k hk cs i u₁, parallelEmbed k hk cs i v₁) =
      s(parallelEmbed k hk cs j u₂, parallelEmbed k hk cs j v₂)) :
    s(u₁, v₁) = s(src (cs i), dst (cs i)) ∧ s(u₂, v₂) = s(src (cs j), dst (cs j)) := by
  have hshare : ∀ (a₁ : SPVertex (cs i)) (a₂ : SPVertex (cs j)),
      parallelEmbed k hk cs i a₁ = parallelEmbed k hk cs j a₂ →
        ∃ b : Bool, a₁ = Sum.inl b ∧ a₂ = Sum.inl b := by
    intro a₁ a₂ h
    rcases a₁ with b₁ | x₁ <;> rcases a₂ with b₂ | x₂ <;> dsimp [parallelEmbed] at h
    · injection h with hb; exact ⟨b₁, rfl, congrArg Sum.inl hb.symm⟩
    · cases h
    · cases h
    · injection h with hs; exact absurd (Sigma.mk.inj_iff.mp hs).1 hij
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨b₁, rfl, rfl⟩ := hshare u₁ u₂ ha
    obtain ⟨b₂, rfl, rfl⟩ := hshare v₁ v₂ hb
    cases b₁ <;> cases b₂
    · exact absurd rfl h1
    · exact ⟨rfl, rfl⟩
    · exact ⟨Sym2.eq_swap, Sym2.eq_swap⟩
    · exact absurd rfl h1
  · obtain ⟨b₁, rfl, rfl⟩ := hshare u₁ v₂ ha
    obtain ⟨b₂, rfl, rfl⟩ := hshare v₁ u₂ hb
    cases b₁ <;> cases b₂
    · exact absurd rfl h1
    · exact ⟨rfl, Sym2.eq_swap⟩
    · exact ⟨Sym2.eq_swap, rfl⟩
    · exact absurd rfl h1

/-- Equation lemma for `endpoints` at `.edge`. -/
theorem endpoints_edge : endpoints .edge () = (src .edge, dst .edge) := by rfl

/-- Equation lemma for `endpoints` at `.series`. -/
theorem endpoints_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k)
    (e : Leaf (cs i)) :
    endpoints (.series k hk cs) ⟨i, e⟩ =
      (seriesEmbed k hk cs i (endpoints (cs i) e).1,
       seriesEmbed k hk cs i (endpoints (cs i) e).2) := by rfl

/-- Equation lemma for `endpoints` at `.parallel`. -/
theorem endpoints_parallel (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k)
    (e : Leaf (cs i)) :
    endpoints (.parallel k hk cs) ⟨i, e⟩ =
      (parallelEmbed k hk cs i (endpoints (cs i) e).1,
       parallelEmbed k hk cs i (endpoints (cs i) e).2) := by rfl

/-- Equation lemma for `leafEdge`. -/
theorem leafEdge_eq (T : SPTrace) (e : Leaf T) :
    leafEdge T e = s((endpoints T e).1, (endpoints T e).2) := by rfl

/-- Adjacency characterization of `baseGraph`. -/
theorem baseGraph_adj (T : SPTrace) (u v : SPVertex T) :
    (baseGraph T).Adj u v ↔ ∃ e : Leaf T, leafEdge T e = s(u, v) := Iff.rfl

/-- Adjacency characterization of `keptGraph`. -/
theorem keptGraph_adj (T : SPTrace) (F : Leaf T → Bool) (u v : SPVertex T) :
    (keptGraph T F).Adj u v ↔ ∃ e : Leaf T, F e = true ∧ leafEdge T e = s(u, v) := Iff.rfl

end SeriesParallelTrace

end Papers.arxiv_2505_21433
