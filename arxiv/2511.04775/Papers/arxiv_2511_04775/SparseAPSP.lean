module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.GraphTools
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Additive $+2k$-Approximate APSP (Dor–Halperin–Zwick)

Self-contained deterministic formalization of the Dor–Halperin–Zwick sparse additive $+2k$-APSP
algorithm and its bounded-degree corollary used throughout `arXiv:2511.04775`:

* **Lemma 2.1** (`lem:sparse`, `main.tex:311-315`): $+2k$-approximate APSP on an $n$-node $m$-edge
  unweighted undirected graph in $\widetilde{O}(n^{2 - 1/(k+1)} \max(m, n)^{1/(k+1)})$ time.
* **Corollary 2.2** (`cor:sparse`, `main.tex:319-322`): $+2k$-approximate APSP for pairs whose
  shortest path uses only vertices of degree at most $d$, in $\widetilde{O}(n^2 d^{1/(k+1)})$ time.

## Main definitions

* `Papers.arxiv_2511_04775.runOnFinset`: run a vertex-indexed `GraphProg` only on a subset `S`.
* `Papers.arxiv_2511_04775.dhzSparseProg`: deterministic Dor–Halperin–Zwick $+2k$-APSP program.
* `Papers.arxiv_2511_04775.corSparseProg`: bounded-degree $+2k$-APSP program on $E_{\le d}$.

## Main results

* `Papers.arxiv_2511_04775.walk_split_last`: split any walk at the last vertex satisfying `P`.
* `Papers.arxiv_2511_04775.dijkstraInstanceOfEdges_dist_le_of_walk_tail`: upper bound Dijkstra
  distances along walks whose tail vertices satisfy `Q`.
* `Papers.arxiv_2511_04775.lem_sparse`: Lemma 2.1 (`lem:sparse`).
* `Papers.arxiv_2511_04775.cor_sparse`: Corollary 2.2 (`cor:sparse`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Reusable walk-splitting, tail-walk Dijkstra, and subset-execution helpers -/

section WalkAndSubsetHelpers

/-- Split any walk `p` in `G` at the last vertex on `p` satisfying `P`: either no vertex on `p`
satisfies `P`, or `p` splits into `p₁ : G.Walk u w` and `p₂ : G.Walk w v` with `P w`,
`∀ x ∈ p₂.support.tail, ¬ P x`, `p₁.length + p₂.length = p.length`, and both supports contained in
`p.support`. -/
theorem walk_split_last {V : Type*} (G : SimpleGraph V) (P : V → Prop) :
    ∀ {u v : V} (p : G.Walk u v),
      (∀ x ∈ p.support, ¬ P x) ∨
      ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        P w ∧ (∀ x ∈ p₂.support.tail, ¬ P x) ∧ p₁.append p₂ = p
  | u, _, .nil => by
    classical
    by_cases hPu : P u
    · exact Or.inr ⟨u, .nil, .nil, hPu, by simp, rfl⟩
    · exact Or.inl fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hPu
  | u, v, .cons hadj q => by
    classical
    rcases walk_split_last G P q with hnone | ⟨w, q₁, q₂, hPw, htail, happ⟩
    · by_cases hPu : P u
      · refine Or.inr ⟨u, .nil, .cons hadj q, hPu, ?_, rfl⟩
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
        exact hnone x hx
      · refine Or.inl fun x hx => ?_
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxq
        · exact hPu
        · exact hnone x hxq
    · exact Or.inr ⟨w, .cons hadj q₁, q₂, hPw, htail, by simp [happ]⟩

/-- If every `H`-edge `(a, b)` with `Q b` appears with weight `1` in `edges`, then any `H`-walk
whose tail vertices all satisfy `Q` gives a Dijkstra distance bound `≤ p.length`. -/
theorem dijkstraInstanceOfEdges_dist_le_of_walk_tail {n : ℕ} (src : Fin n)
    (edges : List (Fin n × Fin n × ℕ)) (H : SimpleGraph (Fin n)) (Q : Fin n → Prop)
    (hH : ∀ a b : Fin n, H.Adj a b → Q b → (a, b, 1) ∈ edges) :
    ∀ {u v : Fin n} (p : H.Walk u v), (∀ x ∈ p.support.tail, Q x) →
      (dijkstraInstanceOfEdges n src edges).dist u v ≤ p.length
  | u, _, .nil, _ => by
    let I := dijkstraInstanceOfEdges n src edges
    let u' : I.Vertex := u
    change (⨅ q : Quiver.Path (V := I.Vertex) u' u', q.addWeight I.arrowWeight) ≤ 0
    exact iInf_le_of_le Quiver.Path.nil (by rw [Quiver.Path.addWeight_nil])
  | a, v, .cons (v := b) hadj q, htail => by
    have hQb : Q b := htail b (by
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.start_mem_support q)
    have hstep : (dijkstraInstanceOfEdges n src edges).dist a b ≤ 1 :=
      dijkstraInstanceOfEdges_dist_le_of_mem src edges (hH a b hadj hQb)
    have hqtail : ∀ x ∈ q.support.tail, Q x := fun x hx =>
      htail x (by
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail hx)
    have ih := dijkstraInstanceOfEdges_dist_le_of_walk_tail src edges H Q hH q hqtail
    calc (dijkstraInstanceOfEdges n src edges).dist a v
        ≤ (dijkstraInstanceOfEdges n src edges).dist a b +
            (dijkstraInstanceOfEdges n src edges).dist b v := dijkstra_dist_trans _ _ _ _
      _ ≤ (1 : ℕ∞) + q.length := add_le_add hstep ih
      _ = ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) := by
          simp [SimpleGraph.Walk.length_cons, add_comm]

/-- If `H.edist u v ≠ ⊤`, there exists an `H`-walk from `u` to `v` of exact length `H.edist u v`. -/
theorem exists_walk_of_edist_ne_top {V : Type*} (H : SimpleGraph V) {u v : V}
    (h : H.edist u v ≠ ⊤) :
    ∃ p : H.Walk u v, (p.length : ℕ∞) = H.edist u v := by
  have hS : (Set.range fun q : H.Walk u v => q.length).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hnone : IsEmpty (H.Walk u v) := ⟨fun q =>
      Set.eq_empty_iff_forall_notMem.mp hempty q.length ⟨q, rfl⟩⟩
    have htop : H.edist u v = ⊤ := by
      rw [SimpleGraph.edist_eq_sInf]
      have : (Set.range fun p : H.Walk u v => (p.length : ℕ∞)) = ∅ := Set.range_eq_empty _
      rw [this, sInf_empty]
    exact h htop
  obtain ⟨p, hp⟩ := Nat.sInf_mem hS
  dsimp only at hp
  refine ⟨p, le_antisymm ?_ (H.edist_le p)⟩
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨q, rfl⟩
  have hle : p.length ≤ q.length := by
    rw [hp]
    exact Nat.sInf_le ⟨q, rfl⟩
  exact Nat.cast_le.mpr hle

/-- Execute `f u` only for `u ∈ S`, returning `fun _ => ⊤` with zero cost for `u ∉ S`. -/
@[expose] def runOnFinset {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → GraphProg n (Fin n → ℕ∞)) : GraphProg n (Fin n → Fin n → ℕ∞) :=
  runAllFin fun u => if u ∈ S then f u else pure (fun _ => ⊤)

theorem eval_runOnFinset_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (f : Fin n → GraphProg n (Fin n → ℕ∞)) {u : Fin n} (hu : u ∈ S) :
    (runOnFinset S f).eval (graphOracle G) u = (f u).eval (graphOracle G) := by
  simp only [runOnFinset, eval_runAllFin, ite_eq_left hu]

theorem cost_runOnFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (f : Fin n → GraphProg n (Fin n → ℕ∞)) :
    (runOnFinset S f).cost (graphOracle G) (graphWeight G) =
      ∑ u ∈ S, (f u).cost (graphOracle G) (graphWeight G) := by
  simp only [runOnFinset, cost_runAllFin]
  simp_rw [apply_ite (FreeM.cost (graphOracle G) (graphWeight G)), FreeM.cost_pure]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun u : Fin n => u ∈ S) = S := by ext u; simp
  rw [hfilt]

end WalkAndSubsetHelpers

/-! ### Generic adjacency-list edge helpers for subgraphs -/

section AdjGraphHelpers

private theorem length_adj_eq_degree {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (u : Fin n) :
    (adj u).length = H.degree u := by
  rw [← (adj u).toFinset_card_of_nodup (hnodup u), ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [hadj, SimpleGraph.mem_neighborFinset]

private theorem dijkstra_fullGraphEdges_eq_edist_of_adj {n : ℕ} (H : SimpleGraph (Fin n))
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v) (src u : Fin n) :
    (dijkstraInstanceOfEdges n src (fullGraphEdges n adj)).dist src u = H.edist src u := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    exact dijkstraInstanceOfEdges_dist_le_of_walk src _ H
      (fun a b hab => (mem_fullGraphEdges_of_adj H adj hadj a b 1).mpr ⟨rfl, hab⟩) p
  · refine edist_le_dijkstraInstanceOfEdges_dist H src _ (fun e he => ?_) src u
    rcases e with ⟨a, b, w⟩
    obtain ⟨rfl, hab⟩ := (mem_fullGraphEdges_of_adj H adj hadj a b w).mp he
    exact edist_le_one_of_adj hab

end AdjGraphHelpers

/-! ### Core Dor–Halperin–Zwick staged hitting-set and Dijkstra loop -/

section DHZCore

/-- Degree threshold for stage `j` (`0 ≤ j < k`) of the Dor–Halperin–Zwick $+2k$-APSP algorithm:
`⌈(m' / n) ^ ((k - j) / (k + 1))⌉`. -/
private noncomputable def dhzThresh (n m' k j : ℕ) : ℕ :=
  Nat.ceil (((m' : ℝ) / (n : ℝ)) ^ (((k - j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))

private theorem dhzThresh_bounds {n m' k j : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m') (hmn : m' ≤ n * n)
    (hjk : j < k) :
    let r : ℝ := (m' : ℝ) / (n : ℝ)
    let α : ℝ := ((k - j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    1 ≤ dhzThresh n m' k j ∧ dhzThresh n m' k j ≤ n ∧
    r ^ α ≤ (dhzThresh n m' k j : ℝ) ∧ (dhzThresh n m' k j : ℝ) ≤ 2 * r ^ α := by
  intro r α
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : 1 ≤ r := (one_le_div hn0).mpr (by exact_mod_cast hnm)
  have hrn : r ≤ n := (div_le_iff₀ hn0).mpr (by exact_mod_cast hmn)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    exact_mod_cast (by omega : k - j ≤ k + 1)
  have hrpow1 : 1 ≤ r ^ α := Real.one_le_rpow hr1 hα0
  have hrpown : r ^ α ≤ n := by
    calc r ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hrn hα0
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hα1
      _ = n := Real.rpow_one _
  have hceil_ge : r ^ α ≤ (dhzThresh n m' k j : ℝ) := Nat.le_ceil (r ^ α)
  have hceil_lt : (dhzThresh n m' k j : ℝ) < r ^ α + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, Nat.ceil_le.mpr hrpown, hceil_ge, by linarith⟩
  have h1R : (1 : ℝ) ≤ (dhzThresh n m' k j : ℝ) := hrpow1.trans hceil_ge
  exact_mod_cast h1R

private theorem log_le_natLog_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hltR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.log_le_log (by exact_mod_cast hn) hltR.le
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmono : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hmonoR : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hmono 1
  have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := hlog
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hnn
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_one _
    _ ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := hmonoR

/-- Staged Dor–Halperin–Zwick loop on an explicit adjacency list `adj`:
stage `0` runs exact Dijkstra from the smallest hitting set `D_0` (or `Finset.univ` if `k = 0`);
stage `s + 1` runs sparse Dijkstra from `D_{s+1}` (or `Finset.univ` if `s + 1 = k`) using low-degree
edges `< dhzThresh n m' k s`, hitting-set edges into `D_s`, and shortcut edges from `u` to `D_s`. -/
private noncomputable def dhzLoop (n m' k : ℕ) (adj : Fin n → List (Fin n)) :
    ℕ → GraphProg n (Finset (Fin n) × (Fin n → Fin n → ℕ∞))
  | 0 =>
    if k = 0 then do
      let edges := fullGraphEdges n adj
      let d ← runAllFin fun u => FreeM.lift (.dijkstra n u edges)
      pure (Finset.univ, d)
    else do
      GraphProg.charge (n * n + 1)
      let D0 := detHittingSetOnAdj n (dhzThresh n m' k 0) adj
      let edges := fullGraphEdges n adj
      let d ← runOnFinset D0 fun u => FreeM.lift (.dijkstra n u edges)
      pure (D0, d)
  | s + 1 => do
    let prev ← dhzLoop n m' k adj s
    let Dprev := prev.1
    let dprev := prev.2
    let thPrev := dhzThresh n m' k s
    let Dcur ← (if s + 1 < k then
        GraphProg.charge (n * n + 1) >>= fun _ =>
          pure (detHittingSetOnAdj n (dhzThresh n m' k (s + 1)) adj)
      else
        pure Finset.univ)
    let lowE := lowDegEdges n (fun v => (adj v).length) adj (thPrev - 1)
    let hitE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun x =>
      if thPrev ≤ (adj x).length then
        ((adj x).find? fun w => decide (w ∈ Dprev)).map fun w => (w, x, 1)
      else none
    let dcur ← runOnFinset Dcur fun u =>
      let shortE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun w =>
        if w ∈ Dprev ∧ dprev w u ≠ ⊤ then some (u, w, (dprev w u).toNat) else none
      FreeM.lift (.dijkstra n u (shortE ++ hitE ++ lowE))
    pure (Dcur, dcur)

private theorem dhzLoop_spec {n m' k : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (adj : Fin n → List (Fin n)) (hnodup : ∀ u, (adj u).Nodup)
    (hadj : ∀ u v, v ∈ adj u ↔ H.Adj u v)
    (hn : 1 ≤ n) (hnm : n ≤ m') (hmn : m' ≤ n * n) (hEm : H.edgeFinset.card ≤ m') :
    ∀ s ≤ k,
      let res := (dhzLoop n m' k adj s).eval (graphOracle G)
      let r : ℝ := (m' : ℝ) / (n : ℝ)
      let L : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
      res.1 = (if s < k then detHittingSetOnAdj n (dhzThresh n m' k s) adj else Finset.univ) ∧
      (∀ u ∈ res.1, ∀ v : Fin n, H.edist u v ≤ res.2 u v ∧ res.2 u v ≤ H.edist u v + 2 * s) ∧
      ((((dhzLoop n m' k adj s).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        26 * ((s + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2) := by
  classical
  set r : ℝ := (m' : ℝ) / (n : ℝ)
  set L : ℝ := (Nat.log 2 (n + 2) + 1 : ℝ)
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr1 : 1 ≤ r := (one_le_div hn0).mpr (by exact_mod_cast hnm)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
  have hrpow_ge1 : 1 ≤ r ^ (1 / ((k + 1 : ℕ) : ℝ)) := Real.one_le_rpow hr1 (by positivity)
  intro s
  induction s with
  | zero =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      simp only [dhzLoop, ↓reduceIte, lt_self_iff_false, FreeM.eval_bind, FreeM.eval_pure,
        eval_runAllFin, FreeM.eval_lift, graphOracle_dijkstra, Nat.cast_zero, mul_zero, add_zero]
      refine ⟨trivial, fun u _ v => ?_, ?_⟩
      · rw [dijkstra_fullGraphEdges_eq_edist_of_adj H adj hadj u v]
        exact ⟨le_rfl, le_rfl⟩
      · simp only [FreeM.cost_bind, FreeM.cost_pure, cost_runAllFin, FreeM.cost_lift,
          graphWeight_dijkstra, add_zero, fullGraphEdges_length_of_adj H adj hnodup hadj]
        have hsum_cost : (∑ _u : Fin n,
            ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1))) =
            n * ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1)) := by
          simp [Finset.sum_const, Fintype.card_fin]
        rw [hsum_cost]
        have hcost_nat : n * ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1)) ≤
            4 * n * m' * (Nat.log 2 (n + 2) + 1) := by
          have h2 : n + 2 * H.edgeFinset.card + 1 ≤ 4 * m' := by omega
          have h1 : (n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1) ≤
              4 * m' * (Nat.log 2 (n + 2) + 1) := Nat.mul_le_mul_right _ h2
          nlinarith
        have hcostR : ((n * ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1)) : ℕ) : ℝ)
            ≤ 4 * (n : ℝ) * (m' : ℝ) * L := by
          have := (Nat.cast_le (α := ℝ)).mpr hcost_nat
          push_cast at this
          simpa [L] using this
        have hr1_eq : 26 * ((0 + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * r ^ (1 / ((0 + 1 : ℕ) : ℝ)) =
            26 * (n : ℝ) * (m' : ℝ) := by
          have : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
          rw [this, Real.rpow_one]
          dsimp only [r]
          push_cast
          field_simp
        rw [hr1_eq]
        have hLle : L ≤ L ^ 2 := by nlinarith
        have hnm_nn : 0 ≤ (n : ℝ) * (m' : ℝ) := by positivity
        nlinarith
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      simp only [dhzLoop, ite_eq_right hk0, ite_eq_left hkpos, FreeM.eval_bind, FreeM.eval_pure,
        Nat.cast_zero, mul_zero, add_zero]
      set D0 := detHittingSetOnAdj n (dhzThresh n m' k 0) adj
      refine ⟨trivial, fun u hu v => ?_, ?_⟩
      · rw [eval_runOnFinset_of_mem G D0 _ hu]
        simp only [FreeM.eval_lift, graphOracle_dijkstra]
        rw [dijkstra_fullGraphEdges_eq_edist_of_adj H adj hadj u v]
        exact ⟨le_rfl, le_rfl⟩
      · simp only [FreeM.cost_bind, FreeM.cost_pure, cost_graphCharge, FreeM.cost_lift,
          graphWeight_dijkstra, cost_runOnFinset, add_zero,
          fullGraphEdges_length_of_adj H adj hnodup hadj]
        have hsum_cost : (∑ _u ∈ D0,
            ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1))) =
            D0.card * ((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1)) := by
          simp [Finset.sum_const]
        rw [hsum_cost]
        have htb := dhzThresh_bounds hn hnm hmn hkpos
        have hspec := detHittingSetOnAdj_spec H adj hnodup hadj htb.1 htb.2.1
        set th0 := dhzThresh n m' k 0
        have hth0_pos : (0 : ℝ) < th0 := by exact_mod_cast htb.1
        have hD0_card : (D0.card : ℝ) ≤ 2 * ((n : ℝ) / (th0 : ℝ)) * L := by
          have h1 : (D0.card : ℝ) ≤ ((⌊((n : ℝ) / th0) * Real.log n⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast hspec.2
          have hfl : (⌊((n : ℝ) / th0) * Real.log n⌋₊ : ℝ) ≤ ((n : ℝ) / th0) * Real.log n :=
            Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg hn1R))
          have hlog := log_le_natLog_add_one hn
          have hnd1 : 1 ≤ (n : ℝ) / th0 := (one_le_div hth0_pos).mpr (by exact_mod_cast htb.2.1)
          have hndL : 1 ≤ ((n : ℝ) / th0) * L := by nlinarith
          have h2 : ((n : ℝ) / th0) * Real.log n ≤ ((n : ℝ) / th0) * L :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          push_cast at h1
          linarith
        have hD0_rpow : (D0.card : ℝ) ≤
            2 * ((n : ℝ) / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L := by
          have hrp_pos : 0 < r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by positivity
          have hdiv : (n : ℝ) / th0 ≤ (n : ℝ) / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hn0.le hrp_pos htb.2.2.1
          nlinarith
        have hper : (((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
            4 * (m' : ℝ) * L := by
          have hnat : (n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1) ≤
              4 * m' * (Nat.log 2 (n + 2) + 1) := by
            have h2 : n + 2 * H.edgeFinset.card + 1 ≤ 4 * m' := by omega
            exact Nat.mul_le_mul_right _ h2
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this
          simpa [L] using this
        have hprod : (D0.card : ℝ) *
            (((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
            8 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by
          have hm'_eq : (m' : ℝ) = (n : ℝ) * r := by dsimp only [r]; field_simp
          have hr_div : r / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
              r ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
            calc r / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
                = r ^ (1 : ℝ) / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
                    rw [Real.rpow_one]
              _ = r ^ ((1 : ℝ) - ((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
                    (Real.rpow_sub (by linarith : (0 : ℝ) < r) _ _).symm
              _ = r ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
                    congr 1
                    have : ((k - 0 : ℕ) : ℝ) = (k : ℝ) := by simp
                    rw [this]; push_cast; field_simp; ring
          calc (D0.card : ℝ) *
                (((n + 2 * H.edgeFinset.card + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)
              ≤ (2 * ((n : ℝ) / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L) *
                  (4 * (m' : ℝ) * L) :=
                mul_le_mul hD0_rpow hper (Nat.cast_nonneg _) (by positivity)
            _ = 8 * (n : ℝ) ^ 2 * (r / r ^ (((k - 0 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L ^ 2 := by
                rw [hm'_eq]; ring
            _ = 8 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by rw [hr_div]
        have hchg : ((n * n + 1 : ℕ) : ℝ) ≤
            2 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by
          have h1 : ((n * n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
            push_cast
            have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith
          have h2 : (1 : ℝ) ≤ r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by nlinarith
          nlinarith
        have h01 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [Nat.cast_add, Nat.cast_mul, h01]
        linarith
  | succ s ih =>
    intro hsk
    have hsk_lt : s < k := by omega
    obtain ⟨hDprev_eq, hdprev_spec, hcost_prev⟩ := ih (by omega)
    set prev := (dhzLoop n m' k adj s).eval (graphOracle G)
    set Dprev := prev.1
    set dprev := prev.2
    set thPrev := dhzThresh n m' k s
    have htbPrev := dhzThresh_bounds hn hnm hmn hsk_lt
    have hDprev_hit : IsHittingSet H thPrev Dprev := by
      rw [hDprev_eq, ite_eq_left hsk_lt]
      exact (detHittingSetOnAdj_spec H adj hnodup hadj htbPrev.1 htbPrev.2.1).1
    set Dcur : Finset (Fin n) :=
      if s + 1 < k then detHittingSetOnAdj n (dhzThresh n m' k (s + 1)) adj else Finset.univ
    set lowE := lowDegEdges n (fun v => (adj v).length) adj (thPrev - 1)
    set hitE : List (Fin n × Fin n × ℕ) := (List.finRange n).filterMap fun x =>
      if thPrev ≤ (adj x).length then
        ((adj x).find? fun w => decide (w ∈ Dprev)).map fun w => (w, x, 1)
      else none
    set shortE : Fin n → List (Fin n × Fin n × ℕ) := fun u =>
      (List.finRange n).filterMap fun w =>
        if w ∈ Dprev ∧ dprev w u ≠ ⊤ then some (u, w, (dprev w u).toNat) else none
    set DcurProg : GraphProg n (Finset (Fin n)) :=
      if s + 1 < k then
        GraphProg.charge (n * n + 1) >>= fun _ =>
          pure (detHittingSetOnAdj n (dhzThresh n m' k (s + 1)) adj)
      else pure Finset.univ
    have hDcur_eval : DcurProg.eval (graphOracle G) = Dcur := by
      dsimp only [DcurProg, Dcur]
      split_ifs <;> simp
    have hres_eval : (dhzLoop n m' k adj (s + 1)).eval (graphOracle G) =
        (Dcur, (runOnFinset Dcur fun u =>
          FreeM.lift (.dijkstra n u (shortE u ++ hitE ++ lowE))).eval (graphOracle G)) := by
      simp only [dhzLoop, FreeM.eval_bind, FreeM.eval_pure]
      change (DcurProg.eval (graphOracle G),
        (runOnFinset (DcurProg.eval (graphOracle G)) fun u =>
          FreeM.lift (.dijkstra n u (shortE u ++ hitE ++ lowE))).eval (graphOracle G)) = _
      rw [hDcur_eval]
    refine ⟨by rw [hres_eval], ?_, ?_⟩
    · rw [hres_eval]
      intro u hu v
      dsimp only
      rw [eval_runOnFinset_of_mem G Dcur _ hu]
      simp only [FreeM.eval_lift, graphOracle_dijkstra]
      set edges := shortE u ++ hitE ++ lowE
      constructor
      · -- Lower bound: every edge in `shortE u ++ hitE ++ lowE` dominates `H.edist`.
        refine edist_le_dijkstraInstanceOfEdges_dist H u edges (fun e he => ?_) u v
        rcases e with ⟨a, b, w⟩
        simp only [edges, List.mem_append] at he
        rcases he with (he | he) | he
        · simp only [shortE, List.mem_filterMap, List.mem_finRange, true_and] at he
          obtain ⟨y, hy⟩ := he
          split_ifs at hy with hcond
          have hpair := Option.some.inj hy
          rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
          rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
          have hlb := (hdprev_spec y hcond.1 u).1
          rw [SimpleGraph.edist_comm]
          exact hlb.trans_eq (ENat.natCast_toNat hcond.2).symm
        · simp only [hitE, List.mem_filterMap, List.mem_finRange, true_and] at he
          obtain ⟨x, hx⟩ := he
          split_ifs at hx with hdeg
          obtain ⟨y, hyfind, hpair⟩ := Option.map_eq_some_iff.mp hx
          rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
          rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
          have hyadj : y ∈ adj x := List.mem_of_find?_eq_some hyfind
          exact edist_le_one_of_adj ((hadj x y).mp hyadj).symm
        · obtain ⟨rfl, hab, _⟩ :=
            (mem_lowDegEdges_of_adj H adj hnodup hadj (thPrev - 1) a b w).mp he
          exact edist_le_one_of_adj hab
      · -- Upper bound: split a shortest `H`-walk at the last vertex of degree `≥ thPrev`.
        by_cases htop : H.edist u v = ⊤
        · rw [htop]; exact le_top
        obtain ⟨p, hp_len⟩ := exists_walk_of_edist_ne_top H htop
        have hlow_mem : ∀ a b : Fin n, H.Adj a b → H.degree b < thPrev → (a, b, 1) ∈ edges := by
          intro a b hab hdeg
          have hmem_low : (a, b, 1) ∈ lowE :=
            (mem_lowDegEdges_of_adj H adj hnodup hadj (thPrev - 1) a b 1).mpr
              ⟨rfl, hab, Or.inr (by omega)⟩
          exact List.mem_append_right _ hmem_low
        rcases walk_split_last H (fun x => thPrev ≤ H.degree x) p with
            hnone | ⟨w, p₁, p₂, hdegw, htail, happ⟩
        · have hdist := dijkstraInstanceOfEdges_dist_le_of_walk_tail u edges H
            (fun x => H.degree x < thPrev) hlow_mem p
            (fun x hx => Nat.lt_of_not_ge (hnone x (List.mem_of_mem_tail hx)))
          rw [← hp_len]
          exact hdist.trans (le_self_add)
        · have hplen : p₁.length + p₂.length = p.length := by
            rw [← SimpleGraph.Walk.length_append, happ]
          obtain ⟨y, hyD, hwy⟩ := hDprev_hit w hdegw
          have hex : ∃ y' ∈ adj w, decide (y' ∈ Dprev) = true :=
            ⟨y, (hadj w y).mpr hwy, decide_eq_true hyD⟩
          obtain ⟨y₀, hy₀_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
          have hy₀_mem : y₀ ∈ adj w := List.mem_of_find?_eq_some hy₀_find
          have hy₀_D : y₀ ∈ Dprev :=
            of_decide_eq_true (List.find?_some (p := fun w => decide (w ∈ Dprev)) hy₀_find)
          have hy₀_adj : H.Adj w y₀ := (hadj w y₀).mp hy₀_mem
          have hhit_mem : (y₀, w, 1) ∈ edges := by
            have hmem : (y₀, w, 1) ∈ hitE := by
              simp only [hitE, List.mem_filterMap, List.mem_finRange, true_and]
              refine ⟨w, ?_⟩
              rw [length_adj_eq_degree H adj hnodup hadj w, ite_eq_left hdegw, hy₀_find]
              rfl
            exact List.mem_append_left _ (List.mem_append_right _ hmem)
          have hed_y0_u : H.edist y₀ u ≤ (p₁.length : ℕ∞) + 1 := by
            calc H.edist y₀ u ≤ H.edist y₀ w + H.edist w u := SimpleGraph.edist_triangle
              _ ≤ 1 + (p₁.length : ℕ∞) := by
                  rw [SimpleGraph.edist_comm (u := w) (v := u)]
                  exact add_le_add (edist_le_one_of_adj hy₀_adj.symm) (H.edist_le p₁)
              _ = (p₁.length : ℕ∞) + 1 := add_comm _ _
          have hdprev_le : dprev y₀ u ≤ (p₁.length : ℕ∞) + 1 + 2 * s := by
            calc dprev y₀ u ≤ H.edist y₀ u + 2 * s := (hdprev_spec y₀ hy₀_D u).2
              _ ≤ ((p₁.length : ℕ∞) + 1) + 2 * s := add_le_add hed_y0_u le_rfl
          have hdprev_ne_top : dprev y₀ u ≠ ⊤ := by
            intro hEq
            rw [hEq] at hdprev_le
            have hfin : ((p₁.length + 1 + 2 * s : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
            have htop_le : (⊤ : ℕ∞) ≤ ((p₁.length + 1 + 2 * s : ℕ) : ℕ∞) := by
              simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hdprev_le
            exact hfin (top_le_iff.mp htop_le)
          have hshort_mem : (u, y₀, (dprev y₀ u).toNat) ∈ edges := by
            have hmem : (u, y₀, (dprev y₀ u).toNat) ∈ shortE u := by
              simp only [shortE, List.mem_filterMap, List.mem_finRange, true_and]
              exact ⟨y₀, by rw [ite_eq_left ⟨hy₀_D, hdprev_ne_top⟩]⟩
            exact List.mem_append_left _ (List.mem_append_left _ hmem)
          have hd1 : (dijkstraInstanceOfEdges n u edges).dist u y₀ ≤ dprev y₀ u := by
            rw [← ENat.natCast_toNat hdprev_ne_top]
            exact dijkstraInstanceOfEdges_dist_le_of_mem u edges hshort_mem
          have hd2 : (dijkstraInstanceOfEdges n u edges).dist y₀ w ≤ 1 :=
            dijkstraInstanceOfEdges_dist_le_of_mem u edges hhit_mem
          have hd3 : (dijkstraInstanceOfEdges n u edges).dist w v ≤ p₂.length :=
            dijkstraInstanceOfEdges_dist_le_of_walk_tail u edges H
              (fun x => H.degree x < thPrev) hlow_mem p₂
              (fun x hx => Nat.lt_of_not_ge (htail x hx))
          calc (dijkstraInstanceOfEdges n u edges).dist u v
              ≤ (dijkstraInstanceOfEdges n u edges).dist u y₀ +
                  (dijkstraInstanceOfEdges n u edges).dist y₀ v := dijkstra_dist_trans _ _ _ _
            _ ≤ (dijkstraInstanceOfEdges n u edges).dist u y₀ +
                  ((dijkstraInstanceOfEdges n u edges).dist y₀ w +
                    (dijkstraInstanceOfEdges n u edges).dist w v) :=
                add_le_add le_rfl (dijkstra_dist_trans _ _ _ _)
            _ ≤ dprev y₀ u + (1 + (p₂.length : ℕ∞)) :=
                add_le_add hd1 (add_le_add hd2 hd3)
            _ ≤ ((p₁.length : ℕ∞) + 1 + 2 * s) + (1 + (p₂.length : ℕ∞)) :=
                add_le_add hdprev_le le_rfl
            _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) + 2 * ((s + 1 : ℕ) : ℕ∞) := by
                push_cast; ring
            _ = H.edist u v + 2 * ((s + 1 : ℕ) : ℕ∞) := by rw [hplen, hp_len]
    · -- Cost bound for stage `s + 1`.
      simp only [dhzLoop, FreeM.cost_bind, FreeM.cost_pure, add_zero]
      have hDcur_cost : DcurProg.cost (graphOracle G) (graphWeight G) ≤ n * n + 1 := by
        dsimp only [DcurProg]
        split_ifs <;> simp [cost_graphCharge]
      have hrun_cost : ((runOnFinset (DcurProg.eval (graphOracle G)) fun u =>
          FreeM.lift (.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
            (graphOracle G) (graphWeight G)) ≤
          Dcur.card * ((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1)) := by
        rw [hDcur_eval, cost_runOnFinset]
        calc ∑ u ∈ Dcur,
              (FreeM.lift (GraphOp.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
                (graphOracle G) (graphWeight G)
            ≤ ∑ _u ∈ Dcur, ((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              simp only [FreeM.cost_lift, graphWeight_dijkstra, List.length_append]
              have hlen_short : (shortE u).length ≤ n := by
                calc (shortE u).length ≤ (List.finRange n).length := List.length_filterMap_le _ _
                  _ = n := List.length_finRange
              have hlen_hit : hitE.length ≤ n := by
                calc hitE.length ≤ (List.finRange n).length := List.length_filterMap_le _ _
                  _ = n := List.length_finRange
              have hlen_low : lowE.length ≤ 2 * n * thPrev :=
                (lowDegEdges_length_le_of_adj H adj hnodup hadj (thPrev - 1)).trans
                  (Nat.mul_le_mul_left (2 * n) (Nat.sub_le thPrev 1))
              have htot : n + ((shortE u).length + hitE.length + lowE.length) + 1 ≤
                  2 * n * thPrev + 3 * n + 1 := by omega
              exact Nat.mul_le_mul_right _ htot
          _ = Dcur.card * ((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1)) := by
              simp [Finset.sum_const]
      have hDcur_card : (Dcur.card : ℝ) ≤
          2 * ((n : ℝ) / r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L := by
        dsimp only [Dcur]
        by_cases hlt : s + 1 < k
        · rw [ite_eq_left hlt]
          have htbCur := dhzThresh_bounds hn hnm hmn hlt
          have hspecCur := detHittingSetOnAdj_spec H adj hnodup hadj htbCur.1 htbCur.2.1
          set thCur := dhzThresh n m' k (s + 1)
          have hthCur_pos : (0 : ℝ) < thCur := by exact_mod_cast htbCur.1
          have h1 : ((detHittingSetOnAdj n thCur adj).card : ℝ) ≤
              ((⌊((n : ℝ) / thCur) * Real.log n⌋₊ + 1 : ℕ) : ℝ) := by
            exact_mod_cast hspecCur.2
          have hfl : (⌊((n : ℝ) / thCur) * Real.log n⌋₊ : ℝ) ≤ ((n : ℝ) / thCur) * Real.log n :=
            Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn)))
          have hlog := log_le_natLog_add_one hn
          have hnd1 : 1 ≤ (n : ℝ) / thCur :=
            (one_le_div hthCur_pos).mpr (by exact_mod_cast htbCur.2.1)
          have h2 : ((n : ℝ) / thCur) * Real.log n ≤ ((n : ℝ) / thCur) * L :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          have hndL : 1 ≤ ((n : ℝ) / thCur) * L := by nlinarith
          have hcard1 : ((detHittingSetOnAdj n thCur adj).card : ℝ) ≤
              2 * ((n : ℝ) / thCur) * L := by
            push_cast at h1; linarith
          have hrp_pos : 0 < r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by positivity
          have hdiv : (n : ℝ) / thCur ≤
              (n : ℝ) / r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hn0.le hrp_pos htbCur.2.2.1
          nlinarith
        · rw [ite_eq_right hlt]
          have hks : k - (s + 1) = 0 := by omega
          rw [hks]
          simp only [Nat.cast_zero, zero_div, Real.rpow_zero, div_one, Finset.card_univ,
            Fintype.card_fin]
          nlinarith
      have hper_le : (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
          12 * (n : ℝ) * r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * L := by
        have hnat : (2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) ≤
            6 * n * thPrev * (Nat.log 2 (n + 2) + 1) := by
          have h1 : 1 ≤ thPrev := htbPrev.1
          have h2 : 2 * n * thPrev + 3 * n + 1 ≤ 6 * n * thPrev := by nlinarith
          exact Nat.mul_le_mul_right _ h2
        have hR : (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
            6 * (n : ℝ) * (thPrev : ℝ) * L := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this
          simpa [L] using this
        have hth := htbPrev.2.2.2
        have hnn : 0 ≤ 6 * (n : ℝ) * L := by positivity
        calc (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)
            ≤ 6 * (n : ℝ) * (thPrev : ℝ) * L := hR
          _ = (6 * (n : ℝ) * L) * (thPrev : ℝ) := by ring
          _ ≤ (6 * (n : ℝ) * L) * (2 * r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hth hnn
          _ = 12 * (n : ℝ) * r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * L := by ring
      have hprod : (Dcur.card : ℝ) *
          (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) ≤
          24 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by
        have hr_ratio : r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
            r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
            r ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub (by linarith : (0 : ℝ) < r)]
          congr 1
          have hsub : ((k - s : ℕ) : ℝ) - ((k - (s + 1) : ℕ) : ℝ) = 1 := by
            have : k - s = k - (s + 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [← sub_div, hsub]
        calc (Dcur.card : ℝ) *
              (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)
            ≤ (2 * ((n : ℝ) / r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L) *
                (12 * (n : ℝ) * r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * L) :=
              mul_le_mul hDcur_card hper_le (by positivity) (by positivity)
          _ = 24 * (n : ℝ) ^ 2 * (r ^ (((k - s : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) /
                r ^ (((k - (s + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) * L ^ 2 := by ring
          _ = 24 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by rw [hr_ratio]
      have hchg : ((n * n + 1 : ℕ) : ℝ) ≤
          2 * (n : ℝ) ^ 2 * r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by
        have h1 : ((n * n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
          have hnat : n * n + 1 ≤ 2 * (n * n) := by nlinarith only [hn]
          calc ((n * n + 1 : ℕ) : ℝ) ≤ ((2 * (n * n) : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = 2 * (n : ℝ) ^ 2 := by push_cast; ring
        have h2 : (1 : ℝ) ≤ r ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ 2 := by
          nlinarith only [hrpow_ge1, hL1]
        have hnn2 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by positivity
        nlinarith only [h1, h2, hnn2]
      have hDcur_costR : ((DcurProg.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          ((n * n + 1 : ℕ) : ℝ) := by exact_mod_cast hDcur_cost
      have hrun_costR : (((runOnFinset (DcurProg.eval (graphOracle G)) fun u =>
          FreeM.lift (.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
            (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          (Dcur.card : ℝ) *
            (((2 * n * thPrev + 3 * n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hrun_cost
        rw [Nat.cast_mul] at this
        exact this
      have hcast_succ : ((s + 1 + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      change (((dhzLoop n m' k adj s).cost (graphOracle G) (graphWeight G) +
        (DcurProg.cost (graphOracle G) (graphWeight G) +
          (runOnFinset (DcurProg.eval (graphOracle G)) fun u =>
            FreeM.lift (.dijkstra n u (shortE u ++ hitE ++ lowE))).cost
              (graphOracle G) (graphWeight G)) : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add, Nat.cast_add, hcast_succ]
      linarith only [hcost_prev, hDcur_costR, hchg, hrun_costR, hprod]

end DHZCore

/-! ### Lemma 2.1 (`lem:sparse`): Sparse deterministic $+2k$-APSP -/

section SparseAPSP

/-- Deterministic Dor–Halperin–Zwick $+2k$-approximate APSP algorithm (`lem:sparse`,
`main.tex:311-315`). -/
noncomputable def dhzSparseProg (n k : ℕ) : GraphProg n (Fin n → Fin n → ℕ∞) :=
  if n = 0 then
    pure fun _ _ => ⊤
  else do
    let adj ← readAllAdjLists n
    let m := ((List.finRange n).map fun u => (adj u).length).sum / 2
    let m' := max n (min m (n * n))
    let res ← dhzLoop n m' k adj k
    pure res.2

/-- **Lemma 2.1** (`lem:sparse`, `main.tex:311-315`, Dor–Halperin–Zwick):
for any `n ≥ 1`, `k : ℕ`, and unweighted undirected graph `G` on `Fin n`, `dhzSparseProg n k`
deterministically computes a $+2k$-additive approximation to all-pairs shortest paths in `G` in time
$\widetilde{O}_k(n^{2 - 1/(k+1)} \max(|E(G)|, n)^{1/(k+1)})$ (matching
$\widetilde{O}(n^{2 - 1/(k+1)} m^{1/(k+1)})$ whenever $m \ge n$). -/
theorem lem_sparse {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) :
    IsAdditiveApprox G (2 * k) ((dhzSparseProg n k).eval (graphOracle G)) ∧
    (((dhzSparseProg n k).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      30 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
        (n : ℝ) ^ (2 - 1 / ((k + 1 : ℕ) : ℝ)) *
        ((max n G.edgeFinset.card : ℕ) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  set adj : Fin n → List (Fin n) := fun u => (G.neighborFinset u).toList
  have hnodup : ∀ u, (adj u).Nodup := fun u => Finset.nodup_toList _
  have hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v := fun u v => by
    simp [adj, SimpleGraph.mem_neighborFinset]
  have hm_eq : ((List.finRange n).map fun u => (adj u).length).sum / 2 = G.edgeFinset.card := by
    have hsum : ((List.finRange n).map fun u => (adj u).length).sum = 2 * G.edgeFinset.card := by
      have : ((List.finRange n).map fun u => (adj u).length).sum = ∑ u : Fin n, G.degree u := by
        rw [← Fin.sum_univ_def]
        congr 1; funext u
        exact length_adj_eq_degree G adj hnodup hadj u
      rw [this, SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [hsum]; omega
  have hE_le_nn : G.edgeFinset.card ≤ n * n := by
    have h2 : 2 * G.edgeFinset.card ≤ n * n := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, n :=
            Finset.sum_le_sum fun u _ => (G.degree_lt_card_verts u).le.trans (by simp)
        _ = n * n := by simp [Finset.sum_const, Fintype.card_fin]
    omega
  set m' := max n (min G.edgeFinset.card (n * n))
  have hm'_eq : m' = max n G.edgeFinset.card := by
    dsimp only [m']; rw [Nat.min_eq_left hE_le_nn]
  have hnm : n ≤ m' := le_max_left _ _
  have hmn : m' ≤ n * n := max_le (Nat.le_mul_self n) (min_le_right _ _)
  have hEm : G.edgeFinset.card ≤ m' := by rw [hm'_eq]; exact le_max_right _ _
  have hloop := dhzLoop_spec G G adj hnodup hadj hn hnm hmn hEm k le_rfl
  constructor
  · intro u v
    simp only [dhzSparseProg, ite_eq_right hn0, FreeM.eval_bind, FreeM.eval_pure,
      eval_readAllAdjLists]
    have hD : ((dhzLoop n m' k adj k).eval (graphOracle G)).1 = Finset.univ := by
      simpa using hloop.1
    have hu : u ∈ ((dhzLoop n m' k adj k).eval (graphOracle G)).1 := by rw [hD]; simp
    have hEqm : max n (min (((List.finRange n).map fun u => (adj u).length).sum / 2) (n * n)) =
        m' := by rw [hm_eq]
    change G.edist u v ≤ ((dhzLoop n
      (max n (min (((List.finRange n).map fun u => (adj u).length).sum / 2) (n * n))) k adj k).eval
        (graphOracle G)).2 u v ∧
      ((dhzLoop n
      (max n (min (((List.finRange n).map fun u => (adj u).length).sum / 2) (n * n))) k adj k).eval
        (graphOracle G)).2 u v ≤ G.edist u v + 2 * k
    rw [hEqm]
    exact hloop.2.1 u hu v
  · simp only [dhzSparseProg, ite_eq_right hn0, FreeM.cost_bind, FreeM.cost_pure,
      cost_readAllAdjLists, eval_readAllAdjLists, add_zero]
    have hEqm : max n (min (((List.finRange n).map fun u => (adj u).length).sum / 2) (n * n)) =
        m' := by rw [hm_eq]
    change (((2 * G.edgeFinset.card + n +
      (dhzLoop n (max n (min (((List.finRange n).map fun u => (adj u).length).sum / 2) (n * n)))
        k adj k).cost (graphOracle G) (graphWeight G)) : ℕ) : ℝ) ≤ _
    rw [hEqm, Nat.cast_add]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow_eq : (n : ℝ) ^ 2 * ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) =
        (n : ℝ) ^ (2 - 1 / ((k + 1 : ℕ) : ℝ)) * (m' : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [Real.div_rpow (by positivity) hn_pos.le, Real.rpow_sub hn_pos, Real.rpow_two]
      ring
    have hread : ((2 * G.edgeFinset.card + n : ℕ) : ℝ) ≤
        4 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
          (n : ℝ) ^ 2 * ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have h2E : 2 * G.edgeFinset.card + n ≤ 2 * (n * n) := by
        have h2 : 2 * G.edgeFinset.card ≤ n * n := by
          rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
          calc ∑ u : Fin n, G.degree u ≤ ∑ _u : Fin n, n :=
                Finset.sum_le_sum fun u _ => (G.degree_lt_card_verts u).le.trans (by simp)
            _ = n * n := by simp [Finset.sum_const, Fintype.card_fin]
        have : n ≤ n * n := Nat.le_mul_self n
        omega
      have h2ER : ((2 * G.edgeFinset.card + n : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        calc ((2 * G.edgeFinset.card + n : ℕ) : ℝ) ≤ ((2 * (n * n) : ℕ) : ℝ) := by
              exact_mod_cast h2E
          _ = 2 * (n : ℝ) ^ 2 := by push_cast; ring
      have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h1L : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
        nlinarith
      have hr1 : (1 : ℝ) ≤ ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow ((one_le_div hn_pos).mpr (by exact_mod_cast hnm)) (by positivity)
      have hfac : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
          ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
                ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul h1k h1L (by positivity) (by positivity)) hr1
              (by positivity) (by positivity)
      nlinarith
    have hloop_c := hloop.2.2
    rw [← hm'_eq, mul_assoc (30 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2), ← hpow_eq]
    linarith

end SparseAPSP

/-! ### Corollary 2.2 (`cor:sparse`): Bounded-degree $+2k$-APSP -/

section BoundedDegSparseAPSP

/-- Explicit subgraph of edges incident to at least one vertex of `G`-degree at most `d`. -/
private def lowDegSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (G.degree u ≤ d ∨ G.degree v ≤ d)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

private theorem lowDegSubgraph_edgeCard_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) [DecidableRel (lowDegSubgraph G d).Adj] :
    (lowDegSubgraph G d).edgeFinset.card ≤ n * d := by
  classical
  let H := lowDegSubgraph G d
  let T : Finset (Σ _ : Fin n, Fin n) :=
    Finset.univ.sigma fun u : Fin n => if G.degree u ≤ d then G.neighborFinset u else ∅
  have hcardT : T.card ≤ n * d := by
    rw [Finset.card_sigma]
    calc ∑ u : Fin n, (if G.degree u ≤ d then G.neighborFinset u else ∅).card
        ≤ ∑ _u : Fin n, d := Finset.sum_le_sum fun u _ => by
          split_ifs with h
          · rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h
          · simp
      _ = n * d := by simp [Finset.sum_const, Fintype.card_fin]
  have hsurj : H.edgeFinset ⊆ T.image fun p => s(p.1, p.2) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, hdu | hdv⟩
      · exact Finset.mem_image.mpr ⟨⟨u, v⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, by rw [ite_eq_left hdu]; exact (G.mem_neighborFinset u v).mpr huv⟩,
          rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, by
            rw [ite_eq_left hdv]; exact (G.mem_neighborFinset v u).mpr huv.symm⟩,
          Sym2.eq_swap⟩
  exact (Finset.card_le_card hsurj).trans (Finset.card_image_le.trans hcardT)

private theorem edist_le_lowDegSubgraph_edist {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) (u v : Fin n) :
    G.edist u v ≤ (lowDegSubgraph G d).edist u v := by
  conv_rhs => rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  let φ : lowDegSubgraph G d →g G := ⟨id, fun h => h.1⟩
  let q : G.Walk u v := p.map φ
  simpa [q] using G.edist_le q

private theorem lowDegSubgraph_edist_le_distMaxDegLe {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) (u v : Fin n) :
    (lowDegSubgraph G d).edist u v ≤ distMaxDegLe G d u v := by
  refine le_iInf fun p => le_iInf fun hp => ?_
  have hlift : ∀ {a b : Fin n} (q : G.Walk a b), (∀ x ∈ q.support, G.degree x ≤ d) →
      ∃ r : (lowDegSubgraph G d).Walk a b, r.length = q.length := by
    intro a b q hq
    induction q with
    | nil => exact ⟨.nil, rfl⟩
    | cons hadj q' ih =>
      rename_i u' _ _
      have ha : G.degree u' ≤ d := hq u' (by simp)
      obtain ⟨r', hr'⟩ := ih fun x hx => hq x (by simp [hx])
      have hadjH : (lowDegSubgraph G d).Adj u' _ := ⟨hadj, Or.inl ha⟩
      exact ⟨.cons hadjH r', by
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hr']⟩
  obtain ⟨r, hr⟩ := hlift p ((walkMaxDeg_le_iff p).mp hp)
  exact ((lowDegSubgraph G d).edist_le r).trans (by rw [hr])

/-- Deterministic bounded-degree $+2k$-APSP algorithm (`cor:sparse`, `main.tex:319-322`):
reads degrees, reads adjacency lists ONLY of vertices of degree `≤ min d n`, builds the edge set
of `lowDegSubgraph G (min d n)`, and runs `dhzLoop`. -/
noncomputable def corSparseProg (n k d : ℕ) : GraphProg n (Fin n → Fin n → ℕ∞) :=
  if n = 0 then
    pure fun _ _ => ⊤
  else do
    let d' := min d n
    let deg ← readAllDegrees n
    let lowAdj ← runAllFin fun u =>
      if deg u ≤ d' then FreeM.lift (.adjList u) else pure []
    GraphProg.charge (4 * n * (d' + 1) + 1)
    let adjH : Fin n → List (Fin n) := fun u =>
      ((lowAdj u) ++ (List.finRange n).filter (fun v => decide (u ∈ lowAdj v))).dedup
    let m' := max n (min (n * d') (n * n))
    let res ← dhzLoop n m' k adjH k
    pure res.2

/-- **Corollary 2.2** (`cor:sparse`, `main.tex:319-322`):
for any `n ≥ 1`, `k : ℕ`, `1 ≤ d`, and unweighted undirected graph `G` on `Fin n`,
`corSparseProg n k d` deterministically computes distance estimates `d̃` satisfying
`G.edist u v ≤ d̃ u v ≤ distMaxDegLe G d u v + 2 * k` for all `u, v : Fin n`
(in particular $+2k$-approximate APSP on all pairs whose shortest path uses only vertices of degree
`≤ d`), in time $\widetilde{O}_k(n^2 d^{1/(k+1)})$. -/
theorem cor_sparse {n k d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    let dtilde := (corSparseProg n k d).eval (graphOracle G)
    (∀ u v : Fin n, G.edist u v ≤ dtilde u v ∧ dtilde u v ≤ distMaxDegLe G d u v + 2 * k) ∧
    (((corSparseProg n k d).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
      40 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
        (n : ℝ) ^ 2 * (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set d' := min d n
  have hd'1 : 1 ≤ d' := le_min hd hn
  have hd'n : d' ≤ n := min_le_right d n
  have hd'd : d' ≤ d := min_le_left d n
  have hdeg_iff : ∀ u : Fin n, G.degree u ≤ d' ↔ G.degree u ≤ d := fun u => by
    have hlt : G.degree u < n := by simpa using G.degree_lt_card_verts u
    omega
  set H := lowDegSubgraph G d'
  set lowAdj : Fin n → List (Fin n) := fun u =>
    if G.degree u ≤ d' then (G.neighborFinset u).toList else []
  set adjH : Fin n → List (Fin n) := fun u =>
    ((lowAdj u) ++ (List.finRange n).filter (fun v => decide (u ∈ lowAdj v))).dedup
  have hnodupH : ∀ u, (adjH u).Nodup := fun u => List.nodup_dedup _
  have hadjH : ∀ u v, v ∈ adjH u ↔ H.Adj u v := by
    intro u v
    simp only [adjH, List.mem_dedup, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, lowAdj]
    constructor
    · rintro (h1 | h2)
      · split_ifs at h1 with hdu
        · exact ⟨(G.mem_neighborFinset u v).mp (Finset.mem_toList.mp h1), Or.inl hdu⟩
        · simp at h1
      · split_ifs at h2 with hdv
        · exact ⟨((G.mem_neighborFinset v u).mp (Finset.mem_toList.mp h2)).symm, Or.inr hdv⟩
        · simp at h2
    · rintro ⟨huv, hdu | hdv⟩
      · left
        rw [ite_eq_left hdu]
        exact Finset.mem_toList.mpr ((G.mem_neighborFinset u v).mpr huv)
      · right
        rw [ite_eq_left hdv]
        exact Finset.mem_toList.mpr ((G.mem_neighborFinset v u).mpr huv.symm)
  set m' := max n (min (n * d') (n * n))
  have hm'_eq : m' = n * d' := by
    have h1 : n * d' ≤ n * n := Nat.mul_le_mul_left n hd'n
    have h2 : n ≤ n * d' := Nat.le_mul_of_pos_right n hd'1
    dsimp only [m']
    rw [Nat.min_eq_left h1, max_eq_right h2]
  have hnm : n ≤ m' := le_max_left _ _
  have hmn : m' ≤ n * n := max_le (Nat.le_mul_self n) (min_le_right _ _)
  have hEm : H.edgeFinset.card ≤ m' := by
    rw [hm'_eq]
    exact lowDegSubgraph_edgeCard_le G d'
  have hloop := dhzLoop_spec G H adjH hnodupH hadjH hn hnm hmn hEm k le_rfl
  have hlowAdj_eval : (runAllFin fun u =>
      if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u) else pure []).eval
        (graphOracle G) = lowAdj := by
    rw [eval_runAllFin]
    funext u
    dsimp only [lowAdj]
    split_ifs <;> simp [FreeM.eval_lift, graphOracle_adjList]
  have hlowAdj_cost : (runAllFin fun u =>
      if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u) else pure []).cost
        (graphOracle G) (graphWeight G) ≤ n * (d' + 1) := by
    rw [cost_runAllFin]
    calc ∑ u : Fin n, (if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u) else pure []).cost
            (graphOracle G) (graphWeight G)
        ≤ ∑ _u : Fin n, (d' + 1) := Finset.sum_le_sum fun u _ => by
          split_ifs with h
          · simp [FreeM.cost_lift, graphWeight_adjList]; omega
          · simp
      _ = n * (d' + 1) := by simp [Finset.sum_const, Fintype.card_fin]
  have hdist_eq : distMaxDegLe G d' = distMaxDegLe G d := by
    funext u v
    exact distMaxDegLe_eq_of_deg_iff hdeg_iff u v
  constructor
  · intro u v
    have hD : ((dhzLoop n m' k adjH k).eval (graphOracle G)).1 = Finset.univ := by
      simpa using hloop.1
    have hu : u ∈ ((dhzLoop n m' k adjH k).eval (graphOracle G)).1 := by rw [hD]; simp
    have hHspec := hloop.2.1 u hu v
    have hHlb : G.edist u v ≤ H.edist u v := edist_le_lowDegSubgraph_edist G d' u v
    have hHub : H.edist u v ≤ distMaxDegLe G d u v := by
      rw [← hdist_eq]
      exact lowDegSubgraph_edist_le_distMaxDegLe G d' u v
    have hev : ((corSparseProg n k d).eval (graphOracle G)) u v =
        ((dhzLoop n m' k adjH k).eval (graphOracle G)).2 u v := by
      simp only [corSparseProg, ite_eq_right hn0, FreeM.eval_bind, FreeM.eval_pure,
        eval_readAllDegrees]
      change ((dhzLoop n m' k
        (fun u => ((runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
          else pure []).eval (graphOracle G) u ++
          (List.finRange n).filter (fun v => decide (u ∈ (runAllFin fun u =>
            if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
            else pure []).eval (graphOracle G) v))).dedup) k).eval (graphOracle G)).2 u v = _
      rw [hlowAdj_eval]
    rw [hev]
    exact ⟨hHlb.trans hHspec.1, hHspec.2.trans (add_le_add hHub le_rfl)⟩
  · -- Cost bound
    simp only [corSparseProg, ite_eq_right hn0, FreeM.cost_bind, FreeM.cost_pure,
      cost_readAllDegrees, eval_readAllDegrees, cost_graphCharge, add_zero, ← add_assoc]
    have hev_cost : ((dhzLoop n m' k
      (fun u => ((runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
        else pure []).eval (graphOracle G) u ++
        (List.finRange n).filter (fun v => decide (u ∈ (runAllFin fun u =>
          if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
          else pure []).eval (graphOracle G) v))).dedup) k).cost
        (graphOracle G) (graphWeight G)) =
      (dhzLoop n m' k adjH k).cost (graphOracle G) (graphWeight G) := by
      rw [hlowAdj_eval]
    change (((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
      else pure []).cost (graphOracle G) (graphWeight G) +
      (4 * n * (d' + 1) + 1) +
      ((dhzLoop n m' k
        (fun u => ((runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
          else pure []).eval (graphOracle G) u ++
          (List.finRange n).filter (fun v => decide (u ∈ (runAllFin fun u =>
            if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
            else pure []).eval (graphOracle G) v))).dedup) k).cost
        (graphOracle G) (graphWeight G))) : ℕ) : ℝ) ≤ _
    rw [hev_cost]
    have hpre_nat : n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
        else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) ≤
        14 * (n * n) := by
      have h1 : n * (d' + 1) ≤ 2 * (n * n) := by nlinarith only [hd'n, hn]
      have h4 : 4 * n * (d' + 1) ≤ 8 * (n * n) := by nlinarith only [h1]
      have h2 : n ≤ n * n := Nat.le_mul_self n
      have h3 : 1 ≤ n * n := by nlinarith only [hn]
      omega
    have hpreR : ((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
        else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) : ℕ) : ℝ) ≤
        14 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
          (n : ℝ) ^ 2 * (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have hbase : ((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
          else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) : ℕ) : ℝ) ≤
          14 * (n : ℝ) ^ 2 := by
        calc ((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
              else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) : ℕ) : ℝ)
            ≤ ((14 * (n * n) : ℕ) : ℝ) := by exact_mod_cast hpre_nat
          _ = 14 * (n : ℝ) ^ 2 := by push_cast; ring
      have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h1L : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (Nat.log 2 (n + 2) + 1 : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]
        nlinarith
      have h1d : (1 : ℝ) ≤ (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
      have hfac : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
          (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
                (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul h1k h1L (by positivity) (by positivity)) h1d
              (by positivity) (by positivity)
      nlinarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hr_le : ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤
        (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have hdiv : (m' : ℝ) / (n : ℝ) = (d' : ℝ) := by
        rw [hm'_eq, Nat.cast_mul]; field_simp
      rw [hdiv]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd'd) (by positivity)
    have hloop_c : (((dhzLoop n m' k adjH k).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        26 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
          (n : ℝ) ^ 2 * (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
      have h := hloop.2.2
      have hnn : 0 ≤ 26 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 *
          (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := by positivity
      calc (((dhzLoop n m' k adjH k).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
          ≤ 26 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 *
              ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) *
              (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 := h
        _ = (26 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) *
              ((m' : ℝ) / (n : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (26 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2) *
              (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hr_le hnn
        _ = 26 * ((k + 1 : ℕ) : ℝ) * (Nat.log 2 (n + 2) + 1 : ℝ) ^ 2 *
              (n : ℝ) ^ 2 * (d : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by ring
    have hsplit : ((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
        else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) +
        (dhzLoop n m' k adjH k).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) =
        ((n + (runAllFin fun u => if G.degree u ≤ d' then FreeM.lift (GraphOp.adjList u)
          else pure []).cost (graphOracle G) (graphWeight G) + (4 * n * (d' + 1) + 1) : ℕ) : ℝ) +
        (((dhzLoop n m' k adjH k).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsplit]
    linarith

end BoundedDegSparseAPSP

end Papers.arxiv_2511_04775
