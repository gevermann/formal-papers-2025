module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2502_10136.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Algorithm for the Radius Capture Number

Formalizes the polynomial-time algorithm and $O(n^6)$ complexity bound for determining the radius
capture number $\mathrm{rc}(G)$ from Section 3 of Tanja Dravec, Vesna Iršič
Chenoweth, and Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`).

Because the radius capture number satisfies $\mathrm{rc}(G) < n$ on every connected $n$-vertex
graph (with $\mathrm{rc}(G) = \top$ when disconnected), and deciding whether
$G \in \mathcal{CWRC}(k)$ ($c_k(G) \le 1$) reduces to computing all-pairs bounded graph
distances followed by at most $n^2$ retro-analysis rounds on the $n \times n$ game state table,
we obtain both:
* **Multi-stack Turing machine polynomial time**: `Computability.InP` for deciding
  `IsRadiusCaptureWin I.2 k` (`c_k(G) \le 1`) on `(I, k) : FinGraph × ℕ` and
  `Computability.ComputableInPolyTime` for computing `radiusCaptureNumber I.2 : ℕ∞` from
  `SimpleGraph.encodeFinGraph`.
* **Explicit $O(n^6)$ primitive operation bound**: step-exact operation counters matching the
  all-pairs distance pass, the two-pass $O(n^5)$ retro-analysis table update, and the linear scan
  over capture radii $k = 0, 1, \dots, \mathrm{rc}(G)$, bounded by $O(n^6)$.
* **Explicit $O(n^5)$ and $O(n^6)$ unit-cost RAM theorems** (in
  `Papers.arxiv_2502_10136.ComplexityRAMMain`): `decidesInTime_isRadiusCaptureWin_O_n5`
  (`200 * n^5 + 40` RAM steps), `computesInTime_radiusCaptureNumber_O_n6` (`300 * n^6 + 50` RAM
  steps), and the operational link `radiusCaptureRAMProg_evalTime_le_radiusCaptureOps` bounding
  actual `RAMProgram.evalTime` linearly in `radiusCaptureOps I`.

## Main declarations

* Bounded-horizon capture and finite-graph distance bounds:
  `Papers.arxiv_2502_10136.copTurnRadiusCaptures_iff_in_card_sq`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_lt_card_of_connected`.
* Constructive Boolean-table decision and computation algorithms on `SimpleGraph.FinGraph`:
  `Papers.arxiv_2502_10136.reachTable`,
  `Papers.arxiv_2502_10136.isConnectedBool`,
  `Papers.arxiv_2502_10136.winTable`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinBool`,
  `Papers.arxiv_2502_10136.radiusCaptureAlg`,
  `Papers.arxiv_2502_10136.isConnectedBool_eq_true_iff`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinBool_eq_true_iff`,
  `Papers.arxiv_2502_10136.radiusCaptureAlg_eq`.
* Multi-stack Turing complexity (`Computability.InP` and `Computability.ComputableInPolyTime`):
  `Papers.arxiv_2502_10136.encodeENat`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinLanguage`,
  `Papers.arxiv_2502_10136.inP_isRadiusCaptureWinLanguage`,
  `Papers.arxiv_2502_10136.inP_radiusCaptureNumber_le`,
  `Papers.arxiv_2502_10136.computableInPolyTime_radiusCaptureNumber`.
* Explicit $O(n^6)$ operation counts:
  `Papers.arxiv_2502_10136.winRoundOps`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinOps`,
  `Papers.arxiv_2502_10136.radiusCaptureOps`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinOps_le`,
  `Papers.arxiv_2502_10136.radiusCaptureOps_le_O_n6`,
  `Papers.arxiv_2502_10136.radiusCaptureOps_le_mul_pow_six`.

## Source correspondence

* Section 3 (Bounds and complexity, `main.tex`, lines 143–152):
  Corollary 5: `inP_isRadiusCaptureWinLanguage`,
  `computableInPolyTime_radiusCaptureNumber`, `radiusCaptureOps_le_O_n6`,
  `radiusCaptureOps_le_mul_pow_six` (and formal unit-cost RAM degree-5/degree-6 bounds in
  `ComplexityRAMMain.lean`).

## Formalization Notes

None.
-/

public section

open SimpleGraph Computability

namespace Papers.arxiv_2502_10136

/-! ### 1. Bounded-Horizon Sufficiency and Finite-Graph Distance Bounds -/

section BoundedHorizon

variable {V : Type*}

/-- If bounded-horizon capture at horizon `t + 1` implies capture at horizon `t` for all states,
then bounded-horizon capture stabilizes for all larger horizons `t + m`. -/
theorem copTurnRadiusCapturesIn_stabilize {G : SimpleGraph V} {k t : ℕ}
    (hstab : ∀ c r : V, CopTurnRadiusCapturesIn G k (t + 1) c r →
      CopTurnRadiusCapturesIn G k t c r) :
    ∀ (m : ℕ) (c r : V),
      CopTurnRadiusCapturesIn G k (t + m) c r → CopTurnRadiusCapturesIn G k t c r := by
  intro m
  induction m with
  | zero => intro c r h; simpa using h
  | succ m ih =>
    intro c r h
    rw [← Nat.add_assoc, copTurnRadiusCapturesIn_succ_iff] at h
    refine hstab c r (copTurnRadiusCapturesIn_succ_iff.mpr ?_)
    rcases h with hd | ⟨c', hc', hd' | hall⟩
    · exact Or.inl hd
    · exact Or.inr ⟨c', hc', Or.inl hd'⟩
    · exact Or.inr ⟨c', hc', Or.inr fun r' hr' ↦ ih c' r' (hall r' hr')⟩

/-- On a finite graph with `N = Fintype.card V * Fintype.card V`, every finite-horizon capture
implies capture within horizon `N`. -/
theorem copTurnRadiusCapturesIn_le_card_sq [Fintype V] {G : SimpleGraph V} {k T : ℕ} {c r : V}
    (h : CopTurnRadiusCapturesIn G k T c r) :
    CopTurnRadiusCapturesIn G k (Fintype.card V * Fintype.card V) c r := by
  classical
  let N : ℕ := Fintype.card V * Fintype.card V
  let W : ℕ → Finset (V × V) := fun t ↦
    Finset.univ.filter fun p : V × V ↦ CopTurnRadiusCapturesIn G k t p.1 p.2
  have hmono : ∀ t : ℕ, W t ⊆ W (t + 1) := by
    intro t p hp
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.mono_time (Nat.le_succ t)
  have hstab_ex : ∃ t ≤ N, W t = W (t + 1) := by
    by_contra hnone
    push Not at hnone
    have hcard : ∀ t ≤ N + 1, t ≤ (W t).card := by
      intro t
      induction t with
      | zero => intro _; exact Nat.zero_le _
      | succ t ih =>
        intro ht
        have hlt : W t ⊂ W (t + 1) := ssubset_iff_subset_ne.mpr ⟨hmono t, hnone t (by omega)⟩
        have hclt := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hbig := hcard (N + 1) le_rfl
    have hle : (W (N + 1)).card ≤ N := by
      calc
        (W (N + 1)).card ≤ (Finset.univ : Finset (V × V)).card := Finset.card_filter_le _ _
        _ = N := Fintype.card_prod V V
    omega
  obtain ⟨t, htN, hwt⟩ := hstab_ex
  have hstab : ∀ c' r' : V, CopTurnRadiusCapturesIn G k (t + 1) c' r' →
      CopTurnRadiusCapturesIn G k t c' r' := by
    intro c' r' h'
    have hm : (c', r') ∈ W (t + 1) := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h'
    rw [← hwt] at hm
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  by_cases hTN : T ≤ N
  · exact h.mono_time hTN
  · have htT : t ≤ T := by omega
    have h' : CopTurnRadiusCapturesIn G k (t + (T - t)) c r := by
      rwa [Nat.add_sub_cancel' htT]
    exact (copTurnRadiusCapturesIn_stabilize hstab (T - t) c r h').mono_time htN

/-- On any finite graph, inductive capture `CopTurnRadiusCaptures G k c r` is equivalent to
bounded-horizon capture within `Fintype.card V * Fintype.card V` steps. -/
theorem copTurnRadiusCaptures_iff_in_card_sq [Fintype V] {G : SimpleGraph V} {k : ℕ} {c r : V} :
    CopTurnRadiusCaptures G k c r ↔
      CopTurnRadiusCapturesIn G k (Fintype.card V * Fintype.card V) c r := by
  rw [copTurnRadiusCaptures_iff_exists_in]
  exact ⟨fun ⟨_, ht⟩ ↦ copTurnRadiusCapturesIn_le_card_sq ht, fun h ↦ ⟨_, h⟩⟩

/-- If `u` and `v` are reachable in a finite graph, their extended distance is at most
`Fintype.card V - 1`. -/
theorem edist_le_pred_of_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : G.edist u v ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨w⟩ := h
  have hlt : w.toPath.1.length < Fintype.card V := w.toPath.isPath.length_lt
  exact (SimpleGraph.edist_le w.toPath.1).trans (Nat.cast_le.mpr (by omega))

/-- In a connected finite graph, every pair of vertices has extended distance at most
`Fintype.card V - 1`. -/
theorem edist_le_pred_of_connected [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (u v : V) : G.edist u v ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
  edist_le_pred_of_reachable (hconn u v)

/-- If every pair of vertices lies within extended distance `k` and `V` is nonempty, then
`IsRadiusCaptureWin G k`. -/
theorem isRadiusCaptureWin_of_edist_le [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ c r : V, G.edist c r ≤ k) : IsRadiusCaptureWin G k := by
  obtain ⟨c₁⟩ := ‹Nonempty V›
  exact isRadiusCaptureWin_iff.mpr ⟨c₁, fun r₁ ↦ .caught (h c₁ r₁)⟩

/-- Every connected finite graph on `n` vertices belongs to `\mathcal{CWRC}(n - 1)`. -/
theorem isRadiusCaptureWin_card_sub_one_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : IsRadiusCaptureWin G (Fintype.card V - 1) := by
  have : Nonempty V := hconn.nonempty
  exact isRadiusCaptureWin_of_edist_le (edist_le_pred_of_connected hconn)

/-- On any connected finite graph, `radiusCaptureNumber G < Fintype.card V`. -/
theorem radiusCaptureNumber_lt_card_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : radiusCaptureNumber G < Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  have hle : radiusCaptureNumber G ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
    radiusCaptureNumber_le_of_isRadiusCaptureWin
      (isRadiusCaptureWin_card_sub_one_of_connected hconn)
  exact lt_of_le_of_lt hle (Nat.cast_lt.mpr (by omega))

/-- Clamping the capture radius `k` to `min k (Fintype.card V)` preserves `CopTurnRadiusCaptures`
on finite graphs. -/
theorem copTurnRadiusCaptures_min_card_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {c r : V} :
    CopTurnRadiusCaptures G k c r ↔ CopTurnRadiusCaptures G (min k (Fintype.card V)) c r := by
  by_cases hk : k ≤ Fintype.card V
  · simp [min_eq_left hk]
  · have hge : Fintype.card V ≤ k := Nat.le_of_not_ge hk
    simp only [min_eq_right hge]
    by_cases hreach : G.Reachable c r
    · have hc1 : G.edist c r ≤ (Fintype.card V : ℕ∞) :=
        (edist_le_pred_of_reachable hreach).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
      have hc2 : G.edist c r ≤ (k : ℕ∞) := hc1.trans (Nat.cast_le.mpr hge)
      exact ⟨fun _ ↦ .caught hc1, fun _ ↦ .caught hc2⟩
    · have hnot : ∀ m : ℕ, ¬ CopTurnRadiusCaptures G m c r := fun m ↦ by
        refine not_copTurnRadiusCaptures_of_invariant (fun x y ↦ ¬ G.Reachable x y)
          (fun x y hxy hd ↦ by rw [edist_eq_top_of_not_reachable hxy] at hd; simp at hd)
          (fun x y x' hxy hx' ↦ ?_) hreach
        have hxx' : G.Reachable x x' :=
          (SimpleGraph.isStepOrStay_iff.mp hx').elim (fun heq ↦ heq ▸ Reachable.refl x)
            fun hadj ↦ hadj.reachable
        have hx'y : ¬ G.Reachable x' y := fun h ↦ hxy (hxx'.trans h)
        exact ⟨fun hd ↦ by rw [edist_eq_top_of_not_reachable hx'y] at hd; simp at hd,
          y, G.isStepOrStay_refl y, hx'y⟩
      exact ⟨fun h ↦ (hnot k h).elim, fun h ↦ (hnot (Fintype.card V) h).elim⟩

/-- Clamping `k` to `min k (Fintype.card V)` preserves `IsRadiusCaptureWin` on finite graphs. -/
theorem isRadiusCaptureWin_min_card_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    IsRadiusCaptureWin G k ↔ IsRadiusCaptureWin G (min k (Fintype.card V)) := by
  rw [isRadiusCaptureWin_iff, isRadiusCaptureWin_iff]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ copTurnRadiusCaptures_min_card_iff

end BoundedHorizon

/-! ### 2. Constructive Boolean-Table Algorithms on `FinGraph` -/

section BooleanTables

private lemma getD_range_map_fin (n : ℕ) (f : ℕ → Bool) (u v : Fin n) :
    ((List.range (n * n)).map f).getD (u.1 * n + v.1) false = f (u.1 * n + v.1) := by
  have hidx : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]

private lemma div_row_col (n : ℕ) (u v : Fin n) :
    (u.1 * n + v.1) / n = u.1 ∧ (u.1 * n + v.1) % n = v.1 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  rw [Nat.mul_comm u.1 n, Nat.add_comm (n * u.1) v.1, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt v.2, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
  exact ⟨rfl, rfl⟩

private lemma getD_table_fin (n : ℕ) (g : ℕ → ℕ → Bool) (u v : Fin n) :
    ((List.range (n * n)).map (fun idx ↦ g (idx / n) (idx % n))).getD (u.1 * n + v.1) false =
      g u.1 v.1 := by
  rw [getD_range_map_fin, (div_row_col n u v).1, (div_row_col n u v).2]

private lemma finGraphAdjBit_eq_true_iff (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I).getD (i.1 * I.1 + j.1) false = true ↔ I.2.Adj i j := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          nlinarith [j.2]) = (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        simp only [show (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 by
          rw [hlen, Nat.add_one_mul]; omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hidx : i.1 * I.1 + j.1 < (encodeFinGraph I).length := by
    rw [length_encodeFinGraph]; nlinarith [i.2, j.2]
  have hval : (encodeFinGraph I)[i.1 * I.1 + j.1]'hidx = decide (I.2.Adj i j) := by
    have h0 := haux (List.finRange I.1) i.1 (by simp)
    simp only [encodeFinGraph_def, f, List.getElem_map, List.getElem_finRange] at h0 ⊢
    simpa using h0
  rw [List.getD_eq_getElem _ _ hidx, hval, decide_eq_true_eq]

/-- Adjacency-table lookup at `(u, v)` in an `n × n` row-major Boolean list `adj`. -/
def adjAt (n : ℕ) (adj : List Bool) (u v : ℕ) : Bool :=
  adj.getD (u * n + v) false

lemma adjAt_def (n : ℕ) (adj : List Bool) (u v : ℕ) :
    adjAt n adj u v = adj.getD (u * n + v) false := by rfl

/-- Step-or-stay adjacency lookup `u = v ∨ adj[u, v]` in an `n × n` row-major Boolean list. -/
def stepOrStayAt (n : ℕ) (adj : List Bool) (u v : ℕ) : Bool :=
  decide (u = v) || adjAt n adj u v

lemma stepOrStayAt_def (n : ℕ) (adj : List Bool) (u v : ℕ) :
    stepOrStayAt n adj u v = (decide (u = v) || adjAt n adj u v) := by rfl

private lemma stepOrStayAt_eq_true_iff (I : FinGraph) (u v : Fin I.1) :
    stepOrStayAt I.1 (encodeFinGraph I) u.1 v.1 = true ↔ I.2.IsStepOrStay u v := by
  rw [stepOrStayAt_def, adjAt_def, Bool.or_eq_true, decide_eq_true_eq,
    finGraphAdjBit_eq_true_iff, ← Fin.ext_iff, SimpleGraph.isStepOrStay_iff]

/-- Initial `n × n` distance-`≤ 0` table recording equality `u = v`. -/
def distZeroTable (n : ℕ) : List Bool :=
  (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n)

lemma distZeroTable_def (n : ℕ) :
    distZeroTable n = (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n) := by rfl

@[simp, grind =]
lemma length_distZeroTable (n : ℕ) : (distZeroTable n).length = n * n := by
  simp [distZeroTable_def]

/-- One Boolean BFS expansion step advancing a distance-`≤ m` table to distance `≤ m + 1`. -/
def bfsStepTable (n : ℕ) (adj prev : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    (List.range n).any fun w ↦
      prev.getD ((idx / n) * n + w) false && stepOrStayAt n adj w (idx % n)

lemma bfsStepTable_def (n : ℕ) (adj prev : List Bool) :
    bfsStepTable n adj prev =
      (List.range (n * n)).map fun idx ↦
        (List.range n).any fun w ↦
          prev.getD ((idx / n) * n + w) false && stepOrStayAt n adj w (idx % n) := by rfl

@[simp, grind =]
lemma length_bfsStepTable (n : ℕ) (adj prev : List Bool) :
    (bfsStepTable n adj prev).length = n * n := by
  simp [bfsStepTable_def]

/-- All-pairs `n × n` Boolean table recording `G.edist u v ≤ k` via `k` iterations of
`bfsStepTable`. -/
def reachTable (n : ℕ) (adj : List Bool) (k : ℕ) : List Bool :=
  (bfsStepTable n adj)^[k] (distZeroTable n)

lemma reachTable_def (n : ℕ) (adj : List Bool) (k : ℕ) :
    reachTable n adj k = (bfsStepTable n adj)^[k] (distZeroTable n) := by rfl

@[simp, grind =]
lemma length_reachTable (n : ℕ) (adj : List Bool) (k : ℕ) :
    (reachTable n adj k).length = n * n := by
  cases k with
  | zero => simp [reachTable_def]
  | succ k => rw [reachTable_def, Function.iterate_succ_apply', length_bfsStepTable]

private lemma edist_le_zero_iff {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.edist u v ≤ ((0 : ℕ) : ℕ∞) ↔ u = v := by
  rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]

private lemma walk_last_step {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      u = v ∨ ∃ w : V, G.edist u w ≤ ((p.length - 1 : ℕ) : ℕ∞) ∧ G.Adj w v
  | _, _, .nil => Or.inl rfl
  | u, _, .cons h q => by
    rcases walk_last_step q with rfl | ⟨w, hw, hadj⟩
    · exact Or.inr ⟨u, by simp, h⟩
    · have hqpos : 1 ≤ q.length := by
        cases q with
        | nil =>
          rw [Walk.length_nil, Nat.zero_sub, Nat.cast_zero, nonpos_iff_eq_zero,
            SimpleGraph.edist_eq_zero_iff] at hw
          subst hw
          exact (G.loopless.irrefl _ hadj).elim
        | cons _ _ => simp
      have h1 := SimpleGraph.edist_le (Walk.cons h .nil)
      simp only [Walk.length_cons, Walk.length_nil, zero_add, Nat.cast_one] at h1
      refine Or.inr ⟨w, (G.edist_triangle.trans (add_le_add h1 hw)).trans ?_, hadj⟩
      simp only [Walk.length_cons]
      norm_cast
      omega

private lemma edist_le_succ_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :
    G.edist u v ≤ ((k + 1 : ℕ) : ℕ∞) ↔ ∃ w : V, G.edist u w ≤ k ∧ G.IsStepOrStay w v := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hwu, hwv⟩ ↦ ?_⟩
  · have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
    have hreach : G.Reachable u v := SimpleGraph.edist_ne_top_iff_reachable.mp hne
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    have hlen : p.length ≤ k + 1 := by
      rw [← hp] at h
      exact Nat.cast_le.mp h
    rcases walk_last_step p with rfl | ⟨w, hw, hadj⟩
    · exact ⟨u, by simp, G.isStepOrStay_refl u⟩
    · exact ⟨w, hw.trans (Nat.cast_le.mpr (by omega)), .inr hadj⟩
  · rcases SimpleGraph.isStepOrStay_iff.mp hwv with rfl | hadj
    · exact hwu.trans (Nat.cast_le.mpr (Nat.le_succ k))
    · have h1 := SimpleGraph.edist_le (Walk.cons hadj .nil)
      simp only [Walk.length_cons, Walk.length_nil, zero_add, Nat.cast_one] at h1
      calc
        G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add hwu h1
        _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast

/-- Entry `(u, v)` of `reachTable I.1 (encodeFinGraph I) k` is `true` if and only if
`I.2.edist u v ≤ k`. -/
theorem reachTable_getD_iff (I : FinGraph) (k : ℕ) (u v : Fin I.1) :
    (reachTable I.1 (encodeFinGraph I) k).getD (u.1 * I.1 + v.1) false = true ↔
      I.2.edist u v ≤ k := by
  induction k generalizing u v with
  | zero =>
    rw [reachTable_def, Function.iterate_zero_apply, distZeroTable_def,
      getD_table_fin I.1 (fun a b ↦ decide (a = b)) u v, decide_eq_true_eq, Fin.ext_iff.symm,
      edist_le_zero_iff]
  | succ k ih =>
    rw [reachTable_def, Function.iterate_succ_apply', ← reachTable_def, bfsStepTable_def,
      getD_table_fin I.1 (fun a b ↦ (List.range I.1).any fun w ↦
        (reachTable I.1 (encodeFinGraph I) k).getD (a * I.1 + w) false &&
          stepOrStayAt I.1 (encodeFinGraph I) w b) u v]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, edist_le_succ_iff]
    refine ⟨fun ⟨w, hw, hprev, hstep⟩ ↦ ?_, fun ⟨w, hw, hstep⟩ ↦ ?_⟩
    · refine ⟨⟨w, hw⟩, (ih u ⟨w, hw⟩).mp hprev, ?_⟩
      exact (stepOrStayAt_eq_true_iff I ⟨w, hw⟩ v).mp hstep
    · refine ⟨w.1, w.2, (ih u w).mpr hw, (stepOrStayAt_eq_true_iff I w v).mpr hstep⟩

/-- Boolean connectivity check on an `n × n` adjacency table `adj`: `0 < n` and all pairs are
reachable within `n - 1` steps. -/
def isConnectedAdj (n : ℕ) (adj : List Bool) : Bool :=
  decide (0 < n) &&
    let dist := reachTable n adj (n - 1)
    (List.range (n * n)).all fun idx ↦ dist.getD idx false

lemma isConnectedAdj_def (n : ℕ) (adj : List Bool) :
    isConnectedAdj n adj =
      (decide (0 < n) &&
        (List.range (n * n)).all fun idx ↦ (reachTable n adj (n - 1)).getD idx false) := by rfl

/-- Boolean connectivity check on `I : FinGraph`. -/
noncomputable def isConnectedBool (I : FinGraph) : Bool :=
  isConnectedAdj I.1 (encodeFinGraph I)

lemma isConnectedBool_def (I : FinGraph) :
    isConnectedBool I = isConnectedAdj I.1 (encodeFinGraph I) := by rfl

/-- `isConnectedBool I = true` if and only if `I.2.Connected`. -/
theorem isConnectedBool_eq_true_iff (I : FinGraph) :
    isConnectedBool I = true ↔ I.2.Connected := by
  rw [isConnectedBool_def, isConnectedAdj_def, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨fun ⟨hpos, hall⟩ ↦ ?_, fun hconn ↦ ?_⟩
  · have : Nonempty (Fin I.1) := ⟨⟨0, hpos⟩⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, hpos⟩, fun v ↦ ?_⟩
    have hidx : 0 * I.1 + v.1 < I.1 * I.1 := by
      rw [zero_mul, zero_add]
      exact Nat.lt_of_lt_of_le v.2 (Nat.le_mul_self I.1)
    have hget := hall (0 * I.1 + v.1) (List.mem_range.mpr hidx)
    rw [reachTable_getD_iff I (I.1 - 1) ⟨0, hpos⟩ v] at hget
    exact SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hget)
  · have hpos : 0 < I.1 :=
      (Fintype.card_pos_iff.mpr hconn.nonempty).trans_eq (Fintype.card_fin _)
    refine ⟨hpos, fun idx hidx ↦ ?_⟩
    rw [List.mem_range] at hidx
    have hu : idx / I.1 < I.1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hidx)
    have hv : idx % I.1 < I.1 := Nat.mod_lt idx hpos
    have hid : (⟨idx / I.1, hu⟩ : Fin I.1).1 * I.1 + (⟨idx % I.1, hv⟩ : Fin I.1).1 = idx := by
      simp [Nat.mul_comm, Nat.div_add_mod]
    rw [← hid, reachTable_getD_iff]
    simpa using edist_le_pred_of_connected hconn ⟨idx / I.1, hu⟩ ⟨idx % I.1, hv⟩

/-- Pass 1 of the retro-analysis update: `(c', r)` is robber-safe if `G.edist c' r ≤ k` or every
step-or-stay move `r → r'` lands in `curWin`. -/
def robSafeTable (n : ℕ) (adj distTable curWin : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    distTable.getD idx false ||
      (List.range n).all fun r' ↦
        !stepOrStayAt n adj (idx % n) r' || curWin.getD ((idx / n) * n + r') false

lemma robSafeTable_def (n : ℕ) (adj distTable curWin : List Bool) :
    robSafeTable n adj distTable curWin =
      (List.range (n * n)).map fun idx ↦
        distTable.getD idx false ||
          (List.range n).all fun r' ↦
            !stepOrStayAt n adj (idx % n) r' || curWin.getD ((idx / n) * n + r') false := by rfl

@[simp, grind =]
lemma length_robSafeTable (n : ℕ) (adj distTable curWin : List Bool) :
    (robSafeTable n adj distTable curWin).length = n * n := by
  simp [robSafeTable_def]

/-- Pass 2 of the retro-analysis update: `(c, r)` is winning if it was already in `curWin` or
there exists a step-or-stay cop move `c → c'` into `robSafe`. -/
def copWinNextTable (n : ℕ) (adj curWin robSafe : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦
    curWin.getD idx false ||
      (List.range n).any fun c' ↦
        stepOrStayAt n adj (idx / n) c' && robSafe.getD (c' * n + idx % n) false

lemma copWinNextTable_def (n : ℕ) (adj curWin robSafe : List Bool) :
    copWinNextTable n adj curWin robSafe =
      (List.range (n * n)).map fun idx ↦
        curWin.getD idx false ||
          (List.range n).any fun c' ↦
            stepOrStayAt n adj (idx / n) c' && robSafe.getD (c' * n + idx % n) false := by rfl

@[simp, grind =]
lemma length_copWinNextTable (n : ℕ) (adj curWin robSafe : List Bool) :
    (copWinNextTable n adj curWin robSafe).length = n * n := by
  simp [copWinNextTable_def]

/-- Combined 2-pass retro-analysis step from `curWin`. -/
def winStepTable (n : ℕ) (adj distTable curWin : List Bool) : List Bool :=
  copWinNextTable n adj curWin (robSafeTable n adj distTable curWin)

lemma winStepTable_def (n : ℕ) (adj distTable curWin : List Bool) :
    winStepTable n adj distTable curWin =
      copWinNextTable n adj curWin (robSafeTable n adj distTable curWin) := by rfl

@[simp, grind =]
lemma length_winStepTable (n : ℕ) (adj distTable curWin : List Bool) :
    (winStepTable n adj distTable curWin).length = n * n := by
  simp [winStepTable_def]

/-- Full `n × n` winning-configuration table after `n * n` retro-analysis rounds for radius `k`
(clamped to `min k n`). -/
def winTable (n : ℕ) (adj : List Bool) (k : ℕ) : List Bool :=
  let dist := reachTable n adj (min k n)
  (winStepTable n adj dist)^[n * n] dist

lemma winTable_def (n : ℕ) (adj : List Bool) (k : ℕ) :
    winTable n adj k =
      (winStepTable n adj (reachTable n adj (min k n)))^[n * n]
        (reachTable n adj (min k n)) := by rfl

@[simp, grind =]
lemma length_winTable (n : ℕ) (adj : List Bool) (k : ℕ) :
    (winTable n adj k).length = n * n := by
  have hiter : ∀ t : ℕ, ((winStepTable n adj (reachTable n adj (min k n)))^[t]
      (reachTable n adj (min k n))).length = n * n := fun t ↦ by
    cases t with
    | zero => simp
    | succ t => rw [Function.iterate_succ_apply', length_winStepTable]
  rw [winTable_def]
  exact hiter (n * n)

private lemma winTable_iter_getD_iff (I : FinGraph) (k t : ℕ) (c r : Fin I.1) :
    ((winStepTable I.1 (encodeFinGraph I) (reachTable I.1 (encodeFinGraph I) k))^[t]
        (reachTable I.1 (encodeFinGraph I) k)).getD (c.1 * I.1 + r.1) false = true ↔
      CopTurnRadiusCapturesIn I.2 k t c r := by
  let distTbl := reachTable I.1 (encodeFinGraph I) k
  change ((winStepTable I.1 (encodeFinGraph I) distTbl)^[t] distTbl).getD
      (c.1 * I.1 + r.1) false = true ↔ CopTurnRadiusCapturesIn I.2 k t c r
  induction t generalizing c r with
  | zero =>
    rw [Function.iterate_zero_apply, copTurnRadiusCapturesIn_zero_iff]
    exact reachTable_getD_iff I k c r
  | succ t ih =>
    rw [Function.iterate_succ_apply', winStepTable_def, copWinNextTable_def]
    let prev := (winStepTable I.1 (encodeFinGraph I) distTbl)^[t] distTbl
    let rs := robSafeTable I.1 (encodeFinGraph I) distTbl prev
    have hrs : ∀ c' r' : Fin I.1, rs.getD (c'.1 * I.1 + r'.1) false = true ↔
        I.2.edist c' r' ≤ k ∨
          ∀ r'' : Fin I.1, I.2.IsStepOrStay r' r'' → CopTurnRadiusCapturesIn I.2 k t c' r'' := by
      intro c' r'
      dsimp only [rs]
      rw [robSafeTable_def, getD_range_map_fin]
      rw [(div_row_col I.1 c' r').1, (div_row_col I.1 c' r').2]
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      refine or_congr (by dsimp only [distTbl]; exact reachTable_getD_iff I k c' r')
        ⟨fun hall r'' hr'' ↦ ?_, fun hall r'' hr'' ↦ ?_⟩
      · have hmem := hall r''.1 r''.2
        rcases hmem with hnot | hprev
        · exact absurd ((stepOrStayAt_eq_true_iff I r' r'').mpr hr'') (by simp [hnot])
        · exact (ih c' r'').mp hprev
      · by_cases hstep : stepOrStayAt I.1 (encodeFinGraph I) r'.1 r'' = true
        · exact Or.inr ((ih c' ⟨r'', hr''⟩).mpr (hall ⟨r'', hr''⟩
            ((stepOrStayAt_eq_true_iff I r' ⟨r'', hr''⟩).mp hstep)))
        · exact Or.inl (Bool.eq_false_iff.mpr hstep)
    change ((List.range (I.1 * I.1)).map fun idx ↦
      prev.getD idx false || (List.range I.1).any fun c' ↦
        stepOrStayAt I.1 (encodeFinGraph I) (idx / I.1) c' &&
          rs.getD (c' * I.1 + idx % I.1) false).getD (c.1 * I.1 + r.1) false = true ↔ _
    rw [getD_range_map_fin, (div_row_col I.1 c r).1, (div_row_col I.1 c r).2]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    rw [ih c r, copTurnRadiusCapturesIn_succ_iff]
    constructor
    · rintro (hprev | ⟨c', hc', hstep, hsafe⟩)
      · exact hprev.mono_time (Nat.le_succ t)
      · exact Or.inr ⟨⟨c', hc'⟩, (stepOrStayAt_eq_true_iff I c ⟨c', hc'⟩).mp hstep,
          (hrs ⟨c', hc'⟩ r).mp hsafe⟩
    · rintro (hd | ⟨c', hstep, hrest⟩)
      · exact Or.inl ((copTurnRadiusCapturesIn_zero_iff.mpr hd).mono_time (Nat.zero_le t))
      · exact Or.inr ⟨c'.1, c'.2, (stepOrStayAt_eq_true_iff I c c').mpr hstep,
          (hrs c' r).mpr hrest⟩

/-- Entry `(c, r)` of `winTable I.1 (encodeFinGraph I) k` is `true` if and only if
`CopTurnRadiusCaptures I.2 k c r`. -/
theorem winTable_getD_iff (I : FinGraph) (k : ℕ) (c r : Fin I.1) :
    (winTable I.1 (encodeFinGraph I) k).getD (c.1 * I.1 + r.1) false = true ↔
      CopTurnRadiusCaptures I.2 k c r := by
  have hsq : CopTurnRadiusCapturesIn I.2 (min k I.1) (I.1 * I.1) c r ↔
      CopTurnRadiusCaptures I.2 (min k I.1) c r := by
    have h :=
      (copTurnRadiusCaptures_iff_in_card_sq (G := I.2) (k := min k I.1) (c := c) (r := r)).symm
    simpa only [Fintype.card_fin] using h
  have hmin : CopTurnRadiusCaptures I.2 (min k I.1) c r ↔ CopTurnRadiusCaptures I.2 k c r := by
    have h := (copTurnRadiusCaptures_min_card_iff (G := I.2) (k := k) (c := c) (r := r)).symm
    simpa only [Fintype.card_fin] using h
  rw [winTable_def, winTable_iter_getD_iff, hsq, hmin]

/-- Boolean decision procedure checking `IsRadiusCaptureWin` on an `n × n` adjacency table. -/
def isRadiusCaptureWinAdj (n : ℕ) (adj : List Bool) (k : ℕ) : Bool :=
  let w := winTable n adj k
  (List.range n).any fun c₁ ↦ (List.range n).all fun r₁ ↦ w.getD (c₁ * n + r₁) false

lemma isRadiusCaptureWinAdj_def (n : ℕ) (adj : List Bool) (k : ℕ) :
    isRadiusCaptureWinAdj n adj k =
      (List.range n).any fun c₁ ↦
        (List.range n).all fun r₁ ↦ (winTable n adj k).getD (c₁ * n + r₁) false := by rfl

/-- Boolean decision procedure `isRadiusCaptureWinBool I k` on `I : FinGraph`. -/
noncomputable def isRadiusCaptureWinBool (I : FinGraph) (k : ℕ) : Bool :=
  isRadiusCaptureWinAdj I.1 (encodeFinGraph I) k

lemma isRadiusCaptureWinBool_def (I : FinGraph) (k : ℕ) :
    isRadiusCaptureWinBool I k = isRadiusCaptureWinAdj I.1 (encodeFinGraph I) k := by rfl

/-- Exact correctness of `isRadiusCaptureWinBool`: for every `I : FinGraph` and `k : ℕ`,
`isRadiusCaptureWinBool I k = true ↔ IsRadiusCaptureWin I.2 k`. -/
theorem isRadiusCaptureWinBool_eq_true_iff (I : FinGraph) (k : ℕ) :
    isRadiusCaptureWinBool I k = true ↔ IsRadiusCaptureWin I.2 k := by
  rw [isRadiusCaptureWinBool_def, isRadiusCaptureWinAdj_def, isRadiusCaptureWin_iff]
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true]
  refine ⟨fun ⟨c₁, hc₁, hall⟩ ↦ ⟨⟨c₁, hc₁⟩, fun r₁ ↦ ?_⟩,
    fun ⟨c₁, hc₁⟩ ↦ ⟨c₁.1, c₁.2, fun r₁ hr₁ ↦ ?_⟩⟩
  · exact (winTable_getD_iff I k ⟨c₁, hc₁⟩ r₁).mp (hall r₁.1 r₁.2)
  · exact (winTable_getD_iff I k c₁ ⟨r₁, hr₁⟩).mpr (hc₁ ⟨r₁, hr₁⟩)

/-- Sequential search over `k, k + 1, ..., k + rem - 1` returning the first `m` with
`isRadiusCaptureWinAdj n adj m = true`. -/
def findFirstWinAdj (n : ℕ) (adj : List Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | rem + 1, k =>
    if isRadiusCaptureWinAdj n adj k then some k else findFirstWinAdj n adj rem (k + 1)

lemma findFirstWinAdj_zero (n : ℕ) (adj : List Bool) (k : ℕ) :
    findFirstWinAdj n adj 0 k = none := by rfl

lemma findFirstWinAdj_succ (n : ℕ) (adj : List Bool) (rem k : ℕ) :
    findFirstWinAdj n adj (rem + 1) k =
      if isRadiusCaptureWinAdj n adj k then some k
      else findFirstWinAdj n adj rem (k + 1) := by rfl

private lemma findFirstWinAdj_eq_some_iff (n : ℕ) (adj : List Bool) (rem k m : ℕ) :
    findFirstWinAdj n adj rem k = some m ↔
      k ≤ m ∧ m < k + rem ∧ isRadiusCaptureWinAdj n adj m = true ∧
        ∀ j, k ≤ j → j < m → isRadiusCaptureWinAdj n adj j = false := by
  induction rem generalizing k with
  | zero => simp [findFirstWinAdj_zero]; omega
  | succ rem ih =>
    rw [findFirstWinAdj_succ]
    by_cases hwin : isRadiusCaptureWinAdj n adj k = true
    · simp only [hwin, ↓reduceIte, Option.some.injEq]
      refine ⟨?_, fun ⟨hk, _, hm, hprev⟩ ↦ ?_⟩
      · rintro rfl; exact ⟨le_rfl, by omega, hwin, fun j hj1 hj2 ↦ by omega⟩
      · by_contra hne
        have hlt : k < m := lt_of_le_of_ne hk hne
        have hfls := hprev k le_rfl hlt
        rw [hwin] at hfls
        cases hfls
    · have hfls : isRadiusCaptureWinAdj n adj k = false := Bool.eq_false_iff.mpr hwin
      simp only [hfls, Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
      refine ⟨fun ⟨hk1, hm, hwm, hall⟩ ↦ ⟨by omega, by omega, hwm, fun j hj1 hj2 ↦ ?_⟩,
        fun ⟨hk, hm, hwm, hall⟩ ↦ ?_⟩
      · by_cases hjk : j = k
        · subst hjk; exact hfls
        · exact hall j (by omega) hj2
      · have hne : k ≠ m := by rintro rfl; exact hwin hwm
        exact ⟨by omega, by omega, hwm, fun j hj1 hj2 ↦ hall j (by omega) hj2⟩

private lemma findFirstWinAdj_exists_some (n : ℕ) (adj : List Bool) (rem k m : ℕ)
    (hkm : k ≤ m) (hm : m < k + rem) (hwin : isRadiusCaptureWinAdj n adj m = true) :
    ∃ m₀, findFirstWinAdj n adj rem k = some m₀ := by
  induction rem generalizing k with
  | zero => omega
  | succ rem ih =>
    rw [findFirstWinAdj_succ]
    by_cases hk : isRadiusCaptureWinAdj n adj k = true
    · exact ⟨k, by simp [hk]⟩
    · have hne : k ≠ m := by rintro rfl; exact hk hwin
      simpa [hk] using ih (k + 1) (by omega) (by omega)

/-- Counting formulation of the radius capture number on connected graphs: number of radii
`k < n` for which `isRadiusCaptureWinAdj n adj k = false`. -/
def rcCountAdj (n : ℕ) (adj : List Bool) : ℕ :=
  ((List.range n).filter (fun k ↦ !(isRadiusCaptureWinAdj n adj k))).length

lemma rcCountAdj_def (n : ℕ) (adj : List Bool) :
    rcCountAdj n adj =
      ((List.range n).filter (fun k ↦ !(isRadiusCaptureWinAdj n adj k))).length := by rfl

/-- Constructive algorithm computing `radiusCaptureNumber I.2` on `I : FinGraph`: returns `⊤` if
disconnected, otherwise runs `findFirstWinAdj` over `k = 0, ..., n - 1` and returns the least
winning radius `k`. -/
noncomputable def radiusCaptureAlg (I : FinGraph) : ℕ∞ :=
  if isConnectedBool I then
    match findFirstWinAdj I.1 (encodeFinGraph I) I.1 0 with
    | some k => (k : ℕ∞)
    | none => ⊤
  else ⊤

lemma radiusCaptureAlg_def (I : FinGraph) :
    radiusCaptureAlg I =
      if isConnectedBool I then
        match findFirstWinAdj I.1 (encodeFinGraph I) I.1 0 with
        | some k => (k : ℕ∞)
        | none => ⊤
      else ⊤ := by rfl

/-- Exact correctness of `radiusCaptureAlg`: `radiusCaptureAlg I = radiusCaptureNumber I.2` for
every `I : FinGraph`. -/
theorem radiusCaptureAlg_eq (I : FinGraph) :
    radiusCaptureAlg I = radiusCaptureNumber I.2 := by
  rw [radiusCaptureAlg_def]
  by_cases hconn : I.2.Connected
  · have hb : isConnectedBool I = true := (isConnectedBool_eq_true_iff I).mpr hconn
    have hpos : 0 < I.1 :=
      (Fintype.card_pos_iff.mpr hconn.nonempty).trans_eq (Fintype.card_fin _)
    have hwin_pred : isRadiusCaptureWinAdj I.1 (encodeFinGraph I) (I.1 - 1) = true := by
      rw [← isRadiusCaptureWinBool_def, isRadiusCaptureWinBool_eq_true_iff]
      simpa using isRadiusCaptureWin_card_sub_one_of_connected hconn
    obtain ⟨m₀, hm₀⟩ :=
      findFirstWinAdj_exists_some I.1 (encodeFinGraph I) I.1 0 (I.1 - 1) (Nat.zero_le _)
        (by omega) hwin_pred
    simp only [hb, ↓reduceIte, hm₀]
    obtain ⟨_, _, hwin₀, hprev⟩ :=
      (findFirstWinAdj_eq_some_iff I.1 (encodeFinGraph I) I.1 0 m₀).mp hm₀
    symm
    rw [radiusCaptureNumber_eq_natCast_iff, ← isRadiusCaptureWinBool_eq_true_iff,
      isRadiusCaptureWinBool_def]
    refine ⟨hwin₀, fun hm0 ↦ ?_⟩
    rw [← isRadiusCaptureWinBool_eq_true_iff, isRadiusCaptureWinBool_def]
    have hfls := hprev (m₀ - 1) (Nat.zero_le _) (by omega)
    simp [hfls]
  · have hb : isConnectedBool I = false :=
      Bool.eq_false_iff.mpr ((isConnectedBool_eq_true_iff I).not.mpr hconn)
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact (radiusCaptureNumber_eq_top_of_not_connected hconn).symm

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- When `I.2.Connected`, `rcCountAdj I.1 (encodeFinGraph I)` equals
`(radiusCaptureNumber I.2).toNat`. -/
theorem rcCountAdj_eq_toNat {I : FinGraph} (hconn : I.2.Connected) :
    rcCountAdj I.1 (encodeFinGraph I) = (radiusCaptureNumber I.2).toNat := by
  have hlt : radiusCaptureNumber I.2 < I.1 := by
    simpa using radiusCaptureNumber_lt_card_of_connected hconn
  have hne : radiusCaptureNumber I.2 ≠ ⊤ := ne_top_of_lt hlt
  set k₀ : ℕ := (radiusCaptureNumber I.2).toNat
  have hcast : radiusCaptureNumber I.2 = (k₀ : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hk₀_lt : k₀ < I.1 := by
    rw [hcast, Nat.cast_lt] at hlt
    exact hlt
  have hpred : (fun k ↦ !(isRadiusCaptureWinAdj I.1 (encodeFinGraph I) k)) =
      (fun k ↦ decide (k < k₀)) := by
    funext k
    rw [← isRadiusCaptureWinBool_def, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isRadiusCaptureWinBool_eq_true_iff,
      decide_eq_true_eq, ← radiusCaptureNumber_le_iff, hcast, Nat.cast_le]
    omega
  rw [rcCountAdj_def, hpred]
  exact count_range_lt_eq I.1 k₀ (Nat.le_of_lt hk₀_lt)

end BooleanTables

/-! ### 3. Polynomial-Time Complexity in the Multi-Stack Turing Model -/

section PolyTimeComplexity

/-- Canonical prefix-free binary encoding of `ℕ∞`: `⊤ ↦ [false]` and `(k : ℕ) ↦ true :: k` in
unary `true` bits. -/
def encodeENat : ℕ∞ → List Bool :=
  WithTop.recTopCoe [false] (fun k ↦ true :: List.replicate k true)

lemma encodeENat_def (x : ℕ∞) :
    encodeENat x = WithTop.recTopCoe [false] (fun k ↦ true :: List.replicate k true) x := by rfl

@[simp, grind =]
lemma encodeENat_top : encodeENat ⊤ = [false] := by rfl

@[simp, grind =]
lemma encodeENat_natCast (k : ℕ) :
    encodeENat (k : ℕ∞) = true :: List.replicate k true := by rfl

/-- `encodeENat` is injective on `ℕ∞`. -/
theorem encodeENat_injective : Function.Injective encodeENat := by
  intro x y h
  by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
  · rw [hx, hy]
  · rw [hx, ← ENat.natCast_toNat hy, encodeENat_top, encodeENat_natCast] at h
    simp at h
  · rw [hy, ← ENat.natCast_toNat hx, encodeENat_top, encodeENat_natCast] at h
    simp at h
  · rw [← ENat.natCast_toNat hx, ← ENat.natCast_toNat hy] at h ⊢
    simp only [encodeENat_natCast, List.cons.injEq, true_and] at h
    have hlen := congrArg List.length h
    simp only [List.length_replicate] at hlen
    rw [hlen]

/-- Decision language `{(I, k) : FinGraph × ℕ | IsRadiusCaptureWin I.2 k}` (`c_k(G) \le 1`). -/
def isRadiusCaptureWinLanguage : Set (FinGraph × ℕ) :=
  {p : FinGraph × ℕ | IsRadiusCaptureWin p.1.2 p.2}

lemma isRadiusCaptureWinLanguage_def :
    isRadiusCaptureWinLanguage = {p : FinGraph × ℕ | IsRadiusCaptureWin p.1.2 p.2} := by rfl

@[simp, grind =]
theorem mem_isRadiusCaptureWinLanguage_iff {p : FinGraph × ℕ} :
    p ∈ isRadiusCaptureWinLanguage ↔ IsRadiusCaptureWin p.1.2 p.2 := Iff.rfl

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma p_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma p_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma p_le {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma p_min {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (p_le hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.le_of_not_ge h]

private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD

private lemma p_stepOrStay {α αΓ : Type} {ea : α → List αΓ}
    {nFn uFn vFn : α → ℕ} {adjFn : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit nFn)
    (hadj : ComputableInPolyTime ea (id : List Bool → List Bool) adjFn)
    (hu : ComputableInPolyTime ea unaryUnit uFn)
    (hv : ComputableInPolyTime ea unaryUnit vFn) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stepOrStayAt (nFn x) (adjFn x) (uFn x) (vFn x)) :=
  ((p_eq hu hv).or (p_getD hadj (p_add (p_mul hu hn) hv))).of_eq fun x ↦ by
    simp [stepOrStayAt_def, adjAt_def]

private lemma computableInPolyTime_encodeFinGraph_id :
    ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_card :
    ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) :=
  ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
    fun I ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_bfsStepTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × List Bool ↦ bfsStepTable p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hadj1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hprev1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hu1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 / q.1.1.1) := p_div psnd hn1
  have hv1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 % q.1.1.1) := p_mod psnd hn1
  have hcell : ComputableInPolyTime enc1 encodeBool
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        (List.range q.1.1.1).any fun w ↦
          q.1.2.getD ((q.2 / q.1.1.1) * q.1.1.1 + w) false &&
            stepOrStayAt q.1.1.1 q.1.1.2 w (q.2 % q.1.1.1)) :=
    hn1.exists_lt
      ((p_getD (pfst.comp hprev1)
          (p_add (p_mul (pfst.comp hu1) (pfst.comp hn1)) psnd)).and
        (p_stepOrStay (pfst.comp hn1) (pfst.comp hadj1) psnd (pfst.comp hv1)))
  exact ((p_mul hn0 hn0).build_bool_list hcell).of_eq fun p ↦ by rw [bfsStepTable_def]

private lemma computableInPolyTime_reachTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × ℕ ↦ reachTable p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ distZeroTable p.1.1) := by
    have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn
    exact ((p_mul hn hn).build_bool_list (p_eq (p_div psnd hn1) (p_mod psnd hn1))).of_eq
      fun p ↦ by rw [distZeroTable_def]
  let stepFn : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ bfsStepTable q.1.1.1.1 q.1.1.1.2 q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepFn :=
    ((((pfst.comp (pfst.comp (pfst.comp pfst))).prodMk
        (pfst.comp (pfst.comp (pfst.comp psnd)))).prodMk psnd).comp
      computableInPolyTime_bfsStepTable).of_eq fun _ ↦ rfl
  have hiter_eq : ∀ (p : (ℕ × List Bool) × ℕ) (j : ℕ),
      iterUnary stepFn (fun x ↦ distZeroTable x.1.1) p j = reachTable p.1.1 p.1.2 j := by
    intro p j
    induction j with
    | zero => rw [iterUnary_zero, reachTable_def, Function.iterate_zero_apply]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [stepFn]
      conv_rhs => rw [reachTable_def, Function.iterate_succ_apply', ← reachTable_def]
  have hlen : ∀ (p : (ℕ × List Bool) × ℕ) (j : ℕ), j ≤ p.2 →
      (iterUnary stepFn (fun x ↦ distZeroTable x.1.1) p j).length ≤
        (Polynomial.X ^ 2).eval (enc p).length := by
    intro p j _
    rw [hiter_eq, length_reachTable, Polynomial.eval_pow, Polynomial.eval_X, sq]
    simp only [enc, length_encodeProdList, length_unaryUnit, id_eq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (psnd.iterate_unary hinit hstep (Polynomial.X ^ 2) hlen).of_eq fun p ↦
    hiter_eq p p.2

private lemma computableInPolyTime_isConnectedAdj :
    ComputableInPolyTime
      (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBool
      (fun p : ℕ × List Bool ↦ isConnectedAdj p.1 p.2) := by
  let enc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have hpos : ComputableInPolyTime enc encodeBool (fun p ↦ decide (0 < p.1)) :=
    p_lt (pconst 0) pfst
  have hdist : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ reachTable p.1 p.2 (p.1 - 1)) :=
    ((computableInPolyTime_id enc).prodMk (p_sub pfst (pconst 1))).comp
      computableInPolyTime_reachTable
  have hall : ComputableInPolyTime enc encodeBool
      (fun p ↦
        (List.range (p.1 * p.1)).all fun idx ↦ (reachTable p.1 p.2 (p.1 - 1)).getD idx false) :=
    (p_mul pfst pfst).forall_lt (p_getD (pfst.comp hdist) psnd)
  exact (hpos.and hall).of_eq fun p ↦ by rw [isConnectedAdj_def]

/-- `isConnectedBool` is computable in polynomial time from `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_isConnectedBool :
    ComputableInPolyTime encodeFinGraph encodeBool isConnectedBool :=
  ((computableInPolyTime_finGraph_card.prodMk computableInPolyTime_encodeFinGraph_id).comp
    computableInPolyTime_isConnectedAdj).of_eq fun I ↦ by rw [isConnectedBool_def]; rfl

private lemma computableInPolyTime_robSafeTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) ↦
        robSafeTable p.1.1 p.1.2 p.2.1 p.2.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let enc1 := encodeProdList enc unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hadj1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hdist1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2.1) :=
    pfst.comp (psnd.comp pfst)
  have hwin1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2.2) :=
    pfst.comp (psnd.comp psnd)
  have hc'1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 / q.1.1.1) := p_div psnd hn1
  have hr1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 % q.1.1.1) := p_mod psnd hn1
  have hall : ComputableInPolyTime enc1 encodeBool
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ ↦
        (List.range q.1.1.1).all fun r' ↦
          !stepOrStayAt q.1.1.1 q.1.1.2 (q.2 % q.1.1.1) r' ||
            q.1.2.2.getD ((q.2 / q.1.1.1) * q.1.1.1 + r') false) :=
    hn1.forall_lt
      ((p_stepOrStay (pfst.comp hn1) (pfst.comp hadj1) (pfst.comp hr1) psnd).not.or
        (p_getD (pfst.comp hwin1) (p_add (p_mul (pfst.comp hc'1) (pfst.comp hn1)) psnd)))
  exact ((p_mul hn0 hn0).build_bool_list ((p_getD hdist1 psnd).or hall)).of_eq
    fun p ↦ by rw [robSafeTable_def]

private lemma computableInPolyTime_copWinNextTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) ↦
        copWinNextTable p.1.1 p.1.2 p.2.1 p.2.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let enc1 := encodeProdList enc unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hadj1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hwin1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2.1) :=
    pfst.comp (psnd.comp pfst)
  have hrs1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2.2) :=
    pfst.comp (psnd.comp psnd)
  have hc1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 / q.1.1.1) := p_div psnd hn1
  have hr1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2 % q.1.1.1) := p_mod psnd hn1
  have hex : ComputableInPolyTime enc1 encodeBool
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) × ℕ ↦
        (List.range q.1.1.1).any fun c' ↦
          stepOrStayAt q.1.1.1 q.1.1.2 (q.2 / q.1.1.1) c' &&
            q.1.2.2.getD (c' * q.1.1.1 + q.2 % q.1.1.1) false) :=
    hn1.exists_lt
      ((p_stepOrStay (pfst.comp hn1) (pfst.comp hadj1) (pfst.comp hc1) psnd).and
        (p_getD (pfst.comp hrs1) (p_add (p_mul psnd (pfst.comp hn1)) (pfst.comp hr1))))
  exact ((p_mul hn0 hn0).build_bool_list ((p_getD hwin1 psnd).or hex)).of_eq
    fun p ↦ by rw [copWinNextTable_def]

private lemma computableInPolyTime_winStepTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × (List Bool × List Bool) ↦
        winStepTable p.1.1 p.1.2 p.2.1 p.2.2) :=
  ((pfst.prodMk ((psnd.comp psnd).prodMk computableInPolyTime_robSafeTable)).comp
    computableInPolyTime_copWinNextTable).of_eq fun p ↦ by rw [winStepTable_def]; rfl

private lemma computableInPolyTime_winTable :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool)
      (fun p : (ℕ × List Bool) × ℕ ↦ winTable p.1.1 p.1.2 p.2) := by
  let encX := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  have hnX : ComputableInPolyTime encX unaryUnit (fun x ↦ x.1.1) := pfst.comp pfst
  let stepFn : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ winStepTable q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encX unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepFn :=
    ((((pfst.comp (pfst.comp pfst)).prodMk
        ((pfst.comp (pfst.comp psnd)).prodMk psnd)).comp
      computableInPolyTime_winStepTable)).of_eq fun _ ↦ rfl
  have hiter_eq : ∀ (x : (ℕ × List Bool) × List Bool) (j : ℕ),
      iterUnary stepFn Prod.snd x j = (winStepTable x.1.1 x.1.2 x.2)^[j] x.2 := by
    intro x j
    induction j with
    | zero => rw [iterUnary_zero, Function.iterate_zero_apply]
    | succ j ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']
  have hlen : ∀ (x : (ℕ × List Bool) × List Bool) (j : ℕ), j ≤ x.1.1 * x.1.1 →
      (iterUnary stepFn Prod.snd x j).length ≤
        (Polynomial.X ^ 2 + Polynomial.X).eval (encX x).length := by
    intro x j _
    rw [hiter_eq]
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, encX, length_encodeProdList, length_unaryUnit, id_eq]
      omega
    | succ j =>
      rw [Function.iterate_succ_apply', length_winStepTable, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, sq]
      simp only [encX, length_encodeProdList, length_unaryUnit, id_eq]
      exact (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.le_add_right _ _)
  have haux : ComputableInPolyTime encX (id : List Bool → List Bool)
      (fun x ↦ (winStepTable x.1.1 x.1.2 x.2)^[x.1.1 * x.1.1] x.2) :=
    ((p_mul hnX hnX).iterate_unary psnd hstep (Polynomial.X ^ 2 + Polynomial.X) hlen).of_eq
      fun x ↦ hiter_eq x (x.1.1 * x.1.1)
  have hdist : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ reachTable p.1.1 p.1.2 (min p.2 p.1.1)) :=
    ((pfst.prodMk (p_min psnd (pfst.comp pfst))).comp computableInPolyTime_reachTable).of_eq
      fun _ ↦ rfl
  exact ((pfst.prodMk hdist).comp haux).of_eq fun p ↦ by rw [winTable_def]; rfl

private lemma computableInPolyTime_isRadiusCaptureWinAdj :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      encodeBool
      (fun p : (ℕ × List Bool) × ℕ ↦ isRadiusCaptureWinAdj p.1.1 p.1.2 p.2) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hn0
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.1.1.1) := pfst.comp hn1
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun r ↦ winTable r.1.1.1.1 r.1.1.1.2 r.1.1.2) :=
    (pfst.comp pfst).comp computableInPolyTime_winTable
  exact (hn0.exists_lt (hn1.forall_lt
    (p_getD hw2 (p_add (p_mul (pfst.comp psnd) hn2) psnd)))).of_eq
    fun p ↦ by rw [isRadiusCaptureWinAdj_def]; rfl

/-- `isRadiusCaptureWinBool` is computable in polynomial time on `(I, k) : FinGraph × ℕ`. -/
theorem computableInPolyTime_isRadiusCaptureWinBool :
    ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit) encodeBool
      (fun p : FinGraph × ℕ ↦ isRadiusCaptureWinBool p.1 p.2) :=
  ((((pfst.comp computableInPolyTime_finGraph_card).prodMk
      (pfst.comp computableInPolyTime_encodeFinGraph_id)).prodMk psnd).comp
    computableInPolyTime_isRadiusCaptureWinAdj).of_eq
    fun p ↦ by rw [isRadiusCaptureWinBool_def]; rfl

/-- Deciding whether `IsRadiusCaptureWin I.2 k` (`c_k(G) \le 1`) belongs to `Computability.InP`
under `(encodeProdList SimpleGraph.encodeFinGraph Computability.unaryUnit)`. -/
theorem inP_isRadiusCaptureWinLanguage :
    InP (encodeProdList encodeFinGraph unaryUnit) isRadiusCaptureWinLanguage :=
  inP_iff.mpr ⟨fun p ↦ isRadiusCaptureWinBool p.1 p.2,
    fun p ↦ by rw [mem_isRadiusCaptureWinLanguage_iff, ← isRadiusCaptureWinBool_eq_true_iff],
    computableInPolyTime_isRadiusCaptureWinBool⟩

/-- Deciding whether `radiusCaptureNumber I.2 ≤ k` belongs to `Computability.InP`. -/
theorem inP_radiusCaptureNumber_le :
    InP (encodeProdList encodeFinGraph unaryUnit)
      {p : FinGraph × ℕ | radiusCaptureNumber p.1.2 ≤ p.2} := by
  have heq :
      {p : FinGraph × ℕ | radiusCaptureNumber p.1.2 ≤ p.2} = isRadiusCaptureWinLanguage := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_isRadiusCaptureWinLanguage_iff, radiusCaptureNumber_le_iff]
  rw [heq]
  exact inP_isRadiusCaptureWinLanguage

/-- Computing `radiusCaptureNumber I.2 : ℕ∞` from `SimpleGraph.encodeFinGraph` (with output
encoding `encodeENat`) is in deterministic polynomial time (`Computability.ComputableInPolyTime`).
-/
theorem computableInPolyTime_radiusCaptureNumber :
    ComputableInPolyTime encodeFinGraph encodeENat
      (fun I : FinGraph ↦ radiusCaptureNumber I.2) := by
  have hrc : ComputableInPolyTime encodeFinGraph unaryUnit
      (fun I : FinGraph ↦ rcCountAdj I.1 (encodeFinGraph I)) := by
    have hP : ComputableInPolyTime (encodeProdList encodeFinGraph unaryUnit) encodeBool
        (fun p : FinGraph × ℕ ↦ !(isRadiusCaptureWinBool p.1 p.2)) :=
      computableInPolyTime_isRadiusCaptureWinBool.not
    exact (computableInPolyTime_finGraph_card.count_lt hP).of_eq fun I ↦ by
      simp [rcCountAdj_def, isRadiusCaptureWinBool_def]
  have hrep : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool)
      (fun I : FinGraph ↦ List.replicate (rcCountAdj I.1 (encodeFinGraph I)) true) :=
    ((hrc.prodMk (pconst true)).comp computableInPolyTime_list_replicate).of_eq fun _ ↦ rfl
  have hcons : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool)
      (fun I : FinGraph ↦ true :: List.replicate (rcCountAdj I.1 (encodeFinGraph I)) true) :=
    (((pconst true).prodMk hrep).comp computableInPolyTime_list_cons).of_eq fun _ ↦ rfl
  have hout : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool)
      (fun I : FinGraph ↦
        if isConnectedBool I then true :: List.replicate (rcCountAdj I.1 (encodeFinGraph I)) true
        else [false]) :=
    ComputableInPolyTime.ite computableInPolyTime_isConnectedBool hcons (pconst [false])
  refine of_encode_eq (hout.of_eq fun I ↦ ?_)
  by_cases hconn : I.2.Connected
  · have hb : isConnectedBool I = true := (isConnectedBool_eq_true_iff I).mpr hconn
    have hlt : radiusCaptureNumber I.2 < I.1 := by
      simpa using radiusCaptureNumber_lt_card_of_connected hconn
    have hne : radiusCaptureNumber I.2 ≠ ⊤ := ne_top_of_lt hlt
    have hcast : radiusCaptureNumber I.2 = ((radiusCaptureNumber I.2).toNat : ℕ∞) :=
      (ENat.natCast_toNat hne).symm
    rw [hcast, encodeENat_natCast, rcCountAdj_eq_toNat hconn]
    simp [hb]
  · have hb : isConnectedBool I = false :=
      Bool.eq_false_iff.mpr ((isConnectedBool_eq_true_iff I).not.mpr hconn)
    rw [radiusCaptureNumber_eq_top_of_not_connected hconn, encodeENat_top]
    simp [hb]

end PolyTimeComplexity

/-! ### 4. Explicit $O(n^6)$ Primitive Operation Bound (Corollary 5) -/

section OperationCount

/-- Primitive table-cell checks in one BFS step on an `n × n` table: `n^2` target pairs, each
scanning `n` intermediate vertices plus the stay check (`n^2 * (n + 1)`). -/
def bfsStepOps (n : ℕ) : ℕ :=
  n ^ 2 * (n + 1)

lemma bfsStepOps_def (n : ℕ) : bfsStepOps n = n ^ 2 * (n + 1) := by rfl

/-- Primitive operations in `reachTable n adj m`: `n^2` initialization checks plus `m` BFS
rounds. -/
def reachInOps (n m : ℕ) : ℕ :=
  n ^ 2 + m * bfsStepOps n

lemma reachInOps_def (n m : ℕ) : reachInOps n m = n ^ 2 + m * bfsStepOps n := by rfl

/-- Primitive operations in `isConnectedAdj n adj`: `0 < n` test, `reachInOps n (n - 1)`, and
`n^2` table reads. -/
def isConnectedOps (n : ℕ) : ℕ :=
  1 + reachInOps n (n - 1) + n ^ 2

lemma isConnectedOps_def (n : ℕ) : isConnectedOps n = 1 + reachInOps n (n - 1) + n ^ 2 := by rfl

/-- Primitive operations in one 2-pass retro-analysis round (`winStepTable n adj`):
`n^2 * (n + 1)` for Pass 1 (`robSafeTable`) plus `n^2 * (n + 1)` for Pass 2. -/
def winRoundOps (n : ℕ) : ℕ :=
  2 * (n ^ 2 * (n + 1))

lemma winRoundOps_def (n : ℕ) : winRoundOps n = 2 * (n ^ 2 * (n + 1)) := by rfl

/-- Primitive operations in `winTable n adj k`: `reachInOps n (min k n)` plus `n^2` rounds of
`winRoundOps n`. -/
def winTableOps (n k : ℕ) : ℕ :=
  reachInOps n (min k n) + (n * n) * winRoundOps n

lemma winTableOps_def (n k : ℕ) :
    winTableOps n k = reachInOps n (min k n) + (n * n) * winRoundOps n := by rfl

/-- Primitive operations in `isRadiusCaptureWinAdj n adj k`: `winTableOps n k` plus `n^2` final
existential/universal table checks (total $O(n^5)$ per `k`). -/
def isRadiusCaptureWinOps (n k : ℕ) : ℕ :=
  winTableOps n k + n ^ 2

lemma isRadiusCaptureWinOps_def (n k : ℕ) :
    isRadiusCaptureWinOps n k = winTableOps n k + n ^ 2 := by rfl

/-- Operation counter mirroring `findFirstWinAdj n adj rem k` step-for-step, halting on the first
radius `k` where `isRadiusCaptureWinAdj n adj k = true`. -/
def findFirstWinOpsAdj (n : ℕ) (adj : List Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rem + 1, k =>
    isRadiusCaptureWinOps n k +
      if isRadiusCaptureWinAdj n adj k then 0 else findFirstWinOpsAdj n adj rem (k + 1)

lemma findFirstWinOpsAdj_zero (n : ℕ) (adj : List Bool) (k : ℕ) :
    findFirstWinOpsAdj n adj 0 k = 0 := by rfl

lemma findFirstWinOpsAdj_succ (n : ℕ) (adj : List Bool) (rem k : ℕ) :
    findFirstWinOpsAdj n adj (rem + 1) k =
      isRadiusCaptureWinOps n k +
        if isRadiusCaptureWinAdj n adj k then 0
        else findFirstWinOpsAdj n adj rem (k + 1) := by rfl

/-- Total primitive operation count of `radiusCaptureAlg I` on `I : FinGraph`. -/
noncomputable def radiusCaptureOps (I : FinGraph) : ℕ :=
  isConnectedOps I.1 +
    if isConnectedBool I then findFirstWinOpsAdj I.1 (encodeFinGraph I) I.1 0 else 0

lemma radiusCaptureOps_def (I : FinGraph) :
    radiusCaptureOps I =
      isConnectedOps I.1 +
        if isConnectedBool I then findFirstWinOpsAdj I.1 (encodeFinGraph I) I.1 0 else 0 := by
  rfl

/-- Exact polynomial upper bound `isRadiusCaptureWinOps n k ≤ 2 * n^5 + 3 * n^4 + n^3 + 2 * n^2`
valid for all `n, k : ℕ`. -/
theorem isRadiusCaptureWinOps_le_poly (n k : ℕ) :
    isRadiusCaptureWinOps n k ≤ 2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2 := by
  have hmin : min k n ≤ n := min_le_right k n
  have hreach : reachInOps n (min k n) ≤ n ^ 2 + n * (n ^ 2 * (n + 1)) := by
    rw [reachInOps_def, bfsStepOps_def]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hmin) _
  rw [isRadiusCaptureWinOps_def, winTableOps_def, winRoundOps_def]
  have hring : n ^ 2 + n * (n ^ 2 * (n + 1)) + n * n * (2 * (n ^ 2 * (n + 1))) + n ^ 2 =
      2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2 := by ring
  omega

/-- $O(n^5)$ bound for checking $c_k(G) \le 1$ on an $n$-vertex graph (`1 ≤ n`). -/
theorem isRadiusCaptureWinOps_le (n k : ℕ) (hn : 1 ≤ n) :
    isRadiusCaptureWinOps n k ≤ 8 * n ^ 5 := by
  have hpoly := isRadiusCaptureWinOps_le_poly n k
  have hp2 : n ^ 2 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by omega)
  have hp3 : n ^ 3 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by omega)
  have hp4 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by omega)
  omega

private lemma isConnectedOps_le_poly (n : ℕ) :
    isConnectedOps n ≤ 1 + n ^ 4 + n ^ 3 + 2 * n ^ 2 := by
  rw [isConnectedOps_def, reachInOps_def, bfsStepOps_def]
  have hsub : n - 1 ≤ n := Nat.sub_le n 1
  have hm : (n - 1) * (n ^ 2 * (n + 1)) ≤ n * (n ^ 2 * (n + 1)) :=
    Nat.mul_le_mul_right _ hsub
  have hring : 1 + (n ^ 2 + n * (n ^ 2 * (n + 1))) + n ^ 2 =
      1 + n ^ 4 + n ^ 3 + 2 * n ^ 2 := by ring
  omega

private lemma findFirstWinOpsAdj_le (n : ℕ) (adj : List Bool) (rem k : ℕ) :
    findFirstWinOpsAdj n adj rem k ≤ rem * (2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2) := by
  induction rem generalizing k with
  | zero => simp [findFirstWinOpsAdj_zero]
  | succ rem ih =>
    rw [findFirstWinOpsAdj_succ, Nat.succ_mul]
    have hstep := isRadiusCaptureWinOps_le_poly n k
    have hrest :
        (if isRadiusCaptureWinAdj n adj k then 0 else findFirstWinOpsAdj n adj rem (k + 1)) ≤
          rem * (2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2) := by
      split_ifs
      · exact Nat.zero_le _
      · exact ih (k + 1)
    omega

private lemma radiusCaptureOps_le_poly (I : FinGraph) :
    radiusCaptureOps I ≤
      2 * I.1 ^ 6 + 3 * I.1 ^ 5 + 2 * I.1 ^ 4 + 3 * I.1 ^ 3 + 2 * I.1 ^ 2 + 1 := by
  let n := I.1
  have hconn := isConnectedOps_le_poly n
  have hfind :
      (if isConnectedBool I then findFirstWinOpsAdj n (encodeFinGraph I) n 0 else 0) ≤
        n * (2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2) := by
    split_ifs
    · exact findFirstWinOpsAdj_le n (encodeFinGraph I) n 0
    · exact Nat.zero_le _
  have hsum :
      (1 + n ^ 4 + n ^ 3 + 2 * n ^ 2) + n * (2 * n ^ 5 + 3 * n ^ 4 + n ^ 3 + 2 * n ^ 2) =
        2 * n ^ 6 + 3 * n ^ 5 + 2 * n ^ 4 + 3 * n ^ 3 + 2 * n ^ 2 + 1 := by ring
  change radiusCaptureOps I ≤
    2 * n ^ 6 + 3 * n ^ 5 + 2 * n ^ 4 + 3 * n ^ 3 + 2 * n ^ 2 + 1
  rw [radiusCaptureOps_def, ← hsum]
  exact Nat.add_le_add hconn hfind

/-- Corollary, explicit $O(n^6)$ bound for all graphs `I : FinGraph`
(including `I.1 = 0`). -/
theorem radiusCaptureOps_le_O_n6 (I : FinGraph) :
    radiusCaptureOps I ≤ 4 * (I.1 + 1) ^ 6 := by
  let n := I.1
  have htot : radiusCaptureOps I ≤
      2 * n ^ 6 + 3 * n ^ 5 + 2 * n ^ 4 + 3 * n ^ 3 + 2 * n ^ 2 + 1 :=
    radiusCaptureOps_le_poly I
  have hexp :
      4 * (n + 1) ^ 6 = 4 * n ^ 6 + 24 * n ^ 5 + 60 * n ^ 4 + 80 * n ^ 3 + 60 * n ^ 2 +
        24 * n + 4 := by ring
  change radiusCaptureOps I ≤ 4 * (n + 1) ^ 6
  rw [hexp]
  omega

/-- Corollary, homogeneous $O(n^6)$ bound for every nonempty graph
(`1 ≤ I.1`): `radiusCaptureOps I ≤ 13 * I.1 ^ 6`. -/
theorem radiusCaptureOps_le_mul_pow_six (I : FinGraph) (hn : 1 ≤ I.1) :
    radiusCaptureOps I ≤ 13 * I.1 ^ 6 := by
  let n := I.1
  have htot : radiusCaptureOps I ≤
      2 * n ^ 6 + 3 * n ^ 5 + 2 * n ^ 4 + 3 * n ^ 3 + 2 * n ^ 2 + 1 :=
    radiusCaptureOps_le_poly I
  have hp0 : 1 ≤ n ^ 6 := one_le_pow₀ hn
  have hp2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)
  have hp3 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)
  have hp4 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)
  have hp5 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by omega)
  change radiusCaptureOps I ≤ 13 * n ^ 6
  omega

end OperationCount

/-! ### 5. Non-Vacuity and Concrete Witnesses -/

section Witnesses

/-- Positive witness: `(⟨1, ⊥⟩, 0)` belongs to `isRadiusCaptureWinLanguage` (`rc(K₁) = 0`). -/
theorem mem_isRadiusCaptureWinLanguage_k1 :
    ((⟨1, ⊥⟩ : FinGraph), 0) ∈ isRadiusCaptureWinLanguage := by
  rw [mem_isRadiusCaptureWinLanguage_iff, ← radiusCaptureNumber_le_iff,
    radiusCaptureNumber_of_subsingleton]
  simp

/-- Negative witness: `(⟨2, ⊥⟩, 5)` does not belong to `isRadiusCaptureWinLanguage` since the
edgeless $2$-vertex graph is disconnected. -/
theorem not_mem_isRadiusCaptureWinLanguage_bot2 :
    ((⟨2, ⊥⟩ : FinGraph), 5) ∉ isRadiusCaptureWinLanguage := by
  rw [mem_isRadiusCaptureWinLanguage_iff]
  refine not_isRadiusCaptureWin_of_not_connected ?_ 5
  intro hconn
  have hr : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := hconn 0 1
  obtain ⟨w⟩ := hr
  cases w with
  | cons hadj _ => exact hadj

/-- `cycleGraph 4` does not belong to `\mathcal{CWRC}(0)`: the robber stays at the opposite
vertex (distance `2` from the cop). -/
theorem not_mem_isRadiusCaptureWinLanguage_cycle4_zero :
    ((⟨4, cycleGraph 4⟩ : FinGraph), 0) ∉ isRadiusCaptureWinLanguage := by
  rw [mem_isRadiusCaptureWinLanguage_iff]
  refine not_isRadiusCaptureWin_of_invariant (fun c r : Fin 4 ↦ c + 2 = r) ?_ ?_ ?_
  · intro c₁; exact ⟨c₁ + 2, rfl⟩
  · intro c r hcr hd
    rw [Nat.cast_zero, nonpos_iff_eq_zero] at hd
    have heq := SimpleGraph.edist_eq_zero_iff.mp hd
    subst hcr
    fin_cases c <;> simp at heq
  · intro c r c' hcr hc'
    have hstep : ∃ r' : Fin 4, (cycleGraph 4).IsStepOrStay r r' ∧ c' + 2 = r' := by
      refine ⟨c' + 2, ?_, rfl⟩
      subst hcr
      rcases SimpleGraph.isStepOrStay_iff.mp hc' with rfl | hadj
      · exact SimpleGraph.isStepOrStay_refl _ _
      · refine .inr ?_
        fin_cases c <;> fin_cases c' <;> revert hadj <;> decide
    refine ⟨fun hd ↦ ?_, hstep⟩
    rw [Nat.cast_zero, nonpos_iff_eq_zero] at hd
    have heq := SimpleGraph.edist_eq_zero_iff.mp hd
    subst hcr
    rcases SimpleGraph.isStepOrStay_iff.mp hc' with rfl | hadj
    · fin_cases c <;> simp at heq
    · fin_cases c <;> fin_cases c' <;> revert hadj heq <;> decide

/-- `(⟨4, cycleGraph 4⟩, 1)` belongs to `isRadiusCaptureWinLanguage` (`rc(C₄) = 1`). -/
theorem mem_isRadiusCaptureWinLanguage_cycle4_one :
    ((⟨4, cycleGraph 4⟩ : FinGraph), 1) ∈ isRadiusCaptureWinLanguage := by
  rw [mem_isRadiusCaptureWinLanguage_iff]
  refine isRadiusCaptureWin_iff.mpr ⟨0, fun r₁ ↦ ?_⟩
  fin_cases r₁
  · exact .caught (by simp)
  · exact .caught ((SimpleGraph.edist_le
      (Walk.cons (by decide : (cycleGraph 4).Adj 0 1) .nil)).trans (by simp))
  · refine .copWin (.inr (by decide : (cycleGraph 4).Adj 0 1)) ?_
    exact (SimpleGraph.edist_le
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2) .nil)).trans (by simp)
  · exact .caught ((SimpleGraph.edist_le
      (Walk.cons (by decide : (cycleGraph 4).Adj 0 3) .nil)).trans (by simp))

/-- Exact value witness: `radiusCaptureNumber (cycleGraph 4) = 1`. -/
theorem radiusCaptureNumber_cycle4 :
    radiusCaptureNumber (cycleGraph 4) = 1 := by
  rw [← Nat.cast_one, radiusCaptureNumber_eq_natCast_iff]
  refine ⟨mem_isRadiusCaptureWinLanguage_cycle4_one, fun _ ↦
    not_mem_isRadiusCaptureWinLanguage_cycle4_zero⟩

/-- Algorithmic witness: `radiusCaptureAlg ⟨4, cycleGraph 4⟩ = 1`. -/
theorem radiusCaptureAlg_cycle4 :
    radiusCaptureAlg ⟨4, cycleGraph 4⟩ = 1 := by
  rw [radiusCaptureAlg_eq]
  exact radiusCaptureNumber_cycle4

end Witnesses

end Papers.arxiv_2502_10136
