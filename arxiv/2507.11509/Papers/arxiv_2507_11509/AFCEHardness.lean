module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2507_11509.Clause3
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of AFCE and AFCCE in Two-Player Chance-Free Games

Formalization of `sec-lower_bound-AFCEAFCCE.tex` (Proposition 2 / `prop:AFCE` hardness):

* Constructs the two-player chance-free game `afceHardGame ψ` (`G_ψ`) with spoiler player `0`
  and formula player `1`, proving validity (`afceHardGame_valid`), `lem_pure_AFCE`
  (`lem:pure AFCE`), `lem_no_satisfiable_AFCE` (`lem:no satisfiable AFCE`), and `cor_AFCE` /
  `cor_AFCCE` (`cor:AFCE`).
* Proves `ComputableInPolyTime` for the reduction from `ThreeSAT`, establishing `NPHard` for
  `AFCEThresholdTwoPlayerNoChance`, `AFCCEThresholdTwoPlayerNoChance`,
  `PureAFCEAnyTwoPlayerNoChance`, `PureAFCCEAnyTwoPlayerNoChance`, `AFCEThreshold`, and
  `AFCCEThreshold`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime Finset

/-! ### Construction of `G_φ` (`sec-lower_bound-AFCEAFCCE.tex`) -/

/-- The two-player chance-free game `G_ψ` from `sec-lower_bound-AFCEAFCCE.tex` for a list `ψ`
of 3-clauses:
* Node `0` (root `R`): spoiler (player `0`, infoSet `0`) picks `end` (`0 → node 1`) or clause
  `k` (`k + 1 → node 2 + 10 * k`).
* Node `1`: `end` leaf with payoff `(-1, 2)`.
* Node `2 + 10 * k` (`C_k`): spoiler (player `0`, infoSet `k + 1`) picks literal `j ∈ {0,1,2}`.
* Node `2 + 10 * k + 1 + 3 * j` (`N_{k,j}`): `φ`-player (player `1`, infoSet `x`) picks
  `false` (`0`) or `true` (`1`), yielding `(-1, 2)` if satisfied and `(0, 0)` otherwise. -/
@[expose] def afceHardGame (ψ : List Clause3) : EFG :=
  let root := NodeSpec.decision 0 0 (1 :: (List.range ψ.length).map fun k => 2 + 10 * k)
  let endLeaf := NodeSpec.leaf [-1, 2]
  let body := (List.range ψ.length).flatMap fun k =>
    clauseGadgetNodes (2 + 10 * k) (k + 1) (ψ.getD k ((0, true), (0, true), (0, true)))
      [-1, 2] [0, 0]
  ⟨2, root :: endLeaf :: body⟩

/-- Instance pairing `afceHardGame ψ` with social welfare `[1, 1]` and threshold `1`. -/
@[expose] def afceHardInstance (ψ : List Clause3) : EFGInstance :=
  ⟨afceHardGame ψ, [1, 1], 1⟩

/-! ### Explicit Node Indexing & Validity of `afceHardGame` -/

theorem afceHardGame_nodes_length (ψ : List Clause3) :
    (afceHardGame ψ).nodes.length = 2 + 10 * ψ.length := by
  unfold afceHardGame
  simp only [List.length_cons]
  rw [length_flatMap_const (List.range ψ.length) _ 10 (fun _ _ => length_clauseGadgetNodes ..)]
  simp only [List.length_range]
  ring

private theorem afceHardGame_getElem_zero (ψ : List Clause3) :
    (afceHardGame ψ).nodes[0]'(by rw [afceHardGame_nodes_length]; omega) =
      .decision 0 0 (1 :: (List.range ψ.length).map fun k => 2 + 10 * k) := rfl

private theorem afceHardGame_getElem_one (ψ : List Clause3) :
    (afceHardGame ψ).nodes[1]'(by rw [afceHardGame_nodes_length]; omega) =
      .leaf [-1, 2] := rfl

private theorem afceHardGame_getElem_body (ψ : List Clause3) {k r : ℕ}
    (hk : k < ψ.length) (hr : r < 10) :
    (afceHardGame ψ).nodes[2 + 10 * k + r]'(by rw [afceHardGame_nodes_length]; omega) =
      (clauseGadgetNodes (2 + 10 * k) (k + 1) ψ[k] [-1, 2] [0, 0])[r]'(by
        rw [length_clauseGadgetNodes]; exact hr) := by
  let body := (List.range ψ.length).flatMap fun k =>
    clauseGadgetNodes (2 + 10 * k) (k + 1)
      (ψ.getD k ((0, true), (0, true), (0, true))) [-1, 2] [0, 0]
  have hlt : 10 * k + r < body.length := by
    dsimp only [body]
    rw [length_flatMap_const _ _ 10 (fun _ _ => length_clauseGadgetNodes ..), List.length_range]
    omega
  have hstep := getElem_flatMap_const (List.range ψ.length)
    (fun k => clauseGadgetNodes (2 + 10 * k) (k + 1)
      (ψ.getD k ((0, true), (0, true), (0, true))) [-1, 2] [0, 0])
    10 (by omega) (fun _ _ => length_clauseGadgetNodes ..) (10 * k + r) hlt
  have hdiv : (10 * k + r) / 10 = k := by omega
  have hmod : (10 * k + r) % 10 = r := by omega
  have hgetD : ψ.getD k ((0, true), (0, true), (0, true)) = ψ[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hidx : (afceHardGame ψ).nodes[2 + 10 * k + r]'(by rw [afceHardGame_nodes_length]; omega) =
      body[10 * k + r]'hlt := by
    have hopt : (afceHardGame ψ).nodes[2 + 10 * k + r]? = body[10 * k + r]? := by
      unfold afceHardGame
      change (NodeSpec.decision 0 0 (1 :: (List.range ψ.length).map fun k => 2 + 10 * k) ::
          NodeSpec.leaf [-1, 2] :: body)[2 + 10 * k + r]? = body[10 * k + r]?
      rw [show 2 + 10 * k + r = (10 * k + r) + 1 + 1 by omega]
      simp only [List.getElem?_cons_succ]
    rw [List.getElem?_eq_getElem (by rw [afceHardGame_nodes_length]; omega),
      List.getElem?_eq_getElem hlt] at hopt
    exact Option.some.inj hopt
  rw [hidx]
  dsimp only [body]
  rw [hstep]
  simp only [List.getElem_range, hdiv, hmod, hgetD]

private theorem afceHardGame_clause_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    (afceHardGame ψ).nodes[2 + 10 * k]'(by rw [afceHardGame_nodes_length]; omega) =
      .decision 0 (k + 1) [2 + 10 * k + 1, 2 + 10 * k + 4, 2 + 10 * k + 7] := by
  simpa [clauseGadgetNodes_eq] using afceHardGame_getElem_body ψ hk (r := 0) (by omega)

private theorem afceHardGame_lit_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) (j : Fin 3) :
    (afceHardGame ψ).nodes[2 + 10 * k + 1 + 3 * j.1]'(by
      rw [afceHardGame_nodes_length]; omega) =
      .decision 1 (ψ[k].lit j).1 [2 + 10 * k + 2 + 3 * j.1, 2 + 10 * k + 3 + 3 * j.1] := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_zero] using
      afceHardGame_getElem_body ψ hk (r := 1) (by omega)
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_one] using
      afceHardGame_getElem_body ψ hk (r := 4) (by omega)
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_two] using
      afceHardGame_getElem_body ψ hk (r := 7) (by omega)

private theorem afceHardGame_leaf_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) :
    (afceHardGame ψ).nodes[2 + 10 * k + 2 + 3 * j.1 + b.toNat]'(by
      rw [afceHardGame_nodes_length]; have := j.2; cases b <;> simp <;> omega) =
      .leaf (if (ψ[k].lit j).2 = b then [-1, 2] else [0, 0]) := by
  have hr : 2 + 3 * j.1 + b.toNat < 10 := by
    have := j.2; cases b <;> simp <;> omega
  have h := afceHardGame_getElem_body ψ hk hr
  have hidx : 2 + 10 * k + 2 + 3 * j.1 + b.toNat = 2 + 10 * k + (2 + 3 * j.1 + b.toNat) := by
    omega
  simp only [hidx]
  rw [h]
  rcases j with ⟨j, hj⟩
  interval_cases j <;> cases b <;> simp [clauseGadgetNodes_eq, litGadgetNodes_eq] <;> rfl

/-- Five-way structural classification of every node in `afceHardGame ψ`. -/
private theorem afceHardGame_node_cases (ψ : List Clause3)
    (v : Fin (afceHardGame ψ).nodes.length) :
    (v.1 = 0 ∧ (afceHardGame ψ).nodes[v.1] =
      .decision 0 0 (1 :: (List.range ψ.length).map fun k => 2 + 10 * k)) ∨
    (v.1 = 1 ∧ (afceHardGame ψ).nodes[v.1] = .leaf [-1, 2]) ∨
    (∃ (k : ℕ) (_ : k < ψ.length), v.1 = 2 + 10 * k ∧ (afceHardGame ψ).nodes[v.1] =
      .decision 0 (k + 1) [2 + 10 * k + 1, 2 + 10 * k + 4, 2 + 10 * k + 7]) ∨
    (∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3), v.1 = 2 + 10 * k + 1 + 3 * j.1 ∧
      (afceHardGame ψ).nodes[v.1] =
        .decision 1 (ψ[k].lit j).1 [2 + 10 * k + 2 + 3 * j.1, 2 + 10 * k + 3 + 3 * j.1]) ∨
    (∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3) (b : Bool),
      v.1 = 2 + 10 * k + 2 + 3 * j.1 + b.toNat ∧
      (afceHardGame ψ).nodes[v.1] =
        .leaf (if (ψ[k].lit j).2 = b then [-1, 2] else [0, 0])) := by
  have hvlt : v.1 < 2 + 10 * ψ.length := (afceHardGame_nodes_length ψ) ▸ v.2
  by_cases hv0 : v.1 = 0
  · exact Or.inl ⟨hv0, by simp only [hv0]; exact afceHardGame_getElem_zero ψ⟩
  · by_cases hv1 : v.1 = 1
    · exact Or.inr (Or.inl ⟨hv1, by simp only [hv1]; exact afceHardGame_getElem_one ψ⟩)
    · set k := (v.1 - 2) / 10
      set r := (v.1 - 2) % 10
      have hk : k < ψ.length := by omega
      have hr : r < 10 := by omega
      have hv_eq : v.1 = 2 + 10 * k + r := by omega
      interval_cases r
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, by omega, by
          simp only [show v.1 = 2 + 10 * k by omega]; exact afceHardGame_clause_node ψ hk⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, ⟨0, by omega⟩, by omega, by
          simp only [show v.1 = 2 + 10 * k + 1 + 3 * 0 by omega]
          exact afceHardGame_lit_node ψ hk ⟨0, by omega⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨0, by omega⟩, false, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 0 + false.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨0, by omega⟩ false⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨0, by omega⟩, true, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 0 + true.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨0, by omega⟩ true⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, ⟨1, by omega⟩, by omega, by
          simp only [show v.1 = 2 + 10 * k + 1 + 3 * 1 by omega]
          exact afceHardGame_lit_node ψ hk ⟨1, by omega⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨1, by omega⟩, false, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 1 + false.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨1, by omega⟩ false⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨1, by omega⟩, true, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 1 + true.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨1, by omega⟩ true⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, ⟨2, by omega⟩, by omega, by
          simp only [show v.1 = 2 + 10 * k + 1 + 3 * 2 by omega]
          exact afceHardGame_lit_node ψ hk ⟨2, by omega⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨2, by omega⟩, false, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 2 + false.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨2, by omega⟩ false⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ⟨2, by omega⟩, true, by simp [hv_eq], by
          simp only [show v.1 = 2 + 10 * k + 2 + 3 * 2 + true.toNat by simp [hv_eq]]
          exact afceHardGame_leaf_node ψ hk ⟨2, by omega⟩ true⟩)))

private theorem afceHardGame_children_mem_iff (ψ : List Clause3)
    (v : Fin (afceHardGame ψ).nodes.length) (u : ℕ) :
    u ∈ (afceHardGame ψ).nodes[v.1].children ↔
      (v.1 = 0 ∧ (u = 1 ∨ ∃ k < ψ.length, u = 2 + 10 * k)) ∨
      (∃ k < ψ.length, v.1 = 2 + 10 * k ∧ ∃ j : Fin 3, u = 2 + 10 * k + 1 + 3 * j.1) ∨
      (∃ k < ψ.length, ∃ j : Fin 3, v.1 = 2 + 10 * k + 1 + 3 * j.1 ∧
        (u = 2 + 10 * k + 2 + 3 * j.1 ∨ u = 2 + 10 * k + 3 + 3 * j.1)) := by
  rcases afceHardGame_node_cases ψ v with
    ⟨hv0, hget⟩ | ⟨hv1, hget⟩ | ⟨k, hk, hvk, hget⟩ |
    ⟨k, hk, j, hvj, hget⟩ | ⟨k, hk, j, b, hvb, hget⟩
  · rw [hget]
    simp only [NodeSpec.children_decision, List.mem_cons, List.mem_map, List.mem_range, hv0,
      true_and]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
    · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨k, _, h, _⟩ | ⟨k, _, j, h, _⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk, rfl⟩
      · omega
      · omega
  · rw [hget]
    simp only [NodeSpec.children_leaf, List.not_mem_nil, false_iff, not_or, not_and, not_exists]
    exact ⟨fun h => by omega, fun _ _ h => by omega, fun _ _ j h => by omega⟩
  · rw [hget]
    simp only [NodeSpec.children_decision, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl ⟨k, hk, hvk, ⟨0, by omega⟩, by simp⟩)
      · exact Or.inr (Or.inl ⟨k, hk, hvk, ⟨1, by omega⟩, by simp⟩)
      · exact Or.inr (Or.inl ⟨k, hk, hvk, ⟨2, by omega⟩, by simp⟩)
    · rintro (⟨h0, _⟩ | ⟨k', _, hk', ⟨j', hj'⟩, rfl⟩ | ⟨k', _, ⟨j', hj'⟩, hk', _⟩)
      · omega
      · have : k' = k := by omega
        subst this; interval_cases j' <;> simp
      · omega
  · rw [hget]
    have hjlt := j.2
    simp only [NodeSpec.children_decision, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inr ⟨k, hk, j, hvj, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨k, hk, j, hvj, Or.inr rfl⟩)
    · rintro (⟨h0, _⟩ | ⟨k', _, hk', _⟩ | ⟨k', _, j', hk', hu⟩)
      · omega
      · omega
      · have hj'lt := j'.2
        have hkeq : k' = k := by omega
        have hjeq : j' = j := Fin.ext (by omega)
        subst hkeq; subst hjeq; exact hu
  · rw [hget]
    rcases j with ⟨j, hj⟩
    simp only [NodeSpec.children_leaf, List.not_mem_nil, false_iff, not_or, not_and, not_exists]
    refine ⟨fun h => by omega, ?_, ?_⟩
    · intro k' _ h; interval_cases j <;> cases b <;> simp at hvb <;> omega
    · intro k' _ ⟨j', hj'⟩ h
      interval_cases j <;> interval_cases j' <;> cases b <;> simp at hvb <;> omega

private theorem afceHardGame_children_nodup (ψ : List Clause3)
    (v : Fin (afceHardGame ψ).nodes.length) :
    (afceHardGame ψ).nodes[v.1].children.Nodup := by
  rcases afceHardGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;>
    rw [hget]
  · simp only [NodeSpec.children_decision, List.nodup_cons, List.mem_map, List.mem_range]
    exact ⟨by rintro ⟨k, _, hk⟩; omega, List.Nodup.map (fun _ _ h => by omega) List.nodup_range⟩
  · simp [NodeSpec.children_leaf]
  · simp [NodeSpec.children_decision]
  · simp [NodeSpec.children_decision]
  · simp [NodeSpec.children_leaf]

/-- `afceHardGame ψ` is a valid two-player game without chance nodes for every `ψ`. -/
theorem afceHardGame_valid (ψ : List Clause3) : (afceHardGame ψ).Valid := by
  have hlen := afceHardGame_nodes_length ψ
  have htree : (afceHardGame ψ).TreeValid := by
    refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega, ?_, ?_⟩
    · intro v c hc
      change c ∈ (afceHardGame ψ).nodes[v.1].children at hc
      rw [afceHardGame_children_mem_iff] at hc
      rcases hc with ⟨hv0, rfl | ⟨k, hk, rfl⟩⟩ | ⟨k, hk, hvk, ⟨j, hj⟩, rfl⟩ |
        ⟨k, hk, ⟨j, hj⟩, hvk, rfl | rfl⟩ <;> omega
    · intro u hu
      have hult : u.1 < 2 + 10 * ψ.length := hlen ▸ u.2
      have hex_uniq : ∃ p : Fin (afceHardGame ψ).nodes.length,
          u.1 ∈ (afceHardGame ψ).nodes[p.1].children ∧
          ∀ v : Fin (afceHardGame ψ).nodes.length, u.1 ∈ (afceHardGame ψ).nodes[v.1].children →
            v = p := by
        rcases afceHardGame_node_cases ψ u with
          ⟨hu0, _⟩ | ⟨hu1, _⟩ | ⟨k, hk, huk, _⟩ | ⟨k, hk, j, huj, _⟩ | ⟨k, hk, j, b, hub, _⟩
        · omega
        · refine ⟨⟨0, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [afceHardGame_children_mem_iff]; exact Or.inl ⟨rfl, Or.inl hu1⟩
          · rw [afceHardGame_children_mem_iff] at hv
            rcases hv with ⟨h0, _⟩ | ⟨_, _, _, ⟨j, hj⟩, h⟩ | ⟨_, _, ⟨j, hj⟩, _, h | h⟩ <;> omega
        · refine ⟨⟨0, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [afceHardGame_children_mem_iff]; exact Or.inl ⟨rfl, Or.inr ⟨k, hk, huk⟩⟩
          · rw [afceHardGame_children_mem_iff] at hv
            rcases hv with ⟨h0, _⟩ | ⟨_, _, _, ⟨j, hj⟩, h⟩ | ⟨_, _, ⟨j, hj⟩, _, h | h⟩ <;> omega
        · rcases j with ⟨j, hj⟩
          refine ⟨⟨2 + 10 * k, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [afceHardGame_children_mem_iff]; exact Or.inr (Or.inl ⟨k, hk, rfl, ⟨j, hj⟩, huj⟩)
          · rw [afceHardGame_children_mem_iff] at hv
            rcases hv with ⟨_, h1 | ⟨k', _, h⟩⟩ | ⟨k', _, hvk, ⟨j', hj'⟩, h⟩ |
              ⟨_, _, ⟨j', hj'⟩, _, h | h⟩
            · omega
            · omega
            · dsimp only at huj h hvk ⊢; interval_cases j <;> interval_cases j' <;> omega
            · dsimp only at huj h; interval_cases j <;> interval_cases j' <;> omega
            · dsimp only at huj h; interval_cases j <;> interval_cases j' <;> omega
        · rcases j with ⟨j, hj⟩
          have hb : b.toNat ≤ 1 := by cases b <;> decide
          refine ⟨⟨2 + 10 * k + 1 + 3 * j, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [afceHardGame_children_mem_iff]
            refine Or.inr (Or.inr ⟨k, hk, ⟨j, hj⟩, rfl, ?_⟩)
            cases b <;> [left; right] <;> simp at hub ⊢ <;> omega
          · rw [afceHardGame_children_mem_iff] at hv
            rcases hv with ⟨_, h1 | ⟨k', _, h⟩⟩ | ⟨k', _, _, ⟨j', hj'⟩, h⟩ |
              ⟨k', _, ⟨j', hj'⟩, hvk, h | h⟩
            · omega
            · dsimp only at hub h; interval_cases j <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h hvk ⊢
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h hvk ⊢
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
      obtain ⟨p, hp_mem, hp_uniq⟩ := hex_uniq
      let f : ℕ → ℕ := fun v =>
        match (afceHardGame ψ).nodes[v]? with | some ns => ns.children.count u.1 | none => 0
      change ((List.range (afceHardGame ψ).nodes.length).map f).sum = 1
      rw [← List.sum_toFinset f List.nodup_range]
      rw [Finset.sum_eq_single p.1]
      · simp only [List.getElem?_eq_getElem p.2]
        rw [(afceHardGame_children_nodup ψ p).count]
        simp [hp_mem]
      · intro v hv hvp
        rw [List.mem_toFinset, List.mem_range] at hv
        simp only [List.getElem?_eq_getElem hv]
        exact List.count_eq_zero.mpr fun hmem => hvp (congrArg Fin.val (hp_uniq ⟨v, hv⟩ hmem))
      · intro hnot
        exact absurd (List.mem_toFinset.mpr (List.mem_range.mpr p.2)) hnot
  have hnodes : ∀ v : Fin (afceHardGame ψ).nodes.length,
      match (afceHardGame ψ).nodes[v] with
      | .leaf ps => ps.length = (afceHardGame ψ).numPlayers
      | .chance edges =>
        edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
      | .decision p _ edges => p < (afceHardGame ψ).numPlayers ∧ edges ≠ [] := by
    intro v
    rcases afceHardGame_node_cases ψ v with
      ⟨_, hget⟩ | ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩
    · rw [show (afceHardGame ψ).nodes[v] = _ from hget]
      exact ⟨by simp [afceHardGame], List.cons_ne_nil _ _⟩
    · rw [show (afceHardGame ψ).nodes[v] = _ from hget]; rfl
    · rw [show (afceHardGame ψ).nodes[v] = _ from hget]
      exact ⟨by simp [afceHardGame], List.cons_ne_nil _ _⟩
    · rw [show (afceHardGame ψ).nodes[v] = _ from hget]
      exact ⟨by simp [afceHardGame], List.cons_ne_nil _ _⟩
    · rw [show (afceHardGame ψ).nodes[v] = _ from hget]; dsimp only; split_ifs <;> rfl
  have hdec_class : ∀ (v : Fin (afceHardGame ψ).nodes.length) (p I : ℕ) (e : List ℕ),
      (afceHardGame ψ).nodes[v] = .decision p I e →
      (p = 0 ∧ I = 0 ∧ v.1 = 0 ∧ e.length = 1 + ψ.length) ∨
      (p = 0 ∧ ∃ k < ψ.length, I = k + 1 ∧ v.1 = 2 + 10 * k ∧ e.length = 3) ∨
      (p = 1 ∧ ∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3), I = (ψ[k].lit j).1 ∧
        v.1 = 2 + 10 * k + 1 + 3 * j.1 ∧ e.length = 2) := by
    intro v p I e hv
    change (afceHardGame ψ).nodes[v.1] = .decision p I e at hv
    rcases afceHardGame_node_cases ψ v with
      ⟨hv0, hget⟩ | ⟨_, hget⟩ | ⟨k, hk, hvk, hget⟩ |
      ⟨k, hk, j, hvj, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;> rw [hget] at hv
    · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj hv
      exact Or.inl ⟨rfl, rfl, hv0, by simp [Nat.add_comm]⟩
    · cases hv
    · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj hv
      exact Or.inr (Or.inl ⟨rfl, k, hk, rfl, hvk, rfl⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj hv
      exact Or.inr (Or.inr ⟨rfl, k, hk, j, rfl, hvj, rfl⟩)
    · cases hv
  refine ⟨htree, hnodes, ?_, ?_⟩
  · intro u v p I e₁ e₂ hu hv
    rcases hdec_class u p I e₁ hu with ⟨rfl, rfl, _, hl₁⟩ | ⟨rfl, k₁, _, hI₁, _, hl₁⟩ |
      ⟨rfl, _, _, _, _, _, hl₁⟩ <;>
    rcases hdec_class v _ _ e₂ hv with ⟨_, hI₂, _, hl₂⟩ | ⟨_, k₂, _, hI₂, _, hl₂⟩ |
      ⟨_, _, _, _, _, _, hl₂⟩ <;> omega
  · intro u v p I e₁ e₂ hu hv
    rcases hdec_class u p I e₁ hu with ⟨rfl, rfl, hu0, _⟩ | ⟨rfl, k₁, hk₁, hI₁, huk₁, _⟩ |
      ⟨rfl, k₁, hk₁, j₁, _, huj₁, _⟩ <;>
    rcases hdec_class v _ _ e₂ hv with ⟨hp, hI₂, hv0, _⟩ | ⟨hp, k₂, hk₂, hI₂, hvk₂, _⟩ |
      ⟨hp, k₂, hk₂, j₂, _, hvj₂, _⟩
    · rw [hu0, hv0]
    · omega
    · omega
    · omega
    · have : k₁ = k₂ := by omega
      subst this; rw [huk₁, hvk₂]
    · omega
    · omega
    · omega
    · have hp1_nil : ∀ (k : ℕ) (hk : k < ψ.length) (j : Fin 3),
          (afceHardGame ψ).playerHistory 1 (2 + 10 * k + 1 + 3 * j.1) = [] := by
        intro k hk j
        have hpar_lit : (afceHardGame ψ).parent? (2 + 10 * k + 1 + 3 * j.1) =
            some (2 + 10 * k, j.1) := by
          have hch := (afceHardGame ψ).parent?_eq_of_child htree
            (u := ⟨2 + 10 * k, by omega⟩) (a := j.1) (by
              change j.1 < ((afceHardGame ψ).nodes[2 + 10 * k]).children.length
              rw [afceHardGame_clause_node ψ hk]; exact j.2)
          have hget : ((afceHardGame ψ).nodes[2 + 10 * k]'(by omega)).children[j.1]'(by
              rw [afceHardGame_clause_node ψ hk]; exact j.2) =
              2 + 10 * k + 1 + 3 * j.1 := by
            have := afceHardGame_clause_node ψ hk
            rcases j with ⟨j, hj⟩
            interval_cases j <;> simp [this, NodeSpec.children_decision]
          simpa [hget] using hch
        have hpar_cl : (afceHardGame ψ).parent? (2 + 10 * k) = some (0, k + 1) := by
          have hch := (afceHardGame ψ).parent?_eq_of_child htree
            (u := ⟨0, by omega⟩) (a := k + 1) (by
              change k + 1 < ((afceHardGame ψ).nodes[0]).children.length
              rw [afceHardGame_getElem_zero]
              simp only [NodeSpec.children_decision, List.length_cons, List.length_map,
                List.length_range]
              omega)
          have hget : ((afceHardGame ψ).nodes[0]'(by omega)).children[k + 1]'(by
              rw [afceHardGame_getElem_zero]
              simp only [NodeSpec.children_decision, List.length_cons, List.length_map,
                List.length_range]
              omega) = 2 + 10 * k := by
            simp [afceHardGame_getElem_zero, NodeSpec.children_decision]
          simpa [hget] using hch
        simp only [EFG.playerHistory_eq]
        rw [EFG.rootPath_eq_of_parent hpar_lit, EFG.rootPath_eq_of_parent hpar_cl,
          EFG.rootPath_zero]
        simp [List.getElem?_eq_getElem (show 0 < (afceHardGame ψ).nodes.length by omega),
          List.getElem?_eq_getElem (show 2 + 10 * k < (afceHardGame ψ).nodes.length by omega),
          afceHardGame_getElem_zero, afceHardGame_clause_node ψ hk]
      rw [huj₁, hvj₂, hp1_nil k₁ hk₁ j₁, hp1_nil k₂ hk₂ j₂]

/-- `afceHardGame ψ` is a two-player game without chance nodes. -/
theorem afceHardGame_isTwoPlayerNoChance (ψ : List Clause3) :
    (afceHardGame ψ).IsTwoPlayerNoChance := by
  refine ⟨rfl, fun v edges hv => ?_⟩
  change (afceHardGame ψ).nodes[v.1] = .chance edges at hv
  rcases afceHardGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;>
    rw [hget] at hv <;> cases hv

/-! ### Exact Root Paths, Information Sets, and Leaf Evaluation of `afceHardGame` -/

private theorem afceHardGame_parent_one (ψ : List Clause3) :
    (afceHardGame ψ).parent? 1 = some (0, 0) := by
  have hlen := afceHardGame_nodes_length ψ
  have hch := (afceHardGame ψ).parent?_eq_of_child (afceHardGame_valid ψ).1
    (u := ⟨0, by omega⟩) (a := 0) (by
      change 0 < ((afceHardGame ψ).nodes[0]).children.length
      rw [afceHardGame_getElem_zero]; simp [NodeSpec.children_decision])
  simpa [afceHardGame_getElem_zero, NodeSpec.children_decision] using hch

private theorem afceHardGame_parent_clause (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    (afceHardGame ψ).parent? (2 + 10 * k) = some (0, k + 1) := by
  have hlen := afceHardGame_nodes_length ψ
  have hch := (afceHardGame ψ).parent?_eq_of_child (afceHardGame_valid ψ).1
    (u := ⟨0, by omega⟩) (a := k + 1) (by
      change k + 1 < ((afceHardGame ψ).nodes[0]).children.length
      rw [afceHardGame_getElem_zero]
      simp only [NodeSpec.children_decision, List.length_cons, List.length_map, List.length_range]
      omega)
  simpa [afceHardGame_getElem_zero, NodeSpec.children_decision] using hch

private theorem afceHardGame_parent_lit (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) :
    (afceHardGame ψ).parent? (2 + 10 * k + 1 + 3 * j.1) = some (2 + 10 * k, j.1) := by
  have hlen := afceHardGame_nodes_length ψ
  have hch := (afceHardGame ψ).parent?_eq_of_child (afceHardGame_valid ψ).1
    (u := ⟨2 + 10 * k, by omega⟩) (a := j.1) (by
      change j.1 < ((afceHardGame ψ).nodes[2 + 10 * k]).children.length
      rw [afceHardGame_clause_node ψ hk]; exact j.2)
  have hget : ((afceHardGame ψ).nodes[2 + 10 * k]'(by omega)).children[j.1]'(by
      rw [afceHardGame_clause_node ψ hk]; exact j.2) =
      2 + 10 * k + 1 + 3 * j.1 := by
    have := afceHardGame_clause_node ψ hk
    rcases j with ⟨j, hj⟩
    interval_cases j <;> simp [this, NodeSpec.children_decision]
  simpa [hget] using hch

private theorem afceHardGame_parent_leaf (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) :
    (afceHardGame ψ).parent? (2 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      some (2 + 10 * k + 1 + 3 * j.1, b.toNat) := by
  have hlen := afceHardGame_nodes_length ψ
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hch := (afceHardGame ψ).parent?_eq_of_child (afceHardGame_valid ψ).1
    (u := ⟨2 + 10 * k + 1 + 3 * j.1, by omega⟩) (a := b.toNat) (by
      change b.toNat < ((afceHardGame ψ).nodes[2 + 10 * k + 1 + 3 * j.1]).children.length
      rw [afceHardGame_lit_node ψ hk j]
      simp only [NodeSpec.children_decision, List.length_cons, List.length_nil]; omega)
  have hget : ((afceHardGame ψ).nodes[2 + 10 * k + 1 + 3 * j.1]'(by omega)).children[b.toNat]'(by
      rw [afceHardGame_lit_node ψ hk j]
      simp only [NodeSpec.children_decision, List.length_cons, List.length_nil]; omega) =
      2 + 10 * k + 2 + 3 * j.1 + b.toNat := by
    have := afceHardGame_lit_node ψ hk j
    cases b <;> simp [this, NodeSpec.children_decision]
    omega
  simpa [hget] using hch

private theorem afceHardGame_rootPath_one (ψ : List Clause3) :
    (afceHardGame ψ).rootPath 1 = [(0, 0)] := by
  rw [EFG.rootPath_eq_of_parent (afceHardGame_parent_one ψ), EFG.rootPath_zero]; rfl

private theorem afceHardGame_rootPath_leaf (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) :
    (afceHardGame ψ).rootPath (2 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [(0, k + 1), (2 + 10 * k, j.1), (2 + 10 * k + 1 + 3 * j.1, b.toNat)] := by
  rw [EFG.rootPath_eq_of_parent (afceHardGame_parent_leaf ψ hk j b),
    EFG.rootPath_eq_of_parent (afceHardGame_parent_lit ψ hk j),
    EFG.rootPath_eq_of_parent (afceHardGame_parent_clause ψ hk),
    EFG.rootPath_zero]; rfl

private theorem afceHardGame_p0_infoSet_root (ψ : List Clause3) :
    0 ∈ (afceHardGame ψ).infoSetsList 0 :=
  ((afceHardGame ψ).mem_infoSetsList_iff 0 0).mpr
    ⟨⟨0, by rw [afceHardGame_nodes_length]; omega⟩, _, afceHardGame_getElem_zero ψ⟩

private theorem afceHardGame_p0_infoSet_clause (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    k + 1 ∈ (afceHardGame ψ).infoSetsList 0 :=
  ((afceHardGame ψ).mem_infoSetsList_iff 0 (k + 1)).mpr
    ⟨⟨2 + 10 * k, by rw [afceHardGame_nodes_length]; omega⟩, _, afceHardGame_clause_node ψ hk⟩

private theorem afceHardGame_p1_infoSet_var (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) :
    (ψ[k].lit j).1 ∈ (afceHardGame ψ).infoSetsList 1 :=
  ((afceHardGame ψ).mem_infoSetsList_iff 1 (ψ[k].lit j).1).mpr
    ⟨⟨2 + 10 * k + 1 + 3 * j.1, by rw [afceHardGame_nodes_length]; omega⟩, _,
      afceHardGame_lit_node ψ hk j⟩

private theorem afceHardGame_arity_root (ψ : List Clause3) :
    (afceHardGame ψ).arity 0 0 = 1 + ψ.length := by
  have h := (afceHardGame ψ).arity_eq_of_decision (afceHardGame_valid ψ)
    (v := ⟨0, by rw [afceHardGame_nodes_length]; omega⟩) (afceHardGame_getElem_zero ψ)
  simpa [Nat.add_comm] using h

private theorem afceHardGame_arity_clause (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    (afceHardGame ψ).arity 0 (k + 1) = 3 := by
  have h := (afceHardGame ψ).arity_eq_of_decision (afceHardGame_valid ψ)
    (v := ⟨2 + 10 * k, by rw [afceHardGame_nodes_length]; omega⟩) (afceHardGame_clause_node ψ hk)
  simpa using h

private theorem afceHardGame_arity_var (ψ : List Clause3)
    (I : (afceHardGame ψ).InfoSet ⟨1, by simp [afceHardGame]⟩) :
    (afceHardGame ψ).arity 1 I.1 = 2 := by
  obtain ⟨v, edges, hv⟩ := ((afceHardGame ψ).mem_infoSetsList_iff 1 I.1).mp I.2
  have h := (afceHardGame ψ).arity_eq_of_decision (afceHardGame_valid ψ) (v := v) hv
  change (afceHardGame ψ).nodes[v.1] = .decision 1 I.1 edges at hv
  rcases afceHardGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;>
    rw [hget] at hv
  · cases hv
  · cases hv
  · cases hv
  · obtain ⟨_, _, rfl⟩ := NodeSpec.decision.inj hv
    simpa using h
  · cases hv

/-- Boolean assignment `θ_σ` induced by a pure strategy profile `σ` in `afceHardGame ψ`. -/
private def afceThetaOf (ψ : List Clause3) (σ : (afceHardGame ψ).PureProfile) (x : ℕ) : Bool :=
  if hx : x ∈ (afceHardGame ψ).infoSetsList 1 then
    decide ((σ ⟨1, by simp [afceHardGame]⟩ ⟨x, hx⟩).1 = 1)
  else
    false

private theorem afceThetaOf_toNat (ψ : List Clause3) (σ : (afceHardGame ψ).PureProfile)
    {x : ℕ} (hx : x ∈ (afceHardGame ψ).infoSetsList 1) :
    (afceThetaOf ψ σ x).toNat = (σ ⟨1, by simp [afceHardGame]⟩ ⟨x, hx⟩).1 := by
  have hlt : (σ ⟨1, by simp [afceHardGame]⟩ ⟨x, hx⟩).1 < 2 :=
    lt_of_lt_of_eq (σ ⟨1, by simp [afceHardGame]⟩ ⟨x, hx⟩).2 (afceHardGame_arity_var ψ ⟨x, hx⟩)
  unfold afceThetaOf
  rw [dite_eq_left hx]
  set n := (σ ⟨1, by simp [afceHardGame]⟩ ⟨x, hx⟩).1
  interval_cases n <;> simp

/-- Unique leaf reached by a pure strategy profile `σ` in `afceHardGame ψ`. -/
private def afceLeafOf (ψ : List Clause3) (σ : (afceHardGame ψ).PureProfile) :
    Fin (afceHardGame ψ).nodes.length :=
  if ha0 : (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = 0 then
    ⟨1, by rw [afceHardGame_nodes_length]; omega⟩
  else
    have hk : (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 <
        ψ.length := by
      have h : (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 <
          1 + ψ.length :=
        lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).2
          (afceHardGame_arity_root ψ)
      omega
    let k := (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1
    let a1 := (σ ⟨0, by simp [afceHardGame]⟩ ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1
    have hj : a1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩
        ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).2 (afceHardGame_arity_clause ψ hk)
    let b := afceThetaOf ψ σ (ψ[k].lit ⟨a1, hj⟩).1
    ⟨2 + 10 * k + 2 + 3 * a1 + b.toNat, by
      rw [afceHardGame_nodes_length]
      have hb : b.toNat ≤ 1 := by generalize b = c; cases c <;> decide
      omega⟩

private theorem afceHardGame_matchesNode_one_iff (ψ : List Clause3)
    (σ : (afceHardGame ψ).PureProfile) :
    (afceHardGame ψ).matchesNode σ 1 ↔
      (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = 0 := by
  have hlen := afceHardGame_nodes_length ψ
  have hp0 : (afceHardGame ψ).playerHistory 0 1 = [(0, 0)] := by
    simp only [EFG.playerHistory_eq]
    rw [afceHardGame_rootPath_one]
    simp [List.getElem?_eq_getElem (show 0 < (afceHardGame ψ).nodes.length by omega),
      afceHardGame_getElem_zero]
  have hp1 : (afceHardGame ψ).playerHistory 1 1 = [] := by
    simp only [EFG.playerHistory_eq]
    rw [afceHardGame_rootPath_one]
    simp [List.getElem?_eq_getElem (show 0 < (afceHardGame ψ).nodes.length by omega),
      afceHardGame_getElem_zero]
  constructor
  · intro hm
    exact hm ⟨0, by simp [afceHardGame]⟩ (0, 0) (by rw [hp0]; simp)
      (afceHardGame_p0_infoSet_root ψ)
  · intro h0 j p hp hI
    rcases j with ⟨j, hj⟩
    simp only [afceHardGame] at hj
    interval_cases j
    · rw [hp0, List.mem_singleton] at hp; subst hp; exact h0
    · rw [hp1] at hp; exact False.elim (List.not_mem_nil hp)

private theorem afceHardGame_matchesNode_leaf_iff (ψ : List Clause3)
    (σ : (afceHardGame ψ).PureProfile) {k : ℕ} (hk : k < ψ.length) (j : Fin 3) (b : Bool) :
    (afceHardGame ψ).matchesNode σ (2 + 10 * k + 2 + 3 * j.1 + b.toNat) ↔
      (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = k + 1 ∧
      (σ ⟨0, by simp [afceHardGame]⟩ ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1 = j.1 ∧
      afceThetaOf ψ σ (ψ[k].lit j).1 = b := by
  have hlen := afceHardGame_nodes_length ψ
  have hp0 : (afceHardGame ψ).playerHistory 0 (2 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [(0, k + 1), (k + 1, j.1)] := by
    simp only [EFG.playerHistory_eq]
    rw [afceHardGame_rootPath_leaf ψ hk j b]
    simp [List.getElem?_eq_getElem (show 0 < (afceHardGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 2 + 10 * k < (afceHardGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 2 + 10 * k + 1 + 3 * j.1 < (afceHardGame ψ).nodes.length by
        omega),
      afceHardGame_getElem_zero, afceHardGame_clause_node ψ hk, afceHardGame_lit_node ψ hk j]
  have hp1 : (afceHardGame ψ).playerHistory 1 (2 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [((ψ[k].lit j).1, b.toNat)] := by
    simp only [EFG.playerHistory_eq]
    rw [afceHardGame_rootPath_leaf ψ hk j b]
    simp [List.getElem?_eq_getElem (show 0 < (afceHardGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 2 + 10 * k < (afceHardGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 2 + 10 * k + 1 + 3 * j.1 < (afceHardGame ψ).nodes.length by
        omega),
      afceHardGame_getElem_zero, afceHardGame_clause_node ψ hk, afceHardGame_lit_node ψ hk j]
  constructor
  · intro hm
    refine ⟨hm ⟨0, by simp [afceHardGame]⟩ (0, k + 1) (by rw [hp0]; simp)
      (afceHardGame_p0_infoSet_root ψ),
      hm ⟨0, by simp [afceHardGame]⟩ (k + 1, j.1) (by rw [hp0]; simp)
      (afceHardGame_p0_infoSet_clause ψ hk), ?_⟩
    have hx := hm ⟨1, by simp [afceHardGame]⟩ ((ψ[k].lit j).1, b.toNat) (by rw [hp1]; simp)
      (afceHardGame_p1_infoSet_var ψ hk j)
    rw [← afceThetaOf_toNat ψ σ (afceHardGame_p1_infoSet_var ψ hk j)] at hx
    cases h1 : afceThetaOf ψ σ (ψ[k].lit j).1 <;> cases b <;> simp_all
  · rintro ⟨h0, h1, h2⟩ i p hp hI
    rcases i with ⟨i, hi⟩
    simp only [afceHardGame] at hi
    interval_cases i
    · rw [hp0] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h0
      · exact h1
    · rw [hp1, List.mem_singleton] at hp; subst hp
      rw [← afceThetaOf_toNat ψ σ (afceHardGame_p1_infoSet_var ψ hk j), h2]

private theorem afceLeafOf_mem_leaves (ψ : List Clause3) (σ : (afceHardGame ψ).PureProfile) :
    afceLeafOf ψ σ ∈ (afceHardGame ψ).leaves := by
  have hlen := afceHardGame_nodes_length ψ
  rw [EFG.leaves_eq, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold afceLeafOf; simp only [EFG.isLeaf_eq]
  split_ifs with ha0
  · simp [List.getElem?_eq_getElem (show 1 < (afceHardGame ψ).nodes.length by omega),
      afceHardGame_getElem_one]
  · set a0 := (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1
    have hk : a0 - 1 < ψ.length := by
      have h : a0 < 1 + ψ.length :=
        lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).2
          (afceHardGame_arity_root ψ)
      omega
    set a1 := (σ ⟨0, by simp [afceHardGame]⟩ ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1
    have hj : a1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩
        ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).2 (afceHardGame_arity_clause ψ hk)
    set b := afceThetaOf ψ σ (ψ[a0 - 1].lit ⟨a1, hj⟩).1
    have hb : b.toNat ≤ 1 := by generalize b = c; cases c <;> decide
    have hlt : 2 + 10 * (a0 - 1) + 2 + 3 * a1 + b.toNat < (afceHardGame ψ).nodes.length := by omega
    rw [List.getElem?_eq_getElem hlt, afceHardGame_leaf_node ψ hk ⟨a1, hj⟩ b]

private theorem afceHardGame_matchesNode_leaf_eq (ψ : List Clause3)
    (σ : (afceHardGame ψ).PureProfile) {v : Fin (afceHardGame ψ).nodes.length}
    (hv : v ∈ (afceHardGame ψ).leaves) :
    (afceHardGame ψ).matchesNode σ v.1 ↔ v = afceLeafOf ψ σ := by
  have hleaf : (afceHardGame ψ).isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
  simp only [EFG.isLeaf_eq] at hleaf
  rw [List.getElem?_eq_getElem v.2] at hleaf
  rcases afceHardGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨hv1, _⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨k, hk, j, b, hvb, _⟩
  · rw [hget] at hleaf; cases hleaf
  · rw [hv1, afceHardGame_matchesNode_one_iff]
    unfold afceLeafOf
    split_ifs with ha0
    · simp [ha0, Fin.ext_iff, hv1]
    · constructor
      · intro h; exact absurd h ha0
      · intro heq
        have hval := congrArg Fin.val heq
        rw [hv1] at hval; dsimp only at hval; omega
  · rw [hget] at hleaf; cases hleaf
  · rw [hget] at hleaf; cases hleaf
  · have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hjlt := j.2
    rw [hvb, afceHardGame_matchesNode_leaf_iff ψ σ hk j b]
    unfold afceLeafOf
    split_ifs with ha0
    · constructor
      · intro h; omega
      · intro heq
        have : v.1 = 1 := congrArg Fin.val heq
        omega
    · set a0 := (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1
      have hk' : a0 - 1 < ψ.length := by
        have h : a0 < 1 + ψ.length :=
          lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).2
            (afceHardGame_arity_root ψ)
        omega
      set a1 := (σ ⟨0, by simp [afceHardGame]⟩ ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk'⟩).1
      have hj' : a1 < 3 :=
        lt_of_lt_of_eq (σ ⟨0, by simp [afceHardGame]⟩
          ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk'⟩).2 (afceHardGame_arity_clause ψ hk')
      set b' := afceThetaOf ψ σ (ψ[a0 - 1].lit ⟨a1, hj'⟩).1
      have hb' : b'.toNat ≤ 1 := by generalize b' = c; cases c <;> decide
      constructor
      · rintro ⟨h0, h1, h2⟩
        have hk_eq : a0 - 1 = k := by omega
        have hI_eq : (⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk'⟩ :
            (afceHardGame ψ).InfoSet ⟨0, by simp [afceHardGame]⟩) =
            ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩ := Subtype.ext (by dsimp only; omega)
        have hj_eq : a1 = j.1 := by
          change (σ ⟨0, by simp [afceHardGame]⟩
            ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk'⟩).1 = j.1
          rw [hI_eq]; exact h1
        have hlit_eq : ψ[a0 - 1].lit ⟨a1, hj'⟩ = ψ[k].lit j := by
          have hfin : (⟨a1, hj'⟩ : Fin 3) = j := Fin.ext hj_eq
          rw [hfin]
          simp only [hk_eq]
        have hb_eq : b' = b := by
          change afceThetaOf ψ σ (ψ[a0 - 1].lit ⟨a1, hj'⟩).1 = b
          rw [hlit_eq]; exact h2
        apply Fin.ext
        rw [hvb]; dsimp only
        change 2 + 10 * k + 2 + 3 * j.1 + b.toNat = 2 + 10 * (a0 - 1) + 2 + 3 * a1 + b'.toNat
        rw [hk_eq, hj_eq, hb_eq]
      · intro heq
        have hval := congrArg Fin.val heq
        rw [hvb] at hval; dsimp only at hval
        change 2 + 10 * k + 2 + 3 * j.1 + b.toNat =
          2 + 10 * (a0 - 1) + 2 + 3 * a1 + b'.toNat at hval
        have hk_eq : k = a0 - 1 := by omega
        have hj_eq : j.1 = a1 := by omega
        have hb_eq : b.toNat = b'.toNat := by omega
        have hI_eq : (⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩ :
            (afceHardGame ψ).InfoSet ⟨0, by simp [afceHardGame]⟩) =
            ⟨a0 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk'⟩ :=
          Subtype.ext (by dsimp only; omega)
        refine ⟨by omega, ?_, ?_⟩
        · rw [hI_eq]; exact hj_eq.symm
        · have hlit_eq : ψ[k].lit j = ψ[a0 - 1].lit ⟨a1, hj'⟩ := by
            have hfin : j = ⟨a1, hj'⟩ := Fin.ext hj_eq
            rw [hfin]; simp only [hk_eq]
          rw [hlit_eq]; change b' = b
          generalize b' = c at hb_eq ⊢; cases b <;> cases c <;> simp at hb_eq ⊢

private theorem afceHardGame_sum_leaves (ψ : List Clause3) (σ : (afceHardGame ψ).PureProfile)
    (f : Fin (afceHardGame ψ).nodes.length → ℝ) :
    (∑ v ∈ (afceHardGame ψ).leaves, (afceHardGame ψ).indNode σ v.1 * f v) =
      f (afceLeafOf ψ σ) := by
  rw [Finset.sum_eq_single (afceLeafOf ψ σ)]
  · have hm : (afceHardGame ψ).matchesNode σ (afceLeafOf ψ σ).1 :=
      (afceHardGame_matchesNode_leaf_eq ψ σ (afceLeafOf_mem_leaves ψ σ)).mpr rfl
    rw [(afceHardGame ψ).indNode_of_matches hm, one_mul]
  · intro v hv hne
    have hnm : ¬ (afceHardGame ψ).matchesNode σ v.1 := fun hm =>
      hne ((afceHardGame_matchesNode_leaf_eq ψ σ hv).mp hm)
    rw [(afceHardGame ψ).indNode_of_not_matches hnm, zero_mul]
  · intro hnot; exact absurd (afceLeafOf_mem_leaves ψ σ) hnot

private theorem afceHardGame_payoff_one (ψ : List Clause3) :
    (afceHardGame ψ).payoff 1 0 = -1 ∧ (afceHardGame ψ).payoff 1 1 = 2 := by
  have hlen := afceHardGame_nodes_length ψ
  simp only [EFG.payoff_eq]
  rw [List.getElem?_eq_getElem (show 1 < (afceHardGame ψ).nodes.length by omega),
    afceHardGame_getElem_one]; norm_num

private theorem afceHardGame_payoff_leaf (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) :
    (afceHardGame ψ).payoff (2 + 10 * k + 2 + 3 * j.1 + b.toNat) 0 =
      (if (ψ[k].lit j).2 = b then -1 else 0) ∧
    (afceHardGame ψ).payoff (2 + 10 * k + 2 + 3 * j.1 + b.toNat) 1 =
      (if (ψ[k].lit j).2 = b then 2 else 0) := by
  have hlen := afceHardGame_nodes_length ψ
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  simp only [EFG.payoff_eq]
  rw [List.getElem?_eq_getElem (show 2 + 10 * k + 2 + 3 * j.1 + b.toNat <
    (afceHardGame ψ).nodes.length by omega), afceHardGame_leaf_node ψ hk j b]
  split_ifs <;> norm_num

private theorem afceHardGame_leaf_welfare_eq_neg_p0 (ψ : List Clause3)
    {v : Fin (afceHardGame ψ).nodes.length} (hv : v ∈ (afceHardGame ψ).leaves) :
    ((afceHardGame ψ).payoff v.1 0 : ℝ) + ((afceHardGame ψ).payoff v.1 1 : ℝ) =
      -((afceHardGame ψ).payoff v.1 0 : ℝ) ∧
    (-1 : ℝ) ≤ ((afceHardGame ψ).payoff v.1 0 : ℝ) := by
  have hleaf : (afceHardGame ψ).isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
  simp only [EFG.isLeaf_eq] at hleaf; rw [List.getElem?_eq_getElem v.2] at hleaf
  rcases afceHardGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨hv1, _⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨k, hk, j, b, hvb, _⟩
  · rw [hget] at hleaf; cases hleaf
  · rw [hv1]; obtain ⟨h0, h1⟩ := afceHardGame_payoff_one ψ; rw [h0, h1]; norm_num
  · rw [hget] at hleaf; cases hleaf
  · rw [hget] at hleaf; cases hleaf
  · rw [hvb]; obtain ⟨h0, h1⟩ := afceHardGame_payoff_leaf ψ hk j b
    rw [h0, h1]; split_ifs <;> norm_num

/-! ### Lemmas `lem:pure AFCE`, `lem:no satisfiable AFCE`, and Corollary `cor:AFCE` -/

/-- **Lemma (`lem:pure AFCE`)**: If `ψ` is satisfiable, then `afceHardGame ψ` admits a pure
AFCE (hence also a pure AFCCE) with expected social welfare `1`. -/
theorem lem_pure_AFCE {ψ : List Clause3} (hsat : CNF3Sat ψ) :
    ∃ σ : (afceHardGame ψ).PureProfile,
      (afceHardGame ψ).IsAFCE ((afceHardGame ψ).purePlan σ) ∧
      (afceHardGame ψ).IsAFCCE ((afceHardGame ψ).purePlan σ) ∧
      (afceHardInstance ψ).objValue ((afceHardGame ψ).purePlan σ) = 1 := by
  classical
  obtain ⟨θ, hθ⟩ := hsat
  have hG := afceHardGame_valid ψ
  have hnc := (afceHardGame_isTwoPlayerNoChance ψ).2
  let G := afceHardGame ψ
  have hlit_sat : ∀ (k : ℕ) (hk : k < ψ.length),
      ∃ j : Fin 3, θ (ψ[k].lit j).1 = (ψ[k].lit j).2 :=
    fun k hk => hθ ψ[k] (List.getElem_mem hk)
  let σ : G.PureProfile := fun i I =>
    if hi0 : i.1 = 0 then
      if hI0 : I.1 = 0 then ⟨0, G.arity_pos hG I⟩
      else if hk : I.1 - 1 < ψ.length then
        let j := Classical.choose (hlit_sat (I.1 - 1) hk)
        ⟨j.1, by
          have hi_eq : i = ⟨0, by simp [G, afceHardGame]⟩ := Fin.ext hi0
          subst hi_eq
          have har : G.arity 0 I.1 = 3 := by
            rw [show I.1 = I.1 - 1 + 1 by omega]; exact afceHardGame_arity_clause ψ hk
          rw [har]; exact j.2⟩
      else ⟨0, G.arity_pos hG I⟩
    else
      ⟨(θ I.1).toNat, by
        have hi_lt : i.1 < 2 := by simpa [G, afceHardGame] using i.2
        have hi1 : i = ⟨1, by simp [G, afceHardGame]⟩ := Fin.ext (by dsimp only; omega)
        subst hi1
        rw [show G.arity 1 I.1 = 2 from afceHardGame_arity_var ψ I]
        cases θ I.1 <;> decide⟩
  have hσ_root : (σ ⟨0, by simp [G, afceHardGame]⟩
      ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = 0 := by simp [σ]
  have hσ_theta : ∀ x, afceThetaOf ψ σ x =
      if x ∈ (afceHardGame ψ).infoSetsList 1 then θ x else false := by
    intro x; unfold afceThetaOf
    split_ifs with hx
    · simp only [σ, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]; cases θ x <;> rfl
    · rfl
  have hleaf_σ : afceLeafOf ψ σ = ⟨1, by rw [afceHardGame_nodes_length]; omega⟩ := by
    unfold afceLeafOf; simp [hσ_root]
  have hAFCE : G.IsAFCE (G.purePlan σ) := by
    rw [G.isAFCE_iff_unnormalized hG]
    refine ⟨G.isMixedStrategy_purePlan σ, fun i I a a' => ?_⟩
    have hcollapse : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
        (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
          G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * f τ v) =
        ∑ v ∈ G.leaves, f σ v := by
      intro f
      simp_rw [G.purePlan_apply, G.chanceReach_eq_one_of_noChance hnc, Rat.cast_one, mul_one]
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne; simp [hne]
      · intro hnot; exact absurd (mem_univ _) hnot
    have hL : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * G.indNode τ v.1 * G.indAction τ I a *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
        G.indAction σ I a * G.indInfoSet I (afceLeafOf ψ σ).1 *
          (G.payoff (afceLeafOf ψ σ).1 i.1 : ℝ) := by
      calc _ = ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
              (G.indNode τ v.1 * G.indAction τ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ v ∈ G.leaves, G.indNode σ v.1 *
              (G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
          rw [hcollapse]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := afceHardGame_sum_leaves ψ σ _
    have hR : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
          G.indNode (G.overrideProfile τ (G.singleDev I a')) v.1 *
          G.indAction τ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
        G.indAction σ I a *
          G.indInfoSet I (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I a'))).1 *
          (G.payoff (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I a'))).1 i.1 : ℝ) := by
      calc _ = ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
              (G.indNode (G.overrideProfile τ (G.singleDev I a')) v.1 * G.indAction τ I a *
                G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ v ∈ G.leaves, G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
              (G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
          rw [hcollapse]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := afceHardGame_sum_leaves ψ (G.overrideProfile σ (G.singleDev I a')) _
    rw [hL, hR]
    by_cases hcond : i.1 = 0 ∧ I.1 = 0
    · obtain ⟨hi0, hI0⟩ := hcond
      have hi_eq : i = ⟨0, by simp [G, afceHardGame]⟩ := Fin.ext hi0
      subst hi_eq
      have hI_eq : I = ⟨0, afceHardGame_p0_infoSet_root ψ⟩ := Subtype.ext hI0
      subst hI_eq
      have hind1 : G.indInfoSet (i := ⟨0, by simp [G, afceHardGame]⟩)
          ⟨0, afceHardGame_p0_infoSet_root ψ⟩ (afceLeafOf ψ σ).1 = 1 := by
        have hdesc : G.descendantOfInfoSet 0 0 1 = true := by
          dsimp only [G]; simp only [EFG.descendantOfInfoSet_eq, EFG.rootNodes_eq]
          rw [afceHardGame_rootPath_one]
          simp [EFG.isDecisionOf_eq, List.getElem?_eq_getElem
            (show 0 < (afceHardGame ψ).nodes.length by rw [afceHardGame_nodes_length]; omega),
            afceHardGame_getElem_zero]
        rw [hleaf_σ]; simp [EFG.indInfoSet_eq, hdesc]
      have hpay_σ : (G.payoff (afceLeafOf ψ σ).1 0 : ℝ) = -1 := by
        dsimp only [G]; rw [hleaf_σ]; simp [(afceHardGame_payoff_one ψ).1]
      let τ := G.overrideProfile σ (G.singleDev ⟨0, afceHardGame_p0_infoSet_root ψ⟩ a')
      have hτ_root : (τ ⟨0, by simp [G, afceHardGame]⟩
          ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = a'.1 := by
        simp [τ, EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.singleDev_eq]
      have hpay_τ : (G.payoff (afceLeafOf ψ τ).1 0 : ℝ) = -1 := by
        by_cases ha'0 : a'.1 = 0
        · have hleaf_τ : afceLeafOf ψ τ = ⟨1, by rw [afceHardGame_nodes_length]; omega⟩ := by
            unfold afceLeafOf; simp [hτ_root, ha'0]
          dsimp only [G]; rw [hleaf_τ]; simp [(afceHardGame_payoff_one ψ).1]
        · have hk : a'.1 - 1 < ψ.length := by
            have h : a'.1 < 1 + ψ.length := lt_of_lt_of_eq a'.2 (afceHardGame_arity_root ψ)
            omega
          have hτ_cl : (τ ⟨0, by simp [G, afceHardGame]⟩
              ⟨a'.1 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1 =
              (Classical.choose (hlit_sat (a'.1 - 1) hk)).1 := by
            have hne : (⟨a'.1 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk⟩ :
                G.InfoSet ⟨0, by simp [G, afceHardGame]⟩) ≠
                ⟨0, afceHardGame_p0_infoSet_root ψ⟩ := fun h => by
              have := congrArg Subtype.val h; dsimp only at this; omega
            simp only [τ, EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.singleDev_eq,
              Function.update_self, hne]
            simp [σ, hk]
          have hτ_theta : ∀ x ∈ (afceHardGame ψ).infoSetsList 1, afceThetaOf ψ τ x = θ x := by
            intro x hx
            have h1ne0 : (⟨1, by simp [G, afceHardGame]⟩ : Fin G.numPlayers) ≠
                ⟨0, by simp [G, afceHardGame]⟩ := by
              intro h; have := congrArg Fin.val h; simp at this
            unfold afceThetaOf; rw [dite_eq_left hx]
            simp only [τ, EFG.overrideProfile_eq, Function.update_of_ne h1ne0]
            have h1 := hσ_theta x; unfold afceThetaOf at h1
            rw [dite_eq_left hx, ite_eq_left hx] at h1; exact h1
          have hleaf_τ_val : (afceLeafOf ψ τ).1 =
              2 + 10 * (a'.1 - 1) + 2 + 3 * (Classical.choose (hlit_sat (a'.1 - 1) hk)).1 +
                (θ (ψ[a'.1 - 1].lit (Classical.choose (hlit_sat (a'.1 - 1) hk))).1).toNat := by
            unfold afceLeafOf
            simp only [hτ_root, ha'0, ↓reduceDIte]
            have hact : (τ ⟨0, by simp [G, afceHardGame]⟩
                ⟨(τ ⟨0, by simp [G, afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                  afceHardGame_p0_infoSet_clause ψ (by omega)⟩).1 =
                (Classical.choose (hlit_sat (a'.1 - 1) hk)).1 := by
              have hI : (⟨(τ ⟨0, by simp [G, afceHardGame]⟩
                  ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                  afceHardGame_p0_infoSet_clause ψ (by omega)⟩ :
                  G.InfoSet ⟨0, by simp [G, afceHardGame]⟩) =
                  ⟨a'.1 - 1 + 1, afceHardGame_p0_infoSet_clause ψ hk⟩ :=
                Subtype.ext (by dsimp only; rw [hτ_root])
              rw [hI]; exact hτ_cl
            have hfin_eq : (⟨(τ ⟨0, by simp [G, afceHardGame]⟩
                ⟨(τ ⟨0, by simp [G, afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                  afceHardGame_p0_infoSet_clause ψ (by omega)⟩).1, by omega⟩ : Fin 3) =
                Classical.choose (hlit_sat (a'.1 - 1) hk) := Fin.ext hact
            rw [hfin_eq, hact, hτ_theta _ (afceHardGame_p1_infoSet_var ψ hk _)]
          dsimp only [G]; rw [hleaf_τ_val]
          have hsat_j := Classical.choose_spec (hlit_sat (a'.1 - 1) hk)
          have hpay := (afceHardGame_payoff_leaf ψ hk
            (Classical.choose (hlit_sat (a'.1 - 1) hk))
            (θ (ψ[a'.1 - 1].lit (Classical.choose (hlit_sat (a'.1 - 1) hk))).1)).1
          rw [hpay]; simp [hsat_j.symm]
      have hind2 : G.indInfoSet (i := ⟨0, by simp [G, afceHardGame]⟩)
          ⟨0, afceHardGame_p0_infoSet_root ψ⟩ (afceLeafOf ψ τ).1 = 1 := by
        have h0_mem := G.zero_mem_rootNodes hG.1 (afceLeafOf ψ τ)
        have hdesc : G.descendantOfInfoSet 0 0 (afceLeafOf ψ τ).1 = true := by
          dsimp only [G]; simp only [EFG.descendantOfInfoSet_eq]; rw [List.any_eq_true]
          exact ⟨0, h0_mem, by
            simp [EFG.isDecisionOf_eq, List.getElem?_eq_getElem
              (show 0 < (afceHardGame ψ).nodes.length by rw [afceHardGame_nodes_length]; omega),
              afceHardGame_getElem_zero]⟩
        simp [EFG.indInfoSet_eq, hdesc]
      rw [hind1, hind2, hpay_σ, hpay_τ]
    · have hleaf_τ : afceLeafOf ψ (G.overrideProfile σ (G.singleDev I a')) =
          ⟨1, by rw [afceHardGame_nodes_length]; omega⟩ := by
        have hroot_eq : (G.overrideProfile σ (G.singleDev I a')
            ⟨0, by simp [G, afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = 0 := by
          by_cases hi0 : i = ⟨0, by simp [G, afceHardGame]⟩
          · subst hi0
            have hIne : (⟨0, afceHardGame_p0_infoSet_root ψ⟩ : G.InfoSet _) ≠ I := fun h =>
              hcond ⟨rfl, (congrArg Subtype.val h).symm⟩
            simp [EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.singleDev_eq, hIne, hσ_root]
          · simp [EFG.overrideProfile_eq, Function.update_of_ne (Ne.symm hi0), hσ_root]
        unfold afceLeafOf; simp [hroot_eq]
      rw [hleaf_σ, hleaf_τ]
  have hobj : (afceHardInstance ψ).objValue (G.purePlan σ) = 1 := by
    unfold afceHardInstance; simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
    change (∑ p : Fin 2,
      ((([1, 1] : List ℚ).getD p.1 0 : ℚ) : ℝ) *
        ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
          G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p.1 : ℝ) * G.indNode τ v.1) = 1
    rw [Fin.sum_univ_two]
    have hsum_p : ∀ p : ℕ,
        (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
          G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p : ℝ) * G.indNode τ v.1) =
        (G.payoff (afceLeafOf ψ σ).1 p : ℝ) := by
      intro p
      rw [Finset.sum_eq_single σ]
      · rw [← afceHardGame_sum_leaves ψ σ (fun v => (G.payoff v.1 p : ℝ))]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [G.purePlan_apply, G.chanceReach_eq_one_of_noChance hnc]; simp [G, mul_comm]
      · intro τ _ hne
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [G.purePlan_apply]; simp [hne]
      · intro hnot; exact absurd (mem_univ _) hnot
    simp only [Fin.val_zero, Fin.val_one]; rw [hsum_p 0, hsum_p 1, hleaf_σ]
    dsimp only [G]; rw [(afceHardGame_payoff_one ψ).1, (afceHardGame_payoff_one ψ).2]; norm_num
  exact ⟨σ, hAFCE, G.isAFCCE_of_isAFCE hG hAFCE, hobj⟩

/-- **Lemma (`lem:no satisfiable AFCE`)**: If `ψ` is unsatisfiable, then every AFCCE (hence
every AFCE) of `afceHardGame ψ` has expected social welfare strictly less than `1`. -/
theorem lem_no_satisfiable_AFCE {ψ : List Clause3} (hunsat : ¬ CNF3Sat ψ)
    {μ : (afceHardGame ψ).PureProfile → ℝ} (hAFCCE : (afceHardGame ψ).IsAFCCE μ) :
    (afceHardInstance ψ).objValue μ < 1 := by
  classical
  have hG := afceHardGame_valid ψ
  have hnc := (afceHardGame_isTwoPlayerNoChance ψ).2
  let G := afceHardGame ψ
  rw [G.isAFCCE_iff_unnormalized hG] at hAFCCE
  obtain ⟨hμ, hdev⟩ := hAFCCE
  have hobj_eq : (afceHardInstance ψ).objValue μ =
      -G.expPayoff μ ⟨0, by simp [G, afceHardGame]⟩ := by
    unfold afceHardInstance; simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
    change (∑ p : Fin 2,
      ((([1, 1] : List ℚ).getD p.1 0 : ℚ) : ℝ) *
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p.1 : ℝ) * G.indNode σ v.1) = -_
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ, Rat.cast_one,
      one_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
    have hsum := (afceHardGame_leaf_welfare_eq_neg_p0 ψ hv).1
    calc μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 0 : ℝ) * G.indNode σ v.1 +
          μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 1 : ℝ) * G.indNode σ v.1
        = μ σ * (G.chanceReach v.1 : ℝ) * ((G.payoff v.1 0 : ℝ) + (G.payoff v.1 1 : ℝ)) *
            G.indNode σ v.1 := by ring
      _ = μ σ * (G.chanceReach v.1 : ℝ) * (-(G.payoff v.1 0 : ℝ)) * G.indNode σ v.1 := by rw [hsum]
      _ = -(μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 0 : ℝ) * G.indNode σ v.1) := by ring
  have hex_pos : ∃ σ₀ : G.PureProfile, 0 < μ σ₀ := by
    by_contra hall; push Not at hall
    have h0 : ∑ σ : G.PureProfile, μ σ = 0 :=
      Finset.sum_eq_zero fun σ _ => le_antisymm (hall σ) (hμ.nonneg σ)
    linarith [hμ.sum_eq_one]
  obtain ⟨σ₀, hσ₀_pos⟩ := hex_pos
  have hex_unsat : ∃ k : ℕ, ∃ hk : k < ψ.length,
      ∀ j : Fin 3, afceThetaOf ψ σ₀ (ψ[k].lit j).1 ≠ (ψ[k].lit j).2 := by
    by_contra hall; push Not at hall; apply hunsat
    refine ⟨afceThetaOf ψ σ₀, fun c hc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc; exact hall k hk
  obtain ⟨k, hk, hkfals⟩ := hex_unsat
  let I0 : G.InfoSet ⟨0, by simp [G, afceHardGame]⟩ := ⟨0, afceHardGame_p0_infoSet_root ψ⟩
  let a' : G.Actions ⟨0, by simp [G, afceHardGame]⟩ I0 :=
    ⟨k + 1, by rw [show G.arity 0 0 = 1 + ψ.length from afceHardGame_arity_root ψ]; omega⟩
  have hineq := hdev ⟨0, by simp [G, afceHardGame]⟩ I0 a'
  have hind_one : ∀ v : Fin G.nodes.length, G.indInfoSet I0 v.1 = 1 := by
    intro v; have h0_mem := G.zero_mem_rootNodes hG.1 v
    have hdesc : G.descendantOfInfoSet 0 0 v.1 = true := by
      dsimp only [G]
      exact List.any_eq_true.mpr ⟨0, h0_mem, by
        simp [EFG.isDecisionOf_eq, List.getElem?_eq_getElem
          (show 0 < (afceHardGame ψ).nodes.length by rw [afceHardGame_nodes_length]; omega),
          afceHardGame_getElem_zero]⟩
    simp [EFG.indInfoSet_eq, I0, hdesc]
  have hlhs : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I0 v.1 *
        (G.payoff v.1 0 : ℝ)) = G.expPayoff μ ⟨0, by simp [G, afceHardGame]⟩ := by
    simp only [EFG.expPayoff_eq]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hind_one v]; ring
  have hrhs_ge : -1 + μ σ₀ ≤
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I0 a')) v.1 *
          G.indInfoSet I0 v.1 * (G.payoff v.1 0 : ℝ) := by
    have hterm : ∀ σ : G.PureProfile,
        (∑ v ∈ G.leaves, μ σ * (G.chanceReach v.1 : ℝ) *
          G.indNode (G.overrideProfile σ (G.singleDev I0 a')) v.1 *
          G.indInfoSet I0 v.1 * (G.payoff v.1 0 : ℝ)) =
        μ σ * (G.payoff (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I0 a'))).1 0 : ℝ) := by
      intro σ
      rw [← afceHardGame_sum_leaves ψ (G.overrideProfile σ (G.singleDev I0 a'))
        (fun v => μ σ * (G.payoff v.1 0 : ℝ))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [G.chanceReach_eq_one_of_noChance hnc, hind_one v]; simp; ring
    simp_rw [hterm]
    have hσ₀_pay : (G.payoff (afceLeafOf ψ (G.overrideProfile σ₀ (G.singleDev I0 a'))).1 0 : ℝ) =
        0 := by
      let τ := G.overrideProfile σ₀ (G.singleDev I0 a')
      have hτ_root : (τ ⟨0, by simp [G, afceHardGame]⟩
          ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = k + 1 := by
        simp [τ, EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.singleDev_eq, I0, a']
      have hτ_theta : ∀ x, afceThetaOf ψ τ x = afceThetaOf ψ σ₀ x := by
        intro x
        have h1ne0 : (⟨1, by simp [G, afceHardGame]⟩ : Fin G.numPlayers) ≠
            ⟨0, by simp [G, afceHardGame]⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        unfold afceThetaOf
        split_ifs with hx
        · simp [τ, EFG.overrideProfile_eq]
        · rfl
      set j0 : Fin 3 :=
        ⟨(τ ⟨0, by simp [G, afceHardGame]⟩ ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1,
          lt_of_lt_of_eq (τ ⟨0, by simp [G, afceHardGame]⟩
            ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).2 (afceHardGame_arity_clause ψ hk)⟩
      have hleaf_val : (afceLeafOf ψ τ).1 =
          2 + 10 * k + 2 + 3 * j0.1 + (afceThetaOf ψ σ₀ (ψ[k].lit j0).1).toNat := by
        unfold afceLeafOf
        simp only [hτ_root, show k + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, hτ_theta]
        rfl
      dsimp only [G]; rw [hleaf_val]
      have hpay := (afceHardGame_payoff_leaf ψ hk j0 (afceThetaOf ψ σ₀ (ψ[k].lit j0).1)).1
      rw [hpay]; simp [Ne.symm (hkfals j0)]
    have hsum_lb : ∑ σ : G.PureProfile, (if σ = σ₀ then (0 : ℝ) else -μ σ) ≤
        ∑ σ : G.PureProfile,
          μ σ * (G.payoff (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I0 a'))).1 0 : ℝ) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      split_ifs with hσ
      · subst hσ; rw [hσ₀_pay, mul_zero]
      · have hge := (afceHardGame_leaf_welfare_eq_neg_p0 ψ
          (afceLeafOf_mem_leaves ψ (G.overrideProfile σ (G.singleDev I0 a')))).2
        nlinarith [hμ.nonneg σ]
    have hsum_eval : ∑ σ : G.PureProfile, (if σ = σ₀ then (0 : ℝ) else -μ σ) = -1 + μ σ₀ := by
      have hsub : ∀ σ : G.PureProfile,
          (if σ = σ₀ then (0 : ℝ) else -μ σ) = -μ σ + (if σ = σ₀ then μ σ₀ else 0) := by
        intro σ; split_ifs with hσ <;> [subst hσ; skip] <;> ring
      simp [hsub, Finset.sum_add_distrib, Finset.sum_neg_distrib, hμ.sum_eq_one]
    linarith
  rw [hobj_eq]; linarith

/-- **Corollary (`cor:AFCE`, AFCCE version)**: `afceHardGame ψ` admits a pure AFCCE iff `ψ` is
satisfiable. -/
theorem cor_AFCCE (ψ : List Clause3) :
    (∃ σ : (afceHardGame ψ).PureProfile,
      (afceHardGame ψ).IsAFCCE ((afceHardGame ψ).purePlan σ)) ↔ CNF3Sat ψ := by
  classical
  have hG := afceHardGame_valid ψ
  have hnc := (afceHardGame_isTwoPlayerNoChance ψ).2
  let G := afceHardGame ψ
  constructor
  · rintro ⟨σ, hAFCCE⟩
    by_contra hunsat
    have hobj_lt := lem_no_satisfiable_AFCE hunsat hAFCCE
    have hobj_val : (afceHardInstance ψ).objValue (G.purePlan σ) =
        (G.payoff (afceLeafOf ψ σ).1 0 : ℝ) + (G.payoff (afceLeafOf ψ σ).1 1 : ℝ) := by
      unfold afceHardInstance; simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
      change (∑ p : Fin 2,
        ((([1, 1] : List ℚ).getD p.1 0 : ℚ) : ℝ) *
          ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p.1 : ℝ) * G.indNode τ v.1) = _
      rw [Fin.sum_univ_two]
      have hsum_p : ∀ p : ℕ,
          (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p : ℝ) * G.indNode τ v.1) =
          (G.payoff (afceLeafOf ψ σ).1 p : ℝ) := by
        intro p; rw [Finset.sum_eq_single σ]
        · rw [← afceHardGame_sum_leaves ψ σ (fun v => (G.payoff v.1 p : ℝ))]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [G.purePlan_apply, G.chanceReach_eq_one_of_noChance hnc]; simp [G, mul_comm]
        · intro τ _ hne; refine Finset.sum_eq_zero fun v _ => ?_; rw [G.purePlan_apply]; simp [hne]
        · intro hnot; exact absurd (mem_univ _) hnot
      simp only [Fin.val_zero, Fin.val_one]; rw [hsum_p 0, hsum_p 1]; simp
    have hleaf := afceLeafOf_mem_leaves ψ σ
    have hleaf' : G.isLeaf (afceLeafOf ψ σ).1 = true := (Finset.mem_filter.mp hleaf).2
    simp only [EFG.isLeaf_eq] at hleaf'; rw [List.getElem?_eq_getElem (afceLeafOf ψ σ).2] at hleaf'
    rcases afceHardGame_node_cases ψ (afceLeafOf ψ σ) with
      ⟨_, hget⟩ | ⟨hv1, _⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨k, hk, j, b, hvb, _⟩
    · rw [hget] at hleaf'; cases hleaf'
    · rw [hv1] at hobj_val; obtain ⟨h0, h1⟩ := afceHardGame_payoff_one ψ
      dsimp only [G] at hobj_val; rw [h0, h1] at hobj_val; norm_num at hobj_val; linarith
    · rw [hget] at hleaf'; cases hleaf'
    · rw [hget] at hleaf'; cases hleaf'
    · by_cases hsat_lit : (ψ[k].lit j).2 = b
      · rw [hvb] at hobj_val; obtain ⟨h0, h1⟩ := afceHardGame_payoff_leaf ψ hk j b
        dsimp only [G] at hobj_val; rw [h0, h1] at hobj_val; simp [hsat_lit] at hobj_val
        norm_num at hobj_val; linarith
      · rw [G.isAFCCE_iff_unnormalized hG] at hAFCCE
        let I1 : G.InfoSet ⟨1, by simp [G, afceHardGame]⟩ :=
          ⟨(ψ[k].lit j).1, afceHardGame_p1_infoSet_var ψ hk j⟩
        let a' : G.Actions ⟨1, by simp [G, afceHardGame]⟩ I1 :=
          ⟨(ψ[k].lit j).2.toNat, by
            rw [show G.arity 1 I1.1 = 2 from afceHardGame_arity_var ψ I1]
            cases (ψ[k].lit j).2 <;> decide⟩
        have hineq := hAFCCE.2 ⟨1, by simp [G, afceHardGame]⟩ I1 a'
        have hcollapse : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
            (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
              G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * f τ v) =
            ∑ v ∈ G.leaves, f σ v := by
          intro f
          simp_rw [G.purePlan_apply, G.chanceReach_eq_one_of_noChance hnc, Rat.cast_one, mul_one]
          rw [Finset.sum_eq_single σ]
          · simp
          · intro τ _ hne; simp [hne]
          · intro hnot; exact absurd (mem_univ _) hnot
        have hL : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * G.indNode τ v.1 * G.indInfoSet I1 v.1 *
              (G.payoff v.1 1 : ℝ)) =
            G.indInfoSet I1 (afceLeafOf ψ σ).1 * (G.payoff (afceLeafOf ψ σ).1 1 : ℝ) := by
          calc _ = ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
                G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
                  (G.indNode τ v.1 * G.indInfoSet I1 v.1 * (G.payoff v.1 1 : ℝ)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ v ∈ G.leaves, G.indNode σ v.1 * (G.indInfoSet I1 v.1 * (G.payoff v.1 1 : ℝ)) := by
              rw [hcollapse]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := afceHardGame_sum_leaves ψ σ _
        have hR : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
              G.indNode (G.overrideProfile τ (G.singleDev I1 a')) v.1 *
              G.indInfoSet I1 v.1 * (G.payoff v.1 1 : ℝ)) =
            G.indInfoSet I1 (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I1 a'))).1 *
              (G.payoff (afceLeafOf ψ (G.overrideProfile σ (G.singleDev I1 a'))).1 1 : ℝ) := by
          calc _ = ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
                G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
                  (G.indNode (G.overrideProfile τ (G.singleDev I1 a')) v.1 * G.indInfoSet I1 v.1 *
                    (G.payoff v.1 1 : ℝ)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ v ∈ G.leaves, G.indNode (G.overrideProfile σ (G.singleDev I1 a')) v.1 *
                  (G.indInfoSet I1 v.1 * (G.payoff v.1 1 : ℝ)) := by
              rw [hcollapse]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := afceHardGame_sum_leaves ψ (G.overrideProfile σ (G.singleDev I1 a')) _
        rw [hL, hR] at hineq
        have hm_σ : G.matchesNode σ (2 + 10 * k + 2 + 3 * j.1 + b.toNat) := by
          rw [← hvb]; exact (afceHardGame_matchesNode_leaf_eq ψ σ hleaf).mpr rfl
        obtain ⟨hσ0, hσ1, _⟩ := (afceHardGame_matchesNode_leaf_iff ψ σ hk j b).mp hm_σ
        let τ := G.overrideProfile σ (G.singleDev I1 a')
        have h0ne1 : (⟨0, by simp [G, afceHardGame]⟩ : Fin G.numPlayers) ≠
            ⟨1, by simp [G, afceHardGame]⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hτ0 : (τ ⟨0, by simp [G, afceHardGame]⟩
            ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 = k + 1 := by
          simpa [τ, EFG.overrideProfile_eq, Function.update_of_ne h0ne1] using hσ0
        have hτ1 : (τ ⟨0, by simp [G, afceHardGame]⟩
            ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩).1 = j.1 := by
          simpa [τ, EFG.overrideProfile_eq, Function.update_of_ne h0ne1] using hσ1
        have hτ_b : afceThetaOf ψ τ (ψ[k].lit j).1 = (ψ[k].lit j).2 := by
          unfold afceThetaOf; rw [dite_eq_left (afceHardGame_p1_infoSet_var ψ hk j)]
          have hact : (τ ⟨1, by simp [G, afceHardGame]⟩ I1).1 = (ψ[k].lit j).2.toNat := by
            simp [τ, EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.singleDev_eq, a']
          change decide ((τ ⟨1, by simp [G, afceHardGame]⟩ I1).1 = 1) = (ψ[k].lit j).2
          rw [hact]; cases (ψ[k].lit j).2 <;> rfl
        have hleaf_τ : (afceLeafOf ψ τ).1 =
            2 + 10 * k + 2 + 3 * j.1 + (ψ[k].lit j).2.toNat := by
          unfold afceLeafOf
          simp only [hτ0, show k + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
          have hact : (τ ⟨0, by simp [G, afceHardGame]⟩
              ⟨(τ ⟨0, by simp [G, afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                afceHardGame_p0_infoSet_clause ψ (by omega)⟩).1 = j.1 := by
            have hI : (⟨(τ ⟨0, by simp [G, afceHardGame]⟩
                ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                afceHardGame_p0_infoSet_clause ψ (by omega)⟩ :
                G.InfoSet ⟨0, by simp [G, afceHardGame]⟩) =
                ⟨k + 1, afceHardGame_p0_infoSet_clause ψ hk⟩ :=
              Subtype.ext (by dsimp only; rw [hτ0]; omega)
            rw [hI]; exact hτ1
          have hfin_eq : (⟨(τ ⟨0, by simp [G, afceHardGame]⟩
              ⟨(τ ⟨0, by simp [G, afceHardGame]⟩ ⟨0, afceHardGame_p0_infoSet_root ψ⟩).1 - 1 + 1,
                afceHardGame_p0_infoSet_clause ψ (by omega)⟩).1, by omega⟩ : Fin 3) = j :=
            Fin.ext hact
          rw [hfin_eq, hact, hτ_b]
        have hdesc_lit : ∀ b' : Bool,
            G.indInfoSet I1 (2 + 10 * k + 2 + 3 * j.1 + b'.toNat) = 1 := by
          intro b'
          have hdesc :
              G.descendantOfInfoSet 1 I1.1 (2 + 10 * k + 2 + 3 * j.1 + b'.toNat) = true := by
            dsimp only [G]; simp only [EFG.descendantOfInfoSet_eq, EFG.rootNodes_eq]
            rw [afceHardGame_rootPath_leaf ψ hk j b', List.any_eq_true]
            refine ⟨2 + 10 * k + 1 + 3 * j.1, by simp, ?_⟩
            simp [EFG.isDecisionOf_eq, List.getElem?_eq_getElem
              (show 2 + 10 * k + 1 + 3 * j.1 < (afceHardGame ψ).nodes.length by
                rw [afceHardGame_nodes_length]; omega),
              afceHardGame_lit_node ψ hk j, I1]
          simp [EFG.indInfoSet_eq, hdesc]
        rw [hvb, hleaf_τ, hdesc_lit b, hdesc_lit (ψ[k].lit j).2] at hineq
        dsimp only [G] at hineq
        rw [(afceHardGame_payoff_leaf ψ hk j b).2,
          (afceHardGame_payoff_leaf ψ hk j (ψ[k].lit j).2).2] at hineq
        simp [hsat_lit] at hineq; norm_num at hineq
  · rintro hsat; obtain ⟨σ, _, hAFCCE, _⟩ := lem_pure_AFCE hsat; exact ⟨σ, hAFCCE⟩

/-- **Corollary (`cor:AFCE`)**: `afceHardGame ψ` admits a pure AFCE iff `ψ` is satisfiable. -/
theorem cor_AFCE (ψ : List Clause3) :
    (∃ σ : (afceHardGame ψ).PureProfile,
      (afceHardGame ψ).IsAFCE ((afceHardGame ψ).purePlan σ)) ↔ CNF3Sat ψ :=
  ⟨fun ⟨σ, h⟩ => (cor_AFCCE ψ).mp ⟨σ, (afceHardGame ψ).isAFCCE_of_isAFCE (afceHardGame_valid ψ) h⟩,
   fun hsat => let ⟨σ, h, _, _⟩ := lem_pure_AFCE hsat; ⟨σ, h⟩⟩

/-! ### Polynomial-Time Reductions and NP-Hardness Theorems -/

/-- Reduction from `CNF ℕ` to `EFG` for pure-AFCE/AFCCE `Any`. -/
@[expose] def afceHardReduce (φ : CNF ℕ) : EFG :=
  afceHardGame (toClause3List φ)

/-- Reduction from `CNF ℕ` to `EFGInstance` for AFCE/AFCCE `Threshold`. -/
@[expose] def afceHardInstReduce (φ : CNF ℕ) : EFGInstance :=
  afceHardInstance (toClause3List φ)

private theorem computableInPolyTime_afceHardRoot :
    ComputableInPolyTime
      (fun ψ : List Clause3 =>
        NodeSpec.decision 0 0 (1 :: (List.range ψ.length).map fun k => 2 + 10 * k))
      (encList encClause3) encNodeSpec := by
  have hrange : ComputableInPolyTime (fun ψ : List Clause3 => List.range ψ.length)
      (encList encClause3) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length encClause3)
  have hk_bin : ComputableInPolyTime (fun k : ℕ => 2 + 10 * k) encUnary encNat := by
    have h1 := ComputableInPolyTime.unary_to_binary; fun_prop
  have hroot_ch : ComputableInPolyTime
      (fun ψ : List Clause3 => 1 :: (List.range ψ.length).map fun k => 2 + 10 * k)
      (encList encClause3) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const (encIn := encList encClause3) (encOut := encNat) (1 : ℕ)).prod
        ((ComputableInPolyTime.map hk_bin).comp hrange))
  exact encNodeSpec_decision_polyTime (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
    hroot_ch

private def afceHardStep (ψ : List Clause3) (k : ℕ) : List NodeSpec :=
  clauseGadgetNodes (2 + 10 * k) (k + 1) (ψ.getD k ((0, true), (0, true), (0, true))) [-1, 2] [0, 0]

private theorem computableInPolyTime_afceHardStep :
    ComputableInPolyTime (fun p : List Clause3 × ℕ => afceHardStep p.1 p.2)
      (encPair (encList encClause3) encUnary) (encList encNodeSpec) := by
  have hfst := ComputableInPolyTime.fst (encList encClause3) encUnary
  have hsnd := ComputableInPolyTime.snd (encList encClause3) encUnary
  have hk_bin : ComputableInPolyTime (fun k : ℕ => 2 + 10 * k) encUnary encNat := by
    have h1 := ComputableInPolyTime.unary_to_binary; fun_prop
  have hbase := hk_bin.comp hsnd
  have hinfo := ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp hsnd)
    (ComputableInPolyTime.const 1)
  have hcl := ComputableInPolyTime.listGetDWithInput hfst hsnd ((0, true), (0, true), (0, true))
  have hres := (computableInPolyTime_clauseGadgetNodes [-1, 2] [0, 0]).comp'
    ((hbase.prod hinfo).prod hcl)
  dsimp only at hres
  exact hres

theorem computableInPolyTime_afceHardGame :
    ComputableInPolyTime afceHardGame (encList encClause3) encEFG := by
  have hrange : ComputableInPolyTime (fun ψ : List Clause3 => List.range ψ.length)
      (encList encClause3) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length encClause3)
  have hbody := ComputableInPolyTime.flatMapWithInput hrange computableInPolyTime_afceHardStep
  have hleaf := ComputableInPolyTime.const (encIn := encList encClause3) (encOut := encNodeSpec)
    (NodeSpec.leaf [-1, 2])
  have htail := (ComputableInPolyTime.cons encNodeSpec).comp' (hleaf.prod hbody)
  have hnodes := (ComputableInPolyTime.cons encNodeSpec).comp'
    (computableInPolyTime_afceHardRoot.prod htail)
  have htwo := ComputableInPolyTime.const (encIn := encList encClause3) (encOut := encUnary) (2 : ℕ)
  have hres := encEFG_mk_polyTime htwo hnodes
  dsimp only at hres
  exact hres

theorem computableInPolyTime_afceHardReduce :
    ComputableInPolyTime afceHardReduce encCNF encEFG :=
  computableInPolyTime_afceHardGame.comp computableInPolyTime_toClause3List

theorem computableInPolyTime_afceHardInstReduce :
    ComputableInPolyTime afceHardInstReduce encCNF encEFGInstance := by
  have h1 := computableInPolyTime_afceHardReduce
  have heq : afceHardInstReduce = fun φ => EFGInstance.mk (afceHardReduce φ) [1, 1] 1 := rfl
  rw [heq]; fun_prop

private theorem afceHard_threeSAT_iff_afce (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ afceHardInstReduce φ ∈ AFCEThreshold := by
  rw [← cnf3Sat_toClause3List_iff φ]
  constructor
  · intro hsat
    obtain ⟨σ, hAFCE, _, hobj⟩ := lem_pure_AFCE hsat
    exact ⟨⟨afceHardGame_valid _, rfl⟩, (afceHardGame _).purePlan σ, hAFCE, by
      change ((1 : ℚ) : ℝ) ≤ (afceHardInstance (toClause3List φ)).objValue _
      rw [hobj]; norm_num⟩
  · rintro ⟨_, μ, hAFCE, hge⟩
    by_contra hunsat
    have hlt := lem_no_satisfiable_AFCE hunsat
      ((afceHardGame _).isAFCCE_of_isAFCE (afceHardGame_valid _) hAFCE)
    change ((1 : ℚ) : ℝ) ≤ (afceHardInstance (toClause3List φ)).objValue μ at hge
    norm_num at hge; linarith

private theorem afceHard_threeSAT_iff_afcce (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ afceHardInstReduce φ ∈ AFCCEThreshold := by
  rw [← cnf3Sat_toClause3List_iff φ]
  constructor
  · intro hsat
    obtain ⟨σ, _, hAFCCE, hobj⟩ := lem_pure_AFCE hsat
    exact ⟨⟨afceHardGame_valid _, rfl⟩, (afceHardGame _).purePlan σ, hAFCCE, by
      change ((1 : ℚ) : ℝ) ≤ (afceHardInstance (toClause3List φ)).objValue _
      rw [hobj]; norm_num⟩
  · rintro ⟨_, μ, hAFCCE, hge⟩
    by_contra hunsat
    have hlt := lem_no_satisfiable_AFCE hunsat hAFCCE
    change ((1 : ℚ) : ℝ) ≤ (afceHardInstance (toClause3List φ)).objValue μ at hge
    norm_num at hge; linarith

/-- **NP-hardness of `AFCEThreshold`** (part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem AFCEThreshold_npHard : NPHard encEFGInstance AFCEThreshold :=
  ThreeSAT_npHard.trans
    ⟨afceHardInstReduce, computableInPolyTime_afceHardInstReduce, afceHard_threeSAT_iff_afce⟩

/-- **NP-hardness of `AFCCEThreshold`** (part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem AFCCEThreshold_npHard : NPHard encEFGInstance AFCCEThreshold :=
  ThreeSAT_npHard.trans
    ⟨afceHardInstReduce, computableInPolyTime_afceHardInstReduce, afceHard_threeSAT_iff_afcce⟩

/-- **NP-hardness of `AFCEThresholdTwoPlayerNoChance`** (part of Proposition 2 / `prop:AFCE`). -/
theorem AFCEThresholdTwoPlayerNoChance_npHard :
    NPHard encEFGInstance AFCEThresholdTwoPlayerNoChance :=
  ThreeSAT_npHard.trans ⟨afceHardInstReduce, computableInPolyTime_afceHardInstReduce, fun φ =>
    (afceHard_threeSAT_iff_afce φ).trans
      ⟨fun ⟨hv, μ, h1, h2⟩ => ⟨hv, afceHardGame_isTwoPlayerNoChance _, μ, h1, h2⟩,
       fun ⟨hv, _, μ, h1, h2⟩ => ⟨hv, μ, h1, h2⟩⟩⟩

/-- **NP-hardness of `AFCCEThresholdTwoPlayerNoChance`** (part of Proposition 2 / `prop:AFCE`). -/
theorem AFCCEThresholdTwoPlayerNoChance_npHard :
    NPHard encEFGInstance AFCCEThresholdTwoPlayerNoChance :=
  ThreeSAT_npHard.trans ⟨afceHardInstReduce, computableInPolyTime_afceHardInstReduce, fun φ =>
    (afceHard_threeSAT_iff_afcce φ).trans
      ⟨fun ⟨hv, μ, h1, h2⟩ => ⟨hv, afceHardGame_isTwoPlayerNoChance _, μ, h1, h2⟩,
       fun ⟨hv, _, μ, h1, h2⟩ => ⟨hv, μ, h1, h2⟩⟩⟩

/-- **NP-hardness of `PureAFCEAnyTwoPlayerNoChance`** (part of Proposition 2 / `prop:AFCE`). -/
theorem PureAFCEAnyTwoPlayerNoChance_npHard :
    NPHard encEFG PureAFCEAnyTwoPlayerNoChance :=
  ThreeSAT_npHard.trans ⟨afceHardReduce, computableInPolyTime_afceHardReduce, fun φ => by
    rw [← cnf3Sat_toClause3List_iff φ, ← cor_AFCE]
    exact ⟨fun h => ⟨afceHardGame_valid _, afceHardGame_isTwoPlayerNoChance _, h⟩,
      fun ⟨_, _, h⟩ => h⟩⟩

/-- **NP-hardness of `PureAFCCEAnyTwoPlayerNoChance`** (part of Proposition 2 / `prop:AFCE`). -/
theorem PureAFCCEAnyTwoPlayerNoChance_npHard :
    NPHard encEFG PureAFCCEAnyTwoPlayerNoChance :=
  ThreeSAT_npHard.trans ⟨afceHardReduce, computableInPolyTime_afceHardReduce, fun φ => by
    rw [← cnf3Sat_toClause3List_iff φ, ← cor_AFCCE]
    exact ⟨fun h => ⟨afceHardGame_valid _, afceHardGame_isTwoPlayerNoChance _, h⟩,
      fun ⟨_, _, h⟩ => h⟩⟩

end Papers.arxiv_2507_11509
