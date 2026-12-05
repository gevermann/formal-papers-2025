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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of EFCE, EFCCE, and NFCCE via Stochastic 3-SAT Games

Constructs the two-player stochastic 3-SAT game `stoch3SATGame ψ` (`H_ψ`, adapted from
von Stengel–Forges 2008 / Chu–Halpern 2001):

* Root node `0` is a chance node picking clause `k ∈ {0, …, m - 1}` uniformly with probability
  `1 / m`.
* Clause node `1 + 10 * k` belongs to player `0` (chooser, infoSet `k`) who selects a literal
  `j ∈ {0, 1, 2}`.
* Literal node `1 + 10 * k + 1 + 3 * j` belongs to player `1` (verifier, infoSet `x`) who
  assigns a truth value `false`/`true`, yielding `(1, 1)` if satisfied and `(0, 0)` otherwise.

When `ψ` is satisfiable, `H_ψ` has a pure Nash equilibrium (hence NFCE, EFCE, EFCCE, NFCCE)
with social welfare `2`; conversely, any correlated plan with social welfare `≥ 2` induces a
satisfying assignment of `ψ`. This establishes `NPHard` for `EFCEThreshold`,
`EFCCEThreshold`, and `NFCCEThreshold` (the hardness half of Theorem 2 / `theo:Correlated-NPCom`).
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime Finset

/-! ### Nonempty 3-Clause Normalization -/

/-- Fixed satisfiable 1-clause `Clause3` list used for the empty CNF formula `[]`. -/
@[expose] def satClause3 : List Clause3 :=
  [((0, true), (0, true), (0, true))]

theorem cnf3Sat_satClause3 : CNF3Sat satClause3 :=
  ⟨fun _ => true, fun c hc => by
    simp only [satClause3, List.mem_singleton] at hc
    subst hc; exact ⟨⟨0, by omega⟩, rfl⟩⟩

/-- Total reduction from `CNF ℕ` to a nonempty `List Clause3` preserving `ThreeSAT`. -/
@[expose] def toNonemptyClause3List (φ : CNF ℕ) : List Clause3 :=
  if φ.isEmpty then satClause3 else toClause3List φ

theorem toNonemptyClause3List_ne_nil (φ : CNF ℕ) : toNonemptyClause3List φ ≠ [] := by
  unfold toNonemptyClause3List
  split_ifs with hem
  · simp [satClause3]
  · simp only [toClause3List_eq]
    split_ifs
    · simp only [ne_eq, List.map_eq_nil_iff]
      intro h; subst h; simp at hem
    · simp [unsatClause3_eq]

theorem cnf3Sat_toNonemptyClause3List_iff (φ : CNF ℕ) :
    CNF3Sat (toNonemptyClause3List φ) ↔ φ ∈ ThreeSAT := by
  unfold toNonemptyClause3List
  split_ifs with hem
  · have hnil : φ = [] := List.isEmpty_iff.mp hem
    subst hnil
    constructor
    · intro _; exact ⟨fun _ hc => False.elim (List.not_mem_nil hc), ⟨fun _ => true, by simp⟩⟩
    · intro _; exact cnf3Sat_satClause3
  · exact cnf3Sat_toClause3List_iff φ

@[fun_prop]
theorem computableInPolyTime_toNonemptyClause3List :
    ComputableInPolyTime toNonemptyClause3List encCNF (encList encClause3) := by
  have hem : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by
    unfold encCNF
    exact ComputableInPolyTime.listIsEmpty' _
  unfold toNonemptyClause3List
  exact ComputableInPolyTime.ite hem (ComputableInPolyTime.const satClause3)
    computableInPolyTime_toClause3List

/-! ### Construction and Validity of `stoch3SATGame` (`H_ψ`) -/

/-- Two-player stochastic 3-SAT game `H_ψ` for a nonempty list `ψ` of 3-clauses. -/
@[expose] def stoch3SATGame (ψ : List Clause3) : EFG :=
  let m : ℚ := (ψ.length : ℚ)
  let root := NodeSpec.chance ((List.range ψ.length).map fun k => (1 / m, 1 + 10 * k))
  let body := (List.range ψ.length).flatMap fun k =>
    clauseGadgetNodes (1 + 10 * k) k (ψ.getD k ((0, true), (0, true), (0, true))) [1, 1] [0, 0]
  ⟨2, root :: body⟩

/-- Instance pairing `stoch3SATGame ψ` with social welfare `[1, 1]` and threshold `2`. -/
@[expose] def stoch3SATInstance (ψ : List Clause3) : EFGInstance :=
  ⟨stoch3SATGame ψ, [1, 1], 2⟩

theorem stoch3SATGame_nodes_length (ψ : List Clause3) :
    (stoch3SATGame ψ).nodes.length = 1 + 10 * ψ.length := by
  unfold stoch3SATGame
  simp only [List.length_cons]
  rw [length_flatMap_const (List.range ψ.length) _ 10 (fun _ _ => length_clauseGadgetNodes ..)]
  simp only [List.length_range]
  ring

private theorem stoch3SATGame_getElem_zero (ψ : List Clause3) :
    (stoch3SATGame ψ).nodes[0]'(by rw [stoch3SATGame_nodes_length]; omega) =
      .chance ((List.range ψ.length).map fun k => (1 / (ψ.length : ℚ), 1 + 10 * k)) := rfl

private theorem stoch3SATGame_getElem_body (ψ : List Clause3) {k r : ℕ}
    (hk : k < ψ.length) (hr : r < 10) :
    (stoch3SATGame ψ).nodes[1 + 10 * k + r]'(by rw [stoch3SATGame_nodes_length]; omega) =
      (clauseGadgetNodes (1 + 10 * k) k ψ[k] [1, 1] [0, 0])[r]'(by
        rw [length_clauseGadgetNodes]; exact hr) := by
  let body := (List.range ψ.length).flatMap fun k =>
    clauseGadgetNodes (1 + 10 * k) k (ψ.getD k ((0, true), (0, true), (0, true))) [1, 1] [0, 0]
  have hlt : 10 * k + r < body.length := by
    dsimp only [body]
    rw [length_flatMap_const _ _ 10 (fun _ _ => length_clauseGadgetNodes ..), List.length_range]
    omega
  have hstep := getElem_flatMap_const (List.range ψ.length)
    (fun k => clauseGadgetNodes (1 + 10 * k) k
      (ψ.getD k ((0, true), (0, true), (0, true))) [1, 1] [0, 0])
    10 (by omega) (fun _ _ => length_clauseGadgetNodes ..) (10 * k + r) hlt
  have hdiv : (10 * k + r) / 10 = k := by omega
  have hmod : (10 * k + r) % 10 = r := by omega
  have hgetD : ψ.getD k ((0, true), (0, true), (0, true)) = ψ[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hidx : (stoch3SATGame ψ).nodes[1 + 10 * k + r]'(by rw [stoch3SATGame_nodes_length]; omega) =
      body[10 * k + r]'hlt := by
    have hopt : (stoch3SATGame ψ).nodes[1 + 10 * k + r]? = body[10 * k + r]? := by
      unfold stoch3SATGame
      change (NodeSpec.chance _ :: body)[1 + 10 * k + r]? = body[10 * k + r]?
      rw [show 1 + 10 * k + r = (10 * k + r) + 1 by omega]
      simp only [List.getElem?_cons_succ]
    rw [List.getElem?_eq_getElem (by rw [stoch3SATGame_nodes_length]; omega),
      List.getElem?_eq_getElem hlt] at hopt
    exact Option.some.inj hopt
  rw [hidx]
  dsimp only [body]
  rw [hstep]
  simp only [List.getElem_range, hdiv, hmod, hgetD]

private theorem stoch3SATGame_clause_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    (stoch3SATGame ψ).nodes[1 + 10 * k]'(by rw [stoch3SATGame_nodes_length]; omega) =
      .decision 0 k [1 + 10 * k + 1, 1 + 10 * k + 4, 1 + 10 * k + 7] := by
  simpa [clauseGadgetNodes_eq] using stoch3SATGame_getElem_body ψ hk (r := 0) (by omega)

private theorem stoch3SATGame_lit_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) (j : Fin 3) :
    (stoch3SATGame ψ).nodes[1 + 10 * k + 1 + 3 * j.1]'(by
      rw [stoch3SATGame_nodes_length]; omega) =
      .decision 1 (ψ[k].lit j).1 [1 + 10 * k + 2 + 3 * j.1, 1 + 10 * k + 3 + 3 * j.1] := by
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_zero] using
      stoch3SATGame_getElem_body ψ hk (r := 1) (by omega)
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_one] using
      stoch3SATGame_getElem_body ψ hk (r := 4) (by omega)
  · simpa [clauseGadgetNodes_eq, litGadgetNodes_eq, Clause3.lit_two] using
      stoch3SATGame_getElem_body ψ hk (r := 7) (by omega)

private theorem stoch3SATGame_leaf_node (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) :
    (stoch3SATGame ψ).nodes[1 + 10 * k + 2 + 3 * j.1 + b.toNat]'(by
      rw [stoch3SATGame_nodes_length]; have := j.2; cases b <;> simp <;> omega) =
      .leaf (if (ψ[k].lit j).2 = b then [1, 1] else [0, 0]) := by
  have hr : 2 + 3 * j.1 + b.toNat < 10 := by
    have := j.2; cases b <;> simp <;> omega
  have h := stoch3SATGame_getElem_body ψ hk hr
  have hidx : 1 + 10 * k + 2 + 3 * j.1 + b.toNat = 1 + 10 * k + (2 + 3 * j.1 + b.toNat) := by
    omega
  simp only [hidx]
  rw [h]
  rcases j with ⟨j, hj⟩
  interval_cases j <;> cases b <;> simp [clauseGadgetNodes_eq, litGadgetNodes_eq] <;> rfl

/-- Four-way structural classification of every node in `stoch3SATGame ψ`. -/
private theorem stoch3SATGame_node_cases (ψ : List Clause3)
    (v : Fin (stoch3SATGame ψ).nodes.length) :
    (v.1 = 0 ∧ (stoch3SATGame ψ).nodes[v.1] =
      .chance ((List.range ψ.length).map fun k => (1 / (ψ.length : ℚ), 1 + 10 * k))) ∨
    (∃ (k : ℕ) (_ : k < ψ.length), v.1 = 1 + 10 * k ∧ (stoch3SATGame ψ).nodes[v.1] =
      .decision 0 k [1 + 10 * k + 1, 1 + 10 * k + 4, 1 + 10 * k + 7]) ∨
    (∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3), v.1 = 1 + 10 * k + 1 + 3 * j.1 ∧
      (stoch3SATGame ψ).nodes[v.1] =
        .decision 1 (ψ[k].lit j).1 [1 + 10 * k + 2 + 3 * j.1, 1 + 10 * k + 3 + 3 * j.1]) ∨
    (∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3) (b : Bool),
      v.1 = 1 + 10 * k + 2 + 3 * j.1 + b.toNat ∧
      (stoch3SATGame ψ).nodes[v.1] =
        .leaf (if (ψ[k].lit j).2 = b then [1, 1] else [0, 0])) := by
  have hvlt : v.1 < 1 + 10 * ψ.length := (stoch3SATGame_nodes_length ψ) ▸ v.2
  by_cases hv0 : v.1 = 0
  · left; refine ⟨hv0, ?_⟩; simp only [hv0]; exact stoch3SATGame_getElem_zero ψ
  · set k := (v.1 - 1) / 10
    set r := (v.1 - 1) % 10
    have hk : k < ψ.length := by omega
    have hr : r < 10 := by omega
    have hv_eq : v.1 = 1 + 10 * k + r := by omega
    interval_cases r
    · right; left
      refine ⟨k, hk, by omega, ?_⟩
      simp only [show v.1 = 1 + 10 * k by omega]; exact stoch3SATGame_clause_node ψ hk
    · right; right; left
      refine ⟨k, hk, ⟨0, by omega⟩, by omega, ?_⟩
      simp only [show v.1 = 1 + 10 * k + 1 + 3 * (⟨0, by omega⟩ : Fin 3).1 by omega]
      exact stoch3SATGame_lit_node ψ hk ⟨0, by omega⟩
    · right; right; right
      refine ⟨k, hk, ⟨0, by omega⟩, false, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨0, by omega⟩ : Fin 3).1 + false.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨0, by omega⟩ false
    · right; right; right
      refine ⟨k, hk, ⟨0, by omega⟩, true, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨0, by omega⟩ : Fin 3).1 + true.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨0, by omega⟩ true
    · right; right; left
      refine ⟨k, hk, ⟨1, by omega⟩, by omega, ?_⟩
      simp only [show v.1 = 1 + 10 * k + 1 + 3 * (⟨1, by omega⟩ : Fin 3).1 by omega]
      exact stoch3SATGame_lit_node ψ hk ⟨1, by omega⟩
    · right; right; right
      refine ⟨k, hk, ⟨1, by omega⟩, false, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨1, by omega⟩ : Fin 3).1 + false.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨1, by omega⟩ false
    · right; right; right
      refine ⟨k, hk, ⟨1, by omega⟩, true, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨1, by omega⟩ : Fin 3).1 + true.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨1, by omega⟩ true
    · right; right; left
      refine ⟨k, hk, ⟨2, by omega⟩, by omega, ?_⟩
      simp only [show v.1 = 1 + 10 * k + 1 + 3 * (⟨2, by omega⟩ : Fin 3).1 by omega]
      exact stoch3SATGame_lit_node ψ hk ⟨2, by omega⟩
    · right; right; right
      refine ⟨k, hk, ⟨2, by omega⟩, false, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨2, by omega⟩ : Fin 3).1 + false.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨2, by omega⟩ false
    · right; right; right
      refine ⟨k, hk, ⟨2, by omega⟩, true, by simp [hv_eq], ?_⟩
      simp only [show v.1 = 1 + 10 * k + 2 + 3 * (⟨2, by omega⟩ : Fin 3).1 + true.toNat by
        simp [hv_eq]]
      exact stoch3SATGame_leaf_node ψ hk ⟨2, by omega⟩ true

private theorem stoch3SATGame_children_mem_iff (ψ : List Clause3)
    (v : Fin (stoch3SATGame ψ).nodes.length) (u : ℕ) :
    u ∈ (stoch3SATGame ψ).nodes[v.1].children ↔
      (v.1 = 0 ∧ ∃ k < ψ.length, u = 1 + 10 * k) ∨
      (∃ k < ψ.length, v.1 = 1 + 10 * k ∧ ∃ j : Fin 3, u = 1 + 10 * k + 1 + 3 * j.1) ∨
      (∃ k < ψ.length, ∃ j : Fin 3, v.1 = 1 + 10 * k + 1 + 3 * j.1 ∧
        (u = 1 + 10 * k + 2 + 3 * j.1 ∨ u = 1 + 10 * k + 3 + 3 * j.1)) := by
  rcases stoch3SATGame_node_cases ψ v with
    ⟨hv0, hget⟩ | ⟨k, hk, hvk, hget⟩ | ⟨k, hk, j, hvj, hget⟩ | ⟨k, hk, j, b, hvb, hget⟩
  · rw [hget]
    simp only [NodeSpec.children_chance,
      List.map_map, Function.comp_def, List.mem_map, List.mem_range,
      hv0, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact Or.inl ⟨k, hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, _, h, _⟩ | ⟨k, _, j, h, _⟩)
      · exact ⟨k, hk, rfl⟩
      · omega
      · omega
  · rw [hget]
    simp only [NodeSpec.children_decision,
      List.mem_cons, List.not_mem_nil, or_false]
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
    simp only [NodeSpec.children_decision,
      List.mem_cons, List.not_mem_nil, or_false]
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
    simp only [NodeSpec.children_leaf,
      List.not_mem_nil, false_iff, not_or, not_and, not_exists]
    refine ⟨fun h => by omega, ?_, ?_⟩
    · intro k' _ h; interval_cases j <;> cases b <;> simp at hvb <;> omega
    · intro k' _ ⟨j', hj'⟩ h
      interval_cases j <;> interval_cases j' <;> cases b <;> simp at hvb <;> omega

private theorem stoch3SATGame_children_nodup (ψ : List Clause3)
    (v : Fin (stoch3SATGame ψ).nodes.length) :
    (stoch3SATGame ψ).nodes[v.1].children.Nodup := by
  rcases stoch3SATGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;> rw [hget]
  · simp only [NodeSpec.children_chance,
    List.map_map, Function.comp_def]
    exact List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  · simp [NodeSpec.children_decision]
  · simp [NodeSpec.children_decision]
  · simp [NodeSpec.children_leaf]

/-- `stoch3SATGame ψ` is a valid EFG whenever `ψ` is nonempty. -/
theorem stoch3SATGame_valid {ψ : List Clause3} (hψ : ψ ≠ []) : (stoch3SATGame ψ).Valid := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hmpos : 0 < ψ.length := List.length_pos_of_ne_nil hψ
  have htree : (stoch3SATGame ψ).TreeValid := by
    refine ⟨by intro h; rw [h] at hlen; simp at hlen; omega, ?_, ?_⟩
    · intro v c hc
      change c ∈ (stoch3SATGame ψ).nodes[v.1].children at hc
      rw [stoch3SATGame_children_mem_iff] at hc
      rcases hc with ⟨hv0, ⟨k, hk, rfl⟩⟩ | ⟨k, hk, hvk, ⟨j, hj⟩, rfl⟩ |
        ⟨k, hk, ⟨j, hj⟩, hvk, rfl | rfl⟩ <;> omega
    · intro u hu
      have hult : u.1 < 1 + 10 * ψ.length := hlen ▸ u.2
      have hex_uniq : ∃ p : Fin (stoch3SATGame ψ).nodes.length,
          u.1 ∈ (stoch3SATGame ψ).nodes[p.1].children ∧
          ∀ v : Fin (stoch3SATGame ψ).nodes.length, u.1 ∈ (stoch3SATGame ψ).nodes[v.1].children →
            v = p := by
        rcases stoch3SATGame_node_cases ψ u with
          ⟨hu0, _⟩ | ⟨k, hk, huk, _⟩ | ⟨k, hk, j, huj, _⟩ | ⟨k, hk, j, b, hub, _⟩
        · omega
        · refine ⟨⟨0, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [stoch3SATGame_children_mem_iff]; exact Or.inl ⟨rfl, k, hk, huk⟩
          · rw [stoch3SATGame_children_mem_iff] at hv
            rcases hv with ⟨h0, _⟩ | ⟨_, _, _, ⟨j, hj⟩, h⟩ | ⟨_, _, ⟨j, hj⟩, _, h | h⟩ <;> omega
        · rcases j with ⟨j, hj⟩
          refine ⟨⟨1 + 10 * k, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [stoch3SATGame_children_mem_iff]; exact Or.inr (Or.inl ⟨k, hk, rfl, ⟨j, hj⟩, huj⟩)
          · rw [stoch3SATGame_children_mem_iff] at hv
            rcases hv with ⟨_, ⟨k', _, h⟩⟩ | ⟨k', _, hvk, ⟨j', hj'⟩, h⟩ |
              ⟨_, _, ⟨j', hj'⟩, _, h | h⟩
            · omega
            · dsimp only at huj h hvk ⊢; interval_cases j <;> interval_cases j' <;> omega
            · dsimp only at huj h; interval_cases j <;> interval_cases j' <;> omega
            · dsimp only at huj h; interval_cases j <;> interval_cases j' <;> omega
        · rcases j with ⟨j, hj⟩
          have hb : b.toNat ≤ 1 := by cases b <;> decide
          refine ⟨⟨1 + 10 * k + 1 + 3 * j, by omega⟩, ?_, fun v hv => Fin.ext ?_⟩
          · rw [stoch3SATGame_children_mem_iff]
            refine Or.inr (Or.inr ⟨k, hk, ⟨j, hj⟩, rfl, ?_⟩)
            cases b <;> [left; right] <;> simp at hub ⊢ <;> omega
          · rw [stoch3SATGame_children_mem_iff] at hv
            rcases hv with ⟨_, ⟨k', _, h⟩⟩ | ⟨k', _, _, ⟨j', hj'⟩, h⟩ |
              ⟨k', _, ⟨j', hj'⟩, hvk, h | h⟩
            · dsimp only at hub h; interval_cases j <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h hvk ⊢
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
            · dsimp only at hub h hvk ⊢
              interval_cases j <;> interval_cases j' <;> cases b <;> simp at hub <;> omega
      obtain ⟨p, hp_mem, hp_uniq⟩ := hex_uniq
      let f : ℕ → ℕ := fun v =>
        match (stoch3SATGame ψ).nodes[v]? with | some ns => ns.children.count u.1 | none => 0
      change ((List.range (stoch3SATGame ψ).nodes.length).map f).sum = 1
      rw [← List.sum_toFinset f List.nodup_range]
      rw [Finset.sum_eq_single p.1]
      · simp only [List.getElem?_eq_getElem p.2]
        rw [(stoch3SATGame_children_nodup ψ p).count]
        simp [hp_mem]
      · intro v hv hvp
        rw [List.mem_toFinset, List.mem_range] at hv
        simp only [List.getElem?_eq_getElem hv]
        exact List.count_eq_zero.mpr fun hmem => hvp (congrArg Fin.val (hp_uniq ⟨v, hv⟩ hmem))
      · intro hnot
        exact absurd (List.mem_toFinset.mpr (List.mem_range.mpr p.2)) hnot
  have hnodes : ∀ v : Fin (stoch3SATGame ψ).nodes.length,
      match (stoch3SATGame ψ).nodes[v] with
      | .leaf ps => ps.length = (stoch3SATGame ψ).numPlayers
      | .chance edges =>
        edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
      | .decision p _ edges => p < (stoch3SATGame ψ).numPlayers ∧ edges ≠ [] := by
    intro v
    rcases stoch3SATGame_node_cases ψ v with
      ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩
    · rw [show (stoch3SATGame ψ).nodes[v] = _ from hget]
      refine ⟨by simp [hmpos.ne'], ?_, ?_⟩
      · intro e he
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
        exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · rw [List.map_map]
        have hconst : (List.range ψ.length).map
            (Prod.fst ∘ fun k => (1 / (ψ.length : ℚ), 1 + 10 * k)) =
            List.replicate ψ.length (1 / (ψ.length : ℚ)) := by
          apply List.ext_getElem (by simp)
          intro i hi _; simp
        rw [hconst, List.sum_replicate, nsmul_eq_mul]
        have hm0 : (ψ.length : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
        field_simp [hm0]
    · rw [show (stoch3SATGame ψ).nodes[v] = _ from hget]
      exact ⟨by simp [stoch3SATGame], List.cons_ne_nil _ _⟩
    · rw [show (stoch3SATGame ψ).nodes[v] = _ from hget]
      exact ⟨by simp [stoch3SATGame], List.cons_ne_nil _ _⟩
    · rw [show (stoch3SATGame ψ).nodes[v] = _ from hget]; dsimp only; split_ifs <;> rfl
  have hdec_class : ∀ (v : Fin (stoch3SATGame ψ).nodes.length) (p I : ℕ) (e : List ℕ),
      (stoch3SATGame ψ).nodes[v] = .decision p I e →
      (p = 0 ∧ ∃ k < ψ.length, I = k ∧ v.1 = 1 + 10 * k ∧ e.length = 3) ∨
      (p = 1 ∧ ∃ (k : ℕ) (hk : k < ψ.length) (j : Fin 3), I = (ψ[k].lit j).1 ∧
        v.1 = 1 + 10 * k + 1 + 3 * j.1 ∧ e.length = 2) := by
    intro v p I e hv
    change (stoch3SATGame ψ).nodes[v.1] = .decision p I e at hv
    rcases stoch3SATGame_node_cases ψ v with
      ⟨_, hget⟩ | ⟨k, hk, hvk, hget⟩ | ⟨k, hk, j, hvj, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;>
      rw [hget] at hv
    · cases hv
    · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj hv
      exact Or.inl ⟨rfl, k, hk, rfl, hvk, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := NodeSpec.decision.inj hv
      exact Or.inr ⟨rfl, k, hk, j, rfl, hvj, rfl⟩
    · cases hv
  refine ⟨htree, hnodes, ?_, ?_⟩
  · intro u v p I e₁ e₂ hu hv
    rcases hdec_class u p I e₁ hu with ⟨rfl, _, _, _, _, hl₁⟩ | ⟨rfl, _, _, _, _, _, hl₁⟩ <;>
    rcases hdec_class v _ _ e₂ hv with ⟨_, _, _, _, _, hl₂⟩ | ⟨_, _, _, _, _, _, hl₂⟩ <;> omega
  · intro u v p I e₁ e₂ hu hv
    rcases hdec_class u p I e₁ hu with ⟨rfl, k₁, hk₁, hI₁, huk₁, _⟩ |
      ⟨rfl, k₁, hk₁, j₁, _, huj₁, _⟩ <;>
    rcases hdec_class v _ _ e₂ hv with ⟨hp, k₂, hk₂, hI₂, hvk₂, _⟩ |
      ⟨hp, k₂, hk₂, j₂, _, hvj₂, _⟩
    · have : k₁ = k₂ := by omega
      subst this; rw [huk₁, hvk₂]
    · omega
    · omega
    · have hp1_nil : ∀ (k : ℕ) (hk : k < ψ.length) (j : Fin 3),
          (stoch3SATGame ψ).playerHistory 1 (1 + 10 * k + 1 + 3 * j.1) = [] := by
        intro k hk j
        have hpar_lit : (stoch3SATGame ψ).parent? (1 + 10 * k + 1 + 3 * j.1) =
            some (1 + 10 * k, j.1) := by
          have hch := (stoch3SATGame ψ).parent?_eq_of_child htree
            (u := ⟨1 + 10 * k, by omega⟩) (a := j.1) (by
              change j.1 < ((stoch3SATGame ψ).nodes[1 + 10 * k]).children.length
              rw [stoch3SATGame_clause_node ψ hk]; exact j.2)
          have hget : ((stoch3SATGame ψ).nodes[1 + 10 * k]'(by omega)).children[j.1]'(by
              rw [stoch3SATGame_clause_node ψ hk]; exact j.2) =
              1 + 10 * k + 1 + 3 * j.1 := by
            have := stoch3SATGame_clause_node ψ hk
            rcases j with ⟨j, hj⟩; interval_cases j <;> simp [this,
              NodeSpec.children_decision]
          simpa [hget] using hch
        have hpar_cl : (stoch3SATGame ψ).parent? (1 + 10 * k) = some (0, k) := by
          have hch := (stoch3SATGame ψ).parent?_eq_of_child htree
            (u := ⟨0, by omega⟩) (a := k) (by
              change k < ((stoch3SATGame ψ).nodes[0]).children.length
              rw [stoch3SATGame_getElem_zero]
              simp only [NodeSpec.children_chance,
                List.map_map, Function.comp_def, List.length_map,
                List.length_range]
              exact hk)
          have hget : ((stoch3SATGame ψ).nodes[0]'(by omega)).children[k]'(by
              rw [stoch3SATGame_getElem_zero]
              simp only [NodeSpec.children_chance,
                List.map_map, Function.comp_def, List.length_map,
                List.length_range]
              exact hk) = 1 + 10 * k := by
            simp [stoch3SATGame_getElem_zero, NodeSpec.children_chance]
          simpa [hget] using hch
        simp only [EFG.playerHistory_eq]
        rw [EFG.rootPath_eq_of_parent hpar_lit, EFG.rootPath_eq_of_parent hpar_cl,
          EFG.rootPath_zero]
        simp [List.getElem?_eq_getElem (show 0 < (stoch3SATGame ψ).nodes.length by omega),
          List.getElem?_eq_getElem (show 1 + 10 * k < (stoch3SATGame ψ).nodes.length by omega),
          stoch3SATGame_getElem_zero, stoch3SATGame_clause_node ψ hk]
      rw [huj₁, hvj₂, hp1_nil k₁ hk₁ j₁, hp1_nil k₂ hk₂ j₂]

/-! ### Exact Evaluation of `stoch3SATGame` -/

private theorem stoch3SATGame_parent_clause {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) :
    (stoch3SATGame ψ).parent? (1 + 10 * k) = some (0, k) := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hch := (stoch3SATGame ψ).parent?_eq_of_child (stoch3SATGame_valid hψ).1
    (u := ⟨0, by omega⟩) (a := k) (by
      change k < ((stoch3SATGame ψ).nodes[0]).children.length
      rw [stoch3SATGame_getElem_zero]
      simp only [NodeSpec.children_chance,
        List.map_map, Function.comp_def, List.length_map,
        List.length_range]
      exact hk)
  simpa [stoch3SATGame_getElem_zero, NodeSpec.children_leaf, NodeSpec.children_chance,
    NodeSpec.children_decision] using hch

private theorem stoch3SATGame_parent_lit {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) (j : Fin 3) :
    (stoch3SATGame ψ).parent? (1 + 10 * k + 1 + 3 * j.1) = some (1 + 10 * k, j.1) := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hch := (stoch3SATGame ψ).parent?_eq_of_child (stoch3SATGame_valid hψ).1
    (u := ⟨1 + 10 * k, by omega⟩) (a := j.1) (by
      change j.1 < ((stoch3SATGame ψ).nodes[1 + 10 * k]).children.length
      rw [stoch3SATGame_clause_node ψ hk]; exact j.2)
  have hget : ((stoch3SATGame ψ).nodes[1 + 10 * k]'(by omega)).children[j.1]'(by
      rw [stoch3SATGame_clause_node ψ hk]; exact j.2) =
      1 + 10 * k + 1 + 3 * j.1 := by
    have := stoch3SATGame_clause_node ψ hk
    rcases j with ⟨j, hj⟩; interval_cases j <;> simp [this,
      NodeSpec.children_decision]
  simpa [hget] using hch

private theorem stoch3SATGame_parent_leaf {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) (j : Fin 3) (b : Bool) :
    (stoch3SATGame ψ).parent? (1 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      some (1 + 10 * k + 1 + 3 * j.1, b.toNat) := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hch := (stoch3SATGame ψ).parent?_eq_of_child (stoch3SATGame_valid hψ).1
    (u := ⟨1 + 10 * k + 1 + 3 * j.1, by omega⟩) (a := b.toNat) (by
      change b.toNat < ((stoch3SATGame ψ).nodes[1 + 10 * k + 1 + 3 * j.1]).children.length
      rw [stoch3SATGame_lit_node ψ hk j]
      simp only [NodeSpec.children_decision,
        List.length_cons, List.length_nil]
      omega)
  have hget : ((stoch3SATGame ψ).nodes[1 + 10 * k + 1 + 3 * j.1]'(by omega)).children[b.toNat]'(by
      rw [stoch3SATGame_lit_node ψ hk j]
      simp only [NodeSpec.children_decision,
        List.length_cons, List.length_nil]
      omega) =
      1 + 10 * k + 2 + 3 * j.1 + b.toNat := by
    have := stoch3SATGame_lit_node ψ hk j
    cases b <;> simp [this,
      NodeSpec.children_decision]
    omega
  simpa [hget] using hch

private theorem stoch3SATGame_rootPath_leaf {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) (j : Fin 3) (b : Bool) :
    (stoch3SATGame ψ).rootPath (1 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [(0, k), (1 + 10 * k, j.1), (1 + 10 * k + 1 + 3 * j.1, b.toNat)] := by
  rw [EFG.rootPath_eq_of_parent (stoch3SATGame_parent_leaf hψ hk j b),
    EFG.rootPath_eq_of_parent (stoch3SATGame_parent_lit hψ hk j),
    EFG.rootPath_eq_of_parent (stoch3SATGame_parent_clause hψ hk),
    EFG.rootPath_zero]; rfl

private theorem stoch3SATGame_chanceReach_leaf {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) (j : Fin 3) (b : Bool) :
    (stoch3SATGame ψ).chanceReach (1 + 10 * k + 2 + 3 * j.1 + b.toNat) = 1 / (ψ.length : ℚ) := by
  have hlen := stoch3SATGame_nodes_length ψ
  simp only [EFG.chanceReach_eq]
  rw [stoch3SATGame_rootPath_leaf hψ hk j b]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [List.getElem?_eq_getElem (show 0 < (stoch3SATGame ψ).nodes.length by omega),
    List.getElem?_eq_getElem (show 1 + 10 * k < (stoch3SATGame ψ).nodes.length by omega),
    List.getElem?_eq_getElem (show 1 + 10 * k + 1 + 3 * j.1 < (stoch3SATGame ψ).nodes.length by
      omega),
    stoch3SATGame_getElem_zero, stoch3SATGame_clause_node ψ hk, stoch3SATGame_lit_node ψ hk j]
  simp only [mul_one]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hk)]
  simp

private theorem stoch3SATGame_p0_infoSet (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length) :
    k ∈ (stoch3SATGame ψ).infoSetsList 0 :=
  ((stoch3SATGame ψ).mem_infoSetsList_iff 0 k).mpr
    ⟨⟨1 + 10 * k, by rw [stoch3SATGame_nodes_length]; omega⟩, _, stoch3SATGame_clause_node ψ hk⟩

private theorem stoch3SATGame_p1_infoSet (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) :
    (ψ[k].lit j).1 ∈ (stoch3SATGame ψ).infoSetsList 1 :=
  ((stoch3SATGame ψ).mem_infoSetsList_iff 1 (ψ[k].lit j).1).mpr
    ⟨⟨1 + 10 * k + 1 + 3 * j.1, by rw [stoch3SATGame_nodes_length]; omega⟩, _,
      stoch3SATGame_lit_node ψ hk j⟩

private theorem stoch3SATGame_arity_clause {ψ : List Clause3} (hψ : ψ ≠ [])
    {k : ℕ} (hk : k < ψ.length) :
    (stoch3SATGame ψ).arity 0 k = 3 := by
  have h := (stoch3SATGame ψ).arity_eq_of_decision (stoch3SATGame_valid hψ)
    (v := ⟨1 + 10 * k, by rw [stoch3SATGame_nodes_length]; omega⟩)
    (stoch3SATGame_clause_node ψ hk)
  simpa using h

private theorem stoch3SATGame_arity_var {ψ : List Clause3} (hψ : ψ ≠ [])
    (I : (stoch3SATGame ψ).InfoSet ⟨1, by simp [stoch3SATGame]⟩) :
    (stoch3SATGame ψ).arity 1 I.1 = 2 := by
  obtain ⟨v, edges, hv⟩ := ((stoch3SATGame ψ).mem_infoSetsList_iff 1 I.1).mp I.2
  have h := (stoch3SATGame ψ).arity_eq_of_decision (stoch3SATGame_valid hψ) (v := v) hv
  change (stoch3SATGame ψ).nodes[v.1] = .decision 1 I.1 edges at hv
  rcases stoch3SATGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨_, _, _, _, _, hget⟩ <;>
    rw [hget] at hv
  · cases hv
  · cases hv
  · obtain ⟨_, _, rfl⟩ := NodeSpec.decision.inj hv
    simpa using h
  · cases hv

private def stochThetaOf (ψ : List Clause3) (σ : (stoch3SATGame ψ).PureProfile) (x : ℕ) : Bool :=
  if hx : x ∈ (stoch3SATGame ψ).infoSetsList 1 then
    decide ((σ ⟨1, by simp [stoch3SATGame]⟩ ⟨x, hx⟩).1 = 1)
  else
    false

private theorem stochThetaOf_toNat {ψ : List Clause3} (hψ : ψ ≠ [])
    (σ : (stoch3SATGame ψ).PureProfile) {x : ℕ} (hx : x ∈ (stoch3SATGame ψ).infoSetsList 1) :
    (stochThetaOf ψ σ x).toNat = (σ ⟨1, by simp [stoch3SATGame]⟩ ⟨x, hx⟩).1 := by
  have hlt : (σ ⟨1, by simp [stoch3SATGame]⟩ ⟨x, hx⟩).1 < 2 :=
    lt_of_lt_of_eq (σ ⟨1, by simp [stoch3SATGame]⟩ ⟨x, hx⟩).2 (stoch3SATGame_arity_var hψ ⟨x, hx⟩)
  unfold stochThetaOf
  rw [dite_eq_left hx]
  set n := (σ ⟨1, by simp [stoch3SATGame]⟩ ⟨x, hx⟩).1
  interval_cases n <;> simp

private def stochLeafOf {ψ : List Clause3} (hψ : ψ ≠ []) (σ : (stoch3SATGame ψ).PureProfile)
    (k : Fin ψ.length) : Fin (stoch3SATGame ψ).nodes.length :=
  let j := (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1
  have hj : j < 3 :=
    lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2
      (stoch3SATGame_arity_clause hψ k.2)
  let b := stochThetaOf ψ σ (ψ[k.1].lit ⟨j, hj⟩).1
  ⟨1 + 10 * k.1 + 2 + 3 * j + b.toNat, by
    rw [stoch3SATGame_nodes_length]
    have : b.toNat ≤ 1 := by generalize b = c; cases c <;> decide
    omega⟩

private theorem stoch3SATGame_matchesNode_leaf_iff {ψ : List Clause3} (hψ : ψ ≠ [])
    (σ : (stoch3SATGame ψ).PureProfile) {k : ℕ} (hk : k < ψ.length) (j : Fin 3) (b : Bool) :
    (stoch3SATGame ψ).matchesNode σ (1 + 10 * k + 2 + 3 * j.1 + b.toNat) ↔
      (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).1 = j.1 ∧
      stochThetaOf ψ σ (ψ[k].lit j).1 = b := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hp0 : (stoch3SATGame ψ).playerHistory 0 (1 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [(k, j.1)] := by
    simp only [EFG.playerHistory_eq]
    rw [stoch3SATGame_rootPath_leaf hψ hk j b]
    simp [List.getElem?_eq_getElem (show 0 < (stoch3SATGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 1 + 10 * k < (stoch3SATGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 1 + 10 * k + 1 + 3 * j.1 < (stoch3SATGame ψ).nodes.length by
        omega),
      stoch3SATGame_getElem_zero, stoch3SATGame_clause_node ψ hk, stoch3SATGame_lit_node ψ hk j]
  have hp1 : (stoch3SATGame ψ).playerHistory 1 (1 + 10 * k + 2 + 3 * j.1 + b.toNat) =
      [((ψ[k].lit j).1, b.toNat)] := by
    simp only [EFG.playerHistory_eq]
    rw [stoch3SATGame_rootPath_leaf hψ hk j b]
    simp [List.getElem?_eq_getElem (show 0 < (stoch3SATGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 1 + 10 * k < (stoch3SATGame ψ).nodes.length by omega),
      List.getElem?_eq_getElem (show 1 + 10 * k + 1 + 3 * j.1 < (stoch3SATGame ψ).nodes.length by
        omega),
      stoch3SATGame_getElem_zero, stoch3SATGame_clause_node ψ hk, stoch3SATGame_lit_node ψ hk j]
  constructor
  · intro hm
    refine ⟨hm ⟨0, by simp [stoch3SATGame]⟩ (k, j.1) (by rw [hp0]; simp)
      (stoch3SATGame_p0_infoSet ψ hk), ?_⟩
    have hx := hm ⟨1, by simp [stoch3SATGame]⟩ ((ψ[k].lit j).1, b.toNat) (by rw [hp1]; simp)
      (stoch3SATGame_p1_infoSet ψ hk j)
    rw [← stochThetaOf_toNat hψ σ (stoch3SATGame_p1_infoSet ψ hk j)] at hx
    cases h1 : stochThetaOf ψ σ (ψ[k].lit j).1 <;> cases b <;> simp_all
  · rintro ⟨h1, h2⟩ i p hp hI
    rcases i with ⟨i, hi⟩; simp only [stoch3SATGame] at hi
    interval_cases i
    · rw [hp0, List.mem_singleton] at hp; subst hp; exact h1
    · rw [hp1, List.mem_singleton] at hp; subst hp
      rw [← stochThetaOf_toNat hψ σ (stoch3SATGame_p1_infoSet ψ hk j), h2]

private theorem stoch3SATGame_sum_leaves {ψ : List Clause3} (hψ : ψ ≠ [])
    (σ : (stoch3SATGame ψ).PureProfile) (f : Fin (stoch3SATGame ψ).nodes.length → ℝ) :
    (∑ v ∈ (stoch3SATGame ψ).leaves, (stoch3SATGame ψ).indNode σ v.1 * f v) =
      ∑ k : Fin ψ.length, f (stochLeafOf hψ σ k) := by
  classical
  have hmem : ∀ k : Fin ψ.length, stochLeafOf hψ σ k ∈ (stoch3SATGame ψ).leaves := by
    intro k
    rw [EFG.leaves_eq, Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩
    unfold stochLeafOf; simp only [EFG.isLeaf_eq]
    set j := (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1
    have hj : j < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2
        (stoch3SATGame_arity_clause hψ k.2)
    set b := stochThetaOf ψ σ (ψ[k.1].lit ⟨j, hj⟩).1
    have hb : b.toNat ≤ 1 := by generalize b = c; cases c <;> decide
    have hlt : 1 + 10 * k.1 + 2 + 3 * j + b.toNat < (stoch3SATGame ψ).nodes.length := by
      rw [stoch3SATGame_nodes_length]; omega
    rw [List.getElem?_eq_getElem hlt, stoch3SATGame_leaf_node ψ k.2 ⟨j, hj⟩ b]
  have hinj : Function.Injective (stochLeafOf hψ σ) := by
    intro k₁ k₂ heq
    have hval := congrArg Fin.val heq
    unfold stochLeafOf at hval; dsimp only at hval
    have hj1 : (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₁.1, stoch3SATGame_p0_infoSet ψ k₁.2⟩).1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₁.1, stoch3SATGame_p0_infoSet ψ k₁.2⟩).2
        (stoch3SATGame_arity_clause hψ k₁.2)
    have hj2 : (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₂.1, stoch3SATGame_p0_infoSet ψ k₂.2⟩).1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₂.1, stoch3SATGame_p0_infoSet ψ k₂.2⟩).2
        (stoch3SATGame_arity_clause hψ k₂.2)
    set b1 := stochThetaOf ψ σ
      (ψ[k₁.1].lit ⟨(σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₁.1, stoch3SATGame_p0_infoSet ψ k₁.2⟩).1,
        hj1⟩).1
    set b2 := stochThetaOf ψ σ
      (ψ[k₂.1].lit ⟨(σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k₂.1, stoch3SATGame_p0_infoSet ψ k₂.2⟩).1,
        hj2⟩).1
    have hb1 : b1.toNat ≤ 1 := by generalize b1 = c; cases c <;> decide
    have hb2 : b2.toNat ≤ 1 := by generalize b2 = c; cases c <;> decide
    exact Fin.ext (by omega)
  have hmatch_iff : ∀ v ∈ (stoch3SATGame ψ).leaves,
      (stoch3SATGame ψ).matchesNode σ v.1 ↔ ∃ k : Fin ψ.length, v = stochLeafOf hψ σ k := by
    intro v hv
    have hleaf : (stoch3SATGame ψ).isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
    simp only [EFG.isLeaf_eq] at hleaf; rw [List.getElem?_eq_getElem v.2] at hleaf
    rcases stoch3SATGame_node_cases ψ v with
      ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨k, hk, j, b, hvb, _⟩
    · rw [hget] at hleaf; cases hleaf
    · rw [hget] at hleaf; cases hleaf
    · rw [hget] at hleaf; cases hleaf
    · have hb : b.toNat ≤ 1 := by cases b <;> decide
      have hjlt := j.2
      rw [hvb, stoch3SATGame_matchesNode_leaf_iff hψ σ hk j b]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨k, hk⟩, Fin.ext ?_⟩
        rw [hvb]; unfold stochLeafOf; dsimp only
        have hj' : (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).1 < 3 :=
          lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).2
            (stoch3SATGame_arity_clause hψ hk)
        have hfin : (⟨(σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).1,
            hj'⟩ : Fin 3) = j := Fin.ext h1
        rw [hfin, h1, h2]
      · rintro ⟨⟨k', hk'⟩, heq⟩
        have hval := congrArg Fin.val heq
        rw [hvb] at hval; unfold stochLeafOf at hval; dsimp only at hval
        set a1 := (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k', stoch3SATGame_p0_infoSet ψ hk'⟩).1
        have hj' : a1 < 3 :=
          lt_of_lt_of_eq (σ ⟨0, by simp [stoch3SATGame]⟩ ⟨k', stoch3SATGame_p0_infoSet ψ hk'⟩).2
            (stoch3SATGame_arity_clause hψ hk')
        set b' := stochThetaOf ψ σ (ψ[k'].lit ⟨a1, hj'⟩).1
        have hb' : b'.toNat ≤ 1 := by generalize b' = c; cases c <;> decide
        have hkeq : k = k' := by omega
        subst hkeq
        have hjeq : j.1 = a1 := by omega
        have hbeq_nat : b.toNat = b'.toNat := by omega
        have hbeq : b = b' := by
          generalize b' = c at hbeq_nat ⊢
          cases b <;> cases c <;> simp_all
        refine ⟨hjeq.symm, ?_⟩
        have hfin : j = ⟨a1, hj'⟩ := Fin.ext hjeq
        rw [hfin, hbeq]
  have hsub : Finset.image (stochLeafOf hψ σ) univ ⊆ (stoch3SATGame ψ).leaves := by
    intro v hv; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact hmem k
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm := (hmatch_iff (stochLeafOf hψ σ k) (hmem k)).mpr ⟨k, rfl⟩
    rw [(stoch3SATGame ψ).indNode_of_matches hm, one_mul]
  · intro v hv hnot
    have hnm : ¬ (stoch3SATGame ψ).matchesNode σ v.1 := fun hm => by
      obtain ⟨k, rfl⟩ := (hmatch_iff v hv).mp hm
      exact hnot (Finset.mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    rw [(stoch3SATGame ψ).indNode_of_not_matches hnm, zero_mul]

private theorem stoch3SATGame_payoff_leaf (ψ : List Clause3) {k : ℕ} (hk : k < ψ.length)
    (j : Fin 3) (b : Bool) (p : Fin 2) :
    (stoch3SATGame ψ).payoff (1 + 10 * k + 2 + 3 * j.1 + b.toNat) p.1 =
      (if (ψ[k].lit j).2 = b then 1 else 0) := by
  have hlen := stoch3SATGame_nodes_length ψ
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  simp only [EFG.payoff_eq]
  rw [List.getElem?_eq_getElem (show 1 + 10 * k + 2 + 3 * j.1 + b.toNat <
    (stoch3SATGame ψ).nodes.length by omega),
    stoch3SATGame_leaf_node ψ hk j b]
  rcases p with ⟨p, hp⟩
  interval_cases p <;> split_ifs <;> norm_num

private theorem stoch3SATGame_payoff_le_one (ψ : List Clause3)
    {v : Fin (stoch3SATGame ψ).nodes.length} (hv : v ∈ (stoch3SATGame ψ).leaves) (p : Fin 2) :
    ((stoch3SATGame ψ).payoff v.1 p.1 : ℝ) ≤ 1 := by
  have hleaf : (stoch3SATGame ψ).isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
  simp only [EFG.isLeaf_eq] at hleaf; rw [List.getElem?_eq_getElem v.2] at hleaf
  rcases stoch3SATGame_node_cases ψ v with
    ⟨_, hget⟩ | ⟨_, _, _, hget⟩ | ⟨_, _, _, _, hget⟩ | ⟨k, hk, j, b, hvb, _⟩
  · rw [hget] at hleaf; cases hleaf
  · rw [hget] at hleaf; cases hleaf
  · rw [hget] at hleaf; cases hleaf
  · rw [hvb, stoch3SATGame_payoff_leaf ψ hk j b p]; split_ifs <;> norm_num

/-! ### Correctness of the Stochastic 3-SAT Reduction -/

/-- If `ψ` is nonempty and satisfiable, `stoch3SATGame ψ` admits a pure Nash equilibrium plan
with social welfare `2`. -/
theorem stoch3SAT_sat_implies_nash {ψ : List Clause3} (hψ : ψ ≠ []) (hsat : CNF3Sat ψ) :
    ∃ σ : (stoch3SATGame ψ).PureProfile,
      (stoch3SATGame ψ).IsNashPlan ((stoch3SATGame ψ).purePlan σ) ∧
      (stoch3SATInstance ψ).objValue ((stoch3SATGame ψ).purePlan σ) = 2 := by
  classical
  obtain ⟨θ, hθ⟩ := hsat
  have hG := stoch3SATGame_valid hψ
  let G := stoch3SATGame ψ
  have hmpos : 0 < ψ.length := List.length_pos_of_ne_nil hψ
  have hm0 : (ψ.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hlit_sat : ∀ (k : ℕ) (hk : k < ψ.length),
      ∃ j : Fin 3, θ (ψ[k].lit j).1 = (ψ[k].lit j).2 :=
    fun k hk => hθ ψ[k] (List.getElem_mem hk)
  let σ : G.PureProfile := fun i I =>
    if hi0 : i.1 = 0 then
      if hk : I.1 < ψ.length then
        let j := Classical.choose (hlit_sat I.1 hk)
        ⟨j.1, by
          have hi_eq : i = ⟨0, by simp [G, stoch3SATGame]⟩ := Fin.ext hi0
          subst hi_eq
          rw [show G.arity 0 I.1 = 3 from stoch3SATGame_arity_clause hψ hk]
          exact j.2⟩
      else ⟨0, G.arity_pos hG I⟩
    else
      ⟨(θ I.1).toNat, by
        have hi_lt : i.1 < 2 := by simpa [G, stoch3SATGame] using i.2
        have hi1 : i = ⟨1, by simp [G, stoch3SATGame]⟩ := Fin.ext (by dsimp only; omega)
        subst hi1
        rw [show G.arity 1 I.1 = 2 from stoch3SATGame_arity_var hψ I]
        cases θ I.1 <;> decide⟩
  have hleaf_pay : ∀ (k : Fin ψ.length) (p : Fin 2),
      (G.payoff (stochLeafOf hψ σ k).1 p.1 : ℝ) = 1 ∧
      (G.chanceReach (stochLeafOf hψ σ k).1 : ℝ) = 1 / (ψ.length : ℝ) := by
    intro k p
    unfold stochLeafOf
    have hcl : (σ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1 =
        (Classical.choose (hlit_sat k.1 k.2)).1 := by simp [σ, k.2]
    have hj_k : (σ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2
        (stoch3SATGame_arity_clause hψ k.2)
    have hfin : (⟨(σ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1,
        hj_k⟩ : Fin 3) = Classical.choose (hlit_sat k.1 k.2) := Fin.ext hcl
    have hth : stochThetaOf ψ σ (ψ[k.1].lit (Classical.choose (hlit_sat k.1 k.2))).1 =
        θ (ψ[k.1].lit (Classical.choose (hlit_sat k.1 k.2))).1 := by
      unfold stochThetaOf
      rw [dite_eq_left (stoch3SATGame_p1_infoSet ψ k.2 _)]
      simp only [σ, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
      cases θ _ <;> rfl
    dsimp only [G]
    rw [hfin, hcl, hth, stoch3SATGame_payoff_leaf ψ k.2 _ _ p,
      stoch3SATGame_chanceReach_leaf hψ k.2]
    have hspec := Classical.choose_spec (hlit_sat k.1 k.2)
    simp [hspec.symm]
  let s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ := fun i α => if α = σ i then 1 else 0
  have hs : ∀ i, IsMixedStrategy (s i) := fun i =>
    isMixedStrategy_iff.mpr ⟨fun α => by simp only [s]; split_ifs <;> norm_num, by simp [s]⟩
  have hprod : G.productPlan s = G.purePlan σ := by
    funext τ
    rw [G.purePlan_apply]
    simp only [EFG.productPlan_eq]
    by_cases hτ : τ = σ
    · subst hτ; simp [s]
    · simp only [hτ, ↓reduceIte]
      have hex : ∃ i : Fin G.numPlayers, τ i ≠ σ i := by
        by_contra hall; push Not at hall; exact hτ (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i) (by simp [s, hi])
  have hexp_σ : ∀ p : Fin G.numPlayers, G.expPayoff (G.purePlan σ) p = 1 := by
    intro p
    simp only [EFG.expPayoff_eq]
    rw [Finset.sum_eq_single σ]
    · calc _ = ∑ v ∈ G.leaves, G.indNode σ v.1 *
              ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 p.1 : ℝ)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [G.purePlan_apply]; simp; ring
        _ = ∑ k : Fin ψ.length, (G.chanceReach (stochLeafOf hψ σ k).1 : ℝ) *
              (G.payoff (stochLeafOf hψ σ k).1 p.1 : ℝ) := stoch3SATGame_sum_leaves hψ σ _
        _ = ∑ _k : Fin ψ.length, (1 / (ψ.length : ℝ)) * 1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hp2 : p.1 < 2 := by simpa [G, stoch3SATGame] using p.2
            have h := hleaf_pay k ⟨p.1, hp2⟩
            rw [h.1, h.2]
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hm0]
    · intro τ _ hne
      exact Finset.sum_eq_zero fun v _ => by rw [G.purePlan_apply]; simp [hne]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hNash : G.IsNashPlan (G.purePlan σ) := by
    refine ⟨s, ⟨hs, fun i β => ?_⟩, hprod.symm⟩
    rw [hprod, hexp_σ i]
    simp only [EFG.expPayoffDev_eq]
    rw [Finset.sum_eq_single σ]
    · calc _ = ∑ v ∈ G.leaves, G.indNode (G.updateProfile σ β) v.1 *
              ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [G.purePlan_apply]; simp; ring
        _ = ∑ k : Fin ψ.length, (G.chanceReach (stochLeafOf hψ (G.updateProfile σ β) k).1 : ℝ) *
              (G.payoff (stochLeafOf hψ (G.updateProfile σ β) k).1 i.1 : ℝ) :=
            stoch3SATGame_sum_leaves hψ (G.updateProfile σ β) _
        _ ≤ ∑ _k : Fin ψ.length, (1 / (ψ.length : ℝ)) * 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hch : (G.chanceReach (stochLeafOf hψ (G.updateProfile σ β) k).1 : ℝ) =
                1 / (ψ.length : ℝ) := by
              dsimp only [G]; unfold stochLeafOf; dsimp only
              have hj_u : (G.updateProfile σ β ⟨0, by simp [G, stoch3SATGame]⟩
                  ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1 < 3 :=
                lt_of_lt_of_eq (G.updateProfile σ β ⟨0, by simp [G, stoch3SATGame]⟩
                  ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2 (stoch3SATGame_arity_clause hψ k.2)
              rw [stoch3SATGame_chanceReach_leaf hψ k.2 ⟨_, hj_u⟩]; simp
            rw [hch]
            have hle := stoch3SATGame_payoff_le_one ψ (v := stochLeafOf hψ (G.updateProfile σ β) k)
              (by
                rw [EFG.leaves_eq, Finset.mem_filter]; refine ⟨mem_univ _, ?_⟩
                unfold stochLeafOf; simp only [EFG.isLeaf_eq]
                set j := (G.updateProfile σ β ⟨0, by simp [G, stoch3SATGame]⟩
                  ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1
                have hj : j < 3 :=
                  lt_of_lt_of_eq (G.updateProfile σ β ⟨0, by simp [G, stoch3SATGame]⟩
                    ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2 (stoch3SATGame_arity_clause hψ k.2)
                set b := stochThetaOf ψ (G.updateProfile σ β) (ψ[k.1].lit ⟨j, hj⟩).1
                have hb : b.toNat ≤ 1 := by generalize b = c; cases c <;> decide
                have hlt : 1 + 10 * k.1 + 2 + 3 * j + b.toNat < (stoch3SATGame ψ).nodes.length := by
                  rw [stoch3SATGame_nodes_length]; omega
                rw [List.getElem?_eq_getElem hlt, stoch3SATGame_leaf_node ψ k.2 ⟨j, hj⟩ b])
              ⟨i.1, by simpa [G, stoch3SATGame] using i.2⟩
            exact mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hm0]
    · intro τ _ hne
      exact Finset.sum_eq_zero fun v _ => by rw [G.purePlan_apply]; simp [hne]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hobj : (stoch3SATInstance ψ).objValue (G.purePlan σ) = 2 := by
    unfold stoch3SATInstance; simp only [EFGInstance.objValue_eq]
    change (∑ p : Fin 2,
      ((([1, 1] : List ℚ).getD p.1 0 : ℚ) : ℝ) *
        G.expPayoff (G.purePlan σ) ⟨p.1, by simpa [G, stoch3SATGame] using p.2⟩) = 2
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hexp_σ ⟨0, by simp [G, stoch3SATGame]⟩,
      hexp_σ ⟨1, by simp [G, stoch3SATGame]⟩]
    norm_num
  exact ⟨σ, hNash, hobj⟩

/-- Conversely, if any mixed plan `μ` achieves social welfare `≥ 2` in `stoch3SATGame ψ`,
then `ψ` is satisfiable. -/
theorem stoch3SAT_objValue_ge_two_implies_sat {ψ : List Clause3} (hψ : ψ ≠ [])
    {μ : (stoch3SATGame ψ).PureProfile → ℝ} (hμ : IsMixedStrategy μ)
    (hge : 2 ≤ (stoch3SATInstance ψ).objValue μ) : CNF3Sat ψ := by
  classical
  let G := stoch3SATGame ψ
  have hmpos : 0 < ψ.length := List.length_pos_of_ne_nil hψ
  have hm0 : (ψ.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hobj_rw : (stoch3SATInstance ψ).objValue μ =
      ∑ σ : G.PureProfile, μ σ *
        ((1 / (ψ.length : ℝ)) * ∑ k : Fin ψ.length,
          ((G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) + (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ))) := by
    unfold stoch3SATInstance; simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
    change (∑ p : Fin 2,
      ((([1, 1] : List ℚ).getD p.1 0 : ℚ) : ℝ) *
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p.1 : ℝ) * G.indNode σ v.1) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.getD_cons_zero, List.getD_cons_succ, Rat.cast_one,
      one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    calc _ = ∑ v ∈ G.leaves, G.indNode σ v.1 *
          (μ σ * (G.chanceReach v.1 : ℝ) * ((G.payoff v.1 0 : ℝ) + (G.payoff v.1 1 : ℝ))) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin ψ.length,
          μ σ * (G.chanceReach (stochLeafOf hψ σ k).1 : ℝ) *
            ((G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) + (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ)) :=
        stoch3SATGame_sum_leaves hψ σ _
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hch : (G.chanceReach (stochLeafOf hψ σ k).1 : ℝ) = 1 / (ψ.length : ℝ) := by
          dsimp only [G]; unfold stochLeafOf; dsimp only
          have hj_k : (σ ⟨0, by simp [G, stoch3SATGame]⟩
              ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1 < 3 :=
            lt_of_lt_of_eq (σ ⟨0, by simp [G, stoch3SATGame]⟩
              ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2 (stoch3SATGame_arity_clause hψ k.2)
          rw [stoch3SATGame_chanceReach_leaf hψ k.2 ⟨_, hj_k⟩]; simp
        rw [hch]; ring
  have hterm_le : ∀ (σ : G.PureProfile) (k : Fin ψ.length),
      (G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) + (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ) ≤ 2 := by
    intro σ k
    dsimp only [G]; unfold stochLeafOf; dsimp only
    have hj_k : (σ ⟨0, by simp [G, stoch3SATGame]⟩
        ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).1 < 3 :=
      lt_of_lt_of_eq (σ ⟨0, by simp [G, stoch3SATGame]⟩
        ⟨k.1, stoch3SATGame_p0_infoSet ψ k.2⟩).2 (stoch3SATGame_arity_clause hψ k.2)
    rw [stoch3SATGame_payoff_leaf ψ k.2 ⟨_, hj_k⟩ _ ⟨0, by omega⟩,
      stoch3SATGame_payoff_leaf ψ k.2 ⟨_, hj_k⟩ _ ⟨1, by omega⟩]
    split_ifs <;> norm_num
  have hprof_le : ∀ σ : G.PureProfile,
      (1 / (ψ.length : ℝ)) * ∑ k : Fin ψ.length,
        ((G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) +
          (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ)) ≤ 2 := by
    intro σ
    have hsum : ∑ k : Fin ψ.length,
        ((G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) + (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ)) ≤
        ∑ _k : Fin ψ.length, (2 : ℝ) :=
      Finset.sum_le_sum fun k _ => hterm_le σ k
    have hconst : (∑ _k : Fin ψ.length, (2 : ℝ)) = 2 * (ψ.length : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h1 : (1 / (ψ.length : ℝ)) * (2 * (ψ.length : ℝ)) = 2 := by field_simp [hm0]
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hconst)
      (div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg ψ.length))
    linarith
  have hex_good : ∃ σ₀ : G.PureProfile,
      (1 / (ψ.length : ℝ)) * ∑ k : Fin ψ.length,
        ((G.payoff (stochLeafOf hψ σ₀ k).1 0 : ℝ) +
          (G.payoff (stochLeafOf hψ σ₀ k).1 1 : ℝ)) = 2 := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ σ : G.PureProfile,
        (1 / (ψ.length : ℝ)) * ∑ k : Fin ψ.length,
          ((G.payoff (stochLeafOf hψ σ k).1 0 : ℝ) + (G.payoff (stochLeafOf hψ σ k).1 1 : ℝ)) < 2 :=
      fun σ => lt_of_le_of_ne (hprof_le σ) (hall σ)
    have hex_pos : ∃ σ₀ : G.PureProfile, 0 < μ σ₀ := by
      by_contra h0; push Not at h0
      have : ∑ σ : G.PureProfile, μ σ = 0 :=
        Finset.sum_eq_zero fun σ _ => le_antisymm (h0 σ) (hμ.nonneg σ)
      linarith [hμ.sum_eq_one]
    obtain ⟨σ₀, hσ₀⟩ := hex_pos
    have hlt : (stoch3SATInstance ψ).objValue μ < ∑ σ : G.PureProfile, μ σ * 2 := by
      rw [hobj_rw]
      exact Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (hprof_le σ) (hμ.nonneg σ))
        ⟨σ₀, mem_univ _, mul_lt_mul_of_pos_left (hlt_all σ₀) hσ₀⟩
    rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul] at hlt
    linarith
  obtain ⟨σ₀, hσ₀_eq⟩ := hex_good
  refine ⟨stochThetaOf ψ σ₀, fun c hc => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hsum_eq : ∑ k' : Fin ψ.length,
      (2 - ((G.payoff (stochLeafOf hψ σ₀ k').1 0 : ℝ) +
        (G.payoff (stochLeafOf hψ σ₀ k').1 1 : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ k' : Fin ψ.length,
        ((G.payoff (stochLeafOf hψ σ₀ k').1 0 : ℝ) +
          (G.payoff (stochLeafOf hψ σ₀ k').1 1 : ℝ)) = 2 * (ψ.length : ℝ) := by
      have h1 := congrArg (fun x => (ψ.length : ℝ) * x) hσ₀_eq
      field_simp [hm0] at h1
      linarith
    linarith
  have hk_eq : (G.payoff (stochLeafOf hψ σ₀ ⟨k, hk⟩).1 0 : ℝ) +
      (G.payoff (stochLeafOf hψ σ₀ ⟨k, hk⟩).1 1 : ℝ) = 2 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
      sub_nonneg.mpr (hterm_le σ₀ k')).mp hsum_eq ⟨k, hk⟩ (mem_univ _)
    linarith
  set j := (σ₀ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).1
  have hj : j < 3 :=
    lt_of_lt_of_eq (σ₀ ⟨0, by simp [G, stoch3SATGame]⟩ ⟨k, stoch3SATGame_p0_infoSet ψ hk⟩).2
      (stoch3SATGame_arity_clause hψ hk)
  dsimp only [G] at hk_eq
  unfold stochLeafOf at hk_eq; dsimp only at hk_eq
  rw [stoch3SATGame_payoff_leaf ψ hk ⟨j, hj⟩ _ ⟨0, by omega⟩,
    stoch3SATGame_payoff_leaf ψ hk ⟨j, hj⟩ _ ⟨1, by omega⟩] at hk_eq
  by_cases hsat_j : (ψ[k].lit ⟨j, hj⟩).2 = stochThetaOf ψ σ₀ (ψ[k].lit ⟨j, hj⟩).1
  · exact ⟨⟨j, hj⟩, hsat_j.symm⟩
  · dsimp only [j] at hk_eq hsat_j
    simp [hsat_j] at hk_eq

/-! ### Polynomial-Time Reduction and NP-Hardness for EFCE, EFCCE, NFCCE -/

/-- Reduction from `CNF ℕ` to `EFGInstance` via `stoch3SATGame`. -/
@[expose] def stoch3SATInstReduce (φ : CNF ℕ) : EFGInstance :=
  stoch3SATInstance (toNonemptyClause3List φ)

private def stoch3SATStep (ψ : List Clause3) (k : ℕ) : List NodeSpec :=
  clauseGadgetNodes (1 + 10 * k) k (ψ.getD k ((0, true), (0, true), (0, true))) [1, 1] [0, 0]

private theorem computableInPolyTime_stoch3SATStep :
    ComputableInPolyTime (fun p : List Clause3 × ℕ => stoch3SATStep p.1 p.2)
      (encPair (encList encClause3) encUnary) (encList encNodeSpec) := by
  have hfst := ComputableInPolyTime.fst (encList encClause3) encUnary
  have hsnd := ComputableInPolyTime.snd (encList encClause3) encUnary
  have hinfo := ComputableInPolyTime.unary_to_binary.comp hsnd
  have hk_bin : ComputableInPolyTime (fun k : ℕ => 1 + 10 * k) encUnary encNat := by
    have h1 := ComputableInPolyTime.unary_to_binary; fun_prop
  have hbase := hk_bin.comp hsnd
  have hcl := ComputableInPolyTime.listGetDWithInput hfst hsnd ((0, true), (0, true), (0, true))
  have hres := (computableInPolyTime_clauseGadgetNodes [1, 1] [0, 0]).comp'
    ((hbase.prod hinfo).prod hcl)
  dsimp only at hres
  exact hres

theorem computableInPolyTime_stoch3SATGame :
    ComputableInPolyTime stoch3SATGame (encList encClause3) encEFG := by
  have hrange : ComputableInPolyTime (fun ψ : List Clause3 => List.range ψ.length)
      (encList encClause3) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length encClause3)
  have hm : ComputableInPolyTime (fun ψ : List Clause3 => (1 : ℚ) / (ψ.length : ℚ))
      (encList encClause3) encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length encClause3)))
  have hfst := ComputableInPolyTime.fst (encList encClause3) encUnary
  have hsnd := ComputableInPolyTime.snd (encList encClause3) encUnary
  have hk_bin : ComputableInPolyTime (fun k : ℕ => 1 + 10 * k) encUnary encNat := by
    have h1 := ComputableInPolyTime.unary_to_binary; fun_prop
  have hbase := hk_bin.comp hsnd
  have hroot_step : ComputableInPolyTime
      (fun p : List Clause3 × ℕ => ((1 : ℚ) / (p.1.length : ℚ), 1 + 10 * p.2))
      (encPair (encList encClause3) encUnary) (encPair encRat encNat) :=
    (hm.comp hfst).prod hbase
  have hroot_edges := ComputableInPolyTime.mapWithInput
    (f := fun ψ k => ((1 : ℚ) / (ψ.length : ℚ), 1 + 10 * k)) hrange hroot_step
  have hroot : ComputableInPolyTime
      (fun ψ : List Clause3 =>
        NodeSpec.chance ((List.range ψ.length).map fun k => (1 / (ψ.length : ℚ), 1 + 10 * k)))
      (encList encClause3) encNodeSpec :=
    encNodeSpec_chance_polyTime hroot_edges
  have hbody := ComputableInPolyTime.flatMapWithInput hrange computableInPolyTime_stoch3SATStep
  have hnodes := (ComputableInPolyTime.cons encNodeSpec).comp' (hroot.prod hbody)
  have htwo := ComputableInPolyTime.const (encIn := encList encClause3) (encOut := encUnary) (2 : ℕ)
  have hres := encEFG_mk_polyTime htwo hnodes
  dsimp only at hres
  exact hres

theorem computableInPolyTime_stoch3SATInstReduce :
    ComputableInPolyTime stoch3SATInstReduce encCNF encEFGInstance := by
  have hg : ComputableInPolyTime (fun φ : CNF ℕ => stoch3SATGame (toNonemptyClause3List φ))
      encCNF encEFG :=
    computableInPolyTime_stoch3SATGame.comp computableInPolyTime_toNonemptyClause3List
  have heq : stoch3SATInstReduce =
      fun φ => EFGInstance.mk (stoch3SATGame (toNonemptyClause3List φ)) [1, 1] 2 := rfl
  rw [heq]
  fun_prop

private theorem stoch3SAT_npHard_of_eq (EqPred : ∀ G : EFG, (G.PureProfile → ℝ) → Prop)
    (hNashImp : ∀ {G : EFG} {μ}, G.Valid → G.IsNashPlan μ → EqPred G μ)
    (hMixed : ∀ {G : EFG} {μ}, EqPred G μ → IsMixedStrategy μ) :
    NPHard encEFGInstance
      {inst | inst.Valid ∧ ∃ μ, EqPred inst.game μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ} := by
  refine ThreeSAT_npHard.trans ⟨stoch3SATInstReduce, computableInPolyTime_stoch3SATInstReduce, ?_⟩
  intro φ
  rw [← cnf3Sat_toNonemptyClause3List_iff φ]
  have hne := toNonemptyClause3List_ne_nil φ
  have hG := stoch3SATGame_valid hne
  constructor
  · intro hsat
    obtain ⟨σ, hNash, hobj⟩ := stoch3SAT_sat_implies_nash hne hsat
    exact ⟨⟨hG, rfl⟩, (stoch3SATGame _).purePlan σ, hNashImp hG hNash,
      by change ((2 : ℚ) : ℝ) ≤ (stoch3SATInstance _).objValue _; rw [hobj]; norm_num⟩
  · rintro ⟨_, μ, hEq, hge⟩
    change ((2 : ℚ) : ℝ) ≤ (stoch3SATInstance (toNonemptyClause3List φ)).objValue μ at hge
    norm_num at hge
    exact stoch3SAT_objValue_ge_two_implies_sat hne (hMixed hEq) hge

/-- **NP-hardness of `EFCEThreshold`** (part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem EFCEThreshold_npHard : NPHard encEFGInstance EFCEThreshold :=
  stoch3SAT_npHard_of_eq (fun G μ => G.IsEFCE μ)
    (fun hG hN => EFG.isEFCE_of_isNFCE hG (EFG.isNFCE_of_isNashPlan hN)) (fun h => h.1)

/-- **NP-hardness of `EFCCEThreshold`** (part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem EFCCEThreshold_npHard : NPHard encEFGInstance EFCCEThreshold :=
  stoch3SAT_npHard_of_eq (fun G μ => G.IsEFCCE μ)
    (fun hG hN => EFG.isEFCCE_of_isEFCE hG (EFG.isEFCE_of_isNFCE hG (EFG.isNFCE_of_isNashPlan hN)))
    (fun h => h.1)

/-- **NP-hardness of `NFCCEThreshold`** (part of Theorem 2 / `theo:Correlated-NPCom`). -/
theorem NFCCEThreshold_npHard : NPHard encEFGInstance NFCCEThreshold :=
  stoch3SAT_npHard_of_eq (fun G μ => G.IsNFCCE μ)
    (fun _ hN => EFG.isNFCCE_of_isNFCE (EFG.isNFCE_of_isNashPlan hN)) (fun h => h.1)

end Papers.arxiv_2507_11509
