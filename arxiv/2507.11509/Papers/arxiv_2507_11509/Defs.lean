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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.GameTheory.MixedStrategy
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extensive-Form Games, Correlated Equilibria, and Decision Problems

Core definitions for *"On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games"* (Cheval, Horn, Paul, Shirmohammadi, arXiv:2507.11509):

* Concrete encodable carrier `EFG` for finite multi-player stochastic extensive-form games
  with imperfect information, rational chance probabilities, and rational payoffs, together
  with `EFGInstance` pairing a game with a linear rational objective `ω` and threshold `λ`.
* Binary encodings `encNodeSpec`, `encEFG`, `encEFGInstance` in the `Turing.MultiTapeTM`
  framework.
* Tree validity (`EFG.Valid`), perfect recall (`EFG.PerfectRecall`), histories, chance reach
  probabilities, pure strategies, partial strategies, and correlated plans.
* All seven equilibrium notions studied in the paper (`IsNashEquilibrium`, `IsNFCE`,
  `IsNFCCE`, `IsEFCE`, `IsEFCCE`, `IsAFCE`, `IsAFCCE`) and the `Threshold` and `PureAny`
  decision problems.
-/

public section

namespace Papers.arxiv_2507_11509

open Turing.MultiTapeTM Cslib.GameTheory Finset

/-! ### Concrete Encodable Extensive-Form Games -/

/-- Specification of a single node in a finite extensive-form game tree stored in topological
order (every child index is strictly larger than its parent index). -/
inductive NodeSpec where
  /-- Terminal leaf node with rational payoff vector `(u_0, ..., u_{n-1})`. -/
  | leaf (payoffs : List ℚ)
  /-- Chance node with outgoing `(probability, childIndex)` edges. -/
  | chance (edges : List (ℚ × ℕ))
  /-- Decision node controlled by `player` at information set `infoSet`, with child indices. -/
  | decision (player : ℕ) (infoSet : ℕ) (edges : List ℕ)
  deriving DecidableEq

/-- Binary encoding of `NodeSpec` via `enc_inductive`. -/
enc_inductive encNodeSpec : NodeSpec where
  | leaf : (encList encRat)
  | chance : (encList (encPair encRat encNat))
  | decision : encNat, encNat, (encList encNat)

/-- A finite multi-player stochastic extensive-form game with imperfect information, represented
as a list of nodes in topological order (root at index `0`). -/
@[ext]
structure EFG where
  /-- Number of players `n`. -/
  numPlayers : ℕ
  /-- Nodes of the game tree in topological order, with root at index `0`. -/
  nodes : List NodeSpec
  deriving DecidableEq

/-- Binary encoding of `EFG` (`numPlayers` in unary since every leaf carries `n` payoffs,
followed by the framed list of encoded nodes). -/
enc_structure encEFG : EFG where
  numPlayers : encUnary, nodes : (encList encNodeSpec)

/-- A `Threshold` problem instance: an extensive-form game `game`, linear objective weights
`objWeights` in `ℚ^n`, and rational threshold `threshold`. -/
@[ext]
structure EFGInstance where
  /-- The underlying extensive-form game. -/
  game : EFG
  /-- Linear objective weights `(w_0, ..., w_{n-1})`. -/
  objWeights : List ℚ
  /-- Rational threshold `λ`. -/
  threshold : ℚ
  deriving DecidableEq

/-- Binary encoding of `EFGInstance`. -/
enc_structure encEFGInstance : EFGInstance where
  game : encEFG, objWeights : (encList encRat), threshold : encRat

/-! ### Tree Navigation, Histories, and Chance Reach Probabilities -/

/-- The list of child node indices of a `NodeSpec`. -/
@[expose] def NodeSpec.children : NodeSpec → List ℕ
  | .leaf _ => []
  | .chance edges => edges.map Prod.snd
  | .decision _ _ edges => edges

/-- Whether node `v` is a leaf of `G`. -/
@[expose] def EFG.isLeaf (G : EFG) (v : ℕ) : Bool :=
  match G.nodes[v]? with
  | some (.leaf _) => true
  | _ => false

/-- Whether node `v` is a decision node of player `p` in information set `I`. -/
@[expose] def EFG.isDecisionOf (G : EFG) (v p I : ℕ) : Bool :=
  match G.nodes[v]? with
  | some (.decision p' I' _) => decide (p' = p ∧ I' = I)
  | _ => false

/-- Payoff of player `p` at node `v` (zero if not a leaf or out of bounds). -/
@[expose] def EFG.payoff (G : EFG) (v p : ℕ) : ℚ :=
  match G.nodes[v]? with
  | some (.leaf ps) => ps.getD p 0
  | _ => 0

/-- Find the unique parent `(u, a)` of node `v` among indices `u < v` such that the `a`-th child
of `u` is `v`. Returns `none` if no such parent exists (in particular for root `0`). -/
def EFG.parent? (G : EFG) (v : ℕ) : Option (ℕ × ℕ) :=
  (List.range (min v G.nodes.length)).findSome? fun u =>
    match G.nodes[u]? with
    | none => none
    | some ns =>
      let cs := ns.children
      let idx := cs.idxOf v
      if idx < cs.length then some (u, idx) else none

theorem EFG.parent?_lt {G : EFG} {v u a : ℕ} (h : G.parent? v = some (u, a)) : u < v := by
  unfold EFG.parent? at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, x, l₂, hrange, hx, -⟩ := h
  have hxmem : x ∈ List.range (min v G.nodes.length) := by
    rw [hrange]; simp
  have hxlt : x < min v G.nodes.length := List.mem_range.mp hxmem
  cases hget : G.nodes[x]? with
  | none => simp [hget] at hx
  | some ns =>
    simp only [hget] at hx
    split_ifs at hx
    cases hx
    exact lt_of_lt_of_le hxlt (Nat.min_le_left _ _)

theorem EFG.parent?_edge {G : EFG} {v u a : ℕ} (h : G.parent? v = some (u, a)) :
    ∃ ns, G.nodes[u]? = some ns ∧ a < ns.children.length ∧ ns.children[a]? = some v := by
  unfold EFG.parent? at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, x, _, _, hx, -⟩ := h
  cases hget : G.nodes[x]? with
  | none => simp [hget] at hx
  | some ns =>
    simp only [hget] at hx
    split_ifs at hx with hlt
    cases hx
    refine ⟨ns, hget, hlt, ?_⟩
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (List.getElem_idxOf hlt)

/-- The path from the root to node `v`, as a list of `(parentNode, edgeIndex)` pairs in
root-to-`v` order. -/
def EFG.rootPath (G : EFG) (v : ℕ) : List (ℕ × ℕ) :=
  match h : G.parent? v with
  | none => []
  | some (u, a) =>
    have _hlt : u < v := G.parent?_lt h
    G.rootPath u ++ [(u, a)]
termination_by v

theorem EFG.rootPath_eq_nil_of_parent_none {G : EFG} {v : ℕ} (h : G.parent? v = none) :
    G.rootPath v = [] := by
  conv_lhs => unfold EFG.rootPath
  split
  · rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem EFG.rootPath_zero (G : EFG) : G.rootPath 0 = [] :=
  G.rootPath_eq_nil_of_parent_none (by simp [EFG.parent?])

theorem EFG.rootPath_eq_of_parent {G : EFG} {v u a : ℕ} (h : G.parent? v = some (u, a)) :
    G.rootPath v = G.rootPath u ++ [(u, a)] := by
  conv_lhs => unfold EFG.rootPath
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i u' a' h'
    rw [h] at h'
    cases h'
    rfl

/-- All nodes on the path from the root to `v` (including `v` itself). -/
@[expose] def EFG.rootNodes (G : EFG) (v : ℕ) : List ℕ :=
  (G.rootPath v).map Prod.fst ++ [v]

/-- Whether `u` is an ancestor of `v` (reflexive: `u = v` counts). -/
@[expose] def EFG.isAncestor (G : EFG) (u v : ℕ) : Bool :=
  u ∈ G.rootNodes v

/-- The history of node `v` restricted to player `p`: the sequence of `(infoSet, actionIdx)`
pairs belonging to player `p` along the path from the root to `v`. -/
@[expose] def EFG.playerHistory (G : EFG) (p v : ℕ) : List (ℕ × ℕ) :=
  (G.rootPath v).filterMap fun (u, a) =>
    match G.nodes[u]? with
    | some (.decision p' I _) => if p' = p then some (I, a) else none
    | _ => none

/-- The product of chance edge probabilities along the path from the root to node `v`. -/
@[expose] def EFG.chanceReach (G : EFG) (v : ℕ) : ℚ :=
  ((G.rootPath v).map fun (u, a) =>
    match G.nodes[u]? with
    | some (.chance edges) => (edges.getD a (0, 0)).1
    | _ => 1).prod

theorem EFG.chanceReach_zero (G : EFG) : G.chanceReach 0 = 1 := by
  simp [EFG.chanceReach, EFG.rootPath_zero]

theorem EFG.chanceReach_of_parent {G : EFG} {v u a : ℕ} (h : G.parent? v = some (u, a)) :
    G.chanceReach v = G.chanceReach u *
      (match G.nodes[u]? with
       | some (.chance edges) => (edges.getD a (0, 0)).1
       | _ => 1) := by
  simp [EFG.chanceReach, EFG.rootPath_eq_of_parent h]

/-- Whether node `v` is a descendant of some node in information set `I` of player `p`
(including nodes in `I` themselves). -/
@[expose] def EFG.descendantOfInfoSet (G : EFG) (p I v : ℕ) : Bool :=
  (G.rootNodes v).any fun u => G.isDecisionOf u p I

/-! ### Game Validity and Perfect Recall -/

/-- Rooted-tree topological-order validity: nonempty nodes, strictly increasing child indices,
and unique parent for every non-root node. -/
@[expose] def EFG.TreeValid (G : EFG) : Prop :=
  G.nodes ≠ [] ∧
  (∀ v : Fin G.nodes.length, ∀ c ∈ G.nodes[v].children, v.1 < c ∧ c < G.nodes.length) ∧
  (∀ u : Fin G.nodes.length, 0 < u.1 →
    ((List.range G.nodes.length).map fun v =>
      match G.nodes[v]? with
      | some ns => ns.children.count u.1
      | none => 0).sum = 1)

/-- Perfect recall: all decision nodes of player `p` in the same information set `I` share the
same player-`p` history. -/
@[expose] def EFG.PerfectRecall (G : EFG) : Prop :=
  ∀ u v : Fin G.nodes.length, ∀ p I e₁ e₂,
    G.nodes[u] = .decision p I e₁ →
    G.nodes[v] = .decision p I e₂ →
    G.playerHistory p u.1 = G.playerHistory p v.1

/-- Complete validity predicate for an extensive-form game `G`. -/
@[expose] def EFG.Valid (G : EFG) : Prop :=
  G.TreeValid ∧
  (∀ v : Fin G.nodes.length,
    match G.nodes[v] with
    | .leaf ps => ps.length = G.numPlayers
    | .chance edges =>
      edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
    | .decision p _ edges => p < G.numPlayers ∧ edges ≠ []) ∧
  (∀ u v : Fin G.nodes.length, ∀ p I e₁ e₂,
    G.nodes[u] = .decision p I e₁ →
    G.nodes[v] = .decision p I e₂ →
    e₁.length = e₂.length) ∧
  G.PerfectRecall

/-- Whether `G` contains no chance nodes. -/
@[expose] def EFG.NoChance (G : EFG) : Prop :=
  ∀ v : Fin G.nodes.length, ∀ edges, G.nodes[v] ≠ .chance edges

/-- Whether `G` is a two-player game without chance nodes. -/
@[expose] def EFG.IsTwoPlayerNoChance (G : EFG) : Prop :=
  G.numPlayers = 2 ∧ G.NoChance

/-- Validity of a `Threshold` instance: the game is valid and `objWeights` has length `n`. -/
@[expose] def EFGInstance.Valid (inst : EFGInstance) : Prop :=
  inst.game.Valid ∧ inst.objWeights.length = inst.game.numPlayers

/-- Decidable check for `EFG.Valid`. -/
def EFG.validBool (G : EFG) : Bool :=
  let n := G.nodes.length
  !G.nodes.isEmpty &&
  (List.range n).all (fun v =>
    match G.nodes[v]? with
    | none => false
    | some ns => ns.children.all fun c => decide (v < c ∧ c < n)) &&
  (List.range n).all (fun u =>
    if u = 0 then true
    else decide (((List.range n).map fun v =>
      match G.nodes[v]? with
      | some ns => ns.children.count u
      | none => 0).sum = 1)) &&
  (List.range n).all (fun v =>
    match G.nodes[v]? with
    | none => false
    | some (.leaf ps) => decide (ps.length = G.numPlayers)
    | some (.chance edges) =>
      !edges.isEmpty && edges.all (fun e => decide (0 ≤ e.1)) &&
      decide ((edges.map Prod.fst).sum = 1)
    | some (.decision p _ edges) => decide (p < G.numPlayers) && !edges.isEmpty) &&
  (List.range n).all (fun u =>
    (List.range n).all fun v =>
      match G.nodes[u]?, G.nodes[v]? with
      | some (.decision p₁ I₁ e₁), some (.decision p₂ I₂ e₂) =>
        if p₁ = p₂ ∧ I₁ = I₂ then
          decide (e₁.length = e₂.length ∧ G.playerHistory p₁ u = G.playerHistory p₁ v)
        else true
      | _, _ => true)

theorem EFG.validBool_eq_true_iff (G : EFG) : G.validBool = true ↔ G.Valid := by
  unfold EFG.validBool EFG.Valid EFG.TreeValid EFG.PerfectRecall
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨hne, hord⟩, hpar⟩, hnode⟩, hinfo⟩
    refine ⟨⟨hne, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro v c hc
      have hv := hord v.1 v.2
      rw [List.getElem?_eq_getElem v.2, List.all_eq_true] at hv
      exact of_decide_eq_true (hv c hc)
    · intro u hu
      have h := hpar u.1 u.2
      simp only [Nat.ne_of_gt hu, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · intro v
      have hv := hnode v.1 v.2
      rw [List.getElem?_eq_getElem v.2] at hv
      cases hnv : G.nodes[v.1] with
      | leaf ps =>
        simp only [hnv, decide_eq_true_eq] at hv
        exact hv
      | chance edges =>
        simp only [hnv, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, decide_eq_true_eq] at hv
        exact ⟨hv.1.1, hv.1.2, hv.2⟩
      | decision p I edges =>
        simp only [hnv, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq] at hv
        exact hv
    · intro u v p I e₁ e₂ hu hv
      have h := hinfo u.1 u.2 v.1 v.2
      have hu' : G.nodes[u.1] = .decision p I e₁ := hu
      have hv' : G.nodes[v.1] = .decision p I e₂ := hv
      rw [List.getElem?_eq_getElem u.2, List.getElem?_eq_getElem v.2, hu', hv'] at h
      simp only [and_self, ↓reduceIte, decide_eq_true_eq] at h
      exact h.1
    · intro u v p I e₁ e₂ hu hv
      have h := hinfo u.1 u.2 v.1 v.2
      have hu' : G.nodes[u.1] = .decision p I e₁ := hu
      have hv' : G.nodes[v.1] = .decision p I e₂ := hv
      rw [List.getElem?_eq_getElem u.2, List.getElem?_eq_getElem v.2, hu', hv'] at h
      simp only [and_self, ↓reduceIte, decide_eq_true_eq] at h
      exact h.2
  · rintro ⟨⟨hne, hord, hpar⟩, hnode, harity, hpr⟩
    refine ⟨⟨⟨⟨hne, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro v hv
      rw [List.getElem?_eq_getElem hv, List.all_eq_true]
      intro c hc
      exact decide_eq_true (hord ⟨v, hv⟩ c hc)
    · intro u hu
      split_ifs with h0
      · rfl
      · exact decide_eq_true (hpar ⟨u, hu⟩ (Nat.pos_of_ne_zero h0))
    · intro v hv
      rw [List.getElem?_eq_getElem hv]
      have h := hnode ⟨v, hv⟩
      change (match G.nodes[v] with
        | .leaf ps => ps.length = G.numPlayers
        | .chance edges =>
          edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
        | .decision p _ edges => p < G.numPlayers ∧ edges ≠ []) at h
      cases hnv : G.nodes[v] with
      | leaf ps =>
        rw [hnv] at h
        exact decide_eq_true h
      | chance edges =>
        rw [hnv] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, decide_eq_true_eq]
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      | decision p I edges =>
        rw [hnv] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          decide_eq_true_eq]
        exact h
    · intro u hu v hv
      rw [List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv]
      cases hnu : G.nodes[u] <;> cases hnv : G.nodes[v] <;> try trivial
      rename_i p₁ I₁ e₁ p₂ I₂ e₂
      dsimp only
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl⟩
        exact decide_eq_true ⟨harity ⟨u, hu⟩ ⟨v, hv⟩ p₁ I₁ e₁ e₂ hnu hnv,
          hpr ⟨u, hu⟩ ⟨v, hv⟩ p₁ I₁ e₁ e₂ hnu hnv⟩
      · rfl

/-! ### Tree Parent Uniqueness and Chance Reach Bounds -/

private theorem count_eq_one_of_treeValid {G : EFG} (hT : G.TreeValid)
    {u c : Fin G.nodes.length} (hc : c.1 ∈ G.nodes[u].children) :
    G.nodes[u].children.count c.1 = 1 ∧
      ∀ v : Fin G.nodes.length, v ≠ u → c.1 ∉ G.nodes[v].children := by
  have hcpos : 0 < c.1 := lt_of_le_of_lt (Nat.zero_le u.1) (hT.2.1 u c.1 hc).1
  have hsum := hT.2.2 c hcpos
  have hmem_u : u.1 ∈ List.range G.nodes.length := List.mem_range.mpr u.2
  have hcnt_pos : 1 ≤ G.nodes[u].children.count c.1 := List.count_pos_iff.mpr hc
  let f : ℕ → ℕ := fun v => match G.nodes[v]? with | some ns => ns.children.count c.1 | none => 0
  have hf_u : f u.1 = G.nodes[u].children.count c.1 := by
    simp [f]
  have hle_sum : ∀ v ∈ List.range G.nodes.length,
      f v ≤ ((List.range G.nodes.length).map f).sum :=
    fun v hv => List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hcnt_eq : G.nodes[u].children.count c.1 = 1 := by
    have hle := hle_sum u.1 hmem_u
    rw [hf_u] at hle
    exact le_antisymm (hle.trans_eq hsum) hcnt_pos
  refine ⟨hcnt_eq, fun v hvu hcv => ?_⟩
  have hv_pos : 1 ≤ f v.1 := by
    simp only [f, List.getElem?_eq_getElem v.2]
    exact List.count_pos_iff.mpr hcv
  have hnd : (List.range G.nodes.length).Nodup := List.nodup_range
  have hpair : f u.1 + f v.1 ≤ ((List.range G.nodes.length).map f).sum := by
    have hsub : ({u.1, v.1} : Finset ℕ) ⊆ (List.range G.nodes.length).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [u.2, v.2]
    have hsum_eq : ((List.range G.nodes.length).map f).sum =
        ∑ x ∈ (List.range G.nodes.length).toFinset, f x :=
      (List.sum_toFinset f hnd).symm
    rw [hsum_eq]
    have hle := Finset.sum_le_sum_of_subset (f := f) hsub
    rw [Finset.sum_pair (fun h => hvu (Fin.ext h.symm))] at hle
    exact hle
  have hsum_f : ((List.range G.nodes.length).map f).sum = 1 := hsum
  omega

private theorem count_eq_filter_range {α : Type*} [DecidableEq α] (l : List α) (c : α) :
    l.count c = ((List.range l.length).filter (fun i => decide (l[i]? = some c))).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Function.comp_def]
    by_cases hxc : x = c
    · simp [hxc, ih]
    · simp [hxc, ih]

private theorem range_split_at {n u : ℕ} (hu : u < n) :
    List.range n = List.range u ++ u :: (List.range (n - u - 1)).map (· + u + 1) := by
  have h1 : n = u + 1 + (n - u - 1) := by omega
  conv_lhs => rw [h1, List.range_add, List.range_succ]
  simp only [List.append_assoc, List.singleton_append]
  congr 1
  congr 1
  apply List.map_congr_left
  intro x _
  omega

theorem EFG.parent?_eq_of_child {G : EFG} (hT : G.TreeValid) {u : Fin G.nodes.length}
    {a : ℕ} (ha : a < G.nodes[u].children.length) :
    G.parent? (G.nodes[u].children[a]) = some (u.1, a) := by
  set c := G.nodes[u].children[a] with hc_def
  have hc_mem : c ∈ G.nodes[u].children := List.getElem_mem ha
  have ⟨huc, hcn⟩ := hT.2.1 u c hc_mem
  have ⟨hcnt, huniq⟩ := count_eq_one_of_treeValid hT (c := ⟨c, hcn⟩) hc_mem
  have hcnt' : G.nodes[u].children.count c = 1 := hcnt
  have hidx : G.nodes[u].children.idxOf c = a := by
    have hidx_lt : G.nodes[u].children.idxOf c < G.nodes[u].children.length :=
      List.idxOf_lt_length_of_mem hc_mem
    have hget : G.nodes[u].children[G.nodes[u].children.idxOf c]'hidx_lt = c :=
      List.getElem_idxOf hidx_lt
    by_contra hne
    have h2 : 2 ≤ G.nodes[u].children.count c := by
      rw [count_eq_filter_range]
      have hsub : ({a, G.nodes[u].children.idxOf c} : Finset ℕ) ⊆
          ((List.range G.nodes[u].children.length).filter
            (fun i => decide (G.nodes[u].children[i]? = some c))).toFinset := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        rcases hi with rfl | rfl
        · exact ⟨ha, by rw [List.getElem?_eq_getElem ha]⟩
        · exact ⟨hidx_lt, by rw [List.getElem?_eq_getElem hidx_lt, hget]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at hle
      exact hle.trans (List.toFinset_card_le _)
    omega
  unfold EFG.parent?
  rw [List.findSome?_eq_some_iff]
  have hmin : u.1 < min c G.nodes.length := lt_min huc u.2
  refine ⟨List.range u.1, u.1, (List.range (min c G.nodes.length - u.1 - 1)).map (· + u.1 + 1),
    range_split_at hmin, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem u.2]
    change (if G.nodes[u].children.idxOf c < G.nodes[u].children.length then
      some (u.1, G.nodes[u].children.idxOf c) else none) = some (u.1, a)
    split_ifs with hlt
    · exact congrArg (fun k => some (u.1, k)) hidx
    · exact False.elim (hlt (by rw [hidx]; exact ha))
  · intro x hx
    have hxlt : x < u.1 := List.mem_range.mp hx
    have hxn : x < G.nodes.length := lt_trans hxlt u.2
    rw [List.getElem?_eq_getElem hxn]
    have hnot : c ∉ G.nodes[x].children :=
      huniq ⟨x, hxn⟩ (fun h => Nat.ne_of_lt hxlt (congrArg Fin.val h))
    have hnot_lt : ¬ (G.nodes[x].children.idxOf c < G.nodes[x].children.length) := fun hlt =>
      hnot (List.idxOf_lt_length_iff.mp hlt)
    simp [hnot_lt]

theorem EFG.chanceReach_nonneg {G : EFG} (hG : G.Valid) (v : ℕ) : 0 ≤ G.chanceReach v := by
  unfold EFG.chanceReach
  apply List.prod_nonneg
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨⟨u, a⟩, _, rfl⟩ := hq
  dsimp only
  cases hu : G.nodes[u]? with
  | none => norm_num
  | some ns =>
    cases ns with
    | leaf _ => norm_num
    | decision _ _ _ => norm_num
    | chance edges =>
      have hult : u < G.nodes.length := by
        by_contra h
        rw [List.getElem?_eq_none (not_lt.mp h)] at hu
        cases hu
      have hnode := hG.2.1 ⟨u, hult⟩
      have hget : G.nodes[u] = .chance edges := by
        rw [List.getElem?_eq_getElem hult] at hu
        exact Option.some.inj hu
      change (match G.nodes[u] with
        | .leaf ps => ps.length = G.numPlayers
        | .chance edges =>
          edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
        | .decision p _ edges => p < G.numPlayers ∧ edges ≠ []) at hnode
      rw [hget] at hnode
      dsimp only
      rw [List.getD_eq_getElem?_getD]
      by_cases ha : a < edges.length
      · rw [List.getElem?_eq_getElem ha]
        exact hnode.2.1 _ (List.getElem_mem ha)
      · rw [List.getElem?_eq_none (not_lt.mp ha)]
        rfl

theorem EFG.chanceReach_le_one {G : EFG} (hG : G.Valid) (v : ℕ) : G.chanceReach v ≤ 1 := by
  unfold EFG.chanceReach
  have haux : ∀ l : List ℚ, (∀ q ∈ l, 0 ≤ q ∧ q ≤ 1) → l.prod ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.prod_cons]
      have hx := hl x (List.mem_cons_self ..)
      have hxs := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      have hxs0 : 0 ≤ xs.prod := List.prod_nonneg (fun q hq => (hl q (List.mem_cons_of_mem _ hq)).1)
      nlinarith
  apply haux
  intro q hq
  rw [List.mem_map] at hq
  obtain ⟨⟨u, a⟩, _, rfl⟩ := hq
  dsimp only
  cases hu : G.nodes[u]? with
  | none => exact ⟨by norm_num, le_rfl⟩
  | some ns =>
    cases ns with
    | leaf _ => exact ⟨by norm_num, le_rfl⟩
    | decision _ _ _ => exact ⟨by norm_num, le_rfl⟩
    | chance edges =>
      have hult : u < G.nodes.length := by
        by_contra h
        rw [List.getElem?_eq_none (not_lt.mp h)] at hu
        cases hu
      have hnode := hG.2.1 ⟨u, hult⟩
      have hget : G.nodes[u] = .chance edges := by
        rw [List.getElem?_eq_getElem hult] at hu
        exact Option.some.inj hu
      change (match G.nodes[u] with
        | .leaf ps => ps.length = G.numPlayers
        | .chance edges =>
          edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
        | .decision p _ edges => p < G.numPlayers ∧ edges ≠ []) at hnode
      rw [hget] at hnode
      dsimp only
      rw [List.getD_eq_getElem?_getD]
      by_cases ha : a < edges.length
      · rw [List.getElem?_eq_getElem ha]
        refine ⟨hnode.2.1 _ (List.getElem_mem ha), ?_⟩
        rw [← hnode.2.2]
        have hmem : edges[a].1 ∈ edges.map Prod.fst :=
          List.mem_map.mpr ⟨edges[a], List.getElem_mem ha, rfl⟩
        have hle : ∀ (l : List ℚ) (x : ℚ), (∀ y ∈ l, 0 ≤ y) → x ∈ l → x ≤ l.sum := by
          intro l x hl hx
          induction l with
          | nil => cases hx
          | cons y ys ih =>
            simp only [List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | hx'
            · have : 0 ≤ ys.sum := List.sum_nonneg (fun z hz => hl z (List.mem_cons_of_mem _ hz))
              linarith
            · have hy := hl y (List.mem_cons_self ..)
              have := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hx'
              linarith
        exact hle _ _ (fun y hy => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
          exact hnode.2.1 e he) hmem
      · rw [List.getElem?_eq_none (not_lt.mp ha)]
        exact ⟨le_rfl, by norm_num⟩

/-! ### Information Sets, Strategies, Partial Strategies, and Correlated Plans -/

/-- List of distinct information-set identifiers belonging to player `p` in `G`. -/
def EFG.infoSetsList (G : EFG) (p : ℕ) : List ℕ :=
  (G.nodes.filterMap fun ns =>
    match ns with
    | .decision p' I _ => if p' = p then some I else none
    | _ => none).dedup

/-- The finite type of information sets of player `i` in `G`. -/
abbrev EFG.InfoSet (G : EFG) (i : Fin G.numPlayers) : Type :=
  {I : ℕ // I ∈ G.infoSetsList i.1}

/-- Number of available actions at information set `I` of player `p` (from the first node in
`I`, which equals the arity at every node in `I` when `G.Valid`). -/
def EFG.arity (G : EFG) (p I : ℕ) : ℕ :=
  match G.nodes.find? (fun ns =>
    match ns with
    | .decision p' I' _ => decide (p' = p ∧ I' = I)
    | _ => false) with
  | some (.decision _ _ edges) => edges.length
  | _ => 0

theorem EFG.arity_eq_of_decision {G : EFG} (hG : G.Valid) {v : Fin G.nodes.length}
    {p I : ℕ} {edges : List ℕ} (hv : G.nodes[v] = .decision p I edges) :
    G.arity p I = edges.length := by
  unfold EFG.arity
  have hex : ∃ ns ∈ G.nodes,
      (match ns with | .decision p' I' _ => decide (p' = p ∧ I' = I) | _ => false) = true :=
    ⟨.decision p I edges, hv ▸ List.getElem_mem v.2, by simp⟩
  cases hfind : G.nodes.find? (fun ns =>
      match ns with | .decision p' I' _ => decide (p' = p ∧ I' = I) | _ => false) with
  | none =>
    rw [List.find?_eq_none] at hfind
    obtain ⟨ns, hns, htrue⟩ := hex
    exact absurd htrue (hfind ns hns)
  | some ns =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    cases ns with
    | leaf _ => simp at hpred
    | chance _ => simp at hpred
    | decision p' I' edges' =>
      simp only [decide_eq_true_eq] at hpred
      rcases hpred with ⟨rfl, rfl⟩
      obtain ⟨u, hu, hnu⟩ := List.getElem_of_mem hmem
      exact hG.2.2.1 ⟨u, hu⟩ v p' I' edges' edges hnu hv

theorem EFG.mem_infoSetsList_iff (G : EFG) (p I : ℕ) :
    I ∈ G.infoSetsList p ↔ ∃ v : Fin G.nodes.length, ∃ edges, G.nodes[v] = .decision p I edges := by
  unfold EFG.infoSetsList
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨ns, hns, hmatch⟩
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hns
    cases hnv : G.nodes[v] with
    | leaf _ => simp [hnv] at hmatch
    | chance _ => simp [hnv] at hmatch
    | decision p' I' edges =>
      simp only [hnv] at hmatch
      split_ifs at hmatch with hp
      subst hp
      cases hmatch
      exact ⟨⟨v, hv⟩, edges, hnv⟩
  · rintro ⟨v, edges, hv⟩
    exact ⟨.decision p I edges, hv ▸ List.getElem_mem v.2, by simp⟩

theorem EFG.arity_pos {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    0 < G.arity i.1 I.1 := by
  obtain ⟨v, edges, hv⟩ := (G.mem_infoSetsList_iff i.1 I.1).mp I.2
  rw [G.arity_eq_of_decision hG hv]
  have hnode := hG.2.1 v
  rw [hv] at hnode
  exact List.length_pos_of_ne_nil hnode.2

/-- The finite type of actions available at information set `I` of player `i`. -/
abbrev EFG.Actions (G : EFG) (i : Fin G.numPlayers) (I : G.InfoSet i) : Type :=
  Fin (G.arity i.1 I.1)

/-- A pure strategy of player `i`: assigns an available action to each information set of `i`. -/
abbrev EFG.PureStrategy (G : EFG) (i : Fin G.numPlayers) : Type :=
  ∀ I : G.InfoSet i, G.Actions i I

/-- A pure strategy profile assigning a pure strategy to every player. -/
abbrev EFG.PureProfile (G : EFG) : Type :=
  ∀ i : Fin G.numPlayers, G.PureStrategy i

/-- A partial pure strategy of player `i`, assigning an optional action to each information set
of `i`. `none` means the information set is outside the domain of the partial strategy. -/
abbrev EFG.PartialStrategy (G : EFG) (i : Fin G.numPlayers) : Type :=
  ∀ I : G.InfoSet i, Option (G.Actions i I)

/-- Override a pure strategy `σ_i` of player `i` with a partial strategy `β`. -/
@[expose] def EFG.overrideStrategy {G : EFG} {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (β : G.PartialStrategy i) : G.PureStrategy i :=
  fun I => match β I with | some a => a | none => σi I

/-- Override player `i`'s component of a pure profile `σ` with a partial strategy `β`. -/
@[expose] def EFG.overrideProfile {G : EFG} {i : Fin G.numPlayers}
    (σ : G.PureProfile) (β : G.PartialStrategy i) : G.PureProfile :=
  Function.update σ i (G.overrideStrategy (σ i) β)

/-- Override player `i`'s component of a pure profile `σ` with a full pure strategy `β`. -/
@[expose] def EFG.updateProfile {G : EFG} {i : Fin G.numPlayers}
    (σ : G.PureProfile) (β : G.PureStrategy i) : G.PureProfile :=
  Function.update σ i β

/-- Single-information-set deviation `{I ↦ a'}` used in AFCE and AFCCE. -/
@[expose] def EFG.singleDev {G : EFG} {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a' : G.Actions i I) : G.PartialStrategy i :=
  fun J => if h : J = I then some (h ▸ a') else none

/-- Precedence relation `I ⪯ J` on information sets of player `i`: some node in `I` is an
ancestor of some node in `J`. -/
@[expose] def EFG.infoSetLe (G : EFG) (i : Fin G.numPlayers) (I J : G.InfoSet i) : Prop :=
  ∃ u v : Fin G.nodes.length,
    G.isDecisionOf u.1 i.1 I.1 = true ∧
    G.isDecisionOf v.1 i.1 J.1 = true ∧
    G.isAncestor u.1 v.1 = true

/-- Partial strategies of player `i` whose domain is `{J ∈ I_i | I ⪯ J}` (`Σ_i^{I ⪯}`). -/
@[expose] def EFG.IsSubgameDev (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (β : G.PartialStrategy i) : Prop :=
  ∀ J : G.InfoSet i, (β J).isSome ↔ G.infoSetLe i I J

/-- Whether pure strategy `σi` of player `i` is consistent with a player-`i` history `h`. -/
@[expose] def EFG.matchesHistory (G : EFG) {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (h : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ h, ∀ (hI : p.1 ∈ G.infoSetsList i.1), (σi ⟨p.1, hI⟩).1 = p.2

/-- Whether pure strategy `σi` of player `i` is consistent with the path to node `v`. -/
@[expose] def EFG.matchesNodePlayer (G : EFG) {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (v : ℕ) : Prop :=
  G.matchesHistory σi (G.playerHistory i.1 v)

/-- Whether pure strategy profile `σ` is consistent with the path to node `v`. -/
@[expose] def EFG.matchesNode (G : EFG) (σ : G.PureProfile) (v : ℕ) : Prop :=
  ∀ i : Fin G.numPlayers, G.matchesNodePlayer (σ i) v

/-- Indicator `1_σ[v] ∈ {0, 1}` for whether profile `σ` is consistent with node `v`. -/
noncomputable def EFG.indNode (G : EFG) (σ : G.PureProfile) (v : ℕ) : ℝ := by
  classical exact if G.matchesNode σ v then 1 else 0

theorem EFG.indNode_eq_ite (G : EFG) (σ : G.PureProfile) (v : ℕ)
    [Decidable (G.matchesNode σ v)] :
    G.indNode σ v = if G.matchesNode σ v then 1 else 0 := by
  unfold EFG.indNode
  split_ifs <;> simp_all

theorem EFG.indNode_of_matches {G : EFG} {σ : G.PureProfile} {v : ℕ}
    (h : G.matchesNode σ v) : G.indNode σ v = 1 := by
  classical rw [G.indNode_eq_ite]; simp [h]

theorem EFG.indNode_of_not_matches {G : EFG} {σ : G.PureProfile} {v : ℕ}
    (h : ¬ G.matchesNode σ v) : G.indNode σ v = 0 := by
  classical rw [G.indNode_eq_ite]; simp [h]

theorem EFG.indNode_congr {G : EFG} {σ₁ σ₂ : G.PureProfile} {v₁ v₂ : ℕ}
    (h : G.matchesNode σ₁ v₁ ↔ G.matchesNode σ₂ v₂) :
    G.indNode σ₁ v₁ = G.indNode σ₂ v₂ := by
  classical rw [G.indNode_eq_ite, G.indNode_eq_ite]; simp [h]

/-- Indicator `1_σ[I → a] ∈ {0, 1}` for whether `σ i I = a`. -/
@[expose] def EFG.indAction (G : EFG) (σ : G.PureProfile)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) : ℝ :=
  if σ i I = a then 1 else 0

/-- Indicator `1_I[v] ∈ {0, 1}` for whether node `v` is a descendant of some node in `I`. -/
@[expose] def EFG.indInfoSet (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (v : ℕ) : ℝ :=
  if G.descendantOfInfoSet i.1 I.1 v then 1 else 0

/-- The Dirac correlated plan `δ_σ` placing probability `1` on pure profile `σ`. -/
noncomputable def EFG.purePlan {G : EFG} (σ : G.PureProfile) : G.PureProfile → ℝ := by
  classical exact Pi.single σ (1 : ℝ)

theorem EFG.purePlan_apply {G : EFG} (σ τ : G.PureProfile) [Decidable (τ = σ)] :
    G.purePlan σ τ = if τ = σ then 1 else 0 := by
  unfold EFG.purePlan
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

/-- The product correlated plan induced by independent mixed strategies `s_i` for each player. -/
@[expose] def EFG.productPlan {G : EFG}
    (s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ) : G.PureProfile → ℝ :=
  fun σ => ∏ i : Fin G.numPlayers, s i (σ i)

theorem EFG.isMixedStrategy_purePlan {G : EFG} (σ : G.PureProfile) :
    IsMixedStrategy (G.purePlan σ) := by
  classical
  simpa [EFG.purePlan] using isMixedStrategy_single σ

theorem EFG.isMixedStrategy_productPlan {G : EFG}
    {s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ}
    (hs : ∀ i, IsMixedStrategy (s i)) :
    IsMixedStrategy (G.productPlan s) := by
  refine isMixedStrategy_iff.mpr ⟨fun σ => prod_nonneg fun i _ => (hs i).nonneg (σ i), ?_⟩
  simp only [EFG.productPlan]
  rw [← Fintype.prod_sum (fun i τ => s i τ)]
  exact prod_eq_one fun i _ => (hs i).sum_eq_one

/-! ### Expected Payoffs and Objective Function -/

/-- The finite set of leaf node indices of `G`. -/
@[expose] def EFG.leaves (G : EFG) : Finset (Fin G.nodes.length) :=
  univ.filter fun v => G.isLeaf v.1

/-- Expected payoff of player `i` under correlated plan `μ`:
`E_μ(U_i) = ∑_σ ∑_{v ∈ L} μ(σ) P_C(v) u_i(v) 1_σ[v]`. -/
@[expose] noncomputable def EFG.expPayoff (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) : ℝ :=
  ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1

/-- Expected payoff of player `i` under correlated plan `μ` when deviating to pure strategy `β`:
`E_μ(U_i | → β) = ∑_σ ∑_{v ∈ L} μ(σ) P_C(v) u_i(v) 1_{σ[β]}[v]`. -/
@[expose] noncomputable def EFG.expPayoffDev (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (β : G.PureStrategy i) : ℝ :=
  ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      G.indNode (G.updateProfile σ β) v.1

/-- Expected value of the linear objective `ω` of `inst` under correlated plan `μ`. -/
@[expose] noncomputable def EFGInstance.objValue (inst : EFGInstance)
    (μ : inst.game.PureProfile → ℝ) : ℝ :=
  ∑ i : Fin inst.game.numPlayers,
    (inst.objWeights.getD i.1 0 : ℝ) * inst.game.expPayoff μ i

/-! ### The Seven Equilibrium Notions (Section `sec:equilibria`) -/

/-- **Nash equilibrium**: independent mixed strategies `s_i` for each player such that no player
can strictly profit by deviating to any pure strategy `β`. -/
@[expose] def EFG.IsNashEquilibrium (G : EFG)
    (s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (s i)) ∧
  ∀ (i : Fin G.numPlayers) (β : G.PureStrategy i),
    G.expPayoff (G.productPlan s) i ≥ G.expPayoffDev (G.productPlan s) i β

/-- A correlated plan `μ` is a **Nash equilibrium plan** if it is the product plan of a Nash
equilibrium. -/
@[expose] def EFG.IsNashPlan (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  ∃ s, G.IsNashEquilibrium s ∧ μ = G.productPlan s

/-- Marginal probability under `μ` that player `i` is recommended pure strategy `α`. -/
noncomputable def EFG.nfceDenom (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α : G.PureStrategy i) : ℝ := by
  classical exact ∑ σ : G.PureProfile, if σ i = α then μ σ else 0

theorem EFG.nfceDenom_def (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α : G.PureStrategy i) [∀ σ : G.PureProfile, Decidable (σ i = α)] :
    G.nfceDenom μ i α = ∑ σ : G.PureProfile, if σ i = α then μ σ else 0 := by
  unfold EFG.nfceDenom
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp_all

/-- Expected payoff of player `i` conditional on being recommended `α` and following it. -/
noncomputable def EFG.expNFCE (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α : G.PureStrategy i) : ℝ := by
  classical
  exact (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      G.indNode σ v.1) / G.nfceDenom μ i α

theorem EFG.expNFCE_def (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α : G.PureStrategy i) [∀ σ : G.PureProfile, Decidable (σ i = α)] :
    G.expNFCE μ i α = (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
        G.indNode σ v.1) / G.nfceDenom μ i α := by
  unfold EFG.expNFCE
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

/-- Expected payoff of player `i` conditional on being recommended `α` and deviating to `β`. -/
noncomputable def EFG.expNFCEDev (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α β : G.PureStrategy i) : ℝ := by
  classical
  exact (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      G.indNode (G.updateProfile σ β) v.1) / G.nfceDenom μ i α

theorem EFG.expNFCEDev_def (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (α β : G.PureStrategy i) [∀ σ : G.PureProfile, Decidable (σ i = α)] :
    G.expNFCEDev μ i α β = (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
        G.indNode (G.updateProfile σ β) v.1) / G.nfceDenom μ i α := by
  unfold EFG.expNFCEDev
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

/-- **Normal-Form Correlated Equilibrium (NFCE)** (`eq:NFCE`). -/
@[expose] def EFG.IsNFCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (α β : G.PureStrategy i),
    G.expNFCE μ i α ≥ G.expNFCEDev μ i α β

/-- **Normal-Form Coarse Correlated Equilibrium (NFCCE)** (`eq:NFCCE`). -/
@[expose] def EFG.IsNFCCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (β : G.PureStrategy i),
    G.expPayoff μ i ≥ G.expPayoffDev μ i β

/-- The set of decision nodes in information set `I` of player `i`. -/
@[expose] def EFG.infoSetNodes (G : EFG) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    Finset (Fin G.nodes.length) :=
  univ.filter fun v => G.isDecisionOf v.1 i.1 I.1

/-- Probability under `μ` that play reaches information set `I` of player `i`. -/
@[expose] noncomputable def EFG.efcceDenom (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) : ℝ :=
  ∑ σ : G.PureProfile, ∑ v ∈ G.infoSetNodes I,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1

/-- Probability under `μ` that play reaches `I` and player `i` is recommended action `a`. -/
@[expose] noncomputable def EFG.efceDenom (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) : ℝ :=
  ∑ σ : G.PureProfile, ∑ v ∈ G.infoSetNodes I,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a

/-- Expected payoff of player `i` conditional on reaching `I` and following recommendations. -/
@[expose] noncomputable def EFG.expEFCCE (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) : ℝ :=
  (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
      (G.payoff v.1 i.1 : ℝ)) / G.efcceDenom μ I

/-- Expected payoff of player `i` conditional on reaching `I` and deviating via partial strategy
`β`. -/
@[expose] noncomputable def EFG.expEFCCEDev (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (β : G.PartialStrategy i) : ℝ :=
  (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1 *
      (G.payoff v.1 i.1 : ℝ)) / G.efcceDenom μ I

/-- Expected payoff of player `i` conditional on reaching `I`, being recommended `a`, and
following recommendations. -/
@[expose] noncomputable def EFG.expEFCE (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) : ℝ :=
  (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a * G.indInfoSet I v.1 *
      (G.payoff v.1 i.1 : ℝ)) / G.efceDenom μ I a

/-- Expected payoff of player `i` conditional on reaching `I`, being recommended `a`, and
deviating via partial strategy `β`. -/
@[expose] noncomputable def EFG.expEFCEDev (G : EFG) (μ : G.PureProfile → ℝ)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I)
    (β : G.PartialStrategy i) : ℝ :=
  (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 * G.indAction σ I a *
      G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) / G.efceDenom μ I a

/-- **Extensive-Form Correlated Equilibrium (EFCE)** (`eq:EFCE`). -/
@[expose] def EFG.IsEFCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I)
    (β : G.PartialStrategy i), G.IsSubgameDev I β →
      G.expEFCE μ I a ≥ G.expEFCEDev μ I a β

/-- **Extensive-Form Coarse Correlated Equilibrium (EFCCE)** (`eq:EFCCE`). -/
@[expose] def EFG.IsEFCCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (β : G.PartialStrategy i),
    G.IsSubgameDev I β → G.expEFCCE μ I ≥ G.expEFCCEDev μ I β

/-- **Agent-Form Correlated Equilibrium (AFCE)** (`eq:AFCE`). -/
@[expose] def EFG.IsAFCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a a' : G.Actions i I),
    G.expEFCE μ I a ≥ G.expEFCEDev μ I a (G.singleDev I a')

/-- **Agent-Form Coarse Correlated Equilibrium (AFCCE)** (`eq:AFCCE`). -/
@[expose] def EFG.IsAFCCE (G : EFG) (μ : G.PureProfile → ℝ) : Prop :=
  IsMixedStrategy μ ∧
  ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a' : G.Actions i I),
    G.expEFCCE μ I ≥ G.expEFCCEDev μ I (G.singleDev I a')

/-! ### Decision Problems (`Threshold` and `PureAny`) -/

/-- `Threshold` problem for NFCE. -/
@[expose] def NFCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsNFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for NFCCE. -/
@[expose] def NFCCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsNFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for EFCE. -/
@[expose] def EFCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsEFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for EFCCE. -/
@[expose] def EFCCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsEFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for AFCE. -/
@[expose] def AFCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsAFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for AFCCE. -/
@[expose] def AFCCEThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ μ, inst.game.IsAFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for Nash equilibria. -/
@[expose] def NashThreshold : Set EFGInstance :=
  {inst | inst.Valid ∧ ∃ s, inst.game.IsNashEquilibrium s ∧
    (inst.threshold : ℝ) ≤ inst.objValue (inst.game.productPlan s)}

/-- `Threshold` problem for AFCE restricted to two-player games without chance nodes. -/
@[expose] def AFCEThresholdTwoPlayerNoChance : Set EFGInstance :=
  {inst | inst.Valid ∧ inst.game.IsTwoPlayerNoChance ∧
    ∃ μ, inst.game.IsAFCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Threshold` problem for AFCCE restricted to two-player games without chance nodes. -/
@[expose] def AFCCEThresholdTwoPlayerNoChance : Set EFGInstance :=
  {inst | inst.Valid ∧ inst.game.IsTwoPlayerNoChance ∧
    ∃ μ, inst.game.IsAFCCE μ ∧ (inst.threshold : ℝ) ≤ inst.objValue μ}

/-- `Any` problem for pure AFCE restricted to two-player games without chance nodes. -/
@[expose] def PureAFCEAnyTwoPlayerNoChance : Set EFG :=
  {G | G.Valid ∧ G.IsTwoPlayerNoChance ∧ ∃ σ : G.PureProfile, G.IsAFCE (G.purePlan σ)}

/-- `Any` problem for pure AFCCE restricted to two-player games without chance nodes. -/
@[expose] def PureAFCCEAnyTwoPlayerNoChance : Set EFG :=
  {G | G.Valid ∧ G.IsTwoPlayerNoChance ∧ ∃ σ : G.PureProfile, G.IsAFCCE (G.purePlan σ)}

/-! ### Semantic Characterization Lemmas -/

/-- Children of a leaf node are empty. -/
theorem NodeSpec.children_leaf (ps : List ℚ) : (NodeSpec.leaf ps).children = [] := rfl

/-- Children of a chance node are the target indices of its edges. -/
theorem NodeSpec.children_chance (edges : List (ℚ × ℕ)) :
    (NodeSpec.chance edges).children = edges.map Prod.snd := rfl

/-- Children of a decision node are its action targets. -/
theorem NodeSpec.children_decision (p I : ℕ) (edges : List ℕ) :
    (NodeSpec.decision p I edges).children = edges := rfl

/-- Characterization of `EFG.isLeaf`. -/
theorem EFG.isLeaf_eq (G : EFG) (v : ℕ) :
    G.isLeaf v = match G.nodes[v]? with | some (.leaf _) => true | _ => false := rfl

/-- Characterization of `EFG.isDecisionOf`. -/
theorem EFG.isDecisionOf_eq (G : EFG) (v p I : ℕ) :
    G.isDecisionOf v p I =
      match G.nodes[v]? with
      | some (.decision p' I' _) => decide (p' = p ∧ I' = I)
      | _ => false := rfl

/-- Characterization of `EFG.payoff`. -/
theorem EFG.payoff_eq (G : EFG) (v p : ℕ) :
    G.payoff v p = match G.nodes[v]? with | some (.leaf ps) => ps.getD p 0 | _ => 0 := rfl

/-- Characterization of `EFG.rootNodes`. -/
theorem EFG.rootNodes_eq (G : EFG) (v : ℕ) :
    G.rootNodes v = (G.rootPath v).map Prod.fst ++ [v] := rfl

/-- Characterization of `EFG.isAncestor`. -/
theorem EFG.isAncestor_eq (G : EFG) (u v : ℕ) :
    G.isAncestor u v = decide (u ∈ G.rootNodes v) := rfl

/-- Characterization of `EFG.playerHistory`. -/
theorem EFG.playerHistory_eq (G : EFG) (p v : ℕ) :
    G.playerHistory p v =
      (G.rootPath v).filterMap fun (u, a) =>
        match G.nodes[u]? with
        | some (.decision p' I _) => if p' = p then some (I, a) else none
        | _ => none := rfl

/-- Characterization of `EFG.chanceReach`. -/
theorem EFG.chanceReach_eq (G : EFG) (v : ℕ) :
    G.chanceReach v =
      ((G.rootPath v).map fun (u, a) =>
        match G.nodes[u]? with
        | some (.chance edges) => (edges.getD a (0, 0)).1
        | _ => 1).prod := rfl

/-- Characterization of `EFG.descendantOfInfoSet`. -/
theorem EFG.descendantOfInfoSet_eq (G : EFG) (p I v : ℕ) :
    G.descendantOfInfoSet p I v = (G.rootNodes v).any fun u => G.isDecisionOf u p I := rfl

/-- Characterization of `EFG.TreeValid`. -/
theorem EFG.treeValid_iff (G : EFG) :
    G.TreeValid ↔
      G.nodes ≠ [] ∧
      (∀ v : Fin G.nodes.length, ∀ c ∈ G.nodes[v].children, v.1 < c ∧ c < G.nodes.length) ∧
      (∀ u : Fin G.nodes.length, 0 < u.1 →
        ((List.range G.nodes.length).map fun v =>
          match G.nodes[v]? with
          | some ns => ns.children.count u.1
          | none => 0).sum = 1) := Iff.rfl

/-- Characterization of `EFG.PerfectRecall`. -/
theorem EFG.perfectRecall_iff (G : EFG) :
    G.PerfectRecall ↔
      ∀ u v : Fin G.nodes.length, ∀ p I e₁ e₂,
        G.nodes[u] = .decision p I e₁ →
        G.nodes[v] = .decision p I e₂ →
        G.playerHistory p u.1 = G.playerHistory p v.1 := Iff.rfl

/-- Characterization of `EFG.Valid`. -/
theorem EFG.valid_iff (G : EFG) :
    G.Valid ↔
      G.TreeValid ∧
      (∀ v : Fin G.nodes.length,
        match G.nodes[v] with
        | .leaf ps => ps.length = G.numPlayers
        | .chance edges =>
          edges ≠ [] ∧ (∀ e ∈ edges, 0 ≤ e.1) ∧ (edges.map Prod.fst).sum = 1
        | .decision p _ edges => p < G.numPlayers ∧ edges ≠ []) ∧
      (∀ u v : Fin G.nodes.length, ∀ p I e₁ e₂,
        G.nodes[u] = .decision p I e₁ →
        G.nodes[v] = .decision p I e₂ →
        e₁.length = e₂.length) ∧
      G.PerfectRecall := Iff.rfl

/-- Characterization of `EFG.NoChance`. -/
theorem EFG.noChance_iff (G : EFG) :
    G.NoChance ↔ ∀ v : Fin G.nodes.length, ∀ edges, G.nodes[v] ≠ .chance edges := Iff.rfl

/-- Characterization of `EFG.IsTwoPlayerNoChance`. -/
theorem EFG.isTwoPlayerNoChance_iff (G : EFG) :
    G.IsTwoPlayerNoChance ↔ G.numPlayers = 2 ∧ G.NoChance := Iff.rfl

/-- Characterization of `EFGInstance.Valid`. -/
theorem EFGInstance.valid_iff (inst : EFGInstance) :
    inst.Valid ↔ inst.game.Valid ∧ inst.objWeights.length = inst.game.numPlayers := Iff.rfl

/-- Characterization of `EFG.overrideStrategy`. -/
theorem EFG.overrideStrategy_eq {G : EFG} {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (β : G.PartialStrategy i) :
    G.overrideStrategy σi β = fun I => match β I with | some a => a | none => σi I := rfl

/-- Characterization of `EFG.overrideProfile`. -/
theorem EFG.overrideProfile_eq {G : EFG} {i : Fin G.numPlayers}
    (σ : G.PureProfile) (β : G.PartialStrategy i) :
    G.overrideProfile σ β = Function.update σ i (G.overrideStrategy (σ i) β) := rfl

/-- Characterization of `EFG.updateProfile`. -/
theorem EFG.updateProfile_eq {G : EFG} {i : Fin G.numPlayers}
    (σ : G.PureProfile) (β : G.PureStrategy i) :
    G.updateProfile σ β = Function.update σ i β := rfl

/-- Characterization of `EFG.singleDev`. -/
theorem EFG.singleDev_eq {G : EFG} {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a' : G.Actions i I) :
    G.singleDev I a' = fun J => if h : J = I then some (h ▸ a') else none := rfl

/-- Characterization of `EFG.infoSetLe`. -/
theorem EFG.infoSetLe_iff (G : EFG) (i : Fin G.numPlayers) (I J : G.InfoSet i) :
    G.infoSetLe i I J ↔
      ∃ u v : Fin G.nodes.length,
        G.isDecisionOf u.1 i.1 I.1 = true ∧
        G.isDecisionOf v.1 i.1 J.1 = true ∧
        G.isAncestor u.1 v.1 = true := Iff.rfl

/-- Characterization of `EFG.matchesHistory`. -/
theorem EFG.matchesHistory_iff (G : EFG) {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (h : List (ℕ × ℕ)) :
    G.matchesHistory σi h ↔
      ∀ p ∈ h, ∀ (hI : p.1 ∈ G.infoSetsList i.1), (σi ⟨p.1, hI⟩).1 = p.2 := Iff.rfl

/-- Characterization of `EFG.matchesNodePlayer`. -/
theorem EFG.matchesNodePlayer_iff (G : EFG) {i : Fin G.numPlayers}
    (σi : G.PureStrategy i) (v : ℕ) :
    G.matchesNodePlayer σi v ↔ G.matchesHistory σi (G.playerHistory i.1 v) := Iff.rfl

/-- Characterization of `EFG.matchesNode`. -/
theorem EFG.matchesNode_iff (G : EFG) (σ : G.PureProfile) (v : ℕ) :
    G.matchesNode σ v ↔ ∀ i : Fin G.numPlayers, G.matchesNodePlayer (σ i) v := Iff.rfl

/-- Characterization of `EFG.indAction`. -/
theorem EFG.indAction_eq (G : EFG) (σ : G.PureProfile)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) :
    G.indAction σ I a = if σ i I = a then 1 else 0 := rfl

/-- Characterization of `EFG.indInfoSet`. -/
theorem EFG.indInfoSet_eq (G : EFG) {i : Fin G.numPlayers} (I : G.InfoSet i) (v : ℕ) :
    G.indInfoSet I v = if G.descendantOfInfoSet i.1 I.1 v then 1 else 0 := rfl

/-- Characterization of `EFG.productPlan`. -/
theorem EFG.productPlan_eq {G : EFG}
    (s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ) :
    G.productPlan s = fun σ => ∏ i : Fin G.numPlayers, s i (σ i) := rfl

/-- Characterization of `EFG.leaves`. -/
theorem EFG.leaves_eq (G : EFG) :
    G.leaves = univ.filter fun v => G.isLeaf v.1 := rfl

/-- Characterization of `EFG.infoSetNodes`. -/
theorem EFG.infoSetNodes_eq (G : EFG) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    G.infoSetNodes I = univ.filter fun v => G.isDecisionOf v.1 i.1 I.1 := rfl

/-- Characterization of `EFG.expPayoff`. -/
theorem EFG.expPayoff_eq (G : EFG) (μ : G.PureProfile → ℝ) (i : Fin G.numPlayers) :
    G.expPayoff μ i =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1 := rfl

/-- Characterization of `EFG.expPayoffDev`. -/
theorem EFG.expPayoffDev_eq (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (β : G.PureStrategy i) :
    G.expPayoffDev μ i β =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          G.indNode (G.updateProfile σ β) v.1 := rfl

/-- Characterization of `EFGInstance.objValue`. -/
theorem EFGInstance.objValue_eq (inst : EFGInstance) (μ : inst.game.PureProfile → ℝ) :
    inst.objValue μ =
      ∑ i : Fin inst.game.numPlayers,
        (inst.objWeights.getD i.1 0 : ℝ) * inst.game.expPayoff μ i := rfl

/-- Characterization of membership in `NashThreshold`. -/
theorem mem_NashThreshold_iff (inst : EFGInstance) :
    inst ∈ NashThreshold ↔
      inst.Valid ∧ ∃ s, inst.game.IsNashEquilibrium s ∧
        (inst.threshold : ℝ) ≤ inst.objValue (inst.game.productPlan s) := Iff.rfl

end Papers.arxiv_2507_11509
