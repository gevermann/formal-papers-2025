module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Bringolf, Anne-Laure Ehresmann,
   Hovhannes A. Harutyunyan, "A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle
   Graphs", arXiv:2509.26426, https://arxiv.org/abs/2509.26426. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2509_26426.Broadcast

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# `k`-Cycle (Flower) Graphs

Formalizes the family of `k`-cycle graphs (also called flower graphs) obtained by merging
`k ≥ 1` simple cycles `C_1, …, C_k` at a single central vertex `v_c`, indexed in non-increasing
order of their non-central vertex counts `l_1 ≥ l_2 ≥ … ≥ l_k ≥ 2` (`Section 2`,
`arXiv:2509.26426`).

## Main definitions

* `Papers.arxiv_2509_26426.KCycleGraph`: parameters `(k, l)` of a `k`-cycle graph.
* `Papers.arxiv_2509_26426.KCycleVertex`: vertex set `{v_c} ⊔ ⨆ i, Fin (l i)`.
* `Papers.arxiv_2509_26426.KCycleGraph.toSimpleGraph`: underlying undirected `SimpleGraph`.
* `Papers.arxiv_2509_26426.KCycleGraph.cycleEmbedding`: induced embedding of Mathlib's
  `SimpleGraph.cycleGraph (K.cycleLen i + 1)` as the `i`-th cycle.
* `Papers.arxiv_2509_26426.KCycleGraph.flipCycleIso`: automorphism reversing cycle `C_m`.

## Main results

* `Papers.arxiv_2509_26426.KCycleGraph.card_vertex`: `|V(G)| = 1 + ∑ i, l_i`.
* `Papers.arxiv_2509_26426.KCycleGraph.numCycles_lt_card`: `k < |V(G)|`.
* `Papers.arxiv_2509_26426.KCycleGraph.connected`: every `k`-cycle graph is connected.
* `Papers.arxiv_2509_26426.KCycleGraph.dist_cycle_center`: exact shortest-path distance
  `dist(cycle i p, center) = min (p + 1) (l_i - p)`.
* `Papers.arxiv_2509_26426.KCycleGraph.exists_scheme_from_center_of_schedule`: constructive
  broadcast scheme from `center` given disjoint `1`- or `2`-call schedules meeting cycle lengths.
-/

public section

namespace Papers.arxiv_2509_26426

/-- Parameters defining a `k`-cycle (flower) graph `G_k = (C_1, …, C_k)` (`Section 2`,
`arXiv:2509.26426`): `k = numCycles ≥ 1` cycles meeting at a single central vertex `v_c`,
indexed in non-increasing order of their non-central vertex counts `l_1 ≥ … ≥ l_k ≥ 2`.
Cycle indices are `0`-based (`i : Fin numCycles` corresponds to `C_{i+1}`). -/
@[ext]
structure KCycleGraph where
  /-- Number of cycles `k`. -/
  numCycles : ℕ
  /-- Number of non-central vertices `l_i` on cycle `C_{i+1}`. -/
  cycleLen : Fin numCycles → ℕ
  /-- At least one cycle is present (`k ≥ 1`). -/
  numCycles_pos : 0 < numCycles
  /-- Every cycle has at least `2` non-central vertices (`l_i ≥ 2`), so at least `3` vertices
  including the central vertex, ensuring each `C_i` is a simple cycle. -/
  two_le_cycleLen : ∀ i, 2 ≤ cycleLen i
  /-- Cycles are indexed in non-increasing order of length (`l_1 ≥ l_2 ≥ … ≥ l_k`). -/
  cycleLen_antitone : Antitone cycleLen

/-- The vertex type of a `k`-cycle graph `K`: either the central vertex `center` (`v_c`) or
the `pos`-th non-central vertex (`0 ≤ pos < l_i`) along cycle `C_{i+1}`. -/
inductive KCycleVertex (K : KCycleGraph) : Type
  /-- The unique central vertex `v_c` shared by all `k` cycles. -/
  | center : KCycleVertex K
  /-- Non-central vertex `pos` (`0 ≤ pos < l_i`) on cycle `C_{i+1}`. -/
  | cycle (i : Fin K.numCycles) (pos : Fin (K.cycleLen i)) : KCycleVertex K
  deriving DecidableEq

/-- Canonical equivalence between `KCycleVertex K` and `Unit ⊕ Σ i, Fin (K.cycleLen i)`. -/
def kCycleVertexEquiv (K : KCycleGraph) :
    KCycleVertex K ≃ Unit ⊕ (i : Fin K.numCycles) × Fin (K.cycleLen i) where
  toFun
    | .center => Sum.inl ()
    | .cycle i pos => Sum.inr ⟨i, pos⟩
  invFun
    | Sum.inl () => .center
    | Sum.inr ⟨i, pos⟩ => .cycle i pos
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, pos⟩ <;> rfl

instance instFintypeKCycleVertex (K : KCycleGraph) : Fintype (KCycleVertex K) :=
  Fintype.ofEquiv _ (kCycleVertexEquiv K).symm

instance instNonemptyKCycleVertex (K : KCycleGraph) : Nonempty (KCycleVertex K) :=
  ⟨.center⟩

/-- The total number of vertices in `K` is `1 + ∑ i, K.cycleLen i`. -/
theorem KCycleGraph.card_vertex (K : KCycleGraph) :
    Fintype.card (KCycleVertex K) = 1 + ∑ i : Fin K.numCycles, K.cycleLen i := by
  rw [Fintype.card_congr (kCycleVertexEquiv K), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- A `k`-cycle graph always has strictly more vertices than cycles (`k < n`, `Section 3`). -/
theorem KCycleGraph.numCycles_lt_card (K : KCycleGraph) :
    K.numCycles < Fintype.card (KCycleVertex K) := by
  rw [K.card_vertex]
  have hsum : K.numCycles ≤ ∑ i : Fin K.numCycles, K.cycleLen i := by
    calc K.numCycles = ∑ _i : Fin K.numCycles, 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin K.numCycles, K.cycleLen i := by
          exact Finset.sum_le_sum fun i _ ↦ le_trans (by decide) (K.two_le_cycleLen i)
  omega

/-- Adjacency predicate of a `k`-cycle graph `K`: `center` is adjacent to the two endpoints
`pos = 0` and `pos = l_i - 1` of each cycle `C_i`, and consecutive vertices along each cycle
`C_i` are adjacent. -/
@[expose]
def KCycleGraph.adjRel (K : KCycleGraph) : KCycleVertex K → KCycleVertex K → Prop
  | .center, .center => False
  | .center, .cycle i p => p.val = 0 ∨ p.val + 1 = K.cycleLen i
  | .cycle i p, .center => p.val = 0 ∨ p.val + 1 = K.cycleLen i
  | .cycle i p, .cycle j q =>
      i = j ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)

instance instDecidableRelKCycleAdj (K : KCycleGraph) : DecidableRel K.adjRel
  | .center, .center => isFalse id
  | .center, .cycle _ _ => inferInstanceAs (Decidable (_ ∨ _))
  | .cycle _ _, .center => inferInstanceAs (Decidable (_ ∨ _))
  | .cycle _ _, .cycle _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- The undirected simple graph `G_k` underlying a `k`-cycle graph specification `K`. -/
@[expose]
def KCycleGraph.toSimpleGraph (K : KCycleGraph) : SimpleGraph (KCycleVertex K) where
  Adj := K.adjRel
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [KCycleGraph.adjRel] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | center => exact h
    | cycle i p =>
      simp only [KCycleGraph.adjRel] at h
      omega⟩

instance instDecidableRelToSimpleGraphAdj (K : KCycleGraph) :
    DecidableRel K.toSimpleGraph.Adj :=
  instDecidableRelKCycleAdj K

/-- The center vertex is not adjacent to itself. -/
theorem KCycleGraph.not_adj_center_center (K : KCycleGraph) :
    ¬K.toSimpleGraph.Adj .center .center := by
  change ¬K.adjRel .center .center
  rw [KCycleGraph.adjRel]
  exact id

/-- Adjacency characterization between `center` and a cycle vertex. -/
theorem KCycleGraph.adj_center_cycle_iff (K : KCycleGraph)
    (i : Fin K.numCycles) (p : Fin (K.cycleLen i)) :
    K.toSimpleGraph.Adj .center (.cycle i p) ↔ p.val = 0 ∨ p.val + 1 = K.cycleLen i := by
  change K.adjRel .center (.cycle i p) ↔ _
  rw [KCycleGraph.adjRel]

/-- Adjacency characterization between a cycle vertex and `center`. -/
theorem KCycleGraph.adj_cycle_center_iff (K : KCycleGraph)
    (i : Fin K.numCycles) (p : Fin (K.cycleLen i)) :
    K.toSimpleGraph.Adj (.cycle i p) .center ↔ p.val = 0 ∨ p.val + 1 = K.cycleLen i := by
  change K.adjRel (.cycle i p) .center ↔ _
  rw [KCycleGraph.adjRel]

/-- Adjacency characterization between two cycle vertices. -/
theorem KCycleGraph.adj_cycle_cycle_iff (K : KCycleGraph)
    (i j : Fin K.numCycles) (p : Fin (K.cycleLen i)) (q : Fin (K.cycleLen j)) :
    K.toSimpleGraph.Adj (.cycle i p) (.cycle j q) ↔
      i = j ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val) := by
  change K.adjRel (.cycle i p) (.cycle j q) ↔ _
  rw [KCycleGraph.adjRel]

/-- Induced graph embedding of Mathlib's `SimpleGraph.cycleGraph (K.cycleLen i + 1)` as the
`i`-th cycle `C_{i+1}` of `K.toSimpleGraph`, sending `0` to `center` and `p + 1` to `cycle i p`. -/
def KCycleGraph.cycleEmbedding (K : KCycleGraph) (i : Fin K.numCycles) :
    SimpleGraph.cycleGraph (K.cycleLen i + 1) ↪g K.toSimpleGraph where
  toFun a :=
    match ha : a.val with
    | 0 => .center
    | p + 1 => .cycle i ⟨p, by omega⟩
  inj' a b h := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a <;> cases b <;> simp only [KCycleVertex.cycle.injEq, reduceCtorEq] at h
    · rfl
    · simp only [Fin.mk.injEq, Nat.succ.injEq]
      exact congrArg Fin.val (eq_of_heq h.2)
  map_rel_iff' {a b} := by
    have hli : 2 ≤ K.cycleLen i := K.two_le_cycleLen i
    have hcycle : (SimpleGraph.cycleGraph (K.cycleLen i + 1)).Adj a b ↔
        (a - b).val = 1 ∨ (b - a).val = 1 :=
      SimpleGraph.cycleGraph_adj'
    rw [hcycle]
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    cases a with
    | zero =>
      cases b with
      | zero =>
        change K.toSimpleGraph.Adj .center .center ↔ _
        simp only [KCycleGraph.not_adj_center_center, sub_self, Fin.val_zero, zero_ne_one, or_self]
      | succ q =>
        change K.toSimpleGraph.Adj .center (.cycle i ⟨q, _⟩) ↔ _
        rw [KCycleGraph.adj_center_cycle_iff]
        have h1 : (⟨0, ha⟩ - ⟨q + 1, hb⟩ : Fin (K.cycleLen i + 1)).val =
            K.cycleLen i - q := by
          change ((K.cycleLen i + 1) - (q + 1) + 0) % (K.cycleLen i + 1) = K.cycleLen i - q
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          omega
        have h2 : (⟨q + 1, hb⟩ - ⟨0, ha⟩ : Fin (K.cycleLen i + 1)).val = q + 1 := by
          change ((K.cycleLen i + 1) - 0 + (q + 1)) % (K.cycleLen i + 1) = q + 1
          rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]
        dsimp only
        constructor <;> intro h <;> omega
    | succ p =>
      cases b with
      | zero =>
        change K.toSimpleGraph.Adj (.cycle i ⟨p, _⟩) .center ↔ _
        rw [KCycleGraph.adj_cycle_center_iff]
        have h1 : (⟨p + 1, ha⟩ - ⟨0, hb⟩ : Fin (K.cycleLen i + 1)).val = p + 1 := by
          change ((K.cycleLen i + 1) - 0 + (p + 1)) % (K.cycleLen i + 1) = p + 1
          rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (⟨0, hb⟩ - ⟨p + 1, ha⟩ : Fin (K.cycleLen i + 1)).val =
            K.cycleLen i - p := by
          change ((K.cycleLen i + 1) - (p + 1) + 0) % (K.cycleLen i + 1) = K.cycleLen i - p
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [h1, h2]
        dsimp only
        constructor <;> intro h <;> omega
      | succ q =>
        change K.toSimpleGraph.Adj (.cycle i ⟨p, _⟩) (.cycle i ⟨q, _⟩) ↔ _
        simp only [KCycleGraph.adj_cycle_cycle_iff, true_and]
        have hsub : ∀ x y : Fin (K.cycleLen i + 1),
            (x - y).val = 1 ↔ (y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = K.cycleLen i)) := by
          intro ⟨x, hx⟩ ⟨y, hy⟩
          change ((K.cycleLen i + 1 - y + x) % (K.cycleLen i + 1) = 1) ↔ _
          by_cases hxy : y ≤ x
          · have hmod : (K.cycleLen i + 1 - y + x) % (K.cycleLen i + 1) = x - y := by
              have heq : K.cycleLen i + 1 - y + x = (K.cycleLen i + 1) + (x - y) := by omega
              rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            dsimp only
            constructor <;> intro h <;> omega
          · have hmod : (K.cycleLen i + 1 - y + x) % (K.cycleLen i + 1) =
                K.cycleLen i + 1 - y + x :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            dsimp only
            constructor <;> intro h <;> omega
        rw [hsub ⟨p + 1, ha⟩ ⟨q + 1, hb⟩, hsub ⟨q + 1, hb⟩ ⟨p + 1, ha⟩]
        dsimp only
        constructor <;> intro h <;> omega

/-- Graph automorphism reversing the orientation of cycle `C_{m+1}` (`pos ↦ l_m - 1 - pos`)
while fixing `center` and all other cycles. -/
def KCycleGraph.flipCycleIso (K : KCycleGraph) (m : Fin K.numCycles) :
    K.toSimpleGraph ≃g K.toSimpleGraph where
  toFun
    | .center => .center
    | .cycle i p =>
        if h : i = m then
          .cycle i ⟨K.cycleLen i - 1 - p.val, by omega⟩
        else
          .cycle i p
  invFun
    | .center => .center
    | .cycle i p =>
        if h : i = m then
          .cycle i ⟨K.cycleLen i - 1 - p.val, by omega⟩
        else
          .cycle i p
  left_inv x := by
    cases x with
    | center => rfl
    | cycle i p =>
      dsimp only
      by_cases h : i = m
      · subst h
        simp only [↓reduceDIte, KCycleVertex.cycle.injEq, heq_eq_eq, true_and]
        ext; dsimp only; have := p.isLt; omega
      · simp only [h, ↓reduceDIte]
  right_inv x := by
    cases x with
    | center => rfl
    | cycle i p =>
      dsimp only
      by_cases h : i = m
      · subst h
        simp only [↓reduceDIte, KCycleVertex.cycle.injEq, heq_eq_eq, true_and]
        ext; dsimp only; have := p.isLt; omega
      · simp only [h, ↓reduceDIte]
  map_rel_iff' {u v} := by
    cases u with
    | center =>
      cases v with
      | center => simp only [Equiv.coe_fn_mk, KCycleGraph.not_adj_center_center]
      | cycle j q =>
        dsimp only [Equiv.coe_fn_mk]
        split
        · simp only [KCycleGraph.adj_center_cycle_iff]; omega
        · simp only [KCycleGraph.adj_center_cycle_iff]
    | cycle i p =>
      cases v with
      | center =>
        dsimp only [Equiv.coe_fn_mk]
        split
        · simp only [KCycleGraph.adj_cycle_center_iff]; omega
        · simp only [KCycleGraph.adj_cycle_center_iff]
      | cycle j q =>
        dsimp only [Equiv.coe_fn_mk]
        by_cases hi : i = m <;> by_cases hj : j = m
        · subst hi hj
          simp only [↓reduceDIte, KCycleGraph.adj_cycle_cycle_iff, true_and]
          omega
        · subst hi
          simp only [↓reduceDIte, hj, KCycleGraph.adj_cycle_cycle_iff]
          constructor <;> rintro ⟨heq, _⟩ <;> exact absurd heq.symm hj
        · subst hj
          simp only [hi, ↓reduceDIte, KCycleGraph.adj_cycle_cycle_iff]
          constructor <;> rintro ⟨heq, _⟩ <;> exact False.elim heq
        · simp only [hi, hj, ↓reduceDIte, KCycleGraph.adj_cycle_cycle_iff]

/-- `flipCycleIso` fixes the central vertex. -/
@[simp]
theorem KCycleGraph.flipCycleIso_center (K : KCycleGraph) (m : Fin K.numCycles) :
    K.flipCycleIso m .center = .center := by rfl

/-- Action of `flipCycleIso m` on vertices of cycle `C_{m+1}`. -/
theorem KCycleGraph.flipCycleIso_cycle_self (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) :
    K.flipCycleIso m (.cycle m p) = .cycle m ⟨K.cycleLen m - 1 - p.val, by omega⟩ := by
  change (if h : m = m then KCycleVertex.cycle m ⟨K.cycleLen m - 1 - p.val, _⟩
    else KCycleVertex.cycle m p) = _
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

/-- Walk of length `p + 1` downward from `cycle i p` through `p - 1, …, 0` to `center`. -/
def KCycleGraph.walkDownToCenter (K : KCycleGraph) (i : Fin K.numCycles) :
    ∀ (p : ℕ) (hp : p < K.cycleLen i),
      K.toSimpleGraph.Walk (.cycle i ⟨p, hp⟩) .center
  | 0, hp => SimpleGraph.Walk.cons (by simp only [KCycleGraph.adj_cycle_center_iff, true_or]) .nil
  | p + 1, hp =>
      SimpleGraph.Walk.cons
        (by simp only [KCycleGraph.adj_cycle_cycle_iff, true_and, or_true])
        (K.walkDownToCenter i p (Nat.lt_of_succ_lt hp))

theorem KCycleGraph.length_walkDownToCenter (K : KCycleGraph) (i : Fin K.numCycles) :
    ∀ (p : ℕ) (hp : p < K.cycleLen i), (K.walkDownToCenter i p hp).length = p + 1 := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro hp
    change (SimpleGraph.Walk.cons _ (K.walkDownToCenter i p (Nat.lt_of_succ_lt hp))).length =
      p + 1 + 1
    rw [SimpleGraph.Walk.length_cons, ih (Nat.lt_of_succ_lt hp)]

/-- Walk of length `l_i - p` upward from `cycle i p` through `p + 1, …, l_i - 1` to `center`. -/
def KCycleGraph.walkUpToCenter (K : KCycleGraph) (i : Fin K.numCycles) :
    ∀ (r : ℕ) (hr : r < K.cycleLen i),
      K.toSimpleGraph.Walk (.cycle i ⟨K.cycleLen i - 1 - r, by omega⟩) .center
  | 0, hr =>
      SimpleGraph.Walk.cons
        (by
          simp only [KCycleGraph.adj_cycle_center_iff, Nat.sub_zero]
          right
          omega)
        .nil
  | r + 1, hr =>
      SimpleGraph.Walk.cons
        (by
          simp only [KCycleGraph.adj_cycle_cycle_iff, true_and]
          left
          omega)
        (K.walkUpToCenter i r (Nat.lt_of_succ_lt hr))

theorem KCycleGraph.length_walkUpToCenter (K : KCycleGraph) (i : Fin K.numCycles) :
    ∀ (r : ℕ) (hr : r < K.cycleLen i), (K.walkUpToCenter i r hr).length = r + 1 := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    change (SimpleGraph.Walk.cons _ (K.walkUpToCenter i r (Nat.lt_of_succ_lt hr))).length =
      r + 1 + 1
    rw [SimpleGraph.Walk.length_cons, ih (Nat.lt_of_succ_lt hr)]

/-- Every `k`-cycle graph is connected. -/
theorem KCycleGraph.connected (K : KCycleGraph) : K.toSimpleGraph.Connected := by
  have hreach : ∀ v : KCycleVertex K, K.toSimpleGraph.Reachable v .center := by
    intro v
    cases v with
    | center => exact SimpleGraph.Reachable.refl _
    | cycle i p => exact ⟨K.walkDownToCenter i p.val p.isLt⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm

/-- Shortest-path distance from any cycle vertex `cycle i p` to `center` equals
`min (p + 1) (l_i - p)`. -/
theorem KCycleGraph.dist_cycle_center (K : KCycleGraph)
    (i : Fin K.numCycles) (p : Fin (K.cycleLen i)) :
    K.toSimpleGraph.dist (.cycle i p) .center = min (p.val + 1) (K.cycleLen i - p.val) := by
  -- Lower bound via a 1-Lipschitz potential `φ`.
  let φ : KCycleVertex K → ℕ
    | .center => 0
    | .cycle j q => min (q.val + 1) (K.cycleLen j - q.val)
  have hlip : ∀ u v : KCycleVertex K, K.toSimpleGraph.Adj u v → φ u ≤ φ v + 1 := by
    intro u v hadj
    cases u with
    | center => exact Nat.zero_le _
    | cycle j q =>
      cases v with
      | center =>
        simp only [KCycleGraph.adj_cycle_center_iff] at hadj
        simp only [φ]
        omega
      | cycle j' q' =>
        simp only [KCycleGraph.adj_cycle_cycle_iff] at hadj
        obtain ⟨rfl, hstep⟩ := hadj
        simp only [φ]
        omega
  have hwalk_lb : ∀ {u v : KCycleVertex K} (w : K.toSimpleGraph.Walk u v),
      φ u ≤ φ v + w.length := by
    intro u v w
    induction w with
    | nil => simp only [SimpleGraph.Walk.length_nil, add_zero, le_refl]
    | cons hadj w' ih =>
      have h1 := hlip _ _ hadj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hlb : min (p.val + 1) (K.cycleLen i - p.val) ≤
      K.toSimpleGraph.dist (.cycle i p) .center := by
    obtain ⟨w, hw⟩ := (K.connected (.cycle i p) .center).exists_walk_length_eq_dist
    have h := hwalk_lb w
    simpa only [φ, hw, zero_add] using h
  have hub1 : K.toSimpleGraph.dist (.cycle i p) .center ≤ p.val + 1 := by
    have hle := SimpleGraph.dist_le (K.walkDownToCenter i p.val p.isLt)
    rwa [K.length_walkDownToCenter] at hle
  have hub2 : K.toSimpleGraph.dist (.cycle i p) .center ≤ K.cycleLen i - p.val := by
    let r : ℕ := K.cycleLen i - 1 - p.val
    have hr : r < K.cycleLen i := by omega
    have hpeq : (⟨K.cycleLen i - 1 - r, by omega⟩ : Fin (K.cycleLen i)) = p := by
      ext; dsimp only [r]; omega
    have hle := SimpleGraph.dist_le (K.walkUpToCenter i r hr)
    rw [K.length_walkUpToCenter, hpeq] at hle
    have hr1 : r + 1 = K.cycleLen i - p.val := by omega
    rwa [hr1] at hle
  exact le_antisymm (le_min hub1 hub2) hlb

/-- Every non-central vertex has distance at least `1` from `center`. -/
theorem KCycleGraph.one_le_dist_cycle_center (K : KCycleGraph)
    (i : Fin K.numCycles) (p : Fin (K.cycleLen i)) :
    1 ≤ K.toSimpleGraph.dist (.cycle i p) .center := by
  rw [K.dist_cycle_center]
  omega

/-- The distance from any vertex on `C_i` to `center` satisfies `2 * d ≤ l_i + 1`. -/
theorem KCycleGraph.two_mul_dist_cycle_center_le (K : KCycleGraph)
    (i : Fin K.numCycles) (p : Fin (K.cycleLen i)) :
    2 * K.toSimpleGraph.dist (.cycle i p) .center ≤ K.cycleLen i + 1 := by
  rw [K.dist_cycle_center]
  omega

/-- Constructive schedule-to-scheme theorem from `center`: given pairwise disjoint call-round
sets `R i ⊆ Fin T` of cardinality `1` or `2` whose total wave capacity `∑ r ∈ R i, (T - r)` is
at least `K.cycleLen i` for every cycle `i`, there exists a valid `T`-round broadcast scheme
on `K.toSimpleGraph` starting at `center`. -/
theorem KCycleGraph.exists_scheme_from_center_of_schedule (K : KCycleGraph) (T : ℕ)
    (R : Fin K.numCycles → Finset (Fin T))
    (hcard : ∀ i, 1 ≤ (R i).card ∧ (R i).card ≤ 2)
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hcap : ∀ i, K.cycleLen i ≤ ∑ r ∈ R i, (T - r.val)) :
    Nonempty (BroadcastScheme K.toSimpleGraph .center T) := by
  classical
  -- Extract the first call round `r1 i` and optional second call round `r2 i > r1 i`.
  have hne : ∀ i, (R i).Nonempty := fun i ↦ Finset.card_pos.mp (by have := (hcard i).1; omega)
  let r1 : Fin K.numCycles → Fin T := fun i ↦ (R i).min' (hne i)
  have hr1_mem : ∀ i, r1 i ∈ R i := fun i ↦ Finset.min'_mem (R i) (hne i)
  let r2 : Fin K.numCycles → Fin T := fun i ↦ (R i).max' (hne i)
  have hr2_mem : ∀ i, r2 i ∈ R i := fun i ↦ Finset.max'_mem (R i) (hne i)
  have hr1_le_r2 : ∀ i, r1 i ≤ r2 i := fun i ↦ Finset.min'_le (R i) (r2 i) (hr2_mem i)
  have hR_eq : ∀ i, R i = {r1 i, r2 i} := by
    intro i
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases h1 : x = r1 i
      · simp only [h1, Finset.mem_insert, true_or]
      · by_cases h2 : x = r2 i
        · simp only [h2, Finset.mem_insert, Finset.mem_singleton, or_true]
        · have hsub : ({r1 i, r2 i, x} : Finset (Fin T)) ⊆ R i := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hr1_mem i
            · exact hr2_mem i
            · exact hx
          have h12 : r1 i ≠ r2 i := by
            intro heq
            have hle1 : r1 i ≤ x := Finset.min'_le _ _ hx
            have hle2 : x ≤ r2 i := Finset.le_max' _ _ hx
            rw [← heq] at hle2
            exact h1 (le_antisymm hle2 hle1)
          have hcard3 : ({r1 i, r2 i, x} : Finset (Fin T)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact Ne.symm h2
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h12, Ne.symm h1⟩
          have hle := Finset.card_le_card hsub
          have := (hcard i).2
          omega
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hr1_mem i
      · exact hr2_mem i
  -- For cycle `i`, split vertices at `cut i = T - (r1 i).val`: forward wave handles `p < cut i`,
  -- backward wave handles `p ≥ cut i` (only needed when `cut i < K.cycleLen i`).
  let cut : Fin K.numCycles → ℕ := fun i ↦ T - (r1 i).val
  have hcut_pos : ∀ i, 1 ≤ cut i := fun i ↦ by
    have := (r1 i).isLt
    dsimp only [cut]
    omega
  have hcap_two : ∀ i, cut i < K.cycleLen i →
      r1 i ≠ r2 i ∧ K.cycleLen i - cut i ≤ T - (r2 i).val := by
    intro i hlt
    have hsum := hcap i
    rw [hR_eq i] at hsum
    by_cases heq : r1 i = r2 i
    · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton] at hsum
      dsimp only [cut] at hlt
      rw [heq] at hlt
      omega
    · rw [Finset.sum_pair heq] at hsum
      exact ⟨heq, by dsimp only [cut]; omega⟩
  -- Define infection time `birth` and parent `parent`.
  let birth : KCycleVertex K → ℕ
    | .center => 0
    | .cycle i p =>
        if p.val < cut i then
          (r1 i).val + 1 + p.val
        else
          (r2 i).val + 1 + (K.cycleLen i - 1 - p.val)
  let parent : KCycleVertex K → Option (KCycleVertex K)
    | .center => none
    | .cycle i p =>
        if p.val < cut i then
          if h0 : p.val = 0 then some .center
          else some (.cycle i ⟨p.val - 1, by omega⟩)
        else
          if hlast : p.val + 1 = K.cycleLen i then some .center
          else some (.cycle i ⟨p.val + 1, by omega⟩)
  refine ⟨BroadcastScheme.ofBirth birth parent rfl ?_ ?_ ?_⟩
  · -- `birth x ≤ T`
    intro x
    cases x with
    | center => exact Nat.zero_le T
    | cycle i p =>
      dsimp only [birth]
      split
      · rename_i hlt; dsimp only [cut] at hlt; omega
      · rename_i hge
        have hlt_cut : cut i < K.cycleLen i := by omega
        have htwo := (hcap_two i hlt_cut).2
        omega
  · -- `parent` specification: adjacency and strict birth monotonicity
    intro x hx
    cases x with
    | center => exact absurd rfl hx
    | cycle i p =>
      dsimp only [parent, birth]
      split
      · rename_i hlt
        split
        · rename_i h0
          refine ⟨.center, rfl, ?_, by dsimp only [birth]; omega⟩
          simp only [KCycleGraph.adj_center_cycle_iff, h0, true_or]
        · rename_i h0
          refine ⟨.cycle i ⟨p.val - 1, by omega⟩, rfl, ?_, ?_⟩
          · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and]; left; omega
          · dsimp only [birth]
            have hlt' : p.val - 1 < cut i := by omega
            simp only [hlt', ↓reduceIte]
            omega
      · rename_i hge
        split
        · rename_i hlast
          refine ⟨.center, rfl, ?_, by dsimp only [birth]; omega⟩
          simp only [KCycleGraph.adj_center_cycle_iff, hlast, or_true]
        · rename_i hlast
          refine ⟨.cycle i ⟨p.val + 1, by omega⟩, rfl, ?_, ?_⟩
          · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and, or_true]
          · dsimp only [birth]
            have hge' : ¬(p.val + 1 < cut i) := by omega
            simp only [hge', ↓reduceIte]
            omega
  · -- Injectivity of `(parent, birth)`: every sender calls at most one vertex per round
    intro x₁ x₂ u hp₁ hp₂ hb
    cases x₁ with
    | center => simp only [parent, reduceCtorEq] at hp₁
    | cycle i₁ p₁ =>
      cases x₂ with
      | center => simp only [parent, reduceCtorEq] at hp₂
      | cycle i₂ p₂ =>
        cases u with
        | center =>
          -- Both `x₁` and `x₂` have parent `center`: their `birth - 1` rounds belong to `R i₁`
          -- and `R i₂` respectively, forcing `i₁ = i₂` by disjointness, then `p₁ = p₂`.
          have hmem : ∀ (i : Fin K.numCycles) (p : Fin (K.cycleLen i)),
              parent (.cycle i p) = some .center →
              (p.val = 0 ∧ p.val < cut i ∧ birth (.cycle i p) = (r1 i).val + 1) ∨
              (p.val + 1 = K.cycleLen i ∧ cut i ≤ p.val ∧
                birth (.cycle i p) = (r2 i).val + 1) := by
            intro i p hp
            dsimp only [parent] at hp
            split at hp
            · rename_i hlt
              split at hp
              · rename_i h0
                left; refine ⟨h0, hlt, ?_⟩
                simp only [birth, hlt, ↓reduceIte]
                omega
              · simp only [Option.some.injEq, reduceCtorEq] at hp
            · rename_i hge
              split at hp
              · rename_i hlast
                right; refine ⟨hlast, Nat.not_lt.mp hge, ?_⟩
                simp only [birth, hge, ↓reduceIte]
                omega
              · simp only [Option.some.injEq, reduceCtorEq] at hp
          rcases hmem i₁ p₁ hp₁ with ⟨hp1_0, _, hb1⟩ | ⟨hp1_last, hcut1, hb1⟩ <;>
          rcases hmem i₂ p₂ hp₂ with ⟨hp2_0, _, hb2⟩ | ⟨hp2_last, hcut2, hb2⟩
          · have hr_eq : r1 i₁ = r1 i₂ := Fin.ext (by omega)
            have hi : i₁ = i₂ := by
              by_contra hne_i
              exact Finset.disjoint_left.mp (hdisj hne_i) (hr1_mem i₁) (hr_eq ▸ hr1_mem i₂)
            subst hi
            congr 1; ext; omega
          · have hr_eq : r1 i₁ = r2 i₂ := Fin.ext (by omega)
            have hi : i₁ = i₂ := by
              by_contra hne_i
              exact Finset.disjoint_left.mp (hdisj hne_i) (hr1_mem i₁) (hr_eq ▸ hr2_mem i₂)
            subst hi
            have hlt_cut : cut i₁ < K.cycleLen i₁ := by omega
            exact absurd hr_eq (hcap_two i₁ hlt_cut).1
          · have hr_eq : r2 i₁ = r1 i₂ := Fin.ext (by omega)
            have hi : i₁ = i₂ := by
              by_contra hne_i
              exact Finset.disjoint_left.mp (hdisj hne_i) (hr2_mem i₁) (hr_eq ▸ hr1_mem i₂)
            subst hi
            have hlt_cut : cut i₁ < K.cycleLen i₁ := by omega
            exact absurd hr_eq.symm (hcap_two i₁ hlt_cut).1
          · have hr_eq : r2 i₁ = r2 i₂ := Fin.ext (by omega)
            have hi : i₁ = i₂ := by
              by_contra hne_i
              exact Finset.disjoint_left.mp (hdisj hne_i) (hr2_mem i₁) (hr_eq ▸ hr2_mem i₂)
            subst hi
            congr 1; ext; omega
        | cycle j q =>
          -- Both `x₁` and `x₂` have parent `cycle j q`: `i₁ = j = i₂` and each side moves
          -- strictly monotonically away from `center`, so `q` has at most one child.
          have hchild : ∀ (i : Fin K.numCycles) (p : Fin (K.cycleLen i)),
              parent (.cycle i p) = some (.cycle j q) →
              ∃ hi : i = j,
                (p.val < cut i ∧ p.val = q.val + 1) ∨
                (cut i ≤ p.val ∧ p.val + 1 = q.val) := by
            intro i p hp
            dsimp only [parent] at hp
            split at hp
            · rename_i hlt
              split at hp
              · simp only [Option.some.injEq, reduceCtorEq] at hp
              · rename_i h0
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hp
                obtain ⟨rfl, hq⟩ := hp
                have hqv : p.val - 1 = q.val := by
                  have hfe := eq_of_heq hq
                  exact congrArg Fin.val hfe
                exact ⟨rfl, Or.inl ⟨hlt, by omega⟩⟩
            · rename_i hge
              split at hp
              · simp only [Option.some.injEq, reduceCtorEq] at hp
              · rename_i hlast
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hp
                obtain ⟨rfl, hq⟩ := hp
                have hqv : p.val + 1 = q.val := by
                  have hfe := eq_of_heq hq
                  exact congrArg Fin.val hfe
                exact ⟨rfl, Or.inr ⟨Nat.not_lt.mp hge, hqv⟩⟩
          obtain ⟨rfl, h1⟩ := hchild i₁ p₁ hp₁
          obtain ⟨rfl, h2⟩ := hchild i₂ p₂ hp₂
          congr 1
          ext
          omega

end Papers.arxiv_2509_26426

end
