module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2503_21906.Algebra

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Spatial Models, Routes, Path Distances, and Depth-Limited Enumeration

This module formalizes Section 2.1 (`main.tex:640-706`) and Proposition `lemma:depth-lim-reach`
(`main.tex:1301-1311`) of `arXiv:2503.21906`:

- `SpatialModel L W`: directed weighted graphs without parallel edges over a finite location
  universe `L` (`main.tex:642-652`, `main.tex:1690`).
- `Route S`: finite nonempty edge-simple paths (`main.tex:654-679`), their prefix/suffix
  operations, simple paths (vertex-disjoint), finite route enumeration `routesFrom`, path
  distances `edgeListDistance` / `Route.distance`, and shortest-path distance
  `SpatialModel.shortestDistance` (`main.tex:681-706`).
- Depth-limited simple-path enumeration `dfsSimplePaths` and its soundness, completeness, and
  complexity bound (`prop_depth_lim_reach_repaired`, repairing Proposition `lemma:depth-lim-reach`
  from the typographical `O(b^{d_min})` to `O(b^k)`), together with a concrete complete `b`-ary
  tree counterexample (`prop_depth_lim_reach_literal_counterexample`) refuting the literal
  `O(b^{d_min})` bound.
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Spatial Models -/

/-- A `W`-spatial model `S = (L, E)` over location universe `L` without parallel edges
(`main.tex:642-652`, `main.tex:1690`): `edge l₁ l₂ = some w` represents the labeled edge
`(l₁, w, l₂) ∈ E`. -/
@[ext]
structure SpatialModel (L W : Type*) where
  /-- Edge-weight lookup `S(l₁, l₂) = w`, returning `none` when no edge connects `l₁` to `l₂`. -/
  edge : L → L → Option W

namespace SpatialModel

variable {L W D : Type*}

/-- The finite set of outgoing neighbors of location `l` in `S`. -/
def outNeighbors [Fintype L] (S : SpatialModel L W) (l : L) : Finset L :=
  Finset.univ.filter fun l' ↦ (S.edge l l').isSome

/-- Out-degree of location `l` in `S`. -/
def outDegree [Fintype L] (S : SpatialModel L W) (l : L) : ℕ :=
  (S.outNeighbors l).card

/-- Maximum out-degree `b = max_l |{ (l, w, l') ∈ E }|` across all locations in `S`
(`main.tex:1308`). -/
def maxOutDegree [Fintype L] (S : SpatialModel L W) : ℕ :=
  Finset.univ.sup S.outDegree

/-- Minimum edge distance `d_min = min { f(w) | (l, w, l') ∈ E }` across all edges in `S`,
returning `⊤` if `S` has no edges (`main.tex:1304-1305`). -/
def minEdgeWeight [Fintype L] [DistanceDomain D] (S : SpatialModel L W) (f : W → D) : D :=
  Finset.univ.inf fun p : L × L ↦
    match S.edge p.1 p.2 with
    | some w => f w
    | none => ⊤

/-- Membership in `S.outNeighbors l` holds iff the directed edge `(l, l')` exists in `S`. -/
@[simp]
theorem mem_outNeighbors [Fintype L] (S : SpatialModel L W) (l l' : L) :
    l' ∈ S.outNeighbors l ↔ (S.edge l l').isSome := by
  simp [outNeighbors]

/-- Out-degree equals the cardinality of `S.outNeighbors l`. -/
theorem outDegree_eq_card [Fintype L] (S : SpatialModel L W) (l : L) :
    S.outDegree l = (S.outNeighbors l).card := by
  unfold outDegree; rfl

/-- Every location's out-degree is bounded by `S.maxOutDegree`. -/
theorem outDegree_le_maxOutDegree [Fintype L] (S : SpatialModel L W) (l : L) :
    S.outDegree l ≤ S.maxOutDegree :=
  Finset.le_sup (f := S.outDegree) (Finset.mem_univ l)

/-- `S.maxOutDegree ≤ b` holds iff every location has out-degree at most `b`. -/
theorem maxOutDegree_le_iff [Fintype L] (S : SpatialModel L W) (b : ℕ) :
    S.maxOutDegree ≤ b ↔ ∀ l : L, S.outDegree l ≤ b := by
  unfold maxOutDegree
  simp [Finset.sup_le_iff]

/-- Every present edge's weight under `f` is at least `S.minEdgeWeight f`. -/
theorem minEdgeWeight_le [Fintype L] [DistanceDomain D] (S : SpatialModel L W) (f : W → D)
    {l₁ l₂ : L} {w : W} (h : S.edge l₁ l₂ = some w) :
    S.minEdgeWeight f ≤ f w := by
  have hle := Finset.inf_le (f := fun p : L × L ↦
    match S.edge p.1 p.2 with
    | some w => f w
    | none => ⊤) (Finset.mem_univ (l₁, l₂))
  simpa [minEdgeWeight, h] using hle

/-- If every present edge in `S` has weight at least `d`, then `d ≤ S.minEdgeWeight f`. -/
theorem le_minEdgeWeight_of_forall [Fintype L] [DistanceDomain D] (S : SpatialModel L W)
    (f : W → D) {d : D} (h : ∀ u v w, S.edge u v = some w → d ≤ f w) :
    d ≤ S.minEdgeWeight f := by
  unfold minEdgeWeight
  refine Finset.le_inf fun p _ ↦ ?_
  cases hp : S.edge p.1 p.2 with
  | none => exact le_top
  | some w => exact h p.1 p.2 w hp

end SpatialModel

/-! ### Directed Edge Lists, Walks, and Routes -/

/-- The list of consecutive directed edges `(l_i, l_{i+1})` along a location sequence. -/
def listEdges {L : Type*} : List L → List (L × L)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: listEdges (b :: rest)

/-- `listEdges` of the empty list is empty. -/
@[simp] theorem listEdges_nil {L : Type*} : listEdges ([] : List L) = [] := by
  unfold listEdges; rfl

/-- `listEdges` of a singleton list is empty. -/
@[simp] theorem listEdges_singleton {L : Type*} (a : L) : listEdges [a] = [] := by
  unfold listEdges; rfl

/-- `listEdges` on a list of at least two locations emits the first edge `(a, b)`. -/
@[simp] theorem listEdges_cons_cons {L : Type*} (a b : L) (rest : List L) :
    listEdges (a :: b :: rest) = (a, b) :: listEdges (b :: rest) := by
  conv_lhs => unfold listEdges

/-- The number of consecutive edges in a nonempty sequence `xs` is `xs.length - 1`. -/
theorem listEdges_length {L : Type*} (xs : List L) :
    (listEdges xs).length = xs.length - 1 := by
  match xs with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
    simp [listEdges_length (b :: rest)]

/-- A sequence of locations is a walk in `S` if every consecutive pair is an edge of `S`. -/
def IsWalk {L W : Type*} (S : SpatialModel L W) (xs : List L) : Prop :=
  ∀ e ∈ listEdges xs, (S.edge e.1 e.2).isSome

/-- Characterization of `IsWalk S xs` in terms of `listEdges xs`. -/
theorem isWalk_iff {L W : Type*} (S : SpatialModel L W) (xs : List L) :
    IsWalk S xs ↔ ∀ e ∈ listEdges xs, (S.edge e.1 e.2).isSome :=
  Iff.rfl

/-- Every sublist prefix of a walk is a walk. -/
theorem isWalk_take {L W : Type*} {S : SpatialModel L W} {xs : List L}
    (h : IsWalk S xs) (n : ℕ) : IsWalk S (xs.take n) := by
  induction xs generalizing n with
  | nil => intro e he; simp at he
  | cons a tl ih =>
    cases n with
    | zero => intro e he; simp at he
    | succ k =>
      cases tl with
      | nil =>
        intro e he
        cases k <;> simp at he
      | cons b rest =>
        cases k with
        | zero => intro e he; simp at he
        | succ m =>
          intro e he
          simp only [List.take_succ_cons, listEdges_cons_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact h (a, b) (by simp)
          · exact ih (fun e' he'' ↦ h e' (by simp [he''])) (m + 1) e he'

/-- Every suffix of a walk is a walk. -/
theorem isWalk_drop {L W : Type*} {S : SpatialModel L W} {xs : List L}
    (h : IsWalk S xs) (n : ℕ) : IsWalk S (xs.drop n) := by
  induction xs generalizing n with
  | nil => intro e he; simp at he
  | cons a tl ih =>
    cases n with
    | zero => exact h
    | succ k =>
      cases tl with
      | nil => intro e he; simp at he
      | cons b rest =>
        exact ih (fun e' he' ↦ h e' (by simp [he'])) k

/-- Consecutive edges of a prefix form a prefix of `listEdges`. -/
theorem listEdges_take {L : Type*} (xs : List L) (n : ℕ) :
    listEdges (xs.take n) = (listEdges xs).take (n - 1) := by
  induction xs generalizing n with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => simp
    | succ k =>
      cases tl with
      | nil => cases k <;> simp
      | cons b rest =>
        cases k with
        | zero => simp
        | succ m =>
          simpa [List.take_succ_cons, listEdges_cons_cons] using ih (m + 1)

/-- Consecutive edges of a suffix form a suffix of `listEdges`. -/
theorem listEdges_drop {L : Type*} (xs : List L) (n : ℕ) :
    listEdges (xs.drop n) = (listEdges xs).drop n := by
  induction xs generalizing n with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => simp
    | succ k =>
      cases tl with
      | nil => simp
      | cons b rest =>
        simpa [listEdges_cons_cons] using ih k

/-- A prefix of a nodup-edge list has nodup edges. -/
theorem listEdges_take_nodup {L : Type*} {xs : List L} (h : (listEdges xs).Nodup) (n : ℕ) :
    (listEdges (xs.take n)).Nodup := by
  rw [listEdges_take]
  exact h.take

/-- A suffix of a nodup-edge list has nodup edges. -/
theorem listEdges_drop_nodup {L : Type*} {xs : List L} (h : (listEdges xs).Nodup) (n : ℕ) :
    (listEdges (xs.drop n)).Nodup := by
  rw [listEdges_drop]
  exact h.drop

/-- Every vertex-simple list (`xs.Nodup`) is automatically edge-simple (`(listEdges xs).Nodup`). -/
theorem listEdges_nodup_of_nodup {L : Type*} {xs : List L} (h : xs.Nodup) :
    (listEdges xs).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [listEdges_cons_cons, List.nodup_cons]
      refine ⟨?_, ih (List.nodup_cons.mp h).2⟩
      intro hmem
      have ha_not_mem : a ∉ b :: rest := (List.nodup_cons.mp h).1
      have hfirst : ∀ (ys : List L) (p : L × L), p ∈ listEdges ys → p.1 ∈ ys := by
        intro ys
        induction ys with
        | nil => intro _ hp; simp at hp
        | cons x zs ihz =>
          cases zs with
          | nil => intro _ hp; simp at hp
          | cons y ws =>
            intro p hp
            simp only [listEdges_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · simp
            · exact List.mem_cons_of_mem x (ihz p hp')
      exact ha_not_mem (hfirst (b :: rest) (a, b) hmem)

/-- A *route* (edge-simple finite path) in a spatial model `S` (`main.tex:654-667`). -/
@[ext]
structure Route {L W : Type*} (S : SpatialModel L W) where
  /-- Sequence of visited locations `l_0 l_1 ... l_m`. -/
  nodes : List L
  /-- Every route visits at least one location. -/
  nonempty : nodes ≠ []
  /-- Consecutive locations are connected by edges in `S`. -/
  walk : IsWalk S nodes
  /-- No directed edge occurs twice along the route. -/
  edgesNodup : (listEdges nodes).Nodup

namespace Route

variable {L W D : Type*} {S : SpatialModel L W}

instance [DecidableEq L] : DecidableEq (Route S) := fun τ₁ τ₂ ↦
  decidable_of_iff (τ₁.nodes = τ₂.nodes) (by
    constructor
    · intro h; exact Route.ext h
    · intro h; exact congrArg Route.nodes h)

/-- Starting location `τ[0]` of a route. -/
def start (τ : Route S) : L :=
  τ.nodes.head τ.nonempty

/-- A route is *simple* if no location repeats (`main.tex:660`). -/
def IsSimple (τ : Route S) : Prop :=
  τ.nodes.Nodup

/-- Number of edges in a route (`τ.nodes.length - 1`). -/
def numEdges (τ : Route S) : ℕ :=
  τ.nodes.length - 1

/-- Trivial one-location route `[l]` starting at `l`. -/
def singleton (S : SpatialModel L W) (l : L) : Route S where
  nodes := [l]
  nonempty := List.cons_ne_nil l []
  walk := fun _ he ↦ by simp at he
  edgesNodup := by simp

/-- Nodes of `Route.singleton S l` are `[l]`. -/
@[simp] theorem singleton_nodes (S : SpatialModel L W) (l : L) :
    (Route.singleton S l).nodes = [l] := by
  unfold Route.singleton; rfl

/-- Start location of `Route.singleton S l` is `l`. -/
@[simp] theorem singleton_start (S : SpatialModel L W) (l : L) :
    (Route.singleton S l).start = l := by
  unfold Route.start Route.singleton; rfl

/-- Start location of any route equals `τ.nodes.head τ.nonempty`. -/
theorem start_eq_head (τ : Route S) : τ.start = τ.nodes.head τ.nonempty := by
  unfold Route.start; rfl

/-- Prefix route `τ[..i]` up to index `i < τ.nodes.length` (`main.tex:673`). -/
def takePrefix (τ : Route S) (i : ℕ) : Route S where
  nodes := τ.nodes.take (i + 1)
  nonempty := by
    cases h : τ.nodes with
    | nil => exact (τ.nonempty h).elim
    | cons a tl => simp
  walk := isWalk_take τ.walk (i + 1)
  edgesNodup := listEdges_take_nodup τ.edgesNodup (i + 1)

/-- Suffix route `τ[i..]` starting at index `i < τ.nodes.length` (`main.tex:674`). -/
def dropSuffix (τ : Route S) (i : ℕ) (hi : i < τ.nodes.length) : Route S where
  nodes := τ.nodes.drop i
  nonempty := by
    intro h
    have hlen : (τ.nodes.drop i).length = 0 := by simp [h]
    rw [List.length_drop] at hlen
    omega
  walk := isWalk_drop τ.walk i
  edgesNodup := listEdges_drop_nodup τ.edgesNodup i

/-- Every edge-simple route in a finite location universe has at most `|L|²` edges
(`main.tex:663-665`). -/
theorem numEdges_le_sq [Fintype L] (τ : Route S) :
    τ.numEdges ≤ Fintype.card L * Fintype.card L := by
  classical
  have h1 : (listEdges τ.nodes).length ≤ Fintype.card (L × L) := by
    simpa [List.toFinset_card_of_nodup τ.edgesNodup] using
      Finset.card_le_univ (listEdges τ.nodes).toFinset
  rw [listEdges_length, Fintype.card_prod] at h1
  exact h1

end Route

/-! ### Path Distances and Shortest Distance -/

/-- Distance `d^f(xs)` along a sequence of locations `xs` in `S` (`main.tex:681-696`),
summing `f(S(l_i, l_{i+1}))` over consecutive edges and returning `⊥` (`0`) for `|xs| < 2`. -/
def edgeListDistance {L W D : Type*} [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) : List L → D
  | [] => ⊥
  | [_] => ⊥
  | a :: b :: rest =>
    (match S.edge a b with
     | some w => f w
     | none => ⊤) + edgeListDistance S f (b :: rest)

/-- `edgeListDistance` of the empty list is `⊥`. -/
@[simp] theorem edgeListDistance_nil {L W D : Type*} [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) : edgeListDistance S f [] = ⊥ := by
  unfold edgeListDistance; rfl

/-- `edgeListDistance` of a singleton list is `⊥`. -/
@[simp] theorem edgeListDistance_singleton {L W D : Type*} [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (a : L) : edgeListDistance S f [a] = ⊥ := by
  unfold edgeListDistance; rfl

/-- `edgeListDistance` peels off the first edge weight `(a, b)`. -/
@[simp] theorem edgeListDistance_cons_cons {L W D : Type*} [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (a b : L) (rest : List L) :
    edgeListDistance S f (a :: b :: rest) =
      (match S.edge a b with | some w => f w | none => ⊤) +
        edgeListDistance S f (b :: rest) := by
  conv_lhs => unfold edgeListDistance
  rfl

/-- Total path distance `d^f(τ)` of a route `τ` (`main.tex:688-695`). -/
def Route.distance {L W D : Type*} [DistanceDomain D]
    (f : W → D) {S : SpatialModel L W} (τ : Route S) : D :=
  edgeListDistance S f τ.nodes

/-- Prefix path distance `d^f_τ[i] = d^f(τ[..i])` (`main.tex:698-700`). -/
def Route.prefixDistance {L W D : Type*} [DistanceDomain D]
    (f : W → D) {S : SpatialModel L W} (τ : Route S) (i : ℕ) : D :=
  (τ.takePrefix i).distance f

/-- Prefix distance up to index `i` equals `edgeListDistance` of the `(i + 1)`-node prefix. -/
theorem Route.prefixDistance_eq_edgeListDistance {L W D : Type*} [DistanceDomain D]
    (f : W → D) {S : SpatialModel L W} (τ : Route S) (i : ℕ) :
    τ.prefixDistance f i = edgeListDistance S f (τ.nodes.take (i + 1)) := by
  unfold Route.prefixDistance Route.distance Route.takePrefix; rfl

/-- Prefix distance at index `0` is always `⊥`. -/
@[simp] theorem Route.prefixDistance_zero {L W D : Type*} [DistanceDomain D]
    (f : W → D) {S : SpatialModel L W} (τ : Route S) :
    τ.prefixDistance f 0 = ⊥ := by
  cases h : τ.nodes with
  | nil => exact (τ.nonempty h).elim
  | cons a tl => simp [Route.prefixDistance, Route.distance, Route.takePrefix, h]

/-- Extending a walk by one edge adds the edge's distance to `edgeListDistance`. -/
theorem edgeListDistance_append_singleton {L W D : Type*} [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) :
    ∀ (xs : List L) (a b : L),
      edgeListDistance S f (xs ++ [a, b]) =
        edgeListDistance S f (xs ++ [a]) +
          (match S.edge a b with | some w => f w | none => ⊤)
  | [], a, b => by
    simp [DistanceDomain.zero_eq_bot.symm]
  | [x], a, b => by
    simp [DistanceDomain.zero_eq_bot.symm]
  | x :: y :: rest, a, b => by
    have ih := edgeListDistance_append_singleton S f (y :: rest) a b
    change edgeListDistance S f (x :: y :: (rest ++ [a, b])) =
      edgeListDistance S f (x :: y :: (rest ++ [a])) +
        (match S.edge a b with | some w => f w | none => ⊤)
    rw [edgeListDistance_cons_cons, edgeListDistance_cons_cons]
    change _ + edgeListDistance S f ((y :: rest) ++ [a, b]) = _
    rw [ih, add_assoc]
    rfl

/-- Lower bound on path distance via the minimum edge weight `d_min`: any walk of `m` edges has
distance at least `m • d_min`. -/
theorem nsmul_minEdgeWeight_le_edgeListDistance {L W D : Type*} [Fintype L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (xs : List L) (hw : IsWalk S xs) :
    (xs.length - 1) • S.minEdgeWeight f ≤ edgeListDistance S f xs := by
  induction xs with
  | nil => simp [DistanceDomain.zero_eq_bot]
  | cons a tl ih =>
    cases tl with
    | nil => simp [DistanceDomain.zero_eq_bot]
    | cons b rest =>
      have hab : (S.edge a b).isSome := hw (a, b) (by simp)
      rcases Option.isSome_iff_exists.mp hab with ⟨w, hwab⟩
      have hmin : S.minEdgeWeight f ≤ f w := S.minEdgeWeight_le f hwab
      have htl : IsWalk S (b :: rest) := fun e he ↦ hw e (by simp [he])
      have hih := ih htl
      have hlen : (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 := by simp
      rw [hlen, succ_nsmul, edgeListDistance_cons_cons, hwab, add_comm]
      exact add_le_add hmin hih

/-- Every route with distance at most `d₂` has strictly fewer than `k` edges whenever
`d₂ < k • S.minEdgeWeight f`. -/
theorem Route.numEdges_lt_of_distance_le {L W D : Type*} [Fintype L] [DistanceDomain D]
    {S : SpatialModel L W} (f : W → D) {d₂ : D} {k : ℕ}
    (hk : d₂ < k • S.minEdgeWeight f) (τ : Route S) (hτ : τ.distance f ≤ d₂) :
    τ.numEdges < k := by
  by_contra hge
  push Not at hge
  have h1 : k • S.minEdgeWeight f ≤ τ.numEdges • S.minEdgeWeight f :=
    DistanceDomain.nsmul_le_nsmul_left (S.minEdgeWeight f) hge
  have h2 : τ.numEdges • S.minEdgeWeight f ≤ τ.distance f :=
    nsmul_minEdgeWeight_le_edgeListDistance S f τ.nodes τ.walk
  exact not_lt_of_ge (h1.trans (h2.trans hτ)) hk

/-! ### Finite Enumeration of Routes and Shortest-Path Distance -/

/-- Exact finite set of all valid location walks of length `n + 1` (`n` edges) starting at `l`. -/
def walksOfLen {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) : ℕ → L → Finset (List L)
  | 0, l => {[l]}
  | n + 1, l =>
    (S.outNeighbors l).biUnion fun l' ↦
      (walksOfLen S n l').image (l :: ·)

/-- Characterization of `walksOfLen`: a list lies in `walksOfLen S n l` iff it starts at `l`,
has length `n + 1`, and is a walk in `S`. -/
theorem mem_walksOfLen {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) :
    ∀ (n : ℕ) (l : L) (xs : List L),
      xs ∈ walksOfLen S n l ↔ xs.length = n + 1 ∧ xs.head? = some l ∧ IsWalk S xs
  | 0, l, xs => by
    simp only [walksOfLen, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, fun _ he ↦ by simp at he⟩
    · rintro ⟨hlen, hhead, _⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        cases tl with
        | nil => rw [hhead]
        | cons _ _ => simp at hlen
  | n + 1, l, xs => by
    simp only [walksOfLen, Finset.mem_biUnion, Finset.mem_image, SpatialModel.mem_outNeighbors]
    constructor
    · rintro ⟨l', hl', ys, hys, rfl⟩
      rcases (mem_walksOfLen S n l' ys).mp hys with ⟨hlen, hhead, hwalk⟩
      refine ⟨by simp [hlen], rfl, ?_⟩
      cases ys with
      | nil => simp at hhead
      | cons b rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        intro e he
        simp only [listEdges_cons_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hl'
        · exact hwalk e he'
    · rintro ⟨hlen, hhead, hwalk⟩
      cases xs with
      | nil => simp at hhead
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases tl with
        | nil => simp at hlen
        | cons b rest =>
          refine ⟨b, hwalk (a, b) (by simp), b :: rest, ?_, rfl⟩
          exact (mem_walksOfLen S n b (b :: rest)).mpr
            ⟨by simpa using hlen, rfl, fun e he ↦ hwalk e (by simp [he])⟩

/-- Upper bound on the number of walks of length `n` starting at `l`: at most `b ^ n` where
`b = S.maxOutDegree`. -/
theorem card_walksOfLen_le {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) :
    ∀ (n : ℕ) (l : L), (walksOfLen S n l).card ≤ S.maxOutDegree ^ n
  | 0, l => by simp [walksOfLen]
  | n + 1, l => by
    calc (walksOfLen S (n + 1) l).card
        ≤ ∑ l' ∈ S.outNeighbors l, ((walksOfLen S n l').image (l :: ·)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ l' ∈ S.outNeighbors l, S.maxOutDegree ^ n := by
          refine Finset.sum_le_sum fun l' _ ↦ ?_
          exact Finset.card_image_le.trans (card_walksOfLen_le S n l')
      _ = S.outDegree l * S.maxOutDegree ^ n := by
          simp [SpatialModel.outDegree]
      _ ≤ S.maxOutDegree * S.maxOutDegree ^ n :=
          Nat.mul_le_mul_right _ (S.outDegree_le_maxOutDegree l)
      _ = S.maxOutDegree ^ (n + 1) := by rw [pow_succ']

/-- All walks of at most `m` edges starting at `l`. -/
def walksOfLenLe {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) (m : ℕ) (l : L) : Finset (List L) :=
  (Finset.range (m + 1)).biUnion fun j ↦ walksOfLen S j l

/-- Total number of walks of at most `m` edges starting at `l` is bounded by `∑_{j=0}^m b^j`. -/
theorem card_walksOfLenLe_le {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) (m : ℕ) (l : L) :
    (walksOfLenLe S m l).card ≤ ∑ j ∈ Finset.range (m + 1), S.maxOutDegree ^ j := by
  calc (walksOfLenLe S m l).card
      ≤ ∑ j ∈ Finset.range (m + 1), (walksOfLen S j l).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (m + 1), S.maxOutDegree ^ j :=
        Finset.sum_le_sum fun j _ ↦ card_walksOfLen_le S j l

/-- Finite set of all edge-simple routes `Routes(S, l)` starting at `l` (`main.tex:666-667`). -/
def routesFrom {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) (l : L) : Finset (Route S) :=
  (walksOfLenLe S (Fintype.card L * Fintype.card L) l).attach.filterMap
    (fun x ↦
      if hne : x.1 ≠ [] then
        if hnd : (listEdges x.1).Nodup then
          some ⟨x.1, hne, by
            rcases Finset.mem_biUnion.mp x.2 with ⟨j, _, hj⟩
            exact ((mem_walksOfLen S j l x.1).mp hj).2.2, hnd⟩
        else none
      else none)
    (by
      intro a b c ha hb
      simp only [Option.mem_def] at ha hb
      split_ifs at ha hb
      apply Subtype.ext
      have h1 : a.1 = c.nodes := congrArg Route.nodes (Option.some.inj ha)
      have h2 : b.1 = c.nodes := congrArg Route.nodes (Option.some.inj hb)
      exact h1.trans h2.symm)

/-- A route `τ` belongs to `routesFrom S l` if and only if `τ.start = l`. -/
theorem mem_routesFrom {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) (l : L) (τ : Route S) :
    τ ∈ routesFrom S l ↔ τ.start = l := by
  constructor
  · intro h
    simp only [routesFrom, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨xs, hxs, hres⟩
    split_ifs at hres with hne hnd
    have hnodes : xs = τ.nodes := congrArg Route.nodes (Option.some.inj hres)
    rcases Finset.mem_biUnion.mp hxs with ⟨j, _, hj⟩
    have hhead := ((mem_walksOfLen S j l xs).mp hj).2.1
    cases xs with
    | nil => exact (hne rfl).elim
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hτ : τ.nodes = a :: tl := hnodes.symm
      simp [Route.start, hτ, hhead]
  · intro hstart
    simp only [routesFrom, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨τ.nodes, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨τ.numEdges, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le τ.numEdges_le_sq)
      · refine (mem_walksOfLen S τ.numEdges l τ.nodes).mpr ⟨?_, ?_, τ.walk⟩
        · cases h : τ.nodes with
          | nil => exact (τ.nonempty h).elim
          | cons a tl => simp [Route.numEdges, h]
        · cases h : τ.nodes with
          | nil => exact (τ.nonempty h).elim
          | cons a tl =>
            simp only [Route.start, h, List.head_cons] at hstart
            simp [hstart]
    · simp [τ.nonempty, τ.edgesNodup]

/-- The singleton route `[l]` belongs to `routesFrom S l`. -/
theorem singleton_mem_routesFrom {L W : Type*} [Fintype L] [DecidableEq L]
    (S : SpatialModel L W) (l : L) :
    Route.singleton S l ∈ routesFrom S l :=
  (mem_routesFrom S l _).mpr rfl

/-- Shortest-path distance `d^f_S[l₁, l₂]` between locations `l₁` and `l₂` in `S`
(`main.tex:701-706`), returning `⊤` when `l₂` is unreachable from `l₁`. -/
def SpatialModel.shortestDistance {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (l₁ l₂ : L) : D :=
  (routesFrom S l₁).inf fun τ ↦
    (Finset.univ : Finset (Fin τ.nodes.length)).inf fun i ↦
      if τ.nodes[i] = l₂ then τ.prefixDistance f i else ⊤

/-- The shortest distance from any location to itself is `⊥` (`0`). -/
@[simp]
theorem SpatialModel.shortestDistance_self {L W D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (S : SpatialModel L W) (f : W → D) (l : L) :
    S.shortestDistance f l l = ⊥ := by
  apply le_bot_iff.mp
  refine (Finset.inf_le (singleton_mem_routesFrom S l)).trans ?_
  have h0 : (⟨0, by simp⟩ : Fin (Route.singleton S l).nodes.length) ∈ Finset.univ :=
    Finset.mem_univ _
  refine (Finset.inf_le h0).trans ?_
  simp

/-! ### Depth-Limited Simple-Path Enumeration (Proposition `lemma:depth-lim-reach`) -/

/-- Exact depth-limited simple-path enumerator exploring simple walks from `cur` with remaining
edge budget `rem`, accumulated visited set `visited`, and accumulated distance `curDist ≤ d₂`,
matching the depth-limited DFS described in `main.tex:1296-1311`. -/
def dfsSimplePaths {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) :
    ℕ → L → List L → D → Finset (List L)
  | 0, cur, _, curDist =>
    if curDist ≤ d₂ then {[cur]} else ∅
  | rem + 1, cur, visited, curDist =>
    if curDist ≤ d₂ then
      insert [cur] <|
        (S.outNeighbors cur).biUnion fun nxt ↦
          if nxt ∈ visited then ∅
          else
            match S.edge cur nxt with
            | some w =>
              (dfsSimplePaths S f d₂ rem nxt (nxt :: visited) (curDist + f w)).image (cur :: ·)
            | none => ∅
    else ∅

/-- Recursive call / node-visit count of `dfsSimplePaths` starting from `cur` with edge budget
`rem`. -/
def dfsVisits {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) :
    ℕ → L → List L → D → ℕ
  | 0, _, _, _ => 1
  | rem + 1, cur, visited, curDist =>
    if curDist ≤ d₂ then
      1 + ∑ nxt ∈ S.outNeighbors cur,
        if nxt ∈ visited then 0
        else
          match S.edge cur nxt with
          | some w => dfsVisits S f d₂ rem nxt (nxt :: visited) (curDist + f w)
          | none => 0
    else 1

/-- Every path returned by `dfsSimplePaths` is a simple walk starting at `cur`, avoiding
`visited \ {cur}`, of length at most `rem + 1`, and with `curDist + d^f(xs) ≤ d₂`. -/
theorem mem_dfsSimplePaths_iff {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) :
    ∀ (rem : ℕ) (cur : L) (visited : List L) (curDist : D) (xs : List L),
      cur ∈ visited →
      (xs ∈ dfsSimplePaths S f d₂ rem cur visited curDist ↔
        xs.head? = some cur ∧ xs.length ≤ rem + 1 ∧ IsWalk S xs ∧ xs.Nodup ∧
        (∀ x ∈ xs.tail, x ∉ visited) ∧ curDist + edgeListDistance S f xs ≤ d₂)
  | 0, cur, visited, curDist, xs, _ => by
    simp only [dfsSimplePaths]
    by_cases hle : curDist ≤ d₂
    · simp only [hle, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨rfl, le_rfl, fun _ he ↦ by simp at he, List.nodup_singleton cur, ?_, ?_⟩
        · simp
        · simpa [DistanceDomain.zero_eq_bot.symm] using hle
      · rintro ⟨hhead, hlen, _, _, _, _⟩
        cases xs with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          cases tl with
          | nil => rw [hhead]
          | cons _ _ => simp at hlen
    · simp only [hle, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨_, _, _, _, _, hdist⟩
      exact hle ((DistanceDomain.le_add_right curDist _).trans hdist)
  | rem + 1, cur, visited, curDist, xs, hcur => by
    simp only [dfsSimplePaths]
    by_cases hle : curDist ≤ d₂
    · simp only [hle, ↓reduceIte, Finset.mem_insert, Finset.mem_biUnion,
        SpatialModel.mem_outNeighbors]
      constructor
      · rintro (rfl | ⟨nxt, hnxt, hmem⟩)
        · refine ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), fun _ he ↦ by simp at he,
            List.nodup_singleton cur, ?_, ?_⟩
          · simp
          · simpa [DistanceDomain.zero_eq_bot.symm] using hle
        · split_ifs at hmem with hvis
          · simp at hmem
          · cases hedge : S.edge cur nxt with
            | none => simp [hedge] at hmem
            | some w =>
              simp only [hedge, Finset.mem_image] at hmem
              rcases hmem with ⟨ys, hys, rfl⟩
              have hrec := (mem_dfsSimplePaths_iff S f d₂ rem nxt (nxt :: visited)
                (curDist + f w) ys (List.mem_cons_self ..)).mp hys
              rcases hrec with ⟨hhead, hlen, hwalk, hnd, havoid, hdist⟩
              cases ys with
              | nil => simp at hhead
              | cons b rest =>
                simp only [List.head?_cons, Option.some.injEq] at hhead
                subst hhead
                refine ⟨rfl, Nat.succ_le_succ hlen, ?_, ?_, ?_, ?_⟩
                · intro e he
                  simp only [listEdges_cons_cons, List.mem_cons] at he
                  rcases he with rfl | he'
                  · simp [hedge]
                  · exact hwalk e he'
                · rw [List.nodup_cons]
                  refine ⟨?_, hnd⟩
                  intro hmemcur
                  simp only [List.mem_cons] at hmemcur
                  rcases hmemcur with rfl | hrest
                  · exact hvis hcur
                  · exact havoid cur hrest (List.mem_cons_of_mem b hcur)
                · intro x hx
                  simp only [List.tail_cons, List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · exact hvis
                  · exact fun hxv ↦ havoid x hx' (List.mem_cons_of_mem b hxv)
                · simpa [edgeListDistance_cons_cons, hedge, add_assoc] using hdist
      · rintro ⟨hhead, hlen, hwalk, hnd, havoid, hdist⟩
        cases xs with
        | nil => simp at hhead
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => exact Or.inl rfl
          | cons b rest =>
            right
            have hab : (S.edge a b).isSome := hwalk (a, b) (by simp)
            rcases Option.isSome_iff_exists.mp hab with ⟨w, hw⟩
            have hb_not_vis : b ∉ visited := havoid b (by simp)
            refine ⟨b, hab, ?_⟩
            simp only [hb_not_vis, ↓reduceIte, hw, Finset.mem_image]
            refine ⟨b :: rest, ?_, rfl⟩
            refine (mem_dfsSimplePaths_iff S f d₂ rem b (b :: visited)
              (curDist + f w) (b :: rest) (List.mem_cons_self ..)).mpr ?_
            refine ⟨rfl, Nat.le_of_succ_le_succ hlen, fun e he ↦ hwalk e (by simp [he]),
              (List.nodup_cons.mp hnd).2, ?_, ?_⟩
            · intro x hx
              simp only [List.tail_cons] at hx
              simp only [List.mem_cons, not_or]
              refine ⟨?_, havoid x (by simp [hx])⟩
              intro hxb
              subst hxb
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx
            · simpa [edgeListDistance_cons_cons, hw, add_assoc] using hdist
    · simp only [hle, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨_, _, _, _, _, hdist⟩
      exact hle ((DistanceDomain.le_add_right curDist _).trans hdist)

/-- Exact characterization of depth-limited simple-path enumeration at depth budget `k - 1`
(`d₂ < k • S.minEdgeWeight f`): `dfsSimplePaths S f d₂ (k - 1) l [l] ⊥` enumerates every simple
walk from `l` of distance at most `d₂`. -/
theorem mem_dfsSimplePaths_complete {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) {d₂ : D} {k : ℕ}
    (hk : d₂ < k • S.minEdgeWeight f) (l : L) (xs : List L) :
    xs ∈ dfsSimplePaths S f d₂ (k - 1) l [l] ⊥ ↔
      xs.head? = some l ∧ IsWalk S xs ∧ xs.Nodup ∧ edgeListDistance S f xs ≤ d₂ := by
  rw [mem_dfsSimplePaths_iff S f d₂ (k - 1) l [l] ⊥ xs (List.mem_cons_self ..)]
  have hbot : (⊥ : D) + edgeListDistance S f xs = edgeListDistance S f xs := by
    rw [← DistanceDomain.zero_eq_bot, zero_add]
  rw [hbot]
  constructor
  · rintro ⟨hhead, _, hwalk, hnd, _, hdist⟩
    exact ⟨hhead, hwalk, hnd, hdist⟩
  · rintro ⟨hhead, hwalk, hnd, hdist⟩
    have hne : xs ≠ [] := by
      intro h; subst h; simp at hhead
    have hlt : xs.length - 1 < k := by
      by_contra hge
      push Not at hge
      have h1 := DistanceDomain.nsmul_le_nsmul_left (S.minEdgeWeight f) hge
      have h2 := nsmul_minEdgeWeight_le_edgeListDistance S f xs hwalk
      exact not_lt_of_ge (h1.trans (h2.trans hdist)) hk
    have hlen : xs.length ≤ (k - 1) + 1 := by
      cases xs with
      | nil => exact (hne rfl).elim
      | cons _ _ => omega
    have havoid : ∀ x ∈ xs.tail, x ∉ ([l] : List L) := by
      cases xs with
      | nil => exact (hne rfl).elim
      | cons a tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        intro x hx hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact (List.nodup_cons.mp hnd).1 hx
    exact ⟨hhead, hlen, hwalk, hnd, havoid, hdist⟩

/-- Exact upper bound on the number of recursive DFS calls of `dfsSimplePaths` at budget `rem`:
at most `∑_{j=0}^{rem} b^j` where `b = S.maxOutDegree`. -/
theorem dfsVisits_le_sum_pow {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) :
    ∀ (rem : ℕ) (cur : L) (visited : List L) (curDist : D),
      dfsVisits S f d₂ rem cur visited curDist ≤
        ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j
  | 0, _, _, _ => by simp [dfsVisits]
  | rem + 1, cur, visited, curDist => by
    simp only [dfsVisits]
    split_ifs with hle
    · have hsum :
          (∑ nxt ∈ S.outNeighbors cur,
            if nxt ∈ visited then 0
            else match S.edge cur nxt with
              | some w => dfsVisits S f d₂ rem nxt (nxt :: visited) (curDist + f w)
              | none => 0) ≤
          ∑ _nxt ∈ S.outNeighbors cur,
            ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j := by
        refine Finset.sum_le_sum fun nxt _ ↦ ?_
        split_ifs
        · exact Nat.zero_le _
        · cases S.edge cur nxt with
          | none => exact Nat.zero_le _
          | some w => exact dfsVisits_le_sum_pow S f d₂ rem nxt (nxt :: visited) (curDist + f w)
      have hgeom :
          1 + S.maxOutDegree * ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j =
            ∑ j ∈ Finset.range (rem + 2), S.maxOutDegree ^ j := by
        symm
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
      calc 1 + ∑ nxt ∈ S.outNeighbors cur,
            (if nxt ∈ visited then 0
            else match S.edge cur nxt with
              | some w => dfsVisits S f d₂ rem nxt (nxt :: visited) (curDist + f w)
              | none => 0)
          ≤ 1 + S.outDegree cur * ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j := by
            have hconst :
                (∑ _nxt ∈ S.outNeighbors cur,
                  ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j) =
                S.outDegree cur * ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j := by
              simp [SpatialModel.outDegree]
            linarith
        _ ≤ 1 + S.maxOutDegree * ∑ j ∈ Finset.range (rem + 1), S.maxOutDegree ^ j := by
            gcongr
            exact S.outDegree_le_maxOutDegree cur
        _ = ∑ j ∈ Finset.range (rem + 2), S.maxOutDegree ^ j := hgeom
    · have h0 : 1 = S.maxOutDegree ^ 0 := by simp
      calc 1 = S.maxOutDegree ^ 0 := h0
        _ ≤ ∑ j ∈ Finset.range (rem + 2), S.maxOutDegree ^ j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- Geometric series bound: for `b ≥ 2`, `∑_{j=0}^{k} b^j ≤ 2 * b^k`. -/
theorem sum_range_pow_le_two_mul_pow {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), b ^ j ≤ 2 * b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_range_pow_le_two_mul_pow hb k
    have hmul : 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hb
    rw [pow_succ']
    omega

/-- **Proposition `lemma:depth-lim-reach` (repaired, `main.tex:1301-1311`)**:
Given a spatial model `S`, distance function `f : W → D`, upper threshold `d₂`, and depth cutoff
`k` satisfying `d₂ < k • S.minEdgeWeight f`, `dfsSimplePaths S f d₂ (k - 1) l [l] ⊥` enumerates
exactly all simple walks from `l` of distance at most `d₂`, and both the number of enumerated
simple paths and the total DFS recursive call count are bounded by `2 * b ^ k` (i.e., `O(b^k)`
where `b = S.maxOutDegree ≥ 2`). -/
theorem prop_depth_lim_reach_repaired {L W D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (S : SpatialModel L W) (f : W → D) {d₂ : D} {k : ℕ}
    (hk : d₂ < k • S.minEdgeWeight f) (hb : 2 ≤ S.maxOutDegree) (l : L) :
    (∀ xs : List L,
      xs ∈ dfsSimplePaths S f d₂ (k - 1) l [l] ⊥ ↔
        xs.head? = some l ∧ IsWalk S xs ∧ xs.Nodup ∧ edgeListDistance S f xs ≤ d₂) ∧
    (dfsSimplePaths S f d₂ (k - 1) l [l] ⊥).card ≤ 2 * S.maxOutDegree ^ k ∧
    dfsVisits S f d₂ (k - 1) l [l] ⊥ ≤ 2 * S.maxOutDegree ^ k := by
  have hcomp := mem_dfsSimplePaths_complete S f hk l
  have hcard_le : (dfsSimplePaths S f d₂ (k - 1) l [l] ⊥).card ≤
      (walksOfLenLe S (k - 1) l).card := by
    refine Finset.card_le_card fun xs hxs ↦ ?_
    have hspec := (mem_dfsSimplePaths_iff S f d₂ (k - 1) l [l] ⊥ xs (List.mem_cons_self ..)).mp hxs
    rcases hspec with ⟨hhead, hlen, hwalk, _, _, _⟩
    refine Finset.mem_biUnion.mpr ⟨xs.length - 1, ?_, ?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · refine (mem_walksOfLen S (xs.length - 1) l xs).mpr ⟨?_, hhead, hwalk⟩
      cases xs with
      | nil => simp at hhead
      | cons _ _ => simp
  have hsum_le : ∑ j ∈ Finset.range (k - 1 + 1), S.maxOutDegree ^ j ≤
      2 * S.maxOutDegree ^ k := by
    have h1 := sum_range_pow_le_two_mul_pow hb (k - 1)
    have hpow : S.maxOutDegree ^ (k - 1) ≤ S.maxOutDegree ^ k :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
    omega
  refine ⟨hcomp, ?_, ?_⟩
  · exact hcard_le.trans ((card_walksOfLenLe_le S (k - 1) l).trans hsum_le)
  · exact (dfsVisits_le_sum_pow S f d₂ (k - 1) l [l] ⊥).trans hsum_le

/-! ### Counterexample to the Literal `O(b^{d_min})` Bound (`main.tex:1310`) -/

/-- Vertices of a complete `b`-ary rooted tree of depth `m`, represented as branching paths
`path : List (Fin b)` of length at most `m`. -/
@[ext]
structure KaryTreeNode (b m : ℕ) where
  /-- Branching sequence from the root to this node. -/
  path : List (Fin b)
  /-- Depth bound `path.length ≤ m`. -/
  length_le : path.length ≤ m
  deriving DecidableEq

namespace KaryTreeNode

/-- Equivalence with the finite sigma type `Σ d : Fin (m + 1), Fin d.val → Fin b`. -/
def toSigmaEquiv (b m : ℕ) :
    KaryTreeNode b m ≃ Σ d : Fin (m + 1), Fin d.val → Fin b where
  toFun n := ⟨⟨n.path.length, Nat.lt_succ_of_le n.length_le⟩, fun i ↦ n.path[i]⟩
  invFun s := ⟨List.ofFn s.2, by simpa using Nat.le_of_lt_succ s.1.isLt⟩
  left_inv n := by
    ext
    simp
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, f⟩
    dsimp only
    have hlen : (List.ofFn f).length = k := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_
    refine Function.hfunext (congrArg Fin hlen) ?_
    intro i₁ i₂ hi
    have hval : i₁.val = i₂.val :=
      congrArg (fun x : Σ n : ℕ, Fin n ↦ x.2.val)
        (Sigma.ext hlen hi : (⟨(List.ofFn f).length, i₁⟩ : Σ n : ℕ, Fin n) = ⟨k, i₂⟩)
    have hfi : (List.ofFn f)[i₁.val] = f i₂ := by
      rw [List.getElem_ofFn]
      exact congrArg f (Fin.ext hval)
    exact heq_of_eq hfi

instance (b m : ℕ) : Fintype (KaryTreeNode b m) :=
  Fintype.ofEquiv _ (toSigmaEquiv b m).symm

/-- Root vertex of the complete `b`-ary tree. -/
def root (b m : ℕ) : KaryTreeNode b m :=
  ⟨[], Nat.zero_le m⟩

/-- Directed edge predicate in the complete `b`-ary tree: `v` extends `u`'s path by one child
symbol `c : Fin b`. -/
def isChild {b m : ℕ} (u v : KaryTreeNode b m) : Prop :=
  ∃ c : Fin b, v.path = u.path ++ [c]

instance {b m : ℕ} (u v : KaryTreeNode b m) : Decidable (isChild u v) :=
  decidable_of_iff (∃ c : Fin b, v.path = u.path ++ [c]) (by unfold isChild; rfl)

/-- Unit-weighted spatial model on the complete `b`-ary tree of depth `m`. -/
def spatialModel (b m : ℕ) : SpatialModel (KaryTreeNode b m) Unit where
  edge u v := if isChild u v then some () else none

/-- Prefix node of `xs : List (Fin b)` (with `xs.length ≤ m`) at depth `d`. -/
def takeNode {b m : ℕ} (xs : List (Fin b)) (hxs : xs.length ≤ m) (d : ℕ) : KaryTreeNode b m :=
  ⟨xs.take d, by rw [List.length_take]; exact (Nat.min_le_right d xs.length).trans hxs⟩

/-- Root-to-leaf location sequence corresponding to `g : Fin m → Fin b`. -/
def leafPath {b m : ℕ} (g : Fin m → Fin b) : List (KaryTreeNode b m) :=
  (List.range (m + 1)).map fun d ↦ takeNode (List.ofFn g) (by simp) d

/-- Every `leafPath g` starts at `root b m`. -/
theorem leafPath_head? {b m : ℕ} (g : Fin m → Fin b) :
    (leafPath g).head? = some (root b m) := by
  simp [leafPath, List.range_succ_eq_map, takeNode, root]

/-- Distinct branching functions `g₁ ≠ g₂` yield distinct `leafPath`s. -/
theorem leafPath_injective (b m : ℕ) : Function.Injective (@leafPath b m) := by
  intro g₁ g₂ heq
  have hlast : (leafPath g₁)[m]'(by simp [leafPath]) = (leafPath g₂)[m]'(by simp [leafPath]) := by
    simp [heq]
  have hpath := congrArg KaryTreeNode.path hlast
  simp only [leafPath, List.getElem_map, List.getElem_range, takeNode] at hpath
  have hof : List.ofFn g₁ = List.ofFn g₂ := by
    simpa [List.take_of_length_le] using hpath
  exact List.ofFn_injective hof

/-- Auxiliary lemma: suffix slices of `xs.take d` for `d = s, s+1, ..., xs.length` form a
simple walk of distance `xs.length - s`. -/
private theorem takeSlice_props {b m : ℕ} (xs : List (Fin b)) (hxs : xs.length ≤ m) :
    ∀ (r s : ℕ), s + r = xs.length →
      let ws := (List.range (r + 1)).map fun j ↦ takeNode xs hxs (s + j)
      IsWalk (spatialModel b m) ws ∧
      ws.Nodup ∧
      edgeListDistance (spatialModel b m) (fun _ : Unit ↦ (1 : ENat)) ws = (r : ENat)
  | 0, s, _ => by
    simp [IsWalk]
  | r + 1, s, hsr => by
    have hrec := takeSlice_props xs hxs r (s + 1) (by omega)
    have hcons :
        (List.range (r + 2)).map (fun j ↦ takeNode xs hxs (s + j)) =
        takeNode xs hxs s ::
          (List.range (r + 1)).map (fun j ↦ takeNode xs hxs ((s + 1) + j)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      change takeNode xs hxs (s + (j + 1)) = takeNode xs hxs (s + 1 + j)
      congr 1
      omega
    have htail :
        (List.range (r + 1)).map (fun j ↦ takeNode xs hxs ((s + 1) + j)) =
        takeNode xs hxs (s + 1) ::
          ((List.range r).map fun j ↦ takeNode xs hxs ((s + 1) + (j + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have hlt : s < xs.length := by omega
    have hchild : isChild (takeNode xs hxs s) (takeNode xs hxs (s + 1)) := by
      refine ⟨xs[s]'hlt, ?_⟩
      change xs.take (s + 1) = xs.take s ++ [xs[s]'hlt]
      exact List.take_succ_eq_append_getElem hlt
    rw [hcons]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rw [htail] at he
      simp only [listEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · simp [spatialModel, hchild]
      · rw [← htail] at he'
        exact hrec.1 e he'
    · rw [List.nodup_cons]
      refine ⟨?_, hrec.2.1⟩
      intro hmem
      simp only [List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨j, hj, hjeq⟩
      have hlen := congrArg (fun n : KaryTreeNode b m ↦ n.path.length) hjeq
      simp only [takeNode, List.length_take] at hlen
      omega
    · rw [htail, edgeListDistance_cons_cons, ← htail, hrec.2.2]
      simp only [spatialModel, hchild, ↓reduceIte]
      rw [← ENat.natCast_one, ← ENat.natCast_add, Nat.add_comm 1 r]

/-- Every `leafPath g` is a simple walk of distance `m` in `spatialModel b m`. -/
theorem leafPath_props {b m : ℕ} (g : Fin m → Fin b) :
    IsWalk (spatialModel b m) (leafPath g) ∧
    (leafPath g).Nodup ∧
    edgeListDistance (spatialModel b m) (fun _ : Unit ↦ (1 : ENat)) (leafPath g) = (m : ENat) := by
  have h := takeSlice_props (b := b) (m := m) (List.ofFn g) (by simp) m 0 (by simp)
  simpa [leafPath] using h

/-- Every vertex in `spatialModel b m` has out-degree at most `b`. -/
theorem maxOutDegree_le (b m : ℕ) : (spatialModel b m).maxOutDegree ≤ b := by
  refine Finset.sup_le fun u _ ↦ ?_
  by_cases hu : u.path.length < m
  · let mkChild : Fin b → KaryTreeNode b m := fun c ↦
      ⟨u.path ++ [c], by simp; omega⟩
    have hsub : (spatialModel b m).outNeighbors u ⊆ Finset.univ.image mkChild := by
      intro v hv
      simp only [SpatialModel.mem_outNeighbors, spatialModel] at hv
      have hch : isChild u v := by
        by_contra hnc
        simp [hnc] at hv
      rcases hch with ⟨c, hc⟩
      refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
      ext
      simp [mkChild, hc]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hemp : (spatialModel b m).outNeighbors u = ∅ := by
      ext v
      simp only [SpatialModel.mem_outNeighbors, spatialModel, Finset.notMem_empty, iff_false]
      have hnc : ¬ isChild u v := by
        rintro ⟨c, hc⟩
        have hvlen := v.length_le
        have hlen := congrArg List.length hc
        simp at hlen
        omega
      simp [hnc]
    simp [SpatialModel.outDegree, hemp]

/-- For `b ≥ 1` and `m ≥ 1`, `spatialModel b m` has `minEdgeWeight = 1` under the unit hop
distance function. -/
theorem minEdgeWeight_eq_one {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) :
    (spatialModel b m).minEdgeWeight (fun _ : Unit ↦ (1 : ENat)) = 1 := by
  apply le_antisymm
  · let u := root b m
    let v : KaryTreeNode b m := ⟨[⟨0, by omega⟩], by simp; omega⟩
    have hch : isChild u v := ⟨⟨0, by omega⟩, rfl⟩
    exact (spatialModel b m).minEdgeWeight_le (fun _ : Unit ↦ (1 : ENat))
      (show (spatialModel b m).edge u v = some () by simp [spatialModel, hch])
  · refine Finset.le_inf fun p _ ↦ ?_
    cases hp : (spatialModel b m).edge p.1 p.2 with
    | none => exact le_top
    | some _ => exact le_rfl

end KaryTreeNode

/-- **Counterexample to the literal `O(b^{d_min})` bound in Proposition `lemma:depth-lim-reach`
(`main.tex:1310`)**:
For any branching factor `b ≥ 2` and any constant `C : ℕ`, there exists a finite spatial model `S`
over `ENat` with unit hop weights (`d_min = 1`), maximum out-degree `≤ b`, and distance bound
`d₂ : ℕ` (`k = d₂ + 1`) such that the number of simple paths from the root with distance `≤ d₂`
strictly exceeds `C * b ^ d_min.toNat`. -/
theorem prop_depth_lim_reach_literal_counterexample {b : ℕ} (hb : 2 ≤ b) (C : ℕ) :
    ∃ (m : ℕ) (_ : 1 ≤ m),
      let S := KaryTreeNode.spatialModel b m
      let f : Unit → ENat := fun _ ↦ 1
      S.maxOutDegree ≤ b ∧
      S.minEdgeWeight f = 1 ∧
      C * b ^ (S.minEdgeWeight f).toNat <
        (dfsSimplePaths S f (m : ENat) m (KaryTreeNode.root b m)
          [KaryTreeNode.root b m] ⊥).card := by
  let m := C * b + 1
  refine ⟨m, by omega, ?_, ?_, ?_⟩
  · exact KaryTreeNode.maxOutDegree_le b m
  · exact KaryTreeNode.minEdgeWeight_eq_one (by omega) (by omega)
  · have hmin : (KaryTreeNode.spatialModel b m).minEdgeWeight (fun _ : Unit ↦ (1 : ENat)) = 1 :=
      KaryTreeNode.minEdgeWeight_eq_one (by omega) (by omega)
    rw [hmin, ENat.toNat_one, pow_one]
    have hlt : (m : ENat) < (m + 1) • (1 : ENat) := by
      simp only [nsmul_eq_mul, mul_one]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)
    have hsub :
        (Finset.univ : Finset (Fin m → Fin b)).image KaryTreeNode.leafPath ⊆
          dfsSimplePaths (KaryTreeNode.spatialModel b m) (fun _ : Unit ↦ (1 : ENat)) (m : ENat)
            m (KaryTreeNode.root b m) [KaryTreeNode.root b m] ⊥ := by
      intro xs hxs
      rcases Finset.mem_image.mp hxs with ⟨g, _, rfl⟩
      have hcomp := mem_dfsSimplePaths_complete (KaryTreeNode.spatialModel b m)
        (fun _ : Unit ↦ (1 : ENat)) (d₂ := (m : ENat)) (k := m + 1) (by simpa [hmin] using hlt)
        (KaryTreeNode.root b m) (KaryTreeNode.leafPath g)
      have hprops := KaryTreeNode.leafPath_props g
      exact hcomp.mpr ⟨KaryTreeNode.leafPath_head? g, hprops.1, hprops.2.1, hprops.2.2.le⟩
    have hcard_img :
        ((Finset.univ : Finset (Fin m → Fin b)).image KaryTreeNode.leafPath).card = b ^ m := by
      rw [Finset.card_image_of_injective _ (KaryTreeNode.leafPath_injective b m)]
      simp
    have hpow : C * b < b ^ m := by
      have hlin : m < 2 ^ m := Nat.lt_two_pow_self
      have hbase : 2 ^ m ≤ b ^ m := Nat.pow_le_pow_left hb m
      omega
    calc C * b < b ^ m := hpow
      _ = ((Finset.univ : Finset (Fin m → Fin b)).image KaryTreeNode.leafPath).card :=
          hcard_img.symm
      _ ≤ (dfsSimplePaths (KaryTreeNode.spatialModel b m) (fun _ : Unit ↦ (1 : ENat)) (m : ENat)
            m (KaryTreeNode.root b m) [KaryTreeNode.root b m] ⊥).card :=
          Finset.card_le_card hsub

end Papers.arxiv_2503_21906

end
