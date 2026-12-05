module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kévin Perrot, Sylvain Sené, Léah Tapin,
   "Creation of fixed points in block-parallel Boolean automata networks", arXiv:2505.15499,
   https://arxiv.org/abs/2505.15499. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Cycle
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions for Block-Parallel Boolean Automata Networks

This module formalizes Section 2 (`s:def`) and the background facts of Section 3 (`s:art`) of
K. Perrot, S. Sené, and L. Tapin, *Creation of fixed points in block-parallel Boolean automata
networks* (`arXiv:2505.15499`).

## Main definitions

- `Papers.arxiv_2505_15499.Config` and `Papers.arxiv_2505_15499.BAN`: configuration space
  `Fin n → Bool` and Boolean automata networks of size `n`.
- `Papers.arxiv_2505_15499.interactionGraph`: the interaction digraph `G_f : Digraph (Fin n)`
  recording essential variable dependencies.
- `Papers.arxiv_2505_15499.inDegree`, `HasInDegreeOne`, `IsPositiveArc`, `HasOnlyPositiveArcs`,
  `IsDirectedCycle`, `cycleCount`, and `componentCount`.
- `Papers.arxiv_2505_15499.posCycleBAN`, `posCycleDigraph`, and `negCycleBAN`: canonical
  positive and negative cycle BANs `f^{n+}` and `f^{n-}`.
- `Papers.arxiv_2505_15499.blockUpdate`, `applyBlocks`, `BlockSequentialSchedule`,
  `blockSeqDynamics`, `BlockParallelSchedule`, `BlockParallelSchedule.sequentialize`,
  `blockParSubstep`, and `blockParDynamics`.

## Main results

- `interactionGraph_posCycleBAN`: the interaction graph of `f^{n+}` is `C^{n+}`.
- `fixedPoints_subset_blockParDynamics`: every parallel fixed point remains a fixed point under any
  block-parallel update schedule.
- `fixedPoints_blockSeqDynamics`: Robert's fixed-point invariance under block-sequential schedules.
- `card_fixedPoints_posCycleBAN` and `fixedPoints_negCycleBAN_eq_empty`: parallel fixed points of
  canonical positive and negative cycles for `n > 0`.
-/

public section

namespace Papers.arxiv_2505_15499

/-! ### Boolean automata networks and interaction graphs -/

/-- A configuration of a Boolean automata network of size `n`. -/
abbrev Config (n : ℕ) := Fin n → Bool

/-- A Boolean automata network (BAN) of size `n`: a map `f : {0, 1}^n → {0, 1}^n` grouping its
`n` local Boolean functions `f_i(x) = f x i`. -/
abbrev BAN (n : ℕ) := Config n → Config n

/-- The interaction graph `G_f` of a BAN `f`: there is a directed arc `(i, j)` whenever `i` is an
essential variable of the local function `f_j`, i.e., flipping coordinate `i` changes `f x j` for
some configuration `x`. -/
def interactionGraph {n : ℕ} (f : BAN n) : Digraph (Fin n) where
  Adj i j := ∃ x : Config n, f x j ≠ f (Function.update x i (!x i)) j

/-- Characterization of adjacency in `interactionGraph f` via essential variables. -/
theorem interactionGraph_adj_iff {n : ℕ} (f : BAN n) (i j : Fin n) :
    (interactionGraph f).Adj i j ↔ ∃ x : Config n, f x j ≠ f (Function.update x i (!x i)) j := by
  rfl

/-- Equivalent characterization of adjacency in `interactionGraph f` via a pair of configurations
differing only at coordinate `i`. -/
theorem interactionGraph_adj_iff_exists_pair {n : ℕ} (f : BAN n) (i j : Fin n) :
    (interactionGraph f).Adj i j ↔
      ∃ x y : Config n, (∀ k : Fin n, k ≠ i → x k = y k) ∧ f x j ≠ f y j := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, Function.update x i (!x i), fun k hk ↦ ?_, hx⟩
    simp [Function.update_of_ne hk]
  · rintro ⟨x, y, hxy, hne⟩
    have hxi : x i ≠ y i := by
      intro heq
      apply hne
      have : x = y := funext fun k ↦ by
        by_cases hk : k = i
        · exact hk ▸ heq
        · exact hxy k hk
      rw [this]
    have hy : y = Function.update x i (!x i) := funext fun k ↦ by
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self]
        cases hx : x k <;> cases hyk : y k <;> simp_all
      · simp [Function.update_of_ne hk, hxy k hk]
    exact ⟨x, hy ▸ hne⟩

/-- The in-degree of vertex `v` in a digraph `D` on `Fin n`. -/
noncomputable def inDegree {n : ℕ} (D : Digraph (Fin n)) (v : Fin n) : ℕ :=
  Nat.card { u : Fin n // D.Adj u v }

/-- Cardinality formula for `inDegree`. -/
theorem inDegree_eq_card {n : ℕ} (D : Digraph (Fin n)) (v : Fin n) :
    inDegree D v = Nat.card { u : Fin n // D.Adj u v } := by
  rfl

/-- A digraph on `Fin n` has in-degree one if every vertex has in-degree `1`. -/
def HasInDegreeOne {n : ℕ} (D : Digraph (Fin n)) : Prop :=
  ∀ v : Fin n, inDegree D v = 1

/-- Characterization of `HasInDegreeOne` in terms of `inDegree`. -/
theorem hasInDegreeOne_iff {n : ℕ} (D : Digraph (Fin n)) :
    HasInDegreeOne D ↔ ∀ v : Fin n, inDegree D v = 1 := by
  rfl

/-- A digraph on `Fin n` has in-degree one iff every vertex has a unique in-neighbor. -/
theorem hasInDegreeOne_iff_existsUnique {n : ℕ} (D : Digraph (Fin n)) :
    HasInDegreeOne D ↔ ∀ v : Fin n, ∃! u : Fin n, D.Adj u v := by
  constructor
  · intro h v
    have hcard : Nat.card { u : Fin n // D.Adj u v } = 1 := h v
    rw [Nat.card_eq_one_iff_unique] at hcard
    obtain ⟨hsub, ⟨u, hu⟩⟩ := hcard
    exact ⟨u, hu, fun w hw ↦ congrArg Subtype.val (hsub.elim ⟨w, hw⟩ ⟨u, hu⟩)⟩
  · intro h v
    obtain ⟨u, hu, huniq⟩ := h v
    have : Unique { w : Fin n // D.Adj w v } :=
      ⟨⟨⟨u, hu⟩⟩, fun ⟨w, hw⟩ ↦ Subtype.ext (huniq w hw)⟩
    exact Nat.card_unique

/-- An arc `(i, j)` of `f` is positive if `f_j` is monotonically non-decreasing in coordinate `i`
(specifically, setting `x_i = false` gives a value `≤` setting `x_i = true`). -/
def IsPositiveArc {n : ℕ} (f : BAN n) (i j : Fin n) : Prop :=
  ∀ x : Config n, f (Function.update x i false) j ≤ f (Function.update x i true) j

/-- Characterization of `IsPositiveArc`. -/
theorem isPositiveArc_iff {n : ℕ} (f : BAN n) (i j : Fin n) :
    IsPositiveArc f i j ↔
      ∀ x : Config n, f (Function.update x i false) j ≤ f (Function.update x i true) j := by
  rfl

/-- A BAN `f` has only positive arcs if every arc in its interaction graph is positive. -/
def HasOnlyPositiveArcs {n : ℕ} (f : BAN n) : Prop :=
  ∀ i j : Fin n, (interactionGraph f).Adj i j → IsPositiveArc f i j

/-- Characterization of `HasOnlyPositiveArcs`. -/
theorem hasOnlyPositiveArcs_iff {n : ℕ} (f : BAN n) :
    HasOnlyPositiveArcs f ↔
      ∀ i j : Fin n, (interactionGraph f).Adj i j → IsPositiveArc f i j := by
  rfl

/-- A simple (elementary) directed cycle in a digraph `D`: a nonempty duplicate-free cyclic list of
vertices whose consecutive cyclic pairs are arcs of `D`. A singleton cycle `[v]` is a self-loop. -/
def IsDirectedCycle {V : Type*} (D : Digraph V) (c : Cycle V) : Prop :=
  c ≠ Cycle.nil ∧ c.Nodup ∧ c.Chain D.Adj

/-- Characterization of `IsDirectedCycle`. -/
theorem isDirectedCycle_iff {V : Type*} (D : Digraph V) (c : Cycle V) :
    IsDirectedCycle D c ↔ c ≠ Cycle.nil ∧ c.Nodup ∧ c.Chain D.Adj := by
  rfl

/-- The number of simple directed cycles in a digraph `D` on `Fin n`. -/
noncomputable def cycleCount {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  Nat.card { c : Cycle (Fin n) // IsDirectedCycle D c }

/-- Cardinality formula for `cycleCount`. -/
theorem cycleCount_eq_card {n : ℕ} (D : Digraph (Fin n)) :
    cycleCount D = Nat.card { c : Cycle (Fin n) // IsDirectedCycle D c } := by
  rfl

/-- The number of weakly connected components of a digraph `D` on `Fin n`. -/
noncomputable def componentCount {n : ℕ} (D : Digraph (Fin n)) : ℕ :=
  Nat.card D.toSimpleGraphInclusive.ConnectedComponent

/-- Cardinality formula for `componentCount`. -/
theorem componentCount_eq_card {n : ℕ} (D : Digraph (Fin n)) :
    componentCount D = Nat.card D.toSimpleGraphInclusive.ConnectedComponent := by
  rfl

/-! ### Canonical positive and negative cycles -/

/-- Cyclic predecessor `i - 1 mod n` on `Fin n`, with `0 - 1 mod n = n - 1`. -/
def predFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor of `0` is `n - 1`. -/
theorem predFin_zero {n : ℕ} (hn : 0 < n) :
    predFin (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  ext
  simp only [predFin, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)

/-- Cyclic predecessor of `i` when `0 < i.val` is `i - 1`. -/
theorem predFin_of_pos {n : ℕ} (i : Fin n) (hi : 0 < i.val) :
    predFin i = ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  ext
  simp only [predFin]
  have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Cyclic predecessor of `⟨x, hxn⟩ : Fin n` when `0 < x`. -/
theorem predFin_mk_pos {n x : ℕ} (hx : 0 < x) (hxn : x < n) :
    predFin (⟨x, hxn⟩ : Fin n) = ⟨x - 1, by omega⟩ :=
  predFin_of_pos ⟨x, hxn⟩ hx

/-- The canonical positive cycle BAN `f^{n+}` of size `n`, with local functions
`f^{n+}_i(x) = x_{(i - 1) mod n}`. -/
def posCycleBAN (n : ℕ) : BAN n :=
  fun x i ↦ x (predFin i)

/-- The canonical positive cycle digraph `C^{n+}` on `Fin n`, with arcs `(predFin j, j)`. -/
def posCycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := i = predFin j

/-- Evaluation of `posCycleBAN n` at configuration `x` and automaton `i`. -/
theorem posCycleBAN_apply {n : ℕ} (x : Config n) (i : Fin n) :
    posCycleBAN n x i = x (predFin i) := by
  rfl

/-- Characterization of adjacency in `posCycleDigraph n`. -/
theorem posCycleDigraph_adj_iff {n : ℕ} (i j : Fin n) :
    (posCycleDigraph n).Adj i j ↔ i = predFin j := by
  rfl

/-- The interaction graph of `f^{n+}` is `C^{n+}`. -/
theorem interactionGraph_posCycleBAN (n : ℕ) :
    interactionGraph (posCycleBAN n) = posCycleDigraph n := by
  ext i j
  simp only [interactionGraph_adj_iff, posCycleBAN, posCycleDigraph]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hne
    apply hx
    rw [Function.update_of_ne (Ne.symm hne)]
  · rintro rfl
    refine ⟨fun _ ↦ false, ?_⟩
    simp

/-- The canonical negative cycle BAN `f^{n-}` of size `n`: `f_0(x) = ¬x_{n-1}` and
`f_i(x) = x_{i-1}` for `i > 0`. -/
def negCycleBAN (n : ℕ) : BAN n :=
  fun x i ↦ if i.val = 0 then !x (predFin i) else x (predFin i)

/-- Evaluation of `negCycleBAN n` at configuration `x` and automaton `i`. -/
theorem negCycleBAN_apply {n : ℕ} (x : Config n) (i : Fin n) :
    negCycleBAN n x i = if i.val = 0 then !x (predFin i) else x (predFin i) := by
  rfl

/-- Every uniform configuration is a fixed point of `f^{n+}`. -/
theorem isFixedPt_posCycleBAN_const (n : ℕ) (b : Bool) :
    Function.IsFixedPt (posCycleBAN n) (fun _ ↦ b) := by
  rfl

/-- For `n > 0`, a configuration is a fixed point of `f^{n+}` iff it is constant. -/
theorem mem_fixedPoints_posCycleBAN_iff {n : ℕ} (hn : 0 < n) (x : Config n) :
    x ∈ Function.fixedPoints (posCycleBAN n) ↔ ∃ b : Bool, x = fun _ ↦ b := by
  constructor
  · intro hx
    refine ⟨x ⟨0, hn⟩, funext fun i ↦ ?_⟩
    have hstep : ∀ k (hk : k < n), x ⟨k, hk⟩ = x ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hfx := congrFun hx ⟨k + 1, hk⟩
        simp only [posCycleBAN, predFin_of_pos ⟨k + 1, hk⟩ (Nat.succ_pos k)] at hfx
        exact hfx.symm.trans (ih (Nat.lt_of_succ_lt hk))
    exact hstep i.val i.isLt
  · rintro ⟨b, rfl⟩
    exact isFixedPt_posCycleBAN_const n b

/-- For `n > 0`, the canonical positive cycle `f^{n+}` has exactly `2` fixed points in parallel
(the two uniform configurations `0^n` and `1^n`). -/
theorem card_fixedPoints_posCycleBAN {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints (posCycleBAN n)) = 2 := by
  let e : Bool ≃ Function.fixedPoints (posCycleBAN n) :=
    { toFun := fun b ↦ ⟨fun _ ↦ b, isFixedPt_posCycleBAN_const n b⟩
      invFun := fun x ↦ x.1 ⟨0, hn⟩
      left_inv := fun b ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        obtain ⟨b, rfl⟩ := (mem_fixedPoints_posCycleBAN_iff hn x).mp hx
        rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For `n > 0`, the negative cycle `f^{n-}` has no fixed points in parallel. -/
theorem fixedPoints_negCycleBAN_eq_empty {n : ℕ} (hn : 0 < n) :
    Function.fixedPoints (negCycleBAN n) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hstep : ∀ k (hk : k < n), x ⟨k, hk⟩ = x ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hfx := congrFun hx ⟨k + 1, hk⟩
      simp only [negCycleBAN, Nat.succ_ne_zero, ↓reduceIte,
        predFin_of_pos ⟨k + 1, hk⟩ (Nat.succ_pos k)] at hfx
      exact hfx.symm.trans (ih (Nat.lt_of_succ_lt hk))
  have h0 := congrFun hx ⟨0, hn⟩
  simp only [negCycleBAN, ↓reduceIte, predFin_zero hn] at h0
  rw [hstep (n - 1) (Nat.sub_lt hn Nat.one_pos)] at h0
  cases hx0 : x ⟨0, hn⟩ <;> simp [hx0] at h0

/-! ### Block updates, block-sequential schedules, and block-parallel schedules -/

/-- Synchronous update `f_W` of the automata in block `W` according to BAN `f`. -/
def blockUpdate {n : ℕ} (f : BAN n) (W : Finset (Fin n)) : BAN n :=
  fun x i ↦ if i ∈ W then f x i else x i

/-- On an updated automaton `i ∈ W`, `blockUpdate f W x i = f x i`. -/
@[simp]
theorem blockUpdate_apply_of_mem {n : ℕ} (f : BAN n) {W : Finset (Fin n)} (x : Config n)
    {i : Fin n} (hi : i ∈ W) :
    blockUpdate f W x i = f x i := by
  simp [blockUpdate, hi]

/-- On an automaton `i ∉ W`, `blockUpdate f W x i = x i`. -/
@[simp]
theorem blockUpdate_apply_of_notMem {n : ℕ} (f : BAN n) {W : Finset (Fin n)} (x : Config n)
    {i : Fin n} (hi : i ∉ W) :
    blockUpdate f W x i = x i := by
  simp [blockUpdate, hi]

/-- Applying a sequence of block updates `(W₁, ..., W_ℓ)` in order, computing
`f_{W_ℓ} ∘ ⋯ ∘ f_{W₁}`. -/
def applyBlocks {n : ℕ} (f : BAN n) : List (Finset (Fin n)) → BAN n
  | [] => id
  | W :: Ws => fun x ↦ applyBlocks f Ws (blockUpdate f W x)

@[simp]
theorem applyBlocks_nil {n : ℕ} (f : BAN n) (x : Config n) :
    applyBlocks f [] x = x := by
  rfl

@[simp]
theorem applyBlocks_cons {n : ℕ} (f : BAN n) (W : Finset (Fin n)) (Ws : List (Finset (Fin n)))
    (x : Config n) :
    applyBlocks f (W :: Ws) x = applyBlocks f Ws (blockUpdate f W x) := by
  rfl

/-- Appending sequences of blocks composes their dynamics in order. -/
theorem applyBlocks_append {n : ℕ} (f : BAN n) (Ws₁ Ws₂ : List (Finset (Fin n))) (x : Config n) :
    applyBlocks f (Ws₁ ++ Ws₂) x = applyBlocks f Ws₂ (applyBlocks f Ws₁ x) := by
  induction Ws₁ generalizing x with
  | nil => rfl
  | cons W Ws ih =>
    simp only [List.cons_append, applyBlocks_cons]
    exact ih (blockUpdate f W x)

/-- Updating a block leaves a parallel fixed point unchanged. -/
theorem isFixedPt_blockUpdate_of_isFixedPt {n : ℕ} {f : BAN n} {x : Config n}
    (hx : Function.IsFixedPt f x) (W : Finset (Fin n)) :
    Function.IsFixedPt (blockUpdate f W) x := by
  funext i
  simp only [blockUpdate]
  split_ifs
  · exact congrFun hx i
  · rfl

/-- Applying any sequence of block updates preserves parallel fixed points. -/
theorem isFixedPt_applyBlocks_of_isFixedPt {n : ℕ} {f : BAN n} {x : Config n}
    (hx : Function.IsFixedPt f x) (Ws : List (Finset (Fin n))) :
    Function.IsFixedPt (applyBlocks f Ws) x := by
  induction Ws with
  | nil => rfl
  | cons W Ws ih =>
    change applyBlocks f Ws (blockUpdate f W x) = x
    rw [isFixedPt_blockUpdate_of_isFixedPt hx W]
    exact ih

/-- An automaton never appearing in a sequence of blocks retains its state. -/
theorem applyBlocks_eq_of_notMem {n : ℕ} (f : BAN n) (Ws : List (Finset (Fin n)))
    (x : Config n) {i : Fin n} (hi : ∀ W ∈ Ws, i ∉ W) :
    applyBlocks f Ws x i = x i := by
  induction Ws generalizing x with
  | nil => rfl
  | cons W Ws ih =>
    rw [applyBlocks_cons, ih _ (fun U hU ↦ hi U (List.mem_cons_of_mem W hU))]
    simp [blockUpdate, hi W List.mem_cons_self]

/-- A block-sequential update schedule `μ ∈ BS_n`: an ordered partition of `Fin n` into nonempty
pairwise disjoint blocks covering `Fin n`. -/
@[ext]
structure BlockSequentialSchedule (n : ℕ) where
  /-- The ordered list of blocks. -/
  blocks : List (Finset (Fin n))
  /-- Every block is nonempty. -/
  nonempty_mem : ∀ W ∈ blocks, W.Nonempty
  /-- Distinct blocks in the list are disjoint. -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- Every automaton belongs to some block. -/
  cover : ∀ i : Fin n, ∃ W ∈ blocks, i ∈ W

/-- The dynamics `f_{(μ)}` of a BAN `f` under a block-sequential schedule `μ ∈ BS_n`. -/
def blockSeqDynamics {n : ℕ} (f : BAN n) (μ : BlockSequentialSchedule n) : BAN n :=
  applyBlocks f μ.blocks

/-- The parallel update schedule as an element of `BS_n`. -/
def parallelBlockSeqSchedule (n : ℕ) : BlockSequentialSchedule n where
  blocks := if n = 0 then [] else [Finset.univ]
  nonempty_mem := by
    intro W hW
    split_ifs at hW with hn
    · simp at hW
    · simp only [List.mem_singleton] at hW
      subst hW
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact Finset.univ_nonempty
  pairwise_disjoint := by
    split_ifs <;> simp
  cover := by
    intro i
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    simp [hn]

/-- The dynamics under `parallelBlockSeqSchedule n` is `f` itself. -/
theorem blockSeqDynamics_parallel {n : ℕ} (f : BAN n) :
    blockSeqDynamics f (parallelBlockSeqSchedule n) = f := by
  funext x i
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  simp [blockSeqDynamics, parallelBlockSeqSchedule, hn, blockUpdate]

/-- Robert's fixed-point invariance theorem (1986): for any block-sequential update schedule
`μ ∈ BS_n`, the fixed points of `f_{(μ)}` are identical to the parallel fixed points of `f`. -/
theorem fixedPoints_blockSeqDynamics {n : ℕ} (f : BAN n) (μ : BlockSequentialSchedule n) :
    Function.fixedPoints (blockSeqDynamics f μ) = Function.fixedPoints f := by
  ext x
  constructor
  · intro hx
    have haux : ∀ (Ws : List (Finset (Fin n))) (y : Config n),
        Ws.Pairwise Disjoint → applyBlocks f Ws y = y →
          ∀ W ∈ Ws, ∀ i ∈ W, f y i = y i := by
      intro Ws
      induction Ws with
      | nil => intro _ _ _ _ hW; simp at hW
      | cons W Ws ih =>
        intro y hpw hfix
        rw [List.pairwise_cons] at hpw
        have hstep_eq : blockUpdate f W y = y := by
          funext i
          by_cases hi : i ∈ W
          · have hnot : ∀ U ∈ Ws, i ∉ U := fun U hU ↦
              Finset.disjoint_left.mp (hpw.1 U hU) hi
            have hkeep := applyBlocks_eq_of_notMem f Ws (blockUpdate f W y) hnot
            rw [← applyBlocks_cons, hfix] at hkeep
            exact hkeep.symm
          · simp [blockUpdate, hi]
        intro U hU i hi
        rcases List.mem_cons.mp hU with rfl | hU'
        · have := congrFun hstep_eq i
          simpa [blockUpdate, hi] using this
        · rw [applyBlocks_cons, hstep_eq] at hfix
          exact ih y hpw.2 hfix U hU' i hi
    funext i
    obtain ⟨W, hW, hi⟩ := μ.cover i
    exact haux μ.blocks x μ.pairwise_disjoint hx W hW i hi
  · intro hx
    exact isFixedPt_applyBlocks_of_isFixedPt hx μ.blocks

/-- A block-parallel update schedule (partitioned order) `μ ∈ BP_n`: a finite set of nonempty
duplicate-free sequences (o-blocks) of automata that are pairwise disjoint and cover `Fin n`. -/
@[ext]
structure BlockParallelSchedule (n : ℕ) where
  /-- The finite set of o-blocks. -/
  blocks : Finset (List (Fin n))
  /-- Every o-block is nonempty. -/
  nonempty_mem : ∀ S ∈ blocks, S ≠ []
  /-- Automata within each o-block are distinct. -/
  nodup_mem : ∀ S ∈ blocks, S.Nodup
  /-- Distinct o-blocks have no automata in common. -/
  pairwise_disjoint : (blocks : Set (List (Fin n))).Pairwise List.Disjoint
  /-- The union of the automata in all o-blocks is `Fin n`. -/
  cover : ∀ i : Fin n, ∃ S ∈ blocks, i ∈ S

namespace BlockParallelSchedule

/-- The number of substeps `ℓ = lcm(|S| : S ∈ μ)` of a block-parallel update schedule. -/
def numSubsteps {n : ℕ} (μ : BlockParallelSchedule n) : ℕ :=
  μ.blocks.lcm List.length

/-- Formula expressing `numSubsteps` as the `Finset.lcm` of o-block lengths. -/
theorem numSubsteps_eq_lcm {n : ℕ} (μ : BlockParallelSchedule n) :
    μ.numSubsteps = μ.blocks.lcm List.length := by
  rfl

/-- The number of substeps of a block-parallel update schedule is always positive. -/
theorem numSubsteps_pos {n : ℕ} (μ : BlockParallelSchedule n) : 0 < μ.numSubsteps := by
  by_contra h
  have hzero : μ.blocks.lcm List.length = 0 := Nat.eq_zero_of_not_pos h
  rw [Finset.lcm_eq_zero_iff] at hzero
  obtain ⟨S, hS, hlen⟩ := hzero
  exact μ.nonempty_mem S hS (List.eq_nil_of_length_eq_zero hlen)

/-- The block `W_{t+1}` of automata updated at 0-indexed substep `t`:
`{ S[t mod |S|] | S ∈ μ }`. -/
def substepBlock {n : ℕ} (μ : BlockParallelSchedule n) (t : ℕ) : Finset (Fin n) :=
  μ.blocks.attach.image fun S ↦
    S.1[t % S.1.length]'(Nat.mod_lt t (List.length_pos_of_ne_nil (μ.nonempty_mem S.1 S.2)))

/-- Membership characterization for `substepBlock`. -/
theorem mem_substepBlock_iff {n : ℕ} (μ : BlockParallelSchedule n) (t : ℕ) (i : Fin n) :
    i ∈ μ.substepBlock t ↔
      ∃ S ∈ μ.blocks, ∃ h : t % S.length < S.length, S[t % S.length]'h = i := by
  simp only [substepBlock, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, Nat.mod_lt t (List.length_pos_of_ne_nil (μ.nonempty_mem S hS)), rfl⟩
  · rintro ⟨S, hS, _, rfl⟩
    exact ⟨S, hS, rfl⟩

/-- An automaton at position `r` of an o-block `S ∈ μ.blocks` is updated at substep `t` iff
`t % S.length = r`. -/
theorem mem_substepBlock_iff_of_mem {n : ℕ} (μ : BlockParallelSchedule n)
    {S : List (Fin n)} (hS : S ∈ μ.blocks) {r : ℕ} (hr : r < S.length) (t : ℕ) :
    S[r]'hr ∈ μ.substepBlock t ↔ t % S.length = r := by
  rw [mem_substepBlock_iff]
  constructor
  · rintro ⟨S', hS', ht', heq⟩
    have hSS' : S' = S := by
      by_contra hne
      have hdisj := μ.pairwise_disjoint hS' hS hne
      have hmem1 : S'[t % S'.length]'ht' ∈ S' := List.getElem_mem ht'
      have hmem2 : S[r]'hr ∈ S := List.getElem_mem hr
      exact hdisj hmem1 (heq ▸ hmem2)
    rcases hSS' with rfl
    exact (List.Nodup.getElem_inj_iff (μ.nodup_mem S' hS')).mp heq
  · intro hmod
    refine ⟨S, hS, Nat.mod_lt t (List.length_pos_of_ne_nil (μ.nonempty_mem S hS)), ?_⟩
    simp [hmod]

/-- The sequentialization morphism `φ(μ) = (W₁, ..., W_ℓ)` turning a block-parallel schedule into a
sequence of blocks. -/
def sequentialize {n : ℕ} (μ : BlockParallelSchedule n) : List (Finset (Fin n)) :=
  (List.range μ.numSubsteps).map μ.substepBlock

/-- The length of `φ(μ)` is `μ.numSubsteps`. -/
@[simp]
theorem length_sequentialize {n : ℕ} (μ : BlockParallelSchedule n) :
    μ.sequentialize.length = μ.numSubsteps := by
  simp [sequentialize]

end BlockParallelSchedule

/-- The `t`-th substep parallelization `f_{\{μ\}}^{(t)}` of a BAN `f` under `μ ∈ BP_n`:
`f_{\{μ\}}^{(0)}(x) = x` and `f_{\{μ\}}^{(t+1)}(x) = f_{W_{t+1}}(f_{\{μ\}}^{(t)}(x))`. -/
def blockParSubstep {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) : ℕ → BAN n
  | 0 => id
  | t + 1 => fun x ↦ blockUpdate f (μ.substepBlock t) (blockParSubstep f μ t x)

@[simp]
theorem blockParSubstep_zero {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) (x : Config n) :
    blockParSubstep f μ 0 x = x := by
  rfl

@[simp]
theorem blockParSubstep_succ {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) (t : ℕ)
    (x : Config n) :
    blockParSubstep f μ (t + 1) x = blockUpdate f (μ.substepBlock t) (blockParSubstep f μ t x) := by
  rfl

/-- Applying the first `t` blocks of `μ` computes `blockParSubstep f μ t`. -/
theorem applyBlocks_range_substepBlock {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) (t : ℕ) :
    applyBlocks f ((List.range t).map μ.substepBlock) = blockParSubstep f μ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [List.range_succ, List.map_append, List.map_singleton, applyBlocks_append, ih]
    rfl

/-- The block-parallel dynamics (parallelization) `f_{\{μ\}} = f_{(φ(μ))}` of a BAN `f` under
`μ ∈ BP_n`. -/
def blockParDynamics {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) : BAN n :=
  blockParSubstep f μ μ.numSubsteps

/-- Evaluation of `blockParDynamics` as the `μ.numSubsteps`-th substep parallelization. -/
theorem blockParDynamics_eq_substep {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) :
    blockParDynamics f μ = blockParSubstep f μ μ.numSubsteps := by
  rfl

/-- The dynamics `f_{\{μ\}}` equals `applyBlocks f μ.sequentialize`. -/
theorem blockParDynamics_eq_applyBlocks_sequentialize {n : ℕ} (f : BAN n)
    (μ : BlockParallelSchedule n) :
    blockParDynamics f μ = applyBlocks f μ.sequentialize :=
  (applyBlocks_range_substepBlock f μ μ.numSubsteps).symm

/-- Every parallel fixed point of `f` is also a fixed point under any block-parallel schedule
`μ ∈ BP_n`. -/
theorem fixedPoints_subset_blockParDynamics {n : ℕ} (f : BAN n) (μ : BlockParallelSchedule n) :
    Function.fixedPoints f ⊆ Function.fixedPoints (blockParDynamics f μ) := by
  intro x hx
  rw [blockParDynamics_eq_applyBlocks_sequentialize]
  exact isFixedPt_applyBlocks_of_isFixedPt hx μ.sequentialize

/-- The parallel update schedule as an element of `BP_n`: `{(0), (1), ..., (n - 1)}`. -/
def parallelBlockParSchedule (n : ℕ) : BlockParallelSchedule n where
  blocks := Finset.univ.image fun i : Fin n ↦ [i]
  nonempty_mem := by
    intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  nodup_mem := by
    intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hS₁ hS₂
    obtain ⟨i, rfl⟩ := hS₁
    obtain ⟨j, rfl⟩ := hS₂
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    intro a ha₁ ha₂
    simp only [List.mem_singleton] at ha₁ ha₂
    exact hij (ha₁.symm.trans ha₂)
  cover := by
    intro i
    exact ⟨[i], Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, List.mem_singleton_self i⟩

/-- The parallel block-parallel schedule has `1` substep. -/
@[simp]
theorem numSubsteps_parallelBlockParSchedule (n : ℕ) :
    (parallelBlockParSchedule n).numSubsteps = 1 := by
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  intro S hS
  simp only [parallelBlockParSchedule, Finset.mem_image, Finset.mem_univ, true_and] at hS
  obtain ⟨_, rfl⟩ := hS
  exact dvd_refl 1

/-- The dynamics under `parallelBlockParSchedule n` is `f` itself. -/
theorem blockParDynamics_parallel {n : ℕ} (f : BAN n) :
    blockParDynamics f (parallelBlockParSchedule n) = f := by
  funext x i
  rw [blockParDynamics, numSubsteps_parallelBlockParSchedule, blockParSubstep_succ,
    blockParSubstep_zero]
  have hi : i ∈ (parallelBlockParSchedule n).substepBlock 0 := by
    rw [BlockParallelSchedule.mem_substepBlock_iff]
    exact ⟨[i], Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, by simp, rfl⟩
  simp [blockUpdate, hi]

end Papers.arxiv_2505_15499
