module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

/-!
# Graph and Instance Definitions for the Interval Discretizable Distance Geometry Problem

Graph-theoretic and distance-restraint definitions for the interval Distance Geometry Problem
(`iDGP`) and the interval Discretizable Distance Geometry Problem (`iDDGP`) in
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2508_09143.IDGPInstance`: weighted simple undirected graph with positive closed
  real distance intervals on edges.
* `Papers.arxiv_2508_09143.IDGPInstance.IsRealization`: Euclidean realization in `ℝ³` satisfying
  all edge distance-interval constraints.
* `Papers.arxiv_2508_09143.IDGPInstance.dgpGlobalObjective`: quartic global minimization
  objective for exact distance geometry instances.
* `Papers.arxiv_2508_09143.IDGPInstance.exactEdges`,
  `Papers.arxiv_2508_09143.IDGPInstance.intervalEdges`,
  `Papers.arxiv_2508_09143.IDGPInstance.adjPredecessorsWith`: exact/interval edge partition and
  adjacent predecessor sets relative to a vertex ordering.
* `Papers.arxiv_2508_09143.IDGPInstance.IsIDDGPOrder`: discretizability conditions `S1` and `S2`
  defining an `iDDGP` vertex ordering.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Definition 1 (Section 1):
    `IDGPInstance`, `IDGPInstance.IsRealization`, `IDGPInstance.dgpGlobalObjective`.
  * Definition 2 (Section 2):
    `predecessorsWith`, `predecessors`, `IDGPInstance.neighbors`,
    `IDGPInstance.adjPredecessorsWith`, `IDGPInstance.adjPredCountWith`,
    `IDGPInstance.exactEdges`, `IDGPInstance.intervalEdges`.
  * Definition 3 (Section 2):
    `StrictTriangleInequalities`, `IDGPInstance.IsExactTriangleClique`,
    `IDGPInstance.IsIDDGPOrder`.
-/

public section

namespace Papers.arxiv_2508_09143

section GraphInstances

variable {V : Type*}

/-- An instance of the interval Distance Geometry Problem (`iDGP`): a simple undirected graph `G`
equipped with positive closed real intervals `[dLo e, dHi e]` assigned to its edges. -/
@[ext]
structure IDGPInstance (V : Type*) where
  /-- Underlying simple undirected graph on vertex type `V`. -/
  graph : SimpleGraph V
  /-- Lower distance bound assigned to each unordered vertex pair. -/
  dLo : Sym2 V → ℝ
  /-- Upper distance bound assigned to each unordered vertex pair. -/
  dHi : Sym2 V → ℝ
  /-- Every edge of `graph` has a strictly positive lower distance bound. -/
  dLo_pos : ∀ ⦃e : Sym2 V⦄, e ∈ graph.edgeSet → 0 < dLo e
  /-- Every edge of `graph` has a non-empty closed interval `dLo e ≤ dHi e`. -/
  dLo_le_dHi : ∀ ⦃e : Sym2 V⦄, e ∈ graph.edgeSet → dLo e ≤ dHi e

/-- Closed positive real interval `[dLo e, dHi e]` assigned to an unordered pair `e`. -/
def IDGPInstance.edgeInterval (I : IDGPInstance V) (e : Sym2 V) : Set ℝ :=
  Set.Icc (I.dLo e) (I.dHi e)

theorem IDGPInstance.edgeInterval_def (I : IDGPInstance V) (e : Sym2 V) :
    I.edgeInterval e = Set.Icc (I.dLo e) (I.dHi e) := by rfl

@[simp]
theorem IDGPInstance.mem_edgeInterval_iff (I : IDGPInstance V) (e : Sym2 V) (r : ℝ) :
    r ∈ I.edgeInterval e ↔ I.dLo e ≤ r ∧ r ≤ I.dHi e := by rfl

/-- Closed distance interval `[dLo s(u, v), dHi s(u, v)]` between vertices `u` and `v`. -/
def IDGPInstance.distInterval (I : IDGPInstance V) (u v : V) : Set ℝ :=
  I.edgeInterval s(u, v)

theorem IDGPInstance.distInterval_def (I : IDGPInstance V) (u v : V) :
    I.distInterval u v = Set.Icc (I.dLo s(u, v)) (I.dHi s(u, v)) := by rfl

@[simp]
theorem IDGPInstance.mem_distInterval_iff (I : IDGPInstance V) (u v : V) (r : ℝ) :
    r ∈ I.distInterval u v ↔ I.dLo s(u, v) ≤ r ∧ r ≤ I.dHi s(u, v) := by rfl

theorem IDGPInstance.distInterval_symm (I : IDGPInstance V) (u v : V) :
    I.distInterval u v = I.distInterval v u := by
  simp only [I.distInterval_def, Sym2.eq_swap]

/-- Exact distance value `dLo s(u, v)` associated with an edge `{u, v}` (equal to `dHi s(u, v)`
whenever `{u, v}` lies in `exactEdges`). -/
def IDGPInstance.exactDist (I : IDGPInstance V) (u v : V) : ℝ :=
  I.dLo s(u, v)

theorem IDGPInstance.exactDist_def (I : IDGPInstance V) (u v : V) :
    I.exactDist u v = I.dLo s(u, v) := by rfl

theorem IDGPInstance.exactDist_symm (I : IDGPInstance V) (u v : V) :
    I.exactDist u v = I.exactDist v u := by
  simp only [I.exactDist_def, Sym2.eq_swap]

theorem IDGPInstance.exactDist_pos (I : IDGPInstance V) {u v : V} (h : I.graph.Adj u v) :
    0 < I.exactDist u v :=
  I.dLo_pos (I.graph.mem_edgeSet.mpr h)

/-- A realization of an `iDGP` instance in `ℝ³` (Definition 1, Eq. (1), `2026_jogo.tex:93-101`):
a vertex map `x : V → EuclideanSpace ℝ (Fin 3)` whose pairwise Euclidean norms lie in the
prescribed edge intervals for all edges of `graph`. -/
def IDGPInstance.IsRealization (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ ⦃u v : V⦄, I.graph.Adj u v → ‖x u - x v‖ ∈ I.distInterval u v

theorem IDGPInstance.isRealization_def (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.IsRealization x = ∀ ⦃u v : V⦄, I.graph.Adj u v → ‖x u - x v‖ ∈ I.distInterval u v := by rfl

@[simp]
theorem IDGPInstance.isRealization_iff (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.IsRealization x ↔
      ∀ ⦃u v : V⦄, I.graph.Adj u v →
        I.dLo s(u, v) ≤ ‖x u - x v‖ ∧ ‖x u - x v‖ ≤ I.dHi s(u, v) := by rfl

/-- Predicate stating that all edges of `I` carry exact (degenerate singleton) distance bounds. -/
def IDGPInstance.IsExactDGP (I : IDGPInstance V) : Prop :=
  ∀ ⦃e : Sym2 V⦄, e ∈ I.graph.edgeSet → I.dLo e = I.dHi e

theorem IDGPInstance.isExactDGP_def (I : IDGPInstance V) :
    I.IsExactDGP = ∀ ⦃e : Sym2 V⦄, e ∈ I.graph.edgeSet → I.dLo e = I.dHi e := by rfl

@[simp]
theorem IDGPInstance.isExactDGP_iff (I : IDGPInstance V) :
    I.IsExactDGP ↔ ∀ ⦃e : Sym2 V⦄, e ∈ I.graph.edgeSet → I.dLo e = I.dHi e := by rfl

/-- Squared Euclidean distance on unordered vertex pairs `Sym2 V`. -/
noncomputable def sym2DistSq (x : V → EuclideanSpace ℝ (Fin 3)) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖x u - x v‖ ^ 2, fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e

@[simp]
theorem sym2DistSq_mk (x : V → EuclideanSpace ℝ (Fin 3)) (u v : V) :
    sym2DistSq x s(u, v) = ‖x u - x v‖ ^ 2 := by rfl

/-- Quartic global minimization objective (Eq. (2), `2026_jogo.tex:111`) for exact `DGP`
instances: `∑_{e ∈ E} (‖x_u - x_v‖² - d_{u,v}²)²`. -/
noncomputable def IDGPInstance.dgpGlobalObjective [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact ∑ e ∈ I.graph.edgeFinset, (sym2DistSq x e - I.dLo e ^ 2) ^ 2

theorem IDGPInstance.dgpGlobalObjective_nonneg [Fintype V] (I : IDGPInstance V)
    (x : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ I.dgpGlobalObjective x := by
  classical
  unfold IDGPInstance.dgpGlobalObjective
  exact Finset.sum_nonneg fun (e : Sym2 V) (_ : e ∈ I.graph.edgeFinset) ↦ sq_nonneg _

/-- For an exact `DGP` instance, a configuration `x` is a realization if and only if it is a zero
(hence global minimizer) of `dgpGlobalObjective`. -/
theorem IDGPInstance.dgpGlobalObjective_eq_zero_iff [Fintype V] (I : IDGPInstance V)
    (hExact : I.IsExactDGP) (x : V → EuclideanSpace ℝ (Fin 3)) :
    I.dgpGlobalObjective x = 0 ↔ I.IsRealization x := by
  classical
  unfold IDGPInstance.dgpGlobalObjective
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro hZero u v hAdj
    have he : s(u, v) ∈ I.graph.edgeFinset :=
      I.graph.mem_edgeFinset.mpr (I.graph.mem_edgeSet.mpr hAdj)
    have hsq : (‖x u - x v‖ ^ 2 - I.dLo s(u, v) ^ 2) ^ 2 = 0 := by
      simpa using hZero s(u, v) he
    have hdPos : 0 < I.dLo s(u, v) := I.dLo_pos (I.graph.mem_edgeSet.mpr hAdj)
    have hEqSq : ‖x u - x v‖ ^ 2 = I.dLo s(u, v) ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hNormEq : ‖x u - x v‖ = I.dLo s(u, v) := by
      nlinarith [norm_nonneg (x u - x v), hdPos]
    have hLoHi : I.dLo s(u, v) = I.dHi s(u, v) := hExact (I.graph.mem_edgeSet.mpr hAdj)
    exact ⟨hNormEq.ge, hLoHi ▸ hNormEq.le⟩
  · intro hReal e he
    induction e using Sym2.ind with
    | _ u v =>
      have hAdj : I.graph.Adj u v := I.graph.mem_edgeSet.mp (I.graph.mem_edgeFinset.mp he)
      have hMem := hReal hAdj
      have hLoHi : I.dLo s(u, v) = I.dHi s(u, v) := hExact (I.graph.mem_edgeSet.mpr hAdj)
      have hNormEq : ‖x u - x v‖ = I.dLo s(u, v) := le_antisymm (hLoHi ▸ hMem.2) hMem.1
      rw [sym2DistSq_mk, hNormEq, sub_self, sq_eq_zero_iff]

/-- Set of predecessors `γ(v) = {u ∈ V | prec u v}` relative to an ordering relation `prec`. -/
def predecessorsWith (prec : V → V → Prop) (v : V) : Set V :=
  {u : V | prec u v}

theorem predecessorsWith_def (prec : V → V → Prop) (v : V) :
    predecessorsWith prec v = {u : V | prec u v} := by rfl

@[simp]
theorem mem_predecessorsWith_iff (prec : V → V → Prop) (u v : V) :
    u ∈ predecessorsWith prec v ↔ prec u v := by rfl

/-- Set of predecessors `γ(v) = {u ∈ V | u < v}` for an ordered vertex type. -/
def predecessors [LT V] (v : V) : Set V :=
  predecessorsWith (· < ·) v

@[simp]
theorem mem_predecessors_iff [LT V] (u v : V) :
    u ∈ predecessors v ↔ u < v := by rfl

/-- Set of vertices `N(v) = {u ∈ V | {u, v} ∈ E}` adjacent to `v` in `I.graph`. -/
def IDGPInstance.neighbors (I : IDGPInstance V) (v : V) : Set V :=
  {u : V | s(u, v) ∈ I.graph.edgeSet}

theorem IDGPInstance.neighbors_def (I : IDGPInstance V) (v : V) :
    I.neighbors v = {u : V | s(u, v) ∈ I.graph.edgeSet} := by rfl

@[simp]
theorem IDGPInstance.mem_neighbors_iff (I : IDGPInstance V) (u v : V) :
    u ∈ I.neighbors v ↔ I.graph.Adj u v :=
  I.graph.mem_edgeSet

theorem IDGPInstance.neighbors_eq_neighborSet (I : IDGPInstance V) (v : V) :
    I.neighbors v = I.graph.neighborSet v := by
  ext u
  simp [I.graph.adj_comm]

/-- Set of adjacent predecessors `U_v = N(v) ∩ γ(v)` relative to an ordering relation `prec`. -/
def IDGPInstance.adjPredecessorsWith (I : IDGPInstance V) (prec : V → V → Prop) (v : V) : Set V :=
  I.neighbors v ∩ predecessorsWith prec v

@[simp]
theorem IDGPInstance.mem_adjPredecessorsWith_iff (I : IDGPInstance V) (prec : V → V → Prop)
    (u v : V) :
    u ∈ I.adjPredecessorsWith prec v ↔ I.graph.Adj u v ∧ prec u v := by
  simp only [IDGPInstance.adjPredecessorsWith, Set.mem_inter_iff, I.mem_neighbors_iff,
    mem_predecessorsWith_iff]

/-- Set of adjacent predecessors `U_v = N(v) ∩ γ(v)` for `[LT V]`. -/
def IDGPInstance.adjPredecessors [LT V] (I : IDGPInstance V) (v : V) : Set V :=
  I.adjPredecessorsWith (· < ·) v

@[simp]
theorem IDGPInstance.mem_adjPredecessors_iff [LT V] (I : IDGPInstance V) (u v : V) :
    u ∈ I.adjPredecessors v ↔ I.graph.Adj u v ∧ u < v := by
  simp only [IDGPInstance.adjPredecessors, I.mem_adjPredecessorsWith_iff]

/-- Cardinality `κ_v = |U_v|` of the set of adjacent predecessors of `v`. -/
noncomputable def IDGPInstance.adjPredCountWith (I : IDGPInstance V) (prec : V → V → Prop)
    (v : V) : ℕ :=
  (I.adjPredecessorsWith prec v).ncard

theorem IDGPInstance.adjPredCountWith_def (I : IDGPInstance V) (prec : V → V → Prop) (v : V) :
    I.adjPredCountWith prec v = (I.adjPredecessorsWith prec v).ncard := by rfl

/-- Cardinality `κ_v = |U_v|` for `[LT V]`. -/
noncomputable def IDGPInstance.adjPredCount [LT V] (I : IDGPInstance V) (v : V) : ℕ :=
  I.adjPredCountWith (· < ·) v

/-- Set of exact-distance edges `E₀ = {e ∈ E | dLo e = dHi e}`
(Definition 2, `2026_jogo.tex:155-182`). -/
def IDGPInstance.exactEdges (I : IDGPInstance V) : Set (Sym2 V) :=
  {e ∈ I.graph.edgeSet | I.dLo e = I.dHi e}

theorem IDGPInstance.exactEdges_def (I : IDGPInstance V) :
    I.exactEdges = {e ∈ I.graph.edgeSet | I.dLo e = I.dHi e} := by rfl

@[simp]
theorem IDGPInstance.mem_exactEdges_iff (I : IDGPInstance V) (e : Sym2 V) :
    e ∈ I.exactEdges ↔ e ∈ I.graph.edgeSet ∧ I.dLo e = I.dHi e := by rfl

/-- Set of strict interval-distance edges `E_I = {e ∈ E | dLo e < dHi e}`
(Definition 2, `2026_jogo.tex:155-182`). -/
def IDGPInstance.intervalEdges (I : IDGPInstance V) : Set (Sym2 V) :=
  {e ∈ I.graph.edgeSet | I.dLo e < I.dHi e}

theorem IDGPInstance.intervalEdges_def (I : IDGPInstance V) :
    I.intervalEdges = {e ∈ I.graph.edgeSet | I.dLo e < I.dHi e} := by rfl

@[simp]
theorem IDGPInstance.mem_intervalEdges_iff (I : IDGPInstance V) (e : Sym2 V) :
    e ∈ I.intervalEdges ↔ e ∈ I.graph.edgeSet ∧ I.dLo e < I.dHi e := by rfl

/-- The exact edges `E₀` and strict interval edges `E_I` partition `E`. -/
theorem IDGPInstance.exactEdges_union_intervalEdges (I : IDGPInstance V) :
    I.exactEdges ∪ I.intervalEdges = I.graph.edgeSet := by
  ext e
  constructor
  · rintro (he | he) <;> exact he.1
  · intro he
    rcases (I.dLo_le_dHi he).eq_or_lt with hEq | hLt
    · exact Or.inl ⟨he, hEq⟩
    · exact Or.inr ⟨he, hLt⟩

/-- `E₀` and `E_I` are disjoint. -/
theorem IDGPInstance.disjoint_exactEdges_intervalEdges (I : IDGPInstance V) :
    Disjoint I.exactEdges I.intervalEdges := by
  rw [Set.disjoint_iff]
  rintro e ⟨⟨_, hEq⟩, ⟨_, hLt⟩⟩
  exact (ne_of_lt hLt hEq).elim

/-- Strict triangle inequalities on three side lengths `a, b, c`. -/
def StrictTriangleInequalities (a b c : ℝ) : Prop :=
  a < b + c ∧ b < a + c ∧ c < a + b

theorem strictTriangleInequalities_def (a b c : ℝ) :
    StrictTriangleInequalities a b c = (a < b + c ∧ b < a + c ∧ c < a + b) := by rfl

@[simp]
theorem strictTriangleInequalities_iff (a b c : ℝ) :
    StrictTriangleInequalities a b c ↔ a < b + c ∧ b < a + c ∧ c < a + b := by rfl

/-- Three vertices `u, v, w` form an exact-distance non-degenerate triangle clique in `E₀` when
all three unordered pairs lie in `exactEdges` and their exact distances satisfy the strict
triangle inequalities. -/
def IDGPInstance.IsExactTriangleClique (I : IDGPInstance V) (u v w : V) : Prop :=
  s(u, v) ∈ I.exactEdges ∧ s(u, w) ∈ I.exactEdges ∧ s(v, w) ∈ I.exactEdges ∧
    StrictTriangleInequalities (I.exactDist u v) (I.exactDist u w) (I.exactDist v w)

@[simp]
theorem IDGPInstance.isExactTriangleClique_iff (I : IDGPInstance V) (u v w : V) :
    I.IsExactTriangleClique u v w ↔
      s(u, v) ∈ I.exactEdges ∧ s(u, w) ∈ I.exactEdges ∧ s(v, w) ∈ I.exactEdges ∧
        StrictTriangleInequalities (I.exactDist u v) (I.exactDist u w) (I.exactDist v w) := by rfl

theorem IDGPInstance.IsExactTriangleClique.ne_left_mid {I : IDGPInstance V} {u v w : V}
    (h : I.IsExactTriangleClique u v w) : u ≠ v :=
  (I.graph.mem_edgeSet.mp h.1.1).ne

theorem IDGPInstance.IsExactTriangleClique.ne_left_right {I : IDGPInstance V} {u v w : V}
    (h : I.IsExactTriangleClique u v w) : u ≠ w :=
  (I.graph.mem_edgeSet.mp h.2.1.1).ne

theorem IDGPInstance.IsExactTriangleClique.ne_mid_right {I : IDGPInstance V} {u v w : V}
    (h : I.IsExactTriangleClique u v w) : v ≠ w :=
  (I.graph.mem_edgeSet.mp h.2.2.1.1).ne

theorem IDGPInstance.IsExactTriangleClique.isClique {I : IDGPInstance V} {u v w : V}
    (h : I.IsExactTriangleClique u v w) : I.graph.IsClique ({u, v, w} : Set V) := by
  have huv : I.graph.Adj u v := I.graph.mem_edgeSet.mp h.1.1
  have huw : I.graph.Adj u w := I.graph.mem_edgeSet.mp h.2.1.1
  have hvw : I.graph.Adj v w := I.graph.mem_edgeSet.mp h.2.2.1.1
  intro a ha b hb hab
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first | exact (hab rfl).elim | exact huv | exact huv.symm
                  | exact huw | exact huw.symm | exact hvw | exact hvw.symm

/-- Discretizability predicate (Definition 3, `2026_jogo.tex:186-199`) stating that a total vertex
ordering `v : Fin n ≃ V` makes `I` an instance of the `iDDGP` in `ℝ³`:
* `S1`: `{v₀, v₁, v₂}` induces a clique in `E₀` satisfying strict triangle inequalities;
* `S2`: for every vertex `v_i` with `3 ≤ i` (i.e., the fourth vertex onward), there exist three
  adjacent predecessors `v_{i₃}, v_{i₂}, v_{i₁}` such that `{v_i, v_{i₂}}` and `{v_i, v_{i₁}}`
  lie in `E₀` and `{v_{i₃}, v_{i₂}, v_{i₁}}` induces a clique in `E₀` satisfying strict triangle
  inequalities. -/
def IDGPInstance.IsIDDGPOrder (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) : Prop :=
  ∃ hn : 3 ≤ n,
    I.IsExactTriangleClique (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) ∧
    ∀ i : Fin n, 3 ≤ i.val →
      ∃ i₁ i₂ i₃ : Fin n,
        i₁ < i ∧ i₂ < i ∧ i₃ < i ∧
        v i₃ ∈ I.neighbors (v i) ∧
        s(v i, v i₂) ∈ I.exactEdges ∧
        s(v i, v i₁) ∈ I.exactEdges ∧
        I.IsExactTriangleClique (v i₃) (v i₂) (v i₁)

@[simp]
theorem IDGPInstance.isIDDGPOrder_iff (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) :
    I.IsIDDGPOrder v ↔
      ∃ hn : 3 ≤ n,
        I.IsExactTriangleClique (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) ∧
        ∀ i : Fin n, 3 ≤ i.val →
          ∃ i₁ i₂ i₃ : Fin n,
            i₁ < i ∧ i₂ < i ∧ i₃ < i ∧
            v i₃ ∈ I.neighbors (v i) ∧
            s(v i, v i₂) ∈ I.exactEdges ∧
            s(v i, v i₁) ∈ I.exactEdges ∧
            I.IsExactTriangleClique (v i₃) (v i₂) (v i₁) := by rfl

/-- Every vertex from the fourth onward in an `iDDGP` ordering has at least three adjacent
predecessors (`κ_{v_i} ≥ 3`). -/
theorem IDGPInstance.IsIDDGPOrder.three_le_adjPredCount {I : IDGPInstance V} {n : ℕ}
    {v : Fin n ≃ V} (hOrd : I.IsIDDGPOrder v) {i : Fin n} (hi : 3 ≤ i.val) :
    3 ≤ I.adjPredCountWith (fun a b ↦ v.symm a < v.symm b) (v i) := by
  have : Finite V := Finite.of_equiv (Fin n) v
  rcases hOrd with ⟨_, _, hS2⟩
  rcases hS2 i hi with ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, hN₃, hE₂, hE₁, hTri⟩
  have hSub : ({v i₃, v i₂, v i₁} : Set V) ⊆
      I.adjPredecessorsWith (fun a b ↦ v.symm a < v.symm b) (v i) := by
    rintro u (rfl | rfl | rfl)
    · exact ⟨(I.mem_neighbors_iff _ _).mp hN₃, by simpa using hi₃⟩
    · exact ⟨(I.graph.mem_edgeSet.mp hE₂.1).symm, by simpa using hi₂⟩
    · exact ⟨(I.graph.mem_edgeSet.mp hE₁.1).symm, by simpa using hi₁⟩
  have hCard : ({v i₃, v i₂, v i₁} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hTri.ne_mid_right]
    · simp [hTri.ne_left_mid, hTri.ne_left_right]
  rw [IDGPInstance.adjPredCountWith_def, ← hCard]
  exact Set.ncard_le_ncard hSub (Set.toFinite _)

end GraphInstances

end Papers.arxiv_2508_09143
