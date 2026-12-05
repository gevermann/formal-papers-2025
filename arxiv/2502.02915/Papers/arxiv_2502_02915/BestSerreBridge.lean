module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2502_02915.BestBijection
public import Papers.arxiv_2502_02915.EulerianCharacterization
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import Mathlib.Tactic.FinCases

/-!
# Serre Graph Bridge to the BEST Theorem and Sum over Eulerian Orientations

Bridges finite connected `TauCeti.SerreGraph`s with orientations `O : Set Γ.E` to
`DirectedMultigraph`, proving the BEST theorem for Eulerian orientations of Serre graphs
(`best_formula_serre`, `best_formula_serre_det`, `ecDir_eq_best`, `ecDir_eq_best_det`),
the equivalence between `ClosedWalk`-based and list-based Eulerian cycle counts
(`ec_eq_serreEc`, `ecDir_eq_dirEc`), and the decomposition of undirected Eulerian cycles over
Eulerian orientations (`serreEc_eq_sum_dirEc`, `ec_eq_sum_ecDir`).

## Main declarations

* `toDirectedMultigraph`, `IsEulerianOrientation`, `isEulerianOrientation_iff`,
  `isEulerianOrientation_iff_balanced`: directed multigraph and Eulerian orientation bridge.
* `best_formula_serre`, `inArborescenceCount_serre_eq`, `best_formula_serre_det`: BEST theorem
  and root-independence on `(Γ, O)`.
* `SerreEulerianCircuit`, `SerreEulerianCycle`, `serreEc`, `serreEc_eq_sum_dirEc`,
  `serreEc_eq_sum_best`: list-based undirected Eulerian cycles and sum over Eulerian orientations.
* `eulerianCircuitEquivSerre`, `ec_eq_serreEc`, `directedEulerianCircuitEquivDir`,
  `ecDir_eq_dirEc`, `ecDir_eq_best`, `ecDir_eq_best_det`, `ec_eq_sum_ecDir`: bridge to `ec` and
  `ecDir` from `Walks.lean`.
* `witness_two_vertex_loop_best`, `witness_paper_G2_best`: concrete non-vacuity and benchmark
  witnesses.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 2.3 (`\label{T:best}` and line 246): `best_formula_serre`, `ecDir_eq_best`,
  `ecDir_eq_best_det`, `ec_eq_sum_ecDir`.
* Section 5 (`\label{E:eulerian}`, lines 585–625): `witness_paper_G2_best`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2502_02915

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

private theorem sigma_ext_eqRec {α : Type*} {β : α → Type*} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂) (hb : (ha ▸ b₁ : β a₂) = b₂) :
    (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  subst ha; exact congrArg (Sigma.mk a₁) hb

/-! ### Serre Graph Bridge, Eulerian Orientations, and Cycle Sum Decomposition -/

section SerreBridge

/-- Directed multigraph induced by a subset (typically orientation) `O` of darts of `Γ`. -/
@[expose] def toDirectedMultigraph (Γ : TauCeti.SerreGraph) (O : Set Γ.E) :
    DirectedMultigraph Γ.V {e : Γ.E // e ∈ O} where
  src e := Γ.src e.1
  tgt e := Γ.tgt e.1

@[simp] theorem toDirectedMultigraph_src (Γ : TauCeti.SerreGraph) (O : Set Γ.E)
    (e : {e : Γ.E // e ∈ O}) : (toDirectedMultigraph Γ O).src e = Γ.src e.1 := rfl

@[simp] theorem toDirectedMultigraph_tgt (Γ : TauCeti.SerreGraph) (O : Set Γ.E)
    (e : {e : Γ.E // e ∈ O}) : (toDirectedMultigraph Γ O).tgt e = Γ.tgt e.1 := rfl

/-- An orientation `O` of a finite Serre graph `Γ` is Eulerian if every vertex has equal
out-degree and in-degree in `toDirectedMultigraph Γ O`. -/
@[expose] def IsEulerianOrientation (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (O : Set Γ.E) : Prop :=
  let _ : Fintype {e : Γ.E // e ∈ O} := @Subtype.fintype _ _ (Classical.decPred (· ∈ O)) _
  Γ.IsOrientation O ∧
    ∀ v : Γ.V, (toDirectedMultigraph Γ O).outdeg v = (toDirectedMultigraph Γ O).indeg v

/-- Characterization of `IsEulerianOrientation` for an arbitrary `Fintype` instance on `O`. -/
theorem isEulerianOrientation_iff (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (O : Set Γ.E) [Fintype {e : Γ.E // e ∈ O}] :
    IsEulerianOrientation Γ O ↔
      Γ.IsOrientation O ∧
        ∀ v : Γ.V, (toDirectedMultigraph Γ O).outdeg v = (toDirectedMultigraph Γ O).indeg v := by
  dsimp only [IsEulerianOrientation]
  cases Subsingleton.elim
    (@Subtype.fintype _ _ (Classical.decPred (· ∈ O)) _) ‹Fintype {e : Γ.E // e ∈ O}›
  rfl

/-- Characterization of `IsEulerianOrientation` via outgoing and incoming dart cardinalities. -/
theorem isEulerianOrientation_iff_balanced (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (O : Set Γ.E) [Fintype {e : Γ.E // e ∈ O}] :
    IsEulerianOrientation Γ O ↔
      Γ.IsOrientation O ∧
        ∀ v : Γ.V, (Finset.univ.filter fun e : O => Γ.src e.1 = v).card =
          (Finset.univ.filter fun e : O => Γ.tgt e.1 = v).card := by
  rw [isEulerianOrientation_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [(toDirectedMultigraph Γ O).outdeg_def, (toDirectedMultigraph Γ O).outEdges_def,
    (toDirectedMultigraph Γ O).indeg_def, (toDirectedMultigraph Γ O).inEdges_def]
  rfl

/-- An orientation of a connected Serre graph induces a connected underlying multigraph on
`toDirectedMultigraph Γ O`. -/
theorem toDirectedMultigraph_toGraph_connected (Γ : TauCeti.SerreGraph)
    (hconn : Γ.Connected) {O : Set Γ.E} (hO : Γ.IsOrientation O) :
    ((toDirectedMultigraph Γ O).toGraph).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨⟨v₀⟩, hpre⟩ := (Γ.connected_iff).mp hconn
  refine ⟨⟨v₀, Set.mem_univ _⟩, fun a b ha hb ↦ ?_⟩; clear ha hb
  obtain ⟨p⟩ := (Γ.preconnected_iff).mp hpre a b
  induction p with
  | nil => exact Graph.Reachable.refl (Set.mem_univ _)
  | @cons x y p f ih =>
    have hlink : (toDirectedMultigraph Γ O).toGraph.Reachable x y := by
      by_cases hf : f.1 ∈ O
      · exact Graph.IsLink.reachable
          (((toDirectedMultigraph Γ O).toGraph_isLink ⟨f.1, hf⟩ x y).mpr (Or.inl ⟨f.2.1, f.2.2⟩))
      · have hrev : Γ.rev f.1 ∈ O := (TauCeti.SerreGraph.IsOrientation.mem_rev_iff Γ hO f.1).mpr hf
        exact Graph.IsLink.reachable
          (((toDirectedMultigraph Γ O).toGraph_isLink ⟨Γ.rev f.1, hrev⟩ x y).mpr
            (Or.inr ⟨(Γ.src_rev f.1).trans f.2.2, (Γ.tgt_rev f.1).trans f.2.1⟩))
    exact Graph.Reachable.trans ih hlink

/-- Every orientation of a finite Serre graph contains exactly half of the darts. -/
theorem card_orientation_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    {O : Set Γ.E} (hO : Γ.IsOrientation O) [Fintype {e : Γ.E // e ∈ O}] :
    2 * Fintype.card {e : Γ.E // e ∈ O} = Fintype.card Γ.E := by
  classical
  let eEquiv : {e : Γ.E // e ∈ O} ≃ {e : Γ.E // e ∉ O} :=
    { toFun := fun e ↦ ⟨Γ.rev e.1, TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2⟩
      invFun := fun e ↦ ⟨Γ.rev e.1, (TauCeti.SerreGraph.IsOrientation.mem_rev_iff Γ hO e.1).mpr e.2⟩
      left_inv := fun e ↦ Subtype.ext (Γ.rev_rev e.1)
      right_inv := fun e ↦ Subtype.ext (Γ.rev_rev e.1) }
  have h1 := Fintype.card_congr eEquiv
  have h2 := Fintype.card_subtype_compl (fun e : Γ.E ↦ e ∈ O)
  have h3 : Fintype.card {e : Γ.E // e ∈ O} =
      @Fintype.card {e : Γ.E // e ∈ O} (Subtype.fintype (fun e : Γ.E ↦ e ∈ O)) := by
    congr 1; exact Subsingleton.elim _ _
  omega

/-- Bridge lemma: a connected Serre graph with at least one edge and an Eulerian orientation `O`
satisfies all hypotheses of the directed BEST theorem on `toDirectedMultigraph Γ O`. -/
theorem isEulerianOrientation_toDirectedMultigraph (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (hconn : Γ.Connected) (hE : 1 ≤ Fintype.card Γ.E)
    {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) [Fintype {e : Γ.E // e ∈ O}] :
    ((toDirectedMultigraph Γ O).toGraph).Connected ∧ 1 ≤ Fintype.card {e : Γ.E // e ∈ O} ∧
      (∀ v : Γ.V, (toDirectedMultigraph Γ O).outdeg v = (toDirectedMultigraph Γ O).indeg v) ∧
      (∀ v : Γ.V, 1 ≤ (toDirectedMultigraph Γ O).outdeg v) := by
  obtain ⟨hOr, hbal⟩ := (isEulerianOrientation_iff Γ O).mp hO
  have hGc := toDirectedMultigraph_toGraph_connected Γ hconn hOr
  have hcard : 1 ≤ Fintype.card {e : Γ.E // e ∈ O} := by have h2 := card_orientation_eq Γ hOr; omega
  exact ⟨hGc, hcard, hbal, outdeg_pos_of_connected _ hGc hcard hbal⟩

/-- **BEST Theorem for Eulerian orientations of a Serre graph**: for a connected finite Serre
graph `Γ` with at least one edge and an Eulerian orientation `O`, for any root vertex `w`,
`dirEc (toDirectedMultigraph Γ O) = inArborescenceCount (toDirectedMultigraph Γ O) w *
∏ v : Γ.V, ((toDirectedMultigraph Γ O).outdeg v - 1)!`. -/
theorem best_formula_serre (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hconn : Γ.Connected) (hE : 1 ≤ Fintype.card Γ.E)
    {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) [Fintype {e : Γ.E // e ∈ O}] (w : Γ.V) :
    dirEc (toDirectedMultigraph Γ O) =
      inArborescenceCount (toDirectedMultigraph Γ O) w *
        ∏ v : Γ.V, ((toDirectedMultigraph Γ O).outdeg v - 1)! := by
  obtain ⟨hGc, hcard, hbal, _⟩ := isEulerianOrientation_toDirectedMultigraph Γ hconn hE hO
  exact best_formula (toDirectedMultigraph Γ O) hGc hcard hbal w

/-- Root-independence of the in-arborescence count for an Eulerian orientation of a connected
finite Serre graph. -/
theorem inArborescenceCount_serre_eq (Γ : TauCeti.SerreGraph) [Finite Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (hconn : Γ.Connected)
    {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) [Fintype {e : Γ.E // e ∈ O}]
    (w₁ w₂ : Γ.V) :
    inArborescenceCount (toDirectedMultigraph Γ O) w₁ =
      inArborescenceCount (toDirectedMultigraph Γ O) w₂ := by
  classical
  obtain ⟨hOr, hbal⟩ := (isEulerianOrientation_iff Γ O).mp hO
  exact inArborescenceCount_eq_of_connected (toDirectedMultigraph Γ O)
    (toDirectedMultigraph_toGraph_connected Γ hconn hOr) hbal w₁ w₂

/-- Determinantal BEST formula for an Eulerian orientation of a Serre graph. -/
theorem best_formula_serre_det (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hconn : Γ.Connected) (hE : 1 ≤ Fintype.card Γ.E)
    {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) [Fintype {e : Γ.E // e ∈ O}] (w : Γ.V) :
    (dirEc (toDirectedMultigraph Γ O) : ℤ) =
      (((toDirectedMultigraph Γ O).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Γ.V // v ≠ w} ↦ x.1) (fun x : {v : Γ.V // v ≠ w} ↦ x.1)).det *
        ∏ v : Γ.V, (((toDirectedMultigraph Γ O).outdeg v - 1)! : ℤ) := by
  obtain ⟨hGc, hcard, hbal, _⟩ := isEulerianOrientation_toDirectedMultigraph Γ hconn hE hO
  exact best_formula_det (toDirectedMultigraph Γ O) hGc hcard hbal w

/-! #### Undirected Serre Eulerian Circuits and Sum over Eulerian Orientations -/

/-- The dart digraph of a Serre graph `Γ`. -/
@[expose] def toDartDigraph (Γ : TauCeti.SerreGraph) : DirectedMultigraph Γ.V Γ.E where
  src := Γ.src
  tgt := Γ.tgt

/-- An undirected Eulerian circuit on a Serre graph `Γ` is a closed walk of darts traversing every
undirected edge (`Γ.Edge`) of `Γ` exactly once. -/
@[ext] structure SerreEulerianCircuit (Γ : TauCeti.SerreGraph) where
  /-- Ordered list of oriented darts traversed by the circuit. -/
  darts : List Γ.E
  /-- Consecutive darts meet head-to-tail, wrapping from the last dart back to the first. -/
  isClosed : IsClosedEdgeWalk (toDartDigraph Γ) darts
  /-- Every undirected edge is traversed at most once. -/
  nodup_edge : (darts.map Γ.edge).Nodup
  /-- Every undirected edge of `Γ` is traversed. -/
  mem_all_edge : ∀ q : Γ.Edge, q ∈ darts.map Γ.edge

namespace SerreEulerianCircuit

/-- The dart list of a `SerreEulerianCircuit` is duplicate-free. -/
theorem nodup {Γ : TauCeti.SerreGraph} (c : SerreEulerianCircuit Γ) : c.darts.Nodup :=
  List.Nodup.of_map Γ.edge c.nodup_edge

/-- A `SerreEulerianCircuit` has no backtracks (`darts[i + 1] ≠ Γ.rev darts[i]`). -/
theorem no_backtrack {Γ : TauCeti.SerreGraph} (c : SerreEulerianCircuit Γ)
    (i : ℕ) (hi : i + 1 < c.darts.length) :
    c.darts[i + 1]'hi ≠ Γ.rev (c.darts[i]'(Nat.lt_of_succ_lt hi)) := by
  intro heq
  have hmap : (c.darts.map Γ.edge)[i]'(by simp; omega) =
      (c.darts.map Γ.edge)[i + 1]'(by simp; omega) := by simp [heq, Γ.edge_rev]
  have heq_idx := (c.nodup_edge).getElem_inj_iff.mp hmap; omega

/-- A nonempty `SerreEulerianCircuit` has no tail (`darts.getLast ≠ Γ.rev darts.head`). -/
theorem no_tail {Γ : TauCeti.SerreGraph} (c : SerreEulerianCircuit Γ) (hne : c.darts ≠ []) :
    c.darts.getLast hne ≠ Γ.rev (c.darts.head hne) := by
  intro heq
  rcases hlen : c.darts.length with _ | _ | k
  · exact hne (List.eq_nil_of_length_eq_zero hlen)
  · obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlen
    simp only [he, List.getLast_singleton, List.head_cons] at heq; exact Γ.rev_ne e heq.symm
  · have hmap : (c.darts.map Γ.edge)[0]'(by simp [hlen]) =
        (c.darts.map Γ.edge)[c.darts.length - 1]'(by simp [hlen]) := by
      simp only [List.getElem_map]
      rw [← List.head_eq_getElem hne, ← List.getLast_eq_getElem hne, heq, Γ.edge_rev]
    have heq_idx := (c.nodup_edge).getElem_inj_iff.mp hmap; omega

/-- Rotating the dart list of a `SerreEulerianCircuit` yields another circuit. -/
def rotate {Γ : TauCeti.SerreGraph} (c : SerreEulerianCircuit Γ) (k : ℕ) :
    SerreEulerianCircuit Γ where
  darts := c.darts.rotate k
  isClosed := (isClosedEdgeWalk_rotate (toDartDigraph Γ) c.darts k).mpr c.isClosed
  nodup_edge := by rw [List.map_rotate]; exact List.nodup_rotate.mpr c.nodup_edge
  mem_all_edge q := by rw [List.map_rotate, List.mem_rotate]; exact c.mem_all_edge q

@[simp] theorem rotate_darts {Γ : TauCeti.SerreGraph} (c : SerreEulerianCircuit Γ) (k : ℕ) :
    (c.rotate k).darts = c.darts.rotate k := (rfl)

end SerreEulerianCircuit

/-- Scoped finiteness of undirected edges `Γ.Edge` for a finite Serre graph `Γ`. -/
noncomputable scoped instance instFintypeSerreEdge (Γ : TauCeti.SerreGraph) [Fintype Γ.E] :
    Fintype Γ.Edge :=
  let _ : DecidableEq Γ.Edge := Classical.decEq _; Fintype.ofSurjective Γ.edge Γ.edge_surjective

instance instDecidableEqSerreEulerianCircuit (Γ : TauCeti.SerreGraph) [DecidableEq Γ.E] :
    DecidableEq (SerreEulerianCircuit Γ) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.darts = c₂.darts)
    ⟨fun h ↦ SerreEulerianCircuit.ext h, fun h ↦ congrArg SerreEulerianCircuit.darts h⟩

noncomputable instance instFintypeSerreEulerianCircuit (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] :
    Fintype (SerreEulerianCircuit Γ) :=
  let _ := Classical.propDecidable
  Fintype.ofEquiv {l : {l : List Γ.E // l.Nodup} // IsClosedEdgeWalk (toDartDigraph Γ) l.1 ∧
      (l.1.map Γ.edge).Nodup ∧ ∀ q : Γ.Edge, q ∈ l.1.map Γ.edge}
    { toFun := fun l ↦ ⟨l.1.1, l.2.1, l.2.2.1, l.2.2.2⟩
      invFun := fun c ↦ ⟨⟨c.darts, c.nodup⟩, c.isClosed, c.nodup_edge, c.mem_all_edge⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Cyclic rotation equivalence relation on `SerreEulerianCircuit Γ`. -/
@[expose] def serreEulerianCircuitSetoid (Γ : TauCeti.SerreGraph) :
    Setoid (SerreEulerianCircuit Γ) where
  r c₁ c₂ := c₁.darts ~r c₂.darts
  iseqv := ⟨fun c ↦ List.IsRotated.refl c.darts, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Undirected Eulerian cycles on a Serre graph `Γ`. -/
abbrev SerreEulerianCycle (Γ : TauCeti.SerreGraph) : Type _ :=
  Quotient (serreEulerianCircuitSetoid Γ)

instance instDecidableRelSerreEulerianCircuitSetoid (Γ : TauCeti.SerreGraph) [DecidableEq Γ.E] :
    DecidableRel (serreEulerianCircuitSetoid Γ).r :=
  fun c₁ c₂ ↦ List.isRotatedDecidable c₁.darts c₂.darts

instance instDecidableEqSerreEulerianCycle (Γ : TauCeti.SerreGraph) [DecidableEq Γ.E] :
    DecidableEq (SerreEulerianCycle Γ) := Quotient.decidableEq

noncomputable instance instFintypeSerreEulerianCycle (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.E] :
    Fintype (SerreEulerianCycle Γ) := Quotient.fintype (serreEulerianCircuitSetoid Γ)

/-- Number of undirected Eulerian cycles on a Serre graph `Γ`. -/
@[expose] noncomputable def serreEc (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.E] : ℕ :=
  Fintype.card (SerreEulerianCycle Γ)

private theorem map_val_attachWith {α : Type*} (l : List α) {p : α → Prop} (h : ∀ a ∈ l, p a) :
    (l.attachWith p h).map Subtype.val = l :=
  (List.attachWith_map_val h).trans (List.map_id l)

private theorem card_filter_eq_card_fin_filter {V E : Type*} [DecidableEq V]
    (l : List E) (hnd : l.Nodup) (f : E → V) (v : V) :
    (l.filter (fun e ↦ decide (f e = v))).length =
      (Finset.univ.filter fun i : Fin l.length ↦ f (l[i.1]'i.2) = v).card := by
  classical
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  refine (Finset.card_bij (fun i _ ↦ l[i.1]'i.2)
    (fun i hi ↦ by simp_all [List.getElem_mem])
    (fun _ _ _ _ h ↦ Fin.ext ((hnd.getElem_inj_iff).mp h))
    (fun e he ↦ by
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩)).symm

private theorem isEulerianOrientation_of_serreEulerianCircuit (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] (c : SerreEulerianCircuit Γ) :
    IsEulerianOrientation Γ {e : Γ.E | e ∈ c.darts} := by
  classical
  have hOr : Γ.IsOrientation {e : Γ.E | e ∈ c.darts} :=
    (TauCeti.SerreGraph.isOrientation_iff Γ _).mpr fun e ↦ ⟨fun he hrev ↦ by
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem he
      obtain ⟨j, hj, hrevj⟩ := List.getElem_of_mem hrev
      have hmap : (c.darts.map Γ.edge)[i]'(by simp [hi]) =
          (c.darts.map Γ.edge)[j]'(by simp [hj]) := by simp [hei, hrevj, Γ.edge_rev]
      have hij : i = j := (c.nodup_edge).getElem_inj_iff.mp hmap
      subst hij; rw [hei] at hrevj; exact Γ.rev_ne e hrevj.symm,
      fun hnot ↦ by
        obtain ⟨f, hf, hfe⟩ := List.mem_map.mp (c.mem_all_edge (Γ.edge e))
        rcases (Γ.edge_eq_iff f e).mp hfe with rfl | rfl <;> [exact hf; exact absurd hf hnot]⟩
  refine (isEulerianOrientation_iff Γ {e : Γ.E | e ∈ c.darts}).mpr ⟨hOr, fun v ↦ ?_⟩
  let D := toDirectedMultigraph Γ {e : Γ.E | e ∈ c.darts}
  have card_deg : ∀ (f : Γ.E → Γ.V),
      (Finset.univ.filter fun e : {e : Γ.E // e ∈ {e | e ∈ c.darts}} ↦ f e.1 = v).card =
        (c.darts.filter (fun e ↦ decide (f e = v))).length := fun f ↦ by
    rw [← List.toFinset_card_of_nodup (c.nodup.filter _)]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨e.2, he⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ by
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
        exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩)
  rw [D.outdeg_def, D.outEdges_def, D.indeg_def, D.inEdges_def]
  change (Finset.univ.filter fun e : {e : Γ.E // e ∈ {e | e ∈ c.darts}} ↦ Γ.src e.1 = v).card =
    (Finset.univ.filter fun e : {e : Γ.E // e ∈ {e | e ∈ c.darts}} ↦ Γ.tgt e.1 = v).card
  rw [card_deg Γ.src, card_deg Γ.tgt,
    card_filter_eq_card_fin_filter c.darts c.nodup Γ.src v,
    card_filter_eq_card_fin_filter c.darts c.nodup Γ.tgt v]
  rcases Nat.eq_zero_or_pos c.darts.length with h0 | hpos
  · simp [h0]
  · let σ : Fin c.darts.length ≃ Fin c.darts.length :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % c.darts.length, Nat.mod_lt _ hpos⟩
        invFun := fun i ↦ ⟨(i.1 + c.darts.length - 1) % c.darts.length, Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ Fin.ext (by
          dsimp; by_cases hi : i.1 + 1 < c.darts.length
          · rw [Nat.mod_eq_of_lt hi,
              show i.1 + 1 + c.darts.length - 1 = c.darts.length + i.1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
          · have hi_eq : i.1 + 1 = c.darts.length := by omega
            simp [hi_eq, Nat.mod_eq_of_lt (by omega : c.darts.length - 1 < c.darts.length)]; omega)
        right_inv := fun i ↦ Fin.ext (by
          dsimp; by_cases hi : i.1 = 0
          · simp [hi, Nat.mod_eq_of_lt (by omega : c.darts.length - 1 < c.darts.length),
              show c.darts.length - 1 + 1 = c.darts.length by omega, Nat.mod_self]
          · rw [show i.1 + c.darts.length - 1 = c.darts.length + (i.1 - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < c.darts.length),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]) }
    have hσ_val : ∀ k : Fin c.darts.length, (σ k).1 = (k.1 + 1) % c.darts.length := fun _ ↦ rfl
    refine (Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hs := list_getElem_congr (σ i).2 (Nat.mod_lt _ hpos) (hσ_val i)
        exact hs ▸ ((c.isClosed i).symm.trans hi))
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hs := list_getElem_congr (Nat.mod_lt _ hpos) j.2
          ((hσ_val (σ.symm j)).symm.trans (congrArg Fin.val (σ.apply_symm_apply j)))
        exact (c.isClosed (σ.symm j)).trans (hs ▸ (Finset.mem_filter.mp hj).2)⟩,
        σ.apply_symm_apply j⟩)).symm

/-- Bijection between undirected Eulerian circuits on `Γ` and pairs of an Eulerian orientation
`O` together with a directed Eulerian circuit on `toDirectedMultigraph Γ O`. -/
noncomputable def serreEulerianCircuitEquivSigmaDir (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    SerreEulerianCircuit Γ ≃
      Σ O : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)},
        DirEulerianCircuit (toDirectedMultigraph Γ (O : Set Γ.E)) where
  toFun c :=
    let O : Finset Γ.E := c.darts.toFinset
    have hO : IsEulerianOrientation Γ (O : Set Γ.E) := by
      have hset : (O : Set Γ.E) = {e : Γ.E | e ∈ c.darts} := by ext e; simp [O]
      rw [hset]; exact isEulerianOrientation_of_serreEulerianCircuit Γ c
    let edges : List {e : Γ.E // e ∈ (O : Set Γ.E)} :=
      c.darts.attachWith (fun e ↦ e ∈ (O : Set Γ.E)) fun e he ↦ by simp [O, he]
    have hmap : edges.map Subtype.val = c.darts := map_val_attachWith _ _
    have hclosed : IsClosedEdgeWalk (toDirectedMultigraph Γ (O : Set Γ.E)) edges := fun i ↦ by
      have hi : i.1 < c.darts.length := by simpa [edges] using i.2
      have hlen : edges.length = c.darts.length := by simp [edges]
      have h1 : (edges[i.1]'i.2).1 = c.darts[i.1]'hi := by simp [edges]
      have h2 : (edges[(i.1 + 1) % edges.length]'(Nat.mod_lt _ (Fin.pos i))).1 =
          c.darts[(i.1 + 1) % c.darts.length]'(Nat.mod_lt _ (Fin.pos ⟨i.1, hi⟩)) := by
        have hval := congrArg Subtype.val (list_getElem_congr (Nat.mod_lt _ (Fin.pos i))
          (by simpa [edges] using Nat.mod_lt (i.1 + 1) (Fin.pos ⟨i.1, hi⟩))
          (congrArg ((i.1 + 1) % ·) hlen))
        simp [edges] at hval ⊢
      exact (congrArg Γ.tgt h1).trans ((c.isClosed ⟨i.1, hi⟩).trans (congrArg Γ.src h2.symm))
    have hnd : edges.Nodup := List.Nodup.of_map Subtype.val (hmap ▸ c.nodup)
    have hmem : ∀ e : {e : Γ.E // e ∈ (O : Set Γ.E)}, e ∈ edges := fun e ↦ by
      obtain ⟨e', he', heq⟩ := List.mem_map.mp (by rw [hmap]; simpa [O] using e.2)
      exact (Subtype.ext heq) ▸ he'
    ⟨⟨O, hO⟩, ⟨edges, hclosed, hnd, hmem⟩⟩
  invFun p :=
    let O := p.1.1; let hO := ((isEulerianOrientation_iff Γ (O : Set Γ.E)).mp p.1.2).1
    let c := p.2; let darts := c.edges.map Subtype.val
    have hclosed : IsClosedEdgeWalk (toDartDigraph Γ) darts := fun i ↦ by
      have hi : i.1 < c.edges.length := by simpa [darts] using i.2
      simp only [darts, List.getElem_map, toDartDigraph]
      exact (c.isClosed ⟨i.1, hi⟩).trans (congrArg
        (fun x : {e : Γ.E // e ∈ (O : Set Γ.E)} ↦ Γ.src x.1)
        (list_getElem_congr (Nat.mod_lt _ (Fin.pos ⟨i.1, hi⟩))
          (by simpa [darts] using Nat.mod_lt _ (Fin.pos i)) (by simp [darts])))
    have hnd_edge : (darts.map Γ.edge).Nodup := by
      have hinj : Function.Injective (fun e : {e : Γ.E // e ∈ (O : Set Γ.E)} ↦ Γ.edge e.1) := by
        intro e₁ e₂ heq; apply Subtype.ext
        rcases (Γ.edge_eq_iff e₁.1 e₂.1).mp heq with h | hrev
        · exact h
        · exact absurd (hrev ▸ e₁.2)
            (TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e₂.1 e₂.2)
      rw [show darts.map Γ.edge = c.edges.map (fun e ↦ Γ.edge e.1) from by simp [darts]]
      exact c.nodup.map hinj
    have hmem_edge : ∀ q : Γ.Edge, q ∈ darts.map Γ.edge := fun q ↦ by
      obtain ⟨e, rfl⟩ := Γ.edge_surjective q
      by_cases he : e ∈ (O : Set Γ.E)
      · exact List.mem_map.mpr ⟨e, List.mem_map.mpr ⟨⟨e, he⟩, c.mem_all ⟨e, he⟩, rfl⟩, rfl⟩
      · have hrev : Γ.rev e ∈ (O : Set Γ.E) :=
          (TauCeti.SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
        exact List.mem_map.mpr ⟨Γ.rev e, List.mem_map.mpr
          ⟨⟨Γ.rev e, hrev⟩, c.mem_all ⟨Γ.rev e, hrev⟩, rfl⟩, Γ.edge_rev e⟩
    ⟨darts, hclosed, hnd_edge, hmem_edge⟩
  left_inv c := by apply SerreEulerianCircuit.ext; exact map_val_attachWith _ _
  right_inv p := by
    rcases p with ⟨⟨O, hO⟩, c⟩
    have hO_eq : (c.edges.map Subtype.val).toFinset = O := by
      ext e
      exact ⟨fun he ↦ by
          rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨e', _, rfl⟩; exact e'.2,
        fun he ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨e, he⟩, c.mem_all ⟨e, he⟩, rfl⟩)⟩
    refine sigma_ext_eqRec (Subtype.ext hO_eq) ?_
    apply DirEulerianCircuit.ext; apply List.map_injective_iff.mpr Subtype.val_injective
    have hmap_rec : ∀ (O₁ O₂ : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)})
        (h : O₁ = O₂) (c' : DirEulerianCircuit (toDirectedMultigraph Γ (O₁.1 : Set Γ.E))),
        (h ▸ c' : DirEulerianCircuit (toDirectedMultigraph Γ (O₂.1 : Set Γ.E))).edges.map
          Subtype.val = c'.edges.map Subtype.val := by
      intro O₁ O₂ h _; subst h; rfl
    rw [hmap_rec _ ⟨O, hO⟩ (Subtype.ext hO_eq)]; exact map_val_attachWith _ _

private theorem eqRec_dirEulerianCycle_mk (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V]
    (O₁ O₂ : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)}) (h : O₁ = O₂)
    (d₁ : DirEulerianCircuit (toDirectedMultigraph Γ (O₁.1 : Set Γ.E)))
    (d₂ : DirEulerianCircuit (toDirectedMultigraph Γ (O₂.1 : Set Γ.E)))
    (hrot : (d₁.edges.map Subtype.val) ~r (d₂.edges.map Subtype.val)) :
    (h ▸ Quotient.mk (dirEulerianCircuitSetoid _) d₁ :
      DirEulerianCycle (toDirectedMultigraph Γ (O₂.1 : Set Γ.E))) =
      Quotient.mk (dirEulerianCircuitSetoid _) d₂ := by
  subst h; apply Quotient.sound; obtain ⟨k, hk⟩ := hrot
  refine ⟨k, List.map_injective_iff.mpr Subtype.val_injective ?_⟩; rw [List.map_rotate]; exact hk

private theorem serreEulerianCircuitEquivSigmaDir_fst (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (c : SerreEulerianCircuit Γ) :
    (serreEulerianCircuitEquivSigmaDir Γ c).1.1 = c.darts.toFinset := rfl

/-- Bijection between undirected Eulerian cycles on `Γ` and pairs of an Eulerian orientation
`O` together with a directed Eulerian cycle on `toDirectedMultigraph Γ O`. -/
noncomputable def serreEulerianCycleEquivSigmaDir (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    SerreEulerianCycle Γ ≃
      Σ O : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)},
        DirEulerianCycle (toDirectedMultigraph Γ (O : Set Γ.E)) where
  toFun := Quotient.lift
    (fun c ↦ let p := serreEulerianCircuitEquivSigmaDir Γ c
      ⟨p.1, Quotient.mk (dirEulerianCircuitSetoid _) p.2⟩)
    (fun c₁ c₂ (hrot : c₁.darts ~r c₂.darts) ↦ by
      have hO_eq : (serreEulerianCircuitEquivSigmaDir Γ c₁).1 =
          (serreEulerianCircuitEquivSigmaDir Γ c₂).1 := by
        apply Subtype.ext
        rw [serreEulerianCircuitEquivSigmaDir_fst, serreEulerianCircuitEquivSigmaDir_fst]
        ext e; simp only [List.mem_toFinset]; exact hrot.mem_iff
      refine sigma_ext_eqRec hO_eq (eqRec_dirEulerianCycle_mk Γ _ _ hO_eq _ _ ?_)
      have hm₁ : (serreEulerianCircuitEquivSigmaDir Γ c₁).2.edges.map Subtype.val = c₁.darts :=
        map_val_attachWith _ _
      have hm₂ : (serreEulerianCircuitEquivSigmaDir Γ c₂).2.edges.map Subtype.val = c₂.darts :=
        map_val_attachWith _ _
      rw [hm₁, hm₂]; exact hrot)
  invFun p := Quotient.mk (serreEulerianCircuitSetoid Γ)
    ((serreEulerianCircuitEquivSigmaDir Γ).symm ⟨p.1, Quotient.out p.2⟩)
  left_inv q := Quotient.inductionOn q fun c ↦ Quotient.sound <| by
    let p := serreEulerianCircuitEquivSigmaDir Γ c
    have hrot_e : (Quotient.out (Quotient.mk (dirEulerianCircuitSetoid _) p.2)).edges ~r
        p.2.edges :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (dirEulerianCircuitSetoid _) p.2))
    have hc_eq : ((serreEulerianCircuitEquivSigmaDir Γ).symm p).darts = c.darts :=
      congrArg SerreEulerianCircuit.darts ((serreEulerianCircuitEquivSigmaDir Γ).left_inv c)
    change ((serreEulerianCircuitEquivSigmaDir Γ).symm ⟨p.1, Quotient.out _⟩).darts ~r c.darts
    rw [← hc_eq]; exact hrot_e.map Subtype.val
  right_inv p := by
    rcases p with ⟨O, q⟩
    induction q using Quotient.inductionOn with
    | _ c =>
      let c_out := Quotient.out (Quotient.mk (dirEulerianCircuitSetoid _) c)
      let s := (serreEulerianCircuitEquivSigmaDir Γ).symm ⟨O, c_out⟩
      have hs := (serreEulerianCircuitEquivSigmaDir Γ).apply_symm_apply ⟨O, c_out⟩
      have hO_eq : (serreEulerianCircuitEquivSigmaDir Γ s).1 = O := congrArg Sigma.fst hs
      refine sigma_ext_eqRec hO_eq (eqRec_dirEulerianCycle_mk Γ _ O hO_eq _ c ?_)
      have hmap1 : (serreEulerianCircuitEquivSigmaDir Γ s).2.edges.map Subtype.val = s.darts :=
        map_val_attachWith _ _
      have hrot_c : c_out.edges ~r c.edges :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (dirEulerianCircuitSetoid _) c))
      rw [hmap1]; exact hrot_c.map Subtype.val

/-- The total number of undirected Eulerian cycles on a Serre graph `Γ` equals the sum of
directed Eulerian cycle counts over all Eulerian orientations of `Γ`. -/
theorem serreEc_eq_sum_dirEc (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] :
    let _ : Fintype {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)} :=
      @Subtype.fintype _ _ (Classical.decPred _) _
    serreEc Γ =
      ∑ O : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)},
        dirEc (toDirectedMultigraph Γ (O.1 : Set Γ.E)) := by
  classical
  let _ : Fintype {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)} :=
    @Subtype.fintype _ _ (Classical.decPred _) _
  rw [serreEc, Fintype.card_congr (serreEulerianCycleEquivSigmaDir Γ), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun O _ ↦ ?_; rw [dirEc_def]

/-- Combination of the orientation sum decomposition with the BEST theorem on a connected finite
Serre graph `Γ` with at least one edge. -/
theorem serreEc_eq_sum_best (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hconn : Γ.Connected) (hE : 1 ≤ Fintype.card Γ.E) (w : Γ.V) :
    let _ : Fintype {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)} :=
      @Subtype.fintype _ _ (Classical.decPred _) _
    serreEc Γ =
      ∑ O : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)},
        let _ : Fintype {e : Γ.E // e ∈ (O.1 : Set Γ.E)} :=
          @Subtype.fintype _ _ (Classical.decPred _) _
        inArborescenceCount (toDirectedMultigraph Γ (O.1 : Set Γ.E)) w *
          ∏ v : Γ.V, ((toDirectedMultigraph Γ (O.1 : Set Γ.E)).outdeg v - 1)! := by
  classical
  dsimp only; rw [serreEc_eq_sum_dirEc Γ]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  have h := best_formula_serre Γ hconn hE O.2 w; convert h

end SerreBridge

/-! ### Equivalence Between `ClosedWalk`-Based and List-Based Eulerian Counts -/

section WalkListBridge

private theorem isClosedEdgeWalk_ofFn_iff {Γ : TauCeti.SerreGraph} {m : ℕ}
    (hm : 1 ≤ m) (d : Fin m → Γ.E) :
    IsClosedEdgeWalk (toDartDigraph Γ) (List.ofFn d) ↔
      Γ.tgt (d ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) = Γ.src (d ⟨0, hm⟩) ∧
        ∀ (i : ℕ) (hi : i + 1 < m),
          Γ.tgt (d ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (d ⟨i + 1, hi⟩) := by
  have hne : List.ofFn d ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  rw [isClosedEdgeWalk_iff_getElem hne, and_comm]
  refine and_congr ?_ ?_
  · rw [List.getLast_eq_getElem, List.head_eq_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn, toDartDigraph]
  · refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hi' : i + 1 < (List.ofFn d).length := by simp [hi]
      simpa [toDartDigraph] using h i hi'
    · simp only [List.length_ofFn] at hi
      simpa [toDartDigraph] using h i hi

/-- When `1 ≤ Fintype.card Γ.Edge`, `EulerianCircuit Γ` is equivalent to
`SerreEulerianCircuit Γ`. -/
noncomputable def eulerianCircuitEquivSerre (Γ : TauCeti.SerreGraph) [Fintype Γ.Edge]
    (hm : 1 ≤ Fintype.card Γ.Edge) :
    EulerianCircuit Γ ≃ SerreEulerianCircuit Γ where
  toFun c :=
    { darts := c.toList
      isClosed := (isClosedEdgeWalk_ofFn_iff hm c.darts).mpr
        ⟨(c.tgt_last hm).trans (c.src_zero hm).symm, c.step⟩
      nodup_edge := by
        rw [ClosedWalk.toList_def, List.map_ofFn]
        exact List.nodup_ofFn.mpr c.bijective_edge.injective
      mem_all_edge := fun q => by
        rw [ClosedWalk.toList_def, List.map_ofFn, List.mem_ofFn]
        exact c.bijective_edge.surjective q }
  invFun s :=
    have hlen : s.darts.length = Fintype.card Γ.Edge := by
      classical
      have hset : (s.darts.map Γ.edge).toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun q => List.mem_toFinset.mpr (s.mem_all_edge q)
      rw [← List.length_map Γ.edge, ← List.toFinset_card_of_nodup s.nodup_edge, hset,
        Finset.card_univ]
    let d : Fin (Fintype.card Γ.Edge) → Γ.E := fun i => s.darts[i.1]'(i.2.trans_eq hlen.symm)
    have hof : List.ofFn d = s.darts :=
      List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => by simp [d]
    have hc := (isClosedEdgeWalk_ofFn_iff hm d).mp (hof ▸ s.isClosed)
    { base := Γ.src (d ⟨0, hm⟩)
      darts := d
      src_zero := fun _ => rfl
      tgt_last := fun _ => hc.1
      step := hc.2
      bijective_edge := by
        rw [Fintype.bijective_iff_surjective_and_card]
        refine ⟨fun q => ?_, Fintype.card_fin _⟩
        have hmem : q ∈ (List.ofFn d).map Γ.edge := hof ▸ s.mem_all_edge q
        rwa [List.map_ofFn, List.mem_ofFn] at hmem }
  left_inv c := EulerianCircuit.ext Γ
    (by
      have h0 : c.toList[0]'(by simp; omega) = c.darts ⟨0, hm⟩ := by
        change (List.ofFn c.darts)[0]'(by simp; omega) = c.darts ⟨0, hm⟩
        exact List.getElem_ofFn _
      dsimp; rw [h0]; exact c.src_zero hm)
    (funext fun i => by
      change (List.ofFn c.darts)[i.1]'(by simp) = c.darts i; exact List.getElem_ofFn _)
  right_inv s := by
    apply SerreEulerianCircuit.ext
    have hlen : s.darts.length = Fintype.card Γ.Edge := by
      classical
      have hset : (s.darts.map Γ.edge).toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun q => List.mem_toFinset.mpr (s.mem_all_edge q)
      rw [← List.length_map Γ.edge, ← List.toFinset_card_of_nodup s.nodup_edge, hset,
        Finset.card_univ]
    exact List.ext_getElem (by simp [ClosedWalk.toList_def, hlen]) fun i hi₁ hi₂ => by
      simp [ClosedWalk.toList_def]

private theorem eulerianCircuitEquivSerre_darts (Γ : TauCeti.SerreGraph) [Fintype Γ.Edge]
    (hm : 1 ≤ Fintype.card Γ.Edge) (c : EulerianCircuit Γ) :
    (eulerianCircuitEquivSerre Γ hm c).darts = c.toList := (rfl)

/-- For `1 ≤ m = Fintype.card Γ.Edge`, `ec Γ = serreEc Γ`. -/
theorem ec_eq_serreEc (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    ec Γ = serreEc Γ := by
  have hmE : 1 ≤ Fintype.card Γ.E := by
    have h := card_darts_eq_two_mul_card_edge Γ; omega
  have h1 := card_eulerianCircuit_eq_card_mul_ec Γ hm
  have hserre_len : ∀ s : SerreEulerianCircuit Γ, s.darts.length = Fintype.card Γ.Edge :=
    fun s => by
      have hap : ((eulerianCircuitEquivSerre Γ hm).symm s).toList = s.darts :=
        (eulerianCircuitEquivSerre_darts Γ hm _).symm.trans
          (congrArg SerreEulerianCircuit.darts
            ((eulerianCircuitEquivSerre Γ hm).apply_symm_apply s))
      rw [← hap]; exact ((eulerianCircuitEquivSerre Γ hm).symm s).toClosedWalk.toList_length
  have h2 : Fintype.card (SerreEulerianCircuit Γ) = Fintype.card Γ.Edge * serreEc Γ := by
    let _ : NeZero (Fintype.card Γ.Edge) := ⟨Nat.ne_of_gt hm⟩
    let φ : SerreEulerianCycle Γ × Fin (Fintype.card Γ.Edge) → SerreEulerianCircuit Γ :=
      fun p => p.1.out.rotate p.2.1
    have hφ : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h
        have hq : q₁ = q₂ := by
          have hr₁ : (serreEulerianCircuitSetoid Γ).r q₁.out (q₁.out.rotate k₁.1) :=
            ⟨k₁.1, rfl⟩
          have hr₂ : (serreEulerianCircuitSetoid Γ).r q₂.out (q₂.out.rotate k₂.1) :=
            ⟨k₂.1, rfl⟩
          have hm₁ : Quotient.mk (serreEulerianCircuitSetoid Γ) (q₁.out.rotate k₁.1) = q₁ :=
            (Quotient.sound hr₁).symm.trans (Quotient.out_eq q₁)
          have hm₂ : Quotient.mk (serreEulerianCircuitSetoid Γ) (q₂.out.rotate k₂.1) = q₂ :=
            (Quotient.sound hr₂).symm.trans (Quotient.out_eq q₂)
          exact hm₁.symm.trans ((congrArg (Quotient.mk _) h).trans hm₂)
        subst hq
        have hd : q₁.out.darts.rotate k₁.1 = q₁.out.darts.rotate k₂.1 :=
          congrArg SerreEulerianCircuit.darts h
        have hlen := hserre_len q₁.out
        have hget : (q₁.out.darts.rotate k₁.1)[0]'(by simp [hlen]; omega) =
            (q₁.out.darts.rotate k₂.1)[0]'(by simp [hlen]; omega) := by
          simp_rw [hd]
        rw [List.getElem_rotate, List.getElem_rotate] at hget
        have hinj_idx : (0 + k₁.1) % q₁.out.darts.length = (0 + k₂.1) % q₁.out.darts.length :=
          (q₁.out.nodup.getElem_inj_iff).mp hget
        rw [hlen, zero_add, zero_add, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hinj_idx
        exact congrArg (Prod.mk q₁) (Fin.ext hinj_idx)
      · intro s
        obtain ⟨k, hk⟩ :=
          Quotient.exact (Quotient.out_eq (Quotient.mk (serreEulerianCircuitSetoid Γ) s))
        have hlen := hserre_len (Quotient.mk (serreEulerianCircuitSetoid Γ) s).out
        refine ⟨(Quotient.mk (serreEulerianCircuitSetoid Γ) s,
          ⟨k % Fintype.card Γ.Edge, Nat.mod_lt k hm⟩), ?_⟩
        apply SerreEulerianCircuit.ext
        change (Quotient.mk _ s).out.darts.rotate (k % Fintype.card Γ.Edge) = s.darts
        rw [← hlen, List.rotate_mod]; exact hk
    rw [← Fintype.card_congr (Equiv.ofBijective φ hφ), Fintype.card_prod, Fintype.card_fin,
      mul_comm, serreEc]
  have hcard_eq : Fintype.card (EulerianCircuit Γ) = Fintype.card (SerreEulerianCircuit Γ) :=
    Fintype.card_congr (eulerianCircuitEquivSerre Γ hm)
  exact Nat.eq_of_mul_eq_mul_left hm (h1.symm.trans (hcard_eq.trans h2))

private def serreOfDir (Γ : TauCeti.SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (d : DirEulerianCircuit (toDirectedMultigraph Γ O)) : SerreEulerianCircuit Γ where
  darts := d.edges.map Subtype.val
  isClosed := fun i => by
    have hi : i.1 < d.edges.length := by simpa using i.2
    simp only [List.getElem_map, toDartDigraph]
    exact (d.isClosed ⟨i.1, hi⟩).trans (congrArg (fun x : O => Γ.src x.1)
      (list_getElem_congr (Nat.mod_lt _ (Fin.pos ⟨i.1, hi⟩))
        (by simpa using Nat.mod_lt _ (Fin.pos i)) (by simp)))
  nodup_edge := by
    have hinj : Function.Injective (fun e : O => Γ.edge e.1) := by
      intro e₁ e₂ heq; apply Subtype.ext
      rcases (Γ.edge_eq_iff e₁.1 e₂.1).mp heq with h | h
      · exact h
      · exact False.elim
          (TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e₂.1 e₂.2 (h ▸ e₁.2))
    rw [List.map_map]; exact d.nodup.map hinj
  mem_all_edge := fun q => by
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q
    by_cases he : e ∈ O
    · exact List.mem_map.mpr ⟨e, List.mem_map.mpr ⟨⟨e, he⟩, d.mem_all ⟨e, he⟩, rfl⟩, rfl⟩
    · have hrev : Γ.rev e ∈ O :=
        (TauCeti.SerreGraph.IsOrientation.mem_rev_iff Γ hO e).mpr he
      exact List.mem_map.mpr ⟨Γ.rev e, List.mem_map.mpr
        ⟨⟨Γ.rev e, hrev⟩, d.mem_all ⟨Γ.rev e, hrev⟩, rfl⟩, Γ.edge_rev e⟩

/-- For an orientation `O` and `1 ≤ m = Fintype.card Γ.Edge`, `DirectedEulerianCircuit Γ O` is
equivalent to `DirEulerianCircuit (toDirectedMultigraph Γ O)`. -/
noncomputable def directedEulerianCircuitEquivDir (Γ : TauCeti.SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) [Fintype Γ.Edge] (hm : 1 ≤ Fintype.card Γ.Edge) :
    DirectedEulerianCircuit Γ O ≃ DirEulerianCircuit (toDirectedMultigraph Γ O) where
  toFun c :=
    { edges := (List.ofFn fun i : Fin (Fintype.card Γ.Edge) => ⟨c.darts i, c.mem_orientation i⟩)
      isClosed := by
        have hlen : (List.ofFn fun i : Fin (Fintype.card Γ.Edge) =>
            (⟨c.darts i, c.mem_orientation i⟩ : O)).length = Fintype.card Γ.Edge :=
          List.length_ofFn
        intro i
        have hi : i.1 < Fintype.card Γ.Edge := by simpa [hlen] using i.2
        have h1 : ((List.ofFn fun j : Fin (Fintype.card Γ.Edge) =>
            (⟨c.darts j, c.mem_orientation j⟩ : O))[i.1]'i.2).1 = c.darts ⟨i.1, hi⟩ := by
          simp
        have h2 : ((List.ofFn fun j : Fin (Fintype.card Γ.Edge) =>
            (⟨c.darts j, c.mem_orientation j⟩ : O))[(i.1 + 1) % _]'(Nat.mod_lt _ (Fin.pos i))).1 =
            c.darts ⟨(i.1 + 1) % Fintype.card Γ.Edge, Nat.mod_lt _ hm⟩ := by
          have hval := congrArg Subtype.val (list_getElem_congr (Nat.mod_lt _ (Fin.pos i))
            (by simpa [hlen] using Nat.mod_lt (i.1 + 1) hm)
            (congrArg ((i.1 + 1) % ·) hlen))
          simp at hval ⊢
        simp only [toDirectedMultigraph_tgt, toDirectedMultigraph_src, h1, h2]
        let _ : NeZero (Fintype.card Γ.Edge) := ⟨Nat.ne_of_gt hm⟩
        have hstep := c.tgt_step_fin ⟨i.1, hi⟩
        convert hstep using 3; ext; simp [Fin.val_add]
      nodup := by
        rw [List.nodup_ofFn]
        intro i j hij
        exact c.bijective_edge.injective (congrArg (fun x : O => Γ.edge x.1) hij)
      mem_all := fun e => by
        rw [List.mem_ofFn]
        obtain ⟨i, hi⟩ := c.bijective_edge.surjective (Γ.edge e.1)
        refine ⟨i, Subtype.ext ?_⟩
        rcases (Γ.edge_eq_iff (c.darts i) e.1).mp hi with h | h
        · exact h
        · exact False.elim (TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2
            (h ▸ c.mem_orientation i)) }
  invFun d :=
    let s := serreOfDir Γ hO d
    let c := (eulerianCircuitEquivSerre Γ hm).symm s
    { toEulerianCircuit := c
      mem_orientation := fun i => by
        have hmem : c.darts i ∈ s.darts := by
          have h1 : c.darts i ∈ c.toList := List.mem_ofFn.mpr ⟨i, rfl⟩
          have h2 : c.toList = s.darts := (eulerianCircuitEquivSerre_darts Γ hm c).symm.trans
            (congrArg SerreEulerianCircuit.darts
              ((eulerianCircuitEquivSerre Γ hm).apply_symm_apply s))
          rwa [h2] at h1
        obtain ⟨e, _, heq⟩ := List.mem_map.mp hmem
        exact heq ▸ e.2 }
  left_inv c := by
    let d : DirEulerianCircuit (toDirectedMultigraph Γ O) :=
      { edges := List.ofFn fun i : Fin (Fintype.card Γ.Edge) => ⟨c.darts i, c.mem_orientation i⟩
        isClosed := by
          have hlen : (List.ofFn fun i : Fin (Fintype.card Γ.Edge) =>
              (⟨c.darts i, c.mem_orientation i⟩ : O)).length = Fintype.card Γ.Edge :=
            List.length_ofFn
          intro i
          have hi : i.1 < Fintype.card Γ.Edge := by simpa [hlen] using i.2
          have h1 : ((List.ofFn fun j : Fin (Fintype.card Γ.Edge) =>
              (⟨c.darts j, c.mem_orientation j⟩ : O))[i.1]'i.2).1 = c.darts ⟨i.1, hi⟩ := by
            simp
          have h2 : ((List.ofFn fun j : Fin (Fintype.card Γ.Edge) =>
              (⟨c.darts j, c.mem_orientation j⟩ : O))[(i.1 + 1) % _]'(Nat.mod_lt _ (Fin.pos i))).1 =
              c.darts ⟨(i.1 + 1) % Fintype.card Γ.Edge, Nat.mod_lt _ hm⟩ := by
            have hval := congrArg Subtype.val (list_getElem_congr (Nat.mod_lt _ (Fin.pos i))
              (by simpa [hlen] using Nat.mod_lt (i.1 + 1) hm)
              (congrArg ((i.1 + 1) % ·) hlen))
            simp at hval ⊢
          simp only [toDirectedMultigraph_tgt, toDirectedMultigraph_src, h1, h2]
          let _ : NeZero (Fintype.card Γ.Edge) := ⟨Nat.ne_of_gt hm⟩
          have hstep := c.tgt_step_fin ⟨i.1, hi⟩
          convert hstep using 3; ext; simp [Fin.val_add]
        nodup := by
          rw [List.nodup_ofFn]
          intro i j hij
          exact c.bijective_edge.injective (congrArg (fun x : O => Γ.edge x.1) hij)
        mem_all := fun e => by
          rw [List.mem_ofFn]
          obtain ⟨i, hi⟩ := c.bijective_edge.surjective (Γ.edge e.1)
          refine ⟨i, Subtype.ext ?_⟩
          rcases (Γ.edge_eq_iff (c.darts i) e.1).mp hi with h | h
          · exact h
          · exact False.elim (TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2
              (h ▸ c.mem_orientation i)) }
    have hs_eq : serreOfDir Γ hO d = eulerianCircuitEquivSerre Γ hm c.toEulerianCircuit := by
      apply SerreEulerianCircuit.ext
      dsimp [serreOfDir, d]; rw [List.map_ofFn]; rfl
    have hc_eq := (congrArg (eulerianCircuitEquivSerre Γ hm).symm hs_eq).trans
      ((eulerianCircuitEquivSerre Γ hm).symm_apply_apply c.toEulerianCircuit)
    exact DirectedEulerianCircuit.ext Γ (congrArg (fun x : EulerianCircuit Γ => x.base) hc_eq)
      (congrArg (fun x : EulerianCircuit Γ => x.darts) hc_eq)
  right_inv d := by
    apply DirEulerianCircuit.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.map_ofFn]
    exact (eulerianCircuitEquivSerre_darts Γ hm _).symm.trans
      (congrArg SerreEulerianCircuit.darts
        ((eulerianCircuitEquivSerre Γ hm).apply_symm_apply (serreOfDir Γ hO d)))

/-- For an orientation `O` and `1 ≤ m = Fintype.card Γ.Edge`,
`ecDir Γ O = dirEc (toDirectedMultigraph Γ O)`. -/
theorem ecDir_eq_dirEc (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) [Fintype {e : Γ.E // e ∈ O}] (hm : 1 ≤ Fintype.card Γ.Edge) :
    ecDir Γ O = dirEc (toDirectedMultigraph Γ O) := by
  have hmO : 1 ≤ Fintype.card {e : Γ.E // e ∈ O} := by
    rw [Fintype.card_congr (orientationEdgeEquiv Γ hO)]; exact hm
  have h1 := card_directedEulerianCircuit_eq_card_mul_ecDir Γ O hm
  have h2 := card_dirEulerianCircuit_eq (toDirectedMultigraph Γ O) hmO
  have hcardO : Fintype.card {e : Γ.E // e ∈ O} = Fintype.card Γ.Edge :=
    Fintype.card_congr (orientationEdgeEquiv Γ hO)
  have hcard_eq : Fintype.card (DirectedEulerianCircuit Γ O) =
      Fintype.card (DirEulerianCircuit (toDirectedMultigraph Γ O)) :=
    Fintype.card_congr (directedEulerianCircuitEquivDir Γ hO hm)
  rw [hcardO] at h2
  exact Nat.eq_of_mul_eq_mul_left hm (h1.symm.trans (hcard_eq.trans h2))

/-- **BEST Theorem (`T:best`) for `ecDir`**: for a connected finite Serre graph `Γ` with at
least one edge and an Eulerian orientation `O`, for any root vertex `w`,
`ecDir Γ O = inArborescenceCount (toDirectedMultigraph Γ O) w *
∏ v : Γ.V, ((toDirectedMultigraph Γ O).outdeg v - 1)!`. -/
theorem ecDir_eq_best (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] (hconn : Γ.Connected)
    (hm : 1 ≤ Fintype.card Γ.Edge) {O : Set Γ.E} (hO : IsEulerianOrientation Γ O)
    [Fintype {e : Γ.E // e ∈ O}] (w : Γ.V) :
    ecDir Γ O =
      inArborescenceCount (toDirectedMultigraph Γ O) w *
        ∏ v : Γ.V, ((toDirectedMultigraph Γ O).outdeg v - 1)! := by
  classical
  have hOr := ((isEulerianOrientation_iff Γ O).mp hO).1
  rw [ecDir_eq_dirEc Γ hOr hm]
  exact best_formula_serre Γ hconn (by have h := card_darts_eq_two_mul_card_edge Γ; omega) hO w

/-- Determinantal BEST formula for `ecDir Γ O`. -/
theorem ecDir_eq_best_det (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] (hconn : Γ.Connected)
    (hm : 1 ≤ Fintype.card Γ.Edge) {O : Set Γ.E} (hO : IsEulerianOrientation Γ O)
    [Fintype {e : Γ.E // e ∈ O}] (w : Γ.V) :
    (ecDir Γ O : ℤ) =
      (((toDirectedMultigraph Γ O).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Γ.V // v ≠ w} ↦ x.1) (fun x : {v : Γ.V // v ≠ w} ↦ x.1)).det *
        ∏ v : Γ.V, (((toDirectedMultigraph Γ O).outdeg v - 1)! : ℤ) := by
  classical
  have hOr := ((isEulerianOrientation_iff Γ O).mp hO).1
  rw [ecDir_eq_dirEc Γ hOr hm]
  exact best_formula_serre_det Γ hconn (by have h := card_darts_eq_two_mul_card_edge Γ; omega) hO w

/-- Orientation sum decomposition for `ec Γ`: for `1 ≤ Fintype.card Γ.Edge`,
`ec Γ = ∑ O ∈ EO(Γ), ecDir Γ O`. -/
theorem ec_eq_sum_ecDir (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] (hm : 1 ≤ Fintype.card Γ.Edge) :
    let _ : Fintype {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)} :=
      @Subtype.fintype _ _ (Classical.decPred _) _
    ec Γ =
      ∑ O : {O : Finset Γ.E // IsEulerianOrientation Γ (O : Set Γ.E)},
        ecDir Γ (O.1 : Set Γ.E) := by
  classical
  dsimp only
  rw [ec_eq_serreEc Γ hm, serreEc_eq_sum_dirEc Γ]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hOr := ((isEulerianOrientation_iff Γ (O.1 : Set Γ.E)).mp O.2).1
  exact (ecDir_eq_dirEc Γ hOr hm).symm

end WalkListBridge

/-! ### Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- Positive witness with nontrivial factorial and loop: on `Fin 2`, two parallel edges `0 → 1`,
two parallel edges `1 → 0`, and one loop `0 → 0` give `outdeg 0 = 3`, `outdeg 1 = 2`,
`inArborescenceCount = 2`, `(3 - 1)! * (2 - 1)! = 2`, and `dirEc = 4`. -/
theorem witness_two_vertex_loop_best :
    let D : DirectedMultigraph (Fin 2) (Fin 5) := ⟨![0, 0, 1, 1, 0], ![1, 1, 0, 0, 0]⟩
    (D.toGraph).Connected ∧ (∀ v : Fin 2, D.outdeg v = D.indeg v) ∧
    D.outdeg 0 = 3 ∧ D.outdeg 1 = 2 ∧
    inArborescenceCount D 0 = 2 ∧ inArborescenceCount D 1 = 2 ∧ dirEc D = 4 := by
  intro D
  have hconn : (D.toGraph).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ _⟩, fun a b _ _ ↦ ?_⟩
    have h01 : D.toGraph.Reachable 0 1 :=
      Graph.IsLink.reachable ((D.toGraph_isLink 0 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    fin_cases a <;> fin_cases b
    · exact Graph.Reachable.refl (Set.mem_univ _)
    · exact h01
    · exact h01.symm
    · exact Graph.Reachable.refl (Set.mem_univ _)
  have hbal : ∀ v : Fin 2, D.outdeg v = D.indeg v := fun v ↦ by fin_cases v <;> decide
  have hout0 : D.outdeg 0 = 3 := by decide
  have hout1 : D.outdeg 1 = 2 := by decide
  let e1 : Fin 1 ≃ {v : Fin 2 // v ≠ 0} :=
    { toFun := fun _ ↦ ⟨1, by decide⟩, invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by fin_cases x <;> [exact absurd rfl hx; rfl]) }
  have hdet0 : ((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1) (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).det = 2 := by
    rw [← Matrix.det_submatrix_equiv_self e1]
    have hmat : (((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)
        (fun x : {v : Fin 2 // v ≠ 0} ↦ x.1)).submatrix e1 e1) = Matrix.of ![![(2 : ℤ)]] := by
      ext i j; fin_cases i; fin_cases j; decide
    rw [hmat, Matrix.det_fin_one]; rfl
  have hIn0 : inArborescenceCount D 0 = 2 := by
    have h := (inArborescenceCount_eq_det_outLaplacianMatrix D 0).trans hdet0; omega
  have hIn1 : inArborescenceCount D 1 = 2 :=
    (inArborescenceCount_eq_of_connected D hconn hbal 1 0).trans hIn0
  have hbest := best_formula D hconn (by decide) hbal 0
  have hprod : (∏ v : Fin 2, (D.outdeg v - 1)!) = 2 := by
    rw [Fin.prod_univ_two, hout0, hout1]; decide
  rw [hIn0, hprod] at hbest
  exact ⟨hconn, hbal, hout0, hout1, hIn0, hIn1, hbest⟩

/-- Benchmark witness reproducing the Eulerian digraph on `4` vertices and `8` edges from the
source paper's Eulerian example: all out-degrees `2`, principal minor `6`, `inArborescenceCount`
`6`, and `dirEc = 6`. -/
theorem witness_paper_G2_best :
    let D : DirectedMultigraph (Fin 4) (Fin 8) :=
      ⟨![1, 2, 0, 0, 1, 3, 3, 2], ![0, 0, 2, 3, 2, 1, 1, 3]⟩
    (D.toGraph).Connected ∧ (∀ v : Fin 4, D.outdeg v = D.indeg v) ∧
    (∀ v : Fin 4, D.outdeg v = 2) ∧
    ((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1) (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1)).det = 6 ∧
    inArborescenceCount D 3 = 6 ∧ dirEc D = 6 := by
  intro D
  have hconn : (D.toGraph).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, Set.mem_univ _⟩, fun a b _ _ ↦ ?_⟩
    have h0 : ∀ x : Fin 4, D.toGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Graph.Reachable.refl (Set.mem_univ _)
      · exact (Graph.IsLink.reachable ((D.toGraph_isLink 0 1 0).mpr (Or.inl ⟨rfl, rfl⟩))).symm
      · exact Graph.IsLink.reachable ((D.toGraph_isLink 2 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact Graph.IsLink.reachable ((D.toGraph_isLink 3 0 3).mpr (Or.inl ⟨rfl, rfl⟩))
    exact (h0 a).symm.trans (h0 b)
  have hbal : ∀ v : Fin 4, D.outdeg v = D.indeg v := fun v ↦ by fin_cases v <;> decide
  have hout2 : ∀ v : Fin 4, D.outdeg v = 2 := fun v ↦ by fin_cases v <;> decide
  let e3 : Fin 3 ≃ {v : Fin 4 // v ≠ 3} :=
    { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by fin_cases i <;> decide⟩
      invFun := fun x ↦ ⟨x.1.1, by fin_cases x <;> decide⟩
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  have hdet : ((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1) (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1)).det = 6 := by
    rw [← Matrix.det_submatrix_equiv_self e3]
    have hmat : (((D.outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1)
        (fun x : {v : Fin 4 // v ≠ 3} ↦ x.1)).submatrix e3 e3) =
        Matrix.of ![![(2 : ℤ), 0, -1], ![-1, 2, -1], ![-1, 0, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hmat, Matrix.det_fin_three]; norm_num
  have hIn : inArborescenceCount D 3 = 6 := by
    have h := (inArborescenceCount_eq_det_outLaplacianMatrix D 3).trans hdet; omega
  have hbest := best_formula D hconn (by decide) hbal 3
  have hprod : (∏ v : Fin 4, (D.outdeg v - 1)!) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by rw [hout2 v]; decide
  rw [hIn, hprod, mul_one] at hbest
  exact ⟨hconn, hbal, hout2, hdet, hIn, hbest⟩

end Witnesses

end Papers.arxiv_2502_02915
