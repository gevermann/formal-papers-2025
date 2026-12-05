module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sudip Bera, "A graph-theoretic proof of Cramer's rule", arXiv:2509.04789 (v1),
https://arxiv.org/abs/2509.04789v1 (DOI: 10.22049/cco.2025.30706.2586). Original paper copyright (c)
2025 Sudip Bera, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Network.GesselViennot

/-!
# Cramer's Weighted Acyclic Digraph and Path-Weight Matrix

This module formalizes the three-layered weighted directed acyclic graph $\Gamma$, its path-weight
matrix $M_{AB} = A_i$, and the non-sink induced subdigraph $\Gamma \setminus \{X\}$ used in Sudip
Bera's combinatorial proof of Cramer's rule (`arXiv:2509.04789v1`), all within
`namespace Papers.arxiv_2509_04789`.

1. **Three-layered vertex carrier, acyclic digraph $\Gamma$, and boundary tuples**:
   `CramerVertex n` (`source r`, `mid c`, `sink`) with cardinality `2 * n + 1`, the three-layered
   digraph `cramerDigraph n` and its acyclicity (`isAcyclic_cramerDigraph`,
   `quiverIsAcyclic_cramerDigraph`), the edge-weight assignment `cramerEdgeWeight A x`, and the
   `n`-tuples of initial and terminal vertices `cramerInitial n` and `cramerTerminal i`.
2. **Exhaustive directed walk classification and path-weight matrix $M_{AB} = A_i$**:
   canonical walks `cramerEdgeSourceMid`, `cramerEdgeMidSink`, and `cramerTwoStepPath`, uniqueness
   of walks `source r → mid c` and `mid c → sink`, the bijection `cramerSourceSinkEquiv` classifying
   walks `source r → sink` by their unique middle vertex `k : Fin n`, total path-weight
   evaluations, and the path-weight matrix identities `cramerPathMatrix_eq_updateCol_mulVec` and
   `cramerPathMatrix_eq_updateCol`.
3. **Induced non-sink subdigraph $\Gamma \setminus \{X\}$ and walk lifting**:
   `CramerNonSink n`, `cramerInducedDigraph n`, induced boundary tuples and edge weights, uniqueness
   of single-arc walks `cramerInducedEdge`, the path-weight matrix identity
   `cramerInducedPathMatrix_eq` (`= A`), and the walk-lifting map `liftInducedWalk` preserving
   vertex lists, path weights, and vertex disjointness.

## Main declarations

* `Papers.arxiv_2509_04789.CramerVertex`,
  `Papers.arxiv_2509_04789.cramerVertexEquiv`,
  `Papers.arxiv_2509_04789.card_cramerVertex`
* `Papers.arxiv_2509_04789.cramerDigraph`,
  `Papers.arxiv_2509_04789.isAcyclic_cramerDigraph`,
  `Papers.arxiv_2509_04789.quiverIsAcyclic_cramerDigraph`
* `Papers.arxiv_2509_04789.cramerEdgeWeight`,
  `Papers.arxiv_2509_04789.cramerInitial`,
  `Papers.arxiv_2509_04789.cramerTerminal`
* `Papers.arxiv_2509_04789.cramerEdgeSourceMid`,
  `Papers.arxiv_2509_04789.cramerEdgeMidSink`,
  `Papers.arxiv_2509_04789.cramerTwoStepPath`,
  `Papers.arxiv_2509_04789.cramerSourceSinkEquiv`
* `Papers.arxiv_2509_04789.totalPathWeight_cramerDigraph_source_sink`,
  `Papers.arxiv_2509_04789.totalPathWeight_cramerDigraph_source_mid`,
  `Papers.arxiv_2509_04789.cramerPathMatrix_eq_updateCol_mulVec`,
  `Papers.arxiv_2509_04789.cramerPathMatrix_eq_updateCol`
* `Papers.arxiv_2509_04789.CramerNonSink`,
  `Papers.arxiv_2509_04789.cramerInducedDigraph`,
  `Papers.arxiv_2509_04789.isAcyclic_cramerInducedDigraph`,
  `Papers.arxiv_2509_04789.cramerInducedEdgeWeight`,
  `Papers.arxiv_2509_04789.cramerInducedEdge`,
  `Papers.arxiv_2509_04789.cramerInducedPathMatrix_eq`,
  `Papers.arxiv_2509_04789.liftInducedWalk`

## Source correspondence

* Sudip Bera, *A graph-theoretic proof of Cramer's rule*, `arXiv:2509.04789v1`
  (`Cramers-1.tex`):
  * Figure 1 (`\label{fig:cramer-general}`, lines 93–197) and proof setup (line 200):
    `CramerVertex`, `cramerDigraph`, `isAcyclic_cramerDigraph`, `cramerEdgeWeight`,
    `cramerInitial`, `cramerTerminal`.
  * Proof of Cramer's rule, path-weight sum to $X$ (lines 201–203):
    `cramerTwoStepPath`, `cramerSourceSinkEquiv`, `totalPathWeight_cramerDigraph_source_sink`,
    `totalPathWeight_cramerDigraph_source_sink_eq_mulVec`.
  * Proof of Cramer's rule, columns of the path matrix $M_{AB} = A_i$ (lines 204–240):
    `totalPathWeight_cramerDigraph_source_mid`, `cramerPathMatrix_eq_updateCol_mulVec`,
    `cramerPathMatrix_eq_updateCol`.
  * Proof of Cramer's rule, induced subdigraph $\Gamma \setminus \{X\}$ (line 241):
    `CramerNonSink`, `cramerInducedDigraph`, `isAcyclic_cramerInducedDigraph`,
    `cramerInducedInitial`, `cramerInducedTerminal`, `cramerInducedEdgeWeight`,
    `cramerInducedEdge`, `totalPathWeight_cramerInducedDigraph_source_mid`,
    `cramerInducedPathMatrix_eq`, `liftInducedWalk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_04789

open scoped Matrix

/-! ### Three-layered vertex carrier, acyclic digraph, edge weights, and boundary tuples -/

section CramerDigraph

/-- Vertices of the three-layered weighted digraph associated with an `n × n` linear system:
`n` initial vertices `source r`, `n` intermediate vertices `mid c`, and a common terminal vertex
`sink`. -/
inductive CramerVertex (n : ℕ) : Type
  /-- The `r`-th initial vertex in the top layer. -/
  | source (r : Fin n)
  /-- The `c`-th intermediate vertex in the middle layer. -/
  | mid (c : Fin n)
  /-- The common bottom sink vertex. -/
  | sink
  deriving DecidableEq

/-- `CramerVertex.source` is injective. -/
theorem CramerVertex.source_injective {n : ℕ} :
    Function.Injective (CramerVertex.source (n := n)) :=
  fun _ _ h ↦ CramerVertex.source.inj h

/-- `CramerVertex.mid` is injective. -/
theorem CramerVertex.mid_injective {n : ℕ} :
    Function.Injective (CramerVertex.mid (n := n)) :=
  fun _ _ h ↦ CramerVertex.mid.inj h

/-- Layer index (`0`, `1`, or `2`) of a vertex in `CramerVertex n`. -/
def CramerVertex.layer {n : ℕ} : CramerVertex n → ℕ
  | .source _ => 0
  | .mid _ => 1
  | .sink => 2

theorem CramerVertex.layer_def {n : ℕ} (v : CramerVertex n) :
    v.layer =
      match v with
      | .source _ => 0
      | .mid _ => 1
      | .sink => 2 := rfl

@[simp, grind =]
theorem CramerVertex.layer_source {n : ℕ} (r : Fin n) :
    (CramerVertex.source r).layer = 0 := rfl

@[simp, grind =]
theorem CramerVertex.layer_mid {n : ℕ} (c : Fin n) :
    (CramerVertex.mid c).layer = 1 := rfl

@[simp, grind =]
theorem CramerVertex.layer_sink {n : ℕ} :
    (CramerVertex.sink (n := n)).layer = 2 := rfl

/-- Canonical equivalence between `CramerVertex n` and `(Fin n ⊕ Fin n) ⊕ Unit`. -/
def cramerVertexEquiv (n : ℕ) : CramerVertex n ≃ (Fin n ⊕ Fin n) ⊕ Unit where
  toFun
    | .source r => .inl (.inl r)
    | .mid c => .inl (.inr c)
    | .sink => .inr ()
  invFun
    | .inl (.inl r) => .source r
    | .inl (.inr c) => .mid c
    | .inr () => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (r | c) | ⟨⟩ <;> rfl

@[simp, grind =]
theorem cramerVertexEquiv_source (n : ℕ) (r : Fin n) :
    cramerVertexEquiv n (.source r) = .inl (.inl r) := rfl

@[simp, grind =]
theorem cramerVertexEquiv_mid (n : ℕ) (c : Fin n) :
    cramerVertexEquiv n (.mid c) = .inl (.inr c) := rfl

@[simp, grind =]
theorem cramerVertexEquiv_sink (n : ℕ) :
    cramerVertexEquiv n .sink = .inr () := rfl

@[simp, grind =]
theorem cramerVertexEquiv_symm_inl_inl (n : ℕ) (r : Fin n) :
    (cramerVertexEquiv n).symm (.inl (.inl r)) = .source r := rfl

@[simp, grind =]
theorem cramerVertexEquiv_symm_inl_inr (n : ℕ) (c : Fin n) :
    (cramerVertexEquiv n).symm (.inl (.inr c)) = .mid c := rfl

@[simp, grind =]
theorem cramerVertexEquiv_symm_inr (n : ℕ) (u : Unit) :
    (cramerVertexEquiv n).symm (.inr u) = .sink := rfl

/-- Finite enumeration of `CramerVertex n` transported along `cramerVertexEquiv n`. -/
instance instFintypeCramerVertex (n : ℕ) : Fintype (CramerVertex n) :=
  Fintype.ofEquiv _ (cramerVertexEquiv n).symm

/-- `CramerVertex n` has cardinality `2 * n + 1`. -/
@[simp]
theorem card_cramerVertex (n : ℕ) : Fintype.card (CramerVertex n) = 2 * n + 1 := by
  rw [Fintype.card_congr (cramerVertexEquiv n)]
  simp [two_mul]

/-- Three-layered directed graph on `CramerVertex n` having a directed arc `source r → mid c` for
every `r, c : Fin n` and a directed arc `mid c → sink` for every `c : Fin n`. -/
def cramerDigraph (n : ℕ) : Digraph (CramerVertex n) where
  Adj u v :=
    match u, v with
    | .source _, .mid _ => True
    | .mid _, .sink => True
    | _, _ => False

theorem cramerDigraph_def (n : ℕ) :
    cramerDigraph n =
      ⟨fun u v ↦
        match u, v with
        | .source _, .mid _ => True
        | .mid _, .sink => True
        | _, _ => False⟩ := rfl

/-- Decidable adjacency on `cramerDigraph n`. -/
instance instDecidableRelCramerDigraphAdj (n : ℕ) : DecidableRel (cramerDigraph n).Adj :=
  fun u v ↦ by
    cases u <;> cases v <;> simp only [cramerDigraph_def] <;> infer_instance

/-- Characterization of directed arcs in `cramerDigraph n`: every arc is either `source r → mid c`
or `mid c → sink`. -/
@[grind =]
theorem cramerDigraph_adj_iff {n : ℕ} {u v : CramerVertex n} :
    (cramerDigraph n).Adj u v ↔
      (∃ r c : Fin n, u = .source r ∧ v = .mid c) ∨ (∃ c : Fin n, u = .mid c ∧ v = .sink) := by
  cases u <;> cases v <;> simp [cramerDigraph_def]

@[simp]
theorem cramerDigraph_adj_source_mid {n : ℕ} (r c : Fin n) :
    (cramerDigraph n).Adj (.source r) (.mid c) := trivial

@[simp]
theorem cramerDigraph_adj_mid_sink {n : ℕ} (c : Fin n) :
    (cramerDigraph n).Adj (.mid c) .sink := trivial

@[simp]
theorem not_cramerDigraph_adj_to_source {n : ℕ} (u : CramerVertex n) (r : Fin n) :
    ¬ (cramerDigraph n).Adj u (.source r) := by
  cases u <;> simp [cramerDigraph_def]

@[simp]
theorem not_cramerDigraph_adj_sink_left {n : ℕ} (v : CramerVertex n) :
    ¬ (cramerDigraph n).Adj .sink v := by
  cases v <;> simp [cramerDigraph_def]

@[simp]
theorem not_cramerDigraph_adj_source_sink {n : ℕ} (r : Fin n) :
    ¬ (cramerDigraph n).Adj (.source r) .sink :=
  id

@[simp]
theorem not_cramerDigraph_adj_mid_mid {n : ℕ} (c₁ c₂ : Fin n) :
    ¬ (cramerDigraph n).Adj (.mid c₁) (.mid c₂) :=
  id

/-- Every directed arc in `cramerDigraph n` strictly increases `CramerVertex.layer`. -/
theorem layer_lt_of_cramerDigraph_adj {n : ℕ} {u v : CramerVertex n}
    (h : (cramerDigraph n).Adj u v) : u.layer < v.layer := by
  cases u <;> cases v <;> simp_all

/-- `cramerDigraph n` is acyclic, since every arc strictly increases `CramerVertex.layer`. -/
theorem isAcyclic_cramerDigraph (n : ℕ) : (cramerDigraph n).IsAcyclic := by
  have hlt : ∀ {u v : CramerVertex n},
      Relation.TransGen (cramerDigraph n).Adj u v → u.layer < v.layer := by
    intro u v huv
    induction huv with
    | single hadj => exact layer_lt_of_cramerDigraph_adj hadj
    | tail _ hadj ih => exact ih.trans (layer_lt_of_cramerDigraph_adj hadj)
  exact Digraph.isAcyclic_iff.mpr fun v hv ↦ Nat.lt_irrefl v.layer (hlt hv)

/-- `TauCeti.Quiver.IsAcyclic` witness for `(cramerDigraph n).AdjHom`. -/
theorem quiverIsAcyclic_cramerDigraph (n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (CramerVertex n) ⟨(cramerDigraph n).AdjHom⟩ :=
  (cramerDigraph n).isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cramerDigraph n)

/-- Edge-weight assignment on `cramerDigraph n` associated with a matrix `A` and vector `x`:
each arc `source r → mid c` receives weight `A r c`, and each arc `mid c → sink` receives weight
`x c`. -/
def cramerEdgeWeight {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (u v : CramerVertex n) (e : (cramerDigraph n).AdjHom u v) : R :=
  match u, v, e with
  | .source r, .mid c, _ => A r c
  | .mid c, .sink, _ => x c
  | .source _, .source _, ⟨h⟩ => False.elim h
  | .source _, .sink, ⟨h⟩ => False.elim h
  | .mid _, .source _, ⟨h⟩ => False.elim h
  | .mid _, .mid _, ⟨h⟩ => False.elim h
  | .sink, .source _, ⟨h⟩ => False.elim h
  | .sink, .mid _, ⟨h⟩ => False.elim h
  | .sink, .sink, ⟨h⟩ => False.elim h

theorem cramerEdgeWeight_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (u v : CramerVertex n) (e : (cramerDigraph n).AdjHom u v) :
    cramerEdgeWeight A x u v e =
      match u, v, e with
      | .source r, .mid c, _ => A r c
      | .mid c, .sink, _ => x c
      | .source _, .source _, ⟨h⟩ => False.elim h
      | .source _, .sink, ⟨h⟩ => False.elim h
      | .mid _, .source _, ⟨h⟩ => False.elim h
      | .mid _, .mid _, ⟨h⟩ => False.elim h
      | .sink, .source _, ⟨h⟩ => False.elim h
      | .sink, .mid _, ⟨h⟩ => False.elim h
      | .sink, .sink, ⟨h⟩ => False.elim h := rfl

@[simp, grind =]
theorem cramerEdgeWeight_source_mid {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (r c : Fin n) (e : (cramerDigraph n).AdjHom (.source r) (.mid c)) :
    cramerEdgeWeight A x (.source r) (.mid c) e = A r c := rfl

@[simp, grind =]
theorem cramerEdgeWeight_mid_sink {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (c : Fin n) (e : (cramerDigraph n).AdjHom (.mid c) .sink) :
    cramerEdgeWeight A x (.mid c) .sink e = x c := rfl

/-- Initial `n`-tuple `r ↦ CramerVertex.source r` in `cramerDigraph n`. -/
def cramerInitial (n : ℕ) : Fin n → CramerVertex n :=
  CramerVertex.source

theorem cramerInitial_def (n : ℕ) :
    cramerInitial n = CramerVertex.source := rfl

@[simp, grind =]
theorem cramerInitial_apply (n : ℕ) (r : Fin n) :
    cramerInitial n r = CramerVertex.source r := rfl

/-- `cramerInitial n` is injective. -/
theorem injective_cramerInitial (n : ℕ) :
    Function.Injective (cramerInitial n) :=
  CramerVertex.source_injective

/-- The image of `Finset.univ` under `cramerInitial n` has cardinality `n`. -/
@[simp]
theorem card_image_cramerInitial (n : ℕ) :
    (Finset.univ.image (cramerInitial n)).card = n := by
  rw [Finset.card_image_of_injective _ (injective_cramerInitial n), Finset.card_fin]

/-- Terminal `n`-tuple for column index `i : Fin n` in `cramerDigraph n`, obtained from
`CramerVertex.mid` by replacing index `i` with `CramerVertex.sink`. -/
def cramerTerminal {n : ℕ} (i : Fin n) : Fin n → CramerVertex n :=
  Function.update CramerVertex.mid i CramerVertex.sink

theorem cramerTerminal_def {n : ℕ} (i : Fin n) :
    cramerTerminal i = Function.update CramerVertex.mid i CramerVertex.sink := rfl

@[simp, grind =]
theorem cramerTerminal_self {n : ℕ} (i : Fin n) :
    cramerTerminal i i = CramerVertex.sink := by
  simp [cramerTerminal_def]

@[simp, grind =]
theorem cramerTerminal_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    cramerTerminal i j = CramerVertex.mid j := by
  simp [cramerTerminal_def, h]

/-- `cramerTerminal i` is injective for every `i : Fin n`. -/
theorem injective_cramerTerminal {n : ℕ} (i : Fin n) :
    Function.Injective (cramerTerminal i) := by
  intro j₁ j₂ h
  by_cases hj₁ : j₁ = i <;> by_cases hj₂ : j₂ = i
  · exact hj₁.trans hj₂.symm
  · rw [hj₁, cramerTerminal_self, cramerTerminal_of_ne hj₂] at h
    nomatch h
  · rw [cramerTerminal_of_ne hj₁, hj₂, cramerTerminal_self] at h
    nomatch h
  · rw [cramerTerminal_of_ne hj₁, cramerTerminal_of_ne hj₂] at h
    exact CramerVertex.mid_injective h

/-- The image of `Finset.univ` under `cramerTerminal i` has cardinality `n`. -/
@[simp]
theorem card_image_cramerTerminal {n : ℕ} (i : Fin n) :
    (Finset.univ.image (cramerTerminal i)).card = n := by
  rw [Finset.card_image_of_injective _ (injective_cramerTerminal i), Finset.card_fin]

end CramerDigraph

/-! ### Directed walk classification and path-weight matrix in `cramerDigraph n` -/

section WalkClassification

/-- Single-arc directed walk `source r → mid c` in `cramerDigraph n`. -/
def cramerEdgeSourceMid {n : ℕ} (r c : Fin n) :
    TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid c) :=
  (TauCeti.ArrowWalk.nil (Q := (cramerDigraph n).AdjHom)
    (CramerVertex.source r)).cons ⟨cramerDigraph_adj_source_mid r c⟩

theorem cramerEdgeSourceMid_def {n : ℕ} (r c : Fin n) :
    cramerEdgeSourceMid r c =
      (TauCeti.ArrowWalk.nil (Q := (cramerDigraph n).AdjHom)
        (CramerVertex.source r)).cons ⟨cramerDigraph_adj_source_mid r c⟩ := rfl

/-- Single-arc directed walk `mid c → sink` in `cramerDigraph n`. -/
def cramerEdgeMidSink {n : ℕ} (c : Fin n) :
    TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.mid c) .sink :=
  (TauCeti.ArrowWalk.nil (Q := (cramerDigraph n).AdjHom)
    (CramerVertex.mid c)).cons ⟨cramerDigraph_adj_mid_sink c⟩

theorem cramerEdgeMidSink_def {n : ℕ} (c : Fin n) :
    cramerEdgeMidSink c =
      (TauCeti.ArrowWalk.nil (Q := (cramerDigraph n).AdjHom)
        (CramerVertex.mid c)).cons ⟨cramerDigraph_adj_mid_sink c⟩ := rfl

/-- Two-arc directed walk `source r → mid k → sink` in `cramerDigraph n`. -/
def cramerTwoStepPath {n : ℕ} (r k : Fin n) :
    TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) .sink :=
  (cramerEdgeSourceMid r k).comp (cramerEdgeMidSink k)

theorem cramerTwoStepPath_def {n : ℕ} (r k : Fin n) :
    cramerTwoStepPath r k = (cramerEdgeSourceMid r k).comp (cramerEdgeMidSink k) := rfl

@[simp, grind =]
theorem vertices_cramerEdgeSourceMid {n : ℕ} (r c : Fin n) :
    (cramerEdgeSourceMid r c).vertices = [.source r, .mid c] := by
  rw [cramerEdgeSourceMid_def, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  rfl

@[simp, grind =]
theorem vertices_cramerEdgeMidSink {n : ℕ} (c : Fin n) :
    (cramerEdgeMidSink c).vertices = [.mid c, .sink] := by
  rw [cramerEdgeMidSink_def, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  rfl

@[simp, grind =]
theorem vertices_cramerTwoStepPath {n : ℕ} (r k : Fin n) :
    (cramerTwoStepPath r k).vertices = [.source r, .mid k, .sink] := by
  rw [cramerTwoStepPath_def, TauCeti.ArrowWalk.vertices_comp, vertices_cramerEdgeSourceMid,
    vertices_cramerEdgeMidSink]
  rfl

@[simp, grind =]
theorem pathWeight_cramerEdgeSourceMid {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (r c : Fin n) :
    TauCeti.pathWeight (cramerEdgeWeight A x) (cramerEdgeSourceMid r c) = A r c := by
  rw [cramerEdgeSourceMid_def, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul,
    cramerEdgeWeight_source_mid]

@[simp, grind =]
theorem pathWeight_cramerEdgeMidSink {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (c : Fin n) :
    TauCeti.pathWeight (cramerEdgeWeight A x) (cramerEdgeMidSink c) = x c := by
  rw [cramerEdgeMidSink_def, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul,
    cramerEdgeWeight_mid_sink]

@[simp, grind =]
theorem pathWeight_cramerTwoStepPath {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (r k : Fin n) :
    TauCeti.pathWeight (cramerEdgeWeight A x) (cramerTwoStepPath r k) = A r k * x k := by
  rw [cramerTwoStepPath_def, TauCeti.pathWeight_comp, pathWeight_cramerEdgeSourceMid,
    pathWeight_cramerEdgeMidSink]

private lemma layer_le_of_arrowWalk {n : ℕ} {u v : CramerVertex n}
    (p : TauCeti.ArrowWalk (cramerDigraph n).AdjHom u v) : u.layer ≤ v.layer := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (layer_lt_of_cramerDigraph_adj e.down).le

private lemma eq_nil_of_layer_eq {n : ℕ} {u v : CramerVertex n}
    (p : TauCeti.ArrowWalk (cramerDigraph n).AdjHom u v) (hlayer : u.layer = v.layer) :
    ∃ h : u = v, p = h ▸ TauCeti.ArrowWalk.nil u := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons q e =>
    have hle := layer_le_of_arrowWalk q
    have hlt := layer_lt_of_cramerDigraph_adj e.down
    omega

/-- Every directed walk from `source r` to `mid c` in `cramerDigraph n` equals
`cramerEdgeSourceMid r c`. -/
theorem eq_cramerEdgeSourceMid {n : ℕ} (r c : Fin n)
    (p : TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid c)) :
    p = cramerEdgeSourceMid r c := by
  cases p with
  | @cons w _ q e =>
    cases w with
    | source r' =>
      obtain ⟨h, rfl⟩ := eq_nil_of_layer_eq q rfl
      obtain rfl := CramerVertex.source_injective h
      cases h
      rfl
    | mid c' => exact False.elim (not_cramerDigraph_adj_mid_mid c' c e.down)
    | sink => exact False.elim (not_cramerDigraph_adj_sink_left (.mid c) e.down)

/-- `cramerEdgeSourceMid r c` is the unique directed walk from `source r` to `mid c` in
`cramerDigraph n`. -/
instance instUniqueArrowWalkSourceMid {n : ℕ} (r c : Fin n) :
    Unique (TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) (.mid c)) where
  default := cramerEdgeSourceMid r c
  uniq := eq_cramerEdgeSourceMid r c

/-- Every directed walk from `mid c` to `sink` in `cramerDigraph n` equals
`cramerEdgeMidSink c`. -/
theorem eq_cramerEdgeMidSink {n : ℕ} (c : Fin n)
    (p : TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.mid c) .sink) :
    p = cramerEdgeMidSink c := by
  cases p with
  | @cons w _ q e =>
    cases w with
    | source r' => exact False.elim (not_cramerDigraph_adj_source_sink r' e.down)
    | mid c' =>
      obtain ⟨h, rfl⟩ := eq_nil_of_layer_eq q rfl
      obtain rfl := CramerVertex.mid_injective h
      cases h
      rfl
    | sink => exact False.elim (not_cramerDigraph_adj_sink_left .sink e.down)

/-- `cramerEdgeMidSink c` is the unique directed walk from `mid c` to `sink` in
`cramerDigraph n`. -/
instance instUniqueArrowWalkMidSink {n : ℕ} (c : Fin n) :
    Unique (TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.mid c) .sink) where
  default := cramerEdgeMidSink c
  uniq := eq_cramerEdgeMidSink c

/-- Bijection between intermediate indices `k : Fin n` and directed walks from `source r` to `sink`
in `cramerDigraph n`, mapping `k` to `cramerTwoStepPath r k`. -/
def cramerSourceSinkEquiv {n : ℕ} (r : Fin n) :
    Fin n ≃ TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) .sink where
  toFun := cramerTwoStepPath r
  invFun
    | @Quiver.Path.cons _ .(_) _ (.mid k) _ _ _ => k
    | @Quiver.Path.cons _ .(_) _ (.source _) _ _ ⟨h⟩ => False.elim h
    | @Quiver.Path.cons _ .(_) _ .sink _ _ ⟨h⟩ => False.elim h
  left_inv _ := rfl
  right_inv p := by
    cases p with
    | @cons w _ q e =>
      cases w with
      | source r' => exact False.elim (not_cramerDigraph_adj_source_sink r' e.down)
      | mid k =>
        obtain rfl := eq_cramerEdgeSourceMid r k q
        rfl
      | sink => exact False.elim (not_cramerDigraph_adj_sink_left .sink e.down)

@[simp, grind =]
theorem cramerSourceSinkEquiv_apply {n : ℕ} (r k : Fin n) :
    cramerSourceSinkEquiv r k = cramerTwoStepPath r k := rfl

@[simp, grind =]
theorem cramerSourceSinkEquiv_symm_cramerTwoStepPath {n : ℕ} (r k : Fin n) :
    (cramerSourceSinkEquiv r).symm (cramerTwoStepPath r k) = k := rfl

/-- Canonical two-step decomposition of any directed walk `p` from `source r` to `sink` in
`cramerDigraph n` through its unique intermediate index `(cramerSourceSinkEquiv r).symm p`. -/
theorem eq_cramerTwoStepPath {n : ℕ} {r : Fin n}
    (p : TauCeti.ArrowWalk (cramerDigraph n).AdjHom (.source r) .sink) :
    p = cramerTwoStepPath r ((cramerSourceSinkEquiv r).symm p) :=
  ((cramerSourceSinkEquiv r).apply_symm_apply p).symm

/-- The total path weight from `source j` to `sink` in `cramerDigraph n` under
`cramerEdgeWeight A x` equals `∑ k : Fin n, A j k * x k`. -/
@[simp, grind =]
theorem totalPathWeight_cramerDigraph_source_sink {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (j : Fin n) :
    TauCeti.totalPathWeight (quiverIsAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (.source j) .sink =
      ∑ k : Fin n, A j k * x k := by
  rw [TauCeti.totalPathWeight_def]
  symm
  refine Finset.sum_bij (fun k _ ↦ cramerSourceSinkEquiv j k)
    (fun k _ ↦ TauCeti.mem_arrowWalkFinset _ _)
    (fun _ _ _ _ h ↦ (cramerSourceSinkEquiv j).injective h)
    (fun p _ ↦ ⟨(cramerSourceSinkEquiv j).symm p, Finset.mem_univ _,
      (cramerSourceSinkEquiv j).apply_symm_apply p⟩)
    (fun k _ ↦ by simp)

/-- Matrix-vector product form of the total path weight from `source j` to `sink` in
`cramerDigraph n`. -/
theorem totalPathWeight_cramerDigraph_source_sink_eq_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (j : Fin n) :
    TauCeti.totalPathWeight (quiverIsAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (.source j) .sink =
      (A *ᵥ x) j := by
  rw [totalPathWeight_cramerDigraph_source_sink]
  rfl

/-- The total path weight from `source r` to `mid j` in `cramerDigraph n` under
`cramerEdgeWeight A x` equals `A r j`. -/
@[simp, grind =]
theorem totalPathWeight_cramerDigraph_source_mid {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (r j : Fin n) :
    TauCeti.totalPathWeight (quiverIsAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (.source r) (.mid j) =
      A r j := by
  rw [TauCeti.totalPathWeight_def,
    Finset.sum_eq_single (cramerEdgeSourceMid r j)
      (fun p _ hp ↦ (hp (eq_cramerEdgeSourceMid r j p)).elim)
      (fun h ↦ (h (TauCeti.mem_arrowWalkFinset _ _)).elim),
    pathWeight_cramerEdgeSourceMid]

/-- For any `n × n` matrix `A`, vector `x`, and column index `i : Fin n`, the path-weight matrix of
`cramerDigraph n` from `cramerInitial n` to `cramerTerminal i` equals `A.updateCol i (A *ᵥ x)`. -/
theorem cramerPathMatrix_eq_updateCol_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (i : Fin n) :
    TauCeti.pathWeightMatrix (quiverIsAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (cramerInitial n) (cramerTerminal i) =
      A.updateCol i (A *ᵥ x) := by
  ext r j
  rw [TauCeti.pathWeightMatrix_apply, cramerInitial_apply]
  by_cases hj : j = i
  · subst hj
    rw [cramerTerminal_self, Matrix.updateCol_self,
      totalPathWeight_cramerDigraph_source_sink_eq_mulVec]
  · rw [cramerTerminal_of_ne hj, Matrix.updateCol_ne hj,
      totalPathWeight_cramerDigraph_source_mid]

/-- When `A *ᵥ x = b`, the path-weight matrix of `cramerDigraph n` from `cramerInitial n` to
`cramerTerminal i` equals the column-replaced matrix `A.updateCol i b`. -/
theorem cramerPathMatrix_eq_updateCol {n : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R} {x b : Fin n → R} (hAx : A *ᵥ x = b) (i : Fin n) :
    TauCeti.pathWeightMatrix (quiverIsAcyclic_cramerDigraph n) (cramerEdgeWeight A x)
        (cramerInitial n) (cramerTerminal i) =
      A.updateCol i b := by
  rw [cramerPathMatrix_eq_updateCol_mulVec, hAx]

end WalkClassification

/-! ### Induced non-sink subdigraph and walk lifting -/

section InducedSubdigraph

/-- Non-sink vertices of `CramerVertex n`, forming the vertex carrier of the induced subdigraph
obtained by deleting `CramerVertex.sink`. -/
abbrev CramerNonSink (n : ℕ) : Type :=
  ↥({CramerVertex.sink (n := n)}ᶜ : Set (CramerVertex n))

/-- Induced subdigraph of `cramerDigraph n` on the complement of `{CramerVertex.sink}`. -/
def cramerInducedDigraph (n : ℕ) : Digraph (CramerNonSink n) :=
  (cramerDigraph n).induce ({CramerVertex.sink}ᶜ)

theorem cramerInducedDigraph_def (n : ℕ) :
    cramerInducedDigraph n = (cramerDigraph n).induce ({CramerVertex.sink}ᶜ) := rfl

@[simp, grind =]
theorem cramerInducedDigraph_adj_iff {n : ℕ} (u v : CramerNonSink n) :
    (cramerInducedDigraph n).Adj u v ↔ (cramerDigraph n).Adj u.1 v.1 :=
  Digraph.induce_adj

/-- `cramerInducedDigraph n` is acyclic as an induced subdigraph of `cramerDigraph n`. -/
theorem isAcyclic_cramerInducedDigraph (n : ℕ) : (cramerInducedDigraph n).IsAcyclic :=
  (isAcyclic_cramerDigraph n).induce _

/-- `TauCeti.Quiver.IsAcyclic` witness for `(cramerInducedDigraph n).AdjHom`. -/
theorem quiverIsAcyclic_cramerInducedDigraph (n : ℕ) :
    @TauCeti.Quiver.IsAcyclic (CramerNonSink n) ⟨(cramerInducedDigraph n).AdjHom⟩ :=
  (cramerInducedDigraph n).isAcyclic_iff_quiverIsAcyclic.mp (isAcyclic_cramerInducedDigraph n)

/-- Initial `n`-tuple `r ↦ ⟨source r, _⟩` in `cramerInducedDigraph n`. -/
def cramerInducedInitial (n : ℕ) (r : Fin n) : CramerNonSink n :=
  ⟨.source r, by simp⟩

theorem cramerInducedInitial_def (n : ℕ) (r : Fin n) :
    cramerInducedInitial n r = ⟨.source r, by simp⟩ := rfl

@[simp, grind =]
theorem val_cramerInducedInitial (n : ℕ) (r : Fin n) :
    (cramerInducedInitial n r).1 = .source r := rfl

/-- `cramerInducedInitial n` is injective. -/
theorem injective_cramerInducedInitial (n : ℕ) :
    Function.Injective (cramerInducedInitial n) :=
  fun _ _ h ↦ CramerVertex.source_injective (congrArg Subtype.val h)

/-- Terminal `n`-tuple `c ↦ ⟨mid c, _⟩` in `cramerInducedDigraph n`. -/
def cramerInducedTerminal (n : ℕ) (c : Fin n) : CramerNonSink n :=
  ⟨.mid c, by simp⟩

theorem cramerInducedTerminal_def (n : ℕ) (c : Fin n) :
    cramerInducedTerminal n c = ⟨.mid c, by simp⟩ := rfl

@[simp, grind =]
theorem val_cramerInducedTerminal (n : ℕ) (c : Fin n) :
    (cramerInducedTerminal n c).1 = .mid c := rfl

/-- `cramerInducedTerminal n` is injective. -/
theorem injective_cramerInducedTerminal (n : ℕ) :
    Function.Injective (cramerInducedTerminal n) :=
  fun _ _ h ↦ CramerVertex.mid_injective (congrArg Subtype.val h)

@[simp, grind =]
theorem cramerInducedInitial_inj {n : ℕ} {r₁ r₂ : Fin n} :
    cramerInducedInitial n r₁ = cramerInducedInitial n r₂ ↔ r₁ = r₂ :=
  (injective_cramerInducedInitial n).eq_iff

@[simp, grind =]
theorem cramerInducedTerminal_inj {n : ℕ} {c₁ c₂ : Fin n} :
    cramerInducedTerminal n c₁ = cramerInducedTerminal n c₂ ↔ c₁ = c₂ :=
  (injective_cramerInducedTerminal n).eq_iff

@[simp]
theorem cramerInducedInitial_ne_cramerInducedTerminal {n : ℕ} (r c : Fin n) :
    cramerInducedInitial n r ≠ cramerInducedTerminal n c := by
  intro h
  have hval := congrArg Subtype.val h
  simp at hval

@[simp]
theorem cramerInducedTerminal_ne_cramerInducedInitial {n : ℕ} (c r : Fin n) :
    cramerInducedTerminal n c ≠ cramerInducedInitial n r :=
  (cramerInducedInitial_ne_cramerInducedTerminal r c).symm

/-- Every vertex in `CramerNonSink n` is either `cramerInducedInitial n r` or
`cramerInducedTerminal n c`. -/
theorem cramerNonSink_eq_initial_or_terminal {n : ℕ} (u : CramerNonSink n) :
    (∃ r : Fin n, u = cramerInducedInitial n r) ∨
      (∃ c : Fin n, u = cramerInducedTerminal n c) := by
  rcases u with ⟨v, hv⟩
  cases v with
  | source r => exact .inl ⟨r, rfl⟩
  | mid c => exact .inr ⟨c, rfl⟩
  | sink => exact False.elim (hv (Set.mem_singleton _))

/-- Restriction of `cramerEdgeWeight A x` to the induced subdigraph `cramerInducedDigraph n`. -/
def cramerInducedEdgeWeight {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) :
    ∀ u v : CramerNonSink n, (cramerInducedDigraph n).AdjHom u v → R :=
  fun u v e ↦ cramerEdgeWeight A x u.1 v.1 ⟨Digraph.induce_adj.mp e.down⟩

theorem cramerInducedEdgeWeight_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (u v : CramerNonSink n) (e : (cramerInducedDigraph n).AdjHom u v) :
    cramerInducedEdgeWeight A x u v e =
      cramerEdgeWeight A x u.1 v.1 ⟨Digraph.induce_adj.mp e.down⟩ := rfl

@[simp, grind =]
theorem cramerInducedEdgeWeight_source_mid {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (r c : Fin n)
    (e : (cramerInducedDigraph n).AdjHom (cramerInducedInitial n r)
      (cramerInducedTerminal n c)) :
    cramerInducedEdgeWeight A x (cramerInducedInitial n r) (cramerInducedTerminal n c) e =
      A r c := rfl

/-- Single-arc directed walk from `cramerInducedInitial n r` to `cramerInducedTerminal n c` in
`cramerInducedDigraph n`. -/
def cramerInducedEdge {n : ℕ} (r c : Fin n) :
    TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c) :=
  (TauCeti.ArrowWalk.nil (Q := (cramerInducedDigraph n).AdjHom)
    (cramerInducedInitial n r)).cons
    ⟨(cramerInducedDigraph_adj_iff (cramerInducedInitial n r)
      (cramerInducedTerminal n c)).mpr (cramerDigraph_adj_source_mid r c)⟩

theorem cramerInducedEdge_def {n : ℕ} (r c : Fin n) :
    cramerInducedEdge r c =
      (TauCeti.ArrowWalk.nil (Q := (cramerInducedDigraph n).AdjHom)
        (cramerInducedInitial n r)).cons
        ⟨(cramerInducedDigraph_adj_iff (cramerInducedInitial n r)
          (cramerInducedTerminal n c)).mpr (cramerDigraph_adj_source_mid r c)⟩ := rfl

@[simp, grind =]
theorem vertices_cramerInducedEdge {n : ℕ} (r c : Fin n) :
    (cramerInducedEdge r c).vertices =
      [cramerInducedInitial n r, cramerInducedTerminal n c] := by
  rw [cramerInducedEdge_def, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]
  rfl

@[simp, grind =]
theorem pathWeight_cramerInducedEdge {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (r c : Fin n) :
    TauCeti.pathWeight (cramerInducedEdgeWeight A x) (cramerInducedEdge r c) = A r c := by
  rw [cramerInducedEdge_def, TauCeti.pathWeight_cons, TauCeti.pathWeight_nil, one_mul,
    cramerInducedEdgeWeight_source_mid]

/-- Lift a directed walk in `cramerInducedDigraph n` to `cramerDigraph n` along `Subtype.val`. -/
def liftInducedWalk {n : ℕ} {u : CramerNonSink n} :
    ∀ {v : CramerNonSink n},
      TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v →
        TauCeti.ArrowWalk (cramerDigraph n).AdjHom u.1 v.1
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil u.1
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
    (liftInducedWalk q).cons ⟨(cramerInducedDigraph_adj_iff _ _).mp e.down⟩

@[simp, grind =]
theorem liftInducedWalk_nil {n : ℕ} (u : CramerNonSink n) :
    liftInducedWalk (TauCeti.ArrowWalk.nil u :
      TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u u) =
      TauCeti.ArrowWalk.nil u.1 := rfl

@[simp, grind =]
theorem liftInducedWalk_cons {n : ℕ} {u v w : CramerNonSink n}
    (q : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v)
    (e : (cramerInducedDigraph n).AdjHom v w) :
    liftInducedWalk (q.cons e) =
      (liftInducedWalk q).cons ⟨(cramerInducedDigraph_adj_iff _ _).mp e.down⟩ := rfl

@[simp, grind =]
theorem liftInducedWalk_comp {n : ℕ} {u v w : CramerNonSink n}
    (p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v)
    (q : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom v w) :
    liftInducedWalk (p.comp q) = (liftInducedWalk p).comp (liftInducedWalk q) := by
  induction q with
  | nil => rfl
  | cons q e ih => exact congrArg (fun r ↦ TauCeti.ArrowWalk.cons r _) ih

@[simp, grind =]
theorem vertices_liftInducedWalk {n : ℕ} {u v : CramerNonSink n}
    (p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v) :
    (liftInducedWalk p).vertices = p.vertices.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons q e ih =>
    rw [liftInducedWalk_cons, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
      ih, List.map_concat]

@[simp, grind =]
theorem pathWeight_liftInducedWalk {n : ℕ} {R : Type*} [Monoid R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) {u v : CramerNonSink n}
    (p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v) :
    TauCeti.pathWeight (cramerEdgeWeight A x) (liftInducedWalk p) =
      TauCeti.pathWeight (cramerInducedEdgeWeight A x) p := by
  induction p with
  | nil => simp
  | cons q e ih =>
    rw [liftInducedWalk_cons, TauCeti.pathWeight_cons, TauCeti.pathWeight_cons, ih,
      cramerInducedEdgeWeight_def]

@[simp, grind =]
theorem liftInducedWalk_cramerInducedEdge {n : ℕ} (r c : Fin n) :
    liftInducedWalk (cramerInducedEdge r c) = cramerEdgeSourceMid r c := rfl

/-- `liftInducedWalk` is injective on directed walks between fixed endpoints in
`cramerInducedDigraph n`. -/
theorem liftInducedWalk_injective {n : ℕ} {u v : CramerNonSink n} :
    Function.Injective
      (liftInducedWalk (n := n) (u := u) (v := v)) := by
  intro p₁ p₂ h
  have hv : p₁.vertices.map Subtype.val = p₂.vertices.map Subtype.val := by
    rw [← vertices_liftInducedWalk, ← vertices_liftInducedWalk, h]
  exact TauCeti.ArrowWalk.vertices_injective
    (List.map_injective_iff.mpr Subtype.val_injective hv)

/-- No directed walk lifted from `cramerInducedDigraph n` visits `CramerVertex.sink`. -/
theorem sink_notMem_vertices_liftInducedWalk {n : ℕ} {u v : CramerNonSink n}
    (p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u v) :
    CramerVertex.sink ∉ (liftInducedWalk p).vertices := by
  rw [vertices_liftInducedWalk, List.mem_map]
  rintro ⟨w, _, hw⟩
  exact w.2 (by simp [hw])

/-- Lifting directed walks along `liftInducedWalk` preserves and reflects vertex disjointness
(`TauCeti.AreVertexDisjoint`). -/
@[grind =]
theorem areVertexDisjoint_liftInducedWalk_iff {n : ℕ} {u₁ v₁ u₂ v₂ : CramerNonSink n}
    {p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u₁ v₁}
    {q : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom u₂ v₂} :
    TauCeti.AreVertexDisjoint (liftInducedWalk p) (liftInducedWalk q) ↔
      TauCeti.AreVertexDisjoint p q := by
  simp only [TauCeti.areVertexDisjoint_iff, vertices_liftInducedWalk, List.mem_map]
  constructor
  · intro h w hwp hwq
    exact h w.1 ⟨w, hwp, rfl⟩ ⟨w, hwq, rfl⟩
  · rintro h _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hw₁₂⟩
    obtain rfl : w₁ = w₂ := Subtype.ext hw₁₂.symm
    exact h w₁ hw₁ hw₂

/-- Every directed walk from `cramerInducedInitial n r` to `cramerInducedTerminal n c` in
`cramerInducedDigraph n` equals `cramerInducedEdge r c`. -/
theorem eq_cramerInducedEdge {n : ℕ} (r c : Fin n)
    (p : TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) :
    p = cramerInducedEdge r c :=
  liftInducedWalk_injective (eq_cramerEdgeSourceMid r c (liftInducedWalk p))

/-- `cramerInducedEdge r c` is the unique directed walk from `cramerInducedInitial n r` to
`cramerInducedTerminal n c` in `cramerInducedDigraph n`. -/
instance instUniqueArrowWalkInducedSourceMid {n : ℕ} (r c : Fin n) :
    Unique (TauCeti.ArrowWalk (cramerInducedDigraph n).AdjHom
      (cramerInducedInitial n r) (cramerInducedTerminal n c)) where
  default := cramerInducedEdge r c
  uniq := eq_cramerInducedEdge r c

/-- The total path weight from `cramerInducedInitial n r` to `cramerInducedTerminal n c` in
`cramerInducedDigraph n` equals `A r c`. -/
@[simp, grind =]
theorem totalPathWeight_cramerInducedDigraph_source_mid {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (r c : Fin n) :
    TauCeti.totalPathWeight (quiverIsAcyclic_cramerInducedDigraph n)
        (cramerInducedEdgeWeight A x) (cramerInducedInitial n r) (cramerInducedTerminal n c) =
      A r c := by
  rw [TauCeti.totalPathWeight_def,
    Finset.sum_eq_single (cramerInducedEdge r c)
      (fun p _ hp ↦ (hp (eq_cramerInducedEdge r c p)).elim)
      (fun h ↦ (h (TauCeti.mem_arrowWalkFinset _ _)).elim),
    pathWeight_cramerInducedEdge]

/-- The path-weight matrix of `cramerInducedDigraph n` from `cramerInducedInitial n` to
`cramerInducedTerminal n` under `cramerInducedEdgeWeight A x` equals `A`. -/
theorem cramerInducedPathMatrix_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    TauCeti.pathWeightMatrix (quiverIsAcyclic_cramerInducedDigraph n)
        (cramerInducedEdgeWeight A x) (cramerInducedInitial n) (cramerInducedTerminal n) =
      A := by
  ext r c
  rw [TauCeti.pathWeightMatrix_apply, totalPathWeight_cramerInducedDigraph_source_mid]

end InducedSubdigraph

end Papers.arxiv_2509_04789
