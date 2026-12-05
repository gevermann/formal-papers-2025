module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankTwoComplexity
public import Papers.arxiv_2503_21672.RankThreeDegChar

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Polynomial-Time Outcome-.avoider Decision for Linear Hypergraphs of Rank 3

Polynomial-time leaf-edge reduction, BFS connected-component extraction, component-wise degree
characterization checks, and the polynomial-time decision theorem `Corollary \ref{coro:3unif_A}`
for `outcome H = .avoider` on linear hypergraphs of rank at most `3` (`arXiv:2503.21672v1`).

## Main declarations

- `Papers.arxiv_2503_21672.canonActiveE`, `initRedState`, `redStep`, `redFinal`,
  `stateToHypergraph`: polynomial-time iterated leaf-edge reduction on `FinHypergraph` matching
  `Relation.ReflTransGen ReduceStep` and producing a reduced hypergraph.
- `Papers.arxiv_2503_21672.bfsComp`: polynomial-time BFS computing the connected component
  `R.componentOf u` as a Boolean vertex mask.
- `Papers.arxiv_2503_21672.decRank3Avoider`, `decRank3Avoider_eq_true_iff`,
  `decRank3Avoider_poly`: polynomial-time decision algorithm for
  `outcome H.toHypergraph = .avoider` on linear rank-`3` hypergraphs.
- `Papers.arxiv_2503_21672.coro_3unif_A_inP_subtype`, `coro_3unif_A_inP`,
  `exists_finHypergraph_rank3_avoider_witnesses`: `InP` membership for Corollary
  `\ref{coro:3unif_A}` and non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 719–721 and 880–882):
  Corollary `\ref{coro:3unif_A}`.

## Formalization Notes

None.
-/

public section

open Set Computability
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section ListAndPolyHelpers

private lemma getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
private lemma getD_append_right {α : Type*} {l₁ l₂ : List α} {i : ℕ} (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]
private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
private lemma getD_replicate_true {n i : ℕ} (hi : i < n) :
    (List.replicate n true).getD i false = true := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma ncard_filter_range_eq_length (n : ℕ) (p : ℕ → Bool) :
    ({v : ℕ | v < n ∧ p v = true} : Set ℕ).ncard = ((List.range n).filter p).length := by
  have hset : ({v : ℕ | v < n ∧ p v = true} : Set ℕ) =
      (((List.range n).filter p).toFinset : Set ℕ) := by ext v; simp [List.mem_range]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.nodup_range.filter p)]

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  induction n with | zero => simp | succ n ih =>
    exact List.range_succ ▸ List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _,
      fun _ ha _ hb ↦ List.mem_singleton.mp hb ▸ List.mem_range.mp ha⟩

private lemma pfstU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst :=
  computableInPolyTime_fst ea unaryUnit
private lemma psndU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd :=
  computableInPolyTime_snd ea unaryUnit
private lemma pfstL {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) ea Prod.fst :=
  computableInPolyTime_fst ea (id : List Bool → List Bool)
private lemma psndL {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd :=
  computableInPolyTime_snd ea (id : List Bool → List Bool)
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma finite_sum_unit {α : Type} [Finite α] : Finite (α ⊕ Unit) := by
  let _ := Fintype.ofFinite α; infer_instance

private lemma poly_hasInc {α αΓ : Type} {ea : α → List αΓ} {fH : α → FinHypergraph}
    {fv fi : α → ℕ} (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hv : ComputableInPolyTime ea unaryUnit fv) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fH x).hasInc (fv x) (fi x)) :=
  (hH.prodMk (hv.prodMk hi)).comp finHypergraph_hasInc_poly
private lemma poly_edgeSize {α αΓ : Type} {ea : α → List αΓ} {fH : α → FinHypergraph}
    {fi : α → ℕ} (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (fH x).edgeSize (fi x)) :=
  (hH.prodMk hi).comp finHypergraph_edgeSize_poly
private lemma poly_edgeEq {α αΓ : Type} {ea : α → List αΓ} {fH : α → FinHypergraph}
    {fi fj : α → ℕ} (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fH x).edgeEqBool (fi x) (fj x)) :=
  (hH.prodMk (hi.prodMk hj)).comp finHypergraph_edgeEq_poly
private lemma poly_getD {α αΓ : Type} {ea : α → List αΓ} {fL : α → List Bool} {fk : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fL x).getD (fk x) false) :=
  (hL.prodMk hk).comp computableInPolyTime_list_getD
private lemma poly_add {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma poly_eq_const {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (c : ℕ) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x = c)) :=
  (ha.prodMk (pconst c)).comp computableInPolyTime_eq_unary
private lemma poly_lt_const {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (c : ℕ) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x < c)) :=
  (ha.prodMk (pconst c)).comp computableInPolyTime_lt_unary
private lemma poly_const_le {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fa : α → ℕ}
    (c : ℕ) (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (c ≤ fa x)) :=
  ((pconst c).prodMk ha).comp computableInPolyTime_le_unary

end ListAndPolyHelpers

section ReductionDefinitions

/-- Active vertex lookup `st.getD v false` in reduction state `st`. -/
def activeV (st : List Bool) (v : ℕ) : Bool := st.getD v false
/-- Definitional unfolding of `activeV`. -/
lemma activeV_def (st : List Bool) (v : ℕ) : activeV st v = st.getD v false := by rfl

/-- Active edge lookup `st.getD (H.numVertices + i) false` in reduction state `st`. -/
def activeE (H : FinHypergraph) (st : List Bool) (i : ℕ) : Bool :=
  st.getD (H.numVertices + i) false
/-- Definitional unfolding of `activeE`. -/
lemma activeE_def (H : FinHypergraph) (st : List Bool) (i : ℕ) :
    activeE H st i = st.getD (H.numVertices + i) false := by rfl

/-- Deduplicated active edge mask of `H`: index `i < H.numEdges` is active iff no `j < i`
represents the same hyperedge (`H.edgeEqBool j i = true`). -/
def canonActiveE (H : FinHypergraph) : List Bool :=
  (List.range H.numEdges).map fun i ↦ !((List.range i).any fun j ↦ H.edgeEqBool j i)
/-- Definitional unfolding of `canonActiveE`. -/
lemma canonActiveE_def (H : FinHypergraph) : canonActiveE H =
    (List.range H.numEdges).map fun i ↦ !((List.range i).any fun j ↦ H.edgeEqBool j i) := by rfl

/-- Initial reduction state `List.replicate H.numVertices true ++ canonActiveE H`. -/
def initRedState (H : FinHypergraph) : List Bool :=
  List.replicate H.numVertices true ++ canonActiveE H
/-- Definitional unfolding of `initRedState`. -/
lemma initRedState_def (H : FinHypergraph) :
    initRedState H = List.replicate H.numVertices true ++ canonActiveE H := by rfl

/-- Active degree of vertex `v` in reduction state `st`: count of active edge indices `i < m`
incident to `v`. -/
def activeDeg (H : FinHypergraph) (st : List Bool) (v : ℕ) : ℕ :=
  ((List.range H.numEdges).filter fun i ↦ activeE H st i && H.hasInc v i).length
/-- Definitional unfolding of `activeDeg`. -/
lemma activeDeg_def (H : FinHypergraph) (st : List Bool) (v : ℕ) : activeDeg H st v =
    ((List.range H.numEdges).filter fun i ↦ activeE H st i && H.hasInc v i).length := by rfl

/-- Whether vertex `v` is incident to edge `i` and has active degree `1` in `st`. -/
def isLeafVert (H : FinHypergraph) (st : List Bool) (i v : ℕ) : Bool :=
  H.hasInc v i && decide (activeDeg H st v = 1)
/-- Definitional unfolding of `isLeafVert`. -/
lemma isLeafVert_def (H : FinHypergraph) (st : List Bool) (i v : ℕ) :
    isLeafVert H st i v = (H.hasInc v i && decide (activeDeg H st v = 1)) := by rfl

/-- Whether active edge index `i` has size `3` and at least two active-degree-`1` vertices. -/
def isLeafEdgeIdx (H : FinHypergraph) (st : List Bool) (i : ℕ) : Bool :=
  activeE H st i && decide (H.edgeSize i = 3) &&
    decide (2 ≤ ((List.range H.numVertices).filter fun v ↦ isLeafVert H st i v).length)
/-- Definitional unfolding of `isLeafEdgeIdx`. -/
lemma isLeafEdgeIdx_def (H : FinHypergraph) (st : List Bool) (i : ℕ) : isLeafEdgeIdx H st i =
    (activeE H st i && decide (H.edgeSize i = 3) &&
      decide (2 ≤ ((List.range H.numVertices).filter fun v ↦ isLeafVert H st i v).length)) := by
  rfl

/-- Whether `i` is the smallest index satisfying `isLeafEdgeIdx H st i`. -/
def isFirstLeafEdge (H : FinHypergraph) (st : List Bool) (i : ℕ) : Bool :=
  isLeafEdgeIdx H st i && !((List.range i).any fun j ↦ isLeafEdgeIdx H st j)
/-- Definitional unfolding of `isFirstLeafEdge`. -/
lemma isFirstLeafEdge_def (H : FinHypergraph) (st : List Bool) (i : ℕ) : isFirstLeafEdge H st i =
    (isLeafEdgeIdx H st i && !((List.range i).any fun j ↦ isLeafEdgeIdx H st j)) := by rfl

/-- Whether `v` is one of the first two vertices in `isLeafVert H st i`. -/
def isFirstTwoLeafVert (H : FinHypergraph) (st : List Bool) (i v : ℕ) : Bool :=
  isLeafVert H st i v &&
    decide (((List.range v).filter fun w ↦ isLeafVert H st i w).length < 2)
/-- Definitional unfolding of `isFirstTwoLeafVert`. -/
lemma isFirstTwoLeafVert_def (H : FinHypergraph) (st : List Bool) (i v : ℕ) :
    isFirstTwoLeafVert H st i v = (isLeafVert H st i v &&
      decide (((List.range v).filter fun w ↦ isLeafVert H st i w).length < 2)) := by rfl

/-- Single leaf-edge reduction step on `(activeV, activeE)` encoded as `st : List Bool`. -/
def redStep (H : FinHypergraph) (st : List Bool) : List Bool :=
  ((List.range H.numVertices).map fun v ↦
    activeV st v && !((List.range H.numEdges).any fun i ↦
      isFirstLeafEdge H st i && isFirstTwoLeafVert H st i v)) ++
  ((List.range H.numEdges).map fun i ↦ activeE H st i && !(isFirstLeafEdge H st i))
/-- Definitional unfolding of `redStep`. -/
lemma redStep_def (H : FinHypergraph) (st : List Bool) : redStep H st =
    ((List.range H.numVertices).map fun v ↦ activeV st v && !((List.range H.numEdges).any
      fun i ↦ isFirstLeafEdge H st i && isFirstTwoLeafVert H st i v)) ++
    ((List.range H.numEdges).map fun i ↦ activeE H st i && !(isFirstLeafEdge H st i)) := by rfl

/-- Iterated leaf-edge reduction state after `H.numEdges` steps from `initRedState H`. -/
def redFinal (H : FinHypergraph) : List Bool :=
  iterUnary (fun p ↦ redStep p.1.1 p.2) initRedState H H.numEdges
/-- Definitional unfolding of `redFinal`. -/
lemma redFinal_def (H : FinHypergraph) :
    redFinal H = iterUnary (fun p ↦ redStep p.1.1 p.2) initRedState H H.numEdges := by rfl

/-- Hypergraph `Hypergraph ℕ` induced by reduction state `st`. -/
def stateToHypergraph (H : FinHypergraph) (st : List Bool) : Hypergraph ℕ where
  vertexSet := {v : ℕ | v < H.numVertices ∧ activeV st v = true}
  edgeSet := (fun i ↦ H.edgeAt i ∩ {v : ℕ | activeV st v = true}) ''
    {i : ℕ | i < H.numEdges ∧ activeE H st i = true}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨i, _, rfl⟩ v ⟨hv, hact⟩; exact ⟨(FinHypergraph.mem_edgeAt_iff.mp hv).1, hact⟩
/-- Definitional unfolding of `stateToHypergraph`. -/
lemma stateToHypergraph_def (H : FinHypergraph) (st : List Bool) : stateToHypergraph H st =
    { vertexSet := {v : ℕ | v < H.numVertices ∧ activeV st v = true}
      edgeSet := (fun i ↦ H.edgeAt i ∩ {v : ℕ | activeV st v = true}) ''
        {i : ℕ | i < H.numEdges ∧ activeE H st i = true}
      subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨_, _, rfl⟩ _ ⟨hv, h⟩; exact
        ⟨(FinHypergraph.mem_edgeAt_iff.mp hv).1, h⟩ } := by rfl

/-- Vertex set of `stateToHypergraph H st`. -/
@[simp]
theorem stateToHypergraph_vertexSet (H : FinHypergraph) (st : List Bool) :
    V(stateToHypergraph H st) = {v : ℕ | v < H.numVertices ∧ activeV st v = true} := by rfl

end ReductionDefinitions

section ReductionPolyTime

private abbrev EncHst := encodeProdList encodeFinHypergraph (id : List Bool → List Bool)

private lemma poly_activeV {α αΓ : Type} {ea : α → List αΓ} {fst : α → List Bool} {fv : α → ℕ}
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ activeV (fst x) (fv x)) :=
  (poly_getD hst hv).of_eq fun _ ↦ rfl

private lemma poly_activeE {α αΓ : Type} {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fi : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ activeE (fH x) (fst x) (fi x)) :=
  (poly_getD hst (poly_add (hH.comp finHypergraph_numVertices_poly) hi)).of_eq fun _ ↦ rfl

/-- `canonActiveE` is computable in polynomial time. -/
theorem canonActiveE_poly :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool) canonActiveE :=
  (finHypergraph_numEdges_poly.build_bool_list
    ((psndU (ea := encodeFinHypergraph)).exists_lt
      (poly_edgeEq ((pfstU (ea := encodeProdList encodeFinHypergraph unaryUnit)).comp pfstU)
        psndU (pfstU.comp psndU))).not).of_eq fun _ ↦ rfl

/-- `initRedState` is computable in polynomial time. -/
theorem initRedState_poly :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool) initRedState := by
  have hrep := (finHypergraph_numVertices_poly.prodMk (pconst true)).comp
    computableInPolyTime_list_replicate
  exact ((hrep.prodMk canonActiveE_poly).comp computableInPolyTime_list_append).of_eq fun _ ↦ rfl

private lemma poly_activeDeg {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fv : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ activeDeg (fH x) (fst x) (fv x)) :=
  ((hH.comp finHypergraph_numEdges_poly).count_lt
    ((poly_activeE (pfstU.comp hH) (pfstU.comp hst) psndU).and
      (poly_hasInc (pfstU.comp hH) (pfstU.comp hv) psndU))).of_eq fun _ ↦ rfl

private lemma poly_isLeafVert {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fi fv : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isLeafVert (fH x) (fst x) (fi x) (fv x)) :=
  ((poly_hasInc hH hv hi).and (poly_eq_const (poly_activeDeg hH hst hv) 1)).of_eq fun _ ↦ rfl

private lemma poly_isLeafEdgeIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fi : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isLeafEdgeIdx (fH x) (fst x) (fi x)) := by
  have _ := finite_sum_unit (α := αΓ)
  exact (((poly_activeE hH hst hi).and (poly_eq_const (poly_edgeSize hH hi) 3)).and
    (poly_const_le 2 ((hH.comp finHypergraph_numVertices_poly).count_lt
      (poly_isLeafVert (pfstU.comp hH) (pfstU.comp hst) (pfstU.comp hi) psndU)))).of_eq
    fun _ ↦ rfl

private lemma poly_isFirstLeafEdge {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fi : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isFirstLeafEdge (fH x) (fst x) (fi x)) := by
  have _ := finite_sum_unit (α := αΓ)
  exact ((poly_isLeafEdgeIdx hH hst hi).and
    (hi.exists_lt (poly_isLeafEdgeIdx (pfstU.comp hH) (pfstU.comp hst) psndU)).not).of_eq
    fun _ ↦ rfl

private lemma poly_isFirstTwoLeafVert {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fi fv : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hi : ComputableInPolyTime ea unaryUnit fi) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isFirstTwoLeafVert (fH x) (fst x) (fi x) (fv x)) := by
  have _ := finite_sum_unit (α := αΓ)
  exact ((poly_isLeafVert hH hst hi hv).and (poly_lt_const
    (hv.count_lt (poly_isLeafVert (pfstU.comp hH) (pfstU.comp hst) (pfstU.comp hi) psndU))
    2)).of_eq fun _ ↦ rfl

/-- `redStep` is computable in polynomial time. -/
theorem redStep_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ redStep p.1 p.2) := by
  have hH1 : ComputableInPolyTime (encodeProdList EncHst unaryUnit) encodeFinHypergraph
      (fun q ↦ q.1.1) := (pfstU (ea := EncHst)).comp pfstL
  have hst1 : ComputableInPolyTime (encodeProdList EncHst unaryUnit) (id : List Bool → List Bool)
      (fun q ↦ q.1.2) := (pfstU (ea := EncHst)).comp psndL
  have hH2 := (pfstU (ea := encodeProdList EncHst unaryUnit)).comp hH1
  have hst2 := (pfstU (ea := encodeProdList EncHst unaryUnit)).comp hst1
  have hex := ((hH1.comp finHypergraph_numEdges_poly).exists_lt
    ((poly_isFirstLeafEdge hH2 hst2 psndU).and
      (poly_isFirstTwoLeafVert hH2 hst2 psndU (pfstU.comp psndU)))).not
  have hV := ((pfstL (ea := encodeFinHypergraph)).comp
    finHypergraph_numVertices_poly).build_bool_list ((poly_activeV hst1 psndU).and hex)
  have hE := ((pfstL (ea := encodeFinHypergraph)).comp
    finHypergraph_numEdges_poly).build_bool_list
    ((poly_activeE hH1 hst1 psndU).and (poly_isFirstLeafEdge hH1 hst1 psndU).not)
  exact ((hV.prodMk hE).comp computableInPolyTime_list_append).of_eq fun _ ↦ rfl

/-- `redFinal` is computable in polynomial time. -/
theorem redFinal_poly :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool) redFinal := by
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ redStep p.1.1 p.2) :=
    ((pfstL.comp (pfstU (ea := encodeFinHypergraph))).prodMk psndL).comp redStep_poly
  have hS : ∀ (H : FinHypergraph) (j : ℕ), j ≤ H.numEdges →
      (iterUnary (fun p ↦ redStep p.1.1 p.2) initRedState H j).length ≤
        Polynomial.X.eval (encodeFinHypergraph H).length := fun H j _ ↦ by
    have hlen : (iterUnary (fun p ↦ redStep p.1.1 p.2) initRedState H j).length =
        H.numVertices + H.numEdges := by
      cases j <;>
        simp [iterUnary_zero, iterUnary_succ, initRedState_def, canonActiveE_def, redStep_def]
    rw [hlen, Polynomial.eval_X, encodeFinHypergraph_def, length_encodeProdList,
      length_encodeProdList, length_unaryUnit, length_unaryUnit]
    dsimp only at *; omega
  exact (finHypergraph_numEdges_poly.iterate_unary initRedState_poly hstep Polynomial.X hS).of_eq
    fun _ ↦ rfl

end ReductionPolyTime

section ReductionCorrectness

private structure ValidState (H : FinHypergraph) (st : List Bool) : Prop where
  len : st.length = H.numVertices + H.numEdges
  edges_inj : ∀ i < H.numEdges, ∀ j < H.numEdges,
    activeE H st i = true → activeE H st j = true → H.edgeAt i = H.edgeAt j → i = j
  edge_sub : ∀ i < H.numEdges, activeE H st i = true →
    ∀ v < H.numVertices, H.hasInc v i = true → activeV st v = true

private lemma stateToHypergraph_finite_vertexSet (H : FinHypergraph) (st : List Bool) :
    V(stateToHypergraph H st).Finite :=
  (Set.finite_lt_nat H.numVertices).subset fun _ hv ↦ hv.1

private lemma mem_stateToHypergraph_edgeSet_iff {H : FinHypergraph} {st : List Bool}
    (hsub : ∀ i < H.numEdges, activeE H st i = true →
      ∀ v < H.numVertices, H.hasInc v i = true → activeV st v = true) {e : Set ℕ} :
    e ∈ E(stateToHypergraph H st) ↔ ∃ i < H.numEdges, activeE H st i = true ∧ H.edgeAt i = e := by
  have heq : ∀ i < H.numEdges, activeE H st i = true →
      H.edgeAt i ∩ {v : ℕ | activeV st v = true} = H.edgeAt i := fun i hi hact ↦ by
    ext v; simp only [Set.mem_inter_iff, FinHypergraph.mem_edgeAt_iff, Set.mem_ofPred_eq]
    exact ⟨And.left, fun hv ↦ ⟨hv, hsub i hi hact v hv.1 hv.2⟩⟩
  rw [stateToHypergraph_def]
  exact ⟨fun ⟨i, ⟨hi, ha⟩, he⟩ ↦ ⟨i, hi, ha, (heq i hi ha).symm.trans he⟩,
    fun ⟨i, hi, ha, he⟩ ↦ ⟨i, ⟨hi, ha⟩, (heq i hi ha).trans he⟩⟩

private lemma stateToHypergraph_degree_eq {H : FinHypergraph} {st : List Bool}
    (hval : ValidState H st) {v : ℕ} (hv : v < H.numVertices) :
    (stateToHypergraph H st).degree v = activeDeg H st v := by
  let I : Set ℕ := {i : ℕ | i < H.numEdges ∧ activeE H st i = true ∧ H.hasInc v i = true}
  have hinc : (stateToHypergraph H st).incEdges v = H.edgeAt '' I := by
    ext e; simp only [Hypergraph.mem_incEdges_iff,
      mem_stateToHypergraph_edgeSet_iff hval.edge_sub, Set.mem_image, Set.mem_ofPred_eq, I]
    exact ⟨by rintro ⟨⟨i, hi, ha, rfl⟩, hve⟩; exact ⟨i, ⟨hi, ha,
        (FinHypergraph.mem_edgeAt_iff.mp hve).2⟩, rfl⟩,
      by rintro ⟨i, ⟨hi, ha, hvi⟩, rfl⟩; exact ⟨⟨i, hi, ha, rfl⟩,
        FinHypergraph.mem_edgeAt_iff.mpr ⟨hv, hvi⟩⟩⟩
  have hinj : Set.InjOn H.edgeAt I := fun i hi j hj ↦ hval.edges_inj i hi.1 j hj.1 hi.2.1 hj.2.1
  rw [Hypergraph.degree_def, hinc, hinj.ncard_image, activeDeg_def,
    ← ncard_filter_range_eq_length H.numEdges fun i ↦ activeE H st i && H.hasInc v i]
  congr 1; ext i; simp [I, Bool.and_eq_true]

private lemma validState_initRedState (H : FinHypergraph) :
    ValidState H (initRedState H) ∧ stateToHypergraph H (initRedState H) = H.toHypergraph := by
  have hlenV : (List.replicate H.numVertices true).length = H.numVertices := List.length_replicate
  have hactV : ∀ v < H.numVertices, activeV (initRedState H) v = true := fun v hv ↦ by
    rw [activeV_def, initRedState_def, getD_append_left _ (by omega), getD_replicate_true hv]
  have hactE : ∀ i < H.numEdges,
      activeE H (initRedState H) i = !((List.range i).any fun j ↦ H.edgeEqBool j i) :=
    fun i hi ↦ by
      rw [activeE_def, initRedState_def, getD_append_right _ (by omega), hlenV,
        Nat.add_sub_cancel_left, canonActiveE_def, getD_map_range H.numEdges _ _ hi]
  have hno_lt : ∀ {a b}, a < b → b < H.numEdges → activeE H (initRedState H) b = true →
      H.edgeAt a = H.edgeAt b → False := fun {a b} hab hb hactb heq ↦ by
    have hb' := (hactE b hb).symm.trans hactb; rw [Bool.not_eq_true', List.any_eq_false] at hb'
    exact hb' a (List.mem_range.mpr hab) ((FinHypergraph.edgeEqBool_eq_true_iff H a b).mpr heq)
  have hval : ValidState H (initRedState H) :=
    { len := by simp [initRedState_def, canonActiveE_def]
      edges_inj := fun i hi j hj hacti hactj heq ↦ (Nat.lt_trichotomy i j).elim
        (fun h ↦ absurd heq (hno_lt h hj hactj)) fun h ↦ h.elim id fun h ↦
          absurd heq.symm (hno_lt h hi hacti)
      edge_sub := fun _ _ _ v hv _ ↦ hactV v hv }
  refine ⟨hval, ?_⟩; ext x
  · simp only [stateToHypergraph_vertexSet, FinHypergraph.toHypergraph_vertexSet,
      Set.mem_ofPred_eq, and_iff_left_iff_imp]; exact fun hx ↦ hactV x hx
  · simp only [mem_stateToHypergraph_edgeSet_iff hval.edge_sub,
      FinHypergraph.mem_toHypergraph_edgeSet_iff]
    refine ⟨fun ⟨i, hi, _, he⟩ ↦ ⟨i, hi, he⟩, fun ⟨i, hi, he⟩ ↦ ?_⟩
    classical
    let hex : ∃ j, j < H.numEdges ∧ H.edgeAt j = x := ⟨i, hi, he⟩
    let j := Nat.find hex; have hj := Nat.find_spec hex
    refine ⟨j, hj.1, ?_, hj.2⟩
    rw [hactE j hj.1, Bool.not_eq_true', List.any_eq_false]; intro k hk hkeq
    rw [List.mem_range] at hk; rw [FinHypergraph.edgeEqBool_eq_true_iff] at hkeq
    exact Nat.find_min hex hk ⟨hk.trans hj.1, hkeq.trans hj.2⟩

private lemma firstTwoLeafVert_props {n : ℕ} (P : ℕ → Bool)
    (hle : 2 ≤ ((List.range n).filter P).length) :
    ∃ b c, b < n ∧ c < n ∧ b < c ∧ P b = true ∧ P c = true ∧
      ∀ v < n, (P v && decide (((List.range v).filter P).length < 2)) = true ↔
        v = b ∨ v = c := by
  let L := (List.range n).filter P; have hLlen : 2 ≤ L.length := hle
  let b := L[0]'(by omega); let c := L[1]'(by omega)
  have hpair : L.Pairwise (· < ·) := (pairwise_lt_range n).filter P
  have hbM := List.mem_filter.mp (List.getElem_mem (l := L) (n := 0) (by omega))
  have hcM := List.mem_filter.mp (List.getElem_mem (l := L) (n := 1) (by omega))
  have hbn : b < n := List.mem_range.mp hbM.1; have hcn : c < n := List.mem_range.mp hcM.1
  have hbc : b < c := List.pairwise_iff_getElem.mp hpair 0 1 (by omega) (by omega) (by omega)
  have hpos_of_mem : ∀ w ∈ L, w = b ∨ w = c ∨ (b < w ∧ c < w) := fun w hw ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases k with _ | _ | k
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr
      ⟨List.pairwise_iff_getElem.mp hpair 0 (k + 2) (by omega) hk (by omega),
       List.pairwise_iff_getElem.mp hpair 1 (k + 2) (by omega) hk (by omega)⟩)]
  refine ⟨b, c, hbn, hcn, hbc, hbM.2, hcM.2, fun v hvn ↦ ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor
  · rintro ⟨hPv, hlt⟩
    rcases hpos_of_mem v (List.mem_filter.mpr ⟨List.mem_range.mpr hvn, hPv⟩) with
      rfl | rfl | ⟨hbv, hcv⟩
    exacts [.inl rfl, .inr rfl, by
      have hsub : ({b, c} : Finset ℕ) ⊆ ((List.range v).filter P).toFinset := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_filter, List.mem_range] at hz ⊢
        exact hz.elim (fun h ↦ h ▸ ⟨hbv, hbM.2⟩) fun h ↦ h ▸ ⟨hcv, hcM.2⟩
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      rw [Finset.card_pair hbc.ne] at this; omega]
  · rintro (rfl | rfl)
    · have hemp : (List.range b).filter P = [] := List.eq_nil_iff_forall_not_mem.mpr fun w hw ↦ by
        simp only [List.mem_filter, List.mem_range] at hw
        rcases hpos_of_mem w (List.mem_filter.mpr ⟨List.mem_range.mpr (hw.1.trans hbn), hw.2⟩)
          with rfl | rfl | ⟨_, _⟩ <;> omega
      exact ⟨hbM.2, by simp [hemp]⟩
    · have hsub : ((List.range c).filter P).toFinset ⊆ ({b} : Finset ℕ) := fun w hw ↦ by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hw
        rcases hpos_of_mem w (List.mem_filter.mpr ⟨List.mem_range.mpr (hw.1.trans hcn), hw.2⟩)
          with rfl | rfl | ⟨_, _⟩ <;> [exact Finset.mem_singleton_self _; omega; omega]
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton b).le
      rw [List.toFinset_card_of_nodup (List.nodup_range.filter P)] at hcard
      exact ⟨hcM.2, by omega⟩

private def activeECount (H : FinHypergraph) (st : List Bool) : ℕ :=
  ((List.range H.numEdges).filter fun i ↦ activeE H st i).length

private lemma redStep_step_of_exists {H : FinHypergraph} {st : List Bool} (hval : ValidState H st)
    (hex : ∃ i < H.numEdges, isLeafEdgeIdx H st i = true) :
    ValidState H (redStep H st) ∧
      ReduceStep (stateToHypergraph H st) (stateToHypergraph H (redStep H st)) ∧
      activeECount H (redStep H st) + 1 = activeECount H st := by
  classical
  let i₀ := Nat.find hex
  obtain ⟨hi₀, hleaf₀⟩ : i₀ < H.numEdges ∧ isLeafEdgeIdx H st i₀ = true := Nat.find_spec hex
  have hmin₀ : ∀ j < i₀, isLeafEdgeIdx H st j = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex hj ⟨hj.trans hi₀, h⟩
  have hfirst_iff : ∀ i < H.numEdges, isFirstLeafEdge H st i = true ↔ i = i₀ := fun i hi ↦ by
    simp only [isFirstLeafEdge_def, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      List.mem_range]
    exact ⟨fun ⟨hl, hno⟩ ↦ le_antisymm (by by_contra hgt; exact hno i₀ (by omega) hleaf₀)
        (Nat.find_le ⟨hi, hl⟩),
      fun h ↦ h ▸ ⟨hleaf₀, fun j hj hlj ↦ by simp [hmin₀ j hj] at hlj⟩⟩
  have hleaf_parts := hleaf₀
  simp only [isLeafEdgeIdx_def, Bool.and_eq_true, decide_eq_true_eq] at hleaf_parts
  obtain ⟨⟨hact₀, hsize₀⟩, hcnt2⟩ := hleaf_parts
  obtain ⟨b, c, hbn, hcn, hbc, hLb, hLc, hvert_iff⟩ :=
    firstTwoLeafVert_props (isLeafVert H st i₀) hcnt2
  let st' := redStep H st
  have hlenV : ((List.range H.numVertices).map fun v ↦
      activeV st v && !((List.range H.numEdges).any fun i ↦
        isFirstLeafEdge H st i && isFirstTwoLeafVert H st i v)).length = H.numVertices := by simp
  have hactV' : ∀ v < H.numVertices,
      activeV st' v = true ↔ activeV st v = true ∧ v ≠ b ∧ v ≠ c := fun v hv ↦ by
    rw [activeV_def, show st' = _ from redStep_def H st, getD_append_left _ (by omega),
      getD_map_range H.numVertices _ _ hv]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hvb, hvc⟩ i hi hand ↦ ?_⟩
    · have hfalse := h i₀ hi₀; rw [(hfirst_iff i₀ hi₀).mpr rfl] at hfalse
      simp only [true_and] at hfalse
      have hnot := mt (hvert_iff v hv).mpr; simp only [not_or] at hnot
      exact hnot (by simpa [isFirstTwoLeafVert_def] using hfalse)
    · rw [(hfirst_iff i hi).mp hand.1] at hand
      rcases (hvert_iff v hv).mp (by simpa [isFirstTwoLeafVert_def] using hand.2) with
        rfl | rfl <;> tauto
  have hactE' : ∀ i < H.numEdges,
      activeE H st' i = true ↔ activeE H st i = true ∧ i ≠ i₀ := fun i hi ↦ by
    rw [activeE_def, show st' = _ from redStep_def H st, getD_append_right _ (by omega), hlenV,
      Nat.add_sub_cancel_left, getD_map_range H.numEdges _ _ hi]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    exact and_congr_right fun _ ↦ not_congr (hfirst_iff i hi)
  obtain ⟨hinc_b, hdb⟩ : H.hasInc b i₀ = true ∧ activeDeg H st b = 1 := by
    simpa [isLeafVert_def] using hLb
  obtain ⟨hinc_c, hdc⟩ : H.hasInc c i₀ = true ∧ activeDeg H st c = 1 := by
    simpa [isLeafVert_def] using hLc
  have hnot_deg1 : ∀ x, H.hasInc x i₀ = true → activeDeg H st x = 1 →
      ∀ i < H.numEdges, i ≠ i₀ → activeE H st i = true → H.hasInc x i = true → False := by
    intro x hx_inc hdx i hi hne0 hacti0 hxi
    have hsub : ({i, i₀} : Finset ℕ) ⊆ ((List.range H.numEdges).filter
        fun j ↦ activeE H st j && H.hasInc x j).toFinset := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_filter, List.mem_range, Bool.and_eq_true] at hj ⊢
      exact hj.elim (fun h ↦ h ▸ ⟨hi, hacti0, hxi⟩) fun h ↦ h ▸ ⟨hi₀, hact₀, hx_inc⟩
    have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [Finset.card_pair hne0] at hcard; change 2 ≤ activeDeg H st x at hcard; omega
  have hval' : ValidState H st' :=
    { len := by simp [st', redStep_def]
      edges_inj := fun i hi j hj h1 h2 ↦
        hval.edges_inj i hi j hj ((hactE' i hi).mp h1).1 ((hactE' j hj).mp h2).1
      edge_sub := fun i hi hacti v hv hvi ↦ by
        obtain ⟨hacti0, hne0⟩ := (hactE' i hi).mp hacti
        exact (hactV' v hv).mpr ⟨hval.edge_sub i hi hacti0 v hv hvi,
          fun hvb ↦ hnot_deg1 b hinc_b hdb i hi hne0 hacti0 (hvb ▸ hvi),
          fun hvc ↦ hnot_deg1 c hinc_c hdc i hi hne0 hacti0 (hvc ▸ hvi)⟩ }
  let R := stateToHypergraph H st; let R' := stateToHypergraph H st'; let e := H.edgeAt i₀
  have heR : e ∈ E(R) :=
    (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mpr ⟨i₀, hi₀, hact₀, rfl⟩
  have hef : e.Finite := (Set.finite_lt_nat H.numVertices).subset
    fun _ hw ↦ (FinHypergraph.mem_edgeAt_iff.mp hw).1
  have he3 : e.ncard = 3 := by rw [← FinHypergraph.edgeSize_eq_ncard, hsize₀]
  have hbe : b ∈ e := FinHypergraph.mem_edgeAt_iff.mpr ⟨hbn, hinc_b⟩
  have hce : c ∈ e := FinHypergraph.mem_edgeAt_iff.mpr ⟨hcn, hinc_c⟩
  have hRb : R.degree b = 1 := (stateToHypergraph_degree_eq hval hbn).trans hdb
  have hRc : R.degree c = 1 := (stateToHypergraph_degree_eq hval hcn).trans hdc
  have hleafR : IsLeafEdge R e := by
    refine (isLeafEdge_def R e).mpr ⟨heR, ?_⟩
    have hsub : {v ∈ e | 1 < R.degree v} ⊆ e \ {b, c} := fun v ⟨hve, hdv⟩ ↦
      ⟨hve, fun h ↦ h.elim (fun hvb ↦ by rw [hvb, hRb] at hdv; omega)
        (fun hvc ↦ by rw [Set.mem_singleton_iff.mp hvc, hRc] at hdv; omega)⟩
    have hcard_diff : (e \ {b, c}).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.insert_subset hbe (Set.singleton_subset_iff.mpr hce))
        ((Set.finite_singleton c).insert b), he3, Set.ncard_pair hbc.ne]
    have hsubF : ({v ∈ e | 1 < R.degree v} : Set ℕ).Finite := hef.subset fun _ hv ↦ hv.1
    have _ := hsubF.to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp
      ((Set.ncard_le_ncard hsub hef.sdiff).trans_eq hcard_diff)
  have hsets := reduceStep_vertexSet_and_edgeSet heR hbe hce hbc.ne hRb hRc
  have hR'_eq : R' = deleteVertex (contractVertex R b) c := by
    ext x
    · rw [hsets.1, stateToHypergraph_vertexSet, stateToHypergraph_vertexSet]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hax⟩ ↦ let ⟨ha0, hxb, hxc⟩ := (hactV' x hx).mp hax
          ⟨⟨hx, ha0⟩, fun h ↦ h.elim hxb hxc⟩,
        fun ⟨⟨hx, hax⟩, hnot⟩ ↦
          ⟨hx, (hactV' x hx).mpr ⟨hax, fun h ↦ hnot (.inl h), fun h ↦ hnot (.inr h)⟩⟩⟩
    · rw [hsets.2]; simp only [R, R', mem_stateToHypergraph_edgeSet_iff hval.edge_sub,
        mem_stateToHypergraph_edgeSet_iff hval'.edge_sub, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, ha, rfl⟩; obtain ⟨ha0, hne0⟩ := (hactE' i hi).mp ha
        exact ⟨⟨i, hi, ha0, rfl⟩, fun heq ↦ hne0 (hval.edges_inj i hi i₀ hi₀ ha0 hact₀ heq)⟩
      · rintro ⟨⟨i, hi, ha0, rfl⟩, hne_e⟩
        exact ⟨i, hi, (hactE' i hi).mpr ⟨ha0, fun h ↦ hne_e (h ▸ rfl)⟩, rfl⟩
  have hcnt_eq : activeECount H st' + 1 = activeECount H st := by
    let S := ((List.range H.numEdges).filter fun i ↦ activeE H st i).toFinset
    have hS' : ((List.range H.numEdges).filter fun i ↦ activeE H st' i).toFinset =
        S.erase i₀ := by
      ext i; simp only [S, Finset.mem_erase, List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨fun ⟨hi, hai⟩ ↦ ⟨((hactE' i hi).mp hai).2, hi, ((hactE' i hi).mp hai).1⟩,
        fun ⟨hne, hi, hai⟩ ↦ ⟨hi, (hactE' i hi).mpr ⟨hai, hne⟩⟩⟩
    rw [activeECount, activeECount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _), hS',
      Finset.card_erase_add_one
        (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hi₀, hact₀⟩))]
  exact ⟨hval', (reduceStep_def R R').mpr
    ⟨e, b, c, hleafR, hef, he3, hbe, hce, hbc.ne, hRb, hRc, hR'_eq⟩, hcnt_eq⟩

private lemma redStep_fix_and_isReduced {H : FinHypergraph} {st : List Bool}
    (hval : ValidState H st) (hno : ¬ ∃ i < H.numEdges, isLeafEdgeIdx H st i = true) :
    redStep H st = st ∧ IsReduced (stateToHypergraph H st) := by
  have hfirst : ∀ i < H.numEdges, isFirstLeafEdge H st i = false := fun i hi ↦ by
    simp [isFirstLeafEdge_def, Bool.eq_false_iff.mpr fun h ↦ hno ⟨i, hi, h⟩]
  have hfix : redStep H st = st := by
    have hlen_eq : (redStep H st).length = st.length := by simp [redStep_def, hval.len]
    refine List.ext_getElem hlen_eq fun k hk _ ↦ ?_; have hlen := hval.len
    rw [← List.getD_eq_getElem (redStep H st) false hk,
      ← List.getD_eq_getElem st false (hlen_eq ▸ hk)]
    by_cases hkv : k < H.numVertices
    · rw [redStep_def, getD_append_left _ (by simp [hkv]), getD_map_range H.numVertices _ _ hkv,
        List.any_eq_false.mpr fun i hi ↦ by simp [hfirst i (List.mem_range.mp hi)],
        Bool.not_false, Bool.and_true, activeV_def]
    · have hkE : k - H.numVertices < H.numEdges := by omega
      rw [redStep_def, getD_append_right _ (by simp; omega), List.length_map, List.length_range,
        getD_map_range H.numEdges _ _ hkE, hfirst _ hkE, Bool.not_false, Bool.and_true,
        activeE_def, Nat.add_sub_cancel' (by omega)]
  refine ⟨hfix, ?_⟩
  rw [isReduced_iff_no_leafEdge (stateToHypergraph_finite_vertexSet H st)]
  rintro e he ⟨he3, h2⟩
  obtain ⟨i, hi, hact, rfl⟩ := (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mp he
  have hset : {v ∈ H.edgeAt i | (stateToHypergraph H st).degree v = 1} =
      {v : ℕ | v < H.numVertices ∧ isLeafVert H st i v = true} := by
    ext v; simp only [Set.mem_ofPred_eq, FinHypergraph.mem_edgeAt_iff, isLeafVert_def,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨hv, hinc⟩, hd⟩ ↦ ⟨hv, hinc, (stateToHypergraph_degree_eq hval hv).symm.trans hd⟩,
      fun ⟨hv, hinc, hd⟩ ↦ ⟨⟨hv, hinc⟩, (stateToHypergraph_degree_eq hval hv).trans hd⟩⟩
  rw [hset, ncard_filter_range_eq_length] at h2
  exact hno ⟨i, hi, by simp [isLeafEdgeIdx_def, hact, FinHypergraph.edgeSize_eq_ncard, he3, h2]⟩

private lemma redFinal_invariant (H : FinHypergraph) :
    ValidState H (redFinal H) ∧
      Relation.ReflTransGen ReduceStep H.toHypergraph (stateToHypergraph H (redFinal H)) ∧
      IsReduced (stateToHypergraph H (redFinal H)) := by
  let seq := iterUnary (fun p ↦ redStep p.1.1 p.2) initRedState H
  have hstep : ∀ n, ValidState H (seq n) ∧
      Relation.ReflTransGen ReduceStep H.toHypergraph (stateToHypergraph H (seq n)) ∧
      (IsReduced (stateToHypergraph H (seq n)) ∨ activeECount H (seq n) + n ≤ H.numEdges) := by
    intro n; induction n with
    | zero =>
      obtain ⟨hval, hinit⟩ := validState_initRedState H
      have hcnt : activeECount H (initRedState H) ≤ H.numEdges := by
        simpa [activeECount] using List.length_filter_le (l := List.range H.numEdges)
          (p := fun i ↦ activeE H (initRedState H) i)
      rw [show seq 0 = initRedState H from iterUnary_zero _ _ _]
      exact ⟨hval, hinit ▸ .refl, Or.inr (by omega)⟩
    | succ k ih =>
      obtain ⟨hval, hrt, hor⟩ := ih
      rw [show seq (k + 1) = redStep H (seq k) from iterUnary_succ _ _ _ k]
      by_cases hex : ∃ i < H.numEdges, isLeafEdgeIdx H (seq k) i = true
      · obtain ⟨hval', hs, _⟩ := redStep_step_of_exists hval hex
        have hcnt_le : activeECount H (seq k) + k ≤ H.numEdges := hor.elim (fun hred ↦ by
          obtain ⟨e, _, _, hleaf, _, he3, _⟩ := (reduceStep_def _ _).mp hs
          exact absurd he3 (isReduced_iff.mp hred e hleaf)) id
        exact ⟨hval', hrt.tail hs, Or.inr (by omega)⟩
      · obtain ⟨hfix, hred⟩ := redStep_fix_and_isReduced hval hex
        rw [hfix]; exact ⟨hval, hrt, Or.inl hred⟩
  obtain ⟨hval, hrt, hor⟩ := hstep H.numEdges
  rw [show redFinal H = seq H.numEdges from redFinal_def H]
  refine ⟨hval, hrt, hor.elim id fun hle ↦ ?_⟩
  rw [isReduced_iff]; intro e hleaf
  obtain ⟨i, hi, hact, _⟩ := (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mp hleaf.mem
  have hpos : 0 < activeECount H (seq H.numEdges) :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hact⟩)
  omega

private lemma reflTransGen_reduceStep_invariants {V : Type*} {A B : Hypergraph V}
    (hVA : V(A).Finite) (hrel : Relation.ReflTransGen ReduceStep A B) :
    V(B).Finite ∧ outcome B = outcome A ∧ (A.IsBounded 3 → B.IsBounded 3) ∧
      (A.IsLinear → B.IsLinear) ∧ (∅ ∉ E(A) → ∅ ∉ E(B)) := by
  induction hrel using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hVA, rfl, id, id, id⟩
  | head hs _ ih =>
    have hV' := (reduceStep_finite_vertexSet_iff hs).mpr hVA
    obtain ⟨hVB, hout, hb, hlin, h0⟩ := ih hV'
    exact ⟨hVB, hout.trans (reduceStep_outcome_eq hVA hs),
      fun hA ↦ hb (reduceStep_isBounded hA hs), fun hA ↦ hlin (reduceStep_isLinear hA hs),
      fun hA ↦ h0 (reduceStep_not_empty_mem hA hs)⟩

end ReductionCorrectness

section BFSAndComponentDefinitions

/-- Adjacency predicate testing whether active vertices `w` and `v` share an active edge. -/
def adjActive (H : FinHypergraph) (st : List Bool) (w v : ℕ) : Bool :=
  (List.range H.numEdges).any fun i ↦ activeE H st i && H.hasInc w i && H.hasInc v i
/-- Definitional unfolding of `adjActive`. -/
lemma adjActive_def (H : FinHypergraph) (st : List Bool) (w v : ℕ) : adjActive H st w v =
    ((List.range H.numEdges).any fun i ↦
      activeE H st i && H.hasInc w i && H.hasInc v i) := by rfl

/-- Initial singleton visited vector for BFS from vertex `u` on `H`. -/
def bfsInit (H : FinHypergraph) (st : List Bool) (u : ℕ) : List Bool :=
  (List.range H.numVertices).map fun v ↦ decide (v = u) && activeV st u
/-- Definitional unfolding of `bfsInit`. -/
lemma bfsInit_def (H : FinHypergraph) (st : List Bool) (u : ℕ) : bfsInit H st u =
    (List.range H.numVertices).map fun v ↦ decide (v = u) && activeV st u := by rfl

/-- Single breadth-first expansion step on visited mask `vis` along active edges in `st`. -/
def bfsStep (H : FinHypergraph) (st vis : List Bool) : List Bool :=
  (List.range H.numVertices).map fun v ↦
    vis.getD v false ||
      (activeV st v && (List.range H.numVertices).any fun w ↦
        vis.getD w false && adjActive H st w v)
/-- Definitional unfolding of `bfsStep`. -/
lemma bfsStep_def (H : FinHypergraph) (st vis : List Bool) :
    bfsStep H st vis = (List.range H.numVertices).map fun v ↦
      vis.getD v false ||
        (activeV st v && (List.range H.numVertices).any fun w ↦
          vis.getD w false && adjActive H st w v) := by rfl

/-- Connected-component Boolean mask of vertex `u` in `stateToHypergraph H st`, computed via
`H.numVertices` iterations of `bfsStep`. -/
def bfsComp (H : FinHypergraph) (st : List Bool) (u : ℕ) : List Bool :=
  iterUnary (fun p ↦ bfsStep p.1.1.1.1 p.1.1.1.2 p.2) (fun q ↦ bfsInit q.1.1 q.1.2 q.2)
    ((H, st), u) H.numVertices
/-- Definitional unfolding of `bfsComp`. -/
lemma bfsComp_def (H : FinHypergraph) (st : List Bool) (u : ℕ) :
    bfsComp H st u = iterUnary (fun p ↦ bfsStep p.1.1.1.1 p.1.1.1.2 p.2)
      (fun q ↦ bfsInit q.1.1 q.1.2 q.2) ((H, st), u) H.numVertices := by rfl

/-- Membership test for active edge index `i` inside component mask `comp`. -/
def edgeInComp (H : FinHypergraph) (st comp : List Bool) (i : ℕ) : Bool :=
  activeE H st i && (List.range H.numVertices).all fun v ↦ !(H.hasInc v i) || comp.getD v false
/-- Definitional unfolding of `edgeInComp`. -/
lemma edgeInComp_def (H : FinHypergraph) (st comp : List Bool) (i : ℕ) : edgeInComp H st comp i =
    (activeE H st i &&
      (List.range H.numVertices).all fun v ↦ !(H.hasInc v i) || comp.getD v false) := by rfl

/-- Order (number of vertices) of the connected component specified by `comp`. -/
def compOrder (H : FinHypergraph) (comp : List Bool) : ℕ :=
  ((List.range H.numVertices).filter fun v ↦ comp.getD v false).length
/-- Definitional unfolding of `compOrder`. -/
lemma compOrder_def (H : FinHypergraph) (comp : List Bool) : compOrder H comp =
    ((List.range H.numVertices).filter fun v ↦ comp.getD v false).length := by rfl

/-- Size (number of active edges) of the connected component specified by `comp`. -/
def compSize (H : FinHypergraph) (st comp : List Bool) : ℕ :=
  ((List.range H.numEdges).filter fun i ↦ edgeInComp H st comp i).length
/-- Definitional unfolding of `compSize`. -/
lemma compSize_def (H : FinHypergraph) (st comp : List Bool) : compSize H st comp =
    ((List.range H.numEdges).filter fun i ↦ edgeInComp H st comp i).length := by rfl

/-- Boolean test for `3`-uniformity of all edges in component `comp`. -/
def compIsUnif3 (H : FinHypergraph) (st comp : List Bool) : Bool :=
  (List.range H.numEdges).all fun i ↦ !(edgeInComp H st comp i) || decide (H.edgeSize i = 3)
/-- Definitional unfolding of `compIsUnif3`. -/
lemma compIsUnif3_def (H : FinHypergraph) (st comp : List Bool) : compIsUnif3 H st comp =
    ((List.range H.numEdges).all fun i ↦
      !(edgeInComp H st comp i) || decide (H.edgeSize i = 3)) := by rfl

/-- Boolean test checking every vertex in `comp` has active degree `1` or `2`. -/
def compDegOneOrTwo (H : FinHypergraph) (st comp : List Bool) : Bool :=
  (List.range H.numVertices).all fun v ↦
    !(comp.getD v false) || (decide (activeDeg H st v = 1) || decide (activeDeg H st v = 2))
/-- Definitional unfolding of `compDegOneOrTwo`. -/
lemma compDegOneOrTwo_def (H : FinHypergraph) (st comp : List Bool) :
    compDegOneOrTwo H st comp = ((List.range H.numVertices).all fun v ↦ !(comp.getD v false) ||
      (decide (activeDeg H st v = 1) || decide (activeDeg H st v = 2))) := by rfl

/-- Boolean test checking every vertex in `comp` has active degree `2`. -/
def compDegTwo (H : FinHypergraph) (st comp : List Bool) : Bool :=
  (List.range H.numVertices).all fun v ↦ !(comp.getD v false) || decide (activeDeg H st v = 2)
/-- Definitional unfolding of `compDegTwo`. -/
lemma compDegTwo_def (H : FinHypergraph) (st comp : List Bool) : compDegTwo H st comp =
    ((List.range H.numVertices).all fun v ↦
      !(comp.getD v false) || decide (activeDeg H st v = 2)) := by rfl

/-- Boolean test checking every edge in `comp` has exactly one active-degree-`1` vertex. -/
def compEachEdgeOneDeg1 (H : FinHypergraph) (st comp : List Bool) : Bool :=
  (List.range H.numEdges).all fun i ↦
    !(edgeInComp H st comp i) ||
      decide (((List.range H.numVertices).filter fun v ↦ isLeafVert H st i v).length = 1)
/-- Definitional unfolding of `compEachEdgeOneDeg1`. -/
lemma compEachEdgeOneDeg1_def (H : FinHypergraph) (st comp : List Bool) :
    compEachEdgeOneDeg1 H st comp = ((List.range H.numEdges).all fun i ↦
      !(edgeInComp H st comp i) ||
        decide (((List.range H.numVertices).filter fun v ↦ isLeafVert H st i v).length = 1)) := by
  rfl

/-- Degree-characterization test for hypergraph cycles on component `comp`. -/
def compIsCycle (H : FinHypergraph) (st comp : List Bool) : Bool :=
  decide (3 ≤ compSize H st comp) && compIsUnif3 H st comp &&
    compDegOneOrTwo H st comp && compEachEdgeOneDeg1 H st comp
/-- Definitional unfolding of `compIsCycle`. -/
lemma compIsCycle_def (H : FinHypergraph) (st comp : List Bool) :
    compIsCycle H st comp = (decide (3 ≤ compSize H st comp) && compIsUnif3 H st comp &&
      compDegOneOrTwo H st comp && compEachEdgeOneDeg1 H st comp) := by rfl

/-- Degree-characterization test for prisms on component `comp`. -/
def compIsPrism (H : FinHypergraph) (st comp : List Bool) : Bool :=
  decide (compOrder H comp = 6) && decide (compSize H st comp = 4) &&
    compIsUnif3 H st comp && compDegTwo H st comp
/-- Definitional unfolding of `compIsPrism`. -/
lemma compIsPrism_def (H : FinHypergraph) (st comp : List Bool) :
    compIsPrism H st comp = (decide (compOrder H comp = 6) && decide (compSize H st comp = 4) &&
      compIsUnif3 H st comp && compDegTwo H st comp) := by rfl

/-- Degree/invariant test for isolated `2`-edges on connected component `comp`. -/
def compIsIsoTwoEdge (H : FinHypergraph) (st comp : List Bool) : Bool :=
  decide (compOrder H comp = 2) && decide (compSize H st comp = 1)
/-- Definitional unfolding of `compIsIsoTwoEdge`. -/
lemma compIsIsoTwoEdge_def (H : FinHypergraph) (st comp : List Bool) :
    compIsIsoTwoEdge H st comp =
      (decide (compOrder H comp = 2) && decide (compSize H st comp = 1)) := by rfl

/-- Degree/invariant test for isolated vertices on component `comp`. -/
def compIsIsoVertex (H : FinHypergraph) (st comp : List Bool) : Bool :=
  decide (compOrder H comp = 1) && decide (compSize H st comp = 0)
/-- Definitional unfolding of `compIsIsoVertex`. -/
lemma compIsIsoVertex_def (H : FinHypergraph) (st comp : List Bool) :
    compIsIsoVertex H st comp =
      (decide (compOrder H comp = 1) && decide (compSize H st comp = 0)) := by rfl

/-- Component recognition predicate testing whether `comp` is a hypergraph cycle, prism,
isolated `2`-edge, or isolated vertex. -/
def compIsGood (H : FinHypergraph) (st comp : List Bool) : Bool :=
  compIsCycle H st comp || compIsPrism H st comp ||
    compIsIsoTwoEdge H st comp || compIsIsoVertex H st comp
/-- Definitional unfolding of `compIsGood`. -/
lemma compIsGood_def (H : FinHypergraph) (st comp : List Bool) : compIsGood H st comp =
    (compIsCycle H st comp || compIsPrism H st comp ||
      compIsIsoTwoEdge H st comp || compIsIsoVertex H st comp) := by rfl

/-- Polynomial-time decision algorithm checking whether a linear hypergraph `H` of rank at most
`3` has outcome `.avoider`. -/
def decRank3Avoider (H : FinHypergraph) : Bool :=
  !(H.hasZeroEdge) &&
    let st := redFinal H
    (List.range H.numVertices).all fun u ↦ !(activeV st u) || compIsGood H st (bfsComp H st u)
/-- Definitional unfolding of `decRank3Avoider`. -/
lemma decRank3Avoider_def (H : FinHypergraph) : decRank3Avoider H = (!(H.hasZeroEdge) &&
    (List.range H.numVertices).all fun u ↦
      !(activeV (redFinal H) u) || compIsGood H (redFinal H) (bfsComp H (redFinal H) u)) := by rfl

end BFSAndComponentDefinitions

section BFSPolyTime

private abbrev EncHstU := encodeProdList EncHst unaryUnit
private abbrev EncHstL := encodeProdList EncHst (id : List Bool → List Bool)

private lemma poly_adjActive {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fst : α → List Bool} {fw fv : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst)
    (hw : ComputableInPolyTime ea unaryUnit fw) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ adjActive (fH x) (fst x) (fw x) (fv x)) :=
  ((hH.comp finHypergraph_numEdges_poly).exists_lt
    (((poly_activeE (pfstU.comp hH) (pfstU.comp hst) psndU).and
      (poly_hasInc (pfstU.comp hH) (pfstU.comp hw) psndU)).and
      (poly_hasInc (pfstU.comp hH) (pfstU.comp hv) psndU))).of_eq fun _ ↦ rfl

private lemma bfsInit_poly : ComputableInPolyTime EncHstU (id : List Bool → List Bool)
    (fun p ↦ bfsInit p.1.1 p.1.2 p.2) := by
  have hH : ComputableInPolyTime EncHstU encodeFinHypergraph (fun p ↦ p.1.1) :=
    (pfstU (ea := EncHst)).comp pfstL
  have hst : ComputableInPolyTime EncHstU (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    (pfstU (ea := EncHst)).comp psndL
  have heq :=
    (psndU.prodMk ((pfstU (ea := EncHstU)).comp psndU)).comp computableInPolyTime_eq_unary
  exact ((hH.comp finHypergraph_numVertices_poly).build_bool_list
    (heq.and (poly_activeV (pfstU.comp hst) (pfstU.comp psndU)))).of_eq fun _ ↦ rfl

private lemma bfsStep_poly : ComputableInPolyTime EncHstL (id : List Bool → List Bool)
    (fun p ↦ bfsStep p.1.1 p.1.2 p.2) := by
  have hH : ComputableInPolyTime EncHstL encodeFinHypergraph (fun p ↦ p.1.1) :=
    (pfstL (ea := EncHst)).comp pfstL
  have hst : ComputableInPolyTime EncHstL (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
    (pfstL (ea := EncHst)).comp psndL
  have hex := ((pfstU (ea := EncHstL)).comp (hH.comp finHypergraph_numVertices_poly)).exists_lt
    ((poly_getD ((pfstU (ea := encodeProdList EncHstL unaryUnit)).comp (pfstU.comp psndL))
        psndU).and
      (poly_adjActive ((pfstU.comp pfstU).comp hH) ((pfstU.comp pfstU).comp hst) psndU
        (pfstU.comp psndU)))
  exact ((hH.comp finHypergraph_numVertices_poly).build_bool_list
    ((poly_getD ((pfstU (ea := EncHstL)).comp psndL) psndU).or
      ((poly_activeV (pfstU.comp hst) psndU).and hex))).of_eq fun _ ↦ rfl

/-- `bfsComp` is computable in polynomial time. -/
theorem bfsComp_poly :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph (id : List Bool → List Bool)) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ bfsComp p.1.1 p.1.2 p.2) := by
  have hbound : ComputableInPolyTime EncHstU unaryUnit (fun q ↦ q.1.1.numVertices) :=
    ((pfstU (ea := EncHst)).comp pfstL).comp finHypergraph_numVertices_poly
  have hHst : ComputableInPolyTime (encodeProdList (encodeProdList EncHstU unaryUnit)
      (id : List Bool → List Bool)) EncHst (fun p ↦ p.1.1.1) :=
    (pfstL (ea := encodeProdList EncHstU unaryUnit)).comp
      ((pfstU (ea := EncHstU)).comp (pfstU (ea := EncHst)))
  have hstep := (hHst.prodMk psndL).comp bfsStep_poly
  have hS : ∀ (q : (FinHypergraph × List Bool) × ℕ) (j : ℕ), j ≤ q.1.1.numVertices →
      (iterUnary (fun p ↦ bfsStep p.1.1.1.1 p.1.1.1.2 p.2) (fun q ↦ bfsInit q.1.1 q.1.2 q.2)
        q j).length ≤ Polynomial.X.eval (EncHstU q).length := fun q j _ ↦ by
    have hlen : (iterUnary (fun p ↦ bfsStep p.1.1.1.1 p.1.1.1.2 p.2)
        (fun q ↦ bfsInit q.1.1 q.1.2 q.2) q j).length = q.1.1.numVertices := by
      cases j <;> simp [iterUnary_zero, iterUnary_succ, bfsInit_def, bfsStep_def]
    rw [hlen, Polynomial.eval_X, length_encodeProdList, length_encodeProdList,
      encodeFinHypergraph_def, length_encodeProdList, length_encodeProdList, length_unaryUnit,
      length_unaryUnit]; dsimp only at *; omega
  exact (hbound.iterate_unary bfsInit_poly hstep Polynomial.X hS).of_eq fun _ ↦ rfl

end BFSPolyTime

section ComponentPolyTime

private abbrev EncHSC := EncHstL

private lemma hsc_H : ComputableInPolyTime EncHSC encodeFinHypergraph
    (fun p : (FinHypergraph × List Bool) × List Bool ↦ p.1.1) :=
  (pfstL (ea := EncHst)).comp pfstL
private lemma hsc_st : ComputableInPolyTime EncHSC (id : List Bool → List Bool)
    (fun p : (FinHypergraph × List Bool) × List Bool ↦ p.1.2) :=
  (pfstL (ea := EncHst)).comp psndL
private lemma hsc_comp : ComputableInPolyTime EncHSC (id : List Bool → List Bool)
    (fun p : (FinHypergraph × List Bool) × List Bool ↦ p.2) := psndL

private lemma edgeInComp_poly :
    ComputableInPolyTime (encodeProdList EncHSC unaryUnit) encodeBool
      (fun p ↦ edgeInComp p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hall := ((pfstU (ea := EncHSC)).comp (hsc_H.comp finHypergraph_numVertices_poly)).forall_lt
    ((poly_hasInc ((pfstU.comp pfstU).comp hsc_H) psndU (pfstU.comp psndU)).not.or
      (poly_getD ((pfstU.comp pfstU).comp hsc_comp) psndU))
  exact ((poly_activeE ((pfstU (ea := EncHSC)).comp hsc_H) ((pfstU (ea := EncHSC)).comp hsc_st)
    psndU).and hall).of_eq fun _ ↦ rfl

private lemma compOrder_poly :
    ComputableInPolyTime EncHst unaryUnit (fun p ↦ compOrder p.1 p.2) :=
  (((pfstL (ea := encodeFinHypergraph)).comp finHypergraph_numVertices_poly).count_lt
    (poly_getD ((pfstU (ea := EncHst)).comp psndL) psndU)).of_eq fun _ ↦ rfl

private lemma compSize_poly :
    ComputableInPolyTime EncHSC unaryUnit (fun p ↦ compSize p.1.1 p.1.2 p.2) :=
  ((hsc_H.comp finHypergraph_numEdges_poly).count_lt edgeInComp_poly).of_eq fun _ ↦ rfl

private lemma compIsUnif3_poly :
    ComputableInPolyTime EncHSC encodeBool (fun p ↦ compIsUnif3 p.1.1 p.1.2 p.2) :=
  ((hsc_H.comp finHypergraph_numEdges_poly).forall_lt
    (edgeInComp_poly.not.or
      (poly_eq_const (poly_edgeSize ((pfstU (ea := EncHSC)).comp hsc_H) psndU) 3))).of_eq
    fun _ ↦ rfl

private lemma compDegOneOrTwo_poly :
    ComputableInPolyTime EncHSC encodeBool (fun p ↦ compDegOneOrTwo p.1.1 p.1.2 p.2) := by
  have hdeg := poly_activeDeg ((pfstU (ea := EncHSC)).comp hsc_H)
    ((pfstU (ea := EncHSC)).comp hsc_st) psndU
  exact ((hsc_H.comp finHypergraph_numVertices_poly).forall_lt
    ((poly_getD ((pfstU (ea := EncHSC)).comp hsc_comp) psndU).not.or
      ((poly_eq_const hdeg 1).or (poly_eq_const hdeg 2)))).of_eq fun _ ↦ rfl

private lemma compDegTwo_poly :
    ComputableInPolyTime EncHSC encodeBool (fun p ↦ compDegTwo p.1.1 p.1.2 p.2) :=
  ((hsc_H.comp finHypergraph_numVertices_poly).forall_lt
    ((poly_getD ((pfstU (ea := EncHSC)).comp hsc_comp) psndU).not.or
      (poly_eq_const (poly_activeDeg ((pfstU (ea := EncHSC)).comp hsc_H)
        ((pfstU (ea := EncHSC)).comp hsc_st) psndU) 2))).of_eq fun _ ↦ rfl

private lemma compEachEdgeOneDeg1_poly :
    ComputableInPolyTime EncHSC encodeBool (fun p ↦ compEachEdgeOneDeg1 p.1.1 p.1.2 p.2) := by
  have hcnt := ((pfstU (ea := EncHSC)).comp (hsc_H.comp finHypergraph_numVertices_poly)).count_lt
    (poly_isLeafVert ((pfstU.comp pfstU).comp hsc_H) ((pfstU.comp pfstU).comp hsc_st)
      (pfstU.comp psndU) psndU)
  exact ((hsc_H.comp finHypergraph_numEdges_poly).forall_lt
    (edgeInComp_poly.not.or (poly_eq_const hcnt 1))).of_eq fun _ ↦ rfl

private lemma compIsGood_poly :
    ComputableInPolyTime EncHSC encodeBool (fun p ↦ compIsGood p.1.1 p.1.2 p.2) := by
  have hord := (hsc_H.prodMk hsc_comp).comp compOrder_poly
  exact ((((((poly_const_le 3 compSize_poly).and compIsUnif3_poly).and compDegOneOrTwo_poly |>.and
      compEachEdgeOneDeg1_poly).or
    (((poly_eq_const hord 6).and (poly_eq_const compSize_poly 4)).and compIsUnif3_poly |>.and
      compDegTwo_poly)).or
    ((poly_eq_const hord 2).and (poly_eq_const compSize_poly 1))).or
    ((poly_eq_const hord 1).and (poly_eq_const compSize_poly 0))).of_eq fun _ ↦ rfl

/-- `decRank3Avoider : FinHypergraph → Bool` is computable in polynomial time. -/
theorem decRank3Avoider_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool decRank3Avoider := by
  have hst : ComputableInPolyTime (encodeProdList encodeFinHypergraph unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ redFinal p.1) :=
    (pfstU (ea := encodeFinHypergraph)).comp redFinal_poly
  have hcomp := (((pfstU (ea := encodeFinHypergraph)).prodMk hst).prodMk psndU).comp bfsComp_poly
  have hgood :=
    (((pfstU (ea := encodeFinHypergraph)).prodMk hst).prodMk hcomp).comp compIsGood_poly
  exact (finHypergraph_hasZeroEdge_poly.not.and
    (finHypergraph_numVertices_poly.forall_lt ((poly_activeV hst psndU).not.or hgood))).of_eq
    fun _ ↦ rfl

end ComponentPolyTime

section BFSCorrectness

private lemma adjActive_eq_true_iff {H : FinHypergraph} {st : List Bool} (hval : ValidState H st)
    {w v : ℕ} (hw : w < H.numVertices) (hv : v < H.numVertices) :
    adjActive H st w v = true ↔ (stateToHypergraph H st).Adj w v := by
  rw [adjActive_def, List.any_eq_true]
  refine ⟨fun ⟨i, hi, h⟩ ↦ ?_, fun ⟨e, heR, hwe, hve⟩ ↦ ?_⟩
  · rw [List.mem_range] at hi; simp only [Bool.and_eq_true] at h
    exact ⟨H.edgeAt i, (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mpr ⟨i, hi, h.1.1, rfl⟩,
      FinHypergraph.mem_edgeAt_iff.mpr ⟨hw, h.1.2⟩, FinHypergraph.mem_edgeAt_iff.mpr ⟨hv, h.2⟩⟩
  · obtain ⟨i, hi, hact, rfl⟩ := (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mp heR
    exact ⟨i, List.mem_range.mpr hi, by simp only [Bool.and_eq_true]; exact
      ⟨⟨hact, (FinHypergraph.mem_edgeAt_iff.mp hwe).2⟩, (FinHypergraph.mem_edgeAt_iff.mp hve).2⟩⟩

private lemma bfsComp_eq_componentOf {H : FinHypergraph} {st : List Bool} (hval : ValidState H st)
    {u : ℕ} (hu : u < H.numVertices) (hu_act : activeV st u = true) :
    (bfsComp H st u).length = H.numVertices ∧
      ∀ v, v ∈ (stateToHypergraph H st).componentOf u ↔
        v < H.numVertices ∧ (bfsComp H st u).getD v false = true := by
  let R := stateToHypergraph H st
  let vis : ℕ → List Bool := fun k ↦ iterUnary (fun p ↦ bfsStep p.1.1.1.1 p.1.1.1.2 p.2)
    (fun q ↦ bfsInit q.1.1 q.1.2 q.2) ((H, st), u) k
  let S : ℕ → Finset ℕ := fun k ↦ (Finset.range H.numVertices).filter fun v ↦ (vis k).getD v false
  have hvis_len : ∀ k, (vis k).length = H.numVertices := fun k ↦ by
    cases k <;> simp [vis, iterUnary_zero, iterUnary_succ, bfsInit_def, bfsStep_def]
  have hS0 : ∀ v, v ∈ S 0 ↔ v = u := fun v ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, vis, iterUnary_zero, bfsInit_def]
    exact ⟨fun ⟨hv, hget⟩ ↦ by
        rw [getD_map_range H.numVertices _ _ hv, Bool.and_eq_true, decide_eq_true_eq] at hget
        exact hget.1,
      fun h ↦ by subst h; rw [getD_map_range H.numVertices _ _ hu]; exact ⟨hu, by simp [hu_act]⟩⟩
  have hS_succ : ∀ k v,
      v ∈ S (k + 1) ↔ v ∈ S k ∨ (v ∈ V(R) ∧ ∃ w ∈ S k, R.Adj w v) := by
    intro k v; simp only [S, Finset.mem_filter, Finset.mem_range, vis, iterUnary_succ]
    refine ⟨fun ⟨hv, hget⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [bfsStep_def, getD_map_range H.numVertices _ _ hv, Bool.or_eq_true,
        Bool.and_eq_true] at hget
      rcases hget with hprev | ⟨hactv, hex⟩
      · exact Or.inl ⟨hv, hprev⟩
      · rw [List.any_eq_true] at hex; obtain ⟨w, hw, hw_and⟩ := hex
        rw [List.mem_range] at hw; rw [Bool.and_eq_true] at hw_and
        exact Or.inr ⟨⟨hv, hactv⟩, w, ⟨hw, hw_and.1⟩,
          (adjActive_eq_true_iff hval hw hv).mp hw_and.2⟩
    · rcases h with ⟨hv, hprev⟩ | ⟨⟨hv, hactv⟩, w, ⟨hw, hwv⟩, hadj⟩
      · exact ⟨hv, by rw [bfsStep_def, getD_map_range H.numVertices _ _ hv, hprev, Bool.true_or]⟩
      · refine ⟨hv, ?_⟩
        rw [bfsStep_def, getD_map_range H.numVertices _ _ hv, Bool.or_eq_true]; right
        simp only [hactv, Bool.true_and, List.any_eq_true, List.mem_range, Bool.and_eq_true]
        exact ⟨w, hw, hwv, (adjActive_eq_true_iff hval hw hv).mpr hadj⟩
  have hS_sub : ∀ k, S k ⊆ S (k + 1) := fun k v hv ↦ (hS_succ k v).mpr (Or.inl hv)
  have hS_mono : ∀ {a b : ℕ}, a ≤ b → S a ⊆ S b := by
    intro a b hab; induction b with
    | zero => obtain rfl : a = 0 := (by omega); exact Subset.rfl
    | succ b ih =>
      exact (Nat.eq_or_lt_of_le hab).elim (fun h ↦ by subst h; exact Subset.rfl)
        (fun h ↦ (ih (by omega)).trans (hS_sub b))
  have huR : u ∈ V(R) := ⟨hu, hu_act⟩
  have hS_reach : ∀ k v, v ∈ S k → R.VertReachable u v := by
    intro k; induction k with
    | zero => intro v hv; rw [(hS0 v).mp hv]; exact Hypergraph.VertReachable.refl huR
    | succ k ih =>
      intro v hv; exact ((hS_succ k v).mp hv).elim (ih v)
        fun ⟨_, w, hw, hadj⟩ ↦ (ih w hw).trans (Hypergraph.VertReachable.of_adj hadj)
  have hex_fix : ∃ k < H.numVertices, S k = S (k + 1) := by
    by_contra hnone; push Not at hnone
    have hinc : ∀ k ≤ H.numVertices, (S 0).card + k ≤ (S k).card := fun k hk ↦ by
      induction k with | zero => simp | succ k ih =>
        have := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub k, hnone k (by omega)⟩)
        have := ih (by omega); omega
    have h0_pos : 1 ≤ (S 0).card := Finset.card_pos.mpr ⟨u, (hS0 u).mpr rfl⟩
    have hle_n : (S H.numVertices).card ≤ H.numVertices := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range H.numVertices))
    have := hinc H.numVertices le_rfl; omega
  obtain ⟨k, hk, hk_eq⟩ := hex_fix
  have hrel_S : ∀ v, Relation.ReflTransGen R.Adj u v → v ∈ S k := fun v hrel ↦ by
    induction hrel with
    | refl => exact hS_mono (Nat.zero_le k) ((hS0 u).mpr rfl)
    | @tail x y _ hxy ih =>
      have ⟨e, he, _, hy⟩ := hxy; rw [hk_eq]
      exact (hS_succ k y).mpr (Or.inr ⟨R.mem_vertexSet_of_mem_edgeSet he hy, x, ih, hxy⟩)
  refine ⟨by simpa [bfsComp_def] using hvis_len H.numVertices, fun v ↦ ?_⟩
  rw [Hypergraph.mem_componentOf_iff]
  change R.VertReachable u v ↔ v < H.numVertices ∧ (vis H.numVertices).getD v false = true
  exact ⟨fun ⟨_, _, hrel⟩ ↦ by
      simpa [S, Finset.mem_filter, Finset.mem_range] using hS_mono hk.le (hrel_S v hrel),
    fun ⟨hv, hget⟩ ↦ hS_reach H.numVertices v
      (by simpa [S, Finset.mem_filter, Finset.mem_range] using ⟨hv, hget⟩)⟩

end BFSCorrectness

section ComponentCorrectness

private lemma compIsGood_iff {H : FinHypergraph} {st : List Bool} (hval : ValidState H st)
    (hlinR : (stateToHypergraph H st).IsLinear) {u : ℕ} (hu : u < H.numVertices)
    (hu_act : activeV st u = true) :
    compIsGood H st (bfsComp H st u) = true ↔
      IsHypergraphCycle ((stateToHypergraph H st).induce
        ((stateToHypergraph H st).componentOf u)) ∨
        IsPrism ((stateToHypergraph H st).induce ((stateToHypergraph H st).componentOf u)) ∨
        IsIsolatedTwoEdge ((stateToHypergraph H st).induce
          ((stateToHypergraph H st).componentOf u)) ∨
        IsIsolatedVertex ((stateToHypergraph H st).induce
          ((stateToHypergraph H st).componentOf u)) := by
  let R := stateToHypergraph H st; let C := R.componentOf u; let K := R.induce C
  let comp := bfsComp H st u
  have hC : C ∈ R.components := R.componentOf_mem_components ⟨hu, hu_act⟩
  have hVK : V(K).Finite := (induce_vertexSet_of_mem_components hC).symm ▸
    (stateToHypergraph_finite_vertexSet H st).subset (R.subset_vertexSet_of_mem_components hC)
  have hcK : K.IsConnected := isConnected_induce_of_mem_components hC
  have hlinK : K.IsLinear := isLinear_induce hlinR C
  obtain ⟨_, hcomp_iff⟩ := bfsComp_eq_componentOf hval hu hu_act
  have hVC_eq : V(K) = C := induce_vertexSet_of_mem_components hC
  have hvK_iff : ∀ v, v ∈ V(K) ↔ v < H.numVertices ∧ comp.getD v false = true :=
    fun v ↦ hVC_eq ▸ hcomp_iff v
  have hdegK : ∀ v ∈ V(K), K.degree v = activeDeg H st v := fun v hv ↦
    (degree_induce_of_mem_components hC (hVC_eq ▸ hv)).trans
      (stateToHypergraph_degree_eq hval (hvK_iff v |>.mp hv).1)
  have hedgeInComp_iff : ∀ i < H.numEdges,
      edgeInComp H st comp i = true ↔ activeE H st i = true ∧ H.edgeAt i ∈ E(K) := by
    intro i hi; rw [edgeInComp_def, Bool.and_eq_true, List.all_eq_true]
    refine and_congr_right fun hact ↦ ?_
    rw [Hypergraph.mem_induce_edgeSet_iff,
      and_iff_right ((mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mpr ⟨i, hi, hact, rfl⟩)]
    refine ⟨fun hall v hv ↦ ?_, fun hsub v hv ↦ ?_⟩
    · obtain ⟨hvn, hinc⟩ := FinHypergraph.mem_edgeAt_iff.mp hv
      have h := hall v (List.mem_range.mpr hvn)
      simp only [Bool.or_eq_true, Bool.not_eq_true', hinc, Bool.true_eq_false, false_or] at h
      exact (hcomp_iff v).mpr ⟨hvn, h⟩
    · rw [List.mem_range] at hv; by_cases hinc : H.hasInc v i = true
      · rw [Bool.or_eq_true, Bool.not_eq_true', hinc]
        exact Or.inr ((hcomp_iff v).mp (hsub (FinHypergraph.mem_edgeAt_iff.mpr ⟨hv, hinc⟩))).2
      · simp [hinc]
  have hEK_eq : E(K) = H.edgeAt '' {i : ℕ | i < H.numEdges ∧ edgeInComp H st comp i = true} := by
    ext e; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun heK ↦ ?_, by rintro ⟨i, ⟨hi, hec⟩, rfl⟩; exact ((hedgeInComp_iff i hi).mp hec).2⟩
    obtain ⟨i, hi, hact, rfl⟩ := (mem_stateToHypergraph_edgeSet_iff hval.edge_sub).mp
      (Hypergraph.mem_induce_edgeSet_iff.mp heK).1
    exact ⟨i, ⟨hi, (hedgeInComp_iff i hi).mpr ⟨hact, heK⟩⟩, rfl⟩
  have hord : compOrder H comp = K.order := by
    rw [compOrder_def, Hypergraph.order_def, ← ncard_filter_range_eq_length]
    congr 1; ext v; exact (hvK_iff v).symm
  have hsize : compSize H st comp = K.size := by
    have hinj : Set.InjOn H.edgeAt {i : ℕ | i < H.numEdges ∧ edgeInComp H st comp i = true} :=
      fun i hi j hj ↦ hval.edges_inj i hi.1 j hj.1 ((hedgeInComp_iff i hi.1).mp hi.2).1
        ((hedgeInComp_iff j hj.1).mp hj.2).1
    rw [compSize_def, Hypergraph.size_def, hEK_eq, hinj.ncard_image,
      ← ncard_filter_range_eq_length]
  have hedge_all : ∀ P : ℕ → Bool,
      ((List.range H.numEdges).all fun i ↦ !(edgeInComp H st comp i) || P i) = true ↔
        ∀ i < H.numEdges, edgeInComp H st comp i = true → P i = true := fun P ↦ by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ← imp_iff_not_or]
  have hunif : compIsUnif3 H st comp = true ↔ K.IsUniform 3 := by
    rw [compIsUnif3_def, hedge_all, Hypergraph.isUniform_def]
    refine ⟨fun h e heK ↦ ?_, fun h i hi hec ↦ ?_⟩
    · obtain ⟨i, ⟨hi, hec⟩, rfl⟩ := hEK_eq ▸ heK
      exact ⟨(Set.finite_lt_nat H.numVertices).subset
        fun _ hw ↦ (FinHypergraph.mem_edgeAt_iff.mp hw).1,
        (FinHypergraph.edgeSize_eq_ncard H i).symm.trans (by simpa using h i hi hec)⟩
    · simpa using (FinHypergraph.edgeSize_eq_ncard H i).trans
        (h (H.edgeAt i) ((hedgeInComp_iff i hi).mp hec).2).2
  have hdeg_all : ∀ P : ℕ → Bool,
      ((List.range H.numVertices).all fun v ↦ !(comp.getD v false) || P (activeDeg H st v)) =
        true ↔ ∀ v ∈ V(K), P (K.degree v) = true := fun P ↦ by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ← imp_iff_not_or, hvK_iff, and_imp]
    exact forall_congr' fun v ↦ forall_congr' fun hv ↦ forall_congr' fun hvc ↦ by
      rw [hdegK v ((hvK_iff v).mpr ⟨hv, hvc⟩)]
  have hdeg12 : compDegOneOrTwo H st comp = true ↔
      ∀ v ∈ V(K), K.degree v = 1 ∨ K.degree v = 2 := by
    rw [compDegOneOrTwo_def, hdeg_all fun d ↦ decide (d = 1) || decide (d = 2)]
    simp [Bool.or_eq_true, decide_eq_true_eq]
  have hdeg2 : compDegTwo H st comp = true ↔ ∀ v ∈ V(K), K.degree v = 2 := by
    rw [compDegTwo_def, hdeg_all fun d ↦ decide (d = 2)]; simp [decide_eq_true_eq]
  have huniq1 : compEachEdgeOneDeg1 H st comp = true ↔
      ∀ e ∈ E(K), {v ∈ e | K.degree v = 1}.ncard = 1 := by
    have hcard_eq : ∀ i < H.numEdges, edgeInComp H st comp i = true →
        {v ∈ H.edgeAt i | K.degree v = 1}.ncard =
          ((List.range H.numVertices).filter fun v ↦ isLeafVert H st i v).length := by
      intro i hi hec; have heK : H.edgeAt i ∈ E(K) := ((hedgeInComp_iff i hi).mp hec).2
      have hmem : ∀ {v}, v ∈ H.edgeAt i → v ∈ V(K) :=
        fun hv ↦ K.mem_vertexSet_of_mem_edgeSet heK hv
      rw [← ncard_filter_range_eq_length]; congr 1; ext v
      simp only [Set.mem_ofPred_eq, FinHypergraph.mem_edgeAt_iff, isLeafVert_def,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨hve, hd⟩ ↦ ⟨hve.1, hve.2,
          (hdegK v (hmem (FinHypergraph.mem_edgeAt_iff.mpr hve))).symm.trans hd⟩,
        fun ⟨hvn, hinc, hd⟩ ↦ ⟨⟨hvn, hinc⟩,
          (hdegK v (hmem (FinHypergraph.mem_edgeAt_iff.mpr ⟨hvn, hinc⟩))).trans hd⟩⟩
    rw [compEachEdgeOneDeg1_def, hedge_all]
    refine ⟨fun h e heK ↦ ?_, fun h i hi hec ↦ ?_⟩
    · obtain ⟨i, ⟨hi, hec⟩, rfl⟩ := hEK_eq ▸ heK
      exact (hcard_eq i hi hec).trans (by simpa using h i hi hec)
    · simpa using (hcard_eq i hi hec).symm.trans
        (h (H.edgeAt i) ((hedgeInComp_iff i hi).mp hec).2)
  have hcyc : compIsCycle H st comp = true ↔ IsHypergraphCycle K := by
    rw [compIsCycle_def, isHypergraphCycle_iff_deg hVK hcK hlinK]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hsize, hunif, hdeg12, huniq1, and_assoc]
  have hpri : compIsPrism H st comp = true ↔ IsPrism K := by
    rw [compIsPrism_def, isPrism_iff_deg hVK hlinK]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hord, hsize, hunif, hdeg2, and_assoc]
  have hi2 : compIsIsoTwoEdge H st comp = true ↔ IsIsolatedTwoEdge K := by
    rw [compIsIsoTwoEdge_def, isIsolatedTwoEdge_iff_of_isConnected hcK]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hord, hsize]
  have hi1 : compIsIsoVertex H st comp = true ↔ IsIsolatedVertex K := by
    rw [compIsIsoVertex_def, isIsolatedVertex_iff_order_eq_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hord, hsize]
  change compIsGood H st comp = true ↔
    IsHypergraphCycle K ∨ IsPrism K ∨ IsIsolatedTwoEdge K ∨ IsIsolatedVertex K
  rw [compIsGood_def]; simp only [Bool.or_eq_true, hcyc, hpri, hi2, hi1, or_assoc]

end ComponentCorrectness

section MainTheorems

/-- Correctness of `decRank3Avoider` on every linear `FinHypergraph` of rank at most `3`. -/
theorem decRank3Avoider_eq_true_iff {H : FinHypergraph} (hlin : H.toHypergraph.IsLinear)
    (hb : H.toHypergraph.IsBounded 3) :
    decRank3Avoider H = true ↔ outcome H.toHypergraph = .avoider := by
  have hVH : V(H.toHypergraph).Finite := finite_vertexSet_toHypergraph H
  obtain ⟨hval, hrel, hredR⟩ := redFinal_invariant H
  obtain ⟨hVR, houtR, hbR', hlinR', h0R⟩ := reflTransGen_reduceStep_invariants hVH hrel
  have hlinR := hlinR' hlin; let st := redFinal H; let R := stateToHypergraph H st
  rw [decRank3Avoider_def, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
    FinHypergraph.hasZeroEdge_eq_true_iff, List.all_eq_true]
  by_cases h0 : ∅ ∈ E(H.toHypergraph)
  · exact ⟨fun ⟨hn0, _⟩ ↦ False.elim (hn0 h0), fun h ↦ by
      rw [outcome_eq_enforcer_of_empty_mem hVH h0] at h; cases h⟩
  · rw [← houtR, theo_3unif_A_outcome hVR hredR hlinR (hbR' hb)]
    simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨fun ⟨_, hall⟩ ↦ ⟨h0R h0, fun C hC ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ⟨h0, fun u hu ↦ ?_⟩⟩
    · obtain ⟨u, huR, rfl⟩ := R.mem_components_iff.mp hC
      have hu : u < H.numVertices ∧ activeV st u = true := huR
      exact (hall u hu.1).elim (fun h ↦ False.elim (h hu.2))
        ((compIsGood_iff hval hlinR hu.1 hu.2).mp)
    · by_cases hu_act : activeV st u = true
      · exact Or.inr ((compIsGood_iff hval hlinR hu hu_act).mpr
          (hall (R.componentOf u) (R.componentOf_mem_components ⟨hu, hu_act⟩)))
      · exact Or.inl hu_act

/-- Corollary `\ref{coro:3unif_A}` (subtype decision language in `InP`): deciding whether a linear
hypergraph of rank at most `3` has outcome `.avoider` belongs to `InP`. -/
theorem coro_3unif_A_inP_subtype :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {H : {H : FinHypergraph // H.toHypergraph.IsLinear ∧ H.toHypergraph.IsBounded 3} |
        outcome H.1.toHypergraph = .avoider} := by
  refine inP_iff.mpr ⟨fun H ↦ decRank3Avoider H.1,
    fun H ↦ (decRank3Avoider_eq_true_iff H.2.1 H.2.2).symm,
    ComputableInPolyTime.comp ?_ decRank3Avoider_poly⟩
  exact (computableInPolyTime_id (id : List (Unit ⊕ (Unit ⊕ Bool)) → _)).reencode fun _ ↦ rfl

/-- Corollary `\ref{coro:3unif_A}` (full decision language in `InP`): the set of linear
`FinHypergraph`s of rank at most `3` with outcome `.avoider` belongs to `InP`. -/
theorem coro_3unif_A_inP :
    InP encodeFinHypergraph
      {H : FinHypergraph | H.toHypergraph.IsLinear ∧ H.toHypergraph.IsBounded 3 ∧
        outcome H.toHypergraph = .avoider} :=
  inP_iff.mpr ⟨fun H ↦ H.isLinearBool && H.isBoundedBool 3 && decRank3Avoider H, fun H ↦ by
      simp only [Set.mem_ofPred_eq, Bool.and_eq_true, FinHypergraph.isLinearBool_eq_true_iff,
        FinHypergraph.isBoundedBool_eq_true_iff, and_assoc]
      exact ⟨fun ⟨hlin, hb, ho⟩ ↦ ⟨hlin, hb, (decRank3Avoider_eq_true_iff hlin hb).mpr ho⟩,
        fun ⟨hlin, hb, hd⟩ ↦ ⟨hlin, hb, (decRank3Avoider_eq_true_iff hlin hb).mp hd⟩⟩,
    (finHypergraph_isLinear_poly.and (finHypergraph_isBounded_poly 3)).and decRank3Avoider_poly⟩

/-- Non-vacuity witnesses for `coro_3unif_A_inP`: both an `.avoider` instance (a single `3`-edge)
and a non-`.avoider` instance (a single `1`-edge) satisfy `IsLinear ∧ IsBounded 3`. -/
theorem exists_finHypergraph_rank3_avoider_witnesses :
    (∃ H : FinHypergraph, H.toHypergraph.IsLinear ∧ H.toHypergraph.IsBounded 3 ∧
      outcome H.toHypergraph = .avoider) ∧
    (∃ H : FinHypergraph, H.toHypergraph.IsLinear ∧ H.toHypergraph.IsBounded 3 ∧
      outcome H.toHypergraph ≠ .avoider) := by
  let hA : FinHypergraph := ⟨3, 1, [true, true, true], rfl⟩
  let hE : FinHypergraph := ⟨1, 1, [true], rfl⟩
  have hlin1 : ∀ H : FinHypergraph, H.numEdges = 1 → H.toHypergraph.IsLinear := by
    intro H hm; rw [Hypergraph.isLinear_def]; rintro _ he₁ _ he₂ hne
    obtain ⟨i, hi, rfl⟩ := FinHypergraph.mem_toHypergraph_edgeSet_iff.mp he₁
    obtain ⟨j, hj, rfl⟩ := FinHypergraph.mem_toHypergraph_edgeSet_iff.mp he₂
    exact absurd (congrArg H.edgeAt (by omega : i = j)) hne
  have hb_le : ∀ H : FinHypergraph, H.numVertices ≤ 3 → H.toHypergraph.IsBounded 3 := by
    intro H hn; rw [Hypergraph.isBounded_iff]; rintro _ he
    obtain ⟨i, _, rfl⟩ := FinHypergraph.mem_toHypergraph_edgeSet_iff.mp he
    have hsub : H.edgeAt i ⊆ (Finset.range H.numVertices : Set ℕ) :=
      fun _ hv ↦ by simpa using (FinHypergraph.mem_edgeAt_iff.mp hv).1
    exact ⟨(Finset.finite_toSet _).subset hsub,
      ((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        (by simp only [Set.ncard_coe_finset, Finset.card_range])).trans hn⟩
  have hA_edge : hA.edgeAt 0 = ({0, 1, 2} : Set ℕ) := by
    ext v; simp only [FinHypergraph.mem_edgeAt_iff, FinHypergraph.hasInc_def,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, _⟩ ↦ by dsimp only [hA] at hv; omega,
      fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by rfl⟩⟩
  have hA_edges : E(hA.toHypergraph) = {({0, 1, 2} : Set ℕ)} := by
    ext e; simp only [FinHypergraph.mem_toHypergraph_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi, he⟩ ↦ ?_, fun he ↦ ⟨0, by decide, hA_edge.trans he.symm⟩⟩
    dsimp only [hA] at hi; obtain rfl : i = 0 := (by omega); exact he.symm.trans hA_edge
  have hA_deg : ∀ v ∈ ({0, 1, 2} : Set ℕ), hA.toHypergraph.degree v = 1 := fun v hv ↦ by
    have hinc : hA.toHypergraph.incEdges v = {({0, 1, 2} : Set ℕ)} := by
      ext e; simp only [Hypergraph.mem_incEdges_iff, hA_edges, Set.mem_singleton_iff]
      exact ⟨And.left, fun h ↦ ⟨h, h ▸ hv⟩⟩
    rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]
  have hsets := reduceStep_vertexSet_and_edgeSet (hA_edges ▸ Set.mem_singleton _)
    (by simp : (0 : ℕ) ∈ ({0, 1, 2} : Set ℕ)) (by simp : (1 : ℕ) ∈ ({0, 1, 2} : Set ℕ))
    (by decide) (hA_deg 0 (by simp)) (hA_deg 1 (by simp))
  have htriv : Hypergraph.trivialOn ({2} : Set ℕ) =
      deleteVertex (contractVertex hA.toHypergraph 0) 1 := by
    ext x
    · rw [hsets.1, FinHypergraph.toHypergraph_vertexSet]; simp only [Set.mem_sdiff,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by subst h; exact ⟨by decide, by simp⟩,
        fun ⟨hx, _⟩ ↦ by dsimp only [hA] at hx; simpa using (by omega : x = 2)⟩
    · rw [hsets.2, hA_edges, Set.sdiff_self]; rfl
  have hoA : outcome hA.toHypergraph = .avoider := by
    have hncard : ({0, 1, 2} : Set ℕ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp) ((Set.finite_singleton 2).insert 1),
        Set.ncard_pair (by decide)]
    have hstep : ReduceStep hA.toHypergraph (Hypergraph.trivialOn ({2} : Set ℕ)) :=
      (reduceStep_def _ _).mpr ⟨{0, 1, 2}, 0, 1,
        (isLeafEdge_def _ _).mpr ⟨hA_edges ▸ Set.mem_singleton _, fun v hv _ _ ↦ by
          have := hA_deg v hv.1; have := hv.2; omega⟩,
        ((Set.finite_singleton 2).insert 1).insert 0, hncard, by simp, by simp, by decide,
        hA_deg 0 (by simp), hA_deg 1 (by simp), htriv⟩
    rw [← reduceStep_outcome_eq (finite_vertexSet_toHypergraph hA) hstep]
    exact outcome_trivialOn (Set.finite_singleton 2)
  have hE_edge : hE.edgeAt 0 = ({0} : Set ℕ) := by
    ext v; simp only [FinHypergraph.mem_edgeAt_iff, FinHypergraph.hasInc_def,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hv, _⟩ ↦ by dsimp only [hE] at hv; omega,
      fun h ↦ by subst h; exact ⟨by decide, rfl⟩⟩
  exact ⟨⟨hA, hlin1 hA rfl, hb_le hA (by decide), hoA⟩,
    ⟨hE, hlin1 hE rfl, hb_le hE (by decide), fun ho ↦ prop_one_edge_not_avoiderWinsLast
      (FinHypergraph.mem_toHypergraph_edgeSet_iff.mpr ⟨0, by decide, hE_edge⟩)
      (outcome_eq_avoider_iff.mp ho)⟩⟩

end MainTheorems

end Papers.arxiv_2503_21672
