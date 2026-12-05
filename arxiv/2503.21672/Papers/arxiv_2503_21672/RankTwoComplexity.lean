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

public import Papers.arxiv_2503_21672.RankTwo
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Polynomial-Time Outcome Computation on Hypergraphs of Rank 2

Concrete finite hypergraph representation `FinHypergraph : Type`, unary/Boolean list encodings
`encodeFinHypergraph` and `encodeOutcome`, polynomial-time primitives (degree/size, bounded rank,
linearity, $0$-edges, $1$-edges, $2$-edge adjacency, and fixed forbidden-subgraph tests), and the
polynomial-time outcome theorem for rank-2 hypergraphs (`Corollary \ref{coro:graphs}`) of
`arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.FinHypergraph`, `.hasInc`, `.edgeAt`, `.toHypergraph`,
  `Papers.arxiv_2503_21672.finite_vertexSet_toHypergraph`
- `Papers.arxiv_2503_21672.encodeFinHypergraph`, `Papers.arxiv_2503_21672.encodeOutcome`
- `Papers.arxiv_2503_21672.finHypergraph_numVertices_poly`, `finHypergraph_numEdges_poly`,
  `finHypergraph_incidence_poly`, `finHypergraph_hasInc_poly`, `finHypergraph_edgeSize_poly`,
  `finHypergraph_isBounded_poly`, `finHypergraph_isLinear_poly`, `finHypergraph_hasZeroEdge_poly`,
  `finHypergraph_hasOneEdgeAt_poly`, `finHypergraph_hasTwoOneEdges_poly`,
  `finHypergraph_adj2_poly`
- `Papers.arxiv_2503_21672.FinHypergraph.hasP3`, `.hasP3Del`, `.has2P3`, `.hasC4`,
  `.has3Sunlet`, `.distinct6`
- `Papers.arxiv_2503_21672.decRank2Outcome`, `coro_graphs_computableInPolyTime`,
  `coro_graphs_inP_avoider`, `coro_graphs_inP_secondLast`, `coro_graphs_inP_enforcer`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, Section `\ref{sec:rank2}`,
  lines 525–527 and 594): Corollary `\ref{coro:graphs}`.

## Formalization Notes

None.
-/

public section

open Set Computability
open scoped Hypergraph SimpleGraph

namespace Papers.arxiv_2503_21672

section FinHypergraphRepresentation

/-- Concrete finite hypergraph representation on `ℕ`: vertices `{0, ..., numVertices - 1}`,
hyperedges `{0, ..., numEdges - 1}`, and a row-major incidence matrix `incidence : List Bool` of
length `numVertices * numEdges`. -/
@[ext]
structure FinHypergraph : Type where
  /-- Number of vertices `0, ..., numVertices - 1`. -/
  numVertices : ℕ
  /-- Number of hyperedge rows `0, ..., numEdges - 1`. -/
  numEdges : ℕ
  /-- Row-major incidence matrix of length `numVertices * numEdges`. -/
  incidence : List Bool
  /-- Length invariant of the flattened incidence matrix. -/
  incidence_length : incidence.length = numVertices * numEdges

namespace FinHypergraph

/-- Incidence lookup `H.hasInc v i` between vertex `v` and edge `i` in `H`. -/
def hasInc (H : FinHypergraph) (v i : ℕ) : Bool :=
  H.incidence.getD (i * H.numVertices + v) false
/-- Definitional unfolding of `FinHypergraph.hasInc`. -/
lemma hasInc_def (H : FinHypergraph) (v i : ℕ) :
    H.hasInc v i = H.incidence.getD (i * H.numVertices + v) false := by rfl

/-- The `i`-th hyperedge of `H` as a subset of `{v : ℕ | v < H.numVertices}`. -/
def edgeAt (H : FinHypergraph) (i : ℕ) : Set ℕ :=
  {v : ℕ | v < H.numVertices ∧ H.hasInc v i = true}
/-- Definitional unfolding of `FinHypergraph.edgeAt`. -/
lemma edgeAt_def (H : FinHypergraph) (i : ℕ) :
    H.edgeAt i = {v : ℕ | v < H.numVertices ∧ H.hasInc v i = true} := by rfl

/-- Membership characterization for `FinHypergraph.edgeAt`. -/
@[simp, grind =]
theorem mem_edgeAt_iff {H : FinHypergraph} {i v : ℕ} :
    v ∈ H.edgeAt i ↔ v < H.numVertices ∧ H.hasInc v i = true := by exact Iff.rfl

/-- Mathlib `Hypergraph ℕ` realized by a concrete `FinHypergraph`. -/
def toHypergraph (H : FinHypergraph) : Hypergraph ℕ where
  vertexSet := {v : ℕ | v < H.numVertices}
  edgeSet := H.edgeAt '' {i : ℕ | i < H.numEdges}
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨_, _, rfl⟩ v hv; exact hv.1
/-- Definitional unfolding of `FinHypergraph.toHypergraph`. -/
lemma toHypergraph_def (H : FinHypergraph) :
    H.toHypergraph =
      { vertexSet := {v : ℕ | v < H.numVertices}
        edgeSet := H.edgeAt '' {i : ℕ | i < H.numEdges}
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, h⟩ _ hv ↦ by
          subst h; exact hv.1 } := by rfl

/-- The vertex set of `H.toHypergraph` is `{v : ℕ | v < H.numVertices}`. -/
@[simp]
theorem toHypergraph_vertexSet (H : FinHypergraph) :
    V(H.toHypergraph) = {v : ℕ | v < H.numVertices} := by rfl

/-- Hyperedge membership characterization for `H.toHypergraph`. -/
@[simp, grind =]
theorem mem_toHypergraph_edgeSet_iff {H : FinHypergraph} {e : Set ℕ} :
    e ∈ E(H.toHypergraph) ↔ ∃ i < H.numEdges, H.edgeAt i = e := by exact Iff.rfl

end FinHypergraph

/-- Every `H : FinHypergraph` yields a hypergraph with finite vertex set. -/
theorem finite_vertexSet_toHypergraph (H : FinHypergraph) : V(H.toHypergraph).Finite :=
  Set.finite_lt_nat H.numVertices

/-- Canonical finite-alphabet list encoding of `FinHypergraph`. -/
def encodeFinHypergraph (H : FinHypergraph) : List (Unit ⊕ (Unit ⊕ Bool)) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit id)
    (H.numVertices, (H.numEdges, H.incidence))
/-- Definitional unfolding of `encodeFinHypergraph`. -/
lemma encodeFinHypergraph_def (H : FinHypergraph) :
    encodeFinHypergraph H =
      encodeProdList unaryUnit (encodeProdList unaryUnit id)
        (H.numVertices, (H.numEdges, H.incidence)) := by rfl

private lemma filterMap_replicate_eq {α β : Type*} (p : α → Option β) (n : ℕ) (a : α) :
    (List.replicate n a).filterMap p =
      match p a with | none => [] | some b => List.replicate n b := by
  induction n with
  | zero => cases p a <;> rfl
  | succ n ih => rw [List.replicate_succ]; cases h : p a <;> simp_all [List.replicate_succ]

/-- `encodeFinHypergraph` is injective on `FinHypergraph`. -/
theorem encodeFinHypergraph_injective : Function.Injective encodeFinHypergraph := by
  intro H₁ H₂ hEq
  let pV : Unit ⊕ (Unit ⊕ Bool) → Option Unit := fun | .inl () => some () | .inr _ => none
  let pE : Unit ⊕ (Unit ⊕ Bool) → Option Unit := fun | .inr (.inl ()) => some () | _ => none
  let pI : Unit ⊕ (Unit ⊕ Bool) → Option Bool := fun | .inr (.inr b) => some b | _ => none
  have hfilt {β : Type} (p : Unit ⊕ (Unit ⊕ Bool) → Option β) (H : FinHypergraph) :
      (encodeFinHypergraph H).filterMap p =
        (match p (.inl ()) with | none => [] | some b => List.replicate H.numVertices b) ++
        (match p (.inr (.inl ())) with | none => [] | some b => List.replicate H.numEdges b) ++
        H.incidence.filterMap (fun x ↦ p (.inr (.inr x))) := by
    simp only [encodeFinHypergraph_def, encodeProdList_apply, id_eq, unaryUnit_def,
      List.map_append, List.map_map, List.map_replicate, Function.comp_apply,
      List.filterMap_append, List.filterMap_map, filterMap_replicate_eq, List.append_assoc]; rfl
  exact FinHypergraph.ext
    (by simpa [hfilt, pV, unaryUnit_def, length_unaryUnit] using
      congrArg (List.length ∘ List.filterMap pV) hEq)
    (by simpa [hfilt, pE, unaryUnit_def, length_unaryUnit] using
      congrArg (List.length ∘ List.filterMap pE) hEq)
    (by simpa [hfilt, pI] using congrArg (List.filterMap pI) hEq)

/-- Two-bit Boolean encoding of `Outcome`. -/
def encodeOutcome : Outcome → List Bool
  | .avoider => [false, false]
  | .secondLast => [true, false]
  | .enforcer => [true, true]
/-- Definitional unfolding of `encodeOutcome`. -/
lemma encodeOutcome_def (o : Outcome) :
    encodeOutcome o = match o with
      | .avoider => [false, false] | .secondLast => [true, false] | .enforcer => [true, true] :=
  by cases o <;> rfl

@[simp, grind =] lemma encodeOutcome_avoider : encodeOutcome .avoider = [false, false] := by rfl
@[simp, grind =]
lemma encodeOutcome_secondLast : encodeOutcome .secondLast = [true, false] := by rfl
@[simp, grind =] lemma encodeOutcome_enforcer : encodeOutcome .enforcer = [true, true] := by rfl

/-- `encodeOutcome` is injective on `Outcome`. -/
theorem encodeOutcome_injective : Function.Injective encodeOutcome := by
  rintro ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ h <;> simp_all

end FinHypergraphRepresentation

section PolyTimePrimitives

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pfstU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst := pfst
private lemma psndU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit Prod.snd := psnd
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private def unpackFinHypergraph (H : FinHypergraph) : ℕ × (ℕ × List Bool) :=
  (H.numVertices, (H.numEdges, H.incidence))
private lemma unpackFinHypergraph_poly :
    ComputableInPolyTime encodeFinHypergraph
      (encodeProdList unaryUnit (encodeProdList unaryUnit (id : List Bool → List Bool)))
      unpackFinHypergraph :=
  (computableInPolyTime_id (id : List (Unit ⊕ (Unit ⊕ Bool)) → _)).reencode fun H ↦ by
    rw [encodeFinHypergraph_def]; rfl

/-- Extracting `numVertices` from a `FinHypergraph` is computable in polynomial time. -/
theorem finHypergraph_numVertices_poly :
    ComputableInPolyTime encodeFinHypergraph unaryUnit FinHypergraph.numVertices :=
  unpackFinHypergraph_poly.comp pfst

/-- Extracting `numEdges` from a `FinHypergraph` is computable in polynomial time. -/
theorem finHypergraph_numEdges_poly :
    ComputableInPolyTime encodeFinHypergraph unaryUnit FinHypergraph.numEdges :=
  unpackFinHypergraph_poly.comp (psnd.comp pfst)

/-- Extracting the incidence list from a `FinHypergraph` is computable in polynomial time. -/
theorem finHypergraph_incidence_poly :
    ComputableInPolyTime encodeFinHypergraph (id : List Bool → List Bool)
      FinHypergraph.incidence :=
  unpackFinHypergraph_poly.comp (psnd.comp psnd)

private lemma poly_hasInc {α αΓ : Type} {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fv fi : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hv : ComputableInPolyTime ea unaryUnit fv) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fH x).hasInc (fv x) (fi x)) := by
  have hidx := (((hi.prodMk (hH.comp finHypergraph_numVertices_poly)).comp
    computableInPolyTime_mul_unary).prodMk hv).comp computableInPolyTime_add_unary
  exact (((hH.comp finHypergraph_incidence_poly).prodMk hidx).comp
    computableInPolyTime_list_getD).of_eq fun x ↦ by rw [FinHypergraph.hasInc_def]; rfl

/-- Incidence lookup `(H, (v, i)) ↦ H.hasInc v i` is computable in polynomial time. -/
theorem finHypergraph_hasInc_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ p.1.hasInc p.2.1 p.2.2) :=
  poly_hasInc pfst (psnd.comp pfstU) (psnd.comp psndU)

private lemma poly_lt_unary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma poly_le_unary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma poly_eq_unary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma poly_ne_unary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(decide (f x = g x))) :=
  (poly_eq_unary hf hg).not

private lemma ncard_filter_range_eq_length (n : ℕ) (p : ℕ → Bool) :
    ({v : ℕ | v < n ∧ p v = true} : Set ℕ).ncard = ((List.range n).filter p).length := by
  have hnd : ((List.range n).filter p).Nodup := List.nodup_range.filter p
  have hset : ({v : ℕ | v < n ∧ p v = true} : Set ℕ) =
      (((List.range n).filter p).toFinset : Set ℕ) := by
    ext v; simp [List.mem_toFinset, List.mem_range]
  rw [hset, Set.ncard_coe_finset, List.card_toFinset, hnd.dedup]

namespace FinHypergraph

/-- Size (number of vertices) of the `i`-th edge of `H`. -/
def edgeSize (H : FinHypergraph) (i : ℕ) : ℕ :=
  ((List.range H.numVertices).filter (fun v ↦ H.hasInc v i)).length
/-- Definitional unfolding of `FinHypergraph.edgeSize`. -/
lemma edgeSize_def (H : FinHypergraph) (i : ℕ) :
    H.edgeSize i = ((List.range H.numVertices).filter (fun v ↦ H.hasInc v i)).length := by rfl

/-- `H.edgeSize i` equals `(H.edgeAt i).ncard`. -/
theorem edgeSize_eq_ncard (H : FinHypergraph) (i : ℕ) : H.edgeSize i = (H.edgeAt i).ncard := by
  rw [edgeSize_def, edgeAt_def, ncard_filter_range_eq_length]

/-- Boolean decision function testing whether every hyperedge of `H` has size at most `k`. -/
def isBoundedBool (k : ℕ) (H : FinHypergraph) : Bool :=
  (List.range H.numEdges).all (fun i ↦ decide (H.edgeSize i ≤ k))
/-- Definitional unfolding of `FinHypergraph.isBoundedBool`. -/
lemma isBoundedBool_def (k : ℕ) (H : FinHypergraph) :
    H.isBoundedBool k = (List.range H.numEdges).all (fun i ↦ decide (H.edgeSize i ≤ k)) := by
  rfl

/-- `H.isBoundedBool k = true` iff `H.toHypergraph.IsBounded k`. -/
theorem isBoundedBool_eq_true_iff (k : ℕ) (H : FinHypergraph) :
    H.isBoundedBool k = true ↔ H.toHypergraph.IsBounded k := by
  rw [isBoundedBool_def, List.all_eq_true, Hypergraph.isBounded_iff]
  simp only [List.mem_range, decide_eq_true_eq, FinHypergraph.edgeSize_eq_ncard,
    FinHypergraph.mem_toHypergraph_edgeSet_iff]
  refine ⟨fun h e ⟨i, hi, heq⟩ ↦ heq ▸ ⟨(Set.finite_lt_nat H.numVertices).subset
      (fun _ hv ↦ hv.1), h i hi⟩,
    fun h i hi ↦ (h (H.edgeAt i) ⟨i, hi, rfl⟩).2⟩

/-- Boolean equality test `H.edgeAt i = H.edgeAt j` between edge indices `i` and `j`. -/
def edgeEqBool (H : FinHypergraph) (i j : ℕ) : Bool :=
  (List.range H.numVertices).all (fun v ↦ H.hasInc v i == H.hasInc v j)
/-- Definitional unfolding of `FinHypergraph.edgeEqBool`. -/
lemma edgeEqBool_def (H : FinHypergraph) (i j : ℕ) :
    H.edgeEqBool i j =
      (List.range H.numVertices).all (fun v ↦ H.hasInc v i == H.hasInc v j) := by rfl

/-- `H.edgeEqBool i j = true` iff `H.edgeAt i = H.edgeAt j`. -/
theorem edgeEqBool_eq_true_iff (H : FinHypergraph) (i j : ℕ) :
    H.edgeEqBool i j = true ↔ H.edgeAt i = H.edgeAt j := by
  rw [edgeEqBool_def, List.all_eq_true]
  simp only [List.mem_range, beq_iff_eq, Set.ext_iff, FinHypergraph.mem_edgeAt_iff]
  exact ⟨fun h v ↦ and_congr_right fun hv ↦ by rw [h v hv],
    fun h v hv ↦ Bool.eq_iff_iff.mpr (by simpa [hv] using h v)⟩

/-- Intersection cardinality of the `i`-th and `j`-th edges of `H`. -/
def interSize (H : FinHypergraph) (i j : ℕ) : ℕ :=
  ((List.range H.numVertices).filter (fun v ↦ H.hasInc v i && H.hasInc v j)).length
/-- Definitional unfolding of `FinHypergraph.interSize`. -/
lemma interSize_def (H : FinHypergraph) (i j : ℕ) :
    H.interSize i j =
      ((List.range H.numVertices).filter (fun v ↦ H.hasInc v i && H.hasInc v j)).length := by
  rfl

/-- `H.interSize i j` equals `(H.edgeAt i ∩ H.edgeAt j).ncard`. -/
theorem interSize_eq_ncard (H : FinHypergraph) (i j : ℕ) :
    H.interSize i j = (H.edgeAt i ∩ H.edgeAt j).ncard := by
  rw [interSize_def, ← ncard_filter_range_eq_length]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, Set.mem_inter_iff, FinHypergraph.mem_edgeAt_iff]
  tauto

/-- Boolean decision function testing whether `H.toHypergraph` is linear. -/
def isLinearBool (H : FinHypergraph) : Bool :=
  (List.range H.numEdges).all fun i ↦
    (List.range H.numEdges).all fun j ↦ H.edgeEqBool i j || decide (H.interSize i j ≤ 1)
/-- Definitional unfolding of `FinHypergraph.isLinearBool`. -/
lemma isLinearBool_def (H : FinHypergraph) :
    H.isLinearBool = (List.range H.numEdges).all fun i ↦
      (List.range H.numEdges).all fun j ↦ H.edgeEqBool i j || decide (H.interSize i j ≤ 1) := by
  rfl

/-- `H.isLinearBool = true` iff `H.toHypergraph.IsLinear`. -/
theorem isLinearBool_eq_true_iff (H : FinHypergraph) :
    H.isLinearBool = true ↔ H.toHypergraph.IsLinear := by
  rw [isLinearBool_def, Hypergraph.isLinear_def]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    FinHypergraph.edgeEqBool_eq_true_iff, FinHypergraph.interSize_eq_ncard]
  have hfin (i j : ℕ) : (H.edgeAt i ∩ H.edgeAt j).Finite :=
    (Set.finite_lt_nat H.numVertices).subset fun _ hv ↦ hv.1.1
  refine ⟨fun h e₁ ⟨i, hi, he₁⟩ e₂ ⟨j, hj, he₂⟩ hne ↦ by
      subst he₁ he₂; have _ := (hfin i j).to_subtype
      exact Set.ncard_le_one_iff_subsingleton.mp ((h i hi j hj).resolve_left hne),
    fun h i hi j hj ↦ by_cases (fun heq : H.edgeAt i = H.edgeAt j ↦ Or.inl heq) fun heq ↦ by
      have _ := (hfin i j).to_subtype
      exact Or.inr (Set.ncard_le_one_iff_subsingleton.mpr (h ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ heq))⟩

/-- Boolean decision function testing whether `∅ ∈ E(H.toHypergraph)`. -/
def hasZeroEdge (H : FinHypergraph) : Bool :=
  (List.range H.numEdges).any fun i ↦ (List.range H.numVertices).all fun w ↦ !(H.hasInc w i)
/-- Definitional unfolding of `FinHypergraph.hasZeroEdge`. -/
lemma hasZeroEdge_def (H : FinHypergraph) :
    H.hasZeroEdge = (List.range H.numEdges).any fun i ↦
      (List.range H.numVertices).all fun w ↦ !(H.hasInc w i) := by rfl

/-- `H.hasZeroEdge = true` iff `∅ ∈ E(H.toHypergraph)`. -/
theorem hasZeroEdge_eq_true_iff (H : FinHypergraph) :
    H.hasZeroEdge = true ↔ ∅ ∈ E(H.toHypergraph) := by
  rw [hasZeroEdge_def, List.any_eq_true, FinHypergraph.mem_toHypergraph_edgeSet_iff]
  simp only [List.mem_range, List.all_eq_true, Bool.not_eq_true', Set.ext_iff,
    FinHypergraph.mem_edgeAt_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦
    ⟨fun h w hw hinc ↦ by simp [h w hw] at hinc, fun h w hw ↦ Bool.eq_false_iff.mpr (h w hw)⟩

/-- Boolean decision function testing whether `{v} ∈ E(H.toHypergraph)`. -/
def hasOneEdgeAt (H : FinHypergraph) (v : ℕ) : Bool :=
  decide (v < H.numVertices) && (List.range H.numEdges).any fun i ↦
    (List.range H.numVertices).all fun w ↦ H.hasInc w i == decide (w = v)
/-- Definitional unfolding of `FinHypergraph.hasOneEdgeAt`. -/
lemma hasOneEdgeAt_def (H : FinHypergraph) (v : ℕ) :
    H.hasOneEdgeAt v = (decide (v < H.numVertices) && (List.range H.numEdges).any fun i ↦
      (List.range H.numVertices).all fun w ↦ H.hasInc w i == decide (w = v)) := by rfl

/-- `H.hasOneEdgeAt v = true` iff `({v} : Set ℕ) ∈ E(H.toHypergraph)`. -/
theorem hasOneEdgeAt_eq_true_iff (H : FinHypergraph) (v : ℕ) :
    H.hasOneEdgeAt v = true ↔ ({v} : Set ℕ) ∈ E(H.toHypergraph) := by
  rw [hasOneEdgeAt_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    FinHypergraph.mem_toHypergraph_edgeSet_iff, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hv, i, hi, hall⟩
    refine ⟨i, hi, ?_⟩; ext w
    simp only [FinHypergraph.mem_edgeAt_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, hinc⟩ ↦ by simpa [hinc] using hall w hw,
      fun hweq ↦ hweq ▸ ⟨hv, by simpa using hall v hv⟩⟩
  · rintro ⟨i, hi, hset⟩
    refine ⟨(FinHypergraph.mem_edgeAt_iff.mp (hset.symm ▸ Set.mem_singleton v)).1,
      i, hi, fun w hw ↦ Bool.eq_iff_iff.mpr ?_⟩
    simpa [hw, FinHypergraph.mem_edgeAt_iff, Set.mem_singleton_iff] using
      congrArg (fun S : Set ℕ ↦ w ∈ S) hset

/-- Boolean decision function testing whether `H` contains at least two distinct `1`-edges. -/
def hasTwoOneEdges (H : FinHypergraph) : Bool :=
  (List.range H.numVertices).any fun y ↦ (List.range H.numVertices).any fun z ↦
    !(decide (y = z)) && H.hasOneEdgeAt y && H.hasOneEdgeAt z
/-- Definitional unfolding of `FinHypergraph.hasTwoOneEdges`. -/
lemma hasTwoOneEdges_def (H : FinHypergraph) :
    H.hasTwoOneEdges =
      (List.range H.numVertices).any fun y ↦ (List.range H.numVertices).any fun z ↦
        !(decide (y = z)) && H.hasOneEdgeAt y && H.hasOneEdgeAt z := by rfl

/-- `H.hasTwoOneEdges = true` iff `H.toHypergraph` contains two distinct `1`-edges. -/
theorem hasTwoOneEdges_eq_true_iff (H : FinHypergraph) :
    H.hasTwoOneEdges = true ↔
      ∃ y z : ℕ, y ≠ z ∧ ({y} : Set ℕ) ∈ E(H.toHypergraph) ∧
        ({z} : Set ℕ) ∈ E(H.toHypergraph) := by
  rw [hasTwoOneEdges_def]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, FinHypergraph.hasOneEdgeAt_eq_true_iff]
  exact ⟨fun ⟨y, _, z, _, ⟨⟨hyz, hy⟩, hz⟩⟩ ↦ ⟨y, z, hyz, hy, hz⟩,
    fun ⟨y, z, hyz, hy, hz⟩ ↦
      ⟨y, H.toHypergraph.mem_vertexSet_of_mem_edgeSet hy (Set.mem_singleton y),
       z, H.toHypergraph.mem_vertexSet_of_mem_edgeSet hz (Set.mem_singleton z), ⟨⟨hyz, hy⟩, hz⟩⟩⟩

/-- Boolean adjacency predicate `H.adj2 u v`: `u` and `v` are distinct vertices of `H` forming a
`2`-edge `{u, v} ∈ E(H.toHypergraph)`. -/
def adj2 (H : FinHypergraph) (u v : ℕ) : Bool :=
  decide (u < H.numVertices) && decide (v < H.numVertices) && !(decide (u = v)) &&
    (List.range H.numEdges).any fun i ↦ (List.range H.numVertices).all fun w ↦
      H.hasInc w i == (decide (w = u) || decide (w = v))
/-- Definitional unfolding of `FinHypergraph.adj2`. -/
lemma adj2_def (H : FinHypergraph) (u v : ℕ) :
    H.adj2 u v = (decide (u < H.numVertices) && decide (v < H.numVertices) &&
      !(decide (u = v)) && (List.range H.numEdges).any fun i ↦
        (List.range H.numVertices).all fun w ↦
          H.hasInc w i == (decide (w = u) || decide (w = v))) := by rfl

/-- `H.adj2 u v = true` iff `u < H.numVertices`, `v < H.numVertices`, `u ≠ v`, and
`{u, v} ∈ E(H.toHypergraph)`. -/
theorem adj2_eq_true_iff (H : FinHypergraph) (u v : ℕ) :
    H.adj2 u v = true ↔
      u < H.numVertices ∧ v < H.numVertices ∧ u ≠ v ∧ ({u, v} : Set ℕ) ∈ E(H.toHypergraph) := by
  rw [adj2_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, List.mem_range, FinHypergraph.mem_toHypergraph_edgeSet_iff,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, huv⟩, i, hi, hall⟩
    refine ⟨hu, hv, huv, i, hi, ?_⟩; ext w
    simp only [FinHypergraph.mem_edgeAt_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hw, hinc⟩ ↦ by simpa [hinc] using hall w hw, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hu, by simpa using hall w hu⟩
    · exact ⟨hv, by simpa using hall w hv⟩
  · rintro ⟨hu, hv, huv, i, hi, hset⟩
    refine ⟨⟨⟨hu, hv⟩, huv⟩, i, hi, fun w hw ↦ Bool.eq_iff_iff.mpr ?_⟩
    simpa [hw, FinHypergraph.mem_edgeAt_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using
      congrArg (fun S : Set ℕ ↦ w ∈ S) hset

end FinHypergraph

private abbrev EncH2 := encodeProdList encodeFinHypergraph (encodeProdList unaryUnit unaryUnit)
private lemma h2_H : ComputableInPolyTime EncH2 encodeFinHypergraph Prod.fst := pfst
private lemma h2_u : ComputableInPolyTime EncH2 unaryUnit (fun p ↦ p.2.1) := psnd.comp pfstU
private lemma h2_v : ComputableInPolyTime EncH2 unaryUnit (fun p ↦ p.2.2) := psnd.comp psndU

/-- Computing edge cardinality `(H, i) ↦ H.edgeSize i` in unary is polynomial time. -/
theorem finHypergraph_edgeSize_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit
      (fun p ↦ p.1.edgeSize p.2) :=
  ((pfstU.comp finHypergraph_numVertices_poly).count_lt
    (poly_hasInc (pfstU.comp pfstU) psndU (pfstU.comp psndU))).of_eq fun p ↦ by
    rw [FinHypergraph.edgeSize_def]; rfl

/-- Deciding whether `H.toHypergraph.IsBounded k` is computable in polynomial time. -/
theorem finHypergraph_isBounded_poly (k : ℕ) :
    ComputableInPolyTime encodeFinHypergraph encodeBool (FinHypergraph.isBoundedBool k) :=
  (finHypergraph_numEdges_poly.forall_lt
    (poly_le_unary finHypergraph_edgeSize_poly (pconst k))).of_eq fun H ↦ by
    rw [FinHypergraph.isBoundedBool_def]

/-- Testing equality of two indexed hyperedges `(H, (i, j))` is computable in polynomial time. -/
theorem finHypergraph_edgeEq_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ p.1.edgeEqBool p.2.1 p.2.2) :=
  ((h2_H.comp finHypergraph_numVertices_poly).forall_lt
    ((poly_hasInc (pfstU.comp h2_H) psndU (pfstU.comp h2_u)).beq_bool
      (poly_hasInc (pfstU.comp h2_H) psndU (pfstU.comp h2_v)))).of_eq fun p ↦ by
    rw [FinHypergraph.edgeEqBool_def]; rfl

/-- Computing the intersection cardinality `(H, (i, j)) ↦ H.interSize i j` in unary is
polynomial time. -/
theorem finHypergraph_interSize_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun p ↦ p.1.interSize p.2.1 p.2.2) :=
  ((h2_H.comp finHypergraph_numVertices_poly).count_lt
    ((poly_hasInc (pfstU.comp h2_H) psndU (pfstU.comp h2_u)).and
      (poly_hasInc (pfstU.comp h2_H) psndU (pfstU.comp h2_v)))).of_eq fun p ↦ by
    rw [FinHypergraph.interSize_def]; rfl

/-- Deciding hypergraph linearity `H.toHypergraph.IsLinear` is computable in polynomial time. -/
theorem finHypergraph_isLinear_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.isLinearBool := by
  have hpack : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit) EncH2
      (fun q : (FinHypergraph × ℕ) × ℕ ↦ (q.1.1, (q.1.2, q.2))) :=
    (pfstU.comp pfstU).prodMk ((pfstU.comp psndU).prodMk psndU)
  exact (finHypergraph_numEdges_poly.forall_lt ((pfstU.comp finHypergraph_numEdges_poly).forall_lt
    ((hpack.comp finHypergraph_edgeEq_poly).or
      (poly_le_unary (hpack.comp finHypergraph_interSize_poly) (pconst 1))))).of_eq fun H ↦ by
    rw [FinHypergraph.isLinearBool_def]; rfl

/-- Deciding whether `∅ ∈ E(H.toHypergraph)` is computable in polynomial time. -/
theorem finHypergraph_hasZeroEdge_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.hasZeroEdge :=
  (finHypergraph_numEdges_poly.exists_lt ((pfstU.comp finHypergraph_numVertices_poly).forall_lt
    (poly_hasInc (pfstU.comp pfstU) psndU (pfstU.comp psndU)).not)).of_eq fun H ↦ by
    rw [FinHypergraph.hasZeroEdge_def]; rfl

/-- Deciding `(H, v) ↦ H.hasOneEdgeAt v` (`{v} ∈ E(H.toHypergraph)`) is computable in polynomial
time. -/
theorem finHypergraph_hasOneEdgeAt_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph unaryUnit) encodeBool
      (fun p ↦ p.1.hasOneEdgeAt p.2) := by
  have hP := (poly_hasInc (pfstU.comp (pfstU.comp pfstU)) psndU (pfstU.comp psndU)).beq_bool
    (poly_eq_unary psndU (pfstU.comp (pfstU.comp psndU)))
  exact ((poly_lt_unary psndU (pfstU.comp finHypergraph_numVertices_poly)).and
    ((pfstU.comp finHypergraph_numEdges_poly).exists_lt
      ((pfstU.comp (pfstU.comp finHypergraph_numVertices_poly)).forall_lt hP))).of_eq
    fun p ↦ by rw [FinHypergraph.hasOneEdgeAt_def]; rfl

/-- Deciding whether `H.toHypergraph` has at least two distinct `1`-edges is computable in
polynomial time. -/
theorem finHypergraph_hasTwoOneEdges_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.hasTwoOneEdges := by
  let enc₂ := encodeProdList (encodeProdList encodeFinHypergraph unaryUnit) unaryUnit
  have hH : ComputableInPolyTime enc₂ encodeFinHypergraph (fun q ↦ q.1.1) := pfstU.comp pfstU
  have hy : ComputableInPolyTime enc₂ unaryUnit (fun q ↦ q.1.2) := pfstU.comp psndU
  exact (finHypergraph_numVertices_poly.exists_lt
    ((pfstU.comp finHypergraph_numVertices_poly).exists_lt (((poly_ne_unary hy psndU).and
      ((hH.prodMk hy).comp finHypergraph_hasOneEdgeAt_poly)).and
      ((hH.prodMk psndU).comp finHypergraph_hasOneEdgeAt_poly)))).of_eq fun H ↦ by
    rw [FinHypergraph.hasTwoOneEdges_def]; rfl

/-- Deciding `2`-edge adjacency `(H, (u, v)) ↦ H.adj2 u v` is computable in polynomial time. -/
theorem finHypergraph_adj2_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p ↦ p.1.adj2 p.2.1 p.2.2) := by
  have hn := h2_H.comp finHypergraph_numVertices_poly
  have hinner := (poly_hasInc (pfstU.comp (pfstU.comp h2_H)) psndU (pfstU.comp psndU)).beq_bool
    ((poly_eq_unary psndU (pfstU.comp (pfstU.comp h2_u))).or
      (poly_eq_unary psndU (pfstU.comp (pfstU.comp h2_v))))
  exact ((((poly_lt_unary h2_u hn).and (poly_lt_unary h2_v hn)).and (poly_ne_unary h2_u h2_v)).and
    ((h2_H.comp finHypergraph_numEdges_poly).exists_lt ((pfstU.comp hn).forall_lt hinner))).of_eq
    fun p ↦ by rw [FinHypergraph.adj2_def]; rfl

end PolyTimePrimitives

section SubgraphBridgeAndTests

private lemma poly_adj2 {α αΓ : Type} {ea : α → List αΓ}
    {fH : α → FinHypergraph} {fu fv : α → ℕ}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fH x).adj2 (fu x) (fv x)) :=
  (hH.prodMk (hu.prodMk hv)).comp finHypergraph_adj2_poly

private lemma poly_existsV {α αΓ : Type} {ea : α → List αΓ}
    {fH : α → FinHypergraph} {P : α × ℕ → Bool}
    (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fH x).numVertices).any fun v ↦ P (x, v)) :=
  (hH.comp finHypergraph_numVertices_poly).exists_lt hP

private lemma poly_existsV3 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fH : α → FinHypergraph} (hH : ComputableInPolyTime ea encodeFinHypergraph fH)
    (P : α → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} {gx : β → α} {ga gb gc : β → ℕ},
      ComputableInPolyTime eb ea gx → ComputableInPolyTime eb unaryUnit ga →
      ComputableInPolyTime eb unaryUnit gb → ComputableInPolyTime eb unaryUnit gc →
      ComputableInPolyTime eb encodeBool (fun y ↦ P (gx y) (ga y) (gb y) (gc y))) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (fH x).numVertices).any fun a ↦
      (List.range (fH x).numVertices).any fun b ↦
        (List.range (fH x).numVertices).any fun c ↦ P x a b c) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  let enc₁ := encodeProdList ea unaryUnit
  let enc₂ := encodeProdList enc₁ unaryUnit
  let enc₃ := encodeProdList enc₂ unaryUnit
  have hx₁ : ComputableInPolyTime enc₁ ea Prod.fst := pfstU
  have hx₂ : ComputableInPolyTime enc₂ ea (fun q ↦ q.1.1) := pfstU.comp hx₁
  have hx₃ : ComputableInPolyTime enc₃ ea (fun q ↦ q.1.1.1) := pfstU.comp hx₂
  have ha : ComputableInPolyTime enc₃ unaryUnit (fun q ↦ q.1.1.2) := pfstU.comp (pfstU.comp psndU)
  have hb : ComputableInPolyTime enc₃ unaryUnit (fun q ↦ q.1.2) := pfstU.comp psndU
  exact poly_existsV hH (poly_existsV (hx₁.comp hH) (poly_existsV (hx₂.comp hH)
    (hP hx₃ ha hb psndU)))

private lemma poly_existsV4 (P : FinHypergraph → ℕ → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ}
      {gH : β → FinHypergraph} {ga gb gc gd : β → ℕ},
      ComputableInPolyTime eb encodeFinHypergraph gH → ComputableInPolyTime eb unaryUnit ga →
      ComputableInPolyTime eb unaryUnit gb → ComputableInPolyTime eb unaryUnit gc →
      ComputableInPolyTime eb unaryUnit gd →
      ComputableInPolyTime eb encodeBool (fun y ↦ P (gH y) (ga y) (gb y) (gc y) (gd y))) :
    ComputableInPolyTime encodeFinHypergraph encodeBool (fun H ↦
      (List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
        (List.range H.numVertices).any fun c ↦ (List.range H.numVertices).any fun d ↦
          P H a b c d) :=
  poly_existsV (computableInPolyTime_id encodeFinHypergraph) (poly_existsV3 pfstU
    (fun p b c d ↦ P p.1 p.2 b c d) fun hp hb hc hd ↦
      hP (hp.comp pfstU) (hp.comp psndU) hb hc hd)

private lemma poly_existsV6 (P : FinHypergraph → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ}
      {gH : β → FinHypergraph} {v₀ v₁ v₂ v₃ v₄ v₅ : β → ℕ},
      ComputableInPolyTime eb encodeFinHypergraph gH → ComputableInPolyTime eb unaryUnit v₀ →
      ComputableInPolyTime eb unaryUnit v₁ → ComputableInPolyTime eb unaryUnit v₂ →
      ComputableInPolyTime eb unaryUnit v₃ → ComputableInPolyTime eb unaryUnit v₄ →
      ComputableInPolyTime eb unaryUnit v₅ →
      ComputableInPolyTime eb encodeBool
        (fun y ↦ P (gH y) (v₀ y) (v₁ y) (v₂ y) (v₃ y) (v₄ y) (v₅ y))) :
    ComputableInPolyTime encodeFinHypergraph encodeBool (fun H ↦
      (List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
        (List.range H.numVertices).any fun c ↦ (List.range H.numVertices).any fun d ↦
          (List.range H.numVertices).any fun e ↦ (List.range H.numVertices).any fun f ↦
            P H a b c d e f) :=
  poly_existsV3 (computableInPolyTime_id encodeFinHypergraph)
    (fun H a b c ↦ (List.range H.numVertices).any fun d ↦ (List.range H.numVertices).any fun e ↦
      (List.range H.numVertices).any fun f ↦ P H a b c d e f)
    fun hH ha hb hc ↦ poly_existsV3 hH (fun _ d e f ↦ P _ _ _ _ d e f)
      fun hy hd he hf ↦ hP (hy.comp hH) (hy.comp ha) (hy.comp hb) (hy.comp hc) hd he hf

/-- Adjacency in `toSimpleGraph H.toHypergraph` agrees with `H.adj2`. -/
theorem toSimpleGraph_toHypergraph_adj_iff (H : FinHypergraph) (u v : V(H.toHypergraph)) :
    (toSimpleGraph H.toHypergraph).Adj u v ↔ H.adj2 u.1 v.1 = true := by
  rw [toSimpleGraph_adj, FinHypergraph.adj2_eq_true_iff]
  exact ⟨fun ⟨hne, he⟩ ↦ ⟨u.2, v.2, fun h ↦ hne (Subtype.ext h), he⟩,
    fun ⟨_, _, hne, he⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), he⟩⟩

/-- Adjacency in `toSimpleGraph (deleteVertex H.toHypergraph y)` agrees with `H.adj2`. -/
theorem toSimpleGraph_deleteVertex_adj_iff (H : FinHypergraph) (y : ℕ)
    (u v : V(deleteVertex H.toHypergraph y)) :
    (toSimpleGraph (deleteVertex H.toHypergraph y)).Adj u v ↔ H.adj2 u.1 v.1 = true := by
  have hu : u.1 < H.numVertices ∧ u.1 ≠ y := by simpa [deleteVertex_vertexSet] using u.2
  have hv : v.1 < H.numVertices ∧ v.1 ≠ y := by simpa [deleteVertex_vertexSet] using v.2
  rw [toSimpleGraph_adj, mem_deleteVertex_edgeSet_iff, FinHypergraph.adj2_eq_true_iff]
  exact ⟨fun ⟨hne, he, _⟩ ↦ ⟨hu.1, hv.1, fun h ↦ hne (Subtype.ext h), he⟩,
    fun ⟨_, _, hne, he⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), he,
      fun h ↦ h.elim (fun hyu ↦ hu.2 hyu.symm) (fun hyv ↦ hv.2 hyv.symm)⟩⟩

private lemma adj2_mpr {H : FinHypergraph} {u v : ℕ} (hu : u < H.numVertices)
    (hv : v < H.numVertices) (h : H.adj2 u v = true) :
    (toSimpleGraph H.toHypergraph).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  (toSimpleGraph_toHypergraph_adj_iff H ⟨u, hu⟩ ⟨v, hv⟩).mpr h
private lemma adj2_mp {H : FinHypergraph} {u v : V(H.toHypergraph)}
    (h : (toSimpleGraph H.toHypergraph).Adj u v) : H.adj2 u.1 v.1 = true :=
  (toSimpleGraph_toHypergraph_adj_iff H u v).mp h

private lemma path3_adj_cases {u v : Fin 3} (h : (SimpleGraph.pathGraph 3).Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  revert u v h; decide

private lemma twoP3Graph_isContained_iff {V : Type*} (G : SimpleGraph V) :
    twoP3Graph ⊑ G ↔
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : V, ([a₁, b₁, c₁, a₂, b₂, c₂] : List V).Nodup ∧
        G.Adj a₁ b₁ ∧ G.Adj b₁ c₁ ∧ G.Adj a₂ b₂ ∧ G.Adj b₂ c₂ := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f (.inl 0), f (.inl 1), f (.inl 2), f (.inr 0), f (.inr 1), f (.inr 2),
      (by decide : ([.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2] :
        List (Fin 3 ⊕ Fin 3)).Nodup).map f.injective,
      f.toHom.map_rel (SimpleGraph.sum_adj_inl.mpr (by decide)),
      f.toHom.map_rel (SimpleGraph.sum_adj_inl.mpr (by decide)),
      f.toHom.map_rel (SimpleGraph.sum_adj_inr.mpr (by decide)),
      f.toHom.map_rel (SimpleGraph.sum_adj_inr.mpr (by decide))⟩
  · rintro ⟨a₁, b₁, c₁, a₂, b₂, c₂, hnd, h1, h2, h3, h4⟩
    let L : List V := [a₁, b₁, c₁, a₂, b₂, c₂]
    have hLlen : L.length = 6 := rfl
    refine ⟨⟨⟨Sum.elim (fun i ↦ L[i.1]'(by omega)) (fun i ↦ L[i.1 + 3]'(by omega)), ?_⟩, ?_⟩⟩
    · rintro (u | u) (v | v) huv
      · rcases path3_adj_cases (SimpleGraph.sum_adj_inl.mp huv) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact h1 | exact h1.symm | exact h2 | exact h2.symm
      · exact (SimpleGraph.not_adj_sum_inl_inr u v huv).elim
      · exact (SimpleGraph.not_adj_sum_inl_inr v u huv.symm).elim
      · rcases path3_adj_cases (SimpleGraph.sum_adj_inr.mp huv) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact h3 | exact h3.symm | exact h4 | exact h4.symm
    · rintro (u | u) (v | v) h <;> have heq := hnd.getElem_inj_iff.mp h <;>
        first | exact congrArg Sum.inl (Fin.ext heq) |
          exact congrArg Sum.inr (Fin.ext (by omega)) | omega

private lemma cycleGraph_four_isContained_iff {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.cycleGraph 4 ⊑ G ↔
      ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, f 1, f 2, f 3, ?_, ?_, ?_, ?_, ?_, ?_,
      f.toHom.map_rel (by decide), f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide), f.toHom.map_rel (by decide)⟩ <;>
      exact fun h ↦ absurd (f.injective h) (by decide)
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    rw [SimpleGraph.cycleGraph_isContained_iff (by omega)]
    refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simp [SimpleGraph.Walk.cons_isPath_iff, G.ne_of_adj hbc, G.ne_of_adj hcd,
      G.ne_of_adj hda, G.ne_of_adj hab.symm, hac.symm, hbd], by simp⟩

private lemma threeSunletGraph_isContained_iff {V : Type*} (G : SimpleGraph V) :
    threeSunletGraph ⊑ G ↔
      ∃ c₀ c₁ c₂ p₀ p₁ p₂ : V, ([c₀, c₁, c₂, p₀, p₁, p₂] : List V).Nodup ∧
        G.Adj c₀ c₁ ∧ G.Adj c₁ c₂ ∧ G.Adj c₂ c₀ ∧ G.Adj c₀ p₀ ∧ G.Adj c₁ p₁ ∧ G.Adj c₂ p₂ := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f 2, f 3, f 4, f 5,
      (by decide : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).Nodup).map f.injective,
      f.toHom.map_rel (by decide), f.toHom.map_rel (by decide), f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide), f.toHom.map_rel (by decide), f.toHom.map_rel (by decide)⟩
  · rintro ⟨c₀, c₁, c₂, p₀, p₁, p₂, hnd, h01, h12, h20, h0p, h1p, h2p⟩
    let L : List V := [c₀, c₁, c₂, p₀, p₁, p₂]
    have hLlen : L.length = 6 := rfl
    refine ⟨⟨⟨fun i ↦ L[i.1]'(by omega), fun {u v} huv ↦ ?_⟩,
      fun i j h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)⟩⟩
    rw [threeSunletGraph_adj] at huv
    rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) <;>
      first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 |
        exact h20.symm | exact h0p | exact h0p.symm | exact h1p | exact h1p.symm | exact h2p |
        exact h2p.symm

namespace FinHypergraph

/-- Boolean pairwise distinctness predicate on six natural numbers. -/
def distinct6 (a b c d e f : ℕ) : Bool :=
  !(decide (a = b)) && !(decide (a = c)) && !(decide (a = d)) && !(decide (a = e)) &&
  !(decide (a = f)) && !(decide (b = c)) && !(decide (b = d)) && !(decide (b = e)) &&
  !(decide (b = f)) && !(decide (c = d)) && !(decide (c = e)) && !(decide (c = f)) &&
  !(decide (d = e)) && !(decide (d = f)) && !(decide (e = f))
/-- Definitional unfolding of `FinHypergraph.distinct6`. -/
lemma distinct6_def (a b c d e f : ℕ) :
    distinct6 a b c d e f =
      (!(decide (a = b)) && !(decide (a = c)) && !(decide (a = d)) && !(decide (a = e)) &&
      !(decide (a = f)) && !(decide (b = c)) && !(decide (b = d)) && !(decide (b = e)) &&
      !(decide (b = f)) && !(decide (c = d)) && !(decide (c = e)) && !(decide (c = f)) &&
      !(decide (d = e)) && !(decide (d = f)) && !(decide (e = f))) := by rfl

/-- `distinct6 a b c d e f = true` iff `[a, b, c, d, e, f]` has no duplicates. -/
theorem distinct6_eq_true_iff (a b c d e f : ℕ) :
    distinct6 a b c d e f = true ↔ ([a, b, c, d, e, f] : List ℕ).Nodup := by
  rw [distinct6_def]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  tauto

/-- Bounded-quantifier test for `SimpleGraph.pathGraph 3 ⊑ toSimpleGraph H.toHypergraph`. -/
def hasP3 (H : FinHypergraph) : Bool :=
  (List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
    (List.range H.numVertices).any fun c ↦
      !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) && H.adj2 a b && H.adj2 b c
/-- Definitional unfolding of `FinHypergraph.hasP3`. -/
lemma hasP3_def (H : FinHypergraph) :
    H.hasP3 = ((List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
      (List.range H.numVertices).any fun c ↦
        !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) &&
          H.adj2 a b && H.adj2 b c) := by rfl

/-- `H.hasP3 = true` iff `SimpleGraph.pathGraph 3 ⊑ toSimpleGraph H.toHypergraph`. -/
theorem hasP3_eq_true_iff (H : FinHypergraph) :
    H.hasP3 = true ↔ SimpleGraph.pathGraph 3 ⊑ toSimpleGraph H.toHypergraph := by
  rw [hasP3_def, pathGraph_three_isContained_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  exact ⟨fun ⟨a, ha, b, hb, c, hc, _, _, hac, hab, hbc⟩ ↦ ⟨⟨b, hb⟩, ⟨a, ha⟩, ⟨c, hc⟩,
      mt (congrArg Subtype.val) hac, (adj2_mpr ha hb hab).symm, adj2_mpr hb hc hbc⟩,
    fun ⟨b, a, c, hac, hba, hbc⟩ ↦ ⟨a.1, a.2, b.1, b.2, c.1, c.2,
      fun h ↦ (toSimpleGraph _).ne_of_adj hba (Subtype.ext h.symm),
      fun h ↦ (toSimpleGraph _).ne_of_adj hbc (Subtype.ext h),
      mt Subtype.ext hac, adj2_mp hba.symm, adj2_mp hbc⟩⟩

/-- Bounded-quantifier test for
`SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H.toHypergraph y)`. -/
def hasP3Del (H : FinHypergraph) (y : ℕ) : Bool :=
  (List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
    (List.range H.numVertices).any fun c ↦
      !(decide (a = y)) && !(decide (b = y)) && !(decide (c = y)) &&
        !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) &&
        H.adj2 a b && H.adj2 b c
/-- Definitional unfolding of `FinHypergraph.hasP3Del`. -/
lemma hasP3Del_def (H : FinHypergraph) (y : ℕ) :
    H.hasP3Del y = ((List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
      (List.range H.numVertices).any fun c ↦
        !(decide (a = y)) && !(decide (b = y)) && !(decide (c = y)) &&
          !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) &&
          H.adj2 a b && H.adj2 b c) := by rfl

/-- `H.hasP3Del y = true` iff
`SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H.toHypergraph y)`. -/
theorem hasP3Del_eq_true_iff (H : FinHypergraph) (y : ℕ) :
    H.hasP3Del y = true ↔
      SimpleGraph.pathGraph 3 ⊑ toSimpleGraph (deleteVertex H.toHypergraph y) := by
  rw [hasP3Del_def, pathGraph_three_isContained_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hay, hby, hcy, _, _, hac, hab, hbc⟩
    refine ⟨⟨b, by simp [deleteVertex_vertexSet, hb, hby]⟩,
      ⟨a, by simp [deleteVertex_vertexSet, ha, hay]⟩,
      ⟨c, by simp [deleteVertex_vertexSet, hc, hcy]⟩, mt (congrArg Subtype.val) hac,
      ((toSimpleGraph_deleteVertex_adj_iff H y _ _).mpr hab).symm,
      (toSimpleGraph_deleteVertex_adj_iff H y _ _).mpr hbc⟩
  · rintro ⟨b, a, c, hac, hba, hbc⟩
    have hmem (v : V(deleteVertex H.toHypergraph y)) : v.1 < H.numVertices ∧ v.1 ≠ y := by
      simpa [deleteVertex_vertexSet] using v.2
    exact ⟨a.1, (hmem a).1, b.1, (hmem b).1, c.1, (hmem c).1, (hmem a).2, (hmem b).2, (hmem c).2,
      fun h ↦ (toSimpleGraph _).ne_of_adj hba (Subtype.ext h.symm),
      fun h ↦ (toSimpleGraph _).ne_of_adj hbc (Subtype.ext h), mt Subtype.ext hac,
      (toSimpleGraph_deleteVertex_adj_iff H y a b).mp hba.symm,
      (toSimpleGraph_deleteVertex_adj_iff H y b c).mp hbc⟩

/-- Bounded-quantifier test for `twoP3Graph ⊑ toSimpleGraph H.toHypergraph`. -/
def has2P3 (H : FinHypergraph) : Bool :=
  (List.range H.numVertices).any fun a₁ ↦ (List.range H.numVertices).any fun b₁ ↦
    (List.range H.numVertices).any fun c₁ ↦ (List.range H.numVertices).any fun a₂ ↦
      (List.range H.numVertices).any fun b₂ ↦ (List.range H.numVertices).any fun c₂ ↦
        distinct6 a₁ b₁ c₁ a₂ b₂ c₂ &&
          H.adj2 a₁ b₁ && H.adj2 b₁ c₁ && H.adj2 a₂ b₂ && H.adj2 b₂ c₂
/-- Definitional unfolding of `FinHypergraph.has2P3`. -/
lemma has2P3_def (H : FinHypergraph) :
    H.has2P3 = ((List.range H.numVertices).any fun a₁ ↦ (List.range H.numVertices).any fun b₁ ↦
      (List.range H.numVertices).any fun c₁ ↦ (List.range H.numVertices).any fun a₂ ↦
        (List.range H.numVertices).any fun b₂ ↦ (List.range H.numVertices).any fun c₂ ↦
          distinct6 a₁ b₁ c₁ a₂ b₂ c₂ &&
            H.adj2 a₁ b₁ && H.adj2 b₁ c₁ && H.adj2 a₂ b₂ && H.adj2 b₂ c₂) := by rfl

/-- `H.has2P3 = true` iff `twoP3Graph ⊑ toSimpleGraph H.toHypergraph`. -/
theorem has2P3_eq_true_iff (H : FinHypergraph) :
    H.has2P3 = true ↔ twoP3Graph ⊑ toSimpleGraph H.toHypergraph := by
  rw [has2P3_def, twoP3Graph_isContained_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, distinct6_eq_true_iff, and_assoc]
  exact ⟨fun ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, a₂, ha₂, b₂, hb₂, c₂, hc₂, hnd, e1, e2, e3, e4⟩ ↦
      ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩,
        (List.nodup_map_iff Subtype.val_injective).mp hnd,
        adj2_mpr ha₁ hb₁ e1, adj2_mpr hb₁ hc₁ e2, adj2_mpr ha₂ hb₂ e3, adj2_mpr hb₂ hc₂ e4⟩,
    fun ⟨a₁, b₁, c₁, a₂, b₂, c₂, hnd, e1, e2, e3, e4⟩ ↦
      ⟨a₁.1, a₁.2, b₁.1, b₁.2, c₁.1, c₁.2, a₂.1, a₂.2, b₂.1, b₂.2, c₂.1, c₂.2,
        (List.nodup_map_iff Subtype.val_injective).mpr hnd,
        adj2_mp e1, adj2_mp e2, adj2_mp e3, adj2_mp e4⟩⟩

/-- Bounded-quantifier test for `SimpleGraph.cycleGraph 4 ⊑ toSimpleGraph H.toHypergraph`. -/
def hasC4 (H : FinHypergraph) : Bool :=
  (List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
    (List.range H.numVertices).any fun c ↦ (List.range H.numVertices).any fun d ↦
      !(decide (a = b)) && !(decide (a = c)) && !(decide (a = d)) && !(decide (b = c)) &&
        !(decide (b = d)) && !(decide (c = d)) &&
        H.adj2 a b && H.adj2 b c && H.adj2 c d && H.adj2 d a
/-- Definitional unfolding of `FinHypergraph.hasC4`. -/
lemma hasC4_def (H : FinHypergraph) :
    H.hasC4 = ((List.range H.numVertices).any fun a ↦ (List.range H.numVertices).any fun b ↦
      (List.range H.numVertices).any fun c ↦ (List.range H.numVertices).any fun d ↦
        !(decide (a = b)) && !(decide (a = c)) && !(decide (a = d)) && !(decide (b = c)) &&
          !(decide (b = d)) && !(decide (c = d)) &&
          H.adj2 a b && H.adj2 b c && H.adj2 c d && H.adj2 d a) := by rfl

/-- `H.hasC4 = true` iff `SimpleGraph.cycleGraph 4 ⊑ toSimpleGraph H.toHypergraph`. -/
theorem hasC4_eq_true_iff (H : FinHypergraph) :
    H.hasC4 = true ↔ SimpleGraph.cycleGraph 4 ⊑ toSimpleGraph H.toHypergraph := by
  rw [hasC4_def, cycleGraph_four_isContained_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  exact ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, e4⟩ ↦
      ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, mt (congrArg Subtype.val) hab,
        mt (congrArg Subtype.val) hac, mt (congrArg Subtype.val) had,
        mt (congrArg Subtype.val) hbc, mt (congrArg Subtype.val) hbd,
        mt (congrArg Subtype.val) hcd,
        adj2_mpr ha hb e1, adj2_mpr hb hc e2, adj2_mpr hc hd e3, adj2_mpr hd ha e4⟩,
    fun ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e1, e2, e3, e4⟩ ↦
      ⟨a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2,
        mt Subtype.ext hab, mt Subtype.ext hac, mt Subtype.ext had,
        mt Subtype.ext hbc, mt Subtype.ext hbd, mt Subtype.ext hcd,
        adj2_mp e1, adj2_mp e2, adj2_mp e3, adj2_mp e4⟩⟩

/-- Bounded-quantifier test for `threeSunletGraph ⊑ toSimpleGraph H.toHypergraph`. -/
def has3Sunlet (H : FinHypergraph) : Bool :=
  (List.range H.numVertices).any fun c₀ ↦ (List.range H.numVertices).any fun c₁ ↦
    (List.range H.numVertices).any fun c₂ ↦ (List.range H.numVertices).any fun p₀ ↦
      (List.range H.numVertices).any fun p₁ ↦ (List.range H.numVertices).any fun p₂ ↦
        distinct6 c₀ c₁ c₂ p₀ p₁ p₂ && H.adj2 c₀ c₁ && H.adj2 c₁ c₂ && H.adj2 c₂ c₀ &&
          H.adj2 c₀ p₀ && H.adj2 c₁ p₁ && H.adj2 c₂ p₂
/-- Definitional unfolding of `FinHypergraph.has3Sunlet`. -/
lemma has3Sunlet_def (H : FinHypergraph) :
    H.has3Sunlet = ((List.range H.numVertices).any fun c₀ ↦
      (List.range H.numVertices).any fun c₁ ↦ (List.range H.numVertices).any fun c₂ ↦
        (List.range H.numVertices).any fun p₀ ↦ (List.range H.numVertices).any fun p₁ ↦
          (List.range H.numVertices).any fun p₂ ↦
            distinct6 c₀ c₁ c₂ p₀ p₁ p₂ && H.adj2 c₀ c₁ && H.adj2 c₁ c₂ && H.adj2 c₂ c₀ &&
              H.adj2 c₀ p₀ && H.adj2 c₁ p₁ && H.adj2 c₂ p₂) := by rfl

/-- `H.has3Sunlet = true` iff `threeSunletGraph ⊑ toSimpleGraph H.toHypergraph`. -/
theorem has3Sunlet_eq_true_iff (H : FinHypergraph) :
    H.has3Sunlet = true ↔ threeSunletGraph ⊑ toSimpleGraph H.toHypergraph := by
  rw [has3Sunlet_def, threeSunletGraph_isContained_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, distinct6_eq_true_iff, and_assoc]
  exact ⟨fun ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, p₀, hp₀, p₁, hp₁, p₂, hp₂, hnd,
      e1, e2, e3, e4, e5, e6⟩ ↦
      ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩,
        (List.nodup_map_iff Subtype.val_injective).mp hnd,
        adj2_mpr hc₀ hc₁ e1, adj2_mpr hc₁ hc₂ e2, adj2_mpr hc₂ hc₀ e3,
        adj2_mpr hc₀ hp₀ e4, adj2_mpr hc₁ hp₁ e5, adj2_mpr hc₂ hp₂ e6⟩,
    fun ⟨c₀, c₁, c₂, p₀, p₁, p₂, hnd, e1, e2, e3, e4, e5, e6⟩ ↦
      ⟨c₀.1, c₀.2, c₁.1, c₁.2, c₂.1, c₂.2, p₀.1, p₀.2, p₁.1, p₁.2, p₂.1, p₂.2,
        (List.nodup_map_iff Subtype.val_injective).mpr hnd,
        adj2_mp e1, adj2_mp e2, adj2_mp e3, adj2_mp e4, adj2_mp e5, adj2_mp e6⟩⟩

end FinHypergraph

private lemma poly_distinct6 {α αΓ : Type} {ea : α → List αΓ}
    {v₀ v₁ v₂ v₃ v₄ v₅ : α → ℕ}
    (h₀ : ComputableInPolyTime ea unaryUnit v₀) (h₁ : ComputableInPolyTime ea unaryUnit v₁)
    (h₂ : ComputableInPolyTime ea unaryUnit v₂) (h₃ : ComputableInPolyTime ea unaryUnit v₃)
    (h₄ : ComputableInPolyTime ea unaryUnit v₄) (h₅ : ComputableInPolyTime ea unaryUnit v₅) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ FinHypergraph.distinct6 (v₀ x) (v₁ x) (v₂ x) (v₃ x) (v₄ x) (v₅ x)) :=
  ((poly_ne_unary h₀ h₁).and (poly_ne_unary h₀ h₂) |>.and (poly_ne_unary h₀ h₃)
    |>.and (poly_ne_unary h₀ h₄) |>.and (poly_ne_unary h₀ h₅) |>.and (poly_ne_unary h₁ h₂)
    |>.and (poly_ne_unary h₁ h₃) |>.and (poly_ne_unary h₁ h₄) |>.and (poly_ne_unary h₁ h₅)
    |>.and (poly_ne_unary h₂ h₃) |>.and (poly_ne_unary h₂ h₄) |>.and (poly_ne_unary h₂ h₅)
    |>.and (poly_ne_unary h₃ h₄) |>.and (poly_ne_unary h₃ h₅)
    |>.and (poly_ne_unary h₄ h₅)).of_eq fun x ↦ by rw [FinHypergraph.distinct6_def]

/-- Deciding `H.hasP3` is computable in polynomial time. -/
theorem finHypergraph_hasP3_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.hasP3 :=
  (poly_existsV3 (computableInPolyTime_id encodeFinHypergraph)
    (fun H a b c ↦ !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) &&
      H.adj2 a b && H.adj2 b c)
    fun hH ha hb hc ↦ (poly_ne_unary ha hb).and (poly_ne_unary hb hc)
      |>.and (poly_ne_unary ha hc) |>.and (poly_adj2 hH ha hb)
      |>.and (poly_adj2 hH hb hc)).of_eq fun H ↦ by rw [FinHypergraph.hasP3_def]; rfl

/-- Deciding `(H, y) ↦ H.hasP3Del y` is computable in polynomial time. -/
theorem finHypergraph_hasP3Del_poly :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph unaryUnit) encodeBool
      (fun p ↦ p.1.hasP3Del p.2) :=
  (poly_existsV3 (pfstU : ComputableInPolyTime _ encodeFinHypergraph Prod.fst)
    (fun p a b c ↦ !(decide (a = p.2)) && !(decide (b = p.2)) && !(decide (c = p.2)) &&
      !(decide (a = b)) && !(decide (b = c)) && !(decide (a = c)) &&
      p.1.adj2 a b && p.1.adj2 b c)
    fun hp ha hb hc ↦
      (poly_ne_unary ha (hp.comp psndU)).and (poly_ne_unary hb (hp.comp psndU))
        |>.and (poly_ne_unary hc (hp.comp psndU)) |>.and (poly_ne_unary ha hb)
        |>.and (poly_ne_unary hb hc) |>.and (poly_ne_unary ha hc)
        |>.and (poly_adj2 (hp.comp pfstU) ha hb) |>.and (poly_adj2 (hp.comp pfstU) hb hc)).of_eq
    fun p ↦ by rw [FinHypergraph.hasP3Del_def]

/-- Deciding `H.has2P3` is computable in polynomial time. -/
theorem finHypergraph_has2P3_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.has2P3 :=
  (poly_existsV6 (fun H a₁ b₁ c₁ a₂ b₂ c₂ ↦ FinHypergraph.distinct6 a₁ b₁ c₁ a₂ b₂ c₂ &&
      H.adj2 a₁ b₁ && H.adj2 b₁ c₁ && H.adj2 a₂ b₂ && H.adj2 b₂ c₂)
    fun hH h₀ h₁ h₂ h₃ h₄ h₅ ↦ (poly_distinct6 h₀ h₁ h₂ h₃ h₄ h₅).and (poly_adj2 hH h₀ h₁)
      |>.and (poly_adj2 hH h₁ h₂) |>.and (poly_adj2 hH h₃ h₄)
      |>.and (poly_adj2 hH h₄ h₅)).of_eq fun H ↦ by rw [FinHypergraph.has2P3_def]

/-- Deciding `H.hasC4` is computable in polynomial time. -/
theorem finHypergraph_hasC4_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.hasC4 :=
  (poly_existsV4 (fun H a b c d ↦ !(decide (a = b)) && !(decide (a = c)) && !(decide (a = d)) &&
      !(decide (b = c)) && !(decide (b = d)) && !(decide (c = d)) &&
      H.adj2 a b && H.adj2 b c && H.adj2 c d && H.adj2 d a)
    fun hH ha hb hc hd ↦ (poly_ne_unary ha hb).and (poly_ne_unary ha hc)
      |>.and (poly_ne_unary ha hd) |>.and (poly_ne_unary hb hc) |>.and (poly_ne_unary hb hd)
      |>.and (poly_ne_unary hc hd) |>.and (poly_adj2 hH ha hb) |>.and (poly_adj2 hH hb hc)
      |>.and (poly_adj2 hH hc hd) |>.and (poly_adj2 hH hd ha)).of_eq fun H ↦ by
    rw [FinHypergraph.hasC4_def]

/-- Deciding `H.has3Sunlet` is computable in polynomial time. -/
theorem finHypergraph_has3Sunlet_poly :
    ComputableInPolyTime encodeFinHypergraph encodeBool FinHypergraph.has3Sunlet :=
  (poly_existsV6 (fun H c₀ c₁ c₂ p₀ p₁ p₂ ↦ FinHypergraph.distinct6 c₀ c₁ c₂ p₀ p₁ p₂ &&
      H.adj2 c₀ c₁ && H.adj2 c₁ c₂ && H.adj2 c₂ c₀ &&
      H.adj2 c₀ p₀ && H.adj2 c₁ p₁ && H.adj2 c₂ p₂)
    fun hH h₀ h₁ h₂ h₃ h₄ h₅ ↦ (poly_distinct6 h₀ h₁ h₂ h₃ h₄ h₅).and (poly_adj2 hH h₀ h₁)
      |>.and (poly_adj2 hH h₁ h₂) |>.and (poly_adj2 hH h₂ h₀)
      |>.and (poly_adj2 hH h₀ h₃) |>.and (poly_adj2 hH h₁ h₄)
      |>.and (poly_adj2 hH h₂ h₅)).of_eq fun H ↦ by rw [FinHypergraph.has3Sunlet_def]

end SubgraphBridgeAndTests

section RankTwoComplexity

/-- Explicit polynomial-time decision algorithm computing the Avoider–Enforcer game outcome on
finite hypergraphs of rank at most `2`. -/
def decRank2Outcome (H : FinHypergraph) : Outcome :=
  if H.hasZeroEdge then .enforcer
  else if H.hasTwoOneEdges then .enforcer
  else if (List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y) then
    if (List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y && H.hasP3Del y) then .enforcer
    else .secondLast
  else if !(H.hasP3) then .avoider
  else if H.has2P3 || H.hasC4 || H.has3Sunlet then .enforcer else .secondLast
/-- Definitional unfolding of `decRank2Outcome`. -/
lemma decRank2Outcome_def (H : FinHypergraph) :
    decRank2Outcome H =
      (if H.hasZeroEdge then .enforcer
      else if H.hasTwoOneEdges then .enforcer
      else if (List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y) then
        if (List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y && H.hasP3Del y) then
          .enforcer
        else .secondLast
      else if !(H.hasP3) then .avoider
      else if H.has2P3 || H.hasC4 || H.has3Sunlet then .enforcer else .secondLast) := by rfl

private lemma ite_left_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_right_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Correctness of `decRank2Outcome` on every rank-2 `FinHypergraph`. -/
theorem decRank2Outcome_eq_outcome {H : FinHypergraph} (hb : H.toHypergraph.IsBounded 2) :
    decRank2Outcome H = outcome H.toHypergraph := by
  have hV := finite_vertexSet_toHypergraph H
  rw [decRank2Outcome_def]
  by_cases h0 : H.hasZeroEdge = true
  · rw [ite_left_of h0]
    exact (outcome_eq_enforcer_of_empty_mem hV
      ((FinHypergraph.hasZeroEdge_eq_true_iff H).mp h0)).symm
  have h0' : ∅ ∉ E(H.toHypergraph) := by simpa [FinHypergraph.hasZeroEdge_eq_true_iff] using h0
  rw [ite_right_of h0]
  by_cases h2 : H.hasTwoOneEdges = true
  · rw [ite_left_of h2]
    obtain ⟨y, z, hyz, hy, hz⟩ := (FinHypergraph.hasTwoOneEdges_eq_true_iff H).mp h2
    exact (outcome_eq_enforcer_of_two_one_edges hV hyz hy hz).symm
  have h2' (y : ℕ) (hy : ({y} : Set ℕ) ∈ E(H.toHypergraph)) (z : ℕ)
      (hz : ({z} : Set ℕ) ∈ E(H.toHypergraph)) : z = y := by
    by_contra hzy; exact h2 ((FinHypergraph.hasTwoOneEdges_eq_true_iff H).mpr ⟨z, y, hzy, hz, hy⟩)
  rw [ite_right_of h2]
  by_cases h1 : ((List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y)) = true
  · rw [ite_left_of h1]
    obtain ⟨y₀, _, hy₀b⟩ := List.any_eq_true.mp h1
    have hy₀ := (FinHypergraph.hasOneEdgeAt_eq_true_iff H y₀).mp hy₀b
    by_cases hp3d :
        ((List.range H.numVertices).any (fun y ↦ H.hasOneEdgeAt y && H.hasP3Del y)) = true
    · rw [ite_left_of hp3d]
      obtain ⟨y₁, _, hy₁a⟩ := List.any_eq_true.mp hp3d; rw [Bool.and_eq_true] at hy₁a
      have hy₁ := (FinHypergraph.hasOneEdgeAt_eq_true_iff H y₁).mp hy₁a.1
      exact ((outcome_unique_one_edge_eq_enforcer_iff hV hb h0' hy₁ (h2' y₁ hy₁)).mpr
        ((FinHypergraph.hasP3Del_eq_true_iff H y₁).mp hy₁a.2)).symm
    · rw [ite_right_of hp3d]
      have hy₀V := H.toHypergraph.mem_vertexSet_of_mem_edgeSet hy₀ (Set.mem_singleton y₀)
      refine ((outcome_unique_one_edge_eq_secondLast_iff hV hb h0' hy₀ (h2' y₀ hy₀)).mpr
        fun hp3 ↦ hp3d <| List.any_eq_true.mpr ⟨y₀, List.mem_range.mpr hy₀V, ?_⟩).symm
      simp [hy₀b, (FinHypergraph.hasP3Del_eq_true_iff H y₀).mpr hp3]
  rw [ite_right_of h1]
  have hno1 (y : ℕ) (hy : ({y} : Set ℕ) ∈ E(H.toHypergraph)) : False := h1 <|
    List.any_eq_true.mpr ⟨y, List.mem_range.mpr
      (H.toHypergraph.mem_vertexSet_of_mem_edgeSet hy (Set.mem_singleton y)),
      (FinHypergraph.hasOneEdgeAt_eq_true_iff H y).mpr hy⟩
  by_cases hp3 : H.hasP3 = true
  · rw [ite_right_of (by simp [hp3])]
    by_cases hforb : (H.has2P3 || H.hasC4 || H.has3Sunlet) = true
    · rw [ite_left_of hforb]; simp only [Bool.or_eq_true] at hforb
      refine ((outcome_rank2_eq_enforcer_iff hV hb).mpr
        (Or.inr (Or.inr (Or.inr ⟨hno1, ?_⟩)))).symm
      rcases hforb with (h2p3 | hc4) | hsun
      · exact Or.inl ((FinHypergraph.has2P3_eq_true_iff H).mp h2p3)
      · exact Or.inr (Or.inl ((FinHypergraph.hasC4_eq_true_iff H).mp hc4))
      · exact Or.inr (Or.inr ((FinHypergraph.has3Sunlet_eq_true_iff H).mp hsun))
    · rw [ite_right_of hforb]; simp only [Bool.or_eq_true, not_or] at hforb
      exact ((outcome_rank2_eq_secondLast_iff hV hb).mpr ⟨h0', Or.inl ⟨hno1,
        (FinHypergraph.hasP3_eq_true_iff H).mp hp3,
        by simpa [FinHypergraph.has2P3_eq_true_iff] using hforb.1.1,
        by simpa [FinHypergraph.hasC4_eq_true_iff] using hforb.1.2,
        by simpa [FinHypergraph.has3Sunlet_eq_true_iff] using hforb.2⟩⟩).symm
  · rw [ite_left_of (by simp [hp3])]
    exact ((outcome_rank2_eq_avoider_iff hV hb).mpr
      ⟨h0', hno1, by simpa [FinHypergraph.hasP3_eq_true_iff] using hp3⟩).symm

/-- `decRank2Outcome : FinHypergraph → Outcome` is computable in polynomial time. -/
theorem decRank2Outcome_poly :
    ComputableInPolyTime encodeFinHypergraph encodeOutcome decRank2Outcome := by
  have hcE := pconst (ea := encodeFinHypergraph) (eb := encodeOutcome) Outcome.enforcer
  have hcSL := pconst (ea := encodeFinHypergraph) (eb := encodeOutcome) Outcome.secondLast
  have hcA := pconst (ea := encodeFinHypergraph) (eb := encodeOutcome) Outcome.avoider
  have hbranch1 := ComputableInPolyTime.ite
    (finHypergraph_numVertices_poly.exists_lt finHypergraph_hasOneEdgeAt_poly)
    (ComputableInPolyTime.ite (finHypergraph_numVertices_poly.exists_lt
      (finHypergraph_hasOneEdgeAt_poly.and finHypergraph_hasP3Del_poly)) hcE hcSL)
    (ComputableInPolyTime.ite finHypergraph_hasP3_poly.not hcA (ComputableInPolyTime.ite
      (finHypergraph_has2P3_poly.or finHypergraph_hasC4_poly |>.or
        finHypergraph_has3Sunlet_poly) hcE hcSL))
  exact (ComputableInPolyTime.ite finHypergraph_hasZeroEdge_poly hcE
    (ComputableInPolyTime.ite finHypergraph_hasTwoOneEdges_poly hcE hbranch1)).of_eq fun H ↦ by
    rw [decRank2Outcome_def]

/-- Corollary `\ref{coro:graphs}` (function form): computing `outcome H.1.toHypergraph` on
rank-2 finite hypergraphs `{H : FinHypergraph // H.toHypergraph.IsBounded 2}` is in `FP`. -/
theorem coro_graphs_computableInPolyTime :
    ComputableInPolyTime (encodeFinHypergraph ∘ Subtype.val) encodeOutcome
      (fun H : {H : FinHypergraph // H.toHypergraph.IsBounded 2} ↦ outcome H.1.toHypergraph) := by
  have hval : ComputableInPolyTime (encodeFinHypergraph ∘ Subtype.val) encodeFinHypergraph
      (Subtype.val : {H : FinHypergraph // H.toHypergraph.IsBounded 2} → FinHypergraph) :=
    (computableInPolyTime_id (id : List (Unit ⊕ (Unit ⊕ Bool)) → _)).reencode fun _ ↦ rfl
  exact (hval.comp decRank2Outcome_poly).of_eq fun H ↦ decRank2Outcome_eq_outcome H.2

private lemma encodeOutcome_poly :
    ComputableInPolyTime encodeOutcome (id : List Bool → List Bool) encodeOutcome :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma outcome_isAvoider_poly :
    ComputableInPolyTime encodeOutcome encodeBool (fun o ↦ decide (o = .avoider)) :=
  (encodeOutcome_poly.comp computableInPolyTime_list_headD).not.of_eq fun
    | .avoider | .secondLast | .enforcer => rfl
private lemma outcome_isEnforcer_poly :
    ComputableInPolyTime encodeOutcome encodeBool (fun o ↦ decide (o = .enforcer)) :=
  ((encodeOutcome_poly.comp computableInPolyTime_list_tail).comp
    computableInPolyTime_list_headD).of_eq fun | .avoider | .secondLast | .enforcer => rfl
private lemma outcome_isSecondLast_poly :
    ComputableInPolyTime encodeOutcome encodeBool (fun o ↦ decide (o = .secondLast)) :=
  ((encodeOutcome_poly.comp computableInPolyTime_list_headD).and
    ((encodeOutcome_poly.comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_headD).not).of_eq fun
    | .avoider | .secondLast | .enforcer => rfl

private lemma coro_graphs_inP_of (o : Outcome)
    (ho : ComputableInPolyTime encodeOutcome encodeBool (fun x ↦ decide (x = o))) :
    InP encodeFinHypergraph
      {H : FinHypergraph | H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = o} := by
  refine inP_iff.mpr ⟨fun H ↦ H.isBoundedBool 2 && decide (decRank2Outcome H = o), fun H ↦ ?_,
    (finHypergraph_isBounded_poly 2).and (decRank2Outcome_poly.comp ho)⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
    FinHypergraph.isBoundedBool_eq_true_iff]
  exact ⟨fun ⟨hb, ho'⟩ ↦ ⟨hb, (decRank2Outcome_eq_outcome hb).trans ho'⟩,
    fun ⟨hb, hd⟩ ↦ ⟨hb, (decRank2Outcome_eq_outcome hb).symm.trans hd⟩⟩

private lemma coro_graphs_inP_subtype_of (o : Outcome)
    (ho : ComputableInPolyTime encodeOutcome encodeBool (fun x ↦ decide (x = o))) :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {H : {H : FinHypergraph // H.toHypergraph.IsBounded 2} | outcome H.1.toHypergraph = o} :=
  inP_iff.mpr ⟨fun H ↦ decide (outcome H.1.toHypergraph = o), fun H ↦ by
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq],
    coro_graphs_computableInPolyTime.comp ho⟩

/-- Corollary `\ref{coro:graphs}` (`.avoider` decision language in `InP`). -/
theorem coro_graphs_inP_avoider :
    InP encodeFinHypergraph
      {H : FinHypergraph | H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .avoider} :=
  coro_graphs_inP_of .avoider outcome_isAvoider_poly

/-- Corollary `\ref{coro:graphs}` (`.secondLast` decision language in `InP`). -/
theorem coro_graphs_inP_secondLast :
    InP encodeFinHypergraph
      {H : FinHypergraph | H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .secondLast} :=
  coro_graphs_inP_of .secondLast outcome_isSecondLast_poly

/-- Corollary `\ref{coro:graphs}` (`.enforcer` decision language in `InP`). -/
theorem coro_graphs_inP_enforcer :
    InP encodeFinHypergraph
      {H : FinHypergraph | H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .enforcer} :=
  coro_graphs_inP_of .enforcer outcome_isEnforcer_poly

/-- Corollary `\ref{coro:graphs}` (subtype `.avoider` decision language in `InP`). -/
theorem coro_graphs_inP_subtype_avoider :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {H : {H : FinHypergraph // H.toHypergraph.IsBounded 2} |
        outcome H.1.toHypergraph = .avoider} :=
  coro_graphs_inP_subtype_of .avoider outcome_isAvoider_poly

/-- Corollary `\ref{coro:graphs}` (subtype `.secondLast` decision language in `InP`). -/
theorem coro_graphs_inP_subtype_secondLast :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {H : {H : FinHypergraph // H.toHypergraph.IsBounded 2} |
        outcome H.1.toHypergraph = .secondLast} :=
  coro_graphs_inP_subtype_of .secondLast outcome_isSecondLast_poly

/-- Corollary `\ref{coro:graphs}` (subtype `.enforcer` decision language in `InP`). -/
theorem coro_graphs_inP_subtype_enforcer :
    InP (encodeFinHypergraph ∘ Subtype.val)
      {H : {H : FinHypergraph // H.toHypergraph.IsBounded 2} |
        outcome H.1.toHypergraph = .enforcer} :=
  coro_graphs_inP_subtype_of .enforcer outcome_isEnforcer_poly

/-- Non-vacuity witness: all three outcome classes (`.avoider`, `.secondLast`, `.enforcer`) are
inhabited by genuine rank-2 `FinHypergraph` instances (`P_2`, a single `1`-edge, and two
`1`-edges). -/
theorem exists_finHypergraph_outcome_witnesses :
    (∃ H : FinHypergraph, H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .avoider) ∧
    (∃ H : FinHypergraph, H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .secondLast) ∧
    (∃ H : FinHypergraph, H.toHypergraph.IsBounded 2 ∧ outcome H.toHypergraph = .enforcer) := by
  let hA : FinHypergraph := ⟨2, 1, [true, true], rfl⟩
  let hSL : FinHypergraph := ⟨1, 1, [true], rfl⟩
  let hE : FinHypergraph := ⟨2, 2, [true, false, false, true], rfl⟩
  have hbA := (FinHypergraph.isBoundedBool_eq_true_iff 2 hA).mp rfl
  have hbSL := (FinHypergraph.isBoundedBool_eq_true_iff 2 hSL).mp rfl
  have hbE := (FinHypergraph.isBoundedBool_eq_true_iff 2 hE).mp rfl
  exact ⟨⟨hA, hbA, (decRank2Outcome_eq_outcome hbA).symm.trans rfl⟩,
    ⟨hSL, hbSL, (decRank2Outcome_eq_outcome hbSL).symm.trans rfl⟩,
    ⟨hE, hbE, (decRank2Outcome_eq_outcome hbE).symm.trans rfl⟩⟩

end RankTwoComplexity

end Papers.arxiv_2503_21672
