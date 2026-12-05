module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2504_15126.DigraphExamples

/-!
# Path Configuration Spaces and Path Independence Complexes for Digraphs

This module formalizes Section 4.1 (`\label{ssa-4.1}`, Definitions 9–11, Lemma 4.1,
Corollaries 4.2–4.3, Examples 4.4–4.6, Propositions 4.7 and 4.9, and Corollaries 4.8 and 4.10)
of Shiquan Ren, *Topological persistence of configuration spaces and independence complexes for
digraphs* (`arXiv:2504.15126`), under standard Lean axioms:

1. **Independent elementary paths and path configuration spaces**: `IsIndepElemPath`,
   `IsGraphIndepElemPath`, automatic regularity, reversal symmetry, `digraphPathConfSpace`,
   `graphPathConfSpace`, isometric `ℤ₂`-actions, and `ℤ₂`-equivariant double-filtrations.
2. **Path independence sets and automorphism groups**: `digraphPathIndepSet`, `graphPathIndepSet`,
   non-downward-closed vertex-support witnesses, `digraphPathIndepAut`, `graphPathIndepAut`, unit
   group equivalences, double-filtrations, and canonical homomorphisms from `(di)graph`
   automorphism groups.
3. **Line, zigzag, integer lattice, and cyclic examples**: `latticeDigraph`, `latticeGraph`, exact
   `L¹` and directed lattice distances, coordinate-insertion embeddings `latticeInsertMorphism`,
   and explicit characterizations and sharpness witnesses for `lineDigraph`, `zigzagDigraph`,
   `latticeDigraph`, and `cyclicDigraph`.
4. **Underlying-graph persistence and geodesic functoriality**: persistent `ℤ₂`-equivariant
   inclusions between digraph and underlying-graph path spaces, commuting `ℤ₂`-quotient squares,
   and double-persistent functoriality along strong totally geodesic immersions and embeddings.

## Main declarations

- `Papers.«arxiv-2504.15126».IsIndepElemPath`, `Papers.«arxiv-2504.15126».IsGraphIndepElemPath`,
  `Papers.«arxiv-2504.15126».digraphPathConfSpace`, `Papers.«arxiv-2504.15126».graphPathConfSpace`
- `Papers.«arxiv-2504.15126».digraphPathIndepSet`, `Papers.«arxiv-2504.15126».graphPathIndepSet`,
  `Papers.«arxiv-2504.15126».digraphPathIndepAut`, `Papers.«arxiv-2504.15126».graphPathIndepAut`,
  `Papers.«arxiv-2504.15126».digraphAutToPathIndepAut`,
  `Papers.«arxiv-2504.15126».graphAutToPathIndepAut`
- `Papers.«arxiv-2504.15126».latticeDigraph`, `Papers.«arxiv-2504.15126».latticeGraph`,
  `Papers.«arxiv-2504.15126».edist_latticeGraph`, `Papers.«arxiv-2504.15126».edist_latticeDigraph`,
  `Papers.«arxiv-2504.15126».latticeInsertMorphism`
- `Papers.«arxiv-2504.15126».graphToDigraphPathConfIncl`,
  `Papers.«arxiv-2504.15126».digraphToGraphPathConfIncl`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.pathConfMapImmersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.pathConfMapEmbedding`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - `\label{def-250326}`, `\label{def-path-conf-12}`, `\label{eq-250902-1}`, `\label{le-25apr1}`:
    `IsIndepElemPath`, `IsGraphIndepElemPath`, `digraphPathConfSpace`, `graphPathConfSpace`,
    `instMulActionDigraphPathConfSpace`, `instMulActionGraphPathConfSpace`,
    `digraphPathConfInclLeft`, `digraphPathConfInclRight`.
  - `\label{def-25apr-5}`, `\label{eq-may-7.a2}`, `\label{co-25apr-2}`, `\label{pr-05-23-7}`:
    `digraphPathIndepSet`, `graphPathIndepSet`, `digraphPathIndepSet_not_face_closed`,
    `digraphPathIndepAut`, `graphPathIndepAut`, `digraphPathIndepInclLeft`,
    `digraphPathIndepInclRight`, `digraphAutToPathIndepAut`, `graphAutToPathIndepAut`.
  - `\label{ex-97.a0}`, `\label{ex-97.a1}`, `\label{ex-97.a2}`:
    `isIndepElemPath_lineDigraph_iff`, `digraphPathIndepSet_lineDigraph_top`,
    `digraphPathConfSpace_zigzagDigraph_succ_succ_eq_empty`,
    `isIndepElemPath_zigzagDigraph_top_iff`, `latticeDigraph`, `latticeGraph`,
    `edist_latticeGraph`, `edist_latticeDigraph`, `latticeInsertMorphism`,
    `digraphPathConfSpace_cyclicDigraph_succ_succ_eq_empty`, `cyclicFourAlternatingPath_mem`.
  - `\label{le-97.08.b}`, `\label{eq-diag-path.1}`, `\label{eq-diag-path.2}`,
    `\label{pr-path.v1}`, `\label{le-path.a1q}`, `\label{co-path-conf-1}`:
    `graphToDigraphPathConfIncl`, `digraphToGraphPathConfIncl`,
    `graphToDigraphUnorderedPathConfMap`, `digraphToGraphUnorderedPathConfMap`,
    `graphToDigraphPathIndepIncl`, `digraphToGraphPathIndepIncl`,
    `DigraphMorphism.pathConfMapImmersion`, `DigraphMorphism.pathConfMapEmbedding`,
    `DigraphMorphism.pathIndepMapImmersion`, `DigraphMorphism.pathIndepMapEmbedding`.
-/

public section

namespace Papers.arxiv_2504_15126

open Function

/-! ### 1. Independent Elementary Paths, Path Configuration Spaces, and `ℤ₂`-Filtration -/

section PathConfSpaces
variable {V : Type*}

/-- An elementary `q`-path `γ` on `V` is independent on a digraph `D` with constraint interval
`(n / 2, m / 2]` if every step has `symmEdist` strictly above `n` and at most `m`. -/
def IsIndepElemPath (D : Digraph V) (n : ℕ) (m : ℕ∞) {q : ℕ} (γ : ElementaryPath V q) : Prop :=
  ∀ j : Fin q,
    (n : ℕ∞) < symmEdist D (γ j.castSucc) (γ j.succ) ∧ symmEdist D (γ j.castSucc) (γ j.succ) ≤ m
lemma isIndepElemPath_def (D : Digraph V) (n : ℕ) (m : ℕ∞) {q : ℕ} (γ : ElementaryPath V q) :
    IsIndepElemPath D n m γ = ∀ j : Fin q,
      (n : ℕ∞) < symmEdist D (γ j.castSucc) (γ j.succ) ∧
        symmEdist D (γ j.castSucc) (γ j.succ) ≤ m := by rfl
@[simp, grind =] theorem isIndepElemPath_iff {D : Digraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} :
    IsIndepElemPath D n m γ ↔ ∀ j : Fin q,
      (n : ℕ∞) < symmEdist D (γ j.castSucc) (γ j.succ) ∧
        symmEdist D (γ j.castSucc) (γ j.succ) ≤ m := by rfl

/-- An elementary `q`-path `γ` on `V` is independent on a simple graph `G` with constraint interval
`(n / 2, m / 2]` if every step has `G.edist` strictly above `n` and at most `m`. -/
def IsGraphIndepElemPath (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) {q : ℕ}
    (γ : ElementaryPath V q) : Prop :=
  ∀ j : Fin q,
    (n : ℕ∞) < G.edist (γ j.castSucc) (γ j.succ) ∧ G.edist (γ j.castSucc) (γ j.succ) ≤ m
lemma isGraphIndepElemPath_def (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) {q : ℕ}
    (γ : ElementaryPath V q) :
    IsGraphIndepElemPath G n m γ = ∀ j : Fin q,
      (n : ℕ∞) < G.edist (γ j.castSucc) (γ j.succ) ∧ G.edist (γ j.castSucc) (γ j.succ) ≤ m := by
  rfl
@[simp, grind =] theorem isGraphIndepElemPath_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} :
    IsGraphIndepElemPath G n m γ ↔ ∀ j : Fin q,
      (n : ℕ∞) < G.edist (γ j.castSucc) (γ j.succ) ∧
        G.edist (γ j.castSucc) (γ j.succ) ≤ m := by rfl

theorem isIndepElemPath_toDigraph_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} :
    IsIndepElemPath G.toDigraph n m γ ↔ IsGraphIndepElemPath G n m γ := by simp

theorem isIndepElemPath_zero (D : Digraph V) (n : ℕ) (m : ℕ∞) (γ : ElementaryPath V 0) :
    IsIndepElemPath D n m γ := fun j ↦ Fin.elim0 j
theorem isGraphIndepElemPath_zero (G : SimpleGraph V) (n : ℕ) (m : ℕ∞)
    (γ : ElementaryPath V 0) : IsGraphIndepElemPath G n m γ := fun j ↦ Fin.elim0 j

/-- Every independent elementary path on a digraph is automatically regular. -/
theorem IsIndepElemPath.isRegularElemPath {D : Digraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} (hγ : IsIndepElemPath D n m γ) : IsRegularElemPath γ := by
  rw [isRegularElemPath_iff]; intro j heq
  have hlt := (hγ j).1; rw [heq, symmEdist_self] at hlt; exact not_lt_zero hlt

/-- Every independent elementary path on a simple graph is automatically regular. -/
theorem IsGraphIndepElemPath.isRegularElemPath {G : SimpleGraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} (hγ : IsGraphIndepElemPath G n m γ) : IsRegularElemPath γ :=
  (isIndepElemPath_toDigraph_iff.mpr hγ).isRegularElemPath

theorem isIndepElemPath_comp_rev_iff {D : Digraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} :
    IsIndepElemPath D n m (γ ∘ Fin.rev) ↔ IsIndepElemPath D n m γ := by
  have hfwd : ∀ {η : ElementaryPath V q}, IsIndepElemPath D n m η →
      IsIndepElemPath D n m (η ∘ Fin.rev) := fun hη j ↦ by
    simpa only [comp_apply, Fin.rev_castSucc, Fin.rev_succ, symmEdist_comm] using hη j.rev
  exact ⟨fun h ↦ by simpa [Function.comp_def] using hfwd h, hfwd⟩

theorem isGraphIndepElemPath_comp_rev_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞} {q : ℕ}
    {γ : ElementaryPath V q} :
    IsGraphIndepElemPath G n m (γ ∘ Fin.rev) ↔ IsGraphIndepElemPath G n m γ := by
  rw [← isIndepElemPath_toDigraph_iff, isIndepElemPath_comp_rev_iff, isIndepElemPath_toDigraph_iff]

/-- Ordered `k`-th path configuration space of a digraph `D` with constraint interval
`(n / 2, m / 2]`. -/
def digraphPathConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) : Set (Fin k → V) :=
  {v | ∀ i j : Fin k, i.val + 1 = j.val →
    (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m}
lemma digraphPathConfSpace_def (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    digraphPathConfSpace D k n m = {v | ∀ i j : Fin k, i.val + 1 = j.val →
      (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m} := by rfl
@[simp, grind =] theorem mem_digraphPathConfSpace_iff {D : Digraph V} {k n : ℕ} {m : ℕ∞}
    {v : Fin k → V} :
    v ∈ digraphPathConfSpace D k n m ↔ ∀ i j : Fin k, i.val + 1 = j.val →
      (n : ℕ∞) < symmEdist D (v i) (v j) ∧ symmEdist D (v i) (v j) ≤ m := by rfl

/-- Ordered `k`-th path configuration space of a simple graph `G` with constraint interval
`(n / 2, m / 2]`. -/
def graphPathConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) : Set (Fin k → V) :=
  {v | ∀ i j : Fin k, i.val + 1 = j.val →
    (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m}
lemma graphPathConfSpace_def (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    graphPathConfSpace G k n m = {v | ∀ i j : Fin k, i.val + 1 = j.val →
      (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m} := by rfl
@[simp, grind =] theorem mem_graphPathConfSpace_iff {G : SimpleGraph V} {k n : ℕ} {m : ℕ∞}
    {v : Fin k → V} :
    v ∈ graphPathConfSpace G k n m ↔ ∀ i j : Fin k, i.val + 1 = j.val →
      (n : ℕ∞) < G.edist (v i) (v j) ∧ G.edist (v i) (v j) ≤ m := by rfl

@[simp] theorem digraphPathConfSpace_toDigraph (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    digraphPathConfSpace G.toDigraph k n m = graphPathConfSpace G k n m := by ext v; simp

theorem mem_digraphPathConfSpace_succ_iff {D : Digraph V} {q n : ℕ} {m : ℕ∞}
    {γ : ElementaryPath V q} :
    γ ∈ digraphPathConfSpace D (q + 1) n m ↔ IsIndepElemPath D n m γ := by
  rw [mem_digraphPathConfSpace_iff, isIndepElemPath_iff]
  refine ⟨fun h j ↦ h j.castSucc j.succ rfl, fun h i j hij ↦ ?_⟩
  let r : Fin q := ⟨i.val, by omega⟩
  exact (Fin.ext rfl : r.castSucc = i) ▸ (Fin.ext hij : r.succ = j) ▸ h r

theorem mem_graphPathConfSpace_succ_iff {G : SimpleGraph V} {q n : ℕ} {m : ℕ∞}
    {γ : ElementaryPath V q} :
    γ ∈ graphPathConfSpace G (q + 1) n m ↔ IsGraphIndepElemPath G n m γ := by
  rw [← digraphPathConfSpace_toDigraph, mem_digraphPathConfSpace_succ_iff,
    isIndepElemPath_toDigraph_iff]

theorem comp_rev_mem_digraphPathConfSpace_iff {D : Digraph V} {k n : ℕ} {m : ℕ∞}
    {v : Fin k → V} :
    v ∘ Fin.rev ∈ digraphPathConfSpace D k n m ↔ v ∈ digraphPathConfSpace D k n m := by
  have hfwd : ∀ {w : Fin k → V}, w ∈ digraphPathConfSpace D k n m →
      w ∘ Fin.rev ∈ digraphPathConfSpace D k n m := fun hw i j hij ↦ by
    have hrev : (Fin.rev j).val + 1 = (Fin.rev i).val := by simp only [Fin.val_rev]; omega
    simpa only [comp_apply, symmEdist_comm] using hw j.rev i.rev hrev
  exact ⟨fun h ↦ by simpa [Function.comp_def] using hfwd h, hfwd⟩

theorem comp_rev_mem_graphPathConfSpace_iff {G : SimpleGraph V} {k n : ℕ} {m : ℕ∞}
    {v : Fin k → V} :
    v ∘ Fin.rev ∈ graphPathConfSpace G k n m ↔ v ∈ graphPathConfSpace G k n m := by
  rw [← digraphPathConfSpace_toDigraph, comp_rev_mem_digraphPathConfSpace_iff,
    digraphPathConfSpace_toDigraph]

/-- Canonical `ℤ₂`-action on `Fin k → V` reversing coordinates under the nontrivial element. -/
def tupleRevAct {k : ℕ} (g : Multiplicative (ZMod 2)) (v : Fin k → V) : Fin k → V :=
  if Multiplicative.toAdd g = 0 then v else v ∘ Fin.rev
lemma tupleRevAct_def {k : ℕ} (g : Multiplicative (ZMod 2)) (v : Fin k → V) :
    tupleRevAct g v = if Multiplicative.toAdd g = 0 then v else v ∘ Fin.rev := by rfl

@[simp] theorem tupleRevAct_one {k : ℕ} (v : Fin k → V) : tupleRevAct 1 v = v := by rfl
@[simp] theorem tupleRevAct_ofAdd_one {k : ℕ} (v : Fin k → V) :
    tupleRevAct (Multiplicative.ofAdd 1) v = v ∘ Fin.rev := by rfl

theorem tupleRevAct_mul {k : ℕ} (g h : Multiplicative (ZMod 2)) (v : Fin k → V) :
    tupleRevAct (g * h) v = tupleRevAct g (tupleRevAct h v) := by
  rw [← ofAdd_toAdd g, ← ofAdd_toAdd h]
  generalize Multiplicative.toAdd g = a, Multiplicative.toAdd h = b
  simp only [tupleRevAct_def, toAdd_mul, toAdd_ofAdd]
  fin_cases a <;> fin_cases b
  · rfl
  · rfl
  · rfl
  · exact funext fun i ↦ congrArg v i.rev_rev.symm

@[simp] theorem comp_tupleRevAct {V' : Type*} {k : ℕ} (f : V → V') (g : Multiplicative (ZMod 2))
    (v : Fin k → V) : f ∘ tupleRevAct g v = tupleRevAct g (f ∘ v) := by
  by_cases hg : Multiplicative.toAdd g = 0 <;> simp [tupleRevAct_def, hg, Function.comp_assoc]

@[simp] theorem digraphTupleEdist_tupleRevAct (D : Digraph V) {k : ℕ}
    (g : Multiplicative (ZMod 2)) (u v : Fin k → V) :
    digraphTupleEdist D (tupleRevAct g u) (tupleRevAct g v) = digraphTupleEdist D u v := by
  by_cases hg : Multiplicative.toAdd g = 0 <;> simp [tupleRevAct_def, hg]

@[simp] theorem graphTupleEdist_tupleRevAct (G : SimpleGraph V) {k : ℕ}
    (g : Multiplicative (ZMod 2)) (u v : Fin k → V) :
    graphTupleEdist G (tupleRevAct g u) (tupleRevAct g v) = graphTupleEdist G u v := by
  by_cases hg : Multiplicative.toAdd g = 0 <;> simp [tupleRevAct_def, hg]

theorem tupleRevAct_mem_digraphPathConfSpace_iff {D : Digraph V} {k n : ℕ} {m : ℕ∞}
    (g : Multiplicative (ZMod 2)) {v : Fin k → V} :
    tupleRevAct g v ∈ digraphPathConfSpace D k n m ↔ v ∈ digraphPathConfSpace D k n m := by
  by_cases hg : Multiplicative.toAdd g = 0
  · rw [show tupleRevAct g v = v by simp [tupleRevAct_def, hg]]
  · rw [show tupleRevAct g v = v ∘ Fin.rev by simp [tupleRevAct_def, hg],
      comp_rev_mem_digraphPathConfSpace_iff]

theorem tupleRevAct_mem_graphPathConfSpace_iff {G : SimpleGraph V} {k n : ℕ} {m : ℕ∞}
    (g : Multiplicative (ZMod 2)) {v : Fin k → V} :
    tupleRevAct g v ∈ graphPathConfSpace G k n m ↔ v ∈ graphPathConfSpace G k n m := by
  rw [← digraphPathConfSpace_toDigraph, tupleRevAct_mem_digraphPathConfSpace_iff,
    digraphPathConfSpace_toDigraph]

/-- Coordinate-reversing `ℤ₂`-action on `digraphPathConfSpace D k n m`. -/
instance instMulActionDigraphPathConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    MulAction (Multiplicative (ZMod 2)) (digraphPathConfSpace D k n m) where
  smul g x := ⟨tupleRevAct g x.1, (tupleRevAct_mem_digraphPathConfSpace_iff g).mpr x.2⟩
  one_smul x := Subtype.ext (tupleRevAct_one x.1)
  mul_smul g h x := Subtype.ext (tupleRevAct_mul g h x.1)

@[simp] theorem val_smul_digraphPathConfSpace {D : Digraph V} {k n : ℕ} {m : ℕ∞}
    (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k n m) :
    (g • x).1 = tupleRevAct g x.1 := by rfl

/-- Coordinate-reversing `ℤ₂`-action on `graphPathConfSpace G k n m`. -/
instance instMulActionGraphPathConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    MulAction (Multiplicative (ZMod 2)) (graphPathConfSpace G k n m) where
  smul g x := ⟨tupleRevAct g x.1, (tupleRevAct_mem_graphPathConfSpace_iff g).mpr x.2⟩
  one_smul x := Subtype.ext (tupleRevAct_one x.1)
  mul_smul g h x := Subtype.ext (tupleRevAct_mul g h x.1)

@[simp] theorem val_smul_graphPathConfSpace {G : SimpleGraph V} {k n : ℕ} {m : ℕ∞}
    (g : Multiplicative (ZMod 2)) (x : graphPathConfSpace G k n m) :
    (g • x).1 = tupleRevAct g x.1 := by rfl

/-- The `ℤ₂`-action on `digraphPathConfSpace` and `graphPathConfSpace` preserves tuple distances.
-/
theorem tupleEdist_smul_pathConfSpace {D : Digraph V} {G : SimpleGraph V} {k n : ℕ} {m : ℕ∞}
    (g : Multiplicative (ZMod 2)) (x y : digraphPathConfSpace D k n m)
    (u v : graphPathConfSpace G k n m) :
    digraphTupleEdist D (g • x).1 (g • y).1 = digraphTupleEdist D x.1 y.1 ∧
      graphTupleEdist G (g • u).1 (g • v).1 = graphTupleEdist G u.1 v.1 :=
  ⟨digraphTupleEdist_tupleRevAct D g x.1 y.1, graphTupleEdist_tupleRevAct G g u.1 v.1⟩

theorem digraphPathConfSpace_anti_left {D : Digraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    digraphPathConfSpace D k n₂ m ⊆ digraphPathConfSpace D k n₁ m :=
  fun _ hv i j hij ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (hv i j hij).1, (hv i j hij).2⟩

theorem digraphPathConfSpace_mono_right {D : Digraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathConfSpace D k n m₁ ⊆ digraphPathConfSpace D k n m₂ :=
  fun _ hv i j hij ↦ ⟨(hv i j hij).1, (hv i j hij).2.trans hm⟩

theorem graphPathConfSpace_anti_left {G : SimpleGraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    graphPathConfSpace G k n₂ m ⊆ graphPathConfSpace G k n₁ m :=
  fun _ hv i j hij ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (hv i j hij).1, (hv i j hij).2⟩

theorem graphPathConfSpace_mono_right {G : SimpleGraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    graphPathConfSpace G k n m₁ ⊆ graphPathConfSpace G k n m₂ :=
  fun _ hv i j hij ↦ ⟨(hv i j hij).1, (hv i j hij).2.trans hm⟩

/-- Contravariant lower-threshold inclusion on `digraphPathConfSpace`. -/
def digraphPathConfInclLeft {D : Digraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    digraphPathConfSpace D k n₂ m → digraphPathConfSpace D k n₁ m :=
  Set.inclusion (digraphPathConfSpace_anti_left hn)

/-- Covariant upper-threshold inclusion on `digraphPathConfSpace`. -/
def digraphPathConfInclRight {D : Digraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathConfSpace D k n m₁ → digraphPathConfSpace D k n m₂ :=
  Set.inclusion (digraphPathConfSpace_mono_right hm)

/-- Contravariant lower-threshold inclusion on `graphPathConfSpace`. -/
def graphPathConfInclLeft {G : SimpleGraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    graphPathConfSpace G k n₂ m → graphPathConfSpace G k n₁ m :=
  Set.inclusion (graphPathConfSpace_anti_left hn)

/-- Covariant upper-threshold inclusion on `graphPathConfSpace`. -/
def graphPathConfInclRight {G : SimpleGraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    graphPathConfSpace G k n m₁ → graphPathConfSpace G k n m₂ :=
  Set.inclusion (graphPathConfSpace_mono_right hm)

@[simp] theorem val_digraphPathConfInclLeft {D : Digraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂)
    (x : digraphPathConfSpace D k n₂ m) : (digraphPathConfInclLeft hn x).1 = x.1 := by rfl
@[simp] theorem val_digraphPathConfInclRight {D : Digraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂)
    (x : digraphPathConfSpace D k n m₁) : (digraphPathConfInclRight hm x).1 = x.1 := by rfl
@[simp] theorem val_graphPathConfInclLeft {G : SimpleGraph V} {k n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂)
    (x : graphPathConfSpace G k n₂ m) : (graphPathConfInclLeft hn x).1 = x.1 := by rfl
@[simp] theorem val_graphPathConfInclRight {G : SimpleGraph V} {k n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂)
    (x : graphPathConfSpace G k n m₁) : (graphPathConfInclRight hm x).1 = x.1 := by rfl

/-- Double-filtration inclusions on `digraphPathConfSpace` and `graphPathConfSpace` are injective,
`ℤ₂`-equivariant, and preserve tuple distances. -/
theorem pathConfSpace_doubleFiltration_spec {D : Digraph V} {G : SimpleGraph V} {k n₁ n₂ : ℕ}
    {m₁ m₂ : ℕ∞} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Injective (digraphPathConfInclLeft (D := D) (k := k) (m := m₁) hn) ∧
      Injective (digraphPathConfInclRight (D := D) (k := k) (n := n₁) hm) ∧
      Injective (graphPathConfInclLeft (G := G) (k := k) (m := m₁) hn) ∧
      Injective (graphPathConfInclRight (G := G) (k := k) (n := n₁) hm) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k n₂ m₁),
        digraphPathConfInclLeft hn (g • x) = g • digraphPathConfInclLeft hn x) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k n₁ m₁),
        digraphPathConfInclRight hm (g • x) = g • digraphPathConfInclRight hm x) ∧
      (∀ x y : digraphPathConfSpace D k n₂ m₁,
        digraphTupleEdist D (digraphPathConfInclLeft hn x).1 (digraphPathConfInclLeft hn y).1 =
          digraphTupleEdist D x.1 y.1) ∧
      (∀ x y : digraphPathConfSpace D k n₁ m₁,
        digraphTupleEdist D (digraphPathConfInclRight hm x).1 (digraphPathConfInclRight hm y).1 =
          digraphTupleEdist D x.1 y.1) := by
  refine ⟨by unfold digraphPathConfInclLeft; exact Set.inclusion_injective _,
    by unfold digraphPathConfInclRight; exact Set.inclusion_injective _,
    by unfold graphPathConfInclLeft; exact Set.inclusion_injective _,
    by unfold graphPathConfInclRight; exact Set.inclusion_injective _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end PathConfSpaces

/-! ### 2. Path Independence Sets and Automorphism Groups -/

section PathIndepSetsAndAut
variable {V : Type*}

/-- Graded set of all independent elementary paths on a digraph `D` with constraint interval
`(n / 2, m / 2]`. -/
def digraphPathIndepSet (D : Digraph V) (n : ℕ) (m : ℕ∞) : Set (Σ q : ℕ, ElementaryPath V q) :=
  {x | IsIndepElemPath D n m x.2}
lemma digraphPathIndepSet_def (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepSet D n m = {x | IsIndepElemPath D n m x.2} := by rfl
@[simp, grind =] theorem mem_digraphPathIndepSet_iff {D : Digraph V} {n : ℕ} {m : ℕ∞}
    {x : Σ q : ℕ, ElementaryPath V q} :
    x ∈ digraphPathIndepSet D n m ↔ IsIndepElemPath D n m x.2 := by rfl

/-- Graded set of all independent elementary paths on a simple graph `G` with constraint interval
`(n / 2, m / 2]`. -/
def graphPathIndepSet (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) : Set (Σ q : ℕ, ElementaryPath V q) :=
  {x | IsGraphIndepElemPath G n m x.2}
lemma graphPathIndepSet_def (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    graphPathIndepSet G n m = {x | IsGraphIndepElemPath G n m x.2} := by rfl
@[simp, grind =] theorem mem_graphPathIndepSet_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞}
    {x : Σ q : ℕ, ElementaryPath V q} :
    x ∈ graphPathIndepSet G n m ↔ IsGraphIndepElemPath G n m x.2 := by rfl

@[simp] theorem digraphPathIndepSet_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepSet G.toDigraph n m = graphPathIndepSet G n m := by ext x; simp

/-- `digraphPathIndepSet` and `graphPathIndepSet` decompose as the indexed unions over `q : ℕ`
(`k = q + 1 ≥ 1`) of the ordered path configuration spaces. -/
theorem pathIndepSet_eq_iUnion (D : Digraph V) (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepSet D n m =
      (⋃ q : ℕ, (Sigma.mk q) '' digraphPathConfSpace D (q + 1) n m) ∧
      graphPathIndepSet G n m =
        (⋃ q : ℕ, (Sigma.mk q) '' graphPathConfSpace G (q + 1) n m) := by
  have hd : ∀ D' : Digraph V, digraphPathIndepSet D' n m =
      ⋃ q : ℕ, (Sigma.mk q) '' digraphPathConfSpace D' (q + 1) n m := fun D' ↦ by
    ext ⟨q, γ⟩
    refine ⟨fun h ↦ Set.mem_iUnion.mpr ⟨q, γ, mem_digraphPathConfSpace_succ_iff.mpr h, rfl⟩,
      fun h ↦ ?_⟩
    obtain ⟨i, η, hη, hmk⟩ := Set.mem_iUnion.mp h
    cases hmk
    exact mem_digraphPathConfSpace_succ_iff.mp hη
  exact ⟨hd D, by rw [← digraphPathIndepSet_toDigraph, hd G.toDigraph]; simp⟩

/-- Witnesses that `digraphPathIndepSet` is neither closed under deleting interior path vertices
nor downward-closed on vertex supports: `![0, 2, 4]` on `lineDigraph` at `(1, 2)` has face
`![0, 4]` with distance `4 > 2` (and no independent `1`-path has vertex set `{0, 4}`), while
`![0, 2, 0]` on `cyclicDigraph 4` at `(1, 2)` has non-regular face `![0, 0]`. -/
theorem digraphPathIndepSet_not_face_closed :
    (⟨2, ![0, 2, 4]⟩ : Σ q : ℕ, ElementaryPath ℤ q) ∈ digraphPathIndepSet lineDigraph 1 2 ∧
      (⟨1, ![0, 4]⟩ : Σ q : ℕ, ElementaryPath ℤ q) ∉ digraphPathIndepSet lineDigraph 1 2 ∧
      (¬ ∃ γ : ElementaryPath ℤ 1, IsIndepElemPath lineDigraph 1 2 γ ∧
        Set.range γ = ({0, 4} : Set ℤ)) ∧
      (⟨2, ![0, 2, 0]⟩ : Σ q : ℕ, ElementaryPath (ZMod 4) q) ∈
        digraphPathIndepSet (cyclicDigraph 4) 1 2 ∧
      (⟨1, ![0, 0]⟩ : Σ q : ℕ, ElementaryPath (ZMod 4) q) ∉
        digraphPathIndepSet (cyclicDigraph 4) 1 2 := by
  refine ⟨by rw [mem_digraphPathIndepSet_iff, isIndepElemPath_iff]; intro j; fin_cases j <;> simp,
    by rw [mem_digraphPathIndepSet_iff, isIndepElemPath_iff, not_forall]
       exact ⟨0, fun h ↦ absurd h.2 (by rw [symmEdist_lineDigraph]; decide)⟩,
    ?_, ?_, fun h ↦ h.isRegularElemPath 0 rfl⟩
  · rintro ⟨γ, hγ, hrange⟩
    have h0 := (isIndepElemPath_iff.mp hγ) 0
    have hmem0 : γ 0 = 0 ∨ γ 0 = 4 := by simpa using (hrange ▸ ⟨0, rfl⟩ : γ 0 ∈ ({0, 4} : Set ℤ))
    have hmem1 : γ 1 = 0 ∨ γ 1 = 4 := by simpa using (hrange ▸ ⟨1, rfl⟩ : γ 1 ∈ ({0, 4} : Set ℤ))
    change (1 : ℕ∞) < symmEdist lineDigraph (γ 0) (γ 1) ∧
      symmEdist lineDigraph (γ 0) (γ 1) ≤ 2 at h0
    rw [symmEdist_lineDigraph] at h0
    rcases hmem0 with h0' | h0' <;> rcases hmem1 with h1' | h1' <;>
      rw [h0', h1'] at h0 <;> exact absurd h0 (by decide)
  · have hd : symmEdist (cyclicDigraph 4) 0 2 = 2 := by
      rw [symmEdist_cyclicDigraph (by decide)]; decide
    rw [mem_digraphPathIndepSet_iff, isIndepElemPath_iff]
    intro j; fin_cases j <;> simp [symmEdist_comm (cyclicDigraph 4) 2 0, hd]

/-- Path-reversing `ℤ₂`-action on `digraphPathIndepSet D n m`. -/
instance instMulActionDigraphPathIndepSet (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    MulAction (Multiplicative (ZMod 2)) (digraphPathIndepSet D n m) where
  smul g x := ⟨⟨x.1.1, tupleRevAct g x.1.2⟩, by
    rw [mem_digraphPathIndepSet_iff, ← mem_digraphPathConfSpace_succ_iff,
      tupleRevAct_mem_digraphPathConfSpace_iff, mem_digraphPathConfSpace_succ_iff]
    exact x.2⟩
  one_smul x := Subtype.ext (Sigma.ext rfl (heq_of_eq (tupleRevAct_one x.1.2)))
  mul_smul g h x := Subtype.ext (Sigma.ext rfl (heq_of_eq (tupleRevAct_mul g h x.1.2)))

/-- Path-reversing `ℤ₂`-action on `graphPathIndepSet G n m`. -/
instance instMulActionGraphPathIndepSet (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    MulAction (Multiplicative (ZMod 2)) (graphPathIndepSet G n m) where
  smul g x := ⟨⟨x.1.1, tupleRevAct g x.1.2⟩, by
    rw [mem_graphPathIndepSet_iff, ← mem_graphPathConfSpace_succ_iff,
      tupleRevAct_mem_graphPathConfSpace_iff, mem_graphPathConfSpace_succ_iff]
    exact x.2⟩
  one_smul x := Subtype.ext (Sigma.ext rfl (heq_of_eq (tupleRevAct_one x.1.2)))
  mul_smul g h x := Subtype.ext (Sigma.ext rfl (heq_of_eq (tupleRevAct_mul g h x.1.2)))

/-- Submonoid of self-bijections of `V` pushing `IsIndepElemPath D n m` forward. -/
def digraphPathIndepEnd (D : Digraph V) (n : ℕ) (m : ℕ∞) : Submonoid (Equiv.Perm V) where
  carrier := {e | ∀ (q : ℕ) (γ : ElementaryPath V q),
    IsIndepElemPath D n m γ → IsIndepElemPath D n m (e ∘ γ)}
  one_mem' _ _ h := h
  mul_mem' h₁ h₂ q γ hγ := h₁ q _ (h₂ q γ hγ)

/-- Automorphism group of `digraphPathIndepSet D n m`, consisting of permutations of `V`
preserving `IsIndepElemPath D n m` in both directions. -/
def digraphPathIndepAut (D : Digraph V) (n : ℕ) (m : ℕ∞) : Subgroup (Equiv.Perm V) where
  carrier := {e | ∀ (q : ℕ) (γ : ElementaryPath V q),
    IsIndepElemPath D n m (e ∘ γ) ↔ IsIndepElemPath D n m γ}
  one_mem' _ _ := .rfl
  mul_mem' h₁ h₂ q γ := (h₁ q _).trans (h₂ q γ)
  inv_mem' {e} he q γ := ⟨fun h ↦ by simpa [Function.comp_def] using (he q (e.symm ∘ γ)).mpr h,
    fun h ↦ (he q (e.symm ∘ γ)).mp (by simpa [Function.comp_def] using h)⟩

@[simp] theorem mem_digraphPathIndepAut_iff {D : Digraph V} {n : ℕ} {m : ℕ∞} {e : Equiv.Perm V} :
    e ∈ digraphPathIndepAut D n m ↔ ∀ (q : ℕ) (γ : ElementaryPath V q),
      IsIndepElemPath D n m (e ∘ γ) ↔ IsIndepElemPath D n m γ := by rfl

/-- `digraphPathIndepAut D n m` is canonically isomorphic to `(digraphPathIndepEnd D n m)ˣ`. -/
def digraphPathIndepAutMulEquivUnits (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepAut D n m ≃* (digraphPathIndepEnd D n m)ˣ where
  toFun e :=
    { val := ⟨e.1, fun q γ h ↦ (e.2 q γ).mpr h⟩
      inv := ⟨e.1.symm, fun q γ h ↦ ((digraphPathIndepAut D n m).inv_mem e.2 q γ).mpr h⟩
      val_inv := Subtype.ext (Equiv.ext e.1.apply_symm_apply)
      inv_val := Subtype.ext (Equiv.ext e.1.symm_apply_apply) }
  invFun u := ⟨u.val.1, fun q γ ↦ ⟨fun h ↦ by
    have h' := u.inv.2 q (u.val.1 ∘ γ) h
    have hid : u.inv.1 * u.val.1 = 1 := congrArg Subtype.val u.inv_val
    rwa [show u.inv.1 ∘ u.val.1 ∘ γ = γ from funext fun i ↦ Equiv.Perm.ext_iff.mp hid (γ i)] at h',
    u.val.2 q γ⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

/-- On a finite vertex type `V`, every forward path-preserving permutation belongs to
`digraphPathIndepAut`. -/
theorem mem_digraphPathIndepAut_iff_mem_end_of_finite [Finite V] {D : Digraph V} {n : ℕ} {m : ℕ∞}
    {e : Equiv.Perm V} :
    e ∈ digraphPathIndepAut D n m ↔ e ∈ digraphPathIndepEnd D n m := by
  refine ⟨fun h q γ hγ ↦ (h q γ).mpr hγ, fun he ↦ ?_⟩
  obtain ⟨k, hk, hek⟩ := isOfFinOrder_of_finite e |>.exists_pow_eq_one
  have hinv : e.symm ∈ digraphPathIndepEnd D n m := by
    have heq : e ^ (k - 1) = e⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [← pow_succ, show k - 1 + 1 = k by omega, hek]
    change e⁻¹ ∈ _
    exact heq ▸ pow_mem he (k - 1)
  exact fun q γ ↦ ⟨fun h ↦ by simpa [Function.comp_def] using hinv q (e ∘ γ) h, he q γ⟩

/-- Submonoid of self-bijections of `V` pushing `IsGraphIndepElemPath G n m` forward. -/
def graphPathIndepEnd (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) : Submonoid (Equiv.Perm V) where
  carrier := {e | ∀ (q : ℕ) (γ : ElementaryPath V q),
    IsGraphIndepElemPath G n m γ → IsGraphIndepElemPath G n m (e ∘ γ)}
  one_mem' _ _ h := h
  mul_mem' h₁ h₂ q γ hγ := h₁ q _ (h₂ q γ hγ)

/-- Automorphism group of `graphPathIndepSet G n m`, consisting of permutations of `V`
preserving `IsGraphIndepElemPath G n m` in both directions. -/
def graphPathIndepAut (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) : Subgroup (Equiv.Perm V) where
  carrier := {e | ∀ (q : ℕ) (γ : ElementaryPath V q),
    IsGraphIndepElemPath G n m (e ∘ γ) ↔ IsGraphIndepElemPath G n m γ}
  one_mem' _ _ := .rfl
  mul_mem' h₁ h₂ q γ := (h₁ q _).trans (h₂ q γ)
  inv_mem' {e} he q γ := ⟨fun h ↦ by simpa [Function.comp_def] using (he q (e.symm ∘ γ)).mpr h,
    fun h ↦ (he q (e.symm ∘ γ)).mp (by simpa [Function.comp_def] using h)⟩

@[simp] theorem mem_graphPathIndepAut_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞} {e : Equiv.Perm V} :
    e ∈ graphPathIndepAut G n m ↔ ∀ (q : ℕ) (γ : ElementaryPath V q),
      IsGraphIndepElemPath G n m (e ∘ γ) ↔ IsGraphIndepElemPath G n m γ := by rfl

@[simp] theorem digraphPathIndepAut_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepAut G.toDigraph n m = graphPathIndepAut G n m := by ext e; simp

/-- `graphPathIndepAut G n m` is canonically isomorphic to `(graphPathIndepEnd G n m)ˣ`. -/
def graphPathIndepAutMulEquivUnits (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    graphPathIndepAut G n m ≃* (graphPathIndepEnd G n m)ˣ where
  toFun e :=
    { val := ⟨e.1, fun q γ h ↦ (e.2 q γ).mpr h⟩
      inv := ⟨e.1.symm, fun q γ h ↦ ((graphPathIndepAut G n m).inv_mem e.2 q γ).mpr h⟩
      val_inv := Subtype.ext (Equiv.ext e.1.apply_symm_apply)
      inv_val := Subtype.ext (Equiv.ext e.1.symm_apply_apply) }
  invFun u := ⟨u.val.1, fun q γ ↦ ⟨fun h ↦ by
    have h' := u.inv.2 q (u.val.1 ∘ γ) h
    have hid : u.inv.1 * u.val.1 = 1 := congrArg Subtype.val u.inv_val
    rwa [show u.inv.1 ∘ u.val.1 ∘ γ = γ from funext fun i ↦ Equiv.Perm.ext_iff.mp hid (γ i)] at h',
    u.val.2 q γ⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

theorem digraphPathIndepSet_anti_left {D : Digraph V} {n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    digraphPathIndepSet D n₂ m ⊆ digraphPathIndepSet D n₁ m :=
  fun _ hx j ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (hx j).1, (hx j).2⟩

theorem digraphPathIndepSet_mono_right {D : Digraph V} {n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathIndepSet D n m₁ ⊆ digraphPathIndepSet D n m₂ :=
  fun _ hx j ↦ ⟨(hx j).1, (hx j).2.trans hm⟩

theorem graphPathIndepSet_anti_left {G : SimpleGraph V} {n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    graphPathIndepSet G n₂ m ⊆ graphPathIndepSet G n₁ m :=
  fun _ hx j ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (hx j).1, (hx j).2⟩

theorem graphPathIndepSet_mono_right {G : SimpleGraph V} {n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    graphPathIndepSet G n m₁ ⊆ graphPathIndepSet G n m₂ :=
  fun _ hx j ↦ ⟨(hx j).1, (hx j).2.trans hm⟩

/-- Contravariant lower-threshold inclusion on `digraphPathIndepSet`. -/
def digraphPathIndepInclLeft {D : Digraph V} {n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    digraphPathIndepSet D n₂ m → digraphPathIndepSet D n₁ m :=
  Set.inclusion (digraphPathIndepSet_anti_left hn)

/-- Covariant upper-threshold inclusion on `digraphPathIndepSet`. -/
def digraphPathIndepInclRight {D : Digraph V} {n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathIndepSet D n m₁ → digraphPathIndepSet D n m₂ :=
  Set.inclusion (digraphPathIndepSet_mono_right hm)

/-- Contravariant lower-threshold inclusion on `graphPathIndepSet`. -/
def graphPathIndepInclLeft {G : SimpleGraph V} {n₁ n₂ : ℕ} {m : ℕ∞} (hn : n₁ ≤ n₂) :
    graphPathIndepSet G n₂ m → graphPathIndepSet G n₁ m :=
  Set.inclusion (graphPathIndepSet_anti_left hn)

/-- Covariant upper-threshold inclusion on `graphPathIndepSet`. -/
def graphPathIndepInclRight {G : SimpleGraph V} {n : ℕ} {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    graphPathIndepSet G n m₁ → graphPathIndepSet G n m₂ :=
  Set.inclusion (graphPathIndepSet_mono_right hm)

/-- Double-filtration inclusions on `digraphPathIndepSet` and `graphPathIndepSet` are injective
and `ℤ₂`-equivariant. -/
theorem pathIndepSet_doubleFiltration_spec {D : Digraph V} {G : SimpleGraph V} {n₁ n₂ : ℕ}
    {m₁ m₂ : ℕ∞} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    Injective (digraphPathIndepInclLeft (D := D) (m := m₁) hn) ∧
      Injective (digraphPathIndepInclRight (D := D) (n := n₁) hm) ∧
      Injective (graphPathIndepInclLeft (G := G) (m := m₁) hn) ∧
      Injective (graphPathIndepInclRight (G := G) (n := n₁) hm) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathIndepSet D n₂ m₁),
        digraphPathIndepInclLeft hn (g • x) = g • digraphPathIndepInclLeft hn x) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathIndepSet D n₁ m₁),
        digraphPathIndepInclRight hm (g • x) = g • digraphPathIndepInclRight hm x) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : graphPathIndepSet G n₂ m₁),
        graphPathIndepInclLeft hn (g • x) = g • graphPathIndepInclLeft hn x) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : graphPathIndepSet G n₁ m₁),
        graphPathIndepInclRight hm (g • x) = g • graphPathIndepInclRight hm x) := by
  refine ⟨by unfold digraphPathIndepInclLeft; exact Set.inclusion_injective _,
    by unfold digraphPathIndepInclRight; exact Set.inclusion_injective _,
    by unfold graphPathIndepInclLeft; exact Set.inclusion_injective _,
    by unfold graphPathIndepInclRight; exact Set.inclusion_injective _,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Canonical group homomorphism `β_{\vec G}(n / 2, m / 2)` from `DigraphAut D` to
`digraphPathIndepAut D n m`. -/
def digraphAutToPathIndepAut (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    DigraphAut D →* digraphPathIndepAut D n m where
  toFun φ := ⟨φ.toEquiv, fun _ γ ↦ forall_congr' fun _ ↦ by simp [DigraphAut.symmEdist_eq]⟩
  map_one' := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

@[simp] theorem digraphAutToPathIndepAut_apply (D : Digraph V) (n : ℕ) (m : ℕ∞) (φ : DigraphAut D)
    (v : V) : (digraphAutToPathIndepAut D n m φ).1 v = φ v := by rfl

/-- Canonical group homomorphism `β_G(n / 2, m / 2)` from `G.Aut` to `graphPathIndepAut G n m`. -/
def graphAutToPathIndepAut (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    G.Aut →* graphPathIndepAut G n m where
  toFun ψ := ⟨ψ.toEquiv, fun _ γ ↦ forall_congr' fun _ ↦ by simp [ψ.edist_eq]⟩
  map_one' := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

@[simp] theorem graphAutToPathIndepAut_apply (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) (ψ : G.Aut)
    (v : V) : (graphAutToPathIndepAut G n m ψ).1 v = ψ v := by rfl

end PathIndepSetsAndAut

/-! ### 3. Line, Zigzag, Integer Lattice, and Cyclic Path Spaces -/

section ConcretePathExamples

@[simp] theorem digraphPathConfSpace_lineDigraph (k n : ℕ) (m : ℕ∞) :
    digraphPathConfSpace lineDigraph k n m = graphPathConfSpace lineGraph k n m := by ext v; simp

@[simp] theorem digraphPathIndepSet_lineDigraph (n : ℕ) (m : ℕ∞) :
    digraphPathIndepSet lineDigraph n m = graphPathIndepSet lineGraph n m := by ext x; simp

/-- Independent elementary paths on `lineDigraph` are characterized by absolute consecutive step
differences `(γ j.succ - γ j.castSucc).natAbs` lying in `(n, m]`. -/
theorem isIndepElemPath_lineDigraph_iff {n : ℕ} {m : ℕ∞} {q : ℕ} {γ : ElementaryPath ℤ q} :
    IsIndepElemPath lineDigraph n m γ ↔ ∀ j : Fin q,
      (n : ℕ∞) < ((γ j.succ - γ j.castSucc).natAbs : ℕ∞) ∧
        ((γ j.succ - γ j.castSucc).natAbs : ℕ∞) ≤ m :=
  forall_congr' fun j ↦ by
    rw [symmEdist_lineDigraph,
      show (γ j.castSucc - γ j.succ).natAbs = (γ j.succ - γ j.castSucc).natAbs by omega]

/-- Reversed `1`-path `![2, 0]` on `lineDigraph` showing that absolute differences
`|i_j - i_{j-1}|` rather than signed `i_j - i_{j-1}` govern `digraphPathIndepSet lineDigraph`. -/
theorem lineDigraph_rev_step_mem_digraphPathIndepSet :
    (⟨1, ![2, 0]⟩ : Σ q : ℕ, ElementaryPath ℤ q) ∈ digraphPathIndepSet lineDigraph 1 2 ∧
      (![2, 0] (1 : Fin 2) - ![2, 0] (0 : Fin 2) : ℤ) = -2 := by
  refine ⟨?_, by decide⟩
  rw [mem_digraphPathIndepSet_iff, isIndepElemPath_lineDigraph_iff]
  intro j; fin_cases j; decide

/-- At `m = ⊤`, `digraphPathIndepSet lineDigraph n ⊤` is the ascending union over finite `m > n`. -/
theorem digraphPathIndepSet_lineDigraph_top (n : ℕ) :
    digraphPathIndepSet lineDigraph n ⊤ =
      ⋃ (m : ℕ) (_ : n < m), digraphPathIndepSet lineDigraph n m := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun m _ ↦ digraphPathIndepSet_mono_right le_top)
  rintro ⟨q, γ⟩ hγ
  rw [mem_digraphPathIndepSet_iff, isIndepElemPath_lineDigraph_iff] at hγ
  let M : ℕ := max (n + 1) (Finset.univ.sup fun j : Fin q ↦ (γ j.succ - γ j.castSucc).natAbs)
  refine Set.mem_iUnion₂.mpr ⟨M, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), ?_⟩
  rw [mem_digraphPathIndepSet_iff, isIndepElemPath_lineDigraph_iff]
  exact fun j ↦ ⟨(hγ j).1, Nat.cast_le.mpr
    ((Finset.le_sup (f := fun i : Fin q ↦ (γ i.succ - γ i.castSucc).natAbs)
      (Finset.mem_univ j)).trans (le_max_right _ _))⟩

/-- On `zigzagDigraph`, every positive-length path configuration space (`k = q + 2 ≥ 2`) is empty
when `1 ≤ n` and `m : ℕ` is finite, while `digraphPathIndepSet zigzagDigraph n m` consists of
`q = 0` singletons. -/
theorem digraphPathConfSpace_zigzagDigraph_succ_succ_eq_empty {q n m : ℕ} (hn : 1 ≤ n) :
    digraphPathConfSpace zigzagDigraph (q + 2) n (m : ℕ∞) = ∅ ∧
      digraphPathIndepSet zigzagDigraph n (m : ℕ∞) = {x | x.1 = 0} := by
  have hempty : ∀ r : ℕ, digraphPathConfSpace zigzagDigraph (r + 2) n (m : ℕ∞) = ∅ := fun r ↦ by
    ext γ
    simp only [Set.mem_empty_iff_false, iff_false, mem_digraphPathConfSpace_succ_iff,
      isIndepElemPath_iff, not_forall]
    refine ⟨0, fun ⟨hlt, hle⟩ ↦ ?_⟩
    rw [symmEdist_zigzagDigraph] at hlt hle
    split_ifs at hlt hle
    · exact zero_le.not_gt hlt
    · exact not_lt_of_ge (Nat.cast_le.mpr hn) hlt
    · exact not_le_of_gt (ENat.natCast_lt_top m) hle
  refine ⟨hempty q, ?_⟩
  ext ⟨r, γ⟩; cases r with
  | zero => simp
  | succ r' =>
    rw [mem_digraphPathIndepSet_iff, ← mem_digraphPathConfSpace_succ_iff, hempty r']
    simp

/-- At `m = ⊤` for `1 ≤ n`, independent elementary paths on `zigzagDigraph` are characterized by
`1 < |γ j.succ - γ j.castSucc|`, independent of `n ≥ 1`. -/
theorem isIndepElemPath_zigzagDigraph_top_iff {n q : ℕ} (hn : 1 ≤ n) {γ : ElementaryPath ℤ q} :
    IsIndepElemPath zigzagDigraph n ⊤ γ ↔
      ∀ j : Fin q, 1 < (γ j.succ - γ j.castSucc).natAbs :=
  forall_congr' fun j ↦ by
    rw [symmEdist_zigzagDigraph]
    split_ifs with heq habs
    · exact ⟨fun h ↦ absurd h.1 not_lt_zero, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h.1 (not_lt_of_ge (Nat.cast_le.mpr hn)), fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨ENat.natCast_lt_top n, le_top⟩⟩

theorem digraphPathIndepSet_zigzagDigraph_top_eq {n : ℕ} (hn : 1 ≤ n) :
    digraphPathIndepSet zigzagDigraph n ⊤ = digraphPathIndepSet zigzagDigraph 1 ⊤ := by
  ext ⟨q, γ⟩
  rw [mem_digraphPathIndepSet_iff, mem_digraphPathIndepSet_iff,
    isIndepElemPath_zigzagDigraph_top_iff hn, isIndepElemPath_zigzagDigraph_top_iff le_rfl]

/-- Integer lattice digraph `\vec L^l` on `Fin l → ℤ`, with directed arcs incrementing one
coordinate by `1`. -/
def latticeDigraph (l : ℕ) : Digraph (Fin l → ℤ) where
  Adj z z' := ∃ i : Fin l, z' = Function.update z i (z i + 1)
lemma latticeDigraph_def (l : ℕ) :
    latticeDigraph l = ⟨fun z z' : Fin l → ℤ ↦ ∃ i : Fin l, z' = Function.update z i (z i + 1)⟩ :=
  by rfl
@[simp] theorem latticeDigraph_adj (l : ℕ) (z z' : Fin l → ℤ) :
    (latticeDigraph l).Adj z z' ↔ ∃ i : Fin l, z' = Function.update z i (z i + 1) := by rfl

theorem isLoopless_latticeDigraph (l : ℕ) : (latticeDigraph l).IsLoopless := by
  rintro z ⟨i, hz⟩; have h := congrFun hz i; rw [Function.update_self] at h; omega

/-- Underlying integer lattice simple graph `L^l` on `Fin l → ℤ`. -/
def latticeGraph (l : ℕ) : SimpleGraph (Fin l → ℤ) := (latticeDigraph l).toSimpleGraphInclusive
lemma latticeGraph_def (l : ℕ) : latticeGraph l = (latticeDigraph l).toSimpleGraphInclusive := by
  rfl

theorem latticeGraph_adj (l : ℕ) (z z' : Fin l → ℤ) :
    (latticeGraph l).Adj z z' ↔
      ∃ i : Fin l, z' = Function.update z i (z i + 1) ∨ z = Function.update z' i (z' i + 1) := by
  simp only [latticeGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    latticeDigraph_adj, exists_or]
  refine ⟨And.right, ?_⟩
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨fun h ↦ by have hi := congrFun h i; rw [Function.update_self] at hi; omega,
      .inl ⟨i, rfl⟩⟩
  · exact ⟨fun h ↦ by have hi := congrFun h i; rw [Function.update_self] at hi; omega,
      .inr ⟨i, rfl⟩⟩

private lemma latticeDigraph_walk_spec {l : ℕ} {z z' : Fin l → ℤ}
    (w : TauCeti.ArrowWalk (latticeDigraph l).AdjHom z z') :
    z ≤ z' ∧ ∑ i : Fin l, (z' i - z i).natAbs = w.length := by
  induction w with
  | nil => exact ⟨le_rfl, by simp⟩
  | @cons x y w' e ih =>
    obtain ⟨i, rfl⟩ := (latticeDigraph_adj l x y).mp e.down
    have hzi : z i ≤ x i := ih.1 i
    refine ⟨fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]; exact hzi.trans (by omega : x j ≤ x j + 1)
      · rw [Function.update_of_ne hji]; exact ih.1 j
    · have h0 := Finset.add_sum_erase Finset.univ
        (fun j : Fin l ↦ (Function.update x i (x i + 1) j - z j).natAbs) (Finset.mem_univ i)
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin l ↦ (x j - z j).natAbs) (Finset.mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update x i (x i + 1) j - z j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (x j - z j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hi : (Function.update x i (x i + 1) i - z i).natAbs = (x i - z i).natAbs + 1 := by
        rw [Function.update_self]; omega
      have hlen := ih.2
      change _ = TauCeti.ArrowWalk.length w' + 1
      omega

private lemma edist_latticeDigraph_le_of_le {l : ℕ} :
    ∀ (N : ℕ) {z z' : Fin l → ℤ}, z ≤ z' → ∑ i : Fin l, (z' i - z i).natAbs = N →
      (latticeDigraph l).edist z z' ≤ N
  | 0, z, z', _, hsum => by
    have hz : z = z' := funext fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i); omega
    subst hz; simp
  | m + 1, z, z', hle, hsum => by
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (Nat.succ_ne_zero m))
    have hlt : z i < z' i := by
      have hzi : z i ≤ z' i := hle i
      have hne : z' i - z i ≠ 0 := Int.natAbs_ne_zero.mp hi
      omega
    let z₁ : Fin l → ℤ := Function.update z i (z i + 1)
    have hadj : (latticeDigraph l).Adj z z₁ := ⟨i, rfl⟩
    have hle₁ : z₁ ≤ z' := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simp only [z₁, Function.update_self]; exact Int.add_one_le_iff.mpr hlt
      · simp only [z₁, Function.update_of_ne hji]; exact hle j
    have hsum₁ : ∑ j : Fin l, (z' j - z₁ j).natAbs = m := by
      have h0 := Finset.add_sum_erase Finset.univ
        (fun j : Fin l ↦ (z' j - z j).natAbs) (Finset.mem_univ i)
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin l ↦ (z' j - z₁ j).natAbs) (Finset.mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i, (z' j - z₁ j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (z' j - z j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [z₁, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hi₁ : (z' i - z i).natAbs = (z' i - z₁ i).natAbs + 1 := by
        simp only [z₁, Function.update_self]; omega
      omega
    calc (latticeDigraph l).edist z z'
        ≤ (latticeDigraph l).edist z z₁ + (latticeDigraph l).edist z₁ z' :=
          (latticeDigraph l).edist_triangle z z₁ z'
      _ ≤ 1 + (m : ℕ∞) := add_le_add (Digraph.edist_le_of_adj hadj)
          (edist_latticeDigraph_le_of_le m hle₁ hsum₁)
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; apply add_comm

/-- Exact directed extended distance on `latticeDigraph l`: the `L¹` distance when `z ≤ z'`, and
`⊤` otherwise. -/
theorem edist_latticeDigraph (l : ℕ) (z z' : Fin l → ℤ) :
    (latticeDigraph l).edist z z' =
      if z ≤ z' then ((∑ i : Fin l, (z' i - z i).natAbs : ℕ) : ℕ∞) else ⊤ := by
  split_ifs with hle
  · refine le_antisymm (edist_latticeDigraph_le_of_le _ hle rfl) ?_
    rw [Digraph.edist_def]
    exact le_iInf fun w ↦ Nat.cast_le.mpr (latticeDigraph_walk_spec w).2.le
  · rw [Digraph.edist_eq_top_iff_not_reflTransGen]
    exact fun hr ↦ hle (latticeDigraph_walk_spec
      ((latticeDigraph l).nonempty_arrowWalk_iff_reflTransGen.mpr hr).some).1

/-- Exact symmetric distance on `latticeDigraph l`: the `L¹` distance when `z ≤ z'` or `z' ≤ z`,
and `⊤` on coordinatewise incomparable pairs. -/
theorem symmEdist_latticeDigraph (l : ℕ) (z z' : Fin l → ℤ) :
    symmEdist (latticeDigraph l) z z' =
      if z ≤ z' ∨ z' ≤ z then ((∑ i : Fin l, (z i - z' i).natAbs : ℕ) : ℕ∞) else ⊤ := by
  have hcomm : ∑ i : Fin l, (z' i - z i).natAbs = ∑ i : Fin l, (z i - z' i).natAbs :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [symmEdist_def, edist_latticeDigraph, edist_latticeDigraph, hcomm]
  by_cases h1 : z ≤ z' <;> by_cases h2 : z' ≤ z <;> simp [h1, h2]

/-- Exact `L¹` distance formula on the integer lattice simple graph `latticeGraph l`. -/
@[simp] theorem edist_latticeGraph (l : ℕ) (z z' : Fin l → ℤ) :
    (latticeGraph l).edist z z' = ((∑ i : Fin l, (z i - z' i).natAbs : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · let m : Fin l → ℤ := fun i ↦ min (z i) (z' i)
    have hmz : m ≤ z := fun i ↦ min_le_left _ _
    have hmz' : m ≤ z' := fun i ↦ min_le_right _ _
    have h1 : (latticeGraph l).edist z m ≤ ((∑ i : Fin l, (z i - m i).natAbs : ℕ) : ℕ∞) :=
      (edist_toSimpleGraphInclusive_le_symmEdist _ z m).trans <|
        (symmEdist_le_edist_right _ z m).trans_eq (by rw [edist_latticeDigraph]; simp [hmz])
    have h2 : (latticeGraph l).edist m z' ≤ ((∑ i : Fin l, (z' i - m i).natAbs : ℕ) : ℕ∞) :=
      (edist_toSimpleGraphInclusive_le_symmEdist _ m z').trans <|
        (symmEdist_le_edist_left _ m z').trans_eq (by rw [edist_latticeDigraph]; simp [hmz'])
    refine SimpleGraph.edist_triangle.trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← Nat.cast_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp only [m]; omega
  · rw [SimpleGraph.edist]
    refine le_iInf fun w ↦ ?_
    induction w with
    | nil => simp
    | @cons x y u hadj w' ih =>
      obtain ⟨i, hxy⟩ := (latticeGraph_adj l x y).mp hadj
      have hstep : ∑ j : Fin l, (x j - u j).natAbs ≤ 1 + ∑ j : Fin l, (y j - u j).natAbs := by
        have htri : ∑ j : Fin l, (x j - u j).natAbs ≤
            ∑ j : Fin l, ((x j - y j).natAbs + (y j - u j).natAbs) :=
          Finset.sum_le_sum fun j _ ↦ by omega
        rw [Finset.sum_add_distrib] at htri
        have hxy1 : ∑ j : Fin l, (x j - y j).natAbs = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : ∑ j ∈ Finset.univ.erase i, (x j - y j).natAbs = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rcases hxy with rfl | rfl <;> simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hi : (x i - y i).natAbs = 1 := by
            rcases hxy with rfl | rfl <;> rw [Function.update_self] <;> omega
          omega
        omega
      exact (Nat.cast_le.mpr hstep).trans
        (by simpa [Nat.cast_add, add_comm] using add_le_add_left ih 1)

/-- In dimension `l = 1`, `symmEdist (latticeDigraph 1)` coincides with `(latticeGraph 1).edist`;
in dimension `l = 2`, `![0, 1]` and `![1, 0]` separate `digraphPathIndepSet (latticeDigraph 2) 1 2`
from `graphPathIndepSet (latticeGraph 2) 1 2`. -/
theorem latticeDigraph_dim_one_eq_and_dim_two_ne :
    (∀ z z' : Fin 1 → ℤ, symmEdist (latticeDigraph 1) z z' = (latticeGraph 1).edist z z') ∧
      (∀ (n : ℕ) (m : ℕ∞),
        digraphPathIndepSet (latticeDigraph 1) n m = graphPathIndepSet (latticeGraph 1) n m) ∧
      symmEdist (latticeDigraph 2) ![0, 1] ![1, 0] = ⊤ ∧
      (latticeGraph 2).edist ![0, 1] ![1, 0] = 2 ∧
      digraphPathIndepSet (latticeDigraph 2) 1 2 ≠ graphPathIndepSet (latticeGraph 2) 1 2 := by
  have hd1 : ∀ z z' : Fin 1 → ℤ,
      symmEdist (latticeDigraph 1) z z' = (latticeGraph 1).edist z z' := fun z z' ↦ by
    have hcomp : z ≤ z' ∨ z' ≤ z := (le_total (z 0) (z' 0)).imp
      (fun h i ↦ by fin_cases i; exact h) (fun h i ↦ by fin_cases i; exact h)
    rw [symmEdist_latticeDigraph, edist_latticeGraph]; simp [hcomp]
  have hncomp : ¬ ((![0, 1] : Fin 2 → ℤ) ≤ ![1, 0] ∨ (![1, 0] : Fin 2 → ℤ) ≤ ![0, 1]) := by
    rintro (h | h); exacts [absurd (h 1) (by decide), absurd (h 0) (by decide)]
  have hdD : symmEdist (latticeDigraph 2) ![0, 1] ![1, 0] = ⊤ := by
    rw [symmEdist_latticeDigraph]; simp [hncomp]
  have hdG : (latticeGraph 2).edist ![0, 1] ![1, 0] = 2 := by
    rw [edist_latticeGraph, Fin.sum_univ_two]; decide
  refine ⟨hd1, fun n m ↦ by ext ⟨q, γ⟩; simp [hd1], hdD, hdG, fun heq ↦ ?_⟩
  let x : Σ q : ℕ, ElementaryPath (Fin 2 → ℤ) q := ⟨1, ![![0, 1], ![1, 0]]⟩
  have hxG : x ∈ graphPathIndepSet (latticeGraph 2) 1 2 := by
    rw [mem_graphPathIndepSet_iff, isGraphIndepElemPath_iff]
    intro j; fin_cases j; simp [x, hdG]
  have h0 := (isIndepElemPath_iff.mp (heq.symm ▸ hxG)) 0
  simp [x, hdD] at h0

/-- Coordinate-insertion morphism `φ^t : latticeDigraph l → latticeDigraph (l + 1)` inserting `0`
at coordinate `t : Fin (l + 1)`. -/
def latticeInsertMorphism {l : ℕ} (t : Fin (l + 1)) :
    DigraphMorphism (latticeDigraph l) (latticeDigraph (l + 1)) where
  toFun z := t.insertNth 0 z
  map_adj' z z' h := by
    obtain ⟨i, rfl⟩ := (latticeDigraph_adj l z z').mp h
    refine .inl ⟨t.succAbove i, funext fun j ↦ ?_⟩
    refine t.succAboveCases (by simp) (fun k ↦ ?_) j
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Fin.succAbove_right_injective.ne hki]

@[simp] theorem latticeInsertMorphism_apply {l : ℕ} (t : Fin (l + 1)) (z : Fin l → ℤ) :
    latticeInsertMorphism t z = t.insertNth 0 z := by rfl

/-- Every coordinate-insertion morphism `latticeInsertMorphism t` is a directed and strong totally
geodesic embedding on `latticeDigraph`, and its underlying graph morphism is a strong totally
geodesic embedding on `latticeGraph`. -/
theorem isTotallyGeodesicEmbedding_latticeInsertMorphism {l : ℕ} (t : Fin (l + 1)) :
    (latticeInsertMorphism t).IsDirectedTotallyGeodesicEmbedding ∧
      (latticeInsertMorphism t).IsStrongTotallyGeodesicEmbedding ∧
      (latticeInsertMorphism t).toGraphMorphism.IsStrongTotallyGeodesicEmbedding := by
  have hsum : ∀ z z' : Fin l → ℤ,
      ∑ j : Fin (l + 1), (latticeInsertMorphism t z j - latticeInsertMorphism t z' j).natAbs =
        ∑ i : Fin l, (z i - z' i).natAbs := fun z z' ↦ by
    rw [Fin.sum_univ_succAbove _ t]; simp
  have hle : ∀ z z' : Fin l → ℤ, latticeInsertMorphism t z ≤ latticeInsertMorphism t z' ↔ z ≤ z' :=
    fun z z' ↦ by
      change (∀ j : Fin (l + 1), latticeInsertMorphism t z j ≤ latticeInsertMorphism t z' j) ↔ _
      rw [t.forall_iff_succAbove]; simp; rfl
  have hdir : (latticeInsertMorphism t).IsDirectedTotallyGeodesicEmbedding := fun z z' ↦ by
    simp only [edist_latticeDigraph, hle z z', hsum z' z]
  refine ⟨hdir, hdir.isStrongTotallyGeodesicEmbedding, fun z z' ↦ ?_⟩
  rw [DigraphMorphism.toGraphMorphism_apply, DigraphMorphism.toGraphMorphism_apply,
    ← latticeGraph_def, ← latticeGraph_def, edist_latticeGraph, edist_latticeGraph, hsum z z']

@[simp] theorem digraphPathConfSpace_cyclicDigraph (r k n : ℕ) (m : ℕ∞) :
    digraphPathConfSpace (cyclicDigraph r) k n m = graphPathConfSpace (cyclicGraph r) k n m := by
  ext v; simp

@[simp] theorem digraphPathIndepSet_cyclicDigraph (r n : ℕ) (m : ℕ∞) :
    digraphPathIndepSet (cyclicDigraph r) n m = graphPathIndepSet (cyclicGraph r) n m := by
  ext x; simp

/-- When `1 ≤ r` and `r < 2 * (n + 1)` (in particular when `2 * n > r`), all positive-length path
configuration spaces (`k = q + 2 ≥ 2`) of `cyclicDigraph r` are empty, and
`digraphPathIndepSet (cyclicDigraph r) n m` reduces to `0`-paths on `ZMod r`. -/
theorem digraphPathConfSpace_cyclicDigraph_succ_succ_eq_empty {r q n : ℕ} {m : ℕ∞}
    (hr : 1 ≤ r) (hn : r < 2 * (n + 1)) :
    digraphPathConfSpace (cyclicDigraph r) (q + 2) n m = ∅ ∧
      digraphPathIndepSet (cyclicDigraph r) n m = {x | x.1 = 0} := by
  have hmax : ∀ p p' : ZMod r, symmEdist (cyclicDigraph r) p p' ≤ n := fun p p' ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [Subsingleton.elim p p', symmEdist_self]; exact zero_le
    · have : NeZero r := ⟨by omega⟩
      rw [symmEdist_cyclicDigraph hr2, Nat.cast_le]
      have := ZMod.val_lt p; have := ZMod.val_lt p'; omega
  have hempty : ∀ s : ℕ, digraphPathConfSpace (cyclicDigraph r) (s + 2) n m = ∅ := fun s ↦ by
    ext γ
    simp only [Set.mem_empty_iff_false, iff_false, mem_digraphPathConfSpace_succ_iff,
      isIndepElemPath_iff, not_forall]
    exact ⟨0, fun h ↦ not_lt_of_ge (hmax _ _) h.1⟩
  refine ⟨hempty q, ?_⟩
  ext ⟨s, γ⟩; cases s with
  | zero => simp
  | succ s' =>
    rw [mem_digraphPathIndepSet_iff, ← mem_digraphPathConfSpace_succ_iff, hempty s']
    simp

/-- Alternating `q`-path `0, 2, 0, 2, ...` on `cyclicDigraph 4`. -/
def cyclicFourAlternatingPath (q : ℕ) : ElementaryPath (ZMod 4) q :=
  fun j ↦ if Even j.val then 0 else 2
lemma cyclicFourAlternatingPath_def (q : ℕ) :
    cyclicFourAlternatingPath q = fun j : Fin (q + 1) ↦ if Even j.val then (0 : ZMod 4) else 2 :=
  by rfl

/-- For every length `q : ℕ`, `cyclicFourAlternatingPath q` lies in
`digraphPathConfSpace (cyclicDigraph 4) (q + 1) 1 2` and `digraphPathIndepSet (cyclicDigraph 4) 1 2`
even when `q + 1 > 4`. -/
theorem cyclicFourAlternatingPath_mem (q : ℕ) :
    cyclicFourAlternatingPath q ∈ digraphPathConfSpace (cyclicDigraph 4) (q + 1) 1 2 ∧
      (⟨q, cyclicFourAlternatingPath q⟩ : Σ r : ℕ, ElementaryPath (ZMod 4) r) ∈
        digraphPathIndepSet (cyclicDigraph 4) 1 2 := by
  have hd02 : symmEdist (cyclicDigraph 4) 0 2 = 2 := by
    rw [symmEdist_cyclicDigraph (by decide)]; decide
  have hindep : IsIndepElemPath (cyclicDigraph 4) 1 2 (cyclicFourAlternatingPath q) := by
    rw [isIndepElemPath_iff]; intro j
    simp only [cyclicFourAlternatingPath_def, Fin.val_castSucc, Fin.val_succ, Nat.even_add_one]
    by_cases hj : Even j.val
    · simp [hj, hd02]
    · simp [hj, symmEdist_comm (cyclicDigraph 4) 2 0, hd02]
  exact ⟨mem_digraphPathConfSpace_succ_iff.mpr hindep, hindep⟩

end ConcretePathExamples

/-! ### 4. Underlying-Graph Persistence and Geodesic Functoriality -/

section UnderlyingGraphAndGeodesicFunctoriality
variable {V V' : Type*}

private lemma one_lt_edist_toSimpleGraphInclusive_iff {D : Digraph V} {u v : V} :
    (1 : ℕ∞) < D.toSimpleGraphInclusive.edist u v ↔ (1 : ℕ∞) < symmEdist D u v := by
  rw [one_lt_symmEdist_iff]
  refine ⟨fun h ↦ ⟨by rintro rfl; simp at h,
      fun hadj ↦ h.ne' (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)⟩,
    fun ⟨hne, hnadj⟩ ↦ lt_of_le_of_ne
      (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne))
      fun heq ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)⟩

theorem graphPathConfSpace_toSimpleGraphInclusive_top_subset (D : Digraph V) (k n : ℕ) :
    graphPathConfSpace D.toSimpleGraphInclusive k n ⊤ ⊆ digraphPathConfSpace D k n ⊤ :=
  fun v hv i j hij ↦ ⟨(hv i j hij).1.trans_le
    (edist_toSimpleGraphInclusive_le_symmEdist D (v i) (v j)), le_top⟩

theorem digraphPathConfSpace_one_subset_toSimpleGraphInclusive (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphPathConfSpace D k 1 m ⊆ graphPathConfSpace D.toSimpleGraphInclusive k 1 m :=
  fun v hv i j hij ↦ ⟨one_lt_edist_toSimpleGraphInclusive_iff.mpr (hv i j hij).1,
    (edist_toSimpleGraphInclusive_le_symmEdist D (v i) (v j)).trans (hv i j hij).2⟩

@[simp] theorem graphPathConfSpace_toSimpleGraphInclusive_one_top (D : Digraph V) (k : ℕ) :
    graphPathConfSpace D.toSimpleGraphInclusive k 1 ⊤ = digraphPathConfSpace D k 1 ⊤ :=
  Set.Subset.antisymm (graphPathConfSpace_toSimpleGraphInclusive_top_subset D k 1)
    (digraphPathConfSpace_one_subset_toSimpleGraphInclusive D k ⊤)

/-- Persistent `ℤ₂`-equivariant inclusion `I_{\vec G, k}(n / 2, ∞)` from underlying-graph to
digraph path configuration spaces at `m = ⊤`. -/
def graphToDigraphPathConfIncl (D : Digraph V) (k n : ℕ) :
    graphPathConfSpace D.toSimpleGraphInclusive k n ⊤ → digraphPathConfSpace D k n ⊤ :=
  Set.inclusion (graphPathConfSpace_toSimpleGraphInclusive_top_subset D k n)

/-- Persistent `ℤ₂`-equivariant inclusion `J_{\vec G, k}(1 / 2, m / 2)` from digraph to
underlying-graph path configuration spaces at `n = 1`. -/
def digraphToGraphPathConfIncl (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphPathConfSpace D k 1 m → graphPathConfSpace D.toSimpleGraphInclusive k 1 m :=
  Set.inclusion (digraphPathConfSpace_one_subset_toSimpleGraphInclusive D k m)

@[simp] theorem val_graphToDigraphPathConfIncl (D : Digraph V) (k n : ℕ)
    (x : graphPathConfSpace D.toSimpleGraphInclusive k n ⊤) :
    (graphToDigraphPathConfIncl D k n x).1 = x.1 := by rfl
@[simp] theorem val_digraphToGraphPathConfIncl (D : Digraph V) (k : ℕ) (m : ℕ∞)
    (x : digraphPathConfSpace D k 1 m) :
    (digraphToGraphPathConfIncl D k m x).1 = x.1 := by rfl

/-- Unordered path configuration orbit space `digraphPathConfSpace D k n m / ℤ₂`. -/
abbrev digraphUnorderedPathConfSpace (D : Digraph V) (k n : ℕ) (m : ℕ∞) :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (digraphPathConfSpace D k n m)

/-- Unordered path configuration orbit space `graphPathConfSpace G k n m / ℤ₂`. -/
abbrev graphUnorderedPathConfSpace (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (graphPathConfSpace G k n m)

/-- Canonical `ℤ₂`-quotient projection on `digraphPathConfSpace D k n m`. -/
def digraphPathConfQuotProj (D : Digraph V) (k n : ℕ) (m : ℕ∞) :
    digraphPathConfSpace D k n m → digraphUnorderedPathConfSpace D k n m := Quotient.mk''

/-- Canonical `ℤ₂`-quotient projection on `graphPathConfSpace G k n m`. -/
def graphPathConfQuotProj (G : SimpleGraph V) (k n : ℕ) (m : ℕ∞) :
    graphPathConfSpace G k n m → graphUnorderedPathConfSpace G k n m := Quotient.mk''

/-- Induced map `\bar I_{\vec G, k}(n / 2, ∞)` on `ℤ₂`-orbit path configuration spaces. -/
def graphToDigraphUnorderedPathConfMap (D : Digraph V) (k n : ℕ) :
    graphUnorderedPathConfSpace D.toSimpleGraphInclusive k n ⊤ →
      digraphUnorderedPathConfSpace D k n ⊤ :=
  Quotient.map' (graphToDigraphPathConfIncl D k n) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, Subtype.ext (by simpa using congrArg Subtype.val hg)⟩

/-- Induced map `\bar J_{\vec G, k}(1 / 2, m / 2)` on `ℤ₂`-orbit path configuration spaces. -/
def digraphToGraphUnorderedPathConfMap (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphUnorderedPathConfSpace D k 1 m →
      graphUnorderedPathConfSpace D.toSimpleGraphInclusive k 1 m :=
  Quotient.map' (digraphToGraphPathConfIncl D k m) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, Subtype.ext (by simpa using congrArg Subtype.val hg)⟩

/-- Persistent `ℤ₂`-equivariance, mutual inverse property at `(1, ⊤)`, metric comparison (and exact
isometry when `symmEdist = edist`), and commuting `ℤ₂`-quotient squares for
`graphToDigraphPathConfIncl` and `digraphToGraphPathConfIncl`. -/
theorem underlyingGraphPathConf_persistence_spec (D : Digraph V) (k : ℕ) :
    (∀ n : ℕ, Injective (graphToDigraphPathConfIncl D k n) ∧
      Injective (graphToDigraphUnorderedPathConfMap D k n)) ∧
      (∀ m : ℕ∞, Injective (digraphToGraphPathConfIncl D k m) ∧
        Injective (digraphToGraphUnorderedPathConfMap D k m)) ∧
      (∀ (n : ℕ) (g : Multiplicative (ZMod 2))
        (x : graphPathConfSpace D.toSimpleGraphInclusive k n ⊤),
        graphToDigraphPathConfIncl D k n (g • x) = g • graphToDigraphPathConfIncl D k n x) ∧
      (∀ (m : ℕ∞) (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k 1 m),
        digraphToGraphPathConfIncl D k m (g • x) = g • digraphToGraphPathConfIncl D k m x) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (x : graphPathConfSpace D.toSimpleGraphInclusive k n₂ ⊤),
        digraphPathConfInclLeft hn (graphToDigraphPathConfIncl D k n₂ x) =
          graphToDigraphPathConfIncl D k n₁ (graphPathConfInclLeft hn x)) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) (x : digraphPathConfSpace D k 1 m₁),
        graphPathConfInclRight hm (digraphToGraphPathConfIncl D k m₁ x) =
          digraphToGraphPathConfIncl D k m₂ (digraphPathConfInclRight hm x)) ∧
      (∀ x : digraphPathConfSpace D k 1 ⊤,
        graphToDigraphPathConfIncl D k 1 (digraphToGraphPathConfIncl D k ⊤ x) = x) ∧
      (∀ y : graphPathConfSpace D.toSimpleGraphInclusive k 1 ⊤,
        digraphToGraphPathConfIncl D k ⊤ (graphToDigraphPathConfIncl D k 1 y) = y) ∧
      (∀ (n : ℕ) (x y : graphPathConfSpace D.toSimpleGraphInclusive k n ⊤),
        graphTupleEdist D.toSimpleGraphInclusive x.1 y.1 ≤
          digraphTupleEdist D (graphToDigraphPathConfIncl D k n x).1
            (graphToDigraphPathConfIncl D k n y).1) ∧
      ((∀ u v : V, symmEdist D u v = D.toSimpleGraphInclusive.edist u v) →
        ∀ (n : ℕ) (x y : graphPathConfSpace D.toSimpleGraphInclusive k n ⊤),
          digraphTupleEdist D (graphToDigraphPathConfIncl D k n x).1
            (graphToDigraphPathConfIncl D k n y).1 =
            graphTupleEdist D.toSimpleGraphInclusive x.1 y.1) ∧
      (∀ (n : ℕ) (x : graphPathConfSpace D.toSimpleGraphInclusive k n ⊤),
        digraphPathConfQuotProj D k n ⊤ (graphToDigraphPathConfIncl D k n x) =
          graphToDigraphUnorderedPathConfMap D k n
            (graphPathConfQuotProj D.toSimpleGraphInclusive k n ⊤ x)) ∧
      (∀ (m : ℕ∞) (x : digraphPathConfSpace D k 1 m),
        graphPathConfQuotProj D.toSimpleGraphInclusive k 1 m (digraphToGraphPathConfIncl D k m x) =
          digraphToGraphUnorderedPathConfMap D k m (digraphPathConfQuotProj D k 1 m x)) := by
  refine ⟨fun n ↦ ⟨by unfold graphToDigraphPathConfIncl; exact Set.inclusion_injective _, ?_⟩,
    fun m ↦ ⟨by unfold digraphToGraphPathConfIncl; exact Set.inclusion_injective _, ?_⟩,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ x y ↦ graphTupleEdist_toSimpleGraphInclusive_le D x.1 y.1,
    fun hd _ x y ↦ by simp [digraphTupleEdist_def, graphTupleEdist_def, hd],
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · refine Quotient.ind₂' fun x y h ↦ ?_
    obtain ⟨g, hg⟩ := Quotient.exact' h
    exact Quotient.sound' ⟨g, Subtype.ext (by simpa using congrArg Subtype.val hg)⟩
  · refine Quotient.ind₂' fun x y h ↦ ?_
    obtain ⟨g, hg⟩ := Quotient.exact' h
    exact Quotient.sound' ⟨g, Subtype.ext (by simpa using congrArg Subtype.val hg)⟩

/-- On `outForkFinThree` (`0 ← 1 → 2`), `![0, 2]` and `![2, 0]` belong to
`graphPathConfSpace outForkFinThree.toSimpleGraphInclusive 2 1 ⊤`, yet `graphTupleEdist = 2` while
`digraphTupleEdist = ⊤`, refuting metric isometry in general. -/
theorem outForkFinThree_pathConfIncl_not_isometry :
    (![0, 2] : Fin 2 → Fin 3) ∈
      graphPathConfSpace outForkFinThree.toSimpleGraphInclusive 2 1 ⊤ ∧
      (![2, 0] : Fin 2 → Fin 3) ∈
        graphPathConfSpace outForkFinThree.toSimpleGraphInclusive 2 1 ⊤ ∧
      graphTupleEdist outForkFinThree.toSimpleGraphInclusive (![0, 2] : Fin 2 → Fin 3) ![2, 0] =
        2 ∧
      digraphTupleEdist outForkFinThree (![0, 2] : Fin 2 → Fin 3) ![2, 0] = ⊤ := by
  have hsymm02 := outForkFinThree_preconnected_and_not_pathConnected.2.2.1
  have hed02 : outForkFinThree.toSimpleGraphInclusive.edist 0 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hadj01 : outForkFinThree.toSimpleGraphInclusive.Adj 0 1 :=
        ⟨by decide, .inr ⟨rfl, .inl rfl⟩⟩
      have hadj12 : outForkFinThree.toSimpleGraphInclusive.Adj 1 2 :=
        ⟨by decide, .inl ⟨rfl, .inr rfl⟩⟩
      have htr : outForkFinThree.toSimpleGraphInclusive.edist 0 2 ≤
          outForkFinThree.toSimpleGraphInclusive.edist 0 1 +
            outForkFinThree.toSimpleGraphInclusive.edist 1 2 := SimpleGraph.edist_triangle
      rwa [SimpleGraph.edist_eq_one_iff_adj.mpr hadj01,
        SimpleGraph.edist_eq_one_iff_adj.mpr hadj12, show (1 : ℕ∞) + 1 = 2 from rfl] at htr
    · have hgt1 : ((1 : ℕ) : ℕ∞) < outForkFinThree.toSimpleGraphInclusive.edist 0 2 := by
        rw [Nat.cast_one, one_lt_edist_toSimpleGraphInclusive_iff, hsymm02]
        exact ENat.natCast_lt_top 1
      cases h : outForkFinThree.toSimpleGraphInclusive.edist 0 2 with
      | top => exact le_top
      | coe k =>
        have hk : 1 < k := Nat.cast_lt.mp (h ▸ hgt1)
        change ((2 : ℕ) : ℕ∞) ≤ (k : ℕ)
        exact Nat.cast_le.mpr (by omega)
  have hmem02 : (![0, 2] : Fin 2 → Fin 3) ∈
      graphPathConfSpace outForkFinThree.toSimpleGraphInclusive 2 1 ⊤ := by
    rw [mem_graphPathConfSpace_succ_iff, isGraphIndepElemPath_iff]
    intro j; fin_cases j; simp [hed02]
  refine ⟨hmem02, by simpa using comp_rev_mem_graphPathConfSpace_iff.mpr hmem02, ?_, ?_⟩
  · rw [graphTupleEdist_def, ciSup_eq_of_forall_le_of_forall_lt_exists_gt]
    · intro i; fin_cases i; exacts [hed02.le, SimpleGraph.edist_comm.trans_le hed02.le]
    · intro w hw; exact ⟨0, by simpa [hed02] using hw⟩
  · rw [digraphTupleEdist_def, eq_top_iff]
    exact hsymm02 ▸ le_iSup (fun i : Fin 2 ↦ symmEdist outForkFinThree (![0, 2] i) (![2, 0] i)) 0

/-- Persistent inclusion `I_{\vec G}(n / 2, ∞)` from `graphPathIndepSet` to
`digraphPathIndepSet`. -/
def graphToDigraphPathIndepIncl (D : Digraph V) (n : ℕ) :
    graphPathIndepSet D.toSimpleGraphInclusive n ⊤ → digraphPathIndepSet D n ⊤ :=
  Set.inclusion fun ⟨q, _⟩ h ↦ mem_digraphPathConfSpace_succ_iff.mp <|
    graphPathConfSpace_toSimpleGraphInclusive_top_subset D (q + 1) n
      (mem_graphPathConfSpace_succ_iff.mpr h)

/-- Persistent inclusion `J_{\vec G}(1 / 2, m / 2)` from `digraphPathIndepSet` to
`graphPathIndepSet`. -/
def digraphToGraphPathIndepIncl (D : Digraph V) (m : ℕ∞) :
    digraphPathIndepSet D 1 m → graphPathIndepSet D.toSimpleGraphInclusive 1 m :=
  Set.inclusion fun ⟨q, _⟩ h ↦ mem_graphPathConfSpace_succ_iff.mp <|
    digraphPathConfSpace_one_subset_toSimpleGraphInclusive D (q + 1) m
      (mem_digraphPathConfSpace_succ_iff.mpr h)

/-- `graphToDigraphPathIndepIncl` and `digraphToGraphPathIndepIncl` are injective,
`ℤ₂`-equivariant, persistent in `n` and `m`, and mutually inverse identities at `(1, ⊤)`. -/
theorem underlyingGraphPathIndep_persistence_spec (D : Digraph V) :
    (∀ n : ℕ, Injective (graphToDigraphPathIndepIncl D n)) ∧
      (∀ m : ℕ∞, Injective (digraphToGraphPathIndepIncl D m)) ∧
      (∀ (n : ℕ) (g : Multiplicative (ZMod 2))
        (x : graphPathIndepSet D.toSimpleGraphInclusive n ⊤),
        graphToDigraphPathIndepIncl D n (g • x) = g • graphToDigraphPathIndepIncl D n x) ∧
      (∀ (m : ℕ∞) (g : Multiplicative (ZMod 2)) (x : digraphPathIndepSet D 1 m),
        digraphToGraphPathIndepIncl D m (g • x) = g • digraphToGraphPathIndepIncl D m x) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (x : graphPathIndepSet D.toSimpleGraphInclusive n₂ ⊤),
        digraphPathIndepInclLeft hn (graphToDigraphPathIndepIncl D n₂ x) =
          graphToDigraphPathIndepIncl D n₁ (graphPathIndepInclLeft hn x)) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) (x : digraphPathIndepSet D 1 m₁),
        graphPathIndepInclRight hm (digraphToGraphPathIndepIncl D m₁ x) =
          digraphToGraphPathIndepIncl D m₂ (digraphPathIndepInclRight hm x)) ∧
      (∀ x : digraphPathIndepSet D 1 ⊤,
        graphToDigraphPathIndepIncl D 1 (digraphToGraphPathIndepIncl D ⊤ x) = x) ∧
      (∀ y : graphPathIndepSet D.toSimpleGraphInclusive 1 ⊤,
        digraphToGraphPathIndepIncl D ⊤ (graphToDigraphPathIndepIncl D 1 y) = y) := by
  exact ⟨fun _ ↦ by unfold graphToDigraphPathIndepIncl; exact Set.inclusion_injective _,
    fun _ ↦ by unfold digraphToGraphPathIndepIncl; exact Set.inclusion_injective _,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'}

/-- Map on `digraphPathConfSpace` induced by a strong totally geodesic digraph immersion. -/
def pathConfMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : digraphPathConfSpace D k n m) : digraphPathConfSpace D' k n m :=
  ⟨φ ∘ x.1, fun i j hij ↦ by
    have hv := x.2 i j hij; have heq := hφ (x.1 i) (x.1 j) (hv.2.trans hm)
    exact ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩

@[simp] theorem val_pathConfMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : digraphPathConfSpace D k n m) : (pathConfMapImmersion hφ k n hm x).1 = φ ∘ x.1 := by rfl

/-- Map on `digraphPathConfSpace` induced by a strong totally geodesic digraph embedding. -/
def pathConfMapEmbedding {φ : DigraphMorphism D D'} (hφ : φ.IsStrongTotallyGeodesicEmbedding)
    (k n : ℕ) (m : ℕ∞) (x : digraphPathConfSpace D k n m) : digraphPathConfSpace D' k n m :=
  ⟨φ ∘ x.1, fun i j hij ↦ by
    have hv := x.2 i j hij; have heq := hφ (x.1 i) (x.1 j); exact ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩

@[simp] theorem val_pathConfMapEmbedding {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : digraphPathConfSpace D k n m) : (pathConfMapEmbedding hφ k n m x).1 = φ ∘ x.1 := by rfl

/-- Map on `digraphPathIndepSet` induced by a strong totally geodesic digraph immersion. -/
def pathIndepMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : digraphPathIndepSet D n m) : digraphPathIndepSet D' n m :=
  ⟨⟨x.1.1, φ ∘ x.1.2⟩, mem_digraphPathConfSpace_succ_iff.mp
    (pathConfMapImmersion hφ (x.1.1 + 1) n hm
      ⟨x.1.2, mem_digraphPathConfSpace_succ_iff.mpr x.2⟩).2⟩

/-- Map on `digraphPathIndepSet` induced by a strong totally geodesic digraph embedding. -/
def pathIndepMapEmbedding {φ : DigraphMorphism D D'} (hφ : φ.IsStrongTotallyGeodesicEmbedding)
    (n : ℕ) (m : ℕ∞) (x : digraphPathIndepSet D n m) : digraphPathIndepSet D' n m :=
  ⟨⟨x.1.1, φ ∘ x.1.2⟩, mem_digraphPathConfSpace_succ_iff.mp
    (pathConfMapEmbedding hφ (x.1.1 + 1) n m
      ⟨x.1.2, mem_digraphPathConfSpace_succ_iff.mpr x.2⟩).2⟩

/-- Functoriality, `ℤ₂`-equivariance, double-persistence, and local tuple isometry on pairs within
tuple distance `m₀` for strong totally geodesic digraph immersions. -/
theorem pathConfMapImmersion_spec {φ : DigraphMorphism D D'} {m₀ k n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (himm : φ.IsStrongTotallyGeodesicImmersion m₀) (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) :
    (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k n₁ m₂),
      pathConfMapImmersion himm k n₁ hm₂ (g • x) = g • pathConfMapImmersion himm k n₁ hm₂ x) ∧
      (∀ x y : digraphPathConfSpace D k n₁ m₂, digraphTupleEdist D x.1 y.1 ≤ m₀ →
        digraphTupleEdist D' (pathConfMapImmersion himm k n₁ hm₂ x).1
          (pathConfMapImmersion himm k n₁ hm₂ y).1 = digraphTupleEdist D x.1 y.1) ∧
      (∀ x : digraphPathConfSpace D k n₂ m₂,
        digraphPathConfInclLeft hn (pathConfMapImmersion himm k n₂ hm₂ x) =
          pathConfMapImmersion himm k n₁ hm₂ (digraphPathConfInclLeft hn x)) ∧
      (∀ x : digraphPathConfSpace D k n₁ m₁,
        digraphPathConfInclRight hm₁₂ (pathConfMapImmersion himm k n₁ (hm₁₂.trans hm₂) x) =
          pathConfMapImmersion himm k n₁ hm₂ (digraphPathConfInclRight hm₁₂ x)) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathIndepSet D n₁ m₂),
        pathIndepMapImmersion himm n₁ hm₂ (g • x) = g • pathIndepMapImmersion himm n₁ hm₂ x) := by
  refine ⟨fun g x ↦ Subtype.ext (comp_tupleRevAct φ g x.1), fun x y hle ↦ ?_,
    fun _ ↦ rfl, fun _ ↦ rfl,
    fun g x ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (comp_tupleRevAct φ g x.1.2)))⟩
  simp only [val_pathConfMapImmersion, digraphTupleEdist_def]
  exact iSup_congr fun i ↦ (himm (x.1 i) (y.1 i)
    ((le_iSup (fun j : Fin k ↦ symmEdist D (x.1 j) (y.1 j)) i).trans hle)).symm

/-- Global injectivity, `ℤ₂`-equivariance, double-persistence, and global tuple isometry for
strong totally geodesic digraph embeddings. -/
theorem pathConfMapEmbedding_spec {φ : DigraphMorphism D D'}
    (hemb : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞) :
    Injective (pathConfMapEmbedding hemb k n m) ∧
      Injective (pathIndepMapEmbedding hemb n m) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k n m),
        pathConfMapEmbedding hemb k n m (g • x) = g • pathConfMapEmbedding hemb k n m x) ∧
      (∀ x y : digraphPathConfSpace D k n m,
        digraphTupleEdist D' (pathConfMapEmbedding hemb k n m x).1
          (pathConfMapEmbedding hemb k n m y).1 = digraphTupleEdist D x.1 y.1) := by
  refine ⟨fun x y h ↦ Subtype.ext (funext fun i ↦ hemb.injective
      (congrFun (congrArg Subtype.val h) i)),
    fun x y h ↦ ?_, fun g x ↦ Subtype.ext (comp_tupleRevAct φ g x.1),
    fun x y ↦ by simp [digraphTupleEdist_def, ← hemb _ _]⟩
  have hfst : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) h
  rcases x with ⟨⟨q, γ⟩, hx⟩; rcases y with ⟨⟨q', η⟩, hy⟩; subst hfst
  have hsnd : φ ∘ γ = φ ∘ η := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ hemb.injective (congrFun hsnd i))))

end DigraphMorphism

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Map on `graphPathConfSpace` induced by a strong totally geodesic graph immersion. -/
def pathConfMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : graphPathConfSpace G k n m) : graphPathConfSpace G' k n m :=
  ⟨ψ ∘ x.1, fun i j hij ↦ by
    have hv := x.2 i j hij; have heq := hψ (x.1 i) (x.1 j) (hv.2.trans hm)
    exact ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩

@[simp] theorem val_pathConfMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : graphPathConfSpace G k n m) : (pathConfMapImmersion hψ k n hm x).1 = ψ ∘ x.1 := by rfl

/-- Map on `graphPathConfSpace` induced by a strong totally geodesic graph embedding. -/
def pathConfMapEmbedding {ψ : GraphMorphism G G'} (hψ : ψ.IsStrongTotallyGeodesicEmbedding)
    (k n : ℕ) (m : ℕ∞) (x : graphPathConfSpace G k n m) : graphPathConfSpace G' k n m :=
  ⟨ψ ∘ x.1, fun i j hij ↦ by
    have hv := x.2 i j hij; have heq := hψ (x.1 i) (x.1 j); exact ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩

@[simp] theorem val_pathConfMapEmbedding {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : graphPathConfSpace G k n m) : (pathConfMapEmbedding hψ k n m x).1 = ψ ∘ x.1 := by rfl

/-- Map on `graphPathIndepSet` induced by a strong totally geodesic graph immersion. -/
def pathIndepMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) {m : ℕ∞} (hm : m ≤ m₀)
    (x : graphPathIndepSet G n m) : graphPathIndepSet G' n m :=
  ⟨⟨x.1.1, ψ ∘ x.1.2⟩, mem_graphPathConfSpace_succ_iff.mp
    (pathConfMapImmersion hψ (x.1.1 + 1) n hm
      ⟨x.1.2, mem_graphPathConfSpace_succ_iff.mpr x.2⟩).2⟩

/-- Map on `graphPathIndepSet` induced by a strong totally geodesic graph embedding. -/
def pathIndepMapEmbedding {ψ : GraphMorphism G G'} (hψ : ψ.IsStrongTotallyGeodesicEmbedding)
    (n : ℕ) (m : ℕ∞) (x : graphPathIndepSet G n m) : graphPathIndepSet G' n m :=
  ⟨⟨x.1.1, ψ ∘ x.1.2⟩, mem_graphPathConfSpace_succ_iff.mp
    (pathConfMapEmbedding hψ (x.1.1 + 1) n m
      ⟨x.1.2, mem_graphPathConfSpace_succ_iff.mpr x.2⟩).2⟩

/-- Functoriality, `ℤ₂`-equivariance, double-persistence, and local tuple isometry for strong
totally geodesic graph immersions. -/
theorem pathConfMapImmersion_spec {ψ : GraphMorphism G G'} {m₀ k n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (himm : ψ.IsStrongTotallyGeodesicImmersion m₀) (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) :
    (∀ (g : Multiplicative (ZMod 2)) (x : graphPathConfSpace G k n₁ m₂),
      pathConfMapImmersion himm k n₁ hm₂ (g • x) = g • pathConfMapImmersion himm k n₁ hm₂ x) ∧
      (∀ x y : graphPathConfSpace G k n₁ m₂, graphTupleEdist G x.1 y.1 ≤ m₀ →
        graphTupleEdist G' (pathConfMapImmersion himm k n₁ hm₂ x).1
          (pathConfMapImmersion himm k n₁ hm₂ y).1 = graphTupleEdist G x.1 y.1) ∧
      (∀ x : graphPathConfSpace G k n₂ m₂,
        graphPathConfInclLeft hn (pathConfMapImmersion himm k n₂ hm₂ x) =
          pathConfMapImmersion himm k n₁ hm₂ (graphPathConfInclLeft hn x)) ∧
      (∀ x : graphPathConfSpace G k n₁ m₁,
        graphPathConfInclRight hm₁₂ (pathConfMapImmersion himm k n₁ (hm₁₂.trans hm₂) x) =
          pathConfMapImmersion himm k n₁ hm₂ (graphPathConfInclRight hm₁₂ x)) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : graphPathIndepSet G n₁ m₂),
        pathIndepMapImmersion himm n₁ hm₂ (g • x) = g • pathIndepMapImmersion himm n₁ hm₂ x) := by
  refine ⟨fun g x ↦ Subtype.ext (comp_tupleRevAct ψ g x.1), fun x y hle ↦ ?_,
    fun _ ↦ rfl, fun _ ↦ rfl,
    fun g x ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (comp_tupleRevAct ψ g x.1.2)))⟩
  simp only [val_pathConfMapImmersion, graphTupleEdist_def]
  exact iSup_congr fun i ↦ (himm (x.1 i) (y.1 i)
    ((le_iSup (fun j : Fin k ↦ G.edist (x.1 j) (y.1 j)) i).trans hle)).symm

/-- Global injectivity, `ℤ₂`-equivariance, and global tuple isometry for strong totally geodesic
graph embeddings. -/
theorem pathConfMapEmbedding_spec {ψ : GraphMorphism G G'}
    (hemb : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞) :
    Injective (pathConfMapEmbedding hemb k n m) ∧
      Injective (pathIndepMapEmbedding hemb n m) ∧
      (∀ (g : Multiplicative (ZMod 2)) (x : graphPathConfSpace G k n m),
        pathConfMapEmbedding hemb k n m (g • x) = g • pathConfMapEmbedding hemb k n m x) ∧
      (∀ x y : graphPathConfSpace G k n m,
        graphTupleEdist G' (pathConfMapEmbedding hemb k n m x).1
          (pathConfMapEmbedding hemb k n m y).1 = graphTupleEdist G x.1 y.1) := by
  refine ⟨fun x y h ↦ Subtype.ext (funext fun i ↦ hemb.injective
      (congrFun (congrArg Subtype.val h) i)),
    fun x y h ↦ ?_, fun g x ↦ Subtype.ext (comp_tupleRevAct ψ g x.1),
    fun x y ↦ by simp [graphTupleEdist_def, ← hemb _ _]⟩
  have hfst : x.1.1 = y.1.1 := congrArg (fun z ↦ z.1.1) h
  rcases x with ⟨⟨q, γ⟩, hx⟩; rcases y with ⟨⟨q', η⟩, hy⟩; subst hfst
  have hsnd : ψ ∘ γ = ψ ∘ η := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ hemb.injective (congrFun hsnd i))))

end GraphMorphism

/-- Coordinate-insertion morphisms `latticeInsertMorphism t` induce globally injective
double-persistent embeddings on `digraphPathIndepSet (latticeDigraph l) n m`. -/
theorem latticeInsertMorphism_pathIndepMapEmbedding_injective {l : ℕ} (t : Fin (l + 1)) (n : ℕ)
    (m : ℕ∞) :
    Injective ((latticeInsertMorphism t).pathIndepMapEmbedding
      (isTotallyGeodesicEmbedding_latticeInsertMorphism t).2.1 n m) :=
  ((latticeInsertMorphism t).pathConfMapEmbedding_spec
    (isTotallyGeodesicEmbedding_latticeInsertMorphism t).2.1 1 n m).2.1

/-- On `lineToCyclicMorphism 6` (`m₀ = 3, k = 2, n = 1, m = 2`), `![0, 2]` and `![6, 8]` in
`digraphPathConfSpace lineDigraph 2 1 2` collide under `pathConfMapImmersion` and
`pathIndepMapImmersion`, refuting global injectivity and global tuple isometry for non-injective
immersions. -/
theorem lineToCyclicMorphism_six_pathConfMapImmersion_not_injective :
    ∃ himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3,
      let hm : (2 : ℕ∞) ≤ (3 : ℕ) := by decide
      ¬ Injective ((lineToCyclicMorphism 6).pathConfMapImmersion himm 2 1 hm) ∧
        ¬ Injective ((lineToCyclicMorphism 6).pathIndepMapImmersion himm 1 hm) ∧
        ∃ x y : digraphPathConfSpace lineDigraph 2 1 2,
          digraphTupleEdist (cyclicDigraph 6)
            ((lineToCyclicMorphism 6).pathConfMapImmersion himm 2 1 hm x).1
            ((lineToCyclicMorphism 6).pathConfMapImmersion himm 2 1 hm y).1 ≠
            digraphTupleEdist lineDigraph x.1 y.1 := by
  have himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3 :=
    (isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff (by decide)).mpr (by decide)
  refine ⟨himm, ?_⟩
  intro hm
  have hx : (![0, 2] : Fin 2 → ℤ) ∈ digraphPathConfSpace lineDigraph 2 1 2 := by
    rw [mem_digraphPathConfSpace_succ_iff, isIndepElemPath_lineDigraph_iff]
    intro j; fin_cases j; decide
  have hy : (![6, 8] : Fin 2 → ℤ) ∈ digraphPathConfSpace lineDigraph 2 1 2 := by
    rw [mem_digraphPathConfSpace_succ_iff, isIndepElemPath_lineDigraph_iff]
    intro j; fin_cases j; decide
  let x : digraphPathConfSpace lineDigraph 2 1 2 := ⟨![0, 2], hx⟩
  let y : digraphPathConfSpace lineDigraph 2 1 2 := ⟨![6, 8], hy⟩
  have hxy_ne : x ≠ y := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [x, y] at h0
  have hmap_eq : (lineToCyclicMorphism 6).pathConfMapImmersion himm 2 1 hm x =
      (lineToCyclicMorphism 6).pathConfMapImmersion himm 2 1 hm y := by
    refine Subtype.ext (funext fun i ↦ ?_)
    simp only [DigraphMorphism.val_pathConfMapImmersion, comp_apply,
      lineToCyclicMorphism_apply, x, y]
    fin_cases i <;> decide
  refine ⟨fun hinj ↦ hxy_ne (hinj hmap_eq), fun hinj ↦ ?_, x, y, ?_⟩
  · let x' : digraphPathIndepSet lineDigraph 1 2 :=
      ⟨⟨1, ![0, 2]⟩, mem_digraphPathConfSpace_succ_iff.mp hx⟩
    let y' : digraphPathIndepSet lineDigraph 1 2 :=
      ⟨⟨1, ![6, 8]⟩, mem_digraphPathConfSpace_succ_iff.mp hy⟩
    have hmap' : (lineToCyclicMorphism 6).pathIndepMapImmersion himm 1 hm x' =
        (lineToCyclicMorphism 6).pathIndepMapImmersion himm 1 hm y' :=
      Subtype.ext (Sigma.ext rfl (heq_of_eq (congrArg Subtype.val hmap_eq)))
    have heq' := hinj hmap'
    have hsnd : (![0, 2] : Fin 2 → ℤ) = ![6, 8] :=
      eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val heq')).2
    exact absurd (congrFun hsnd 0) (by decide)
  · rw [hmap_eq, digraphTupleEdist_self]
    exact fun h0 ↦ hxy_ne (Subtype.ext (digraphTupleEdist_eq_zero_iff.mp h0.symm))

end UnderlyingGraphAndGeodesicFunctoriality

end Papers.arxiv_2504_15126
