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

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Papers.arxiv_2504_15126.ConfigurationIndep
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Underlying-Graph Persistence and Geodesic Functoriality for Configurations and Independence

Formalization of Sections 3.2–3.3 and Theorems 1.1–1.2 (`\label{ssa-3.2}`, `\label{ssa-3.3}`,
`\label{th-main-intro-1}`, `\label{th-main-intro-2}`) of Shiquan Ren, *Topological persistence of
configuration spaces and independence complexes for digraphs* (`arXiv:2504.15126`), under standard
Lean axioms on canonical `Digraph`, `SimpleGraph`, and `AbstractSimplicialComplex` carriers:
underlying-graph persistence (`graphToDigraphConfIncl`, `digraphToGraphConfIncl`,
`graphToDigraphIndepComplexMap`, `digraphToGraphIndepComplexMap`, `mainIntro1`), simplicial
homology maps, and strong totally geodesic functoriality (`mainIntro2`, `mainIntro2_graph`).

## Main declarations

- `Papers.«arxiv-2504.15126».graphToDigraphConfIncl`,
  `Papers.«arxiv-2504.15126».digraphToGraphConfIncl`,
  `Papers.«arxiv-2504.15126».graphToDigraphUnorderedConfMap`,
  `Papers.«arxiv-2504.15126».digraphToGraphUnorderedConfMap`,
  `Papers.«arxiv-2504.15126».graphToDigraphIndepComplexMap`,
  `Papers.«arxiv-2504.15126».digraphToGraphIndepComplexMap`,
  `Papers.«arxiv-2504.15126».graphToDigraphIndepHomologyMap`,
  `Papers.«arxiv-2504.15126».digraphToGraphIndepHomologyMap`,
  `Papers.«arxiv-2504.15126».mainIntro1`,
  `Papers.«arxiv-2504.15126».zigzagDigraph_confIncl_not_isometry`
- `Papers.«arxiv-2504.15126».DigraphMorphism.confMapImmersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.confMapEmbedding`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.indepMapImmersion`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.indepMapEmbedding`,
  `Papers.«arxiv-2504.15126».mainIntro2`,
  `Papers.«arxiv-2504.15126».mainIntro2_graph`,
  `Papers.«arxiv-2504.15126».lineToCyclicMorphism_six_confMapImmersion_counterexamples`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`):
  - `\label{pr-3.a1}`, `\label{le-99.01}`, `\label{pr-3.v1}`, `\label{eq-3.c79}`,
    `\label{th-main-intro-1}`: underlying-graph persistence and `mainIntro1`.
  - `\label{le-9.a1q}`, `\label{co-bza2}`, `\label{co-na-1}`, `\label{co-au-1}`,
    `\label{le-9.au-1q}`, `\label{co-au-bza2}`, `\label{co-au-na-1}`, `\label{co-au-2}`,
    `\label{th-main-intro-2}`: `mainIntro2`, `mainIntro2_graph`.
-/

public section

namespace Papers.arxiv_2504_15126

open Function CategoryTheory
open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti (orderedSimplicialChainComplex orderedSimplicialChainComplexMap)
open HomologicalComplex (homologyMap)

private def permQuotMap {W W' : Type*} {k : ℕ} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    (f : S₁ → S₂) (hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) S₁ →
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) S₂ :=
  Quotient.map' f fun _ _ ⟨σ, hσ⟩ ↦ ⟨σ, (hact σ _).symm.trans (congrArg f hσ)⟩
private lemma permQuotMap_mk {W W' : Type*} {k : ℕ} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    (f : S₁ → S₂) (hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x) (x : S₁) :
    permQuotMap f hact (Quotient.mk'' x) = Quotient.mk'' (f x) := rfl
private lemma permQuotMap_inj {W W' : Type*} {k : ℕ} {S₁ : Set (Fin k → W)} {S₂ : Set (Fin k → W')}
    [MulAction (Equiv.Perm (Fin k)) S₁] [MulAction (Equiv.Perm (Fin k)) S₂]
    {f : S₁ → S₂} {hact : ∀ (σ : Equiv.Perm (Fin k)) (x : S₁), f (σ • x) = σ • f x}
    (hf : Injective f) : Injective (permQuotMap f hact) :=
  Quotient.ind₂' fun _ y hxy ↦
    let ⟨σ, hσ⟩ := Quotient.exact' hxy; Quotient.sound' ⟨σ, hf ((hact σ y).trans hσ)⟩

/-! ### 1. Underlying-Graph Persistence, Homology, and Theorem 1.1 -/

section UnderlyingGraphPersistence
variable {V : Type*} {D : Digraph V} {k n : ℕ} {m : ℕ∞}

private lemma one_lt_edist_toSimpleGraphInclusive_iff {u v : V} :
    (1 : ℕ∞) < D.toSimpleGraphInclusive.edist u v ↔ (1 : ℕ∞) < symmEdist D u v := by
  rw [one_lt_symmEdist_iff]
  refine ⟨fun h ↦ ⟨by rintro rfl; simp at h,
      fun hd ↦ h.ne' (SimpleGraph.edist_eq_one_iff_adj.mpr hd)⟩,
    fun ⟨hne, hnadj⟩ ↦ lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne))
      fun heq ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)⟩

theorem graphConfSpace_toSimpleGraphInclusive_top_subset (D : Digraph V) (k n : ℕ) :
    graphConfSpace D.toSimpleGraphInclusive k n ⊤ ⊆ digraphConfSpace D k n ⊤ := fun _ hv ↦
  mem_digraphConfSpace_iff.mpr fun i j hij ↦
    ⟨((mem_graphConfSpace_iff.mp hv) i j hij).1.trans_le
      (edist_toSimpleGraphInclusive_le_symmEdist D _ _), le_top⟩
theorem digraphConfSpace_one_subset_toSimpleGraphInclusive (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphConfSpace D k 1 m ⊆ graphConfSpace D.toSimpleGraphInclusive k 1 m := fun _ hv ↦
  mem_graphConfSpace_iff.mpr fun i j hij ↦
    ⟨one_lt_edist_toSimpleGraphInclusive_iff.mpr ((mem_digraphConfSpace_iff.mp hv) i j hij).1,
      (edist_toSimpleGraphInclusive_le_symmEdist D _ _).trans
        ((mem_digraphConfSpace_iff.mp hv) i j hij).2⟩
@[simp] theorem graphConfSpace_toSimpleGraphInclusive_one_top (D : Digraph V) (k : ℕ) :
    graphConfSpace D.toSimpleGraphInclusive k 1 ⊤ = digraphConfSpace D k 1 ⊤ :=
  Set.Subset.antisymm (graphConfSpace_toSimpleGraphInclusive_top_subset D k 1)
    (digraphConfSpace_one_subset_toSimpleGraphInclusive D k ⊤)

/-- Persistent `Σ_k`-equivariant inclusion `i_{\vec G, k}(n / 2, ∞)`. -/
def graphToDigraphConfIncl (D : Digraph V) (k n : ℕ) :
    graphConfSpace D.toSimpleGraphInclusive k n ⊤ → digraphConfSpace D k n ⊤ :=
  Set.inclusion (graphConfSpace_toSimpleGraphInclusive_top_subset D k n)
/-- Persistent `Σ_k`-equivariant inclusion `j_{\vec G, k}(1 / 2, m / 2)`. -/
def digraphToGraphConfIncl (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphConfSpace D k 1 m → graphConfSpace D.toSimpleGraphInclusive k 1 m :=
  Set.inclusion (digraphConfSpace_one_subset_toSimpleGraphInclusive D k m)
@[simp] theorem val_graphToDigraphConfIncl (D : Digraph V) (k n : ℕ)
    (x : graphConfSpace D.toSimpleGraphInclusive k n ⊤) :
    (graphToDigraphConfIncl D k n x).1 = x.1 := by rw [graphToDigraphConfIncl]
@[simp] theorem val_digraphToGraphConfIncl (D : Digraph V) (k : ℕ) (m : ℕ∞)
    (x : digraphConfSpace D k 1 m) : (digraphToGraphConfIncl D k m x).1 = x.1 := by
  rw [digraphToGraphConfIncl]

/-- Induced map `i_{\vec G, k}(n / 2, ∞) / Σ_k` on unordered configuration spaces. -/
def graphToDigraphUnorderedConfMap (D : Digraph V) (k n : ℕ) :
    graphUnorderedConfSpace D.toSimpleGraphInclusive k n ⊤ → digraphUnorderedConfSpace D k n ⊤ :=
  permQuotMap (graphToDigraphConfIncl D k n) fun _ _ ↦ Subtype.ext (by simp)
/-- Induced map `j_{\vec G, k}(1 / 2, m / 2) / Σ_k` on unordered configuration spaces. -/
def digraphToGraphUnorderedConfMap (D : Digraph V) (k : ℕ) (m : ℕ∞) :
    digraphUnorderedConfSpace D k 1 m → graphUnorderedConfSpace D.toSimpleGraphInclusive k 1 m :=
  permQuotMap (digraphToGraphConfIncl D k m) fun _ _ ↦ Subtype.ext (by simp)
@[simp] theorem graphToDigraphUnorderedConfMap_mk (D : Digraph V) (k n : ℕ)
    (x : graphConfSpace D.toSimpleGraphInclusive k n ⊤) :
    graphToDigraphUnorderedConfMap D k n (Quotient.mk'' x) =
      Quotient.mk'' (graphToDigraphConfIncl D k n x) := by
  rw [graphToDigraphUnorderedConfMap, permQuotMap_mk]
@[simp] theorem digraphToGraphUnorderedConfMap_mk (D : Digraph V) (k : ℕ) (m : ℕ∞)
    (x : digraphConfSpace D k 1 m) :
    digraphToGraphUnorderedConfMap D k m (Quotient.mk'' x) =
      Quotient.mk'' (digraphToGraphConfIncl D k m x) := by
  rw [digraphToGraphUnorderedConfMap, permQuotMap_mk]

/-- Non-isometry witness for Proposition 3.11 / Theorem 1.1 on `zigzagDigraph`. -/
theorem zigzagDigraph_confIncl_not_isometry :
    (![0, 2] : Fin 2 → ℤ) ∈ graphConfSpace zigzagDigraph.toSimpleGraphInclusive 2 1 ⊤ ∧
      (![2, 0] : Fin 2 → ℤ) ∈ graphConfSpace zigzagDigraph.toSimpleGraphInclusive 2 1 ⊤ ∧
      graphTupleEdist zigzagDigraph.toSimpleGraphInclusive (![0, 2] : Fin 2 → ℤ) ![2, 0] = 2 ∧
      digraphTupleEdist zigzagDigraph (![0, 2] : Fin 2 → ℤ) ![2, 0] = ⊤ := by
  have hmem : ∀ (a b : ℤ), (a - b).natAbs = 2 → (![a, b] : Fin 2 → ℤ) ∈
      graphConfSpace zigzagDigraph.toSimpleGraphInclusive 2 1 ⊤ := fun a b hab ↦ by
    rw [mem_graphConfSpace_iff]; intro i j hij
    rw [toSimpleGraphInclusive_zigzagDigraph, edist_lineGraph]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hed2 : graphTupleEdist zigzagDigraph.toSimpleGraphInclusive
      (![0, 2] : Fin 2 → ℤ) ![2, 0] = 2 := by
    rw [graphTupleEdist_def, ciSup_eq_of_forall_le_of_forall_lt_exists_gt]
    · intro i; fin_cases i <;> simp [toSimpleGraphInclusive_zigzagDigraph]
    · intro w hw; exact ⟨0, by simpa [toSimpleGraphInclusive_zigzagDigraph] using hw⟩
  have h02 : symmEdist zigzagDigraph 0 2 = ⊤ := by rw [symmEdist_zigzagDigraph]; decide
  refine ⟨hmem 0 2 rfl, hmem 2 0 rfl, hed2, eq_top_iff.mpr ?_⟩
  rw [digraphTupleEdist_def]
  exact h02 ▸ le_iSup (fun i : Fin 2 ↦ symmEdist zigzagDigraph (![0, 2] i) (![2, 0] i)) 0

theorem graphConstraintIndepComplex_top_le (D : Digraph V) (n : ℕ) :
    graphConstraintIndepComplex D.toSimpleGraphInclusive n ⊤ ≤
      digraphConstraintIndepComplex D n ⊤ := fun _ hσ ↦
  mem_digraphConstraintIndepComplex_iff.mpr
    ⟨(mem_graphConstraintIndepComplex_iff.mp hσ).1, fun u hu v hv huv ↦
      ⟨((mem_graphConstraintIndepComplex_iff.mp hσ).2 u hu v hv huv).1.trans_le
        (edist_toSimpleGraphInclusive_le_symmEdist D u v), le_top⟩⟩
theorem digraphConstraintIndepComplex_one_le (D : Digraph V) (m : ℕ∞) :
    digraphConstraintIndepComplex D 1 m ≤
      graphConstraintIndepComplex D.toSimpleGraphInclusive 1 m := fun _ hσ ↦
  mem_graphConstraintIndepComplex_iff.mpr
    ⟨(mem_digraphConstraintIndepComplex_iff.mp hσ).1, fun u hu v hv huv ↦
      ⟨one_lt_edist_toSimpleGraphInclusive_iff.mpr
        ((mem_digraphConstraintIndepComplex_iff.mp hσ).2 u hu v hv huv).1,
        (edist_toSimpleGraphInclusive_le_symmEdist D u v).trans
          ((mem_digraphConstraintIndepComplex_iff.mp hσ).2 u hu v hv huv).2⟩⟩
theorem graphConstraintIndepComplex_toSimpleGraphInclusive_one_top (D : Digraph V) :
    graphConstraintIndepComplex D.toSimpleGraphInclusive 1 ⊤ =
      digraphConstraintIndepComplex D 1 ⊤ :=
  le_antisymm (graphConstraintIndepComplex_top_le D 1) (digraphConstraintIndepComplex_one_le D ⊤)

/-- Persistent simplicial embedding `i_{\vec G}(n / 2, ∞)` (`\label{pr-3.v1}`). -/
noncomputable def graphToDigraphIndepComplexMap [DecidableEq V] (D : Digraph V) (n : ℕ) :
    SimplicialMap
      (graphConstraintIndepComplex D.toSimpleGraphInclusive n ⊤).toPreAbstractSimplicialComplex
      (digraphConstraintIndepComplex D n ⊤).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (graphConstraintIndepComplex_top_le D n)
/-- Persistent simplicial embedding `j_{\vec G}(1 / 2, m / 2)` (`\label{pr-3.v1}`). -/
noncomputable def digraphToGraphIndepComplexMap [DecidableEq V] (D : Digraph V) (m : ℕ∞) :
    SimplicialMap
      (digraphConstraintIndepComplex D 1 m).toPreAbstractSimplicialComplex
      (graphConstraintIndepComplex D.toSimpleGraphInclusive 1 m).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (digraphConstraintIndepComplex_one_le D m)
@[simp] theorem graphToDigraphIndepComplexMap_apply [DecidableEq V] (D : Digraph V) (n : ℕ)
    (v : V) : graphToDigraphIndepComplexMap D n v = v := by
  rw [graphToDigraphIndepComplexMap, SimplicialMap.inclusion_apply]
@[simp] theorem digraphToGraphIndepComplexMap_apply [DecidableEq V] (D : Digraph V) (m : ℕ∞)
    (v : V) : digraphToGraphIndepComplexMap D m v = v := by
  rw [digraphToGraphIndepComplexMap, SimplicialMap.inclusion_apply]

/-- Induced homology homomorphism `(i_{\vec G}(n / 2, ∞))_*` (`\label{eq-3.c79}`). -/
noncomputable def graphToDigraphIndepHomologyMap [LinearOrder V] (R : Type*) [Ring R]
    (D : Digraph V) (n k : ℕ) :
    (orderedSimplicialChainComplex
      (graphConstraintIndepComplex D.toSimpleGraphInclusive n ⊤) R).homology k ⟶
      (orderedSimplicialChainComplex (digraphConstraintIndepComplex D n ⊤) R).homology k :=
  homologyMap (orderedSimplicialChainComplexMap R (graphToDigraphIndepComplexMap D n)) k
/-- Induced homology homomorphism `(j_{\vec G}(1 / 2, m / 2))_*` (`\label{eq-3.c79}`). -/
noncomputable def digraphToGraphIndepHomologyMap [LinearOrder V] (R : Type*) [Ring R]
    (D : Digraph V) (m : ℕ∞) (k : ℕ) :
    (orderedSimplicialChainComplex (digraphConstraintIndepComplex D 1 m) R).homology k ⟶
      (orderedSimplicialChainComplex
        (graphConstraintIndepComplex D.toSimpleGraphInclusive 1 m) R).homology k :=
  homologyMap (orderedSimplicialChainComplexMap R (digraphToGraphIndepComplexMap D m)) k

/-- Corollary 3.14 (`\label{eq-3.c79}`): persistent simplicial homology maps and isomorphisms at
`(1, ⊤)` between a digraph and its underlying simple graph. -/
theorem underlyingGraphIndepHomology_persistence_spec [LinearOrder V] (R : Type*) [Ring R]
    (D : Digraph V) (k : ℕ) :
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂), graphToDigraphIndepHomologyMap R D n₂ k ≫
        homologyMap (orderedSimplicialChainComplexMap R (digraphIndepInclLeft hn)) k =
      homologyMap (orderedSimplicialChainComplexMap R (graphIndepInclLeft hn)) k ≫
        graphToDigraphIndepHomologyMap R D n₁ k) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂), digraphToGraphIndepHomologyMap R D m₁ k ≫
        homologyMap (orderedSimplicialChainComplexMap R (graphIndepInclRight hm)) k =
      homologyMap (orderedSimplicialChainComplexMap R (digraphIndepInclRight hm)) k ≫
        digraphToGraphIndepHomologyMap R D m₂ k) ∧
    graphToDigraphIndepHomologyMap R D 1 k ≫ digraphToGraphIndepHomologyMap R D ⊤ k = 𝟙 _ ∧
    digraphToGraphIndepHomologyMap R D ⊤ k ≫ graphToDigraphIndepHomologyMap R D 1 k = 𝟙 _ := by
  have hc : ∀ {K L P : AbstractSimplicialComplex V}
      (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
      (g : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex),
      homologyMap (orderedSimplicialChainComplexMap R f) k ≫
        homologyMap (orderedSimplicialChainComplexMap R g) k =
      homologyMap (orderedSimplicialChainComplexMap R (g.comp f)) k := fun _ _ ↦ by
    rw [← HomologicalComplex.homologyMap_comp, ← TauCeti.orderedSimplicialChainComplexMap_comp]
  refine ⟨fun _ ↦ by
      simp only [graphToDigraphIndepHomologyMap, hc]
      congr 2; exact DFunLike.ext _ _ fun _ ↦ by simp,
    fun _ ↦ by
      simp only [digraphToGraphIndepHomologyMap, hc]
      congr 2; exact DFunLike.ext _ _ fun _ ↦ by simp, ?_, ?_⟩
  · simp only [graphToDigraphIndepHomologyMap, digraphToGraphIndepHomologyMap, hc]
    rw [show (digraphToGraphIndepComplexMap D ⊤).comp (graphToDigraphIndepComplexMap D 1) =
        SimplicialMap.id _ from DFunLike.ext _ _ fun _ ↦ by simp,
      TauCeti.orderedSimplicialChainComplexMap_id, HomologicalComplex.homologyMap_id]
  · simp only [graphToDigraphIndepHomologyMap, digraphToGraphIndepHomologyMap, hc]
    rw [show (graphToDigraphIndepComplexMap D 1).comp (digraphToGraphIndepComplexMap D ⊤) =
        SimplicialMap.id _ from DFunLike.ext _ _ fun _ ↦ by simp,
      TauCeti.orderedSimplicialChainComplexMap_id, HomologicalComplex.homologyMap_id]

/-- Theorem 1.1 & Section 3.2 (`\label{th-main-intro-1}`, `\label{pr-3.a1}`, `\label{le-99.01}`,
`\label{pr-3.v1}`): persistent `Σ_k`-equivariant configuration-space inclusions, quotient covering
squares, and simplicial embeddings between `D` and `D.toSimpleGraphInclusive`. -/
theorem mainIntro1 [DecidableEq V] (D : Digraph V) (k : ℕ) :
    (∀ n, Injective (graphToDigraphConfIncl D k n) ∧
      Injective (graphToDigraphUnorderedConfMap D k n) ∧
      Injective (graphToDigraphIndepComplexMap D n)) ∧
    (∀ m, Injective (digraphToGraphConfIncl D k m) ∧
      Injective (digraphToGraphUnorderedConfMap D k m) ∧
      Injective (digraphToGraphIndepComplexMap D m)) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin k)) (x : graphConfSpace D.toSimpleGraphInclusive k n ⊤),
      graphToDigraphConfIncl D k n (σ • x) = σ • graphToDigraphConfIncl D k n x) ∧
    (∀ (m : ℕ∞) (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k 1 m),
      digraphToGraphConfIncl D k m (σ • x) = σ • digraphToGraphConfIncl D k m x) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂) x, digraphConfInclLeft hn (graphToDigraphConfIncl D k n₂ x) =
      graphToDigraphConfIncl D k n₁ (graphConfInclLeft hn x)) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂) x, graphConfInclRight hm (digraphToGraphConfIncl D k m₁ x) =
      digraphToGraphConfIncl D k m₂ (digraphConfInclRight hm x)) ∧
    (∀ {n₁ n₂} (hn : n₁ ≤ n₂), (digraphIndepInclLeft hn).comp (graphToDigraphIndepComplexMap D n₂)
      = (graphToDigraphIndepComplexMap D n₁).comp (graphIndepInclLeft hn)) ∧
    (∀ {m₁ m₂} (hm : m₁ ≤ m₂), (graphIndepInclRight hm).comp (digraphToGraphIndepComplexMap D m₁)
      = (digraphToGraphIndepComplexMap D m₂).comp (digraphIndepInclRight hm)) ∧
    (∀ x, graphToDigraphConfIncl D k 1 (digraphToGraphConfIncl D k ⊤ x) = x) ∧
    (∀ y, digraphToGraphConfIncl D k ⊤ (graphToDigraphConfIncl D k 1 y) = y) ∧
    (∀ v, graphToDigraphIndepComplexMap D 1 (digraphToGraphIndepComplexMap D ⊤ v) = v) ∧
    (∀ v, digraphToGraphIndepComplexMap D ⊤ (graphToDigraphIndepComplexMap D 1 v) = v) ∧
    (∀ n x y, graphTupleEdist D.toSimpleGraphInclusive x.1 y.1 ≤
      digraphTupleEdist D (graphToDigraphConfIncl D k n x).1
        (graphToDigraphConfIncl D k n y).1) ∧
    ((∀ u v, symmEdist D u v = D.toSimpleGraphInclusive.edist u v) →
      ∀ n x y, digraphTupleEdist D (graphToDigraphConfIncl D k n x).1
        (graphToDigraphConfIncl D k n y).1 = graphTupleEdist D.toSimpleGraphInclusive x.1 y.1) ∧
    (∀ n x, digraphConfQuotProj D k n ⊤ (graphToDigraphConfIncl D k n x) =
      graphToDigraphUnorderedConfMap D k n (graphConfQuotProj D.toSimpleGraphInclusive k n ⊤ x)) ∧
    (∀ m x, graphConfQuotProj D.toSimpleGraphInclusive k 1 m (digraphToGraphConfIncl D k m x) =
      digraphToGraphUnorderedConfMap D k m (digraphConfQuotProj D k 1 m x)) := by
  have hi : ∀ n, Injective (graphToDigraphConfIncl D k n) :=
    fun _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  have hj : ∀ m, Injective (digraphToGraphConfIncl D k m) :=
    fun _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact ⟨fun n ↦ ⟨hi n, permQuotMap_inj (hi n), fun _ _ h ↦ by simpa using h⟩,
    fun m ↦ ⟨hj m, permQuotMap_inj (hj m), fun _ _ h ↦ by simpa using h⟩,
    fun _ _ _ ↦ Subtype.ext (by simp), fun _ _ _ ↦ Subtype.ext (by simp),
    fun _ _ ↦ Subtype.ext (by simp), fun _ _ ↦ Subtype.ext (by simp),
    fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp, fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp),
    fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ x y ↦ graphTupleEdist_toSimpleGraphInclusive_le D x.1 y.1,
    fun hd _ x y ↦ by simp [digraphTupleEdist_def, graphTupleEdist_def, hd],
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end UnderlyingGraphPersistence

/-! ### 2. Geodesic Functoriality and Theorem 1.2 -/

section GeodesicFunctoriality
variable {V V' : Type*}

private lemma image_mem_of_dist [DecidableEq V'] {d : V → V → ℕ∞}
    {d' : V' → V' → ℕ∞} {n : ℕ} {m : ℕ∞} (f : V → V')
    (hf : ∀ u v, (n : ℕ∞) < d u v → d u v ≤ m → d' (f u) (f v) = d u v) {σ : Finset V}
    (hσ : σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < d u v ∧ d u v ≤ m) :
    (σ.image f).Nonempty ∧
      ∀ u' ∈ σ.image f, ∀ v' ∈ σ.image f, u' ≠ v' → (n : ℕ∞) < d' u' v' ∧ d' u' v' ≤ m := by
  refine ⟨hσ.1.image _, fun u' hu' v' hv' huv' ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
  have hb := hσ.2 u hu v hv (fun e ↦ huv' (congrArg f e))
  have heq := hf u v hb.1 hb.2; exact ⟨heq ▸ hb.1, heq ▸ hb.2⟩
private def mkIndepSimplicialMap [DecidableEq V']
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex V'} (f : V → V')
    (hf : ∀ σ ∈ K, σ.image f ∈ L) :
    SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex where
  toFun := f
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ ⊢; exact hf σ hσ
private lemma mkIndepSimplicialMap_apply [DecidableEq V']
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex V'} (f : V → V')
    (hf : ∀ σ ∈ K, σ.image f ∈ L) (v : V) : mkIndepSimplicialMap f hf v = f v := by
  rw [mkIndepSimplicialMap]; exact congrFun (SimplicialMap.coe_mk f _) v

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'}
variable {m₀ k n : ℕ} {m : ℕ∞}

/-- Map on `digraphConfSpace` induced by a strong totally geodesic digraph immersion. -/
def confMapImmersion (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) (hm : m ≤ m₀)
    (x : digraphConfSpace D k n m) : digraphConfSpace D' k n m :=
  ⟨φ ∘ x.1, mem_digraphConfSpace_iff.mpr fun i j hij ↦
    let hv := (mem_digraphConfSpace_iff.mp x.2) i j hij
    let heq := hφ (x.1 i) (x.1 j) (hv.2.trans hm); ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩
/-- Map on `digraphConfSpace` induced by a strong totally geodesic digraph embedding. -/
def confMapEmbedding (hφ : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : digraphConfSpace D k n m) : digraphConfSpace D' k n m :=
  ⟨φ ∘ x.1, mem_digraphConfSpace_iff.mpr fun i j hij ↦
    let hv := (mem_digraphConfSpace_iff.mp x.2) i j hij
    let heq := hφ (x.1 i) (x.1 j); ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩
@[simp] theorem val_confMapImmersion (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ)
    (hm : m ≤ m₀) (x : digraphConfSpace D k n m) :
    (confMapImmersion hφ k n hm x).1 = φ ∘ x.1 := by rw [confMapImmersion]
@[simp] theorem val_confMapEmbedding (hφ : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : digraphConfSpace D k n m) : (confMapEmbedding hφ k n m x).1 = φ ∘ x.1 := by
  rw [confMapEmbedding]

/-- Induced map on `digraphUnorderedConfSpace` along an immersion (`\label{co-bza2}`). -/
def unorderedConfMapImmersion (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ)
    (hm : m ≤ m₀) : digraphUnorderedConfSpace D k n m → digraphUnorderedConfSpace D' k n m :=
  permQuotMap (confMapImmersion hφ k n hm) fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct])
/-- Induced map on `digraphUnorderedConfSpace` along an embedding (`\label{co-bza2}`). -/
def unorderedConfMapEmbedding (hφ : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞) :
    digraphUnorderedConfSpace D k n m → digraphUnorderedConfSpace D' k n m :=
  permQuotMap (confMapEmbedding hφ k n m) fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct])
@[simp] theorem unorderedConfMapImmersion_mk (hφ : φ.IsStrongTotallyGeodesicImmersion m₀)
    (k n : ℕ) (hm : m ≤ m₀) (x : digraphConfSpace D k n m) :
    unorderedConfMapImmersion hφ k n hm (Quotient.mk'' x) =
      Quotient.mk'' (confMapImmersion hφ k n hm x) := by
  rw [unorderedConfMapImmersion, permQuotMap_mk]
@[simp] theorem unorderedConfMapEmbedding_mk (hφ : φ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ)
    (m : ℕ∞) (x : digraphConfSpace D k n m) :
    unorderedConfMapEmbedding hφ k n m (Quotient.mk'' x) =
      Quotient.mk'' (confMapEmbedding hφ k n m x) := by
  rw [unorderedConfMapEmbedding, permQuotMap_mk]

/-- Induced simplicial map on `digraphConstraintIndepComplex` along an immersion
(`\label{co-au-1}`). -/
noncomputable def indepMapImmersion [DecidableEq V']
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) (hm : m ≤ m₀) : SimplicialMap
      (digraphConstraintIndepComplex D n m).toPreAbstractSimplicialComplex
      (digraphConstraintIndepComplex D' n m).toPreAbstractSimplicialComplex :=
  mkIndepSimplicialMap φ fun _ hσ ↦ mem_digraphConstraintIndepComplex_iff.mpr
    (image_mem_of_dist φ (fun u v _ hle ↦ (hφ u v (hle.trans hm)).symm)
      (mem_digraphConstraintIndepComplex_iff.mp hσ))
/-- Induced simplicial map on `digraphConstraintIndepComplex` along an embedding
(`\label{co-au-1}`). -/
noncomputable def indepMapEmbedding [DecidableEq V']
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) : SimplicialMap
      (digraphConstraintIndepComplex D n m).toPreAbstractSimplicialComplex
      (digraphConstraintIndepComplex D' n m).toPreAbstractSimplicialComplex :=
  mkIndepSimplicialMap φ fun _ hσ ↦ mem_digraphConstraintIndepComplex_iff.mpr
    (image_mem_of_dist φ (fun u v _ _ ↦ (hφ u v).symm)
      (mem_digraphConstraintIndepComplex_iff.mp hσ))
@[simp] theorem indepMapImmersion_apply [DecidableEq V']
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) (hm : m ≤ m₀) (v : V) :
    indepMapImmersion hφ n hm v = φ v := mkIndepSimplicialMap_apply φ _ v
@[simp] theorem indepMapEmbedding_apply [DecidableEq V']
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) (v : V) :
    indepMapEmbedding hφ n m v = φ v := mkIndepSimplicialMap_apply φ _ v

end DigraphMorphism

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'} {ψ : GraphMorphism G G'}
variable {m₀ k n : ℕ} {m : ℕ∞}

/-- Map on `graphConfSpace` induced by a strong totally geodesic graph immersion. -/
def confMapImmersion (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ) (hm : m ≤ m₀)
    (x : graphConfSpace G k n m) : graphConfSpace G' k n m :=
  ⟨ψ ∘ x.1, mem_graphConfSpace_iff.mpr fun i j hij ↦
    let hv := (mem_graphConfSpace_iff.mp x.2) i j hij
    let heq := hψ (x.1 i) (x.1 j) (hv.2.trans hm); ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩
/-- Map on `graphConfSpace` induced by a strong totally geodesic graph embedding. -/
def confMapEmbedding (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : graphConfSpace G k n m) : graphConfSpace G' k n m :=
  ⟨ψ ∘ x.1, mem_graphConfSpace_iff.mpr fun i j hij ↦
    let hv := (mem_graphConfSpace_iff.mp x.2) i j hij
    let heq := hψ (x.1 i) (x.1 j); ⟨heq ▸ hv.1, heq ▸ hv.2⟩⟩
@[simp] theorem val_confMapImmersion (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ)
    (hm : m ≤ m₀) (x : graphConfSpace G k n m) :
    (confMapImmersion hψ k n hm x).1 = ψ ∘ x.1 := by rw [confMapImmersion]
@[simp] theorem val_confMapEmbedding (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞)
    (x : graphConfSpace G k n m) : (confMapEmbedding hψ k n m x).1 = ψ ∘ x.1 := by
  rw [confMapEmbedding]

/-- Induced map on `graphUnorderedConfSpace` along a graph immersion (`\label{co-au-bza2}`). -/
def unorderedConfMapImmersion (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (k n : ℕ)
    (hm : m ≤ m₀) : graphUnorderedConfSpace G k n m → graphUnorderedConfSpace G' k n m :=
  permQuotMap (confMapImmersion hψ k n hm) fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct])
/-- Induced map on `graphUnorderedConfSpace` along a graph embedding (`\label{co-au-bza2}`). -/
def unorderedConfMapEmbedding (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ) (m : ℕ∞) :
    graphUnorderedConfSpace G k n m → graphUnorderedConfSpace G' k n m :=
  permQuotMap (confMapEmbedding hψ k n m) fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct])
@[simp] theorem unorderedConfMapImmersion_mk (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀)
    (k n : ℕ) (hm : m ≤ m₀) (x : graphConfSpace G k n m) :
    unorderedConfMapImmersion hψ k n hm (Quotient.mk'' x) =
      Quotient.mk'' (confMapImmersion hψ k n hm x) := by
  rw [unorderedConfMapImmersion, permQuotMap_mk]
@[simp] theorem unorderedConfMapEmbedding_mk (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (k n : ℕ)
    (m : ℕ∞) (x : graphConfSpace G k n m) :
    unorderedConfMapEmbedding hψ k n m (Quotient.mk'' x) =
      Quotient.mk'' (confMapEmbedding hψ k n m x) := by
  rw [unorderedConfMapEmbedding, permQuotMap_mk]

/-- Induced simplicial map on `graphConstraintIndepComplex` along a graph immersion
(`\label{co-au-2}`). -/
noncomputable def indepMapImmersion [DecidableEq V']
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) (hm : m ≤ m₀) : SimplicialMap
      (graphConstraintIndepComplex G n m).toPreAbstractSimplicialComplex
      (graphConstraintIndepComplex G' n m).toPreAbstractSimplicialComplex :=
  mkIndepSimplicialMap ψ fun _ hσ ↦ mem_graphConstraintIndepComplex_iff.mpr
    (image_mem_of_dist ψ (fun u v _ hle ↦ (hψ u v (hle.trans hm)).symm)
      (mem_graphConstraintIndepComplex_iff.mp hσ))
/-- Induced simplicial map on `graphConstraintIndepComplex` along a graph embedding
(`\label{co-au-2}`). -/
noncomputable def indepMapEmbedding [DecidableEq V']
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) : SimplicialMap
      (graphConstraintIndepComplex G n m).toPreAbstractSimplicialComplex
      (graphConstraintIndepComplex G' n m).toPreAbstractSimplicialComplex :=
  mkIndepSimplicialMap ψ fun _ hσ ↦ mem_graphConstraintIndepComplex_iff.mpr
    (image_mem_of_dist ψ (fun u v _ _ ↦ (hψ u v).symm)
      (mem_graphConstraintIndepComplex_iff.mp hσ))
@[simp] theorem indepMapImmersion_apply [DecidableEq V']
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (n : ℕ) (hm : m ≤ m₀) (v : V) :
    indepMapImmersion hψ n hm v = ψ v := mkIndepSimplicialMap_apply ψ _ v
@[simp] theorem indepMapEmbedding_apply [DecidableEq V']
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (n : ℕ) (m : ℕ∞) (v : V) :
    indepMapEmbedding hψ n m v = ψ v := mkIndepSimplicialMap_apply ψ _ v

end GraphMorphism

/-- Counterexample for Section 3.3 / Theorem 1.2 on `lineToCyclicMorphism 6` (`m₀ = 3, k = 2,
n = 1, m = 2`): refutes global injectivity and global tuple isometry for immersions. -/
theorem lineToCyclicMorphism_six_confMapImmersion_counterexamples :
    ∃ himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3,
      let hm : (2 : ℕ∞) ≤ (3 : ℕ) := by decide
      ¬ Injective ((lineToCyclicMorphism 6).confMapImmersion himm 2 1 hm) ∧
        ¬ Injective ((lineToCyclicMorphism 6).unorderedConfMapImmersion himm 2 1 hm) ∧
        ¬ Injective ((lineToCyclicMorphism 6).indepMapImmersion himm 1 hm) ∧
        ∃ x y : digraphConfSpace lineDigraph 2 1 2,
          digraphTupleEdist (cyclicDigraph 6)
            ((lineToCyclicMorphism 6).confMapImmersion himm 2 1 hm x).1
            ((lineToCyclicMorphism 6).confMapImmersion himm 2 1 hm y).1 ≠
            digraphTupleEdist lineDigraph x.1 y.1 := by
  have himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3 :=
    (isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff (by decide)).mpr (by decide)
  let hm : (2 : ℕ∞) ≤ (3 : ℕ) := by decide
  refine ⟨himm, ?_⟩
  have hmem : ∀ a : ℤ, (![a, a + 2] : Fin 2 → ℤ) ∈ digraphConfSpace lineDigraph 2 1 2 := by
    intro a; rw [mem_digraphConfSpace_iff]; intro i j hij; rw [symmEdist_lineDigraph]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  let x : digraphConfSpace lineDigraph 2 1 2 := ⟨![0, 2], hmem 0⟩
  let y : digraphConfSpace lineDigraph 2 1 2 := ⟨![6, 8], hmem 6⟩
  have hxy : x ≠ y := fun h ↦ by simpa [x, y] using congrFun (congrArg Subtype.val h) 0
  have heq : (lineToCyclicMorphism 6).confMapImmersion himm 2 1 hm x =
      (lineToCyclicMorphism 6).confMapImmersion himm 2 1 hm y := Subtype.ext <| funext fun i ↦ by
    simp only [DigraphMorphism.val_confMapImmersion, comp_apply, lineToCyclicMorphism_apply, x, y]
    fin_cases i <;> decide
  refine ⟨fun h ↦ hxy (h heq), fun h ↦ ?_, fun h ↦ ?_, x, y, fun h0 ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := Quotient.exact' (h (a₁ := Quotient.mk'' x) (a₂ := Quotient.mk'' y) <| by
      simp [heq])
    have hval : y.1 (σ⁻¹ 0) = 0 := by simpa [x] using congrFun (congrArg Subtype.val hσ) 0
    generalize hidx : σ⁻¹ 0 = idx at hval; fin_cases idx <;> simp [y] at hval
  · exact absurd (h (show (lineToCyclicMorphism 6).indepMapImmersion himm 1 hm (0 : ℤ) =
      (lineToCyclicMorphism 6).indepMapImmersion himm 1 hm (6 : ℤ) by
        simp only [DigraphMorphism.indepMapImmersion_apply, lineToCyclicMorphism_apply,
          Int.cast_zero, Int.cast_ofNat]
        decide)) (by decide)
  · rw [heq, digraphTupleEdist_self] at h0
    exact hxy (Subtype.ext (digraphTupleEdist_eq_zero_iff.mp h0.symm))

/-- Theorem 1.2 & Section 3.3 (`\label{th-main-intro-2}`, `\label{le-9.a1q}`, `\label{co-bza2}`,
`\label{co-na-1}`, `\label{co-au-1}`): double-persistent `Σ_k`-equivariant configuration, quotient,
and simplicial maps induced by strong totally geodesic digraph immersions and embeddings. -/
theorem mainIntro2 [DecidableEq V] [DecidableEq V'] {D : Digraph V} {D' : Digraph V'}
    (φ : DigraphMorphism D D') (k : ℕ) :
    (∀ {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (himm : φ.IsStrongTotallyGeodesicImmersion m₀)
        (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀),
      (∀ (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k n₁ m₂),
        φ.confMapImmersion himm k n₁ hm₂ (σ • x) = σ • φ.confMapImmersion himm k n₁ hm₂ x) ∧
      (∀ x y, digraphTupleEdist D x.1 y.1 ≤ m₀ →
        digraphTupleEdist D' (φ.confMapImmersion himm k n₁ hm₂ x).1
          (φ.confMapImmersion himm k n₁ hm₂ y).1 = digraphTupleEdist D x.1 y.1) ∧
      (∀ a b, digraphUnorderedConfEdist D' (φ.unorderedConfMapImmersion himm k n₁ hm₂ a)
        (φ.unorderedConfMapImmersion himm k n₁ hm₂ b) ≤ digraphUnorderedConfEdist D a b) ∧
      (∀ x, digraphConfInclLeft hn (φ.confMapImmersion himm k n₂ hm₂ x) =
        φ.confMapImmersion himm k n₁ hm₂ (digraphConfInclLeft hn x)) ∧
      (∀ x, digraphConfInclRight hm₁₂ (φ.confMapImmersion himm k n₁ (hm₁₂.trans hm₂) x) =
        φ.confMapImmersion himm k n₁ hm₂ (digraphConfInclRight hm₁₂ x)) ∧
      (∀ x, digraphConfQuotProj D' k n₁ m₂ (φ.confMapImmersion himm k n₁ hm₂ x) =
        φ.unorderedConfMapImmersion himm k n₁ hm₂ (digraphConfQuotProj D k n₁ m₂ x)) ∧
      ((digraphIndepInclLeft hn).comp (φ.indepMapImmersion himm n₂ hm₂) =
        (φ.indepMapImmersion himm n₁ hm₂).comp (digraphIndepInclLeft hn)) ∧
      ((digraphIndepInclRight hm₁₂).comp (φ.indepMapImmersion himm n₁ (hm₁₂.trans hm₂)) =
        (φ.indepMapImmersion himm n₁ hm₂).comp (digraphIndepInclRight hm₁₂)) ∧
      (∀ {σ : Finset V}, σ ∈ digraphConstraintIndepComplex D n₁ m₂ →
        Set.InjOn (φ.indepMapImmersion himm n₁ hm₂) (σ : Set V) ∧
          (σ.image (φ.indepMapImmersion himm n₁ hm₂)).card = σ.card)) ∧
    (∀ (hemb : φ.IsStrongTotallyGeodesicEmbedding) {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
        (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂),
      Injective (φ.confMapEmbedding hemb k n₁ m₂) ∧
      Injective (φ.unorderedConfMapEmbedding hemb k n₁ m₂) ∧
      Injective (φ.indepMapEmbedding hemb n₁ m₂) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (x : digraphConfSpace D k n₁ m₂),
        φ.confMapEmbedding hemb k n₁ m₂ (σ • x) = σ • φ.confMapEmbedding hemb k n₁ m₂ x) ∧
      (∀ x y, digraphTupleEdist D' (φ.confMapEmbedding hemb k n₁ m₂ x).1
        (φ.confMapEmbedding hemb k n₁ m₂ y).1 = digraphTupleEdist D x.1 y.1) ∧
      (∀ a b, digraphUnorderedConfEdist D' (φ.unorderedConfMapEmbedding hemb k n₁ m₂ a)
        (φ.unorderedConfMapEmbedding hemb k n₁ m₂ b) = digraphUnorderedConfEdist D a b) ∧
      (∀ x, digraphConfInclLeft hn (φ.confMapEmbedding hemb k n₂ m₂ x) =
        φ.confMapEmbedding hemb k n₁ m₂ (digraphConfInclLeft hn x)) ∧
      (∀ x, digraphConfInclRight hm₁₂ (φ.confMapEmbedding hemb k n₁ m₁ x) =
        φ.confMapEmbedding hemb k n₁ m₂ (digraphConfInclRight hm₁₂ x)) ∧
      (∀ x, digraphConfQuotProj D' k n₁ m₂ (φ.confMapEmbedding hemb k n₁ m₂ x) =
        φ.unorderedConfMapEmbedding hemb k n₁ m₂ (digraphConfQuotProj D k n₁ m₂ x)) ∧
      ((digraphIndepInclLeft hn).comp (φ.indepMapEmbedding hemb n₂ m₂) =
        (φ.indepMapEmbedding hemb n₁ m₂).comp (digraphIndepInclLeft hn)) ∧
      ((digraphIndepInclRight hm₁₂).comp (φ.indepMapEmbedding hemb n₁ m₁) =
        (φ.indepMapEmbedding hemb n₁ m₂).comp (digraphIndepInclRight hm₁₂))) := by
  refine ⟨fun {_ n₁ _ _ _} himm hn hm₁₂ hm₂ ↦ ⟨fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct]),
    fun x y hle ↦ by simpa [digraphTupleEdist_def] using iSup_congr fun i ↦
      (himm (x.1 i) (y.1 i) ((le_iSup (fun j ↦ symmEdist D (x.1 j) (y.1 j)) i).trans hle)).symm,
    Quotient.ind₂' (fun x y ↦ by
      rw [DigraphMorphism.unorderedConfMapImmersion_mk,
        DigraphMorphism.unorderedConfMapImmersion_mk,
        digraphUnorderedConfEdist_mk, digraphUnorderedConfEdist_mk]
      refine le_iInf fun τ ↦ (iInf_le _ τ).trans ?_
      simpa [digraphTupleEdist_def] using iSup_mono fun i ↦
        φ.symmEdist_map_le (x.1 i) ((τ • y).1 i)),
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp), fun _ ↦ by simp,
    DFunLike.ext _ _ (fun _ ↦ by simp), DFunLike.ext _ _ (fun _ ↦ by simp), fun {σ} hσ ↦ ?_⟩,
    fun hemb {n₁ _ _ m₂} hn hm₁₂ ↦ ?_⟩
  · have hinj : Set.InjOn (φ.indepMapImmersion himm n₁ hm₂) (σ : Set V) :=
      fun u hu v hv heq ↦ himm.injOn (fun a ha b hb ↦ by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · exact ((mem_digraphConstraintIndepComplex_iff.mp hσ).2 a ha b hb hab).2.trans hm₂)
        hu hv (by simpa using heq)
    exact ⟨hinj, Finset.card_image_of_injOn hinj⟩
  · have hinj : Injective (φ.confMapEmbedding hemb k n₁ m₂) := fun _ _ h ↦ Subtype.ext <|
      funext fun i ↦ hemb.injective (by simpa using congrFun (congrArg Subtype.val h) i)
    exact ⟨hinj, permQuotMap_inj hinj, fun _ _ h ↦ hemb.injective (by simpa using h),
      fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct]),
      fun _ _ ↦ by simp [digraphTupleEdist_def, ← hemb _ _],
      Quotient.ind₂' (fun _ _ ↦ by
        simp only [DigraphMorphism.unorderedConfMapEmbedding_mk, digraphUnorderedConfEdist_mk]
        exact iInf_congr fun _ ↦ by simp [digraphTupleEdist_def, ← hemb _ _]),
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp), fun _ ↦ by simp,
      DFunLike.ext _ _ (fun _ ↦ by simp), DFunLike.ext _ _ (fun _ ↦ by simp)⟩

/-- Graph counterpart of Theorem 1.2 & Section 3.3 (`\label{le-9.au-1q}`, `\label{co-au-bza2}`,
`\label{co-au-na-1}`, `\label{co-au-2}`, and remark after `\label{th-main-intro-2}`). -/
theorem mainIntro2_graph [DecidableEq V] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} (ψ : GraphMorphism G G') (k : ℕ) :
    (∀ {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (himm : ψ.IsStrongTotallyGeodesicImmersion m₀)
        (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀),
      (∀ (σ : Equiv.Perm (Fin k)) (x : graphConfSpace G k n₁ m₂),
        ψ.confMapImmersion himm k n₁ hm₂ (σ • x) = σ • ψ.confMapImmersion himm k n₁ hm₂ x) ∧
      (∀ x y, graphTupleEdist G x.1 y.1 ≤ m₀ →
        graphTupleEdist G' (ψ.confMapImmersion himm k n₁ hm₂ x).1
          (ψ.confMapImmersion himm k n₁ hm₂ y).1 = graphTupleEdist G x.1 y.1) ∧
      (∀ a b, graphUnorderedConfEdist G' (ψ.unorderedConfMapImmersion himm k n₁ hm₂ a)
        (ψ.unorderedConfMapImmersion himm k n₁ hm₂ b) ≤ graphUnorderedConfEdist G a b) ∧
      (∀ x, graphConfInclLeft hn (ψ.confMapImmersion himm k n₂ hm₂ x) =
        ψ.confMapImmersion himm k n₁ hm₂ (graphConfInclLeft hn x)) ∧
      (∀ x, graphConfInclRight hm₁₂ (ψ.confMapImmersion himm k n₁ (hm₁₂.trans hm₂) x) =
        ψ.confMapImmersion himm k n₁ hm₂ (graphConfInclRight hm₁₂ x)) ∧
      (∀ x, graphConfQuotProj G' k n₁ m₂ (ψ.confMapImmersion himm k n₁ hm₂ x) =
        ψ.unorderedConfMapImmersion himm k n₁ hm₂ (graphConfQuotProj G k n₁ m₂ x)) ∧
      ((graphIndepInclLeft hn).comp (ψ.indepMapImmersion himm n₂ hm₂) =
        (ψ.indepMapImmersion himm n₁ hm₂).comp (graphIndepInclLeft hn)) ∧
      ((graphIndepInclRight hm₁₂).comp (ψ.indepMapImmersion himm n₁ (hm₁₂.trans hm₂)) =
        (ψ.indepMapImmersion himm n₁ hm₂).comp (graphIndepInclRight hm₁₂)) ∧
      (∀ {σ : Finset V}, σ ∈ graphConstraintIndepComplex G n₁ m₂ →
        Set.InjOn (ψ.indepMapImmersion himm n₁ hm₂) (σ : Set V) ∧
          (σ.image (ψ.indepMapImmersion himm n₁ hm₂)).card = σ.card)) ∧
    (∀ (hemb : ψ.IsStrongTotallyGeodesicEmbedding) {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
        (hn : n₁ ≤ n₂) (hm₁₂ : m₁ ≤ m₂),
      Injective (ψ.confMapEmbedding hemb k n₁ m₂) ∧
      Injective (ψ.unorderedConfMapEmbedding hemb k n₁ m₂) ∧
      Injective (ψ.indepMapEmbedding hemb n₁ m₂) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (x : graphConfSpace G k n₁ m₂),
        ψ.confMapEmbedding hemb k n₁ m₂ (σ • x) = σ • ψ.confMapEmbedding hemb k n₁ m₂ x) ∧
      (∀ x y, graphTupleEdist G' (ψ.confMapEmbedding hemb k n₁ m₂ x).1
        (ψ.confMapEmbedding hemb k n₁ m₂ y).1 = graphTupleEdist G x.1 y.1) ∧
      (∀ a b, graphUnorderedConfEdist G' (ψ.unorderedConfMapEmbedding hemb k n₁ m₂ a)
        (ψ.unorderedConfMapEmbedding hemb k n₁ m₂ b) = graphUnorderedConfEdist G a b) ∧
      (∀ x, graphConfInclLeft hn (ψ.confMapEmbedding hemb k n₂ m₂ x) =
        ψ.confMapEmbedding hemb k n₁ m₂ (graphConfInclLeft hn x)) ∧
      (∀ x, graphConfInclRight hm₁₂ (ψ.confMapEmbedding hemb k n₁ m₁ x) =
        ψ.confMapEmbedding hemb k n₁ m₂ (graphConfInclRight hm₁₂ x)) ∧
      (∀ x, graphConfQuotProj G' k n₁ m₂ (ψ.confMapEmbedding hemb k n₁ m₂ x) =
        ψ.unorderedConfMapEmbedding hemb k n₁ m₂ (graphConfQuotProj G k n₁ m₂ x)) ∧
      ((graphIndepInclLeft hn).comp (ψ.indepMapEmbedding hemb n₂ m₂) =
        (ψ.indepMapEmbedding hemb n₁ m₂).comp (graphIndepInclLeft hn)) ∧
      ((graphIndepInclRight hm₁₂).comp (ψ.indepMapEmbedding hemb n₁ m₁) =
        (ψ.indepMapEmbedding hemb n₁ m₂).comp (graphIndepInclRight hm₁₂))) := by
  refine ⟨fun {_ n₁ _ _ _} himm hn hm₁₂ hm₂ ↦ ⟨fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct]),
    fun x y hle ↦ by simpa [graphTupleEdist_def] using iSup_congr fun i ↦
      (himm (x.1 i) (y.1 i) ((le_iSup (fun j ↦ G.edist (x.1 j) (y.1 j)) i).trans hle)).symm,
    Quotient.ind₂' (fun x y ↦ by
      rw [GraphMorphism.unorderedConfMapImmersion_mk, GraphMorphism.unorderedConfMapImmersion_mk,
        graphUnorderedConfEdist_mk, graphUnorderedConfEdist_mk]
      refine le_iInf fun τ ↦ (iInf_le _ τ).trans ?_
      simpa [graphTupleEdist_def] using iSup_mono fun i ↦ ψ.edist_map_le (x.1 i) ((τ • y).1 i)),
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp), fun _ ↦ by simp,
    DFunLike.ext _ _ (fun _ ↦ by simp), DFunLike.ext _ _ (fun _ ↦ by simp), fun {σ} hσ ↦ ?_⟩,
    fun hemb {n₁ _ _ m₂} hn hm₁₂ ↦ ?_⟩
  · have hinj : Set.InjOn (ψ.indepMapImmersion himm n₁ hm₂) (σ : Set V) :=
      fun u hu v hv heq ↦ himm.injOn (fun a ha b hb ↦ by
        rcases eq_or_ne a b with rfl | hab
        · simp
        · exact ((mem_graphConstraintIndepComplex_iff.mp hσ).2 a ha b hb hab).2.trans hm₂)
        hu hv (by simpa using heq)
    exact ⟨hinj, Finset.card_image_of_injOn hinj⟩
  · have hinj : Injective (ψ.confMapEmbedding hemb k n₁ m₂) := fun _ _ h ↦ Subtype.ext <|
      funext fun i ↦ hemb.injective (by simpa using congrFun (congrArg Subtype.val h) i)
    exact ⟨hinj, permQuotMap_inj hinj, fun _ _ h ↦ hemb.injective (by simpa using h),
      fun _ _ ↦ Subtype.ext (by simp [comp_tuplePermAct]),
      fun _ _ ↦ by simp [graphTupleEdist_def, ← hemb _ _],
      Quotient.ind₂' (fun _ _ ↦ by
        simp only [GraphMorphism.unorderedConfMapEmbedding_mk, graphUnorderedConfEdist_mk]
        exact iInf_congr fun _ ↦ by simp [graphTupleEdist_def, ← hemb _ _]),
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp), fun _ ↦ by simp,
      DFunLike.ext _ _ (fun _ ↦ by simp), DFunLike.ext _ _ (fun _ ↦ by simp)⟩

end GeodesicFunctoriality

end Papers.arxiv_2504_15126
