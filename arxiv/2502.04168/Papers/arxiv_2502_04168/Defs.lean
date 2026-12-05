module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import PaperLib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Causal Graphs, Edge Operator Algebras, Decoherence, and Quantum Causal Models

Formalizes Section 3.1 of `arXiv:2502.04168v1` under standard Lean
axioms: causal graphs, edge-set tensor-product Hilbert spaces, computational-basis decoherence
channels, and quantum causal models
with exogenous specializations. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open QuantumInformation
/-! ### 1. Directed edge subsets and causal graphs -/
section CausalGraph
variable {V : Type*}
/-- Incoming directed arcs `{e : D.arcSet | e.1.2 = v}` entering vertex `v`. -/
def inEdges (D : Digraph V) (v : V) : Set D.arcSet := {e | e.1.2 = v}
lemma inEdges_def (D : Digraph V) (v : V) : inEdges D v = {e | e.1.2 = v} := rfl
@[simp, grind =] theorem mem_inEdges_iff {D : Digraph V} {v : V} {e : D.arcSet} :
    e ∈ inEdges D v ↔ e.1.2 = v := .rfl
/-- Outgoing directed arcs `{e : D.arcSet | e.1.1 = v}` leaving vertex `v`. -/
def outEdges (D : Digraph V) (v : V) : Set D.arcSet := {e | e.1.1 = v}
lemma outEdges_def (D : Digraph V) (v : V) : outEdges D v = {e | e.1.1 = v} := rfl
@[simp, grind =] theorem mem_outEdges_iff {D : Digraph V} {v : V} {e : D.arcSet} :
    e ∈ outEdges D v ↔ e.1.1 = v := .rfl
theorem disjoint_inEdges {D : Digraph V} {u v : V} (h : u ≠ v) :
    Disjoint (inEdges D u) (inEdges D v) := Set.disjoint_left.mpr fun _ hu hv ↦ h (hu.symm.trans hv)
theorem disjoint_outEdges {D : Digraph V} {u v : V} (h : u ≠ v) :
    Disjoint (outEdges D u) (outEdges D v) :=
  Set.disjoint_left.mpr fun _ hu hv ↦ h (hu.symm.trans hv)
@[simp] theorem iUnion_inEdges (D : Digraph V) : ⋃ v : V, inEdges D v = Set.univ :=
  Set.eq_univ_of_forall fun e ↦ Set.mem_iUnion.mpr ⟨e.1.2, rfl⟩
@[simp] theorem iUnion_outEdges (D : Digraph V) : ⋃ v : V, outEdges D v = Set.univ :=
  Set.eq_univ_of_forall fun e ↦ Set.mem_iUnion.mpr ⟨e.1.1, rfl⟩
theorem inEdges_eq_empty_iff {D : Digraph V} {v : V} : inEdges D v = ∅ ↔ D.IsSource v := by
  rw [Set.eq_empty_iff_forall_notMem, Digraph.isSource_iff]
  exact ⟨fun h u huv ↦ h ⟨(u, v), huv⟩ rfl, fun h ⟨⟨u, w⟩, huv⟩ hw ↦ h u (hw ▸ huv)⟩
theorem outEdges_eq_empty_iff {D : Digraph V} {v : V} : outEdges D v = ∅ ↔ D.IsSink v := by
  rw [Set.eq_empty_iff_forall_notMem, Digraph.isSink_iff]
  exact ⟨fun h w hvw ↦ h ⟨(v, w), hvw⟩ rfl, fun h ⟨⟨u, w⟩, hvw⟩ hu ↦ h w (hu ▸ hvw)⟩
/-- A *causal graph* on `V`. -/
structure CausalGraph (V : Type*) where
  /-- Underlying directed graph $G = (V, E)$. -/
  graph : Digraph V
  /-- Observed vertex subset $V_{\mathrm{o}} \subseteq V$. -/
  observed : Set V
  /-- Unobserved (latent) vertex subset $V_{\mathrm{u}} \subseteq V$. -/
  unobserved : Set V
  observed_union_unobserved : observed ∪ unobserved = Set.univ
  disjoint_observed_unobserved : Disjoint observed unobserved
  /-- Classical arc subset $E_{\mathrm{c}} \subseteq E$. -/
  classicalEdges : Set graph.arcSet
  /-- Quantum arc subset $E_{\mathrm{q}} \subseteq E$. -/
  quantumEdges : Set graph.arcSet
  classicalEdges_union_quantumEdges : classicalEdges ∪ quantumEdges = Set.univ
  disjoint_classicalEdges_quantumEdges : Disjoint classicalEdges quantumEdges
  outEdges_observed_subset_classicalEdges : ∀ v ∈ observed, outEdges graph v ⊆ classicalEdges
/-- Construct a `CausalGraph` from observed vertices `Vo` and classical edges `Ec`. -/
abbrev CausalGraph.ofSubsets (G : Digraph V) (Vo : Set V) (Ec : Set G.arcSet)
    (hout : ∀ v ∈ Vo, outEdges G v ⊆ Ec) : CausalGraph V :=
  ⟨G, Vo, Voᶜ, Set.union_compl_self Vo, disjoint_compl_right,
    Ec, Ecᶜ, Set.union_compl_self Ec, disjoint_compl_right, hout⟩
/-- Fully observed classical causal graph on `G`. -/
abbrev CausalGraph.allClassicalObserved (G : Digraph V) : CausalGraph V :=
  ⟨G, Set.univ, ∅, Set.univ_union ∅, Set.disjoint_empty _,
    Set.univ, ∅, Set.univ_union ∅, Set.disjoint_empty _, fun _ _ ↦ Set.subset_univ _⟩
section CGProps
variable (CG : CausalGraph V)
theorem CausalGraph.mem_observed_or_unobserved (v : V) : v ∈ CG.observed ∨ v ∈ CG.unobserved :=
  show v ∈ CG.observed ∪ CG.unobserved from CG.observed_union_unobserved ▸ Set.mem_univ v
theorem CausalGraph.mem_unobserved_iff {v : V} : v ∈ CG.unobserved ↔ v ∉ CG.observed :=
  ⟨fun hu ho ↦ Set.disjoint_left.mp CG.disjoint_observed_unobserved ho hu,
    fun hno ↦ (CG.mem_observed_or_unobserved v).resolve_left hno⟩
theorem CausalGraph.mem_quantumEdges_iff {e : CG.graph.arcSet} :
    e ∈ CG.quantumEdges ↔ e ∉ CG.classicalEdges :=
  ⟨fun hq hc ↦ Set.disjoint_left.mp CG.disjoint_classicalEdges_quantumEdges hc hq, fun hnc ↦
    (show e ∈ CG.classicalEdges ∪ CG.quantumEdges from
      CG.classicalEdges_union_quantumEdges ▸ Set.mem_univ e).resolve_left hnc⟩
/-- Incoming classical edges $\mathrm{In}_{\mathrm{c}}(v)$ entering `v`. -/
def inClassicalEdges (v : V) : Set CG.graph.arcSet := inEdges CG.graph v ∩ CG.classicalEdges
/-- Incoming quantum edges $\mathrm{In}_{\mathrm{q}}(v)$ entering `v`. -/
def inQuantumEdges (v : V) : Set CG.graph.arcSet := inEdges CG.graph v ∩ CG.quantumEdges
/-- Outgoing classical edges $\mathrm{Out}_{\mathrm{c}}(v)$ leaving `v`. -/
def outClassicalEdges (v : V) : Set CG.graph.arcSet := outEdges CG.graph v ∩ CG.classicalEdges
/-- Outgoing quantum edges $\mathrm{Out}_{\mathrm{q}}(v)$ leaving `v`. -/
def outQuantumEdges (v : V) : Set CG.graph.arcSet := outEdges CG.graph v ∩ CG.quantumEdges
@[simp] theorem inClassicalEdges_union_inQuantumEdges (v : V) :
    inClassicalEdges CG v ∪ inQuantumEdges CG v = inEdges CG.graph v := by
  rw [inClassicalEdges, inQuantumEdges, ← Set.inter_union_distrib_left,
    CG.classicalEdges_union_quantumEdges, Set.inter_univ]
theorem disjoint_inClassicalEdges_inQuantumEdges (v : V) :
    Disjoint (inClassicalEdges CG v) (inQuantumEdges CG v) :=
  CG.disjoint_classicalEdges_quantumEdges.mono Set.inter_subset_right Set.inter_subset_right
@[simp] theorem outClassicalEdges_union_outQuantumEdges (v : V) :
    outClassicalEdges CG v ∪ outQuantumEdges CG v = outEdges CG.graph v := by
  rw [outClassicalEdges, outQuantumEdges, ← Set.inter_union_distrib_left,
    CG.classicalEdges_union_quantumEdges, Set.inter_univ]
theorem disjoint_outClassicalEdges_outQuantumEdges (v : V) :
    Disjoint (outClassicalEdges CG v) (outQuantumEdges CG v) :=
  CG.disjoint_classicalEdges_quantumEdges.mono Set.inter_subset_right Set.inter_subset_right
variable {CG} {v : V}
@[simp, grind =] theorem mem_inClassicalEdges_iff {e : CG.graph.arcSet} :
    e ∈ inClassicalEdges CG v ↔ e ∈ inEdges CG.graph v ∧ e ∈ CG.classicalEdges := .rfl
@[simp, grind =] theorem mem_inQuantumEdges_iff {e : CG.graph.arcSet} :
    e ∈ inQuantumEdges CG v ↔ e ∈ inEdges CG.graph v ∧ e ∈ CG.quantumEdges := .rfl
@[simp, grind =] theorem mem_outClassicalEdges_iff {e : CG.graph.arcSet} :
    e ∈ outClassicalEdges CG v ↔ e ∈ outEdges CG.graph v ∧ e ∈ CG.classicalEdges := .rfl
@[simp, grind =] theorem mem_outQuantumEdges_iff {e : CG.graph.arcSet} :
    e ∈ outQuantumEdges CG v ↔ e ∈ outEdges CG.graph v ∧ e ∈ CG.quantumEdges := .rfl
@[simp] theorem outClassicalEdges_of_mem_observed (hv : v ∈ CG.observed) :
    outClassicalEdges CG v = outEdges CG.graph v :=
  Set.inter_eq_left.mpr (CG.outEdges_observed_subset_classicalEdges v hv)
@[simp] theorem outQuantumEdges_of_mem_observed (hv : v ∈ CG.observed) :
    outQuantumEdges CG v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ho, hq⟩ ↦
  (CG.mem_quantumEdges_iff.mp hq) (CG.outEdges_observed_subset_classicalEdges v hv ho)
end CGProps
end CausalGraph
/-! ### 2. Edge-set tensor-product Hilbert spaces and operator algebras -/
section EdgeSpace
section EdgeTypes
variable {V : Type*} {D : Digraph V}
/-- Orthonormal product-basis index type for $\mathcal{H}_{E'} = \bigotimes_{e \in E'}
\mathcal{H}_e$, packaged as a structure for unique diamond-free `Fintype` and `DecidableEq`. -/
@[ext] structure EdgeConfig (EdgeBasis : D.arcSet → Type*) (E' : Set D.arcSet) where
  /-- Coordinate assignment mapping each arc `e ∈ E'` to an element of `EdgeBasis e.1`. -/
  coord : ∀ e : E', EdgeBasis e.1
/-- Linear operator C⋆-algebra $\mathcal{L}(\mathcal{H}_{E'})$ on an edge subset `E'`. -/
abbrev EdgeOp (EdgeBasis : D.arcSet → Type*) (E' : Set D.arcSet) :=
  CStarMatrix (EdgeConfig EdgeBasis E') (EdgeConfig EdgeBasis E') ℂ
variable {EdgeBasis : D.arcSet → Type*}
noncomputable instance instFintypeEdgeConfig [Finite V] [∀ e, Finite (EdgeBasis e)]
    {E' : Set D.arcSet} : Fintype (EdgeConfig EdgeBasis E') :=
  have : Finite (EdgeConfig EdgeBasis E') := Finite.of_equiv (∀ e : E', EdgeBasis e.1)
    ⟨EdgeConfig.mk, EdgeConfig.coord, fun _ ↦ rfl, fun _ ↦ rfl⟩
  Fintype.ofFinite _
noncomputable instance instDecidableEqEdgeConfig {E' : Set D.arcSet} :
    DecidableEq (EdgeConfig EdgeBasis E') := Classical.decEq _
instance instUniqueEdgeConfigEmpty : Unique (EdgeConfig EdgeBasis ∅) where
  default := ⟨fun e ↦ False.elim e.2⟩
  uniq b := by ext e; exact False.elim e.2
instance instNonemptyEdgeConfig [∀ e, Nonempty (EdgeBasis e)] {E' : Set D.arcSet} :
    Nonempty (EdgeConfig EdgeBasis E') := ⟨⟨fun e ↦ Classical.arbitrary (EdgeBasis e.1)⟩⟩
end EdgeTypes
section ConfigEquiv
variable {V : Type*} {D : Digraph V}
section Restrict
variable {EdgeBasis : D.arcSet → Type*}
/-- Restrict a basis configuration on `E₂` to a subset `E₁ ⊆ E₂`. -/
def EdgeConfig.restrict {E₁ E₂ : Set D.arcSet} (h : E₁ ⊆ E₂) (b : EdgeConfig EdgeBasis E₂) :
    EdgeConfig EdgeBasis E₁ := ⟨fun e ↦ b.coord ⟨e.1, h e.2⟩⟩
@[simp, grind =] theorem EdgeConfig.restrict_coord {E₁ E₂ : Set D.arcSet} (h : E₁ ⊆ E₂)
    (b : EdgeConfig EdgeBasis E₂) (e : E₁) : (b.restrict h).coord e = b.coord ⟨e.1, h e.2⟩ := rfl
@[simp] theorem EdgeConfig.restrict_rfl {E' : Set D.arcSet} (b : EdgeConfig EdgeBasis E') :
    b.restrict Set.Subset.rfl = b := rfl
@[simp] theorem EdgeConfig.restrict_restrict {E₁ E₂ E₃ : Set D.arcSet} (h₁₂ : E₁ ⊆ E₂)
    (h₂₃ : E₂ ⊆ E₃) (b : EdgeConfig EdgeBasis E₃) :
    (b.restrict h₂₃).restrict h₁₂ = b.restrict (h₁₂.trans h₂₃) := rfl
end Restrict
section Equivs
variable (EdgeBasis : D.arcSet → Type*)
/-- Canonical equivalence between `EdgeConfig EdgeBasis ∅` and `Unit`. -/
def edgeConfigEmptyEquiv : EdgeConfig EdgeBasis ∅ ≃ Unit :=
  ⟨fun _ ↦ (), fun _ ↦ default, fun b ↦ Subsingleton.elim default b, fun _ ↦ rfl⟩
/-- Transport `EdgeConfig` along an equality of edge subsets `E₁ = E₂`. -/
def edgeConfigEqEquiv {E₁ E₂ : Set D.arcSet} (h : E₁ = E₂) :
    EdgeConfig EdgeBasis E₁ ≃ EdgeConfig EdgeBasis E₂ :=
  ⟨EdgeConfig.restrict h.symm.subset, EdgeConfig.restrict h.subset, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem edgeConfigEqEquiv_apply {E₁ E₂ : Set D.arcSet} (h : E₁ = E₂)
    (b : EdgeConfig EdgeBasis E₁) : edgeConfigEqEquiv EdgeBasis h b = b.restrict h.symm.subset :=
  rfl
@[simp] theorem edgeConfigEqEquiv_symm {E₁ E₂ : Set D.arcSet} (h : E₁ = E₂) :
    (edgeConfigEqEquiv EdgeBasis h).symm = edgeConfigEqEquiv EdgeBasis h.symm := rfl
/-- Canonical equivalence between `EdgeConfig EdgeBasis {e₀}` and `EdgeBasis e₀`. -/
def edgeConfigSingletonEquiv (e₀ : D.arcSet) : EdgeConfig EdgeBasis {e₀} ≃ EdgeBasis e₀ where
  toFun b := b.coord ⟨e₀, Set.mem_singleton e₀⟩
  invFun x := ⟨fun e ↦ (Set.mem_singleton_iff.mp e.2).symm ▸ x⟩
  left_inv b := by ext ⟨e, he⟩; obtain rfl : e = e₀ := Set.mem_singleton_iff.mp he; rfl
  right_inv _ := rfl
@[simp] theorem edgeConfigSingletonEquiv_apply (e₀ : D.arcSet) (b : EdgeConfig EdgeBasis {e₀}) :
    edgeConfigSingletonEquiv EdgeBasis e₀ b = b.coord ⟨e₀, Set.mem_singleton e₀⟩ := rfl
/-- Split `EdgeConfig` across a disjoint union `E₁ ∪ E₂`. -/
noncomputable def edgeConfigUnionEquiv {E₁ E₂ : Set D.arcSet} (h : Disjoint E₁ E₂) :
    EdgeConfig EdgeBasis (E₁ ∪ E₂) ≃ EdgeConfig EdgeBasis E₁ × EdgeConfig EdgeBasis E₂ where
  toFun b := (b.restrict Set.subset_union_left, b.restrict Set.subset_union_right)
  invFun p := ⟨fun e ↦ @dite _ (e.1 ∈ E₁) (Classical.propDecidable _)
    (fun he₁ ↦ p.1.coord ⟨e.1, he₁⟩) (fun he₁ ↦ p.2.coord ⟨e.1, e.2.resolve_left he₁⟩)⟩
  left_inv b := by ext e; dsimp only; split_ifs <;> rfl
  right_inv p := by
    ext e <;> dsimp only [EdgeConfig.restrict_coord] <;> split_ifs with he₁
    · rfl
    · exact False.elim (he₁ e.2)
    · exact False.elim (Set.disjoint_left.mp h he₁ e.2)
    · rfl
@[simp] theorem edgeConfigUnionEquiv_apply_fst {E₁ E₂ : Set D.arcSet} (h : Disjoint E₁ E₂)
    (b : EdgeConfig EdgeBasis (E₁ ∪ E₂)) :
    (edgeConfigUnionEquiv EdgeBasis h b).1 = b.restrict Set.subset_union_left := rfl
@[simp] theorem edgeConfigUnionEquiv_apply_snd {E₁ E₂ : Set D.arcSet} (h : Disjoint E₁ E₂)
    (b : EdgeConfig EdgeBasis (E₁ ∪ E₂)) :
    (edgeConfigUnionEquiv EdgeBasis h b).2 = b.restrict Set.subset_union_right := rfl
/-- Split `EdgeConfig EdgeBasis E` across `E₁ ∪ E₂ = E` with `Disjoint E₁ E₂`. -/
noncomputable def edgeConfigSplitEquiv {E E₁ E₂ : Set D.arcSet} (hun : E₁ ∪ E₂ = E)
    (hdj : Disjoint E₁ E₂) :
    EdgeConfig EdgeBasis E ≃ EdgeConfig EdgeBasis E₁ × EdgeConfig EdgeBasis E₂ :=
  (edgeConfigEqEquiv EdgeBasis hun.symm).trans (edgeConfigUnionEquiv EdgeBasis hdj)
end Equivs
theorem edgeConfigSplitEquiv_symm_coord_left {EdgeBasis : D.arcSet → Type*}
    {E E₁ E₂ : Set D.arcSet} (hun : E₁ ∪ E₂ = E) (hdj : Disjoint E₁ E₂)
    (b₁ : EdgeConfig EdgeBasis E₁) (b₂ : EdgeConfig EdgeBasis E₂) (e : E) (he₁ : e.1 ∈ E₁) :
    ((edgeConfigSplitEquiv EdgeBasis hun hdj).symm (b₁, b₂)).coord e = b₁.coord ⟨e.1, he₁⟩ :=
  congrArg (·.1.coord ⟨e.1, he₁⟩) ((edgeConfigSplitEquiv EdgeBasis hun hdj).apply_symm_apply _)
theorem edgeConfigSplitEquiv_symm_coord_right {EdgeBasis : D.arcSet → Type*}
    {E E₁ E₂ : Set D.arcSet} (hun : E₁ ∪ E₂ = E) (hdj : Disjoint E₁ E₂)
    (b₁ : EdgeConfig EdgeBasis E₁) (b₂ : EdgeConfig EdgeBasis E₂) (e : E) (he₂ : e.1 ∈ E₂) :
    ((edgeConfigSplitEquiv EdgeBasis hun hdj).symm (b₁, b₂)).coord e = b₂.coord ⟨e.1, he₂⟩ :=
  congrArg (·.2.coord ⟨e.1, he₂⟩) ((edgeConfigSplitEquiv EdgeBasis hun hdj).apply_symm_apply _)
/-- Equivalence decomposing `EdgeConfig EdgeBasis Set.univ` by incoming edges per vertex. -/
def edgeConfigUnivInEquiv (D : Digraph V) (EdgeBasis : D.arcSet → Type*) :
    EdgeConfig EdgeBasis Set.univ ≃ ∀ v : V, EdgeConfig EdgeBasis (inEdges D v) where
  toFun b v := b.restrict (Set.subset_univ _)
  invFun f := ⟨fun e ↦ (f e.1.1.2).coord ⟨e.1, rfl⟩⟩
  left_inv _ := rfl
  right_inv f := by ext v ⟨e, he⟩; cases he; rfl
/-- Equivalence decomposing `EdgeConfig EdgeBasis Set.univ` by outgoing edges per vertex. -/
def edgeConfigUnivOutEquiv (D : Digraph V) (EdgeBasis : D.arcSet → Type*) :
    EdgeConfig EdgeBasis Set.univ ≃ ∀ v : V, EdgeConfig EdgeBasis (outEdges D v) where
  toFun b v := b.restrict (Set.subset_univ _)
  invFun f := ⟨fun e ↦ (f e.1.1.1).coord ⟨e.1, rfl⟩⟩
  left_inv _ := rfl
  right_inv f := by ext v ⟨e, he⟩; cases he; rfl
end ConfigEquiv
section Reindex
variable {I J I₁ J₁ I₂ J₂ : Type*} [Fintype I] [Fintype J]
  [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
section One
variable (σ : I ≃ J)
/-- Reindex a matrix C⋆-algebra along an index equivalence `σ : I ≃ J`. -/
noncomputable def reindexOp : CStarMatrix I I ℂ ≃⋆ₐ[ℂ] CStarMatrix J J ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ σ
@[simp, grind =] theorem reindexOp_apply (M : CStarMatrix I I ℂ) (i j : J) :
    reindexOp σ M i j = M (σ.symm i) (σ.symm j) := rfl
@[simp] theorem reindexOp_symm : (reindexOp σ).symm = reindexOp σ.symm :=
  (CStarMatrix.reindexₐ_symm (R := ℂ) (A := ℂ) (e := σ)).symm
@[simp] theorem reindexOp_stdBasis [DecidableEq I] [DecidableEq J] (i j : I) :
    reindexOp σ (CStarMatrix.stdBasis i j) = CStarMatrix.stdBasis (σ i) (σ j) := by
  ext a b; simp [CStarMatrix.stdBasis_apply, σ.eq_symm_apply]
@[simp] theorem reindexOp_one [DecidableEq I] [DecidableEq J] : reindexOp σ 1 = 1 := by
  ext a b; simp [CStarMatrix.one_apply]
@[simp] theorem trace_reindexOp (M : CStarMatrix I I ℂ) :
    CStarMatrix.trace (reindexOp σ M) = CStarMatrix.trace M := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, reindexOp_apply]; exact Equiv.sum_comp σ.symm fun i ↦ M i i
@[simp] theorem reindexOp_nonneg_iff (M : CStarMatrix I I ℂ) : 0 ≤ reindexOp σ M ↔ 0 ≤ M := by
  simpa using NonUnitalStarAlgHom.map_le_map_iff (reindexOp σ) (reindexOp σ).injective
    (x := (0 : CStarMatrix I I ℂ)) (y := M)
/-- `reindexOp` packaged as a completely positive map. -/
noncomputable def reindexOpCP : CStarMatrix I I ℂ →CP CStarMatrix J J ℂ :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (reindexOp σ)
@[simp, grind =] theorem reindexOpCP_apply (M : CStarMatrix I I ℂ) :
    reindexOpCP σ M = reindexOp σ M := rfl
theorem isTracePreserving_reindexOpCP : IsTracePreserving (reindexOpCP σ).toLinearMap :=
  fun M ↦ trace_reindexOp σ M
end One
variable (σIn : I₁ ≃ J₁) (σOut : I₂ ≃ J₂)
/-- Conjugate a completely positive map along input/output index equivalences. -/
noncomputable def reindexCP (Φ : CStarMatrix I₁ I₁ ℂ →CP CStarMatrix I₂ I₂ ℂ) :
    CStarMatrix J₁ J₁ ℂ →CP CStarMatrix J₂ J₂ ℂ :=
  (reindexOpCP σOut).comp (Φ.comp (reindexOpCP σIn.symm))
@[simp, grind =] theorem reindexCP_apply (Φ : CStarMatrix I₁ I₁ ℂ →CP CStarMatrix I₂ I₂ ℂ)
    (M : CStarMatrix J₁ J₁ ℂ) :
    reindexCP σIn σOut Φ M = reindexOp σOut (Φ (reindexOp σIn.symm M)) := rfl
theorem isTracePreserving_reindexCP {Φ : CStarMatrix I₁ I₁ ℂ →CP CStarMatrix I₂ I₂ ℂ}
    (hΦ : IsTracePreserving Φ.toLinearMap) : IsTracePreserving (reindexCP σIn σOut Φ).toLinearMap :=
  (isTracePreserving_reindexOpCP σOut).comp (hΦ.comp (isTracePreserving_reindexOpCP σIn.symm))
end Reindex
private lemma cstarMatrix_one_nonneg {I : Type*} [Fintype I] [DecidableEq I] :
    (0 : CStarMatrix I I ℂ) ≤ 1 := by
  have h := star_mul_self_nonneg (1 : CStarMatrix I I ℂ); rwa [star_one, one_mul] at h
private lemma complex_eq_ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z = (z.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
end EdgeSpace
/-! ### 3. Computational-basis decoherence channels -/
section Decoherence
variable {V : Type*} {D : Digraph V} {EdgeBasis : D.arcSet → Type*}
/-- Diagonal Kraus projector onto computational-basis slice `s` along `E' ∩ E_dec`. -/
noncomputable def decohereKraus (E' E_dec : Set D.arcSet)
    (s : EdgeConfig EdgeBasis (E' ∩ E_dec)) : EdgeOp EdgeBasis E' :=
  CStarMatrix.ofMatrix (Matrix.of fun b b' ↦
    if b = b' ∧ b.restrict Set.inter_subset_left = s then (1 : ℂ) else 0)
private lemma decohereKraus_conjTranspose (E' E_dec : Set D.arcSet)
    (s : EdgeConfig EdgeBasis (E' ∩ E_dec)) :
    (decohereKraus (EdgeBasis := EdgeBasis) E' E_dec s).conjTranspose =
      decohereKraus E' E_dec s := by
  ext b b'; simp only [decohereKraus, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
    Matrix.of_apply]; by_cases hbb' : b = b'
  · subst hbb'; split_ifs <;> simp
  · simp [hbb', Ne.symm hbb']
private lemma restrict_inter_eq_iff {E' E_dec : Set D.arcSet} {b b' : EdgeConfig EdgeBasis E'} :
    b.restrict Set.inter_subset_left = b'.restrict (E₁ := E' ∩ E_dec) Set.inter_subset_left ↔
      ∀ e : E', e.1 ∈ E_dec → b.coord e = b'.coord e :=
  ⟨fun h ⟨e, he⟩ hed ↦ congrFun (congrArg EdgeConfig.coord h) ⟨e, he, hed⟩,
    fun h ↦ by ext ⟨e, he, hed⟩; exact h ⟨e, he⟩ hed⟩
section DecFin
variable [Finite V] [∀ e, Finite (EdgeBasis e)]
private lemma decohereKraus_mul_apply (E' E_dec : Set D.arcSet)
    (s : EdgeConfig EdgeBasis (E' ∩ E_dec)) (M : EdgeOp EdgeBasis E')
    (b c : EdgeConfig EdgeBasis E') : (decohereKraus E' E_dec s * M) b c =
      if b.restrict Set.inter_subset_left = s then M b c else 0 := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single b]
  · simp [decohereKraus]
  · intro d _ hdb; simp [decohereKraus, Ne.symm hdb]
  · exact fun hb ↦ absurd (Finset.mem_univ _) hb
theorem sum_decohereKraus_sq (E' E_dec : Set D.arcSet) :
    ∑ s : EdgeConfig EdgeBasis (E' ∩ E_dec),
      (decohereKraus (EdgeBasis := EdgeBasis) E' E_dec s).conjTranspose *
        decohereKraus E' E_dec s = 1 := by
  ext b b'; rw [CStarMatrix.sum_apply]
  simp_rw [decohereKraus_conjTranspose, decohereKraus_mul_apply]
  by_cases hbb' : b = b'
  · subst hbb'; rw [CStarMatrix.one_apply_eq]
    rw [Finset.sum_eq_single (b.restrict Set.inter_subset_left)]
    · simp [decohereKraus]
    · intro s _ hs; simp [hs.symm]
    · exact fun hs ↦ absurd (Finset.mem_univ _) hs
  · rw [CStarMatrix.one_apply_ne hbb']
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [decohereKraus, hbb']
/-- Computational-basis decoherence channel $\mathcal{D}_{E_{\mathrm{dec}}}$ on
$\mathcal{L}(\mathcal{H}_{E'})$. -/
noncomputable def decohereChannel (E' E_dec : Set D.arcSet) :
    QuantumChannel (EdgeConfig EdgeBasis E') (EdgeConfig EdgeBasis E') :=
  QuantumChannel.ofSchrodingerKraus
    (decohereKraus (EdgeBasis := EdgeBasis) E' E_dec) (sum_decohereKraus_sq E' E_dec)
/-- Entrywise evaluation of `decohereChannel`. -/
@[simp, grind =] theorem decohereChannel_apply (E' E_dec : Set D.arcSet)
    (ρ : EdgeOp EdgeBasis E') (b b' : EdgeConfig EdgeBasis E') :
    decohereChannel (EdgeBasis := EdgeBasis) E' E_dec ρ b b' =
      @ite _ (∀ e : E', e.1 ∈ E_dec → b.coord e = b'.coord e) (Classical.propDecidable _)
        (ρ b b') 0 := by
  classical
  rw [decohereChannel, QuantumChannel.ofSchrodingerKraus_apply, CStarMatrix.sum_apply]
  simp_rw [decohereKraus_conjTranspose]
  have hterm (s : EdgeConfig EdgeBasis (E' ∩ E_dec)) :
      (decohereKraus E' E_dec s * ρ * decohereKraus E' E_dec s) b b' =
        if b.restrict Set.inter_subset_left = s ∧ b'.restrict Set.inter_subset_left = s
        then ρ b b' else 0 := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single b']
    · rw [decohereKraus_mul_apply]; dsimp only [decohereKraus, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply]; split_ifs <;> simp_all
    · intro c _ hcb'; rw [decohereKraus_mul_apply]; simp [decohereKraus, hcb']
    · exact fun hb' ↦ absurd (Finset.mem_univ _) hb'
  simp_rw [hterm]
  by_cases hEq : b.restrict (E₁ := E' ∩ E_dec) Set.inter_subset_left =
      b'.restrict Set.inter_subset_left
  · rw [ite_eq_left (restrict_inter_eq_iff.mp hEq),
      Finset.sum_eq_single (b.restrict Set.inter_subset_left)]
    · simp [hEq]
    · intro _ _ hs; simp [hs.symm]
    · exact fun hb ↦ absurd (Finset.mem_univ _) hb
  · rw [ite_eq_right (fun h ↦ hEq (restrict_inter_eq_iff.mpr h))]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with hs; · exact absurd (hs.1.trans hs.2.symm) hEq
      · rfl
@[simp] theorem decohereChannel_empty (E' : Set D.arcSet) :
    decohereChannel (EdgeBasis := EdgeBasis) E' ∅ = QuantumChannel.id _ := by
  ext ρ b b'; rw [decohereChannel_apply]; simp
@[simp] theorem decohereChannel_idem (E' E_dec : Set D.arcSet) (ρ : EdgeOp EdgeBasis E') :
    decohereChannel E' E_dec (decohereChannel E' E_dec ρ) = decohereChannel E' E_dec ρ := by
  ext b b'; rw [decohereChannel_apply, decohereChannel_apply]; split_ifs <;> rfl
@[simp] theorem decohereChannel_comp_self (E' E_dec : Set D.arcSet) :
    (decohereChannel (EdgeBasis := EdgeBasis) E' E_dec).comp (decohereChannel E' E_dec) =
      decohereChannel E' E_dec := by
  ext ρ b b'; exact congrArg (fun M ↦ M b b') (decohereChannel_idem E' E_dec ρ)
/-- Hilbert–Schmidt trace self-duality:
$\mathrm{Tr}[A\,\mathcal{D}(\rho)] = \mathrm{Tr}[\mathcal{D}(A)\,\rho]$. -/
theorem trace_mul_decohereChannel (E' E_dec : Set D.arcSet) (A ρ : EdgeOp EdgeBasis E') :
    CStarMatrix.trace (A * decohereChannel E' E_dec ρ) =
      CStarMatrix.trace (decohereChannel E' E_dec A * ρ) := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, decohereChannel_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases h : ∀ e : E', e.1 ∈ E_dec → b.coord e = b'.coord e
  · rw [ite_eq_left (fun e he ↦ (h e he).symm), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h fun e he ↦ (h' e he).symm), ite_eq_right h, mul_zero, zero_mul]
end DecFin
end Decoherence
/-! ### 4. Causal models on causal graphs -/
section CausalModel
/-- A *quantum causal model* $\mathcal{M}_G$ on `CG`. -/
structure CausalModel {V : Type*} [Fintype V] (CG : CausalGraph V) where
  /-- Orthonormal basis index type of each arc Hilbert space $\mathcal{H}_e$. -/
  EdgeBasis : CG.graph.arcSet → Type*
  /-- Fintype instance for `EdgeBasis e`. -/
  [edgeBasisFintype : ∀ e, Fintype (EdgeBasis e)]
  /-- DecidableEq instance for `EdgeBasis e`. -/
  [edgeBasisDecidableEq : ∀ e, DecidableEq (EdgeBasis e)]
  [edgeBasisNonempty : ∀ e, Nonempty (EdgeBasis e)]
  /-- Finite classical outcome alphabet $X_v$ at each observed vertex $v \in V_{\mathrm{o}}$. -/
  ObsOutcome : CG.observed → Type*
  /-- Fintype instance for `ObsOutcome v`. -/
  [obsOutcomeFintype : ∀ v, Fintype (ObsOutcome v)]
  /-- DecidableEq instance for `ObsOutcome v`. -/
  [obsOutcomeDecidableEq : ∀ v, DecidableEq (ObsOutcome v)]
  [obsOutcomeNonempty : ∀ v, Nonempty (ObsOutcome v)]
  /-- Classical message alphabet $X_e$ carried by each classical arc $e \in E_{\mathrm{c}}$. -/
  ClassicalOutcome : CG.classicalEdges → Type*
  /-- Fintype instance for `ClassicalOutcome e`. -/
  [classicalOutcomeFintype : ∀ e, Fintype (ClassicalOutcome e)]
  /-- Bijection identifying `ClassicalOutcome e` with the computational basis `EdgeBasis e.1`. -/
  classicalBasisEquiv : ∀ e : CG.classicalEdges, ClassicalOutcome e ≃ EdgeBasis e.1
  /-- Bijection identifying `ObsOutcome v` with each outgoing classical arc alphabet of `v`. -/
  obsOutBasisEquiv : ∀ (v : CG.observed) (e : CG.graph.arcSet)
    (he : e ∈ outEdges CG.graph v.1),
    ObsOutcome v ≃ ClassicalOutcome ⟨e, CG.outEdges_observed_subset_classicalEdges v.1 v.2 he⟩
  /-- CPTP channel $\mathcal{C}^v$ at each unobserved vertex $v \in V_{\mathrm{u}}$. -/
  unobsChannel : ∀ v : CG.unobserved,
    QuantumChannel (EdgeConfig EdgeBasis (inEdges CG.graph v.1))
      (EdgeConfig EdgeBasis (outEdges CG.graph v.1))
  unobs_decohere : ∀ v : CG.unobserved, (outClassicalEdges CG v.1).Nonempty →
    (decohereChannel (EdgeBasis := EdgeBasis) (outEdges CG.graph v.1)
      (outClassicalEdges CG v.1)).comp (unobsChannel v) = unobsChannel v
  /-- POVM $\{E_x^v\}_{x \in X_v}$ at each observed vertex $v \in V_{\mathrm{o}}$. -/
  obsPOVM : ∀ v : CG.observed,
    QuantumObservable (EdgeConfig EdgeBasis (inEdges CG.graph v.1)) (ObsOutcome v)
scoped[Papers.arxiv_2502_04168] attribute [instance] CausalModel.edgeBasisFintype
  CausalModel.edgeBasisDecidableEq CausalModel.edgeBasisNonempty CausalModel.obsOutcomeFintype
  CausalModel.obsOutcomeDecidableEq CausalModel.obsOutcomeNonempty
  CausalModel.classicalOutcomeFintype
namespace CausalModel
variable {V : Type*} [Fintype V] {CG : CausalGraph V} (CM : CausalModel CG)
/-- Joint observed event type $\prod_{v \in V_{\mathrm{o}}} X_v$ as a plain dependent Pi-type. -/
abbrev JointOutcome := ∀ v : CG.observed, CM.ObsOutcome v
theorem unobs_decohere_all (v : CG.unobserved) :
    (decohereChannel (EdgeBasis := CM.EdgeBasis) (outEdges CG.graph v.1)
      (outClassicalEdges CG v.1)).comp (CM.unobsChannel v) = CM.unobsChannel v := by
  rcases (outClassicalEdges CG v.1).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, decohereChannel_empty]; ext ρ; rfl
  · exact CM.unobs_decohere v hne
/-- Composite equivalence `CM.ObsOutcome v ≃ CM.EdgeBasis e` for any outgoing arc `e` of `v`. -/
def obsEdgeBasisEquiv (v : CG.observed) (e : CG.graph.arcSet) (he : e ∈ outEdges CG.graph v.1) :
    CM.ObsOutcome v ≃ CM.EdgeBasis e := (CM.obsOutBasisEquiv v e he).trans
  (CM.classicalBasisEquiv ⟨e, CG.outEdges_observed_subset_classicalEdges v.1 v.2 he⟩)
/-- Classical broadcast basis configuration $|x\rangle_{\mathrm{Out}(v)}$ of outcome `x` at `v`. -/
def broadcastConfig (v : CG.observed) (x : CM.ObsOutcome v) :
    EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1) := ⟨fun e ↦ CM.obsEdgeBasisEquiv v e.1 e.2 x⟩
@[simp, grind =] theorem broadcastConfig_coord (v : CG.observed) (x : CM.ObsOutcome v)
    (e : outEdges CG.graph v.1) :
    (CM.broadcastConfig v x).coord e = CM.obsEdgeBasisEquiv v e.1 e.2 x := rfl
/-- Observed vertex CP map $\mathcal{M}_x^v$. -/
noncomputable def obsCPMap (v : CG.observed) (x : CM.ObsOutcome v) :
    EdgeOp CM.EdgeBasis (inEdges CG.graph v.1) →CP EdgeOp CM.EdgeBasis (outEdges CG.graph v.1) where
  toFun ρ := CStarMatrix.trace (CM.obsPOVM v x * ρ) •
    CStarMatrix.stdBasis (CM.broadcastConfig v x) (CM.broadcastConfig v x)
  map_add' _ _ := by simp [CStarMatrix.mul_add, add_smul]
  map_smul' _ _ := by simp [smul_smul]
  map_cstarMatrix_nonneg' l M hM := by
    let σ := CStarMatrix.stdBasis (CM.broadcastConfig v x) (CM.broadcastConfig v x)
    let ψ := QuantumInstrument.measureAndPrepare (CM.obsPOVM v) σ
      (CStarMatrix.isDensityMatrix_pure_stdBasis _) x
    have hEq : (fun ρ ↦ CStarMatrix.trace (CM.obsPOVM v x * ρ) • σ) = ⇑ψ := by
      ext ρ i j; change (CStarMatrix.trace (CM.obsPOVM v x * ρ) • σ) i j =
        (QuantumInstrument.measureAndPrepare (CM.obsPOVM v) σ _ x ρ) i j
      rw [QuantumInstrument.measureAndPrepare_apply, CStarMatrix.trace_mul_comm]
    change 0 ≤ M.map (fun ρ ↦ CStarMatrix.trace (CM.obsPOVM v x * ρ) • σ)
    rw [hEq]; exact ψ.map_cstarMatrix_nonneg' l M hM
@[simp, grind =] theorem obsCPMap_apply (v : CG.observed) (x : CM.ObsOutcome v)
    (ρ : EdgeOp CM.EdgeBasis (inEdges CG.graph v.1)) : CM.obsCPMap v x ρ =
      CStarMatrix.trace (CM.obsPOVM v x * ρ) •
        CStarMatrix.stdBasis (CM.broadcastConfig v x) (CM.broadcastConfig v x) := rfl
theorem trace_obsCPMap (v : CG.observed) (x : CM.ObsOutcome v)
    (ρ : EdgeOp CM.EdgeBasis (inEdges CG.graph v.1)) :
    CStarMatrix.trace (CM.obsCPMap v x ρ) = CStarMatrix.trace (CM.obsPOVM v x * ρ) := by simp
theorem sum_obsCPMap_isTracePreserving (v : CG.observed) :
    IsTracePreserving (CompletelyPositiveMap.sumCP Finset.univ (CM.obsCPMap v)).toLinearMap := by
  intro ρ; change CStarMatrix.trace (CompletelyPositiveMap.sumCP Finset.univ (CM.obsCPMap v) ρ) = _
  rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.trace_sum]; simp_rw [trace_obsCPMap]
  rw [← CStarMatrix.trace_sum, ← Finset.sum_mul, (CM.obsPOVM v).sum_eq_one, one_mul]
/-- Marginalized CPTP channel $\sum_{x \in X_v} \mathcal{M}_x^v$ at an observed vertex. -/
noncomputable def obsTotalChannel (v : CG.observed) :
    QuantumChannel (EdgeConfig CM.EdgeBasis (inEdges CG.graph v.1))
      (EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) :=
  ⟨CompletelyPositiveMap.sumCP Finset.univ (CM.obsCPMap v), CM.sum_obsCPMap_isTracePreserving v⟩
@[simp, grind =] theorem obsTotalChannel_apply (v : CG.observed)
    (ρ : EdgeOp CM.EdgeBasis (inEdges CG.graph v.1)) :
    CM.obsTotalChannel v ρ = ∑ x : CM.ObsOutcome v, CM.obsCPMap v x ρ :=
  CompletelyPositiveMap.sumCP_apply Finset.univ (CM.obsCPMap v) ρ
/-- Unified per-vertex CP map $\mathcal{T}_{x_v}^v$. -/
noncomputable def vertexCPMap (x : CM.JointOutcome) (v : V) :
    EdgeOp CM.EdgeBasis (inEdges CG.graph v) →CP EdgeOp CM.EdgeBasis (outEdges CG.graph v) :=
  @dite _ (v ∈ CG.observed) (Classical.propDecidable _) (fun hv ↦ CM.obsCPMap ⟨v, hv⟩ (x ⟨v, hv⟩))
    (fun hv ↦ (CM.unobsChannel ⟨v, (CG.mem_observed_or_unobserved v).resolve_left hv⟩).toCP)
@[simp] theorem vertexCPMap_of_mem_observed (x : CM.JointOutcome) {v : V} (hv : v ∈ CG.observed) :
    CM.vertexCPMap x v = CM.obsCPMap ⟨v, hv⟩ (x ⟨v, hv⟩) := dite_eq_left hv
@[simp] theorem vertexCPMap_of_mem_unobserved (x : CM.JointOutcome) {v : V}
    (hv : v ∈ CG.unobserved) : CM.vertexCPMap x v = (CM.unobsChannel ⟨v, hv⟩).toCP :=
  dite_eq_right (CG.mem_unobserved_iff.mp hv)
/-- Marginalized per-vertex CPTP channel. -/
noncomputable def totalVertexChannel (v : V) :
    QuantumChannel (EdgeConfig CM.EdgeBasis (inEdges CG.graph v))
      (EdgeConfig CM.EdgeBasis (outEdges CG.graph v)) :=
  @dite _ (v ∈ CG.observed) (Classical.propDecidable _) (fun hv ↦ CM.obsTotalChannel ⟨v, hv⟩)
    (fun hv ↦ CM.unobsChannel ⟨v, (CG.mem_observed_or_unobserved v).resolve_left hv⟩)
@[simp] theorem totalVertexChannel_of_mem_observed {v : V} (hv : v ∈ CG.observed) :
    CM.totalVertexChannel v = CM.obsTotalChannel ⟨v, hv⟩ := dite_eq_left hv
@[simp] theorem totalVertexChannel_of_mem_unobserved {v : V} (hv : v ∈ CG.unobserved) :
    CM.totalVertexChannel v = CM.unobsChannel ⟨v, hv⟩ := dite_eq_right (CG.mem_unobserved_iff.mp hv)
theorem isDensityMatrix_one_of_inEdges_eq_empty {v : V} (hv : inEdges CG.graph v = ∅) :
    CStarMatrix.IsDensityMatrix (1 : EdgeOp CM.EdgeBasis (inEdges CG.graph v)) := by
  rw [CStarMatrix.isDensityMatrix_iff]; refine ⟨cstarMatrix_one_nonneg, ?_⟩
  rw [CStarMatrix.trace_one, Fintype.card_congr (edgeConfigEqEquiv CM.EdgeBasis hv),
    Fintype.card_unique, Nat.cast_one]
/-- Prepared quantum state $\rho^v = \mathcal{C}^v(1)$ at an exogenous unobserved vertex `v`. -/
noncomputable def exogUnobsState (v : CG.unobserved) :
    EdgeOp CM.EdgeBasis (outEdges CG.graph v.1) := CM.unobsChannel v 1
lemma exogUnobsState_def (v : CG.unobserved) : CM.exogUnobsState v = CM.unobsChannel v 1 := rfl
theorem isDensityMatrix_exogUnobsState (v : CG.unobserved) (hv : inEdges CG.graph v.1 = ∅) :
    CStarMatrix.IsDensityMatrix (CM.exogUnobsState v) :=
  (CM.unobsChannel v).map_isDensityMatrix (CM.isDensityMatrix_one_of_inEdges_eq_empty hv)
/-- Exogenous outcome probability $p_x^v = \mathrm{Tr}(E_x^v)$ at an observed source `v`. -/
noncomputable def exogObsProb (v : CG.observed) (x : CM.ObsOutcome v) : ℝ :=
  (CStarMatrix.trace (CM.obsPOVM v x)).re
lemma exogObsProb_def (v : CG.observed) (x : CM.ObsOutcome v) :
    CM.exogObsProb v x = (CStarMatrix.trace (CM.obsPOVM v x)).re := rfl
theorem trace_obsPOVM_eq_ofReal_exogObsProb (v : CG.observed) (x : CM.ObsOutcome v) :
    CStarMatrix.trace (CM.obsPOVM v x) = (CM.exogObsProb v x : ℂ) :=
  complex_eq_ofReal_re_of_nonneg (by
    simpa using CStarMatrix.trace_mul_nonneg cstarMatrix_one_nonneg ((CM.obsPOVM v).nonneg x))
theorem isProbDist_exogObsProb (v : CG.observed) (hv : inEdges CG.graph v.1 = ∅) :
    ProbabilityTheory.IsProbDist (CM.exogObsProb v) := by
  rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · have htr : 0 ≤ CStarMatrix.trace (CM.obsPOVM v x) := by
      simpa using CStarMatrix.trace_mul_nonneg cstarMatrix_one_nonneg ((CM.obsPOVM v).nonneg x)
    exact (Complex.nonneg_iff.mp htr).1
  · have h1 := (CM.obsPOVM v).sum_prob_eq_one (CM.isDensityMatrix_one_of_inEdges_eq_empty hv)
    simp only [QuantumObservable.prob_apply, one_mul, trace_obsPOVM_eq_ofReal_exogObsProb] at h1
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h1)
/-- Subnormalized broadcast state $p_x^v |x\rangle\langle x|_{\mathrm{Out}(v)}$ at source `v`. -/
noncomputable def exogObsSubstate (v : CG.observed) (x : CM.ObsOutcome v) :
    EdgeOp CM.EdgeBasis (outEdges CG.graph v.1) := CM.obsCPMap v x 1
theorem exogObsSubstate_eq (v : CG.observed) (x : CM.ObsOutcome v) :
    CM.exogObsSubstate v x = (CM.exogObsProb v x : ℂ) •
      CStarMatrix.stdBasis (CM.broadcastConfig v x) (CM.broadcastConfig v x) := by
  simp [exogObsSubstate, trace_obsPOVM_eq_ofReal_exogObsProb]
theorem exogObsSubstate_nonneg (v : CG.observed) (x : CM.ObsOutcome v) :
    0 ≤ CM.exogObsSubstate v x := _root_.map_nonneg (CM.obsCPMap v x) cstarMatrix_one_nonneg
theorem isDensityMatrix_sum_exogObsSubstate (v : CG.observed) (hv : inEdges CG.graph v.1 = ∅) :
    CStarMatrix.IsDensityMatrix (∑ x : CM.ObsOutcome v, CM.exogObsSubstate v x) := by
  rw [show (∑ x : CM.ObsOutcome v, CM.exogObsSubstate v x) = CM.obsTotalChannel v 1 from
    (CM.obsTotalChannel_apply v 1).symm]
  exact (CM.obsTotalChannel v).map_isDensityMatrix (CM.isDensityMatrix_one_of_inEdges_eq_empty hv)
end CausalModel
end CausalModel
end Papers.arxiv_2502_04168
