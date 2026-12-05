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
public import Papers.arxiv_2502_04168.AcyclicProb
public import Papers.arxiv_2502_04168.SelfCycle
import Mathlib.Order.Extension.Linear
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Teleportation Graph Family and Post-Selected Acyclic Causal Models

Formalizes Section 4.2 (`\label{sec:family of acyclic CM}`, Definitions 6 and 8, Lemma 7) and
open-wire edge partitions of `arXiv:2502.04168v1` under standard Lean axioms. Source
discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open QuantumInformation
/-- `reindexOp` preserves density matrices. -/
theorem isDensityMatrix_reindexOp {I J : Type*} [Fintype I] [Fintype J] (σ : I ≃ J)
    {ρ : CStarMatrix I I ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (reindexOp σ ρ) := by
  rw [CStarMatrix.isDensityMatrix_iff]
  exact ⟨(reindexOp_nonneg_iff σ ρ).mpr hρ.nonneg, (trace_reindexOp σ ρ).trans hρ.trace_eq_one⟩
/-- `reindexOp` preserves POVM elements (`0 ≤ E ≤ 1`). -/
theorem isPOVMElement_reindexOp {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (σ : I ≃ J) {E : CStarMatrix I I ℂ} (hE : IsPOVMElement E) :
    IsPOVMElement (reindexOp σ E) := by
  rw [isPOVMElement_iff] at hE ⊢; refine ⟨(reindexOp_nonneg_iff σ E).mpr hE.1, sub_nonneg.mp ?_⟩
  rw [← reindexOp_one σ, ← map_sub]; exact (reindexOp_nonneg_iff σ _).mpr (sub_nonneg.mpr hE.2)
/-! ### 1. Teleportation graph family, Lemma 7, and maximal teleportation graph -/
section TeleGraph
variable {V : Type*}
/-- Spanning subdigraph $G' = (V, E \setminus E_{\mathrm{split}})$.
-/
def retainedDigraph (D : Digraph V) (E_split : Set D.arcSet) : Digraph V where
  Adj u v := ∃ h : D.Adj u v, (⟨(u, v), h⟩ : D.arcSet) ∉ E_split
lemma retainedDigraph_def (D : Digraph V) (E_split : Set D.arcSet) :
    retainedDigraph D E_split =
      ⟨fun u v ↦ ∃ h : D.Adj u v, (⟨(u, v), h⟩ : D.arcSet) ∉ E_split⟩ := rfl
@[simp, grind =] theorem retainedDigraph_adj (D : Digraph V) (E_split : Set D.arcSet) (u v : V) :
    (retainedDigraph D E_split).Adj u v ↔ ∃ h : D.Adj u v, (⟨(u, v), h⟩ : D.arcSet) ∉ E_split :=
  .rfl
theorem retainedDigraph_le (D : Digraph V) (E_split : Set D.arcSet) :
    retainedDigraph D E_split ≤ D := fun _ _ ⟨h, _⟩ ↦ h
@[simp] theorem retainedDigraph_univ (D : Digraph V) : retainedDigraph D Set.univ = ⊥ := by
  ext; simp
@[simp] theorem retainedDigraph_empty (D : Digraph V) : retainedDigraph D ∅ = D := by ext; simp
/-- Validity predicate: `retainedDigraph D E_split` is acyclic. -/
def IsValidSplitSet (D : Digraph V) (E_split : Set D.arcSet) : Prop :=
  (retainedDigraph D E_split).IsAcyclic
lemma isValidSplitSet_def (D : Digraph V) (E_split : Set D.arcSet) :
    IsValidSplitSet D E_split = (retainedDigraph D E_split).IsAcyclic := rfl
@[simp, grind =] theorem isValidSplitSet_iff {D : Digraph V} {E_split : Set D.arcSet} :
    IsValidSplitSet D E_split ↔ (retainedDigraph D E_split).IsAcyclic := .rfl
theorem isValidSplitSet_univ (D : Digraph V) : IsValidSplitSet D Set.univ := by simp
theorem isValidSplitSet_empty_iff {D : Digraph V} :
    IsValidSplitSet D ∅ ↔ D.IsAcyclic := by simp
theorem IsAcyclic.isValidSplitSet_empty {D : Digraph V} (hD : D.IsAcyclic) :
    IsValidSplitSet D ∅ := by simpa using hD
/-- Vertex carrier of the teleportation graph $G_{\mathrm{tp}}$. -/
inductive TeleVertex {V : Type*} {D : Digraph V} (E_split : Set D.arcSet) : Type _
  | /-- Original vertex $v \in V$. -/ orig (v : V)
  | /-- Pre-selection vertex $R_e$. -/ pre (e : E_split)
  | /-- Post-selection vertex $P_e$. -/ post (e : E_split)
section TeleVertexAPI
variable {D : Digraph V} {E_split : Set D.arcSet}
instance instFiniteTeleVertex [Finite V] : Finite (TeleVertex E_split) := by
  have : Finite D.arcSet := Set.toFinite _; have : Finite E_split := Set.toFinite _
  exact Finite.of_equiv (V ⊕ E_split ⊕ E_split)
    ⟨fun | .inl v => .orig v | .inr (.inl e) => .pre e | .inr (.inr e) => .post e,
     fun | .orig v => .inl v | .pre e => .inr (.inl e) | .post e => .inr (.inr e),
     fun s ↦ by rcases s with v | e | e <;> rfl, fun x ↦ by cases x <;> rfl⟩
noncomputable instance instFintypeTeleVertex [Finite V] : Fintype (TeleVertex E_split) :=
  Fintype.ofFinite _
noncomputable instance instDecidableEqTeleVertex : DecidableEq (TeleVertex E_split) :=
  Classical.decEq _
/-- Set of original vertices $\{v\}_{v \in V}$ inside `TeleVertex E_split`. -/
def origSet (E_split : Set D.arcSet) : Set (TeleVertex E_split) := Set.range TeleVertex.orig
/-- Set $\mathcal{R} = \{R_e\}_{e \in E_{\mathrm{split}}}$ of pre-selection vertices. -/
def preSet (E_split : Set D.arcSet) : Set (TeleVertex E_split) := Set.range TeleVertex.pre
/-- Set $\mathcal{P} = \{P_e\}_{e \in E_{\mathrm{split}}}$ of post-selection vertices. -/
def postSet (E_split : Set D.arcSet) : Set (TeleVertex E_split) := Set.range TeleVertex.post
lemma origSet_def (E_split : Set D.arcSet) : origSet E_split = Set.range TeleVertex.orig := rfl
lemma preSet_def (E_split : Set D.arcSet) : preSet E_split = Set.range TeleVertex.pre := rfl
lemma postSet_def (E_split : Set D.arcSet) : postSet E_split = Set.range TeleVertex.post := rfl
theorem orig_injective : Function.Injective (TeleVertex.orig (E_split := E_split)) :=
  fun _ _ ↦ TeleVertex.orig.inj
theorem pre_injective : Function.Injective (TeleVertex.pre (E_split := E_split)) :=
  fun _ _ ↦ TeleVertex.pre.inj
theorem post_injective : Function.Injective (TeleVertex.post (E_split := E_split)) :=
  fun _ _ ↦ TeleVertex.post.inj
@[simp] theorem orig_mem_origSet (v : V) : TeleVertex.orig v ∈ origSet E_split := ⟨v, rfl⟩
@[simp] theorem pre_notMem_origSet (e : E_split) : TeleVertex.pre e ∉ origSet E_split := by
  rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_notMem_origSet (e : E_split) : TeleVertex.post e ∉ origSet E_split := by
  rintro ⟨_, ⟨⟩⟩
@[simp] theorem pre_mem_preSet (e : E_split) : TeleVertex.pre e ∈ preSet E_split := ⟨e, rfl⟩
@[simp] theorem orig_notMem_preSet (v : V) : TeleVertex.orig v ∉ preSet E_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_notMem_preSet (e : E_split) : TeleVertex.post e ∉ preSet E_split := by
  rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_mem_postSet (e : E_split) : TeleVertex.post e ∈ postSet E_split := ⟨e, rfl⟩
@[simp] theorem orig_notMem_postSet (v : V) : TeleVertex.orig v ∉ postSet E_split := by
  rintro ⟨_, ⟨⟩⟩
@[simp] theorem pre_notMem_postSet (e : E_split) : TeleVertex.pre e ∉ postSet E_split := by
  rintro ⟨_, ⟨⟩⟩
theorem disjoint_origSet_preSet (E_split : Set D.arcSet) :
    Disjoint (origSet E_split) (preSet E_split) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ nomatch h₁.trans h₂.symm
theorem disjoint_origSet_postSet (E_split : Set D.arcSet) :
    Disjoint (origSet E_split) (postSet E_split) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ nomatch h₁.trans h₂.symm
theorem disjoint_preSet_postSet (E_split : Set D.arcSet) :
    Disjoint (preSet E_split) (postSet E_split) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ nomatch h₁.trans h₂.symm
/-- Teleportation digraph $G_{\mathrm{tp}}$. -/
def teleDigraph (D : Digraph V) (E_split : Set D.arcSet) : Digraph (TeleVertex E_split) where
  Adj
    | .orig u, .orig v => (retainedDigraph D E_split).Adj u v
    | .orig u, .post e => e.1.1.1 = u
    | .pre e, .post e' => e = e'
    | .pre e, .orig v => e.1.1.2 = v
    | _, _ => False
@[simp] theorem teleDigraph_adj_orig_orig (u v : V) :
    (teleDigraph D E_split).Adj (.orig u) (.orig v) ↔ (retainedDigraph D E_split).Adj u v := .rfl
@[simp] theorem teleDigraph_adj_orig_post (u : V) (e : E_split) :
    (teleDigraph D E_split).Adj (.orig u) (.post e) ↔ e.1.1.1 = u := .rfl
@[simp] theorem teleDigraph_adj_pre_post (e e' : E_split) :
    (teleDigraph D E_split).Adj (.pre e) (.post e') ↔ e = e' := .rfl
@[simp] theorem teleDigraph_adj_pre_orig (e : E_split) (v : V) :
    (teleDigraph D E_split).Adj (.pre e) (.orig v) ↔ e.1.1.2 = v := .rfl
@[simp] theorem teleDigraph_not_adj_pre (x : TeleVertex E_split) (e : E_split) :
    ¬ (teleDigraph D E_split).Adj x (.pre e) := by cases x <;> exact id
@[simp] theorem teleDigraph_not_adj_from_post (e : E_split) (y : TeleVertex E_split) :
    ¬ (teleDigraph D E_split).Adj (.post e) y := by cases y <;> exact id
theorem isSource_pre (e : E_split) : (teleDigraph D E_split).IsSource (.pre e) :=
  fun x ↦ teleDigraph_not_adj_pre x e
theorem isSink_post (e : E_split) : (teleDigraph D E_split).IsSink (.post e) :=
  fun y ↦ teleDigraph_not_adj_from_post e y
/-- Retained arc `(orig e.1.1, orig e.1.2)` in `teleDigraph`. -/
def arcRet (E_split : Set D.arcSet) (e : D.arcSet) (hes : e ∉ E_split) :
    (teleDigraph D E_split).arcSet := ⟨(.orig e.1.1, .orig e.1.2), ⟨e.2, hes⟩⟩
/-- Arc `(orig e.1.1.1, post e)` in `teleDigraph`. -/
def arcOP (E_split : Set D.arcSet) (e : E_split) :
    (teleDigraph D E_split).arcSet := ⟨(.orig e.1.1.1, .post e), rfl⟩
/-- Arc `(pre e, post e)` in `teleDigraph`. -/
def arcPP (E_split : Set D.arcSet) (e : E_split) :
    (teleDigraph D E_split).arcSet := ⟨(.pre e, .post e), rfl⟩
/-- Arc `(pre e, orig e.1.1.2)` in `teleDigraph`. -/
def arcPO (E_split : Set D.arcSet) (e : E_split) :
    (teleDigraph D E_split).arcSet := ⟨(.pre e, .orig e.1.1.2), rfl⟩
theorem transGen_teleDigraph_orig_iff {u v : V} :
    Relation.TransGen (teleDigraph D E_split).Adj (.orig u) (.orig v) ↔
      Relation.TransGen (retainedDigraph D E_split).Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have haux : ∀ {x y : TeleVertex E_split}, Relation.TransGen (teleDigraph D E_split).Adj x y →
        ∀ {u₀ v₀ : V}, x = .orig u₀ → y = .orig v₀ →
          Relation.TransGen (retainedDigraph D E_split).Adj u₀ v₀ := by
      intro x y hxy; induction hxy with
      | single hadj => intro _ _ rfl rfl; exact .single hadj
      | @tail z _ hxz hadj ih =>
        intro _ v₀ rfl rfl; cases z with
        | orig _ => exact (ih rfl rfl).tail hadj
        | pre e =>
          obtain ⟨q, _, hqe⟩ := Relation.TransGen.tail'_iff.mp hxz
          exact (isSource_pre e q hqe).elim
        | post e => exact (isSink_post e (.orig v₀) hadj).elim
    exact haux h rfl rfl
  · induction h with | single hadj => exact .single hadj | tail _ hadj ih => exact ih.tail hadj
@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder {α : Type*} (s : α → α → Prop)
    (hs : IsLinearOrder α s) : LinearOrder α where
  le := s; le_refl := hs.1.1.1.1; le_trans := hs.1.1.2.1
  le_antisymm := hs.1.2.1; le_total := hs.2.1; toDecidableLE := Classical.decRel s
/-- **Hasse / linear-order extension for Lemma 7** (`gencyclic.tex:3229-3233`). -/
theorem exists_tele_linearOrder (hsplit : IsValidSplitSet D E_split) :
    ∃ l : LinearOrder (TeleVertex E_split),
      (∀ (e : E_split) (v : V), @LT.lt _ l.toLT (.pre e) (.orig v)) ∧
      (∀ (v : V) (e : E_split), @LT.lt _ l.toLT (.orig v) (.post e)) ∧
      (∀ (e₁ e₂ : E_split), @LT.lt _ l.toLT (.pre e₁) (.post e₂)) ∧
      (∀ ⦃x y : TeleVertex E_split⦄, (teleDigraph D E_split).Adj x y → @LT.lt _ l.toLT x y) := by
  obtain ⟨lV, hlV⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hsplit
  let r : TeleVertex E_split → TeleVertex E_split → Prop
    | .pre e₁, .pre e₂ | .post e₁, .post e₂ => e₁ = e₂
    | .pre _, .orig _ | .pre _, .post _ | .orig _, .post _ => True
    | .orig u, .orig v => u ≤ v
    | _, _ => False
  have hr : IsPartialOrder (TeleVertex E_split) r :=
    { refl := fun x ↦ by cases x <;> [exact le_rfl; rfl; rfl]
      trans := fun x y z h₁ h₂ ↦ by cases x <;> cases y <;> cases z <;>
        first | exact h₁.trans h₂ | trivial
      antisymm := fun x y h₁ h₂ ↦ by cases x <;> cases y <;>
        first | exact congrArg _ (le_antisymm h₁ h₂) | exact congrArg _ h₁
              | exact h₁.elim | exact h₂.elim }
  obtain ⟨s, hs, hrs⟩ := @extend_partialOrder (TeleVertex E_split) r hr
  let l := linearOrderOfIsLinearOrder s hs
  have hlt {x y} (hxy : r x y) (hne : x ≠ y) : @LT.lt _ l.toLT x y :=
    @lt_of_le_of_ne _ l.toPartialOrder _ _ (hrs _ _ hxy) hne
  refine ⟨l, fun _ _ ↦ hlt trivial (by simp), fun _ _ ↦ hlt trivial (by simp),
    fun _ _ ↦ hlt trivial (by simp), fun x y hadj ↦ match x, y, hadj with
      | .orig _, .orig _, hadj => hlt (hlV hadj).le fun h ↦ (hlV hadj).ne (TeleVertex.orig.inj h)
      | .orig _, .post _, _ | .pre _, .post _, _ | .pre _, .orig _, _ => hlt trivial (by simp)
      | .orig _, .pre _, h | .pre _, .pre _, h | .post _, _, h => h.elim⟩
/-- **Lemma 7**: `teleDigraph` is acyclic. -/
theorem teleDigraph_isAcyclic (hsplit : IsValidSplitSet D E_split) :
    (teleDigraph D E_split).IsAcyclic := by
  intro w hww; cases w with
  | orig v => exact hsplit v (transGen_teleDigraph_orig_iff.mp hww)
  | pre e => obtain ⟨q, _, hqe⟩ := Relation.TransGen.tail'_iff.mp hww; exact isSource_pre e q hqe
  | post e => obtain ⟨q, heq, _⟩ := Relation.TransGen.head'_iff.mp hww; exact isSink_post e q heq
end TeleVertexAPI
section TeleCG
variable (CG : CausalGraph V) (E_split : Set CG.graph.arcSet)
/-- Classical arc predicate on `teleDigraph CG.graph E_split`. -/
def teleIsClassicalArc : (teleDigraph CG.graph E_split).arcSet → Prop
  | ⟨(.orig u, .orig v), h⟩ => (⟨(u, v), h.choose⟩ : CG.graph.arcSet) ∈ CG.classicalEdges
  | ⟨(.orig _, .post e), _⟩ => e.1 ∈ CG.classicalEdges
  | ⟨(.pre _, .post _), _⟩ | ⟨(.pre _, .orig _), _⟩ => False
  | ⟨(x, .pre e), h⟩ => (isSource_pre e x h).elim
  | ⟨(.post e, y), h⟩ => (isSink_post e y h).elim
/-- Quantum arc predicate on `teleDigraph CG.graph E_split`. -/
def teleIsQuantumArc : (teleDigraph CG.graph E_split).arcSet → Prop
  | ⟨(.orig u, .orig v), h⟩ => (⟨(u, v), h.choose⟩ : CG.graph.arcSet) ∈ CG.quantumEdges
  | ⟨(.orig _, .post e), _⟩ => e.1 ∈ CG.quantumEdges
  | ⟨(.pre _, .post _), _⟩ | ⟨(.pre _, .orig _), _⟩ => True
  | ⟨(x, .pre e), h⟩ => (isSource_pre e x h).elim
  | ⟨(.post e, y), h⟩ => (isSink_post e y h).elim
/-- Teleportation causal graph $G_{\mathrm{tp}} \in \mathbb{G}_{\mathrm{tp}}(G)$. -/
abbrev teleCausalGraph : CausalGraph (TeleVertex E_split) where
  graph := teleDigraph CG.graph E_split
  observed := TeleVertex.orig '' CG.observed ∪ postSet E_split
  unobserved := TeleVertex.orig '' CG.unobserved ∪ preSet E_split
  observed_union_unobserved := by
    ext w; simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    exact match w with
      | .orig v => (CG.mem_observed_or_unobserved v).elim
          (fun h ↦ .inl (.inl ⟨v, h, rfl⟩)) (fun h ↦ .inr (.inl ⟨v, h, rfl⟩))
      | .pre e => .inr (.inr ⟨e, rfl⟩)
      | .post e => .inl (.inr ⟨e, rfl⟩)
  disjoint_observed_unobserved := by
    rw [Set.disjoint_left]
    rintro _ (⟨v, hv, rfl⟩ | ⟨_, rfl⟩) (⟨_, hu, hEq⟩ | ⟨_, hEq⟩) <;> cases hEq
    exact Set.disjoint_left.mp CG.disjoint_observed_unobserved hv hu
  classicalEdges := {a | teleIsClassicalArc CG E_split a}
  quantumEdges := {a | teleIsQuantumArc CG E_split a}
  classicalEdges_union_quantumEdges := by
    ext ⟨⟨x, y⟩, h⟩; change teleIsClassicalArc _ _ _ ∨ teleIsQuantumArc _ _ _ ↔ True; rw [iff_true]
    exact match x, y, h with
      | .orig u, .orig v, h =>
        show (⟨(u, v), h.choose⟩ : CG.graph.arcSet) ∈ CG.classicalEdges ∪ CG.quantumEdges from
          CG.classicalEdges_union_quantumEdges ▸ Set.mem_univ _
      | .orig _, .post e, _ => show e.1 ∈ CG.classicalEdges ∪ CG.quantumEdges from
          CG.classicalEdges_union_quantumEdges ▸ Set.mem_univ _
      | .pre _, .post _, _ | .pre _, .orig _, _ => .inr trivial
      | .orig _, .pre _, h | .pre _, .pre _, h | .post _, _, h => h.elim
  disjoint_classicalEdges_quantumEdges := by
    rw [Set.disjoint_left]; rintro ⟨⟨x, y⟩, h⟩ hc hq
    exact match x, y, h, hc, hq with
      | .orig _, .orig _, _, hc, hq | .orig _, .post _, _, hc, hq =>
          Set.disjoint_left.mp CG.disjoint_classicalEdges_quantumEdges hc hq
      | .pre _, .post _, _, hc, _ | .pre _, .orig _, _, hc, _ => hc
      | .orig _, .pre _, h, _, _ | .pre _, .pre _, h, _, _ | .post _, _, h, _, _ => h.elim
  outEdges_observed_subset_classicalEdges := by
    rintro _ (⟨v, hv, rfl⟩ | ⟨e, rfl⟩) ⟨⟨x, y⟩, h⟩ hout <;>
      (rw [mem_outEdges_iff] at hout; dsimp only at hout; subst hout)
    · exact match y, h with
        | .orig _, _ => CG.outEdges_observed_subset_classicalEdges v hv (mem_outEdges_iff.mpr rfl)
        | .pre _, h => h.elim
        | .post _, h => CG.outEdges_observed_subset_classicalEdges v hv (mem_outEdges_iff.mpr h)
    · exact (isSink_post e y h).elim
@[simp] theorem teleCausalGraph_graph :
    (teleCausalGraph CG E_split).graph = teleDigraph CG.graph E_split := rfl
@[simp] theorem teleCausalGraph_observed :
    (teleCausalGraph CG E_split).observed = TeleVertex.orig '' CG.observed ∪ postSet E_split := rfl
@[simp] theorem teleCausalGraph_unobserved :
    (teleCausalGraph CG E_split).unobserved = TeleVertex.orig '' CG.unobserved ∪ preSet E_split :=
  rfl
theorem orig_mem_teleObserved_iff {CG : CausalGraph V} (E_split : Set CG.graph.arcSet) {v : V} :
    TeleVertex.orig v ∈ (teleCausalGraph CG E_split).observed ↔ v ∈ CG.observed := by simp
theorem orig_mem_teleUnobserved_iff {CG : CausalGraph V} (E_split : Set CG.graph.arcSet) {v : V} :
    TeleVertex.orig v ∈ (teleCausalGraph CG E_split).unobserved ↔ v ∈ CG.unobserved := by simp
theorem pre_notMem_teleObserved {CG : CausalGraph V} (E_split : Set CG.graph.arcSet) {e : E_split} :
    TeleVertex.pre e ∉ (teleCausalGraph CG E_split).observed := by simp
theorem post_notMem_teleUnobserved {CG : CausalGraph V} (E_split : Set CG.graph.arcSet)
    {e : E_split} : TeleVertex.post e ∉ (teleCausalGraph CG E_split).unobserved := by simp
end TeleCG
/-- Maximal teleportation digraph $G_{\mathrm{tp}}^{\max}$. -/
def maxTeleDigraph (D : Digraph V) : Digraph (TeleVertex (Set.univ : Set D.arcSet)) :=
  teleDigraph D Set.univ
lemma maxTeleDigraph_def (D : Digraph V) : maxTeleDigraph D = teleDigraph D Set.univ := rfl
theorem maxTeleDigraph_isAcyclic (D : Digraph V) : (maxTeleDigraph D).IsAcyclic :=
  teleDigraph_isAcyclic (isValidSplitSet_univ D)
/-- Maximal teleportation causal graph $G_{\mathrm{tp}}^{\max}$. -/
abbrev maxTeleCausalGraph (CG : CausalGraph V) :
    CausalGraph (TeleVertex (Set.univ : Set CG.graph.arcSet)) := teleCausalGraph CG Set.univ
lemma maxTeleCausalGraph_def (CG : CausalGraph V) :
    maxTeleCausalGraph CG = teleCausalGraph CG Set.univ := rfl
end TeleGraph
/-! ### 2. Teleportation causal models and post-selected success probability -/
section TeleCausalModel
variable {V : Type*} [Fintype V] {CG : CausalGraph V}
/-- Post-selected teleportation protocol assignment on $E_{\mathrm{split}}$. -/
structure TeleProtocolChoice (CM : CausalModel CG) (E_split : Set CG.graph.arcSet) where
  /-- Finite ancilla basis index type for the quantum link $(R_e, P_e)$. -/
  AuxBasis : E_split → Type*
  /-- Fintype instance for `AuxBasis e`. -/
  [auxBasisFintype : ∀ e, Fintype (AuxBasis e)]
  /-- DecidableEq instance for `AuxBasis e`. -/
  [auxBasisDecidableEq : ∀ e, DecidableEq (AuxBasis e)]
  /-- Post-selected teleportation protocol implemented along split edge `e`. -/
  prot : ∀ e : E_split, PostSelectedTeleportation (CM.EdgeBasis e.1) (AuxBasis e)
scoped[Papers.arxiv_2502_04168] attribute [instance] TeleProtocolChoice.auxBasisFintype
  TeleProtocolChoice.auxBasisDecidableEq
instance instNonemptyAuxBasis {CM : CausalModel CG} {E_split : Set CG.graph.arcSet}
    (P : TeleProtocolChoice CM E_split) (e : E_split) : Nonempty (P.AuxBasis e) :=
  ⟨((P.prot e).isDensityMatrix_state.nonempty).some.1⟩
/-- Canonical Bell-state teleportation protocol choice. -/
noncomputable def TeleProtocolChoice.bell (CM : CausalModel CG) (E_split : Set CG.graph.arcSet) :
    TeleProtocolChoice CM E_split :=
  ⟨fun e ↦ CM.EdgeBasis e.1, fun e ↦ bellTeleportation (CM.EdgeBasis e.1)⟩
@[simp] theorem TeleProtocolChoice.bell_prot (CM : CausalModel CG) (E_split : Set CG.graph.arcSet)
    (e : E_split) :
    (TeleProtocolChoice.bell CM E_split).prot e = bellTeleportation (CM.EdgeBasis e.1) := rfl
section Helpers
variable (CM : CausalModel CG) (S : Set CG.graph.arcSet) (P : TeleProtocolChoice CM S)
/-- Orthonormal basis index type on each arc of `teleDigraph`. -/
abbrev tBasis : (teleDigraph CG.graph S).arcSet → Type _
  | ⟨(.orig u, .orig v), h⟩ => CM.EdgeBasis ⟨(u, v), h.choose⟩
  | ⟨(.orig _, .post e), _⟩ | ⟨(.pre e, .orig _), _⟩ => CM.EdgeBasis e.1
  | ⟨(.pre e, .post _), _⟩ => P.AuxBasis e
  | ⟨(x, .pre e), h⟩ => (isSource_pre e x h).elim
  | ⟨(.post e, y), h⟩ => (isSink_post e y h).elim
instance instFintypeTBasis : ∀ a : (teleDigraph CG.graph S).arcSet, Fintype (tBasis CM S P a)
  | ⟨(.orig u, .orig v), h⟩ => inferInstanceAs (Fintype (CM.EdgeBasis ⟨(u, v), h.choose⟩))
  | ⟨(.orig _, .post e), _⟩ | ⟨(.pre e, .orig _), _⟩ => inferInstanceAs (Fintype (CM.EdgeBasis e.1))
  | ⟨(.pre e, .post _), _⟩ => inferInstanceAs (Fintype (P.AuxBasis e))
  | ⟨(x, .pre e), h⟩ => (isSource_pre e x h).elim | ⟨(.post e, y), h⟩ => (isSink_post e y h).elim
noncomputable instance instDecidableEqTBasis (a : (teleDigraph CG.graph S).arcSet) :
    DecidableEq (tBasis CM S P a) := Classical.decEq _
instance instNonemptyTBasis : ∀ a : (teleDigraph CG.graph S).arcSet, Nonempty (tBasis CM S P a)
  | ⟨(.orig u, .orig v), h⟩ => inferInstanceAs (Nonempty (CM.EdgeBasis ⟨(u, v), h.choose⟩))
  | ⟨(.orig _, .post e), _⟩ | ⟨(.pre e, .orig _), _⟩ =>
    inferInstanceAs (Nonempty (CM.EdgeBasis e.1))
  | ⟨(.pre e, .post _), _⟩ => inferInstanceAs (Nonempty (P.AuxBasis e))
  | ⟨(x, .pre e), h⟩ => (isSource_pre e x h).elim | ⟨(.post e, y), h⟩ => (isSink_post e y h).elim
/-- Classical outcome alphabet at each observed vertex of `teleCausalGraph CG S`. -/
abbrev tObs : (teleCausalGraph CG S).observed → Type _
  | ⟨.orig v, hw⟩ => CM.ObsOutcome ⟨v, (orig_mem_teleObserved_iff S).mp hw⟩
  | ⟨.post _, _⟩ => Bool | ⟨.pre _, hw⟩ => (pre_notMem_teleObserved S hw).elim
instance instFintypeTObs : ∀ w : (teleCausalGraph CG S).observed, Fintype (tObs CM S w)
  | ⟨.orig v, hw⟩ =>
    inferInstanceAs (Fintype (CM.ObsOutcome ⟨v, (orig_mem_teleObserved_iff S).mp hw⟩))
  | ⟨.post _, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨.pre _, hw⟩ => (pre_notMem_teleObserved S hw).elim
noncomputable instance instDecidableEqTObs (w : (teleCausalGraph CG S).observed) :
    DecidableEq (tObs CM S w) := Classical.decEq _
instance instNonemptyTObs : ∀ w : (teleCausalGraph CG S).observed, Nonempty (tObs CM S w)
  | ⟨.orig v, hw⟩ =>
    inferInstanceAs (Nonempty (CM.ObsOutcome ⟨v, (orig_mem_teleObserved_iff S).mp hw⟩))
  | ⟨.post _, _⟩ => ⟨true⟩ | ⟨.pre _, hw⟩ => (pre_notMem_teleObserved S hw).elim
/-- Classical message alphabet on each classical arc of `teleCausalGraph CG S`. -/
abbrev tClass : (teleCausalGraph CG S).classicalEdges → Type _
  | ⟨⟨(.orig u, .orig v), h⟩, hc⟩ => CM.ClassicalOutcome ⟨⟨(u, v), h.choose⟩, hc⟩
  | ⟨⟨(.orig _, .post e), _⟩, hc⟩ => CM.ClassicalOutcome ⟨e.1, hc⟩
  | ⟨⟨(.pre _, .post _), _⟩, hc⟩ | ⟨⟨(.pre _, .orig _), _⟩, hc⟩ => hc.elim
  | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim
  | ⟨⟨(.post e, y), h⟩, _⟩ => (isSink_post e y h).elim
instance instFintypeTClass : ∀ c : (teleCausalGraph CG S).classicalEdges, Fintype (tClass CM S c)
  | ⟨⟨(.orig u, .orig v), h⟩, hc⟩ =>
    inferInstanceAs (Fintype (CM.ClassicalOutcome ⟨⟨(u, v), h.choose⟩, hc⟩))
  | ⟨⟨(.orig _, .post e), _⟩, hc⟩ => inferInstanceAs (Fintype (CM.ClassicalOutcome ⟨e.1, hc⟩))
  | ⟨⟨(.pre _, .post _), _⟩, hc⟩ | ⟨⟨(.pre _, .orig _), _⟩, hc⟩ => hc.elim
  | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim
  | ⟨⟨(.post e, y), h⟩, _⟩ => (isSink_post e y h).elim
/-- Incoming-configuration equivalence at `.orig v` in `teleDigraph`. -/
noncomputable def tInO (v : V) :
    EdgeConfig (tBasis CM S P) (inEdges (teleDigraph CG.graph S) (.orig v)) ≃
      EdgeConfig CM.EdgeBasis (inEdges CG.graph v) where
  toFun b := ⟨fun e ↦
    @dite _ (e.1 ∈ S) (Classical.propDecidable _)
      (fun hs ↦ b.coord ⟨arcPO S ⟨e.1, hs⟩,
        mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩)
      (fun hs ↦ b.coord ⟨arcRet S e.1 hs,
        mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩)⟩
  invFun b := ⟨fun
    | ⟨⟨(.orig u, .orig w), h⟩, hw⟩ => b.coord ⟨⟨(u, w), h.choose⟩, TeleVertex.orig.inj hw⟩
    | ⟨⟨(.pre e, .orig _), h⟩, hw⟩ => b.coord ⟨e.1, h.trans (TeleVertex.orig.inj hw)⟩
    | ⟨⟨(.orig _, .post _), _⟩, hw⟩ | ⟨⟨(.pre _, .post _), _⟩, hw⟩ => nomatch hw
    | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim
    | ⟨⟨(.post e, y), h⟩, _⟩ => (isSink_post e y h).elim⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hy⟩; cases x <;> cases y <;> try exact h.elim
    · dsimp only [arcPO, arcRet]; rw [dite_eq_right h.choose_spec]
    · cases hy
    · rename_i e _; cases h; dsimp only [arcPO, arcRet]; rw [dite_eq_left e.2]
    · cases hy
  right_inv _ := by
    ext e; dsimp only [arcPO, arcRet]
    by_cases hs : e.1 ∈ S <;> [rw [dite_eq_left hs]; rw [dite_eq_right hs]]
/-- Outgoing-configuration equivalence at `.orig v` in `teleDigraph`. -/
noncomputable def tOutO (v : V) :
    EdgeConfig (tBasis CM S P) (outEdges (teleDigraph CG.graph S) (.orig v)) ≃
      EdgeConfig CM.EdgeBasis (outEdges CG.graph v) where
  toFun b := ⟨fun e ↦
    @dite _ (e.1 ∈ S) (Classical.propDecidable _)
      (fun hs ↦ b.coord ⟨arcOP S ⟨e.1, hs⟩,
        mem_outEdges_iff.mpr (congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2))⟩)
      (fun hs ↦ b.coord ⟨arcRet S e.1 hs,
        mem_outEdges_iff.mpr (congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2))⟩)⟩
  invFun b := ⟨fun
    | ⟨⟨(.orig u, .orig w), h⟩, hu⟩ => b.coord ⟨⟨(u, w), h.choose⟩, TeleVertex.orig.inj hu⟩
    | ⟨⟨(.orig _, .post e), h⟩, hu⟩ => b.coord ⟨e.1, h.trans (TeleVertex.orig.inj hu)⟩
    | ⟨⟨(.pre _, _), _⟩, hu⟩ | ⟨⟨(.post _, _), _⟩, hu⟩ => nomatch hu
    | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hx⟩; cases x <;> cases y <;> try exact h.elim
    · dsimp only [arcOP, arcRet]; rw [dite_eq_right h.choose_spec]
    · rename_i _ e; cases h; dsimp only [arcOP, arcRet]; rw [dite_eq_left e.2]
    · cases hx
    · cases hx
  right_inv _ := by
    ext e; dsimp only [arcOP, arcRet]
    by_cases hs : e.1 ∈ S <;> [rw [dite_eq_left hs]; rw [dite_eq_right hs]]
lemma tInO_coord_of_mem {v : V}
    (b : EdgeConfig (tBasis CM S P) (inEdges (teleDigraph CG.graph S) (.orig v)))
    (e : inEdges CG.graph v) (hs : e.1 ∈ S) :
    (tInO CM S P v b).coord e =
      b.coord ⟨arcPO S ⟨e.1, hs⟩,
        mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩ :=
  dite_eq_left hs
lemma tInO_coord_of_notMem {v : V}
    (b : EdgeConfig (tBasis CM S P) (inEdges (teleDigraph CG.graph S) (.orig v)))
    (e : inEdges CG.graph v) (hs : e.1 ∉ S) :
    (tInO CM S P v b).coord e =
      b.coord ⟨arcRet S e.1 hs,
        mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩ :=
  dite_eq_right hs
lemma tOutO_coord_of_mem {v : V}
    (b : EdgeConfig (tBasis CM S P) (outEdges (teleDigraph CG.graph S) (.orig v)))
    (e : outEdges CG.graph v) (hs : e.1 ∈ S) :
    (tOutO CM S P v b).coord e =
      b.coord ⟨arcOP S ⟨e.1, hs⟩,
        mem_outEdges_iff.mpr (congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2))⟩ :=
  dite_eq_left hs
lemma tOutO_coord_of_notMem {v : V}
    (b : EdgeConfig (tBasis CM S P) (outEdges (teleDigraph CG.graph S) (.orig v)))
    (e : outEdges CG.graph v) (hs : e.1 ∉ S) :
    (tOutO CM S P v b).coord e =
      b.coord ⟨arcRet S e.1 hs,
        mem_outEdges_iff.mpr (congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2))⟩ :=
  dite_eq_right hs
/-- Incoming-configuration equivalence at `.post e`. -/
def tInP (e : S) : EdgeConfig (tBasis CM S P) (inEdges (teleDigraph CG.graph S) (.post e)) ≃
      CM.EdgeBasis e.1 × P.AuxBasis e where
  toFun b := (b.coord ⟨arcOP S e, rfl⟩, b.coord ⟨arcPP S e, rfl⟩)
  invFun p := ⟨fun
    | ⟨⟨(.orig _, .post _), _⟩, hy⟩ => (TeleVertex.post.inj hy) ▸ p.1
    | ⟨⟨(.pre _, .post _), h⟩, hy⟩ => (h.trans (TeleVertex.post.inj hy)) ▸ p.2
    | ⟨⟨(_, .orig _), _⟩, hy⟩ | ⟨⟨(_, .pre _), _⟩, hy⟩ => nomatch hy
    | ⟨⟨(.post e', y), h⟩, _⟩ => (isSink_post e' y h).elim⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hy⟩; cases x <;> cases y <;> try exact h.elim
    · cases hy
    · cases TeleVertex.post.inj hy; cases h; rfl
    · cases hy
    · cases TeleVertex.post.inj hy; cases h; rfl
  right_inv _ := rfl
/-- Outgoing-configuration equivalence at `.pre e`. -/
def tOutP (e : S) : EdgeConfig (tBasis CM S P) (outEdges (teleDigraph CG.graph S) (.pre e)) ≃
      P.AuxBasis e × CM.EdgeBasis e.1 where
  toFun b := (b.coord ⟨arcPP S e, rfl⟩, b.coord ⟨arcPO S e, rfl⟩)
  invFun q := ⟨fun
    | ⟨⟨(.pre _, .post _), _⟩, hx⟩ => (TeleVertex.pre.inj hx) ▸ q.1
    | ⟨⟨(.pre _, .orig _), _⟩, hx⟩ => (TeleVertex.pre.inj hx) ▸ q.2
    | ⟨⟨(.orig _, _), _⟩, hx⟩ | ⟨⟨(.post _, _), _⟩, hx⟩ => nomatch hx
    | ⟨⟨(x, .pre e'), h⟩, _⟩ => (isSource_pre e' x h).elim⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hx⟩; cases x <;> cases y <;> try exact h.elim
    · cases hx
    · cases hx
    · cases TeleVertex.pre.inj hx; cases h; rfl
    · cases TeleVertex.pre.inj hx; cases h; rfl
  right_inv _ := rfl
private lemma tOutO_classical_iff (v : V)
    (b b' : EdgeConfig (tBasis CM S P) (outEdges (teleDigraph CG.graph S) (.orig v))) :
    (∀ a : outEdges (teleDigraph CG.graph S) (.orig v),
        a.1 ∈ outClassicalEdges (teleCausalGraph CG S) (.orig v) → b.coord a = b'.coord a) ↔
      ∀ e : outEdges CG.graph v, e.1 ∈ outClassicalEdges CG v →
        (tOutO CM S P v b).coord e = (tOutO CM S P v b').coord e := by
  refine ⟨fun h e he ↦ ?_, fun h a ha ↦ ?_⟩
  · by_cases hes : e.1 ∈ S
    · rw [tOutO_coord_of_mem CM S P b e hes, tOutO_coord_of_mem CM S P b' e hes]
      exact h _ ⟨congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2), he.2⟩
    · rw [tOutO_coord_of_notMem CM S P b e hes, tOutO_coord_of_notMem CM S P b' e hes]
      exact h _ ⟨congrArg TeleVertex.orig (mem_outEdges_iff.mp e.2), he.2⟩
  · rw [← (tOutO CM S P v).symm_apply_apply b, ← (tOutO CM S P v).symm_apply_apply b']
    rcases a with ⟨⟨⟨x, y⟩, hadj⟩, hx⟩; cases x <;> cases y <;> try exact hadj.elim
    · exact h ⟨⟨(_, _), hadj.choose⟩, TeleVertex.orig.inj hx⟩ ⟨TeleVertex.orig.inj hx, ha.2⟩
    · exact h ⟨_, hadj.trans (TeleVertex.orig.inj hx)⟩ ⟨hadj.trans (TeleVertex.orig.inj hx), ha.2⟩
    · cases hx
    · cases hx
end Helpers
/-- Teleportation causal model $\mathcal{M}_{G_{\mathrm{tp}}}$. -/
noncomputable abbrev CausalModel.toTeleportationCausalModel (CM : CausalModel CG)
    (E_split : Set CG.graph.arcSet) (P : TeleProtocolChoice CM E_split) :
    CausalModel (teleCausalGraph CG E_split) where
  EdgeBasis := tBasis CM E_split P
  ObsOutcome := tObs CM E_split
  ClassicalOutcome := tClass CM E_split
  classicalBasisEquiv
    | ⟨⟨(.orig u, .orig v), h⟩, hc⟩ => CM.classicalBasisEquiv ⟨⟨(u, v), h.choose⟩, hc⟩
    | ⟨⟨(.orig _, .post e), _⟩, hc⟩ => CM.classicalBasisEquiv ⟨e.1, hc⟩
    | ⟨⟨(.pre _, .post _), _⟩, hc⟩ | ⟨⟨(.pre _, .orig _), _⟩, hc⟩ => hc.elim
    | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim
    | ⟨⟨(.post e, y), h⟩, _⟩ => (isSink_post e y h).elim
  obsOutBasisEquiv
    | ⟨.orig v, hw⟩, ⟨(.orig u, .orig z), h⟩, ha => by
      cases (TeleVertex.orig.inj ha).symm
      exact CM.obsOutBasisEquiv ⟨v, (orig_mem_teleObserved_iff E_split).mp hw⟩
        ⟨(v, z), h.choose⟩ (mem_outEdges_iff.mpr rfl)
    | ⟨.orig v, hw⟩, ⟨(.orig u, .post e), h⟩, ha => by
      cases (TeleVertex.orig.inj ha).symm
      exact CM.obsOutBasisEquiv ⟨v, (orig_mem_teleObserved_iff E_split).mp hw⟩ e.1
        (mem_outEdges_iff.mpr h)
    | ⟨.orig _, _⟩, ⟨(.pre _, _), _⟩, ha | ⟨.orig _, _⟩, ⟨(.post _, _), _⟩, ha => nomatch ha
    | ⟨.orig _, _⟩, ⟨(x, .pre e), h⟩, _ => (isSource_pre e x h).elim
    | ⟨.post e, _⟩, ⟨(_, y), h⟩, ha => (isSink_post e y (by cases ha; exact h)).elim
    | ⟨.pre _, hw⟩, _, _ => (pre_notMem_teleObserved E_split hw).elim
  unobsChannel
    | ⟨.orig v, hw⟩ =>
      let hv := (orig_mem_teleUnobserved_iff E_split).mp hw
      QuantumChannel.mk
        (reindexCP (tInO CM E_split P v).symm (tOutO CM E_split P v).symm
          (CM.unobsChannel ⟨v, hv⟩).toCP)
        (isTracePreserving_reindexCP (tInO CM E_split P v).symm (tOutO CM E_split P v).symm
          (CM.unobsChannel ⟨v, hv⟩).isTracePreserving)
    | ⟨.pre e, _⟩ =>
      QuantumChannel.replace (reindexOp (tOutP CM E_split P e).symm (P.prot e).state)
        (isDensityMatrix_reindexOp _ (P.prot e).isDensityMatrix_state)
    | ⟨.post _, hw⟩ => (post_notMem_teleUnobserved E_split hw).elim
  unobs_decohere
    | ⟨.orig v, hw⟩, _ => by
      let hv := (orig_mem_teleUnobserved_iff E_split).mp hw
      ext ρ b b'; rw [QuantumChannel.comp_apply, decohereChannel_apply]; dsimp only
      conv_rhs =>
        change reindexOp (tOutO CM E_split P v).symm
          ((CM.unobsChannel ⟨v, hv⟩) (reindexOp (tInO CM E_split P v) ρ)) b b'
        rw [← CM.unobs_decohere_all ⟨v, hv⟩, QuantumChannel.comp_apply, reindexOp_apply,
          Equiv.symm_symm, decohereChannel_apply]
      by_cases h : ∀ a : outEdges (teleDigraph CG.graph E_split) (.orig v),
          a.1 ∈ outClassicalEdges (teleCausalGraph CG E_split) (.orig v) → b.coord a = b'.coord a
      · rw [ite_eq_left h, ite_eq_left ((tOutO_classical_iff CM E_split P v b b').mp h)]; rfl
      · rw [ite_eq_right h, ite_eq_right (mt (tOutO_classical_iff CM E_split P v b b').mpr h)]
    | ⟨.pre _, _⟩, ⟨⟨⟨_, y⟩, h⟩, ha⟩ => by
      rw [mem_outClassicalEdges_iff, mem_outEdges_iff] at ha; obtain ⟨rfl, hc⟩ := ha
      cases y <;> first | exact h.elim | exact hc.elim
    | ⟨.post _, hw⟩, _ => (post_notMem_teleUnobserved E_split hw).elim
  obsPOVM
    | ⟨.orig v, hw⟩ =>
      let hv := (orig_mem_teleObserved_iff E_split).mp hw; let σ := (tInO CM E_split P v).symm
      QuantumObservable.mk (fun xv ↦ reindexOp σ (CM.obsPOVM ⟨v, hv⟩ xv))
        (fun xv ↦ (reindexOp_nonneg_iff σ _).mpr ((CM.obsPOVM ⟨v, hv⟩).nonneg xv))
        (show ∑ xv : CM.ObsOutcome ⟨v, hv⟩, reindexOp σ (CM.obsPOVM ⟨v, hv⟩ xv) = 1 by
          rw [← map_sum, (CM.obsPOVM ⟨v, hv⟩).sum_eq_one, reindexOp_one])
    | ⟨.post e, _⟩ =>
      povmOfElement (isPOVMElement_reindexOp (tInP CM E_split P e).symm (P.prot e).isPOVMElement)
    | ⟨.pre _, hw⟩ => (pre_notMem_teleObserved E_split hw).elim
/-- Equivalence splitting joint outcomes of `CM.toTeleportationCausalModel` into
`CM.JointOutcome × (E_split → Bool)`. -/
def teleJointOutcomeEquiv (CM : CausalModel CG) (E_split : Set CG.graph.arcSet)
    (P : TeleProtocolChoice CM E_split) :
    (CM.toTeleportationCausalModel E_split P).JointOutcome ≃
      CM.JointOutcome × (E_split → Bool) where
  toFun y := (fun v ↦ y ⟨.orig v.1, .inl ⟨v.1, v.2, rfl⟩⟩, fun e ↦ y ⟨.post e, .inr ⟨e, rfl⟩⟩)
  invFun p
    | ⟨.orig v, hw⟩ => p.1 ⟨v, (orig_mem_teleObserved_iff E_split).mp hw⟩
    | ⟨.post e, _⟩ => p.2 e
    | ⟨.pre _, hw⟩ => (pre_notMem_teleObserved E_split hw).elim
  left_inv y := by
    funext ⟨w, hw⟩; cases w with
    | orig _ | post _ => rfl | pre _ => exact (pre_notMem_teleObserved E_split hw).elim
  right_inv _ := rfl
@[simp] theorem teleJointOutcomeEquiv_apply_fst (CM : CausalModel CG)
    (E_split : Set CG.graph.arcSet) (P : TeleProtocolChoice CM E_split)
    (y : (CM.toTeleportationCausalModel E_split P).JointOutcome) (v : CG.observed) :
    (teleJointOutcomeEquiv CM E_split P y).1 v = y ⟨.orig v.1, .inl ⟨v.1, v.2, rfl⟩⟩ := rfl
@[simp] theorem teleJointOutcomeEquiv_apply_snd (CM : CausalModel CG)
    (E_split : Set CG.graph.arcSet) (P : TeleProtocolChoice CM E_split)
    (y : (CM.toTeleportationCausalModel E_split P).JointOutcome) (e : E_split) :
    (teleJointOutcomeEquiv CM E_split P y).2 e = y ⟨.post e, .inr ⟨e, rfl⟩⟩ := rfl
/-- Joint outcome $(x, \{p_e = \checkmark\}_{e \in E_{\mathrm{split}}})$ setting all `post e` to
`true`. -/
def postSuccessOutcome {CM : CausalModel CG} {E_split : Set CG.graph.arcSet}
    {P : TeleProtocolChoice CM E_split} (x : CM.JointOutcome) :
    (CM.toTeleportationCausalModel E_split P).JointOutcome :=
  (teleJointOutcomeEquiv CM E_split P).symm (x, fun _ ↦ true)
lemma postSuccessOutcome_def {CM : CausalModel CG} {E_split : Set CG.graph.arcSet}
    {P : TeleProtocolChoice CM E_split} (x : CM.JointOutcome) :
    postSuccessOutcome (E_split := E_split) (P := P) x =
      (teleJointOutcomeEquiv CM E_split P).symm (x, fun _ ↦ true) := rfl
@[simp] theorem teleJointOutcomeEquiv_postSuccessOutcome (CM : CausalModel CG)
    (E_split : Set CG.graph.arcSet) (P : TeleProtocolChoice CM E_split) (x : CM.JointOutcome) :
    teleJointOutcomeEquiv CM E_split P (postSuccessOutcome (E_split := E_split) (P := P) x) =
      (x, fun _ ↦ true) := (teleJointOutcomeEquiv CM E_split P).apply_symm_apply _
/-- Joint probability $\mathrm{Pr}_{\mathrm{acyc}}(x, \{p_e = \checkmark\})_{G_{\mathrm{tp}}}$. -/
noncomputable def jointSuccessProb (CM : CausalModel CG) {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split)
    (x : CM.JointOutcome) : ℝ :=
  (CM.toTeleportationCausalModel E_split P).acyclicProb (teleDigraph_isAcyclic hsplit)
    (postSuccessOutcome (E_split := E_split) (P := P) x)
lemma jointSuccessProb_def (CM : CausalModel CG) {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split)
    (x : CM.JointOutcome) : jointSuccessProb CM hsplit P x =
      (CM.toTeleportationCausalModel E_split P).acyclicProb (teleDigraph_isAcyclic hsplit)
        (postSuccessOutcome (E_split := E_split) (P := P) x) := rfl
theorem jointSuccessProb_nonneg (CM : CausalModel CG) {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split)
    (x : CM.JointOutcome) : 0 ≤ jointSuccessProb CM hsplit P x :=
  (CM.toTeleportationCausalModel E_split P).acyclicProb_nonneg _ _
section ObsFin
variable (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed]
  {E_split : Set CG.graph.arcSet} (hsplit : IsValidSplitSet CG.graph E_split)
  (P : TeleProtocolChoice CM E_split)
/-- Total post-selection success probability $p_{\mathrm{succ}}$. -/
noncomputable def successProb : ℝ := ∑ x : CM.JointOutcome, jointSuccessProb CM hsplit P x
lemma successProb_def :
    successProb CM hsplit P = ∑ x : CM.JointOutcome, jointSuccessProb CM hsplit P x := rfl
theorem successProb_nonneg : 0 ≤ successProb CM hsplit P :=
  Finset.sum_nonneg fun x _ ↦ jointSuccessProb_nonneg CM hsplit P x
/-- Conditional post-selected probability
$\mathrm{Pr}_{\mathrm{acyc}}(x \mid \{p_e = \checkmark\})_{G_{\mathrm{tp}}}$. -/
noncomputable def condTeleportProb (x : CM.JointOutcome) : ℝ :=
  jointSuccessProb CM hsplit P x / successProb CM hsplit P
lemma condTeleportProb_def (x : CM.JointOutcome) :
    condTeleportProb CM hsplit P x = jointSuccessProb CM hsplit P x / successProb CM hsplit P := rfl
theorem condTeleportProb_nonneg (x : CM.JointOutcome) : 0 ≤ condTeleportProb CM hsplit P x :=
  div_nonneg (jointSuccessProb_nonneg CM hsplit P x) (successProb_nonneg CM hsplit P)
end ObsFin
end TeleCausalModel
/-! ### 3. Open-wire composition, self-cycle contraction, and general cyclic probability rule -/
section OpenComposition
section NoFintype
variable {V : Type*} {D : Digraph V} {B : D.arcSet → Type*}
/-- Merge configurations on `E_split` and `E_splitᶜ` into a configuration on `Set.univ`. -/
noncomputable def mergeSplitCompl (E_split : Set D.arcSet) (s : EdgeConfig B E_split)
    (d : EdgeConfig B E_splitᶜ) : EdgeConfig B Set.univ :=
  (edgeConfigSplitEquiv B (Set.union_compl_self E_split) disjoint_compl_right).symm (s, d)
lemma mergeSplitCompl_def (E_split : Set D.arcSet) (s : EdgeConfig B E_split)
    (d : EdgeConfig B E_splitᶜ) : mergeSplitCompl E_split s d =
      (edgeConfigSplitEquiv B (Set.union_compl_self E_split) disjoint_compl_right).symm
        (s, d) := rfl
lemma mergeSplitCompl_left (S : Set D.arcSet) (s : EdgeConfig B S) (d : EdgeConfig B Sᶜ)
    {E' : Set D.arcSet} (hE : E' ⊆ Set.univ) (e : E') (hs : e.1 ∈ S) :
    ((mergeSplitCompl S s d).restrict hE).coord e = s.coord ⟨e.1, hs⟩ :=
  edgeConfigSplitEquiv_symm_coord_left (Set.union_compl_self S) disjoint_compl_right s d
    ⟨e.1, hE e.2⟩ hs
lemma mergeSplitCompl_right (S : Set D.arcSet) (s : EdgeConfig B S) (d : EdgeConfig B Sᶜ)
    {E' : Set D.arcSet} (hE : E' ⊆ Set.univ) (e : E') (hs : e.1 ∉ S) :
    ((mergeSplitCompl S s d).restrict hE).coord e = d.coord ⟨e.1, hs⟩ :=
  edgeConfigSplitEquiv_symm_coord_right (Set.union_compl_self S) disjoint_compl_right s d
    ⟨e.1, hE e.2⟩ hs
theorem inEdges_split_union (S : Set D.arcSet) (v : V) :
    (inEdges D v ∩ S) ∪ (inEdges D v ∩ Sᶜ) = inEdges D v := by
  rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
theorem disjoint_inEdges_split (S : Set D.arcSet) (v : V) :
    Disjoint (inEdges D v ∩ S) (inEdges D v ∩ Sᶜ) :=
  disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
end NoFintype
section OpenSets
variable {V : Type*} [Fintype V] {D : Digraph V} (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V)
/-- Unconsumed split input arcs at step `k` along `σ`. -/
abbrev owRem (k : ℕ) : Set D.arcSet := {e | e ∈ S ∧ k ≤ (σ.symm e.1.2 : ℕ)}
/-- Active produced output and crossing retained arcs at step `k` along `σ`. -/
abbrev owAct (k : ℕ) : Set D.arcSet :=
  {e | (σ.symm e.1.1 : ℕ) < k ∧ (e ∈ S ∨ k ≤ (σ.symm e.1.2 : ℕ))}
/-- Bypass active arcs across vertex `k` along `σ`. -/
abbrev owByp (k : ℕ) : Set D.arcSet :=
  {e | (σ.symm e.1.1 : ℕ) < k ∧ (e ∈ S ∨ k + 1 ≤ (σ.symm e.1.2 : ℕ))}
/-- Internal retained arcs before step `k` along `σ`. -/
abbrev owInt (k : ℕ) : Set D.arcSet := {e | e ∉ S ∧ (σ.symm e.1.2 : ℕ) < k}
lemma ret_arc_lt {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j) {e : D.arcSet} (he : e ∉ S) :
    (σ.symm e.1.1 : ℕ) < (σ.symm e.1.2 : ℕ) :=
  Fin.lt_def.mp (hσ _ _ (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ⟨e.2, he⟩))
lemma mem_in_top_iff {k : ℕ} (hk : k < Fintype.card V) (e : D.arcSet) :
    e ∈ inEdges D (σ ⟨k, hk⟩) ↔ (σ.symm e.1.2 : ℕ) = k := by
  rw [mem_inEdges_iff, ← σ.symm_apply_eq, Fin.ext_iff]
lemma mem_out_top_iff {k : ℕ} (hk : k < Fintype.card V) (e : D.arcSet) :
    e ∈ outEdges D (σ ⟨k, hk⟩) ↔ (σ.symm e.1.1 : ℕ) = k := by
  rw [mem_outEdges_iff, ← σ.symm_apply_eq, Fin.ext_iff]
theorem owRem_zero : owRem S σ 0 = S := by ext e; simp
theorem owAct_zero : owAct S σ 0 = ∅ := by ext e; simp
theorem owRem_card : owRem S σ (Fintype.card V) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun e ⟨_, h⟩ ↦ Nat.not_le_of_gt (σ.symm e.1.2).isLt h
theorem owAct_card : owAct S σ (Fintype.card V) = S := by
  ext e; exact ⟨fun h ↦ h.2.elim id fun hle ↦ absurd hle (Nat.not_le_of_gt (σ.symm e.1.2).isLt),
    fun h ↦ ⟨(σ.symm e.1.1).isLt, .inl h⟩⟩
theorem owRem_eq_union {k : ℕ} (hk : k < Fintype.card V) :
    (inEdges D (σ ⟨k, hk⟩) ∩ S) ∪ owRem S σ (k + 1) = owRem S σ k := by
  ext e; by_cases hs : e ∈ S <;> simp [mem_in_top_iff σ hk, hs]; omega
theorem disjoint_inSplit_owRem {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (inEdges D (σ ⟨k, hk⟩) ∩ S) (owRem S σ (k + 1)) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [Set.mem_inter_iff, mem_in_top_iff σ hk] at h1
  have := h1.1; have := h2.2; omega
theorem owAct_eq_union {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    (inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ) ∪ owByp S σ k = owAct S σ k := by
  ext e; by_cases hs : e ∈ S
  · simp [hs]
  · have := ret_arc_lt hσ hs; simp [mem_in_top_iff σ hk, hs]; omega
theorem disjoint_inRet_owByp {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ) (owByp S σ k) := by
  rw [Set.disjoint_left]; intro e h1 h2
  rw [Set.mem_inter_iff, Set.mem_compl_iff, mem_in_top_iff σ hk] at h1
  exact h2.2.elim h1.2 fun _ ↦ by have := h1.1; omega
theorem owAct_succ_eq_union {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    outEdges D (σ ⟨k, hk⟩) ∪ owByp S σ k = owAct S σ (k + 1) := by
  ext e; by_cases hs : e ∈ S
  · simp [mem_out_top_iff σ hk, hs]; omega
  · have := ret_arc_lt hσ hs; simp [mem_out_top_iff σ hk, hs]; omega
theorem disjoint_outEdges_owByp {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (outEdges D (σ ⟨k, hk⟩)) (owByp S σ k) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_out_top_iff σ hk] at h1; have := h2.1; omega
end OpenSets
end OpenComposition
end Papers.arxiv_2502_04168
