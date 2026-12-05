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
public import Papers.arxiv_2502_04168.TeleGraph
public import Papers.arxiv_2502_04168.DSeparation
/-!
# Quantum and Classical $p$-Separation Definitions and Classical Teleportation Graphs

Formalizes Definition 15 (`\label{def: p-separation}`, $p$-separation with respect to
$\mathcal{G}_{\mathrm{tp}}(G)$), Definition 29 (`\label{def:sn_graph_family}`, classical
split-vertex teleportation graph family $\mathcal{G}^{\mathrm{c}}_{\mathrm{tp}}(G)$ and its
acyclicity), and Definition 30 (`\label{def: cl_p-separation}`, classical $p$-separation
$\perp^{p,c}$) of `arXiv:2502.04168v1` under standard Lean axioms. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168

section QuantumPSep
variable {V : Type*}

/-- **Definition 15**: $V_1$ is $p$-separated from $V_2$ given $V_3$
in directed graph `D`, written $(V_1 \perp^p V_2 \mid V_3)_D$, if there exists a valid split arc set
`E_split` such that `orig '' V₁` and `orig '' V₂` are $d$-separated given
`orig '' V₃ ∪ postSet E_split` in `teleDigraph D E_split`. -/
def IsPSeparated (D : Digraph V) (V₁ V₂ V₃ : Set V) : Prop :=
  ∃ E_split : Set D.arcSet, IsValidSplitSet D E_split ∧
    (teleDigraph D E_split).IsDSeparated (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₂)
      (TeleVertex.orig '' V₃ ∪ postSet E_split)

lemma isPSeparated_def (D : Digraph V) (V₁ V₂ V₃ : Set V) :
    IsPSeparated D V₁ V₂ V₃ = (∃ E_split : Set D.arcSet, IsValidSplitSet D E_split ∧
      (teleDigraph D E_split).IsDSeparated (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₂)
        (TeleVertex.orig '' V₃ ∪ postSet E_split)) := rfl

@[simp, grind =] theorem isPSeparated_iff {D : Digraph V} {V₁ V₂ V₃ : Set V} :
    IsPSeparated D V₁ V₂ V₃ ↔ ∃ E_split : Set D.arcSet, IsValidSplitSet D E_split ∧
      (teleDigraph D E_split).IsDSeparated (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₂)
        (TeleVertex.orig '' V₃ ∪ postSet E_split) := .rfl

end QuantumPSep

section ClassicalTeleGraph
variable {V : Type*}

/-- Outgoing arcs $\bigcup_{v \in V_{\mathrm{split}}} \mathrm{Out}_D(v)$ removed when splitting
vertices `V_split`. -/
def splitVertEdges (D : Digraph V) (V_split : Set V) : Set D.arcSet :=
  {e : D.arcSet | e.1.1 ∈ V_split}

lemma splitVertEdges_def (D : Digraph V) (V_split : Set V) :
    splitVertEdges D V_split = {e : D.arcSet | e.1.1 ∈ V_split} := rfl

@[simp, grind =] theorem mem_splitVertEdges_iff {D : Digraph V} {V_split : Set V} {e : D.arcSet} :
    e ∈ splitVertEdges D V_split ↔ e.1.1 ∈ V_split := .rfl

@[simp] theorem splitVertEdges_empty (D : Digraph V) : splitVertEdges D ∅ = ∅ := by ext e; simp

@[simp] theorem splitVertEdges_univ (D : Digraph V) : splitVertEdges D Set.univ = Set.univ := by
  ext e; simp

/-- Validity predicate for classical split-vertex sets: removing
all outgoing arcs of `V_split` leaves an acyclic spanning subdigraph. -/
def IsValidSplitVertSet (D : Digraph V) (V_split : Set V) : Prop :=
  IsValidSplitSet D (splitVertEdges D V_split)

lemma isValidSplitVertSet_def (D : Digraph V) (V_split : Set V) :
    IsValidSplitVertSet D V_split = IsValidSplitSet D (splitVertEdges D V_split) := rfl

@[simp, grind =] theorem isValidSplitVertSet_iff {D : Digraph V} {V_split : Set V} :
    IsValidSplitVertSet D V_split ↔ (retainedDigraph D (splitVertEdges D V_split)).IsAcyclic := .rfl

theorem isValidSplitVertSet_univ (D : Digraph V) : IsValidSplitVertSet D Set.univ := by
  rw [isValidSplitVertSet_def, splitVertEdges_univ]; exact isValidSplitSet_univ D

theorem isValidSplitVertSet_empty_iff {D : Digraph V} :
    IsValidSplitVertSet D ∅ ↔ D.IsAcyclic := by simp

/-- Vertex carrier $V^{\mathrm{c}}_{\mathrm{tp}} = V \sqcup R \sqcup P$ of a classical
split-vertex teleportation graph $G^{\mathrm{c}}_{\mathrm{tp}}$. -/
inductive ClassicalTeleVertex {V : Type*} (V_split : Set V) : Type _
  | /-- Original vertex $v \in V$. -/ orig (v : V)
  | /-- Pre-selection broadcast vertex $R_v$ for $v \in V_{\mathrm{split}}$. -/ pre (v : V_split)
  | /-- Post-selection comparison vertex $P_v$ for $v \in V_{\mathrm{split}}$. -/ post (v : V_split)

section ClassicalVertexAPI
variable {D : Digraph V} {V_split : Set V}

instance instFiniteClassicalTeleVertex [Finite V] : Finite (ClassicalTeleVertex V_split) :=
  have : Finite V_split := Set.toFinite _
  Finite.of_equiv (V ⊕ V_split ⊕ V_split)
    ⟨fun | .inl v => .orig v | .inr (.inl v) => .pre v | .inr (.inr v) => .post v,
     fun | .orig v => .inl v | .pre v => .inr (.inl v) | .post v => .inr (.inr v),
     fun s ↦ by rcases s with v | v | v <;> rfl, fun x ↦ by cases x <;> rfl⟩

noncomputable instance instFintypeClassicalTeleVertex [Finite V] :
    Fintype (ClassicalTeleVertex V_split) := Fintype.ofFinite _

noncomputable instance instDecidableEqClassicalTeleVertex :
    DecidableEq (ClassicalTeleVertex V_split) := Classical.decEq _

/-- Set of original vertices inside `ClassicalTeleVertex V_split`. -/
def classicalOrigSet (V_split : Set V) : Set (ClassicalTeleVertex V_split) :=
  Set.range ClassicalTeleVertex.orig

/-- Set $\mathcal{R} = \{R_v\}_{v \in V_{\mathrm{split}}}$ of classical pre-selection vertices. -/
def classicalPreSet (V_split : Set V) : Set (ClassicalTeleVertex V_split) :=
  Set.range ClassicalTeleVertex.pre

/-- Set $\mathcal{P} = \{P_v\}_{v \in V_{\mathrm{split}}}$ of classical post-selection vertices. -/
def classicalPostSet (V_split : Set V) : Set (ClassicalTeleVertex V_split) :=
  Set.range ClassicalTeleVertex.post

lemma classicalOrigSet_def (V_split : Set V) :
    classicalOrigSet V_split = Set.range ClassicalTeleVertex.orig := rfl
lemma classicalPreSet_def (V_split : Set V) :
    classicalPreSet V_split = Set.range ClassicalTeleVertex.pre := rfl
lemma classicalPostSet_def (V_split : Set V) :
    classicalPostSet V_split = Set.range ClassicalTeleVertex.post := rfl

theorem classicalOrig_injective :
    Function.Injective (ClassicalTeleVertex.orig (V_split := V_split)) :=
  fun _ _ ↦ ClassicalTeleVertex.orig.inj

theorem classicalPre_injective :
    Function.Injective (ClassicalTeleVertex.pre (V_split := V_split)) :=
  fun _ _ ↦ ClassicalTeleVertex.pre.inj

theorem classicalPost_injective :
    Function.Injective (ClassicalTeleVertex.post (V_split := V_split)) :=
  fun _ _ ↦ ClassicalTeleVertex.post.inj

@[simp] theorem orig_mem_classicalOrigSet (v : V) :
    ClassicalTeleVertex.orig v ∈ classicalOrigSet V_split := ⟨v, rfl⟩
@[simp] theorem pre_notMem_classicalOrigSet (v : V_split) :
    ClassicalTeleVertex.pre v ∉ classicalOrigSet V_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_notMem_classicalOrigSet (v : V_split) :
    ClassicalTeleVertex.post v ∉ classicalOrigSet V_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem pre_mem_classicalPreSet (v : V_split) :
    ClassicalTeleVertex.pre v ∈ classicalPreSet V_split := ⟨v, rfl⟩
@[simp] theorem orig_notMem_classicalPreSet (v : V) :
    ClassicalTeleVertex.orig v ∉ classicalPreSet V_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_notMem_classicalPreSet (v : V_split) :
    ClassicalTeleVertex.post v ∉ classicalPreSet V_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem post_mem_classicalPostSet (v : V_split) :
    ClassicalTeleVertex.post v ∈ classicalPostSet V_split := ⟨v, rfl⟩
@[simp] theorem orig_notMem_classicalPostSet (v : V) :
    ClassicalTeleVertex.orig v ∉ classicalPostSet V_split := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem pre_notMem_classicalPostSet (v : V_split) :
    ClassicalTeleVertex.pre v ∉ classicalPostSet V_split := by rintro ⟨_, ⟨⟩⟩

/-- **Definition 29**: classical teleportation digraph
$G^{\mathrm{c}}_{\mathrm{tp}}$ obtained by splitting vertices `V_split` into broadcast gadgets
$v \to P_v \leftarrow R_v \to \mathrm{Ch}_D(v)$. -/
def classicalTeleDigraph (D : Digraph V) (V_split : Set V) :
    Digraph (ClassicalTeleVertex V_split) where
  Adj
    | .orig u, .orig w => D.Adj u w ∧ u ∉ V_split
    | .orig u, .post v => u = v.1
    | .pre v, .post v' => v = v'
    | .pre v, .orig w => D.Adj v.1 w
    | _, _ => False

@[simp, grind =] theorem classicalTeleDigraph_adj_orig_orig (u w : V) :
    (classicalTeleDigraph D V_split).Adj (.orig u) (.orig w) ↔ D.Adj u w ∧ u ∉ V_split := .rfl
@[simp, grind =] theorem classicalTeleDigraph_adj_orig_post (u : V) (v : V_split) :
    (classicalTeleDigraph D V_split).Adj (.orig u) (.post v) ↔ u = v.1 := .rfl
@[simp, grind =] theorem classicalTeleDigraph_adj_pre_post (v v' : V_split) :
    (classicalTeleDigraph D V_split).Adj (.pre v) (.post v') ↔ v = v' := .rfl
@[simp, grind =] theorem classicalTeleDigraph_adj_pre_orig (v : V_split) (w : V) :
    (classicalTeleDigraph D V_split).Adj (.pre v) (.orig w) ↔ D.Adj v.1 w := .rfl
@[simp] theorem classicalTeleDigraph_not_adj_pre (x : ClassicalTeleVertex V_split) (v : V_split) :
    ¬ (classicalTeleDigraph D V_split).Adj x (.pre v) := by cases x <;> exact id
@[simp] theorem classicalTeleDigraph_not_adj_from_post (v : V_split)
    (y : ClassicalTeleVertex V_split) :
    ¬ (classicalTeleDigraph D V_split).Adj (.post v) y := by cases y <;> exact id

theorem isSource_classicalPre (v : V_split) :
    (classicalTeleDigraph D V_split).IsSource (.pre v) :=
  fun x ↦ classicalTeleDigraph_not_adj_pre x v

theorem isSink_classicalPost (v : V_split) :
    (classicalTeleDigraph D V_split).IsSink (.post v) :=
  fun y ↦ classicalTeleDigraph_not_adj_from_post v y

/-- Every classical teleportation graph $G^{\mathrm{c}}_{\mathrm{tp}} \in
\mathcal{G}^{\mathrm{c}}_{\mathrm{tp}}(D)$ is acyclic. -/
theorem classicalTeleDigraph_isAcyclic (hsplit : IsValidSplitVertSet D V_split) :
    (classicalTeleDigraph D V_split).IsAcyclic := by
  have horig : ∀ {x y : ClassicalTeleVertex V_split},
      Relation.TransGen (classicalTeleDigraph D V_split).Adj x y →
      ∀ {u₀ w₀ : V}, x = .orig u₀ → y = .orig w₀ →
        Relation.TransGen (retainedDigraph D (splitVertEdges D V_split)).Adj u₀ w₀ := by
    intro x y hxy; induction hxy with
    | single hadj => intro _ _ rfl rfl; exact .single ⟨hadj.1, hadj.2⟩
    | @tail z _ hxz hadj ih =>
      intro _ w₀ rfl rfl; cases z with
      | orig _ => exact (ih rfl rfl).tail ⟨hadj.1, hadj.2⟩
      | pre v =>
        obtain ⟨q, _, hqv⟩ := Relation.TransGen.tail'_iff.mp hxz
        exact (isSource_classicalPre v q hqv).elim
      | post v => exact (isSink_classicalPost v (.orig w₀) hadj).elim
  intro w hww; cases w with
  | orig u => exact hsplit u (horig hww rfl rfl)
  | pre v =>
    obtain ⟨q, _, hqv⟩ := Relation.TransGen.tail'_iff.mp hww
    exact isSource_classicalPre v q hqv
  | post v =>
    obtain ⟨q, hvq, _⟩ := Relation.TransGen.head'_iff.mp hww
    exact isSink_classicalPost v q hvq

end ClassicalVertexAPI

/-- **Definition 30**: classical $p$-separation
$(V_1 \perp^{p,c} V_2 \mid V_3)_D$ with respect to the split-vertex graph family
$\mathcal{G}^{\mathrm{c}}_{\mathrm{tp}}(D)$. -/
def IsClassicalPSeparated (D : Digraph V) (V₁ V₂ V₃ : Set V) : Prop :=
  ∃ V_split : Set V, IsValidSplitVertSet D V_split ∧
    (classicalTeleDigraph D V_split).IsDSeparated
      (ClassicalTeleVertex.orig '' V₁) (ClassicalTeleVertex.orig '' V₂)
      (ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split)

lemma isClassicalPSeparated_def (D : Digraph V) (V₁ V₂ V₃ : Set V) :
    IsClassicalPSeparated D V₁ V₂ V₃ = (∃ V_split : Set V, IsValidSplitVertSet D V_split ∧
      (classicalTeleDigraph D V_split).IsDSeparated
        (ClassicalTeleVertex.orig '' V₁) (ClassicalTeleVertex.orig '' V₂)
        (ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split)) := rfl

@[simp, grind =] theorem isClassicalPSeparated_iff {D : Digraph V} {V₁ V₂ V₃ : Set V} :
    IsClassicalPSeparated D V₁ V₂ V₃ ↔ ∃ V_split : Set V, IsValidSplitVertSet D V_split ∧
      (classicalTeleDigraph D V_split).IsDSeparated
        (ClassicalTeleVertex.orig '' V₁) (ClassicalTeleVertex.orig '' V₂)
        (ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split) := .rfl

end ClassicalTeleGraph
end Papers.arxiv_2502_04168
