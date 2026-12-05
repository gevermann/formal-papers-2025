module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual

/-!
# Core Definitions for Simplicial Belief Semantics (`arXiv:2512.14647v2`)

This module collects the canonical type, syntax, frame, model, proof-system, and example-index
declarations for the formalization of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in
Simplicial Complexes"* (`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), stated on
`LowerSet (Set N)` (`LowerSet.facets`), `SetRel W W` (`SetRel.IsSerial`, `SetRel.IsEuclidean`,
`SetRel.IsFrameBoundedMorphism`), and the epistemic-doxastic languages $\mathcal{L}_K(Ag)$ and
$\mathcal{L}_{KB}(Ag)$.

## Main declarations

* `Papers.arxiv_2512_14647.IntroVertex`, `FigAgent`, `FigWorld`: finite vertex, agent, and world
  types for Section 1 and Figures 1–4.
* `Papers.arxiv_2512_14647.proj`, `IsUCF`, `IsFacetGenerated`, `SimplicialFrame`,
  `SimplicialModel`, `SimplicialBeliefModel`: simplicial complexes via `LowerSet (Set N)`, agent
  projections, UCF condition, and per-agent belief subcomplexes.
* `Papers.arxiv_2512_14647.EpistemicFormula`, `Formula`, `EpistemicFormula.toFormula`: syntax of
  $\mathcal{L}_K(Ag)$ and $\mathcal{L}_{KB}(Ag)$.
* `Papers.arxiv_2512_14647.RelationalFrame`, `RelationalModel`, `RelationalBeliefFrame`,
  `RelationalBeliefModel`: multi-agent relational frames and models built on `Ag → SetRel W W`,
  with bounded morphisms via `SetRel.IsFrameBoundedMorphism`.
* `Papers.arxiv_2512_14647.FullTheorem`, `FullDerivable`: the Hilbert calculus $\mathsf{FULL}$
  for $\mathcal{L}_{KB}(Ag)$.
* `Papers.arxiv_2512_14647.SimplicialSetBeliefModel`, `KaSCBeliefModel`, `SimpBelModel`: models
  for simplicial-set belief (Section 6, Figure 4) and related-work comparisons.

## Source correspondence

* Section 1: `IntroVertex`.
* Section 2: `proj`, `IsUCF`, `IsFacetGenerated`, `SimplicialFrame`,
  `EpistemicFormula`, `Formula`, `EpistemicFormula.toFormula`, `SimplicialModel`,
  `SimplicialBeliefModel`.
* Section 3, Section 4, & Figures 1–3: `FigAgent`,
  `FigWorld`, `RelationalFrame`, `RelationalModel`, `RelationalModel.IsBoundedMorphism`,
  `RelationalBeliefFrame`, `RelationalBeliefModel`, `RelationalBeliefModel.IsBoundedMorphism`.
* Section 5: `FullTheorem`, `FullDerivable`.
* Section 6: `SimplicialSetBeliefModel`, `KaSCBeliefModel`, `SimpBelModel`.

## Formalization notes

* Section 2 (lines 321–331): `SimplicialBeliefModel` records $\mathcal{F}(S_a) \subseteq
  \mathcal{F}(S)$ as a field `facets_belief_subset` (discharged automatically when $S$ is
  facet-generated or finite) and nonemptiness of $S_a$ as `beliefComplex a ≠ ⊥` (`∅ ∈ beliefComplex
  a`). The v2 perspective-covering condition (`for every a-colored node n, there is X ∈ F(S_a) with
  n ∈ X`, lines 326–330) is formalized separately as `SimplicialBeliefModel.IsNodeCovering`
  (alongside `SimplicialBeliefModel.IsPerspectiveSerial`) in `SimplicialValidity.lean`; see
  `Papers/arxiv_2512_14647/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped SetRel

/-! ### Section 1: Finite Index Types for Section 1 and Figures 1–4 -/

/-- The four vertices $a, b, c, d$ of the introductory simplicial complex from Section 1
consisting of a $1$-simplex $\{b, c\}$ and a $2$-simplex $\{a, c, d\}$ glued at $\{c\}$. -/
inductive IntroVertex : Type
  /-- Vertex $a$ of the $2$-simplex $\{a, c, d\}$. -/
  | a
  /-- Vertex $b$ of the $1$-simplex $\{b, c\}$. -/
  | b
  /-- Shared vertex $c$ gluing $\{b, c\}$ and $\{a, c, d\}$. -/
  | c
  /-- Vertex $d$ of the $2$-simplex $\{a, c, d\}$. -/
  | d
  deriving DecidableEq

/-- Finite enumeration of the four vertices of `IntroVertex`. -/
scoped instance instFintypeIntroVertex : Fintype IntroVertex where
  elems := {.a, .b, .c, .d}
  complete v := by cases v <;> simp

/-- The three agents $Ag = \{a, b, c\}$ of Figures 1–4. -/
inductive FigAgent : Type
  /-- Agent $a$ (red arrows in Figures 1 and 2). -/
  | a
  /-- Agent $b$ (blue arrows in Figures 1 and 2). -/
  | b
  /-- Agent $c$ (green arrows in Figures 1 and 2). -/
  | c
  deriving DecidableEq

/-- Finite enumeration of `FigAgent`. -/
scoped instance instFintypeFigAgent : Fintype FigAgent where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- Default inhabitant `FigAgent.a` of `FigAgent`. -/
scoped instance instInhabitedFigAgent : Inhabited FigAgent := ⟨.a⟩

/-- `FigAgent` has at least two distinct agents ($a \neq b$). -/
scoped instance instNontrivialFigAgent : Nontrivial FigAgent := ⟨⟨.a, .b, by decide⟩⟩

/-- The three worlds $W = \{w_0, w_1, w_2\}$ of Figure 1. -/
inductive FigWorld : Type
  /-- World $w_0$, doxastically inaccessible to all three agents. -/
  | w0
  /-- World $w_1$, considered possible by agents $a$ and $b$. -/
  | w1
  /-- World $w_2$, considered possible by agents $a$ and $c$. -/
  | w2
  deriving DecidableEq

/-- Finite enumeration of `FigWorld`. -/
scoped instance instFintypeFigWorld : Fintype FigWorld where
  elems := {.w0, .w1, .w2}
  complete w := by cases w <;> simp

/-- Default inhabitant `FigWorld.w0` of `FigWorld`. -/
scoped instance instInhabitedFigWorld : Inhabited FigWorld := ⟨.w0⟩

/-- `FigWorld` is nonempty. -/
scoped instance instNonemptyFigWorld : Nonempty FigWorld := ⟨.w0⟩

/-- `FigWorld` has at least two distinct worlds ($w_0 \neq w_1$). -/
scoped instance instNontrivialFigWorld : Nontrivial FigWorld := ⟨⟨.w0, .w1, by decide⟩⟩

/-! ### Section 2: Agent Projection, UCF Condition, and Simplicial Frames -/

/-- The $a$-projection $\pi_a(Z) = V^{-1}(\{a\}) \cap Z$ of a set of nodes $Z$ under a
coloring function $V : N \to Ag$, selecting the $a$-colored nodes of $Z$. -/
def proj {Ag N : Type*} (V : N → Ag) (a : Ag) (Z : Set N) : Set N := V ⁻¹' {a} ∩ Z

/-- Definitional expansion of `proj`. -/
theorem proj_def {Ag N : Type*} (V : N → Ag) (a : Ag) (Z : Set N) :
    proj V a Z = V ⁻¹' {a} ∩ Z := rfl

/-- A node $n$ belongs to $\pi_a(Z)$ if and only if $V(n) = a$ and $n \in Z$. -/
@[simp, grind =]
theorem mem_proj_iff {Ag N : Type*} {V : N → Ag} {a : Ag} {Z : Set N} {n : N} :
    n ∈ proj V a Z ↔ V n = a ∧ n ∈ Z := Iff.rfl

/-- A simplicial complex $S : \mathrm{LowerSet}\, (\mathrm{Set}\, N)$ satisfies the Uniquely
Colored Facets (UCF) condition with respect to a coloring $V : N \to Ag$ if for every facet
$X \in \mathcal{F}(S)$ and every agent $a \in Ag$, there is a unique node $n \in X$ such that
$V(n) = a$. -/
def IsUCF {Ag N : Type*} (V : N → Ag) (S : LowerSet (Set N)) : Prop :=
  ∀ ⦃X : Set N⦄, X ∈ S.facets → ∀ a : Ag, ∃! n : N, n ∈ X ∧ V n = a

/-- Definitional expansion of `IsUCF`. -/
theorem isUCF_def {Ag N : Type*} (V : N → Ag) (S : LowerSet (Set N)) :
    IsUCF V S = (∀ ⦃X : Set N⦄, X ∈ S.facets → ∀ a : Ag, ∃! n : N, n ∈ X ∧ V n = a) := rfl

/-- Characterization of `IsUCF`. -/
@[simp, grind =]
theorem isUCF_iff {Ag N : Type*} {V : N → Ag} {S : LowerSet (Set N)} :
    IsUCF V S ↔ ∀ ⦃X : Set N⦄, X ∈ S.facets → ∀ a : Ag, ∃! n : N, n ∈ X ∧ V n = a := Iff.rfl

/-- A simplicial complex $S : \mathrm{LowerSet}\, (\mathrm{Set}\, N)$ is facet-generated if every
face $X \in S$ is contained in at least one facet $Y \in \mathcal{F}(S)$. -/
def IsFacetGenerated {N : Type*} (S : LowerSet (Set N)) : Prop :=
  ∀ ⦃X : Set N⦄, X ∈ S → ∃ Y ∈ S.facets, X ⊆ Y

/-- Definitional expansion of `IsFacetGenerated`. -/
theorem isFacetGenerated_def {N : Type*} (S : LowerSet (Set N)) :
    IsFacetGenerated S = (∀ ⦃X : Set N⦄, X ∈ S → ∃ Y ∈ S.facets, X ⊆ Y) := rfl

/-- Characterization of `IsFacetGenerated`. -/
@[simp, grind =]
theorem isFacetGenerated_iff {N : Type*} {S : LowerSet (Set N)} :
    IsFacetGenerated S ↔ ∀ ⦃X : Set N⦄, X ∈ S → ∃ Y ∈ S.facets, X ⊆ Y := Iff.rfl

/-- A simplicial frame $(N, V, S)$ over agent type `Ag` and node type `N` consists of a coloring
function $V : N \to Ag$ and a downward-closed simplicial complex $S : \mathrm{LowerSet}\,
(\mathrm{Set}\, N)$ satisfying the Uniquely Colored Facets (UCF) condition. -/
structure SimplicialFrame (Ag N : Type*) where
  /-- The coloring function $V : N \to Ag$ assigning an agent to each node. -/
  color : N → Ag
  /-- The downward-closed simplicial complex $S \subseteq 2^N$. -/
  complex : LowerSet (Set N)
  /-- The Uniquely Colored Facets (UCF) condition on `complex`. -/
  isUCF : IsUCF color complex

namespace SimplicialFrame

variable {Ag N : Type*}

/-- The set of facets $\mathcal{F}(S)$ of a simplicial frame. -/
def facets (F : SimplicialFrame Ag N) : Set (Set N) := F.complex.facets

/-- Definitional expansion of `SimplicialFrame.facets`. -/
theorem facets_def (F : SimplicialFrame Ag N) : F.facets = F.complex.facets := rfl

/-- Membership in `F.facets` unfolds to `F.complex.IsFacet`. -/
@[simp, grind =]
theorem mem_facets_iff (F : SimplicialFrame Ag N) {X : Set N} :
    X ∈ F.facets ↔ F.complex.IsFacet X := LowerSet.mem_facets_iff

/-- The agent projection $\pi_a(Z) = V^{-1}(\{a\}) \cap Z$ in a simplicial frame. -/
def proj (F : SimplicialFrame Ag N) (a : Ag) (Z : Set N) : Set N :=
  Papers.arxiv_2512_14647.proj F.color a Z

/-- Definitional expansion of `SimplicialFrame.proj`. -/
theorem proj_def (F : SimplicialFrame Ag N) (a : Ag) (Z : Set N) :
    F.proj a Z = Papers.arxiv_2512_14647.proj F.color a Z := rfl

/-- Membership in `F.proj a Z`. -/
@[simp, grind =]
theorem mem_proj_iff (F : SimplicialFrame Ag N) {a : Ag} {Z : Set N} {n : N} :
    n ∈ F.proj a Z ↔ F.color n = a ∧ n ∈ Z := Iff.rfl

end SimplicialFrame

/-! ### Section 3: Epistemic and Doxastic Languages -/

/-- The purely epistemic language $\mathcal{L}_K(Ag)$ over agents `Ag` and propositional atoms
`P`, generated by $\varphi ::= P \mid \bot \mid \varphi \to \psi \mid K_a \varphi$. -/
inductive EpistemicFormula (Ag P : Type*) : Type _
  /-- Propositional variable $P \in \mathfrak{P}$. -/
  | var : P → EpistemicFormula Ag P
  /-- Falsity $\bot$. -/
  | bot : EpistemicFormula Ag P
  /-- Implication $\varphi \to \psi$. -/
  | imp : EpistemicFormula Ag P → EpistemicFormula Ag P → EpistemicFormula Ag P
  /-- Knowledge modality $K_a \varphi$ for agent $a \in Ag$. -/
  | know : Ag → EpistemicFormula Ag P → EpistemicFormula Ag P
  deriving DecidableEq

namespace EpistemicFormula

variable {Ag P : Type*}

/-- Negation $\neg \varphi := \varphi \to \bot$ in $\mathcal{L}_K(Ag)$. -/
def neg (φ : EpistemicFormula Ag P) : EpistemicFormula Ag P := .imp φ .bot

/-- Definitional expansion of `EpistemicFormula.neg`. -/
theorem neg_def (φ : EpistemicFormula Ag P) : φ.neg = .imp φ .bot := rfl

/-- Truth $\top := \neg \bot$ in $\mathcal{L}_K(Ag)$. -/
def top : EpistemicFormula Ag P := .neg .bot

/-- Definitional expansion of `EpistemicFormula.top`. -/
theorem top_def : (top : EpistemicFormula Ag P) = .neg .bot := rfl

/-- Disjunction $\varphi \lor \psi := \neg \varphi \to \psi$ in $\mathcal{L}_K(Ag)$. -/
def or (φ ψ : EpistemicFormula Ag P) : EpistemicFormula Ag P := .imp φ.neg ψ

/-- Definitional expansion of `EpistemicFormula.or`. -/
theorem or_def (φ ψ : EpistemicFormula Ag P) : φ.or ψ = .imp φ.neg ψ := rfl

/-- Conjunction $\varphi \land \psi := \neg (\varphi \to \neg \psi)$ in $\mathcal{L}_K(Ag)$. -/
def and (φ ψ : EpistemicFormula Ag P) : EpistemicFormula Ag P := .neg (.imp φ ψ.neg)

/-- Definitional expansion of `EpistemicFormula.and`. -/
theorem and_def (φ ψ : EpistemicFormula Ag P) : φ.and ψ = .neg (.imp φ ψ.neg) := rfl

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$
in $\mathcal{L}_K(Ag)$. -/
def iff (φ ψ : EpistemicFormula Ag P) : EpistemicFormula Ag P :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional expansion of `EpistemicFormula.iff`. -/
theorem iff_def (φ ψ : EpistemicFormula Ag P) :
    φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

end EpistemicFormula

/-- The combined knowledge-and-belief language $\mathcal{L}_{KB}(Ag)$ over agents `Ag` and
propositional atoms `P`, extending $\mathcal{L}_K(Ag)$ with unary belief modalities $B_a$ for
each agent $a \in Ag$. -/
inductive Formula (Ag P : Type*) : Type _
  /-- Propositional variable $P \in \mathfrak{P}$. -/
  | var : P → Formula Ag P
  /-- Falsity $\bot$. -/
  | bot : Formula Ag P
  /-- Implication $\varphi \to \psi$. -/
  | imp : Formula Ag P → Formula Ag P → Formula Ag P
  /-- Knowledge modality $K_a \varphi$ for agent $a \in Ag$. -/
  | know : Ag → Formula Ag P → Formula Ag P
  /-- Belief modality $B_a \varphi$ for agent $a \in Ag$. -/
  | believe : Ag → Formula Ag P → Formula Ag P
  deriving DecidableEq

namespace Formula

variable {Ag P : Type*}

/-- Negation $\neg \varphi := \varphi \to \bot$ in $\mathcal{L}_{KB}(Ag)$. -/
def neg (φ : Formula Ag P) : Formula Ag P := .imp φ .bot

/-- Definitional expansion of `Formula.neg`. -/
theorem neg_def (φ : Formula Ag P) : φ.neg = .imp φ .bot := rfl

/-- Truth $\top := \neg \bot$ in $\mathcal{L}_{KB}(Ag)$. -/
def top : Formula Ag P := .neg .bot

/-- Definitional expansion of `Formula.top`. -/
theorem top_def : (top : Formula Ag P) = .neg .bot := rfl

/-- Disjunction $\varphi \lor \psi := \neg \varphi \to \psi$ in $\mathcal{L}_{KB}(Ag)$. -/
def or (φ ψ : Formula Ag P) : Formula Ag P := .imp φ.neg ψ

/-- Definitional expansion of `Formula.or`. -/
theorem or_def (φ ψ : Formula Ag P) : φ.or ψ = .imp φ.neg ψ := rfl

/-- Conjunction $\varphi \land \psi := \neg (\varphi \to \neg \psi)$ in
$\mathcal{L}_{KB}(Ag)$. -/
def and (φ ψ : Formula Ag P) : Formula Ag P := .neg (.imp φ ψ.neg)

/-- Definitional expansion of `Formula.and`. -/
theorem and_def (φ ψ : Formula Ag P) : φ.and ψ = .neg (.imp φ ψ.neg) := rfl

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$
in $\mathcal{L}_{KB}(Ag)$. -/
def iff (φ ψ : Formula Ag P) : Formula Ag P := .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional expansion of `Formula.iff`. -/
theorem iff_def (φ ψ : Formula Ag P) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

end Formula

namespace EpistemicFormula

variable {Ag P : Type*}

/-- Canonical embedding of the epistemic language $\mathcal{L}_K(Ag)$ into the combined
language $\mathcal{L}_{KB}(Ag)$. -/
def toFormula : EpistemicFormula Ag P → Formula Ag P
  | .var p => .var p
  | .bot => .bot
  | .imp φ ψ => .imp φ.toFormula ψ.toFormula
  | .know a φ => .know a φ.toFormula

@[simp, grind =]
theorem toFormula_var (p : P) :
    (EpistemicFormula.var p : EpistemicFormula Ag P).toFormula = .var p := rfl

@[simp, grind =]
theorem toFormula_bot : (EpistemicFormula.bot : EpistemicFormula Ag P).toFormula = .bot := rfl

@[simp, grind =]
theorem toFormula_imp (φ ψ : EpistemicFormula Ag P) :
    (EpistemicFormula.imp φ ψ).toFormula = .imp φ.toFormula ψ.toFormula := rfl

@[simp, grind =]
theorem toFormula_know (a : Ag) (φ : EpistemicFormula Ag P) :
    (EpistemicFormula.know a φ).toFormula = .know a φ.toFormula := rfl

@[simp, grind =]
theorem toFormula_neg (φ : EpistemicFormula Ag P) : φ.neg.toFormula = φ.toFormula.neg := rfl

@[simp, grind =]
theorem toFormula_top :
    (EpistemicFormula.top : EpistemicFormula Ag P).toFormula = Formula.top := rfl

@[simp, grind =]
theorem toFormula_or (φ ψ : EpistemicFormula Ag P) :
    (φ.or ψ).toFormula = φ.toFormula.or ψ.toFormula := rfl

@[simp, grind =]
theorem toFormula_and (φ ψ : EpistemicFormula Ag P) :
    (φ.and ψ).toFormula = φ.toFormula.and ψ.toFormula := rfl

@[simp, grind =]
theorem toFormula_iff (φ ψ : EpistemicFormula Ag P) :
    (φ.iff ψ).toFormula = φ.toFormula.iff ψ.toFormula := rfl

end EpistemicFormula

/-! ### Section 4: Simplicial Models and Simplicial Belief Models -/

/-- A simplicial model $\mathcal{M} = (N, V, S, L)$ for multi-agent knowledge extends a
simplicial frame $(N, V, S)$ with a valuation $L : \mathfrak{P} \to 2^{\mathcal{F}(S)}$
assigning to each propositional atom the set of facets at which it is true. -/
structure SimplicialModel (Ag P N : Type*) extends SimplicialFrame Ag N where
  /-- Valuation function assigning to each propositional atom $p$ a set of faces/facets. -/
  val : P → Set (Set N)

/-- A simplicial belief model $\mathcal{M} = (N, V, S, \{S_a\}_{a \in Ag}, L)$ consists of a
simplicial model $(N, V, S, L)$ together with a family of nonempty simplicial complexes
$S_a \le S$ for each agent $a \in Ag$ such that each $S_a$ satisfies the UCF condition and
$\mathcal{F}(S_a) \subseteq \mathcal{F}(S)$. -/
structure SimplicialBeliefModel (Ag P N : Type*) extends SimplicialModel Ag P N where
  /-- The belief subcomplex $S_a \le S$ for each agent $a \in Ag$. -/
  beliefComplex : Ag → LowerSet (Set N)
  /-- Each agent's belief complex $S_a$ is nonempty ($S_a \neq \bot$). -/
  belief_ne_bot : ∀ a : Ag, beliefComplex a ≠ ⊥
  /-- Each agent's belief complex $S_a$ is contained in $S$ ($S_a \le S$). -/
  belief_le : ∀ a : Ag, beliefComplex a ≤ complex
  /-- Each agent's belief complex $S_a$ satisfies the Uniquely Colored Facets condition. -/
  isUCF_belief : ∀ a : Ag, IsUCF color (beliefComplex a)
  /-- The facets of each belief complex $S_a$ are facets of $S$:
  $\mathcal{F}(S_a) \subseteq \mathcal{F}(S)$. -/
  facets_belief_subset : ∀ a : Ag, (beliefComplex a).facets ⊆ complex.facets

namespace SimplicialBeliefModel

variable {Ag P N : Type*}

/-- The set of belief facets $\mathcal{F}(S_a)$ for agent $a$ in a simplicial belief model. -/
def beliefFacets (M : SimplicialBeliefModel Ag P N) (a : Ag) : Set (Set N) :=
  (M.beliefComplex a).facets

/-- Definitional expansion of `SimplicialBeliefModel.beliefFacets`. -/
theorem beliefFacets_def (M : SimplicialBeliefModel Ag P N) (a : Ag) :
    M.beliefFacets a = (M.beliefComplex a).facets := rfl

/-- Membership in `M.beliefFacets a`. -/
@[simp, grind =]
theorem mem_beliefFacets_iff (M : SimplicialBeliefModel Ag P N) (a : Ag) {X : Set N} :
    X ∈ M.beliefFacets a ↔ (M.beliefComplex a).IsFacet X := LowerSet.mem_facets_iff

end SimplicialBeliefModel

/-! ### Section 5: Relational Frames, Knowledge-Belief Models, and Morphisms -/

/-- A relational frame $(W, (R_a)_{a \in Ag})$ consists of a nonempty world type $W$ and a
binary accessibility relation $R_a : \mathrm{SetRel}\, W\, W$ for each agent $a \in Ag$. -/
structure RelationalFrame (Ag W : Type*) where
  /-- The type of possible worlds $W$ is nonempty. -/
  nonempty_world : Nonempty W
  /-- The accessibility relation $R_a : \mathrm{SetRel}\, W\, W$ for each agent $a \in Ag$. -/
  rel : Ag → SetRel W W

namespace RelationalFrame

variable {Ag W : Type*}

/-- The set $R_a(w) = \{w' \in W \mid w \sim[R_a] w'\}$ of worlds accessible from $w$ for agent
$a$. -/
def succ (F : RelationalFrame Ag W) (a : Ag) (w : W) : Set W := (F.rel a).succ w

/-- Definitional expansion of `RelationalFrame.succ`. -/
theorem succ_def (F : RelationalFrame Ag W) (a : Ag) (w : W) :
    F.succ a w = (F.rel a).succ w := rfl

/-- Membership in $R_a(w)$ unfolds to $(w, w') \in R_a$. -/
@[simp, grind =]
theorem mem_succ_iff (F : RelationalFrame Ag W) {a : Ag} {w w' : W} :
    w' ∈ F.succ a w ↔ w ~[F.rel a] w' := Iff.rfl

/-- A relational frame is introspective if every $R_a$ is reflexive, symmetric, and transitive
(an equivalence relation). -/
def IsIntrospective (F : RelationalFrame Ag W) : Prop :=
  ∀ a : Ag, (F.rel a).IsRefl ∧ (F.rel a).IsSymm ∧ (F.rel a).IsTrans

/-- Definitional expansion of `RelationalFrame.IsIntrospective`. -/
theorem isIntrospective_def (F : RelationalFrame Ag W) :
    F.IsIntrospective = (∀ a : Ag, (F.rel a).IsRefl ∧ (F.rel a).IsSymm ∧ (F.rel a).IsTrans) :=
  rfl

/-- Characterization of `RelationalFrame.IsIntrospective`. -/
@[simp, grind =]
theorem isIntrospective_iff (F : RelationalFrame Ag W) :
    F.IsIntrospective ↔ ∀ a : Ag, (F.rel a).IsRefl ∧ (F.rel a).IsSymm ∧ (F.rel a).IsTrans :=
  Iff.rfl

end RelationalFrame

/-- A relational model $\mathcal{N} = (W, (R_a)_{a \in Ag}, v)$ for multi-agent knowledge extends
a relational frame with a valuation $v : \mathfrak{P} \to 2^W$. -/
structure RelationalModel (Ag P W : Type*) extends RelationalFrame Ag W where
  /-- Valuation function $v : \mathfrak{P} \to 2^W$ assigning a set of worlds to each atom. -/
  val : P → Set W

/-- A map $\pi : W_1 \to W_2$ is a bounded morphism between relational models $\mathcal{N}_1$ and
$\mathcal{N}_2$ if it preserves atomic valuations and is a `SetRel.IsFrameBoundedMorphism` for each
agent's relation $R_a$. -/
structure RelationalModel.IsBoundedMorphism {Ag P W₁ W₂ : Type*}
    (N₁ : RelationalModel Ag P W₁) (N₂ : RelationalModel Ag P W₂) (π : W₁ → W₂) : Prop where
  /-- Atomic valuation preservation: $w \in v_1(p) \iff \pi(w) \in v_2(p)$. -/
  map_val : ∀ (p : P) (w : W₁), w ∈ N₁.val p ↔ π w ∈ N₂.val p
  /-- Frame bounded-morphism condition for every agent's relation $R_a$. -/
  frame_rel : ∀ a : Ag, (N₁.rel a).IsFrameBoundedMorphism (N₂.rel a) π

/-- A relational frame for introspective knowledge and belief $(W, (R_a)_{a \in Ag},
(Q_a)_{a \in Ag})$ consists of an introspective relational frame together with serial belief
relations $Q_a \subseteq R_a$ constant on $R_a$-equivalence classes. -/
structure RelationalBeliefFrame (Ag W : Type*) extends RelationalFrame Ag W where
  /-- Each epistemic relation $R_a$ is an equivalence relation. -/
  isIntrospective : toRelationalFrame.IsIntrospective
  /-- The doxastic accessibility relation $Q_a : \mathrm{SetRel}\, W\, W$ for each agent $a$. -/
  bel : Ag → SetRel W W
  /-- Inclusion of belief accessibility in knowledge accessibility ($Q_a \subseteq R_a$). -/
  bel_sub_rel : ∀ a : Ag, bel a ⊆ rel a
  /-- Seriality of each belief relation $Q_a$. -/
  bel_serial : ∀ a : Ag, (bel a).IsSerial
  /-- Constancy of $Q_a$ on $R_a$-equivalence classes ($w R_a w' \implies Q_a(w) = Q_a(w')$). -/
  bel_const : ∀ (a : Ag) ⦃w w' : W⦄, w ~[rel a] w' → (bel a).succ w = (bel a).succ w'

/-- A relational model for introspective knowledge and belief
$\mathcal{N} = (W, (R_a)_{a \in Ag}, (Q_a)_{a \in Ag}, v)$ extends a `RelationalBeliefFrame` with a
valuation $v : \mathfrak{P} \to 2^W$. -/
structure RelationalBeliefModel (Ag P W : Type*) extends RelationalBeliefFrame Ag W where
  /-- Valuation function $v : \mathfrak{P} \to 2^W$ assigning a set of worlds to each atom. -/
  val : P → Set W

/-- A map $\pi : W_1 \to W_2$ is a bounded morphism between relational belief models
$\mathcal{N}_1$ and $\mathcal{N}_2$ if it preserves valuations and satisfies
`SetRel.IsFrameBoundedMorphism` for both $R_a$ and $Q_a$. -/
structure RelationalBeliefModel.IsBoundedMorphism {Ag P W₁ W₂ : Type*}
    (N₁ : RelationalBeliefModel Ag P W₁) (N₂ : RelationalBeliefModel Ag P W₂)
    (π : W₁ → W₂) : Prop where
  /-- Atomic valuation preservation: $w \in v_1(p) \iff \pi(w) \in v_2(p)$. -/
  map_val : ∀ (p : P) (w : W₁), w ∈ N₁.val p ↔ π w ∈ N₂.val p
  /-- Frame bounded-morphism condition for every agent's knowledge relation $R_a$. -/
  frame_rel : ∀ a : Ag, (N₁.rel a).IsFrameBoundedMorphism (N₂.rel a) π
  /-- Frame bounded-morphism condition for every agent's belief relation $Q_a$. -/
  frame_bel : ∀ a : Ag, (N₁.bel a).IsFrameBoundedMorphism (N₂.bel a) π

/-! ### Section 6: The Axiom System $\mathsf{FULL}$ -/

/-- The Hilbert axiom system $\mathsf{FULL}$ over the combined knowledge-and-belief language
$\mathcal{L}_{KB}(Ag)$, extending classical propositional logic with the $\mathsf{S5}$ axioms for
each knowledge modality $K_a$, the $\mathsf{KD45}$ axioms for each belief modality $B_a$, the
three bridge axioms ($K_a \varphi \to B_a \varphi$, $B_a \varphi \to K_a B_a \varphi$, and
$\neg B_a \varphi \to K_a \neg B_a \varphi$), modus ponens, and necessitation for both $K_a$ and
$B_a$. -/
inductive FullTheorem {Ag P : Type*} : Formula Ag P → Prop
  /-- Propositional axiom schema $K$: $\varphi \to (\psi \to \varphi)$. -/
  | propK (φ ψ : Formula Ag P) : FullTheorem (.imp φ (.imp ψ φ))
  /-- Propositional axiom schema $S$:
  $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
  | propS (φ ψ χ : Formula Ag P) :
      FullTheorem (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Classical contraposition axiom schema:
  $(\neg \varphi \to \neg \psi) \to (\psi \to \varphi)$. -/
  | propContra (φ ψ : Formula Ag P) :
      FullTheorem (.imp (.imp φ.neg ψ.neg) (.imp ψ φ))
  /-- Epistemic distribution axiom schema $K$:
  $K_a(\varphi \to \psi) \to (K_a \varphi \to K_a \psi)$. -/
  | knowK (a : Ag) (φ ψ : Formula Ag P) :
      FullTheorem (.imp (.know a (.imp φ ψ)) (.imp (.know a φ) (.know a ψ)))
  /-- Epistemic factivity (truth) axiom schema $T$: $K_a \varphi \to \varphi$. -/
  | knowT (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.know a φ) φ)
  /-- Epistemic positive introspection axiom schema $4$:
  $K_a \varphi \to K_a K_a \varphi$. -/
  | know4 (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.know a φ) (.know a (.know a φ)))
  /-- Epistemic negative introspection axiom schema $5$:
  $\neg K_a \varphi \to K_a \neg K_a \varphi$. -/
  | know5 (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.neg (.know a φ)) (.know a (.neg (.know a φ))))
  /-- Doxastic distribution axiom schema $K$:
  $B_a(\varphi \to \psi) \to (B_a \varphi \to B_a \psi)$. -/
  | believeK (a : Ag) (φ ψ : Formula Ag P) :
      FullTheorem (.imp (.believe a (.imp φ ψ)) (.imp (.believe a φ) (.believe a ψ)))
  /-- Doxastic consistency axiom schema $D$:
  $B_a \varphi \to \neg B_a \neg \varphi$. -/
  | believeD (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.believe a φ) (.neg (.believe a φ.neg)))
  /-- Doxastic positive introspection axiom schema $4$:
  $B_a \varphi \to B_a B_a \varphi$. -/
  | believe4 (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.believe a φ) (.believe a (.believe a φ)))
  /-- Doxastic negative introspection axiom schema $5$:
  $\neg B_a \varphi \to B_a \neg B_a \varphi$. -/
  | believe5 (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.neg (.believe a φ)) (.believe a (.neg (.believe a φ))))
  /-- Bridge axiom schema: knowledge implies belief ($K_a \varphi \to B_a \varphi$). -/
  | knowImpBelieve (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.know a φ) (.believe a φ))
  /-- Bridge axiom schema: strong positive introspection
  ($B_a \varphi \to K_a B_a \varphi$). -/
  | strongPosIntro (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.believe a φ) (.know a (.believe a φ)))
  /-- Bridge axiom schema: strong negative introspection
  ($\neg B_a \varphi \to K_a \neg B_a \varphi$). -/
  | strongNegIntro (a : Ag) (φ : Formula Ag P) :
      FullTheorem (.imp (.neg (.believe a φ)) (.know a (.neg (.believe a φ))))
  /-- Modus ponens inference rule. -/
  | mp {φ ψ : Formula Ag P} :
      FullTheorem (.imp φ ψ) → FullTheorem φ → FullTheorem ψ
  /-- Epistemic necessitation inference rule. -/
  | necKnow (a : Ag) {φ : Formula Ag P} :
      FullTheorem φ → FullTheorem (.know a φ)
  /-- Doxastic necessitation inference rule. -/
  | necBelieve (a : Ag) {φ : Formula Ag P} :
      FullTheorem φ → FullTheorem (.believe a φ)

/-- Finitary derivability $\Gamma \vdash_{\mathsf{FULL}} \varphi$ of a formula $\varphi$ from a set
of premises $\Gamma \subseteq \mathcal{L}_{KB}(Ag)$ using theorems of $\mathsf{FULL}$ and modus
ponens. -/
inductive FullDerivable {Ag P : Type*} (Γ : Set (Formula Ag P)) : Formula Ag P → Prop
  /-- Any theorem of $\mathsf{FULL}$ is derivable from $\Gamma$. -/
  | thm {φ : Formula Ag P} : FullTheorem φ → FullDerivable Γ φ
  /-- Any formula belonging to $\Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : Formula Ag P} : φ ∈ Γ → FullDerivable Γ φ
  /-- Modus ponens under premises $\Gamma$. -/
  | mp {φ ψ : Formula Ag P} :
      FullDerivable Γ (.imp φ ψ) → FullDerivable Γ φ → FullDerivable Γ ψ

/-! ### Section 7: Simplicial-Set and Related-Work Model Structures (Section 6) -/

/-- A simplicial-set (multi-facet) belief model (Section 6, Figure 4), in which facets are indexed
with multiplicity by `F` while each indexed facet satisfies UCF with respect to `color : N → Ag`. -/
structure SimplicialSetBeliefModel (Ag P N F : Type*) where
  /-- The coloring function $V : N \to Ag$ assigning an agent to each vertex. -/
  color : N → Ag
  /-- The underlying set of vertices of each indexed facet $x \in F$. -/
  facetVertices : F → Set N
  /-- Uniquely Colored Facets (UCF) condition for each indexed facet $x \in F$. -/
  isUCF_facet : ∀ x : F, ∀ a : Ag, ∃! n : N, n ∈ facetVertices x ∧ color n = a
  /-- The subset of facet indices belonging to agent $a$'s belief sub-simplicial set $S_a$. -/
  beliefFacets : Ag → Set F
  /-- Valuation assigning to each propositional atom $p \in P$ a set of facet indices. -/
  val : P → Set F

/-- A simplicial model from van Ditmarsch, Goubault, Ledent, and Rajsbaum (*"Knowledge and
Simplicial Complexes"*) augments a standard UCF simplicial model $(N, V, S, L)$ with an idempotent
perspective-shift function $f_a : V^{-1}(a) \to V^{-1}(a)$ for each agent $a \in Ag$. -/
structure KaSCBeliefModel (Ag P N : Type*) extends SimplicialModel Ag P N where
  /-- The per-agent perspective-shift function $f_a : N \to N$. -/
  shift : Ag → N → N
  /-- Each shift $f_a$ preserves color $a$: if $V(n) = a$, then $V(f_a(n)) = a$. -/
  color_shift : ∀ a : Ag, ∀ n : N, color n = a → color (shift a n) = a
  /-- Each shift $f_a$ is idempotent on $a$-colored vertices. -/
  idempotent_shift : ∀ a : Ag, ∀ n : N, color n = a → shift a (shift a n) = shift a n

/-- A simplicial model from Cachin, Lehnherr, and Studer (*"Simplicial Belief"*) consists of a node
coloring $V : N \to Ag$, a downward-closed simplicial complex $S : \mathrm{LowerSet}\,
(\mathrm{Set}\, N)$ (not required to satisfy UCF), and a propositional valuation $L$. -/
structure SimpBelModel (Ag P N : Type*) where
  /-- The coloring function $V : N \to Ag$ assigning an agent to each node. -/
  color : N → Ag
  /-- The downward-closed simplicial complex $S \subseteq 2^N$ (without UCF). -/
  complex : LowerSet (Set N)
  /-- Propositional valuation assigning a set of facets/faces to each atom $p \in P$. -/
  val : P → Set (Set N)

end Papers.arxiv_2512_14647
