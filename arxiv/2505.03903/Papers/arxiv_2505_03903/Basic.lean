module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Basic Definitions for Red/Blue Edge-Colored Graphs

This module provides the foundational definitions and elementary lemmas for red/blue
edge-colored simple graphs, color-preserving homomorphisms, homomorphism counts and densities,
degree and two-step walk counts, alternating paths, graph coverings, and the weighted AM-GM
product bound used throughout the formalization.

## Main declarations

- `EdgeColor`, `EdgeColoredGraph`: two-color edge-labeled simple graphs with `redGraph` and
  `blueGraph` projections and partition properties.
- `ColoredHom`: color-preserving graph homomorphisms with `FunLike`, `id`, `comp`, `Finite`,
  `Fintype`, and equivalence to red/blue-preserving vertex maps.
- `homCount`, `homDensity`, `EdgeColoredGraph.redEdgeCount`, `EdgeColoredGraph.blueEdgeCount`,
  `EdgeColoredGraph.edgeCount`, `EdgeColoredGraph.redDeg`, `EdgeColoredGraph.blueDeg`,
  `EdgeColoredGraph.walkRBCount`, `EdgeColoredGraph.walkBBCount`, `edgeGraph`: counting and
  density primitives.
- `altPath`: the alternating path of length `m` on `Fin (m + 1)` with exact edge counts and
  color-degree uniqueness.
- `coversVertexTimes`, `coversEdgeTimes`: uniform covering predicates and induced vertex/edge
  counting identities.
- `pow_mul_pow_le_of_add_le`, `pow_mul_pow_le_of_add_le'`: elementary AM-GM product bounds.

## Source correspondence

Corresponds to the basic graph-theoretic definitions in Section 1, the covering definitions in
Section 3, the degree and two-step walk counting bounds in Section 4, and the product inequality in
Footnote 1 of Hao Chen, Felix Christian Clemen, and Jonathan A. Noel, "Maximizing Alternating
Paths via Entropy" (`arXiv:2505.03903v1`, `arXiv:2505.03903`). All results in this module are
proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_03903

/-! ### Edge colors and red/blue edge-colored graphs -/

/-- The two edge colors, red and blue, used for edge-colored graphs. -/
inductive EdgeColor : Type
  | red
  | blue
  deriving DecidableEq, Repr

instance : Fintype EdgeColor where
  elems := {EdgeColor.red, EdgeColor.blue}
  complete c := by cases c <;> simp

/-- An edge-colored simple graph on vertex type `V` with edges colored red or blue. -/
@[ext]
structure EdgeColoredGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The assignment of `EdgeColor.red` or `EdgeColor.blue` to each edge of `graph`. -/
  coloring : SimpleGraph.EdgeLabeling graph EdgeColor

namespace EdgeColoredGraph

variable {V W : Type*}

/-- The simple graph formed by the red edges of `G`. -/
def redGraph (G : EdgeColoredGraph V) : SimpleGraph V :=
  G.coloring.labelGraph EdgeColor.red

/-- The simple graph formed by the blue edges of `G`. -/
def blueGraph (G : EdgeColoredGraph V) : SimpleGraph V :=
  G.coloring.labelGraph EdgeColor.blue

/-- Definitional unfolding lemma for `redGraph`. -/
theorem redGraph_def (G : EdgeColoredGraph V) :
    G.redGraph = G.coloring.labelGraph EdgeColor.red :=
  rfl

/-- Definitional unfolding lemma for `blueGraph`. -/
theorem blueGraph_def (G : EdgeColoredGraph V) :
    G.blueGraph = G.coloring.labelGraph EdgeColor.blue :=
  rfl

/-- Two vertices are adjacent in `G.redGraph` iff they are adjacent in `G` via a red edge. -/
@[simp]
theorem redGraph_adj (G : EdgeColoredGraph V) (u v : V) :
    G.redGraph.Adj u v ↔ ∃ h : G.graph.Adj u v, G.coloring.get u v h = EdgeColor.red :=
  SimpleGraph.EdgeLabeling.labelGraph_adj u v

/-- Two vertices are adjacent in `G.blueGraph` iff they are adjacent in `G` via a blue edge. -/
@[simp]
theorem blueGraph_adj (G : EdgeColoredGraph V) (u v : V) :
    G.blueGraph.Adj u v ↔ ∃ h : G.graph.Adj u v, G.coloring.get u v h = EdgeColor.blue :=
  SimpleGraph.EdgeLabeling.labelGraph_adj u v

/-- Every red edge is an edge of the underlying graph. -/
theorem redGraph_le (G : EdgeColoredGraph V) : G.redGraph ≤ G.graph :=
  G.coloring.labelGraph_le

/-- Every blue edge is an edge of the underlying graph. -/
theorem blueGraph_le (G : EdgeColoredGraph V) : G.blueGraph ≤ G.graph :=
  G.coloring.labelGraph_le

/-- The red edge set is a subset of the underlying edge set. -/
theorem redGraph_edgeSet_subset (G : EdgeColoredGraph V) :
    G.redGraph.edgeSet ⊆ G.graph.edgeSet :=
  SimpleGraph.edgeSet_mono G.redGraph_le

/-- The blue edge set is a subset of the underlying edge set. -/
theorem blueGraph_edgeSet_subset (G : EdgeColoredGraph V) :
    G.blueGraph.edgeSet ⊆ G.graph.edgeSet :=
  SimpleGraph.edgeSet_mono G.blueGraph_le

/-- The red subgraph and blue subgraph of `G` have no edges in common. -/
theorem disjoint_redGraph_blueGraph (G : EdgeColoredGraph V) :
    Disjoint G.redGraph G.blueGraph :=
  G.coloring.pairwise_disjoint_labelGraph (by decide)

/-- The underlying graph of `G` is the supremum of its red and blue subgraphs. -/
theorem redGraph_sup_blueGraph (G : EdgeColoredGraph V) :
    G.redGraph ⊔ G.blueGraph = G.graph := by
  ext u v
  simp only [SimpleGraph.sup_adj, redGraph_adj, blueGraph_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    cases hc : G.coloring.get u v h
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨h, hc⟩

/-- Equivalence between `G.graph.edgeSet` and the disjoint union of red and blue edge sets. -/
def edgeSetEquivSum (G : EdgeColoredGraph V) :
    G.graph.edgeSet ≃ G.redGraph.edgeSet ⊕ G.blueGraph.edgeSet where
  toFun e :=
    if h : G.coloring e = EdgeColor.red then
      Sum.inl ⟨e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        exact (G.redGraph_adj u v).mpr ⟨he, h⟩⟩
    else
      Sum.inr ⟨e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        cases hc : G.coloring ⟨s(u, v), he⟩
        · exact False.elim (h hc)
        · exact (G.blueGraph_adj u v).mpr ⟨he, hc⟩⟩
  invFun
    | Sum.inl e => ⟨e.1, G.redGraph_edgeSet_subset e.2⟩
    | Sum.inr e => ⟨e.1, G.blueGraph_edgeSet_subset e.2⟩
  left_inv e := by
    dsimp only
    split_ifs <;> rfl
  right_inv e := by
    rcases e with ⟨e, he⟩ | ⟨e, he⟩
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨_, hcol⟩ := (G.redGraph_adj u v).mp he
      have hc : G.coloring ⟨s(u, v), G.redGraph_edgeSet_subset he⟩ = EdgeColor.red := hcol
      dsimp only
      split_ifs with h
      · rfl
      · exact False.elim (h hc)
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨_, hcol⟩ := (G.blueGraph_adj u v).mp he
      have hc : G.coloring ⟨s(u, v), G.blueGraph_edgeSet_subset he⟩ = EdgeColor.blue := hcol
      dsimp only
      split_ifs with h
      · exact False.elim (by cases hc.symm.trans h)
      · rfl

/-- The number of red edges of `G`. -/
noncomputable def redEdgeCount (G : EdgeColoredGraph V) : ℕ :=
  Nat.card G.redGraph.edgeSet

/-- Definitional unfolding lemma for `redEdgeCount`. -/
theorem redEdgeCount_def (G : EdgeColoredGraph V) :
    G.redEdgeCount = Nat.card G.redGraph.edgeSet :=
  rfl

/-- The number of blue edges of `G`. -/
noncomputable def blueEdgeCount (G : EdgeColoredGraph V) : ℕ :=
  Nat.card G.blueGraph.edgeSet

/-- Definitional unfolding lemma for `blueEdgeCount`. -/
theorem blueEdgeCount_def (G : EdgeColoredGraph V) :
    G.blueEdgeCount = Nat.card G.blueGraph.edgeSet :=
  rfl

/-- The total number of edges of `G`. -/
noncomputable def edgeCount (G : EdgeColoredGraph V) : ℕ :=
  Nat.card G.graph.edgeSet

/-- Definitional unfolding lemma for `edgeCount`. -/
theorem edgeCount_def (G : EdgeColoredGraph V) :
    G.edgeCount = Nat.card G.graph.edgeSet :=
  rfl

/-- The total edge count equals the sum of red and blue edge counts for finite graphs. -/
theorem edgeCount_eq_red_add_blue [Finite V] (G : EdgeColoredGraph V) :
    G.edgeCount = G.redEdgeCount + G.blueEdgeCount := by
  rw [edgeCount_def, redEdgeCount_def, blueEdgeCount_def,
    Nat.card_congr G.edgeSetEquivSum, Nat.card_sum]

/-- The red degree of a vertex `v` in `G`. -/
noncomputable def redDeg (G : EdgeColoredGraph V) (v : V) : ℕ :=
  Nat.card (G.redGraph.neighborSet v)

/-- Definitional unfolding lemma for `redDeg`. -/
theorem redDeg_def (G : EdgeColoredGraph V) (v : V) :
    G.redDeg v = Nat.card (G.redGraph.neighborSet v) :=
  rfl

/-- The blue degree of a vertex `v` in `G`. -/
noncomputable def blueDeg (G : EdgeColoredGraph V) (v : V) : ℕ :=
  Nat.card (G.blueGraph.neighborSet v)

/-- Definitional unfolding lemma for `blueDeg`. -/
theorem blueDeg_def (G : EdgeColoredGraph V) (v : V) :
    G.blueDeg v = Nat.card (G.blueGraph.neighborSet v) :=
  rfl

/-- The sum of red and blue degrees of a vertex `v` is at most `|V| - 1`. -/
theorem redDeg_add_blueDeg_le [Fintype V] (G : EdgeColoredGraph V) (v : V) :
    G.redDeg v + G.blueDeg v ≤ Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint (G.redGraph.neighborFinset v) (G.blueGraph.neighborFinset v) :=
    SimpleGraph.disjoint_neighborFinset_of_disjoint _ _ v G.disjoint_redGraph_blueGraph
  have hsub :
      G.redGraph.neighborFinset v ∪ G.blueGraph.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ w⟩
    rcases hw with hw | hw
    · exact hw.ne'
    · exact hw.ne'
  have hcard :
      (G.redGraph.neighborFinset v).card + (G.blueGraph.neighborFinset v).card ≤
        Fintype.card V - 1 := by
    calc (G.redGraph.neighborFinset v).card + (G.blueGraph.neighborFinset v).card
        = (G.redGraph.neighborFinset v ∪ G.blueGraph.neighborFinset v).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simpa [redDeg_def, blueDeg_def, SimpleGraph.neighborFinset, Nat.card_eq_card_toFinset] using hcard

/-- Twice the total number of edges in `G` is at most `|W| * (|W| - 1)`. -/
theorem two_mul_edgeCount_le [Fintype W] (G : EdgeColoredGraph W) :
    2 * G.edgeCount ≤ Fintype.card W * (Fintype.card W - 1) := by
  classical
  rw [edgeCount_def, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc ∑ v : W, G.graph.degree v
      ≤ ∑ _v : W, (Fintype.card W - 1) :=
        Finset.sum_le_sum fun v _ => Nat.le_sub_one_of_lt (G.graph.degree_lt_card_verts v)
    _ = Fintype.card W * (Fintype.card W - 1) := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Twice the red edge count plus twice the blue edge count is at most `|W| * (|W| - 1)`. -/
theorem two_mul_redEdgeCount_add_two_mul_blueEdgeCount_le [Fintype W] (G : EdgeColoredGraph W) :
    2 * G.redEdgeCount + 2 * G.blueEdgeCount ≤ Fintype.card W * (Fintype.card W - 1) := by
  rw [← Nat.mul_add, ← G.edgeCount_eq_red_add_blue]
  exact G.two_mul_edgeCount_le

/-- The number of 2-edge walks from `v` whose first edge is red and second edge is blue. -/
noncomputable def walkRBCount (G : EdgeColoredGraph V) (v : V) : ℕ :=
  Nat.card {p : V × V // G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2}

/-- Definitional unfolding lemma for `walkRBCount`. -/
theorem walkRBCount_def (G : EdgeColoredGraph V) (v : V) :
    G.walkRBCount v = Nat.card {p : V × V // G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2} :=
  rfl

/-- The number of 2-edge walks from `v` whose two edges are both blue. -/
noncomputable def walkBBCount (G : EdgeColoredGraph V) (v : V) : ℕ :=
  Nat.card {p : V × V // G.blueGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2}

/-- Definitional unfolding lemma for `walkBBCount`. -/
theorem walkBBCount_def (G : EdgeColoredGraph V) (v : V) :
    G.walkBBCount v = Nat.card {p : V × V // G.blueGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2} :=
  rfl

/-- For any vertex `v` of a finite colored graph `G`,
`walkRBCount G v + walkBBCount G v ≤ 2 * G.blueEdgeCount`. -/
theorem walkRBCount_add_walkBBCount_le [Finite V] (G : EdgeColoredGraph V) (v : V) :
    G.walkRBCount v + G.walkBBCount v ≤ 2 * G.blueEdgeCount := by
  classical
  have := Fintype.ofFinite V
  let f : {p : V × V // G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2} ⊕
      {p : V × V // G.blueGraph.Adj v p.1 ∧ G.blueGraph.Adj p.1 p.2} → G.blueGraph.Dart :=
    fun
      | Sum.inl p => ⟨p.1, p.2.2⟩
      | Sum.inr p => ⟨p.1, p.2.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases b with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      subst hpq; rfl
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      have hdisj : ¬ (G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj v p.1) := by
        intro hboth
        exact SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph v p.1 hboth.1 hboth.2
      exact False.elim (hdisj ⟨hp.1, hpq ▸ hq.1⟩)
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      have hdisj : ¬ (G.redGraph.Adj v p.1 ∧ G.blueGraph.Adj v p.1) := by
        intro hboth
        exact SimpleGraph.disjoint_left.mp G.disjoint_redGraph_blueGraph v p.1 hboth.1 hboth.2
      exact False.elim (hdisj ⟨hpq ▸ hq.1, hp.1⟩)
    · have hpq : p = q := congrArg SimpleGraph.Dart.toProd hab
      subst hpq; rfl
  have hle : G.walkRBCount v + G.walkBBCount v ≤ Nat.card G.blueGraph.Dart := by
    rw [walkRBCount_def, walkBBCount_def, ← Nat.card_sum]
    exact Nat.card_le_card_of_injective f hf
  have hdart : Nat.card G.blueGraph.Dart = 2 * G.blueEdgeCount := by
    rw [blueEdgeCount_def, Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_twice_card_edges,
      ← SimpleGraph.card_edgeSet, Fintype.card_eq_nat_card]
  exact hdart ▸ hle

end EdgeColoredGraph

/-! ### Color-preserving homomorphisms -/

/-- A color-preserving homomorphism between two red/blue edge-colored graphs. -/
structure ColoredHom {V W : Type*} (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) where
  /-- The underlying simple graph homomorphism. -/
  toHom : H.graph →g G.graph
  /-- Edge colors are preserved along adjacent vertices. -/
  map_color' : ∀ {u v : V} (h : H.graph.Adj u v),
    G.coloring.get (toHom u) (toHom v) (toHom.map_rel' h) = H.coloring.get u v h

namespace ColoredHom

variable {U V W : Type*} {H : EdgeColoredGraph V} {G : EdgeColoredGraph W} {K : EdgeColoredGraph U}

instance : FunLike (ColoredHom H G) V W where
  coe f := f.toHom
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

/-- Two color-preserving homomorphisms are equal iff they agree on all vertices. -/
@[ext]
theorem ext {f g : ColoredHom H G} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toHom` to a vertex function agrees with coercing `f`. -/
@[simp]
theorem toFun_eq_coe (f : ColoredHom H G) : (f.toHom : V → W) = f :=
  rfl

/-- Applying `f.toHom` equals applying `f`. -/
@[simp]
theorem toHom_apply (f : ColoredHom H G) (v : V) : f.toHom v = f v :=
  rfl

/-- Coercing a `ColoredHom.mk` to a vertex function agrees with its underlying graph hom. -/
@[simp]
theorem coe_mk (φ : H.graph →g G.graph)
    (h : ∀ {u v : V} (hadj : H.graph.Adj u v),
      G.coloring.get (φ u) (φ v) (φ.map_rel' hadj) = H.coloring.get u v hadj) :
    ((⟨φ, h⟩ : ColoredHom H G) : V → W) = φ :=
  rfl

/-- A color-preserving homomorphism maps adjacent vertices to adjacent vertices. -/
theorem map_adj (f : ColoredHom H G) {u v : V} (h : H.graph.Adj u v) :
    G.graph.Adj (f u) (f v) :=
  f.toHom.map_rel' h

/-- A color-preserving homomorphism preserves the color of every edge. -/
theorem map_color (f : ColoredHom H G) {u v : V} (h : H.graph.Adj u v) :
    G.coloring.get (f u) (f v) (f.map_adj h) = H.coloring.get u v h :=
  f.map_color' h

/-- A color-preserving homomorphism preserves red adjacency. -/
theorem map_red_adj (f : ColoredHom H G) {u v : V} (h : H.redGraph.Adj u v) :
    G.redGraph.Adj (f u) (f v) := by
  obtain ⟨hadj, hcol⟩ := (H.redGraph_adj u v).mp h
  exact (G.redGraph_adj (f u) (f v)).mpr ⟨f.map_adj hadj, by rw [f.map_color hadj, hcol]⟩

/-- A color-preserving homomorphism preserves blue adjacency. -/
theorem map_blue_adj (f : ColoredHom H G) {u v : V} (h : H.blueGraph.Adj u v) :
    G.blueGraph.Adj (f u) (f v) := by
  obtain ⟨hadj, hcol⟩ := (H.blueGraph_adj u v).mp h
  exact (G.blueGraph_adj (f u) (f v)).mpr ⟨f.map_adj hadj, by rw [f.map_color hadj, hcol]⟩

/-- The identity color-preserving homomorphism on an edge-colored graph. -/
def id (H : EdgeColoredGraph V) : ColoredHom H H where
  toHom := SimpleGraph.Hom.id
  map_color' _ := rfl

/-- Evaluating the identity `ColoredHom` returns the input vertex. -/
@[simp]
theorem id_apply (H : EdgeColoredGraph V) (v : V) : ColoredHom.id H v = v :=
  rfl

/-- Composition of two color-preserving homomorphisms. -/
def comp (g : ColoredHom G K) (f : ColoredHom H G) : ColoredHom H K where
  toHom := g.toHom.comp f.toHom
  map_color' h := by
    change K.coloring.get (g (f _)) (g (f _)) _ = H.coloring.get _ _ h
    rw [g.map_color (f.map_adj h), f.map_color h]

/-- Evaluating a composition of `ColoredHom`s applies them sequentially. -/
@[simp]
theorem comp_apply (g : ColoredHom G K) (f : ColoredHom H G) (v : V) :
    (g.comp f) v = g (f v) :=
  rfl

/-- Composing with the identity on the right gives the original homomorphism. -/
@[simp]
theorem comp_id (f : ColoredHom H G) : f.comp (ColoredHom.id H) = f := by
  ext v; rfl

/-- Composing with the identity on the left gives the original homomorphism. -/
@[simp]
theorem id_comp (f : ColoredHom H G) : (ColoredHom.id G).comp f = f := by
  ext v; rfl

/-- Composition of `ColoredHom`s is associative. -/
theorem comp_assoc {T : Type*} {L : EdgeColoredGraph T}
    (h : ColoredHom K L) (g : ColoredHom G K) (f : ColoredHom H G) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext v; rfl

instance instFinite [Finite V] [Finite W] : Finite (ColoredHom H G) :=
  FunLike.finite _

noncomputable instance instFintype [Fintype V] [Fintype W] : Fintype (ColoredHom H G) := by
  classical
  exact FunLike.fintype _

/-- Equivalence between `ColoredHom H G` and vertex maps preserving red and blue adjacency. -/
def equivSubtype (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) :
    ColoredHom H G ≃
      {f : V → W // ∀ u v, (H.redGraph.Adj u v → G.redGraph.Adj (f u) (f v)) ∧
        (H.blueGraph.Adj u v → G.blueGraph.Adj (f u) (f v))} where
  toFun φ := ⟨φ, fun _ _ => ⟨φ.map_red_adj, φ.map_blue_adj⟩⟩
  invFun f :=
    { toHom :=
        { toFun := f.1
          map_rel' := fun {u v} hadj => by
            cases hc : H.coloring.get u v hadj
            · exact G.redGraph_le ((f.2 u v).1 ((H.redGraph_adj u v).mpr ⟨hadj, hc⟩))
            · exact G.blueGraph_le ((f.2 u v).2 ((H.blueGraph_adj u v).mpr ⟨hadj, hc⟩)) }
      map_color' := fun {u v} hadj => by
        cases hc : H.coloring.get u v hadj
        · obtain ⟨_, hcol⟩ :=
            (G.redGraph_adj (f.1 u) (f.1 v)).mp ((f.2 u v).1 ((H.redGraph_adj u v).mpr ⟨hadj, hc⟩))
          exact hcol
        · obtain ⟨_, hcol⟩ :=
            (G.blueGraph_adj (f.1 u) (f.1 v)).mp
              ((f.2 u v).2 ((H.blueGraph_adj u v).mpr ⟨hadj, hc⟩))
          exact hcol }
  left_inv φ := by
    ext v; rfl
  right_inv f := by
    ext v; rfl

/-- The underlying function of `equivSubtype H G φ` agrees with `φ`. -/
@[simp]
theorem equivSubtype_coe (φ : ColoredHom H G) :
    ((equivSubtype H G φ).1 : V → W) = φ :=
  rfl

/-- Applying `(equivSubtype H G).symm` preserves the underlying vertex map. -/
@[simp]
theorem equivSubtype_symm_apply
    (f : {f : V → W // ∀ u v, (H.redGraph.Adj u v → G.redGraph.Adj (f u) (f v)) ∧
      (H.blueGraph.Adj u v → G.blueGraph.Adj (f u) (f v))}) :
    ((equivSubtype H G).symm f : V → W) = f.1 :=
  rfl

end ColoredHom

/-! ### Homomorphism counts, density, and isolated edge graphs -/

section HomCount

variable {V W : Type*}

/-- The number of color-preserving homomorphisms from `H` to `G`. -/
noncomputable def homCount (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) : ℕ :=
  Nat.card (ColoredHom H G)

/-- Definitional unfolding lemma for `homCount`. -/
theorem homCount_def (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) :
    homCount H G = Nat.card (ColoredHom H G) :=
  rfl

/-- The homomorphism density of `H` in `G`. -/
noncomputable def homDensity [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) : ℝ :=
  (homCount H G : ℝ) / (Fintype.card W ^ Fintype.card V : ℝ)

/-- Definitional unfolding lemma for `homDensity`. -/
theorem homDensity_def [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) :
    homDensity H G = (homCount H G : ℝ) / (Fintype.card W ^ Fintype.card V : ℝ) :=
  rfl

/-- The homomorphism density of `H` in `G` is non-negative. -/
theorem homDensity_nonneg [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) :
    0 ≤ homDensity H G := by
  rw [homDensity_def]
  positivity

/-- The homomorphism density of `H` in `G` is at most `1`. -/
theorem homDensity_le_one [Fintype V] [Fintype W]
    (H : EdgeColoredGraph V) (G : EdgeColoredGraph W) :
    homDensity H G ≤ 1 := by
  classical
  rw [homDensity_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : homCount H G ≤ Fintype.card W ^ Fintype.card V := by
    rw [homCount_def, ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
  exact_mod_cast hle

/-- A single isolated edge of color `c` on `Fin 2`. -/
def edgeGraph (c : EdgeColor) : EdgeColoredGraph (Fin 2) where
  graph := ⊤
  coloring := SimpleGraph.EdgeLabeling.mk (fun _ _ _ => c) (fun _ _ _ => rfl)

/-- Equivalence between homomorphisms from `edgeGraph c` into `G` and darts of color `c`. -/
private def homEdgeGraphEquivDart (c : EdgeColor) (G : EdgeColoredGraph W) :
    ColoredHom (edgeGraph c) G ≃ (G.coloring.labelGraph c).Dart where
  toFun φ :=
    ⟨(φ 0, φ 1), (SimpleGraph.EdgeLabeling.labelGraph_adj (φ 0) (φ 1)).mpr
      ⟨φ.map_adj (by simp [edgeGraph]), φ.map_color (by simp [edgeGraph])⟩⟩
  invFun d :=
    { toHom :=
        { toFun := fun i => if i = 0 then d.fst else d.snd
          map_rel' := fun {u v} huv => by
            fin_cases u <;> fin_cases v
            · exact False.elim (huv rfl)
            · exact SimpleGraph.EdgeLabeling.labelGraph_le _ d.adj
            · exact (SimpleGraph.EdgeLabeling.labelGraph_le _ d.adj).symm
            · exact False.elim (huv rfl) }
      map_color' := fun {u v} huv => by
        obtain ⟨_, hc⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj d.fst d.snd).mp d.adj
        have hedc : (edgeGraph c).coloring.get u v huv = c := rfl
        rw [hedc]
        fin_cases u <;> fin_cases v
        · exact False.elim (huv rfl)
        · exact hc
        · rw [SimpleGraph.EdgeLabeling.get_comm]
          exact hc
        · exact False.elim (huv rfl) }
  left_inv φ := by
    ext i
    fin_cases i <;> rfl
  right_inv d := by
    ext <;> rfl

/-- The number of homomorphisms from an isolated `c`-colored edge to `G` equals twice the
number of `c`-colored edges of `G`. -/
theorem homCount_edgeGraph [Finite W] (c : EdgeColor) (G : EdgeColoredGraph W) :
    homCount (edgeGraph c) G = 2 * Nat.card (G.coloring.labelGraph c).edgeSet := by
  classical
  have := Fintype.ofFinite W
  rw [homCount_def, Nat.card_congr (homEdgeGraphEquivDart c G), Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, ← SimpleGraph.card_edgeSet, Fintype.card_eq_nat_card]

/-- The number of homomorphisms from an isolated red edge to `G` equals `2 * G.redEdgeCount`. -/
theorem homCount_edge_red [Finite W] (G : EdgeColoredGraph W) :
    homCount (edgeGraph EdgeColor.red) G = 2 * G.redEdgeCount :=
  homCount_edgeGraph EdgeColor.red G

/-- The number of homomorphisms from an isolated blue edge to `G` equals `2 * G.blueEdgeCount`. -/
theorem homCount_edge_blue [Finite W] (G : EdgeColoredGraph W) :
    homCount (edgeGraph EdgeColor.blue) G = 2 * G.blueEdgeCount :=
  homCount_edgeGraph EdgeColor.blue G

end HomCount

/-! ### Alternating paths -/

/-- The alternating path `altPath m` of length `m` on `Fin (m + 1)`, starting with a red edge
at `{0, 1}` and alternating colors along consecutive vertices. -/
def altPath (m : ℕ) : EdgeColoredGraph (Fin (m + 1)) where
  graph := SimpleGraph.pathGraph (m + 1)
  coloring := SimpleGraph.EdgeLabeling.mk
    (fun u v _ => if Even (min u.val v.val) then EdgeColor.red else EdgeColor.blue)
    (fun _ _ _ => by simp [min_comm])

/-- Definitional unfolding lemma for the underlying graph of `altPath m`. -/
theorem altPath_graph (m : ℕ) : (altPath m).graph = SimpleGraph.pathGraph (m + 1) :=
  rfl

/-- Adjacency characterization for `altPath m`. -/
@[simp]
theorem altPath_adj {m : ℕ} {u v : Fin (m + 1)} :
    (altPath m).graph.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val :=
  SimpleGraph.pathGraph_adj

/-- Edge color characterization for `altPath m`. -/
@[simp]
theorem altPath_coloring_get {m : ℕ} {u v : Fin (m + 1)} (h : (altPath m).graph.Adj u v) :
    (altPath m).coloring.get u v h =
      if Even (min u.val v.val) then EdgeColor.red else EdgeColor.blue :=
  rfl

/-- Red adjacency characterization for `altPath m`. -/
theorem altPath_redGraph_adj {m : ℕ} {u v : Fin (m + 1)} :
    (altPath m).redGraph.Adj u v ↔
      (u.val + 1 = v.val ∧ Even u.val) ∨ (v.val + 1 = u.val ∧ Even v.val) := by
  rw [EdgeColoredGraph.redGraph_adj]
  constructor
  · rintro ⟨hadj, hcol⟩
    rcases altPath_adj.mp hadj with h | h
    · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
      rw [altPath_coloring_get, hmin] at hcol
      by_cases he : Even u.val
      · exact Or.inl ⟨h, he⟩
      · simp [he] at hcol
    · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
      rw [altPath_coloring_get, hmin] at hcol
      by_cases he : Even v.val
      · exact Or.inr ⟨h, he⟩
      · simp [he] at hcol
  · rintro (⟨h, he⟩ | ⟨h, he⟩)
    · refine ⟨altPath_adj.mpr (Or.inl h), ?_⟩
      have hmin : min u.val v.val = u.val := min_eq_left (by omega)
      rw [altPath_coloring_get, hmin]
      simp [he]
    · refine ⟨altPath_adj.mpr (Or.inr h), ?_⟩
      have hmin : min u.val v.val = v.val := min_eq_right (by omega)
      rw [altPath_coloring_get, hmin]
      simp [he]

/-- Blue adjacency characterization for `altPath m`. -/
theorem altPath_blueGraph_adj {m : ℕ} {u v : Fin (m + 1)} :
    (altPath m).blueGraph.Adj u v ↔
      (u.val + 1 = v.val ∧ Odd u.val) ∨ (v.val + 1 = u.val ∧ Odd v.val) := by
  rw [EdgeColoredGraph.blueGraph_adj]
  constructor
  · rintro ⟨hadj, hcol⟩
    rcases altPath_adj.mp hadj with h | h
    · have hmin : min u.val v.val = u.val := min_eq_left (by omega)
      rw [altPath_coloring_get, hmin] at hcol
      by_cases he : Even u.val
      · simp [he] at hcol
      · exact Or.inl ⟨h, Nat.not_even_iff_odd.mp he⟩
    · have hmin : min u.val v.val = v.val := min_eq_right (by omega)
      rw [altPath_coloring_get, hmin] at hcol
      by_cases he : Even v.val
      · simp [he] at hcol
      · exact Or.inr ⟨h, Nat.not_even_iff_odd.mp he⟩
  · rintro (⟨h, ho⟩ | ⟨h, ho⟩)
    · refine ⟨altPath_adj.mpr (Or.inl h), ?_⟩
      have hmin : min u.val v.val = u.val := min_eq_left (by omega)
      rw [altPath_coloring_get, hmin]
      simp [Nat.not_even_iff_odd.mpr ho]
    · refine ⟨altPath_adj.mpr (Or.inr h), ?_⟩
      have hmin : min u.val v.val = v.val := min_eq_right (by omega)
      rw [altPath_coloring_get, hmin]
      simp [Nat.not_even_iff_odd.mpr ho]

/-- Every vertex of `altPath m` has at most one red neighbor. -/
theorem altPath_red_adj_unique {m : ℕ} {u v₁ v₂ : Fin (m + 1)}
    (h₁ : (altPath m).redGraph.Adj u v₁) (h₂ : (altPath m).redGraph.Adj u v₂) :
    v₁ = v₂ := by
  rw [altPath_redGraph_adj] at h₁ h₂
  rcases h₁ with ⟨h₁, he₁⟩ | ⟨h₁, he₁⟩ <;> rcases h₂ with ⟨h₂, he₂⟩ | ⟨h₂, he₂⟩
  · exact Fin.ext (by omega)
  · have hodd : Odd u.val := by rw [← h₂]; exact he₂.add_one
    exact False.elim ((Nat.not_even_iff_odd.mpr hodd) he₁)
  · have hodd : Odd u.val := by rw [← h₁]; exact he₁.add_one
    exact False.elim ((Nat.not_even_iff_odd.mpr hodd) he₂)
  · exact Fin.ext (by omega)

/-- Every vertex of `altPath m` has at most one blue neighbor. -/
theorem altPath_blue_adj_unique {m : ℕ} {u v₁ v₂ : Fin (m + 1)}
    (h₁ : (altPath m).blueGraph.Adj u v₁) (h₂ : (altPath m).blueGraph.Adj u v₂) :
    v₁ = v₂ := by
  rw [altPath_blueGraph_adj] at h₁ h₂
  rcases h₁ with ⟨h₁, ho₁⟩ | ⟨h₁, ho₁⟩ <;> rcases h₂ with ⟨h₂, ho₂⟩ | ⟨h₂, ho₂⟩
  · exact Fin.ext (by omega)
  · have hev : Even u.val := by rw [← h₂]; exact ho₂.add_one
    exact False.elim ((Nat.not_even_iff_odd.mpr ho₁) hev)
  · have hev : Even u.val := by rw [← h₁]; exact ho₁.add_one
    exact False.elim ((Nat.not_even_iff_odd.mpr ho₂) hev)
  · exact Fin.ext (by omega)

/-- Two neighbors of `u` in `altPath m` joined by edges of the same color must coincide. -/
theorem altPath_adj_color_inj {m : ℕ} {u v₁ v₂ : Fin (m + 1)}
    (h₁ : (altPath m).graph.Adj u v₁) (h₂ : (altPath m).graph.Adj u v₂)
    (hc : (altPath m).coloring.get u v₁ h₁ = (altPath m).coloring.get u v₂ h₂) :
    v₁ = v₂ := by
  cases hcol : (altPath m).coloring.get u v₁ h₁
  · exact altPath_red_adj_unique
      ((EdgeColoredGraph.redGraph_adj _ _ _).mpr ⟨h₁, hcol⟩)
      ((EdgeColoredGraph.redGraph_adj _ _ _).mpr ⟨h₂, hc.symm.trans hcol⟩)
  · exact altPath_blue_adj_unique
      ((EdgeColoredGraph.blueGraph_adj _ _ _).mpr ⟨h₁, hcol⟩)
      ((EdgeColoredGraph.blueGraph_adj _ _ _).mpr ⟨h₂, hc.symm.trans hcol⟩)

/-- Canonical bijection from `Fin m` to the edge set of `altPath m`. -/
private def altPathEdgeOfFin (m : ℕ) (i : Fin m) : (altPath m).graph.edgeSet :=
  ⟨s(i.castSucc, i.succ), altPath_adj.mpr (Or.inl rfl)⟩

private theorem altPathEdgeOfFin_bijective (m : ℕ) :
    Function.Bijective (altPathEdgeOfFin m) := by
  constructor
  · intro i j h
    have hs : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp h1
    · have hi1 : i.val = j.val + 1 := congrArg Fin.val h1
      have hi2 : i.val + 1 = j.val := congrArg Fin.val h2
      omega
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.ind with | _ u v =>
    intro he
    change (altPath m).graph.Adj u v at he
    have hu_lt := u.isLt
    have hv_lt := v.isLt
    rcases altPath_adj.mp he with h | h
    · refine ⟨⟨u.val, by omega⟩, Subtype.ext ?_⟩
      have hu : (⟨u.val, by omega⟩ : Fin m).castSucc = u := Fin.ext rfl
      have hv : (⟨u.val, by omega⟩ : Fin m).succ = v := Fin.ext h
      simp [altPathEdgeOfFin, hu, hv]
    · refine ⟨⟨v.val, by omega⟩, Subtype.ext ?_⟩
      have hv : (⟨v.val, by omega⟩ : Fin m).castSucc = v := Fin.ext rfl
      have hu : (⟨v.val, by omega⟩ : Fin m).succ = u := Fin.ext h
      simp [altPathEdgeOfFin, hv, hu, Sym2.eq_swap]

/-- The alternating path `altPath m` has `m` edges. -/
@[simp]
theorem altPath_edgeCount (m : ℕ) : (altPath m).edgeCount = m := by
  rw [EdgeColoredGraph.edgeCount_def,
    ← Nat.card_eq_of_bijective (altPathEdgeOfFin m) (altPathEdgeOfFin_bijective m), Nat.card_fin]

/-- The alternating path `altPath m` has `(m + 1) / 2` red edges. -/
theorem altPath_redEdgeCount (m : ℕ) : (altPath m).redEdgeCount = (m + 1) / 2 := by
  rw [EdgeColoredGraph.redEdgeCount_def]
  let f : Fin ((m + 1) / 2) → (altPath m).redGraph.edgeSet := fun j =>
    ⟨s(⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩),
      altPath_redGraph_adj.mpr (Or.inl ⟨rfl, even_two_mul j.val⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hs := congrArg Subtype.val hij
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h1' := congrArg Fin.val h1
        dsimp only at h1'
        exact Fin.ext (by omega)
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'
        omega
    · rintro ⟨e, he⟩
      revert he
      induction e using Sym2.ind with | _ u v =>
      intro he
      change (altPath m).redGraph.Adj u v at he
      have hu_lt := u.isLt
      have hv_lt := v.isLt
      rcases altPath_redGraph_adj.mp he with ⟨huv, ⟨j, hj⟩⟩ | ⟨hvu, ⟨j, hj⟩⟩
      · refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
        have hu : (⟨2 * j, by omega⟩ : Fin (m + 1)) = u := Fin.ext (by dsimp; omega)
        have hv : (⟨2 * j + 1, by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
        simp [f, hu, hv]
      · refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
        have hv : (⟨2 * j, by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
        have hu : (⟨2 * j + 1, by omega⟩ : Fin (m + 1)) = u := Fin.ext (by dsimp; omega)
        simp [f, hv, hu, Sym2.eq_swap]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-- The alternating path `altPath m` has `m / 2` blue edges. -/
theorem altPath_blueEdgeCount (m : ℕ) : (altPath m).blueEdgeCount = m / 2 := by
  rw [EdgeColoredGraph.blueEdgeCount_def]
  let f : Fin (m / 2) → (altPath m).blueGraph.edgeSet := fun j =>
    ⟨s(⟨2 * j.val + 1, by omega⟩, ⟨2 * j.val + 2, by omega⟩),
      altPath_blueGraph_adj.mpr (Or.inl ⟨rfl, ⟨j.val, rfl⟩⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hs := congrArg Subtype.val hij
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have h1' := congrArg Fin.val h1
        dsimp only at h1'
        exact Fin.ext (by omega)
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'
        omega
    · rintro ⟨e, he⟩
      revert he
      induction e using Sym2.ind with | _ u v =>
      intro he
      change (altPath m).blueGraph.Adj u v at he
      have hu_lt := u.isLt
      have hv_lt := v.isLt
      rcases altPath_blueGraph_adj.mp he with ⟨huv, ⟨j, hj⟩⟩ | ⟨hvu, ⟨j, hj⟩⟩
      · refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
        have hu : (⟨2 * j + 1, by omega⟩ : Fin (m + 1)) = u := Fin.ext (by dsimp; omega)
        have hv : (⟨2 * j + 2, by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
        simp [f, hu, hv]
      · refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
        have hv : (⟨2 * j + 1, by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
        have hu : (⟨2 * j + 2, by omega⟩ : Fin (m + 1)) = u := Fin.ext (by dsimp; omega)
        simp [f, hv, hu, Sym2.eq_swap]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-- The odd alternating path `altPath (2 * k + 1)` has `k + 1` red edges. -/
@[simp]
theorem altPath_redEdgeCount_odd (k : ℕ) : (altPath (2 * k + 1)).redEdgeCount = k + 1 := by
  rw [altPath_redEdgeCount]
  omega

/-- The odd alternating path `altPath (2 * k + 1)` has `k` blue edges. -/
@[simp]
theorem altPath_blueEdgeCount_odd (k : ℕ) : (altPath (2 * k + 1)).blueEdgeCount = k := by
  rw [altPath_blueEdgeCount]
  omega

/-- The even alternating path `altPath (2 * k)` has `k` red edges. -/
@[simp]
theorem altPath_redEdgeCount_even (k : ℕ) : (altPath (2 * k)).redEdgeCount = k := by
  rw [altPath_redEdgeCount]
  omega

/-- The even alternating path `altPath (2 * k)` has `k` blue edges. -/
@[simp]
theorem altPath_blueEdgeCount_even (k : ℕ) : (altPath (2 * k)).blueEdgeCount = k := by
  rw [altPath_blueEdgeCount]
  omega

/-! ### Covering predicates and induced counting identities -/

section Covering

variable {V V' : Type*} {H : EdgeColoredGraph V} {F : EdgeColoredGraph V'}

/-- A homomorphism `φ` covers a vertex `v` exactly `m` times if `|φ⁻¹(v)| = m`. -/
def coversVertexTimes (φ : ColoredHom H F) (v : V') (m : ℕ) : Prop :=
  Nat.card {u : V // φ u = v} = m

/-- Definitional unfolding lemma for `coversVertexTimes`. -/
theorem coversVertexTimes_def (φ : ColoredHom H F) (v : V') (m : ℕ) :
    coversVertexTimes φ v m ↔ Nat.card {u : V // φ u = v} = m :=
  Iff.rfl

/-- A homomorphism `φ` covers an edge `e` exactly `m` times if `e` has `m` preimage edges. -/
def coversEdgeTimes (φ : ColoredHom H F) (e : F.graph.edgeSet) (m : ℕ) : Prop :=
  Nat.card {e' : H.graph.edgeSet // Sym2.map φ e'.1 = e.1} = m

/-- Definitional unfolding lemma for `coversEdgeTimes`. -/
theorem coversEdgeTimes_def (φ : ColoredHom H F) (e : F.graph.edgeSet) (m : ℕ) :
    coversEdgeTimes φ e m ↔ Nat.card {e' : H.graph.edgeSet // Sym2.map φ e'.1 = e.1} = m :=
  Iff.rfl

/-- If `φ` covers every vertex of `F` exactly `m` times, then `Nat.card V = m * Nat.card V'`. -/
theorem card_eq_mul_of_coversVertexTimes [Finite V] [Finite V']
    {φ : ColoredHom H F} {m : ℕ} (h : ∀ v : V', coversVertexTimes φ v m) :
    Nat.card V = m * Nat.card V' := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm, Fintype.card_sigma]
  have hfib : ∀ v : V', Fintype.card {u : V // φ u = v} = m := by
    intro v
    rw [← Nat.card_eq_fintype_card]
    exact h v
  simp [hfib, Nat.mul_comm]

/-- If `φ` covers every vertex of `F` exactly `m` times, then
`Fintype.card V = m * Fintype.card V'`. -/
theorem fintype_card_eq_mul_of_coversVertexTimes [Fintype V] [Fintype V']
    {φ : ColoredHom H F} {m : ℕ} (h : ∀ v : V', coversVertexTimes φ v m) :
    Fintype.card V = m * Fintype.card V' := by
  simpa only [Nat.card_eq_fintype_card] using card_eq_mul_of_coversVertexTimes h

/-- Action of `φ` on edge sets of `H.graph`. -/
private def mapEdgeSet (φ : ColoredHom H F) (e' : H.graph.edgeSet) : F.graph.edgeSet :=
  ⟨Sym2.map φ e'.1, by
    rcases e' with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    exact φ.map_adj he'⟩

/-- Action of `φ` on red edge sets. -/
private def mapRedEdgeSet (φ : ColoredHom H F) (e' : H.redGraph.edgeSet) :
    F.redGraph.edgeSet :=
  ⟨Sym2.map φ e'.1, by
    rcases e' with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    exact φ.map_red_adj he'⟩

/-- Action of `φ` on blue edge sets. -/
private def mapBlueEdgeSet (φ : ColoredHom H F) (e' : H.blueGraph.edgeSet) :
    F.blueGraph.edgeSet :=
  ⟨Sym2.map φ e'.1, by
    rcases e' with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    exact φ.map_blue_adj he'⟩

/-- For any red edge `e` of `F`, its edge preimages in `H.graph` agree with its preimages
in `H.redGraph`. -/
private def redEdgeFiberEquiv (φ : ColoredHom H F) (e : F.redGraph.edgeSet) :
    {e' : H.redGraph.edgeSet // mapRedEdgeSet φ e' = e} ≃
      {e' : H.graph.edgeSet // Sym2.map φ e'.1 = e.1} where
  toFun e' := ⟨⟨e'.1.1, H.redGraph_edgeSet_subset e'.1.2⟩, congrArg Subtype.val e'.2⟩
  invFun e' :=
    ⟨⟨e'.1.1, by
      rcases e with ⟨e, he⟩
      rcases e' with ⟨⟨e', he'⟩, hmap⟩
      induction e' using Sym2.ind with | _ u v =>
      rw [Sym2.map_mk] at hmap
      have heF : s(φ u, φ v) ∈ F.redGraph.edgeSet := hmap ▸ he
      obtain ⟨_, hcol⟩ := (F.redGraph_adj (φ u) (φ v)).mp heF
      rw [φ.map_color he'] at hcol
      exact (H.redGraph_adj u v).mpr ⟨he', hcol⟩⟩,
      Subtype.ext e'.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any blue edge `e` of `F`, its edge preimages in `H.graph` agree with its preimages
in `H.blueGraph`. -/
private def blueEdgeFiberEquiv (φ : ColoredHom H F) (e : F.blueGraph.edgeSet) :
    {e' : H.blueGraph.edgeSet // mapBlueEdgeSet φ e' = e} ≃
      {e' : H.graph.edgeSet // Sym2.map φ e'.1 = e.1} where
  toFun e' := ⟨⟨e'.1.1, H.blueGraph_edgeSet_subset e'.1.2⟩, congrArg Subtype.val e'.2⟩
  invFun e' :=
    ⟨⟨e'.1.1, by
      rcases e with ⟨e, he⟩
      rcases e' with ⟨⟨e', he'⟩, hmap⟩
      induction e' using Sym2.ind with | _ u v =>
      rw [Sym2.map_mk] at hmap
      have heF : s(φ u, φ v) ∈ F.blueGraph.edgeSet := hmap ▸ he
      obtain ⟨_, hcol⟩ := (F.blueGraph_adj (φ u) (φ v)).mp heF
      rw [φ.map_color he'] at hcol
      exact (H.blueGraph_adj u v).mpr ⟨he', hcol⟩⟩,
      Subtype.ext e'.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If `φ` covers every edge of `F` exactly `m` times, then `H.edgeCount = m * F.edgeCount`. -/
theorem edgeCount_eq_mul_of_coversEdgeTimes [Finite V] [Finite V']
    {φ : ColoredHom H F} {m : ℕ} (h : ∀ e : F.graph.edgeSet, coversEdgeTimes φ e m) :
    H.edgeCount = m * F.edgeCount := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  rw [EdgeColoredGraph.edgeCount_def, EdgeColoredGraph.edgeCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv (mapEdgeSet φ)).symm, Fintype.card_sigma]
  have hfib : ∀ e : F.graph.edgeSet,
      Fintype.card {e' : H.graph.edgeSet // mapEdgeSet φ e' = e} = m := by
    intro e
    have heq : {e' : H.graph.edgeSet // mapEdgeSet φ e' = e} ≃
        {e' : H.graph.edgeSet // Sym2.map φ e'.1 = e.1} :=
      Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
    rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card]
    exact h e
  simp [hfib, Nat.mul_comm]

/-- If `φ` covers every edge of `F` exactly `m` times, then
`H.redEdgeCount = m * F.redEdgeCount`. -/
theorem redEdgeCount_eq_mul_of_coversEdgeTimes [Finite V] [Finite V']
    {φ : ColoredHom H F} {m : ℕ} (h : ∀ e : F.graph.edgeSet, coversEdgeTimes φ e m) :
    H.redEdgeCount = m * F.redEdgeCount := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  rw [EdgeColoredGraph.redEdgeCount_def, EdgeColoredGraph.redEdgeCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv (mapRedEdgeSet φ)).symm, Fintype.card_sigma]
  have hfib : ∀ e : F.redGraph.edgeSet,
      Fintype.card {e' : H.redGraph.edgeSet // mapRedEdgeSet φ e' = e} = m := by
    intro e
    rw [Fintype.card_congr (redEdgeFiberEquiv φ e), ← Nat.card_eq_fintype_card]
    exact h ⟨e.1, F.redGraph_edgeSet_subset e.2⟩
  simp [hfib, Nat.mul_comm]

/-- If `φ` covers every edge of `F` exactly `m` times, then
`H.blueEdgeCount = m * F.blueEdgeCount`. -/
theorem blueEdgeCount_eq_mul_of_coversEdgeTimes [Finite V] [Finite V']
    {φ : ColoredHom H F} {m : ℕ} (h : ∀ e : F.graph.edgeSet, coversEdgeTimes φ e m) :
    H.blueEdgeCount = m * F.blueEdgeCount := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite V'
  rw [EdgeColoredGraph.blueEdgeCount_def, EdgeColoredGraph.blueEdgeCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv (mapBlueEdgeSet φ)).symm, Fintype.card_sigma]
  have hfib : ∀ e : F.blueGraph.edgeSet,
      Fintype.card {e' : H.blueGraph.edgeSet // mapBlueEdgeSet φ e' = e} = m := by
    intro e
    rw [Fintype.card_congr (blueEdgeFiberEquiv φ e), ← Nat.card_eq_fintype_card]
    exact h ⟨e.1, F.blueGraph_edgeSet_subset e.2⟩
  simp [hfib, Nat.mul_comm]

end Covering

/-! ### Elementary weighted AM-GM product inequality -/

/-- Weighted AM-GM product bound: if `a, b : ℕ` satisfy `0 < a + b` and `x, y, M ≥ 0` satisfy
`x + y ≤ M`, then `((a + b : ℝ) ^ (a + b)) * x ^ a * y ^ b ≤ a ^ a * b ^ b * M ^ (a + b)`. -/
theorem pow_mul_pow_le_of_add_le {a b : ℕ} (hab : 0 < a + b) {x y M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M) (hxy : x + y ≤ M) :
    ((a + b : ℝ) ^ (a + b)) * x ^ a * y ^ b ≤
      (a : ℝ) ^ a * (b : ℝ) ^ b * M ^ (a + b) := by
  by_cases ha : a = 0
  · subst ha
    have hb_pow : y ^ b ≤ M ^ b := pow_le_pow_left₀ hy (by linarith) b
    have hmul := mul_le_mul_of_nonneg_left hb_pow (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ b)
    simpa [zero_add] using hmul
  · by_cases hb : b = 0
    · subst hb
      have ha_pow : x ^ a ≤ M ^ a := pow_le_pow_left₀ hx (by linarith) a
      have hmul := mul_le_mul_of_nonneg_left ha_pow (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ a)
      simpa [add_zero] using hmul
    · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      have hab_pos : (0 : ℝ) < (a : ℝ) + b := by positivity
      let w₁ : ℝ := (a : ℝ) / (a + b)
      let w₂ : ℝ := (b : ℝ) / (a + b)
      have hw₁ : 0 ≤ w₁ := by positivity
      have hw₂ : 0 ≤ w₂ := by positivity
      have hw : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂]
        rw [← add_div, div_self hab_pos.ne']
      have hp₁ : 0 ≤ x / a := by positivity
      have hp₂ : 0 ≤ y / b := by positivity
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
      have harith : w₁ * (x / a) + w₂ * (y / b) ≤ M / (a + b) := by
        have heq : w₁ * (x / a) + w₂ * (y / b) = (x + y) / (a + b) := by
          dsimp [w₁, w₂]
          field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right hxy hab_pos.le
      have hbase : (x / a) ^ w₁ * (y / b) ^ w₂ ≤ M / (a + b) := hamgm.trans harith
      have hM_nonneg : 0 ≤ M / (a + b) := div_nonneg hM hab_pos.le
      have hpow := pow_le_pow_left₀ (by positivity) hbase (a + b)
      have hL1 : ((x / a) ^ w₁) ^ (a + b) = (x / a) ^ a := by
        rw [← Real.rpow_natCast ((x / a) ^ w₁) (a + b), ← Real.rpow_mul hp₁]
        have hexp : w₁ * ((a + b : ℕ) : ℝ) = (a : ℝ) := by
          dsimp [w₁]
          push_cast
          field_simp
        rw [hexp, Real.rpow_natCast]
      have hL2 : ((y / b) ^ w₂) ^ (a + b) = (y / b) ^ b := by
        rw [← Real.rpow_natCast ((y / b) ^ w₂) (a + b), ← Real.rpow_mul hp₂]
        have hexp : w₂ * ((a + b : ℕ) : ℝ) = (b : ℝ) := by
          dsimp [w₂]
          push_cast
          field_simp
        rw [hexp, Real.rpow_natCast]
      rw [mul_pow, hL1, hL2, div_pow, div_pow, div_pow] at hpow
      have hdenom₁ : (0 : ℝ) < (a : ℝ) ^ a * (b : ℝ) ^ b := by positivity
      have hdenom₂ : (0 : ℝ) < ((a : ℝ) + b) ^ (a + b) := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ hdenom₁ hdenom₂] at hpow
      linarith

/-- Normalized weighted AM-GM product bound: if `a, b : ℕ` satisfy `0 < a + b` and
`x, y, M ≥ 0` satisfy `x + y ≤ M`, then
`x ^ a * y ^ b ≤ M ^ (a + b) * ((a : ℝ) / (a + b)) ^ a * ((b : ℝ) / (a + b)) ^ b`. -/
theorem pow_mul_pow_le_of_add_le' {a b : ℕ} (hab : 0 < a + b) {x y M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M) (hxy : x + y ≤ M) :
    x ^ a * y ^ b ≤
      M ^ (a + b) * ((a : ℝ) / (a + b)) ^ a * ((b : ℝ) / (a + b)) ^ b := by
  have hab_pos : (0 : ℝ) < ((a : ℝ) + b) ^ (a + b) := by
    have h : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
    positivity
  have hmain := pow_mul_pow_le_of_add_le hab hx hy hM hxy
  rw [div_pow, div_pow]
  have hrhs :
      M ^ (a + b) * ((a : ℝ) ^ a / ((a : ℝ) + b) ^ a) * ((b : ℝ) ^ b / ((a : ℝ) + b) ^ b) =
        ((a : ℝ) ^ a * (b : ℝ) ^ b * M ^ (a + b)) / ((a : ℝ) + b) ^ (a + b) := by
    rw [pow_add]
    ring
  rw [hrhs, le_div_iff₀ hab_pos]
  linarith

end Papers.arxiv_2505_03903
