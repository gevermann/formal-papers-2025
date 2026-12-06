module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Finset.Sym

/-!
# Product Substructures, Horizontal Graphs, Orientations, and Taikos

Foundational definitions and basic properties of extended half-girths of simple graphs, underlying
extended girths and disjoint unions of digraphs, disjoint-vertex cells, product substructures,
even and odd full partitions, undirected and oriented horizontal graphs, functional and digraph
orientations, and taiko product digraphs, following Section 2.1--2.4 and Section 2.6 of Manisha
Garg and Igor Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*,
`arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Extended half-girth and acyclic bipartite criterion**:
  `Papers.arxiv_2501_07646.halfGirth`, `Papers.arxiv_2501_07646.halfGirth_anti`,
  `Papers.arxiv_2501_07646.halfGirth_le_of_isContained`,
  `Papers.arxiv_2501_07646.halfGirth_eq_of_iso`, `Papers.arxiv_2501_07646.egirth_sum`,
  `Papers.arxiv_2501_07646.egirth_eq_top_of_bipartite_unique`,
  `Papers.arxiv_2501_07646.orientationEquivEdgeFn`.
- **Underlying digraph girth and disjoint union**:
  `Papers.arxiv_2501_07646.ugirth`, `Papers.arxiv_2501_07646.uhalfGirth`,
  `Papers.arxiv_2501_07646.digraphDisjUnion`,
  `Papers.arxiv_2501_07646.ugirth_digraphDisjUnion`,
  `Papers.arxiv_2501_07646.uhalfGirth_digraphDisjUnion`.
- **Product substructures, orientations, and taikos**:
  `Papers.arxiv_2501_07646.IsDisjointVertexCell`, `Papers.arxiv_2501_07646.IsKCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsFullPartition`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsEven`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsOdd`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsEvenOrOdd`,
  `Papers.arxiv_2501_07646.ProductSubstructure.undirHorizGraphA`,
  `Papers.arxiv_2501_07646.ProductSubstructure.undirHorizGraphB`,
  `Papers.arxiv_2501_07646.ProductSubstructure.HorizEdge`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsOrientationFn`,
  `Papers.arxiv_2501_07646.ProductSubstructure.orientationEquivFn`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsOrientable`,
  `Papers.arxiv_2501_07646.ProductSubstructure.not_isOrientable_of_card_eq_two`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.horizAB`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.taiko`,
  `Papers.arxiv_2501_07646.exampleHorizEdges`,
  `Papers.arxiv_2501_07646.example2x2Unorientable`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 2.1.2 (disjoint vertex condition, lines 206--226): `IsDisjointVertexCell`,
    `IsKCell`, `ProductSubstructure`, `IsFullPartition`, `IsEven`, `IsOdd`, `IsEvenOrOdd`.
  - Section 2.2 (Example 4, lines 232--245): `undirHorizGraphA`,
    `undirHorizGraphB`, `HorizEdge`, `exampleHorizEdges`,
    `edgeSet_undirHorizGraphA_exampleHorizEdges`, `edgeSet_undirHorizGraphB_exampleHorizEdges`.
  - Section 2.3--2.4 (Equations (3)--(5), Definitions 5--8, lines 247--325): `Orientation`,
    `IsOrientationFn`, `orientationEquivFn`, `IsOrientable`, `Orientation.restrict`,
    `IsOrientable.mono`, `not_isOrientable_of_card_eq_two`, `example2x2Unorientable`,
    `not_isOrientable_example2x2Unorientable`, `horizAB`, `vertEdges`, `taiko`.
  - Section 2.6 (Definitions 12--14,
    Remark 15, lines 513--522) and Section 3.1 (Lemma 20, lines 756--766):
    `halfGirth`, `halfGirth_anti`, `halfGirth_le_of_isContained`, `ugirth`, `uhalfGirth`,
    `digraphDisjUnion`, `ugirth_digraphDisjUnion`, `Orientation.ugirth_horizAB`.

## Source discrepancies

None.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section HalfGirth
variable {V W : Type*} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}

/-- Extended half-girth `(G.egirth : ℝ≥0∞) / 2` of a simple graph (`⊤` when acyclic). -/
noncomputable def halfGirth (G : SimpleGraph V) : ℝ≥0∞ := (G.egirth : ℝ≥0∞) / 2

lemma halfGirth_def (G : SimpleGraph V) : halfGirth G = (G.egirth : ℝ≥0∞) / 2 := by rfl

@[simp] theorem halfGirth_bot : halfGirth (⊥ : SimpleGraph V) = ⊤ := by
  rw [halfGirth_def, egirth_bot, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (by simp)]

/-- Extended half-girth is antitone under spanning subgraph inclusion. -/
theorem halfGirth_anti (h : G₁ ≤ G₂) : halfGirth G₂ ≤ halfGirth G₁ :=
  ENNReal.div_le_div_right (ENat.toENNReal_mono (egirth_anti h)) 2

/-- Extended half-girth is antitone under subgraph containment `G ⊑ H`. -/
theorem halfGirth_le_of_isContained (h : G ⊑ H) : halfGirth H ≤ halfGirth G :=
  ENNReal.div_le_div_right (ENat.toENNReal_mono h.egirth_le) 2

/-- Graph isomorphisms preserve extended half-girth. -/
theorem halfGirth_eq_of_iso (f : G ≃g H) : halfGirth G = halfGirth H := by
  rw [halfGirth_def, halfGirth_def, f.egirth_eq]

/-- Lower-bound characterization `(q : ℝ≥0∞) ≤ halfGirth G ↔ 2 * q ≤ G.egirth`. -/
theorem le_halfGirth_iff {q : ℝ≥0∞} : q ≤ halfGirth G ↔ 2 * q ≤ (G.egirth : ℝ≥0∞) := by
  rw [halfGirth_def, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]

/-- Upper-bound characterization `halfGirth G ≤ q ↔ G.egirth ≤ 2 * q`. -/
theorem halfGirth_le_iff {q : ℝ≥0∞} : halfGirth G ≤ q ↔ (G.egirth : ℝ≥0∞) ≤ 2 * q := by
  rw [halfGirth_def, ENNReal.div_le_iff_le_mul (.inl (by simp)) (.inl (by simp)), mul_comm]

/-- Natural-number lower-bound characterization of `halfGirth`. -/
theorem natCast_le_halfGirth_iff {n : ℕ} :
    ((n : ℕ) : ℝ≥0∞) ≤ halfGirth G ↔ ((2 * n : ℕ) : ℕ∞) ≤ G.egirth := by
  rw [le_halfGirth_iff]; norm_cast

/-- Natural-number upper-bound characterization of `halfGirth`. -/
theorem halfGirth_le_natCast_iff {n : ℕ} :
    halfGirth G ≤ ((n : ℕ) : ℝ≥0∞) ↔ G.egirth ≤ ((2 * n : ℕ) : ℕ∞) := by
  rw [halfGirth_le_iff]; norm_cast

private lemma exists_walk_of_adj_closed {G' : SimpleGraph V} {H' : SimpleGraph W} (f : G' ↪g H')
    (hc : ∀ u v, H'.Adj (f u) v → ∃ w, f w = v) {u₀ z : W} (w : H'.Walk u₀ z) :
    ∀ {u x : V} (hu : f u = u₀) (hz : f x = z),
      ∃ q : G'.Walk u x, q.map f.toHom = w.copy hu.symm hz.symm := by
  induction w with
  | nil =>
    intro u x hu hz
    obtain rfl := f.injective (hu.trans hz.symm)
    subst hu
    exact ⟨.nil, rfl⟩
  | @cons _ y _ hxy rest ih =>
    intro u x hu hz
    obtain ⟨u', rfl⟩ := hc u y (hu ▸ hxy)
    obtain ⟨q, hq⟩ := ih rfl hz
    exact ⟨.cons (f.map_rel_iff.mp (hu ▸ hxy)) q, by subst hu; simp [hq]⟩

private lemma le_egirth_of_adj_closed {G' : SimpleGraph V} {H' : SimpleGraph W} (f : G' ↪g H')
    (hc : ∀ u v, H'.Adj (f u) v → ∃ w, f w = v) {x : V} {w : H'.Walk (f x) (f x)}
    (hw : w.IsCycle) : G'.egirth ≤ w.length := by
  obtain ⟨q, hq⟩ := exists_walk_of_adj_closed f hc w rfl rfl
  have hqw : q.map f.toHom = w := by simpa using hq
  rw [← hqw] at hw ⊢; simpa using hw.of_map.egirth_le_length

/-- Extended girth of a disjoint sum of simple graphs. -/
theorem egirth_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁.sum G₂).egirth = min G₁.egirth G₂.egirth := by
  refine le_antisymm (le_min (IsContained.egirth_le ⟨Embedding.sumInl.toCopy⟩)
    (IsContained.egirth_le ⟨Embedding.sumInr.toCopy⟩)) (le_egirth.mpr ?_)
  rintro (a | b) w hw
  · exact (min_le_left _ _).trans (le_egirth_of_adj_closed Embedding.sumInl (fun u v hadj ↦ by
      rcases v with x | y; exacts [⟨x, rfl⟩, (not_adj_sum_inl_inr u y hadj).elim]) hw)
  · exact (min_le_right _ _).trans (le_egirth_of_adj_closed Embedding.sumInr (fun u v hadj ↦ by
      rcases v with x | y; exacts [(not_adj_sum_inl_inr x u hadj.symm).elim, ⟨y, rfl⟩]) hw)

/-- Acyclicity criterion for a bipartite graph: if `G` has a bipartition `side : V → Bool` such
that every vertex with `side v = false` has at most one neighbor in `G`, then `G.egirth = ⊤`. -/
theorem egirth_eq_top_of_bipartite_unique (G : SimpleGraph V) (side : V → Bool)
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → side u ≠ side v)
    (huniq : ∀ ⦃u w₁ w₂ : V⦄, side u = false → G.Adj u w₁ → G.Adj u w₂ → w₁ = w₂) :
    G.egirth = ⊤ := by
  classical
  have hno {x : V} (hx : side x = true) (w : G.Walk x x) (hw : w.IsCycle) : False := by
    have hlen := hw.three_le_length
    rcases w with _ | @⟨_, y, _, hxy, _ | @⟨_, z, _, hyz, _⟩⟩
    · simp at hlen
    · simp at hlen
    · have hy : side y = false := Bool.eq_false_iff.mpr fun hy' ↦ hbip hxy (hx.trans hy'.symm)
      obtain rfl : x = z := huniq hy hxy.symm hyz
      have hnd := hw.edges_nodup; simp [Sym2.eq_swap] at hnd
  rw [egirth_eq_top]; intro x w hw
  rcases hx : side x
  · have hlen := hw.three_le_length
    rcases w with _ | @⟨_, y, _, hxy, w₁⟩; · simp at hlen
    have hy : side y = true := by
      cases hy' : side y
      · exact (hbip hxy (hx.trans hy'.symm)).elim
      · rfl
    exact hno hy ((Walk.cons hxy w₁).rotate y (by simp)) (hw.rotate (by simp))
  · exact hno hx w hw

/-- Bijection between digraph orientations of a simple graph `G` and endpoint-selection functions
on `G.edgeSet`. -/
noncomputable def orientationEquivEdgeFn (G : SimpleGraph V) :
    {D : Digraph V // D.IsOrientationOf G} ≃
      {g : {e : Sym2 V // e ∈ G.edgeSet} → V × V //
        ∀ ⦃x y : V⦄ (h : G.Adj x y), g ⟨s(x, y), h⟩ = (x, y) ∨ g ⟨s(x, y), h⟩ = (y, x)} := by
  classical
  let toFn (D : Digraph V) (e : {e : Sym2 V // e ∈ G.edgeSet}) : V × V :=
    let p := Quot.out e.1; if D.Adj p.1 p.2 then (p.1, p.2) else (p.2, p.1)
  have hmk {D : Digraph V} (hD : D.IsOrientationOf G) {x y : V} (h : G.Adj x y) :
      toFn D ⟨s(x, y), h⟩ = if D.Adj x y then (x, y) else (y, x) := by
    dsimp only [toFn]; set p := Quot.out s(x, y)
    have hp : s(p.1, p.2) = s(x, y) := Quot.out_eq s(x, y)
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; by_cases hadj : D.Adj x y
      · simp [hadj, hD.isOriented.not_adj_symm hadj]
      · simp [hadj, (hD.adj_or_adj_of_adj h).resolve_left hadj]
  have hisO {g : {e : Sym2 V // e ∈ G.edgeSet} → V × V}
      (hg : ∀ ⦃x y : V⦄ (h : G.Adj x y), g ⟨s(x, y), h⟩ = (x, y) ∨ g ⟨s(x, y), h⟩ = (y, x)) :
      (⟨fun x y ↦ ∃ h : G.Adj x y, g ⟨s(x, y), h⟩ = (x, y)⟩ : Digraph V).IsOrientationOf G := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by
      ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨h, hx⟩ ⟨h', hy⟩
      have heq : (⟨s(y, x), h'⟩ : {e // e ∈ G.edgeSet}) = ⟨s(x, y), h⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [heq, hx] at hy; exact h.ne (Prod.mk.inj hy).1, ?_⟩
    ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
    refine ⟨fun hor ↦ hor.elim (fun ⟨h, _⟩ ↦ h) (fun ⟨h, _⟩ ↦ h.symm), fun h ↦ ?_⟩
    rcases hg h with hx | hy
    · exact .inl ⟨h, hx⟩
    · have heq : (⟨s(y, x), h.symm⟩ : {e // e ∈ G.edgeSet}) = ⟨s(x, y), h⟩ :=
        Subtype.ext Sym2.eq_swap
      exact .inr ⟨h.symm, heq.symm ▸ hy⟩
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨toFn D, fun _ _ h ↦ by rw [hmk hD h]; split_ifs <;> simp⟩,
    fun ⟨g, hg⟩ ↦ ⟨⟨fun x y ↦ ∃ h : G.Adj x y, g ⟨s(x, y), h⟩ = (x, y)⟩, hisO hg⟩,
    fun ⟨D, hD⟩ ↦ Subtype.ext (by
      ext x y; dsimp only; refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun ha ↦ ⟨hD.adj_of_adj ha, ?_⟩⟩
      · rw [hmk hD h] at hx; split_ifs at hx with ha
        exacts [ha, (h.ne (Prod.mk.inj hx).1.symm).elim]
      · rw [hmk hD (hD.adj_of_adj ha)]; simp [ha]),
    fun ⟨g, hg⟩ ↦ Subtype.ext (by
      funext ⟨e, he⟩; dsimp only; induction e using Sym2.ind with | h x y =>
      have h : G.Adj x y := he; change toFn _ ⟨s(x, y), h⟩ = g ⟨s(x, y), h⟩
      rw [hmk (hisO hg) h]; split_ifs with hc
      · exact hc.2.symm
      · exact ((hg h).resolve_left fun hx ↦ hc ⟨h, hx⟩).symm)⟩

end HalfGirth

section UnderlyingGirth
variable {V V₁ V₂ : Type*}

/-- Underlying extended girth `D.toSimpleGraphInclusive.egirth` of a digraph `D`. -/
noncomputable def ugirth (D : Digraph V) : ℕ∞ := D.toSimpleGraphInclusive.egirth

lemma ugirth_def (D : Digraph V) : ugirth D = D.toSimpleGraphInclusive.egirth := by rfl

/-- Underlying extended half-girth `halfGirth D.toSimpleGraphInclusive` of a digraph `D`. -/
noncomputable def uhalfGirth (D : Digraph V) : ℝ≥0∞ := halfGirth D.toSimpleGraphInclusive

lemma uhalfGirth_def (D : Digraph V) :
    uhalfGirth D = halfGirth D.toSimpleGraphInclusive := by rfl

/-- Underlying extended girth is antitone under spanning subdigraph inclusion. -/
theorem ugirth_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : ugirth D₂ ≤ ugirth D₁ :=
  egirth_anti (Digraph.toSimpleGraphInclusive_mono h)

/-- Underlying extended half-girth is antitone under spanning subdigraph inclusion. -/
theorem uhalfGirth_anti {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) : uhalfGirth D₂ ≤ uhalfGirth D₁ :=
  halfGirth_anti (Digraph.toSimpleGraphInclusive_mono h)

/-- The underlying extended girth of an orientation `D` of `G` equals `G.egirth`. -/
theorem ugirth_eq_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : ugirth D = G.egirth := by
  rw [ugirth_def, h.toSimpleGraphInclusive_eq]

/-- The underlying extended half-girth of an orientation `D` of `G` equals `halfGirth G`. -/
theorem uhalfGirth_eq_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : uhalfGirth D = halfGirth G := by
  rw [uhalfGirth_def, h.toSimpleGraphInclusive_eq]

/-- Restricting a digraph orientation `D` of `G₂` to `G₁ ≤ G₂` yields an orientation of `G₁`. -/
theorem isOrientationOf_inf_toDigraph {G₁ G₂ : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G₂) (hle : G₁ ≤ G₂) : (D ⊓ G₁.toDigraph).IsOrientationOf G₁ := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by
    ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, toDigraph_adj, Digraph.bot_adj,
      iff_false, not_and]
    exact fun h1 h2 _ ↦ hD.isOriented.not_adj_symm h1.1 h2, ?_⟩
  ext x y; simp only [Digraph.sup_adj, Digraph.inf_adj, Digraph.reverse_adj, toDigraph_adj]
  exact ⟨fun h ↦ h.elim And.right fun h2 ↦ h2.2.symm, fun h ↦
    (hD.adj_or_adj_of_adj (hle h)).imp (fun hx ↦ ⟨hx, h⟩) (fun hy ↦ ⟨hy, h.symm⟩)⟩

/-- Disjoint union of two digraphs on `V₁ ⊕ V₂` with no arcs across sides. -/
def digraphDisjUnion (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ ⊕ V₂) where
  Adj | Sum.inl x, Sum.inl y => D₁.Adj x y | Sum.inr x, Sum.inr y => D₂.Adj x y | _, _ => False

lemma digraphDisjUnion_def (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    digraphDisjUnion D₁ D₂ = ⟨fun u v ↦ match u, v with
      | Sum.inl x, Sum.inl y => D₁.Adj x y | Sum.inr x, Sum.inr y => D₂.Adj x y
      | _, _ => False⟩ := by rfl

@[simp, grind =] theorem digraphDisjUnion_adj_inl_inl (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (x y : V₁) : (digraphDisjUnion D₁ D₂).Adj (Sum.inl x) (Sum.inl y) ↔ D₁.Adj x y := by rfl

@[simp, grind =] theorem digraphDisjUnion_adj_inr_inr (D₁ : Digraph V₁) (D₂ : Digraph V₂)
    (x y : V₂) : (digraphDisjUnion D₁ D₂).Adj (Sum.inr x) (Sum.inr y) ↔ D₂.Adj x y := by rfl

@[simp] theorem digraphDisjUnion_adj_inl_inr (D₁ : Digraph V₁) (D₂ : Digraph V₂) (x : V₁)
    (y : V₂) : ¬ (digraphDisjUnion D₁ D₂).Adj (Sum.inl x) (Sum.inr y) := id

@[simp] theorem digraphDisjUnion_adj_inr_inl (D₁ : Digraph V₁) (D₂ : Digraph V₂) (x : V₂)
    (y : V₁) : ¬ (digraphDisjUnion D₁ D₂).Adj (Sum.inr x) (Sum.inl y) := id

/-- Componentwise monotonicity of `digraphDisjUnion`. -/
theorem digraphDisjUnion_mono {D₁ D₁' : Digraph V₁} {D₂ D₂' : Digraph V₂}
    (h₁ : D₁ ≤ D₁') (h₂ : D₂ ≤ D₂') :
    digraphDisjUnion D₁ D₂ ≤ digraphDisjUnion D₁' D₂' := by
  rintro (x | x) (y | y) h; exacts [h₁ h, h.elim, h.elim, h₂ h]

theorem toSimpleGraphInclusive_digraphDisjUnion (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (digraphDisjUnion D₁ D₂).toSimpleGraphInclusive =
      SimpleGraph.sum D₁.toSimpleGraphInclusive D₂.toSimpleGraphInclusive := by
  ext (x | x) (y | y) <;> simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- Underlying extended girth of a disjoint union of digraphs. -/
@[simp] theorem ugirth_digraphDisjUnion (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    ugirth (digraphDisjUnion D₁ D₂) = min (ugirth D₁) (ugirth D₂) := by
  rw [ugirth_def, toSimpleGraphInclusive_digraphDisjUnion, egirth_sum, ugirth_def, ugirth_def]

@[simp] theorem uhalfGirth_digraphDisjUnion (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    uhalfGirth (digraphDisjUnion D₁ D₂) = min (uhalfGirth D₁) (uhalfGirth D₂) := by
  rcases le_total (ugirth D₁) (ugirth D₂) with h | h
  · have h' : uhalfGirth D₁ ≤ uhalfGirth D₂ :=
      ENNReal.div_le_div_right (ENat.toENNReal_mono h) 2
    rw [uhalfGirth_def, halfGirth_def, ← ugirth_def, ugirth_digraphDisjUnion,
      min_eq_left h, min_eq_left h', ugirth_def, ← halfGirth_def, ← uhalfGirth_def]
  · have h' : uhalfGirth D₂ ≤ uhalfGirth D₁ :=
      ENNReal.div_le_div_right (ENat.toENNReal_mono h) 2
    rw [uhalfGirth_def, halfGirth_def, ← ugirth_def, ugirth_digraphDisjUnion,
      min_eq_right h, min_eq_right h', ugirth_def, ← halfGirth_def, ← uhalfGirth_def]

end UnderlyingGirth

/-- Disjoint vertex condition on a cell `C ⊆ A × B`: distinct elements of `C` differ in both
coordinates. -/
@[expose] def IsDisjointVertexCell {A B : Type*} (C : Finset (A × B)) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ C → ∀ ⦃e₂⦄, e₂ ∈ C → e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

lemma isDisjointVertexCell_def {A B : Type*} (C : Finset (A × B)) :
    IsDisjointVertexCell C =
      (∀ ⦃e₁⦄, e₁ ∈ C → ∀ ⦃e₂⦄, e₂ ∈ C → e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by rfl

@[simp, grind =] theorem isDisjointVertexCell_iff {A B : Type*} {C : Finset (A × B)} :
    IsDisjointVertexCell C ↔
      ∀ ⦃e₁⦄, e₁ ∈ C → ∀ ⦃e₂⦄, e₂ ∈ C → e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by rfl

/-- Every singleton subset `{e} ⊆ A × B` satisfies the disjoint vertex condition. -/
theorem isDisjointVertexCell_singleton {A B : Type*} (e : A × B) :
    IsDisjointVertexCell ({e} : Finset (A × B)) := fun _ he₁ _ he₂ hne ↦
  (hne ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm)).elim

/-- Pair `{e₁, e₂} ⊆ A × B` with `e₁.1 ≠ e₂.1` and `e₁.2 ≠ e₂.2` is a disjoint-vertex cell. -/
theorem isDisjointVertexCell_pair {A B : Type*} [DecidableEq A] [DecidableEq B] {e₁ e₂ : A × B}
    (h1 : e₁.1 ≠ e₂.1) (h2 : e₁.2 ≠ e₂.2) :
    IsDisjointVertexCell ({e₁, e₂} : Finset (A × B)) := by
  intro x hx y hy hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hne rfl).elim, ⟨h1, h2⟩, ⟨h1.symm, h2.symm⟩, (hne rfl).elim]

/-- A `k`-cell is a disjoint-vertex subset `C ⊆ A × B` of cardinality `k`. -/
@[expose] def IsKCell {A B : Type*} (k : ℕ) (C : Finset (A × B)) : Prop :=
  IsDisjointVertexCell C ∧ C.card = k

lemma isKCell_def {A B : Type*} (k : ℕ) (C : Finset (A × B)) :
    IsKCell k C = (IsDisjointVertexCell C ∧ C.card = k) := by rfl

@[simp, grind =] theorem isKCell_iff {A B : Type*} {k : ℕ} {C : Finset (A × B)} :
    IsKCell k C ↔ IsDisjointVertexCell C ∧ C.card = k := by rfl

/-- A product substructure `(A, B, P)` on finite sets `A` and `B`: a finite collection of
nonempty pairwise-disjoint subsets of `A × B` each satisfying `IsDisjointVertexCell`. -/
@[ext] structure ProductSubstructure (A B : Type*) [Fintype A] [Fintype B] where
  /-- Collection of cells forming a subpartition of `A × B`. -/
  cells : Finset (Finset (A × B))
  /-- Cells are pairwise disjoint subsets of `A × B`. -/
  pairwiseDisjoint : (cells : Set (Finset (A × B))).PairwiseDisjoint id
  /-- Every cell is nonempty. -/
  nonempty_of_mem : ∀ ⦃C⦄, C ∈ cells → C.Nonempty
  /-- Every cell satisfies `IsDisjointVertexCell`. -/
  disjointVertex : ∀ ⦃C⦄, C ∈ cells → IsDisjointVertexCell C

namespace ProductSubstructure
section Basic
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Partial order on `ProductSubstructure A B` by subset inclusion of cell collections. -/
instance instPartialOrder : PartialOrder (ProductSubstructure A B) :=
  PartialOrder.lift ProductSubstructure.cells fun _ _ ↦ ProductSubstructure.ext

@[simp, grind =] theorem le_iff_cells_subset {P₁ P₂ : ProductSubstructure A B} :
    P₁ ≤ P₂ ↔ P₁.cells ⊆ P₂.cells := by rfl

/-- Empty product substructure `⊥` with `cells = ∅`. -/
instance instOrderBot : OrderBot (ProductSubstructure A B) where
  bot := ⟨∅, by simp, by simp, by simp⟩
  bot_le _ := Finset.empty_subset _

@[simp, grind =] theorem cells_bot : (⊥ : ProductSubstructure A B).cells = ∅ := by rfl

/-- Default empty product substructure `⊥`. -/
instance instInhabited : Inhabited (ProductSubstructure A B) := ⟨⊥⟩

/-- Two cells of `P` sharing a vertical edge are equal. -/
theorem eq_of_mem_cells_of_mem {P : ProductSubstructure A B} {C₁ C₂ : Finset (A × B)} {e : A × B}
    (hC₁ : C₁ ∈ P.cells) (hC₂ : C₂ ∈ P.cells) (he₁ : e ∈ C₁) (he₂ : e ∈ C₂) : C₁ = C₂ := by
  classical by_contra hne; exact Finset.disjoint_left.mp (P.pairwiseDisjoint hC₁ hC₂ hne) he₁ he₂

/-- Every cell of `P` has cardinality at most `Fintype.card A`. -/
theorem card_cell_le_card_left {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) : C.card ≤ Fintype.card A := by
  classical
  have hinj : Set.InjOn Prod.fst (C : Set (A × B)) := fun _ h1 _ h2 heq ↦
    by_contra fun hne ↦ (P.disjointVertex hC h1 h2 hne).1 heq
  simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_univ (C.image Prod.fst)

/-- Every cell of `P` has cardinality at most `Fintype.card B`. -/
theorem card_cell_le_card_right {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) : C.card ≤ Fintype.card B := by
  classical
  have hinj : Set.InjOn Prod.snd (C : Set (A × B)) := fun _ h1 _ h2 heq ↦
    by_contra fun hne ↦ (P.disjointVertex hC h1 h2 hne).2 heq
  simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_univ (C.image Prod.snd)

/-- Full partition predicate: every vertical edge in `A × B` lies in a cell of `P`. -/
@[expose] def IsFullPartition (P : ProductSubstructure A B) : Prop :=
  ∀ e : A × B, ∃ C ∈ P.cells, e ∈ C

lemma isFullPartition_def (P : ProductSubstructure A B) :
    P.IsFullPartition = ∀ e : A × B, ∃ C ∈ P.cells, e ∈ C := by rfl

@[simp, grind =] theorem isFullPartition_iff {P : ProductSubstructure A B} :
    P.IsFullPartition ↔ ∀ e : A × B, ∃ C ∈ P.cells, e ∈ C := by rfl

/-- Even product substructure predicate: every cell of `P` is a `2`-cell. -/
@[expose] def IsEven (P : ProductSubstructure A B) : Prop := ∀ C ∈ P.cells, C.card = 2

lemma isEven_def (P : ProductSubstructure A B) : P.IsEven = ∀ C ∈ P.cells, C.card = 2 := by rfl

@[simp, grind =] theorem isEven_iff {P : ProductSubstructure A B} :
    P.IsEven ↔ ∀ C ∈ P.cells, C.card = 2 := by rfl

/-- `IsEven` is downward closed under `P₁ ≤ P₂`. -/
theorem IsEven.mono {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) (h : P₂.IsEven) :
    P₁.IsEven := fun C hC ↦ h C (hle hC)

/-- Odd product substructure predicate: one `1`-cell and all remaining cells `2`-cells. -/
@[expose] def IsOdd (P : ProductSubstructure A B) : Prop :=
  (∃! C, C ∈ P.cells ∧ C.card = 1) ∧ ∀ C ∈ P.cells, C.card = 1 ∨ C.card = 2

lemma isOdd_def (P : ProductSubstructure A B) :
    P.IsOdd =
      ((∃! C, C ∈ P.cells ∧ C.card = 1) ∧ ∀ C ∈ P.cells, C.card = 1 ∨ C.card = 2) := by rfl

@[simp, grind =] theorem isOdd_iff {P : ProductSubstructure A B} :
    P.IsOdd ↔ (∃! C, C ∈ P.cells ∧ C.card = 1) ∧ ∀ C ∈ P.cells, C.card = 1 ∨ C.card = 2 := by rfl

/-- Disjunction `P.IsEven ∨ P.IsOdd`. -/
def IsEvenOrOdd (P : ProductSubstructure A B) : Prop := P.IsEven ∨ P.IsOdd

lemma isEvenOrOdd_def (P : ProductSubstructure A B) :
    P.IsEvenOrOdd = (P.IsEven ∨ P.IsOdd) := by rfl

@[simp, grind =] theorem isEvenOrOdd_iff {P : ProductSubstructure A B} :
    P.IsEvenOrOdd ↔ P.IsEven ∨ P.IsOdd := by rfl

private lemma sum_card_cells_eq_card_mul {P : ProductSubstructure A B} (hfull : P.IsFullPartition) :
    ∑ C ∈ P.cells, C.card = Fintype.card A * Fintype.card B := by
  classical
  have hbi : P.cells.biUnion id = (Finset.univ : Finset (A × B)) := by ext e; simp [hfull e]
  have hcard := Finset.card_biUnion P.pairwiseDisjoint
  rw [hbi, Finset.card_univ, Fintype.card_prod] at hcard; exact hcard.symm

/-- For an even full partition, `|A| * |B| = 2 * |P.cells|`. -/
theorem card_mul_eq_two_mul_card_cells {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (heven : P.IsEven) :
    Fintype.card A * Fintype.card B = 2 * P.cells.card := by
  rw [← sum_card_cells_eq_card_mul hfull, Finset.sum_congr rfl heven, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- Every odd product substructure has at least one cell. -/
theorem one_le_card_cells_of_isOdd {P : ProductSubstructure A B} (hodd : P.IsOdd) :
    1 ≤ P.cells.card := by
  obtain ⟨⟨C₀, ⟨hC₀, _⟩, _⟩, _⟩ := hodd; exact Finset.one_le_card.mpr ⟨C₀, hC₀⟩

/-- For an odd full partition, `|A| * |B| + 1 = 2 * |P.cells|`. -/
theorem card_mul_add_one_eq_two_mul_card_cells {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (hodd : P.IsOdd) :
    Fintype.card A * Fintype.card B + 1 = 2 * P.cells.card := by
  classical
  obtain ⟨⟨C₀, ⟨hC₀, hcard₀⟩, huniq⟩, hcards⟩ := hodd
  have herase : ∀ C ∈ P.cells.erase C₀, C.card = 2 := fun C hC ↦
    let ⟨hne, hmem⟩ := Finset.mem_erase.mp hC
    (hcards C hmem).resolve_left fun h1 ↦ hne (huniq C ⟨hmem, h1⟩)
  have hsum := sum_card_cells_eq_card_mul hfull
  rw [← Finset.add_sum_erase _ _ hC₀, hcard₀, Finset.sum_congr rfl herase, Finset.sum_const,
    smul_eq_mul] at hsum
  have hce := Finset.card_erase_add_one hC₀; omega

private lemma not_full_evenOrOdd_of_cells_le_one {P : ProductSubstructure A B}
    (hle1 : ∀ C ∈ P.cells, C.card ≤ 1) (hprod : 2 ≤ Fintype.card A * Fintype.card B) :
    ¬ (P.IsFullPartition ∧ P.IsEvenOrOdd) := by
  classical
  rintro ⟨hfull, heven | ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩⟩
  · have hmul := card_mul_eq_two_mul_card_cells hfull heven
    obtain ⟨C, hC⟩ : P.cells.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hle1 C hC; have h2 := heven C hC; omega
  · have hmul := card_mul_add_one_eq_two_mul_card_cells hfull ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩
    obtain ⟨C₁, hC₁⟩ := Finset.sdiff_nonempty_of_card_lt_card (s := {C₀}) (t := P.cells)
      (by simp; omega)
    rcases Finset.mem_sdiff.mp hC₁ with ⟨hmem₁, hnot₀⟩
    have h2 : C₁.card = 2 := (hcards C₁ hmem₁).resolve_left fun hc1 ↦
      Finset.notMem_singleton.mp hnot₀ (huniq C₁ ⟨hmem₁, hc1⟩)
    have h1 := hle1 C₁ hmem₁; omega

/-- No full even-or-odd product structure exists when `|A| = 1` and `2 ≤ |B|`. -/
theorem not_isFullPartition_and_isEvenOrOdd_of_card_left_eq_one
    (hA : Fintype.card A = 1) (hB : 2 ≤ Fintype.card B) (P : ProductSubstructure A B) :
    ¬ (P.IsFullPartition ∧ P.IsEvenOrOdd) :=
  not_full_evenOrOdd_of_cells_le_one (fun _ hC ↦ hA ▸ P.card_cell_le_card_left hC)
    (by rw [hA, one_mul]; exact hB)

/-- No full even-or-odd product structure exists when `2 ≤ |A|` and `|B| = 1`. -/
theorem not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one
    (hA : 2 ≤ Fintype.card A) (hB : Fintype.card B = 1) (P : ProductSubstructure A B) :
    ¬ (P.IsFullPartition ∧ P.IsEvenOrOdd) :=
  not_full_evenOrOdd_of_cells_le_one (fun _ hC ↦ hB ▸ P.card_cell_le_card_right hC)
    (by rw [hB, mul_one]; exact hA)

/-- Undirected horizontal simple graph on `A`: `a` and `a'` are adjacent when paired in a `2`-cell
of `P`. -/
@[expose] def undirHorizGraphA (P : ProductSubstructure A B) : SimpleGraph A where
  Adj a a' :=
    ∃ b b' : B, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C ∧ (a', b') ∈ C ∧ (a, b) ≠ (a', b')
  symm := ⟨fun _ _ ⟨b, b', C, hC, hc, h1, h2, hne⟩ ↦ ⟨b', b, C, hC, hc, h2, h1, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, hC, _, h1, h2, hne⟩ ↦ (P.disjointVertex hC h1 h2 hne).1 rfl⟩

@[simp, grind =] theorem undirHorizGraphA_adj (P : ProductSubstructure A B) (a a' : A) :
    P.undirHorizGraphA.Adj a a' ↔
      ∃ b b' : B, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C ∧ (a', b') ∈ C ∧ (a, b) ≠ (a', b') := by
  rfl

/-- Undirected horizontal simple graph on `B`: `b` and `b'` are adjacent when paired in a `2`-cell
of `P`. -/
@[expose] def undirHorizGraphB (P : ProductSubstructure A B) : SimpleGraph B where
  Adj b b' :=
    ∃ a a' : A, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C ∧ (a', b') ∈ C ∧ (a, b) ≠ (a', b')
  symm := ⟨fun _ _ ⟨a, a', C, hC, hc, h1, h2, hne⟩ ↦ ⟨a', a, C, hC, hc, h2, h1, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, hC, _, h1, h2, hne⟩ ↦ (P.disjointVertex hC h1 h2 hne).2 rfl⟩

@[simp, grind =] theorem undirHorizGraphB_adj (P : ProductSubstructure A B) (b b' : B) :
    P.undirHorizGraphB.Adj b b' ↔
      ∃ a a' : A, ∃ C ∈ P.cells, C.card = 2 ∧ (a, b) ∈ C ∧ (a', b') ∈ C ∧ (a, b) ≠ (a', b') := by
  rfl

@[simp] theorem undirHorizGraphA_bot : (⊥ : ProductSubstructure A B).undirHorizGraphA = ⊥ := by
  ext a a'; simp

@[simp] theorem undirHorizGraphB_bot : (⊥ : ProductSubstructure A B).undirHorizGraphB = ⊥ := by
  ext b b'; simp

/-- Monotonicity of `undirHorizGraphA` under `P₁ ≤ P₂`. -/
theorem undirHorizGraphA_mono {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) :
    P₁.undirHorizGraphA ≤ P₂.undirHorizGraphA :=
  fun _ _ ⟨b, b', C, hC, hc, h1, h2, hne⟩ ↦ ⟨b, b', C, hle hC, hc, h1, h2, hne⟩

/-- Monotonicity of `undirHorizGraphB` under `P₁ ≤ P₂`. -/
theorem undirHorizGraphB_mono {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂) :
    P₁.undirHorizGraphB ≤ P₂.undirHorizGraphB :=
  fun _ _ ⟨a, a', C, hC, hc, h1, h2, hne⟩ ↦ ⟨a, a', C, hle hC, hc, h1, h2, hne⟩

/-- Disjoint-sum type of undirected horizontal edges of `P` on `A` and `B`. -/
abbrev HorizEdge (P : ProductSubstructure A B) : Type _ :=
  {e : Sym2 A // e ∈ P.undirHorizGraphA.edgeSet} ⊕ {e : Sym2 B // e ∈ P.undirHorizGraphB.edgeSet}

/-- Finite type instance on `P.HorizEdge`. -/
noncomputable instance instFintypeHorizEdge (P : ProductSubstructure A B) :
    Fintype P.HorizEdge := by
  classical exact inferInstanceAs
    (Fintype ({e // e ∈ P.undirHorizGraphA.edgeSet} ⊕ {e // e ∈ P.undirHorizGraphB.edgeSet}))

/-- An orientation of `P` consists of digraph orientations of `undirHorizGraphA` and
`undirHorizGraphB` compatible across every `2`-cell of `P`. -/
@[ext] structure Orientation (P : ProductSubstructure A B) where
  /-- Oriented horizontal digraph on `A`. -/
  horizA : Digraph A
  /-- Oriented horizontal digraph on `B`. -/
  horizB : Digraph B
  /-- `horizA` is an orientation of `P.undirHorizGraphA`. -/
  isOrientationA : horizA.IsOrientationOf P.undirHorizGraphA
  /-- `horizB` is an orientation of `P.undirHorizGraphB`. -/
  isOrientationB : horizB.IsOrientationOf P.undirHorizGraphB
  /-- Compatibility of edge orientations across every `2`-cell of `P`. -/
  compat : ∀ ⦃C⦄, C ∈ P.cells → C.card = 2 → ∀ ⦃a a' : A⦄ ⦃b b' : B⦄,
    (a, b) ∈ C → (a', b') ∈ C → (a, b) ≠ (a', b') →
      (horizA.Adj a a' ∧ horizB.Adj b b') ∨ (horizA.Adj a' a ∧ horizB.Adj b' b)

/-- Functional orientation predicate on `P.HorizEdge → (A × A) ⊕ (B × B)` choosing an ordered
endpoint pair for each undirected horizontal edge compatibly with all `2`-cells. -/
def IsOrientationFn (P : ProductSubstructure A B)
    (f : P.HorizEdge → (A × A) ⊕ (B × B)) : Prop :=
  (∀ ⦃a a' : A⦄ (h : P.undirHorizGraphA.Adj a a'),
    f (Sum.inl ⟨s(a, a'), h⟩) = Sum.inl (a, a') ∨ f (Sum.inl ⟨s(a, a'), h⟩) = Sum.inl (a', a)) ∧
  (∀ ⦃b b' : B⦄ (h : P.undirHorizGraphB.Adj b b'),
    f (Sum.inr ⟨s(b, b'), h⟩) = Sum.inr (b, b') ∨ f (Sum.inr ⟨s(b, b'), h⟩) = Sum.inr (b', b)) ∧
  ∀ ⦃C⦄ (hC : C ∈ P.cells) (hc : C.card = 2) ⦃a a' : A⦄ ⦃b b' : B⦄
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')),
    (f (Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩) = Sum.inl (a, a') ∧
      f (Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) = Sum.inr (b, b')) ∨
    (f (Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩) = Sum.inl (a', a) ∧
      f (Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩) = Sum.inr (b', b))

/-- Bijection between `P.Orientation` and functional orientations `{f // P.IsOrientationFn f}`. -/
noncomputable def orientationEquivFn (P : ProductSubstructure A B) :
    P.Orientation ≃ {f : P.HorizEdge → (A × A) ⊕ (B × B) // P.IsOrientationFn f} := by
  let eA := orientationEquivEdgeFn P.undirHorizGraphA
  let eB := orientationEquivEdgeFn P.undirHorizGraphB
  have hiffA (O : P.Orientation) {a a' : A} (h : P.undirHorizGraphA.Adj a a') :
      (eA ⟨O.horizA, O.isOrientationA⟩).1 ⟨s(a, a'), h⟩ = (a, a') ↔ O.horizA.Adj a a' := by
    have heq : (eA.symm (eA ⟨O.horizA, O.isOrientationA⟩)).1 = O.horizA :=
      congrArg Subtype.val (eA.left_inv ⟨O.horizA, O.isOrientationA⟩)
    conv_rhs => rw [← heq]
    exact ⟨fun hx ↦ ⟨h, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  have hiffB (O : P.Orientation) {b b' : B} (h : P.undirHorizGraphB.Adj b b') :
      (eB ⟨O.horizB, O.isOrientationB⟩).1 ⟨s(b, b'), h⟩ = (b, b') ↔ O.horizB.Adj b b' := by
    have heq : (eB.symm (eB ⟨O.horizB, O.isOrientationB⟩)).1 = O.horizB :=
      congrArg Subtype.val (eB.left_inv ⟨O.horizB, O.isOrientationB⟩)
    conv_rhs => rw [← heq]
    exact ⟨fun hx ↦ ⟨h, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  refine
    { toFun := fun O ↦
        let gA := eA ⟨O.horizA, O.isOrientationA⟩
        let gB := eB ⟨O.horizB, O.isOrientationB⟩
        ⟨Sum.map gA.1 gB.1, fun _ _ h ↦ (gA.2 h).imp (congrArg Sum.inl) (congrArg Sum.inl),
          fun _ _ h ↦ (gB.2 h).imp (congrArg Sum.inr) (congrArg Sum.inr),
          fun C hC hc a a' b b' h1 h2 hne ↦ by
            have ha := (⟨b, b', C, hC, hc, h1, h2, hne⟩ : P.undirHorizGraphA.Adj a a')
            have hb := (⟨a, a', C, hC, hc, h1, h2, hne⟩ : P.undirHorizGraphB.Adj b b')
            rcases O.compat hC hc h1 h2 hne with ⟨da, db⟩ | ⟨da', db'⟩
            · exact .inl ⟨congrArg Sum.inl ((hiffA O ha).mpr da),
                congrArg Sum.inr ((hiffB O hb).mpr db)⟩
            · exact .inr ⟨congrArg Sum.inl ((gA.2 ha).resolve_left fun hx ↦
                O.isOrientationA.isOriented.not_adj_symm da' ((hiffA O ha).mp hx)),
                congrArg Sum.inr ((gB.2 hb).resolve_left fun hx ↦
                  O.isOrientationB.isOriented.not_adj_symm db' ((hiffB O hb).mp hx))⟩⟩
      invFun := fun ⟨f, hf⟩ ↦
        let gA : {e // e ∈ P.undirHorizGraphA.edgeSet} → A × A := fun e ↦
          match f (Sum.inl e) with | Sum.inl p => p | Sum.inr _ => Quot.out e.1
        let gB : {e // e ∈ P.undirHorizGraphB.edgeSet} → B × B := fun e ↦
          match f (Sum.inr e) with | Sum.inr q => q | Sum.inl _ => Quot.out e.1
        have hgA : ∀ ⦃a a' : A⦄ (h : P.undirHorizGraphA.Adj a a'),
            gA ⟨s(a, a'), h⟩ = (a, a') ∨ gA ⟨s(a, a'), h⟩ = (a', a) := fun _ _ h ↦ by
          dsimp only [gA]; rcases hf.1 h with hfa | hfa'
          exacts [.inl (by simp [hfa]), .inr (by simp [hfa'])]
        have hgB : ∀ ⦃b b' : B⦄ (h : P.undirHorizGraphB.Adj b b'),
            gB ⟨s(b, b'), h⟩ = (b, b') ∨ gB ⟨s(b, b'), h⟩ = (b', b) := fun _ _ h ↦ by
          dsimp only [gB]; rcases hf.2.1 h with hfb | hfb'
          exacts [.inl (by simp [hfb]), .inr (by simp [hfb'])]
        let dA := eA.symm ⟨gA, hgA⟩; let dB := eB.symm ⟨gB, hgB⟩
        { horizA := dA.1, horizB := dB.1, isOrientationA := dA.2, isOrientationB := dB.2
          compat := fun C hC hc a a' b b' h1 h2 hne ↦ (hf.2.2 hC hc h1 h2 hne).imp
            (fun ⟨hfa, hfb⟩ ↦ ⟨⟨⟨b, b', C, hC, hc, h1, h2, hne⟩, by dsimp [gA]; rw [hfa]⟩,
              ⟨⟨a, a', C, hC, hc, h1, h2, hne⟩, by dsimp [gB]; rw [hfb]⟩⟩)
            fun ⟨hfa', hfb'⟩ ↦ by
              have ha' : P.undirHorizGraphA.Adj a' a := ⟨b', b, C, hC, hc, h2, h1, hne.symm⟩
              have hb' : P.undirHorizGraphB.Adj b' b := ⟨a', a, C, hC, hc, h2, h1, hne.symm⟩
              have eqA : (⟨s(a', a), ha'⟩ : {e // e ∈ P.undirHorizGraphA.edgeSet}) =
                  ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩ := Subtype.ext Sym2.eq_swap
              have eqB : (⟨s(b', b), hb'⟩ : {e // e ∈ P.undirHorizGraphB.edgeSet}) =
                  ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩ := Subtype.ext Sym2.eq_swap
              exact ⟨⟨ha', by dsimp [gA]; rw [eqA, hfa']⟩, ⟨hb', by dsimp [gB]; rw [eqB, hfb']⟩⟩ }
      left_inv := fun O ↦ Orientation.ext
        (congrArg Subtype.val (eA.left_inv ⟨O.horizA, O.isOrientationA⟩))
        (congrArg Subtype.val (eB.left_inv ⟨O.horizB, O.isOrientationB⟩))
      right_inv := fun ⟨f, hf⟩ ↦ Subtype.ext (by
        funext e; dsimp only [Sum.map]; rw [eA.apply_symm_apply, eB.apply_symm_apply]
        rcases e with ⟨e₁, he₁⟩ | ⟨e₂, he₂⟩
        · induction e₁ using Sym2.ind with | h a a' =>
          rcases hf.1 he₁ with hfa | hfa'; exacts [by simp [hfa], by simp [hfa']]
        · induction e₂ using Sym2.ind with | h b b' =>
          rcases hf.2.1 he₂ with hfb | hfb'; exacts [by simp [hfb], by simp [hfb']]) }

/-- Orientability predicate on a product substructure `P`: existence of a compatible orientation. -/
@[expose] def IsOrientable (P : ProductSubstructure A B) : Prop := Nonempty P.Orientation

lemma isOrientable_def (P : ProductSubstructure A B) :
    P.IsOrientable = Nonempty P.Orientation := by rfl

@[simp, grind =] theorem isOrientable_iff {P : ProductSubstructure A B} :
    P.IsOrientable ↔ Nonempty P.Orientation := by rfl

/-- Canonical empty orientation on the empty product substructure `⊥`. -/
def botOrientation : (⊥ : ProductSubstructure A B).Orientation where
  horizA := ⊥
  horizB := ⊥
  isOrientationA := by rw [undirHorizGraphA_bot]; exact Digraph.isOrientationOf_bot_iff.mpr rfl
  isOrientationB := by rw [undirHorizGraphB_bot]; exact Digraph.isOrientationOf_bot_iff.mpr rfl
  compat _ hC := by simp at hC

@[simp, grind =] theorem botOrientation_horizA :
    (botOrientation : (⊥ : ProductSubstructure A B).Orientation).horizA = ⊥ := by rfl

@[simp, grind =] theorem botOrientation_horizB :
    (botOrientation : (⊥ : ProductSubstructure A B).Orientation).horizB = ⊥ := by rfl

/-- The empty product substructure `⊥` is orientable. -/
theorem isOrientable_bot : (⊥ : ProductSubstructure A B).IsOrientable := ⟨botOrientation⟩

/-- Restrict an orientation of `P₂` to `P₁ ≤ P₂`. -/
@[expose] def Orientation.restrict {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O : P₂.Orientation) : P₁.Orientation where
  horizA := O.horizA ⊓ P₁.undirHorizGraphA.toDigraph
  horizB := O.horizB ⊓ P₁.undirHorizGraphB.toDigraph
  isOrientationA := isOrientationOf_inf_toDigraph O.isOrientationA (undirHorizGraphA_mono hle)
  isOrientationB := isOrientationOf_inf_toDigraph O.isOrientationB (undirHorizGraphB_mono hle)
  compat C hC hc a a' b b' h1 h2 hne :=
    (O.compat (hle hC) hc h1 h2 hne).imp
      (fun ⟨ha, hb⟩ ↦ ⟨⟨ha, ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩,
        ⟨hb, ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩⟩)
      (fun ⟨ha', hb'⟩ ↦ ⟨⟨ha', ⟨b', b, C, hC, hc, h2, h1, hne.symm⟩⟩,
        ⟨hb', ⟨a', a, C, hC, hc, h2, h1, hne.symm⟩⟩⟩)

@[simp] theorem Orientation.restrict_horizA_le {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O : P₂.Orientation) : (O.restrict hle).horizA ≤ O.horizA := inf_le_left

@[simp] theorem Orientation.restrict_horizB_le {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (O : P₂.Orientation) : (O.restrict hle).horizB ≤ O.horizB := inf_le_left

/-- Orientability is downward closed under `P₁ ≤ P₂`. -/
theorem IsOrientable.mono {P₁ P₂ : ProductSubstructure A B} (hle : P₁ ≤ P₂)
    (h : P₂.IsOrientable) : P₁.IsOrientable := h.map (Orientation.restrict hle)

/-- No full even-or-odd product structure on finite sets with `|A| = 2` and `|B| = 2` is
orientable. -/
theorem not_isOrientable_of_card_eq_two (hA : Fintype.card A = 2) (hB : Fintype.card B = 2)
    (P : ProductSubstructure A B) (hfull : P.IsFullPartition) (heo : P.IsEvenOrOdd) :
    ¬ P.IsOrientable := by
  classical
  rintro ⟨O⟩
  have heven : P.IsEven := heo.resolve_right fun ho ↦ by
    have hm := card_mul_add_one_eq_two_mul_card_cells hfull ho; rw [hA, hB] at hm; omega
  obtain ⟨a₁, a₂, ha_ne, ha_univ⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hA)
  obtain ⟨b₁, b₂, hb_ne, hb_univ⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hB)
  have hmemA (a : A) : a = a₁ ∨ a = a₂ := by simpa [ha_univ] using Finset.mem_univ a
  have hmemB (b : B) : b = b₁ ∨ b = b₂ := by simpa [hb_univ] using Finset.mem_univ b
  have hpair {b b' : B} (C : Finset (A × B)) (hC : C ∈ P.cells) (h1 : (a₁, b) ∈ C)
      (hB' : ∀ x : B, x ≠ b → x = b') : (a₂, b') ∈ C := by
    obtain ⟨e₁, e₂, he_ne, hC_eq⟩ := Finset.card_eq_two.mp (heven C hC)
    have hex : ∃ e ∈ C, e ≠ (a₁, b) := by
      rw [hC_eq]; rcases eq_or_ne e₁ (a₁, b) with rfl | hne
      exacts [⟨e₂, by simp, he_ne.symm⟩, ⟨e₁, by simp, hne⟩]
    obtain ⟨⟨a', b''⟩, hmem', hne'⟩ := hex
    have hdisj := P.disjointVertex hC h1 hmem' hne'.symm
    rwa [(hmemA a').resolve_left hdisj.1.symm, hB' b'' hdisj.2.symm] at hmem'
  obtain ⟨C₁, hC₁, h11⟩ := hfull (a₁, b₁); obtain ⟨C₂, hC₂, h12⟩ := hfull (a₁, b₂)
  have h22 := hpair C₁ hC₁ h11 fun x hx ↦ (hmemB x).resolve_left hx
  have h21 := hpair C₂ hC₂ h12 fun x hx ↦ (hmemB x).resolve_right hx
  have hne₁ : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ ha_ne (congrArg Prod.fst h)
  have hne₂ : (a₁, b₂) ≠ (a₂, b₁) := fun h ↦ ha_ne (congrArg Prod.fst h)
  rcases O.compat hC₁ (heven C₁ hC₁) h11 h22 hne₁ with ⟨ha12, hb12⟩ | ⟨ha21, hb21⟩ <;>
    rcases O.compat hC₂ (heven C₂ hC₂) h12 h21 hne₂ with ⟨ha12', hb21'⟩ | ⟨ha21', hb12'⟩
  exacts [O.isOrientationB.isOriented.not_adj_symm hb12 hb21',
    O.isOrientationA.isOriented.not_adj_symm ha12 ha21',
    O.isOrientationA.isOriented.not_adj_symm ha21 ha12',
    O.isOrientationB.isOriented.not_adj_symm hb21 hb12']

/-- Combined horizontal digraph `digraphDisjUnion O.horizA O.horizB` on `A ⊕ B`. -/
def Orientation.horizAB {P : ProductSubstructure A B} (O : P.Orientation) : Digraph (A ⊕ B) :=
  digraphDisjUnion O.horizA O.horizB

lemma Orientation.horizAB_def {P : ProductSubstructure A B} (O : P.Orientation) :
    O.horizAB = digraphDisjUnion O.horizA O.horizB := by rfl

/-- `O.horizAB` is an oriented (loopless, asymmetric) digraph with no antiparallel arcs. -/
theorem Orientation.isOriented_horizAB {P : ProductSubstructure A B} (O : P.Orientation) :
    O.horizAB.IsOriented := by
  rintro (a₁ | b₁) (a₂ | b₂) h₁ h₂
  exacts [O.isOrientationA.isOriented.not_adj_symm h₁ h₂, h₁, h₁,
    O.isOrientationB.isOriented.not_adj_symm h₁ h₂]

/-- Underlying extended girth of `O.horizAB` equals the minimum of `P.undirHorizGraphA.egirth` and
`P.undirHorizGraphB.egirth`. -/
@[simp] theorem Orientation.ugirth_horizAB {P : ProductSubstructure A B} (O : P.Orientation) :
    ugirth O.horizAB = min P.undirHorizGraphA.egirth P.undirHorizGraphB.egirth := by
  rw [horizAB_def, ugirth_digraphDisjUnion, ugirth_eq_of_isOrientationOf O.isOrientationA,
    ugirth_eq_of_isOrientationOf O.isOrientationB]

/-- Set `E(P)` of vertical edges `(a, b) ∈ A × B` covered by the cells of `P`. -/
def vertEdges (P : ProductSubstructure A B) : Set (A × B) := {e | ∃ C ∈ P.cells, e ∈ C}

lemma vertEdges_def (P : ProductSubstructure A B) :
    P.vertEdges = {e | ∃ C ∈ P.cells, e ∈ C} := by rfl

@[simp, grind =] theorem mem_vertEdges_iff {P : ProductSubstructure A B} {e : A × B} :
    e ∈ P.vertEdges ↔ ∃ C ∈ P.cells, e ∈ C := by rfl

/-- Taiko product digraph on `A ⊕ B` combining horizontal arcs from `O.horizA` and `O.horizB` with
vertical edges `(a, b) ∈ P.vertEdges`. -/
def Orientation.taiko {P : ProductSubstructure A B} (O : P.Orientation) : Digraph (A ⊕ B) where
  Adj
    | Sum.inl a, Sum.inl a' => O.horizA.Adj a a'
    | Sum.inr b, Sum.inr b' => O.horizB.Adj b b'
    | Sum.inl a, Sum.inr b => (a, b) ∈ P.vertEdges
    | Sum.inr _, Sum.inl _ => False

@[simp, grind =] theorem Orientation.taiko_adj_inl_inl {P : ProductSubstructure A B}
    (O : P.Orientation) (a a' : A) : O.taiko.Adj (Sum.inl a) (Sum.inl a') ↔ O.horizA.Adj a a' := by
  rfl

@[simp, grind =] theorem Orientation.taiko_adj_inr_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (b b' : B) : O.taiko.Adj (Sum.inr b) (Sum.inr b') ↔ O.horizB.Adj b b' := by
  rfl

@[simp, grind =] theorem Orientation.taiko_adj_inl_inr {P : ProductSubstructure A B}
    (O : P.Orientation) (a : A) (b : B) :
    O.taiko.Adj (Sum.inl a) (Sum.inr b) ↔ (a, b) ∈ P.vertEdges := by rfl

@[simp] theorem Orientation.taiko_adj_inr_inl {P : ProductSubstructure A B} (O : P.Orientation)
    (b : B) (a : A) : ¬ O.taiko.Adj (Sum.inr b) (Sum.inl a) := id

end Basic
end ProductSubstructure

private lemma pairwiseDisjoint_pair {α : Type*} {C₁ C₂ : Finset α}
    (hdisj : Disjoint C₁ C₂) : ({C₁, C₂} : Set (Finset α)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  exacts [(hne rfl).elim, hdisj, hdisj.symm, (hne rfl).elim]

/-- Concrete two-cell product substructure `{{(0, 0), (1, 1)}, {(0, 1), (1, 2)}}` on
`Fin 3 × Fin 4` illustrating horizontal edge sets. -/
def exampleHorizEdges : ProductSubstructure (Fin 3) (Fin 4) where
  cells := {{(0, 0), (1, 1)}, {(0, 1), (1, 2)}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using pairwiseDisjoint_pair (by decide)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC <;> [simp; simp [Finset.mem_singleton.mp hC]]
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]; rcases Finset.mem_insert.mp hC with rfl | hC
    · decide
    · rw [Finset.mem_singleton.mp hC]; decide

/-- Horizontal edge set on `A = Fin 3` for `exampleHorizEdges`. -/
theorem edgeSet_undirHorizGraphA_exampleHorizEdges :
    exampleHorizEdges.undirHorizGraphA.edgeSet = {s((0 : Fin 3), 1)} := by
  ext e; induction e using Sym2.ind with | h a a' =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff,
    ProductSubstructure.undirHorizGraphA_adj, exampleHorizEdges, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  decide +revert

/-- Horizontal edge set on `B = Fin 4` for `exampleHorizEdges`. -/
theorem edgeSet_undirHorizGraphB_exampleHorizEdges :
    exampleHorizEdges.undirHorizGraphB.edgeSet = {s((0 : Fin 4), 1), s(1, 2)} := by
  ext e; induction e using Sym2.ind with | h b b' =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff,
    ProductSubstructure.undirHorizGraphB_adj, exampleHorizEdges, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  decide +revert

/-- Concrete `2 × 2` full even partition `{{(0, 0), (1, 1)}, {(0, 1), (1, 0)}}` on `Fin 2 × Fin 2`
witnessing failure of orientability. -/
def example2x2Unorientable : ProductSubstructure (Fin 2) (Fin 2) where
  cells := {{(0, 0), (1, 1)}, {(0, 1), (1, 0)}}
  pairwiseDisjoint := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using pairwiseDisjoint_pair (by decide)
  nonempty_of_mem C hC := by
    rcases Finset.mem_insert.mp hC with rfl | hC <;> [simp; simp [Finset.mem_singleton.mp hC]]
  disjointVertex C hC := by
    rw [isDisjointVertexCell_iff]; rcases Finset.mem_insert.mp hC with rfl | hC
    · decide
    · rw [Finset.mem_singleton.mp hC]; decide

/-- `example2x2Unorientable` is not orientable. -/
theorem not_isOrientable_example2x2Unorientable : ¬ example2x2Unorientable.IsOrientable := by
  refine example2x2Unorientable.not_isOrientable_of_card_eq_two (Fintype.card_fin 2)
    (Fintype.card_fin 2) ?_ (.inl ?_)
  · rw [ProductSubstructure.isFullPartition_iff]
    intro e; simp only [example2x2Unorientable, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]; revert e; decide
  · rw [ProductSubstructure.isEven_iff]
    intro C hC; simp only [example2x2Unorientable, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> decide

end Papers.arxiv_2501_07646
