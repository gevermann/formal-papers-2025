module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Set-Coloring Ramsey Numbers: Definitions, Chromatic Bridges, and Monotonicity

This module formalizes under standard Lean axioms the foundational definitions, introductory
identities, and monotonicity laws for set-coloring Ramsey numbers of graphs from Sections 1 and 3
of Mengya He and Yaping Mao, *On the set-coloring Ramsey numbers of graphs* (`arXiv:2505.20652v1`):

1. **`(r, s)`-edge-colorings and monochromatic subgraphs**: the `s`-subset palette `ColorPalette`,
   set-valued edge labelings `SetEdgeColoring`, per-color graphs `colorGraph`, monochromatic copy
   characterizations, degree and edge-count double-counting identities, and constant colorings.
2. **Set-coloring Ramsey numbers**: the arrow predicate `IsSetEdgeRamsey` together with
   `setRamseyNumber`, `diagSetRamseyNumber`, and `cliqueSetRamseyNumber`, their finiteness and
   threshold characterizations via `SimpleGraph.edgeRamseyNumber`, and vertex-cardinality bounds.
3. **Chromatic Ramsey numbers and introductory comparisons**: `atMostColorsRamseyNumber`
   ($\mathrm{R}_s^r(H)$) and `avoidingRamseyNumber` ($\mathrm{R}_{r-1}^r(G_1, \ldots, G_r)$),
   together with the specializations at $s = 1$ and $s = r - 1$.
4. **Monotonicity laws for diagonal set-coloring Ramsey numbers**: the inequalities in $(r, s)$ for
   $\mathrm{R}_{r,s}(G)$ and comparison with $\mathrm{R}_{r,1}(G) = \mathrm{R}_r(G)$.

## Main declarations

- `Papers.arxiv_2505_20652.ColorPalette`, `Papers.arxiv_2505_20652.SetEdgeColoring`,
  `Papers.arxiv_2505_20652.colorGraph`: `(r, s)`-colorings and monochromatic color graphs.
- `Papers.arxiv_2505_20652.sum_degree_colorGraph`,
  `Papers.arxiv_2505_20652.sum_card_edgeFinset_colorGraph`: degree and edge double-counting.
- `Papers.arxiv_2505_20652.IsSetEdgeRamsey`, `Papers.arxiv_2505_20652.setRamseyNumber`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber`,
  `Papers.arxiv_2505_20652.cliqueSetRamseyNumber`: set-coloring Ramsey predicates and numbers.
- `Papers.arxiv_2505_20652.atMostColorsRamseyNumber`,
  `Papers.arxiv_2505_20652.avoidingRamseyNumber`: bounded-palette and $(r-1)$-chromatic Ramsey
  numbers and their exact bridges to `setRamseyNumber` and `SimpleGraph.edgeRamseyNumber`.
- `Papers.arxiv_2505_20652.diagSetRamseyNumber_le_succ_left`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber_le_pred_pred`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber_le_pred_right`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber_le_one`: parameter monotonicity of
  $\mathrm{R}_{r,s}(G)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):

- Section 1, lines 95–96 (`(r, s)`-colorings and monochromatic subgraphs): `ColorPalette`,
  `colorPalette_def`, `ColorPalette.ext`, `instDecidableEqColorPalette`, `instFintypeColorPalette`,
  `card_colorPalette`, `nonempty_colorPalette_iff`, `SetEdgeColoring`, `colorGraph`,
  `colorGraph_adj`, `instDecidableRelColorGraphAdj`, `colorGraph_le`,
  `isContained_colorGraph_iff`, `sum_degree_colorGraph`, `sum_card_edgeFinset_colorGraph`,
  `constSetEdgeColoring`, `constSetEdgeColoring_apply`, `constSetEdgeColoring_get`,
  `colorGraph_constSetEdgeColoring_of_mem`, `colorGraph_constSetEdgeColoring_of_notMem`,
  `colorGraph_constSetEdgeColoring`.
- Section 1, Definition 2 (lines 98–100) and Definition 4 (lines 136–140): `IsSetEdgeRamsey`,
  `isSetEdgeRamsey_def`, `isSetEdgeRamsey_iff`, `isSetEdgeRamsey_iff_exists_copy`,
  `IsSetEdgeRamsey.mono_host`, `IsSetEdgeRamsey.mono_host_le`, `IsSetEdgeRamsey.mono_target`,
  `isSetEdgeRamsey_congr_host`, `isSetEdgeRamsey_congr_target`, `isSetEdgeRamsey_congr`,
  `setRamseyNumber`, `setRamseyNumber_def`, `diagSetRamseyNumber`, `diagSetRamseyNumber_def`,
  `cliqueSetRamseyNumber`, `cliqueSetRamseyNumber_def`, `top_isContained_colorGraph_iff`,
  `isSetEdgeRamsey_top_edgeRamseyNumber`, `setRamseyNumber_set_nonempty`,
  `isSetEdgeRamsey_top_setRamseyNumber`, `setRamseyNumber_le_iff`, `lt_setRamseyNumber_iff`,
  `isSetEdgeRamsey_top_diagSetRamseyNumber`, `diagSetRamseyNumber_le_iff`,
  `lt_diagSetRamseyNumber_iff`, `isSetEdgeRamsey_top_cliqueSetRamseyNumber`,
  `cliqueSetRamseyNumber_le_iff`, `lt_cliqueSetRamseyNumber_iff`, `setRamseyNumber_mono_target`,
  `setRamseyNumber_congr`, `diagSetRamseyNumber_mono`, `diagSetRamseyNumber_congr`,
  `cliqueSetRamseyNumber_mono`, `lt_setRamseyNumber_of_card_lt`, `one_le_setRamseyNumber`,
  `lt_diagSetRamseyNumber_of_card_lt`, `one_le_diagSetRamseyNumber`.
- Section 1, Definition 3 and introductory identities (lines 102, 125–142):
  `IsAtMostColorsEdgeRamsey`, `isAtMostColorsEdgeRamsey_def`, `isAtMostColorsEdgeRamsey_iff`,
  `atMostColorsRamseyNumber`, `atMostColorsRamseyNumber_def`,
  `atMostColorsRamseyNumber_one_eq_edgeRamseyNumber`,
  `isAtMostColorsEdgeRamsey_top_atMostColorsRamseyNumber`, `atMostColorsRamseyNumber_le_iff`,
  `lt_atMostColorsRamseyNumber_iff`, `IsAvoidingEdgeRamsey`, `isAvoidingEdgeRamsey_def`,
  `isAvoidingEdgeRamsey_iff`, `isAvoidingEdgeRamsey_top_iff`, `avoidingRamseyNumber`,
  `avoidingRamseyNumber_def`, `isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey`,
  `isAvoidingEdgeRamsey_top_avoidingRamseyNumber`, `avoidingRamseyNumber_le_iff`,
  `lt_avoidingRamseyNumber_iff`, `isSetEdgeRamsey_one_iff_isEdgeRamsey`,
  `setRamseyNumber_one_eq_edgeRamseyNumber`, `cliqueSetRamseyNumber_one`,
  `setRamseyNumber_le_edgeRamseyNumber`, `setRamseyNumber_pred_eq_avoidingRamseyNumber`,
  `setRamseyNumber_pred_le_avoidingRamseyNumber`.
- Section 3, Theorem 3.1 (`\label{T1}`, lines 480–498) and Corollary 3.2 (lines 501–505):
  `diagSetRamseyNumber_le_succ_left`, `diagSetRamseyNumber_le_pred_pred`,
  `diagSetRamseyNumber_le_pred_right`, `diagSetRamseyNumber_le_one`,
  `diagSetRamseyNumber_one_eq_edgeRamseyNumber`, `diagSetRamseyNumber_le_edgeRamseyNumber`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. `(r, s)`-Edge-Colorings and Monochromatic Subgraphs -/

/-- The palette of `s`-element subsets of `Fin r` used as edge labels in an `(r, s)`-coloring. -/
def ColorPalette (r s : ℕ) : Type := { S : Finset (Fin r) // S.card = s }

/-- Definitional unfolding of `ColorPalette`. -/
lemma colorPalette_def (r s : ℕ) : ColorPalette r s = { S : Finset (Fin r) // S.card = s } := rfl

/-- Extensionality for elements of `ColorPalette r s` via their underlying `Finset (Fin r)`. -/
@[ext]
theorem ColorPalette.ext {r s : ℕ} {c₁ c₂ : ColorPalette r s} (h : c₁.1 = c₂.1) : c₁ = c₂ :=
  Subtype.ext h

/-- Decidable equality on `ColorPalette r s`. -/
instance instDecidableEqColorPalette (r s : ℕ) : DecidableEq (ColorPalette r s) :=
  inferInstanceAs (DecidableEq { S : Finset (Fin r) // S.card = s })

/-- Finiteness typeclass instance on `ColorPalette r s`. -/
instance instFintypeColorPalette (r s : ℕ) : Fintype (ColorPalette r s) :=
  inferInstanceAs (Fintype { S : Finset (Fin r) // S.card = s })

/-- The number of `s`-element subsets in `ColorPalette r s` equals `r.choose s`. -/
@[simp]
theorem card_colorPalette (r s : ℕ) : Fintype.card (ColorPalette r s) = r.choose s := by
  change Fintype.card { S : Finset (Fin r) // S.card = s } = r.choose s
  have heq : Fintype.card { S : Finset (Fin r) // S.card = s } =
      ((Finset.univ : Finset (Fin r)).powersetCard s).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩
        invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The palette `ColorPalette r s` is nonempty if and only if `s ≤ r`. -/
@[simp]
theorem nonempty_colorPalette_iff {r s : ℕ} : Nonempty (ColorPalette r s) ↔ s ≤ r := by
  rw [← Fintype.card_pos_iff, card_colorPalette]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ (Nat.choose_eq_zero_of_lt hlt ▸ h).false, Nat.choose_pos⟩

/-- An `(r, s)`-edge-coloring of `G` assigns an `s`-element subset of `Fin r` to each edge. -/
abbrev SetEdgeColoring {V : Type*} (G : SimpleGraph V) (r s : ℕ) :=
  G.EdgeLabeling (ColorPalette r s)

/-- The monochromatic subgraph of `G` in color element `i : Fin r` under an `(r, s)`-coloring `χ`,
consisting of all edges `e` of `G` whose assigned `s`-subset contains `i`. -/
def colorGraph {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (χ : SetEdgeColoring G r s) (i : Fin r) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, i ∈ (χ.get u v h).1
  symm := ⟨fun _ _ ⟨h, hi⟩ ↦ ⟨h.symm, by rwa [SimpleGraph.EdgeLabeling.get_comm]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

/-- Adjacency characterization of `colorGraph χ i`. -/
@[simp, grind =]
theorem colorGraph_adj {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (χ : SetEdgeColoring G r s) (i : Fin r) (u v : V) :
    (colorGraph χ i).Adj u v ↔ ∃ h : G.Adj u v, i ∈ (χ.get u v h).1 := Iff.rfl

/-- Decidable adjacency on `colorGraph χ i` inherited from `[DecidableRel G.Adj]`. -/
instance instDecidableRelColorGraphAdj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (χ : SetEdgeColoring G r s) (i : Fin r) : DecidableRel (colorGraph χ i).Adj :=
  fun u v ↦ decidable_of_iff' _ (colorGraph_adj χ i u v)

/-- Every monochromatic subgraph `colorGraph χ i` is a spanning subgraph of `G`. -/
theorem colorGraph_le {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (χ : SetEdgeColoring G r s) (i : Fin r) : colorGraph χ i ≤ G := fun _ _ ⟨h, _⟩ ↦ h

private lemma isContained_colorGraph_pullback {V V' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {r s : ℕ} (g : SimpleGraph.Copy G G')
    (χ : SetEdgeColoring G' r s) (i : Fin r) :
    colorGraph (χ.pullback g.toHom) i ⊑ colorGraph χ i :=
  ⟨⟨⟨g, fun huv ↦ let ⟨h, hi⟩ := (colorGraph_adj _ i _ _).mp huv; ⟨g.toHom.map_adj h, hi⟩⟩,
    g.injective⟩⟩

/-- A graph `H` is contained in `colorGraph χ i` if and only if `G` contains a copy `f` of `H`
such that `i ∈ (χ (f.mapEdgeSet e)).1` for every edge `e` of `H`. -/
theorem isContained_colorGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r s : ℕ} (χ : SetEdgeColoring G r s) (i : Fin r) :
    H ⊑ colorGraph χ i ↔
      ∃ f : SimpleGraph.Copy H G, ∀ e : H.edgeSet, i ∈ (χ (f.mapEdgeSet e)).1 := by
  refine ⟨fun ⟨g⟩ ↦ ⟨(SimpleGraph.Copy.ofLE _ _ (colorGraph_le χ i)).comp g, fun ⟨e, he⟩ ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨⟨⟨f, fun {u v} huv ↦ ⟨f.toHom.map_adj huv, hf ⟨s(u, v), huv⟩⟩⟩, f.injective⟩⟩⟩
  induction e using Sym2.inductionOn with
  | hf u v => exact ((colorGraph_adj χ i (g u) (g v)).mp (g.toHom.map_adj he)).2

/-- Degree double-counting for `(r, s)`-colorings: at any vertex `v`, the sum of the degrees of `v`
across all `r` monochromatic subgraphs `colorGraph χ i` equals `s * G.degree v`. -/
theorem sum_degree_colorGraph {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r s : ℕ} (χ : SetEdgeColoring G r s) (v : V) :
    ∑ i : Fin r, (colorGraph χ i).degree v = s * G.degree v := by
  let f : { u // u ∈ G.neighborFinset v } → Finset (Fin r) :=
    fun u ↦ (χ.get v u.1 ((G.mem_neighborFinset v u.1).mp u.2)).1
  have hdeg : ∀ i : Fin r, (colorGraph χ i).degree v =
      ((G.neighborFinset v).attach.filter (fun u ↦ i ∈ f u)).card := fun i ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ ((colorGraph χ i).mem_neighborFinset v u.1).mpr
        ⟨(G.mem_neighborFinset v u.1).mp u.2, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    obtain ⟨hvw, hi⟩ :=
      (colorGraph_adj χ i v w).mp (((colorGraph χ i).mem_neighborFinset v w).mp hw)
    exact ⟨⟨w, (G.mem_neighborFinset v w).mpr hvw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩
  simp_rw [hdeg, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ u : { u // u ∈ G.neighborFinset v },
      (∑ i : Fin r, if i ∈ f u then 1 else 0) = s := fun u ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter (fun i : Fin r ↦ i ∈ f u)) = f u := by ext i; simp
    rw [hfilt]; exact (χ.get v u.1 ((G.mem_neighborFinset v u.1).mp u.2)).2
  simp_rw [hinner, Finset.sum_const, Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree,
    smul_eq_mul, mul_comm]

/-- Edge-count double-counting for `(r, s)`-colorings: the sum of the edge counts of all `r`
monochromatic subgraphs `colorGraph χ i` equals `s * G.edgeFinset.card`. -/
theorem sum_card_edgeFinset_colorGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (χ : SetEdgeColoring G r s) :
    ∑ i : Fin r, (colorGraph χ i).edgeFinset.card = s * G.edgeFinset.card := by
  let f : { e // e ∈ G.edgeFinset } → Finset (Fin r) :=
    fun e ↦ (χ ⟨e.1, G.mem_edgeFinset.mp e.2⟩).1
  have hedg : ∀ i : Fin r, (colorGraph χ i).edgeFinset.card =
      (G.edgeFinset.attach.filter (fun e ↦ i ∈ f e)).card := fun i ↦ by
    symm; refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    · have hi : i ∈ f e := (Finset.mem_filter.mp he).2
      rcases e with ⟨e, heG⟩
      induction e using Sym2.inductionOn with
      | hf u v => exact (colorGraph χ i).mem_edgeFinset.mpr ⟨G.mem_edgeFinset.mp heG, hi⟩
    · have heC : e ∈ (colorGraph χ i).edgeSet := (colorGraph χ i).mem_edgeFinset.mp he
      induction e using Sym2.inductionOn with
      | hf u v =>
        obtain ⟨huv, hi⟩ := (colorGraph_adj χ i u v).mp heC
        exact ⟨⟨s(u, v), G.mem_edgeFinset.mpr huv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩, rfl⟩
  simp_rw [hedg, Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ e : { e // e ∈ G.edgeFinset },
      (∑ i : Fin r, if i ∈ f e then 1 else 0) = s := fun e ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter (fun i : Fin r ↦ i ∈ f e)) = f e := by ext i; simp
    rw [hfilt]; exact (χ ⟨e.1, G.mem_edgeFinset.mp e.2⟩).2
  simp_rw [hinner, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]

/-- Constant `(r, s)`-edge-coloring assigning a fixed `s`-subset `S ⊆ Fin r` to every edge. -/
def constSetEdgeColoring {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) : SetEdgeColoring G r s := fun _ ↦ ⟨S, hS⟩

/-- Evaluation of `constSetEdgeColoring` on an edge of `G`. -/
@[simp, grind =]
theorem constSetEdgeColoring_apply {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) (e : G.edgeSet) :
    constSetEdgeColoring G hS e = ⟨S, hS⟩ := rfl

/-- Evaluation of `(constSetEdgeColoring G hS).get` on adjacent vertices `u` and `v`. -/
@[simp, grind =] theorem constSetEdgeColoring_get {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) (u v : V) (h : G.Adj u v) :
    (constSetEdgeColoring G hS).get u v h = ⟨S, hS⟩ := rfl

/-- Under `constSetEdgeColoring G hS`, the monochromatic subgraph in color `i ∈ S` is `G`. -/
@[simp] theorem colorGraph_constSetEdgeColoring_of_mem {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) {i : Fin r} (hi : i ∈ S) :
    colorGraph (constSetEdgeColoring G hS) i = G := by ext u v; simp [hi]

/-- Under `constSetEdgeColoring G hS`, the monochromatic subgraph in color `i ∉ S` is `⊥`. -/
@[simp] theorem colorGraph_constSetEdgeColoring_of_notMem {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) {i : Fin r} (hi : i ∉ S) :
    colorGraph (constSetEdgeColoring G hS) i = ⊥ := by ext u v; simp [hi]

/-- Closed-form conditional expression for `colorGraph (constSetEdgeColoring G hS) i`. -/
theorem colorGraph_constSetEdgeColoring {V : Type*} (G : SimpleGraph V) {r s : ℕ}
    {S : Finset (Fin r)} (hS : S.card = s) (i : Fin r) :
    colorGraph (constSetEdgeColoring G hS) i = if i ∈ S then G else ⊥ := by
  split_ifs with hi
  exacts [colorGraph_constSetEdgeColoring_of_mem G hS hi,
    colorGraph_constSetEdgeColoring_of_notMem G hS hi]

/-! ### 2. Set-Coloring Ramsey Numbers and Threshold Characterizations -/

/-- A host graph `H` is `(r, s)`-set-edge-Ramsey for a `Fin r`-indexed family of target graphs `G`
if every `(r, s)`-edge-coloring `χ` of `H` admits `i : Fin r` with `G i ⊑ colorGraph χ i`. -/
def IsSetEdgeRamsey {V : Type*} (H : SimpleGraph V) (r s : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ χ : SetEdgeColoring H r s, ∃ i : Fin r, G i ⊑ colorGraph χ i

/-- Definitional unfolding of `IsSetEdgeRamsey`. -/
lemma isSetEdgeRamsey_def {V : Type*} (H : SimpleGraph V) (r s : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : IsSetEdgeRamsey H r s G =
      (∀ χ : SetEdgeColoring H r s, ∃ i : Fin r, G i ⊑ colorGraph χ i) := rfl

/-- Characterization of `IsSetEdgeRamsey` via monochromatic containment in `colorGraph χ i`. -/
@[simp, grind =] theorem isSetEdgeRamsey_iff {V : Type*} {H : SimpleGraph V} {r s : ℕ}
    {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} : IsSetEdgeRamsey H r s G ↔
      ∀ χ : SetEdgeColoring H r s, ∃ i : Fin r, G i ⊑ colorGraph χ i := Iff.rfl

/-- Characterization of `IsSetEdgeRamsey` via a copy `f : Copy (G i) H` whose edges contain `i`. -/
theorem isSetEdgeRamsey_iff_exists_copy {V : Type*} {H : SimpleGraph V} {r s : ℕ}
    {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} : IsSetEdgeRamsey H r s G ↔
      ∀ χ : SetEdgeColoring H r s, ∃ (i : Fin r) (f : SimpleGraph.Copy (G i) H),
        ∀ e : (G i).edgeSet, i ∈ (χ (f.mapEdgeSet e)).1 := by
  simp_rw [isSetEdgeRamsey_iff, isContained_colorGraph_iff]

/-- Upward monotonicity of `IsSetEdgeRamsey` in the host graph under `H ⊑ H'`. -/
theorem IsSetEdgeRamsey.mono_host {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}
    {r s : ℕ} {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)}
    (h : H ⊑ H') (hR : IsSetEdgeRamsey H r s G) : IsSetEdgeRamsey H' r s G := by
  obtain ⟨g⟩ := h; intro χ; obtain ⟨i, hi⟩ := hR (χ.pullback g.toHom)
  exact ⟨i, hi.trans (isContained_colorGraph_pullback g χ i)⟩

/-- Upward monotonicity of `IsSetEdgeRamsey` along spanning subgraphs `H ≤ H'`. -/
theorem IsSetEdgeRamsey.mono_host_le {V : Type*} {H H' : SimpleGraph V} {r s : ℕ}
    {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)}
    (hle : H ≤ H') (hR : IsSetEdgeRamsey H r s G) : IsSetEdgeRamsey H' r s G :=
  hR.mono_host (SimpleGraph.IsContained.of_le hle)

/-- Monotonicity of `IsSetEdgeRamsey` under componentwise target containment `G i ⊑ G' i`. -/
theorem IsSetEdgeRamsey.mono_target {V : Type*} {H : SimpleGraph V} {r s : ℕ}
    {W W' : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} {G' : ∀ i, SimpleGraph (W' i)}
    (hR : IsSetEdgeRamsey H r s G') (hG : ∀ i, G i ⊑ G' i) : IsSetEdgeRamsey H r s G :=
  fun χ ↦ let ⟨i, hi⟩ := hR χ; ⟨i, (hG i).trans hi⟩

/-- Host-graph isomorphism invariance of `IsSetEdgeRamsey`. -/
theorem isSetEdgeRamsey_congr_host {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}
    {r s : ℕ} {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} (e : H ≃g H') :
    IsSetEdgeRamsey H r s G ↔ IsSetEdgeRamsey H' r s G :=
  ⟨fun h ↦ h.mono_host e.isContained, fun h ↦ h.mono_host e.isContained'⟩

/-- Target-family isomorphism invariance of `IsSetEdgeRamsey`. -/
theorem isSetEdgeRamsey_congr_target {V : Type*} {H : SimpleGraph V} {r s : ℕ}
    {W W' : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} {G' : ∀ i, SimpleGraph (W' i)}
    (e : ∀ i, G i ≃g G' i) : IsSetEdgeRamsey H r s G ↔ IsSetEdgeRamsey H r s G' :=
  ⟨fun h ↦ h.mono_target fun i ↦ (e i).isContained',
    fun h ↦ h.mono_target fun i ↦ (e i).isContained⟩

/-- Joint host and target isomorphism invariance of `IsSetEdgeRamsey`. -/
theorem isSetEdgeRamsey_congr {V V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}
    {r s : ℕ} {W W' : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} {G' : ∀ i, SimpleGraph (W' i)}
    (eH : H ≃g H') (eG : ∀ i, G i ≃g G' i) :
    IsSetEdgeRamsey H r s G ↔ IsSetEdgeRamsey H' r s G' :=
  (isSetEdgeRamsey_congr_host eH).trans (isSetEdgeRamsey_congr_target eG)

/-- The multicolor set-coloring Ramsey number $\mathrm{R}_{r, s}(G_1, \ldots, G_r)$, defined as the
least `n : ℕ` such that `⊤ : SimpleGraph (Fin n)` satisfies `IsSetEdgeRamsey _ r s G`. -/
noncomputable def setRamseyNumber (r s : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf { n : ℕ | IsSetEdgeRamsey (⊤ : SimpleGraph (Fin n)) r s G }

/-- Definitional unfolding of `setRamseyNumber`. -/
lemma setRamseyNumber_def (r s : ℕ) {W : Fin r → Type*} (G : ∀ i, SimpleGraph (W i)) :
    setRamseyNumber r s G = sInf { n : ℕ | IsSetEdgeRamsey (⊤ : SimpleGraph (Fin n)) r s G } := rfl

/-- The diagonal set-coloring Ramsey number $\mathrm{R}_{r, s}(G)$ for a single target graph `G`. -/
noncomputable def diagSetRamseyNumber (r s : ℕ) {W : Type*} (G : SimpleGraph W) : ℕ :=
  setRamseyNumber r s (fun _ ↦ G)

/-- Definitional unfolding of `diagSetRamseyNumber`. -/
lemma diagSetRamseyNumber_def (r s : ℕ) {W : Type*} (G : SimpleGraph W) :
    diagSetRamseyNumber r s G = setRamseyNumber r s (fun _ ↦ G) := rfl

/-- The clique set-coloring Ramsey number $\mathrm{R}_{r, s}(k)$ for complete graphs `K_k`. -/
noncomputable def cliqueSetRamseyNumber (r s k : ℕ) : ℕ :=
  diagSetRamseyNumber r s (⊤ : SimpleGraph (Fin k))

/-- Definitional unfolding of `cliqueSetRamseyNumber`. -/
lemma cliqueSetRamseyNumber_def (r s k : ℕ) :
    cliqueSetRamseyNumber r s k = diagSetRamseyNumber r s (⊤ : SimpleGraph (Fin k)) := rfl

/-- Subset characterization of monochromatic `k`-cliques in `colorGraph χ i` on `Fin n`:
`⊤ : SimpleGraph (Fin k)` embeds in `colorGraph χ i` if and only if there exists a subset
`S : Finset (Fin n)` of size `k` all of whose edges contain color element `i`. -/
theorem top_isContained_colorGraph_iff {n r s k : ℕ}
    (χ : SetEdgeColoring (⊤ : SimpleGraph (Fin n)) r s) (i : Fin r) :
    (⊤ : SimpleGraph (Fin k)) ⊑ colorGraph χ i ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, (h : u ≠ v) → i ∈ (χ.get u v h).1 := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.map f.toEmbedding, by simp, fun u hu v hv huv ↦ ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hv
    exact ((colorGraph_adj χ i (f a) (f b)).mp (f.toHom.map_adj fun h ↦ huv (congrArg f h))).2
  · rintro ⟨S, hScard, hSmono⟩
    let e : Fin k ≃o S := S.orderIsoOfFin hScard
    refine ⟨⟨⟨fun x ↦ (e x).1, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩⟩
    have hne : (e x).1 ≠ (e y).1 := fun h ↦ hxy (e.injective (Subtype.ext h))
    exact ⟨hne, hSmono (e x).1 (e x).2 (e y).1 (e y).2 hne⟩

private lemma card_pos_of_palette {r s : ℕ} (hs : 1 ≤ s) (c : ColorPalette r s) :
    0 < c.1.card := by have h := c.2; omega

/-- For `1 ≤ s` and finite target vertex types `W i`, the complete graph on
`SimpleGraph.edgeRamseyNumber G` vertices is `(r, s)`-set-edge-Ramsey for `G`. -/
theorem isSetEdgeRamsey_top_edgeRamseyNumber {r s : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    IsSetEdgeRamsey (⊤ : SimpleGraph (Fin (SimpleGraph.edgeRamseyNumber G))) r s G := by
  intro χ
  let C : (⊤ : SimpleGraph (Fin (SimpleGraph.edgeRamseyNumber G))).EdgeLabeling (Fin r) :=
    fun e ↦ (χ e).1.min' (Finset.card_pos.mp (card_pos_of_palette hs (χ e)))
  obtain ⟨i, hi⟩ := SimpleGraph.isEdgeRamsey_iff.mp
    (SimpleGraph.isEdgeRamsey_top_edgeRamseyNumber G) C
  refine ⟨i, hi.mono_right fun u v huv ↦ ?_⟩
  obtain ⟨hadj, hC⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp huv
  exact ⟨hadj, hC ▸ Finset.min'_mem (χ ⟨s(u, v), hadj⟩).1 _⟩

/-- Nonemptiness of `{ n | IsSetEdgeRamsey (⊤ : SimpleGraph (Fin n)) r s G }` for `1 ≤ s`. -/
theorem setRamseyNumber_set_nonempty {r s : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    { n : ℕ | IsSetEdgeRamsey (⊤ : SimpleGraph (Fin n)) r s G }.Nonempty :=
  ⟨SimpleGraph.edgeRamseyNumber G, isSetEdgeRamsey_top_edgeRamseyNumber hs G⟩

/-- Attainment of `setRamseyNumber r s G` for `1 ≤ s` and finite target graphs `G`. -/
theorem isSetEdgeRamsey_top_setRamseyNumber {r s : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    IsSetEdgeRamsey (⊤ : SimpleGraph (Fin (setRamseyNumber r s G))) r s G :=
  Nat.sInf_mem (setRamseyNumber_set_nonempty hs G)

/-- Threshold characterization of `setRamseyNumber` for `1 ≤ s` and finite target graphs `G`. -/
@[simp, grind =] theorem setRamseyNumber_le_iff {r s N : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] {G : ∀ i, SimpleGraph (W i)} :
    setRamseyNumber r s G ≤ N ↔ IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s G :=
  ⟨fun hle ↦ (isSetEdgeRamsey_top_setRamseyNumber hs G).mono_host
    (SimpleGraph.isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `setRamseyNumber` for `1 ≤ s` and finite `W i`. -/
theorem lt_setRamseyNumber_iff {r s N : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] {G : ∀ i, SimpleGraph (W i)} :
    N < setRamseyNumber r s G ↔ ¬ IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s G := by
  rw [← not_le, setRamseyNumber_le_iff hs]

/-- Attainment of `diagSetRamseyNumber r s G` for `1 ≤ s` and finite `W`. -/
theorem isSetEdgeRamsey_top_diagSetRamseyNumber {r s : ℕ} (hs : 1 ≤ s) {W : Type*} [Finite W]
    (G : SimpleGraph W) :
    IsSetEdgeRamsey (⊤ : SimpleGraph (Fin (diagSetRamseyNumber r s G))) r s (fun _ ↦ G) :=
  isSetEdgeRamsey_top_setRamseyNumber hs (fun _ ↦ G)

/-- Threshold characterization of `diagSetRamseyNumber` for `1 ≤ s` and finite `W`. -/
@[simp, grind =] theorem diagSetRamseyNumber_le_iff {r s N : ℕ} (hs : 1 ≤ s) {W : Type*} [Finite W]
    {G : SimpleGraph W} : diagSetRamseyNumber r s G ≤ N ↔
      IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s (fun _ ↦ G) := setRamseyNumber_le_iff hs

/-- Strict lower-bound characterization of `diagSetRamseyNumber` for `1 ≤ s` and finite `W`. -/
theorem lt_diagSetRamseyNumber_iff {r s N : ℕ} (hs : 1 ≤ s) {W : Type*} [Finite W]
    {G : SimpleGraph W} : N < diagSetRamseyNumber r s G ↔
      ¬ IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s (fun _ ↦ G) := lt_setRamseyNumber_iff hs

/-- Attainment of `cliqueSetRamseyNumber r s k` for `1 ≤ s`. -/
theorem isSetEdgeRamsey_top_cliqueSetRamseyNumber {r s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    IsSetEdgeRamsey (⊤ : SimpleGraph (Fin (cliqueSetRamseyNumber r s k))) r s
      (fun _ ↦ (⊤ : SimpleGraph (Fin k))) :=
  isSetEdgeRamsey_top_diagSetRamseyNumber hs (⊤ : SimpleGraph (Fin k))

/-- Threshold characterization of `cliqueSetRamseyNumber` for `1 ≤ s`. -/
@[simp, grind =] theorem cliqueSetRamseyNumber_le_iff {r s k N : ℕ} (hs : 1 ≤ s) :
    cliqueSetRamseyNumber r s k ≤ N ↔
      IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s (fun _ ↦ (⊤ : SimpleGraph (Fin k))) :=
  diagSetRamseyNumber_le_iff hs

/-- Strict lower-bound characterization of `cliqueSetRamseyNumber` for `1 ≤ s`. -/
theorem lt_cliqueSetRamseyNumber_iff {r s k N : ℕ} (hs : 1 ≤ s) :
    N < cliqueSetRamseyNumber r s k ↔
      ¬ IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s (fun _ ↦ (⊤ : SimpleGraph (Fin k))) :=
  lt_diagSetRamseyNumber_iff hs

/-- Componentwise target monotonicity of `setRamseyNumber` along `G i ⊑ G' i` for `1 ≤ s`. -/
theorem setRamseyNumber_mono_target {r s : ℕ} (hs : 1 ≤ s) {W W' : Fin r → Type*}
    [∀ i, Finite (W i)] [∀ i, Finite (W' i)] {G : ∀ i, SimpleGraph (W i)}
    {G' : ∀ i, SimpleGraph (W' i)} (hG : ∀ i, G i ⊑ G' i) :
    setRamseyNumber r s G ≤ setRamseyNumber r s G' :=
  (setRamseyNumber_le_iff hs).mpr ((isSetEdgeRamsey_top_setRamseyNumber hs G').mono_target hG)

/-- Target-family isomorphism invariance of `setRamseyNumber`. -/
theorem setRamseyNumber_congr {r s : ℕ} {W W' : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)}
    {G' : ∀ i, SimpleGraph (W' i)} (e : ∀ i, G i ≃g G' i) :
    setRamseyNumber r s G = setRamseyNumber r s G' := by
  simp_rw [setRamseyNumber_def, isSetEdgeRamsey_congr_target e]

/-- Target monotonicity of `diagSetRamseyNumber` along `G ⊑ G'` for `1 ≤ s`. -/
theorem diagSetRamseyNumber_mono {r s : ℕ} (hs : 1 ≤ s) {W W' : Type*} [Finite W] [Finite W']
    {G : SimpleGraph W} {G' : SimpleGraph W'} (hG : G ⊑ G') :
    diagSetRamseyNumber r s G ≤ diagSetRamseyNumber r s G' :=
  setRamseyNumber_mono_target hs (fun _ ↦ hG)

/-- Target isomorphism invariance of `diagSetRamseyNumber`. -/
theorem diagSetRamseyNumber_congr {r s : ℕ} {W W' : Type*} {G : SimpleGraph W}
    {G' : SimpleGraph W'} (e : G ≃g G') :
    diagSetRamseyNumber r s G = diagSetRamseyNumber r s G' := setRamseyNumber_congr (fun _ ↦ e)

/-- Monotonicity of `cliqueSetRamseyNumber` in the target clique order `k ≤ k'` for `1 ≤ s`. -/
theorem cliqueSetRamseyNumber_mono {r s k k' : ℕ} (hs : 1 ≤ s) (hk : k ≤ k') :
    cliqueSetRamseyNumber r s k ≤ cliqueSetRamseyNumber r s k' :=
  diagSetRamseyNumber_mono hs (SimpleGraph.isContained_top_iff.mpr ⟨Fin.castLEEmb hk⟩)

/-- Vertex-cardinality lower bound for `setRamseyNumber`: if `1 ≤ s`, `s ≤ r`, and
`N < Fintype.card (W i)` for every `i : Fin r`, then `N < setRamseyNumber r s G`. -/
theorem lt_setRamseyNumber_of_card_lt {r s N : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    {W : Fin r → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i))
    (hN : ∀ i : Fin r, N < Fintype.card (W i)) : N < setRamseyNumber r s G := by
  rw [lt_setRamseyNumber_iff hs]; obtain ⟨⟨S, hS⟩⟩ := nonempty_colorPalette_iff.mpr hsr; intro hR
  obtain ⟨i, ⟨f⟩⟩ := hR (constSetEdgeColoring (⊤ : SimpleGraph (Fin N)) hS)
  exact (hN i).not_ge (by simpa using Fintype.card_le_of_injective f f.injective)

/-- If `1 ≤ s`, `s ≤ r`, and every finite `W i` is nonempty, then `1 ≤ setRamseyNumber r s G`. -/
theorem one_le_setRamseyNumber {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) (hne : ∀ i : Fin r, Nonempty (W i)) :
    1 ≤ setRamseyNumber r s G := by
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  exact lt_setRamseyNumber_of_card_lt hs hsr G fun i ↦ @Fintype.card_pos (W i) _ (hne i)

/-- Diagonal vertex-cardinality lower bound when `1 ≤ s`, `s ≤ r`, and `N < Fintype.card W`. -/
theorem lt_diagSetRamseyNumber_of_card_lt {r s N : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Type*}
    [Fintype W] (G : SimpleGraph W) (hN : N < Fintype.card W) : N < diagSetRamseyNumber r s G :=
  lt_setRamseyNumber_of_card_lt hs hsr (fun _ ↦ G) (fun _ ↦ hN)

/-- Positivity of `diagSetRamseyNumber r s G` when `1 ≤ s`, `s ≤ r`, and `W` is finite nonempty. -/
theorem one_le_diagSetRamseyNumber {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Type*} [Finite W]
    [Nonempty W] (G : SimpleGraph W) : 1 ≤ diagSetRamseyNumber r s G :=
  one_le_setRamseyNumber hs hsr (fun _ ↦ G) (fun _ ↦ inferInstance)

/-! ### 3. Chromatic Ramsey Numbers and Introductory Comparisons -/

/-- A host graph `G₀` is bounded-palette `(r, s)`-Ramsey for `H` if every `Fin r`-edge-labeling `C`
of `G₀` admits a copy `f : Copy H G₀` whose edges use at most `s` distinct colors. -/
def IsAtMostColorsEdgeRamsey {V W : Type*} (G₀ : SimpleGraph V) (r s : ℕ)
    (H : SimpleGraph W) : Prop :=
  ∀ C : G₀.EdgeLabeling (Fin r),
    ∃ f : SimpleGraph.Copy H G₀, (Set.range (C ∘ f.mapEdgeSet)).ncard ≤ s

/-- Definitional unfolding of `IsAtMostColorsEdgeRamsey`. -/
lemma isAtMostColorsEdgeRamsey_def {V W : Type*} (G₀ : SimpleGraph V) (r s : ℕ)
    (H : SimpleGraph W) : IsAtMostColorsEdgeRamsey G₀ r s H = (∀ C : G₀.EdgeLabeling (Fin r),
      ∃ f : SimpleGraph.Copy H G₀, (Set.range (C ∘ f.mapEdgeSet)).ncard ≤ s) := rfl

/-- Characterization of `IsAtMostColorsEdgeRamsey`. -/
@[simp, grind =] theorem isAtMostColorsEdgeRamsey_iff {V W : Type*} {G₀ : SimpleGraph V} {r s : ℕ}
    {H : SimpleGraph W} : IsAtMostColorsEdgeRamsey G₀ r s H ↔ ∀ C : G₀.EdgeLabeling (Fin r),
      ∃ f : SimpleGraph.Copy H G₀, (Set.range (C ∘ f.mapEdgeSet)).ncard ≤ s := Iff.rfl

/-- The bounded-palette Ramsey number $\mathrm{R}_s^r(H)$, defined as the least `N : ℕ` such that
every `Fin r`-edge-labeling of `K_N` admits a copy of `H` using at most `s` distinct colors. -/
noncomputable def atMostColorsRamseyNumber (r s : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf { N : ℕ | IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s H }

/-- Definitional unfolding of `atMostColorsRamseyNumber`. -/
lemma atMostColorsRamseyNumber_def (r s : ℕ) {W : Type*} (H : SimpleGraph W) :
    atMostColorsRamseyNumber r s H =
      sInf { N : ℕ | IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s H } := rfl

private lemma isAtMostColorsEdgeRamsey_one_iff {V W : Type*} {G₀ : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) {H : SimpleGraph W} :
    IsAtMostColorsEdgeRamsey G₀ r 1 H ↔ G₀.IsEdgeRamsey (fun _ : Fin r ↦ H) := by
  rw [isAtMostColorsEdgeRamsey_iff, SimpleGraph.isEdgeRamsey_iff]
  refine forall_congr' fun C ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hcard⟩
    rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).mp hcard with hemp | ⟨i, hi⟩
    · refine ⟨⟨0, hr⟩, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩⟩
      have hmem : C (f.mapEdgeSet ⟨s(u, v), huv⟩) ∈ Set.range (C ∘ f.mapEdgeSet) :=
        ⟨⟨s(u, v), huv⟩, rfl⟩
      rw [hemp] at hmem; exact hmem.elim
    · refine ⟨i, ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩⟩
      have hmem : C (f.mapEdgeSet ⟨s(u, v), huv⟩) ∈ ({i} : Set (Fin r)) :=
        hi ▸ ⟨⟨s(u, v), huv⟩, rfl⟩
      exact (SimpleGraph.EdgeLabeling.labelGraph_adj (f u) (f v)).mpr
        ⟨f.toHom.map_adj huv, Set.mem_singleton_iff.mp hmem⟩
  · rintro ⟨i, ⟨g⟩⟩
    let f : SimpleGraph.Copy H G₀ := (SimpleGraph.Copy.ofLE _ _ C.labelGraph_le).comp g
    have hsub : Set.range (C ∘ f.mapEdgeSet) ⊆ ({i} : Set (Fin r)) := by
      rintro _ ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with
      | hf u v =>
        exact Set.mem_singleton_iff.mpr
          (((SimpleGraph.EdgeLabeling.labelGraph_adj (g u) (g v)).mp (g.toHom.map_adj he)).2)
    exact ⟨f, (Set.ncard_le_ncard hsub (Set.finite_singleton i)).trans_eq (Set.ncard_singleton i)⟩

/-- When `s = 1` and `1 ≤ r`, $\mathrm{R}_1^r(H)$ equals `SimpleGraph.edgeRamseyNumber`. -/
theorem atMostColorsRamseyNumber_one_eq_edgeRamseyNumber {r : ℕ} (hr : 1 ≤ r) {W : Type*}
    (H : SimpleGraph W) :
    atMostColorsRamseyNumber r 1 H = SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ H) := by
  simp_rw [atMostColorsRamseyNumber_def, SimpleGraph.edgeRamseyNumber_def,
    isAtMostColorsEdgeRamsey_one_iff hr]

/-- Attainment of `atMostColorsRamseyNumber r s H` for `1 ≤ r`, `1 ≤ s`, and finite `W`. -/
theorem isAtMostColorsEdgeRamsey_top_atMostColorsRamseyNumber {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {W : Type*} [Finite W] (H : SimpleGraph W) :
    IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin (atMostColorsRamseyNumber r s H))) r s H := by
  rw [atMostColorsRamseyNumber_def]
  refine Nat.sInf_mem (s := { N : ℕ | IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s H })
    ⟨SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ H), fun C ↦ ?_⟩
  obtain ⟨f, hf⟩ := (isAtMostColorsEdgeRamsey_one_iff hr).mpr
    (SimpleGraph.isEdgeRamsey_top_edgeRamseyNumber (fun _ : Fin r ↦ H)) C
  exact ⟨f, hf.trans hs⟩

/-- Threshold characterization of `atMostColorsRamseyNumber` for `1 ≤ r`, `1 ≤ s`, and finite
`W`. -/
@[simp, grind =]
theorem atMostColorsRamseyNumber_le_iff {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {W : Type*} [Finite W] {H : SimpleGraph W} :
    atMostColorsRamseyNumber r s H ≤ N ↔
      IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s H := by
  refine ⟨fun hle C ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  let g : SimpleGraph.Copy (⊤ : SimpleGraph (Fin (atMostColorsRamseyNumber r s H)))
      (⊤ : SimpleGraph (Fin N)) := ⟨⟨Fin.castLEEmb hle, by simp⟩, (Fin.castLEEmb hle).injective⟩
  obtain ⟨f, hf⟩ := isAtMostColorsEdgeRamsey_top_atMostColorsRamseyNumber hr hs H
    (C.pullback g.toHom)
  have hrange : Set.range (C ∘ (g.comp f).mapEdgeSet) =
      Set.range ((C.pullback g.toHom) ∘ f.mapEdgeSet) := by
    ext c; simp only [Set.mem_range]
    refine exists_congr fun ⟨e, he⟩ ↦ ?_
    induction e using Sym2.inductionOn with | hf u v => rfl
  exact ⟨g.comp f, hrange ▸ hf⟩

/-- Strict lower-bound characterization of `atMostColorsRamseyNumber` for `1 ≤ r`, `1 ≤ s`. -/
theorem lt_atMostColorsRamseyNumber_iff {r s N : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {W : Type*} [Finite W] {H : SimpleGraph W} :
    N < atMostColorsRamseyNumber r s H ↔
      ¬ IsAtMostColorsEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s H := by
  rw [← not_le, atMostColorsRamseyNumber_le_iff hr hs]

/-- A host graph `H` is color-avoiding Ramsey for `G` if every `Fin r`-edge-labeling `C` of `H`
admits `i : Fin r` and `f : Copy (G i) H` none of whose edges receives color `i`. -/
def IsAvoidingEdgeRamsey {V : Type*} (H : SimpleGraph V) (r : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ C : H.EdgeLabeling (Fin r),
    ∃ (i : Fin r) (f : SimpleGraph.Copy (G i) H), ∀ e : (G i).edgeSet, C (f.mapEdgeSet e) ≠ i

/-- Definitional unfolding of `IsAvoidingEdgeRamsey`. -/
lemma isAvoidingEdgeRamsey_def {V : Type*} (H : SimpleGraph V) (r : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) :
    IsAvoidingEdgeRamsey H r G = (∀ C : H.EdgeLabeling (Fin r),
      ∃ (i : Fin r) (f : SimpleGraph.Copy (G i) H),
        ∀ e : (G i).edgeSet, C (f.mapEdgeSet e) ≠ i) := rfl

/-- Characterization of `IsAvoidingEdgeRamsey`. -/
@[simp, grind =]
theorem isAvoidingEdgeRamsey_iff {V : Type*} {H : SimpleGraph V} {r : ℕ} {W : Fin r → Type*}
    {G : ∀ i, SimpleGraph (W i)} :
    IsAvoidingEdgeRamsey H r G ↔ ∀ C : H.EdgeLabeling (Fin r),
      ∃ (i : Fin r) (f : SimpleGraph.Copy (G i) H),
        ∀ e : (G i).edgeSet, C (f.mapEdgeSet e) ≠ i := Iff.rfl

/-- On `⊤ : SimpleGraph V`, `IsAvoidingEdgeRamsey` is equivalent to `∃ i, G i ⊑ (C.labelGraph i)ᶜ`
for every `C : TopEdgeLabeling V (Fin r)`. -/
theorem isAvoidingEdgeRamsey_top_iff {V : Type*} {r : ℕ} {W : Fin r → Type*}
    {G : ∀ i, SimpleGraph (W i)} :
    IsAvoidingEdgeRamsey (⊤ : SimpleGraph V) r G ↔
      ∀ C : SimpleGraph.TopEdgeLabeling V (Fin r), ∃ i : Fin r, G i ⊑ (C.labelGraph i)ᶜ := by
  rw [isAvoidingEdgeRamsey_iff]
  refine forall_congr' fun C ↦ exists_congr fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    exact ⟨f.toHom.map_adj huv, fun ⟨_, hget⟩ ↦ hf ⟨s(u, v), huv⟩ hget⟩
  · rintro ⟨g⟩
    refine ⟨(SimpleGraph.Copy.ofLE _ _ le_top).comp g, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hadj : (C.labelGraph i)ᶜ.Adj (g u) (g v) := g.toHom.map_adj he
      rw [SimpleGraph.compl_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
      exact fun hC ↦ hadj.2 ⟨hadj.1, hC⟩

/-- The $(r-1)$-chromatic Ramsey number $\mathrm{R}_{r-1}^r(G_1, \ldots, G_r)$, defined as the
least `n : ℕ` such that every `Fin r`-edge-labeling of `K_n` admits `i` and a copy of `G i`
avoiding color `i`. -/
noncomputable def avoidingRamseyNumber (r : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf { n : ℕ | IsAvoidingEdgeRamsey (⊤ : SimpleGraph (Fin n)) r G }

/-- Definitional unfolding of `avoidingRamseyNumber`. -/
lemma avoidingRamseyNumber_def (r : ℕ) {W : Fin r → Type*} (G : ∀ i, SimpleGraph (W i)) :
    avoidingRamseyNumber r G =
      sInf { n : ℕ | IsAvoidingEdgeRamsey (⊤ : SimpleGraph (Fin n)) r G } := rfl

private lemma compl_card_one {r : ℕ} (hr : 1 ≤ r) (S : ColorPalette r (r - 1)) :
    S.1ᶜ.card = 1 := by
  have hadd := Finset.card_add_card_compl S.1
  have hS : S.1.card = r - 1 := S.2
  rw [Fintype.card_fin, hS] at hadd; omega

private def avoidPaletteEquiv {r : ℕ} (hr : 1 ≤ r) : Fin r ≃ ColorPalette r (r - 1) where
  toFun c := ⟨Finset.univ.erase c, by simp⟩
  invFun S := S.1ᶜ.min' (Finset.card_pos.mp (by rw [compl_card_one hr S]; exact zero_lt_one))
  left_inv c := by
    have hcompl : (Finset.univ.erase c)ᶜ = ({c} : Finset (Fin r)) := by ext x; simp
    dsimp only; simp [hcompl]
  right_inv S := by
    apply ColorPalette.ext; dsimp only
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (compl_card_one hr S)
    have hmin : S.1ᶜ.min' (Finset.card_pos.mp (by rw [compl_card_one hr S]; exact zero_lt_one)) =
        a := by simp [ha]
    rw [hmin]; ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hx : x ∉ S.1 ↔ x = a := by simpa [Finset.mem_compl] using congrArg (x ∈ ·) ha
    exact ⟨fun hne ↦ Decidable.not_not.mp (hx.not.mpr hne), fun hm hxa ↦ hx.mpr hxa hm⟩

/-- Exact equivalence between `IsSetEdgeRamsey H r (r - 1) G` and `IsAvoidingEdgeRamsey H r G` for
`1 ≤ r`, induced by the complement bijection `c ↦ Finset.univ.erase c`. -/
theorem isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey {V : Type*} {H : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} :
    IsSetEdgeRamsey H r (r - 1) G ↔ IsAvoidingEdgeRamsey H r G := by
  rw [isSetEdgeRamsey_iff_exists_copy, isAvoidingEdgeRamsey_iff]
  let e := avoidPaletteEquiv hr
  refine ⟨fun hS C ↦ ?_, fun hA χ ↦ ?_⟩
  · obtain ⟨i, f, hf⟩ := hS (C.compRight e)
    exact ⟨i, f, fun ed ↦ (Finset.mem_erase.mp (hf ed)).1.symm⟩
  · obtain ⟨i, f, hf⟩ := hA (χ.compRight e.symm)
    refine ⟨i, f, fun ed ↦ ?_⟩
    have heq : (χ (f.mapEdgeSet ed)).1 = Finset.univ.erase (e.symm (χ (f.mapEdgeSet ed))) :=
      congrArg Subtype.val (e.apply_symm_apply (χ (f.mapEdgeSet ed))).symm
    rw [heq]; exact Finset.mem_erase.mpr ⟨(hf ed).symm, Finset.mem_univ i⟩

/-- Attainment of `avoidingRamseyNumber r G` for `2 ≤ r` and finite target graphs `G`. -/
theorem isAvoidingEdgeRamsey_top_avoidingRamseyNumber {r : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    IsAvoidingEdgeRamsey (⊤ : SimpleGraph (Fin (avoidingRamseyNumber r G))) r G := by
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ r - 1 := by omega
  have heq : avoidingRamseyNumber r G = setRamseyNumber r (r - 1) G := by
    simp_rw [avoidingRamseyNumber_def, setRamseyNumber_def,
      isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey hr1]
  rw [heq, ← isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey hr1]
  exact isSetEdgeRamsey_top_setRamseyNumber hs1 G

/-- Threshold characterization of `avoidingRamseyNumber` for `2 ≤ r` and finite `W i`. -/
@[simp, grind =] theorem avoidingRamseyNumber_le_iff {r N : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Finite (W i)] {G : ∀ i, SimpleGraph (W i)} :
    avoidingRamseyNumber r G ≤ N ↔ IsAvoidingEdgeRamsey (⊤ : SimpleGraph (Fin N)) r G := by
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ r - 1 := by omega
  have heq : avoidingRamseyNumber r G = setRamseyNumber r (r - 1) G := by
    simp_rw [avoidingRamseyNumber_def, setRamseyNumber_def,
      isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey hr1]
  rw [heq, setRamseyNumber_le_iff hs1, isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey hr1]

/-- Strict lower-bound characterization of `avoidingRamseyNumber` for `2 ≤ r` and finite `W i`. -/
theorem lt_avoidingRamseyNumber_iff {r N : ℕ} (hr : 2 ≤ r) {W : Fin r → Type*}
    [∀ i, Finite (W i)] {G : ∀ i, SimpleGraph (W i)} :
    N < avoidingRamseyNumber r G ↔ ¬ IsAvoidingEdgeRamsey (⊤ : SimpleGraph (Fin N)) r G := by
  rw [← not_le, avoidingRamseyNumber_le_iff hr]

private def singletonPaletteEquiv (r : ℕ) : ColorPalette r 1 ≃ Fin r where
  toFun S := S.1.min' (Finset.card_pos.mp (card_pos_of_palette le_rfl S))
  invFun i := ⟨{i}, Finset.card_singleton i⟩
  left_inv S := by
    apply ColorPalette.ext; dsimp only
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp S.2; simp [ha]
  right_inv i := Finset.min'_singleton i

/-- When `s = 1`, `IsSetEdgeRamsey H r 1 G` is equivalent to `H.IsEdgeRamsey G` via the singleton
bijection `ColorPalette r 1 ≃ Fin r`. -/
theorem isSetEdgeRamsey_one_iff_isEdgeRamsey {V : Type*} {H : SimpleGraph V} {r : ℕ}
    {W : Fin r → Type*} {G : ∀ i, SimpleGraph (W i)} :
    IsSetEdgeRamsey H r 1 G ↔ H.IsEdgeRamsey G := by
  rw [isSetEdgeRamsey_iff, SimpleGraph.isEdgeRamsey_iff]
  refine ⟨fun hS C ↦ ?_, fun hE χ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hS (C.compRight (singletonPaletteEquiv r).symm)
    refine ⟨i, hi.mono_right fun u v huv ↦ ?_⟩
    obtain ⟨hadj, hmem⟩ := (colorGraph_adj _ i u v).mp huv
    have hmem' : i ∈ ({C ⟨s(u, v), hadj⟩} : Finset (Fin r)) := hmem
    exact (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mpr
      ⟨hadj, (Finset.mem_singleton.mp hmem').symm⟩
  · obtain ⟨i, hi⟩ := hE (χ.compRight (singletonPaletteEquiv r))
    refine ⟨i, hi.mono_right fun u v huv ↦ ?_⟩
    obtain ⟨hadj, heq⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj u v).mp huv
    have hmem : singletonPaletteEquiv r (χ ⟨s(u, v), hadj⟩) ∈ (χ ⟨s(u, v), hadj⟩).1 :=
      Finset.min'_mem (χ ⟨s(u, v), hadj⟩).1
        (Finset.card_pos.mp (card_pos_of_palette le_rfl (χ ⟨s(u, v), hadj⟩)))
    have heq' : singletonPaletteEquiv r (χ ⟨s(u, v), hadj⟩) = i := heq
    exact ⟨hadj, heq' ▸ hmem⟩

/-- When `s = 1`, `setRamseyNumber r 1 G` equals `SimpleGraph.edgeRamseyNumber G`. -/
@[simp, grind =] theorem setRamseyNumber_one_eq_edgeRamseyNumber (r : ℕ) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : setRamseyNumber r 1 G = SimpleGraph.edgeRamseyNumber G := by
  simp_rw [setRamseyNumber_def, SimpleGraph.edgeRamseyNumber_def,
    isSetEdgeRamsey_one_iff_isEdgeRamsey]

/-- When `s = 1`, `cliqueSetRamseyNumber r 1 k` equals `SimpleGraph.multicolorCliqueRamsey`. -/
@[simp, grind =] theorem cliqueSetRamseyNumber_one (r k : ℕ) :
    cliqueSetRamseyNumber r 1 k = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) := by
  rw [cliqueSetRamseyNumber_def, diagSetRamseyNumber_def, setRamseyNumber_one_eq_edgeRamseyNumber,
    SimpleGraph.multicolorCliqueRamsey_def]

/-- For `1 ≤ s` and finite `W i`, `setRamseyNumber r s G ≤ SimpleGraph.edgeRamseyNumber G`. -/
theorem setRamseyNumber_le_edgeRamseyNumber {r s : ℕ} (hs : 1 ≤ s) {W : Fin r → Type*}
    [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i)) :
    setRamseyNumber r s G ≤ SimpleGraph.edgeRamseyNumber G :=
  (setRamseyNumber_le_iff hs).mpr (isSetEdgeRamsey_top_edgeRamseyNumber hs G)

/-- For `1 ≤ r`, `setRamseyNumber r (r - 1) G = avoidingRamseyNumber r G`. -/
theorem setRamseyNumber_pred_eq_avoidingRamseyNumber {r : ℕ} (hr : 1 ≤ r) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : setRamseyNumber r (r - 1) G = avoidingRamseyNumber r G := by
  simp_rw [setRamseyNumber_def, avoidingRamseyNumber_def,
    isSetEdgeRamsey_pred_iff_isAvoidingEdgeRamsey hr]

/-- For `1 ≤ r`, `setRamseyNumber r (r - 1) G ≤ avoidingRamseyNumber r G`. -/
theorem setRamseyNumber_pred_le_avoidingRamseyNumber {r : ℕ} (hr : 1 ≤ r) {W : Fin r → Type*}
    (G : ∀ i, SimpleGraph (W i)) : setRamseyNumber r (r - 1) G ≤ avoidingRamseyNumber r G :=
  (setRamseyNumber_pred_eq_avoidingRamseyNumber hr G).le

/-! ### 4. Monotonicity Laws for Diagonal Set-Coloring Ramsey Numbers -/

/-- Left monotonicity in the number of colors: for `1 ≤ s`, `s ≤ r`, and a finite graph `G`,
`diagSetRamseyNumber r s G ≤ diagSetRamseyNumber (r + 1) s G`. -/
theorem diagSetRamseyNumber_le_succ_left {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Type*}
    [Finite W] (G : SimpleGraph W) :
    diagSetRamseyNumber r s G ≤ diagSetRamseyNumber (r + 1) s G := by
  rw [diagSetRamseyNumber_le_iff hs]; intro χ
  let χ' : SetEdgeColoring (⊤ : SimpleGraph (Fin (diagSetRamseyNumber (r + 1) s G))) (r + 1) s :=
    fun e ↦ ⟨(χ e).1.map Fin.castSuccEmb, by rw [Finset.card_map, (χ e).2]⟩
  obtain ⟨j, ⟨g⟩⟩ := isSetEdgeRamsey_top_diagSetRamseyNumber hs G χ'
  by_cases hj : j = Fin.last r
  · subst hj
    refine ⟨⟨0, Nat.lt_of_lt_of_le hs hsr⟩, ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, g.injective⟩⟩⟩
    obtain ⟨_, hmem⟩ := (colorGraph_adj χ' (Fin.last r) (g u) (g v)).mp (g.toHom.map_adj huv)
    obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
    exact (Fin.castSucc_lt_last x).ne hx |>.elim
  · have hjlt : j.val < r :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun heq ↦ hj (Fin.ext heq)
    let i : Fin r := ⟨j.val, hjlt⟩
    refine ⟨i, ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, g.injective⟩⟩⟩
    obtain ⟨hadj, hmem⟩ := (colorGraph_adj χ' j (g u) (g v)).mp (g.toHom.map_adj huv)
    obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hmem
    have hxi : x = i := Fin.ext (by simpa using congrArg Fin.val hxj)
    exact ⟨hadj, hxi ▸ hx⟩

/-- Simultaneous step monotonicity in `(r, s)`: for `2 ≤ s` and a finite graph `G`,
`diagSetRamseyNumber r s G ≤ diagSetRamseyNumber (r - 1) (s - 1) G`. -/
theorem diagSetRamseyNumber_le_pred_pred {r s : ℕ} (hs : 2 ≤ s) {W : Type*} [Finite W]
    (G : SimpleGraph W) : diagSetRamseyNumber r s G ≤ diagSetRamseyNumber (r - 1) (s - 1) G := by
  have hs1 : 1 ≤ s := by omega
  have hs' : 1 ≤ s - 1 := by omega
  let emb : Fin (r - 1) ↪ Fin r := Fin.castLEEmb (Nat.sub_le r 1)
  rw [diagSetRamseyNumber_le_iff hs1]; intro χ
  let T : (⊤ : SimpleGraph (Fin (diagSetRamseyNumber (r - 1) (s - 1) G))).edgeSet →
      Finset (Fin r) :=
    fun e ↦ (χ e).1.erase ((χ e).1.max' (Finset.card_pos.mp (card_pos_of_palette hs1 (χ e))))
  have hU_card : ∀ e, (Finset.univ.filter (fun j : Fin (r - 1) ↦ emb j ∈ T e)).card = s - 1 := by
    intro e
    let m := (χ e).1.max' (Finset.card_pos.mp (card_pos_of_palette hs1 (χ e)))
    have hmap : (Finset.univ.filter (fun j : Fin (r - 1) ↦ emb j ∈ T e)).map emb = T e := by
      ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ?_⟩
      have hx_ne : x ≠ m := (Finset.mem_erase.mp hx).1
      have hx_le : x ≤ m := Finset.le_max' (χ e).1 x (Finset.mem_of_mem_erase hx)
      have hx_lt_max : x.val < m.val := Nat.lt_of_le_of_ne hx_le fun hv ↦ hx_ne (Fin.ext hv)
      have hmax_lt : m.val < r := m.isLt
      exact ⟨⟨x.val, by omega⟩, hx, rfl⟩
    rw [← Finset.card_map emb, hmap]
    exact (Finset.card_erase_of_mem (Finset.max'_mem (χ e).1 _)).trans (congrArg (· - 1) (χ e).2)
  let χ' : SetEdgeColoring (⊤ : SimpleGraph (Fin (diagSetRamseyNumber (r - 1) (s - 1) G)))
      (r - 1) (s - 1) :=
    fun e ↦ ⟨Finset.univ.filter (fun j : Fin (r - 1) ↦ emb j ∈ T e), hU_card e⟩
  obtain ⟨j, hj⟩ := isSetEdgeRamsey_top_diagSetRamseyNumber hs' G χ'
  refine ⟨emb j, hj.mono_right fun u v huv ↦ ?_⟩
  obtain ⟨hadj, hmem⟩ := (colorGraph_adj χ' j u v).mp huv
  have hmem' : j ∈ Finset.univ.filter (fun j : Fin (r - 1) ↦ emb j ∈ T ⟨s(u, v), hadj⟩) := hmem
  exact ⟨hadj, Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem').2⟩

/-- Antitonicity of `diagSetRamseyNumber r s G` in `s`: for `2 ≤ s`, `s ≤ r`, and finite `G`,
`diagSetRamseyNumber r s G ≤ diagSetRamseyNumber r (s - 1) G`. -/
theorem diagSetRamseyNumber_le_pred_right {r s : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r) {W : Type*}
    [Finite W] (G : SimpleGraph W) :
    diagSetRamseyNumber r s G ≤ diagSetRamseyNumber r (s - 1) G :=
  (diagSetRamseyNumber_le_succ_left (by omega) hsr G).trans (diagSetRamseyNumber_le_pred_pred hs G)

/-- For `1 ≤ s`, `s ≤ r`, and a finite graph `G`,
`diagSetRamseyNumber r s G ≤ diagSetRamseyNumber r 1 G`. -/
theorem diagSetRamseyNumber_le_one {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Type*} [Finite W]
    (G : SimpleGraph W) : diagSetRamseyNumber r s G ≤ diagSetRamseyNumber r 1 G := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · exact (diagSetRamseyNumber_le_pred_right (by omega) hsr G).trans (ih hk (by omega))

/-- When `s = 1`, `diagSetRamseyNumber r 1 G = SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ G)`. -/
@[simp, grind =] theorem diagSetRamseyNumber_one_eq_edgeRamseyNumber (r : ℕ) {W : Type*}
    (G : SimpleGraph W) :
    diagSetRamseyNumber r 1 G = SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ G) :=
  setRamseyNumber_one_eq_edgeRamseyNumber r (fun _ ↦ G)

/-- Combined upper bound: for `1 ≤ s`, `s ≤ r`, and finite `G`,
`diagSetRamseyNumber r s G ≤ SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ G)`. -/
theorem diagSetRamseyNumber_le_edgeRamseyNumber {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {W : Type*}
    [Finite W] (G : SimpleGraph W) :
    diagSetRamseyNumber r s G ≤ SimpleGraph.edgeRamseyNumber (fun _ : Fin r ↦ G) :=
  (diagSetRamseyNumber_le_one hs hsr G).trans (diagSetRamseyNumber_one_eq_edgeRamseyNumber r G).le

end Papers.arxiv_2505_20652
