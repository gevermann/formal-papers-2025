module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.EdgeWeighting
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.List.Intervals
public import Mathlib.Data.Rat.Floor

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Total Vertex Irregularity Strength and $\{1, s\}$-Labeling Preliminaries

Core definitions, lower bounds, $\{1, s\}$-edge labeling infrastructure, bucketed vertex-extension
builders, wheel neighborhood/degree helpers, and the helm graph carrier for Aleams Barra,
*A Unified Approach to Total Vertex Irregularity Strength* (`arXiv:2506.17922`), under standard
Lean axioms.

## Main declarations

- **Total labelings, edge sums, and vertex weights**:
  `Papers.arxiv_2506_17922.TotalLabeling`, `Papers.arxiv_2506_17922.TotalLabeling.pullback`,
  `Papers.arxiv_2506_17922.TotalLabeling.isoEquiv`, `Papers.arxiv_2506_17922.edgeVertexSum`,
  `Papers.arxiv_2506_17922.vertexWeight`, `Papers.arxiv_2506_17922.mkEdgeLabeling`,
  `Papers.arxiv_2506_17922.mkTotalLabeling`.
- **$k$-irregular total labelings and $\mathrm{tvs}(G)$**:
  `Papers.arxiv_2506_17922.IsTotalKLabeling`,
  `Papers.arxiv_2506_17922.IsTotalVertexIrregularLabeling`,
  `Papers.arxiv_2506_17922.TotalVertexIrregularLabelable`,
  `Papers.arxiv_2506_17922.totalVertexIrregularLabelable_sq_add_one`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength`.
- **$\{1, s\}$-edge labelings, vector helpers, and bucketed labeling builders**:
  `Papers.arxiv_2506_17922.IsOneSEdgeLabeling`, `Papers.arxiv_2506_17922.edgeSumList`,
  `Papers.arxiv_2506_17922.vertLabelList`, `Papers.arxiv_2506_17922.weightList`,
  `Papers.arxiv_2506_17922.intervalVec`, `Papers.arxiv_2506_17922.bucketVertLabel`,
  `Papers.arxiv_2506_17922.exists_labeling_of_bucket_cover`,
  `Papers.arxiv_2506_17922.exists_labeling_of_bucket_cover_erase_center`.
- **Bača–Jendrol'–Miller–Ryan lower bound and degree-subset bounds**:
  `Papers.arxiv_2506_17922.ceil_div_nat_eq`, `Papers.arxiv_2506_17922.ceil_div_le_iff_mul`,
  `Papers.arxiv_2506_17922.card_add_le_of_degree_bounds`,
  `Papers.arxiv_2506_17922.ceil_card_add_div_le_totalVertexIrregularityStrength`,
  `Papers.arxiv_2506_17922.ceil_card_add_div_le_of_degree_eq`,
  `Papers.arxiv_2506_17922.baca_lower_bound`, `Papers.arxiv_2506_17922.baca_lower_bound_nat`,
  `Papers.arxiv_2506_17922.baca_lower_bound_of_isRegularOfDegree`.
- **Wheel degree helpers and helm ($H_n$) graph carrier**:
  `Papers.arxiv_2506_17922.neighborFinset_wheelGraph_none`,
  `Papers.arxiv_2506_17922.degree_wheelGraph_some`,
  `Papers.arxiv_2506_17922.HelmVertex`, `Papers.arxiv_2506_17922.helmGraph`, and their
  adjacency, decidability, cardinality, neighborhood, and degree APIs.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`:
- Section 1 (lines 181–195): total labelings $\lambda : V(G) \cup E(G) \to \mathbb{N}$, edge-induced
  vertex sums $\omega_E(v)$, vertex weights $\mathrm{wt}(v) = \omega_E(v) + \lambda(v)$,
  $k$-irregular total labelings, and $\mathrm{tvs}(G)$.
- Section 2 (lines 204–236): $\{1, s\}$-edge labelings, vector/interval evaluation notation
  $\omega_E(\mathbf{U})$, $\lambda(\mathbf{U})$, $\mathrm{wt}(\mathbf{U})$, $\mathbf{[a, b]}$,
  and the general degree lower bound $\mathrm{tvs}(G) \ge \lceil (n + \delta) / (\Delta + 1) \rceil$
  (`\label{lbound}`, Theorem 2.1).
- Section 3.2 (lines 370–375) and Section 3.3 (line 473): wheel neighborhood/degree APIs (reusing
  `SimpleGraph.wheelGraph` from `PaperLib.Combinatorics.FailedZeroForcing.Products`) and the
  helm graph $H_n$. (Prism graphs $D_n$ reuse canonical `SimpleGraph.prismGraph` from
  `PaperLib.Combinatorics.PerfectMatchingHamiltonian.Prism` in `PrismsAndWheels.lean`.)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_17922

open scoped Finset SimpleGraph

/-! ### 1. Total Labelings, Edge-Induced Vertex Sums, and Vertex Weights -/

/-- A *total labeling* of a simple graph `G` with labels in `M`, pairing a vertex map
`vertLabel : V → M` with a symmetric edge map `edgeLabel : G.EdgeLabeling M`. -/
@[ext]
structure TotalLabeling {V : Type*} (G : SimpleGraph V) (M : Type*) where
  /-- Label assigned to each vertex of `G`. -/
  vertLabel : V → M
  /-- Label assigned to each undirected edge of `G`. -/
  edgeLabel : G.EdgeLabeling M

@[simp]
lemma TotalLabeling.vertLabel_mk {V M : Type*} {G : SimpleGraph V} (vert : V → M)
    (edge : G.EdgeLabeling M) : (TotalLabeling.mk vert edge).vertLabel = vert := rfl

@[simp]
lemma TotalLabeling.edgeLabel_mk {V M : Type*} {G : SimpleGraph V} (vert : V → M)
    (edge : G.EdgeLabeling M) : (TotalLabeling.mk vert edge).edgeLabel = edge := rfl

/-- Pull back a total labeling of `H` along a graph isomorphism `e : G ≃g H`. -/
def TotalLabeling.pullback {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling H M) : TotalLabeling G M where
  vertLabel v := lam.vertLabel (e v)
  edgeLabel := lam.edgeLabel.pullback e.toHom

@[simp, grind =]
lemma TotalLabeling.pullback_vertLabel {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling H M) (v : V) :
    (lam.pullback e).vertLabel v = lam.vertLabel (e v) := rfl

@[simp, grind =]
lemma TotalLabeling.pullback_edgeLabel {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling H M) :
    (lam.pullback e).edgeLabel = lam.edgeLabel.pullback e.toHom := rfl

@[simp]
lemma TotalLabeling.pullback_refl {V M : Type*} {G : SimpleGraph V} (lam : TotalLabeling G M) :
    lam.pullback SimpleGraph.Iso.refl = lam := by
  ext <;> rfl

lemma TotalLabeling.pullback_symm_pullback {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling H M) :
    (lam.pullback e).pullback e.symm = lam := by
  refine TotalLabeling.ext (by ext w; simp) ?_
  refine SimpleGraph.EdgeLabeling.ext_get fun u v huv ↦ ?_
  change (lam.edgeLabel.pullback e.toHom).get (e.symm u) (e.symm v) _ = lam.edgeLabel.get u v huv
  change lam.edgeLabel.get (e (e.symm u)) (e (e.symm v)) _ = lam.edgeLabel.get u v huv
  simp only [SimpleGraph.EdgeLabeling.get_eq, e.apply_symm_apply]

/-- Equivalence of total labelings induced by a graph isomorphism `e : G ≃g H`. -/
def TotalLabeling.isoEquiv {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : TotalLabeling G M ≃ TotalLabeling H M where
  toFun := TotalLabeling.pullback e.symm
  invFun := TotalLabeling.pullback e
  left_inv lam := by simpa using TotalLabeling.pullback_symm_pullback e.symm lam
  right_inv lam := TotalLabeling.pullback_symm_pullback e lam

@[simp]
lemma TotalLabeling.isoEquiv_apply {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling G M) :
    TotalLabeling.isoEquiv e lam = lam.pullback e.symm := rfl

@[simp]
lemma TotalLabeling.isoEquiv_symm_apply {V W M : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : TotalLabeling H M) :
    (TotalLabeling.isoEquiv e).symm lam = lam.pullback e := rfl

/-- The *vertex sum* $\omega_E(v) = \sum_{vw \in E(G)} \lambda(vw)$ of a vertex `v` under a total
labeling `lam`, defined as `lam.edgeLabel.weightedDegree v`. -/
def edgeVertexSum {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) : M :=
  lam.edgeLabel.weightedDegree v

lemma edgeVertexSum_def {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) :
    edgeVertexSum lam v = lam.edgeLabel.weightedDegree v := rfl

/-- Expansion of `edgeVertexSum` as a sum over all vertices of `V`. -/
theorem edgeVertexSum_eq_sum_univ {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) :
    edgeVertexSum lam v = ∑ w : V, if h : G.Adj v w then lam.edgeLabel.get v w h else 0 :=
  lam.edgeLabel.weightedDegree_eq_sum_univ v

/-- `edgeVertexSum` is independent of the `DecidableRel G.Adj` instance. -/
theorem edgeVertexSum_congr_decidable {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @edgeVertexSum V M _ G d₁ _ lam v = @edgeVertexSum V M _ G d₂ _ lam v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Two total labelings agreeing on all edges incident to `v` have equal `edgeVertexSum` at `v`. -/
theorem edgeVertexSum_congr_of_get {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] {lam₁ lam₂ : TotalLabeling G M} {v : V}
    (h : ∀ w, ∀ hadj : G.Adj v w, lam₁.edgeLabel.get v w hadj = lam₂.edgeLabel.get v w hadj) :
    edgeVertexSum lam₁ v = edgeVertexSum lam₂ v :=
  SimpleGraph.EdgeLabeling.weightedDegree_congr_of_get h

/-- If `v` has a unique neighbor `w` in `G`, `edgeVertexSum lam v` equals the label of `s(v, w)`. -/
theorem edgeVertexSum_of_unique_adj {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) {v w : V} (hvw : G.Adj v w)
    (huniq : ∀ u, G.Adj v u → u = w) :
    edgeVertexSum lam v = lam.edgeLabel.get v w hvw :=
  lam.edgeLabel.weightedDegree_of_unique_adj hvw huniq

@[simp, grind =]
theorem edgeVertexSum_bot {V M : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    [AddCommMonoid M] (lam : TotalLabeling (⊥ : SimpleGraph V) M) (v : V) :
    edgeVertexSum lam v = 0 :=
  SimpleGraph.EdgeLabeling.weightedDegree_bot lam.edgeLabel v

@[simp, grind =]
theorem edgeVertexSum_pullback {V W M : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (lam : TotalLabeling H M) (v : V) :
    edgeVertexSum (lam.pullback e) v = edgeVertexSum lam (e v) :=
  e.weightedDegree_pullback lam.edgeLabel v

/-- The *weight* $\mathrm{wt}(v) = \omega_E(v) + \lambda(v)$ of a vertex `v` under `lam`. -/
def vertexWeight {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) : M :=
  edgeVertexSum lam v + lam.vertLabel v

lemma vertexWeight_def {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) :
    vertexWeight lam v = edgeVertexSum lam v + lam.vertLabel v := rfl

@[simp, grind =]
lemma vertexWeight_apply {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) :
    vertexWeight lam v = edgeVertexSum lam v + lam.vertLabel v := rfl

/-- `vertexWeight` is independent of the `DecidableRel G.Adj` instance. -/
theorem vertexWeight_congr_decidable {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [AddCommMonoid M] (lam : TotalLabeling G M) (v : V) (d₁ d₂ : DecidableRel G.Adj) :
    @vertexWeight V M _ G d₁ _ lam v = @vertexWeight V M _ G d₂ _ lam v := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Graph isomorphisms intertwine `vertexWeight` with `TotalLabeling.pullback`. -/
theorem vertexWeight_pullback {V W M : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] [AddCommMonoid M]
    (e : G ≃g H) (lam : TotalLabeling H M) (v : V) :
    vertexWeight (lam.pullback e) v = vertexWeight lam (e v) := by simp

/-- Construct an `EdgeLabeling G M` from a binary vertex map `edge : V → V → M` symmetric on
adjacent pairs of `G`. -/
def mkEdgeLabeling {V M : Type*} {G : SimpleGraph V} (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) : G.EdgeLabeling M :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ edge u v) (fun u v h ↦ hedge v u h.symm)

@[simp, grind =]
lemma mkEdgeLabeling_get {V M : Type*} {G : SimpleGraph V} (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) (u v : V) (h : G.Adj u v) :
    (mkEdgeLabeling edge hedge).get u v h = edge u v := rfl

@[simp, grind =]
lemma mkEdgeLabeling_apply_mk {V M : Type*} {G : SimpleGraph V} (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) (u v : V) (h : G.Adj u v) :
    mkEdgeLabeling edge hedge ⟨s(u, v), h⟩ = edge u v := rfl

/-- Quantifying a predicate over all edges of `mkEdgeLabeling` reduces to quantifying over ordered
adjacent pairs. -/
theorem forall_edgeSet_mkEdgeLabeling_iff {V M : Type*} {G : SimpleGraph V} {edge : V → V → M}
    {hedge : ∀ u v, G.Adj u v → edge u v = edge v u} {P : M → Prop} :
    (∀ e : G.edgeSet, P ((mkEdgeLabeling edge hedge : G.edgeSet → M) e)) ↔
      ∀ u v, G.Adj u v → P (edge u v) := by
  refine ⟨fun h u v huv ↦ h ⟨s(u, v), huv⟩, fun h ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact h u v he

@[simp, grind =]
theorem weightedDegree_mkEdgeLabeling {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) (v : V) :
    (mkEdgeLabeling edge hedge).weightedDegree v = ∑ w ∈ G.neighborFinset v, edge v w := by
  rw [SimpleGraph.EdgeLabeling.weightedDegree_def]
  simp only [mkEdgeLabeling_get]
  exact Finset.sum_attach (G.neighborFinset v) (fun w ↦ edge v w)

/-- Construct a `TotalLabeling G M` from `(vert : V → M)` and `(edge : V → V → M)` symmetric on
adjacent vertices of `G`, enabling `attach`-free sums over `G.neighborFinset v`. -/
def mkTotalLabeling {V M : Type*} {G : SimpleGraph V} (vert : V → M) (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) : TotalLabeling G M where
  vertLabel := vert
  edgeLabel := mkEdgeLabeling edge hedge

@[simp, grind =]
lemma mkTotalLabeling_vertLabel {V M : Type*} {G : SimpleGraph V} (vert : V → M)
    (edge : V → V → M) (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) :
    (mkTotalLabeling vert edge hedge).vertLabel = vert := rfl

@[simp, grind =]
lemma mkTotalLabeling_edgeLabel {V M : Type*} {G : SimpleGraph V} (vert : V → M)
    (edge : V → V → M) (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) :
    (mkTotalLabeling vert edge hedge).edgeLabel = mkEdgeLabeling edge hedge := rfl

@[simp, grind =]
theorem edgeVertexSum_mkTotalLabeling {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (vert : V → M) (edge : V → V → M)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) (v : V) :
    edgeVertexSum (mkTotalLabeling vert edge hedge) v = ∑ w ∈ G.neighborFinset v, edge v w :=
  weightedDegree_mkEdgeLabeling edge hedge v

/-! ### 2. $k$-Irregular Total Labelings and Total Vertex Irregularity Strength -/

/-- A total labeling `lam : TotalLabeling G ℕ` is a *total $k$-labeling* if `1 ≤ k` and all vertex
and edge labels lie in `{1, ..., k}`. Including `1 ≤ k` preserves positivity on empty graphs. -/
def IsTotalKLabeling {V : Type*} {G : SimpleGraph V} (k : ℕ) (lam : TotalLabeling G ℕ) : Prop :=
  1 ≤ k ∧ (∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ k) ∧
    (∀ e : G.edgeSet, 1 ≤ lam.edgeLabel e ∧ lam.edgeLabel e ≤ k)

lemma isTotalKLabeling_def {V : Type*} {G : SimpleGraph V} (k : ℕ) (lam : TotalLabeling G ℕ) :
    IsTotalKLabeling k lam =
      (1 ≤ k ∧ (∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ k) ∧
        (∀ e : G.edgeSet, 1 ≤ lam.edgeLabel e ∧ lam.edgeLabel e ≤ k)) := rfl

@[simp, grind =]
lemma isTotalKLabeling_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {lam : TotalLabeling G ℕ} :
    IsTotalKLabeling k lam ↔
      1 ≤ k ∧ (∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ k) ∧
        (∀ e : G.edgeSet, 1 ≤ lam.edgeLabel e ∧ lam.edgeLabel e ≤ k) := Iff.rfl

/-- On a nonempty vertex type `V`, `1 ≤ k` in `IsTotalKLabeling` is automatic from vertex bounds. -/
theorem isTotalKLabeling_iff_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} :
    IsTotalKLabeling k lam ↔
      (∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ k) ∧
        (∀ e : G.edgeSet, 1 ≤ lam.edgeLabel e ∧ lam.edgeLabel e ≤ k) := by
  rw [isTotalKLabeling_iff, and_iff_right_iff_imp]
  intro ⟨hv, _⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (hv v).1.trans (hv v).2

lemma IsTotalKLabeling.one_le_bound {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) : 1 ≤ k := h.1

lemma IsTotalKLabeling.one_le_vertLabel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) (v : V) :
    1 ≤ lam.vertLabel v := (h.2.1 v).1

lemma IsTotalKLabeling.vertLabel_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) (v : V) :
    lam.vertLabel v ≤ k := (h.2.1 v).2

lemma IsTotalKLabeling.one_le_edgeLabel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) (e : G.edgeSet) :
    1 ≤ lam.edgeLabel e := (h.2.2 e).1

lemma IsTotalKLabeling.edgeLabel_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) (e : G.edgeSet) :
    lam.edgeLabel e ≤ k := (h.2.2 e).2

lemma IsTotalKLabeling.one_le_get {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) {u v : V} (huv : G.Adj u v) :
    1 ≤ lam.edgeLabel.get u v huv := h.one_le_edgeLabel ⟨s(u, v), huv⟩

lemma IsTotalKLabeling.get_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {lam : TotalLabeling G ℕ} (h : IsTotalKLabeling k lam) {u v : V} (huv : G.Adj u v) :
    lam.edgeLabel.get u v huv ≤ k := h.edgeLabel_le ⟨s(u, v), huv⟩

/-- Monotonicity of `IsTotalKLabeling` in the label bound `k`. -/
theorem IsTotalKLabeling.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ} {lam : TotalLabeling G ℕ}
    (h : IsTotalKLabeling k lam) (hkl : k ≤ l) :
    IsTotalKLabeling l lam :=
  ⟨h.1.trans hkl,
    fun v ↦ ⟨(h.2.1 v).1, (h.2.1 v).2.trans hkl⟩,
    fun e ↦ ⟨(h.2.2 e).1, (h.2.2 e).2.trans hkl⟩⟩

/-- Graph isomorphisms preserve and reflect `IsTotalKLabeling` under `TotalLabeling.pullback`. -/
theorem isTotalKLabeling_pullback_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {lam : TotalLabeling H ℕ} :
    IsTotalKLabeling k (lam.pullback e) ↔ IsTotalKLabeling k lam := by
  rw [isTotalKLabeling_iff, isTotalKLabeling_iff]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩
  · exact e.isKWeighting_pullback_iff lam.edgeLabel k

/-- Characterization of `IsTotalKLabeling` on `mkTotalLabeling` via ordered adjacent pairs. -/
theorem isTotalKLabeling_mkTotalLabeling_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {vert : V → ℕ} {edge : V → V → ℕ} {hedge : ∀ u v, G.Adj u v → edge u v = edge v u} :
    IsTotalKLabeling k (mkTotalLabeling vert edge hedge) ↔
      1 ≤ k ∧ (∀ v : V, 1 ≤ vert v ∧ vert v ≤ k) ∧
        (∀ u v : V, G.Adj u v → 1 ≤ edge u v ∧ edge u v ≤ k) := by
  rw [isTotalKLabeling_iff, mkTotalLabeling_vertLabel, mkTotalLabeling_edgeLabel]
  exact and_congr_right' (and_congr_right'
    (forall_edgeSet_mkEdgeLabeling_iff (P := fun x ↦ 1 ≤ x ∧ x ≤ k)))

/-- A total labeling `lam : TotalLabeling G ℕ` is *total vertex $k$-irregular* if it is a total
$k$-labeling and all vertices of `G` receive distinct total weights `vertexWeight lam`. -/
def IsTotalVertexIrregularLabeling {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (lam : TotalLabeling G ℕ) : Prop :=
  IsTotalKLabeling k lam ∧ Function.Injective (vertexWeight lam)

lemma isTotalVertexIrregularLabeling_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (k : ℕ) (lam : TotalLabeling G ℕ) :
    IsTotalVertexIrregularLabeling k lam =
      (IsTotalKLabeling k lam ∧ Function.Injective (vertexWeight lam)) := rfl

@[simp, grind =]
lemma isTotalVertexIrregularLabeling_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ} :
    IsTotalVertexIrregularLabeling k lam ↔
      IsTotalKLabeling k lam ∧ Function.Injective (vertexWeight lam) := Iff.rfl

/-- Characterization of `IsTotalVertexIrregularLabeling` on `[Nonempty V]`, omitting `1 ≤ k`. -/
theorem isTotalVertexIrregularLabeling_iff_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ} :
    IsTotalVertexIrregularLabeling k lam ↔
      ((∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ k) ∧
        (∀ e : G.edgeSet, 1 ≤ lam.edgeLabel e ∧ lam.edgeLabel e ≤ k)) ∧
      Function.Injective (vertexWeight lam) := by
  rw [isTotalVertexIrregularLabeling_iff, isTotalKLabeling_iff_of_nonempty]

lemma IsTotalVertexIrregularLabeling.isTotalKLabeling {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ}
    (h : IsTotalVertexIrregularLabeling k lam) : IsTotalKLabeling k lam := h.1

lemma IsTotalVertexIrregularLabeling.injective_vertexWeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ}
    (h : IsTotalVertexIrregularLabeling k lam) : Function.Injective (vertexWeight lam) := h.2

theorem IsTotalVertexIrregularLabeling.vertexWeight_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ}
    (h : IsTotalVertexIrregularLabeling k lam) {u v : V} (hne : u ≠ v) :
    vertexWeight lam u ≠ vertexWeight lam v :=
  fun heq ↦ hne (h.2 heq)

/-- `IsTotalVertexIrregularLabeling` is independent of the `DecidableRel G.Adj` instance. -/
theorem isTotalVertexIrregularLabeling_congr_decidable {V : Type*} [Fintype V]
    {G : SimpleGraph V} (k : ℕ) (lam : TotalLabeling G ℕ) (d₁ d₂ : DecidableRel G.Adj) :
    @IsTotalVertexIrregularLabeling V _ G d₁ k lam ↔
      @IsTotalVertexIrregularLabeling V _ G d₂ k lam := by
  cases Subsingleton.elim d₁ d₂; rfl

/-- Monotonicity of `IsTotalVertexIrregularLabeling` in the label bound `k`. -/
theorem IsTotalVertexIrregularLabeling.mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k l : ℕ} {lam : TotalLabeling G ℕ}
    (h : IsTotalVertexIrregularLabeling k lam) (hkl : k ≤ l) :
    IsTotalVertexIrregularLabeling l lam :=
  ⟨h.1.mono hkl, h.2⟩

/-- Graph isomorphisms preserve and reflect `IsTotalVertexIrregularLabeling` under pullback. -/
theorem isTotalVertexIrregularLabeling_pullback_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {k : ℕ} {lam : TotalLabeling H ℕ} :
    IsTotalVertexIrregularLabeling k (lam.pullback e) ↔ IsTotalVertexIrregularLabeling k lam := by
  rw [isTotalVertexIrregularLabeling_iff, isTotalVertexIrregularLabeling_iff,
    isTotalKLabeling_pullback_iff]
  refine and_congr_right' ⟨fun hinj u v huv ↦ ?_, fun hinj u v huv ↦ ?_⟩
  · have h := hinj (a₁ := e.symm u) (a₂ := e.symm v) (by
      simpa only [vertexWeight_pullback, e.apply_symm_apply] using huv)
    simpa using congrArg e h
  · rw [vertexWeight_pullback, vertexWeight_pullback] at huv
    exact e.injective (hinj huv)

/-- `DecidableRel`-independent predicate asserting that `G` admits a $k$-irregular labeling. -/
def TotalVertexIrregularLabelable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∃ lam : TotalLabeling G ℕ, IsTotalVertexIrregularLabeling k lam

lemma totalVertexIrregularLabelable_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    TotalVertexIrregularLabelable G k =
      (let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        ∃ lam : TotalLabeling G ℕ, IsTotalVertexIrregularLabeling k lam) := rfl

@[simp, grind =]
theorem totalVertexIrregularLabelable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} :
    TotalVertexIrregularLabelable G k ↔
      ∃ lam : TotalLabeling G ℕ, IsTotalVertexIrregularLabeling k lam := by
  rw [totalVertexIrregularLabelable_def]
  exact exists_congr fun lam ↦ isTotalVertexIrregularLabeling_congr_decidable k lam _ _

/-- Monotonicity of `TotalVertexIrregularLabelable` in `k`. -/
theorem TotalVertexIrregularLabelable.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k l : ℕ}
    (hk : TotalVertexIrregularLabelable G k) (hkl : k ≤ l) :
    TotalVertexIrregularLabelable G l := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨lam, hlam⟩ := totalVertexIrregularLabelable_iff.mp hk
  exact totalVertexIrregularLabelable_iff.mpr ⟨lam, hlam.mono hkl⟩

/-- No simple graph admits a $0$-irregular total labeling. -/
theorem not_totalVertexIrregularLabelable_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ¬ TotalVertexIrregularLabelable G 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [totalVertexIrregularLabelable_iff]
  rintro ⟨_, hlam⟩
  have := hlam.isTotalKLabeling.one_le_bound
  omega

/-- Graph isomorphisms preserve and reflect `TotalVertexIrregularLabelable`. -/
theorem totalVertexIrregularLabelable_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    TotalVertexIrregularLabelable G k ↔ TotalVertexIrregularLabelable H k := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  rw [totalVertexIrregularLabelable_iff, totalVertexIrregularLabelable_iff]
  refine ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam.pullback e.symm,
      (isTotalVertexIrregularLabeling_pullback_iff e.symm).mpr hlam⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨lam.pullback e,
      (isTotalVertexIrregularLabeling_pullback_iff e).mpr hlam⟩⟩

/-- Finite existence: every finite simple graph `G` on `n = Fintype.card V` vertices admits an
`(n ^ 2 + 1)`-irregular total labeling by assigning label `1` to all edges and spacing vertex
labels by multiples of `n`. -/
theorem totalVertexIrregularLabelable_sq_add_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TotalVertexIrregularLabelable G (Fintype.card V ^ 2 + 1) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [totalVertexIrregularLabelable_iff]
  set n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let lam : TotalLabeling G ℕ :=
    mkTotalLabeling (fun v ↦ (e v).val * n + 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  refine ⟨lam, ?_, ?_⟩
  · rw [isTotalKLabeling_mkTotalLabeling_iff]
    refine ⟨by omega, fun v ↦ ⟨by omega, ?_⟩, fun _ _ _ ↦ ⟨le_rfl, by omega⟩⟩
    have hle : (e v).val * n ≤ n * n := Nat.mul_le_mul_right n (e v).isLt.le
    simpa only [sq] using Nat.add_le_add_right hle 1
  · intro u v huv
    have hsum : ∀ x : V, edgeVertexSum lam x = G.degree x := fun x ↦ by
      simp [lam, SimpleGraph.card_neighborFinset_eq_degree]
    simp only [vertexWeight_apply, hsum, lam, mkTotalLabeling_vertLabel] at huv
    have hdu : G.degree u < n := G.degree_lt_card_verts u
    have hdv : G.degree v < n := G.degree_lt_card_verts v
    have heq : (e u).val = (e v).val := by
      rcases lt_trichotomy (e u).val (e v).val with hlt | heq | hgt
      · have hmul : ((e u).val + 1) * n ≤ (e v).val * n := Nat.mul_le_mul_right n hlt
        rw [add_mul, one_mul] at hmul; omega
      · exact heq
      · have hmul : ((e v).val + 1) * n ≤ (e u).val * n := Nat.mul_le_mul_right n hgt
        rw [add_mul, one_mul] at hmul; omega
    exact e.injective (Fin.ext heq)

/-- The *total vertex irregularity strength* $\mathrm{tvs}(G)$ of a finite simple graph `G`: the
minimum positive integer `k` for which `G` admits a $k$-irregular total labeling. -/
noncomputable def totalVertexIrregularityStrength {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | TotalVertexIrregularLabelable G k}

lemma totalVertexIrregularityStrength_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totalVertexIrregularityStrength G = sInf {k : ℕ | TotalVertexIrregularLabelable G k} := rfl

/-- Attainment: every finite simple graph `G` is `(totalVertexIrregularityStrength G)`-labelable. -/
theorem totalVertexIrregularityStrength_spec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    TotalVertexIrregularLabelable G (totalVertexIrregularityStrength G) :=
  Nat.sInf_mem (s := {k : ℕ | TotalVertexIrregularLabelable G k})
    ⟨Fintype.card V ^ 2 + 1, totalVertexIrregularLabelable_sq_add_one G⟩

/-- Explicit witness: every finite simple graph `G` admits a
`(totalVertexIrregularityStrength G)`-irregular total labeling. -/
theorem exists_isTotalVertexIrregularLabeling {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ lam : TotalLabeling G ℕ,
      IsTotalVertexIrregularLabeling (totalVertexIrregularityStrength G) lam :=
  totalVertexIrregularLabelable_iff.mp (totalVertexIrregularityStrength_spec G)

/-- Upper-bound rule: `TotalVertexIrregularLabelable G k` implies
`totalVertexIrregularityStrength G ≤ k`. -/
theorem totalVertexIrregularityStrength_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : TotalVertexIrregularLabelable G k) :
    totalVertexIrregularityStrength G ≤ k :=
  Nat.sInf_le hk

/-- Upper-bound rule from a concrete $k$-irregular total labeling `lam`. -/
theorem totalVertexIrregularityStrength_le_of_labeling {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ}
    (hlam : IsTotalVertexIrregularLabeling k lam) :
    totalVertexIrregularityStrength G ≤ k :=
  totalVertexIrregularityStrength_le (totalVertexIrregularLabelable_iff.mpr ⟨lam, hlam⟩)

@[simp, grind =]
theorem totalVertexIrregularityStrength_le_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} :
    totalVertexIrregularityStrength G ≤ k ↔ TotalVertexIrregularLabelable G k :=
  ⟨fun h ↦ (totalVertexIrregularityStrength_spec G).mono h, totalVertexIrregularityStrength_le⟩

theorem le_totalVertexIrregularityStrength_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} :
    k ≤ totalVertexIrregularityStrength G ↔ ∀ l < k, ¬ TotalVertexIrregularLabelable G l :=
  ⟨fun hk _ hlt hl ↦
      absurd (totalVertexIrregularityStrength_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt (totalVertexIrregularityStrength_spec G)⟩

/-- Lower-bound principle: if `k ≤ l` holds for every $l$-irregular total labeling of `G`, then
`k ≤ totalVertexIrregularityStrength G`. -/
theorem le_totalVertexIrregularityStrength_of_forall {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ}
    (h : ∀ l : ℕ, ∀ lam : TotalLabeling G ℕ, IsTotalVertexIrregularLabeling l lam → k ≤ l) :
    k ≤ totalVertexIrregularityStrength G := by
  obtain ⟨lam, hlam⟩ := exists_isTotalVertexIrregularLabeling G
  exact h _ lam hlam

theorem totalVertexIrregularityStrength_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} :
    totalVertexIrregularityStrength G = k ↔
      TotalVertexIrregularLabelable G k ∧ ∀ l < k, ¬ TotalVertexIrregularLabelable G l := by
  rw [le_antisymm_iff, totalVertexIrregularityStrength_le_iff,
    le_totalVertexIrregularityStrength_iff]

/-- Every finite simple graph has `1 ≤ totalVertexIrregularityStrength G`. -/
theorem one_le_totalVertexIrregularityStrength {V : Type*} [Fintype V] (G : SimpleGraph V) :
    1 ≤ totalVertexIrregularityStrength G :=
  le_totalVertexIrregularityStrength_iff.mpr fun l hl ↦ by
    obtain rfl : l = 0 := by omega
    exact not_totalVertexIrregularLabelable_zero G

/-- Graph isomorphisms preserve `totalVertexIrregularityStrength`. -/
theorem totalVertexIrregularityStrength_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    totalVertexIrregularityStrength G = totalVertexIrregularityStrength H := by
  simp only [totalVertexIrregularityStrength_def, totalVertexIrregularLabelable_iff_of_iso e]

/-- Tightness helper: matching lower bound `k ≤ totalVertexIrregularityStrength G` and
$k$-labelability give `totalVertexIrregularityStrength G = k`. -/
theorem totalVertexIrregularityStrength_eq_of_le_of_labelable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hle : k ≤ totalVertexIrregularityStrength G)
    (hlab : TotalVertexIrregularLabelable G k) :
    totalVertexIrregularityStrength G = k :=
  le_antisymm (totalVertexIrregularityStrength_le hlab) hle

/-- Tightness helper from a concrete $k$-irregular total labeling `lam`. -/
theorem totalVertexIrregularityStrength_eq_of_le_of_labeling {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ}
    (hle : k ≤ totalVertexIrregularityStrength G) (hlam : IsTotalVertexIrregularLabeling k lam) :
    totalVertexIrregularityStrength G = k :=
  le_antisymm (totalVertexIrregularityStrength_le_of_labeling hlam) hle

/-- Benchmark evaluation on the edgeless graph `⊥` over a nonempty finite vertex type:
`totalVertexIrregularityStrength ⊥ = Fintype.card V`. -/
theorem totalVertexIrregularityStrength_bot_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    totalVertexIrregularityStrength (⊥ : SimpleGraph V) = Fintype.card V := by
  let _ : DecidableRel (⊥ : SimpleGraph V).Adj := inferInstance
  refine totalVertexIrregularityStrength_eq_of_le_of_labelable ?_ ?_
  · refine le_totalVertexIrregularityStrength_of_forall fun l lam hlam ↦ ?_
    let f : V → Fin l := fun v ↦
      ⟨lam.vertLabel v - 1, by
        have := hlam.isTotalKLabeling.one_le_vertLabel v
        have := hlam.isTotalKLabeling.vertLabel_le v; omega⟩
    have hfinj : Function.Injective f := fun u v huv ↦ by
      have hval : lam.vertLabel u - 1 = lam.vertLabel v - 1 := congrArg Fin.val huv
      have hu := hlam.isTotalKLabeling.one_le_vertLabel u
      have hv := hlam.isTotalKLabeling.one_le_vertLabel v
      exact hlam.injective_vertexWeight (by
        simp only [vertexWeight_apply, edgeVertexSum_bot]; omega)
    simpa using Fintype.card_le_of_injective f hfinj
  · rw [totalVertexIrregularLabelable_iff]
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨mkTotalLabeling (fun v ↦ (e v).val + 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl), ?_, ?_⟩
    · rw [isTotalKLabeling_mkTotalLabeling_iff]
      exact ⟨Fintype.card_pos, fun v ↦ ⟨by omega, by have := (e v).isLt; omega⟩,
        fun _ _ h ↦ False.elim h⟩
    · intro u v huv
      simp only [vertexWeight_apply, edgeVertexSum_bot, zero_add, mkTotalLabeling_vertLabel] at huv
      exact e.injective (Fin.ext (by omega))

/-! ### 3. $\{1, s\}$-Edge Labelings, Vector Notation, and Bucketed Builders -/

/-- A *$\{1, s\}$-edge labeling* of `G` assigns every edge of `G` either `1` or `s`. -/
def IsOneSEdgeLabeling {V : Type*} {G : SimpleGraph V} (s : ℕ) (ω : G.EdgeLabeling ℕ) : Prop :=
  ∀ e : G.edgeSet, ω e = 1 ∨ ω e = s

lemma isOneSEdgeLabeling_def {V : Type*} {G : SimpleGraph V} (s : ℕ) (ω : G.EdgeLabeling ℕ) :
    IsOneSEdgeLabeling s ω = (∀ e : G.edgeSet, ω e = 1 ∨ ω e = s) := rfl

@[simp, grind =]
lemma isOneSEdgeLabeling_iff {V : Type*} {G : SimpleGraph V} {s : ℕ} {ω : G.EdgeLabeling ℕ} :
    IsOneSEdgeLabeling s ω ↔ ∀ e : G.edgeSet, ω e = 1 ∨ ω e = s := Iff.rfl

theorem isOneSEdgeLabeling_mkEdgeLabeling_iff {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {edge : V → V → ℕ} {hedge : ∀ u v, G.Adj u v → edge u v = edge v u} :
    IsOneSEdgeLabeling s (mkEdgeLabeling edge hedge) ↔
      ∀ u v : V, G.Adj u v → edge u v = 1 ∨ edge u v = s := by
  rw [isOneSEdgeLabeling_iff]
  exact forall_edgeSet_mkEdgeLabeling_iff (P := fun x ↦ x = 1 ∨ x = s)

/-- When `1 ≤ s`, every edge label in a $\{1, s\}$-edge labeling lies in `{1, ..., s}`. -/
lemma IsOneSEdgeLabeling.bounds {V : Type*} {G : SimpleGraph V} {s : ℕ} {ω : G.EdgeLabeling ℕ}
    (hs : 1 ≤ s) (hω : IsOneSEdgeLabeling s ω) (e : G.edgeSet) :
    1 ≤ ω e ∧ ω e ≤ s := by
  rcases hω e with he | he <;> omega

/-- Extending a $\{1, s\}$-edge labeling by vertex labels in `{1, ..., s}` (with `1 ≤ s`) yields a
total $s$-labeling. -/
theorem isTotalKLabeling_of_isOneSEdgeLabeling {V : Type*} {G : SimpleGraph V} {s : ℕ}
    {lam : TotalLabeling G ℕ} (hs : 1 ≤ s) (he : IsOneSEdgeLabeling s lam.edgeLabel)
    (hv : ∀ v : V, 1 ≤ lam.vertLabel v ∧ lam.vertLabel v ≤ s) :
    IsTotalKLabeling s lam :=
  ⟨hs, hv, he.bounds hs⟩

/-- Edge-sum formula for a $\{1, s\}$-edge labeling given by an indicator predicate `p` on
neighbors of `v`. -/
theorem edgeVertexSum_mkTotalLabeling_of_ite {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (vert : V → ℕ) (edge : V → V → ℕ)
    (hedge : ∀ u v, G.Adj u v → edge u v = edge v u) (v : V) (p : V → Prop) [DecidablePred p]
    (s : ℕ) (hval : ∀ w ∈ G.neighborFinset v, edge v w = if p w then s else 1) :
    edgeVertexSum (mkTotalLabeling vert edge hedge) v =
      (G.degree v - #{w ∈ G.neighborFinset v | p w}) + s * #{w ∈ G.neighborFinset v | p w} := by
  rw [edgeVertexSum_mkTotalLabeling, Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  set pos := Finset.filter p (G.neighborFinset v)
  set neg := Finset.filter (fun w ↦ ¬ p w) (G.neighborFinset v)
  have hpart : #pos + #neg = G.degree v := by
    rw [Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree v]
  have hneg : #neg = G.degree v - #pos := by omega
  rw [hneg, mul_comm #pos s, add_comm]

/-- Vector of edge-induced vertex sums $\omega_E(\mathbf{U})$ along an ordered vertex list `U`. -/
def edgeSumList {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) : List M :=
  U.map (edgeVertexSum lam)

lemma edgeSumList_def {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) :
    edgeSumList lam U = U.map (edgeVertexSum lam) := rfl

@[simp, grind =] lemma edgeSumList_nil {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) : edgeSumList lam [] = [] :=
  rfl

@[simp, grind =] lemma edgeSumList_cons {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (u : V) (U : List V) :
    edgeSumList lam (u :: U) = edgeVertexSum lam u :: edgeSumList lam U := rfl

@[simp, grind =] lemma edgeSumList_append {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (U₁ U₂ : List V) :
    edgeSumList lam (U₁ ++ U₂) = edgeSumList lam U₁ ++ edgeSumList lam U₂ := List.map_append

@[simp, grind =] lemma length_edgeSumList {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) :
    (edgeSumList lam U).length = U.length := List.length_map _

/-- Vector of vertex labels $\lambda(\mathbf{U})$ along an ordered vertex list `U`. -/
def vertLabelList {V M : Type*} {G : SimpleGraph V} (lam : TotalLabeling G M)
    (U : List V) : List M := U.map lam.vertLabel

lemma vertLabelList_def {V M : Type*} {G : SimpleGraph V} (lam : TotalLabeling G M)
    (U : List V) : vertLabelList lam U = U.map lam.vertLabel := rfl

@[simp, grind =] lemma vertLabelList_nil {V M : Type*} {G : SimpleGraph V}
    (lam : TotalLabeling G M) : vertLabelList lam [] = [] := rfl

@[simp, grind =] lemma vertLabelList_cons {V M : Type*} {G : SimpleGraph V}
    (lam : TotalLabeling G M) (u : V) (U : List V) :
    vertLabelList lam (u :: U) = lam.vertLabel u :: vertLabelList lam U := rfl

@[simp, grind =] lemma vertLabelList_append {V M : Type*} {G : SimpleGraph V}
    (lam : TotalLabeling G M) (U₁ U₂ : List V) :
    vertLabelList lam (U₁ ++ U₂) = vertLabelList lam U₁ ++ vertLabelList lam U₂ := List.map_append

@[simp, grind =] lemma length_vertLabelList {V M : Type*} {G : SimpleGraph V}
    (lam : TotalLabeling G M) (U : List V) : (vertLabelList lam U).length = U.length :=
  List.length_map _

/-- Vector of total vertex weights $\mathrm{wt}(\mathbf{U})$ along an ordered vertex list `U`. -/
def weightList {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) : List M := U.map (vertexWeight lam)

lemma weightList_def {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) :
    weightList lam U = U.map (vertexWeight lam) := rfl

@[simp, grind =] lemma weightList_nil {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) : weightList lam [] = [] := rfl

@[simp, grind =] lemma weightList_cons {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (u : V) (U : List V) :
    weightList lam (u :: U) = vertexWeight lam u :: weightList lam U := rfl

@[simp, grind =] lemma weightList_append {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (U₁ U₂ : List V) :
    weightList lam (U₁ ++ U₂) = weightList lam U₁ ++ weightList lam U₂ := List.map_append

@[simp, grind =] lemma length_weightList {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) :
    (weightList lam U).length = U.length := List.length_map _

/-- Pointwise vector addition identity
$\mathrm{wt}(\mathbf{U}) = \omega_E(\mathbf{U}) + \lambda(\mathbf{U})$. -/
theorem weightList_eq_zipWith {V M : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [AddCommMonoid M] (lam : TotalLabeling G M) (U : List V) :
    weightList lam U = List.zipWith (· + ·) (edgeSumList lam U) (vertLabelList lam U) := by
  induction U with
  | nil => rfl
  | cons u U ih => simp [ih]

/-- If `U` contains every vertex of `V` and `weightList lam U` has no duplicate entries, then
`vertexWeight lam` is injective. -/
theorem injective_vertexWeight_of_weightList_nodup {V M : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [AddCommMonoid M] {lam : TotalLabeling G M} {U : List V}
    (hmem : ∀ v : V, v ∈ U) (hnodup : (weightList lam U).Nodup) :
    Function.Injective (vertexWeight lam) := by
  intro u v huv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem u)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
  have hi' : i < (weightList lam U).length := by simpa using hi
  have hj' : j < (weightList lam U).length := by simpa using hj
  have helem : (weightList lam U)[i] = (weightList lam U)[j] := by simpa [weightList_def] using huv
  obtain rfl : i = j := (hnodup.getElem_inj_iff (hi := hi') (hj := hj')).mp helem
  rfl

/-- Increasing integer interval vector $\mathbf{[a, b]} = \langle a, a + 1, \ldots, b \rangle$,
realized as `List.Ico a (b + 1)`. -/
def intervalVec (a b : ℕ) : List ℕ :=
  List.Ico a (b + 1)

lemma intervalVec_def (a b : ℕ) : intervalVec a b = List.Ico a (b + 1) := rfl

@[simp, grind =]
lemma length_intervalVec (a b : ℕ) : (intervalVec a b).length = b + 1 - a :=
  List.Ico.length a (b + 1)

theorem nodup_intervalVec (a b : ℕ) : (intervalVec a b).Nodup :=
  List.Ico.nodup a (b + 1)

@[simp, grind =]
theorem mem_intervalVec {a b x : ℕ} : x ∈ intervalVec a b ↔ a ≤ x ∧ x ≤ b := by
  rw [intervalVec_def, List.Ico.mem]; omega

theorem map_add_intervalVec (c a b : ℕ) :
    (intervalVec a b).map (c + ·) = intervalVec (c + a) (c + b) := by
  rw [intervalVec_def, intervalVec_def, List.Ico.map_add a (b + 1) c]
  have h1 : a + c = c + a := Nat.add_comm a c
  have h2 : b + 1 + c = c + b + 1 := by omega
  rw [h1, h2]

private lemma zipWith_replicate_left {α β : Type*} (f : α → β → β) (c : α) :
    ∀ l : List β, List.zipWith f (List.replicate l.length c) l = l.map (f c)
  | [] => rfl
  | x :: xs => by simp [List.replicate_succ, zipWith_replicate_left f c xs]

/-- Constant-plus-interval vector identity
$\mathbf{c} + \mathbf{[a, b]} = \mathbf{[c + a, c + b]}$. -/
@[simp, grind =]
theorem zipWith_replicate_intervalVec (c a b : ℕ) :
    List.zipWith (· + ·) (List.replicate (b + 1 - a) c) (intervalVec a b) =
      intervalVec (c + a) (c + b) := by
  rw [← length_intervalVec a b, zipWith_replicate_left, map_add_intervalVec]

/-- Constant-plus-interval vector identity with an explicit length equality `m = b + 1 - a`. -/
theorem zipWith_replicate_intervalVec_of_eq {m c a b : ℕ} (hm : m = b + 1 - a) :
    List.zipWith (· + ·) (List.replicate m c) (intervalVec a b) =
      intervalVec (c + a) (c + b) := by
  subst hm; exact zipWith_replicate_intervalVec c a b

/-- Concatenation of adjacent interval vectors $\mathbf{[a, b]} \mathbin{+\!+} \mathbf{[b + 1, c]} =
\mathbf{[a, c]}$ when `a ≤ b + 1` and `b ≤ c`. -/
theorem intervalVec_append {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    intervalVec a b ++ intervalVec (b + 1) c = intervalVec a c :=
  List.Ico.append_consecutive hab (Nat.add_le_add_right hbc 1)

/-- Single-subset equivalence helper: if `e : S ≃ Fin m` assigns vertex labels `a + (e x).val` on
`S : Set V` with `1 ≤ a` and `m = 0 ∨ a + m - 1 ≤ s`, every vertex of `S` has label in `[1, s]`. -/
theorem bucket_vertLabel_bounds_of_equiv {V : Type*} {G : SimpleGraph V} {lam : TotalLabeling G ℕ}
    {S : Set V} {m a s : ℕ} (e : S ≃ Fin m)
    (hvert : ∀ x : S, lam.vertLabel x.1 = a + (e x).val)
    (ha : 1 ≤ a) (hs : m = 0 ∨ a + m - 1 ≤ s) (x : S) :
    1 ≤ lam.vertLabel x.1 ∧ lam.vertLabel x.1 ≤ s := by
  rw [hvert x]
  have hlt := (e x).isLt
  rcases hs with rfl | hle <;> omega

/-- Single-subset equivalence helper: if every vertex in `S : Set V` has `edgeVertexSum = c` and
vertex label `a + (e x).val` for `e : S ≃ Fin m`, `vertexWeight` maps `S` into
`Set.Icc (c + a) (c + a + m - 1)`. -/
theorem bucket_vertexWeight_mem_Icc_of_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : TotalLabeling G ℕ} {S : Set V} {m c a : ℕ} (e : S ≃ Fin m)
    (hvert : ∀ x : S, lam.vertLabel x.1 = a + (e x).val)
    (hsum : ∀ x : S, edgeVertexSum lam x.1 = c) (x : S) :
    vertexWeight lam x.1 ∈ Set.Icc (c + a) (c + a + m - 1) := by
  have hlt := (e x).isLt
  simp only [vertexWeight_apply, hsum x, hvert x, Set.mem_Icc]; omega

/-- Single-subset equivalence helper: if every vertex in `S : Set V` has `edgeVertexSum = c` and
vertex label `a + (e x).val` for `e : S ≃ Fin m`, `vertexWeight lam` is injective on `S`. -/
theorem bucket_injOn_vertexWeight_of_equiv {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : TotalLabeling G ℕ} {S : Set V} {m c a : ℕ} (e : S ≃ Fin m)
    (hvert : ∀ x : S, lam.vertLabel x.1 = a + (e x).val)
    (hsum : ∀ x : S, edgeVertexSum lam x.1 = c) :
    Set.InjOn (vertexWeight lam) S := by
  intro u hu v hv hw
  have hwu : vertexWeight lam u = c + (a + (e ⟨u, hu⟩).val) := by
    simp [hsum ⟨u, hu⟩, hvert ⟨u, hu⟩]
  have hwv : vertexWeight lam v = c + (a + (e ⟨v, hv⟩).val) := by
    simp [hsum ⟨v, hv⟩, hvert ⟨v, hv⟩]
  rw [hwu, hwv] at hw
  have hval : (e ⟨u, hu⟩).val = (e ⟨v, hv⟩).val := by omega
  exact congrArg Subtype.val (e.injective (Fin.ext hval))

/-- Canonical vertex-label assignment on a `Finset` bucket `B` starting at `a`, enumerating `B`
via `Fintype.equivFin B` into `a, a + 1, ..., a + #B - 1` and defaulting to `a` off `B`. -/
noncomputable def bucketVertLabel {V : Type*} [DecidableEq V] (B : Finset V) (a : ℕ) (v : V) : ℕ :=
  if hv : v ∈ B then a + (Fintype.equivFin B ⟨v, hv⟩).val else a

lemma bucketVertLabel_def {V : Type*} [DecidableEq V] (B : Finset V) (a : ℕ) (v : V) :
    bucketVertLabel B a v = if hv : v ∈ B then a + (Fintype.equivFin B ⟨v, hv⟩).val else a := rfl

@[simp]
lemma bucketVertLabel_of_mem {V : Type*} [DecidableEq V] (B : Finset V) (a : ℕ) {v : V}
    (hv : v ∈ B) : bucketVertLabel B a v = a + (Fintype.equivFin B ⟨v, hv⟩).val :=
  dite_eq_left hv

@[simp]
lemma bucketVertLabel_of_notMem {V : Type*} [DecidableEq V] (B : Finset V) (a : ℕ) {v : V}
    (hv : v ∉ B) : bucketVertLabel B a v = a :=
  dite_eq_right hv

/-- Pairwise disjointness of bucket weight intervals from a monotone chain condition
`i < j → c i + a i + #(B i) ≤ c j + a j` on nonempty buckets. -/
theorem disjoint_bucket_Icc_of_lt_chain {V : Type*} {r : ℕ} (B : Fin r → Finset V) (c a : Fin r → ℕ)
    (hchain : ∀ i j : Fin r, i < j → (B i).Nonempty → (B j).Nonempty →
      c i + a i + #(B i) ≤ c j + a j) :
    ∀ i j : Fin r, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)) := by
  intro i j hij hBi hBj
  rw [Set.disjoint_left]
  intro w hwi hwj
  simp only [Set.mem_Icc] at hwi hwj
  have hci : 1 ≤ #(B i) := Finset.Nonempty.card_pos hBi
  have hcj : 1 ≤ #(B j) := Finset.Nonempty.card_pos hBj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := hchain i j hlt hBi hBj; omega
  · have := hchain j i hgt hBj hBi; omega

/-- **Partitioned $\{1, s\}$ bucket-extension builder (with optional excluded center).**
Given a $\{1, s\}$-edge labeling `ω` (`1 ≤ s`), pairwise disjoint `Finset` buckets `B i` on which
`ω.weightedDegree` equals `c i`, valid vertex-label ranges `[a i, a i + #(B i) - 1] ⊆ [1, s]` on
nonempty buckets, and pairwise disjoint weight intervals `[c i + a i, c i + a i + #(B i) - 1]`:
if a center vertex `x` outside all buckets `B i` covers all remaining vertices
(`∀ v ≠ x, ∃ i, v ∈ B i`) and receives label `lx ∈ [1, s]` with `ω.weightedDegree x + lx` strictly
exceeding every nonempty bucket's weight interval, `ω` extends to an $s$-irregular labeling. -/
theorem exists_labeling_of_bucket_cover_erase_center {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s r : ℕ} (hs : 1 ≤ s) (ω : G.EdgeLabeling ℕ)
    (hω : IsOneSEdgeLabeling s ω) (B : Fin r → Finset V) (c a : Fin r → ℕ)
    (x : V) (lx : ℕ) (hlx : 1 ≤ lx ∧ lx ≤ s)
    (hx_notMem : ∀ i : Fin r, x ∉ B i)
    (hcover : ∀ v : V, v ≠ x → ∃ i : Fin r, v ∈ B i)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (hsum : ∀ i : Fin r, ∀ v ∈ B i, ω.weightedDegree v = c i)
    (hbounds : ∀ i : Fin r, (B i).Nonempty → 1 ≤ a i ∧ a i + #(B i) - 1 ≤ s)
    (hIcc : ∀ i j : Fin r, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1)))
    (hx_gt : ∀ i : Fin r, (B i).Nonempty → c i + a i + #(B i) - 1 < ω.weightedDegree x + lx) :
    ∃ lam : TotalLabeling G ℕ, lam.edgeLabel = ω ∧ IsTotalVertexIrregularLabeling s lam := by
  classical
  let vert : V → ℕ := fun v ↦
    if hex : ∃ i : Fin r, v ∈ B i then
      let i := Classical.choose hex
      a i + (Fintype.equivFin (B i) ⟨v, Classical.choose_spec hex⟩).val
    else lx
  have hvert_mem : ∀ (i : Fin r) (v : V) (hv : v ∈ B i),
      vert v = a i + (Fintype.equivFin (B i) ⟨v, hv⟩).val := fun i v hv ↦ by
    have hex : ∃ j : Fin r, v ∈ B j := ⟨i, hv⟩
    simp only [vert, dite_eq_left hex]
    set j := Classical.choose hex
    have hvj : v ∈ B j := Classical.choose_spec hex
    obtain rfl : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j i hne) hvj hv
    rfl
  have hvert_center : vert x = lx := by
    have hno : ¬ ∃ i : Fin r, x ∈ B i := fun ⟨i, hxi⟩ ↦ hx_notMem i hxi
    simp [vert, hno]
  let lam : TotalLabeling G ℕ := ⟨vert, ω⟩
  have hwx : vertexWeight lam x = ω.weightedDegree x + lx := by
    change ω.weightedDegree x + vert x = ω.weightedDegree x + lx
    rw [hvert_center]
  refine ⟨lam, rfl, ?_, ?_⟩
  · refine isTotalKLabeling_of_isOneSEdgeLabeling hs hω fun v ↦ ?_
    by_cases hvx : v = x
    · change 1 ≤ vert v ∧ vert v ≤ s
      rw [hvx, hvert_center]; exact hlx
    · obtain ⟨i, hvi⟩ := hcover v hvx
      have hb := hbounds i ⟨v, hvi⟩
      have hlt : (Fintype.equivFin (B i) ⟨v, hvi⟩).val < #(B i) := by
        simpa [Fintype.card_coe] using (Fintype.equivFin (B i) ⟨v, hvi⟩).isLt
      change 1 ≤ vert v ∧ vert v ≤ s
      rw [hvert_mem i v hvi]; omega
  · have hmem_Icc : ∀ (i : Fin r) (v : V), v ∈ B i →
        vertexWeight lam v ∈ Set.Icc (c i + a i) (c i + a i + #(B i) - 1) := fun i v hvi ↦ by
      have hlt : (Fintype.equivFin (B i) ⟨v, hvi⟩).val < #(B i) := by
        simpa [Fintype.card_coe] using (Fintype.equivFin (B i) ⟨v, hvi⟩).isLt
      simp only [vertexWeight_apply, edgeVertexSum_def, lam, hsum i v hvi, hvert_mem i v hvi,
        Set.mem_Icc]; omega
    intro u v hw
    by_cases hux : u = x
    · by_cases hvx : v = x
      · exact hux.trans hvx.symm
      · rw [hux, hwx] at hw
        obtain ⟨j, hvj⟩ := hcover v hvx
        have hvv := (hmem_Icc j v hvj).2
        have hgt := hx_gt j ⟨v, hvj⟩
        omega
    · by_cases hvx : v = x
      · rw [hvx, hwx] at hw
        obtain ⟨i, hui⟩ := hcover u hux
        have huu := (hmem_Icc i u hui).2
        have hgt := hx_gt i ⟨u, hui⟩
        omega
      · obtain ⟨i, hui⟩ := hcover u hux
        obtain ⟨j, hvj⟩ := hcover v hvx
        obtain rfl : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hIcc i j hne ⟨u, hui⟩ ⟨v, hvj⟩)
            (hmem_Icc i u hui) (hw ▸ hmem_Icc j v hvj)
        simp only [vertexWeight_apply, edgeVertexSum_def, lam, hsum i u hui, hsum i v hvj,
          hvert_mem i u hui, hvert_mem i v hvj] at hw
        have hval : (Fintype.equivFin (B i) ⟨u, hui⟩).val =
            (Fintype.equivFin (B i) ⟨v, hvj⟩).val := by omega
        exact congrArg Subtype.val ((Fintype.equivFin (B i)).injective (Fin.ext hval))

/-- **Partitioned $\{1, s\}$ bucket-extension builder (full vertex partition).**
Given a $\{1, s\}$-edge labeling `ω` (`1 ≤ s`) and pairwise disjoint `Finset` buckets `B i` covering
all of `V` such that `ω.weightedDegree` equals `c i` on `B i`, vertex labels
`[a i, a i + #(B i) - 1]` lie in `[1, s]` on nonempty buckets, and weight intervals
`[c i + a i, c i + a i + #(B i) - 1]` are pairwise disjoint on nonempty buckets, `ω` extends to an
$s$-irregular total labeling of `G`. -/
theorem exists_labeling_of_bucket_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s r : ℕ} (hs : 1 ≤ s) (ω : G.EdgeLabeling ℕ)
    (hω : IsOneSEdgeLabeling s ω) (B : Fin r → Finset V) (c a : Fin r → ℕ)
    (hcover : ∀ v : V, ∃ i : Fin r, v ∈ B i)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (hsum : ∀ i : Fin r, ∀ v ∈ B i, ω.weightedDegree v = c i)
    (hbounds : ∀ i : Fin r, (B i).Nonempty → 1 ≤ a i ∧ a i + #(B i) - 1 ≤ s)
    (hIcc : ∀ i j : Fin r, i ≠ j → (B i).Nonempty → (B j).Nonempty →
      Disjoint (Set.Icc (c i + a i) (c i + a i + #(B i) - 1))
        (Set.Icc (c j + a j) (c j + a j + #(B j) - 1))) :
    ∃ lam : TotalLabeling G ℕ, lam.edgeLabel = ω ∧ IsTotalVertexIrregularLabeling s lam := by
  classical
  let vert : V → ℕ := fun v ↦
    let i := Classical.choose (hcover v)
    a i + (Fintype.equivFin (B i) ⟨v, Classical.choose_spec (hcover v)⟩).val
  have hvert_mem : ∀ (i : Fin r) (v : V) (hv : v ∈ B i),
      vert v = a i + (Fintype.equivFin (B i) ⟨v, hv⟩).val := fun i v hv ↦ by
    dsimp only [vert]
    set j := Classical.choose (hcover v)
    have hvj : v ∈ B j := Classical.choose_spec (hcover v)
    obtain rfl : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j i hne) hvj hv
    rfl
  let lam : TotalLabeling G ℕ := ⟨vert, ω⟩
  refine ⟨lam, rfl, isTotalKLabeling_of_isOneSEdgeLabeling hs hω fun v ↦ ?_, fun u v hw ↦ ?_⟩
  · obtain ⟨i, hvi⟩ := hcover v
    have hb := hbounds i ⟨v, hvi⟩
    have hlt : (Fintype.equivFin (B i) ⟨v, hvi⟩).val < #(B i) := by
      simpa [Fintype.card_coe] using (Fintype.equivFin (B i) ⟨v, hvi⟩).isLt
    change 1 ≤ vert v ∧ vert v ≤ s
    rw [hvert_mem i v hvi]; omega
  · have hmem : ∀ (k : Fin r) (z : V), z ∈ B k →
        vertexWeight lam z ∈ Set.Icc (c k + a k) (c k + a k + #(B k) - 1) := fun k z hzk ↦ by
      have hlt : (Fintype.equivFin (B k) ⟨z, hzk⟩).val < #(B k) := by
        simpa [Fintype.card_coe] using (Fintype.equivFin (B k) ⟨z, hzk⟩).isLt
      simp only [vertexWeight_apply, edgeVertexSum_def, lam, hsum k z hzk, hvert_mem k z hzk,
        Set.mem_Icc]; omega
    obtain ⟨i, hui⟩ := hcover u
    obtain ⟨j, hvj⟩ := hcover v
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hIcc i j hne ⟨u, hui⟩ ⟨v, hvj⟩)
        (hmem i u hui) (hw ▸ hmem j v hvj)
    simp only [vertexWeight_apply, edgeVertexSum_def, lam, hsum i u hui, hsum i v hvj,
      hvert_mem i u hui, hvert_mem i v hvj] at hw
    have hval : (Fintype.equivFin (B i) ⟨u, hui⟩).val =
        (Fintype.equivFin (B i) ⟨v, hvj⟩).val := by omega
    exact congrArg Subtype.val ((Fintype.equivFin (B i)).injective (Fin.ext hval))

/-! ### 4. Ceiling Identities, Degree-Subset Bound, and Bača–Jendrol'–Miller–Ryan Bound -/

/-- Rational-to-natural ceiling division identity: for all `a, b : ℕ` with `0 < b`,
`⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b`. -/
theorem ceil_div_nat_eq (a b : ℕ) (hb : 0 < b) : ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · set q := (a + b - 1) / b
    have hq_pos : 0 < q := Nat.div_pos (by omega) hb
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hq_pos)]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    change b * q + (a + b - 1) % b = a + b - 1 at hdiv
    have hmul_sub : b * (q - 1) + b = b * q := by
      rw [Nat.mul_sub_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right b hq_pos)
    have hlt_nat : b * (q - 1) < a := by omega
    have hle_nat : a ≤ b * q := by omega
    have hb_rat : (0 : ℚ) < b := Nat.cast_pos.mpr hb
    refine ⟨(lt_div_iff₀ hb_rat).mpr ?_, (div_le_iff₀ hb_rat).mpr ?_⟩
    · have : (((q - 1 : ℕ) * b : ℕ) : ℚ) < (a : ℚ) := by
        rw [Nat.mul_comm]; exact_mod_cast hlt_nat
      simpa [Nat.cast_mul] using this
    · have : (a : ℚ) ≤ ((q * b : ℕ) : ℚ) := by
        rw [Nat.mul_comm]; exact_mod_cast hle_nat
      simpa [Nat.cast_mul] using this

/-- Rational ceiling inequality `⌈(a : ℚ) / b⌉₊ ≤ k ↔ a ≤ b * k` for `0 < b`. -/
theorem ceil_div_le_iff_mul {a b k : ℕ} (hb : 0 < b) : ⌈(a : ℚ) / b⌉₊ ≤ k ↔ a ≤ b * k := by
  have hb_rat : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  rw [Nat.ceil_le, div_le_iff₀ hb_rat]
  have hmul : (k : ℚ) * (b : ℚ) = ((b * k : ℕ) : ℚ) := by push_cast; ring
  rw [hmul, Nat.cast_le]

/-- Under a total $k$-labeling `lam`, every vertex `v` has `G.degree v ≤ edgeVertexSum lam v`. -/
theorem degree_le_edgeVertexSum {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {lam : TotalLabeling G ℕ} (hk : IsTotalKLabeling k lam) (v : V) :
    G.degree v ≤ edgeVertexSum lam v := by
  rw [edgeVertexSum_def, SimpleGraph.EdgeLabeling.weightedDegree_def,
    ← G.card_neighborFinset_eq_degree v, ← Finset.card_attach (s := G.neighborFinset v),
    Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ ↦ hk.one_le_get ((G.mem_neighborFinset v w.1).mp w.2)

/-- Under a total $k$-labeling `lam`, every vertex `v` has
`edgeVertexSum lam v ≤ G.degree v * k`. -/
theorem edgeVertexSum_le_degree_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {lam : TotalLabeling G ℕ} (hk : IsTotalKLabeling k lam) (v : V) :
    edgeVertexSum lam v ≤ G.degree v * k := by
  rw [edgeVertexSum_def, SimpleGraph.EdgeLabeling.weightedDegree_def]
  calc
    ∑ w ∈ (G.neighborFinset v).attach, lam.edgeLabel.get v w.1
        ((G.mem_neighborFinset v w.1).mp w.2)
      ≤ ∑ _w ∈ (G.neighborFinset v).attach, k :=
        Finset.sum_le_sum fun w _ ↦ hk.get_le ((G.mem_neighborFinset v w.1).mp w.2)
    _ = G.degree v * k := by
        rw [Finset.sum_const, Finset.card_attach, G.card_neighborFinset_eq_degree, smul_eq_mul]

/-- Under a total $k$-labeling `lam`, every vertex `v` has weight in
`[G.degree v + 1, (G.degree v + 1) * k]`. -/
theorem vertexWeight_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {lam : TotalLabeling G ℕ} (hk : IsTotalKLabeling k lam) (v : V) :
    G.degree v + 1 ≤ vertexWeight lam v ∧ vertexWeight lam v ≤ (G.degree v + 1) * k := by
  have h1 := degree_le_edgeVertexSum hk v
  have h2 := edgeVertexSum_le_degree_mul hk v
  have h3 := hk.one_le_vertLabel v
  have h4 := hk.vertLabel_le v
  simp only [vertexWeight_apply, add_mul, one_mul]
  exact ⟨by omega, by omega⟩

/-- Pointwise total-weight bounds on a degree-bounded vertex subset `S : Finset V`. -/
theorem subset_vertexWeight_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k δ₀ Δ₀ : ℕ} {lam : TotalLabeling G ℕ} (hk : IsTotalKLabeling k lam)
    {S : Finset V} (hdeg : ∀ v ∈ S, δ₀ ≤ G.degree v ∧ G.degree v ≤ Δ₀) {v : V} (hv : v ∈ S) :
    δ₀ + 1 ≤ vertexWeight lam v ∧ vertexWeight lam v ≤ (Δ₀ + 1) * k := by
  obtain ⟨hlo, hhi⟩ := hdeg v hv
  obtain ⟨hw1, hw2⟩ := vertexWeight_bounds hk v
  have hmul : (G.degree v + 1) * k ≤ (Δ₀ + 1) * k :=
    Nat.mul_le_mul_right k (Nat.add_le_add_right hhi 1)
  exact ⟨by omega, hw2.trans hmul⟩

/-- Degree-bounded subset cardinality inequality `#S ≤ (Δ₀ + 1) * k - δ₀` for any $k$-irregular
total labeling `lam`. -/
theorem card_le_sub_of_degree_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k δ₀ Δ₀ : ℕ} {lam : TotalLabeling G ℕ}
    (hlam : IsTotalVertexIrregularLabeling k lam) {S : Finset V}
    (hdeg : ∀ v ∈ S, δ₀ ≤ G.degree v ∧ G.degree v ≤ Δ₀) :
    #S ≤ (Δ₀ + 1) * k - δ₀ := by
  have hcard : #S ≤ #(Finset.Icc (δ₀ + 1) ((Δ₀ + 1) * k)) :=
    Finset.card_le_card_of_injOn (vertexWeight lam)
      (fun v hv ↦ Finset.mem_Icc.mpr (subset_vertexWeight_bounds hlam.isTotalKLabeling hdeg hv))
      (fun _ _ _ _ hw ↦ hlam.injective_vertexWeight hw)
  rw [Nat.card_Icc] at hcard; omega

/-- Non-truncated degree-bounded subset inequality `#S + δ₀ ≤ (Δ₀ + 1) * k` on any nonempty
subset `S : Finset V` with degrees in `[δ₀, Δ₀]`. -/
theorem card_add_le_of_degree_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k δ₀ Δ₀ : ℕ} {lam : TotalLabeling G ℕ}
    (hlam : IsTotalVertexIrregularLabeling k lam) {S : Finset V} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, δ₀ ≤ G.degree v ∧ G.degree v ≤ Δ₀) :
    #S + δ₀ ≤ (Δ₀ + 1) * k := by
  obtain ⟨v₀, hv₀⟩ := hS
  have hv₀_bd := subset_vertexWeight_bounds hlam.isTotalKLabeling hdeg hv₀
  have hsub := card_le_sub_of_degree_bounds hlam hdeg
  omega

/-- Rational ceiling lower bound `⌈((#S + δ₀ : ℚ) / (Δ₀ + 1))⌉₊ ≤ totalVertexIrregularityStrength G`
from any nonempty vertex subset `S` whose degrees lie in `[δ₀, Δ₀]`. -/
theorem ceil_card_add_div_le_totalVertexIrregularityStrength {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ₀ Δ₀ : ℕ} {S : Finset V} (hS : S.Nonempty)
    (hdeg : ∀ v ∈ S, δ₀ ≤ G.degree v ∧ G.degree v ≤ Δ₀) :
    ⌈((#S + δ₀ : ℚ) / (Δ₀ + 1))⌉₊ ≤ totalVertexIrregularityStrength G := by
  refine le_totalVertexIrregularityStrength_of_forall fun k lam hlam ↦ ?_
  have hle := card_add_le_of_degree_bounds hlam hS hdeg
  have hcast : ((#S + δ₀ : ℕ) : ℚ) / ((Δ₀ + 1 : ℕ) : ℚ) = (#S + δ₀ : ℚ) / (Δ₀ + 1) := by
    push_cast; rfl
  rw [← hcast, ceil_div_le_iff_mul (Nat.succ_pos Δ₀)]
  exact hle

/-- Constant-degree subset lower bound (applicable without `S.Nonempty`): if every vertex in
`S : Finset V` has degree `d`, then
`⌈((#S + d : ℚ) / (d + 1))⌉₊ ≤ totalVertexIrregularityStrength G`. -/
theorem ceil_card_add_div_le_of_degree_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {S : Finset V} (hdeg : ∀ v ∈ S, G.degree v = d) :
    ⌈((#S + d : ℚ) / (d + 1))⌉₊ ≤ totalVertexIrregularityStrength G := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h1 := one_le_totalVertexIrregularityStrength G
    have hcast : ((d : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) = ((#(∅ : Finset V) + d : ℚ) / (d + 1)) := by
      simp
    rw [← hcast, ceil_div_le_iff_mul (by omega)]
    exact (Nat.le_succ d).trans (Nat.le_mul_of_pos_right (d + 1) h1)
  · exact ceil_card_add_div_le_totalVertexIrregularityStrength hS fun v hv ↦ by
      rw [hdeg v hv]; exact ⟨le_rfl, le_rfl⟩

/-- Lower bound of Bača, Jendrol', Miller, and Ryan (2007) on a nonempty finite simple graph `G`
(rational ceiling form):
$\lceil (|V(G)| + \delta(G)) / (\Delta(G) + 1) \rceil \le \mathrm{tvs}(G)$. -/
theorem baca_lower_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ⌈((Fintype.card V + G.minDegree : ℚ) / (G.maxDegree + 1))⌉₊ ≤
      totalVertexIrregularityStrength G := by
  simpa using ceil_card_add_div_le_totalVertexIrregularityStrength
    (S := Finset.univ) Finset.univ_nonempty
    (fun v _ ↦ ⟨G.minDegree_le_degree v, G.degree_le_maxDegree v⟩)

/-- Lower bound of Bača, Jendrol', Miller, and Ryan (2007) on a nonempty finite simple graph `G`
(natural-number ceiling division form):
`(|V(G)| + δ(G) + Δ(G)) / (Δ(G) + 1) ≤ totalVertexIrregularityStrength G`. -/
theorem baca_lower_bound_nat {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Fintype.card V + G.minDegree + G.maxDegree) / (G.maxDegree + 1) ≤
      totalVertexIrregularityStrength G := by
  have h := baca_lower_bound G
  have hcast : ((Fintype.card V + G.minDegree : ℕ) : ℚ) / ((G.maxDegree + 1 : ℕ) : ℚ) =
      (Fintype.card V + G.minDegree : ℚ) / (G.maxDegree + 1) := by
    push_cast; rfl
  rw [← hcast, ceil_div_nat_eq _ _ (Nat.succ_pos _)] at h
  have heq : Fintype.card V + G.minDegree + (G.maxDegree + 1) - 1 =
      Fintype.card V + G.minDegree + G.maxDegree := by omega
  rwa [heq] at h

/-- Specialization of `baca_lower_bound` to a nonempty $d$-regular finite simple graph `G`:
`⌈((Fintype.card V + d : ℚ) / (d + 1))⌉₊ ≤ totalVertexIrregularityStrength G`. -/
theorem baca_lower_bound_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ⌈((Fintype.card V + d : ℚ) / (d + 1))⌉₊ ≤ totalVertexIrregularityStrength G := by
  simpa [hreg.minDegree_eq, hreg.maxDegree_eq] using baca_lower_bound G

/-! ### 5. Wheel Degree Helpers and Helm ($H_n$) Graph Carrier -/

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hne : (i - 1 : Fin (m + 3)) ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  exact hne

private lemma cycleGraph_adj_iff_sub_or_add {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := SimpleGraph.mem_neighborFinset (G := SimpleGraph.cycleGraph (m + 2)) i j
  rw [SimpleGraph.cycleGraph_neighborFinset] at this
  simpa using this.symm

/-- Neighborhood of the center `none` in `SimpleGraph.wheelGraph n`. -/
theorem neighborFinset_wheelGraph_none (n : ℕ) :
    (SimpleGraph.wheelGraph n).neighborFinset none = Finset.univ.image some := by
  ext x; cases x <;> simp [SimpleGraph.irrefl]

/-- The hub `none` of `SimpleGraph.wheelGraph n` has degree `n`. -/
theorem degree_wheelGraph_none (n : ℕ) : (SimpleGraph.wheelGraph n).degree none = n := by
  rw [← (SimpleGraph.wheelGraph n).card_neighborFinset_eq_degree none,
    neighborFinset_wheelGraph_none, Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ n`, the neighbor finset of rim vertex `some i` in `SimpleGraph.wheelGraph n` is
`{none, some (i - 1), some (i + 1)}`. -/
theorem neighborFinset_wheelGraph_some {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (SimpleGraph.wheelGraph n).neighborFinset (some i) = {none, some (i - 1), some (i + 1)} := by
  ext x
  cases x with
  | none => simp
  | some j => simp [cycleGraph_adj_iff_sub_or_add hn i j]

/-- Sum over `neighborFinset` of rim vertex `some i` in `SimpleGraph.wheelGraph n` (`3 ≤ n`). -/
theorem sum_neighborFinset_wheelGraph_some {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (i : Fin n) (f : Option (Fin n) → M) :
    ∑ w ∈ (SimpleGraph.wheelGraph n).neighborFinset (some i), f w =
      f none + f (some (i - 1)) + f (some (i + 1)) := by
  rw [neighborFinset_wheelGraph_some (by omega) i]
  have hne : i - 1 ≠ i + 1 := fin_sub_one_ne_add_one hn i
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    add_assoc]

/-- For `3 ≤ n`, every rim vertex `some i` of `SimpleGraph.wheelGraph n` has degree `3`. -/
theorem degree_wheelGraph_some {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.wheelGraph n).degree (some i) = 3 := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (SimpleGraph.wheelGraph n).card_neighborFinset_eq_degree (some i),
    Finset.card_eq_sum_ones, sum_neighborFinset_wheelGraph_some hn i]

/-- Vertex type of the helm graph $H_n$: `Sum.inl none` is the center vertex, `Sum.inl (some i)` is
the $i$-th rim vertex of `SimpleGraph.wheelGraph n`, and `Sum.inr i` is the $i$-th pendant vertex
attached to `Sum.inl (some i)`. -/
abbrev HelmVertex (n : ℕ) : Type :=
  Option (Fin n) ⊕ Fin n

/-- The *helm graph* $H_n$ on `HelmVertex n`, obtained from `SimpleGraph.wheelGraph n` by attaching
a pendant edge between `Sum.inl (some i)` and `Sum.inr i` for each `i : Fin n`. -/
def helmGraph (n : ℕ) : SimpleGraph (HelmVertex n) where
  Adj
    | .inl u, .inl v => (SimpleGraph.wheelGraph n).Adj u v
    | .inl (some i), .inr j => i = j
    | .inr i, .inl (some j) => i = j
    | _, _ => False
  symm.symm
    | .inl _, .inl _ => (SimpleGraph.wheelGraph n).adj_symm
    | .inl (some _), .inr _ => Eq.symm
    | .inr _, .inl (some _) => Eq.symm
    | .inl none, .inr _ => id
    | .inr _, .inl none => id
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl u => (SimpleGraph.wheelGraph n).loopless.irrefl u
    | .inr _ => id

lemma helmGraph_def (n : ℕ) :
    (helmGraph n).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => (SimpleGraph.wheelGraph n).Adj u v
      | .inl (some i), .inr j => i = j
      | .inr i, .inl (some j) => i = j
      | _, _ => False := rfl

@[simp, grind =]
lemma helmGraph_adj_inl_inl {n : ℕ} {u v : Option (Fin n)} :
    (helmGraph n).Adj (Sum.inl u) (Sum.inl v) ↔ (SimpleGraph.wheelGraph n).Adj u v := Iff.rfl

@[simp, grind =]
lemma helmGraph_adj_inl_some_inr {n : ℕ} {i j : Fin n} :
    (helmGraph n).Adj (Sum.inl (some i)) (Sum.inr j) ↔ i = j := Iff.rfl

@[simp, grind =]
lemma helmGraph_adj_inr_inl_some {n : ℕ} {i j : Fin n} :
    (helmGraph n).Adj (Sum.inr i) (Sum.inl (some j)) ↔ i = j := Iff.rfl

@[simp]
lemma helmGraph_adj_inl_none_inr {n : ℕ} {j : Fin n} :
    ¬ (helmGraph n).Adj (Sum.inl none) (Sum.inr j) := id

@[simp]
lemma helmGraph_adj_inr_inl_none {n : ℕ} {i : Fin n} :
    ¬ (helmGraph n).Adj (Sum.inr i) (Sum.inl none) := id

@[simp]
lemma helmGraph_adj_inr_inr {n : ℕ} {i j : Fin n} :
    ¬ (helmGraph n).Adj (Sum.inr i) (Sum.inr j) := id

instance instDecidableRelHelmGraphAdj (n : ℕ) : DecidableRel (helmGraph n).Adj
  | .inl u, .inl v => inferInstanceAs <| Decidable ((SimpleGraph.wheelGraph n).Adj u v)
  | .inl (some i), .inr j => decEq i j
  | .inr i, .inl (some j) => decEq i j
  | .inl none, .inr _ => isFalse id
  | .inr _, .inl none => isFalse id
  | .inr _, .inr _ => isFalse id

theorem card_helmGraph_verts (n : ℕ) : Fintype.card (HelmVertex n) = 2 * n + 1 := by
  simp only [HelmVertex, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega

/-- Neighbor finset of the center `Sum.inl none` in `helmGraph n`. -/
theorem neighborFinset_helmGraph_center (n : ℕ) :
    (helmGraph n).neighborFinset (Sum.inl none) =
      Finset.univ.image (fun i : Fin n ↦ (Sum.inl (some i) : HelmVertex n)) := by
  ext x; rcases x with (_ | i) | j <;> simp [SimpleGraph.irrefl]

/-- The center vertex `Sum.inl none` of `helmGraph n` has degree `n`. -/
@[simp]
theorem degree_helmGraph_center (n : ℕ) : (helmGraph n).degree (Sum.inl none) = n := by
  rw [← (helmGraph n).card_neighborFinset_eq_degree, neighborFinset_helmGraph_center,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)),
    Finset.card_univ, Fintype.card_fin]

/-- Neighbor finset of pendant vertex `Sum.inr i` in `helmGraph n`. -/
theorem neighborFinset_helmGraph_pendant (n : ℕ) (i : Fin n) :
    (helmGraph n).neighborFinset (Sum.inr i) = {Sum.inl (some i)} := by
  ext x; rcases x with (_ | j) | j <;> simp [eq_comm]

/-- Every pendant vertex `Sum.inr i` of `helmGraph n` has degree `1`. -/
@[simp]
theorem degree_helmGraph_pendant (n : ℕ) (i : Fin n) :
    (helmGraph n).degree (Sum.inr i) = 1 := by
  rw [← (helmGraph n).card_neighborFinset_eq_degree, neighborFinset_helmGraph_pendant,
    Finset.card_singleton]

/-- For `2 ≤ n`, the neighbor finset of rim vertex `Sum.inl (some i)` in `helmGraph n` consists of
the center, its two cycle neighbors, and its attached pendant vertex. -/
theorem neighborFinset_helmGraph_rim {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (helmGraph n).neighborFinset (Sum.inl (some i)) =
      {Sum.inl none, Sum.inl (some (i - 1)), Sum.inl (some (i + 1)), Sum.inr i} := by
  ext x
  rcases x with (_ | j) | j
  · simp
  · simp [cycleGraph_adj_iff_sub_or_add hn i j]
  · simp [eq_comm]

/-- Sum over `neighborFinset` of rim vertex `Sum.inl (some i)` in `helmGraph n` (`3 ≤ n`). -/
theorem sum_neighborFinset_helmGraph_rim {M : Type*} [AddCommMonoid M] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (i : Fin n) (f : HelmVertex n → M) :
    ∑ w ∈ (helmGraph n).neighborFinset (Sum.inl (some i)), f w =
      f (Sum.inl none) + f (Sum.inl (some (i - 1))) + f (Sum.inl (some (i + 1))) +
        f (Sum.inr i) := by
  rw [neighborFinset_helmGraph_rim (by omega) i]
  have hne : i - 1 ≠ i + 1 := fin_sub_one_ne_add_one hn i
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hne]),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ac_rfl

/-- For `3 ≤ n`, every rim vertex `Sum.inl (some i)` of `helmGraph n` has degree `4`. -/
theorem degree_helmGraph_rim {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (helmGraph n).degree (Sum.inl (some i)) = 4 := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← (helmGraph n).card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
    sum_neighborFinset_helmGraph_rim hn i]

/-- For `3 ≤ n`, the helm graph `helmGraph n` has `3 * n` edges. -/
theorem card_edgeFinset_helmGraph {n : ℕ} (hn : 3 ≤ n) : #(helmGraph n).edgeFinset = 3 * n := by
  have h := (helmGraph n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_option] at h
  simp only [degree_helmGraph_center, degree_helmGraph_rim hn, degree_helmGraph_pendant,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end Papers.arxiv_2506_17922
