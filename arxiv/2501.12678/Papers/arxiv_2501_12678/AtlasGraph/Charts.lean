module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinate Charts, Atlas Graphs, and Pullback Riemannian Metrics

This module formalizes §3.1–§3.3 of Robinett, Orecchia, and Riesenfeld (`arXiv:2501.12678v1`):

1. **Coordinate Charts, Atlases, Transition Maps, and Atlas Graphs** (§3.1–§3.2):
   Transition domains $\varphi_\alpha(\mathcal{U}_\alpha \cap \mathcal{U}_\beta)$, transition
   maps $\psi_{\alpha\beta} = \varphi_\beta \circ \varphi_\alpha^{-1}$, $C^k$-atlases, the
   overlap edge set $A^*$, the overlap `SimpleGraph`, bundled $C^k$-atlas graphs
   `AtlasGraph`, and the canonical bridge from Mathlib's `[IsManifold 𝓘(ℝ, E) k M]`.
2. **Pullback Riemannian Metrics on Compressed Charts** (§3.3):
   Pushforward $[D\varphi^{-1}]_{\vec{\xi}}(\vec{\tau})$ and pullback
   $[D\varphi]_p(\vec{v})$, the local chart pullback metric $\overline{\mathfrak{g}}_{\vec{\xi}}$,
   matrix congruence $J^\top G_p J$, the canonical bridge to TauCeti's smooth pullback metric
   `Bundle.ContMDiffRiemannianMetric.pullback`, and finite-dimensional norm equivalence between
   the compressed Euclidean norm $\|\cdot\|$ and the pullback Riemannian norm
   $\|\cdot\|_{\overline{\mathfrak{g}}}$.

## Main declarations

* `Papers.«arxiv-2501.12678».transitionDomain`,
  `Papers.«arxiv-2501.12678».transitionMap`: Transition domain and transition map
  $\psi_{\alpha\beta} = \varphi_\beta \circ \varphi_\alpha^{-1}$.
* `Papers.«arxiv-2501.12678».IsAtlas`, `Papers.«arxiv-2501.12678».IsContDiffAtlas`,
  `Papers.«arxiv-2501.12678».isContDiffAtlas_chartAt`: Covering atlases, $C^k$-atlases, and
  canonical construction from `[IsManifold 𝓘(ℝ, E) k M]`.
* `Papers.«arxiv-2501.12678».AtlasGraph`, `Papers.«arxiv-2501.12678».atlasGraphOfCharts`,
  `Papers.«arxiv-2501.12678».IsContDiffAtlasGraph`: Atlas graph carrier $G = (V, E)$,
  constructor from coordinate charts, and $C^k$ regularity predicate.
* `Papers.«arxiv-2501.12678».repTangentPushforward`,
  `Papers.«arxiv-2501.12678».repTangentPullback`,
  `Papers.«arxiv-2501.12678».pullbackMetric`, `Papers.«arxiv-2501.12678».chartPullbackMetric`,
  `Papers.«arxiv-2501.12678».pullbackMetricMatrix`: Representative tangent pushforward/pullback,
  local pullback Riemannian metric, and matrix congruence.
* `Papers.«arxiv-2501.12678».chartPullbackMetric_eq_contMDiffPullback`,
  `Papers.«arxiv-2501.12678».pullbackMetric_equiv_norm_sq`: Bridge to
  `Bundle.ContMDiffRiemannianMetric.pullback` and finite-dimensional norm equivalence.

## Source correspondence

* `sec:top_mfld`, `eqn:transition_map` (`ex_article.tex`, lines 162–191):
  `transitionDomain`, `transitionMap`, `chartRep`, `IsChartRep`, `IsAtlas`, `IsContDiffAtlas`,
  `isContDiffAtlas_chartAt`.
* `sec:atlas_graph_spec` (`ex_article.tex`, lines 192–209):
  `atlasOverlapSet`, `atlasSimpleGraph`, `AtlasGraph`, `atlasGraphOfCharts`,
  `IsContDiffAtlasGraph`, `IsContDiffAtlas.isContDiffAtlasGraph`,
  `isContDiffAtlasGraph_chartAt`.
* `sec:differentiable_mfld`, `sec:atlas_graph_met`, `eqn:g_bar` (`ex_article.tex`, lines 210–260):
  `repTangentPushforward`, `repTangentPullback`, `pullbackMetric`, `chartPullbackMetric`,
  `pullbackMetricMatrix`, `pullbackMetricMatrix_dotProduct_mulVec`,
  `chartPullbackMetric_eq_contMDiffPullback`, `pullbackMetric_equiv_norm_sq`.
-/

public section

namespace Papers.arxiv_2501_12678

open Set
open scoped Manifold

/-! ### 1. Coordinate Charts, Atlases, Transition Maps, and Atlas Graphs -/

section TopologicalAtlas

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- The transition domain $\varphi_\alpha(\mathcal{U}_\alpha \cap \mathcal{U}_\beta) \subseteq
\mathcal{V}_\alpha$ of two coordinate charts $\varphi_\alpha, \varphi_\beta$ on $M$. -/
def transitionDomain (φα φβ : OpenPartialHomeomorph M E) : Set E :=
  φα '' (φα.source ∩ φβ.source)

lemma transitionDomain_def (φα φβ : OpenPartialHomeomorph M E) :
    transitionDomain φα φβ = φα '' (φα.source ∩ φβ.source) := by rfl

/-- The transition map
$\psi_{\alpha\beta}(\vec{\xi}) = \varphi_\beta(\varphi_\alpha^{-1}(\vec{\xi}))$
between two coordinate charts $\varphi_\alpha$ and $\varphi_\beta$. -/
def transitionMap (φα φβ : OpenPartialHomeomorph M E) (ξ : E) : E :=
  φβ (φα.symm ξ)

lemma transitionMap_apply (φα φβ : OpenPartialHomeomorph M E) (ξ : E) :
    transitionMap φα φβ ξ = φβ (φα.symm ξ) := by rfl

lemma mem_transitionDomain_iff (φα φβ : OpenPartialHomeomorph M E) (ξ : E) :
    ξ ∈ transitionDomain φα φβ ↔ ∃ p ∈ φα.source ∩ φβ.source, φα p = ξ := by rfl

/-- Characterization of the transition domain inside
$\mathcal{V}_\alpha = \varphi_\alpha.\mathrm{target}$ via the inverse chart map
$\varphi_\alpha^{-1}$. -/
lemma mem_transitionDomain_iff_target_and_symm
    (φα φβ : OpenPartialHomeomorph M E) (ξ : E) :
    ξ ∈ transitionDomain φα φβ ↔ ξ ∈ φα.target ∧ φα.symm ξ ∈ φβ.source := by
  constructor
  · rintro ⟨p, ⟨hpα, hpβ⟩, rfl⟩
    exact ⟨φα.map_source hpα, by simpa [φα.left_inv hpα] using hpβ⟩
  · rintro ⟨hξ, hsymm⟩
    exact ⟨φα.symm ξ, ⟨φα.map_target hξ, hsymm⟩, φα.right_inv hξ⟩

lemma transitionDomain_subset_target (φα φβ : OpenPartialHomeomorph M E) :
    transitionDomain φα φβ ⊆ φα.target :=
  fun _ hξ ↦ ((mem_transitionDomain_iff_target_and_symm φα φβ _).mp hξ).1

@[simp]
lemma transitionDomain_self (φα : OpenPartialHomeomorph M E) :
    transitionDomain φα φα = φα.target := by
  rw [transitionDomain, inter_self, φα.image_source_eq_target]

/-- The transition domain $\varphi_\alpha(\mathcal{U}_\alpha \cap \mathcal{U}_\beta)$ is open in
the model space $E$. -/
lemma isOpen_transitionDomain (φα φβ : OpenPartialHomeomorph M E) :
    IsOpen (transitionDomain φα φβ) :=
  φα.isOpen_image_of_subset_source (φα.open_source.inter φβ.open_source) inter_subset_left

/-- The self-transition map $\psi_{\alpha\alpha}$ is the identity on $\mathcal{V}_\alpha$. -/
lemma transitionMap_self (φα : OpenPartialHomeomorph M E) {ξ : E} (hξ : ξ ∈ φα.target) :
    transitionMap φα φα ξ = ξ := φα.right_inv hξ

/-- The transition map $\psi_{\alpha\beta}$ maps
$\varphi_\alpha(\mathcal{U}_\alpha \cap \mathcal{U}_\beta)$ into
$\varphi_\beta(\mathcal{U}_\beta \cap \mathcal{U}_\alpha)$. -/
lemma mapsTo_transitionMap (φα φβ : OpenPartialHomeomorph M E) :
    MapsTo (transitionMap φα φβ) (transitionDomain φα φβ) (transitionDomain φβ φα) := by
  rintro _ ⟨p, ⟨hpα, hpβ⟩, rfl⟩
  exact ⟨p, ⟨hpβ, hpα⟩, by simp [transitionMap_apply, φα.left_inv hpα]⟩

/-- The inverse of the transition map $\psi_{\alpha\beta}$ on its transition domain is
$\psi_{\beta\alpha}$. -/
lemma transitionMap_symm (φα φβ : OpenPartialHomeomorph M E) {ξ : E}
    (hξ : ξ ∈ transitionDomain φα φβ) :
    transitionMap φβ φα (transitionMap φα φβ ξ) = ξ := by
  rcases hξ with ⟨p, ⟨hpα, hpβ⟩, rfl⟩
  simp [transitionMap_apply, φα.left_inv hpα, φβ.left_inv hpβ]

/-- Cocycle composition law $\psi_{\beta\gamma} \circ \psi_{\alpha\beta} = \psi_{\alpha\gamma}$
on triple overlaps. -/
lemma transitionMap_comp (φα φβ φγ : OpenPartialHomeomorph M E) {ξ : E}
    (hξ : ξ ∈ φα '' (φα.source ∩ φβ.source ∩ φγ.source)) :
    transitionMap φβ φγ (transitionMap φα φβ ξ) = transitionMap φα φγ ξ := by
  rcases hξ with ⟨p, ⟨⟨hpα, hpβ⟩, _⟩, rfl⟩
  simp [transitionMap_apply, φα.left_inv hpα, φβ.left_inv hpβ]

/-- Every transition map $\psi_{\alpha\beta}$ is continuous on its transition domain. -/
lemma continuousOn_transitionMap (φα φβ : OpenPartialHomeomorph M E) :
    ContinuousOn (transitionMap φα φβ) (transitionDomain φα φβ) := by
  refine φβ.continuousOn.comp
    (φα.continuousOn_symm.mono (transitionDomain_subset_target φα φβ)) ?_
  exact fun ξ hξ ↦ ((mem_transitionDomain_iff_target_and_symm φα φβ ξ).mp hξ).2

/-- The representative $\vec{\xi} = \varphi_\alpha(p) \in E$ of a manifold point $p \in M$ in
chart $\varphi_\alpha$. -/
def chartRep (φ : OpenPartialHomeomorph M E) (p : M) : E := φ p

lemma chartRep_apply (φ : OpenPartialHomeomorph M E) (p : M) : chartRep φ p = φ p := by rfl

/-- Predicate stating that $\vec{\xi} \in \mathcal{V}_\alpha$ is the coordinate chart
representative of $p \in \mathcal{U}_\alpha$ under $\varphi_\alpha$. -/
def IsChartRep (φ : OpenPartialHomeomorph M E) (p : M) (ξ : E) : Prop :=
  p ∈ φ.source ∧ φ p = ξ

lemma isChartRep_iff (φ : OpenPartialHomeomorph M E) (p : M) (ξ : E) :
    IsChartRep φ p ξ ↔ p ∈ φ.source ∧ φ p = ξ := by rfl

lemma IsChartRep.mem_source {φ : OpenPartialHomeomorph M E} {p : M} {ξ : E}
    (h : IsChartRep φ p ξ) : p ∈ φ.source := h.1

lemma IsChartRep.mem_target {φ : OpenPartialHomeomorph M E} {p : M} {ξ : E}
    (h : IsChartRep φ p ξ) : ξ ∈ φ.target := by
  rw [← h.2]; exact φ.map_source h.1

lemma IsChartRep.symm_eq {φ : OpenPartialHomeomorph M E} {p : M} {ξ : E}
    (h : IsChartRep φ p ξ) : φ.symm ξ = p := by
  rw [← h.2, φ.left_inv h.1]

/-- Representatives of the same point $p$ in overlapping charts are related by `transitionMap`. -/
lemma IsChartRep.transitionMap_eq {φα φβ : OpenPartialHomeomorph M E} {p : M} {ξα ξβ : E}
    (hα : IsChartRep φα p ξα) (hβ : IsChartRep φβ p ξβ) :
    transitionMap φα φβ ξα = ξβ := by
  rw [transitionMap_apply, hα.symm_eq, hβ.2]

/-- An indexed family of charts is an atlas of $M$ if the chart domains cover $M$. -/
def IsAtlas {A : Type*} (charts : A → OpenPartialHomeomorph M E) : Prop :=
  (⋃ α, (charts α).source) = univ

lemma isAtlas_iff {A : Type*} (charts : A → OpenPartialHomeomorph M E) :
    IsAtlas charts ↔ (⋃ α, (charts α).source) = univ := by rfl

/-- In an atlas, every point $p \in M$ belongs to at least one chart domain $\mathcal{U}_\alpha$. -/
lemma IsAtlas.exists_mem_source {A : Type*} {charts : A → OpenPartialHomeomorph M E}
    (h : IsAtlas charts) (p : M) : ∃ α, p ∈ (charts α).source := by
  have hp : p ∈ ⋃ α, (charts α).source := by rw [h]; exact mem_univ p
  exact mem_iUnion.mp hp

/-- The overlap index set
$A^* = \{(\alpha, \beta) \in A \times A \mid \alpha \neq \beta \text{ and }
\mathcal{U}_\alpha \cap \mathcal{U}_\beta \neq \varnothing\}$ of an indexed family of charts. -/
def atlasOverlapSet {A : Type*} (charts : A → OpenPartialHomeomorph M E) : Set (A × A) :=
  {pair | pair.1 ≠ pair.2 ∧ ((charts pair.1).source ∩ (charts pair.2).source).Nonempty}

lemma mem_atlasOverlapSet_iff {A : Type*} (charts : A → OpenPartialHomeomorph M E) (α β : A) :
    (α, β) ∈ atlasOverlapSet charts ↔
      α ≠ β ∧ ((charts α).source ∩ (charts β).source).Nonempty := by rfl

lemma atlasOverlapSet_symm {A : Type*} (charts : A → OpenPartialHomeomorph M E) {α β : A}
    (h : (α, β) ∈ atlasOverlapSet charts) : (β, α) ∈ atlasOverlapSet charts :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩

lemma nonempty_transitionDomain_of_mem_atlasOverlapSet {A : Type*}
    (charts : A → OpenPartialHomeomorph M E) {α β : A}
    (h : (α, β) ∈ atlasOverlapSet charts) :
    (transitionDomain (charts α) (charts β)).Nonempty :=
  h.2.image (charts α)

/-- The undirected overlap `SimpleGraph` on the chart index type $A$, where two distinct chart
indices are adjacent iff their domains overlap. -/
def atlasSimpleGraph {A : Type*} (charts : A → OpenPartialHomeomorph M E) : SimpleGraph A where
  Adj α β := (α, β) ∈ atlasOverlapSet charts
  symm := ⟨fun _ _ h ↦ atlasOverlapSet_symm charts h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma atlasSimpleGraph_adj {A : Type*} (charts : A → OpenPartialHomeomorph M E) (α β : A) :
    (atlasSimpleGraph charts).Adj α β ↔ (α, β) ∈ atlasOverlapSet charts := by rfl

/-- Compressed-chart atlas graph $G = (V, E)$ (§3.2) consisting of compressed chart open subsets
$\mathcal{V}_\alpha \subseteq E$, overlap edges $A^* \subseteq A \times A$, transition domains
$\mathcal{V}_{\alpha\beta} \subseteq \mathcal{V}_\alpha$, and transition maps
$\psi_{\alpha\beta} : E \to E$. -/
@[ext]
structure AtlasGraph (A : Type*) (E : Type*) where
  /-- Compressed coordinate chart open sets $\mathcal{V}_\alpha \subseteq E$. -/
  V : A → Set E
  /-- Overlap edge index set $A^* \subseteq A \times A$. -/
  edges : Set (A × A)
  /-- Transition domain
  $\varphi_\alpha(\mathcal{U}_\alpha \cap \mathcal{U}_\beta) \subseteq \mathcal{V}_\alpha$. -/
  transitionDom : A → A → Set E
  /-- Transition map $\psi_{\alpha\beta} : E \to E$. -/
  ψ : A → A → E → E

/-- Canonical atlas graph constructed from an indexed collection of coordinate charts on $M$. -/
def atlasGraphOfCharts {A : Type*} (charts : A → OpenPartialHomeomorph M E) :
    AtlasGraph A E where
  V α := (charts α).target
  edges := atlasOverlapSet charts
  transitionDom α β := transitionDomain (charts α) (charts β)
  ψ α β := transitionMap (charts α) (charts β)

@[simp]
lemma atlasGraphOfCharts_V {A : Type*} (charts : A → OpenPartialHomeomorph M E) (α : A) :
    (atlasGraphOfCharts charts).V α = (charts α).target := by rfl

@[simp]
lemma atlasGraphOfCharts_edges {A : Type*} (charts : A → OpenPartialHomeomorph M E) :
    (atlasGraphOfCharts charts).edges = atlasOverlapSet charts := by rfl

@[simp]
lemma atlasGraphOfCharts_transitionDom {A : Type*}
    (charts : A → OpenPartialHomeomorph M E) (α β : A) :
    (atlasGraphOfCharts charts).transitionDom α β =
      transitionDomain (charts α) (charts β) := by rfl

@[simp]
lemma atlasGraphOfCharts_ψ {A : Type*} (charts : A → OpenPartialHomeomorph M E) (α β : A) :
    (atlasGraphOfCharts charts).ψ α β = transitionMap (charts α) (charts β) := by rfl

end TopologicalAtlas

section SmoothAtlas

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An indexed family of coordinate charts on $M$ is a $C^k$-atlas if it covers $M$ and all
transition maps $\psi_{\alpha\beta}$ are $C^k$ on their transition domains. -/
def IsContDiffAtlas {A : Type*} (k : WithTop ℕ∞)
    (charts : A → OpenPartialHomeomorph M E) : Prop :=
  IsAtlas charts ∧
    ∀ α β, ContDiffOn ℝ k (transitionMap (charts α) (charts β))
      (transitionDomain (charts α) (charts β))

lemma isContDiffAtlas_iff {A : Type*} (k : WithTop ℕ∞)
    (charts : A → OpenPartialHomeomorph M E) :
    IsContDiffAtlas k charts ↔
      IsAtlas charts ∧
        ∀ α β, ContDiffOn ℝ k (transitionMap (charts α) (charts β))
          (transitionDomain (charts α) (charts β)) := by rfl

lemma IsContDiffAtlas.isAtlas {A : Type*} {k : WithTop ℕ∞}
    {charts : A → OpenPartialHomeomorph M E} (h : IsContDiffAtlas k charts) :
    IsAtlas charts := h.1

lemma IsContDiffAtlas.contDiffOn_transitionMap {A : Type*} {k : WithTop ℕ∞}
    {charts : A → OpenPartialHomeomorph M E} (h : IsContDiffAtlas k charts) (α β : A) :
    ContDiffOn ℝ k (transitionMap (charts α) (charts β))
      (transitionDomain (charts α) (charts β)) := h.2 α β

lemma IsContDiffAtlas.of_le {A : Type*} {k l : WithTop ℕ∞}
    {charts : A → OpenPartialHomeomorph M E} (h : IsContDiffAtlas l charts) (hkl : k ≤ l) :
    IsContDiffAtlas k charts :=
  ⟨h.1, fun α β ↦ (h.2 α β).of_le hkl⟩

/-- Regularity predicate stating that an `AtlasGraph` $G = (V, E)$ is a $C^k$-atlas graph. -/
def IsContDiffAtlasGraph {A : Type*} (k : WithTop ℕ∞) (G : AtlasGraph A E) : Prop :=
  (∀ α, IsOpen (G.V α)) ∧
  (∀ p ∈ G.edges, p.1 ≠ p.2 ∧ (G.transitionDom p.1 p.2).Nonempty) ∧
  (∀ α β, IsOpen (G.transitionDom α β) ∧ G.transitionDom α β ⊆ G.V α) ∧
  (∀ α β, MapsTo (G.ψ α β) (G.transitionDom α β) (G.transitionDom β α)) ∧
  (∀ α β, ∀ ξ ∈ G.transitionDom α β, G.ψ β α (G.ψ α β ξ) = ξ) ∧
  (∀ α β, ContDiffOn ℝ k (G.ψ α β) (G.transitionDom α β))

lemma isContDiffAtlasGraph_iff {A : Type*} (k : WithTop ℕ∞) (G : AtlasGraph A E) :
    IsContDiffAtlasGraph k G ↔
      (∀ α, IsOpen (G.V α)) ∧
      (∀ p ∈ G.edges, p.1 ≠ p.2 ∧ (G.transitionDom p.1 p.2).Nonempty) ∧
      (∀ α β, IsOpen (G.transitionDom α β) ∧ G.transitionDom α β ⊆ G.V α) ∧
      (∀ α β, MapsTo (G.ψ α β) (G.transitionDom α β) (G.transitionDom β α)) ∧
      (∀ α β, ∀ ξ ∈ G.transitionDom α β, G.ψ β α (G.ψ α β ξ) = ξ) ∧
      (∀ α β, ContDiffOn ℝ k (G.ψ α β) (G.transitionDom α β)) := by rfl

/-- Every $C^k$-atlas of coordinate charts on $M$ canonically induces a $C^k$-atlas graph. -/
theorem IsContDiffAtlas.isContDiffAtlasGraph {A : Type*} {k : WithTop ℕ∞}
    {charts : A → OpenPartialHomeomorph M E} (h : IsContDiffAtlas k charts) :
    IsContDiffAtlasGraph k (atlasGraphOfCharts charts) := by
  refine ⟨fun α ↦ (charts α).open_target, ?_, ?_, ?_, ?_, h.2⟩
  · rintro ⟨α, β⟩ hαβ
    exact ⟨hαβ.1, nonempty_transitionDomain_of_mem_atlasOverlapSet charts hαβ⟩
  · exact fun α β ↦
      ⟨isOpen_transitionDomain (charts α) (charts β),
        transitionDomain_subset_target (charts α) (charts β)⟩
  · exact fun α β ↦ mapsTo_transitionMap (charts α) (charts β)
  · exact fun α β _ hξ ↦ transitionMap_symm (charts α) (charts β) hξ

/-- The single-chart identity atlas on a normed space $E$ is a $C^\infty$-atlas. -/
theorem isContDiffAtlas_single_refl :
    IsContDiffAtlas (⊤ : WithTop ℕ∞) (fun (_ : Unit) ↦ OpenPartialHomeomorph.refl E) :=
  ⟨by ext x; simp, fun _ _ ↦ contDiffOn_id⟩

/-- Canonical bridge to Mathlib's `IsManifold`: for any `[ChartedSpace E M]` carrying an
`[IsManifold (𝓘(ℝ, E)) k M]` structure, the family of default charts `{chartAt E p}_{p ∈ M}`
forms a `C^k`-atlas whose induced `AtlasGraph` satisfies `IsContDiffAtlasGraph k`. -/
theorem isContDiffAtlas_chartAt [ChartedSpace E M] {k : WithTop ℕ∞} [IsManifold (𝓘(ℝ, E)) k M] :
    IsContDiffAtlas k (fun p : M ↦ chartAt E p) := by
  refine ⟨?_, fun p q ↦ ?_⟩
  · ext x
    simp
  · have hmem := IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := k) p)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := k) q)
    have hprop : ContDiffOn ℝ k (transitionMap (chartAt E p) (chartAt E q))
        ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source) := by
      change ContDiffOn ℝ k (chartAt E q ∘ (chartAt E p).symm)
        ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source)
      simpa [contDiffPregroupoid] using (mem_groupoid_of_pregroupoid.mp hmem).1
    have hsrc : ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' (chartAt E q).source) =
        transitionDomain (chartAt E p) (chartAt E q) := by
      ext ξ
      simp [mem_transitionDomain_iff_target_and_symm]
    rwa [hsrc] at hprop

/-- Canonical `AtlasGraph` induced by the Mathlib manifold charts of `[IsManifold 𝓘(ℝ, E) k M]`. -/
theorem isContDiffAtlasGraph_chartAt [ChartedSpace E M] {k : WithTop ℕ∞}
    [IsManifold (𝓘(ℝ, E)) k M] :
    IsContDiffAtlasGraph k (atlasGraphOfCharts (fun p : M ↦ chartAt E p)) :=
  (isContDiffAtlas_chartAt (M := M) (E := E) (k := k)).isContDiffAtlasGraph

end SmoothAtlas

/-! ### 2. Pullback Riemannian Metric and TauCeti Smooth Bundle Bridge -/

section PullbackMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pushforward $[D\varphi^{-1}]_{\vec{\xi}}(\vec{\tau})$ mapping a representative tangent vector
$\vec{\tau} \in T_{\vec{\xi}}\mathcal{V}_\alpha \cong E$ to a tangent vector in $F$. -/
noncomputable def repTangentPushforward (φ_inv : E → F) (ξ τ : E) : F :=
  fderiv ℝ φ_inv ξ τ

lemma repTangentPushforward_apply (φ_inv : E → F) (ξ τ : E) :
    repTangentPushforward φ_inv ξ τ = fderiv ℝ φ_inv ξ τ := by rfl

/-- Pullback $[D\varphi]_p(\vec{v})$ mapping a tangent vector $\vec{v} \in F$ at $p$ to its
representative tangent vector $\vec{\tau} \in E$. -/
noncomputable def repTangentPullback (φ : F → E) (p v : F) : E :=
  fderiv ℝ φ p v

lemma repTangentPullback_apply (φ : F → E) (p v : F) :
    repTangentPullback φ p v = fderiv ℝ φ p v := by rfl

/-- Pullback of pushforward recovers $\vec{\tau}$ when differentials are mutually inverse. -/
lemma repTangentPullback_repTangentPushforward {φ : F → E} {φ_inv : E → F} {p : F} {ξ : E}
    (h : (fderiv ℝ φ p).comp (fderiv ℝ φ_inv ξ) = ContinuousLinearMap.id ℝ E) (τ : E) :
    repTangentPullback φ p (repTangentPushforward φ_inv ξ τ) = τ := by
  simpa [repTangentPullback, repTangentPushforward] using ContinuousLinearMap.ext_iff.mp h τ

/-- Pushforward of pullback recovers $\vec{v}$ when differentials are mutually inverse. -/
lemma repTangentPushforward_repTangentPullback {φ : F → E} {φ_inv : E → F} {p : F} {ξ : E}
    (h : (fderiv ℝ φ_inv ξ).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ F) (v : F) :
    repTangentPushforward φ_inv ξ (repTangentPullback φ p v) = v := by
  simpa [repTangentPullback, repTangentPushforward] using ContinuousLinearMap.ext_iff.mp h v

/-- The pullback Riemannian metric tensor $\overline{\mathfrak{g}}_{\vec{\xi}} : E \to_{\mathbb{R}}
E \to_{\mathbb{R}} \mathbb{R}$ induced by a bilinear metric $\mathfrak{g}_p$ and a linear
differential map $D\varphi^{-1} : E \to_{\mathbb{R}} F$. -/
def pullbackMetric (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dφ_inv : E →ₗ[ℝ] F) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  g_p.compl₁₂ Dφ_inv Dφ_inv

lemma pullbackMetric_apply (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dφ_inv : E →ₗ[ℝ] F) (τ τ' : E) :
    pullbackMetric g_p Dφ_inv τ τ' = g_p (Dφ_inv τ) (Dφ_inv τ') := by rfl

/-- The local chart pullback Riemannian metric
$\overline{\mathfrak{g}}_{\vec{\xi}}(\vec{\tau})(\vec{\tau}') =
\mathfrak{g}_p([D\varphi^{-1}]_{\vec{\xi}}(\vec{\tau}))([D\varphi^{-1}]_{\vec{\xi}}(\vec{\tau}'))$
evaluated using the Fréchet derivative of $\varphi^{-1}$ at $\vec{\xi} = \varphi(p)$. -/
noncomputable def chartPullbackMetric (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ_inv : E → F) (ξ : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  pullbackMetric g_p (fderiv ℝ φ_inv ξ).toLinearMap

lemma chartPullbackMetric_apply (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (φ_inv : E → F) (ξ τ τ' : E) :
    chartPullbackMetric g_p φ_inv ξ τ τ' =
      g_p (repTangentPushforward φ_inv ξ τ) (repTangentPushforward φ_inv ξ τ') := by rfl

/-- Symmetry of the pullback metric. -/
lemma pullbackMetric_comm {g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hsym : ∀ u w, g_p u w = g_p w u) (Dφ_inv : E →ₗ[ℝ] F) (τ τ' : E) :
    pullbackMetric g_p Dφ_inv τ τ' = pullbackMetric g_p Dφ_inv τ' τ :=
  hsym (Dφ_inv τ) (Dφ_inv τ')

/-- Positive semidefiniteness of the pullback metric. -/
lemma pullbackMetric_self_nonneg {g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hnonneg : ∀ v, 0 ≤ g_p v v) (Dφ_inv : E →ₗ[ℝ] F) (τ : E) :
    0 ≤ pullbackMetric g_p Dφ_inv τ τ :=
  hnonneg (Dφ_inv τ)

/-- Positive definiteness of the pullback metric when $D\varphi^{-1}$ is injective. -/
lemma pullbackMetric_self_pos {g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hpos : ∀ v ≠ 0, 0 < g_p v v) {Dφ_inv : E →ₗ[ℝ] F}
    (hinj : Function.Injective Dφ_inv) {τ : E} (hτ : τ ≠ 0) :
    0 < pullbackMetric g_p Dφ_inv τ τ :=
  hpos (Dφ_inv τ) fun hzero ↦ hτ (hinj (by simpa using hzero))

/-- Matrix representation $\overline{G}_{\vec{\xi}} = J^\top G_p J$ of the pullback metric on
$\mathbb{R}^d$. -/
def pullbackMetricMatrix {d D : ℕ} (G_p : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  J.transpose * G_p * J

lemma pullbackMetricMatrix_def {d D : ℕ} (G_p : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin d) ℝ) :
    pullbackMetricMatrix G_p J = J.transpose * G_p * J := by rfl

/-- On $\mathbb{R}^d$, $\overline{\mathfrak{g}}_{\vec{\xi}}(\vec{\tau})(\vec{\tau}') =
\vec{\tau}^\top (J^\top G_p J) \vec{\tau}'$. -/
theorem pullbackMetricMatrix_dotProduct_mulVec {d D : ℕ}
    (G_p : Matrix (Fin D) (Fin D) ℝ) (J : Matrix (Fin D) (Fin d) ℝ)
    (τ τ' : Fin d → ℝ) :
    dotProduct (J.mulVec τ) (G_p.mulVec (J.mulVec τ')) =
      dotProduct τ ((pullbackMetricMatrix G_p J).mulVec τ') := by
  rw [pullbackMetricMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec τ, Matrix.vecMul_transpose]

/-- Canonical bridge to `Bundle.ContMDiffRiemannianMetric.pullback`: on Euclidean model spaces
`E` and `F`, evaluating `TauCeti`'s smooth pullback metric `(g.pullback φ_inv hφ hinj).inner ξ`
coincides with `chartPullbackMetric` applied to the underlying bilinear form of `g.inner (φ_inv ξ)`
via `NormedSpace.fromTangentSpace`. -/
theorem chartPullbackMetric_eq_contMDiffPullback [FiniteDimensional ℝ E] {n : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, F)) n F (fun y : F ↦ TangentSpace (𝓘(ℝ, F)) y))
    (φ_inv : E → F) (hφ : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, F)) (n + 1) φ_inv)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, F)) φ_inv x))
    (ξ τ τ' : E) :
    let eF := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ_inv ξ)).symm
    let eE := (NormedSpace.fromTangentSpace (𝕜 := ℝ) ξ).symm
    let g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦
          { toFun := fun v ↦ g.inner (φ_inv ξ) (eF u) (eF v)
            map_add' := fun v₁ v₂ ↦ by simp [map_add]
            map_smul' := fun r v ↦ by simp [map_smul] }
        map_add' := fun u₁ u₂ ↦ by
          ext v; simp [map_add]
        map_smul' := fun r u ↦ by
          ext v; simp [map_smul] }
    chartPullbackMetric g_p φ_inv ξ τ τ' =
      (g.pullback φ_inv hφ hinj).inner ξ (eE τ) (eE τ') := by
  intro eF eE g_p
  have hpull :=
    Bundle.ContMDiffRiemannianMetric.pullback_inner g φ_inv hφ hinj ξ (eE τ) (eE τ')
  rw [hpull, mfderiv_eq_fderiv]
  simp [chartPullbackMetric_apply, repTangentPushforward_apply, g_p, eF, eE]

/-- Equivalence of the compressed Euclidean norm $\|\cdot\|$ and the pullback Riemannian metric
norm on any finite-dimensional model space `E` (§3.3): there exist positive constants `0 < c ≤ C`
such that `c * ‖τ‖ ^ 2 ≤ pullbackMetric g_p Dφ_inv τ τ ≤ C * ‖τ‖ ^ 2` for all `τ : E`. -/
theorem pullbackMetric_equiv_norm_sq [FiniteDimensional ℝ E]
    (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hpos : ∀ v ≠ 0, 0 < g_p v v)
    (hcont : Continuous (fun p : F × F ↦ g_p p.1 p.2))
    {Dφ_inv : E →ₗ[ℝ] F} (hinj : Function.Injective Dφ_inv) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ τ : E,
      c * ‖τ‖ ^ 2 ≤ pullbackMetric g_p Dφ_inv τ τ ∧
        pullbackMetric g_p Dφ_inv τ τ ≤ C * ‖τ‖ ^ 2 := by
  let q : E → ℝ := fun τ ↦ pullbackMetric g_p Dφ_inv τ τ
  have hq_cont : Continuous q := by
    have hD : Continuous Dφ_inv := Dφ_inv.continuous_of_finiteDimensional
    exact hcont.comp (hD.prodMk hD)
  have hq_smul : ∀ (a : ℝ) (τ : E), q (a • τ) = a ^ 2 * q τ := fun a τ ↦ by
    simp only [q, pullbackMetric_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  by_cases hnt : Nontrivial E
  · have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨e, he⟩ := exists_ne (0 : E)
      refine ⟨‖e‖⁻¹ • e, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
    have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
    obtain ⟨u_min, hu_min, hmin⟩ := hcomp.exists_isMinOn hne hq_cont.continuousOn
    obtain ⟨u_max, hu_max, hmax⟩ := hcomp.exists_isMaxOn hne hq_cont.continuousOn
    have hu_min_ne : u_min ≠ 0 := by
      intro h0
      have : (1 : ℝ) = 0 := by simpa [Metric.mem_sphere, dist_zero_right, h0] using hu_min.symm
      norm_num at this
    have hc_pos : 0 < q u_min := pullbackMetric_self_pos hpos hinj hu_min_ne
    have hle : q u_min ≤ q u_max := hmax hu_min
    refine ⟨q u_min, q u_max, hc_pos, hle, fun τ ↦ ?_⟩
    by_cases hτ : τ = 0
    · subst hτ; simp [q]
    · have hτn : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
      let u : E := ‖τ‖⁻¹ • τ
      have hu : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hτn.ne']
      have hτ_eq : τ = ‖τ‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hτn.ne']
      have hqτ : q τ = ‖τ‖ ^ 2 * q u := by
        conv_lhs => rw [hτ_eq]
        exact hq_smul ‖τ‖ u
      change q u_min * ‖τ‖ ^ 2 ≤ q τ ∧ q τ ≤ q u_max * ‖τ‖ ^ 2
      rw [hqτ]
      have hlo : q u_min ≤ q u := hmin hu
      have hhi : q u ≤ q u_max := hmax hu
      constructor
      · nlinarith [sq_nonneg ‖τ‖]
      · nlinarith [sq_nonneg ‖τ‖]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, 1, zero_lt_one, le_rfl, fun τ ↦ ?_⟩
    have h0 : τ = 0 := Subsingleton.elim τ 0
    subst h0
    simp

end PullbackMetric

end Papers.arxiv_2501_12678
