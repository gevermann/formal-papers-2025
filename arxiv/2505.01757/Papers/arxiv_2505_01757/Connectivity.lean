module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.FiedlerInequality
public import TauCeti.Combinatorics.Digraph.Connectivity

/-!
# Sensor Network Node and Link Connectivity

This module formalizes the sensor-network digraph connectivity primitives, degree and Fiedler
connectivity bounds, and the 6-sensor octahedron benchmark network (`K_{2,2,2}`).

## Source correspondence

Correspondence with `link-rev3.tex` (`arXiv:2505.01757v1`):

* Vertex cuts and link cuts (Section 2.2.1–2.2.2, `link-rev3.tex:152-156`): `IsVertexCut`,
  `deleteArcs`, `IsLinkCut`.
* Definition 1 (`q`-node-connected and `q`-link-connected, `link-rev3.tex:164-166`):
  `IsQNodeConnected`, `IsQLinkConnected`, together with equivalence bridges to
  `TauCeti.IsVertexStrong` (`isQNodeConnected_iff_isVertexStrong`), `TauCeti.IsArcStrong`
  (`isQLinkConnected_iff_isArcStrong`), `TauCeti.vertexStrongConnectivity`
  (`isQNodeConnected_iff_le_vertexStrongConnectivity`), and `TauCeti.arcConnectivity`
  (`isQLinkConnected_iff_le_arcConnectivity`).
* Equation (4) (`eq_kappa`, `link-rev3.tex:159-162`): directed degree lower bounds
  (`succ_le_outDegree_of_isQLinkConnected`, `succ_le_inDegree_of_isQLinkConnected`,
  `succ_le_outDegree_of_isQNodeConnected`), the directed Whitney–degree chain
  `equation_four_directed_chain` on canonical `TauCeti.vertexStrongConnectivity` and
  `TauCeti.arcConnectivity` invariants, and the undirected Fiedler–Whitney–degree chain
  `equation_four_undirected_chain` via
  `PaperLib.Combinatorics.AlgebraicConnectivity.FiedlerInequality`.
* Figure 2 (`fig_graph0.pdf`, `link-rev3.tex:168-173`) and Figure 4 / Section 4
  (`fig_graph_net.jpg`, `link-rev3.tex:424-454`): 6-sensor 4-regular octahedron network
  `sensorNetworkFinSix : Digraph (Fin 6)`, isomorphic to `SimpleGraph.octahedronGraph`
  (`sensorNetworkSimpleSixIsoOctahedron`), verified to be `3`-node- and `3`-link-connected and not
  `4`-connected.

## Source notes

* Equation (4) (`eq_kappa`, `link-rev3.tex:159-161`): the inequality `a(G) ≤ κ(G)` fails on
  complete graphs `K_n` (`n ≥ 2`), where `a(K_n) = n > n - 1 = κ(K_n)`. Witnessed on `K₃` in
  `equation_four_complete_graph_counterexample` and repaired in `equation_four_undirected_chain` by
  requiring `G ≠ ⊤`.
* Figure 4 caption (`fig_graph_net`, `link-rev3.tex:428`) vs. Section 4 text (`link-rev3.tex:451`):
  the caption describes `sensorNetworkFinSix` as `2`-node/link-connected while the text states
  `3`-node/link-connected; both the sharp `q = 3` connectivity (with `q = 4` sharpness) and the
  `q = 2` weakening are proved.
-/

public section

namespace Papers.arxiv_2505_01757

open Relation

variable {V : Type*}

section CutsAndArcDeletion

/-- The subdigraph obtained from `𝒢` by deleting a finite set `F` of directed communication
links. -/
def deleteArcs (𝒢 : Digraph V) (F : Finset (V × V)) : Digraph V :=
  Digraph.ofArcSet (𝒢.arcSet \ (F : Set (V × V)))

lemma deleteArcs_def (𝒢 : Digraph V) (F : Finset (V × V)) :
    deleteArcs 𝒢 F = Digraph.ofArcSet (𝒢.arcSet \ (F : Set (V × V))) := by
  rw [deleteArcs]

@[simp]
theorem deleteArcs_adj (𝒢 : Digraph V) (F : Finset (V × V)) (u v : V) :
    (deleteArcs 𝒢 F).Adj u v ↔ 𝒢.Adj u v ∧ (u, v) ∉ F := by
  simp [deleteArcs, Digraph.ofArcSet_adj, Digraph.mem_arcSet_iff]

@[simp]
theorem deleteArcs_empty (𝒢 : Digraph V) : deleteArcs 𝒢 ∅ = 𝒢 := by
  ext u v
  simp

theorem deleteArcs_le (𝒢 : Digraph V) (F : Finset (V × V)) : deleteArcs 𝒢 F ≤ 𝒢 := by
  intro u v huv
  exact (deleteArcs_adj 𝒢 F u v).mp huv |>.1

theorem deleteArcs_anti (𝒢 : Digraph V) {F₁ F₂ : Finset (V × V)} (hF : F₁ ⊆ F₂) :
    deleteArcs 𝒢 F₂ ≤ deleteArcs 𝒢 F₁ := by
  intro u v huv
  rw [deleteArcs_adj] at huv ⊢
  exact ⟨huv.1, fun hmem ↦ huv.2 (hF hmem)⟩

theorem deleteArcs_mono {𝒢₁ 𝒢₂ : Digraph V} (hle : 𝒢₁ ≤ 𝒢₂) (F : Finset (V × V)) :
    deleteArcs 𝒢₁ F ≤ deleteArcs 𝒢₂ F := by
  intro u v huv
  rw [deleteArcs_adj] at huv ⊢
  exact ⟨hle huv.1, huv.2⟩

/-- An `(i, j)`-cut in a sensor digraph `𝒢` is a finite subset `S` of vertices not containing
`i` or `j` such that after removing `S`, the induced digraph on `Sᶜ` contains no directed path
from `i` to `j`. -/
def IsVertexCut (𝒢 : Digraph V) (i j : V) (S : Finset V) : Prop :=
  ∃ (hi : i ∈ (S : Set V)ᶜ) (hj : j ∈ (S : Set V)ᶜ),
    ¬ ReflTransGen (𝒢.induce (S : Set V)ᶜ).Adj ⟨i, hi⟩ ⟨j, hj⟩

lemma isVertexCut_def (𝒢 : Digraph V) (i j : V) (S : Finset V) :
    IsVertexCut 𝒢 i j S =
      ∃ (hi : i ∈ (S : Set V)ᶜ) (hj : j ∈ (S : Set V)ᶜ),
        ¬ ReflTransGen (𝒢.induce (S : Set V)ᶜ).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [IsVertexCut]

@[simp]
theorem isVertexCut_iff {𝒢 : Digraph V} {i j : V} {S : Finset V} :
    IsVertexCut 𝒢 i j S ↔
      ∃ (hi : i ∈ (S : Set V)ᶜ) (hj : j ∈ (S : Set V)ᶜ),
        ¬ ReflTransGen (𝒢.induce (S : Set V)ᶜ).Adj ⟨i, hi⟩ ⟨j, hj⟩ := .rfl

/-- A link cut in `𝒢` is a finite set `F` of directed arcs whose removal leaves `deleteArcs 𝒢 F`
not strongly connected. -/
def IsLinkCut (𝒢 : Digraph V) (F : Finset (V × V)) : Prop :=
  ¬ (deleteArcs 𝒢 F).IsStronglyConnected

lemma isLinkCut_def (𝒢 : Digraph V) (F : Finset (V × V)) :
    IsLinkCut 𝒢 F = ¬ (deleteArcs 𝒢 F).IsStronglyConnected := by
  rw [IsLinkCut]

@[simp]
theorem isLinkCut_iff {𝒢 : Digraph V} {F : Finset (V × V)} :
    IsLinkCut 𝒢 F ↔ ¬ (deleteArcs 𝒢 F).IsStronglyConnected := .rfl

end CutsAndArcDeletion

section QConnectivity

/-- A sensor network `𝒢` on a finite vertex set `V` is `q`-node-connected if `q < Fintype.card V`
and for every removed sensor subset `S` with `S.card ≤ q`, the induced subdigraph on the
surviving sensors `(S : Set V)ᶜ` is strongly connected. -/
def IsQNodeConnected [Fintype V] (𝒢 : Digraph V) (q : ℕ) : Prop :=
  q < Fintype.card V ∧
    ∀ S : Finset V, S.card ≤ q → (𝒢.induce (S : Set V)ᶜ).IsStronglyConnected

lemma isQNodeConnected_def [Fintype V] (𝒢 : Digraph V) (q : ℕ) :
    IsQNodeConnected 𝒢 q =
      (q < Fintype.card V ∧
        ∀ S : Finset V, S.card ≤ q → (𝒢.induce (S : Set V)ᶜ).IsStronglyConnected) := by
  rw [IsQNodeConnected]

theorem isQNodeConnected_iff [Fintype V] {𝒢 : Digraph V} {q : ℕ} :
    IsQNodeConnected 𝒢 q ↔
      q < Fintype.card V ∧
        ∀ S : Finset V, S.card ≤ q → (𝒢.induce (S : Set V)ᶜ).IsStronglyConnected := .rfl

theorem IsQNodeConnected.card_lt [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (h : IsQNodeConnected 𝒢 q) : q < Fintype.card V := h.1

theorem IsQNodeConnected.isStronglyConnected_induce [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (h : IsQNodeConnected 𝒢 q) {S : Finset V} (hS : S.card ≤ q) :
    (𝒢.induce (S : Set V)ᶜ).IsStronglyConnected := h.2 S hS

/-- If `S.card ≤ q` and `q < Fintype.card V`, the surviving sensor type `(S : Set V)ᶜ` is
nonempty. -/
theorem nonempty_compl_of_card_le [Fintype V] {q : ℕ}
    (hq : q < Fintype.card V) {S : Finset V} (hS : S.card ≤ q) :
    Nonempty ((S : Set V)ᶜ : Set V) := by
  classical
  have hlt : S.card < (Finset.univ : Finset V).card := by
    simpa using lt_of_le_of_lt hS hq
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨⟨v, hv⟩⟩

/-- A sensor network `𝒢` is `q`-link-connected if it remains strongly connected after removing any
set `F` of up to `q` communication links. -/
def IsQLinkConnected (𝒢 : Digraph V) (q : ℕ) : Prop :=
  ∀ F : Finset (V × V), F.card ≤ q → (deleteArcs 𝒢 F).IsStronglyConnected

lemma isQLinkConnected_def (𝒢 : Digraph V) (q : ℕ) :
    IsQLinkConnected 𝒢 q =
      ∀ F : Finset (V × V), F.card ≤ q → (deleteArcs 𝒢 F).IsStronglyConnected := by
  rw [IsQLinkConnected]

theorem isQLinkConnected_iff {𝒢 : Digraph V} {q : ℕ} :
    IsQLinkConnected 𝒢 q ↔
      ∀ F : Finset (V × V), F.card ≤ q → (deleteArcs 𝒢 F).IsStronglyConnected := .rfl

theorem IsQLinkConnected.isStronglyConnected_deleteArcs {𝒢 : Digraph V} {q : ℕ}
    (h : IsQLinkConnected 𝒢 q) {F : Finset (V × V)} (hF : F.card ≤ q) :
    (deleteArcs 𝒢 F).IsStronglyConnected := h F hF

/-- A `q`-link-connected sensor network is strongly connected (when `0` links are removed). -/
theorem IsQLinkConnected.isStronglyConnected {𝒢 : Digraph V} {q : ℕ}
    (h : IsQLinkConnected 𝒢 q) : 𝒢.IsStronglyConnected := by
  simpa using h ∅ (Nat.zero_le q)

@[simp]
theorem isQLinkConnected_zero_iff {𝒢 : Digraph V} :
    IsQLinkConnected 𝒢 0 ↔ 𝒢.IsStronglyConnected := by
  refine ⟨IsQLinkConnected.isStronglyConnected, fun h F hF ↦ ?_⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at hF
  subst hF
  simpa using h

/-- Helper linking `ReflTransGen` on `(𝒢.induce U)` with `ReflTransGen` on `𝒢` when
`U = Set.univ`. -/
private theorem reflTransGen_induce_of_eq_univ (𝒢 : Digraph V) {U : Set V} (hU : ∀ x : V, x ∈ U)
    (u v : V) :
    ReflTransGen (𝒢.induce U).Adj ⟨u, hU u⟩ ⟨v, hU v⟩ ↔ ReflTransGen 𝒢.Adj u v := by
  constructor
  · intro h
    have haux : ∀ (a b : U),
        ReflTransGen (𝒢.induce U).Adj a b → ReflTransGen 𝒢.Adj a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mp hxy)
    exact haux ⟨u, hU u⟩ ⟨v, hU v⟩ h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail (Digraph.induce_adj.mpr hxy)

/-- A `q`-node-connected sensor network is strongly connected (when `0` nodes are removed). -/
theorem IsQNodeConnected.isStronglyConnected [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (h : IsQNodeConnected 𝒢 q) : 𝒢.IsStronglyConnected := by
  have hind := h.isStronglyConnected_induce (S := ∅) (Nat.zero_le q)
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hind ⊢
  intro u v
  have hU : ∀ x : V, x ∈ ((∅ : Finset V) : Set V)ᶜ := by simp
  exact (reflTransGen_induce_of_eq_univ 𝒢 hU u v).mp (hind ⟨u, hU u⟩ ⟨v, hU v⟩)

@[simp]
theorem isQNodeConnected_zero_iff [Fintype V] [Nonempty V] {𝒢 : Digraph V} :
    IsQNodeConnected 𝒢 0 ↔ 𝒢.IsStronglyConnected := by
  refine ⟨IsQNodeConnected.isStronglyConnected, fun h ↦ ⟨Fintype.card_pos, fun S hS ↦ ?_⟩⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at hS
  subst hS
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have hU : ∀ x : V, x ∈ ((∅ : Finset V) : Set V)ᶜ := by simp
  exact (reflTransGen_induce_of_eq_univ 𝒢 hU u v).mpr (h.reflTransGen u v)

/-- Monotonicity of `q`-node-connectivity in the fault tolerance budget `q`. -/
theorem IsQNodeConnected.anti_q [Fintype V] {𝒢 : Digraph V} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (h : IsQNodeConnected 𝒢 q₂) : IsQNodeConnected 𝒢 q₁ :=
  ⟨lt_of_le_of_lt hq h.1, fun S hS ↦ h.2 S (hS.trans hq)⟩

/-- Monotonicity of `q`-link-connectivity in the fault tolerance budget `q`. -/
theorem IsQLinkConnected.anti_q {𝒢 : Digraph V} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (h : IsQLinkConnected 𝒢 q₂) : IsQLinkConnected 𝒢 q₁ :=
  fun F hF ↦ h F (hF.trans hq)

/-- Adding communication links to `𝒢` preserves `q`-node-connectivity. -/
theorem IsQNodeConnected.mono_digraph [Fintype V] {𝒢₁ 𝒢₂ : Digraph V} {q : ℕ}
    (hle : 𝒢₁ ≤ 𝒢₂) (h : IsQNodeConnected 𝒢₁ q) : IsQNodeConnected 𝒢₂ q := by
  refine ⟨h.1, fun S hS ↦ (h.2 S hS).mono ?_⟩
  intro u v huv
  exact Digraph.induce_adj.mpr (hle (Digraph.induce_adj.mp huv))

/-- Adding communication links to `𝒢` preserves `q`-link-connectivity. -/
theorem IsQLinkConnected.mono_digraph {𝒢₁ 𝒢₂ : Digraph V} {q : ℕ}
    (hle : 𝒢₁ ≤ 𝒢₂) (h : IsQLinkConnected 𝒢₁ q) : IsQLinkConnected 𝒢₂ q :=
  fun F hF ↦ (h F hF).mono (deleteArcs_mono hle F)

/-- Equivalence between `q`-node-connectivity and the absence of `(i, j)`-vertex cuts of size
`≤ q`. -/
theorem isQNodeConnected_iff_forall_not_isVertexCut [Fintype V] {𝒢 : Digraph V} {q : ℕ} :
    IsQNodeConnected 𝒢 q ↔
      q < Fintype.card V ∧
        ∀ (S : Finset V), S.card ≤ q → ∀ i j : V, ¬ IsVertexCut 𝒢 i j S := by
  refine ⟨fun h ↦ ⟨h.1, fun S hS i j ⟨hi, hj, hnot⟩ ↦ ?_⟩, fun h ↦ ⟨h.1, fun S hS ↦ ?_⟩⟩
  · exact hnot ((h.2 S hS).reflTransGen ⟨i, hi⟩ ⟨j, hj⟩)
  · rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    by_contra hnot
    exact h.2 S hS i j ⟨hi, hj, hnot⟩

/-- Equivalence between `q`-link-connectivity and the absence of link cuts of size `≤ q`. -/
theorem isQLinkConnected_iff_forall_not_isLinkCut {𝒢 : Digraph V} {q : ℕ} :
    IsQLinkConnected 𝒢 q ↔ ∀ F : Finset (V × V), F.card ≤ q → ¬ IsLinkCut 𝒢 F := by
  simp [IsQLinkConnected, IsLinkCut]

/-- `IsQLinkConnected 𝒢 q` coincides unconditionally with `TauCeti.IsArcStrong 𝒢.AdjHom (q + 1)`. -/
theorem isQLinkConnected_iff_isArcStrong {𝒢 : Digraph V} {q : ℕ} :
    IsQLinkConnected 𝒢 q ↔ TauCeti.IsArcStrong 𝒢.AdjHom (q + 1) := by
  classical
  rw [isQLinkConnected_iff, Digraph.isArcStrong_iff]
  constructor
  · intro h F hF s t
    let F₀ : Finset (V × V) := F.image fun e ↦ (e.1, e.2.1)
    have hF₀ : F₀.card ≤ q :=
      Nat.lt_succ_iff.mp (lt_of_le_of_lt Finset.card_image_le hF)
    have hle : deleteArcs 𝒢 F₀ ≤ 𝒢.deleteArrows (F : Set _) := by
      intro u v huv
      rw [deleteArcs_adj] at huv
      rw [Digraph.deleteArrows_adj]
      refine ⟨⟨huv.1⟩, fun hmem ↦ huv.2 ?_⟩
      exact Finset.mem_image.mpr ⟨⟨u, v, ⟨huv.1⟩⟩, hmem, rfl⟩
    exact ((h F₀ hF₀).mono hle).reflTransGen s t
  · intro h F₀ hF₀
    let F₁ : Finset (V × V) := F₀.filter fun p : V × V ↦ 𝒢.Adj p.1 p.2
    let F : Finset (Σ v w : V, 𝒢.AdjHom v w) :=
      F₁.attach.image fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, ⟨(Finset.mem_filter.mp hp).2⟩⟩
    have hF : F.card < q + 1 := by
      have h1 : F.card ≤ F₁.attach.card := Finset.card_image_le
      have h2 : F₁.attach.card = F₁.card := Finset.card_attach
      have h3 : F₁.card ≤ F₀.card := Finset.card_filter_le _ _
      omega
    have hle : 𝒢.deleteArrows (F : Set _) ≤ deleteArcs 𝒢 F₀ := by
      intro u v huv
      rw [Digraph.deleteArrows_adj] at huv
      rcases huv with ⟨e, he⟩
      rw [deleteArcs_adj]
      refine ⟨e.down, fun hmem ↦ he ?_⟩
      have hp : (u, v) ∈ F₁ := Finset.mem_filter.mpr ⟨hmem, e.down⟩
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, ?_⟩
      rcases e with ⟨_⟩
      rfl
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    intro s t
    exact ReflTransGen.mono (fun _ _ hadj ↦ hle hadj) s t (h F hF s t)

/-- Any `(q + 1)`-vertex-strong finite digraph in the sense of `TauCeti.IsVertexStrong` is
`q`-node-connected (`IsQNodeConnected 𝒢 q`). -/
theorem isVertexStrong_succ_implies_isQNodeConnected [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (h : TauCeti.IsVertexStrong 𝒢.AdjHom (q + 1)) : IsQNodeConnected 𝒢 q := by
  rw [Digraph.isVertexStrong_iff] at h
  have hcard : q + 1 < Fintype.card V := by
    have h1 := h.1
    rw [ENat.card_eq_coe_fintype_card] at h1
    exact_mod_cast h1
  refine ⟨by omega, fun S hS ↦ ?_⟩
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  exact h.2 S (by omega)

/-- Whenever `q + 1 < Fintype.card V`, `IsQNodeConnected 𝒢 q` coincides with
`TauCeti.IsVertexStrong 𝒢.AdjHom (q + 1)`. -/
theorem isQNodeConnected_iff_isVertexStrong [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (hq : q + 1 < Fintype.card V) :
    IsQNodeConnected 𝒢 q ↔ TauCeti.IsVertexStrong 𝒢.AdjHom (q + 1) := by
  refine ⟨fun h ↦ ?_, isVertexStrong_succ_implies_isQNodeConnected⟩
  rw [Digraph.isVertexStrong_iff]
  refine ⟨?_, fun X hX s t ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hq
  · exact (h.isStronglyConnected_induce (by omega)).reflTransGen s t

/-- `IsQLinkConnected 𝒢 q` coincides with
`((q + 1 : ℕ) : ℕ∞) ≤ TauCeti.arcConnectivity 𝒢.AdjHom`. -/
theorem isQLinkConnected_iff_le_arcConnectivity {𝒢 : Digraph V} {q : ℕ} :
    IsQLinkConnected 𝒢 q ↔ ((q + 1 : ℕ) : ℕ∞) ≤ TauCeti.arcConnectivity 𝒢.AdjHom :=
  isQLinkConnected_iff_isArcStrong.trans (TauCeti.isArcStrong_iff_le_arcConnectivity (q + 1))

/-- Whenever `q + 1 < Fintype.card V`, `IsQNodeConnected 𝒢 q` coincides with
`((q + 1 : ℕ) : ℕ∞) ≤ TauCeti.vertexStrongConnectivity 𝒢.AdjHom`. -/
theorem isQNodeConnected_iff_le_vertexStrongConnectivity [Fintype V] {𝒢 : Digraph V} {q : ℕ}
    (hq : q + 1 < Fintype.card V) :
    IsQNodeConnected 𝒢 q ↔ ((q + 1 : ℕ) : ℕ∞) ≤ TauCeti.vertexStrongConnectivity 𝒢.AdjHom := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact (isQNodeConnected_iff_isVertexStrong hq).trans
    (TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity (q + 1))

end QConnectivity

section DegreeAndConnectivityBounds

variable [Fintype V]

/-- The set of outgoing arcs from vertex `v` in `𝒢` as a `Finset (V × V)`. -/
def outArcFinset (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) : Finset (V × V) :=
  (Finset.univ.filter fun w ↦ 𝒢.Adj v w).map
    ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2⟩

lemma outArcFinset_def (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) :
    outArcFinset 𝒢 v =
      (Finset.univ.filter fun w ↦ 𝒢.Adj v w).map
        ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2⟩ := by
  rw [outArcFinset]

@[simp]
theorem mem_outArcFinset_iff (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) (e : V × V) :
    e ∈ outArcFinset 𝒢 v ↔ e.1 = v ∧ 𝒢.Adj v e.2 := by
  rcases e with ⟨a, b⟩
  simp only [outArcFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, heq⟩
    rcases Prod.mk.injEq v w a b |>.mp heq with ⟨rfl, rfl⟩
    exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hab⟩
    exact ⟨b, hab, rfl⟩

@[simp]
theorem card_outArcFinset (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) :
    (outArcFinset 𝒢 v).card = 𝒢.outDegree v := by
  rw [outArcFinset, Finset.card_map, Digraph.outDegree_eq_card_filter]

/-- The set of incoming arcs to vertex `v` in `𝒢` as a `Finset (V × V)`. -/
def inArcFinset (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) : Finset (V × V) :=
  (Finset.univ.filter fun u ↦ 𝒢.Adj u v).map
    ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1⟩

lemma inArcFinset_def (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) :
    inArcFinset 𝒢 v =
      (Finset.univ.filter fun u ↦ 𝒢.Adj u v).map
        ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1⟩ := by
  rw [inArcFinset]

@[simp]
theorem mem_inArcFinset_iff (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) (e : V × V) :
    e ∈ inArcFinset 𝒢 v ↔ e.2 = v ∧ 𝒢.Adj e.1 v := by
  rcases e with ⟨a, b⟩
  simp only [inArcFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, heq⟩
    rcases Prod.mk.injEq u v a b |>.mp heq with ⟨rfl, rfl⟩
    exact ⟨rfl, hu⟩
  · rintro ⟨rfl, hab⟩
    exact ⟨a, hab, rfl⟩

@[simp]
theorem card_inArcFinset (𝒢 : Digraph V) [DecidableRel 𝒢.Adj] (v : V) :
    (inArcFinset 𝒢 v).card = 𝒢.inDegree v := by
  rw [inArcFinset, Finset.card_map, Digraph.inDegree_eq_card_filter]

/-- In any nontrivial `q`-link-connected sensor digraph `𝒢`, every sensor node `v` has out-degree
at least `q + 1`. -/
theorem succ_le_outDegree_of_isQLinkConnected [Nontrivial V] {𝒢 : Digraph V} {q : ℕ}
    (h : IsQLinkConnected 𝒢 q) (v : V) : q + 1 ≤ 𝒢.outDegree v := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : (outArcFinset 𝒢 v).card ≤ q := by
    rw [card_outArcFinset]
    omega
  have hsc := h (outArcFinset 𝒢 v) hle
  obtain ⟨w, hw⟩ := exists_ne v
  have hpath := hsc.reflTransGen v w
  have haux : ∀ x : V, ReflTransGen (deleteArcs 𝒢 (outArcFinset 𝒢 v)).Adj v x → x = v := by
    intro x hvx
    induction hvx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      rw [deleteArcs_adj, mem_outArcFinset_iff] at hbc
      exact (hbc.2 ⟨rfl, hbc.1⟩).elim
  exact hw (haux w hpath)

/-- In any nontrivial `q`-link-connected sensor digraph `𝒢`, every sensor node `v` has in-degree
at least `q + 1`. -/
theorem succ_le_inDegree_of_isQLinkConnected [Nontrivial V] {𝒢 : Digraph V} {q : ℕ}
    (h : IsQLinkConnected 𝒢 q) (v : V) : q + 1 ≤ 𝒢.inDegree v := by
  classical
  by_contra hlt
  push Not at hlt
  have hle : (inArcFinset 𝒢 v).card ≤ q := by
    rw [card_inArcFinset]
    omega
  have hsc := h (inArcFinset 𝒢 v) hle
  obtain ⟨u, hu⟩ := exists_ne v
  have hpath := hsc.reflTransGen u v
  have haux : ∀ x : V, ReflTransGen (deleteArcs 𝒢 (inArcFinset 𝒢 v)).Adj x v → x = v := by
    intro x hxv
    refine ReflTransGen.head_induction_on hxv rfl ?_
    intro a b hab _ ih
    subst ih
    rw [deleteArcs_adj, mem_inArcFinset_iff] at hab
    exact (hab.2 ⟨rfl, hab.1⟩).elim
  exact hu (haux u hpath)

/-- In any loopless `q`-node-connected sensor digraph `𝒢` with `q + 1 < Fintype.card V`, every
sensor node `v` has out-degree at least `q + 1`. -/
theorem succ_le_outDegree_of_isQNodeConnected {𝒢 : Digraph V} {q : ℕ}
    (hloop : 𝒢.IsLoopless) (h : IsQNodeConnected 𝒢 q) (hcard : q + 1 < Fintype.card V) (v : V) :
    q + 1 ≤ 𝒢.outDegree v := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset V := Finset.univ.filter fun w ↦ 𝒢.Adj v w
  have hScard : S.card = 𝒢.outDegree v := (Digraph.outDegree_eq_card_filter 𝒢 v).symm
  have hSle : S.card ≤ q := by omega
  have hvS : v ∈ (S : Set V)ᶜ := by
    simp [S, hloop.not_adj_self v]
  have hlt_univ : (insert v S).card < (Finset.univ : Finset V).card := by
    have hle_ins : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le v S
    simpa using lt_of_le_of_lt (hle_ins.trans (Nat.add_le_add_right hSle 1)) hcard
  obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  rw [Finset.mem_insert, not_or] at hw_not
  have hwS : w ∈ (S : Set V)ᶜ := by
    simpa [S] using hw_not.2
  have hsc := h.isStronglyConnected_induce hSle
  have hpath := hsc.reflTransGen ⟨v, hvS⟩ ⟨w, hwS⟩
  have haux :
      ∀ (x : ((S : Set V)ᶜ : Set V)),
        ReflTransGen (𝒢.induce (S : Set V)ᶜ).Adj ⟨v, hvS⟩ x → x.1 = v := by
    intro x hvx
    induction hvx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hadj : 𝒢.Adj v c.1 := ih ▸ Digraph.induce_adj.mp hbc
      have hcS : c.1 ∈ S := by simp [S, hadj]
      exact (c.2 hcS).elim
  exact hw_not.1 (haux ⟨w, hwS⟩ hpath)

/-- Directed Equation (4) (`eq_kappa`): for every nontrivial finite digraph `𝒢` and vertex `v`,
the canonical `TauCeti` vertex strong connectivity, arc connectivity, and out- and in-degrees
satisfy `κ(𝒢) ≤ e(𝒢) ≤ d_out(v)` and `e(𝒢) ≤ d_in(v)`. -/
theorem equation_four_directed_chain [Nontrivial V] (𝒢 : Digraph V) (v : V) :
    TauCeti.vertexStrongConnectivity 𝒢.AdjHom ≤ TauCeti.arcConnectivity 𝒢.AdjHom ∧
      TauCeti.arcConnectivity 𝒢.AdjHom ≤ (𝒢.outDegree v : ℕ∞) ∧
      TauCeti.arcConnectivity 𝒢.AdjHom ≤ (𝒢.inDegree v : ℕ∞) := by
  classical
  refine ⟨TauCeti.vertexStrongConnectivity_le_arcConnectivity, ?_, ?_⟩
  · rw [Digraph.outDegree_eq_card_filter]
    exact Digraph.arcConnectivity_le_card_out v
  · rw [Digraph.inDegree_eq_card_filter]
    exact Digraph.arcConnectivity_le_card_in v

/-- For every finite non-complete simple graph `G ≠ ⊤`, algebraic connectivity, vertex
connectivity, edge connectivity, and minimum degree satisfy `a(G) ≤ κ(G) ≤ e(G) ≤ d_min(G)`. -/
theorem equation_four_undirected_chain (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G ≠ ⊤) :
    G.algebraicConnectivity ≤ (G.vertexConnectivity.toNat : ℝ) ∧
      G.vertexConnectivity.toNat ≤ G.edgeConnectivity.toNat ∧
      G.edgeConnectivity.toNat ≤ G.minDegree := by
  have h := PaperLib.SimpleGraph.fiedler_inequality G hne
  exact ⟨h.1, Nat.cast_le.mp h.2.1, Nat.cast_le.mp h.2.2⟩

/-- On the complete graph `K₃` (`SimpleGraph (Fin 3)`), algebraic connectivity equals `3` while
vertex connectivity equals `2`, showing that `a(G) ≤ κ(G)` fails when `G = ⊤`. -/
theorem equation_four_complete_graph_counterexample :
    ((⊤ : SimpleGraph (Fin 3)).vertexConnectivity.toNat : ℝ) <
        (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity ∧
      (⊤ : SimpleGraph (Fin 3)).vertexConnectivity = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  have h := PaperLib.SimpleGraph.fiedler_inequality_top_fin_three_sharp
  refine ⟨h.2.2, ?_, h.2.1⟩
  rw [← ENat.natCast_toNat (⊤ : SimpleGraph (Fin 3)).vertexConnectivity_ne_top, h.1]
  rfl

end DegreeAndConnectivityBounds

section CompleteAndExampleSensorNetworks

variable [Fintype V]

/-- The complete loopless sensor network `(⊤ : Digraph V).loopless` is `q`-node-connected whenever
`q < Fintype.card V`. -/
theorem isQNodeConnected_top_loopless {q : ℕ} (hq : q < Fintype.card V) :
    IsQNodeConnected (⊤ : Digraph V).loopless q := by
  refine ⟨hq, fun S hS ↦ ?_⟩
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : u = v
  · subst huv
    exact .refl
  · apply ReflTransGen.single
    rw [Digraph.induce_adj, Digraph.loopless_adj]
    exact ⟨trivial, huv⟩

/-- The complete loopless sensor network `(⊤ : Digraph V).loopless` is `q`-link-connected whenever
`q + 1 < Fintype.card V`. -/
theorem isQLinkConnected_top_loopless {q : ℕ} (hq : q + 1 < Fintype.card V) :
    IsQLinkConnected (⊤ : Digraph V).loopless q := by
  classical
  intro F hF
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  by_cases huv : u = v
  · subst huv
    exact .refl
  · by_cases hdir : (u, v) ∉ F
    · apply ReflTransGen.single
      rw [deleteArcs_adj]
      simp [huv, hdir]
    · push Not at hdir
      let B : Finset V :=
        insert u (insert v (F.image fun e ↦ if e.1 = u then e.2 else e.1))
      have himg_le : (F.image fun e ↦ if e.1 = u then e.2 else e.1).card ≤ F.card :=
        Finset.card_image_le
      have huv_mem : v ∈ F.image (fun e ↦ if e.1 = u then e.2 else e.1) := by
        rw [Finset.mem_image]
        exact ⟨(u, v), hdir, by simp⟩
      have hins_v :
          insert v (F.image fun e ↦ if e.1 = u then e.2 else e.1) =
            F.image (fun e ↦ if e.1 = u then e.2 else e.1) :=
        Finset.insert_eq_of_mem huv_mem
      have hB_le : B.card ≤ q + 1 := by
        dsimp [B]
        rw [hins_v]
        exact (Finset.card_insert_le u _).trans (Nat.add_le_add_right (himg_le.trans hF) 1)
      have hB_lt : B.card < (Finset.univ : Finset V).card := by
        simpa using lt_of_le_of_lt hB_le hq
      obtain ⟨w, -, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
      have hwu : w ≠ u := by
        intro h1
        apply hwB
        simp [B, h1]
      have hwv : w ≠ v := by
        intro h1
        apply hwB
        simp [B, h1]
      have huwF : (u, w) ∉ F := by
        intro hmem
        apply hwB
        simp only [B, Finset.mem_insert, Finset.mem_image]
        refine Or.inr (Or.inr ⟨(u, w), hmem, ?_⟩)
        simp
      have hwvF : (w, v) ∉ F := by
        intro hmem
        apply hwB
        simp only [B, Finset.mem_insert, Finset.mem_image]
        refine Or.inr (Or.inr ⟨(w, v), hmem, ?_⟩)
        simp [hwu]
      have hadj1 : (deleteArcs (⊤ : Digraph V).loopless F).Adj u w := by
        rw [deleteArcs_adj]
        simp [hwu.symm, huwF]
      have hadj2 : (deleteArcs (⊤ : Digraph V).loopless F).Adj w v := by
        rw [deleteArcs_adj]
        simp [hwv, hwvF]
      exact (ReflTransGen.single hadj1).tail hadj2

/-- Concrete `6`-sensor undirected octahedron graph (`K_{2,2,2}`): vertices `0..5` represent sensors
cyclically around the hexagon, adjacent iff `i ≠ j` and `(i.val + 3) % 6 ≠ j.val`. -/
def sensorNetworkSimpleSix : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val + 3) % 6 ≠ j.val
  symm := ⟨fun i j h ↦ ⟨h.1.symm, fun heq ↦ h.2 (by have _ := i.isLt; have _ := j.isLt; omega)⟩⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

lemma sensorNetworkSimpleSix_def :
    sensorNetworkSimpleSix =
      { Adj := fun i j ↦ i ≠ j ∧ (i.val + 3) % 6 ≠ j.val
        symm := ⟨fun i j h ↦
          ⟨h.1.symm, fun heq ↦ h.2 (by have _ := i.isLt; have _ := j.isLt; omega)⟩⟩
        loopless := ⟨fun i h ↦ h.1 rfl⟩ } := by
  rw [sensorNetworkSimpleSix]

@[simp]
theorem sensorNetworkSimpleSix_adj (i j : Fin 6) :
    sensorNetworkSimpleSix.Adj i j ↔ i ≠ j ∧ (i.val + 3) % 6 ≠ j.val := .rfl

instance instDecidableRelSensorNetworkSimpleSixAdj : DecidableRel sensorNetworkSimpleSix.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable (i ≠ j ∧ (i.val + 3) % 6 ≠ j.val)

/-- Isomorphism between the cyclic sensor network `sensorNetworkSimpleSix` and the canonical
`SimpleGraph.octahedronGraph`. -/
def sensorNetworkSimpleSixIsoOctahedron :
    sensorNetworkSimpleSix ≃g SimpleGraph.octahedronGraph where
  toEquiv := Equiv.swap 3 5
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Concrete `6`-sensor bidirectional network `sensorNetworkFinSix : Digraph (Fin 6)` given by the
`4`-regular octahedron `K_{2,2,2}`. -/
def sensorNetworkFinSix : Digraph (Fin 6) :=
  sensorNetworkSimpleSix.toDigraph

lemma sensorNetworkFinSix_def : sensorNetworkFinSix = sensorNetworkSimpleSix.toDigraph := by
  rw [sensorNetworkFinSix]

@[simp]
theorem sensorNetworkFinSix_adj (i j : Fin 6) :
    sensorNetworkFinSix.Adj i j ↔ i ≠ j ∧ (i.val + 3) % 6 ≠ j.val :=
  SimpleGraph.toDigraph_adj sensorNetworkSimpleSix i j

instance instDecidableRelSensorNetworkFinSixAdj : DecidableRel sensorNetworkFinSix.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable (i ≠ j ∧ (i.val + 3) % 6 ≠ j.val)

theorem isLoopless_sensorNetworkFinSix : sensorNetworkFinSix.IsLoopless :=
  fun _ h ↦ h.1 rfl

theorem isSymmetric_sensorNetworkFinSix : sensorNetworkFinSix.IsSymmetric :=
  fun u v h ↦ (sensorNetworkSimpleSix.adj_comm u v).mp h

/-- Every sensor in `sensorNetworkFinSix` has out-degree and in-degree `4`. -/
theorem outDegree_sensorNetworkFinSix (i : Fin 6) : sensorNetworkFinSix.outDegree i = 4 := by
  rw [Digraph.outDegree_eq_card_filter]
  fin_cases i <;> decide

private def antipodeFinSix (x : Fin 6) : Fin 6 :=
  ⟨(x.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

private lemma antipodeFinSix_antipodeFinSix (x : Fin 6) :
    antipodeFinSix (antipodeFinSix x) = x := by
  fin_cases x <;> decide

private lemma antipodeFinSix_ne (x : Fin 6) : antipodeFinSix x ≠ x := by
  fin_cases x <;> decide

private lemma sensorNetworkFinSix_adj_iff_ne (x y : Fin 6) :
    sensorNetworkFinSix.Adj x y ↔ y ≠ x ∧ y ≠ antipodeFinSix x := by
  fin_cases x <;> fin_cases y <;> decide

/-- `sensorNetworkFinSix` (`K_{2,2,2}`) is `3`-node-connected. -/
theorem isQNodeConnected_three_sensorNetworkFinSix :
    IsQNodeConnected sensorNetworkFinSix 3 := by
  refine ⟨by decide, fun S hS ↦ ?_⟩
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : u = v
  · subst huv
    exact .refl
  · by_cases hadj : sensorNetworkFinSix.Adj u v
    · exact ReflTransGen.single (Digraph.induce_adj.mpr hadj)
    · have _ : ({u, v} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      have hcard_lt :
          (S ∪ ({u, v} : Finset (Fin 6))).card < (Finset.univ : Finset (Fin 6)).card := by
        have hle := Finset.card_union_le S ({u, v} : Finset (Fin 6))
        have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
        omega
      obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
      rcases hw_not with ⟨hwS, hwu, hwv⟩
      have hu_anti : antipodeFinSix u = v := by
        rw [sensorNetworkFinSix_adj_iff_ne] at hadj
        push Not at hadj
        exact (hadj (Ne.symm huv)).symm
      have huw : sensorNetworkFinSix.Adj u w := by
        rw [sensorNetworkFinSix_adj_iff_ne, hu_anti]
        exact ⟨hwu, hwv⟩
      have hwv_adj : sensorNetworkFinSix.Adj w v := by
        rw [sensorNetworkFinSix_adj_iff_ne]
        refine ⟨Ne.symm hwv, fun hanti ↦ hwu ?_⟩
        exact Eq.symm <| calc
          u = antipodeFinSix (antipodeFinSix u) := (antipodeFinSix_antipodeFinSix u).symm
          _ = antipodeFinSix v := by rw [hu_anti]
          _ = antipodeFinSix (antipodeFinSix w) := by rw [hanti]
          _ = w := antipodeFinSix_antipodeFinSix w
      have hstep1 :
          (sensorNetworkFinSix.induce (S : Set (Fin 6))ᶜ).Adj ⟨u, hu⟩ ⟨w, hwS⟩ :=
        Digraph.induce_adj.mpr huw
      have hstep2 :
          (sensorNetworkFinSix.induce (S : Set (Fin 6))ᶜ).Adj ⟨w, hwS⟩ ⟨v, hv⟩ :=
        Digraph.induce_adj.mpr hwv_adj
      exact (ReflTransGen.single hstep1).tail hstep2

private def octEdgePathArcs (u v w : Fin 6) : Finset (Fin 6 × Fin 6) :=
  if w = v then {(u, w)}
  else if sensorNetworkFinSix.Adj w v then {(u, w), (w, v)}
  else {(u, w), (w, antipodeFinSix u), (antipodeFinSix u, v)}

private lemma mem_octEdgePathArcs_cases {u v w : Fin 6} {e : Fin 6 × Fin 6}
    (he : e ∈ octEdgePathArcs u v w) :
    (e.1 = u ∧ e.2 = w) ∨ (e.1 = w ∧ w ≠ v) ∨
      (e.1 = antipodeFinSix u ∧ w = antipodeFinSix v) := by
  dsimp [octEdgePathArcs] at he
  split_ifs at he with hwv hadj
  · simp only [Finset.mem_singleton] at he
    left
    exact Prod.ext_iff.mp he
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, hwv⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have hw_anti : w = antipodeFinSix v := by
      rw [sensorNetworkFinSix_adj_iff_ne] at hadj
      push Not at hadj
      have hv_anti : v = antipodeFinSix w := hadj (Ne.symm hwv)
      rw [hv_anti, antipodeFinSix_antipodeFinSix]
    rcases he with rfl | rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, hwv⟩
    · right; right; exact ⟨rfl, hw_anti⟩

private lemma disjoint_octEdgePathArcs {u v w₁ w₂ : Fin 6}
    (hw₁ : sensorNetworkFinSix.Adj u w₁) (hw₂ : sensorNetworkFinSix.Adj u w₂) (hne : w₁ ≠ w₂) :
    Disjoint (octEdgePathArcs u v w₁) (octEdgePathArcs u v w₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ antipodeFinSix u := (sensorNetworkFinSix_adj_iff_ne u w₁).mp hw₁
  have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ antipodeFinSix u := (sensorNetworkFinSix_adj_iff_ne u w₂).mp hw₂
  have hau : antipodeFinSix u ≠ u := antipodeFinSix_ne u
  rcases mem_octEdgePathArcs_cases he₁ with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · rcases mem_octEdgePathArcs_cases he₂ with ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hne (h2.symm.trans h2')
    · exact hw₂_ne.1 (h1'.symm.trans h1)
    · exact hau (h1'.symm.trans h1)
  · rcases mem_octEdgePathArcs_cases he₂ with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hw₁_ne.1 (h1.symm.trans h1')
    · exact hne (h1.symm.trans h1')
    · exact hw₁_ne.2 (h1.symm.trans h1')
  · rcases mem_octEdgePathArcs_cases he₂ with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩
    · exact hau (h1.symm.trans h1')
    · exact hw₂_ne.2 (h1'.symm.trans h1)
    · exact hne (h2.trans h2'.symm)

private lemma path_of_disjoint_octEdgePathArcs {u v w : Fin 6} {F : Finset (Fin 6 × Fin 6)}
    (huv : u ≠ v) (hw : sensorNetworkFinSix.Adj u w)
    (hdisj : Disjoint (octEdgePathArcs u v w) F) :
    ReflTransGen (deleteArcs sensorNetworkFinSix F).Adj u v := by
  rw [Finset.disjoint_left] at hdisj
  have hmem : ∀ {a b : Fin 6}, (a, b) ∈ octEdgePathArcs u v w →
      sensorNetworkFinSix.Adj a b → (deleteArcs sensorNetworkFinSix F).Adj a b := by
    intro a b hab hadj
    rw [deleteArcs_adj]
    exact ⟨hadj, hdisj hab⟩
  by_cases hwv : w = v
  · subst hwv
    have hoct : octEdgePathArcs u w w = {(u, w)} := by
      dsimp [octEdgePathArcs]
      split_ifs <;> first | rfl | contradiction
    exact ReflTransGen.single (hmem (hoct ▸ Finset.mem_singleton_self _) hw)
  · by_cases hadj : sensorNetworkFinSix.Adj w v
    · have hoct : octEdgePathArcs u v w = {(u, w), (w, v)} := by
        dsimp [octEdgePathArcs]
        split_ifs
        rfl
      have h1 : (deleteArcs sensorNetworkFinSix F).Adj u w :=
        hmem (hoct ▸ by simp) hw
      have h2 : (deleteArcs sensorNetworkFinSix F).Adj w v :=
        hmem (hoct ▸ by simp) hadj
      exact (ReflTransGen.single h1).tail h2
    · have hoct : octEdgePathArcs u v w =
          {(u, w), (w, antipodeFinSix u), (antipodeFinSix u, v)} := by
        dsimp [octEdgePathArcs]
        split_ifs
        rfl
      have hw_anti : w = antipodeFinSix v := by
        rw [sensorNetworkFinSix_adj_iff_ne] at hadj
        push Not at hadj
        rw [hadj (Ne.symm hwv), antipodeFinSix_antipodeFinSix]
      have hwa : sensorNetworkFinSix.Adj w (antipodeFinSix u) := by
        rw [sensorNetworkFinSix_adj_iff_ne]
        have hwne := (sensorNetworkFinSix_adj_iff_ne u w).mp hw
        refine ⟨hwne.2.symm, fun heq ↦ hwne.1 ?_⟩
        calc
          w = antipodeFinSix (antipodeFinSix w) := (antipodeFinSix_antipodeFinSix w).symm
          _ = antipodeFinSix (antipodeFinSix u) := by rw [← heq]
          _ = u := antipodeFinSix_antipodeFinSix u
      have hav : sensorNetworkFinSix.Adj (antipodeFinSix u) v := by
        rw [sensorNetworkFinSix_adj_iff_ne, antipodeFinSix_antipodeFinSix]
        refine ⟨fun hvu ↦ ?_, fun hvu ↦ huv hvu.symm⟩
        rw [hvu, antipodeFinSix_antipodeFinSix] at hw_anti
        exact ((sensorNetworkFinSix_adj_iff_ne u w).mp hw).1 hw_anti
      have h1 : (deleteArcs sensorNetworkFinSix F).Adj u w :=
        hmem (hoct ▸ by simp) hw
      have h2 : (deleteArcs sensorNetworkFinSix F).Adj w (antipodeFinSix u) :=
        hmem (hoct ▸ by simp) hwa
      have h3 : (deleteArcs sensorNetworkFinSix F).Adj (antipodeFinSix u) v :=
        hmem (hoct ▸ by simp) hav
      exact ((ReflTransGen.single h1).tail h2).tail h3

/-- `sensorNetworkFinSix` (`K_{2,2,2}`) is `3`-link-connected. -/
theorem isQLinkConnected_three_sensorNetworkFinSix :
    IsQLinkConnected sensorNetworkFinSix 3 := by
  intro F hF
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  by_cases huv : u = v
  · subst huv
    exact .refl
  · let outN : Finset (Fin 6) := Finset.univ.filter fun w ↦ sensorNetworkFinSix.Adj u w
    have houtN_card : outN.card = 4 := by
      dsimp [outN]
      rw [← Digraph.outDegree_eq_card_filter]
      exact outDegree_sensorNetworkFinSix u
    by_contra hnot
    have hnonempty : ∀ w ∈ outN, (octEdgePathArcs u v w ∩ F).Nonempty := by
      intro w hw
      rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.disjoint_iff_inter_eq_empty]
      intro hdisj
      exact hnot (path_of_disjoint_octEdgePathArcs huv (Finset.mem_filter.mp hw).2 hdisj)
    have hsum_ge : 4 ≤ ∑ w ∈ outN, (octEdgePathArcs u v w ∩ F).card := by
      calc
        4 = ∑ _w ∈ outN, (1 : ℕ) := by simp [houtN_card]
        _ ≤ ∑ w ∈ outN, (octEdgePathArcs u v w ∩ F).card :=
            Finset.sum_le_sum fun w hw ↦ Finset.card_pos.mpr (hnonempty w hw)
    have hdisj_inter :
        (outN : Set (Fin 6)).PairwiseDisjoint fun w ↦ octEdgePathArcs u v w ∩ F := by
      intro w₁ hw₁ w₂ hw₂ hne
      exact (disjoint_octEdgePathArcs (Finset.mem_filter.mp hw₁).2
        (Finset.mem_filter.mp hw₂).2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbi_eq : (outN.biUnion fun w ↦ octEdgePathArcs u v w ∩ F).card =
        ∑ w ∈ outN, (octEdgePathArcs u v w ∩ F).card := Finset.card_biUnion hdisj_inter
    have hbi_le : (outN.biUnion fun w ↦ octEdgePathArcs u v w ∩ F).card ≤ F.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    omega

/-- Sharpness of `q = 3`: `sensorNetworkFinSix` (`K_{2,2,2}`) is not `4`-node-connected (removing
the `4` vertices `{1, 2, 4, 5}` leaves the antipodal pair `{0, 3}` disconnected). -/
theorem not_isQNodeConnected_four_sensorNetworkFinSix :
    ¬ IsQNodeConnected sensorNetworkFinSix 4 := by
  intro h
  have hsc := h.isStronglyConnected_induce (S := ({1, 2, 4, 5} : Finset (Fin 6))) (by decide)
  have h0 : (0 : Fin 6) ∈ (({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))ᶜ := by decide
  have h3 : (3 : Fin 6) ∈ (({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))ᶜ := by decide
  have hpath := hsc.reflTransGen ⟨0, h0⟩ ⟨3, h3⟩
  have haux :
      ∀ x : ((({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))ᶜ : Set (Fin 6)),
        ReflTransGen (sensorNetworkFinSix.induce _).Adj ⟨0, h0⟩ x → x.1 = 0 := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hadj : sensorNetworkFinSix.Adj 0 c.1 := ih ▸ Digraph.induce_adj.mp hbc
      rcases c with ⟨c₁, hc₁⟩
      fin_cases c₁
      · rfl
      · exact absurd hc₁ (by decide)
      · exact absurd hc₁ (by decide)
      · simp [sensorNetworkFinSix_adj] at hadj
      · exact absurd hc₁ (by decide)
      · exact absurd hc₁ (by decide)
  have h03 : (3 : Fin 6) = 0 := haux ⟨3, h3⟩ hpath
  revert h03
  decide

/-- Sharpness of `q = 3`: `sensorNetworkFinSix` (`K_{2,2,2}`) is not `4`-link-connected (removing
the `4` outgoing arcs of sensor `0` isolates sensor `0`). -/
theorem not_isQLinkConnected_four_sensorNetworkFinSix :
    ¬ IsQLinkConnected sensorNetworkFinSix 4 := by
  intro h
  have hsc := h (outArcFinset sensorNetworkFinSix 0) (by
    rw [card_outArcFinset, outDegree_sensorNetworkFinSix])
  have hpath := hsc.reflTransGen 0 1
  have haux : ∀ x : Fin 6,
      ReflTransGen (deleteArcs sensorNetworkFinSix (outArcFinset sensorNetworkFinSix 0)).Adj 0 x →
        x = 0 := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      rw [deleteArcs_adj, mem_outArcFinset_iff] at hbc
      exact (hbc.2 ⟨rfl, hbc.1⟩).elim
  exact absurd (haux 1 hpath) (by decide)

/-- `sensorNetworkFinSix` is also `2`-node-connected and `2`-link-connected. -/
theorem isQNodeConnected_two_sensorNetworkFinSix :
    IsQNodeConnected sensorNetworkFinSix 2 :=
  isQNodeConnected_three_sensorNetworkFinSix.anti_q (by decide)

theorem isQLinkConnected_two_sensorNetworkFinSix :
    IsQLinkConnected sensorNetworkFinSix 2 :=
  isQLinkConnected_three_sensorNetworkFinSix.anti_q (by decide)

end CompleteAndExampleSensorNetworks

end Papers.arxiv_2505_01757
