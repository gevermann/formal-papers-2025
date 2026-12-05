module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Defs
public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Radius Capture Number of Harmonic Even Graphs and Hypercubes

Formalizes Section 5.3 (*Harmonic even graphs*, `main.tex`,
lines 490–514) of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture
number* (`arXiv:2502.10136`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_10136.IsEvenGraph` and `Papers.arxiv_2502_10136.IsEvenGraph.antipode`:
  even simple graphs (`G.Connected`, `G.ediam ≠ ⊤`, and every vertex has a unique antipodal
  vertex at distance `G.diam`), the involutive antipode map `v ↦ v'`, and the identity
  `IsEvenGraph.radius_eq_ediam` ($\mathrm{rad}(G) = \mathrm{diam}(G)$).
* `Papers.arxiv_2502_10136.IsEvenGraph.dist_of_adj_of_dist_eq_diam` and
  `Papers.arxiv_2502_10136.IsEvenGraph.dist_antipode_of_adj`: Lemma
  proving $d(u, v') = d - 1$ whenever $uv \in E(G)$ in an even graph of diameter $d$.
* `Papers.arxiv_2502_10136.IsHarmonicEvenGraph`,
  `Papers.arxiv_2502_10136.IsHarmonicEvenGraph.antipodeIso`, and
  `Papers.arxiv_2502_10136.IsHarmonicEvenGraph.radiusCaptureNumber_eq`: harmonic even graphs
  and Proposition proving $\mathrm{rc}(G) = \mathrm{rad}(G) - 1$.
* `Papers.arxiv_2502_10136.isEvenGraph_hypercubeGraph`,
  `Papers.arxiv_2502_10136.isHarmonicEvenGraph_hypercubeGraph`,
  `Papers.arxiv_2502_10136.radius_hypercubeGraph`, and
  `Papers.arxiv_2502_10136.radiusCaptureNumber_hypercubeGraph`: verification that every
  hypercube $Q_n$ (`SimpleGraph.hypercubeGraph n`) is harmonic even with $\mathrm{rad}(Q_n) = n$
  and $\mathrm{rc}(Q_n) = n - 1$.

## Source correspondence

* Section 5.3 (Harmonic even graphs, `main.tex`,
  lines 490–514):
  * Definitions and $\rad(G) = \diam(G)$ (line 492): `IsEvenGraph`, `IsEvenGraph.antipode`,
    `IsEvenGraph.radius_eq_ediam`, `IsEvenGraph.radius_eq_diam`, `IsHarmonicEvenGraph`.
  * Lemma (`\label{lemma:evenD}`, lines 494–496): `IsEvenGraph.dist_of_adj_of_dist_eq_diam`,
    `IsEvenGraph.dist_antipode_of_adj`.
  * Proposition (`\label{prop:harmonic-even}`, lines 498–504):
    `IsHarmonicEvenGraph.not_isRadiusCaptureWin_diam_sub_two`,
    `IsHarmonicEvenGraph.radiusCaptureNumber_eq`,
    `IsHarmonicEvenGraph.radiusCaptureNumber_eq_diam_sub_one`.
  * Hypercube corollary (lines 506–510): `isEvenGraph_hypercubeGraph`,
    `isHarmonicEvenGraph_hypercubeGraph`, `radius_hypercubeGraph`,
    `radiusCaptureNumber_hypercubeGraph`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Even Graphs, Antipodal Involution, and Lemma `lemma:evenD` -/

section EvenGraphs

variable {V W : Type*}

/-- A simple graph `G` on `V` is *even* if it is connected with finite diameter (`G.ediam ≠ ⊤`)
and every vertex `v : V` has a unique antipodal vertex `v' : V` at distance `G.diam`.
Requiring `G.ediam ≠ ⊤` excludes infinite-diameter graphs where `SimpleGraph.diam` is totalized to
`0`. -/
@[expose]
def IsEvenGraph (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.ediam ≠ ⊤ ∧ ∀ v : V, ∃! v' : V, G.dist v v' = G.diam

/-- Definitional expansion of `IsEvenGraph`. -/
theorem isEvenGraph_def (G : SimpleGraph V) :
    IsEvenGraph G = (G.Connected ∧ G.ediam ≠ ⊤ ∧ ∀ v : V, ∃! v' : V, G.dist v v' = G.diam) :=
  rfl

/-- Logical characterization of `IsEvenGraph`. -/
@[simp, grind =]
theorem isEvenGraph_iff {G : SimpleGraph V} :
    IsEvenGraph G ↔ G.Connected ∧ G.ediam ≠ ⊤ ∧ ∀ v : V, ∃! v' : V, G.dist v v' = G.diam :=
  Iff.rfl

/-- An even graph is connected. -/
theorem IsEvenGraph.connected {G : SimpleGraph V} (hG : IsEvenGraph G) : G.Connected :=
  hG.1

/-- An even graph has finite extended diameter (`G.ediam ≠ ⊤`). -/
theorem IsEvenGraph.ediam_ne_top {G : SimpleGraph V} (hG : IsEvenGraph G) : G.ediam ≠ ⊤ :=
  hG.2.1

/-- Every vertex in an even graph has a unique vertex at distance `G.diam`. -/
theorem IsEvenGraph.existsUnique_antipode {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) :
    ∃! v' : V, G.dist v v' = G.diam :=
  hG.2.2 v

/-- On a finite vertex type, a connected graph in which every vertex has a unique vertex at
distance `G.diam` is even. -/
theorem isEvenGraph_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (huniq : ∀ v : V, ∃! v' : V, G.dist v v' = G.diam) : IsEvenGraph G :=
  have : Nonempty V := hconn.nonempty
  ⟨hconn, SimpleGraph.connected_iff_ediam_ne_top.mp hconn, huniq⟩

/-- In an even graph, `(G.diam : ℕ∞) = G.ediam`. -/
theorem IsEvenGraph.coe_diam_eq_ediam {G : SimpleGraph V} (hG : IsEvenGraph G) :
    (G.diam : ℕ∞) = G.ediam :=
  ENat.natCast_toNat hG.ediam_ne_top

/-- An even graph with `2 ≤ G.diam` is antipodal in the sense of
`PaperLib.Combinatorics.SimpleGraph.Antipodal`. -/
theorem IsEvenGraph.isAntipodal {G : SimpleGraph V} (hG : IsEvenGraph G) (hd : 2 ≤ G.diam) :
    G.IsAntipodal :=
  SimpleGraph.isAntipodal_of_existsUnique_dist_eq_diam hG.connected hd hG.existsUnique_antipode

/-- The unique antipode `v'` of a vertex `v` in an even graph `G`, satisfying
`G.dist v (hG.antipode v) = G.diam`. -/
noncomputable def IsEvenGraph.antipode {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) : V :=
  Classical.choose (hG.existsUnique_antipode v)

/-- Distance from a vertex `v` to its antipode `hG.antipode v` equals `G.diam`. -/
@[simp]
theorem IsEvenGraph.dist_antipode {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) :
    G.dist v (hG.antipode v) = G.diam :=
  (Classical.choose_spec (hG.existsUnique_antipode v)).1

/-- Extended distance from a vertex `v` to its antipode `hG.antipode v` equals `G.ediam`. -/
@[simp]
theorem IsEvenGraph.edist_antipode {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) :
    G.edist v (hG.antipode v) = G.ediam := by
  rw [← (hG.connected v (hG.antipode v)).coe_dist_eq_edist, hG.dist_antipode,
    hG.coe_diam_eq_ediam]

/-- Uniqueness of the antipode in an even graph: any vertex `v'` at distance `G.diam` from `v`
equals `hG.antipode v`. -/
theorem IsEvenGraph.antipode_unique {G : SimpleGraph V} (hG : IsEvenGraph G) {v v' : V}
    (hv' : G.dist v v' = G.diam) : v' = hG.antipode v :=
  (Classical.choose_spec (hG.existsUnique_antipode v)).2 v' hv'

/-- `v' = hG.antipode v` iff `G.dist v v' = G.diam`. -/
theorem IsEvenGraph.eq_antipode_iff {G : SimpleGraph V} (hG : IsEvenGraph G) {v v' : V} :
    v' = hG.antipode v ↔ G.dist v v' = G.diam :=
  ⟨fun h ↦ h ▸ hG.dist_antipode v, hG.antipode_unique⟩

/-- `hG.antipode v = v'` iff `G.dist v v' = G.diam`. -/
theorem IsEvenGraph.antipode_eq_iff {G : SimpleGraph V} (hG : IsEvenGraph G) {v v' : V} :
    hG.antipode v = v' ↔ G.dist v v' = G.diam :=
  eq_comm.trans hG.eq_antipode_iff

/-- In an even graph, taking antipodes is an involution on `V`. -/
theorem IsEvenGraph.antipode_involutive {G : SimpleGraph V} (hG : IsEvenGraph G) :
    Function.Involutive hG.antipode := fun v ↦ by
  symm
  exact hG.antipode_unique (by rw [dist_comm, hG.dist_antipode])

/-- Taking antipodes twice returns the original vertex: `(v')' = v`. -/
@[simp]
theorem IsEvenGraph.antipode_antipode {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) :
    hG.antipode (hG.antipode v) = v :=
  hG.antipode_involutive v

/-- The antipode map on an even graph is injective. -/
theorem IsEvenGraph.antipode_injective {G : SimpleGraph V} (hG : IsEvenGraph G) :
    Function.Injective hG.antipode :=
  hG.antipode_involutive.injective

/-- The antipode map on an even graph is bijective. -/
theorem IsEvenGraph.antipode_bijective {G : SimpleGraph V} (hG : IsEvenGraph G) :
    Function.Bijective hG.antipode :=
  hG.antipode_involutive.bijective

/-- In a nontrivial even graph, no vertex equals its own antipode. -/
theorem IsEvenGraph.antipode_ne {G : SimpleGraph V} (hG : IsEvenGraph G) [Nontrivial V] (v : V) :
    hG.antipode v ≠ v := by
  intro heq
  have hd : G.diam = 0 := by
    simpa [heq] using (hG.dist_antipode v).symm
  exact SimpleGraph.diam_ne_zero_of_ediam_ne_top hG.ediam_ne_top hd

/-- Every vertex of an even graph has eccentricity equal to `G.ediam`. -/
theorem IsEvenGraph.eccent_eq_ediam {G : SimpleGraph V} (hG : IsEvenGraph G) (v : V) :
    G.eccent v = G.ediam := by
  refine le_antisymm G.eccent_le_ediam ?_
  calc
    G.ediam = G.edist v (hG.antipode v) := (hG.edist_antipode v).symm
    _ ≤ G.eccent v := G.edist_le_eccent

/-- Every even graph satisfies `G.radius = G.ediam` (`main.tex:492`). -/
theorem IsEvenGraph.radius_eq_ediam {G : SimpleGraph V} (hG : IsEvenGraph G) :
    G.radius = G.ediam :=
  have : Nonempty V := hG.connected.nonempty
  SimpleGraph.radius_eq_ediam_iff.mpr ⟨G.ediam, hG.eccent_eq_ediam⟩

/-- Every even graph satisfies `G.radius = (G.diam : ℕ∞)`. -/
theorem IsEvenGraph.radius_eq_diam {G : SimpleGraph V} (hG : IsEvenGraph G) :
    G.radius = (G.diam : ℕ∞) :=
  hG.radius_eq_ediam.trans hG.coe_diam_eq_ediam.symm

/-- Every even graph has finite radius (`G.radius ≠ ⊤`). -/
theorem IsEvenGraph.radius_ne_top {G : SimpleGraph V} (hG : IsEvenGraph G) : G.radius ≠ ⊤ := by
  rw [hG.radius_eq_ediam]
  exact hG.ediam_ne_top

/-- In an even graph, `G.radius.toNat = G.diam`. -/
theorem IsEvenGraph.toNat_radius_eq_diam {G : SimpleGraph V} (hG : IsEvenGraph G) :
    G.radius.toNat = G.diam := by
  rw [hG.radius_eq_ediam]
  rfl

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.ediam = G.ediam := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, φ.edist_eq]
    exact SimpleGraph.edist_le_ediam
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← φ.edist_eq]
    exact SimpleGraph.edist_le_ediam

/-- Graph isomorphisms preserve and reflect `IsEvenGraph`. -/
theorem Iso.isEvenGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsEvenGraph G ↔ IsEvenGraph H := by
  have hed : H.ediam = G.ediam := iso_ediam_eq φ
  have hd : H.diam = G.diam := congrArg ENat.toNat hed
  refine ⟨fun hG ↦ ⟨φ.connected_iff.mp hG.connected, hed ▸ hG.ediam_ne_top, fun w ↦ ?_⟩,
    fun hH ↦ ⟨φ.connected_iff.mpr hH.connected, hed ▸ hH.ediam_ne_top, fun v ↦ ?_⟩⟩
  · obtain ⟨u', hu', huniq⟩ := hG.existsUnique_antipode (φ.symm w)
    refine ⟨φ u', ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [← φ.apply_symm_apply w, φ.dist_eq, hd]
      exact hu'
    · dsimp only at hy
      rw [← φ.apply_symm_apply w, ← φ.apply_symm_apply y, φ.dist_eq, hd] at hy
      rw [← φ.apply_symm_apply y, huniq (φ.symm y) hy]
  · obtain ⟨w', hw', huniq⟩ := hH.existsUnique_antipode (φ v)
    refine ⟨φ.symm w', ?_, fun y hy ↦ ?_⟩
    · dsimp only
      rw [← φ.dist_eq, φ.apply_symm_apply, ← hd]
      exact hw'
    · dsimp only at hy
      rw [← φ.dist_eq, ← hd] at hy
      rw [← φ.symm_apply_apply y, huniq (φ y) hy]

/-- **Lemma**: if `u` and `v` are adjacent vertices of an even graph `G`
of diameter `G.diam`, and `v'` is the antipode of `v` (`G.dist v v' = G.diam`), then
`G.dist u v' = G.diam - 1`. -/
theorem IsEvenGraph.dist_of_adj_of_dist_eq_diam {G : SimpleGraph V} (hG : IsEvenGraph G)
    {u v v' : V} (hadj : G.Adj u v) (hv' : G.dist v v' = G.diam) :
    G.dist u v' = G.diam - 1 := by
  have hle : G.dist u v' ≤ G.diam := SimpleGraph.dist_le_diam hG.ediam_ne_top
  have htri : G.dist v v' ≤ G.dist v u + G.dist u v' := hG.connected.dist_triangle
  rw [hv', dist_eq_one_iff_adj.mpr hadj.symm] at htri
  have hne : G.dist u v' ≠ G.diam := by
    intro heq
    have hu_ant : u = hG.antipode v' := hG.antipode_unique (by rwa [dist_comm])
    have hv_ant : v = hG.antipode v' := hG.antipode_unique (by rwa [dist_comm])
    exact hadj.ne (hu_ant.trans hv_ant.symm)
  omega

/-- **Lemma, `antipode` form**: if `G.Adj u v` in an even graph `G`, then
`G.dist u (hG.antipode v) = G.diam - 1`. -/
theorem IsEvenGraph.dist_antipode_of_adj {G : SimpleGraph V} (hG : IsEvenGraph G) {u v : V}
    (hadj : G.Adj u v) : G.dist u (hG.antipode v) = G.diam - 1 :=
  hG.dist_of_adj_of_dist_eq_diam hadj (hG.dist_antipode v)

/-- **Lemma, extended-distance radius form**: if `G.Adj u v` in an even
graph `G`, then `G.edist u (hG.antipode v) = G.radius - 1`. -/
theorem IsEvenGraph.edist_antipode_of_adj {G : SimpleGraph V} (hG : IsEvenGraph G) {u v : V}
    (hadj : G.Adj u v) : G.edist u (hG.antipode v) = G.radius - 1 := by
  rw [← (hG.connected u (hG.antipode v)).coe_dist_eq_edist, hG.dist_antipode_of_adj hadj,
    hG.radius_eq_diam, ENat.natCast_sub, Nat.cast_one]

end EvenGraphs

/-! ### 2. Harmonic Even Graphs and Proposition `prop:harmonic-even` -/

section HarmonicEvenGraphs

variable {V W : Type*}

/-- A simple graph `G` on `V` is *harmonic even* if it is an even graph and `G.Adj u v` holds
whenever `G.Adj u' v'` for the antipodes `u'` of `u` and `v'` of `v` (`main.tex:492`). -/
@[expose]
def IsHarmonicEvenGraph (G : SimpleGraph V) : Prop :=
  IsEvenGraph G ∧
    ∀ u v u' v' : V, G.dist u u' = G.diam → G.dist v v' = G.diam → G.Adj u' v' → G.Adj u v

/-- Definitional expansion of `IsHarmonicEvenGraph`. -/
theorem isHarmonicEvenGraph_def (G : SimpleGraph V) :
    IsHarmonicEvenGraph G = (IsEvenGraph G ∧
      ∀ u v u' v' : V, G.dist u u' = G.diam → G.dist v v' = G.diam → G.Adj u' v' → G.Adj u v) :=
  rfl

/-- Logical characterization of `IsHarmonicEvenGraph`. -/
@[simp, grind =]
theorem isHarmonicEvenGraph_iff {G : SimpleGraph V} :
    IsHarmonicEvenGraph G ↔ IsEvenGraph G ∧
      ∀ u v u' v' : V, G.dist u u' = G.diam → G.dist v v' = G.diam → G.Adj u' v' → G.Adj u v :=
  Iff.rfl

/-- Every harmonic even graph is an even graph. -/
theorem IsHarmonicEvenGraph.isEvenGraph {G : SimpleGraph V} (hG : IsHarmonicEvenGraph G) :
    IsEvenGraph G :=
  hG.1

/-- Antipodal reflection of edges in a harmonic even graph: if `u', v'` are antipodes of `u, v`
and `G.Adj u' v'`, then `G.Adj u v`. -/
theorem IsHarmonicEvenGraph.adj_of_adj_dist_eq_diam {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) {u v u' v' : V} (hu : G.dist u u' = G.diam)
    (hv : G.dist v v' = G.diam) (hadj : G.Adj u' v') : G.Adj u v :=
  hG.2 u v u' v' hu hv hadj

/-- If the antipodes of `u` and `v` are adjacent in a harmonic even graph, then `u` and `v` are
adjacent. -/
theorem IsHarmonicEvenGraph.adj_of_adj_antipode {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) {u v : V}
    (hadj : G.Adj (hG.isEvenGraph.antipode u) (hG.isEvenGraph.antipode v)) : G.Adj u v :=
  hG.adj_of_adj_dist_eq_diam (hG.isEvenGraph.dist_antipode u)
    (hG.isEvenGraph.dist_antipode v) hadj

/-- If `u` and `v` are adjacent in a harmonic even graph, then their antipodes are adjacent
(using `(v')' = v`). -/
theorem IsHarmonicEvenGraph.adj_antipode_of_adj {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) {u v : V} (hadj : G.Adj u v) :
    G.Adj (hG.isEvenGraph.antipode u) (hG.isEvenGraph.antipode v) := by
  refine hG.adj_of_adj_antipode ?_
  simpa using hadj

/-- In a harmonic even graph, the antipode map preserves and reflects adjacency. -/
theorem IsHarmonicEvenGraph.adj_antipode_iff {G : SimpleGraph V} (hG : IsHarmonicEvenGraph G)
    (u v : V) :
    G.Adj (hG.isEvenGraph.antipode u) (hG.isEvenGraph.antipode v) ↔ G.Adj u v :=
  ⟨hG.adj_of_adj_antipode, hG.adj_antipode_of_adj⟩

/-- The antipode involution of a harmonic even graph as a graph automorphism `G ≃g G`. -/
@[expose]
noncomputable def IsHarmonicEvenGraph.antipodeIso {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) : G ≃g G where
  toEquiv := hG.isEvenGraph.antipode_involutive.toPerm hG.isEvenGraph.antipode
  map_rel_iff' := hG.adj_antipode_iff _ _

/-- Evaluation of `IsHarmonicEvenGraph.antipodeIso` on a vertex. -/
@[simp]
theorem IsHarmonicEvenGraph.antipodeIso_apply {G : SimpleGraph V} (hG : IsHarmonicEvenGraph G)
    (v : V) : hG.antipodeIso v = hG.isEvenGraph.antipode v := rfl

/-- Symmetry of the antipode involution: `hG.antipodeIso.symm = hG.antipodeIso`. -/
@[simp]
theorem IsHarmonicEvenGraph.antipodeIso_symm {G : SimpleGraph V} (hG : IsHarmonicEvenGraph G) :
    hG.antipodeIso.symm = hG.antipodeIso := rfl

/-- Given `hG : IsEvenGraph G`, `G` is harmonic even iff `hG.antipode` reflects adjacency. -/
theorem isHarmonicEvenGraph_iff_antipode {G : SimpleGraph V} (hG : IsEvenGraph G) :
    IsHarmonicEvenGraph G ↔ ∀ u v : V, G.Adj (hG.antipode u) (hG.antipode v) → G.Adj u v := by
  refine ⟨fun h ↦ fun u v hadj ↦ h.adj_of_adj_antipode hadj,
    fun h ↦ ⟨hG, fun u v u' v' hu hv hadj ↦ ?_⟩⟩
  rw [hG.antipode_unique hu, hG.antipode_unique hv] at hadj
  exact h u v hadj

/-- Graph isomorphisms preserve and reflect `IsHarmonicEvenGraph`. -/
theorem Iso.isHarmonicEvenGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsHarmonicEvenGraph G ↔ IsHarmonicEvenGraph H := by
  have hd : H.diam = G.diam := congrArg ENat.toNat (iso_ediam_eq φ)
  refine ⟨fun hG ↦ ⟨(Iso.isEvenGraph_iff φ).mp hG.isEvenGraph, fun x y x' y' hx hy hadj ↦ ?_⟩,
    fun hH ↦ ⟨(Iso.isEvenGraph_iff φ).mpr hH.isEvenGraph, fun u v u' v' hu hv hadj ↦ ?_⟩⟩
  · rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply x', φ.dist_eq, hd] at hx
    rw [← φ.apply_symm_apply y, ← φ.apply_symm_apply y', φ.dist_eq, hd] at hy
    rw [← φ.apply_symm_apply x', ← φ.apply_symm_apply y', φ.map_adj_iff] at hadj
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, φ.map_adj_iff]
    exact hG.adj_of_adj_dist_eq_diam hx hy hadj
  · rw [← φ.dist_eq, ← hd] at hu hv
    rw [← φ.map_adj_iff] at hadj ⊢
    exact hH.adj_of_adj_dist_eq_diam hu hv hadj

/-- **Robber evasion lemma for Proposition `\label{prop:harmonic-even}`**: if `G` is harmonic even
with `2 ≤ G.diam`, the robber maintains the antipodal invariant `r = hG.isEvenGraph.antipode c`
against capture radius `G.diam - 2` (using `lemma:evenD` on cop moves). -/
theorem IsHarmonicEvenGraph.not_isRadiusCaptureWin_diam_sub_two {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) (hd : 2 ≤ G.diam) :
    ¬ IsRadiusCaptureWin G (G.diam - 2) := by
  let a := hG.isEvenGraph.antipode
  refine not_isRadiusCaptureWin_of_invariant (fun c r ↦ r = a c)
    (fun c₁ ↦ ⟨a c₁, rfl⟩) ?_ ?_
  · intro c r hr hcap
    subst hr
    rw [hG.isEvenGraph.edist_antipode, ← hG.isEvenGraph.coe_diam_eq_ediam, Nat.cast_le] at hcap
    omega
  · intro c r c' hr hc'
    subst hr
    rcases hc' with rfl | hadj
    · refine ⟨fun hcap ↦ ?_, a c, G.isStepOrStay_refl (a c), rfl⟩
      rw [hG.isEvenGraph.edist_antipode, ← hG.isEvenGraph.coe_diam_eq_ediam, Nat.cast_le] at hcap
      omega
    · refine ⟨fun hcap ↦ ?_, a c', IsStepOrStay.of_adj (hG.adj_antipode_of_adj hadj), rfl⟩
      have hdist : G.dist c' (a c) = G.diam - 1 := hG.isEvenGraph.dist_antipode_of_adj hadj.symm
      rw [← (hG.isEvenGraph.connected c' (a c)).coe_dist_eq_edist, hdist, Nat.cast_le] at hcap
      omega

private lemma radiusCaptureNumber_le_radius_sub_one_local {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius ≠ ⊤) : radiusCaptureNumber G ≤ G.radius - 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  have hwin : IsRadiusCaptureWin G (G.radius.toNat - 1) := by
    rw [isRadiusCaptureWin_iff]
    refine ⟨v, fun r₁ ↦ ?_⟩
    have hle : (G.dist v r₁ : ℕ∞) ≤ G.radius := by
      rw [(hG v r₁).coe_dist_eq_edist, ← hv]
      exact G.edist_le_eccent
    have hdist_le : G.dist v r₁ ≤ G.radius.toNat := by
      rw [← ENat.natCast_toNat hrad, Nat.cast_le] at hle
      exact hle
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r₁
    cases p with
    | nil => exact .caught (by simp)
    | @cons _ v' _ hadj q =>
      refine .copWin (IsStepOrStay.of_adj hadj) ?_
      have hq : q.length ≤ G.radius.toNat - 1 := by
        rw [Walk.length_cons] at hp
        omega
      exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)
  have hle := radiusCaptureNumber_le_of_isRadiusCaptureWin hwin
  rwa [ENat.natCast_sub, ENat.natCast_toNat hrad, Nat.cast_one] at hle

/-- **Proposition**: if `G` is a harmonic even graph, then
`radiusCaptureNumber G = G.radius - 1`. -/
theorem IsHarmonicEvenGraph.radiusCaptureNumber_eq {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) : radiusCaptureNumber G = G.radius - 1 := by
  refine le_antisymm
    (radiusCaptureNumber_le_radius_sub_one_local hG.isEvenGraph.connected
      hG.isEvenGraph.radius_ne_top) ?_
  rw [hG.isEvenGraph.radius_eq_diam, ← Nat.cast_one, ← ENat.natCast_sub]
  refine le_radiusCaptureNumber_of_not_win fun hpos ↦ ?_
  have hd2 : 2 ≤ G.diam := by omega
  simpa [show G.diam - 1 - 1 = G.diam - 2 by omega] using
    hG.not_isRadiusCaptureWin_diam_sub_two hd2

/-- **Proposition, diameter form**: for any harmonic even graph `G`,
`radiusCaptureNumber G = ((G.diam - 1 : ℕ) : ℕ∞)`. -/
theorem IsHarmonicEvenGraph.radiusCaptureNumber_eq_diam_sub_one {G : SimpleGraph V}
    (hG : IsHarmonicEvenGraph G) : radiusCaptureNumber G = ((G.diam - 1 : ℕ) : ℕ∞) := by
  rw [hG.radiusCaptureNumber_eq, hG.isEvenGraph.radius_eq_diam, ENat.natCast_sub, Nat.cast_one]

end HarmonicEvenGraphs

/-! ### 3. Hypercubes $Q_n$ (`main.tex:506–510`) and Non-Vacuity Witnesses -/

section Hypercube

/-- Every hypercube graph `hypercubeGraph n` is an even graph, with antipode map
`SimpleGraph.cubeAntipode`. -/
theorem isEvenGraph_hypercubeGraph (n : ℕ) : IsEvenGraph (hypercubeGraph n) := by
  refine isEvenGraph_of_finite (connected_hypercubeGraph n) fun u ↦ ?_
  refine ⟨cubeAntipode u, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [diam_hypercubeGraph, dist_cubeAntipode]
  · rw [diam_hypercubeGraph, dist_hypercubeGraph_eq_self_iff_eq_cubeAntipode] at hv
    exact hv

/-- The antipode map of `isEvenGraph_hypercubeGraph n` coincides with
`SimpleGraph.cubeAntipode`. -/
@[simp]
theorem isEvenGraph_hypercubeGraph_antipode (n : ℕ) (u : Fin n → Bool) :
    (isEvenGraph_hypercubeGraph n).antipode u = cubeAntipode u := by
  symm
  exact (isEvenGraph_hypercubeGraph n).antipode_unique
    (by rw [diam_hypercubeGraph, dist_cubeAntipode])

/-- Complementing all coordinates (`SimpleGraph.cubeAntipode`) preserves and reflects adjacency in
`hypercubeGraph n`. -/
theorem hypercubeGraph_adj_cubeAntipode_iff (n : ℕ) (u v : Fin n → Bool) :
    (hypercubeGraph n).Adj (cubeAntipode u) (cubeAntipode v) ↔ (hypercubeGraph n).Adj u v := by
  have hnot : ∀ a b : Bool, ((!a) = !b) ↔ a = b := fun a b ↦ by cases a <;> cases b <;> decide
  simp only [hypercubeGraph_adj, cubeAntipode_apply, ne_eq, hnot]

/-- Every hypercube graph `hypercubeGraph n` is harmonic even (`main.tex:506`). -/
theorem isHarmonicEvenGraph_hypercubeGraph (n : ℕ) : IsHarmonicEvenGraph (hypercubeGraph n) := by
  rw [isHarmonicEvenGraph_iff_antipode (isEvenGraph_hypercubeGraph n)]
  intro u v
  simp only [isEvenGraph_hypercubeGraph_antipode]
  exact (hypercubeGraph_adj_cubeAntipode_iff n u v).mp

/-- The radius of the $n$-dimensional hypercube `hypercubeGraph n` equals `n`. -/
theorem radius_hypercubeGraph (n : ℕ) : (hypercubeGraph n).radius = n := by
  rw [(isEvenGraph_hypercubeGraph n).radius_eq_diam, diam_hypercubeGraph]

/-- **Hypercube corollary (`main.tex:508–510`)**: for every `n : ℕ`, the radius capture number of
the hypercube `hypercubeGraph n` equals `n - 1` (covering all positive integers `n ≥ 1`, as well
as `n = 0` where `Q_0 ≃ K_1` has `0 - 1 = 0`). -/
theorem radiusCaptureNumber_hypercubeGraph (n : ℕ) :
    radiusCaptureNumber (hypercubeGraph n) = ((n - 1 : ℕ) : ℕ∞) := by
  rw [(isHarmonicEvenGraph_hypercubeGraph n).radiusCaptureNumber_eq_diam_sub_one,
    diam_hypercubeGraph]

/-- `ENat`-subtraction form of the hypercube corollary:
`radiusCaptureNumber (hypercubeGraph n) = (n : ℕ∞) - 1`. -/
theorem radiusCaptureNumber_hypercubeGraph_eq_sub (n : ℕ) :
    radiusCaptureNumber (hypercubeGraph n) = (n : ℕ∞) - 1 := by
  rw [radiusCaptureNumber_hypercubeGraph n, ENat.natCast_sub, Nat.cast_one]

/-- Non-vacuity witness: the $3$-cube `hypercubeGraph 3` is a non-complete (`diam = 3`) harmonic
even graph with `radiusCaptureNumber (hypercubeGraph 3) = 2`. -/
theorem isHarmonicEvenGraph_hypercubeGraph_three :
    IsHarmonicEvenGraph (hypercubeGraph 3) ∧
      (hypercubeGraph 3).diam = 3 ∧
      radiusCaptureNumber (hypercubeGraph 3) = 2 :=
  ⟨isHarmonicEvenGraph_hypercubeGraph 3, diam_hypercubeGraph 3,
    by simpa using radiusCaptureNumber_hypercubeGraph 3⟩

/-- Non-triviality witness: the complete graph `⊤ : SimpleGraph (Fin 3)` is connected but not even
(vertex `0` has two vertices `1` and `2` at distance `1 = diam`). -/
theorem not_isEvenGraph_top_fin_three : ¬ IsEvenGraph (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨_, _, huniq⟩
  obtain ⟨v', _, hv'⟩ := huniq 0
  have h1 : (⊤ : SimpleGraph (Fin 3)).dist 0 1 = (⊤ : SimpleGraph (Fin 3)).diam := by
    rw [diam_top, dist_top_of_ne (by decide)]
  have h2 : (⊤ : SimpleGraph (Fin 3)).dist 0 2 = (⊤ : SimpleGraph (Fin 3)).diam := by
    rw [diam_top, dist_top_of_ne (by decide)]
  have heq : (1 : Fin 3) = 2 := (hv' 1 h1).trans (hv' 2 h2).symm
  revert heq; decide

end Hypercube

end Papers.arxiv_2502_10136
