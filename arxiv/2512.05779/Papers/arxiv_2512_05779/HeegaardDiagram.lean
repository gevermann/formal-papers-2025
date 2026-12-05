module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v1), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05779.Triangulation
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram

/-!
# From 3-Manifold Triangulations to Heegaard Diagrams: Size, Treewidth, and Curve Intersections

This module formalizes Section 3 (`algo.tex`), Theorem 1 (`\label{thm:heegaard-diag-tw}`,
`intro.tex` lines 10–37), and Remark 4
(`\label{rem:min-heegaard}`, `algo.tex` lines 146–149) of Kristóf Huszár and Clément Maria,
*On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v1`):

1. **General Heegaard diagrams and their underlying crossing graphs (`HeegaardDiagram`)**:
   a Heegaard diagram $\mathcal{D} = (\mathscr{S}, \bm{\alpha}, \bm{\beta})$ represented by its
   splitting surface genus $g(\mathscr{S})$, its finite crossing set `Crossing` ($V(\mathcal{D})$),
   its $\alpha$- and $\beta$-curve index sets `AlphaCurve` and `BetaCurve`, the curve assignment
   maps `alphaOf : Crossing → AlphaCurve` and `betaOf : Crossing → BetaCurve`, and its underlying
   crossing graph `graph : SimpleGraph Crossing` whose edges follow $\alpha$- or $\beta$-arcs,
   together with a canonical bridge `HeegaardDiagram.ofRegionSystem` from
   `TauCeti.HeegaardRegionSystem` (providing concrete lens space diagrams of $S^3$ and
   $\mathbb{RP}^3$ as in Figure 3).
2. **Induced Heegaard diagram $\mathcal{D}(\mathcal{T})$ of a triangulation (`Triangulation3D`)**:
   - `Crossing`: the orbit quotient of `Tet × TetFlag` by `T.flagGluing` (the $6n$ crossings
     $\{\{e, t\}\}$ in the second barycentric subdivision $\mathcal{T}''$, Figure 6
     `\label{fig:locating}`).
   - `crossingAlpha : T.Crossing → Edge` and `crossingBeta : T.Crossing → T.Triangle`: the
     $\alpha$-curve $\alpha_e$ ($e \in \mathcal{T}(1)$) and $\beta$-curve $\beta_t$
     ($t \in \mathcal{T}(2)$) passing through each crossing.
   - `heegaardGraph : SimpleGraph T.Crossing`: the underlying graph of $\mathcal{D}(\mathcal{T})$
     formed by the $\beta$-arcs on each triangle $t \in \mathcal{T}(2)$ and the $\alpha$-arcs
     joining edge-partner flags `(σ, p)` and `(σ, p.edgeFlip)` inside each tetrahedron
     $\sigma \in \mathcal{T}(3)$ (Figure 4b).
   - `inducedHeegaardDiagram`: the bundled Heegaard diagram $\mathcal{D}(\mathcal{T})$.
3. **Exact crossing counts per curve and Theorem 1**:
   - `card_alphaCrossings_eq_valence`: every $\alpha$-curve $\alpha_e$ contains exactly
     $\mathrm{val}(e)$ crossings, so it intersects at most $\mathrm{val}(e) \le \Delta(\mathcal{T})$
     $\beta$-curves.
   - `card_betaCrossings_eq_three`: every $\beta$-curve $\beta_t$ contains exactly $3$ crossings, so
     it intersects at most $3$ $\alpha$-curves.
   - `numVertices_inducedHeegaardDiagram`:
     $|V(\mathcal{D}(\mathcal{T}))| = 6n$.
   - `isTreeDecompositionOfWidthLe_heegaardGraph` and `treewidth_inducedHeegaardDiagram_le`:
     $\mathrm{tw}(\mathcal{D}(\mathcal{T})) \le 12\,\mathrm{tw}(\Gamma(\mathcal{T})) + 11$.
   - `heegaard_diagram_vertices_and_treewidth`: combined statement
     of Theorem 1.
4. **Barycentric subdivision, canonical handle decomposition, and minimal Heegaard diagrams**:
   - `secondBarycentricTetCount_eq` (`algo.tex` line 82): $|\mathcal{T}''| = 24^2 |\mathcal{T}| =
     576 |\mathcal{T}|$.
   - `minimalAlphaCount_eq_splittingGenus` and `minimalBetaCount_eq_splittingGenus`
     (`\label{rem:min-heegaard}`, `algo.tex` lines 146–149): deleting a spanning tree $T_1$ of
     $\mathcal{T}^{(1)}$ ($v - 1$ edges) and a spanning tree $T_2$ of $\Gamma(\mathcal{T})$
     ($n - 1$ edges) leaves $|\bm{\alpha}_{\min}| = |\bm{\beta}_{\min}| = g(\mathscr{S}) = n + 1$
     curves.

## Main declarations

* `Papers.arxiv_2512_05779.HeegaardDiagram`,
  `Papers.arxiv_2512_05779.HeegaardDiagram.ofRegionSystem`,
  `Papers.arxiv_2512_05779.s3GenusOneDiagram`,
  `Papers.arxiv_2512_05779.rp3GenusOneDiagram`:
  Heegaard diagrams, crossing graphs, curve intersection counts, and concrete lens-space examples.
* `Papers.arxiv_2512_05779.Triangulation3D.Crossing`,
  `Papers.arxiv_2512_05779.Triangulation3D.heegaardGraph`,
  `Papers.arxiv_2512_05779.Triangulation3D.inducedHeegaardDiagram`:
  the Heegaard diagram $\mathcal{D}(\mathcal{T})$ induced by a 3-manifold triangulation.
* `Papers.arxiv_2512_05779.Triangulation3D.numVertices_inducedHeegaardDiagram`,
  `Papers.arxiv_2512_05779.Triangulation3D.treewidth_inducedHeegaardDiagram_le`,
  `Papers.arxiv_2512_05779.Triangulation3D.heegaard_diagram_vertices_and_treewidth`:
  Theorem 1 (`\label{thm:heegaard-diag-tw}`, equations `\label{eq:diagram-vertices}` and
  `\label{eq:diagram-width}`).
* `Papers.arxiv_2512_05779.Triangulation3D.card_alphaCrossings_eq_valence`,
  `Papers.arxiv_2512_05779.Triangulation3D.card_betaCrossings_eq_three`,
  `Papers.arxiv_2512_05779.Triangulation3D.card_alphaIntersections_le_maxValence`,
  `Papers.arxiv_2512_05779.Triangulation3D.card_betaIntersections_le_three`:
  exact crossing counts and curve-intersection bounds for $\alpha$- and $\beta$-curves.

## Source correspondence

* `intro.tex`, lines 10–37:
  `Triangulation3D.numVertices_inducedHeegaardDiagram`,
  `Triangulation3D.treewidth_inducedHeegaardDiagram_le`,
  `Triangulation3D.heegaard_diagram_vertices_and_treewidth`.
* `prelims.tex`, lines 58–80:
  `HeegaardDiagram`, `HeegaardDiagram.ofRegionSystem`, `s3GenusOneDiagram`, `rp3GenusOneDiagram`.
* `algo.tex`, lines 5–149:
  `Triangulation3D.inducedHeegaardDiagram`,
  `Triangulation3D.isTreeDecompositionOfWidthLe_heegaardGraph`,
  `Triangulation3D.secondBarycentricTetCount_eq`,
  `Triangulation3D.minimalAlphaCount_eq_splittingGenus`,
  `Triangulation3D.minimalBetaCount_eq_splittingGenus`.

## Formalization notes

None in Section 3 or Theorem 1.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. General Heegaard Diagrams and Their Underlying Crossing Graphs -/

/-- A Heegaard diagram $\mathcal{D} = (\mathscr{S}, \bm{\alpha}, \bm{\beta})$ (`prelims.tex`, §2.2,
lines 62–73; `intro.tex`, Footnote 4), recording:
* the genus `surfaceGenus` ($g(\mathscr{S})$) of the closed orientable splitting surface
  $\mathscr{S}$,
* the finite set `Crossing` ($V(\mathcal{D})$) of crossings between $\alpha$- and $\beta$-curves,
* the finite index sets `AlphaCurve` ($\bm{\alpha}$) and `BetaCurve` ($\bm{\beta}$),
* the incidence maps `alphaOf : Crossing → AlphaCurve` and `betaOf : Crossing → BetaCurve`
  identifying the unique $\alpha$-curve and $\beta$-curve through each crossing, and
* the underlying graph `graph : SimpleGraph Crossing` whose edges connect crossings along common
  $\alpha$- or $\beta$-curves. -/
@[ext]
structure HeegaardDiagram (Crossing AlphaCurve BetaCurve : Type*)
    [Fintype Crossing] [DecidableEq Crossing]
    [Fintype AlphaCurve] [DecidableEq AlphaCurve]
    [Fintype BetaCurve] [DecidableEq BetaCurve] where
  /-- Genus $g(\mathscr{S})$ of the closed orientable splitting surface $\mathscr{S}$. -/
  surfaceGenus : ℕ
  /-- The $\alpha$-curve passing through a given crossing $c \in V(\mathcal{D})$. -/
  alphaOf : Crossing → AlphaCurve
  /-- The $\beta$-curve passing through a given crossing $c \in V(\mathcal{D})$. -/
  betaOf : Crossing → BetaCurve
  /-- The simple graph underlying the 4-regular crossing multigraph of $\mathcal{D}$. -/
  graph : SimpleGraph Crossing
  /-- Every edge of `graph` runs along either an $\alpha$-curve or a $\beta$-curve. -/
  adj_same_curve : ∀ ⦃u v : Crossing⦄, graph.Adj u v →
    alphaOf u = alphaOf v ∨ betaOf u = betaOf v

namespace HeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : HeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- The number of vertices (crossings) $|V(\mathcal{D})|$ of a Heegaard diagram $\mathcal{D}$
(`intro.tex`, Footnote 4). -/
@[nolint unusedArguments]
def numVertices (_ : HeegaardDiagram Crossing AlphaCurve BetaCurve) : ℕ :=
  Fintype.card Crossing

/-- Definitional expansion of `HeegaardDiagram.numVertices`. -/
lemma numVertices_def : D.numVertices = Fintype.card Crossing := rfl

/-- The finite set of crossings lying on a given $\alpha$-curve $a \in \bm{\alpha}$. -/
def alphaCrossings (a : AlphaCurve) : Finset Crossing :=
  Finset.univ.filter (fun c ↦ D.alphaOf c = a)

/-- Definitional expansion of `HeegaardDiagram.alphaCrossings`. -/
lemma alphaCrossings_def (a : AlphaCurve) :
    D.alphaCrossings a = Finset.univ.filter (fun c ↦ D.alphaOf c = a) := rfl

/-- Membership characterization for `HeegaardDiagram.alphaCrossings`. -/
@[simp, grind =]
lemma mem_alphaCrossings_iff {a : AlphaCurve} {c : Crossing} :
    c ∈ D.alphaCrossings a ↔ D.alphaOf c = a := by
  simp [alphaCrossings]

/-- The finite set of crossings lying on a given $\beta$-curve $b \in \bm{\beta}$. -/
def betaCrossings (b : BetaCurve) : Finset Crossing :=
  Finset.univ.filter (fun c ↦ D.betaOf c = b)

/-- Definitional expansion of `HeegaardDiagram.betaCrossings`. -/
lemma betaCrossings_def (b : BetaCurve) :
    D.betaCrossings b = Finset.univ.filter (fun c ↦ D.betaOf c = b) := rfl

/-- Membership characterization for `HeegaardDiagram.betaCrossings`. -/
@[simp, grind =]
lemma mem_betaCrossings_iff {b : BetaCurve} {c : Crossing} :
    c ∈ D.betaCrossings b ↔ D.betaOf c = b := by
  simp [betaCrossings]

/-- The number $|\bm{\alpha}|$ of $\alpha$-curves of $\mathcal{D}$. -/
def numAlphaCurves : ℕ :=
  ((Finset.univ : Finset AlphaCurve).image (fun a ↦ (a, D.alphaCrossings a))).card

/-- Definitional expansion of `HeegaardDiagram.numAlphaCurves`. -/
lemma numAlphaCurves_def : D.numAlphaCurves = Fintype.card AlphaCurve := by
  unfold numAlphaCurves
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]

/-- The number $|\bm{\beta}|$ of $\beta$-curves of $\mathcal{D}$. -/
def numBetaCurves : ℕ :=
  ((Finset.univ : Finset BetaCurve).image (fun b ↦ (b, D.betaCrossings b))).card

/-- Definitional expansion of `HeegaardDiagram.numBetaCurves`. -/
lemma numBetaCurves_def : D.numBetaCurves = Fintype.card BetaCurve := by
  unfold numBetaCurves
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]

/-- The *treewidth* $\mathrm{tw}(\mathcal{D})$ of a Heegaard diagram $\mathcal{D}$ is by definition
the treewidth of its underlying crossing graph (`intro.tex`, Footnote 4). -/
noncomputable def treewidth : ℕ := D.graph.treewidth

/-- Definitional expansion of `HeegaardDiagram.treewidth`. -/
lemma treewidth_def : D.treewidth = D.graph.treewidth := rfl

/-- The set of $\beta$-curves that intersect a given $\alpha$-curve $a \in \bm{\alpha}$. -/
def alphaIntersections (a : AlphaCurve) : Finset BetaCurve :=
  (D.alphaCrossings a).image D.betaOf

/-- Definitional expansion of `HeegaardDiagram.alphaIntersections`. -/
lemma alphaIntersections_def (a : AlphaCurve) :
    D.alphaIntersections a = (D.alphaCrossings a).image D.betaOf := rfl

/-- The number of $\beta$-curves intersecting an $\alpha$-curve $a$ is at most the number of
crossings on $a$. -/
theorem card_alphaIntersections_le_card_alphaCrossings (a : AlphaCurve) :
    (D.alphaIntersections a).card ≤ (D.alphaCrossings a).card :=
  Finset.card_image_le

/-- The set of $\alpha$-curves that intersect a given $\beta$-curve $b \in \bm{\beta}$. -/
def betaIntersections (b : BetaCurve) : Finset AlphaCurve :=
  (D.betaCrossings b).image D.alphaOf

/-- Definitional expansion of `HeegaardDiagram.betaIntersections`. -/
lemma betaIntersections_def (b : BetaCurve) :
    D.betaIntersections b = (D.betaCrossings b).image D.alphaOf := rfl

/-- The number of $\alpha$-curves intersecting a $\beta$-curve $b$ is at most the number of
crossings on $b$. -/
theorem card_betaIntersections_le_card_betaCrossings (b : BetaCurve) :
    (D.betaIntersections b).card ≤ (D.betaCrossings b).card :=
  Finset.card_image_le

/-- A Heegaard diagram $\mathcal{D} = (\mathscr{S}, \bm{\alpha}, \bm{\beta})$ is *minimal* if
$|\bm{\alpha}| = |\bm{\beta}| = g(\mathscr{S})$ (`algo.tex`, Remark 4). -/
def IsMinimal : Prop :=
  D.numAlphaCurves = D.surfaceGenus ∧ D.numBetaCurves = D.surfaceGenus

/-- Definitional expansion of `HeegaardDiagram.IsMinimal`. -/
lemma isMinimal_def :
    D.IsMinimal = (D.numAlphaCurves = D.surfaceGenus ∧ D.numBetaCurves = D.surfaceGenus) := rfl

/-- Characterization of `HeegaardDiagram.IsMinimal`. -/
@[simp, grind =]
lemma isMinimal_iff :
    D.IsMinimal ↔ D.numAlphaCurves = D.surfaceGenus ∧ D.numBetaCurves = D.surfaceGenus := Iff.rfl

/-- Every `TauCeti.HeegaardRegionSystem` induces a canonical `HeegaardDiagram` whose crossing graph
connects each point `p` to `alphaNext p` and `betaNext p`. -/
def ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*} [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    HeegaardDiagram Point (Fin n) (Fin n) where
  surfaceGenus := n
  alphaOf := H.alpha
  betaOf := H.beta
  graph := {
    Adj u v := u ≠ v ∧
      (v = H.alphaNext u ∨ u = H.alphaNext v ∨ v = H.betaNext u ∨ u = H.betaNext v)
    symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
      rcases h with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
  }
  adj_same_curve := by
    rintro u v ⟨-, rfl | rfl | rfl | rfl⟩
    · exact Or.inl (H.alpha_alphaNext u).symm
    · exact Or.inl (H.alpha_alphaNext v)
    · exact Or.inr (H.beta_betaNext u).symm
    · exact Or.inr (H.beta_betaNext v)

end HeegaardDiagram

/-- The standard 1-crossing genus-1 Heegaard diagram of the 3-sphere $S^3 = L(1, 1)$ shown in
Figure 3 (left, `prelims.tex` line 78), constructed from
`TauCeti.HeegaardRegionSystem.lensSpace 1 1 0`. -/
def s3GenusOneDiagram : HeegaardDiagram (ZMod 1) (Fin 1) (Fin 1) :=
  HeegaardDiagram.ofRegionSystem (TauCeti.HeegaardRegionSystem.lensSpace 1 1 (0 : ZMod 1))

/-- The 1-crossing genus-1 Heegaard diagram of $S^3$ has $1$ vertex, $1$ $\alpha$-curve, $1$
$\beta$-curve, is minimal, and has treewidth $0$. -/
theorem s3GenusOneDiagram_props :
    s3GenusOneDiagram.numVertices = 1 ∧
      s3GenusOneDiagram.IsMinimal ∧
      s3GenusOneDiagram.treewidth = 0 := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ?_⟩
  have hbot : s3GenusOneDiagram.graph = (⊥ : SimpleGraph (ZMod 1)) := by
    ext u v
    exact ⟨fun h ↦ False.elim (s3GenusOneDiagram.graph.ne_of_adj h (Subsingleton.elim u v)),
      False.elim⟩
  rw [HeegaardDiagram.treewidth_def, hbot, SimpleGraph.treewidth_bot]

/-- The standard 2-crossing genus-1 Heegaard diagram of real projective 3-space
$\mathbb{RP}^3 = L(2, 1)$ shown in Figure 3 (right, `prelims.tex`
line 78), constructed from `TauCeti.HeegaardRegionSystem.lensSpace 2 1 0`. -/
def rp3GenusOneDiagram : HeegaardDiagram (ZMod 2) (Fin 1) (Fin 1) :=
  HeegaardDiagram.ofRegionSystem (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2))

/-- The 2-crossing genus-1 Heegaard diagram of $\mathbb{RP}^3$ has $2$ vertices, is minimal, and
has treewidth $1$. -/
theorem rp3GenusOneDiagram_props :
    rp3GenusOneDiagram.numVertices = 2 ∧
      rp3GenusOneDiagram.IsMinimal ∧
      rp3GenusOneDiagram.treewidth = 1 := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ?_⟩
  have htop : rp3GenusOneDiagram.graph = (⊤ : SimpleGraph (ZMod 2)) := by
    ext u v
    change (u ≠ v ∧
      (v = (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)).alphaNext u ∨
        u = (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)).alphaNext v ∨
        v = (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)).betaNext u ∨
        u = (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)).betaNext v)) ↔ u ≠ v
    rw [TauCeti.HeegaardRegionSystem.lensSpace_alphaNext_apply,
      TauCeti.HeegaardRegionSystem.lensSpace_alphaNext_apply]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl ?_⟩⟩
    revert u v hne
    decide
  rw [HeegaardDiagram.treewidth_def, htop, SimpleGraph.treewidth_top, Nat.card_zmod]

/-! ### 2. The Heegaard Diagram $\mathcal{D}(\mathcal{T})$ Induced by a 3-Manifold Triangulation -/

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- The type $V(\mathcal{D}(\mathcal{T}))$ of crossings (vertices) of the Heegaard diagram
$\mathcal{D}(\mathcal{T})$ induced by a triangulation $\mathcal{T}$ (`algo.tex`, lines 61–65),
defined as the orbit quotient of the $12n$ tetrahedron flags `Tet × TetFlag` by the fixed-point-free
gluing involution `T.flagGluing`. -/
abbrev Crossing : Type _ := OrbitQuot T.flagGluing T.flagGluing_involutive

/-- The quotient map sending a tetrahedron flag `(σ, p) : Tet × TetFlag` to its crossing in
$V(\mathcal{D}(\mathcal{T}))$. -/
def crossingQuot (x : Tet × TetFlag) : T.Crossing :=
  toOrbitQuot T.flagGluing T.flagGluing_involutive x

/-- Definitional expansion of `Triangulation3D.crossingQuot`. -/
lemma crossingQuot_def (x : Tet × TetFlag) :
    T.crossingQuot x = toOrbitQuot T.flagGluing T.flagGluing_involutive x := rfl

/-- Two tetrahedron flags determine the same crossing in $V(\mathcal{D}(\mathcal{T}))$ iff they are
equal or paired by `T.flagGluing`. -/
@[simp, grind =]
theorem crossingQuot_eq_iff {x y : Tet × TetFlag} :
    T.crossingQuot x = T.crossingQuot y ↔ x = y ∨ y = T.flagGluing x :=
  toOrbitQuot_eq_iff

/-- A tetrahedron flag and its partner under `T.flagGluing` determine the same crossing. -/
@[simp]
theorem crossingQuot_flagGluing (x : Tet × TetFlag) :
    T.crossingQuot (T.flagGluing x) = T.crossingQuot x :=
  toOrbitQuot_apply_self T.flagGluing T.flagGluing_involutive x

/-- The $\alpha$-curve index $e \in \mathcal{T}(1)$ containing a crossing
$c \in V(\mathcal{D}(\mathcal{T}))$ (`algo.tex`, line 61). -/
def crossingAlpha (c : T.Crossing) : T.Edge :=
  Quotient.lift (fun x : Tet × TetFlag ↦ T.edgeQuot (x.1, x.2.toModelEdge))
    (by
      rintro x y (rfl | rfl)
      · rfl
      · exact (T.edgeQuot_flagGluing x.1 x.2).symm) c

/-- Evaluation of `Triangulation3D.crossingAlpha` on a flag representative `(σ, p)`. -/
@[simp]
theorem crossingAlpha_crossingQuot (σ : Tet) (p : TetFlag) :
    T.crossingAlpha (T.crossingQuot (σ, p)) = T.edgeQuot (σ, p.toModelEdge) := rfl

/-- The $\beta$-curve index $t \in \mathcal{T}(2)$ containing a crossing
$c \in V(\mathcal{D}(\mathcal{T}))$ (`algo.tex`, line 61). -/
def crossingBeta (c : T.Crossing) : T.Triangle :=
  Quotient.lift (fun x : Tet × TetFlag ↦ T.triangleQuot (x.1, x.2.face))
    (by
      rintro x y (rfl | rfl)
      · rfl
      · rw [T.flagGluing_face, T.triangleQuot_faceGluing]) c

/-- Evaluation of `Triangulation3D.crossingBeta` on a flag representative `(σ, p)`. -/
@[simp]
theorem crossingBeta_crossingQuot (σ : Tet) (p : TetFlag) :
    T.crossingBeta (T.crossingQuot (σ, p)) = T.triangleQuot (σ, p.face) := rfl

/-- Two crossings of $\mathcal{D}(\mathcal{T})$ are connected by a local arc inside a tetrahedron
$\sigma \in \mathcal{T}(3)$ (`algo.tex`, Figure 4b) if they come
from flags `(σ, p)` and `(σ, q)` that either lie on the same triangular face of $\sigma$
(`p.face = q.face`, a $\beta$-arc) or are edge-partners sharing a model edge of $\sigma$
(`q = p.edgeFlip`, an $\alpha$-arc). -/
def HasLocalArcIn (σ : Tet) (c₁ c₂ : T.Crossing) : Prop :=
  ∃ p q : TetFlag,
    T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, q) = c₂ ∧
      (p.face = q.face ∨ q = p.edgeFlip)

/-- Definitional expansion of `Triangulation3D.HasLocalArcIn`. -/
lemma hasLocalArcIn_def (σ : Tet) (c₁ c₂ : T.Crossing) :
    T.HasLocalArcIn σ c₁ c₂ =
      (∃ p q : TetFlag,
        T.crossingQuot (σ, p) = c₁ ∧ T.crossingQuot (σ, q) = c₂ ∧
          (p.face = q.face ∨ q = p.edgeFlip)) := rfl

/-- Symmetry of `Triangulation3D.HasLocalArcIn`. -/
theorem HasLocalArcIn.symm {σ : Tet} {c₁ c₂ : T.Crossing} (h : T.HasLocalArcIn σ c₁ c₂) :
    T.HasLocalArcIn σ c₂ c₁ := by
  rcases h with ⟨p, q, hp, hq, hface | hflip⟩
  · exact ⟨q, p, hq, hp, Or.inl hface.symm⟩
  · exact ⟨q, p, hq, hp, Or.inr (by rw [hflip, TetFlag.edgeFlip_edgeFlip])⟩

/-- If `T.HasLocalArcIn σ c₁ c₂`, then `c₁` and `c₂` lie on a common $\alpha$-curve or a common
$\beta$-curve. -/
theorem HasLocalArcIn.same_curve {σ : Tet} {c₁ c₂ : T.Crossing} (h : T.HasLocalArcIn σ c₁ c₂) :
    T.crossingAlpha c₁ = T.crossingAlpha c₂ ∨ T.crossingBeta c₁ = T.crossingBeta c₂ := by
  rcases h with ⟨p, q, rfl, rfl, hface | rfl⟩
  · exact Or.inr (by simp [hface])
  · exact Or.inl (by simp)

/-- The underlying simple crossing graph of the induced Heegaard diagram $\mathcal{D}(\mathcal{T})$
(`algo.tex`, lines 61–75): two distinct crossings $c_1, c_2 \in V(\mathcal{D}(\mathcal{T}))$ are
adjacent if and only if some tetrahedron $\sigma \in \mathcal{T}(3)$ contains a local $\alpha$- or
$\beta$-arc joining $c_1$ and $c_2$. -/
def heegaardGraph : SimpleGraph T.Crossing where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ σ : Tet, T.HasLocalArcIn σ c₁ c₂
  symm := ⟨fun _ _ ⟨hne, σ, harc⟩ ↦ ⟨hne.symm, σ, harc.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Characterization of adjacency in `Triangulation3D.heegaardGraph`. -/
@[simp, grind =]
theorem heegaardGraph_adj_iff {c₁ c₂ : T.Crossing} :
    T.heegaardGraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ σ : Tet, T.HasLocalArcIn σ c₁ c₂ := Iff.rfl

/-- Genus $g(\mathscr{S}) = n + 1$ of the canonical Heegaard splitting surface $\mathscr{S}$ of a
connected closed 3-manifold triangulation with $n$ tetrahedra (`algo.tex`, lines 61 and 147: the
handlebody $\mathscr{H}_1$ formed by the $n$ $0$-handles and $2n$ $1$-handles has Euler
characteristic $n - 2n = -n$, hence boundary genus $2n - n + 1 = n + 1$). -/
def splittingGenus : ℕ := T.numTetrahedra + 1

/-- Definitional expansion of `Triangulation3D.splittingGenus`. -/
lemma splittingGenus_def : T.splittingGenus = T.numTetrahedra + 1 := rfl

/-- The Heegaard diagram $\mathcal{D}(\mathcal{T}) = (\mathscr{S}, \bm{\alpha}, \bm{\beta})$
induced by a 3-manifold triangulation $\mathcal{T}$ (`algo.tex`, line 61). -/
def inducedHeegaardDiagram : HeegaardDiagram T.Crossing T.Edge T.Triangle where
  surfaceGenus := T.splittingGenus
  alphaOf := T.crossingAlpha
  betaOf := T.crossingBeta
  graph := T.heegaardGraph
  adj_same_curve := fun _ _ ⟨_, _, harc⟩ ↦ harc.same_curve

/-! ### 3. Curve Crossing Counts and Theorem 1 -/

/-- **Equation (1a) of Theorem 1 (`\label{eq:diagram-vertices}`, `intro.tex` line 18; proved in
`algo.tex` line 65)**: for any triangulation $\mathcal{T}$ of a closed, orientable 3-manifold with
$n$ tetrahedra, the induced Heegaard diagram $\mathcal{D} = \mathcal{D}(\mathcal{T})$ has
$|V(\mathcal{D})| = 6n$ vertices. -/
@[simp]
theorem numVertices_inducedHeegaardDiagram :
    T.inducedHeegaardDiagram.numVertices = 6 * T.numTetrahedra := by
  have h := two_mul_card_orbitQuot_eq_card T.flagGluing T.flagGluing_involutive T.flagGluing_ne
  rw [Fintype.card_prod, TetFlag.card] at h
  rw [HeegaardDiagram.numVertices_def, T.numTetrahedra_def]
  unfold Crossing
  omega

/-- Every model edge `m : ModelEdge` of an abstract tetrahedron is represented by exactly $2$ flags
in `TetFlag`. -/
theorem card_filter_toModelEdge_eq_two (m : ModelEdge) :
    (Finset.univ.filter (fun p : TetFlag ↦ p.toModelEdge = m)).card = 2 := by
  revert m
  decide

/-- Every model face `f : Fin 4` of an abstract tetrahedron contains exactly $3$ flags in
`TetFlag`. -/
theorem card_filter_face_eq_three (f : Fin 4) :
    (Finset.univ.filter (fun p : TetFlag ↦ p.face = f)).card = 3 := by
  revert f
  decide

/-- For every edge $e \in \mathcal{T}(1)$, the $\alpha$-curve $\alpha_e$ in
$\mathcal{D}(\mathcal{T})$ contains exactly $\mathrm{val}(e)$ crossings. -/
@[simp]
theorem card_alphaCrossings_eq_valence (e : T.Edge) :
    (T.inducedHeegaardDiagram.alphaCrossings e).card = T.valence e := by
  let flagSet : Finset (Tet × TetFlag) :=
    Finset.univ.filter (fun x : Tet × TetFlag ↦ T.edgeQuot (x.1, x.2.toModelEdge) = e)
  have hcount1 : flagSet.card = 2 * (T.inducedHeegaardDiagram.alphaCrossings e).card := by
    have hfib : ∀ c ∈ T.inducedHeegaardDiagram.alphaCrossings e,
        (flagSet.filter (fun x ↦ T.crossingQuot x = c)).card = 2 := by
      intro c hc
      rw [HeegaardDiagram.mem_alphaCrossings_iff] at hc
      refine Quotient.inductionOn c (fun x hx ↦ ?_) hc
      have hset : flagSet.filter (fun y ↦ T.crossingQuot y = T.crossingQuot x) =
          {x, T.flagGluing x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossingQuot_eq_iff,
          Finset.mem_insert, Finset.mem_singleton, flagSet]
        constructor
        · rintro ⟨_, rfl | h⟩
          · exact Or.inl rfl
          · exact Or.inr (by rw [h, T.flagGluing_involutive])
        · rintro (rfl | rfl)
          · exact ⟨hx, Or.inl rfl⟩
          · refine ⟨?_, Or.inr (T.flagGluing_involutive x).symm⟩
            rw [T.edgeQuot_flagGluing]
            exact hx
      change (flagSet.filter (fun y ↦ T.crossingQuot y = T.crossingQuot x)).card = 2
      rw [hset, Finset.card_pair (T.flagGluing_ne x).symm]
    have hmaps : ∀ x ∈ flagSet, T.crossingQuot x ∈ T.inducedHeegaardDiagram.alphaCrossings e := by
      intro x hx
      rw [HeegaardDiagram.mem_alphaCrossings_iff]
      exact (Finset.mem_filter.mp hx).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun c hc ↦ hfib c hc), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount2 : flagSet.card = 2 * T.valence e := by
    let toModel : Tet × TetFlag → Tet × ModelEdge := fun x ↦ (x.1, x.2.toModelEdge)
    have hmaps : ∀ x ∈ flagSet, toModel x ∈ T.edgeFiber e := by
      intro x hx
      rw [mem_edgeFiber_iff]
      exact (Finset.mem_filter.mp hx).2
    have hfib : ∀ m ∈ T.edgeFiber e, (flagSet.filter (fun x ↦ toModel x = m)).card = 2 := by
      rintro ⟨σ, m⟩ hm
      rw [mem_edgeFiber_iff] at hm
      have hbij : (flagSet.filter (fun x ↦ toModel x = (σ, m))).card =
          (Finset.univ.filter (fun p : TetFlag ↦ p.toModelEdge = m)).card := by
        refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hEq⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, congrArg Prod.snd hEq⟩
        · intro x₁ hx₁ x₂ hx₂ hEq
          rcases Finset.mem_filter.mp hx₁ with ⟨_, h₁⟩
          rcases Finset.mem_filter.mp hx₂ with ⟨_, h₂⟩
          exact Prod.ext ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm) hEq
        · intro p hp
          have hp' : p.toModelEdge = m := (Finset.mem_filter.mp hp).2
          refine ⟨(σ, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
            rfl⟩
          · simp [hp', hm]
          · simp [toModel, hp']
      rw [hbij, card_filter_toModelEdge_eq_two]
    rw [valence_def, Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun m hm ↦ hfib m hm), Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every $\alpha$-curve $\alpha_e$ in $\mathcal{D}(\mathcal{T})$ intersects at most
$\mathrm{val}(e) \le \Delta(\mathcal{T})$ $\beta$-curves. -/
theorem card_alphaIntersections_le_maxValence (e : T.Edge) :
    (T.inducedHeegaardDiagram.alphaIntersections e).card ≤ T.maxValence :=
  (T.inducedHeegaardDiagram.card_alphaIntersections_le_card_alphaCrossings e).trans
    ((T.card_alphaCrossings_eq_valence e).le.trans (T.valence_le_maxValence e))

/-- For every triangle $t \in \mathcal{T}(2)$, the $\beta$-curve $\beta_t$ in
$\mathcal{D}(\mathcal{T})$ contains exactly $3$ crossings (`algo.tex`, line 65: "each triangle of
$\mathcal{T}$ contains exactly three vertices of the Heegaard diagram"). -/
@[simp]
theorem card_betaCrossings_eq_three (t : T.Triangle) :
    (T.inducedHeegaardDiagram.betaCrossings t).card = 3 := by
  let flagSet : Finset (Tet × TetFlag) :=
    Finset.univ.filter (fun x : Tet × TetFlag ↦ T.triangleQuot (x.1, x.2.face) = t)
  have hcount1 : flagSet.card = 2 * (T.inducedHeegaardDiagram.betaCrossings t).card := by
    have hfib : ∀ c ∈ T.inducedHeegaardDiagram.betaCrossings t,
        (flagSet.filter (fun x ↦ T.crossingQuot x = c)).card = 2 := by
      intro c hc
      rw [HeegaardDiagram.mem_betaCrossings_iff] at hc
      refine Quotient.inductionOn c (fun x hx ↦ ?_) hc
      have hset : flagSet.filter (fun y ↦ T.crossingQuot y = T.crossingQuot x) =
          {x, T.flagGluing x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossingQuot_eq_iff,
          Finset.mem_insert, Finset.mem_singleton, flagSet]
        constructor
        · rintro ⟨_, rfl | h⟩
          · exact Or.inl rfl
          · exact Or.inr (by rw [h, T.flagGluing_involutive])
        · rintro (rfl | rfl)
          · exact ⟨hx, Or.inl rfl⟩
          · refine ⟨?_, Or.inr (T.flagGluing_involutive x).symm⟩
            rw [T.flagGluing_face, T.triangleQuot_faceGluing]
            exact hx
      change (flagSet.filter (fun y ↦ T.crossingQuot y = T.crossingQuot x)).card = 2
      rw [hset, Finset.card_pair (T.flagGluing_ne x).symm]
    have hmaps : ∀ x ∈ flagSet, T.crossingQuot x ∈ T.inducedHeegaardDiagram.betaCrossings t := by
      intro x hx
      rw [HeegaardDiagram.mem_betaCrossings_iff]
      exact (Finset.mem_filter.mp hx).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun c hc ↦ hfib c hc), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcount2 : flagSet.card = 6 := by
    have horbit :
        (Finset.univ.filter (fun p : Tet × Fin 4 ↦ T.triangleQuot p = t)).card = 2 := by
      refine Quotient.inductionOn t fun p ↦ ?_
      have hset : Finset.univ.filter
          (fun q : Tet × Fin 4 ↦ T.triangleQuot q = T.triangleQuot p) =
          {p, T.faceGluing p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, triangleQuot_def,
          toOrbitQuot_eq_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (by rw [h, T.faceGluing_involutive])
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (T.faceGluing_involutive p).symm
      change (Finset.univ.filter
        (fun q : Tet × Fin 4 ↦ T.triangleQuot q = T.triangleQuot p)).card = 2
      rw [hset, Finset.card_pair (T.faceGluing_ne p).symm]
    let faceOrbit : Finset (Tet × Fin 4) :=
      Finset.univ.filter (fun p : Tet × Fin 4 ↦ T.triangleQuot p = t)
    let toFace : Tet × TetFlag → Tet × Fin 4 := fun x ↦ (x.1, x.2.face)
    have hmaps : ∀ x ∈ flagSet, toFace x ∈ faceOrbit := by
      intro x hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hfib : ∀ p ∈ faceOrbit, (flagSet.filter (fun x ↦ toFace x = p)).card = 3 := by
      rintro ⟨σ, f⟩ hp
      have hp' : T.triangleQuot (σ, f) = t := (Finset.mem_filter.mp hp).2
      have hbij : (flagSet.filter (fun x ↦ toFace x = (σ, f))).card =
          (Finset.univ.filter (fun q : TetFlag ↦ q.face = f)).card := by
        refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hEq⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, congrArg Prod.snd hEq⟩
        · intro x₁ hx₁ x₂ hx₂ hEq
          rcases Finset.mem_filter.mp hx₁ with ⟨_, h₁⟩
          rcases Finset.mem_filter.mp hx₂ with ⟨_, h₂⟩
          exact Prod.ext ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm) hEq
        · intro q hq
          have hq' : q.face = f := (Finset.mem_filter.mp hq).2
          refine ⟨(σ, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
            rfl⟩
          · simp [hq', hp']
          · simp [toFace, hq']
      rw [hbij, card_filter_face_eq_three]
    rw [Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun p hp ↦ hfib p hp), Finset.sum_const, horbit, smul_eq_mul]
  omega

/-- Every $\beta$-curve $\beta_t$ in $\mathcal{D}(\mathcal{T})$ intersects at most $3$
$\alpha$-curves. -/
theorem card_betaIntersections_le_three (t : T.Triangle) :
    (T.inducedHeegaardDiagram.betaIntersections t).card ≤ 3 :=
  (T.inducedHeegaardDiagram.card_betaIntersections_le_card_betaCrossings t).trans
    (T.card_betaCrossings_eq_three t).le

/-- A crossing $c \in V(\mathcal{D}(\mathcal{T}))$ is incident to a tetrahedron
$\sigma \in \mathcal{T}(3)$ if $c$ is represented by some flag `(σ, p)` of $\sigma$. -/
def IsIncidentToTet (σ : Tet) (c : T.Crossing) : Prop :=
  ∃ p : TetFlag, T.crossingQuot (σ, p) = c

/-- Definitional expansion of `Triangulation3D.IsIncidentToTet`. -/
lemma isIncidentToTet_def (σ : Tet) (c : T.Crossing) :
    T.IsIncidentToTet σ c = (∃ p : TetFlag, T.crossingQuot (σ, p) = c) := rfl

/-- Characterization of `Triangulation3D.IsIncidentToTet`. -/
@[simp, grind =]
lemma isIncidentToTet_iff {σ : Tet} {c : T.Crossing} :
    T.IsIncidentToTet σ c ↔ ∃ p : TetFlag, T.crossingQuot (σ, p) = c := Iff.rfl

/-- The set of (at most $12$) crossings of $\mathcal{D}(\mathcal{T})$ incident to a tetrahedron
$\sigma \in \mathcal{T}(3)$ (`algo.tex`, line 68 and Figure 4b). -/
def tetCrossings (σ : Tet) : Finset T.Crossing :=
  Finset.univ.image (fun p : TetFlag ↦ T.crossingQuot (σ, p))

/-- Definitional expansion of `Triangulation3D.tetCrossings`. -/
lemma tetCrossings_def (σ : Tet) :
    T.tetCrossings σ = Finset.univ.image (fun p : TetFlag ↦ T.crossingQuot (σ, p)) := rfl

/-- Membership characterization for `Triangulation3D.tetCrossings`. -/
@[simp, grind =]
lemma mem_tetCrossings_iff {σ : Tet} {c : T.Crossing} :
    c ∈ T.tetCrossings σ ↔ T.IsIncidentToTet σ c := by
  simp [tetCrossings, IsIncidentToTet]

/-- Every tetrahedron $\sigma \in \mathcal{T}(3)$ is incident to at most $12$ crossings of
$\mathcal{D}(\mathcal{T})$ (`algo.tex`, line 68). -/
theorem card_tetCrossings_le_twelve (σ : Tet) :
    (T.tetCrossings σ).card ≤ 12 :=
  Finset.card_image_le.trans (by rw [Finset.card_univ, TetFlag.card])

/-- Two incident tetrahedra of a crossing $c \in V(\mathcal{D}(\mathcal{T}))$ are either equal or
adjacent in $\Gamma(\mathcal{T})$ (`algo.tex`, lines 76–77). -/
theorem eq_or_dualGraph_adj_of_isIncidentToTet {c : T.Crossing} {σ₁ σ₂ : Tet}
    (h₁ : T.IsIncidentToTet σ₁ c) (h₂ : T.IsIncidentToTet σ₂ c) :
    σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  have hq : T.crossingQuot (σ₁, p₁) = T.crossingQuot (σ₂, p₂) := hp₁.trans hp₂.symm
  rw [crossingQuot_eq_iff] at hq
  rcases hq with hsame | hglued
  · exact Or.inl (congrArg Prod.fst hsame)
  · have hface := T.flagGluing_face σ₁ p₁
    rw [← hglued] at hface
    rcases T.eq_or_dualGraph_adj_of_faceGluing hface.symm with hsame | hadj
    · exact Or.inl hsame
    · exact Or.inr hadj

/-- The set of tetrahedra $\sigma \in \mathcal{T}(3)$ incident to a crossing
$c \in V(\mathcal{D}(\mathcal{T}))$ induces a preconnected subgraph of
$\Gamma(\mathcal{T})$ (`algo.tex`, lines 76–77). -/
theorem preconnected_induce_tet_of_crossing (c : T.Crossing) :
    (T.dualGraph.induce {σ : Tet | T.IsIncidentToTet σ c}).Preconnected := by
  rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
  rcases T.eq_or_dualGraph_adj_of_isIncidentToTet h₁ h₂ with rfl | hadj
  · exact Reachable.refl _
  · exact Adj.reachable hadj

/-- Given any bag family `B : I → Set Tet` on `Tet`, the expanded bag family
`T.expandHeegaardBags B : I → Set T.Crossing` replaces each $\sigma \in B_i$ by the (at most $12$)
crossings incident to $\sigma$ (`algo.tex`, lines 66–69). -/
def expandHeegaardBags {I : Type*} (B : I → Set Tet) (i : I) : Set T.Crossing :=
  {c : T.Crossing | ∃ σ ∈ B i, T.IsIncidentToTet σ c}

/-- Definitional expansion of `Triangulation3D.expandHeegaardBags`. -/
lemma expandHeegaardBags_def {I : Type*} (B : I → Set Tet) (i : I) :
    T.expandHeegaardBags B i = {c : T.Crossing | ∃ σ ∈ B i, T.IsIncidentToTet σ c} := rfl

/-- Membership characterization for `Triangulation3D.expandHeegaardBags`. -/
@[simp, grind =]
lemma mem_expandHeegaardBags_iff {I : Type*} {B : I → Set Tet} {i : I} {c : T.Crossing} :
    c ∈ T.expandHeegaardBags B i ↔ ∃ σ ∈ B i, T.IsIncidentToTet σ c := Iff.rfl

/-- **Tree-decomposition conversion (`algo.tex`, lines 65–78)**: if `(Tree, B)` is a tree
decomposition of $\Gamma(\mathcal{T})$ of width at most $k$, then
`(Tree, T.expandHeegaardBags B)` is a tree decomposition of $\mathcal{D}(\mathcal{T})$ of width at
most $12k + 11$. -/
theorem isTreeDecompositionOfWidthLe_heegaardGraph {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set Tet} {k : ℕ}
    (h : T.dualGraph.IsTreeDecompositionOfWidthLe Tree B k) :
    T.heegaardGraph.IsTreeDecompositionOfWidthLe Tree (T.expandHeegaardBags B) (12 * k + 11) := by
  rcases h with ⟨hTD, hbags⟩
  refine ⟨⟨hTD.isTree, ?_, ?_, ?_⟩, ?_⟩
  · -- Vertex coverage (`algo.tex`, line 74)
    ext c
    simp only [Set.mem_iUnion, mem_expandHeegaardBags_iff, Set.mem_univ, iff_true]
    refine Quotient.inductionOn c fun ⟨σ, p⟩ ↦ ?_
    obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex σ
    exact ⟨i, σ, hi, p, rfl⟩
  · -- Edge coverage (`algo.tex`, line 75)
    rintro c₁ c₂ ⟨-, σ, p, q, rfl, rfl, -⟩
    obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex σ
    exact ⟨i, ⟨σ, hi, p, rfl⟩, ⟨σ, hi, q, rfl⟩⟩
  · -- Subtree property (`algo.tex`, lines 76–77)
    intro c
    have hfiber : {i : I | c ∈ T.expandHeegaardBags B i} =
        SimpleGraph.bagFiber B {σ : Tet | T.IsIncidentToTet σ c} := by
      ext i
      simp [SimpleGraph.mem_bagFiber_iff, Set.Nonempty, Set.mem_inter_iff]
    rw [hfiber]
    exact hTD.preconnected_bagFiber (T.preconnected_induce_tet_of_crossing c)
  · -- Bag size bound $|B'_i| \le 12 |B_i| \le (12k + 11) + 1$ (`algo.tex`, line 71)
    intro i
    refine ⟨Set.toFinite _, ?_⟩
    classical
    let s : Finset Tet := (hbags i).1.toFinset
    have hsub : T.expandHeegaardBags B i ⊆ ↑(s.biUnion T.tetCrossings) := by
      intro c hc
      rcases T.mem_expandHeegaardBags_iff.mp hc with ⟨σ, hσB, hσc⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨σ, (hbags i).1.mem_toFinset.mpr hσB, T.mem_tetCrossings_iff.mpr hσc⟩
    have hcard_s : s.card ≤ k + 1 := by
      have hncard := (hbags i).2
      rwa [← Set.ncard_coe_finset, (hbags i).1.coe_toFinset]
    have hle1 : (T.expandHeegaardBags B i).ncard ≤ (s.biUnion T.tetCrossings).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    have hle2 : (s.biUnion T.tetCrossings).card ≤ 12 * s.card := by
      calc
        (s.biUnion T.tetCrossings).card
          ≤ ∑ σ ∈ s, (T.tetCrossings σ).card := Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ s, 12 := Finset.sum_le_sum (fun σ _ ↦ T.card_tetCrossings_le_twelve σ)
        _ = 12 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- **Equation (1b) of Theorem 1 (`\label{eq:diagram-width}`, `intro.tex` line 29; proved in
`algo.tex` lines 65–78)**: for any triangulation $\mathcal{T}$ of a closed, orientable 3-manifold,
the treewidth of the induced Heegaard diagram $\mathcal{D}(\mathcal{T})$ and the treewidth of the
dual graph $\Gamma(\mathcal{T})$ satisfy
$$\mathrm{tw}(\mathcal{D}(\mathcal{T})) \le 12\,\mathrm{tw}(\Gamma(\mathcal{T})) + 11.$$ -/
theorem treewidth_inducedHeegaardDiagram_le :
    T.inducedHeegaardDiagram.treewidth ≤ 12 * T.dualGraph.treewidth + 11 := by
  rw [HeegaardDiagram.treewidth_def, inducedHeegaardDiagram, SimpleGraph.treewidth_le_iff]
  obtain ⟨m, Tree, B, hTD⟩ := T.dualGraph.hasTreewidthLe_treewidth
  exact ⟨m, Tree, T.expandHeegaardBags B, T.isTreeDecompositionOfWidthLe_heegaardGraph hTD⟩

/-- **Theorem 1 (`\label{thm:heegaard-diag-tw}`, `intro.tex` lines 10–37)**: let $\mathcal{T}$ be a
triangulation of a closed, orientable 3-manifold $\mathscr{M}$ with $n$ tetrahedra and dual graph
$\Gamma(\mathcal{T})$, and let $\mathcal{D} := \mathcal{D}(\mathcal{T})$ be the Heegaard diagram
induced by $\mathcal{T}$. Then
$$|V(\mathcal{D})| = 6n \quad \text{and} \quad
  \mathrm{tw}(\mathcal{D}) \le 12\,\mathrm{tw}(\Gamma(\mathcal{T})) + 11.$$ -/
theorem heegaard_diagram_vertices_and_treewidth :
    T.inducedHeegaardDiagram.numVertices = 6 * T.numTetrahedra ∧
      T.inducedHeegaardDiagram.treewidth ≤ 12 * T.dualGraph.treewidth + 11 :=
  ⟨T.numVertices_inducedHeegaardDiagram, T.treewidth_inducedHeegaardDiagram_le⟩

/-! ### 4. Second Barycentric Subdivision and Minimal Heegaard Diagrams (`rem:min-heegaard`) -/

/-- **Second barycentric subdivision count (`algo.tex`, line 82)**: each tetrahedron in
$\mathcal{T}$ subdivides into $24$ tetrahedra in $\mathcal{T}'$ and $24^2 = 576$ tetrahedra in the
second barycentric subdivision $\mathcal{T}''$, so $|\mathcal{T}''| = 24^2 |\mathcal{T}| =
576 |\mathcal{T}|$. -/
def secondBarycentricTetCount : ℕ := 24 ^ 2 * T.numTetrahedra

/-- Definitional expansion of `Triangulation3D.secondBarycentricTetCount`. -/
lemma secondBarycentricTetCount_def :
    T.secondBarycentricTetCount = 24 ^ 2 * T.numTetrahedra := rfl

/-- $|\mathcal{T}''| = 576 |\mathcal{T}|$ (`algo.tex`, line 82). -/
@[simp]
theorem secondBarycentricTetCount_eq :
    T.secondBarycentricTetCount = 576 * T.numTetrahedra := by
  unfold secondBarycentricTetCount
  ring

/-- **Remark 4 (`\label{rem:min-heegaard}`, `algo.tex` lines 146–149) — $\alpha$-curve count after
removing a spanning tree of $\mathcal{T}^{(1)}$**: in a connected closed 3-manifold triangulation
with $v \ge 1$ vertices and $n$ tetrahedra, removing the $v - 1$ edges of a spanning tree $T_1$ of
the 1-skeleton $\mathcal{T}^{(1)}$ from the $e = v + n$ $\alpha$-curves leaves exactly
$|\bm{\alpha}_{\min}| = n + 1 = g(\mathscr{S})$ $\alpha$-curves. -/
theorem minimalAlphaCount_eq_splittingGenus (hv : 1 ≤ T.numVertices) :
    T.numEdges - (T.numVertices - 1) = T.splittingGenus := by
  have he := T.numEdges_eq_numVertices_add_numTetrahedra
  unfold splittingGenus
  omega

/-- **Remark 4 (`\label{rem:min-heegaard}`, `algo.tex` lines 146–149) — $\beta$-curve count after
removing a spanning tree of $\Gamma(\mathcal{T})$**: in a connected closed 3-manifold triangulation
with $n \ge 1$ tetrahedra, removing the $n - 1$ edges of a spanning tree $T_2$ of the dual graph
$\Gamma(\mathcal{T})$ from the $f = 2n$ $\beta$-curves leaves exactly
$|\bm{\beta}_{\min}| = n + 1 = g(\mathscr{S})$ $\beta$-curves. -/
theorem minimalBetaCount_eq_splittingGenus (hn : 1 ≤ T.numTetrahedra) :
    T.numTriangles - (T.numTetrahedra - 1) = T.splittingGenus := by
  have hf := T.numTriangles_eq_two_mul_numTetrahedra
  unfold splittingGenus
  omega

end Triangulation3D

/-! ### 5. Intended-Domain Sanity Checks on Concrete Triangulations -/

section ConcreteChecks

/-- On `oneTetTriangulation` ($n = 1$, $\mathrm{tw} = 0$), the induced Heegaard diagram has
$|V(\mathcal{D})| = 6$ crossings and treewidth at most $11$. -/
theorem oneTetTriangulation_heegaard_bounds :
    oneTetTriangulation.inducedHeegaardDiagram.numVertices = 6 ∧
      oneTetTriangulation.inducedHeegaardDiagram.treewidth ≤ 11 := by
  have h := oneTetTriangulation.heegaard_diagram_vertices_and_treewidth
  have htw : oneTetTriangulation.dualGraph.treewidth = 0 := oneTetTriangulation_treewidth
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [htw] at h2
  omega

/-- On `twoTetTriangulation` ($n = 2$, $\mathrm{tw} = 1$, Figure 1), the induced Heegaard diagram
has $|V(\mathcal{D})| = 12$ crossings and treewidth at most $23$. -/
theorem twoTetTriangulation_heegaard_bounds :
    twoTetTriangulation.inducedHeegaardDiagram.numVertices = 12 ∧
      twoTetTriangulation.inducedHeegaardDiagram.treewidth ≤ 23 := by
  have h := twoTetTriangulation.heegaard_diagram_vertices_and_treewidth
  have htw : twoTetTriangulation.dualGraph.treewidth = 1 := twoTetTriangulation_treewidth
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [htw] at h2
  omega

end ConcreteChecks

end Papers.arxiv_2512_05779
