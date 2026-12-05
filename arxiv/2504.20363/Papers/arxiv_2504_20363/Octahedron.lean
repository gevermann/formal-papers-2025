module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.SimplicialRealization
public import Papers.arxiv_2504_20363.Polygons

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# The Combinatorial Octahedron, Orientation, Pointed Faces, and Vertex Links

This module formalizes the octahedral simplicial complex `O = [O_0, O_1, O_2]` of Section 3.5
(Figure 5) on the six Rubik's-cube face colors `{w, y, b, r, g, o}`, establishes its dimension
bound, face counts (`6` vertices, `12` edges, `8` triangles), coherent orientation without
boundary, canonical pointed faces, and the identification of every vertex link with the 4-gon
`C(4)` in the exact clockwise ordering of Section 4.3, using standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 3.5 (Figure 5): `OctaVertex`, `OctaVertex.opp`, `octahedronComplex`,
  `octahedronComplex_hasDimLe_two`, `OctaFace`, `OctaFace.toSimplexFace`,
  `octaFaceEquivSimplexFaces`, `card_octahedron_faces`.
- Sections 3.4, 4.3, 6.2: `octahedronOrientation`, `octahedronPointedFaces`,
  `octahedronWithoutBoundary`, `octaLinkVertex`, `octaLinkVertex_injective`,
  `mem_vertexLink_octahedronComplex_iff`.
-/

namespace Papers.arxiv_2504_20363

public section

/-! ### Vertices and Combinatorial Octahedron -/

/-- The six vertices of the octahedron `O`: white, yellow, blue, red, green, orange. -/
inductive OctaVertex : Type
  /-- White (north pole). -/
  | w
  /-- Yellow (south pole). -/
  | y
  /-- Blue (equator). -/
  | b
  /-- Red (equator). -/
  | r
  /-- Green (equator). -/
  | g
  /-- Orange (equator). -/
  | o
  deriving DecidableEq

/-- Explicit `Fintype` instance on `OctaVertex`. -/
instance instFintypeOctaVertex : Fintype OctaVertex where
  elems := {.w, .y, .b, .r, .g, .o}
  complete v := by cases v <;> decide

/-- Antipodal involution on `OctaVertex`, pairing `(w, y)`, `(b, g)`, and `(r, o)`. -/
def OctaVertex.opp : OctaVertex → OctaVertex
  | .w => .y
  | .y => .w
  | .b => .g
  | .g => .b
  | .r => .o
  | .o => .r

/-- Evaluation of `OctaVertex.opp` on `.w`. -/
@[simp] theorem OctaVertex.opp_w : OctaVertex.w.opp = .y := by rfl
/-- Evaluation of `OctaVertex.opp` on `.y`. -/
@[simp] theorem OctaVertex.opp_y : OctaVertex.y.opp = .w := by rfl
/-- Evaluation of `OctaVertex.opp` on `.b`. -/
@[simp] theorem OctaVertex.opp_b : OctaVertex.b.opp = .g := by rfl
/-- Evaluation of `OctaVertex.opp` on `.g`. -/
@[simp] theorem OctaVertex.opp_g : OctaVertex.g.opp = .b := by rfl
/-- Evaluation of `OctaVertex.opp` on `.r`. -/
@[simp] theorem OctaVertex.opp_r : OctaVertex.r.opp = .o := by rfl
/-- Evaluation of `OctaVertex.opp` on `.o`. -/
@[simp] theorem OctaVertex.opp_o : OctaVertex.o.opp = .r := by rfl

/-- `OctaVertex.opp` is an involution. -/
@[simp] theorem OctaVertex.opp_opp (v : OctaVertex) : v.opp.opp = v := by
  cases v <;> rfl

/-- Every vertex is distinct from its antipode. -/
theorem OctaVertex.opp_ne (v : OctaVertex) : v.opp ≠ v := by
  cases v <;> decide

/-- Cardinality of `OctaVertex` is `6`. -/
@[simp] theorem card_octaVertex : Fintype.card OctaVertex = 6 := by decide

/-- The octahedral abstract simplicial complex `O = [O_0, O_1, O_2]`: a nonempty subset of
`OctaVertex` is a face iff it contains no antipodal pair `{w, y}`, `{b, g}`, or `{r, o}`. -/
def octahedronComplex : AbstractSimplicialComplex OctaVertex where
  faces := {σ : Finset OctaVertex | σ.Nonempty ∧ ∀ v ∈ σ, v.opp ∉ σ}
  isRelLowerSet_faces := fun σ hσ ↦
    ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, fun v hv hvo ↦ hσ.2 v (hτσ hv) (hτσ hvo)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, fun u hu hup ↦ ?_⟩
    rw [Finset.mem_singleton] at hu hup
    exact OctaVertex.opp_ne v (hu ▸ hup)

/-- Membership characterization for `octahedronComplex`. -/
@[simp] theorem mem_octahedronComplex {σ : Finset OctaVertex} :
    σ ∈ octahedronComplex ↔ σ.Nonempty ∧ ∀ v ∈ σ, v.opp ∉ σ := by rfl

/-- Decidability of face membership in `octahedronComplex`. -/
instance instDecidableMemOctahedronComplex (σ : Finset OctaVertex) :
    Decidable (σ ∈ octahedronComplex) :=
  decidable_of_iff (σ.Nonempty ∧ ∀ v ∈ σ, v.opp ∉ σ) mem_octahedronComplex.symm

/-- Every singleton vertex is a 0-face of `octahedronComplex`. -/
theorem singleton_mem_octahedronComplex (v : OctaVertex) :
    ({v} : Finset OctaVertex) ∈ octahedronComplex :=
  octahedronComplex.singleton_mem v

/-- Two distinct vertices form a 1-face of `octahedronComplex` iff they are not antipodal. -/
theorem pair_mem_octahedronComplex_iff {u v : OctaVertex} :
    ({u, v} : Finset OctaVertex) ∈ octahedronComplex ↔ v ≠ u.opp := by
  cases u <;> cases v <;> decide

/-- Construct a directed edge of `octahedronComplex` from two non-equal, non-antipodal vertices. -/
def octaDirEdge (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    DirEdge octahedronComplex :=
  ⟨u, v, hne, ⟨{u, v}, pair_mem_octahedronComplex_iff.mpr hnopp, fun _ ↦ by simp⟩⟩

/-- Source of `octaDirEdge`. -/
@[simp] theorem octaDirEdge_src (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    (octaDirEdge u v hne hnopp).src = u := by rfl

/-- Target of `octaDirEdge`. -/
@[simp] theorem octaDirEdge_dst (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    (octaDirEdge u v hne hnopp).dst = v := by rfl

/-- Reversal of `octaDirEdge`. -/
@[simp] theorem octaDirEdge_symm (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    (octaDirEdge u v hne hnopp).symm =
      octaDirEdge v u hne.symm (fun h ↦ hnopp (by rw [h, OctaVertex.opp_opp])) := by
  ext <;> simp

/-- Every face of `octahedronComplex` has cardinality at most `3`, i.e., `HasDimLe O 2`. -/
theorem octahedronComplex_hasDimLe_two : HasDimLe octahedronComplex 2 := by
  rw [hasDimLe_def]
  intro σ hσ
  have h1 : (σ ∩ ({.w, .y} : Finset OctaVertex)).card ≤ 1 := by
    by_contra h
    have hgt : 2 ≤ (σ ∩ ({.w, .y} : Finset OctaVertex)).card := by omega
    have hsub : ({.w, .y} : Finset OctaVertex) ⊆ σ ∩ {.w, .y} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hgt) |>.symm.subset
    have hw : OctaVertex.w ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    have hy : OctaVertex.y ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    exact hσ.2 .w hw hy
  have h2 : (σ ∩ ({.b, .g} : Finset OctaVertex)).card ≤ 1 := by
    by_contra h
    have hgt : 2 ≤ (σ ∩ ({.b, .g} : Finset OctaVertex)).card := by omega
    have hsub : ({.b, .g} : Finset OctaVertex) ⊆ σ ∩ {.b, .g} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hgt) |>.symm.subset
    have hb : OctaVertex.b ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    have hg : OctaVertex.g ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    exact hσ.2 .b hb hg
  have h3 : (σ ∩ ({.r, .o} : Finset OctaVertex)).card ≤ 1 := by
    by_contra h
    have hgt : 2 ≤ (σ ∩ ({.r, .o} : Finset OctaVertex)).card := by omega
    have hsub : ({.r, .o} : Finset OctaVertex) ⊆ σ ∩ {.r, .o} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hgt) |>.symm.subset
    have hr : OctaVertex.r ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    have ho : OctaVertex.o ∈ σ := (Finset.mem_inter.mp (hsub (by decide))).1
    exact hσ.2 .r hr ho
  have hunion : σ = (σ ∩ {.w, .y}) ∪ (σ ∩ {.b, .g}) ∪ (σ ∩ {.r, .o}) := by
    ext v; cases v <;> simp
  calc
    σ.card = ((σ ∩ {.w, .y}) ∪ (σ ∩ {.b, .g}) ∪ (σ ∩ {.r, .o})).card := by rw [← hunion]
    _ ≤ ((σ ∩ {.w, .y}) ∪ (σ ∩ {.b, .g})).card + (σ ∩ {.r, .o}).card := Finset.card_union_le _ _
    _ ≤ (σ ∩ {.w, .y}).card + (σ ∩ {.b, .g}).card + (σ ∩ {.r, .o}).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 := by omega

/-! ### The Eight Triangular Faces, Orientation, Without-Boundary, and Pointed Faces -/

/-- Enumeration of the eight oriented 2-faces of the octahedron `O`: four northern faces
(`wbr`, `wrg`, `wgo`, `wob`) and four southern faces (`yrb`, `ygr`, `yog`, `ybo`). -/
inductive OctaFace : Type
  /-- Northern face `(w, b, r)`. -/
  | wbr
  /-- Northern face `(w, r, g)`. -/
  | wrg
  /-- Northern face `(w, g, o)`. -/
  | wgo
  /-- Northern face `(w, o, b)`. -/
  | wob
  /-- Southern face `(y, r, b)`. -/
  | yrb
  /-- Southern face `(y, g, r)`. -/
  | ygr
  /-- Southern face `(y, o, g)`. -/
  | yog
  /-- Southern face `(y, b, o)`. -/
  | ybo
  deriving DecidableEq

/-- Explicit `Fintype` instance on `OctaFace`. -/
instance instFintypeOctaFace : Fintype OctaFace where
  elems := {.wbr, .wrg, .wgo, .wob, .yrb, .ygr, .yog, .ybo}
  complete f := by cases f <;> decide

/-- The three vertices `(v₁, v₂, v₃)` of an `OctaFace` in positive orientation order, starting at
the pole `w` (northern hemisphere) or `y` (southern hemisphere). -/
@[expose] def OctaFace.verts : OctaFace → OctaVertex × OctaVertex × OctaVertex
  | .wbr => (.w, .b, .r)
  | .wrg => (.w, .r, .g)
  | .wgo => (.w, .g, .o)
  | .wob => (.w, .o, .b)
  | .yrb => (.y, .r, .b)
  | .ygr => (.y, .g, .r)
  | .yog => (.y, .o, .g)
  | .ybo => (.y, .b, .o)

/-- The underlying vertex set `{v₁, v₂, v₃}` of an `OctaFace`. -/
def OctaFace.toFinset (f : OctaFace) : Finset OctaVertex :=
  let (v₁, v₂, v₃) := f.verts
  {v₁, v₂, v₃}

/-- Every `OctaFace` defines a 2-face of `octahedronComplex`. -/
def OctaFace.toSimplexFace (f : OctaFace) : SimplexFaces octahedronComplex 2 :=
  ⟨f.toFinset, by cases f <;> decide, by cases f <;> decide⟩

/-- The underlying `Finset` of `f.toSimplexFace` is `f.toFinset`. -/
@[simp] theorem OctaFace.toSimplexFace_val (f : OctaFace) :
    f.toSimplexFace.1 = f.toFinset := by rfl

/-- The ordered `FaceTriple` associated to an `OctaFace`. -/
def OctaFace.triple (f : OctaFace) : FaceTriple f.toSimplexFace.1 :=
  ⟨f.verts.1, f.verts.2.1, f.verts.2.2,
    by cases f <;> decide, by cases f <;> decide, by cases f <;> decide,
    fun x ↦ by cases f <;> simp [OctaFace.toSimplexFace, OctaFace.toFinset, OctaFace.verts]⟩

/-- First vertex of `f.triple`. -/
@[simp] theorem OctaFace.triple_v₁ (f : OctaFace) : f.triple.v₁ = f.verts.1 := by rfl
/-- Second vertex of `f.triple`. -/
@[simp] theorem OctaFace.triple_v₂ (f : OctaFace) : f.triple.v₂ = f.verts.2.1 := by rfl
/-- Third vertex of `f.triple`. -/
@[simp] theorem OctaFace.triple_v₃ (f : OctaFace) : f.triple.v₃ = f.verts.2.2 := by rfl

/-- Every 2-face of `octahedronComplex` comes from a unique `OctaFace`. -/
theorem existsUnique_octaFace_of_simplexFace (F : SimplexFaces octahedronComplex 2) :
    ∃! f : OctaFace, f.toSimplexFace = F := by
  have hmem : ∀ s : Finset OctaVertex, s ∈ octahedronComplex → s.card = 3 →
      ∃ f : OctaFace, f.toFinset = s ∧ ∀ g : OctaFace, g.toFinset = s → g = f := by decide
  obtain ⟨f, hf, huniq⟩ := hmem F.1 F.2.1 F.2.2
  exact ⟨f, Subtype.ext hf, fun g hg ↦ huniq g (congrArg Subtype.val hg)⟩

/-- Canonical bijection between `OctaFace` and `SimplexFaces octahedronComplex 2`. -/
noncomputable def octaFaceEquivSimplexFaces : OctaFace ≃ SimplexFaces octahedronComplex 2 :=
  Equiv.ofBijective OctaFace.toSimplexFace
    ⟨fun f₁ f₂ h ↦ by
      have h1 : f₁.toFinset = f₂.toFinset := congrArg Subtype.val h
      cases f₁ <;> cases f₂ <;> first | rfl | (exfalso; revert h1; decide),
     fun F ↦ let ⟨f, hf, _⟩ := existsUnique_octaFace_of_simplexFace F; ⟨f, hf⟩⟩

/-- Forward evaluation of `octaFaceEquivSimplexFaces`. -/
@[simp] theorem octaFaceEquivSimplexFaces_apply (f : OctaFace) :
    octaFaceEquivSimplexFaces f = f.toSimplexFace := by rfl

/-- Left inverse of `octaFaceEquivSimplexFaces`. -/
@[simp] theorem octaFaceEquivSimplexFaces_symm_toSimplexFace (f : OctaFace) :
    octaFaceEquivSimplexFaces.symm f.toSimplexFace = f :=
  octaFaceEquivSimplexFaces.symm_apply_apply f

/-- The combinatorial octahedron has `6` vertices, `12` edges, and `8` triangles. -/
theorem card_octahedron_faces :
    Fintype.card (SimplexFaces octahedronComplex 0) = 6 ∧
    Fintype.card (SimplexFaces octahedronComplex 1) = 12 ∧
    Fintype.card (SimplexFaces octahedronComplex 2) = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (Finset.univ.filter (fun σ : Finset OctaVertex ↦
        σ ∈ octahedronComplex ∧ σ.card = 1)).card = 6 := by decide
    exact (Fintype.card_subtype (fun σ : Finset OctaVertex ↦
      σ ∈ octahedronComplex ∧ σ.card = 1)).trans h
  · have h : (Finset.univ.filter (fun σ : Finset OctaVertex ↦
        σ ∈ octahedronComplex ∧ σ.card = 2)).card = 12 := by decide
    exact (Fintype.card_subtype (fun σ : Finset OctaVertex ↦
      σ ∈ octahedronComplex ∧ σ.card = 2)).trans h
  · rw [← Fintype.card_congr octaFaceEquivSimplexFaces]; decide

/-- Canonical ordered `FaceTriple` on any 2-face `F` of `octahedronComplex`. -/
noncomputable def octaFaceTriple (F : SimplexFaces octahedronComplex 2) : FaceTriple F.1 :=
  let f := octaFaceEquivSimplexFaces.symm F
  have hEq : f.toSimplexFace.1 = F.1 :=
    congrArg Subtype.val (octaFaceEquivSimplexFaces.apply_symm_apply F)
  ⟨f.verts.1, f.verts.2.1, f.verts.2.2,
    by cases f <;> decide, by cases f <;> decide, by cases f <;> decide,
    fun x ↦ by rw [← hEq]; exact f.triple.mem_iff x⟩

/-- Evaluation of `octaFaceTriple` on `f.toSimplexFace`. -/
@[simp] theorem octaFaceTriple_toSimplexFace (f : OctaFace) :
    octaFaceTriple f.toSimplexFace = f.triple := by
  ext <;> simp [octaFaceTriple]

/-- Coherent orientation `O` of `octahedronComplex`. -/
noncomputable def octahedronOrientation : ComplexOrientation octahedronComplex :=
  fun F ↦ Quotient.mk (FaceTriple.cyclicSetoid F.1) (octaFaceTriple F)

/-- Canonical oriented set of pointed faces of `octahedronComplex`, pointed at `w` on the four
northern faces and at `y` on the four southern faces. -/
noncomputable def octahedronPointedFaces :
    PointedOrientedFaces octahedronComplex octahedronOrientation where
  triple := octaFaceTriple
  mk_triple _ := rfl

/-- The triple chosen by `octahedronPointedFaces` on `f.toSimplexFace` is `f.triple`. -/
@[simp] theorem octahedronPointedFaces_triple (f : OctaFace) :
    octahedronPointedFaces.triple f.toSimplexFace = f.triple :=
  octaFaceTriple_toSimplexFace f

/-- Base vertex of `octahedronPointedFaces` on `f.toSimplexFace`. -/
@[simp] theorem octahedronPointedFaces_baseVertex (f : OctaFace) :
    octahedronPointedFaces.baseVertex f.toSimplexFace = f.verts.1 := by
  change (octahedronPointedFaces.triple f.toSimplexFace).v₁ = f.verts.1
  rw [octahedronPointedFaces_triple]; rfl

/-- The oriented octahedron `octahedronComplex` is without boundary: every directed edge is
positively induced by a unique 2-face. -/
theorem octahedronWithoutBoundary :
    WithoutBoundary octahedronComplex octahedronOrientation := by
  rw [withoutBoundary_iff_existsUnique_induced]
  intro e
  have hcheck : ∀ u v : OctaVertex, u ≠ v → v ≠ u.opp →
      ∃ f : OctaFace,
        ((u = f.verts.1 ∧ v = f.verts.2.1) ∨
         (u = f.verts.2.1 ∧ v = f.verts.2.2) ∨
         (u = f.verts.2.2 ∧ v = f.verts.1)) ∧
        ∀ g : OctaFace,
          ((u = g.verts.1 ∧ v = g.verts.2.1) ∨
           (u = g.verts.2.1 ∧ v = g.verts.2.2) ∨
           (u = g.verts.2.2 ∧ v = g.verts.1)) → g = f := by decide
  have hnopp : e.dst ≠ e.src.opp := pair_mem_octahedronComplex_iff.mp e.pair_mem
  obtain ⟨f, hf, huniq⟩ := hcheck e.src e.dst e.ne hnopp
  refine ⟨f.toSimplexFace, ?_, fun F hF ↦ ?_⟩
  · change InducedEdgeOrder octahedronOrientation f.toSimplexFace e
    have hO : Quotient.mk (FaceTriple.cyclicSetoid f.toSimplexFace.1) f.triple =
        octahedronOrientation f.toSimplexFace := by
      rw [← octaFaceTriple_toSimplexFace]; rfl
    rw [inducedEdgeOrder_iff_of_mk hO]
    simpa [FaceTriple.hasInducedEdge_def] using hf
  · let g := octaFaceEquivSimplexFaces.symm F
    have hFg : g.toSimplexFace = F := octaFaceEquivSimplexFaces.apply_symm_apply F
    rw [← hFg] at hF ⊢
    have hO : Quotient.mk (FaceTriple.cyclicSetoid g.toSimplexFace.1) g.triple =
        octahedronOrientation g.toSimplexFace := by
      rw [← octaFaceTriple_toSimplexFace]; rfl
    have hg : (e.src = g.verts.1 ∧ e.dst = g.verts.2.1) ∨
        (e.src = g.verts.2.1 ∧ e.dst = g.verts.2.2) ∨
        (e.src = g.verts.2.2 ∧ e.dst = g.verts.1) := by
      rw [inducedEdgeOrder_iff_of_mk hO] at hF
      simpa [FaceTriple.hasInducedEdge_def] using hF
    rw [huniq g hg]

/-! ### Vertex Links as Clockwise 4-Gons (Section 4.3, Definition 4.4) -/

/-- The clockwise 4-gon enumeration of the link vertices of each vertex of `O` from Definition 4.4:
`link(w) = brgo`, `link(y) = bogr`, `link(b) = woyr`, `link(r) = wbyg`, `link(g) = wryo`,
`link(o) = wgyb`. -/
@[expose] def octaLinkVertex : OctaVertex → Fin 4 → OctaVertex
  | .w, ⟨0, _⟩ => .b
  | .w, ⟨1, _⟩ => .r
  | .w, ⟨2, _⟩ => .g
  | .w, ⟨3, _⟩ => .o
  | .y, ⟨0, _⟩ => .b
  | .y, ⟨1, _⟩ => .o
  | .y, ⟨2, _⟩ => .g
  | .y, ⟨3, _⟩ => .r
  | .b, ⟨0, _⟩ => .w
  | .b, ⟨1, _⟩ => .o
  | .b, ⟨2, _⟩ => .y
  | .b, ⟨3, _⟩ => .r
  | .r, ⟨0, _⟩ => .w
  | .r, ⟨1, _⟩ => .b
  | .r, ⟨2, _⟩ => .y
  | .r, ⟨3, _⟩ => .g
  | .g, ⟨0, _⟩ => .w
  | .g, ⟨1, _⟩ => .r
  | .g, ⟨2, _⟩ => .y
  | .g, ⟨3, _⟩ => .o
  | .o, ⟨0, _⟩ => .w
  | .o, ⟨1, _⟩ => .g
  | .o, ⟨2, _⟩ => .y
  | .o, ⟨3, _⟩ => .b

/-- For every vertex `v`, `octaLinkVertex v : Fin 4 → OctaVertex` is injective. -/
theorem octaLinkVertex_injective (v : OctaVertex) : Function.Injective (octaLinkVertex v) := by
  intro i j hij
  cases v <;> fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

/-- Every vertex in `octaLinkVertex v` is distinct from `v` and its antipode `v.opp`. -/
theorem octaLinkVertex_ne_and_ne_opp (v : OctaVertex) (i : Fin 4) :
    octaLinkVertex v i ≠ v ∧ octaLinkVertex v i ≠ v.opp := by
  cases v <;> fin_cases i <;> decide

private def finNext4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

private theorem finNext_eq_finNext4 (i : Fin 4) : finNext i = finNext4 i := by
  fin_cases i <;> apply Fin.ext <;> simp [finNext_val, finNext4]

/-- A subset `ρ` of `OctaVertex` belongs to `vertexLink octahedronComplex v` if and only if it is
the image under `octaLinkVertex v` of a face of the 4-gon `polygonComplex 4`. -/
theorem mem_vertexLink_octahedronComplex_iff (v : OctaVertex) (ρ : Finset OctaVertex) :
    ρ ∈ vertexLink octahedronComplex v ↔
      ∃ τ ∈ polygonComplex 4 (by omega), τ.image (octaLinkVertex v) = ρ := by
  constructor
  · intro hρ
    have hdec : ∀ (v : OctaVertex) (ρ : Finset OctaVertex),
        (ρ ∈ octahedronComplex ∧ v ∉ ρ ∧ insert v ρ ∈ octahedronComplex) →
        ∃ i : Fin 4,
          ({octaLinkVertex v i} : Finset OctaVertex) = ρ ∨
          ({octaLinkVertex v i, octaLinkVertex v (finNext4 i)} : Finset OctaVertex) = ρ := by
      decide
    obtain ⟨i, hi | hi⟩ := hdec v ρ (mem_vertexLink.mp hρ)
    · refine ⟨{i}, (mem_polygonComplex 4 (by omega)).mpr (Or.inl ⟨i, rfl⟩), ?_⟩
      simpa using hi
    · refine ⟨{i, finNext i}, (mem_polygonComplex 4 (by omega)).mpr (Or.inr ⟨i, rfl⟩), ?_⟩
      rw [finNext_eq_finNext4]; simpa using hi
  · rintro ⟨τ, hτ, rfl⟩
    rw [mem_vertexLink]
    rcases (mem_polygonComplex 4 (by omega)).mp hτ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · cases v <;> fin_cases i <;> decide
    · rw [finNext_eq_finNext4]
      cases v <;> fin_cases i <;> decide

end

end Papers.arxiv_2504_20363
