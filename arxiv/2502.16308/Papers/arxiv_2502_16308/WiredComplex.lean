module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16308.MoebiusKantorGraph

import Mathlib.Tactic.FinCases

/-!
# General Wired Complexes, Presentation Complexes, and the Single-Vertex MK Bridge

This module formalizes the wired-complex data structures and recursive search model from §2
(`"Code description"`) of `arXiv:2502.16308v1` in Lean with standard axioms, together with the
exact reduction for single-vertex Möbius–Kantor complexes:

1. **General wired $L$-complexes**:
   Wires (`Wire`), the paper's pairwise compatibility test (`wireCompat` — equal, inverse, or
   disjoint), wired triangle faces (`WiredFace`), partial wired complexes (`PartialWiredComplex`),
   complete wired complexes (`WiredComplex`), equivalence between covering all link edges and
   wiring every non-isolated link vertex, construction of the underlying `TauCeti.PolygonalComplex`
   (`WiredComplex.toPolygonalComplex`), link-graph isomorphism at every vertex
   (`WiredComplex.vertexLinkIso`, `WiredComplex.isPolygonalLComplex`), and the general recursive
   augmentation search (`searchCompleteWired`) with soundness and completeness.
2. **Presentation complexes**:
   Oriented presentation complexes (`PresentationComplex`) and the translation from wired complexes
   to presentation complexes, verified on the Section 2 `[[1,1,2], ...]` witness (`sec2WiredMK`
   and `sec2PresentationComplex`).
3. **Single-vertex Möbius–Kantor wired complexes (`WiredMK`)**:
   Compact single-vertex representation over `moebiusKantorCyclicGraph`, realization as a
   single-vertex Möbius–Kantor `TauCeti.PolygonalComplex`, converse isomorphism theorem showing
   every single-vertex Möbius–Kantor complex is isomorphic to `W.toPolygonalComplex` for some
   `W : WiredMK`, `Aut(moebiusKantorCyclicGraph)` action and face reorientation on `WiredMK`,
   conjugacy criterion for `PolygonalComplexIso`, and positive-orientation characterization.

## Main declarations

- `Wire`, `wireCompat`, `WiredFace`, `PartialWiredComplex`, `WiredComplex`,
  `WiredComplex.toPolygonalComplex`, `WiredComplex.vertexLinkIso`,
  `WiredComplex.isPolygonalLComplex`, `searchCompleteWired`.
- `PresentationComplex`, `sec2WiredMK`, `sec2PresentationComplex`, `sec2Iso`.
- `WiredMK`, `WiredMK.toPolygonalComplex`, `WiredMK.isMoebiusKantorComplex`,
  `WiredMK.isSingleVertexComplex`, `WiredMK.exists_iso_of_isMoebiusKantorComplex`,
  `WiredMK.smul`, `WiredMK.reorient`, `WiredMK.exists_mkAut_conj_rev_of_iso`,
  `WiredMK.admitsPositiveOrientation_iff`.

## Source correspondence

Corresponds to §2 (`\label{S - code}`: wired faces, pairwise wire compatibility, partial and
complete wired complexes, translation to presentation complexes, and the recursive search) of
`arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

universe u v u₁ v₁ w₁

/-! ### 1. Wires, Pairwise Compatibility, and Wired Triangle Faces -/

section GeneralWired

/-- A wire is an ordered pair of distinct link vertices representing an oriented $1$-skeleton
dart connecting a vertex link to another (or to itself). -/
structure Wire (W : Type u) where
  /-- Outgoing link vertex (germ) of the wire. -/
  fst : W
  /-- Incoming-reverse link vertex (germ) of the wire. -/
  snd : W
  /-- A wire connects two distinct germs (corresponding to `rev e ≠ e`). -/
  ne : fst ≠ snd
  deriving DecidableEq

/-- Reversing the orientation of a wire. -/
@[expose] def Wire.flip {W : Type u} (w : Wire W) : Wire W :=
  ⟨w.snd, w.fst, w.ne.symm⟩

/-- Reversing `w.flip` twice recovers `w`. -/
@[simp]
theorem Wire.flip_flip {W : Type u} (w : Wire W) : w.flip.flip = w := rfl

/-- The first component of `w.flip` is `w.snd`. -/
@[simp]
theorem Wire.flip_fst {W : Type u} (w : Wire W) : w.flip.fst = w.snd := rfl

/-- The second component of `w.flip` is `w.fst`. -/
@[simp]
theorem Wire.flip_snd {W : Type u} (w : Wire W) : w.flip.snd = w.fst := rfl

/-- The unordered endpoint pair of a wire as `Sym2 W`. -/
@[expose] def Wire.toPair {W : Type u} (w : Wire W) : Sym2 W := s(w.fst, w.snd)

/-- Flipping a wire preserves its unordered endpoint pair `toPair`. -/
theorem Wire.toPair_flip {W : Type u} (w : Wire W) : w.flip.toPair = w.toPair :=
  Sym2.eq_swap

/-- Pairwise compatibility of two wires from §2: two wires are compatible
if and only if they are equal, inverse of each other, or have disjoint endpoint sets. -/
@[expose] def wireCompat {W : Type u} (w₁ w₂ : Wire W) : Prop :=
  (w₁.fst = w₂.fst ∧ w₁.snd = w₂.snd) ∨
    (w₁.fst = w₂.snd ∧ w₁.snd = w₂.fst) ∨
    (w₁.fst ≠ w₂.fst ∧ w₁.fst ≠ w₂.snd ∧ w₁.snd ≠ w₂.fst ∧ w₁.snd ≠ w₂.snd)

/-- Unfolding characterization of `wireCompat`. -/
theorem wireCompat_iff {W : Type u} (w₁ w₂ : Wire W) :
    wireCompat w₁ w₂ ↔
      (w₁.fst = w₂.fst ∧ w₁.snd = w₂.snd) ∨
        (w₁.fst = w₂.snd ∧ w₁.snd = w₂.fst) ∨
        (w₁.fst ≠ w₂.fst ∧ w₁.fst ≠ w₂.snd ∧ w₁.snd ≠ w₂.fst ∧ w₁.snd ≠ w₂.snd) :=
  Iff.rfl

/-- Decidability of `wireCompat` when `W` has decidable equality. -/
instance instDecidableWireCompat {W : Type u} [DecidableEq W] :
    DecidableRel (@wireCompat W) := fun w₁ w₂ ↦
  inferInstanceAs (Decidable
    ((w₁.fst = w₂.fst ∧ w₁.snd = w₂.snd) ∨
      (w₁.fst = w₂.snd ∧ w₁.snd = w₂.fst) ∨
      (w₁.fst ≠ w₂.fst ∧ w₁.fst ≠ w₂.snd ∧ w₁.snd ≠ w₂.fst ∧ w₁.snd ≠ w₂.snd)))

/-- Every wire is compatible with itself. -/
theorem wireCompat_refl {W : Type u} (w : Wire W) : wireCompat w w :=
  Or.inl ⟨rfl, rfl⟩

/-- Symmetry of wire compatibility. -/
theorem wireCompat_symm {W : Type u} {w₁ w₂ : Wire W} (h : wireCompat w₁ w₂) :
    wireCompat w₂ w₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩)

/-- Flipping the left wire preserves compatibility. -/
theorem wireCompat_flip_left {W : Type u} {w₁ w₂ : Wire W} (h : wireCompat w₁ w₂) :
    wireCompat w₁.flip w₂ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h3, h4, h1, h2⟩)

/-- Flipping the right wire preserves compatibility. -/
theorem wireCompat_flip_right {W : Type u} {w₁ w₂ : Wire W} (h : wireCompat w₁ w₂) :
    wireCompat w₁ w₂.flip :=
  wireCompat_symm (wireCompat_flip_left (wireCompat_symm h))

/-- Equivalent characterization of `wireCompat` via equality or disjointness of the $2$-element
endpoint pairs `toPair`. -/
theorem wireCompat_iff_toPair {W : Type u} (w₁ w₂ : Wire W) :
    wireCompat w₁ w₂ ↔
      w₁.toPair = w₂.toPair ∨
        (w₁.fst ≠ w₂.fst ∧ w₁.fst ≠ w₂.snd ∧ w₁.snd ≠ w₂.fst ∧ w₁.snd ≠ w₂.snd) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | hdisj)
    · exact Or.inl (by simp [Wire.toPair, h1, h2])
    · exact Or.inl (by simp [Wire.toPair, h1, h2, Sym2.eq_swap])
    · exact Or.inr hdisj
  · rintro (heq | hdisj)
    · simp only [Wire.toPair, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr hdisj)

/-- Compatibility implies that shared endpoints force identical opposite endpoints. -/
theorem wireCompat_eq_of_fst_eq {W : Type u} {w₁ w₂ : Wire W} (hc : wireCompat w₁ w₂)
    (h : w₁.fst = w₂.fst) : w₁.snd = w₂.snd := by
  rcases hc with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _, _, _⟩
  · exact h2
  · exact absurd (h.symm.trans h1) w₂.ne
  · exact absurd h h1

/-- Compatibility with matching opposite endpoints `w₁.fst = w₂.snd` forces `w₁.snd = w₂.fst`. -/
theorem wireCompat_eq_of_fst_eq_snd {W : Type u} {w₁ w₂ : Wire W} (hc : wireCompat w₁ w₂)
    (h : w₁.fst = w₂.snd) : w₁.snd = w₂.fst := by
  rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2, _, _⟩
  · exact absurd (h.symm.trans h1) w₂.ne.symm
  · exact h2
  · exact absurd h h2

/-- A wired triangle face over a link graph `G : SimpleGraph W`: three pairwise compatible wires
whose consecutive endpoints are adjacent in `G`. -/
structure WiredFace {W : Type u} (G : SimpleGraph W) where
  /-- The three oriented wires of the triangle face. -/
  wires : Fin 3 → Wire W
  /-- Each corner connects `snd` of side `i` to `fst` of side `i + 1` in `G`. -/
  corner_adj : ∀ i : Fin 3, G.Adj (wires i).snd (wires (finRotate 3 i)).fst
  /-- Pairwise compatibility among the three wires of the face. -/
  self_compat : ∀ i j : Fin 3, wireCompat (wires i) (wires j)

/-- Extensionality for `WiredFace` via equality of its `wires` family. -/
@[ext]
theorem WiredFace.ext {W : Type u} {G : SimpleGraph W} {F₁ F₂ : WiredFace G}
    (h : F₁.wires = F₂.wires) : F₁ = F₂ := by
  rcases F₁, F₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  subst h; rfl

/-- Decidable equality on `WiredFace G` when `W` has decidable equality. -/
instance instDecidableEqWiredFace {W : Type u} [DecidableEq W] {G : SimpleGraph W} :
    DecidableEq (WiredFace G) := fun F₁ F₂ ↦
  decidable_of_iff (F₁.wires = F₂.wires)
    ⟨fun h ↦ WiredFace.ext h, fun h ↦ congrArg WiredFace.wires h⟩

/-- The link edge spanned by corner `i : Fin 3` of a wired face `F`, namely
`s((F.wires ((finRotate 3).symm i)).snd, (F.wires i).fst)`. -/
@[expose] def WiredFace.cornerEdge {W : Type u} {G : SimpleGraph W} (F : WiredFace G) (i : Fin 3) :
    Sym2 W :=
  s((F.wires ((finRotate 3).symm i)).snd, (F.wires i).fst)

/-- Every corner edge of a `WiredFace G` belongs to `G.edgeSet`. -/
theorem WiredFace.cornerEdge_mem_edgeSet {W : Type u} {G : SimpleGraph W} (F : WiredFace G)
    (i : Fin 3) : F.cornerEdge i ∈ G.edgeSet := by
  have hadj := F.corner_adj ((finRotate 3).symm i)
  rw [(finRotate 3).apply_symm_apply] at hadj
  exact hadj

/-- Reversing the orientation of a wired triangle face reverses the cyclic order and flips all
three wires, preserving all three corner edges. -/
def WiredFace.flip {W : Type u} {G : SimpleGraph W} (F : WiredFace G) : WiredFace G where
  wires i := (F.wires i.rev).flip
  corner_adj i := by
    fin_cases i
    · change G.Adj (F.wires 2).fst (F.wires 1).snd
      exact (F.corner_adj 1).symm
    · change G.Adj (F.wires 1).fst (F.wires 0).snd
      exact (F.corner_adj 0).symm
    · change G.Adj (F.wires 0).fst (F.wires 2).snd
      exact (F.corner_adj 2).symm
  self_compat i j := wireCompat_flip_left (wireCompat_flip_right (F.self_compat i.rev j.rev))

/-- Two wired faces are compatible if every wire of one is compatible with every wire of the other
and their $3$-tuples of corner edges are disjoint. -/
@[expose] def WiredFace.Compat {W : Type u} {G : SimpleGraph W} (F₁ F₂ : WiredFace G) : Prop :=
  (∀ i j : Fin 3, wireCompat (F₁.wires i) (F₂.wires j)) ∧
    (∀ i j : Fin 3, F₁.cornerEdge i ≠ F₂.cornerEdge j)

/-- Decidability of `WiredFace.Compat` when `W` has decidable equality. -/
instance instDecidableWiredFaceCompat {W : Type u} [DecidableEq W] {G : SimpleGraph W} :
    DecidableRel (@WiredFace.Compat W G) := fun F₁ F₂ ↦
  inferInstanceAs (Decidable
    ((∀ i j : Fin 3, wireCompat (F₁.wires i) (F₂.wires j)) ∧
      (∀ i j : Fin 3, F₁.cornerEdge i ≠ F₂.cornerEdge j)))

/-- Symmetry of wired-face compatibility. -/
theorem WiredFace.Compat.symm {W : Type u} {G : SimpleGraph W} {F₁ F₂ : WiredFace G}
    (h : F₁.Compat F₂) : F₂.Compat F₁ :=
  ⟨fun i j ↦ wireCompat_symm (h.1 j i), fun i j heq ↦ h.2 j i heq.symm⟩

/-- A wired face has distinct corner edges across its three corners (`F.cornerEdge` is
injective). -/
@[expose] def WiredFace.HasDistinctCorners {W : Type u} {G : SimpleGraph W} (F : WiredFace G) :
    Prop :=
  Function.Injective F.cornerEdge

/-- Decidability of `WiredFace.HasDistinctCorners` when `W` has decidable equality. -/
instance instDecidableHasDistinctCorners {W : Type u} [DecidableEq W] {G : SimpleGraph W}
    (F : WiredFace G) : Decidable F.HasDistinctCorners :=
  inferInstanceAs (Decidable (Function.Injective F.cornerEdge))

/-- A *partial wired complex* over `(G : SimpleGraph W)` consists of a list of wired faces
each having distinct corners, pairwise compatible across distinct face indices. -/
structure PartialWiredComplex {W : Type u} (G : SimpleGraph W) where
  /-- List of wired triangle faces included so far. -/
  faces : List (WiredFace G)
  /-- Each face covers $3$ distinct link edges. -/
  distinct_corners : ∀ f ∈ faces, f.HasDistinctCorners
  /-- Distinct faces in the list are pairwise compatible. -/
  pairwise_compat : faces.Pairwise WiredFace.Compat

/-- A link edge `e : Sym2 W` is covered by the partial wired complex `P`. -/
@[expose] def PartialWiredComplex.CoversEdge {W : Type u} {G : SimpleGraph W}
    (P : PartialWiredComplex G) (e : Sym2 W) : Prop :=
  ∃ (f : Fin P.faces.length) (i : Fin 3), (P.faces[f.1]).cornerEdge i = e

/-- A link vertex `w : W` is wired in `P` if it occurs as an endpoint of some wire of `P`. -/
@[expose] def PartialWiredComplex.IsWiredVertex {W : Type u} {G : SimpleGraph W}
    (P : PartialWiredComplex G) (w : W) : Prop :=
  ∃ (f : Fin P.faces.length) (i : Fin 3),
    (P.faces[f.1].wires i).fst = w ∨ (P.faces[f.1].wires i).snd = w

/-- A partial wired complex `P` is *complete* if every link edge of `G` is covered by `P` and
every link vertex `w : W` is wired in `P`. -/
@[expose] def PartialWiredComplex.IsComplete {W : Type u} {G : SimpleGraph W}
    (P : PartialWiredComplex G) : Prop :=
  (∀ e ∈ G.edgeSet, P.CoversEdge e) ∧ (∀ w : W, P.IsWiredVertex w)

/-- If every link edge of `G` is covered by `P` and `G` has no isolated vertices, then every link
vertex `w : W` is automatically wired in `P`. -/
theorem PartialWiredComplex.isWiredVertex_of_coversEdge {W : Type u} {G : SimpleGraph W}
    (P : PartialWiredComplex G) (hcov : ∀ e ∈ G.edgeSet, P.CoversEdge e)
    (w : W) (hdeg : ∃ u : W, G.Adj w u) : P.IsWiredVertex w := by
  obtain ⟨u, hadj⟩ := hdeg
  obtain ⟨f, i, hi⟩ := hcov s(w, u) hadj
  have hmem : w ∈ (P.faces[f.1]).cornerEdge i := by rw [hi]; exact Sym2.mem_mk_left w u
  simp only [WiredFace.cornerEdge, Sym2.mem_iff] at hmem
  rcases hmem with h1 | h2
  · exact ⟨f, (finRotate 3).symm i, Or.inr h1.symm⟩
  · exact ⟨f, i, Or.inl h2.symm⟩

/-- A *complete wired complex* over a vertex-partitioned link graph `G : SimpleGraph W` with block
map `block : W → V` (such that `G`-adjacent vertices lie in the same vertex block `V`). -/
structure WiredComplex {V : Type v} {W : Type u} (G : SimpleGraph W) (block : W → V) where
  /-- The underlying partial wired complex. -/
  partialComplex : PartialWiredComplex G
  /-- Completeness: all link edges are covered and all link vertices are wired. -/
  complete : partialComplex.IsComplete
  /-- Every link edge stays within a single vertex block. -/
  block_adj : ∀ {a b : W}, G.Adj a b → block a = block b

section RealizeWired

variable {V : Type v} {W : Type u} {G : SimpleGraph W} {block : W → V}

private lemma partial_wireCompat_all (P : PartialWiredComplex G)
    (f₁ f₂ : Fin P.faces.length) (i₁ i₂ : Fin 3) :
    wireCompat ((P.faces[f₁.1]).wires i₁) ((P.faces[f₂.1]).wires i₂) := by
  rcases lt_trichotomy f₁.1 f₂.1 with hlt | heq | hgt
  · have hpair := List.pairwise_iff_getElem.mp P.pairwise_compat f₁.1 f₂.1 f₁.2 f₂.2 hlt
    exact hpair.1 i₁ i₂
  · have hfeq : f₁ = f₂ := Fin.ext heq
    subst hfeq
    exact (P.faces[f₁.1]).self_compat i₁ i₂
  · have hpair := List.pairwise_iff_getElem.mp P.pairwise_compat f₂.1 f₁.1 f₂.2 f₁.2 hgt
    exact wireCompat_symm (hpair.1 i₂ i₁)

private lemma partial_cornerEdge_inj (P : PartialWiredComplex G) :
    Function.Injective (fun p : Fin P.faces.length × Fin 3 ↦ (P.faces[p.1.1]).cornerEdge p.2) := by
  rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq
  rcases lt_trichotomy f₁.1 f₂.1 with hlt | heq' | hgt
  · have hpair := List.pairwise_iff_getElem.mp P.pairwise_compat f₁.1 f₂.1 f₁.2 f₂.2 hlt
    exact absurd heq (hpair.2 i₁ i₂)
  · have hfeq : f₁ = f₂ := Fin.ext heq'
    subst hfeq
    have hi := P.distinct_corners _ (List.getElem_mem f₁.2) heq
    subst hi
    rfl
  · have hpair := List.pairwise_iff_getElem.mp P.pairwise_compat f₂.1 f₁.1 f₂.2 f₁.2 hgt
    exact absurd heq.symm (hpair.2 i₂ i₁)

/-- Involution partner on `W` induced by a complete `WiredComplex`. -/
@[expose] noncomputable def WiredComplex.rev (C : WiredComplex G block) (w : W) : W := by
  classical
  let h := C.complete.2 w
  let f := Classical.choose h
  let i := Classical.choose (Classical.choose_spec h)
  exact if ((C.partialComplex.faces[f.1]).wires i).fst = w
    then ((C.partialComplex.faces[f.1]).wires i).snd
    else ((C.partialComplex.faces[f.1]).wires i).fst

private lemma rev_spec (C : WiredComplex G block) {w : W}
    {f : Fin C.partialComplex.faces.length} {i : Fin 3} :
    (((C.partialComplex.faces[f.1]).wires i).fst = w →
      C.rev w = ((C.partialComplex.faces[f.1]).wires i).snd) ∧
    (((C.partialComplex.faces[f.1]).wires i).snd = w →
      C.rev w = ((C.partialComplex.faces[f.1]).wires i).fst) := by
  classical
  let h := C.complete.2 w
  let f₀ := Classical.choose h
  let i₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hc := partial_wireCompat_all C.partialComplex f₀ f i₀ i
  have hrev_def : C.rev w =
      if ((C.partialComplex.faces[f₀.1]).wires i₀).fst = w
      then ((C.partialComplex.faces[f₀.1]).wires i₀).snd
      else ((C.partialComplex.faces[f₀.1]).wires i₀).fst := rfl
  constructor
  · intro hfst
    rw [hrev_def]
    split_ifs with h0
    · exact wireCompat_eq_of_fst_eq hc (h0.trans hfst.symm)
    · have hsnd : ((C.partialComplex.faces[f₀.1]).wires i₀).snd = w := hspec.resolve_left h0
      exact (wireCompat_eq_of_fst_eq_snd (wireCompat_symm hc) (hfst.trans hsnd.symm)).symm
  · intro hsnd
    rw [hrev_def]
    split_ifs with h0
    · exact wireCompat_eq_of_fst_eq_snd hc (h0.trans hsnd.symm)
    · have hsnd₀ : ((C.partialComplex.faces[f₀.1]).wires i₀).snd = w := hspec.resolve_left h0
      have hc' : wireCompat ((C.partialComplex.faces[f₀.1]).wires i₀).flip
          ((C.partialComplex.faces[f.1]).wires i).flip :=
        wireCompat_flip_left (wireCompat_flip_right hc)
      exact wireCompat_eq_of_fst_eq hc' (hsnd₀.trans hsnd.symm)

/-- The involution `C.rev` squares to the identity. -/
theorem WiredComplex.rev_rev (C : WiredComplex G block) (w : W) : C.rev (C.rev w) = w := by
  classical
  let h := C.complete.2 w
  let f₀ := Classical.choose h
  let i₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  rcases hspec with h1 | h2
  · rw [(rev_spec C).1 h1, (rev_spec C (f := f₀) (i := i₀)).2 rfl, h1]
  · rw [(rev_spec C).2 h2, (rev_spec C (f := f₀) (i := i₀)).1 rfl, h2]

/-- The involution `C.rev` has no fixed points. -/
theorem WiredComplex.rev_ne (C : WiredComplex G block) (w : W) : C.rev w ≠ w := by
  classical
  let h := C.complete.2 w
  let f₀ := Classical.choose h
  let i₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  rcases hspec with h1 | h2
  · rw [(rev_spec C (f := f₀) (i := i₀)).1 h1, ← h1]
    exact ((C.partialComplex.faces[f₀.1]).wires i₀).ne.symm
  · rw [(rev_spec C (f := f₀) (i := i₀)).2 h2, ← h2]
    exact ((C.partialComplex.faces[f₀.1]).wires i₀).ne

/-- Realize a complete `WiredComplex G block` as a `TauCeti.PolygonalComplex`. -/
@[expose] noncomputable def WiredComplex.toPolygonalComplex (C : WiredComplex G block) :
    TauCeti.PolygonalComplex.{v, u, 0} where
  graph :=
    { V := V
      E := W
      src := block
      rev := C.rev
      rev_rev := C.rev_rev
      rev_ne := C.rev_ne }
  Face := Fin C.partialComplex.faces.length
  sides _ := 3
  sides_pos _ := by decide
  side f i := ((C.partialComplex.faces[f.1]).wires i).fst
  tgt_side f i := by
    rw [TauCeti.SerreGraph.tgt_def]
    change block (C.rev ((C.partialComplex.faces[f.1]).wires i).fst) =
      block ((C.partialComplex.faces[f.1]).wires (finRotate 3 i)).fst
    rw [(rev_spec C (f := f) (i := i)).1 rfl]
    exact C.block_adj ((C.partialComplex.faces[f.1]).corner_adj i)

/-- Every `C.toPolygonalComplex` is a triangle complex. -/
theorem WiredComplex.isTriangleComplex (C : WiredComplex G block) :
    IsTriangleComplex C.toPolygonalComplex := fun _ ↦ rfl

/-- Induced simple graph on the vertex block `block ⁻¹' {v}` for a vertex `v : V`. -/
@[expose] def blockLinkGraph (G : SimpleGraph W) (block : W → V) (v : V) :
    SimpleGraph {w : W // block w = v} :=
  G.induce {w : W | block w = v}

/-- Every vertex `v : V` in `C.toPolygonalComplex` has link graph isomorphic to
`blockLinkGraph G block v`. -/
noncomputable def WiredComplex.vertexLinkIso (C : WiredComplex G block) (v : V) :
    TauCeti.SerreGraph.Iso (C.toPolygonalComplex.vertexLink v)
      (blockLinkGraph G block v).toSerreGraph := by
  classical
  let toDart (p : (C.toPolygonalComplex.vertexLink v).E) :
      (blockLinkGraph G block v).Dart :=
    let c := p.1.1
    let f : Fin C.partialComplex.faces.length := c.1
    let i : Fin 3 := finCongr rfl c.2
    let a : {w : W // block w = v} :=
      ⟨C.toPolygonalComplex.outgoing c, by
        have hp := p.1.2
        rw [← TauCeti.PolygonalComplex.src_outgoing] at hp
        exact hp⟩
    let b : {w : W // block w = v} :=
      ⟨C.toPolygonalComplex.graph.rev (C.toPolygonalComplex.incoming c), by
        have ht := C.toPolygonalComplex.tgt_incoming c
        rw [TauCeti.SerreGraph.tgt_def] at ht
        exact ht.trans p.1.2⟩
    have hadj : (blockLinkGraph G block v).Adj a b := by
      change G.Adj a.1 b.1
      have ha : a.1 = ((C.partialComplex.faces[f.1]).wires i).fst := by
        simp [a, TauCeti.PolygonalComplex.outgoing_def, WiredComplex.toPolygonalComplex, f, i, c]
      have hprev : C.rev ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).fst =
          ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd :=
        (rev_spec C (f := f) (i := (finRotate 3).symm i)).1 rfl
      have hb : b.1 = ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd := by
        simpa [b, TauCeti.PolygonalComplex.incoming_def, WiredComplex.toPolygonalComplex,
          f, i, c] using hprev
      rw [ha, hb]
      have hc := (C.partialComplex.faces[f.1]).corner_adj ((finRotate 3).symm i)
      rw [(finRotate 3).apply_symm_apply] at hc
      exact hc.symm
    if p.2 then ⟨(a, b), hadj⟩ else ⟨(b, a), hadj.symm⟩
  have hce_dart : ∀ (p : (C.toPolygonalComplex.vertexLink v).E),
      s((toDart p).fst.1, (toDart p).snd.1) =
        (C.partialComplex.faces[p.1.1.1.1]).cornerEdge p.1.1.2 := by
    rintro ⟨⟨⟨f, i⟩, hc⟩, b⟩
    have hprev : C.rev ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).fst =
        ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd :=
      (rev_spec C (f := f) (i := (finRotate 3).symm i)).1 rfl
    have hside_a : C.toPolygonalComplex.outgoing ⟨f, i⟩ =
        ((C.partialComplex.faces[f.1]).wires i).fst := by
      simp [TauCeti.PolygonalComplex.outgoing_def, WiredComplex.toPolygonalComplex]
    have hside_b : C.toPolygonalComplex.graph.rev (C.toPolygonalComplex.incoming ⟨f, i⟩) =
        ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd := by
      simpa [TauCeti.PolygonalComplex.incoming_def, WiredComplex.toPolygonalComplex] using hprev
    cases b <;> dsimp only [toDart]
    · simp only [Bool.false_eq_true, ↓reduceIte, hside_a, hside_b]
      rfl
    · simp only [↓reduceIte, hside_a, hside_b]
      exact Sym2.eq_swap
  have hcov_dart : ∀ d : (blockLinkGraph G block v).Dart,
      ∃ p : (C.toPolygonalComplex.vertexLink v).E, toDart p = d := by
    intro d
    have hadj : G.Adj d.fst.1 d.snd.1 := d.adj
    obtain ⟨f, i, hi⟩ := C.complete.1 s(d.fst.1, d.snd.1) hadj
    let c : C.toPolygonalComplex.Corner := ⟨f, i⟩
    have hc_vert : C.toPolygonalComplex.cornerVertex c = v := by
      have hcv : C.toPolygonalComplex.cornerVertex c =
          C.toPolygonalComplex.graph.src (C.toPolygonalComplex.outgoing c) :=
        (TauCeti.PolygonalComplex.src_outgoing _ _).symm
      rw [hcv, TauCeti.PolygonalComplex.outgoing_def]
      have hmem : d.fst.1 ∈ (C.partialComplex.faces[f.1]).cornerEdge i := by
        rw [hi]; exact Sym2.mem_mk_left _ _
      simp only [WiredFace.cornerEdge, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · have hc := (C.partialComplex.faces[f.1]).corner_adj ((finRotate 3).symm i)
        rw [(finRotate 3).apply_symm_apply] at hc
        change block ((C.partialComplex.faces[f.1]).wires i).fst = v
        rw [← C.block_adj hc, ← h1]
        exact d.fst.2
      · change block ((C.partialComplex.faces[f.1]).wires i).fst = v
        rw [← h2]; exact d.fst.2
    have hprev : C.rev ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).fst =
        ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd :=
      (rev_spec C (f := f) (i := (finRotate 3).symm i)).1 rfl
    have hEq : s(C.toPolygonalComplex.outgoing c,
        C.toPolygonalComplex.graph.rev (C.toPolygonalComplex.incoming c)) =
        s(d.fst.1, d.snd.1) := by
      rw [← hi, TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.incoming_def]
      change s(((C.partialComplex.faces[f.1]).wires i).fst,
          C.rev ((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).fst) =
        s(((C.partialComplex.faces[f.1]).wires ((finRotate 3).symm i)).snd,
          ((C.partialComplex.faces[f.1]).wires i).fst)
      rw [hprev, Sym2.eq_swap]
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(⟨c, hc_vert⟩, true), ?_⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · refine ⟨(⟨c, hc_vert⟩, false), ?_⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h2) (Subtype.ext h1))
  have hinj : Function.Injective toDart := by
    rintro ⟨⟨⟨f₁, i₁⟩, hc₁⟩, b₁⟩ ⟨⟨⟨f₂, i₂⟩, hc₂⟩, b₂⟩ h
    have hp : s((toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).fst.1,
        (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).snd.1) =
        s((toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).fst.1,
        (toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).snd.1) := by
      rw [h]
    have h1 := hce_dart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)
    have h2 := hce_dart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)
    change s((toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).fst.1,
        (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).snd.1) = _ at h1
    change s((toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).fst.1,
        (toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).snd.1) = _ at h2
    rw [h1, h2] at hp
    dsimp only at hp
    have hfi := @partial_cornerEdge_inj _ _ C.partialComplex (f₁, i₁) (f₂, i₂) hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfi
    obtain rfl : hc₁ = hc₂ := Subsingleton.elim _ _
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have hfst : (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, false)).fst =
          (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).fst := congrArg (fun d ↦ d.1.1) h
      have hsnd : (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, false)).fst =
          (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).snd := by
        simp [toDart]
      exact (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).adj.ne (hsnd.symm.trans hfst).symm
    · exfalso
      have hfst : (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).fst =
          (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, false)).fst := congrArg (fun d ↦ d.1.1) h
      have hsnd : (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, false)).fst =
          (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).snd := by
        simp [toDart]
      exact (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, true)).adj.ne (hfst.trans hsnd)
    · rfl
  refine
    { equivV := Equiv.refl _
      equivE := Equiv.ofBijective toDart ⟨hinj, hcov_dart⟩
      map_src := fun d ↦ ?_
      map_rev := fun d ↦ ?_ }
  · rcases d with ⟨⟨⟨f, i⟩, hc⟩, _ | _⟩
    · apply Subtype.ext
      exact (C.toPolygonalComplex.vertexLink_src_false ⟨⟨f, i⟩, hc⟩).symm
    · apply Subtype.ext
      exact (C.toPolygonalComplex.vertexLink_src_true ⟨⟨f, i⟩, hc⟩).symm
  · rcases d with ⟨⟨⟨f, i⟩, hc⟩, _ | _⟩
    · change toDart (⟨⟨f, i⟩, hc⟩, true) = (toDart (⟨⟨f, i⟩, hc⟩, false)).symm
      exact SimpleGraph.Dart.ext _ _ rfl
    · change toDart (⟨⟨f, i⟩, hc⟩, false) = (toDart (⟨⟨f, i⟩, hc⟩, true)).symm
      exact SimpleGraph.Dart.ext _ _ rfl

/-- If `C : WiredComplex G block` has at least one vertex, then `C.toPolygonalComplex` is a
polygonal $L$-complex with prescribed vertex links `blockLinkGraph G block`. -/
theorem WiredComplex.isPolygonalLComplex (C : WiredComplex G block) [hV : Nonempty V] :
    IsPolygonalLComplex C.toPolygonalComplex (blockLinkGraph G block) :=
  ⟨hV, fun v ↦ ⟨v, ⟨WiredComplex.vertexLinkIso C v⟩⟩⟩

end RealizeWired

/-! ### 2. General Recursive Augmentation Search (§2, Step 3) -/

section Search

variable {W : Type u} [DecidableEq W] {G : SimpleGraph W}

/-- Decidable check for whether a candidate wired face `F` has distinct corners and is compatible
with every face already in `P.faces`. -/
@[expose] def isCompatibleWithPartial (P : PartialWiredComplex G) (F : WiredFace G) : Bool :=
  decide (F.HasDistinctCorners ∧ ∀ f ∈ P.faces, f.Compat F)

/-- Augment a `PartialWiredComplex G` by appending a compatible candidate face `F`. -/
@[expose] def augmentPartialWiredComplex (P : PartialWiredComplex G) (F : WiredFace G)
    (h : isCompatibleWithPartial P F = true) : PartialWiredComplex G where
  faces := P.faces ++ [F]
  distinct_corners f hf := by
    have hdec := of_decide_eq_true h
    rcases List.mem_append.mp hf with hfP | hfF
    · exact P.distinct_corners f hfP
    · rw [List.mem_singleton.mp hfF]; exact hdec.1
  pairwise_compat := by
    have hdec := of_decide_eq_true h
    exact List.pairwise_append.mpr
      ⟨P.pairwise_compat, List.pairwise_singleton _ _, fun f hf _ hF ↦
        (List.mem_singleton.mp hF) ▸ hdec.2 f hf⟩

/-- Filter a candidate pool `pool : List (WiredFace G)` to faces compatible with `P` (the
newly compatible faces computed at each step of §2). -/
@[expose] def newlyCompatibleFaces (P : PartialWiredComplex G) (pool : List (WiredFace G)) :
    List (WiredFace G) :=
  pool.filter (isCompatibleWithPartial P)

/-- Recursive search of §2: starting from a partial wired complex `P` and a
candidate pool `pool` bounded by fuel `k`, returns all complete extensions whose faces come from
`pool`. -/
@[expose] def searchCompleteWired (isComplete : PartialWiredComplex G → Bool) :
    ℕ → PartialWiredComplex G → List (WiredFace G) → List (PartialWiredComplex G)
  | 0, P, _ => if isComplete P then [P] else []
  | k + 1, P, pool =>
      let compat := newlyCompatibleFaces P pool
      if compat.isEmpty then
        if isComplete P then [P] else []
      else
        compat.flatMap fun F ↦
          if h : isCompatibleWithPartial P F = true then
            searchCompleteWired isComplete k (augmentPartialWiredComplex P F h)
              (compat.erase F)
          else []

/-- Soundness of `searchCompleteWired`: every partial complex returned by the search satisfies
`P.IsComplete`. -/
theorem mem_searchCompleteWired_sound {isComplete : PartialWiredComplex G → Bool}
    (his : ∀ P, isComplete P = true → P.IsComplete) :
    ∀ (k : ℕ) (P : PartialWiredComplex G) (pool : List (WiredFace G))
      {Q : PartialWiredComplex G},
      Q ∈ searchCompleteWired isComplete k P pool → Q.IsComplete := by
  intro k
  induction k with
  | zero =>
      intro P pool Q hQ
      unfold searchCompleteWired at hQ
      split_ifs at hQ with hc
      · rw [List.mem_singleton.mp hQ]; exact his P hc
      · simp at hQ
  | succ k ih =>
      intro P pool Q hQ
      unfold searchCompleteWired at hQ
      dsimp only at hQ
      split_ifs at hQ with hempty hc
      · rw [List.mem_singleton.mp hQ]; exact his P hc
      · simp at hQ
      · simp only [List.mem_flatMap] at hQ
        obtain ⟨F, _, hQF⟩ := hQ
        split_ifs at hQF with hcompat
        · exact ih _ _ hQF
        · simp at hQF

/-- Completeness of `searchCompleteWired` with respect to any target complete complex `T` whose
faces extend `P` by a list `ext` drawn from `pool` without duplicates: every step finds the next
head of `ext` in `newlyCompatibleFaces P pool`. -/
theorem mem_searchCompleteWired_complete {isComplete : PartialWiredComplex G → Bool}
    (his : ∀ P, P.IsComplete → isComplete P = true) :
    ∀ (ext : List (WiredFace G)) (k : ℕ) (P : PartialWiredComplex G)
      (pool : List (WiredFace G)),
      ext.length ≤ k →
      (∀ F ∈ ext, F ∈ pool) →
      ext.Nodup →
      ∀ (hdist : ∀ F ∈ ext, F.HasDistinctCorners)
        (hcompatP : ∀ F ∈ ext, ∀ f ∈ P.faces, f.Compat F)
        (hpair : ext.Pairwise WiredFace.Compat),
      PartialWiredComplex.IsComplete
        { faces := P.faces ++ ext
          distinct_corners := fun f hf ↦ by
            rcases List.mem_append.mp hf with hfP | hfE
            · exact P.distinct_corners f hfP
            · exact hdist f hfE
          pairwise_compat := List.pairwise_append.mpr
            ⟨P.pairwise_compat, hpair,
              fun f hf F hF ↦ hcompatP F hF f hf⟩ } →
      ∃ Q ∈ searchCompleteWired isComplete k P pool, Q.faces = P.faces ++ ext := by
  intro ext
  induction ext with
  | nil =>
      intro k P pool _ _ _ _ _ _ hcomp
      have hPcomp : P.IsComplete := by
        constructor
        · intro e he
          obtain ⟨f, i, hi⟩ := hcomp.1 e he
          refine ⟨⟨f.1, by simpa using f.2⟩, i, ?_⟩
          simpa using hi
        · intro w
          obtain ⟨f, i, hi⟩ := hcomp.2 w
          refine ⟨⟨f.1, by simpa using f.2⟩, i, ?_⟩
          simpa using hi
      have hc : isComplete P = true := his P hPcomp
      cases k with
      | zero =>
          refine ⟨P, ?_, by simp⟩
          simp [searchCompleteWired, hc]
      | succ k =>
          have hnil : newlyCompatibleFaces P pool = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro F hF
            simp only [newlyCompatibleFaces, List.mem_filter] at hF
            have hdec := of_decide_eq_true hF.2
            obtain ⟨f, i, hi⟩ := hPcomp.1 (F.cornerEdge 0) (F.cornerEdge_mem_edgeSet 0)
            exact (hdec.2 (P.faces[f.1]) (List.getElem_mem f.2)).2 i 0 hi
          refine ⟨P, ?_, by simp⟩
          simp [searchCompleteWired, hnil, hc]
  | cons F rest ih =>
      intro k P pool hk hsub hnodup hdist hcompatP hpair hcomp
      rcases k with _ | k
      · simp at hk
      have hFpool : F ∈ pool := hsub F List.mem_cons_self
      have hFcompat : isCompatibleWithPartial P F = true :=
        decide_eq_true ⟨hdist F List.mem_cons_self, hcompatP F List.mem_cons_self⟩
      let compat := newlyCompatibleFaces P pool
      have hFcompat_mem : F ∈ compat := List.mem_filter.mpr ⟨hFpool, hFcompat⟩
      have hnotEmpty : compat.isEmpty = false := by
        cases hc : compat.isEmpty
        · rfl
        · exact absurd (List.isEmpty_iff.mp hc ▸ hFcompat_mem) List.not_mem_nil
      have hpair_cons := List.pairwise_cons.mp hpair
      have hnodup_cons := List.nodup_cons.mp hnodup
      let P' := augmentPartialWiredComplex P F hFcompat
      have hk' : rest.length ≤ k := by simp at hk; omega
      have hsub' : ∀ G ∈ rest, G ∈ compat.erase F := by
        intro G hG
        have hGne : G ≠ F := fun heq ↦ hnodup_cons.1 (heq ▸ hG)
        refine (List.mem_erase_of_ne hGne).mpr
          (List.mem_filter.mpr ⟨hsub G (List.mem_cons_of_mem F hG), ?_⟩)
        exact decide_eq_true ⟨hdist G (List.mem_cons_of_mem F hG),
          hcompatP G (List.mem_cons_of_mem F hG)⟩
      have hcompP' : ∀ G ∈ rest, ∀ f ∈ P'.faces, f.Compat G := by
        intro G hG f hf
        rcases List.mem_append.mp hf with hfP | hfF
        · exact hcompatP G (List.mem_cons_of_mem F hG) f hfP
        · rw [List.mem_singleton.mp hfF]
          exact hpair_cons.1 G hG
      have hcomp' : PartialWiredComplex.IsComplete
          { faces := P'.faces ++ rest
            distinct_corners := fun g hg ↦ by
              rcases List.mem_append.mp hg with hgP | hgR
              · exact P'.distinct_corners g hgP
              · exact hdist g (List.mem_cons_of_mem F hgR)
            pairwise_compat := List.pairwise_append.mpr
              ⟨P'.pairwise_compat, hpair_cons.2,
                fun f hf G hG ↦ hcompP' G hG f hf⟩ } := by
        simpa [P', augmentPartialWiredComplex, List.append_assoc] using hcomp
      obtain ⟨Q, hQmem, hQfaces⟩ := ih k P' (compat.erase F) hk' hsub' hnodup_cons.2
        (fun G hG ↦ hdist G (List.mem_cons_of_mem F hG)) hcompP' hpair_cons.2 hcomp'
      refine ⟨Q, ?_, ?_⟩
      · unfold searchCompleteWired
        dsimp only
        rw [ite_eq_right (by simp [compat, hnotEmpty])]
        exact List.mem_flatMap.mpr ⟨F, hFcompat_mem, by simp [hFcompat, hQmem, P', compat]⟩
      · simpa [P', augmentPartialWiredComplex, List.append_assoc] using hQfaces

end Search

/-! ### 3. Presentation Complexes and the Section 2 Translation -/

section Presentation

/-- A finite oriented $2$-dimensional presentation complex over a vertex set `V` and edge
generator set `Fin m` (`src`, `tgt : Fin m → V`, and triangle faces as $3$-tuples of signed
oriented edge occurrences `(Fin m × Bool)`). -/
structure PresentationComplex (V : Type u) (m : ℕ) where
  /-- Source vertex of each geometric edge generator. -/
  src : Fin m → V
  /-- Target vertex of each geometric edge generator. -/
  tgt : Fin m → V
  /-- Triangle faces, each given by $3$ signed generator occurrences `(e, forward?)`. -/
  faces : List (Fin 3 → Fin m × Bool)
  /-- Consecutive sides of every triangle close at matching vertices. -/
  closed : ∀ f ∈ faces, ∀ i : Fin 3,
    (let p := f i; if p.2 then tgt p.1 else src p.1) =
    (let q := f (finRotate 3 i); if q.2 then src q.1 else tgt q.1)

/-- Convert a `PresentationComplex V m` into a `TauCeti.PolygonalComplex`. -/
@[expose] def PresentationComplex.toPolygonalComplex {V : Type u} {m : ℕ}
    (P : PresentationComplex V m) : TauCeti.PolygonalComplex.{u, 0, 0} where
  graph :=
    { V := V
      E := Fin m × Bool
      src := fun d ↦ if d.2 then P.src d.1 else P.tgt d.1
      rev := fun d ↦ (d.1, !d.2)
      rev_rev := fun d ↦ by rcases d with ⟨e, _ | _⟩ <;> rfl
      rev_ne := fun d h ↦ by rcases d with ⟨e, _ | _⟩ <;> simp at h }
  Face := Fin P.faces.length
  sides _ := 3
  sides_pos _ := by decide
  side f i := P.faces[f.1] i
  tgt_side f i := by
    have hc := P.closed (P.faces[f.1]) (List.getElem_mem f.2) i
    change (if !(P.faces[f.1] i).2 then P.src (P.faces[f.1] i).1
        else P.tgt (P.faces[f.1] i).1) =
      if (P.faces[f.1] (finRotate 3 i)).2 then P.src (P.faces[f.1] (finRotate 3 i)).1
      else P.tgt (P.faces[f.1] (finRotate 3 i)).1
    cases h2 : (P.faces[f.1] i).2 <;> simp_all

/-- Single-vertex presentation complex specified purely by unsigned generator triples
`Fin 3 → Fin m` (every generator traversed forward, as in §2 `[[1,1,2], ...]` and §4
`[[0,20,10], ...]`). -/
@[expose] def singleVertexPresentation {m : ℕ} (faces : List (Fin 3 → Fin m)) :
    PresentationComplex PUnit m where
  src _ := PUnit.unit
  tgt _ := PUnit.unit
  faces := faces.map (fun f i ↦ (f i, true))
  closed _ _ _ := rfl

/-- Section 2 presentation complex `[[1,1,2], [3,1,4], [2,5,4], [2,6,7], [3,3,8], [6,4,5],
[6,5,8], [7,7,8]]` (with generators `0..7` corresponding to `1..8`). -/
@[expose] def sec2PresentationComplex : PresentationComplex PUnit 8 :=
  singleVertexPresentation
    [ ![0, 0, 1], ![2, 0, 3], ![1, 4, 3], ![1, 5, 6],
      ![2, 2, 7], ![5, 3, 4], ![5, 4, 7], ![6, 6, 7] ]

end Presentation

/-! ### 4. Compact Single-Vertex Möbius–Kantor Wired Complexes (`WiredMK`) -/

section WiredMK

/-- Compact representation of a single-vertex polygonal complex whose link is
`moebiusKantorCyclicGraph`: a fixed-point-free involution `rev` on `Fin 16` pairing the $16$ darts
into $8$ geometric edges, together with $8$ oriented triangle faces `Fin 8 → Fin 3 → Fin 16` whose
$24$ corners partition the $24$ edges of `moebiusKantorCyclicGraph`. -/
structure WiredMK where
  /-- Fixed-point-free involution pairing the $16$ link vertices (darts). -/
  rev : Fin 16 → Fin 16
  /-- Involution property `rev (rev x) = x`. -/
  rev_rev : ∀ x : Fin 16, rev (rev x) = x
  /-- No fixed points `rev x ≠ x`. -/
  rev_ne : ∀ x : Fin 16, rev x ≠ x
  /-- Outgoing dart of side `i : Fin 3` of face `f : Fin 8`. -/
  faces : Fin 8 → Fin 3 → Fin 16
  /-- Every face corner spans an edge of `moebiusKantorCyclicGraph`. -/
  corner_adj : ∀ (f : Fin 8) (i : Fin 3),
    moebiusKantorCyclicGraph.Adj (rev (faces f ((finRotate 3).symm i))) (faces f i)
  /-- The $24$ face corners map injectively (hence bijectively) to link edges. -/
  corner_inj : Function.Injective
    (fun p : Fin 8 × Fin 3 ↦ s(rev (faces p.1 ((finRotate 3).symm p.2)), faces p.1 p.2))

namespace WiredMK

/-- The link edge spanned by corner `(f, i)` of `W : WiredMK`. -/
@[expose] def cornerEdge (W : WiredMK) (p : Fin 8 × Fin 3) : Sym2 (Fin 16) :=
  s(W.rev (W.faces p.1 ((finRotate 3).symm p.2)), W.faces p.1 p.2)

/-- Underlying `TauCeti.PolygonalComplex` of a `WiredMK`. -/
@[expose] def toPolygonalComplex (W : WiredMK) : TauCeti.PolygonalComplex.{0, 0, 0} where
  graph :=
    { V := PUnit
      E := Fin 16
      src _ := PUnit.unit
      rev := W.rev
      rev_rev := W.rev_rev
      rev_ne := W.rev_ne }
  Face := Fin 8
  sides _ := 3
  sides_pos _ := by decide
  side := W.faces
  tgt_side _ _ := rfl

/-- Every `W.toPolygonalComplex` is a triangle complex. -/
theorem isTriangleComplex (W : WiredMK) : IsTriangleComplex W.toPolygonalComplex :=
  fun _ ↦ rfl

/-- Every `W.toPolygonalComplex` has a single vertex. -/
theorem isSingleVertexComplex (W : WiredMK) : IsSingleVertexComplex W.toPolygonalComplex := by
  have : Nonempty W.toPolygonalComplex.graph.V := ⟨PUnit.unit⟩
  have : Subsingleton W.toPolygonalComplex.graph.V :=
    ⟨fun a b ↦ by cases a; cases b; rfl⟩
  rw [isSingleVertexComplex_iff, Nat.card_unique]

/-- Canonical bijection `Fin 8 × Fin 3 ≃ moebiusKantorCyclicGraph.edgeSet` induced by `W`'s
corners. -/
@[expose] noncomputable def cornerEdgeEquiv (W : WiredMK) :
    Fin 8 × Fin 3 ≃ moebiusKantorCyclicGraph.edgeSet := by
  let f : Fin 8 × Fin 3 → moebiusKantorCyclicGraph.edgeSet :=
    fun p ↦ ⟨W.cornerEdge p, W.corner_adj p.1 p.2⟩
  have hinj : Function.Injective f := fun p q h ↦ W.corner_inj (congrArg Subtype.val h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        card_edgeSet_moebiusKantorCyclicGraph]⟩
  exact Equiv.ofBijective f hbij

/-- Canonical Serre-graph isomorphism between `W.toPolygonalComplex.vertexLink ()` and
`moebiusKantorCyclicGraph.toSerreGraph`. -/
@[expose] noncomputable def vertexLinkIso (W : WiredMK) :
    TauCeti.SerreGraph.Iso (W.toPolygonalComplex.vertexLink PUnit.unit)
      moebiusKantorCyclicGraph.toSerreGraph := by
  let toDart (d : (W.toPolygonalComplex.vertexLink PUnit.unit).E) :
      moebiusKantorCyclicGraph.Dart :=
    let c := d.1.1
    let a : Fin 16 := W.faces c.1 c.2
    let b : Fin 16 := W.rev (W.faces c.1 ((finRotate 3).symm c.2))
    have hadj : moebiusKantorCyclicGraph.Adj a b := (W.corner_adj c.1 c.2).symm
    if d.2 then ⟨(a, b), hadj⟩ else ⟨(b, a), hadj.symm⟩
  have hce : ∀ d : (W.toPolygonalComplex.vertexLink PUnit.unit).E,
      s((toDart d).fst, (toDart d).snd) = W.cornerEdge (d.1.1.1, d.1.1.2) := by
    rintro ⟨⟨⟨f, i⟩, hc⟩, b⟩
    cases b <;> dsimp only [toDart]
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; exact Sym2.eq_swap
  have hinj : Function.Injective toDart := by
    rintro ⟨⟨⟨f₁, i₁⟩, hc₁⟩, b₁⟩ ⟨⟨⟨f₂, i₂⟩, hc₂⟩, b₂⟩ h
    have hp : s((toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).fst,
        (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).snd) =
        s((toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).fst,
        (toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).snd) := by
      rw [h]
    have h1 := hce (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)
    have h2 := hce (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)
    change s((toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).fst,
        (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).snd) = _ at h1
    change s((toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).fst,
        (toDart (⟨⟨f₂, i₂⟩, hc₂⟩, b₂)).snd) = _ at h2
    rw [h1, h2] at hp
    have hfi := W.corner_inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfi
    have hb : b₁ = b₂ := by
      by_contra hne
      have hfst : (toDart (⟨⟨f₁, i₁⟩, hc₁⟩, b₁)).fst =
          (toDart (⟨⟨f₁, i₁⟩, hc₂⟩, b₂)).fst := congrArg (fun d ↦ d.1.1) h
      have hadj := (W.corner_adj f₁ i₁).symm
      cases b₁ <;> cases b₂
      · exact hne rfl
      · simp only [toDart, Bool.false_eq_true, ↓reduceIte] at hfst
        exact hadj.ne hfst.symm
      · simp only [toDart, Bool.false_eq_true, ↓reduceIte] at hfst
        exact hadj.ne hfst
      · exact hne rfl
    subst hb
    rfl
  have hsurj : Function.Surjective toDart := by
    intro d
    obtain ⟨⟨f, i⟩, hfi⟩ := W.cornerEdgeEquiv.surjective ⟨s(d.fst, d.snd), d.adj⟩
    have hEq : s(W.rev (W.faces f ((finRotate 3).symm i)), W.faces f i) = s(d.fst, d.snd) :=
      congrArg Subtype.val hfi
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(⟨⟨f, i⟩, rfl⟩, false), ?_⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
    · refine ⟨(⟨⟨f, i⟩, rfl⟩, true), ?_⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h2 h1)
  exact
    { equivV :=
        { toFun := fun e ↦ e.1
          invFun := fun x ↦ ⟨x, rfl⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      equivE := Equiv.ofBijective toDart ⟨hinj, hsurj⟩
      map_src := fun d ↦ by
        rcases d with ⟨⟨⟨f, i⟩, hc⟩, _ | _⟩
        · exact ((W.toPolygonalComplex.vertexLink_src_false ⟨⟨f, i⟩, hc⟩).trans
            (by rw [TauCeti.PolygonalComplex.incoming_def]; rfl)).symm
        · exact ((W.toPolygonalComplex.vertexLink_src_true ⟨⟨f, i⟩, hc⟩).trans
            (by rw [TauCeti.PolygonalComplex.outgoing_def]; rfl)).symm
      map_rev := fun d ↦ by
        rcases d with ⟨⟨⟨f, i⟩, hc⟩, b⟩
        cases b <;> exact SimpleGraph.Dart.ext _ _ rfl }

/-- Every `W : WiredMK` realizes a Möbius–Kantor polygonal complex. -/
theorem isMoebiusKantorComplex (W : WiredMK) : IsMoebiusKantorComplex W.toPolygonalComplex :=
  (isMoebiusKantorComplex_iff_cyclic W.toPolygonalComplex).mpr
    ⟨W.isTriangleComplex, ⟨PUnit.unit⟩, fun _ ↦ ⟨W.vertexLinkIso⟩⟩

/-- Action of `φ ∈ Aut(moebiusKantorCyclicGraph)` on `W : WiredMK` by relabeling vertices of the
link graph. -/
@[expose] def smul (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) (W : WiredMK) :
    WiredMK where
  rev x := φ (W.rev (φ.symm x))
  rev_rev x := by simp [W.rev_rev]
  rev_ne x h := W.rev_ne (φ.symm x) (φ.injective (by simpa using h))
  faces f i := φ (W.faces f i)
  corner_adj f i := by
    rw [φ.symm_apply_apply]
    exact φ.map_adj_iff.mpr (W.corner_adj f i)
  corner_inj p q h := by
    apply W.corner_inj
    have hmap : Sym2.map φ (W.cornerEdge p) = Sym2.map φ (W.cornerEdge q) := by
      simpa [WiredMK.cornerEdge, φ.symm_apply_apply] using h
    exact Sym2.map.injective φ.injective hmap

/-- `W.toPolygonalComplex` is combinatorially isomorphic to `(smul φ W).toPolygonalComplex`. -/
def smulIso (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) (W : WiredMK) :
    PolygonalComplexIso W.toPolygonalComplex (smul φ W).toPolygonalComplex where
  graphIso :=
    { equivV := Equiv.refl PUnit
      equivE := φ.toEquiv
      map_src _ := rfl
      map_rev x := by
        change φ (W.rev x) = φ (W.rev (φ.symm (φ x)))
        exact congrArg (fun z ↦ φ (W.rev z)) (φ.symm_apply_apply x).symm }
  equivF := Equiv.refl (Fin 8)
  orient _ := true
  equivSide _ := Equiv.refl (Fin 3)
  equivSide_step _ _ := rfl
  map_side _ _ := rfl

private lemma fin3_rev_rot (i : Fin 3) :
    ((finRotate 3).symm i).rev = finRotate 3 i.rev := by
  fin_cases i <;> rfl

/-- Reorient the faces of `W : WiredMK` according to `σ : Fin 8 → Bool`. -/
def reorient (W : WiredMK) (σ : Fin 8 → Bool) : WiredMK where
  rev := W.rev
  rev_rev := W.rev_rev
  rev_ne := W.rev_ne
  faces f i := cond (σ f) (W.faces f i) (W.rev (W.faces f i.rev))
  corner_adj f i := by
    cases hσ : σ f
    · simp only [Bool.cond_false, W.rev_rev]
      fin_cases i
      · change moebiusKantorCyclicGraph.Adj (W.faces f 0) (W.rev (W.faces f 2))
        exact (W.corner_adj f 0).symm
      · change moebiusKantorCyclicGraph.Adj (W.faces f 2) (W.rev (W.faces f 1))
        exact (W.corner_adj f 2).symm
      · change moebiusKantorCyclicGraph.Adj (W.faces f 1) (W.rev (W.faces f 0))
        exact (W.corner_adj f 1).symm
    · simp only [Bool.cond_true]
      exact W.corner_adj f i
  corner_inj p q h := by
    rcases p with ⟨f₁, i₁⟩
    rcases q with ⟨f₂, i₂⟩
    let edgeOf (f : Fin 8) (i : Fin 3) : Sym2 (Fin 16) :=
      s(W.rev (cond (σ f) (W.faces f ((finRotate 3).symm i))
          (W.rev (W.faces f ((finRotate 3).symm i).rev))),
        cond (σ f) (W.faces f i) (W.rev (W.faces f i.rev)))
    let idxMap (f : Fin 8) (i : Fin 3) : Fin 3 :=
      if σ f then i else match i with | 0 => 0 | 1 => 2 | 2 => 1
    have hmap : ∀ f i, edgeOf f i = W.cornerEdge (f, idxMap f i) := by
      intro f i
      cases hσ : σ f
      · fin_cases i
        · dsimp only [edgeOf, idxMap]
          simp only [hσ, Bool.cond_false, W.rev_rev, Bool.false_eq_true, ↓reduceIte]
          rw [Sym2.eq_swap]; rfl
        · dsimp only [edgeOf, idxMap]
          simp only [hσ, Bool.cond_false, W.rev_rev, Bool.false_eq_true, ↓reduceIte]
          rw [Sym2.eq_swap]; rfl
        · dsimp only [edgeOf, idxMap]
          simp only [hσ, Bool.cond_false, W.rev_rev, Bool.false_eq_true, ↓reduceIte]
          rw [Sym2.eq_swap]; rfl
      · simp [edgeOf, WiredMK.cornerEdge, idxMap, hσ]
    have heq : W.cornerEdge (f₁, idxMap f₁ i₁) = W.cornerEdge (f₂, idxMap f₂ i₂) := by
      rw [← hmap f₁ i₁, ← hmap f₂ i₂]
      exact h
    have hfj := W.corner_inj heq
    obtain ⟨rfl, hidx⟩ := Prod.mk.inj hfj
    have hi : i₁ = i₂ := by
      dsimp only [idxMap] at hidx
      cases hσ : σ f₁
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hidx
        fin_cases i₁ <;> fin_cases i₂ <;> simp at hidx ⊢
      · simp only [hσ, ↓reduceIte] at hidx
        exact hidx
    subst hi
    rfl

/-- `W.toPolygonalComplex` is combinatorially isomorphic to `(W.reorient σ).toPolygonalComplex`. -/
def reorientIso (W : WiredMK) (σ : Fin 8 → Bool) :
    PolygonalComplexIso W.toPolygonalComplex (W.reorient σ).toPolygonalComplex :=
  reorientPolygonalComplexIso W.toPolygonalComplex σ

private lemma finCongr_symm_finRotate_symm {n : ℕ} (h : n = 3) (i : Fin 3) :
    (finCongr h).symm ((finRotate 3).symm i) = (finRotate n).symm ((finCongr h).symm i) := by
  subst h; rfl

private lemma finCongr_finRotate {n : ℕ} (h : n = 3) (i : Fin n) :
    finCongr h (finRotate n i) = finRotate 3 (finCongr h i) := by
  subst h; rfl

/-- **Reduction theorem**: every single-vertex Möbius–Kantor `TauCeti.PolygonalComplex` is
combinatorially isomorphic to `W.toPolygonalComplex` for some `W : WiredMK`. -/
theorem exists_iso_of_isMoebiusKantorComplex {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    (hMK : IsMoebiusKantorComplex C) (hV : IsSingleVertexComplex C) :
    ∃ W : WiredMK, Nonempty (PolygonalComplexIso C W.toPolygonalComplex) := by
  classical
  obtain ⟨hU⟩ := (isSingleVertexComplex_iff_nonempty_unique C).mp hV
  let v₀ : C.graph.V := hU.default
  obtain ⟨liso⟩ := ((isMoebiusKantorComplex_iff_cyclic C).mp hMK).2.2 v₀
  have hF8 : Nat.card C.Face = 8 := hMK.card_face_of_isSingleVertexComplex hV
  have hFin : Finite C.Face := Nat.finite_of_card_ne_zero (by rw [hF8]; decide)
  let eF : C.Face ≃ Fin 8 := Finite.equivFinOfCardEq hF8
  let eE : C.graph.E ≃ Fin 16 :=
    { toFun := fun e ↦ liso.equivV ⟨e, hU.uniq _⟩
      invFun := fun x ↦ (liso.equivV.symm x).1
      left_inv := fun e ↦ congrArg Subtype.val (liso.equivV.symm_apply_apply ⟨e, hU.uniq _⟩)
      right_inv := fun x ↦ liso.equivV.apply_symm_apply x }
  let eS (f : C.Face) : Fin (C.sides f) ≃ Fin 3 := finCongr (hMK.1 f)
  let revMK (x : Fin 16) : Fin 16 := eE (C.graph.rev (eE.symm x))
  let facesMK (f : Fin 8) (i : Fin 3) : Fin 16 :=
    eE (C.side (eF.symm f) ((eS (eF.symm f)).symm i))
  have hrev_rev : ∀ x, revMK (revMK x) = x := fun x ↦ by
    simp [revMK, eE.symm_apply_apply, C.graph.rev_rev, eE.apply_symm_apply]
  have hrev_ne : ∀ x, revMK x ≠ x := fun x h ↦
    C.graph.rev_ne (eE.symm x) (eE.injective (by simpa [revMK] using h))
  have hsrc_d : ∀ (c : C.Corner),
      (liso.equivE (⟨c, hU.uniq _⟩, false)).fst = eE (C.graph.rev (C.incoming c)) := by
    intro c
    have hd := liso.map_src (⟨c, hU.uniq _⟩, false)
    exact hd.trans (congrArg liso.equivV
      (Subtype.ext (C.vertexLink_src_false ⟨c, hU.uniq _⟩)))
  have htgt_d : ∀ (c : C.Corner),
      (liso.equivE (⟨c, hU.uniq _⟩, false)).snd = eE (C.outgoing c) := by
    intro c
    let d : (C.vertexLink v₀).E := (⟨c, hU.uniq _⟩, false)
    have hdt := liso.map_tgt d
    have ht : ((C.vertexLink v₀).tgt d).1 = C.outgoing c :=
      (congrArg Subtype.val (C.vertexLink_tgt d)).trans
        (C.vertexLink_src_true ⟨c, hU.uniq _⟩)
    exact hdt.trans (congrArg liso.equivV (Subtype.ext ht))
  have hlink_adj : ∀ (c : C.Corner),
      moebiusKantorCyclicGraph.Adj
        (eE (C.graph.rev (C.incoming c))) (eE (C.outgoing c)) := by
    intro c
    have hadj : moebiusKantorCyclicGraph.Adj
        (liso.equivE (⟨c, hU.uniq _⟩, false)).fst
        (liso.equivE (⟨c, hU.uniq _⟩, false)).snd :=
      (liso.equivE (⟨c, hU.uniq _⟩, false)).adj
    rw [hsrc_d c, htgt_d c] at hadj
    exact hadj
  have h1_eq : ∀ (f : Fin 8) (i : Fin 3),
      revMK (facesMK f ((finRotate 3).symm i)) =
        eE (C.graph.rev (C.incoming ⟨eF.symm f, (eS (eF.symm f)).symm i⟩)) := by
    intro f i
    dsimp only [revMK, facesMK]
    rw [eE.symm_apply_apply]
    have hrot : (eS (eF.symm f)).symm ((finRotate 3).symm i) =
        (finRotate (C.sides (eF.symm f))).symm ((eS (eF.symm f)).symm i) :=
      finCongr_symm_finRotate_symm (hMK.1 (eF.symm f)) i
    rw [hrot]
    exact congrArg (fun x ↦ eE (C.graph.rev x))
      (C.incoming_def ⟨eF.symm f, (eS (eF.symm f)).symm i⟩).symm
  have h2_eq : ∀ (f : Fin 8) (i : Fin 3),
      facesMK f i = eE (C.outgoing ⟨eF.symm f, (eS (eF.symm f)).symm i⟩) := by
    intro f i
    exact congrArg eE (C.outgoing_def ⟨eF.symm f, (eS (eF.symm f)).symm i⟩).symm
  have hcorner_adj : ∀ (f : Fin 8) (i : Fin 3),
      moebiusKantorCyclicGraph.Adj
        (revMK (facesMK f ((finRotate 3).symm i))) (facesMK f i) := by
    intro f i
    rw [h1_eq f i, h2_eq f i]
    exact hlink_adj ⟨eF.symm f, (eS (eF.symm f)).symm i⟩
  have hcorner_inj : Function.Injective (fun p : Fin 8 × Fin 3 ↦
      s(revMK (facesMK p.1 ((finRotate 3).symm p.2)), facesMK p.1 p.2)) := by
    rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq
    let c₁ : C.Corner := ⟨eF.symm f₁, (eS (eF.symm f₁)).symm i₁⟩
    let c₂ : C.Corner := ⟨eF.symm f₂, (eS (eF.symm f₂)).symm i₂⟩
    let d₁ : (C.vertexLink v₀).E := (⟨c₁, hU.uniq _⟩, false)
    let d₂ : (C.vertexLink v₀).E := (⟨c₂, hU.uniq _⟩, false)
    have heq_dart : s((liso.equivE d₁).fst, (liso.equivE d₁).snd) =
        s((liso.equivE d₂).fst, (liso.equivE d₂).snd) := by
      rw [hsrc_d c₁, htgt_d c₁, hsrc_d c₂, htgt_d c₂,
        ← h1_eq f₁ i₁, ← h2_eq f₁ i₁, ← h1_eq f₂ i₂, ← h2_eq f₂ i₂]
      exact heq
    rcases Sym2.eq_iff.mp heq_dart with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : liso.equivE d₁ = liso.equivE d₂ :=
        SimpleGraph.Dart.ext _ _ (Prod.ext ha hb)
      have hd := liso.equivE.injective h1
      have hc : (⟨c₁, hU.uniq _⟩ : {c : C.Corner // C.cornerVertex c = v₀}) =
          ⟨c₂, hU.uniq _⟩ := congrArg Prod.fst hd
      have hc' : c₁ = c₂ := congrArg Subtype.val hc
      have hf : f₁ = f₂ := eF.symm.injective (congrArg Sigma.fst hc')
      subst hf
      have hi : i₁ = i₂ := (eS (eF.symm f₁)).symm.injective (by
        have heq_fin : (⟨eF.symm f₁, (eS (eF.symm f₁)).symm i₁⟩ : C.Corner) =
            ⟨eF.symm f₁, (eS (eF.symm f₁)).symm i₂⟩ := hc'
        exact eq_of_heq (Sigma.ext_iff.mp heq_fin).2)
      subst hi; rfl
    · have h2 : liso.equivE d₁ = (liso.equivE d₂).symm :=
        SimpleGraph.Dart.ext _ _ (Prod.ext ha hb)
      have hrev : liso.equivE d₁ = liso.equivE ((C.vertexLink v₀).rev d₂) := by
        rw [liso.map_rev]; exact h2
      have hd := liso.equivE.injective hrev
      have hfalse : false = true := congrArg Prod.snd hd
      exact absurd hfalse (by decide)
  let W : WiredMK :=
    { rev := revMK
      rev_rev := hrev_rev
      rev_ne := hrev_ne
      faces := facesMK
      corner_adj := hcorner_adj
      corner_inj := hcorner_inj }
  refine ⟨W, ⟨?_⟩⟩
  exact
    { graphIso :=
        { equivV :=
            { toFun := fun _ ↦ PUnit.unit
              invFun := fun _ ↦ v₀
              left_inv := fun v ↦ (hU.uniq v).symm
              right_inv := fun _ ↦ rfl }
          equivE := eE
          map_src _ := rfl
          map_rev e := by
            change eE (C.graph.rev e) = W.rev (eE e)
            dsimp only [W, revMK]
            rw [eE.symm_apply_apply] }
      equivF := eF
      orient _ := true
      equivSide := eS
      equivSide_step f i := by
        change eS f (finRotate (C.sides f) i) =
          bif true then finRotate 3 (eS f i) else (finRotate 3).symm (eS f i)
        simp only [Bool.cond_true, eS]
        exact finCongr_finRotate (hMK.1 f) i
      map_side f i := by
        change eE (C.side (eF.symm (eF f)) ((eS (eF.symm (eF f))).symm (eS f i))) =
          eE (C.side f i)
        have hf : eF.symm (eF f) = f := eF.symm_apply_apply f
        revert i
        rw [hf]
        intro i
        rw [(eS f).symm_apply_apply i] }

/-- Any combinatorial isomorphism between `W₁.toPolygonalComplex` and `W₂.toPolygonalComplex`
induces an automorphism `φ = mkAutOfIdx k` of `moebiusKantorCyclicGraph` conjugating `W₁.rev` to
`W₂.rev`. -/
theorem exists_mkAut_conj_rev_of_iso {W₁ W₂ : WiredMK}
    (iso : PolygonalComplexIso W₁.toPolygonalComplex W₂.toPolygonalComplex) :
    ∃ k : Fin 96, ∀ x : Fin 16, mkAutOfIdx k (W₁.rev x) = W₂.rev (mkAutOfIdx k x) := by
  let liso : TauCeti.SerreGraph.Iso moebiusKantorCyclicGraph.toSerreGraph
      moebiusKantorCyclicGraph.toSerreGraph :=
    (WiredMK.vertexLinkIso W₁).symm.trans
      ((iso.vertexLinkIso PUnit.unit).trans (WiredMK.vertexLinkIso W₂))
  let φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph :=
    serreGraphIsoToSimpleGraphIso liso
  obtain ⟨k, hk⟩ := mkAutEquiv.surjective φ
  refine ⟨k, fun x ↦ ?_⟩
  have hφx : ∀ y : Fin 16, mkAutOfIdx k y = iso.graphIso.equivE y := fun y ↦ by
    have h1 : mkAutOfIdx k y = φ y := by rw [← mkAutEquiv_apply, hk]
    rw [h1]
    change liso.equivV y = iso.graphIso.equivE y
    rfl
  rw [hφx, hφx]
  exact iso.graphIso.map_rev x

/-- `W.toPolygonalComplex` admits a positive orientation if and only if there exists
`σ : Fin 8 → Bool` such that no wire of `W.reorient σ` appears both forward `(a, b)` and backward
`(b, a)`. -/
theorem admitsPositiveOrientation_iff (W : WiredMK) :
    AdmitsPositiveOrientation W.toPolygonalComplex ↔
      ∃ σ : Fin 8 → Bool,
        ∀ (f₁ f₂ : Fin 8) (i₁ i₂ : Fin 3),
          W.toPolygonalComplex.orientedSide σ ⟨f₁, i₁⟩ ≠
            W.rev (W.toPolygonalComplex.orientedSide σ ⟨f₂, i₂⟩) := by
  constructor
  · rintro ⟨O, σ, hO, hσ⟩
    refine ⟨σ, fun f₁ f₂ i₁ i₂ heq ↦ ?_⟩
    have hm₁ := hσ ⟨f₁, i₁⟩
    have hm₂ := hσ ⟨f₂, i₂⟩
    rw [heq] at hm₁
    have hnot := (TauCeti.SerreGraph.isOrientation_iff W.toPolygonalComplex.graph O).mp hO
    exact ((hnot (W.toPolygonalComplex.orientedSide σ ⟨f₂, i₂⟩)).mp hm₂) hm₁
  · rintro ⟨σ, hσ⟩
    let S : Set (Fin 16) := {e | ∃ (f : Fin 8) (i : Fin 3),
      W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = e}
    have hne_rev : ∀ e ∈ S, W.rev e ∉ S := by
      rintro e ⟨f₁, i₁, rfl⟩ ⟨f₂, i₂, h₂⟩
      exact hσ f₂ f₁ i₂ i₁ h₂
    let O : Set (Fin 16) :=
      {x : Fin 16 | x ∈ S ∨ (W.rev x ∉ S ∧ x.1 < (W.rev x).1)}
    refine ⟨O, σ, (TauCeti.SerreGraph.isOrientation_iff W.toPolygonalComplex.graph O).mpr ?_,
      fun ⟨f, i⟩ ↦ Or.inl ⟨f, i, rfl⟩⟩
    intro (x : Fin 16)
    change x ∈ O ↔ W.rev x ∉ O
    have hgeom : ∀ y : Fin 16, y.1 ≠ (W.rev y).1 := fun y h ↦
      W.rev_ne y (Fin.ext h.symm)
    constructor
    · rintro (hxS | ⟨hrevS, hlt⟩)
      · rintro (hrS | ⟨hrrev, _⟩)
        · exact hne_rev x hxS hrS
        · rw [W.rev_rev] at hrrev; exact hrrev hxS
      · rintro (hrS | ⟨_, hlt'⟩)
        · exact hrevS hrS
        · rw [W.rev_rev] at hlt'; exact lt_asymm hlt hlt'
    · intro hnot
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · right
        have hrS : W.rev x ∉ S := fun h ↦ hnot (Or.inl h)
        refine ⟨hrS, ?_⟩
        rcases lt_trichotomy x.1 (W.rev x).1 with hlt | heq | hgt
        · exact hlt
        · exact absurd heq (hgeom x)
        · exfalso
          apply hnot
          right
          rw [W.rev_rev]
          exact ⟨hxS, hgt⟩

/-- Decidable finite certificate for `AdmitsPositiveOrientation W.toPolygonalComplex`: checking all
`256` face-sign vectors `Fin 8 → Bool` suffices. -/
@[expose] def hasPositiveOrientationBool (W : WiredMK) : Bool :=
  (List.finRange 256).any fun m ↦
    let σ : Fin 8 → Bool := fun f ↦ (m.1 / 2 ^ f.1) % 2 = 1
    let side (f : Fin 8) (i : Fin 3) : Fin 16 :=
      if σ f then W.faces f i else W.rev (W.faces f i)
    (List.finRange 8).all fun f₁ ↦
      (List.finRange 3).all fun i₁ ↦
        (List.finRange 8).all fun f₂ ↦
          (List.finRange 3).all fun i₂ ↦
            decide (side f₁ i₁ ≠ W.rev (side f₂ i₂))

private lemma bit_sum_lt (n : ℕ) (σ : Fin n → Bool) :
    (∑ g : Fin n, if σ g then 2 ^ g.1 else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have h1 : (if σ 0 then 2 ^ (0 : Fin (n + 1)).1 else 0) ≤ 1 := by
        split_ifs <;> simp
      have h2 : (∑ i : Fin n, if σ i.succ then 2 ^ i.succ.1 else 0) =
          2 * ∑ i : Fin n, if σ i.succ then 2 ^ i.1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp [pow_succ']
      have ih' := ih (fun i ↦ σ i.succ)
      rw [h2, pow_succ']
      omega

private lemma bit_sum8 (σ : Fin 8 → Bool) (f : Fin 8) :
    decide (((∑ g : Fin 8, if σ g then 2 ^ g.1 else 0) / 2 ^ f.1) % 2 = 1) = σ f := by
  have hgen : ∀ (n : ℕ) (τ : Fin n → Bool) (k : Fin n),
      (((∑ g : Fin n, if τ g then 2 ^ g.1 else 0) / 2 ^ k.1) % 2 = 1) ↔ τ k = true := by
    intro n
    induction n with
    | zero => intro τ k; exact Fin.elim0 k
    | succ n ih =>
        intro τ k
        rw [Fin.sum_univ_succ]
        have h2 : (∑ i : Fin n, if τ i.succ then 2 ^ i.succ.1 else 0) =
            2 * ∑ i : Fin n, if τ i.succ then 2 ^ i.1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [pow_succ']
        rw [h2]
        refine Fin.cases ?_ ?_ k
        · simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one]
          cases τ 0 <;> simp
        · intro j
          simp only [Fin.val_succ, pow_succ']
          rw [← Nat.div_div_eq_div_mul]
          have hdiv : ((if τ 0 = true then 2 ^ (0 : Fin (n + 1)).1 else 0) +
              2 * ∑ i : Fin n, if τ i.succ = true then 2 ^ i.1 else 0) / 2 =
              ∑ i : Fin n, if τ i.succ = true then 2 ^ i.1 else 0 := by
            cases τ 0 <;> simp; omega
          rw [hdiv]
          exact ih (fun i ↦ τ i.succ) j
  by_cases h : σ f = true
  · rw [decide_eq_true ((hgen 8 σ f).mpr h), h]
  · have hf : σ f = false := Bool.eq_false_iff.mpr h
    rw [decide_eq_false (mt (hgen 8 σ f).mp h), hf]

/-- Soundness and completeness of the finite $256$-vector positive-orientation check
`hasPositiveOrientationBool`. -/
theorem admitsPositiveOrientation_iff_hasPositiveOrientationBool (W : WiredMK) :
    AdmitsPositiveOrientation W.toPolygonalComplex ↔ W.hasPositiveOrientationBool = true := by
  rw [W.admitsPositiveOrientation_iff]
  unfold hasPositiveOrientationBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨σ, hσ⟩
    let val : ℕ := ∑ f : Fin 8, if σ f then 2 ^ f.1 else 0
    have hval : val < 256 := by simpa [val] using bit_sum_lt 8 σ
    refine ⟨⟨val, hval⟩, List.mem_finRange _, ?_⟩
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    intro f₁ i₁ f₂ i₂
    have hs : ∀ f i, (if (val / 2 ^ f.1) % 2 = 1 then W.faces f i
        else W.rev (W.faces f i)) = W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ := by
      intro f i
      have hbit : decide ((val / 2 ^ f.1) % 2 = 1) = σ f := bit_sum8 σ f
      cases hsf : σ f
      · have hFalse := TauCeti.PolygonalComplex.orientedSide_of_eq_false W.toPolygonalComplex
          (σ := σ) (c := ⟨f, i⟩) hsf
        rw [TauCeti.PolygonalComplex.outgoing_def] at hFalse
        change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.rev (W.faces f i) at hFalse
        rw [hFalse]
        have hne : ¬ ((val / 2 ^ f.1) % 2 = 1) := by
          have : decide ((val / 2 ^ f.1) % 2 = 1) = false := hbit.trans hsf
          exact of_decide_eq_false this
        exact ite_eq_right hne
      · have hTrue := TauCeti.PolygonalComplex.orientedSide_of_eq_true W.toPolygonalComplex
          (σ := σ) (c := ⟨f, i⟩) hsf
        rw [TauCeti.PolygonalComplex.outgoing_def] at hTrue
        change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.faces f i at hTrue
        rw [hTrue]
        have heq : (val / 2 ^ f.1) % 2 = 1 :=
          of_decide_eq_true (hbit.trans hsf)
        exact ite_eq_left heq
    rw [hs f₁ i₁, hs f₂ i₂]
    exact hσ f₁ f₂ i₁ i₂
  · rintro ⟨m, _, hm⟩
    let σ : Fin 8 → Bool := fun f ↦ decide ((m.1 / 2 ^ f.1) % 2 = 1)
    refine ⟨σ, fun f₁ f₂ i₁ i₂ ↦ ?_⟩
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hm
    have hs : ∀ f i, W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ =
        if (m.1 / 2 ^ f.1) % 2 = 1 then W.faces f i else W.rev (W.faces f i) := by
      intro f i
      cases hsf : σ f
      · have hFalse := TauCeti.PolygonalComplex.orientedSide_of_eq_false W.toPolygonalComplex
          (σ := σ) (c := ⟨f, i⟩) hsf
        rw [TauCeti.PolygonalComplex.outgoing_def] at hFalse
        change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.rev (W.faces f i) at hFalse
        rw [hFalse]
        have hne : ¬ ((m.1 / 2 ^ f.1) % 2 = 1) := of_decide_eq_false hsf
        exact (ite_eq_right hne).symm
      · have hTrue := TauCeti.PolygonalComplex.orientedSide_of_eq_true W.toPolygonalComplex
          (σ := σ) (c := ⟨f, i⟩) hsf
        rw [TauCeti.PolygonalComplex.outgoing_def] at hTrue
        change W.toPolygonalComplex.orientedSide σ ⟨f, i⟩ = W.faces f i at hTrue
        rw [hTrue]
        have heq : (m.1 / 2 ^ f.1) % 2 = 1 := of_decide_eq_true hsf
        exact (ite_eq_left heq).symm
    rw [hs f₁ i₁, hs f₂ i₂]
    exact hm f₁ i₁ f₂ i₂

end WiredMK

end WiredMK

section Sec2Example

/-- Section 2 wired complex example, shifted from `1..16` to `Fin 16`, with
wires `(0,1),(2,15),(4,5),(12,3),(14,11),(10,13),(8,7),(6,9)`. -/
@[expose] def sec2WiredMK : WiredMK where
  rev := ![1, 0, 15, 12, 5, 4, 9, 8, 7, 6, 13, 14, 3, 10, 11, 2]
  rev_rev := by decide
  rev_ne := by decide
  faces :=
    ![ ![0, 0, 2], ![4, 0, 12], ![2, 14, 12], ![2, 10, 8],
       ![4, 4, 6], ![10, 12, 14], ![10, 14, 6], ![8, 8, 6] ]
  corner_adj := by decide
  corner_inj := by decide

/-- Explicit isomorphism between the Section 2 wired complex `sec2WiredMK` and the Section 2
presentation complex `sec2PresentationComplex` `[[1,1,2], ..., [7,7,8]]`. -/
def sec2Iso :
    PolygonalComplexIso sec2WiredMK.toPolygonalComplex
      sec2PresentationComplex.toPolygonalComplex where
  graphIso :=
    { equivV := Equiv.refl PUnit
      equivE :=
        { toFun := ![ (0, true), (0, false), (1, true), (3, false),
                      (2, true), (2, false), (7, true), (6, false),
                      (6, true), (7, false), (5, true), (4, false),
                      (3, true), (5, false), (4, true), (1, false) ]
          invFun := fun ⟨e, b⟩ ↦
            if b then ![(0 : Fin 16), 2, 4, 12, 14, 10, 8, 6] e
            else ![(1 : Fin 16), 15, 5, 3, 11, 13, 7, 9] e
          left_inv := fun (x : Fin 16) ↦ by fin_cases x <;> rfl
          right_inv := fun ⟨e, b⟩ ↦ by cases b <;> fin_cases e <;> rfl }
      map_src _ := rfl
      map_rev := fun (x : Fin 16) ↦ by fin_cases x <;> rfl }
  equivF := Equiv.refl (Fin 8)
  orient _ := true
  equivSide _ := Equiv.refl (Fin 3)
  equivSide_step _ _ := rfl
  map_side := fun (f : Fin 8) (i : Fin 3) ↦ by
    change sec2PresentationComplex.toPolygonalComplex.side f i = _
    revert i; fin_cases f <;> intro i <;> fin_cases i <;> rfl

end Sec2Example

end GeneralWired

end Papers.arxiv_2502_16308
