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

public import PaperLib.Combinatorics.PolygonalComplex.Homotopy
public import PaperLib.Combinatorics.PolygonalComplex.Realization.Base
public import PaperLib.Topology.Surface.SimpleEmbedding
public import TauCeti.Combinatorics.PolygonalComplex.Basic

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Link Complexes, Isomorphisms, and Positive Orientation

This module develops combinatorial isomorphisms, prescribed vertex links, and positive
orientations for polygonal complexes in Lean with standard Lean axioms, supporting
`arXiv:2502.16308` on top of the canonical `TauCeti.SerreGraph.Iso` and
`TauCeti.PolygonalComplex.Realization` carriers:

- **Combinatorial isomorphisms, links, and positive orientation**:
  Bridge from `TauCeti.SerreGraph.Iso G₁.toSerreGraph G₂.toSerreGraph` to `SimpleGraph.Iso`
  (`serreGraphIsoToSimpleGraphIso`, inverse to `SimpleGraph.Iso.toSerreGraphIso`); combinatorial
  isomorphisms of polygonal $2$-complexes (`PolygonalComplexIso`) allowing cyclic rotation and
  orientation reversal of each polygonal $2$-cell, with induced vertex-link isomorphisms
  (`vertexLinkIso`) and invariance of Euler characteristic and orientability; triangle-complex,
  single-vertex, prescribed-link (`HasLinkGraph`, `IsPolygonalLComplex`), and positive-orientation
  predicates (`HasAllSidesInOrientation`, `AdmitsPositiveOrientation`), proving that admitting a
  positive orientation is equivalent to being isomorphic to a complex whose faces all have sides
  in a fixed $1$-skeleton orientation (`admitsPositiveOrientation_iff_exists_iso`).

## Main declarations

- `serreGraphIsoToSimpleGraphIso`, `PolygonalComplexIso`, `PolygonalComplexIso.vertexLinkIso`,
  `PolygonalComplexIso.eulerChar_eq`, `PolygonalComplexIso.isOrientable_iff`,
  `IsTriangleComplex`, `IsSingleVertexComplex`, `HasLinkGraph`, `IsPolygonalLComplex`,
  `HasAllSidesInOrientation`, `AdmitsPositiveOrientation`,
  `admitsPositiveOrientation_iff_exists_iso`.

## Source correspondence

Corresponds to the foundational definitions in the introduction (§0, p. 1: single-vertex
complexes, isomorphism of $2$-dimensional CW complexes, positively oriented faces) and §2
(`\label{S - code}`: polygonal $L$-complexes) of `arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_16308

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

/-! ### 1. Serre-Graph and Polygonal-Complex Isomorphisms, Links, and Positive Orientation -/

section SimpleGraphBridge

/-- Extract a `SimpleGraph.Iso` from a Serre-graph isomorphism between `G₁.toSerreGraph` and
`G₂.toSerreGraph`. -/
def serreGraphIsoToSimpleGraphIso {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : TauCeti.SerreGraph.Iso G₁.toSerreGraph G₂.toSerreGraph) : G₁ ≃g G₂ where
  toEquiv := iso.equivV
  map_rel_iff' := by
    intro u v
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · let d : G₂.toSerreGraph.E := (⟨(iso.equivV u, iso.equivV v), h⟩ : G₂.Dart)
      have hs : (iso.equivE.symm d : G₁.Dart).fst = u :=
        (iso.map_src_symm d).trans (iso.equivV.symm_apply_apply u)
      have ht : (iso.equivE.symm d : G₁.Dart).snd = v :=
        (iso.map_tgt_symm d).trans (iso.equivV.symm_apply_apply v)
      have hadj : G₁.Adj (iso.equivE.symm d : G₁.Dart).fst
          (iso.equivE.symm d : G₁.Dart).snd := (iso.equivE.symm d : G₁.Dart).adj
      rwa [hs, ht] at hadj
    · let d : G₁.toSerreGraph.E := (⟨(u, v), h⟩ : G₁.Dart)
      have hs : (iso.equivE d : G₂.Dart).fst = iso.equivV u := iso.map_src d
      have ht : (iso.equivE d : G₂.Dart).snd = iso.equivV v := iso.map_tgt d
      have hadj : G₂.Adj (iso.equivE d : G₂.Dart).fst (iso.equivE d : G₂.Dart).snd :=
        (iso.equivE d : G₂.Dart).adj
      rwa [hs, ht] at hadj

/-- The underlying vertex equivalence of `serreGraphIsoToSimpleGraphIso iso` is `iso.equivV`. -/
@[simp]
theorem serreGraphIsoToSimpleGraphIso_toEquiv {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : TauCeti.SerreGraph.Iso G₁.toSerreGraph G₂.toSerreGraph) :
    (serreGraphIsoToSimpleGraphIso iso).toEquiv = iso.equivV := rfl

/-- Converting a `SimpleGraph.Iso` to a Serre-graph isomorphism and back yields the original
isomorphism. -/
@[simp]
theorem serreGraphIsoToSimpleGraphIso_ofSimpleGraphIso {V₁ : Type u₁} {V₂ : Type u₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    serreGraphIsoToSimpleGraphIso φ.toSerreGraphIso = φ := by
  ext v; rfl

end SimpleGraphBridge

/-- Combinatorial isomorphism between two $2$-dimensional polygonal CW complexes `C₁` and `C₂`,
consisting of a $1$-skeleton isomorphism, a bijection of faces, orientation flags, and side-index
bijections intertwining cyclic rotation with forward or backward rotation and compatible with the
attaching darts. -/
structure PolygonalComplexIso (C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁})
    (C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}) where
  /-- Isomorphism of underlying $1$-skeleton Serre graphs. -/
  graphIso : TauCeti.SerreGraph.Iso C₁.graph C₂.graph
  /-- Bijection of polygonal faces. -/
  equivF : C₁.Face ≃ C₂.Face
  /-- Per-face orientation flag (`true` preserves cyclic order, `false` reverses it). -/
  orient : C₁.Face → Bool
  /-- Bijection between side indices of `f` and `equivF f`. -/
  equivSide : ∀ f : C₁.Face, Fin (C₁.sides f) ≃ Fin (C₂.sides (equivF f))
  /-- Intertwining of `equivSide` with `finRotate` up to `orient f`. -/
  equivSide_step : ∀ (f : C₁.Face) (i : Fin (C₁.sides f)),
    equivSide f (finRotate (C₁.sides f) i) =
      cond (orient f) (finRotate (C₂.sides (equivF f)) (equivSide f i))
        ((finRotate (C₂.sides (equivF f))).symm (equivSide f i))
  /-- Compatibility of face side darts with `graphIso` and `orient`. -/
  map_side : ∀ (f : C₁.Face) (i : Fin (C₁.sides f)),
    C₂.side (equivF f) (equivSide f i) =
      cond (orient f) (graphIso.equivE (C₁.side f i))
        (C₂.graph.rev (graphIso.equivE (C₁.side f i)))

namespace PolygonalComplexIso

section Operations

variable {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
  {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}}
  {C₃ : TauCeti.PolygonalComplex.{u₃, v₃, w₃}}

/-- Isomorphic faces have the same number of sides. -/
theorem sides_eq (iso : PolygonalComplexIso C₁ C₂) (f : C₁.Face) :
    C₂.sides (iso.equivF f) = C₁.sides f := by
  simpa using (Fintype.card_congr (iso.equivSide f)).symm

/-- Action of `equivSide` on the preceding cyclic index `(finRotate _).symm i`. -/
theorem equivSide_prev (iso : PolygonalComplexIso C₁ C₂) (f : C₁.Face)
    (i : Fin (C₁.sides f)) :
    iso.equivSide f ((finRotate (C₁.sides f)).symm i) =
      cond (iso.orient f) ((finRotate (C₂.sides (iso.equivF f))).symm (iso.equivSide f i))
        (finRotate (C₂.sides (iso.equivF f)) (iso.equivSide f i)) := by
  have h := iso.equivSide_step f ((finRotate (C₁.sides f)).symm i)
  rw [(finRotate (C₁.sides f)).apply_symm_apply] at h
  cases ho : iso.orient f <;> simp only [ho, Bool.cond_false, Bool.cond_true] at h ⊢
  · exact (Equiv.symm_apply_eq (finRotate _)).mp h.symm
  · exact (Equiv.symm_apply_eq (finRotate _).symm).mp h.symm

/-- Identity isomorphism of a polygonal complex. -/
def refl (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : PolygonalComplexIso C C where
  graphIso := TauCeti.SerreGraph.Iso.refl C.graph
  equivF := Equiv.refl C.Face
  orient _ := true
  equivSide f := Equiv.refl (Fin (C.sides f))
  equivSide_step _ _ := rfl
  map_side _ _ := rfl

private lemma finCongr_finRotate {n m : ℕ} (h : n = m) (i : Fin n) :
    finCongr h (finRotate n i) = finRotate m (finCongr h i) := by
  subst h; rfl

private lemma symm_equivSide_step_aux (iso : PolygonalComplexIso C₁ C₂) (f₁ : C₁.Face)
    (j : Fin (C₂.sides (iso.equivF f₁))) :
    (iso.equivSide f₁).symm (finRotate (C₂.sides (iso.equivF f₁)) j) =
      cond (iso.orient f₁) (finRotate (C₁.sides f₁) ((iso.equivSide f₁).symm j))
        ((finRotate (C₁.sides f₁)).symm ((iso.equivSide f₁).symm j)) := by
  apply (iso.equivSide f₁).injective
  rw [(iso.equivSide f₁).apply_symm_apply]
  cases ho : iso.orient f₁
  · simp only [Bool.cond_false]
    rw [iso.equivSide_prev, ho, Bool.cond_false, (iso.equivSide f₁).apply_symm_apply]
  · simp only [Bool.cond_true]
    rw [iso.equivSide_step, ho, Bool.cond_true, (iso.equivSide f₁).apply_symm_apply]

private lemma symm_map_side_aux (iso : PolygonalComplexIso C₁ C₂) (f₁ : C₁.Face)
    (j : Fin (C₂.sides (iso.equivF f₁))) :
    C₁.side f₁ ((iso.equivSide f₁).symm j) =
      cond (iso.orient f₁) (iso.graphIso.symm.equivE (C₂.side (iso.equivF f₁) j))
        (C₁.graph.rev (iso.graphIso.symm.equivE (C₂.side (iso.equivF f₁) j))) := by
  have hm := iso.map_side f₁ ((iso.equivSide f₁).symm j)
  rw [(iso.equivSide f₁).apply_symm_apply] at hm
  cases ho : iso.orient f₁
  · simp only [ho, Bool.cond_false] at hm ⊢
    rw [hm, ← iso.graphIso.symm.map_rev, C₂.graph.rev_rev]
    exact (iso.graphIso.equivE.symm_apply_apply _).symm
  · simp only [ho, Bool.cond_true] at hm ⊢
    rw [hm]
    exact (iso.graphIso.equivE.symm_apply_apply _).symm

/-- Inverse of a combinatorial isomorphism of polygonal complexes. -/
def symm (iso : PolygonalComplexIso C₁ C₂) : PolygonalComplexIso C₂ C₁ where
  graphIso := iso.graphIso.symm
  equivF := iso.equivF.symm
  orient f₂ := iso.orient (iso.equivF.symm f₂)
  equivSide f₂ :=
    (finCongr (congrArg C₂.sides (iso.equivF.apply_symm_apply f₂)).symm).trans
      (iso.equivSide (iso.equivF.symm f₂)).symm
  equivSide_step f₂ i := by
    have hF : iso.equivF (iso.equivF.symm f₂) = f₂ := iso.equivF.apply_symm_apply f₂
    dsimp only [Equiv.trans_apply]
    rw [finCongr_finRotate (congrArg C₂.sides hF).symm i]
    exact symm_equivSide_step_aux iso (iso.equivF.symm f₂) _
  map_side f₂ i := by
    have hF : iso.equivF (iso.equivF.symm f₂) = f₂ := iso.equivF.apply_symm_apply f₂
    dsimp only [Equiv.trans_apply]
    refine (symm_map_side_aux iso (iso.equivF.symm f₂) _).trans ?_
    have hside : ∀ (a b : C₂.Face) (hab : a = b) (k : Fin (C₂.sides b)),
        C₂.side a (finCongr (congrArg C₂.sides hab).symm k) = C₂.side b k := by
      rintro a _ rfl k; rfl
    rw [hside _ f₂ hF i]

/-- Composition of two combinatorial isomorphisms of polygonal complexes. -/
def trans (iso₁ : PolygonalComplexIso C₁ C₂) (iso₂ : PolygonalComplexIso C₂ C₃) :
    PolygonalComplexIso C₁ C₃ where
  graphIso := iso₁.graphIso.trans iso₂.graphIso
  equivF := iso₁.equivF.trans iso₂.equivF
  orient f := iso₁.orient f == iso₂.orient (iso₁.equivF f)
  equivSide f := (iso₁.equivSide f).trans (iso₂.equivSide (iso₁.equivF f))
  equivSide_step f i := by
    change (iso₂.equivSide (iso₁.equivF f)) ((iso₁.equivSide f) (finRotate (C₁.sides f) i)) =
      cond (iso₁.orient f == iso₂.orient (iso₁.equivF f))
        (finRotate (C₃.sides (iso₂.equivF (iso₁.equivF f)))
          ((iso₂.equivSide (iso₁.equivF f)) ((iso₁.equivSide f) i)))
        ((finRotate (C₃.sides (iso₂.equivF (iso₁.equivF f)))).symm
          ((iso₂.equivSide (iso₁.equivF f)) ((iso₁.equivSide f) i)))
    rw [iso₁.equivSide_step f i]
    cases h₁ : iso₁.orient f <;> cases h₂ : iso₂.orient (iso₁.equivF f)
    · simpa [h₂] using iso₂.equivSide_prev (iso₁.equivF f) (iso₁.equivSide f i)
    · simpa [h₂] using iso₂.equivSide_prev (iso₁.equivF f) (iso₁.equivSide f i)
    · simpa [h₂] using iso₂.equivSide_step (iso₁.equivF f) (iso₁.equivSide f i)
    · simpa [h₂] using iso₂.equivSide_step (iso₁.equivF f) (iso₁.equivSide f i)
  map_side f i := by
    change C₃.side (iso₂.equivF (iso₁.equivF f))
        ((iso₂.equivSide (iso₁.equivF f)) ((iso₁.equivSide f) i)) =
      cond (iso₁.orient f == iso₂.orient (iso₁.equivF f))
        (iso₂.graphIso.equivE (iso₁.graphIso.equivE (C₁.side f i)))
        (C₃.graph.rev (iso₂.graphIso.equivE (iso₁.graphIso.equivE (C₁.side f i))))
    rw [iso₂.map_side, iso₁.map_side]
    cases h₁ : iso₁.orient f <;> cases h₂ : iso₂.orient (iso₁.equivF f) <;> simp

/-- Induced bijection on corners `Σ f, Fin (sides f)` ignoring orientation reversal of link
darts. -/
def equivCorner (iso : PolygonalComplexIso C₁ C₂) : C₁.Corner ≃ C₂.Corner :=
  Equiv.sigmaCongr iso.equivF iso.equivSide

/-- Evaluation of `iso.equivCorner` on a corner `⟨f, i⟩`. -/
@[simp]
theorem equivCorner_apply (iso : PolygonalComplexIso C₁ C₂) (f : C₁.Face) (i : Fin (C₁.sides f)) :
    iso.equivCorner ⟨f, i⟩ = ⟨iso.equivF f, iso.equivSide f i⟩ := rfl

/-- Forward map on `(Corner × Bool)` underlying the vertex-link Serre-graph isomorphism. -/
def linkCornerDartMap (iso : PolygonalComplexIso C₁ C₂) (d : C₁.Corner × Bool) :
    C₂.Corner × Bool :=
  if iso.orient d.1.1 then
    (⟨iso.equivF d.1.1, iso.equivSide d.1.1 d.1.2⟩, d.2)
  else
    (⟨iso.equivF d.1.1, iso.equivSide d.1.1 ((finRotate (C₁.sides d.1.1)).symm d.1.2)⟩, !d.2)

/-- Inverse map on `(Corner × Bool)` for `linkCornerDartMap`. -/
def linkCornerDartInv (iso : PolygonalComplexIso C₁ C₂) (d : C₂.Corner × Bool) :
    C₁.Corner × Bool :=
  let f₁ := iso.equivF.symm d.1.1
  let j : Fin (C₂.sides (iso.equivF f₁)) :=
    finCongr (congrArg C₂.sides (iso.equivF.apply_symm_apply d.1.1)).symm d.1.2
  let i₀ := (iso.equivSide f₁).symm j
  if iso.orient f₁ then (⟨f₁, i₀⟩, d.2) else (⟨f₁, finRotate (C₁.sides f₁) i₀⟩, !d.2)

private lemma linkCornerDart_aux_left (iso : PolygonalComplexIso C₁ C₂) (f : C₁.Face)
    (k : Fin (C₂.sides (iso.equivF f))) :
    (⟨iso.equivF.symm (iso.equivF f),
      (iso.equivSide (iso.equivF.symm (iso.equivF f))).symm
        (finCongr (congrArg C₂.sides (iso.equivF.apply_symm_apply (iso.equivF f))).symm k)⟩ :
        C₁.Corner) = ⟨f, (iso.equivSide f).symm k⟩ := by
  have hf : iso.equivF.symm (iso.equivF f) = f := iso.equivF.symm_apply_apply f
  have hk : ∀ (g : C₁.Face) (hg : g = f) (k : Fin (C₂.sides (iso.equivF f)))
      (heq : C₂.sides (iso.equivF f) = C₂.sides (iso.equivF g)),
      (⟨g, (iso.equivSide g).symm (finCongr heq k)⟩ : C₁.Corner) =
        ⟨f, (iso.equivSide f).symm k⟩ := by
    rintro _ rfl k heq
    have h0 : heq = rfl := Subsingleton.elim _ _
    subst h0
    rfl
  exact hk _ hf k _

private lemma linkCornerDart_left_inv (iso : PolygonalComplexIso C₁ C₂) (d : C₁.Corner × Bool) :
    linkCornerDartInv iso (linkCornerDartMap iso d) = d := by
  rcases d with ⟨⟨f, i⟩, b⟩
  cases ho : iso.orient f
  · have hm : linkCornerDartMap iso (⟨f, i⟩, b) =
        (⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩, !b) := by
      unfold linkCornerDartMap
      exact ite_eq_right (by simp [ho])
    rw [hm]
    unfold linkCornerDartInv
    dsimp only
    rw [ite_eq_right (by simp [iso.equivF.symm_apply_apply, ho])]
    have hEq := linkCornerDart_aux_left iso f (iso.equivSide f ((finRotate (C₁.sides f)).symm i))
    have hnext := congrArg C₁.nextCorner hEq
    simp only [TauCeti.PolygonalComplex.nextCorner_def, Equiv.symm_apply_apply,
      (finRotate _).apply_symm_apply] at hnext
    exact Prod.ext hnext (Bool.not_not b)
  · have hm : linkCornerDartMap iso (⟨f, i⟩, b) =
        (⟨iso.equivF f, iso.equivSide f i⟩, b) := by
      unfold linkCornerDartMap
      exact ite_eq_left (by simp [ho])
    rw [hm]
    unfold linkCornerDartInv
    dsimp only
    rw [ite_eq_left (by simp [iso.equivF.symm_apply_apply, ho])]
    have hEq := linkCornerDart_aux_left iso f (iso.equivSide f i)
    simp only [Equiv.symm_apply_apply] at hEq
    exact Prod.ext hEq rfl

private lemma linkCornerDart_right_inv (iso : PolygonalComplexIso C₁ C₂) (d : C₂.Corner × Bool) :
    linkCornerDartMap iso (linkCornerDartInv iso d) = d := by
  rcases d with ⟨⟨f₂, j⟩, b⟩
  have hcast : ∀ (f₁ : C₁.Face) (hf : iso.equivF f₁ = f₂) (k : Fin (C₂.sides (iso.equivF f₁))),
      (⟨iso.equivF f₁, k⟩ : C₂.Corner) = ⟨f₂, finCongr (congrArg C₂.sides hf) k⟩ := by
    rintro f₁ rfl k; rfl
  let f₁ := iso.equivF.symm f₂
  have hf₁ : iso.equivF f₁ = f₂ := iso.equivF.apply_symm_apply f₂
  let j' : Fin (C₂.sides (iso.equivF f₁)) := finCongr (congrArg C₂.sides hf₁).symm j
  let i₀ := (iso.equivSide f₁).symm j'
  cases ho : iso.orient f₁
  · have hm : linkCornerDartInv iso (⟨f₂, j⟩, b) = (⟨f₁, finRotate (C₁.sides f₁) i₀⟩, !b) := by
      unfold linkCornerDartInv
      exact ite_eq_right (by simp [f₁, ho])
    rw [hm]
    unfold linkCornerDartMap
    dsimp only
    rw [ite_eq_right (by simp [ho])]
    have hj : (iso.equivSide f₁) ((finRotate (C₁.sides f₁)).symm (finRotate (C₁.sides f₁) i₀)) =
        j' := by
      rw [(finRotate _).symm_apply_apply, (iso.equivSide _).apply_symm_apply]
    refine Prod.ext ?_ (Bool.not_not b)
    rw [hj, hcast f₁ hf₁ j']
    simp [j']
  · have hm : linkCornerDartInv iso (⟨f₂, j⟩, b) = (⟨f₁, i₀⟩, b) := by
      unfold linkCornerDartInv
      exact ite_eq_left (by simp [f₁, ho])
    rw [hm]
    unfold linkCornerDartMap
    dsimp only
    rw [ite_eq_left (by simp [ho])]
    have hj : iso.equivSide f₁ i₀ = j' := (iso.equivSide _).apply_symm_apply j'
    refine Prod.ext ?_ rfl
    rw [hj, hcast f₁ hf₁ j']
    simp [j']

private lemma cornerVertex_linkCornerDartMap (iso : PolygonalComplexIso C₁ C₂)
    (d : C₁.Corner × Bool) :
    C₂.cornerVertex (linkCornerDartMap iso d).1 =
      iso.graphIso.equivV (C₁.cornerVertex d.1) := by
  rcases d with ⟨⟨f, i⟩, b⟩
  unfold linkCornerDartMap
  dsimp only
  cases ho : iso.orient f
  · rw [ite_eq_right (by simp)]
    dsimp only
    rw [← C₂.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
    dsimp only
    rw [iso.map_side, ho, Bool.cond_false, C₂.graph.src_rev, iso.graphIso.map_tgt,
      ← C₁.tgt_incoming ⟨f, i⟩, TauCeti.PolygonalComplex.incoming_def]
  · rw [ite_eq_left (by simp)]
    dsimp only
    rw [← C₂.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
    dsimp only
    rw [iso.map_side, ho, Bool.cond_true, iso.graphIso.map_src,
      ← C₁.src_outgoing ⟨f, i⟩, TauCeti.PolygonalComplex.outgoing_def]

/-- Induced bijection on vertex-link vertices (darts at `v`) from a `PolygonalComplexIso`. -/
def vertexLinkEquivV (iso : PolygonalComplexIso C₁ C₂) (v : C₁.graph.V) :
    (C₁.vertexLink v).V ≃ (C₂.vertexLink (iso.graphIso.equivV v)).V where
  toFun e := ⟨iso.graphIso.equivE e.1, by rw [iso.graphIso.map_src, e.2]⟩
  invFun e := ⟨iso.graphIso.symm.equivE e.1, by
    rw [iso.graphIso.symm.map_src, e.2]
    exact iso.graphIso.equivV.symm_apply_apply v⟩
  left_inv e := Subtype.ext (iso.graphIso.equivE.symm_apply_apply e.1)
  right_inv e := Subtype.ext (iso.graphIso.equivE.apply_symm_apply e.1)

/-- Induced bijection on vertex-link darts (oriented corner germs at `v`). -/
def vertexLinkEquivE (iso : PolygonalComplexIso C₁ C₂) (v : C₁.graph.V) :
    (C₁.vertexLink v).E ≃ (C₂.vertexLink (iso.graphIso.equivV v)).E where
  toFun d :=
    let d' := linkCornerDartMap iso (d.1.1, d.2)
    (⟨d'.1, by rw [cornerVertex_linkCornerDartMap, d.1.2]⟩, d'.2)
  invFun d :=
    let d' := linkCornerDartInv iso (d.1.1, d.2)
    (⟨d'.1, by
      apply iso.graphIso.equivV.injective
      rw [← cornerVertex_linkCornerDartMap iso d', linkCornerDart_right_inv, d.1.2]⟩, d'.2)
  left_inv d := by
    rcases d with ⟨⟨c, hc⟩, b⟩
    have h := linkCornerDart_left_inv iso (c, b)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h)
  right_inv d := by
    rcases d with ⟨⟨c, hc⟩, b⟩
    have h := linkCornerDart_right_inv iso (c, b)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h)

/-- Induced Serre-graph isomorphism on vertex links from a combinatorial isomorphism of polygonal
complexes. -/
def vertexLinkIso (iso : PolygonalComplexIso C₁ C₂) (v : C₁.graph.V) :
    TauCeti.SerreGraph.Iso (C₁.vertexLink v) (C₂.vertexLink (iso.graphIso.equivV v)) where
  equivV := vertexLinkEquivV iso v
  equivE := vertexLinkEquivE iso v
  map_src d := by
    rcases d with ⟨⟨⟨f, i⟩, hc⟩, b⟩
    apply Subtype.ext
    cases ho : iso.orient f <;> cases b
    · have hm : linkCornerDartMap iso (⟨f, i⟩, false) =
          (⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩, true) := by
        unfold linkCornerDartMap; exact ite_eq_right (by simp [ho])
      have hsrc : ((C₂.vertexLink (iso.graphIso.equivV v)).src
          (vertexLinkEquivE iso v (⟨⟨f, i⟩, hc⟩, false))).1 =
          (C₂.cornerEnds ⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩).2 := by
        change (cond (linkCornerDartMap iso (⟨f, i⟩, false)).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, false)).1).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, false)).1).1) = _
        rw [hm]; rfl
      have htrg : (vertexLinkEquivV iso v ((C₁.vertexLink v).src (⟨⟨f, i⟩, hc⟩, false))).1 =
          iso.graphIso.equivE (C₁.cornerEnds ⟨f, i⟩).1 := rfl
      rw [hsrc, htrg, C₂.cornerEnds_snd, C₁.cornerEnds_fst, C₂.outgoing_def, C₁.incoming_def,
        iso.map_side, ho, Bool.cond_false, iso.graphIso.map_rev]
    · have hm : linkCornerDartMap iso (⟨f, i⟩, true) =
          (⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩, false) := by
        unfold linkCornerDartMap; exact ite_eq_right (by simp [ho])
      have hsrc : ((C₂.vertexLink (iso.graphIso.equivV v)).src
          (vertexLinkEquivE iso v (⟨⟨f, i⟩, hc⟩, true))).1 =
          (C₂.cornerEnds ⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩).1 := by
        change (cond (linkCornerDartMap iso (⟨f, i⟩, true)).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, true)).1).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, true)).1).1) = _
        rw [hm]; rfl
      have htrg : (vertexLinkEquivV iso v ((C₁.vertexLink v).src (⟨⟨f, i⟩, hc⟩, true))).1 =
          iso.graphIso.equivE (C₁.cornerEnds ⟨f, i⟩).2 := rfl
      rw [hsrc, htrg, C₂.cornerEnds_fst, C₁.cornerEnds_snd, C₂.incoming_def, C₁.outgoing_def]
      have hprev : (finRotate (C₂.sides (iso.equivF f))).symm
          (iso.equivSide f ((finRotate (C₁.sides f)).symm i)) = iso.equivSide f i := by
        have hs := iso.equivSide_step f ((finRotate (C₁.sides f)).symm i)
        rw [(finRotate (C₁.sides f)).apply_symm_apply, ho, Bool.cond_false] at hs
        exact hs.symm
      rw [hprev, iso.map_side, ho, Bool.cond_false, C₂.graph.rev_rev]
    · have hm : linkCornerDartMap iso (⟨f, i⟩, false) =
          (⟨iso.equivF f, iso.equivSide f i⟩, false) := by
        unfold linkCornerDartMap; exact ite_eq_left (by simp [ho])
      have hsrc : ((C₂.vertexLink (iso.graphIso.equivV v)).src
          (vertexLinkEquivE iso v (⟨⟨f, i⟩, hc⟩, false))).1 =
          (C₂.cornerEnds ⟨iso.equivF f, iso.equivSide f i⟩).1 := by
        change (cond (linkCornerDartMap iso (⟨f, i⟩, false)).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, false)).1).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, false)).1).1) = _
        rw [hm]; rfl
      have htrg : (vertexLinkEquivV iso v ((C₁.vertexLink v).src (⟨⟨f, i⟩, hc⟩, false))).1 =
          iso.graphIso.equivE (C₁.cornerEnds ⟨f, i⟩).1 := rfl
      rw [hsrc, htrg, C₂.cornerEnds_fst, C₁.cornerEnds_fst, C₂.incoming_def, C₁.incoming_def]
      have hprev : (finRotate (C₂.sides (iso.equivF f))).symm (iso.equivSide f i) =
          iso.equivSide f ((finRotate (C₁.sides f)).symm i) := by
        rw [iso.equivSide_prev, ho, Bool.cond_true]
      rw [hprev, iso.map_side, ho, Bool.cond_true, iso.graphIso.map_rev]
    · have hm : linkCornerDartMap iso (⟨f, i⟩, true) =
          (⟨iso.equivF f, iso.equivSide f i⟩, true) := by
        unfold linkCornerDartMap; exact ite_eq_left (by simp [ho])
      have hsrc : ((C₂.vertexLink (iso.graphIso.equivV v)).src
          (vertexLinkEquivE iso v (⟨⟨f, i⟩, hc⟩, true))).1 =
          (C₂.cornerEnds ⟨iso.equivF f, iso.equivSide f i⟩).2 := by
        change (cond (linkCornerDartMap iso (⟨f, i⟩, true)).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, true)).1).2
            (C₂.cornerEnds (linkCornerDartMap iso (⟨f, i⟩, true)).1).1) = _
        rw [hm]; rfl
      have htrg : (vertexLinkEquivV iso v ((C₁.vertexLink v).src (⟨⟨f, i⟩, hc⟩, true))).1 =
          iso.graphIso.equivE (C₁.cornerEnds ⟨f, i⟩).2 := rfl
      rw [hsrc, htrg, C₂.cornerEnds_snd, C₁.cornerEnds_snd, C₂.outgoing_def, C₁.outgoing_def,
        iso.map_side, ho, Bool.cond_true]
  map_rev d := by
    rcases d with ⟨⟨⟨f, i⟩, hc⟩, b⟩
    cases ho : iso.orient f
    · have h1 : linkCornerDartMap iso (⟨f, i⟩, !b) =
          (⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩, !(!b)) := by
        unfold linkCornerDartMap; exact ite_eq_right (by simp [ho])
      have h2 : linkCornerDartMap iso (⟨f, i⟩, b) =
          (⟨iso.equivF f, iso.equivSide f ((finRotate (C₁.sides f)).symm i)⟩, !b) := by
        unfold linkCornerDartMap; exact ite_eq_right (by simp [ho])
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (linkCornerDartMap iso (⟨f, i⟩, !b)).1 = (linkCornerDartMap iso (⟨f, i⟩, b)).1
        rw [h1, h2]
      · change (linkCornerDartMap iso (⟨f, i⟩, !b)).2 = !(linkCornerDartMap iso (⟨f, i⟩, b)).2
        rw [h1, h2]
    · have h1 : linkCornerDartMap iso (⟨f, i⟩, !b) =
          (⟨iso.equivF f, iso.equivSide f i⟩, !b) := by
        unfold linkCornerDartMap; exact ite_eq_left (by simp [ho])
      have h2 : linkCornerDartMap iso (⟨f, i⟩, b) =
          (⟨iso.equivF f, iso.equivSide f i⟩, b) := by
        unfold linkCornerDartMap; exact ite_eq_left (by simp [ho])
      refine Prod.ext (Subtype.ext ?_) ?_
      · change (linkCornerDartMap iso (⟨f, i⟩, !b)).1 = (linkCornerDartMap iso (⟨f, i⟩, b)).1
        rw [h1, h2]
      · change (linkCornerDartMap iso (⟨f, i⟩, !b)).2 = !(linkCornerDartMap iso (⟨f, i⟩, b)).2
        rw [h1, h2]

/-- Isomorphic polygonal complexes have the same Euler characteristic. -/
theorem eulerChar_eq (iso : PolygonalComplexIso C₁ C₂) : C₁.eulerChar = C₂.eulerChar := by
  rw [TauCeti.PolygonalComplex.eulerChar_def, TauCeti.PolygonalComplex.eulerChar_def,
    Nat.card_congr iso.graphIso.equivV, Nat.card_congr iso.graphIso.geomEdgeEquiv,
    Nat.card_congr iso.equivF]

private lemma orientedSide_equivCorner (iso : PolygonalComplexIso C₁ C₂) (σ₂ : C₂.Face → Bool)
    (c : C₁.Corner) :
    C₂.orientedSide σ₂ (iso.equivCorner c) =
      iso.graphIso.equivE (C₁.orientedSide (fun f ↦ σ₂ (iso.equivF f) == iso.orient f) c) := by
  rcases c with ⟨f, i⟩
  cases ho : iso.orient f <;> cases hσ : σ₂ (iso.equivF f)
  · rw [C₂.orientedSide_of_eq_false hσ,
      C₁.orientedSide_of_eq_true (by simp [ho, hσ])]
    simp [TauCeti.PolygonalComplex.outgoing_def, iso.map_side, ho]
  · rw [C₂.orientedSide_of_eq_true hσ,
      C₁.orientedSide_of_eq_false (by simp [ho, hσ])]
    simp [TauCeti.PolygonalComplex.outgoing_def, iso.map_side, ho]
  · rw [C₂.orientedSide_of_eq_false hσ,
      C₁.orientedSide_of_eq_false (by simp [ho, hσ])]
    simp [TauCeti.PolygonalComplex.outgoing_def, iso.map_side, ho]
  · rw [C₂.orientedSide_of_eq_true hσ,
      C₁.orientedSide_of_eq_true (by simp [ho, hσ])]
    simp [TauCeti.PolygonalComplex.outgoing_def, iso.map_side, ho]

private lemma toGeomEdge_outgoing_equivCorner (iso : PolygonalComplexIso C₁ C₂) (c : C₁.Corner) :
    C₂.graph.toGeomEdge (C₂.outgoing (iso.equivCorner c)) =
      iso.graphIso.geomEdgeEquiv (C₁.graph.toGeomEdge (C₁.outgoing c)) := by
  rcases c with ⟨f, i⟩
  simp only [equivCorner_apply, TauCeti.PolygonalComplex.outgoing_def, iso.map_side,
    TauCeti.SerreGraph.Iso.geomEdgeEquiv_toGeomEdge]
  cases iso.orient f <;> simp

private lemma isOrientable_of_iso (iso : PolygonalComplexIso C₁ C₂) (h : C₂.IsOrientable) :
    C₁.IsOrientable := by
  rw [TauCeti.PolygonalComplex.isOrientable_iff] at h ⊢
  obtain ⟨σ₂, hσ₂⟩ := h
  refine ⟨fun f ↦ σ₂ (iso.equivF f) == iso.orient f, fun c c' hne hgeom ↦ ?_⟩
  apply iso.graphIso.equivE.injective
  rw [iso.graphIso.map_rev, ← orientedSide_equivCorner iso σ₂ c',
    ← orientedSide_equivCorner iso σ₂ c]
  refine hσ₂ (iso.equivCorner c) (iso.equivCorner c') (iso.equivCorner.injective.ne hne) ?_
  rw [toGeomEdge_outgoing_equivCorner, toGeomEdge_outgoing_equivCorner, hgeom]

/-- Combinatorial isomorphism of polygonal complexes preserves orientability. -/
theorem isOrientable_iff (iso : PolygonalComplexIso C₁ C₂) :
    C₁.IsOrientable ↔ C₂.IsOrientable :=
  ⟨isOrientable_of_iso iso.symm, isOrientable_of_iso iso⟩

end Operations

end PolygonalComplexIso

/-! #### Prescribed-link, triangle-complex, and positive-orientation predicates -/

/-- A polygonal complex is a *triangle complex* if every face has exactly $3$ sides. -/
def IsTriangleComplex (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : Prop :=
  ∀ f : C.Face, C.sides f = 3

/-- Definitional unfolding of `IsTriangleComplex C`. -/
@[simp]
theorem isTriangleComplex_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    IsTriangleComplex C ↔ ∀ f : C.Face, C.sides f = 3 := Iff.rfl

/-- Combinatorial isomorphism of polygonal complexes preserves `IsTriangleComplex`. -/
theorem PolygonalComplexIso.isTriangleComplex_iff {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}} (iso : PolygonalComplexIso C₁ C₂) :
    IsTriangleComplex C₁ ↔ IsTriangleComplex C₂ :=
  ⟨fun h f₂ ↦ by rw [← iso.symm.sides_eq f₂, h], fun h f₁ ↦ by rw [← iso.sides_eq f₁, h]⟩

/-- A polygonal complex is a *single-vertex complex* if its $1$-skeleton has vertex cardinality
$1$. -/
def IsSingleVertexComplex (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : Prop :=
  Nat.card C.graph.V = 1

/-- Definitional unfolding of `IsSingleVertexComplex C`. -/
@[simp]
theorem isSingleVertexComplex_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    IsSingleVertexComplex C ↔ Nat.card C.graph.V = 1 := Iff.rfl

/-- Having vertex cardinality $1$ is equivalent to `Nonempty (Unique C.graph.V)`. -/
theorem isSingleVertexComplex_iff_nonempty_unique (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    IsSingleVertexComplex C ↔ Nonempty (Unique C.graph.V) := by
  rw [isSingleVertexComplex_iff, Nat.card_eq_one_iff_unique]
  exact ⟨fun ⟨hsub, ⟨v⟩⟩ ↦ ⟨{ default := v, uniq := fun x ↦ hsub.elim x v }⟩,
    fun ⟨hU⟩ ↦ ⟨inferInstance, ⟨hU.default⟩⟩⟩

/-- Combinatorial isomorphism of polygonal complexes preserves `IsSingleVertexComplex`. -/
theorem PolygonalComplexIso.isSingleVertexComplex_iff {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}} (iso : PolygonalComplexIso C₁ C₂) :
    IsSingleVertexComplex C₁ ↔ IsSingleVertexComplex C₂ := by
  rw [Papers.arxiv_2502_16308.isSingleVertexComplex_iff,
    Papers.arxiv_2502_16308.isSingleVertexComplex_iff, Nat.card_congr iso.graphIso.equivV]

/-- Vertex `v` of `C` has link graph isomorphic to the simple graph `G`. -/
def HasLinkGraph (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) (v : C.graph.V) {W : Type u₂}
    (G : SimpleGraph W) : Prop :=
  Nonempty (TauCeti.SerreGraph.Iso (C.vertexLink v) G.toSerreGraph)

/-- Definitional unfolding of `HasLinkGraph C v G`. -/
theorem hasLinkGraph_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) (v : C.graph.V) {W : Type u₂}
    (G : SimpleGraph W) :
    HasLinkGraph C v G ↔ Nonempty (TauCeti.SerreGraph.Iso (C.vertexLink v) G.toSerreGraph) :=
  Iff.rfl

/-- `HasLinkGraph` is invariant under `SimpleGraph.Iso` on the target link graph. -/
theorem HasLinkGraph.congr_right {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} {v : C.graph.V}
    {W₁ : Type u₂} {W₂ : Type u₃} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (h : HasLinkGraph C v G₁) : HasLinkGraph C v G₂ :=
  let ⟨iso⟩ := h
  ⟨iso.trans φ.toSerreGraphIso⟩

/-- `PolygonalComplexIso` preserves prescribed vertex links at corresponding vertices. -/
theorem PolygonalComplexIso.hasLinkGraph_iff {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}} (iso : PolygonalComplexIso C₁ C₂)
    (v : C₁.graph.V) {W : Type u₃} (G : SimpleGraph W) :
    HasLinkGraph C₁ v G ↔ HasLinkGraph C₂ (iso.graphIso.equivV v) G :=
  ⟨fun ⟨l⟩ ↦ ⟨(iso.vertexLinkIso v).symm.trans l⟩, fun ⟨l⟩ ↦ ⟨(iso.vertexLinkIso v).trans l⟩⟩

/-- `C` is a *polygonal $L$-complex* for an indexed family `L` of simple graphs if `C` has at least
one vertex and every vertex link is isomorphic to some member `L i` of the family. -/
def IsPolygonalLComplex (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) {I : Type u₂}
    {W : I → Type u₃} (L : ∀ i : I, SimpleGraph (W i)) : Prop :=
  Nonempty C.graph.V ∧ ∀ v : C.graph.V, ∃ i : I, HasLinkGraph C v (L i)

/-- Definitional unfolding of `IsPolygonalLComplex C L`. -/
theorem isPolygonalLComplex_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) {I : Type u₂}
    {W : I → Type u₃} (L : ∀ i : I, SimpleGraph (W i)) :
    IsPolygonalLComplex C L ↔
      Nonempty C.graph.V ∧ ∀ v : C.graph.V, ∃ i : I, HasLinkGraph C v (L i) := Iff.rfl

/-- Combinatorial isomorphism of polygonal complexes preserves `IsPolygonalLComplex`. -/
theorem PolygonalComplexIso.isPolygonalLComplex_iff {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}} (iso : PolygonalComplexIso C₁ C₂)
    {I : Type u₃} {W : I → Type*} (L : ∀ i : I, SimpleGraph (W i)) :
    IsPolygonalLComplex C₁ L ↔ IsPolygonalLComplex C₂ L := by
  refine ⟨fun ⟨⟨v₀⟩, hL⟩ ↦ ⟨⟨iso.graphIso.equivV v₀⟩, fun v₂ ↦ ?_⟩,
    fun ⟨⟨v₀⟩, hL⟩ ↦ ⟨⟨iso.symm.graphIso.equivV v₀⟩, fun v₁ ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hL (iso.graphIso.equivV.symm v₂)
    refine ⟨i, ?_⟩
    have hEq : iso.graphIso.equivV (iso.graphIso.equivV.symm v₂) = v₂ :=
      iso.graphIso.equivV.apply_symm_apply v₂
    exact hEq ▸ (iso.hasLinkGraph_iff _ (L i)).mp hi
  · obtain ⟨i, hi⟩ := hL (iso.graphIso.equivV v₁)
    exact ⟨i, (iso.hasLinkGraph_iff v₁ (L i)).mpr hi⟩

/-- All recorded face sides of `C` lie in a single orientation `O` of the $1$-skeleton `C.graph`
(without reversing any face). -/
def HasAllSidesInOrientation (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : Prop :=
  ∃ O : Set C.graph.E, C.graph.IsOrientation O ∧ ∀ c : C.Corner, C.outgoing c ∈ O

/-- Definitional unfolding of `HasAllSidesInOrientation C`. -/
theorem hasAllSidesInOrientation_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    HasAllSidesInOrientation C ↔
      ∃ O : Set C.graph.E, C.graph.IsOrientation O ∧ ∀ c : C.Corner, C.outgoing c ∈ O :=
  Iff.rfl

/-- `C` *admits a positive orientation* if there exist an orientation `O` of its $1$-skeleton and a
choice of orientation `σ : C.Face → Bool` on each polygonal $2$-cell such that every oriented side
lies in `O`. -/
def AdmitsPositiveOrientation (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : Prop :=
  ∃ (O : Set C.graph.E) (σ : C.Face → Bool),
    C.graph.IsOrientation O ∧ ∀ c : C.Corner, C.orientedSide σ c ∈ O

/-- Definitional unfolding of `AdmitsPositiveOrientation C`. -/
theorem admitsPositiveOrientation_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    AdmitsPositiveOrientation C ↔
      ∃ (O : Set C.graph.E) (σ : C.Face → Bool),
        C.graph.IsOrientation O ∧ ∀ c : C.Corner, C.orientedSide σ c ∈ O := Iff.rfl

/-- If all recorded sides already lie in a $1$-skeleton orientation, then `C` admits a positive
orientation via the constant `true` face orientation. -/
theorem HasAllSidesInOrientation.admitsPositiveOrientation
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (h : HasAllSidesInOrientation C) :
    AdmitsPositiveOrientation C := by
  obtain ⟨O, hO, hc⟩ := h
  exact ⟨O, fun _ ↦ true, hO, fun c ↦ by simpa using hc c⟩

private lemma admitsPositiveOrientation_of_iso {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}}
    {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}} (iso : PolygonalComplexIso C₁ C₂)
    (h : AdmitsPositiveOrientation C₂) : AdmitsPositiveOrientation C₁ := by
  obtain ⟨O₂, σ₂, hO₂, hσ₂⟩ := h
  refine ⟨iso.graphIso.equivE ⁻¹' O₂, fun f ↦ σ₂ (iso.equivF f) == iso.orient f, ?_, fun c ↦ ?_⟩
  · rw [TauCeti.SerreGraph.isOrientation_iff] at hO₂ ⊢
    intro e
    simpa [Set.mem_preimage, iso.graphIso.map_rev] using hO₂ (iso.graphIso.equivE e)
  · simp only [Set.mem_preimage, ← PolygonalComplexIso.orientedSide_equivCorner iso σ₂ c]
    exact hσ₂ (iso.equivCorner c)

/-- Invariance of `AdmitsPositiveOrientation` under `PolygonalComplexIso`. -/
theorem PolygonalComplexIso.admitsPositiveOrientation_iff
    {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}}
    (iso : PolygonalComplexIso C₁ C₂) :
    AdmitsPositiveOrientation C₁ ↔ AdmitsPositiveOrientation C₂ :=
  ⟨admitsPositiveOrientation_of_iso iso.symm, admitsPositiveOrientation_of_iso iso⟩

private lemma finRotate_rev_finRotate {n : ℕ} (i : Fin n) :
    finRotate n ((finRotate n i).rev) = i.rev := by
  rcases n with _ | m
  · exact i.elim0
  · apply Fin.ext
    by_cases hi : i.val < m
    · have hrot : (finRotate (m + 1) i).val = i.val + 1 := by
        rw [Fin.ext_iff.mp (finRotate_of_lt hi)]
      have hrev : ((finRotate (m + 1) i).rev).val = m - (i.val + 1) := by
        rw [Fin.val_rev, hrot]
        omega
      have hlt : ((finRotate (m + 1) i).rev).val < m := by omega
      have hrot2 : (finRotate (m + 1) ((finRotate (m + 1) i).rev)).val =
          ((finRotate (m + 1) i).rev).val + 1 := by
        have hx : (finRotate (m + 1) i).rev = ⟨((finRotate (m + 1) i).rev).val, by omega⟩ := rfl
        rw [hx, Fin.ext_iff.mp (finRotate_of_lt hlt)]
      rw [hrot2, hrev, Fin.val_rev]
      omega
    · have hilast : i = Fin.last m := Fin.ext (by simp; omega)
      subst hilast
      rw [finRotate_last, Fin.rev_zero, Fin.rev_last, finRotate_last, Fin.val_zero]

/-- Reorient the faces of `C` according to `σ : C.Face → Bool`, reversing the cyclic order and
attaching darts of every face with `σ f = false`. -/
def reorientPolygonalComplex (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) (σ : C.Face → Bool) :
    TauCeti.PolygonalComplex.{u₁, v₁, w₁} where
  graph := C.graph
  Face := C.Face
  sides := C.sides
  sides_pos := C.sides_pos
  side f i := cond (σ f) (C.side f i) (C.graph.rev (C.side f i.rev))
  tgt_side f i := by
    cases hσ : σ f
    · simp only [Bool.cond_false, C.graph.tgt_rev, C.graph.src_rev]
      have ht := C.tgt_side f (finRotate (C.sides f) i).rev
      rw [finRotate_rev_finRotate] at ht
      exact ht.symm
    · simp only [Bool.cond_true]
      exact C.tgt_side f i

/-- Canonical combinatorial isomorphism between `C` and `reorientPolygonalComplex C σ`. -/
def reorientPolygonalComplexIso (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) (σ : C.Face → Bool) :
    PolygonalComplexIso C (reorientPolygonalComplex C σ) where
  graphIso := TauCeti.SerreGraph.Iso.refl C.graph
  equivF := Equiv.refl C.Face
  orient := σ
  equivSide f := if σ f then Equiv.refl (Fin (C.sides f)) else Fin.revPerm
  equivSide_step f i := by
    cases hσ : σ f
    · change Fin.revPerm (finRotate (C.sides f) i) =
        (finRotate (C.sides f)).symm (Fin.revPerm i)
      simp only [Fin.revPerm_apply]
      exact (finRotate (C.sides f)).eq_symm_apply.mpr (finRotate_rev_finRotate i)
    · change Equiv.refl (Fin (C.sides f)) (finRotate (C.sides f) i) =
        finRotate (C.sides f) (Equiv.refl (Fin (C.sides f)) i)
      rfl
  map_side f i := by
    cases hσ : σ f
    · change cond (σ f) (C.side f i.rev) (C.graph.rev (C.side f i.rev.rev)) =
        C.graph.rev (C.side f i)
      simp [hσ]
    · change cond (σ f) (C.side f i) (C.graph.rev (C.side f i.rev)) = C.side f i
      simp [hσ]

/-- `C` admits a positive orientation if and only if `C` is combinatorially isomorphic to a
polygonal complex all of whose recorded face sides lie in an orientation of its $1$-skeleton. -/
theorem admitsPositiveOrientation_iff_exists_iso (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    AdmitsPositiveOrientation C ↔
      ∃ C' : TauCeti.PolygonalComplex.{u₁, v₁, w₁},
        Nonempty (PolygonalComplexIso C C') ∧ HasAllSidesInOrientation C' := by
  refine ⟨fun ⟨O, σ, hO, hσ⟩ ↦ ⟨reorientPolygonalComplex C σ, ⟨reorientPolygonalComplexIso C σ⟩,
    O, hO, fun ⟨f, i⟩ ↦ ?_⟩, fun ⟨C', ⟨iso⟩, hC'⟩ ↦
    (iso.admitsPositiveOrientation_iff).mpr hC'.admitsPositiveOrientation⟩
  rw [TauCeti.PolygonalComplex.outgoing_def]
  change (reorientPolygonalComplex C σ).side f i ∈ O
  cases h : σ f
  · simpa [reorientPolygonalComplex, h, TauCeti.PolygonalComplex.outgoing_def] using hσ ⟨f, i.rev⟩
  · simpa [reorientPolygonalComplex, h, TauCeti.PolygonalComplex.outgoing_def] using hσ ⟨f, i⟩

end Papers.arxiv_2502_16308
