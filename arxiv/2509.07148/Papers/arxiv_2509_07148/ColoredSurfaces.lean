module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Papers.arxiv_2509_07148.CheckerSurfaces
public import Papers.arxiv_2509_07148.CycleCorrespondence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Group

/-!
# Chamber-Colored Checker Triangulated Surfaces

This module formalizes Section 8 ("Coloring chambers") of Yury A. Neretin, *On algebras of
conjugacy classes of symmetric groups with respect to Young subgroups* (`arXiv:2509.07148v1`),
including unlabeled colored checker surfaces `\kop_{\{m_j\}}[\lambda,\mu,\nu]`, color-preserving
chamber labelings, the repaired orbit-stabilizer formula Eq. `\eqref{eq:1}` with factor `#Y`,
and repaired Observation 4 (`\label{obs:last-correspondence}`). Arbitrary `{1, ..., N}` chamber
labelings and verbatim Eq. `\eqref{eq:1}` with factor `N!` are formalized in
`Papers.«arxiv-2509.07148».ArbitraryLabelings`.

## Main declarations

- `ColoredCheckerSurface`, `ColoredCheckerSurface.Iso`, `ColoredCheckerSurface.Aut`:
  chamber-colored checker triangulated surfaces and their color-preserving automorphisms.
- `UnlabeledColoredSurface`, `ColoredSurfaceWithProfile`: isomorphism classes `\kop_{\{m_j\}}` and
  profile-constrained classes `\kop_{\{m_j\}}[\lambda,\mu,\nu]`.
- `ColorLabeledSurface`, `ColorLabeledSurfaceQuot`, `ColorLabeledSurfaceWithProfile`:
  color-preservingly labeled colored checker surfaces.
- `observation4_colorLabeled_equiv_triples`: repaired Observation 4
  (`\label{obs:last-correspondence}`).
- `card_colorLabeled_fiber_mul_autCard`, `card_colorLabeledSurfaceWithProfile_eq_sum`:
  color-preserving orbit-stabilizer sum formula with factor `#Y = ∏ j, m_j!`.

## Source correspondence

- Section 8 ("Coloring chambers"): `ColoredCheckerSurface`, `UnlabeledColoredSurface`,
  `ColoredSurfaceWithProfile`.
- Section 8, Eq. `\eqref{eq:1}` (repaired for color-preserving labelings):
  `card_colorLabeledSurfaceWithProfile_eq_sum`.
- Section 8, Observation 4 (`\label{obs:last-correspondence}`, repaired):
  `observation4_colorLabeled_equiv_triples`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07148

open Equiv Equiv.Perm Finset

/-! ### Chamber-colored checker triangulated surfaces and their invariants -/

/-- A checker triangulated surface whose chambers are colored by a palette `ι`. -/
structure ColoredCheckerSurface (ι : Type*) where
  /-- The underlying checker triangulated surface. -/
  surface : CheckerSurface
  /-- Color assigned to each quadrilateral chamber. -/
  chamberColor : surface.Chamber → ι

namespace ColoredCheckerSurface

/-- The `nearIR-farUV` neck mess obtained by reading chamber colors along the two-step
`nearIR-farUV` vertex cycle permutation `nearIRFarUVCycleStep` (`nearIRAdj ∘ farUVAdj` on
`minus`-triangles, counterclockwise in `checker.6`). -/
noncomputable def nearIRFarUVNeckMess {ι : Type*} (H : ColoredCheckerSurface ι) : NeckMess ι :=
  permNeckMess H.chamberColor H.surface.nearIRFarUVCycleStep

/-- The `midIR-farUV` neck mess obtained by reading chamber colors along the two-step `midIR-farUV`
vertex cycle permutation `midIRFarUVCycleStep` (`midIRAdj ∘ farUVAdj` on `plus`-triangles, labeled
clockwise in Section 7 prose; see `README.md#formalization-notes` §3). -/
noncomputable def midIRFarUVNeckMess {ι : Type*} (H : ColoredCheckerSurface ι) : NeckMess ι :=
  permNeckMess H.chamberColor H.surface.midIRFarUVCycleStep

/-- The `plus nearIR-midIR` neck mess obtained by reading chamber colors along the two-step
`nearIR-midIR` vertex cycle permutation `nearIRMidIRPlusCycleStep` (`midIRAdj ∘ nearIRAdj` on
`plus`-triangles, labeled counterclockwise in Section 7 prose; see `README.md#formalization-notes`
§3). -/
noncomputable def nearIRMidIRPlusNeckMess {ι : Type*} (H : ColoredCheckerSurface ι) :
    NeckMess ι :=
  permNeckMess H.chamberColor H.surface.nearIRMidIRPlusCycleStep

/-- Isomorphism class of the `nearIR-farUV` neck mess of `H`. -/
noncomputable def nearIRFarUVClass {ι : Type*} (H : ColoredCheckerSurface ι) : NeckMessClass ι :=
  NeckMessClass.mk H.nearIRFarUVNeckMess

/-- Isomorphism class of the `midIR-farUV` neck mess of `H`. -/
noncomputable def midIRFarUVClass {ι : Type*} (H : ColoredCheckerSurface ι) : NeckMessClass ι :=
  NeckMessClass.mk H.midIRFarUVNeckMess

/-- Isomorphism class of the `plus nearIR-midIR` neck mess of `H`. -/
noncomputable def nearIRMidIRPlusClass {ι : Type*} (H : ColoredCheckerSurface ι) :
    NeckMessClass ι :=
  NeckMessClass.mk H.nearIRMidIRPlusNeckMess

/-- A color-preserving combinatorial isomorphism between two colored checker surfaces. -/
@[ext]
structure Iso {ι : Type*} (H₁ H₂ : ColoredCheckerSurface ι) : Type where
  /-- Isomorphism of the underlying checker surfaces. -/
  toIso : H₁.surface.Iso H₂.surface
  /-- Preservation of chamber colors. -/
  map_chamberColor : ∀ c, H₂.chamberColor (toIso.toEquiv c) = H₁.chamberColor c

namespace Iso

/-- Identity isomorphism of a colored checker surface. -/
def refl {ι : Type*} (H : ColoredCheckerSurface ι) : H.Iso H where
  toIso := CheckerSurface.Iso.refl H.surface
  map_chamberColor _ := rfl

@[simp]
theorem refl_toIso {ι : Type*} (H : ColoredCheckerSurface ι) :
    (refl H).toIso = CheckerSurface.Iso.refl H.surface := by
  rfl

/-- Inverse of a colored checker surface isomorphism. -/
def symm {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (f : H₁.Iso H₂) : H₂.Iso H₁ where
  toIso := f.toIso.symm
  map_chamberColor c := by
    have h := f.map_chamberColor (f.toIso.toEquiv.symm c)
    simpa only [CheckerSurface.Iso.symm_toEquiv, Equiv.apply_symm_apply] using h.symm

@[simp]
theorem symm_toIso {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (f : H₁.Iso H₂) :
    f.symm.toIso = f.toIso.symm := by
  rfl

/-- Composition of colored checker surface isomorphisms (`f` followed by `g`). -/
def trans {ι : Type*} {H₁ H₂ H₃ : ColoredCheckerSurface ι}
    (f : H₁.Iso H₂) (g : H₂.Iso H₃) : H₁.Iso H₃ where
  toIso := f.toIso.trans g.toIso
  map_chamberColor c := by
    simp [g.map_chamberColor, f.map_chamberColor]

@[simp]
theorem trans_toIso {ι : Type*} {H₁ H₂ H₃ : ColoredCheckerSurface ι}
    (f : H₁.Iso H₂) (g : H₂.Iso H₃) :
    (f.trans g).toIso = f.toIso.trans g.toIso := by
  rfl

instance instDecidableEq {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} :
    DecidableEq (H₁.Iso H₂) :=
  fun f g =>
    if h : f.toIso = g.toIso then
      isTrue (Iso.ext h)
    else
      isFalse (fun hfg => h (congrArg Iso.toIso hfg))

noncomputable instance instFintype {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} :
    Fintype (H₁.Iso H₂) :=
  Fintype.ofInjective Iso.toIso fun _ _ h => Iso.ext h

/-- Isomorphic colored checker surfaces have identical chamber color multiplicities. -/
theorem colorMult_eq {ι : Type*} [DecidableEq ι] {H₁ H₂ : ColoredCheckerSurface ι}
    (f : H₁.Iso H₂) (j : ι) :
    colorMult H₁.chamberColor j = colorMult H₂.chamberColor j := by
  rw [colorMult_def, colorMult_def]
  refine Finset.card_bij (fun c _ => f.toIso.toEquiv c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [f.map_chamberColor, hc]
  · intro c₁ _ c₂ _ h
    exact f.toIso.toEquiv.injective h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨f.toIso.toEquiv.symm c, ?_, f.toIso.toEquiv.apply_symm_apply c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← f.map_chamberColor, f.toIso.toEquiv.apply_symm_apply, hc]

/-- Isomorphic colored checker surfaces have identical `nearIR-farUV` neck mess classes. -/
theorem nearIRFarUVClass_eq {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (f : H₁.Iso H₂) :
    H₁.nearIRFarUVClass = H₂.nearIRFarUVClass := by
  rw [nearIRFarUVClass, nearIRFarUVClass, NeckMessClass.mk_eq_mk_iff]
  exact ⟨permNeckMessIsoOfEquiv f.toIso.toEquiv f.map_chamberColor f.toIso.map_nearGluing⟩

/-- Isomorphic colored checker surfaces have identical `midIR-farUV` neck mess classes. -/
theorem midIRFarUVClass_eq {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (f : H₁.Iso H₂) :
    H₁.midIRFarUVClass = H₂.midIRFarUVClass := by
  rw [midIRFarUVClass, midIRFarUVClass, NeckMessClass.mk_eq_mk_iff]
  exact ⟨permNeckMessIsoOfEquiv f.toIso.toEquiv f.map_chamberColor f.toIso.map_midGluing⟩

/-- Isomorphic colored checker surfaces have identical `plus nearIR-midIR` neck mess classes. -/
theorem nearIRMidIRPlusClass_eq {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (f : H₁.Iso H₂) :
    H₁.nearIRMidIRPlusClass = H₂.nearIRMidIRPlusClass := by
  rw [nearIRMidIRPlusClass, nearIRMidIRPlusClass, NeckMessClass.mk_eq_mk_iff]
  refine ⟨permNeckMessIsoOfEquiv f.toIso.toEquiv f.map_chamberColor fun c => ?_⟩
  change f.toIso.toEquiv (H₁.surface.midGluing (H₁.surface.nearGluing c)) =
    H₂.surface.midGluing (H₂.surface.nearGluing (f.toIso.toEquiv c))
  rw [f.toIso.map_midGluing, f.toIso.map_nearGluing]

end Iso

/-- The color-preserving automorphism group `Aut(H)` of a colored checker surface `H`. -/
abbrev Aut {ι : Type*} (H : ColoredCheckerSurface ι) : Type :=
  H.Iso H

instance instGroupAut {ι : Type*} (H : ColoredCheckerSurface ι) : Group (Aut H) where
  one := Iso.refl H
  mul f g := g.trans f
  inv := Iso.symm
  mul_assoc _ _ _ := Iso.ext (CheckerSurface.Iso.ext (Equiv.trans_assoc _ _ _))
  one_mul _ := Iso.ext (CheckerSurface.Iso.ext (Equiv.trans_refl _))
  mul_one _ := Iso.ext (CheckerSurface.Iso.ext (Equiv.refl_trans _))
  inv_mul_cancel _ := Iso.ext (CheckerSurface.Iso.ext (Equiv.symm_trans_self _))

/-- Conjugation along `e : H₁.Iso H₂` yields a group isomorphism `Aut H₁ ≃* Aut H₂`. -/
def Aut.mulEquivOfIso {ι : Type*} {H₁ H₂ : ColoredCheckerSurface ι} (e : H₁.Iso H₂) :
    Aut H₁ ≃* Aut H₂ where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := Iso.ext (CheckerSurface.Iso.ext (Equiv.ext fun c => by
    change e.toIso.toEquiv.symm (e.toIso.toEquiv (f.toIso.toEquiv
      (e.toIso.toEquiv.symm (e.toIso.toEquiv c)))) = f.toIso.toEquiv c
    simp))
  right_inv g := Iso.ext (CheckerSurface.Iso.ext (Equiv.ext fun c => by
    change e.toIso.toEquiv (e.toIso.toEquiv.symm (g.toIso.toEquiv
      (e.toIso.toEquiv (e.toIso.toEquiv.symm c)))) = g.toIso.toEquiv c
    simp))
  map_mul' f g := Iso.ext (CheckerSurface.Iso.ext (Equiv.ext fun c => by
    change e.toIso.toEquiv (f.toIso.toEquiv (g.toIso.toEquiv (e.toIso.toEquiv.symm c))) =
      e.toIso.toEquiv (f.toIso.toEquiv (e.toIso.toEquiv.symm (e.toIso.toEquiv
        (g.toIso.toEquiv (e.toIso.toEquiv.symm c)))))
    simp))

/-- Setoid of color-preserving combinatorial isomorphism on colored checker surfaces with chamber
color multiplicities `m : ι → ℕ`. -/
def isoSetoid {ι : Type*} [DecidableEq ι] (m : ι → ℕ) :
    Setoid { H : ColoredCheckerSurface ι // colorMult H.chamberColor = m } where
  r H₁ H₂ := Nonempty (H₁.1.Iso H₂.1)
  iseqv :=
    ⟨fun H => ⟨Iso.refl H.1⟩,
      fun ⟨f⟩ => ⟨f.symm⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end ColoredCheckerSurface

/-! ### Unlabeled colored surfaces `\kop_{\{m_j\}}` and `\kop_{\{m_j\}}[\lambda,\mu,\nu]` -/

/-- The set `\kop_{\{m_j\}}` of chamber-colored checker triangulated surfaces with chamber color
multiplicities `m : ι → ℕ`, up to color-preserving combinatorial isomorphism. -/
abbrev UnlabeledColoredSurface {ι : Type*} [DecidableEq ι] (m : ι → ℕ) :=
  Quotient (ColoredCheckerSurface.isoSetoid m)

namespace UnlabeledColoredSurface

/-- Quotient projection sending a colored checker surface with multiplicities `m` to its
isomorphism class in `\kop_{\{m_j\}}`. -/
def mk {ι : Type*} [DecidableEq ι] {m : ι → ℕ} (H : ColoredCheckerSurface ι)
    (hm : colorMult H.chamberColor = m) : UnlabeledColoredSurface m :=
  Quotient.mk (ColoredCheckerSurface.isoSetoid m) ⟨H, hm⟩

/-- The `nearIR-farUV` neck mess class of an unlabeled colored checker surface. -/
noncomputable def nearIRFarUVClass {ι : Type*} [DecidableEq ι] {m : ι → ℕ} :
    UnlabeledColoredSurface m → NeckMessClass ι :=
  Quotient.lift (fun H => H.1.nearIRFarUVClass) fun _ _ ⟨f⟩ => f.nearIRFarUVClass_eq

/-- The `midIR-farUV` neck mess class of an unlabeled colored checker surface. -/
noncomputable def midIRFarUVClass {ι : Type*} [DecidableEq ι] {m : ι → ℕ} :
    UnlabeledColoredSurface m → NeckMessClass ι :=
  Quotient.lift (fun H => H.1.midIRFarUVClass) fun _ _ ⟨f⟩ => f.midIRFarUVClass_eq

/-- The `plus nearIR-midIR` neck mess class of an unlabeled colored checker surface. -/
noncomputable def nearIRMidIRPlusClass {ι : Type*} [DecidableEq ι] {m : ι → ℕ} :
    UnlabeledColoredSurface m → NeckMessClass ι :=
  Quotient.lift (fun H => H.1.nearIRMidIRPlusClass) fun _ _ ⟨f⟩ => f.nearIRMidIRPlusClass_eq

/-- The automorphism group order `#Aut(H°)` of an unlabeled colored checker surface. -/
noncomputable def autCard {ι : Type*} [DecidableEq ι] {m : ι → ℕ} :
    UnlabeledColoredSurface m → ℕ :=
  Quotient.lift (fun H => Nat.card (ColoredCheckerSurface.Aut H.1)) fun _ _ ⟨f⟩ =>
    Nat.card_congr (ColoredCheckerSurface.Aut.mulEquivOfIso f).toEquiv

@[simp]
theorem nearIRFarUVClass_mk {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (H : ColoredCheckerSurface ι) (hm : colorMult H.chamberColor = m) :
    (mk H hm).nearIRFarUVClass = H.nearIRFarUVClass :=
  rfl

@[simp]
theorem midIRFarUVClass_mk {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (H : ColoredCheckerSurface ι) (hm : colorMult H.chamberColor = m) :
    (mk H hm).midIRFarUVClass = H.midIRFarUVClass :=
  rfl

@[simp]
theorem nearIRMidIRPlusClass_mk {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (H : ColoredCheckerSurface ι) (hm : colorMult H.chamberColor = m) :
    (mk H hm).nearIRMidIRPlusClass = H.nearIRMidIRPlusClass :=
  rfl

@[simp]
theorem autCard_mk {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (H : ColoredCheckerSurface ι) (hm : colorMult H.chamberColor = m) :
    (mk H hm).autCard = Nat.card (ColoredCheckerSurface.Aut H) :=
  rfl

/-- Every unlabeled colored checker surface has at least one automorphism (the identity). -/
theorem autCard_pos {ι : Type*} [DecidableEq ι] {m : ι → ℕ} (H : UnlabeledColoredSurface m) :
    0 < H.autCard :=
  Quotient.inductionOn H fun _ => Nat.card_pos

/-- Equivalence on `UnlabeledColoredSurface m` is witnessed by a color-preserving isomorphism. -/
theorem mk_eq_mk_iff {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (H₁ H₂ : ColoredCheckerSurface ι) (hm₁ : colorMult H₁.chamberColor = m)
    (hm₂ : colorMult H₂.chamberColor = m) :
    mk H₁ hm₁ = mk H₂ hm₂ ↔ Nonempty (H₁.Iso H₂) :=
  Quotient.eq'

end UnlabeledColoredSurface

/-- The set `\kop_{\{m_j\}}[\lambda, \mu, \nu]` of unlabeled colored checker triangulated surfaces
whose `nearIR-farUV`, `midIR-farUV`, and `plus nearIR-midIR` neck messes are respectively `lam`,
`mu`, and `nu`. -/
abbrev ColoredSurfaceWithProfile {ι : Type*} [DecidableEq ι] (m : ι → ℕ)
    (lam mu nu : NeckMessClass ι) :=
  { H : UnlabeledColoredSurface m //
      H.nearIRFarUVClass = lam ∧ H.midIRFarUVClass = mu ∧ H.nearIRMidIRPlusClass = nu }

/-! ### Color-preserving labelings, Observation 4, and repaired Eq. `\eqref{eq:1}` -/

section ColorLabeled

variable {Ω ι : Type*}

/-- A colored checker surface equipped with a color-preserving bijection from its chambers onto
`(Ω, color)`. -/
structure ColorLabeledSurface (color : Ω → ι) where
  /-- The underlying chamber-colored checker surface. -/
  colored : ColoredCheckerSurface ι
  /-- Bijection enumerating the chambers by `Ω`. -/
  label : colored.surface.Chamber ≃ Ω
  /-- Preservation of colors under `label`. -/
  map_color : ∀ c, color (label c) = colored.chamberColor c

namespace ColorLabeledSurface

/-- A label-preserving isomorphism between two color-preservingly labeled surfaces. -/
@[ext]
structure LabeledIso {color : Ω → ι} (L₁ L₂ : ColorLabeledSurface color) : Type where
  /-- Isomorphism of the underlying colored surfaces. -/
  toIso : L₁.colored.Iso L₂.colored
  /-- Compatibility with the chamber labelings. -/
  map_label : ∀ c, L₂.label (toIso.toIso.toEquiv c) = L₁.label c

namespace LabeledIso

/-- Identity labeled isomorphism. -/
def refl {color : Ω → ι} (L : ColorLabeledSurface color) : L.LabeledIso L where
  toIso := ColoredCheckerSurface.Iso.refl L.colored
  map_label _ := rfl

/-- Inverse labeled isomorphism. -/
def symm {color : Ω → ι} {L₁ L₂ : ColorLabeledSurface color} (f : L₁.LabeledIso L₂) :
    L₂.LabeledIso L₁ where
  toIso := f.toIso.symm
  map_label c := by
    have h := f.map_label (f.toIso.toIso.toEquiv.symm c)
    simpa only [ColoredCheckerSurface.Iso.symm, CheckerSurface.Iso.symm_toEquiv,
      Equiv.apply_symm_apply] using h.symm

/-- Composition of labeled isomorphisms. -/
def trans {color : Ω → ι} {L₁ L₂ L₃ : ColorLabeledSurface color}
    (f : L₁.LabeledIso L₂) (g : L₂.LabeledIso L₃) : L₁.LabeledIso L₃ where
  toIso := f.toIso.trans g.toIso
  map_label c := by
    simp [ColoredCheckerSurface.Iso.trans, g.map_label, f.map_label]

end LabeledIso

/-- The `(nearIR, midIR)` gluing pair `(u, v) ∈ Equiv.Perm Ω × Equiv.Perm Ω` read off via
`L.label`. -/
def toPermPair {color : Ω → ι} (L : ColorLabeledSurface color) :
    Equiv.Perm Ω × Equiv.Perm Ω :=
  (L.label.permCongr L.colored.surface.nearGluing, L.label.permCongr L.colored.surface.midGluing)

/-- Canonical color-preservingly labeled surface built from `(u, v) ∈ Equiv.Perm Ω × Equiv.Perm Ω`
by transporting `Ω` to `Fin (Fintype.card Ω)`. -/
noncomputable def ofPermPair [Fintype Ω] (color : Ω → ι) (u v : Equiv.Perm Ω) :
    ColorLabeledSurface color :=
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  { colored :=
      { surface :=
          { Chamber := Fin (Fintype.card Ω)
            nearGluing := e.permCongr u
            midGluing := e.permCongr v }
        chamberColor := fun i => color (e.symm i) }
    label := e.symm
    map_color := fun _ => rfl }

@[simp]
theorem toPermPair_ofPermPair [Fintype Ω] (color : Ω → ι) (u v : Equiv.Perm Ω) :
    (ofPermPair color u v).toPermPair = (u, v) := by
  ext x
  · change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (u ((Fintype.equivFin Ω).symm
      ((Fintype.equivFin Ω) x)))) = u x
    simp
  · change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (v ((Fintype.equivFin Ω).symm
      ((Fintype.equivFin Ω) x)))) = v x
    simp

/-- Any color-preservingly labeled surface `L` has chamber color multiplicities `colorMult color`.
-/
theorem colorMult_eq [Fintype Ω] [DecidableEq ι] {color : Ω → ι} (L : ColorLabeledSurface color) :
    colorMult L.colored.chamberColor = colorMult color := by
  funext j
  rw [colorMult_def, colorMult_def]
  refine Finset.card_bij (fun c _ => L.label c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [L.map_color, hc]
  · intro c₁ _ c₂ _ h
    exact L.label.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨L.label.symm x, ?_, L.label.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← L.map_color, L.label.apply_symm_apply, hx]

/-- Every `L : ColorLabeledSurface color` is canonically labeled-isomorphic to
`ofPermPair color L.toPermPair.1 L.toPermPair.2`. -/
noncomputable def isoOfPermPair [Fintype Ω] {color : Ω → ι} (L : ColorLabeledSurface color) :
    L.LabeledIso (ofPermPair color L.toPermPair.1 L.toPermPair.2) where
  toIso :=
    { toIso :=
        { toEquiv := L.label.trans (Fintype.equivFin Ω)
          map_nearGluing := fun c => by
            change (Fintype.equivFin Ω) (L.label (L.colored.surface.nearGluing c)) =
              (Fintype.equivFin Ω) (L.label (L.colored.surface.nearGluing (L.label.symm
                ((Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (L.label c))))))
            simp
          map_midGluing := fun c => by
            change (Fintype.equivFin Ω) (L.label (L.colored.surface.midGluing c)) =
              (Fintype.equivFin Ω) (L.label (L.colored.surface.midGluing (L.label.symm
                ((Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (L.label c))))))
            simp }
      map_chamberColor := fun c => by
        change color ((Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (L.label c))) =
          L.colored.chamberColor c
        rw [Equiv.symm_apply_apply, L.map_color] }
  map_label := fun c => by
    change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (L.label c)) = L.label c
    exact Equiv.symm_apply_apply _ _

/-- Label-preservingly isomorphic surfaces yield the same permutation pair `(u, v)`. -/
theorem LabeledIso.toPermPair_eq {color : Ω → ι} {L₁ L₂ : ColorLabeledSurface color}
    (f : L₁.LabeledIso L₂) : L₁.toPermPair = L₂.toPermPair := by
  ext x
  · have h1 : f.toIso.toIso.toEquiv (L₁.label.symm x) = L₂.label.symm x := by
      apply L₂.label.injective
      rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change L₁.label (L₁.colored.surface.nearGluing (L₁.label.symm x)) =
      L₂.label (L₂.colored.surface.nearGluing (L₂.label.symm x))
    rw [← f.map_label, f.toIso.toIso.map_nearGluing, h1]
  · have h1 : f.toIso.toIso.toEquiv (L₁.label.symm x) = L₂.label.symm x := by
      apply L₂.label.injective
      rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change L₁.label (L₁.colored.surface.midGluing (L₁.label.symm x)) =
      L₂.label (L₂.colored.surface.midGluing (L₂.label.symm x))
    rw [← f.map_label, f.toIso.toIso.map_midGluing, h1]

/-- The three neck mess classes of `L.colored` match those of `L.toPermPair.1`, `L.toPermPair.2`,
and `L.toPermPair.2 * L.toPermPair.1`. -/
theorem neckMessClasses_eq_toPermPair [Fintype Ω] {color : Ω → ι}
    (L : ColorLabeledSurface color) :
    L.colored.nearIRFarUVClass = NeckMessClass.mk (permNeckMess color L.toPermPair.1) ∧
      L.colored.midIRFarUVClass = NeckMessClass.mk (permNeckMess color L.toPermPair.2) ∧
      L.colored.nearIRMidIRPlusClass =
        NeckMessClass.mk (permNeckMess color (L.toPermPair.2 * L.toPermPair.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ColoredCheckerSurface.nearIRFarUVClass, NeckMessClass.mk_eq_mk_iff]
    exact ⟨permNeckMessIsoOfEquiv L.label L.map_color fun c => by
      change L.label (L.colored.surface.nearGluing c) =
        (L.label.permCongr L.colored.surface.nearGluing) (L.label c)
      simp⟩
  · rw [ColoredCheckerSurface.midIRFarUVClass, NeckMessClass.mk_eq_mk_iff]
    exact ⟨permNeckMessIsoOfEquiv L.label L.map_color fun c => by
      change L.label (L.colored.surface.midGluing c) =
        (L.label.permCongr L.colored.surface.midGluing) (L.label c)
      simp⟩
  · rw [ColoredCheckerSurface.nearIRMidIRPlusClass, NeckMessClass.mk_eq_mk_iff]
    exact ⟨permNeckMessIsoOfEquiv L.label L.map_color fun c => by
      change L.label (L.colored.surface.midGluing (L.colored.surface.nearGluing c)) =
        (L.label.permCongr L.colored.surface.midGluing)
          ((L.label.permCongr L.colored.surface.nearGluing) (L.label c))
      simp⟩

/-- Setoid of label-preserving isomorphism on `ColorLabeledSurface color`. -/
def setoid (color : Ω → ι) : Setoid (ColorLabeledSurface color) where
  r L₁ L₂ := Nonempty (L₁.LabeledIso L₂)
  iseqv :=
    ⟨fun L => ⟨LabeledIso.refl L⟩,
      fun ⟨f⟩ => ⟨f.symm⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

end ColorLabeledSurface

/-- Isomorphism classes of color-preservingly labeled colored checker surfaces on `(Ω, color)`. -/
abbrev ColorLabeledSurfaceQuot (color : Ω → ι) :=
  Quotient (ColorLabeledSurface.setoid color)

/-- Canonical bijection between `Equiv.Perm Ω × Equiv.Perm Ω` and
`ColorLabeledSurfaceQuot color`. -/
noncomputable def permPairEquivColorLabeledSurface [Fintype Ω] (color : Ω → ι) :
    Equiv.Perm Ω × Equiv.Perm Ω ≃ ColorLabeledSurfaceQuot color where
  toFun p := Quotient.mk _ (ColorLabeledSurface.ofPermPair color p.1 p.2)
  invFun := Quotient.lift ColorLabeledSurface.toPermPair fun _ _ ⟨f⟩ => f.toPermPair_eq
  left_inv p := ColorLabeledSurface.toPermPair_ofPermPair color p.1 p.2
  right_inv q := Quotient.inductionOn q fun L => Quotient.sound ⟨L.isoOfPermPair.symm⟩

/-- Forgetful map from color-preservingly labeled surfaces to unlabeled colored surfaces. -/
def ColorLabeledSurfaceQuot.toUnlabeled [Fintype Ω] [DecidableEq ι] (color : Ω → ι) :
    ColorLabeledSurfaceQuot color → UnlabeledColoredSurface (colorMult color) :=
  Quotient.map (fun L => ⟨L.colored, L.colorMult_eq⟩) fun _ _ ⟨f⟩ => ⟨f.toIso⟩

/-- Surjectivity of `ColorLabeledSurfaceQuot.toUnlabeled color`. -/
theorem toUnlabeled_surjective [Fintype Ω] [DecidableEq ι] (color : Ω → ι) :
    Function.Surjective (ColorLabeledSurfaceQuot.toUnlabeled color) := by
  intro q
  refine Quotient.inductionOn q fun H => ?_
  have hfiber : ∀ j : ι,
      Fintype.card {c : H.1.surface.Chamber // H.1.chamberColor c = j} =
        Fintype.card {x : Ω // color x = j} := fun j => by
    rw [card_fiber_eq_colorMult, card_fiber_eq_colorMult]
    exact congrFun H.2 j
  let e : H.1.surface.Chamber ≃ Ω :=
    Equiv.ofFiberEquiv fun j => Fintype.equivOfCardEq (hfiber j)
  let L : ColorLabeledSurface color := ⟨H.1, e, Equiv.ofFiberEquiv_map _⟩
  exact ⟨Quotient.mk _ L, rfl⟩

noncomputable instance instDecidableEqUnlabeledColoredSurface [DecidableEq ι]
    (m : ι → ℕ) : DecidableEq (UnlabeledColoredSurface m) :=
  Classical.decEq _

noncomputable instance instFintypeUnlabeledColoredSurface [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) : Fintype (UnlabeledColoredSurface m) := by
  classical
  have hcm : colorMult (colorModelColor (m := m)) = m :=
    funext (colorMult_colorModelColor m)
  let surj : Equiv.Perm (ColorModel m) × Equiv.Perm (ColorModel m) →
      UnlabeledColoredSurface (colorMult (colorModelColor (m := m))) :=
    ColorLabeledSurfaceQuot.toUnlabeled (colorModelColor (m := m)) ∘
      permPairEquivColorLabeledSurface (colorModelColor (m := m))
  have hsurj : Function.Surjective surj :=
    (toUnlabeled_surjective _).comp (permPairEquivColorLabeledSurface _).surjective
  have hfin : Finite (UnlabeledColoredSurface (colorMult (colorModelColor (m := m)))) :=
    Finite.of_surjective surj hsurj
  have hft : Fintype (UnlabeledColoredSurface (colorMult (colorModelColor (m := m)))) :=
    Fintype.ofFinite _
  exact hcm ▸ hft

noncomputable instance instDecidableEqColoredSurfaceWithProfile [DecidableEq ι]
    (m : ι → ℕ) (lam mu nu : NeckMessClass ι) :
    DecidableEq (ColoredSurfaceWithProfile m lam mu nu) :=
  Classical.decEq _

noncomputable instance instFintypeColoredSurfaceWithProfile [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (lam mu nu : NeckMessClass ι) :
    Fintype (ColoredSurfaceWithProfile m lam mu nu) := by
  classical
  infer_instance

/-- Color-preservingly labeled colored checker surfaces with prescribed neck mess profile
`(lam, mu, nu)`. -/
abbrev ColorLabeledSurfaceWithProfile [Fintype Ω] [DecidableEq ι] (color : Ω → ι)
    (lam mu nu : NeckMessClass ι) :=
  { L : ColorLabeledSurfaceQuot color //
      (ColorLabeledSurfaceQuot.toUnlabeled color L).nearIRFarUVClass = lam ∧
      (ColorLabeledSurfaceQuot.toUnlabeled color L).midIRFarUVClass = mu ∧
      (ColorLabeledSurfaceQuot.toUnlabeled color L).nearIRMidIRPlusClass = nu }

noncomputable instance instFintypeColorLabeledSurfaceQuot [Fintype Ω] [DecidableEq Ω]
    (color : Ω → ι) : Fintype (ColorLabeledSurfaceQuot color) :=
  Fintype.ofEquiv (Equiv.Perm Ω × Equiv.Perm Ω) (permPairEquivColorLabeledSurface color)

noncomputable instance instFintypeColorLabeledSurfaceWithProfile [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (color : Ω → ι) (lam mu nu : NeckMessClass ι) :
    Fintype (ColorLabeledSurfaceWithProfile color lam mu nu) := by
  classical
  infer_instance

/-- Forgetful map from `ColorLabeledSurfaceWithProfile` to `ColoredSurfaceWithProfile`. -/
def ColorLabeledSurfaceWithProfile.toUnlabeled [Fintype Ω] [DecidableEq ι] (color : Ω → ι)
    (lam mu nu : NeckMessClass ι) (L : ColorLabeledSurfaceWithProfile color lam mu nu) :
    ColoredSurfaceWithProfile (colorMult color) lam mu nu :=
  ⟨ColorLabeledSurfaceQuot.toUnlabeled color L.1, L.2⟩

/-- **Repaired Observation 4** (`\label{obs:last-correspondence}` in Section 8 of Neretin,
`arXiv:2509.07148v1`): there is a canonical bijection between color-preservingly labeled colored
checker surfaces with profile `(lam, mu, nu)` and triples
`(u, v, w) ∈ Γ[lam] × Γ[mu] × Γ[nu]` satisfying `w = v * u`. -/
noncomputable def observation4_colorLabeled_equiv_triples [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (color : Ω → ι)
    (lam mu nu : NeckMessClassWithMult (colorMult color)) :
    ColorLabeledSurfaceWithProfile color lam.1 mu.1 nu.1 ≃
      { t : Equiv.Perm Ω × Equiv.Perm Ω × Equiv.Perm Ω //
          t.1 ∈ youngConjugacyClassOfNeckMess color lam ∧
          t.2.1 ∈ youngConjugacyClassOfNeckMess color mu ∧
          t.2.2 ∈ youngConjugacyClassOfNeckMess color nu ∧
          t.2.2 = t.2.1 * t.1 } where
  toFun L := by
    let p := (permPairEquivColorLabeledSurface color).symm L.1
    refine ⟨(p.1, p.2, p.2 * p.1), ?_, ?_, ?_, rfl⟩
    · rw [mem_youngConjugacyClassOfNeckMess_iff]
      obtain ⟨rep, hrep⟩ := Quotient.exists_rep L.1
      have hcls := rep.neckMessClasses_eq_toPermPair
      have hp : p = rep.toPermPair := by
        dsimp only [p]
        rw [← hrep]
        rfl
      have h1 : rep.colored.nearIRFarUVClass = lam.1 := by
        have h := L.2.1
        rw [← hrep] at h
        exact h
      rw [hp]
      exact hcls.1.symm.trans h1
    · rw [mem_youngConjugacyClassOfNeckMess_iff]
      obtain ⟨rep, hrep⟩ := Quotient.exists_rep L.1
      have hcls := rep.neckMessClasses_eq_toPermPair
      have hp : p = rep.toPermPair := by
        dsimp only [p]
        rw [← hrep]
        rfl
      have h2 : rep.colored.midIRFarUVClass = mu.1 := by
        have h := L.2.2.1
        rw [← hrep] at h
        exact h
      rw [hp]
      exact hcls.2.1.symm.trans h2
    · rw [mem_youngConjugacyClassOfNeckMess_iff]
      obtain ⟨rep, hrep⟩ := Quotient.exists_rep L.1
      have hcls := rep.neckMessClasses_eq_toPermPair
      have hp : p = rep.toPermPair := by
        dsimp only [p]
        rw [← hrep]
        rfl
      have h3 : rep.colored.nearIRMidIRPlusClass = nu.1 := by
        have h := L.2.2.2
        rw [← hrep] at h
        exact h
      rw [hp]
      exact hcls.2.2.symm.trans h3
  invFun t := by
    have hpair := ColorLabeledSurface.toPermPair_ofPermPair color t.1.1 t.1.2.1
    have hcls := (ColorLabeledSurface.ofPermPair color t.1.1 t.1.2.1).neckMessClasses_eq_toPermPair
    rw [hpair] at hcls
    refine ⟨permPairEquivColorLabeledSurface color (t.1.1, t.1.2.1), ?_, ?_, ?_⟩
    · exact hcls.1.trans ((mem_youngConjugacyClassOfNeckMess_iff color lam t.1.1).mp t.2.1)
    · exact hcls.2.1.trans ((mem_youngConjugacyClassOfNeckMess_iff color mu t.1.2.1).mp t.2.2.1)
    · have hnu := (mem_youngConjugacyClassOfNeckMess_iff color nu t.1.2.2).mp t.2.2.2.1
      rw [t.2.2.2.2] at hnu
      exact hcls.2.2.trans hnu
  left_inv L := Subtype.ext ((permPairEquivColorLabeledSurface color).apply_symm_apply L.1)
  right_inv t := Subtype.ext <| by
    have hp : (permPairEquivColorLabeledSurface color).symm
        (permPairEquivColorLabeledSurface color (t.1.1, t.1.2.1)) = (t.1.1, t.1.2.1) :=
      (permPairEquivColorLabeledSurface color).symm_apply_apply _
    rcases t with ⟨⟨u, v, w⟩, h1, h2, h3, h4⟩
    dsimp only at hp h4 ⊢
    rw [hp, ← h4]

private def pairYoungStab (color : Ω → ι) (u v : Equiv.Perm Ω) :
    Subgroup (youngSubgroup color) where
  carrier := {h | (h : Equiv.Perm Ω) * u * (h : Equiv.Perm Ω)⁻¹ = u ∧
    (h : Equiv.Perm Ω) * v * (h : Equiv.Perm Ω)⁻¹ = v}
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    constructor
    · calc
        (h₁ : Equiv.Perm Ω) * (h₂ : Equiv.Perm Ω) * u *
            ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω)⁻¹)
          = (h₁ : Equiv.Perm Ω) * ((h₂ : Equiv.Perm Ω) * u * (h₂ : Equiv.Perm Ω)⁻¹) *
              (h₁ : Equiv.Perm Ω)⁻¹ := by group
        _ = (h₁ : Equiv.Perm Ω) * u * (h₁ : Equiv.Perm Ω)⁻¹ := by rw [hh₂.1]
        _ = u := hh₁.1
    · calc
        (h₁ : Equiv.Perm Ω) * (h₂ : Equiv.Perm Ω) * v *
            ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω)⁻¹)
          = (h₁ : Equiv.Perm Ω) * ((h₂ : Equiv.Perm Ω) * v * (h₂ : Equiv.Perm Ω)⁻¹) *
              (h₁ : Equiv.Perm Ω)⁻¹ := by group
        _ = (h₁ : Equiv.Perm Ω) * v * (h₁ : Equiv.Perm Ω)⁻¹ := by rw [hh₂.2]
        _ = v := hh₁.2
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' {h} hh := by
    constructor
    · calc
        (h : Equiv.Perm Ω)⁻¹ * u * ((h : Equiv.Perm Ω)⁻¹)⁻¹
          = (h : Equiv.Perm Ω)⁻¹ * ((h : Equiv.Perm Ω) * u * (h : Equiv.Perm Ω)⁻¹) *
              (h : Equiv.Perm Ω) := by rw [hh.1]; simp
        _ = u := by group
    · calc
        (h : Equiv.Perm Ω)⁻¹ * v * ((h : Equiv.Perm Ω)⁻¹)⁻¹
          = (h : Equiv.Perm Ω)⁻¹ * ((h : Equiv.Perm Ω) * v * (h : Equiv.Perm Ω)⁻¹) *
              (h : Equiv.Perm Ω) := by rw [hh.2]; simp
        _ = v := by group

private noncomputable def autMulEquivPairYoungStab {color : Ω → ι}
    (L : ColorLabeledSurface color) :
    ColoredCheckerSurface.Aut L.colored ≃* pairYoungStab color L.toPermPair.1 L.toPermPair.2 where
  toFun f :=
    ⟨⟨L.label.permCongr f.toIso.toEquiv, (mem_youngSubgroup_iff color _).mpr fun x => by
        rw [Equiv.permCongr_apply, L.map_color, f.map_chamberColor, ← L.map_color,
          L.label.apply_symm_apply]⟩,
      ⟨by
        rw [mul_inv_eq_iff_eq_mul]
        ext x
        simp only [Equiv.Perm.mul_apply, ColorLabeledSurface.toPermPair, Equiv.permCongr_apply,
          Equiv.symm_apply_apply]
        rw [f.toIso.map_nearGluing],
       by
        rw [mul_inv_eq_iff_eq_mul]
        ext x
        simp only [Equiv.Perm.mul_apply, ColorLabeledSurface.toPermPair, Equiv.permCongr_apply,
          Equiv.symm_apply_apply]
        rw [f.toIso.map_midGluing]⟩⟩
  invFun h :=
    { toIso :=
        { toEquiv := L.label.symm.permCongr (h.1 : Equiv.Perm Ω)
          map_nearGluing := fun c => by
            apply L.label.injective
            have hu : (h.1 : Equiv.Perm Ω) * L.toPermPair.1 =
                L.toPermPair.1 * (h.1 : Equiv.Perm Ω) := by
              rw [← mul_inv_eq_iff_eq_mul]
              exact h.2.1
            have hu' := DFunLike.congr_fun hu (L.label c)
            simpa [ColorLabeledSurface.toPermPair] using hu'
          map_midGluing := fun c => by
            apply L.label.injective
            have hv : (h.1 : Equiv.Perm Ω) * L.toPermPair.2 =
                L.toPermPair.2 * (h.1 : Equiv.Perm Ω) := by
              rw [← mul_inv_eq_iff_eq_mul]
              exact h.2.2
            have hv' := DFunLike.congr_fun hv (L.label c)
            simpa [ColorLabeledSurface.toPermPair] using hv' }
      map_chamberColor := fun c => by
        rw [← L.map_color]
        change color (L.label (L.label.symm ((h.1 : Equiv.Perm Ω) (L.label c)))) =
          L.colored.chamberColor c
        rw [L.label.apply_symm_apply, (mem_youngSubgroup_iff color _).mp h.1.2, L.map_color] }
  left_inv f := ColoredCheckerSurface.Iso.ext (CheckerSurface.Iso.ext (Equiv.ext fun c => by
    change L.label.symm (L.label (f.toIso.toEquiv (L.label.symm (L.label c)))) = f.toIso.toEquiv c
    simp))
  right_inv h := Subtype.ext (Subtype.ext (Equiv.ext fun x => by
    change L.label (L.label.symm ((h.1 : Equiv.Perm Ω) (L.label (L.label.symm x)))) =
      (h.1 : Equiv.Perm Ω) x
    simp))
  map_mul' f g := Subtype.ext (Subtype.ext (Equiv.ext fun x => by
    change L.label (f.toIso.toEquiv (g.toIso.toEquiv (L.label.symm x))) =
      L.label (f.toIso.toEquiv (L.label.symm (L.label (g.toIso.toEquiv (L.label.symm x)))))
    simp))

private theorem toUnlabeled_ofPermPair_eq_iff [Fintype Ω] [DecidableEq ι] (color : Ω → ι)
    (u₁ v₁ u₂ v₂ : Equiv.Perm Ω) :
    ColorLabeledSurfaceQuot.toUnlabeled color (permPairEquivColorLabeledSurface color (u₁, v₁)) =
      ColorLabeledSurfaceQuot.toUnlabeled color
        (permPairEquivColorLabeledSurface color (u₂, v₂)) ↔
      ∃ h ∈ youngSubgroup color, h * u₁ * h⁻¹ = u₂ ∧ h * v₁ * h⁻¹ = v₂ := by
  let L₁ := ColorLabeledSurface.ofPermPair color u₁ v₁
  let L₂ := ColorLabeledSurface.ofPermPair color u₂ v₂
  change UnlabeledColoredSurface.mk L₁.colored L₁.colorMult_eq =
    UnlabeledColoredSurface.mk L₂.colored L₂.colorMult_eq ↔ _
  rw [UnlabeledColoredSurface.mk_eq_mk_iff]
  constructor
  · rintro ⟨f⟩
    let h : Equiv.Perm Ω := (L₁.label.symm.trans f.toIso.toEquiv).trans L₂.label
    have hmem : h ∈ youngSubgroup color := (mem_youngSubgroup_iff color h).mpr fun x => by
      dsimp only [h, Equiv.trans_apply]
      rw [L₂.map_color, f.map_chamberColor, ← L₁.map_color, L₁.label.apply_symm_apply]
    refine ⟨h, hmem, ?_, ?_⟩
    · rw [mul_inv_eq_iff_eq_mul]
      ext x
      have hnear := congrArg L₂.label (f.toIso.map_nearGluing (L₁.label.symm x))
      have hu2 : L₂.label (L₂.colored.surface.nearGluing (L₂.label.symm (h x))) = u₂ (h x) := by
        change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (u₂ ((Fintype.equivFin Ω).symm
          ((Fintype.equivFin Ω) (h x))))) = u₂ (h x)
        simp
      have hu1' : L₁.colored.surface.nearGluing (L₁.label.symm x) = L₁.label.symm (u₁ x) := by
        apply L₁.label.injective
        change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (u₁ ((Fintype.equivFin Ω).symm
          ((Fintype.equivFin Ω) x)))) = (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (u₁ x))
        simp
      rw [hu1'] at hnear
      change h (u₁ x) = u₂ (h x)
      rw [← hu2]
      have harg : L₂.label.symm (h x) = f.toIso.toEquiv (L₁.label.symm x) := by
        dsimp only [h, Equiv.trans_apply]
        exact L₂.label.symm_apply_apply _
      rw [harg]
      exact hnear
    · rw [mul_inv_eq_iff_eq_mul]
      ext x
      have hmid := congrArg L₂.label (f.toIso.map_midGluing (L₁.label.symm x))
      have hv2 : L₂.label (L₂.colored.surface.midGluing (L₂.label.symm (h x))) = v₂ (h x) := by
        change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (v₂ ((Fintype.equivFin Ω).symm
          ((Fintype.equivFin Ω) (h x))))) = v₂ (h x)
        simp
      have hv1' : L₁.colored.surface.midGluing (L₁.label.symm x) = L₁.label.symm (v₁ x) := by
        apply L₁.label.injective
        change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (v₁ ((Fintype.equivFin Ω).symm
          ((Fintype.equivFin Ω) x)))) = (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (v₁ x))
        simp
      rw [hv1'] at hmid
      change h (v₁ x) = v₂ (h x)
      rw [← hv2]
      have harg : L₂.label.symm (h x) = f.toIso.toEquiv (L₁.label.symm x) := by
        dsimp only [h, Equiv.trans_apply]
        exact L₂.label.symm_apply_apply _
      rw [harg]
      exact hmid
  · rintro ⟨h, hmem, rfl, rfl⟩
    refine ⟨{
      toIso :=
        { toEquiv := (L₁.label.trans h).trans L₂.label.symm
          map_nearGluing := fun c => by
            apply L₂.label.injective
            simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
            have h1 : L₁.label (L₁.colored.surface.nearGluing c) = u₁ (L₁.label c) := by
              change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (u₁ ((Fintype.equivFin Ω).symm
                c))) = u₁ ((Fintype.equivFin Ω).symm c)
              simp
            have h2 : L₂.label (L₂.colored.surface.nearGluing (L₂.label.symm (h (L₁.label c)))) =
                (h * u₁ * h⁻¹) (h (L₁.label c)) := by
              change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω)
                ((h * u₁ * h⁻¹) ((Fintype.equivFin Ω).symm ((Fintype.equivFin Ω)
                  (h (L₁.label c)))))) = _
              simp
            rw [h1, h2]
            simp
          map_midGluing := fun c => by
            apply L₂.label.injective
            simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
            have h1 : L₁.label (L₁.colored.surface.midGluing c) = v₁ (L₁.label c) := by
              change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω) (v₁ ((Fintype.equivFin Ω).symm
                c))) = v₁ ((Fintype.equivFin Ω).symm c)
              simp
            have h2 : L₂.label (L₂.colored.surface.midGluing (L₂.label.symm (h (L₁.label c)))) =
                (h * v₁ * h⁻¹) (h (L₁.label c)) := by
              change (Fintype.equivFin Ω).symm ((Fintype.equivFin Ω)
                ((h * v₁ * h⁻¹) ((Fintype.equivFin Ω).symm ((Fintype.equivFin Ω)
                  (h (L₁.label c)))))) = _
              simp
            rw [h1, h2]
            simp }
      map_chamberColor := fun c => by
        rw [← L₂.map_color]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [(mem_youngSubgroup_iff color h).mp hmem, L₁.map_color] }⟩

/-- Fiber orbit-stabilizer identity for color-preserving labelings: the number of
color-preservingly labeled surfaces mapping to `H°` multiplied by `#Aut(H°)` equals `#Y`. -/
theorem card_colorLabeled_fiber_mul_autCard [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (H₀ : UnlabeledColoredSurface (colorMult color)) :
    #{L : ColorLabeledSurfaceQuot color | ColorLabeledSurfaceQuot.toUnlabeled color L = H₀} *
        H₀.autCard =
      Nat.card (youngSubgroup color) := by
  classical
  obtain ⟨L₀, rfl⟩ := toUnlabeled_surjective color H₀
  obtain ⟨⟨u₀, v₀⟩, rfl⟩ := (permPairEquivColorLabeledSurface color).surjective L₀
  let e := permPairEquivColorLabeledSurface color
  let Lrep := ColorLabeledSurface.ofPermPair color u₀ v₀
  have haut : (ColorLabeledSurfaceQuot.toUnlabeled color (e (u₀, v₀))).autCard =
      Nat.card (pairYoungStab color u₀ v₀) := by
    change Nat.card (ColoredCheckerSurface.Aut Lrep.colored) = _
    have hmul := autMulEquivPairYoungStab Lrep
    rw [ColorLabeledSurface.toPermPair_ofPermPair] at hmul
    exact Nat.card_congr hmul.toEquiv
  rw [haut]
  let fiberEquiv : youngSubgroup color ⧸ pairYoungStab color u₀ v₀ ≃
      { L : ColorLabeledSurfaceQuot color //
          ColorLabeledSurfaceQuot.toUnlabeled color L =
            ColorLabeledSurfaceQuot.toUnlabeled color (e (u₀, v₀)) } :=
    Equiv.ofBijective
      (Quotient.lift
        (fun h : youngSubgroup color =>
          ⟨e ((h : Equiv.Perm Ω) * u₀ * (h : Equiv.Perm Ω)⁻¹,
              (h : Equiv.Perm Ω) * v₀ * (h : Equiv.Perm Ω)⁻¹),
            ((toUnlabeled_ofPermPair_eq_iff color _ _ _ _).mpr ⟨h⁻¹, (youngSubgroup color).inv_mem
              h.2, by group, by group⟩)⟩)
        fun h₁ h₂ hh => Subtype.ext <| congrArg e <| by
          have hmem := QuotientGroup.leftRel_apply.mp hh
          have h1 : (h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * u₀ *
              ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω)) = u₀ := by
            simpa [pairYoungStab, mul_inv_rev] using hmem.1
          have h2 : (h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * v₀ *
              ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω)) = v₀ := by
            simpa [pairYoungStab, mul_inv_rev] using hmem.2
          ext x
          · calc
              ((h₁ : Equiv.Perm Ω) * u₀ * (h₁ : Equiv.Perm Ω)⁻¹) x
                = ((h₁ : Equiv.Perm Ω) * ((h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * u₀ *
                    ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))) * (h₁ : Equiv.Perm Ω)⁻¹) x := by
                  rw [h1]
              _ = ((h₂ : Equiv.Perm Ω) * u₀ * (h₂ : Equiv.Perm Ω)⁻¹) x := by group
          · calc
              ((h₁ : Equiv.Perm Ω) * v₀ * (h₁ : Equiv.Perm Ω)⁻¹) x
                = ((h₁ : Equiv.Perm Ω) * ((h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * v₀ *
                    ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))) * (h₁ : Equiv.Perm Ω)⁻¹) x := by
                  rw [h2]
              _ = ((h₂ : Equiv.Perm Ω) * v₀ * (h₂ : Equiv.Perm Ω)⁻¹) x := by group)
      ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun h₁ h₂ heq => by
        have hp := e.injective (congrArg Subtype.val heq)
        have hu : (h₁ : Equiv.Perm Ω) * u₀ * (h₁ : Equiv.Perm Ω)⁻¹ =
            (h₂ : Equiv.Perm Ω) * u₀ * (h₂ : Equiv.Perm Ω)⁻¹ := congrArg Prod.fst hp
        have hv : (h₁ : Equiv.Perm Ω) * v₀ * (h₁ : Equiv.Perm Ω)⁻¹ =
            (h₂ : Equiv.Perm Ω) * v₀ * (h₂ : Equiv.Perm Ω)⁻¹ := congrArg Prod.snd hp
        refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨?_, ?_⟩)
        · change ((h₁⁻¹ * h₂ : youngSubgroup color) : Equiv.Perm Ω) * u₀ *
            ((h₁⁻¹ * h₂ : youngSubgroup color) : Equiv.Perm Ω)⁻¹ = u₀
          push_cast
          rw [mul_inv_rev, inv_inv]
          calc
            (h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * u₀ *
                ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))
              = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₂ : Equiv.Perm Ω) * u₀ * (h₂ : Equiv.Perm Ω)⁻¹) *
                  (h₁ : Equiv.Perm Ω) := by group
            _ = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₁ : Equiv.Perm Ω) * u₀ * (h₁ : Equiv.Perm Ω)⁻¹) *
                  (h₁ : Equiv.Perm Ω) := by rw [← hu]
            _ = u₀ := by group
        · change ((h₁⁻¹ * h₂ : youngSubgroup color) : Equiv.Perm Ω) * v₀ *
            ((h₁⁻¹ * h₂ : youngSubgroup color) : Equiv.Perm Ω)⁻¹ = v₀
          push_cast
          rw [mul_inv_rev, inv_inv]
          calc
            (h₁ : Equiv.Perm Ω)⁻¹ * (h₂ : Equiv.Perm Ω) * v₀ *
                ((h₂ : Equiv.Perm Ω)⁻¹ * (h₁ : Equiv.Perm Ω))
              = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₂ : Equiv.Perm Ω) * v₀ * (h₂ : Equiv.Perm Ω)⁻¹) *
                  (h₁ : Equiv.Perm Ω) := by group
            _ = (h₁ : Equiv.Perm Ω)⁻¹ * ((h₁ : Equiv.Perm Ω) * v₀ * (h₁ : Equiv.Perm Ω)⁻¹) *
                  (h₁ : Equiv.Perm Ω) := by rw [← hv]
            _ = v₀ := by group,
      fun ⟨L, hL⟩ => by
        obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective L
        obtain ⟨h, hmem, hu, hv⟩ := (toUnlabeled_ofPermPair_eq_iff color u₀ v₀ u v).mp hL.symm
        exact ⟨Quotient.mk _ ⟨h, hmem⟩, Subtype.ext (congrArg e (Prod.ext hu hv))⟩⟩
  have hcard : #{L : ColorLabeledSurfaceQuot color |
      ColorLabeledSurfaceQuot.toUnlabeled color L =
        ColorLabeledSurfaceQuot.toUnlabeled color (e (u₀, v₀))} =
      Nat.card (youngSubgroup color ⧸ pairYoungStab color u₀ v₀) := by
    rw [Nat.card_congr fiberEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

/-- **Repaired Eq. `\eqref{eq:1}`** (for color-preserving chamber labelings):
`#\wh\kop^{\mathrm{col}}_{\{m_j\}}[\lambda,\mu,\nu] = (#Y) ∑_{H°} (1 / #Aut(H°))` in any field
`K` of characteristic `0`. -/
theorem card_colorLabeledSurfaceWithProfile_eq_sum (K : Type*) [Field K] [CharZero K]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (color : Ω → ι)
    (lam mu nu : NeckMessClass ι) :
    (Fintype.card (ColorLabeledSurfaceWithProfile color lam mu nu) : K) =
      (Nat.card (youngSubgroup color) : K) *
        ∑ H : ColoredSurfaceWithProfile (colorMult color) lam mu nu,
          ((H.1.autCard : K))⁻¹ := by
  classical
  have hpart : Fintype.card (ColorLabeledSurfaceWithProfile color lam mu nu) =
      ∑ H : ColoredSurfaceWithProfile (colorMult color) lam mu nu,
        #{L : ColorLabeledSurfaceWithProfile color lam mu nu |
          ColorLabeledSurfaceWithProfile.toUnlabeled color lam mu nu L = H} := by
    simpa only [Finset.card_univ] using
      Finset.card_eq_sum_card_fiberwise
        (f := ColorLabeledSurfaceWithProfile.toUnlabeled color lam mu nu)
        (s := (Finset.univ : Finset (ColorLabeledSurfaceWithProfile color lam mu nu)))
        (t := (Finset.univ : Finset (ColoredSurfaceWithProfile (colorMult color) lam mu nu)))
        (fun _ _ => Finset.mem_univ _)
  rw [hpart, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hfib : #{L : ColorLabeledSurfaceWithProfile color lam mu nu |
      ColorLabeledSurfaceWithProfile.toUnlabeled color lam mu nu L = H} =
      #{L : ColorLabeledSurfaceQuot color | ColorLabeledSurfaceQuot.toUnlabeled color L = H.1} := by
    refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      exact congrArg Subtype.val hL
    · intro L₁ _ L₂ _ h
      exact Subtype.ext h
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      have hprof : (ColorLabeledSurfaceQuot.toUnlabeled color L).nearIRFarUVClass = lam ∧
          (ColorLabeledSurfaceQuot.toUnlabeled color L).midIRFarUVClass = mu ∧
          (ColorLabeledSurfaceQuot.toUnlabeled color L).nearIRMidIRPlusClass = nu := by
        rw [hL]
        exact H.2
      exact ⟨⟨L, hprof⟩, by simp [ColorLabeledSurfaceWithProfile.toUnlabeled, Subtype.ext_iff, hL],
        rfl⟩
  rw [hfib]
  have hmul := congrArg (Nat.cast (R := K)) (card_colorLabeled_fiber_mul_autCard color H.1)
  rw [Nat.cast_mul] at hmul
  have hne : (H.1.autCard : K) ≠ 0 := Nat.cast_ne_zero.mpr H.1.autCard_pos.ne'
  rw [eq_mul_inv_iff_mul_eq₀ hne]
  exact hmul

end ColorLabeled

end Papers.arxiv_2509_07148
