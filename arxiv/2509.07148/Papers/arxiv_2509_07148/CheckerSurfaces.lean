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

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Combinatorics.RibbonGraph.OfPermutationTriple
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Basic

/-!
# Checker Triangulated Surfaces, Labelings, and Disjoint Cycles

This module formalizes Sections 5, 6, and 7 of Yury A. Neretin,
*On algebras of conjugacy classes of symmetric groups with respect to Young subgroups*
(`arXiv:2509.07148v1`).

## Main declarations

* `EdgeColor`, `TriangleSign`, `VertexColor`: the three edge colors (`nearIR`, `midIR`, `farUV`),
  two triangle signs (`plus`, `minus`), and three mixed vertex colors (`nearIR_farUV`,
  `midIR_farUV`, `nearIR_midIR`).
* `CheckerSurface`: a combinatorial checker triangulated surface given by a finite set of
  chambers together with `nearIR` and `midIR` edge-gluing permutations.
* `CheckerSurface.Triangle`, `CheckerSurface.Edge`, `CheckerSurface.Vertex`,
  `CheckerSurface.eulerChar`: cellular decomposition into `2N` triangles, `3N` edges, and
  mixed-color vertices (cycles of `nearGluing`, `midGluing`, and `midGluing * nearGluing`),
  satisfying `χ = V - E + F = V - N`.
* `CheckerSurface.toPermutationTriple`, `CheckerSurface.toBipartiteRibbonGraph`: canonical
  translation of a labeled checker surface to `TauCeti.PermutationTriple` and
  `TauCeti.BipartiteRibbonGraph`.
* `CheckerSurface.Iso`, `CheckerSurface.Aut`, `UnlabeledCheckerSurface`: combinatorial
  isomorphisms, automorphism groups, and isomorphism classes (`\kop_N`).
* `ChamberLabeledSurface`, `LabeledCheckerSurface`, `permPairEquivLabeledCheckerSurface`:
  chamber-labeled checker surfaces (`\wh\kop_N`) and Observation 2 (`S_N × S_N ≃ \wh\kop_N`).
* `obs3_nearIRFarUV_cycle`, `obs3_midIRFarUV_cycle`, `obs3_nearIRMidIR_plus_cycle`,
  `obs3_nearIRMidIR_minus_cycle`, `observation3_cycles`, `observation3_cycles_ofPermPair`:
  Observation 3 (`\label{obs:cycles}`) for an arbitrary labeled checker surface
  `L : ChamberLabeledSurface N`, identifying the two-step vertex cycle permutations transported by
  `L.label` with the disjoint cycles of `u = L.toPermPair.1`, `v = L.toPermPair.2`, `v * u`, and
  `u * v`.

## Source correspondence

* Section 5 (*Checker triangulated surfaces*): `EdgeColor`, `TriangleSign`, `VertexColor`,
  `CheckerSurface`, `CheckerSurface.Triangle`, `CheckerSurface.Edge`, `CheckerSurface.Vertex`,
  `CheckerSurface.eulerChar`, `CheckerSurface.Iso`, `UnlabeledCheckerSurface`.
* Section 6 (*Chambers and labelings*, Observation 2): `ChamberLabeledSurface`,
  `LabeledCheckerSurface`, `ofPermPair`, `permPairEquivLabeledCheckerSurface`.
* Section 7 (*Checker triangulated surfaces and disjoint cycles*, Observation 3):
  `nearIRFarUVCycleStep`, `midIRFarUVCycleStep`, `nearIRMidIRPlusCycleStep`,
  `nearIRMidIRMinusCycleStep`, `obs3_nearIRFarUV_cycle`, `obs3_midIRFarUV_cycle`,
  `obs3_nearIRMidIR_plus_cycle`, `obs3_nearIRMidIR_minus_cycle`, `observation3_cycles`.
-/

@[expose] public section

namespace Papers.arxiv_2509_07148

open Equiv Equiv.Perm

/-! ### Section 5: Checker triangulated surfaces -/

/-- The three edge colors of a checker triangulated surface: near-infrared (`nearIR`),
mid-infrared (`midIR`), and far-ultraviolet (`farUV`). -/
inductive EdgeColor : Type
  | nearIR
  | midIR
  | farUV
  deriving DecidableEq, Repr

instance instFintypeEdgeColor : Fintype EdgeColor where
  elems := {.nearIR, .midIR, .farUV}
  complete := by rintro (_ | _ | _) <;> decide

@[simp] theorem card_edgeColor : Fintype.card EdgeColor = 3 := rfl

/-- The two orientation signs of triangles in a checker triangulated surface:
`plus`-triangles and `minus`-triangles. -/
inductive TriangleSign : Type
  | plus
  | minus
  deriving DecidableEq, Repr

instance instFintypeTriangleSign : Fintype TriangleSign where
  elems := {.plus, .minus}
  complete := by rintro (_ | _) <;> decide

@[simp] theorem card_triangleSign : Fintype.card TriangleSign = 2 := rfl

namespace TriangleSign

/-- Flip the sign of a triangle across a shared edge. -/
def neg : TriangleSign → TriangleSign
  | plus => minus
  | minus => plus

@[simp] theorem neg_plus : plus.neg = minus := rfl

@[simp] theorem neg_minus : minus.neg = plus := rfl

@[simp] theorem neg_neg (s : TriangleSign) : s.neg.neg = s := by
  cases s <;> rfl

theorem neg_ne (s : TriangleSign) : s.neg ≠ s := by
  cases s <;> decide

end TriangleSign

/-- The three mixed vertex colors of a checker triangulated surface, classified by the pair
of edge colors meeting at the vertex. -/
inductive VertexColor : Type
  | nearIR_farUV
  | midIR_farUV
  | nearIR_midIR
  deriving DecidableEq, Repr

instance instFintypeVertexColor : Fintype VertexColor where
  elems := {.nearIR_farUV, .midIR_farUV, .nearIR_midIR}
  complete := by rintro (_ | _ | _) <;> decide

@[simp] theorem card_vertexColor : Fintype.card VertexColor = 3 := rfl

namespace VertexColor

/-- The two edge colors incident to a vertex of a given mixed color. -/
def incidentEdgeColors : VertexColor → EdgeColor × EdgeColor
  | nearIR_farUV => (.nearIR, .farUV)
  | midIR_farUV => (.midIR, .farUV)
  | nearIR_midIR => (.nearIR, .midIR)

end VertexColor

/-- A combinatorial checker triangulated surface represented by its finite set of chambers
together with `nearIR` and `midIR` gluing permutations.

Each chamber `c` is a quadrilateral formed by two triangles `(c, .plus)` and `(c, .minus)` glued
along their shared `farUV` diagonal. The permutation `nearGluing` glues the `nearIR` side of
`(c, .plus)` to the `nearIR` side of `(nearGluing c, .minus)`, while `midGluing` glues the
`midIR` side of `(c, .minus)` to the `midIR` side of `(midGluing c, .plus)`. -/
structure CheckerSurface : Type 1 where
  /-- The finite set of quadrilateral chambers. -/
  Chamber : Type
  [fintypeChamber : Fintype Chamber]
  [decidableEqChamber : DecidableEq Chamber]
  /-- Gluing permutation across `nearIR` edges, sending `(c, .plus)` to `(nearGluing c, .minus)`. -/
  nearGluing : Equiv.Perm Chamber
  /-- Gluing permutation across `midIR` edges, sending `(c, .minus)` to `(midGluing c, .plus)`. -/
  midGluing : Equiv.Perm Chamber

namespace CheckerSurface

instance instFintypeChamber (H : CheckerSurface) : Fintype H.Chamber :=
  H.fintypeChamber

instance instDecidableEqChamber (H : CheckerSurface) : DecidableEq H.Chamber :=
  H.decidableEqChamber

/-- The number `N` of quadrilateral chambers in a checker triangulated surface. -/
def numChambers (H : CheckerSurface) : ℕ :=
  Fintype.card H.Chamber

/-- The `2N` triangles of a checker triangulated surface: each chamber `c` contains a
`plus`-triangle `(c, .plus)` and a `minus`-triangle `(c, .minus)`. -/
abbrev Triangle (H : CheckerSurface) : Type :=
  H.Chamber × TriangleSign

theorem card_triangle (H : CheckerSurface) :
    Fintype.card (Triangle H) = 2 * numChambers H := by
  rw [Fintype.card_prod, card_triangleSign, mul_comm]
  rfl

/-- Crossing the `farUV` diagonal of a chamber swaps its `plus`- and `minus`-triangles. -/
def farUVAdj (H : CheckerSurface) : Equiv.Perm (Triangle H) where
  toFun t := (t.1, t.2.neg)
  invFun t := (t.1, t.2.neg)
  left_inv t := Prod.ext rfl (TriangleSign.neg_neg t.2)
  right_inv t := Prod.ext rfl (TriangleSign.neg_neg t.2)

@[simp] theorem farUVAdj_apply (H : CheckerSurface) (c : H.Chamber) (s : TriangleSign) :
    H.farUVAdj (c, s) = (c, s.neg) := rfl

/-- Crossing the `nearIR` edge glues `(c, .plus)` to `(H.nearGluing c, .minus)`. -/
def nearIRAdj (H : CheckerSurface) : Equiv.Perm (Triangle H) where
  toFun
    | (c, .plus) => (H.nearGluing c, .minus)
    | (c, .minus) => (H.nearGluing.symm c, .plus)
  invFun
    | (c, .plus) => (H.nearGluing c, .minus)
    | (c, .minus) => (H.nearGluing.symm c, .plus)
  left_inv t := by
    rcases t with ⟨c, _ | _⟩ <;> simp
  right_inv t := by
    rcases t with ⟨c, _ | _⟩ <;> simp

@[simp] theorem nearIRAdj_plus (H : CheckerSurface) (c : H.Chamber) :
    H.nearIRAdj (c, .plus) = (H.nearGluing c, .minus) := rfl

@[simp] theorem nearIRAdj_minus (H : CheckerSurface) (c : H.Chamber) :
    H.nearIRAdj (c, .minus) = (H.nearGluing.symm c, .plus) := rfl

/-- Crossing the `midIR` edge glues `(c, .minus)` to `(H.midGluing c, .plus)`. -/
def midIRAdj (H : CheckerSurface) : Equiv.Perm (Triangle H) where
  toFun
    | (c, .minus) => (H.midGluing c, .plus)
    | (c, .plus) => (H.midGluing.symm c, .minus)
  invFun
    | (c, .minus) => (H.midGluing c, .plus)
    | (c, .plus) => (H.midGluing.symm c, .minus)
  left_inv t := by
    rcases t with ⟨c, _ | _⟩ <;> simp
  right_inv t := by
    rcases t with ⟨c, _ | _⟩ <;> simp

@[simp] theorem midIRAdj_minus (H : CheckerSurface) (c : H.Chamber) :
    H.midIRAdj (c, .minus) = (H.midGluing c, .plus) := rfl

@[simp] theorem midIRAdj_plus (H : CheckerSurface) (c : H.Chamber) :
    H.midIRAdj (c, .plus) = (H.midGluing.symm c, .minus) := rfl

/-- The triangle-adjacency involution across an edge of a given `EdgeColor`. -/
def edgeAdj (H : CheckerSurface) : EdgeColor → Equiv.Perm (Triangle H)
  | .nearIR => H.nearIRAdj
  | .midIR => H.midIRAdj
  | .farUV => H.farUVAdj

@[simp] theorem edgeAdj_nearIR (H : CheckerSurface) : H.edgeAdj .nearIR = H.nearIRAdj := rfl

@[simp] theorem edgeAdj_midIR (H : CheckerSurface) : H.edgeAdj .midIR = H.midIRAdj := rfl

@[simp] theorem edgeAdj_farUV (H : CheckerSurface) : H.edgeAdj .farUV = H.farUVAdj := rfl

/-- Every edge separates a `plus`-triangle from a `minus`-triangle (the checkerboard property). -/
theorem edgeAdj_snd (H : CheckerSurface) (col : EdgeColor) (t : Triangle H) :
    (H.edgeAdj col t).2 = t.2.neg := by
  rcases t with ⟨c, _ | _⟩ <;> cases col <;> rfl

theorem edgeAdj_sign_ne (H : CheckerSurface) (col : EdgeColor) (t : Triangle H) :
    (H.edgeAdj col t).2 ≠ t.2 := by
  rw [edgeAdj_snd]
  exact t.2.neg_ne

/-- Crossing any edge twice returns to the starting triangle. -/
theorem edgeAdj_involutive (H : CheckerSurface) (col : EdgeColor) :
    Function.Involutive (H.edgeAdj col) := by
  intro t
  rcases t with ⟨c, _ | _⟩ <;> cases col <;> simp

/-- The `3N` edges of a checker triangulated surface: one `nearIR`, one `midIR`, and one `farUV`
edge indexed by each chamber. -/
abbrev Edge (H : CheckerSurface) : Type :=
  H.Chamber × EdgeColor

theorem card_edge (H : CheckerSurface) :
    Fintype.card (Edge H) = 3 * numChambers H := by
  rw [Fintype.card_prod, card_edgeColor, mul_comm]
  rfl

/-- The ordered pair `(plusTriangle, minusTriangle)` of triangles sharing a given edge. -/
def edgeIncidentTriangles (H : CheckerSurface) : Edge H → Triangle H × Triangle H
  | (c, .farUV) => ((c, .plus), (c, .minus))
  | (c, .nearIR) => ((c, .plus), (H.nearGluing c, .minus))
  | (c, .midIR) => ((H.midGluing c, .plus), (c, .minus))

theorem edgeIncidentTriangles_signs (H : CheckerSurface) (e : Edge H) :
    (H.edgeIncidentTriangles e).1.2 = .plus ∧ (H.edgeIncidentTriangles e).2.2 = .minus := by
  rcases e with ⟨c, _ | _ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- Vertices of mixed color `nearIR-farUV`, corresponding to disjoint cycles of `nearGluing`. -/
abbrev NearIRFarUVVertex (H : CheckerSurface) : Type :=
  Quotient (SameCycle.setoid H.nearGluing)

/-- Vertices of mixed color `midIR-farUV`, corresponding to disjoint cycles of `midGluing`. -/
abbrev MidIRFarUVVertex (H : CheckerSurface) : Type :=
  Quotient (SameCycle.setoid H.midGluing)

/-- Vertices of mixed color `nearIR-midIR` indexed via `plus`-triangles, corresponding to
disjoint cycles of `midGluing * nearGluing`. -/
abbrev NearIRMidIRVertex (H : CheckerSurface) : Type :=
  Quotient (SameCycle.setoid (H.midGluing * H.nearGluing))

/-- Vertices of mixed color `nearIR-midIR` indexed via `minus`-triangles, corresponding to
disjoint cycles of `nearGluing * midGluing`. -/
abbrev NearIRMidIRMinusVertex (H : CheckerSurface) : Type :=
  Quotient (SameCycle.setoid (H.nearGluing * H.midGluing))

noncomputable instance instFintypeNearIRFarUVVertex (H : CheckerSurface) :
    Fintype (NearIRFarUVVertex H) :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (SameCycle H.nearGluing)))

noncomputable instance instDecidableEqNearIRFarUVVertex (H : CheckerSurface) :
    DecidableEq (NearIRFarUVVertex H) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle H.nearGluing)))

noncomputable instance instFintypeMidIRFarUVVertex (H : CheckerSurface) :
    Fintype (MidIRFarUVVertex H) :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (SameCycle H.midGluing)))

noncomputable instance instDecidableEqMidIRFarUVVertex (H : CheckerSurface) :
    DecidableEq (MidIRFarUVVertex H) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle H.midGluing)))

noncomputable instance instFintypeNearIRMidIRVertex (H : CheckerSurface) :
    Fintype (NearIRMidIRVertex H) :=
  @Quotient.fintype _ _ _
    (inferInstanceAs (DecidableRel (SameCycle (H.midGluing * H.nearGluing))))

noncomputable instance instDecidableEqNearIRMidIRVertex (H : CheckerSurface) :
    DecidableEq (NearIRMidIRVertex H) :=
  @Quotient.decidableEq _ _
    (inferInstanceAs (DecidableRel (SameCycle (H.midGluing * H.nearGluing))))

noncomputable instance instFintypeNearIRMidIRMinusVertex (H : CheckerSurface) :
    Fintype (NearIRMidIRMinusVertex H) :=
  @Quotient.fintype _ _ _
    (inferInstanceAs (DecidableRel (SameCycle (H.nearGluing * H.midGluing))))

noncomputable instance instDecidableEqNearIRMidIRMinusVertex (H : CheckerSurface) :
    DecidableEq (NearIRMidIRMinusVertex H) :=
  @Quotient.decidableEq _ _
    (inferInstanceAs (DecidableRel (SameCycle (H.nearGluing * H.midGluing))))

/-- Canonical bijection between the `plus`-triangle and `minus`-triangle descriptions of
`nearIR-midIR` vertices, induced by crossing the `nearIR` edge `c ↦ H.nearGluing c`. -/
def nearIRMidIRVertexEquivMinus (H : CheckerSurface) :
    NearIRMidIRVertex H ≃ NearIRMidIRMinusVertex H :=
  Quotient.congr H.nearGluing fun x y => by
    have hconj :
        H.nearGluing * (H.midGluing * H.nearGluing) * H.nearGluing⁻¹ =
          H.nearGluing * H.midGluing := by
      group
    change (H.midGluing * H.nearGluing).SameCycle x y ↔
      (H.nearGluing * H.midGluing).SameCycle (H.nearGluing x) (H.nearGluing y)
    rw [← hconj]
    simp

@[simp] theorem nearIRMidIRVertexEquivMinus_mk (H : CheckerSurface) (c : H.Chamber) :
    H.nearIRMidIRVertexEquivMinus (Quotient.mk _ c) = Quotient.mk _ (H.nearGluing c) := rfl

/-- The disjoint union of all vertices of a checker triangulated surface across the three
mixed vertex colors. -/
abbrev Vertex (H : CheckerSurface) : Type :=
  NearIRFarUVVertex H ⊕ MidIRFarUVVertex H ⊕ NearIRMidIRVertex H

/-- The mixed vertex color of a vertex in `Vertex H`. -/
def vertexColorOf {H : CheckerSurface} : Vertex H → VertexColor
  | .inl _ => .nearIR_farUV
  | .inr (.inl _) => .midIR_farUV
  | .inr (.inr _) => .nearIR_midIR

/-- The Euler characteristic `χ = V - E + F = V - N` of a checker triangulated surface
with `N` chambers, `3N` edges, and `2N` triangles. -/
noncomputable def eulerChar (H : CheckerSurface) : ℤ :=
  (Fintype.card (NearIRFarUVVertex H) : ℤ) +
    (Fintype.card (MidIRFarUVVertex H) : ℤ) +
    (Fintype.card (NearIRMidIRVertex H) : ℤ) -
    (numChambers H : ℤ)

/-- Euler's polyhedral formula `χ = V - E + F` for a checker triangulated surface. -/
theorem eulerChar_eq_polyhedral (H : CheckerSurface) :
    eulerChar H =
      (Fintype.card (Vertex H) : ℤ) - (Fintype.card (Edge H) : ℤ) +
        (Fintype.card (Triangle H) : ℤ) := by
  simp only [eulerChar, Fintype.card_sum, card_edge, card_triangle]
  push_cast
  ring

/-- Given an enumeration `e : H.Chamber ≃ Fin N`, the associated permutation triple in
`TauCeti.PermutationTriple N` with `σ0 = e.permCongr H.nearGluing` and
`σ1 = e.permCongr H.midGluing`. -/
def toPermutationTriple {N : ℕ} (H : CheckerSurface) (e : H.Chamber ≃ Fin N) :
    TauCeti.PermutationTriple N :=
  TauCeti.PermutationTriple.ofTwo (e.permCongr H.nearGluing) (e.permCongr H.midGluing)

/-- The bipartite ribbon graph (dessin d'enfants) associated with a checker triangulated surface
equipped with a chamber enumeration `e : H.Chamber ≃ Fin N`. -/
def toBipartiteRibbonGraph {N : ℕ} (H : CheckerSurface) (e : H.Chamber ≃ Fin N) :
    TauCeti.BipartiteRibbonGraph :=
  (H.toPermutationTriple e).ribbonGraph

private theorem natCard_quotient_sameCycle_permCongr {α β : Type*}
    (e : α ≃ β) (σ : Equiv.Perm α) :
    Nat.card (Quotient (SameCycle.setoid (e.permCongr σ))) =
      Nat.card (Quotient (SameCycle.setoid σ)) := by
  refine Nat.card_congr (Quotient.congr e fun x y => ?_).symm
  have hsc : Function.Semiconj e σ (e.permCongr σ) := fun z => by simp
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, (Function.Semiconj.perm_zpow_right hsc k x).symm⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, e.injective ((Function.Semiconj.perm_zpow_right hsc k x).trans hk)⟩

/-- The Euler characteristic of `H.toPermutationTriple e` equals `H.eulerChar`. -/
theorem eulerChar_toPermutationTriple {N : ℕ} (H : CheckerSurface) (e : H.Chamber ≃ Fin N) :
    (H.toPermutationTriple e).eulerChar = H.eulerChar := by
  rw [TauCeti.PermutationTriple.eulerChar_def, eulerChar]
  have h0 : TauCeti.orbitCount (H.toPermutationTriple e).σ0 =
      Fintype.card (NearIRFarUVVertex H) := by
    rw [TauCeti.orbitCount_def, ← Nat.card_eq_fintype_card]
    exact natCard_quotient_sameCycle_permCongr e H.nearGluing
  have h1 : TauCeti.orbitCount (H.toPermutationTriple e).σ1 =
      Fintype.card (MidIRFarUVVertex H) := by
    rw [TauCeti.orbitCount_def, ← Nat.card_eq_fintype_card]
    exact natCard_quotient_sameCycle_permCongr e H.midGluing
  have hinf : TauCeti.orbitCount (H.toPermutationTriple e).σinf =
      Fintype.card (NearIRMidIRVertex H) := by
    rw [toPermutationTriple, TauCeti.PermutationTriple.ofTwo_σinf, TauCeti.orbitCount_def,
      ← Nat.card_eq_fintype_card]
    have hmul : e.permCongr H.midGluing * e.permCongr H.nearGluing =
        e.permCongr (H.midGluing * H.nearGluing) := by
      ext x
      simp
    rw [hmul, ← natCard_quotient_sameCycle_permCongr e (H.midGluing * H.nearGluing)]
    refine Nat.card_congr (Quotient.congr (Equiv.refl (Fin N)) fun x y => ?_)
    change (e.permCongr (H.midGluing * H.nearGluing))⁻¹.SameCycle x y ↔
      (e.permCongr (H.midGluing * H.nearGluing)).SameCycle x y
    exact sameCycle_inv
  have hN : N = numChambers H :=
    (Fintype.card_fin N).symm.trans (Fintype.card_congr e).symm
  rw [h0, h1, hinf, hN]

/-- The Euler characteristic of `H.toBipartiteRibbonGraph e` equals `H.eulerChar`. -/
theorem eulerChar_toBipartiteRibbonGraph {N : ℕ} (H : CheckerSurface) (e : H.Chamber ≃ Fin N) :
    (H.toBipartiteRibbonGraph e).eulerChar = H.eulerChar := by
  rw [toBipartiteRibbonGraph, TauCeti.PermutationTriple.eulerChar_ribbonGraph,
    eulerChar_toPermutationTriple]

/-! ### Combinatorial isomorphisms and `\kop_N` -/

/-- A combinatorial isomorphism between two checker triangulated surfaces: a bijection
between chambers intertwining both `nearIR` and `midIR` gluing permutations. -/
@[ext]
structure Iso (H₁ H₂ : CheckerSurface) : Type where
  /-- Bijection between chambers. -/
  toEquiv : H₁.Chamber ≃ H₂.Chamber
  /-- Compatibility with `nearIR` gluing. -/
  map_nearGluing : ∀ c, toEquiv (H₁.nearGluing c) = H₂.nearGluing (toEquiv c)
  /-- Compatibility with `midIR` gluing. -/
  map_midGluing : ∀ c, toEquiv (H₁.midGluing c) = H₂.midGluing (toEquiv c)

namespace Iso

/-- Identity isomorphism of a checker triangulated surface. -/
def refl (H : CheckerSurface) : H.Iso H where
  toEquiv := Equiv.refl H.Chamber
  map_nearGluing _ := rfl
  map_midGluing _ := rfl

@[simp] theorem refl_toEquiv (H : CheckerSurface) : (refl H).toEquiv = Equiv.refl H.Chamber := rfl

/-- Inverse of a checker surface isomorphism. -/
def symm {H₁ H₂ : CheckerSurface} (f : H₁.Iso H₂) : H₂.Iso H₁ where
  toEquiv := f.toEquiv.symm
  map_nearGluing c := by
    apply f.toEquiv.injective
    simp [f.map_nearGluing]
  map_midGluing c := by
    apply f.toEquiv.injective
    simp [f.map_midGluing]

@[simp] theorem symm_toEquiv {H₁ H₂ : CheckerSurface} (f : H₁.Iso H₂) :
    f.symm.toEquiv = f.toEquiv.symm := rfl

/-- Composition of checker surface isomorphisms. -/
def trans {H₁ H₂ H₃ : CheckerSurface} (f : H₁.Iso H₂) (g : H₂.Iso H₃) : H₁.Iso H₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_nearGluing c := by
    simp [f.map_nearGluing, g.map_nearGluing]
  map_midGluing c := by
    simp [f.map_midGluing, g.map_midGluing]

@[simp] theorem trans_toEquiv {H₁ H₂ H₃ : CheckerSurface} (f : H₁.Iso H₂) (g : H₂.Iso H₃) :
    (f.trans g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

/-- An isomorphism induces a bijection on triangles preserving triangle signs. -/
def toTriangleEquiv {H₁ H₂ : CheckerSurface} (f : H₁.Iso H₂) :
    Triangle H₁ ≃ Triangle H₂ :=
  f.toEquiv.prodCongr (Equiv.refl TriangleSign)

/-- An isomorphism induces a bijection on edges preserving edge colors. -/
def toEdgeEquiv {H₁ H₂ : CheckerSurface} (f : H₁.Iso H₂) :
    Edge H₁ ≃ Edge H₂ :=
  f.toEquiv.prodCongr (Equiv.refl EdgeColor)

/-- Isomorphic checker surfaces have the same number of chambers. -/
theorem numChambers_eq {H₁ H₂ : CheckerSurface} (f : H₁.Iso H₂) :
    numChambers H₁ = numChambers H₂ :=
  Fintype.card_congr f.toEquiv

instance instDecidableEq {H₁ H₂ : CheckerSurface} : DecidableEq (H₁.Iso H₂) :=
  fun f g =>
    if h : f.toEquiv = g.toEquiv then
      isTrue (Iso.ext h)
    else
      isFalse (fun hfg => h (congrArg Iso.toEquiv hfg))

noncomputable instance instFintype {H₁ H₂ : CheckerSurface} : Fintype (H₁.Iso H₂) :=
  Fintype.ofInjective Iso.toEquiv fun _ _ h => Iso.ext h

end Iso

/-- The automorphism group `Aut(H)` of a checker triangulated surface `H`. -/
abbrev Aut (H : CheckerSurface) : Type :=
  H.Iso H

instance instGroupAut (H : CheckerSurface) : Group (Aut H) where
  one := Iso.refl H
  mul f g := g.trans f
  inv := Iso.symm
  mul_assoc _ _ _ := Iso.ext (Equiv.trans_assoc _ _ _)
  one_mul _ := Iso.ext (Equiv.trans_refl _)
  mul_one _ := Iso.ext (Equiv.refl_trans _)
  inv_mul_cancel _ := Iso.ext (Equiv.symm_trans_self _)

@[simp] theorem Aut.one_toEquiv (H : CheckerSurface) :
    (1 : Aut H).toEquiv = Equiv.refl H.Chamber := rfl

@[simp] theorem Aut.mul_toEquiv {H : CheckerSurface} (f g : Aut H) :
    (f * g).toEquiv = g.toEquiv.trans f.toEquiv := rfl

@[simp] theorem Aut.inv_toEquiv {H : CheckerSurface} (f : Aut H) :
    f⁻¹.toEquiv = f.toEquiv.symm := rfl

/-- The setoid of combinatorial isomorphism on checker surfaces with `N` chambers. -/
def isoSetoid (N : ℕ) : Setoid { H : CheckerSurface // numChambers H = N } where
  r H₁ H₂ := Nonempty (H₁.1.Iso H₂.1)
  iseqv :=
    { refl := fun H => ⟨Iso.refl H.1⟩
      symm := fun ⟨f⟩ => ⟨f.symm⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩ }

end CheckerSurface

/-- The set `\kop_N` of unlabeled checker triangulated surfaces with `2N` triangles
(`N` chambers), defined up to combinatorial isomorphism. -/
abbrev UnlabeledCheckerSurface (N : ℕ) : Type 1 :=
  Quotient (CheckerSurface.isoSetoid N)

/-! ### Section 6: Chambers and labelings (Observation 2) -/

/-- A checker triangulated surface equipped with a chamber labeling `Chamber ≃ Fin N`. -/
structure ChamberLabeledSurface (N : ℕ) : Type 1 where
  /-- The underlying checker triangulated surface. -/
  surface : CheckerSurface
  /-- Enumeration of the `N` chambers by `Fin N`. -/
  label : surface.Chamber ≃ Fin N

namespace ChamberLabeledSurface

/-- A labeled checker surface of size `N` automatically has `N` chambers. -/
@[simp] theorem numChambers_eq {N : ℕ} (L : ChamberLabeledSurface N) :
    L.surface.numChambers = N :=
  (Fintype.card_congr L.label).trans (Fintype.card_fin N)

/-- A label-preserving isomorphism between two labeled checker triangulated surfaces. -/
@[ext]
structure LabeledIso {N : ℕ} (L₁ L₂ : ChamberLabeledSurface N) : Type where
  /-- Isomorphism of the underlying checker surfaces. -/
  toIso : L₁.surface.Iso L₂.surface
  /-- Compatibility with chamber labelings. -/
  map_label : ∀ c, L₂.label (toIso.toEquiv c) = L₁.label c

namespace LabeledIso

/-- Identity labeled isomorphism. -/
def refl {N : ℕ} (L : ChamberLabeledSurface N) : L.LabeledIso L where
  toIso := CheckerSurface.Iso.refl L.surface
  map_label _ := rfl

/-- Inverse of a labeled isomorphism. -/
def symm {N : ℕ} {L₁ L₂ : ChamberLabeledSurface N} (f : L₁.LabeledIso L₂) :
    L₂.LabeledIso L₁ where
  toIso := f.toIso.symm
  map_label c := by
    have h := f.map_label (f.toIso.toEquiv.symm c)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of labeled isomorphisms. -/
def trans {N : ℕ} {L₁ L₂ L₃ : ChamberLabeledSurface N}
    (f : L₁.LabeledIso L₂) (g : L₂.LabeledIso L₃) : L₁.LabeledIso L₃ where
  toIso := f.toIso.trans g.toIso
  map_label c := by
    simp [g.map_label, f.map_label]

/-- Any two label-preserving isomorphisms between the same labeled surfaces coincide. -/
instance instSubsingleton {N : ℕ} (L₁ L₂ : ChamberLabeledSurface N) :
    Subsingleton (L₁.LabeledIso L₂) where
  allEq f g := by
    ext c
    apply L₂.label.injective
    rw [f.map_label, g.map_label]

end LabeledIso

/-- The canonical labeled checker surface on chamber set `Fin N` with identity labeling and
gluing permutations `u` (`nearIR`) and `v` (`midIR`). -/
def ofPermPair {N : ℕ} (u v : Equiv.Perm (Fin N)) : ChamberLabeledSurface N where
  surface :=
    { Chamber := Fin N
      nearGluing := u
      midGluing := v }
  label := Equiv.refl (Fin N)

@[simp] theorem ofPermPair_chamber {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (ofPermPair u v).surface.Chamber = Fin N := rfl

@[simp] theorem ofPermPair_nearGluing {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (ofPermPair u v).surface.nearGluing = u := rfl

@[simp] theorem ofPermPair_midGluing {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (ofPermPair u v).surface.midGluing = v := rfl

@[simp] theorem ofPermPair_label {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (ofPermPair u v).label = Equiv.refl (Fin N) := rfl

/-- The `(nearIR, midIR)` gluing permutation pair `(u, v) ∈ S_N × S_N` read off from a
labeled checker surface. -/
def toPermPair {N : ℕ} (L : ChamberLabeledSurface N) :
    Equiv.Perm (Fin N) × Equiv.Perm (Fin N) :=
  (L.label.permCongr L.surface.nearGluing, L.label.permCongr L.surface.midGluing)

@[simp] theorem toPermPair_ofPermPair {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (ofPermPair u v).toPermPair = (u, v) := by
  ext <;> rfl

/-- Every labeled checker surface `L` is canonically and uniquely `LabeledIso` to
`ofPermPair L.toPermPair.1 L.toPermPair.2` via `L.label`. -/
def isoOfPermPair {N : ℕ} (L : ChamberLabeledSurface N) :
    L.LabeledIso (ofPermPair L.toPermPair.1 L.toPermPair.2) where
  toIso :=
    { toEquiv := L.label
      map_nearGluing := fun c => by
        change L.label (L.surface.nearGluing c) =
          (L.label.permCongr L.surface.nearGluing) (L.label c)
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      map_midGluing := fun c => by
        change L.label (L.surface.midGluing c) =
          (L.label.permCongr L.surface.midGluing) (L.label c)
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] }
  map_label _ := rfl

/-- Label-preservingly isomorphic labeled checker surfaces determine the same `(u, v)` pair. -/
theorem LabeledIso.toPermPair_eq {N : ℕ} {L₁ L₂ : ChamberLabeledSurface N}
    (f : L₁.LabeledIso L₂) : L₁.toPermPair = L₂.toPermPair := by
  ext i
  · dsimp [toPermPair]
    have h1 : f.toIso.toEquiv (L₁.label.symm i) = L₂.label.symm i := by
      apply L₂.label.injective
      rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : L₁.label (L₁.surface.nearGluing (L₁.label.symm i)) =
        L₂.label (f.toIso.toEquiv (L₁.surface.nearGluing (L₁.label.symm i))) :=
      (f.map_label _).symm
    rw [h2, f.toIso.map_nearGluing, h1]
  · dsimp [toPermPair]
    have h1 : f.toIso.toEquiv (L₁.label.symm i) = L₂.label.symm i := by
      apply L₂.label.injective
      rw [f.map_label, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 : L₁.label (L₁.surface.midGluing (L₁.label.symm i)) =
        L₂.label (f.toIso.toEquiv (L₁.surface.midGluing (L₁.label.symm i))) :=
      (f.map_label _).symm
    rw [h2, f.toIso.map_midGluing, h1]

/-- Two labeled checker surfaces are label-preservingly isomorphic if and only if they have
the same `(nearIR, midIR)` permutation pair in `S_N × S_N`. -/
theorem nonempty_labeledIso_iff {N : ℕ} (L₁ L₂ : ChamberLabeledSurface N) :
    Nonempty (L₁.LabeledIso L₂) ↔ L₁.toPermPair = L₂.toPermPair := by
  constructor
  · rintro ⟨f⟩
    exact f.toPermPair_eq
  · intro h
    have h' :
        ofPermPair L₁.toPermPair.1 L₁.toPermPair.2 =
          ofPermPair L₂.toPermPair.1 L₂.toPermPair.2 := by
      rw [Prod.ext_iff] at h
      rw [h.1, h.2]
    refine ⟨L₁.isoOfPermPair.trans ?_⟩
    rw [h']
    exact L₂.isoOfPermPair.symm

/-- Setoid of label-preserving isomorphism on `ChamberLabeledSurface N`. -/
def setoid (N : ℕ) : Setoid (ChamberLabeledSurface N) where
  r L₁ L₂ := Nonempty (L₁.LabeledIso L₂)
  iseqv :=
    { refl := fun L => ⟨LabeledIso.refl L⟩
      symm := fun ⟨f⟩ => ⟨f.symm⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩ }

end ChamberLabeledSurface

/-- The set `\wh\kop_N` of labeled checker triangulated surfaces with `N` chambers,
quotiented by label-preserving isomorphisms. -/
abbrev LabeledCheckerSurface (N : ℕ) : Type 1 :=
  Quotient (ChamberLabeledSurface.setoid N)

/-- Forgetful map from labeled checker surfaces `\wh\kop_N` to unlabeled checker surfaces
`\kop_N`. -/
def LabeledCheckerSurface.toUnlabeled {N : ℕ} :
    LabeledCheckerSurface N → UnlabeledCheckerSurface N :=
  Quotient.map
    (fun L => ⟨L.surface, L.numChambers_eq⟩)
    (fun _ _ ⟨f⟩ => ⟨f.toIso⟩)

/-- **Observation 2** (Section 6 of Neretin, `arXiv:2509.07148v1`):
There is a canonical one-to-one correspondence between pairs `(u, v) ∈ S_N × S_N` and labeled
checker triangulated surfaces `\wh\kop_N`. -/
def permPairEquivLabeledCheckerSurface (N : ℕ) :
    Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ≃ LabeledCheckerSurface N where
  toFun p := Quotient.mk _ (ChamberLabeledSurface.ofPermPair p.1 p.2)
  invFun := Quotient.lift ChamberLabeledSurface.toPermPair
    fun _ _ ⟨f⟩ => f.toPermPair_eq
  left_inv _ := by ext <;> rfl
  right_inv q := Quotient.inductionOn q fun L =>
    Quotient.sound ⟨L.isoOfPermPair.symm⟩

@[simp] theorem permPairEquivLabeledCheckerSurface_apply {N : ℕ}
    (p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :
    permPairEquivLabeledCheckerSurface N p =
      Quotient.mk _ (ChamberLabeledSurface.ofPermPair p.1 p.2) := rfl

@[simp] theorem permPairEquivLabeledCheckerSurface_symm_mk {N : ℕ}
    (L : ChamberLabeledSurface N) :
    (permPairEquivLabeledCheckerSurface N).symm (Quotient.mk _ L) = L.toPermPair := rfl

/-! ### Section 7: Checker triangulated surfaces and disjoint cycles (Observation 3) -/

namespace CheckerSurface

/-- Two-step `nearIR-farUV` vertex cycle permutation on chambers (`nearIRAdj ∘ farUVAdj` on
`minus`-triangles, counterclockwise in `checker.6` / `vertex.1`): from `(c, .minus)`, cross the
`farUV` diagonal to `(c, .plus)` and then cross the `nearIR` edge to `(H.nearGluing c, .minus)`. -/
def nearIRFarUVCycleStep (H : CheckerSurface) : Equiv.Perm H.Chamber :=
  H.nearGluing

theorem nearIRFarUVCycleStep_via_triangles (H : CheckerSurface) (c : H.Chamber) :
    H.nearIRAdj (H.farUVAdj (c, .minus)) = (H.nearIRFarUVCycleStep c, .minus) := rfl

/-- Two-step `midIR-farUV` vertex cycle permutation on chambers (`midIRAdj ∘ farUVAdj` on
`plus`-triangles, labeled clockwise in Section 7 prose; see `README.md#formalization-notes` §3):
from `(c, .plus)`,
cross the `farUV` diagonal to `(c, .minus)` and then cross the `midIR` edge to
`(H.midGluing c, .plus)`. -/
def midIRFarUVCycleStep (H : CheckerSurface) : Equiv.Perm H.Chamber :=
  H.midGluing

theorem midIRFarUVCycleStep_via_triangles (H : CheckerSurface) (c : H.Chamber) :
    H.midIRAdj (H.farUVAdj (c, .plus)) = (H.midIRFarUVCycleStep c, .plus) := rfl

/-- Two-step `nearIR-midIR` vertex cycle permutation on `plus`-triangles (`midIRAdj ∘ nearIRAdj`
on `plus`-triangles, labeled counterclockwise in Section 7 prose; see
`README.md#formalization-notes` §3): from
`(c, .plus)`, cross the `nearIR` edge to `(H.nearGluing c, .minus)` and then cross the `midIR`
edge to `((H.midGluing * H.nearGluing) c, .plus)`. -/
def nearIRMidIRPlusCycleStep (H : CheckerSurface) : Equiv.Perm H.Chamber :=
  H.midGluing * H.nearGluing

theorem nearIRMidIRPlusCycleStep_via_triangles (H : CheckerSurface) (c : H.Chamber) :
    H.midIRAdj (H.nearIRAdj (c, .plus)) = (H.nearIRMidIRPlusCycleStep c, .plus) := rfl

/-- Two-step `nearIR-midIR` vertex cycle permutation on `minus`-triangles (`nearIRAdj ∘ midIRAdj`
on `minus`-triangles): from `(c, .minus)`, cross the `midIR` edge to `(H.midGluing c, .plus)` and
then cross the `nearIR` edge to `((H.nearGluing * H.midGluing) c, .minus)`. -/
def nearIRMidIRMinusCycleStep (H : CheckerSurface) : Equiv.Perm H.Chamber :=
  H.nearGluing * H.midGluing

theorem nearIRMidIRMinusCycleStep_via_triangles (H : CheckerSurface) (c : H.Chamber) :
    H.nearIRAdj (H.midIRAdj (c, .minus)) = (H.nearIRMidIRMinusCycleStep c, .minus) := rfl

end CheckerSurface

section Observation3

private lemma isCycleOn_image_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α)
    {s : Set α} (hs : σ.IsCycleOn s) :
    (e.permCongr σ).IsCycleOn (e '' s) := by
  rcases hs with ⟨hbij, hsub⟩
  refine ⟨?_, ?_⟩
  · refine ⟨fun b hb => ?_, (e.permCongr σ).injective.injOn, fun b hb => ?_⟩
    · rcases hb with ⟨a, ha, rfl⟩
      refine ⟨σ a, hbij.mapsTo ha, ?_⟩
      simp [Equiv.permCongr_apply]
    · rcases hb with ⟨a, ha, rfl⟩
      obtain ⟨a₀, ha₀, rfl⟩ := hbij.surjOn ha
      refine ⟨e a₀, ⟨a₀, ha₀, rfl⟩, ?_⟩
      simp [Equiv.permCongr_apply]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (Equiv.Perm.sameCycle_permCongr σ e).mpr (hsub hx hy)

/-- **Observation 3 (part 1)**: On any labeled checker surface `L : ChamberLabeledSurface N` with
`(u, v) = L.toPermPair`, the chamber labeling `L.label` intertwines the two-step `nearIR-farUV`
cycle permutation `nearIRAdj ∘ farUVAdj` on `minus`-triangles (`L.surface.nearIRFarUVCycleStep`)
with `u = L.toPermPair.1`, and two chambers `c₁, c₂` lie in the same `nearIR-farUV` vertex cycle
if and only if `u.SameCycle (L.label c₁) (L.label c₂)`. -/
theorem obs3_nearIRFarUV_cycle {N : ℕ} (L : ChamberLabeledSurface N) (c₁ c₂ : L.surface.Chamber) :
    L.label (L.surface.nearIRFarUVCycleStep c₁) = L.toPermPair.1 (L.label c₁) ∧
      L.label (L.surface.nearIRAdj (L.surface.farUVAdj (c₁, .minus))).1 =
        L.toPermPair.1 (L.label c₁) ∧
      (L.surface.nearIRFarUVCycleStep.SameCycle c₁ c₂ ↔
        L.toPermPair.1.SameCycle (L.label c₁) (L.label c₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · change L.label (L.surface.nearGluing c₁) =
      (L.label.permCongr L.surface.nearGluing) (L.label c₁)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · change L.label (L.surface.nearGluing c₁) =
      (L.label.permCongr L.surface.nearGluing) (L.label c₁)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · change L.surface.nearGluing.SameCycle c₁ c₂ ↔
      (L.label.permCongr L.surface.nearGluing).SameCycle (L.label c₁) (L.label c₂)
    exact (Equiv.Perm.sameCycle_permCongr L.surface.nearGluing L.label).symm

/-- **Observation 3 (part 2)**: On any labeled checker surface `L : ChamberLabeledSurface N` with
`(u, v) = L.toPermPair`, the chamber labeling `L.label` intertwines the two-step `midIR-farUV`
cycle permutation `midIRAdj ∘ farUVAdj` on `plus`-triangles (`L.surface.midIRFarUVCycleStep`) with
`v = L.toPermPair.2`, and two chambers `c₁, c₂` lie in the same `midIR-farUV` vertex cycle if and
only if `v.SameCycle (L.label c₁) (L.label c₂)`. -/
theorem obs3_midIRFarUV_cycle {N : ℕ} (L : ChamberLabeledSurface N) (c₁ c₂ : L.surface.Chamber) :
    L.label (L.surface.midIRFarUVCycleStep c₁) = L.toPermPair.2 (L.label c₁) ∧
      L.label (L.surface.midIRAdj (L.surface.farUVAdj (c₁, .plus))).1 =
        L.toPermPair.2 (L.label c₁) ∧
      (L.surface.midIRFarUVCycleStep.SameCycle c₁ c₂ ↔
        L.toPermPair.2.SameCycle (L.label c₁) (L.label c₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · change L.label (L.surface.midGluing c₁) =
      (L.label.permCongr L.surface.midGluing) (L.label c₁)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · change L.label (L.surface.midGluing c₁) =
      (L.label.permCongr L.surface.midGluing) (L.label c₁)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · change L.surface.midGluing.SameCycle c₁ c₂ ↔
      (L.label.permCongr L.surface.midGluing).SameCycle (L.label c₁) (L.label c₂)
    exact (Equiv.Perm.sameCycle_permCongr L.surface.midGluing L.label).symm

/-- **Observation 3 (part 3a)**: On any labeled checker surface `L : ChamberLabeledSurface N` with
`(u, v) = L.toPermPair`, the chamber labeling `L.label` intertwines the two-step `nearIR-midIR`
cycle permutation `midIRAdj ∘ nearIRAdj` on `plus`-triangles (`L.surface.nearIRMidIRPlusCycleStep`)
with `v * u = L.toPermPair.2 * L.toPermPair.1`, and two `plus`-triangles `(c₁, .plus)` and
`(c₂, .plus)` lie in the same `nearIR-midIR` vertex cycle if and only if
`(v * u).SameCycle (L.label c₁) (L.label c₂)`. -/
theorem obs3_nearIRMidIR_plus_cycle {N : ℕ} (L : ChamberLabeledSurface N)
    (c₁ c₂ : L.surface.Chamber) :
    L.label (L.surface.midIRAdj (L.surface.nearIRAdj (c₁, .plus))).1 =
        (L.toPermPair.2 * L.toPermPair.1) (L.label c₁) ∧
      (L.surface.midIRAdj (L.surface.nearIRAdj (c₁, .plus))).2 = .plus ∧
      (L.surface.nearIRMidIRPlusCycleStep.SameCycle c₁ c₂ ↔
        (L.toPermPair.2 * L.toPermPair.1).SameCycle (L.label c₁) (L.label c₂)) := by
  have hmul : L.toPermPair.2 * L.toPermPair.1 =
      L.label.permCongr L.surface.nearIRMidIRPlusCycleStep := by
    ext i
    simp [ChamberLabeledSurface.toPermPair, CheckerSurface.nearIRMidIRPlusCycleStep,
      Equiv.permCongr_apply]
  refine ⟨?_, rfl, ?_⟩
  · change L.label (L.surface.nearIRMidIRPlusCycleStep c₁) =
      (L.toPermPair.2 * L.toPermPair.1) (L.label c₁)
    rw [hmul, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · rw [hmul]
    exact (Equiv.Perm.sameCycle_permCongr L.surface.nearIRMidIRPlusCycleStep L.label).symm

/-- **Observation 3 (part 3b)**: On any labeled checker surface `L : ChamberLabeledSurface N` with
`(u, v) = L.toPermPair`, the chamber labeling `L.label` intertwines the two-step `nearIR-midIR`
cycle permutation `nearIRAdj ∘ midIRAdj` on `minus`-triangles
(`L.surface.nearIRMidIRMinusCycleStep`) with `u * v = L.toPermPair.1 * L.toPermPair.2`, and two
`minus`-triangles `(c₁, .minus)` and `(c₂, .minus)` lie in the same `nearIR-midIR` vertex cycle if
and only if `(u * v).SameCycle (L.label c₁) (L.label c₂)`. -/
theorem obs3_nearIRMidIR_minus_cycle {N : ℕ} (L : ChamberLabeledSurface N)
    (c₁ c₂ : L.surface.Chamber) :
    L.label (L.surface.nearIRAdj (L.surface.midIRAdj (c₁, .minus))).1 =
        (L.toPermPair.1 * L.toPermPair.2) (L.label c₁) ∧
      (L.surface.nearIRAdj (L.surface.midIRAdj (c₁, .minus))).2 = .minus ∧
      (L.surface.nearIRMidIRMinusCycleStep.SameCycle c₁ c₂ ↔
        (L.toPermPair.1 * L.toPermPair.2).SameCycle (L.label c₁) (L.label c₂)) := by
  have hmul : L.toPermPair.1 * L.toPermPair.2 =
      L.label.permCongr L.surface.nearIRMidIRMinusCycleStep := by
    ext i
    simp [ChamberLabeledSurface.toPermPair, CheckerSurface.nearIRMidIRMinusCycleStep,
      Equiv.permCongr_apply]
  refine ⟨?_, rfl, ?_⟩
  · change L.label (L.surface.nearIRMidIRMinusCycleStep c₁) =
      (L.toPermPair.1 * L.toPermPair.2) (L.label c₁)
    rw [hmul, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  · rw [hmul]
    exact (Equiv.Perm.sameCycle_permCongr L.surface.nearIRMidIRMinusCycleStep L.label).symm

/-- **Observation 3** (`\label{obs:cycles}` in Section 7 of Neretin, `arXiv:2509.07148v1`):
For any chamber-labeled checker surface `L : ChamberLabeledSurface N` with corresponding
permutation pair `(u, v) = L.toPermPair ∈ S_N × S_N`, the sets of chamber labels
`L.label '' {c | Quotient.mk _ c = b}` around `nearIR-farUV` vertices, `midIR-farUV` vertices,
`plus`-triangles at `nearIR-midIR` vertices, and `minus`-triangles at `nearIR-midIR` vertices are
respectively disjoint cycles (`Equiv.Perm.IsCycleOn`) of `u`, `v`, `v * u`, and `u * v`. -/
theorem observation3_cycles {N : ℕ} (L : ChamberLabeledSurface N) :
    (∀ b : L.surface.NearIRFarUVVertex,
        L.toPermPair.1.IsCycleOn
          (L.label '' (Quotient.mk (SameCycle.setoid L.surface.nearGluing) ⁻¹' {b}))) ∧
      (∀ b : L.surface.MidIRFarUVVertex,
        L.toPermPair.2.IsCycleOn
          (L.label '' (Quotient.mk (SameCycle.setoid L.surface.midGluing) ⁻¹' {b}))) ∧
      (∀ b : L.surface.NearIRMidIRVertex,
        (L.toPermPair.2 * L.toPermPair.1).IsCycleOn
          (L.label ''
            (Quotient.mk (SameCycle.setoid (L.surface.midGluing * L.surface.nearGluing)) ⁻¹'
              {b}))) ∧
      (∀ b : L.surface.NearIRMidIRMinusVertex,
        (L.toPermPair.1 * L.toPermPair.2).IsCycleOn
          (L.label ''
            (Quotient.mk (SameCycle.setoid (L.surface.nearGluing * L.surface.midGluing)) ⁻¹'
              {b}))) := by
  have hmulPlus : L.toPermPair.2 * L.toPermPair.1 =
      L.label.permCongr (L.surface.midGluing * L.surface.nearGluing) := by
    ext i
    simp [ChamberLabeledSurface.toPermPair, Equiv.permCongr_apply]
  have hmulMinus : L.toPermPair.1 * L.toPermPair.2 =
      L.label.permCongr (L.surface.nearGluing * L.surface.midGluing) := by
    ext i
    simp [ChamberLabeledSurface.toPermPair, Equiv.permCongr_apply]
  refine ⟨fun b => isCycleOn_image_permCongr L.label L.surface.nearGluing
      (Equiv.Perm.isCycleOn_preimage_quotientMk L.surface.nearGluing b),
    fun b => isCycleOn_image_permCongr L.label L.surface.midGluing
      (Equiv.Perm.isCycleOn_preimage_quotientMk L.surface.midGluing b),
    fun b => hmulPlus ▸ isCycleOn_image_permCongr L.label
      (L.surface.midGluing * L.surface.nearGluing)
      (Equiv.Perm.isCycleOn_preimage_quotientMk (L.surface.midGluing * L.surface.nearGluing) b),
    fun b => hmulMinus ▸ isCycleOn_image_permCongr L.label
      (L.surface.nearGluing * L.surface.midGluing)
      (Equiv.Perm.isCycleOn_preimage_quotientMk (L.surface.nearGluing * L.surface.midGluing) b)⟩

/-- Specialization of `observation3_cycles` to the canonical surface
`ChamberLabeledSurface.ofPermPair u v`. -/
theorem observation3_cycles_ofPermPair {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    (∀ b : (ChamberLabeledSurface.ofPermPair u v).surface.NearIRFarUVVertex,
        u.IsCycleOn (Quotient.mk (SameCycle.setoid u) ⁻¹' {b})) ∧
      (∀ b : (ChamberLabeledSurface.ofPermPair u v).surface.MidIRFarUVVertex,
        v.IsCycleOn (Quotient.mk (SameCycle.setoid v) ⁻¹' {b})) ∧
      (∀ b : (ChamberLabeledSurface.ofPermPair u v).surface.NearIRMidIRVertex,
        (v * u).IsCycleOn (Quotient.mk (SameCycle.setoid (v * u)) ⁻¹' {b})) ∧
      (∀ b : (ChamberLabeledSurface.ofPermPair u v).surface.NearIRMidIRMinusVertex,
        (u * v).IsCycleOn (Quotient.mk (SameCycle.setoid (u * v)) ⁻¹' {b})) := by
  rcases observation3_cycles (ChamberLabeledSurface.ofPermPair u v) with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  · have hb : u.IsCycleOn (id '' (Quotient.mk (SameCycle.setoid u) ⁻¹' {b})) := h₁ b
    rwa [Set.image_id] at hb
  · have hb : v.IsCycleOn (id '' (Quotient.mk (SameCycle.setoid v) ⁻¹' {b})) := h₂ b
    rwa [Set.image_id] at hb
  · have hb : (v * u).IsCycleOn (id '' (Quotient.mk (SameCycle.setoid (v * u)) ⁻¹' {b})) := h₃ b
    rwa [Set.image_id] at hb
  · have hb : (u * v).IsCycleOn (id '' (Quotient.mk (SameCycle.setoid (u * v)) ⁻¹' {b})) := h₄ b
    rwa [Set.image_id] at hb

end Observation3

end Papers.arxiv_2509_07148
