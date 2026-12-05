module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype
public import Papers.arxiv_2502_01650.Coords

/-!
# Infinitary Rubik's Cubes: Faces, Cells, Classifications, and Coupling

Cube faces (`Face`), unified cube cells (`Cell`, `EdgelessCube`, `EdgedCube`), cell classifications
(`IsCenter`, `IsCross`, `IsDiagonal`, `IsEdge`, `IsCorner`), and coupled edge/corner relations
(`AreCoupledEdgeCells`, `Cell.coupledEdgePartner`, `AreMutuallyAdjacentCorners`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_01650.Face`: the six cube faces (`right`, `left`, `up`, `down`, `front`,
  `back`) and `Face.opposite`.
* `Papers.arxiv_2502_01650.Cell`, `Papers.arxiv_2502_01650.EdgelessCube`,
  `Papers.arxiv_2502_01650.EdgedCube`, `Papers.arxiv_2502_01650.EvenEdgelessCube`,
  `Papers.arxiv_2502_01650.EvenEdgedCube`: unified cube cell representation across parities and
  edgeless/edged variations.
* `Papers.arxiv_2502_01650.Cell.IsCenter`, `Papers.arxiv_2502_01650.Cell.IsCross`,
  `Papers.arxiv_2502_01650.Cell.IsDiagonal`, `Papers.arxiv_2502_01650.Cell.IsEdge`,
  `Papers.arxiv_2502_01650.Cell.IsCorner`: geometric cell classifications.
* `Papers.arxiv_2502_01650.AreCoupledEdgeCells`,
  `Papers.arxiv_2502_01650.Cell.coupledEdgePartner`,
  `Papers.arxiv_2502_01650.AreMutuallyAdjacentCorners`: coupled edge partners and corner triples.

## Source correspondence

* `sec:definitions` (`arXiv:2502.01650v1`, Section 2, lines 105–155): $\mathcal{Q}_L$ and
  $\bar{\mathcal{Q}}_L$, even variations, and cell types.
* `lemma:color_coupling` setup (`arXiv:2502.01650v1`, Section 4, lines 261–263): coupled edge
  partners and mutually adjacent corner triples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01650

universe u

/-- One of the six faces of the Rubik's cube, specified by its normal `axis` and `sign`. -/
@[ext]
structure Face where
  /-- Normal coordinate axis of the face. -/
  axis : Axis
  /-- Formal sign (`pos` for `+∞`, `neg` for `-∞`) of the face plane along `axis`. -/
  sign : Sign
  deriving DecidableEq, Fintype, Repr

namespace Face

/-- The Right face (`x = +∞`). -/
def right : Face := ⟨.x, .pos⟩
/-- The Left face (`x = -∞`). -/
def left : Face := ⟨.x, .neg⟩
/-- The Up face (`y = +∞`). -/
def up : Face := ⟨.y, .pos⟩
/-- The Down face (`y = -∞`). -/
def down : Face := ⟨.y, .neg⟩
/-- The Front face (`z = +∞`). -/
def front : Face := ⟨.z, .pos⟩
/-- The Back face (`z = -∞`). -/
def back : Face := ⟨.z, .neg⟩

@[simp] theorem right_axis : right.axis = .x := rfl
@[simp] theorem right_sign : right.sign = .pos := rfl
@[simp] theorem left_axis : left.axis = .x := rfl
@[simp] theorem left_sign : left.sign = .neg := rfl
@[simp] theorem up_axis : up.axis = .y := rfl
@[simp] theorem up_sign : up.sign = .pos := rfl
@[simp] theorem down_axis : down.axis = .y := rfl
@[simp] theorem down_sign : down.sign = .neg := rfl
@[simp] theorem front_axis : front.axis = .z := rfl
@[simp] theorem front_sign : front.sign = .pos := rfl
@[simp] theorem back_axis : back.axis = .z := rfl
@[simp] theorem back_sign : back.sign = .neg := rfl
@[simp] theorem card : Fintype.card Face = 6 := by decide

/-- Opposite face obtained by negating `sign` along the same `axis`. -/
def opposite (f : Face) : Face := ⟨f.axis, -f.sign⟩

@[simp] theorem opposite_axis (f : Face) : f.opposite.axis = f.axis := rfl
@[simp] theorem opposite_sign (f : Face) : f.opposite.sign = -f.sign := rfl
@[simp] theorem opposite_opposite (f : Face) : f.opposite.opposite = f := by
  cases f; simp [opposite]

end Face

/-- A cell of an infinitary Rubik's cube of parity `p`, kind `k`, and layer index type `L`,
consisting of an ambient location `coord : Axis → ExtCoord p L` together with the `face` carrying
the cell's sticker. -/
@[ext]
structure Cell (p : Parity) (k : CubeKind) (L : Type u) : Type u where
  /-- Ambient coordinates `(x, y, z)` in $\bar{L}^\dagger \times \bar{L}^\dagger \times
  \bar{L}^\dagger$. -/
  coord : Axis → ExtCoord p L
  /-- Face to which this cell belongs. -/
  face : Face
  /-- Compatibility of `coord` along `face.axis` with `face.sign`. -/
  coord_face : coord face.axis = face.sign.toExtCoord
  /-- For edgeless cubes, both tangential coordinates are strictly internal (`≠ ±∞`). -/
  inner_of_ne : k = .edgeless → ∀ i, i ≠ face.axis → (coord i).IsInner

/-- The odd edgeless infinitary Rubik's cube $\mathcal{Q}_L$. -/
abbrev EdgelessCube (L : Type u) : Type u := Cell .odd .edgeless L
/-- The odd edged infinitary Rubik's cube $\bar{\mathcal{Q}}_L$. -/
abbrev EdgedCube (L : Type u) : Type u := Cell .odd .edged L
/-- The even edgeless infinitary Rubik's cube. -/
abbrev EvenEdgelessCube (L : Type u) : Type u := Cell .even .edgeless L
/-- The even edged infinitary Rubik's cube. -/
abbrev EvenEdgedCube (L : Type u) : Type u := Cell .even .edged L

namespace Cell

/-- Decidable equality on `Cell p k L` inherited from `DecidableEq L`. -/
instance instDecidableEq {p : Parity} {k : CubeKind} {L : Type u} [DecidableEq L] :
    DecidableEq (Cell p k L) :=
  fun c₁ c₂ => decidable_of_iff (c₁.coord = c₂.coord ∧ c₁.face = c₂.face)
    ⟨fun ⟨hc, hf⟩ => Cell.ext hc hf, fun h => ⟨h ▸ rfl, h ▸ rfl⟩⟩

@[simp] theorem coord_face_isExtreme {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    (c.coord c.face.axis).IsExtreme := c.coord_face ▸ ExtCoord.isExtreme_toExtCoord c.face.sign

@[simp] theorem coord_face_not_isInner {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    ¬ (c.coord c.face.axis).IsInner := c.coord_face ▸ ExtCoord.not_isInner_toExtCoord c.face.sign

@[simp] theorem coord_edgeless_isInner_iff {p : Parity} {L : Type u} (c : Cell p .edgeless L)
    (i : Axis) : (c.coord i).IsInner ↔ i ≠ c.face.axis :=
  ⟨fun hi h => c.coord_face_not_isInner (h ▸ hi), c.inner_of_ne rfl i⟩

@[simp] theorem coord_edgeless_isExtreme_iff {p : Parity} {L : Type u} (c : Cell p .edgeless L)
    (i : Axis) : (c.coord i).IsExtreme ↔ i = c.face.axis := by
  rw [← ExtCoord.not_isInner_iff_isExtreme, coord_edgeless_isInner_iff, not_ne_iff]

/-- On an edgeless cube, a cell is uniquely determined by its ambient coordinates alone, since
`face.axis` is the unique coordinate equal to `±∞`. -/
theorem ext_coord_edgeless {p : Parity} {L : Type u} {c₁ c₂ : Cell p .edgeless L}
    (h : c₁.coord = c₂.coord) : c₁ = c₂ := by
  apply Cell.ext h
  have hax : c₁.face.axis = c₂.face.axis :=
    ((coord_edgeless_isExtreme_iff c₁ c₂.face.axis).mp (h ▸ c₂.coord_face_isExtreme)).symm
  apply Face.ext hax
  apply Sign.toExtCoord_injective (p := p) (L := L)
  rw [← c₁.coord_face, ← c₂.coord_face, h, hax]

/-- Constructor for an internal cell in the Front face `(x, y, +∞)`. -/
def mkFront {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) : Cell p k L where
  coord | .x => .inner x | .y => .inner y | .z => .posInf
  face := Face.front
  coord_face := rfl
  inner_of_ne := by intro _ i hi; cases i <;> simp at hi ⊢

@[simp] theorem mkFront_face {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) :
    (mkFront (k := k) x y).face = Face.front := rfl
@[simp] theorem mkFront_coord_x {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) :
    (mkFront (k := k) x y).coord .x = .inner x := rfl
@[simp] theorem mkFront_coord_y {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) :
    (mkFront (k := k) x y).coord .y = .inner y := rfl
@[simp] theorem mkFront_coord_z {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) :
    (mkFront (k := k) x y).coord .z = .posInf := rfl

/-- Constructor mapping a face `f` and its two tangential layer coordinates `(u, v)` (placed on
`f.axis.next` and `f.axis.prev`; for `Face.front`, these are `x` and `y`) to a `Cell`. -/
def ofFacePlane {p : Parity} {k : CubeKind} {L : Type u} (f : Face) (u v : Layer p L) :
    Cell p k L where
  coord i :=
    if i = f.axis then f.sign.toExtCoord else if i = f.axis.next then .inner u else .inner v
  face := f
  coord_face := by simp
  inner_of_ne := by intro _ i hi; split_ifs <;> simp_all

@[simp] theorem ofFacePlane_face {p : Parity} {k : CubeKind} {L : Type u} (f : Face)
    (u v : Layer p L) : (ofFacePlane (k := k) f u v).face = f := rfl
@[simp] theorem ofFacePlane_coord_axis {p : Parity} {k : CubeKind} {L : Type u} (f : Face)
    (u v : Layer p L) : (ofFacePlane (k := k) f u v).coord f.axis = f.sign.toExtCoord := by
  simp [ofFacePlane]
@[simp] theorem ofFacePlane_coord_next {p : Parity} {k : CubeKind} {L : Type u} (f : Face)
    (u v : Layer p L) : (ofFacePlane (k := k) f u v).coord f.axis.next = .inner u := by
  simp [ofFacePlane]
@[simp] theorem ofFacePlane_coord_prev {p : Parity} {k : CubeKind} {L : Type u} (f : Face)
    (u v : Layer p L) : (ofFacePlane (k := k) f u v).coord f.axis.prev = .inner v := by
  simp [ofFacePlane, Axis.prev_ne_self f.axis, (Axis.next_ne_prev f.axis).symm]
@[simp] theorem ofFacePlane_front {p : Parity} {k : CubeKind} {L : Type u} (x y : Layer p L) :
    ofFacePlane (k := k) Face.front x y = mkFront x y := by
  refine Cell.ext ?_ rfl; ext i; cases i <;> rfl

/-- Constructor for an edged-cube cell on face `f` with tangential extended coordinates `u` (along
`f.axis.next`) and `v` (along `f.axis.prev`). -/
def mkEdgedFace {p : Parity} {L : Type u} (f : Face) (u v : ExtCoord p L) : Cell p .edged L where
  coord i := if i = f.axis then f.sign.toExtCoord else if i = f.axis.next then u else v
  face := f
  coord_face := by simp
  inner_of_ne h := by cases h

@[simp] theorem mkEdgedFace_face {p : Parity} {L : Type u} (f : Face) (u v : ExtCoord p L) :
    (mkEdgedFace f u v).face = f := rfl
@[simp] theorem mkEdgedFace_coord_axis {p : Parity} {L : Type u} (f : Face) (u v : ExtCoord p L) :
    (mkEdgedFace f u v).coord f.axis = f.sign.toExtCoord := by simp [mkEdgedFace]
@[simp] theorem mkEdgedFace_coord_next {p : Parity} {L : Type u} (f : Face) (u v : ExtCoord p L) :
    (mkEdgedFace f u v).coord f.axis.next = u := by simp [mkEdgedFace]
@[simp] theorem mkEdgedFace_coord_prev {p : Parity} {L : Type u} (f : Face) (u v : ExtCoord p L) :
    (mkEdgedFace f u v).coord f.axis.prev = v := by
  simp [mkEdgedFace, Axis.prev_ne_self f.axis, (Axis.next_ne_prev f.axis).symm]

/-- Distinguished center cell of face `f` on an odd cube, with `0` in both tangential directions. -/
def centerOfFace {k : CubeKind} {L : Type u} (f : Face) : Cell .odd k L := ofFacePlane f 0 0

@[simp] theorem centerOfFace_face {k : CubeKind} {L : Type u} (f : Face) :
    (centerOfFace (k := k) (L := L) f).face = f := rfl
@[simp] theorem centerOfFace_coord_of_ne {k : CubeKind} {L : Type u} (f : Face) {i : Axis}
    (hi : i ≠ f.axis) : (centerOfFace (k := k) (L := L) f).coord i = 0 := by
  cases f with | mk ax s =>
  cases ax <;> cases i <;> simp_all [centerOfFace, ofFacePlane, ExtCoord.zero_odd_def]

/-- A cell is a *center* cell if both of its tangential coordinates are `0`. -/
def IsCenter {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) : Prop :=
  ∀ i, i ≠ c.face.axis → (c.coord i).IsZero
/-- A cell is a *cross* cell if at least one of its coordinates is `0`. -/
def IsCross {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) : Prop :=
  ∃ i, (c.coord i).IsZero
/-- A cell is a *diagonal* cell if its two tangential coordinates are equal or opposite. -/
def IsDiagonal {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) : Prop :=
  ∀ i j, i ≠ c.face.axis → j ≠ c.face.axis → c.coord i = c.coord j ∨ c.coord i = -(c.coord j)
/-- A cell is an *edge* cell if exactly two of its three ambient coordinates are `±∞`. -/
def IsEdge {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) : Prop :=
  (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme).card = 2
/-- A cell is a *corner* cell if all three of its ambient coordinates are `±∞`. -/
def IsCorner {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) : Prop :=
  ∀ i : Axis, (c.coord i).IsExtreme

/-- Unconditional decidability of `Cell.IsEdge` (independent of `DecidableEq L`). -/
instance instDecidableIsEdge {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    Decidable c.IsEdge := by unfold IsEdge; infer_instance
/-- Unconditional decidability of `Cell.IsCorner` (independent of `DecidableEq L`). -/
instance instDecidableIsCorner {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    Decidable c.IsCorner := by unfold IsCorner; infer_instance

theorem isCenter_def {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsCenter ↔ ∀ i, i ≠ c.face.axis → (c.coord i).IsZero := Iff.rfl
theorem isCross_def {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsCross ↔ ∃ i, (c.coord i).IsZero := Iff.rfl
theorem isDiagonal_def {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsDiagonal ↔ ∀ i j, i ≠ c.face.axis → j ≠ c.face.axis →
      c.coord i = c.coord j ∨ c.coord i = -(c.coord j) := Iff.rfl
theorem isEdge_def {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsEdge ↔ (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme).card = 2 := Iff.rfl
theorem isCorner_def {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsCorner ↔ ∀ i : Axis, (c.coord i).IsExtreme := Iff.rfl

@[simp] theorem isCenter_centerOfFace {k : CubeKind} {L : Type u} (f : Face) :
    (centerOfFace (k := k) (L := L) f).IsCenter := by
  intro i hi
  rw [centerOfFace_coord_of_ne f (by simpa using hi)]
  exact ExtCoord.isZero_zero_odd

theorem IsCenter.parity_eq_odd {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsCenter) : p = .odd :=
  ((ExtCoord.isZero_iff_exists _).mp (hc c.face.axis.next (Axis.next_ne_self c.face.axis))).1

@[simp] theorem not_isCenter_even {k : CubeKind} {L : Type u} (c : Cell .even k L) :
    ¬ c.IsCenter := fun hc => Parity.noConfusion hc.parity_eq_odd

@[simp] theorem not_isCross_even {k : CubeKind} {L : Type u} (c : Cell .even k L) : ¬ c.IsCross :=
  fun ⟨i, hi⟩ => ExtCoord.not_isZero_even (c.coord i) hi

theorem IsCenter.isCross {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsCenter) : c.IsCross := ⟨c.face.axis.next, hc _ (Axis.next_ne_self _)⟩

theorem eq_centerOfFace_of_isCenter {k : CubeKind} {L : Type u} {c : Cell .odd k L}
    (hc : c.IsCenter) : c = centerOfFace c.face := by
  refine Cell.ext ?_ rfl; ext i
  by_cases hi : i = c.face.axis
  · subst hi; rw [c.coord_face]; simp [centerOfFace]
  · rw [centerOfFace_coord_of_ne c.face hi]; exact (ExtCoord.isZero_odd_iff _).mp (hc i hi)

theorem eq_of_isCenter_of_face_eq {p : Parity} {k : CubeKind} {L : Type u}
    {c₁ c₂ : Cell p k L} (hc₁ : c₁.IsCenter) (hc₂ : c₂.IsCenter) (hf : c₁.face = c₂.face) :
    c₁ = c₂ := by
  refine Cell.ext ?_ hf; ext i
  by_cases hi : i = c₁.face.axis
  · subst hi; rw [c₁.coord_face, hf, c₂.coord_face]
  · exact ExtCoord.eq_of_isZero (hc₁ i hi) (hc₂ i (hf ▸ hi))

/-- On an edgeless cube, `IsDiagonal` is equivalent to having any two distinct coordinates equal or
opposite. -/
theorem isDiagonal_edgeless_iff {p : Parity} {L : Type u} (c : Cell p .edgeless L) :
    c.IsDiagonal ↔ ∃ i j, i ≠ j ∧ (c.coord i = c.coord j ∨ c.coord i = -(c.coord j)) := by
  constructor
  · exact fun hd => ⟨_, _, Axis.next_ne_prev _,
      hd _ _ (Axis.next_ne_self _) (Axis.prev_ne_self _)⟩
  · rintro ⟨i, j, hij, hrel⟩ u v hu hv
    have hi : i ≠ c.face.axis := by
      rintro rfl
      have hj : (c.coord j).IsInner := (c.coord_edgeless_isInner_iff j).mpr hij.symm
      rcases hrel with heq | heq
      · exact c.coord_face_not_isInner (heq ▸ hj)
      · exact c.coord_face_not_isInner (heq ▸ (ExtCoord.isInner_neg_iff _).mpr hj)
    have hj : j ≠ c.face.axis := by
      rintro rfl
      have hi' : (c.coord i).IsInner := (c.coord_edgeless_isInner_iff i).mpr hij
      rcases hrel with heq | heq
      · exact c.coord_face_not_isInner (heq ▸ hi')
      · have hneg : (-(c.coord c.face.axis)).IsExtreme :=
          (ExtCoord.isExtreme_neg_iff _).mpr c.coord_face_isExtreme
        exact (ExtCoord.not_isExtreme_iff_isInner _).mpr hi' (heq ▸ hneg)
    by_cases huv : u = v
    · exact Or.inl (congrArg c.coord huv)
    · have hpair : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
        cases hc : c.face.axis <;> simp only [hc] at hi hj hu hv <;>
          cases i <;> cases j <;> cases u <;> cases v <;> simp_all
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrel
      · exact hrel.imp Eq.symm fun heq => by rw [heq, neg_neg]

private theorem axis_bool_card_eq_three_iff (b : Axis → Bool) :
    (∀ i, b i = true) ↔ (Finset.univ.filter fun i : Axis => b i = true).card = 3 := by
  revert b; decide

private theorem axis_bool_card_eq_two_iff (b : Axis → Bool) :
    (Finset.univ.filter fun i : Axis => b i = true).card = 2 ↔
      ∃ i : Axis, b i = false ∧ ∀ j : Axis, b j = false → j = i := by
  revert b; decide

theorem isCorner_iff_card {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsCorner ↔ (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme).card = 3 := by
  let b : Axis → Bool := fun i => decide (c.coord i).IsExtreme
  have hf : (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme) =
      (Finset.univ.filter fun i : Axis => b i = true) := by
    ext i; simp [b]
  rw [isCorner_def, hf, ← axis_bool_card_eq_three_iff b]
  simp [b]

theorem isEdge_iff_existsUnique_inner {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    c.IsEdge ↔ ∃! i : Axis, (c.coord i).IsInner := by
  let b : Axis → Bool := fun i => decide (c.coord i).IsExtreme
  have hf : (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme) =
      (Finset.univ.filter fun i : Axis => b i = true) := by
    ext i; simp [b]
  have hbI : ∀ i, (c.coord i).IsInner ↔ b i = false := by
    intro i; simp [b, ← ExtCoord.not_isExtreme_iff_isInner]
  rw [isEdge_def, hf, axis_bool_card_eq_two_iff b]
  simp [ExistsUnique, hbI]

@[simp] theorem not_isEdge_edgeless {p : Parity} {L : Type u} (c : Cell p .edgeless L) :
    ¬ c.IsEdge := by
  rw [isEdge_def]
  have hsub : (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme) = {c.face.axis} := by
    ext i; simp
  rw [hsub, Finset.card_singleton]; decide

@[simp] theorem not_isCorner_edgeless {p : Parity} {L : Type u} (c : Cell p .edgeless L) :
    ¬ c.IsCorner := by
  rw [isCorner_iff_card]
  have hsub : (Finset.univ.filter fun i : Axis => (c.coord i).IsExtreme) = {c.face.axis} := by
    ext i; simp
  rw [hsub, Finset.card_singleton]; decide

theorem IsEdge.not_isCorner {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsEdge) : ¬ c.IsCorner := by
  rw [isCorner_iff_card]; rw [isEdge_def] at hc; omega

theorem IsEdge.not_isCenter {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsEdge) : ¬ c.IsCenter := by
  intro hcent
  obtain ⟨_, h1⟩ := (ExtCoord.isZero_iff_exists _).mp (hcent _ (Axis.next_ne_self _))
  obtain ⟨_, h2⟩ := (ExtCoord.isZero_iff_exists _).mp (hcent _ (Axis.prev_ne_self _))
  obtain ⟨a, _, huniq⟩ := (isEdge_iff_existsUnique_inner c).mp hc
  exact Axis.next_ne_prev c.face.axis
    ((huniq _ (by simp [h1])).trans (huniq _ (by simp [h2])).symm)

theorem IsCorner.not_isCenter {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsCorner) : ¬ c.IsCenter := by
  intro hcent
  obtain ⟨_, h⟩ := (ExtCoord.isZero_iff_exists _).mp (hcent _ (Axis.next_ne_self _))
  have hext := hc c.face.axis.next; simp [h] at hext

theorem IsCorner.not_isCross {p : Parity} {k : CubeKind} {L : Type u} {c : Cell p k L}
    (hc : c.IsCorner) : ¬ c.IsCross := by
  rintro ⟨i, hi⟩
  obtain ⟨_, h⟩ := (ExtCoord.isZero_iff_exists _).mp hi
  have hext := hc i; simp [h] at hext

end Cell

/-- Two cells of the edged cube are *coupled edge cells* if they are distinct edge cells occupying
the same edge cubie location in ambient space $\mathcal{U}$. -/
def AreCoupledEdgeCells {p : Parity} {L : Type u} (c c' : Cell p .edged L) : Prop :=
  c.IsEdge ∧ c'.IsEdge ∧ c.coord = c'.coord ∧ c ≠ c'

theorem areCoupledEdgeCells_def {p : Parity} {L : Type u} (c c' : Cell p .edged L) :
    AreCoupledEdgeCells c c' ↔ c.IsEdge ∧ c'.IsEdge ∧ c.coord = c'.coord ∧ c ≠ c' := Iff.rfl

theorem AreCoupledEdgeCells.symm {p : Parity} {L : Type u} {c c' : Cell p .edged L}
    (h : AreCoupledEdgeCells c c') : AreCoupledEdgeCells c' c :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Formal sign of an extreme coordinate (`neg` for `-∞`, `pos` for `+∞`; defaults to `pos`). -/
def ExtCoord.extSignOf {p : Parity} {L : Type u} : ExtCoord p L → Sign
  | .negInf => .neg | .inner _ => .pos | .posInf => .pos

theorem ExtCoord.toExtCoord_extSignOf {p : Parity} {L : Type u} {x : ExtCoord p L}
    (hx : x.IsExtreme) : x.extSignOf.toExtCoord = x := by
  cases x with | negInf | posInf => rfl | inner _ => cases hx

/-- Unique coupled edge partner of an edge cell `c : Cell p .edged L` (sharing `c.coord` on the
adjacent extreme face, and returning `c` if `c` is not an edge cell). -/
def Cell.coupledEdgePartner {p : Parity} {L : Type u} (c : Cell p .edged L) : Cell p .edged L :=
  if hc : c.IsEdge then
    if hnext : (c.coord c.face.axis.next).IsExtreme then
      { coord := c.coord
        face := ⟨c.face.axis.next, (c.coord c.face.axis.next).extSignOf⟩
        coord_face := (ExtCoord.toExtCoord_extSignOf hnext).symm
        inner_of_ne := fun h => by cases h }
    else
      have hprev : (c.coord c.face.axis.prev).IsExtreme := by
        obtain ⟨i, _, huniq⟩ := (Cell.isEdge_iff_existsUnique_inner c).mp hc
        have h1 := (ExtCoord.not_isExtreme_iff_isInner _).mp hnext
        by_contra hnot
        have h2 := (ExtCoord.not_isExtreme_iff_isInner _).mp hnot
        exact Axis.next_ne_prev c.face.axis ((huniq _ h1).trans (huniq _ h2).symm)
      { coord := c.coord
        face := ⟨c.face.axis.prev, (c.coord c.face.axis.prev).extSignOf⟩
        coord_face := (ExtCoord.toExtCoord_extSignOf hprev).symm
        inner_of_ne := fun h => by cases h }
  else c

namespace Cell

@[simp] theorem coupledEdgePartner_coord {p : Parity} {L : Type u} (c : Cell p .edged L) :
    c.coupledEdgePartner.coord = c.coord := by unfold coupledEdgePartner; split_ifs <;> rfl

theorem coupledEdgePartner_of_not_isEdge {p : Parity} {L : Type u} {c : Cell p .edged L}
    (hc : ¬ c.IsEdge) : c.coupledEdgePartner = c := by unfold coupledEdgePartner; simp [hc]

@[simp] theorem isEdge_coupledEdgePartner {p : Parity} {L : Type u} (c : Cell p .edged L) :
    c.coupledEdgePartner.IsEdge ↔ c.IsEdge := by simp [IsEdge]

theorem coupledEdgePartner_face_axis_ne {p : Parity} {L : Type u} {c : Cell p .edged L}
    (hc : c.IsEdge) : c.coupledEdgePartner.face.axis ≠ c.face.axis := by
  unfold coupledEdgePartner; rw [dite_eq_left hc]; split_ifs
  · exact Axis.next_ne_self c.face.axis
  · exact Axis.prev_ne_self c.face.axis

theorem coupledEdgePartner_ne_self {p : Parity} {L : Type u} {c : Cell p .edged L}
    (hc : c.IsEdge) : c.coupledEdgePartner ≠ c :=
  fun h => coupledEdgePartner_face_axis_ne hc (congrArg (fun d => d.face.axis) h)

theorem areCoupledEdgeCells_coupledEdgePartner {p : Parity} {L : Type u} {c : Cell p .edged L}
    (hc : c.IsEdge) : AreCoupledEdgeCells c c.coupledEdgePartner :=
  ⟨hc, (isEdge_coupledEdgePartner c).mpr hc, (coupledEdgePartner_coord c).symm,
    (coupledEdgePartner_ne_self hc).symm⟩

theorem eq_coupledEdgePartner_of_coupled {p : Parity} {L : Type u} {c c' : Cell p .edged L}
    (h : AreCoupledEdgeCells c c') : c' = c.coupledEdgePartner := by
  rcases h with ⟨hc, _, hcoord, hne⟩
  have hax_ne : c'.face.axis ≠ c.face.axis := fun hax => hne <| Cell.ext hcoord <|
    Face.ext hax.symm <| Sign.toExtCoord_injective (p := p) (L := L) <| by
      rw [← c.coord_face, hcoord, ← hax, c'.coord_face]
  apply Cell.ext (hcoord.symm.trans (coupledEdgePartner_coord c).symm)
  have hax_eq : c'.face.axis = c.coupledEdgePartner.face.axis := by
    by_contra hax2
    obtain ⟨i, hi, _⟩ := (isEdge_iff_existsUnique_inner c).mp hc
    have he1 := c.coord_face_isExtreme
    have he2 : (c.coord c'.face.axis).IsExtreme := hcoord ▸ c'.coord_face_isExtreme
    have he3 : (c.coord c.coupledEdgePartner.face.axis).IsExtreme :=
      coupledEdgePartner_coord c ▸ c.coupledEdgePartner.coord_face_isExtreme
    have hne0 := coupledEdgePartner_face_axis_ne hc
    have : (c.coord i).IsExtreme := by
      cases i <;> cases h1 : c.face.axis <;> cases h2 : c'.face.axis <;>
        cases h3 : c.coupledEdgePartner.face.axis <;> simp_all
    exact (ExtCoord.not_isExtreme_iff_isInner _).mpr hi this
  apply Face.ext hax_eq
  apply Sign.toExtCoord_injective (p := p) (L := L)
  rw [← c'.coord_face, ← c.coupledEdgePartner.coord_face, coupledEdgePartner_coord,
    ← hcoord, hax_eq]

theorem areCoupledEdgeCells_iff {p : Parity} {L : Type u} {c c' : Cell p .edged L}
    (hc : c.IsEdge) : AreCoupledEdgeCells c c' ↔ c' = c.coupledEdgePartner :=
  ⟨eq_coupledEdgePartner_of_coupled, fun h => h ▸ areCoupledEdgeCells_coupledEdgePartner hc⟩

theorem existsUnique_coupledEdgeCells {p : Parity} {L : Type u} {c : Cell p .edged L}
    (hc : c.IsEdge) : ∃! c' : Cell p .edged L, AreCoupledEdgeCells c c' :=
  ⟨c.coupledEdgePartner, areCoupledEdgeCells_coupledEdgePartner hc,
    fun _ h => eq_coupledEdgePartner_of_coupled h⟩

@[simp] theorem coupledEdgePartner_coupledEdgePartner {p : Parity} {L : Type u}
    (c : Cell p .edged L) : c.coupledEdgePartner.coupledEdgePartner = c := by
  by_cases hc : c.IsEdge
  · exact (eq_coupledEdgePartner_of_coupled (areCoupledEdgeCells_coupledEdgePartner hc).symm).symm
  · simp [coupledEdgePartner_of_not_isEdge hc]

end Cell

/-- Three cells of the edged cube are *mutually adjacent corner cells* if they are pairwise
distinct corner cells occupying the same corner cubie location in ambient space $\mathcal{U}$. -/
def AreMutuallyAdjacentCorners {p : Parity} {L : Type u} (c c' c'' : Cell p .edged L) : Prop :=
  c.IsCorner ∧ c'.IsCorner ∧ c''.IsCorner ∧
    c.coord = c'.coord ∧ c'.coord = c''.coord ∧
    c ≠ c' ∧ c' ≠ c'' ∧ c ≠ c''

theorem areMutuallyAdjacentCorners_def {p : Parity} {L : Type u} (c c' c'' : Cell p .edged L) :
    AreMutuallyAdjacentCorners c c' c'' ↔
      c.IsCorner ∧ c'.IsCorner ∧ c''.IsCorner ∧
        c.coord = c'.coord ∧ c'.coord = c''.coord ∧
        c ≠ c' ∧ c' ≠ c'' ∧ c ≠ c'' := Iff.rfl

end Papers.arxiv_2502_01650
