module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Itzhak Weinberg, "Singularity
   Cipher: A Topology-Driven Cryptographic Scheme Based on Visual Paradox and Klein Bottle
   Illusions", arXiv:2507.21097, https://arxiv.org/abs/2507.21097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paradox Encoding Layer and Missing-Square Geometry

This module formalizes Layer 2 (Paradox Encoding Layer) of the Singularity Cipher from Abraham
Itzhak Weinberg, *Singularity Cipher: A Topology-Driven Cryptographic Scheme Based on Visual
Paradox and Klein Bottle Illusions* (`arXiv:2507.21097`, Section 1.1 `main.tex:87–93`,
Section 4.3–4.4 `main.tex:217–231`, Algorithm 1 `main.tex:255–264`, and Algorithm 2
`main.tex:278–280`).

Rather than modeling visual tiles as an abstract enumeration, we represent visual tiles as exact
planar polygonal dissections over $\mathbb{Q}^2$ (`Polygon2D`, `Dissection2D`) with exact
shoelace area, prove translation invariance of polygonal area, and formalize both the consistent
$13 \times 5$ right triangle (bit `0`) and the Curry–Gardner 4-piece missing-square paradox
dissection (bit `1`), together with its rearrangement exposing the $1 \times 1$ unit-square void,
its broken-hypotenuse slope mismatch $3/8 < 5/13 < 2/5$, and the infinite Fibonacci missing-square
identity.

## Main definitions

- `Polygon2D`, `twiceSignedArea`, `polygonArea`, `Polygon2D.translate`: planar polygons in
  $\mathbb{Q}^2$ with exact shoelace signed area and translation.
- `Dissection2D`, `Dissection2D.IsConsistentRightTriangle`, `Dissection2D.IsAreaParadox`:
  polygonal dissections inside a bounding right triangle.
- `standardRightTriangle`: consistent $13 \times 5$ right triangle (area $65/2$, discrepancy $0$).
- `missingSquareIllusion`, `missingSquareRearranged`, `missingUnitSquare`: the 4-piece
  Curry–Gardner missing-square dissection (total piece area $32$) and its translated rearrangement
  exposing the $1 \times 1$ void $[10, 11] \times [0, 1]$.
- `renderBit`, `assembleImage`, `decodeBitByArea`, `decodeBinaryFromImage`: geometric
  bit-to-visual steganographic encoder and area-invariant decoder.

## Main results

- `polygonArea_translate`: planar translations preserve exact polygon area.
- `missingSquare_slope_mismatch`, `missingSquare_area_balance`: the broken-hypotenuse slopes
  satisfy $3/8 < 5/13 < 2/5$ and the concave-to-convex rearrangement produces a unit-square gap
  of exact area $33 - 32 = 1$.
- `missingSquareRearranged_leaves_unit_void`: every point in the open unit square
  $(10, 11) \times (0, 1)$ lies inside the convex outer silhouette while remaining strictly
  outside all four translated pieces.
- `fibonacci_paradox_gap`: for every $k \in \mathbb{N}$, the Fibonacci dissection family has
  broken-hypotenuse cross-product gap $F_{2k+1} F_{2k+4} - F_{2k+2} F_{2k+3} = 1$.
- `decodeBinaryFromImage_assembleImage`, `assembleImage_injective`: exact reversibility and
  injectivity of the Paradox Encoding Layer.
-/

public section

namespace Papers.arxiv_2507_21097

section PolygonGeometry

/-- A closed planar polygon represented by an ordered vertex list in $\mathbb{Q}^2$. -/
@[ext]
structure Polygon2D where
  /-- Ordered vertices along the closed polygon boundary. -/
  vertices : List (ℚ × ℚ)
deriving DecidableEq

/-- Translate every vertex of a polygon by `(dx, dy)`. -/
def Polygon2D.translate (dx dy : ℚ) (p : Polygon2D) : Polygon2D :=
  ⟨p.vertices.map (fun v ↦ (v.1 + dx, v.2 + dy))⟩

private def edgeCross (p q : ℚ × ℚ) : ℚ :=
  p.1 * q.2 - q.1 * p.2

private def chainCross : ℚ × ℚ → List (ℚ × ℚ) → ℚ × ℚ → ℚ
  | first, [], cur => edgeCross cur first
  | first, next :: rest, cur => edgeCross cur next + chainCross first rest next

/-- Twice the signed shoelace area of a closed polygon in $\mathbb{Q}^2$. -/
def twiceSignedArea (p : Polygon2D) : ℚ :=
  match p.vertices with
  | [] => 0
  | v :: vs => chainCross v vs v

/-- Exact nonnegative area $|2A| / 2$ of a polygon computed via the shoelace formula. -/
def polygonArea (p : Polygon2D) : ℚ :=
  |twiceSignedArea p| / 2

private theorem chainCross_translate (dx dy : ℚ) (first : ℚ × ℚ) (vs : List (ℚ × ℚ))
    (cur : ℚ × ℚ) :
    chainCross (first.1 + dx, first.2 + dy)
      (vs.map (fun v ↦ (v.1 + dx, v.2 + dy)))
      (cur.1 + dx, cur.2 + dy) =
    chainCross first vs cur + dy * (cur.1 - first.1) + dx * (first.2 - cur.2) := by
  induction vs generalizing cur with
  | nil =>
    simp only [List.map_nil, chainCross, edgeCross]
    ring
  | cons next rest ih =>
    simp only [List.map_cons, chainCross]
    rw [ih next]
    simp only [edgeCross]
    ring

/-- Translating a polygon in $\mathbb{Q}^2$ leaves its signed shoelace area invariant. -/
theorem twiceSignedArea_translate (dx dy : ℚ) (p : Polygon2D) :
    twiceSignedArea (p.translate dx dy) = twiceSignedArea p := by
  cases p with
  | mk verts =>
    cases verts with
    | nil => rfl
    | cons v vs =>
      change chainCross (v.1 + dx, v.2 + dy)
        (vs.map (fun w ↦ (w.1 + dx, w.2 + dy))) (v.1 + dx, v.2 + dy) =
        chainCross v vs v
      rw [chainCross_translate]
      ring

/-- Translating a polygon in $\mathbb{Q}^2$ preserves its exact area. -/
@[simp]
theorem polygonArea_translate (dx dy : ℚ) (p : Polygon2D) :
    polygonArea (p.translate dx dy) = polygonArea p := by
  change |twiceSignedArea (p.translate dx dy)| / 2 = |twiceSignedArea p| / 2
  rw [twiceSignedArea_translate]

/-- A visual geometric dissection inside an apparent right triangle of width `width` and height
`height`. -/
@[ext]
structure Dissection2D where
  /-- Apparent horizontal base length of the bounding right triangle. -/
  width : ℚ
  /-- Apparent vertical height of the bounding right triangle. -/
  height : ℚ
  /-- Constituent polygonal pieces of the dissection. -/
  pieces : List Polygon2D
deriving DecidableEq

/-- Sum of exact polygonal areas of all pieces in a dissection. -/
def Dissection2D.totalPieceArea (d : Dissection2D) : ℚ :=
  (d.pieces.map polygonArea).sum

/-- Area $\frac{1}{2} \cdot \mathrm{width} \cdot \mathrm{height}$ of a true right triangle with
the stated bounding dimensions. -/
def Dissection2D.apparentTriangleArea (d : Dissection2D) : ℚ :=
  d.width * d.height / 2

/-- Discrepancy between apparent bounding-triangle area and true total piece area. -/
def Dissection2D.areaDiscrepancy (d : Dissection2D) : ℚ :=
  d.apparentTriangleArea - d.totalPieceArea

/-- A dissection is a consistent right triangle when its bounding dimensions are positive and its
piece areas match the bounding right-triangle area with zero discrepancy. -/
def Dissection2D.IsConsistentRightTriangle (d : Dissection2D) : Prop :=
  0 < d.width ∧ 0 < d.height ∧ d.areaDiscrepancy = 0

/-- A dissection is an area paradox when its bounding dimensions are positive yet its total piece
area differs from the apparent bounding right-triangle area. -/
def Dissection2D.IsAreaParadox (d : Dissection2D) : Prop :=
  0 < d.width ∧ 0 < d.height ∧ d.areaDiscrepancy ≠ 0

end PolygonGeometry

section MissingSquareConstruction

/-- Consistent $13 \times 5$ right triangle polygon with vertices $(0,0), (13,0), (13,5)$. -/
def standardRightTrianglePoly : Polygon2D :=
  ⟨[(0, 0), (13, 0), (13, 5)]⟩

/-- Standard geometric tile for bit `0`: the consistent $13 \times 5$ right triangle
(`main.tex:90, 222, 257`). -/
def standardRightTriangle : Dissection2D :=
  ⟨13, 5, [standardRightTrianglePoly]⟩

/-- Red $8 \times 3$ right triangle piece of the Curry–Gardner missing-square puzzle. -/
def redTriangle : Polygon2D :=
  ⟨[(0, 0), (8, 0), (8, 3)]⟩

/-- Green $5 \times 2$ right triangle piece of the Curry–Gardner missing-square puzzle. -/
def greenTriangle : Polygon2D :=
  ⟨[(8, 3), (13, 3), (13, 5)]⟩

/-- Bottom L-shaped piece (area $8$) partitioning $[8, 13] \times [0, 3]$. -/
def bottomLPiece : Polygon2D :=
  ⟨[(8, 0), (13, 0), (13, 1), (11, 1), (11, 2), (8, 2)]⟩

/-- Top L-shaped piece (area $7$) partitioning $[8, 13] \times [0, 3]$. -/
def topLPiece : Polygon2D :=
  ⟨[(8, 2), (11, 2), (11, 1), (13, 1), (13, 3), (8, 3)]⟩

/-- Concave outer silhouette of Arrangement A: vertices $(0,0), (13,0), (13,5), (8,3)$. -/
def concaveSilhouette : Polygon2D :=
  ⟨[(0, 0), (13, 0), (13, 5), (8, 3)]⟩

/-- Convex outer silhouette of Arrangement B: vertices $(0,0), (13,0), (13,5), (5,2)$. -/
def convexSilhouette : Polygon2D :=
  ⟨[(0, 0), (13, 0), (13, 5), (5, 2)]⟩

/-- Thin quadrilateral sliver between the concave and convex broken hypotenuses:
vertices $(0,0), (8,3), (13,5), (5,2)$. -/
def paradoxSliver : Polygon2D :=
  ⟨[(0, 0), (8, 3), (13, 5), (5, 2)]⟩

/-- The $1 \times 1$ missing unit square $[10, 11] \times [0, 1]$ exposed in Arrangement B. -/
def missingUnitSquare : Polygon2D :=
  ⟨[(10, 0), (11, 0), (11, 1), (10, 1)]⟩

/-- Paradoxical tile for bit `1`: Arrangement A of the Curry–Gardner 4-piece missing-square
dissection inside an apparent $13 \times 5$ right triangle (`main.tex:91, 223, 259`). -/
def missingSquareIllusion : Dissection2D :=
  ⟨13, 5, [redTriangle, greenTriangle, bottomLPiece, topLPiece]⟩

/-- Arrangement B of the missing-square puzzle: pure planar translations of the exact same four
pieces, enclosing an apparent $13 \times 5$ silhouette with a $1 \times 1$ missing-square void. -/
def missingSquareRearranged : Dissection2D :=
  ⟨13, 5,
    [greenTriangle.translate (-8) (-3),
     redTriangle.translate 5 2,
     bottomLPiece.translate (-3) 0,
     topLPiece.translate 0 (-1)]⟩

/-- Exact area of the consistent $13 \times 5$ right triangle is $65/2$. -/
theorem standardRightTrianglePoly_area : polygonArea standardRightTrianglePoly = 65 / 2 := by
  simp only [polygonArea, twiceSignedArea, standardRightTrianglePoly, chainCross, edgeCross]
  norm_num

/-- Exact area of the red $8 \times 3$ triangle is $12$. -/
theorem redTriangle_area : polygonArea redTriangle = 12 := by
  simp only [polygonArea, twiceSignedArea, redTriangle, chainCross, edgeCross]
  norm_num

/-- Exact area of the green $5 \times 2$ triangle is $5$. -/
theorem greenTriangle_area : polygonArea greenTriangle = 5 := by
  simp only [polygonArea, twiceSignedArea, greenTriangle, chainCross, edgeCross]
  norm_num

/-- Exact area of the bottom L-piece is $8$. -/
theorem bottomLPiece_area : polygonArea bottomLPiece = 8 := by
  simp only [polygonArea, twiceSignedArea, bottomLPiece, chainCross, edgeCross]
  norm_num

/-- Exact area of the top L-piece is $7$. -/
theorem topLPiece_area : polygonArea topLPiece = 7 := by
  simp only [polygonArea, twiceSignedArea, topLPiece, chainCross, edgeCross]
  norm_num

/-- Exact area of the concave Arrangement A silhouette is $32$. -/
theorem concaveSilhouette_area : polygonArea concaveSilhouette = 32 := by
  simp only [polygonArea, twiceSignedArea, concaveSilhouette, chainCross, edgeCross]
  norm_num

/-- Exact area of the convex Arrangement B silhouette is $33$. -/
theorem convexSilhouette_area : polygonArea convexSilhouette = 33 := by
  simp only [polygonArea, twiceSignedArea, convexSilhouette, chainCross, edgeCross]
  norm_num

/-- Exact area of the thin quadrilateral between the two broken hypotenuses is $1$. -/
theorem paradoxSliver_area : polygonArea paradoxSliver = 1 := by
  simp only [polygonArea, twiceSignedArea, paradoxSliver, chainCross, edgeCross]
  norm_num

/-- Exact area of the missing unit square $[10, 11] \times [0, 1]$ is $1$. -/
theorem missingUnitSquare_area : polygonArea missingUnitSquare = 1 := by
  simp only [polygonArea, twiceSignedArea, missingUnitSquare, chainCross, edgeCross]
  norm_num

/-- The consistent right-triangle tile has exact total area $65/2$ and zero discrepancy. -/
theorem standardRightTriangle_areaDiscrepancy :
    standardRightTriangle.areaDiscrepancy = 0 := by
  simp only [Dissection2D.areaDiscrepancy, Dissection2D.apparentTriangleArea,
    Dissection2D.totalPieceArea, standardRightTriangle, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, standardRightTrianglePoly_area]
  norm_num

/-- The standard bit-`0` tile satisfies `IsConsistentRightTriangle`. -/
theorem standardRightTriangle_consistent :
    standardRightTriangle.IsConsistentRightTriangle := by
  refine ⟨by norm_num [standardRightTriangle], by norm_num [standardRightTriangle],
    standardRightTriangle_areaDiscrepancy⟩

/-- The standard bit-`0` tile is not an area paradox. -/
theorem standardRightTriangle_not_paradox :
    ¬ standardRightTriangle.IsAreaParadox := by
  intro h
  exact h.2.2 standardRightTriangle_areaDiscrepancy

/-- Total piece area of the Curry–Gardner missing-square illusion (Arrangement A) is $32$. -/
theorem missingSquareIllusion_totalArea :
    missingSquareIllusion.totalPieceArea = 32 := by
  simp only [Dissection2D.totalPieceArea, missingSquareIllusion, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, redTriangle_area, greenTriangle_area, bottomLPiece_area,
    topLPiece_area]
  norm_num

/-- Rearranging the four pieces by pure translation preserves total piece area ($32$). -/
theorem missingSquareRearranged_totalArea :
    missingSquareRearranged.totalPieceArea = 32 := by
  change (missingSquareRearranged.pieces.map polygonArea).sum = 32
  simp only [missingSquareRearranged, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    polygonArea_translate, greenTriangle_area, redTriangle_area, bottomLPiece_area, topLPiece_area]
  norm_num

/-- The apparent $13 \times 5$ right triangle exceeds the four pieces by $1/2$ unit area. -/
theorem missingSquareIllusion_areaDiscrepancy :
    missingSquareIllusion.areaDiscrepancy = 1 / 2 := by
  rw [Dissection2D.areaDiscrepancy, missingSquareIllusion_totalArea]
  simp only [Dissection2D.apparentTriangleArea, missingSquareIllusion]
  norm_num

/-- The bit-`1` missing-square tile is a genuine geometric area paradox. -/
theorem missingSquareIllusion_isAreaParadox :
    missingSquareIllusion.IsAreaParadox := by
  refine ⟨by norm_num [missingSquareIllusion], by norm_num [missingSquareIllusion], ?_⟩
  rw [missingSquareIllusion_areaDiscrepancy]
  norm_num

/-- Geometric distinctness of the bit-`0` and bit-`1` tiles follows from their area
discrepancies. -/
theorem standardRightTriangle_ne_missingSquareIllusion :
    standardRightTriangle ≠ missingSquareIllusion := by
  intro h
  have hdisc := congrArg Dissection2D.areaDiscrepancy h
  rw [standardRightTriangle_areaDiscrepancy, missingSquareIllusion_areaDiscrepancy] at hdisc
  norm_num at hdisc

/-- Non-collinearity of the broken hypotenuse: the red triangle slope $3/8$, true diagonal slope
$5/13$, and green triangle slope $2/5$ are strictly ordered $3/8 < 5/13 < 2/5$. -/
theorem missingSquare_slope_mismatch :
    (3 : ℚ) / 8 < 5 / 13 ∧ (5 : ℚ) / 13 < 2 / 5 := by
  norm_num

/-- Area balance of the missing-square paradox: the convex silhouette area ($33$) equals the
piece total ($32$) plus the missing unit square ($1$), and the difference between the convex
and concave silhouettes equals the area of the broken-hypotenuse sliver ($1$). -/
theorem missingSquare_area_balance :
    polygonArea convexSilhouette =
        missingSquareRearranged.totalPieceArea + polygonArea missingUnitSquare ∧
      polygonArea convexSilhouette - polygonArea concaveSilhouette =
        polygonArea paradoxSliver := by
  rw [convexSilhouette_area, missingSquareRearranged_totalArea, missingUnitSquare_area,
    concaveSilhouette_area, paradoxSliver_area]
  norm_num

/-- Open interior of the translated green triangle in Arrangement B: $0 < x < 5$ and
$0 < y < \frac{2}{5} x$. -/
def inRearrangedGreen (p : ℚ × ℚ) : Prop :=
  0 < p.1 ∧ p.1 < 5 ∧ 0 < p.2 ∧ 5 * p.2 < 2 * p.1

/-- Open interior of the translated red triangle in Arrangement B: $5 < x < 13$ and
$2 < y < 2 + \frac{3}{8}(x - 5)$. -/
def inRearrangedRed (p : ℚ × ℚ) : Prop :=
  5 < p.1 ∧ p.1 < 13 ∧ 2 < p.2 ∧ 8 * (p.2 - 2) < 3 * (p.1 - 5)

/-- Open interior of the translated bottom L-piece in Arrangement B:
$(5, 8) \times (0, 2) \cup (8, 10) \times (0, 1)$ together with the interior seam $\{8\} \times
(0, 1)$. -/
def inRearrangedBottomL (p : ℚ × ℚ) : Prop :=
  (5 < p.1 ∧ p.1 < 8 ∧ 0 < p.2 ∧ p.2 < 2) ∨
  (8 ≤ p.1 ∧ p.1 < 10 ∧ 0 < p.2 ∧ p.2 < 1)

/-- Open interior of the translated top L-piece in Arrangement B:
$(8, 11) \times (1, 2) \cup (11, 13) \times (0, 2)$ together with the interior seam $\{11\} \times
(1, 2)$. -/
def inRearrangedTopL (p : ℚ × ℚ) : Prop :=
  (8 < p.1 ∧ p.1 ≤ 11 ∧ 1 < p.2 ∧ p.2 < 2) ∨
  (11 < p.1 ∧ p.1 < 13 ∧ 0 < p.2 ∧ p.2 < 2)

/-- Open interior of the convex Arrangement B silhouette below the broken hypotenuse
$(0,0) \to (5,2) \to (13,5)$. -/
def inConvexSilhouette (p : ℚ × ℚ) : Prop :=
  0 < p.1 ∧ p.1 < 13 ∧ 0 < p.2 ∧
    ((p.1 ≤ 5 ∧ 5 * p.2 < 2 * p.1) ∨ (5 < p.1 ∧ 8 * (p.2 - 2) < 3 * (p.1 - 5)))

/-- The four open piece interiors in Arrangement B are pairwise disjoint. -/
theorem missingSquareRearranged_pieces_disjoint (p : ℚ × ℚ) :
    (inRearrangedGreen p → ¬ inRearrangedRed p) ∧
    (inRearrangedGreen p → ¬ inRearrangedBottomL p) ∧
    (inRearrangedGreen p → ¬ inRearrangedTopL p) ∧
    (inRearrangedRed p → ¬ inRearrangedBottomL p) ∧
    (inRearrangedRed p → ¬ inRearrangedTopL p) ∧
    (inRearrangedBottomL p → ¬ inRearrangedTopL p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hg hr; linarith [hg.2.1, hr.1]
  · intro hg hb; rcases hb with hb | hb <;> linarith [hg.2.1, hb.1]
  · intro hg ht; rcases ht with ht | ht <;> linarith [hg.2.1, ht.1]
  · intro hr hb; rcases hb with hb | hb <;> linarith [hr.2.2.1, hb.2.2.2]
  · intro hr ht; rcases ht with ht | ht <;> linarith [hr.2.2.1, ht.2.2.2]
  · intro hb ht
    rcases hb with hb | hb <;> rcases ht with ht | ht <;>
      linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]

/-- Every point in the open unit square $(10, 11) \times (0, 1)$ lies strictly inside the convex
Arrangement B silhouette while remaining outside all four translated pieces. -/
theorem missingSquareRearranged_leaves_unit_void (p : ℚ × ℚ)
    (hx₁ : 10 < p.1) (hx₂ : p.1 < 11) (hy₁ : 0 < p.2) (hy₂ : p.2 < 1) :
    inConvexSilhouette p ∧
      ¬ inRearrangedGreen p ∧
      ¬ inRearrangedRed p ∧
      ¬ inRearrangedBottomL p ∧
      ¬ inRearrangedTopL p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by linarith, by linarith, hy₁, Or.inr ⟨by linarith, by linarith⟩⟩
  · intro hg; linarith [hg.2.1]
  · intro hr; linarith [hr.2.2.1]
  · intro hb; rcases hb with hb | hb <;> linarith [hb.2.1]
  · intro ht; rcases ht with ht | ht <;> linarith [ht.1, ht.2.2.1]

/-- General Cassini–d'Ocagne identity underlying the infinite Fibonacci missing-square family:
for every $n \in \mathbb{N}$, $F_n F_{n+3} - F_{n+1} F_{n+2} = (-1)^{n+1}$. -/
theorem fibonacci_cross_product (n : ℕ) :
    (Nat.fib n : ℤ) * (Nat.fib (n + 3) : ℤ) -
      (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ) = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero =>
    decide
  | succ n ih =>
    have h1 : (Nat.fib (n + 4) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 3) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 2)
    have h2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := n)
    have hstep :
        (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 4) : ℤ) -
          (Nat.fib (n + 2) : ℤ) * (Nat.fib (n + 3) : ℤ) =
        -((Nat.fib n : ℤ) * (Nat.fib (n + 3) : ℤ) -
          (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ)) := by
      rw [h1, h2]
      ring
    rw [hstep, ih, pow_succ]
    ring

/-- Every odd-indexed Fibonacci dissection with sub-triangles $(F_{2k+4}, F_{2k+2})$ and
$(F_{2k+3}, F_{2k+1})$ produces an exact unit-square paradox gap of $1$ (with $k = 1$ recovering
the classical $13 \times 5$ Curry–Gardner puzzle: $2 \cdot 8 - 3 \cdot 5 = 1$). -/
theorem fibonacci_paradox_gap (k : ℕ) :
    (Nat.fib (2 * k + 1) : ℤ) * (Nat.fib (2 * k + 4) : ℤ) -
      (Nat.fib (2 * k + 2) : ℤ) * (Nat.fib (2 * k + 3) : ℤ) = 1 := by
  have h := fibonacci_cross_product (2 * k + 1)
  have heven : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
    have hpow : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hpow, pow_mul]
    norm_num
  simpa [heven] using h

end MissingSquareConstruction

section VisualParadoxCodec

/-- Bit-to-visual tile encoder (`main.tex:90–91, 222–223, 256–260`): maps `false` (`0`) to the
consistent $13 \times 5$ right triangle and `true` (`1`) to the missing-square paradox illusion. -/
def renderBit (b : Bool) : Dissection2D :=
  if b then missingSquareIllusion else standardRightTriangle

/-- Assemble a binary string into a composite sequence of visual geometric tiles
(`AssembleImage`, `main.tex:263`). -/
def assembleImage (bs : List Bool) : List Dissection2D :=
  bs.map renderBit

/-- Geometric invariant bit classifier: distinguishes paradoxical tiles from consistent right
triangles strictly by nonzero area discrepancy (`d.areaDiscrepancy ≠ 0`). -/
def decodeBitByArea (d : Dissection2D) : Bool :=
  decide (d.areaDiscrepancy ≠ 0)

/-- Extract a binary string from a visual cipher image (`DecodeBinaryFromImage`,
`main.tex:279`). -/
def decodeBinaryFromImage (img : List Dissection2D) : List Bool :=
  img.map decodeBitByArea

/-- `assembleImage` maps the empty bitstring to the empty image. -/
@[simp]
theorem assembleImage_nil : assembleImage [] = [] := by
  rfl

/-- `assembleImage` maps bit lists elementwise via `renderBit`. -/
@[simp]
theorem assembleImage_cons (b : Bool) (bs : List Bool) :
    assembleImage (b :: bs) = renderBit b :: assembleImage bs := by
  rfl

/-- `assembleImage` preserves bitstring length. -/
@[simp]
theorem assembleImage_length (bs : List Bool) :
    (assembleImage bs).length = bs.length :=
  List.length_map _

/-- `decodeBinaryFromImage` maps the empty image to the empty bitstring. -/
@[simp]
theorem decodeBinaryFromImage_nil : decodeBinaryFromImage [] = [] := by
  rfl

/-- `decodeBinaryFromImage` decodes visual tiles elementwise. -/
@[simp]
theorem decodeBinaryFromImage_cons (d : Dissection2D) (img : List Dissection2D) :
    decodeBinaryFromImage (d :: img) = decodeBitByArea d :: decodeBinaryFromImage img := by
  rfl

/-- Decoding a single rendered bit by its geometric area discrepancy recovers the bit exactly. -/
@[simp]
theorem decodeBitByArea_renderBit (b : Bool) :
    decodeBitByArea (renderBit b) = b := by
  cases b
  · change decide (standardRightTriangle.areaDiscrepancy ≠ 0) = false
    rw [standardRightTriangle_areaDiscrepancy]
    simp
  · change decide (missingSquareIllusion.areaDiscrepancy ≠ 0) = true
    rw [missingSquareIllusion_areaDiscrepancy]
    simp only [decide_eq_true_eq]
    norm_num

/-- Exact round-trip correctness of the Paradox Encoding Layer (`main.tex:255–264, 279`):
`decodeBinaryFromImage (assembleImage bs) = bs`. -/
@[simp]
theorem decodeBinaryFromImage_assembleImage (bs : List Bool) :
    decodeBinaryFromImage (assembleImage bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- `renderBit` is injective on `Bool`. -/
theorem renderBit_injective : Function.Injective renderBit := by
  intro b₁ b₂ h
  have hdec := congrArg decodeBitByArea h
  simpa using hdec

/-- `assembleImage` is injective on binary strings `List Bool`. -/
theorem assembleImage_injective : Function.Injective assembleImage := by
  intro bs₁ bs₂ h
  have hdec := congrArg decodeBinaryFromImage h
  simpa using hdec

end VisualParadoxCodec

end Papers.arxiv_2507_21097

end
