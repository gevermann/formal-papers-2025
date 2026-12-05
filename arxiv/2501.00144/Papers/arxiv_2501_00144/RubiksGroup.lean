module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Merino, Bernardo Subercaseaux, "A Demigod's Number for the Rubik's Cube",
arXiv:2501.00144v1, https://arxiv.org/abs/2501.00144v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Group.WordMetric
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.List

/-!
# The Rubik's Cube Group and Its Half-Turn Cayley Graph

Formalization of the group-theoretic preliminaries (Section 2) and non-commutativity example
(Appendix A) of Arturo Merino and Bernardo Subercaseaux, *A Demigod's Number for the Rubik's Cube*
(`arXiv:2501.00144v1`, https://arxiv.org/abs/2501.00144v1).

Using 0-based sticker indexing (`k ↦ k - 1 : Fin 54`) for the 54 facelets in the cube net, we:

1. Verify the left-composition convention on `Equiv.Perm (Fin 3)` (`example_perm_comp`).
2. Define the 6 faces (`Face`), 3 non-identity face turns (`Turn`), and 18 Singmaster generators
   (`RubiksGen`), together with explicit clockwise quarter-turn permutations
   `moveR`, `moveL`, `moveU`, `moveD`, `moveF`, `moveB : Equiv.Perm (Fin 54)`, proving each has
   order `4` and satisfies `M ^ 3 = M⁻¹`, and verifying `moveR * moveD⁻¹ ≠ moveD⁻¹ * moveR`.
3. Define the 18-element symmetric generating set `rubiksGenSet` (`1 ∉ rubiksGenSet`, closed under
   inversion) and the Rubik's cube group `RubiksGroup ≤ Equiv.Perm (Fin 54)`, proving equality
   with `Subgroup.closure {moveR, moveL, moveU, moveD, moveF, moveB}`.
4. Prove that every element of `RubiksGroup` fixes the 6 center stickers
   `centerStickers = {4, 13, 22, 31, 40, 49}` (1-based `5, 14, 23, 32, 41, 50`) and construct an
   injective homomorphism `rubiksGroupEmbedding48 : RubiksGroup →* Equiv.Perm (Fin 48)`.
5. Define the half-turn Cayley graph `rubiksGraph` on `RubiksGroup`, prove that it is
   vertex-transitive and connected, prove `2 ≤ Fintype.card RubiksGroup`, and bound graph
   distance from `1` by generator-word length (`dist_one_le_length_of_eq_prod`).

## Main declarations

- `RubiksCube.example_perm_comp`: permutation composition convention check on `Fin 3`.
- `RubiksCube.Face`, `RubiksCube.Turn`, `RubiksCube.RubiksGen`, `RubiksCube.card_face`,
  `RubiksCube.card_turn`, `RubiksCube.card_rubiksGen`.
- `RubiksCube.permMap`, `RubiksCube.permOfPairs`, `RubiksCube.facePairs`,
  `RubiksCube.facePairs_left_inv`, `RubiksCube.facePairs_right_inv`, `RubiksCube.faceMove`,
  `RubiksCube.moveR`, `RubiksCube.moveL`, `RubiksCube.moveU`, `RubiksCube.moveD`,
  `RubiksCube.moveF`, `RubiksCube.moveB`, `RubiksCube.orderOf_moveR`–`RubiksCube.orderOf_moveB`,
  `RubiksCube.moveR_pow_four`–`RubiksCube.moveB_pow_four`,
  `RubiksCube.moveR_pow_three`–`RubiksCube.moveB_pow_three`, and
  `RubiksCube.moveR_mul_moveD_inv_ne`.
- `RubiksCube.genPerm`, `RubiksCube.genInv`, `RubiksCube.genPerm_genInv`,
  `RubiksCube.genPerm_injective`, `RubiksCube.rubiksGenSet`, `RubiksCube.rubiksGenSet_card`,
  `RubiksCube.one_notMem_rubiksGenSet`, `RubiksCube.inv_mem_rubiksGenSet`.
- `RubiksCube.RubiksGroup`, `RubiksCube.rubiksGroup_eq_closure_faces`,
  `RubiksCube.faceMove_mem_rubiksGroup`, `RubiksCube.genPerm_mem_rubiksGroup`.
- `RubiksCube.centerStickers`, `RubiksCube.mem_rubiksGroup_apply_center`,
  `RubiksCube.mem_rubiksGroup_notMem_center`, `RubiksCube.nonCenterFinset`,
  `RubiksCube.nonCenterEquiv`, `RubiksCube.restrictToNonCenter`,
  `RubiksCube.rubiksGroupEmbedding48`, `RubiksCube.rubiksGroupEmbedding48_injective`.
- `RubiksCube.rubiksGenSetSub`, `RubiksCube.rubiksGraph`,
  `RubiksCube.rubiksGraph_isVertexTransitive`, `RubiksCube.rubiksGraph_connected`,
  `RubiksCube.nontrivial_rubiksGroup`, `RubiksCube.two_le_card_rubiksGroup`,
  `RubiksCube.dist_one_le_length_of_eq_prod`.

## Source correspondence

- `sections/prelim.tex` (Section 2, lines 1–125, `arXiv:2501.00144v1`):
  `RubiksCube.example_perm_comp`, `RubiksCube.moveR`–`RubiksCube.moveB`,
  `RubiksCube.rubiksGenSet`, `RubiksCube.RubiksGroup`, `RubiksCube.rubiksGroupEmbedding48`,
  `RubiksCube.rubiksGraph`, `RubiksCube.rubiksGraph_isVertexTransitive`.
- `sections/beginner.tex` (lines 10–30): `RubiksCube.moveR_mul_moveD_inv_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace RubiksCube

/-! ### 1. Permutation Composition Convention -/

/-- Verification of the permutation composition convention from Section 2 (`prelim.tex`):
in 0-based `Fin 3` (`k ↦ k - 1`), `(2, 3, 1) ∘ (1, 3, 2) = (2, 1, 3)` reads as
`List.formPerm [0, 1, 2] * Equiv.swap 1 2 = Equiv.swap 0 1`. -/
theorem example_perm_comp :
    (List.formPerm [0, 1, 2] : Equiv.Perm (Fin 3)) * Equiv.swap 1 2 = Equiv.swap 0 1 := by
  simp [List.formPerm_cons_cons, mul_assoc]

/-! ### 2. Faces, Turns, and Generator Index Type -/

/-- The six faces of the $3 \times 3 \times 3$ Rubik's cube: Right (`R`), Left (`L`), Up (`U`),
Down (`D`), Front (`F`), and Back (`B`). -/
inductive Face : Type
  | R
  | L
  | U
  | D
  | F
  | B
  deriving DecidableEq, Repr

/-- Finite enumeration of the six faces of the Rubik's cube. -/
instance instFintypeFace : Fintype Face where
  elems := {.R, .L, .U, .D, .F, .B}
  complete f := by cases f <;> simp

/-- Definitional unfolding of `Finset.univ` on `Face`. -/
theorem univ_face_def : (Finset.univ : Finset Face) = {.R, .L, .U, .D, .F, .B} := rfl

/-- There are exactly `6` faces. -/
@[simp]
theorem card_face : Fintype.card Face = 6 := rfl

/-- The three non-identity turns of a single face: clockwise $90^\circ$ (`cw`), $180^\circ$
(`half`), and counterclockwise $90^\circ$ (`ccw`). -/
inductive Turn : Type
  | cw
  | half
  | ccw
  deriving DecidableEq, Repr

/-- Finite enumeration of the three non-identity single-face turns. -/
instance instFintypeTurn : Fintype Turn where
  elems := {.cw, .half, .ccw}
  complete t := by cases t <;> simp

/-- Definitional unfolding of `Finset.univ` on `Turn`. -/
theorem univ_turn_def : (Finset.univ : Finset Turn) = {.cw, .half, .ccw} := rfl

/-- There are exactly `3` non-identity turn types per face. -/
@[simp]
theorem card_turn : Fintype.card Turn = 3 := rfl

/-- Generator labels in the half-turn metric: a face together with one of `{cw, half, ccw}`. -/
abbrev RubiksGen : Type := Face × Turn

/-- There are `18` generator labels in `RubiksGen`. -/
theorem card_rubiksGen : Fintype.card RubiksGen = 18 := by
  rw [Fintype.card_prod, card_face, card_turn]

/-! ### 3. Explicit Face Quarter-Turn Permutations on `Fin 54` -/

/-- Applies an association list of `(src, dst)` transitions to `x : Fin 54`, leaving any sticker
absent from the first components fixed. -/
def permMap (pairs : List (Fin 54 × Fin 54)) (x : Fin 54) : Fin 54 :=
  match pairs with
  | [] => x
  | (a, b) :: rest => if x = a then b else permMap rest x

/-- Definitional unfolding of `RubiksCube.permMap`. -/
theorem permMap_def (pairs : List (Fin 54 × Fin 54)) (x : Fin 54) :
    permMap pairs x =
      match pairs with
      | [] => x
      | (a, b) :: rest => if x = a then b else permMap rest x := by
  cases pairs <;> rfl

@[simp, grind =]
theorem permMap_nil (x : Fin 54) : permMap [] x = x := rfl

@[simp, grind =]
theorem permMap_cons (a b : Fin 54) (rest : List (Fin 54 × Fin 54)) (x : Fin 54) :
    permMap ((a, b) :: rest) x = if x = a then b else permMap rest x := rfl

/-- Builds a permutation of `Fin 54` from an association list `pairs` of `(src, dst)` pairs,
given proofs that forward lookup and reversed-pair lookup are mutual inverses. -/
def permOfPairs (pairs : List (Fin 54 × Fin 54))
    (hLeft : ∀ x : Fin 54, permMap (pairs.map Prod.swap) (permMap pairs x) = x)
    (hRight : ∀ x : Fin 54, permMap pairs (permMap (pairs.map Prod.swap) x) = x) :
    Equiv.Perm (Fin 54) where
  toFun := permMap pairs
  invFun := permMap (pairs.map Prod.swap)
  left_inv := hLeft
  right_inv := hRight

/-- Definitional unfolding of `RubiksCube.permOfPairs`. -/
theorem permOfPairs_def (pairs : List (Fin 54 × Fin 54))
    (hLeft : ∀ x : Fin 54, permMap (pairs.map Prod.swap) (permMap pairs x) = x)
    (hRight : ∀ x : Fin 54, permMap pairs (permMap (pairs.map Prod.swap) x) = x) :
    permOfPairs pairs hLeft hRight =
      { toFun := permMap pairs
        invFun := permMap (pairs.map Prod.swap)
        left_inv := hLeft
        right_inv := hRight } := rfl

@[simp, grind =]
theorem permOfPairs_apply (pairs : List (Fin 54 × Fin 54))
    (hLeft : ∀ x : Fin 54, permMap (pairs.map Prod.swap) (permMap pairs x) = x)
    (hRight : ∀ x : Fin 54, permMap pairs (permMap (pairs.map Prod.swap) x) = x)
    (x : Fin 54) :
    permOfPairs pairs hLeft hRight x = permMap pairs x := rfl

@[simp, grind =]
theorem permOfPairs_symm_apply (pairs : List (Fin 54 × Fin 54))
    (hLeft : ∀ x : Fin 54, permMap (pairs.map Prod.swap) (permMap pairs x) = x)
    (hRight : ∀ x : Fin 54, permMap pairs (permMap (pairs.map Prod.swap) x) = x)
    (x : Fin 54) :
    (permOfPairs pairs hLeft hRight).symm x = permMap (pairs.map Prod.swap) x := rfl

/-- The 20 non-trivial 0-based sticker transitions `(k - 1, k' - 1)` for a clockwise quarter turn
of each face `f : Face`, matching `prelim.tex` lines 16–34 and `fig:cube-group`. -/
def facePairs : Face → List (Fin 54 × Fin 54)
  | .R =>
      [ (2, 42), (5, 39), (8, 36), (20, 2), (23, 5), (26, 8), (27, 29), (28, 32), (29, 35),
        (30, 28), (32, 34), (33, 27), (34, 30), (35, 33), (36, 53), (39, 50), (42, 47), (47, 20),
        (50, 23), (53, 26) ]
  | .L =>
      [ (0, 18), (3, 21), (6, 24), (9, 11), (10, 14), (11, 17), (12, 10), (14, 16), (15, 9),
        (16, 12), (17, 15), (18, 45), (21, 48), (24, 51), (38, 6), (41, 3), (44, 0), (45, 44),
        (48, 41), (51, 38) ]
  | .U =>
      [ (0, 2), (1, 5), (2, 8), (3, 1), (5, 7), (6, 0), (7, 3), (8, 6), (9, 36), (10, 37),
        (11, 38), (18, 9), (19, 10), (20, 11), (27, 18), (28, 19), (29, 20), (36, 27), (37, 28),
        (38, 29) ]
  | .D =>
      [ (45, 47), (46, 50), (47, 53), (48, 46), (50, 52), (51, 45), (52, 48), (53, 51), (24, 33),
        (25, 34), (26, 35), (33, 42), (34, 43), (35, 44), (42, 15), (43, 16), (44, 17), (15, 24),
        (16, 25), (17, 26) ]
  | .F =>
      [ (18, 20), (19, 23), (20, 26), (21, 19), (23, 25), (24, 18), (25, 21), (26, 24), (6, 27),
        (7, 30), (8, 33), (27, 47), (30, 46), (33, 45), (47, 17), (46, 14), (45, 11), (17, 6),
        (14, 7), (11, 8) ]
  | .B =>
      [ (36, 38), (37, 41), (38, 44), (39, 37), (41, 43), (42, 36), (43, 39), (44, 42), (2, 9),
        (1, 12), (0, 15), (9, 51), (12, 52), (15, 53), (51, 35), (52, 32), (53, 29), (35, 2),
        (32, 1), (29, 0) ]

/-- Reversed-pair lookup is a left inverse to forward lookup for each face `f`. -/
theorem facePairs_left_inv (f : Face) (x : Fin 54) :
    permMap ((facePairs f).map Prod.swap) (permMap (facePairs f) x) = x := by
  revert x
  cases f <;> decide

/-- Forward lookup is a left inverse to reversed-pair lookup for each face `f`. -/
theorem facePairs_right_inv (f : Face) (x : Fin 54) :
    permMap (facePairs f) (permMap ((facePairs f).map Prod.swap) x) = x := by
  revert x
  cases f <;> decide

/-- The clockwise $90^\circ$ permutation of face `f : Face` on the 54 stickers. -/
def faceMove (f : Face) : Equiv.Perm (Fin 54) :=
  permOfPairs (facePairs f) (facePairs_left_inv f) (facePairs_right_inv f)

/-- Definitional unfolding of `RubiksCube.faceMove`. -/
theorem faceMove_def (f : Face) :
    faceMove f = permOfPairs (facePairs f) (facePairs_left_inv f) (facePairs_right_inv f) :=
  rfl

@[simp, grind =]
theorem faceMove_apply (f : Face) (x : Fin 54) :
    faceMove f x = permMap (facePairs f) x := rfl

@[simp, grind =]
theorem faceMove_symm_apply (f : Face) (x : Fin 54) :
    (faceMove f).symm x = permMap ((facePairs f).map Prod.swap) x := rfl

/-- Clockwise quarter turn of the Right face (`R`). -/
def moveR : Equiv.Perm (Fin 54) := faceMove .R

/-- Clockwise quarter turn of the Left face (`L`). -/
def moveL : Equiv.Perm (Fin 54) := faceMove .L

/-- Clockwise quarter turn of the Up face (`U`). -/
def moveU : Equiv.Perm (Fin 54) := faceMove .U

/-- Clockwise quarter turn of the Down face (`D`). -/
def moveD : Equiv.Perm (Fin 54) := faceMove .D

/-- Clockwise quarter turn of the Front face (`F`). -/
def moveF : Equiv.Perm (Fin 54) := faceMove .F

/-- Clockwise quarter turn of the Back face (`B`). -/
def moveB : Equiv.Perm (Fin 54) := faceMove .B

/-- Definitional unfolding of `RubiksCube.moveR`. -/
theorem moveR_def : moveR = faceMove .R := rfl

/-- Definitional unfolding of `RubiksCube.moveL`. -/
theorem moveL_def : moveL = faceMove .L := rfl

/-- Definitional unfolding of `RubiksCube.moveU`. -/
theorem moveU_def : moveU = faceMove .U := rfl

/-- Definitional unfolding of `RubiksCube.moveD`. -/
theorem moveD_def : moveD = faceMove .D := rfl

/-- Definitional unfolding of `RubiksCube.moveF`. -/
theorem moveF_def : moveF = faceMove .F := rfl

/-- Definitional unfolding of `RubiksCube.moveB`. -/
theorem moveB_def : moveB = faceMove .B := rfl

@[simp, grind =]
theorem moveR_apply (x : Fin 54) : moveR x = permMap (facePairs .R) x := rfl

@[simp, grind =]
theorem moveL_apply (x : Fin 54) : moveL x = permMap (facePairs .L) x := rfl

@[simp, grind =]
theorem moveU_apply (x : Fin 54) : moveU x = permMap (facePairs .U) x := rfl

@[simp, grind =]
theorem moveD_apply (x : Fin 54) : moveD x = permMap (facePairs .D) x := rfl

@[simp, grind =]
theorem moveF_apply (x : Fin 54) : moveF x = permMap (facePairs .F) x := rfl

@[simp, grind =]
theorem moveB_apply (x : Fin 54) : moveB x = permMap (facePairs .B) x := rfl

@[simp, grind =]
theorem moveR_symm_apply (x : Fin 54) : moveR.symm x = permMap ((facePairs .R).map Prod.swap) x :=
  rfl

@[simp, grind =]
theorem moveL_symm_apply (x : Fin 54) : moveL.symm x = permMap ((facePairs .L).map Prod.swap) x :=
  rfl

@[simp, grind =]
theorem moveU_symm_apply (x : Fin 54) : moveU.symm x = permMap ((facePairs .U).map Prod.swap) x :=
  rfl

@[simp, grind =]
theorem moveD_symm_apply (x : Fin 54) : moveD.symm x = permMap ((facePairs .D).map Prod.swap) x :=
  rfl

@[simp, grind =]
theorem moveF_symm_apply (x : Fin 54) : moveF.symm x = permMap ((facePairs .F).map Prod.swap) x :=
  rfl

@[simp, grind =]
theorem moveB_symm_apply (x : Fin 54) : moveB.symm x = permMap ((facePairs .B).map Prod.swap) x :=
  rfl

private lemma pow_three_eq_inv_of_pow_four {G : Type*} [Group G] {x : G} (h4 : x ^ 4 = 1) :
    x ^ 3 = x⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  simpa [pow_succ] using h4

private lemma orderOf_eq_four_of_pow_four {G : Type*} [Group G] {x : G}
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨h4, fun m hm hm0 ↦ ?_⟩
  interval_cases m
  · intro h1
    apply h2
    rw [pow_two, show x = 1 by simpa using h1, one_mul]
  · exact h2
  · intro h3
    have hx : x = 1 := by
      calc
        x = x ^ 4 * (x ^ 3)⁻¹ := by simp [pow_succ]
        _ = 1 := by rw [h4, h3, one_mul, inv_one]
    exact h2 (by rw [hx, one_pow])

/-- Every basic face turn satisfies `faceMove f ^ 4 = 1`. -/
@[simp]
theorem faceMove_pow_four (f : Face) : faceMove f ^ 4 = 1 := by
  cases f <;> decide

private lemma faceMove_sq_ne_one (f : Face) : faceMove f ^ 2 ≠ 1 := by
  cases f <;> decide

/-- Every basic face turn satisfies `faceMove f ^ 3 = (faceMove f)⁻¹`. -/
@[simp]
theorem faceMove_pow_three (f : Face) : faceMove f ^ 3 = (faceMove f)⁻¹ :=
  pow_three_eq_inv_of_pow_four (faceMove_pow_four f)

/-- Every basic face turn has order `4`. -/
@[simp]
theorem orderOf_faceMove (f : Face) : orderOf (faceMove f) = 4 :=
  orderOf_eq_four_of_pow_four (faceMove_pow_four f) (faceMove_sq_ne_one f)

/-- `moveR ^ 4 = 1`. -/
@[simp]
theorem moveR_pow_four : moveR ^ 4 = 1 := faceMove_pow_four .R

/-- `moveL ^ 4 = 1`. -/
@[simp]
theorem moveL_pow_four : moveL ^ 4 = 1 := faceMove_pow_four .L

/-- `moveU ^ 4 = 1`. -/
@[simp]
theorem moveU_pow_four : moveU ^ 4 = 1 := faceMove_pow_four .U

/-- `moveD ^ 4 = 1`. -/
@[simp]
theorem moveD_pow_four : moveD ^ 4 = 1 := faceMove_pow_four .D

/-- `moveF ^ 4 = 1`. -/
@[simp]
theorem moveF_pow_four : moveF ^ 4 = 1 := faceMove_pow_four .F

/-- `moveB ^ 4 = 1`. -/
@[simp]
theorem moveB_pow_four : moveB ^ 4 = 1 := faceMove_pow_four .B

/-- `moveR ^ 3 = moveR⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveR_pow_three : moveR ^ 3 = moveR⁻¹ := faceMove_pow_three .R

/-- `moveL ^ 3 = moveL⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveL_pow_three : moveL ^ 3 = moveL⁻¹ := faceMove_pow_three .L

/-- `moveU ^ 3 = moveU⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveU_pow_three : moveU ^ 3 = moveU⁻¹ := faceMove_pow_three .U

/-- `moveD ^ 3 = moveD⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveD_pow_three : moveD ^ 3 = moveD⁻¹ := faceMove_pow_three .D

/-- `moveF ^ 3 = moveF⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveF_pow_three : moveF ^ 3 = moveF⁻¹ := faceMove_pow_three .F

/-- `moveB ^ 3 = moveB⁻¹` (`prelim.tex` line 113). -/
@[simp]
theorem moveB_pow_three : moveB ^ 3 = moveB⁻¹ := faceMove_pow_three .B

/-- `orderOf moveR = 4`. -/
@[simp]
theorem orderOf_moveR : orderOf moveR = 4 := orderOf_faceMove .R

/-- `orderOf moveL = 4`. -/
@[simp]
theorem orderOf_moveL : orderOf moveL = 4 := orderOf_faceMove .L

/-- `orderOf moveU = 4`. -/
@[simp]
theorem orderOf_moveU : orderOf moveU = 4 := orderOf_faceMove .U

/-- `orderOf moveD = 4`. -/
@[simp]
theorem orderOf_moveD : orderOf moveD = 4 := orderOf_faceMove .D

/-- `orderOf moveF = 4`. -/
@[simp]
theorem orderOf_moveF : orderOf moveF = 4 := orderOf_faceMove .F

/-- `orderOf moveB = 4`. -/
@[simp]
theorem orderOf_moveB : orderOf moveB = 4 := orderOf_faceMove .B

/-- Non-commutativity witness (`fig:non-commutativity` in `beginner.tex`): `R` and `D'` do not
commute, i.e., `moveR * moveD⁻¹ ≠ moveD⁻¹ * moveR`. -/
theorem moveR_mul_moveD_inv_ne : moveR * moveD⁻¹ ≠ moveD⁻¹ * moveR := by
  decide

/-! ### 4. The 18-Element Symmetric Generating Set -/

/-- The permutation associated to a Singmaster generator `m : RubiksGen`. -/
def genPerm : RubiksGen → Equiv.Perm (Fin 54)
  | (f, .cw) => faceMove f
  | (f, .half) => faceMove f ^ 2
  | (f, .ccw) => (faceMove f)⁻¹

/-- Definitional unfolding of `RubiksCube.genPerm`. -/
theorem genPerm_def (m : RubiksGen) :
    genPerm m =
      match m with
      | (f, .cw) => faceMove f
      | (f, .half) => faceMove f ^ 2
      | (f, .ccw) => (faceMove f)⁻¹ := rfl

@[simp, grind =]
theorem genPerm_cw (f : Face) : genPerm (f, .cw) = faceMove f := rfl

@[simp, grind =]
theorem genPerm_half (f : Face) : genPerm (f, .half) = faceMove f ^ 2 := rfl

@[simp, grind =]
theorem genPerm_ccw (f : Face) : genPerm (f, .ccw) = (faceMove f)⁻¹ := rfl

/-- The involution on `RubiksGen` sending a generator to the label of its inverse move. -/
def genInv : RubiksGen → RubiksGen
  | (f, .cw) => (f, .ccw)
  | (f, .half) => (f, .half)
  | (f, .ccw) => (f, .cw)

/-- Definitional unfolding of `RubiksCube.genInv`. -/
theorem genInv_def (m : RubiksGen) :
    genInv m =
      match m with
      | (f, .cw) => (f, .ccw)
      | (f, .half) => (f, .half)
      | (f, .ccw) => (f, .cw) := rfl

@[simp, grind =]
theorem genInv_cw (f : Face) : genInv (f, .cw) = (f, .ccw) := rfl

@[simp, grind =]
theorem genInv_half (f : Face) : genInv (f, .half) = (f, .half) := rfl

@[simp, grind =]
theorem genInv_ccw (f : Face) : genInv (f, .ccw) = (f, .cw) := rfl

@[simp, grind =]
theorem genInv_genInv (m : RubiksGen) : genInv (genInv m) = m := by
  rcases m with ⟨f, t⟩
  cases t <;> rfl

/-- Inverting the generator label corresponds to group inversion in `Equiv.Perm (Fin 54)`. -/
@[simp, grind =]
theorem genPerm_genInv (m : RubiksGen) : genPerm (genInv m) = (genPerm m)⁻¹ := by
  rcases m with ⟨f, t⟩
  cases t
  · simp
  · refine (inv_eq_of_mul_eq_one_left ?_).symm
    simp [← pow_add]
  · simp

/-- `genPerm` is injective on the 18 generator labels. -/
theorem genPerm_injective : Function.Injective genPerm := by
  intro m₁ m₂ h
  rcases m₁ with ⟨f₁, t₁⟩
  rcases m₂ with ⟨f₂, t₂⟩
  revert h
  cases f₁ <;> cases t₁ <;> cases f₂ <;> cases t₂ <;> decide

/-- The finite set `S_ℛ` of 18 half-turn-metric generators of the Rubik's cube group. -/
def rubiksGenSet : Finset (Equiv.Perm (Fin 54)) :=
  Finset.univ.image genPerm

/-- Definitional unfolding of `RubiksCube.rubiksGenSet`. -/
theorem rubiksGenSet_def : rubiksGenSet = Finset.univ.image genPerm := rfl

@[simp, grind =]
theorem mem_rubiksGenSet_iff {g : Equiv.Perm (Fin 54)} :
    g ∈ rubiksGenSet ↔ ∃ m : RubiksGen, genPerm m = g := by
  simp [rubiksGenSet]

/-- The half-turn-metric generating set `rubiksGenSet` has cardinality `18`. -/
theorem rubiksGenSet_card : rubiksGenSet.card = 18 := by
  rw [rubiksGenSet, Finset.card_image_of_injective _ genPerm_injective, Finset.card_univ,
    card_rubiksGen]

/-- The identity permutation does not belong to `rubiksGenSet`. -/
theorem one_notMem_rubiksGenSet : (1 : Equiv.Perm (Fin 54)) ∉ rubiksGenSet := by
  rw [mem_rubiksGenSet_iff]
  rintro ⟨⟨f, t⟩, h⟩
  revert h
  cases f <;> cases t <;> decide

/-- `rubiksGenSet` is closed under inversion. -/
theorem inv_mem_rubiksGenSet : ∀ g ∈ rubiksGenSet, g⁻¹ ∈ rubiksGenSet := by
  intro g hg
  rw [mem_rubiksGenSet_iff] at hg ⊢
  rcases hg with ⟨m, rfl⟩
  exact ⟨genInv m, genPerm_genInv m⟩

/-! ### 5. The Rubik's Cube Group as a Subgroup of `Equiv.Perm (Fin 54)` -/

/-- The Rubik's cube group `ℛ ≤ Equiv.Perm (Fin 54)`, generated by the 18 half-turn moves. -/
def RubiksGroup : Subgroup (Equiv.Perm (Fin 54)) :=
  Subgroup.closure (rubiksGenSet : Set (Equiv.Perm (Fin 54)))

/-- Definitional unfolding of `RubiksCube.RubiksGroup`. -/
theorem rubiksGroup_def :
    RubiksGroup = Subgroup.closure (rubiksGenSet : Set (Equiv.Perm (Fin 54))) := rfl

/-- Every element of `rubiksGenSet` belongs to `RubiksGroup`. -/
theorem mem_rubiksGroup_of_mem_rubiksGenSet {g : Equiv.Perm (Fin 54)} (hg : g ∈ rubiksGenSet) :
    g ∈ RubiksGroup :=
  Subgroup.subset_closure hg

/-- Every generator image `genPerm m` belongs to `RubiksGroup`. -/
theorem genPerm_mem_rubiksGroup (m : RubiksGen) : genPerm m ∈ RubiksGroup :=
  mem_rubiksGroup_of_mem_rubiksGenSet (mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)

/-- Every basic clockwise face turn `faceMove f` belongs to `RubiksGroup`. -/
theorem faceMove_mem_rubiksGroup (f : Face) : faceMove f ∈ RubiksGroup :=
  genPerm_mem_rubiksGroup (f, .cw)

/-- `RubiksGroup` is generated by the six clockwise quarter turns
`{moveR, moveL, moveU, moveD, moveF, moveB}` (`prelim.tex` line 111). -/
theorem rubiksGroup_eq_closure_faces :
    RubiksGroup = Subgroup.closure {moveR, moveL, moveU, moveD, moveF, moveB} := by
  apply le_antisymm
  · rw [RubiksGroup, Subgroup.closure_le]
    intro g hg
    rw [Finset.mem_coe, mem_rubiksGenSet_iff] at hg
    rcases hg with ⟨⟨f, t⟩, rfl⟩
    have hf : faceMove f ∈ Subgroup.closure {moveR, moveL, moveU, moveD, moveF, moveB} := by
      apply Subgroup.subset_closure
      cases f
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    cases t
    · exact hf
    · exact Subgroup.pow_mem _ hf 2
    · exact Subgroup.inv_mem _ hf
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact faceMove_mem_rubiksGroup .R
    · exact faceMove_mem_rubiksGroup .L
    · exact faceMove_mem_rubiksGroup .U
    · exact faceMove_mem_rubiksGroup .D
    · exact faceMove_mem_rubiksGroup .F
    · exact faceMove_mem_rubiksGroup .B

/-! ### 6. Fixed Center Stickers and Embedding into `Equiv.Perm (Fin 48)` -/

/-- The six 0-based center stickers `{4, 13, 22, 31, 40, 49}` (1-based `5, 14, 23, 32, 41, 50`). -/
def centerStickers : Finset (Fin 54) :=
  {4, 13, 22, 31, 40, 49}

/-- Definitional unfolding of `RubiksCube.centerStickers`. -/
theorem centerStickers_def : centerStickers = {4, 13, 22, 31, 40, 49} := rfl

/-- There are `6` center stickers. -/
theorem centerStickers_card : centerStickers.card = 6 := by decide

private lemma faceMove_apply_center (f : Face) {c : Fin 54} (hc : c ∈ centerStickers) :
    faceMove f c = c := by
  revert c hc
  cases f <;> decide

/-- Every element of `RubiksGroup` fixes all six center stickers (`prelim.tex` lines 12, 114). -/
theorem mem_rubiksGroup_apply_center {g : Equiv.Perm (Fin 54)} (hg : g ∈ RubiksGroup)
    {c : Fin 54} (hc : c ∈ centerStickers) : g c = c := by
  rw [rubiksGroup_eq_closure_faces] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact faceMove_apply_center .R hc
    · exact faceMove_apply_center .L hc
    · exact faceMove_apply_center .U hc
    · exact faceMove_apply_center .D hc
    · exact faceMove_apply_center .F hc
    · exact faceMove_apply_center .B hc
  | one => rfl
  | mul x y _ _ ihx ihy => rw [Equiv.Perm.mul_apply, ihy, ihx]
  | inv x _ ihx => exact Equiv.Perm.inv_eq_iff_eq.mpr ihx.symm

/-- The 48 non-center stickers on the cube. -/
def nonCenterFinset : Finset (Fin 54) :=
  Finset.univ \ centerStickers

/-- Definitional unfolding of `RubiksCube.nonCenterFinset`. -/
theorem nonCenterFinset_def : nonCenterFinset = Finset.univ \ centerStickers := rfl

/-- There are `48` non-center stickers. -/
theorem nonCenterFinset_card : nonCenterFinset.card = 48 := by decide

@[simp, grind =]
theorem mem_nonCenterFinset_iff {x : Fin 54} : x ∈ nonCenterFinset ↔ x ∉ centerStickers := by
  simp [nonCenterFinset]

/-- Explicit bijection between the 48 non-center stickers `{x : Fin 54 // x ∉ centerStickers}`
and `Fin 48`. -/
def nonCenterEquiv : {x : Fin 54 // x ∉ centerStickers} ≃ Fin 48 :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_nonCenterFinset_iff.symm).trans
    (nonCenterFinset.orderIsoOfFin nonCenterFinset_card).toEquiv.symm

/-- Definitional unfolding of `RubiksCube.nonCenterEquiv`. -/
theorem nonCenterEquiv_def :
    nonCenterEquiv =
      (Equiv.subtypeEquivRight fun _ ↦ mem_nonCenterFinset_iff.symm).trans
        (nonCenterFinset.orderIsoOfFin nonCenterFinset_card).toEquiv.symm := rfl

/-- Every element of `RubiksGroup` preserves the set of 48 non-center stickers. -/
theorem mem_rubiksGroup_notMem_center {g : Equiv.Perm (Fin 54)} (hg : g ∈ RubiksGroup)
    {x : Fin 54} (hx : x ∉ centerStickers) : g x ∉ centerStickers := by
  intro hgx
  apply hx
  have hfix : g⁻¹ (g x) = g x := mem_rubiksGroup_apply_center (RubiksGroup.inv_mem hg) hgx
  have hxeq : x = g x := by simpa using hfix
  rwa [hxeq]

/-- Restriction of elements of `RubiksGroup` to permutations of the 48 non-center stickers. -/
def restrictToNonCenter :
    RubiksGroup →* Equiv.Perm {x : Fin 54 // x ∉ centerStickers} where
  toFun g :=
    { toFun := fun x ↦ ⟨g.1 x.1, mem_rubiksGroup_notMem_center g.2 x.2⟩
      invFun := fun x ↦ ⟨g.1⁻¹ x.1, mem_rubiksGroup_notMem_center (RubiksGroup.inv_mem g.2) x.2⟩
      left_inv := fun x ↦ Subtype.ext (g.1.left_inv x.1)
      right_inv := fun x ↦ Subtype.ext (g.1.right_inv x.1) }
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

/-- Definitional unfolding of `RubiksCube.restrictToNonCenter`. -/
theorem restrictToNonCenter_def (g : RubiksGroup) :
    restrictToNonCenter g =
      { toFun := fun x ↦ ⟨g.1 x.1, mem_rubiksGroup_notMem_center g.2 x.2⟩
        invFun := fun x ↦ ⟨g.1⁻¹ x.1, mem_rubiksGroup_notMem_center (RubiksGroup.inv_mem g.2) x.2⟩
        left_inv := fun x ↦ Subtype.ext (g.1.left_inv x.1)
        right_inv := fun x ↦ Subtype.ext (g.1.right_inv x.1) } := rfl

@[simp, grind =]
theorem restrictToNonCenter_apply (g : RubiksGroup) (x : {x : Fin 54 // x ∉ centerStickers}) :
    restrictToNonCenter g x = ⟨g.1 x.1, mem_rubiksGroup_notMem_center g.2 x.2⟩ := rfl

/-- `restrictToNonCenter` is injective because every element of `RubiksGroup` fixes all centers. -/
theorem restrictToNonCenter_injective : Function.Injective restrictToNonCenter := by
  intro g h hgh
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  by_cases hx : x ∈ centerStickers
  · rw [mem_rubiksGroup_apply_center g.2 hx, mem_rubiksGroup_apply_center h.2 hx]
  · exact congrArg Subtype.val (DFunLike.congr_fun hgh ⟨x, hx⟩)

/-- Canonical group homomorphism `RubiksGroup →* Equiv.Perm (Fin 48)` obtained by restricting
cube permutations to the 48 non-center stickers (`prelim.tex` lines 12, 114). -/
def rubiksGroupEmbedding48 : RubiksGroup →* Equiv.Perm (Fin 48) :=
  nonCenterEquiv.permCongrHom.toMonoidHom.comp restrictToNonCenter

/-- Definitional unfolding of `RubiksCube.rubiksGroupEmbedding48`. -/
theorem rubiksGroupEmbedding48_def :
    rubiksGroupEmbedding48 =
      nonCenterEquiv.permCongrHom.toMonoidHom.comp restrictToNonCenter := rfl

@[simp, grind =]
theorem rubiksGroupEmbedding48_apply (g : RubiksGroup) (i : Fin 48) :
    rubiksGroupEmbedding48 g i =
      nonCenterEquiv
        ⟨g.1 (nonCenterEquiv.symm i).1,
          mem_rubiksGroup_notMem_center g.2 (nonCenterEquiv.symm i).2⟩ := rfl

/-- `rubiksGroupEmbedding48` is injective, realizing `RubiksGroup` as a subgroup of
`Equiv.Perm (Fin 48)` (`prelim.tex` lines 12, 114). -/
theorem rubiksGroupEmbedding48_injective : Function.Injective rubiksGroupEmbedding48 :=
  nonCenterEquiv.permCongrHom.injective.comp restrictToNonCenter_injective

/-! ### 7. Cayley Graph `G_ℛ`, Vertex Transitivity, Connectedness, and Word-Length Bound -/

/-- `Fintype` instance on `RubiksGroup` inherited from finiteness of `Equiv.Perm (Fin 54)`. -/
noncomputable instance instFintypeRubiksGroup : Fintype RubiksGroup :=
  Fintype.ofFinite RubiksGroup

/-- The 18-element generating set `rubiksGenSet` viewed as a subset of `RubiksGroup`. -/
def rubiksGenSetSub : Set RubiksGroup :=
  {g | g.1 ∈ rubiksGenSet}

/-- Definitional unfolding of `RubiksCube.rubiksGenSetSub`. -/
theorem rubiksGenSetSub_def : rubiksGenSetSub = {g : RubiksGroup | g.1 ∈ rubiksGenSet} := rfl

@[simp, grind =]
theorem mem_rubiksGenSetSub_iff {g : RubiksGroup} :
    g ∈ rubiksGenSetSub ↔ g.1 ∈ rubiksGenSet := Iff.rfl

/-- The half-turn-metric Cayley graph `G_ℛ` of `RubiksGroup` with generating set `rubiksGenSetSub`
(`prelim.tex` lines 121–125). -/
def rubiksGraph : SimpleGraph RubiksGroup :=
  SimpleGraph.mulCayley rubiksGenSetSub

/-- Definitional unfolding of `RubiksCube.rubiksGraph`. -/
theorem rubiksGraph_def : rubiksGraph = SimpleGraph.mulCayley rubiksGenSetSub := rfl

/-- The Rubik's cube Cayley graph `rubiksGraph` is vertex-transitive (`lemma:cayley`). -/
theorem rubiksGraph_isVertexTransitive : rubiksGraph.IsVertexTransitive :=
  SimpleGraph.mulCayley_isVertexTransitive rubiksGenSetSub

private lemma subgroup_closure_rubiksGenSetSub_eq_top :
    Subgroup.closure rubiksGenSetSub = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rcases g with ⟨x, hx⟩
  change x ∈ RubiksGroup at hx
  rw [rubiksGroup_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    exact Subgroup.subset_closure hy
  | one =>
    exact Subgroup.one_mem _
  | mul a b ha hb iha ihb =>
    exact Subgroup.mul_mem _ (iha ha) (ihb hb)
  | inv a ha iha =>
    exact Subgroup.inv_mem _ (iha ha)

/-- The Rubik's cube Cayley graph `rubiksGraph` is connected. -/
theorem rubiksGraph_connected : rubiksGraph.Connected :=
  SimpleGraph.mulCayley_connected_iff.mpr subgroup_closure_rubiksGenSetSub_eq_top

/-- `RubiksGroup` is nontrivial (`moveR ≠ 1`). -/
theorem nontrivial_rubiksGroup : Nontrivial RubiksGroup := by
  refine ⟨⟨1, ⟨moveR, faceMove_mem_rubiksGroup .R⟩, ?_⟩⟩
  intro h
  have h1 : (1 : Equiv.Perm (Fin 54)) = moveR := congrArg Subtype.val h
  have h2 : (1 : Equiv.Perm (Fin 54)) 2 = moveR 2 := congrArg (fun p ↦ p 2) h1
  revert h2
  decide

/-- `RubiksGroup` has at least `2` elements. -/
theorem two_le_card_rubiksGroup : 2 ≤ Fintype.card RubiksGroup := by
  have hnt := nontrivial_rubiksGroup
  exact Fintype.one_lt_card

private lemma dist_le_length_of_eq_mul_prod (w : List RubiksGen) (x y : RubiksGroup)
    (hw : y.1 = x.1 * (w.map genPerm).prod) : rubiksGraph.dist x y ≤ w.length := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := Subtype.ext (by simpa using hw.symm)
    subst hxy
    simp
  | cons m ws ih =>
    let step : RubiksGroup := ⟨genPerm m, genPerm_mem_rubiksGroup m⟩
    let z : RubiksGroup := x * step
    have hzy : y.1 = z.1 * (ws.map genPerm).prod := by
      simpa [z, step, mul_assoc] using hw
    have ihz := ih z hzy
    have hxne : x ≠ z := by
      intro hxz
      have hstep1 : step = 1 := by
        simpa [z] using congrArg (x⁻¹ * ·) hxz.symm
      have hm1 : genPerm m = 1 := congrArg Subtype.val hstep1
      exact one_notMem_rubiksGenSet (hm1 ▸ mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩)
    have hmem : x⁻¹ * z ∈ rubiksGenSetSub := by
      rw [mem_rubiksGenSetSub_iff]
      have hmul : (x⁻¹ * z).1 = genPerm m := by
        simp [z, step]
      rw [hmul]
      exact mem_rubiksGenSet_iff.mpr ⟨m, rfl⟩
    have hadj : rubiksGraph.Adj x z :=
      (SimpleGraph.mulCayley_adj rubiksGenSetSub x z).mpr ⟨hxne, Or.inl hmem⟩
    have hdist1 : rubiksGraph.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have htri := rubiksGraph_connected.dist_triangle (u := x) (v := z) (w := y)
    rw [hdist1] at htri
    rw [List.length_cons]
    omega

/-- Any group element `g : RubiksGroup` expressible as a product of a word `w : List RubiksGen`
lies at graph distance at most `w.length` from the solved state `1 : RubiksGroup`. -/
theorem dist_one_le_length_of_eq_prod (w : List RubiksGen) (g : RubiksGroup)
    (hw : g.1 = (w.map genPerm).prod) : rubiksGraph.dist 1 g ≤ w.length :=
  dist_le_length_of_eq_mul_prod w 1 g (by simpa using hw)

end RubiksCube
