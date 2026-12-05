module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.SquarePieces
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Open Conjectures, Square Piece Itineraries, and Asymptotic Step Conjecture

This module formalizes Sections 5.1 and 5.2 (`fourth_polygons.tex:1074-1209`) of Lael
Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard
Lean axioms:

* **Section 5.1 conjectures and question**: `everyPolygonAdmitsThreePeriodicOrbit`,
  `existsPolygonWithUnboundedOrbit`, `singularitySet`,
  `polygonSingularityDimHGtOneAndDenseOrbit`, `squareOpenBallDivergingOrbitConjecture`, and
  the proved implications `polygonSingularityDimHGtOneAndDenseOrbit_imp_unboundedOrbit` and
  `squareOpenBallDivergingOrbitConjecture_imp_unboundedOrbit`.
* **Section 5.2 piece itineraries, composability, and witness**: `FollowsPieceItinerary`,
  `PieceAdjacent`, `ValidPieceWord`, `followsPieceItinerary_imp_validPieceWord`, the piece blocks
  `wordA1`, `wordA2`, `wordA4Literal`, `wordA4Repaired`, `wordB1`, `wordB2`, `wordB3`,
  `wordTRepaired`, `wordTRightStrip`, non-realizability proofs for the literal `A_{4,n}` formula
  and `+x`-strip alignment, `squareAsymptoticStepConjecture`, and the realized 3-step orbit
  witness at `(!₂[(1 / 2 : ℝ), 20])` following `[(0, 1, 3), (1, 3, 1), (3, 1, 3)]`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry ENNReal Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Open Conjectures and Implications (`fourth_polygons.tex:1077-1139`) -/

section Conjectures

/-- Conjecture (`fourth_polygons.tex:1084-1086`): every strictly positively convex polygonal outer
length billiard admits a periodic orbit of minimal period `3`. -/
def everyPolygonAdmitsThreePeriodicOrbit : Prop :=
  ∀ {n : ℕ} (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation →
    ∃ x ∈ nonsingularDomain (Q.hull ℝ),
      (outerLengthBilliard (Q.hull ℝ))^[3] x = x ∧
        x ≠ outerLengthBilliard (Q.hull ℝ) x

/-- Definitional expansion of `everyPolygonAdmitsThreePeriodicOrbit`. -/
theorem everyPolygonAdmitsThreePeriodicOrbit_def :
    everyPolygonAdmitsThreePeriodicOrbit =
      (∀ {n : ℕ} (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation →
        ∃ x ∈ nonsingularDomain (Q.hull ℝ),
          (outerLengthBilliard (Q.hull ℝ))^[3] x = x ∧
            x ≠ outerLengthBilliard (Q.hull ℝ) x) := by rfl

/-- Question (`fourth_polygons.tex:1106-1109`): does there exist a strictly positively convex
polygon `Q` admitting an unbounded forward non-singular orbit under `outerLengthBilliard`? -/
def existsPolygonWithUnboundedOrbit : Prop :=
  ∃ (n : ℕ) (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation ∧
    ∃ x ∈ nonsingularDomain (Q.hull ℝ),
      ¬ Bornology.IsBounded (Set.range fun k : ℕ ↦ (outerLengthBilliard (Q.hull ℝ))^[k] x)

/-- Definitional expansion of `existsPolygonWithUnboundedOrbit`. -/
theorem existsPolygonWithUnboundedOrbit_def :
    existsPolygonWithUnboundedOrbit =
      (∃ (n : ℕ) (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation ∧
        ∃ x ∈ nonsingularDomain (Q.hull ℝ),
          ¬ Bornology.IsBounded
            (Set.range fun k : ℕ ↦ (outerLengthBilliard (Q.hull ℝ))^[k] x)) := by rfl

/-- The closed singularity set $\overline{(\mathbb{R}^2 \setminus Q) \setminus \Omega}$ of
the outer length billiard about a polygon `Q`. -/
def singularitySet {n : ℕ} (Q : Polygon Plane n) : Set Plane :=
  closure ((Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ))

/-- Definitional expansion of `singularitySet`. -/
theorem singularitySet_def {n : ℕ} (Q : Polygon Plane n) :
    singularitySet Q = closure ((Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ)) := by rfl

/-- `singularitySet Q` is closed in `Plane`. -/
theorem isClosed_singularitySet {n : ℕ} (Q : Polygon Plane n) : IsClosed (singularitySet Q) :=
  isClosed_closure

/-- Every point outside `Q.hull ℝ` whose forward orbit hits a singular step lies in
`singularitySet Q`. -/
theorem diff_nonsingularDomain_subset_singularitySet {n : ℕ} (Q : Polygon Plane n) :
    (Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ) ⊆ singularitySet Q :=
  subset_closure

/-- No forward non-singular point `x ∈ nonsingularDomain (Q.hull ℝ)` can have orbit closure
equal to the unclosed complement `(Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ)`, motivating the
closure in `singularitySet`. -/
theorem not_closure_orbit_eq_sdiff_nonsingular {n : ℕ} (Q : Polygon Plane n)
    {x : Plane} (hx : x ∈ nonsingularDomain (Q.hull ℝ)) :
    closure (Set.range fun k : ℕ ↦ (outerLengthBilliard (Q.hull ℝ))^[k] x) ≠
      (Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ) := by
  intro heq
  have hx_mem : x ∈ (Q.hull ℝ)ᶜ \ nonsingularDomain (Q.hull ℝ) := by
    rw [← heq]; exact subset_closure ⟨0, rfl⟩
  exact hx_mem.2 hx

/-- Conjecture (`fourth_polygons.tex:1113-1117`): for every strictly positively convex polygon `Q`,
the closed singularity set `singularitySet Q` has Hausdorff dimension strictly greater than `1` and
equals the closure of some forward non-singular orbit. -/
def polygonSingularityDimHGtOneAndDenseOrbit : Prop :=
  ∀ {n : ℕ} (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation →
    (1 : ℝ≥0∞) < dimH (singularitySet Q) ∧
      ∃ x ∈ nonsingularDomain (Q.hull ℝ),
        closure (Set.range fun k : ℕ ↦ (outerLengthBilliard (Q.hull ℝ))^[k] x) =
          singularitySet Q

/-- Definitional expansion of `polygonSingularityDimHGtOneAndDenseOrbit`. -/
theorem polygonSingularityDimHGtOneAndDenseOrbit_def :
    polygonSingularityDimHGtOneAndDenseOrbit =
      (∀ {n : ℕ} (Q : Polygon Plane n), Q.IsStrictlyPosConvex stdPlaneOrientation →
        (1 : ℝ≥0∞) < dimH (singularitySet Q) ∧
          ∃ x ∈ nonsingularDomain (Q.hull ℝ),
            closure (Set.range fun k : ℕ ↦ (outerLengthBilliard (Q.hull ℝ))^[k] x) =
              singularitySet Q) := by rfl

/-- Conjecture (`fourth_polygons.tex:1135-1139`, `conj:square`): there exists an open ball in
`Plane` consisting entirely of non-singular points around `stdSquare` whose forward orbits
diverge to infinity. -/
def squareOpenBallDivergingOrbitConjecture : Prop :=
  ∃ c : Plane, ∃ r : ℝ, 0 < r ∧
    ∀ x ∈ Metric.ball c r,
      x ∈ nonsingularDomain (stdSquare.hull ℝ) ∧
        Filter.Tendsto (fun k : ℕ ↦ ‖(outerLengthBilliard (stdSquare.hull ℝ))^[k] x‖)
          Filter.atTop Filter.atTop

/-- Definitional expansion of `squareOpenBallDivergingOrbitConjecture`. -/
theorem squareOpenBallDivergingOrbitConjecture_def :
    squareOpenBallDivergingOrbitConjecture =
      (∃ c : Plane, ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ Metric.ball c r,
          x ∈ nonsingularDomain (stdSquare.hull ℝ) ∧
            Filter.Tendsto (fun k : ℕ ↦ ‖(outerLengthBilliard (stdSquare.hull ℝ))^[k] x‖)
              Filter.atTop Filter.atTop) := by rfl

private lemma mem_clockwiseSideRay_stdSquare_zero {C : ℝ} (hC : 0 ≤ C) :
    !₂[C + 2, (1 : ℝ)] ∈ clockwiseSideRay stdSquare 0 := by
  rw [mem_clockwiseSideRay_iff, show finRotate 4 0 = (1 : Fin 4) by decide,
    stdSquare_zero, stdSquare_one, sbtw_iff_mem_image_Ioo_and_ne]
  have hden : 0 < C + 3 := by linarith
  refine ⟨⟨2 / (C + 3), ⟨div_pos two_pos hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩, ?_⟩
  · rw [AffineMap.lineMap_apply_module']
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · field_simp [hden.ne']; ring
    · ring
  · intro h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [Matrix.cons_val_zero] at h0; linarith

/-- The singularity set `singularitySet stdSquare` is unbounded because `clockwiseSideRay
stdSquare 0` is unbounded and disjoint from `nonsingularDomain (stdSquare.hull ℝ)`. -/
theorem not_isBounded_singularitySet_stdSquare : ¬ Bornology.IsBounded (singularitySet stdSquare) :=
  by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set C := max 0 R
  set p : Plane := !₂[C + 2, (1 : ℝ)]
  have hp_ray : p ∈ clockwiseSideRay stdSquare 0 :=
    mem_clockwiseSideRay_stdSquare_zero (le_max_left _ _)
  have hp_not_ns : ¬ IsOneStepNonsingular (stdSquare.hull ℝ) p := fun hns ↦
    ((isOneStepNonsingular_hull_iff isStrictlyPosConvex_stdSquare).mp hns).2 0 hp_ray
  have hp_out : p ∉ stdSquare.hull ℝ := by
    rw [mem_hull_stdSquare_iff]; intro ⟨h0, _⟩
    simp only [p, Matrix.cons_val_zero] at h0
    linarith [le_abs_self (C + 2), le_max_left 0 R, abs_le.mp h0]
  have hp_sing : p ∈ singularitySet stdSquare :=
    diff_nonsingularDomain_subset_singularitySet stdSquare
      ⟨hp_out, fun hdom ↦ hp_not_ns (mem_nonsingularDomain_iff.mp hdom 0)⟩
  have hnorm : C + 2 ≤ ‖p‖ := by
    have hle := PiLp.norm_apply_le p 0
    rw [Real.norm_eq_abs] at hle
    simp only [p, Matrix.cons_val_zero] at hle
    have : |(C + 2 : ℝ)| = C + 2 := abs_of_pos (by linarith [le_max_left 0 R])
    linarith
  linarith [hR p hp_sing, le_max_right 0 R]

/-- The dense-singularity-orbit conjecture implies the existence of an unbounded orbit
(`fourth_polygons.tex:1115-1116`). -/
theorem polygonSingularityDimHGtOneAndDenseOrbit_imp_unboundedOrbit
    (h : polygonSingularityDimHGtOneAndDenseOrbit) : existsPolygonWithUnboundedOrbit := by
  obtain ⟨_, x, hx_dom, hx_cl⟩ := h stdSquare isStrictlyPosConvex_stdSquare
  refine ⟨4, stdSquare, isStrictlyPosConvex_stdSquare, x, hx_dom, fun hb ↦ ?_⟩
  exact not_isBounded_singularitySet_stdSquare (hx_cl ▸ hb.closure)

/-- The open-ball diverging-orbit conjecture (`conj:square`) implies the existence of an unbounded
orbit (`existsPolygonWithUnboundedOrbit`). -/
theorem squareOpenBallDivergingOrbitConjecture_imp_unboundedOrbit
    (h : squareOpenBallDivergingOrbitConjecture) : existsPolygonWithUnboundedOrbit := by
  obtain ⟨c, r, hr, hball⟩ := h
  obtain ⟨hc_dom, hc_tend⟩ := hball c (Metric.mem_ball_self hr)
  refine ⟨4, stdSquare, isStrictlyPosConvex_stdSquare, c, hc_dom, fun hb ↦ ?_⟩
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hc_tend (R + 1)).exists
  exact absurd (hR _ ⟨k, rfl⟩) (by linarith)

end Conjectures

/-! ### Section 2: Piece Itineraries, Composability, and Words (`fourth_polygons.tex:1191-1208`) -/

section PieceWords

/-- A point `x` follows the square piece itinerary `w : List (Fin 4 × Fin 4 × Fin 4)` if at step
`m` its iterate lies in `squarePieceDomain w[m].1 w[m].2.1 w[m].2.2`. -/
def FollowsPieceItinerary (x : Plane) : List (Fin 4 × Fin 4 × Fin 4) → Prop
  | [] => True
  | t :: rest =>
    x ∈ squarePieceDomain t.1 t.2.1 t.2.2 ∧
      FollowsPieceItinerary (outerLengthBilliard (stdSquare.hull ℝ) x) rest

/-- Definitional expansion of `FollowsPieceItinerary`. -/
theorem followsPieceItinerary_def (x : Plane) (w : List (Fin 4 × Fin 4 × Fin 4)) :
    FollowsPieceItinerary x w = match w with
      | [] => True
      | t :: rest =>
        x ∈ squarePieceDomain t.1 t.2.1 t.2.2 ∧
          FollowsPieceItinerary (outerLengthBilliard (stdSquare.hull ℝ) x) rest := by
  cases w <;> rfl

/-- Empty piece itineraries hold trivially. -/
@[simp] theorem followsPieceItinerary_nil (x : Plane) : FollowsPieceItinerary x [] := trivial

/-- Cons characterization of `FollowsPieceItinerary`. -/
@[simp] theorem followsPieceItinerary_cons {x : Plane} {t : Fin 4 × Fin 4 × Fin 4}
    {rest : List (Fin 4 × Fin 4 × Fin 4)} :
    FollowsPieceItinerary x (t :: rest) ↔
      x ∈ squarePieceDomain t.1 t.2.1 t.2.2 ∧
        FollowsPieceItinerary (outerLengthBilliard (stdSquare.hull ℝ) x) rest := by rfl

/-- Concatenation characterization of `FollowsPieceItinerary`. -/
theorem followsPieceItinerary_append (x : Plane) (w₁ w₂ : List (Fin 4 × Fin 4 × Fin 4)) :
    FollowsPieceItinerary x (w₁ ++ w₂) ↔
      FollowsPieceItinerary x w₁ ∧
        FollowsPieceItinerary ((outerLengthBilliard (stdSquare.hull ℝ))^[w₁.length] x) w₂ := by
  induction w₁ generalizing x with
  | nil => simp
  | cons t rest ih =>
    simp only [List.cons_append, followsPieceItinerary_cons, List.length_cons,
      Function.iterate_succ_apply, ih, and_assoc]

/-- Every triple occurring in a realized itinerary belongs to `realizedSquareTriples`. -/
theorem mem_realizedSquareTriples_of_followsPieceItinerary {x : Plane}
    {w : List (Fin 4 × Fin 4 × Fin 4)} (hw : FollowsPieceItinerary x w) :
    ∀ t ∈ w, t ∈ realizedSquareTriples := by
  induction w generalizing x with
  | nil => intro t ht; simp at ht
  | cons t rest ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases (mem_squarePieceDomain_iff.mp (followsPieceItinerary_cons.mp hw).1) with
        ⟨hx_sv, hl, hr, hk⟩
      rw [show s = (s.1, s.2.1, s.2.2) from rfl, ← hl, ← hr, ← hk]
      exact squarePiece_exhaustive hx_sv
    · exact ih (followsPieceItinerary_cons.mp hw).2 s hs

/-- Piece transition compatibility condition: since $L(T x) = R(x)$, a transition from
`t₁ = (i₁, j₁, k₁)` to `t₂ = (i₂, j₂, k₂)` requires `i₂ = j₁` and `j₂ = k₁`. -/
def PieceAdjacent (t₁ t₂ : Fin 4 × Fin 4 × Fin 4) : Prop :=
  t₂.1 = t₁.2.1 ∧ t₂.2.1 = t₁.2.2

/-- Definitional expansion of `PieceAdjacent`. -/
theorem pieceAdjacent_def (t₁ t₂ : Fin 4 × Fin 4 × Fin 4) :
    PieceAdjacent t₁ t₂ = (t₂.1 = t₁.2.1 ∧ t₂.2.1 = t₁.2.2) := by rfl

/-- Characterization of `PieceAdjacent`. -/
@[simp] theorem pieceAdjacent_iff (t₁ t₂ : Fin 4 × Fin 4 × Fin 4) :
    PieceAdjacent t₁ t₂ ↔ t₂.1 = t₁.2.1 ∧ t₂.2.1 = t₁.2.2 := by rfl

/-- A list of square piece triples is composable (`ValidPieceWord`) when every consecutive pair
satisfies `PieceAdjacent`. -/
def ValidPieceWord : List (Fin 4 × Fin 4 × Fin 4) → Prop
  | [] => True
  | [_] => True
  | t₁ :: t₂ :: rest => PieceAdjacent t₁ t₂ ∧ ValidPieceWord (t₂ :: rest)

/-- Definitional expansion of `ValidPieceWord`. -/
theorem validPieceWord_def (w : List (Fin 4 × Fin 4 × Fin 4)) :
    ValidPieceWord w = match w with
      | [] => True
      | [_] => True
      | t₁ :: t₂ :: rest => PieceAdjacent t₁ t₂ ∧ ValidPieceWord (t₂ :: rest) := by
  cases w with
  | nil => rfl
  | cons _ tail => cases tail <;> rfl

/-- The empty word is valid. -/
@[simp] theorem validPieceWord_nil : ValidPieceWord [] := trivial

/-- Every singleton word is valid. -/
@[simp] theorem validPieceWord_singleton (t : Fin 4 × Fin 4 × Fin 4) : ValidPieceWord [t] := trivial

/-- Cons-cons characterization of `ValidPieceWord`. -/
@[simp] theorem validPieceWord_cons_cons {t₁ t₂ : Fin 4 × Fin 4 × Fin 4}
    {rest : List (Fin 4 × Fin 4 × Fin 4)} :
    ValidPieceWord (t₁ :: t₂ :: rest) ↔ PieceAdjacent t₁ t₂ ∧ ValidPieceWord (t₂ :: rest) := by
  rfl

/-- Append lemma for `ValidPieceWord`: two valid words compose into a valid word whenever the last
element of the first is `PieceAdjacent` to the first element of the second. -/
theorem validPieceWord_append {w₁ w₂ : List (Fin 4 × Fin 4 × Fin 4)}
    (h₁ : ValidPieceWord w₁) (h₂ : ValidPieceWord w₂)
    (hlink : ∀ (hne₁ : w₁ ≠ []) (hne₂ : w₂ ≠ []),
      PieceAdjacent (w₁.getLast hne₁) (w₂.head hne₂)) :
    ValidPieceWord (w₁ ++ w₂) := by
  induction w₁ with
  | nil => simpa using h₂
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases w₂ with
      | nil => simp
      | cons b tail =>
        refine validPieceWord_cons_cons.mpr ⟨?_, h₂⟩
        simpa using hlink (List.cons_ne_nil a []) (List.cons_ne_nil b tail)
    | cons b tail =>
      rcases validPieceWord_cons_cons.mp h₁ with ⟨hab, hrest⟩
      refine validPieceWord_cons_cons.mpr ⟨hab, ih hrest fun hne₁ hne₂ ↦ ?_⟩
      simpa [List.getLast_cons hne₁] using hlink (List.cons_ne_nil a _) hne₂

/-- Every realized square piece itinerary `FollowsPieceItinerary x w` is a `ValidPieceWord`. -/
theorem followsPieceItinerary_imp_validPieceWord {x : Plane} {w : List (Fin 4 × Fin 4 × Fin 4)}
    (hw : FollowsPieceItinerary x w) : ValidPieceWord w := by
  induction w generalizing x with
  | nil => simp
  | cons t₁ rest ih =>
    cases rest with
    | nil => simp
    | cons t₂ tail =>
      rcases followsPieceItinerary_cons.mp hw with ⟨hx₁, hrest⟩
      rcases followsPieceItinerary_cons.mp hrest with ⟨hx₂, _⟩
      refine validPieceWord_cons_cons.mpr ⟨?_, ih hrest⟩
      rcases mem_squarePieceDomain_iff.mp hx₁ with ⟨hx₁_sv, _, hr₁, hk₁⟩
      rcases mem_squarePieceDomain_iff.mp hx₂ with ⟨_, hl₂, hr₂, _⟩
      rw [pieceAdjacent_iff]
      refine ⟨?_, hr₂.symm.trans hk₁⟩
      rw [← hl₂, leftVertex_outerLengthBilliard isStrictlyPosConvex_stdSquare
        (singleVertexNonsingular_iff.mp hx₁_sv).1]
      exact hr₁

/-- Piece $E_1 := T_{313}$ (`(2, 0, 2)` in `Fin 4` indexing). -/
def pieceE1 : Fin 4 × Fin 4 × Fin 4 := (2, 0, 2)
/-- Piece $E_2 := T_{424}$ (`(3, 1, 3)` in `Fin 4` indexing). -/
def pieceE2 : Fin 4 × Fin 4 × Fin 4 := (3, 1, 3)
/-- Piece $E_3 := T_{131}$ (`(0, 2, 0)` in `Fin 4` indexing). -/
def pieceE3 : Fin 4 × Fin 4 × Fin 4 := (0, 2, 0)
/-- Piece $E_4 := T_{242}$ (`(1, 3, 1)` in `Fin 4` indexing). -/
def pieceE4 : Fin 4 × Fin 4 × Fin 4 := (1, 3, 1)

/-- Definitional expansion of `pieceE1`. -/
theorem pieceE1_def : pieceE1 = (2, 0, 2) := by rfl
/-- Definitional expansion of `pieceE2`. -/
theorem pieceE2_def : pieceE2 = (3, 1, 3) := by rfl
/-- Definitional expansion of `pieceE3`. -/
theorem pieceE3_def : pieceE3 = (0, 2, 0) := by rfl
/-- Definitional expansion of `pieceE4`. -/
theorem pieceE4_def : pieceE4 = (1, 3, 1) := by rfl

/-- Itinerary word for $A_{1,n} := T_{134} \circ (E_1 \circ E_3)^n \circ E_1 \circ T_{231}$
(applied left-to-right in orbit order). -/
def wordA1 (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1, 2, 0), pieceE1] ++ List.flatten (List.replicate n [pieceE3, pieceE1]) ++ [(0, 2, 3)]

/-- Definitional expansion of `wordA1`. -/
theorem wordA1_def (n : ℕ) :
    wordA1 n =
      [(1, 2, 0), pieceE1] ++ List.flatten (List.replicate n [pieceE3, pieceE1]) ++
        [(0, 2, 3)] := by rfl

/-- Itinerary word for $A_{2,n} := T_{241} \circ (E_2 \circ E_4)^n \circ E_2 \circ T_{342}$. -/
def wordA2 (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(2, 3, 1), pieceE2] ++ List.flatten (List.replicate n [pieceE4, pieceE2]) ++ [(1, 3, 0)]

/-- Definitional expansion of `wordA2`. -/
theorem wordA2_def (n : ℕ) :
    wordA2 n =
      [(2, 3, 1), pieceE2] ++ List.flatten (List.replicate n [pieceE4, pieceE2]) ++
        [(1, 3, 0)] := by rfl

/-- Literal itinerary word from `fourth_polygons.tex:1196` for
$A_{4,n} := T_{423} \circ (E_3 \circ E_1)^n \circ E_3 \circ T_{124}$. -/
def wordA4Literal (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 3), pieceE3] ++ List.flatten (List.replicate n [pieceE1, pieceE3]) ++ [(3, 1, 2)]

/-- Definitional expansion of `wordA4Literal`. -/
theorem wordA4Literal_def (n : ℕ) :
    wordA4Literal n =
      [(0, 1, 3), pieceE3] ++ List.flatten (List.replicate n [pieceE1, pieceE3]) ++
        [(3, 1, 2)] := by rfl

/-- Repaired composable itinerary word $T_{423} \circ (E_4 \circ E_2)^n \circ E_4 \circ T_{124}$
(the $-1$ / $+3$ rotational conjugate of $A_{1,n}$). -/
def wordA4Repaired (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 3), pieceE4] ++ List.flatten (List.replicate n [pieceE2, pieceE4]) ++ [(3, 1, 2)]

/-- Definitional expansion of `wordA4Repaired`. -/
theorem wordA4Repaired_def (n : ℕ) :
    wordA4Repaired n =
      [(0, 1, 3), pieceE4] ++ List.flatten (List.replicate n [pieceE2, pieceE4]) ++
        [(3, 1, 2)] := by rfl

/-- Itinerary word for $B_{1,n} := T_{312} \circ (E_3 \circ E_1)^{n+1} \circ T_{231}$. -/
def wordB1 (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1, 2, 0)] ++ List.flatten (List.replicate (n + 1) [pieceE1, pieceE3]) ++ [(2, 0, 1)]

/-- Definitional expansion of `wordB1`. -/
theorem wordB1_def (n : ℕ) :
    wordB1 n =
      [(1, 2, 0)] ++ List.flatten (List.replicate (n + 1) [pieceE1, pieceE3]) ++
        [(2, 0, 1)] := by rfl

/-- Itinerary word for $B_{2,n} := T_{423} \circ (E_4 \circ E_2)^{n+1} \circ T_{342}$. -/
def wordB2 (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(2, 3, 1)] ++ List.flatten (List.replicate (n + 1) [pieceE2, pieceE4]) ++ [(3, 1, 2)]

/-- Definitional expansion of `wordB2`. -/
theorem wordB2_def (n : ℕ) :
    wordB2 n =
      [(2, 3, 1)] ++ List.flatten (List.replicate (n + 1) [pieceE2, pieceE4]) ++
        [(3, 1, 2)] := by rfl

/-- Itinerary word for $B_{3,n} := T_{134} \circ (E_1 \circ E_3)^{n+1} \circ T_{413}$. -/
def wordB3 (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  [(3, 0, 2)] ++ List.flatten (List.replicate (n + 1) [pieceE3, pieceE1]) ++ [(0, 2, 3)]

/-- Definitional expansion of `wordB3`. -/
theorem wordB3_def (n : ℕ) :
    wordB3 n =
      [(3, 0, 2)] ++ List.flatten (List.replicate (n + 1) [pieceE3, pieceE1]) ++
        [(0, 2, 3)] := by rfl

/-- Repaired itinerary word for $T_n := B_{1,n} \circ B_{2,n} \circ B_{3,n} \circ A_{2,n} \circ
A_{1,n} \circ A_{4,n}^{\mathrm{rep}}$ starting on the top strip `T₁₂₄ = (0, 1, 3)`. -/
def wordTRepaired (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  wordA4Repaired n ++ wordA1 n ++ wordA2 n ++ wordB3 n ++ wordB2 n ++ wordB1 n

/-- Definitional expansion of `wordTRepaired`. -/
theorem wordTRepaired_def (n : ℕ) :
    wordTRepaired n =
      wordA4Repaired n ++ wordA1 n ++ wordA2 n ++ wordB3 n ++ wordB2 n ++ wordB1 n := by rfl

/-- Cyclically conjugated itinerary word starting on the `+x` right strip `T₄₁₃ = (3, 0, 2)`
via `B_{3,n} → B_{2,n} → B_{1,n} → A_{4,n}^{\mathrm{rep}} → A_{1,n} → A_{2,n}`. -/
def wordTRightStrip (n : ℕ) : List (Fin 4 × Fin 4 × Fin 4) :=
  wordB3 n ++ wordB2 n ++ wordB1 n ++ wordA4Repaired n ++ wordA1 n ++ wordA2 n

/-- Definitional expansion of `wordTRightStrip`. -/
theorem wordTRightStrip_def (n : ℕ) :
    wordTRightStrip n =
      wordB3 n ++ wordB2 n ++ wordB1 n ++ wordA4Repaired n ++ wordA1 n ++ wordA2 n := by rfl

/-- **Discrepancy (`fourth_polygons.tex:1196`)**: no point `x` can follow the literal formula
`wordA4Literal n` (`T_{124} → E_3 → ...`), since `T_{124}` exits to `(L, R) = (1, 3)` whereas
`E_3 = T_{131}` requires `(L, R) = (0, 2)`. -/
theorem not_followsPieceItinerary_wordA4Literal (x : Plane) (n : ℕ) :
    ¬ FollowsPieceItinerary x (wordA4Literal n) := by
  intro hw
  have hvalid := followsPieceItinerary_imp_validPieceWord hw
  rw [wordA4Literal_def] at hvalid
  have hadj : PieceAdjacent (0, 1, 3) pieceE3 := by
    simpa [List.cons_append] using (validPieceWord_cons_cons.mp hvalid).1
  rw [pieceE3_def, pieceAdjacent_iff] at hadj
  revert hadj; decide

private lemma validPieceWord_append_of_option {w₁ w₂ : List (Fin 4 × Fin 4 × Fin 4)}
    {a b : Fin 4 × Fin 4 × Fin 4} (h₁ : ValidPieceWord w₁) (h₂ : ValidPieceWord w₂)
    (hl : w₁.getLast? = some a) (hh : w₂.head? = some b) (hab : PieceAdjacent a b) :
    ValidPieceWord (w₁ ++ w₂) := by
  cases w₂ with
  | nil => simp at hh
  | cons b' tail =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    induction w₁ with
    | nil => simp at hl
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact validPieceWord_cons_cons.mpr ⟨hab, h₂⟩
      | cons y tail₁ =>
        rw [List.getLast?_cons_cons] at hl
        rcases validPieceWord_cons_cons.mp h₁ with ⟨hxy, hrest⟩
        exact validPieceWord_cons_cons.mpr ⟨hxy, ih hrest hl⟩

private lemma head?_append_of_some {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₁.head? = some a) : (l₁ ++ l₂).head? = some a := by
  cases l₁ with
  | nil => simp at h
  | cons x _ => simpa using h

private lemma getLast?_append_of_some {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₂.getLast? = some a) : (l₁ ++ l₂).getLast? = some a := by
  rw [List.getLast?_append]; simp [h]

private lemma validPieceWord_cycle_start (p q e : Fin 4 × Fin 4 × Fin 4)
    (hpq : PieceAdjacent p q) (hqp : PieceAdjacent q p) (hpe : PieceAdjacent p e) (n : ℕ) :
    ValidPieceWord (p :: List.flatten (List.replicate n [q, p]) ++ [e]) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, List.flatten_nil, List.cons_append, List.nil_append]
    exact validPieceWord_cons_cons.mpr ⟨hpe, validPieceWord_singleton e⟩
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    change ValidPieceWord (p :: q :: (p :: List.flatten (List.replicate k [q, p]) ++ [e]))
    exact validPieceWord_cons_cons.mpr ⟨hpq, validPieceWord_cons_cons.mpr ⟨hqp, ih⟩⟩

private lemma validPieceWord_cycle_rep (p q e : Fin 4 × Fin 4 × Fin 4)
    (hpq : PieceAdjacent p q) (hqp : PieceAdjacent q p) (hqe : PieceAdjacent q e) (n : ℕ) :
    ValidPieceWord (List.flatten (List.replicate (n + 1) [p, q]) ++ [e]) := by
  induction n with
  | zero =>
    rw [List.replicate_one, List.flatten_singleton, List.cons_append, List.cons_append,
      List.nil_append]
    exact validPieceWord_cons_cons.mpr ⟨hpq,
      validPieceWord_cons_cons.mpr ⟨hqe, validPieceWord_singleton e⟩⟩
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    change ValidPieceWord (p :: q :: (List.flatten (List.replicate (k + 1) [p, q]) ++ [e]))
    exact validPieceWord_cons_cons.mpr ⟨hpq, validPieceWord_cons_cons.mpr ⟨hqp, ih⟩⟩

private lemma validPieceWord_aBlock (s p q e : Fin 4 × Fin 4 × Fin 4)
    (hsp : PieceAdjacent s p) (hpq : PieceAdjacent p q) (hqp : PieceAdjacent q p)
    (hpe : PieceAdjacent p e) (n : ℕ) :
    ValidPieceWord ([s, p] ++ List.flatten (List.replicate n [q, p]) ++ [e]) := by
  have htail := validPieceWord_cycle_start p q e hpq hqp hpe n
  change ValidPieceWord (s :: (p :: List.flatten (List.replicate n [q, p]) ++ [e]))
  exact validPieceWord_cons_cons.mpr ⟨hsp, htail⟩

private lemma validPieceWord_bBlock (s p q e : Fin 4 × Fin 4 × Fin 4)
    (hsp : PieceAdjacent s p) (hpq : PieceAdjacent p q) (hqp : PieceAdjacent q p)
    (hqe : PieceAdjacent q e) (n : ℕ) :
    ValidPieceWord ([s] ++ List.flatten (List.replicate (n + 1) [p, q]) ++ [e]) := by
  have htail := validPieceWord_cycle_rep p q e hpq hqp hqe n
  rw [List.append_assoc]
  refine validPieceWord_append_of_option (validPieceWord_singleton s) htail rfl ?_ hsp
  rw [List.replicate_succ, List.flatten_cons]
  rfl

private lemma wordA1_head? (n : ℕ) : (wordA1 n).head? = some (1, 2, 0) := rfl
private lemma wordA2_head? (n : ℕ) : (wordA2 n).head? = some (2, 3, 1) := rfl
private lemma wordA4Repaired_head? (n : ℕ) : (wordA4Repaired n).head? = some (0, 1, 3) := rfl
private lemma wordB1_head? (n : ℕ) : (wordB1 n).head? = some (1, 2, 0) := rfl
private lemma wordB2_head? (n : ℕ) : (wordB2 n).head? = some (2, 3, 1) := rfl
private lemma wordB3_head? (n : ℕ) : (wordB3 n).head? = some (3, 0, 2) := rfl

private lemma wordA1_getLast? (n : ℕ) : (wordA1 n).getLast? = some (0, 2, 3) :=
  getLast?_append_of_some rfl
private lemma wordA2_getLast? (n : ℕ) : (wordA2 n).getLast? = some (1, 3, 0) :=
  getLast?_append_of_some rfl
private lemma wordA4Repaired_getLast? (n : ℕ) : (wordA4Repaired n).getLast? = some (3, 1, 2) :=
  getLast?_append_of_some rfl
private lemma wordB1_getLast? (n : ℕ) : (wordB1 n).getLast? = some (2, 0, 1) :=
  getLast?_append_of_some rfl
private lemma wordB2_getLast? (n : ℕ) : (wordB2 n).getLast? = some (3, 1, 2) :=
  getLast?_append_of_some rfl
private lemma wordB3_getLast? (n : ℕ) : (wordB3 n).getLast? = some (0, 2, 3) :=
  getLast?_append_of_some rfl

/-- `wordA1 n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordA1 (n : ℕ) : ValidPieceWord (wordA1 n) := by
  rw [wordA1_def]
  exact validPieceWord_aBlock (1, 2, 0) pieceE1 pieceE3 (0, 2, 3)
    (by simp only [pieceAdjacent_iff, pieceE1_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def, pieceE3_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def, pieceE3_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def]; decide) n

/-- `wordA2 n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordA2 (n : ℕ) : ValidPieceWord (wordA2 n) := by
  rw [wordA2_def]
  exact validPieceWord_aBlock (2, 3, 1) pieceE2 pieceE4 (1, 3, 0)
    (by simp only [pieceAdjacent_iff, pieceE2_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE2_def, pieceE4_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE2_def, pieceE4_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE2_def]; decide) n

/-- `wordA4Repaired n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordA4Repaired (n : ℕ) : ValidPieceWord (wordA4Repaired n) := by
  rw [wordA4Repaired_def]
  exact validPieceWord_aBlock (0, 1, 3) pieceE4 pieceE2 (3, 1, 2)
    (by simp only [pieceAdjacent_iff, pieceE4_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE4_def, pieceE2_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE4_def, pieceE2_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE4_def]; decide) n

/-- `wordB1 n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordB1 (n : ℕ) : ValidPieceWord (wordB1 n) := by
  rw [wordB1_def]
  exact validPieceWord_bBlock (1, 2, 0) pieceE1 pieceE3 (2, 0, 1)
    (by simp only [pieceAdjacent_iff, pieceE1_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def, pieceE3_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def, pieceE3_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE3_def]; decide) n

/-- `wordB2 n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordB2 (n : ℕ) : ValidPieceWord (wordB2 n) := by
  rw [wordB2_def]
  exact validPieceWord_bBlock (2, 3, 1) pieceE2 pieceE4 (3, 1, 2)
    (by simp only [pieceAdjacent_iff, pieceE2_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE2_def, pieceE4_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE2_def, pieceE4_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE4_def]; decide) n

/-- `wordB3 n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordB3 (n : ℕ) : ValidPieceWord (wordB3 n) := by
  rw [wordB3_def]
  exact validPieceWord_bBlock (3, 0, 2) pieceE3 pieceE1 (0, 2, 3)
    (by simp only [pieceAdjacent_iff, pieceE3_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE3_def, pieceE1_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE3_def, pieceE1_def]; decide)
    (by simp only [pieceAdjacent_iff, pieceE1_def]; decide) n

private lemma validPieceWord_join6 {l₁ l₂ l₃ l₄ l₅ l₆ : List (Fin 4 × Fin 4 × Fin 4)}
    {a₁ a₂ a₃ a₄ a₅ b₂ b₃ b₄ b₅ b₆ : Fin 4 × Fin 4 × Fin 4}
    (h₁ : ValidPieceWord l₁) (h₂ : ValidPieceWord l₂) (h₃ : ValidPieceWord l₃)
    (h₄ : ValidPieceWord l₄) (h₅ : ValidPieceWord l₅) (h₆ : ValidPieceWord l₆)
    (hl₁ : l₁.getLast? = some a₁) (hh₂ : l₂.head? = some b₂) (hl₂ : l₂.getLast? = some a₂)
    (hh₃ : l₃.head? = some b₃) (hl₃ : l₃.getLast? = some a₃) (hh₄ : l₄.head? = some b₄)
    (hl₄ : l₄.getLast? = some a₄) (hh₅ : l₅.head? = some b₅) (hl₅ : l₅.getLast? = some a₅)
    (hh₆ : l₆.head? = some b₆) (j₁₂ : PieceAdjacent a₁ b₂) (j₂₃ : PieceAdjacent a₂ b₃)
    (j₃₄ : PieceAdjacent a₃ b₄) (j₄₅ : PieceAdjacent a₄ b₅) (j₅₆ : PieceAdjacent a₅ b₆) :
    ValidPieceWord (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅ ++ l₆) := by
  have h₁₂ := validPieceWord_append_of_option h₁ h₂ hl₁ hh₂ j₁₂
  have h₁₂₃ := validPieceWord_append_of_option h₁₂ h₃ (getLast?_append_of_some hl₂) hh₃ j₂₃
  have h₁₂₃₄ := validPieceWord_append_of_option h₁₂₃ h₄ (getLast?_append_of_some hl₃) hh₄ j₃₄
  have h₁₂₃₄₅ := validPieceWord_append_of_option h₁₂₃₄ h₅ (getLast?_append_of_some hl₄) hh₅ j₄₅
  exact validPieceWord_append_of_option h₁₂₃₄₅ h₆ (getLast?_append_of_some hl₅) hh₆ j₅₆

/-- `wordTRepaired n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordTRepaired (n : ℕ) : ValidPieceWord (wordTRepaired n) := by
  rw [wordTRepaired_def]
  exact validPieceWord_join6 (validPieceWord_wordA4Repaired n) (validPieceWord_wordA1 n)
    (validPieceWord_wordA2 n) (validPieceWord_wordB3 n) (validPieceWord_wordB2 n)
    (validPieceWord_wordB1 n) (wordA4Repaired_getLast? n) (wordA1_head? n) (wordA1_getLast? n)
    (wordA2_head? n) (wordA2_getLast? n) (wordB3_head? n) (wordB3_getLast? n)
    (wordB2_head? n) (wordB2_getLast? n) (wordB1_head? n)
    (by simp only [pieceAdjacent_iff]; decide) (by simp only [pieceAdjacent_iff]; decide)
    (by simp only [pieceAdjacent_iff]; decide) (by simp only [pieceAdjacent_iff]; decide)
    (by simp only [pieceAdjacent_iff]; decide)

/-- `wordTRightStrip n` is a valid composable piece word for all `n`. -/
theorem validPieceWord_wordTRightStrip (n : ℕ) : ValidPieceWord (wordTRightStrip n) := by
  rw [wordTRightStrip_def]
  exact validPieceWord_join6 (validPieceWord_wordB3 n) (validPieceWord_wordB2 n)
    (validPieceWord_wordB1 n) (validPieceWord_wordA4Repaired n) (validPieceWord_wordA1 n)
    (validPieceWord_wordA2 n) (wordB3_getLast? n) (wordB2_head? n) (wordB2_getLast? n)
    (wordB1_head? n) (wordB1_getLast? n) (wordA4Repaired_head? n) (wordA4Repaired_getLast? n)
    (wordA1_head? n) (wordA1_getLast? n) (wordA2_head? n)
    (by simp only [pieceAdjacent_iff]; decide) (by simp only [pieceAdjacent_iff]; decide)
    (by simp only [pieceAdjacent_iff]; decide) (by simp only [pieceAdjacent_iff]; decide)
    (by simp only [pieceAdjacent_iff]; decide)

/-- Successive blocks `wordTRightStrip n ++ wordTRightStrip m` compose cleanly for all `n, m`. -/
theorem validPieceWord_wordTRightStrip_append (n m : ℕ) :
    ValidPieceWord (wordTRightStrip n ++ wordTRightStrip m) := by
  have hlast : (wordTRightStrip n).getLast? = some (1, 3, 0) := by
    rw [wordTRightStrip_def]; exact getLast?_append_of_some (wordA2_getLast? n)
  have hhead : (wordTRightStrip m).head? = some (3, 0, 2) := by
    rw [wordTRightStrip_def]
    exact head?_append_of_some (head?_append_of_some (head?_append_of_some
      (head?_append_of_some (head?_append_of_some (wordB3_head? m)))))
  exact validPieceWord_append_of_option (validPieceWord_wordTRightStrip n)
    (validPieceWord_wordTRightStrip m) hlast hhead (by simp only [pieceAdjacent_iff]; decide)

/-- **Discrepancy (`fourth_polygons.tex:1200-1205`)**: for any `Cm > 0` and `Cx, Cy : ℝ`, no point
`!₂[Cx + n * Cm, Cy]` with sufficiently large `n` can follow `wordTRepaired n`, because
`wordTRepaired n` begins at `T₁₂₄ = (0, 1, 3)` where every point has first coordinate `≤ 1`. -/
theorem not_followsPieceItinerary_posX_wordTRepaired {Cm Cx Cy : ℝ} (hCm : 0 < Cm) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ¬ FollowsPieceItinerary !₂[Cx + (n : ℝ) * Cm, Cy] (wordTRepaired n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - Cx) / Cm)
  refine ⟨N, fun n hn hw ↦ ?_⟩
  have h1_lt : 1 < Cx + (n : ℝ) * Cm := by
    have hgt : (1 - Cx) / Cm < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    linarith [(div_lt_iff₀ hCm).mp hgt]
  rw [wordTRepaired_def, wordA4Repaired_def] at hw
  simp only [List.append_assoc, List.cons_append] at hw
  rcases mem_squarePieceDomain_iff.mp (followsPieceItinerary_cons.mp hw).1 with ⟨hx_sv, hl, _, _⟩
  have hx1_ns := (singleVertexNonsingular_iff.mp hx_sv).1
  have hlw := mem_leftVertexWedge_stdSquare_zero_iff.mp
    ((mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx1_ns.notMem, hl⟩)
  simp only [Matrix.cons_val_zero] at hlw
  linarith

/-- Conjectured asymptotic step (`fourth_polygons.tex:1204-1207`) formulated on the `+x`-strip
conjugate `wordTRightStrip n`. -/
def squareAsymptoticStepConjecture : Prop :=
  ∃ (Cm Cx Cy K : ℝ) (N : ℕ), 0 < Cm ∧ 0 < K ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    let x₀ : Plane := !₂[Cx + (n : ℝ) * Cm, Cy]
    let x₁ : Plane := !₂[Cx + ((n + 1 : ℕ) : ℝ) * Cm, Cy]
    FollowsPieceItinerary x₀ (wordTRightStrip n) ∧
      dist ((outerLengthBilliard (stdSquare.hull ℝ))^[(wordTRightStrip n).length] x₀) x₁ ≤
        K / (n : ℝ)

/-- Definitional expansion of `squareAsymptoticStepConjecture`. -/
theorem squareAsymptoticStepConjecture_def :
    squareAsymptoticStepConjecture =
      (∃ (Cm Cx Cy K : ℝ) (N : ℕ), 0 < Cm ∧ 0 < K ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        let x₀ : Plane := !₂[Cx + (n : ℝ) * Cm, Cy]
        let x₁ : Plane := !₂[Cx + ((n + 1 : ℕ) : ℝ) * Cm, Cy]
        FollowsPieceItinerary x₀ (wordTRightStrip n) ∧
          dist ((outerLengthBilliard (stdSquare.hull ℝ))^[(wordTRightStrip n).length] x₀) x₁ ≤
            K / (n : ℝ)) := by rfl

end PieceWords

/-! ### Section 3: Explicit Realized 3-Step Orbit Witness (`T₁₂₄ → E₄ → E₂`) -/

section Witness

private lemma rot90_iter4 (v : Plane) : rot90 (rot90 (rot90 (rot90 v))) = v := by
  ext i; fin_cases i <;> simp

private lemma upperLeft_large_020 {x : Plane} {c : ℝ} (hc : 0 < c)
    (hx0 : x 0 < -8) (hx1_lo : 1 < x 1)
    (hxc : (x 1 + 1) ^ 2 < 2 * c * (-1 - x 0) + c ^ 2)
    (hstep : 2 * (-1 - x 0 + c) < (-1 - x 0 - 3) * (-1 - x 0)) :
    x ∈ squarePieceDomain 0 2 0 ∧
      -1 + ((-1 - x 0) - 3) * (-1 - x 0) / ((-1 - x 0) + c) <
        (outerLengthBilliard (stdSquare.hull ℝ) x) 0 ∧
      (outerLengthBilliard (stdSquare.hull ℝ) x) 1 < -1 ∧
      -1 - (1 + 3 / (-1 - x 0)) * (x 1 + 1) <
        (outerLengthBilliard (stdSquare.hull ℝ) x) 1 := by
  have hx0' : x 0 < -1 := by linarith
  obtain ⟨hx1_ns, hl, hr, hccw, _, _, _, _, hs_pos, hdiam, hy0, hy1⟩ :=
    upperLeft_outerLengthBilliard hx0' hx1_lo
  set α := -1 - x 0; set β := x 1 - 1
  set L₂ := √(α ^ 2 + (β + 2) ^ 2)
  set s := dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x)
  have hα : 7 < α := by dsimp [α]; linarith
  have hβ_eq : β + 2 = x 1 + 1 := by dsimp [β]; ring
  have hβ_lo : 2 < β + 2 := by dsimp [β]; linarith
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith))
    (sq_nonneg _))
  have hL₂_ge : α ≤ L₂ := (sq_le_sq₀ (by linarith) hL₂_pos.le).mp
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (β + 2)])
  have hL₂_lt : L₂ < α + c := (sq_lt_sq₀ hL₂_pos.le (by linarith)).mp (by
    rw [Real.sq_sqrt (by positivity), hβ_eq]
    dsimp only [α] at hxc ⊢; linarith [show (α + c) ^ 2 = α ^ 2 + 2 * c * α + c ^ 2 by ring])
  have h3 : 2 * √2 < 3 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  have hs_gt : α - 3 < s := by linarith [(abs_sub_le_iff.mp hdiam).1]
  have hs_lt : s < L₂ + 3 := by linarith [(abs_sub_le_iff.mp hdiam).2]
  have hy0_low : -1 + (α - 3) * α / (α + c) < (outerLengthBilliard (stdSquare.hull ℝ) x) 0 := by
    rw [hy0]
    have hfrac : (α - 3) * α / (α + c) < s * α / L₂ := by
      have h1 : (α - 3) * L₂ < s * (α + c) := by
        nlinarith [mul_lt_mul_of_pos_right hs_gt hL₂_pos]
      have h2 : (α - 3) * α * L₂ < s * α * (α + c) := by
        have := mul_lt_mul_of_pos_right h1 (by linarith : 0 < α)
        linarith
      exact (div_lt_div_iff₀ (by linarith) hL₂_pos).mpr h2
    linarith
  have hy0_gt1 : 1 < (outerLengthBilliard (stdSquare.hull ℝ) x) 0 := by
    have h2 : 2 < (α - 3) * α / (α + c) := (lt_div_iff₀ (by linarith)).mpr hstep
    linarith
  have hy1_lt : (outerLengthBilliard (stdSquare.hull ℝ) x) 1 < -1 := by
    rw [hy1]
    have : 0 < s * (β + 2) / L₂ := div_pos (mul_pos hs_pos (by linarith)) hL₂_pos
    linarith
  have hy1_low : -1 - (1 + 3 / α) * (x 1 + 1) < (outerLengthBilliard (stdSquare.hull ℝ) x) 1 := by
    rw [hy1]
    have hfrac : s / L₂ < 1 + 3 / α := by
      have hsL : s / L₂ < 1 + 3 / L₂ := by
        rw [div_lt_iff₀ hL₂_pos]
        have hmul_id : (1 + 3 / L₂) * L₂ = L₂ + 3 := by field_simp [hL₂_pos.ne']
        linarith
      have h3L : 3 / L₂ ≤ 3 / α := div_le_div_of_nonneg_left (by norm_num) (by linarith) hL₂_ge
      linarith
    have hmul := mul_lt_mul_of_pos_right hfrac (by linarith : 0 < β + 2)
    rw [div_mul_eq_mul_div, hβ_eq] at hmul
    rw [hβ_eq]
    linarith
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 0 (outerLengthBilliard (stdSquare.hull ℝ) x)).mpr
      ⟨hy0_gt1, by linarith⟩)
  exact ⟨mem_squarePieceDomain_iff.mpr
    ⟨singleVertexNonsingular_iff.mpr ⟨hx1_ns, hyw.1, hccw⟩, hl, hr, hyw.2⟩,
    hy0_low, hy1_lt, hy1_low⟩

/-- Explicit realized 3-step orbit witness starting at `(!₂[(1 / 2 : ℝ), 20])` following
`T₁₂₄ → E₄ → E₂` (`[(0, 1, 3), (1, 3, 1), (3, 1, 3)]`). -/
theorem followsPieceItinerary_witness_T124_E4_E2 :
    FollowsPieceItinerary !₂[(1 / 2 : ℝ), 20] [(0, 1, 3), pieceE4, pieceE2] := by
  set x₀ : Plane := !₂[(1 / 2 : ℝ), 20]
  have hx0_lo : -1 < x₀ 0 := by dsimp only [x₀]; simp only [Matrix.cons_val_zero]; norm_num
  have hx0_hi : x₀ 0 < 1 := by dsimp only [x₀]; simp only [Matrix.cons_val_zero]; norm_num
  have hx1 : 1 < x₀ 1 := by dsimp only [x₀]; simp only [Matrix.cons_val_one]; norm_num
  obtain ⟨hx₀_ns, hl₀, hr₀, hccw₀, _, _, _, _, hs₀_pos, hdiam₀, hy₀0, hy₀1⟩ :=
    topStrip_outerLengthBilliard hx0_lo hx0_hi hx1
  set y₀ := outerLengthBilliard (stdSquare.hull ℝ) x₀
  set a := x₀ 0 + 1; set h := x₀ 1 - 1; set L₂ := √(a ^ 2 + h ^ 2)
  set s₀ := dist (stdSquare 1) y₀
  have ha : a = 3 / 2 := by dsimp only [a, x₀]; simp only [Matrix.cons_val_zero]; norm_num
  have hh : h = 19 := by dsimp only [h, x₀]; simp only [Matrix.cons_val_one]; norm_num
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (by rw [ha, hh]; positivity)
  have hL₂_ge : 19 ≤ L₂ := (sq_le_sq₀ (by norm_num) hL₂_pos.le).mp
    (by rw [Real.sq_sqrt (by positivity), ha, hh]; norm_num)
  have hL₂_lt : L₂ < 191 / 10 := (sq_lt_sq₀ hL₂_pos.le (by norm_num)).mp
    (by rw [Real.sq_sqrt (by positivity), ha, hh]; norm_num)
  have h3 : 2 * √2 < 3 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  have hs₀_gt : 16 < s₀ := by linarith [(abs_sub_le_iff.mp hdiam₀).1]
  have hs₀_lt : s₀ < 221 / 10 := by linarith [(abs_sub_le_iff.mp hdiam₀).2]
  have hy₀0_lt : y₀ 0 < -1 := by
    rw [hy₀0]; have : 0 < s₀ * a / L₂ := div_pos (mul_pos hs₀_pos (by linarith)) hL₂_pos; linarith
  have hy₀0_gt : -11 / 4 < y₀ 0 := by
    rw [hy₀0]
    have hfrac : s₀ * a / L₂ < 7 / 4 := by
      rw [div_lt_iff₀ hL₂_pos, ha]
      calc s₀ * (3 / 2) < (221 / 10) * (3 / 2) := by linarith
        _ ≤ (7 / 4) * 19 := by norm_num
        _ ≤ (7 / 4) * L₂ := by linarith
    linarith
  have hy₀1_lt : y₀ 1 < -149 / 10 := by
    rw [hy₀1]
    have hfrac : 159 / 10 < s₀ * h / L₂ := by
      rw [lt_div_iff₀ hL₂_pos, hh]
      calc (159 / 10 : ℝ) * L₂ < (159 / 10) * (191 / 10) := by linarith
        _ < 16 * 19 := by norm_num
        _ < s₀ * 19 := by linarith
    linarith
  have hy₀_w := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 3 y₀).mpr ⟨by linarith, by linarith⟩)
  have hx₀_mem : x₀ ∈ squarePieceDomain 0 1 3 :=
    mem_squarePieceDomain_iff.mpr
      ⟨singleVertexNonsingular_iff.mpr ⟨hx₀_ns, hy₀_w.1, hccw₀⟩, hl₀, hr₀, hy₀_w.2⟩
  set w := rot90.symm y₀
  have hw0 : w 0 < -149 / 10 := by dsimp only [w]; rw [rot90_symm_apply_zero]; exact hy₀1_lt
  have hw1_lo : 1 < w 1 := by dsimp only [w]; rw [rot90_symm_apply_one]; linarith
  have hw1_hi : w 1 < 11 / 4 := by dsimp only [w]; rw [rot90_symm_apply_one]; linarith
  have hwc1 : (w 1 + 1) ^ 2 < 2 * 1 * (-1 - w 0) + 1 ^ 2 := by
    have hsq : (w 1 + 1) ^ 2 < (15 / 4) ^ 2 :=
      (sq_lt_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  have hwc2 : 2 * (-1 - w 0 + 1) < (-1 - w 0 - 3) * (-1 - w 0) := by
    have hmul : 10 * (-1 - w 0) < (-1 - w 0 - 3) * (-1 - w 0) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  obtain ⟨hw_mem, hTw0, hTw1_lt, hTw1_gt⟩ :=
    upperLeft_large_020 (c := 1) one_pos (by linarith) hw1_lo hwc1 hwc2
  have hy₀_mem : y₀ ∈ squarePieceDomain 1 3 1 := by
    have h1 := rot90_mem_squarePieceDomain_iff.mpr hw_mem
    rwa [show w = rot90.symm y₀ from rfl, rot90.apply_symm_apply,
      show (0 : Fin 4) + 1 = 1 by decide, show (2 : Fin 4) + 1 = 3 by decide] at h1
  have hw_ns : IsOneStepNonsingular (stdSquare.hull ℝ) w :=
    (singleVertexNonsingular_iff.mp (mem_squarePieceDomain_iff.mp hw_mem).1).1
  set y₁ := outerLengthBilliard (stdSquare.hull ℝ) y₀
  have hy₀_rot : y₀ = rot90 w := (rot90.apply_symm_apply y₀).symm
  have hy₁_eq : y₁ = rot90 (outerLengthBilliard (stdSquare.hull ℝ) w) := by
    dsimp only [y₁]; rw [hy₀_rot, outerLengthBilliard_rot90 hw_ns]
  have hTw0_gt : 9 < (outerLengthBilliard (stdSquare.hull ℝ) w) 0 := by
    set α := -1 - w 0
    have hα : 139 / 10 < α := by dsimp [α]; linarith
    have hmul : (109 / 10 : ℝ) * α < (α - 3) * α :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h10 : 10 < (α - 3) * α / (α + 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hTw1_gt6 : -6 < (outerLengthBilliard (stdSquare.hull ℝ) w) 1 := by
    set α := -1 - w 0
    have hα : 139 / 10 < α := by dsimp [α]; linarith
    have h3α : 3 / α < 1 / 4 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hmul : (1 + 3 / α) * (w 1 + 1) < (5 / 4) * (15 / 4) :=
      mul_lt_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  set u := rot90 y₁
  have hu0_eq : u 0 = -(outerLengthBilliard (stdSquare.hull ℝ) w) 0 := by
    dsimp only [u]; rw [hy₁_eq, rot90_apply_zero, rot90_apply_one]
  have hu1_eq : u 1 = -(outerLengthBilliard (stdSquare.hull ℝ) w) 1 := by
    dsimp only [u]; rw [hy₁_eq, rot90_apply_one, rot90_apply_zero]
  have hu0 : u 0 < -9 := by rw [hu0_eq]; linarith
  have hu1_lo : 1 < u 1 := by rw [hu1_eq]; linarith
  have hu1_hi : u 1 < 6 := by rw [hu1_eq]; linarith
  have huc1 : (u 1 + 1) ^ 2 < 2 * 3 * (-1 - u 0) + 3 ^ 2 := by
    have hsq : (u 1 + 1) ^ 2 < (7 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  have huc2 : 2 * (-1 - u 0 + 3) < (-1 - u 0 - 3) * (-1 - u 0) := by
    have hmul : 5 * (-1 - u 0) < (-1 - u 0 - 3) * (-1 - u 0) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  obtain ⟨hu_mem, -, -, -⟩ :=
    upperLeft_large_020 (c := 3) (by norm_num) (by linarith) hu1_lo huc1 huc2
  have hy₁_mem : y₁ ∈ squarePieceDomain 3 1 3 := by
    have h1 := rot90_mem_squarePieceDomain_iff.mpr hu_mem
    have h2 := rot90_mem_squarePieceDomain_iff.mpr h1
    have h3' := rot90_mem_squarePieceDomain_iff.mpr h2
    have hrot : rot90 (rot90 (rot90 u)) = y₁ := by dsimp only [u]; exact rot90_iter4 y₁
    rw [hrot, show (0 : Fin 4) + 1 + 1 + 1 = 3 by decide,
      show (2 : Fin 4) + 1 + 1 + 1 = 1 by decide] at h3'
    exact h3'
  refine followsPieceItinerary_cons.mpr ⟨hx₀_mem, followsPieceItinerary_cons.mpr
    ⟨hy₀_mem, followsPieceItinerary_cons.mpr ⟨hy₁_mem, followsPieceItinerary_nil _⟩⟩⟩

end Witness

end Papers.arxiv_2510_11869
