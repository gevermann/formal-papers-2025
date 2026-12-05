module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Polygon.Basic

/-!
# Convexity Analysis and Convex Sub-Polygon Splitting for Planar Polygons

Formalization of Section 2.2 (`subsec:anal-de-conv`) of R. Díaz Fuentes, J. Estrada Sarlabous, and
V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar polygons*
(`arXiv:2503.20938v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_20938.turnIndicator`, `Papers.arxiv_2503_20938.turnSign`: discrete signed
  turn indicator and sign, equal to `EuclideanGeometry.planarCross (P₂ - P₁) (P₃ - P₁)`,
  vanishing iff collinear, and invariant under `SE(2)` rigid motions.
* `Papers.arxiv_2503_20938.NoConsecCollinear`, `Papers.arxiv_2503_20938.HasConstantTurnSign`:
  non-collinearity of consecutive triples and constant nonzero discrete turn sign.
* `Papers.arxiv_2503_20938.maximalSameTurnPrefix`,
  `Papers.arxiv_2503_20938.splitConvexSubpolygons`: greedy convex sub-polygon splitting with
  length `≥ 3`, `HasConstantTurnSign`, edge coverage (`splitConvexSubpolygons_edges_subset`,
  `splitConvexSubpolygons_mem_edges_iff`), shared inflection edge with sign flip
  (`splitConvexSubpolygons_inflection_edge_shared`), and `SE(2)` equivariance.
* `Papers.arxiv_2503_20938.consecEdges`, `Papers.arxiv_2503_20938.listToPolygon`: consecutive
  edges and bridge to `Polygon` convex hulls.
* `Papers.arxiv_2503_20938.inflectionMidpoint`, `Papers.arxiv_2503_20938.alignedRightDir`,
  `Papers.arxiv_2503_20938.acuteBisectorDir`: Approach 1 midpoint and acute unit bisector.
* `Papers.arxiv_2503_20938.sCurveSixPts`: 6-point S-curve splitting into two length-4 parts.

## Source correspondence

* `main.tex`, Section 2.2 (`subsec:anal-de-conv`, lines 284–357):
  First approach (`inflectionMidpoint`, `alignedRightDir`, `acuteBisectorDir`,
  `acuteBisectorDir_norm_eq_one`, `inner_left_acuteBisectorDir_pos`,
  `inner_alignedRightDir_acuteBisectorDir_pos`, `inner_acuteBisectorDir_eq`,
  `angle_acuteBisectorDir_eq`), turn-sign criterion (`turnIndicator`, `turnSign`,
  `turnSign_eq_abs_div`, `NoConsecCollinear`, `HasConstantTurnSign`), and greedy splitting
  (`alg:subpol_convex`: `maximalSameTurnPrefix`, `splitConvexSubpolygons` and its properties).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_20938

open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Turn Indicator, Turn Sign, and Non-Collinearity -/

section TurnIndicator

/-- Discrete turn indicator `⟪P₁ - P₂, rot90 (P₃ - P₂)⟫_ℝ` at `P₂` of `(P₁, P₂, P₃)`. -/
noncomputable def turnIndicator (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪P₁ - P₂, EuclideanGeometry.rot90 (P₃ - P₂)⟫_ℝ

/-- Definitional unfolding of `turnIndicator`. -/
theorem turnIndicator_def (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P₁ P₂ P₃ = ⟪P₁ - P₂, EuclideanGeometry.rot90 (P₃ - P₂)⟫_ℝ := rfl

/-- The turn indicator equals the planar cross product `planarCross (P₂ - P₁) (P₃ - P₁)`. -/
theorem turnIndicator_eq_planarCross (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P₁ P₂ P₃ = EuclideanGeometry.planarCross (P₂ - P₁) (P₃ - P₁) := by
  have h1 : P₂ - P₁ = (-1 : ℝ) • (P₁ - P₂) := by module
  have h2 : P₃ - P₁ = (P₃ - P₂) - (P₁ - P₂) := by module
  rw [h1, h2, EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_sub_right,
    EuclideanGeometry.planarCross_self, sub_zero, neg_one_mul,
    EuclideanGeometry.planarCross_antisymm, neg_neg, EuclideanGeometry.planarCross_eq_inner_rot90,
    real_inner_comm, turnIndicator_def]

@[simp, grind =] theorem turnIndicator_self_left (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P P Q = 0 := by simp [turnIndicator_def]
@[simp, grind =] theorem turnIndicator_self_right (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P Q Q = 0 := by simp [turnIndicator_def, EuclideanGeometry.rot90_zero]
@[simp, grind =] theorem turnIndicator_self_outer (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P Q P = 0 := by simp [turnIndicator_eq_planarCross]

/-- Reversing the outer vertices negates `turnIndicator`. -/
theorem turnIndicator_antisymm (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P₃ P₂ P₁ = -turnIndicator P₁ P₂ P₃ := by
  have hL : ⟪P₃ - P₂, EuclideanGeometry.rot90 (P₁ - P₂)⟫_ℝ =
      EuclideanGeometry.planarCross (P₁ - P₂) (P₃ - P₂) := by
    rw [real_inner_comm, EuclideanGeometry.planarCross_eq_inner_rot90]
  have hR : ⟪P₁ - P₂, EuclideanGeometry.rot90 (P₃ - P₂)⟫_ℝ =
      EuclideanGeometry.planarCross (P₃ - P₂) (P₁ - P₂) := by
    rw [real_inner_comm, EuclideanGeometry.planarCross_eq_inner_rot90]
  rw [turnIndicator_def, turnIndicator_def, hL, hR, EuclideanGeometry.planarCross_antisymm]

/-- Three points are collinear iff their discrete turn indicator vanishes. -/
theorem turnIndicator_eq_zero_iff_collinear (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P₁ P₂ P₃ = 0 ↔
      Collinear ℝ ({P₁, P₂, P₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [turnIndicator_eq_planarCross, ← not_iff_not]
  exact EuclideanGeometry.planarCross_ne_zero_iff_not_collinear P₁ P₂ P₃

/-- Three points are non-collinear iff their discrete turn indicator is nonzero. -/
theorem turnIndicator_ne_zero_iff_not_collinear (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator P₁ P₂ P₃ ≠ 0 ↔
      ¬ Collinear ℝ ({P₁, P₂, P₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (turnIndicator_eq_zero_iff_collinear P₁ P₂ P₃).not

/-- Direct planar rigid motions preserve `turnIndicator`. -/
theorem turnIndicator_rigidMotion (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnIndicator (c + EuclideanGeometry.planarRot φ P₁) (c + EuclideanGeometry.planarRot φ P₂)
        (c + EuclideanGeometry.planarRot φ P₃) = turnIndicator P₁ P₂ P₃ := by
  rw [turnIndicator_eq_planarCross, turnIndicator_eq_planarCross,
    show (c + EuclideanGeometry.planarRot φ P₂) - (c + EuclideanGeometry.planarRot φ P₁) =
      EuclideanGeometry.planarRot φ (P₂ - P₁) by rw [map_sub]; abel,
    show (c + EuclideanGeometry.planarRot φ P₃) - (c + EuclideanGeometry.planarRot φ P₁) =
      EuclideanGeometry.planarRot φ (P₃ - P₁) by rw [map_sub]; abel,
    EuclideanGeometry.planarCross_planarRot]

/-- Discrete turn sign `1`, `-1`, or `0` of an ordered triple `(P₁, P₂, P₃)`. -/
noncomputable def turnSign (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Classical.propDecidable (0 < turnIndicator P₁ P₂ P₃)
  let _ := Classical.propDecidable (turnIndicator P₁ P₂ P₃ < 0)
  if 0 < turnIndicator P₁ P₂ P₃ then 1 else if turnIndicator P₁ P₂ P₃ < 0 then -1 else 0

/-- Definitional unfolding of `turnSign`. -/
theorem turnSign_def (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign P₁ P₂ P₃ =
      let _ := Classical.propDecidable (0 < turnIndicator P₁ P₂ P₃)
      let _ := Classical.propDecidable (turnIndicator P₁ P₂ P₃ < 0)
      if 0 < turnIndicator P₁ P₂ P₃ then 1
      else if turnIndicator P₁ P₂ P₃ < 0 then -1 else 0 := rfl

@[simp, grind =] theorem turnSign_self_left (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnSign P P Q = 0 := by classical simp [turnSign_def]
@[simp, grind =] theorem turnSign_self_right (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnSign P Q Q = 0 := by classical simp [turnSign_def]
@[simp, grind =] theorem turnSign_self_outer (P Q : EuclideanSpace ℝ (Fin 2)) :
    turnSign P Q P = 0 := by classical simp [turnSign_def]

/-- Positive turn indicator yields `turnSign = 1`. -/
theorem turnSign_of_pos {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} (h : 0 < turnIndicator P₁ P₂ P₃) :
    turnSign P₁ P₂ P₃ = 1 := by classical rw [turnSign_def]; split_ifs; rfl
/-- Negative turn indicator yields `turnSign = -1`. -/
theorem turnSign_of_neg {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} (h : turnIndicator P₁ P₂ P₃ < 0) :
    turnSign P₁ P₂ P₃ = -1 := by classical rw [turnSign_def]; split_ifs <;> linarith
/-- Vanishing turn indicator yields `turnSign = 0`. -/
theorem turnSign_of_zero {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)} (h : turnIndicator P₁ P₂ P₃ = 0) :
    turnSign P₁ P₂ P₃ = 0 := by classical rw [turnSign_def]; split_ifs <;> linarith
/-- Characterization of `turnSign = 1`. -/
@[simp, grind =] theorem turnSign_eq_one_iff (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign P₁ P₂ P₃ = 1 ↔ 0 < turnIndicator P₁ P₂ P₃ := by
  classical rw [turnSign_def]
  split_ifs <;> constructor <;> intro <;> first | assumption | rfl | linarith
/-- Characterization of `turnSign = -1`. -/
@[simp, grind =] theorem turnSign_eq_neg_one_iff (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign P₁ P₂ P₃ = -1 ↔ turnIndicator P₁ P₂ P₃ < 0 := by
  classical rw [turnSign_def]
  split_ifs <;> constructor <;> intro <;> first | assumption | rfl | linarith
/-- Characterization of `turnSign = 0`. -/
@[simp, grind =] theorem turnSign_eq_zero_iff (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign P₁ P₂ P₃ = 0 ↔ turnIndicator P₁ P₂ P₃ = 0 := by
  classical rw [turnSign_def]; split_ifs with h1 h2
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · exact ⟨fun _ ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2), fun _ ↦ rfl⟩

/-- On any non-collinear triple, `turnSign` takes values in `{-1, 1}`. -/
theorem turnSign_mem_of_ne_zero {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)}
    (h : turnIndicator P₁ P₂ P₃ ≠ 0) : turnSign P₁ P₂ P₃ ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · exact Or.inl (turnSign_of_neg hn)
  · exact Or.inr (turnSign_of_pos hp)
/-- Equivalence of `turnSign` with `|x| / x` when the turn indicator is nonzero. -/
theorem turnSign_eq_abs_div {P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)}
    (h : turnIndicator P₁ P₂ P₃ ≠ 0) :
    turnSign P₁ P₂ P₃ = |turnIndicator P₁ P₂ P₃| / turnIndicator P₁ P₂ P₃ := by
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [turnSign_of_neg hn, abs_of_neg hn, neg_div, div_self hn.ne]
  · rw [turnSign_of_pos hp, abs_of_pos hp, div_self hp.ne']
/-- Reversing the outer vertices negates `turnSign`. -/
theorem turnSign_antisymm (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign P₃ P₂ P₁ = -turnSign P₁ P₂ P₃ := by
  rcases lt_trichotomy (turnIndicator P₁ P₂ P₃) 0 with hn | hz | hp
  · rw [turnSign_of_neg hn, turnSign_of_pos (by rw [turnIndicator_antisymm]; linarith)]; ring
  · rw [turnSign_of_zero hz, turnSign_of_zero (by rw [turnIndicator_antisymm, hz, neg_zero]),
      neg_zero]
  · rw [turnSign_of_pos hp, turnSign_of_neg (by rw [turnIndicator_antisymm]; linarith)]
/-- Direct planar rigid motions preserve `turnSign`. -/
@[simp] theorem turnSign_rigidMotion (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    turnSign (c + EuclideanGeometry.planarRot φ P₁) (c + EuclideanGeometry.planarRot φ P₂)
        (c + EuclideanGeometry.planarRot φ P₃) = turnSign P₁ P₂ P₃ := by
  classical simp only [turnSign_def, turnIndicator_rigidMotion]

/-- A planar polyline has no three consecutive collinear vertices. -/
def NoConsecCollinear (pts : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ k (hk : k + 2 < pts.length),
    ¬ Collinear ℝ ({pts[k], pts[k + 1], pts[k + 2]} : Set (EuclideanSpace ℝ (Fin 2)))
/-- Definitional unfolding of `NoConsecCollinear`. -/
theorem noConsecCollinear_def (pts : List (EuclideanSpace ℝ (Fin 2))) :
    NoConsecCollinear pts ↔ ∀ k (hk : k + 2 < pts.length),
      ¬ Collinear ℝ ({pts[k], pts[k + 1], pts[k + 2]} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl
/-- Characterization of `NoConsecCollinear` via nonzero `turnIndicator`. -/
@[grind =] theorem noConsecCollinear_iff (pts : List (EuclideanSpace ℝ (Fin 2))) :
    NoConsecCollinear pts ↔
      ∀ k (hk : k + 2 < pts.length), turnIndicator pts[k] pts[k + 1] pts[k + 2] ≠ 0 :=
  ⟨fun h k hk ↦ (turnIndicator_ne_zero_iff_not_collinear _ _ _).mpr (h k hk),
   fun h k hk ↦ (turnIndicator_ne_zero_iff_not_collinear _ _ _).mp (h k hk)⟩
theorem noConsecCollinear_of_length_lt_three {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : pts.length < 3) : NoConsecCollinear pts := fun _ hk ↦ by omega
@[simp] theorem noConsecCollinear_nil : NoConsecCollinear [] :=
  noConsecCollinear_of_length_lt_three (by simp)
@[simp] theorem noConsecCollinear_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    NoConsecCollinear [p] := noConsecCollinear_of_length_lt_three (by simp)
@[simp] theorem noConsecCollinear_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    NoConsecCollinear [p, q] := noConsecCollinear_of_length_lt_three (by simp)
/-- Dropping a prefix preserves `NoConsecCollinear`. -/
theorem NoConsecCollinear.drop {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : NoConsecCollinear pts) (m : ℕ) : NoConsecCollinear (pts.drop m) := by
  intro k hk; simp only [List.length_drop] at hk
  simpa [List.getElem_drop, Nat.add_assoc] using h (m + k) (by omega)
/-- Mapping a polyline by a direct rigid motion preserves `NoConsecCollinear`. -/
theorem NoConsecCollinear.rigidMotion {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : NoConsecCollinear pts) (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    NoConsecCollinear (pts.map (fun p ↦ c + EuclideanGeometry.planarRot φ p)) := by
  rw [noConsecCollinear_iff] at h ⊢; intro k hk; simp only [List.length_map] at hk
  simpa [List.getElem_map, turnIndicator_rigidMotion] using h k hk

/-- All consecutive triples of `pts` share a common nonzero turn sign in `{-1, 1}`. -/
def HasConstantTurnSign (pts : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ s ∈ ({(-1 : ℝ), 1} : Set ℝ),
    ∀ k (hk : k + 2 < pts.length), turnSign pts[k] pts[k + 1] pts[k + 2] = s
/-- Definitional unfolding of `HasConstantTurnSign`. -/
theorem hasConstantTurnSign_def (pts : List (EuclideanSpace ℝ (Fin 2))) :
    HasConstantTurnSign pts ↔ ∃ s ∈ ({(-1 : ℝ), 1} : Set ℝ),
      ∀ k (hk : k + 2 < pts.length), turnSign pts[k] pts[k + 1] pts[k + 2] = s := Iff.rfl
/-- Characterization of `HasConstantTurnSign`. -/
@[grind =] theorem hasConstantTurnSign_iff (pts : List (EuclideanSpace ℝ (Fin 2))) :
    HasConstantTurnSign pts ↔ ∃ s ∈ ({(-1 : ℝ), 1} : Set ℝ),
      ∀ k (hk : k + 2 < pts.length), turnSign pts[k] pts[k + 1] pts[k + 2] = s := Iff.rfl
theorem hasConstantTurnSign_of_length_lt_three {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : pts.length < 3) : HasConstantTurnSign pts := ⟨1, by simp, fun _ hk ↦ by omega⟩
@[simp] theorem hasConstantTurnSign_nil : HasConstantTurnSign [] :=
  hasConstantTurnSign_of_length_lt_three (by simp)
@[simp] theorem hasConstantTurnSign_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    HasConstantTurnSign [p] := hasConstantTurnSign_of_length_lt_three (by simp)
@[simp] theorem hasConstantTurnSign_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    HasConstantTurnSign [p, q] := hasConstantTurnSign_of_length_lt_three (by simp)
/-- Constant nonzero turn sign implies no three consecutive points are collinear. -/
theorem HasConstantTurnSign.noConsecCollinear {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : HasConstantTurnSign pts) : NoConsecCollinear pts := by
  rw [noConsecCollinear_iff]; obtain ⟨s, hs, hc⟩ := h
  intro k hk hz; have hts := hc k hk; rw [turnSign_of_zero hz] at hts
  rcases hs with rfl | rfl <;> norm_num at hts

end TurnIndicator

/-! ### Section 2: Greedy Convex Sub-Polygon Splitting -/

section ConvexSplitting

/-- Inner loop for `maximalSameTurnPrefix`: advances `k` while `k + 1 < pts.length` and
`(pts[k - 1], pts[k], pts[k + 1])` has turn sign `s`. -/
noncomputable def maximalSameTurnPrefixAux
    (pts : List (EuclideanSpace ℝ (Fin 2))) (s : ℝ) (k : ℕ) : ℕ :=
  if hk : k + 1 < pts.length then
    let _ := Classical.propDecidable (turnSign pts[k - 1] pts[k] pts[k + 1] = s)
    if turnSign pts[k - 1] pts[k] pts[k + 1] = s then
      maximalSameTurnPrefixAux pts s (k + 1)
    else k
  else k
termination_by pts.length - k

/-- Definitional unfolding of `maximalSameTurnPrefixAux`. -/
theorem maximalSameTurnPrefixAux_def (pts : List (EuclideanSpace ℝ (Fin 2))) (s : ℝ) (k : ℕ) :
    maximalSameTurnPrefixAux pts s k =
      if hk : k + 1 < pts.length then
        let _ := Classical.propDecidable (turnSign pts[k - 1] pts[k] pts[k + 1] = s)
        if turnSign pts[k - 1] pts[k] pts[k + 1] = s then
          maximalSameTurnPrefixAux pts s (k + 1)
        else k
      else k := by conv_lhs => rw [maximalSameTurnPrefixAux]

private lemma maximalSameTurnPrefixAux_of_not_lt {pts : List (EuclideanSpace ℝ (Fin 2))}
    {s : ℝ} {k : ℕ} (h : ¬ k + 1 < pts.length) : maximalSameTurnPrefixAux pts s k = k := by
  classical rw [maximalSameTurnPrefixAux_def]; split_ifs; rfl
private lemma maximalSameTurnPrefixAux_step_eq {pts : List (EuclideanSpace ℝ (Fin 2))}
    {s : ℝ} {k : ℕ} (hk : k + 1 < pts.length)
    (heq : turnSign pts[k - 1] pts[k] pts[k + 1] = s) :
    maximalSameTurnPrefixAux pts s k = maximalSameTurnPrefixAux pts s (k + 1) := by
  classical rw [maximalSameTurnPrefixAux_def]; split_ifs; rfl
private lemma maximalSameTurnPrefixAux_step_ne {pts : List (EuclideanSpace ℝ (Fin 2))}
    {s : ℝ} {k : ℕ} (hk : k + 1 < pts.length)
    (hne : turnSign pts[k - 1] pts[k] pts[k + 1] ≠ s) :
    maximalSameTurnPrefixAux pts s k = k := by
  classical rw [maximalSameTurnPrefixAux_def]; split_ifs; rfl

@[simp, grind =] theorem maximalSameTurnPrefixAux_nil (s : ℝ) (k : ℕ) :
    maximalSameTurnPrefixAux [] s k = k := maximalSameTurnPrefixAux_of_not_lt (by simp)
@[simp, grind =] theorem maximalSameTurnPrefixAux_singleton (p : EuclideanSpace ℝ (Fin 2))
    (s : ℝ) (k : ℕ) : maximalSameTurnPrefixAux [p] s k = k :=
  maximalSameTurnPrefixAux_of_not_lt (by simp)

private lemma maximalSameTurnPrefixAux_ge (pts : List (EuclideanSpace ℝ (Fin 2))) (s : ℝ)
    (k : ℕ) : k ≤ maximalSameTurnPrefixAux pts s k := by
  induction k using maximalSameTurnPrefixAux.induct pts s with
  | case1 k hk hc ih =>
    rw [maximalSameTurnPrefixAux_step_eq hk hc]; exact Nat.le_trans (Nat.le_succ k) ih
  | case2 k hk hc => rw [maximalSameTurnPrefixAux_step_ne hk hc]
  | case3 k hk => rw [maximalSameTurnPrefixAux_of_not_lt hk]

private lemma maximalSameTurnPrefixAux_lt_length (pts : List (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) {k : ℕ} (hk : k < pts.length) : maximalSameTurnPrefixAux pts s k < pts.length := by
  induction k using maximalSameTurnPrefixAux.induct pts s with
  | case1 k hk1 hc ih => rw [maximalSameTurnPrefixAux_step_eq hk1 hc]; exact ih hk1
  | case2 k hk1 hc => rw [maximalSameTurnPrefixAux_step_ne hk1 hc]; exact hk
  | case3 k hk1 => rw [maximalSameTurnPrefixAux_of_not_lt hk1]; exact hk

private lemma maximalSameTurnPrefixAux_turnSign (pts : List (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) (k : ℕ) (hk2 : 2 ≤ k) (hinit : ∀ j, j + 2 ≤ k → (hj : j + 2 < pts.length) →
      turnSign pts[j] pts[j + 1] pts[j + 2] = s) :
    ∀ j, j + 2 ≤ maximalSameTurnPrefixAux pts s k → (hj : j + 2 < pts.length) →
      turnSign pts[j] pts[j + 1] pts[j + 2] = s := by
  induction k using maximalSameTurnPrefixAux.induct pts s with
  | case1 k hk1 hc ih =>
    rw [maximalSameTurnPrefixAux_step_eq hk1 hc]; refine ih (by omega) fun j hj1 hj2 ↦ ?_
    by_cases hj_lt : j + 2 ≤ k
    · exact hinit j hj_lt hj2
    · have hj_eq : j = k - 1 := by omega
      simpa [hj_eq, show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] using hc
  | case2 k hk1 hc => rw [maximalSameTurnPrefixAux_step_ne hk1 hc]; exact hinit
  | case3 k hk1 => rw [maximalSameTurnPrefixAux_of_not_lt hk1]; exact hinit

private lemma maximalSameTurnPrefixAux_maximal (pts : List (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) (k : ℕ) (hm : maximalSameTurnPrefixAux pts s k + 1 < pts.length) :
    turnSign pts[maximalSameTurnPrefixAux pts s k - 1]
      pts[maximalSameTurnPrefixAux pts s k] pts[maximalSameTurnPrefixAux pts s k + 1] ≠ s := by
  induction k using maximalSameTurnPrefixAux.induct pts s with
  | case1 k hk1 hc ih =>
    have hs := maximalSameTurnPrefixAux_step_eq hk1 hc; simp only [hs] at hm ⊢; exact ih hm
  | case2 k hk1 hc =>
    have hs := maximalSameTurnPrefixAux_step_ne hk1 hc; simp only [hs]; exact hc
  | case3 k hk1 => rw [maximalSameTurnPrefixAux_of_not_lt hk1] at hm; exact absurd hm hk1

/-- Largest end index `i ≥ 2` (0-based) such that all consecutive triples up to `i` have the same
`turnSign` as `(pts[0], pts[1], pts[2])`. Returns `0` when `pts.length < 3`. -/
noncomputable def maximalSameTurnPrefix (pts : List (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  if h : 3 ≤ pts.length then maximalSameTurnPrefixAux pts (turnSign pts[0] pts[1] pts[2]) 2
  else 0

/-- Definitional unfolding of `maximalSameTurnPrefix`. -/
theorem maximalSameTurnPrefix_def (pts : List (EuclideanSpace ℝ (Fin 2))) :
    maximalSameTurnPrefix pts = if h : 3 ≤ pts.length then
      maximalSameTurnPrefixAux pts (turnSign pts[0] pts[1] pts[2]) 2 else 0 := rfl

theorem maximalSameTurnPrefix_of_length_lt_three {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : pts.length < 3) : maximalSameTurnPrefix pts = 0 := by
  rw [maximalSameTurnPrefix_def]; split_ifs with h1 <;> [omega; rfl]
@[simp, grind =] theorem maximalSameTurnPrefix_nil : maximalSameTurnPrefix [] = 0 :=
  maximalSameTurnPrefix_of_length_lt_three (by simp)
@[simp, grind =] theorem maximalSameTurnPrefix_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    maximalSameTurnPrefix [p] = 0 := maximalSameTurnPrefix_of_length_lt_three (by simp)
@[simp, grind =] theorem maximalSameTurnPrefix_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    maximalSameTurnPrefix [p, q] = 0 := maximalSameTurnPrefix_of_length_lt_three (by simp)

/-- When `3 ≤ pts.length`, `maximalSameTurnPrefix pts ≥ 2`. -/
theorem two_le_maximalSameTurnPrefix {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) : 2 ≤ maximalSameTurnPrefix pts := by
  rw [maximalSameTurnPrefix_def]; split_ifs; exact maximalSameTurnPrefixAux_ge pts _ 2

/-- When `3 ≤ pts.length`, `maximalSameTurnPrefix pts < pts.length`. -/
theorem maximalSameTurnPrefix_lt_length {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) : maximalSameTurnPrefix pts < pts.length := by
  rw [maximalSameTurnPrefix_def]; split_ifs
  exact maximalSameTurnPrefixAux_lt_length pts _ (k := 2) (by omega)

/-- Every consecutive triple up to `maximalSameTurnPrefix pts` shares the initial `turnSign`. -/
theorem maximalSameTurnPrefix_turnSign {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) {j : ℕ} (hj : j + 2 ≤ maximalSameTurnPrefix pts)
    (hjb : j + 2 < pts.length) :
    turnSign pts[j] pts[j + 1] pts[j + 2] = turnSign pts[0] pts[1] pts[2] := by
  rw [maximalSameTurnPrefix_def] at hj; split_ifs at hj
  refine maximalSameTurnPrefixAux_turnSign pts _ 2 (le_refl 2) ?_ j hj hjb
  intro j₀ hj₀ _; obtain rfl : j₀ = 0 := by omega
  rfl

/-- If `maximalSameTurnPrefix pts + 1 < pts.length`, the next triple changes `turnSign`. -/
theorem maximalSameTurnPrefix_maximal {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) (hm : maximalSameTurnPrefix pts + 1 < pts.length) :
    turnSign pts[maximalSameTurnPrefix pts - 1] pts[maximalSameTurnPrefix pts]
      pts[maximalSameTurnPrefix pts + 1] ≠ turnSign pts[0] pts[1] pts[2] := by
  have hdef : maximalSameTurnPrefix pts =
      maximalSameTurnPrefixAux pts (turnSign pts[0] pts[1] pts[2]) 2 := by
    rw [maximalSameTurnPrefix_def]; split_ifs; rfl
  simp only [hdef] at hm ⊢; exact maximalSameTurnPrefixAux_maximal pts _ 2 hm

private lemma maximalSameTurnPrefixAux_rigidMotion
    (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) (pts : List (EuclideanSpace ℝ (Fin 2)))
    (s : ℝ) (k : ℕ) :
    maximalSameTurnPrefixAux (pts.map (fun p ↦ c + EuclideanGeometry.planarRot φ p)) s k =
      maximalSameTurnPrefixAux pts s k := by
  induction k using maximalSameTurnPrefixAux.induct pts s with
  | case1 k hk hc ih =>
    rw [maximalSameTurnPrefixAux_step_eq (by simpa using hk)
        (by simpa [turnSign_rigidMotion] using hc), maximalSameTurnPrefixAux_step_eq hk hc, ih]
  | case2 k hk hc =>
    rw [maximalSameTurnPrefixAux_step_ne (by simpa using hk)
        (by simpa [turnSign_rigidMotion] using hc), maximalSameTurnPrefixAux_step_ne hk hc]
  | case3 k hk =>
    rw [maximalSameTurnPrefixAux_of_not_lt (by simpa using hk),
      maximalSameTurnPrefixAux_of_not_lt hk]

private lemma maximalSameTurnPrefix_rigidMotion (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (pts : List (EuclideanSpace ℝ (Fin 2))) :
    maximalSameTurnPrefix (pts.map (fun p ↦ c + EuclideanGeometry.planarRot φ p)) =
      maximalSameTurnPrefix pts := by
  rw [maximalSameTurnPrefix_def, maximalSameTurnPrefix_def]
  by_cases h : 3 ≤ pts.length
  · have h' : 3 ≤ (pts.map (fun p ↦ c + EuclideanGeometry.planarRot φ p)).length := by simpa using h
    split_ifs; simp only [List.getElem_map, turnSign_rigidMotion]
    exact maximalSameTurnPrefixAux_rigidMotion c φ pts _ 2
  · have h' : ¬ 3 ≤ (pts.map (fun p ↦ c + EuclideanGeometry.planarRot φ p)).length := by
      simpa using h
    split_ifs; rfl

/-- Greedy convex sub-polygon splitting of a planar polyline into convex sub-polygons sharing
inflection edges. -/
noncomputable def splitConvexSubpolygons
    (pts : List (EuclideanSpace ℝ (Fin 2))) : List (List (EuclideanSpace ℝ (Fin 2))) :=
  if h : 3 ≤ pts.length then
    pts.take (maximalSameTurnPrefix pts + 1) ::
      splitConvexSubpolygons (pts.drop (maximalSameTurnPrefix pts - 1))
  else []
termination_by pts.length
decreasing_by
  have hm := two_le_maximalSameTurnPrefix h
  have hlt := maximalSameTurnPrefix_lt_length h
  simp only [List.length_drop]; omega

/-- Definitional unfolding of `splitConvexSubpolygons`. -/
theorem splitConvexSubpolygons_def (pts : List (EuclideanSpace ℝ (Fin 2))) :
    splitConvexSubpolygons pts = if 3 ≤ pts.length then
      pts.take (maximalSameTurnPrefix pts + 1) ::
        splitConvexSubpolygons (pts.drop (maximalSameTurnPrefix pts - 1))
    else [] := by (conv_lhs => rw [splitConvexSubpolygons]); split_ifs <;> rfl

/-- Splitting a polyline with fewer than `3` vertices produces `[]`. -/
@[simp] theorem splitConvexSubpolygons_of_length_lt_three
    {pts : List (EuclideanSpace ℝ (Fin 2))} (h : pts.length < 3) :
    splitConvexSubpolygons pts = [] := by
  rw [splitConvexSubpolygons_def]; split_ifs with h1 <;> [omega; rfl]

/-- Unfolding `splitConvexSubpolygons` when `3 ≤ pts.length`. -/
theorem splitConvexSubpolygons_of_three_le {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) : splitConvexSubpolygons pts =
      pts.take (maximalSameTurnPrefix pts + 1) ::
        splitConvexSubpolygons (pts.drop (maximalSameTurnPrefix pts - 1)) := by
  rw [splitConvexSubpolygons_def]; split_ifs; rfl

/-- Splitting `[]` yields `[]`. -/
@[grind =] theorem splitConvexSubpolygons_nil : splitConvexSubpolygons [] = [] :=
  splitConvexSubpolygons_of_length_lt_three (by simp)
/-- Splitting a singleton polyline yields `[]`. -/
@[grind =] theorem splitConvexSubpolygons_singleton (p : EuclideanSpace ℝ (Fin 2)) :
    splitConvexSubpolygons [p] = [] := splitConvexSubpolygons_of_length_lt_three (by simp)
/-- Splitting a two-vertex polyline yields `[]`. -/
@[grind =] theorem splitConvexSubpolygons_pair (p q : EuclideanSpace ℝ (Fin 2)) :
    splitConvexSubpolygons [p, q] = [] := splitConvexSubpolygons_of_length_lt_three (by simp)

/-- Splitting a polyline with at least `3` vertices produces a nonempty list of sub-polygons. -/
theorem splitConvexSubpolygons_nonempty_of_three_le {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) : splitConvexSubpolygons pts ≠ [] := by
  rw [splitConvexSubpolygons_of_three_le h]; simp

/-- Every sub-polygon produced by `splitConvexSubpolygons` has at least `3` vertices. -/
theorem splitConvexSubpolygons_length_ge_three (pts : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ sub ∈ splitConvexSubpolygons pts, 3 ≤ sub.length := by
  induction pts using splitConvexSubpolygons.induct with
  | case1 pts h ih =>
    intro sub hm; rw [splitConvexSubpolygons_of_three_le h, List.mem_cons] at hm
    rcases hm with rfl | hm
    · have := two_le_maximalSameTurnPrefix h; have := maximalSameTurnPrefix_lt_length h
      rw [List.length_take]; omega
    · exact ih sub hm
  | case2 pts h =>
    intro sub hm; rw [splitConvexSubpolygons_of_length_lt_three (by omega)] at hm; simp at hm

/-- Every sub-polygon produced from a `NoConsecCollinear` polyline has constant turn sign. -/
theorem splitConvexSubpolygons_hasConstantTurnSign {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hnc : NoConsecCollinear pts) :
    ∀ sub ∈ splitConvexSubpolygons pts, HasConstantTurnSign sub := by
  induction pts using splitConvexSubpolygons.induct with
  | case1 pts h ih =>
    intro sub hm; rw [splitConvexSubpolygons_of_three_le h, List.mem_cons] at hm
    rcases hm with rfl | hm
    · refine ⟨turnSign pts[0] pts[1] pts[2],
        turnSign_mem_of_ne_zero ((noConsecCollinear_iff pts).mp hnc 0 (by omega)), fun k hk ↦ ?_⟩
      have := maximalSameTurnPrefix_lt_length h; rw [List.length_take] at hk
      simp only [List.getElem_take]; exact maximalSameTurnPrefix_turnSign h (by omega) (by omega)
    · exact ih (hnc.drop _) sub hm
  | case2 pts h =>
    intro sub hm; rw [splitConvexSubpolygons_of_length_lt_three (by omega)] at hm; simp at hm

/-- Direct planar rigid motions commute with `splitConvexSubpolygons`. -/
theorem splitConvexSubpolygons_rigidMotion (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ)
    (pts : List (EuclideanSpace ℝ (Fin 2))) :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ c + EuclideanGeometry.planarRot φ p
    splitConvexSubpolygons (pts.map T) = (splitConvexSubpolygons pts).map (List.map T) := by
  intro T; induction pts using splitConvexSubpolygons.induct with
  | case1 pts h ih =>
    have h' : 3 ≤ (pts.map T).length := by simpa using h
    rw [splitConvexSubpolygons_of_three_le h', splitConvexSubpolygons_of_three_le h,
      maximalSameTurnPrefix_rigidMotion, List.map_cons, ← List.map_take, ← List.map_drop, ih]
  | case2 pts h =>
    have h' : (pts.map T).length < 3 := by simpa using Nat.lt_of_not_le h
    rw [splitConvexSubpolygons_of_length_lt_three h',
      splitConvexSubpolygons_of_length_lt_three (Nat.lt_of_not_le h), List.map_nil]

end ConvexSplitting

/-! ### Section 3: Consecutive Edges, Coverage, Shared Inflection Edge, and Polygon Bridge -/

section EdgeCoverage

/-- Ordered list of consecutive directed edges `(pts[i], pts[i + 1])` of a vertex list. -/
def consecEdges {α : Type*} (pts : List α) : List (α × α) := pts.zip pts.tail
/-- Definitional unfolding of `consecEdges`. -/
theorem consecEdges_def {α : Type*} (pts : List α) : consecEdges pts = pts.zip pts.tail := rfl
@[simp, grind =] theorem consecEdges_nil {α : Type*} : consecEdges ([] : List α) = [] := rfl
@[simp, grind =] theorem consecEdges_singleton {α : Type*} (a : α) : consecEdges [a] = [] := rfl
@[simp, grind =] theorem consecEdges_cons_cons {α : Type*} (a b : α) (t : List α) :
    consecEdges (a :: b :: t) = (a, b) :: consecEdges (b :: t) := rfl

/-- Membership characterization for `consecEdges`. -/
theorem mem_consecEdges_iff {α : Type*} {pts : List α} {e : α × α} :
    e ∈ consecEdges pts ↔ ∃ i, ∃ (hi : i + 1 < pts.length), e = (pts[i], pts[i + 1]) := by
  induction pts with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [consecEdges_cons_cons, List.mem_cons, ih]; refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simpa using hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; cases i with
        | zero => exact Or.inl rfl | succ j => exact Or.inr ⟨j, by simpa using hi, rfl⟩

/-- Every consecutive edge of any sub-polygon produced by `splitConvexSubpolygons` is an edge of
the original polyline. -/
theorem splitConvexSubpolygons_edges_subset (pts : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ sub ∈ splitConvexSubpolygons pts, consecEdges sub ⊆ consecEdges pts := by
  induction pts using splitConvexSubpolygons.induct with
  | case1 pts h ih =>
    intro sub hm e he; rw [splitConvexSubpolygons_of_three_le h, List.mem_cons] at hm
    rw [mem_consecEdges_iff] at he ⊢; obtain ⟨i, hi, rfl⟩ := he
    rcases hm with rfl | hm
    · rw [List.length_take] at hi; exact ⟨i, by omega, by simp [List.getElem_take]⟩
    · obtain ⟨j, hj, hp⟩ :=
        mem_consecEdges_iff.mp ((ih sub hm) (mem_consecEdges_iff.mpr ⟨i, hi, rfl⟩))
      rw [List.length_drop] at hj
      exact ⟨maximalSameTurnPrefix pts - 1 + j, by omega,
        by simpa [List.getElem_drop, Nat.add_assoc] using hp⟩
  | case2 pts h =>
    intro sub hm; rw [splitConvexSubpolygons_of_length_lt_three (by omega)] at hm; simp at hm

/-- When `3 ≤ pts.length`, every consecutive edge of `pts` lies in some sub-polygon produced by
`splitConvexSubpolygons pts`. -/
theorem mem_consecEdges_splitConvexSubpolygons_of_mem {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) {e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ consecEdges pts) : ∃ sub ∈ splitConvexSubpolygons pts, e ∈ consecEdges sub := by
  induction pts using splitConvexSubpolygons.induct with
  | case1 pts h3 ih =>
    obtain ⟨i, hi, rfl⟩ := mem_consecEdges_iff.mp he; set m := maximalSameTurnPrefix pts
    have := two_le_maximalSameTurnPrefix h3; have := maximalSameTurnPrefix_lt_length h3
    by_cases him : i < m
    · refine ⟨pts.take (m + 1), ?_, ?_⟩
      · rw [splitConvexSubpolygons_of_three_le h3, List.mem_cons]; exact Or.inl rfl
      · rw [mem_consecEdges_iff]
        exact ⟨i, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
    · have hrest3 : 3 ≤ (pts.drop (m - 1)).length := by rw [List.length_drop]; omega
      have he_rest : (pts[i], pts[i + 1]) ∈ consecEdges (pts.drop (m - 1)) := by
        rw [mem_consecEdges_iff]; refine ⟨i - (m - 1), by rw [List.length_drop]; omega, ?_⟩
        simp only [List.getElem_drop]; congr 2 <;> omega
      obtain ⟨sub, hsub_mem, hsub_edge⟩ := ih hrest3 he_rest
      refine ⟨sub, ?_, hsub_edge⟩
      rw [splitConvexSubpolygons_of_three_le h3, List.mem_cons]; exact Or.inr hsub_mem
  | case2 pts h3 => exact absurd h h3

/-- Edge coverage equivalence: for `3 ≤ pts.length`, `e` is a consecutive edge of `pts` iff `e` is
a consecutive edge of some sub-polygon in `splitConvexSubpolygons pts`. -/
theorem splitConvexSubpolygons_mem_edges_iff {pts : List (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ pts.length) (e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    e ∈ consecEdges pts ↔ ∃ sub ∈ splitConvexSubpolygons pts, e ∈ consecEdges sub :=
  ⟨mem_consecEdges_splitConvexSubpolygons_of_mem h,
    fun ⟨sub, hmem, he⟩ ↦ splitConvexSubpolygons_edges_subset pts sub hmem he⟩

/-- Adjacent sub-polygons `s₀` and `s₁` in `splitConvexSubpolygons pts = s₀ :: s₁ :: rest` share the
exact inflection edge `(s₁[0], s₁[1])` (final edge of `s₀` and initial edge of `s₁`), and the turn
sign changes across this shared edge. -/
theorem splitConvexSubpolygons_inflection_edge_shared
    {pts : List (EuclideanSpace ℝ (Fin 2))} {s₀ s₁ : List (EuclideanSpace ℝ (Fin 2))}
    {rest : List (List (EuclideanSpace ℝ (Fin 2)))}
    (hsplit : splitConvexSubpolygons pts = s₀ :: s₁ :: rest) :
    ∃ (h₀ : 2 < s₀.length) (h₁ : 2 < s₁.length),
      (s₁[0], s₁[1]) ∈ consecEdges s₀ ∧ (s₁[0], s₁[1]) ∈ consecEdges s₁ ∧
      s₀[s₀.length - 2] = s₁[0] ∧ s₀[s₀.length - 1] = s₁[1] ∧
      turnSign s₁[0] s₁[1] s₁[2] ≠ turnSign s₀[0] s₀[1] s₀[2] := by
  have h3 : 3 ≤ pts.length := by
    by_contra hlt; rw [splitConvexSubpolygons_of_length_lt_three (by omega)] at hsplit; cases hsplit
  have hm2 := two_le_maximalSameTurnPrefix h3; have hmlt := maximalSameTurnPrefix_lt_length h3
  rw [splitConvexSubpolygons_of_three_le h3, List.cons.injEq] at hsplit
  obtain ⟨rfl, htail⟩ := hsplit
  have hrest3 : 3 ≤ (pts.drop (maximalSameTurnPrefix pts - 1)).length := by
    by_contra hlt; rw [splitConvexSubpolygons_of_length_lt_three (by omega)] at htail; cases htail
  have hm1_lt : maximalSameTurnPrefix pts + 1 < pts.length := by
    rw [List.length_drop] at hrest3; omega
  rw [splitConvexSubpolygons_of_three_le hrest3, List.cons.injEq] at htail; obtain ⟨rfl, _⟩ := htail
  set m := maximalSameTurnPrefix pts; set m₁ := maximalSameTurnPrefix (pts.drop (m - 1))
  have hm₁2 := two_le_maximalSameTurnPrefix hrest3
  have hm₁lt := maximalSameTurnPrefix_lt_length hrest3
  have hs0_len : 2 < (pts.take (m + 1)).length := by rw [List.length_take]; omega
  have hs1_len : 2 < ((pts.drop (m - 1)).take (m₁ + 1)).length := by rw [List.length_take]; omega
  have hlen0 : (pts.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
  have he0 : (pts.take (m + 1))[m - 1] = ((pts.drop (m - 1)).take (m₁ + 1))[0] := by
    simp [List.getElem_take, List.getElem_drop]
  have he1 : (pts.take (m + 1))[m] = ((pts.drop (m - 1)).take (m₁ + 1))[1] := by
    simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  refine ⟨hs0_len, hs1_len, ?_, mem_consecEdges_iff.mpr ⟨0, by omega, rfl⟩, ?_, ?_, ?_⟩
  · rw [mem_consecEdges_iff]; refine ⟨m - 1, by rw [hlen0]; omega, ?_⟩
    exact Prod.ext he0.symm (by simp [List.getElem_take, List.getElem_drop,
      show m - 1 + 1 = m by omega])
  · simp only [hlen0, show m + 1 - 2 = m - 1 by omega]; exact he0
  · simp only [hlen0, show m + 1 - 1 = m by omega]; exact he1
  · have hflip := maximalSameTurnPrefix_maximal h3 hm1_lt
    simpa [m, List.getElem_take, List.getElem_drop, show m - 1 + 1 = m by omega,
      show m - 1 + 2 = m + 1 by omega] using hflip

/-- When `NoConsecCollinear pts`, the turn sign strictly negates across the shared inflection edge
between adjacent sub-polygons `s₀` and `s₁`. -/
theorem splitConvexSubpolygons_inflection_sign_flip
    {pts : List (EuclideanSpace ℝ (Fin 2))} (hnc : NoConsecCollinear pts)
    {s₀ s₁ : List (EuclideanSpace ℝ (Fin 2))} {rest : List (List (EuclideanSpace ℝ (Fin 2)))}
    (hsplit : splitConvexSubpolygons pts = s₀ :: s₁ :: rest) :
    ∃ (h₀ : 2 < s₀.length) (h₁ : 2 < s₁.length),
      turnSign s₁[0] s₁[1] s₁[2] = -turnSign s₀[0] s₀[1] s₀[2] := by
  obtain ⟨h₀, h₁, _, _, _, _, hne⟩ := splitConvexSubpolygons_inflection_edge_shared hsplit
  obtain ⟨t₀, ht₀, hc0⟩ := splitConvexSubpolygons_hasConstantTurnSign hnc s₀ (by rw [hsplit]; simp)
  obtain ⟨t₁, ht₁, hc1⟩ := splitConvexSubpolygons_hasConstantTurnSign hnc s₁ (by rw [hsplit]; simp)
  have hv0 := hc0 0 h₀; have hv1 := hc1 0 h₁
  refine ⟨h₀, h₁, ?_⟩; rw [hv0, hv1]; rw [hv0, hv1] at hne
  rcases ht₀ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> simp_all

/-- Convert a vertex list `pts` into a closed `Polygon P pts.length`. -/
def listToPolygon {P : Type*} (pts : List P) : Polygon P pts.length := ⟨fun i ↦ pts[i]⟩
/-- Definitional unfolding of `listToPolygon`. -/
theorem listToPolygon_def {P : Type*} (pts : List P) :
    listToPolygon pts = ⟨fun i ↦ pts[i]⟩ := rfl
@[simp, grind =] theorem listToPolygon_apply {P : Type*} (pts : List P) (i : Fin pts.length) :
    listToPolygon pts i = pts[i] := rfl
/-- The polygonal convex hull of `listToPolygon pts` equals the convex hull of the list elements. -/
theorem listToPolygon_hull (pts : List (EuclideanSpace ℝ (Fin 2))) :
    (listToPolygon pts).hull ℝ = convexHull ℝ {x | x ∈ pts} := by
  rw [Polygon.hull_def]; congr 1; ext x; rw [Polygon.mem_vertexSet_iff]
  simp only [Set.mem_ofPred_eq, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩

end EdgeCoverage

/-! ### Section 4: Approach 1 Inflection-Midpoint Bisector -/

section ApproachOne

/-- Midpoint `(1 / 2) • (P₁ + P₂)` inserted on an inflection edge `P₁ P₂`. -/
noncomputable def inflectionMidpoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (P₁ + P₂)
/-- Definitional unfolding of `inflectionMidpoint`. -/
theorem inflectionMidpoint_def (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    inflectionMidpoint P₁ P₂ = (1 / 2 : ℝ) • (P₁ + P₂) := rfl
@[simp, grind =] theorem inflectionMidpoint_self (P : EuclideanSpace ℝ (Fin 2)) :
    inflectionMidpoint P P = P := by
  rw [inflectionMidpoint_def, ← two_smul ℝ P, smul_smul]; norm_num
theorem inflectionMidpoint_comm (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    inflectionMidpoint P₁ P₂ = inflectionMidpoint P₂ P₁ := by
  rw [inflectionMidpoint_def, add_comm, inflectionMidpoint_def]
/-- `inflectionMidpoint` agrees with `midpoint ℝ P₁ P₂`. -/
theorem inflectionMidpoint_eq_midpoint (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    inflectionMidpoint P₁ P₂ = midpoint ℝ P₁ P₂ := by
  rw [inflectionMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv, one_div]
/-- Distance from `P₁` to `inflectionMidpoint P₁ P₂` is half of `dist P₁ P₂`. -/
theorem dist_inflectionMidpoint_left (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist P₁ (inflectionMidpoint P₁ P₂) = dist P₁ P₂ / 2 := by
  rw [inflectionMidpoint_eq_midpoint, dist_left_midpoint]; norm_num; ring
/-- Distance from `P₂` to `inflectionMidpoint P₁ P₂` is half of `dist P₁ P₂`. -/
theorem dist_inflectionMidpoint_right (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (inflectionMidpoint P₁ P₂) P₂ = dist P₁ P₂ / 2 := by
  rw [inflectionMidpoint_eq_midpoint, dist_midpoint_right]; norm_num; ring

/-- Sign-aligned right tangent direction: flips `tR` to `-tR` when `⟪tL, tR⟫_ℝ < 0`. -/
noncomputable def alignedRightDir (tL tR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  @ite _ (0 ≤ ⟪tL, tR⟫_ℝ) (Classical.propDecidable _) tR (-tR)
/-- Definitional unfolding of `alignedRightDir`. -/
theorem alignedRightDir_def (tL tR : EuclideanSpace ℝ (Fin 2)) :
    alignedRightDir tL tR = @ite _ (0 ≤ ⟪tL, tR⟫_ℝ) (Classical.propDecidable _) tR (-tR) := rfl
@[simp, grind =] theorem alignedRightDir_self (t : EuclideanSpace ℝ (Fin 2)) :
    alignedRightDir t t = t := by
  classical
  rw [alignedRightDir_def]; split_ifs with h <;> [rfl; exact absurd real_inner_self_nonneg h]
@[simp] theorem alignedRightDir_eq_self_of_nonneg {tL tR : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ ⟪tL, tR⟫_ℝ) : alignedRightDir tL tR = tR := by
  classical rw [alignedRightDir_def]; split_ifs; rfl
@[simp] theorem norm_alignedRightDir (tL tR : EuclideanSpace ℝ (Fin 2)) :
    ‖alignedRightDir tL tR‖ = ‖tR‖ := by classical rw [alignedRightDir_def]; split_ifs <;> simp

/-- Sign alignment guarantees `0 ≤ ⟪tL, alignedRightDir tL tR⟫_ℝ`. -/
theorem inner_alignedRightDir_nonneg (tL tR : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪tL, alignedRightDir tL tR⟫_ℝ := by
  classical rw [alignedRightDir_def]; split_ifs with h
  · exact h
  · rw [inner_neg_right]; linarith

/-- Unit bisector of the acute (non-obtuse) angle between `tL` and sign-aligned `tR`. -/
noncomputable def acuteBisectorDir (tL tR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let avg := (1 / 2 : ℝ) • (tL + alignedRightDir tL tR)
  ‖avg‖⁻¹ • avg

/-- Definitional unfolding of `acuteBisectorDir`. -/
theorem acuteBisectorDir_def (tL tR : EuclideanSpace ℝ (Fin 2)) :
    acuteBisectorDir tL tR = ‖(1 / 2 : ℝ) • (tL + alignedRightDir tL tR)‖⁻¹ •
      ((1 / 2 : ℝ) • (tL + alignedRightDir tL tR)) := rfl

@[simp, grind =] theorem acuteBisectorDir_zero_zero :
    acuteBisectorDir 0 0 = 0 := by simp [acuteBisectorDir_def]

private lemma norm_avg_pos_of_unit {tL tR' : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR' : ‖tR'‖ = 1) (hdot : 0 ≤ ⟪tL, tR'⟫_ℝ) :
    0 < ‖(1 / 2 : ℝ) • (tL + tR')‖ := by
  have hsq : ‖tL + tR'‖ ^ 2 = 2 + 2 * ⟪tL, tR'⟫_ℝ := by rw [norm_add_sq_real, htL, htR']; ring
  have hne : tL + tR' ≠ 0 := by intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; linarith
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr hne)

/-- For unit directions `tL` and `tR`, `acuteBisectorDir tL tR` has unit norm. -/
theorem acuteBisectorDir_norm_eq_one {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) : ‖acuteBisectorDir tL tR‖ = 1 := by
  have hpos := norm_avg_pos_of_unit htL (by rw [norm_alignedRightDir, htR])
    (inner_alignedRightDir_nonneg tL tR)
  rw [acuteBisectorDir_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- For unit `tL` and `tR`, `acuteBisectorDir tL tR` has positive inner product with `tL`. -/
theorem inner_left_acuteBisectorDir_pos {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) : 0 < ⟪tL, acuteBisectorDir tL tR⟫_ℝ := by
  have hpos := norm_avg_pos_of_unit htL (by rw [norm_alignedRightDir, htR])
    (inner_alignedRightDir_nonneg tL tR)
  have hdot := inner_alignedRightDir_nonneg tL tR
  rw [acuteBisectorDir_def, real_inner_smul_right, real_inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, htL, one_pow]
  exact mul_pos (inv_pos.mpr hpos) (mul_pos (by norm_num) (by linarith))

/-- For unit `tL` and `tR`, `acuteBisectorDir tL tR` has equal inner products with `tL` and
`alignedRightDir tL tR`. -/
theorem inner_acuteBisectorDir_eq {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) :
    ⟪tL, acuteBisectorDir tL tR⟫_ℝ = ⟪alignedRightDir tL tR, acuteBisectorDir tL tR⟫_ℝ := by
  have htR' : ‖alignedRightDir tL tR‖ = 1 := by rw [norm_alignedRightDir, htR]
  have hcomm : ⟪alignedRightDir tL tR, tL⟫_ℝ = ⟪tL, alignedRightDir tL tR⟫_ℝ :=
    real_inner_comm _ _
  rw [acuteBisectorDir_def, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, htL, htR', hcomm]; ring

/-- For unit `tL` and `tR`, `acuteBisectorDir tL tR` has positive inner product with
`alignedRightDir tL tR`. -/
theorem inner_alignedRightDir_acuteBisectorDir_pos {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) :
    0 < ⟪alignedRightDir tL tR, acuteBisectorDir tL tR⟫_ℝ := by
  rw [← inner_acuteBisectorDir_eq htL htR]; exact inner_left_acuteBisectorDir_pos htL htR

/-- Angle-bisection property: `acuteBisectorDir tL tR` makes equal angles with `tL` and
`alignedRightDir tL tR`. -/
theorem angle_acuteBisectorDir_eq {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) :
    InnerProductGeometry.angle tL (acuteBisectorDir tL tR) =
      InnerProductGeometry.angle (acuteBisectorDir tL tR) (alignedRightDir tL tR) := by
  rw [InnerProductGeometry.angle_comm (acuteBisectorDir tL tR) (alignedRightDir tL tR)]
  simp only [InnerProductGeometry.angle, htL, norm_alignedRightDir, htR,
    inner_acuteBisectorDir_eq htL htR]

/-- Direct specialization when `0 ≤ ⟪tL, tR⟫_ℝ` already holds. -/
theorem acuteBisectorDir_spec_of_nonneg {tL tR : EuclideanSpace ℝ (Fin 2)}
    (htL : ‖tL‖ = 1) (htR : ‖tR‖ = 1) (hdot : 0 ≤ ⟪tL, tR⟫_ℝ) :
    0 < ⟪tL, acuteBisectorDir tL tR⟫_ℝ ∧ 0 < ⟪tR, acuteBisectorDir tL tR⟫_ℝ ∧
      ⟪tL, acuteBisectorDir tL tR⟫_ℝ = ⟪tR, acuteBisectorDir tL tR⟫_ℝ := by
  have hal := alignedRightDir_eq_self_of_nonneg hdot
  exact ⟨inner_left_acuteBisectorDir_pos htL htR,
    by simpa [hal] using inner_alignedRightDir_acuteBisectorDir_pos htL htR,
    by simpa [hal] using inner_acuteBisectorDir_eq htL htR⟩

end ApproachOne

/-! ### Section 5: Concrete Six-Point S-Curve Witness -/

section SCurveWitness

/-- Concrete 6-point S-shaped polyline `(0,0) - (1,1) - (2,1) - (3,0) - (4,0) - (5,1)` with one
clockwise arch and one counterclockwise trough joined at the inflection edge `((2,1), (3,0))`. -/
noncomputable def sCurveSixPts : List (EuclideanSpace ℝ (Fin 2)) :=
  [!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[3, 0], !₂[4, 0], !₂[5, 1]]

/-- Definitional unfolding of `sCurveSixPts`. -/
theorem sCurveSixPts_def :
    sCurveSixPts = [!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[3, 0], !₂[4, 0], !₂[5, 1]] := rfl

@[simp, grind =] theorem sCurveSixPts_length : sCurveSixPts.length = 6 := rfl

private lemma sCurve_turnIndicators :
    turnIndicator !₂[0, 0] !₂[1, 1] !₂[2, 1] = -1 ∧
    turnIndicator !₂[1, 1] !₂[2, 1] !₂[3, 0] = -1 ∧
    turnIndicator !₂[2, 1] !₂[3, 0] !₂[4, 0] = 1 ∧
    turnIndicator !₂[3, 0] !₂[4, 0] !₂[5, 1] = 1 := by
  simp only [turnIndicator_eq_planarCross, EuclideanGeometry.planarCross_def,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- `sCurveSixPts` has no three consecutive collinear points. -/
theorem noConsecCollinear_sCurveSixPts : NoConsecCollinear sCurveSixPts := by
  rw [noConsecCollinear_iff]; obtain ⟨h0, h1, h2, h3⟩ := sCurve_turnIndicators
  intro k hk; rw [sCurveSixPts_length] at hk; have hk4 : k < 4 := by omega
  interval_cases k <;> simp [sCurveSixPts_def, h0, h1, h2, h3]

private lemma sCurve_maximalPrefix : maximalSameTurnPrefix sCurveSixPts = 3 := by
  obtain ⟨h0, h1, h2, _⟩ := sCurve_turnIndicators
  have ts0 : turnSign !₂[0, 0] !₂[1, 1] !₂[2, 1] = -1 := turnSign_of_neg (by linarith)
  have ts1 : turnSign sCurveSixPts[1] sCurveSixPts[2] sCurveSixPts[3] = -1 := by
    simpa [sCurveSixPts_def] using turnSign_of_neg (by linarith :
      turnIndicator !₂[1, 1] !₂[2, 1] !₂[3, 0] < 0)
  have ts2 : turnSign sCurveSixPts[2] sCurveSixPts[3] sCurveSixPts[4] ≠ -1 := by
    have hp : turnSign !₂[2, 1] !₂[3, 0] !₂[4, 0] = 1 := turnSign_of_pos (by linarith)
    simpa [sCurveSixPts_def, hp] using (by norm_num : (1 : ℝ) ≠ -1)
  have hinit : turnSign sCurveSixPts[0] sCurveSixPts[1] sCurveSixPts[2] = -1 := by
    simpa [sCurveSixPts_def] using ts0
  rw [maximalSameTurnPrefix_def]; split_ifs with hlen
  · rw [hinit, maximalSameTurnPrefixAux_step_eq (by simp [sCurveSixPts_length]) ts1,
      maximalSameTurnPrefixAux_step_ne (by simp [sCurveSixPts_length]) ts2]
  · simp [sCurveSixPts_length] at hlen

private lemma sCurve_drop_maximalPrefix : maximalSameTurnPrefix (sCurveSixPts.drop 2) = 3 := by
  obtain ⟨_, _, h2, h3⟩ := sCurve_turnIndicators
  let d : List (EuclideanSpace ℝ (Fin 2)) := [!₂[2, 1], !₂[3, 0], !₂[4, 0], !₂[5, 1]]
  have hdrop : sCurveSixPts.drop 2 = d := rfl
  have ts2 : turnSign d[0] d[1] d[2] = 1 := by
    simpa [d] using turnSign_of_pos (by linarith : turnIndicator !₂[2, 1] !₂[3, 0] !₂[4, 0] > 0)
  have ts3 : turnSign d[1] d[2] d[3] = 1 := by
    simpa [d] using turnSign_of_pos (by linarith : turnIndicator !₂[3, 0] !₂[4, 0] !₂[5, 1] > 0)
  rw [hdrop, maximalSameTurnPrefix_def]; split_ifs with hlen
  · rw [ts2, maximalSameTurnPrefixAux_step_eq (by simp [d]) ts3,
      maximalSameTurnPrefixAux_of_not_lt (by simp [d])]
  · simp [d] at hlen

/-- Explicit splitting of `sCurveSixPts` into two length-4 convex sub-polygons sharing the
inflection edge `(!₂[2, 1], !₂[3, 0])`. -/
theorem splitConvexSubpolygons_sCurveSixPts :
    splitConvexSubpolygons sCurveSixPts =
      [[!₂[0, 0], !₂[1, 1], !₂[2, 1], !₂[3, 0]], [!₂[2, 1], !₂[3, 0], !₂[4, 0], !₂[5, 1]]] := by
  have hdrop : sCurveSixPts.drop 2 = [!₂[2, 1], !₂[3, 0], !₂[4, 0], !₂[5, 1]] := rfl
  rw [splitConvexSubpolygons_of_three_le (by simp [sCurveSixPts_length]), sCurve_maximalPrefix]
  simp only [show (3 + 1 : ℕ) = 4 by rfl, show (3 - 1 : ℕ) = 2 by rfl]
  rw [splitConvexSubpolygons_of_three_le (by rw [hdrop]; simp), sCurve_drop_maximalPrefix]
  simp only [show (3 + 1 : ℕ) = 4 by rfl, show (3 - 1 : ℕ) = 2 by rfl]
  rw [splitConvexSubpolygons_of_length_lt_three (by rw [hdrop]; simp)]; rfl

/-- Both sub-polygons produced from `sCurveSixPts` have length `4`, constant turn sign, and share
the inflection edge `(!₂[2, 1], !₂[3, 0])`. -/
theorem splitConvexSubpolygons_sCurveSixPts_spec :
    let subs := splitConvexSubpolygons sCurveSixPts
    subs.length = 2 ∧ (∀ sub ∈ subs, sub.length = 4 ∧ HasConstantTurnSign sub) ∧
      ∀ sub ∈ subs, (!₂[2, 1], !₂[3, 0]) ∈ consecEdges sub := by
  refine ⟨by rw [splitConvexSubpolygons_sCurveSixPts]; rfl, ?_, ?_⟩
  · intro sub hsub
    refine ⟨?_, splitConvexSubpolygons_hasConstantTurnSign noConsecCollinear_sCurveSixPts sub hsub⟩
    rw [splitConvexSubpolygons_sCurveSixPts, List.mem_cons, List.mem_singleton] at hsub
    rcases hsub with rfl | rfl <;> rfl
  · intro sub hsub
    rw [splitConvexSubpolygons_sCurveSixPts, List.mem_cons, List.mem_singleton] at hsub
    rcases hsub with rfl | rfl <;> simp [consecEdges_cons_cons]

end SCurveWitness

end Papers.arxiv_2503_20938
