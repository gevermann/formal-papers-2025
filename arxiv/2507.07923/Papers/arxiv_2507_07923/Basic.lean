module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import PaperLib.Optimization.VariationalAnalysis.DistributionallyRobustStability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Constrained Quantization Foundations and Geometric Reductions (`arXiv:2507.07923v2`, §§1–2)

This module formalizes the foundational definitions, preliminaries, and geometric reductions from
Sections 1 and 2 of Prabhat Tamrakar, Bismark Bimpong, S. K. Katiyar, Sayandip Pandit, and
Mrinal Kanti Roychowdhury, *"Optimal Sets and Quantization Errors under Geometric Constraints for
Discrete Distributions"* (`arXiv:2507.07923v2`, submitted 2025-09-16), built directly on
`EuclideanSpace ℝ (Fin 2)`, `TauCeti.wassersteinQuantizationError`, `Metric.voronoiCell`,
`Metric.openVoronoiCell`, and `VariationalAnalysis.canonicalVoronoiCell`.

## Main declarations

- **Planar embedding & squared Euclidean distance**:
  `Papers.arxiv_2507_07923.mkPlane`, `Papers.arxiv_2507_07923.toPlane`,
  `Papers.arxiv_2507_07923.ratMkPlane`, `Papers.arxiv_2507_07923.sqDist2D`,
  `Papers.arxiv_2507_07923.sqDistReal`.
- **Constrained distortion, quantization error, Voronoi partitions, and dimension**:
  `Papers.arxiv_2507_07923.pointSqDistToSet`,
  `Papers.arxiv_2507_07923.distortionError`,
  `Papers.arxiv_2507_07923.constrainedQuantizationError`,
  `Papers.arxiv_2507_07923.constrainedQuantizationError_univ_eq_wassersteinQuantizationError`,
  `Papers.arxiv_2507_07923.IsConstrainedOptimalSet`,
  `Papers.arxiv_2507_07923.isConstrainedOptimalSet_of_lt_prev`,
  `Papers.arxiv_2507_07923.constrainedQuantizationLimit`,
  `Papers.arxiv_2507_07923.tendsto_constrainedQuantizationError_atTop`,
  `Papers.arxiv_2507_07923.HasConstrainedQuantizationDim`,
  `Papers.arxiv_2507_07923.lowerConstrainedQuantizationCoeff`,
  `Papers.arxiv_2507_07923.upperConstrainedQuantizationCoeff`,
  `Papers.arxiv_2507_07923.hasConstrainedQuantizationDim_of_pos_coeffs`,
  `Papers.arxiv_2507_07923.canonicalVectorError`,
  `Papers.arxiv_2507_07923.distortionError_discrete_eq_canonicalVectorError`.
- **Semicircular arc and equilateral-triangle orthogonal reductions**:
  `Papers.arxiv_2507_07923.semicircleSet`,
  `Papers.arxiv_2507_07923.sqDistReal_mem_semicircleSet`,
  `Papers.arxiv_2507_07923.pointSqDistToSet_semicircleSet_eq_min`,
  `Papers.arxiv_2507_07923.constrainedQuantizationError_semicircleSet_eq_two`,
  `Papers.arxiv_2507_07923.not_exists_isConstrainedOptimalSet_semicircleSet`,
  `Papers.arxiv_2507_07923.triLeftSide`, `Papers.arxiv_2507_07923.triRightSide`,
  `Papers.arxiv_2507_07923.triLeftPt`, `Papers.arxiv_2507_07923.triRightPt`,
  `Papers.arxiv_2507_07923.sqDistReal_triLeftPt`,
  `Papers.arxiv_2507_07923.sqDistReal_triRightPt`,
  `Papers.arxiv_2507_07923.sum_weighted_sq_sub_eq`.

## Source correspondence

- `Pbt.tex` (Sections 1 and 2):
  - Equation `\label{Vr}`: `constrainedQuantizationError`, `IsConstrainedOptimalSet`.
  - Constrained quantization dimension and coefficients: `constrainedQuantizationLimit`,
    `tendsto_constrainedQuantizationError_atTop`, `HasConstrainedQuantizationDim`,
    `lowerConstrainedQuantizationCoeff`, `upperConstrainedQuantizationCoeff`,
    `hasConstrainedQuantizationDim_of_pos_coeffs`.
  - Remarks `\label{rem1}`, `\label{rem3}`:
    `Metric.voronoiCell`, `Metric.openVoronoiCell`, `VariationalAnalysis.canonicalVoronoiCell`,
    `IsConstrainedOptimalSet.measure_canonicalVoronoiCell_pos`,
    `not_exists_isConstrainedOptimalSet_of_ge`,
    `not_exists_isConstrainedOptimalSet_of_finite_support`.
  - Note `\label{note1}` and Equation `\label{eq890}`: `canonicalVectorError`,
    `pointSqDistToSet_eq_sqDist2D_of_mem_voronoiCell`,
    `distortionError_discrete_eq_canonicalVectorError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_07923

/-! ### 1. Planar coordinates and squared Euclidean distance -/

/-- Point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def mkPlane (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Definitional equation for `mkPlane`. -/
theorem mkPlane_def (x y : ℝ) :
    mkPlane x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] :=
  rfl

@[simp, grind =]
theorem mkPlane_ofLp_zero (x y : ℝ) : (mkPlane x y).ofLp 0 = x :=
  rfl

@[simp, grind =]
theorem mkPlane_ofLp_one (x y : ℝ) : (mkPlane x y).ofLp 1 = y :=
  rfl

@[simp, grind =]
theorem mkPlane_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    mkPlane x₁ y₁ = mkPlane x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) h,
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every point `p` in `EuclideanSpace ℝ (Fin 2)` equals `mkPlane (p.ofLp 0) (p.ofLp 1)`. -/
@[simp]
theorem mkPlane_ofLp (p : EuclideanSpace ℝ (Fin 2)) :
    mkPlane (p.ofLp 0) (p.ofLp 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Continuity of `mkPlane` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_mkPlane : Continuous (fun p : ℝ × ℝ ↦ mkPlane p.1 p.2) := by
  refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Canonical embedding of `x : ℝ` into the horizontal axis `(x, 0)` of `ℝ²`. -/
def toPlane (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane x 0

/-- Definitional equation for `toPlane`. -/
theorem toPlane_def (x : ℝ) : toPlane x = mkPlane x 0 :=
  rfl

@[simp, grind =]
theorem toPlane_ofLp_zero (x : ℝ) : (toPlane x).ofLp 0 = x :=
  rfl

@[simp, grind =]
theorem toPlane_ofLp_one (x : ℝ) : (toPlane x).ofLp 1 = 0 :=
  rfl

@[simp, grind =]
theorem toPlane_inj {x y : ℝ} : toPlane x = toPlane y ↔ x = y := by
  simp [toPlane_def]

/-- Injectivity of `toPlane`. -/
theorem toPlane_injective : Function.Injective toPlane :=
  fun _ _ h ↦ toPlane_inj.1 h

/-- Continuity of `toPlane`. -/
@[fun_prop]
theorem continuous_toPlane : Continuous toPlane :=
  continuous_mkPlane.comp (continuous_id.prodMk continuous_const)

/-- Measurability of `toPlane`. -/
@[fun_prop]
theorem measurable_toPlane : Measurable toPlane :=
  continuous_toPlane.measurable

/-- Rational-coordinate embedding `ℚ × ℚ → EuclideanSpace ℝ (Fin 2)`. -/
def ratMkPlane (p : ℚ × ℚ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (p.1 : ℝ) (p.2 : ℝ)

/-- Definitional equation for `ratMkPlane`. -/
theorem ratMkPlane_def (p : ℚ × ℚ) :
    ratMkPlane p = mkPlane (p.1 : ℝ) (p.2 : ℝ) :=
  rfl

/-- Injectivity of `ratMkPlane`. -/
theorem ratMkPlane_injective : Function.Injective ratMkPlane := by
  intro p q hpq
  simp only [ratMkPlane_def, mkPlane_eq_iff, Rat.cast_inj] at hpq
  ext <;> simp [hpq]

/-- Squared Euclidean distance `‖u - v‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def sqDist2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖u - v‖ ^ 2

/-- Definitional equation for `sqDist2D`. -/
theorem sqDist2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    sqDist2D u v = ‖u - v‖ ^ 2 :=
  rfl

/-- Coordinate expansion of `sqDist2D`. -/
theorem sqDist2D_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    sqDist2D u v = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
  rw [sqDist2D_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

@[simp, grind =]
theorem sqDist2D_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    sqDist2D (mkPlane x₁ y₁) (mkPlane x₂ y₂) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [sqDist2D_eq]
  simp

/-- Nonnegativity of `sqDist2D`. -/
theorem sqDist2D_nonneg (u v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ sqDist2D u v :=
  sq_nonneg _

/-- Symmetry of `sqDist2D`. -/
theorem sqDist2D_comm (u v : EuclideanSpace ℝ (Fin 2)) : sqDist2D u v = sqDist2D v u := by
  rw [sqDist2D_def, sqDist2D_def, norm_sub_rev]

/-- Vanishing characterization of `sqDist2D`. -/
@[simp, grind =]
theorem sqDist2D_eq_zero_iff {u v : EuclideanSpace ℝ (Fin 2)} :
    sqDist2D u v = 0 ↔ u = v := by
  simp [sqDist2D_def, sub_eq_zero]

/-- Squared Euclidean distance `ρ(x, v) = (x - v₁)^2 + v₂^2` between `x ∈ ℝ` and `v ∈ ℝ²`. -/
def sqDistReal (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sqDist2D (toPlane x) v

/-- Definitional equation for `sqDistReal`. -/
theorem sqDistReal_def (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    sqDistReal x v = sqDist2D (toPlane x) v :=
  rfl

/-- Coordinate expansion of `sqDistReal`. -/
theorem sqDistReal_eq (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    sqDistReal x v = (x - v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [sqDistReal_def, sqDist2D_eq]
  simp

@[simp, grind =]
theorem sqDistReal_mkPlane (x u v : ℝ) :
    sqDistReal x (mkPlane u v) = (x - u) ^ 2 + v ^ 2 := by
  rw [sqDistReal_eq]
  simp

/-- Nonnegativity of `sqDistReal`. -/
theorem sqDistReal_nonneg (x : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ sqDistReal x v :=
  sq_nonneg _

/-- Comparison of `dist` via `sqDist2D`. -/
theorem dist_le_iff_sqDist2D_le {x u v : EuclideanSpace ℝ (Fin 2)} :
    dist x u ≤ dist x v ↔ sqDist2D x u ≤ sqDist2D x v := by
  rw [sqDist2D_def, sqDist2D_def, ← dist_eq_norm, ← dist_eq_norm]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).symm

/-- Strict comparison of `dist` via `sqDist2D`. -/
theorem dist_lt_iff_sqDist2D_lt {x u v : EuclideanSpace ℝ (Fin 2)} :
    dist x u < dist x v ↔ sqDist2D x u < sqDist2D x v := by
  rw [sqDist2D_def, sqDist2D_def, ← dist_eq_norm, ← dist_eq_norm]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).symm

/-! ### 2. Constrained distortion error, quantization error, and Voronoi regions -/

/-- Infimum squared distance `inf_{b ∈ β} ‖x - b‖^2` from `x` to a subset `β ⊆ ℝ²`. -/
def pointSqDistToSet (x : EuclideanSpace ℝ (Fin 2)) (β : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {r : ℝ | ∃ b ∈ β, r = sqDist2D x b}

/-- Definitional equation for `pointSqDistToSet`. -/
theorem pointSqDistToSet_def (x : EuclideanSpace ℝ (Fin 2))
    (β : Set (EuclideanSpace ℝ (Fin 2))) :
    pointSqDistToSet x β = sInf {r : ℝ | ∃ b ∈ β, r = sqDist2D x b} :=
  rfl

/-- Nonnegativity of `pointSqDistToSet`. -/
theorem pointSqDistToSet_nonneg (x : EuclideanSpace ℝ (Fin 2))
    (β : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ pointSqDistToSet x β := by
  rw [pointSqDistToSet_def]
  exact Real.sInf_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ sqDist2D_nonneg _ _

/-- Upper bound on `pointSqDistToSet` from any element `b ∈ β`. -/
theorem pointSqDistToSet_le_of_mem {x b : EuclideanSpace ℝ (Fin 2)}
    {β : Set (EuclideanSpace ℝ (Fin 2))} (hb : b ∈ β) :
    pointSqDistToSet x β ≤ sqDist2D x b := by
  rw [pointSqDistToSet_def]
  exact csInf_le ⟨0, fun r ⟨_, _, hr⟩ ↦ hr ▸ sqDist2D_nonneg _ _⟩ ⟨b, hb, rfl⟩

/-- Lower bound on `pointSqDistToSet` for nonempty `β`. -/
theorem le_pointSqDistToSet {x : EuclideanSpace ℝ (Fin 2)}
    {β : Set (EuclideanSpace ℝ (Fin 2))} (hβ : β.Nonempty) {c : ℝ}
    (hc : ∀ b ∈ β, c ≤ sqDist2D x b) :
    c ≤ pointSqDistToSet x β := by
  rw [pointSqDistToSet_def]
  obtain ⟨b₀, hb₀⟩ := hβ
  exact le_csInf ⟨sqDist2D x b₀, b₀, hb₀, rfl⟩ fun r ⟨b, hb, hr⟩ ↦ hr ▸ hc b hb

/-- On a nonempty finite set `β`, `pointSqDistToSet x β` equals `β.inf' hβ (sqDist2D x)`. -/
@[simp, grind =]
theorem pointSqDistToSet_finset_eq_inf' (x : EuclideanSpace ℝ (Fin 2))
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : β.Nonempty) :
    pointSqDistToSet x (β : Set (EuclideanSpace ℝ (Fin 2))) = β.inf' hβ (sqDist2D x) := by
  refine le_antisymm ?_ (le_pointSqDistToSet hβ fun b hb ↦ Finset.inf'_le _ hb)
  obtain ⟨b₀, hb₀, hmin⟩ := β.exists_min_image (sqDist2D x) hβ
  exact (pointSqDistToSet_le_of_mem hb₀).trans (Finset.le_inf' hβ _ hmin)

/-- Continuity of `x ↦ pointSqDistToSet x β` for a nonempty finite set `β`. -/
@[fun_prop]
theorem continuous_pointSqDistToSet_finset {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ : β.Nonempty) :
    Continuous (fun x ↦ pointSqDistToSet x (β : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  induction β using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hβ)
  | @insert b s _ ih =>
    have hb_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ sqDist2D x b) := by
      simp_rw [sqDist2D_def]
      exact (continuous_id.sub continuous_const).norm.pow 2
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have heq : (fun x ↦ pointSqDistToSet x
          ((insert b (∅ : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) :
            Set (EuclideanSpace ℝ (Fin 2)))) = fun x ↦ sqDist2D x b := by
        ext x
        have hsing : ((insert b (∅ : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) :
            Set (EuclideanSpace ℝ (Fin 2))) =
            (({b} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := rfl
        rw [hsing, pointSqDistToSet_finset_eq_inf' _ (Finset.singleton_nonempty b),
          Finset.inf'_singleton]
      rw [heq]
      exact hb_cont
    · have heq : (fun x ↦ pointSqDistToSet x
          ((insert b s : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))) =
          fun x ↦ min (sqDist2D x b)
            (pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))) := by
        ext x
        rw [pointSqDistToSet_finset_eq_inf' _ ⟨b, Finset.mem_insert_self b s⟩,
          pointSqDistToSet_finset_eq_inf' _ hs, Finset.inf'_insert]
      rw [heq]
      exact hb_cont.min (ih hs)

/-- Measurability of `x ↦ pointSqDistToSet x β` for a nonempty finite set `β`. -/
@[fun_prop]
theorem measurable_pointSqDistToSet_finset {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ : β.Nonempty) :
    Measurable (fun x ↦ pointSqDistToSet x (β : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (continuous_pointSqDistToSet_finset hβ).measurable

/-- Distortion error `Q(μ; β) = ∫ x, min_{b ∈ β} ‖x - b‖^2 dμ(x)`. -/
def distortionError (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (β : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x, pointSqDistToSet x β ∂μ

/-- Definitional equation for `distortionError`. -/
theorem distortionError_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (β : Set (EuclideanSpace ℝ (Fin 2))) :
    distortionError μ β = ∫ x, pointSqDistToSet x β ∂μ :=
  rfl

/-- Nonnegativity of `distortionError`. -/
theorem distortionError_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (β : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ distortionError μ β :=
  integral_nonneg fun x ↦ pointSqDistToSet_nonneg x β

/-- Pushforward formula for `distortionError` along `toPlane`. -/
theorem distortionError_map_toPlane (μℝ : Measure ℝ)
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : β.Nonempty) :
    distortionError (μℝ.map toPlane) (β : Set (EuclideanSpace ℝ (Fin 2))) =
      ∫ x, pointSqDistToSet (toPlane x) (β : Set (EuclideanSpace ℝ (Fin 2))) ∂μℝ := by
  rw [distortionError_def]
  exact integral_map measurable_toPlane.aemeasurable
    (measurable_pointSqDistToSet_finset hβ).aestronglyMeasurable

/-- Integrability of `pointSqDistToSet · s` when `μ` is finite with finite second moment. -/
theorem integrable_pointSqDistToSet_finset {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    {s : Finset (EuclideanSpace ℝ (Fin 2))} (hs : s.Nonempty) :
    Integrable (fun x ↦ pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))) μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))) μ :=
    (measurable_pointSqDistToSet_finset hs).aestronglyMeasurable
  obtain ⟨b₀, hb₀⟩ := hs
  refine ((hμ.const_mul 2).add (integrable_const (2 * ‖b₀‖ ^ 2))).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (pointSqDistToSet_nonneg _ _)]
  have htri : ‖x - b₀‖ ≤ ‖x‖ + ‖b₀‖ := norm_sub_le x b₀
  calc pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))
      ≤ sqDist2D x b₀ := pointSqDistToSet_le_of_mem hb₀
    _ = ‖x - b₀‖ ^ 2 := rfl
    _ ≤ (‖x‖ + ‖b₀‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - b₀), norm_nonneg x, norm_nonneg b₀]) htri
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖b₀‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖b₀‖)]

/-- Monotonicity of `distortionError` under inclusion of nonempty finite codebooks. -/
theorem distortionError_mono {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {β₁ β₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hβ₁ : β₁.Nonempty) (hsub : β₁ ⊆ β₂)
    (hint : Integrable (fun x ↦ pointSqDistToSet x (β₁ : Set (EuclideanSpace ℝ (Fin 2)))) μ) :
    distortionError μ (β₂ : Set (EuclideanSpace ℝ (Fin 2))) ≤
      distortionError μ (β₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hβ₂ : β₂.Nonempty := hβ₁.mono hsub
  have hint₂ : Integrable
      (fun x ↦ pointSqDistToSet x (β₂ : Set (EuclideanSpace ℝ (Fin 2)))) μ := by
    refine hint.mono' (measurable_pointSqDistToSet_finset hβ₂).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pointSqDistToSet_nonneg _ _)]
    obtain ⟨b, hb, hmin⟩ := β₁.exists_min_image (sqDist2D x) hβ₁
    have h1 : pointSqDistToSet x (β₁ : Set (EuclideanSpace ℝ (Fin 2))) = sqDist2D x b :=
      le_antisymm (pointSqDistToSet_le_of_mem hb) (le_pointSqDistToSet hβ₁ hmin)
    exact (pointSqDistToSet_le_of_mem (hsub hb)).trans_eq h1.symm
  refine integral_mono hint₂ hint fun x ↦ ?_
  obtain ⟨b, hb, hmin⟩ := β₁.exists_min_image (sqDist2D x) hβ₁
  have h1 : pointSqDistToSet x (β₁ : Set (EuclideanSpace ℝ (Fin 2))) = sqDist2D x b :=
    le_antisymm (pointSqDistToSet_le_of_mem hb) (le_pointSqDistToSet hβ₁ hmin)
  exact (pointSqDistToSet_le_of_mem (hsub hb)).trans_eq h1.symm

/-- `n`th constrained quantization error `Q_n(μ; R)` for `μ` with respect to constraint `R`. -/
def constrainedQuantizationError (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : ℝ :=
  sInf {q : ℝ | ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
    (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R ∧ 1 ≤ β.card ∧ β.card ≤ n ∧
      q = distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2)))}

/-- Definitional equation for `constrainedQuantizationError`. -/
theorem constrainedQuantizationError_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    constrainedQuantizationError μ R n =
      sInf {q : ℝ | ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
        (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R ∧ 1 ≤ β.card ∧ β.card ≤ n ∧
          q = distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2)))} :=
  rfl

/-- Nonnegativity of `constrainedQuantizationError`. -/
theorem constrainedQuantizationError_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    0 ≤ constrainedQuantizationError μ R n := by
  rw [constrainedQuantizationError_def]
  exact Real.sInf_nonneg fun q ⟨_, _, _, _, hq⟩ ↦ hq ▸ distortionError_nonneg _ _

/-- Upper bound on `constrainedQuantizationError` from an admissible codebook `β`. -/
theorem constrainedQuantizationError_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R) (h1 : 1 ≤ β.card) (hn : β.card ≤ n) :
    constrainedQuantizationError μ R n ≤
      distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [constrainedQuantizationError_def]
  exact csInf_le ⟨0, fun q ⟨_, _, _, _, hq⟩ ↦ hq ▸ distortionError_nonneg _ _⟩
    ⟨β, hsub, h1, hn, rfl⟩

/-- Lower bound on `constrainedQuantizationError` when at least one admissible codebook exists. -/
theorem le_constrainedQuantizationError {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} (hR : R.Nonempty) (hn : 1 ≤ n) {c : ℝ}
    (hc : ∀ β : Finset (EuclideanSpace ℝ (Fin 2)),
      (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R → 1 ≤ β.card → β.card ≤ n →
        c ≤ distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2)))) :
    c ≤ constrainedQuantizationError μ R n := by
  rw [constrainedQuantizationError_def]
  obtain ⟨r₀, hr₀⟩ := hR
  refine le_csInf ⟨distortionError μ ({r₀} : Finset (EuclideanSpace ℝ (Fin 2))),
    {r₀}, by simpa using hr₀, by simp, by simpa using hn, rfl⟩ ?_
  rintro q ⟨β, hsub, h1, hle, rfl⟩
  exact hc β hsub h1 hle

/-- Antitonicity of `constrainedQuantizationError` in `n` (for `1 ≤ m ≤ n` and `R.Nonempty`). -/
theorem constrainedQuantizationError_antitone {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} (hR : R.Nonempty) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    constrainedQuantizationError μ R n ≤ constrainedQuantizationError μ R m := by
  refine le_constrainedQuantizationError hR hm fun β hsub h1 hle ↦ ?_
  exact constrainedQuantizationError_le hsub h1 (hle.trans hmn)

/-- Bridge between unconstrained `constrainedQuantizationError μ Set.univ n` and
`TauCeti.wassersteinQuantizationError 2 n μ` for any probability measure `μ` with finite second
moment. -/
theorem constrainedQuantizationError_univ_eq_wassersteinQuantizationError
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) {n : ℕ} (hn : 1 ≤ n) :
    constrainedQuantizationError μ Set.univ n =
      (TauCeti.wassersteinQuantizationError 2 n μ).toReal ^ 2 := by
  have hq : TauCeti.wassersteinQuantizationError 2 n μ =
      ⨅ (s : Finset (EuclideanSpace ℝ (Fin 2))) (_ : s.Nonempty) (_ : s.card ≤ n),
        eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ :=
    TauCeti.wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist measurable_edist 2 n
  have hterm : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.Nonempty →
      eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ =
        ENNReal.ofReal (Real.sqrt (distortionError μ (s : Set (EuclideanSpace ℝ (Fin 2))))) := by
    intro s hs
    have hmeas : AEMeasurable
        (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) μ :=
      Metric.continuous_infEDist.measurable.aemeasurable
    have hrpow : eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ ^
        (2 : ℝ) =
        ∫⁻ x, Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 : ℝ) ∂μ :=
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hmeas
    have hfin_int : Integrable
        (fun x ↦ pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))) μ :=
      integrable_pointSqDistToSet_finset hμ hs
    have hae_eq : (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2))) ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext x
      obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun y ↦ dist x y) hs
      have hinf_dist : Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2))) =
          ENNReal.ofReal (dist x b) := by
        refine le_antisymm ?_ (Metric.le_infEDist.2 fun y hy ↦ ?_)
        · exact (Metric.infEDist_le_edist_of_mem hb).trans_eq (edist_dist x b)
        · exact (edist_dist x y).symm ▸ ENNReal.ofReal_le_ofReal (hmin y hy)
      have hpt : pointSqDistToSet x (s : Set (EuclideanSpace ℝ (Fin 2))) = dist x b ^ 2 := by
        refine le_antisymm ?_ (le_pointSqDistToSet hs fun y hy ↦ ?_)
        · exact (pointSqDistToSet_le_of_mem hb).trans_eq (by rw [sqDist2D_def, ← dist_eq_norm])
        · rw [sqDist2D_def, ← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg (hmin y hy) 2
      rw [hinf_dist, hpt, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg 2]
    have hnonneg : 0 ≤ distortionError μ (s : Set (EuclideanSpace ℝ (Fin 2))) :=
      distortionError_nonneg _ _
    have hsq_eq : eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ ^
        (2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (distortionError μ (s : Set (EuclideanSpace ℝ (Fin 2))))) ^
          (2 : ℝ) := by
      rw [hrpow, hae_eq, ← ofReal_integral_eq_lintegral_ofReal hfin_int
        (ae_of_all _ fun x ↦ pointSqDistToSet_nonneg _ _), ← distortionError_def]
      simp only [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
        Real.sq_sqrt hnonneg]
    exact le_antisymm
      ((ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq_eq.le)
      ((ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq_eq.ge)
  have hterm_sq : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.Nonempty →
      (eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ).toReal ^ 2 =
        distortionError μ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro s hs
    rw [hterm s hs, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (distortionError_nonneg _ _)]
  have hle2 : (TauCeti.wassersteinQuantizationError 2 n μ).toReal ^ 2 ≤
      constrainedQuantizationError μ Set.univ n := by
    refine le_constrainedQuantizationError ⟨0, mem_univ _⟩ hn
      (c := (TauCeti.wassersteinQuantizationError 2 n μ).toReal ^ 2) fun s _ hs1 hsn ↦ ?_
    have hs : s.Nonempty := Finset.card_pos.1 (by omega)
    rw [← hterm_sq s hs]
    have hle : TauCeti.wassersteinQuantizationError 2 n μ ≤
        eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ := by
      rw [hq]
      exact iInf₂_le_of_le s hs (iInf_le _ hsn)
    have hne : eLpNorm (fun x ↦ Metric.infEDist x (s : Set (EuclideanSpace ℝ (Fin 2)))) 2 μ ≠
        ⊤ := by
      rw [hterm s hs]
      exact ENNReal.ofReal_ne_top
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hne hle) 2
  have hle1 : constrainedQuantizationError μ Set.univ n ≤
      (TauCeti.wassersteinQuantizationError 2 n μ).toReal ^ 2 := by
    have hne_w : TauCeti.wassersteinQuantizationError 2 n μ ≠ ⊤ := by
      have hle_top : TauCeti.wassersteinQuantizationError 2 n μ ≤
          eLpNorm (fun x ↦ Metric.infEDist x (({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _) :
            Set (EuclideanSpace ℝ (Fin 2)))) 2 μ := by
        rw [hq]
        exact iInf₂_le_of_le ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset (EuclideanSpace ℝ (Fin 2)))
          (Finset.singleton_nonempty 0) (iInf_le _ (by simpa using hn))
      refine ne_top_of_le_ne_top ?_ hle_top
      rw [hterm _ (Finset.singleton_nonempty 0)]
      exact ENNReal.ofReal_ne_top
    have hsqrt_le : Real.sqrt (constrainedQuantizationError μ Set.univ n) ≤
        (TauCeti.wassersteinQuantizationError 2 n μ).toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hne_w).1 ?_
      rw [hq]
      refine le_iInf fun s ↦ le_iInf fun hs ↦ le_iInf fun hsn ↦ ?_
      rw [hterm s hs]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
        (constrainedQuantizationError_le (subset_univ _) (Finset.card_pos.2 hs) hsn))
    calc constrainedQuantizationError μ Set.univ n
        = Real.sqrt (constrainedQuantizationError μ Set.univ n) ^ 2 :=
          (Real.sq_sqrt (constrainedQuantizationError_nonneg _ _ _)).symm
      _ ≤ (TauCeti.wassersteinQuantizationError 2 n μ).toReal ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  exact le_antisymm hle1 hle2

/-! ### 3. Voronoi regions, Voronoi partitions, and optimal sets -/

/-- Characterization of `Metric.voronoiCell` on `ℝ²` in terms of `sqDist2D`. -/
theorem mem_voronoiCell_iff_sqDist2D {β : Set (EuclideanSpace ℝ (Fin 2))}
    {b x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.voronoiCell β b ↔ ∀ d ∈ β, sqDist2D x b ≤ sqDist2D x d := by
  simp [Metric.mem_voronoiCell_iff, dist_le_iff_sqDist2D_le]

/-- Characterization of `Metric.openVoronoiCell` on `ℝ²` in terms of `sqDist2D`. -/
theorem mem_openVoronoiCell_iff_sqDist2D {β : Set (EuclideanSpace ℝ (Fin 2))}
    {b x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.openVoronoiCell β b ↔ ∀ d ∈ β, d ≠ b → sqDist2D x b < sqDist2D x d := by
  simp [Metric.mem_openVoronoiCell_iff, dist_lt_iff_sqDist2D_lt]

/-- When `bs : Fin m → ℝ²` is injective, the open Voronoi cell of `bs i` is contained in
`VariationalAnalysis.canonicalVoronoiCell Set.univ bs i`. -/
theorem openVoronoiCell_subset_canonicalVoronoiCell {m : ℕ}
    {bs : Fin m → EuclideanSpace ℝ (Fin 2)} (hbs : Function.Injective bs) (i : Fin m) :
    Metric.openVoronoiCell (Set.range bs) (bs i) ⊆
      VariationalAnalysis.canonicalVoronoiCell Set.univ bs i := by
  intro x hx
  refine VariationalAnalysis.mem_canonicalVoronoiCell_iff.2
    ⟨Set.mem_univ x, Metric.openVoronoiCell_subset_voronoiCell _ _ hx, fun j hji hxj ↦ ?_⟩
  have hlt : dist x (bs i) < dist x (bs j) :=
    Metric.mem_openVoronoiCell_iff.1 hx (bs j) ⟨j, rfl⟩ (fun heq ↦ Fin.ne_of_lt hji (hbs heq))
  have hle : dist x (bs j) ≤ dist x (bs i) :=
    Metric.mem_voronoiCell_iff.1 hxj (bs i) ⟨i, rfl⟩
  linarith

/-- If a generator `b ∈ β` (`2 ≤ β.card`) has `μ (Metric.openVoronoiCell β b) = 0`, then removing
`b` does not change `distortionError μ β`. -/
theorem distortionError_erase_eq_of_measure_openVoronoiCell_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hβ2 : 2 ≤ β.card) {b : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ β)
    (hzero : μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b) = 0) :
    distortionError μ ((β.erase b : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hβ_ne : β.Nonempty := ⟨b, hb⟩
  have hβe_ne : (β.erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
    omega
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, x ∉ Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b :=
    ae_iff.2 (by simp only [not_not, Set.ofPred_mem_eq]; exact hzero)
  filter_upwards [hae] with x hx
  obtain ⟨d, hd, hmin⟩ := (β.erase b).exists_min_image (sqDist2D x) hβe_ne
  have h1 : pointSqDistToSet x ((β.erase b : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
      sqDist2D x d := le_antisymm (pointSqDistToSet_le_of_mem hd) (le_pointSqDistToSet hβe_ne hmin)
  rw [h1]
  refine le_antisymm (le_pointSqDistToSet hβ_ne fun c hc ↦ ?_)
    (pointSqDistToSet_le_of_mem (Finset.erase_subset b β hd))
  by_cases hcb : c = b
  · subst hcb
    simp only [mem_openVoronoiCell_iff_sqDist2D, not_forall, not_lt] at hx
    obtain ⟨c', hc', hne, hle⟩ := hx
    exact (hmin c' (Finset.mem_erase.2 ⟨hne, hc'⟩)).trans hle
  · exact hmin c (Finset.mem_erase.2 ⟨hcb, hc⟩)

/-- Constrained optimal set of `n`-points: `β ⊆ R`, `β.card = n` (`1 ≤ n`), `Q(μ; β) = Q_n(μ; R)`,
and every generator `b ∈ β` has a positive-measure open Voronoi cell (equivalently, no generator is
redundant). -/
def IsConstrainedOptimalSet (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R ∧ 1 ≤ n ∧ β.card = n ∧
    distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) = constrainedQuantizationError μ R n ∧
    ∀ b ∈ β, 0 < μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b)

/-- Definitional equation for `IsConstrainedOptimalSet`. -/
theorem isConstrainedOptimalSet_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet μ R n β =
      ((β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R ∧ 1 ≤ n ∧ β.card = n ∧
        distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) =
          constrainedQuantizationError μ R n ∧
        ∀ b ∈ β, 0 < μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b)) :=
  rfl

/-- Characterization of `IsConstrainedOptimalSet`. -/
@[simp, grind =]
theorem isConstrainedOptimalSet_iff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (β : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet μ R n β ↔
      (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R ∧ 1 ≤ n ∧ β.card = n ∧
        distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) =
          constrainedQuantizationError μ R n ∧
        ∀ b ∈ β, 0 < μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b) :=
  Iff.rfl

/-- Every cell in the canonical Voronoi partition of a constrained optimal `n`-point set has
strictly positive `μ`-measure. -/
theorem IsConstrainedOptimalSet.measure_canonicalVoronoiCell_pos
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {R : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hopt : IsConstrainedOptimalSet μ R n β)
    {bs : Fin n → EuclideanSpace ℝ (Fin 2)} (hbs_inj : Function.Injective bs)
    (hbs_range : Set.range bs = (β : Set (EuclideanSpace ℝ (Fin 2)))) (i : Fin n) :
    0 < μ (VariationalAnalysis.canonicalVoronoiCell Set.univ bs i) := by
  have hmem : bs i ∈ β := by
    rw [← Finset.mem_coe, ← hbs_range]
    exact ⟨i, rfl⟩
  have hsub : Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) (bs i) ⊆
      VariationalAnalysis.canonicalVoronoiCell Set.univ bs i := by
    rw [← hbs_range]
    exact openVoronoiCell_subset_canonicalVoronoiCell hbs_inj i
  exact (hopt.2.2.2.2 (bs i) hmem).trans_le (measure_mono hsub)

/-- For `n = 1` on a probability measure `μ`, any singleton `{b} ⊆ R` achieving
`distortionError μ {b} = constrainedQuantizationError μ R 1` is a constrained optimal `1`-point
set. -/
theorem isConstrainedOptimalSet_singleton {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] {R : Set (EuclideanSpace ℝ (Fin 2))}
    {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ R)
    (hq : distortionError μ ({b} : Finset (EuclideanSpace ℝ (Fin 2))) =
      constrainedQuantizationError μ R 1) :
    IsConstrainedOptimalSet μ R 1 ({b} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨by simpa using hb, le_rfl, Finset.card_singleton b, hq, fun d hd ↦ ?_⟩
  rw [Finset.mem_singleton.1 hd, Finset.coe_singleton, Metric.openVoronoiCell_singleton_self,
    measure_univ]
  exact zero_lt_one

/-- For `2 ≤ n`, if `Q_n(μ; R) < Q_{n-1}(μ; R)`, then any codebook `β ⊆ R` with
`1 ≤ β.card ≤ n` and `distortionError μ β = Q_n(μ; R)` is automatically a constrained optimal
`n`-point set. -/
theorem isConstrainedOptimalSet_of_lt_prev {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} (hn : 2 ≤ n)
    (hlt : constrainedQuantizationError μ R n < constrainedQuantizationError μ R (n - 1))
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R)
    (h1 : 1 ≤ β.card) (hle : β.card ≤ n)
    (hq : distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) =
      constrainedQuantizationError μ R n) :
    IsConstrainedOptimalSet μ R n β := by
  have hcard : β.card = n := by
    by_contra hne
    have hle' : β.card ≤ n - 1 := by omega
    have hge : constrainedQuantizationError μ R (n - 1) ≤
        distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) :=
      constrainedQuantizationError_le hsub h1 hle'
    linarith
  refine ⟨hsub, by omega, hcard, hq, fun b hb ↦ ?_⟩
  by_contra hnot
  have hzero : μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b) = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hnot)
  have heq := distortionError_erase_eq_of_measure_openVoronoiCell_eq_zero
    (by omega) hb hzero
  have hge : constrainedQuantizationError μ R (n - 1) ≤
      distortionError μ ((β.erase b : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine constrainedQuantizationError_le
      (Set.Subset.trans (Finset.coe_subset.2 (Finset.erase_subset b β)) hsub) ?_ ?_
    · rw [Finset.card_erase_of_mem hb, hcard]
      omega
    · rw [Finset.card_erase_of_mem hb, hcard]
  linarith

/-- Monotonicity of non-existence: if no `n`-element subset of `R` gives every generator positive
open Voronoi measure, then no constrained optimal `k`-point set exists for any `k ≥ n`. -/
theorem not_exists_isConstrainedOptimalSet_of_ge {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hno : ∀ β : Finset (EuclideanSpace ℝ (Fin 2)),
      (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R → n ≤ β.card →
        ∃ b ∈ β, μ (Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b) = 0)
    {k : ℕ} (hnk : n ≤ k) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)), IsConstrainedOptimalSet μ R k β := by
  rintro ⟨β, hsub, _, hcard, _, hess⟩
  obtain ⟨b, hb, hzero⟩ := hno β hsub (hnk.trans_eq hcard.symm)
  exact (hess b hb).ne' hzero

/-- Pigeonhole non-existence for finite-support measures: if `μ` is supported on a finite set
`S` of cardinality `< n`, then no constrained optimal `n`-point set exists. -/
theorem not_exists_isConstrainedOptimalSet_of_finite_support
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {R : Set (EuclideanSpace ℝ (Fin 2))}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hsupp : μ (S : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0)
    {n : ℕ} (hSn : S.card < n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)), IsConstrainedOptimalSet μ R n β := by
  classical
  rintro ⟨β, _, _, hcard, _, hess⟩
  have hinj : ∀ b ∈ β, ∃ x ∈ S,
      x ∈ Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b := by
    intro b hb
    by_contra hnone
    push Not at hnone
    have hsub : Metric.openVoronoiCell (β : Set (EuclideanSpace ℝ (Fin 2))) b ⊆
        (S : Set (EuclideanSpace ℝ (Fin 2)))ᶜ :=
      fun x hx hxS ↦ hnone x hxS hx
    exact (hess b hb).ne' (measure_mono_null hsub hsupp)
  choose f hfS hfV using hinj
  have hcard_le : β.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun b ↦ if hb : b ∈ β then f b hb else 0)
      (fun b hb ↦ ?_) fun b₁ hb₁ b₂ hb₂ heq ↦ ?_
    · have hb' : b ∈ β := hb
      dsimp only
      rw [dite_eq_left hb']
      exact hfS b hb'
    · have hb₁' : b₁ ∈ β := hb₁
      have hb₂' : b₂ ∈ β := hb₂
      dsimp only at heq
      rw [dite_eq_left hb₁', dite_eq_left hb₂'] at heq
      by_contra hne
      have h1 := Metric.mem_openVoronoiCell_iff.1 (hfV b₁ hb₁') b₂ hb₂' (Ne.symm hne)
      have h2 := Metric.mem_openVoronoiCell_iff.1 (hfV b₂ hb₂') b₁ hb₁' hne
      rw [heq] at h1
      linarith
  omega

/-! ### 4. Constrained quantization dimension and coefficients -/

/-- Limiting constrained quantization error `Q_∞(μ; R) = liminf_{n → ∞} Q_n(μ; R)`. -/
def constrainedQuantizationLimit (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  liminf (fun n : ℕ ↦ constrainedQuantizationError μ R n) atTop

/-- Definitional equation for `constrainedQuantizationLimit`. -/
theorem constrainedQuantizationLimit_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) :
    constrainedQuantizationLimit μ R =
      liminf (fun n : ℕ ↦ constrainedQuantizationError μ R n) atTop :=
  rfl

/-- For any nonempty constraint `R`, the sequence `n ↦ Q_n(μ; R)` is antitone on `[1, ∞)` and
bounded below by `0`, hence converges to `constrainedQuantizationLimit μ R`. -/
theorem tendsto_constrainedQuantizationError_atTop {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {R : Set (EuclideanSpace ℝ (Fin 2))} (hR : R.Nonempty) :
    Tendsto (fun n : ℕ ↦ constrainedQuantizationError μ R n) atTop
      (𝓝 (constrainedQuantizationLimit μ R)) := by
  have hanti : Antitone (fun k : ℕ ↦ constrainedQuantizationError μ R (k + 1)) := fun a b hab ↦
    constrainedQuantizationError_antitone hR (by omega) (by omega)
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ constrainedQuantizationError μ R (k + 1))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact constrainedQuantizationError_nonneg μ R (k + 1)⟩
  have hshift : Tendsto (fun k : ℕ ↦ constrainedQuantizationError μ R (k + 1)) atTop
      (𝓝 (⨅ k : ℕ, constrainedQuantizationError μ R (k + 1))) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend : Tendsto (fun n : ℕ ↦ constrainedQuantizationError μ R n) atTop
      (𝓝 (⨅ k : ℕ, constrainedQuantizationError μ R (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).1 hshift
  have hlim : constrainedQuantizationLimit μ R =
      ⨅ k : ℕ, constrainedQuantizationError μ R (k + 1) := by
    rw [constrainedQuantizationLimit_def]
    exact htend.liminf_eq
  rwa [hlim]

/-- Constrained quantization dimension `D(μ; R) = d`, requiring `R.Nonempty`, strict decrease of
`Q_n(μ; R)` on `n ≥ 1` (preventing degenerate `Q_n = Q_∞` division/logarithm defaults), and
`lim_{n → ∞} 2 * log n / (-log (Q_n(μ; R) - Q_∞(μ; R))) = d`. -/
def HasConstrainedQuantizationDim (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : Prop :=
  R.Nonempty ∧
  StrictAntiOn (constrainedQuantizationError μ R) (Set.Ici 1) ∧
  Tendsto (fun n : ℕ ↦
    2 * Real.log (n : ℝ) /
      (-Real.log (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)))
    atTop (𝓝 d)

/-- Definitional equation for `HasConstrainedQuantizationDim`. -/
theorem hasConstrainedQuantizationDim_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    HasConstrainedQuantizationDim μ R d =
      (R.Nonempty ∧
        StrictAntiOn (constrainedQuantizationError μ R) (Set.Ici 1) ∧
        Tendsto (fun n : ℕ ↦
          2 * Real.log (n : ℝ) /
            (-Real.log (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)))
          atTop (𝓝 d)) :=
  rfl

/-- Characterization of `HasConstrainedQuantizationDim`. -/
@[simp, grind =]
theorem hasConstrainedQuantizationDim_iff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (d : ℝ) :
    HasConstrainedQuantizationDim μ R d ↔
      R.Nonempty ∧
        StrictAntiOn (constrainedQuantizationError μ R) (Set.Ici 1) ∧
        Tendsto (fun n : ℕ ↦
          2 * Real.log (n : ℝ) /
            (-Real.log (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)))
          atTop (𝓝 d) :=
  Iff.rfl

/-- `κ`-dimensional lower constrained quantization coefficient in `ℝ≥0∞`,
`liminf_{n → ∞} ENNReal.ofReal (n^{2/κ} (Q_n(μ; R) - Q_∞(μ; R)))`. -/
def lowerConstrainedQuantizationCoeff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (2 / κ) *
    (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R))) atTop

/-- Definitional equation for `lowerConstrainedQuantizationCoeff`. -/
theorem lowerConstrainedQuantizationCoeff_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) :
    lowerConstrainedQuantizationCoeff μ R κ =
      liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (2 / κ) *
        (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R))) atTop :=
  rfl

/-- `κ`-dimensional upper constrained quantization coefficient in `ℝ≥0∞`,
`limsup_{n → ∞} ENNReal.ofReal (n^{2/κ} (Q_n(μ; R) - Q_∞(μ; R)))`. -/
def upperConstrainedQuantizationCoeff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (2 / κ) *
    (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R))) atTop

/-- Definitional equation for `upperConstrainedQuantizationCoeff`. -/
theorem upperConstrainedQuantizationCoeff_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (R : Set (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) :
    upperConstrainedQuantizationCoeff μ R κ =
      limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (2 / κ) *
        (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R))) atTop :=
  rfl

/-- If `R.Nonempty`, `Q_n(μ; R)` is strictly decreasing on `n ≥ 1`, and for `κ > 0` the
`κ`-dimensional lower and upper constrained quantization coefficients are strictly positive and
finite (`0 < lowerConstrainedQuantizationCoeff μ R κ` and
`upperConstrainedQuantizationCoeff μ R κ < ⊤`), then the constrained quantization dimension exists
and equals `κ`. -/
theorem hasConstrainedQuantizationDim_of_pos_coeffs
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {R : Set (EuclideanSpace ℝ (Fin 2))} {κ : ℝ}
    (hR : R.Nonempty) (hanti : StrictAntiOn (constrainedQuantizationError μ R) (Set.Ici 1))
    (hκ : 0 < κ) (hlo : 0 < lowerConstrainedQuantizationCoeff μ R κ)
    (hhi : upperConstrainedQuantizationCoeff μ R κ < ⊤) :
    HasConstrainedQuantizationDim μ R κ := by
  refine ⟨hR, hanti, ?_⟩
  set f : ℕ → ℝ := fun n ↦
    (n : ℝ) ^ (2 / κ) * (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)
  have hq_ge : ∀ n : ℕ, 1 ≤ n →
      constrainedQuantizationLimit μ R ≤ constrainedQuantizationError μ R n := fun n hn ↦
    le_of_tendsto (tendsto_constrainedQuantizationError_atTop hR)
      (by filter_upwards [eventually_ge_atTop n] with m hm
          exact constrainedQuantizationError_antitone hR hn hm)
  have hf_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ f n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sub_nonneg.2 (hq_ge n hn))
  obtain ⟨cE, hcE_pos, hcE_lt⟩ := exists_between hlo
  have hcE_ne : cE ≠ ⊤ := ne_top_of_lt (hcE_lt.trans_le le_top)
  have hc_pos : 0 < cE.toReal := ENNReal.toReal_pos hcE_pos.ne' hcE_ne
  obtain ⟨CE, hCE_gt, hCE_lt⟩ := exists_between hhi
  have hCE_ne : CE ≠ ⊤ := hCE_lt.ne
  have hev_lo : ∀ᶠ n : ℕ in atTop, cE < ENNReal.ofReal (f n) :=
    eventually_lt_of_lt_liminf hcE_lt
  have hev_hi : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (f n) < CE :=
    eventually_lt_of_limsup_lt hCE_gt
  have hbound : ∀ᶠ n : ℕ in atTop, cE.toReal ≤ f n ∧ f n ≤ CE.toReal := by
    filter_upwards [hf_nonneg, hev_lo, hev_hi] with n hnn h1 h2
    refine ⟨?_, ?_⟩
    · have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
      rwa [ENNReal.toReal_ofReal hnn] at hle
    · have hle := ENNReal.toReal_mono hCE_ne h2.le
      rwa [ENNReal.toReal_ofReal hnn] at hle
  have hlog_tendsto : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquot : Tendsto (fun n : ℕ ↦ Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hlog_bd : ∀ᶠ n : ℕ in atTop,
        Real.log cE.toReal ≤ Real.log (f n) ∧ Real.log (f n) ≤ Real.log CE.toReal := by
      filter_upwards [hbound] with n ⟨hn1, hn2⟩
      exact ⟨Real.log_le_log hc_pos hn1, Real.log_le_log (hc_pos.trans_le hn1) hn2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := Real.log cE.toReal)).div_atTop hlog_tendsto)
      ((tendsto_const_nhds (x := Real.log CE.toReal)).div_atTop hlog_tendsto) ?_ ?_
    · filter_upwards [hlog_bd, hlog_tendsto.eventually_gt_atTop 0] with n ⟨h1, _⟩ hn_pos
      exact div_le_div_of_nonneg_right h1 hn_pos.le
    · filter_upwards [hlog_bd, hlog_tendsto.eventually_gt_atTop 0] with n ⟨_, h2⟩ hn_pos
      exact div_le_div_of_nonneg_right h2 hn_pos.le
  have hmain : ∀ᶠ n : ℕ in atTop,
      2 * Real.log (n : ℝ) /
        (-Real.log (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)) =
      2 / (2 / κ - Real.log (f n) / Real.log (n : ℝ)) := by
    filter_upwards [hbound, eventually_ge_atTop 2] with n ⟨hn1, _⟩ hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 / κ) := Real.rpow_pos_of_pos hn_pos _
    have hdiff_pos : 0 < constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R :=
      pos_of_mul_pos_right (hc_pos.trans_le hn1) hpow_pos.le
    change 2 * Real.log (n : ℝ) /
        (-Real.log (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)) =
      2 / (2 / κ - Real.log ((n : ℝ) ^ (2 / κ) *
        (constrainedQuantizationError μ R n - constrainedQuantizationLimit μ R)) / Real.log (n : ℝ))
    rw [Real.log_mul hpow_pos.ne' hdiff_pos.ne', Real.log_rpow hn_pos]
    by_cases hld : Real.log (constrainedQuantizationError μ R n -
        constrainedQuantizationLimit μ R) = 0
    · simp [hld, hlogn_ne]
    · field_simp [hlogn_ne, hld]
      ring
  refine Tendsto.congr' (Filter.EventuallyEq.symm hmain) ?_
  have hden : Tendsto (fun n : ℕ ↦ 2 / κ - Real.log (f n) / Real.log (n : ℝ)) atTop
      (𝓝 (2 / κ - 0)) :=
    tendsto_const_nhds.sub hquot
  have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden (by simpa using hκ.ne')
  have hlim : (2 : ℝ) / (2 / κ - 0) = κ := by simp
  rwa [hlim] at hdiv

/-! ### 5. Canonical vector formula (Note `\label{note1}`, Equation `\label{eq890}`) -/

/-- Prefix sum of block lengths before index `i`. -/
def blockPrefix {K : ℕ} (len : Fin K → ℕ) (i : Fin K) : ℕ :=
  ∑ k : Fin K, if k < i then len k else 0

/-- Canonical vector distortion sum for a finite discrete distribution supported on `r : Fin N → ℝ`
with probability vector `p : Fin N → ℝ` and two affine constraint lines `y = m₁ x + c₁` and
`y = m₂ x + c₂`. -/
def canonicalVectorError {N ℓ m : ℕ} (r : Fin N → ℝ) (p : Fin N → ℝ)
    (m₁ c₁ m₂ c₂ : ℝ) (b₁ : Fin ℓ → ℝ) (b₂ : Fin m → ℝ)
    (n₁ : Fin ℓ → ℕ) (n₂ : Fin m → ℕ) : ℝ :=
  (∑ i : Fin ℓ, ∑ j ∈ Finset.Ico (blockPrefix n₁ i) (blockPrefix n₁ i + n₁ i),
    if h : j < N then
      p ⟨j, h⟩ * sqDistReal (r ⟨j, h⟩) (mkPlane (b₁ i) (m₁ * b₁ i + c₁))
    else 0) +
  (∑ i : Fin m, ∑ j ∈ Finset.Ico ((∑ k : Fin ℓ, n₁ k) + blockPrefix n₂ i)
      ((∑ k : Fin ℓ, n₁ k) + blockPrefix n₂ i + n₂ i),
    if h : j < N then
      p ⟨j, h⟩ * sqDistReal (r ⟨j, h⟩) (mkPlane (b₂ i) (m₂ * b₂ i + c₂))
    else 0)

/-- Partition of `[0, ∑ i, len i)` into contiguous blocks
`[blockPrefix len i, blockPrefix len i + len i)`. -/
theorem sum_blockPrefix_Ico {K : ℕ} (len : Fin K → ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin K, ∑ j ∈ Finset.Ico (blockPrefix len i) (blockPrefix len i + len i), g j) =
      ∑ j ∈ Finset.range (∑ i : Fin K, len i), g j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hleft : (∑ i : Fin K, ∑ j ∈ Finset.Ico
        (blockPrefix len i.castSucc) (blockPrefix len i.castSucc + len i.castSucc), g j) =
        ∑ j ∈ Finset.range (∑ i : Fin K, len i.castSucc), g j := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (ih (fun k ↦ len k.castSucc))
      have hpref : blockPrefix len i.castSucc =
          blockPrefix (fun k : Fin K ↦ len k.castSucc) i := by
        simp only [blockPrefix, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff]
        have hnot : ¬ (Fin.last K < i.castSucc) := not_lt.2 (Fin.le_last i.castSucc)
        simp [hnot]
      rw [hpref]
    have hlast : blockPrefix len (Fin.last K) = ∑ i : Fin K, len i.castSucc := by
      simp [blockPrefix, Fin.sum_univ_castSucc, Fin.castSucc_lt_last]
    rw [hleft, hlast, Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive g (Nat.zero_le _) le_self_add]

/-- If `x` lies in the closed Voronoi cell `Metric.voronoiCell β b` for `b ∈ β`, then
`pointSqDistToSet x β = sqDist2D x b`. -/
theorem pointSqDistToSet_eq_sqDist2D_of_mem_voronoiCell
    {β : Set (EuclideanSpace ℝ (Fin 2))} {b x : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ β) (hx : x ∈ Metric.voronoiCell β b) :
    pointSqDistToSet x β = sqDist2D x b :=
  le_antisymm (pointSqDistToSet_le_of_mem hb)
    (le_pointSqDistToSet ⟨b, hb⟩ fun d hd ↦ mem_voronoiCell_iff_sqDist2D.1 hx d hd)

/-- For a finite discrete measure `μ = ∑ j, p j • δ_{(r j, 0)}` whose contiguous support blocks of
lengths `n₁` and `n₂` lie in the closed Voronoi cells of codebook generators
`(b₁ i, m₁ b₁ i + c₁)` and `(b₂ i, m₂ b₂ i + c₂)` in `β`, `distortionError μ β` equals
`canonicalVectorError r p m₁ c₁ m₂ c₂ b₁ b₂ n₁ n₂`. -/
theorem distortionError_discrete_eq_canonicalVectorError {N ℓ m : ℕ}
    (r : Fin N → ℝ) (p : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j)
    (m₁ c₁ m₂ c₂ : ℝ) (b₁ : Fin ℓ → ℝ) (b₂ : Fin m → ℝ)
    (n₁ : Fin ℓ → ℕ) (n₂ : Fin m → ℕ)
    (hsum : (∑ k : Fin ℓ, n₁ k) + (∑ k : Fin m, n₂ k) = N)
    {β : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ₁ : ∀ i : Fin ℓ, mkPlane (b₁ i) (m₁ * b₁ i + c₁) ∈ β)
    (hβ₂ : ∀ i : Fin m, mkPlane (b₂ i) (m₂ * b₂ i + c₂) ∈ β)
    (hvor₁ : ∀ i : Fin ℓ,
      ∀ j ∈ Finset.Ico (blockPrefix n₁ i) (blockPrefix n₁ i + n₁ i), ∀ hj : j < N,
        toPlane (r ⟨j, hj⟩) ∈
          Metric.voronoiCell (β : Set (EuclideanSpace ℝ (Fin 2)))
            (mkPlane (b₁ i) (m₁ * b₁ i + c₁)))
    (hvor₂ : ∀ i : Fin m,
      ∀ j ∈ Finset.Ico ((∑ k : Fin ℓ, n₁ k) + blockPrefix n₂ i)
        ((∑ k : Fin ℓ, n₁ k) + blockPrefix n₂ i + n₂ i), ∀ hj : j < N,
        toPlane (r ⟨j, hj⟩) ∈
          Metric.voronoiCell (β : Set (EuclideanSpace ℝ (Fin 2)))
            (mkPlane (b₂ i) (m₂ * b₂ i + c₂))) :
    distortionError
      (Measure.sum fun j : Fin N ↦ ENNReal.ofReal (p j) • Measure.dirac (toPlane (r j)))
      (β : Set (EuclideanSpace ℝ (Fin 2))) =
      canonicalVectorError r p m₁ c₁ m₂ c₂ b₁ b₂ n₁ n₂ := by
  rw [distortionError_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top), tsum_fintype]
  let F : ℕ → ℝ := fun j ↦
    if h : j < N then
      p ⟨j, h⟩ * pointSqDistToSet (toPlane (r ⟨j, h⟩)) (β : Set (EuclideanSpace ℝ (Fin 2)))
    else 0
  have hsumF : (∑ j : Fin N,
      (ENNReal.ofReal (p j)).toReal •
        pointSqDistToSet (toPlane (r j)) (β : Set (EuclideanSpace ℝ (Fin 2)))) =
      ∑ j ∈ Finset.range N, F j := by
    rw [← Fin.sum_univ_eq_sum_range F N]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, j.isLt, ↓reduceDIte, Fin.eta, ENNReal.toReal_ofReal (hp j), smul_eq_mul]
  let L₁ : ℕ := ∑ k : Fin ℓ, n₁ k
  let L₂ : ℕ := ∑ k : Fin m, n₂ k
  have hsplit : (∑ j ∈ Finset.range N, F j) =
      (∑ j ∈ Finset.range L₁, F j) + ∑ j ∈ Finset.Ico L₁ (L₁ + L₂), F j := by
    rw [← hsum, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive F (Nat.zero_le L₁) le_self_add,
      ← Finset.range_eq_Ico]
  have hleft : (∑ j ∈ Finset.range L₁, F j) =
      ∑ i : Fin ℓ, ∑ j ∈ Finset.Ico (blockPrefix n₁ i) (blockPrefix n₁ i + n₁ i),
        if h : j < N then
          p ⟨j, h⟩ * sqDistReal (r ⟨j, h⟩) (mkPlane (b₁ i) (m₁ * b₁ i + c₁))
        else 0 := by
    rw [← sum_blockPrefix_Ico n₁ F]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [F]
    split_ifs with hlt
    · rw [pointSqDistToSet_eq_sqDist2D_of_mem_voronoiCell (Finset.mem_coe.2 (hβ₁ i))
        (hvor₁ i j hj hlt), sqDistReal_def]
    · rfl
  have hright : (∑ j ∈ Finset.Ico L₁ (L₁ + L₂), F j) =
      ∑ i : Fin m, ∑ j ∈ Finset.Ico (L₁ + blockPrefix n₂ i) (L₁ + blockPrefix n₂ i + n₂ i),
        if h : j < N then
          p ⟨j, h⟩ * sqDistReal (r ⟨j, h⟩) (mkPlane (b₂ i) (m₂ * b₂ i + c₂))
        else 0 := by
    have hshift : (∑ j ∈ Finset.Ico L₁ (L₁ + L₂), F j) =
        ∑ k ∈ Finset.range L₂, F (L₁ + k) := by
      refine Finset.sum_bij' (fun j _ ↦ j - L₁) (fun k _ ↦ L₁ + k)
        (fun j hj ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega))
        (fun k hk ↦ Finset.mem_Ico.2 (by have := Finset.mem_range.1 hk; omega))
        (fun j hj ↦ by have := Finset.mem_Ico.1 hj; omega)
        (fun k _ ↦ by omega)
        (fun j hj ↦ by have := Finset.mem_Ico.1 hj; rw [Nat.add_sub_of_le this.1])
    rw [hshift, ← sum_blockPrefix_Ico n₂ (fun k ↦ F (L₁ + k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij' (fun k _ ↦ L₁ + k) (fun j _ ↦ j - L₁)
      (fun k hk ↦ Finset.mem_Ico.2 (by have := Finset.mem_Ico.1 hk; omega))
      (fun j hj ↦ Finset.mem_Ico.2 (by have := Finset.mem_Ico.1 hj; omega))
      (fun k _ ↦ by omega)
      (fun j hj ↦ by have := Finset.mem_Ico.1 hj; omega)
      (fun k hk ↦ ?_)
    have hk' : L₁ + k ∈ Finset.Ico (L₁ + blockPrefix n₂ i) (L₁ + blockPrefix n₂ i + n₂ i) := by
      have := Finset.mem_Ico.1 hk; exact Finset.mem_Ico.2 (by omega)
    dsimp only [F]
    split_ifs with hlt
    · rw [pointSqDistToSet_eq_sqDist2D_of_mem_voronoiCell (Finset.mem_coe.2 (hβ₂ i))
        (hvor₂ i (L₁ + k) hk' hlt), sqDistReal_def]
    · rfl
  rw [hsumF, hsplit, hleft, hright, canonicalVectorError]

/-! ### 6. Semicircular arc reduction and non-existence for `n ≥ 3` -/

/-- Upper semicircular arc `{(x, y) ∈ ℝ² | (x - cx)^2 + y^2 = r^2 ∧ 0 ≤ y}`. -/
def semicircleSet (cx r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p.ofLp 0 - cx) ^ 2 + (p.ofLp 1) ^ 2 = r ^ 2 ∧ 0 ≤ p.ofLp 1}

/-- Definitional equation for `semicircleSet`. -/
theorem semicircleSet_def (cx r : ℝ) :
    semicircleSet cx r = {p | (p.ofLp 0 - cx) ^ 2 + (p.ofLp 1) ^ 2 = r ^ 2 ∧ 0 ≤ p.ofLp 1} :=
  rfl

@[simp, grind =]
theorem mem_semicircleSet_iff {cx r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ semicircleSet cx r ↔ (p.ofLp 0 - cx) ^ 2 + (p.ofLp 1) ^ 2 = r ^ 2 ∧ 0 ≤ p.ofLp 1 :=
  Iff.rfl

/-- Parametric point `(cx + r * cos θ, r * sin θ)` on `semicircleSet cx r`. -/
theorem mkPlane_cos_sin_mem_semicircleSet {cx r : ℝ} (hr : 0 ≤ r) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    mkPlane (cx + r * Real.cos θ) (r * Real.sin θ) ∈ semicircleSet cx r := by
  rw [mem_semicircleSet_iff, mkPlane_ofLp_zero, mkPlane_ofLp_one]
  refine ⟨?_, mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)⟩
  calc (cx + r * Real.cos θ - cx) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Every point `p ∈ semicircleSet cx r` (`0 ≤ r`) equals `(cx + r * cos θ, r * sin θ)` for some
`θ ∈ [0, π]`. -/
theorem exists_angle_eq_of_mem_semicircleSet {cx r : ℝ} (hr : 0 ≤ r)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ semicircleSet cx r) :
    ∃ θ ∈ Set.Icc 0 Real.pi, p = mkPlane (cx + r * Real.cos θ) (r * Real.sin θ) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [mem_semicircleSet_iff] at hp
    have hx : p.ofLp 0 = cx := by nlinarith [sq_nonneg (p.ofLp 0 - cx), sq_nonneg (p.ofLp 1)]
    have hy : p.ofLp 1 = 0 := by nlinarith [sq_nonneg (p.ofLp 0 - cx), sq_nonneg (p.ofLp 1)]
    refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    rw [← mkPlane_ofLp p, hx, hy]
    simp
  · rw [mem_semicircleSet_iff] at hp
    have hcos_bd : -1 ≤ (p.ofLp 0 - cx) / r ∧ (p.ofLp 0 - cx) / r ≤ 1 := by
      have hsq : ((p.ofLp 0 - cx) / r) ^ 2 ≤ 1 ^ 2 := by
        rw [div_pow, one_pow, div_le_one (sq_pos_of_pos hr_pos)]
        linarith [sq_nonneg (p.ofLp 1)]
      exact abs_le_of_sq_le_sq' hsq zero_le_one
    refine ⟨Real.arccos ((p.ofLp 0 - cx) / r),
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [← mkPlane_ofLp p, mkPlane_eq_iff]
    simp only [mkPlane_ofLp_zero]
    rw [Real.cos_arccos hcos_bd.1 hcos_bd.2, Real.sin_arccos]
    refine ⟨by field_simp [hr_pos.ne']; ring, ?_⟩
    have hsin_eq : r * Real.sqrt (1 - ((p.ofLp 0 - cx) / r) ^ 2) = p.ofLp 1 := by
      have h1 : r ^ 2 * (1 - ((p.ofLp 0 - cx) / r) ^ 2) = (p.ofLp 1) ^ 2 := by
        field_simp [hr_pos.ne']
        linarith [hp.1]
      calc r * Real.sqrt (1 - ((p.ofLp 0 - cx) / r) ^ 2)
          = Real.sqrt (r ^ 2) * Real.sqrt (1 - ((p.ofLp 0 - cx) / r) ^ 2) := by
            rw [Real.sqrt_sq hr]
        _ = Real.sqrt (r ^ 2 * (1 - ((p.ofLp 0 - cx) / r) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg r) _).symm
        _ = Real.sqrt ((p.ofLp 1) ^ 2) := by rw [h1]
        _ = p.ofLp 1 := Real.sqrt_sq hp.2
    exact hsin_eq.symm

/-- Linearized squared distance identity on `semicircleSet cx r`:
`sqDistReal x p = (x - cx)^2 + r^2 - 2 * (p₁ - cx) * (x - cx)`. -/
theorem sqDistReal_mem_semicircleSet {cx r : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ semicircleSet cx r) (x : ℝ) :
    sqDistReal x p = (x - cx) ^ 2 + r ^ 2 - 2 * (p.ofLp 0 - cx) * (x - cx) := by
  rw [sqDistReal_eq]
  linear_combination hp.1

/-- First-coordinate injectivity on `semicircleSet cx r`. -/
theorem mem_semicircleSet_inj_ofLp_zero {cx r : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ semicircleSet cx r) (hq : q ∈ semicircleSet cx r) (hx : p.ofLp 0 = q.ofLp 0) :
    p = q := by
  rw [← mkPlane_ofLp p, ← mkPlane_ofLp q, mkPlane_eq_iff]
  refine ⟨hx, ?_⟩
  have hsq : p.ofLp 1 ^ 2 = q.ofLp 1 ^ 2 := by
    linear_combination hp.1 - hq.1 + (2 * cx - p.ofLp 0 - q.ofLp 0) * hx
  exact (sq_eq_sq₀ hp.2 hq.2).1 hsq

/-- Two-endpoint reduction on `semicircleSet cx r`: for any nonempty finite
`β ⊆ semicircleSet cx r`, `pointSqDistToSet (toPlane x) β` equals
`min (sqDistReal x bMin) (sqDistReal x bMax)` for the extreme-first-coordinate elements
`bMin, bMax ∈ β`. -/
theorem pointSqDistToSet_semicircleSet_eq_min {cx r : ℝ}
    {β : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : β.Nonempty)
    (hsub : (β : Set (EuclideanSpace ℝ (Fin 2))) ⊆ semicircleSet cx r) :
    ∃ bMin ∈ β, ∃ bMax ∈ β, ∀ x : ℝ,
      pointSqDistToSet (toPlane x) (β : Set (EuclideanSpace ℝ (Fin 2))) =
        min (sqDistReal x bMin) (sqDistReal x bMax) := by
  obtain ⟨bMin, hbMin, hmin⟩ := β.exists_min_image (fun b ↦ b.ofLp 0) hβ
  obtain ⟨bMax, hbMax, hmax⟩ := β.exists_max_image (fun b ↦ b.ofLp 0) hβ
  refine ⟨bMin, hbMin, bMax, hbMax, fun x ↦ ?_⟩
  refine le_antisymm ?_ (le_pointSqDistToSet hβ fun b hb ↦ ?_)
  · exact le_min (pointSqDistToSet_le_of_mem hbMin) (pointSqDistToSet_le_of_mem hbMax)
  · rw [sqDist2D_def]
    change min (sqDistReal x bMin) (sqDistReal x bMax) ≤ sqDistReal x b
    rw [sqDistReal_mem_semicircleSet (hsub hbMin), sqDistReal_mem_semicircleSet (hsub hbMax),
      sqDistReal_mem_semicircleSet (hsub hb)]
    rcases le_total cx x with hcx | hxc
    · refine min_le_of_right_le ?_
      nlinarith [hmax b hb]
    · refine min_le_of_left_le ?_
      nlinarith [hmin b hb]

/-- For `n ≥ 2`, `Q_n(μ; semicircleSet cx r) = Q_2(μ; semicircleSet cx r)` whenever `μ` is
supported on the horizontal axis `Set.range toPlane`. -/
theorem constrainedQuantizationError_semicircleSet_eq_two
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hsupp : μ (Set.range toPlane)ᶜ = 0)
    (cx r : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    constrainedQuantizationError μ (semicircleSet cx r) n =
      constrainedQuantizationError μ (semicircleSet cx r) 2 := by
  have hR : (semicircleSet cx r).Nonempty :=
    ⟨mkPlane (cx + r) 0, by simp [semicircleSet]⟩
  have hle : constrainedQuantizationError μ (semicircleSet cx r) 2 ≤
      constrainedQuantizationError μ (semicircleSet cx r) n := by
    refine le_constrainedQuantizationError hR (by omega)
      (c := constrainedQuantizationError μ (semicircleSet cx r) 2) fun β hsub h1 _ ↦ ?_
    have hβ : β.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨bMin, hbMin, bMax, hbMax, hpt⟩ := pointSqDistToSet_semicircleSet_eq_min hβ hsub
    have hpair_sub : (({bMin, bMax} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        semicircleSet cx r := by
      intro b hb
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact hsub hbMin
      · exact hsub hbMax
    have hpair_card1 : 1 ≤ ({bMin, bMax} : Finset (EuclideanSpace ℝ (Fin 2))).card :=
      Finset.card_pos.2 ⟨bMin, Finset.mem_insert_self _ _⟩
    have hpair_card2 : ({bMin, bMax} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 2 :=
      Finset.card_le_two
    have hq_pair : constrainedQuantizationError μ (semicircleSet cx r) 2 ≤
        distortionError μ (({bMin, bMax} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
      constrainedQuantizationError_le hpair_sub hpair_card1 hpair_card2
    have heq_dist :
        distortionError μ (({bMin, bMax} : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) =
          distortionError μ (β : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [distortionError_def, distortionError_def]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ p ∂μ, p ∈ Set.range toPlane :=
        ae_iff.2 (by convert hsupp using 2)
      filter_upwards [hae] with p hp
      rcases hp with ⟨x, rfl⟩
      rw [hpt x]
      have hne_pair : ({bMin, bMax} : Finset (EuclideanSpace ℝ (Fin 2))).Nonempty :=
        ⟨bMin, Finset.mem_insert_self _ _⟩
      rw [pointSqDistToSet_finset_eq_inf' _ hne_pair]
      simp [sqDistReal_def]
    exact hq_pair.trans_eq heq_dist
  exact le_antisymm (constrainedQuantizationError_antitone hR (by norm_num) hn) hle

/-- Non-existence of constrained optimal `n`-point sets on `semicircleSet cx r` for all `n ≥ 3`
whenever `μ` is supported on the horizontal axis `Set.range toPlane`. -/
theorem not_exists_isConstrainedOptimalSet_semicircleSet
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hsupp : μ (Set.range toPlane)ᶜ = 0)
    (cx r : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ β : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet μ (semicircleSet cx r) n β := by
  refine not_exists_isConstrainedOptimalSet_of_ge (fun β hsub hcard ↦ ?_) hn
  have hβ_ne : β.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨bMin, hbMin, hmin⟩ := β.exists_min_image (fun b ↦ b.ofLp 0) hβ_ne
  obtain ⟨bMax, hbMax, hmax⟩ := β.exists_max_image (fun b ↦ b.ofLp 0) hβ_ne
  have hb_ne_minmax : bMin ≠ bMax := by
    intro heq
    have hcard1 : β.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      have ha_le := hmax a ha
      have ha_ge := hmin a ha
      have hb_le := hmax b hb
      have hb_ge := hmin b hb
      rw [heq] at ha_ge hb_ge
      exact mem_semicircleSet_inj_ofLp_zero (hsub ha) (hsub hb) (by linarith)
    omega
  have hmid_exists : ∃ bMid ∈ β, bMid ≠ bMin ∧ bMid ≠ bMax := by
    by_contra hnone
    push Not at hnone
    have hsub2 : β ⊆ ({bMin, bMax} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      intro b hb
      by_cases h1 : b = bMin
      · simp [h1]
      · simp [hnone b hb h1]
    have hcard2 : β.card ≤ 2 := (Finset.card_le_card hsub2).trans Finset.card_le_two
    omega
  obtain ⟨bMid, hbMid, hneMin, hneMax⟩ := hmid_exists
  have hlt1 : bMin.ofLp 0 < bMid.ofLp 0 := lt_of_le_of_ne (hmin bMid hbMid)
    (fun heq ↦ hneMin (mem_semicircleSet_inj_ofLp_zero (hsub hbMid) (hsub hbMin) heq.symm))
  have hlt2 : bMid.ofLp 0 < bMax.ofLp 0 := lt_of_le_of_ne (hmax bMid hbMid)
    (fun heq ↦ hneMax (mem_semicircleSet_inj_ofLp_zero (hsub hbMid) (hsub hbMax) heq))
  refine ⟨bMid, hbMid, measure_mono_null (fun p hp ↦ ?_) hsupp⟩
  by_contra hp_range
  rw [mem_compl_iff, not_not] at hp_range
  rcases hp_range with ⟨x, rfl⟩
  rw [mem_openVoronoiCell_iff_sqDist2D] at hp
  change ∀ d ∈ β, d ≠ bMid → sqDistReal x bMid < sqDistReal x d at hp
  have h1 := hp bMin hbMin hneMin.symm
  have h2 := hp bMax hbMax hneMax.symm
  rw [sqDistReal_mem_semicircleSet (hsub hbMin),
    sqDistReal_mem_semicircleSet (hsub hbMid)] at h1
  rw [sqDistReal_mem_semicircleSet (hsub hbMid),
    sqDistReal_mem_semicircleSet (hsub hbMax)] at h2
  rcases lt_trichotomy x cx with hxc | rfl | hcx
  · nlinarith
  · linarith
  · nlinarith

/-! ### 7. Equilateral triangle orthogonal reduction and weighted cluster variance -/

/-- Left side `AC` of the equilateral triangle with base `[a, b]`, connecting `(a, 0)` to
`((a + b) / 2, √3 * (b - a) / 2)`. -/
def triLeftSide (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | a ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ (a + b) / 2 ∧ p.ofLp 1 = Real.sqrt 3 * (p.ofLp 0 - a)}

/-- Definitional equation for `triLeftSide`. -/
theorem triLeftSide_def (a b : ℝ) :
    triLeftSide a b =
      {p | a ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ (a + b) / 2 ∧ p.ofLp 1 = Real.sqrt 3 * (p.ofLp 0 - a)} :=
  rfl

/-- Right side `BC` of the equilateral triangle with base `[a, b]`, connecting
`((a + b) / 2, √3 * (b - a) / 2)` to `(b, 0)`. -/
def triRightSide (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (a + b) / 2 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ b ∧ p.ofLp 1 = Real.sqrt 3 * (b - p.ofLp 0)}

/-- Definitional equation for `triRightSide`. -/
theorem triRightSide_def (a b : ℝ) :
    triRightSide a b =
      {p | (a + b) / 2 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ b ∧ p.ofLp 1 = Real.sqrt 3 * (b - p.ofLp 0)} :=
  rfl

/-- Linear parameterization of the line through `AC`:
`triLeftPt a t = ((3a + t)/4, √3 (t - a)/4)`. -/
def triLeftPt (a t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane ((3 * a + t) / 4) (Real.sqrt 3 * (t - a) / 4)

/-- Definitional equation for `triLeftPt`. -/
theorem triLeftPt_def (a t : ℝ) :
    triLeftPt a t = mkPlane ((3 * a + t) / 4) (Real.sqrt 3 * (t - a) / 4) :=
  rfl

@[simp, grind =]
theorem triLeftPt_ofLp_zero (a t : ℝ) : (triLeftPt a t).ofLp 0 = (3 * a + t) / 4 :=
  rfl

@[simp, grind =]
theorem triLeftPt_ofLp_one (a t : ℝ) :
    (triLeftPt a t).ofLp 1 = Real.sqrt 3 * (t - a) / 4 :=
  rfl

/-- Linear parameterization of the line through `BC`:
`triRightPt b t = ((3b + t)/4, √3 (b - t)/4)`. -/
def triRightPt (b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane ((3 * b + t) / 4) (Real.sqrt 3 * (b - t) / 4)

/-- Definitional equation for `triRightPt`. -/
theorem triRightPt_def (b t : ℝ) :
    triRightPt b t = mkPlane ((3 * b + t) / 4) (Real.sqrt 3 * (b - t) / 4) :=
  rfl

@[simp, grind =]
theorem triRightPt_ofLp_zero (b t : ℝ) : (triRightPt b t).ofLp 0 = (3 * b + t) / 4 :=
  rfl

@[simp, grind =]
theorem triRightPt_ofLp_one (b t : ℝ) :
    (triRightPt b t).ofLp 1 = Real.sqrt 3 * (b - t) / 4 :=
  rfl

/-- Membership of `triLeftPt a t` in `triLeftSide a b` for `t ∈ [a, 2b - a]`. -/
theorem triLeftPt_mem_triLeftSide {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ 2 * b - a) :
    triLeftPt a t ∈ triLeftSide a b := by
  rw [triLeftSide, triLeftPt]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

/-- Membership of `triRightPt b t` in `triRightSide a b` for `t ∈ [2a - b, b]`. -/
theorem triRightPt_mem_triRightSide {a b t : ℝ} (ha : 2 * a - b ≤ t) (hb : t ≤ b) :
    triRightPt b t ∈ triRightSide a b := by
  rw [triRightSide, triRightPt]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

/-- Every point on `triLeftSide a b` has the form `triLeftPt a t` for a unique
`t ∈ [a, 2b - a]`. -/
theorem exists_eq_triLeftPt_of_mem {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ triLeftSide a b) :
    ∃ t ∈ Set.Icc a (2 * b - a), p = triLeftPt a t := by
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨4 * p.ofLp 0 - 3 * a, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← mkPlane_ofLp p, triLeftPt, mkPlane_eq_iff]
  simp only [mkPlane_ofLp_zero]
  refine ⟨by ring, ?_⟩
  rw [h3]
  ring

/-- Every point on `triRightSide a b` has the form `triRightPt b t` for a unique
`t ∈ [2a - b, b]`. -/
theorem exists_eq_triRightPt_of_mem {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ triRightSide a b) :
    ∃ t ∈ Set.Icc (2 * a - b) b, p = triRightPt b t := by
  rcases hp with ⟨h1, h2, h3⟩
  refine ⟨4 * p.ofLp 0 - 3 * b, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← mkPlane_ofLp p, triRightPt, mkPlane_eq_iff]
  simp only [mkPlane_ofLp_zero]
  refine ⟨by ring, ?_⟩
  rw [h3]
  ring

/-- Exact Pythagorean identity for `sqDistReal x (triLeftPt a t)`:
`ρ(x, triLeftPt a t) = (1/4)(x - t)^2 + (3/4)(x - a)^2`. -/
theorem sqDistReal_triLeftPt (a t x : ℝ) :
    sqDistReal x (triLeftPt a t) = (1 / 4) * (x - t) ^ 2 + (3 / 4) * (x - a) ^ 2 := by
  rw [triLeftPt, sqDistReal_mkPlane]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 3 ^ 2 = 3 from hsq]
  ring

/-- Exact Pythagorean identity for `sqDistReal x (triRightPt b t)`:
`ρ(x, triRightPt b t) = (1/4)(x - t)^2 + (3/4)(b - x)^2`. -/
theorem sqDistReal_triRightPt (b t x : ℝ) :
    sqDistReal x (triRightPt b t) = (1 / 4) * (x - t) ^ 2 + (3 / 4) * (b - x) ^ 2 := by
  rw [triRightPt, sqDistReal_mkPlane]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 3 ^ 2 = 3 from hsq]
  ring

/-- Parallel-axis identity for weighted finite squared deviations. -/
theorem sum_weighted_sq_sub_eq {ι : Type*} (S : Finset ι) (w x : ι → ℝ)
    (hw : ∑ i ∈ S, w i ≠ 0) (t : ℝ) :
    let m := (∑ i ∈ S, w i * x i) / (∑ i ∈ S, w i)
    (∑ i ∈ S, w i * (x i - t) ^ 2) =
      (∑ i ∈ S, w i * (x i - m) ^ 2) + (∑ i ∈ S, w i) * (m - t) ^ 2 := by
  intro m
  have hm : (∑ i ∈ S, w i) * m = ∑ i ∈ S, w i * x i := mul_div_cancel₀ _ hw
  calc ∑ i ∈ S, w i * (x i - t) ^ 2
      = ∑ i ∈ S, (w i * (x i - m) ^ 2 + 2 * (m - t) * (w i * x i) -
          2 * (m - t) * m * w i + (m - t) ^ 2 * w i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (∑ i ∈ S, w i * (x i - m) ^ 2) + 2 * (m - t) * (∑ i ∈ S, w i * x i) -
          2 * (m - t) * m * (∑ i ∈ S, w i) + (m - t) ^ 2 * (∑ i ∈ S, w i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i ∈ S, w i * (x i - m) ^ 2) + (∑ i ∈ S, w i) * (m - t) ^ 2 := by
        rw [← hm]
        ring

end Papers.arxiv_2507_07923
